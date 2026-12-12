"""Mathematics-aware ingestion for the research knowledge base.

* extraction (PDF via pypdf, Markdown/TeX/Lean as text), page-level, with notation warnings
  (text is NEVER repaired — warnings are attached to pages and chunks instead);
* running-header/footer and table-of-contents removal;
* numbered-section parsing (Vietnamese and English documents);
* environment blocks (Definition/Theorem/Lemma/Proposition/… and their Vietnamese names)
  and proof blocks (Proof/Chứng minh), proofs become CHILDREN of their statement;
* parent/child chunks for long sections, every child carrying the parent's lead
  (assumptions/definitions) so a statement is never shown without its hypotheses;
* heuristic epistemic classification (PDF content is never "trusted");
* anchors (equation labels "(7.2)", "Proposition 6.1", "§6.1"), references to them, and
  symbol definitions ("Đặt E_d = …") used for dependency-aware retrieval.
"""
from __future__ import annotations

import hashlib
import re
import unicodedata
from dataclasses import dataclass, field
from pathlib import Path

from core.context import detect_corruption
from core.problem import load_problem

# ------------------------------------------------------------------ extraction


@dataclass
class Page:
    number: int
    text: str
    warnings: list[str] = field(default_factory=list)


@dataclass
class ExtractedDocument:
    path: Path
    name: str
    kind: str              # pdf | markdown | tex | lean | text
    sha256: str
    pages: list[Page]

    @property
    def warnings(self) -> list[str]:
        return [f"p{p.number}: {w}" for p in self.pages for w in p.warnings]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def extract(path: Path) -> ExtractedDocument:
    data = path.read_bytes()
    suffix = path.suffix.lower()
    if suffix == ".pdf":
        from pypdf import PdfReader
        import io
        reader = PdfReader(io.BytesIO(data))
        pages = []
        for i, pg in enumerate(reader.pages, start=1):
            try:
                text = pg.extract_text() or ""
            except Exception as exc:                       # keep going, record the failure
                text, w = "", [f"extraction failed: {exc}"]
            else:
                w = detect_corruption(text)
            pages.append(Page(i, text, w))
        kind = "pdf"
    else:
        text = data.decode("utf-8", errors="replace")
        pages = [Page(1, text, detect_corruption(text))]
        kind = {".md": "markdown", ".tex": "tex", ".lean": "lean"}.get(suffix, "text")
    return ExtractedDocument(path, path.name, kind, sha256_bytes(data), pages)


# ------------------------------------------------------------------ text normalisation helpers

def content_hash(text: str) -> str:
    return hashlib.sha256(re.sub(r"\s+", " ", text).strip().encode("utf-8")).hexdigest()


def strip_running_lines(pages: list[Page]) -> list[list[str]]:
    """Remove lines repeated on many pages (running headers/footers, page counters)."""
    norm = lambda s: re.sub(r"\d+", "#", s.strip())  # noqa: E731
    counts: dict[str, int] = {}
    for p in pages:
        for key in {norm(l) for l in p.text.splitlines() if l.strip()}:
            counts[key] = counts.get(key, 0) + 1
    threshold = max(2, int(0.5 * len(pages) + 0.5)) if len(pages) >= 3 else 10 ** 9
    out = []
    for p in pages:
        out.append([l for l in p.text.splitlines()
                    if l.strip() and not (counts.get(norm(l), 0) >= threshold and len(l.strip()) < 140)])
    return out


def _is_latin_upper(ch: str) -> bool:
    return ch.isalpha() and ch.isupper() and unicodedata.name(ch, "").startswith("LATIN")


_HEADING = re.compile(r"^\s*(§\s*)?(\d+(?:\.\d+)*)(\.?)\s+(\S.*?)\s*$")
_TOC_TAIL = re.compile(r"(?:\.\s*){3,}\s*\d+\s*$|\s\d{1,3}\s*$")


def is_toc_line(line: str) -> bool:
    """Table-of-contents entry ('3 Tổng quan … 3', dot leaders) or the TOC title itself."""
    s = line.strip()
    if s.lower() in ("mục lục", "contents", "table of contents"):
        return True
    return bool(_HEADING.match(line) and _TOC_TAIL.search(line) and len(s) <= 120)


def heading(line: str) -> tuple[str, str] | None:
    """Numbered section heading → (number, title); rejects TOC entries and table rows."""
    m = _HEADING.match(line)
    if not m or len(line.strip()) > 95:
        return None
    number, dot, title = m.group(2), m.group(3), m.group(4)
    if _TOC_TAIL.search(line):                              # "3 Tổng quan … 3" / dot leaders
        return None
    if "." not in number and not dot:                       # "1 Hamiltonian," table cells
        return None
    if not _is_latin_upper(title[0]) or title.endswith((",", ";", "=")):
        return None
    if int(number.split(".")[0]) > 60:                      # years, large numerals
        return None
    return number, title


ENV_TYPES = {
    "definition": "def", "định nghĩa": "def", "theorem": "thm", "định lý": "thm",
    "lemma": "lem", "bổ đề": "lem", "proposition": "prop", "mệnh đề": "prop",
    "corollary": "cor", "hệ quả": "cor", "remark": "rem", "nhận xét": "rem",
    "conjecture": "conj", "claim": "claim", "example": "ex", "ví dụ": "ex",
    "counterexample": "cex", "phản ví dụ": "cex", "assumption": "asm", "hypothesis": "hyp",
    "question": "q", "câu hỏi": "q", "problem": "prob", "bài toán mở": "prob", "open problem": "prob",
}
_ENV = re.compile(r"^\s*(" + "|".join(sorted(map(re.escape, ENV_TYPES), key=len, reverse=True))
                  + r")\s*(\d+(?:\.\d+)*)?\s*([.:(])", re.IGNORECASE)
_PROOF = re.compile(r"^\s*(Proof|Chứng minh)\b\s*[.:]?", re.IGNORECASE)
KIND_OF_PREFIX = {"def": "definition", "thm": "theorem", "lem": "lemma", "prop": "proposition",
                  "cor": "corollary", "rem": "remark", "conj": "conjecture", "claim": "claim",
                  "ex": "example", "cex": "counterexample", "asm": "assumption", "hyp": "assumption",
                  "q": "question", "prob": "open_problem"}

# ------------------------------------------------------------------ epistemic classification
_CUES = {
    "counterexample": ["phản ví dụ", "counterexample", "counter-example"],
    "rejected_or_obstruction": ["ngõ cụt", "loại trừ", "bác bỏ", "thất bại", "không đủ", "trở ngại",
                                "dead end", "rejected", "ruled out", "fails to", "obstruction", "không hội tụ"],
    "open_problem": ["bài toán mở", "chưa chứng minh", "chưa giải quyết", "chưa có lý do", "chưa kéo theo",
                     "chưa cho", "còn mở", "vẫn mở", "open problem", "remains open", "unresolved",
                     "not yet proved", "chưa được chứng minh", "chưa thiết lập"],
    "conditional_result": ["có điều kiện", "nếu giả thuyết", "giả sử giả thuyết", "conditional", "assuming the conjecture", "under the hypothesis"],
    "conjecture": ["conjecture", "dự đoán", "giả thuyết"],
    "claimed_established": ["đã chứng minh", "đồng nhất thức", "chính xác", "đã thiết lập", "exact identity",
                            "is proved", "we prove", "proved"],
}
_EQUIV = ["⇔", "⟺", "iff", "khi và chỉ khi", "tương đương", "equivalent"]


def _target_re(terms) -> re.Pattern:
    """Mentions of the problem's targets (problem pack critical markers) or of a final/open target."""
    alts = [re.escape(t) for t in terms if t] + [r"\bfinal target\b", r"\bopen target\b"]
    return re.compile("|".join(alts), re.IGNORECASE)
PRIORITY = ["counterexample", "rejected_or_obstruction", "open_problem", "conditional_result",
            "target_equivalent_criterion", "conjecture", "claimed_established"]


def classify(text: str, kind: str, target_terms=None) -> tuple[str, list[str]]:
    """Heuristic epistemic status of PDF content (never 'trusted')."""
    if target_terms is None:
        target_terms = load_problem().critical_markers
    low = text.lower()
    tags = [k for k, cues in _CUES.items() if any(c in low for c in cues)]
    if any(c in low for c in _EQUIV) and _target_re(target_terms).search(text):
        tags.append("target_equivalent_criterion")
    if kind in ("conjecture",):
        tags.append("conjecture")
    if kind in ("counterexample",):
        tags.append("counterexample")
    if kind in ("open_problem", "question"):
        tags.append("open_problem")
    for p in PRIORITY:
        if p in tags:
            return p, sorted(set(tags))
    if kind == "definition":
        return "definition", sorted(set(tags))
    return "unverified_pdf_claim", sorted(set(tags))


# ------------------------------------------------------------------ anchors, references, symbols
_EQ_LABEL = re.compile(r"\((\d+(?:\.\d+)?)\)\s*$")
_EQ_REF = re.compile(r"\((\d+\.\d+)\)")
_TYPED_REF = re.compile(r"\b(" + "|".join(sorted(map(re.escape, ENV_TYPES), key=len, reverse=True))
                        + r")\s+(\d+(?:\.\d+)+)", re.IGNORECASE)
_SEC_REF = re.compile(r"(?:§\s*|\b(?:mục|Mục|phần|Phần|Section|section)\s+)(\d+(?:\.\d+)*)")
_SYMDEF = re.compile(r"(?:\bĐặt|\bđặt|\bLet|\bDefine|\bKý hiệu|\bký hiệu)\s+"
                     r"([A-Za-zΑ-Ωα-ω][\w{}(),^'′]{0,14}?)\s*(?::=|=)")
_SYMDEF_ASSIGN = re.compile(r"(?<![\w])([A-Za-zΑ-Ωα-ω][\w{}(),^'′]{0,14}?)\s*:=")


def symbol_key(sym: str) -> str:
    return re.sub(r"[\s_{}]", "", sym)


def normalise_for_symbols(text: str) -> str:
    return re.sub(r"[_{}]", "", text)


def anchors_and_refs(text: str, env_anchor: str | None, sec: str | None) -> tuple[list[str], list[str]]:
    anchors, refs = [], []
    if env_anchor:
        anchors.append(env_anchor)
    if sec:
        anchors.append(f"sec:{sec}")
    for line in text.splitlines():
        m = _EQ_LABEL.search(line)
        if m and "=" in line:
            anchors.append(f"eq:{m.group(1)}")
    for m in _EQ_REF.finditer(text):
        a = f"eq:{m.group(1)}"
        if a not in anchors:
            refs.append(a)
    for m in _TYPED_REF.finditer(text):
        a = f"{ENV_TYPES[m.group(1).lower()]}:{m.group(2)}"
        if a not in anchors:
            refs.append(a)
    for m in _SEC_REF.finditer(text):
        a = f"sec:{m.group(1)}"
        if a not in anchors and not (sec and a == f"sec:{sec}"):
            refs.append(a)
    return sorted(set(anchors)), sorted(set(refs))


def symbols_defined(text: str) -> list[str]:
    syms = [symbol_key(m.group(1)) for m in _SYMDEF.finditer(text)]
    syms += [symbol_key(m.group(1)) for m in _SYMDEF_ASSIGN.finditer(text)]
    return sorted({s for s in syms if len(s) >= 2})


# ------------------------------------------------------------------ chunking

@dataclass
class Chunk:
    key: str
    kind: str
    section: str | None
    title: str | None
    label: str | None
    page_start: int
    page_end: int
    content: str
    parent_key: str | None = None
    lead: str | None = None
    order: int = 0
    anchors: list[str] = field(default_factory=list)
    refs: list[str] = field(default_factory=list)
    symbols: list[str] = field(default_factory=list)
    epistemic: str = "unverified_pdf_claim"
    tags: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)


@dataclass
class _Line:
    page: int
    text: str


def _sections(lines: list[_Line]) -> list[tuple[str, str, list[_Line]]]:
    """Split the document into (number, title, lines) sections; text before the first
    heading becomes section '0' (title page / abstract / status statement)."""
    out: list[tuple[str, str, list[_Line]]] = []
    cur_num, cur_title, buf = "0", "Preamble", []
    last_top = -1
    for ln in lines:
        if is_toc_line(ln.text):          # TOC entries would match every query lexically: drop them
            continue
        h = heading(ln.text)
        if h:
            top = int(h[0].split(".")[0])
            if top < last_top:          # "3. …" after §13 is a numbered list item, not a section
                h = None
            else:
                last_top = top
        if h:
            if buf:
                out.append((cur_num, cur_title, buf))
            cur_num, cur_title, buf = h[0], h[1], [ln]
        else:
            buf.append(ln)
    if buf:
        out.append((cur_num, cur_title, buf))
    return out


def _segments(lines: list[_Line]) -> list[tuple[str, str | None, list[_Line]]]:
    """Split a section body into ('body'|'env'|'proof', label, lines) segments."""
    segs: list[tuple[str, str | None, list[_Line]]] = []
    kind, label, buf = "body", None, []
    for ln in lines:
        m_env, m_proof = _ENV.match(ln.text), _PROOF.match(ln.text)
        if m_env or m_proof:
            if buf:
                segs.append((kind, label, buf))
            if m_env:
                kind, label = "env", f"{m_env.group(1)} {m_env.group(2) or ''}".strip()
            else:
                kind, label = "proof", m_proof.group(1)
            buf = [ln]
            continue
        buf.append(ln)
        if kind == "proof" and re.search(r"[□∎]\s*$|\bQED\b", ln.text):
            segs.append((kind, label, buf))
            kind, label, buf = "body", None, []
    if buf:
        segs.append((kind, label, buf))
    return segs


def _split_lines(lines: list[_Line], max_chars: int) -> list[list[_Line]]:
    parts, buf, size = [], [], 0
    for ln in lines:
        if buf and size + len(ln.text) > max_chars:
            parts.append(buf)
            buf, size = [], 0
        buf.append(ln)
        size += len(ln.text) + 1
    if buf:
        parts.append(buf)
    return parts


def _text(lines: list[_Line]) -> str:
    return "\n".join(l.text for l in lines).strip()


def _pages(lines: list[_Line]) -> tuple[int, int]:
    return (min(l.page for l in lines), max(l.page for l in lines)) if lines else (1, 1)


def _structural_kind(seg_kind: str, label: str | None, text: str) -> str:
    if seg_kind == "env" and label:
        prefix = ENV_TYPES.get(re.sub(r"\s*\d.*$", "", label).strip().lower())
        return KIND_OF_PREFIX.get(prefix, "statement")
    if seg_kind == "proof":
        return "proof"
    first = text.split("\n", 1)[0]
    if re.match(r"^\s*(Đặt|Định nghĩa|Ký hiệu|Let|Define|Notation)\b", first) or ":=" in text:
        return "definition"
    if re.match(r"^\s*(Giả sử|Cho .* giả sử|Assume|Suppose)\b", first):
        return "assumption"
    if sum(1 for l in text.splitlines() if _EQ_LABEL.search(l) and "=" in l) >= 1:
        return "identity"
    return "text"


def chunk_document(doc: ExtractedDocument, max_chars: int = 1800, child_chars: int = 1200,
                   lead_chars: int = 450) -> list[Chunk]:
    page_lines = strip_running_lines(doc.pages)
    lines = [_Line(p.number, l) for p, ls in zip(doc.pages, page_lines) for l in ls]
    page_warn = {p.number: p.warnings for p in doc.pages}
    chunks: list[Chunk] = []
    order = 0

    def warn_for(text: str, p0: int, p1: int) -> list[str]:
        w = detect_corruption(text)
        return w + [f"page {p}: {x}" for p in range(p0, p1 + 1) for x in page_warn.get(p, []) if not w]

    for number, title, sec_lines in _sections(lines):
        sec_text = _text(sec_lines)
        if len(sec_text) < 40:
            continue
        p0, p1 = _pages(sec_lines)
        segs = _segments(sec_lines)
        has_env = any(k != "body" for k, _, _ in segs)
        sec_key = f"sec:{number}"
        if len(sec_text) <= max_chars and not has_env:
            kind = _structural_kind("body", None, sec_text) if number != "0" else "preamble"
            epi, tags = classify(sec_text, kind)
            a, r = anchors_and_refs(sec_text, None, number if number != "0" else None)
            chunks.append(Chunk(sec_key, kind if kind != "text" else "section", number, title,
                                f"§{number}" if number != "0" else "Preamble", p0, p1, sec_text,
                                order=order, anchors=a, refs=r, symbols=symbols_defined(sec_text),
                                epistemic=epi, tags=tags, warnings=warn_for(sec_text, p0, p1)))
            order += 1
            continue
        # long or structured section → parent + children
        epi, tags = classify(sec_text, "section")
        a, r = anchors_and_refs(sec_text, None, number if number != "0" else None)
        lead_src = _text(segs[0][2]) if segs and segs[0][0] == "body" else sec_text
        lead = lead_src[:lead_chars]
        chunks.append(Chunk(sec_key, "section", number, title, f"§{number}" if number != "0" else "Preamble",
                            p0, p1, sec_text, order=order, anchors=a, refs=r,
                            symbols=symbols_defined(sec_text), epistemic=epi, tags=tags,
                            warnings=warn_for(sec_text, p0, p1)))
        order += 1
        last_env_key = None
        part = 0
        for seg_kind, label, seg_lines in segs:
            for piece in (_split_lines(seg_lines, child_chars) if seg_kind == "body" else [seg_lines]):
                text = _text(piece)
                if len(text) < 30 or (len(piece) == 1 and heading(piece[0].text)):
                    continue                                   # empty or heading-only piece
                part += 1
                q0, q1 = _pages(piece)
                kind = _structural_kind(seg_kind, label, text)
                env_anchor = None
                if seg_kind == "env" and label:
                    prefix = ENV_TYPES.get(re.sub(r"\s*\d.*$", "", label).strip().lower())
                    num = re.search(r"(\d+(?:\.\d+)*)", label)
                    env_anchor = f"{prefix}:{num.group(1)}" if prefix and num else None
                key = env_anchor or f"{sec_key}#{part}"
                if seg_kind == "proof":
                    key = f"proof:{last_env_key or sec_key}#{part}"
                parent = (last_env_key if seg_kind == "proof" and last_env_key else sec_key)
                epi_c, tags_c = classify(text, kind)
                a_c, r_c = anchors_and_refs(text, env_anchor, None)
                chunks.append(Chunk(key, kind, number, title, label or f"§{number} (part {part})", q0, q1, text,
                                    parent_key=parent, lead=lead if not text.startswith(lead[:80]) else None,
                                    order=order, anchors=a_c, refs=r_c, symbols=symbols_defined(text),
                                    epistemic=epi_c, tags=tags_c, warnings=warn_for(text, q0, q1)))
                order += 1
                if seg_kind == "env":
                    last_env_key = key
    return chunks


# ------------------------------------------------------------------ Lean sources

_LEAN_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|protected|private)\s+)*"
                        r"(def|abbrev|structure|class|inductive|theorem|lemma)\s+([^\s(:{\[]+)", re.M)


def chunk_lean(doc: ExtractedDocument, verified: set[str]) -> list[Chunk]:
    """One chunk per Lean declaration (docstring + declaration block). Fully qualified names
    are computed from the namespace/section scopes of the WHOLE file (same rules as the verifier)."""
    from agents.verifier import strip_comments
    text = doc.pages[0].text
    lines = text.splitlines()
    code = strip_comments(text).splitlines()
    code += [""] * (len(lines) - len(code))
    scopes: list[list[str]] = []
    ns_at: list[list[str]] = []
    for line in code:
        ns_at.append([c for sc in scopes for c in sc])
        s = line.strip()
        first = s.split()[0] if s else ""
        m = re.match(r"namespace\s+([\w.']+)", s)
        if m:
            scopes.append(m.group(1).split("."))
        elif first == "section" or s.startswith("noncomputable section"):
            scopes.append([])
        elif first == "end" and scopes:
            scopes.pop()
    blocks, cur, start = [], [], 0
    for i, line in enumerate(lines):
        if not line.strip():
            if cur:
                blocks.append((start, cur))
            cur = []
            continue
        if not cur:
            start = i
        cur.append(line)
    if cur:
        blocks.append((start, cur))
    chunks: list[Chunk] = []
    for order, (start, blines) in enumerate(blocks):
        for j in range(len(blines)):
            m = _LEAN_DECL.match(code[start + j])
            if not m:
                continue
            kw, short = m.group(1), m.group(2)
            full = short[len("_root_."):] if short.startswith("_root_.") else ".".join(ns_at[start + j] + [short])
            is_thm = kw in ("theorem", "lemma")
            kind = "lean_theorem" if is_thm else "lean_definition"
            epi = ("formally_verified" if full in verified else "lean_statement_unverified") if is_thm else "lean_definition"
            content = "\n".join(blines).strip()
            chunks.append(Chunk(f"lean:{full}", kind, None, short.split(".")[-1], full, 1, 1, content, order=order,
                                anchors=[f"lean:{full}"], epistemic=epi, warnings=detect_corruption(content)))
            break
    return chunks
