"""Research-context ingestion: PDF research documents, project notes, Lean state, memory.

Documents are research CONTEXT, never trusted axioms. The context bundle keeps
the epistemic status of each item explicit.
"""
from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from pathlib import Path

from core.memory import ResearchMemory

# Heuristics for corrupted mathematical notation after PDF text extraction.
_CORRUPTION_PATTERNS = {
    "replacement_char": re.compile("�"),
    "cid_glyph": re.compile(r"\(cid:\d+\)"),
    "private_use": re.compile("[-]"),
    "control_char": re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f]"),
}

EPISTEMIC_HEADER = """EPISTEMIC STATUS RULES (apply to everything below):
- [VERIFIED-LEAN] items were compiled by Lean 4.33.1 + Mathlib v4.33.1, audited against
  the human-reviewed challenge file, use only propext/Classical.choice/Quot.sound, and
  were re-checked by independent kernels. Human approval is a separate certification act.
- Current TECHNICALLY_VERIFIED certificates may support ongoing research before human
  signing, under their exact hypotheses. Conditional results never discharge their own premises.
- Research dossiers/notes are CONTEXT: they may contain established identities,
  classical theorems, target-equivalent criteria, conditional results, rejected arguments
  and unresolved conjectures. Do NOT treat any statement there as proved unless you
  can justify it independently.
- The targets named in the research programme and the final target are OPEN research targets.
"""


@dataclass
class DocumentText:
    name: str
    path: Path | None
    text: str
    sha256: str | None = None
    warnings: list[str] = field(default_factory=list)


def detect_corruption(text: str) -> list[str]:
    warnings = []
    for label, pat in _CORRUPTION_PATTERNS.items():
        n = len(pat.findall(text))
        if n:
            warnings.append(f"{label}: {n} occurrence(s) — mathematical notation may be corrupted")
    # Long runs of isolated single characters often indicate broken formula layout.
    singles = re.findall(r"(?:\b\S\b\s){12,}", text)
    if singles:
        warnings.append(f"fragmented_formula_layout: {len(singles)} suspicious run(s)")
    return warnings


def extract_pdf(path: Path) -> DocumentText:
    try:
        from pypdf import PdfReader
    except ImportError as exc:  # pragma: no cover - environment issue
        raise RuntimeError("pypdf is not installed; run .venv/bin/pip install -r requirements.txt") from exc
    data = path.read_bytes()
    reader = PdfReader(str(path))
    pages = []
    for i, page in enumerate(reader.pages):
        try:
            pages.append(f"\n[page {i + 1}]\n" + (page.extract_text() or ""))
        except Exception as exc:  # keep going; record the failure
            pages.append(f"\n[page {i + 1}: extraction failed: {exc}]\n")
    text = "".join(pages)
    doc = DocumentText(path.name, path, text, hashlib.sha256(data).hexdigest())
    doc.warnings = detect_corruption(text)
    if len(text.strip()) < 200:
        doc.warnings.append("very little text extracted (scanned PDF? OCR required)")
    return doc


class ContextBuilder:
    def __init__(self, root: Path, config: dict, memory: ResearchMemory):
        self.root = Path(root)
        self.cfg = config
        self.memory = memory
        self._docs: list[DocumentText] | None = None

    # ---- documents ----
    def document_status(self) -> list[dict]:
        rd = self.cfg["research_documents"]
        d = self.root / rd["directory"]
        return [{"name": n, "path": str(d / n), "present": (d / n).is_file()} for n in rd["priority"]]

    def load_documents(self) -> list[DocumentText]:
        if self._docs is not None:
            return self._docs
        rd = self.cfg["research_documents"]
        d = self.root / rd["directory"]
        docs: list[DocumentText] = []
        for name in rd["priority"]:  # highest-priority document first
            p = d / name
            if p.is_file():
                docs.append(extract_pdf(p) if p.suffix.lower() == ".pdf" else self._text_doc(p))
        for p in sorted(d.glob("*.pdf")):
            if p.name not in rd["priority"]:
                docs.append(extract_pdf(p))
        for name in rd.get("extra_context_files", []):
            p = self.root / name
            if p.is_file():
                t = p.read_text(encoding="utf-8", errors="replace")
                docs.append(DocumentText(name, p, t, hashlib.sha256(t.encode()).hexdigest(),
                                         detect_corruption(t)))
        self._docs = docs
        return docs

    @staticmethod
    def _text_doc(p: Path) -> DocumentText:
        t = p.read_text(encoding="utf-8", errors="replace")
        return DocumentText(p.name, p, t, hashlib.sha256(t.encode()).hexdigest(), detect_corruption(t))

    # ---- lean ----
    def verified_statements(self) -> str:
        f = self.root / self.cfg["lean"]["challenge_file"]
        if not f.is_file():
            return "(challenge file missing)"
        text = f.read_text(encoding="utf-8")
        stmts = re.findall(r"^theorem .*?:= sorry", text, flags=re.M | re.S)
        return "\n\n".join(s.replace(":= sorry", "") for s in stmts)

    def definitions_source(self) -> str:
        f = self.root / "HamiltonianQuantum" / "Definitions.lean"
        return f.read_text(encoding="utf-8") if f.is_file() else ""

    # ---- bundle ----
    def build(self, obligation: dict | None, budget: int | None = None) -> str:
        budget = budget or self.cfg["research_documents"]["max_context_chars"]
        parts = [EPISTEMIC_HEADER]
        if obligation:
            parts.append(f"CURRENT OBLIGATION {obligation['id']}: {obligation['title']}\n"
                         f"{obligation['statement']}\n"
                         + (f"Previously recorded obstruction: {obligation['obstruction']}\n"
                            if obligation.get("obstruction") else ""))
        parts.append("OPEN OBLIGATIONS:\n" + "\n".join(
            f"- {o['id']} [{o['status']}] {o['title']}" for o in self.memory.open_obligations()))
        parts.append("[VERIFIED-LEAN] audited statements (namespace HamiltonianQuantum):\n"
                     + self.verified_statements())
        parts.append("Lean definitions (HamiltonianQuantum/Definitions.lean):\n" + self.definitions_source())
        lemmas = self.memory.lemmas()
        if lemmas:
            parts.append("RESEARCH LEMMAS IN MEMORY:\n" + "\n".join(
                f"- {l['id']} [{l['status']}] {l['title']}: {l['statement'][:400]}" for l in lemmas[-30:]))
            objections = []
            for l in lemmas[-10:]:
                for r in self.memory.reviews(l["id"])[-1:]:
                    rv = r["review"]
                    objections.append(f"- {l['id']} rev{r['revision']} {rv['verdict']}: {rv['summary'][:500]}")
            if objections:
                parts.append("MOST RECENT REVIEWER VERDICTS:\n" + "\n".join(objections))
        rej = self.memory.rejected_directions()
        if rej:
            parts.append("REJECTED DIRECTIONS (do not retry without addressing the reason):\n" + "\n".join(
                f"- {r['title']}: {r['reason'][:400]}" for r in rej))
        head = "\n\n".join(parts)
        rd = self.cfg["research_documents"]
        priority = set(rd["priority"]) if rd.get("full_priority_documents", True) else set()
        docs = self.load_documents()
        # The priority dossiers are always included IN FULL (never truncated); the character
        # budget only limits the remaining context files.
        used = len(head) + sum(len(d.text) + 400 for d in docs if d.name in priority)
        remaining = max(0, budget - used)
        doc_parts = []
        for doc in docs:
            full = doc.name in priority
            if not full and remaining <= 400:
                doc_parts.append(f"NOTE: {doc.name} omitted (context budget {budget:,} chars reached)")
                continue
            warn = ("  WARNING: " + "; ".join(doc.warnings) + "\n") if doc.warnings else ""
            chunk = doc.text if full else doc.text[: remaining - 400]
            cut = "" if len(chunk) == len(doc.text) else f" [TRUNCATED to {len(chunk):,}/{len(doc.text):,} chars]"
            doc_parts.append(f"=== DOCUMENT (context, not trusted): {doc.name} sha256={doc.sha256}{cut}\n"
                             f"{warn}{chunk}")
            if not full:
                remaining -= len(chunk) + 400
        missing = [d["path"] for d in self.document_status() if not d["present"]]
        if missing:
            doc_parts.append("NOTE: the following research dossiers are missing and were NOT read:\n"
                             + "\n".join(missing))
        return head + "\n\n" + "\n\n".join(doc_parts)
