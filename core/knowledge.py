"""Persistent research knowledge base (state/knowledge.db) with hybrid retrieval.

Derived data only: it can always be rebuilt (`--reindex`) from the documents, the Lean
sources and the research database, which it never modifies.

Tables: documents (versions + SHA-256), pages (extracted text, kept verbatim), chunks
(math-aware, parent/child, epistemic status), chunks_fts (FTS5), embeddings (keyed by the
hash of the embedded text + model, so unchanged chunks are never re-embedded), anchors,
edges (dependency graph), graph_issues (cycles), index_runs (statistics).
"""
from __future__ import annotations

import json
import math
import re
import sqlite3
import time
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path

import numpy as np

from core.embeddings import configured_name, make_embedder
from core.rag_ingest import (_EQ_REF, _SEC_REF, _TYPED_REF, ENV_TYPES, chunk_document, chunk_lean, content_hash,
                             extract, normalise_for_symbols, sha256_bytes, symbol_key)

SCHEMA = """
CREATE TABLE IF NOT EXISTS documents (
    id INTEGER PRIMARY KEY AUTOINCREMENT, path TEXT NOT NULL, name TEXT NOT NULL, sha256 TEXT NOT NULL,
    version INTEGER NOT NULL, kind TEXT NOT NULL, pages INTEGER NOT NULL, chars INTEGER NOT NULL,
    warnings TEXT NOT NULL, status TEXT NOT NULL, duplicate_of INTEGER, indexed_at TEXT NOT NULL,
    extract_seconds REAL NOT NULL);
CREATE TABLE IF NOT EXISTS pages (
    document_id INTEGER NOT NULL, page_no INTEGER NOT NULL, text TEXT NOT NULL, warnings TEXT NOT NULL,
    PRIMARY KEY (document_id, page_no));
CREATE TABLE IF NOT EXISTS chunks (
    id TEXT PRIMARY KEY, document_id INTEGER, source TEXT NOT NULL, source_ref TEXT NOT NULL,
    key TEXT NOT NULL, parent_id TEXT, kind TEXT NOT NULL, label TEXT, section TEXT, title TEXT,
    page_start INTEGER, page_end INTEGER, ord INTEGER NOT NULL, content TEXT NOT NULL, lead TEXT,
    topic TEXT, epistemic TEXT NOT NULL, tags TEXT NOT NULL, trusted INTEGER NOT NULL,
    proof_status TEXT, verification_status TEXT, lean_refs TEXT, symbols TEXT NOT NULL,
    refs TEXT NOT NULL, anchors TEXT NOT NULL, warnings TEXT NOT NULL, content_hash TEXT NOT NULL,
    embed_hash TEXT NOT NULL, duplicate_of TEXT, current INTEGER NOT NULL, created_at TEXT NOT NULL);
CREATE INDEX IF NOT EXISTS chunks_current ON chunks(current, duplicate_of);
CREATE INDEX IF NOT EXISTS chunks_hash ON chunks(content_hash);
CREATE VIRTUAL TABLE IF NOT EXISTS chunks_fts USING fts5(
    chunk_id UNINDEXED, label, title, content, tokenize='unicode61 remove_diacritics 2');
CREATE TABLE IF NOT EXISTS embeddings (
    embed_hash TEXT NOT NULL, model TEXT NOT NULL, dim INTEGER NOT NULL, vector BLOB NOT NULL,
    created_at TEXT NOT NULL, PRIMARY KEY (embed_hash, model));
CREATE TABLE IF NOT EXISTS anchors (anchor TEXT NOT NULL, document_id INTEGER, chunk_id TEXT NOT NULL);
CREATE INDEX IF NOT EXISTS anchors_a ON anchors(anchor);
CREATE TABLE IF NOT EXISTS edges (src TEXT NOT NULL, dst TEXT NOT NULL, kind TEXT NOT NULL,
    PRIMARY KEY (src, dst, kind));
CREATE TABLE IF NOT EXISTS graph_issues (id INTEGER PRIMARY KEY AUTOINCREMENT, kind TEXT NOT NULL,
    nodes TEXT NOT NULL, detail TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS index_runs (id INTEGER PRIMARY KEY AUTOINCREMENT, started_at TEXT NOT NULL,
    seconds REAL NOT NULL, stats TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
"""
# Bump when chunking/classification logic changes: unchanged documents are then re-chunked once.
CHUNKER_VERSION = "4"

TRUSTED_EPISTEMIC = {"formally_verified", "lean_definition"}
# Function words ignored by the lexical (FTS5) leg: queries are often English while the dossiers are
# Vietnamese, so matching such words only adds noise.
STOPWORDS = set("""a an the of to in on for and or is are be by with as at from that this these those it its
into via than then not no does do can must may when what which how why we our us all any each every
và là của cho với các những một được có không trong khi thì này đó để theo từ trên dưới như đã sẽ
""".split())
DEP_EDGE_KINDS = ("refers_to", "uses_symbol", "depends_on", "uses_definition", "proves")


def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


@dataclass
class Item:
    chunk: dict
    score: float
    reason: str                    # semantic | lexical | hybrid | dependency | parent | request
    tokens: int
    via: str | None = None         # for dependencies: the chunk that required it


@dataclass
class Retrieval:
    query: str
    items: list[Item] = field(default_factory=list)
    omitted: list[tuple[str, str]] = field(default_factory=list)   # (dependency id, required by)
    budget: int = 0
    tokens: int = 0
    latency_ms: float = 0.0
    dependency_total: int = 0
    dependency_included: int = 0

    @property
    def dependency_coverage(self) -> float:
        return 1.0 if not self.dependency_total else self.dependency_included / self.dependency_total


class KnowledgeBase:
    def __init__(self, root: Path, cfg: dict, embedder=None):
        self.root = Path(root)
        self.cfg = cfg
        self.rcfg = cfg["rag"]
        db = self.rcfg.get("database", "state/knowledge.db")
        self.path = db if db == ":memory:" else (Path(db) if Path(db).is_absolute() else self.root / db)
        if db != ":memory:":
            Path(self.path).parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(self.path))
        self.conn.row_factory = sqlite3.Row
        self.conn.executescript(SCHEMA)
        self.conn.commit()
        self._embedder = embedder
        self.embedder_warning: str | None = None
        self._matrix: tuple[list[str], np.ndarray] | None = None

    # ------------------------------------------------------------------ basics
    @property
    def embedder(self):
        if self._embedder is None:
            self._embedder, self.embedder_warning = make_embedder(self.rcfg.get("embedding", {}), self.root)
        return self._embedder

    def model_name(self) -> str:
        """Embedding model name without loading the model unless it is already loaded."""
        return self._embedder.name if self._embedder is not None else configured_name(self.rcfg.get("embedding", {}))

    def tokens(self, text: str) -> int:
        return math.ceil(len(text) / float(self.rcfg.get("chars_per_token", 3.0)))

    def close(self) -> None:
        self.conn.close()

    def _rel(self, p: Path) -> str:
        try:
            return str(p.resolve().relative_to(self.root.resolve()))
        except ValueError:
            return str(p)

    def reset(self, drop_embeddings: bool = False) -> None:
        """Drop derived data (documents, chunks, graph) — research history is untouched. The
        embedding cache is content-addressed (hash of embedded text + model) and is KEPT unless
        `drop_embeddings`, so a full re-chunk only embeds texts that actually changed."""
        tables = ["documents", "pages", "chunks", "chunks_fts", "anchors", "edges", "graph_issues", "meta"]
        if drop_embeddings:
            tables.append("embeddings")
        for t in tables:
            self.conn.execute(f"DELETE FROM {t}")
        self.conn.commit()
        self._matrix = None

    # ------------------------------------------------------------------ sources
    def document_paths(self) -> list[Path]:
        src = self.rcfg.get("sources", {})
        rd = self.cfg["research_documents"]
        ddir = self.root / src.get("documents", rd["directory"])
        paths: list[Path] = [ddir / n for n in rd["priority"] if (ddir / n).is_file()]
        if ddir.is_dir():
            for p in sorted(ddir.iterdir()):
                if p.suffix.lower() in (".pdf", ".md", ".tex", ".txt") and p not in paths and p.name != "README.md":
                    paths.append(p)
        for extra in src.get("extra", []) + src.get("lean", []):
            p = self.root / extra
            if p.is_file():
                paths.append(p)
        return paths

    # ------------------------------------------------------------------ indexing
    def index(self, memory=None, force: bool = False) -> dict:
        t0 = time.perf_counter()
        st = {"docs_scanned": 0, "docs_unchanged": 0, "docs_reparsed": 0, "docs_duplicate": 0, "docs_missing": 0,
              "chunks_new": 0, "chunks_duplicate": 0, "memory_records_new": 0, "memory_records_unchanged": 0,
              "embeddings_new": 0, "embeddings_reused": 0, "extract_seconds": 0.0, "embed_seconds": 0.0}
        verified = self._verified_lean_names(memory)
        row = self.conn.execute("SELECT value FROM meta WHERE key='chunker_version'").fetchone()
        if not row or row["value"] != CHUNKER_VERSION:
            force = True
            st["rechunk_reason"] = f"chunker version {row['value'] if row else 'none'} -> {CHUNKER_VERSION}"
        seen: set[str] = set()
        for path in self.document_paths():
            st["docs_scanned"] += 1
            rel = self._rel(path)
            seen.add(rel)
            sha = sha256_bytes(path.read_bytes())
            cur = self.conn.execute("SELECT * FROM documents WHERE path=? AND status='current'", (rel,)).fetchone()
            if cur and cur["sha256"] == sha and not force:
                st["docs_unchanged"] += 1
                continue
            dup = self.conn.execute("SELECT id, path FROM documents WHERE sha256=? AND path<>? AND status='current'",
                                    (sha, rel)).fetchone()
            t1 = time.perf_counter()
            doc = extract(path)
            st["extract_seconds"] += time.perf_counter() - t1
            if cur:
                self._retire_document(cur["id"], "superseded")
            version = (self.conn.execute("SELECT MAX(version) FROM documents WHERE path=?", (rel,)).fetchone()[0] or 0) + 1
            status = "duplicate" if dup else "current"
            doc_id = self.conn.execute(
                "INSERT INTO documents (path,name,sha256,version,kind,pages,chars,warnings,status,duplicate_of,"
                "indexed_at,extract_seconds) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                (rel, doc.name, sha, version, doc.kind, len(doc.pages), sum(len(p.text) for p in doc.pages),
                 json.dumps(doc.warnings, ensure_ascii=False), status, dup["id"] if dup else None, _now(),
                 time.perf_counter() - t1)).lastrowid
            self.conn.executemany("INSERT INTO pages VALUES (?,?,?,?)",
                                  [(doc_id, p.number, p.text, json.dumps(p.warnings, ensure_ascii=False))
                                   for p in doc.pages])
            if dup:
                st["docs_duplicate"] += 1
                continue
            chunking = self.rcfg.get("chunking", {})
            chunks = (chunk_lean(doc, verified) if doc.kind == "lean"
                      else chunk_document(doc, chunking.get("max_chars", 1800), chunking.get("child_chars", 1200),
                                          chunking.get("lead_chars", 450)))
            for c in chunks:
                st["chunks_new"] += 1
                st["chunks_duplicate"] += self._insert_chunk(
                    f"d{doc_id}:{c.key}", doc_id, doc.kind if doc.kind != "markdown" else "markdown", rel, c,
                    parent_id=f"d{doc_id}:{c.parent_key}" if c.parent_key else None)
            st["docs_reparsed"] += 1
        for row in self.conn.execute("SELECT id, path FROM documents WHERE status='current'").fetchall():
            if row["path"] not in seen:
                self._retire_document(row["id"], "missing")
                st["docs_missing"] += 1
        self._refresh_lean_status(verified)
        if memory is not None:
            self._index_memory(memory, st)
        self.conn.commit()
        self._rebuild_edges()
        t2 = time.perf_counter()
        self._embed_missing(st)
        st["embed_seconds"] = time.perf_counter() - t2
        self._detect_cycles()
        st["seconds"] = round(time.perf_counter() - t0, 3)
        st["embedder"] = self.model_name()
        if self.embedder_warning:
            st["embedder_warning"] = self.embedder_warning
        self.conn.execute("INSERT OR REPLACE INTO meta VALUES ('chunker_version', ?)", (CHUNKER_VERSION,))
        self.conn.execute("INSERT INTO index_runs (started_at, seconds, stats) VALUES (?,?,?)",
                          (_now(), st["seconds"], json.dumps(st)))
        self.conn.commit()
        self._matrix = None
        self._norm_cache = None
        return st

    def _retire_document(self, doc_id: int, status: str) -> None:
        ids = [r[0] for r in self.conn.execute("SELECT id FROM chunks WHERE document_id=?", (doc_id,))]
        self.conn.execute("UPDATE documents SET status=? WHERE id=?", (status, doc_id))
        self.conn.execute("UPDATE chunks SET current=0 WHERE document_id=?", (doc_id,))
        self.conn.executemany("DELETE FROM chunks_fts WHERE chunk_id=?", [(i,) for i in ids])

    def _embed_text(self, c) -> str:
        head = " · ".join(x for x in (c.label, c.title) if x)
        lead = f"\n[context] {c.lead}" if c.lead else ""
        return f"{head}{lead}\n{c.content}"[: int(self.rcfg.get("embed_max_chars", 4000))]

    def _insert_chunk(self, cid: str, doc_id: int | None, source: str, source_ref: str, c, parent_id=None,
                      trusted: bool | None = None, extra: dict | None = None) -> int:
        """Insert a chunk; returns 1 if it duplicates a current chunk of another source."""
        chash = content_hash(c.content)
        dup = self.conn.execute("SELECT id FROM chunks WHERE content_hash=? AND current=1 AND duplicate_of IS NULL "
                                "AND id<>? LIMIT 1", (chash, cid)).fetchone()
        trusted = (c.epistemic in TRUSTED_EPISTEMIC) if trusted is None else trusted
        extra = extra or {}
        self.conn.execute("DELETE FROM chunks WHERE id=?", (cid,))
        self.conn.execute(
            "INSERT INTO chunks (id,document_id,source,source_ref,key,parent_id,kind,label,section,title,page_start,"
            "page_end,ord,content,lead,topic,epistemic,tags,trusted,proof_status,verification_status,lean_refs,symbols,"
            "refs,anchors,warnings,content_hash,embed_hash,duplicate_of,current,created_at) VALUES "
            "(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (cid, doc_id, source, source_ref, c.key, parent_id, c.kind, c.label, c.section, c.title, c.page_start,
             c.page_end, c.order, c.content, c.lead, extra.get("topic"), c.epistemic, json.dumps(c.tags),
             int(bool(trusted)), extra.get("proof_status"), extra.get("verification_status"),
             json.dumps(extra.get("lean_refs", [])), json.dumps(c.symbols), json.dumps(c.refs),
             json.dumps(c.anchors), json.dumps(c.warnings, ensure_ascii=False), chash,
             content_hash(self._embed_text(c)), dup["id"] if dup else None, 1, _now()))
        self.conn.execute("DELETE FROM anchors WHERE chunk_id=?", (cid,))
        self.conn.executemany("INSERT INTO anchors VALUES (?,?,?)", [(a, doc_id, cid) for a in c.anchors])
        self.conn.execute("DELETE FROM chunks_fts WHERE chunk_id=?", (cid,))
        if not dup:
            self.conn.execute("INSERT INTO chunks_fts (chunk_id,label,title,content) VALUES (?,?,?,?)",
                              (cid, c.label or "", c.title or "", c.content))
        return 1 if dup else 0

    def _verified_lean_names(self, memory) -> set[str]:
        if memory is None:
            return set()
        names = set()
        for l in memory.lemmas("FORMALLY_VERIFIED"):
            names.update(json.loads(l.get("lean_theorems") or "[]") or [l["id"]])
        return names

    def _refresh_lean_status(self, verified: set[str]) -> None:
        for row in self.conn.execute("SELECT id, label FROM chunks WHERE kind='lean_theorem' AND current=1").fetchall():
            ok = row["label"] in verified
            self.conn.execute("UPDATE chunks SET epistemic=?, trusted=? WHERE id=?",
                              ("formally_verified" if ok else "lean_statement_unverified", int(ok), row["id"]))

    # ------------------------------------------------------------------ research memory
    def _index_memory(self, memory, st: dict) -> None:
        from core.rag_ingest import Chunk
        records: list[tuple[str, Chunk, dict]] = []
        status_epi = {"FORMALLY_VERIFIED": "formally_verified", "REJECTED": "rejected_or_obstruction",
                      "GAP_FOUND": "gap_found", "INFORMALLY_PROVED": "ai_reviewed_unverified"}
        for l in memory.lemmas():
            if "." in l["id"]:                     # trusted-library rows are covered by the Lean sources
                continue
            rev = memory.latest_revision(l["id"])
            p = rev["proposal"] if rev else {}
            epi = status_epi.get(l["status"], "generated_hypothesis")
            assumptions = "\n".join(f"- ({a['kind']}) {a['text']}" for a in p.get("assumptions", []))
            stmt = (f"Research lemma {l['id']} [{l['status']}] — {l['title']}\nStatement: {l['statement']}\n"
                    f"Assumptions:\n{assumptions or '- none listed'}\nClassification: {l['classification']}\n"
                    f"Depends on: {', '.join(p.get('depends_on', [])) or '-'}\nLean: {l.get('lean_theorems') or '-'}")
            records.append((f"mem:lemma:{l['id']}", Chunk(f"lemma:{l['id']}", "research_lemma", None, l["title"],
                            l["id"], 0, 0, stmt, anchors=[f"lemma:{l['id']}"], epistemic=epi),
                            {"proof_status": l["status"], "lean_refs": json.loads(l.get("lean_theorems") or "[]"),
                             "parent": None, "depends": p.get("depends_on", []), "obligation": l.get("obligation_id")}))
            if p.get("proof"):
                records.append((f"mem:proof:{l['id']}", Chunk(f"proof:{l['id']}", "proof", None, l["title"],
                                f"Proof of {l['id']}", 0, 0, f"Proof of {l['id']} (rev {rev['revision']}):\n{p['proof']}",
                                epistemic=epi), {"parent": f"mem:lemma:{l['id']}", "proof_status": l["status"]}))
            for r in memory.reviews(l["id"]):
                rv = r["review"]
                obj = "\n".join(f"- [{o['severity']}] {o['location']}: {o['issue']}" for o in rv["objections"])
                text = (f"Review of {l['id']} rev{r['revision']}: verdict {rv['verdict']}"
                        f"{' (reformulates target)' if rv.get('reformulates_target') else ''}\n{rv['summary']}\n"
                        f"Objections:\n{obj or '- none'}\nCounterexamples: {'; '.join(rv['counterexamples']) or '-'}\n"
                        f"Hidden assumptions: {'; '.join(rv['hidden_assumptions']) or '-'}")
                records.append((f"mem:review:{r['id']}", Chunk(f"review:{r['id']}", "review", None, l["title"],
                                f"Review {l['id']} rev{r['revision']}", 0, 0, text,
                                epistemic="reviewer_objection" if rv["verdict"] != "VALID" else "reviewer_assessment"),
                                {"parent": f"mem:lemma:{l['id']}"}))
        for o in memory._all("SELECT * FROM obligations ORDER BY priority"):
            text = f"Obligation {o['id']} [{o['status']}] — {o['title']}\n{o['statement']}"
            if o.get("obstruction"):
                text += f"\nRecorded obstruction: {o['obstruction']}"
            records.append((f"mem:obligation:{o['id']}", Chunk(f"obligation:{o['id']}", "obligation", None, o["title"],
                            o["id"], 0, 0, text, anchors=[f"obligation:{o['id']}"], epistemic="open_problem"), {}))
        for rd in memory.rejected_directions():
            records.append((f"mem:rejected:{rd['id']}", Chunk(f"rejected:{rd['id']}", "rejected_direction", None,
                            rd["title"], "Rejected direction", 0, 0, f"Rejected direction: {rd['title']}\n{rd['reason']}",
                            epistemic="rejected_or_obstruction"), {"parent": None}))
        if hasattr(memory, "external_audits"):
            from core.external_audit import report_summary
            for a in memory.external_audits():
                if a["status"] != "IMPORTED" or not a.get("report"):
                    continue
                text = report_summary(json.loads(a["report"]), max_items=12)
                records.append((f"mem:extaudit:{a['audit_id']}", Chunk(
                    f"extaudit:{a['audit_id']}", "external_audit", None, a["lemma_id"],
                    f"External audit {a['lemma_id']} rev{a['revision']}", 0, 0, text,
                    anchors=[f"audit:{a['audit_id']}"], epistemic="external_auditor_finding"),
                    {"parent": f"mem:lemma:{a['lemma_id']}"}))
        for cid, c, extra in records:
            row = self.conn.execute("SELECT content_hash, epistemic FROM chunks WHERE id=?", (cid,)).fetchone()
            if row and row["content_hash"] == content_hash(c.content) and row["epistemic"] == c.epistemic:
                st["memory_records_unchanged"] += 1
                continue
            self._insert_chunk(cid, None, "research_db", "state/research.db", c, parent_id=extra.get("parent"),
                               trusted=c.epistemic == "formally_verified", extra=extra)
            self.conn.execute("UPDATE chunks SET lean_refs=?, topic=? WHERE id=?",
                              (json.dumps(extra.get("lean_refs", [])),
                               json.dumps({"depends": extra.get("depends", []), "obligation": extra.get("obligation")}),
                               cid))
            st["memory_records_new"] += 1

    # ------------------------------------------------------------------ graph
    def _current(self) -> list[sqlite3.Row]:
        return self.conn.execute("SELECT * FROM chunks WHERE current=1").fetchall()

    def _rebuild_edges(self) -> None:
        self.conn.execute("DELETE FROM edges")
        rows = self._current()
        by_id = {r["id"]: r for r in rows}
        edges: set[tuple[str, str, str]] = set()
        anchor_map: dict[tuple[int | None, str], list[sqlite3.Row]] = {}
        for a in self.conn.execute("SELECT a.anchor, a.document_id, a.chunk_id FROM anchors a "
                                   "JOIN chunks c ON c.id=a.chunk_id WHERE c.current=1").fetchall():
            anchor_map.setdefault((a["document_id"], a["anchor"]), []).append(by_id[a["chunk_id"]])
        smallest = lambda rs: min(rs, key=lambda r: len(r["content"]))  # noqa: E731
        sym_def: dict[tuple[int | None, str], sqlite3.Row] = {}
        for r in sorted(rows, key=lambda r: (r["document_id"] or 0, r["ord"], len(r["content"]))):
            for s in json.loads(r["symbols"]):
                sym_def.setdefault((r["document_id"], s), r)
        lean_short = {}
        for r in rows:
            if r["kind"] in ("lean_definition", "lean_theorem") and r["title"]:
                lean_short[r["title"]] = r["id"]
        for r in rows:
            if r["parent_id"] and r["parent_id"] in by_id:
                edges.add((r["id"], r["parent_id"], "part_of"))
                if r["kind"] == "proof":
                    edges.add((r["id"], r["parent_id"], "proves"))
            for ref in json.loads(r["refs"]):
                targets = anchor_map.get((r["document_id"], ref))
                if targets:
                    t = smallest(targets)
                    # skip self/parent and the section's own children (their text is inside the section)
                    if t["id"] not in (r["id"], r["parent_id"]) and t["parent_id"] != r["id"]:
                        edges.add((r["id"], t["id"], "refers_to"))
            if r["document_id"] is not None:
                text = normalise_for_symbols(r["content"])
                for (doc_id, sym), d in sym_def.items():
                    if doc_id == r["document_id"] and d["id"] not in (r["id"], r["parent_id"]) and \
                            d["parent_id"] != r["id"] and \
                            re.search(rf"(?<![A-Za-z0-9]){re.escape(sym)}(?![A-Za-z0-9])", text):
                        edges.add((r["id"], d["id"], "uses_symbol"))
            if r["kind"] in ("lean_definition", "lean_theorem"):
                for short, did in lean_short.items():
                    if did != r["id"] and re.search(rf"(?<![\w.]){re.escape(short)}(?![\w'])", r["content"]):
                        edges.add((r["id"], did, "uses_definition"))
            if r["source"] == "research_db":
                topic = json.loads(r["topic"] or "{}") if r["topic"] else {}
                if topic.get("obligation") and f"mem:obligation:{topic['obligation']}" in by_id:
                    edges.add((r["id"], f"mem:obligation:{topic['obligation']}", "addresses"))
                for name in json.loads(r["lean_refs"] or "[]"):
                    for cand in (f"lean:{name}",):
                        for t in anchor_map.get((None, cand), []) + [x for k, v in anchor_map.items()
                                                                     if k[1] == cand for x in v]:
                            edges.add((r["id"], t["id"], "formalized_by"))
                for dep in topic.get("depends", []):
                    short = dep.split(".")[-1]
                    if short in lean_short:
                        edges.add((r["id"], lean_short[short], "depends_on"))
        self.conn.executemany("INSERT OR IGNORE INTO edges VALUES (?,?,?)", sorted(edges))
        self.conn.commit()

    def _detect_cycles(self) -> None:
        """Tarjan SCC on dependency edges; every non-trivial SCC is recorded for investigation."""
        self.conn.execute("DELETE FROM graph_issues")
        adj: dict[str, list[str]] = {}
        q = f"SELECT src, dst FROM edges WHERE kind IN ({','.join('?' * len(DEP_EDGE_KINDS))})"
        for e in self.conn.execute(q, DEP_EDGE_KINDS):
            adj.setdefault(e["src"], []).append(e["dst"])
        index, low, on, stack, out = {}, {}, set(), [], []
        counter = [0]

        def strong(v: str) -> None:
            work = [(v, iter(adj.get(v, [])))]
            index[v] = low[v] = counter[0]; counter[0] += 1
            stack.append(v); on.add(v)
            while work:
                node, it = work[-1]
                nxt = next(it, None)
                if nxt is not None:
                    if nxt not in index:
                        index[nxt] = low[nxt] = counter[0]; counter[0] += 1
                        stack.append(nxt); on.add(nxt)
                        work.append((nxt, iter(adj.get(nxt, []))))
                    elif nxt in on:
                        low[node] = min(low[node], index[nxt])
                else:
                    work.pop()
                    if work:
                        low[work[-1][0]] = min(low[work[-1][0]], low[node])
                    if low[node] == index[node]:
                        comp = []
                        while True:
                            w = stack.pop(); on.discard(w); comp.append(w)
                            if w == node:
                                break
                        if len(comp) > 1:
                            out.append(comp)
        for v in list(adj):
            if v not in index:
                strong(v)
        for comp in out:
            self.conn.execute("INSERT INTO graph_issues (kind, nodes, detail) VALUES (?,?,?)",
                              ("cycle", json.dumps(sorted(comp)), "circular dependency among chunks — investigate"))
        self.conn.commit()

    # ------------------------------------------------------------------ embeddings
    def _missing_embeddings(self, model: str) -> list[sqlite3.Row]:
        return self.conn.execute(
            "SELECT c.embed_hash, c.label, c.title, c.lead, c.content FROM chunks c WHERE c.current=1 AND "
            "c.duplicate_of IS NULL AND NOT EXISTS (SELECT 1 FROM embeddings e WHERE e.embed_hash=c.embed_hash "
            "AND e.model=?) GROUP BY c.embed_hash", (model,)).fetchall()

    def _embed_missing(self, st: dict) -> None:
        model = self.model_name()
        rows = self._missing_embeddings(model)          # cheap check: the model is not loaded if nothing is missing
        if rows and self.embedder.name != model:        # loading revealed a fallback model
            model = self.embedder.name
            rows = self._missing_embeddings(model)
        total = self.conn.execute("SELECT COUNT(DISTINCT embed_hash) FROM chunks WHERE current=1 AND "
                                  "duplicate_of IS NULL").fetchone()[0]
        st["embeddings_reused"] = total - len(rows)
        if not rows:
            return
        from types import SimpleNamespace
        texts = [self._embed_text(SimpleNamespace(label=r["label"], title=r["title"], lead=r["lead"],
                                                  content=r["content"])) for r in rows]
        vecs = self.embedder.embed(texts)
        self.conn.executemany("INSERT OR REPLACE INTO embeddings VALUES (?,?,?,?,?)",
                              [(r["embed_hash"], model, int(v.shape[0]), v.astype(np.float32).tobytes(), _now())
                               for r, v in zip(rows, vecs)])
        st["embeddings_new"] = len(rows)
        self.conn.commit()

    def _load_matrix(self) -> tuple[list[str], np.ndarray]:
        if self._matrix is None:
            model = self.embedder.name
            rows = self.conn.execute(
                "SELECT c.id, e.vector, e.dim FROM chunks c JOIN embeddings e ON e.embed_hash=c.embed_hash AND "
                "e.model=? WHERE c.current=1 AND c.duplicate_of IS NULL ORDER BY c.id", (model,)).fetchall()
            ids = [r["id"] for r in rows]
            mat = (np.vstack([np.frombuffer(r["vector"], dtype=np.float32) for r in rows])
                   if rows else np.zeros((0, 1), dtype=np.float32))
            self._matrix = (ids, mat)
        return self._matrix

    # ------------------------------------------------------------------ retrieval
    def chunk(self, cid: str) -> dict | None:
        r = self.conn.execute("SELECT * FROM chunks WHERE id=?", (cid,)).fetchone()
        return dict(r) if r else None

    def _semantic(self, query: str, k: int) -> list[tuple[str, float]]:
        ids, mat = self._load_matrix()
        if not ids:
            return []
        qv = self.embedder.embed([query])[0]
        scores = mat @ qv
        top = np.argsort(-scores)[:k]
        return [(ids[i], float(scores[i])) for i in top]

    def _lexical(self, query: str, k: int) -> list[tuple[str, float]]:
        terms = [t for t in re.findall(r"\w{2,}", query.lower()) if t not in STOPWORDS][:24]
        if not terms:
            return []
        expr = " OR ".join('"' + t.replace('"', '') + '"' for t in terms)
        try:
            rows = self.conn.execute("SELECT chunk_id, bm25(chunks_fts) AS s FROM chunks_fts WHERE chunks_fts MATCH ? "
                                     "ORDER BY s LIMIT ?", (expr, k)).fetchall()
        except sqlite3.OperationalError:
            return []
        return [(r["chunk_id"], -float(r["s"])) for r in rows]

    _NOTATION = re.compile(r"[A-Za-zΑ-Ωα-ω](?:_\{[^}\s]{1,8}\}|_[A-Za-z0-9]{1,3}|\([A-Za-z0-9,]{1,6}\))")

    def _exact(self, query: str, k: int) -> list[tuple[str, float]]:
        """Exact notation matching, which FTS5 tokenisation cannot do: anchors named in the
        query (equation numbers, Definition/Proposition labels, §sections, Lean names) and
        mathematical symbols (E_d, T_d, W(k), S_{d,e}); defining chunks rank above users."""
        scores: dict[str, float] = {}
        anchors = [f"eq:{m.group(1)}" for m in _EQ_REF.finditer(query)]
        anchors += [f"{ENV_TYPES[m.group(1).lower()]}:{m.group(2)}" for m in _TYPED_REF.finditer(query)]
        anchors += [f"sec:{m.group(1)}" for m in _SEC_REF.finditer(query)]
        for tok in re.findall(r"[A-Za-z_][\w.']+", query):
            for row in self.conn.execute("SELECT a.chunk_id FROM anchors a JOIN chunks c ON c.id=a.chunk_id WHERE "
                                         "c.current=1 AND c.duplicate_of IS NULL AND (a.anchor=? OR a.anchor LIKE ?)",
                                         (f"lean:{tok}", f"lean:%.{tok}")):
                scores[row[0]] = scores.get(row[0], 0.0) + 3.0
        for a in anchors:
            for row in self.conn.execute("SELECT a.chunk_id, length(c.content) n FROM anchors a JOIN chunks c ON "
                                         "c.id=a.chunk_id WHERE a.anchor=? AND c.current=1 AND c.duplicate_of IS NULL "
                                         "ORDER BY n", (a,)):
                scores[row[0]] = scores.get(row[0], 0.0) + 3.0
        keys = {symbol_key(m.group(0)) for m in self._NOTATION.finditer(query)}
        keys = {key for key in keys if len(key) >= 2}
        if keys:
            if getattr(self, "_norm_cache", None) is None:
                self._norm_cache = [(r["id"], normalise_for_symbols(r["content"]), set(json.loads(r["symbols"])))
                                    for r in self.conn.execute("SELECT id, content, symbols FROM chunks WHERE current=1 "
                                                               "AND duplicate_of IS NULL")]
            for cid, text, defined in self._norm_cache:
                for key in keys:
                    hits = len(re.findall(rf"(?<![A-Za-z0-9]){re.escape(key)}(?![A-Za-z0-9])", text))
                    if hits:
                        scores[cid] = scores.get(cid, 0.0) + (2.0 if key in defined else 0.0) + min(hits, 5) * 0.2
        return sorted(scores.items(), key=lambda x: -x[1])[:k]

    def dependencies(self, cid: str, depth: int = 2) -> list[str]:
        """Required context for a chunk: parent (for children), referenced anchors, defining
        chunks of used symbols, Lean definitions — transitively up to `depth`."""
        out: list[str] = []
        frontier = [cid]
        for level in range(depth):
            nxt = []
            kinds = ("'refers_to','uses_symbol','depends_on','uses_definition','proves','part_of'" if level == 0
                     else "'refers_to','depends_on','uses_definition','proves'")   # symbols/parents: one hop only
            for c in frontier:
                for e in self.conn.execute(f"SELECT dst, kind FROM edges WHERE src=? AND kind IN ({kinds})", (c,)):
                    if e["dst"] not in out and e["dst"] != cid:
                        out.append(e["dst"])
                        nxt.append(e["dst"])
            frontier = nxt
        return out

    def rank(self, query: str, *, kinds: list[str] | None = None, epistemic: list[str] | None = None,
             trusted_only: bool = False, k_semantic: int | None = None, k_lexical: int | None = None,
             use_semantic: bool = True, use_lexical: bool = True) -> list[tuple[float, dict, str]]:
        """Hybrid ranking (reciprocal-rank fusion of semantic + FTS5 lexical) with metadata filters."""
        ks = k_semantic or self.rcfg.get("k_semantic", 24)
        kl = k_lexical or self.rcfg.get("k_lexical", 24)
        sem = self._semantic(query, ks) if use_semantic else []
        lex = self._lexical(query, kl) if use_lexical else []
        exa = self._exact(query, kl) if use_lexical else []
        rrf: dict[str, float] = {}
        src: dict[str, set[str]] = {}
        weights = self.rcfg.get("fusion_weights", {"semantic": 1.0, "lexical": 0.5, "exact": 1.5})
        k_rrf = float(self.rcfg.get("rrf_k", 60))
        for lst, name in ((sem, "semantic"), (lex, "lexical"), (exa, "exact")):
            w = float(weights.get(name, 1.0))
            for rank, (cid, _) in enumerate(lst):
                rrf[cid] = rrf.get(cid, 0.0) + w / (k_rrf + rank)
                src.setdefault(cid, set()).add(name)
        kind_w = {"definition": 1.15, "assumption": 1.1, "theorem": 1.1, "lemma": 1.1, "proposition": 1.1,
                  "identity": 1.05, "proof": 0.95, "section": 1.0, "review": 0.9}
        ranked = []
        for cid, s in rrf.items():
            c = self.chunk(cid)
            if not c or not c["current"] or c["duplicate_of"]:
                continue
            if kinds and c["kind"] not in kinds:
                continue
            if epistemic and c["epistemic"] not in epistemic:
                continue
            if trusted_only and not c["trusted"]:
                continue
            ranked.append((s * kind_w.get(c["kind"], 1.0), c, "hybrid" if len(src[cid]) > 1 else next(iter(src[cid]))))
        ranked.sort(key=lambda x: -x[0])
        return ranked

    def retrieve(self, query: str, budget_tokens: int, *, exclude: set[str] | None = None,
                 kinds: list[str] | None = None, epistemic: list[str] | None = None, trusted_only: bool = False,
                 k_semantic: int | None = None, k_lexical: int | None = None, expand: bool = True) -> Retrieval:
        t0 = time.perf_counter()
        exclude = exclude or set()
        res = Retrieval(query, budget=budget_tokens)
        ranked = self.rank(query, kinds=kinds, epistemic=epistemic, trusted_only=trusted_only,
                           k_semantic=k_semantic, k_lexical=k_lexical)
        chosen: dict[str, Item] = {}
        used = 0

        def covered(c: dict) -> bool:
            """Already selected, already sent, or contained in a selected ancestor section."""
            if c["id"] in chosen or c["id"] in exclude:
                return True
            pid, hops = c["parent_id"], 0
            while pid and hops < 4:
                if pid in chosen or pid in exclude:
                    return True
                p = self.chunk(pid)
                pid, hops = (p["parent_id"] if p else None), hops + 1
            return False

        def cost(c: dict) -> int:
            return self.tokens(self._render_chunk(c))

        skipped = 0
        for score, c, reason in ranked:
            if used >= budget_tokens:
                break
            if covered(c):
                continue
            need, parent_opt, ndeps, satisfied = [], None, 0, 0
            if expand:
                for dep in self.dependencies(c["id"], self.rcfg.get("dependency_depth", 2)):
                    d = self.chunk(dep)
                    if not d or not d["current"] or d["duplicate_of"]:
                        continue
                    ndeps += 1
                    if covered(d):
                        satisfied += 1
                    elif d["kind"] == "section" and d["id"] == c["parent_id"]:
                        parent_opt = d            # the child's rendering carries the parent's lead
                        satisfied += 1 if c["lead"] else 0
                    else:
                        need.append(d)
            total = cost(c) + sum(cost(d) for d in need)
            if used + total > budget_tokens:
                # atomic inclusion: never show a statement without its required dependencies
                if skipped < 12:
                    res.omitted.append((c["id"], "relevant hit (budget)"))
                skipped += 1
                continue
            chosen[c["id"]] = Item(c, score, reason, cost(c))
            used += cost(c)
            for d in need:
                if d["id"] not in chosen:
                    chosen[d["id"]] = Item(d, score, "dependency", cost(d), via=c["id"])
                    used += cost(d)
            res.dependency_total += ndeps
            res.dependency_included += satisfied + len(need)
            if parent_opt is not None and parent_opt["id"] not in chosen and used + cost(parent_opt) <= budget_tokens:
                chosen[parent_opt["id"]] = Item(parent_opt, score, "parent", cost(parent_opt), via=c["id"])
                used += cost(parent_opt)
                if not c["lead"]:
                    res.dependency_included += 1
            elif parent_opt is not None and not c["lead"]:
                res.omitted.append((parent_opt["id"], c["id"]))
        # An ancestor section selected AFTER one of its descendants may already render the descendant's
        # text: drop the descendant so nothing is shown (or paid for) twice. Only textual containment
        # counts (a proposition is the parent of its proof but does not contain the proof's text).
        for cid in list(chosen):
            pid, hops = chosen[cid].chunk["parent_id"], 0
            text = (chosen[cid].chunk["content"] or "").strip()
            while pid and hops < 4:
                if pid in chosen and text and text in (chosen[pid].chunk["content"] or ""):
                    used -= chosen.pop(cid).tokens
                    break
                p = self.chunk(pid)
                pid, hops = (p["parent_id"] if p else None), hops + 1
        res.items = sorted(chosen.values(), key=lambda it: (it.chunk["document_id"] or 10 ** 9,
                                                            it.chunk["ord"], it.chunk["id"]))
        res.tokens = used
        res.latency_ms = (time.perf_counter() - t0) * 1000
        return res

    def resolve_request(self, request: str) -> list[str]:
        """Map a context request ('(7.2)', '§7.1', 'Proposition 6.1', 'eq:7.2', 'lemma:L0003',
        'lean:HamiltonianQuantum.gram_le_one') to chunk ids; [] if it is a free-text query."""
        r = request.strip()
        cands = []
        m = re.fullmatch(r"\(?(\d+\.\d+)\)?", r)
        if m:
            cands.append(f"eq:{m.group(1)}")
        m = re.fullmatch(r"(?:§|sec:)\s*(\d+(?:\.\d+)*)", r)
        if m:
            cands.append(f"sec:{m.group(1)}")
        if re.fullmatch(r"[a-z]+:[\w.:']+", r):
            cands.append(r)
        from core.rag_ingest import ENV_TYPES
        m = re.fullmatch(r"(\w[\w ]*?)\s+(\d+(?:\.\d+)+)", r)
        if m and m.group(1).lower() in ENV_TYPES:
            cands.append(f"{ENV_TYPES[m.group(1).lower()]}:{m.group(2)}")
        ids = []
        for a in cands:
            for row in self.conn.execute("SELECT a.chunk_id FROM anchors a JOIN chunks c ON c.id=a.chunk_id "
                                         "WHERE a.anchor=? AND c.current=1", (a,)):
                if row[0] not in ids:
                    ids.append(row[0])
        return ids

    # ------------------------------------------------------------------ rendering
    @staticmethod
    def provenance(c: dict) -> str:
        if c["source"] == "research_db":
            src = "HQRE research memory"
        elif c["source"] == "lean":
            src = c["source_ref"]
        else:
            pages = f" p.{c['page_start']}" + (f"–{c['page_end']}" if c["page_end"] != c["page_start"] else "")
            src = f"{Path(c['source_ref']).name}{pages}"
        trust = "TRUSTED (Lean-verified/audited)" if c["trusted"] else "NOT VERIFIED"
        return f"{src} · {c['label'] or ''} · kind={c['kind']} · status={c['epistemic']} · {trust}"

    def _render_chunk(self, c: dict) -> str:
        lead = f"[context from the beginning of its section]\n{c['lead']}\n[…]\n" if c.get("lead") else ""
        warn = json.loads(c["warnings"] or "[]")
        w = f"[EXTRACTION WARNING: {'; '.join(warn[:3])} — notation may be corrupted; not repaired]\n" if warn else ""
        return f"<<{c['id']}>> {self.provenance(c)}\n{w}{lead}{c['content']}"

    def render(self, res: Retrieval, title: str = "RETRIEVED EVIDENCE") -> str:
        head = (f"{title} — {len(res.items)} item(s), ~{res.tokens:,} tokens (budget {res.budget:,}); "
                "documents are research CONTEXT, not trusted axioms.")
        body = "\n\n".join(self._render_chunk(it.chunk) for it in res.items)
        omitted = ""
        if res.omitted:
            deps = [(d, v) for d, v in res.omitted if v != "relevant hit (budget)"]
            hits = [d for d, v in res.omitted if v == "relevant hit (budget)"]
            omitted = "\n\nLEFT OUT FOR BUDGET — request via context_requests if needed:"
            if deps:
                omitted += "\n" + "\n".join(f"- dependency {d} (needed by {v})" for d, v in deps[:20])
            if hits:
                omitted += "\n" + "\n".join(f"- relevant item {d}" for d in hits[:12])
        return f"{head}\n\n{body}{omitted}"

    # ------------------------------------------------------------------ status
    def status(self) -> dict:
        q = lambda sql, a=(): [dict(r) for r in self.conn.execute(sql, a).fetchall()]  # noqa: E731
        return {
            "database": str(self.path),
            "documents": q("SELECT id,name,path,version,sha256,kind,pages,chars,status,warnings,indexed_at FROM documents "
                           "ORDER BY status, path, version DESC"),
            "chunks_by_kind": q("SELECT kind, COUNT(*) n FROM chunks WHERE current=1 GROUP BY kind ORDER BY n DESC"),
            "chunks_by_epistemic": q("SELECT epistemic, trusted, COUNT(*) n FROM chunks WHERE current=1 "
                                     "GROUP BY epistemic, trusted ORDER BY n DESC"),
            "chunks_by_source": q("SELECT source, COUNT(*) n FROM chunks WHERE current=1 GROUP BY source"),
            "duplicates": q("SELECT COUNT(*) n FROM chunks WHERE current=1 AND duplicate_of IS NOT NULL")[0]["n"],
            "embeddings": q("SELECT model, dim, COUNT(*) n FROM embeddings GROUP BY model, dim"),
            "edges": q("SELECT kind, COUNT(*) n FROM edges GROUP BY kind ORDER BY n DESC"),
            "cycles": q("SELECT nodes FROM graph_issues WHERE kind='cycle'"),
            "last_runs": q("SELECT started_at, seconds, stats FROM index_runs ORDER BY id DESC LIMIT 3"),
        }

    def stale_documents(self) -> list[str]:
        """Documents on disk whose content differs from the indexed version (or not indexed)."""
        out = []
        for p in self.document_paths():
            row = self.conn.execute("SELECT sha256 FROM documents WHERE path=? AND status IN ('current','duplicate') "
                                    "ORDER BY id DESC LIMIT 1", (self._rel(p),)).fetchone()
            if not row or row["sha256"] != sha256_bytes(p.read_bytes()):
                out.append(self._rel(p))
        return out
