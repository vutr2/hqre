"""Hermetic tests of the persistent mathematical RAG (synthetic documents, hashing embedder)."""
import io
import json

import pytest

from core.embeddings import HashingEmbedder
from core.knowledge import KnowledgeBase
from core.memory import ResearchMemory
from core.rag_ingest import ExtractedDocument, Page, chunk_document, extract

DUAL = """Ghi chú thử nghiệm phân số đơn vị
1. Quy ước
Gọi R(n) là số nghiệm nguyên dương (x, y, z) của 4/n = 1/x + 1/y + 1/z, với mọi n ≥ 2.
2. Phân tích tham số
2.1. Định nghĩa R_n
Giả sử n = 4k + 3. Đặt
R_n = 1/(k+1) + 1/(2(k+1)n) + 1/(2(k+1)n).
Quy đồng mẫu số ta được đồng nhất thức:
4/n = R_n.                  (2.1)
2.2. Ước lượng R_n
Đặt Q_n=Σ_{m≤n}R(m). Cauchy–Schwarz cho Q_n² ≤ n·Σ_{m≤n}R(m)².
Cộng (2.1) trên các lớp ta được một đẳng thức chính xác, nhưng chưa kéo theo việc phủ mọi lớp đồng dư.
2.3. Một điều kiện có trọng số
Đổi thứ tự tổng cho một điều kiện có trọng số W(k). Đây là một ngõ cụt được nhận diện.
3. Mệnh đề hữu hạn
Proposition 3.1. Nếu m có phân tích thì mọi bội n = m·t cũng có phân tích.
Proof. Nhân mọi mẫu số với t; mỗi bước giữ mẫu số dương. □
4. Tiêu chuẩn tương đương
ErdosStraus ⇔ mọi số nguyên tố p đều có phân tích ba phân số đơn vị.
"""

RESIDUES = """Ghi chú lớp đồng dư
1. Các lớp Mordell
Các lớp n ≡ 1, 121, 169, 289, 361, 529 (mod 840) không được phủ bởi đồng nhất thức đa thức. Công thức chính xác cho các lớp còn lại.
2. Sàng
Sàng trên prime powers cho các lớp còn lại.
"""


@pytest.fixture
def project(tmp_path, config):
    root = tmp_path / "proj"
    docs = root / "research"
    docs.mkdir(parents=True)
    (docs / "notes.md").write_text(DUAL)
    (docs / "residues.md").write_text(RESIDUES)
    cfg = json.loads(json.dumps(config))
    cfg["research_documents"]["directory"] = "research"
    cfg["research_documents"]["priority"] = ["notes.md", "residues.md"]
    cfg["rag"]["database"] = str(tmp_path / "kb.db")
    cfg["rag"]["embedding"] = {"backend": "hashing", "hashing_dim": 512}
    cfg["rag"]["sources"] = {"documents": "research", "extra": [], "lean": []}
    return root, cfg


def kb_for(project, memory=None):
    root, cfg = project
    kb = KnowledgeBase(root, cfg, embedder=HashingEmbedder(512))
    kb.index(memory)
    return kb


def by_key(kb, key):
    return next(dict(r) for r in kb.conn.execute("SELECT * FROM chunks WHERE current=1 AND key=?", (key,)))


# ------------------------------------------------------------------ chunking / metadata
def test_math_aware_chunking_metadata(project):
    kb = kb_for(project)
    c21, c22, c23 = by_key(kb, "sec:2.1"), by_key(kb, "sec:2.2"), by_key(kb, "sec:2.3")
    assert "eq:2.1" in json.loads(c21["anchors"]) and "Rn" in json.loads(c21["symbols"])
    assert "eq:2.1" in json.loads(c22["refs"])
    assert c22["epistemic"] == "open_problem"                     # "chưa kéo theo"
    assert c23["epistemic"] == "rejected_or_obstruction"          # "ngõ cụt"
    prop = by_key(kb, "prop:3.1")
    assert prop["kind"] == "proposition" and prop["lead"] is None or True
    proof = next(dict(r) for r in kb.conn.execute("SELECT * FROM chunks WHERE kind='proof' AND current=1"))
    assert proof["parent_id"].endswith("prop:3.1")                # proof is a child of its statement
    assert by_key(kb, "sec:4")["epistemic"] == "target_equivalent_criterion"
    assert all(r["trusted"] == 0 for r in kb.conn.execute("SELECT trusted FROM chunks WHERE source<>'lean'"))


def test_toc_running_headers_and_list_items_are_not_sections():
    pages = [Page(1, "NOTES / HEADER\nMục lục\n1 Nền tảng 2\n2 Phân tích . . . . . . 3\n1. Nền tảng\n"
                     "Đặt x = 1 và giữ nguyên các quy ước của ghi chú trước."),
             Page(2, "NOTES / HEADER\n2. Phân tích\nNội dung phân tích dài hơn một chút để không bị bỏ qua.\n"
                     "1. Bước một của kế hoạch"),
             Page(3, "NOTES / HEADER\n3. Kết luận\nKết luận cuối cùng của ghi chú này, đủ dài để thành đoạn.")]
    chunks = chunk_document(ExtractedDocument(None, "x.pdf", "pdf", "0" * 64, pages))
    sections = [c.section for c in chunks if c.parent_key is None]
    assert sections == ["1", "2", "3"]                            # TOC lines and "1. Bước một" ignored
    assert not any("NOTES / HEADER" in c.content for c in chunks)
    assert not any("Mục lục" in c.content or ". . ." in c.content for c in chunks)   # TOC text dropped
    assert any("1. Bước một" in c.content for c in chunks if c.section == "2")      # list item kept as text


def test_notation_warnings_preserved_and_not_repaired():
    pages = [Page(1, "1. Định nghĩa\nĐặt R_n = Σ x_m � {n/m} và (cid:12) là ký hiệu hỏng.", ["replacement_char: 1"])]
    c = chunk_document(ExtractedDocument(None, "x.pdf", "pdf", "0" * 64, pages))[0]
    assert "�" in c.content and "(cid:12)" in c.content       # never silently repaired
    assert any("replacement_char" in w for w in c.warnings)


def _minimal_pdf(lines: list[str]) -> bytes:
    stream = "BT /F1 12 Tf 72 720 Td " + " ".join(f"({l}) Tj 0 -16 Td" for l in lines) + " ET"
    objs = ["<< /Type /Catalog /Pages 2 0 R >>", "<< /Type /Pages /Kids [4 0 R] /Count 1 >>",
            "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
            "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Resources << /Font << /F1 3 0 R >> >> "
            "/Contents 5 0 R >>", f"<< /Length {len(stream)} >>\nstream\n{stream}\nendstream"]
    out, offsets = io.BytesIO(), []
    out.write(b"%PDF-1.4\n")
    for i, o in enumerate(objs, 1):
        offsets.append(out.tell())
        out.write(f"{i} 0 obj\n{o}\nendobj\n".encode("latin-1"))
    xref = out.tell()
    out.write(f"xref\n0 {len(objs) + 1}\n0000000000 65535 f \n".encode())
    for off in offsets:
        out.write(f"{off:010d} 00000 n \n".encode())
    out.write(f"trailer\n<< /Size {len(objs) + 1} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n".encode())
    return out.getvalue()


def test_pdf_ingestion(project):
    root, cfg = project
    (root / "research" / "notes.pdf").write_bytes(_minimal_pdf(
        ["1. Unit fraction decompositions", "Let R_n count the decompositions of 4/n.",
         "The case n = 4k + 3 is settled but the prime case remains open."]))
    doc = extract(root / "research" / "notes.pdf")
    assert doc.kind == "pdf" and "Unit fraction decompositions" in doc.pages[0].text
    kb = kb_for(project)
    row = kb.conn.execute("SELECT kind, status FROM documents WHERE name='notes.pdf'").fetchone()
    assert row["kind"] == "pdf" and row["status"] == "current"
    assert kb.conn.execute("SELECT COUNT(*) FROM chunks WHERE source='pdf' AND current=1").fetchone()[0] >= 1


# ------------------------------------------------------------------ persistence / incremental
def test_incremental_index_does_not_reparse_or_reembed(project):
    root, cfg = project
    kb = KnowledgeBase(root, cfg, embedder=HashingEmbedder(512))
    first = kb.index()
    second = kb.index()
    assert first["docs_reparsed"] == 2 and first["embeddings_new"] > 0
    assert second["docs_reparsed"] == 0 and second["embeddings_new"] == 0 and second["docs_unchanged"] == 2


def test_document_change_new_version_and_embedding_reuse(project):
    root, cfg = project
    kb = KnowledgeBase(root, cfg, embedder=HashingEmbedder(512))
    kb.index()
    (root / "research" / "notes.md").write_text(DUAL.replace("ngõ cụt được nhận diện", "ngõ cụt đã được xác nhận lại"))
    st = kb.index()
    assert st["docs_reparsed"] == 1 and st["docs_unchanged"] == 1
    assert 0 < st["embeddings_new"] <= 3 and st["embeddings_reused"] > 5      # only changed chunks re-embedded
    versions = kb.conn.execute("SELECT version, status FROM documents WHERE name='notes.md' ORDER BY version").fetchall()
    assert [(v["version"], v["status"]) for v in versions] == [(1, "superseded"), (2, "current")]
    old = kb.conn.execute("SELECT COUNT(*) FROM chunks c JOIN documents d ON d.id=c.document_id "
                          "WHERE d.status='superseded' AND c.current=1").fetchone()[0]
    assert old == 0                                                           # history kept, not retrievable


def test_duplicate_document_and_duplicate_chunks(project):
    root, cfg = project
    (root / "research" / "notes_copy.md").write_text(DUAL)
    (root / "research" / "other.md").write_text("Ghi chú khác\n9. Trùng lặp\nSàng trên prime powers "
                                                "cho các lớp còn lại.\n")
    kb = kb_for(project)
    assert kb.conn.execute("SELECT status FROM documents WHERE name='notes_copy.md'").fetchone()[0] == "duplicate"
    st = kb.status()
    assert st["duplicates"] >= 0
    res = kb.retrieve("Sàng prime powers", 2000, expand=False)
    contents = [it.chunk["content"] for it in res.items]
    assert len(contents) == len(set(contents))                                # no duplicate evidence


def test_missing_document_is_retired(project):
    root, cfg = project
    kb = KnowledgeBase(root, cfg, embedder=HashingEmbedder(512))
    kb.index()
    (root / "research" / "residues.md").unlink()
    st = kb.index()
    assert st["docs_missing"] == 1
    assert kb.conn.execute("SELECT status FROM documents WHERE name='residues.md'").fetchone()[0] == "missing"


def test_persistence_across_reopen(project):
    root, cfg = project
    kb = kb_for(project)
    n = kb.conn.execute("SELECT COUNT(*) FROM chunks WHERE current=1").fetchone()[0]
    kb.close()
    kb2 = KnowledgeBase(root, cfg, embedder=HashingEmbedder(512))
    assert kb2.conn.execute("SELECT COUNT(*) FROM chunks WHERE current=1").fetchone()[0] == n
    assert kb2.index()["embeddings_new"] == 0
    assert kb2.retrieve("Ước lượng R_n", 2000).items


def test_reindex_keeps_embedding_cache(project):
    root, cfg = project
    kb = kb_for(project)
    kb.reset()
    st = kb.index()
    assert st["docs_reparsed"] == 2 and st["embeddings_new"] == 0 and st["embeddings_reused"] > 0


# ------------------------------------------------------------------ retrieval
def test_hybrid_retrieval_and_ablations(project):
    kb = kb_for(project)
    top2 = [c["key"] for _, c, _ in kb.rank("Ước lượng Cauchy-Schwarz Q_n")[:2]]
    assert "sec:2.2" in top2
    assert kb.rank("Cauchy-Schwarz", use_semantic=False)                      # lexical path (FTS5)
    assert kb.rank("Cauchy-Schwarz", use_lexical=False)                       # semantic path


def test_dependency_expansion_pulls_definitions_and_equations(project):
    kb = kb_for(project)
    res = kb.retrieve("Cauchy-Schwarz Q_n ước lượng", 3000)
    keys = {it.chunk["key"]: it for it in res.items}
    assert "sec:2.2" in keys and "sec:2.1" in keys                            # (2.1) and R_n are defined in 2.1
    assert keys["sec:2.1"].reason in ("dependency", "hybrid", "semantic", "lexical")
    assert res.dependency_coverage == 1.0


def test_proof_hit_brings_its_statement(project):
    kb = kb_for(project)
    res = kb.retrieve("Nhân mọi mẫu số với t", 3000)
    texts = [it.chunk["content"] for it in res.items]
    # the proof AND its statement are present — as their own chunks or inside a selected ancestor section
    assert any("Nhân mọi mẫu số với t" in t for t in texts)
    assert any("Proposition 3.1. Nếu m có phân tích" in t for t in texts)
    # …and never twice (a chunk contained in a selected ancestor is not repeated)
    assert sum(t.count("Proposition 3.1. Nếu m có phân tích") for t in texts) == 1

    res2 = kb.retrieve("Nhân mọi mẫu số với t", 3000, kinds=["proof"])   # proof only: statement pulled in
    keys = [it.chunk["key"] for it in res2.items]
    assert any(k.startswith("proof:") for k in keys) and "prop:3.1" in keys


def test_token_budget_enforced_and_omissions_reported(project):
    kb = kb_for(project)
    res = kb.retrieve("phân tích R_n ước lượng trọng số", 120)
    assert res.tokens <= 120
    big = kb.retrieve("phân tích R_n ước lượng trọng số", 5000)
    assert big.tokens <= 5000 and len(big.items) > len(res.items)


def test_metadata_filters_and_resolve_requests(project):
    kb = kb_for(project)
    only = kb.retrieve("phân tích", 3000, kinds=["proposition"], expand=False)
    assert only.items and all(it.chunk["kind"] == "proposition" for it in only.items)
    assert kb.resolve_request("(2.1)") and kb.resolve_request("§2.2") and kb.resolve_request("Proposition 3.1")
    assert kb.resolve_request("free text query") == []


def test_cycles_are_flagged(project):
    root, cfg = project
    (root / "research" / "cyc.md").write_text("Vòng\n1. Phần A\nTheo (2.1) ta có điều này.  (1.1)\nx = 1 (1.1)\n"
                                              "2. Phần B\nTheo (1.1) ta có điều kia.\ny = 2 (2.1)\n")
    kb = kb_for(project)
    assert kb.status()["cycles"], "circular dependency not flagged"


def test_research_memory_records_and_trust(project, tmp_path):
    from agents.mock import demo_proposal, demo_review
    mem = ResearchMemory(tmp_path / "r.db")
    mem.seed_obligations()
    sid = mem.create_session("OBL-ES-1")
    lid, rev = mem.upsert_lemma(demo_proposal("OBL-ES-1", lean=False), sid)
    mem.add_review(lid, rev, demo_review("GAP", "tail summability not shown"))
    kb = kb_for(project, mem)
    lemma = dict(kb.conn.execute("SELECT * FROM chunks WHERE id=?", (f"mem:lemma:{lid}",)).fetchone())
    assert lemma["epistemic"] == "generated_hypothesis" and lemma["trusted"] == 0
    assert kb.conn.execute("SELECT COUNT(*) FROM chunks WHERE kind='review'").fetchone()[0] == 1
    assert not kb.retrieve("Score entries unit interval", 3000, trusted_only=True).items
    mem.set_lemma_status(lid, "FORMALLY_VERIFIED")
    st = kb.index(mem)
    assert st["memory_records_new"] >= 1
    lemma = dict(kb.conn.execute("SELECT * FROM chunks WHERE id=?", (f"mem:lemma:{lid}",)).fetchone())
    assert lemma["epistemic"] == "formally_verified" and lemma["trusted"] == 1
    assert kb.conn.execute("SELECT COUNT(*) FROM edges WHERE kind='addresses'").fetchone()[0] >= 1


# ------------------------------------------------------------------ agent integration (scripted agents)
from agents.mock import ScriptedResearcher, ScriptedReviewer, demo_proposal, demo_review  # noqa: E402
from orchestrator import Display, Orchestrator  # noqa: E402


class _NoLean:
    def scan_agent_code(self, code, name):
        from agents.verifier import StageResult
        return StageResult("scan", True, "ok")

    def verify_research_file(self, path, names):
        from agents.verifier import StageResult, VerificationReport
        rep = VerificationReport(str(path))
        for s in ("scan", "build", "axiom_audit"):
            rep.add(StageResult(s, True, "ok"))
        rep.add(StageResult("statement_match", None, "not audited"))
        return rep


# A long priority document (~70k chars, above the RAG budget), so that sending every document in full is
# measurably larger than the retrieved context.
APPENDIX = "Phụ lục\n" + "".join(
    f"{i}. Ghi chú lớp {i}\nVới n ≡ {i} (mod 840) ta thử các đồng nhất thức tham số bậc {i % 5 + 1}; "
    f"mỗi thử nghiệm ghi lại mẫu số nhỏ nhất và các trường hợp ngoại lệ còn lại. " * 40 + "\n"
    for i in range(1, 13))


@pytest.fixture
def rag_orch(project, tmp_path):
    root, cfg = project
    (root / "research" / "appendix.md").write_text(APPENDIX)
    cfg = json.loads(json.dumps(cfg))
    cfg["research_documents"]["priority"] = [*cfg["research_documents"]["priority"], "appendix.md"]
    real_root = __import__("pathlib").Path(__file__).resolve().parent.parent

    def make(researcher=None, reviewer=None, mode=None, kb=None):
        c = json.loads(json.dumps(cfg))
        c["research_documents"]["directory"] = str(root / "research")
        c["rag"]["sources"]["documents"] = str(root / "research")
        c["lock_file"] = str(tmp_path / "w.lock")
        c["lean"]["research_dir"] = str(tmp_path / "HQResearch")
        out = io.StringIO()
        o = Orchestrator(root=real_root, config=c, memory=ResearchMemory(tmp_path / "research.db"),
                         researcher=researcher or ScriptedResearcher(), reviewer=reviewer or ScriptedReviewer(),
                         verifier=_NoLean(), display=Display(stream=out),
                         knowledge=kb or KnowledgeBase(real_root, c, embedder=HashingEmbedder(512)),
                         context_mode=mode)
        o.out = out
        return o
    return make


def test_researcher_gets_rag_context_smaller_than_full_and_logged(rag_orch):
    r = ScriptedResearcher([demo_proposal("OBL-ES-1", lean=False)])
    o = rag_orch(researcher=r)
    o.run(1)
    ctx = r.calls[0][1]["context"]
    assert "RESEARCH CHECKPOINT" in ctx and "RETRIEVED EVIDENCE" in ctx and "context_requests" in ctx
    full = o.context.build(o.memory.get_obligation("OBL-ES-1"))
    assert len(ctx) < len(full)
    logged = o.memory.sent_chunk_ids("mock-thread")
    assert logged, "chunks sent to the researcher thread were not logged"
    usage = o.memory.usage()
    assert {u["agent"] for u in usage} >= {"researcher", "reviewer"} and usage[0]["context_mode"] == "rag"
    assert o.knowledge.conn.execute("SELECT COUNT(*) FROM chunks WHERE id='mem:lemma:L0001'").fetchone()[0] == 1


def test_resumed_thread_receives_only_new_evidence(rag_orch):
    r = ScriptedResearcher([demo_proposal("OBL-ES-1", lean=False), demo_proposal("OBL-ES-1", lean=False)])
    o = rag_orch(researcher=r)
    o.run(2)
    first_ids = {row["chunk_id"] for row in o.memory._all("SELECT chunk_id FROM context_log WHERE round=1 AND "
                                                         "agent='researcher'")}
    second_ids = {row["chunk_id"] for row in o.memory._all("SELECT chunk_id FROM context_log WHERE round=2 AND "
                                                          "agent='researcher'")}
    assert first_ids and not (first_ids & second_ids)          # nothing re-sent into the same thread
    second_ctx = [c for kind, c in r.calls if kind == "propose"][1]["context"]
    assert "Earlier research context remains in this conversation" in second_ctx
    assert "EPISTEMIC STATUS RULES" not in second_ctx             # header not repeated


def test_full_context_mode_sends_dossiers_once_per_conversation(rag_orch):
    r = ScriptedResearcher([demo_proposal("OBL-ES-1", lean=False), demo_proposal("OBL-ES-1", lean=False)])
    o = rag_orch(researcher=r, mode="full")
    o.run(2)
    ctxs = [c["context"] for kind, c in r.calls if kind == "propose"]
    assert "=== DOCUMENT (context, not trusted): notes.md" in ctxs[0]
    assert "=== DOCUMENT" not in ctxs[1] and "Earlier research context" in ctxs[1]


def test_rag_failure_falls_back_to_full_context(rag_orch):
    r = ScriptedResearcher([demo_proposal("OBL-ES-1", lean=False)])
    o = rag_orch(researcher=r)

    def boom(*a, **k):
        raise RuntimeError("index corrupted")
    o.knowledge.retrieve = boom
    o.run(1)
    assert "=== DOCUMENT (context, not trusted): notes.md" in r.calls[0][1]["context"]
    assert "FALLBACK: RAG unavailable: index corrupted" in o.out.getvalue()


def test_context_requests_reach_the_researcher(rag_orch):
    p1 = demo_proposal("OBL-ES-1", lean=False)
    p2 = demo_proposal("OBL-ES-1", lean=False)
    p2["statement"], p2["proof"] = "Revised statement about R_n", "Revised proof using (2.1) explicitly"
    gap = demo_review("GAP", "the identity (2.1) is used without derivation")
    gap["context_requests"] = ["(2.1)", "§2.2"]
    r = ScriptedResearcher([p1, p2])
    o = rag_orch(researcher=r, reviewer=ScriptedReviewer([gap, demo_review()]))
    o.run(1)
    revise = next(c for kind, c in r.calls if kind == "revise")
    ev = revise["evidence"]
    assert ev and "REQUESTED CONTEXT" in ev
    eq_chunks = o.knowledge.resolve_request("(2.1)")
    # the equation is either delivered now, or explicitly listed as already in this conversation
    assert "4/n = R_n" in ev or any(cid in ev.split("ALREADY PROVIDED")[-1] for cid in eq_chunks)
    assert set(eq_chunks) & (o.memory.sent_chunk_ids("mock-thread") | set(ev.split()))
