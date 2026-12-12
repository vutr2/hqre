"""Context ingestion and persistence tests."""
import json

from core.context import ContextBuilder, detect_corruption
from core.memory import ResearchMemory
from core.protocol import Envelope, ProtocolError, extract_json_object, parse_review
from agents.mock import demo_proposal, demo_review
import pytest


def test_detect_corrupted_notation():
    assert detect_corruption("clean ∑ w(k) = 1") == []
    w = detect_corruption("S(cid:12) = � log(d)/d ")
    kinds = " ".join(w)
    assert "replacement_char" in kinds and "cid_glyph" in kinds and "private_use" in kinds


def test_context_marks_missing_dossiers_and_epistemic_status(tmp_path, root, config):
    mem = ResearchMemory(tmp_path / "db.sqlite")
    mem.seed_obligations()
    cfg = json.loads(json.dumps(config))
    cfg["research_documents"]["directory"] = str(tmp_path / "nowhere")
    ctx = ContextBuilder(root, cfg, mem).build(mem.get_obligation("OBL-ES-1"))
    assert "EPISTEMIC STATUS RULES" in ctx
    assert "[VERIFIED-LEAN]" in ctx and "score_le_one" in ctx
    assert "missing and were NOT read" in ctx
    assert "notes.pdf" in ctx


def test_memory_roundtrip_and_status_constraint(tmp_path):
    db = tmp_path / "m.db"
    mem = ResearchMemory(db)
    mem.seed_obligations()
    sid = mem.create_session("OBL-ES-1")
    lid, rev = mem.upsert_lemma(demo_proposal("OBL-ES-1"), sid)
    mem.add_review(lid, rev, demo_review("FALSE", "counterexample"))
    mem.reject_direction("t", "r", lid)
    mem.close()
    mem2 = ResearchMemory(db)                       # survives restart
    assert mem2.get_lemma(lid)["status"] == "UNDER_REVIEW"
    assert mem2.reviews(lid)[0]["verdict"] == "FALSE"
    assert mem2.latest_revision(lid)["proposal"]["lemma_id"] == lid
    with pytest.raises(ValueError):
        mem2.set_lemma_status(lid, "PROVED_RH")


def test_protocol_envelope_and_extraction():
    env = json.loads(Envelope("review", "reviewer", "S-1", 2, demo_review()).to_json())
    assert env["protocol"] == "hqre/1" and env["payload"]["verdict"] == "VALID"
    with pytest.raises(ProtocolError):
        extract_json_object("[1, 2, 3]")
    with pytest.raises(ProtocolError):
        parse_review({"verdict": "VALID"})


def _fake_docs(cfg):
    from core.context import DocumentText
    names = cfg["research_documents"]["priority"]
    return [DocumentText(names[0], None, "A" * 50_000, "sa"), DocumentText(names[1], None, "B" * 30_000, "sb"),
            DocumentText(names[2], None, "C" * 20_000, "sc"), DocumentText("RESEARCH.md", None, "D" * 20_000, "sd")]


PRIORITY = ["EX_Master_Research_Dossier_V2_2026-11-25.pdf", "EX_Research_Notes_Example_Pack_v2.pdf",
            "EX_Research_Notes_Example_Pack_Second_Framewk.pdf"]   # same lengths as the calibrated names


def test_priority_dossiers_are_never_truncated(tmp_path, root, config):
    cfg = json.loads(json.dumps(config))
    cfg["research_documents"]["priority"] = PRIORITY
    cfg["research_documents"]["max_context_chars"] = 30_000          # far below the dossiers' size
    mem = ResearchMemory(tmp_path / "db.sqlite")
    mem.seed_obligations()
    cb = ContextBuilder(root, cfg, mem)
    cb._docs = _fake_docs(cfg)
    ctx = cb.build(mem.get_obligation("OBL-ES-1"))
    for ch, n in (("A", 50_000), ("B", 30_000), ("C", 20_000)):
        assert ch * n in ctx                                          # 100 % of each dossier
    assert "D" * 1000 not in ctx and "RESEARCH.md omitted" in ctx     # extras respect the budget


def test_extras_truncated_with_marker(tmp_path, root, config):
    cfg = json.loads(json.dumps(config))
    cfg["research_documents"]["priority"] = PRIORITY
    (root / "research").mkdir(exist_ok=True)
    for name in PRIORITY:                       # present on disk: no "missing" note in the measured header
        (root / "research" / name).write_bytes(b"")
    mem = ResearchMemory(tmp_path / "db.sqlite")
    mem.seed_obligations()
    cb = ContextBuilder(root, cfg, mem)
    cb._docs = []
    head = len(cb.build(None))                                   # header without any document
    # dossiers: 100,000 chars + 3×400 accounting; leave exactly 10,400 for the extras
    cfg["research_documents"]["max_context_chars"] = head + 101_200 + 10_400
    cb2 = ContextBuilder(root, cfg, mem)
    cb2._docs = _fake_docs(cfg)
    ctx = cb2.build(None)
    assert "C" * 20_000 in ctx
    import re
    m = re.search(r"RESEARCH\.md sha256=sd \[TRUNCATED to ([\d,]+)/20,000 chars\]\n(D*)", ctx)
    assert m, "truncation marker missing"
    kept = len(m.group(2))
    assert kept == int(m.group(1).replace(",", "")) and 9_900 <= kept <= 10_100   # within the budget
