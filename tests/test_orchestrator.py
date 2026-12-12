"""Orchestrator workflow tests with scripted agents and a stub verifier."""
import io
import json
import shutil

import pytest

from agents.base import AgentError, AgentTimeout
from agents.mock import ScriptedResearcher, ScriptedReviewer, demo_proposal, demo_review
from agents.verifier import StageResult, VerificationReport, scan_text
from core.memory import ResearchMemory
from core.session import LockError, WriterLock
from orchestrator import Display, Orchestrator, main


class StubVerifier:
    """Pretends Lean compiled the file; statement not yet in the audited challenge."""

    def __init__(self, compile_ok=True, in_challenge=False, trusted_ok=True):
        self.compile_ok = compile_ok
        self.in_challenge = in_challenge
        self.trusted_ok = trusted_ok
        self.files = []

    def scan_agent_code(self, code, name):
        from agents.verifier import LeanVerifier
        return LeanVerifier._scan_result(
            scan_text(code, name, ["Mathlib", "HamiltonianQuantum"], agent=True), True)

    def verify_research_file(self, path, names):
        self.files.append(path)
        rep = VerificationReport(str(path))
        rep.add(StageResult("scan", True, "ok"))
        rep.add(StageResult("build", self.compile_ok, "compiled" if self.compile_ok else "error: unknown identifier"))
        if self.compile_ok:
            rep.add(StageResult("axiom_audit", True, "ok"))
            rep.declarations = [{"name": n, "found": True, "kind": "theorem",
                                 "axioms": ["propext"], "approved": True, "type": "T"} for n in names]
            rep.add(StageResult("statement_match", True if self.in_challenge else None, "x"))
        return rep

    def verify_trusted(self, full=True):
        rep = VerificationReport("HamiltonianQuantum")
        for s in ("scan", "build", "axiom_audit", "kernel_replay", "external_kernels"):
            rep.add(StageResult(s, self.trusted_ok, "ok" if self.trusted_ok else "failed"))
        rep.add(StageResult("statement_match", True, "ok",
                            {"justified": ["HamiltonianQuantum.Research.score_mem_unit",
                                           "HamiltonianQuantum.score_le_one"]}))
        rep.declarations = [{"name": "HamiltonianQuantum.Research.score_mem_unit", "found": True,
                             "kind": "theorem", "axioms": ["propext"], "approved": True, "type": "T"},
                            {"name": "HamiltonianQuantum.score_le_one", "found": True,
                             "kind": "theorem", "axioms": ["propext"], "approved": True, "type": "W"}]
        return rep


@pytest.fixture
def make_orch(tmp_path, root, config):
    # Approval/challenge generation must never operate on the live repository.
    test_root = tmp_path / 'repository'
    test_root.mkdir()
    for rel in ('HamiltonianQuantum/Definitions.lean', 'verification/HQChallenge.lean',
                'verification/HQFinalTarget.lean', 'HamiltonianQuantum.lean'):
        source = root / rel
        if source.is_file():
            target = test_root / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
    def make(researcher=None, reviewer=None, verifier=None, db=None):
        cfg = json.loads(json.dumps(config))
        cfg["lock_file"] = str(tmp_path / "writer.lock")
        cfg["lean"]["research_dir"] = str(test_root / "HQResearch")
        cfg["research_documents"]["directory"] = str(tmp_path / "docs")   # hermetic: never read real dossiers
        cfg["rag"]["database"] = str(tmp_path / "knowledge.db")
        cfg["rag"]["embedding"] = {"backend": "hashing", "hashing_dim": 512}
        cfg["rag"]["sources"] = {"documents": str(tmp_path / "docs"), "extra": [], "lean": []}
        mem = ResearchMemory(db or (tmp_path / "research.db"))
        out = io.StringIO()
        orch = Orchestrator(root=test_root, config=cfg, memory=mem,
                            researcher=researcher or ScriptedResearcher(),
                            reviewer=reviewer or ScriptedReviewer(),
                            verifier=verifier or StubVerifier(), display=Display(stream=out))
        orch.out = out
        return orch
    return make


def test_stub_verification_preserves_live_challenge(make_orch, root):
    source = root / 'verification/HQChallenge.lean'
    original = source.read_bytes()
    orch = make_orch()
    assert orch.root != root
    orch.verify(full=True)
    assert source.read_bytes() == original


def test_valid_with_lean_becomes_formalization_pending(make_orch):
    orch = make_orch()
    orch.run(1)
    lemmas = [l for l in orch.memory.lemmas() if l["id"].startswith("L")]
    assert len(lemmas) == 1 and lemmas[0]["status"] == "FORMALIZATION_PENDING"
    text = orch.out.getvalue()
    for header in ("[RESEARCH ROUND 1]", "[GPT — LEAD RESEARCHER]", "[CLAUDE — REVIEWER]",
                   "[LEAN — VERIFIER]", "[RESEARCH STATE]"):
        assert header in text
    assert "Verdict: VALID" in text


def test_intended_statement_is_frozen_before_proof_construction(make_orch):
    class StatementResearcher(ScriptedResearcher):
        def propose_statement(self, ob, ctx, thread):
            intent = demo_proposal(ob['id'], lean=False)
            intent.update(proof='', numerical_evidence='')
            return intent, 'statement-thread'

        def prove_frozen(self, intent, frozen, thread):
            assert not intent['proof'] and not intent['lean']['code']
            assert frozen == orch.memory.active_spec(intent['lemma_id'])
            assert json.loads(frozen['content'])['informal_claim'] == intent['statement']
            self.calls.append(('prove_frozen', frozen['spec_id']))
            return dict(intent, proof='Synthetic argument, never used as formal evidence'), thread

    r = StatementResearcher()
    orch = make_orch(researcher=r)
    orch.run(1)
    assert r.calls[0][0] == 'prove_frozen'
    assert orch.memory.latest_revision('L0001')['revision'] == 2


def test_valid_is_never_formal_verification_without_audit(make_orch):
    orch = make_orch(verifier=StubVerifier(in_challenge=False))
    orch.run(1)
    assert not orch.memory.lemmas("FORMALLY_VERIFIED")


def test_formally_verified_requires_signed_human_approval(make_orch):
    # Earlier policy: the candidate's statement copied into the challenge + full pipeline ⇒ FORMALLY_VERIFIED.
    # Now a SIGNED human approval of the verification package is also required (tests/test_approval.py
    # covers the positive path); a passing pipeline alone never promotes a research lemma.
    orch = make_orch(verifier=StubVerifier(in_challenge=True))
    orch.run(1)
    assert orch.memory.get_lemma("L0001")["status"] == "FORMALIZATION_PENDING"
    assert orch.memory.get_lemma("HamiltonianQuantum.Research.score_mem_unit") is None   # never a trusted-library row
    assert "PROMOTION WITHHELD" in orch.out.getvalue() and "not promoted" in orch.out.getvalue()


def test_valid_without_lean_is_informally_proved(make_orch):
    orch = make_orch(researcher=ScriptedResearcher([demo_proposal("OBL-ES-1", lean=False)]))
    orch.run(1)
    assert orch.memory.get_lemma("L0001")["status"] == "INFORMALLY_PROVED"


def test_gap_then_revision_then_valid(make_orch):
    p1 = demo_proposal("OBL-ES-1", lean=False)
    p2 = demo_proposal("OBL-ES-1", lean=False)
    p2["proof"] = "Completely new argument via dominated convergence with explicit majorant w(k)."
    p2["statement"] = "Revised: 0 ≤ S_{d,e} ≤ Σ w = 1 with an explicit majorant."
    researcher = ScriptedResearcher([p1, p2])
    reviewer = ScriptedReviewer([demo_review("GAP", "summability of the majorant not shown"), demo_review()])
    orch = make_orch(researcher, reviewer)
    orch.run(1)
    assert [c[0] for c in researcher.calls] == ["propose", "revise"]
    assert orch.memory.get_lemma("L0001")["status"] == "INFORMALLY_PROVED"
    assert len(orch.memory.reviews("L0001")) == 2
    assert "[GPT — REVISION]" in orch.out.getvalue()


def test_false_verdict_rejects_and_records_direction(make_orch):
    reviewer = ScriptedReviewer([demo_review("FALSE", "counterexample: y = e_1 - e_2"),
                                 demo_review("FALSE", "counterexample persists: y = e_1 - e_2 still works"),
                                 demo_review("FALSE", "still false")])
    p2 = demo_proposal("OBL-ES-1", lean=False)
    p2["statement"], p2["proof"] = "different statement entirely", "another approach using prime factors"
    p3 = demo_proposal("OBL-ES-1", lean=False)
    p3["statement"], p3["proof"] = "third attempt statement", "third proof idea with residue classes"
    orch = make_orch(ScriptedResearcher([demo_proposal("OBL-ES-1"), p2, p3]), reviewer)
    orch.run(1)
    assert orch.memory.get_lemma("L0001")["status"] == "REJECTED"


def test_stall_records_obstruction(make_orch):
    same = "tail sums Y(n) are not absolutely summable under finite energy alone"
    p2 = demo_proposal("OBL-ES-1", lean=False)
    p2["statement"], p2["proof"] = "variant statement", "variant proof with Abel summation"
    reviewer = ScriptedReviewer([demo_review("GAP", same), demo_review("GAP", same)])
    orch = make_orch(ScriptedResearcher([demo_proposal("OBL-ES-1", lean=False), p2]), reviewer)
    orch.run(1)
    ob = orch.memory.get_obligation("OBL-ES-1")
    assert ob["status"] == "STALLED" and same in ob["obstruction"]
    assert "OBSTRUCTION RECORDED" in orch.out.getvalue()


def test_identical_revision_is_a_stall(make_orch):
    p = demo_proposal("OBL-ES-1", lean=False)
    orch = make_orch(ScriptedResearcher([p, p]), ScriptedReviewer([demo_review("GAP", "missing step")]))
    orch.run(1)
    assert orch.memory.get_obligation("OBL-ES-1")["status"] == "STALLED"


def test_persistence_and_resume_preserve_threads(make_orch, tmp_path):
    db = tmp_path / "shared.db"
    r1 = ScriptedResearcher(thread="thread-A")
    o1 = make_orch(researcher=r1, db=db)
    sid = o1.run(1)
    o1.memory.close()
    # "restart": a new orchestrator on the same database
    r2 = ScriptedResearcher(thread="thread-A")
    rev2 = ScriptedReviewer()
    o2 = make_orch(researcher=r2, reviewer=rev2, db=db)
    assert o2.memory.get_lemma("L0001") is not None
    assert o2.run(1, resume=True) == sid
    assert r2.calls[0][1]["thread"] == "thread-A"          # Codex thread continued
    assert rev2.calls[0]["session"] == ScriptedReviewer().session  # Claude session continued
    assert o2.memory.get_session(sid)["rounds_completed"] == 2
    assert o2.memory.get_lemma("L0002") is not None


def test_writer_lock_prevents_concurrent_runs(make_orch, tmp_path):
    orch = make_orch()
    lock = WriterLock(orch.cfg["lock_file"]).acquire()
    try:
        with pytest.raises(LockError):
            orch.run(1)
    finally:
        lock.release()


def test_round_limits_enforced(make_orch):
    orch = make_orch()
    with pytest.raises(ValueError):
        orch.run(0)
    with pytest.raises(ValueError):
        orch.run(orch.cfg["workflow"]["max_rounds_hard_limit"] + 1)


def test_agent_failure_pauses_session(make_orch):
    orch = make_orch(researcher=ScriptedResearcher([AgentError("Codex returned an invalid proposal")]))
    with pytest.raises(AgentError):
        orch.run(1)
    s = orch.memory.latest_session()
    assert s["status"] == "PAUSED" and "invalid proposal" in s["notes"]


def test_timeout_pauses_session(make_orch):
    orch = make_orch(reviewer=ScriptedReviewer([AgentTimeout("timed out after 3600s")]))
    with pytest.raises(AgentTimeout):
        orch.run(1)
    assert orch.memory.latest_session()["status"] == "PAUSED"


def test_lean_failure_triggers_bounded_repair(make_orch):
    researcher = ScriptedResearcher()
    orch = make_orch(researcher=researcher, verifier=StubVerifier(compile_ok=False))
    orch.run(1)
    assert [c[0] for c in researcher.calls].count("fix_lean") == orch.cfg["workflow"]["max_lean_fix_attempts"]
    assert orch.memory.get_lemma("L0001")["status"] == "FORMALIZATION_PENDING"


def test_single_writer_location(make_orch):
    v = StubVerifier()
    orch = make_orch(verifier=v)
    orch.run(1)
    assert v.files and all(str(f).startswith(orch.cfg["lean"]["research_dir"]) for f in v.files)


def test_cli_status_runs(capsys):
    assert main(["--status"]) == 0
    assert "[RESEARCH STATE]" in capsys.readouterr().out


def test_cli_requires_explicit_rounds(capsys):
    assert main([]) == 2      # no unlimited/implicit research loop


def test_refuses_to_overwrite_hand_edited_research_file(make_orch):
    orch = make_orch()
    orch.run(1)
    path = orch.research_path("L0001")
    assert path.exists()
    orch.write_research_file("L0001", "-- orchestrator rewrite is fine\n")   # unchanged since last write
    path.write_text(path.read_text() + "\n-- edited by a human in VS Code\n")
    with pytest.raises(LockError, match="modified outside the orchestrator"):
        orch.write_research_file("L0001", "theorem overwritten : True := trivial\n")
    assert "edited by a human" in path.read_text()



def test_code_executing_lean_is_never_written_to_disk(make_orch):
    bad = demo_proposal("OBL-ES-1")
    bad["lean"]["code"] = ("import HamiltonianQuantum\n"
                           "#eval show IO Unit from IO.println \"pwned\"\n"
                           "initialize IO.println \"at import\"\n"
                           "namespace HamiltonianQuantum.Research\n"
                           "theorem score_mem_unit : True := trivial\n"
                           "end HamiltonianQuantum.Research\n")
    v = StubVerifier()
    researcher = ScriptedResearcher([bad, bad, bad])
    orch = make_orch(researcher=researcher, verifier=v)
    orch.run(1)
    assert not orch.research_path("L0001").exists()      # never written
    assert v.files == []                                  # never compiled
    assert [c[0] for c in researcher.calls].count("fix_lean") == orch.cfg["workflow"]["max_lean_fix_attempts"]
    assert orch.memory.get_lemma("L0001")["status"] == "FORMALIZATION_PENDING"
    text = orch.out.getvalue()
    assert "#eval" in text and "initialize" in text and "rejected before writing" in text


def test_clean_repair_after_rejection_is_written(make_orch):
    bad = demo_proposal("OBL-ES-1")
    bad["lean"]["code"] = bad["lean"]["code"].replace("namespace", "open Lean in\nnamespace", 1)
    good = demo_proposal("OBL-ES-1")
    v = StubVerifier()
    orch = make_orch(researcher=ScriptedResearcher([bad, good]), verifier=v)
    orch.run(1)
    assert orch.research_path("L0001").exists() and len(v.files) == 1



def test_verify_withholds_promotion_without_signed_authorization_and_approval(make_orch):
    orch = make_orch(verifier=StubVerifier(in_challenge=False))
    orch.run(1)                                            # L0001 → FORMALIZATION_PENDING
    assert orch.memory.get_lemma("L0001")["status"] == "FORMALIZATION_PENDING"
    orch.verify(full=True)                                 # pipeline passes, but nobody signed anything
    assert orch.memory.get_lemma("L0001")["status"] == "FORMALIZATION_PENDING"
    assert orch.memory.get_lemma("HamiltonianQuantum.score_le_one") is None      # foundations untouched too
    assert orch.memory.get_lemma("HamiltonianQuantum.Research.score_mem_unit") is None
    assert "PROMOTION WITHHELD" in orch.out.getvalue()


def test_verify_downgrades_unsupported_formally_verified_status(make_orch):
    v = StubVerifier(in_challenge=False)
    orch = make_orch(verifier=v)
    orch.run(1)
    orch.memory.set_lemma_status("L0001", "FORMALLY_VERIFIED")     # earlier policy / direct database edit
    orch.verify(full=True)
    assert orch.memory.get_lemma("L0001")["status"] == "FORMALIZATION_PENDING"
    assert "no longer satisfies the promotion requirements" in orch.out.getvalue()
