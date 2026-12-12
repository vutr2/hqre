"""Human approval workflow — inspection, signed approval bound to hashes, automatic challenge generation,
full verification and promotion, critical-result expert review.

Synthetic fixtures only: throwaway ed25519 keys made with /usr/bin/ssh-keygen and a temporary trust
anchor; the real ~/.hq-approval, research database, challenge file and audit workspace are never used."""
import io
import json
import sqlite3
from pathlib import Path
from types import SimpleNamespace

import pytest

from agents.verifier import LeanVerifier, StageResult, VerificationReport, scan_text
from core.approval import (NS_APPROVAL, NS_EXPERT, NS_INFRA, TRUST_DIR, ApprovalError, ApprovalManager, TrustAnchor,
                           extract_declaration, package_sha, split_challenge)
from core.spec_audit import FAIL, PASS
from spec_fixtures import (CAND, CHALLENGE, CLAIM, LEAN, REVIEW_ISSUE, STD, FakeLean, automated_pass, cleanup,
                           make_anchor, make_env, sign)

APPROVED = "HamiltonianQuantum.Research.Approved.L0001"


@pytest.fixture
def s(tmp_path, config):
    env = make_env(tmp_path, config)
    keys = make_anchor(tmp_path)
    am = ApprovalManager(env.root, env.cfg, env.mem, specs=env.sm, anchor=keys.anchor)
    yield SimpleNamespace(env=env, keys=keys, am=am, lid=env.lid)
    cleanup(env)


def sign_infra(s, key=None, reason="infrastructure reviewed by the human approver (test)"):
    msg = s.am.infra_authorization_message(reason)
    return s.am.authorize_infra(reason, signature=sign(key or s.keys.pi, NS_INFRA, msg))


def ready(s, outcome="equiv"):
    out = automated_pass(s.env, outcome)
    assert out["automated"], out
    sign_infra(s)
    return out


def approval_message(s, decision="APPROVE", reason=None):
    pkg = s.am.package(s.lid)
    return pkg, s.am.message(decision, package_sha(pkg), s.lid, pkg["revision"], pkg["infrastructure_version"], reason)


def approve(s, key=None):
    pkg, msg = approval_message(s)
    return s.am.approve(s.lid, pkg["revision"], signature=sign(key or s.keys.pi, NS_APPROVAL, msg))


# ------------------------------------------------------------------ statement extraction / inspection
def test_statement_extraction_is_exact():
    d = extract_declaration(LEAN, CAND)
    assert d["text"] == "/-- Candidate for the frozen claim. -/\ntheorem score_le_one' (d e : ℕ) :\n    score d e ≤ 1 :="
    assert d["line"] == 6
    src = ("namespace A\nnamespace B\n-- note\ntheorem t (h : let x := 1; x = 1) : (∀ n : ℕ, n = n) := by\n  simp\n"
           "end B\ntheorem _root_.C.u : True := trivial\nend A\n")
    assert extract_declaration(src, "A.B.t")["text"] == "theorem t (h : let x := 1; x = 1) : (∀ n : ℕ, n = n) :="
    assert extract_declaration(src, "C.u")["text"] == "theorem _root_.C.u : True :="
    assert extract_declaration(src, "A.B.missing") is None


def test_inspection_report_is_complete_and_needs_no_manual_copying(s):
    ready(s)
    res = s.am.inspect(s.lid)
    text = res["text"]
    for heading in ("1. Original mathematical claim", "2. Mathematical notation", "3. Assumptions and quantifiers",
                    "4. Intended conclusion", "5. Candidate Lean theorem", "6. Independent Lean specification",
                    "7. Formal specification comparison", "8. Relevant definitions and dependencies",
                    "9. Internal adversarial review", "10. External audits", "11. Remaining mathematical obligations",
                    "12. Verification limitations", "13. Approval scope"):
        assert heading in text, heading
    assert CLAIM in text and "theorem score_le_one' (d e : ℕ) :\n    score d e ≤ 1 :=" in text          # verbatim
    assert "∀ d e : ℕ, score d e ≤ 1" in text and "MATCHED_EQUIV" in text
    assert REVIEW_ISSUE in text and "reused, not re-invoked" in text                                 # Claude reused
    assert "def score (d e : Nat) : Nat := 0" in text                                                 # notation
    pkg = res["package"]
    assert package_sha(pkg) in text and APPROVED in text
    msg_file = Path(res["paths"][".approve.msg"])
    assert msg_file.read_text() == approval_message(s)[1]
    assert Path(res["paths"]["report"]).is_file() and Path(res["paths"][".package.json"]).is_file()


def test_inspection_of_unready_lemma_says_why(s):
    res = s.am.inspect(s.lid)
    assert res["package"] is None and "Not ready for approval" in res["text"]
    assert "no frozen specification" in res["text"] or "frozen" in res["package_error"]


# ------------------------------------------------------------------ approval package and signature
def test_approval_package_hash_binds_every_artifact(s):
    ready(s)
    pkg = s.am.package(s.lid)
    for key in ("frozen_spec", "candidate", "candidate_proof_source", "independent_spec", "comparison", "definitions",
                "dependency_versions", "audit_reports", "verification_configuration_sha256", "infrastructure_version",
                "approved_specifications_version", "challenge"):
        assert pkg.get(key), key
    assert pkg["audit_reports"]["internal_review"]["verdict"] == "VALID"
    assert pkg["audit_reports"]["statement_audit"]["report_sha256"]
    assert s.am.package(s.lid) == pkg                                     # deterministic
    with pytest.raises(ApprovalError, match="not the current revision"):
        s.am.package(s.lid, revision=pkg["revision"] + 5)


def test_signed_approval_generates_isolated_challenge_from_the_independent_specification(s):
    ready(s)
    res = approve(s)
    assert res["decision_id"].startswith("APR-L0001-r") and res["signer"] == "pi@hq"
    challenge = (s.env.root / "verification" / "HQChallenge.lean").read_text()
    base, imports, blocks = split_challenge(challenge)
    assert base == CHALLENGE                                              # hand-written part untouched
    ispec = s.env.sm.active_ispec(s.lid)
    assert f"import {ispec['module']}" in imports and "HQResearch" not in imports
    assert f"theorem _root_.{APPROVED} :\n    ∀ d e : ℕ, score d e ≤ 1 := sorry" in blocks
    assert "score_le_one'" not in blocks and "(d e : ℕ) :\n    score d e ≤ 1" not in blocks   # not the candidate's text
    assert res["package_sha256"] in blocks
    module = (s.env.root / "HQApproved" / "L0001.lean").read_text()
    assert "import HQResearch.L0001" in module and f"import {ispec['module']}" in module and "HQChallenge" not in module
    assert f"forward @{CAND}" in module and "sorry" not in module
    assert res["challenge"]["problems"] == [] and s.am.challenge_integrity() == []
    assert s.env.sm.status_of(s.lid)["checks"]["CHALLENGE_GENERATED"]["result"] == PASS
    (s.env.root / "verification" / "HQChallenge.lean").write_text(challenge.replace("score d e ≤ 1 := sorry",
                                                                                    "score d e ≤ 2 := sorry"))
    assert s.am.challenge_integrity()                                     # hand edit detected …
    s.am.generate_challenge()
    assert s.am.challenge_integrity() == []                               # … and regenerated from the signature


@pytest.mark.parametrize("change", ["candidate_statement", "definitions", "new_proof_audit"])
def test_approval_is_invalidated_when_an_approved_artifact_changes(s, change):
    ready(s)
    approve(s)
    assert s.am.valid_approval(s.lid)[0]
    if change == "candidate_statement":
        cand = s.env.root / "HQResearch" / "L0001.lean"
        cand.write_text(cand.read_text().replace("score d e ≤ 1 :=", "score d e ≤ 2 :="))
    elif change == "definitions":
        defs = s.env.root / "HamiltonianQuantum" / "Definitions.lean"
        defs.write_text(defs.read_text().replace("k % d", "k / d"))
    else:
        s.env.ext.request(s.lid)                                          # a proof audit gets imported later …
        row = s.env.ext.memory.external_audits(s.lid)[-1]
        s.env.mem.update_external_audit(row["audit_id"], status="IMPORTED", report_sha256="ab" * 32,
                                        overall_verdict="ISSUES_FOUND")
    dec, probs = s.am.valid_approval(s.lid)
    assert dec is None and probs
    s.am.generate_challenge()
    assert (s.env.root / "verification" / "HQChallenge.lean").read_text() == CHALLENGE   # block withdrawn


def test_unauthorized_approvals_are_rejected(s, tmp_path):
    ready(s)
    pkg, msg = approval_message(s)
    with pytest.raises(ApprovalError, match="signature rejected"):
        s.am.approve(s.lid, signature=sign(s.keys.rogue, NS_APPROVAL, msg))           # agent-generated key
    with pytest.raises(ApprovalError, match="signature rejected"):
        s.am.approve(s.lid, signature=sign(s.keys.pi, NS_APPROVAL, msg.replace("revision: ", "revision: 9")))
    with pytest.raises(ApprovalError, match="signature rejected"):
        s.am.approve(s.lid, signature=sign(s.keys.expert, NS_EXPERT, msg))            # wrong role / namespace
    with pytest.raises(ApprovalError, match="interactive terminal"):
        s.am.approve(s.lid)                                                           # no TTY: nobody to sign
    no_anchor = ApprovalManager(s.env.root, s.env.cfg, s.env.mem, specs=s.env.sm, anchor=TrustAnchor(tmp_path / "none"))
    with pytest.raises(ApprovalError):
        no_anchor.approve(s.lid, signature=sign(s.keys.pi, NS_APPROVAL, msg))
    assert s.env.mem.decisions(s.lid) == []
    # an agent-written decision row (database edit) is never accepted
    s.env.mem.add_decision({"decision_id": "APR-L0001-forged", "lemma_id": s.lid, "revision": pkg["revision"],
                            "decision": "APPROVE", "package": json.dumps(pkg), "package_sha256": package_sha(pkg),
                            "message": msg, "signature": sign(s.keys.rogue, NS_APPROVAL, msg), "namespace": NS_APPROVAL,
                            "signer": "pi@hq", "signer_fingerprint": "SHA256:forged", "reason": None})
    dec, probs = s.am.valid_approval(s.lid)
    assert dec is None and any("signature" in p for p in probs)
    assert s.am.generate_challenge()["approved"] == []
    # the trust anchor cannot be redirected through the configuration file
    cfg = json.loads(json.dumps(s.env.cfg))
    cfg["approval"]["trust_dir"] = str(s.keys.dir)
    assert ApprovalManager(s.env.root, cfg, s.env.mem, specs=s.env.sm).anchor.dir == TRUST_DIR


def test_approval_requires_a_signed_infrastructure_authorization(s):
    automated_pass(s.env)                                   # only the unsigned operator baseline exists
    ok, probs = s.am.infra_signed_ok()
    assert not ok and "not signed" in probs[0]
    pkg, msg = approval_message(s)
    with pytest.raises(ApprovalError, match="SIGNED authorization"):
        s.am.approve(s.lid, signature=sign(s.keys.pi, NS_APPROVAL, msg))
    with pytest.raises(ApprovalError, match="rejected"):
        sign_infra(s, key=s.keys.rogue)
    res = sign_infra(s)
    assert res["signed"] and s.am.infra_signed_ok() == (True, [])
    row = s.env.mem.latest_infra_version()
    with sqlite3.connect(s.env.tmp / "research.db") as c:                  # tampering with the signed record
        c.execute("UPDATE human_decisions SET reason='edited' WHERE decision_id=?", (row["decision_id"],))
    assert not s.am.infra_signed_ok()[0]


def test_rejection_is_signed_recorded_and_returned_to_the_researcher(s):
    ready(s)
    reason = "The independent specification omits the d, e ≥ 2 restriction stated in the dossier."
    pkg, msg = approval_message(s, "REJECT", reason)
    res = s.am.reject(s.lid, reason, signature=sign(s.keys.pi, NS_APPROVAL, msg))
    assert res["decision_id"].startswith("REJ-")
    assert s.am.pending()["rejected"][0]["reason"] == reason
    assert any(reason in line for line in s.am.checkpoint_lines())
    dec, probs = s.am.valid_approval(s.lid)
    assert dec is None and "rejection" in probs[0]


def test_cli_approval_without_a_human_terminal_is_refused(s, monkeypatch):
    from core.memory import ResearchMemory
    from orchestrator import Display, Orchestrator
    ready(s)
    out = io.StringIO()
    orch = Orchestrator(root=s.env.root, config=s.env.cfg, memory=s.env.mem, verifier=s.env.sm._verifier,
                        display=Display(stream=out))
    orch._trust_anchor = s.keys.anchor
    monkeypatch.setattr("sys.stdin", io.StringIO(f"{s.lid} r1\n"))          # piped "confirmation" by an agent
    assert orch.approve_cmd(s.lid, None, None, None) == 1
    assert "REFUSED" in out.getvalue() and s.env.mem.decisions(s.lid) == []
    assert "HUMAN APPROVAL — EXACT SCOPE" in out.getvalue() and "package sha256" in out.getvalue()


# ------------------------------------------------------------------ full verification and promotion
class FullStub(FakeLean):
    def __init__(self, root, cfg, ok=True, comparator=True):
        super().__init__(root, cfg, "equiv")
        self.ok, self.comparator = ok, comparator

    def verify_trusted(self, full=True):
        rep = VerificationReport("HamiltonianQuantum")
        for st in ("scan", "build", "axiom_audit", "kernel_replay", "external_kernels", "paranoid"):
            rep.add(StageResult(st, self.ok, "ok" if self.ok else "failed"))
        rep.add(StageResult("statement_match", self.ok, "ok", {"justified": [APPROVED] if self.ok else []}))
        rep.add(StageResult("comparator", self.comparator, "lake comparator accepted"))
        rep.declarations = [{"name": APPROVED, "found": True, "kind": "theorem", "axioms": STD,
                             "approved": True, "type": "∀ (d e : ℕ), score d e ≤ 1"}]
        return rep


def make_orch(s, stub):
    from orchestrator import Display, Orchestrator
    orch = Orchestrator(root=s.env.root, config=s.env.cfg, memory=s.env.mem, verifier=stub,
                        display=Display(stream=io.StringIO()))
    orch._trust_anchor = s.keys.anchor
    return orch


def test_full_verification_promotes_only_with_valid_signed_approval(s):
    ready(s)
    stub = FullStub(s.env.root, s.env.cfg)
    orch = make_orch(s, stub)
    orch.verify(full=True)
    assert s.env.mem.get_lemma(s.lid)["status"] == "FORMALIZATION_PENDING"           # automated ≠ approved
    approve(s)
    orch.verify(full=True)
    assert s.env.mem.get_lemma(s.lid)["status"] == "FORMALLY_VERIFIED"
    checks = s.env.sm.status_of(s.lid)["checks"]
    for c in ("FULL_KERNEL_REPLAY", "FULL_AXIOM_AUDIT", "CHALLENGE_MATCHED", "EXTERNAL_KERNELS", "COMPARATOR",
              "APPROVED_ARTIFACT_INTEGRITY", "FULL_VERIFICATION"):
        assert checks[c]["result"] == PASS, c                                        # recorded separately
    assert checks["AUTOMATED_VERIFICATION_PASSED"]["result"] == PASS                 # kept as a distinct status
    assert s.am.unsupported_statuses() == []
    stub.ok = False                                                                  # failed verification
    orch.verify(full=True)
    assert s.env.mem.get_lemma(s.lid)["status"] == "FORMALIZATION_PENDING"
    assert s.env.sm.status_of(s.lid)["checks"]["FULL_VERIFICATION"]["result"] == FAIL


def test_promotion_refused_when_comparator_rejects_or_axioms_are_unauthorized(s):
    ready(s)
    approve(s)
    orch = make_orch(s, FullStub(s.env.root, s.env.cfg, comparator=False))
    orch.verify(full=True)
    assert s.env.mem.get_lemma(s.lid)["status"] == "FORMALIZATION_PENDING"
    stub = FullStub(s.env.root, s.env.cfg)
    real = stub.verify_trusted

    def bad_axioms(full=True):
        rep = real(full)
        rep.declarations[0].update(axioms=STD + ["HamiltonianQuantum.Research.magic"], approved=False)
        return rep
    stub.verify_trusted = bad_axioms
    make_orch(s, stub).verify(full=True)
    assert s.env.mem.get_lemma(s.lid)["status"] == "FORMALIZATION_PENDING"
    assert s.env.sm.status_of(s.lid)["checks"]["FULL_AXIOM_AUDIT"]["result"] == FAIL


def test_tampered_formally_verified_status_is_detected_and_downgraded(s):
    ready(s)
    s.env.mem.set_lemma_status(s.lid, "FORMALLY_VERIFIED")                            # direct database edit
    assert [b["lemma_id"] for b in s.am.unsupported_statuses()] == [s.lid]
    make_orch(s, FullStub(s.env.root, s.env.cfg)).verify(full=True)
    assert s.env.mem.get_lemma(s.lid)["status"] == "FORMALIZATION_PENDING"


def test_critical_result_expert_review_is_separate_scientific_assessment(tmp_path, config):
    env = make_env(tmp_path, config, obligation="OBL-ES-1")                       # critical obligation of the example pack
    keys = make_anchor(tmp_path)
    s = SimpleNamespace(env=env, keys=keys, lid=env.lid,
                        am=ApprovalManager(env.root, env.cfg, env.mem, specs=env.sm, anchor=keys.anchor))
    try:
        ready(s)
        approve(s)
        orch = make_orch(s, FullStub(env.root, env.cfg))
        orch.verify(full=True)
        assert env.mem.get_lemma(s.lid)["status"] == "FORMALLY_VERIFIED"  # all mocked technical gates + genuine test PI signature
        assert s.am.pending()["awaiting_expert_review"][0]["lemma_id"] == s.lid
        emsg = Path(s.am.inspect(s.lid)["paths"][".expert.msg"]).read_text()
        with pytest.raises(ApprovalError, match="signature rejected"):
            s.am.expert_review(s.lid, sign(keys.pi, NS_EXPERT, emsg))               # PI posing as expert
        with pytest.raises(ApprovalError, match="signature rejected"):
            s.am.expert_review(s.lid, sign(keys.rogue, NS_EXPERT, emsg))
        res = s.am.expert_review(s.lid, sign(keys.expert, NS_EXPERT, emsg))
        assert res["signer"] == "expert@uni"
        orch.verify(full=True)
        assert env.mem.get_lemma(s.lid)["status"] == "FORMALLY_VERIFIED"
    finally:
        cleanup(env)


def test_expert_key_that_may_also_approve_is_not_independent(s, tmp_path):
    allowed = s.keys.dir / "allowed_signers"
    allowed.chmod(0o644)
    lines = allowed.read_text().replace('namespaces="hq-expert-review"', 'namespaces="hq-expert-review,hq-human-approval"')
    allowed.write_text(lines)
    s.env.mem.update_lemma_fields(s.lid, title="Erdős–Straus conjecture step")    # critical marker
    ready(s)
    emsg = approval_message(s, "EXPERT_REVIEW")[1]
    with pytest.raises(ApprovalError, match="restricted"):
        s.am.expert_review(s.lid, sign(s.keys.expert, NS_EXPERT, emsg))


def test_challenge_stays_isolated_from_the_trusted_chain(s):
    ready(s)
    approve(s)
    v = LeanVerifier(s.env.root, s.env.cfg["lean"])
    allowed = v.allowed_imports_for(s.env.root / "HQApproved" / "L0001.lean")
    assert "HQResearch" in allowed and "HQChallenge" not in allowed
    issues = scan_text("import HQChallenge\ntheorem x : True := trivial\n", "HQApproved/X.lean", allowed, agent=True)
    assert any(i.kind == "import not allowed" for i in issues)
    for path in ("HQResearch/L0001.lean", "HQApproved/L0001.lean"):
        assert "HQChallenge" not in (s.env.root / path).read_text()
    ch = s.env.root / "verification" / "HQChallenge.lean"
    ch.write_text(ch.read_text().replace("-- END HQ-GENERATED-IMPORTS", "import HQResearch.L0001\n-- END HQ-GENERATED-IMPORTS"))
    assert any("isolation" in p for p in s.am.challenge_integrity())
