"""Independent statement auditing — frozen specifications, blind STATEMENT_AUDIT requests, import of the
independent Lean specification, comparison bookkeeping, bindings and infrastructure authorization.

Synthetic fixtures only (tests/spec_fixtures.py): no DeepSeek/Claude/Codex session, no real database
or workspace data. The real Lean toolchain is exercised by tests/test_spec_audit_lean.py (--lean)."""
import json
import os
import stat

import pytest

from core.external_audit import AuditError, canonical, sha256_text
from core.protocol import validate
from core.spec_audit import (FAIL, PASS, SPEC_ID_PATTERN, STATEMENT_REQUEST_SCHEMA, UNRESOLVED, SpecAuditManager,
                             SpecError, scan_formalization)
from spec_fixtures import (CAND, CLAIM, LEAN, PROOF, REVIEW_ISSUE, FakeLean, automated_pass, cleanup, import_statement,
                           make_env, request_json, statement_report, write_report)


@pytest.fixture
def env(tmp_path, config):
    e = make_env(tmp_path, config)
    yield e
    cleanup(e)


# ------------------------------------------------------------------ frozen specifications
def test_freeze_records_id_hash_and_never_changes_silently(env):
    res = env.sm.freeze(env.lid)
    spec = res["spec"]
    import re
    assert re.match(SPEC_ID_PATTERN, spec["spec_id"]) and spec["status"] == "ACTIVE"
    content = json.loads(spec["content"])
    assert spec["sha256"] == sha256_text(canonical(content)) and spec["spec_id"].endswith(spec["sha256"][:12])
    assert content["informal_claim"] == CLAIM
    assert [h["kind"] for h in content["hypotheses"]] == ["conditional_hypothesis"]     # background facts excluded
    assert PROOF not in spec["content"]                                                  # claim only, never the proof
    for field in ("definitions", "domains_and_quantifiers", "convergence_requirements", "conclusion"):
        assert field in content["unspecified_fields"]
    assert env.sm.freeze(env.lid)["changed"] is False                                    # identical → nothing recorded
    other = env.tmp / "weaker.json"
    other.write_text(json.dumps({"statement": "For all d, e ≥ 2: S_{d,e} ≤ 2.", "assumptions": []}))
    with pytest.raises(SpecError, match="reason"):
        env.sm.freeze(env.lid, str(other))                                               # no silent change
    with pytest.raises(SpecError, match="never changed automatically"):
        env.sm.freeze(env.lid, str(other), reason="a sufficiently long reason", auto=True)
    assert env.mem.active_spec(env.lid)["spec_id"] == spec["spec_id"]


def test_refreeze_invalidates_bound_results_and_independent_specs(env):
    automated_pass(env)
    st = env.sm.status_of(env.lid)
    assert st["automated_passed"]
    other = env.tmp / "changed.json"
    other.write_text(json.dumps({"statement": CLAIM + " (with d, e ≥ 2)", "assumptions": []}))
    res = env.sm.freeze(env.lid, str(other), reason="researcher-approved restriction to d, e ≥ 2")
    assert res["changed"] and res["previous"] and res["invalidated"] >= 5
    assert env.mem.frozen_spec(res["previous"]["spec_id"])["status"] == "SUPERSEDED"
    assert json.loads(env.mem.frozen_spec(res["previous"]["spec_id"])["content"])["informal_claim"] == CLAIM  # history kept
    st = env.sm.status_of(env.lid)
    assert not st["automated_passed"] and st["ispec"] is None
    assert all(not c["valid"] for c in st["checks"].values())
    assert {i["status"] for i in env.mem.independent_specs(env.lid)} == {"STALE"}


def test_auto_freeze_at_first_proposal_and_drift_is_recorded(env):
    from agents.mock import demo_proposal
    p = demo_proposal("OBL-ES-2")
    lid, rev = env.mem.upsert_lemma(p, env.sid)
    res = env.sm.on_revision(lid, rev, p)
    assert res["action"] == "frozen" and res["origin"]["kind"] == "first_revision"
    p2 = dict(p, lemma_id=lid, statement="For all d, e: 0 ≤ S_{d,e} ≤ 2.")             # weakened in a revision
    lid2, rev2 = env.mem.upsert_lemma(p2, env.sid)
    res2 = env.sm.on_revision(lid2, rev2, p2)
    assert res2["action"] == "drift" and "statement differs" in res2["differences"][0]
    assert json.loads(env.mem.active_spec(lid)["content"])["informal_claim"] == p["statement"]   # target unchanged
    assert any(e["event"] == "statement_drift" for e in env.mem.spec_events(lid))


def test_orchestrator_round_freezes_before_review_and_formalization(tmp_path, root, config):
    import io
    from agents.mock import ScriptedResearcher, ScriptedReviewer
    from core.memory import ResearchMemory
    from orchestrator import Display, Orchestrator
    from test_orchestrator import StubVerifier
    cfg = json.loads(json.dumps(config))
    cfg["lock_file"] = str(tmp_path / "writer.lock")
    cfg["lean"]["research_dir"] = str(tmp_path / "HQResearch")
    cfg["research_documents"]["directory"] = str(tmp_path / "docs")
    cfg["rag"]["database"] = str(tmp_path / "knowledge.db")
    cfg["rag"]["embedding"] = {"backend": "hashing", "hashing_dim": 512}
    cfg["rag"]["sources"] = {"documents": str(tmp_path / "docs"), "extra": [], "lean": []}
    cfg["external_audit"]["workspace"] = str(tmp_path / "ws")
    orch = Orchestrator(root=root, config=cfg, memory=ResearchMemory(tmp_path / "r.db"), researcher=ScriptedResearcher(),
                        reviewer=ScriptedReviewer(), verifier=StubVerifier(), display=Display(stream=io.StringIO()))
    orch.run(1)
    spec = orch.memory.active_spec("L0001")
    assert spec and json.loads(spec["origin"])["kind"] == "first_revision"
    first_review = orch.memory.reviews("L0001")[0]["created_at"]
    assert spec["created_at"] <= first_review                       # frozen before the adversarial review
    recs = {r["check_name"] for r in orch.memory.verification_records("L0001")}
    assert {"FORMALIZATION_PENDING", "AXIOM_AUDITED"} <= recs       # recorded individually after formalization


def test_package_original_is_reused_and_hash_checked(env):
    spec_dir = env.root / "audits" / env.lid / "specification"
    spec_dir.mkdir(parents=True)
    orig = spec_dir / f"original_{env.lid}.json"
    orig.write_text(json.dumps({"source": "Session 001", "statement": CLAIM, "indexing": "y j ↔ k = j+1",
                                "assumptions": [{"text": "finite energy", "kind": "conditional_hypothesis"}]}))
    import hashlib
    (spec_dir / "SHA256.json").write_text(json.dumps({f"specification/{orig.name}": hashlib.sha256(orig.read_bytes()).hexdigest()}))
    res = env.sm.freeze(env.lid)
    assert json.loads(res["spec"]["origin"])["kind"] == "package_original"
    assert json.loads(res["spec"]["content"])["indexing_conventions"] == "y j ↔ k = j+1"
    orig.write_text(orig.read_text().replace("finite energy", "bounded energy"))         # tampered original
    env.mem.supersede_spec(res["spec"]["spec_id"])
    with pytest.raises(SpecError, match="SHA-256"):
        env.sm.freeze(env.lid)


def test_circular_dependency_between_frozen_specs_is_rejected(env):
    from agents.mock import demo_proposal
    p = demo_proposal("OBL-ES-2")
    p["depends_on"] = [env.lid]
    lid2, _ = env.mem.upsert_lemma(p, env.sid)
    env.sm.freeze(lid2)                                                  # L0002 depends on L0001
    f = env.tmp / "circ.json"
    f.write_text(json.dumps({"statement": CLAIM, "assumptions": [], "depends_on": [lid2]}))
    with pytest.raises(SpecError, match="circular dependency"):
        env.sm.freeze(env.lid, str(f))                                   # L0001 → L0002 → L0001
    f.write_text(json.dumps({"statement": CLAIM, "assumptions": [], "depends_on": [env.lid]}))
    with pytest.raises(SpecError, match="depends on L0001 itself"):
        env.sm.freeze(env.lid, str(f))


# ------------------------------------------------------------------ blind STATEMENT_AUDIT export
def test_statement_request_is_blind(env):
    env.sm.freeze(env.lid)
    res = env.sm.request(env.lid)
    req = request_json(env, res["audit_id"])
    validate(req, STATEMENT_REQUEST_SCHEMA)
    assert req["kind"] == "STATEMENT_AUDIT" and req["fresh_session_required"] and res["audit_id"].startswith("HQS-")
    snap = env.ws / "snapshots" / res["audit_id"]
    files = sorted(p.relative_to(snap).as_posix() for p in snap.rglob("*") if p.is_file())
    assert files == ["1_frozen_specification/Definitions.lean", "1_frozen_specification/TASK.md",
                     "1_frozen_specification/dependencies.json", "1_frozen_specification/environment.json",
                     "1_frozen_specification/spec.json", "MANIFEST.json", "README.txt"]
    blob = "\n".join((snap / f).read_text() for f in files)
    for secret in ("CANDIDATE-PROOF-MARKER", "residue blocks", REVIEW_ISSUE[:40], CAND, "score_le_one'", "VALID"):
        assert secret not in blob, secret
    row = env.mem.external_audit(res["audit_id"])
    assert row["kind"] == "STATEMENT_AUDIT" and row["spec_id"] == res["spec_id"] and row["status"] == "PENDING"
    assert not os.access(snap, os.W_OK)
    with pytest.raises(AuditError, match="already has a pending statement audit"):
        env.sm.request(env.lid)


def test_candidate_proof_leakage_is_refused(env):
    f = env.tmp / "leaky.json"
    f.write_text(json.dumps({"statement": CLAIM + " Proof idea: " + PROOF, "assumptions": []}))
    env.sm.freeze(env.lid, str(f))
    with pytest.raises(AuditError, match="staged disclosure"):
        env.sm.request(env.lid)
    f2 = env.tmp / "leaky2.json"
    f2.write_text(json.dumps({"statement": CLAIM + f" Formally: {CAND}.", "assumptions": []}))
    env.sm.freeze(env.lid, str(f2), reason="operator edit that names the candidate theorem")
    with pytest.raises(AuditError, match="names the candidate theorem"):
        env.sm.request(env.lid)
    assert not any(a.get("kind") == "STATEMENT_AUDIT" for a in env.mem.external_audits(env.lid))


def test_proof_snapshots_are_sealed_while_statement_audit_pending(env):
    proof = env.ext.request(env.lid)                                    # a proof audit exported first
    psnap = env.ws / "snapshots" / proof["audit_id"]
    env.sm.freeze(env.lid)
    res = env.sm.request(env.lid)
    assert res["sealed"] == [f"snapshots/{proof['audit_id']}"]
    assert stat.S_IMODE(psnap.stat().st_mode) == 0 and not os.access(psnap, os.R_OK)
    assert any("unreadable" in w for w in request_json(env, res["audit_id"])["blindness_warnings"])
    with pytest.raises(AuditError, match="STATEMENT_AUDIT"):
        env.ext.request(env.lid)                                        # no new proof snapshot meanwhile
    env.ext._verify_snapshot(env.mem.external_audit(proof["audit_id"]))  # integrity still checkable (and resealed)
    assert stat.S_IMODE(psnap.stat().st_mode) == 0
    write_report(env, statement_report(request_json(env, res["audit_id"])))
    assert env.ext.import_reports(res["audit_id"])[0]["accepted"]
    assert stat.S_IMODE(psnap.stat().st_mode) == 0o555                  # unsealed after the import


# ------------------------------------------------------------------ import
def test_statement_import_writes_scanned_module_and_records_ai_statement_audit(env):
    out = import_statement(env)
    assert out["accepted"] and out["kind"] == "STATEMENT_AUDIT" and out["ispec"]
    ispec = env.sm.active_ispec(env.lid)
    text = (env.root / ispec["module_path"]).read_text()
    assert ispec["module_path"].startswith("HQIndependentSpecs/S_") and "abbrev statement : Prop :=\n  ∀ d e : ℕ, score d e ≤ 1" in text
    assert "import HQChallenge" not in text and "namespace HQIndependentSpec." in text
    assert env.sm.lean_scan(text, "x.lean") == []
    rec = env.sm.status_of(env.lid)["checks"]["AI_STATEMENT_AUDITED"]
    assert rec["result"] == PASS and rec["valid"]
    assert env.mem.get_lemma(env.lid)["status"] == "FORMALIZATION_PENDING"           # never promotes
    assert env.mem.get_lemma(env.lid)["external_audit_status"] is None               # separate from proof audits


@pytest.mark.parametrize("over, reason", [
    ({"independence": {"fresh_session": False}}, "independence not established"),
    ({"independence": {"saw_candidate_or_proof_material": True}}, "independence not established"),
    ({"overall_verdict": "FORMALLY_VERIFIED"}, "schema violation"),
    ({"spec_sha256": "f" * 64}, "mismatch"),
    ({"claim_is_well_posed": "no"}, "inconsistent report"),
])
def test_statement_import_rejections(env, over, reason):
    env.sm.freeze(env.lid)
    res = env.sm.request(env.lid)
    write_report(env, statement_report(request_json(env, res["audit_id"]), **over))
    out = env.ext.import_reports(res["audit_id"])[0]
    assert not out["accepted"] and reason in out["reason"]
    assert env.sm.active_ispec(env.lid) is None and not list((env.root).glob("HQIndependentSpecs/*.lean"))


def test_stale_statement_audit_is_rejected_after_refreeze(env):
    env.sm.freeze(env.lid)
    res = env.sm.request(env.lid)
    rep = statement_report(request_json(env, res["audit_id"]))
    f = env.tmp / "new.json"
    f.write_text(json.dumps({"statement": CLAIM + " (restated)", "assumptions": []}))
    env.sm.freeze(env.lid, str(f), reason="explicit decision to restate the claim")
    write_report(env, rep)
    out = env.ext.import_reports(res["audit_id"])[0]
    assert not out["accepted"] and "stale" in out["reason"]


@pytest.mark.parametrize("stmt, helpers, needle", [
    ("∀ d e : ℕ, score d e ≤ 1 := by sorry", [], "tactic block"),
    ("True", [{"name": "evil", "lean": "def evil : Nat := 1\n#eval IO.println 1"}], "#command"),
    ("True", [{"name": "ax", "lean": "def ax : Prop := True\naxiom bad : False"}], "command keyword"),
    ("True", [{"name": "score", "lean": "def score (d e : Nat) : Nat := 0"}], "shadows an approved definition"),
    ("HamiltonianQuantum.Research.score_le_one' = HamiltonianQuantum.Research.score_le_one'", [], "candidate"),
    ("True -- comment\nend HQIndependentSpec", [], "comment"),
])
def test_malicious_or_invalid_lean_in_report_is_never_written(env, stmt, helpers, needle):
    out = import_statement(env, stmt, helpers=helpers)
    assert out["accepted"] and not out["ispec"]                                  # audit kept, Lean text refused
    assert any(needle in p for p in out["policy_problems"]), out["policy_problems"]
    assert not list(env.root.glob("HQIndependentSpecs/*.lean"))
    rec = env.sm.status_of(env.lid)["checks"]["AI_STATEMENT_AUDITED"]
    assert rec["result"] == FAIL


def test_independent_spec_is_reused_when_unchanged_and_refreshed_when_definitions_change(env):
    import_statement(env)
    with pytest.raises(AuditError, match="reused"):
        env.sm.request(env.lid)                                               # token efficiency: no new audit
    assert env.sm.eligible() == []
    (env.root / "HQResearch" / "L0001.lean").write_text(LEAN.replace("CANDIDATE-PROOF-MARKER", "new candidate revision"))
    rec = env.sm.status_of(env.lid)["checks"]["AI_STATEMENT_AUDITED"]
    assert rec["valid"]                                                       # not bound to the candidate
    defs = env.root / "HamiltonianQuantum" / "Definitions.lean"
    defs.write_text(defs.read_text().replace(":= 0", ":= 7"))                  # approved definition changed
    rec = env.sm.status_of(env.lid)["checks"]["AI_STATEMENT_AUDITED"]
    assert not rec["valid"] and any("definitions" in p for p in rec["problems"])
    assert env.sm.active_ispec(env.lid) is None
    assert env.sm.request(env.lid)["audit_id"]                               # a new statement audit is allowed


# ------------------------------------------------------------------ comparison bookkeeping (scripted Lean)
def test_classification_never_accepts_weaker_vacuous_or_unchecked_results(env):
    sm = env.sm
    ok = {"found": True, "kind": "theorem", "axioms": ["propext"]}
    bad = {"found": True, "kind": "theorem", "axioms": ["propext", "sorryAx"]}
    spec = {"found": True, "kind": "def", "axioms": []}

    def res(**k):
        base = {t: bad for t in ("defeq", "forward", "backward", "spec_trivial", "cand_trivial")}
        base.update(cand_const=ok, spec_const=spec)
        base.update({t: ok for t, v in k.items() if v is True})
        base.update({t: v for t, v in k.items() if isinstance(v, dict)})
        return base

    assert sm.classify(res(defeq=True), False)["outcome"] == "MATCHED_DEFEQ"
    assert sm.classify(res(forward=True, backward=True), True)["result"] == PASS
    assert sm.classify(res(forward=True), False)["result"] == PASS                          # ordinary lemma
    assert sm.classify(res(forward=True), True)["result"] == UNRESOLVED                     # critical: equivalence
    assert sm.classify(res(forward=True, spec_trivial=True), False)["result"] == UNRESOLVED  # vacuous spec
    assert sm.classify(res(backward=True), False)["outcome"] == "ONLY_SPEC_IMPLIES_CANDIDATE"
    assert sm.classify(res(), False)["outcome"] == "UNRESOLVED"
    assert sm.classify(res(defeq=True, spec_const={"found": True, "kind": "def", "axioms": ["sorryAx"]}),
                       False)["outcome"] == "INVALID_SPEC"
    assert sm.classify(res(defeq=True, cand_const={"found": True, "kind": "theorem",
                                                   "axioms": ["propext", "magic"]}), False)["result"] == FAIL
    assert sm.classify(res(defeq=True), False, ["HQResearch.L0001.magic"])["result"] == FAIL
    assert "possibly vacuous" in sm.classify(res(backward=True, cand_trivial=True), False)["warnings"][0]


def test_compare_records_each_check_separately_and_never_promotes(env):
    out = automated_pass(env, "equiv")
    assert out["outcome"] == "MATCHED_EQUIV" and out["automated"] and out["certificate"]
    st = env.sm.status_of(env.lid)
    for c in ("AI_STATEMENT_AUDITED", "AXIOM_AUDITED", "KERNEL_VERIFIED", "INDEPENDENT_SPEC_MATCHED",
              "AUTOMATED_VERIFICATION_PASSED"):
        assert st["checks"][c]["result"] == PASS and st["checks"][c]["valid"], c
    assert st["checks"]["HUMAN_REVIEW_PENDING"]["result"] == "PENDING"
    rec = st["checks"]["INDEPENDENT_SPEC_MATCHED"]["record"]
    for field in ("spec_id", "spec_sha256", "candidate", "candidate_statement_sha256", "proof_source_sha256",
                  "definitions_sha256", "dependency_versions", "lean_version", "mathlib_commit", "infra_version",
                  "audit_id", "ispec_id"):
        assert rec[field], field                                                         # bound to everything
    assert env.mem.get_lemma(env.lid)["status"] == "FORMALIZATION_PENDING"
    cmp = (env.root / json.loads(rec["detail"])["comparison_file"]).read_text()
    assert f"type_of% @{CAND}" in cmp and "score d e ≤ 1" not in cmp               # referenced by name, not copied
    cert = env.root / out["certificate"]["path"]
    assert cert.is_file() and "theorem forward" in cert.read_text() and "spec_trivial" not in cert.read_text()


@pytest.mark.parametrize("outcome", ["weaker", "none"])
def test_kernel_valid_candidate_that_fails_comparison_is_not_automated(env, outcome):
    out = automated_pass(env, outcome)                     # candidate compiles, axioms clean, kernel replays …
    assert out["axiom_audit"] and out["kernel"]
    assert not out["automated"] and out["match_result"] in (FAIL, UNRESOLVED)        # … but does not match
    st = env.sm.status_of(env.lid)
    assert st["checks"]["AUTOMATED_VERIFICATION_PASSED"]["result"] == FAIL
    assert "HUMAN_REVIEW_PENDING" not in st["checks"]


def test_critical_result_needs_equivalence_not_implication(tmp_path, config):
    env = make_env(tmp_path, config, obligation="OBL-ES-1")            # critical obligation of the example pack
    try:
        out = automated_pass(env, "implies")
        assert out["critical"] and out["outcome"] == "MATCHED_IMPLIES" and out["match_result"] == UNRESOLVED
        assert not out["automated"]
    finally:
        cleanup(env)


def test_untrusted_challenge_dependency_stops_before_compilation(env):
    (env.root / "HQResearch" / "L0001.lean").write_text("import HQChallenge\n" + LEAN)
    out = automated_pass(env)
    assert out["stopped"] == "scan" and "import not allowed" in out["reason"]
    assert ("build", ["HQResearch.L0001"]) not in env.sm._verifier.calls           # never compiled
    st = env.sm.status_of(env.lid)
    assert st["checks"]["KERNEL_VERIFIED"]["result"] == FAIL and not st["automated_passed"]


def test_unauthorized_axioms_fail_the_axiom_audit(env):
    out = automated_pass(env, "defeq", cand_axioms=["propext", "sorryAx"])
    assert not out["automated"]
    st = env.sm.status_of(env.lid)
    assert st["checks"]["AXIOM_AUDITED"]["result"] == FAIL
    assert st["checks"]["INDEPENDENT_SPEC_MATCHED"]["result"] == FAIL        # CANDIDATE_INVALID


def test_bindings_invalidate_results_when_artifacts_change(env):
    automated_pass(env)
    cand = env.root / "HQResearch" / "L0001.lean"
    cand.write_text(cand.read_text().replace("score d e ≤ 1 :=", "score d e ≤ 2 :="))   # candidate statement changed
    st = env.sm.status_of(env.lid)
    assert not st["automated_passed"]
    assert any("candidate proof source changed" in p for p in st["checks"]["INDEPENDENT_SPEC_MATCHED"]["problems"])
    assert st["checks"]["AI_STATEMENT_AUDITED"]["valid"]                     # the independent spec stays reusable


def test_infrastructure_changes_need_authorization_and_invalidate_results(tmp_path, config):
    fresh = make_env(tmp_path / "fresh", config, baseline=False)
    with pytest.raises(SpecError, match="no recorded baseline"):
        fresh.sm.infra.require()
    with pytest.raises(SpecError, match="no recorded baseline"):
        fresh.sm.compare(fresh.lid)
    cleanup(fresh)
    env = make_env(tmp_path / "env", config)
    automated_pass(env)
    assert env.sm.status_of(env.lid)["automated_passed"]
    (env.root / "agents").mkdir()
    (env.root / "agents" / "verifier.py").write_text("# silently modified verifier\n")
    with pytest.raises(SpecError, match="agents/verifier.py"):
        env.sm.infra.require()
    assert not env.sm.status_of(env.lid)["automated_passed"]                     # results bound to the old version
    with pytest.raises(SpecError):
        env.sm.compare(env.lid)
    res = env.sm.infra.record("reviewed verifier change (synthetic)")
    assert res["recorded"] and res["invalidated"] > 0 and "agents/verifier.py" in res["changed"]
    challenge = env.root / "verification" / "HQChallenge.lean"
    challenge.write_text(challenge.read_text().replace("True", "1 = 1"))      # approved spec file edited by hand
    assert "verification/HQChallenge.lean#base" in env.sm.infra.status()["changed"]
    cleanup(env)


def test_formally_verified_is_not_a_recordable_check(env):
    import sqlite3
    with pytest.raises(sqlite3.IntegrityError):
        env.mem.add_verification_record({"lemma_id": env.lid, "check_name": "FORMALLY_VERIFIED", "result": PASS,
                                         "detail": "x"})


def test_spec_policy_accepts_ordinary_specifications():
    f = {"lean_statement": "∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Summable a ∧ 0 ≤ ∑' n, a n",
         "lean_helper_definitions": [{"name": "tail", "lean": "noncomputable def tail (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k, a (n + k)"}]}
    assert scan_formalization(f, {"score"}) == []
