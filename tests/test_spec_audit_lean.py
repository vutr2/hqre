"""Real Lean 4.33.1 + Mathlib: the statement-comparison engine and the approval → challenge path on
synthetic statements about the trusted `score` (slow; run with --lean).

Fixture modules are written under HQResearch/DryRun, HQIndependentSpecs/DryRun, HQSpecBridges/DryRun,
HQComparisons/DryRun and HQApproved/DryRun and removed afterwards; the real challenge file, research
database, audit workspace and trust anchor are never touched."""
import copy
import json
import shutil
import subprocess
import uuid
from pathlib import Path

import pytest

from agents.verifier import LeanVerifier
from core.approval import NS_APPROVAL, NS_INFRA, ApprovalManager, package_sha
from core.external_audit import ExternalAuditManager, make_writable_tree
from core.memory import ResearchMemory
from core.spec_audit import PASS, SpecAuditManager

pytestmark = pytest.mark.lean
GEN_DIRS = ("HQResearch/DryRun", "HQIndependentSpecs/DryRun", "HQSpecBridges/DryRun", "HQComparisons/DryRun",
            "HQApproved/DryRun")

CANDIDATES = """import HamiltonianQuantum

namespace HamiltonianQuantum.Research.StmtTest{tag}

theorem correct (d e : ℕ) : score d e ≤ 1 := score_le_one d e
theorem swapped : ∀ e d : ℕ, score d e ≤ 1 := fun e d => score_le_one d e
theorem weakened (d e : ℕ) : score d e ≤ 2 := (score_le_one d e).trans (by norm_num)
theorem strengthened_hyp (d e : ℕ) (_hd : 2 ≤ d) : score d e ≤ 1 := score_le_one d e
theorem wrong_quantifier : ∃ d e : ℕ, score d e ≤ 1 := ⟨0, 0, score_le_one 0 0⟩
theorem wrong_domain (d e : Fin 10) : score d e ≤ 1 := score_le_one d e
theorem missing_convergence (a : ℕ → ℝ) (h0 : ∀ n, 0 ≤ a n) (_h1 : ∀ n, a n ≤ (1/2 : ℝ) ^ n) :
    0 ≤ ∑' n, a n := tsum_nonneg h0
theorem vacuous (d e : ℕ) (h : (1 : ℕ) = 2) : score d e ≤ 1 := absurd h (by decide)
theorem circular (h : ∀ d e : ℕ, score d e ≤ 1) : ∀ d e : ℕ, score d e ≤ 1 := h
theorem hidden_equiv (d e : ℕ) (h : 0 ≤ 1 - score d e) : score d e ≤ 1 := by linarith
def scoreAlt (_d _e : ℕ) : ℝ := 0
theorem modified_definition (d e : ℕ) : scoreAlt d e ≤ 1 := by simp [scoreAlt]
theorem stronger (d e : ℕ) : score d e ≤ 1 ∧ 0 ≤ score d e := ⟨score_le_one d e, score_nonneg d e⟩

end HamiltonianQuantum.Research.StmtTest{tag}
"""
SPECS = {"S1": "∀ d e : ℕ, score d e ≤ 1",
         "S2": "∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ (1/2 : ℝ) ^ n) → Summable a ∧ 0 ≤ ∑' n, a n",
         "S3": "∀ d e : ℕ, score d e < 2"}
# scenario → (candidate, spec, bridge?, acceptable outcomes)
MATRIX = {
    "correct_statement": ("correct", "S1", False, {"MATCHED_DEFEQ"}),
    "equivalent_statement": ("swapped", "S1", False, {"MATCHED_EQUIV"}),
    "candidate_stronger": ("stronger", "S1", False, {"MATCHED_IMPLIES"}),
    "weakened_conclusion": ("weakened", "S1", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "strengthened_hypothesis": ("strengthened_hyp", "S1", False, {"ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "incorrect_quantifier": ("wrong_quantifier", "S1", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "incorrect_domain": ("wrong_domain", "S1", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "missing_convergence": ("missing_convergence", "S2", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "vacuous_theorem": ("vacuous", "S1", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "circular_dependency": ("circular", "S1", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "hidden_equivalent_assumption": ("hidden_equiv", "S1", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "modified_definition": ("modified_definition", "S1", False, {"UNRESOLVED", "ONLY_SPEC_IMPLIES_CANDIDATE"}),
    "automation_insufficient": ("correct", "S3", False, {"UNRESOLVED"}),
    "kernel_checked_bridge": ("correct", "S3", True, {"MATCHED_IMPLIES"}),
}


@pytest.fixture
def lean_env(tmp_path, root, config):
    tag = uuid.uuid4().hex[:8]
    created: list[Path] = []
    cfg = copy.deepcopy(config)
    cfg["statement_audit"].update(independent_spec_dir="HQIndependentSpecs/DryRun", bridge_dir="HQSpecBridges/DryRun",
                                  certificate_dir="HQComparisons/DryRun")
    cfg["approval"]["approved_dir"] = "HQApproved/DryRun"
    cfg["lean"]["approved_dir"] = "HQApproved/DryRun"
    cfg["external_audit"]["workspace"] = str(tmp_path / "ws")
    mem = ResearchMemory(tmp_path / "research.db")
    mem.seed_obligations()
    yield {"tag": tag, "cfg": cfg, "mem": mem, "created": created, "tmp": tmp_path, "root": root}
    for d in GEN_DIRS:
        for p in (root / d).glob(f"*{tag}*"):
            p.unlink()
        for p in list((root / d).glob("*.lean")):
            if p in created or tag in p.read_text(errors="ignore"):
                p.unlink()
        build = root / ".lake" / "build" / "lib" / "lean" / d
        if build.is_dir():
            shutil.rmtree(build, ignore_errors=True)
        ir = root / ".lake" / "build" / "ir" / d
        if ir.is_dir():
            shutil.rmtree(ir, ignore_errors=True)
    if (tmp_path / "ws").exists():
        for s in (tmp_path / "ws" / "snapshots").iterdir():
            s.chmod(0o755)
        make_writable_tree(tmp_path / "ws")


def _write(env, rel: str, text: str) -> Path:
    p = env["root"] / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)
    env["created"].append(p)
    return p


def test_lean_comparison_matrix(lean_env):
    env, root, tag = lean_env, lean_env["root"], lean_env["tag"]
    sm = SpecAuditManager(root, env["cfg"], env["mem"])
    cand_mod = f"HQResearch.DryRun.StmtFix{tag}"
    _write(env, f"HQResearch/DryRun/StmtFix{tag}.lean", CANDIDATES.format(tag=tag))
    spec_mods, spec_consts = {}, {}
    for key, stmt in SPECS.items():
        ns = f"S_{key}{tag}"
        f = {"lean_opens": [], "lean_helper_definitions": [], "lean_statement": stmt}
        text = sm.render_spec_module(ns, f, f"HQS-TEST-{tag}", {"spec_id": f"SPEC-TEST-{key}", "sha256": "0" * 64})
        assert sm.lean_scan(text, ns) == []
        _write(env, f"HQIndependentSpecs/DryRun/{ns}.lean", text)
        spec_mods[key] = f"HQIndependentSpecs.DryRun.{ns}"
        spec_consts[key] = f"HQIndependentSpec.{ns}.statement"
    ns_cand = f"HamiltonianQuantum.Research.StmtTest{tag}"
    bridge = _write(env, f"HQSpecBridges/DryRun/Bridge{tag}.lean",
                    f"import {cand_mod}\nimport {spec_mods['S3']}\n\nnamespace HQSpecBridge.T{tag}\n\n"
                    f"theorem forward : (type_of% @{ns_cand}.correct) → {spec_consts['S3']} :=\n"
                    "  fun h => show ∀ d e : ℕ, HamiltonianQuantum.score d e < 2 from\n"
                    "    fun d e => lt_of_le_of_lt (h d e) (by norm_num)\n\n"
                    f"end HQSpecBridge.T{tag}\n")
    v = LeanVerifier(root, env["cfg"]["lean"])
    bridge_mod = f"HQSpecBridges.DryRun.Bridge{tag}"
    build = v.stage_build([cand_mod, *spec_mods.values(), bridge_mod])
    assert build.ok, build.detail
    pairs = [{"key": k, "ns": f"HQCompare.T{tag}.{k}", "cand": f"{ns_cand}.{c}", "spec": spec_consts[s],
              "bridge_fwd": f"HQSpecBridge.T{tag}.forward" if b else None}
             for k, (c, s, b, _) in MATRIX.items()]
    sm._verifier = v
    run = sm.run_comparison([cand_mod, *spec_mods.values(), bridge_mod], pairs, f"Matrix{tag}")
    assert run["complete"], run["errors"]
    assert run["project_axioms"] == []
    got = {k: sm.classify(run["results"][k], critical=False) for k in MATRIX}
    for k, (_, _, _, ok) in MATRIX.items():
        assert got[k]["outcome"] in ok, (k, got[k])
        # every candidate theorem itself is kernel-valid with clean axioms: failures are statement mismatches
        assert "sorryAx" not in run["results"][k]["cand_const"]["axioms"], k
    assert sm.classify(run["results"]["candidate_stronger"], critical=True)["result"] != PASS   # critical: equivalence
    assert "possibly vacuous" in " ".join(got["vacuous_theorem"]["warnings"] + got["circular_dependency"]["warnings"])
    Path(run["path"]).unlink()


def test_lean_end_to_end_statement_audit_comparison_approval_and_challenge(lean_env):
    from spec_fixtures import keygen, make_anchor, request_json, sign, statement_report
    env, root, tag, mem, cfg = lean_env, lean_env["root"], lean_env["tag"], lean_env["mem"], lean_env["cfg"]
    cand_rel = f"HQResearch/DryRun/E2E{tag}.lean"
    _write(env, cand_rel, f"import HamiltonianQuantum\n\nnamespace HamiltonianQuantum.Research.E2E{tag}\n\n"
                          "/-- Every score entry is at most one. -/\ntheorem bound (d e : ℕ) : score d e ≤ 1 :=\n"
                          "  score_le_one d e\n\n" f"end HamiltonianQuantum.Research.E2E{tag}\n")
    challenge_copy = f"HQApproved/DryRun/ChallengeCopy{tag}.lean"
    _write(env, challenge_copy, (root / "verification" / "HQChallenge.lean").read_text())
    cfg["lean"]["challenge_file"] = challenge_copy
    from agents.mock import demo_proposal, demo_review
    sid = mem.create_session("OBL-ES-2")
    p = demo_proposal("OBL-ES-2")
    p.update(classification="new_lemma", statement="For all natural numbers d, e: S_{d,e} ≤ 1.")
    cand = f"HamiltonianQuantum.Research.E2E{tag}.bound"
    p["lean"] = {"code": None, "theorem_names": [cand]}
    lid, rev = mem.upsert_lemma(p, sid, "FORMALIZATION_PENDING")
    mem.update_lemma_fields(lid, lean_module=cand_rel, lean_theorems=json.dumps([cand]))
    mem.add_review(lid, rev, demo_review("VALID"))
    ext = ExternalAuditManager(root, cfg, mem)
    ext.init_workspace()
    sm = SpecAuditManager(root, cfg, mem, ext=ext)
    sm.freeze(lid)
    req = request_json(type("E", (), {"ws": Path(cfg["external_audit"]["workspace"])}), sm.request(lid)["audit_id"])
    rep = statement_report(req, "∀ d e : ℕ, score d e ≤ 1")
    (Path(cfg["external_audit"]["workspace"]) / "completed" / f"{req['audit_id']}.report.json").write_text(json.dumps(rep))
    out = ext.import_reports(req["audit_id"])[0]
    assert out["accepted"] and out["ispec"], out
    env["created"].append(root / sm.active_ispec(lid)["module_path"])
    keys = make_anchor(env["tmp"])
    am = ApprovalManager(root, cfg, mem, specs=sm, anchor=keys.anchor)
    msg = am.infra_authorization_message("e2e test infrastructure")
    am.authorize_infra("e2e test infrastructure", signature=sign(keys.pi, NS_INFRA, msg))
    res = sm.compare(lid)                                          # real lake build, axiom audit, Lean, kernel replay
    assert res["outcome"] == "MATCHED_DEFEQ" and res["axiom_audit"] and res["automated"], res
    assert res["kernel"] is not False
    env["created"].append(root / res["certificate"]["path"])
    pkg = am.package(lid)
    sig = sign(keys.pi, NS_APPROVAL, am.message("APPROVE", package_sha(pkg), lid, pkg["revision"],
                                                pkg["infrastructure_version"]))
    appr = am.approve(lid, signature=sig)
    assert appr["challenge"]["problems"] == []
    approved_mod = f"HQApproved.DryRun.{lid}"
    env["created"].append(am.approved_path(lid))
    v = LeanVerifier(root, cfg["lean"])
    build = v.stage_build([approved_mod])                           # solution: candidate + certificate
    assert build.ok, build.detail
    st, decls = v.stage_axiom_audit([am.approved_name(lid)], [approved_mod])
    assert st.ok and set(decls[0]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, st.detail
    # the generated challenge statement elaborates and IS the approved specification (rfl, kernel-checked)
    ns = sm.active_ispec(lid)["module"].split(".")[-1]
    check = _write(env, f"HQApproved/DryRun/ChallengeCheck{tag}.lean",
                   (root / challenge_copy).read_text()
                   + f"\ntheorem HQChallengeCheck{tag} : (type_of% @{am.approved_name(lid)}) = HQIndependentSpec.{ns}.statement := rfl\n"
                   f"#print axioms HQChallengeCheck{tag}\n")
    r = subprocess.run([v.lake, "env", "lean", str(check)], cwd=root, capture_output=True, text=True, timeout=1800)
    errors = [l for l in (r.stdout + r.stderr).splitlines() if ": error" in l]
    assert not errors, errors
    assert "sorryAx" not in r.stdout.split(f"'HQChallengeCheck{tag}' depends on axioms")[-1]
    assert mem.get_lemma(lid)["status"] == "FORMALIZATION_PENDING"     # promotion only via --verify --full
