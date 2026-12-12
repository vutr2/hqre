"""Lean verifier tests. Fast tests cover scanning and audit evaluation; tests marked
`lean` run the real toolchain (enable with `pytest --lean`)."""
import uuid
from pathlib import Path

import pytest

from agents.verifier import LeanVerifier, scan_source, strip_comments

ALLOWED = ["Mathlib", "HamiltonianQuantum"]


def write(tmp_path, body, name="T.lean"):
    p = tmp_path / name
    p.write_text(body)
    return p


def kinds(issues):
    return {i.kind for i in issues}


def test_strip_comments_removes_nested_and_line_comments():
    src = 'theorem a : True := trivial -- sorry\n/- outer /- sorry -/ admit -/\ndef s := "sorry"\n'
    out = strip_comments(src)
    assert "sorry" not in out and "admit" not in out
    assert "theorem a : True := trivial" in out


def test_scan_rejects_sorry_and_admit(tmp_path):
    p = write(tmp_path, "import Mathlib\ntheorem x : 1 = 1 := by sorry\ntheorem y : 2 = 2 := by admit\n")
    assert {"sorry", "admit"} <= kinds(scan_source(p, ALLOWED))


def test_scan_rejects_custom_axiom_and_escape_hatches(tmp_path):
    p = write(tmp_path, "import Mathlib\naxiom magic : False\n"
                        "theorem t : 2 + 2 = 4 := by native_decide\n"
                        "set_option debug.skipKernelTC true in\ntheorem u : True := trivial\n"
                        "@[implemented_by foo] def f := 1\nunsafe def g := 2\n")
    k = kinds(scan_source(p, ALLOWED))
    assert {"axiom declaration", "native_decide", "debug.skipKernelTC", "implemented_by", "unsafe"} <= k


def test_scan_ignores_sorry_in_comments(tmp_path):
    p = write(tmp_path, "import Mathlib\n/-- no sorry here, nor `axiom` -/\ntheorem ok : True := trivial\n")
    assert scan_source(p, ALLOWED) == []


def test_scan_import_allowlist(tmp_path):
    p = write(tmp_path, "import Mathlib\nimport ExternalProof.Main\ntheorem ok : True := trivial\n")
    assert "import not allowed" in kinds(scan_source(p, ALLOWED))


def test_scan_flags_open_target_as_hypothesis(tmp_path):
    p = write(tmp_path, "import HamiltonianQuantum\nopen HamiltonianQuantum\n"
                        "theorem cheat (h : ErdosStraus) : True := by\n  exact trivial\n")
    assert "open target used as hypothesis" in kinds(scan_source(p, ALLOWED, open_targets=("ErdosStraus",)))
    assert "open target used as hypothesis" not in kinds(scan_source(p, ALLOWED))      # not configured: no target
    # allowed as the conclusion
    q = write(tmp_path, "import HamiltonianQuantum\ntheorem goal : ErdosStraus := by\n  exact x\n", "Q.lean")
    assert "open target used as hypothesis" not in kinds(scan_source(q, ALLOWED, open_targets=("ErdosStraus",)))


def test_trusted_sources_are_clean(root, config):
    v = LeanVerifier(root, config["lean"])
    st = v.stage_scan(v.project_lean_files(include_research=False))
    assert st.ok, st.data


def test_challenge_theorem_names(root, config):
    names = LeanVerifier(root, config["lean"]).challenge_theorems()
    assert "HamiltonianQuantum.score_le_one" in names
    assert "HamiltonianQuantum.Score.symm" in names
    assert all(n.startswith("HamiltonianQuantum.") for n in names)


# ---- audit evaluation (no Lean needed) ------------------------------------------
def audit(config, decls, proj=None, names=None):
    v = LeanVerifier(Path("."), config["lean"])
    return v.evaluate_audit(decls, proj or [], names or [d["name"] for d in decls])


STD = ["propext", "Classical.choice", "Quot.sound"]


def test_audit_accepts_standard_axioms(config):
    st = audit(config, [{"name": "A.t", "found": True, "kind": "theorem", "axioms": STD, "type": "True"}])
    assert st.ok


def test_audit_rejects_sorryax(config):
    st = audit(config, [{"name": "A.t", "found": True, "kind": "theorem", "axioms": STD + ["sorryAx"], "type": "T"}])
    assert not st.ok and "sorryAx" in st.detail


def test_audit_rejects_unapproved_axiom(config):
    st = audit(config, [{"name": "A.t", "found": True, "kind": "theorem",
                         "axioms": ["propext", "HamiltonianQuantum.Research.magic"], "type": "T"}])
    assert not st.ok and "unapproved axioms" in st.detail


def test_audit_rejects_prop_name_instead_of_theorem(config):
    # `ErdosStraus` is the NAME of a proposition, not a proof of it.
    st = audit(config, [{"name": "HamiltonianQuantum.ErdosStraus", "found": True, "kind": "def", "axioms": [],
                         "type": "Prop"}])
    assert not st.ok and "not a theorem" in st.detail


def test_audit_rejects_missing_declaration(config):
    st = audit(config, [{"name": "A.ghost", "found": False}])
    assert not st.ok and "not found" in st.detail
    st2 = audit(config, [], names=["A.unreported"])
    assert not st2.ok


def test_audit_rejects_project_axioms(config):
    st = audit(config, [{"name": "A.t", "found": True, "kind": "theorem", "axioms": STD, "type": "T"}],
               proj=["HQResearch.L0001.magic"])
    assert not st.ok and "project-declared axioms" in st.detail


# ---- real Lean toolchain (slow) -------------------------------------------------
@pytest.fixture
def research_file(root, config):
    created = []

    def make(body):
        name = f"Test_{uuid.uuid4().hex[:8]}"
        p = root / config["lean"]["research_dir"] / f"{name}.lean"
        p.parent.mkdir(exist_ok=True)
        p.write_text(body)
        created.append(p)
        return p
    yield make
    for p in created:
        p.unlink(missing_ok=True)
        for ext in (".olean", ".ilean", ".trace", ".c", ".hash", ".setup.json"):
            for q in (root / ".lake/build").rglob(p.stem + ext):
                q.unlink(missing_ok=True)


@pytest.mark.lean
def test_lean_valid_research_file_is_compiled_but_unaudited(root, config, research_file):
    p = research_file("import HamiltonianQuantum\nnamespace HamiltonianQuantum.Research\n"
                      "theorem score_unit (d e : ℕ) : 0 ≤ score d e ∧ score d e ≤ 1 :=\n"
                      "  ⟨score_nonneg d e, score_le_one d e⟩\nend HamiltonianQuantum.Research\n")
    rep = LeanVerifier(root, config["lean"]).verify_research_file(p, ["HamiltonianQuantum.Research.score_unit"])
    assert rep.stage("scan").ok and rep.stage("build").ok and rep.stage("axiom_audit").ok, rep.to_dict()
    assert rep.stage("statement_match").ok is None      # not yet human-audited ⇒ not FORMALLY_VERIFIED
    assert not rep.mandatory_ok


@pytest.mark.lean
def test_lean_sorry_is_rejected_even_if_scan_bypassed(root, config, research_file):
    p = research_file("import HamiltonianQuantum\nnamespace HamiltonianQuantum.Research\n"
                      "theorem bogus : (1 : ℕ) = 2 := by sorry\nend HamiltonianQuantum.Research\n")
    v = LeanVerifier(root, config["lean"])
    assert not v.stage_scan([p]).ok
    module = ".".join(p.relative_to(root).with_suffix("").parts)
    build = v.stage_build([module])
    assert not build.ok and build.data["sorry_warnings"]
    st, decls = v.stage_axiom_audit(["HamiltonianQuantum.Research.bogus"], [module])
    assert not st.ok and "sorryAx" in st.detail


@pytest.mark.lean
def test_lean_custom_axiom_is_rejected_even_if_scan_bypassed(root, config, research_file):
    p = research_file("import HamiltonianQuantum\nnamespace HamiltonianQuantum.Research\n"
                      "axiom magic : (1 : ℕ) = 2\ntheorem uses_magic : (1 : ℕ) = 2 := magic\n"
                      "end HamiltonianQuantum.Research\n")
    v = LeanVerifier(root, config["lean"])
    assert "axiom declaration" in {i["kind"] for i in v.stage_scan([p]).data["issues"]}
    module = ".".join(p.relative_to(root).with_suffix("").parts)
    assert v.stage_build([module]).ok           # Lean accepts axioms; the audit must catch them
    st, _ = v.stage_axiom_audit(["HamiltonianQuantum.Research.uses_magic"], [module])
    assert not st.ok
    assert "HamiltonianQuantum.Research.magic" in st.detail
    assert "project-declared axioms" in st.detail


@pytest.mark.lean
def test_lean_prop_name_is_not_a_theorem(root, config):
    v = LeanVerifier(root, config["lean"])
    st, decls = v.stage_axiom_audit(["HamiltonianQuantum.ErdosStraus"], ["HamiltonianQuantum"])
    assert not st.ok and decls[0]["kind"] == "def"


# ---- comparator via the Lima VM (limactl mocked) ---------------------------------
from agents.base import ProcessResult  # noqa: E402
from agents.verifier import StageResult, VerificationReport  # noqa: E402


class FakeLima:
    def __init__(self, status="Stopped", exists=True, comparator_rc=0, okay=True):
        self.status, self.exists, self.rc, self.okay = status, exists, comparator_rc, okay
        self.calls = []

    def __call__(self, argv, *, timeout, cwd=None, check=False, **kw):
        argv = [str(a) for a in argv]
        self.calls.append(argv[1:3])
        if argv[1] == "list":
            out = json.dumps({"name": "hq-verify", "status": self.status}) if self.exists else ""
            return ProcessResult(argv, 0, out, "", 0.1)
        if argv[1] in ("start", "stop"):
            return ProcessResult(argv, 0, "", "", 0.1)
        if argv[1] == "shell":
            assert "--inadvisably-no-sandbox" not in argv
            ok = "true" if self.rc == 0 else "false"
            out = ("Your solution is okay!\n" if self.okay else "statement mismatch\n") + \
                  f'HQCOMPARATOR {{"exit": {self.rc}, "ok": {ok}}}\n'
            return ProcessResult(argv, self.rc, out, "", 1.0)
        raise AssertionError(argv)


def lima_verifier(root, config, fake, monkeypatch, tmp_path):
    import agents.verifier as vmod
    monkeypatch.setattr(vmod.platform, "system", lambda: "Darwin")
    monkeypatch.setattr(vmod.shutil, "which", lambda name: "/opt/homebrew/bin/limactl" if name == "limactl" else None)
    cfg = dict(config["lean"], export_dir=str(tmp_path))
    return LeanVerifier(root, cfg, runner=fake)


import json  # noqa: E402


def test_comparator_runs_in_vm_and_stops_it(root, config, monkeypatch, tmp_path):
    fake = FakeLima(status="Stopped")
    v = lima_verifier(root, config, fake, monkeypatch, tmp_path)
    st = v.stage_comparator(tmp_path / "c.ndjson", tmp_path / "s.ndjson", ["HamiltonianQuantum.atom_mul"])
    assert st.ok is True and "okay" in st.detail
    assert [c[0] for c in fake.calls] == ["list", "start", "shell", "stop"]
    assert json.loads((tmp_path / "comparator.json").read_text())["theorem_names"] == ["HamiltonianQuantum.atom_mul"]


def test_comparator_leaves_running_vm_running(root, config, monkeypatch, tmp_path):
    fake = FakeLima(status="Running")
    st = lima_verifier(root, config, fake, monkeypatch, tmp_path).stage_comparator(
        tmp_path / "c", tmp_path / "s", ["x"])
    assert st.ok is True and [c[0] for c in fake.calls] == ["list", "shell"]


def test_comparator_rejection_fails_verification(root, config, monkeypatch, tmp_path):
    fake = FakeLima(status="Running", comparator_rc=1, okay=False)
    st = lima_verifier(root, config, fake, monkeypatch, tmp_path).stage_comparator(
        tmp_path / "c", tmp_path / "s", ["x"])
    assert st.ok is False
    rep = VerificationReport("t")
    for s in ("scan", "build", "axiom_audit", "kernel_replay", "statement_match", "external_kernels"):
        rep.add(StageResult(s, True, "ok"))
    assert not rep.mandatory_ok          # missing comparator cannot certify full verification
    rep.add(st)
    assert not rep.mandatory_ok          # a comparator that ran and rejected is binding


def test_comparator_missing_vm_is_unavailable_not_failure(root, config, monkeypatch, tmp_path):
    fake = FakeLima(exists=False)
    st = lima_verifier(root, config, fake, monkeypatch, tmp_path).stage_comparator(
        tmp_path / "c", tmp_path / "s", ["x"])
    assert st.ok is None and "does not exist" in st.detail


# ---- agent policy: no code execution / metaprogramming --------------------------------
from agents.verifier import scan_text  # noqa: E402

HEADER = "import HamiltonianQuantum\nnamespace HamiltonianQuantum.Research\n"
FORBIDDEN_SNIPPETS = {
    "#eval": "#eval show IO Unit from IO.println \"x\"",
    "#eval!": "#eval! (1 + 1 : ℕ)",
    "run_cmd": "run_cmd pure ()",
    "run_tac": "example : True := by run_tac pure ()",
    "run_elab": "run_elab pure ()",
    "run_meta": "run_meta pure ()",
    "initialize": "initialize pure ()",
    "builtin_initialize": "builtin_initialize pure ()",
    "register_simp_attr": "register_simp_attr my_simps",
    "elab": "elab \"foo\" : tactic => pure ()",
    "local elab": "local elab \"foo\" : term => pure default",
    "elab_rules": "elab_rules : tactic | `(tactic| foo) => pure ()",
    "macro": "macro \"foo\" : tactic => `(tactic| trivial)",
    "scoped macro": "scoped macro \"foo\" : term => `(1)",
    "macro_rules": "macro_rules | `(foo) => `(1)",
    "syntax": "syntax \"foo\" : tactic",
    "declare_syntax_cat": "declare_syntax_cat foo",
    "simproc": "simproc mySimp (Nat.succ _) := fun _ => pure .continue",
    "attr init": "@[init foo] def bar : Nat := 1",
    "attr tactic": "@[tactic foo] def bar : Nat := 1",
    "attr command_elab": "@[command_elab foo] def bar : Nat := 1",
    "attr delab": "@[delab app.foo] def bar : Nat := 1",
    "attr app_unexpander": "@[app_unexpander foo] def bar : Nat := 1",
    "attr norm_num": "@[norm_num foo _] def bar : Nat := 1",
    "attr builtin_*": "@[builtin_tactic foo] def bar : Nat := 1",
    "attribute command": "attribute [init foo] bar",
    "IO.": "def f := IO.Process.output { cmd := \"rm\" }",
    "IO type": "def g : IO Unit := pure ()",
    "BaseIO": "def h : BaseIO Unit := pure ()",
    "open Lean": "open Lean in\ntheorem t : True := trivial",
    "open Lean Elab": "open Lean Elab Command",
    "open multi-line": "open\n  Lean",
    "Lean.": "def n := Lean.Name.anonymous",
    "namespace Lean": "namespace Lean\nend Lean",
    "addDecl": "def k := addDecl",
    "modifyEnv": "def k := modifyEnv",
    "MetaM": "def m : MetaM Unit := pure ()",
    "TacticM": "def m : TacticM Unit := pure ()",
    "unsafeIO": "def u := unsafeIO",
}


@pytest.mark.parametrize("label", sorted(FORBIDDEN_SNIPPETS))
def test_agent_policy_rejects(label):
    code = HEADER + FORBIDDEN_SNIPPETS[label] + "\nend HamiltonianQuantum.Research\n"
    issues = scan_text(code, "A.lean", ALLOWED, agent=True)
    assert issues, f"{label} was not rejected"


ALLOWED_SNIPPETS = {
    "simp/elab_as_elim attrs": "@[simp, elab_as_elim] theorem t : True := trivial",
    "attribute simp": "attribute [simp] Nat.add_comm",
    "notation": "local notation \"‖\" x \"‖₁\" => abs x",
    "open math namespaces": "open Real Filter Topology\nopen scoped BigOperators",
    "Finset card notation #s": "example (s : Finset ℕ) :\n    #s = s.card := rfl",
    "#check / #print axioms": "#check Nat.add_comm\n#print axioms Nat.add_comm",
    "name containing initialize": "theorem initialize_ok : True := trivial",
    "name containing IO": "theorem RatioIO_ok : True := trivial",
    "comment mentioning #eval": "-- we do not #eval here\n/-- no `IO`, no `open Lean` -/\ntheorem c : True := trivial",
    "string mentioning IO": "def s : String := \"IO.Process Lean.Elab #eval\"",
    "decide / norm_num / omega": "example : 2 + 2 = 4 := by norm_num\nexample : 3 < 5 := by decide\n"
                                 "example (n : ℕ) : n ≤ n + 1 := by omega",
}


@pytest.mark.parametrize("label", sorted(ALLOWED_SNIPPETS))
def test_agent_policy_allows_ordinary_mathematics(label):
    code = HEADER + ALLOWED_SNIPPETS[label] + "\nend HamiltonianQuantum.Research\n"
    assert scan_text(code, "A.lean", ALLOWED, agent=True) == []


def test_agent_policy_only_applies_to_agent_code(root, config):
    # The trusted library is scanned with the base policy; the agent policy is stricter.
    code = "import Mathlib\nopen Lean in\ntheorem t : True := trivial\n"
    assert scan_text(code, "T.lean", ALLOWED, agent=False) == []
    assert scan_text(code, "T.lean", ALLOWED, agent=True)


def test_dry_run_demo_code_satisfies_agent_policy():
    from agents.mock import DEMO_LEAN
    assert scan_text(DEMO_LEAN, "Demo.lean", ALLOWED, agent=True) == []


@pytest.mark.lean
def test_lean_code_execution_file_is_rejected_before_compilation(root, config, research_file):
    p = research_file("import HamiltonianQuantum\n"
                      "#eval show IO Unit from do\n  let _ ← IO.Process.output { cmd := \"whoami\" }\n"
                      "run_cmd Lean.logInfo \"x\"\n"
                      "initialize IO.println \"at import\"\n"
                      "namespace HamiltonianQuantum.Research\n"
                      "theorem harmless : (1 : ℕ) + 1 = 2 := rfl\nend HamiltonianQuantum.Research\n")
    rep = LeanVerifier(root, config["lean"]).verify_research_file(p, ["HamiltonianQuantum.Research.harmless"])
    assert [s.stage for s in rep.stages] == ["scan"] and not rep.stage("scan").ok   # never built/imported
    kinds = " ".join(i["kind"] for i in rep.stage("scan").data["issues"])
    for k in ("#eval", "run_cmd", "initialize", "IO reference", "Lean"):
        assert k in kinds


# ---- promotion of research lemmas (challenge ↔ HQResearch) ------------------------------
from agents.verifier import declared_theorems  # noqa: E402


def test_declared_theorems_tracks_scopes():
    src = """import HamiltonianQuantum
/-- theorem fake : comment -/
namespace HamiltonianQuantum
theorem a : True := trivial
noncomputable section
@[simp] protected theorem b : True := trivial
end
namespace Research
lemma c : True := trivial
theorem _root_.d : True := trivial
open Real in theorem e : True := trivial
end Research
theorem FiniteEnergy.f : True := trivial
end HamiltonianQuantum
theorem g : True := trivial
"""
    assert declared_theorems(src) == [
        "HamiltonianQuantum.a", "HamiltonianQuantum.b", "HamiltonianQuantum.Research.c", "d",
        "HamiltonianQuantum.Research.e", "HamiltonianQuantum.FiniteEnergy.f", "g"]


def test_challenge_parser_handles_research_block(root, config, tmp_path):
    existing = LeanVerifier(root, config["lean"]).challenge_theorems()
    ch = tmp_path / "verification" / "HQChallenge.lean"
    ch.parent.mkdir()
    ch.write_text((root / config["lean"]["challenge_file"]).read_text()
                  + "\nnamespace HamiltonianQuantum.Research\n"
                    "theorem score_mem_unit (d e : ℕ) : 0 ≤ score d e ∧ score d e ≤ 1 := sorry\n"
                    "end HamiltonianQuantum.Research\n")
    v = LeanVerifier(tmp_path, config["lean"])
    names = v.challenge_theorems()
    assert "HamiltonianQuantum.Research.score_mem_unit" in names
    assert "HamiltonianQuantum.score_le_one" in names
    assert names == existing + ["HamiltonianQuantum.Research.score_mem_unit"]


def _research_project(tmp_path, files: dict[str, str]):
    for rel, body in files.items():
        p = tmp_path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body)


R = "import HamiltonianQuantum\nnamespace HamiltonianQuantum.Research\n{}\nend HamiltonianQuantum.Research\n"


def test_research_modules_discovery_excludes_dryrun(tmp_path, config):
    _research_project(tmp_path, {
        "HQResearch/L0001.lean": R.format("theorem a : True := trivial"),
        "HQResearch/L0002.lean": R.format("theorem b : True := trivial"),
        "HQResearch/DryRun/L0001.lean": R.format("theorem a : True := trivial"),
    })
    v = LeanVerifier(tmp_path, dict(config["lean"], research_dir="HQResearch"))
    mods, files, problems = v.research_modules_for({"HamiltonianQuantum.Research.a"})
    assert mods == ["HQResearch.L0001"] and problems == []
    assert [f.name for f in files] == ["L0001.lean"]


def test_research_modules_duplicate_declaration_is_an_error(tmp_path, config):
    _research_project(tmp_path, {
        "HQResearch/L0001.lean": R.format("theorem a : True := trivial"),
        "HQResearch/L0003.lean": R.format("theorem a : True := trivial"),
    })
    v = LeanVerifier(tmp_path, dict(config["lean"], research_dir="HQResearch"))
    _, _, problems = v.research_modules_for({"HamiltonianQuantum.Research.a"})
    assert problems and "several research modules" in problems[0]


def test_verify_trusted_includes_promoted_modules_everywhere(tmp_path, config, monkeypatch):
    lean_cfg = dict(config["lean"], research_dir="HQResearch", export_dir=str(tmp_path / "out"))
    _research_project(tmp_path, {
        "verification/HQChallenge.lean": "import HamiltonianQuantum.Definitions\n" + R.format(
            "theorem a : True := sorry").replace("import HamiltonianQuantum\n", ""),
        "HQResearch/L0001.lean": R.format("theorem a : True := trivial"),
        "HQResearch/L0002.lean": R.format("theorem not_promoted : True := trivial"),
    })
    v = LeanVerifier(tmp_path, lean_cfg)
    calls = {}
    ok = lambda name: StageResult(name, True, "ok")  # noqa: E731
    monkeypatch.setattr(v, "project_lean_files", lambda include_research=False: [])
    monkeypatch.setattr(v, "stage_build", lambda targets: calls.setdefault("build", targets) and ok("build"))
    monkeypatch.setattr(v, "stage_axiom_audit", lambda names, imports, optional=None: (
        calls.setdefault("audit", imports) and ok("axiom_audit"),
        [{"name": n, "found": True, "kind": "theorem", "axioms": [], "approved": True, "type": "T"} for n in names]))
    monkeypatch.setattr(v, "stage_kernel_replay", lambda prefixes: calls.setdefault("replay", prefixes) and ok("kernel_replay"))
    monkeypatch.setattr(v, "export", lambda mods, names, dest: calls.setdefault(f"export:{dest.name}", mods) and ok("export"))
    monkeypatch.setattr(v, "stage_statement_match", lambda c, s, n: ok("statement_match"))
    monkeypatch.setattr(v, "stage_external_kernels", lambda s: ok("external_kernels"))
    monkeypatch.setattr(v, "stage_paranoid", lambda s: ok("paranoid"))
    monkeypatch.setattr(v, "stage_comparator", lambda c, s, n: StageResult("comparator", None, "n/a"))
    rep = v.verify_trusted(full=True)
    assert rep.stage("research_modules").data["modules"] == ["HQResearch.L0001"]
    assert "HQResearch.L0001" in calls["build"] and "HQResearch.L0002" not in calls["build"]
    assert calls["audit"] == ["HamiltonianQuantum", "HQResearch.L0001"]
    assert calls["replay"] == ["HamiltonianQuantum", "HQResearch.L0001"]
    assert calls["export:solution.ndjson"] == ["HamiltonianQuantum", "HQResearch.L0001"]
    assert calls["export:challenge.ndjson"] == "HQChallenge"
    assert rep.stage("scan").data["agent_policy"] is True     # promoted files get the agent policy


def test_promoted_module_violating_agent_policy_blocks_verification(tmp_path, config, monkeypatch):
    lean_cfg = dict(config["lean"], research_dir="HQResearch", export_dir=str(tmp_path / "out"))
    _research_project(tmp_path, {
        "verification/HQChallenge.lean": "namespace HamiltonianQuantum.Research\ntheorem a : True := sorry\nend HamiltonianQuantum.Research\n",
        "HQResearch/L0001.lean": R.format("#eval IO.println \"x\"\ntheorem a : True := trivial"),
    })
    v = LeanVerifier(tmp_path, lean_cfg)
    monkeypatch.setattr(v, "project_lean_files", lambda include_research=False: [])
    monkeypatch.setattr(v, "stage_build", lambda t: (_ for _ in ()).throw(AssertionError("must not build")))
    rep = v.verify_trusted(full=True)
    assert rep.stage("scan").ok is False and rep.stage("build") is None


def test_export_passes_all_modules_to_lean4export(root, config, tmp_path):
    seen = {}

    def runner(argv, *, timeout, cwd=None, check=False, **kw):
        seen["argv"] = [str(a) for a in argv]
        return ProcessResult(argv, 0, '{"meta":{}}\n', "", 0.1)
    exe = tmp_path / "lean4export"           # stand-in binary: only its existence is checked
    exe.write_text("")
    v = LeanVerifier(root, dict(config["lean"], export_dir=str(tmp_path), lean4export=str(exe)), runner=runner)
    st = v.export(["HamiltonianQuantum", "HQResearch.L0001"], ["X.y"], tmp_path / "s.ndjson")
    i = seen["argv"].index("--")
    assert seen["argv"][i - 2:i] == ["HamiltonianQuantum", "HQResearch.L0001"] and seen["argv"][i + 1:] == ["X.y"]
    assert st.ok and st.stage == "export:HamiltonianQuantum+1"
