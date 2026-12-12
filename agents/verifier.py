"""Lean 4 formal verifier — the formal authority of HQRE.

Pipeline (each stage is recorded separately; nothing is FORMALLY_VERIFIED unless
all mandatory stages pass):

  1. source scan     forbidden constructs (sorry/admit/axiom/opaque/unsafe/...),
                     import allow-list, open targets used as hypotheses
  2. build           `lake build` on Lean 4.33.1 + Mathlib v4.33.1
  3. axiom audit     `collectAxioms` (the engine of `#print axioms`) on the actual
                     declarations: must exist, must be theorems, axioms ⊆ permitted;
                     plus a scan for axioms declared inside project modules
  4. kernel replay   `leanchecker` (Lean's own kernel replays the project .olean)
  5. statement match lean4export → challenge/solution NDJSON → `con-leche --compare`
                     against the human-audited challenge file
  6. ext. kernels    con-ron, nanoda, bundled con-leche (Lean v4.36.0) on the export
  7. comparator      `lake comparator` — requires Linux (`bwrap`); reported
                     UNAVAILABLE on macOS rather than run unsandboxed
"""
from __future__ import annotations

import json
import os
import platform
import re
import shutil
from dataclasses import asdict, dataclass, field
from pathlib import Path

from agents.base import AgentError, AgentTimeout, run_process

FORBIDDEN = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", re.M),
     "axiom declaration"),
    (re.compile(r"^\s*(?:private\s+|protected\s+)*opaque\b", re.M), "opaque declaration"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"implemented_by"), "implemented_by"),
    (re.compile(r"@\[\s*extern"), "extern"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"debug\.skipKernelTC"), "debug.skipKernelTC"),
    (re.compile(r"\bsorryAx\b"), "sorryAx"),
    (re.compile(r"\bLean\.ofReduceBool\b|\bLean\.trustCompiler\b"), "compiler-trust axiom"),
    (re.compile(r"^\s*(?:macro_rules|elab_rules)\b", re.M), "tactic/elaborator redefinition"),
]
# Names of the problem's open targets (config "lean.open_targets"); they may never be hypotheses.
DEFAULT_OPEN_TARGETS: tuple[str, ...] = ()

# Kernel built-ins that `lake comparator` requires in BOTH exports and compares between
# challenge and solution. Copied from Lean v4.36.0 `src/lean/lake/Lake/CLI/Check.lean`
# (`primitiveTargets`: "List from `git grep new_persistent_expr_const src/kernel/`").
COMPARATOR_PRIMITIVES = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
    "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
)
QUOT_BUILTINS = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind")   # `builtinTargets` when Quot.sound is legal
# Generated / research libraries and the extra imports each may use (the import allow-list of the
# challenge-isolation policy: NONE of them may import HQChallenge, the `sorry` statement list).
GENERATED_LIBS = ("HQIndependentSpecs", "HQSpecBridges", "HQComparisons", "HQApproved")
GENERATED_IMPORTS = {
    "HQApproved": ["HQResearch", "HQIndependentSpecs", "HQComparisons", "HQSpecBridges"],
    "HQComparisons": ["HQResearch", "HQIndependentSpecs", "HQSpecBridges"],
    "HQSpecBridges": ["HQResearch", "HQIndependentSpecs"],
}


def strip_comments(src: str) -> str:
    """Remove Lean comments (nested block comments and line comments) and strings."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and src.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""')
            i = j + 1
            continue
        out.append(src[i])
        i += 1
    return "".join(out)


@dataclass
class ScanIssue:
    file: str
    line: int
    kind: str
    text: str


# ---------------------------------------------------------------------------------------
# Extra policy for AGENT-written Lean (HQResearch/ and proposals). A proof never needs to
# run code, but Lean can execute arbitrary programs with the user's privileges:
#   * at compile time (`#eval`, `run_cmd`, custom elaborators/macros/tactics),
#   * whenever the module is IMPORTED (`initialize`) — i.e. inside the axiom-audit,
#     export and kernel-replay processes, before `#print axioms` prints anything,
#   * while pretty-printing (`@[delab]`, `@[app_unexpander]`) — e.g. during the audit,
#   * in the editor (code actions, widgets, RPC methods) when the file is opened.
# Such code could forge verifier output or tamper with the trusted files, so it is banned
# together with the whole metaprogramming API (IO, Lean.*, MetaM, …).
_CMD_PREFIX = r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|scoped|local|noncomputable|partial)\s+)*"
AGENT_FORBIDDEN = [
    (re.compile(r"#eval\b"), "#eval (runs code at compile time)"),
    (re.compile(r"\brun_(?:cmd|tac|elab|meta)\b"), "run_cmd/run_tac/run_elab/run_meta (runs code at compile time)"),
    (re.compile(r"\b(?:builtin_)?initialize\b"), "initialize (runs code whenever the module is imported)"),
    (re.compile(r"^\s*register_\w+", re.M), "register_* command (creates import-time initializers)"),
    (re.compile(_CMD_PREFIX + r"(?:elab|elab_rules)\b", re.M), "elab (custom elaborator runs code)"),
    (re.compile(_CMD_PREFIX + r"(?:macro|macro_rules)\b", re.M), "macro (custom syntax expansion)"),
    (re.compile(_CMD_PREFIX + r"(?:syntax|declare_syntax_cat)\b", re.M), "syntax (custom parser)"),
    (re.compile(_CMD_PREFIX + r"(?:simproc|dsimproc)\b", re.M), "simproc (runs code inside simp)"),
    (re.compile(r"\b(?:IO|EIO|BaseIO)\b"), "IO reference (file system / processes / network)"),
    (re.compile(r"\b(?:MetaM|TacticM|TermElabM|CommandElabM|CoreM)\b"), "metaprogramming monad"),
    (re.compile(r"^\s*open\b[^\n]*\bLean\b", re.M), "open Lean"),
    (re.compile(r"\bLean\b"), "reference to the Lean metaprogramming namespace (Lean.* / namespace Lean)"),
    (re.compile(r"\b(?:addDecl|addAndCompile|modifyEnv|setEnv|compileDecl)\b"),
     "addDecl / environment modification"),
    (re.compile(r"\bunsafe\w+"), "unsafe* primitive (unsafeIO, unsafeCast, …)"),
]
# Attributes that register code to be run by Lean (initializers, elaborators, tactics,
# pretty-printers, compiler overrides, editor hooks). Lemma tags (@[simp], @[ext], …) stay allowed.
FORBIDDEN_ATTRIBUTES = {
    "init", "tactic", "command_elab", "term_elab", "macro", "delab", "app_unexpander", "app_delab",
    "env_linter", "norm_num", "positivity", "simproc", "simprocs", "export", "extern",
    "implemented_by", "csimp", "never_extract", "command_code_action", "hole_code_action",
    "tactic_code_action", "code_action_provider", "server_rpc_method", "widget", "widget_module",
    "incremental",
}
_ATTR_BLOCK = re.compile(r"@\[([^\]]*)\]|\battribute\s*\[([^\]]*)\]")


def _forbidden_attributes(code: str) -> list[tuple[int, str]]:
    found = []
    for m in _ATTR_BLOCK.finditer(code):
        body = m.group(1) if m.group(1) is not None else m.group(2)
        for item in body.split(","):
            item = re.sub(r"^\s*(?:-|local\s+|scoped\s+)*", "", item)
            name = re.match(r"[\w.]+", item)
            if name and (name.group(0) in FORBIDDEN_ATTRIBUTES or name.group(0).startswith("builtin_")):
                found.append((code.count("\n", 0, m.start()) + 1, name.group(0)))
    return found


def scan_source(path: Path, allowed_imports: list[str], conditional_ok: bool = False,
                agent: bool = False, open_targets: tuple[str, ...] | None = None) -> list[ScanIssue]:
    return scan_text(path.read_text(encoding="utf-8"), str(path), allowed_imports, conditional_ok, agent,
                     open_targets)


def scan_text(raw: str, name: str, allowed_imports: list[str], conditional_ok: bool = False,
              agent: bool = False, open_targets: tuple[str, ...] | None = None) -> list[ScanIssue]:
    """Scan Lean source text. `agent=True` adds the code-execution ban (AGENT_FORBIDDEN)."""
    path = name
    code = strip_comments(raw)
    issues: list[ScanIssue] = []
    lines = code.splitlines() or [""]
    rules = FORBIDDEN + (AGENT_FORBIDDEN if agent else [])
    for pat, kind in rules:
        for m in pat.finditer(code):
            ln = code.count("\n", 0, m.end()) + 1     # m.start() may sit on a preceding blank line
            issues.append(ScanIssue(str(path), ln, kind, lines[min(ln, len(lines)) - 1].strip()[:200]))
    if agent:
        for ln, attr in _forbidden_attributes(code):
            issues.append(ScanIssue(str(path), ln, f"attribute @[{attr}] (registers executable code)",
                                    lines[min(ln, len(lines)) - 1].strip()[:200]))
    for m in re.finditer(r"^\s*import\s+(\S+)", code, re.M):
        mod = m.group(1)
        if not any(mod == p or mod.startswith(p + ".") for p in allowed_imports):
            ln = code.count("\n", 0, m.start()) + 1
            issues.append(ScanIssue(str(path), ln, "import not allowed", mod))
    if not conditional_ok:
        # Open targets must not appear as hypotheses of a theorem statement.
        for m in re.finditer(r"^\s*(?:theorem|lemma)\s+\S+(.*?):=", code, re.M | re.S):
            header = m.group(1)
            binders = header.rsplit(":", 1)[0] if ":" in header else header
            for t in (DEFAULT_OPEN_TARGETS if open_targets is None else open_targets):
                if re.search(rf"\b{t}\b", binders):
                    ln = code.count("\n", 0, m.start()) + 1
                    issues.append(ScanIssue(str(path), ln, "open target used as hypothesis", t))
    return issues


_DECL_RE = re.compile(
    r"^\s*(?:open\s+[\w.\s]+?\s+in\s+)?(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|nonrec|noncomputable)\s+)*(?:theorem|lemma)\s+([^\s(:{\[]+)")


def declared_theorems(src: str) -> list[str]:
    """Fully qualified names of the theorems/lemmas declared in Lean source, tracking
    `namespace X … end X`, `section … end` and `_root_.` names."""
    code = strip_comments(src)
    scopes: list[list[str]] = []          # one entry per open scope; sections contribute []
    names: list[str] = []
    for line in code.splitlines():
        s = line.strip()
        if not s:
            continue
        first = s.split()[0]
        m = re.match(r"namespace\s+([\w.']+)", s)
        if m:
            scopes.append(m.group(1).split("."))
            continue
        if first == "section" or s.startswith("noncomputable section"):
            scopes.append([])
            continue
        if first == "end":
            if scopes:
                scopes.pop()
            continue
        m = _DECL_RE.match(line)
        if m:
            n = m.group(1)
            if n.startswith("_root_."):
                names.append(n[len("_root_."):])
            else:
                names.append(".".join([c for sc in scopes for c in sc] + [n]))
    return names


AUDIT_TEMPLATE = """{imports}
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names : List Name := [{names}]
  for n in names do
    match env.find? n with
    | none =>
      IO.println ("HQAUDIT " ++ (Json.mkObj [("name", toJson n.toString), ("found", toJson false)]).compress)
    | some ci =>
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | _ => "other"
      let axs ← liftCoreM (collectAxioms n)
      let ty ← liftTermElabM (do return toString (← Meta.ppExpr ci.type))
      let mod := match env.getModuleIdxFor? n with
        | some i => (env.header.moduleNames[i.toNat]!).toString
        | none => "<current>"
      IO.println ("HQAUDIT " ++ (Json.mkObj [("name", toJson n.toString), ("found", toJson true),
        ("kind", toJson kind), ("module", toJson mod),
        ("axioms", toJson (axs.map (·.toString))), ("type", toJson ty)]).compress)
  let roots : List String := [{roots}]
  let projAxioms := env.constants.fold (init := (#[] : Array String)) fun acc n ci =>
    match ci with
    | .axiomInfo _ =>
      match env.getModuleIdxFor? n with
      | some i =>
        let m := (env.header.moduleNames[i.toNat]!).getRoot.toString
        if roots.contains m then acc.push n.toString else acc
      | none => acc.push n.toString
    | _ => acc
  IO.println ("HQPROJECTAXIOMS " ++ (toJson projAxioms).compress)
"""


@dataclass
class StageResult:
    stage: str
    ok: bool | None          # None = unavailable / skipped
    detail: str
    data: dict = field(default_factory=dict)


@dataclass
class VerificationReport:
    target: str
    stages: list[StageResult] = field(default_factory=list)
    declarations: list[dict] = field(default_factory=list)

    def add(self, st: StageResult) -> StageResult:
        self.stages.append(st)
        return st

    def stage(self, name: str) -> StageResult | None:
        return next((s for s in self.stages if s.stage == name), None)

    @property
    def mandatory_ok(self) -> bool:
        need = ["scan", "build", "axiom_audit", "kernel_replay", "statement_match", "external_kernels", "paranoid"]
        base = all((self.stage(n) is not None and self.stage(n).ok) for n in need)
        comp = self.stage("comparator")
        return bool(base and comp is not None and comp.ok is True)

    def to_dict(self) -> dict:
        return {"target": self.target, "mandatory_ok": self.mandatory_ok,
                "stages": [asdict(s) for s in self.stages], "declarations": self.declarations}


def _toolchain_bin(version: str) -> Path:
    return Path(os.path.expanduser(f"~/.elan/toolchains/leanprover--lean4---{version}/bin"))


class LeanVerifier:
    name = "verifier"

    def __init__(self, root: Path, cfg: dict, runner=run_process):
        self.root = Path(root).resolve()
        self.cfg = cfg          # the "lean" section of config.json
        self.runner = runner
        self.lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")
        self.out = self.root / cfg["export_dir"]

    # ---------- helpers ----------
    def _run(self, argv, timeout=None, check=False, cwd=None):
        return self.runner(argv, timeout=timeout or self.cfg["check_timeout_seconds"],
                           cwd=cwd or self.root, check=check)

    def project_lean_files(self, include_research: bool = True) -> list[Path]:
        files = [self.root / f"{self.cfg['trusted_library']}.lean"]
        files += sorted((self.root / self.cfg["trusted_library"]).rglob("*.lean"))
        files += [self.root / f"{m}.lean" for m in self.cfg.get("legacy_libraries", [])]
        if include_research:
            files += sorted((self.root / self.cfg["research_dir"]).rglob("*.lean"))
        return [f for f in files if f.is_file()]

    def challenge_theorems(self) -> list[str]:
        return declared_theorems((self.root / self.cfg["challenge_file"]).read_text(encoding="utf-8"))

    def allowed_imports_for(self, path: Path) -> list[str]:
        top = path.relative_to(self.root).parts[0] if path.is_relative_to(self.root) else ""
        return list(self.cfg["allowed_import_prefixes"]) + GENERATED_IMPORTS.get(top, [])

    def generated_dependencies(self, files: list[Path]) -> tuple[list[str], list[Path]]:
        """Research / specification / certificate / bridge modules imported by approved solution modules
        (transitively), so that they are built, axiom-audited, kernel-replayed and exported too."""
        tops = {"HQResearch", *GENERATED_LIBS}
        mods, paths, todo = [], [], list(files)
        while todo:
            f = todo.pop()
            for m in re.findall(r"^\s*import\s+(\S+)", strip_comments(f.read_text(encoding="utf-8")), re.M):
                if m.split(".")[0] in tops and m not in mods:
                    q = self.root / Path(*m.split(".")).with_suffix(".lean")
                    if q.is_file():
                        mods.append(m)
                        paths.append(q)
                        todo.append(q)
        return mods, paths

    def research_modules_for(self, names: set[str]) -> tuple[list[str], list[Path], list[str]]:
        """Research modules (HQResearch/, excluding sandboxes such as DryRun/) and approved solution
        modules (HQApproved/, generated after signed human approval) that declare audited challenge
        theorems. Returns (modules, files, problems)."""
        rdir = self.root / self.cfg["research_dir"]
        excluded = set(self.cfg.get("research_exclude", ["DryRun"]))
        owners: dict[str, list[tuple[str, Path]]] = {}
        files = sorted(rdir.rglob("*.lean")) if rdir.is_dir() else []
        adir = self.root / self.cfg.get("approved_dir", "HQApproved")
        files += sorted(adir.rglob("*.lean")) if adir.is_dir() else []
        for f in files:
            if not f.is_relative_to(self.root):
                continue
            rel = f.relative_to(self.root)
            if any(part in excluded for part in rel.parts):
                continue
            module = ".".join(rel.with_suffix("").parts)
            for n in declared_theorems(f.read_text(encoding="utf-8")):
                if n in names:
                    owners.setdefault(n, []).append((module, f))
        problems = [f"{n} is declared in several research modules: {[m for m, _ in ms]}"
                    for n, ms in owners.items() if len(ms) > 1]
        pairs = sorted({(m, f) for ms in owners.values() for m, f in ms})
        return [m for m, _ in pairs], [f for _, f in pairs], problems

    # ---------- stages ----------
    def stage_scan(self, files: list[Path], agent: bool = False) -> StageResult:
        issues = []
        for f in files:
            issues += scan_source(f, self.cfg["allowed_import_prefixes"], agent=agent,
                                  open_targets=self.cfg.get("open_targets", ()))
        return self._scan_result(issues, agent)

    def scan_agent_code(self, code: str, name: str) -> StageResult:
        """Scan agent-written Lean BEFORE it is written to disk (opening a file in VS Code
        already makes the Lean server execute `#eval`/`initialize`)."""
        return self._scan_result(scan_text(code, name, self.cfg["allowed_import_prefixes"], agent=True,
                                          open_targets=self.cfg.get("open_targets", ())), True)

    @staticmethod
    def _scan_result(issues: list[ScanIssue], agent: bool) -> StageResult:
        ok = not issues
        policy = "agent policy: no code execution / metaprogramming" if agent else "base policy"
        return StageResult("scan", ok, f"no forbidden constructs ({policy})" if ok
                           else f"{len(issues)} issue(s) ({policy})",
                           {"issues": [asdict(i) for i in issues], "agent_policy": agent})

    def stage_build(self, targets: list[str]) -> StageResult:
        try:
            r = self._run([self.lake, "build", *targets], timeout=self.cfg["build_timeout_seconds"])
        except AgentTimeout as e:
            return StageResult("build", False, str(e))
        out = r.stdout + r.stderr
        errors = [l for l in out.splitlines() if l.startswith("error")]
        sorry_warn = [l for l in out.splitlines() if "declaration uses `sorry`" in l
                      and "HQChallenge" not in l]
        ok = r.returncode == 0 and not sorry_warn
        detail = "build succeeded" if ok else (errors[:1] or sorry_warn[:1] or [out[-500:]])[0]
        return StageResult("build", ok, detail, {"errors": errors[:40], "sorry_warnings": sorry_warn,
                                                 "seconds": round(r.seconds, 1)})

    def compile_file(self, path: Path) -> StageResult:
        try:
            r = self._run([self.lake, "env", "lean", str(path)], timeout=self.cfg["build_timeout_seconds"])
        except AgentTimeout as e:
            return StageResult("build", False, str(e))
        out = r.stdout + r.stderr
        errors = [l for l in out.splitlines() if ": error" in l or l.startswith("error")]
        sorry_warn = [l for l in out.splitlines() if "declaration uses `sorry`" in l]
        ok = r.returncode == 0 and not errors and not sorry_warn
        return StageResult("build", ok, "compiled" if ok else (errors + sorry_warn + [out[-400:]])[0],
                           {"errors": errors[:40], "sorry_warnings": sorry_warn})

    def stage_axiom_audit(self, names: list[str], imports: list[str],
                          optional: list[str] | None = None) -> tuple[StageResult, list[dict]]:
        self.out.mkdir(parents=True, exist_ok=True)
        audit = self.out / "Audit.lean"
        roots = {"HamiltonianQuantum", *self.cfg.get("legacy_libraries", []), self.cfg["research_dir"].split("/")[0],
                 *GENERATED_LIBS}
        audit.write_text(AUDIT_TEMPLATE.format(
            imports="\n".join(f"import {m}" for m in imports),
            names=", ".join(f"`{n}" for n in [*names, *(optional or [])]),
            roots=", ".join(json.dumps(r) for r in sorted(roots))))
        try:
            r = self._run([self.lake, "env", "lean", str(audit)])
        except AgentTimeout as e:
            return StageResult("axiom_audit", False, str(e)), []
        decls, proj_axioms = [], None
        for line in r.stdout.splitlines():
            if line.startswith("HQAUDIT "):
                decls.append(json.loads(line[8:]))
            elif line.startswith("HQPROJECTAXIOMS "):
                proj_axioms = json.loads(line[16:])
        if r.returncode != 0 or proj_axioms is None:
            return StageResult("axiom_audit", False, "audit script failed: " + (r.stderr or r.stdout)[-800:]), decls
        opt = set(optional or []) - set(names)
        main = [d for d in decls if d["name"] not in opt]
        extra = [d for d in decls if d["name"] in opt and d.get("found")]
        return self.evaluate_audit(main, proj_axioms, names), main + extra

    def evaluate_audit(self, decls: list[dict], proj_axioms: list[str], names: list[str]) -> StageResult:
        permitted = set(self.cfg["permitted_axioms"])
        problems = []
        seen = {d["name"] for d in decls}
        for n in names:
            if n not in seen:
                problems.append(f"{n}: not reported")
        for d in decls:
            if not d.get("found"):
                problems.append(f"{d['name']}: declaration not found")
                continue
            if d["kind"] != "theorem":
                problems.append(f"{d['name']}: is a {d['kind']}, not a theorem (a Prop name is not a proof)")
            bad = sorted(set(d["axioms"]) - permitted)
            if "sorryAx" in d["axioms"]:
                problems.append(f"{d['name']}: depends on sorryAx")
            elif bad:
                problems.append(f"{d['name']}: unapproved axioms {bad}")
            d["approved"] = d["kind"] == "theorem" and not bad
        if proj_axioms:
            problems.append(f"project-declared axioms: {proj_axioms}")
        ok = not problems
        return StageResult("axiom_audit", ok,
                           f"{len(decls)} declarations, axioms ⊆ {sorted(permitted)}" if ok else "; ".join(problems[:10]),
                           {"problems": problems, "project_axioms": proj_axioms})

    def stage_kernel_replay(self, module_prefixes: list[str]) -> StageResult:
        checker = _toolchain_bin(self.cfg["toolchain"].split(":")[-1]) / "leanchecker"
        if not checker.exists():
            return StageResult("kernel_replay", None, f"leanchecker not found at {checker}")
        # leanchecker replays every matching module in parallel, each on top of a
        # full Mathlib import; on a 16 GB machine that exhausts memory. Replay the
        # modules one process at a time instead (exact module names).
        modules: list[str] = []
        for prefix in module_prefixes:
            base = self.root / Path(*prefix.split("."))
            modules += sorted(".".join(p.relative_to(self.root).with_suffix("").parts)
                              for p in base.rglob("*.lean")) if base.is_dir() else [prefix]
        # Second olean-level kernel: lean4lean built for the project's Lean version
        # (lean4lean built for the same Lean version, run on the .olean files).
        l4l = self.root / self.cfg["lean4lean"] if self.cfg.get("lean4lean") else None
        if l4l and not l4l.exists():
            return StageResult('kernel_replay', None, 'configured lean4lean unavailable', {'replayed': {}})
        checkers = [("leanchecker", checker)] + ([("lean4lean", l4l)] if l4l and l4l.exists() else [])
        done: dict[str, list[str]] = {name: [] for name, _ in checkers}
        for m in dict.fromkeys(modules):
            for name, exe in checkers:
                try:
                    r = self._run([self.lake, "env", str(exe), m])
                except AgentTimeout as e:
                    return StageResult("kernel_replay", False, f"{name} {m}: {e}", {"replayed": done})
                if r.returncode != 0:
                    return StageResult("kernel_replay", False,
                                       f"{name} {m}: " + (r.stderr or r.stdout)[-600:], {"replayed": done})
                done[name].append(m)
        missing = "" if len(checkers) == 2 else " (lean4lean not built — see README)"
        return StageResult("kernel_replay", True,
                           " + ".join(f"{n} {len(v)}" for n, v in done.items()) + f" module(s){missing}",
                           {"replayed": done})

    def export_targets(self, names: list[str]) -> list[str]:
        """The export target list `lake comparator` itself uses (`compareIt` in Lean v4.36.0):
        builtins ++ theorem names ++ legal axioms ++ kernel primitives (++ definition holes)."""
        legal = list(self.cfg["permitted_axioms"])
        builtins = list(QUOT_BUILTINS) if "Quot.sound" in legal else []
        out: list[str] = []
        for n in [*builtins, *names, *legal, *COMPARATOR_PRIMITIVES]:
            if n not in out:
                out.append(n)
        return out

    def export(self, modules: str | list[str], names: list[str], dest: Path) -> StageResult:
        mods = [modules] if isinstance(modules, str) else list(modules)
        label = f"export:{mods[0]}" + (f"+{len(mods) - 1}" if len(mods) > 1 else "")
        exe = self.root / self.cfg["lean4export"]
        if not exe.exists():
            return StageResult(label, None, f"lean4export not built at {exe}")
        r = self._run([self.lake, "env", str(exe), *mods, "--", *names])
        if r.returncode != 0 or "PANIC" in r.stderr:
            return StageResult(label, False, (r.stderr or "export failed")[-600:])
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(r.stdout)
        return StageResult(label, True, f"{dest.name}: {len(r.stdout)} bytes", {"modules": mods})

    def stage_statement_match(self, challenge: Path, solution: Path, names: list[str]) -> StageResult:
        exe = self.root / self.cfg["con_leche_compare"]
        if not exe.exists():
            return StageResult("statement_match", None, f"con-leche (compare branch) not built at {exe}")
        r = self._run([str(exe), "--compare", str(challenge), str(solution)])
        out = r.stdout + r.stderr
        justified = set(re.findall(r"theorem (\S+) justified by the solution", out))
        missing = [n for n in names if n not in justified]
        ok = r.returncode == 0 and not missing
        return StageResult("statement_match", ok,
                           f"{len(justified)} statements justified by con-leche --compare" if ok
                           else f"exit {r.returncode}; unmatched: {missing[:10]} {out[-400:]}",
                           {"justified": sorted(justified)})

    def _kernel_argv(self, spec: list[str], export: Path) -> list[str] | None:
        argv = []
        for a in spec:
            if a == "{export}":
                argv.append(str(export))
            elif a == "{nanoda_config}":
                cfgp = export.with_suffix(".nanoda.json")
                cfgp.write_text(json.dumps({
                    "export_file_path": str(export), "permitted_axioms": self.cfg["permitted_axioms"],
                    "unpermitted_axiom_hard_error": False, "nat_extension": True,
                    "string_extension": True, "num_threads": 8, "print_success_message": True}))
                argv.append(str(cfgp))
            elif a.startswith("{toolchain_bin:"):
                argv.append(str(_toolchain_bin(a[len("{toolchain_bin:"):].split("}")[0])) + a.split("}", 1)[1])
            else:
                argv.append(str(self.root / a) if "/" in a and not a.startswith("/") else a)
        return argv if Path(argv[0]).exists() else None

    def stage_external_kernels(self, export: Path) -> StageResult:
        results, any_ok, any_fail = {}, False, False
        for name, spec in self.cfg.get("external_kernels", {}).items():
            argv = self._kernel_argv(spec, export)
            if argv is None:
                results[name] = {"ok": None, "detail": "not installed"}
                continue
            try:
                r = self._run(argv)
            except AgentTimeout as e:
                results[name] = {"ok": False, "detail": str(e)}
                any_fail = True
                continue
            out = (r.stdout + r.stderr).strip()
            ok = r.returncode == 0 and ("accepted" in out or "no typechecker errors" in out)
            results[name] = {"ok": ok, "detail": out.splitlines()[-1][:300] if out else ""}
            any_ok |= ok
            any_fail |= not ok
        ok = bool(results) and all(r['ok'] is True for r in results.values())
        return StageResult("external_kernels", ok,
                           ", ".join(f"{k}={'ok' if v['ok'] else ('n/a' if v['ok'] is None else 'FAIL')}"
                                     for k, v in results.items()), {"kernels": results})

    def stage_paranoid(self, export: Path) -> StageResult:
        exe = _toolchain_bin(self.cfg.get('checker_toolchain','leanprover/lean4:v4.36.0').split(':')[-1])/'leanchecker-paranoid'
        if not exe.is_file():
            return StageResult('paranoid',None,'Lean paranoid checker unavailable')
        import subprocess
        import time
        start=time.monotonic()
        with export.open() as stream:
            try:
                r=subprocess.run([str(exe),'--silent','--from-export',str(export)],capture_output=True,text=True,
                                 timeout=self.cfg['check_timeout_seconds'],cwd=self.root)
            except subprocess.TimeoutExpired:
                return StageResult('paranoid',False,'paranoid verification timed out')
        return StageResult('paranoid',r.returncode==0,'accepted' if r.returncode==0 else (r.stderr+r.stdout)[-1000:],
                           {'seconds':round(time.monotonic()-start,2)})

    def stage_comparator(self, challenge: Path, solution: Path, names: list[str]) -> StageResult:
        """`lake comparator --paranoid` (Lean v4.36.0) inside its bwrap sandbox.

        On Linux it runs locally; on macOS it runs in the Lima VM named in
        `comparator_vm` (the project is mounted read-only there). It is never run
        with `--inadvisably-no-sandbox`."""
        cfgp = self.out / "comparator.json"     # always written, so it can be copied to a Linux host
        cfgp.write_text(json.dumps({
            "challenge_module": self.cfg["challenge_module"], "solution_module": self.cfg["trusted_library"],
            "theorem_names": names, "permitted_axioms": self.cfg["permitted_axioms"]}, indent=2))
        # External kernels: `--paranoid` runs the ones bundled with Lean v4.36.0 (no PATH lookup).
        script = self.root / "verification" / "run_comparator_linux.sh"
        vm = self.cfg.get("comparator_vm") or {}
        timeout = vm.get("timeout_seconds", 3600)
        if platform.system() == "Linux" and shutil.which("bwrap"):
            try:
                r = self._run(["bash", str(script), str(self.root)], timeout=timeout)
            except AgentTimeout as e:
                return StageResult("comparator", False, str(e))
            return self._comparator_result(r, "local Linux")
        limactl = shutil.which("limactl")
        if vm.get("provider") == "lima" and limactl:
            return self._comparator_via_lima(limactl, vm, script, timeout)
        return StageResult("comparator", None,
                           f"UNAVAILABLE on {platform.system()}: `lake comparator` sandboxes with bwrap "
                           "(Linux namespaces). Create the Lima VM (see README) or run "
                           "verification/run_comparator_linux.sh on a Linux host.")

    def _comparator_result(self, r, where: str) -> StageResult:
        out = r.stdout + r.stderr
        m = re.search(r"^HQCOMPARATOR (\{.*\})$", out, re.M)
        verdict = json.loads(m.group(1)) if m else {"exit": r.returncode, "ok": False}
        ok = r.returncode == 0 and bool(verdict.get("ok"))
        lines = [l for l in out.splitlines() if l.strip() and not l.startswith("HQCOMPARATOR")]
        okay = next((l for l in lines if "okay" in l.lower()), None)
        detail = (f"{where}: lake comparator accepted (Lean + paranoid, nanoda, con-leche, con-ron)" + (f" ({okay.strip()})" if okay else "")) if ok \
            else f"{where}: exit {r.returncode}: " + " | ".join(lines[-4:])[-500:]
        return StageResult("comparator", ok, detail, {"log_tail": lines[-40:], "where": where})

    def _comparator_via_lima(self, limactl: str, vm: dict, script: Path, timeout: int) -> StageResult:
        inst = vm.get("instance", "hq-verify")
        r = self._run([limactl, "list", "--json", inst], timeout=60)
        status = None
        for line in r.stdout.splitlines():
            try:
                info = json.loads(line)
            except json.JSONDecodeError:
                continue
            if info.get("name") == inst:
                status = info.get("status")
        if status is None:
            return StageResult("comparator", None, f"UNAVAILABLE: Lima instance {inst!r} does not exist (see README)")
        started_here = False
        if status != "Running":
            if not vm.get("auto_start", True):
                return StageResult("comparator", None, f"UNAVAILABLE: Lima instance {inst!r} is {status}")
            s = self._run([limactl, "start", inst, "--tty=false"], timeout=600)
            if s.returncode != 0:
                return StageResult("comparator", False, f"could not start Lima instance {inst}: {s.stderr[-300:]}")
            started_here = True
        try:
            r = self._run([limactl, "shell", "--workdir", "/", inst, "--",
                           "bash", str(script), str(self.root)], timeout=timeout)
            return self._comparator_result(r, f"Lima VM {inst}")
        except AgentTimeout as e:
            return StageResult("comparator", False, f"Lima VM {inst}: {e}")
        finally:
            if started_here and vm.get("stop_after", True):
                self._run([limactl, "stop", inst], timeout=300)

    @property
    def final_target(self) -> str:
        return self.cfg.get("final_target", "HamiltonianQuantum.finalTarget")

    def final_target_stage(self, decl: dict | None) -> StageResult:
        """Report on the problem's final target (config lean.final_target / final_target_type), never assumed."""
        final, want = self.final_target, self.cfg.get("final_target_type", "")
        if decl is None:
            return StageResult("final_target", None, f"OPEN: no declaration {final} : {want}")
        permitted = set(self.cfg["permitted_axioms"])
        ok_shape = decl["kind"] == "theorem" and decl["type"].strip() == want.strip()
        ok_axioms = set(decl["axioms"]) <= permitted
        detail = (f"{final} exists (kind={decl['kind']}, type={decl['type']!r}, axioms={decl['axioms']}); "
                  "NOT accepted until con-leche --compare against verification/HQFinalTarget.lean, "
                  "the external kernels and human review all pass")
        return StageResult("final_target", False if not (ok_shape and ok_axioms) else None, detail, decl)

    # ---------- pipelines ----------
    def verify_trusted(self, full: bool = True) -> VerificationReport:
        """Verify the trusted library against the audited challenge file."""
        lib = self.cfg["trusted_library"]
        rep = VerificationReport(lib)
        names = self.challenge_theorems()
        # Research lemmas whose statements a human has added to the challenge are verified
        # together with the trusted library ("promotion" to FORMALLY_VERIFIED).
        research, research_files, problems = self.research_modules_for(set(names))
        if problems:
            rep.add(StageResult("research_modules", False, "; ".join(problems)))
            return rep
        if research:
            rep.add(StageResult("research_modules", True, f"promoted research module(s): {', '.join(research)}",
                                {"modules": research}))
        dep_mods, dep_files = self.generated_dependencies(research_files)
        research = research + [m for m in dep_mods if m not in research]
        base = self.project_lean_files(include_research=False)
        issues = [i for f in base for i in scan_source(f, self.cfg["allowed_import_prefixes"],
                                                       open_targets=self.cfg.get("open_targets", ()))]
        issues += [i for f in [*research_files, *dep_files]
                   for i in scan_source(f, self.allowed_imports_for(f), agent=True,
                                       open_targets=self.cfg.get("open_targets", ()))]
        if not rep.add(self._scan_result(issues, agent=bool(research_files))).ok:
            return rep
        targets = [lib, *self.cfg.get("legacy_libraries", []), self.cfg["challenge_module"], *research]
        if not rep.add(self.stage_build(targets)).ok:
            return rep
        final = self.final_target
        st, decls = self.stage_axiom_audit(names, [lib, *research], optional=[final])
        rep.add(st)
        rep.declarations = [d for d in decls if d["name"] != final]
        rep.add(self.final_target_stage(next((d for d in decls if d["name"] == final), None)))
        if not st.ok or not full:
            return rep
        rep.add(self.stage_kernel_replay([lib, *research]))
        ch, so = self.out / "challenge.ndjson", self.out / "solution.ndjson"
        targets = self.export_targets(names)
        e1 = rep.add(self.export(self.cfg["challenge_module"], targets, ch))
        e2 = rep.add(self.export([lib, *research], targets, so))
        if e1.ok and e2.ok:
            rep.add(self.stage_statement_match(ch, so, names))
            rep.add(self.stage_external_kernels(so))
            rep.add(self.stage_paranoid(so))
            rep.add(self.stage_comparator(ch, so, names))
        return rep

    def verify_research_file(self, path: Path, theorem_names: list[str]) -> VerificationReport:
        """Compile + audit an agent-produced Lean file. Statement audit against the
        challenge only happens after a human adds the statement there."""
        rep = VerificationReport(str(path.relative_to(self.root)))
        if not rep.add(self.stage_scan([path], agent=True)).ok:
            return rep                    # never compiled: nothing in the file is executed
        module = ".".join(path.relative_to(self.root).with_suffix("").parts)
        if not rep.add(self.stage_build([module])).ok:
            return rep
        st, decls = self.stage_axiom_audit(theorem_names, [module])
        rep.add(st)
        rep.declarations = decls
        in_challenge = set(self.challenge_theorems())
        unaudited = [n for n in theorem_names if n not in in_challenge]
        rep.add(StageResult("statement_match", None if unaudited else True,
                            f"statement not yet human-audited (add to {self.cfg['challenge_file']}): {unaudited}"
                            if unaudited else "statements present in audited challenge"))
        return rep
