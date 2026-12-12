"""Synthetic fixtures for statement-auditing and human-approval tests.

No real agent, research database, audit workspace, trust anchor or approval key is used: everything
lives under pytest's tmp_path. Signing keys are throwaway ed25519 keys made with /usr/bin/ssh-keygen."""
from __future__ import annotations

import copy
import json
import os
import re
import subprocess
from pathlib import Path
from types import SimpleNamespace

from agents.base import ProcessResult
from agents.mock import demo_proposal, demo_review
from agents.verifier import LeanVerifier, StageResult
from core.external_audit import DISCLAIMER, ExternalAuditManager, make_writable_tree
from core.memory import ResearchMemory
from core.spec_audit import SpecAuditManager

STD = ["propext", "Classical.choice", "Quot.sound"]
DEFS = """/-! synthetic approved definitions (test fixture) -/
namespace HamiltonianQuantum
/-- Synthetic score entry. -/
def score (d e : Nat) : Nat := 0
/-- Residue helper (synthetic). -/
def F (d k : Nat) : Nat := k % d
end HamiltonianQuantum
"""
CHALLENGE = ("import HamiltonianQuantum.Definitions\n\n/-! hand-written approved statements (fixture) -/\n\n"
             "namespace HamiltonianQuantum\n\ntheorem t : True := sorry\n\nend HamiltonianQuantum\n")
CAND = "HamiltonianQuantum.Research.score_le_one'"
LEAN = """import HamiltonianQuantum

namespace HamiltonianQuantum.Research

/-- Candidate for the frozen claim. -/
theorem score_le_one' (d e : ℕ) :
    score d e ≤ 1 :=
  -- CANDIDATE-PROOF-MARKER: route through the block decomposition of the residue expansion
  score_le_one d e

end HamiltonianQuantum.Research
"""
CLAIM = "For all natural numbers d and e, the score entry score(d, e) is at most 1."
PROOF = ("Decompose the score sum into residue blocks, telescope the block differences twice and bound each "
         "block by its weight; the weights sum to one by the classical identity.")
REVIEW_ISSUE = "The telescoping of the residue blocks needs the absolute convergence bound before regrouping."


def make_env(tmp_path: Path, config: dict, obligation: str = "OBL-ES-2", classification: str = "new_lemma",
             statement: str = CLAIM, baseline: bool = True) -> SimpleNamespace:
    root = tmp_path / "internal"
    (root / "HamiltonianQuantum").mkdir(parents=True)
    (root / "HamiltonianQuantum" / "Definitions.lean").write_text(DEFS)
    (root / "verification").mkdir()
    (root / "verification" / "HQChallenge.lean").write_text(CHALLENGE)
    (root / "HQResearch").mkdir()
    (root / "HQResearch" / "L0001.lean").write_text(LEAN)
    cfg = copy.deepcopy(config)
    ws = tmp_path / "HamiltonianQuantum-Audit"
    cfg["external_audit"]["workspace"] = str(ws)
    mem = ResearchMemory(tmp_path / "research.db")
    mem.seed_obligations()
    sid = mem.create_session(obligation)
    p = demo_proposal(obligation)
    p.update(classification=classification, statement=statement, proof=PROOF,
             assumptions=[{"text": "d and e range over all natural numbers", "kind": "conditional_hypothesis"},
                          {"text": "Σ_k 2^(-k) = 1", "kind": "established_identity"}])
    p["lean"] = {"code": LEAN, "theorem_names": [CAND]}
    lid, rev = mem.upsert_lemma(p, sid, "FORMALIZATION_PENDING")
    mem.update_lemma_fields(lid, lean_module="HQResearch/L0001.lean", lean_theorems=json.dumps([CAND]))
    mem.add_review(lid, rev, demo_review("VALID", REVIEW_ISSUE))
    ext = ExternalAuditManager(root, cfg, mem)
    ext.init_workspace()
    sm = SpecAuditManager(root, cfg, mem, ext=ext)
    if baseline:
        sm.infra.record("test baseline (synthetic fixture)")       # unsigned operator record
    return SimpleNamespace(root=root, cfg=cfg, mem=mem, ext=ext, sm=sm, lid=lid, ws=ws, tmp=tmp_path, sid=sid,
                           proposal=p)


def cleanup(env: SimpleNamespace) -> None:
    snaps = env.ws / "snapshots"
    if snaps.is_dir():
        for d in snaps.iterdir():
            if d.is_dir() and not d.is_symlink():
                os.chmod(d, 0o755)
    for d in (env.ws, env.tmp):
        if d.exists():
            make_writable_tree(d)


def request_json(env, audit_id: str) -> dict:
    return json.loads((env.ws / "requests" / f"{audit_id}.request.json").read_text())


def statement_report(req: dict, stmt: str = "∀ d e : ℕ, score d e ≤ 1", helpers=(), opens=(),
                     verdict: str = "SPEC_FORMALIZED", **over) -> dict:
    rep = {"schema_version": "hq-statement-audit-report/1", "audit_id": req["audit_id"], "lemma_id": req["lemma_id"],
           "spec_id": req["spec_id"], "spec_sha256": req["spec_sha256"], "snapshot_hash": req["snapshot_hash"],
           "auditor": {"system": "synthetic-test", "model": None, "completed_at": "2026-12-02T00:00:00Z"},
           "independence": {"fresh_session": True, "read_only_assigned_snapshot": True,
                            "saw_candidate_or_proof_material": False, "saw_previous_audit_conclusions": False},
           "independent_formalization": {
               "informal_restatement": "For every pair of naturals d, e the score entry is bounded by one.",
               "quantifiers_and_domains": "∀ d e ∈ ℕ", "hypotheses": [], "convergence_requirements": [],
               "conclusion": "score d e ≤ 1", "lean_opens": list(opens), "lean_helper_definitions": list(helpers),
               "lean_statement": stmt, "formalization_notes": "synthetic"},
           "specification_findings": [], "claim_is_well_posed": "yes", "overall_verdict": verdict,
           "limitations": "synthetic", "disclaimer": DISCLAIMER}
    for k, v in over.items():
        if isinstance(v, dict) and isinstance(rep.get(k), dict):
            rep[k] = dict(rep[k], **v)
        else:
            rep[k] = v
    return rep


def write_report(env, rep: dict) -> Path:
    p = env.ws / "completed" / f"{rep['audit_id']}.report.json"
    p.write_text(json.dumps(rep, ensure_ascii=False))
    return p


def import_statement(env, stmt: str = "∀ d e : ℕ, score d e ≤ 1", **over) -> dict:
    env.sm.freeze(env.lid) if not env.mem.active_spec(env.lid) else None
    res = env.sm.request(env.lid)
    rep = statement_report(request_json(env, res["audit_id"]), stmt, **over)
    write_report(env, rep)
    out = env.ext.import_reports(res["audit_id"])
    return out[0]


OUTCOMES = {"defeq": {"defeq", "forward", "backward"}, "equiv": {"forward", "backward"}, "implies": {"forward"},
            "weaker": {"backward"}, "none": set()}


class FakeLean:
    """Stands in for LeanVerifier. The policy scan is the REAL one; build, axiom audit, kernel replay and
    the comparison run are scripted (the real toolchain is exercised by the --lean tests)."""

    def __init__(self, root: Path, cfg: dict, outcome: str = "equiv", cand_axioms=None, kernel=True, build=True,
                 trivial: set | None = None, spec_axioms=None):
        self.real = LeanVerifier(root, cfg["lean"])
        self.lake = "lake"
        self.outcome, self.kernel, self.build = outcome, kernel, build
        self.cand_axioms = list(cand_axioms or STD)
        self.spec_axioms = list(spec_axioms or STD)
        self.trivial = trivial or set()
        self.calls = []

    def stage_scan(self, files, agent=False):
        return self.real.stage_scan(files, agent)

    def stage_build(self, targets):
        self.calls.append(("build", list(targets)))
        return StageResult("build", self.build, "build succeeded" if self.build else "error: synthetic failure")

    def stage_axiom_audit(self, names, imports, optional=None):
        self.calls.append(("axiom_audit", list(names)))
        decl = {"name": names[0], "found": True, "kind": "theorem", "axioms": self.cand_axioms,
                "type": "∀ (d e : ℕ), score d e ≤ 1", "module": imports[0],
                "approved": set(self.cand_axioms) <= set(STD)}
        ok = set(self.cand_axioms) <= set(STD)
        return StageResult("axiom_audit", ok, "ok" if ok else f"{names[0]}: unapproved axioms"), [decl]

    def stage_kernel_replay(self, modules):
        self.calls.append(("kernel_replay", list(modules)))
        return StageResult("kernel_replay", self.kernel, "leanchecker + lean4lean ok" if self.kernel else "replay failed",
                           {"replayed": {"leanchecker": list(modules)}})

    def _run(self, argv, timeout=None, **kw):
        path = Path(argv[-1])
        text = path.read_text()
        self.calls.append(("run", path.name))
        if "HQCHK" in text:                       # challenge-statement = specification check
            names = re.findall(r"^theorem (\S+) :", text, re.M)
            out = "\n".join("HQCHK " + json.dumps({"name": n, "found": True, "axioms": STD}) for n in names)
            return ProcessResult(argv, 0, out, "", 0.1)
        names = [n.strip().lstrip("`") for n in re.search(r"let names : List Name := \[(.*?)\]", text).group(1).split(",")]
        ok = OUTCOMES[self.outcome] | self.trivial
        lines = []
        for n in names:
            tail = n.rsplit(".", 1)[-1]
            if tail == "statement":
                lines.append({"name": n, "found": True, "kind": "def", "axioms": self.spec_axioms})
            elif tail in ("defeq", "forward", "backward", "spec_trivial", "cand_trivial"):
                lines.append({"name": n, "found": True, "kind": "theorem",
                              "axioms": STD if tail in ok else STD + ["sorryAx"]})
            else:
                lines.append({"name": n, "found": True, "kind": "theorem", "axioms": self.cand_axioms})
        out = "\n".join("HQCMP " + json.dumps(l) for l in lines) + "\nHQCMPAXIOMS []\n"
        return ProcessResult(argv, 0 if ok >= {"forward"} else 1, out, "", 0.1)


def automated_pass(env, outcome: str = "equiv", **lean) -> dict:
    """Frozen spec → blind statement audit → import → infra record → Lean comparison (scripted)."""
    res = import_statement(env)
    assert res["accepted"], res
    if not env.sm.infra.status()["authorized"]:
        env.sm.infra.record("test baseline (synthetic)")
    env.sm._verifier = FakeLean(env.root, env.cfg, outcome, **lean)
    return env.sm.compare(env.lid)


# ---------------------------------------------------------------- throwaway signing keys
SSH_KEYGEN = "/usr/bin/ssh-keygen"


def keygen(d: Path, name: str) -> tuple[Path, str]:
    d.mkdir(parents=True, exist_ok=True)
    key = d / name
    subprocess.run([SSH_KEYGEN, "-q", "-t", "ed25519", "-N", "", "-C", name, "-f", str(key)], check=True)
    return key, (d / f"{name}.pub").read_text().strip()


def sign(key: Path, namespace: str, message: str) -> str:
    msg = key.parent / f"msg-{os.urandom(4).hex()}.txt"
    msg.write_text(message)
    subprocess.run([SSH_KEYGEN, "-Y", "sign", "-q", "-n", namespace, "-f", str(key), str(msg)], check=True,
                   capture_output=True)
    return Path(str(msg) + ".sig").read_text()


def make_anchor(tmp: Path) -> SimpleNamespace:
    from core.approval import TrustAnchor
    keys = tmp / "keys"
    pi, pi_pub = keygen(keys, "pi")
    expert, ex_pub = keygen(keys, "expert")
    rogue, _ = keygen(keys, "rogue")                       # an agent-generated key: NOT in the trust anchor
    adir = tmp / "anchor"
    adir.mkdir()
    (adir / "allowed_signers").write_text(
        f'pi@hq namespaces="hq-human-approval,hq-infra-authorization" {pi_pub}\n'
        f'expert@uni namespaces="hq-expert-review" {ex_pub}\n')
    os.chmod(adir / "allowed_signers", 0o444)
    return SimpleNamespace(anchor=TrustAnchor(adir), pi=pi, expert=expert, rogue=rogue, dir=adir)
