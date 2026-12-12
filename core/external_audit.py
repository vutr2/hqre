"""External independent audit (DeepSeek Harness Desktop) through a separate local workspace.

Internal repo  (~/code/HamiltonianQuantum)        external workspace (~/code/HamiltonianQuantum-Audit)
  orchestrator --request-audit  ──export──▶  requests/<id>.request.json   (read-only for the auditor)
                                              snapshots/<id>/…  + MANIFEST.json (read-only)
  DeepSeek (manual, Desktop) ─────────────▶  completed/<id>.report.json  (the only writable place)
  orchestrator --import-audit   ◀──import──   validated, integrity-checked, persisted to SQLite

Guarantees implemented here:
* only artifacts relevant to the audited lemma revision are exported (never the repository or
  the SQLite database); the existing per-lemma package `audits/<lemma>/` is reused through an
  allow-list with size limits; internal reviews are placed in a separate SEALED folder;
* every snapshot is bound to SHA-256 hashes (manifest stored in SQLite, not trusted from disk),
  and to the internal sources it was built from (lemma revision, Lean files, specifications);
* reports are JSON data only: they are parsed, schema-validated and checked — never executed;
  symbolic links, path traversal, unexpected locations, stale/duplicate/mismatched/modified
  inputs are rejected;
* an audit has its own state dimension (`lemmas.external_audit_status`); importing a report
  NEVER changes a lemma's verification status and never promotes anything to FORMALLY_VERIFIED.

Same-user filesystem permissions are a guard rail, not operating-system isolation: a program
running as the same macOS user can change them back.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import secrets
import shutil
import stat
from contextlib import contextmanager
from datetime import datetime, timezone
from pathlib import Path

from core.problem import load_problem
from core.protocol import ProtocolError, validate

SCHEMA_VERSION = "hq-external-audit-report/1"
REQUEST_VERSION = "hq-external-audit-request/1"
AUDIT_ID_PATTERN = r"^HQA-L[0-9]{4,}-r[0-9]+-[0-9]{8}T[0-9]{6}Z-[0-9a-f]{6}$"
AUDIT_ID_RE = re.compile(AUDIT_ID_PATTERN)
SAFE_FILE_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,180}\.json$")
LEMMA_RE = re.compile(r"^L[0-9]{4,}$")
DISCLAIMER = ("This report is an AI audit. It is not a proof, not formal verification, and not human expert "
              "approval; agreement among AI systems does not establish mathematical correctness.")
ISSUE_CATEGORIES = [
    "weakened_conclusion", "hidden_assumption", "strengthened_assumption", "quantifier_error", "domain_error",
    "missing_convergence_condition", "circular_reasoning", "vacuous_statement", "definition_change",
    "assumption_equivalent_to_conclusion", "translation_error", "logical_gap", "false_step", "counterexample",
    "lean_mismatch", "other"]
_ISSUE = {"type": "object", "additionalProperties": False, "required": ["category", "description", "location", "severity"],
          "properties": {"category": {"type": "string", "enum": ISSUE_CATEGORIES},
                         "description": {"type": "string", "maxLength": 6000},
                         "location": {"type": "string", "maxLength": 600},
                         "severity": {"type": "string", "enum": ["fatal", "major", "minor"]}}}
_TEXTS = {"type": "array", "maxItems": 60, "items": {"type": "string", "maxLength": 4000}}
REPORT_SCHEMA: dict = {
    "type": "object", "additionalProperties": False,
    "required": ["schema_version", "audit_id", "lemma_id", "revision", "snapshot_hash", "auditor",
                 "independent_specification", "proof_audit", "lean_audit", "unresolved_obligations",
                 "comparison_with_internal_review", "overall_verdict", "limitations", "disclaimer"],
    "properties": {
        "schema_version": {"type": "string", "enum": [SCHEMA_VERSION]},
        "audit_id": {"type": "string", "pattern": AUDIT_ID_PATTERN},
        "lemma_id": {"type": "string", "pattern": LEMMA_RE.pattern},
        "revision": {"type": "integer", "minimum": 1},
        "snapshot_hash": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "auditor": {"type": "object", "additionalProperties": False, "required": ["system", "model", "completed_at"],
                    "properties": {"system": {"type": "string", "maxLength": 200},
                                   "model": {"type": ["string", "null"], "maxLength": 200},
                                   "completed_at": {"type": "string", "maxLength": 64}}},
        "independent_specification": {
            "type": "object", "additionalProperties": False,
            "required": ["written_before_reading_proof", "written_before_reading_internal_review",
                         "reconstructed_statement", "quantifiers_and_domains", "assumptions", "conclusion",
                         "matches_frozen_claim", "specification_issues"],
            "properties": {"written_before_reading_proof": {"type": "boolean"},
                           "written_before_reading_internal_review": {"type": "boolean"},
                           "reconstructed_statement": {"type": "string", "maxLength": 12000},
                           "quantifiers_and_domains": {"type": "string", "maxLength": 6000},
                           "assumptions": _TEXTS,
                           "conclusion": {"type": "string", "maxLength": 6000},
                           "matches_frozen_claim": {"type": "string", "enum": ["yes", "no", "partially"]},
                           "specification_issues": {"type": "array", "maxItems": 100, "items": _ISSUE}}},
        "proof_audit": {
            "type": "object", "additionalProperties": False,
            "required": ["verdict", "issues", "counterexamples", "convergence_checks"],
            "properties": {"verdict": {"type": "string", "enum": ["VALID", "GAP", "FALSE", "CIRCULAR", "INCONCLUSIVE"]},
                           "issues": {"type": "array", "maxItems": 100, "items": _ISSUE},
                           "counterexamples": _TEXTS,
                           "convergence_checks": {"type": "string", "maxLength": 12000}}},
        "lean_audit": {
            "type": "object", "additionalProperties": False,
            "required": ["applicable", "statement_matches_claim", "issues"],
            "properties": {"applicable": {"type": "boolean"},
                           "statement_matches_claim": {"type": "string",
                                                       "enum": ["yes", "no", "partially", "not_applicable"]},
                           "issues": {"type": "array", "maxItems": 100, "items": _ISSUE}}},
        "unresolved_obligations": {
            "type": "array", "maxItems": 100,
            "items": {"type": "object", "additionalProperties": False, "required": ["description", "severity"],
                      "properties": {"description": {"type": "string", "maxLength": 6000},
                                     "severity": {"type": "string", "enum": ["blocking", "major", "minor"]}}}},
        "comparison_with_internal_review": {
            "type": "object", "additionalProperties": False,
            "required": ["internal_review_read", "agreements", "disagreements"],
            "properties": {"internal_review_read": {"type": "boolean"}, "agreements": _TEXTS, "disagreements": _TEXTS}},
        "overall_verdict": {"type": "string", "enum": ["NO_ISSUES_FOUND", "ISSUES_FOUND", "FATAL_ISSUES", "INCONCLUSIVE"]},
        "limitations": {"type": "string", "maxLength": 12000},
        "disclaimer": {"type": "string", "enum": [DISCLAIMER]},
    },
}
REQUEST_SCHEMA: dict = {
    "type": "object", "additionalProperties": False,
    "required": ["schema_version", "audit_id", "lemma_id", "revision", "title", "created_at", "critical",
                 "critical_reason", "snapshot_dir", "snapshot_hash", "manifest_file", "report_path",
                 "report_schema", "protocol", "reading_order", "sealed"],
    "properties": {
        "schema_version": {"type": "string", "enum": [REQUEST_VERSION]},
        "audit_id": {"type": "string", "pattern": AUDIT_ID_PATTERN},
        "lemma_id": {"type": "string", "pattern": LEMMA_RE.pattern},
        "revision": {"type": "integer", "minimum": 1}, "title": {"type": "string"},
        "created_at": {"type": "string"}, "critical": {"type": "boolean"},
        "critical_reason": {"type": ["string", "null"]}, "snapshot_dir": {"type": "string"},
        "snapshot_hash": {"type": "string", "pattern": "^[0-9a-f]{64}$"}, "manifest_file": {"type": "string"},
        "report_path": {"type": "string"}, "report_schema": {"type": "string"}, "protocol": {"type": "string"},
        "reading_order": {"type": "array", "items": {"type": "string"}},
        "sealed": {"type": "array", "items": {"type": "string"}},
    },
}

READ_ONLY_DIRS = ("schemas", "requests", "snapshots", "examples")
# Snapshot phases (same blind order as the existing audits/<lemma>/ packages: A specification,
# B candidate, C verification/history; internal AI reviews sealed until the end).
P1, P2, P3, P4 = "1_specification", "2_candidate", "3_verification", "4_sealed_internal_review"
PACKAGE_PHASE = {"specification": P1, "candidate": P2, "verification": P3, "dependencies": P3,
                 "provenance": P3, "review": P4}
READING_ORDER = [f"{P1}/ (then write your independent specification)", f"{P2}/", f"{P3}/",
                 f"{P4}/ (only after phases 1-3 are written)"]
ALL_DIRS = ("schemas", "requests", "snapshots", "completed", "examples")
ELIGIBLE_DEFAULT = ["INFORMALLY_PROVED", "FORMALIZATION_PENDING", "FORMALLY_VERIFIED"]


class AuditError(RuntimeError):
    pass


def report_summary(report: dict, max_items: int = 6) -> str:
    """Compact plain-text summary of an imported report (for research memory and checkpoints)."""
    if report.get("schema_version") == "hq-statement-audit-report/1":
        from core.spec_audit import statement_report_summary
        return statement_report_summary(report, max_items)
    items = ([("spec", i) for i in report["independent_specification"]["specification_issues"]]
             + [("proof", i) for i in report["proof_audit"]["issues"]] + [("lean", i) for i in report["lean_audit"]["issues"]])
    order = {"fatal": 0, "major": 1, "minor": 2}
    items.sort(key=lambda x: order.get(x[1]["severity"], 3))
    lines = [f"External audit (AI, not approval) of {report['lemma_id']} rev{report['revision']}: overall "
             f"{report['overall_verdict']}, proof {report['proof_audit']['verdict']}, spec match "
             f"{report['independent_specification']['matches_frozen_claim']}, Lean match "
             f"{report['lean_audit']['statement_matches_claim']}"]
    for sec, i in items[:max_items]:
        lines.append(f"- [{i['severity']}] {sec}/{i['category']}: {sanitize(i['description'], 400)}")
    for o in report["unresolved_obligations"][:max_items]:
        lines.append(f"- obligation [{o['severity']}]: {sanitize(o['description'], 400)}")
    return "\n".join(lines)


def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as fh:
        for block in iter(lambda: fh.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def sha256_text(t: str) -> str:
    return hashlib.sha256(t.encode("utf-8")).hexdigest()


def canonical(obj) -> str:
    return json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def sanitize(text: str, limit: int = 4000) -> str:
    """For terminal display only: drop control/escape characters a report could use to spoof output."""
    text = re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", str(text))
    text = "".join(ch for ch in text if ch in "\n\t" or (ord(ch) >= 32 and ord(ch) != 127))
    return text if len(text) <= limit else text[:limit] + " …[truncated]"


@contextmanager
def writable(*paths: Path):
    """Temporarily add owner-write permission to read-only workspace directories."""
    saved = []
    for p in paths:
        if p.exists() and not p.is_symlink():
            mode = p.stat().st_mode
            saved.append((p, mode))
            os.chmod(p, mode | stat.S_IWUSR)
    try:
        yield
    finally:
        for p, mode in reversed(saved):
            if p.exists():
                os.chmod(p, stat.S_IMODE(mode))


def make_read_only(root: Path) -> None:
    for dirpath, dirnames, filenames in os.walk(root, topdown=False):
        for f in filenames:
            fp = Path(dirpath) / f
            if not fp.is_symlink():
                os.chmod(fp, 0o444)
        os.chmod(dirpath, 0o555)


def make_writable_tree(root: Path) -> None:
    for dirpath, dirnames, filenames in os.walk(root):
        os.chmod(dirpath, 0o755)
        for f in filenames:
            fp = Path(dirpath) / f
            if not fp.is_symlink():
                os.chmod(fp, 0o644)


def manifest_of(snapshot: Path) -> dict:
    """SHA-256 of every regular file (MANIFEST.json excluded). Symbolic links are refused."""
    files = {}
    for dirpath, dirnames, filenames in os.walk(snapshot):
        for name in dirnames + filenames:
            p = Path(dirpath) / name
            if p.is_symlink():
                raise AuditError(f"symbolic link inside snapshot: {p.relative_to(snapshot)}")
        for f in filenames:
            p = Path(dirpath) / f
            rel = p.relative_to(snapshot).as_posix()
            if rel == "MANIFEST.json":
                continue
            files[rel] = {"sha256": sha256_file(p), "bytes": p.stat().st_size}
    root = hashlib.sha256("\n".join(f"{v['sha256']}  {k}" for k, v in sorted(files.items())).encode()).hexdigest()
    return {"files": dict(sorted(files.items())), "snapshot_hash": root}


class ExternalAuditManager:
    def __init__(self, root: Path, cfg: dict, memory, knowledge=None, workspace: Path | None = None):
        self.root = Path(root).resolve()
        self.cfg = cfg
        self.acfg = cfg.get("external_audit", {})
        self.memory = memory
        self.knowledge = knowledge
        ws = workspace or Path(os.path.expanduser(self.acfg.get("workspace", "~/code/HamiltonianQuantum-Audit")))
        self.ws = Path(os.path.abspath(ws))
        self.max_report_bytes = int(self.acfg.get("max_report_bytes", 2_000_000))
        self.max_package_file_bytes = int(self.acfg.get("max_package_file_bytes", 1_000_000))

    # ------------------------------------------------------------------ workspace
    def d(self, name: str) -> Path:
        return self.ws / name

    def check_workspace(self) -> list[str]:
        """Problems that make the workspace unsafe/unusable (empty list = OK)."""
        problems = []
        if not self.ws.exists():
            return [f"workspace {self.ws} does not exist (run --init-audit-workspace)"]
        if self.ws.is_symlink():
            problems.append(f"workspace root {self.ws} is a symbolic link")
        real = self.ws.resolve()
        if real == self.root or self.root in real.parents or real in self.root.parents:
            problems.append("workspace must be outside the internal research repository (and not contain it)")
        if (self.ws / ".git").exists():
            problems.append("workspace must not be a git repository")
        for name in ALL_DIRS:
            p = self.d(name)
            if not p.exists():
                problems.append(f"missing directory {name}/")
            elif p.is_symlink() or not p.is_dir():
                problems.append(f"{name}/ must be a real directory")
        completed = self.d("completed")
        for dirpath, dirnames, filenames in os.walk(self.ws):
            for n in dirnames + filenames:
                q = Path(dirpath) / n
                # links inside completed/ (the auditor-writable area) are rejected per file by discover();
                # a link anywhere else means the read-only material can no longer be trusted
                if q.is_symlink() and q.parent != completed:
                    problems.append(f"symbolic link in workspace: {q.relative_to(self.ws)}")
        return problems

    def permission_report(self) -> list[str]:
        out = []
        for name in READ_ONLY_DIRS:
            p = self.d(name)
            if p.exists() and os.access(p, os.W_OK):
                out.append(f"{name}/ is writable (intended read-only for the auditor)")
        if self.d("completed").exists() and not os.access(self.d("completed"), os.W_OK):
            out.append("completed/ is not writable")
        return out

    def init_workspace(self) -> dict:
        from core import external_audit_docs as docs
        if self.ws.is_symlink():
            raise AuditError(f"refusing to use symbolic link as workspace: {self.ws}")
        real = self.ws.resolve() if self.ws.exists() else self.ws
        if real == self.root or self.root in real.parents or real in self.root.parents:
            raise AuditError("the audit workspace must be outside the internal research repository")
        self.ws.mkdir(parents=True, exist_ok=True)
        created = []
        for name in ALL_DIRS:
            p = self.d(name)
            if p.is_symlink():
                raise AuditError(f"{p} is a symbolic link")
            if not p.exists():
                p.mkdir()
                created.append(name + "/")
        from core.spec_audit import STATEMENT_REPORT_SCHEMA, STATEMENT_REQUEST_SCHEMA
        texts = {"AGENTS.md": docs.agents_md(), "README.md": docs.readme_md(), "audit_protocol.md": docs.protocol_md(),
                 "statement_audit_protocol.md": docs.statement_protocol_md()}
        for name, text in texts.items():
            self._write_owned(self.ws / name, text)
        with writable(self.d("schemas")):
            for name, schema in (("audit_report.schema.json", REPORT_SCHEMA),
                                 ("audit_request.schema.json", REQUEST_SCHEMA),
                                 ("statement_audit_report.schema.json", STATEMENT_REPORT_SCHEMA),
                                 ("statement_audit_request.schema.json", STATEMENT_REQUEST_SCHEMA)):
                self._write_owned(self.d("schemas") / name, json.dumps(schema, indent=2, ensure_ascii=False) + "\n")
        self._write_examples()
        if not (self.d("requests") / "INDEX.json").exists():
            self._write_index()
        for name in READ_ONLY_DIRS:
            make_read_only(self.d(name))
        os.chmod(self.d("completed"), 0o755)
        return {"workspace": str(self.ws), "created": created, "problems": self.check_workspace()}

    def _write_owned(self, path: Path, text: str) -> None:
        if path.is_symlink():
            raise AuditError(f"refusing to write through symbolic link {path}")
        if path.exists():
            os.chmod(path, 0o644)
        path.write_text(text, encoding="utf-8")
        os.chmod(path, 0o444)

    def _write_examples(self) -> None:
        from core import external_audit_docs as docs
        ex = self.d("examples")
        if ex.is_symlink():
            raise AuditError("examples/ is a symbolic link")
        make_writable_tree(ex)                      # regenerate (orchestrator-owned), then lock again
        for child in ex.iterdir():                  # drop outdated example files
            if child.is_dir() and not child.is_symlink():
                shutil.rmtree(child)
            else:
                child.unlink()
        for name, obj in {**docs.examples(DISCLAIMER, SCHEMA_VERSION, REQUEST_VERSION),
                          **docs.statement_examples(DISCLAIMER)}.items():
            p = ex / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(obj if isinstance(obj, str) else json.dumps(obj, indent=2, ensure_ascii=False) + "\n",
                         encoding="utf-8")
        make_read_only(ex)

    def _write_index(self) -> None:
        rows = [{"audit_id": a["audit_id"], "kind": a.get("kind") or "PROOF_AUDIT", "lemma_id": a["lemma_id"],
                 "revision": a["revision"], "spec_id": a.get("spec_id"),
                 "status": a["status"], "request": a["request_path"], "report_path": f"completed/{a['audit_id']}.report.json",
                 "critical": bool(a["critical"])} for a in self.memory.external_audits()
                if a["workspace"] == str(self.ws)]
        idx = {"generated_at": _now(), "note": "Maintained by the HQRE orchestrator. Pending = awaiting a report.",
               "audits": rows}
        with writable(self.d("requests")):
            self._write_owned(self.d("requests") / "INDEX.json", json.dumps(idx, indent=2, ensure_ascii=False) + "\n")

    # ------------------------------------------------------------------ eligibility
    def _critical(self, lemma: dict, proposal: dict) -> str | None:
        scfg = self.cfg.get("statement_audit", {})
        pack = load_problem(self.root, self.cfg)
        markers = list(dict.fromkeys([*pack.critical_markers, *self.acfg.get("critical_markers", []),
                                      *scfg.get("critical_markers", [])]))
        text = " ".join([lemma.get("title") or "", lemma.get("statement") or "", lemma.get("lean_theorems") or "",
                         " ".join(proposal.get("depends_on", []))])
        hits = [m for m in markers if m.lower() in text.lower()]
        obligations = [*pack.critical_obligations, *self.acfg.get("critical_obligations", []),
                       *scfg.get("critical_obligations", [])]
        if lemma.get("obligation_id") in obligations:
            hits.append(f"obligation {lemma['obligation_id']}")
        # results that ARE target-equivalent or rest on a target-equivalent criterion
        if proposal.get("classification") == "reformulation_of_target" or lemma.get("classification") == "reformulation_of_target":
            hits.append("classified as a reformulation of the target")
        if any(a.get("kind") == "target_equivalent_criterion" for a in proposal.get("assumptions", [])):
            hits.append("uses a target-equivalent criterion")
        return ("enhanced technical and independent AI audits required (" + ", ".join(hits) + "); expert review optional") if hits else None

    def latest_revision(self, lid: str) -> tuple[int, dict]:
        rev = self.memory.latest_revision(lid)
        if not rev:
            raise AuditError(f"{lid} has no recorded revision")
        return rev["revision"], rev["proposal"]

    def eligible(self) -> list[dict]:
        statuses = self.acfg.get("eligible_statuses", ELIGIBLE_DEFAULT)
        out = []
        for l in self.memory.lemmas():
            if not LEMMA_RE.match(l["id"]) or l["status"] not in statuses:
                continue
            try:
                rev, _ = self.latest_revision(l["id"])
            except AuditError:
                continue
            done = [a for a in self.memory.external_audits(l["id"]) if (a.get("kind") or "PROOF_AUDIT") == "PROOF_AUDIT"
                    and a["revision"] == rev and a["status"] in ("PENDING", "IMPORTED")]
            if not done:
                out.append(dict(l, revision=rev))
        order = {"FORMALIZATION_PENDING": 0, "INFORMALLY_PROVED": 1, "FORMALLY_VERIFIED": 2}
        return sorted(out, key=lambda l: (order.get(l["status"], 9), l["id"]))

    # ------------------------------------------------------------------ export
    def _source_hashes(self, lid: str, revision: int, proposal: dict) -> dict:
        lean_cfg = self.cfg["lean"]
        files = {"HamiltonianQuantum/Definitions.lean": self.root / "HamiltonianQuantum" / "Definitions.lean",
                 lean_cfg["challenge_file"]: self.root / lean_cfg["challenge_file"]}
        lemma = self.memory.get_lemma(lid) or {}
        if lemma.get("lean_module"):
            files[lemma["lean_module"]] = self._lean_path(lemma)
        out = {"lemma_revision": revision, "proposal_sha256": sha256_text(canonical(proposal))}
        for rel, p in files.items():
            out[rel] = sha256_file(p) if p and p.is_file() else None
        return out

    def _lean_path(self, lemma: dict) -> Path | None:
        mod = lemma.get("lean_module")
        if not mod:
            return None
        p = Path(mod) if mod.endswith(".lean") else Path(*mod.split(".")).with_suffix(".lean")
        p = p if p.is_absolute() else self.root / p
        return p if p.is_file() else None

    def request(self, target: str) -> dict:
        problems = self.check_workspace()
        if problems:
            raise AuditError("workspace not ready: " + "; ".join(problems))
        if target in ("next", "latest"):
            cands = self.eligible()
            if not cands:
                raise AuditError("no eligible lemma: every eligible lemma already has a pending/imported audit "
                                 "for its latest revision")
            lid = cands[0]["id"]
        else:
            if not LEMMA_RE.match(target):
                raise AuditError(f"invalid lemma id {target!r}")
            lid = target
        lemma = self.memory.get_lemma(lid)
        if not lemma:
            raise AuditError(f"unknown lemma {lid}")
        revision, proposal = self.latest_revision(lid)
        from core.spec_audit import SpecAuditManager
        specs = SpecAuditManager(self.root,self.cfg,self.memory,ext=self)
        if self._critical(lemma,proposal) and not specs.active_ispec(lid):
            raise AuditError('PROOF_AUDIT blocked: critical result needs an imported, compiled, hash-bound independent specification (--compile-spec)')
        for a in self.memory.external_audits(lid):
            if a.get("kind") == "STATEMENT_AUDIT" and a["status"] == "PENDING":
                raise AuditError(f"{lid} has a pending STATEMENT_AUDIT {a['audit_id']}: import it before exporting the "
                                 "proof audit (staged disclosure — the candidate must not be visible while the "
                                 "independent specification is being written)")
        for a in self.memory.external_audits(lid):
            if (a.get("kind") or "PROOF_AUDIT") != "PROOF_AUDIT":
                continue
            if a["status"] == "PENDING" and a["revision"] == revision:
                raise AuditError(f"{lid} revision {revision} already has a pending audit {a['audit_id']}")
            if a["status"] == "PENDING" and a["revision"] < revision:
                self.memory.update_external_audit(a["audit_id"], status="SUPERSEDED",
                                                  notes=f"lemma moved to revision {revision}")
                self.memory.audit_event(a["audit_id"], "superseded", f"new revision {revision}")
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        audit_id = f"HQA-{lid}-r{revision}-{stamp}-{secrets.token_hex(3)}"
        critical = self._critical(lemma, proposal)
        snap = self.d("snapshots") / audit_id
        with writable(self.d("snapshots")):
            snap.mkdir()
            try:
                included = self._build_snapshot(snap, lid, revision, lemma, proposal, critical)
                man = manifest_of(snap)
                (snap / "MANIFEST.json").write_text(json.dumps(dict(man, audit_id=audit_id, lemma_id=lid,
                                                                    revision=revision, created_at=_now()),
                                                               indent=2, ensure_ascii=False) + "\n")
            except Exception:
                make_read_only(snap)
                raise
            make_read_only(snap)
        req = {"schema_version": REQUEST_VERSION, "audit_id": audit_id, "lemma_id": lid, "revision": revision,
               "title": lemma["title"], "created_at": _now(), "critical": bool(critical), "critical_reason": critical,
               "snapshot_dir": f"snapshots/{audit_id}", "snapshot_hash": man["snapshot_hash"],
               "manifest_file": f"snapshots/{audit_id}/MANIFEST.json",
               "report_path": f"completed/{audit_id}.report.json", "report_schema": "schemas/audit_report.schema.json",
               "protocol": "audit_protocol.md",
               "reading_order": READING_ORDER,
               "sealed": [f"{P4}/"]}
        validate(req, REQUEST_SCHEMA)
        req_path = self.d("requests") / f"{audit_id}.request.json"
        with writable(self.d("requests")):
            req_path.write_text(json.dumps(req, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            os.chmod(req_path, 0o444)
        self.memory.add_external_audit({
            "audit_id": audit_id, "lemma_id": lid, "revision": revision, "status": "PENDING",
            "critical": int(bool(critical)), "critical_reason": critical, "workspace": str(self.ws),
            "request_path": f"requests/{audit_id}.request.json", "request_sha256": sha256_file(req_path),
            "snapshot_path": f"snapshots/{audit_id}", "snapshot_hash": man["snapshot_hash"],
            "manifest": json.dumps(man["files"]), "source_hashes": json.dumps(self._source_hashes(lid, revision, proposal)),
            "created_at": _now(), "kind": "PROOF_AUDIT"})
        self.memory.set_external_audit_status(lid, "EXTERNAL_AUDIT_PENDING")
        self.memory.audit_event(audit_id, "exported", {"lemma": lid, "revision": revision, "files": len(man["files"]),
                                                       "snapshot_hash": man["snapshot_hash"], "included": included})
        self._write_index()
        return {"audit_id": audit_id, "lemma_id": lid, "revision": revision, "critical": critical,
                "snapshot_hash": man["snapshot_hash"], "files": len(man["files"]), "request": str(req_path),
                "snapshot": str(snap), "included_from_package": included}

    def _put(self, snap: Path, rel: str, data: str | bytes) -> None:
        p = snap / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(data, bytes):
            p.write_bytes(data)
        else:
            p.write_text(data, encoding="utf-8")

    def _build_snapshot(self, snap: Path, lid: str, revision: int, lemma: dict, proposal: dict,
                        critical: str | None) -> list[str]:
        ob = self.memory.get_obligation(lemma.get("obligation_id") or proposal.get("obligation_id") or "")
        self._put(snap, "README.txt",
                  "Audit snapshot (read-only). Read the phases in order and do not open a later phase before\n"
                  "your notes for the earlier one are written:\n"
                  f"  {P1}/  frozen claim, approved definitions and approved statements (specification only)\n"
                  f"  {P2}/  proposed proof, candidate Lean formalization, candidate derivations\n"
                  f"  {P3}/  internal verification results, dependency data, provenance, dossier context\n"
                  f"  {P4}/  SEALED internal AI reviews — read last; they are not approval\n")
        claim = {"lemma_id": lid, "revision": revision, "title": lemma["title"],
                 "frozen_claim": {"statement": proposal.get("statement"), "assumptions": proposal.get("assumptions", []),
                                  "classification": proposal.get("classification"),
                                  "depends_on": proposal.get("depends_on", [])},
                 "obligation": ({"id": ob["id"], "title": ob["title"], "statement": ob["statement"]} if ob else None),
                 "lean_theorem_names": (proposal.get("lean") or {}).get("theorem_names", []),
                 "verification_status": lemma["status"],
                 "critical": critical,
                 "notice": "Research claim to audit. Nothing here is verified by being in this file; "
                           "verification status above is the internal status at export time."}
        self._put(snap, f"{P1}/claim.json", json.dumps(claim, indent=2, ensure_ascii=False) + "\n")
        frozen = self.memory.active_spec(lid) if hasattr(self.memory, "active_spec") else None
        if frozen:
            self._put(snap, f"{P1}/frozen_specification.json", json.dumps(
                {"spec_id": frozen["spec_id"], "spec_sha256": frozen["sha256"], "notice": "The claim as frozen before "
                 "review and formalization; the proof must establish THIS claim.",
                 "specification": json.loads(frozen["content"])}, indent=2, ensure_ascii=False) + "\n")
        from core.spec_audit import SpecAuditManager
        sm=SpecAuditManager(self.root,self.cfg,self.memory,ext=self)
        isp=sm.active_ispec(lid)
        if isp:
            self._put(snap,f'{P1}/independent_specification.lean',(self.root/isp['module_path']).read_bytes())
            self._put(snap,f'{P3}/independent_spec_compilation.json',json.dumps(sm.compilation_status(isp),indent=2)+'\n')
        for rel in ("HamiltonianQuantum/Definitions.lean", self.cfg["lean"]["challenge_file"]):
            p = self.root / rel
            if p.is_file():
                self._put(snap, f"{P1}/{Path(rel).name}", p.read_bytes())
        self._put(snap, f"{P1}/NOTE.txt",
                  "Definitions.lean: approved definitions. HQChallenge.lean: human-approved statements of the "
                  "formally verified foundations (proofs are `sorry` there BY DESIGN: it is a specification, not "
                  "the proofs).\n")
        self._put(snap, f"{P2}/proof.txt", (proposal.get("proof") or "(no proof text recorded)") + "\n")
        if proposal.get("numerical_evidence"):
            self._put(snap, f"{P2}/numerical_evidence.txt", proposal["numerical_evidence"] + "\n")
        if proposal.get("obstruction"):
            self._put(snap, f"{P2}/obstruction.txt", proposal["obstruction"] + "\n")
        lean_path = self._lean_path(lemma)
        if lean_path:
            self._put(snap, f"{P2}/{lean_path.name}", lean_path.read_bytes())
        results = self.memory._all("SELECT target, stage, ok, detail, created_at FROM lean_results WHERE lemma_id=? "
                                   "ORDER BY id DESC LIMIT 40", (lid,))
        self._put(snap, f"{P3}/internal_lean_results.json", json.dumps(results, indent=2, ensure_ascii=False) + "\n")
        included = self._copy_package(snap, lid)
        reviews = [{"revision": r["revision"], "verdict": r["verdict"], "review": r["review"], "created_at": r["created_at"]}
                   for r in self.memory.reviews(lid)]
        self._put(snap, f"{P4}/README.txt",
                  "SEALED. Read this folder only AFTER your independent specification and proof audit are written "
                  "into your draft report. Internal reviews are AI reviews (Claude); they are not approval.\n")
        self._put(snap, f"{P4}/internal_reviews.json", json.dumps(reviews, indent=2, ensure_ascii=False) + "\n")
        if self.knowledge is not None:
            try:
                q = f"{lemma['title']}\n{proposal.get('statement', '')}\n" + " ".join(
                    a.get("text", "") for a in proposal.get("assumptions", []))
                res = self.knowledge.retrieve(q, int(self.acfg.get("context_budget_tokens", 3000)))
                ex = [{"source": self.knowledge.provenance(it.chunk), "content": it.chunk["content"]}
                      for it in res.items if it.chunk["source"] in ("pdf", "text", "markdown")]
                if ex:
                    self._put(snap, f"{P3}/dossier_excerpts.json", json.dumps(
                        {"notice": "Research CONTEXT from the project's dossiers — unverified, may contain errors.",
                         "excerpts": ex}, indent=2, ensure_ascii=False) + "\n")
            except Exception as exc:                       # context is optional; never block an export
                self._put(snap, f"{P3}/dossier_excerpts_unavailable.txt", f"{exc}\n")
        return included

    def _copy_package(self, snap: Path, lid: str) -> list[str]:
        """Reuse the existing per-lemma audit package audits/<lemma>/ through an allow-list, keeping
        its blind phase structure (specification → candidate → verification/history → reviews)."""
        pkg = self.root / self.acfg.get("package_dir", "audits") / lid
        if not pkg.is_dir() or pkg.is_symlink():
            return []
        allowed_ext = set(self.acfg.get("package_extensions", [".txt", ".json", ".lean", ".md"]))
        py_dirs = set(self.acfg.get("package_python_dirs", ["candidate"]))
        skip_dirs = set(self.acfg.get("package_skip_dirs", ["lean-source", "provenance/agents"]))
        skip_files = set(self.acfg.get("package_skip_files", ["provenance/config.json"]))
        included = []
        for dirpath, dirnames, filenames in os.walk(pkg):
            rel_dir = Path(dirpath).relative_to(pkg).as_posix()
            dirnames[:] = [d for d in dirnames if not (Path(dirpath) / d).is_symlink()
                           and (f"{rel_dir}/{d}" if rel_dir != "." else d) not in skip_dirs]
            for f in sorted(filenames):
                src = Path(dirpath) / f
                rel = src.relative_to(pkg).as_posix()
                if src.is_symlink() or rel in skip_files:
                    continue
                top = rel.split("/")[0] if "/" in rel else ""
                ext_ok = src.suffix in allowed_ext or (src.suffix == ".py" and top in py_dirs)
                if not ext_ok or src.stat().st_size > self.max_package_file_bytes:
                    continue
                phase = PACKAGE_PHASE.get(top, P3)
                self._put(snap, f"{phase}/package/{rel}", src.read_bytes())
                included.append(rel)
        return included

    # ------------------------------------------------------------------ import
    def discover(self) -> tuple[list[Path], list[str]]:
        comp = self.d("completed")
        found, problems = [], []
        if not comp.is_dir() or comp.is_symlink():
            return [], ["completed/ missing or not a real directory"]
        for p in sorted(comp.iterdir()):
            if p.is_symlink():
                problems.append(f"symbolic link rejected: completed/{p.name}")
            elif p.is_dir():
                if p.name != "rejected":
                    problems.append(f"unexpected directory ignored: completed/{p.name}")
            elif p.name.startswith("."):
                continue
            elif not SAFE_FILE_RE.match(p.name):
                problems.append(f"unexpected file name ignored: completed/{p.name!r}")
            else:
                found.append(p)
        return found, problems

    def _safe_load(self, p: Path) -> dict:
        comp = self.d("completed").resolve()
        if p.is_symlink():
            raise AuditError("symbolic link")
        real = p.resolve()
        if real.parent != comp or not real.is_file():
            raise AuditError("report outside completed/ (path traversal or unexpected location)")
        if p.stat().st_size > self.max_report_bytes:
            raise AuditError(f"report larger than {self.max_report_bytes} bytes")
        raw = p.read_bytes()

        def bad_constant(c):
            raise ValueError(f"non-finite number {c} not allowed")
        try:
            obj = json.loads(raw.decode("utf-8"), parse_constant=bad_constant)
        except (UnicodeDecodeError, ValueError) as exc:
            raise AuditError(f"malformed JSON: {exc}") from exc
        if not isinstance(obj, dict):
            raise AuditError("report is not a JSON object")
        return obj

    def _verify_snapshot(self, row: dict) -> None:
        snap = self.ws / row["snapshot_path"]
        if snap.is_symlink() or not snap.is_dir():
            raise AuditError("snapshot missing or replaced by a symbolic link")
        sealed = stat.S_IMODE(snap.stat().st_mode) == 0          # sealed during a pending statement audit
        if sealed:
            os.chmod(snap, 0o555)
        try:
            now = manifest_of(snap)
        finally:
            if sealed:
                os.chmod(snap, 0)
        expected = json.loads(row["manifest"])
        if now["files"] != expected or now["snapshot_hash"] != row["snapshot_hash"]:
            changed = sorted(set(now["files"]) ^ set(expected)) + sorted(
                k for k in set(now["files"]) & set(expected) if now["files"][k] != expected[k])
            raise AuditError(f"snapshot was modified after export: {changed[:8]}")
        req = self.ws / row["request_path"]
        if req.is_symlink() or not req.is_file() or sha256_file(req) != row["request_sha256"]:
            raise AuditError("request file was modified, replaced or removed after export")

    def _is_stale(self, row: dict) -> str | None:
        try:
            revision, proposal = self.latest_revision(row["lemma_id"])
        except AuditError as exc:
            return str(exc)
        if revision != row["revision"]:
            return f"lemma is now at revision {revision} (report audits revision {row['revision']})"
        now = self._source_hashes(row["lemma_id"], revision, proposal)
        then = json.loads(row["source_hashes"])
        changed = [k for k in then if now.get(k) != then.get(k)]
        return f"internal sources changed since export: {changed}" if changed else None

    def import_reports(self, target: str = "all") -> list[dict]:
        problems = self.check_workspace()
        if problems:
            raise AuditError("workspace not safe: " + "; ".join(problems))
        files, warnings = self.discover()
        results = [{"file": w, "accepted": False, "reason": w} for w in warnings if "symbolic link" in w]
        for w in warnings:
            self.memory.audit_event(None, "discovery_warning", w)
        if target == "latest":                  # newest report file only
            files = sorted(files, key=lambda f: f.stat().st_mtime, reverse=True)
        for p in files:
            res = self._import_one(p, "all" if target == "latest" else target)
            if res is None or res.get("skipped"):
                continue
            results.append(res)
            if target == "latest":
                break
        self._write_index()
        return results

    def _matches_target(self, row_or_report: dict, target: str) -> bool:
        if target in ("all", "latest"):
            return True
        return target in (row_or_report.get("audit_id"), row_or_report.get("lemma_id"))

    def _import_one(self, p: Path, target: str) -> dict | None:
        name = f"completed/{p.name}"
        try:
            report = self._safe_load(p)
        except AuditError as exc:
            self.memory.audit_event(None, "rejected", {"file": name, "reason": str(exc)})
            return {"file": name, "accepted": False, "reason": str(exc)}
        if not self._matches_target(report, target):
            return None
        audit_id = report.get("audit_id") if isinstance(report.get("audit_id"), str) else None
        if report.get("schema_version") == "hq-statement-audit-report/1" or (audit_id or "").startswith("HQS-"):
            from core.spec_audit import SpecAuditManager            # STATEMENT_AUDIT: same validation pipeline
            return SpecAuditManager(self.root, self.cfg, self.memory, ext=self).import_report(p, report, name)
        try:
            validate(report, REPORT_SCHEMA)
        except ProtocolError as exc:
            self.memory.audit_event(audit_id, "rejected", {"file": name, "reason": f"schema: {exc}"})
            return {"file": name, "audit_id": audit_id, "accepted": False, "reason": f"schema violation: {exc}"}
        row = self.memory.external_audit(report["audit_id"])
        if row is not None and row["status"] == "IMPORTED" and row["report_sha256"] == sha256_file(p) \
                and row["report_path"] == name:
            return {"file": name, "audit_id": row["audit_id"], "accepted": False, "skipped": True,
                    "reason": "already imported (same file) — nothing to do"}
        reason = None
        if row is None or row["workspace"] != str(self.ws) or (row.get("kind") or "PROOF_AUDIT") != "PROOF_AUDIT":
            reason = "unknown audit_id (no matching exported request)"
        elif p.name != f"{row['audit_id']}.report.json":
            reason = f"unexpected report file name (expected completed/{row['audit_id']}.report.json)"
        elif row["status"] == "IMPORTED":
            reason = "duplicate: this audit was already imported"
        elif row["status"] in ("SUPERSEDED", "STALE"):
            reason = f"stale: audit request is {row['status']}"
        elif report["lemma_id"] != row["lemma_id"] or report["revision"] != row["revision"]:
            reason = "mismatch: lemma_id/revision differ from the exported request"
        elif report["snapshot_hash"] != row["snapshot_hash"]:
            reason = "mismatch: snapshot_hash differs from the exported snapshot"
        if reason is None:
            try:
                self._verify_snapshot(row)
            except AuditError as exc:
                reason = f"integrity: {exc}"
        if reason is None:
            stale = self._is_stale(row)
            if stale:
                reason = f"stale: {stale}"
                self.memory.update_external_audit(row["audit_id"], status="STALE", notes=stale)
                self.memory.set_external_audit_status(row["lemma_id"], "EXTERNAL_AUDIT_STALE")
        if reason is None:
            reason = self._consistency(report)
        if reason:
            self.memory.audit_event(report["audit_id"], "rejected", {"file": name, "reason": reason})
            return {"file": name, "audit_id": report["audit_id"], "accepted": False, "reason": reason}
        findings_open = self._findings_open(report)
        self.memory.update_external_audit(
            row["audit_id"], status="IMPORTED", imported_at=_now(), report=canonical(report), report_path=name,
            report_sha256=sha256_file(p), overall_verdict=report["overall_verdict"],
            notes=("independence not confirmed by auditor"
                   if not report["independent_specification"]["written_before_reading_internal_review"] else None))
        self.memory.set_external_audit_status(
            row["lemma_id"], "EXTERNAL_AUDIT_FINDINGS_OPEN" if findings_open else "EXTERNAL_AUDIT_NO_ISSUES_FOUND")
        self.memory.audit_event(row["audit_id"], "imported", {"file": name, "verdict": report["overall_verdict"],
                                                              "findings_open": findings_open})
        if self.knowledge is not None:
            try:
                self.knowledge.index(self.memory)
            except Exception as exc:
                self.memory.audit_event(row["audit_id"], "knowledge_index_warning", str(exc))
        lemma = self.memory.get_lemma(row["lemma_id"])
        return {"file": name, "audit_id": row["audit_id"], "lemma_id": row["lemma_id"], "revision": row["revision"],
                "accepted": True, "verdict": report["overall_verdict"], "findings_open": findings_open,
                "verification_status": lemma["status"], "critical": row["critical_reason"]}

    @staticmethod
    def _consistency(report: dict) -> str | None:
        fatal = [i for sec in ("specification_issues",) for i in report["independent_specification"][sec]
                 if i["severity"] == "fatal"] + [i for i in report["proof_audit"]["issues"] if i["severity"] == "fatal"] \
            + [i for i in report["lean_audit"]["issues"] if i["severity"] == "fatal"]
        if report["overall_verdict"] == "NO_ISSUES_FOUND":
            if fatal or report["proof_audit"]["verdict"] in ("FALSE", "CIRCULAR", "GAP"):
                return "inconsistent report: NO_ISSUES_FOUND together with fatal issues or a non-VALID proof verdict"
            if any(o["severity"] == "blocking" for o in report["unresolved_obligations"]):
                return "inconsistent report: NO_ISSUES_FOUND together with blocking unresolved obligations"
        return None

    @staticmethod
    def _findings_open(report: dict) -> bool:
        return (report["overall_verdict"] != "NO_ISSUES_FOUND" or bool(report["unresolved_obligations"])
                or bool(report["proof_audit"]["issues"]) or bool(report["independent_specification"]["specification_issues"])
                or bool(report["lean_audit"]["issues"]))

    # ------------------------------------------------------------------ views
    def resolve(self, target: str) -> list[dict]:
        if AUDIT_ID_RE.match(target) or re.match(r"^HQS-L[0-9]{4,}-s[0-9]+-[0-9]{8}T[0-9]{6}Z-[0-9a-f]{6}$", target):
            row = self.memory.external_audit(target)
            return [row] if row else []
        if LEMMA_RE.match(target):
            return self.memory.external_audits(target)
        raise AuditError(f"invalid audit/lemma id {target!r}")

    def findings_text(self, row: dict) -> str:
        if not row.get("report"):
            return "(no imported report yet)"
        r = json.loads(row["report"])
        if r.get("schema_version") == "hq-statement-audit-report/1":
            from core.spec_audit import statement_findings_text
            return statement_findings_text(r)
        lines = [f"overall verdict: {r['overall_verdict']} | proof verdict: {r['proof_audit']['verdict']} | "
                 f"specification matches frozen claim: {r['independent_specification']['matches_frozen_claim']} | "
                 f"Lean statement matches: {r['lean_audit']['statement_matches_claim']}"]
        for sec, items in (("specification", r["independent_specification"]["specification_issues"]),
                           ("proof", r["proof_audit"]["issues"]), ("lean", r["lean_audit"]["issues"])):
            for i in items:
                lines.append(f"- [{i['severity']}] {sec}/{i['category']} @ {sanitize(i['location'], 200)}: "
                             f"{sanitize(i['description'], 1500)}")
        for c in r["proof_audit"]["counterexamples"]:
            lines.append(f"- counterexample: {sanitize(c, 1500)}")
        for o in r["unresolved_obligations"]:
            lines.append(f"- unresolved obligation [{o['severity']}]: {sanitize(o['description'], 1500)}")
        if r["comparison_with_internal_review"]["disagreements"]:
            lines.append("- disagreements with the internal (Claude) review: "
                         + "; ".join(sanitize(x, 400) for x in r["comparison_with_internal_review"]["disagreements"]))
        lines.append(f"limitations: {sanitize(r['limitations'], 1500)}")
        return "\n".join(lines)
