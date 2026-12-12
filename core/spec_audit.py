"""Independent statement auditing: frozen specifications, blind STATEMENT_AUDIT requests to the
external auditor, kernel-checked comparison of a candidate theorem with the independent Lean
specification, and individually recorded verification checks bound to hashes.

No new agent: DeepSeek acts as STATEMENT auditor (this module; fresh session; blind package) and,
separately, as PROOF auditor (core/external_audit.py). Lean decides; AI agreement never does.

  freeze    the informal claim of a lemma is frozen at its first proposal (before review, revision
            and Lean formalization) or by the operator: SPEC-<lemma>-v<n>-<sha12>. The content is
            never edited; a change creates a new version (explicit reason) and invalidates every
            result bound to the old one.
  request   STATEMENT_AUDIT package = frozen claim, approved definitions, approved dependency
            statements, Lean/Mathlib environment. Never: candidate Lean, proofs, Codex derivations,
            Claude reviews, earlier audit conclusions (n-gram leakage scan); proof-audit snapshots of
            the same lemma are made unreadable while the statement audit is pending.
  import    the report (JSON data) becomes a policy-scanned module HQIndependentSpecs/S_<sha12>.lean
            (definitions + one Prop; no theorems, tactics, commands or code execution).
  compare   Lean elaborates `Cand := type_of% @candidate` and `Spec := …statement`: `rfl`
            (definitional equality), Cand → Spec and Spec → Cand by FIXED automation or kernel-checked
            bridge lemmas; acceptance is read from `collectAxioms` (no sorryAx, axioms ⊆ permitted).
            Neither statement is ever modified. Successful proofs are rebuilt as a certificate module
            and replayed by leanchecker / lean4lean.
  statuses  KERNEL_VERIFIED, AXIOM_AUDITED, AI_STATEMENT_AUDITED, INDEPENDENT_SPEC_MATCHED,
            AUTOMATED_VERIFICATION_PASSED, HUMAN_REVIEW_PENDING — recorded separately, each bound to
            the frozen spec, candidate statement/proof, definitions, dependency versions, Lean/Mathlib,
            infrastructure version and audit id. FORMALLY_VERIFIED is never assigned here.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import secrets
import stat
from datetime import datetime, timezone
from pathlib import Path

from core.problem import load_problem
from core.external_audit import (DISCLAIMER, LEMMA_RE, AuditError, canonical, make_read_only, manifest_of, sanitize,
                                 sha256_file, sha256_text, writable)
from core.protocol import ProtocolError, validate

FROZEN_SPEC_VERSION = "hq-frozen-spec/1"
STATEMENT_REPORT_VERSION = "hq-statement-audit-report/1"
STATEMENT_REQUEST_VERSION = "hq-statement-audit-request/1"
STATEMENT_AUDIT_ID_PATTERN = r"^HQS-L[0-9]{4,}-s[0-9]+-[0-9]{8}T[0-9]{6}Z-[0-9a-f]{6}$"
STATEMENT_AUDIT_ID_RE = re.compile(STATEMENT_AUDIT_ID_PATTERN)
SPEC_ID_PATTERN = r"^SPEC-L[0-9]{4,}-v[0-9]+-[0-9a-f]{12}$"
MODULE_TEMPLATE_VERSION = "hq-spec-module/1"
STATEMENT_KIND, PROOF_KIND = "STATEMENT_AUDIT", "PROOF_AUDIT"
SNAP_DIR = "1_frozen_specification"
HYPOTHESIS_KINDS = {"conditional_hypothesis", "unproved_conjecture", "target_equivalent_criterion"}
LEAN_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
IDENT_RE = r"^[A-Za-z_][A-Za-z0-9_']{0,60}$"
ALLOWED_OPENS = ["HamiltonianQuantum", "Real", "Complex", "Finset", "Nat", "BigOperators", "Topology", "Filter",
                 "NNReal", "ENNReal", "ComplexConjugate", "Set"]
SPEC_NOTICE = ("Frozen research claim. It is NOT a human-approved challenge statement and NOT verified; it fixes "
               "what the candidate must establish. Changing it requires an explicit, recorded decision.")
# Fixed automation (never chosen by an agent). `{u}` unfolds only the two abbreviations and the named
# specification constant (definitional unfolding, no lemma); `done` makes a partial attempt fail so that
# `first` tries the next alternative. A failed attempt yields sorryAx, i.e. "not established".
AUTOMATION = ("exact h", "(simpa using h)", "({u}; aesop; done)", "({u}; tauto)")
TRIVIALITY = ("trivial", "(simp; done)", "({u}; tauto)")
PASS, FAIL, UNRESOLVED, PENDING = "PASS", "FAIL", "UNRESOLVED", "PENDING"
MATCH_PASS = {"MATCHED_DEFEQ", "MATCHED_EQUIV", "MATCHED_IMPLIES"}
INFRA_FILES = ("agents/verifier.py", "agents/base.py", "agents/researcher.py", "prompts/researcher.txt", "core/external_audit.py", "core/spec_audit.py",
               "core/spec_compile.py", "core/verification_engine.py", "core/proof_audit_policy.py", "core/batch_approval.py",
               "core/rag_context.py", "core/context.py", "core/external_audit_docs.py", "core/session.py",
               "core/approval.py", "core/protocol.py", "core/memory.py", "core/problem.py", "orchestrator.py", "lakefile.toml",
               "lean-toolchain", "lake-manifest.json", "verification/run_comparator_linux.sh")
INFRA_CONFIG_SECTIONS = ("lean", "external_audit", "statement_audit", "approval", "verification")

STATEMENT_FINDING_CATEGORIES = [
    "ambiguity", "ill_posed_claim", "undefined_notion", "quantifier_ambiguity", "domain_ambiguity",
    "missing_convergence_condition", "vacuous_statement", "hidden_assumption", "assumption_equivalent_to_conclusion",
    "circular_claim", "indexing_convention", "definition_mismatch", "other"]
_FINDING = {"type": "object", "additionalProperties": False, "required": ["category", "description", "location", "severity"],
            "properties": {"category": {"type": "string", "enum": STATEMENT_FINDING_CATEGORIES},
                           "description": {"type": "string", "maxLength": 6000},
                           "location": {"type": "string", "maxLength": 600},
                           "severity": {"type": "string", "enum": ["fatal", "major", "minor"]}}}
_STRS = {"type": "array", "maxItems": 60, "items": {"type": "string", "maxLength": 4000}}
STATEMENT_REPORT_SCHEMA: dict = {
    "type": "object", "additionalProperties": False,
    "required": ["schema_version", "audit_id", "lemma_id", "spec_id", "spec_sha256", "snapshot_hash", "auditor",
                 "independence", "independent_formalization", "specification_findings", "claim_is_well_posed",
                 "overall_verdict", "limitations", "disclaimer"],
    "properties": {
        "schema_version": {"type": "string", "enum": [STATEMENT_REPORT_VERSION]},
        "audit_id": {"type": "string", "pattern": STATEMENT_AUDIT_ID_PATTERN},
        "lemma_id": {"type": "string", "pattern": LEMMA_RE.pattern},
        "spec_id": {"type": "string", "pattern": SPEC_ID_PATTERN},
        "spec_sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "snapshot_hash": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "auditor": {"type": "object", "additionalProperties": False, "required": ["system", "model", "completed_at"],
                    "properties": {"system": {"type": "string", "maxLength": 200},
                                   "model": {"type": ["string", "null"], "maxLength": 200},
                                   "completed_at": {"type": "string", "maxLength": 64}}},
        "independence": {
            "type": "object", "additionalProperties": False,
            "required": ["fresh_session", "read_only_assigned_snapshot", "saw_candidate_or_proof_material",
                         "saw_previous_audit_conclusions"],
            "properties": {"fresh_session": {"type": "boolean"}, "read_only_assigned_snapshot": {"type": "boolean"},
                           "saw_candidate_or_proof_material": {"type": "boolean"},
                           "saw_previous_audit_conclusions": {"type": "boolean"}}},
        "independent_formalization": {
            "type": "object", "additionalProperties": False,
            "required": ["informal_restatement", "quantifiers_and_domains", "hypotheses", "convergence_requirements",
                         "conclusion", "lean_opens", "lean_helper_definitions", "lean_statement", "formalization_notes"],
            "properties": {
                "informal_restatement": {"type": "string", "maxLength": 12000},
                "quantifiers_and_domains": {"type": "string", "maxLength": 6000},
                "hypotheses": _STRS, "convergence_requirements": _STRS,
                "conclusion": {"type": "string", "maxLength": 6000},
                "lean_opens": {"type": "array", "maxItems": 12, "items": {"type": "string", "enum": ALLOWED_OPENS}},
                "lean_helper_definitions": {
                    "type": "array", "maxItems": 20,
                    "items": {"type": "object", "additionalProperties": False, "required": ["name", "lean"],
                              "properties": {"name": {"type": "string", "pattern": IDENT_RE},
                                             "lean": {"type": "string", "maxLength": 4000}}}},
                "lean_statement": {"type": "string", "maxLength": 8000},
                "formalization_notes": {"type": "string", "maxLength": 12000}}},
        "specification_findings": {"type": "array", "maxItems": 100, "items": _FINDING},
        "claim_is_well_posed": {"type": "string", "enum": ["yes", "no", "unclear"]},
        "overall_verdict": {"type": "string",
                            "enum": ["SPEC_FORMALIZED", "SPEC_FORMALIZED_WITH_ISSUES", "CLAIM_ILL_POSED", "INCONCLUSIVE"]},
        "limitations": {"type": "string", "maxLength": 12000},
        "disclaimer": {"type": "string", "enum": [DISCLAIMER]},
    },
}
STATEMENT_REQUEST_SCHEMA: dict = {
    "type": "object", "additionalProperties": False,
    "required": ["schema_version", "kind", "role", "audit_id", "lemma_id", "spec_id", "spec_sha256", "spec_version",
                 "title", "created_at", "critical", "critical_reason", "snapshot_dir", "snapshot_hash", "manifest_file",
                 "report_path", "report_schema", "protocol", "fresh_session_required", "must_not_read",
                 "sealed_paths", "blindness_warnings"],
    "properties": {
        "schema_version": {"type": "string", "enum": [STATEMENT_REQUEST_VERSION]},
        "kind": {"type": "string", "enum": [STATEMENT_KIND]},
        "role": {"type": "string"}, "audit_id": {"type": "string", "pattern": STATEMENT_AUDIT_ID_PATTERN},
        "lemma_id": {"type": "string", "pattern": LEMMA_RE.pattern},
        "spec_id": {"type": "string", "pattern": SPEC_ID_PATTERN},
        "spec_sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"}, "spec_version": {"type": "integer", "minimum": 1},
        "title": {"type": "string"}, "created_at": {"type": "string"}, "critical": {"type": "boolean"},
        "critical_reason": {"type": ["string", "null"]}, "snapshot_dir": {"type": "string"},
        "snapshot_hash": {"type": "string", "pattern": "^[0-9a-f]{64}$"}, "manifest_file": {"type": "string"},
        "report_path": {"type": "string"}, "report_schema": {"type": "string"}, "protocol": {"type": "string"},
        "fresh_session_required": {"type": "boolean"},
        "must_not_read": {"type": "array", "items": {"type": "string"}},
        "sealed_paths": {"type": "array", "items": {"type": "string"}},
        "blindness_warnings": {"type": "array", "items": {"type": "string"}},
        "correction": {"type": "object", "additionalProperties": False,
                       "required": ["parent_audit_id", "parent_ispec_id", "parent_source_sha256", "revision"],
                       "properties": {"parent_audit_id": {"type": "string", "pattern": STATEMENT_AUDIT_ID_PATTERN},
                                      "parent_ispec_id": {"type": "string"},
                                      "parent_source_sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
                                      "revision": {"type": "integer"}}},
    },
}
FROZEN_SPEC_FILE_SCHEMA: dict = {
    "type": "object", "additionalProperties": False,
    "required": ["schema_version", "informal_claim", "definitions", "hypotheses", "domains_and_quantifiers",
                 "convergence_requirements", "dependencies", "conclusion"],
    "properties": {
        "schema_version": {"type": "string", "enum": [FROZEN_SPEC_VERSION]},
        "lemma_id": {"type": ["string", "null"]}, "title": {"type": ["string", "null"], "maxLength": 400},
        "informal_claim": {"type": "string", "maxLength": 20000},
        "definitions": {"type": "array", "maxItems": 60,
                        "items": {"type": "object", "additionalProperties": False, "required": ["name", "meaning"],
                                  "properties": {"name": {"type": "string", "maxLength": 200},
                                                 "meaning": {"type": "string", "maxLength": 4000}}}},
        "hypotheses": {"type": "array", "maxItems": 60,
                       "items": {"type": "object", "additionalProperties": False, "required": ["text", "kind"],
                                 "properties": {"text": {"type": "string", "maxLength": 6000},
                                                "kind": {"type": "string", "maxLength": 60}}}},
        "domains_and_quantifiers": {"type": ["string", "null"], "maxLength": 6000},
        "convergence_requirements": {"type": "array", "maxItems": 40, "items": {"type": "string", "maxLength": 4000}},
        "dependencies": {"type": "array", "maxItems": 60, "items": {"type": "string", "maxLength": 2000}},
        "conclusion": {"type": ["string", "null"], "maxLength": 6000},
        "indexing_conventions": {"type": ["string", "null"], "maxLength": 4000},
    },
}
# Spec-specific policy for auditor-written Lean (on top of the agent policy of agents/verifier.py):
# a specification is definitions + one Prop TERM — no commands, tactics, comments, strings, or
# references to candidate / challenge / generated namespaces.
SPEC_RULES = [
    (re.compile(r"\b(?:theorem|lemma|example|instance|axiom|axioms|opaque|namespace|section|end|open|import|variable|"
                r"variables|universe|set_option|attribute|notation|infix|infixl|infixr|prefix|postfix|mutual|structure|"
                r"class|inductive|deriving|export|private|protected|scoped|local|macro|macro_rules|syntax|elab|"
                r"elab_rules|initialize|omit|include|alias)\b"), "command keyword (a specification is a term)"),
    (re.compile(r"#[A-Za-z_]"), "#command"),
    (re.compile(r"@\["), "attribute"),
    (re.compile(r"\bby\b"), "tactic block (specifications must be term-mode)"),
    (re.compile(r"\b(?:decide|native_decide|sorry|admit|sorryAx)\b"), "forbidden term"),
    (re.compile(r"--|/-|-/"), "comment"),
    (re.compile(r"\""), "string literal"),
    (re.compile(r"\b(?:HQChallenge|HQResearch|HQSpecBridges?|HQComparisons|HQCertificate|HQCompare|HQApproved|"
                r"HQIndependentSpecs?|Research|Approved)\b"),
     "reference to candidate / challenge / generated namespaces"),
]


class SpecError(AuditError):
    pass


def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def _norm(text) -> str:
    return " ".join(str(text or "").split())


def _shingles(text: str, n: int = 8) -> set[str]:
    toks = re.findall(r"[^\W_]+|[^\w\s]", str(text).lower())
    return {" ".join(toks[i:i + n]) for i in range(len(toks) - n + 1)}


def _strings(obj) -> str:
    """Text content of structured data. JSON keys, punctuation and single-token values (identifiers,
    hashes, enum values such as spec ids shared by every audit of a lemma) are not content."""
    if isinstance(obj, str):
        return obj if re.search(r"\s", obj.strip()) else ""
    if isinstance(obj, dict):
        return "\n".join(_strings(v) for v in obj.values())
    if isinstance(obj, (list, tuple)):
        return "\n".join(_strings(v) for v in obj)
    return ""


def _text_of(raw: str, name: str = "") -> str:
    if name.endswith(".json") or raw.lstrip().startswith(("{", "[")):
        try:
            return _strings(json.loads(raw))
        except ValueError:
            pass
    return raw


def tree_sha256(root: Path, rels: list[str]) -> str:
    h = hashlib.sha256()
    for rel in sorted(rels):
        p = root / rel
        h.update(f"{rel}\0{sha256_file(p) if p.is_file() else 'missing'}\n".encode())
    return h.hexdigest()


def statement_report_summary(report: dict, max_items: int = 6) -> str:
    f = report["independent_formalization"]
    lines = [f"Independent STATEMENT audit (AI, not approval) of {report['lemma_id']} spec {report['spec_id']}: "
             f"{report['overall_verdict']}, claim well-posed: {report['claim_is_well_posed']}",
             f"- independent restatement: {sanitize(f['informal_restatement'], 600)}"]
    order = {"fatal": 0, "major": 1, "minor": 2}
    for i in sorted(report["specification_findings"], key=lambda x: order.get(x["severity"], 3))[:max_items]:
        lines.append(f"- [{i['severity']}] spec/{i['category']}: {sanitize(i['description'], 400)}")
    return "\n".join(lines)


def statement_findings_text(report: dict) -> str:
    f = report["independent_formalization"]
    lines = [f"STATEMENT AUDIT verdict: {report['overall_verdict']} | claim well-posed: {report['claim_is_well_posed']}",
             f"independent restatement: {sanitize(f['informal_restatement'], 2000)}",
             f"quantifiers/domains: {sanitize(f['quantifiers_and_domains'], 1500)}",
             f"conclusion: {sanitize(f['conclusion'], 1500)}",
             "independent Lean statement:", sanitize(f["lean_statement"], 4000)]
    for i in report["specification_findings"]:
        lines.append(f"- [{i['severity']}] {i['category']} @ {sanitize(i['location'], 200)}: {sanitize(i['description'], 1500)}")
    lines.append(f"limitations: {sanitize(report['limitations'], 1500)}")
    return "\n".join(lines)


def scan_formalization(f: dict, approved_names: set[str] = frozenset()) -> list[str]:
    """Spec policy for the auditor-written Lean pieces (data). Empty list = acceptable."""
    issues = []

    def rules(text: str, where: str) -> None:
        for pat, kind in SPEC_RULES:
            m = pat.search(text)
            if m:
                issues.append(f"{where}: {kind} ({m.group(0)!r})")

    stmt = f.get("lean_statement") or ""
    if not stmt.strip():
        issues.append("lean_statement is empty")
    rules(stmt, "lean_statement")
    seen = set()
    for h in f.get("lean_helper_definitions", []):
        name, lean = h["name"], h["lean"]
        if name in seen:
            issues.append(f"helper {name}: defined twice")
        seen.add(name)
        if name in approved_names or name == "statement":
            issues.append(f"helper {name}: shadows an approved definition (or the reserved name `statement`)")
        m = re.match(rf"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+{re.escape(name)}(?![A-Za-z0-9_'])", lean)
        if not m:
            issues.append(f"helper {name}: must start with `def {name}` or `abbrev {name}`")
            continue
        rest = lean[m.end():]
        if re.search(r"\b(?:def|abbrev|noncomputable)\b", rest):
            issues.append(f"helper {name}: exactly one definition per entry")
        if ":=" not in rest and "|" not in rest:
            issues.append(f"helper {name}: no body")
        rules(rest, f"helper {name}")
    return issues


class InfraGuard:
    """Hash of the verification infrastructure and of the approved specification files.

    Results are bound to the infrastructure version they were produced under; a change must be
    recorded with an explicit reason (`--authorize-infra-change`), which invalidates the results
    of every other version. A *signed* authorization (core/approval.py) is required for promotion
    to FORMALLY_VERIFIED; an unsigned operator record only enables automated checks."""

    def __init__(self, root: Path, cfg: dict, memory):
        self.root, self.cfg, self.memory = Path(root), cfg, memory

    def _challenge_base(self) -> str | None:
        p = self.root / self.cfg["lean"]["challenge_file"]
        if not p.is_file():
            return None
        from core.approval import split_challenge          # generated regions are validated separately
        return split_challenge(p.read_text(encoding="utf-8"))[0]

    def spec_files(self) -> dict:
        lean = self.cfg["lean"]
        out = {"HamiltonianQuantum/Definitions.lean": None, lean["challenge_file"] + "#base": None,
               lean.get("final_target_challenge", "verification/HQFinalTarget.lean"): None}
        for rel in out:
            if rel.endswith("#base"):
                base = self._challenge_base()
                out[rel] = sha256_text(base) if base is not None else None
            else:
                p = self.root / rel
                out[rel] = sha256_file(p) if p.is_file() else None
        return out

    def config_sections(self) -> dict:
        p = self.root / "config.json"            # on-disk configuration (never the in-memory, possibly patched copy)
        try:
            data = json.loads(p.read_text(encoding="utf-8")) if p.is_file() else {}
        except ValueError:
            data = {"<unparseable config.json>": sha256_file(p)}
        return {k: data.get(k) for k in INFRA_CONFIG_SECTIONS}

    def config_sha(self) -> str:
        return sha256_text(canonical(self.config_sections()))

    def current(self) -> dict:
        files = {rel: (sha256_file(self.root / rel) if (self.root / rel).is_file() else None) for rel in INFRA_FILES}
        # the problem pack shapes every agent prompt and the critical/final classification
        for f in load_problem(self.root, self.cfg).files():
            files[f"problem/{f.name}"] = sha256_file(f)
        cfg_sha = self.config_sha()
        specs = self.spec_files()
        iv = "INFRA-" + sha256_text(canonical({"files": files, "config": cfg_sha}))[:16]
        sv = "SPECS-" + sha256_text(canonical(specs))[:16]
        return {"infra_version": iv, "specs_version": sv, "files": files, "config_sha256": cfg_sha, "specs": specs}

    def changed_files(self, cur: dict, row: dict | None) -> list[str]:
        if not row:
            return sorted(k for k, v in {**cur["files"], **cur["specs"]}.items())
        old = json.loads(row["files"])
        now = {**cur["files"], **cur["specs"], "config.json[sections]": cur["config_sha256"]}
        return sorted(k for k in set(old) | set(now) if old.get(k) != now.get(k))

    def files_snapshot(self, cur: dict) -> dict:
        return {**cur["files"], **cur["specs"], "config.json[sections]": cur["config_sha256"]}

    def status(self, cur: dict | None = None) -> dict:
        cur = cur or self.current()
        row = self.memory.latest_infra_version()
        ok = bool(row and row["infra_version"] == cur["infra_version"] and row["specs_version"] == cur["specs_version"])
        return {"authorized": ok, "current": cur, "latest": row, "signed": bool(ok and row["signed"]),
                "changed": [] if ok else self.changed_files(cur, row)}

    def require(self) -> dict:
        st = self.status()
        if st["authorized"]:
            return st
        if st["latest"] is None:
            raise SpecError("verification infrastructure has no recorded baseline. Review agents/verifier.py, "
                            "core/*.py, lakefile/toolchain and config, then run --authorize-infra-change REASON")
        raise SpecError("verification infrastructure or approved specification files changed since the last "
                        f"authorization ({st['latest']['infra_version']}): {st['changed'][:12]} — review the change and "
                        "run --authorize-infra-change REASON")

    def record(self, reason: str, signed: bool = False, decision_id: str | None = None) -> dict:
        if not reason or len(reason.strip()) < 8:
            raise SpecError("an infrastructure authorization needs an explicit reason (≥ 8 characters)")
        cur = self.current()
        prev = self.memory.latest_infra_version()
        changed = self.changed_files(cur, prev)
        if prev and not changed and (bool(prev["signed"]) or not signed):
            return {"recorded": False, "version": cur["infra_version"], "changed": [], "invalidated": 0}
        self.memory.add_infra_version(cur["infra_version"], cur["specs_version"], self.files_snapshot(cur),
                                      reason.strip(), signed, decision_id)
        n = self.memory.invalidate_records(f"verification infrastructure changed to {cur['infra_version']} "
                                           f"(authorized: {reason.strip()[:200]})", infra_version_not=cur["infra_version"])
        self.memory.spec_event(None, None, "infra_authorized", {"version": cur["infra_version"], "specs": cur["specs_version"],
                                                               "changed": changed, "signed": signed, "reason": reason})
        return {"recorded": True, "version": cur["infra_version"], "specs": cur["specs_version"], "changed": changed,
                "invalidated": n, "signed": signed}


class SpecAuditManager:
    def __init__(self, root: Path, cfg: dict, memory, ext=None, verifier=None):
        self.root = Path(root).resolve()
        self.cfg = cfg
        self.scfg = cfg.get("statement_audit", {})
        self.memory = memory
        self._ext = ext
        self._verifier = verifier
        self.infra = InfraGuard(self.root, cfg, memory)

    # ------------------------------------------------------------------ wiring
    @property
    def ext(self):
        if self._ext is None:
            from core.external_audit import ExternalAuditManager
            self._ext = ExternalAuditManager(self.root, self.cfg, self.memory)
        return self._ext

    @property
    def verifier(self):
        if self._verifier is None:
            from agents.verifier import LeanVerifier
            self._verifier = LeanVerifier(self.root, self.cfg["lean"])
        return self._verifier

    def _dir(self, key: str, default: str) -> Path:
        return self.root / self.scfg.get(key, default)

    def module_of(self, path: Path) -> str:
        return ".".join(path.resolve().relative_to(self.root).with_suffix("").parts)

    def definitions_path(self) -> Path:
        return self.root / "HamiltonianQuantum" / "Definitions.lean"

    def approved_definition_names(self) -> set[str]:
        p = self.definitions_path()
        if not p.is_file():
            return set()
        from agents.verifier import strip_comments
        return set(re.findall(r"^\s*(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z_][\w']*)",
                              strip_comments(p.read_text(encoding="utf-8")), re.M))

    # ------------------------------------------------------------------ classification
    def critical(self, lemma: dict) -> str | None:
        rev = self.memory.latest_revision(lemma["id"])
        return self.ext._critical(lemma, rev["proposal"] if rev else {})

    def significance(self, lemma: dict) -> str | None:
        if self.critical(lemma):
            return "critical result"
        cls = lemma.get("classification")
        if (cls in self.scfg.get("significant_classifications", ["new_lemma", "conditional_result"])
                and lemma["status"] in self.scfg.get("eligible_statuses",
                                                     ["INFORMALLY_PROVED", "FORMALIZATION_PENDING", "FORMALLY_VERIFIED"])):
            return f"{cls}, {lemma['status']}"
        return None

    # ------------------------------------------------------------------ frozen specifications
    def _from_claim(self, statement: str, assumptions: list, title: str | None, depends_on: list,
                    indexing: str | None = None) -> dict:
        return {"title": title, "informal_claim": statement,
                "hypotheses": [{"text": a["text"], "kind": a["kind"]} for a in assumptions or []
                               if a.get("kind") in HYPOTHESIS_KINDS],
                "dependencies": [str(d) for d in depends_on or []], "indexing_conventions": indexing}

    def resolve_source(self, lid: str, spec_file: str | None = None) -> tuple[dict, dict]:
        if spec_file:
            p = Path(spec_file).expanduser()
            p = p if p.is_absolute() else (Path.cwd() / p if (Path.cwd() / p).exists() else self.root / p)
            if p.is_symlink() or not p.is_file():
                raise SpecError(f"specification file {spec_file} not found (or a symbolic link)")
            data = json.loads(p.read_text(encoding="utf-8"))
            if data.get("schema_version") == FROZEN_SPEC_VERSION:
                try:
                    validate(data, FROZEN_SPEC_FILE_SCHEMA)
                except ProtocolError as exc:
                    raise SpecError(f"specification file: {exc}") from exc
                fields = dict(data)
            elif isinstance(data.get("statement"), str):
                fields = self._from_claim(data["statement"], data.get("assumptions", []), data.get("title"),
                                          data.get("depends_on", []), data.get("indexing"))
            else:
                raise SpecError("specification file must be hq-frozen-spec/1 or a package `original_<lemma>.json`")
            return fields, {"kind": "operator_file", "path": str(p), "sha256": sha256_file(p)}
        pkg = self.root / self.cfg.get("external_audit", {}).get("package_dir", "audits") / lid / "specification"
        orig = pkg / f"original_{lid}.json"
        if orig.is_file() and not orig.is_symlink():
            sums = pkg / "SHA256.json"
            if sums.is_file():
                expected = json.loads(sums.read_text(encoding="utf-8")).get(f"specification/{orig.name}")
                if expected and expected != sha256_file(orig):
                    raise SpecError(f"{orig.relative_to(self.root)} does not match its recorded SHA-256 "
                                    "(specification/SHA256.json): refusing to freeze a modified original claim")
            data = json.loads(orig.read_text(encoding="utf-8"))
            fields = self._from_claim(data["statement"], data.get("assumptions", []), data.get("title"),
                                      data.get("depends_on", []), data.get("indexing"))
            return fields, {"kind": "package_original", "path": str(orig.relative_to(self.root)),
                            "sha256": sha256_file(orig), "source": data.get("source")}
        first = self.memory._one("SELECT * FROM lemma_revisions WHERE lemma_id=? ORDER BY revision LIMIT 1", (lid,))
        if not first:
            raise SpecError(f"{lid} has no recorded proposal to freeze")
        p = json.loads(first["proposal"])
        return (self._from_claim(p["statement"], p.get("assumptions", []), p.get("title"), p.get("depends_on", [])),
                {"kind": "first_revision", "revision": first["revision"]})

    def _content(self, lid: str, lemma: dict, fields: dict) -> dict:
        ob = self.memory.get_obligation(lemma.get("obligation_id") or "")
        defs = self.definitions_path()
        content = {
            "schema_version": FROZEN_SPEC_VERSION, "lemma_id": lid, "title": fields.get("title") or lemma["title"],
            "informal_claim": fields["informal_claim"].strip(),
            "definitions": fields.get("definitions") or [],
            "hypotheses": fields.get("hypotheses") or [],
            "domains_and_quantifiers": fields.get("domains_and_quantifiers") or None,
            "convergence_requirements": fields.get("convergence_requirements") or [],
            "dependencies": fields.get("dependencies") or [],
            "conclusion": fields.get("conclusion") or None,
            "indexing_conventions": fields.get("indexing_conventions") or None,
            "obligation": {"id": ob["id"], "title": ob["title"], "statement": ob["statement"]} if ob else None,
            "approved_definitions": {"file": "HamiltonianQuantum/Definitions.lean",
                                     "sha256": sha256_file(defs) if defs.is_file() else None},
            "notice": SPEC_NOTICE}
        content["unspecified_fields"] = sorted(k for k in ("definitions", "domains_and_quantifiers",
                                                           "convergence_requirements", "conclusion") if not content[k])
        return content

    @staticmethod
    def _lemma_refs(deps: list[str]) -> set[str]:
        return {m.group(0) for d in deps for m in re.finditer(r"\bL[0-9]{4,}\b", d)}

    def _check_cycles(self, lid: str, deps: list[str]) -> None:
        graph = {s["lemma_id"]: self._lemma_refs(json.loads(s["content"])["dependencies"])
                 for s in self.memory._all("SELECT lemma_id, content FROM frozen_specs WHERE status='ACTIVE'")}
        graph[lid] = self._lemma_refs(deps)
        if lid in graph[lid]:
            raise SpecError(f"circular dependency: the frozen specification of {lid} depends on {lid} itself")
        stack, seen = [(d, [lid, d]) for d in graph[lid]], set()
        while stack:
            node, path = stack.pop()
            if node == lid:
                raise SpecError("circular dependency between frozen specifications: " + " → ".join(path))
            if node in seen:
                continue
            seen.add(node)
            stack.extend((n, path + [n]) for n in graph.get(node, ()))

    def freeze(self, lid: str, spec_file: str | None = None, reason: str | None = None, auto: bool = False) -> dict:
        if not LEMMA_RE.match(lid):
            raise SpecError(f"invalid lemma id {lid!r}")
        lemma = self.memory.get_lemma(lid)
        if not lemma:
            raise SpecError(f"unknown lemma {lid}")
        fields, origin = self.resolve_source(lid, spec_file)
        if not _norm(fields.get("informal_claim")):
            raise SpecError("the informal claim is empty")
        content = self._content(lid, lemma, fields)
        sha = sha256_text(canonical(content))
        active = self.memory.active_spec(lid)
        if active and active["sha256"] == sha:
            return {"changed": False, "spec": active, "previous": None, "invalidated": 0}
        if active:
            if auto:
                raise SpecError(f"{lid} already has a frozen specification; it is never changed automatically")
            if not reason or len(reason.strip()) < 10:
                raise SpecError(f"{lid} already has frozen specification {active['spec_id']}. Changing a frozen claim "
                                "is a recorded decision: give --reason (≥ 10 characters) and expect every result "
                                "bound to the old specification to be invalidated. Agents must never do this to "
                                "make a check pass.")
        self._check_cycles(lid, content["dependencies"])
        version = (self.memory._one("SELECT MAX(version) AS v FROM frozen_specs WHERE lemma_id=?", (lid,))["v"] or 0) + 1
        spec_id = f"SPEC-{lid}-v{version}-{sha[:12]}"
        critical = self.critical(lemma)
        row = {"spec_id": spec_id, "lemma_id": lid, "version": version, "content": canonical(content), "sha256": sha,
               "status": "ACTIVE", "origin": canonical(origin), "supersedes": active["spec_id"] if active else None,
               "reason": (reason or ("automatic freeze at the first proposal" if auto else "initial freeze")).strip(),
               "critical": int(bool(critical)), "critical_reason": critical, "created_at": _now()}
        invalidated = 0
        if active:
            self.memory.supersede_spec(active["spec_id"])
        self.memory.add_frozen_spec(row)
        if active:
            invalidated = self.memory.invalidate_records(
                f"frozen specification changed ({active['spec_id']} → {spec_id}): {reason.strip()[:300]}",
                lemma_id=lid, spec_id=active["spec_id"])
            for ispec in self.memory.independent_specs(lid):
                if ispec["status"] == "ACTIVE" and ispec["spec_id"] == active["spec_id"]:
                    self.memory.set_independent_spec_status(ispec["ispec_id"], "STALE", f"specification replaced by {spec_id}")
            for a in self.memory.external_audits(lid):
                if a.get("kind") == STATEMENT_KIND and a["status"] == "PENDING":
                    self.memory.update_external_audit(a["audit_id"], status="SUPERSEDED", notes=f"spec replaced by {spec_id}")
                    self.memory.audit_event(a["audit_id"], "superseded", f"frozen specification replaced by {spec_id}")
            self.unseal_proof_snapshots(lid)
        self.memory.spec_event(lid, spec_id, "refrozen" if active else "frozen",
                               {"origin": origin, "reason": row["reason"], "previous": active["spec_id"] if active else None,
                                "invalidated_records": invalidated})
        return {"changed": True, "spec": row, "previous": active, "invalidated": invalidated}

    def drift(self, proposal: dict, active: dict) -> list[str]:
        c = json.loads(active["content"])
        out = []
        if _norm(proposal.get("statement")) != _norm(c["informal_claim"]):
            out.append("statement differs from the frozen informal claim")
        hyps = sorted(_norm(a["text"]) for a in proposal.get("assumptions", []) if a.get("kind") in HYPOTHESIS_KINDS)
        if hyps != sorted(_norm(h["text"]) for h in c["hypotheses"]):
            out.append("hypotheses differ from the frozen hypotheses")
        return out

    def on_revision(self, lid: str, rev: int, proposal: dict) -> dict:
        """Research-loop hook after every recorded proposal/revision: freeze the claim if the lemma has
        no specification yet (first proposal: before review, revision and Lean formalization); otherwise
        record drift. The frozen claim is never changed here."""
        active = self.memory.active_spec(lid)
        if active is None:
            res = self.freeze(lid, auto=True)
            return {"action": "frozen", "spec_id": res["spec"]["spec_id"], "origin": json.loads(res["spec"]["origin"])}
        d = self.drift(proposal, active)
        if d:
            self.memory.spec_event(lid, active["spec_id"], "statement_drift", {"revision": rev, "differences": d})
            return {"action": "drift", "spec_id": active["spec_id"], "differences": d}
        return {"action": "unchanged", "spec_id": active["spec_id"]}

    # ------------------------------------------------------------------ environment / bindings
    def environment(self) -> dict:
        lean = self.cfg["lean"]
        defs = self.definitions_path()
        return {"lean_toolchain": lean["toolchain"], "mathlib_rev": lean.get("mathlib_rev"),
                "mathlib_commit": lean.get("mathlib_commit"),
                "definitions_sha256": sha256_file(defs) if defs.is_file() else None,
                "module_template": MODULE_TEMPLATE_VERSION, "permitted_axioms": list(lean["permitted_axioms"])}

    def environment_sha(self) -> str:
        return sha256_text(canonical(self.environment()))

    def trusted_library_files(self) -> list[str]:
        lib = self.cfg["lean"]["trusted_library"]
        files = [f"{lib}.lean"] + [p.relative_to(self.root).as_posix() for p in sorted((self.root / lib).rglob("*.lean"))]
        files += [f"{m}.lean" for m in self.cfg["lean"].get("legacy_libraries", [])]
        return files

    def bridge_path(self, lid: str) -> Path:
        return self._dir("bridge_dir", "HQSpecBridges") / f"{lid}.lean"

    def dependency_versions(self, ispec: dict | None = None, lid: str | None = None) -> dict:
        out = {}
        for rel in ("lean-toolchain", "lake-manifest.json"):
            p = self.root / rel
            out[rel] = sha256_file(p) if p.is_file() else None
        out["trusted_library"] = tree_sha256(self.root, self.trusted_library_files())
        if ispec:
            p = self.root / ispec["module_path"]
            out["independent_spec_module"] = sha256_file(p) if p.is_file() else None
        if lid:
            b = self.bridge_path(lid)
            out["bridge_module"] = sha256_file(b) if b.is_file() else None
        return out

    def candidate_path(self, lemma: dict) -> Path | None:
        return self.ext._lean_path(lemma)

    def bindings(self, lid: str, *, spec: dict | None = None, candidate: str | None = None,
                 candidate_type: str | None = None, ispec: dict | None = None, audit_id: str | None = None,
                 with_candidate: bool = True) -> dict:
        lemma = self.memory.get_lemma(lid) or {}
        cpath = self.candidate_path(lemma) if with_candidate else None
        defs = self.definitions_path()
        lean = self.cfg["lean"]
        return {"spec_id": spec["spec_id"] if spec else None, "spec_sha256": spec["sha256"] if spec else None,
                "candidate": candidate,
                "candidate_statement_sha256": sha256_text(candidate_type) if candidate_type else None,
                "proof_source_sha256": sha256_file(cpath) if cpath else None,
                "definitions_sha256": sha256_file(defs) if defs.is_file() else None,
                "dependency_versions": canonical(self.dependency_versions(ispec, lid if with_candidate else None)),
                "lean_version": lean["toolchain"], "mathlib_commit": lean.get("mathlib_commit"),
                "infra_version": self.infra.current()["infra_version"],
                "audit_id": audit_id or (ispec["audit_id"] if ispec else None),
                "ispec_id": ispec["ispec_id"] if ispec else None}

    def record(self, lid: str, check: str, result: str, detail, binding: dict) -> int:
        return self.memory.add_verification_record(dict(binding, lemma_id=lid, check_name=check, result=result,
                                                        detail=detail if isinstance(detail, str) else canonical(detail)))

    def binding_problems(self, rec: dict, cur_infra: dict | None = None) -> list[str]:
        probs = []
        if rec.get("invalidated_at"):
            probs.append(f"invalidated: {rec.get('invalidation_reason')}")
        lid = rec["lemma_id"]
        lemma = self.memory.get_lemma(lid) or {}
        if rec.get("spec_id"):
            a = self.memory.active_spec(lid)
            if not a or a["spec_id"] != rec["spec_id"] or a["sha256"] != rec["spec_sha256"]:
                probs.append("frozen specification changed")
        if rec.get("proof_source_sha256"):
            p = self.candidate_path(lemma)
            if not p or sha256_file(p) != rec["proof_source_sha256"]:
                probs.append("candidate proof source changed")
        if rec.get("definitions_sha256"):
            d = self.definitions_path()
            if not d.is_file() or sha256_file(d) != rec["definitions_sha256"]:
                probs.append("approved definitions (Definitions.lean) changed")
        if rec.get("dependency_versions"):
            then = json.loads(rec["dependency_versions"])
            ispec = (self.memory._one("SELECT * FROM independent_specs WHERE ispec_id=?", (rec["ispec_id"],))
                     if rec.get("ispec_id") else None)
            now = self.dependency_versions(ispec, lid if "bridge_module" in then else None)
            changed = [k for k in then if now.get(k) != then[k]]
            if changed:
                probs.append(f"dependency versions changed: {changed}")
        lean = self.cfg["lean"]
        if rec.get("lean_version") and rec["lean_version"] != lean["toolchain"]:
            probs.append("Lean version changed")
        if rec.get("mathlib_commit") and rec["mathlib_commit"] != lean.get("mathlib_commit"):
            probs.append("Mathlib version changed")
        if rec.get("infra_version"):
            st = self.infra.status(cur_infra)
            if rec["infra_version"] != st["current"]["infra_version"]:
                probs.append("verification infrastructure changed")
            elif not st["authorized"]:
                probs.append("verification infrastructure not authorized")
        if rec.get("ispec_id"):
            row = self.memory._one("SELECT status FROM independent_specs WHERE ispec_id=?", (rec["ispec_id"],))
            if not row or row["status"] != "ACTIVE":
                probs.append("independent specification no longer active")
        if rec.get('check_name')=='AUTOMATED_VERIFICATION_PASSED':
            try:
                detail=json.loads(rec['detail'])
                if detail.get('certificate_id',0)>0:
                    from core.verification_engine import VerificationEngine
                    diagnostic=VerificationEngine(self.root,self.cfg,self.memory,verifier=self.verifier).certificate_diagnostic(rec['lemma_id'])
                    if diagnostic!='TECHNICAL_CHECKS_PASSED':probs.append(diagnostic)
            except (ValueError,OSError):probs.append('TECHNICAL_CERTIFICATE_STALE: certificate cannot be validated')
        return probs

    def status_of(self, lid: str) -> dict:
        lemma = self.memory.get_lemma(lid)
        if not lemma:
            raise SpecError(f"unknown lemma {lid}")
        cur = self.infra.current()
        latest: dict[str, dict] = {}
        for r in self.memory.verification_records(lid):
            latest[r["check_name"]] = r
        checks = {}
        for name, r in latest.items():
            probs = self.binding_problems(r, cur)
            try:
                detail = json.loads(r["detail"])
            except ValueError:
                detail = r["detail"]
            checks[name] = {"result": r["result"], "valid": not probs, "problems": probs, "detail": detail,
                            "created_at": r["created_at"], "id": r["id"], "candidate": r["candidate"], "record": r}
        auto = checks.get("AUTOMATED_VERIFICATION_PASSED")
        drift = [e for e in self.memory.spec_events(lid, 20) if e["event"] == "statement_drift"]
        return {"lemma": lemma, "spec": self.memory.active_spec(lid), "ispec": self.active_ispec(lid), "checks": checks,
                "automated_passed": bool(auto and auto["result"] == PASS and auto["valid"]),
                "critical": self.critical(lemma), "drift": drift[:1], "infra": self.infra.status(cur)}

    # ------------------------------------------------------------------ independent specs (reuse)
    def active_ispec(self, lid: str) -> dict | None:
        spec = self.memory.active_spec(lid)
        if not spec:
            return None
        env = self.environment_sha()
        rows = [r for r in self.memory.independent_specs(lid)
                if r["status"] == "ACTIVE" and r["spec_sha256"] == spec["sha256"] and r["environment_sha256"] == env
                and self.compilation_status(r)["result"] == "PASSED"]
        return rows[-1] if rows else None

    def compilation_bindings(self, isp: dict) -> dict:
        from core.spec_compile import runtime_libraries
        report = self.memory.external_audit(isp['audit_id'])
        path = self.root / isp['module_path']
        from agents.verifier import _toolchain_bin
        binary=_toolchain_bin(self.cfg['lean']['toolchain'].split(':')[-1])/'lean'
        report_path=Path(report['workspace'])/report['report_path']
        deps={rel:sha256_file(self.root/rel) if (self.root/rel).is_file() else None
              for rel in ('lean-toolchain','lake-manifest.json','HamiltonianQuantum/Definitions.lean')}
        return {'source_sha256': sha256_file(path) if path.is_file() else None,
                'registered_source_sha256': isp['module_sha256'], 'ispec_id': isp['ispec_id'],
                'spec_sha256': isp['spec_sha256'], 'environment_sha256': self.environment_sha(),
                'dependencies': deps, 'runtime_libraries':runtime_libraries(self.root,self.cfg),
                'report_sha256': report['report_sha256'],
                'actual_report_sha256':sha256_file(report_path) if report_path.is_file() else None,
                'compiler_sha256':sha256_file(binary) if binary.is_file() else None,
                'compile_config':self.scfg,
                'infra_version': self.infra.current()['infra_version'],
                'lean': self.cfg['lean']['toolchain'], 'mathlib': self.cfg['lean'].get('mathlib_commit')}

    def compilation_status(self, isp: dict) -> dict:
        rows = self.memory.spec_compilations(isp['ispec_id'])
        if not rows:
            return {'result': 'NOT_RUN'}
        row = rows[-1]
        return dict(row, result=row['result'] if json.loads(row['bindings']) == self.compilation_bindings(isp) else 'STALE')

    def compile_spec(self, lid: str, ispec_id: str | None = None) -> dict:
        """Non-promoting diagnostic gate; allowed before candidate/infra signature exists."""
        from core.spec_compile import IsolatedSpecCompiler
        rows = [r for r in self.memory.independent_specs(lid) if not ispec_id or r['ispec_id'] == ispec_id]
        if not rows:
            raise SpecError(f'{lid}: no imported independent specification')
        isp = rows[-1]
        sp = self.memory.active_spec(lid)
        if not sp or sp['sha256'] != isp['spec_sha256'] or self._stale(self.memory.external_audit(isp['audit_id'])):
            raise SpecError('independent specification belongs to a stale claim/revision/environment')
        self.ext._verify_snapshot(self.memory.external_audit(isp['audit_id']))
        bind = self.compilation_bindings(isp)
        if bind['source_sha256'] != isp['module_sha256']:
            result = {'result':'FAILED','diagnostics':'Independent source hash changed','elaboration':'NOT_RUN','compilation':'NOT_RUN'}
        else:
            source = (self.root/isp['module_path']).read_text()
            policy = self.lean_scan(source, 'independent-spec.lean')
            result = ({'result':'FAILED','diagnostics':'Independent source policy rejected','elaboration':'NOT_RUN','compilation':'NOT_RUN'}
                      if policy else IsolatedSpecCompiler(self.root,self.cfg).run(source))
        if bind != self.compilation_bindings(isp):
            result = dict(result,result='STALE',diagnostics='Inputs changed during compilation')
        result.update(audit_import='PASSED',audit_integrity='PASSED',
                      policy_scan='FAILED' if bind['source_sha256']!=isp['module_sha256'] or ('policy' in locals() and policy) else 'PASSED',
                      specification_comparison='NOT_RUN')
        cid = self.memory.add_spec_compilation(isp['ispec_id'],result['result'],bind,result)
        for source,target,kind in [(lid,isp['ispec_id'],'independent_spec'),(isp['ispec_id'],isp['spec_id'],'frozen_claim'),
                                   (isp['ispec_id'],isp['audit_id'],'statement_audit'),(isp['ispec_id'],f'spec_compilation:{cid}','compilation')]:
            self.memory._exec('INSERT OR IGNORE INTO dependency_edges VALUES (?,?,?)',(source,target,kind))
        ok = result['result'] == 'PASSED'
        self.memory.set_independent_spec_status(isp['ispec_id'], 'ACTIVE' if ok else 'INVALID',
                                                'compiled independently; comparison pending' if ok else 'CORRECTION_REQUIRED: '+result['result'])
        self.memory.invalidate_records('independent specification compilation updated; comparison must be current',lemma_id=lid)
        if ok:
            for old in self.memory.independent_specs(lid):
                if old['ispec_id'] != isp['ispec_id']:
                    self.memory.set_independent_spec_status(old['ispec_id'],'STALE',f"superseded by compiled {isp['ispec_id']}")
            self.revalidate_statement_audit(lid,sp,isp)
        self.memory.audit_event(isp['audit_id'],'INDEPENDENT_SPEC_COMPILED' if ok else 'INDEPENDENT_SPEC_COMPILATION_FAILED',
                                {'ispec_id':isp['ispec_id'],'compilation_id':cid,'result':result['result']})
        return dict(result,ispec_id=isp['ispec_id'],compilation_id=cid,bindings=bind)

    def eligible(self) -> list[dict]:
        out = []
        for l in self.memory.lemmas():
            if not LEMMA_RE.match(l["id"]):
                continue
            spec = self.memory.active_spec(l["id"])
            if not spec or not self.significance(l) or self.active_ispec(l["id"]):
                continue
            if any(a.get("kind") == STATEMENT_KIND and a["status"] in ("PENDING",) and a.get("spec_sha256") == spec["sha256"]
                   for a in self.memory.external_audits(l["id"])):
                continue
            out.append(dict(l, spec_id=spec["spec_id"], critical_reason=self.critical(l)))
        return sorted(out, key=lambda l: (0 if l["critical_reason"] else 1, l["id"]))

    # ------------------------------------------------------------------ STATEMENT_AUDIT export
    def _candidate_names(self, lid: str, lemma: dict) -> set[str]:
        from agents.verifier import declared_theorems
        names = set(json.loads(lemma.get("lean_theorems") or "[]"))
        for r in self.memory._all("SELECT proposal FROM lemma_revisions WHERE lemma_id=?", (lid,)):
            names |= set((json.loads(r["proposal"]).get("lean") or {}).get("theorem_names", []))
        p = self.candidate_path(lemma)
        if p:
            names |= set(declared_theorems(p.read_text(encoding="utf-8")))
        ns = self.cfg["lean"].get("research_namespace", "HamiltonianQuantum.Research")
        return {n for n in names if n.startswith(ns + ".") and len(n) > len(ns) + 3}

    def _materials(self, lid: str, lemma: dict) -> tuple[list[str], list[str]]:
        """(candidate-only material, claim material) for the leakage scan."""
        cand, claim = [], [lemma.get("title") or "", lemma.get("statement") or ""]
        for r in self.memory._all("SELECT proposal FROM lemma_revisions WHERE lemma_id=? ORDER BY revision", (lid,)):
            p = json.loads(r["proposal"])
            claim += [p.get("title") or "", p.get("statement") or "",
                      " ".join(a.get("text", "") for a in p.get("assumptions", []))]
            cand += [p.get("proof") or "", (p.get("lean") or {}).get("code") or "", p.get("numerical_evidence") or "",
                     p.get("obstruction") or "", p.get("response_to_objections") or ""]
        # (the frozen specifications themselves are what is being checked: they are not claim material)
        ob = self.memory.get_obligation(lemma.get("obligation_id") or "")
        if ob:
            claim.append(ob["statement"])
        p = self.candidate_path(lemma)
        if p:
            cand.append(p.read_text(encoding="utf-8"))
        cand += [_strings(r["review"]) for r in self.memory.reviews(lid)]
        cand += [_text_of(a["report"]) for a in self.memory.external_audits(lid) if a.get("report")]
        pkg = self.root / self.cfg.get("external_audit", {}).get("package_dir", "audits") / lid
        limit = int(self.cfg.get("external_audit", {}).get("max_package_file_bytes", 1_000_000))
        for sub, bucket in (("candidate", cand), ("review", cand), ("lean-source", cand), ("provenance", cand),
                            ("specification", claim)):
            d = pkg / sub
            if d.is_dir() and not d.is_symlink():
                for f in sorted(d.rglob("*")):
                    if f.is_file() and not f.is_symlink() and f.suffix in (".txt", ".json", ".lean", ".md", ".py") \
                            and f.stat().st_size <= limit:
                        bucket.append(_text_of(f.read_text(encoding="utf-8", errors="replace"), f.name))
        return cand, claim

    def leak_problems(self, lid: str, lemma: dict, files: dict[str, str], approved: list[str]) -> list[str]:
        n = int(self.scfg.get("leak_ngram", 8))
        cand, claim = self._materials(lid, lemma)
        leak: set[str] = set()
        for t in cand:
            leak |= _shingles(t, n)
        for t in claim + approved:
            leak -= _shingles(_text_of(t), n)
        names = self._candidate_names(lid, lemma)
        problems = []
        for rel, raw in files.items():
            text = _text_of(raw, rel)
            hits = sorted(_shingles(text, n) & leak)
            if hits:
                problems.append(f"{rel}: contains candidate/proof/review/audit material (e.g. “{hits[0][:90]}”)")
            for name in sorted(names):
                if name in text:
                    problems.append(f"{rel}: names the candidate theorem {name}")
        return problems

    def _dependencies(self, content: dict, exclude: set[str]) -> list[dict]:
        out = []
        for ref in content["dependencies"]:
            name = ref.strip()
            if name in exclude:
                out.append({"reference": name, "kind": "omitted (candidate material)"})
            elif LEMMA_RE.fullmatch(name):
                s, l = self.memory.active_spec(name), self.memory.get_lemma(name)
                out.append({"reference": name, "kind": "research lemma (claim only — not necessarily proved)",
                            "verification_status": l["status"] if l else None,
                            "frozen_claim": json.loads(s["content"])["informal_claim"] if s else None})
            elif LEAN_NAME_RE.match(name) and (f := self.memory.get_lemma(name)) and f["status"] == "FORMALLY_VERIFIED":
                out.append({"reference": name, "kind": "formally verified Lean theorem (trusted library)",
                            "lean_statement": f["statement"]})
            else:
                out.append({"reference": name, "kind": "informal reference (not resolved to an approved statement)"})
        return out

    def module_template(self, ns: str = "S_<sha12>") -> str:
        return ("import Mathlib\nimport HamiltonianQuantum.Definitions\n\n"
                f"namespace HQIndependentSpec.{ns}\n\nopen HamiltonianQuantum <lean_opens…>\n\nnoncomputable section\n\n"
                "<lean_helper_definitions…>\n\nabbrev statement : Prop :=\n  <lean_statement>\n\nend\n\n"
                f"end HQIndependentSpec.{ns}\n")

    def _package(self, audit_id: str, spec: dict, lemma: dict) -> dict[str, str]:
        content = json.loads(spec["content"])
        defs = self.definitions_path()
        deps = self._dependencies(content, self._candidate_names(lemma["id"], lemma))
        env = dict(self.environment(), imports=["Mathlib", "HamiltonianQuantum.Definitions"],
                   allowed_opens=ALLOWED_OPENS, module_template=self.module_template(),
                   rules=["`lean_statement` is ONE Lean 4 term of type Prop (term mode: no `by`, no tactics).",
                          "Helper definitions: `def`/`abbrev` only, one per entry, names must not shadow "
                          "approved definitions; no theorem/axiom/instance/notation/commands/attributes.",
                          "No comments, no string literals, no `sorry`/`decide`, no references to HQChallenge, "
                          "HQResearch, HamiltonianQuantum.Research or other generated namespaces.",
                          "`∑'` (tsum) is 0 for non-summable families: if the claim asserts convergence, state "
                          "`Summable`/`HasSum` explicitly.",
                          "Indexing: sequences `y : ℕ → ℂ` with `y j` = coefficient of k = j+1 unless the claim "
                          "fixes another convention (see the frozen claim)."])
        task = (f"# STATEMENT AUDIT {audit_id}\n\nRole: independent STATEMENT auditor (fresh session). You see only the "
                "frozen claim, the approved definitions, approved dependency statements and the Lean environment. "
                "No proof, candidate Lean code or earlier verdict exists for you; do not look for one.\n\n"
                "1. Restate the claim precisely: quantifiers, domains, indexing, hypotheses, convergence requirements, "
                "conclusion.\n2. Record specification findings (ambiguity, ill-posedness, vacuity, hidden or "
                "conclusion-equivalent assumptions, missing convergence conditions).\n3. Translate the claim YOURSELF "
                "into ONE Lean 4 Prop (`lean_statement`, term mode) using the approved definitions; add helper "
                "definitions only if needed.\n4. Write `completed/" + audit_id + ".report.json` valid against "
                "`schemas/statement_audit_report.schema.json`.\n\nThe orchestrator compares your formal statement with "
                "the candidate theorem in Lean (definitional equality / kernel-checked implications). It never weakens "
                "either statement. Your report is an AI audit: not a proof, not approval.\n")
        return {
            "README.txt": f"STATEMENT AUDIT snapshot {audit_id} (read-only). Only {SNAP_DIR}/ exists: the frozen claim "
                          "and approved material. There is deliberately no candidate, proof or review here.\n",
            f"{SNAP_DIR}/TASK.md": task,
            f"{SNAP_DIR}/spec.json": json.dumps({"spec_id": spec["spec_id"], "spec_sha256": spec["sha256"],
                                                 "spec_version": spec["version"], "frozen_at": spec["created_at"],
                                                 "specification": content}, indent=2, ensure_ascii=False) + "\n",
            f"{SNAP_DIR}/Definitions.lean": defs.read_text(encoding="utf-8") if defs.is_file() else "",
            f"{SNAP_DIR}/dependencies.json": json.dumps({"notice": "Approved statements only (no proofs).",
                                                         "dependencies": deps}, indent=2, ensure_ascii=False) + "\n",
            f"{SNAP_DIR}/environment.json": json.dumps(env, indent=2, ensure_ascii=False) + "\n",
        }

    def seal_proof_snapshots(self, lid: str) -> list[str]:
        sealed = []
        for a in self.memory.external_audits(lid):
            if (a.get("kind") or PROOF_KIND) != PROOF_KIND or a["workspace"] != str(self.ext.ws):
                continue
            snap = self.ext.ws / a["snapshot_path"]
            if snap.is_dir() and not snap.is_symlink():
                os.chmod(snap, 0)
                sealed.append(a["snapshot_path"])
        return sealed

    def unseal_proof_snapshots(self, lid: str) -> None:
        if any(a.get("kind") == STATEMENT_KIND and a["status"] == "PENDING" for a in self.memory.external_audits(lid)):
            return
        for a in self.memory.external_audits(lid):
            if (a.get("kind") or PROOF_KIND) != PROOF_KIND or a["workspace"] != str(self.ext.ws):
                continue
            snap = self.ext.ws / a["snapshot_path"]
            if snap.is_dir() and not snap.is_symlink() and stat.S_IMODE(snap.stat().st_mode) == 0:
                os.chmod(snap, 0o555)

    def request(self, target: str, correction: bool = False) -> dict:
        ext = self.ext
        problems = ext.check_workspace()
        if problems:
            raise AuditError("workspace not ready: " + "; ".join(problems))
        if target in ("next", "latest"):
            cands = self.eligible()
            if not cands:
                raise AuditError("no eligible lemma: significant lemmas with a frozen specification either reuse an "
                                 "unchanged independent specification or already have a pending statement audit")
            lid = cands[0]["id"]
        elif LEMMA_RE.match(target):
            lid = target
        else:
            raise AuditError(f"invalid lemma id {target!r}")
        lemma = self.memory.get_lemma(lid)
        if not lemma:
            raise AuditError(f"unknown lemma {lid}")
        spec = self.memory.active_spec(lid)
        if not spec:
            raise AuditError(f"{lid} has no frozen specification: run --freeze-spec {lid} first")
        reuse = self.active_ispec(lid)
        if reuse:
            raise AuditError(f"{lid}: specification {spec['spec_id']}, definitions and Lean environment are unchanged — "
                             f"independent specification {reuse['ispec_id']} (audit {reuse['audit_id']}) is reused; "
                             "no new statement audit is needed")
        for a in self.memory.external_audits(lid):
            if a.get("kind") == STATEMENT_KIND and a["status"] == "PENDING":
                if a.get("spec_sha256") == spec["sha256"]:
                    raise AuditError(f"{lid} already has a pending statement audit {a['audit_id']}")
                self.memory.update_external_audit(a["audit_id"], status="SUPERSEDED", notes=f"spec now {spec['spec_id']}")
        note = None if self.significance(lemma) else "explicit request for a result that is not marked significant"
        rev = self.memory.latest_revision(lid)
        parent = None
        if correction:
            previous = self.memory.independent_specs(lid)
            if not previous:
                raise AuditError('correction requires an imported independent specification')
            parent = previous[-1]
            cs = self.compilation_status(parent)
            if cs['result'] != 'FAILED' or parent['spec_sha256'] != spec['sha256']:
                raise AuditError('correction requires a current FAILED compilation (run --compile-spec first)')
            prior = self.memory.external_audit(parent['audit_id'])
            if prior['revision'] != (rev['revision'] if rev else 0):
                raise AuditError('correction cannot change the original lemma revision')
        stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
        audit_id = f"HQS-{lid}-s{spec['version']}-{stamp}-{secrets.token_hex(3)}"
        files = self._package(audit_id, spec, lemma)
        if parent:
            from core.spec_compile import diagnostic_summary
            f = json.loads(parent['formalization'])
            # Only the prior independent Lean input, never old verdicts/proofs/context.
            previous_source = {k:f[k] for k in ('lean_opens','lean_helper_definitions','lean_statement')}
            files[f'{SNAP_DIR}/previous_independent_spec.json'] = json.dumps(previous_source,indent=2)+'\n'
            files[f'{SNAP_DIR}/compiler_diagnostics.json'] = json.dumps(
                {'diagnostics':diagnostic_summary(json.loads(cs['evidence']).get('diagnostics','')),
                 'instruction':'Independently author the correction; preserve the frozen mathematical claim. Investigate Filter.Tendsto / Filter.atTop if relevant.'},indent=2)+'\n'
            files[f'{SNAP_DIR}/TASK.md'] += ('\nCORRECTION REQUEST: read only this snapshot. The previous independent Lean input and sanitized compiler diagnostics are included. '
                'Do not open completed reports or candidate material. Submit a NEW report under this request ID; never overwrite the parent report.\n')
        content = json.loads(spec["content"])
        approved = [files[f"{SNAP_DIR}/Definitions.lean"], files[f"{SNAP_DIR}/TASK.md"],
                    files[f"{SNAP_DIR}/environment.json"], files["README.txt"]]
        approved += [d.get("lean_statement") or d.get("frozen_claim") or ""
                     for d in self._dependencies(content, set())]
        prior_file = f'{SNAP_DIR}/previous_independent_spec.json'
        leaks = self.leak_problems(lid, lemma, {k: v for k, v in files.items()
                                                if k != prior_file and k.endswith(("spec.json", "dependencies.json"))}, approved)
        if parent:
            # This exact hash-bound auditor input is explicitly authorized for resubmission.
            # Include JSON field-boundary shingles, but ONLY for this file. Other snapshot
            # files gain no exemption; candidate declaration names are still rejected.
            leaks += self.leak_problems(lid, lemma, {prior_file: files[prior_file]},
                                        approved + [files[prior_file]])
        if leaks:
            self.memory.audit_event(audit_id, "export_refused", {"reason": "candidate material in package", "problems": leaks})
            raise AuditError("statement-audit package refused — staged disclosure would be violated: " + "; ".join(leaks[:5]))
        snap = ext.d("snapshots") / audit_id
        with writable(ext.d("snapshots")):
            snap.mkdir()
            try:
                for rel, text in files.items():
                    ext._put(snap, rel, text)
                man = manifest_of(snap)
                (snap / "MANIFEST.json").write_text(json.dumps(dict(man, audit_id=audit_id, lemma_id=lid, kind=STATEMENT_KIND,
                                                                    spec_id=spec["spec_id"], created_at=_now()),
                                                               indent=2, ensure_ascii=False) + "\n")
            finally:
                make_read_only(snap)
        sealed = self.seal_proof_snapshots(lid)
        warnings = []
        if sealed:
            warnings.append(f"proof-audit snapshot(s) of {lid} exist in this workspace and contain candidate material; "
                            f"they were made unreadable until this statement audit is imported: {sealed}")
        if any(a.get("kind") != STATEMENT_KIND and a.get("report") for a in self.memory.external_audits(lid)):
            warnings.append(f"completed/ contains earlier audit reports of {lid}: do not open completed/")
        req = {"schema_version": STATEMENT_REQUEST_VERSION, "kind": STATEMENT_KIND,
               "role": "independent STATEMENT auditor (fresh session; formalize the frozen claim yourself)",
               "audit_id": audit_id, "lemma_id": lid, "spec_id": spec["spec_id"], "spec_sha256": spec["sha256"],
               "spec_version": spec["version"], "title": lemma["title"], "created_at": _now(),
               "critical": bool(spec["critical"] or self.critical(lemma)),
               "critical_reason": self.critical(lemma), "snapshot_dir": f"snapshots/{audit_id}",
               "snapshot_hash": man["snapshot_hash"], "manifest_file": f"snapshots/{audit_id}/MANIFEST.json",
               "report_path": f"completed/{audit_id}.report.json",
               "report_schema": "schemas/statement_audit_report.schema.json",
               "protocol": "statement_audit_protocol.md", "fresh_session_required": True,
               "must_not_read": ["snapshots/ other than this audit's snapshot", "completed/ (every report)",
                                 "requests/ other than this request", "examples/*proof* (proof-audit examples)"],
               "sealed_paths": sealed, "blindness_warnings": warnings}
        if parent:
            req['correction'] = {'parent_audit_id':parent['audit_id'],'parent_ispec_id':parent['ispec_id'],
                                 'parent_source_sha256':parent['module_sha256'],'revision':rev['revision'] if rev else 0}
        validate(req, STATEMENT_REQUEST_SCHEMA)
        req_path = ext.d("requests") / f"{audit_id}.request.json"
        with writable(ext.d("requests")):
            req_path.write_text(json.dumps(req, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            os.chmod(req_path, 0o444)
        env = self.environment()
        self.memory.add_external_audit({
            "audit_id": audit_id, "lemma_id": lid, "revision": rev["revision"] if rev else 0, "status": "PENDING",
            "critical": int(req["critical"]), "critical_reason": req["critical_reason"], "workspace": str(ext.ws),
            "request_path": f"requests/{audit_id}.request.json", "request_sha256": sha256_file(req_path),
            "snapshot_path": f"snapshots/{audit_id}", "snapshot_hash": man["snapshot_hash"],
            "manifest": json.dumps(man["files"]),
            "source_hashes": canonical({"spec_sha256": spec["sha256"], "environment_sha256": sha256_text(canonical(env)),
                                        "definitions_sha256": env["definitions_sha256"]}),
            "created_at": _now(), "kind": STATEMENT_KIND, "spec_id": spec["spec_id"], "spec_sha256": spec["sha256"],
            "notes": note})
        self.memory.audit_event(audit_id, "exported", {"kind": STATEMENT_KIND, "lemma": lid, "spec": spec["spec_id"],
                                                       "files": len(man["files"]), "sealed": sealed})
        if parent:
            self.memory._exec('INSERT INTO audit_corrections VALUES (?,?,?,?,?)',
                              (audit_id,parent['audit_id'],parent['ispec_id'],cs['id'],_now()))
            self.memory.audit_event(audit_id,'CORRECTION_REQUESTED',req['correction'])
        ext._write_index()
        return {"audit_id": audit_id, "lemma_id": lid, "spec_id": spec["spec_id"], "critical": req["critical_reason"],
                "snapshot_hash": man["snapshot_hash"], "files": len(man["files"]), "request": str(req_path),
                "snapshot": str(snap), "sealed": sealed, "warnings": warnings, "note": note}

    # ------------------------------------------------------------------ STATEMENT_AUDIT import (called by ext)
    def _stale(self, row: dict) -> str | None:
        spec = self.memory.active_spec(row["lemma_id"])
        if not spec or spec["spec_id"] != row["spec_id"] or spec["sha256"] != row["spec_sha256"]:
            return f"frozen specification changed (request was for {row['spec_id']})"
        then = json.loads(row["source_hashes"])
        if then.get("environment_sha256") != self.environment_sha():
            return "approved definitions or Lean environment changed since export"
        rev = self.memory.latest_revision(row['lemma_id'])
        if (rev['revision'] if rev else 0) != row['revision']:
            return 'lemma revision changed since export'
        return None

    @staticmethod
    def _consistency(report: dict) -> str | None:
        v, f = report["overall_verdict"], report["independent_formalization"]
        fatal = [i for i in report["specification_findings"] if i["severity"] == "fatal"]
        if v in ("SPEC_FORMALIZED", "SPEC_FORMALIZED_WITH_ISSUES") and not f["lean_statement"].strip():
            return f"inconsistent report: {v} without a Lean statement"
        if v == "SPEC_FORMALIZED" and (fatal or report["claim_is_well_posed"] != "yes"):
            return "inconsistent report: SPEC_FORMALIZED with fatal findings or a claim not marked well-posed"
        if v == "CLAIM_ILL_POSED" and report["claim_is_well_posed"] != "no":
            return "inconsistent report: CLAIM_ILL_POSED but claim_is_well_posed is not 'no'"
        return None

    def spec_module_path(self, ns: str) -> Path:
        return self._dir("independent_spec_dir", "HQIndependentSpecs") / f"{ns}.lean"

    def render_spec_module(self, ns: str, f: dict, audit_id: str, spec: dict) -> str:
        opens = " ".join(["HamiltonianQuantum"] + [o for o in dict.fromkeys(f["lean_opens"]) if o != "HamiltonianQuantum"])
        helpers = "\n\n".join(h["lean"].strip() for h in f["lean_helper_definitions"])
        stmt = "\n  ".join(line.rstrip() for line in f["lean_statement"].strip().splitlines())
        return (f"-- Generated by the HQRE orchestrator from statement audit {audit_id}: independent AI formalization\n"
                f"-- of frozen specification {spec['spec_id']} (sha256 {spec['sha256']}). The Lean text below was\n"
                "-- written by the external statement auditor; it is data (policy-scanned), not a proof and not\n"
                "-- approval. Do not edit: this file is bound to its SHA-256 in the research database.\n"
                "import Mathlib\nimport HamiltonianQuantum.Definitions\n\n"
                f"namespace HQIndependentSpec.{ns}\n\nopen {opens}\n\nnoncomputable section\n\n"
                + (helpers + "\n\n" if helpers else "")
                + f"/-- Independent formalization of {spec['spec_id']}. -/\nabbrev statement : Prop :=\n  {stmt}\n\nend\n\n"
                f"end HQIndependentSpec.{ns}\n")

    def lean_scan(self, text: str, name: str) -> list[str]:
        from agents.verifier import scan_text
        return [f"line {i.line}: {i.kind}: {i.text}" for i in
                scan_text(text, name, self.cfg["lean"]["allowed_import_prefixes"], conditional_ok=True, agent=True)]

    def import_report(self, p: Path, report: dict, name: str) -> dict:
        mem, ext = self.memory, self.ext
        audit_id = report.get("audit_id") if isinstance(report.get("audit_id"), str) else None
        try:
            validate(report, STATEMENT_REPORT_SCHEMA)
        except ProtocolError as exc:
            mem.audit_event(audit_id, "rejected", {"file": name, "reason": f"schema: {exc}"})
            return {"file": name, "audit_id": audit_id, "accepted": False, "kind": STATEMENT_KIND,
                    "reason": f"schema violation: {exc}"}
        row = mem.external_audit(report["audit_id"])
        if row is not None and row["status"] == "IMPORTED" and row["report_sha256"] == sha256_file(p) \
                and row["report_path"] == name:
            return {"file": name, "audit_id": row["audit_id"], "accepted": False, "skipped": True,
                    "reason": "already imported (same file) — nothing to do"}
        reason = None
        if row is None or row["workspace"] != str(ext.ws) or row.get("kind") != STATEMENT_KIND:
            reason = "unknown audit_id (no matching exported statement-audit request)"
        elif p.name != f"{row['audit_id']}.report.json":
            reason = f"unexpected report file name (expected completed/{row['audit_id']}.report.json)"
        elif row["status"] == "IMPORTED":
            reason = "duplicate: this audit was already imported"
        elif row["status"] in ("SUPERSEDED", "STALE"):
            reason = f"stale: audit request is {row['status']}"
        elif report["lemma_id"] != row["lemma_id"] or report["spec_id"] != row["spec_id"] \
                or report["spec_sha256"] != row["spec_sha256"]:
            reason = "mismatch: lemma_id/spec_id/spec_sha256 differ from the exported request"
        elif report["snapshot_hash"] != row["snapshot_hash"]:
            reason = "mismatch: snapshot_hash differs from the exported snapshot"
        if reason is None:
            try:
                ext._verify_snapshot(row)
            except AuditError as exc:
                reason = f"integrity: {exc}"
        if reason is None:
            stale = self._stale(row)
            if stale:
                reason = f"stale: {stale}"
                mem.update_external_audit(row["audit_id"], status="STALE", notes=stale)
                self.unseal_proof_snapshots(row["lemma_id"])
        if reason is None:
            ind = report["independence"]
            if not (ind["fresh_session"] and ind["read_only_assigned_snapshot"]) or ind["saw_candidate_or_proof_material"] \
                    or ind["saw_previous_audit_conclusions"]:
                reason = ("independence not established (auditor attestation): a statement audit requires a fresh "
                          "session that read only its own snapshot — request a new statement audit")
        if reason is None:
            reason = self._consistency(report)
        if reason:
            mem.audit_event(report["audit_id"], "rejected", {"file": name, "reason": reason})
            return {"file": name, "audit_id": report["audit_id"], "accepted": False, "kind": STATEMENT_KIND, "reason": reason}
        lid = row["lemma_id"]
        spec = mem.frozen_spec(row["spec_id"])
        f = report["independent_formalization"]
        usable = report["overall_verdict"] in ("SPEC_FORMALIZED", "SPEC_FORMALIZED_WITH_ISSUES")
        policy, ispec = [], None
        if usable:
            policy = scan_formalization(f, self.approved_definition_names())
            ns = "S_" + sha256_text(canonical({"audit_id": row["audit_id"], "spec_sha256": spec["sha256"],
                                               "formalization": f}))[:12]
            text = self.render_spec_module(ns, f, row["audit_id"], spec) if not policy else ""
            if not policy:
                policy = self.lean_scan(text, f"{ns}.lean")
            if not policy:
                path = self.spec_module_path(ns)
                path.parent.mkdir(parents=True, exist_ok=True)
                if path.exists() and path.read_text(encoding="utf-8") != text:
                    raise AuditError(f"{path} exists with different content; refusing to overwrite")
                path.write_text(text, encoding="utf-8")
                ispec = {"ispec_id": f"ISPEC-{ns[2:]}", "audit_id": row["audit_id"], "lemma_id": lid,
                         "spec_id": spec["spec_id"], "spec_sha256": spec["sha256"],
                         "environment_sha256": self.environment_sha(), "module": self.module_of(path),
                         "module_path": path.relative_to(self.root).as_posix(), "module_sha256": sha256_file(path),
                         "formalization": canonical(f), "status": "INVALID", "created_at": _now(),
                         "notes": "imported; isolated compilation pending"}
                mem.add_independent_spec(ispec)
        mem.update_external_audit(row["audit_id"], status="IMPORTED", imported_at=_now(), report=canonical(report),
                                  report_path=name, report_sha256=sha256_file(p), overall_verdict=report["overall_verdict"],
                                  notes=("independent Lean specification rejected by policy: " + "; ".join(policy[:4]))
                                  if policy else None)
        result = PASS if ispec else (FAIL if policy else UNRESOLVED)
        self.record(lid, "AI_STATEMENT_AUDITED", result, {
            "audit_id": row["audit_id"], "verdict": report["overall_verdict"], "auditor": report["auditor"]["system"],
            "findings": len(report["specification_findings"]), "policy_problems": policy[:10],
            "ispec_id": ispec["ispec_id"] if ispec else None,
            "notice": "AI statement audit: independent formalization, not a proof and not approval"},
            self.bindings(lid, spec=spec, ispec=ispec, audit_id=row["audit_id"], with_candidate=False))
        mem.audit_event(row["audit_id"], "imported", {"file": name, "kind": STATEMENT_KIND, "verdict": report["overall_verdict"],
                                                      "ispec": ispec["ispec_id"] if ispec else None, "policy": policy[:4]})
        self.unseal_proof_snapshots(lid)
        compilation = self.compile_spec(lid, ispec['ispec_id']) if ispec else None
        if self.memory._one('SELECT * FROM audit_corrections WHERE audit_id=?',(row['audit_id'],)):
            mem.audit_event(row['audit_id'],'STATEMENT_AUDIT_RESUBMITTED',{'ispec_id':ispec['ispec_id'] if ispec else None})
        lemma = mem.get_lemma(lid)
        return {"file": name, "audit_id": row["audit_id"], "lemma_id": lid, "revision": row["revision"],
                "accepted": True, "kind": STATEMENT_KIND, "verdict": report["overall_verdict"],
                "findings_open": bool(report["specification_findings"]) or report["overall_verdict"] != "SPEC_FORMALIZED",
                "verification_status": lemma["status"], "critical": row["critical_reason"],
                "ispec": ispec["ispec_id"] if ispec else None, "module": ispec["module"] if ispec else None,
                "policy_problems": policy, "compilation": compilation}

    def revalidate_statement_audit(self, lid: str, spec: dict, ispec: dict) -> bool:
        """Re-derive AI_STATEMENT_AUDITED under the current (authorized) infrastructure from the stored,
        hash-bound report — no new auditor session is needed when nothing relevant changed."""
        recs = [r for r in self.memory.verification_records(lid, include_invalid=False)
                if r["check_name"] == "AI_STATEMENT_AUDITED" and r["ispec_id"] == ispec["ispec_id"]]
        if recs and recs[-1]["result"] == PASS and not self.binding_problems(recs[-1]):
            return True
        row = self.memory.external_audit(ispec["audit_id"])
        problems = []
        try:
            report = json.loads(row["report"])
            validate(report, STATEMENT_REPORT_SCHEMA)
            problems += scan_formalization(report["independent_formalization"], self.approved_definition_names())
        except (ProtocolError, ValueError, TypeError) as exc:
            problems.append(f"stored report invalid: {exc}")
        path = self.root / ispec["module_path"]
        if not path.is_file() or sha256_file(path) != ispec["module_sha256"]:
            problems.append("independent specification module missing or modified")
        else:
            problems += self.lean_scan(path.read_text(encoding="utf-8"), path.name)
        if problems:
            self.memory.set_independent_spec_status(ispec["ispec_id"], "INVALID", "; ".join(problems[:4]))
        self.record(lid, "AI_STATEMENT_AUDITED", FAIL if problems else PASS,
                    {"audit_id": ispec["audit_id"], "revalidated": True, "problems": problems[:10],
                     "ispec_id": ispec["ispec_id"]},
                    self.bindings(lid, spec=spec, ispec=ispec, audit_id=ispec["audit_id"], with_candidate=False))
        return not problems

    # ------------------------------------------------------------------ Lean comparison
    @staticmethod
    def _tactic(alternatives: list[str]) -> str:
        return "  first\n" + "".join(f"  | {a}\n" for a in alternatives)

    def render_pairs(self, pairs: list[dict], probes: bool = True, only: dict | None = None) -> str:
        out = []
        for pr in pairs:
            for key in ("cand", "spec"):
                if not LEAN_NAME_RE.match(pr[key]):
                    raise SpecError(f"invalid Lean name {pr[key]!r}")
            for key in ("bridge_fwd", "bridge_bwd"):
                if pr.get(key) and not LEAN_NAME_RE.match(pr[key]):
                    raise SpecError(f"invalid Lean name {pr[key]!r}")
            u_h = f"try simp only [Cand, Spec, {pr['spec']}] at h ⊢"
            u_g = f"try simp only [Cand, Spec, {pr['spec']}]"
            auto = [a.replace("{u}", u_h) for a in AUTOMATION]
            fwd = auto[:2] + ([f"exact {pr['bridge_fwd']} h"] if pr.get("bridge_fwd") else []) + auto[2:]
            bwd = auto[:2] + ([f"exact {pr['bridge_bwd']} h"] if pr.get("bridge_bwd") else []) + auto[2:]
            triv = [a.replace("{u}", u_g) for a in TRIVIALITY]
            thms = {"defeq": "theorem defeq : Cand = Spec := rfl",
                    "forward": "theorem forward (h : Cand) : Spec := by\n" + self._tactic(fwd),
                    "backward": "theorem backward (h : Spec) : Cand := by\n" + self._tactic(bwd)}
            if probes:
                thms["spec_trivial"] = "theorem spec_trivial : Spec := by\n" + self._tactic(triv)
                thms["cand_trivial"] = "theorem cand_trivial : Cand := by\n" + self._tactic(triv)
            keep = (only or {}).get(pr["ns"])
            body = [t for k, t in thms.items() if keep is None or k in keep]
            out.append(f"namespace {pr['ns']}\n\nabbrev Cand : Prop := type_of% @{pr['cand']}\n"
                       f"abbrev Spec : Prop := {pr['spec']}\n\n" + "\n\n".join(body) + f"\n\nend {pr['ns']}\n")
        return "\n".join(out)

    def comparison_file(self, imports: list[str], pairs: list[dict]) -> str:
        names = []
        for pr in pairs:
            names += [f"{pr['ns']}.{t}" for t in ("defeq", "forward", "backward", "spec_trivial", "cand_trivial")]
            names += [pr["cand"], pr["spec"]]
        roots = sorted({"HamiltonianQuantum", self.cfg["lean"]["research_dir"].split("/")[0], "HQIndependentSpecs",
                        "HQSpecBridges", "HQComparisons", "HQApproved", *self.cfg["lean"].get("legacy_libraries", [])})
        audit = ("open Lean Elab Command in\n#eval show CommandElabM Unit from do\n  let env ← getEnv\n"
                 f"  let names : List Name := [{', '.join('`' + n for n in dict.fromkeys(names))}]\n"
                 "  for n in names do\n    match env.find? n with\n"
                 "    | none => IO.println (\"HQCMP \" ++ (Json.mkObj [(\"name\", toJson n.toString), (\"found\", toJson false)]).compress)\n"
                 "    | some ci =>\n      let kind := match ci with\n"
                 "        | .thmInfo _ => \"theorem\" | .defnInfo _ => \"def\" | .axiomInfo _ => \"axiom\" | _ => \"other\"\n"
                 "      let axs ← liftCoreM (collectAxioms n)\n"
                 "      IO.println (\"HQCMP \" ++ (Json.mkObj [(\"name\", toJson n.toString), (\"found\", toJson true),\n"
                 "        (\"kind\", toJson kind), (\"axioms\", toJson (axs.map (·.toString)))]).compress)\n"
                 f"  let roots : List String := [{', '.join(json.dumps(r) for r in roots)}]\n"
                 "  let projAxioms := env.constants.fold (init := (#[] : Array String)) fun acc n ci =>\n"
                 "    match ci with\n    | .axiomInfo _ =>\n      match env.getModuleIdxFor? n with\n"
                 "      | some i =>\n        let m := (env.header.moduleNames[i.toNat]!).getRoot.toString\n"
                 "        if roots.contains m then acc.push n.toString else acc\n      | none => acc.push n.toString\n"
                 "    | _ => acc\n  IO.println (\"HQCMPAXIOMS \" ++ (toJson projAxioms).compress)\n")
        return ("-- Generated by the HQRE orchestrator (statement comparison). Trusted template: the statements are\n"
                "-- referenced by name (`type_of%`), never copied or modified.\n"
                + "".join(f"import {m}\n" for m in dict.fromkeys(imports)) +
                "\nset_option maxHeartbeats 400000\nset_option linter.unreachableTactic false\n"
                "set_option linter.unusedTactic false\nset_option linter.unusedVariables false\n\n"
                + self.render_pairs(pairs) + "\n" + audit)

    def run_comparison(self, imports: list[str], pairs: list[dict], label: str) -> dict:
        out_dir = self.root / self.cfg["lean"]["export_dir"] / "comparisons"
        out_dir.mkdir(parents=True, exist_ok=True)
        path = out_dir / f"{label}.lean"
        path.write_text(self.comparison_file(imports, pairs), encoding="utf-8")
        timeout = int(self.scfg.get("comparison_timeout_seconds", 1800))
        r = self.verifier._run([self.verifier.lake, "env", "lean", str(path)], timeout=timeout)
        found, proj = {}, None
        for line in r.stdout.splitlines():
            if line.startswith("HQCMP "):
                d = json.loads(line[6:])
                found[d["name"]] = d
            elif line.startswith("HQCMPAXIOMS "):
                proj = json.loads(line[12:])
        errors = [l for l in (r.stdout + r.stderr).splitlines() if ": error" in l][:40]
        results = {}
        for pr in pairs:
            res = {t: found.get(f"{pr['ns']}.{t}") for t in ("defeq", "forward", "backward", "spec_trivial", "cand_trivial")}
            res["cand_const"], res["spec_const"] = found.get(pr["cand"]), found.get(pr["spec"])
            results[pr["key"]] = res
        return {"path": str(path), "returncode": r.returncode, "results": results, "project_axioms": proj,
                "complete": proj is not None, "errors": errors}

    def classify(self, res: dict, critical: bool, project_axioms: list | None = None) -> dict:
        permitted = set(self.cfg["lean"]["permitted_axioms"])

        def ok(key: str, kind: str = "theorem") -> bool:
            d = res.get(key) or {}
            ax = set(d.get("axioms", []))
            return bool(d.get("found") and d.get("kind") == kind and "sorryAx" not in ax and ax <= permitted)

        spec_ok = ok("spec_const", "def")
        cand_ok = ok("cand_const", "theorem")
        d, fwd, bwd = ok("defeq"), ok("forward"), ok("backward")
        st, ct = ok("spec_trivial"), ok("cand_trivial")
        warnings = []
        if ct:
            warnings.append("candidate statement is provable by trivial automation (possibly vacuous)")
        if st:
            warnings.append("independent specification is provable by trivial automation")
        if project_axioms:
            return {"outcome": "UNRESOLVED", "result": FAIL, "reason": f"project-declared axioms present: {project_axioms}",
                    "defeq": d, "forward": fwd, "backward": bwd, "warnings": warnings}
        if not spec_ok:
            outcome, result, reason = "INVALID_SPEC", UNRESOLVED, "independent specification missing, not a definition, or uses sorryAx/unapproved axioms"
        elif not cand_ok:
            outcome, result, reason = "CANDIDATE_INVALID", FAIL, "candidate missing, not a theorem, or uses sorryAx/unapproved axioms"
        elif d:
            outcome, result, reason = "MATCHED_DEFEQ", PASS, "Cand = Spec by rfl (definitional equality, kernel-checked)"
        elif fwd and bwd:
            outcome, result, reason = "MATCHED_EQUIV", PASS, "Cand → Spec and Spec → Cand (kernel-checked)"
        elif fwd and st:
            outcome, result, reason = "UNRESOLVED", UNRESOLVED, ("only Cand → Spec, but Spec is itself provable by "
                                                                 "trivial automation: the implication carries no information")
        elif fwd:
            outcome = "MATCHED_IMPLIES"
            result = UNRESOLVED if critical else PASS
            reason = ("Cand → Spec (kernel-checked); the converse is not established"
                      + ("; CRITICAL result: equivalence is required" if critical else ""))
        elif bwd:
            outcome, result, reason = "ONLY_SPEC_IMPLIES_CANDIDATE", FAIL, ("Spec → Cand holds but Cand → Spec is not "
                                                                           "established: the candidate appears weaker than the specification")
        else:
            outcome, result, reason = "UNRESOLVED", UNRESOLVED, "no implication established in either direction"
        return {"outcome": outcome, "result": result, "reason": reason, "defeq": d, "forward": fwd, "backward": bwd,
                "spec_trivial": st, "cand_trivial": ct, "warnings": warnings}

    def certificate(self, lid: str, imports: list[str], pair: dict, cls: dict) -> tuple[Path, str] | None:
        keep = [k for k in ("defeq", "forward", "backward") if cls.get(k)]
        if not keep:
            return None
        body = self.render_pairs([dict(pair, ns="NS")], probes=False, only={"NS": keep})
        h = sha256_text(canonical({"imports": imports, "body": body}))[:12]
        ns = f"HQCertificate.C_{lid}_{h}"
        text = ("-- Generated by the HQRE orchestrator: kernel-replayable certificate of the statement comparison\n"
                f"-- for {lid} ({', '.join(keep)}). Statements referenced by name, never copied. Do not edit.\n"
                + "".join(f"import {m}\n" for m in dict.fromkeys(imports))
                + "\nset_option maxHeartbeats 400000\nset_option linter.unreachableTactic false\n"
                "set_option linter.unusedTactic false\n\n"
                + self.render_pairs([dict(pair, ns=ns)], probes=False, only={ns: keep}))
        path = self._dir("certificate_dir", "HQComparisons") / f"C_{lid}_{h}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_text(encoding="utf-8") != text:
            path.write_text(text, encoding="utf-8")
        return path, ns

    def compare(self, lid: str, candidate: str | None = None, display=None) -> dict:
        say = (display.line if display else (lambda s: None))
        self.infra.require()
        lemma = self.memory.get_lemma(lid)
        if not lemma or not LEMMA_RE.match(lid):
            raise SpecError(f"unknown lemma {lid}")
        spec = self.memory.active_spec(lid)
        if not spec:
            raise SpecError(f"{lid} has no frozen specification (--freeze-spec {lid})")
        ispec = self.active_ispec(lid)
        if not ispec:
            raise SpecError(f"{lid} has no current independent specification for {spec['spec_id']}: request a statement "
                            f"audit (--request-statement-audit {lid}) and import it")
        names = [candidate] if candidate else json.loads(lemma.get("lean_theorems") or "[]")
        if len(names) != 1:
            raise SpecError(f"choose the candidate theorem for the frozen claim with --candidate NAME (recorded: {names})")
        cand = names[0]
        if not LEAN_NAME_RE.match(cand):
            raise SpecError(f"invalid candidate name {cand!r}")
        cpath = self.candidate_path(lemma)
        if not cpath:
            raise SpecError(f"{lid} has no Lean module on disk ({lemma.get('lean_module')})")
        from agents.verifier import VerificationReport, declared_theorems, scan_text
        if cand not in declared_theorems(cpath.read_text(encoding="utf-8")):
            raise SpecError(f"{cand} is not declared in {cpath.relative_to(self.root)}")
        critical = self.critical(lemma)
        self.revalidate_statement_audit(lid, spec, ispec)
        ispec = self.active_ispec(lid)
        if not ispec:
            raise SpecError("the independent specification failed revalidation (see --verification-status)")
        cmod, smod = self.module_of(cpath), ispec["module"]
        bind = lambda **kw: self.bindings(lid, spec=spec, candidate=cand, ispec=ispec, **kw)     # noqa: E731
        summary = {"lemma": lid, "candidate": cand, "spec": spec["spec_id"], "ispec": ispec["ispec_id"], "critical": critical}
        v = self.verifier

        def stop(stage: str, why: str, kernel: str = FAIL, axioms: str = FAIL, match: str = UNRESOLVED) -> dict:
            self.record(lid, "KERNEL_VERIFIED", kernel, {"stage": stage, "detail": why}, bind())
            self.record(lid, "AXIOM_AUDITED", axioms, {"stage": stage, "detail": why}, bind())
            self.record(lid, "INDEPENDENT_SPEC_MATCHED", match, {"outcome": "NOT_RUN", "stage": stage, "detail": why}, bind())
            self.evaluate_automated(lid, critical)
            return dict(summary, stopped=stage, reason=why, automated=False)

        say(f"  [1/6] policy scan of {cpath.relative_to(self.root)} (agent policy: no code execution, imports ⊆ "
            f"{self.cfg['lean']['allowed_import_prefixes']})")
        st = v.stage_scan([cpath], agent=True)
        if not st.ok:
            return stop("scan", f"candidate module rejected before compilation: {st.data.get('issues', [])[:5]}")
        spath = self.root / ispec["module_path"]
        if not spath.is_file() or sha256_file(spath) != ispec["module_sha256"]:
            self.memory.set_independent_spec_status(ispec["ispec_id"], "INVALID", "module missing or modified")
            return stop("spec_integrity", "independent specification module missing or modified after import",
                        kernel=UNRESOLVED, axioms=UNRESOLVED)
        bridge_mod, bfwd, bbwd = None, None, None
        bpath = self.bridge_path(lid)
        if bpath.is_file() and not bpath.is_symlink():
            allowed = list(self.cfg["lean"]["allowed_import_prefixes"]) + ["HQResearch", "HQIndependentSpecs"]
            issues = scan_text(bpath.read_text(encoding="utf-8"), str(bpath), allowed, conditional_ok=True, agent=True)
            if issues:
                say(f"  bridge {bpath.name} ignored (policy): {[i.kind for i in issues][:4]}")
            else:
                bridge_mod = self.module_of(bpath)
                names_b = set(declared_theorems(bpath.read_text(encoding="utf-8")))
                bfwd = f"HQSpecBridge.{lid}.forward" if f"HQSpecBridge.{lid}.forward" in names_b else None
                bbwd = f"HQSpecBridge.{lid}.backward" if f"HQSpecBridge.{lid}.backward" in names_b else None
        say("  [2/6] lake build: candidate, independent specification" + (", bridge" if bridge_mod else ""))
        b = v.stage_build([cmod])
        if not b.ok:
            return stop("build", f"candidate module does not build: {b.detail}")
        bs = v.stage_build([smod])
        if not bs.ok:
            self.memory.set_independent_spec_status(ispec["ispec_id"], "INVALID", f"does not elaborate: {bs.detail[:300]}")
            self.record(lid, "INDEPENDENT_SPEC_MATCHED", UNRESOLVED,
                        {"outcome": "INVALID_SPEC", "detail": f"independent specification does not elaborate: {bs.detail}"}, bind())
            self.evaluate_automated(lid, critical)
            return dict(summary, stopped="spec_build", reason=bs.detail, automated=False)
        if bridge_mod and not v.stage_build([bridge_mod]).ok:
            say("  bridge does not build: ignored")
            bridge_mod, bfwd, bbwd = None, None, None
        say("  [3/6] transitive axiom audit of the candidate (collectAxioms)")
        ast, decls = v.stage_axiom_audit([cand], [cmod])
        cdecl = next((d for d in decls if d.get("name") == cand), {})
        cand_type = cdecl.get("type")
        self.record(lid, "AXIOM_AUDITED", PASS if ast.ok else FAIL,
                    {"detail": ast.detail, "axioms": cdecl.get("axioms"), "kind": cdecl.get("kind"), "type": cand_type},
                    bind(candidate_type=cand_type))
        say("  [4/6] Lean comparison: rfl, Cand → Spec, Spec → Cand (fixed automation"
            + (" + bridge lemmas" if bfwd or bbwd else "") + ")")
        imports = [cmod, smod] + ([bridge_mod] if bridge_mod else [])
        pair = {"key": lid, "ns": f"HQCompare.{lid}", "cand": cand, "spec": f"HQIndependentSpec.{smod.split('.')[-1]}.statement",
                "bridge_fwd": bfwd, "bridge_bwd": bbwd}
        run = self.run_comparison(imports, [pair], f"Cmp_{lid}_{datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S')}")
        if not run["complete"]:
            cls = {"outcome": "UNRESOLVED", "result": UNRESOLVED, "reason": "comparison did not run to completion: "
                   + "; ".join(run["errors"][:3]), "defeq": False, "forward": False, "backward": False, "warnings": []}
        else:
            cls = self.classify(run["results"][lid], bool(critical), run["project_axioms"])
        if cls["outcome"] == "INVALID_SPEC":
            self.memory.set_independent_spec_status(ispec["ispec_id"], "INVALID", cls["reason"])
        cert = self.certificate(lid, imports, pair, cls) if cls["outcome"] in MATCH_PASS or cls.get("backward") else None
        replay_mods = [cmod, smod] + ([bridge_mod] if bridge_mod else [])
        if cert:
            cmod_cert = self.module_of(cert[0])
            if v.stage_build([cmod_cert]).ok:
                replay_mods.append(cmod_cert)
            else:
                cert = None
                cls["warnings"].append("certificate module did not build — comparison not independently replayed")
        say("  [5/6] kernel replay (leanchecker" + (" + lean4lean" if self.cfg['lean'].get('lean4lean') else "")
            + f"): {', '.join(replay_mods)}")
        kr = v.stage_kernel_replay(replay_mods)
        self.record(lid, "KERNEL_VERIFIED", PASS if kr.ok else (UNRESOLVED if kr.ok is None else FAIL),
                    {"detail": kr.detail, "modules": replay_mods, "replayed": kr.data.get("replayed")},
                    bind(candidate_type=cand_type))
        cert_info = ({"module": self.module_of(cert[0]), "path": cert[0].relative_to(self.root).as_posix(),
                      "sha256": sha256_file(cert[0]), "namespace": cert[1]} if cert else None)
        self.record(lid, "INDEPENDENT_SPEC_MATCHED", cls["result"],
                    dict(cls, comparison_file=Path(run["path"]).relative_to(self.root).as_posix(), certificate=cert_info,
                         bridge=bridge_mod, automation=list(AUTOMATION), critical=critical),
                    bind(candidate_type=cand_type))
        say("  [6/6] status evaluation")
        auto = self.evaluate_automated(lid, critical)
        return dict(summary, outcome=cls["outcome"], match_result=cls["result"], reason=cls["reason"],
                    warnings=cls["warnings"], axiom_audit=ast.ok, kernel=kr.ok, certificate=cert_info, automated=auto,
                    comparison_file=run["path"])

    def evaluate_automated(self, lid: str, critical: str | None) -> bool:
        st = self.status_of(lid)
        need = ("KERNEL_VERIFIED", "AXIOM_AUDITED", "AI_STATEMENT_AUDITED", "INDEPENDENT_SPEC_MATCHED")
        missing = [f"{c}: {('missing' if c not in st['checks'] else st['checks'][c]['result'] + ('' if st['checks'][c]['valid'] else ' (invalid)'))}"
                   for c in need if not (c in st["checks"] and st["checks"][c]["result"] == PASS and st["checks"][c]["valid"])]
        spec, ispec = st["spec"], st["ispec"]
        m = st["checks"].get("INDEPENDENT_SPEC_MATCHED")
        ax = st["checks"].get("AXIOM_AUDITED")
        cand_type = ax["detail"].get("type") if ax and isinstance(ax["detail"], dict) else None
        b = self.bindings(lid, spec=spec, candidate=m["candidate"] if m else None, ispec=ispec, candidate_type=cand_type)
        if missing:
            self.record(lid, "AUTOMATED_VERIFICATION_PASSED", FAIL, {"missing": missing}, b)
            return False
        from core.verification_engine import VerificationEngine
        technical = VerificationEngine(self.root,self.cfg,self.memory,verifier=self.verifier).verify(lid)
        if technical['result'] != 'PASSED':
            self.record(lid,'AUTOMATED_VERIFICATION_PASSED',FAIL,
                        {'missing':[k for k,v in technical['checks'].items() if technical['requirements'].get(k) and v['status']!='PASSED'],
                         'certificate_id':technical['certificate_id']},b)
            return False
        outcome = m["detail"].get("outcome") if isinstance(m["detail"], dict) else None
        self.record(lid, "AUTOMATED_VERIFICATION_PASSED", PASS,
                    {"outcome": outcome, "critical": critical, 'certificate_id':technical['certificate_id'],
                     "meaning": "automated checks passed for the current artifacts; NOT human-approved, NOT FORMALLY_VERIFIED"}, b)
        self.record(lid, "HUMAN_REVIEW_PENDING", PENDING,
                    {"required": ["human inspection (--inspect) and signed approval (--approve)", "--verify --full"]
                     ,
                     "critical": critical}, b)
        return True

    def record_formalization(self, lid: str, rep) -> None:
        """After an automated research round formalized a lemma: FORMALIZATION_PENDING and (when the
        audit ran) AXIOM_AUDITED for the recorded theorem names, both bound to the current artifacts."""
        spec = self.memory.active_spec(lid)
        b = self.bindings(lid, spec=spec)
        self.record(lid, "FORMALIZATION_PENDING", PENDING, {"target": rep.target, "mandatory_ok": rep.mandatory_ok}, b)
        ast = rep.stage("axiom_audit")
        if ast is not None:
            self.record(lid, "AXIOM_AUDITED", PASS if ast.ok else FAIL,
                        {"detail": ast.detail, "declarations": [{k: d.get(k) for k in ("name", "kind", "axioms", "type")}
                                                                for d in rep.declarations][:20]}, b)

    # ------------------------------------------------------------------ views
    def automated_lemmas(self) -> list[dict]:
        out = []
        ids = {r["lemma_id"] for r in self.memory._all(
            "SELECT DISTINCT lemma_id FROM verification_records WHERE check_name='AUTOMATED_VERIFICATION_PASSED'")}
        for lid in sorted(ids):
            try:
                st = self.status_of(lid)
            except SpecError:
                continue
            if st["automated_passed"] and st["lemma"]["status"] != "FORMALLY_VERIFIED":
                out.append({"lemma_id": lid, "title": st["lemma"]["title"], "critical": st["critical"],
                            "outcome": (st['checks'].get('INDEPENDENT_SPEC_MATCHED',{}).get('detail') or {}).get('outcome','ORDINARY_TECHNICAL_CHECKS')})
        return out

    def checkpoint_lines(self) -> list[str]:
        lines = []
        for a in self.automated_lemmas():
            lines.append(f"- {a['lemma_id']}: AUTOMATED_VERIFICATION_PASSED ({a['outcome']}) + HUMAN_REVIEW_PENDING — "
                         "usable under its exact hypotheses; human approval and scientific expert review are separate")
        return lines
