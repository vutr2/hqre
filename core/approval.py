"""Human approval of verification packages — the human-controlled trust boundary.

What a human approves: ONE lemma revision together with its verification package — frozen claim,
candidate theorem statement and proof source, independent Lean specification, comparison
certificate, definitions, dependency versions, audit reports, verification configuration and
infrastructure version. The package is reduced to a SHA-256 digest; the approval is an OpenSSH
signature (`ssh-keygen -Y sign`, namespace `hq-human-approval`) over a canonical message that
contains the digest.

Trust boundary
  * The signing key is held by the human: a passphrase-protected key file, a FIDO2 security key
    (`ed25519-sk`, touch required) or a Secure-Enclave key (Touch ID). Its public key is listed in the
    human-maintained trust anchor ~/.hq-approval/allowed_signers — a FIXED location outside the
    repository and outside the agents' writable workspace; it is not configurable through
    config.json, CLI flags or environment variables.
  * Every use of an approval re-verifies the signature with /usr/bin/ssh-keygen against the trust
    anchor and recomputes the package digest from the files on disk: a database row, CLI flag,
    environment variable or configuration entry is never accepted as approval, and any change of
    an approved artifact invalidates the approval.
  * Signing needs an interactive terminal; the passphrase / touch / Touch ID is requested by
    ssh-keygen from the human (a loaded ssh-agent is not used).

Limitations (also in README): agents run as the same macOS user. A process with unrestricted write
access to the home directory (an agent running outside its sandbox) could replace the trust anchor
or this code; that is detectable (signer fingerprints are shown, infrastructure hashes, signatures
can be re-checked by hand with ssh-keygen) but not preventable without a separate account or
machine. The system verifies which KEY signed, not which PERSON holds it.
"""
from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import secrets
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

from core.external_audit import LEMMA_RE, canonical, sanitize, sha256_file, sha256_text
from core.spec_audit import (FAIL, PASS, PENDING, PROOF_KIND, UNRESOLVED, SpecAuditManager, SpecError,
                             statement_findings_text)

TRUST_DIR = Path("~/.hq-approval").expanduser()          # fixed by design (see module docstring)
SSH_KEYGEN = "/usr/bin/ssh-keygen"                       # absolute: a PATH entry cannot substitute it
NS_APPROVAL, NS_EXPERT, NS_INFRA = "hq-human-approval", "hq-expert-review", "hq-infra-authorization"
PACKAGE_VERSION = "hq-approval-package/1"
MESSAGE_HEADER = "HQ-HUMAN-DECISION v1"
GEN_IMPORTS = ("-- BEGIN HQ-GENERATED-IMPORTS (from signed human approvals; do not edit)",
               "-- END HQ-GENERATED-IMPORTS")
GEN_BLOCKS = ("-- BEGIN HQ-GENERATED-APPROVED-STATEMENTS (from signed human approvals; do not edit)",
              "-- END HQ-GENERATED-APPROVED-STATEMENTS")
KEY_RE = re.compile(r"^(\S+)\s+(?:(.*?)\s+)?((?:sk-)?(?:ssh-ed25519|ecdsa-sha2-nistp\d+|ssh-rsa)(?:@openssh\.com)?)"
                    r"\s+([A-Za-z0-9+/=]+)(?:\s.*)?$")
LIMITATIONS = [
    "Kernel acceptance establishes that the proof terms are valid for the stated theorems — not that the "
    "statements capture the intended mathematics; that judgement is the human approval below.",
    "The independent specification and all audits are AI work (DeepSeek, Claude): neither proof nor approval. "
    "Agreement among AI systems is not evidence of correctness.",
    "MATCHED_IMPLIES means the candidate implies the specification; the converse was not established.",
    "Totalized Lean operations (∑' = 0 for non-summable families, division by 0 = 0, natural subtraction) can make "
    "statements vacuous or misleading: check where summability/positivity hypotheses appear.",
    "The comparator runs only where its bwrap sandbox is available (Linux VM); when unavailable it is recorded as "
    "such, never as passed.",
    "The approval key proves which KEY signed, not which person. Agents run as the same macOS user; the trust anchor "
    "outside the repository is protected by the agents' sandbox and file permissions, not by OS isolation.",
    "Critical results (the problem pack's critical obligations and markers, target equivalences, the final-target "
    "theorem) need enhanced technical checks and AI audits; scientific expert review is optional and separate from PI approval.",
]


class ApprovalError(SpecError):
    pass


def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def _one_line(text: str | None) -> str:
    return " ".join(str(text or "").split())


def package_sha(pkg: dict) -> str:
    return sha256_text(canonical(pkg))


def _cut(text: str, begin: str, end: str) -> tuple[str, str | None]:
    i = text.find(begin)
    if i < 0:
        return text, None
    j = text.find(end, i)
    if j < 0:
        raise ApprovalError("unterminated generated region in the challenge file")
    k = j + len(end)
    if text[k:k + 1] == "\n":
        k += 1
    return text[:i] + text[k:], text[i:k]


def split_challenge(text: str) -> tuple[str, str | None, str | None]:
    """(hand-written base, generated import region, generated statement region)."""
    base, imports = _cut(text, *GEN_IMPORTS)
    base, blocks = _cut(base, *GEN_BLOCKS)
    return base, imports, blocks


def assemble_challenge(base: str, imports: list[str], blocks: list[str]) -> str:
    if not imports and not blocks:
        return base
    out = base
    if imports:
        lines = base.splitlines(keepends=True)
        last = max((i for i, l in enumerate(lines) if re.match(r"^import\s", l)), default=-1)
        pos = sum(len(l) for l in lines[:last + 1])
        region = GEN_IMPORTS[0] + "\n" + "".join(f"import {m}\n" for m in sorted(set(imports))) + GEN_IMPORTS[1] + "\n"
        out = base[:pos] + region + base[pos:]
    if blocks:
        out += GEN_BLOCKS[0] + "\n" + "".join(blocks) + GEN_BLOCKS[1] + "\n"
    return out


def extract_declaration(src: str, full_name: str) -> dict | None:
    """The exact source text of a theorem declaration header (docstring + statement, up to `:=`)."""
    from agents.verifier import _DECL_RE, strip_comments
    code_lines, src_lines = strip_comments(src).split("\n"), src.split("\n")
    scopes: list[list[str]] = []
    for i, line in enumerate(code_lines):
        s = line.strip()
        if not s:
            continue
        m = re.match(r"namespace\s+([\w.']+)", s)
        if m:
            scopes.append(m.group(1).split("."))
            continue
        if s.split()[0] == "section" or s.startswith("noncomputable section"):
            scopes.append([])
            continue
        if s.split()[0] == "end":
            if scopes:
                scopes.pop()
            continue
        m = _DECL_RE.match(line)
        if not m:
            continue
        n = m.group(1)
        qual = n[len("_root_."):] if n.startswith("_root_.") else ".".join([c for sc in scopes for c in sc] + [n])
        if qual != full_name:
            continue
        rest = "\n".join(code_lines[i:])
        depth, pos = 0, None
        for k, ch in enumerate(rest):
            if ch in "([{⟨":
                depth += 1
            elif ch in ")]}⟩":
                depth -= 1
            elif ch == ":" and rest[k:k + 2] == ":=" and depth == 0:
                pos = k
                break
        if pos is None:
            return None
        end = i + rest[:pos].count("\n")
        col = pos - (rest[:pos].rfind("\n") + 1)
        header = src_lines[i:end] + [src_lines[end][:col].rstrip()]
        start = i
        if i > 0 and src_lines[i - 1].strip().endswith("-/"):
            j = i - 1
            while j >= 0 and "/--" not in src_lines[j]:
                j -= 1
            if j >= 0:
                start = j
        return {"text": "\n".join(src_lines[start:i] + header).rstrip() + " :=", "line": i + 1, "end_line": end + 1}
    return None


class TrustAnchor:
    def __init__(self, trust_dir: Path | None = None, ssh_keygen: str = SSH_KEYGEN):
        self.dir = Path(trust_dir) if trust_dir else TRUST_DIR
        self.ssh_keygen = ssh_keygen

    @property
    def allowed_signers(self) -> Path:
        return self.dir / "allowed_signers"

    def default_key(self) -> Path:
        return self.dir / "signing_key"

    def problems(self) -> list[str]:
        if not Path(self.ssh_keygen).exists():
            return [f"{self.ssh_keygen} not found"]
        a = self.allowed_signers
        if a.is_symlink():
            return [f"trust anchor {a} is a symbolic link"]
        if not a.is_file():
            return [f"trust anchor {a} missing — human setup required (README: human approval)"]
        if not self.entries():
            return [f"trust anchor {a} lists no signing keys"]
        return []

    def warnings(self) -> list[str]:
        a = self.allowed_signers
        return [f"{a} is writable: make it read-only (chmod 444) and its folder 555"] if a.is_file() and os.access(a, os.W_OK) else []

    def entries(self) -> list[dict]:
        out = []
        if not self.allowed_signers.is_file():
            return out
        for raw in self.allowed_signers.read_text(encoding="utf-8").splitlines():
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            m = KEY_RE.match(line)
            if not m:
                continue
            opts = m.group(2) or ""
            ns = re.search(r'namespaces="([^"]*)"', opts)
            try:
                fp = "SHA256:" + base64.b64encode(hashlib.sha256(base64.b64decode(m.group(4))).digest()).decode().rstrip("=")
            except ValueError:
                continue
            out.append({"principals": m.group(1).split(","), "namespaces": ns.group(1).split(",") if ns else None,
                        "key_type": m.group(3), "fingerprint": fp})
        return out

    def _run(self, argv: list[str], data: str | None = None) -> subprocess.CompletedProcess:
        env = {k: v for k, v in os.environ.items() if k != "SSH_AUTH_SOCK"}
        return subprocess.run(argv, input=data, capture_output=True, text=True, timeout=60, env=env)

    def verify(self, message: str, signature: str, namespace: str) -> dict:
        probs = self.problems()
        if probs:
            return {"ok": False, "detail": "; ".join(probs)}
        if not signature or "BEGIN SSH SIGNATURE" not in signature:
            return {"ok": False, "detail": "not an SSH signature"}
        with tempfile.TemporaryDirectory() as d:
            sig = Path(d) / "decision.sig"
            sig.write_text(signature)
            r = self._run([self.ssh_keygen, "-Y", "find-principals", "-s", str(sig), "-f", str(self.allowed_signers)])
            principals = [p.strip() for p in r.stdout.splitlines() if p.strip()] if r.returncode == 0 else []
            if not principals:
                return {"ok": False, "detail": "signing key is not listed in the trust anchor"}
            for principal in principals:
                v = self._run([self.ssh_keygen, "-Y", "verify", "-f", str(self.allowed_signers), "-I", principal,
                               "-n", namespace, "-s", str(sig)], data=message)
                if v.returncode == 0:
                    fp = re.search(r"(SHA256:[A-Za-z0-9+/]+)", v.stdout + v.stderr)
                    return {"ok": True, "principal": principal, "fingerprint": fp.group(1) if fp else None,
                            "detail": (v.stdout or v.stderr).strip()}
            return {"ok": False, "detail": (v.stderr or v.stdout).strip()[:300] or "signature does not verify"}

    def sign(self, message: str, namespace: str, key: Path | None = None) -> str:
        """Interactive signing: ssh-keygen asks the HUMAN for the passphrase / touch / Touch ID."""
        if not (sys.stdin.isatty() and sys.stderr.isatty()):
            raise ApprovalError("signing requires an interactive terminal operated by the human approver; "
                                "nothing was approved (status unchanged)")
        key = Path(key) if key else self.default_key()
        if not key.exists():
            raise ApprovalError(f"signing key {key} not found (pass --signing-key PATH; see README: human approval)")
        with tempfile.TemporaryDirectory() as d:
            msg = Path(d) / "decision.txt"
            msg.write_text(message)
            print(f"\nSigning with {key} (namespace {namespace}). ssh-keygen will now ask YOU for the key's "
                  "passphrase / touch / Touch ID.", file=sys.stderr)
            env = {k: v for k, v in os.environ.items() if k != "SSH_AUTH_SOCK"}
            r = subprocess.run([self.ssh_keygen, "-Y", "sign", "-n", namespace, "-f", str(key), str(msg)], env=env)
            sig = Path(str(msg) + ".sig")
            if r.returncode != 0 or not sig.is_file():
                raise ApprovalError("signing failed or was cancelled; nothing was approved")
            return sig.read_text()


class ApprovalManager:
    def __init__(self, root: Path, cfg: dict, memory, specs: SpecAuditManager | None = None,
                 anchor: TrustAnchor | None = None):
        self.root = Path(root).resolve()
        self.cfg = cfg
        self.acfg = cfg.get("approval", {})
        self.memory = memory
        self.specs = specs or SpecAuditManager(self.root, cfg, memory)
        self.anchor = anchor or TrustAnchor()

    # ------------------------------------------------------------------ names / paths
    def approved_name(self, lid: str) -> str:
        return f"{self.acfg.get('approved_namespace', 'HamiltonianQuantum.Research.Approved')}.{lid}"

    def approved_path(self, lid: str) -> Path:
        return self.root / self.acfg.get("approved_dir", "HQApproved") / f"{lid}.lean"

    def challenge_path(self) -> Path:
        return self.root / self.cfg["lean"]["challenge_file"]

    def state_dir(self, name: str) -> Path:
        d = self.root / "state" / name
        d.mkdir(parents=True, exist_ok=True)
        return d

    # ------------------------------------------------------------------ messages
    @staticmethod
    def message(decision: str, pkg_sha: str, lid: str | None, revision, infra_version: str, reason: str | None = None) -> str:
        return "\n".join([MESSAGE_HEADER, f"decision: {decision}", f"lemma: {lid or '-'}",
                          f"revision: {revision if revision is not None else '-'}", f"package_sha256: {pkg_sha}",
                          f"infrastructure_version: {infra_version}", f"reason: {_one_line(reason) or '-'}"]) + "\n"

    # ------------------------------------------------------------------ infrastructure authorization
    def _infra_package(self) -> tuple[dict, dict]:
        infra = self.specs.infra
        cur = infra.current()
        return cur, {"infra_version": cur["infra_version"], "specs_version": cur["specs_version"],
                     "files": infra.files_snapshot(cur)}

    def infra_authorization_message(self, reason: str) -> str:
        """The exact text a human signs (namespace hq-infra-authorization) to authorize the current
        verification infrastructure and approved specification files."""
        cur, pkg = self._infra_package()
        return self.message("INFRA_AUTHORIZATION", package_sha(pkg), None, None, cur["infra_version"], reason)

    def authorize_infra(self, reason: str, signature: str | None = None, key: Path | None = None,
                        interactive: bool | None = None) -> dict:
        infra = self.specs.infra
        cur, pkg = self._infra_package()
        sha = package_sha(pkg)
        msg = self.message("INFRA_AUTHORIZATION", sha, None, None, cur["infra_version"], reason)
        interactive = sys.stdin.isatty() if interactive is None else interactive
        decision_id, v = None, None
        if signature is not None or (interactive and not self.anchor.problems()):
            sig = signature if signature is not None else self.anchor.sign(msg, NS_INFRA, key)
            v = self.anchor.verify(msg, sig, NS_INFRA)
            if not v["ok"]:
                raise ApprovalError(f"infrastructure authorization signature rejected: {v['detail']}")
            decision_id = f"INF-{cur['infra_version'][6:]}-{secrets.token_hex(3)}"
            self.memory.add_decision({"decision_id": decision_id, "lemma_id": None, "revision": None,
                                      "decision": "INFRA_AUTHORIZATION", "package": canonical(pkg), "package_sha256": sha,
                                      "message": msg, "signature": sig, "namespace": NS_INFRA, "signer": v["principal"],
                                      "signer_fingerprint": v["fingerprint"], "reason": reason})
        res = infra.record(reason, signed=decision_id is not None, decision_id=decision_id)
        return dict(res, signed=decision_id is not None, decision_id=decision_id, message=msg,
                    signer=v["principal"] if v else None, fingerprint=v["fingerprint"] if v else None)

    def infra_signed_ok(self) -> tuple[bool, list[str]]:
        st = self.specs.infra.status()
        if not st["latest"]:
            return False, ["no infrastructure authorization recorded"]
        if not st["authorized"]:
            return False, [f"infrastructure / approved specification files changed since the last authorization: "
                           f"{st['changed'][:8]}"]
        row = st["latest"]
        if not row["signed"] or not row["decision_id"]:
            return False, ["the current infrastructure authorization is not signed by the human approver "
                           "(run --authorize-infra-change in an interactive terminal)"]
        dec = self.memory.decision(row["decision_id"])
        if not dec or dec["decision"] != "INFRA_AUTHORIZATION":
            return False, ["signed infrastructure authorization record missing"]
        pkg = json.loads(dec["package"])
        if package_sha(pkg) != dec["package_sha256"] or pkg.get("infra_version") != row["infra_version"] \
                or pkg.get("specs_version") != row["specs_version"] or pkg.get("files") != json.loads(row["files"]):
            return False, ["signed infrastructure authorization does not match the recorded version"]
        if dec["message"] != self.message("INFRA_AUTHORIZATION", dec["package_sha256"], None, None, row["infra_version"],
                                          dec["reason"]):
            return False, ["signed message does not match the infrastructure authorization record"]
        v = self.anchor.verify(dec["message"], dec["signature"], NS_INFRA)
        if not v["ok"]:
            return False, [f"infrastructure authorization signature not valid for the trust anchor: {v['detail']}"]
        return True, []

    # ------------------------------------------------------------------ verification package
    def readiness(self, lid: str) -> list[str]:
        st = self.specs.status_of(lid)
        out = []
        if not st["spec"]:
            out.append("no frozen specification (--freeze-spec)")
        if not st["ispec"]:
            out.append("no current independent specification (--request-statement-audit, then --import-audit)")
        for c in ("AI_STATEMENT_AUDITED", "AXIOM_AUDITED", "KERNEL_VERIFIED", "INDEPENDENT_SPEC_MATCHED"):
            ch = st["checks"].get(c)
            if not ch:
                out.append(f"{c}: not recorded (--compare-spec)")
            elif ch["result"] != PASS or not ch["valid"]:
                out.append(f"{c}: {ch['result']}" + (f" (invalid: {'; '.join(ch['problems'])})" if ch["problems"] else ""))
        if not st["automated_passed"] and not out:
            out.append("AUTOMATED_VERIFICATION_PASSED not valid for the current artifacts (--compare-spec)")
        return out

    def challenge_statement(self, f: dict) -> str:
        return "\n    ".join(line.rstrip() for line in f["lean_statement"].strip().splitlines())

    def package(self, lid: str, revision: int | None = None) -> dict:
        if not LEMMA_RE.match(lid or ""):
            raise ApprovalError(f"invalid lemma id {lid!r}")
        lemma = self.memory.get_lemma(lid)
        if not lemma:
            raise ApprovalError(f"unknown lemma {lid}")
        rev = self.memory.latest_revision(lid)
        cur_rev = rev["revision"] if rev else None
        if revision is not None and revision != cur_rev:
            raise ApprovalError(f"revision {revision} is not the current revision of {lid} (r{cur_rev}); an approval binds "
                                "the artifacts on disk, which belong to the current revision")
        st = self.specs.status_of(lid)
        from core.verification_engine import VerificationEngine
        engine=VerificationEngine(self.root,self.cfg,self.memory,verifier=self.specs.verifier)
        tech=engine.current(lid)
        if engine.importance(lid)=='ordinary' and tech and tech['result']=='PASSED':
            return self.ordinary_package(lid,cur_rev,tech)
        if not st["automated_passed"]:
            raise ApprovalError(f"{lid} is not ready for human approval: " + "; ".join(self.readiness(lid)))
        spec, ispec, checks = st["spec"], st["ispec"], st["checks"]
        m = checks["INDEPENDENT_SPEC_MATCHED"]
        cand, md = m["candidate"], m["detail"]
        ax = checks["AXIOM_AUDITED"]["detail"] if isinstance(checks["AXIOM_AUDITED"]["detail"], dict) else {}
        cpath = self.specs.candidate_path(lemma)
        decl = extract_declaration(cpath.read_text(encoding="utf-8"), cand) if cpath else None
        if not decl:
            raise ApprovalError(f"cannot extract the declaration of {cand} from {lemma.get('lean_module')}")
        cert = md.get("certificate") if isinstance(md, dict) else None
        if not cert:
            raise ApprovalError("no comparison certificate recorded (re-run --compare-spec)")
        cert_path = self.root / cert["path"]
        cert_now = sha256_file(cert_path) if cert_path.is_file() else None
        if cert_now != cert["sha256"]:
            raise ApprovalError("comparison certificate missing or modified since --compare-spec")
        f = json.loads(ispec["formalization"])
        srow = self.memory.external_audit(ispec["audit_id"])
        proofs = [{"audit_id": a["audit_id"], "revision": a["revision"], "report_sha256": a["report_sha256"],
                   "verdict": a["overall_verdict"]} for a in self.memory.external_audits(lid)
                  if (a.get("kind") or PROOF_KIND) == PROOF_KIND and a["status"] == "IMPORTED"]
        reviews = [r for r in self.memory.reviews(lid) if r["revision"] == cur_rev]
        review = reviews[-1] if reviews else None
        cur = self.specs.infra.current()
        defs = self.specs.definitions_path()
        return {
            "schema": PACKAGE_VERSION, "lemma_id": lid, "revision": cur_rev, "title": lemma["title"],
            "critical": self.specs.critical(lemma),
            "frozen_spec": {"spec_id": spec["spec_id"], "sha256": spec["sha256"]},
            "candidate": {"theorem": cand, "declaration_sha256": sha256_text(decl["text"]),
                          "elaborated_statement_sha256": sha256_text(ax.get("type") or "")},
            "candidate_proof_source": {"path": cpath.relative_to(self.root).as_posix(), "sha256": sha256_file(cpath)},
            "independent_spec": {"ispec_id": ispec["ispec_id"], "audit_id": ispec["audit_id"], "module": ispec["module"],
                                 "module_sha256": ispec["module_sha256"],
                                 "lean_statement_sha256": sha256_text(f["lean_statement"])},
            "comparison": {"outcome": md.get("outcome"), "certificate": {"module": cert["module"], "path": cert["path"],
                                                                         "sha256": cert_now, "namespace": cert["namespace"]}},
            "definitions": {"path": "HamiltonianQuantum/Definitions.lean", "sha256": sha256_file(defs) if defs.is_file() else None},
            "dependency_versions": self.specs.dependency_versions(ispec, lid),
            "technical_certificate": ({'input_hash':tech['input_hash'],'evidence_sha256':sha256_text(tech['evidence'])} if tech else None),
            "audit_reports": {"statement_audit": {"audit_id": srow["audit_id"], "report_sha256": srow["report_sha256"],
                                                  "verdict": srow["overall_verdict"]},
                              "proof_audits": proofs,
                              "internal_review": ({"revision": review["revision"], "verdict": review["verdict"],
                                                   "sha256": sha256_text(canonical(review["review"]))} if review else None)},
            "verification_configuration_sha256": cur["config_sha256"],
            "infrastructure_version": cur["infra_version"], "approved_specifications_version": cur["specs_version"],
            "challenge": {"theorem": self.approved_name(lid), "statement_sha256": sha256_text(self.challenge_statement(f))},
        }

    def ordinary_package(self,lid,revision,tech):
        """Human scope for an ordinary theorem. Explicitly NOT an independent AI spec."""
        lemma=self.memory.get_lemma(lid);spec=self.memory.active_spec(lid)
        if not spec:raise ApprovalError('ordinary approval requires a frozen intended statement')
        evidence=json.loads(tech['evidence']);decls=evidence['declarations']
        if len(decls)!=1:raise ApprovalError('ordinary signing package currently requires exactly one theorem per lemma')
        d=decls[0];statement=d['type']
        from core.spec_audit import scan_formalization
        f={'lean_opens':['HamiltonianQuantum'],'lean_helper_definitions':[],'lean_statement':statement}
        if scan_formalization(f,self.specs.approved_definition_names()):
            raise ApprovalError('ordinary type needs independent statement auditing (uses non-approved helper definitions)')
        cpath=self.specs.candidate_path(lemma);decl=extract_declaration(cpath.read_text(),d['name'])
        if not decl:raise ApprovalError('candidate declaration unavailable')
        cur=self.specs.infra.current()
        return {'schema':PACKAGE_VERSION,'approval_kind':'ORDINARY_HUMAN_STATEMENT_REVIEW','lemma_id':lid,'revision':revision,
                'title':lemma['title'],'critical':None,'frozen_spec':{'spec_id':spec['spec_id'],'sha256':spec['sha256']},
                'candidate':{'theorem':d['name'],'declaration_sha256':sha256_text(decl['text']),
                             'elaborated_statement_sha256':sha256_text(statement)},
                'candidate_proof_source':{'path':cpath.relative_to(self.root).as_posix(),'sha256':sha256_file(cpath)},
                'independent_spec':None,'human_statement':f,'comparison':{'outcome':'HUMAN_STATEMENT_REVIEW_REQUIRED','certificate':None},
                'definitions':{'path':'HamiltonianQuantum/Definitions.lean','sha256':sha256_file(self.specs.definitions_path())},
                'dependency_versions':json.loads(tech['inputs']),
                'technical_certificate':{'input_hash':tech['input_hash'],'evidence_sha256':sha256_text(tech['evidence'])},
                'audit_reports':{'statement_audit':None,'proof_audits':[],'internal_review':None},
                'verification_configuration_sha256':cur['config_sha256'],'infrastructure_version':cur['infra_version'],
                'approved_specifications_version':cur['specs_version'],
                'challenge':{'theorem':self.approved_name(lid),'statement_sha256':sha256_text(self.challenge_statement(f))}}

    # ------------------------------------------------------------------ decisions
    def _verify_decision(self, dec: dict, ns: str, pkg_now: dict | None = None, rebuild: bool = True) -> list[str]:
        probs = []
        stored = json.loads(dec["package"]) if dec.get("package") else {}
        if package_sha(stored) != dec["package_sha256"]:
            probs.append("stored package does not match its digest")
        expected = self.message(dec["decision"], dec["package_sha256"], dec["lemma_id"], dec["revision"],
                                stored.get("infrastructure_version", "-"), dec["reason"])
        if expected != dec["message"]:
            probs.append("signed message does not match the recorded decision")
        v = self.anchor.verify(dec["message"], dec["signature"], ns)
        if not v["ok"]:
            probs.append(f"signature not valid for the trust anchor ({v['detail'][:200]})")
        elif dec.get("signer_fingerprint") and v["fingerprint"] != dec["signer_fingerprint"]:
            probs.append("signer fingerprint differs from the recorded one")
        if rebuild:
            try:
                now = pkg_now or self.package(dec["lemma_id"])
            except SpecError as exc:
                probs.append(f"package cannot be rebuilt now: {exc}")
            else:
                if package_sha(now) != dec["package_sha256"]:
                    changed = sorted(k for k in set(now) | set(stored) if now.get(k) != stored.get(k))
                    probs.append(f"approved artifacts changed since the decision: {changed}")
        return probs

    def _latest(self, lid: str, kinds: tuple[str, ...]) -> dict | None:
        rows = [d for d in self.memory.decisions(lid) if d["decision"] in kinds]
        return rows[-1] if rows else None

    def valid_approval(self, lid: str, pkg_now: dict | None = None) -> tuple[dict | None, list[str]]:
        from core.batch_approval import BatchApproval
        batch,bprobs=BatchApproval(self).valid(lid,pkg_now)
        if batch:return batch,[]
        dec = self._latest(lid, ("APPROVE", "REJECT"))
        if not dec:
            return None, ["no human decision recorded"]
        if dec["decision"] == "REJECT":
            return None, [f"latest human decision is a rejection ({dec['decision_id']}): {dec['reason']}"]
        probs = self._verify_decision(dec, NS_APPROVAL, pkg_now)
        ok, iprobs = self.infra_signed_ok()
        probs += iprobs
        return (None if probs else dec), probs

    def valid_expert_review(self, lid: str, pkg_now: dict | None = None) -> tuple[dict | None, list[str]]:
        dec = self._latest(lid, ("EXPERT_REVIEW",))
        if not dec:
            return None, ["no expert review recorded"]
        probs = self._verify_decision(dec, NS_EXPERT, pkg_now)
        approvals = [d for d in self.memory.decisions(lid, "APPROVE")]
        if any(d["signer_fingerprint"] == dec["signer_fingerprint"] or d["signer"] == dec["signer"] for d in approvals):
            probs.append("the expert review was signed by the approver's own key/principal: not independent")
        return (None if probs else dec), probs

    def _record_decision(self, decision: str, ns: str, pkg: dict, signature: str, reason: str | None) -> dict:
        sha = package_sha(pkg)
        msg = self.message(decision, sha, pkg["lemma_id"], pkg["revision"], pkg["infrastructure_version"], reason)
        v = self.anchor.verify(msg, signature, ns)
        if not v["ok"]:
            raise ApprovalError(f"signature rejected — not a valid signature of the trust anchor for this exact "
                                f"{decision} scope ({v['detail'][:300]}); nothing was recorded")
        if decision == "EXPERT_REVIEW":
            for e in self.anchor.entries():
                if v["fingerprint"] == e["fingerprint"] and (e["namespaces"] is None or NS_APPROVAL in e["namespaces"]):
                    raise ApprovalError("this key may also sign approvals (namespaces); an independent expert review "
                                        "must come from a key restricted to namespaces=\"hq-expert-review\"")
            for d in self.memory.decisions(pkg["lemma_id"], "APPROVE"):
                if d["signer_fingerprint"] == v["fingerprint"] or d["signer"] == v["principal"]:
                    raise ApprovalError("the approver's own key/principal cannot certify an independent expert review")
        prefix = {"APPROVE": "APR", "REJECT": "REJ", "EXPERT_REVIEW": "EXP"}[decision]
        decision_id = f"{prefix}-{pkg['lemma_id']}-r{pkg['revision']}-{sha[:12]}-{secrets.token_hex(3)}"
        self.memory.add_decision({"decision_id": decision_id, "lemma_id": pkg["lemma_id"], "revision": pkg["revision"],
                                  "decision": decision, "package": canonical(pkg), "package_sha256": sha, "message": msg,
                                  "signature": signature, "namespace": ns, "signer": v["principal"],
                                  "signer_fingerprint": v["fingerprint"], "reason": reason})
        self.memory.spec_event(pkg["lemma_id"], pkg["frozen_spec"]["spec_id"], f"human_{decision.lower()}",
                               {"decision_id": decision_id, "package_sha256": sha, "signer": v["principal"],
                                "fingerprint": v["fingerprint"], "reason": reason})
        return {"decision_id": decision_id, "package_sha256": sha, "signer": v["principal"],
                "fingerprint": v["fingerprint"], "message": msg}

    def approve(self, lid: str, revision: int | None = None, signature: str | None = None,
                key: Path | None = None) -> dict:
        pkg = self.package(lid, revision)
        ok, probs = self.infra_signed_ok()
        if not ok:
            raise ApprovalError("approval refused — the verification infrastructure / approved specifications in use are "
                                "not covered by a valid SIGNED authorization: " + "; ".join(probs))
        msg = self.message("APPROVE", package_sha(pkg), lid, pkg["revision"], pkg["infrastructure_version"])
        sig = signature if signature is not None else self.anchor.sign(msg, NS_APPROVAL, key)
        res = self._record_decision("APPROVE", NS_APPROVAL, pkg, sig, None)
        res["challenge"] = self.generate_challenge()
        return res

    def reject(self, lid: str, reason: str, revision: int | None = None, signature: str | None = None,
               key: Path | None = None) -> dict:
        if not reason or len(reason.strip()) < 10:
            raise ApprovalError("a rejection needs --reason (≥ 10 characters): it is returned to the researcher")
        pkg = self.package(lid, revision)
        msg = self.message("REJECT", package_sha(pkg), lid, pkg["revision"], pkg["infrastructure_version"], reason)
        sig = signature if signature is not None else self.anchor.sign(msg, NS_APPROVAL, key)
        res = self._record_decision("REJECT", NS_APPROVAL, pkg, sig, reason)
        res["challenge"] = self.generate_challenge()
        return res

    def expert_review(self, lid: str, signature: str, revision: int | None = None) -> dict:
        pkg = self.package(lid, revision)
        if not pkg["critical"]:
            raise ApprovalError(f"{lid} is not marked critical; no expert review is required")
        return self._record_decision("EXPERT_REVIEW", NS_EXPERT, pkg, signature, None)

    # ------------------------------------------------------------------ challenge generation
    def current_approvals(self) -> dict[str, dict]:
        from core.batch_approval import BatchApproval
        out = {}
        for lid in sorted({d["lemma_id"] for d in self.memory.decisions(decision="APPROVE")} | BatchApproval(self).member_ids()):
            try:
                pkg = self.package(lid)
            except SpecError:
                continue
            dec, probs = self.valid_approval(lid, pkg)
            if dec:
                if pkg.get('approval_kind')=='ORDINARY_HUMAN_STATEMENT_REVIEW':
                    out[lid]={'decision':dec,'package':pkg,'ispec':None,'formalization':pkg['human_statement']}
                    continue
                ispec = self.memory._one("SELECT * FROM independent_specs WHERE ispec_id=?",
                                         (pkg["independent_spec"]["ispec_id"],))
                out[lid] = {"decision": dec, "package": pkg, "ispec": ispec,
                            "formalization": json.loads(ispec["formalization"])}
        return out

    def _opens(self, f: dict) -> str:
        return " ".join(["HamiltonianQuantum"] + [o for o in dict.fromkeys(f["lean_opens"]) if o != "HamiltonianQuantum"])

    def render_challenge_block(self, lid: str, a: dict) -> str:
        pkg, dec, ispec, f = a["package"], a["decision"], a["ispec"], a["formalization"]
        if ispec is None:
            return (f"-- BEGIN HQ-APPROVED {lid} r{pkg['revision']} approval={dec['decision_id']} ordinary human statement review\n"
                    f"open {self._opens(f)} in\nset_option autoImplicit false in\ntheorem {self.approved_name(lid)} :\n"
                    f"    {self.challenge_statement(f)} := sorry\n-- END HQ-APPROVED {lid}\n")
        ns = ispec["module"].split(".")[-1]
        return (f"-- BEGIN HQ-APPROVED {lid} r{pkg['revision']} approval={dec['decision_id']} "
                f"package_sha256={dec['package_sha256']} spec={ispec['ispec_id']} module_sha256={ispec['module_sha256']}\n"
                f"namespace HQIndependentSpec.{ns}\nopen {self._opens(f)}\nset_option autoImplicit false in\n"
                f"theorem _root_.{self.approved_name(lid)} :\n    {self.challenge_statement(f)} := sorry\n"
                f"end HQIndependentSpec.{ns}\n-- END HQ-APPROVED {lid}\n")

    def render_approved_module(self, lid: str, a: dict) -> str:
        pkg, dec, ispec, f = a["package"], a["decision"], a["ispec"], a["formalization"]
        if ispec is None:
            mod='.'.join(Path(pkg['candidate_proof_source']['path']).with_suffix('').parts)
            return (f"-- Human-approved ordinary statement; no independent AI spec claimed. {dec['decision_id']}\n"
                    f"import {mod}\nopen {self._opens(f)} in\nset_option autoImplicit false in\n"
                    f"theorem {self.approved_name(lid)} :\n    {self.challenge_statement(f)} := @{pkg['candidate']['theorem']}\n")
        ns = ispec["module"].split(".")[-1]
        cert = pkg["comparison"]["certificate"]
        cand_mod = ".".join(Path(pkg["candidate_proof_source"]["path"]).with_suffix("").parts)
        return (f"-- Generated by the HQRE orchestrator after signed human approval {dec['decision_id']}\n"
                f"-- (lemma {lid} revision {pkg['revision']}, package sha256 {dec['package_sha256']}).\n"
                f"-- Statement: the independently audited specification {ispec['ispec_id']} ({ispec['module']}), not the\n"
                "-- candidate's declaration. Proof: the candidate theorem composed with the kernel-checked comparison\n"
                "-- certificate. Do not edit: regenerated from the signed approval and checked byte-for-byte.\n"
                f"import {cand_mod}\nimport {ispec['module']}\nimport {cert['module']}\n\n"
                f"namespace HQIndependentSpec.{ns}\nopen {self._opens(f)}\nset_option autoImplicit false in\n"
                f"theorem _root_.{self.approved_name(lid)} :\n    {self.challenge_statement(f)} :=\n"
                f"  {cert['namespace']}.forward @{pkg['candidate']['theorem']}\nend HQIndependentSpec.{ns}\n")

    def expected_challenge(self, approvals: dict | None = None) -> tuple[str, dict[str, str], dict]:
        approvals = self.current_approvals() if approvals is None else approvals
        text = self.challenge_path().read_text(encoding="utf-8")
        base = split_challenge(text)[0]
        expected = assemble_challenge(base, [a["ispec"]["module"] for a in approvals.values() if a['ispec']],
                                      [self.render_challenge_block(lid, a) for lid, a in sorted(approvals.items())])
        modules = {lid: self.render_approved_module(lid, a) for lid, a in approvals.items()}
        return expected, modules, approvals

    def generate_challenge(self) -> dict:
        """(Re)generate the approved statements of verification/HQChallenge.lean and the approved solution
        modules from the currently VALID signed approvals. The hand-written base is never changed."""
        path = self.challenge_path()
        before = path.read_text(encoding="utf-8")
        expected, modules, approvals = self.expected_challenge()
        if expected != before:
            path.write_text(expected, encoding="utf-8")
        for lid, text in modules.items():
            p = self.approved_path(lid)
            p.parent.mkdir(parents=True, exist_ok=True)
            if not p.exists() or p.read_text(encoding="utf-8") != text:
                p.write_text(text, encoding="utf-8")
        problems = self.challenge_integrity(approvals)
        for lid, a in approvals.items():
            spec = self.memory.frozen_spec(a["package"]["frozen_spec"]["spec_id"])
            self.specs.record(lid, "CHALLENGE_GENERATED", FAIL if problems else PASS,
                              {"challenge_theorem": self.approved_name(lid), "approval": a["decision"]["decision_id"],
                               "statement_source": a["ispec"]["ispec_id"] if a['ispec'] else 'ordinary human-reviewed exact type', "problems": problems[:6]},
                              self.specs.bindings(lid, spec=spec, candidate=a["package"]["candidate"]["theorem"],
                                                  ispec=a["ispec"], audit_id=a["decision"]["decision_id"]))
        return {"path": str(path), "changed": expected != before, "approved": sorted(approvals), "problems": problems}

    def challenge_integrity(self, approvals: dict | None = None) -> list[str]:
        probs = []
        text = self.challenge_path().read_text(encoding="utf-8")
        expected, modules, approvals = self.expected_challenge(approvals)
        if text != expected:
            probs.append("generated regions of the challenge file do not match the currently valid signed approvals "
                         "(hand edit, or an approval became invalid: run --verify / --approve to regenerate)")
        base = split_challenge(text)[0]
        from agents.verifier import declared_theorems
        prefix = self.acfg.get("approved_namespace", "HamiltonianQuantum.Research.Approved") + "."
        if any(n.startswith(prefix) for n in declared_theorems(base)):
            probs.append("the hand-written part of the challenge declares approved-research names")
        for m in re.findall(r"^\s*import\s+(\S+)", text, re.M):
            if m.split(".")[0] in ("HQResearch", "HQApproved", "HQComparisons", "HQSpecBridges"):
                probs.append(f"challenge imports proof/candidate module {m} (isolation violated)")
        for lid, mtext in modules.items():
            p = self.approved_path(lid)
            if not p.is_file() or p.read_text(encoding="utf-8") != mtext:
                probs.append(f"approved solution module {p.relative_to(self.root)} missing or modified")
        for a in approvals.values():
            if self.challenge_statement(a["formalization"]) not in text:
                probs.append(f"{a['package']['lemma_id']}: challenge statement differs from the approved specification")
        return probs

    def challenge_spec_check(self, approvals: dict | None = None) -> dict:
        """Lean check that each generated challenge statement IS the approved independent specification:
        `type_of% @<challenge theorem> = HQIndependentSpec.S_….statement := rfl` (kernel-checked; the
        sorry-proof of the challenge theorem is not referenced)."""
        approvals = self.current_approvals() if approvals is None else approvals
        if not approvals:
            return {"ok": True, "results": {}}
        imports = [self.cfg["lean"]["challenge_module"]] + sorted({a["ispec"]["module"] for a in approvals.values() if a['ispec']})
        pairs = []
        for lid, a in sorted(approvals.items()):
            if a['ispec'] is None:
                pairs.append((lid,f'HQChallengeSpecCheck.{lid}',self.approved_name(lid),'('+a['formalization']['lean_statement']+')'))
                continue
            ns = a["ispec"]["module"].split(".")[-1]
            pairs.append((lid, f"HQChallengeSpecCheck.{lid}", self.approved_name(lid), f"HQIndependentSpec.{ns}.statement"))
        body = "".join(f"theorem {n} : (type_of% @{c}) = {s} := rfl\n" for _, n, c, s in pairs)
        names = ", ".join(f"`{n}" for _, n, _, _ in pairs)
        text = ("-- Generated by the HQRE orchestrator: challenge statement = approved specification (rfl).\n"
                + "".join(f"import {m}\n" for m in imports) + "\n" + body + "\nopen Lean Elab Command in\n"
                "#eval show CommandElabM Unit from do\n  let env ← getEnv\n"
                f"  for n in ([{names}] : List Name) do\n    match env.find? n with\n"
                "    | none => IO.println (\"HQCHK \" ++ (Json.mkObj [(\"name\", toJson n.toString), (\"found\", toJson false)]).compress)\n"
                "    | some _ =>\n      let axs ← liftCoreM (collectAxioms n)\n"
                "      IO.println (\"HQCHK \" ++ (Json.mkObj [(\"name\", toJson n.toString), (\"found\", toJson true),\n"
                "        (\"axioms\", toJson (axs.map (·.toString)))]).compress)\n")
        out = self.root / self.cfg["lean"]["export_dir"] / "comparisons"
        out.mkdir(parents=True, exist_ok=True)
        path = out / "ChallengeSpecCheck.lean"
        path.write_text(text, encoding="utf-8")
        v = self.specs.verifier
        r = v._run([v.lake, "env", "lean", str(path)], timeout=int(self.cfg["lean"].get("check_timeout_seconds", 1800)))
        found = {}
        for line in r.stdout.splitlines():
            if line.startswith("HQCHK "):
                d = json.loads(line[6:])
                found[d["name"]] = d
        permitted = set(self.cfg["lean"]["permitted_axioms"])
        results = {}
        for lid, n, _, _ in pairs:
            d = found.get(n) or {}
            ax = set(d.get("axioms", []))
            results[lid] = bool(d.get("found") and "sorryAx" not in ax and ax <= permitted)
        return {"ok": all(results.values()), "results": results, "path": str(path)}

    # ------------------------------------------------------------------ promotion / full verification
    def promotion_check(self, lid: str, formal_ok: bool, spec_check: dict | None = None) -> tuple[bool, list[str]]:
        reasons = []
        try:
            pkg = self.package(lid)
        except SpecError as exc:
            return False, [f"verification package unavailable: {exc}"]
        dec, probs = self.valid_approval(lid, pkg)
        if not dec:
            reasons.append("no valid signed human approval for the current package: " + "; ".join(probs[:4]))
        reasons += self.challenge_integrity()
        if spec_check is not None and not spec_check.get("results", {}).get(lid, False):
            reasons.append("Lean check `challenge statement = approved specification` did not pass")
        if not formal_ok:
            reasons.append("the approved theorem did not pass every mandatory stage of --verify --full")
        # Scientific expert review is independent and optional; it is not the PI signature
        # and does not gate internal technical certification (unified workflow policy).
        return not reasons, reasons

    def record_full_verification(self, lid: str, rep, passed: dict[str, bool], ok: bool, reasons: list[str],
                                 spec_check: dict | None) -> None:
        try:
            pkg = self.package(lid)
        except SpecError:
            pkg = None
        spec = self.memory.active_spec(lid)
        ispec = self.specs.active_ispec(lid)
        dec = self._latest(lid, ("APPROVE",))
        b = self.specs.bindings(lid, spec=spec, candidate=pkg["candidate"]["theorem"] if pkg else None, ispec=ispec,
                                audit_id=dec["decision_id"] if dec else None)
        name = self.approved_name(lid)

        def stage(s: str) -> tuple[str, str]:
            st = rep.stage(s)
            if st is None:
                return UNRESOLVED, "not run"
            return (PASS if st.ok else (UNRESOLVED if st.ok is None else FAIL)), st.detail

        sm = rep.stage("statement_match")
        justified = name in set((sm.data if sm else {}).get("justified", []))
        dcl = next((d for d in rep.declarations if d.get("name") == name), {})
        for check, (res, detail) in {
            "FULL_KERNEL_REPLAY": stage("kernel_replay"),
            "FULL_AXIOM_AUDIT": (PASS if dcl.get("approved") else FAIL,
                                 f"{name}: axioms {dcl.get('axioms')}" if dcl else f"{name}: not audited"),
            "CHALLENGE_MATCHED": (PASS if justified else FAIL, f"{name} justified by con-leche --compare: {justified}"),
            "EXTERNAL_KERNELS": stage("external_kernels"),
            "COMPARATOR": stage("comparator"),
        }.items():
            self.specs.record(lid, check, res, {"detail": detail, "note": "export alone is not verification"}, b)
        dec_ok, aprobs = self.valid_approval(lid, pkg) if pkg else (None, ["verification package unavailable"])
        integrity = ([] if dec_ok else aprobs) + self.challenge_integrity()
        if spec_check is not None and not spec_check.get("results", {}).get(lid, False):
            integrity.append("Lean check `challenge statement = approved specification` did not pass")
        self.specs.record(lid, "APPROVED_ARTIFACT_INTEGRITY", FAIL if integrity else PASS,
                          {"problems": integrity, "challenge_spec_check": (spec_check or {}).get("results", {}).get(lid)}, b)
        self.specs.record(lid, "FULL_VERIFICATION", PASS if ok else FAIL, {"passed": passed, "reasons": reasons[:10]}, b)

    # ------------------------------------------------------------------ views
    def pending(self) -> dict:
        out = {"awaiting_approval": [], "approved_awaiting_verification": [], "awaiting_expert_review": [],
               "rejected": [], "invalidated": [], "not_ready": []}
        for lemma in self.memory.lemmas():
            lid = lemma["id"]
            if not LEMMA_RE.match(lid) or lemma["status"] in ("REJECTED", "CONJECTURE", "UNDER_REVIEW"):
                continue
            try:
                pkg = self.package(lid)
            except SpecError as exc:
                if lemma["status"] == "FORMALIZATION_PENDING" or self.memory.decisions(lid):
                    out["not_ready"].append({"lemma_id": lid, "status": lemma["status"], "reason": str(exc)[:300]})
                continue
            sha = package_sha(pkg)
            row = {"lemma_id": lid, "revision": pkg["revision"], "package_sha256": sha, "critical": pkg["critical"],
                   "title": lemma["title"], "status": lemma["status"]}
            last = self._latest(lid, ("APPROVE", "REJECT"))
            if last and last["decision"] == "REJECT" and last["package_sha256"] == sha:
                out["rejected"].append(dict(row, reason=last["reason"], decision_id=last["decision_id"]))
                continue
            dec, probs = self.valid_approval(lid, pkg)
            if dec:
                if pkg["critical"] and not self.valid_expert_review(lid, pkg)[0]:
                    out["awaiting_expert_review"].append(dict(row, decision_id=dec["decision_id"]))
                if lemma["status"] != "FORMALLY_VERIFIED":
                    out["approved_awaiting_verification"].append(dict(row, decision_id=dec["decision_id"]))
            else:
                if last and last["decision"] == "APPROVE":
                    out["invalidated"].append(dict(row, reason="; ".join(probs[:3])))
                out["awaiting_approval"].append(row)
        return out

    def unsupported_statuses(self) -> list[dict]:
        """Research lemmas whose FORMALLY_VERIFIED status is not backed by a valid signed approval
        (e.g. a direct database edit by a same-user process): detection, re-checked against the
        trust anchor every time."""
        out = []
        for lemma in self.memory.lemmas("FORMALLY_VERIFIED"):
            if not LEMMA_RE.match(lemma["id"]):
                continue
            dec, probs = self.valid_approval(lemma["id"])
            if not dec:
                out.append({"lemma_id": lemma["id"], "problems": probs[:3]})
        return out

    def checkpoint_lines(self) -> list[str]:
        lines = []
        for d in self.memory.decisions(decision="REJECT")[-5:]:
            lines.append(f"- HUMAN REJECTION of {d['lemma_id']} r{d['revision']}: {sanitize(d['reason'] or '', 400)}")
        return lines

    # ------------------------------------------------------------------ inspection report
    def _definition_notes(self, texts: list[str]) -> list[str]:
        p = self.specs.definitions_path()
        if not p.is_file():
            return []
        src = p.read_text(encoding="utf-8")
        lines = src.splitlines()
        out = []
        blob = "\n".join(texts)
        for i, line in enumerate(lines):
            m = re.match(r"^\s*(?:noncomputable\s+)?(?:def|abbrev)\s+([A-Za-z_][\w'.]*)", line)
            if not m or not re.search(rf"(?<![\w.]){re.escape(m.group(1))}(?![\w'])", blob):
                continue
            j, doc = i - 1, []
            if j >= 0 and lines[j].strip().endswith("-/"):
                while j >= 0:
                    doc.insert(0, lines[j])
                    if "/--" in lines[j]:
                        break
                    j -= 1
            k, body = i, [line]
            while k + 1 < len(lines) and lines[k + 1].startswith((" ", "\t")) and lines[k + 1].strip():
                k += 1
                body.append(lines[k])
            out.append("\n".join(doc + body))
        return out

    def inspect(self, lid: str, revision: int | None = None) -> dict:
        if not LEMMA_RE.match(lid or ""):
            raise ApprovalError(f"invalid lemma id {lid!r}")
        lemma = self.memory.get_lemma(lid)
        if not lemma:
            raise ApprovalError(f"unknown lemma {lid}")
        st = self.specs.status_of(lid)
        spec, ispec, checks = st["spec"], st["ispec"], st["checks"]
        latest = self.memory.latest_revision(lid)
        cur_rev = latest["revision"] if latest else None
        rev_row = self.memory._one("SELECT * FROM lemma_revisions WHERE lemma_id=? AND revision=?",
                                   (lid, revision if revision is not None else cur_rev))
        proposal = json.loads(rev_row["proposal"]) if rev_row else {}
        try:
            pkg, pkg_err = self.package(lid, revision), None
        except SpecError as exc:
            pkg, pkg_err = None, str(exc)
        c = json.loads(spec["content"]) if spec else {}
        f = json.loads(ispec["formalization"]) if ispec else None
        m = checks.get("INDEPENDENT_SPEC_MATCHED")
        cand = m["candidate"] if m else None
        cpath = self.specs.candidate_path(lemma)
        decl = extract_declaration(cpath.read_text(encoding="utf-8"), cand) if cpath and cand else None
        ax = checks.get("AXIOM_AUDITED")
        ax_d = ax["detail"] if ax and isinstance(ax["detail"], dict) else {}
        L: list[str] = []
        add = L.append
        add(f"# Inspection report — {lid}: {lemma['title']}\n")
        add(f"Generated {_now()} by the HQRE orchestrator for a HUMAN reviewer. Nothing in this report is approval; "
            "AI reviews and audits are not proofs.\n")
        add(f"* verification status: **{lemma['status']}** · revision shown: r{revision if revision is not None else cur_rev}"
            f" (current r{cur_rev})" + (" — **NOT the current revision: Lean artifacts below belong to the current one**"
                                         if revision is not None and revision != cur_rev else ""))
        add(f"* critical: {st['critical'] or 'no'}")
        add(f"* automated checks: {'AUTOMATED_VERIFICATION_PASSED' if st['automated_passed'] else 'not passed'}"
            + ("" if st["automated_passed"] else " — " + "; ".join(self.readiness(lid))))
        add("\n## 1. Original mathematical claim (frozen)\n")
        if spec:
            add(f"`{spec['spec_id']}` (sha256 `{spec['sha256']}`), frozen {spec['created_at']}, origin "
                f"`{json.loads(spec['origin']).get('kind')}`, reason: {spec['reason']}\n")
            add("> " + c["informal_claim"].replace("\n", "\n> ") + "\n")
            if st["drift"]:
                add(f"**Drift:** revision {json.loads(st['drift'][0]['detail'])['revision']} states the claim differently: "
                    f"{json.loads(st['drift'][0]['detail'])['differences']}. The frozen claim above remains the target.\n")
            if proposal and _one_line(proposal.get("statement")) != _one_line(c.get("informal_claim")):
                add("Statement of the shown revision (differs from the frozen claim):\n\n> "
                    + str(proposal.get("statement")).replace("\n", "\n> ") + "\n")
        else:
            add("_No frozen specification (run --freeze-spec)._\n")
        add("\n## 2. Mathematical notation and approved definitions\n")
        if c.get("indexing_conventions"):
            add(f"Indexing conventions (frozen): {c['indexing_conventions']}\n")
        for d in c.get("definitions") or []:
            add(f"* {d['name']}: {d['meaning']}")
        notes = self._definition_notes([c.get("informal_claim", ""), (decl or {}).get("text", ""),
                                        (f or {}).get("lean_statement", ""),
                                        " ".join(h["lean"] for h in (f or {}).get("lean_helper_definitions", []))])
        if notes:
            add("Approved Lean definitions used (HamiltonianQuantum/Definitions.lean):\n\n```lean\n" + "\n\n".join(notes) + "\n```\n")
        add("\n## 3. Assumptions and quantifiers\n")
        add("Frozen hypotheses:" + ("".join(f"\n* ({h['kind']}) {h['text']}" for h in c.get("hypotheses", [])) or " none stated separately"))
        add(f"\nFrozen domains/quantifiers: {c.get('domains_and_quantifiers') or '_not stated separately in the frozen claim_'}")
        if c.get("convergence_requirements"):
            add("Frozen convergence requirements:" + "".join(f"\n* {x}" for x in c["convergence_requirements"]))
        if f:
            add(f"\nIndependent auditor's reading — quantifiers/domains: {f['quantifiers_and_domains']}")
            add("Independent auditor's hypotheses:" + ("".join(f"\n* {h}" for h in f["hypotheses"]) or " none"))
            add("Independent auditor's convergence requirements:" + ("".join(f"\n* {h}" for h in f["convergence_requirements"]) or " none"))
        add("\n## 4. Intended conclusion\n")
        add(f"Frozen: {c.get('conclusion') or '_not stated separately (see the claim)_'}")
        if f:
            add(f"\nIndependent auditor: {f['conclusion']}")
        add("\n## 5. Candidate Lean theorem (extracted verbatim; not copied anywhere)\n")
        if decl and cpath:
            add(f"`{cand}` — {cpath.relative_to(self.root)}:{decl['line']}\n\n```lean\n{decl['text']}\n```\n")
            if ax_d.get("type"):
                add(f"Elaborated statement (Lean pretty-printer):\n\n```lean\n{ax_d['type']}\n```\n")
        else:
            add("_No candidate theorem recorded (run --compare-spec with --candidate)._\n")
        add("\n## 6. Independent Lean specification (DeepSeek statement audit — AI)\n")
        if ispec and f:
            add(f"`{ispec['ispec_id']}` from `{ispec['audit_id']}`, module `{ispec['module']}` (sha256 `{ispec['module_sha256']}`)\n")
            add(f"Restatement: {f['informal_restatement']}\n")
            helpers = "\n\n".join(h["lean"].strip() for h in f["lean_helper_definitions"])
            add("```lean\n" + (helpers + "\n\n" if helpers else "") + "abbrev statement : Prop :=\n  "
                + self.challenge_statement(f).replace("\n    ", "\n  ") + "\n```\n")
            if f["formalization_notes"]:
                add(f"Auditor's notes: {f['formalization_notes']}\n")
        else:
            add("_No current independent specification._\n")
        add("\n## 7. Formal specification comparison and verification checks\n")
        if m and isinstance(m["detail"], dict):
            md = m["detail"]
            add(f"**{md.get('outcome')}** — {md.get('reason')}  \nforward (Cand → Spec): {md.get('forward')} · backward "
                f"(Spec → Cand): {md.get('backward')} · definitional equality: {md.get('defeq')} · fixed automation: "
                f"{', '.join(md.get('automation', []))}" + (f" · bridge: {md['bridge']}" if md.get("bridge") else ""))
            for w in md.get("warnings", []):
                add(f"* warning: {w}")
            if md.get("certificate"):
                add(f"* certificate (kernel-replayed): `{md['certificate']['module']}`")
        add("\n| check | result | valid | recorded | notes |\n|---|---|---|---|---|")
        for name in ("FORMALIZATION_PENDING", "AI_STATEMENT_AUDITED", "AXIOM_AUDITED", "KERNEL_VERIFIED",
                     "INDEPENDENT_SPEC_MATCHED", "AUTOMATED_VERIFICATION_PASSED", "HUMAN_REVIEW_PENDING",
                     "EXPERT_REVIEW_PENDING", "CHALLENGE_GENERATED", "FULL_VERIFICATION"):
            ch = checks.get(name)
            if ch:
                add(f"| {name} | {ch['result']} | {'yes' if ch['valid'] else 'NO'} | {ch['created_at']} | "
                    f"{'; '.join(ch['problems'])[:160]} |")
        add("\n## 8. Relevant definitions and dependencies\n")
        add("Frozen dependencies:" + ("".join(f"\n* {d}" for d in c.get("dependencies", [])) or " none"))
        if pkg:
            add("\nDependency versions (sha256): " + ", ".join(f"{k}=`{(v or 'missing')[:12]}`"
                                                             for k, v in pkg["dependency_versions"].items()))
        add("\n## 9. Internal adversarial review (Claude — reused, not re-invoked)\n")
        reviews = [r for r in self.memory.reviews(lid) if r["revision"] == cur_rev]
        if reviews:
            rv = reviews[-1]["review"]
            add(f"Revision r{cur_rev}: **{rv['verdict']}** — {rv.get('summary', '')}")
            for o in rv.get("objections", []):
                add(f"* [{o.get('severity')}] {o.get('issue')}")
        else:
            older = self.memory.reviews(lid)
            add("_No internal review of the current revision_" + (f" (latest is for r{older[-1]['revision']}; the theorem "
                                                                   "revision changed, so it is not reused)." if older else "."))
        add("\n## 10. External audits (DeepSeek — AI, not approval)\n")
        for a in self.memory.external_audits(lid):
            if a["status"] != "IMPORTED" or not a.get("report"):
                continue
            r = json.loads(a["report"])
            if a.get("kind") == "STATEMENT_AUDIT":
                add(f"Statement audit `{a['audit_id']}`:\n\n```\n{statement_findings_text(r)}\n```\n")
            else:
                add(f"Proof audit `{a['audit_id']}` (r{a['revision']}):\n\n```\n{self.specs.ext.findings_text(a)}\n```\n")
        add("\n## 11. Remaining mathematical obligations\n")
        obl = []
        for a in self.memory.external_audits(lid):
            if a.get("report") and a.get("kind") != "STATEMENT_AUDIT":
                obl += [f"[{o['severity']}] {o['description']} (external audit {a['audit_id']})"
                        for o in json.loads(a["report"]).get("unresolved_obligations", [])]
        if reviews:
            obl += [f"[{o.get('severity')}] {o.get('issue')} (internal review)" for o in reviews[-1]["review"].get("objections", [])
                    if o.get("severity") in ("fatal", "major")]
        ob = self.memory.get_obligation(lemma.get("obligation_id") or "")
        if ob:
            obl.append(f"obligation {ob['id']} is {ob['status']}" + (f": {ob['obstruction']}" if ob.get("obstruction") else ""))
        gaps = self.root / "audits" / lid / "REMAINING_GAPS.txt"
        if gaps.is_file():
            obl.append("audits/" + lid + "/REMAINING_GAPS.txt:\n" + "\n".join(gaps.read_text(encoding="utf-8").splitlines()[:30]))
        add("".join(f"\n* {sanitize(o, 3000)}" for o in obl) or "_none recorded_")
        add("\n## 12. Verification limitations\n")
        add("".join(f"\n* {x}" for x in LIMITATIONS))
        add("\n## 13. Approval scope\n")
        paths = {}
        if pkg:
            sha = package_sha(pkg)
            stem = f"{lid}-r{pkg['revision']}-{sha[:12]}"
            msg = self.message("APPROVE", sha, lid, pkg["revision"], pkg["infrastructure_version"])
            emsg = self.message("EXPERT_REVIEW", sha, lid, pkg["revision"], pkg["infrastructure_version"])
            add(f"`--approve {lid} --revision {pkg['revision']}` signs package **{sha}**, binding:\n")
            add("| artifact | sha256 / value |\n|---|---|")
            for k, v in (("frozen claim", pkg["frozen_spec"]["sha256"]),
                         ("candidate declaration", pkg["candidate"]["declaration_sha256"]),
                         ("candidate elaborated statement", pkg["candidate"]["elaborated_statement_sha256"]),
                         ("candidate proof source", pkg["candidate_proof_source"]["sha256"]),
                         ("independent specification module", (pkg["independent_spec"] or {}).get('module_sha256','NOT_APPLICABLE: ordinary human statement review')),
                         ("comparison certificate", (pkg["comparison"]["certificate"] or {}).get('sha256','NOT_APPLICABLE')),
                         ("definitions", pkg["definitions"]["sha256"]),
                         ("statement audit report", (pkg["audit_reports"]["statement_audit"] or {}).get('report_sha256','NOT_APPLICABLE')),
                         ("verification configuration", pkg["verification_configuration_sha256"]),
                         ("infrastructure version", pkg["infrastructure_version"]),
                         ("approved specification files", pkg["approved_specifications_version"])):
                add(f"| {k} | `{v}` |")
            add(f"\nAfter approval the orchestrator generates, in `{self.cfg['lean']['challenge_file']}`, the theorem "
                f"`{self.approved_name(lid)}` whose statement is the independent specification above (not the candidate "
                "declaration), proved there by `sorry` (challenge, isolated), and the solution module "
                f"`{self.approved_path(lid).relative_to(self.root)}`; `--verify --full` then checks everything.\n")
            add("Exact message signed by `--approve` (namespace `hq-human-approval`):\n\n```\n" + msg + "```\n")
            if pkg["critical"]:
                add("CRITICAL: an independent expert signs this message with a key restricted to "
                    "`namespaces=\"hq-expert-review\"` (`ssh-keygen -Y sign -n hq-expert-review -f KEY FILE`), then "
                    f"`--expert-review {lid} --signature FILE.sig`:\n\n```\n{emsg}```\n")
            adir = self.state_dir("approvals")
            for suffix, content in ((".package.json", json.dumps(pkg, indent=2, ensure_ascii=False) + "\n"),
                                    (".approve.msg", msg), (".expert.msg", emsg)):
                (adir / (stem + suffix)).write_text(content, encoding="utf-8")
                paths[suffix] = str(adir / (stem + suffix))
        else:
            add(f"**Not ready for approval:** {pkg_err}\n")
            stem = f"{lid}-r{cur_rev}-not-ready"
        report = "\n".join(L) + "\n"
        rp = self.state_dir("inspections") / f"{stem}.md"
        rp.write_text(report, encoding="utf-8")
        paths["report"] = str(rp)
        return {"text": report, "package": pkg, "package_error": pkg_err, "paths": paths}
