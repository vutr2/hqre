"""Persistent research memory (SQLite)."""
from __future__ import annotations

import json
import sqlite3
import uuid
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterable

from core.problem import load_problem
from core.protocol import LEMMA_STATUSES, VERDICTS

# Individually recorded verification checks (statement auditing, human approval, full verification).
# FORMALLY_VERIFIED is deliberately absent: it is a lemma status reachable only through signed human
# approval + the full Lean pipeline, never a record that a component can write.
VERIFICATION_CHECKS = (
    "FORMALIZATION_PENDING", "KERNEL_VERIFIED", "AXIOM_AUDITED", "AI_STATEMENT_AUDITED", "INDEPENDENT_SPEC_MATCHED",
    "AUTOMATED_VERIFICATION_PASSED", "HUMAN_REVIEW_PENDING", "EXPERT_REVIEW_PENDING", "CHALLENGE_GENERATED",
    "FULL_KERNEL_REPLAY", "FULL_AXIOM_AUDIT", "CHALLENGE_MATCHED", "EXTERNAL_KERNELS", "COMPARATOR",
    "APPROVED_ARTIFACT_INTEGRITY", "FULL_VERIFICATION",
)

SCHEMA = """
PRAGMA foreign_keys = ON;
CREATE TABLE IF NOT EXISTS sessions (
    id TEXT PRIMARY KEY, created_at TEXT NOT NULL, updated_at TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'ACTIVE', focus_obligation TEXT,
    researcher_thread TEXT, reviewer_session TEXT,
    rounds_completed INTEGER NOT NULL DEFAULT 0, notes TEXT
);
CREATE TABLE IF NOT EXISTS messages (
    id INTEGER PRIMARY KEY AUTOINCREMENT, session_id TEXT NOT NULL REFERENCES sessions(id),
    round INTEGER NOT NULL, sender TEXT NOT NULL, type TEXT NOT NULL,
    content TEXT NOT NULL, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS obligations (
    id TEXT PRIMARY KEY, title TEXT NOT NULL, statement TEXT NOT NULL,
    priority INTEGER NOT NULL DEFAULT 100, status TEXT NOT NULL DEFAULT 'OPEN',
    obstruction TEXT, created_at TEXT NOT NULL, updated_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS lemmas (
    id TEXT PRIMARY KEY, obligation_id TEXT REFERENCES obligations(id),
    session_id TEXT, title TEXT NOT NULL, statement TEXT NOT NULL,
    classification TEXT, status TEXT NOT NULL,
    lean_module TEXT, lean_theorems TEXT, created_at TEXT NOT NULL, updated_at TEXT NOT NULL,
    CHECK (status IN ({statuses}))
);
CREATE TABLE IF NOT EXISTS lemma_revisions (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT NOT NULL REFERENCES lemmas(id),
    revision INTEGER NOT NULL, proposal TEXT NOT NULL, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS assumptions (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT NOT NULL REFERENCES lemmas(id),
    revision INTEGER NOT NULL, text TEXT NOT NULL, kind TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS reviews (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT NOT NULL REFERENCES lemmas(id),
    revision INTEGER NOT NULL, verdict TEXT NOT NULL, review TEXT NOT NULL,
    created_at TEXT NOT NULL, CHECK (verdict IN ({verdicts}))
);
CREATE TABLE IF NOT EXISTS counterexamples (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT NOT NULL REFERENCES lemmas(id),
    text TEXT NOT NULL, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS lean_results (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT, target TEXT NOT NULL,
    stage TEXT NOT NULL, ok INTEGER NOT NULL, detail TEXT NOT NULL, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS axiom_dependencies (
    id INTEGER PRIMARY KEY AUTOINCREMENT, declaration TEXT NOT NULL, kind TEXT NOT NULL,
    axioms TEXT NOT NULL, approved INTEGER NOT NULL, checked_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS context_log (
    id INTEGER PRIMARY KEY AUTOINCREMENT, session_id TEXT, round INTEGER, agent TEXT NOT NULL,
    conversation_id TEXT NOT NULL, chunk_id TEXT NOT NULL, created_at TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS context_log_conv ON context_log(conversation_id);
CREATE TABLE IF NOT EXISTS agent_usage (
    id INTEGER PRIMARY KEY AUTOINCREMENT, session_id TEXT, round INTEGER, agent TEXT NOT NULL,
    call TEXT NOT NULL, model TEXT, context_mode TEXT, context_chars INTEGER, context_tokens_est INTEGER,
    input_tokens INTEGER, cached_input_tokens INTEGER, output_tokens INTEGER, raw TEXT, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS external_audits (
    audit_id TEXT PRIMARY KEY, lemma_id TEXT NOT NULL, revision INTEGER NOT NULL, status TEXT NOT NULL,
    critical INTEGER NOT NULL DEFAULT 0, critical_reason TEXT, workspace TEXT NOT NULL,
    request_path TEXT NOT NULL, request_sha256 TEXT NOT NULL, snapshot_path TEXT NOT NULL,
    snapshot_hash TEXT NOT NULL, manifest TEXT NOT NULL, source_hashes TEXT NOT NULL,
    created_at TEXT NOT NULL, imported_at TEXT, report TEXT, report_path TEXT, report_sha256 TEXT,
    overall_verdict TEXT, notes TEXT
);
CREATE INDEX IF NOT EXISTS external_audits_lemma ON external_audits(lemma_id, revision);
CREATE TABLE IF NOT EXISTS external_audit_events (
    id INTEGER PRIMARY KEY AUTOINCREMENT, audit_id TEXT, event TEXT NOT NULL, detail TEXT NOT NULL,
    created_at TEXT NOT NULL
);
-- Independent statement auditing (frozen specifications, verification records with bindings).
CREATE TABLE IF NOT EXISTS frozen_specs (
    spec_id TEXT PRIMARY KEY, lemma_id TEXT NOT NULL, version INTEGER NOT NULL, content TEXT NOT NULL,
    sha256 TEXT NOT NULL, status TEXT NOT NULL, origin TEXT NOT NULL, supersedes TEXT, reason TEXT,
    critical INTEGER NOT NULL DEFAULT 0, critical_reason TEXT, created_at TEXT NOT NULL,
    UNIQUE (lemma_id, version), CHECK (status IN ('ACTIVE','SUPERSEDED'))
);
CREATE TABLE IF NOT EXISTS spec_events (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT, spec_id TEXT, event TEXT NOT NULL,
    detail TEXT NOT NULL, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS independent_specs (
    ispec_id TEXT PRIMARY KEY, audit_id TEXT NOT NULL, lemma_id TEXT NOT NULL, spec_id TEXT NOT NULL,
    spec_sha256 TEXT NOT NULL, environment_sha256 TEXT NOT NULL, module TEXT NOT NULL, module_path TEXT NOT NULL,
    module_sha256 TEXT NOT NULL, formalization TEXT NOT NULL, status TEXT NOT NULL, created_at TEXT NOT NULL,
    notes TEXT, CHECK (status IN ('ACTIVE','STALE','INVALID'))
);
CREATE TABLE IF NOT EXISTS verification_records (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT NOT NULL, check_name TEXT NOT NULL,
    result TEXT NOT NULL, detail TEXT NOT NULL, spec_id TEXT, spec_sha256 TEXT, candidate TEXT,
    candidate_statement_sha256 TEXT, proof_source_sha256 TEXT, definitions_sha256 TEXT,
    dependency_versions TEXT, lean_version TEXT, mathlib_commit TEXT, infra_version TEXT,
    audit_id TEXT, ispec_id TEXT, created_at TEXT NOT NULL, invalidated_at TEXT, invalidation_reason TEXT,
    CHECK (check_name IN ({checks})),
    CHECK (result IN ('PASS','FAIL','UNRESOLVED','PENDING'))
);
CREATE INDEX IF NOT EXISTS verification_records_lemma ON verification_records(lemma_id, check_name);
CREATE TABLE IF NOT EXISTS infra_versions (
    id INTEGER PRIMARY KEY AUTOINCREMENT, infra_version TEXT NOT NULL, specs_version TEXT NOT NULL,
    files TEXT NOT NULL, reason TEXT NOT NULL, signed INTEGER NOT NULL DEFAULT 0, decision_id TEXT,
    authorized_at TEXT NOT NULL
);
-- Signed human decisions (approval / rejection / expert review / infrastructure authorization).
-- A row here is NOT trusted by itself: its SSH signature is re-verified against the human-held
-- trust anchor (~/.hq-approval/allowed_signers) and its package digest is recomputed every time it is used.
CREATE TABLE IF NOT EXISTS human_decisions (
    decision_id TEXT PRIMARY KEY, lemma_id TEXT, revision INTEGER, decision TEXT NOT NULL, package TEXT,
    package_sha256 TEXT, message TEXT NOT NULL, signature TEXT NOT NULL, namespace TEXT NOT NULL,
    signer TEXT, signer_fingerprint TEXT, reason TEXT, created_at TEXT NOT NULL,
    CHECK (decision IN ('APPROVE','REJECT','EXPERT_REVIEW','INFRA_AUTHORIZATION'))
);
CREATE TABLE IF NOT EXISTS rejected_directions (
    id INTEGER PRIMARY KEY AUTOINCREMENT, title TEXT NOT NULL, reason TEXT NOT NULL,
    source_lemma TEXT, created_at TEXT NOT NULL
);
-- Additive unified-workflow migration. Original research/history rows are preserved.
CREATE TABLE IF NOT EXISTS spec_compilations (
    id INTEGER PRIMARY KEY AUTOINCREMENT, ispec_id TEXT NOT NULL,
    result TEXT NOT NULL, bindings TEXT NOT NULL, evidence TEXT NOT NULL, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS audit_corrections (
    audit_id TEXT PRIMARY KEY, parent_audit_id TEXT NOT NULL, parent_ispec_id TEXT NOT NULL,
    compilation_id INTEGER NOT NULL, created_at TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS technical_certificates (
    id INTEGER PRIMARY KEY AUTOINCREMENT, lemma_id TEXT NOT NULL, input_hash TEXT NOT NULL,
    inputs TEXT NOT NULL, evidence TEXT NOT NULL, result TEXT NOT NULL,
    created_at TEXT NOT NULL, stale_reason TEXT
);
CREATE TABLE IF NOT EXISTS dependency_edges (
    source TEXT NOT NULL, target TEXT NOT NULL, kind TEXT NOT NULL,
    PRIMARY KEY(source,target,kind)
);
CREATE TABLE IF NOT EXISTS approval_batches (
    batch_id TEXT PRIMARY KEY, package TEXT NOT NULL, package_sha256 TEXT NOT NULL,
    message TEXT NOT NULL, signature TEXT, signer TEXT, signer_fingerprint TEXT,
    created_at TEXT NOT NULL, signed_at TEXT
);
""".format(
    statuses=",".join(f"'{s}'" for s in LEMMA_STATUSES),
    verdicts=",".join(f"'{v}'" for v in VERDICTS),
    checks=",".join(f"'{c}'" for c in VERIFICATION_CHECKS),
)

def _now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


class ResearchMemory:
    def __init__(self, path: str | Path):
        self.path = Path(path)
        if str(path) != ":memory:":
            self.path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(path))
        self.conn.row_factory = sqlite3.Row
        self.conn.executescript(SCHEMA)
        # additive migration (never rebuilds tables): external-audit dimension of a lemma,
        # kept separate from its verification status so an audit can never promote a lemma
        cols = {r[1] for r in self.conn.execute("PRAGMA table_info(lemmas)")}
        if "external_audit_status" not in cols:
            self.conn.execute("ALTER TABLE lemmas ADD COLUMN external_audit_status TEXT")
        # statement audits share the external-audit table; older rows (kind NULL) are proof audits
        acols = {r[1] for r in self.conn.execute("PRAGMA table_info(external_audits)")}
        for col in ("kind", "spec_id", "spec_sha256"):
            if col not in acols:
                self.conn.execute(f"ALTER TABLE external_audits ADD COLUMN {col} TEXT")
        self.conn.commit()

    def close(self) -> None:
        self.conn.close()

    def add_spec_compilation(self, ispec_id: str, result: str, bindings: dict, evidence: dict) -> int:
        return self._exec("INSERT INTO spec_compilations (ispec_id,result,bindings,evidence,created_at) VALUES (?,?,?,?,?)",
                          (ispec_id, result, json.dumps(bindings, sort_keys=True), json.dumps(evidence), _now())).lastrowid

    def spec_compilations(self, ispec_id: str) -> list[dict]:
        return self._all("SELECT * FROM spec_compilations WHERE ispec_id=? ORDER BY id", (ispec_id,))

    # ---- helpers ----
    def _exec(self, sql: str, args: Iterable[Any] = ()) -> sqlite3.Cursor:
        cur = self.conn.execute(sql, tuple(args))
        self.conn.commit()
        return cur

    def _all(self, sql: str, args: Iterable[Any] = ()) -> list[dict]:
        return [dict(r) for r in self.conn.execute(sql, tuple(args)).fetchall()]

    def _one(self, sql: str, args: Iterable[Any] = ()) -> dict | None:
        r = self.conn.execute(sql, tuple(args)).fetchone()
        return dict(r) if r else None

    # ---- obligations ----
    def seed_obligations(self, obligations=None) -> None:
        """Insert the problem pack's seed obligations (default: the engine's configured example pack)."""
        if obligations is None:
            obligations = load_problem().obligations
        for oid, title, stmt, prio in ((o.id, o.title, o.statement, o.priority) for o in obligations):
            if not self._one("SELECT id FROM obligations WHERE id=?", (oid,)):
                self._exec("INSERT INTO obligations (id,title,statement,priority,created_at,updated_at)"
                           " VALUES (?,?,?,?,?,?)", (oid, title, stmt, prio, _now(), _now()))

    def open_obligations(self) -> list[dict]:
        return self._all("SELECT * FROM obligations WHERE status IN ('OPEN','STALLED') "
                         "ORDER BY priority, id")

    def get_obligation(self, oid: str) -> dict | None:
        return self._one("SELECT * FROM obligations WHERE id=?", (oid,))

    def record_obstruction(self, oid: str, text: str) -> None:
        self._exec("UPDATE obligations SET status='STALLED', obstruction=?, updated_at=? WHERE id=?",
                   (text, _now(), oid))

    # ---- sessions ----
    def create_session(self, focus: str | None = None) -> str:
        sid = "S-" + datetime.now().strftime("%Y%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:6]
        self._exec("INSERT INTO sessions (id,created_at,updated_at,focus_obligation) VALUES (?,?,?,?)",
                   (sid, _now(), _now(), focus))
        return sid

    def get_session(self, sid: str) -> dict | None:
        return self._one("SELECT * FROM sessions WHERE id=?", (sid,))

    def latest_session(self) -> dict | None:
        return self._one("SELECT * FROM sessions ORDER BY created_at DESC, rowid DESC LIMIT 1")

    def update_session(self, sid: str, **fields: Any) -> None:
        if not fields:
            return
        cols = ", ".join(f"{k}=?" for k in fields)
        self._exec(f"UPDATE sessions SET {cols}, updated_at=? WHERE id=?",
                   (*fields.values(), _now(), sid))

    # ---- messages ----
    def add_message(self, sid: str, rnd: int, sender: str, mtype: str, content: dict | str) -> int:
        text = content if isinstance(content, str) else json.dumps(content, ensure_ascii=False)
        return self._exec("INSERT INTO messages (session_id,round,sender,type,content,created_at)"
                          " VALUES (?,?,?,?,?,?)", (sid, rnd, sender, mtype, text, _now())).lastrowid

    def messages(self, sid: str) -> list[dict]:
        return self._all("SELECT * FROM messages WHERE session_id=? ORDER BY id", (sid,))

    # ---- lemmas ----
    def new_lemma_id(self) -> str:
        n = self._one("SELECT COUNT(*) AS c FROM lemmas")["c"] + 1
        while self._one("SELECT id FROM lemmas WHERE id=?", (f"L{n:04d}",)):
            n += 1
        return f"L{n:04d}"

    def upsert_lemma(self, proposal: dict, session_id: str, status: str = "UNDER_REVIEW") -> tuple[str, int]:
        lid = proposal.get("lemma_id")
        if not lid or not self._one("SELECT id FROM lemmas WHERE id=?", (lid,)):
            lid = self.new_lemma_id()
            self._exec("INSERT INTO lemmas (id,obligation_id,session_id,title,statement,classification,"
                       "status,created_at,updated_at) VALUES (?,?,?,?,?,?,?,?,?)",
                       (lid, proposal.get("obligation_id") if self.get_obligation(
                           proposal.get("obligation_id", "")) else None,
                        session_id, proposal["title"], proposal["statement"],
                        proposal["classification"], status, _now(), _now()))
        else:
            self._exec("UPDATE lemmas SET title=?, statement=?, classification=?, status=?, updated_at=?"
                       " WHERE id=?", (proposal["title"], proposal["statement"],
                                       proposal["classification"], status, _now(), lid))
        rev = (self._one("SELECT MAX(revision) AS r FROM lemma_revisions WHERE lemma_id=?", (lid,))["r"] or 0) + 1
        stored = dict(proposal, lemma_id=lid)
        self._exec("INSERT INTO lemma_revisions (lemma_id,revision,proposal,created_at) VALUES (?,?,?,?)",
                   (lid, rev, json.dumps(stored, ensure_ascii=False), _now()))
        for a in proposal.get("assumptions", []):
            self._exec("INSERT INTO assumptions (lemma_id,revision,text,kind) VALUES (?,?,?,?)",
                       (lid, rev, a["text"], a["kind"]))
        return lid, rev

    def set_lemma_status(self, lid: str, status: str, **extra: Any) -> None:
        if status not in LEMMA_STATUSES:
            raise ValueError(f"unknown lemma status {status}")
        cols = "".join(f", {k}=?" for k in extra)
        self._exec(f"UPDATE lemmas SET status=?{cols}, updated_at=? WHERE id=?",
                   (status, *extra.values(), _now(), lid))

    def update_lemma_fields(self, lid: str, **fields: Any) -> None:
        allowed = {"lean_module", "lean_theorems", "title", "statement", "classification"}
        bad = set(fields) - allowed
        if bad:
            raise ValueError(f"cannot update lemma fields {sorted(bad)}")
        cols = ", ".join(f"{k}=?" for k in fields)
        self._exec(f"UPDATE lemmas SET {cols}, updated_at=? WHERE id=?", (*fields.values(), _now(), lid))

    def upsert_foundation(self, lean_name: str, lean_type: str, status: str) -> None:
        """Lean results of the trusted library are tracked as lemmas keyed by their Lean name."""
        if status not in LEMMA_STATUSES:
            raise ValueError(f"unknown lemma status {status}")
        if self.get_lemma(lean_name):
            self._exec("UPDATE lemmas SET status=?, statement=?, updated_at=? WHERE id=?",
                       (status, lean_type, _now(), lean_name))
        else:
            self._exec("INSERT INTO lemmas (id,obligation_id,session_id,title,statement,classification,status,"
                       "lean_module,lean_theorems,created_at,updated_at) VALUES (?,?,?,?,?,?,?,?,?,?,?)",
                       (lean_name, None, None, lean_name.split(".")[-1], lean_type, "established_identity",
                        status, "HamiltonianQuantum", json.dumps([lean_name]), _now(), _now()))

    def get_lemma(self, lid: str) -> dict | None:
        return self._one("SELECT * FROM lemmas WHERE id=?", (lid,))

    def lemmas(self, status: str | None = None) -> list[dict]:
        if status:
            return self._all("SELECT * FROM lemmas WHERE status=? ORDER BY id", (status,))
        return self._all("SELECT * FROM lemmas ORDER BY id")

    def latest_revision(self, lid: str) -> dict | None:
        r = self._one("SELECT * FROM lemma_revisions WHERE lemma_id=? ORDER BY revision DESC LIMIT 1", (lid,))
        if r:
            r["proposal"] = json.loads(r["proposal"])
        return r

    # ---- reviews ----
    def add_review(self, lid: str, rev: int, review: dict) -> None:
        self._exec("INSERT INTO reviews (lemma_id,revision,verdict,review,created_at) VALUES (?,?,?,?,?)",
                   (lid, rev, review["verdict"], json.dumps(review, ensure_ascii=False), _now()))
        for c in review.get("counterexamples", []):
            self._exec("INSERT INTO counterexamples (lemma_id,text,created_at) VALUES (?,?,?)",
                       (lid, c, _now()))

    def reviews(self, lid: str) -> list[dict]:
        rows = self._all("SELECT * FROM reviews WHERE lemma_id=? ORDER BY id", (lid,))
        for r in rows:
            r["review"] = json.loads(r["review"])
        return rows

    # ---- lean / axioms ----
    def add_lean_result(self, target: str, stage: str, ok: bool, detail: Any, lemma_id: str | None = None) -> None:
        text = detail if isinstance(detail, str) else json.dumps(detail, ensure_ascii=False)
        self._exec("INSERT INTO lean_results (lemma_id,target,stage,ok,detail,created_at) VALUES (?,?,?,?,?,?)",
                   (lemma_id, target, stage, int(bool(ok)), text, _now()))

    def lean_results(self, limit: int = 50) -> list[dict]:
        return self._all("SELECT * FROM lean_results ORDER BY id DESC LIMIT ?", (limit,))

    def record_axioms(self, decl: str, kind: str, axioms: list[str], approved: bool) -> None:
        self._exec("INSERT INTO axiom_dependencies (declaration,kind,axioms,approved,checked_at)"
                   " VALUES (?,?,?,?,?)", (decl, kind, json.dumps(axioms), int(approved), _now()))

    def latest_axioms(self) -> list[dict]:
        return self._all("SELECT a.* FROM axiom_dependencies a JOIN (SELECT declaration, MAX(id) m "
                         "FROM axiom_dependencies GROUP BY declaration) b ON a.id=b.m ORDER BY a.declaration")

    # ---- context log / usage (append-only) ----
    def log_context(self, sid: str | None, rnd: int | None, agent: str, conversation_id: str | None,
                    chunk_ids: list[str]) -> None:
        if not conversation_id or not chunk_ids:
            return
        self.conn.executemany("INSERT INTO context_log (session_id,round,agent,conversation_id,chunk_id,created_at)"
                              " VALUES (?,?,?,?,?,?)", [(sid, rnd, agent, conversation_id, c, _now()) for c in chunk_ids])
        self.conn.commit()

    def sent_chunk_ids(self, conversation_id: str) -> set[str]:
        return {r["chunk_id"] for r in self._all("SELECT DISTINCT chunk_id FROM context_log WHERE conversation_id=?",
                                                  (conversation_id,))}

    def record_usage(self, sid: str | None, rnd: int | None, agent: str, call: str, model: str | None,
                     context: dict | None, usage: dict | None) -> None:
        context, usage = context or {}, usage or {}
        self._exec("INSERT INTO agent_usage (session_id,round,agent,call,model,context_mode,context_chars,"
                   "context_tokens_est,input_tokens,cached_input_tokens,output_tokens,raw,created_at)"
                   " VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?)",
                   (sid, rnd, agent, call, model, context.get("mode"), context.get("chars"), context.get("tokens_est"),
                    usage.get("input_tokens"), usage.get("cached_input_tokens"), usage.get("output_tokens"),
                    json.dumps(usage) if usage else None, _now()))

    def usage(self, limit: int = 50) -> list[dict]:
        return self._all("SELECT * FROM agent_usage ORDER BY id DESC LIMIT ?", (limit,))

    # ---- external audits (DeepSeek workspace) ----
    def add_external_audit(self, row: dict) -> None:
        cols = ", ".join(row)
        self._exec(f"INSERT INTO external_audits ({cols}) VALUES ({', '.join('?' * len(row))})", tuple(row.values()))

    def update_external_audit(self, audit_id: str, **fields: Any) -> None:
        cols = ", ".join(f"{k}=?" for k in fields)
        self._exec(f"UPDATE external_audits SET {cols} WHERE audit_id=?", (*fields.values(), audit_id))

    def external_audit(self, audit_id: str) -> dict | None:
        return self._one("SELECT * FROM external_audits WHERE audit_id=?", (audit_id,))

    def external_audits(self, lemma_id: str | None = None) -> list[dict]:
        if lemma_id:
            return self._all("SELECT * FROM external_audits WHERE lemma_id=? ORDER BY created_at, rowid", (lemma_id,))
        return self._all("SELECT * FROM external_audits ORDER BY created_at, rowid")

    def audit_event(self, audit_id: str | None, event: str, detail: Any) -> None:
        text = detail if isinstance(detail, str) else json.dumps(detail, ensure_ascii=False)
        self._exec("INSERT INTO external_audit_events (audit_id,event,detail,created_at) VALUES (?,?,?,?)",
                   (audit_id, event, text, _now()))

    def audit_events(self, audit_id: str | None = None, limit: int = 50) -> list[dict]:
        if audit_id:
            return self._all("SELECT * FROM external_audit_events WHERE audit_id=? ORDER BY id DESC LIMIT ?",
                             (audit_id, limit))
        return self._all("SELECT * FROM external_audit_events ORDER BY id DESC LIMIT ?", (limit,))

    def set_external_audit_status(self, lid: str, status: str | None) -> None:
        """Separate audit dimension: never touches `status` (verification), so it cannot promote."""
        self._exec("UPDATE lemmas SET external_audit_status=?, updated_at=? WHERE id=?", (status, _now(), lid))

    # ---- frozen specifications / verification records (statement auditing) ----
    def add_frozen_spec(self, row: dict) -> None:
        self._exec(f"INSERT INTO frozen_specs ({', '.join(row)}) VALUES ({', '.join('?' * len(row))})",
                   tuple(row.values()))

    def frozen_specs(self, lemma_id: str | None = None) -> list[dict]:
        if lemma_id:
            return self._all("SELECT * FROM frozen_specs WHERE lemma_id=? ORDER BY version", (lemma_id,))
        return self._all("SELECT * FROM frozen_specs ORDER BY lemma_id, version")

    def frozen_spec(self, spec_id: str) -> dict | None:
        return self._one("SELECT * FROM frozen_specs WHERE spec_id=?", (spec_id,))

    def active_spec(self, lemma_id: str) -> dict | None:
        return self._one("SELECT * FROM frozen_specs WHERE lemma_id=? AND status='ACTIVE' "
                         "ORDER BY version DESC LIMIT 1", (lemma_id,))

    def supersede_spec(self, spec_id: str) -> None:
        """The content of a frozen specification is never updated; only its status changes."""
        self._exec("UPDATE frozen_specs SET status='SUPERSEDED' WHERE spec_id=?", (spec_id,))

    def spec_event(self, lemma_id: str | None, spec_id: str | None, event: str, detail: Any) -> None:
        text = detail if isinstance(detail, str) else json.dumps(detail, ensure_ascii=False)
        self._exec("INSERT INTO spec_events (lemma_id,spec_id,event,detail,created_at) VALUES (?,?,?,?,?)",
                   (lemma_id, spec_id, event, text, _now()))

    def spec_events(self, lemma_id: str | None = None, limit: int = 50) -> list[dict]:
        if lemma_id:
            return self._all("SELECT * FROM spec_events WHERE lemma_id=? ORDER BY id DESC LIMIT ?", (lemma_id, limit))
        return self._all("SELECT * FROM spec_events ORDER BY id DESC LIMIT ?", (limit,))

    def add_independent_spec(self, row: dict) -> None:
        self._exec(f"INSERT INTO independent_specs ({', '.join(row)}) VALUES ({', '.join('?' * len(row))})",
                   tuple(row.values()))

    def independent_specs(self, lemma_id: str | None = None) -> list[dict]:
        if lemma_id:
            return self._all("SELECT * FROM independent_specs WHERE lemma_id=? ORDER BY created_at, rowid", (lemma_id,))
        return self._all("SELECT * FROM independent_specs ORDER BY created_at, rowid")

    def set_independent_spec_status(self, ispec_id: str, status: str, notes: str | None = None) -> None:
        self._exec("UPDATE independent_specs SET status=?, notes=? WHERE ispec_id=?", (status, notes, ispec_id))

    def add_verification_record(self, row: dict) -> int:
        """Append-only. FORMALLY_VERIFIED is not a recordable check (CHECK constraint): it is
        reachable only through the human-approved challenge + `--verify --full`."""
        row = dict(row, created_at=_now())
        return self._exec(f"INSERT INTO verification_records ({', '.join(row)}) VALUES ({', '.join('?' * len(row))})",
                          tuple(row.values())).lastrowid

    def verification_records(self, lemma_id: str | None = None, include_invalid: bool = True) -> list[dict]:
        where, args = [], []
        if lemma_id:
            where.append("lemma_id=?")
            args.append(lemma_id)
        if not include_invalid:
            where.append("invalidated_at IS NULL")
        sql = "SELECT * FROM verification_records" + (" WHERE " + " AND ".join(where) if where else "")
        return self._all(sql + " ORDER BY id", args)

    def invalidate_records(self, reason: str, *, lemma_id: str | None = None, spec_id: str | None = None,
                           infra_version_not: str | None = None) -> int:
        """Mark records invalid (history is kept: rows are never deleted or rewritten otherwise)."""
        where, args = ["invalidated_at IS NULL"], []
        if lemma_id:
            where.append("lemma_id=?")
            args.append(lemma_id)
        if spec_id:
            where.append("spec_id=?")
            args.append(spec_id)
        if infra_version_not:
            where.append("(infra_version IS NULL OR infra_version<>?)")
            args.append(infra_version_not)
        cur = self._exec(f"UPDATE verification_records SET invalidated_at=?, invalidation_reason=? WHERE "
                         + " AND ".join(where), (_now(), reason, *args))
        return cur.rowcount

    def add_infra_version(self, infra_version: str, specs_version: str, files: dict, reason: str,
                          signed: bool = False, decision_id: str | None = None) -> None:
        self._exec("INSERT INTO infra_versions (infra_version,specs_version,files,reason,signed,decision_id,authorized_at)"
                   " VALUES (?,?,?,?,?,?,?)", (infra_version, specs_version, json.dumps(files, sort_keys=True), reason,
                                              int(bool(signed)), decision_id, _now()))

    # ---- signed human decisions (re-verified on every use; never trusted from the row alone) ----
    def add_decision(self, row: dict) -> None:
        row = dict(row, created_at=_now())
        self._exec(f"INSERT INTO human_decisions ({', '.join(row)}) VALUES ({', '.join('?' * len(row))})",
                   tuple(row.values()))

    def decisions(self, lemma_id: str | None = None, decision: str | None = None) -> list[dict]:
        where, args = [], []
        if lemma_id:
            where.append("lemma_id=?")
            args.append(lemma_id)
        if decision:
            where.append("decision=?")
            args.append(decision)
        sql = "SELECT * FROM human_decisions" + (" WHERE " + " AND ".join(where) if where else "")
        return self._all(sql + " ORDER BY created_at, rowid", args)

    def decision(self, decision_id: str) -> dict | None:
        return self._one("SELECT * FROM human_decisions WHERE decision_id=?", (decision_id,))

    def latest_infra_version(self) -> dict | None:
        return self._one("SELECT * FROM infra_versions ORDER BY id DESC LIMIT 1")

    def infra_versions(self) -> list[dict]:
        return self._all("SELECT * FROM infra_versions ORDER BY id")

    # ---- rejected directions ----
    def reject_direction(self, title: str, reason: str, source_lemma: str | None = None) -> None:
        self._exec("INSERT INTO rejected_directions (title,reason,source_lemma,created_at) VALUES (?,?,?,?)",
                   (title, reason, source_lemma, _now()))

    def rejected_directions(self) -> list[dict]:
        return self._all("SELECT * FROM rejected_directions ORDER BY id")
