"""External (DeepSeek) audit workspace integration — synthetic fixtures only.

No real DeepSeek/Claude/Codex session is used; the real research DB and the real workspace
are never touched."""
import copy
import hashlib
import io
import json
import os
import stat
import subprocess
from pathlib import Path

import pytest

from agents.mock import demo_proposal, demo_review
from core.external_audit import (DISCLAIMER, REPORT_SCHEMA, REQUEST_SCHEMA, AuditError, ExternalAuditManager,
                                 make_writable_tree, manifest_of)
from core.memory import ResearchMemory
from core.protocol import validate

DEF = "/-- definitions -/\ndef F (d k : Nat) : Nat := k % d\n"
CHALLENGE = "import HamiltonianQuantum.Definitions\ntheorem t : True := sorry\n"
LEAN = "import HamiltonianQuantum\nnamespace HamiltonianQuantum.Research\ntheorem score_mem_unit : True := trivial\n" \
       "end HamiltonianQuantum.Research\n"


def _sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


@pytest.fixture
def env(tmp_path, config):
    root = tmp_path / "internal"
    (root / "HamiltonianQuantum").mkdir(parents=True)
    (root / "HamiltonianQuantum" / "Definitions.lean").write_text(DEF)
    (root / "verification").mkdir()
    (root / "verification" / "HQChallenge.lean").write_text(CHALLENGE)
    (root / "HQResearch").mkdir()
    (root / "HQResearch" / "L0001.lean").write_text(LEAN)
    pkg = root / "audits" / "L0001"
    for rel, text in {"candidate/paper_proof.txt": "Candidate paper proof.", "candidate/check.py": "print(1)\n",
                      "specification/spec.json": '{"statement": "S"}', "review/claude_review_rev1.json": '{"verdict": "VALID"}',
                      "lean-source/Copy.lean": "-- copy", "provenance/config.json": '{"paths": "/Users/x"}',
                      "provenance/agents/base.py": "# infra", "verify_local.py": "import os",
                      "REMAINING_GAPS.txt": "Gap: endpoint extraction."}.items():
        (pkg / rel).parent.mkdir(parents=True, exist_ok=True)
        (pkg / rel).write_text(text)
    (pkg / "dependencies").mkdir()
    (pkg / "dependencies" / "huge.json").write_text("[" + "0," * 600_000 + "0]")       # > 1 MB: excluded
    os.symlink(root / "HamiltonianQuantum" / "Definitions.lean", pkg / "candidate" / "link.lean")
    cfg = copy.deepcopy(config)
    ws = tmp_path / "HamiltonianQuantum-Audit"
    cfg["external_audit"]["workspace"] = str(ws)
    mem = ResearchMemory(tmp_path / "research.db")
    mem.seed_obligations()
    sid = mem.create_session("OBL-ES-4")
    p1 = demo_proposal("OBL-ES-4", lean=True)
    lid, rev = mem.upsert_lemma(p1, sid)
    mem.add_review(lid, rev, demo_review("VALID"))
    p2 = dict(p1, lemma_id=lid, statement="Revised: 0 ≤ S_{d,e} ≤ 1 for all d, e ≥ 2.")
    mem.upsert_lemma(p2, sid, "FORMALIZATION_PENDING")
    mem.update_lemma_fields(lid, lean_module="HQResearch.L0001")                    # dotted module form
    m = ExternalAuditManager(root, cfg, mem)
    yield {"root": root, "cfg": cfg, "mem": mem, "m": m, "ws": ws, "lid": lid, "tmp": tmp_path}
    for d in (ws, tmp_path):
        if d.exists():
            make_writable_tree(d)


def valid_report(req: dict, verdict="ISSUES_FOUND", **over) -> dict:
    rep = {"schema_version": "hq-external-audit-report/1", "audit_id": req["audit_id"], "lemma_id": req["lemma_id"],
           "revision": req["revision"], "snapshot_hash": req["snapshot_hash"],
           "auditor": {"system": "synthetic-test", "model": None, "completed_at": "2026-12-02T00:00:00Z"},
           "independent_specification": {"written_before_reading_proof": True,
                                         "written_before_reading_internal_review": True,
                                         "reconstructed_statement": "∀ d e ≥ 2, 0 ≤ S d e ≤ 1",
                                         "quantifiers_and_domains": "d, e integers ≥ 2", "assumptions": [],
                                         "conclusion": "bounds", "matches_frozen_claim": "yes",
                                         "specification_issues": []},
           "proof_audit": {"verdict": "GAP" if verdict != "NO_ISSUES_FOUND" else "VALID",
                           "issues": ([{"category": "missing_convergence_condition", "description": "summability",
                                        "location": "step 2", "severity": "major"}] if verdict != "NO_ISSUES_FOUND" else []),
                           "counterexamples": [], "convergence_checks": "checked"},
           "lean_audit": {"applicable": True, "statement_matches_claim": "yes", "issues": []},
           "unresolved_obligations": ([{"description": "prove summability", "severity": "major"}]
                                      if verdict != "NO_ISSUES_FOUND" else []),
           "comparison_with_internal_review": {"internal_review_read": True, "agreements": [], "disagreements": []},
           "overall_verdict": verdict, "limitations": "synthetic", "disclaimer": DISCLAIMER}
    rep.update(over)
    return rep


def write_report(env, req, rep, name=None):
    p = env["ws"] / "completed" / (name or f"{req['audit_id']}.report.json")
    p.write_text(rep if isinstance(rep, str) else json.dumps(rep, ensure_ascii=False))
    return p


def exported(env):
    env["m"].init_workspace()
    res = env["m"].request(env["lid"])
    req = json.loads((env["ws"] / "requests" / f"{res['audit_id']}.request.json").read_text())
    return res, req


# ------------------------------------------------------------------ workspace
def test_workspace_creation_structure_permissions_and_idempotence(env):
    m, ws = env["m"], env["ws"]
    res = m.init_workspace()
    assert res["problems"] == []
    for name in ("AGENTS.md", "README.md", "audit_protocol.md"):
        assert (ws / name).is_file()
    for d in ("schemas", "requests", "snapshots", "completed", "examples"):
        assert (ws / d).is_dir() and not (ws / d).is_symlink()
    assert json.loads((ws / "schemas" / "audit_report.schema.json").read_text()) == REPORT_SCHEMA
    validate(json.loads((ws / "examples" / "example.report.json").read_text()), REPORT_SCHEMA)
    validate(json.loads((ws / "examples" / "example.request.json").read_text()), REQUEST_SCHEMA)
    for d in ("requests", "snapshots", "schemas", "examples"):
        assert not os.access(ws / d, os.W_OK), f"{d}/ should be read-only"
    assert os.access(ws / "completed", os.W_OK)
    assert not (ws / ".git").exists()
    assert m.init_workspace()["problems"] == []                      # idempotent
    links = [p for p in ws.rglob("*") if p.is_symlink()]
    assert links == []


def test_workspace_must_be_outside_internal_repo_and_not_a_symlink(env, tmp_path):
    inside = ExternalAuditManager(env["root"], env["cfg"], env["mem"], workspace=env["root"] / "audit-ws")
    with pytest.raises(AuditError, match="outside"):
        inside.init_workspace()
    real = tmp_path / "real-ws"
    real.mkdir()
    link = tmp_path / "link-ws"
    os.symlink(real, link)
    with pytest.raises(AuditError, match="symbolic link"):
        ExternalAuditManager(env["root"], env["cfg"], env["mem"], workspace=link).init_workspace()


# ------------------------------------------------------------------ export
def test_export_request_snapshot_db_and_state(env):
    res, req = exported(env)
    validate(req, REQUEST_SCHEMA)
    snap = env["ws"] / "snapshots" / res["audit_id"]
    claim = json.loads((snap / "1_specification" / "claim.json").read_text())
    assert claim["revision"] == 2 and claim["frozen_claim"]["statement"].startswith("Revised")
    for rel in ("1_specification/claim.json", "1_specification/Definitions.lean", "1_specification/HQChallenge.lean",
                "1_specification/package/specification/spec.json", "2_candidate/proof.txt", "2_candidate/L0001.lean",
                "2_candidate/package/candidate/paper_proof.txt", "2_candidate/package/candidate/check.py",
                "3_verification/package/REMAINING_GAPS.txt", "3_verification/internal_lean_results.json",
                "4_sealed_internal_review/internal_reviews.json",
                "4_sealed_internal_review/package/review/claude_review_rev1.json", "MANIFEST.json", "README.txt"):
        assert (snap / rel).is_file(), rel
    names = {p.relative_to(snap).as_posix() for p in snap.rglob("*") if p.is_file()}
    assert not any("lean-source" in n or "provenance/config.json" in n or "agents/base.py" in n
                   or n.endswith("huge.json") or n.endswith("verify_local.py") or n.endswith("link.lean") for n in names)
    assert not any(n.endswith((".db", ".sqlite")) for n in names)          # never the SQLite database
    assert not any("review" in n for n in names if n.startswith(("1_", "2_", "3_")))   # reviews only in the sealed phase
    assert "VALID" not in (snap / "1_specification" / "claim.json").read_text()
    row = env["mem"].external_audit(res["audit_id"])
    assert row["status"] == "PENDING" and row["revision"] == 2 and row["critical"] == 0
    lemma = env["mem"].get_lemma(env["lid"])
    assert lemma["status"] == "FORMALIZATION_PENDING"                      # verification status untouched
    assert lemma["external_audit_status"] == "EXTERNAL_AUDIT_PENDING"
    assert all(not os.access(p, os.W_OK) for p in snap.rglob("*"))         # snapshot locked read-only
    with pytest.raises(AuditError, match="already has a pending audit"):
        env["m"].request(env["lid"])
    with pytest.raises(AuditError, match="no eligible lemma"):
        env["m"].request("next")


def test_sha256_manifest_is_bound_in_sqlite(env):
    res, req = exported(env)
    snap = env["ws"] / "snapshots" / res["audit_id"]
    now = manifest_of(snap)
    row = env["mem"].external_audit(res["audit_id"])
    assert now["files"] == json.loads(row["manifest"])
    assert now["snapshot_hash"] == row["snapshot_hash"] == req["snapshot_hash"]
    assert json.loads((snap / "MANIFEST.json").read_text())["snapshot_hash"] == row["snapshot_hash"]


# ------------------------------------------------------------------ import
def test_valid_import_persists_and_never_promotes(env):
    res, req = exported(env)
    write_report(env, req, valid_report(req))
    out = env["m"].import_reports("latest")
    assert out and out[0]["accepted"], out
    row = env["mem"].external_audit(res["audit_id"])
    assert row["status"] == "IMPORTED" and row["overall_verdict"] == "ISSUES_FOUND" and row["report_sha256"]
    lemma = env["mem"].get_lemma(env["lid"])
    assert lemma["status"] == "FORMALIZATION_PENDING"
    assert lemma["external_audit_status"] == "EXTERNAL_AUDIT_FINDINGS_OPEN"
    env["mem"].close()
    again = ResearchMemory(env["tmp"] / "research.db")                     # SQLite persistence
    assert again.external_audit(res["audit_id"])["status"] == "IMPORTED"
    assert again.audit_events(res["audit_id"])[0]["event"] == "imported"


def test_no_issues_report_does_not_promote_or_touch_specifications(env):
    challenge = env["root"] / "verification" / "HQChallenge.lean"
    before = _sha(challenge)
    res, req = exported(env)
    write_report(env, req, valid_report(req, "NO_ISSUES_FOUND"))
    assert env["m"].import_reports(res["audit_id"])[0]["accepted"]
    lemma = env["mem"].get_lemma(env["lid"])
    assert lemma["status"] == "FORMALIZATION_PENDING"                      # human approval still required
    assert lemma["external_audit_status"] == "EXTERNAL_AUDIT_NO_ISSUES_FOUND"
    assert _sha(challenge) == before
    assert not env["mem"].lemmas("FORMALLY_VERIFIED")


@pytest.mark.parametrize("content,match", [
    ("{not json", "malformed JSON"),
    ("[1, 2]", "not a JSON object"),
    ('{"overall_verdict": NaN}', "malformed JSON"),
])
def test_malformed_reports_rejected(env, content, match):
    res, req = exported(env)
    write_report(env, req, content)
    out = env["m"].import_reports("all")
    assert out and not out[0]["accepted"] and match in out[0]["reason"]
    assert env["mem"].external_audit(res["audit_id"])["status"] == "PENDING"


@pytest.mark.parametrize("mutate,match", [
    (lambda r: r.update(promote_to="FORMALLY_VERIFIED"), "unexpected fields"),
    (lambda r: r.update(disclaimer="Agreed by all AIs, therefore proved."), "not in"),
    (lambda r: r["proof_audit"].update(verdict="PROVED"), "not in"),
    (lambda r: r.update(snapshot_hash="f" * 64), "snapshot_hash differs"),
    (lambda r: r.update(revision=1), "lemma_id/revision differ"),
    (lambda r: r.update(audit_id="HQA-L0001-r2-20990101T000000Z-000000"), "unknown audit_id"),
    (lambda r: (r["proof_audit"]["issues"].append({"category": "false_step", "description": "x", "location": "y",
                                                   "severity": "fatal"}), r.update(overall_verdict="NO_ISSUES_FOUND")),
     "inconsistent report"),
])
def test_schema_mismatch_and_inconsistent_reports_rejected(env, mutate, match):
    res, req = exported(env)
    rep = valid_report(req)
    mutate(rep)
    write_report(env, req, rep)
    out = env["m"].import_reports("all")
    assert out and not out[0]["accepted"] and match in out[0]["reason"], out
    assert env["mem"].get_lemma(env["lid"])["external_audit_status"] == "EXTERNAL_AUDIT_PENDING"


def test_stale_revision_rejected(env):
    res, req = exported(env)
    p3 = dict(demo_proposal("OBL-ES-4"), lemma_id=env["lid"], statement="Revision 3 statement")
    env["mem"].upsert_lemma(p3, None, "UNDER_REVIEW")                       # research moved on
    write_report(env, req, valid_report(req))
    out = env["m"].import_reports("all")
    assert not out[0]["accepted"] and "stale" in out[0]["reason"]
    assert env["mem"].external_audit(res["audit_id"])["status"] == "STALE"
    assert env["mem"].get_lemma(env["lid"])["external_audit_status"] == "EXTERNAL_AUDIT_STALE"


def test_changed_internal_lean_source_is_stale(env):
    res, req = exported(env)
    (env["root"] / "HQResearch" / "L0001.lean").write_text(LEAN + "-- edited after export\n")
    write_report(env, req, valid_report(req))
    out = env["m"].import_reports("all")
    assert not out[0]["accepted"] and "internal sources changed" in out[0]["reason"]


@pytest.mark.parametrize("tamper", ["modify", "add", "manifest"])
def test_modified_snapshot_rejected(env, tamper):
    res, req = exported(env)
    snap = env["ws"] / "snapshots" / res["audit_id"]
    make_writable_tree(snap)
    if tamper == "modify":
        (snap / "2_candidate" / "proof.txt").write_text("a different proof")
    elif tamper == "add":
        (snap / "2_candidate" / "extra.txt").write_text("injected")
    else:      # rewriting MANIFEST.json does not help: the authoritative manifest is in SQLite
        (snap / "2_candidate" / "proof.txt").write_text("a different proof")
        (snap / "MANIFEST.json").write_text(json.dumps(manifest_of(snap)))
    write_report(env, req, valid_report(req))
    out = env["m"].import_reports("all")
    assert not out[0]["accepted"] and "snapshot was modified" in out[0]["reason"]


def test_tampered_request_rejected(env):
    res, req = exported(env)
    rp = env["ws"] / "requests" / f"{res['audit_id']}.request.json"
    os.chmod(env["ws"] / "requests", 0o755)
    os.chmod(rp, 0o644)
    rp.write_text(rp.read_text().replace('"critical": false', '"critical": true'))
    write_report(env, req, valid_report(req))
    out = env["m"].import_reports("all")
    assert not out[0]["accepted"] and "request file was modified" in out[0]["reason"]


def test_duplicate_reports(env):
    res, req = exported(env)
    write_report(env, req, valid_report(req))
    assert env["m"].import_reports("all")[0]["accepted"]
    first = env["mem"].external_audit(res["audit_id"])["imported_at"]
    assert env["m"].import_reports("all") == []                            # same file: nothing to do
    write_report(env, req, valid_report(req, limitations="second copy"), name=f"{res['audit_id']}.report2.json")
    out = env["m"].import_reports("all")
    assert len(out) == 1 and not out[0]["accepted"]
    assert "unexpected report file name" in out[0]["reason"] or "duplicate" in out[0]["reason"]
    assert env["mem"].external_audit(res["audit_id"])["imported_at"] == first


def test_path_traversal_and_bad_names_rejected(env, tmp_path):
    res, req = exported(env)
    m = env["m"]
    with pytest.raises(AuditError):
        m.request("../L0001")
    with pytest.raises(AuditError):
        m.resolve("../../etc/passwd")
    (env["ws"] / "completed" / "weird name.json").write_text("{}")
    files, warns = m.discover()
    assert any("unexpected file name" in w for w in warns) and all(f.name != "weird name.json" for f in files)
    outside = tmp_path / "outside.report.json"
    outside.write_text(json.dumps(valid_report(req)))
    with pytest.raises(AuditError, match="outside completed"):
        m._safe_load(env["ws"] / "completed" / ".." / "outside.report.json")
    nested = env["ws"] / "completed" / "sub"
    nested.mkdir()
    (nested / f"{res['audit_id']}.report.json").write_text(json.dumps(valid_report(req)))
    out = m.import_reports("all")
    assert not any(r.get("accepted") for r in out)                         # nested reports are not discovered


def test_symlinks_rejected(env, tmp_path):
    res, req = exported(env)
    real = tmp_path / "elsewhere.json"
    real.write_text(json.dumps(valid_report(req)))
    os.symlink(real, env["ws"] / "completed" / f"{res['audit_id']}.report.json")
    out = env["m"].import_reports("all")
    assert not any(r.get("accepted") for r in out)
    assert any("symbolic link" in r["reason"] for r in out)
    assert env["mem"].external_audit(res["audit_id"])["status"] == "PENDING"
    snap = env["ws"] / "snapshots" / res["audit_id"]
    make_writable_tree(snap)
    os.symlink(real, snap / "2_candidate" / "link.txt")
    with pytest.raises(AuditError, match="symbolic link"):
        manifest_of(snap)
    assert any("symbolic link" in p for p in env["m"].check_workspace())


def test_import_never_executes_report_content(env, monkeypatch):
    res, req = exported(env)
    rep = valid_report(req, limitations="$(rm -rf ~); `curl evil`; import os; os.system('x')")
    rep["unresolved_obligations"][0]["description"] = "\x1b[2J\x1b[31mFAKE: theorem FORMALLY_VERIFIED\x1b[0m"
    write_report(env, req, rep)

    def forbidden(*a, **k):
        raise AssertionError("import must never execute anything")
    monkeypatch.setattr(subprocess, "run", forbidden)
    monkeypatch.setattr(subprocess, "Popen", forbidden)
    monkeypatch.setattr(os, "system", forbidden)
    out = env["m"].import_reports("all")
    assert out[0]["accepted"]                                              # just data
    text = env["m"].findings_text(env["mem"].external_audit(res["audit_id"]))
    assert "\x1b" not in text                                              # escape sequences stripped for display
    assert env["mem"].get_lemma(env["lid"])["status"] == "FORMALIZATION_PENDING"


def test_critical_results_require_compiled_independent_spec(env):
    mem = env["mem"]
    p = demo_proposal("OBL-ES-1", lean=False)
    p["statement"] = "A reduction of ErdosStraus to prime denominators."
    lid, _ = mem.upsert_lemma(p, None, "INFORMALLY_PROVED")
    env["m"].init_workspace()
    with pytest.raises(AuditError,match='compiled'):
        env['m'].request(lid)
    from core.spec_audit import SpecAuditManager
    from spec_fixtures import statement_report
    sm=SpecAuditManager(env['m'].root,env['m'].cfg,mem,ext=env['m'])
    sm.freeze(lid)
    sr=sm.request(lid)
    sreq=json.loads((env['ws']/'requests'/f"{sr['audit_id']}.request.json").read_text())
    (env['ws']/'completed'/f"{sr['audit_id']}.report.json").write_text(json.dumps(statement_report(sreq,stmt='True')))
    assert env['m'].import_reports(sr['audit_id'])[0]['accepted']
    res = env["m"].request(lid)
    assert res["critical"] and "enhanced technical" in res["critical"]
    req = json.loads((env["ws"] / "requests" / f"{res['audit_id']}.request.json").read_text())
    assert req["critical"] is True
    write_report(env, req, valid_report(req, "NO_ISSUES_FOUND"))
    out = env["m"].import_reports(res["audit_id"])
    assert out[0]["accepted"] and out[0]["critical"]
    assert mem.get_lemma(lid)["status"] == "INFORMALLY_PROVED"             # never promoted


def test_superseded_request_when_new_revision_exported(env):
    res, req = exported(env)
    p3 = dict(demo_proposal("OBL-ES-4"), lemma_id=env["lid"], statement="Revision 3")
    env["mem"].upsert_lemma(p3, None, "FORMALIZATION_PENDING")
    res2 = env["m"].request(env["lid"])
    assert res2["revision"] == 3
    assert env["mem"].external_audit(res["audit_id"])["status"] == "SUPERSEDED"
    write_report(env, req, valid_report(req))
    out = env["m"].import_reports(res["audit_id"])
    assert not out[0]["accepted"] and "stale" in out[0]["reason"]


# ------------------------------------------------------------------ orchestrator / knowledge integration
def test_orchestrator_commands_and_codex_handoff(env, tmp_path, root):
    from core.embeddings import HashingEmbedder
    from core.knowledge import KnowledgeBase
    from orchestrator import Display, Orchestrator
    cfg = copy.deepcopy(env["cfg"])
    cfg["rag"]["database"] = str(tmp_path / "kb.db")
    cfg["rag"]["sources"] = {"documents": str(tmp_path / "nodocs"), "extra": [], "lean": []}
    cfg["research_documents"]["directory"] = str(tmp_path / "nodocs")
    out = io.StringIO()
    kb = KnowledgeBase(root, cfg, embedder=HashingEmbedder(256))
    o = Orchestrator(root=root, config=cfg, memory=env["mem"], display=Display(stream=out), knowledge=kb)
    assert o.init_audit_workspace_cmd() == 0
    assert o.request_audit_cmd("next") == 0
    aid = o.memory.external_audits()[-1]["audit_id"]
    req = json.loads((env["ws"] / "requests" / f"{aid}.request.json").read_text())
    write_report(env, req, valid_report(req))
    assert o.audit_status_cmd() == 0 and "reports awaiting import" in out.getvalue()
    assert o.import_audit_cmd("latest") == 0
    text = out.getvalue()
    assert "ACCEPTED" in text and "verification status unchanged" in text and "LEAD RESEARCHER (Codex)" in text
    assert o.list_audits_cmd() == 0 and o.show_audit_cmd(env["lid"]) == 0
    assert "integrity now: snapshot and request unchanged" in out.getvalue()
    chunk = kb.conn.execute("SELECT epistemic, trusted FROM chunks WHERE id=?", (f"mem:extaudit:{aid}",)).fetchone()
    assert chunk and chunk["epistemic"] == "external_auditor_finding" and chunk["trusted"] == 0
    ob = o.memory.get_obligation("OBL-ES-4")
    assert "OPEN EXTERNAL AUDIT FINDINGS" in o.rag.checkpoint(ob)          # Codex sees findings next round
