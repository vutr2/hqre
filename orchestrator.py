#!/usr/bin/env python3
"""Hamiltonian Quantum Research Engine (HQRE) — orchestrator.

    python orchestrator.py --doctor            environment / account / tool check
    python orchestrator.py --status            research state from SQLite
    python orchestrator.py --rounds 1          new session, 1 research round
    python orchestrator.py --resume [SID]      continue the latest (or given) session
    python orchestrator.py --verify [--full]   Lean verification of the trusted library
    python orchestrator.py --dry-run --rounds 1   whole pipeline with scripted agents

Roles: GPT (Codex CLI) = lead researcher; Claude (Claude Code CLI) = adversarial
reviewer; Lean 4 + independent kernels = formal authority. A reviewer verdict of
VALID is never treated as formal verification.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import platform
import re
import shutil
import subprocess
import sys
import textwrap
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from agents.base import AgentError, resolve_binary  # noqa: E402
from agents.researcher import CodexResearcher, codex_model_catalog  # noqa: E402
from agents.reviewer import ClaudeReviewer  # noqa: E402
from agents.verifier import LeanVerifier, StageResult, VerificationReport  # noqa: E402
from core.context import ContextBuilder  # noqa: E402
from core.approval import ApprovalError, ApprovalManager, package_sha  # noqa: E402
from core.external_audit import AuditError, ExternalAuditManager, sanitize  # noqa: E402
from core.spec_audit import SpecAuditManager, SpecError  # noqa: E402
from core.knowledge import KnowledgeBase  # noqa: E402
from core.rag_context import RAGContextBuilder  # noqa: E402
from core.memory import ResearchMemory  # noqa: E402
from core.problem import load_problem  # noqa: E402
from core.protocol import Envelope  # noqa: E402
from core.session import LockError, SessionManager, WriterLock  # noqa: E402

PRIVACY_NOTICE = (
    "PRIVACY: research content (dossier excerpts, lemmas, proofs, Lean code) sent to the lead "
    "researcher is processed by OpenAI (Codex), and content sent to the reviewer is processed by "
    "Anthropic (Claude). Lean verification runs locally."
)
DEFAULT_FINAL_TARGET = "HamiltonianQuantum.finalTarget"


def load_config(root: Path = ROOT) -> dict:
    return json.loads((root / "config.json").read_text(encoding="utf-8"))


def _similarity(a: str, b: str) -> float:
    wa, wb = set(re.findall(r"\w+", a.lower())), set(re.findall(r"\w+", b.lower()))
    if not wa or not wb:
        return 0.0
    return len(wa & wb) / len(wa | wb)


# ----------------------------------------------------------------------------- display
class Display:
    def __init__(self, stream=None, width: int = 100, max_lines: int = 40):
        self.stream = stream or sys.stdout
        self.width = width
        self.max_lines = max_lines

    def _p(self, s: str = "") -> None:
        print(s, file=self.stream, flush=True)

    def section(self, title: str) -> None:
        self._p(f"\n[{title}]")

    def line(self, s: str) -> None:
        self._p(s)

    def block(self, s: str, indent: int = 2, max_lines: int | None = None) -> None:
        lines = []
        for para in str(s).splitlines() or [""]:
            lines += textwrap.wrap(para, self.width - indent) or [""]
        limit = max_lines or self.max_lines
        for l in lines[:limit]:
            self._p(" " * indent + l)
        if len(lines) > limit:
            self._p(" " * indent + f"… ({len(lines) - limit} more lines stored in SQLite)")

    def streamer(self, who: str):
        def cb(kind: str, text: str) -> None:
            first = text.strip().splitlines()[0] if text.strip() else ""
            self._p(f"  · {who} {kind}: {first[:self.width - 20]}")
        return cb

    def proposal(self, p: dict) -> None:
        self.line(f"  Lemma {p.get('lemma_id') or '(new)'} — {p['title']}  "
                  f"[{p['classification']}, confidence {p['confidence']}]")
        self.line("  Statement:")
        self.block(p["statement"], 4, 12)
        if p["assumptions"]:
            self.line("  Assumptions:")
            for a in p["assumptions"]:
                self.block(f"- ({a['kind']}) {a['text']}", 4, 4)
        self.line("  Proof:")
        self.block(p["proof"], 4, 25)
        if p.get("obstruction"):
            self.line("  Obstruction reported:")
            self.block(p["obstruction"], 4, 10)
        if p["lean"]["code"]:
            self.line(f"  Lean: {len(p['lean']['code'].splitlines())} lines, theorems {p['lean']['theorem_names']}")

    def review(self, r: dict) -> None:
        self.line(f"  Verdict: {r['verdict']}" + ("   (reformulates the target!)" if r["reformulates_target"] else ""))
        self.block(r["summary"], 2, 12)
        for o in r["objections"]:
            self.block(f"- [{o['severity']}] {o['location']}: {o['issue']}", 4, 8)
        for c in r["counterexamples"]:
            self.block(f"- counterexample: {c}", 4, 6)
        for h in r["hidden_assumptions"]:
            self.block(f"- hidden assumption: {h}", 4, 4)
        if r["suggested_repairs"]:
            self.line("  Suggested repairs:")
            for s in r["suggested_repairs"]:
                self.block(f"- {s}", 4, 6)

    def verification(self, rep: VerificationReport) -> None:
        if "rejected before writing" in rep.target:
            self.line(f"  {rep.target}")
        for s in rep.stages:
            mark = {True: "PASS", False: "FAIL", None: "N/A "}[s.ok]
            self.line(f"  {mark}  {s.stage:<18} {s.detail[:self.width - 30]}")
            if s.stage == "scan" and s.data.get("issues"):
                for i in s.data["issues"][:8]:
                    self.line(f"          {Path(i['file']).name}:{i['line']} {i['kind']}: {i['text'][:60]}")
        if rep.declarations:
            for d in rep.declarations[:30]:
                ax = ", ".join(d.get("axioms", [])) if d.get("found") else "NOT FOUND"
                self.line(f"        {d['name']}  [{d.get('kind', '?')}]  axioms: {ax}")


# ----------------------------------------------------------------------------- orchestrator
class Orchestrator:
    def __init__(self, root: Path = ROOT, config: dict | None = None, memory: ResearchMemory | None = None,
                 researcher=None, reviewer=None, verifier=None, display: Display | None = None,
                 knowledge=None, context_mode: str | None = None):
        self.root = Path(root)
        self.cfg = config or load_config(self.root)
        self.display = display or Display()
        self.memory = memory or ResearchMemory(self.root / self.cfg["database"])
        self.problem = load_problem(self.root, self.cfg)
        self.memory.seed_obligations(self.problem.obligations)
        self.sessions = SessionManager(self.memory)
        self.context = ContextBuilder(self.root, self.cfg, self.memory)
        self._researcher, self._reviewer, self._verifier = researcher, reviewer, verifier
        self._knowledge = knowledge
        self.context_mode = context_mode or self.cfg.get("rag", {}).get("mode", "rag")
        self.rag = RAGContextBuilder(self.root, self.cfg, self.memory, lambda: self.knowledge, self.context)
        self._trust_anchor = None      # tests only (code-level); the CLI always uses the fixed ~/.hq-approval anchor

    @property
    def knowledge(self) -> KnowledgeBase:
        if self._knowledge is None:
            self._knowledge = KnowledgeBase(self.root, self.cfg)
        return self._knowledge

    def audit_manager(self, with_knowledge: bool = True) -> ExternalAuditManager:
        kb = None
        if with_knowledge:
            try:
                kb = self.knowledge
            except Exception:
                kb = None
        return ExternalAuditManager(self.root, self.cfg, self.memory, knowledge=kb)

    def spec_manager(self) -> SpecAuditManager:
        return SpecAuditManager(self.root, self.cfg, self.memory, ext=self.audit_manager(with_knowledge=False),
                                verifier=self._verifier)

    def approvals(self) -> ApprovalManager:
        return ApprovalManager(self.root, self.cfg, self.memory, specs=self.spec_manager(), anchor=self._trust_anchor)

    def verification_engine(self):
        from core.verification_engine import VerificationEngine
        return VerificationEngine(self.root,self.cfg,self.memory,verifier=self.verifier)

    def compile_spec_cmd(self,lid):
        result=self.spec_manager().compile_spec(lid)
        self.display.section('INDEPENDENT SPECIFICATION COMPILATION')
        self.display.block(json.dumps(result,indent=2,ensure_ascii=False),max_lines=80)
        return 0 if result['result']=='PASSED' else 1

    def spec_history_cmd(self,lid):
        sm=self.spec_manager()
        for isp in self.memory.independent_specs(lid):
            self.display.line(f"{isp['ispec_id']} {isp['status']} {isp['module_sha256']} audit={isp['audit_id']}")
            self.display.block(json.dumps(sm.compilation_status(isp),indent=2,ensure_ascii=False))
        return 0

    def technical_cmd(self,lid,fresh=False):
        engine=self.verification_engine()
        engine.specs.infra.require()  # stop before refresh can mutate historical records
        queue=engine.refresh()
        result=engine.verify(lid,fresh=fresh)
        self.display.block(json.dumps(dict(result,reverification_queue=queue),indent=2,ensure_ascii=False),max_lines=150)
        return 0 if result['result']=='PASSED' else 1

    def proof_audit_decision_cmd(self,audit_id,assessment=None):
        from core.proof_audit_policy import ProofAuditPolicy
        policy=ProofAuditPolicy(self.root,self.cfg,self.memory)
        result=(policy.register(audit_id,json.loads(Path(assessment).read_text())) if assessment
                else policy.evaluate(audit_id))
        # Evaluation may prepare a reviewable decision before reauthorization;
        # it never renews a certificate, signs approval, or changes an audit verdict.
        result=dict(result,infrastructure=self.spec_manager().infra.status())
        self.display.block(json.dumps(result,ensure_ascii=False,indent=2),max_lines=10000)
        return 0 if result['status']=='PASSED' else 1

    def _spec_hook(self, lid: str, rev: int, proposal: dict) -> None:
        """Freeze the claim at the first proposal (before review / revision / Lean formalization);
        later revisions are checked for drift against it. Never changes a frozen claim."""
        try:
            res = self.spec_manager().on_revision(lid, rev, proposal)
        except Exception as exc:
            self.display.line(f"  [SPEC] WARNING: could not freeze/check the specification of {lid}: {exc}")
            return
        if res["action"] == "frozen":
            self.display.line(f"  [SPEC] claim of {lid} frozen as {res['spec_id']} ({res['origin'].get('kind')})")
        elif res["action"] == "drift":
            self.display.line(f"  [SPEC] {lid} r{rev} differs from frozen {res['spec_id']}: {res['differences']} — "
                              "the frozen claim remains the target (changing it needs --freeze-spec --reason)")

    def refresh_knowledge(self, quiet: bool = True) -> dict | None:
        """Incremental index (changed documents + new research records). Never fatal: on
        failure the research loop falls back to the explicit full-document context."""
        if self.context_mode == "full":
            return None
        try:
            st = self.knowledge.index(self.memory)
            if not quiet or st.get("docs_reparsed") or st.get("embedder_warning"):
                self.display.line(f"  [RAG] index: {st['docs_reparsed']} document(s) re-parsed, "
                                  f"{st['memory_records_new']} new research record(s), "
                                  f"{st['embeddings_new']} new embedding(s) ({st['seconds']}s)"
                                  + (f" — {st['embedder_warning']}" if st.get("embedder_warning") else ""))
            return st
        except Exception as exc:
            self.display.line(f"  [RAG] unavailable ({exc}); using the full-document context instead.")
            self.context_mode = "full"
            return None

    def _after_call(self, sid, rnd, agent, call, conversation_id, info, model=None) -> None:
        a = self.researcher if agent == "researcher" else self.reviewer
        self.memory.log_context(sid, rnd, agent, conversation_id, (info or {}).get("chunk_ids", []))
        self.memory.record_usage(sid, rnd, agent, call, model, info, getattr(a, "last_usage", None))
        if info:
            fb = f" — FALLBACK: {info['fallback_reason']}" if info.get("fallback_reason") else ""
            self.display.line(f"  [context → {agent}] mode={info.get('mode')} {info.get('variant', '')} "
                              f"~{info.get('tokens_est', 0):,} tokens, {len(info.get('chunk_ids', []))} chunk(s)"
                              + (f", {info['omitted']} omitted dependency(ies)" if info.get("omitted") else "")
                              + (f", {info['left_out_for_budget']} further relevant item(s) available on request"
                                 if info.get("left_out_for_budget") else "") + fb)

    # lazily constructed real agents ------------------------------------------------
    @property
    def researcher(self):
        if self._researcher is None:
            self._researcher = CodexResearcher(self.root, self.cfg["researcher"],
                                               on_event=self.display.streamer("GPT"), problem_cfg=self.cfg)
        return self._researcher

    @property
    def reviewer(self):
        if self._reviewer is None:
            self._reviewer = ClaudeReviewer(self.root, self.cfg["reviewer"],
                                            on_event=self.display.streamer("Claude"), problem_cfg=self.cfg)
        return self._reviewer

    @property
    def verifier(self):
        if self._verifier is None:
            self._verifier = LeanVerifier(self.root, self.cfg["lean"])
        return self._verifier

    # session loop -----------------------------------------------------------------
    def run(self, rounds: int, obligation_id: str | None = None, resume: str | None | bool = False) -> str:
        wf = self.cfg["workflow"]
        if rounds < 1 or rounds > wf["max_rounds_hard_limit"]:
            raise ValueError(f"--rounds must be between 1 and {wf['max_rounds_hard_limit']}")
        if obligation_id and not self.memory.get_obligation(obligation_id):
            raise ValueError(f"unknown obligation {obligation_id}")
        lock = WriterLock(self.root / self.cfg["lock_file"]).acquire()
        session = None
        try:
            if resume is not False:
                session = self.sessions.resume(resume if isinstance(resume, str) else None)
                self.display.line(f"Resuming session {session['id']} "
                                  f"(rounds completed: {session['rounds_completed']})")
            else:
                focus = obligation_id or (self.memory.open_obligations() or [{"id": None}])[0]["id"]
                session = self.sessions.start(focus)
                self.display.line(f"New session {session['id']} (focus {focus})")
            self.display.line(PRIVACY_NOTICE)
            if hasattr(self.researcher, "check_model"):
                self.researcher.check_model()
            self.refresh_knowledge(quiet=False)
            self.display.line(f"  Context mode: {self.context_mode}"
                              + (" (retrieved evidence; full dossiers only on request/fallback)"
                                 if self.context_mode == "rag" else " (full dossiers, once per conversation)"))
            deadline = time.monotonic() + wf["max_session_minutes"] * 60
            for _ in range(rounds):
                if time.monotonic() > deadline:
                    self.display.line("Session time limit reached; stopping safely.")
                    break
                session = self.memory.get_session(session["id"])
                ob = self._pick_obligation(obligation_id or session.get("focus_obligation"))
                if ob is None:
                    self.display.line("No open obligations.")
                    break
                rnd = session["rounds_completed"] + 1
                self.run_round(session["id"], rnd, ob)
                self.memory.update_session(session["id"], rounds_completed=rnd)
            self.sessions.finish(session["id"], "PAUSED")
            self.show_state()
            return session["id"]
        except KeyboardInterrupt:
            if session:
                self.sessions.finish(session["id"], "PAUSED", notes="interrupted by user")
            self.display.line("\nInterrupted; session paused. Resume with: python orchestrator.py --resume")
            raise
        except Exception as exc:
            if session:
                self.sessions.finish(session["id"], "PAUSED", notes=f"error: {exc}"[:1000])
            raise
        finally:
            lock.release()

    def _pick_obligation(self, preferred: str | None) -> dict | None:
        if preferred:
            ob = self.memory.get_obligation(preferred)
            if ob and ob["status"] in ("OPEN", "STALLED"):
                return ob
        opens = self.memory.open_obligations()
        return opens[0] if opens else None

    # one research round ------------------------------------------------------------
    def run_round(self, sid: str, rnd: int, ob: dict) -> dict:
        d, wf, mem = self.display, self.cfg["workflow"], self.memory
        d.section(f"RESEARCH ROUND {rnd}")
        d.line(f"  Obligation {ob['id']}: {ob['title']}")
        session = mem.get_session(sid)
        ctx, cinfo = self.rag.researcher(ob, session["researcher_thread"], self.context_mode)

        d.section("GPT — LEAD RESEARCHER")
        statement_first = hasattr(self.researcher, 'propose_statement')
        operation = self.researcher.propose_statement if statement_first else self.researcher.propose
        proposal, thread = operation(ob, ctx, session["researcher_thread"])
        self._after_call(sid, rnd, "researcher", "propose_statement" if statement_first else "propose", thread, cinfo)
        mem.update_session(sid, researcher_thread=thread)
        lid, rev = mem.upsert_lemma(proposal, sid, "UNDER_REVIEW")
        proposal["lemma_id"] = lid
        self._spec_hook(lid, rev, proposal)
        if statement_first:
            frozen = mem.active_spec(lid)
            if not frozen or self.spec_manager().drift(proposal, frozen):
                raise AgentError('proof construction blocked: intended claim has not been frozen faithfully')
            mem.add_message(sid, rnd, 'researcher', 'statement_intent',
                            Envelope('statement_intent', 'researcher', sid, rnd, proposal).to_json())
            proposal, thread = self.researcher.prove_frozen(proposal, frozen, thread)
            self._after_call(sid, rnd, 'researcher', 'prove_frozen', thread, None)
            mem.update_session(sid, researcher_thread=thread)
            lid, rev = mem.upsert_lemma(proposal, sid, 'UNDER_REVIEW')
            self._spec_hook(lid, rev, proposal)
        mem.add_message(sid, rnd, "researcher", "proposal", Envelope("proposal", "researcher", sid, rnd, proposal).to_json())
        d.proposal(proposal)

        if not self.verification_engine().review_needed(lid):
            # Ordinary results need formal checks, not mandatory model calls.
            mem.set_lemma_status(lid,'FORMALIZATION_PENDING')
            status=self.formalize(sid,rnd,lid,proposal,thread) if proposal['lean']['code'] else 'FORMALIZATION_PENDING'
            return {'lemma_id':lid,'status':status,'stalled':False}

        review, prev_review, pending_requests = None, None, list(proposal.get("context_requests", []))
        for cycle in range(wf["max_review_cycles"]):
            d.section("CLAUDE — REVIEWER")
            session = mem.get_session(sid)
            rctx, rinfo = self.rag.reviewer(proposal, session["reviewer_session"], self.context_mode,
                                            requests=pending_requests)
            review, rsession, model = self.reviewer.review(proposal, rctx, session["reviewer_session"])
            self._after_call(sid, rnd, "reviewer", "review", rsession, rinfo, model)
            mem.update_session(sid, reviewer_session=rsession)
            mem.add_message(sid, rnd, "reviewer", "review",
                            Envelope("review", "reviewer", sid, rnd, dict(review, model=model, lemma_id=lid)).to_json())
            mem.add_review(lid, rev, review)
            d.review(review)
            if review["verdict"] == "VALID":
                break
            mem.set_lemma_status(lid, "GAP_FOUND" if review["verdict"] == "GAP" else "REJECTED")
            if proposal["classification"] == "obstruction_report":
                break
            if prev_review and _similarity(self._objection_text(prev_review),
                                           self._objection_text(review)) >= wf["stall_similarity_threshold"]:
                self._record_stall(ob, lid, proposal, review, "reviewer raised essentially the same objections twice")
                self.refresh_knowledge()
                return {"lemma_id": lid, "status": mem.get_lemma(lid)["status"], "stalled": True}
            if cycle == wf["max_review_cycles"] - 1:
                break
            d.section("GPT — REVISION")
            requests = list(review.get("context_requests", [])) + list(proposal.get("context_requests", []))
            evidence, einfo = (self.rag.requests(requests, thread) if requests and self.context_mode != "full"
                               else (None, None))
            new, thread = self.researcher.revise(proposal, review, thread, evidence=evidence)
            self._after_call(sid, rnd, "researcher", "revise", thread, einfo)
            pending_requests = requests + list(new.get("context_requests", []))
            new["lemma_id"] = lid
            if _similarity(new["statement"] + new["proof"], proposal["statement"] + proposal["proof"]) > 0.95:
                d.line("  Revision is essentially identical to the previous argument.")
                self._record_stall(ob, lid, new, review, "researcher resubmitted essentially the same argument")
                self.refresh_knowledge()
                return {"lemma_id": lid, "status": mem.get_lemma(lid)["status"], "stalled": True}
            mem.update_session(sid, researcher_thread=thread)
            lid, rev = mem.upsert_lemma(new, sid, "UNDER_REVIEW")
            self._spec_hook(lid, rev, new)
            mem.add_message(sid, rnd, "researcher", "revision", Envelope("revision", "researcher", sid, rnd, new).to_json())
            d.proposal(new)
            prev_review, proposal = review, new

        status = self._finalize(sid, rnd, ob, lid, proposal, review, thread)
        self.refresh_knowledge()            # continuous memory: index this round's records
        return {"lemma_id": lid, "status": status, "stalled": False}

    @staticmethod
    def _objection_text(r: dict) -> str:
        return " ".join(o["issue"] for o in r["objections"]) + " " + " ".join(r["counterexamples"])

    def _record_stall(self, ob: dict, lid: str, proposal: dict, review: dict, why: str) -> None:
        majors = [o["issue"] for o in review["objections"] if o["severity"] in ("fatal", "major")]
        text = (f"[{lid}] {why}. Reviewer verdict {review['verdict']}: {review['summary']}\n"
                + "\n".join(f"- {m}" for m in majors)
                + (f"\nResearcher-reported obstruction: {proposal['obstruction']}" if proposal.get("obstruction") else ""))
        self.memory.record_obstruction(ob["id"], text)
        self.display.section("RESEARCH STALLED — OBSTRUCTION RECORDED")
        self.display.block(text, 2, 20)

    def _finalize(self, sid, rnd, ob, lid, proposal, review, thread) -> str:
        mem, d = self.memory, self.display
        verdict = review["verdict"] if review else None
        if verdict in ("FALSE", "CIRCULAR"):
            mem.set_lemma_status(lid, "REJECTED")
            mem.reject_direction(proposal["title"], f"{verdict}: {review['summary']}", lid)
            return "REJECTED"
        if verdict == "GAP":
            mem.set_lemma_status(lid, "GAP_FOUND")
            return "GAP_FOUND"
        if verdict != "VALID":
            return mem.get_lemma(lid)["status"]
        if review["reformulates_target"] or proposal["classification"] == "reformulation_of_target":
            d.line("  NOTE: reviewer/researcher classify this as a reformulation of the target — not progress.")
        if proposal["classification"] == "obstruction_report" and proposal.get("obstruction"):
            mem.record_obstruction(ob["id"], f"[{lid}] (reviewed VALID) {proposal['obstruction']}")
        if not proposal["lean"]["code"]:
            mem.set_lemma_status(lid, "INFORMALLY_PROVED")
            return "INFORMALLY_PROVED"
        mem.set_lemma_status(lid, "FORMALIZATION_PENDING")
        return self.formalize(sid, rnd, lid, proposal, thread)

    # Lean formalization (the orchestrator is the single writer) ---------------------
    def research_path(self, lid: str) -> Path:
        return self.root / self.cfg["lean"]["research_dir"] / f"{lid}.lean"

    def write_research_file(self, lid: str, code: str) -> Path:
        """Write an agent formalization. Refuses to overwrite a file that was modified
        outside the orchestrator since its last write (e.g. edited in VS Code)."""
        path = self.research_path(lid)
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            current = hashlib.sha256(path.read_bytes()).hexdigest()
            last = self.memory._one("SELECT detail FROM lean_results WHERE target=? AND stage='write' "
                                    "ORDER BY id DESC LIMIT 1", (str(path),))
            if not last or json.loads(last["detail"]).get("sha256") != current:
                raise LockError(f"{path} was modified outside the orchestrator; refusing to overwrite it. "
                                "Move your edits elsewhere or delete the file, then resume.")
        header = (f"-- Generated by HQRE orchestrator for lemma {lid}. Do not edit by hand while a\n"
                  f"-- research session is running (single-writer lock: {self.cfg['lock_file']}).\n")
        data = header + code.rstrip() + "\n"
        path.write_text(data, encoding="utf-8")
        self.memory.add_lean_result(str(path), "write", True,
                                    {"sha256": hashlib.sha256(data.encode("utf-8")).hexdigest()}, lid)
        return path

    def formalize(self, sid, rnd, lid, proposal, thread) -> str:
        d, mem, lean_cfg = self.display, self.memory, self.cfg["lean"]
        attempts = self.cfg["workflow"].get("max_lean_fix_attempts", 2)
        for attempt in range(attempts + 1):
            names = proposal["lean"]["theorem_names"]
            bad = [n for n in names if not n.startswith(lean_cfg["research_namespace"] + ".")]
            d.section("LEAN — VERIFIER")
            # Pre-write scan: code that could execute (#eval, initialize, IO, …) is never
            # written into the workspace, so neither Lake nor the VS Code Lean server runs it.
            pre = self.verifier.scan_agent_code(proposal["lean"]["code"], f"{lid}.lean")
            if pre.ok:
                path = self.write_research_file(lid, proposal["lean"]["code"])
                rep = self.verifier.verify_research_file(path, names)
            else:
                path = None
                rep = VerificationReport(f"{lid}.lean (rejected before writing to disk)")
                rep.add(pre)
            if bad:
                rep.add(StageResult("naming", False, f"theorems outside {lean_cfg['research_namespace']}: {bad}"))
            if not names:
                rep.add(StageResult("naming", False, "no theorem_names supplied"))
            self.record_report(rep, lid)
            d.verification(rep)
            if path is not None:
                rel = path.relative_to(self.root) if path.is_relative_to(self.root) else path
                mem.update_lemma_fields(lid, lean_module=str(rel), lean_theorems=json.dumps(names))
            try:
                self.spec_manager().record_formalization(lid, rep)
            except Exception as exc:
                d.line(f"  [SPEC] WARNING: verification records not written: {exc}")
            mem.add_message(sid, rnd, "verifier", "verification",
                            Envelope("verification", "verifier", sid, rnd, rep.to_dict()).to_json())
            core_ok = all((rep.stage(s) is not None and rep.stage(s).ok) for s in ("scan", "build", "axiom_audit")) \
                and not any(s.stage == "naming" for s in rep.stages)
            if core_ok:
                specs = self.spec_manager()
                if len(names) == 1 and specs.active_ispec(lid):
                    # The registered name must be the full frozen claim, never an automatically
                    # selected supporting declaration. Comparison itself remains kernel checked.
                    specs.compare(lid, candidate=names[0], display=d)
                evidence=self.verification_engine().verify(lid)
                d.line(f"  Continuous verification: {evidence['result']} (certificate {evidence['certificate_id']}; exact hypotheses retained)")
                sm = rep.stage("statement_match")
                if sm is not None and sm.ok:
                    full = self.verifier.verify_trusted(full=True)
                    self.record_report(full, None)
                    d.verification(full)
                    self.apply_verification_statuses(full)
                    if mem.get_lemma(lid)["status"] == "FORMALLY_VERIFIED":
                        return "FORMALLY_VERIFIED"
                d.line("  Compiled and axiom-clean. Status stays FORMALIZATION_PENDING. Next: independent statement")
                d.line(f"  audit (--request-statement-audit {lid}), --compare-spec {lid}, human --inspect / signed --approve,")
                d.line("  then --verify --full (the challenge statement is generated from the independent specification).")
                return "FORMALIZATION_PENDING"
            if attempt == attempts:
                break
            d.section("GPT — LEAN REPAIR")
            new, thread = self.researcher.fix_lean(proposal, rep.to_dict(), thread)
            new["lemma_id"] = lid
            if _similarity(new["statement"], proposal["statement"]) < 0.9:
                d.line("  The repair changed the mathematical statement; it must be reviewed again next round.")
                self._spec_hook(lid, mem.upsert_lemma(new, sid, "UNDER_REVIEW")[1], new)
                return "UNDER_REVIEW"
            self._spec_hook(lid, mem.upsert_lemma(new, sid, "FORMALIZATION_PENDING")[1], new)
            proposal = new
            if not proposal["lean"]["code"]:
                break
        return "FORMALIZATION_PENDING"

    def record_report(self, rep: VerificationReport, lid: str | None) -> None:
        for s in rep.stages:
            self.memory.add_lean_result(rep.target, s.stage, bool(s.ok),
                                        {"ok": s.ok, "detail": s.detail, "data": s.data}, lid)
        for dcl in rep.declarations:
            if dcl.get("found"):
                self.memory.record_axioms(dcl["name"], dcl["kind"], dcl["axioms"], bool(dcl.get("approved")))

    # trusted-library verification ---------------------------------------------------
    def verify(self, full: bool) -> VerificationReport:
        d = self.display
        d.section("LEAN — VERIFIER")
        d.line(f"  Target: {self.cfg['lean']['trusted_library']} against {self.cfg['lean']['challenge_file']}"
               f" ({'full: kernels + export + statement match' if full else 'build + axiom audit'})")
        try:
            gen = self.approvals().generate_challenge()
            if gen["changed"] or gen["approved"]:
                d.line(f"  approved statements regenerated from valid signed approvals: {gen['approved'] or 'none'}"
                       + (f" — PROBLEMS: {gen['problems']}" if gen["problems"] else ""))
        except Exception as exc:
            d.line(f"  WARNING: approved challenge statements not regenerated: {exc}")
        rep = self.verifier.verify_trusted(full=full)
        self.record_report(rep, None)
        d.verification(rep)
        self.apply_verification_statuses(rep)
        d.line(f"\n  Result: {'ALL MANDATORY STAGES PASSED' if rep.mandatory_ok else 'NOT fully verified'}"
               f" — final target {self.final_target}: {self.final_target_status()}")
        return rep

    def apply_verification_statuses(self, rep: VerificationReport) -> None:
        """Map audited declarations back to lemma records.

        Trusted-library theorems (hand-written, human-approved challenge statements) are tracked as
        lemmas keyed by their Lean name. A research lemma becomes FORMALLY_VERIFIED only through its
        approved theorem — generated after a SIGNED human approval of its verification package, with the
        independent specification as statement — passing every mandatory stage, with the approval still
        valid for the artifacts on disk and, for critical results, an independent expert review. Nothing
        is promoted while the infrastructure / approved specification files lack a valid signed
        authorization. A lemma that no longer satisfies these requirements is downgraded."""
        mem, d = self.memory, self.display
        am = self.approvals()
        infra_ok, infra_problems = am.infra_signed_ok()
        if not infra_ok:
            d.line("  PROMOTION WITHHELD (no status raised): " + "; ".join(infra_problems))
        sm = rep.stage("statement_match")
        justified = set((sm.data if sm else {}).get("justified", []))

        def passed(dcl: dict) -> bool:
            return bool(rep.mandatory_ok and dcl.get("found") and dcl.get("approved") and dcl["name"] in justified)

        owner: dict[str, str] = {}
        for lemma in mem.lemmas():
            for n in json.loads(lemma.get("lean_theorems") or "[]"):
                if lemma["id"] != n:                      # research lemma (not a trusted-library row)
                    owner.setdefault(n, lemma["id"])
        approved_names = {am.approved_name(lid):lid for lid in am.current_approvals()}
        owner.update(approved_names)
        by_lemma: dict[str, dict[str, bool]] = {}
        for dcl in rep.declarations:
            if not dcl.get("found"):
                continue
            lid = owner.get(dcl["name"])
            if lid:
                by_lemma.setdefault(lid, {})[dcl["name"]] = passed(dcl)
            elif infra_ok:
                mem.upsert_foundation(dcl["name"], dcl.get("type", ""),
                                      "FORMALLY_VERIFIED" if passed(dcl) else "FORMALIZATION_PENDING")
        spec_check = None
        build = rep.stage("build")
        if build is not None and build.ok and any(n in approved_names for r in by_lemma.values() for n in r):
            try:
                spec_check = am.challenge_spec_check()
            except Exception as exc:
                spec_check = {"ok": False, "results": {}, "error": str(exc)}
        for lid, results in by_lemma.items():
            lemma = mem.get_lemma(lid)
            name = am.approved_name(lid)
            required = [name] if name in results else json.loads(lemma.get("lean_theorems") or "[]")
            formal_ok = bool(required) and all(results.get(n) for n in required)
            if self.verification_engine().importance(lid)=='final':
                final=self.verification_engine().verify(lid,fresh=True)
                formal_ok = formal_ok and final['result']=='PASSED' and final['checks']['fresh_clean_final']['status']=='PASSED'
            ok, reasons = am.promotion_check(lid, formal_ok, spec_check if name in results else None)
            if name in results:
                am.record_full_verification(lid, rep, results, ok, reasons, spec_check)
            if ok:
                if lemma["status"] != "FORMALLY_VERIFIED":
                    mem.set_lemma_status(lid, "FORMALLY_VERIFIED")
                    d.line(f"  Lemma {lid} → FORMALLY_VERIFIED ({', '.join(required)}; signed human approval valid)")
                continue
            if lemma["status"] == "FORMALLY_VERIFIED":
                mem.set_lemma_status(lid, "FORMALIZATION_PENDING")
                d.line(f"  Lemma {lid} no longer satisfies the promotion requirements → FORMALIZATION_PENDING")
            d.line(f"  Lemma {lid} not promoted: " + "; ".join(reasons[:4]))
        for lemma in mem.lemmas("FORMALLY_VERIFIED"):         # research status not backed by this verification
            if re.match(r"^L[0-9]{4,}$", lemma["id"]) and lemma["id"] not in by_lemma:
                mem.set_lemma_status(lemma["id"], "FORMALIZATION_PENDING")
                d.line(f"  Lemma {lemma['id']} no longer satisfies the promotion requirements (no approved theorem of it "
                       "was verified in this run) → FORMALIZATION_PENDING")

    @property
    def final_target(self) -> str:
        return self.cfg["lean"].get("final_target", DEFAULT_FINAL_TARGET)

    def final_target_status(self) -> str:
        for row in self.memory.latest_axioms():
            if row["declaration"] == self.final_target:
                return "DECLARATION EXISTS — requires full audit"
        return "OPEN (no proof declaration in the project)"

    # external audit (DeepSeek workspace) -------------------------------------------------
    def init_audit_workspace_cmd(self) -> int:
        d = self.display
        res = self.audit_manager(with_knowledge=False).init_workspace()
        d.section("EXTERNAL AUDIT WORKSPACE")
        d.line(f"  workspace: {res['workspace']}")
        d.line(f"  created: {', '.join(res['created']) or 'nothing new (documents/schemas/examples regenerated)'}")
        for p in res["problems"]:
            d.line(f"  PROBLEM: {p}")
        d.line("  requests/, snapshots/, schemas/, examples/: read-only (444/555); completed/: writable.")
        d.line("  NOTE: same-user permissions are a guard rail, not OS isolation; integrity is enforced at import.")
        return 1 if res["problems"] else 0

    def request_audit_cmd(self, target: str) -> int:
        d = self.display
        m = self.audit_manager()
        res = m.request(target)
        d.section("EXTERNAL AUDIT REQUEST EXPORTED")
        d.line(f"  audit id:   {res['audit_id']}")
        d.line(f"  lemma:      {res['lemma_id']} revision {res['revision']}")
        d.line(f"  snapshot:   {res['snapshot']} ({res['files']} files, sha256 {res['snapshot_hash'][:16]}…)")
        d.line(f"  request:    {res['request']}")
        if res["included_from_package"]:
            d.line(f"  reused from audits/{res['lemma_id']}/: {len(res['included_from_package'])} file(s)")
        if res["critical"]:
            d.line(f"  CRITICAL:   {res['critical']}")
        lemma = self.memory.get_lemma(res["lemma_id"])
        d.line(f"  states:     verification={lemma['status']} (unchanged), external audit={lemma['external_audit_status']}")
        d.line("  next: open the audit workspace in DeepSeek Harness Desktop and say: "
               "\"Audit the latest pending research result according to the external audit protocol.\"")
        return 0

    def list_audits_cmd(self) -> int:
        d = self.display
        d.section("EXTERNAL AUDITS")
        rows = self.memory.external_audits()
        if not rows:
            d.line("  none yet")
        for a in rows:
            d.line(f"  {a['audit_id']}  {a['lemma_id']} r{a['revision']}  {a['status']:<10} "
                   f"verdict={a['overall_verdict'] or '-'}{'  CRITICAL' if a['critical'] else ''}  "
                   f"created={a['created_at']} imported={a['imported_at'] or '-'}")
        return 0

    def audit_status_cmd(self) -> int:
        d, m = self.display, self.audit_manager(with_knowledge=False)
        d.section("EXTERNAL AUDIT STATUS")
        d.line(f"  workspace: {m.ws}")
        for p in m.check_workspace() + m.permission_report():
            d.line(f"  PROBLEM: {p}")
        rows = self.memory.external_audits()
        counts: dict[str, int] = {}
        for a in rows:
            counts[a["status"]] = counts.get(a["status"], 0) + 1
        d.line("  audits: " + (", ".join(f"{k}={v}" for k, v in sorted(counts.items())) or "none"))
        if m.ws.exists():
            files, warns = m.discover()
            waiting = []
            for f in files:
                aid = f.name[:-len(".report.json")] if f.name.endswith(".report.json") else None
                row = self.memory.external_audit(aid) if aid else None
                if row and row["status"] == "PENDING":
                    waiting.append(f.name)
            d.line(f"  reports awaiting import: {waiting or 'none'}")
            for w in warns:
                d.line(f"  WARNING: {w}")
        d.line("  lemmas:")
        for l in self.memory.lemmas():
            if l.get("external_audit_status") or l["id"] in {a["lemma_id"] for a in rows}:
                d.line(f"    {l['id']} verification={l['status']} external_audit={l.get('external_audit_status') or '-'}")
        elig = m.eligible()
        d.line("  eligible for a new request: " + (", ".join(f"{e['id']} r{e['revision']}" for e in elig) or "none"))
        for e in self.memory.audit_events(limit=8):
            d.line(f"  event {e['created_at']} {e['event']:<10} {e['audit_id'] or '-'} {sanitize(e['detail'], 160)}")
        return 0

    def show_audit_cmd(self, target: str) -> int:
        d, m = self.display, self.audit_manager(with_knowledge=False)
        rows = m.resolve(target)
        if not rows:
            d.line(f"No external audit for {target}.")
            return 1
        for a in rows:
            d.section(f"EXTERNAL AUDIT {a['audit_id']}")
            d.line(f"  lemma {a['lemma_id']} revision {a['revision']} — status {a['status']}"
                   + (f" — CRITICAL: {a['critical_reason']}" if a["critical"] else ""))
            d.line(f"  request {a['request_path']}  snapshot {a['snapshot_path']} (sha256 {a['snapshot_hash'][:16]}…)")
            try:
                m._verify_snapshot(a)
                d.line("  integrity now: snapshot and request unchanged since export")
            except Exception as exc:
                d.line(f"  integrity now: PROBLEM — {exc}")
            if a["report"]:
                d.line(f"  imported {a['imported_at']} from {a['report_path']} (sha256 {a['report_sha256'][:16]}…)")
                d.block(m.findings_text(a), 4, 80)
            if a["notes"]:
                d.line(f"  notes: {sanitize(a['notes'], 400)}")
            for e in m.memory.audit_events(a["audit_id"], limit=10):
                d.line(f"  event {e['created_at']} {e['event']} {sanitize(e['detail'], 200)}")
        lemma = self.memory.get_lemma(rows[-1]["lemma_id"])
        if lemma:
            d.line(f"\n  lemma {lemma['id']}: verification status {lemma['status']} (external audits never change it); "
                   f"external audit status {lemma.get('external_audit_status') or '-'}")
        return 0

    def import_audit_cmd(self, target: str) -> int:
        d, m = self.display, self.audit_manager()
        results = m.import_reports(target)
        d.section("EXTERNAL AUDIT IMPORT")
        if not results:
            d.line("  no new report found in completed/")
            return 0
        rc = 0
        for r in results:
            if r.get("accepted") and r.get("kind") == "STATEMENT_AUDIT":
                row = self.memory.external_audit(r["audit_id"])
                d.line(f"  ACCEPTED statement audit {r['file']} → {r['lemma_id']}: {r['verdict']}")
                d.block(m.findings_text(row), 4, 40)
                if r.get("ispec"):
                    d.line(f"  independent Lean specification {r['ispec']} → module {r['module']} (policy-scanned; "
                           f"elaborated by Lean at --compare-spec {r['lemma_id']})")
                else:
                    d.line("  no usable independent Lean specification" + (f": {r['policy_problems'][:3]}"
                                                                           if r.get("policy_problems") else ""))
                d.line(f"  verification status unchanged: {r['verification_status']} (AI_STATEMENT_AUDITED recorded "
                       "separately; an AI statement audit is not approval)")
                continue
            if r.get("accepted"):
                row = self.memory.external_audit(r["audit_id"])
                d.line(f"  ACCEPTED {r['file']} → {r['lemma_id']} r{r['revision']}: {r['verdict']}")
                d.block(m.findings_text(row), 4, 60)
                d.line(f"  verification status unchanged: {r['verification_status']} — an AI audit is not approval; "
                       "FORMALLY_VERIFIED still requires the human-approved challenge and --verify --full.")
                if r.get("critical"):
                    d.line(f"  CRITICAL: {r['critical']}")
                if r["findings_open"]:
                    d.line("  LEAD RESEARCHER (Codex): evaluate each finding; repair the proof/Lean code or record the "
                           "obstruction; never edit approved specifications (Definitions.lean, HQChallenge.lean).")
            else:
                rc = 1
                d.line(f"  REJECTED {r.get('file')}: {sanitize(r['reason'], 400)}")
        return rc

    # independent statement auditing ---------------------------------------------------------
    def freeze_spec_cmd(self, lid: str, spec_file: str | None, reason: str | None) -> int:
        d = self.display
        res = self.spec_manager().freeze(lid, spec_file, reason)
        spec = res["spec"]
        d.section("FROZEN SPECIFICATION")
        if not res["changed"]:
            d.line(f"  {spec['spec_id']} unchanged (identical content) — nothing recorded")
            return 0
        d.line(f"  {spec['spec_id']}  sha256 {spec['sha256']}  origin {json.loads(spec['origin']).get('kind')}")
        if res["previous"]:
            d.line(f"  replaces {res['previous']['spec_id']} (SUPERSEDED); {res['invalidated']} verification record(s) "
                   "invalidated; independent specifications of the old claim are STALE")
        d.block(json.loads(spec["content"])["informal_claim"], 4, 12)
        return 0

    def show_spec_cmd(self, lid: str) -> int:
        d, sm = self.display, self.spec_manager()
        specs = self.memory.frozen_specs(lid)
        d.section(f"FROZEN SPECIFICATIONS — {lid}")
        if not specs:
            d.line("  none (run --freeze-spec)")
            return 1
        for sp in specs:
            c = json.loads(sp["content"])
            d.line(f"  v{sp['version']} {sp['spec_id']} [{sp['status']}] {sp['created_at']} origin="
                   f"{json.loads(sp['origin']).get('kind')} reason: {sp['reason']}")
            if sp["status"] == "ACTIVE":
                d.block("claim: " + c["informal_claim"], 4, 12)
                for h in c["hypotheses"]:
                    d.line(f"    hypothesis ({h['kind']}): {h['text'][:200]}")
                if c["unspecified_fields"]:
                    d.line(f"    not stated separately: {', '.join(c['unspecified_fields'])}")
        for e in self.memory.spec_events(lid, 8):
            d.line(f"  event {e['created_at']} {e['event']} {sanitize(e['detail'], 160)}")
        isp = sm.active_ispec(lid)
        d.line(f"  independent specification: {isp['ispec_id'] + ' (' + isp['module'] + ')' if isp else 'none current'}")
        return 0

    def request_statement_audit_cmd(self, target: str, correction: bool = False) -> int:
        d = self.display
        res = self.spec_manager().request(target,correction=correction)
        d.section("STATEMENT AUDIT REQUEST EXPORTED (blind)")
        d.line(f"  audit id:   {res['audit_id']}  (kind STATEMENT_AUDIT)")
        d.line(f"  lemma:      {res['lemma_id']}  frozen specification {res['spec_id']}")
        d.line(f"  snapshot:   {res['snapshot']} ({res['files']} files: frozen claim, definitions, dependencies, "
               "environment — no candidate, proof, review or earlier verdict)")
        if res["critical"]:
            d.line(f"  CRITICAL:   {res['critical']}")
        for w in res["warnings"]:
            d.line(f"  WARNING:    {w}")
        if res["note"]:
            d.line(f"  note:       {res['note']}")
        d.line("  next: open a NEW DeepSeek session in the audit workspace and paste the STATEMENT prompt from its README.")
        return 0

    def compare_spec_cmd(self, lid: str, candidate: str | None) -> int:
        d = self.display
        d.section(f"STATEMENT COMPARISON — {lid}")
        res = self.spec_manager().compare(lid, candidate, display=d)
        if res.get("stopped"):
            d.line(f"  STOPPED at {res['stopped']}: {sanitize(res['reason'], 400)}")
        else:
            d.line(f"  outcome: {res['outcome']} → INDEPENDENT_SPEC_MATCHED {res['match_result']} — {res['reason']}")
            for w in res["warnings"]:
                d.line(f"  warning: {w}")
            d.line(f"  axiom audit: {'ok' if res['axiom_audit'] else 'FAILED'}; kernel replay: "
                   f"{'ok' if res['kernel'] else ('unavailable' if res['kernel'] is None else 'FAILED')}")
        d.line(f"  AUTOMATED_VERIFICATION_PASSED: {'yes — HUMAN_REVIEW_PENDING (--inspect ' + lid + ')' if res['automated'] else 'no'}"
               + (f" | CRITICAL: {res['critical']}" if res.get("critical") else ""))
        d.line("  (status unchanged: automated checks never assign FORMALLY_VERIFIED)")
        return 0 if res.get("automated") else 1

    def verification_status_cmd(self, lid: str | None) -> int:
        d, sm = self.display, self.spec_manager()
        ids = [lid] if lid else sorted({r["lemma_id"] for r in self.memory.verification_records()}
                                       | {s["lemma_id"] for s in self.memory.frozen_specs()})
        d.section("VERIFICATION STATUS (each check recorded separately; FORMALLY_VERIFIED only via signed approval)")
        st0 = sm.infra.status()
        d.line(f"  infrastructure {st0['current']['infra_version']} / {st0['current']['specs_version']}: "
               + ("authorized" + (" (signed)" if st0["signed"] else " (unsigned operator record)") if st0["authorized"]
                  else f"NOT authorized — changed: {st0['changed'][:6]}"))
        am = self.approvals()
        for b in am.unsupported_statuses():
            d.line(f"  ALERT: {b['lemma_id']} is FORMALLY_VERIFIED without a valid signed approval: {b['problems']}")
        for x in ids:
            st = sm.status_of(x)
            d.line(f"\n  {x} [{st['lemma']['status']}] {st['lemma']['title'][:70]}" + (f"  CRITICAL: {st['critical']}" if st["critical"] else ""))
            d.line(f"    frozen spec: {st['spec']['spec_id'] if st['spec'] else '-'}; independent spec: "
                   f"{st['ispec']['ispec_id'] if st['ispec'] else '-'}" + ("; DRIFT recorded" if st["drift"] else ""))
            imported=sm.memory.independent_specs(x)
            if imported:
                d.line('    INDEPENDENT_SPEC_COMPILED      '+sm.compilation_status(imported[-1])['result'])
            for name in ("FORMALIZATION_PENDING", "AI_STATEMENT_AUDITED", "AXIOM_AUDITED", "KERNEL_VERIFIED",
                         "INDEPENDENT_SPEC_MATCHED", "AUTOMATED_VERIFICATION_PASSED", "HUMAN_REVIEW_PENDING",
                         "EXPERT_REVIEW_PENDING", "CHALLENGE_GENERATED", "FULL_KERNEL_REPLAY", "FULL_AXIOM_AUDIT",
                         "CHALLENGE_MATCHED", "EXTERNAL_KERNELS", "COMPARATOR", "APPROVED_ARTIFACT_INTEGRITY",
                         "FULL_VERIFICATION"):
                ch = st["checks"].get(name)
                if not ch:
                    continue
                det = ch["detail"]
                note = det.get("outcome") or det.get("detail") or det.get("verdict") or "" if isinstance(det, dict) else det
                d.line(f"    {name:<30} {ch['result']:<10} {'valid' if ch['valid'] else 'INVALID: ' + '; '.join(ch['problems'])[:120]}"
                       f"  {sanitize(str(note), 90)}")
            dec, probs = am.valid_approval(x)
            d.line(f"    {'HUMAN APPROVAL':<30} " + (f"VALID {dec['decision_id']} by {dec['signer']} ({dec['signer_fingerprint']})"
                                                     if dec else f"none valid ({'; '.join(probs[:2])[:150]})"))
            if not dec:
                d.line('    HUMAN_APPROVAL_PENDING        signed PI approval is a separate downstream requirement')
            d.line(f"    {'FORMALLY_VERIFIED':<30} " + ("yes" if st["lemma"]["status"] == "FORMALLY_VERIFIED" else
                                                        "no — requires signed approval (--approve) + --verify --full"
                                                        ))
        return 0

    def authorize_infra_cmd(self, reason: str, signature_file: str | None, signing_key: str | None) -> int:
        d, am = self.display, self.approvals()
        st = am.specs.infra.status()
        d.section("VERIFICATION INFRASTRUCTURE AUTHORIZATION")
        d.line(f"  current: {st['current']['infra_version']} / {st['current']['specs_version']}")
        d.line(f"  changed since the last authorization: {st['changed'] or 'nothing'}")
        sig = Path(signature_file).read_text() if signature_file else None
        interactive = sys.stdin.isatty() and not sig
        if interactive and not am.anchor.problems():
            typed = input("  Type 'authorize' to sign this infrastructure version with YOUR approval key: ")
            if typed.strip() != "authorize":
                d.line("  cancelled — nothing recorded")
                return 1
        res = am.authorize_infra(reason, signature=sig, key=Path(signing_key) if signing_key else None,
                                 interactive=interactive)
        if not res["recorded"]:
            d.line("  already authorized — nothing recorded")
            return 0
        d.line(f"  recorded {res['version']} ({'SIGNED by ' + str(res['signer']) + ' ' + str(res['fingerprint']) if res['signed'] else 'UNSIGNED operator record'})"
               f"; {res['invalidated']} verification record(s) of other versions invalidated")
        if not res["signed"]:
            d.line("  UNSIGNED: enables automated checks only. Human approval and FORMALLY_VERIFIED require a signed")
            d.line("  authorization: run this command in a terminal with the approval key, or sign this message with")
            d.line("  `ssh-keygen -Y sign -n hq-infra-authorization -f KEY msg.txt` and pass --signature msg.txt.sig:")
            d.block(res["message"], 4, 12)
        return 0

    # human approval -----------------------------------------------------------------------------
    def pending_cmd(self) -> int:
        d, am = self.display, self.approvals()
        p = am.pending()
        d.section("HUMAN APPROVAL QUEUE")
        probs = am.anchor.problems()
        d.line(f"  trust anchor: {am.anchor.allowed_signers} — " + ("; ".join(probs) if probs else
               ", ".join(f"{','.join(e['principals'])} {e['fingerprint']} ns={e['namespaces'] or 'any'}" for e in am.anchor.entries())))
        ok, iprobs = am.infra_signed_ok()
        d.line(f"  infrastructure: {'signed authorization valid' if ok else 'NOT signed-authorized — ' + '; '.join(iprobs)[:200]}")
        labels = {"awaiting_approval": "awaiting human approval (AUTOMATED_VERIFICATION_PASSED, HUMAN_REVIEW_PENDING)",
                  "approved_awaiting_verification": "approved — awaiting --verify --full",
                  "awaiting_expert_review": "optional scientific expert review (not a certification gate)",
                  "invalidated": "approval INVALIDATED (approved artifacts changed)", "rejected": "rejected by the human",
                  "not_ready": "not ready (automated checks missing/failed)"}
        for key, label in labels.items():
            rows = p[key]
            d.line(f"  {label}: {len(rows)}")
            for r in rows:
                extra = r.get("reason") or r.get("decision_id") or ""
                d.line(f"    {r['lemma_id']} r{r.get('revision', '-')} {r.get('package_sha256', '')[:12]} "
                       f"{'CRITICAL ' if r.get('critical') else ''}{sanitize(str(extra), 160)}")
        d.line("  inspect: --inspect LEMMA   approve: --approve LEMMA --revision N   reject: --reject LEMMA --reason TEXT")
        return 0

    def inspect_cmd(self, lid: str, revision: int | None) -> int:
        res = self.approvals().inspect(lid, revision)
        self.display.section(f"INSPECTION REPORT — {lid}")
        print(res["text"], file=self.display.stream)
        self.display.line(f"  saved: {res['paths']['report']}")
        for k in (".package.json", ".approve.msg", ".expert.msg"):
            if k in res["paths"]:
                self.display.line(f"  saved: {res['paths'][k]}")
        return 0 if res["package"] else 1

    def _show_scope(self, am: ApprovalManager, pkg: dict) -> None:
        d = self.display
        st = am.specs.status_of(pkg["lemma_id"])
        f = pkg.get('human_statement') or json.loads(st["ispec"]["formalization"])
        d.line(f"  lemma {pkg['lemma_id']} revision r{pkg['revision']}: {pkg['title']}")
        d.line(f"  CRITICAL: {pkg['critical']}" if pkg["critical"] else "  critical: no")
        d.block("frozen claim: " + json.loads(st["spec"]["content"])["informal_claim"], 4, 10)
        d.line(f"  candidate theorem: {pkg['candidate']['theorem']} ({pkg['candidate_proof_source']['path']})")
        d.block("challenge statement to be generated (from the independent specification):\n"
                f"theorem {am.approved_name(pkg['lemma_id'])} :\n    {am.challenge_statement(f)}", 4, 12)
        d.line(f"  comparison: {pkg['comparison']['outcome']}; package sha256 {package_sha(pkg)}")
        for k in ("frozen_spec", "candidate_proof_source", "independent_spec", "definitions"):
            v = pkg[k] or {}
            d.line(f"    {k:<24} {v.get('sha256') or v.get('module_sha256')}")
        d.line(f"    {'infrastructure':<24} {pkg['infrastructure_version']} / {pkg['approved_specifications_version']}")
        d.line(f"  full report: --inspect {pkg['lemma_id']}")

    def approve_cmd(self, lid: str, revision: int | None, signature_file: str | None, signing_key: str | None) -> int:
        d, am = self.display, self.approvals()
        pkg = am.package(lid, revision)
        d.section("HUMAN APPROVAL — EXACT SCOPE")
        self._show_scope(am, pkg)
        ok, probs = am.infra_signed_ok()
        if not ok:
            d.line("  REFUSED: " + "; ".join(probs) + " — HUMAN_REVIEW_PENDING unchanged")
            return 1
        sig = Path(signature_file).read_text() if signature_file else None
        if sig is None:
            if not sys.stdin.isatty():
                d.line("  REFUSED: approval requires the human approver at an interactive terminal (or a signature "
                       "file produced with the human's key). Nothing approved; HUMAN_REVIEW_PENDING unchanged.")
                return 1
            msg = am.message("APPROVE", package_sha(pkg), lid, pkg["revision"], pkg["infrastructure_version"])
            d.block("message to be signed:\n" + msg, 4, 12)
            typed = input(f"  Type '{lid} r{pkg['revision']}' to approve exactly this scope: ")
            if typed.strip() != f"{lid} r{pkg['revision']}":
                d.line("  cancelled — nothing approved")
                return 1
        res = am.approve(lid, pkg["revision"], signature=sig, key=Path(signing_key) if signing_key else None)
        if res["package_sha256"] != package_sha(pkg):
            d.line("  WARNING: the artifacts changed while the scope was displayed; the signature covers the newer package.")
        d.line(f"  APPROVED {res['decision_id']} — signer {res['signer']} ({res['fingerprint']})")
        g = res["challenge"]
        d.line(f"  {self.cfg['lean']['challenge_file']} regenerated (approved: {g['approved']})"
               + (f" — PROBLEMS: {g['problems']}" if g["problems"] else " — generated statements match the signed specifications"))
        d.line("  next: --verify --full (the status becomes FORMALLY_VERIFIED only if every mandatory check passes"
               + (" and an independent expert review is recorded" if pkg["critical"] else "") + ")")
        return 0

    def reject_cmd(self, lid: str, reason: str | None, revision: int | None, signature_file: str | None,
                   signing_key: str | None) -> int:
        d, am = self.display, self.approvals()
        pkg = am.package(lid, revision)
        d.section("HUMAN REJECTION — EXACT SCOPE")
        self._show_scope(am, pkg)
        sig = Path(signature_file).read_text() if signature_file else None
        if sig is None and not sys.stdin.isatty():
            d.line("  REFUSED: a rejection is a signed human decision (interactive terminal or --signature).")
            return 1
        res = am.reject(lid, reason or "", pkg["revision"], signature=sig, key=Path(signing_key) if signing_key else None)
        d.line(f"  REJECTED {res['decision_id']} — signer {res['signer']}; reason returned to the researcher (checkpoint).")
        return 0

    def expert_review_cmd(self, lid: str, signature_file: str | None, revision: int | None) -> int:
        d, am = self.display, self.approvals()
        if not signature_file:
            raise ApprovalError("--expert-review needs --signature FILE (signed by the expert's own key)")
        res = am.expert_review(lid, Path(signature_file).read_text(), revision)
        d.section("INDEPENDENT EXPERT REVIEW RECORDED")
        d.line(f"  {res['decision_id']} — expert {res['signer']} ({res['fingerprint']}); package {res['package_sha256'][:16]}…")
        return 0

    # knowledge base (RAG) commands ------------------------------------------------------
    def index_cmd(self, force: bool = False) -> int:
        d, kb = self.display, self.knowledge
        d.section("KNOWLEDGE BASE — " + ("REINDEX" if force else "INDEX"))
        if force:
            kb.reset()
        st = kb.index(self.memory)
        for k in ("docs_scanned", "docs_unchanged", "docs_reparsed", "docs_duplicate", "docs_missing", "chunks_new",
                  "chunks_duplicate", "memory_records_new", "memory_records_unchanged", "embeddings_new",
                  "embeddings_reused", "extract_seconds", "embed_seconds", "seconds", "embedder"):
            v = st.get(k)
            d.line(f"  {k:<26} {round(v, 3) if isinstance(v, float) else v}")
        for k in ("rechunk_reason", "embedder_warning"):
            if st.get(k):
                d.line(f"  NOTE: {st[k]}")
        return 0

    def index_status_cmd(self) -> int:
        d, st = self.display, self.knowledge.status()
        d.section("KNOWLEDGE BASE STATUS")
        d.line(f"  database: {st['database']}")
        for doc in st["documents"]:
            w = json.loads(doc["warnings"] or "[]")
            d.line(f"  [{doc['status']:<10}] v{doc['version']} {doc['name']:<52} {doc['pages']:>3}p "
                   f"{doc['chars']:>7,} chars sha256={doc['sha256'][:12]}" + (f"  ⚠ {len(w)} extraction warning(s)" if w else ""))
        stale = self.knowledge.stale_documents()
        d.line(f"  stale (changed on disk, not yet indexed): {stale or 'none'}")
        d.line("  chunks by kind:      " + ", ".join(f"{r['kind']}={r['n']}" for r in st["chunks_by_kind"]))
        d.line("  chunks by status:    " + ", ".join(f"{r['epistemic']}{'(trusted)' if r['trusted'] else ''}={r['n']}"
                                                    for r in st["chunks_by_epistemic"]))
        d.line("  chunks by source:    " + ", ".join(f"{r['source']}={r['n']}" for r in st["chunks_by_source"]))
        d.line(f"  duplicates:          {st['duplicates']}")
        d.line("  embeddings:          " + ", ".join(f"{r['model']} ({r['dim']}-d) ×{r['n']}" for r in st["embeddings"]))
        d.line("  dependency graph:    " + ", ".join(f"{r['kind']}={r['n']}" for r in st["edges"]))
        d.line(f"  circular dependencies flagged: {len(st['cycles'])}")
        for c in st["cycles"][:5]:
            d.line(f"    cycle: {', '.join(json.loads(c['nodes'])[:6])}")
        if st["last_runs"]:
            r = st["last_runs"][0]
            d.line(f"  last index run: {r['started_at']} ({r['seconds']}s)")
        return 0

    def retrieve_cmd(self, query: str, budget: int | None, kinds: list[str] | None, trusted_only: bool) -> int:
        d, kb = self.display, self.knowledge
        if kb.status()["chunks_by_kind"] == []:
            d.line("Knowledge base is empty — run: python orchestrator.py --index")
            return 1
        res = kb.retrieve(query, budget or int(self.cfg["rag"]["researcher_budget_tokens"]),
                          kinds=kinds, trusted_only=trusted_only)
        d.section(f"RETRIEVE: {query}")
        d.line(f"  {len(res.items)} item(s), ~{res.tokens:,}/{res.budget:,} tokens, {res.latency_ms:.0f} ms, "
               f"dependency coverage {res.dependency_coverage:.0%}, omitted {len(res.omitted)}")
        for it in res.items:
            c = it.chunk
            via = f" (needed by {it.via})" if it.via else ""
            d.line(f"\n  ▸ {c['id']}  [{it.reason}{via}] score={it.score:.4f} ~{it.tokens} tok")
            d.line(f"    {kb.provenance(c)}")
            d.block(c["content"][:500] + (" …" if len(c["content"]) > 500 else ""), 4, 8)
        for dep, by in res.omitted[:10]:
            d.line(f"  omitted dependency (budget): {dep} needed by {by}")
        return 0

    def benchmark_cmd(self, live: bool = False) -> int:
        from core.rag_benchmark import run
        d = self.display
        d.section("RAG BENCHMARK" + (" (+ live token usage)" if live else ""))
        if live:
            d.line("  " + PRIVACY_NOTICE)
        out = run(self, live=live)
        d.line(f"  embedder: {out['embedder']}")
        if "index_cold" in out:
            ic = out["index_cold"]
            d.line(f"  indexing cold: {ic['seconds']}s ({ic['chunks']} chunks; extract {ic['extract_seconds']}s, "
                   f"embed {ic['embed_seconds']}s) | incremental no-op: {out['index_incremental_noop']['seconds']}s")
        d.line(f"  chunks: {out['chunks_current']} | duplicate rate {out['duplicate_rate']:.1%} | "
               f"cycles flagged {out['cycles_flagged']}")
        for label, key in (("cross-lingual", "relevance"), ("notation", "relevance_notation")):
            for name, r in out[key].items():
                d.line(f"  {label:<13} {name:<14} hit@3 {r['hit@3']}/{r['n']}  hit@5 {r['hit@5']}/{r['n']}  "
                       f"MRR {r['mrr']}  ({r['latency_ms_median']} ms/query)")
        d.line(f"  {'task':<52}{'full':>8}{'RAG':>8}{'saved':>8}{'3 rounds old→RAG':>22}{'dep.cov':>9}")
        for t in out["tasks"]:
            three = (f"{t['three_rounds_old']:,}→{t['three_rounds_rag']:,}" if "three_rounds_old" in t else "")
            d.line(f"  {t['task'][:51]:<52}{t['full_tokens']:>8,}{t['rag_tokens']:>8,}{t['reduction']:>8.0%}"
                   f"{three:>22}{t['dependency_coverage']:>9.0%}")
        d.line(f"  mean reduction: first message {out['mean_reduction_first_message']:.0%}, "
               f"three rounds {out['mean_reduction_three_rounds']:.0%}; mean dependency coverage "
               f"{out['mean_dependency_coverage']:.0%}")
        if out.get("live"):
            for c in out["live"]["calls"]:
                u = c.get("usage") or {}
                d.line(f"  live {c['agent']:<6} {c['mode']:<4} est {c['context_tokens_est']:>7,} | actual input "
                       f"{u.get('input_tokens')} (cached {u.get('cached_input_tokens')}), output {u.get('output_tokens')}"
                       + (f" | ERROR {c['error']}" if c.get("error") else ""))
            for agent, cal in out["live"].get("calibration", {}).items():
                d.line(f"  calibration {agent:<6}: {cal['chars_per_token']} chars/token, fixed overhead "
                       f"~{cal['fixed_overhead_tokens']:,} tokens/call, actual reduction {cal['actual_reduction']:.0%} "
                       f"({cal['actual_input_full']:,} → {cal['actual_input_rag']:,})")
        d.line("  saved: state/rag_benchmark.json")
        return 0

    # live adapter smoke test -----------------------------------------------------------
    def smoke_test(self) -> int:
        """Minimal live round-trip with both providers. Sends only a classical identity
        (no dossier content). Checks auth, model ids, structured output and resumption."""
        d = self.display
        d.line(PRIVACY_NOTICE)
        d.line("Smoke test payload: the classical identity Σ_{k≥1} 2^(-k) = 1 only.")
        ob = {"id": "SMOKE", "title": "Adapter smoke test", "status": "OPEN", "obstruction": None,
              "statement": "Return a short proposal for the classical identity Σ_{k≥1} 2^(-k) = 1 "
                           "(classification established_identity, lean.code null, lean.theorem_names []). "
                           "This is an infrastructure test: be brief and do not run tools."}
        ctx = "Infrastructure smoke test. No research context is provided. Answer briefly."
        t0 = time.monotonic()
        self.researcher.check_model()
        d.section("GPT — LEAD RESEARCHER (smoke)")
        proposal, thread = self.researcher.propose(ob, ctx, None)
        d.proposal(proposal)
        d.line(f"  thread id: {thread}")
        d.section("CLAUDE — REVIEWER (smoke)")
        review, rsid, model = self.reviewer.review(proposal, ctx, None)
        d.review(review)
        d.line(f"  session id: {rsid}   model reported by CLI: {model}")
        d.section("SESSION CONTINUITY (smoke)")
        p2, thread2 = self.researcher.revise(proposal, review, thread)
        d.line(f"  Codex resume: thread {thread2} ({'same' if thread2 == thread else 'DIFFERENT'}), "
               f"title: {p2['title'][:60]}")
        r2, rsid2, _ = self.reviewer.review(p2, None, rsid)
        d.line(f"  Claude resume: session {rsid2} ({'same' if rsid2 == rsid else 'DIFFERENT'}), "
               f"verdict: {r2['verdict']}")
        ok = bool(thread) and thread2 == thread and rsid2 == rsid
        d.line(f"\n  Smoke test {'PASSED' if ok else 'FAILED'} in {time.monotonic() - t0:.0f}s "
               f"(researcher {self.cfg['researcher']['model']}/{self.cfg['researcher']['reasoning_effort']}, "
               f"reviewer {model or self.cfg['reviewer']['model']}/{self.cfg['reviewer']['effort']})")
        return 0 if ok else 1

    # status -------------------------------------------------------------------------
    def show_state(self) -> None:
        d, mem = self.display, self.memory
        d.section("RESEARCH STATE")
        lemmas = mem.lemmas()
        counts: dict[str, int] = {}
        for l in lemmas:
            counts[l["status"]] = counts.get(l["status"], 0) + 1
        d.line("  Lemma statuses: " + (", ".join(f"{k}={v}" for k, v in sorted(counts.items())) or "none"))
        verified = mem.lemmas("FORMALLY_VERIFIED")
        d.line(f"  Formally verified ({len(verified)}):")
        for l in verified:
            d.line(f"    {l['id']}")
        others = [l for l in lemmas if l["status"] != "FORMALLY_VERIFIED"]
        try:
            auto = {a["lemma_id"]: a for a in self.spec_manager().automated_lemmas()}
        except Exception:
            auto = {}
        if others:
            d.line("  Research lemmas:")
            for l in others[-15:]:
                a = auto.get(l["id"])
                d.line(f"    {l['id']} [{l['status']}] {l['title'][:70]}"
                       + (f"  {{AUTOMATED_VERIFICATION_PASSED; HUMAN_REVIEW_PENDING{'; CRITICAL' if a['critical'] else ''}}}"
                          if a else ""))
        d.line("  Open obligations:")
        for o in mem.open_obligations():
            d.line(f"    {o['id']} [{o['status']}] {o['title']}")
            if o.get("obstruction"):
                d.block("obstruction: " + o["obstruction"], 8, 6)
        rej = mem.rejected_directions()
        if rej:
            d.line(f"  Rejected directions: {len(rej)} (latest: {rej[-1]['title'][:60]})")
        d.line(f"  Final target {self.final_target} : {self.cfg['lean'].get('final_target_type', '?')} — {self.final_target_status()}")

    def status(self) -> None:
        s = self.memory.latest_session()
        self.display.section("SESSIONS")
        if s:
            self.display.line(f"  latest {s['id']} status={s['status']} rounds={s['rounds_completed']} "
                              f"focus={s['focus_obligation']} updated={s['updated_at']}")
            self.display.line(f"  researcher thread={s['researcher_thread']}  reviewer session={s['reviewer_session']}")
        else:
            self.display.line("  no sessions yet")
        self.show_state()
        last = self.memory.lean_results(20)
        if last:
            self.display.section("LAST LEAN RESULTS")
            for r in reversed(last[:12]):
                self.display.line(f"  {r['created_at']}  {r['target'][:30]:<30} {r['stage']:<18} "
                                  f"{'ok' if r['ok'] else 'not ok'}")

    # doctor -------------------------------------------------------------------------
    def doctor(self) -> int:
        d = self.display
        rows: list[tuple[str, str, str]] = []

        def add(level, item, detail):
            rows.append((level, item, detail))

        def ver(argv):
            try:
                r = subprocess.run(argv, capture_output=True, text=True, timeout=60)
                return ((r.stdout or "") + (r.stderr or "")).strip().splitlines()[0]
            except Exception as exc:
                return f"error: {exc}"

        add("OK", "platform", f"{platform.system()} {platform.release()} {platform.machine()}")
        add("OK" if sys.version_info >= (3, 11) else "FAIL", "python", sys.version.split()[0])
        try:
            import pypdf
            add("OK", "pypdf", pypdf.__version__)
        except ImportError:
            add("FAIL", "pypdf", "missing: .venv/bin/pip install -r requirements.txt")
        for tool in ("git", "node", "npm"):
            p = shutil.which(tool)
            add("OK" if p else "WARN", tool, ver([p, "--version"]) if p else "not found")
        lake = shutil.which("lake") or str(Path("~/.elan/bin/lake").expanduser())
        add("OK" if Path(lake).exists() else "FAIL", "elan/lake", ver([lake, "--version"]))
        tc = (self.root / "lean-toolchain").read_text().strip()
        add("OK" if tc == self.cfg["lean"]["toolchain"] else "FAIL", "lean-toolchain", tc)
        try:
            man = json.loads((self.root / "lake-manifest.json").read_text())
            ml = next(p for p in man["packages"] if p["name"] == "mathlib")
            add("OK" if ml["rev"] == self.cfg["lean"]["mathlib_commit"] else "FAIL", "mathlib",
                f"{ml.get('inputRev')} @ {ml['rev'][:12]}")
        except Exception as exc:
            add("FAIL", "mathlib", f"manifest unreadable: {exc}")
        cache = self.root / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
        add("OK" if cache.exists() else "WARN", "mathlib build cache", "present" if cache.exists() else "run: lake exe cache get")

        cx = resolve_binary("codex", self.cfg["researcher"].get("binary", "auto"))
        if cx:
            add("OK", "codex cli", f"{ver([cx, '--version'])} ({cx})")
            login = ver([cx, "login", "status"])
            add("OK" if "Logged in" in login else "FAIL", "codex auth", login if "Logged in" in login else
                "not logged in: run the Codex extension sign-in or `codex login`")
            cat = codex_model_catalog()
            m, e = self.cfg["researcher"]["model"], self.cfg["researcher"]["reasoning_effort"]
            if not cat:
                add("WARN", "codex model", f"{m}: model catalog not cached yet (verified on first call)")
            elif m in cat:
                add("OK" if e in cat[m] else "FAIL", "codex model", f"{m} effort={e} (supported: {', '.join(cat[m])})")
            else:
                add("FAIL", "codex model", f"{m} not offered; available: {', '.join(sorted(cat))}")
        else:
            add("FAIL", "codex cli", "not found (install the OpenAI Codex VS Code extension or `npm i -g @openai/codex`)")

        cl = resolve_binary("claude", self.cfg["reviewer"].get("binary", "auto"))
        if cl:
            add("OK", "claude cli", f"{ver([cl, '--version'])} ({cl})")
            try:
                st = json.loads(subprocess.run([cl, "auth", "status"], capture_output=True, text=True,
                                               timeout=60).stdout)
                add("OK" if st.get("loggedIn") else "FAIL", "claude auth",
                    f"logged in via {st.get('authMethod')}" if st.get("loggedIn") else "run `claude` and /login")
            except Exception as exc:
                add("WARN", "claude auth", f"could not determine: {exc}")
            add("OK", "claude model", f"{self.cfg['reviewer']['model']} effort={self.cfg['reviewer']['effort']} "
                                      "(confirmed by the model field of each live call)")
        else:
            add("FAIL", "claude cli", "not found (install the Claude Code VS Code extension)")

        lc = self.cfg["lean"]
        t36 = Path(f"~/.elan/toolchains/leanprover--lean4---{lc['checker_toolchain'].split(':')[-1]}/bin").expanduser()
        t33 = Path(f"~/.elan/toolchains/leanprover--lean4---{lc['toolchain'].split(':')[-1]}/bin").expanduser()
        checks = [
            ("leanchecker (4.33.1)", t33 / "leanchecker"),
            ("lean4export v4.33.0", self.root / lc["lean4export"]),
            ("con-leche --compare", self.root / lc["con_leche_compare"]),
            ("con-ron", self.root / "tools/con-ron/target/release/con-ron"),
            ("nanoda_bin", self.root / "tools/nanoda_lib/target/release/nanoda_bin"),
            ("bundled 4.36 con-leche", t36 / "con-leche"),
            ("bundled 4.36 con-ron", t36 / "con-ron"),
            ("bundled 4.36 nanoda_bin", t36 / "nanoda_bin"),
            ("bundled 4.36 lean4lean", t36 / "lean4lean"),
        ]
        for name, p in checks:
            add("OK" if p.exists() else "WARN", name, str(p) if p.exists() else f"missing: {p}")
        bw = shutil.which("bwrap")
        vm = lc.get("comparator_vm") or {}
        limactl = shutil.which("limactl")
        if platform.system() == "Linux" and bw:
            add("OK", "lake comparator", "local bwrap sandbox")
        elif vm.get("provider") == "lima" and limactl:
            try:
                out = subprocess.run([limactl, "list", "--json", vm["instance"]], capture_output=True,
                                     text=True, timeout=60).stdout
                info = next((json.loads(l) for l in out.splitlines() if l.strip().startswith("{")), {})
            except Exception:
                info = {}
            if info:
                add("OK", "lake comparator", f"Lima VM {vm['instance']} ({info.get('status')}, "
                                             f"{info.get('vmType')}/{info.get('arch')}); auto-started by --verify --full")
            else:
                add("WARN", "lake comparator", f"Lima VM {vm['instance']} not found — see README (Linux VM)")
        else:
            add("WARN", "lake comparator", "UNAVAILABLE on macOS without a Linux VM (needs bwrap sandbox)")
        l4l = self.root / lc.get("lean4lean", "tools/lean4lean/.lake/build/bin/lean4lean")
        add("OK" if l4l.exists() else "WARN", "lean4lean (4.33.1 build)",
            str(l4l) if l4l.exists() else "not built: tools/lean4lean @ 67f63b0c, lake build")
        add("OK", "lean4lean (4.36 bundled)", "not used: hard-codes v4.36 core (Decidable.intro) — "
            "cannot check 4.33.1 exports; leanchecker-paranoid runs inside comparator")

        for doc in self.context.document_status():
            add("OK" if doc["present"] else "WARN", "dossier", ("" if doc["present"] else "MISSING: ") + doc["path"])
        try:
            m = self.audit_manager(with_knowledge=False)
            probs = m.check_workspace()
            perms = m.permission_report() if not probs else []
            pending = [a for a in self.memory.external_audits() if a["status"] == "PENDING"]
            add("OK" if not probs and not perms else "WARN", "external audit workspace",
                f"{m.ws}" + (f" — {'; '.join(probs + perms)}" if probs or perms else
                             f" ({len(pending)} pending request(s))"))
        except Exception as exc:
            add("WARN", "external audit workspace", f"unavailable: {exc}")
        try:
            am = self.approvals()
            ist = am.specs.infra.status()
            sok, sprobs = am.infra_signed_ok()
            add("OK" if sok else "WARN", "verification infra",
                f"{ist['current']['infra_version']} / {ist['current']['specs_version']} — "
                + ("signed authorization valid" if sok else "; ".join(sprobs)[:160]))
            tprobs = am.anchor.problems() + am.anchor.warnings()
            add("OK" if not tprobs else "WARN", "approval trust anchor",
                f"{am.anchor.allowed_signers}: " + ("; ".join(tprobs) if tprobs else
                                                    ", ".join(f"{','.join(e['principals'])} {e['fingerprint']}"
                                                              for e in am.anchor.entries())))
            bad = am.unsupported_statuses()
            add("OK" if not bad else "FAIL", "FORMALLY_VERIFIED integrity",
                "every research lemma's status is backed by a valid signed approval" if not bad else
                f"UNSUPPORTED status (no valid signed approval — possible tampering): {[b['lemma_id'] for b in bad]}")
            frozen = self.memory._one("SELECT COUNT(*) AS n FROM frozen_specs WHERE status='ACTIVE'")["n"]
            pend = [a for a in self.memory.external_audits() if a.get("kind") == "STATEMENT_AUDIT" and a["status"] == "PENDING"]
            add("OK", "statement auditing", f"{frozen} frozen specification(s); {len(pend)} pending statement audit(s)")
        except Exception as exc:
            add("WARN", "statement auditing / approval", f"unavailable: {exc}")
        try:
            kb = self.knowledge
            st = kb.status()
            n = sum(r["n"] for r in st["chunks_by_kind"])
            stale = kb.stale_documents()
            emb = self.cfg["rag"]["embedding"]
            cached = Path("~/.cache/huggingface/hub").expanduser() / f"models--{emb.get('model', '').replace('/', '--')}"
            add("OK" if n and not stale else "WARN", "RAG knowledge base",
                f"{n} chunks, {len([x for x in st['documents'] if x['status'] == 'current'])} current document(s)"
                + (f"; STALE: {stale} (run --index)" if stale else "") + ("" if n else " — run --index"))
            add("OK" if (emb.get("backend") != "sentence_transformers" or cached.exists()) else "WARN",
                "RAG embedding model", f"{emb.get('backend')}:{emb.get('model')} "
                + ("(local cache present, offline)" if cached.exists() else "(not in local cache)"))
            add("OK", "RAG mode", f"{self.context_mode} (researcher ≤{self.cfg['rag']['researcher_budget_tokens']:,}, "
                f"reviewer ≤{self.cfg['rag']['reviewer_budget_tokens']:,} tokens; --full-context to override)")
        except Exception as exc:
            add("WARN", "RAG knowledge base", f"unavailable: {exc}")
        try:
            ctx = self.context.build(None)
            full = [d.name for d in self.context.load_documents()
                    if d.name in self.cfg["research_documents"]["priority"] and d.text in ctx]
            warns = sum(len(d.warnings) for d in self.context.load_documents())
            cpt = float(self.cfg.get("rag", {}).get("chars_per_token", 4.0))
            add("OK", "full-context fallback",
                f"{len(ctx):,} chars (~{int(len(ctx) / cpt):,} tokens); dossiers in full: {len(full)}/"
                f"{len(self.cfg['research_documents']['priority'])}"
                + (f"; {warns} extraction warning(s) flagged to agents" if warns else ""))
        except Exception as exc:
            add("WARN", "research context", f"could not build: {exc}")
        try:
            self.memory._one("SELECT 1 AS x")
            add("OK", "sqlite", str(self.root / self.cfg["database"]))
        except Exception as exc:
            add("FAIL", "sqlite", str(exc))
        try:
            WriterLock(self.root / self.cfg["lock_file"]).acquire().release()
            add("OK", "writer lock", "free")
        except LockError as exc:
            add("WARN", "writer lock", str(exc))
        add("OK" if (self.root / ".git").exists() else "WARN", "git repository",
            "initialized" if (self.root / ".git").exists() else "not initialized (git init)")

        d.section("DOCTOR")
        for level, item, detail in rows:
            d.line(f"  {level:<4} {item:<26} {detail}")
        d.line("\n  " + PRIVACY_NOTICE)
        return 1 if any(r[0] == "FAIL" for r in rows) else 0


# ----------------------------------------------------------------------------- CLI
def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="Hamiltonian Quantum Research Engine orchestrator")
    g = p.add_mutually_exclusive_group()
    g.add_argument('--evaluate-proof-audit',metavar='AUDIT_ID',help='derive a finding-aware proof gate without changing the external verdict')
    p.add_argument('--finding-assessment',metavar='FILE',help='with --evaluate-proof-audit: register explicit hash-bound finding classifications')
    g.add_argument('--compile-spec',metavar='LEMMA',help='isolated independent specification compilation; no candidate needed')
    g.add_argument('--spec-history',metavar='LEMMA',help='immutable independent specification and compilation history')
    g.add_argument('--request-statement-correction',metavar='LEMMA',help='blind correction request for a failed independent spec')
    g.add_argument('--verify-incremental',metavar='LEMMA',help='bounded dependency-aware technical verification; --full bypasses cache')
    g.add_argument('--dependency-graph',action='store_true',help='mathematical dependency DAG and reusable certificates')
    g.add_argument('--prepare-approval-batch',nargs='+',metavar='LEMMA',help='prepare exact versioned human signing packages')
    g.add_argument('--inspect-batch',metavar='BATCH_ID',help='inspect exact batch scope before human signing')
    g.add_argument('--approve-batch',metavar='BATCH_ID',help='human-operated SSH signature of an exact batch')
    g.add_argument("--doctor", action="store_true", help="check environment, accounts and tools")
    g.add_argument("--status", action="store_true", help="show research state")
    g.add_argument("--verify", action="store_true", help="verify the trusted Lean library")
    g.add_argument("--smoke-test", action="store_true",
                   help="minimal live round-trip with Codex and Claude (classical identity only)")
    g.add_argument("--index", action="store_true", help="incremental knowledge-base indexing (RAG)")
    g.add_argument("--reindex", action="store_true", help="rebuild the knowledge base (embedding cache kept)")
    g.add_argument("--index-status", action="store_true", help="show knowledge-base status")
    g.add_argument("--retrieve", metavar="QUERY", help="hybrid retrieval with dependency expansion")
    g.add_argument("--benchmark-rag", action="store_true", help="full-context vs RAG benchmark")
    g.add_argument("--init-audit-workspace", action="store_true",
                   help="create/repair the external (DeepSeek) audit workspace")
    g.add_argument("--request-audit", metavar="LEMMA|next", help="export an external audit request")
    g.add_argument("--list-audits", action="store_true", help="list external audits")
    g.add_argument("--audit-status", action="store_true", help="external audit workspace and state summary")
    g.add_argument("--show-audit", metavar="LEMMA|AUDIT_ID", help="show an external audit and its findings")
    g.add_argument("--import-audit", nargs="?", const="latest", metavar="LEMMA|AUDIT_ID|latest|all",
                   help="validate and import completed external audit report(s) (default: latest)")
    g.add_argument("--freeze-spec", metavar="LEMMA", help="freeze the informal claim of a lemma (frozen specification)")
    g.add_argument("--show-spec", metavar="LEMMA", help="show frozen specifications, drift and independent specification")
    g.add_argument("--request-statement-audit", metavar="LEMMA|next",
                   help="export a blind STATEMENT_AUDIT request (DeepSeek, fresh session)")
    g.add_argument("--compare-spec", metavar="LEMMA",
                   help="Lean comparison of the candidate theorem with the independent specification")
    g.add_argument("--verification-status", nargs="?", const="", metavar="LEMMA",
                   help="individually recorded verification checks and their validity")
    g.add_argument("--authorize-infra-change", metavar="REASON",
                   help="record (and, in a terminal with the approval key, sign) the current verification infrastructure")
    g.add_argument("--pending", action="store_true", help="human approval queue")
    g.add_argument("--inspect", metavar="LEMMA", help="human-readable inspection report and approval scope")
    g.add_argument("--approve", metavar="LEMMA", help="signed human approval of the current verification package")
    g.add_argument("--reject", metavar="LEMMA", help="signed human rejection (with --reason)")
    g.add_argument("--expert-review", metavar="LEMMA",
                   help="import an independent expert's signature for a CRITICAL result (with --signature)")
    p.add_argument("--rounds", type=int, help="number of research rounds to run (explicit, bounded)")
    p.add_argument("--resume", nargs="?", const=True, default=False, metavar="SESSION_ID",
                   help="resume the latest (or the given) session")
    p.add_argument("--obligation", help="obligation id to work on (default: highest priority open)")
    p.add_argument("--full", action="store_true", help="with --verify: kernels, export and statement match")
    p.add_argument("--dry-run", action="store_true", help="use scripted agents (no model calls)")
    p.add_argument("--full-context", action="store_true",
                   help="explicit fallback: send the full dossiers (once per agent conversation) instead of RAG")
    p.add_argument("--budget", type=int, help="with --retrieve: token budget (default: researcher budget)")
    p.add_argument("--kind", action="append", help="with --retrieve: restrict to chunk kind(s)")
    p.add_argument("--trusted-only", action="store_true", help="with --retrieve: only formally verified knowledge")
    p.add_argument("--spec-file", help="with --freeze-spec: hq-frozen-spec/1 or package original_<lemma>.json file")
    p.add_argument("--reason", help="with --freeze-spec (change) / --reject: the recorded reason")
    p.add_argument("--candidate", help="with --compare-spec: the candidate theorem for the frozen claim")
    p.add_argument("--revision", type=int, help="with --inspect/--approve/--reject/--expert-review: exact lemma revision")
    p.add_argument("--signature", help="with --approve/--reject/--expert-review/--authorize-infra-change: SSH signature file")
    p.add_argument("--signing-key", help="approval key (default ~/.hq-approval/signing_key)")
    p.add_argument("--live", action="store_true",
                   help="with --benchmark-rag: also measure actual provider token usage (4 low-effort calls)")
    return p


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    researcher = reviewer = None
    cfg = load_config()
    if args.dry_run:
        # Scripted agents + the REAL Lean verifier, isolated from the research database.
        from agents.mock import ScriptedResearcher, ScriptedReviewer
        researcher, reviewer = ScriptedResearcher(), ScriptedReviewer()
        cfg["database"] = "state/dryrun.db"
        cfg["rag"]["database"] = "state/dryrun_knowledge.db"     # never mix dry-run records into the real KB
        cfg["lean"]["research_dir"] = "HQResearch/DryRun"
        print("DRY RUN: scripted agents (no model calls), real Lean verifier, database state/dryrun.db")
    orch = Orchestrator(config=cfg, researcher=researcher, reviewer=reviewer,
                        context_mode="full" if args.full_context else None)
    command_lock = None
    try:
        if any((args.evaluate_proof_audit, args.compile_spec, args.request_statement_correction, args.verify_incremental,
                args.dependency_graph, args.prepare_approval_batch, args.approve_batch,
                args.init_audit_workspace, args.request_audit, args.import_audit, args.freeze_spec,
                args.request_statement_audit, args.compare_spec, args.authorize_infra_change,
                args.approve, args.reject, args.expert_review, args.verify)):
            command_lock = WriterLock(orch.root / cfg['lock_file']).acquire()
        if args.finding_assessment and not args.evaluate_proof_audit:
            raise ValueError('--finding-assessment requires --evaluate-proof-audit')
        if args.evaluate_proof_audit:return orch.proof_audit_decision_cmd(args.evaluate_proof_audit,args.finding_assessment)
        if args.compile_spec:return orch.compile_spec_cmd(args.compile_spec)
        if args.spec_history:return orch.spec_history_cmd(args.spec_history)
        if args.request_statement_correction:return orch.request_statement_audit_cmd(args.request_statement_correction,correction=True)
        if args.verify_incremental:return orch.technical_cmd(args.verify_incremental,fresh=args.full)
        if args.dependency_graph:
            engine=orch.verification_engine()
            print(json.dumps({'dependencies':engine.graph(),'reverification_queue':engine.refresh(),'reusable':engine.reusable(),
                              'artifact_edges':orch.memory._all('SELECT * FROM dependency_edges ORDER BY source,target')},indent=2,ensure_ascii=False))
            return 0
        if args.prepare_approval_batch or args.inspect_batch or args.approve_batch:
            from core.batch_approval import BatchApproval
            batch=BatchApproval(orch.approvals())
            if args.prepare_approval_batch:res=batch.prepare(args.prepare_approval_batch)
            elif args.inspect_batch:res=batch.inspect(args.inspect_batch)
            else:
                view=batch.inspect(args.approve_batch)
                print(json.dumps(view,indent=2,ensure_ascii=False))
                if not args.signature:
                    if not sys.stdin.isatty():raise ValueError('batch signing requires an interactive human terminal')
                    if input('Type the exact batch ID to sign: ').strip()!=args.approve_batch:raise ValueError('batch approval cancelled')
                res=batch.sign(args.approve_batch,Path(args.signature).read_text() if args.signature else None,
                               Path(args.signing_key).expanduser() if args.signing_key else None)
            print(json.dumps(res,indent=2,ensure_ascii=False));return 0
        if args.doctor:
            return orch.doctor()
        if args.status:
            orch.status()
            return 0
        if args.smoke_test:
            return orch.smoke_test()
        if args.index or args.reindex:
            return orch.index_cmd(force=args.reindex)
        if args.index_status:
            return orch.index_status_cmd()
        if args.retrieve:
            return orch.retrieve_cmd(args.retrieve, args.budget, args.kind, args.trusted_only)
        if args.benchmark_rag:
            return orch.benchmark_cmd(live=args.live)
        if args.init_audit_workspace:
            return orch.init_audit_workspace_cmd()
        if args.request_audit:
            return orch.request_audit_cmd(args.request_audit)
        if args.list_audits:
            return orch.list_audits_cmd()
        if args.audit_status:
            return orch.audit_status_cmd()
        if args.show_audit:
            return orch.show_audit_cmd(args.show_audit)
        if args.import_audit:
            return orch.import_audit_cmd(args.import_audit)
        if args.freeze_spec:
            return orch.freeze_spec_cmd(args.freeze_spec, args.spec_file, args.reason)
        if args.show_spec:
            return orch.show_spec_cmd(args.show_spec)
        if args.request_statement_audit:
            return orch.request_statement_audit_cmd(args.request_statement_audit)
        if args.compare_spec:
            return orch.compare_spec_cmd(args.compare_spec, args.candidate)
        if args.verification_status is not None:
            return orch.verification_status_cmd(args.verification_status or None)
        if args.authorize_infra_change:
            return orch.authorize_infra_cmd(args.authorize_infra_change, args.signature, args.signing_key)
        if args.pending:
            return orch.pending_cmd()
        if args.inspect:
            return orch.inspect_cmd(args.inspect, args.revision)
        if args.approve:
            return orch.approve_cmd(args.approve, args.revision, args.signature, args.signing_key)
        if args.reject:
            return orch.reject_cmd(args.reject, args.reason, args.revision, args.signature, args.signing_key)
        if args.expert_review:
            return orch.expert_review_cmd(args.expert_review, args.signature, args.revision)
        if args.verify:
            return 0 if orch.verify(full=args.full).mandatory_ok or not args.full else 1
        if args.resume is not False:
            orch.run(args.rounds or 1, args.obligation, resume=args.resume)
            return 0
        if args.rounds:
            orch.run(args.rounds, args.obligation)
            return 0
        build_parser().print_help()
        return 2
    except (AgentError, LockError, ValueError, LookupError, AuditError) as exc:
        print(f"\nERROR: {exc}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        return 130
    finally:
        if command_lock:
            command_lock.release()


if __name__ == "__main__":
    sys.exit(main())
