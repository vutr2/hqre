"""Agent-specific research context (RAG) with an explicit full-context fallback.

Researcher (GPT): compact research checkpoint + evidence retrieved for the current
obligation. Reviewer (Claude): evidence for the statement, assumptions and dependencies of
the proposal under review (the full proposal travels in the message itself).

Chunks already sent within the same agent conversation (Codex thread / Claude session) are
never re-sent: resumed conversations receive only a short checkpoint update and NEW evidence.
Every context lists omitted dependencies; agents can request more via `context_requests`.
"""
from __future__ import annotations

import json
import math
import re
import time
from pathlib import Path

from core.context import EPISTEMIC_HEADER, ContextBuilder

REQUEST_HELP = ("If you need a definition, equation, section, Lean statement or result that is not shown, "
                "list it in `context_requests` (e.g. \"(7.1)\", \"§6.2\", \"Proposition 6.1\", "
                "\"lean:<declaration>\", \"lemma:L0003\" or a short query). "
                "Do not guess missing content.")


class RAGContextBuilder:
    def __init__(self, root: Path, cfg: dict, memory, kb_factory, legacy: ContextBuilder):
        self.root = Path(root)
        self.cfg = cfg
        self.rcfg = cfg["rag"]
        self.memory = memory
        self._kb_factory = kb_factory
        self.legacy = legacy

    @property
    def kb(self):
        return self._kb_factory()

    def tokens(self, text: str) -> int:
        return math.ceil(len(text) / float(self.rcfg.get("chars_per_token", 3.0)))

    # ------------------------------------------------------------------ checkpoint
    def _definitions_signatures(self) -> str:
        f = self.root / "HamiltonianQuantum" / "Definitions.lean"
        if not f.is_file():
            return ""
        sigs = [l.rstrip() for l in f.read_text(encoding="utf-8").splitlines()
                if re.match(r"\s*(noncomputable\s+)?(def|abbrev|structure)\s", l)]
        return "\n".join(sigs)

    def _verified_names(self) -> list[str]:
        names = []
        for l in self.memory.lemmas("FORMALLY_VERIFIED"):
            names += json.loads(l.get("lean_theorems") or "[]") or [l["id"]]
        return sorted(set(names))

    def checkpoint(self, obligation: dict | None, compact: bool = False) -> str:
        mem = self.memory
        parts = []
        if not compact:
            parts.append(EPISTEMIC_HEADER.strip())
        if obligation:
            parts.append(f"CURRENT OBLIGATION {obligation['id']} [{obligation['status']}]: {obligation['title']}\n"
                         f"{obligation['statement']}"
                         + (f"\nRecorded obstruction: {obligation['obstruction']}" if obligation.get("obstruction") else ""))
        if not compact:
            parts.append("OPEN OBLIGATIONS: " + "; ".join(f"{o['id']} [{o['status']}] {o['title']}"
                                                          for o in mem.open_obligations()))
            names = self._verified_names()
            if names:
                parts.append("[VERIFIED-LEAN] formally verified declarations (request 'lean:<name>' for statements): "
                             + ", ".join(names))
            sigs = self._definitions_signatures()
            if sigs:
                parts.append("Lean definitions (HamiltonianQuantum/Definitions.lean, signatures):\n" + sigs)
        verdicts = []
        for l in mem.lemmas()[-8:]:
            for r in mem.reviews(l["id"])[-1:]:
                rv = r["review"]
                verdicts.append(f"- {l['id']} rev{r['revision']} {rv['verdict']} [{l['status']}]: {rv['summary'][:220]}")
        if verdicts:
            parts.append("RECENT REVIEWER VERDICTS:\n" + "\n".join(verdicts[-(3 if compact else 6):]))
        rej = mem.rejected_directions()
        if rej:
            parts.append("REJECTED DIRECTIONS: " + "; ".join(r["title"] for r in rej[-8:]))
        if hasattr(mem, "external_audits"):
            from core.external_audit import report_summary
            open_findings = []
            for l in mem.lemmas():
                if l.get("external_audit_status") != "EXTERNAL_AUDIT_FINDINGS_OPEN":
                    continue
                imported = [a for a in mem.external_audits(l["id"]) if a["status"] == "IMPORTED" and a.get("report")]
                if imported:
                    open_findings.append(report_summary(json.loads(imported[-1]["report"]), max_items=4))
            if open_findings:
                parts.append("OPEN EXTERNAL AUDIT FINDINGS (independent AI auditor — evaluate them; they are "
                             "neither proof nor approval):\n" + "\n".join(open_findings[-3:]))
        if hasattr(mem, "verification_records"):
            try:
                from core.verification_engine import VerificationEngine
                reusable=VerificationEngine(self.root,self.cfg,mem).reusable()
                if reusable:
                    parts.append('TECHNICAL EVIDENCE (no human signature implied; retain every hypothesis):\n'+
                                 '\n'.join(str(r) for r in reusable[-8:]))
                from core.approval import ApprovalManager
                from core.spec_audit import SpecAuditManager
                sm = SpecAuditManager(self.root, self.cfg, mem)
                lines = sm.checkpoint_lines() + ApprovalManager(self.root, self.cfg, mem, specs=sm).checkpoint_lines()
                if lines:
                    parts.append("AUTOMATED VERIFICATION AND HUMAN DECISIONS (exact statuses; automated checks are not "
                                 "human approval):\n" + "\n".join(lines[-8:]))
            except Exception:                           # status context is optional; never block a round
                pass
        if compact:
            parts.append("(Earlier research context remains in this conversation; only new evidence follows.)")
        text = "\n\n".join(parts)
        limit = int(self.rcfg.get("checkpoint_budget_tokens", 2500) * float(self.rcfg.get("chars_per_token", 3.0)))
        return text if len(text) <= limit else text[:limit] + "\n[checkpoint truncated to budget]"

    # ------------------------------------------------------------------ helpers
    def sent_chunks(self, conversation_id: str | None) -> set[str]:
        return self.memory.sent_chunk_ids(conversation_id) if conversation_id else set()

    def _missing_note(self) -> str:
        missing = [d["path"] for d in self.legacy.document_status() if not d["present"]]
        return ("NOTE: missing research dossiers (not read): " + ", ".join(missing)) if missing else ""

    def _full(self, obligation, conversation_id) -> tuple[str, dict]:
        if conversation_id:          # never re-send the full dossiers into the same conversation
            text = self.checkpoint(obligation, compact=True)
            return text, {"mode": "full", "variant": "checkpoint-update", "chunk_ids": [], "chars": len(text),
                          "tokens_est": self.tokens(text)}
        text = self.legacy.build(obligation)
        return text, {"mode": "full", "variant": "full-dossiers", "chunk_ids": [], "chars": len(text),
                      "tokens_est": self.tokens(text)}

    def _assemble(self, head: str, res, extra: str = "") -> str:
        note = self._missing_note()
        return "\n\n".join(x for x in (head, self.kb.render(res), extra, REQUEST_HELP, note) if x)

    # ------------------------------------------------------------------ agents
    def researcher(self, obligation: dict, conversation_id: str | None, mode: str | None = None) -> tuple[str, dict]:
        mode = mode or self.rcfg.get("mode", "rag")
        if mode == "full":
            return self._full(obligation, conversation_id)
        try:
            t0 = time.perf_counter()
            query = f"{obligation['title']}\n{obligation['statement']}\n{obligation.get('obstruction') or ''}"
            for l in [l for l in self.memory.lemmas() if l.get("obligation_id") == obligation["id"]][-2:]:
                for r in self.memory.reviews(l["id"])[-1:]:
                    query += "\n" + r["review"]["summary"][:400]
            res = self.kb.retrieve(query, int(self.rcfg.get("researcher_budget_tokens", 9000)),
                                   exclude=self.sent_chunks(conversation_id))
            head = self.checkpoint(obligation, compact=bool(conversation_id))
            text = self._assemble("RESEARCH CHECKPOINT\n" + head, res)
            return text, self._info("rag", res, text, t0)
        except Exception as exc:                                   # never hide evidence silently
            text, info = self._full(obligation, conversation_id)
            info["fallback_reason"] = f"RAG unavailable: {exc}"
            return text, info

    def reviewer(self, proposal: dict, conversation_id: str | None, mode: str | None = None,
                 requests: list[str] | None = None) -> tuple[str, dict]:
        mode = mode or self.rcfg.get("mode", "rag")
        if mode == "full":
            if conversation_id:
                return "", {"mode": "full", "variant": "none (already in session)", "chunk_ids": [], "chars": 0,
                            "tokens_est": 0}
            return self._full(None, None)
        try:
            t0 = time.perf_counter()
            assumptions = " ".join(a["text"] for a in proposal.get("assumptions", []))
            query = (f"{proposal.get('title', '')}\n{proposal.get('statement', '')}\n{assumptions}\n"
                     f"{' '.join(proposal.get('depends_on', []))}\n{proposal.get('proof', '')[:800]}")
            exclude = self.sent_chunks(conversation_id)
            res = self.kb.retrieve(query, int(self.rcfg.get("reviewer_budget_tokens", 7000)), exclude=exclude)
            extra, extra_ids = "", []
            if requests:
                ex_text, ex_info = self.requests(requests, conversation_id, exclude | {it.chunk["id"] for it in res.items})
                extra, extra_ids = ex_text, ex_info["chunk_ids"]
            head = ("" if conversation_id else EPISTEMIC_HEADER.strip() + "\n\n") + \
                "Evidence retrieved for the statement, assumptions and dependencies of the proposal under review."
            text = self._assemble(head, res, extra)
            info = self._info("rag", res, text, t0)
            info["chunk_ids"] += extra_ids
            return text, info
        except Exception as exc:
            text, info = self._full(None, conversation_id)
            info["fallback_reason"] = f"RAG unavailable: {exc}"
            return text, info

    def requests(self, requests: list[str], conversation_id: str | None,
                 exclude: set[str] | None = None) -> tuple[str, dict]:
        """Explicit retrieval expansion for context requested by an agent."""
        t0 = time.perf_counter()
        exclude = set(exclude or set()) | self.sent_chunks(conversation_id)
        budget = int(self.rcfg.get("request_budget_tokens", 4000))
        kb = self.kb
        ids: list[str] = []
        unresolved: list[str] = []
        for req in requests[:12]:
            found = kb.resolve_request(req)
            if found:
                ids += [i for i in found if i not in ids]
            else:
                unresolved.append(req)
        from core.knowledge import Item, Retrieval
        res = Retrieval("; ".join(requests), budget=budget)
        used = 0
        for cid in ids:
            c = kb.chunk(cid)
            if not c or cid in exclude:
                continue
            t = kb.tokens(kb._render_chunk(c))
            if used + t > budget:
                res.omitted.append((cid, "context request"))
                continue
            res.items.append(Item(c, 1.0, "request", t))
            used += t
        for q in unresolved:
            if used >= budget:
                res.omitted.append((q, "context request (query)"))
                continue
            sub = kb.retrieve(q, budget - used, exclude=exclude | {it.chunk["id"] for it in res.items})
            res.items += sub.items
            res.omitted += sub.omitted
            used += sub.tokens
        res.tokens = used
        text = kb.render(res, title="REQUESTED CONTEXT")
        already = [cid for cid in ids if cid in exclude]
        if already:
            text += ("\n\nALREADY PROVIDED EARLIER IN THIS CONVERSATION (not re-sent): " + ", ".join(already))
        return text, self._info("rag", res, text, t0)

    def _info(self, mode: str, res, text: str, t0: float) -> dict:
        return {"mode": mode, "variant": "retrieval", "chunk_ids": [it.chunk["id"] for it in res.items],
                "chars": len(text), "tokens_est": self.tokens(text), "retrieval_ms": round(res.latency_ms, 1),
                "assembly_ms": round((time.perf_counter() - t0) * 1000, 1),
                "omitted": len([o for o in res.omitted if o[1] != "relevant hit (budget)"]),
                "left_out_for_budget": len([o for o in res.omitted if o[1] == "relevant hit (budget)"]),
                "dependency_coverage": round(res.dependency_coverage, 3)}
