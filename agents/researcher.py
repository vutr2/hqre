"""Agent A — Codex CLI adapter (lead mathematical researcher)."""
from __future__ import annotations

import json
import os
import tempfile
from pathlib import Path
from typing import Callable

from agents.base import AgentError, resolve_binary, run_process
from core.problem import load_problem, render_role
from core.protocol import ProtocolError, parse_proposal, write_schema_files


def codex_model_catalog(codex_home: str | None = None) -> dict[str, list[str]]:
    """Models and reasoning efforts visible to the authenticated Codex account
    (read from Codex's own model cache; no credentials are read)."""
    home = Path(codex_home or os.environ.get("CODEX_HOME", "~/.codex")).expanduser()
    f = home / "models_cache.json"
    if not f.is_file():
        return {}
    data = json.loads(f.read_text())
    out = {}
    for m in data.get("models", []):
        out[m["slug"]] = [e["effort"] for e in m.get("supported_reasoning_levels", [])]
    return out


class CodexResearcher:
    name = "researcher"
    last_usage: dict | None = None

    def __init__(self, root: Path, cfg: dict, on_event: Callable[[str, str], None] | None = None,
                 runner=run_process, problem_cfg: dict | None = None):
        self.root = Path(root)
        self.cfg = cfg
        self.on_event = on_event or (lambda kind, text: None)
        self.runner = runner
        self.binary = resolve_binary("codex", cfg.get("binary", "auto"))
        self.role = render_role((self.root / "prompts" / "researcher.txt").read_text(encoding="utf-8"),
                                load_problem(self.root, problem_cfg))
        self.schema_path = write_schema_files(self.root / "state" / "schemas")["proposal"]

    def check_model(self) -> None:
        """Refuse to run with a model/effort the account does not offer (no silent downgrade)."""
        cat = codex_model_catalog()
        model, effort = self.cfg["model"], self.cfg["reasoning_effort"]
        if cat and model not in cat:
            raise AgentError(f"Codex model {model!r} not available; available: {sorted(cat)}")
        if cat and effort not in cat[model]:
            raise AgentError(f"reasoning effort {effort!r} not supported by {model}: {cat[model]}")

    def _argv(self, thread_id: str | None, last_msg: Path) -> list[str]:
        if not self.binary:
            raise AgentError("Codex CLI not found (install the Codex VS Code extension or CLI)")
        common = [
            "--json", "--skip-git-repo-check",
            "-m", self.cfg["model"],
            "-c", f'model_reasoning_effort="{self.cfg["reasoning_effort"]}"',
            "-c", f'sandbox_mode="{self.cfg.get("sandbox_mode", "read-only")}"',
            "--output-schema", str(self.schema_path),
            "-o", str(last_msg),
        ]
        if thread_id:
            return [self.binary, "exec", "resume", thread_id, *common, "-"]
        return [self.binary, "exec", "-C", str(self.root), *common, "-"]

    def _handle_event(self, line: str, state: dict) -> None:
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            return
        if not isinstance(ev, dict):
            return
        for key in ("thread_id", "session_id", "conversation_id"):
            if isinstance(ev.get(key), str) and not state.get("thread_id"):
                state["thread_id"] = ev[key]
        item = ev.get("item") if isinstance(ev.get("item"), dict) else None
        if item and ev.get("type", "").endswith("completed"):
            itype = item.get("type", "")
            text = item.get("text") or item.get("command") or ""
            if itype in ("reasoning", "agent_message", "command_execution") and text:
                self.on_event(itype, text)
        if ev.get("type") in ("error", "turn.failed"):
            state["error"] = json.dumps(ev)[:2000]
        for holder in (ev, ev.get("turn") if isinstance(ev.get("turn"), dict) else None):
            if holder and isinstance(holder.get("usage"), dict):
                state["usage"] = holder["usage"]

    def ask(self, message: dict, thread_id: str | None) -> tuple[dict, str | None]:
        """Send a structured message; return (validated proposal, thread id)."""
        payload = json.dumps(message, ensure_ascii=False, indent=1)
        prompt = payload if thread_id else f"{self.role}\n\nMESSAGE (JSON):\n{payload}"
        state: dict = {}
        with tempfile.TemporaryDirectory() as td:
            last = Path(td) / "last.json"
            res = self.runner(self._argv(thread_id, last), stdin_text=prompt,
                              timeout=self.cfg["timeout_seconds"], cwd=self.root,
                              on_stdout_line=lambda l: self._handle_event(l, state))
            if state.get("error"):
                raise AgentError(f"Codex reported an error: {state['error']}")
            text = last.read_text(encoding="utf-8") if last.is_file() else ""
        if not text.strip():
            # fall back to the final agent message in the JSONL stream
            for line in reversed(res.stdout.splitlines()):
                try:
                    ev = json.loads(line)
                except json.JSONDecodeError:
                    continue
                it = ev.get("item") if isinstance(ev, dict) else None
                if isinstance(it, dict) and it.get("type") == "agent_message":
                    text = it.get("text", "")
                    break
        u = state.get("usage") or {}
        self.last_usage = ({"input_tokens": u.get("input_tokens"), "cached_input_tokens": u.get("cached_input_tokens"),
                            "output_tokens": u.get("output_tokens"), "raw": u} if u else None)
        try:
            proposal = parse_proposal(text)
        except ProtocolError as exc:
            raise AgentError(f"Codex returned an invalid proposal: {exc}") from exc
        return proposal, state.get("thread_id") or thread_id

    # High-level operations ---------------------------------------------------
    def propose_statement(self, obligation: dict, context: str, thread_id: str | None):
        proposal, thread = self.ask({"protocol": "hqre/1", "type": "task.propose_statement",
            "obligation": obligation, "context": context,
            "instructions": "Identify the next intended mathematical claim ONLY, with exact domains, "
                "quantifiers, hypotheses, convergence requirements, dependencies and conclusion. "
                "Do not construct a proof yet. Return proof and numerical_evidence as empty strings, "
                "lean.code as null and lean.theorem_names as []. The orchestrator must freeze this "
                "claim before requesting any proof. Use the existing proposal schema."}, thread_id)
        if proposal['proof'].strip() or proposal['numerical_evidence'].strip() or proposal['lean']['code'] \
                or proposal['lean']['theorem_names']:
            raise AgentError("statement-only proposal included proof material; nothing frozen")
        return proposal, thread

    @staticmethod
    def require_same_claim(before: dict, after: dict) -> None:
        for field in ('lemma_id', 'obligation_id', 'title', 'statement', 'assumptions', 'depends_on', 'classification'):
            if before.get(field) != after.get(field):
                raise AgentError(f"proof construction changed frozen claim field {field}; explicit statement revision required")

    def prove_frozen(self, proposal: dict, frozen: dict, thread_id: str | None):
        result, thread = self.ask({"protocol": "hqre/1", "type": "task.prove_frozen",
            "frozen_specification": frozen, "statement_proposal": proposal,
            "instructions": "The intended claim has now been frozen. Construct or investigate its proof "
                "and Lean formalization. Preserve lemma_id, obligation_id, title, statement, assumptions, "
                "depends_on and classification exactly. If obstructed, explain in obstruction and retain "
                "all unresolved hypotheses; do not change the claim to make it provable."}, thread_id)
        self.require_same_claim(proposal, result)
        return result, thread

    def propose(self, obligation: dict, context: str, thread_id: str | None):
        msg = {"protocol": "hqre/1", "type": "task.propose", "obligation": obligation,
               "instructions": "Propose the next lemma/argument/obstruction for this obligation.",
               "context": context}
        return self.ask(msg, thread_id)

    def revise(self, proposal: dict, review: dict, thread_id: str | None, context: str | None = None,
               evidence: str | None = None):
        msg = {"protocol": "hqre/1", "type": "task.revise",
               "instructions": "Repair or replace the argument, or record the precise obstruction. "
                               "Keep lemma_id, obligation_id, title, statement, assumptions, depends_on and "
                               "classification unchanged: the statement is frozen. Explain an obstruction "
                               "instead of weakening or strengthening the target.",
               "your_previous_proposal": proposal, "reviewer_report": review}
        if context and not thread_id:
            msg["context"] = context
        if evidence:
            msg["additional_evidence"] = evidence     # context requested by either agent
        result, thread = self.ask(msg, thread_id)
        self.require_same_claim(proposal, result)
        return result, thread

    def fix_lean(self, proposal: dict, lean_report: dict, thread_id: str | None):
        msg = {"protocol": "hqre/1", "type": "task.fix_lean",
               "instructions": "The Lean verifier rejected your formalization. Fix lean.code only; do NOT "
                               "change the mathematical statement. Keep the same lemma_id. If the statement "
                               "cannot be formalized faithfully, set lean.code to null and explain.",
               "your_previous_proposal": proposal, "lean_verification": lean_report}
        result, thread = self.ask(msg, thread_id)
        self.require_same_claim(proposal, result)
        return result, thread
