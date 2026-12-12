"""Agent B — Claude Code CLI adapter (independent adversarial reviewer)."""
from __future__ import annotations

import json
import uuid
from pathlib import Path
from typing import Callable

from agents.base import AgentError, resolve_binary, run_process
from core.problem import load_problem, render_role
from core.protocol import REVIEW_SCHEMA, ProtocolError, extract_json_object, parse_review


class ClaudeReviewer:
    name = "reviewer"
    last_usage: dict | None = None

    def __init__(self, root: Path, cfg: dict, on_event: Callable[[str, str], None] | None = None,
                 runner=run_process, problem_cfg: dict | None = None):
        self.root = Path(root)
        self.cfg = cfg
        self.on_event = on_event or (lambda kind, text: None)
        self.runner = runner
        self.binary = resolve_binary("claude", cfg.get("binary", "auto"))
        self.role = render_role((self.root / "prompts" / "reviewer.txt").read_text(encoding="utf-8"),
                                load_problem(self.root, problem_cfg))

    def _argv(self, session_id: str, resume: bool) -> list[str]:
        if not self.binary:
            raise AgentError("Claude Code CLI not found (install the Claude Code VS Code extension or CLI)")
        argv = [self.binary, "-p", "--output-format", "stream-json", "--verbose",
                "--model", self.cfg["model"], "--effort", self.cfg["effort"],
                "--json-schema", json.dumps(REVIEW_SCHEMA),
                "--tools", ",".join(self.cfg.get("allowed_tools", ["Read", "Grep", "Glob"])),
                "--disallowed-tools", "Bash,Edit,Write,NotebookEdit,WebFetch,WebSearch",
                "--append-system-prompt", self.role]
        if self.cfg.get("max_budget_usd"):
            argv += ["--max-budget-usd", str(self.cfg["max_budget_usd"])]
        argv += (["--resume", session_id] if resume else ["--session-id", session_id])
        return argv

    def _handle_event(self, line: str, state: dict) -> None:
        try:
            ev = json.loads(line)
        except json.JSONDecodeError:
            return
        if not isinstance(ev, dict):
            return
        t = ev.get("type")
        if t == "system" and ev.get("model"):
            state["model"] = ev["model"]
        if t == "assistant":
            for block in (ev.get("message") or {}).get("content", []) or []:
                if isinstance(block, dict) and block.get("type") == "text" and block.get("text"):
                    self.on_event("assistant", block["text"])
        if t == "result":
            state["result"] = ev

    def ask(self, message: dict, session_id: str | None) -> tuple[dict, str, str | None]:
        """Return (validated review, session id, model actually used)."""
        resume = session_id is not None
        sid = session_id or str(uuid.uuid4())
        state: dict = {}
        prompt = "MESSAGE (JSON):\n" + json.dumps(message, ensure_ascii=False, indent=1)
        self.runner(self._argv(sid, resume), stdin_text=prompt, timeout=self.cfg["timeout_seconds"],
                    cwd=self.root, on_stdout_line=lambda l: self._handle_event(l, state))
        result = state.get("result")
        if not result:
            raise AgentError("Claude produced no result event")
        if result.get("is_error") or result.get("subtype") not in (None, "success"):
            raise AgentError(f"Claude reported an error: {json.dumps(result)[:1500]}")
        u = result.get("usage") or {}
        self.last_usage = ({"input_tokens": (u.get("input_tokens") or 0) + (u.get("cache_creation_input_tokens") or 0)
                            + (u.get("cache_read_input_tokens") or 0),
                            "cached_input_tokens": u.get("cache_read_input_tokens"),
                            "output_tokens": u.get("output_tokens"),
                            "cost_usd": result.get("total_cost_usd"), "raw": u} if u else None)
        obj = result.get("structured_output")
        try:
            review = parse_review(obj if isinstance(obj, dict) else extract_json_object(result.get("result", "")))
        except ProtocolError as exc:
            raise AgentError(f"Claude returned an invalid review: {exc}") from exc
        return review, result.get("session_id", sid), state.get("model")

    def review(self, proposal: dict, context: str | None, session_id: str | None,
               lean_report: dict | None = None):
        msg = {"protocol": "hqre/1", "type": "task.review",
               "instructions": "Adversarially review this proposal. Return a verdict.",
               "proposal": proposal}
        if lean_report:
            msg["lean_verification"] = lean_report
        if context:       # the orchestrator sends only evidence not yet in this session
            msg["context"] = context
        return self.ask(msg, session_id)
