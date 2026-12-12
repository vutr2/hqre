"""Codex adapter tests with mocked subprocesses (no model calls)."""
import json
import sys

import pytest

from agents.base import AgentError, AgentTimeout, ProcessResult, run_process
from agents.mock import demo_proposal
from agents.researcher import CodexResearcher


class FakeRunner:
    """Records argv; replays JSONL lines and writes the -o last-message file."""

    def __init__(self, last_message: str | None, events=None, returncode=0, raise_exc=None):
        self.last_message = last_message
        self.events = events if events is not None else [
            {"type": "thread.started", "thread_id": "th-123"},
            {"type": "item.completed", "item": {"type": "reasoning", "text": "thinking about tails"}},
        ]
        self.returncode = returncode
        self.raise_exc = raise_exc
        self.calls = []

    def __call__(self, argv, *, stdin_text=None, timeout, cwd=None, on_stdout_line=None, **kw):
        self.calls.append({"argv": list(argv), "stdin": stdin_text, "timeout": timeout})
        if self.raise_exc:
            raise self.raise_exc
        lines = [json.dumps(e) for e in self.events]
        for l in lines:
            on_stdout_line(l)
        if self.last_message is not None:
            out = argv[argv.index("-o") + 1]
            with open(out, "w") as fh:
                fh.write(self.last_message)
        if self.returncode:
            raise AgentError(f"codex exited with code {self.returncode}")
        return ProcessResult(list(argv), 0, "\n".join(lines), "", 0.1)


def make(root, config, runner, events_seen=None):
    cfg = dict(config["researcher"], binary=sys.executable)  # any existing file
    return CodexResearcher(root, cfg, runner=runner,
                           on_event=(lambda k, t: events_seen.append((k, t))) if events_seen is not None else None)


OB = {"id": "OBL-ES-1", "title": "t", "statement": "s"}


def test_propose_parses_structured_output_and_thread(root, config):
    seen = []
    runner = FakeRunner(json.dumps(demo_proposal("OBL-ES-1")))
    r = make(root, config, runner, seen)
    proposal, thread = r.propose(OB, "ctx", None)
    assert proposal["title"].startswith("Score entries")
    assert thread == "th-123"
    argv = runner.calls[0]["argv"]
    assert argv[1:3] == ["exec", "-C"]
    assert "--output-schema" in argv and "--json" in argv
    assert argv[argv.index("-m") + 1] == config["researcher"]["model"]
    assert f'model_reasoning_effort="{config["researcher"]["reasoning_effort"]}"' in argv
    assert 'sandbox_mode="read-only"' in argv
    assert argv[-1] == "-"                       # prompt via stdin, never via a shell
    assert "ROLE: Agent A" in runner.calls[0]["stdin"]
    assert ("reasoning", "thinking about tails") in seen


def test_resume_uses_thread_id(root, config):
    runner = FakeRunner(json.dumps(demo_proposal("OBL-ES-1")), events=[])
    r = make(root, config, runner)
    _, thread = r.revise(demo_proposal("OBL-ES-1"), {"verdict": "GAP"}, "th-old")
    argv = runner.calls[0]["argv"]
    assert argv[1:4] == ["exec", "resume", "th-old"]
    assert thread == "th-old"
    assert "ROLE: Agent A" not in runner.calls[0]["stdin"]  # continuity: role already in thread


def test_malformed_json_rejected(root, config):
    r = make(root, config, FakeRunner("this is not json {"))
    with pytest.raises(AgentError, match="invalid proposal"):
        r.propose(OB, "ctx", None)


def test_schema_violation_rejected(root, config):
    bad = demo_proposal("OBL-ES-1")
    bad["classification"] = "proof_of_RH"
    r = make(root, config, FakeRunner(json.dumps(bad)))
    with pytest.raises(AgentError, match="classification"):
        r.propose(OB, "ctx", None)


def test_fenced_json_accepted(root, config):
    text = "Here you go:\n```json\n" + json.dumps(demo_proposal("OBL-ES-1")) + "\n```"
    proposal, _ = make(root, config, FakeRunner(text)).propose(OB, "ctx", None)
    assert proposal["classification"] == "established_identity"


def test_error_event_raises(root, config):
    runner = FakeRunner(json.dumps(demo_proposal("OBL-ES-1")),
                        events=[{"type": "turn.failed", "error": {"message": "quota"}}])
    with pytest.raises(AgentError, match="Codex reported an error"):
        make(root, config, runner).propose(OB, "ctx", None)


def test_failed_subprocess_propagates(root, config):
    with pytest.raises(AgentError):
        make(root, config, FakeRunner(None, returncode=2)).propose(OB, "ctx", None)


def test_timeout_propagates(root, config):
    with pytest.raises(AgentTimeout):
        make(root, config, FakeRunner(None, raise_exc=AgentTimeout("timed out"))).propose(OB, "ctx", None)


def test_check_model_refuses_unknown(root, config, monkeypatch):
    import agents.researcher as mod
    monkeypatch.setattr(mod, "codex_model_catalog", lambda: {"gpt-6.2-astra": ["low", "max"]})
    r = make(root, dict(config, researcher=dict(config["researcher"], model="gpt-imaginary")), FakeRunner(""))
    r.cfg = dict(r.cfg, model="gpt-imaginary")
    with pytest.raises(AgentError, match="not available"):
        r.check_model()
    r.cfg = dict(r.cfg, model="gpt-6.2-astra", reasoning_effort="ultra")
    with pytest.raises(AgentError, match="not supported"):
        r.check_model()


# --- real subprocess plumbing -------------------------------------------------------
def test_run_process_timeout_kills():
    with pytest.raises(AgentTimeout):
        run_process([sys.executable, "-c", "import time; time.sleep(30)"], timeout=1)


def test_run_process_nonzero_exit():
    with pytest.raises(AgentError, match="exited with code 3"):
        run_process([sys.executable, "-c", "import sys; sys.exit(3)"], timeout=10)


def test_run_process_streams_and_stdin():
    lines = []
    r = run_process([sys.executable, "-c", "import sys; d=sys.stdin.read(); print('a'); print(d.upper())"],
                    stdin_text="hello", timeout=10, on_stdout_line=lines.append)
    assert lines == ["a", "HELLO"] and r.returncode == 0


def test_run_process_rejects_shell_string():
    with pytest.raises(TypeError):
        run_process("echo hi", timeout=5)



def test_usage_is_captured_from_events(root, config):
    runner = FakeRunner(json.dumps(demo_proposal("OBL-ES-1")), events=[
        {"type": "thread.started", "thread_id": "th-9"},
        {"type": "turn.completed", "usage": {"input_tokens": 12345, "cached_input_tokens": 1000, "output_tokens": 678}}])
    r = make(root, config, runner)
    r.propose(OB, "ctx", None)
    assert r.last_usage["input_tokens"] == 12345 and r.last_usage["output_tokens"] == 678


def test_statement_only_rejects_premature_proof(root, config):
    runner = FakeRunner(json.dumps(demo_proposal('OBL-ES-1')))
    with pytest.raises(AgentError, match='statement-only'):
        make(root, config, runner).propose_statement(OB, 'context', None)


def test_frozen_claim_cannot_change_during_proof_or_repair(root, config):
    intended = demo_proposal('OBL-ES-1')
    wrong = dict(intended, statement='A weaker conclusion')
    r = make(root, config, FakeRunner(json.dumps(wrong)))
    for action in (lambda: r.prove_frozen(intended, {'spec_id': 'synthetic'}, None),
                   lambda: r.revise(intended, {}, None), lambda: r.fix_lean(intended, {}, None)):
        with pytest.raises(AgentError, match='frozen claim'):
            action()
