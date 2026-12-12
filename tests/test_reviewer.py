"""Claude adapter tests with mocked subprocesses (no model calls)."""
import json
import sys

import pytest

from agents.base import AgentError, AgentTimeout, ProcessResult
from agents.mock import demo_proposal, demo_review
from agents.reviewer import ClaudeReviewer


class FakeClaude:
    def __init__(self, result=None, assistant_text="Checking convergence…", raise_exc=None):
        self.result = result
        self.assistant_text = assistant_text
        self.raise_exc = raise_exc
        self.calls = []

    def __call__(self, argv, *, stdin_text=None, timeout, cwd=None, on_stdout_line=None, **kw):
        self.calls.append({"argv": list(argv), "stdin": stdin_text})
        if self.raise_exc:
            raise self.raise_exc
        events = [{"type": "system", "subtype": "init", "model": "claude-opus-5-5"},
                  {"type": "assistant", "message": {"content": [{"type": "text", "text": self.assistant_text}]}}]
        if self.result is not None:
            events.append(self.result)
        for e in events:
            on_stdout_line(json.dumps(e))
        return ProcessResult(list(argv), 0, "", "", 0.1)


def make(root, config, runner, seen=None):
    cfg = dict(config["reviewer"], binary=sys.executable)
    return ClaudeReviewer(root, cfg, runner=runner,
                          on_event=(lambda k, t: seen.append((k, t))) if seen is not None else None)


def ok_result(review, sid="11111111-1111-4111-8111-111111111111"):
    return {"type": "result", "subtype": "success", "is_error": False, "session_id": sid,
            "result": json.dumps(review), "structured_output": review}


def test_review_structured_output(root, config):
    seen = []
    runner = FakeClaude(ok_result(demo_review("GAP", "tail estimate missing")))
    review, sid, model = make(root, config, runner, seen).review(demo_proposal("OBL-ES-1"), "ctx", None)
    assert review["verdict"] == "GAP"
    assert model == "claude-opus-5-5"
    argv = runner.calls[0]["argv"]
    assert "-p" in argv and "--session-id" in argv
    assert argv[argv.index("--model") + 1] == config["reviewer"]["model"]
    assert argv[argv.index("--effort") + 1] == config["reviewer"]["effort"]
    disallowed = argv[argv.index("--disallowed-tools") + 1]
    for tool in ("Bash", "Edit", "Write"):
        assert tool in disallowed                    # reviewer is read-only
    assert json.loads(argv[argv.index("--json-schema") + 1])["properties"]["verdict"]["enum"] == \
        ["VALID", "GAP", "FALSE", "CIRCULAR"]
    assert ("assistant", "Checking convergence…") in seen


def test_review_resume_uses_resume_flag(root, config):
    runner = FakeClaude(ok_result(demo_review()))
    _, sid, _ = make(root, config, runner).review(demo_proposal("OBL-ES-1"), None, "22222222-2222-4222-8222-222222222222")
    argv = runner.calls[0]["argv"]
    assert argv[argv.index("--resume") + 1] == "22222222-2222-4222-8222-222222222222"
    assert "--session-id" not in argv


def test_review_text_fallback(root, config):
    res = ok_result(demo_review("FALSE", "counterexample y_k = δ_{k,1}"))
    res.pop("structured_output")
    res["result"] = "Verdict follows:\n```json\n" + json.dumps(demo_review("FALSE", "x")) + "\n```"
    review, _, _ = make(root, config, FakeClaude(res)).review(demo_proposal("OBL-ES-1"), None, None)
    assert review["verdict"] == "FALSE"


def test_invalid_verdict_rejected(root, config):
    bad = demo_review()
    bad["verdict"] = "PROBABLY_FINE"
    with pytest.raises(AgentError, match="invalid review"):
        make(root, config, FakeClaude(ok_result(bad))).review(demo_proposal("OBL-ES-1"), None, None)


def test_malformed_json_rejected(root, config):
    res = {"type": "result", "subtype": "success", "is_error": False, "session_id": "x", "result": "not json"}
    with pytest.raises(AgentError, match="invalid review"):
        make(root, config, FakeClaude(res)).review(demo_proposal("OBL-ES-1"), None, None)


def test_error_result_rejected(root, config):
    res = {"type": "result", "subtype": "error_max_budget_usd", "is_error": True, "session_id": "x"}
    with pytest.raises(AgentError, match="Claude reported an error"):
        make(root, config, FakeClaude(res)).review(demo_proposal("OBL-ES-1"), None, None)


def test_missing_result_rejected(root, config):
    with pytest.raises(AgentError, match="no result"):
        make(root, config, FakeClaude(None)).review(demo_proposal("OBL-ES-1"), None, None)


def test_timeout_propagates(root, config):
    with pytest.raises(AgentTimeout):
        make(root, config, FakeClaude(raise_exc=AgentTimeout("t"))).review(demo_proposal("OBL-ES-1"), None, None)



def test_usage_is_captured_from_result(root, config):
    res = ok_result(demo_review())
    res["usage"] = {"input_tokens": 50, "cache_creation_input_tokens": 9000, "cache_read_input_tokens": 1000,
                    "output_tokens": 321}
    res["total_cost_usd"] = 0.12
    rv = make(root, config, FakeClaude(res))
    rv.review(demo_proposal("OBL-ES-1"), None, None)
    assert rv.last_usage["input_tokens"] == 10050 and rv.last_usage["output_tokens"] == 321


def test_context_is_sent_whenever_provided(root, config):
    runner = FakeClaude(ok_result(demo_review()))
    make(root, config, runner).review(demo_proposal("OBL-ES-1"), "NEW EVIDENCE", "22222222-2222-4222-8222-222222222222")
    assert "NEW EVIDENCE" in runner.calls[0]["stdin"]          # deltas are sent even within a session
