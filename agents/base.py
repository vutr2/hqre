"""Subprocess plumbing shared by all agents (no shell, enforced timeouts)."""
from __future__ import annotations

import glob
import os
import shutil
import signal
import subprocess
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Sequence


class AgentError(RuntimeError):
    """A subprocess-backed agent failed (non-zero exit, timeout, missing binary)."""


class AgentTimeout(AgentError):
    pass


@dataclass
class ProcessResult:
    argv: list[str]
    returncode: int
    stdout: str
    stderr: str
    seconds: float


def run_process(argv: Sequence[str], *, stdin_text: str | None = None, timeout: float,
                cwd: str | Path | None = None, env: dict | None = None,
                on_stdout_line: Callable[[str], None] | None = None,
                check: bool = True) -> ProcessResult:
    """Run `argv` (list form, never a shell string) with a hard timeout.

    stdout is read line by line so callers can stream progress. On timeout the
    whole process group is killed.
    """
    if isinstance(argv, (str, bytes)):
        raise TypeError("argv must be a sequence, never a shell string")
    argv = [str(a) for a in argv]
    t0 = time.monotonic()
    try:
        proc = subprocess.Popen(
            argv, stdin=subprocess.PIPE if stdin_text is not None else subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=str(cwd) if cwd else None,
            env=env, text=True, encoding="utf-8", errors="replace", start_new_session=True,
        )
    except FileNotFoundError as exc:
        raise AgentError(f"executable not found: {argv[0]}") from exc

    out_lines: list[str] = []
    err_chunks: list[str] = []

    def _read_out():
        assert proc.stdout is not None
        for line in proc.stdout:
            out_lines.append(line)
            if on_stdout_line:
                try:
                    on_stdout_line(line.rstrip("\n"))
                except Exception:
                    pass

    def _read_err():
        assert proc.stderr is not None
        err_chunks.append(proc.stderr.read())

    readers = [threading.Thread(target=_read_out, daemon=True), threading.Thread(target=_read_err, daemon=True)]
    for r in readers:
        r.start()
    if stdin_text is not None:
        try:
            assert proc.stdin is not None
            proc.stdin.write(stdin_text)
            proc.stdin.close()
        except BrokenPipeError:
            pass
    try:
        proc.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()
        for r in readers:
            r.join(timeout=5)
        raise AgentTimeout(f"timed out after {timeout:.0f}s: {argv[0]}")
    for r in readers:
        r.join(timeout=30)
    res = ProcessResult(argv, proc.returncode, "".join(out_lines), "".join(err_chunks),
                        time.monotonic() - t0)
    if check and res.returncode != 0:
        tail = (res.stderr or res.stdout)[-2000:]
        raise AgentError(f"{Path(argv[0]).name} exited with code {res.returncode}: {tail}")
    return res


def resolve_binary(name: str, configured: str = "auto") -> str | None:
    """Find a CLI: explicit path, then PATH, then the newest VS Code extension copy."""
    if configured and configured != "auto":
        p = Path(configured).expanduser()
        return str(p) if p.exists() else None
    found = shutil.which(name)
    if found:
        return found
    patterns = {
        "codex": "~/.vscode/extensions/openai.chatgpt-*/bin/*/codex",
        "claude": "~/.vscode/extensions/anthropic.claude-code-*/resources/native-binary/claude",
    }
    pat = patterns.get(name)
    if not pat:
        return None
    candidates = sorted(glob.glob(os.path.expanduser(pat)), key=os.path.getmtime)
    return candidates[-1] if candidates else None
