"""Session management and the single-writer lock.

Only the orchestrator process holding `state/writer.lock` may write Lean files
(into the research directory `HQResearch/`). Agents never write files: Codex
runs with a read-only sandbox and returns Lean source inside its JSON message;
Claude runs with read-only tools. Interactive use of the Codex/Claude VS Code
extensions should treat `HQResearch/` as owned by the orchestrator while it runs.
"""
from __future__ import annotations

import fcntl
import json
import os
import socket
import time
from pathlib import Path

from core.memory import ResearchMemory


class LockError(RuntimeError):
    pass


class WriterLock:
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self._fh = None

    def acquire(self) -> "WriterLock":
        self.path.parent.mkdir(parents=True, exist_ok=True)
        fh = open(self.path, "a+")
        try:
            fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            fh.seek(0)
            holder = fh.read().strip()
            fh.close()
            raise LockError(f"another orchestrator holds the writer lock: {holder or self.path}")
        fh.seek(0)
        fh.truncate()
        fh.write(json.dumps({"pid": os.getpid(), "host": socket.gethostname(), "since": time.time()}))
        fh.flush()
        self._fh = fh
        return self

    def release(self) -> None:
        if self._fh:
            fcntl.flock(self._fh.fileno(), fcntl.LOCK_UN)
            self._fh.close()
            self._fh = None

    def __enter__(self):
        return self.acquire()

    def __exit__(self, *exc):
        self.release()


class SessionManager:
    def __init__(self, memory: ResearchMemory):
        self.memory = memory

    def start(self, focus: str | None) -> dict:
        sid = self.memory.create_session(focus)
        return self.memory.get_session(sid)

    def resume(self, session_id: str | None = None) -> dict:
        s = self.memory.get_session(session_id) if session_id else self.memory.latest_session()
        if not s:
            raise LookupError(f"no session to resume ({session_id or 'none recorded'})")
        if s["status"] == "ACTIVE":
            pass
        self.memory.update_session(s["id"], status="ACTIVE")
        return self.memory.get_session(s["id"])

    def finish(self, session_id: str, status: str = "PAUSED", notes: str | None = None) -> None:
        fields = {"status": status}
        if notes:
            fields["notes"] = notes
        self.memory.update_session(session_id, **fields)
