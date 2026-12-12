"""Scripted stand-ins for the two LLM agents (used by tests and `--dry-run`).

They implement exactly the interface of CodexResearcher / ClaudeReviewer, so the
whole orchestration path (memory, protocol validation, Lean verification) runs
without contacting any model provider.
"""
from __future__ import annotations

import copy

from core.protocol import parse_proposal, parse_review

DEMO_LEAN = """import HamiltonianQuantum

namespace HamiltonianQuantum.Research

/-- Dry-run example: every score entry lies in [0, 1]. -/
theorem score_mem_unit (d e : ℕ) : 0 ≤ score d e ∧ score d e ≤ 1 :=
  ⟨score_nonneg d e, score_le_one d e⟩

end HamiltonianQuantum.Research
"""


def demo_proposal(obligation_id: str, lean: bool = True) -> dict:
    return parse_proposal({
        "obligation_id": obligation_id, "lemma_id": None,
        "title": "Score entries lie in the unit interval",
        "statement": "For all d, e: 0 ≤ score(d, e) ≤ 1.",
        "assumptions": [{"text": "the weights sum to 1", "kind": "established_identity"}],
        "proof": "Each summand lies in [0, 1]; sum against weights that add up to 1.",
        "classification": "established_identity", "depends_on": ["score_def"],
        "numerical_evidence": "", "lean": {"code": DEMO_LEAN if lean else None,
                                           "theorem_names": ["HamiltonianQuantum.Research.score_mem_unit"] if lean else []},
        "response_to_objections": "", "obstruction": None, "confidence": "high", "context_requests": [],
    })


def demo_review(verdict: str = "VALID", issue: str = "") -> dict:
    return parse_review({
        "verdict": verdict, "summary": issue or "No mathematical error identified.",
        "objections": ([{"location": "proof", "issue": issue, "severity": "major"}] if issue else []),
        "counterexamples": [], "hidden_assumptions": [], "convergence_audit": "absolutely convergent",
        "circularity_analysis": "not circular", "reformulates_target": False,
        "suggested_repairs": [], "alternative_argument": None, "lean_audit": None, "context_requests": [],
    })


class ScriptedResearcher:
    """Returns queued proposals; records every call."""
    name = "researcher"

    def __init__(self, proposals: list[dict] | None = None, thread: str = "mock-thread"):
        self.queue = list(proposals or [])
        self.thread = thread
        self.calls: list[tuple[str, dict]] = []

    def check_model(self) -> None:
        return None

    def _next(self, fallback: dict) -> dict:
        p = self.queue.pop(0) if self.queue else fallback
        if isinstance(p, Exception):
            raise p
        return copy.deepcopy(p)

    last_usage = None

    def propose(self, obligation, context, thread_id):
        self.calls.append(("propose", {"obligation": obligation["id"], "thread": thread_id, "context": context}))
        return self._next(demo_proposal(obligation["id"])), self.thread

    def revise(self, proposal, review, thread_id, context=None, evidence=None):
        self.calls.append(("revise", {"lemma_id": proposal.get("lemma_id"), "thread": thread_id,
                                      "evidence": evidence}))
        p = self._next(proposal)
        p["lemma_id"] = proposal.get("lemma_id")
        return p, self.thread

    def fix_lean(self, proposal, lean_report, thread_id):
        self.calls.append(("fix_lean", {"lemma_id": proposal.get("lemma_id")}))
        p = self._next(proposal)
        p["lemma_id"] = proposal.get("lemma_id")
        return p, self.thread


class ScriptedReviewer:
    name = "reviewer"

    def __init__(self, reviews: list[dict] | None = None, session: str = "00000000-0000-4000-8000-000000000000"):
        self.queue = list(reviews or [])
        self.session = session
        self.calls: list[dict] = []

    last_usage = None

    def review(self, proposal, context, session_id, lean_report=None):
        self.calls.append({"lemma_id": proposal.get("lemma_id"), "session": session_id, "context": context})
        r = self.queue.pop(0) if self.queue else demo_review()
        if isinstance(r, Exception):
            raise r
        return copy.deepcopy(r), self.session, "mock-model"
