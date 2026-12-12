"""Problem packs: everything specific to one research problem, kept out of the engine.

The engine (orchestration, verification, audits, approval, RAG) is problem-agnostic. A problem
pack is a directory, selected by ``config.json["problem"]``, containing

* ``problem.json``  — title, one-paragraph description, seed obligations, critical markers and
                      the cross-lingual retrieval benchmark;
* ``programme.md``  — the research programme and open targets, inserted into the researcher prompt;
* ``reviewer.md``   — problem-specific points the adversarial reviewer must check (optional).

Lean-facing settings (final target, its canonical type, open-target names that may never be used
as hypotheses) live in the ``lean`` section of ``config.json`` because the verifier consumes them.
"""
from __future__ import annotations

import json
from dataclasses import dataclass, field
from functools import lru_cache
from pathlib import Path

ENGINE_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_PROBLEM = "problems/example"


@dataclass(frozen=True)
class Obligation:
    id: str
    title: str
    statement: str
    priority: int


@dataclass(frozen=True)
class ProblemPack:
    root: Path
    title: str
    description: str
    programme: str
    reviewer_focus: str
    obligations: tuple[Obligation, ...]
    critical_obligations: tuple[str, ...] = ()
    critical_markers: tuple[str, ...] = ()
    critical_lemmas: tuple[str, ...] = ()
    final_markers: tuple[str, ...] = ()
    benchmark_queries: tuple[tuple[str, tuple[str, ...]], ...] = ()
    benchmark_notation: tuple[tuple[str, tuple[str, ...]], ...] = ()
    benchmark_claims: tuple[dict, ...] = field(default_factory=tuple)

    def files(self) -> list[Path]:
        """Files whose content defines the problem (hashed into the infrastructure version)."""
        return sorted(p for p in self.root.iterdir() if p.is_file())


def problem_dir(root: str | Path, cfg: dict | None = None) -> Path:
    """Resolve the pack directory: absolute, else relative to the project root, else to the engine."""
    rel = (cfg or {}).get("problem", DEFAULT_PROBLEM)
    p = Path(rel)
    if p.is_absolute():
        return p
    local = Path(root) / p
    return local if (local / "problem.json").is_file() else ENGINE_ROOT / p


@lru_cache(maxsize=16)
def _load(path: str) -> ProblemPack:
    d = Path(path)
    meta = json.loads((d / "problem.json").read_text(encoding="utf-8"))
    read = lambda name: (d / name).read_text(encoding="utf-8").strip() if (d / name).is_file() else ""
    bench = meta.get("rag_benchmark", {})
    return ProblemPack(
        root=d,
        title=meta["title"],
        description=meta["description"],
        programme=read("programme.md"),
        reviewer_focus=read("reviewer.md"),
        obligations=tuple(Obligation(o["id"], o["title"], o["statement"], int(o["priority"]))
                          for o in meta.get("obligations", [])),
        critical_obligations=tuple(meta.get("critical_obligations", [])),
        critical_markers=tuple(meta.get("critical_markers", [])),
        critical_lemmas=tuple(meta.get("critical_lemmas", [])),
        final_markers=tuple(meta.get("final_markers", [])),
        benchmark_queries=tuple((q, tuple(kw)) for q, kw in bench.get("queries", [])),
        benchmark_notation=tuple((q, tuple(kw)) for q, kw in bench.get("notation", [])),
        benchmark_claims=tuple(bench.get("claims", [])),
    )


def load_problem(root: str | Path = ENGINE_ROOT, cfg: dict | None = None) -> ProblemPack:
    return _load(str(problem_dir(root, cfg).resolve()))


def render_role(template: str, pack: ProblemPack) -> str:
    """Fill the problem placeholders of an agent role prompt."""
    return (template.replace("{{PROBLEM_TITLE}}", pack.title)
                    .replace("{{PROBLEM_PROGRAMME}}", pack.programme)
                    .replace("{{PROBLEM_REVIEW_FOCUS}}", pack.reviewer_focus or "(none)"))
