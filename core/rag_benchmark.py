"""Benchmark: full-context vs RAG-assisted research contexts on representative tasks.

Measures token counts (estimated with the configured chars/token ratio, and — with
`live=True` — the providers' actual input/output token usage), retrieval relevance on a
cross-lingual query set defined by the problem pack, dependency coverage, duplicate rate,
retrieval and indexing latency, and multi-round token reduction.
"""
from __future__ import annotations

import json
import shutil
import statistics
import tempfile
import time
import uuid
from pathlib import Path

from core.problem import load_problem

# The query sets come from the problem pack (problem.json "rag_benchmark"): free-text queries
# (a chunk is relevant if its section title or label contains one of the expected substrings),
# exact-notation queries (equation numbers, symbols, Lean names) and representative claims used
# as reviewer tasks.
_PACK = load_problem()
RELEVANCE_SET = [(q, list(kw)) for q, kw in _PACK.benchmark_queries]
NOTATION_SET = [(q, list(kw)) for q, kw in _PACK.benchmark_notation]
REVIEW_TASKS = [dict(c) for c in _PACK.benchmark_claims]


class _ScratchLog:
    """Proxy to the research memory that keeps the 'already sent' log in RAM (benchmark only)."""

    def __init__(self, memory):
        self._m = memory
        self._sent: dict[str, set[str]] = {}

    def __getattr__(self, name):
        return getattr(self._m, name)

    def sent_chunk_ids(self, conversation_id):
        return set(self._sent.get(conversation_id, set()))

    def log(self, conversation_id, ids):
        self._sent.setdefault(conversation_id, set()).update(ids)


def _relevant(c: dict, expect: list[str]) -> bool:
    text = f"{c.get('title') or ''} {c.get('label') or ''}".lower()
    return any(e.lower() in text for e in expect)


def relevance(kb, query_set=None, **kw) -> dict:
    query_set = query_set or RELEVANCE_SET
    hits3 = hits5 = 0
    rr, lat = 0.0, []
    per = []
    for q, expect in query_set:
        t0 = time.perf_counter()
        ranked = kb.rank(q, **kw)
        lat.append((time.perf_counter() - t0) * 1000)
        first = next((i + 1 for i, (_, c, _) in enumerate(ranked) if _relevant(c, expect)), None)
        hits3 += bool(first and first <= 3)
        hits5 += bool(first and first <= 5)
        rr += 1.0 / first if first else 0.0
        per.append({"query": q, "first_relevant_rank": first})
    n = len(query_set)
    return {"hit@3": hits3, "hit@5": hits5, "n": n, "mrr": round(rr / n, 3),
            "latency_ms_median": round(statistics.median(lat), 1), "per_query": per}


def run(orch, live: bool = False, measure_cold_index: bool = True) -> dict:
    from core.rag_context import RAGContextBuilder
    kb, mem, cfg = orch.knowledge, orch.memory, orch.cfg
    out: dict = {"config": {k: cfg["rag"].get(k) for k in ("chars_per_token", "researcher_budget_tokens",
                                                            "reviewer_budget_tokens", "checkpoint_budget_tokens")},
                 "embedder": None}
    # -------- indexing latency
    t0 = time.perf_counter()
    warm = kb.index(mem)
    out["index_incremental_noop"] = {"seconds": round(time.perf_counter() - t0, 3),
                                     "docs_reparsed": warm["docs_reparsed"], "embeddings_new": warm["embeddings_new"]}
    out["embedder"] = warm.get("embedder")
    if measure_cold_index:
        tmp = Path(tempfile.mkdtemp(prefix="hqre-kb-"))
        try:
            cold_cfg = json.loads(json.dumps(cfg))
            cold_cfg["rag"]["database"] = str(tmp / "kb.db")
            from core.knowledge import KnowledgeBase
            cold = KnowledgeBase(orch.root, cold_cfg, embedder=kb.embedder)
            t0 = time.perf_counter()
            cst = cold.index(mem)
            out["index_cold"] = {"seconds": round(time.perf_counter() - t0, 3), "extract_seconds":
                                 round(cst["extract_seconds"], 3), "embed_seconds": round(cst["embed_seconds"], 3),
                                 "chunks": cst["chunks_new"], "embeddings_new": cst["embeddings_new"]}
            cold.close()
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    status = kb.status()
    cur = sum(r["n"] for r in status["chunks_by_kind"])
    out["chunks_current"] = cur
    out["duplicate_rate"] = round(status["duplicates"] / cur, 4) if cur else 0.0
    out["cycles_flagged"] = len(status["cycles"])
    # -------- relevance (hybrid vs ablations)
    out["relevance"] = {"hybrid": relevance(kb), "semantic_only": relevance(kb, use_lexical=False),
                        "lexical_only": relevance(kb, use_semantic=False)}
    out["relevance_notation"] = {"hybrid": relevance(kb, NOTATION_SET),
                                 "semantic_only": relevance(kb, NOTATION_SET, use_lexical=False),
                                 "lexical_only": relevance(kb, NOTATION_SET, use_semantic=False)}
    # -------- researcher tasks: full vs RAG (first message) + 3-round projection
    scratch = _ScratchLog(mem)
    rag = RAGContextBuilder(orch.root, cfg, scratch, lambda: kb, orch.context)
    tasks, cov = [], []
    for ob in mem.open_obligations():
        full = orch.context.build(ob)
        text, info = rag.researcher(ob, None, "rag")
        conv = f"bench-{uuid.uuid4().hex[:8]}"
        scratch.log(conv, info["chunk_ids"])
        rounds_rag = [info["tokens_est"]]
        for _ in range(2):
            t2, i2 = rag.researcher(ob, conv, "rag")
            scratch.log(conv, i2["chunk_ids"])
            rounds_rag.append(i2["tokens_est"])
        ft = kb.tokens(full)
        cov.append(info["dependency_coverage"])
        tasks.append({"task": f"researcher {ob['id']}", "full_tokens": ft, "rag_tokens": info["tokens_est"],
                      "reduction": round(1 - info["tokens_est"] / ft, 3), "chunks": len(info["chunk_ids"]),
                      "omitted_dependencies": info["omitted"], "dependency_coverage": info["dependency_coverage"],
                      "retrieval_ms": info["retrieval_ms"],
                      "three_rounds_old": 3 * ft,          # old behaviour: full context re-sent every round
                      "three_rounds_rag": sum(rounds_rag),
                      "three_rounds_reduction": round(1 - sum(rounds_rag) / (3 * ft), 3)})
    for t in REVIEW_TASKS:
        full = orch.context.build(None)
        text, info = rag.reviewer(t, None, "rag")
        ft = kb.tokens(full)
        cov.append(info["dependency_coverage"])
        tasks.append({"task": f"reviewer: {t['title']}", "full_tokens": ft, "rag_tokens": info["tokens_est"],
                      "reduction": round(1 - info["tokens_est"] / ft, 3), "chunks": len(info["chunk_ids"]),
                      "omitted_dependencies": info["omitted"], "dependency_coverage": info["dependency_coverage"],
                      "retrieval_ms": info["retrieval_ms"]})
    out["tasks"] = tasks
    out["mean_reduction_first_message"] = round(statistics.mean(t["reduction"] for t in tasks), 3)
    three = [t for t in tasks if "three_rounds_reduction" in t]
    out["mean_reduction_three_rounds"] = round(statistics.mean(t["three_rounds_reduction"] for t in three), 3) if three else None
    out["mean_dependency_coverage"] = round(statistics.mean(cov), 3) if cov else None
    if live:
        out["live"] = live_usage(orch, rag)
    (orch.root / "state").mkdir(exist_ok=True)
    (orch.root / "state" / "rag_benchmark.json").write_text(json.dumps(out, indent=2, ensure_ascii=False))
    return out


def calibrate(calls: list[dict]) -> dict:
    """Per agent: characters per ACTUAL provider token for context text, and the fixed per-call
    overhead (CLI system prompt, tool schemas…), from the full-vs-RAG difference."""
    out = {}
    for agent in ("codex", "claude"):
        by = {c["mode"]: c for c in calls if c["agent"] == agent and (c.get("usage") or {}).get("input_tokens")}
        if {"full", "rag"} <= set(by):
            f, r = by["full"], by["rag"]
            dchars = f["context_chars"] - r["context_chars"]
            dtok = f["usage"]["input_tokens"] - r["usage"]["input_tokens"]
            if dchars > 0 and dtok > 0:
                cpt = dchars / dtok
                out[agent] = {"chars_per_token": round(cpt, 3),
                              "fixed_overhead_tokens": round(r["usage"]["input_tokens"] - r["context_chars"] / cpt),
                              "actual_input_full": f["usage"]["input_tokens"],
                              "actual_input_rag": r["usage"]["input_tokens"],
                              "actual_reduction": round(1 - r["usage"]["input_tokens"] / f["usage"]["input_tokens"], 3),
                              "context_tokens_full": round(f["context_chars"] / cpt),
                              "context_tokens_rag": round(r["context_chars"] / cpt)}
    return out


def live_usage(orch, rag) -> dict:
    """Actual provider token usage for one representative task in both modes. Uses LOW
    reasoning effort and a trivial instruction: this measures INPUT size, not research."""
    from agents.researcher import CodexResearcher
    from agents.reviewer import ClaudeReviewer
    ob = orch.memory.open_obligations()[0]
    rcfg = dict(orch.cfg["researcher"], reasoning_effort="low")
    ccfg = dict(orch.cfg["reviewer"], effort="low")
    res = {"note": "token-measurement calls with reasoning effort 'low' (not research)", "calls": []}
    for mode in ("full", "rag"):
        ctx, info = rag.researcher(ob, None, mode)
        codex = CodexResearcher(orch.root, rcfg)
        msg = {"protocol": "hqre/1", "type": "task.measure", "obligation": ob, "context": ctx,
               "instructions": "TOKEN MEASUREMENT ONLY. Do not research. Return a minimal valid proposal JSON with "
                               "classification obstruction_report, short placeholder strings and empty lists."}
        err = None
        try:
            codex.ask(msg, None)
        except Exception as exc:                      # record, never crash the benchmark
            err = str(exc)[:300]
        res["calls"].append({"agent": "codex", "mode": mode, "context_chars": info["chars"],
                             "context_tokens_est": info["tokens_est"], "usage": codex.last_usage, "error": err})
        orch.memory.record_usage(None, None, "researcher", f"benchmark-{mode}", rcfg["model"], info, codex.last_usage)
    proposal = dict(REVIEW_TASKS[min(1, len(REVIEW_TASKS) - 1)], obligation_id=ob["id"], lemma_id=None, classification="conditional_result",
                    numerical_evidence="", lean={"code": None, "theorem_names": []}, response_to_objections="",
                    obstruction=None, confidence="low", context_requests=[])
    for mode in ("full", "rag"):
        ctx, info = rag.reviewer(proposal, None, mode)
        claude = ClaudeReviewer(orch.root, ccfg)
        msg = {"protocol": "hqre/1", "type": "task.measure", "proposal": proposal, "context": ctx,
               "instructions": "TOKEN MEASUREMENT ONLY. Give a one-sentence summary and minimal valid fields."}
        err, model = None, None
        try:
            _, _, model = claude.ask(msg, None)
        except Exception as exc:
            err = str(exc)[:300]
        res["calls"].append({"agent": "claude", "mode": mode, "context_chars": info["chars"],
                             "context_tokens_est": info["tokens_est"], "model": model, "usage": claude.last_usage,
                             "error": err})
        orch.memory.record_usage(None, None, "reviewer", f"benchmark-{mode}", model, info, claude.last_usage)
    res["calibration"] = calibrate(res["calls"])
    return res
