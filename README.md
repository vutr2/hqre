# HQRE — a verification-first engine for AI-assisted mathematical research

[![tests](https://github.com/vutr2/hqre/actions/workflows/tests.yml/badge.svg)](https://github.com/vutr2/hqre/actions/workflows/tests.yml)

HQRE (Hamiltonian Quantum Research Engine) runs **LLM agents as untrusted research collaborators**.
One model proposes lemmas and proofs. A second model tries to break them. Nothing counts as
established until **Lean 4**, several **independent proof kernels** and a **cryptographically signed
human approval** agree.

LLMs write convincing mathematics that is often wrong. HQRE is built on the opposite assumption from
a chat assistant: every agent output is data to be checked, never a conclusion.

> This repository contains the engine only. I use it privately on an open problem; that research
> (Lean libraries, proofs, audit records) is not published here. The engine ships with a neutral
> example *problem pack* (the Erdős–Straus conjecture). The engine has not solved an open problem
> and makes no such claim.

## How it works

```mermaid
flowchart LR
    R["Researcher agent<br/>(Codex CLI, read-only sandbox)"] -->|statement only| F["Freeze spec<br/>(SHA-256, versioned)"]
    F -->|then proof + Lean| V{"Lean verifier"}
    R -.->|proposal JSON| C["Adversarial reviewer<br/>(Claude Code, Read/Grep only)"]
    C -.->|VALID / GAP / FALSE / CIRCULAR| R
    F --> A["Blind statement audit<br/>(separate agent + workspace)"]
    A -->|independent Lean spec| K["Kernel comparison<br/>candidate ⇔ spec"]
    V --> K
    K --> H["Human approval<br/>(ssh-keygen -Y sign)"]
    H --> FV(["FORMALLY_VERIFIED"])
```

1. **Discover**: the researcher proposes *one* statement per round, together with its assumptions,
   their classification and its dependencies. The output is a JSON message validated against the
   `hqre/1` schema.
2. **Freeze**: the statement is frozen (hashed, versioned) **before** any proof is requested. A
   later proof cannot quietly weaken the claim; any change goes through an explicit,
   reason-logged spec update.
3. **Formalize and verify**: Lean code from the agents passes through a staged pipeline (below).
   The reviewer's verdict is recorded but never counts as verification.
4. **Independent statement audit**: a different AI system gets a *blind* package (the frozen
   claim, definitions and environment, but no proof and no candidate Lean). It writes its own Lean
   specification. The engine then checks with the kernel that the candidate theorem implies the
   specification (both directions for critical results). Text leakage between candidate and
   specification is scanned with n-grams.
5. **Approve**: only a human holding a key listed in a trust anchor *outside* the repository can
   promote a result. The signature covers a canonical message (lemma, revision, hashes) and is
   re-verified every time the result is used.
6. **Reuse**: technically verified results can be reused downstream under their exact hypotheses.
   Conditional results keep their open obligations.

## Trust model

| Component | Can it promote a result? |
|---|---|
| Researcher agent (GPT via Codex CLI) | No. Proposals only. |
| Reviewer agent (Claude via Claude Code CLI) | No. `VALID` means "no error found", not "verified". |
| External statement/proof auditor (separate workspace, e.g. DeepSeek) | No. Reports are schema-checked data and never executed. |
| Lean 4 + Mathlib, independent kernels | Necessary, not sufficient. |
| Human, SSH-signed approval | Required for `FORMALLY_VERIFIED`. |

Agreement among AI systems is explicitly **not** treated as evidence of correctness.

## Engineering highlights

**Lean verification pipeline** ([agents/verifier.py](agents/verifier.py), [core/verification_engine.py](core/verification_engine.py))
- Source scan: rejects `sorry`/`axiom`/`native_decide`/`implemented_by`/`extern`, and for agent code
  any code execution or metaprogramming (`#eval`, `run_cmd`, `elab`, `macro`, `IO`, `Lean.*`,
  attribute-registered code…). Rejected code never touches the disk.
- Open targets of the problem may never appear as hypotheses unless a result is declared conditional.
- `lake build`, then a **transitive axiom audit** (only `propext`, `Classical.choice`, `Quot.sound`).
- Kernel replay with `leanchecker` and `lean4lean`. The proofs are exported with `lean4export`,
  statements are matched with `con-leche --compare`, and the export is re-checked by the external
  kernels `nanoda` and `con-ron`.
- `lake comparator` runs inside a bubblewrap sandbox in a Linux VM (Lima), provisioned by
  [verification/provision_linux_vm.sh](verification/provision_linux_vm.sh).
- An unavailable checker is reported as `UNAVAILABLE`, never as passed.

**Content-addressed certificates**: a verification certificate is bound to the module's import
closure, the frozen spec, its dependencies, the checker binaries and configuration, the
Lean/Mathlib manifest, the audits and the infrastructure version (which includes the problem pack).
Any change makes the certificate stale. `--dependency-graph` prints the bounded re-verification queue.

**Sandboxed compilation of untrusted specifications** ([core/spec_compile.py](core/spec_compile.py)):
`sandbox-exec` on macOS or `bwrap` on Linux, with a temporary HOME, no network, no keys, and CPU,
memory, file-size and open-file limits. If no sandbox is available the result is `UNAVAILABLE`;
there is never an unsandboxed fallback.

**Human approval** ([core/approval.py](core/approval.py), [core/batch_approval.py](core/batch_approval.py)):
`ssh-keygen -Y sign` with a dedicated namespace, a trust anchor kept outside the repository,
hardware-backed keys recommended, and batch approval as one signature over a finite, hashed package.
The generated Lean regions (`HQApproved/`, challenge imports) are regenerated from signed approvals
and checked byte-for-byte.

**Math-aware hybrid RAG** ([core/knowledge.py](core/knowledge.py), [core/rag_ingest.py](core/rag_ingest.py))
- Chunking by sections, numbered equations, propositions and proofs (parent/child), plus heuristic
  epistemic tags (open problem, conditional, obstruction…). PDF content is never trusted.
- SQLite FTS5 lexical search, dense embeddings (`bge-m3`, `fastembed` fallback, or a dependency-free
  hashing embedder) and exact-notation matching, fused with reciprocal-rank fusion.
- Dependency expansion with *atomic inclusion*: a statement is never shown without the definitions
  it needs. Already-sent chunks are not re-sent in the same conversation. Agents ask for missing
  context with `context_requests` (`"(7.2)"`, `"§6.1"`, `"lean:Foo.bar"`, `"lemma:L0003"`).
- Cross-lingual (Vietnamese documents, English queries), with a benchmark harness that compares
  full-context and RAG token usage.

**Operational safety**: a single-writer lock shared by research rounds and every CLI command that
writes; SQLite state with additive migrations; agents run with read-only sandboxes and restricted
tools; a privacy notice about which provider receives which content.

## Problem packs

The engine itself is problem-agnostic. Everything specific to one research problem lives in a pack
selected by `config.json → "problem"`:

```
problems/example/
├── problem.json   # title, description, seed obligations, critical markers, RAG benchmark
├── programme.md   # research programme and open targets, inserted into the researcher prompt
└── reviewer.md    # problem-specific checks for the adversarial reviewer
```

The Lean-facing settings live in `config.json → lean`: `final_target`, its canonical
`final_target_type`, and `open_targets` (names that may never be hypotheses). The pack is hashed into
the infrastructure version, so changing the programme invalidates the old certificates.

## Quick start

```bash
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt        # full RAG stack (pulls torch)
# or, for the test-suite only:
.venv/bin/pip install pytest numpy pypdf fonttools

.venv/bin/python -m pytest tests                  # hermetic: no models, no network, no Lean
.venv/bin/python orchestrator.py --help
```

The test-suite (372 tests) uses scripted agents, a synthetic Lean project
([tests/fixtures/project](tests/fixtures/project)) and throwaway signing keys. Tests marked `--lean`
need a Lean 4 + Mathlib project and are skipped by default.

Running real research rounds also requires a Lean 4 project (Lake, Mathlib) at the project root, the
Codex CLI and the Claude Code CLI. Optionally you can add the external kernels under `tools/` and a
Lima VM for `lake comparator`.

```bash
.venv/bin/python orchestrator.py --doctor          # what is installed / missing
.venv/bin/python orchestrator.py --rounds 1        # one research round on the configured problem
.venv/bin/python orchestrator.py --status
.venv/bin/python orchestrator.py --verify-incremental L0001
```

## Repository layout

```
orchestrator.py            CLI and research loop (rounds, review cycles, stall detection, reporting)
agents/                    researcher (Codex CLI), reviewer (Claude Code CLI), Lean verifier, scripted mocks
core/
  protocol.py              hqre/1 message schemas and validation
  memory.py, session.py    SQLite research memory, sessions, single-writer lock
  verification_engine.py   importance classes, requirements matrix, certificates, reuse
  spec_audit.py            frozen specs, blind statement audits, kernel comparisons
  spec_compile.py          sandboxed compilation of untrusted Lean
  external_audit*.py       export/import of independent audits through a separate workspace
  proof_audit_policy.py    per-finding evaluation of proof audits
  approval.py, batch_approval.py   SSH-signed human approval
  knowledge.py, rag_*.py, embeddings.py   math-aware hybrid RAG
  problem.py               problem-pack loader
prompts/                   role prompts (filled from the problem pack)
problems/example/          example problem pack (Erdős–Straus)
verification/              Linux VM provisioning and comparator runner
tests/                     hermetic test-suite and synthetic fixtures
```

## License

MIT, see [LICENSE](LICENSE).
