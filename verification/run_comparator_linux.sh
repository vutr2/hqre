#!/usr/bin/env bash
# Run `lake comparator` (Lean v4.36.0, bwrap sandbox, --paranoid) on the NDJSON exports,
# lean4export v4.33.0 on Lean 4.33.1 .olean files, judged by
# `lake comparator --challenge-from-export --solution-from-export` on Lean v4.36.0.
#
# Runs on a LINUX host or VM with bubblewrap + elan (see provision_linux_vm.sh).
#   usage: run_comparator_linux.sh [PROJECT_DIR]
# PROJECT_DIR (default: this script's project) may be a read-only mount; the project is
# copied (without .lake, tools, state, research documents, archive, .git) into a writable
# work directory $HQ_COMPARATOR_WORK (default ~/hq-comparator) before judging.
#
# Steps from macOS (automated by `python orchestrator.py --verify --full` when the
# Lima VM `hq-verify` exists):
#   1. python orchestrator.py --verify --full      (writes verification/out/*)
#   2. limactl shell hq-verify -- bash <project>/verification/run_comparator_linux.sh <project>
set -euo pipefail

SRC="$(cd "${1:-$(dirname "$0")/..}" && pwd)"
WORK="${HQ_COMPARATOR_WORK:-$HOME/hq-comparator}"
export PATH="$HOME/.elan/bin:$PATH"

[[ "$(uname -s)" == "Linux" ]] || { echo "lake comparator needs Linux (bwrap)" >&2; exit 2; }
command -v bwrap >/dev/null || { echo "bubblewrap (bwrap) not installed — run provision_linux_vm.sh" >&2; exit 2; }
command -v elan >/dev/null || { echo "elan not installed — run provision_linux_vm.sh" >&2; exit 2; }
for f in challenge.ndjson solution.ndjson comparator.json; do
  [[ -f "$SRC/verification/out/$f" ]] || {
    echo "missing $SRC/verification/out/$f — run 'python orchestrator.py --verify --full' first" >&2; exit 2; }
done

mkdir -p "$WORK"
rsync -a --delete \
  --exclude '.lake/' --exclude 'tools/' --exclude '.venv/' --exclude 'state/' \
  --exclude 'research/' --exclude 'archive/' --exclude '.git/' --exclude '__pycache__/' \
  --exclude 'verification/out/' \
  "$SRC/" "$WORK/"
mkdir -p "$WORK/verification/out"
cp "$SRC/verification/out/challenge.ndjson" "$SRC/verification/out/solution.ndjson" \
   "$SRC/verification/out/comparator.json" "$WORK/verification/out/"

cd "$WORK"
elan toolchain install leanprover/lean4:v4.36.0 >/dev/null 2>&1 || true
T="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
LAKE="$T/lake"
echo "== judge: $("$LAKE" --version)"
echo "== exports (sha256):"
sha256sum verification/out/challenge.ndjson verification/out/solution.ndjson

# External kernels on the export: Lean's paranoid kernel,
# nanoda, con-leche and con-ron (all bundled with Lean v4.36.0). `--paranoid` is NOT used:
# it would also run the v4.36 lean4lean, which hard-codes v4.36 core definitions
# (e.g. `Decidable.intro`, absent in Lean 4.33.1) and so cannot check a 4.33.1 export.
# lean4lean built for v4.33.1 is run on the .olean files on the host instead.
python3 - "verification/out/comparator.json" "$T" <<'PY'
import json, sys
path, t = sys.argv[1], sys.argv[2]
cfg = json.load(open(path))
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {
    "Lean paranoid": [f"{t}/leanchecker-paranoid", "--silent", "--from-export"],
    "nanoda": [f"{t}/nanoda_bin"],
    "con-leche": [f"{t}/con-leche"],
    "con-ron": [f"{t}/con-ron"],
}
json.dump(cfg, open(path, "w"), indent=2)
PY
echo "== external kernels: Lean paranoid, nanoda, con-leche, con-ron (+ Lean default kernel)"

set +e
"$LAKE" comparator \
  --config verification/out/comparator.json \
  --challenge-from-export verification/out/challenge.ndjson \
  --solution-from-export verification/out/solution.ndjson
rc=$?
set -e
echo "HQCOMPARATOR {\"exit\": $rc, \"ok\": $([[ $rc -eq 0 ]] && echo true || echo false)}"
exit $rc
