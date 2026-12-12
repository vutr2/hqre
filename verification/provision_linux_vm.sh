#!/usr/bin/env bash
# One-time provisioning of the Linux verification VM (Debian 13, run INSIDE the VM).
# Installs bubblewrap (sandbox used by `lake comparator`), zstd, rsync, git, curl,
# elan, and the Lean v4.36.0 toolchain (judge + bundled independent kernels).
#
# From macOS:  limactl shell hq-verify -- bash /path/to/project/verification/provision_linux_vm.sh
set -euo pipefail

[[ "$(uname -s)" == "Linux" ]] || { echo "run this inside the Linux VM" >&2; exit 2; }

export DEBIAN_FRONTEND=noninteractive
sudo apt-get update -qq
sudo apt-get install -y -qq bubblewrap zstd rsync git curl ca-certificates >/dev/null

# bwrap needs unprivileged user namespaces (enabled by default on Debian).
if ! bwrap --unshare-all --die-with-parent --ro-bind / / true 2>/dev/null; then
  echo "bwrap cannot create an unprivileged user namespace on this kernel" >&2
  sysctl kernel.unprivileged_userns_clone 2>/dev/null || true
  exit 3
fi
echo "bwrap: unprivileged user namespaces OK ($(bwrap --version))"

# elan — official installer from the leanprover/elan repository.
if ! command -v elan >/dev/null && [[ ! -x "$HOME/.elan/bin/elan" ]]; then
  tmp="$(mktemp -d)"
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$tmp/elan-init.sh"
  sh "$tmp/elan-init.sh" -y --default-toolchain none --no-modify-path
  rm -rf "$tmp"
fi
export PATH="$HOME/.elan/bin:$PATH"
grep -q '.elan/bin' "$HOME/.profile" 2>/dev/null || echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$HOME/.profile"

elan toolchain install leanprover/lean4:v4.36.0
T="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
for b in lake lean leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
  [[ -x "$T/$b" ]] && echo "ok   $b" || echo "MISSING $b"
done
echo "provisioning complete"
