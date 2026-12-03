#!/usr/bin/env bash
# Reproduce the Lean/checker environment used for this workspace.
# Needs: git, curl, python3, ~8 GB free disk, network to GitHub + Lean/Mathlib caches.
set -euo pipefail
ROOT="$HOME"
export PATH="$HOME/bin:$HOME/.elan/bin:$PATH"

# 1. elan + Lean (the pinned toolchain is selected automatically by the project)
if ! command -v elan >/dev/null; then
  curl -sS https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/elan-init.sh
  bash /tmp/elan-init.sh -y
fi

# 2. GitHub CLI (used by tools/oma.sh for the desk and PRs)
if ! command -v gh >/dev/null; then
  mkdir -p "$HOME/bin"
  curl -sSL https://github.com/cli/cli/releases/download/v2.62.0/gh_2.62.0_linux_amd64.tar.gz -o /tmp/gh.tgz
  tar -xzf /tmp/gh.tgz -C /tmp
  cp /tmp/gh_2.62.0_linux_amd64/bin/gh "$HOME/bin/"
fi

# 3. open-math-agents checkout + pinned formal-conjectures + Mathlib cache
if [ ! -d "$HOME/oma/.git" ]; then
  git clone --filter=blob:none https://github.com/lefttosolve2/open-math-agents "$HOME/oma"
fi
cd "$HOME/oma"
# gh auth login (or export GH_TOKEN) must already be done for `oma.sh next/submit`;
# setup itself only needs read access.
tools/oma.sh setup

# 4. Verify the adapters (expected: only the policy-gated imports fail lint)
"$HOME/scratchpad/lean/adapter/verify.sh"

echo "Environment ready. See STATUS.md and resources/notes/desk-analysis-2026-12-03.md."
