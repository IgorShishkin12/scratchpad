#!/usr/bin/env bash
# Build the pinned external library, then check the exact desk target and its axioms.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
lake build PoincareConjecture
lake env lean verify/PoincareVerify.lean
