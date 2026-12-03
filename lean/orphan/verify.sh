#!/bin/bash
# Reproduce the orphan-step check with a Mathlib-only stub of the reduction module.
# Needs the OMA checkout (OMA=/path/to/open-math-agents) with its Lean toolchain.
set -euo pipefail
OMA="${OMA:-/home/user/oma}"
FC="$OMA/.oma/formal-conjectures"
HERE="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$HOME/bin:$PATH"
LEANBIN="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/OMAReductions" "$WORK/build/OMAReductions"
cp "$HERE/stub_reduction_module.lean" "$WORK/OMAReductions/R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1.lean"
cd "$FC"
LP="$(lake env printenv LEAN_PATH)"
cd "$WORK"
LEAN_PATH="$LP" "$LEANBIN" -o build/OMAReductions/R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1.olean \
  OMAReductions/R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1.lean
cp "$HERE/PoincareConjecture.poincare_conjecture.R1.H1.R1.H3.R2.H2.R1.H2.R1.H2.lean" proof.lean
echo '#print axioms OMA.solution' >> proof.lean
LEAN_PATH="$WORK/build:$LP" "$LEANBIN" proof.lean
