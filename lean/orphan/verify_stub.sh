#!/bin/bash
export PATH="$HOME/.elan/bin:$HOME/bin:$PATH"
LEANBIN="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
cd /home/user/oma/.oma/formal-conjectures || exit 1
LP=$(lake env printenv LEAN_PATH)
echo "elapsed=$(( $(date +%s) - $(cat /home/user/timer_start.txt) ))s"
cd /home/user/work/stub || exit 1
LEAN_PATH="$LP" timeout 300 "$LEANBIN" -o /home/user/work/stubbuild/OMAReductions/R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1.olean OMAReductions/R_PoincareConjecture_poincare_conjecture_R1_H1_R1_H3_R2_H2_R1_H2_R1.lean 2>&1 | tail -10
echo "stub exit=${PIPESTATUS[0]}"
cd /home/user/oma || exit 1
LEAN_PATH="/home/user/work/stubbuild:$LP" timeout 300 "$LEANBIN" proofs/PoincareConjecture.poincare_conjecture.R1.H1.R1.H3.R2.H2.R1.H2.R1.H2.lean 2>&1 | tail -10
echo "proof exit=${PIPESTATUS[0]}"
