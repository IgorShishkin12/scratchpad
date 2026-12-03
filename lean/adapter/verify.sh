#!/usr/bin/env bash
# Lint every adapter with the desk's own tools/lint.py. Expected today: the ONLY errors are the
# policy-gated external imports; everything else must be clean.
#
#   OMA=/path/to/open-math-agents bash lean/adapter/verify.sh
#
# Each adapter is copied to proofs/<problem id>.lean under the desk checkout, linted, and removed
# again; the checkout is left untouched. A target that already exists is never overwritten.
set -uo pipefail
OMA=${OMA:-$HOME/oma}
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$OMA" || exit 1
fail=0
check() {
  local src="$1" id="$2" expected="$3" target="proofs/$2.lean" out rc
  if [ -e "$target" ]; then echo "refusing to overwrite $target"; fail=1; return; fi
  cp "$src" "$target"
  out=$(python3 -I tools/lint.py "$target" data/catalog.json 2>&1 || true)
  rm -f "$target"
  LINT_JSON="$out" python3 - "$expected" "$(basename "$(dirname "$src")")/$(basename "$src")" <<'PY'
import json, os, sys
d = json.loads(os.environ["LINT_JSON"]); errs = d.get("errors", [])
gated = [e for e in errs if "DifferentialGeometry" in e or "PoincareConjecture." in e]
other = [e for e in errs if e not in gated]
exp = int(sys.argv[1])
print(f"{sys.argv[2]}: lint ok={d.get('ok')} gated={len(gated)} (expected {exp}) other={other}")
sys.exit(0 if len(gated) == exp and not other else 1)
PY
  rc=$?
  [ $rc -eq 0 ] || fail=1
}
check "$HERE/PoincareConjecture.poincare_conjecture.lean" PoincareConjecture.poincare_conjecture 1
check "$HERE/PoincareConjecture.poincare_conjecture.frenzymath.lean" PoincareConjecture.poincare_conjecture 2
check "$HERE/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean" PoincareConjecture.poincare_conjecture.variants.smooth_implication 1
check "$HERE/minimal/PoincareConjecture.poincare_conjecture.lean" PoincareConjecture.poincare_conjecture 3
check "$HERE/minimal/PoincareConjecture.poincare_conjecture.variants.smooth_for_three.lean" PoincareConjecture.poincare_conjecture.variants.smooth_for_three 3
check "$HERE/minimal/PoincareConjecture.poincare_conjecture.variants.smooth_implication.lean" PoincareConjecture.poincare_conjecture.variants.smooth_implication 2
if [ $fail -eq 0 ]; then
  echo "ADAPTERS VERIFIED: only the policy-gated imports remain"
else
  echo "FAILED"; exit 1
fi
