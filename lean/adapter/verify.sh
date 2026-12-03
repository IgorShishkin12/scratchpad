#!/usr/bin/env bash
# Verify both adapters against the desk lint. Expected today: the ONLY errors are
# the policy-gated external imports. Everything else must be clean.
set -uo pipefail
OMA=${OMA:-$HOME/oma}
cd "$OMA" || exit 1
check() {
  local src="$1" expected="$2" name out
  name=$(basename "$src")
  cp "$src" proofs/PoincareConjecture.poincare_conjecture.lean
  out=$(python3 -I tools/lint.py proofs/PoincareConjecture.poincare_conjecture.lean data/catalog.json 2>&1 || true)
  LINT_JSON="$out" python3 - "$expected" "$name" <<'PY'
import json, os, sys
d=json.loads(os.environ["LINT_JSON"]); errs=d.get("errors",[])
gated=[e for e in errs if "DifferentialGeometry" in e or "PoincareConjecture." in e]
other=[e for e in errs if e not in gated]
exp=int(sys.argv[1])
print(f"{sys.argv[2]}: lint ok={d.get('ok')} gated={len(gated)} (expected {exp}) other={other}")
assert len(gated)==exp and not other, "unexpected lint state"
PY
}
check /home/user/scratchpad/lean/adapter/PoincareConjecture.poincare_conjecture.lean 1 || exit 1
check /home/user/scratchpad/lean/adapter/PoincareConjecture.poincare_conjecture.frenzymath.lean 2 || exit 1
echo "ADAPTERS VERIFIED: only the policy-gated imports remain"
