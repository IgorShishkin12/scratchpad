#!/usr/bin/env bash
# Verify the adapter against the desk lint. Expected today: exactly one error,
# the policy-gated DifferentialGeometry import. Everything else must be clean.
set -euo pipefail
OMA=${OMA:-$HOME/oma}
cp "$(dirname "$0")/PoincareConjecture.poincare_conjecture.lean" \
   "$OMA/proofs/PoincareConjecture.poincare_conjecture.lean"
cd "$OMA"
python3 -I tools/lint.py proofs/PoincareConjecture.poincare_conjecture.lean data/catalog.json | \
python3 -c '
import json,sys
d=json.load(sys.stdin)
errs=d.get("errors",[])
gated=[e for e in errs if "DifferentialGeometry" in e]
other=[e for e in errs if "DifferentialGeometry" not in e]
print("lint ok:", d.get("ok"))
print("gated-import errors (expected 1):", len(gated))
print("other errors (expected 0):", other)
assert len(gated)==1 and not other, "unexpected lint state"
print("ADAPTER VERIFIED: only the policy-gated import remains")
'
