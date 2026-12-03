#!/bin/bash
# Compile the stub-endpoint copies of the adapters against a reduced Mathlib import set.
#
#   OMA_FC=/path/to/formal-conjectures bash lean/adapter/tests/compile_stubs.sh [stub ...]
#
# The copies are produced by tools/make_stub.py: they import only Mathlib, carry verbatim copies of
# the upstream definitions, and replace every external declaration by a `sorry`-ed stand-in.  A
# clean run (exit 0, no `: error` lines, and only the stand-ins' `sorry` warnings) verifies the
# adapter modulo the external library.  The two import lists are transitive closures of the Mathlib
# modules that define the identifiers used; they load in about 1 GB (long-form adapters) and well
# under that (short-form adapters) instead of the 6 GB of `import Mathlib`, which is what makes
# the check possible on a small machine.  The lists are produced by
#
#   python3 tools/min_imports.py <mathlib> <stub.lean> [--no-tactic-umbrella] \
#       [--extra Mathlib.Geometry.Manifold.Instances.Real,Mathlib.Geometry.Manifold.Instances.Sphere,\
#                Mathlib.Geometry.Manifold.Diffeomorph,Mathlib.Analysis.Calculus.ContDiff.Defs] \
#       --json out.json
#
# The `--extra` modules define notations (`𝓡`, `∞`, `≃ₘ⟮…⟯`) and instances (the sphere as a
# `ChartedSpace`) that the identifier scan cannot see.
export PATH="$HOME/.elan/bin:$PATH"
FC=${OMA_FC:-/home/user/work/oma/.oma/formal-conjectures}
T="$(cd "$(dirname "$0")" && pwd)"
OUT=${OUT:-/tmp/adapter_stub_logs}
mkdir -p "$OUT"
cd "$FC" || exit 1
# stub name : import list
PAIRS="
MinimalWithStubEndpoint:minimal_min_imports.txt
MinimalWithStubEndpoint.smooth_for_three:minimal_min_imports.txt
MinimalWithStubEndpoint.smooth_implication:minimal_min_imports.txt
AdapterWithStubEndpoint.smooth_implication:adapter_min_imports.txt
AdapterWithStubEndpoint:adapter_min_imports.txt
AdapterWithStubEndpointFrenzymath:adapter_min_imports.txt
"
[ $# -gt 0 ] && PAIRS="$*"
for pair in $PAIRS; do
  b=${pair%%:*}
  imp="$T/${pair##*:}"
  f="$T/$b.lean"
  python3 - "$f" "$OUT/$b.min.lean" "$imp" <<'PYEOF'
import sys
src = open(sys.argv[1], encoding="utf-8").read()
mods = [l.strip() for l in open(sys.argv[3], encoding="utf-8") if l.strip()]
assert "import Mathlib\n" in src
open(sys.argv[2], "w", encoding="utf-8").write(
    src.replace("import Mathlib\n", "\n".join("import " + m for m in mods) + "\n", 1))
PYEOF
  s=$(date +%s)
  lake env lean "$OUT/$b.min.lean" > "$OUT/$b.log" 2>&1
  rc=$?
  echo "$b rc=$rc secs=$(( $(date +%s) - s )) errors=$(grep -c ': error' "$OUT/$b.log") sorry=$(grep -c 'declaration uses .sorry.' "$OUT/$b.log")"
done
echo BATCH_DONE
