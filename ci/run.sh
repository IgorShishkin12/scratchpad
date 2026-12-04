#!/usr/bin/env bash
set -uo pipefail
SHARD="${1:-0}"; TOTAL="${2:-1}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$ROOT/verdicts"
if [ "$SHARD" != "0" ]; then echo "skip shard $SHARD"; exit 0; fi
echo "===== BUILD DG oleans (shard $SHARD) ====="
date -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$ROOT"
rm -rf dg
git clone --quiet https://github.com/liao9yuan/differential-geometry-mathdb dg
git -C dg checkout --quiet 9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
git -C dg rev-parse HEAD
cat dg/lean-toolchain
cd dg
time lake exe cache get 2>&1 | tail -5
time lake build DifferentialGeometry.Topology.ThreeManifold.Poincare 2>&1 | tail -20
mkdir -p /tmp/pkg
find .lake/build/lib -name '*.olean' -print0 | tar --null --no-recursion -cf - -T - | tar -xf - -C /tmp/pkg
echo "oleans: $(find /tmp/pkg -name '*.olean' | wc -l)"
ls /tmp/pkg/DifferentialGeometry.olean 2>/dev/null || ls /tmp/pkg | head
tar --zstd -cf "$ROOT/verdicts/dg-oleans.tar.zst" -C /tmp/pkg .
sha256sum "$ROOT/verdicts/dg-oleans.tar.zst" | tee "$ROOT/verdicts/dg-oleans.sha256"
ls -lh "$ROOT/verdicts/dg-oleans.tar.zst"
echo "DONE" | tee "$ROOT/verdicts/SUMMARY-0.txt"
