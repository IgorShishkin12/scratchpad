#!/usr/bin/env bash
set -uo pipefail
SHARD="${1:-0}"; TOTAL="${2:-1}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$ROOT/verdicts"
export OMA_FC="$ROOT/fc"
cd "$ROOT/oma" || exit 2
SUM="$ROOT/verdicts/SUMMARY-$SHARD.txt"; : > "$SUM"
i=0
shopt -s nullglob
for f in "$ROOT"/ci/proofs/*.lean; do
  if [ $((i % TOTAL)) -ne "$SHARD" ]; then i=$((i+1)); continue; fi
  i=$((i+1))
  b="$(basename "$f")"
  cp -f "$f" "proofs/$b"
  echo "===== CHECK $b (shard $SHARD) ====="
  date -u
  bash tools/check.sh "proofs/$b" "$ROOT/verdicts/$b.json" > "$ROOT/verdicts/$b.log" 2>&1
  rc=$?
  tail -25 "$ROOT/verdicts/$b.log"
  python3 - "$ROOT/verdicts/$b.json" "$b" "$rc" <<'PY' >> "$SUM" 2>&1
import json,sys
p,b,rc=sys.argv[1],sys.argv[2],sys.argv[3]
try:
    d=json.load(open(p))
    print("%s\t%s\trc=%s\t%s\t%s" % (d.get("verdict"), b, rc, (d.get("reason") or "")[:300], (d.get("log") or "")[-300:].replace("\n"," | ")))
except Exception as e:
    print("NOVERDICT\t%s\trc=%s\t%s" % (b, rc, e))
PY
done
echo "===== SUMMARY shard $SHARD ====="; cat "$SUM"
