#!/usr/bin/env bash
set -uo pipefail
SHARD="${1:-0}"; TOTAL="${2:-1}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$ROOT/verdicts"
export OMA_FC="$ROOT/fc"
echo "### resources before trim"; df -h / | tail -1; free -m | sed -n 2p; du -sh "$ROOT/oma" "$ROOT/fc" 2>/dev/null
python3 "$ROOT/ci/trim.py" "$ROOT"
echo "### resources after trim"; df -h / | tail -1; du -sh "$ROOT/oma" 2>/dev/null
cd "$ROOT/oma" || exit 2
SUM="$ROOT/verdicts/SUMMARY-$SHARD.txt"; : > "$SUM"
shopt -s nullglob
i=0
for f in $(ls -S -r "$ROOT"/ci/proofs/*.lean); do
  if [ $((i % TOTAL)) -ne "$SHARD" ]; then i=$((i+1)); continue; fi
  i=$((i+1))
  b="$(basename "$f")"; sz=$(stat -c%s "$f")
  echo "===== CHECK $b size=$sz $(date -u) ====="
  df -h / | tail -1; free -m | sed -n 2p
  cp -f "$f" "proofs/$b"
  bash tools/check.sh "proofs/$b" "$ROOT/verdicts/$b.json" > "$ROOT/verdicts/$b.log" 2>&1
  rc=$?
  tail -20 "$ROOT/verdicts/$b.log"
  python3 - "$ROOT/verdicts/$b.json" "$b" "$rc" <<'PY' | tee -a "$SUM"
import json,sys
p,b,rc=sys.argv[1],sys.argv[2],sys.argv[3]
try:
    d=json.load(open(p))
    print("VERDICT\t%s\t%s\trc=%s\t%s" % (d.get("verdict"), b, rc, (d.get("reason") or "")[:500]))
except Exception as e:
    print("VERDICT\tNOVERDICT\t%s\trc=%s\t%s" % (b, rc, e))
PY
done
echo "### resources after checks"; df -h / | tail -1; free -m | sed -n 2p
echo "===== SUMMARY ====="; cat "$SUM"
