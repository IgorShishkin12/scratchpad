#!/usr/bin/env bash
OLD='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'
R="$1"; OUT="$2"
rm -rf "$OUT"; mkdir -p "$OUT"
curl -sS --max-time 60 -H "Authorization: Bearer $OLD" "https://api.github.com/repos/IgorShishkin12/scratchpad/actions/runs/$R/artifacts?per_page=20" -o "$OUT/a.json"
for A in $(python3 -c "import json;d=json.load(open('$OUT/a.json'));print(' '.join(str(a['id']) for a in d.get('artifacts',[])))"); do
  curl -sSL --max-time 240 -H "Authorization: Bearer $OLD" "https://api.github.com/repos/IgorShishkin12/scratchpad/actions/artifacts/$A/zip" -o "$OUT/$A.zip"
  mkdir -p "$OUT/$A" && (cd "$OUT/$A" && unzip -oq "../$A.zip" 2>/dev/null)
done
cat "$OUT"/*/SUMMARY*.txt 2>/dev/null | sort -u > "$OUT/all.txt"
echo "run $R: $(wc -l < $OUT/all.txt) verdicts"
awk -F'\t' '{print $2}' "$OUT/all.txt" | sort | uniq -c
