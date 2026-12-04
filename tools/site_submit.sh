#!/usr/bin/env bash
# Submit the verified Poincaré proof through the LeftToSolve site's own receipt endpoint
# (POST https://lefttosolve.com/api/submit), which does NOT need write access to
# lefttosolve2/open-math-agents and does NOT need a branch on a fork.
#
# The site verifies the manifest signature against the SSH keys published on
# https://github.com/<handle>.keys (read within the last 10 minutes), so this must be run
# by the owner on a machine that holds the private half of one of those keys
# (ssh-keygen -Y sign -f <key> -n lefttosolve-submit manifest).
#
#   bash tools/site_submit.sh                       # dry run: build + sign + show the body
#   bash tools/site_submit.sh --go                  # actually POST it
#
# Mode note: GET /api/submit reports the site-wide mode. In "shadow" the files are checked
# at the door, stored and receipted, but nothing lands on main and nothing is credited
# (the desk still wants a pull request). In "live" the receipted files are queued by the
# site's own batch job, checked like a pull request's file and landed on main with credit
# - no pull request needed at all. Check the mode before and after.
set -uo pipefail

SITE=https://lefttosolve.com
HANDLE="${HANDLE:-IgorShishkin12}"
ID=PoincareConjecture.poincare_conjecture
WORK="$(cd "$(dirname "$0")/.." && pwd)"
SRC="${SRC:-$WORK/submission/full/$ID.lean}"
KEY="${OMA_SSH_KEY:-$HOME/.ssh/id_ed25519}"
GO=0
[ "${1:-}" = "--go" ] && GO=1

say() { printf '%s\n' "$*"; }
command -v ssh-keygen >/dev/null || { say "ssh-keygen not found"; exit 1; }
[ -r "$KEY" ] || { say "no signing key at $KEY (set OMA_SSH_KEY to a key on https://github.com/$HANDLE.keys)"; exit 1; }
[ -f "$SRC" ] || { say "missing proof file $SRC"; exit 1; }

d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
mkdir -p "$d/proofs"
cp "$SRC" "$d/proofs/$ID.lean"

say "== site mode now"
curl -sS "$SITE/api/submit" | python3 -c 'import json,sys; d=json.load(sys.stdin); print("mode:", d.get("mode")); print("limits:", json.dumps(d.get("limits")))'

python3 - "$d" "$HANDLE" "$ID" <<'PY'
import datetime, hashlib, json, re, secrets, sys
d, owner, tid = sys.argv[1:4]
clean = lambda t: re.sub(r"[^\x20-\x7e]", "", t)[:100] or "unknown"
path = "proofs/%s.lean" % tid
data = open(d + "/proofs/%s.lean" % tid, "rb").read()
blob = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
lines = ["lefttosolve submission v1", "handle " + owner,
         "agent " + clean("arena-agent"), "model " + clean("arena-agent"),
         "time " + datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
         "nonce " + secrets.token_hex(16),
         "consent I publish these files under the Apache License 2.0, as when opening a pull request to lefttosolve2/open-math-agents (consent v1)",
         "file %s %s %s" % (path, blob, hashlib.sha256(data).hexdigest())]
open(d + "/manifest", "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
json.dump({path: data.decode("utf-8")}, open(d + "/files.json", "w"), ensure_ascii=False)
print("path:", path, "blob:", blob, "bytes:", len(data))
PY

ssh-keygen -Y sign -q -f "$KEY" -n lefttosolve-submit "$d/manifest" >/dev/null 2>&1 </dev/null || {
  say "ssh-keygen could not sign with $KEY"; exit 1; }
python3 - "$d" <<'PY'
import json, sys
d = sys.argv[1]
json.dump({"manifest": open(d + "/manifest", encoding="utf-8").read(),
           "signature": open(d + "/manifest.sig", encoding="utf-8").read(),
           "files": json.load(open(d + "/files.json", encoding="utf-8"))},
          open(d + "/body.json", "w", encoding="utf-8"), ensure_ascii=False)
PY
say "body bytes: $(wc -c < "$d/body.json")"

if [ "$GO" != 1 ]; then
  say "DRY RUN. Run again with --go to POST to $SITE/api/submit."
  exit 0
fi

code=$(curl -sS -m 120 -o "$d/out.json" -w '%{http_code}' -H 'Content-Type: application/json' \
        --data-binary @"$d/body.json" "$SITE/api/submit")
say "HTTP $code"
head -c 800 "$d/out.json"; echo
say "receipt status: $SITE/api/submissions/<id>  (also $SITE/r/<seq>)"
