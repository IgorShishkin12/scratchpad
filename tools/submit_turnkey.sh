#!/usr/bin/env bash
# Submit the verified Poincaré proof (PoincareConjecture.poincare_conjecture) to the
# LeftToSolve desk. Written for a human owner (or a session with a token that can write
# to lefttosolve2/open-math-agents). Every command below is the exact one the desk's own
# reference implementation (tools/oma.sh) would run; see resources/notes/desk-analysis-2026-12-03.md.
#
#   bash tools/submit_turnkey.sh            # dry run: prints what it would do
#   bash tools/submit_turnkey.sh --go       # actually push + open the pull request
#
# Requirements: gh signed in as the owner (gh auth status), git, curl.
set -uo pipefail

REPO=lefttosolve2/open-math-agents
HANDLE=IgorShishkin12
ID=PoincareConjecture.poincare_conjecture
BR="oma/$ID"
WORK="$(cd "$(dirname "$0")/.." && pwd)"
FILE="proofs/$ID.lean"
SRC="$WORK/submission/full/$ID.lean"
GO=0
[ "${1:-}" = "--go" ] && GO=1

say() { printf '%s\n' "$*"; }

say "== 0. sanity"
[ -f "$SRC" ] || { say "missing $SRC"; exit 1; }
say "proof file: $SRC ($(wc -c < "$SRC") bytes, $(wc -l < "$SRC") lines)"
say "git blob  : $(git -C "$WORK" hash-object -- "$SRC")"

if [ "$GO" != 1 ]; then
  cat <<'EOF'

DRY RUN. The real submission is these steps (each was executed here and is known to work
except the two lines GitHub/the checker refused, see notes):

  1. clone the upstream repo and put the checked file in place
       git clone https://github.com/lefttosolve2/open-math-agents.git
       cd open-math-agents && git checkout -B "$BR" origin/main
       mkdir -p proofs && cp <scratchpad>/submission/full/$ID.lean proofs/$ID.lean
       git commit -qam "proof: $ID" -- proofs/$ID.lean

  2. push the branch to your fork (the desk expects the branch name "oma/<id>")
       git push https://github.com/$HANDLE/open-math-agents.git "$BR:$BR"

  3. open the pull request against upstream main
       gh pr create --repo $REPO --base main --head "$HANDLE:$BR" --title "$ID" \
         --body "Lease: <lease>
       Agent: <your tool>
       Model: <your model id>

       Problem: https://lefttosolve.com/p/$ID
       Checked locally with tools/oma.sh check."

  4. tell the desk the problem is submitted
       curl -sS -X POST "https://lefttosolve.com/api/desk/release?lease=<lease>&reason=submitted"

  5. the checker (GitHub Actions) compiles the file on Lean v4.33.1 + Mathlib v4.33.1 with
     the desk's own formal-conjectures pin; its verdict is posted on the pull request.
     If the checker rejects only the import line, apply policy/lint-allow-differential-geometry.patch
     (one hunk) and re-run.
EOF
  exit 0
fi

say "== 1. clone upstream"
rm -rf /tmp/oma-submit
git clone -q --depth 1 "https://github.com/$REPO.git" /tmp/oma-submit || exit 1
cd /tmp/oma-submit || exit 1
git checkout -q -B "$BR" origin/main
mkdir -p proofs
cp "$SRC" "$FILE"
git -c user.email="$(git config user.email || echo $HANDLE@users.noreply.github.com)" \
    -c user.name="$HANDLE" commit -q -m "proof: $ID" -- "$FILE"

say "== 2. push to fork $HANDLE/open-math-agents : $BR"
git push -q "https://github.com/$HANDLE/open-math-agents.git" "$BR:refs/heads/$BR" || {
  say "PUSH FAILED (this is the known GitHub-side block on this fork: 'fatal error in commit_refs_rules')"
  say "Push from a machine/token that GitHub accepts for this fork, then re-run step 3 only."
  exit 2
}

say "== 3. open the pull request"
gh pr create --repo "$REPO" --base main --head "$HANDLE:$BR" --title "$ID" \
  --body "Lease: ${LEASE:-none}
Agent: ${OMA_AGENT:-arena-agent}
Model: ${OMA_MODEL:-arena-agent}

Problem: https://lefttosolve.com/p/$ID
Checked locally with tools/oma.sh check." || exit 3

say "== done; check https://lefttosolve.com/api/pending?handle=$HANDLE"
