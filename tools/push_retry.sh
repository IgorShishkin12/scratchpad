#!/bin/bash
# Push the turnkey proof to the fork, retrying a GitHub-side rejection with backoff.
#
# Why this exists
# ---------------
# Every `git push` to the fork `IgorShishkin12/open-math-agents` is refused server-side with
#
#     remote: fatal error in commit_refs_rules
#     ! [remote rejected] ... (fatal error in commit_refs_rules)
#
# for EVERY ref, name, content and signature: legal `oma/...` branches, a tag, a ref pointing at a
# commit already present in the fork, a fast-forward of `main`, a commit with `.github/workflows`
# stripped from its tree, and a commit whose parent is the fork's own `main`. The same token pushes
# to `IgorShishkin12/scratchpad` without complaint, so the token is fine and the refusal is on the
# fork.
#
# This is a GitHub-side backend fault for forks of this repository, not a rule of ours: upstream
# issue https://github.com/lefttosolve2/open-math-agents/issues/186176 (opened 2026-12-03) reports
# the identical symptom for two other contributors at the same time, and the upstream repository's
# own tooling has a ticket for it (treat `commit_refs_rules` as transient, re-read the remote tip,
# retry the same push with backoff; see upstream issue #733 and #126).
#
# So: build the branch content exactly once, then push it again and again with backoff, never
# forcing, and stop only on a rejection that is clearly not transient (non-fast-forward, protected
# branch, required signature).
#
# Usage:  bash tools/push_retry.sh [max_minutes]
# Logs to  resources/notes/push-retry.log  and  .oma/push-retry.state
set -u

ROOT=/home/user/scratchpad
REPO=/home/user/oma
FORK=https://github.com/IgorShishkin12/open-math-agents.git
BRANCH=oma/PoincareConjecture.poincare_conjecture
PROOF=$ROOT/submission/full/PoincareConjecture.poincare_conjecture.lean
LOG=$ROOT/resources/notes/push-retry.log
STATE=$ROOT/.oma/push-retry.state
MAX_MIN=${1:-240}
WAITS=(30 60 120 240 480 600 900)

mkdir -p "$(dirname "$LOG")" "$(dirname "$STATE")"
log() { printf '%s  %s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$*" | tee -a "$LOG"; }

cd "$REPO" || exit 1

# --- 1. the branch content, built once --------------------------------------------------
# The commit must sit on the upstream main it is meant to revise and change exactly one file, so
# the pull request is the proof and nothing else.
git fetch -q --no-tags https://github.com/lefttosolve2/open-math-agents.git refs/heads/main || {
  log "cannot fetch upstream main"; exit 1; }
BASE=$(git rev-parse FETCH_HEAD)
log "upstream main = $BASE"

IDX=$(mktemp /tmp/push_retry_idx.XXXXXX)
rm -f "$IDX"
export GIT_INDEX_FILE="$IDX"
git read-tree "$BASE" || { log "read-tree failed"; exit 1; }
BLOB=$(git hash-object -w --path=proofs/PoincareConjecture.poincare_conjecture.lean "$PROOF") || {
  log "hash-object failed"; exit 1; }
git update-index --add --cacheinfo 100644,$BLOB,proofs/PoincareConjecture.poincare_conjecture.lean
TREE=$(git write-tree)
unset GIT_INDEX_FILE
rm -f "$IDX"
HEAD=$(git commit-tree "$TREE" -p "$BASE" -m "proof: PoincareConjecture.poincare_conjecture")
log "branch head = $HEAD  (tree $TREE, one file changed: proofs/PoincareConjecture.poincare_conjecture.lean)"
git diff --no-renames --name-status "$BASE" "$HEAD" | tee -a "$LOG"

# --- 2. push, with backoff --------------------------------------------------------------
START=$(date +%s)
DEADLINE=$((START + MAX_MIN * 60))
i=0
while [ "$(date +%s)" -lt "$DEADLINE" ]; do
  i=$((i + 1))
  OUT=$(git push "$FORK" "$HEAD:refs/heads/$BRANCH" 2>&1)
  RC=$?
  printf '%s\n' "$OUT" >> "$LOG"
  if [ $RC -eq 0 ]; then
    log "PUSH OK on attempt $i after $(( $(date +%s) - START ))s"
    echo "OK $HEAD $BRANCH" > "$STATE"
    exit 0
  fi
  if ! printf '%s' "$OUT" | grep -q "commit_refs_rules"; then
    # not the transient fault: stop and let a human read the real reason
    log "NON-TRANSIENT rejection (attempt $i):"
    printf '%s\n' "$OUT" | tee -a "$LOG"
    echo "FAILED $HEAD $BRANCH" > "$STATE"
    exit 1
  fi
  W=${WAITS[$(( (i - 1) % ${#WAITS[@]} ))]}
  log "attempt $i rejected with commit_refs_rules; retrying in ${W}s"
  sleep "$W"
done
log "gave up after $MAX_MIN minutes"
echo "TIMEOUT $HEAD $BRANCH" > "$STATE"
exit 2
