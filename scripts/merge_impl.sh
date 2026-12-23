#!/usr/bin/env bash
# Squash-merge a task branch into main after checks.
# Usage: scripts/merge_impl.sh <task-name> "<commit message>" [branch-prefix]
#   (branch <prefix>/<task-name>, worktree ../wt-MR2914603/<task-name>; default prefix: impl)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
t="$1"; msg="$2"; prefix="${3:-impl}"
# One merge at a time; refuse to start on a tree with uncommitted changes.
exec 9>/tmp/MR2914603-merge.lock; flock 9
[ -z "$(git status --porcelain)" ] || { echo "REFUSED: uncommitted changes in main"; exit 1; }
echo "== files changed:"; git diff --stat main...$prefix/$t | tail -n +1
if git diff --name-only main...$prefix/$t | grep -qE '^(literature|fixed)'; then
  echo "REFUSED: branch touches literature/ or fixed/"; exit 1; fi
git merge -q --squash $prefix/$t || { echo "CONFLICT: resolve by hand"; git status --short; exit 1; }
git commit -q -m "$msg

Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>"
[ -f literature/arXiv-1008.3201v1.tex ] || { echo "LITERATURE MISSING"; exit 1; }
log=$(mktemp); scripts/lbuild FockTraces >"$log" 2>&1 || true
grep -v "declaration uses .sorry." "$log" | grep -iE "warning|error" | head -5 || true
tail -1 "$log"
grep -q "^Build completed successfully" "$log" || { echo "BUILD FAILED after the merge, log: $log"; exit 1; }
rm -f "$log"
if git rev-parse -q --verify proved >/dev/null; then python3 scripts/check_statements.py proved . | grep -vE '^  (old|new):' || true; fi
python3 scripts/check_binders.py FockTraces | tail -1
git worktree remove --force ../wt-MR2914603/$t && git branch -D $prefix/$t >/dev/null
echo "remaining sorries: $(grep -rw --include=*.lean -c sorry FockTraces | awk -F: '{s+=$2} END {print s}')"
