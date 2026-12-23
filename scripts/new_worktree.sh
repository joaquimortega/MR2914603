#!/usr/bin/env bash
# Create a git worktree for a task, sharing the prebuilt Mathlib packages and seeding the build
# directory with a copy of the main build.
# Usage: scripts/new_worktree.sh <name> [base-ref] [branch-prefix]
#   creates ../wt-MR2914603/<name> on branch <branch-prefix>/<name> (default prefix: impl)
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
name="$1"; base="${2:-HEAD}"; prefix="${3:-impl}"
wt="$(dirname "$root")/wt-MR2914603/$name"
mkdir -p "$(dirname "$root")/wt-MR2914603"
git -C "$root" worktree add -q -b "$prefix/$name" "$wt" "$base"
mkdir -p "$wt/.lake"
(cd "$wt" && scripts/setup_packages.sh v0.3.0 >/dev/null)
if [ -d "$root/.lake/build" ]; then cp -r "$root/.lake/build" "$wt/.lake/build"; fi
# literature/ is gitignored: link it so agents can read the paper.
ln -s "$root/literature" "$wt/literature"
echo "$wt"
