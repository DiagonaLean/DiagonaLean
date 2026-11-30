#!/usr/bin/env bash
# Branches and worktrees, one per pull request (see "Branches and worktrees" in CONTRIBUTING.md).
#
#   scripts/git-flow.sh start <type>/<name>   new branch and worktree from origin/main
#   scripts/git-flow.sh finish <type>/<name>  after its PR is merged: remove worktree and branch
#   scripts/git-flow.sh health [--stale N]    report what needs attention; exit 1 if anything does
#
# Worktrees go under $DIAGONALEAN_WT, by default `DiagonaLean-wt/` next to the main checkout.
# `start` and `health` read pull requests with `gh` when it is installed and signed in. `health`
# skips local `archive/*` branches, which hold work kept for reference instead of in stashes.

set -uo pipefail

types='feat|fix|refactor|style|docs|test|chore|toolchain|perf|ci|build|revert'
# Physical paths (`pwd -P`), since git records worktree paths with symlinks resolved.
main_checkout=$(cd "$(git rev-parse --git-common-dir)/.." && pwd -P)
wt_root=$(mkdir -p "${DIAGONALEAN_WT:-$(dirname "$main_checkout")/DiagonaLean-wt}" &&
  cd "${DIAGONALEAN_WT:-$(dirname "$main_checkout")/DiagonaLean-wt}" && pwd -P)

usage() {
  sed -n '2,11p' "$0" | sed 's/^# \{0,1\}//'
  exit 2
}

have_gh() {
  command -v gh > /dev/null && gh auth status > /dev/null 2>&1
}

# The worktree that has branch $1 checked out, or nothing.
worktree_of() {
  git worktree list --porcelain |
    awk -v ref="refs/heads/$1" '/^worktree /{w=substr($0,10)} $0=="branch " ref{print w}'
}

cmd_start() {
  local branch="$1" dir
  [[ "$branch" =~ ^($types)/[a-z0-9][a-z0-9.-]*$ ]] ||
    { echo "branch must be <type>/<name> with type in $types and name in a-z0-9.-"; exit 2; }
  git fetch --prune --quiet origin || exit 1
  if git show-ref --quiet "refs/heads/$branch" ||
     git show-ref --quiet "refs/remotes/origin/$branch"; then
    echo "$branch exists already"; exit 1
  fi
  if have_gh; then
    echo "== open pull requests (check that none covers this work)"
    gh pr list --state open --limit 30
    echo "== recently merged pull requests"
    gh pr list --state merged --limit 10
  fi
  dir="$wt_root/$branch"
  git worktree add --quiet --no-track -b "$branch" "$dir" origin/main || exit 1
  echo "== $branch at $(git rev-parse --short origin/main), worktree $dir"
}

cmd_finish() {
  local branch="$1" state head dir remote kept
  # Run from the main checkout, since the worktree removed below may be the current directory.
  cd "$main_checkout" || exit 1
  have_gh || { echo "finish needs gh, signed in"; exit 1; }
  read -r state head < <(gh pr view "$branch" --json state,headRefOid \
    --jq '"\(.state) \(.headRefOid)"' 2>/dev/null)
  [ "${state:-}" = MERGED ] ||
    { echo "$branch: no merged pull request (state: ${state:-none})"; exit 1; }
  git cat-file -e "$head" 2>/dev/null || git fetch --quiet origin "$head"
  if git show-ref --quiet "refs/heads/$branch"; then
    git merge-base --is-ancestor "$branch" "$head" ||
      { echo "$branch has commits that are not in its merged pull request; keeping it"; exit 1; }
  fi
  remote=$(git ls-remote --heads origin "refs/heads/$branch" | cut -f1)
  if [ -n "$remote" ]; then
    git cat-file -e "$remote" 2>/dev/null || git fetch --quiet origin "$branch"
    git merge-base --is-ancestor "$remote" "$head" ||
      { echo "origin/$branch has commits that are not in its merged pull request; keeping it"
        exit 1; }
  fi
  dir=$(worktree_of "$branch")
  if [ -n "$dir" ]; then
    # `git worktree remove` deletes ignored files without asking; keep the worktree if it has
    # any besides build output (`.lake/`), such as local notes listed in .git/info/exclude.
    kept=$(git -C "$dir" status --porcelain --ignored | awk '$1=="!!" && $2 !~ /(^|\/)\.lake\/$/')
    if [ -n "$kept" ]; then
      echo "worktree $dir has ignored files that removing it would delete; keeping it:"
      echo "$kept" | sed 's/^!! /  /'
      exit 1
    fi
    git worktree remove "$dir" ||
      { echo "worktree $dir has changes or is the main checkout; keeping it"; exit 1; }
    rmdir "$(dirname "$dir")" 2>/dev/null
    echo "removed worktree $dir"
  fi
  git show-ref --quiet "refs/heads/$branch" && git branch --quiet -D "$branch" &&
    echo "deleted branch $branch"
  if [ -n "$remote" ]; then
    git push --quiet --force-with-lease="refs/heads/$branch:$remote" origin --delete "$branch" &&
      echo "deleted origin/$branch"
  fi
  git fetch --prune --quiet origin
}

cmd_health() {
  local stale=20 problems=0 prs line branch upstream behind ahead state dir
  if [ "${1:-}" = --stale ]; then
    [[ "${2:-}" =~ ^[0-9]+$ ]] || { echo "--stale needs a number of commits"; exit 2; }
    stale="$2"
  fi
  git fetch --prune --quiet origin || exit 1
  prs=$(mktemp)
  have_gh && gh pr list --state all --limit 300 --json headRefName,state,number \
    --jq '.[] | "\(.headRefName) \(.state) #\(.number)"' > "$prs"

  behind=$(git rev-list --count main..origin/main 2>/dev/null || echo 0)
  [ "$behind" -gt 0 ] && { echo "main: $behind commits behind origin/main"; problems=1; }

  while read -r branch upstream; do
    case "$branch" in main|archive/*) continue ;; esac
    state=$(awk -v b="$branch" '$1==b{print $2" "$3; exit}' "$prs")
    behind=$(git rev-list --count "$branch..origin/main")
    line=""
    case "$state" in
      MERGED*) line="pull request ${state#* } merged: run finish" ;;
      CLOSED*) line="pull request ${state#* } closed" ;;
    esac
    if [ -n "$upstream" ]; then
      if ahead=$(git rev-list --count "$upstream..$branch" 2>/dev/null); then
        [ "$ahead" != 0 ] && line="$line${line:+; }$ahead unpushed commits"
      else
        line="$line${line:+; }its upstream $upstream is gone"
      fi
    elif [ -z "$state" ]; then
      line="$line${line:+; }no upstream and no pull request"
    fi
    [ "$behind" -gt "$stale" ] && line="$line${line:+; }$behind commits behind origin/main"
    [ -n "$line" ] && { echo "$branch: $line"; problems=1; }
  done < <(git for-each-ref --format='%(refname:short) %(upstream:short)' refs/heads)

  while read -r dir; do
    [ "$dir" = "$main_checkout" ] && continue
    case "$dir" in
      "$wt_root"/*) ;;
      *) echo "worktree outside $wt_root: $dir"; problems=1 ;;
    esac
    if [ ! -d "$dir" ]; then
      echo "worktree missing on disk: $dir (git worktree prune)"; problems=1; continue
    fi
    if [ -n "$(git -C "$dir" status --porcelain)" ]; then
      echo "worktree with uncommitted changes: $dir"; problems=1
    fi
  done < <(git worktree list --porcelain | awk '/^worktree /{print substr($0,10)}')

  if [ -n "$(git -C "$main_checkout" status --porcelain)" ]; then
    echo "main checkout has uncommitted changes"; problems=1
  fi
  if [ -n "$(git stash list)" ]; then
    echo "stashes (commit or drop them):"; git stash list | sed 's/^/  /'; problems=1
  fi

  rm -f "$prs"
  [ "$problems" = 0 ] && echo "ok"
  return "$problems"
}

case "${1:-}" in
  start)  [ $# -eq 2 ] || usage; cmd_start "$2" ;;
  finish) [ $# -eq 2 ] || usage; cmd_finish "$2" ;;
  health) shift; cmd_health "$@" ;;
  *) usage ;;
esac
