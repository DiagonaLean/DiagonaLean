#!/usr/bin/env bash
# The repository settings, kept in the repository so that a change to them is reviewed.
#
#   scripts/repo-settings.sh check   # report where GitHub differs from the files (read-only)
#   scripts/repo-settings.sh apply   # make GitHub match the files (needs admin)
#
# The ruleset on the default branch is `.github/rulesets/main.json`: pull requests only, squash
# merge only, one approving review, the checks `build` and `pr-title` passing on a branch that is
# up to date with main, and no force push or deletion. The repository deletes the head branch of a
# merged pull request (`delete_branch_on_merge`), and GitHub Pages is built by GitHub Actions
# (`.github/workflows/docs.yml`). Needs `gh` and `jq`.
#
# Run `apply` only once the workflows of the required checks are on main (`build` from
# lean_action_ci.yml, `pr-title` from pr_title.yml): a required check that never reports blocks
# every pull request.
set -euo pipefail
cd "$(dirname "$0")/.."

repo=$(gh repo view --json nameWithOwner --jq .nameWithOwner)
file=.github/rulesets/main.json
name=$(jq -r .name "$file")
id=$(gh api --paginate "repos/$repo/rulesets" --jq ".[] | select(.name == \"$name\") | .id")
[ -n "$id" ] || { echo "no ruleset named $name in $repo"; exit 1; }

# The fields of a ruleset that the file states, in a canonical order.
# A GET without admin rights omits `bypass_actors`; it counts as empty.
fields='{name, target, enforcement, conditions, bypass_actors: (.bypass_actors // []),
  rules: (.rules | sort_by(.type))}'

case "${1-}" in
  check)
    status=0
    live=$(gh api "repos/$repo/rulesets/$id" | jq -S "$fields")
    want=$(jq -S "$fields" "$file")
    if [ "$live" != "$want" ]; then
      echo "ruleset $name differs from $file:"
      diff <(echo "$want") <(echo "$live") || true
      status=1
    fi
    delete=$(gh api "repos/$repo" --jq .delete_branch_on_merge)
    if [ "$delete" != true ]; then
      echo "delete_branch_on_merge is $delete, should be true"
      status=1
    fi
    pages=$(gh api "repos/$repo/pages" --jq .build_type 2>/dev/null) || pages=none
    if [ "$pages" != workflow ]; then
      echo "GitHub Pages is built by '$pages', should be 'workflow'"
      status=1
    fi
    [ "$status" = 0 ] && echo "repo settings: GitHub matches the files"
    exit "$status"
    ;;
  apply)
    gh api -X PUT "repos/$repo/rulesets/$id" --input "$file" > /dev/null
    gh api -X PATCH "repos/$repo" -F delete_branch_on_merge=true > /dev/null
    if gh api "repos/$repo/pages" > /dev/null 2>&1; then
      gh api -X PUT "repos/$repo/pages" -f build_type=workflow > /dev/null
    else
      gh api -X POST "repos/$repo/pages" -f build_type=workflow > /dev/null
    fi
    echo "repo settings: applied $file, delete_branch_on_merge and GitHub Pages to $repo"
    ;;
  *)
    echo "usage: scripts/repo-settings.sh check|apply"; exit 2 ;;
esac
