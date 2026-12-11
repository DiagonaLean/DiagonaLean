#!/usr/bin/env bash
# Checks that the pull request title given as the first argument follows the commit format of
# CONTRIBUTING.md, `<type>(<scope>): <short description>`, since the squash merge makes the title
# the commit message on main. The scope is optional, and the description has no trailing period.
set -uo pipefail
title=${1-}
types='init|feat|fix|refactor|style|docs|test|chore|toolchain|perf|ci|build|revert'
pattern="^($types)(\\([^()]+\\))?: [^ ].*[^. ]\$"
if [[ "$title" =~ $pattern ]]; then
  echo "pr title: ok"
  exit 0
fi
echo "pr title: \"$title\" does not match \`<type>(<scope>): <short description>\`"
echo "  with <type> one of ${types//|/, } and no trailing period (CONTRIBUTING.md)"
exit 1
