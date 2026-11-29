#!/usr/bin/env bash
# The pull request title check accepts the titles of the commit format and rejects the others.
set -uo pipefail
cd "$(dirname "$0")/.."
for good in \
    "feat(SKIConv): add the reduction from halting" \
    "feat(Foundations.Computability + Degrees): add re_results" \
    "feat(Foundations.Computability): MachineDecidable is ComputablePred" \
    "build: run Mathlib's standard linters"; do
  scripts/check-pr-title.sh "$good" > /dev/null || { echo "rejected: $good"; exit 1; }
done
for bad in \
    "" \
    "Add the reduction from halting" \
    "feature(SKIConv): add the reduction" \
    "feat(SKIConv) add the reduction" \
    "feat(): add the reduction" \
    "feat(SKIConv):  add the reduction" \
    "feat(SKIConv): add the reduction." \
    "feat(SKIConv): add the reduction "; do
  scripts/check-pr-title.sh "$bad" > /dev/null && { echo "accepted: \"$bad\""; exit 1; }
done
echo "pr title test: ok"
