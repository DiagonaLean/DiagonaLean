#!/usr/bin/env bash
# The layout check must fail on `scripts/layout-fixture` and report each of its errors, and no
# error in its well-formed problem folder `Good/`.
set -uo pipefail
cd "$(dirname "$0")/.."
out=$(lake env lean --run scripts/CheckLayout.lean scripts/layout-fixture) &&
  { echo "the layout check accepted the fixture"; exit 1; }
for expected in \
    "DiagonaLean.Orphan is not imported by DiagonaLean.lean" \
    "test/Unlisted.lean is not a root of DiagonaLeanTest" \
    "test/Commented.lean is not a root of DiagonaLeanTest" \
    "test/Sub/Nested.lean: files go directly in test/" \
    "DiagonaLean/Machines/Bad/Basic.lean: does not start with the license header" \
    "DiagonaLean/Machines/Bad/Basic.lean: has no module docstring starting with a title" \
    "DiagonaLean/Machines/Bad: has no Undecidable.lean" \
    "DiagonaLean/Machines/Bad: has no README.md" \
    "DiagonaLean/Machines/Bad/Reductions: has no README.md" \
    "DiagonaLean/Machines/Bad/Reductions/Helper.lean: not a reduction file" \
    "DiagonaLean/Machines/NoBasic: has no Basic.lean" \
    "DiagonaLean/NotACategory: not a category"; do
  grep -qF "$expected" <<< "$out" || { echo "not reported: $expected"; exit 1; }
done
if grep -q "Good\|test/Listed.lean" <<< "$out"; then
  echo "reported the well-formed folder Good/ or the listed test:"; echo "$out"; exit 1
fi
