#!/usr/bin/env bash
# The headline check must fail on a file that pins nothing, and report a known headline result,
# also when the file mentions only longer names that contain it.
set -uo pipefail
cd "$(dirname "$0")/.."
empty=$(mktemp)
trap 'rm -f "$empty"' EXIT
out=$(lake env lean --run scripts/CheckHeadlines.lean "$empty") &&
  { echo "the headline check accepted a file that pins nothing"; exit 1; }
grep -qF "DiagonaLean.MPCP.haltHard is not pinned" <<< "$out" ||
  { echo "not reported: DiagonaLean.MPCP.haltHard"; exit 1; }
# Longer names that contain the name do not pin it.
printf '%s\n' "@DiagonaLean.MPCP.haltHard' xDiagonaLean.MPCP.haltHard DiagonaLean.MPCP.haltHardX" \
  > "$empty"
out=$(lake env lean --run scripts/CheckHeadlines.lean "$empty")
grep -qF "DiagonaLean.MPCP.haltHard is not pinned" <<< "$out" ||
  { echo "a longer name pinned DiagonaLean.MPCP.haltHard"; exit 1; }
