#!/usr/bin/env bash
# The headline check must fail on a file that pins nothing, and report a known headline result,
# also when the file mentions it only outside a pin, or mentions longer names that contain it.
set -uo pipefail
cd "$(dirname "$0")/.."
empty=$(mktemp)
trap 'rm -f "$empty"' EXIT
out=$(lake env lean --run scripts/CheckHeadlines.lean "$empty") &&
  { echo "the headline check accepted a file that pins nothing"; exit 1; }
grep -qF "DiagonaLean.MPCP.haltHard is not pinned" <<< "$out" ||
  { echo "not reported: DiagonaLean.MPCP.haltHard"; exit 1; }
# A comment, a `#check`, an `example` with a longer proof, and longer names that contain the name
# do not pin it.
cat > "$empty" <<'END'
-- DiagonaLean.MPCP.haltHard
#check @DiagonaLean.MPCP.haltHard
example : True := by have := @DiagonaLean.MPCP.haltHard; trivial
example : True := @DiagonaLean.MPCP.haltHard'
example : True := @DiagonaLean.MPCP.haltHardX
END
out=$(lake env lean --run scripts/CheckHeadlines.lean "$empty")
grep -qF "DiagonaLean.MPCP.haltHard is not pinned" <<< "$out" ||
  { echo "a mention that is not a pin pinned DiagonaLean.MPCP.haltHard"; exit 1; }
if grep -qF "does not parse" <<< "$out"; then
  echo "the fixture does not parse: $out"; exit 1
fi
