#!/usr/bin/env bash
# The layering check must fail on `scripts/layering-fixture` and report the hidden dependency.
set -uo pipefail
cd "$(dirname "$0")/.."
out=$(lake env lean --run scripts/CheckLayering.lean scripts/layering-fixture) &&
  { echo "the layering check accepted the fixture"; exit 1; }
grep -qF 'DiagonaLean.Synthetic.Tactic -> DiagonaLean.Correspondence.PCP.Basic' <<< "$out" ||
  { echo "not reported: DiagonaLean.Synthetic.Tactic -> DiagonaLean.Correspondence.PCP.Basic"; exit 1; }
