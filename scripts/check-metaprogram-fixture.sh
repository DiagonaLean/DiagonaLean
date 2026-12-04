#!/usr/bin/env bash
# The metaprogram check must fail on `scripts/metaprogram-fixture` and report each forbidden word.
set -uo pipefail
cd "$(dirname "$0")/.."
out=$(lake env lean --run scripts/CheckMetaprograms.lean scripts/metaprogram-fixture) &&
  { echo "the metaprogram check accepted the fixture"; exit 1; }
for word in run_cmd addDecl modifyEnv declMapExt debug. macro_rules elab_rules @[macro] \
    term_elab priority elab run_tac @[init]; do
  grep -qF "\`$word\`" <<< "$out" || { echo "not reported: $word"; exit 1; }
done
grep -qF "\`elab\` defines an elaborator outside the tactic category" <<< "$out" ||
  { echo "not reported: elab : term"; exit 1; }
