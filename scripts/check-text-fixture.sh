#!/usr/bin/env bash
# The text check must fail on `scripts/text-fixture` and report each of its broken links and
# citations, and nothing on its valid lines.
set -uo pipefail
cd "$(dirname "$0")/.."
out=$(lake env lean --run scripts/CheckText.lean scripts/text-fixture) &&
  { echo "the text check accepted the fixture"; exit 1; }
for expected in \
    "README.md:25: broken link \`missing.md\`: no file missing.md" \
    "README.md:25: broken link \`Doc.md#no-such-heading\`: no heading with anchor" \
    "README.md:25: broken link \`Doc.md#halt-ₘ-x\`: no heading with anchor" \
    "README.md:25: citation \`Unknown1999\` is not in bibliography.bib" \
    "Citations.lean:8: citation \`Unknown2001\` is not in bibliography.bib" \
    "Citations.lean:10: citation \`Nested2002\` is not in bibliography.bib" \
    "README.md:27: broken link \`after-fence.md\`: no file after-fence.md" \
    "Citations.lean:21: citation \`After2003\` is not in bibliography.bib"; do
  grep -qF "$expected" <<< "$out" || { echo "not reported: $expected"; echo "$out"; exit 1; }
done
if [ "$(grep -c ': broken link\|: citation' <<< "$out")" != 8 ]; then
  echo "reported more than the eight expected errors:"; echo "$out"; exit 1
fi
