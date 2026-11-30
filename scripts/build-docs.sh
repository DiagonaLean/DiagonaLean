#!/usr/bin/env bash
# Builds the API documentation with doc-gen4 into docbuild/.lake/build/doc.
#
#   scripts/build-docs.sh                   plain doc-gen4 output
#   scripts/build-docs.sh --website-theme   also load the website's docs theme on every page
#                                           (used by .github/workflows/docs.yml)
#
# doc-gen4 documents everything the library imports. Only DiagonaLean's own pages are kept: the
# pages of every dependency are removed again, and links into them go to the docs that Mathlib and
# Cslib host (scripts/prune-docs.py). Those sites document the current `master` of Mathlib and
# `main` of Cslib, so a link to a declaration that was renamed since our pinned commit can miss.
#
# Serve the result over http (the pages do not work from file://), e.g.
#   (cd docbuild/.lake/build/doc && python3 -m http.server)
set -euo pipefail

website_theme=false
case "${1:-}" in
  "") ;;
  --website-theme) website_theme=true ;;
  *) echo "usage: $0 [--website-theme]" >&2; exit 2 ;;
esac

repo="$(cd "$(dirname "$0")/.." && pwd)"
cd "$repo/docbuild"

# doc-gen4 reads its bibliography from docs/references.bib of the build project. This is what
# resolves the `[text][Key]` citations in our docstrings and creates the references page.
mkdir -p docs
cp ../bibliography.bib docs/references.bib

# Pin doc-gen4 and its dependencies the first time. Commit the resulting docbuild/lake-manifest.json
# so later builds are reproducible; re-run `lake update doc-gen4` there when bumping `rev`.
if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4
fi

# docbuild shares ../.lake/packages with the main package, so it must resolve every common
# dependency to exactly the revision pinned in ../lake-manifest.json. Otherwise Lake would
# re-checkout it there and rebuild Mathlib. Fail early instead (fix: `lake update DiagonaLean`).
python3 - <<'PY'
import json, os, sys
if not os.path.exists("../lake-manifest.json"):
    sys.exit(0)
pins = lambda f: {p["name"]: p["rev"] for p in json.load(open(f))["packages"] if "rev" in p}
main, docs = pins("../lake-manifest.json"), pins("lake-manifest.json")
bad = sorted(n for n in docs if n in main and docs[n] != main[n])
if bad:
    sys.exit("docbuild/lake-manifest.json disagrees with ../lake-manifest.json on: " + ", ".join(bad))
PY

lake build DiagonaLean:docs

# The hosted docs of each top-level module that DiagonaLean imports. Mathlib's site also
# documents Lean's own modules and Mathlib's dependencies.
mathlib_docs=https://leanprover-community.github.io/mathlib4_docs/
cslib_docs=https://api.cslib.io/docs/
external=(Cslib="$cslib_docs")
for root in Init Std Lean Lake Mathlib Batteries Aesop Qq ProofWidgets Plausible \
    LeanSearchClient ImportGraph; do
  external+=("$root=$mathlib_docs")
done
python3 "$repo/scripts/prune-docs.py" .lake/build/doc --keep DiagonaLean "${external[@]}"

if $website_theme; then
  # The website (diagonalean.vercel.app) serves these pages under /docs/ and provides
  # /docs-theme/docs.css and /docs-theme/docs.js, which restyle them to match the site.
  # Tags are added just before </head>; pages that already have them are skipped.
  tags='<link rel="stylesheet" href="/docs-theme/docs.css"><script src="/docs-theme/docs.js"></script>'
  grep -rLZ --include='*.html' 'docs-theme/docs.js' .lake/build/doc \
    | xargs -0 -r -n 200 sed -i "s#</head>#${tags}</head>#"
fi
