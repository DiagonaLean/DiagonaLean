#!/usr/bin/env bash
# Builds the API documentation with doc-gen4 into docbuild/.lake/build/doc.
#
#   scripts/build-docs.sh                   plain doc-gen4 output
#   scripts/build-docs.sh --website-theme   also load the website's docs theme on every page
#                                           (used by .github/workflows/lean_action_ci.yml)
#
# Render the project modules and link dependency declarations to the hosted Mathlib and Cslib
# docs. Those sites track their default branches, so renamed upstream declarations can move.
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

# Build the executable and the root module whose compiled environment it will read.
lake build projectDocs +DiagonaLean
stage=$(mktemp -d .lake/build/project-docs.XXXXXXXX)
cleanup() {
  if [[ -d "$stage/previous" && ! -e .lake/build/doc ]]; then
    mv "$stage/previous" .lake/build/doc || return
  fi
  rm -rf "$stage"
}
trap cleanup EXIT
source_base="https://github.com/${GITHUB_REPOSITORY:-DiagonaLean/DiagonaLean}/blob/$(git rev-parse HEAD)"
lake env projectDocs "$stage" "$source_base"

# The hosted docs of each top-level module that DiagonaLean imports. Mathlib's site also
# documents Lean's own modules and Mathlib's dependencies.
mathlib_docs=https://leanprover-community.github.io/mathlib4_docs/
cslib_docs=https://api.cslib.io/docs/
external=(Cslib="$cslib_docs")
for root in Init Std Lean Lake Mathlib Batteries Aesop Qq ProofWidgets Plausible \
    LeanSearchClient ImportGraph; do
  external+=("$root=$mathlib_docs")
done
if $website_theme; then external+=(--website-theme); fi
python3 "$repo/scripts/prune-docs.py" "$stage/doc" --keep DiagonaLean "${external[@]}"

# Replace the previous site only after the new index and links pass validation. Rendering in
# a fresh directory also keeps removed modules out of doc-gen4's incremental search index.
if [[ -d .lake/build/doc ]]; then mv .lake/build/doc "$stage/previous"; fi
mv "$stage/doc" .lake/build/doc
