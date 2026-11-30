#!/usr/bin/env bash
# The kernel check must reject `scripts/kernel-fixture`, a theorem of `False` that the kernel never
# checked. The fixture is compiled into a temporary directory, which goes first on the search path.
set -uo pipefail
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
fixture=scripts/kernel-fixture
mkdir -p "$build/DiagonaLean"
out=$(lake env sh -c "
  export LEAN_PATH=\"$build:\$LEAN_PATH\"
  lean -o '$build/DiagonaLean/Unchecked.olean' '$fixture/DiagonaLean/Unchecked.lean' &&
    lean -o '$build/DiagonaLean.olean' '$fixture/DiagonaLean.lean' &&
    lean --run scripts/CheckKernel.lean '$fixture'" 2>&1) &&
  { echo "the kernel check accepted the fixture"; echo "$out"; exit 1; }
grep -qF "declaration type mismatch, 'unchecked'" <<< "$out" ||
  { echo "not reported: unchecked"; echo "$out"; exit 1; }
