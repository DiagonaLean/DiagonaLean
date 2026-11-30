#!/usr/bin/env bash
# `scripts/build-times.py` reads Lake's job lines and reports the modules at least 1.5× and 10s
# slower, and no other.
set -uo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
cat > "$tmp/build.log" <<'LOG'
✔ [10/20] Built Mathlib.Data.List.Basic (40s)
⚠ [11/20] Replayed DiagonaLean.Halt.Basic
✔ [12/20] Built DiagonaLean.Slower (31s)
ℹ [13/20] Built DiagonaLean.Faster (850ms)
✔ [14/20] Built DiagonaLean.Noisy (14s)
✔ [15/20] Built DiagonaLean.Long (1m 5s)
✔ [16/20] Built DiagonaLean.Fresh (3.5s)
✔ [20/20] Built DiagonaLean (2.1s)
LOG
cat > "$tmp/base.json" <<'JSON'
{"DiagonaLean": 2.0, "DiagonaLean.Slower": 20.0, "DiagonaLean.Faster": 5.0,
 "DiagonaLean.Noisy": 5.0, "DiagonaLean.Long": 40.0, "DiagonaLean.Gone": 1.0}
JSON
fail() { echo "build-times test: $1"; cat "$tmp/out" 2>/dev/null; exit 1; }
scripts/build-times.py parse "$tmp/build.log" > "$tmp/new.json" || fail "parse failed"
python3 -c "
import json, sys
t = json.load(open(sys.argv[1]))
want = {'DiagonaLean': 2.1, 'DiagonaLean.Slower': 31.0, 'DiagonaLean.Faster': 0.85,
        'DiagonaLean.Noisy': 14.0, 'DiagonaLean.Long': 65.0, 'DiagonaLean.Fresh': 3.5}
sys.exit(0 if t == want else 'parsed ' + str(t))" "$tmp/new.json" || fail "wrong times"
scripts/build-times.py compare "$tmp/base.json" "$tmp/new.json" > "$tmp/out" || fail "compare failed"
# Long: 40s to 65s (1.6×, 25s); Noisy: 5s to 14s (2.8×, but 9s); Slower: 20s to 31s (1.55×, 11s).
grep -q '^| `DiagonaLean.Long` | 40.0s | 65.0s |$' "$tmp/out" || fail "Long not reported"
grep -q '^| `DiagonaLean.Slower` | 20.0s | 31.0s |$' "$tmp/out" || fail "Slower not reported"
[ "$(grep -c '^| `' "$tmp/out")" = 2 ] || fail "reported other modules"
[ "$(grep -n 'Long\|Slower' "$tmp/out" | head -1 | grep -c Long)" = 1 ] || fail "not sorted"
grep -q 'New modules: `DiagonaLean.Fresh` (3.5s)' "$tmp/out" || fail "new module not listed"
scripts/build-times.py compare "$tmp/new.json" "$tmp/new.json" > "$tmp/out" || fail "compare failed"
grep -q "No module is" "$tmp/out" || fail "reported a module against itself"
rm -rf "$tmp"
echo "build-times test: ok"
