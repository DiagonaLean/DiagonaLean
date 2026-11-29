#!/usr/bin/env bash
# The style check reports each kind of problem in a small repository, and nothing in its valid
# files.
set -uo pipefail
cd "$(dirname "$0")/.."
check="$PWD/scripts/check-style.py"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$tmp" init -q
mkdir -p "$tmp/test"
long=$(printf 'x%.0s' $(seq 101))
printf 'ok\n' > "$tmp/Good.lean"
printf -- '-- αβγ %s\n' "$(printf 'x%.0s' $(seq 93))" > "$tmp/Unicode.lean"
printf 'a\tb\n' > "$tmp/data.tsv"
printf '%s\n' "$long" > "$tmp/test/LongTest.lean"
printf '%s\n' "$long" > "$tmp/notes.md"
printf '%s\n' "$long" > "$tmp/Long.lean"
printf 'a \n' > "$tmp/trailing.md"
printf 'a\tb\n' > "$tmp/tab.sh"
printf 'a\r\n' > "$tmp/crlf.txt"
printf 'a' > "$tmp/nonewline.txt"
printf 'a\n\n' > "$tmp/blank.txt"
out=$("$check" "$tmp") && { echo "the style check accepted the bad files"; exit 1; }
for expected in \
    "Long.lean:1: 101 characters" \
    "trailing.md:1: trailing whitespace" \
    "tab.sh:1: tab" \
    "crlf.txt:1: carriage return" \
    "nonewline.txt:1: no line break at the end" \
    "blank.txt:2: blank lines at the end"; do
  grep -qF "$expected" <<< "$out" || { echo "not reported: $expected"; echo "$out"; exit 1; }
done
if grep -qE '^(Good|Unicode|data|test/LongTest|notes)' <<< "$out"; then
  echo "reported a valid file:"; echo "$out"; exit 1
fi
echo "style test: ok"
