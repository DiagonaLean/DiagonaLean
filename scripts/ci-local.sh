#!/usr/bin/env bash
# Run the checks of `.github/workflows/lean_action_ci.yml`, locally or in CI.
#
#   scripts/ci-local.sh [--jobs N] [--no-lint] [--style-only]
#
# 1. Style, before building (`scripts/check-style.py`): in every file, no trailing whitespace,
#    tab or carriage return and one final line break; in `.lean` files outside `test/`, lines of
#    at most 100 characters.
# 2. `lake build`, once. A Lean warning (one with a file position) fails it, as in CI.
# 3. The checks listed in `scripts/checks.txt`, in parallel (N at a time, default 4), and
#    `lake lint` unless `--no-lint`. Each writes a log; failing logs are printed at the end.
#
# CI runs this script with `--no-lint` after `lean-action` has built and linted, so a check is
# added to CI by adding a line to `scripts/checks.txt`.

set -uo pipefail
cd "$(dirname "$0")/.."

jobs=4
lint=1
style_only=0
while [ $# -gt 0 ]; do
  case "$1" in
    --jobs) jobs="$2"; shift 2 ;;
    --no-lint) lint=0; shift ;;
    --style-only) style_only=1; shift ;;
    *) echo "unknown option: $1"; exit 2 ;;
  esac
done

start=$(date +%s)
logs=$(mktemp -d)

# 1. Style of every file: line length of `.lean` files, whitespace, line breaks.
echo "== style"
scripts/check-style.py || { echo "style: fix the lines above"; exit 1; }
[ "$style_only" = 1 ] && exit 0

# 2. Build.
echo "== lake build"
if ! lake build > "$logs/build.log" 2>&1; then
  grep -E "^error" "$logs/build.log" | head -40
  echo "build failed; full log: $logs/build.log"
  exit 1
fi
# A warning with a position comes from Lean, including Mathlib's linters, and fails the check.
# Lake's own warnings carry no position; "consider adding `module`" says that a file is not a
# module, and fails the check too, since every library file is one. Locally, Lake also warns that
# the "repository has local changes", which does not count.
# Only the repository's own files count: a warning in a dependency (`.lake/packages/...`) does not.
if grep -E '^warning: [^ ]+\.lean:[0-9]+:[0-9]+:' "$logs/build.log" |
    grep -vE '^warning: [^ ]*\.lake/packages/' > "$logs/warnings.log"; then
  sort -u "$logs/warnings.log" | head -40
  echo "build: $(sort -u "$logs/warnings.log" | wc -l | tr -d ' ') distinct warnings; fix them"
  exit 1
fi
# Only library files must be modules; `examples/` is not (`derive_primcodable` does not yet
# work in a module).
if grep -F 'consider adding `module`' "$logs/build.log" | grep -E '^warning: (\./)*DiagonaLean' \
    > "$logs/module.log"; then
  sort -u "$logs/module.log" | head -40
  echo "build: files without \`module\`; start each with \`module\` and use \`public import\`"
  exit 1
fi
echo "build: ok, no warnings ($(( $(date +%s) - start ))s)"

# 3. Checks, in parallel, from `scripts/checks.txt`: a name, then a command that fails by a
#    nonzero exit.
checks=()
while read -r name cmd; do
  case "$name" in ''|'#'*) continue ;; esac
  checks+=("$name|$cmd")
done < scripts/checks.txt
[ "$lint" = 1 ] && checks+=("lint|lake lint")

echo "== ${#checks[@]} checks, $jobs at a time"
run_check() {
  local name="${1%%|*}" cmd="${1#*|}" logs="$2" t0
  t0=$(date +%s)
  if bash -c "$cmd" > "$logs/$name.log" 2>&1; then
    echo "ok   $name ($(( $(date +%s) - t0 ))s)"
  else
    echo "FAIL $name ($(( $(date +%s) - t0 ))s)"
    touch "$logs/$name.failed"
  fi
}
export -f run_check
# NUL-separated, so that xargs does no quote processing on the commands.
# Each check is the last argument (`-n 1`), not a `-I` replacement, which BSD xargs caps at
# 255 bytes.
export logs
printf '%s\0' "${checks[@]}" | xargs -0 -n 1 -P "$jobs" bash -c 'run_check "$1" "$logs"' _

failed=$(find "$logs" -name '*.failed' | wc -l | tr -d ' ')
for f in "$logs"/*.failed; do
  [ -e "$f" ] || continue
  name=$(basename "$f" .failed)
  echo "---- $name (last 30 lines of $logs/$name.log)"
  tail -30 "$logs/$name.log"
done
echo "== done in $(( $(date +%s) - start ))s: $failed failed; logs in $logs"
[ "$failed" -eq 0 ]
