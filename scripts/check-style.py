#!/usr/bin/env python3
"""Text style of every file of the repository.

    scripts/check-style.py [ROOT]

Checks the files that git tracks, and the untracked files it does not ignore, under ROOT (default:
the current directory), which must be in a git repository:

* a `.lean` file outside `test/` has lines of at most 100 characters (counted in characters, not
  bytes); the tests are left out, since expected messages (`#guard_msgs`) must match exactly;
* a text file has no trailing whitespace, no carriage return, no tab (except `.tsv` files), and
  ends with exactly one line break unless it is empty.

Files that are not UTF-8 text, or that contain a NUL byte, are skipped as binary. Exits 1 and prints `path:line: problem` for each
problem.
"""

import subprocess
import sys
from pathlib import Path

MAX_LINE = 100


def files(root: Path) -> list:
    """The tracked and untracked, not ignored, files under `root`, relative to it."""
    out = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
        cwd=root, check=True, capture_output=True).stdout.decode()
    return sorted({p for p in out.split("\0") if p and (root / p).is_file()})


def problems(path: str, text: str) -> list:
    """The style problems of the file `path` with contents `text`, as `path:line: problem`."""
    found = []
    long_lines = path.endswith(".lean") and not path.startswith("test/")
    tabs = not path.endswith(".tsv")
    lines = text.split("\n")
    for i, line in enumerate(lines[:-1] if text.endswith("\n") else lines, start=1):
        if "\r" in line:
            found.append(f"{path}:{i}: carriage return")
        if line != line.rstrip(" \t"):
            found.append(f"{path}:{i}: trailing whitespace")
        if tabs and "\t" in line:
            found.append(f"{path}:{i}: tab")
        if long_lines and len(line) > MAX_LINE:
            found.append(f"{path}:{i}: {len(line)} characters, more than {MAX_LINE}")
    if text and not text.endswith("\n"):
        found.append(f"{path}:{len(lines)}: no line break at the end")
    elif text.endswith("\n\n"):
        found.append(f"{path}:{len(lines) - 1}: blank lines at the end")
    return found


def main(args: list) -> int:
    """Checks the repository at the root given in `args` and prints every problem."""
    root = Path(args[0] if args else ".")
    found, checked = [], 0
    for path in files(root):
        try:
            data = (root / path).read_bytes()
            if b"\0" in data:
                continue
            text = data.decode("utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        checked += 1
        found += problems(path, text)
    for p in found:
        print(p)
    if found:
        print(f"style: {len(found)} problem{'' if len(found) == 1 else 's'} in {checked} files")
        return 1
    print(f"style: ok ({checked} files)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
