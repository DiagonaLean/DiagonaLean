#!/usr/bin/env python3
"""Per-module build times of the library, and the modules that got slower.

    scripts/build-times.py parse BUILD_LOG > times.json
    scripts/build-times.py compare BASE.json NEW.json > summary.md

`parse` reads the output of `lake build` and writes the time of every module of the library that
Lake built, from its lines `Built DiagonaLean.X (2.3s)`, as JSON from module name to seconds.
Replayed modules have no time and are left out, so the log must come from a build of the library
from scratch (`rm -rf .lake/build`).

`compare` writes a Markdown report of the modules of NEW that took at least 50% and 10 seconds
longer than in BASE, and the total time of both. It always exits 0: build times on CI runners vary,
so the report is for reading, not a check (`.github/workflows/build_times.yml`).
"""

import json
import re
import sys

# A job line of Lake: `✔ [3478/3480] Built DiagonaLean.CFGame.Undecidable (14s)`.
BUILT = re.compile(r"\bBuilt (DiagonaLean(?:\.[\w.]+)?) \(([^)]+)\)")
# One part of a duration as Lake prints it: `850ms`, `2.3s`, `1m`.
PART = re.compile(r"(\d+(?:\.\d+)?)(ms|s|m|h)")
UNIT = {"ms": 0.001, "s": 1.0, "m": 60.0, "h": 3600.0}

# A module is reported when it is slower by at least this factor and this many seconds.
FACTOR = 1.5
SECONDS = 10.0


def seconds(duration: str) -> float:
    """The number of seconds of a duration such as `850ms`, `2.3s` or `1m 5s`."""
    return sum(float(n) * UNIT[u] for n, u in PART.findall(duration))


def parse(log: str) -> dict:
    """The build time in seconds of each module of the library built in the log `log`."""
    return {m.group(1): round(seconds(m.group(2)), 3) for m in BUILT.finditer(log)}


def slower(base: dict, new: dict) -> list:
    """The modules of both `base` and `new` that are slower in `new` by `FACTOR` and `SECONDS`,
    as (module, base time, new time), the largest increase first."""
    rows = [(m, base[m], t) for m, t in new.items()
            if m in base and t >= base[m] * FACTOR and t - base[m] >= SECONDS]
    return sorted(rows, key=lambda r: r[1] - r[2])


def report(base: dict, new: dict) -> str:
    """The Markdown report comparing the build times `new` with `base`."""
    total_base, total_new = sum(base.values()), sum(new.values())
    lines = ["## Build times", "",
             f"Sum of module build times: {total_new:.0f}s, against {total_base:.0f}s on `main` "
             f"({len(new)} modules, {len(base)} on `main`).", ""]
    rows = slower(base, new)
    if not rows:
        lines.append(f"No module is {FACTOR:g}× and {SECONDS:g}s slower than on `main`.")
    else:
        lines += [f"Modules at least {FACTOR:g}× and {SECONDS:g}s slower than on `main`:", "",
                  "| Module | `main` | This PR |", "|---|---:|---:|"]
        lines += [f"| `{m}` | {b:.1f}s | {t:.1f}s |" for m, b, t in rows]
    new_modules = sorted(set(new) - set(base))
    if new_modules:
        lines += ["", "New modules: " + ", ".join(f"`{m}` ({new[m]:.1f}s)" for m in new_modules)]
    return "\n".join(lines) + "\n"


def main(args: list) -> int:
    """Runs `parse` or `compare` on the files named in `args`."""
    if len(args) == 2 and args[0] == "parse":
        with open(args[1], encoding="utf-8") as f:
            print(json.dumps(parse(f.read()), indent=1, sort_keys=True))
        return 0
    if len(args) == 3 and args[0] == "compare":
        with open(args[1], encoding="utf-8") as f, open(args[2], encoding="utf-8") as g:
            print(report(json.load(f), json.load(g)), end="")
        return 0
    print("usage: scripts/build-times.py parse LOG | compare BASE.json NEW.json", file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
