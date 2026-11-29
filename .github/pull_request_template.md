<!-- The title is the commit message on main: `<type>(<scope>): <short description>`
(CONTRIBUTING.md, Commit Guidelines). Stacked on another PR? Say which, and open it against main. -->

## Changes

<!-- What the PR does and why, in prose. Name the new declarations and files. -->

## Checklist

- [ ] `scripts/ci-local.sh` passes locally: build with no warnings, `lake lint`, `lake test` and the checks of `scripts/checks.txt`.
- [ ] Every new reduction is a named `def` that Lean compiles, with its spec theorem (CONTRIBUTING.md, Reductions).
- [ ] Every new `def`, structure, class and instance has a docstring, and every new file has the license header and a titled module docstring.
- [ ] A new or changed headline result is pinned in `test/HeadlineTest.lean`, with its exact statement.
- [ ] A new problem has `Basic.lean`, `Reductions/`, `Undecidable.lean`, its READMEs, its imports in `DiagonaLean.lean`, and an evaluation test in `test/Eval*Test.lean`.
- [ ] A new test file is listed in `roots` in `lakefile.toml`.
- [ ] READMEs, `KEY-THEOREMS.md` and `bibliography.bib` are updated where the change affects them.
