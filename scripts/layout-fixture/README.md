# Layout fixture

`scripts/CheckLayout.lean` must reject this tree; `scripts/check-layout-fixture.sh` checks that it reports each error: `DiagonaLean.Orphan` is not imported by the root, `test/Unlisted.lean` is not a root of the test library in `lakefile.toml`, and the problem folder `Bad/` has no license header or title in `Basic.lean`, no `Undecidable.lean`, no `README.md`, no `Reductions/README.md`, and a file in `Reductions/` that is not `Y_to_Bad.lean`. `Good/` has the expected layout and `test/Listed.lean` is listed; neither must be reported.
