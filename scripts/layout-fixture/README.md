# Layout fixture

`scripts/CheckLayout.lean` must reject this tree; `scripts/check-layout-fixture.sh` checks that it reports each error: `DiagonaLean.Orphan` is not imported by the root, and the problem folder `Bad/` has no license header or title in `Basic.lean`, no `Undecidable.lean`, no `README.md`, no `Reductions/README.md`, and a file in `Reductions/` that is not `Y_to_Bad.lean`; `NoBasic/` has no `Basic.lean`; and the problem `KAComm/Sub/`, inside the container `KAComm/`, has only `Basic.lean`. `Good/` has the expected layout and must not be reported.
