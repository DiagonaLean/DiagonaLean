# Contributing

This is a release repository. It holds the tagged releases of DiagonaLean so that other projects can depend on a stable version. Development, pull requests, issues and discussion happen on a separate dev repository, which is private.

To report a bug or propose a change, open an issue here with what version you are using and what you observed. The maintainers will reply.

## Layout

Problems are grouped by subject into category folders under `DiagonaLean/`:

* `Correspondence/`: MPCP, PCP.
* `Grammars/`: AmbigCFG, EmpCFG, GrammarMem.
* `Machines/`: Halt, Rice, UTMHalt.
* `Matrices/`: MatMort.
* `Rewriting/`: BetaConv, SemiThue.
* `Games/`: CFGame, MatrixGame, Rabin, TeamGame.

Each problem folder (`DiagonaLean/<Category>/<Problem>/`) has the same layout: `Basic.lean` states it, `Reductions/` holds the reductions to it, `SynthHardness.lean` the synthetic results, and `Undecidable.lean` the undecidability results (`Halt`, where every reduction starts, has no `Reductions/`). `Reductions/` holds only files `Y_to_X.lean` and a README. `SynthHardness.lean` holds the packaged synthetic reductions from the halting problem. `Undecidable.lean` holds the proved layer. `AlphabetLift.lean`, where present, moves the problem between alphabets.

`Basic.lean` is where a reader audits what a problem means, so it imports only Mathlib, Cslib, other `Basic.lean` files and definition-only `Foundations/` files, never proof machinery. It states the problem curried first, with one-step relations as inductives and closures from Mathlib (`ReflTransGen`, `EqvGen`, `Join`), then the one-argument `DecisionProblem` on instances, followed by `@[simp] theorem decisionProblem_mk … := Iff.rfl`. Results are stated on the one-argument problem only.

`Foundations/` holds shared machinery and may depend only on `Foundations`, `Synthetic` and `Machines.Halt`; `scripts/CheckLayering.lean` checks this in CI. `Synthetic/` holds the definitions of reductions and undecidability.

## Checks

`scripts/ci-local.sh` runs everything CI runs: `lake build` with Mathlib's standard linters, `lake lint`, `lake test`, and the checks listed in `scripts/checks.txt`. These include the reduction check (`scripts/CheckReductions.lean`, which enforces that every reduction is a definition Lean compiles and that nothing in its dependencies is `sorry`, an axiom or `native_decide`), the axiom check, the kernel replay, the metaprogram check, the layering and layout checks, and the text-link check.
