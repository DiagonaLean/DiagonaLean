# Changelog

All notable changes to DiagonaLean are listed here.

The format is [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this library follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

* `primrec_auto`: proves `Primrec f`, `Primrec₂ f` and `Computable f` with no lemma stated first. It proves the lemmas of the helpers of `f` itself and leaves as goals those it cannot prove.
* `derive_primrec_all f`: derives the `Primcodable` instances that `f` needs, then states and proves its `fun_prop` lemma `f_prim`. Its name is a new reserved word.
* `Primcodable` instances for `Ordering`, `Except`, `ForInStep`, `MProd`, `Char`, `String` and `Array`.

### Changed

* `fun_prop` gets the lemmas for `+`, `-`, `*`, `^`, `≤` and `<` on integers, and for `+` and `*` on regular expressions, on pairs. It no longer times out on nested sums and products of natural numbers. The earlier lemmas (`prim_intAdd` and the others) keep their names and statements, but are no longer `fun_prop` lemmas.

## [0.1.0] - 2026-12-12

The first public release of DiagonaLean: a library of machine-checked undecidability results built on Mathlib and Cslib, Lean 4 `v4.36.0`.

### Problems

Twenty-four problems grouped into seven categories, each with a problem statement (`Basic.lean`), reductions (`Reductions/`), synthetic hardness (`SynthHardness.lean`) and the undecidability results (`Undecidable.lean`).

* `Correspondence/`: `MPCP`, `PCP`.
* `Games/`: `CFGame`, `MatrixGame`, `Rabin`, `TeamGame`.
* `Grammars/`: `AmbigCFG`, `EmpCFG`, `GrammarMem`.
* `KleeneAlgebra/`: `KATermEq`, `KATermEqBool`, `LangEq`, `LangEqBool`, `ModelLe`, `ModelLeBool`, `TermEq`, `TermEqBool`.
* `Machines/`: `Halt`, `Rice`, `TwoCounter`, `UTMHalt`.
* `Matrices/`: `MatMort`.
* `Rewriting/`: `BetaConv`, `SemiThue`, `SKIConv`.

`Degrees/` sits alongside the problem categories: `Complete.lean` collects completeness of each hard and recursively enumerable problem, and `Matrices.lean` and `Rewriting.lean` state the many-one equivalences within each cluster.

### Results

For each problem, headline undecidability theorems depend only on `propext`, `Classical.choice` and `Quot.sound`:

* `SynthHaltReduction` (a synthetic many-one reduction from halting, a `def` Lean compiles).
* `HaltHard` (a proved many-one reduction from halting).
* `¬ ComputablePred` and `¬ MachineDecidable` under every computable encoding.
* `rePred` where the problem is recursively enumerable.

The halting problem itself has `halt_undecidable` and `self_halt_undecidable` (diagonalisation, no reduction), and `halt_not_machinedecidable` for machine undecidability. `Rabin.rabin_game` is Rabin's classical theorem: Player II wins his game, but no computable strategy for Player II wins.

### Shared machinery

Under `Foundations/`:

* `Computability/`: a Turing-machine interpreter for Mathlib's partial recursive codes, machines computing primitive recursive functions, and a race between a halting search and a proof search (Smullyan).
* `Rewriting/SRS.lean`: string rewriting systems, one step `u ⭢[R] v` and derivability `u ↠[R] v`.
* `CombinatoryLogic/Conv.lean`, `LambdaCalculus/Conv.lean`: SKI convertibility and β-convertibility.
* `Grammar/`: context-free grammar codes, with `ToSRS.lean` representing them as string rewriting systems.
* `Codes/`: letterwise codes between alphabets and the problems they preserve, with `code_lift` to transport undecidability across alphabets.
* `Games/`: Gale–Stewart games on finite graphs.
* `KleeneAlgebra/`: regular-expression syntax, free pre-Kleene algebras, inequality and separation, and the machine encoding of a race between halting and a proof search, used by the eight problems in `KleeneAlgebra/`.

### Tactics

* `synth_reduce_from`, `hard_reduce_from`, `reduce_from`: compose reductions through the graph.
* `upgrade`: lift a synthetic halting reduction to a proved one.
* `code_lift`: lift undecidability across alphabets.
* `reduce_from_pcp`, `undec from P`, `undec?`: route to a chosen source.
* `halt_results`: generate the consequences of a proved halting reduction under uniform names.
* `derive_primcodable`, `derive_primrec`, `primrec_rec`, `fun_prop`: computability automation.

### CI

Every pull request runs `scripts/ci-local.sh`: `lake build` with Mathlib's standard linters and `missingDocs`, `lake lint`, `lake test`, and the 16 scripts listed in `scripts/checks.txt` (reductions must be compiled definitions, axioms are pinned, the kernel replay reruns proofs, metaprograms match their fixtures, layering constrains `Foundations/`, layout checks the per-problem file structure, text/bibliography links resolve, PR titles follow the conventional-commit format).

### Dependencies

* Lean 4 `v4.36.0`.
* Mathlib `v4.36.0`.
* Cslib `v4.36.0`.

[Unreleased]: https://github.com/DiagonaLean/DiagonaLean/compare/v0.1.0...HEAD
[0.1.0]: https://github.com/DiagonaLean/DiagonaLean/releases/tag/v0.1.0
