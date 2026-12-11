# Changelog

All notable changes to DiagonaLean are listed here.

The format is [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this library follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.1.0] - 2026-12-11

The first public release of DiagonaLean: a library of machine-checked undecidability results built on Mathlib and Cslib, Lean 4 `v4.35.0`.

### Problems

Fifteen problems grouped into six categories, each with a problem statement (`Basic.lean`), reductions (`Reductions/`), synthetic hardness (`SynthHardness.lean`) and the undecidability results (`Undecidable.lean`).

* `Correspondence/`: `MPCP`, `PCP`.
* `Grammars/`: `AmbigCFG`, `EmpCFG`, `GrammarMem`.
* `Machines/`: `Halt`, `Rice`, `UTMHalt`.
* `Matrices/`: `MatMort`.
* `Rewriting/`: `BetaConv`, `SemiThue`.
* `Games/`: `CFGame`, `MatrixGame`, `Rabin`, `TeamGame`.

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

### Tactics

* `synth_reduce_from`, `hard_reduce_from`, `reduce_from`: compose reductions through the graph.
* `upgrade`: lift a synthetic halting reduction to a proved one.
* `code_lift`: lift undecidability across alphabets.
* `reduce_from_pcp`, `undec from P`, `undec?`: route to a chosen source.
* `halt_results`: generate the consequences of a proved halting reduction under uniform names.
* `derive_primcodable`, `derive_primrec`, `primrec_rec`, `fun_prop`: computability automation.

### CI

Every pull request runs `scripts/ci-local.sh`: `lake build` with Mathlib's standard linters and `missingDocs`, `lake lint`, `lake test`, and the 16 scripts listed in `scripts/checks.txt` (reductions must be compiled definitions, axioms are pinned, the kernel replay reruns proofs, metaprograms match their fixtures, layering constrains `Foundations/`, layout checks the per-problem file structure, text/bibliography links resolve, PR titles follow the conventional-commit format). The PR-title workflow runs separately.

### Dependencies

* Lean 4 `v4.35.0`.
* Mathlib `56a0058`.
* Cslib `5b56df9`.

[Unreleased]: https://github.com/DiagonaLean/DiagonaLean/compare/v0.1.0...HEAD
[0.1.0]: https://github.com/DiagonaLean/DiagonaLean/releases/tag/v0.1.0
