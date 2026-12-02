```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
```
# `FinValid`: Validity of First-Order Sentences in Finite Structures
## Problem Statement
A first-order sentence is finitely valid when it holds in every finite nonempty structure, and finitely satisfiable when it holds in some. Given a sentence, is it finitely valid? This is `DecisionProblem φ` (`FinitelyValid φ`) in `Basic.lean`; `FinitelySatisfiable φ` is satisfiability in a finite structure. The syntax and semantics are Mathlib's (`FirstOrder.Language.Sentence`, `M ⊨ φ`); Cslib has no first-order logic. The language is fixed (`language`): countably many function symbols and countably many relation symbols of every arity, indexed by `ℕ`. Trakhtenbrot's theorem says that the problem is undecidable.

Mathlib gives formulas no `Primcodable` instance, so the computability statements are about codes of sentences (`FormulaCode` in `Code.lean`), with the constructors of Mathlib's `BoundedFormula`. `FormulaCode.toSentence` is the sentence a code describes, and every sentence has a code (`FormulaCode.toSentence_surjective`). To audit the definitions, read `language`, `FinitelyValid`, `FinitelySatisfiable` (`Basic.lean`) and `FormulaCode.toBounded`, `TermCode.toTerm` (`Code.lean`); they are pinned in `test/HeadlineTest.lean`.

## Layout
* `Basic.lean`: the language, `FinitelyValid`, `FinitelySatisfiable` and the problem; `φ` is finitely valid iff `¬ φ` is not finitely satisfiable (`finitelyValid_iff_not_finitelySatisfiable_not`), and structures on `Fin n` suffice (`finitelyValid_iff_fin`).
* `Code.lean`: codes of terms and formulas, `Primcodable` by `derive_primcodable`, the sentence of a code (`FormulaCode.toSentence`), and its surjectivity.
* `CM2ToFinSat/Sentence.lean`: the sentence `machineSentence p` of a two-counter machine and its meaning in a structure (`realize_machineSentence`).
* `CM2ToFinSat/Forward.lean`: the run of a machine (`runAt`), and the finite model of a halting run (`RunModel`, `finitelySatisfiable_of_halts`).
* `CM2ToFinSat/Backward.lean`: a finite model forces the run to halt (`halts_of_finitelySatisfiable`).
* `Reductions/`: the reductions on sentences and on codes. See `Reductions/README.md`.
* `SynthHardness.lean`: finite satisfiability and the complement of finite validity are synthetically halting-hard (`FinValid.synthFinSatFromHalt`, `FinValid.synthComplFromHalt`), from `CM2.synthFromHalt`.
* `Undecidable.lean`: on codes, finite satisfiability and the complement of finite validity are halting-hard by reductions proved computable (`FinValid.finSatFromHalt`, `FinValid.complFromHalt`, from `CM2.fromHalt`), and finite validity is undecidable (`FinValid.not_computablePred`) and no Turing machine decides it under any computable encoding (`FinValid.not_machineDecidable`).

## Proof sketch
The sentence of a two-counter machine `p` uses a binary symbol `<`, two binary symbols `A` and `B` for the counters, and a unary symbol `S_i` for each address. Its axioms say that `<` is a strict linear order; that at the least element the machine is at address 0 and both counters hold the least element; and that an element at an address `i` of the program has an immediate successor that carries the configuration after the instruction at `i`. The elements serve both as times and as counter values, the `j`-th element from the least one standing for `j`. If the machine halts after `k` steps, `Fin (k + 1)` with the run is a model, because no counter exceeds the number of steps. Conversely, in a model the `j`-th element exists and carries the `j`-th configuration as long as the machine has not halted; if it never halted, the model would be infinite. So the sentence is finitely satisfiable iff the machine halts, and its negation is finitely valid iff the machine does not halt. Libkin (Theorem 9.2) codes Turing machines started on the empty input in the same way; the coding of two-counter machines, which needs no tape, was written for this library. Kirst and Larchey-Wendling mechanised the theorem in Coq, by a reduction from the Post correspondence problem.

## References
* B. A. Trakhtenbrot, *The impossibility of an algorithm for the decision problem for finite models* (1950)
* L. Libkin, *Elements of Finite Model Theory* (2004), Section 9.1, Theorem 9.2 and Corollary 9.3
* D. Kirst, D. Larchey-Wendling, *Trakhtenbrot's theorem in Coq: finite model theory through the constructive lens* (2022)
