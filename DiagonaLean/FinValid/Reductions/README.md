```
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
```
# `FinValid.Reductions`: Validity of First-Order Sentences in Finite Structures Reductions
1. [`CM2 ⪯_s FinitelySatisfiable`](#cm2-_s-finitelysatisfiable)
2. [`FinitelySatisfiable ⪯_s ¬ DecisionProblem`](#finitelysatisfiable-_s--decisionproblem)
3. [`CM2 ⪯ FinitelySatisfiable` and `FinitelySatisfiable ⪯ ¬ FinitelyValid` on codes](#cm2--finitelysatisfiable-and-finitelysatisfiable---finitelyvalid-on-codes)

## `CM2 ⪯_s FinitelySatisfiable`
`machineSentence p` (`CM2ToFinSat/Sentence.lean`) is the conjunction of `orderAx` (the symbol `0` is a strict linear order), `initAx` (the least element is at address 0 and both counters hold it) and one `stepAx i ins` for each instruction `ins` at address `i` (an element at address `i` has an immediate successor carrying the configuration after `ins`). `realize_machineSentence` states what it means in a structure. A halting run after `k` steps gives the model `RunModel p k` on `Fin (k + 1)` (`finitelySatisfiable_of_halts`), and in a finite model the `j`-th element carries `runAt p j` until the machine halts, which it must, since the `j`-th elements are distinct (`halts_of_finitelySatisfiable`). `cm2_reducesto_finSat_spec` gives `CM2.DecisionProblem ⪯_s[machineSentence] FinitelySatisfiable`.

## `FinitelySatisfiable ⪯_s ¬ DecisionProblem`
`φ` is finitely satisfiable iff `negate φ`, its negation, is not finitely valid (`not_finitelyValid_not_iff`). `finSat_reducesto_compl_finValid_spec` gives `FinitelySatisfiable ⪯_s[negate] Complement DecisionProblem`.

## `CM2 ⪯ FinitelySatisfiable` and `FinitelySatisfiable ⪯ ¬ FinitelyValid` on codes
`machineCode p` is built from the codes of the same formulas (`ltC`, `succC`, `bodyC`, …) and describes `machineSentence p` (`toSentence_machineCode`), and `notC c` (`FinSat_to_FinValid.lean`) describes the negation of the sentence of `c` (`toSentence_notC`). Both are primitive recursive (`machineCode_prim`, `notC_prim`). `cm2_reducesto_finSatCode_spec` (`CM2_to_FinValidCode.lean`) and `finSatCode_reducesto_compl_finValidCode_spec` (`FinSat_to_FinValid.lean`) are the two reductions above on codes.

### Undecidability
Halting of two-counter machines is halting-hard (`CM2.fromHalt`, `CM2.synthFromHalt`). `SynthHardness.lean` builds `FinValid.synthFinSatFromHalt` and `FinValid.synthComplFromHalt` with `synth_reduce_from`, and `Undecidable.lean` builds `FinValid.finSatFromHalt` and `FinValid.complFromHalt` on codes with `hard_reduce_from`; both complement reductions go through finite satisfiability. `halt_results` states `FinValid.FinSat.haltHard`, `FinValid.FinSat.not_computablePred`, `FinValid.FinSat.not_machineDecidable` and `FinValid.Compl.haltHard`, `FinValid.Compl.not_computablePred`, `FinValid.Compl.not_machineDecidable`. A decider for finite validity would decide its complement, so finite validity is undecidable (`FinValid.not_computablePred`, `FinValid.not_machineDecidable`).
