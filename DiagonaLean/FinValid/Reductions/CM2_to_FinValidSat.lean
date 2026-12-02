/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.CM2ToFinSat.Backward
public import DiagonaLean.Synthetic.Definitions

@[expose] public section

/-! # Halting of two-counter machines reduces to finite satisfiability

`machineSentence p` (`CM2ToFinSat/Sentence.lean`) is finitely satisfiable iff the two-counter
machine `p` halts from address 0 with both counters zero: a halting run is a finite model
(`finitelySatisfiable_of_halts`), and a finite model forces the run to halt
(`halts_of_finitelySatisfiable`).

## Main statements

* `cm2_reducesto_finSat_spec`: `machineSentence` reduces halting of two-counter machines to
  finite satisfiability.

## References

* [B. A. Trakhtenbrot, *The impossibility of an algorithm for the decision problem for finite
  models*][Trakhtenbrot1950]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
-/

namespace DiagonaLean.FinValid.Reduction

open DiagonaLean.Synthetic.Definitions

/-- `machineSentence` witnesses the reduction from halting of two-counter machines to finite
satisfiability. -/
theorem cm2_reducesto_finSat_spec :
    CM2.DecisionProblem ⪯_s[machineSentence] FinitelySatisfiable :=
  fun _ => ⟨finitelySatisfiable_of_halts, halts_of_finitelySatisfiable⟩

end DiagonaLean.FinValid.Reduction
