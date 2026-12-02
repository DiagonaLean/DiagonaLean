/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.Reductions.CM2_to_FinValidSat
public import DiagonaLean.FinValid.Reductions.FinSat_to_FinValid
public import DiagonaLean.CM2.SynthHardness

@[expose] public section

/-! # Finite satisfiability and the complement of finite validity are synthetically halting-hard

Halting of two-counter machines is synthetically halting-hard (`CM2.synthFromHalt`).
`machineSentence` reduces it to finite satisfiability of first-order sentences
(`cm2_reducesto_finSat_spec`), so finite satisfiability is synthetically halting-hard
(`FinValid.synthFinSatFromHalt`). Negation reduces finite satisfiability to the complement of
finite validity (`finSat_reducesto_compl_finValid_spec`), so the complement of finite validity is
synthetically halting-hard (`FinValid.synthComplFromHalt`). This is a synthetic form of
Trakhtenbrot's theorem; the form with reductions proved computable is in `Undecidable.lean`.

## Main statements

* `FinValid.synthFinSatFromHalt`: the halting problem reduces to finite satisfiability.
* `FinValid.synthComplFromHalt`: the halting problem reduces to the complement of finite
  validity.

## References

* [B. A. Trakhtenbrot, *The impossibility of an algorithm for the decision problem for finite
  models*][Trakhtenbrot1950]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
-/

namespace DiagonaLean.FinValid.Reduction

open DiagonaLean.Synthetic.Definitions

/-- **Finite satisfiability is synthetically halting-hard** (Trakhtenbrot 1950): halting of
two-counter machines is (`CM2.synthFromHalt`), and `machineSentence` reduces it to finite
satisfiability. -/
@[undecReduction] def _root_.DiagonaLean.FinValid.synthFinSatFromHalt :
    SynthHaltReduction FinitelySatisfiable := by
  synth_reduce_from CM2.synthFromHalt with machineSentence using cm2_reducesto_finSat_spec

/-- **The complement of finite validity is synthetically halting-hard** (Trakhtenbrot 1950):
finite satisfiability is (`FinValid.synthFinSatFromHalt`), and negation reduces it to the
complement of finite validity. -/
def _root_.DiagonaLean.FinValid.synthComplFromHalt :
    SynthHaltReduction (Complement DecisionProblem) := by
  synth_reduce_from synthFinSatFromHalt with negate using finSat_reducesto_compl_finValid_spec

end DiagonaLean.FinValid.Reduction
