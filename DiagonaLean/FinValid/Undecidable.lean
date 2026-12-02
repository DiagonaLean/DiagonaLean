/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.Reductions.CM2_to_FinValidCode
public import DiagonaLean.CM2.Undecidable
public import DiagonaLean.Foundations.Computability.HaltResults

@[expose] public section

/-! # Trakhtenbrot's theorem

Validity of first-order sentences on the class of finite nonempty structures is undecidable.

The statements are about codes of sentences (`FormulaCode`), because sentences have no
`Primcodable` instance: a machine reads a finite description, and `FormulaCode.toSentence` is the
sentence a code describes; every sentence has a code
(`FormulaCode.toSentence_surjective`). `machineCode` (`Reductions/CM2_to_FinValidCode.lean`) sends a
two-counter machine to a code of a sentence that is finitely satisfiable iff the machine halts
(`cm2_reducesto_finSatCode_spec`), and is primitive recursive (`machineCode_prim`). Halting of
two-counter machines is halting-hard (`CM2.fromHalt`), so finite satisfiability is
(`FinValid.finSatFromHalt`). Negation (`notC`, `Reductions/FinSat_to_FinValid.lean`) reduces
finite satisfiability to the complement of finite validity, so that complement is halting-hard
(`FinValid.complFromHalt`), and finite validity is undecidable (`FinValid.not_computablePred`).
The synthetic results are in `SynthHardness.lean`.

## Main statements

* `FinValid.finSatFromHalt`: finite satisfiability of sentences is halting-hard.
* By `halt_results`: `FinValid.FinSat.haltHard`, `FinValid.FinSat.not_computablePred`,
  `FinValid.FinSat.not_machineDecidable`.
* `FinValid.complFromHalt`: the complement of finite validity is halting-hard.
* By `halt_results`: `FinValid.Compl.haltHard`, `FinValid.Compl.not_computablePred`,
  `FinValid.Compl.not_machineDecidable`.
* `FinValid.not_computablePred`, `FinValid.not_machineDecidable`: **Trakhtenbrot's theorem**.
  Finite validity of first-order sentences is undecidable, and no Turing machine decides it under
  any computable encoding of codes.

## References

* [B. A. Trakhtenbrot, *The impossibility of an algorithm for the decision problem for finite
  models*][Trakhtenbrot1950]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
* [D. Kirst, D. Larchey-Wendling, *Trakhtenbrot's theorem in Coq: finite model theory through the
  constructive lens*][KirstLarcheyWendling2022]
-/

namespace DiagonaLean.FinValid

open DiagonaLean.FinValid.Reduction DiagonaLean.Foundations.Computability
  DiagonaLean.Synthetic.Definitions

/-- **Finite satisfiability is halting-hard** (Trakhtenbrot 1950): halting of two-counter
machines is (`CM2.fromHalt`), and `machineCode` reduces it to finite satisfiability of the
sentences of codes and is primitive recursive. -/
def finSatFromHalt : HaltReduction fun c : FormulaCode => FinitelySatisfiable c.toSentence := by
  hard_reduce_from CM2.fromHalt with machineCode using cm2_reducesto_finSatCode_spec

halt_results FinSat for (fun c : FormulaCode => FinitelySatisfiable c.toSentence)
  from finSatFromHalt

/-- **The complement of finite validity is halting-hard** (Trakhtenbrot 1950): finite
satisfiability is (`finSatFromHalt`), and negation reduces it to the complement of finite
validity and is primitive recursive. -/
def complFromHalt :
    HaltReduction (Complement fun c : FormulaCode => FinitelyValid c.toSentence) := by
  hard_reduce_from finSatFromHalt with notC using finSatCode_reducesto_compl_finValidCode_spec

halt_results Compl for (Complement fun c : FormulaCode => FinitelyValid c.toSentence)
  from complFromHalt

/-- **Trakhtenbrot's theorem.** Validity of first-order sentences on the class of finite nonempty
structures, on codes of sentences, is undecidable: a decider for it would decide its complement.
-/
@[undecHardness] theorem not_computablePred :
    Undecidable fun c : FormulaCode => FinitelyValid c.toSentence :=
  fun h => Compl.not_computablePred h.not

/-- **Trakhtenbrot's theorem, for machines.** No Turing machine decides finite validity of
first-order sentences under any computable encoding of codes. -/
theorem not_machineDecidable {enc : FormulaCode → List Bool} (henc : Computable enc) :
    ¬ MachineDecidable enc fun c : FormulaCode => FinitelyValid c.toSentence :=
  not_machineDecidable_of_not_computablePred henc not_computablePred

end DiagonaLean.FinValid
