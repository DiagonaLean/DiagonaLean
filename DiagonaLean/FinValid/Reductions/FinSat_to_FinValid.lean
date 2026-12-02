/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.Code
public import DiagonaLean.Synthetic.Definitions
public import DiagonaLean.Foundations.Computability.DerivePrimrec

@[expose] public section

/-! # Finite satisfiability reduces to the complement of finite validity

A sentence `φ` is finitely satisfiable iff its negation `negate φ` is not finitely valid
(`not_finitelyValid_not_iff`). On codes, `notC c` is a code of the negation of the sentence of `c`
(`toSentence_notC`), and it is primitive recursive (`notC_prim`).

## Main statements

* `finSat_reducesto_compl_finValid_spec`: negation reduces finite satisfiability to the
  complement of finite validity.
* `finSatCode_reducesto_compl_finValidCode_spec`: the same on codes, by `notC`.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
-/

namespace DiagonaLean.FinValid.Reduction

open DiagonaLean.Synthetic.Definitions

/-- **The reduction.** `negate φ` is the negation of the sentence `φ`. -/
def negate (φ : language.Sentence) : language.Sentence := φ.not

/-- `negate` witnesses the reduction from finite satisfiability to the complement of finite
validity. -/
theorem finSat_reducesto_compl_finValid_spec :
    FinitelySatisfiable ⪯_s[negate] Complement DecisionProblem :=
  fun φ => (not_finitelyValid_not_iff φ).symm

/-- **The reduction on codes.** `notC φ` is the code `φ → ⊥` of the negation. -/
def notC (φ : FormulaCode) : FormulaCode := .imp φ .falsum

/-- `notC c` describes the negation of the sentence of `c`. -/
theorem toSentence_notC (c : FormulaCode) : (notC c).toSentence = negate c.toSentence := rfl

derive_primrec notC

/-- `notC` witnesses the reduction from finite satisfiability of the sentences of codes to the
complement of their finite validity. -/
theorem finSatCode_reducesto_compl_finValidCode_spec :
    (fun c : FormulaCode => FinitelySatisfiable c.toSentence) ⪯_s[notC]
      Complement fun c : FormulaCode => FinitelyValid c.toSentence :=
  fun c => finSat_reducesto_compl_finValid_spec c.toSentence

end DiagonaLean.FinValid.Reduction
