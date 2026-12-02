/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import Mathlib.ModelTheory.Semantics
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

/-! # Validity of first-order sentences in finite structures

The syntax and semantics are Mathlib's: a sentence is a `FirstOrder.Language.Sentence` and
`M ⊨ φ` is `FirstOrder.Language.Sentence.Realize`. Cslib has no first-order logic.

The language is fixed (`language`): countably many function symbols and countably many relation
symbols of every arity, indexed by `ℕ`. A sentence uses finitely many symbols, so a sentence over
any language can be written over this one by renaming its symbols; this is not formalized here.
The answer depends on the language: over a language with only unary relation symbols and no
function symbols, finite validity is decidable (Kirst and Larchey-Wendling mechanise this).

A sentence is finitely valid (`FinitelyValid`) when it holds in every finite nonempty structure,
and finitely satisfiable (`FinitelySatisfiable`) when it holds in some. As in Mathlib's
`ModelType`, structures are nonempty. The problem (`DecisionProblem`) asks whether a sentence is
finitely valid; Trakhtenbrot's theorem says it is undecidable.

The structures range over `Type`. Every finite nonempty structure in `Type` is isomorphic to one
on `Fin n` with `0 < n`, so finite validity is truth in the structures on `Fin n`
(`finitelyValid_iff_fin`).

To audit the definition, read `language`, `FinitelyValid` and `FinitelySatisfiable`; they are
pinned in `test/HeadlineTest.lean`, with the meaning of codes (`FormulaCode.toBounded` in
`Code.lean`), on which the computability results are stated.

## Main definitions

* `language`: the first-order language with symbols of every arity indexed by `ℕ`.
* `FinitelyValid`, `FinitelySatisfiable`: truth in every, or in some, finite nonempty structure.
* `DecisionProblem`: the problem, on sentences.

## Main statements

* `decisionProblem_iff`: the problem is finite validity.
* `finitelyValid_iff_not_finitelySatisfiable_not`: `φ` is finitely valid iff `¬ φ` is not
  finitely satisfiable.
* `not_finitelyValid_not_iff`: `¬ φ` is not finitely valid iff `φ` is finitely satisfiable.
* `finitelyValid_iff_fin`: finite validity is truth in every structure on `Fin n`, `0 < n`.

## References

* [B. A. Trakhtenbrot, *The impossibility of an algorithm for the decision problem for finite
  models*][Trakhtenbrot1950]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
* [D. Kirst, D. Larchey-Wendling, *Trakhtenbrot's theorem in Coq: finite model theory through the
  constructive lens*][KirstLarcheyWendling2022]
-/

namespace DiagonaLean.FinValid

open FirstOrder Language

/-- `language` is the first-order language with countably many function symbols and countably many
relation symbols of every arity, the symbols of arity `n` indexed by `ℕ`. -/
def language : Language := ⟨fun _ => ℕ, fun _ => ℕ⟩

/-- **Finite validity.** The sentence `φ` holds in every finite nonempty structure. -/
def FinitelyValid (φ : language.Sentence) : Prop :=
  ∀ (M : Type) [language.Structure M] [Finite M] [Nonempty M], M ⊨ φ

/-- The sentence `φ` holds in some finite nonempty structure. -/
def FinitelySatisfiable (φ : language.Sentence) : Prop :=
  ∃ (M : Type) (_ : language.Structure M), Finite M ∧ Nonempty M ∧ M ⊨ φ

/-! ### The problem on instances, for the reductions and the computability statements -/

/-- The decision problem: is the first-order sentence `φ` finitely valid? -/
abbrev DecisionProblem : language.Sentence → Prop := FinitelyValid

/-- The problem is finite validity. -/
@[simp] theorem decisionProblem_iff (φ : language.Sentence) :
    DecisionProblem φ ↔ FinitelyValid φ := Iff.rfl

/-- `φ` is finitely valid iff its negation is not finitely satisfiable. -/
theorem finitelyValid_iff_not_finitelySatisfiable_not (φ : language.Sentence) :
    FinitelyValid φ ↔ ¬ FinitelySatisfiable φ.not := by
  simp only [FinitelyValid, FinitelySatisfiable, Sentence.realize_not, not_exists, not_and,
    not_not]

/-- `¬ φ` is not finitely valid iff `φ` is finitely satisfiable. -/
theorem not_finitelyValid_not_iff (φ : language.Sentence) :
    ¬ FinitelyValid φ.not ↔ FinitelySatisfiable φ := by
  rw [finitelyValid_iff_not_finitelySatisfiable_not, not_not]
  simp only [FinitelySatisfiable, Sentence.realize_not, not_not]

/-- `φ` is finitely valid iff it holds in every structure on `Fin n` with `0 < n`. -/
theorem finitelyValid_iff_fin (φ : language.Sentence) :
    FinitelyValid φ ↔ ∀ n, 0 < n → ∀ _ : language.Structure (Fin n), Fin n ⊨ φ := by
  refine ⟨fun h n hn _ => have : NeZero n := ⟨hn.ne'⟩; h (Fin n), fun h M _ _ _ => ?_⟩
  let e := Finite.equivFin M
  let := e.inducedStructure (L := language)
  have hn : 0 < Nat.card M := Nat.card_pos
  exact (StrongHomClass.realize_sentence (e.inducedStructureEquiv (L := language)) φ).2
    (h _ hn _)

end DiagonaLean.FinValid
