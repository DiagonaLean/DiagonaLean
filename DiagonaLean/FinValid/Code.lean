/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.Basic
public import DiagonaLean.Foundations.Computability.DerivePrimcodable

@[expose] public section

/-! # Codes of first-order sentences

Mathlib gives first-order formulas no `Primcodable` instance, so computability statements about
sentences are stated on codes. A term code (`TermCode`) is a variable or a function symbol applied
to a list of term codes; a formula code (`FormulaCode`) is built from `⊥`, equality, a relation
symbol applied to a list of term codes, implication and universal quantification, the
constructors of Mathlib's `BoundedFormula`. Both are `Primcodable` by `derive_primcodable`.

`FormulaCode.toBounded c n` is the formula with `n` bound variables that the code `c` describes,
and `FormulaCode.toSentence c` the sentence. A symbol applied to `k` arguments is the symbol of
arity `k` with the same index. A variable `i` stands for the bound variable `&i`; out of range, it
stands for the constant symbol `0`; this convention only makes the translation total. Every
sentence has a code (`toSentence_surjective`), so the problem on codes asks about every sentence.

## Main definitions

* `TermCode`, `FormulaCode`: codes of terms and formulas.
* `FormulaCode.toSentence`: the sentence a code describes.

## Main statements

* `FormulaCode.toSentence_surjective`: every sentence has a code.
-/

namespace DiagonaLean.FinValid

/-- A code of a first-order term: a variable, or a function symbol applied to codes of terms. -/
inductive TermCode where
  /-- The variable with index `i`. -/
  | var (i : ℕ)
  /-- The function symbol with index `f`, applied to the terms `args`. -/
  | func (f : ℕ) (args : List TermCode)

/-- A code of a first-order formula, with the constructors of Mathlib's `BoundedFormula`. -/
inductive FormulaCode where
  /-- Falsity. -/
  | falsum
  /-- The equation `t = u`. -/
  | equal (t u : TermCode)
  /-- The relation symbol with index `r`, applied to the terms `args`. -/
  | rel (r : ℕ) (args : List TermCode)
  /-- The implication `φ → ψ`. -/
  | imp (φ ψ : FormulaCode)
  /-- The universal quantification of the variable after those already bound. -/
  | all (φ : FormulaCode)
  deriving Inhabited

end DiagonaLean.FinValid

derive_primcodable DiagonaLean.FinValid.TermCode

derive_primcodable DiagonaLean.FinValid.FormulaCode

namespace DiagonaLean.FinValid

open FirstOrder Language

mutual

/-- `t.toTerm n` is the term with `n` bound variables that the code `t` describes. A variable out
of range stands for the constant symbol `0`, which only makes the translation total. -/
def TermCode.toTerm (n : ℕ) : TermCode → language.Term (Empty ⊕ Fin n)
  | .var i => if h : i < n then &⟨i, h⟩ else Term.func (l := 0) (0 : ℕ) Fin.elim0
  | .func f args => Term.func (l := args.length) f (TermCode.toTerms n args)

/-- `TermCode.toTerms n args` are the terms that the codes `args` describe. -/
def TermCode.toTerms (n : ℕ) :
    (args : List TermCode) → Fin args.length → language.Term (Empty ⊕ Fin n)
  | [] => Fin.elim0
  | a :: as => Fin.cons (a.toTerm n) (TermCode.toTerms n as)

end

/-- `c.toBounded n` is the formula with `n` bound variables that the code `c` describes. -/
def FormulaCode.toBounded : FormulaCode → (n : ℕ) → language.BoundedFormula Empty n
  | .falsum, _ => .falsum
  | .equal t u, n => .equal (t.toTerm n) (u.toTerm n)
  | .rel r args, n => .rel (l := args.length) r (TermCode.toTerms n args)
  | .imp φ ψ, n => .imp (φ.toBounded n) (ψ.toBounded n)
  | .all φ, n => .all (φ.toBounded (n + 1))

/-- `c.toSentence` is the sentence that the code `c` describes. -/
def FormulaCode.toSentence (c : FormulaCode) : language.Sentence := c.toBounded 0

/-! ### Every sentence has a code -/

/-- `termToCode t` is a code of the term `t`. -/
def termToCode {n : ℕ} : language.Term (Empty ⊕ Fin n) → TermCode
  | .var (.inl e) => e.elim
  | .var (.inr i) => .var i
  | .func f ts => .func f (List.ofFn fun i => termToCode (ts i))

/-- `formulaToCode φ` is a code of the formula `φ`. -/
def formulaToCode : {n : ℕ} → language.BoundedFormula Empty n → FormulaCode
  | _, .falsum => .falsum
  | _, .equal t u => .equal (termToCode t) (termToCode u)
  | _, .rel r ts => .rel r (List.ofFn fun i => termToCode (ts i))
  | _, .imp φ ψ => .imp (formulaToCode φ) (formulaToCode ψ)
  | _, .all φ => .all (formulaToCode φ)

/-- The `i`-th term of `TermCode.toTerms n args` is the term of the `i`-th code. -/
theorem TermCode.toTerms_apply (n : ℕ) :
    ∀ (args : List TermCode) (i : Fin args.length), TermCode.toTerms n args i = args[i].toTerm n
  | [], i => i.elim0
  | a :: as, i =>
    Fin.cases (motive := fun i => TermCode.toTerms n (a :: as) i = (a :: as)[i].toTerm n) rfl
      (fun k => TermCode.toTerms_apply n as k) i

/-- A function symbol applied to the same arguments at equal arities gives the same term. -/
theorem func_congr {n l l' : ℕ} (h : l = l') (f : ℕ)
    (ts : Fin l → language.Term (Empty ⊕ Fin n)) (ts' : Fin l' → language.Term (Empty ⊕ Fin n))
    (hts : ∀ i, ts i = ts' (i.cast h)) :
    Term.func (L := language) (l := l) f ts = Term.func (l := l') f ts' := by
  subst h
  exact congrArg _ (funext hts)

/-- A relation symbol applied to the same arguments at equal arities gives the same formula. -/
theorem rel_congr {n l l' : ℕ} (h : l = l') (r : ℕ)
    (ts : Fin l → language.Term (Empty ⊕ Fin n)) (ts' : Fin l' → language.Term (Empty ⊕ Fin n))
    (hts : ∀ i, ts i = ts' (i.cast h)) :
    BoundedFormula.rel (L := language) (l := l) r ts = BoundedFormula.rel (l := l') r ts' := by
  subst h
  exact congrArg _ (funext hts)

/-- The code of a term describes it. -/
theorem toTerm_termToCode {n : ℕ} (t : language.Term (Empty ⊕ Fin n)) :
    (termToCode t).toTerm n = t := by
  induction t with
  | var a =>
    rcases a with e | i
    · exact e.elim
    · simp [termToCode, TermCode.toTerm]
  | func f ts ih =>
    simp only [termToCode, TermCode.toTerm]
    exact func_congr List.length_ofFn f _ _ fun i => by
      simp only [TermCode.toTerms_apply, Fin.getElem_fin, List.getElem_ofFn]
      exact ih _

/-- The code of a formula describes it. -/
theorem toBounded_formulaToCode {n : ℕ} (φ : language.BoundedFormula Empty n) :
    (formulaToCode φ).toBounded n = φ := by
  induction φ with
  | falsum => rfl
  | equal t u => simp only [formulaToCode, FormulaCode.toBounded, toTerm_termToCode]
  | rel r ts =>
    simp only [formulaToCode, FormulaCode.toBounded]
    exact rel_congr List.length_ofFn r _ _ fun i => by
      simp only [TermCode.toTerms_apply, Fin.getElem_fin, List.getElem_ofFn]
      exact toTerm_termToCode _
  | imp φ ψ ihφ ihψ => simp only [formulaToCode, FormulaCode.toBounded, ihφ, ihψ]
  | all φ ih => simp only [formulaToCode, FormulaCode.toBounded, ih]

/-- **Every sentence has a code.** -/
theorem FormulaCode.toSentence_surjective : Function.Surjective FormulaCode.toSentence :=
  fun φ => ⟨formulaToCode φ, toBounded_formulaToCode φ⟩

end DiagonaLean.FinValid
