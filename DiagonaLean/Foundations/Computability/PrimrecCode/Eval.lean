/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Computability.Primrec.Basic
public import DiagonaLean.Foundations.Computability.PrimrecCode.Basic
public import DiagonaLean.Foundations.Computability.DerivePrimcodable
public import DiagonaLean.Foundations.Computability.PrimrecRec

@[expose] public section

/-! # Primitive recursive programs compute exactly the primitive recursive functions

Every program computes a primitive recursive function (`PrimrecCode.eval_primrec`), and every
primitive recursive function has a program (`PrimrecCode.exists_eval_eq`), so
`Nat.Primrec f ↔ ∃ c, c.eval = f` (`PrimrecCode.nat_primrec_iff`): the programs are Mathlib's
primitive recursive functions, as data. Programs are `Primcodable` (`derive_primcodable`), with
primitive recursive constructors, and `const` is primitive recursive (`PrimrecCode.const_primrec`).
`const m` computes the constant `m` and `ident` the identity, so
`comp c (pair (const m) ident)` computes `k ↦ c.eval (Nat.pair m k)` (`PrimrecCode.eval_fix`): the
program `c` with first argument `m`.

## Main statements

* `PrimrecCode.nat_primrec_iff`: programs compute exactly the primitive recursive functions.
* `PrimrecCode.eval_primrec`, `PrimrecCode.exists_eval_eq`: the two directions.
* `PrimrecCode.eval_fix`: a program with its first argument fixed.
-/

derive_primcodable DiagonaLean.Foundations.Computability.PrimrecCode

namespace DiagonaLean.Foundations.Computability.PrimrecCode

/-- Every program computes a primitive recursive function. -/
theorem nat_primrec_eval (c : PrimrecCode) : Nat.Primrec c.eval := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | pair _ _ hf hg => exact .pair hf hg
  | comp f g hf hg => exact Nat.Primrec.comp (f := f.eval) (g := g.eval) hf hg
  | prec _ _ hf hg => exact .prec hf hg

/-- Every program computes a primitive recursive function. -/
theorem eval_primrec (c : PrimrecCode) : Primrec c.eval :=
  Primrec.nat_iff.mpr c.nat_primrec_eval

/-- Every primitive recursive function on `ℕ` has a program. -/
theorem exists_eval_eq {f : ℕ → ℕ} (hf : Nat.Primrec f) : ∃ c : PrimrecCode, c.eval = f := by
  induction hf with
  | zero => exact ⟨zero, rfl⟩
  | succ => exact ⟨succ, rfl⟩
  | left => exact ⟨left, rfl⟩
  | right => exact ⟨right, rfl⟩
  | pair _ _ hf hg =>
    obtain ⟨f, rfl⟩ := hf
    obtain ⟨g, rfl⟩ := hg
    exact ⟨pair f g, rfl⟩
  | comp _ _ hf hg =>
    obtain ⟨f, rfl⟩ := hf
    obtain ⟨g, rfl⟩ := hg
    exact ⟨comp f g, rfl⟩
  | prec _ _ hf hg =>
    obtain ⟨f, rfl⟩ := hf
    obtain ⟨g, rfl⟩ := hg
    exact ⟨prec f g, rfl⟩

/-- **Programs compute exactly the primitive recursive functions.** -/
theorem nat_primrec_iff {f : ℕ → ℕ} : Nat.Primrec f ↔ ∃ c : PrimrecCode, c.eval = f :=
  ⟨exists_eval_eq, fun ⟨c, hc⟩ => hc ▸ c.nat_primrec_eval⟩

/-- `const m` computes the constant `m`. -/
@[simp] theorem eval_const (m n : ℕ) : (const m).eval n = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [const, eval, ih]

/-- `ident` computes the identity. -/
@[simp] theorem eval_ident (n : ℕ) : ident.eval n = n := by
  simp [ident, eval]

/-- `comp c (pair (const m) ident)` is `c` with first argument `m`. -/
theorem eval_fix (c : PrimrecCode) (m k : ℕ) :
    (comp c (pair (const m) ident)).eval k = c.eval (Nat.pair m k) := by
  simp [eval]

/-- `const` is primitive recursive. -/
@[fun_prop] theorem const_primrec : Primrec const := by
  primrec_rec

end DiagonaLean.Foundations.Computability.PrimrecCode
