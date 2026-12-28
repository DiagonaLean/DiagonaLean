/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.IntPrim

@[expose] public section

/-! # Definition by cases on an integer

`Int.primrec_of_eqns` is the principle that `primrec_auto` uses for a `match` on an integer, where
this file is imported. It is apart from `CoreTypes.lean` so that a file that needs no integers does
not import `IntPrim.lean`. -/

open DiagonaLean.Foundations.Computability in
/-- **Definition by cases on an integer.** -/
theorem Int.primrec_of_eqns {α σ : Type*} [Primcodable α] [Primcodable σ] {f : α → ℤ → σ}
    (s t : α → ℕ → σ) (hs : ∀ a n, f a (.ofNat n) = s a n) (ht : ∀ a n, f a (.negSucc n) = t a n)
    (hsp : Primrec fun p : α × ℕ => s p.1 p.2) (htp : Primrec fun p : α × ℕ => t p.1 p.2) :
    Primrec₂ f := by
  have h : Primrec fun p : α × ℤ => if 0 ≤ p.2 then s p.1 p.2.toNat else
      t p.1 (p.2.natAbs - 1) := by fun_prop
  refine h.of_eq fun p => ?_
  rcases p with ⟨a, n | n⟩
  · simp [← hs]
  · simp [← ht, Int.negSucc_not_nonneg]
