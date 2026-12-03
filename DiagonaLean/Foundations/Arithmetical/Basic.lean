/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import Mathlib.Computability.Halting

@[expose] public section

/-! # The arithmetical hierarchy

A predicate on a `Primcodable` type is `Σ₀` and `Π₀` when it is computable. It is `Σₖ₊₁`
(`IsSigma (k + 1)`) when it is the projection `a ↦ ∃ n, q (a, n)` of a `Πₖ` predicate `q`, and it
is `Πₖ` (`IsPi k`) when its complement is `Σₖ`. So a `Σₖ` predicate is `k` alternating unbounded
quantifiers over natural numbers, starting with `∃`, in front of a computable predicate; `Σ₁` is
recursively enumerable and `Π₁` co-recursively enumerable.

Hardness for a level `k + 1` is many-one reducibility from a fixed predicate of that level
(`Hardness.lean`). That predicate is `UniversalSigma (k + 1)`, on pairs of a code of a partial
recursive function (Mathlib's `Nat.Partrec.Code`) and an input. `UniversalSigma 0 (c, y)`, with
`y = Nat.pair x s`, says that `Code.evaln s c x = none`: `c` has not converged on `x` within `s`
steps, or `x ≥ s`. `UniversalSigma (k + 1) (c, x)` says that `UniversalSigma k (c, Nat.pair x n)`
fails for some `n`. Unfolded, `UniversalSigma 1 (c, x)` says that `c` converges on `x`, and
`UniversalSigma (k + 1)` puts `k` alternating quantifiers in front of it. Every `Σₖ₊₁` predicate
reduces to `UniversalSigma (k + 1)` (`Universal.lean`). `UniversalPi k` is its complement.
`UniversalSigma 0` is computable, so hardness for level 0 is degenerate.

To audit the definitions, read `IsSigma`, `IsPi`, `UniversalSigma` and `UniversalPi`, and their
unfoldings `isSigma_zero_iff`, `isSigma_succ_iff` and `isPi_iff`, which hold by `Iff.rfl`; they are
pinned in `test/HeadlineTest.lean`.

## Main definitions

* `IsSigma`, `IsPi`: the levels of the arithmetical hierarchy.
* `UniversalSigma`, `UniversalPi`: the predicates that hardness for a level reduces from.

## Main statements

* `isSigma_zero_iff`, `isSigma_succ_iff`, `isPi_iff`: the definitions unfolded, by `Iff.rfl`.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability* (1967), Section 14.1
-/

namespace DiagonaLean.Foundations.Arithmetical

open Nat.Partrec (Code)

universe u

/-- **The `Σₖ` predicates.** `IsSigma 0 p` says that `p` is computable, and `IsSigma (k + 1) p`
says that `p a ↔ ∃ n, q (a, n)` for a predicate `q` whose complement is `Σₖ`. -/
def IsSigma : ℕ → {α : Type u} → [Primcodable α] → (α → Prop) → Prop
  | 0, _, _, p => ComputablePred p
  | k + 1, α, _, p => ∃ q : α × ℕ → Prop, IsSigma k (fun x => ¬ q x) ∧ ∀ a, p a ↔ ∃ n, q (a, n)

/-- **The `Πₖ` predicates.** `IsPi k p` says that the complement of `p` is `Σₖ`. -/
def IsPi (k : ℕ) {α : Type u} [Primcodable α] (p : α → Prop) : Prop :=
  IsSigma k fun a => ¬ p a

/-- **The universal `Σₖ` predicate.** `UniversalSigma 0 (c, y)` says that `Code.evaln s c x = none`,
where `y = Nat.pair x s`: the code `c` has not converged on `x` within `s` steps, or `x ≥ s`.
`UniversalSigma (k + 1) (c, x)` says that `UniversalSigma k (c, Nat.pair x n)` fails for some
`n`. -/
def UniversalSigma : ℕ → Code × ℕ → Prop
  | 0, y => Code.evaln y.2.unpair.2 y.1 y.2.unpair.1 = none
  | k + 1, y => ∃ n, ¬ UniversalSigma k (y.1, Nat.pair y.2 n)

/-- **The universal `Πₖ` predicate.** `UniversalPi k y` says that `UniversalSigma k y` fails. -/
def UniversalPi (k : ℕ) (y : Code × ℕ) : Prop := ¬ UniversalSigma k y

/-- `p` is `Σ₀` iff it is computable. -/
theorem isSigma_zero_iff {α : Type u} [Primcodable α] {p : α → Prop} :
    IsSigma 0 p ↔ ComputablePred p := Iff.rfl

/-- `p` is `Σₖ₊₁` iff `p a ↔ ∃ n, q (a, n)` for a `Πₖ` predicate `q`. -/
theorem isSigma_succ_iff {k : ℕ} {α : Type u} [Primcodable α] {p : α → Prop} :
    IsSigma (k + 1) p ↔ ∃ q : α × ℕ → Prop, IsPi k q ∧ ∀ a, p a ↔ ∃ n, q (a, n) := Iff.rfl

/-- `p` is `Πₖ` iff its complement is `Σₖ`. -/
theorem isPi_iff {k : ℕ} {α : Type u} [Primcodable α] {p : α → Prop} :
    IsPi k p ↔ IsSigma k fun a => ¬ p a := Iff.rfl

end DiagonaLean.Foundations.Arithmetical
