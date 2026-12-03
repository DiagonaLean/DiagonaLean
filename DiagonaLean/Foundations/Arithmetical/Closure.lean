/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import Mathlib.Computability.Reduce
public import DiagonaLean.Foundations.Arithmetical.Basic
public import DiagonaLean.Foundations.Computability.Prim

@[expose] public section

/-! # Closure properties of the arithmetical hierarchy

Each level is closed under computable preimages (`IsSigma.comp`, `IsPi.comp`), hence under many-one
reducibility (`IsSigma.of_manyOneReducible`, `IsPi.of_manyOneReducible`). The `Σₖ₊₁` predicates are
closed under `∃` and the `Πₖ₊₁` predicates under `∀` (`IsSigma.exists`, `IsPi.forall`); `∃` in front
of a `Πₖ` predicate gives a `Σₖ₊₁` predicate and `∀` in front of a `Σₖ` predicate a `Πₖ₊₁`
predicate (`IsPi.exists`, `IsSigma.forall`). The quantified predicate is curried,
`q : α → ℕ → Prop`, so that `apply` finds it. Each level is closed under `∧` and `∨`
(`IsSigma.and`, `IsSigma.or`, `IsPi.and`, `IsPi.or`). A `Σₖ` or `Πₖ` predicate is both `Σₖ₊₁` and
`Πₖ₊₁` (`IsSigma.isSigma_succ`, `IsSigma.isPi_succ`, `IsPi.isSigma_succ`, `IsPi.isPi_succ`), so the
levels increase (`IsSigma.mono`, `IsPi.mono`), and a computable predicate is in every level
(`isSigma_of_computablePred`, `isPi_of_computablePred`).

## Main statements

* `IsSigma.comp`, `IsSigma.of_manyOneReducible`: closure under computable preimages and many-one
  reducibility.
* `IsSigma.exists`, `IsPi.forall`, `IsPi.exists`, `IsSigma.forall`: quantifiers over `ℕ`.
* `IsSigma.and`, `IsSigma.or`, `IsPi.and`, `IsPi.or`: closure under `∧` and `∨`.
* `IsSigma.isSigma_succ`, `IsSigma.isPi_succ`, `IsPi.isSigma_succ`, `IsPi.isPi_succ`: each level
  is included in both levels above it.
* `isSigma_of_computablePred`, `isPi_of_computablePred`: computable predicates are in every level.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability* (1967), Section 14.1
-/

namespace DiagonaLean.Foundations.Arithmetical

variable {k : ℕ} {α : Type*} [Primcodable α] {β : Type*} [Primcodable β]

/-- `p` is `Π₀` iff it is computable. -/
theorem isPi_zero_iff {p : α → Prop} : IsPi 0 p ↔ ComputablePred p :=
  ⟨fun h => h.not.of_eq fun _ => not_not, ComputablePred.not⟩

/-- If `p` is `Σₖ` and has the same instances as `p'`, then `p'` is `Σₖ`. -/
theorem IsSigma.of_iff {p p' : α → Prop} (h : IsSigma k p) (H : ∀ a, p a ↔ p' a) :
    IsSigma k p' :=
  (funext fun a => propext (H a) : p = p') ▸ h

/-- If `p` is `Πₖ` and has the same instances as `p'`, then `p'` is `Πₖ`. -/
theorem IsPi.of_iff {p p' : α → Prop} (h : IsPi k p) (H : ∀ a, p a ↔ p' a) : IsPi k p' :=
  (funext fun a => propext (H a) : p = p') ▸ h

/-- `p` is `Σₖ` iff its complement is `Πₖ`. -/
theorem isSigma_iff_isPi_not {p : α → Prop} : IsSigma k p ↔ IsPi k fun a => ¬ p a :=
  ⟨fun h => h.of_iff fun _ => not_not.symm, fun h => IsSigma.of_iff h fun _ => not_not⟩

/-- **The `Σₖ` predicates are closed under computable preimages.** -/
theorem IsSigma.comp {p : α → Prop} {f : β → α} (hf : Computable f) (h : IsSigma k p) :
    IsSigma k fun b => p (f b) := by
  induction k generalizing α β with
  | zero =>
    obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 h
    exact ComputablePred.computable_iff.2 ⟨fun b => g (f b), hg.comp hf, rfl⟩
  | succ k ih =>
    obtain ⟨q, hq, hpq⟩ := h
    exact ⟨fun x => q (f x.1, x.2),
      ih (by fun_prop) hq, fun b => hpq (f b)⟩

/-- **The `Πₖ` predicates are closed under computable preimages.** -/
theorem IsPi.comp {p : α → Prop} {f : β → α} (hf : Computable f) (h : IsPi k p) :
    IsPi k fun b => p (f b) :=
  IsSigma.comp (p := fun a => ¬ p a) hf h

/-- **If `q` many-one reduces to a `Σₖ` predicate, then `q` is `Σₖ`.** -/
theorem IsSigma.of_manyOneReducible {p : α → Prop} {q : β → Prop} (hqp : ManyOneReducible q p)
    (h : IsSigma k p) : IsSigma k q :=
  let ⟨_, hf, hfq⟩ := hqp
  (h.comp hf).of_iff fun b => (hfq b).symm

/-- **If `q` many-one reduces to a `Πₖ` predicate, then `q` is `Πₖ`.** -/
theorem IsPi.of_manyOneReducible {p : α → Prop} {q : β → Prop} (hqp : ManyOneReducible q p)
    (h : IsPi k p) : IsPi k q :=
  let ⟨_, hf, hfq⟩ := hqp
  (h.comp hf).of_iff fun b => (hfq b).symm

/-- **The `Σₖ₊₁` predicates are closed under `∃`**: two quantifiers `∃ n, ∃ m` contract to one over
`Nat.pair n m`. -/
theorem IsSigma.exists {q : α → ℕ → Prop} (h : IsSigma (k + 1) fun x : α × ℕ => q x.1 x.2) :
    IsSigma (k + 1) fun a => ∃ n, q a n := by
  obtain ⟨r, hr, hqr⟩ := h
  refine ⟨fun x => r ((x.1, x.2.unpair.1), x.2.unpair.2),
    IsSigma.comp (p := fun x => ¬ r x) (by fun_prop) hr,
    fun a => ⟨fun ⟨n, hn⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩⟩
  · obtain ⟨m, hm⟩ := (hqr (a, n)).1 hn
    exact ⟨Nat.pair n m, by simpa only [Nat.unpair_pair] using hm⟩
  · exact ⟨j.unpair.1, (hqr _).2 ⟨_, hj⟩⟩

/-- **The `Πₖ₊₁` predicates are closed under `∀`**, the complement of `IsSigma.exists`. -/
theorem IsPi.forall {q : α → ℕ → Prop} (h : IsPi (k + 1) fun x : α × ℕ => q x.1 x.2) :
    IsPi (k + 1) fun a => ∀ n, q a n :=
  (IsSigma.exists (q := fun a n => ¬ q a n) h).of_iff fun _ => not_forall.symm

/-- **`∃` in front of a `Πₖ` predicate gives a `Σₖ₊₁` predicate**, by the definition. -/
theorem IsPi.exists {q : α → ℕ → Prop} (h : IsPi k fun x : α × ℕ => q x.1 x.2) :
    IsSigma (k + 1) fun a => ∃ n, q a n :=
  ⟨fun x => q x.1 x.2, h, fun _ => Iff.rfl⟩

/-- **`∀` in front of a `Σₖ` predicate gives a `Πₖ₊₁` predicate**, the complement of
`IsPi.exists`. -/
theorem IsSigma.forall {q : α → ℕ → Prop} (h : IsSigma k fun x : α × ℕ => q x.1 x.2) :
    IsPi (k + 1) fun a => ∀ n, q a n :=
  (IsPi.exists (q := fun a n => ¬ q a n) (isSigma_iff_isPi_not.1 h)).of_iff fun _ =>
    not_forall.symm

/-- **If `p` and `p'` are `Σₖ`, then so are `p ∧ p'` and `p ∨ p'`.** For `k + 1`, the two
witnesses are read from one number, `Nat.pair n m`. -/
theorem IsSigma.and_or {p p' : α → Prop} (h : IsSigma k p) (h' : IsSigma k p') :
    IsSigma k (fun a => p a ∧ p' a) ∧ IsSigma k fun a => p a ∨ p' a := by
  induction k generalizing α with
  | zero =>
    obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 h
    obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 h'
    exact ⟨ComputablePred.computable_iff.2 ⟨fun a => f a && g a, by fun_prop, by funext a; simp⟩,
      ComputablePred.computable_iff.2 ⟨fun a => f a || g a, by fun_prop, by funext a; simp⟩⟩
  | succ k ih =>
    obtain ⟨q, hq, hpq⟩ := h
    obtain ⟨q', hq', hpq'⟩ := h'
    obtain ⟨hand, hor⟩ :=
      ih (IsSigma.comp (p := fun x => ¬ q x) (f := fun x : α × ℕ => (x.1, x.2.unpair.1))
          (by fun_prop) hq)
        (IsSigma.comp (p := fun x => ¬ q' x) (f := fun x : α × ℕ => (x.1, x.2.unpair.2))
          (by fun_prop) hq')
    refine ⟨⟨fun x => q (x.1, x.2.unpair.1) ∧ q' (x.1, x.2.unpair.2),
        hor.of_iff fun _ => not_and_or.symm, fun a => ?_⟩,
      ⟨fun x => q (x.1, x.2.unpair.1) ∨ q' (x.1, x.2.unpair.2),
        hand.of_iff fun _ => not_or.symm, fun a => ?_⟩⟩
    · simp only [hpq, hpq']
      refine ⟨fun ⟨⟨n, hn⟩, m, hm⟩ => ⟨Nat.pair n m, ?_⟩, fun ⟨j, hj, hj'⟩ => ⟨⟨_, hj⟩, _, hj'⟩⟩
      simpa only [Nat.unpair_pair] using And.intro hn hm
    · simp only [hpq, hpq']
      refine ⟨fun h => ?_, fun ⟨j, hj⟩ => hj.imp (fun hj => ⟨_, hj⟩) fun hj => ⟨_, hj⟩⟩
      rcases h with ⟨n, hn⟩ | ⟨m, hm⟩
      · exact ⟨Nat.pair n 0, Or.inl (by simpa only [Nat.unpair_pair] using hn)⟩
      · exact ⟨Nat.pair 0 m, Or.inr (by simpa only [Nat.unpair_pair] using hm)⟩

/-- **The `Σₖ` predicates are closed under `∧`.** -/
theorem IsSigma.and {p p' : α → Prop} (h : IsSigma k p) (h' : IsSigma k p') :
    IsSigma k fun a => p a ∧ p' a :=
  (h.and_or h').1

/-- **The `Σₖ` predicates are closed under `∨`.** -/
theorem IsSigma.or {p p' : α → Prop} (h : IsSigma k p) (h' : IsSigma k p') :
    IsSigma k fun a => p a ∨ p' a :=
  (h.and_or h').2

/-- **The `Πₖ` predicates are closed under `∧`**: the complement of `p ∧ p'` is a disjunction of
`Σₖ` predicates. -/
theorem IsPi.and {p p' : α → Prop} (h : IsPi k p) (h' : IsPi k p') :
    IsPi k fun a => p a ∧ p' a :=
  (IsSigma.or h h').of_iff fun _ => not_and_or.symm

/-- **The `Πₖ` predicates are closed under `∨`**: the complement of `p ∨ p'` is a conjunction of
`Σₖ` predicates. -/
theorem IsPi.or {p p' : α → Prop} (h : IsPi k p) (h' : IsPi k p') :
    IsPi k fun a => p a ∨ p' a :=
  (IsSigma.and h h').of_iff fun _ => not_or.symm

/-- **A `Πₖ` predicate is `Σₖ₊₁`**, by a vacuous quantifier. -/
theorem IsPi.isSigma_succ {p : α → Prop} (h : IsPi k p) : IsSigma (k + 1) p :=
  ⟨fun x => p x.1, h.comp (by fun_prop), fun _ => ⟨fun hp => ⟨0, hp⟩, fun ⟨_, hp⟩ => hp⟩⟩

/-- **A `Σₖ` predicate is `Πₖ₊₁`**: its complement is `Πₖ`, hence `Σₖ₊₁`. -/
theorem IsSigma.isPi_succ {p : α → Prop} (h : IsSigma k p) : IsPi (k + 1) p :=
  IsPi.isSigma_succ (isSigma_iff_isPi_not.1 h)

/-- **A `Σₖ` predicate is `Σₖ₊₁`.** -/
theorem IsSigma.isSigma_succ {p : α → Prop} (h : IsSigma k p) : IsSigma (k + 1) p := by
  induction k generalizing α with
  | zero => exact IsPi.isSigma_succ (ComputablePred.not h)
  | succ k ih =>
    obtain ⟨q, hq, hpq⟩ := h
    exact ⟨q, ih hq, hpq⟩

/-- **A `Πₖ` predicate is `Πₖ₊₁`.** -/
theorem IsPi.isPi_succ {p : α → Prop} (h : IsPi k p) : IsPi (k + 1) p :=
  IsSigma.isSigma_succ h

/-- The `Σ` levels increase. -/
theorem IsSigma.mono {m : ℕ} {p : α → Prop} (h : IsSigma k p) (hkm : k ≤ m) : IsSigma m p := by
  induction m, hkm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.isSigma_succ

/-- The `Π` levels increase. -/
theorem IsPi.mono {m : ℕ} {p : α → Prop} (h : IsPi k p) (hkm : k ≤ m) : IsPi m p :=
  IsSigma.mono h hkm

/-- **A computable predicate is in every `Σ` level.** -/
theorem isSigma_of_computablePred {p : α → Prop} (h : ComputablePred p) (k : ℕ) :
    IsSigma k p :=
  IsSigma.mono (k := 0) h k.zero_le

/-- **A computable predicate is in every `Π` level.** -/
theorem isPi_of_computablePred {p : α → Prop} (h : ComputablePred p) (k : ℕ) : IsPi k p :=
  isSigma_of_computablePred (ComputablePred.not h) k

end DiagonaLean.Foundations.Arithmetical
