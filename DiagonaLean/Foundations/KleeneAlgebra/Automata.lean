/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.NAry
public import Mathlib.Tactic.Abel
public import DiagonaLean.Foundations.KleeneAlgebra.Doubled

@[expose] public section

/-! # Derivatives and finite-state terms

Without the induction axioms, derivatives exist only for some terms. A term is *derivable*
(Def 23) when it can be written `e = [e]₀ + Σₓ x δₓ(e)`; a *finite-state automaton* (Def 25) is a
finite set of terms containing `1`, closed under sums, whose elements have derivatives inside it.
"Closed under finite sums" is stated as `0 ∈ S` plus closure under `+`.

The file proves the derivative formulas of Lemma 24 and the closure properties of Lemma 26
(Section 5.1), without the effectivity claim. Each closure case also records an explicit upper
bound on the states of the automaton it builds (`FiniteStateLe`).

## References

* [A. Azevedo de Amorim, C. Zhang, M. Gaboardi][AmorimZhangGaboardi2024], Def 23, Lemma 24,
  Def 25, Lemma 26
-/

open scoped Computability

namespace DiagonaLean.Foundations.KleeneAlgebra

namespace TD

open FreePreKA

variable {A : Type*}

/-- `[0]₀ = 0`. -/
theorem nul_zero : nul (0 : TD A) = 0 := by
  unfold nul; rw [ite_eq_right not_nullable_zero]

/-- `[1]₀ = 1`. -/
theorem nul_one : nul (1 : TD A) = 1 := by
  unfold nul; rw [ite_eq_left nullable_one]

/-- `[x]₀ = 0` for every generator `x`. -/
theorem nul_of (x : A ⊕ A) : nul (of x : TD A) = 0 := by
  unfold nul; rw [ite_eq_right (not_nullable_of x)]

/-- `[e∗]₀ = 1`. -/
theorem nul_kstar (e : TD A) : nul e∗ = 1 := by
  unfold nul; rw [ite_eq_left (nullable_kstar e)]

/-- If `e` is not nullable then `[e]₀ = 0`. -/
theorem nul_eq_zero_of_not {e : TD A} (h : ¬ Nullable e) : nul e = 0 := by
  unfold nul; rw [ite_eq_right h]

/-- `[e]₀` is `0` or `1`. -/
theorem nul_eq_zero_or_one (e : TD A) : nul e = 0 ∨ nul e = 1 := by
  unfold nul; split_ifs <;> simp

variable [Fintype A]

/-- Definition 23: `δ` is a family of derivatives of `e`, i.e. `e = [e]₀ + Σₓ x δₓ`. -/
def HasDerivs (e : TD A) (δ : A ⊕ A → TD A) : Prop := e = nul e + ∑ x, of x * δ x

/-- **Lemma 24.** `0` has all derivatives `0`. -/
theorem hasDerivs_zero : HasDerivs (0 : TD A) 0 := by
  simp [HasDerivs, nul_zero]

/-- **Lemma 24.** `1` has all derivatives `0`. -/
theorem hasDerivs_one : HasDerivs (1 : TD A) 0 := by
  simp [HasDerivs, nul_one]

open Classical in
/-- **Lemma 24.** A generator `y` has derivative `1` at `y` and `0` elsewhere. -/
theorem hasDerivs_of (y : A ⊕ A) : HasDerivs (of y : TD A) (fun x => if x = y then 1 else 0) := by
  simp only [HasDerivs, nul_of, zero_add, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- **Lemma 24.** `δₓ(a + b) = δₓ(a) + δₓ(b)`. -/
theorem HasDerivs.add {a b : TD A} {δa δb : A ⊕ A → TD A} (ha : HasDerivs a δa)
    (hb : HasDerivs b δb) : HasDerivs (a + b) (δa + δb) := by
  unfold HasDerivs at *
  calc a + b = (nul a + ∑ x, of x * δa x) + (nul b + ∑ x, of x * δb x) := by rw [← ha, ← hb]
    _ = nul (a + b) + ∑ x, of x * (δa + δb) x := by
      simp only [nul_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

/-- **Lemma 24.** `δₓ(a b) = [a]₀ δₓ(b) + δₓ(a) b`. -/
theorem HasDerivs.mul {a b : TD A} {δa δb : A ⊕ A → TD A} (ha : HasDerivs a δa)
    (hb : HasDerivs b δb) : HasDerivs (a * b) (fun x => nul a * δb x + δa x * b) := by
  unfold HasDerivs at *
  have hnb : nul a * b = nul a * nul b + ∑ x, of x * (nul a * δb x) := by
    conv_lhs => rw [hb]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, (nul_commute a (of x)).eq, mul_assoc]
  calc a * b = nul a * b + ∑ x, of x * (δa x * b) := by
        conv_lhs => rw [ha]
        rw [add_mul, Finset.sum_mul]
        simp only [mul_assoc]
    _ = nul (a * b) + ∑ x, of x * (nul a * δb x + δa x * b) := by
        rw [hnb, nul_mul]
        simp only [mul_add, Finset.sum_add_distrib]
        abel

/-- **Lemma 24.** If `e` is not nullable, `δₓ(e∗) = δₓ(e) e∗`. -/
theorem HasDerivs.kstar {e : TD A} {δ : A ⊕ A → TD A} (he : HasDerivs e δ) (h0 : ¬ Nullable e) :
    HasDerivs e∗ (fun x => δ x * e∗) := by
  unfold HasDerivs at *
  rw [nul_kstar]
  conv_lhs => rw [kstar_unfold]
  congr 1
  rw [show e * e∗ = (nul e + ∑ x, of x * δ x) * e∗ from congrArg (· * e∗) he,
    nul_eq_zero_of_not h0, zero_add, Finset.sum_mul]
  simp only [mul_assoc]

/-- Definition 25: a finite-state automaton. -/
structure IsAutomaton (S : Finset (TD A)) : Prop where
  /-- `1` is a state. -/
  one_mem : 1 ∈ S
  /-- `0` is a state. -/
  zero_mem : 0 ∈ S
  /-- The states are closed under `+`. -/
  add_mem : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S
  /-- Every state has a family of derivatives that are states. -/
  deriv : ∀ e ∈ S, ∃ δ : A ⊕ A → TD A, (∀ x, δ x ∈ S) ∧ HasDerivs e δ

/-- `e` is a state of some finite-state automaton. -/
def FiniteState (e : TD A) : Prop := ∃ S : Finset (TD A), IsAutomaton S ∧ e ∈ S

namespace IsAutomaton

variable {S : Finset (TD A)} (hS : IsAutomaton S)
include hS

/-- An automaton is closed under finite sums. -/
theorem sum_mem {ι : Type*} (T : Finset ι) (f : ι → TD A) (hf : ∀ i ∈ T, f i ∈ S) :
    ∑ i ∈ T, f i ∈ S := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hS.zero_mem
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact hS.add_mem _ (hf i (by simp)) _ (ih fun j hj => hf j (by simp [hj]))

/-- `[e]₀` is a state of every automaton. -/
theorem nul_mem (e : TD A) : nul e ∈ S := by
  rcases nul_eq_zero_or_one e with h | h <;> rw [h]
  exacts [hS.zero_mem, hS.one_mem]

/-- If `a` is a state, so is `[e]₀ a`. -/
theorem nul_mul_mem (e : TD A) {a : TD A} (ha : a ∈ S) : nul e * a ∈ S := by
  rcases nul_eq_zero_or_one e with h | h <;> rw [h]
  exacts [by rw [zero_mul]; exact hS.zero_mem, by rw [one_mul]; exact ha]

end IsAutomaton

open Classical in
/-- The sum closure `S̄` of `P ∪ {1}`. -/
noncomputable def cl (P : Finset (TD A)) : Finset (TD A) :=
  (insert 1 P).powerset.image fun U => ∑ u ∈ U, u

omit [Fintype A] in
/-- By idempotence of `+`, a sum over `U ∪ V` is the sum over `U` plus the sum over `V`. -/
theorem sum_union_idem {ι : Type*} [DecidableEq ι] (U V : Finset ι) (f : ι → TD A) :
    ∑ i ∈ U ∪ V, f i = ∑ i ∈ U, f i + ∑ i ∈ V, f i := by
  rw [← Finset.sum_union_inter]
  refine le_antisymm (le_add_right le_rfl) (add_le le_rfl ?_)
  exact sum_le_of_forall _ _ fun i hi =>
    le_sum_of_mem f (Finset.mem_union_left V (Finset.mem_inter.1 hi).1)

open Classical in
omit [Fintype A] in
/-- `e ∈ cl P` iff `e` is the sum of some subset of `P ∪ {1}`. -/
theorem mem_cl_iff {P : Finset (TD A)} {e : TD A} :
    e ∈ cl P ↔ ∃ U ⊆ insert 1 P, ∑ u ∈ U, u = e := by
  simp [cl]

omit [Fintype A] in
/-- Every element of `P` lies in `cl P`. -/
theorem mem_cl_of_mem {P : Finset (TD A)} {e : TD A} (h : e ∈ P) : e ∈ cl P :=
  mem_cl_iff.2 ⟨{e}, by simp [h], Finset.sum_singleton _ _⟩

omit [Fintype A] in
/-- `1 ∈ cl P`. -/
theorem one_mem_cl (P : Finset (TD A)) : 1 ∈ cl P :=
  mem_cl_iff.2 ⟨{1}, by simp, Finset.sum_singleton _ _⟩

omit [Fintype A] in
/-- `0 ∈ cl P`. -/
theorem zero_mem_cl (P : Finset (TD A)) : 0 ∈ cl P :=
  mem_cl_iff.2 ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩

omit [Fintype A] in
/-- `cl P` is closed under `+`. -/
theorem add_mem_cl {P : Finset (TD A)} {a b : TD A} (ha : a ∈ cl P) (hb : b ∈ cl P) :
    a + b ∈ cl P := by
  classical
  obtain ⟨U, hU, rfl⟩ := mem_cl_iff.1 ha
  obtain ⟨V, hV, rfl⟩ := mem_cl_iff.1 hb
  exact mem_cl_iff.2 ⟨U ∪ V, Finset.union_subset hU hV, sum_union_idem U V id⟩

omit [Fintype A] in
/-- `cl P` is closed under finite sums. -/
theorem sum_mem_cl {P : Finset (TD A)} {ι : Type*} (T : Finset ι) (f : ι → TD A)
    (hf : ∀ i ∈ T, f i ∈ cl P) : ∑ i ∈ T, f i ∈ cl P := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_mem_cl P
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_cl (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- A pre-automaton: every element has derivatives that are sums of elements of `P ∪ {1}`. -/
def IsPreAutomaton (P : Finset (TD A)) : Prop :=
  ∀ e ∈ P, ∃ δ : A ⊕ A → TD A, (∀ x, δ x ∈ cl P) ∧ HasDerivs e δ

/-- Derivatives of a finite sum are the sums of the derivatives. -/
theorem hasDerivs_sum {ι : Type*} (T : Finset ι) (f : ι → TD A) (δ : ι → A ⊕ A → TD A)
    (h : ∀ i ∈ T, HasDerivs (f i) (δ i)) :
    HasDerivs (∑ i ∈ T, f i) (fun x => ∑ i ∈ T, δ i x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasDerivs_zero
  | insert i T hi ih =>
    have := (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
    rw [Finset.sum_insert hi]
    convert this using 1
    funext x
    rw [Finset.sum_insert hi]; rfl

/-- The sum closure of a pre-automaton is an automaton. -/
theorem IsPreAutomaton.cl {P : Finset (TD A)} (hP : IsPreAutomaton P) : IsAutomaton (cl P) where
  one_mem := one_mem_cl P
  zero_mem := zero_mem_cl P
  add_mem _ ha _ hb := add_mem_cl ha hb
  deriv e he := by
    classical
    obtain ⟨U, hU, rfl⟩ := mem_cl_iff.1 he
    have hd : ∀ u ∈ insert 1 P, ∃ δ : A ⊕ A → TD A, (∀ x, δ x ∈ TD.cl P) ∧ HasDerivs u δ := by
      intro u hu
      by_cases huP : u ∈ P
      · exact hP u huP
      · rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact ⟨0, fun _ => zero_mem_cl P, hasDerivs_one⟩
        · exact absurd hu huP
    choose! δ hδS hδ using hd
    exact ⟨fun x => ∑ u ∈ U, δ u x,
      fun x => sum_mem_cl U _ fun u hu => hδS u (hU hu) x,
      hasDerivs_sum U id δ fun u hu => hδ u (hU hu)⟩

/-- `e` is a state of an automaton all of whose states lie below `b`. -/
def FiniteStateLe (e b : TD A) : Prop := ∃ S : Finset (TD A), IsAutomaton S ∧ e ∈ S ∧ ∀ x ∈ S, x ≤ b

omit [Fintype A] in
/-- If every element of `P` lies below `b`, every element of `cl P` lies below `1 + b`. -/
theorem cl_le {P : Finset (TD A)} {b : TD A} (h : ∀ p ∈ P, p ≤ b) : ∀ x ∈ cl P, x ≤ 1 + b := by
  classical
  intro x hx
  obtain ⟨U, hU, rfl⟩ := mem_cl_iff.1 hx
  refine sum_le_of_forall _ _ fun u hu => ?_
  rcases Finset.mem_insert.1 (hU hu) with rfl | hu
  · exact le_add_right le_rfl
  · exact le_add_left (h u hu)

namespace FiniteStateLe

/-- The bound in `FiniteStateLe` can be raised. -/
theorem mono {e b b' : TD A} (h : FiniteStateLe e b) (hb : b ≤ b') : FiniteStateLe e b' := by
  obtain ⟨S, hS, heS, hSb⟩ := h
  exact ⟨S, hS, heS, fun x hx => (hSb x hx).trans hb⟩

/-- An element of a pre-automaton bounded by `b` is a state of an automaton bounded by `1 + b`. -/
theorem of_preAutomaton {P : Finset (TD A)} (hP : IsPreAutomaton P) {e b : TD A} (he : e ∈ P)
    (hb : ∀ p ∈ P, p ≤ b) : FiniteStateLe e (1 + b) :=
  ⟨cl P, hP.cl, mem_cl_of_mem he, cl_le hb⟩

/-- A bounded finite-state term is finite-state. -/
theorem toFiniteState {e b : TD A} (h : FiniteStateLe e b) : FiniteState e := by
  obtain ⟨S, hS, heS, -⟩ := h
  exact ⟨S, hS, heS⟩

/-- The empty set is a pre-automaton. -/
private theorem empty_pre : IsPreAutomaton (∅ : Finset (TD A)) :=
  fun _ h => absurd h (Finset.notMem_empty _)

/-- **Lemma 26.** `1` is finite-state with bound `1`. -/
theorem one : FiniteStateLe (1 : TD A) 1 := by
  have := cl_le (P := (∅ : Finset (TD A))) (b := 0) (fun _ h => absurd h (Finset.notMem_empty _))
  rw [add_zero] at this
  exact ⟨cl ∅, empty_pre.cl, one_mem_cl ∅, this⟩

/-- **Lemma 26.** `0` is finite-state with bound `1`. -/
theorem zero : FiniteStateLe (0 : TD A) 1 := by
  have := cl_le (P := (∅ : Finset (TD A))) (b := 0) (fun _ h => absurd h (Finset.notMem_empty _))
  rw [add_zero] at this
  exact ⟨cl ∅, empty_pre.cl, zero_mem_cl ∅, this⟩

/-- **Lemma 26.** A generator `y` is finite-state with bound `1 + y`. -/
theorem of (y : A ⊕ A) : FiniteStateLe (FreePreKA.of y : TD A) (1 + FreePreKA.of y) := by
  refine of_preAutomaton (P := {FreePreKA.of y}) ?_ (Finset.mem_singleton_self _)
    fun p hp => (Finset.mem_singleton.1 hp).le
  intro e he
  rw [Finset.mem_singleton] at he
  subst he
  refine ⟨_, fun x => ?_, hasDerivs_of y⟩
  split_ifs
  exacts [one_mem_cl _, zero_mem_cl _]

/-- **Lemma 26.** If `a` and `c` are finite-state with bounds `b₁` and `b₂`, then `a + c` is
finite-state with bound `1 + (b₁ + b₂)`. -/
theorem add {a c b₁ b₂ : TD A} (ha : FiniteStateLe a b₁) (hc : FiniteStateLe c b₂) :
    FiniteStateLe (a + c) (1 + (b₁ + b₂)) := by
  classical
  obtain ⟨S₁, h₁, ha, hb₁⟩ := ha
  obtain ⟨S₂, h₂, hc, hb₂⟩ := hc
  refine of_preAutomaton (P := Finset.image₂ (· + ·) S₁ S₂) ?_ (Finset.mem_image₂_of_mem ha hc) ?_
  · intro e he
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_image₂.1 he
    obtain ⟨δ₁, hδ₁, hd₁⟩ := h₁.deriv e₁ he₁
    obtain ⟨δ₂, hδ₂, hd₂⟩ := h₂.deriv e₂ he₂
    exact ⟨δ₁ + δ₂, fun x => mem_cl_of_mem (Finset.mem_image₂_of_mem (hδ₁ x) (hδ₂ x)),
      hd₁.add hd₂⟩
  · intro p hp
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_image₂.1 hp
    exact add_le_add (hb₁ e₁ he₁) (hb₂ e₂ he₂)

/-- **Lemma 26.** If `a` and `c` are finite-state with bounds `b₁` and `b₂`, then `a c` is
finite-state with bound `1 + b₁ b₂`. -/
theorem mul {a c b₁ b₂ : TD A} (ha : FiniteStateLe a b₁) (hc : FiniteStateLe c b₂) :
    FiniteStateLe (a * c) (1 + b₁ * b₂) := by
  classical
  obtain ⟨S₁, h₁, ha, hb₁⟩ := ha
  obtain ⟨S₂, h₂, hc, hb₂⟩ := hc
  refine of_preAutomaton (P := Finset.image₂ (· * ·) S₁ S₂) ?_ (Finset.mem_image₂_of_mem ha hc) ?_
  · intro e he
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_image₂.1 he
    obtain ⟨δ₁, hδ₁, hd₁⟩ := h₁.deriv e₁ he₁
    obtain ⟨δ₂, hδ₂, hd₂⟩ := h₂.deriv e₂ he₂
    refine ⟨_, fun x => add_mem_cl ?_ ?_, hd₁.mul hd₂⟩
    · exact mem_cl_of_mem (Finset.mem_image₂_of_mem (h₁.nul_mem e₁) (hδ₂ x))
    · exact mem_cl_of_mem (Finset.mem_image₂_of_mem (hδ₁ x) he₂)
  · intro p hp
    obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_image₂.1 hp
    exact mul_le_mul' (hb₁ e₁ he₁) (hb₂ e₂ he₂)

/-- **Lemma 26.** If `e` is not nullable and finite-state with bound `b`, then `e∗` is
finite-state with bound `1 + b e∗`. -/
theorem kstar {e b : TD A} (he : FiniteStateLe e b) (h0 : ¬ Nullable e) :
    FiniteStateLe e∗ (1 + b * e∗) := by
  classical
  obtain ⟨S, hS, heS, hSb⟩ := he
  obtain ⟨δ, hδS, hδ⟩ := hS.deriv e heS
  have hstar := hδ.kstar h0
  refine of_preAutomaton (P := S.image (· * e∗)) ?_
    (Finset.mem_image.2 ⟨1, hS.one_mem, one_mul _⟩) ?_
  · intro p hp
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨δ', hδ'S, hδ'⟩ := hS.deriv e' he'
    refine ⟨_, fun x => add_mem_cl ?_ ?_, hδ'.mul hstar⟩
    · rw [← mul_assoc]
      exact mem_cl_of_mem (Finset.mem_image.2 ⟨_, hS.nul_mul_mem e' (hδS x), rfl⟩)
    · exact mem_cl_of_mem (Finset.mem_image.2 ⟨_, hδ'S x, rfl⟩)
  · intro p hp
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hp
    exact mul_le_mul' (hSb e' he') le_rfl

end FiniteStateLe

/-- A term is finite-state iff it is finite-state with some bound. -/
theorem finiteState_iff (e : TD A) : FiniteState e ↔ ∃ b, FiniteStateLe e b := by
  refine ⟨fun ⟨S, hS, heS⟩ => ⟨∑ x ∈ S, x, S, hS, heS, fun x hx => le_sum_of_mem id hx⟩,
    fun ⟨_, h⟩ => h.toFiniteState⟩

namespace FiniteState

/-- Every element of a pre-automaton is finite-state. -/
theorem of_preAutomaton {P : Finset (TD A)} (hP : IsPreAutomaton P) {e : TD A} (he : e ∈ P) :
    FiniteState e :=
  ⟨cl P, hP.cl, mem_cl_of_mem he⟩

/-- **Lemma 26.** `1` is finite-state. -/
theorem one : FiniteState (1 : TD A) := FiniteStateLe.one.toFiniteState

/-- **Lemma 26.** `0` is finite-state. -/
theorem zero : FiniteState (0 : TD A) := FiniteStateLe.zero.toFiniteState

/-- **Lemma 26.** Every generator is finite-state. -/
theorem of (y : A ⊕ A) : FiniteState (FreePreKA.of y : TD A) := (FiniteStateLe.of y).toFiniteState

/-- **Lemma 26.** Finite-state terms are closed under `+`. -/
theorem add {a b : TD A} (ha : FiniteState a) (hb : FiniteState b) : FiniteState (a + b) := by
  obtain ⟨_, ha⟩ := (finiteState_iff a).1 ha
  obtain ⟨_, hb⟩ := (finiteState_iff b).1 hb
  exact (ha.add hb).toFiniteState

/-- **Lemma 26.** Finite-state terms are closed under multiplication. -/
theorem mul {a b : TD A} (ha : FiniteState a) (hb : FiniteState b) : FiniteState (a * b) := by
  obtain ⟨_, ha⟩ := (finiteState_iff a).1 ha
  obtain ⟨_, hb⟩ := (finiteState_iff b).1 hb
  exact (ha.mul hb).toFiniteState

/-- **Lemma 26.** If `e` is finite-state and not nullable, `e∗` is finite-state. -/
theorem kstar {e : TD A} (he : FiniteState e) (h0 : ¬ Nullable e) : FiniteState e∗ := by
  obtain ⟨_, he⟩ := (finiteState_iff e).1 he
  exact (he.kstar h0).toFiniteState

end FiniteState

end TD

end DiagonaLean.Foundations.KleeneAlgebra
