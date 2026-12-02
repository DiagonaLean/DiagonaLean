/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.CM2ToFinSat.Forward

@[expose] public section

/-! # A finite model gives a halting run

Let `M` be a model of `machineSentence p`. `IsNth M a x` says that `x` is the `a`-th element of
`M` from the least one; since the order is linear, there is at most one such `x`
(`IsNth.unique`), and elements with different positions are different (`IsNth.injective`).

By induction on `j`, as long as the run of `p` has not halted, the `j`-th element of `M` exists
and carries the configuration `runAt p j`: its address is that of `runAt p j`, and its counters
hold the elements at the positions of the counter values (`carries_runAt`). If `p` never halted,
the `j`-th elements would form an injective sequence, so `M` would be infinite. Hence a finite
model forces `p` to halt (`halts_of_finitelySatisfiable`).

## Main definitions

* `IsNth`: the `a`-th element from the least one.
* `Carries`: the `j`-th element carries a configuration.

## Main statements

* `halts_of_finitelySatisfiable`: if `machineSentence p` is finitely satisfiable, `p` halts.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
-/

namespace DiagonaLean.FinValid.Reduction

open DiagonaLean.CM2

variable {M : Type} [language.Structure M]

/-- `IsNth M a x` says that `x` is an `a`-th element of `M` from a least one; in a linear order
there is at most one (`IsNth.unique`). -/
inductive IsNth (M : Type) [language.Structure M] : ℕ → M → Prop
  /-- A least element is the `0`-th element. -/
  | zero {x : M} : IsFirst M x → IsNth M 0 x
  /-- The immediate successor of the `a`-th element is the `(a + 1)`-th element. -/
  | succ {a : ℕ} {x y : M} : IsNth M a x → IsSucc M x y → IsNth M (a + 1) y

section Order

variable (ho : OrderAxioms M)
include ho

/-- In a linear order, there is at most one least element. -/
theorem isFirst_unique {x y : M} (hx : IsFirst M x) (hy : IsFirst M y) : x = y := by
  rcases ho.2.2 x y with h | h | h
  · exact absurd h (hy x)
  · exact h
  · exact absurd h (hx y)

/-- In a linear order, an element has at most one immediate successor. -/
theorem isSucc_unique {x y y' : M} (hy : IsSucc M x y) (hy' : IsSucc M x y') : y = y' := by
  rcases ho.2.2 y y' with h | h | h
  · exact absurd ⟨hy.1, h⟩ (hy'.2 y)
  · exact h
  · exact absurd ⟨hy'.1, h⟩ (hy.2 y')

/-- In a linear order, an element has at most one immediate predecessor. -/
theorem isSucc_unique_left {x y y' : M} (hy : IsSucc M y x) (hy' : IsSucc M y' x) : y = y' := by
  rcases ho.2.2 y y' with h | h | h
  · exact absurd ⟨h, hy'.1⟩ (hy.2 y')
  · exact h
  · exact absurd ⟨h, hy.1⟩ (hy'.2 y)

/-- In a linear order, there is at most one `a`-th element. -/
theorem IsNth.unique {a : ℕ} {x y : M} (hx : IsNth M a x) (hy : IsNth M a y) : x = y := by
  induction hx generalizing y with
  | zero hl => cases hy with
    | zero hl' => exact isFirst_unique ho hl hl'
  | succ _ hs ih => cases hy with
    | succ hb hs' => exact isSucc_unique ho hs ((ih hb) ▸ hs')

/-- In a linear order, an earlier position gives a smaller element. -/
theorem IsNth.lt {a b : ℕ} {x y : M} (hx : IsNth M a x) (hy : IsNth M b y) (hab : a < b) :
    Lt M x y := by
  induction hy generalizing a with
  | zero _ => omega
  | @succ b z y hz hs ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact ho.2.1 _ _ _ (ih hx h) hs.1
    · exact (hx.unique ho hz) ▸ hs.1

/-- In a linear order, an element has at most one position. -/
theorem IsNth.injective {a b : ℕ} {x : M} (ha : IsNth M a x) (hb : IsNth M b x) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd (ha.lt ho hb h) (ho.1 x)
  · exact h
  · exact absurd (hb.lt ho ha h) (ho.1 x)

end Order

/-- The `0`-th element is least. -/
theorem IsNth.isFirst {x : M} (h : IsNth M 0 x) : IsFirst M x := by
  cases h with
  | zero hl => exact hl

/-- The `(a + 1)`-th element is not least. -/
theorem IsNth.not_isFirst {a : ℕ} {x : M} (h : IsNth M (a + 1) x) : ¬ IsFirst M x := by
  cases h with
  | succ _ hs => exact fun hl => hl _ hs.1

/-- Every counter is `c` or the other counter. -/
theorem eq_or_eq_otherCounter (c c' : Counter) :
    c' = c ∨ c' = (otherCounter c) := by
  cases c <;> cases c' <;> simp [otherCounter]

/-- `Carries M j s` says that some `j`-th element of `M` is at the address of `s`, and each counter
there holds an element at the position of its value in `s`. -/
def Carries (M : Type) [language.Structure M] (j : ℕ) (s : Config) : Prop :=
  ∃ t, IsNth M j t ∧ St M s.pc t ∧ ∀ c, ∃ x, IsNth M (value s c) x ∧ Cnt M c t x

variable {p : List Instr}

/-- By the initial axiom, the `0`-th element carries the initial configuration. -/
theorem carries_zero (hi : InitAxiom M) : Carries M 0 (runAt p 0) := by
  obtain ⟨t, hl, hst, ha, hb⟩ := hi
  refine ⟨t, .zero hl, hst, fun c => ⟨t, ?_, ?_⟩⟩ <;> cases c
  · exact .zero hl
  · exact .zero hl
  · exact ha
  · exact hb

/-- By the step axioms, if the `j`-th element carries `runAt p j` and the run has not halted,
the `(j + 1)`-th element carries `runAt p (j + 1)`. -/
theorem carries_succ (ho : OrderAxioms M)
    (hs : ∀ i (h : i < p.length), StepAxiom M i p[i]) {j : ℕ}
    (hc : Carries M j (runAt p j)) (hlt : (runAt p j).pc < p.length) :
    Carries M (j + 1) (runAt p (j + 1)) := by
  obtain ⟨t, hj, hst, hcs⟩ := hc
  rw [runAt_succ_of_lt hlt]
  obtain ⟨t', hsucc, hex⟩ := hs _ hlt t hst
  generalize p[(runAt p j).pc] = ins at hex ⊢
  generalize runAt p j = s at hcs hst hex ⊢
  cases ins with
  | inc c n =>
    obtain ⟨x, hx, hcx⟩ := hcs c
    obtain ⟨y, hy, hcy, hcopy, hstn⟩ := hex x hcx
    obtain ⟨hpc, hv, hov⟩ := execute_inc s c n
    refine ⟨t', hj.succ hsucc, by rw [hpc]; exact hstn, fun c' => ?_⟩
    rcases eq_or_eq_otherCounter c c' with rfl | rfl
    · exact ⟨y, hv ▸ hx.succ hy, hcy⟩
    · obtain ⟨x', hx', hcx'⟩ := hcs (otherCounter c)
      exact ⟨x', hov ▸ hx', hcopy x' hcx'⟩
  | dec c n z =>
    obtain ⟨x, hx, hcx⟩ := hcs c
    obtain ⟨hzero, hpos⟩ := hex x hcx
    by_cases hz : value s c = 0
    · obtain ⟨hcx', hcopy, hstz⟩ := hzero (hz ▸ hx).isFirst
      obtain ⟨hpc, hv, hov⟩ := execute_dec_zero s c n z hz
      refine ⟨t', hj.succ hsucc, by rw [hpc]; exact hstz, fun c' => ?_⟩
      rcases eq_or_eq_otherCounter c c' with rfl | rfl
      · exact ⟨x, hv ▸ hx, hcx'⟩
      · obtain ⟨x', hx', hcx''⟩ := hcs (otherCounter c)
        exact ⟨x', hov ▸ hx', hcopy x' hcx''⟩
    · obtain ⟨v, hv'⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [hv'] at hx
      obtain ⟨y, hy, hcy, hcopy, hstn⟩ := hpos hx.not_isFirst
      obtain ⟨hpc, hv, hov⟩ := execute_dec_pos s c n z hz
      refine ⟨t', hj.succ hsucc, by rw [hpc]; exact hstn, fun c' => ?_⟩
      rcases eq_or_eq_otherCounter c c' with rfl | rfl
      · refine ⟨y, ?_, hcy⟩
        rw [hv, hv', Nat.succ_sub_one]
        cases hx with
        | succ hw hs' => exact (isSucc_unique_left ho hs' hy) ▸ hw
      · obtain ⟨x', hx', hcx''⟩ := hcs (otherCounter c)
        exact ⟨x', hov ▸ hx', hcopy x' hcx''⟩

/-- **A finite model gives a halting run.** If `machineSentence p` is finitely satisfiable, `p`
halts from address 0 with both counters zero. -/
theorem halts_of_finitelySatisfiable (h : FinitelySatisfiable (machineSentence p)) :
    CM2.DecisionProblem p := by
  obtain ⟨M, _, _, _, hM⟩ := h
  obtain ⟨ho, hi, hs⟩ := (realize_machineSentence p).1 hM
  rw [halts_iff_runAt]
  by_contra hn
  push Not at hn
  have hc : ∀ j, Carries M j (runAt p j) := by
    intro j
    induction j with
    | zero => exact carries_zero hi
    | succ j ih => exact carries_succ ho hs ih (hn j)
  choose t ht using hc
  exact not_injective_infinite_finite t fun a b hab => (ht a).1.injective ho (hab ▸ (ht b).1)

end DiagonaLean.FinValid.Reduction
