/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Data.Matrix.Mul
public import DiagonaLean.Games.MatrixGame.Strategies

@[expose] public section

/-! # Bounded search in the matrix game

`winsWithin G n p` checks by exhaustive search whether Eve can force zero from `p` within `n`
rounds: `p` is zero, or she has a matrix `a` such that after every reply `b` of Adam she can force
zero from `p * a * b` within `n - 1` rounds. The move sets are finite, so every winning strategy
wins within a bounded number of rounds, and Eve has one iff the search succeeds for some bound
(`decisionProblem_iff_exists_winsWithin`). This is what makes the game recursively enumerable
(`RE.lean`).

`RE.winsList` (`RE.lean`) is the same search in the form `primrec_rec` proves primitive recursive,
one level of the game tree at a time, and `RE.winsList_eq` says that the two agree.
`winsWithin` calls itself at every position `p * a * b`, a recursion `primrec_rec` does not
handle yet; once it does, `winsList` and the lemmas around it can go.

## Main statements

* `winsWithin`: the bounded search.
* `decisionProblem_iff_exists_winsWithin`: Eve wins iff the search succeeds for some bound.

## References

* [M. S. Paterson, *Unsolvability in 3 × 3 Matrices*][Paterson1970]
-/

namespace DiagonaLean.Games.MatrixGame

open DiagonaLean.Foundations

/-- `winsWithin G n p` holds when Eve can force zero from `p` within `n` rounds. -/
def winsWithin (G : Instance) : ℕ → Mat → Bool
  | 0, p => decide (p = 0)
  | n + 1, p => decide (p = 0 ∨ ∃ a ∈ G.1, ∀ b ∈ G.2, winsWithin G n (p * a * b) = true)

/-- A win within `n` rounds is a win within any `m ≥ n` rounds. -/
private theorem winsWithin_mono (G : Instance) {n m : ℕ} (hle : n ≤ m) (p : Mat)
    (h : winsWithin G n p = true) : winsWithin G m p = true := by
  suffices hs : ∀ n p, winsWithin G n p = true → winsWithin G (n + 1) p = true by
    induction hle with
    | refl => exact h
    | step _ ih => exact hs _ p ih
  intro k
  induction k with
  | zero => intro p hp; simp_all [winsWithin]
  | succ k ih =>
    intro p hp
    rw [winsWithin, decide_eq_true_eq] at hp ⊢
    exact hp.imp_right (fun ⟨a, ha, hnext⟩ => ⟨a, ha, fun b hb => ih _ (hnext b hb)⟩)

/-- A win within `n` rounds gives a winning strategy, given a move for Eve (a strategy needs one
even where the game is already won). -/
private theorem exists_strategy_of_winsWithin {G : Instance} (hE : G.1.Nonempty) (n : ℕ) {p : Mat}
    (h : winsWithin G n p = true) : ∃ σ, (matrixGame G.1 G.2).Legal 0 σ ∧ WinsFrom G σ p := by
  classical
  obtain ⟨e₀, he₀⟩ := hE
  have hzero : ∃ σ, (matrixGame G.1 G.2).Legal 0 σ ∧ WinsFrom G σ 0 :=
    ⟨fun _ => e₀, (legal_zero_iff _ _).2 fun _ _ => he₀, fun _ _ => ⟨0, by simp⟩⟩
  induction n generalizing p with
  | zero =>
    obtain rfl : p = 0 := by simpa [winsWithin] using h
    exact hzero
  | succ n ih =>
    rw [winsWithin, decide_eq_true_eq] at h
    rcases h with rfl | ⟨a, ha, hnext⟩
    · exact hzero
    -- after Adam's reply `b`, Eve follows a winning strategy from `p * a * b`
    let next (b : Mat) : Games.Strategy Mat :=
      if hb : b ∈ G.2 then (ih (hnext b hb)).choose else fun _ => e₀
    let σ : Games.Strategy Mat := fun
      | [] => a
      | [_] => e₀
      | _ :: b :: h => next b h
    have hleg : ∀ b, (matrixGame G.1 G.2).Legal 0 (next b) := fun b => by
      by_cases hb : b ∈ G.2
      · simpa [next, hb] using (ih (hnext b hb)).choose_spec.1
      · simpa [next, hb, legal_zero_iff] using fun _ _ => he₀
    refine ⟨σ, (legal_zero_iff _ _).2 fun h hh => ?_, fun τ hτ => ?_⟩
    · match h, hh with
      | [], _ => exact ha
      | [_], hh => exact absurd hh (by simp)
      | _ :: b :: h, hh =>
        refine (legal_zero_iff _ _).1 (hleg b) h ?_
        simpa [Nat.even_add_one] using hh
    · have hb : τ [a] ∈ G.2 := (legal_one_iff _ _).1 hτ [a] (by simp)
      have hτ' : (matrixGame G.1 G.2).Legal 1 fun h => τ (a :: τ [a] :: h) :=
        (legal_one_iff _ _).2 fun h hh =>
          (legal_one_iff _ _).1 hτ _ (by simpa [Nat.even_add_one] using hh)
      have hw : WinsFrom G (next (τ [a])) (p * a * τ [a]) := by
        simpa [next, hb] using (ih (hnext _ hb)).choose_spec.2
      obtain ⟨n, hn⟩ := hw _ hτ'
      refine ⟨n + 2, ?_⟩
      rw [Games.history_add_two (σ := σ) rfl rfl]
      simpa [mul_assoc] using hn

/-- If Eve cannot force zero from `p` within any number of rounds, Adam has a reply to each of her
moves after which she still cannot: he has finitely many, so otherwise one bound serves them all. -/
private theorem exists_reply {G : Instance} {p a : Mat} (hp : ∀ n, winsWithin G n p = false)
    (ha : a ∈ G.1) : ∃ b ∈ G.2, ∀ n, winsWithin G n (p * a * b) = false := by
  classical
  by_contra hc
  push Not at hc
  simp only [Bool.not_eq_false] at hc
  let bound (b : Mat) := if hb : b ∈ G.2 then (hc b hb).choose else 0
  have : winsWithin G (G.2.sup bound + 1) p = true := by
    rw [winsWithin, decide_eq_true_eq]
    refine Or.inr ⟨a, ha, fun b hb => ?_⟩
    apply winsWithin_mono G (Finset.le_sup (f := bound) hb)
    simpa [bound, hb] using (hc b hb).choose_spec
  simp [hp] at this

/-- A winning strategy wins within a bounded number of rounds: otherwise Adam keeps the product
among the matrices from which Eve has no bounded win, and zero is not one. -/
private theorem exists_winsWithin_of_strategy {G : Instance} {p : Mat}
    (h : ∃ σ, (matrixGame G.1 G.2).Legal 0 σ ∧ WinsFrom G σ p) :
    ∃ n, winsWithin G n p = true := by
  classical
  obtain ⟨σ, hσ, hwin⟩ := h
  rw [legal_zero_iff] at hσ
  by_contra hp
  simp only [not_exists, Bool.not_eq_true] at hp
  have hz : ¬ ∀ n, winsWithin G n 0 = false := fun h => by simpa [winsWithin] using h 0
  obtain ⟨b₀, hb₀, -⟩ := exists_reply hp (hσ [] (by decide))
  -- Adam replies to keep Eve without a bounded win, when he can
  let τ : Games.Strategy Mat := fun h =>
    if hx : ∃ b ∈ G.2, ∀ n, winsWithin G n (p * h.prod * b) = false then hx.choose else b₀
  have hτ : (matrixGame G.1 G.2).Legal 1 τ := (legal_one_iff _ _).2 fun h _ => by
    by_cases hx : ∃ b ∈ G.2, ∀ n, winsWithin G n (p * h.prod * b) = false
    · simp only [τ, dite_eq_left hx]
      exact hx.choose_spec.1
    · simpa only [τ, dite_eq_right hx] using hb₀
  have hlose : ∀ t n, winsWithin G n (p * (Games.history σ τ (2 * t)).prod) = false := by
    intro t
    induction t with
    | zero => simpa using hp
    | succ t ih =>
      set H := Games.history σ τ (2 * t) with hH
      have hlen : Even H.length := by simp [H]
      have hx : ∃ b ∈ G.2, ∀ n, winsWithin G n (p * (H ++ [σ H]).prod * b) = false := by
        simpa [mul_assoc] using exists_reply ih (hσ H hlen)
      have hτH : τ (H ++ [σ H]) = hx.choose := dite_eq_left hx
      rw [Games.history_two_mul_succ, ← hH, hτH]
      simpa [mul_assoc] using hx.choose_spec.2
  obtain ⟨n, hn⟩ := hwin τ hτ
  obtain ⟨l, hl⟩ := Games.history_prefix σ τ (show n ≤ 2 * n by omega)
  have h2n : p * (Games.history σ τ (2 * n)).prod = 0 := by
    rw [← hl, List.prod_append, ← mul_assoc, hn, zero_mul]
  exact hz (h2n ▸ hlose n)

/-- **Eve has a winning strategy iff she can force zero within some number of rounds.** -/
theorem decisionProblem_iff_exists_winsWithin (G : Instance) :
    DecisionProblem G ↔ ∃ n, winsWithin G n 1 = true := by
  rw [decisionProblem_iff_exists_strategy]
  refine ⟨exists_winsWithin_of_strategy, fun ⟨n, hn⟩ => ?_⟩
  have hE : G.1.Nonempty := by
    cases n with
    | zero => exact absurd (of_decide_eq_true hn) one_ne_zero
    | succ n =>
      rw [winsWithin, decide_eq_true_eq] at hn
      obtain ⟨a, ha, -⟩ := hn.resolve_left one_ne_zero
      exact ⟨a, ha⟩
  exact exists_strategy_of_winsWithin hE n hn

end DiagonaLean.Games.MatrixGame
