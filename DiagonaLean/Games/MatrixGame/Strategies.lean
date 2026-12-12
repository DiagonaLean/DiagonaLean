/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.MatrixGame.Basic
public import DiagonaLean.Foundations.Games.Play

@[expose] public section

/-! # Winning strategies in the matrix game

The game of `Basic.lean`, unfolded: a legal strategy of Eve plays her matrices at the histories of
even length, one of Adam his at the histories of odd length, and Eve's strategy wins from `p` if,
against every legal strategy of Adam, `p` times the product of the moves made so far is zero after
some number of moves (`WinsFrom`). The problem asks for a legal strategy of Eve that wins from the
identity (`decisionProblem_iff_exists_strategy`).

## Main definitions

* `WinsFrom G σ p`: Eve's strategy wins when the product starts at `p`.

## Main statements

* `legal_zero_iff`, `legal_one_iff`: the legal strategies.
* `decisionProblem_iff_exists_strategy`: the problem by strategies.
* `not_eveWins_empty`, `eveWins_of_adam_empty`: the games in which a player has no matrix.

## References

* [M. S. Paterson, *Unsolvability in 3 × 3 Matrices*][Paterson1970]
-/

namespace DiagonaLean.Games.MatrixGame

open DiagonaLean.Foundations

/-- Eve's strategy `σ` wins from `p`: against every legal strategy of Adam, `p` times the product
of the moves made so far is zero after some number of moves. -/
def WinsFrom (G : Instance) (σ : Games.Strategy Mat) (p : Mat) : Prop :=
  ∀ τ, (matrixGame G.1 G.2).Legal 1 τ → ∃ n, p * (Games.history σ τ n).prod = 0

/-- Eve's strategy is legal iff it plays her matrices at the histories of even length. -/
theorem legal_zero_iff (G : Instance) (σ : Games.Strategy Mat) :
    (matrixGame G.1 G.2).Legal 0 σ ↔ ∀ h : List Mat, Even h.length → σ h ∈ G.1 :=
  Games.Game.legal_alternating_zero σ _ _ _

/-- Adam's strategy is legal iff it plays his matrices at the histories of odd length. -/
theorem legal_one_iff (G : Instance) (τ : Games.Strategy Mat) :
    (matrixGame G.1 G.2).Legal 1 τ ↔ ∀ h : List Mat, ¬ Even h.length → τ h ∈ G.2 :=
  Games.Game.legal_alternating_one τ _ _ _

/-- **The problem by strategies**: Eve has a legal strategy that wins from the identity. -/
theorem decisionProblem_iff_exists_strategy (G : Instance) :
    DecisionProblem G ↔ ∃ σ, (matrixGame G.1 G.2).Legal 0 σ ∧ WinsFrom G σ 1 := by
  refine exists_congr fun σ => (Games.Game.winning_galeStewart_zero σ _ _).trans
    (and_congr_right fun _ => forall₂_congr fun τ _ => ?_)
  simp only [Set.mem_ofPred_eq, one_mul, Games.history_eq_map_range]

/-! ### Empty move sets -/

/-- With no matrix Eve has no legal strategy, so she does not win. -/
theorem not_eveWins_empty (adam : Finset Mat) : ¬ EveWins ∅ adam := fun h => by
  obtain ⟨σ, hσ, -⟩ := (decisionProblem_iff_exists_strategy (∅, adam)).1 h
  exact Finset.notMem_empty _ ((legal_zero_iff _ σ).1 hσ [] (by simp))

/-- With no matrix Adam has no legal strategy, so every legal strategy of Eve wins, whatever the
products: Eve wins as soon as she has a matrix. -/
theorem eveWins_of_adam_empty {eve : Finset Mat} (he : eve.Nonempty) : EveWins eve ∅ := by
  obtain ⟨a, ha⟩ := he
  refine (decisionProblem_iff_exists_strategy (eve, ∅)).2
    ⟨fun _ => a, (legal_zero_iff _ _).2 fun _ _ => ha, fun τ hτ => ?_⟩
  exact absurd ((legal_one_iff _ τ).1 hτ [a] (by simp)) (Finset.notMem_empty _)

end DiagonaLean.Games.MatrixGame
