/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fin.VecNotation
public import DiagonaLean.Foundations.Games.Basic

@[expose] public section

/-! # Gale–Stewart games

Two players, `0` and `1` (Players I and II of the literature), alternately choose moves from a set
`X`, player `0` first, forever. As a game (`Basic.lean`), the turn is the parity of the number of
moves made, so player `0` moves at the histories of even length; player `0` wins the plays of a
*payoff set* `A` and player `1` wins the others (`Game.galeStewart`). `Game.free A` is the game in
which every move is legal.

The turns do not depend on the players' strategies or on the payoff set, so two strategies `σ` of
player `0` and `τ` of player `1` determine a play by themselves: `play σ τ : ℕ → X`, whose first `n`
moves are `history σ τ n`. `Play.lean` states legal and winning strategies in these terms.

This is the formulation of descriptive set theory (Kechris, §20), with strategies as functions on
histories rather than as subtrees.

## Main definitions

* `Game.galeStewart`, `Game.alternating`, `Game.free`: Gale–Stewart games.
* `history`, `play`: the play of a strategy of player `0` against one of player `1`.

## References

* D. Gale, F. M. Stewart, *Infinite games with perfect information* (1953)
* A. S. Kechris, *Classical Descriptive Set Theory* (1995), Section 20
-/

namespace DiagonaLean.Foundations.Games

variable {X : Type*}

namespace Game

/-- The Gale–Stewart game with legal moves `legal` and payoff set `A`: the players alternate,
player `0` first; player `0` wins the plays in `A`, and player `1` the others. -/
def galeStewart (legal : History X → Set X) (A : Set (ℕ → X)) : Game (Fin 2) X where
  turn h := Fin.ofNat 2 h.length
  legal := legal
  win := ![A, Aᶜ]

/-- Two players move alternately, forever. `first` and `second` give each player's legal moves
after a history; the first player wins the plays in `firstWins`, the second all others. -/
def alternating (first second : History X → Set X) (firstWins : Set (ℕ → X)) :
    Game (Fin 2) X :=
  galeStewart (fun h => if Even h.length then first h else second h) firstWins

/-- The Gale–Stewart game with payoff set `A` in which every move is legal. -/
def free (A : Set (ℕ → X)) : Game (Fin 2) X := galeStewart (fun _ => Set.univ) A

end Game

/-- The first `n` moves of the play of `σ`, of player `0`, against `τ`, of player `1`. -/
def history (σ τ : Strategy X) : ℕ → History X := (Game.free ∅).history ![σ, τ]

/-- The play of `σ`, of player `0`, against `τ`, of player `1`. -/
def play (σ τ : Strategy X) : ℕ → X := (Game.free ∅).play ![σ, τ]

end DiagonaLean.Foundations.Games
