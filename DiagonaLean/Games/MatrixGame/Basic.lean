/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Basic
public import DiagonaLean.Foundations.Games.GaleStewart

@[expose] public section

/-! # Zero reachability in an alternating matrix multiplication game

Eve and Adam each have a finite set of `3 × 3` integer matrices (an `Instance`). Play starts at the
identity. Eve and Adam alternately right-multiply the product by one of their own matrices, Eve
first, forever, each seeing all earlier moves. Eve wins if the product is zero after some number of
moves.

This is the Gale–Stewart game `matrixGame eve adam` (`Foundations/Games/GaleStewart.lean`), and the
problem asks whether Eve has a winning strategy in it (`EveWins eve adam`, curried, and
`DecisionProblem` on an instance). A strategy must make a legal move at every history of its
player's turns, so when Eve has no matrix she has no strategy and loses, and when Adam has none,
every strategy of Eve wins.

To audit the definition, read `matrixGame`, `Games.Game.alternating`, `eveWins_iff` and
`decisionProblem_mk`.

## Main definitions

* `Mat`, `Instance`: the matrices, and the two players' finite sets of them.
* `matrixGame eve adam`: the game.
* `EveWins eve adam`: the problem, curried.
* `DecisionProblem`: the same, on instances.

## Main statements

* `eveWins_iff`, `decisionProblem_mk`: the problem unfolded, by `Iff.rfl`.

## References

* [M. S. Paterson, *Unsolvability in 3 × 3 Matrices*][Paterson1970]
-/

namespace DiagonaLean.Games.MatrixGame

open DiagonaLean.Foundations

/-! ### Objects -/

/-- Three-by-three integer matrices. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

/-- An instance is Eve's and Adam's finite sets of matrices, in that order. -/
abbrev Instance := Finset Mat × Finset Mat

/-! ### The game -/

/-- **The matrix game**: Eve and Adam alternately choose one of their own matrices, Eve first, and
Eve wins the plays in which the product of the first `n` moves is zero for some `n`. -/
def matrixGame (eve adam : Finset Mat) : Games.Game (Fin 2) Mat :=
  Games.Game.alternating (fun _ => eve) (fun _ => adam)
    {p | ∃ n, ((List.range n).map p).prod = 0}

/-! ### The problem, curried -/

/-- **Does Eve, with the matrices `eve` against Adam's `adam`, have a winning strategy?** -/
def EveWins (eve adam : Finset Mat) : Prop := (matrixGame eve adam).HasWinningStrategy 0

/-- The curried problem, unfolded. -/
theorem eveWins_iff (eve adam : Finset Mat) :
    EveWins eve adam ↔
      (Games.Game.alternating (fun _ => ↑eve) (fun _ => ↑adam)
        {p : ℕ → Mat | ∃ n, ((List.range n).map p).prod = 0}).HasWinningStrategy 0 := Iff.rfl

/-! ### The problem on instances, for the reductions and the computability statements -/

/-- **The matrix game on an instance `G`**: `EveWins G.1 G.2`. Read it curried,
`decisionProblem_mk`. -/
def DecisionProblem : Instance → Prop
  | (eve, adam) => EveWins eve adam

/-- The problem on an instance `(eve, adam)` is the curried problem. -/
@[simp] theorem decisionProblem_mk (eve adam : Finset Mat) :
    DecisionProblem (eve, adam) ↔ EveWins eve adam := Iff.rfl

end DiagonaLean.Games.MatrixGame
