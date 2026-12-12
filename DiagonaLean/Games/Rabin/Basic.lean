/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Foundations.Computability.Prim
public import DiagonaLean.Foundations.Games.GaleStewart
public import DiagonaLean.Foundations.Computability.PrimrecCode.Eval

@[expose] public section

/-! # Winner determination for Rabin's three-move game

Players I, II, I successively choose natural numbers `i`, `j`, `k`, seeing all earlier moves.
Player I wins exactly when `g k = i + j`. A finite payoff program (`PrimrecCode`, in
`Foundations/Computability/PrimrecCode`) describes `g`. Its constructors are the standard primitive
recursive schemes (zero, successor, unpairing, pairing, composition and primitive recursion), so the
programs compute exactly the primitive recursive functions (`PrimrecCode.eval_primrec`,
`PrimrecCode.nat_primrec_iff`). The problem (`DecisionProblem`) asks whether Player I has a winning
strategy for the payoff of a program.

The game is the Gale–Stewart game of `Foundations/Games` in which every move is legal and
player `0` (Player I) wins the plays with `g k = i + j` (`game`), so `DecisionProblem` is stated by
strategies and plays. The closed forms that the proofs use, and their equivalence with the winning
strategies of the game, are in `Strategies.lean`.

To audit the definition, read `game`, `DecisionProblem` and `decisionProblem_mk`, with
`Foundations/Games` and `PrimrecCode.eval`.

## References

* [M. O. Rabin, *Effective computability of winning strategies*][Rabin1957]
-/

namespace DiagonaLean.Games.Rabin

open DiagonaLean.Foundations.Games DiagonaLean.Foundations.Computability

/-- **Rabin's game** for the payoff `g`: player `0` chooses `i`, player `1` `j`, player `0` `k`, and
player `0` wins iff `g k = i + j`. Every move is legal, and the moves after the third do not
matter. -/
def game (g : ℕ → ℕ) : Game (Fin 2) ℕ := Game.free {x | g (x 2) = x 0 + x 1}

/-- **Does player `0` have a winning strategy in Rabin's game for the payoff computed by `c`?** -/
def DecisionProblem (c : PrimrecCode) : Prop := (game c.eval).HasWinningStrategy 0

/-- The problem unfolded. -/
@[simp] theorem decisionProblem_mk (c : PrimrecCode) :
    DecisionProblem c ↔ (game c.eval).HasWinningStrategy 0 := Iff.rfl

end DiagonaLean.Games.Rabin
