/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs

@[expose] public section

/-! # Games with any set of players

The players, of type `ι`, move one at a time, forever, choosing moves from a set `X`. A *history*
is the list of the moves made so far, oldest first (`History`). A game (`Game`) says whose turn it
is at each history, which moves are legal there, and which plays each player wins (`win`, a set of
plays for each player).

A *strategy* chooses a move at every history (`Strategy`); its values at the histories where it is
another player's turn are never used. A *profile* gives a strategy to every player (`Profile`); it
determines a play, `G.play s : ℕ → X`, whose first `n` moves are `G.history s n`.

A strategy of player `i` is legal if it plays legal moves at the histories where it is the turn of
`i` (`Legal`), and winning if it is legal and player `i` wins the play of every legal profile in
which `i` follows it (`Winning`). `HasWinningStrategy i` says that player `i` has a winning
strategy.

The winning sets are arbitrary: they may overlap, and a play may be won by nobody. If some player
has no legal strategy, there is no legal profile, so every legal strategy of every player is
winning.

Every player sees the whole history. Games of imperfect information are not covered. A game of
finite length `n` is a game whose winning sets depend only on the first `n` moves; such a game
needs no separate definition. The two-player games of descriptive set theory, in which the players
alternate, are in `GaleStewart.lean`.

## Main definitions

* `History`, `Strategy`, `Profile`: histories, strategies and profiles.
* `Game`, `Game.history`, `Game.play`: games and plays.
* `Game.Legal`, `Game.Winning`, `Game.HasWinningStrategy`: legal and winning strategies.

## References

* A. S. Kechris, *Classical Descriptive Set Theory* (1995), Section 20, for the two-player case
-/

namespace DiagonaLean.Foundations.Games

variable {ι X : Type*}

/-- A history: the moves made so far, oldest first. -/
abbrev History (X : Type*) := List X

/-- A strategy chooses a move at every history. -/
abbrev Strategy (X : Type*) := History X → X

/-- A strategy for every player. -/
abbrev Profile (ι X : Type*) := ι → Strategy X

/-- A game with players `ι` and moves `X`: whose turn it is and the legal moves at each history,
and the set of plays that each player wins. -/
structure Game (ι X : Type*) where
  /-- The player who moves at a history. -/
  turn : History X → ι
  /-- The moves the player to move may make at a history. -/
  legal : History X → Set X
  /-- The plays that a player wins. -/
  win : ι → Set (ℕ → X)

namespace Game

variable (G : Game ι X)

/-- The first `n` moves of the play of the profile `s`: each move is made by the strategy of the
player whose turn it is. -/
def history (s : Profile ι X) : ℕ → History X
  | 0 => []
  | n + 1 => history s n ++ [s (G.turn (history s n)) (history s n)]

/-- The play of the profile `s`: its move `n` is the move made at the history of the first `n`
moves. -/
def play (s : Profile ι X) (n : ℕ) : X := s (G.turn (G.history s n)) (G.history s n)

/-- A strategy of player `i` is legal if it makes a legal move at each history where it is the
turn of `i`. -/
def Legal (i : ι) (σ : Strategy X) : Prop := ∀ h, G.turn h = i → σ h ∈ G.legal h

/-- `σ` is a winning strategy of player `i`: it is legal, and player `i` wins the play of every
profile of legal strategies in which `i` follows `σ`. -/
def Winning (i : ι) (σ : Strategy X) : Prop :=
  G.Legal i σ ∧ ∀ s : Profile ι X, s i = σ → (∀ j, G.Legal j (s j)) → G.play s ∈ G.win i

/-- Player `i` has a winning strategy. -/
def HasWinningStrategy (i : ι) : Prop := ∃ σ, G.Winning i σ

end Game

end DiagonaLean.Foundations.Games
