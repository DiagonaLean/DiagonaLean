/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH
-/
module

public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Tactic.FinCases
public import DiagonaLean.Foundations.Games.GaleStewart

@[expose] public section

/-! # Plays of Gale–Stewart games

The history of the first `n` moves of `σ` against `τ` has length `n` (`length_history`) and lists
the moves of the play (`history_eq_ofFn`); move `n` is player `0`'s when `n` is even and player
`1`'s when it is odd (`play_of_even`, `play_of_odd`), and the first three moves unfold
(`play_zero`, `play_one`, `play_two`). After two moves `a`, `b`, the rest of the play is the play
of the strategies shifted by `[a, b]` (`history_add_two`), which is how a winning strategy is built
move by move.

In every Gale–Stewart game, the play of a profile `s` is `play (s 0) (s 1)`
(`Game.play_galeStewart`). So a strategy of player `0` wins iff it is legal and its play against
every legal strategy of player `1` lies in the payoff set (`Game.winning_galeStewart_zero`), and
dually for player `1` (`Game.winning_galeStewart_one`). In a game with every move legal, every
strategy is legal (`Game.legal_free`).

## Main statements

* `length_history`, `history_eq_ofFn`, `play_of_even`, `play_of_odd`.
* `play_zero`, `play_one`, `play_two`: the first three moves.
* `history_add_two`: the play after two moves.
* `Game.legal_galeStewart_zero`, `Game.legal_galeStewart_one`: legal strategies.
* `Game.winning_galeStewart_zero`, `Game.winning_galeStewart_one`, `Game.winning_free_zero`,
  `Game.winning_free_one`: winning strategies.

## References

* A. S. Kechris, *Classical Descriptive Set Theory* (1995), Section 20
-/

namespace DiagonaLean.Foundations.Games

variable {ι X : Type*}

/-- Two games with the same turns have the same histories. -/
theorem Game.history_congr {G H : Game ι X} (h : G.turn = H.turn) (s : Profile ι X) (n : ℕ) :
    G.history s n = H.history s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Game.history, Game.history, ih, h]

variable (σ τ : Strategy X)

@[simp] theorem history_zero : history σ τ 0 = [] := rfl

theorem history_succ (n : ℕ) : history σ τ (n + 1) = history σ τ n ++ [play σ τ n] := rfl

/-- The history of the first `n` moves has `n` moves. -/
@[simp] theorem length_history (n : ℕ) : (history σ τ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history_succ, ih]

/-- The history of the first `n` moves lists the first `n` moves of the play. -/
theorem history_eq_ofFn (n : ℕ) : history σ τ n = List.ofFn fun i : Fin n => play σ τ i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ, ih, List.ofFn_succ_last]; rfl

/-- The history of the first `n` moves, as a map over the first `n` numbers. -/
theorem history_eq_map_range (n : ℕ) : history σ τ n = (List.range n).map (play σ τ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ, ih, List.range_succ, List.map_append]; rfl

/-- An earlier history is a prefix of a later one. -/
theorem history_prefix {n m : ℕ} (h : n ≤ m) : history σ τ n <+: history σ τ m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- Move `n` is player `0`'s when `n` is even. -/
theorem play_of_even {n : ℕ} (hn : Even n) : play σ τ n = σ (history σ τ n) := by
  have ht : Fin.ofNat 2 (history σ τ n).length = 0 := by
    simp [Fin.ext_iff, Nat.even_iff.1 hn]
  exact congrArg (fun i => ![σ, τ] i (history σ τ n)) ht

/-- Move `n` is player `1`'s when `n` is odd. -/
theorem play_of_odd {n : ℕ} (hn : ¬ Even n) : play σ τ n = τ (history σ τ n) := by
  have ht : Fin.ofNat 2 (history σ τ n).length = 1 := by
    simp [Fin.ext_iff, Nat.not_even_iff.1 hn]
  exact congrArg (fun i => ![σ, τ] i (history σ τ n)) ht

/-- A round adds player `0`'s move and player `1`'s reply. -/
theorem history_two_mul_succ (k : ℕ) : history σ τ (2 * (k + 1)) = history σ τ (2 * k) ++
    [σ (history σ τ (2 * k)), τ (history σ τ (2 * k) ++ [σ (history σ τ (2 * k))])] := by
  have he : Even (2 * k) := ⟨k, Nat.two_mul k⟩
  have h1 : history σ τ (2 * k + 1) = history σ τ (2 * k) ++ [σ (history σ τ (2 * k))] := by
    rw [history_succ, play_of_even _ _ he]
  rw [Nat.mul_succ, history_succ, play_of_odd _ _ (fun h => Nat.even_add_one.1 h he), h1,
    List.append_assoc]
  rfl

@[simp] theorem play_zero : play σ τ 0 = σ [] := rfl

@[simp] theorem play_one : play σ τ 1 = τ [σ []] := rfl

@[simp] theorem play_two : play σ τ 2 = σ [σ [], τ [σ []]] := by
  rw [play_of_even _ _ (⟨1, rfl⟩ : Even 2)]
  rfl

/-- **The play after two moves.** If player `0` opens with `a` and player `1` replies `b`, the
history of `n + 2` moves is `a :: b ::` the history of `n` moves of the strategies shifted by
`[a, b]`. -/
theorem history_add_two {σ τ : Strategy X} {a b : X} (ha : σ [] = a) (hb : τ [a] = b) (n : ℕ) :
    history σ τ (n + 2) =
      a :: b :: history (fun h => σ (a :: b :: h)) (fun h => τ (a :: b :: h)) n := by
  induction n with
  | zero =>
    subst ha hb
    rfl
  | succ n ih =>
    set σ' : Strategy X := fun h => σ (a :: b :: h) with hσ'
    set τ' : Strategy X := fun h => τ (a :: b :: h) with hτ'
    have hmove : play σ τ (n + 2) = play σ' τ' n := by
      by_cases hn : Even n
      · rw [play_of_even _ _ (hn.add (⟨1, rfl⟩ : Even 2)), play_of_even _ _ hn, ih]
      · have hn₂ : ¬ Even (n + 2) := fun h => hn ((Nat.even_add.1 h).2 (⟨1, rfl⟩ : Even 2))
        rw [play_of_odd _ _ hn₂, play_of_odd _ _ hn, ih]
    rw [show n + 1 + 2 = n + 2 + 1 by omega, history_succ, hmove, ih, history_succ]
    rfl

namespace Game

variable (legal : History X → Set X) (A : Set (ℕ → X))

/-- In a Gale–Stewart game, the play of a profile is the play of its two strategies. -/
theorem play_galeStewart (s : Profile (Fin 2) X) :
    (galeStewart legal A).play s = Games.play (s 0) (s 1) := by
  have hs : ![s 0, s 1] = s := by
    funext i
    fin_cases i <;> rfl
  funext n
  unfold Games.play
  rw [hs, Game.play, Game.play, history_congr (G := galeStewart legal A) (H := free ∅) rfl]
  rfl

/-- A strategy of player `0` is legal iff it makes a legal move at each history of even length. -/
theorem legal_galeStewart_zero :
    (galeStewart legal A).Legal 0 σ ↔ ∀ h : History X, Even h.length → σ h ∈ legal h :=
  forall_congr' fun h => imp_congr_left (by simp [galeStewart, Fin.ext_iff, Nat.even_iff])

/-- A strategy of player `1` is legal iff it makes a legal move at each history of odd length. -/
theorem legal_galeStewart_one :
    (galeStewart legal A).Legal 1 τ ↔ ∀ h : History X, ¬ Even h.length → τ h ∈ legal h :=
  forall_congr' fun h => imp_congr_left (by simp [galeStewart, Fin.ext_iff, Nat.even_iff])

variable (first second : History X → Set X)

/-- The first player's strategy is legal iff it follows `first` at the histories of even length. -/
theorem legal_alternating_zero :
    (alternating first second A).Legal 0 σ ↔ ∀ h : History X, Even h.length → σ h ∈ first h :=
  (legal_galeStewart_zero σ _ A).trans <| forall₂_congr fun h hh => by rw [ite_eq_left hh]

/-- The second player's strategy is legal iff it follows `second` at the histories of odd
length. -/
theorem legal_alternating_one :
    (alternating first second A).Legal 1 τ ↔
      ∀ h : History X, ¬ Even h.length → τ h ∈ second h :=
  (legal_galeStewart_one τ _ A).trans <| forall₂_congr fun h hh => by rw [ite_eq_right hh]

/-- **Player `0`'s winning strategies**: the legal ones whose play against every legal strategy of
player `1` lies in the payoff set. -/
theorem winning_galeStewart_zero :
    (galeStewart legal A).Winning 0 σ ↔ (galeStewart legal A).Legal 0 σ ∧
      ∀ τ, (galeStewart legal A).Legal 1 τ → Games.play σ τ ∈ A := by
  refine and_congr_right fun hσ => ⟨fun h τ hτ => ?_, fun h s hs hl => ?_⟩
  · have hl : ∀ j, (galeStewart legal A).Legal j (![σ, τ] j) := fun j => by
      fin_cases j
      exacts [hσ, hτ]
    have := h ![σ, τ] rfl hl
    rwa [play_galeStewart] at this
  · subst hs
    rw [play_galeStewart]
    exact h _ (hl 1)

/-- **Player `1`'s winning strategies**: the legal ones whose play against every legal strategy of
player `0` avoids the payoff set. -/
theorem winning_galeStewart_one :
    (galeStewart legal A).Winning 1 τ ↔ (galeStewart legal A).Legal 1 τ ∧
      ∀ σ, (galeStewart legal A).Legal 0 σ → Games.play σ τ ∉ A := by
  refine and_congr_right fun hτ => ⟨fun h σ hσ => ?_, fun h s hs hl => ?_⟩
  · have hl : ∀ j, (galeStewart legal A).Legal j (![σ, τ] j) := fun j => by
      fin_cases j
      exacts [hσ, hτ]
    have := h ![σ, τ] rfl hl
    rwa [play_galeStewart] at this
  · subst hs
    rw [play_galeStewart]
    exact h _ (hl 0)

/-- In a game with every move legal, every strategy is legal. -/
@[simp] theorem legal_free (i : Fin 2) (σ : Strategy X) : (free A).Legal i σ :=
  fun _ _ => Set.mem_univ _

/-- In a game with every move legal, `σ` wins for player `0` iff its play against every strategy
lies in the payoff set. -/
theorem winning_free_zero : (free A).Winning 0 σ ↔ ∀ τ, Games.play σ τ ∈ A :=
  (winning_galeStewart_zero σ _ A).trans
    ⟨fun h τ => h.2 τ (legal_free A 1 τ), fun h => ⟨legal_free A 0 σ, fun τ _ => h τ⟩⟩

/-- In a game with every move legal, `τ` wins for player `1` iff its play against every strategy
avoids the payoff set. -/
theorem winning_free_one : (free A).Winning 1 τ ↔ ∀ σ, Games.play σ τ ∉ A :=
  (winning_galeStewart_one τ _ A).trans
    ⟨fun h σ => h.2 σ (legal_free A 0 σ), fun h => ⟨legal_free A 1 τ, fun σ _ => h σ⟩⟩

end Game

end DiagonaLean.Foundations.Games
