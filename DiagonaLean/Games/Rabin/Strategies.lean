/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Order.Interval.Finset.Nat
public import DiagonaLean.Games.Rabin.Basic
public import DiagonaLean.Foundations.Games.Play

@[expose] public section

/-! # Strategies and the range of a Rabin payoff

Player I needs every number above an opening to be attainable. Player II needs a way to
select arbitrarily large missing numbers. A computable enumeration of infinitely many
missing numbers suffices to implement the latter strategy by search. Exactly one player has a
winning strategy (`winningII_iff_not_hasWinningI`).

The closed forms are `PlayerIWins`, `WinningII` (a reply function of player `1` that wins) and
`HasWinningI` (an opening and last moves of player `0` that win). The first part of the file
connects them to the game of `Basic.lean`: player `0` has a winning strategy iff
`∃ i, ∀ j, ∃ k, g k = i + j` (`hasWinningStrategy_zero_iff`, and
`hasWinningStrategy_zero_iff_hasWinningI`), and a strategy of player `1` wins iff its replies
`i ↦ τ [i]` do (`winning_one_iff`), with the same computability
(`exists_computable_winning_one_iff`, `exists_computable_winning_zero`).

## References

* [M. O. Rabin, *Effective computability of winning strategies*][Rabin1957]
-/

namespace DiagonaLean.Games.Rabin

open DiagonaLean.Foundations.Games DiagonaLean.Foundations.Computability

/-! ### The closed forms -/

/-- Player I wins the play `i`, `j`, `k` when `g k = i + j`. -/
def PlayerIWins (g : ℕ → ℕ) (i j k : ℕ) : Prop := g k = i + j

/-- A strategy for Player II chooses a reply to the opening and wins against every last move. -/
def WinningII (g strategy : ℕ → ℕ) : Prop :=
  ∀ i k, ¬ PlayerIWins g i (strategy i) k

/-- Player I can choose an opening and a final move as a function of Player II's reply. -/
def HasWinningI (g : ℕ → ℕ) : Prop :=
  ∃ (i : ℕ) (last : ℕ → ℕ), ∀ j, PlayerIWins g i j (last j)

/-! ### Strategies of the game -/

/-- The strategy of player `0` that opens with `i` and answers `j` with `last j`. -/
def strategyZero (i : ℕ) (last : ℕ → ℕ) : Strategy ℕ :=
  fun h => if h.length = 0 then i else last (h.getD 1 0)

/-- The strategy of player `1` that replies `s i` to the opening `i`. -/
def strategyOne (s : ℕ → ℕ) : Strategy ℕ := fun h => s (h.getD 0 0)

@[simp] theorem strategyZero_nil (i : ℕ) (last : ℕ → ℕ) : strategyZero i last [] = i := rfl

@[simp] theorem strategyZero_pair (i : ℕ) (last : ℕ → ℕ) (a j : ℕ) :
    strategyZero i last [a, j] = last j := rfl

@[simp] theorem strategyOne_single (s : ℕ → ℕ) (i : ℕ) : strategyOne s [i] = s i := rfl

/-- **Player `0` wins, stated by plays**: some strategy `σ` of player `0` makes `g k = i + j` hold
for the three moves of its play against every strategy `τ` of player `1`. -/
theorem hasWinningStrategy_zero_iff_exists_strategy (g : ℕ → ℕ) :
    (game g).HasWinningStrategy 0 ↔
      ∃ σ, ∀ τ, g (play σ τ 2) = play σ τ 0 + play σ τ 1 :=
  exists_congr fun σ => Game.winning_free_zero σ _

/-- **Player `0` has a winning strategy in Rabin's game iff `∃ i, ∀ j, ∃ k, g k = i + j`.** -/
theorem hasWinningStrategy_zero_iff (g : ℕ → ℕ) :
    (game g).HasWinningStrategy 0 ↔ ∃ i, ∀ j, ∃ k, g k = i + j := by
  simp only [Game.HasWinningStrategy, game, Game.winning_free_zero, Set.mem_ofPred_eq, play_zero,
    play_one, play_two]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ [], fun j => ⟨_, hσ fun _ => j⟩⟩
  · rintro ⟨i, h⟩
    choose k hk using h
    exact ⟨strategyZero i k, fun τ => by simpa using hk (τ [i])⟩

/-- **A strategy of player `1` wins iff its replies do.** -/
theorem winning_one_iff (g : ℕ → ℕ) (τ : Strategy ℕ) :
    (game g).Winning 1 τ ↔ WinningII g fun i => τ [i] := by
  simp only [game, Game.winning_free_one, Set.mem_ofPred_eq, play_zero, play_one, play_two,
    WinningII, PlayerIWins]
  exact ⟨fun h i k => by simpa using h (strategyZero i fun _ => k), fun h σ => h _ _⟩

/-- Player `1` has a winning strategy iff some reply function wins. -/
theorem hasWinningStrategy_one_iff (g : ℕ → ℕ) :
    (game g).HasWinningStrategy 1 ↔ ∃ s, WinningII g s := by
  simp only [Game.HasWinningStrategy, winning_one_iff]
  exact ⟨fun ⟨τ, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨strategyOne s, by simpa using h⟩⟩

/-- Player `1` has a computable winning strategy iff some computable reply function wins. -/
theorem exists_computable_winning_one_iff (g : ℕ → ℕ) :
    (∃ τ, Computable τ ∧ (game g).Winning 1 τ) ↔ ∃ s, Computable s ∧ WinningII g s := by
  simp only [winning_one_iff]
  constructor
  · rintro ⟨τ, hτ, h⟩
    exact ⟨_, hτ.comp (Computable.list_cons.comp Computable.id (Computable.const [])), h⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨strategyOne s, ?_, by simpa using h⟩
    exact hs.comp ((Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 0))

/-- **Player `0`'s winning strategies in Rabin's game, as the closed form `HasWinningI`**: player
`0` has a winning strategy iff `∃ i last, ∀ j, g (last j) = i + j`. -/
theorem hasWinningStrategy_zero_iff_hasWinningI (g : ℕ → ℕ) :
    (game g).HasWinningStrategy 0 ↔ HasWinningI g := by
  rw [hasWinningStrategy_zero_iff]
  exact ⟨fun ⟨i, h⟩ => ⟨i, fun j => (h j).choose, fun j => (h j).choose_spec⟩,
    fun ⟨i, last, h⟩ => ⟨i, fun j => ⟨last j, h j⟩⟩⟩

/-- The problem unfolded to the closed form. -/
theorem decisionProblem_iff (c : PrimrecCode) : DecisionProblem c ↔ HasWinningI c.eval :=
  hasWinningStrategy_zero_iff_hasWinningI _

/-- Player I wins exactly when the range of the payoff contains a tail of the naturals. -/
theorem hasWinningI_iff_finite_compl (g : ℕ → ℕ) :
    HasWinningI g ↔ (Set.range g)ᶜ.Finite := by
  rw [Set.finite_iff_bddAbove]
  constructor
  · rintro ⟨i, last, hw⟩
    refine ⟨i, fun n hn => ?_⟩
    by_contra! h
    exact hn ⟨last (n - i), (hw (n - i)).trans (by omega)⟩
  · rintro ⟨b, hb⟩
    have h (j : ℕ) : b + 1 + j ∈ Set.range g := by
      by_contra hn
      have := hb (show b + 1 + j ∈ (Set.range g)ᶜ from hn)
      omega
    exact ⟨b + 1, fun j => (h j).choose, fun j => (h j).choose_spec⟩

/-- Player II wins exactly when the range of the payoff misses infinitely many numbers. -/
theorem exists_winningII_iff_infinite_compl (g : ℕ → ℕ) :
    (∃ s, WinningII g s) ↔ (Set.range g)ᶜ.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · rintro ⟨s, hs⟩ a
    refine ⟨a + 1 + s (a + 1), ?_, by omega⟩
    rintro ⟨k, hk⟩
    exact hs (a + 1) k hk
  · intro h
    choose n hn hlt using h
    refine ⟨fun i => n i - i, fun i k hk => hn i ⟨k, ?_⟩⟩
    exact hk.trans (Nat.add_sub_of_le (hlt i).le)

/-- Exactly one of the two players has a winning strategy for any payoff. -/
theorem winningII_iff_not_hasWinningI (g : ℕ → ℕ) :
    (∃ s, WinningII g s) ↔ ¬ HasWinningI g := by
  rw [exists_winningII_iff_infinite_compl, hasWinningI_iff_finite_compl]
  rfl

/-- For computable payoffs, search for a preimage implements I's winning final response. -/
theorem exists_computable_last {g : ℕ → ℕ} (hg : Computable g) (hw : HasWinningI g) :
    ∃ (i : ℕ) (last : ℕ → ℕ), Computable last ∧ ∀ j, PlayerIWins g i j (last j) := by
  obtain ⟨i, last, hi⟩ := hw
  have he (j : ℕ) : ∃ k, g k = i + j := ⟨last j, hi j⟩
  refine ⟨i, _, Computable.find (P := fun j k => g k = i + j) ?_ he, fun j => Nat.find_spec _⟩
  apply Computable.computablePred
  exact Primrec.eq.decide.to_comp.comp (hg.comp Computable.snd) (by fun_prop)

/-- II can play computably exactly when the missing numbers contain an infinite c.e. set,
expressed as the infinite range of a total computable enumeration. -/
theorem computable_winningII_iff_infinite_range (g : ℕ → ℕ) :
    (∃ s, Computable s ∧ WinningII g s) ↔
      ∃ f : ℕ → ℕ, Computable f ∧ (Set.range f).Infinite ∧ Set.range f ⊆ (Set.range g)ᶜ := by
  constructor
  · rintro ⟨s, hs, hw⟩
    refine ⟨fun i => i + s i, ?_, Set.infinite_iff_exists_gt.mpr ?_, ?_⟩
    · fun_prop (disch := assumption)
    · intro a
      exact ⟨_, ⟨a + 1, rfl⟩, by dsimp; omega⟩
    · rintro _ ⟨i, rfl⟩ ⟨k, hk⟩
      exact hw i k hk
  · rintro ⟨f, hf, hi, hgap⟩
    have he (i : ℕ) : ∃ k, i ≤ f k := by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Set.infinite_iff_exists_gt.mp hi i
      exact ⟨k, hk.le⟩
    have hfind : Computable (fun i => Nat.find (he i)) := by
      apply Computable.find (P := fun i k => i ≤ f k) _ he
      apply Computable.computablePred
      exact Primrec.nat_le.decide.to_comp.comp Computable.fst (hf.comp Computable.snd)
    refine ⟨fun i => f (Nat.find (he i)) - i, ?_, fun i k hk => ?_⟩
    · fun_prop (disch := assumption)
    · apply hgap ⟨Nat.find (he i), rfl⟩
      exact ⟨k, hk.trans (Nat.add_sub_of_le (Nat.find_spec (he i)))⟩

/-- For a computable payoff, a winning player `0` has a computable winning strategy: search for a
preimage of `i + j`. -/
theorem exists_computable_winning_zero {g : ℕ → ℕ} (hg : Computable g)
    (hw : (game g).HasWinningStrategy 0) :
    ∃ σ, Computable σ ∧ (game g).Winning 0 σ := by
  obtain ⟨i, he⟩ := (hasWinningStrategy_zero_iff g).1 hw
  have hlast : Computable fun j => Nat.find (he j) := by
    refine Computable.find (P := fun j k => g k = i + j) ?_ he
    apply Computable.computablePred
    exact Primrec.eq.decide.to_comp.comp (hg.comp Computable.snd) (by fun_prop)
  refine ⟨strategyZero i fun j => Nat.find (he j), ?_, ?_⟩
  · have hc : Computable fun h : List ℕ => decide (h.length = 0) :=
      (Primrec.eq.decide.comp Primrec.list_length (Primrec.const 0)).to_comp
    have h := Computable.cond hc (Computable.const i)
      (hlast.comp ((Primrec.list_getD 0).to_comp.comp Computable.id (Computable.const 1)))
    refine h.of_eq fun h => ?_
    by_cases h0 : h.length = 0 <;> simp [strategyZero, h0]
  · simp only [game, Game.winning_free_zero, Set.mem_ofPred_eq, play_zero, play_one, play_two]
    intro τ
    simpa using Nat.find_spec (he (τ [i]))

end DiagonaLean.Games.Rabin
