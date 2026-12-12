/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.CFGame.Basic

@[expose] public section

/-! # The attractor of a context-free game

The problem is stated with strategies and plays (`Basic.lean`). The proofs use an inductive form:
`Reach G w`, the least set of words that contains the target and contains a word as soon as Juliet
can pick a non-terminal in it such that every rule leads into the set. Juliet wins from `w` iff one
move leads, whatever the rule, into the attractor (`wins_iff`). The invariance of the winner under
an injective renaming of letters is proved on this form (`wins_map_iff`).

## Main definitions

* `Reach G w`: the attractor.

## Main statements

* `wins_iff`: winning strategies, by one move into the attractor.
* `wins_map_iff`: renaming letters injectively does not change the winner.

## References

* [A. Muscholl, T. Schwentick, L. Segoufin,
  *Active Context-Free Games*][MuschollSchwentickSegoufin2006], Section 2
-/

namespace DiagonaLean.Games.CFGame

open DiagonaLean.Foundations.Rewriting (Word)

variable {α : Type}

/-- The word `w` is in the target of `G`, or Juliet can pick a position holding a non-terminal `a`
such that, whatever rule `a → b :: x` Romeo applies there, this holds again for the word reached. -/
inductive Reach (G : Game α) : List α → Prop
  /-- The word is in the target. -/
  | target {w : List α} (h : w ∈ G.target.matches') : Reach G w
  /-- Juliet picks the non-terminal `a` between `u` and `v`. -/
  | move {w : List α} (u v : List α) (a : α) (hw : w = u ++ a :: v)
      (ha : IsNonterminal G.rules a)
      (h : ∀ b x, (a, b, x) ∈ G.rules → Reach G (u ++ b :: x ++ v)) : Reach G w

/-! ### Winning strategies -/

section Strategies

variable {G : Game α}

/-- A round on the prefix `u` of `u ++ a :: v` rewrites `a`. -/
private theorem round_split {R : Rules α} {u v w' : Word α} {a : α}
    (h : Round R (u ++ a :: v) u w') : ∃ b x, (a, b, x) ∈ R ∧ w' = u ++ (b :: x) ++ v := by
  obtain ⟨a', b, x, v', he, hr, hw⟩ := h
  obtain ⟨rfl, rfl⟩ := List.cons.inj (List.append_cancel_left he)
  exact ⟨b, x, hr, hw⟩

/-- `σ` wins from `w` after at least `m` rounds. -/
private def WinsAfter (G : Game α) (σ : Strategy α) (w : Word α) (m : ℕ) : Prop :=
  ∀ W, Play G.rules σ w W → ∃ n, m ≤ n ∧
    (∀ k < n, Round G.rules (W k) (choice σ W k) (W (k + 1))) ∧ W n ∈ G.target.matches'

/-- If Juliet can win from every word that her move on `a` can lead to, she wins from the word,
after at least one round, by making that move. -/
private theorem exists_winsAfter_of_move {u v : Word α} {a : α} (ha : IsNonterminal G.rules a)
    (h : ∀ b x, (a, b, x) ∈ G.rules → ∃ σ, WinsAfter G σ (u ++ b :: x ++ v) 0) :
    ∃ σ, WinsAfter G σ (u ++ a :: v) 1 := by
  classical
  let next (w' : Word α) : Strategy α :=
    if hw : ∃ σ, WinsAfter G σ w' 0 then hw.choose else fun _ => []
  let σ : Strategy α := fun
    | _ :: w' :: h => next w' (w' :: h)
    | _ => u
  refine ⟨σ, fun W ⟨h0, hstep⟩ => ?_⟩
  have h1 : Round G.rules (W 0) u (W 1) := by
    obtain ⟨⟨a', b, x⟩, hr, rfl⟩ := ha
    exact hstep 0 ⟨_, a', b, x, v, h0, hr, rfl⟩
  obtain ⟨b, x, hr, hW1⟩ := round_split (h0 ▸ h1)
  have hex : ∃ σ, WinsAfter G σ (W 1) 0 := hW1 ▸ h b x hr
  -- from the second word on, the play follows the strategy chosen for that word
  have hshift : ∀ n, choice σ W (n + 1) = choice (next (W 1)) (fun n => W (n + 1)) n := fun n => by
    simp [choice, σ, List.range_succ_eq_map (n := n + 1), List.range_succ_eq_map (n := n),
      Function.comp_def]
  have hnext : WinsAfter G (next (W 1)) (W 1) 0 := by
    simpa only [next, dite_eq_left hex] using hex.choose_spec
  obtain ⟨n, -, hrounds, htarget⟩ := hnext (fun n => W (n + 1))
    ⟨rfl, fun n hn => by
      simpa only [← hshift] using hstep (n + 1) (by simpa only [hshift] using hn)⟩
  refine ⟨n + 1, by omega, fun k hk => ?_, htarget⟩
  cases k with
  | zero => exact h1
  | succ k => simpa only [hshift] using hrounds k (by omega)

/-- From the attractor Juliet has a winning strategy. -/
private theorem exists_winsAfter_of_reach {w : Word α} (h : Reach G w) :
    ∃ σ, WinsAfter G σ w 0 := by
  induction h with
  | target hw =>
    exact ⟨fun _ => [], fun W hW => ⟨0, le_rfl, by simp, hW.1 ▸ hw⟩⟩
  | move u v a hw ha _ ih =>
    obtain ⟨σ, hσ⟩ := exists_winsAfter_of_move ha ih
    refine ⟨σ, hw ▸ fun W hW => ?_⟩
    obtain ⟨n, -, h⟩ := hσ W hW
    exact ⟨n, Nat.zero_le _, h⟩

/-- A winning strategy leads, after one round, into the attractor: otherwise Romeo can keep every
word outside it, and the target is inside. -/
private theorem exists_move_of_wins {w : Word α} (h : Wins G w) :
    ∃ u v a, w = u ++ a :: v ∧ IsNonterminal G.rules a ∧
      ∀ b x, (a, b, x) ∈ G.rules → Reach G (u ++ b :: x ++ v) := by
  classical
  obtain ⟨σ, hσ⟩ := h
  by_contra hout
  -- Romeo answers with a word outside the attractor, if he can
  let Good (h : History α) (w' : Word α) : Prop := Round G.rules (h.getLastD w) (σ h) w' ∧
    ((∃ w'', Round G.rules (h.getLastD w) (σ h) w'' ∧ ¬ Reach G w'') → ¬ Reach G w')
  let reply (h : History α) : Word α := if hx : ∃ w', Good h w' then hx.choose else w
  have hreply : ∀ h w', Round G.rules (h.getLastD w) (σ h) w' → Good h (reply h) := by
    intro h w' hw'
    have hx : ∃ w', Good h w' := by
      by_cases hy : ∃ w'', Round G.rules (h.getLastD w) (σ h) w'' ∧ ¬ Reach G w''
      · exact hy.imp fun _ hy => ⟨hy.1, fun _ => hy.2⟩
      · exact ⟨w', hw', fun h => absurd h hy⟩
    simpa only [reply, dite_eq_left hx] using hx.choose_spec
  let hist : ℕ → History α := fun n => Nat.rec [w] (fun _ h => h ++ [reply h]) n
  let W (n : ℕ) : Word α := (hist n).getLastD w
  have hW : ∀ n, W (n + 1) = reply (hist n) := fun n => by simp [W, hist]
  have hhist : ∀ n, (List.range (n + 1)).map W = hist n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, ih, List.map_singleton, hW]
  have hchoice : ∀ n, choice σ W n = σ (hist n) := fun n => by rw [choice, hhist]
  have hplay : Play G.rules σ w W := by
    refine ⟨rfl, fun n ⟨w', hw'⟩ => ?_⟩
    rw [hchoice] at hw' ⊢
    exact hW n ▸ (hreply _ _ hw').1
  -- a round from a word with no good move of Juliet leads outside the attractor
  have hstep : ∀ n, Round G.rules (W n) (choice σ W n) (W (n + 1)) →
      (¬ ∃ u v a, W n = u ++ a :: v ∧ IsNonterminal G.rules a ∧
        ∀ b x, (a, b, x) ∈ G.rules → Reach G (u ++ b :: x ++ v)) → ¬ Reach G (W (n + 1)) := by
    intro n hr hno
    rw [hchoice] at hr
    refine hW n ▸ (hreply _ _ hr).2 ?_
    obtain ⟨a, b, x, v, he, hab, -⟩ := hr
    by_contra hx
    refine hno ⟨_, v, a, he, ⟨_, hab, rfl⟩, fun b' x' hr' => by_contra fun hn => hx ?_⟩
    exact ⟨_, ⟨a, b', x', v, he, hr', rfl⟩, hn⟩
  obtain ⟨n, hn, hrounds, htarget⟩ := hσ W hplay
  have hlose : ∀ k, k + 1 ≤ n → ¬ Reach G (W (k + 1)) := by
    intro k
    induction k with
    | zero => exact fun hk => hstep 0 (hrounds 0 hk) hout
    | succ k ih =>
      intro hk
      refine hstep (k + 1) (hrounds _ hk) fun ⟨u, v, a, he, ha, h⟩ => ?_
      exact ih (by omega) (.move u v a he ha h)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  simp only [Nat.zero_add] at htarget hlose
  exact hlose m le_rfl (.target htarget)

/-- **Juliet wins from `w` iff one of her moves leads, whatever the rule, into the attractor.** -/
theorem wins_iff {w : Word α} : Wins G w ↔ ∃ u v a, w = u ++ a :: v ∧ IsNonterminal G.rules a ∧
    ∀ b x, (a, b, x) ∈ G.rules → Reach G (u ++ b :: x ++ v) := by
  refine ⟨exists_move_of_wins, fun ⟨u, v, a, hw, ha, h⟩ => ?_⟩
  exact hw ▸ exists_winsAfter_of_move ha fun b x hr => exists_winsAfter_of_reach (h b x hr)

end Strategies

/-! ### Renaming letters -/

section Map

variable {β : Type}

variable {f : α → β} {G : Game α}

/-- A rule of the renamed game for a renamed letter `f a` is the renaming of a rule for `a`, when
`f` is injective. -/
theorem mem_map_rules (hf : Function.Injective f) {a : α} {b' : β} {x' : List β} :
    (f a, b', x') ∈ (G.map f).rules ↔ ∃ b x, (a, b, x) ∈ G.rules ∧ b' = f b ∧ x' = x.map f := by
  simp only [Game.map, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a₀, b, x⟩, hr, ha, rfl, rfl⟩
    obtain rfl := hf ha
    exact ⟨b, x, hr, rfl, rfl⟩
  · rintro ⟨b, x, hr, rfl, rfl⟩
    exact ⟨(a, b, x), hr, rfl, rfl, rfl⟩

/-- A renamed letter is a non-terminal of the renamed game iff the letter is one of the game, when
`f` is injective. -/
theorem isNonterminal_map (hf : Function.Injective f) {a : α} :
    IsNonterminal (G.map f).rules (f a) ↔ IsNonterminal G.rules a := by
  constructor
  · rintro ⟨⟨a', b', x'⟩, hr, rfl⟩
    obtain ⟨b, x, hr', -, -⟩ := (mem_map_rules hf).1 hr
    exact ⟨(a, b, x), hr', rfl⟩
  · rintro ⟨⟨a', b, x⟩, hr, rfl⟩
    exact ⟨(f a', f b, x.map f), (mem_map_rules hf).2 ⟨b, x, hr, rfl, rfl⟩, rfl⟩

/-- Renaming keeps winning words winning. -/
theorem reach_map (hf : Function.Injective f) {w : List α} (h : Reach G w) :
    Reach (G.map f) (w.map f) := by
  induction h with
  | target hw =>
    refine .target ?_
    rw [Game.map, RegularExpression.matches'_map]
    exact ⟨_, hw, rfl⟩
  | move u v a hw ha _ ih =>
    subst hw
    refine .move (u.map f) (v.map f) (f a) (by simp) ((isNonterminal_map hf).2 ha) ?_
    intro b' x' hr
    obtain ⟨b, x, hr', rfl, rfl⟩ := (mem_map_rules hf).1 hr
    simpa using ih b x hr'

/-- Renaming reflects winning words, when `f` is injective. -/
theorem reach_of_reach_map (hf : Function.Injective f) {w' : List β}
    (h : Reach (G.map f) w') : ∀ w : List α, w' = w.map f → Reach G w := by
  induction h with
  | target hw =>
    intro w rfl
    rw [Game.map, RegularExpression.matches'_map] at hw
    obtain ⟨w₀, hw₀, he⟩ := hw
    obtain rfl := (List.map_injective_iff.2 hf) he
    exact .target hw₀
  | move u' v' a' hw ha _ ih =>
    intro w hw'
    rw [hw'] at hw
    obtain ⟨u, r, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 hw
    obtain ⟨a, v, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
    refine .move u v a rfl ((isNonterminal_map hf).1 ha) fun b x hbx => ?_
    exact ih (f b) (x.map f) ((mem_map_rules hf).2 ⟨b, x, hbx, rfl, rfl⟩) _ (by simp)

/-- **Juliet wins a renamed game iff she wins the game**, when the renaming is injective. -/
theorem wins_map_iff (hf : Function.Injective f) {w : List α} :
    Wins (G.map f) (w.map f) ↔ Wins G w := by
  rw [wins_iff, wins_iff]
  constructor
  · rintro ⟨u', v', a', hw, ha, h⟩
    obtain ⟨u, r, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 hw
    obtain ⟨a, v, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
    refine ⟨u, v, a, rfl, (isNonterminal_map hf).1 ha, fun b x hbx => ?_⟩
    exact reach_of_reach_map hf (h (f b) (x.map f) ((mem_map_rules hf).2 ⟨b, x, hbx, rfl, rfl⟩))
      _ (by simp)
  · rintro ⟨u, v, a, rfl, ha, h⟩
    refine ⟨u.map f, v.map f, f a, by simp, (isNonterminal_map hf).2 ha, fun b' x' hr => ?_⟩
    obtain ⟨b, x, hr', rfl, rfl⟩ := (mem_map_rules hf).1 hr
    simpa using reach_map hf (h b x hr')

end Map

end DiagonaLean.Games.CFGame
