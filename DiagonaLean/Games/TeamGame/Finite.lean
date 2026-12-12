/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.TeamGame.Winning

@[expose] public section

/-! # The positions and actions of the game of a list machine, as finite lists

From complete lists of states and tape symbols, `allCells`, `allMoves` and `allPos` list the cells,
the actions, and the positions of the game whose Init counter is at most `n`
(`mem_allCells`, `mem_allMoves`, `mem_allPos`). For `n` the length of the initial row, the
successors of a listed position are listed (`succs_closed`).

The lists need not be complete. When every symbol is listed, the successors of a listed position
for a listed action of player 0 are listed (`succs_closed_of_mem`). When moreover every state that
`δ` enters and the state of the initial configuration are listed, the strategies of `Winning.lean`
choose listed actions (`stratStop_mem`, `stratOut_mem`), so the team wins either variant with
strategies choosing listed actions iff it wins it at all (`winReachIn_iff_halts`,
`winSafetyIn_iff_not_halts`). This is what a reduction on numeric states, which are not a finite
type, needs.
-/

namespace DiagonaLean.Games.TeamGame

open DiagonaLean.Foundations.Computability.ListMachine

variable {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]

/-- The cells with states from `qs` and symbols from `cs`. -/
def allCells (qs : List Q) (cs : List Γ) : List (Cell Q Γ) :=
  cs.map .plain ++ qs.flatMap fun q => cs.map (.head q)

/-- The actions with cells from `allCells qs cs`. -/
def allMoves (qs : List Q) (cs : List Γ) : List (Move Q Γ) :=
  (allCells qs cs).map .out ++ [.fin, .stop, .idle]

/-- The positions with cells from `allCells qs cs` and Init counter at most `n`. -/
def allPos (qs : List Q) (cs : List Γ) (n : ℕ) : List (Pos Q Γ) :=
  [.start, .wait false, .wait true, .succ₀, .ok, .err, .hlt] ++
    (List.range (n + 1)).flatMap (fun i => [.init i true, .init i false]) ++
    [false, true].flatMap (fun a => [false, true].flatMap fun b =>
      [false, true].map fun c => .eq a b c) ++
    [false, true].flatMap fun b => (none :: (allCells qs cs).map some).flatMap fun l =>
      (allCells qs cs).flatMap fun m => (List.range 3).map fun c => .succ b l m c

/-- A position with Init counter at most `n` and Succ counter at most `2`. -/
def Bounded (n : ℕ) : Pos Q Γ → Prop
  | .init i _ => i ≤ n
  | .succ _ _ _ c => c ≤ 2
  | _ => True

section Lists

variable {qs : List Q} {cs : List Γ} (hqs : ∀ q, q ∈ qs) (hcs : ∀ c, c ∈ cs)
include hqs hcs

omit [DecidableEq Q] [DecidableEq Γ] in
/-- Every cell is listed. -/
theorem mem_allCells (x : Cell Q Γ) : x ∈ allCells qs cs := by
  rcases x with c | ⟨q, c⟩ <;> simp [allCells, hqs, hcs]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- Every action is listed. -/
theorem mem_allMoves (a : Move Q Γ) : a ∈ allMoves qs cs := by
  rcases a with x | _ | _ | _ <;> simp [allMoves, mem_allCells hqs hcs]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The listed positions are the bounded ones. -/
theorem mem_allPos {n : ℕ} (p : Pos Q Γ) : p ∈ allPos qs cs n ↔ Bounded n p := by
  rcases p with _ | b | ⟨i, b⟩ | ⟨a, b, c⟩ | _ | ⟨b, l, m, c⟩ | _ | _ | _ <;>
    simp only [allPos, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.mem_cons,
        reduceCtorEq, List.mem_append, List.mem_flatMap, List.mem_range, Order.lt_add_one_iff,
        List.not_mem_nil, or_self, and_false, exists_const, mem_allCells hqs hcs, List.mem_map,
        exists_false, true_and, or_false, Bounded, Pos.wait.injEq, Bool.eq_false_or_eq_true_self,
        or_true, Pos.init.injEq, false_or, Pos.eq.injEq, iff_true, Pos.succ.injEq, Bool.false_eq,
        ↓existsAndEq, and_true, exists_and_left, exists_exists_eq_and, Bool.true_eq]
  · constructor
    · rintro ⟨a, ha, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> exact ha
    · intro hi; cases b <;> simp [hi]
  · cases a <;> cases b <;> cases c <;> simp
  · rcases l with _ | l <;> cases b <;> simp <;> omega

end Lists

/-- A step of a check keeps positions bounded by the length of the initial row. -/
theorem bounded_chk (δ : Q → Γ → Act Q Γ) (bl : Γ) (c₀ : List (Cell Q Γ)) {p : Pos Q Γ}
    (hp : Bounded c₀.length p) (a₀ a₁ : Move Q Γ) : Bounded c₀.length (chk δ bl c₀ p a₀ a₁) := by
  unfold chk
  split <;> (try split_ifs) <;> simp_all [Bounded]

/-- The successors of a bounded position are bounded. -/
theorem bounded_succs (δ : Q → Γ → Act Q Γ) (bl : Γ) (c₀ : List (Cell Q Γ)) (var : Variant)
    {p p' : Pos Q Γ} (hp : Bounded c₀.length p) {a₀ a₁ : Move Q Γ}
    (h : p' ∈ succs δ bl c₀ var p a₀ a₁) : Bounded c₀.length p' := by
  unfold succs at h
  split_ifs at h
  · rw [List.mem_singleton] at h; rw [h]; exact hp
  · rw [List.mem_singleton] at h; rw [h]; trivial
  · rw [List.mem_singleton] at h; rw [h]; trivial
  · rcases p with _ | b <;> simp only [natureMoves, List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [Bounded]
    · cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> trivial
  · rw [List.mem_singleton] at h; rw [h]; exact bounded_chk δ bl c₀ hp a₀ a₁

/-- **The listed positions are closed under successors**, for the length of the initial row. -/
theorem succs_closed {qs : List Q} {cs : List Γ} (hqs : ∀ q, q ∈ qs) (hcs : ∀ c, c ∈ cs)
    (δ : Q → Γ → Act Q Γ) (bl : Γ) (c₀ : List (Cell Q Γ)) (var : Variant) :
    ∀ p ∈ allPos qs cs c₀.length, ∀ a₀ a₁, ∀ p' ∈ succs δ bl c₀ var p a₀ a₁,
      p' ∈ allPos qs cs c₀.length := fun _ hp _ _ _ h =>
  (mem_allPos hqs hcs _).2 (bounded_succs δ bl c₀ var ((mem_allPos hqs hcs _).1 hp) h)

/-- The cells of a position are in `allCells qs cs`: those of a Succ position, and none for the
other positions. -/
def CellsIn (qs : List Q) (cs : List Γ) : Pos Q Γ → Prop
  | .succ _ l m _ => (∀ x ∈ l, x ∈ allCells qs cs) ∧ m ∈ allCells qs cs
  | _ => True

/-- The state that an action enters, if any, is in `qs`. -/
def ActIn (qs : List Q) : Act Q Γ → Prop
  | .halt => True
  | .stay q _ => q ∈ qs
  | .right q _ => q ∈ qs
  | .left q _ => q ∈ qs

omit [DecidableEq Q] [DecidableEq Γ] in
/-- A cell without the head is listed iff its symbol is. -/
@[simp] theorem plain_mem_allCells {qs : List Q} {cs : List Γ} {c : Γ} :
    Cell.plain c ∈ allCells qs cs ↔ c ∈ cs := by
  simp [allCells]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- A head is listed iff its state and its symbol are. -/
@[simp] theorem head_mem_allCells {qs : List Q} {cs : List Γ} {q : Q} {c : Γ} :
    Cell.head q c ∈ allCells qs cs ↔ q ∈ qs ∧ c ∈ cs := by
  simp [allCells]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- An output is listed iff its cell is. -/
@[simp] theorem out_mem_allMoves {qs : List Q} {cs : List Γ} {x : Cell Q Γ} :
    Move.out x ∈ allMoves qs cs ↔ x ∈ allCells qs cs := by
  simp [allMoves]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The listed positions are the bounded ones whose cells are listed. -/
theorem mem_allPos_iff {qs : List Q} {cs : List Γ} {n : ℕ} (p : Pos Q Γ) :
    p ∈ allPos qs cs n ↔ Bounded n p ∧ CellsIn qs cs p := by
  rcases p with _ | b | ⟨i, b⟩ | ⟨a, b, c⟩ | _ | ⟨b, l, m, c⟩ | _ | _ | _ <;>
    simp only [allPos, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.mem_cons,
        reduceCtorEq, List.mem_append, List.mem_flatMap, List.mem_range, Order.lt_add_one_iff,
        List.not_mem_nil, or_self, and_false, exists_const, List.mem_map,
        exists_false, or_false, Bounded, CellsIn, Pos.wait.injEq,
        Bool.eq_false_or_eq_true_self, or_true, Pos.init.injEq, false_or, Pos.eq.injEq, iff_true,
        Pos.succ.injEq, Bool.false_eq, ↓existsAndEq, and_true, Bool.true_eq]
  · constructor
    · rintro ⟨a, ha, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> exact ha
    · intro hi; cases b <;> simp [hi]
  · cases a <;> cases b <;> cases c <;> simp
  · rcases l with _ | l <;> cases b <;> simp <;> grind

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The start is listed. -/
theorem start_mem_allPos {qs : List Q} {cs : List Γ} {n : ℕ} :
    (.start : Pos Q Γ) ∈ allPos qs cs n :=
  (mem_allPos_iff _).2 ⟨trivial, trivial⟩

/-- A step of a check keeps the cells of a position listed, for a listed action of player 0,
when the blank is listed. -/
theorem cellsIn_chk {qs : List Q} {cs : List Γ} (δ : Q → Γ → Act Q Γ) {bl : Γ} (hbl : bl ∈ cs)
    (c₀ : List (Cell Q Γ)) {p : Pos Q Γ} (hp : CellsIn qs cs p) {a₀ : Move Q Γ}
    (ha₀ : a₀ ∈ allMoves qs cs) (a₁ : Move Q Γ) : CellsIn qs cs (chk δ bl c₀ p a₀ a₁) := by
  unfold chk
  split <;> (try split_ifs) <;> simp_all [CellsIn]

/-- **The listed positions are closed under successors for listed actions of player 0**, for the
length of the initial row, when every symbol is listed. -/
theorem succs_closed_of_mem {qs : List Q} {cs : List Γ} (hcs : ∀ c, c ∈ cs)
    (δ : Q → Γ → Act Q Γ) (bl : Γ) (c₀ : List (Cell Q Γ)) (var : Variant) :
    ∀ p ∈ allPos qs cs c₀.length, ∀ a₀ ∈ allMoves qs cs, ∀ a₁, ∀ p' ∈ succs δ bl c₀ var p a₀ a₁,
      p' ∈ allPos qs cs c₀.length := by
  intro p hp a₀ ha₀ a₁ p' h
  rw [mem_allPos_iff] at hp ⊢
  refine ⟨bounded_succs δ bl c₀ var hp.1 h, ?_⟩
  unfold succs at h
  split_ifs at h
  · rw [List.mem_singleton] at h; rw [h]; exact hp.2
  · rw [List.mem_singleton] at h; rw [h]; trivial
  · rw [List.mem_singleton] at h; rw [h]; trivial
  · rcases p with _ | b <;> simp only [natureMoves, List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl | rfl | rfl | rfl <;> trivial
    · cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
        rcases h with rfl | rfl <;> trivial
  · rw [List.mem_singleton] at h; rw [h]; exact cellsIn_chk δ (hcs bl) c₀ hp.2 ha₀ a₁

/-! ### Strategies choosing listed actions -/

section Listed

variable {qs : List Q} {cs : List Γ} {δ : Q → Γ → Act Q Γ} {bl : Γ} {k₀ : Cfg Q Γ}

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The local rule gives a listed cell from a listed middle cell, when every symbol and every
state that `δ` enters are listed. -/
theorem localRule_mem (hcs : ∀ c, c ∈ cs) (hδ : ∀ q c, ActIn qs (δ q c))
    (l : Option (Cell Q Γ)) {m : Cell Q Γ} (hm : m ∈ allCells qs cs) (x : Cell Q Γ) :
    localRule δ l m x ∈ allCells qs cs := by
  unfold localRule
  rcases m with d | ⟨q, c⟩
  · simp only
    split
    · next q' h =>
      unfold fromLeft at h
      split at h
      · next q₁ c₁ =>
        have := hδ q₁ c₁
        split at h <;> simp_all [ActIn]
      · simp at h
    · split
      · next q' h =>
        unfold fromRight at h
        split at h
        · next q₁ c₁ =>
          have := hδ q₁ c₁
          split at h <;> simp_all [ActIn]
        · simp at h
      · simp [hcs]
  · have := hδ q c
    rw [head_mem_allCells] at hm
    simp only
    unfold afterHead
    split <;> simp_all [ActIn]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The cells of the tableau are listed, when every symbol, every state that `δ` enters and the
state of `k₀` are listed. -/
theorem tab_mem (hcs : ∀ c, c ∈ cs) (hδ : ∀ q c, ActIn qs (δ q c)) (hq : k₀.state ∈ qs) (t j : ℕ) :
    tab δ bl k₀ t j ∈ allCells qs cs := by
  induction t generalizing j with
  | zero =>
    simp only [tab, row, List.getD_eq_getElem?_getD]
    cases h : (cells k₀)[j]? with
    | none => simp [hcs]
    | some x =>
      have hx := List.mem_of_getElem? h
      simp only [cells, List.mem_append, List.mem_map, List.mem_cons] at hx
      rcases hx with ⟨c, -, rfl⟩ | rfl | ⟨c, -, rfl⟩ <;> simp [hcs, hq]
  | succ t ih => exact localRule_mem hcs hδ _ (ih j) _

omit [DecidableEq Q] [DecidableEq Γ] in
/-- The moves outputting a row of the tableau are listed. -/
theorem rowMove_mem (hcs : ∀ c, c ∈ cs) (hδ : ∀ q c, ActIn qs (δ q c)) (hq : k₀.state ∈ qs)
    (t j : ℕ) : rowMove (rowWord δ bl k₀ t) j ∈ allMoves qs cs := by
  unfold rowMove
  split_ifs with h
  · simp only [out_mem_allMoves, rowWord, List.getElem_map, List.getElem_range]
    exact tab_mem hcs hδ hq t _
  · simp [allMoves]
  · simp [allMoves]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- **The strategy of player 0 chooses listed actions.** -/
theorem stratStop_mem (hcs : ∀ c, c ∈ cs) (hδ : ∀ q c, ActIn qs (δ q c)) (hq : k₀.state ∈ qs)
    (stopAt : Option ℕ) (h : List Bool) : stratStop δ bl k₀ stopAt h ∈ allMoves qs cs := by
  unfold stratStop
  split
  · exact rowMove_mem hcs hδ hq _ _
  · split_ifs <;> simp [allMoves]

omit [DecidableEq Q] [DecidableEq Γ] in
/-- **The strategy of player 1 chooses listed actions.** -/
theorem stratOut_mem (hcs : ∀ c, c ∈ cs) (hδ : ∀ q c, ActIn qs (δ q c)) (hq : k₀.state ∈ qs)
    (h : List Bool) : stratOut δ bl k₀ h ∈ allMoves qs cs := by
  unfold stratOut
  split
  · exact rowMove_mem hcs hδ hq _ _
  · simp [allMoves]

/-- **The team wins the reachability variant with strategies choosing listed actions iff the
machine halts**, when every symbol, every state that `δ` enters and the state of `k₀` are
listed. -/
theorem winReachIn_iff_halts (hcs : ∀ c, c ∈ cs) (hδ : ∀ q c, ActIn qs (δ q c))
    (hq : k₀.state ∈ qs) :
    (∃ σ₀ σ₁ : List Bool → Move Q Γ, (∀ h, σ₀ h ∈ allMoves qs cs ∧ σ₁ h ∈ allMoves qs cs) ∧
      ∀ f, IsPlayA δ bl (cells k₀) .reach σ₀ σ₁ f → ∃ k, f k = .ok) ↔ Halts δ bl k₀ := by
  constructor
  · rintro ⟨σ₀, σ₁, -, hw⟩
    exact halts_of_winReach ⟨σ₀, σ₁, hw⟩
  · intro h
    obtain ⟨n, hw⟩ := exists_stratStop_winReach h
    exact ⟨_, _, fun h => ⟨stratStop_mem hcs hδ hq _ h, stratOut_mem hcs hδ hq h⟩, hw⟩

/-- **The team wins the safety variant with strategies choosing listed actions iff the machine
does not halt**, when every symbol, every state that `δ` enters and the state of `k₀` are
listed. -/
theorem winSafetyIn_iff_not_halts (hcs : ∀ c, c ∈ cs) (hδ : ∀ q c, ActIn qs (δ q c))
    (hq : k₀.state ∈ qs) :
    (∃ σ₀ σ₁ : List Bool → Move Q Γ, (∀ h, σ₀ h ∈ allMoves qs cs ∧ σ₁ h ∈ allMoves qs cs) ∧
      ∀ f, IsPlayA δ bl (cells k₀) .safety σ₀ σ₁ f → ∀ k, f k ≠ .err ∧ f k ≠ .hlt) ↔
        ¬ Halts δ bl k₀ := by
  constructor
  · rintro ⟨σ₀, σ₁, -, hw⟩
    exact not_halts_of_winSafety ⟨σ₀, σ₁, hw⟩
  · intro h
    exact ⟨_, _, fun h => ⟨stratStop_mem hcs hδ hq _ h, stratOut_mem hcs hδ hq h⟩,
      stratStop_winSafety h⟩

end Listed

end DiagonaLean.Games.TeamGame
