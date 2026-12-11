/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar
-/
module

public import DiagonaLean.Correspondence.MPCP.HaltToMPCP.Forward

@[expose] public section

/-! # A solution of the MPCP instance gives halting

Every solution of the MPCP instance `(startTile tm w, haltTiles tm)` comes from a halting run of
`tm` on `w` (`halt_if_mHasSolution`), for a machine that never writes a blank and never moves left
at the left end of the tape. The tiles of a solution are forced one step block at a time: the tape
letters force copy tiles (`copy_prefix_forced`), a state and the letter under the head force a
transition tile (`transition_forced`), and `#` forces the separator or the start tile
(`sep_forced`). Since the start tile may occur again inside a solution, the proof keeps a queue of
configurations reachable from the initial one, each still to be matched (`queueEncoding`), and
inducts on the length of the stack (`backward_aux`).

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
* [Y. Forster, E. Heiter, G. Smolka,
  *Verification of PCP-Related Computational Reductions in Coq*][ForsterHeiterSmolka2018]
-/

namespace DiagonaLean.Correspondence.MPCP.Reduction

open Cslib.Turing DiagonaLean.Correspondence.PCP DiagonaLean.Machines.Halt
  DiagonaLean.Machines.Halt.Encoding
  DiagonaLean.Foundations.Computability DiagonaLean.Foundations.Computability.Normalize

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Every tile in `haltTiles tm` is one of: copy, separator, no-move transition, right-move
  transition (interior or boundary), left-move transition, left or right absorb tile, or the final
  tile. Also exposes the TM-transition equation for each transition tile. -/
private theorem mem_haltTiles_top (tm : EncodableTM Symbol)
    (t : Tile (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol] (ht : t ∈ haltTiles tm) :
    (∃ a : Option Symbol, t = copyTile tm.toSingleTapeTM a) ∨
    t = sepTile tm.toSingleTapeTM ∨
    (∃ (q : tm.toSingleTapeTM.State) (a : Option Symbol) (qNew : Option tm.toSingleTapeTM.State)
        (w : Option Symbol),
        tm.toSingleTapeTM.tr q a = (⟨w, none⟩, qNew) ∧
          t = noMoveTile tm.toSingleTapeTM q a qNew w) ∨
    (∃ (q : tm.toSingleTapeTM.State) (a : Option Symbol) (qNew : Option tm.toSingleTapeTM.State)
        (w : Option Symbol),
        tm.toSingleTapeTM.tr q a = (⟨w, some Turing.Dir.right⟩, qNew) ∧
          (t = rightMoveTile tm.toSingleTapeTM q a qNew w ∨
            t = rightMoveBoundaryTile tm.toSingleTapeTM q a qNew w)) ∨
    (∃ (q : tm.toSingleTapeTM.State) (a : Option Symbol) (qNew : Option tm.toSingleTapeTM.State)
        (w : Option Symbol),
        tm.toSingleTapeTM.tr q a = (⟨w, some Turing.Dir.left⟩, qNew) ∧
          ∃ b : Option Symbol, t = leftMoveTile tm.toSingleTapeTM q a qNew w b) ∨
    (∃ a : Option Symbol, t = absorbLeftTile tm.toSingleTapeTM a) ∨
    (∃ a : Option Symbol, t = absorbRightTile tm.toSingleTapeTM a) ∨
    t = finalTile tm.toSingleTapeTM := by
  simp only [haltTiles, List.mem_append, List.mem_singleton] at ht
  rcases ht with ((((ht | rfl) | ht) | ht) | rfl)
  · simp only [copyTiles, List.mem_map] at ht
    obtain ⟨a, _, rfl⟩ := ht; exact Or.inl ⟨a, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · simp only [transitionTiles, List.mem_flatMap] at ht
    obtain ⟨⟨q, a⟩, _, ht⟩ := ht
    rcases h_tr : tm.toSingleTapeTM.tr q a with ⟨⟨w, dir⟩, qNew⟩
    cases dir with
    | none =>
      simp only [transitionTilesFor] at ht; rw [h_tr] at ht
      simp only [List.mem_singleton] at ht; subst ht
      exact Or.inr (Or.inr (Or.inl ⟨q, a, qNew, w, h_tr, rfl⟩))
    | some d => cases d with
      | right =>
        simp only [transitionTilesFor] at ht; rw [h_tr] at ht
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
        rcases ht with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, qNew, w, h_tr, Or.inl rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, qNew, w, h_tr, Or.inr rfl⟩)))
      | left =>
        simp only [transitionTilesFor] at ht; rw [h_tr] at ht
        simp only [List.mem_map] at ht; obtain ⟨b, _, rfl⟩ := ht
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, qNew, w, h_tr, b, rfl⟩))))
  · simp only [absorbTiles, List.mem_flatMap, absorbTilesFor,
               List.mem_cons, List.mem_nil_iff, or_false] at ht
    obtain ⟨a, _, (rfl | rfl)⟩ := ht
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

/-- The queue encoding: concatenate `encodeCfg tm.toSingleTapeTM c ++ [#]` for each `c` in the
list. -/
private def queueEncoding (tm : SingleTapeTM Symbol) :
    List tm.Cfg → List (Alpha tm.State Symbol)
  | []        => []
  | c :: rest => encodeCfg tm c ++ [#] ++ queueEncoding tm rest

/-- `queueEncoding tm []` is empty. -/
@[simp]
private theorem queueEncoding_nil (tm : SingleTapeTM Symbol) :
  queueEncoding tm [] = [] := rfl

/-- `queueEncoding tm (c :: rest)` prepends `encodeCfg tm c ++ [#]`. -/
@[simp]
private theorem queueEncoding_cons (tm : SingleTapeTM Symbol)
  (c : tm.Cfg) (rest : List tm.Cfg) :
  queueEncoding tm (c :: rest) = encodeCfg tm c ++ [#] ++ queueEncoding tm rest := rfl

/-- `queueEncoding` distributes over snoc with one element. -/
private theorem queueEncoding_append_single (tm : SingleTapeTM Symbol)
    (cfgs : List tm.Cfg) (c : tm.Cfg) :
    queueEncoding tm (cfgs ++ [c]) = queueEncoding tm cfgs ++ encodeCfg tm c ++ [#] := by
  induction cfgs with
  | nil => simp [queueEncoding]
  | cons _ _ ih => simp [queueEncoding, ih, List.append_assoc]

/-- `queueEncoding` distributes over snoc with two elements. -/
private theorem queueEncoding_append_pair (tm : SingleTapeTM Symbol)
    (cfgs : List tm.Cfg) (c1 c2 : tm.Cfg) :
    queueEncoding tm (cfgs ++ [c1, c2]) =
      queueEncoding tm cfgs ++ encodeCfg tm c1 ++ [#] ++ encodeCfg tm c2 ++ [#] := by
  induction cfgs with
  | nil => simp [queueEncoding]
  | cons _ _ ih => simp [queueEncoding, ih, List.append_assoc]

/-- If the tiles of `A` come from `startTile :: haltTiles tm`, `τ1 A = liftTape L ++ tail` and
  `tail` starts with neither `h⊥` nor a state, then `A` begins with the copy tiles of `L`. The start
  tile cannot occur among them: its top `[#]` does not match the first letter `↟ₜa` of
  `liftTape (a :: L)`. -/
private theorem copy_prefix_forced (tm : EncodableTM Symbol)
    (w_in : List Symbol) :
    ∀ (L : List (Option Symbol)) (A : Stack (Alpha tm.toSingleTapeTM.State Symbol))
      (tail : List (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol],
      (∀ t ∈ A, t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) →
      τ1 A = liftTape tm.toSingleTapeTM L ++ tail →
      (∀ x : List (Alpha tm.toSingleTapeTM.State Symbol), tail ≠ h⊥ :: x) →
      (∀ (q : tm.toSingleTapeTM.State) (x : List (Alpha tm.toSingleTapeTM.State Symbol)),
          tail ≠ ↟ₛq :: x) →
      ∃ A' : Stack (Alpha tm.toSingleTapeTM.State Symbol),
          A = L.map (copyTile tm.toSingleTapeTM) ++ A' ∧
          (∀ t ∈ A', t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) ∧
          τ1 A' = tail ∧
          τ2 A = liftTape tm.toSingleTapeTM L ++ τ2 A' := by
  intro L
  induction L with
  | nil =>
    intro A tail _ h_mem h_eq _ _
    exact ⟨A, by simp, h_mem, by simpa using h_eq, by simp⟩
  | cons a L ih =>
    intro A tail _ h_mem h_eq h_not_halt h_not_state
    cases A with
    | nil => simp_all [liftTape_cons]
    | cons t A_rest =>
      have h_t_in : t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
        h_mem t (List.mem_cons_self ..)
      have h_rest_in : ∀ s ∈ A_rest, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
        fun s hs => h_mem s (List.mem_cons_of_mem t hs)
      rw [τ1_cons, liftTape_cons, List.cons_append] at h_eq
      rcases List.mem_cons.mp h_t_in with rfl | h_t_lu
      · simp only [startTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _
        cases h_h
      · rcases mem_haltTiles_top tm t h_t_lu with
            ⟨a', rfl⟩
          | rfl
          | ⟨_, _, _, _, _, rfl⟩
          | ⟨_, _, _, _, _, rfl | rfl⟩
          | ⟨q', _, _, _, _, _, rfl⟩
          | ⟨_, rfl⟩
          | ⟨_, rfl⟩
          | rfl
        · simp only [copyTile_top, List.cons_append, List.nil_append] at h_eq
          injection h_eq with h_head h_tail
          injection h_head with h_a
          subst h_a
          obtain ⟨A', hA, hA_mem, hA_τ1, hA_τ2⟩ :=
            ih A_rest tail h_rest_in h_tail h_not_halt h_not_state
          refine ⟨A', ?_, hA_mem, hA_τ1, ?_⟩
          · simp [List.map_cons, hA]
          · simp [τ2_cons, copyTile_bot, hA_τ2, liftTape_cons]
        · simp at h_eq
        · simp at h_eq
        · simp at h_eq
        · simp at h_eq
        · simp only [leftMoveTile_top, List.cons_append, List.nil_append] at h_eq
          injection h_eq with _ h_rest
          cases L with
          | nil =>
            simp only [liftTape_nil, List.nil_append] at h_rest
            exact (h_not_state q' _ h_rest.symm).elim
          | cons _ _ =>
            simp only [liftTape_cons, List.cons_append] at h_rest
            injection h_rest with h_h
            cases h_h
        · simp only [absorbLeftTile_top, List.cons_append, List.nil_append] at h_eq
          injection h_eq with _ h_rest
          cases L with
          | nil =>
            simp only [liftTape_nil, List.nil_append] at h_rest
            exact (h_not_halt _ h_rest.symm).elim
          | cons _ _ =>
            simp only [liftTape_cons, List.cons_append] at h_rest
            injection h_rest with h_h
            cases h_h
        · simp at h_eq
        · simp at h_eq

/-- If the tiles of `A` come from `startTile :: haltTiles tm`,
  `τ1 A = liftTape L ++ ↟ₛq :: ↟ₜa :: rest` and the transition of `q` on `a` does not move left,
  then `A` begins with the copy tiles of `L`. -/
private theorem copy_prefix_forced_state_lead (tm : EncodableTM Symbol)
    (w_in : List Symbol) (q : tm.toSingleTapeTM.State) (a : Option Symbol) [Encodable Symbol]
    (h_not_left : ∀ (qNew : Option tm.toSingleTapeTM.State) (w : Option Symbol),
        tm.toSingleTapeTM.tr q a ≠ (⟨w, some Turing.Dir.left⟩, qNew)) :
    ∀ (L : List (Option Symbol)) (A : Stack (Alpha tm.toSingleTapeTM.State Symbol))
      (rest : List (Alpha tm.toSingleTapeTM.State Symbol)),
      (∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) →
      τ1 A = liftTape tm.toSingleTapeTM L ++ ↟ₛq :: ↟ₜa :: rest →
      ∃ A' : Stack (Alpha tm.toSingleTapeTM.State Symbol),
          A = L.map (copyTile tm.toSingleTapeTM) ++ A' ∧
          (∀ s ∈ A', s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) ∧
          τ1 A' = ↟ₛq :: ↟ₜa :: rest ∧
          τ2 A = liftTape tm.toSingleTapeTM L ++ τ2 A' := by
  intro L; induction L with
  | nil =>
    intro A rest h_mem h_eq
    exact ⟨A, by simp, h_mem, by simpa using h_eq, by simp⟩
  | cons a' L ih =>
    intro A rest h_mem h_eq
    cases A with
    | nil => simp [liftTape_cons] at h_eq
    | cons t A_rest =>
      have h_t_in : t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
        h_mem t (List.mem_cons_self ..)
      have h_rest_in : ∀ s ∈ A_rest, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
        fun s hs => h_mem s (List.mem_cons_of_mem t hs)
      rw [τ1_cons, liftTape_cons, List.cons_append] at h_eq
      rcases List.mem_cons.mp h_t_in with rfl | h_t_lu
      · simp only [startTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _; cases h_h
      · rcases mem_haltTiles_top tm t h_t_lu with
            ⟨_, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl | rfl⟩
          | ⟨q', a'', _, _, h_tr, b, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
        · simp only [copyTile_top, List.cons_append, List.nil_append] at h_eq
          injection h_eq with h_head h_tail; injection h_head with h_a; subst h_a
          obtain ⟨A', hA, hA_mem, hA_τ1, hA_τ2⟩ := ih A_rest rest h_rest_in h_tail
          exact ⟨A', by simp [List.map_cons, hA], hA_mem, hA_τ1,
                 by simp [τ2_cons, copyTile_bot, hA_τ2, liftTape_cons]⟩
        · simp at h_eq
        · simp at h_eq
        · simp at h_eq
        · simp at h_eq
        · simp only [leftMoveTile_top, List.cons_append, List.nil_append] at h_eq
          injection h_eq with _ h_rest1
          cases L with
          | nil =>
            simp only [liftTape_nil, List.nil_append] at h_rest1
            injection h_rest1 with h_q_eq h_rest2; injection h_q_eq with h_q_eq'; subst h_q_eq'
            injection h_rest2 with h_a_eq _; injection h_a_eq with h_a_eq'; subst h_a_eq'
            exact (h_not_left _ _ h_tr).elim
          | cons _ _ =>
            simp only [liftTape_cons, List.cons_append] at h_rest1
            injection h_rest1 with h_h; cases h_h
        · simp only [absorbLeftTile_top, List.cons_append, List.nil_append] at h_eq
          injection h_eq with _ h_rest
          cases L with
          | nil =>
            simp only [liftTape_nil, List.nil_append] at h_rest
            injection h_rest with h_h; cases h_h
          | cons _ _ =>
            simp only [liftTape_cons, List.cons_append] at h_rest
            injection h_rest with h_h; cases h_h
        · simp at h_eq
        · simp at h_eq

/-- If the tiles of `A` come from `startTile :: haltTiles tm` and `τ1 A` begins with
  `↟ₛq :: ↟ₜa`, then the first tile of `A` is a transition tile of `q` on `a`. -/
private theorem transition_forced (tm : EncodableTM Symbol) (w_in : List Symbol)
    (q : tm.toSingleTapeTM.State) (a : Option Symbol)
    (rest : List (Alpha tm.toSingleTapeTM.State Symbol))
    (A : Stack (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol]
    (h_mem : ∀ t ∈ A, t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm)
    (h_eq : τ1 A = ↟ₛq :: ↟ₜa :: rest) :
    ∃ (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
        (A' : Stack (Alpha tm.toSingleTapeTM.State Symbol)),
      A = tile :: A' ∧ tile ∈ transitionTilesFor tm.toSingleTapeTM q a ∧
      (∀ s ∈ A', s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) := by
  cases A with
  | nil => simp at h_eq
  | cons t A_rest =>
    have h_t_in : t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      h_mem t (List.mem_cons_self ..)
    have h_rest_in : ∀ s ∈ A_rest, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      fun s hs => h_mem s (List.mem_cons_of_mem t hs)
    refine ⟨t, A_rest, rfl, ?_, h_rest_in⟩
    rw [τ1_cons] at h_eq
    rcases List.mem_cons.mp h_t_in with rfl | h_t_lu
    · simp only [startTile_top, List.cons_append, List.nil_append] at h_eq
      injection h_eq with h_h _; cases h_h
    · rcases mem_haltTiles_top tm t h_t_lu with
          ⟨_, rfl⟩ | rfl | ⟨q', a', qNew, w, h_tr, rfl⟩ | ⟨q', a', qNew, w, h_tr, rfl | rfl⟩
        | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
      · simp only [copyTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _; cases h_h
      · simp only [sepTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _; cases h_h
      · simp only [noMoveTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h h_rest; injection h_h with h_q'; subst h_q'
        injection h_rest with h_a _; injection h_a with h_a'; subst h_a'
        simp only [transitionTilesFor]; rw [h_tr]; exact List.mem_singleton.mpr rfl
      · simp only [rightMoveTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h h_rest; injection h_h with h_q'; subst h_q'
        injection h_rest with h_a _; injection h_a with h_a'; subst h_a'
        simp only [transitionTilesFor]; rw [h_tr]; exact List.mem_cons_self
      · simp only [rightMoveBoundaryTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h h_rest; injection h_h with h_q'; subst h_q'
        injection h_rest with h_a _; injection h_a with h_a'; subst h_a'
        simp only [transitionTilesFor]; rw [h_tr]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp only [leftMoveTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _; cases h_h
      · simp only [absorbLeftTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _; cases h_h
      · simp only [absorbRightTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _; cases h_h
      · simp only [finalTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h_h _; cases h_h

/-- If the tiles of `A` come from `startTile :: haltTiles tm` and `τ1 A` begins with `#`, then the
  first tile of `A` is `sepTile`, which adds `[#]` to `τ2 A`, or `startTile`, which adds `#` and the
  encoding of the initial configuration. -/
private theorem sep_forced (tm : EncodableTM Symbol) (w_in : List Symbol)
    (rest : List (Alpha tm.toSingleTapeTM.State Symbol))
    (A : Stack (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol]
    (h_mem : ∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm)
    (h_eq : τ1 A = # :: rest) :
    ∃ A' : Stack (Alpha tm.toSingleTapeTM.State Symbol),
      ((A = sepTile tm.toSingleTapeTM :: A' ∧
        τ2 A = # :: τ2 A') ∨
       (A = startTile tm.toSingleTapeTM w_in :: A' ∧
        τ2 A = # :: encodeCfg tm.toSingleTapeTM (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) ++
          [#] ++ τ2 A')) ∧
      τ1 A' = rest ∧
      (∀ s ∈ A', s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) := by
  cases A with
  | nil => simp at h_eq
  | cons t A_rest =>
    have h_t_in : t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      h_mem t (List.mem_cons_self ..)
    have h_rest_in : ∀ s ∈ A_rest, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      fun s hs => h_mem s (List.mem_cons_of_mem t hs)
    rw [τ1_cons] at h_eq
    rcases List.mem_cons.mp h_t_in with rfl | h_t_lu
    · simp only [startTile_top, List.cons_append, List.nil_append] at h_eq
      injection h_eq with _ h_tail
      refine ⟨A_rest, Or.inr ⟨rfl, ?_⟩, h_tail, h_rest_in⟩
      simp [τ2_cons, startTile_bot, List.append_assoc]
    · rcases mem_haltTiles_top tm t h_t_lu with
          ⟨_, rfl⟩
        | rfl
        | ⟨_, _, _, _, _, rfl⟩
        | ⟨_, _, _, _, _, rfl | rfl⟩
        | ⟨_, _, _, _, _, _, rfl⟩
        | ⟨_, rfl⟩
        | ⟨_, rfl⟩
        | rfl
      · simp only [copyTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h
      · simp only [sepTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with _ h_tail
        refine ⟨A_rest, Or.inl ⟨rfl, ?_⟩, h_tail, h_rest_in⟩
        simp [τ2_cons, sepTile_bot]
      · simp only [noMoveTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h
      · simp only [rightMoveTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h
      · simp only [rightMoveBoundaryTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h
      · simp only [leftMoveTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h
      · simp only [absorbLeftTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h
      · simp only [absorbRightTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h
      · simp only [finalTile_top, List.cons_append, List.nil_append] at h_eq
        injection h_eq with h _; cases h

/-- `τ1 A` never contains `↟ₛq :: # :: …` as a sublist, for any `A ⊆ startTile :: haltTiles tm`.
  Used to discharge the alternative `rightMoveTile` path in the boundary step lemma. -/
private theorem τ1_no_state_marker_then_sharp
    (tm : EncodableTM Symbol) (w_in : List Symbol) (q : tm.toSingleTapeTM.State)
    [Encodable Symbol] :
    ∀ (A : Stack (Alpha tm.toSingleTapeTM.State Symbol))
        (l1 l2 : List (Alpha tm.toSingleTapeTM.State Symbol)),
      (∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) →
      τ1 A = l1 ++ ↟ₛq :: # :: l2 → False := by
  intro A; induction A with
  | nil => intro l1 l2 _ h; rw [τ1_nil] at h; cases l1 <;> simp at h
  | cons t A_rest ih =>
    intro l1 l2 h_mem h_eq
    have h_t_in : t ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      h_mem t (List.mem_cons_self ..)
    have h_rest_in : ∀ s ∈ A_rest, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      fun s hs => h_mem s (List.mem_cons_of_mem t hs)
    rw [τ1_cons] at h_eq
    rcases List.mem_cons.mp h_t_in with rfl | h_t_lu
    · simp only [startTile_top, List.cons_append, List.nil_append] at h_eq
      cases l1 with
      | nil => injection h_eq with h _; cases h
      | cons _ l1' =>
        simp only [List.cons_append] at h_eq; injection h_eq with _ h_tail
        exact ih l1' l2 h_rest_in h_tail
    · rcases mem_haltTiles_top tm t h_t_lu with
          ⟨_, rfl⟩ | rfl | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl | rfl⟩
        | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
      · simp only [copyTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with h _; cases h
        | cons _ l1' =>
          simp only [List.cons_append] at h_eq; injection h_eq with _ h_tail
          exact ih l1' l2 h_rest_in h_tail
      · simp only [sepTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with h _; cases h
        | cons _ l1' =>
          simp only [List.cons_append] at h_eq; injection h_eq with _ h_tail
          exact ih l1' l2 h_rest_in h_tail
      · simp only [noMoveTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with _ h2; injection h2 with h _; cases h
        | cons _ l1' => cases l1' with
          | nil => injection h_eq with _ h2; injection h2 with h _; cases h
          | cons _ l1'' =>
            simp only [List.cons_append] at h_eq; injection h_eq with _ h2
            injection h2 with _ h_tail; exact ih l1'' l2 h_rest_in h_tail
      · simp only [rightMoveTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with _ h2; injection h2 with h _; cases h
        | cons _ l1' => cases l1' with
          | nil => injection h_eq with _ h2; injection h2 with h _; cases h
          | cons _ l1'' =>
            simp only [List.cons_append] at h_eq; injection h_eq with _ h2
            injection h2 with _ h_tail; exact ih l1'' l2 h_rest_in h_tail
      · simp only [rightMoveBoundaryTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with _ h2; injection h2 with h _; cases h
        | cons _ l1' => cases l1' with
          | nil => injection h_eq with _ h2; injection h2 with h _; cases h
          | cons _ l1'' => cases l1'' with
            | nil =>
              injection h_eq with _ h2; injection h2 with _ h3
              injection h3 with h _; cases h
            | cons _ l1''' =>
              simp only [List.cons_append] at h_eq; injection h_eq with _ h2
              injection h2 with _ h3; injection h3 with _ h_tail
              exact ih l1''' l2 h_rest_in h_tail
      · simp only [leftMoveTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with h _; cases h
        | cons _ l1' => cases l1' with
          | nil =>
            injection h_eq with _ h2; injection h2 with _ h3
            injection h3 with h _; cases h
          | cons _ l1'' => cases l1'' with
            | nil =>
              injection h_eq with _ h2; injection h2 with _ h3
              injection h3 with h _; cases h
            | cons _ l1''' =>
              simp only [List.cons_append] at h_eq; injection h_eq with _ h2
              injection h2 with _ h3; injection h3 with _ h_tail
              exact ih l1''' l2 h_rest_in h_tail
      · simp only [absorbLeftTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with h _; cases h
        | cons _ l1' => cases l1' with
          | nil => injection h_eq with _ h2; injection h2 with h _; cases h
          | cons _ l1'' =>
            simp only [List.cons_append] at h_eq; injection h_eq with _ h2
            injection h2 with _ h_tail; exact ih l1'' l2 h_rest_in h_tail
      · simp only [absorbRightTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with h _; cases h
        | cons _ l1' => cases l1' with
          | nil => injection h_eq with _ h2; injection h2 with h _; cases h
          | cons _ l1'' =>
            simp only [List.cons_append] at h_eq; injection h_eq with _ h2
            injection h2 with _ h_tail; exact ih l1'' l2 h_rest_in h_tail
      · simp only [finalTile_top, List.cons_append, List.nil_append] at h_eq
        cases l1 with
        | nil => injection h_eq with h _; cases h
        | cons _ l1' => cases l1' with
          | nil => injection h_eq with _ h2; injection h2 with h _; cases h
          | cons _ l1'' => cases l1'' with
            | nil =>
              injection h_eq with _ h2; injection h2 with _ h3
              injection h3 with h _; cases h
            | cons _ l1''' =>
              simp only [List.cons_append] at h_eq; injection h_eq with _ h2
              injection h2 with _ h3; injection h3 with _ h_tail
              exact ih l1''' l2 h_rest_in h_tail

/-- If `A ⊆ startTile :: haltTiles tm` satisfies the queue-extended matching invariant before a
  no-move step, then a shorter stack satisfies the invariant with the queue extended by the
  configuration after the step (and by `initCfg` if `startTile` appeared). -/
private theorem noMove_step_forced (tm : EncodableTM Symbol)
    (w_in : List Symbol)
    (q : tm.toSingleTapeTM.State) (t : BiTape Symbol)
    (qNew : Option tm.toSingleTapeTM.State) (w : Option Symbol) [Encodable Symbol]
    (htr : tm.toSingleTapeTM.tr q t.head = (⟨w, none⟩, qNew))
    (rest_cfgs : List tm.toSingleTapeTM.Cfg)
    (A : Stack (Alpha tm.toSingleTapeTM.State Symbol))
    (h_mem : ∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm)
    (h_eq : τ1 A = encodeRunningCfg tm.toSingleTapeTM q t ++ [#] ++
              queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) :
    ∃ A' : Stack (Alpha tm.toSingleTapeTM.State Symbol),
        A'.length < A.length ∧
        (∀ s ∈ A', s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) ∧
        ((τ1 A' = queueEncoding tm.toSingleTapeTM
            (rest_cfgs ++ [⟨qNew, t.write w⟩]) ++ τ2 A') ∨
         (τ1 A' = queueEncoding tm.toSingleTapeTM
            (rest_cfgs ++ [⟨qNew, t.write w⟩,
              SingleTapeTM.initCfg tm.toSingleTapeTM w_in]) ++ τ2 A')) := by
  have h_not_left : ∀ (qN : Option tm.toSingleTapeTM.State) (w' : Option Symbol),
      tm.toSingleTapeTM.tr q t.head ≠ (⟨w', some Turing.Dir.left⟩, qN) := by
    intro qN w' h
    rw [htr] at h
    injection h with h1 _
    injection h1 with _ h_dir
    cases h_dir
  have h_eq' : τ1 A =
      liftTape tm.toSingleTapeTM t.left.toList.reverse ++ ↟ₛq :: ↟ₜt.head ::
        (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
          queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) := by
    simpa [encodeRunningCfg, liftTape_cons, List.append_assoc] using h_eq
  obtain ⟨A1, hA, hA_mem, hA_τ1, hA_τ2⟩ :=
    copy_prefix_forced_state_lead tm w_in q t.head h_not_left
      t.left.toList.reverse A
      (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
        queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) h_mem h_eq'
  obtain ⟨tile, A2, hA1_decomp, h_tile_in, hA2_mem⟩ :=
    transition_forced tm w_in q t.head
      (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
        queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A1 hA_mem hA_τ1
  have h_tile_eq : tile = noMoveTile tm.toSingleTapeTM q t.head qNew w := by
    simp only [transitionTilesFor] at h_tile_in
    rw [htr] at h_tile_in
    exact List.mem_singleton.mp h_tile_in
  subst h_tile_eq
  have hA2_τ1 : τ1 A2 = liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
      queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A := by
    have key := hA_τ1
    rw [hA1_decomp, τ1_cons, noMoveTile_top] at key
    simpa using key
  obtain ⟨A3, hA2, hA3_mem, hA3_τ1, hA3_τ2⟩ :=
    copy_prefix_forced tm w_in t.right.toList A2
      ([#] ++ queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) hA2_mem
      (by simpa [List.append_assoc] using hA2_τ1)
      (by intro x h; injection h with h1 _; cases h1)
      (by intro q' x h; injection h with h1 _; cases h1)
  obtain ⟨A4, hA3_decomp_disj, hA4_τ1, hA4_mem⟩ :=
    sep_forced tm w_in (queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A3
      hA3_mem (by simpa using hA3_τ1)
  refine ⟨A4, ?_, hA4_mem, ?_⟩
  · rcases hA3_decomp_disj with ⟨hA3_decomp, _⟩ | ⟨hA3_decomp, _⟩
    all_goals
      rw [hA, hA1_decomp, hA2, hA3_decomp]
      simp [List.length_append, List.length_map, List.length_reverse]
      omega
  · rcases hA3_decomp_disj with ⟨hA3_decomp, _⟩ | ⟨hA3_decomp, _⟩
    · left
      rw [hA4_τ1, hA_τ2, hA1_decomp, τ2_cons, noMoveTile_bot, hA3_τ2,
          hA3_decomp, τ2_cons, sepTile_bot, queueEncoding_append_single]
      cases qNew with
      | none =>
        simp [encodeCfg_halted, encodeHaltedCfg, BiTape.write,
              stateMarker_none, liftTape_cons, List.append_assoc]
      | some q' =>
        simp [encodeCfg_running, encodeRunningCfg, BiTape.write,
              stateMarker_some, liftTape_cons, List.append_assoc]
    · right
      rw [hA4_τ1, hA_τ2, hA1_decomp, τ2_cons, noMoveTile_bot, hA3_τ2,
          hA3_decomp, τ2_cons, startTile_bot, queueEncoding_append_pair]
      cases qNew with
      | none =>
        simp [encodeCfg_halted, encodeHaltedCfg, BiTape.write,
              stateMarker_none, liftTape_cons, List.append_assoc]
      | some q' =>
        simp [encodeCfg_running, encodeRunningCfg, BiTape.write,
              stateMarker_some, liftTape_cons, List.append_assoc]

/-- If `A ⊆ startTile :: haltTiles tm` satisfies the queue-extended matching invariant before a
  right-move step whose right tape is not empty, then a shorter stack satisfies the invariant with
  the queue extended by the configuration after the step (and by `initCfg` if `startTile`
  appeared). -/
private theorem rightInterior_step_forced (tm : EncodableTM Symbol)
    (w_in : List Symbol)
    (q : tm.toSingleTapeTM.State) (t : BiTape Symbol)
    (qNew : Option tm.toSingleTapeTM.State) (w : Option Symbol)
    (htr : tm.toSingleTapeTM.tr q t.head = (⟨w, some Turing.Dir.right⟩, qNew))
    (h_right_ne : t.right.toList ≠ [])
    (h_nondeg : w ≠ none ∨ t.left.toList ≠ [])
    (rest_cfgs : List tm.toSingleTapeTM.Cfg)
    (A : Stack (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol]
    (h_mem : ∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm)
    (h_eq : τ1 A = encodeRunningCfg tm.toSingleTapeTM q t ++ [#] ++
              queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) :
    ∃ A' : Stack (Alpha tm.toSingleTapeTM.State Symbol),
        A'.length < A.length ∧
        (∀ s ∈ A', s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) ∧
        ((τ1 A' = queueEncoding tm.toSingleTapeTM
            (rest_cfgs ++ [⟨qNew, (t.write w).moveRight⟩]) ++ τ2 A') ∨
         (τ1 A' = queueEncoding tm.toSingleTapeTM
            (rest_cfgs ++ [⟨qNew, (t.write w).moveRight⟩,
              SingleTapeTM.initCfg tm.toSingleTapeTM w_in]) ++ τ2 A')) := by
  have h_not_left : ∀ (qN : Option tm.toSingleTapeTM.State) (w' : Option Symbol),
      tm.toSingleTapeTM.tr q t.head ≠ (⟨w', some Turing.Dir.left⟩, qN) := by
    intro qN w' h
    rw [htr] at h
    injection h with h1 _
    injection h1 with _ h_dir
    injection h_dir with h_dir2
    cases h_dir2
  have h_eq' : τ1 A = liftTape tm.toSingleTapeTM t.left.toList.reverse ++ ↟ₛq :: ↟ₜt.head ::
      (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
        queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) := by
    simpa [encodeRunningCfg, liftTape_cons, List.append_assoc] using h_eq
  obtain ⟨A1, hA, hA_mem, hA_τ1, hA_τ2⟩ :=
    copy_prefix_forced_state_lead tm w_in q t.head h_not_left
      t.left.toList.reverse A
      (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
        queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) h_mem h_eq'
  obtain ⟨tile, A2, hA1_decomp, h_tile_in, hA2_mem⟩ :=
    transition_forced tm w_in q t.head
      (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
        queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A1 hA_mem hA_τ1
  simp only [transitionTilesFor] at h_tile_in
  rw [htr] at h_tile_in
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h_tile_in
  rcases h_tile_in with rfl | rfl
  · have hA2_τ1 : τ1 A2 = liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
        queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A := by
      have key := hA_τ1
      rw [hA1_decomp, τ1_cons, rightMoveTile_top] at key
      simpa using key
    obtain ⟨A3, hA2, hA3_mem, hA3_τ1, hA3_τ2⟩ :=
      copy_prefix_forced tm w_in t.right.toList A2
        ([#] ++ queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) hA2_mem
        (by simpa [List.append_assoc] using hA2_τ1)
        (by intro x h; injection h with h1 _; cases h1)
        (by intro q' x h; injection h with h1 _; cases h1)
    obtain ⟨A4, hA3_decomp_disj, hA4_τ1, hA4_mem⟩ :=
      sep_forced tm w_in (queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A3
        hA3_mem (by simpa using hA3_τ1)
    refine ⟨A4, ?_, hA4_mem, ?_⟩
    · rcases hA3_decomp_disj with ⟨hA3_decomp, _⟩ | ⟨hA3_decomp, _⟩
      all_goals
        rw [hA, hA1_decomp, hA2, hA3_decomp]
        simp [List.length_append, List.length_map, List.length_reverse]
        omega
    · rcases hA3_decomp_disj with ⟨hA3_decomp, _⟩ | ⟨hA3_decomp, _⟩
      · left
        rw [hA4_τ1, hA_τ2, hA1_decomp, τ2_cons, rightMoveTile_bot,
            hA3_τ2, hA3_decomp, τ2_cons, sepTile_bot,
            queueEncoding_append_single,
            encodeCfg_after_right_move_eq tm.toSingleTapeTM qNew t w h_nondeg h_right_ne]
        simp [List.append_assoc]
      · right
        rw [hA4_τ1, hA_τ2, hA1_decomp, τ2_cons, rightMoveTile_bot,
            hA3_τ2, hA3_decomp, τ2_cons, startTile_bot,
            queueEncoding_append_pair,
            encodeCfg_after_right_move_eq tm.toSingleTapeTM qNew t w h_nondeg h_right_ne]
        simp [List.append_assoc]
  · exfalso
    have key := hA_τ1
    rw [hA1_decomp, τ1_cons, rightMoveBoundaryTile_top] at key
    cases h_rt : t.right.toList with
    | nil => exact h_right_ne h_rt
    | cons c cs =>
      rw [h_rt] at key
      simp only [liftTape_cons, List.cons_append, List.nil_append] at key
      injection key with _ key
      injection key with _ key
      injection key with h_third _
      cases h_third

/-- If `A ⊆ startTile :: haltTiles tm` satisfies the queue-extended matching invariant before a
  right-boundary step to a running state, then a shorter stack satisfies the invariant with the
  queue extended by the configuration after the step. The alternative `rightMoveTile` path is
  discharged by `τ1_no_state_marker_then_sharp`. -/
private theorem rightBoundary_step_forced (tm : EncodableTM Symbol)
    (w_in : List Symbol)
    (q : tm.toSingleTapeTM.State) (t : BiTape Symbol)
    (qNew_q : tm.toSingleTapeTM.State) (w : Option Symbol)
    (htr : tm.toSingleTapeTM.tr q t.head = (⟨w, some Turing.Dir.right⟩, some qNew_q))
    (h_right_empty : t.right.toList = [])
    (h_nondeg : w ≠ none ∨ t.left.toList ≠ [])
    (rest_cfgs : List tm.toSingleTapeTM.Cfg)
    (A : Stack (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol]
    (h_mem : ∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm)
    (h_eq : τ1 A = encodeRunningCfg tm.toSingleTapeTM q t ++ [#] ++
              queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) :
    ∃ A' : Stack (Alpha tm.toSingleTapeTM.State Symbol),
        A'.length < A.length ∧
        (∀ s ∈ A', s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) ∧
        τ1 A' = queueEncoding tm.toSingleTapeTM
            (rest_cfgs ++ [⟨some qNew_q, (t.write w).moveRight⟩]) ++ τ2 A' := by
  have h_not_left : ∀ (qN : Option tm.toSingleTapeTM.State) (w' : Option Symbol),
      tm.toSingleTapeTM.tr q t.head ≠ (⟨w', some Turing.Dir.left⟩, qN) := by
    intro qN w' h
    rw [htr] at h
    injection h with h1 _
    injection h1 with _ h_dir
    injection h_dir with h_dir2
    cases h_dir2
  have h_eq' : τ1 A = liftTape tm.toSingleTapeTM t.left.toList.reverse ++
      ↟ₛq :: ↟ₜt.head :: ([#] ++ queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) := by
    simpa [encodeRunningCfg, h_right_empty, liftTape_nil,
           List.append_assoc] using h_eq
  obtain ⟨A1, hA, hA_mem, hA_τ1, hA_τ2⟩ :=
    copy_prefix_forced_state_lead tm w_in q t.head h_not_left
      t.left.toList.reverse A
      ([#] ++ queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) h_mem h_eq'
  obtain ⟨tile, A2, hA1_decomp, h_tile_in, hA2_mem⟩ :=
    transition_forced tm w_in q t.head
      ([#] ++ queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A1 hA_mem hA_τ1
  simp only [transitionTilesFor] at h_tile_in
  rw [htr] at h_tile_in
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h_tile_in
  rcases h_tile_in with rfl | rfl
  · exfalso
    have hA2_τ1 : τ1 A2 = [#] ++ queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A := by
      have key := hA_τ1
      rw [hA1_decomp, τ1_cons, rightMoveTile_top] at key
      simpa using key
    obtain ⟨A3, hA2_decomp_disj, hA3_τ1, hA3_mem⟩ :=
      sep_forced tm w_in (queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A2
        hA2_mem (by simpa using hA2_τ1)
    rcases hA2_decomp_disj with ⟨hA2_decomp, _⟩ | ⟨hA2_decomp, _⟩
    · have hA3_τ1_full :
          τ1 A3 = (queueEncoding tm.toSingleTapeTM rest_cfgs ++
              liftTape tm.toSingleTapeTM t.left.toList.reverse ++ [↟ₜw]) ++
            ↟ₛqNew_q :: # :: τ2 A3 := by
        rw [hA3_τ1, hA_τ2, hA1_decomp, τ2_cons, rightMoveTile_bot,
            hA2_decomp, τ2_cons, sepTile_bot, stateMarker_some]
        simp [List.append_assoc]
      exact τ1_no_state_marker_then_sharp tm w_in qNew_q A3 _ (τ2 A3)
        hA3_mem hA3_τ1_full
    · have hA3_τ1_full :
          τ1 A3 = (queueEncoding tm.toSingleTapeTM rest_cfgs ++
              liftTape tm.toSingleTapeTM t.left.toList.reverse ++ [↟ₜw]) ++
            ↟ₛqNew_q :: # ::
              (encodeCfg tm.toSingleTapeTM (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) ++
                [#] ++ τ2 A3) := by
        rw [hA3_τ1, hA_τ2, hA1_decomp, τ2_cons, rightMoveTile_bot,
            hA2_decomp, τ2_cons, startTile_bot, stateMarker_some]
        simp [List.append_assoc]
      exact τ1_no_state_marker_then_sharp tm w_in qNew_q A3 _ _
        hA3_mem hA3_τ1_full
  · have hA2_τ1 : τ1 A2 = queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A := by
      have key := hA_τ1
      rw [hA1_decomp, τ1_cons, rightMoveBoundaryTile_top] at key
      simpa using key
    refine ⟨A2, ?_, hA2_mem, ?_⟩
    · rw [hA, hA1_decomp]
      simp [List.length_append, List.length_map, List.length_reverse]
      omega
    · rw [hA2_τ1, hA_τ2, hA1_decomp, τ2_cons,
          rightMoveBoundaryTile_bot, stateMarker_some,
          queueEncoding_append_single,
          encodeCfg_after_right_move_boundary_eq tm.toSingleTapeTM (some qNew_q) t w
            h_nondeg h_right_empty]
      simp [List.append_assoc]

/-- If `A ⊆ startTile :: haltTiles tm` satisfies the queue-extended matching invariant before a
  left-move step whose left tape is not empty, then a shorter stack satisfies the invariant with
  the queue extended by the configuration after the step (and by `initCfg` if `startTile`
  appeared). -/
private theorem leftInterior_step_forced (tm : EncodableTM Symbol)
    (w_in : List Symbol)
    (q : tm.toSingleTapeTM.State) (t : BiTape Symbol)
    (qNew : Option tm.toSingleTapeTM.State) (w : Option Symbol)
    (htr : tm.toSingleTapeTM.tr q t.head = (⟨w, some Turing.Dir.left⟩, qNew))
    (h_left_ne : t.left.toList ≠ [])
    (h_nondeg : w ≠ none ∨ t.right.toList ≠ [])
    (rest_cfgs : List tm.toSingleTapeTM.Cfg)
    (A : Stack (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol]
    (h_mem : ∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm)
    (h_eq : τ1 A = encodeRunningCfg tm.toSingleTapeTM q t ++ [#] ++
              queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) :
    ∃ A' : Stack (Alpha tm.toSingleTapeTM.State Symbol),
        A'.length < A.length ∧
        (∀ s ∈ A', s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) ∧
        ((τ1 A' = queueEncoding tm.toSingleTapeTM
            (rest_cfgs ++ [⟨qNew, (t.write w).moveLeft⟩]) ++ τ2 A') ∨
         (τ1 A' = queueEncoding tm.toSingleTapeTM
            (rest_cfgs ++ [⟨qNew, (t.write w).moveLeft⟩,
              SingleTapeTM.initCfg tm.toSingleTapeTM w_in]) ++ τ2 A')) := by
  have h_split : t.left.toList.reverse =
      t.left.tail.toList.reverse ++ [t.left.head] := by
    conv_lhs => rw [← head_cons_tail_toList t.left h_left_ne]
    simp [List.reverse_cons]
  have h_eq' : τ1 A = liftTape tm.toSingleTapeTM t.left.tail.toList.reverse ++
      ↟ₜt.left.head :: ↟ₛq :: ↟ₜt.head ::
      (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
        queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) := by
    rw [h_eq, encodeRunningCfg, h_split,
        liftTape_append, liftTape_cons, liftTape_nil, liftTape_cons]
    simp [List.append_assoc]
  obtain ⟨A1, hA, hA_mem, hA_τ1, hA_τ2⟩ :=
    copy_prefix_forced tm w_in t.left.tail.toList.reverse A
      (↟ₜt.left.head :: ↟ₛq :: ↟ₜt.head ::
        (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
          queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A))
      h_mem h_eq'
      (by intro x h; injection h with h1 _; cases h1)
      (by intro q' x h; injection h with h1 _; cases h1)
  cases A1 with
  | nil => simp at hA_τ1
  | cons t1 A1_rest =>
    have h_t1_in : t1 ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      hA_mem t1 (List.mem_cons_self ..)
    have h_a1_rest_in : ∀ s ∈ A1_rest, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm :=
      fun s hs => hA_mem s (List.mem_cons_of_mem t1 hs)
    rw [τ1_cons] at hA_τ1
    rcases List.mem_cons.mp h_t1_in with rfl | h_t1_lu
    · simp only [startTile_top, List.cons_append, List.nil_append] at hA_τ1
      injection hA_τ1 with h _; cases h
    · rcases mem_haltTiles_top tm t1 h_t1_lu with
          ⟨_, rfl⟩
        | rfl
        | ⟨_, _, _, _, _, rfl⟩
        | ⟨_, _, _, _, _, rfl | rfl⟩
        | ⟨q', a', qNew', w', h_tr', b', rfl⟩
        | ⟨_, rfl⟩
        | ⟨_, rfl⟩
        | rfl
      · simp only [copyTile_top, List.cons_append, List.nil_append] at hA_τ1
        injection hA_τ1 with h_head h_tail
        injection h_head with h_a; subst h_a
        obtain ⟨tile', _, hA1_rest_decomp, h_tile_in, _⟩ :=
          transition_forced tm w_in q t.head
            (liftTape tm.toSingleTapeTM t.right.toList ++ [#] ++
              queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A1_rest
            h_a1_rest_in (by simpa using h_tail)
        simp only [transitionTilesFor] at h_tile_in
        rw [htr] at h_tile_in
        simp only [List.mem_map] at h_tile_in
        obtain ⟨_, _, rfl⟩ := h_tile_in
        have key := h_tail
        rw [hA1_rest_decomp, τ1_cons, leftMoveTile_top] at key
        simp only [List.cons_append, List.nil_append] at key
        injection key with h_h _
        cases h_h
      · simp only [sepTile_top, List.cons_append, List.nil_append] at hA_τ1
        injection hA_τ1 with h _; cases h
      · simp only [noMoveTile_top, List.cons_append, List.nil_append] at hA_τ1
        injection hA_τ1 with h _; cases h
      · simp only [rightMoveTile_top, List.cons_append, List.nil_append] at hA_τ1
        injection hA_τ1 with h _; cases h
      · simp only [rightMoveBoundaryTile_top, List.cons_append,
                   List.nil_append] at hA_τ1
        injection hA_τ1 with h _; cases h
      · simp only [leftMoveTile_top, List.cons_append, List.nil_append] at hA_τ1
        injection hA_τ1 with h_b h_rest1
        injection h_b with h_b'
        subst h_b'
        injection h_rest1 with h_q h_rest2
        injection h_q with h_q'
        subst h_q'
        injection h_rest2 with h_a h_rest3
        injection h_a with h_a'
        subst h_a'
        have h_tr_eq := h_tr'.symm.trans htr
        injection h_tr_eq with h_w_eq h_qNew_eq
        injection h_w_eq with h_w'
        subst w'
        subst qNew'
        obtain ⟨A2, hA1_rest_decomp, hA2_mem, hA2_τ1, hA2_τ2⟩ :=
          copy_prefix_forced tm w_in t.right.toList A1_rest
            ([#] ++ queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) h_a1_rest_in
            (by simpa [List.append_assoc] using h_rest3)
            (by intro x h; injection h with h1 _; cases h1)
            (by intro q' x h; injection h with h1 _; cases h1)
        obtain ⟨A3, hA2_decomp_disj, hA3_τ1, hA3_mem⟩ :=
          sep_forced tm w_in (queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A) A2
            hA2_mem (by simpa using hA2_τ1)
        refine ⟨A3, ?_, hA3_mem, ?_⟩
        · rcases hA2_decomp_disj with ⟨hA2_decomp, _⟩ | ⟨hA2_decomp, _⟩
          all_goals
            rw [hA, hA1_rest_decomp, hA2_decomp]
            simp [List.length_append, List.length_map, List.length_reverse,
                  List.length_cons]
            omega
        · rcases hA2_decomp_disj with ⟨hA2_decomp, _⟩ | ⟨hA2_decomp, _⟩
          · left
            rw [hA3_τ1, hA_τ2, τ2_cons, leftMoveTile_bot,
                hA2_τ2, hA2_decomp, τ2_cons, sepTile_bot,
                queueEncoding_append_single,
                encodeCfg_after_left_move_eq tm.toSingleTapeTM qNew t w h_nondeg]
            simp [List.append_assoc]
          · right
            rw [hA3_τ1, hA_τ2, τ2_cons, leftMoveTile_bot,
                hA2_τ2, hA2_decomp, τ2_cons, startTile_bot,
                queueEncoding_append_pair,
                encodeCfg_after_left_move_eq tm.toSingleTapeTM qNew t w h_nondeg]
            simp [List.append_assoc]
      · simp only [absorbLeftTile_top, List.cons_append,
                   List.nil_append] at hA_τ1
        injection hA_τ1 with _ h
        injection h with h2 _
        cases h2
      · simp only [absorbRightTile_top, List.cons_append,
                   List.nil_append] at hA_τ1
        injection hA_τ1 with h _; cases h
      · simp only [finalTile_top, List.cons_append, List.nil_append] at hA_τ1
        injection hA_τ1 with h _; cases h

/-- If `A ⊆ startTile :: haltTiles tm` satisfies the matching invariant for a non-empty queue of
  configurations reachable from the initial one, then the machine halts on `w_in`. The proof is by
  induction on a bound `n` of `A.length`. -/
private theorem backward_aux (tm : EncodableTM Symbol)
    (h_nbw : NoBlankWrites tm.toSingleTapeTM) (w_in : List Symbol)
    (h_nlb : NoLeftBoundary tm.toSingleTapeTM w_in) [Encodable Symbol] :
    ∀ (n : ℕ) (A : Stack (Alpha tm.toSingleTapeTM.State Symbol))
       (queue : List tm.toSingleTapeTM.Cfg)
       (_chains : ∀ c ∈ queue, Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
          (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) c),
      A.length ≤ n →
      queue ≠ [] →
      (∀ s ∈ A, s ∈ startTile tm.toSingleTapeTM w_in :: haltTiles tm) →
      τ1 A = queueEncoding tm.toSingleTapeTM queue ++ τ2 A →
      ∃ tape : BiTape Symbol,
        Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
          (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) ⟨none, tape⟩ := by
  intro n
  induction n with
  | zero =>
    intro A queue _chains hLen hQ_ne _ hMatch
    exfalso
    have hA_nil : A = [] := by
      cases A with | nil => rfl | cons _ _ => simp at hLen
    subst hA_nil
    simp only [τ1_nil, τ2_nil, List.append_nil] at hMatch
    cases queue with
    | nil => exact hQ_ne rfl
    | cons head rest =>
      simp [queueEncoding] at hMatch
  | succ n ih =>
    intro A queue chains hLen hQ_ne h_mem hMatch
    cases queue with
    | nil => exact (hQ_ne rfl).elim
    | cons cfg rest_cfgs =>
      have hMatch' : τ1 A = encodeCfg tm.toSingleTapeTM cfg ++ [#] ++
                       queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A := by
        rw [hMatch, queueEncoding_cons, List.append_assoc]
      have chain_cfg : Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
          (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) cfg :=
        chains cfg (List.mem_cons_self ..)
      have rest_chains :
          ∀ c ∈ rest_cfgs,
            Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
              (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) c :=
        fun c hc => chains c (List.mem_cons_of_mem cfg hc)
      cases hcfg : cfg with
      | mk state tape =>
        cases state with
        | none =>
          refine ⟨tape, ?_⟩
          rw [← hcfg]; exact chain_cfg
        | some q =>
          rcases h_tr : tm.toSingleTapeTM.tr q tape.head with ⟨⟨w', mov⟩, qNew⟩
          have h_w_ne : w' ≠ none := by
            have := h_nbw q tape.head; rw [h_tr] at this; exact this
          have hMatch'' : τ1 A = encodeRunningCfg tm.toSingleTapeTM q tape ++ [#] ++
                            queueEncoding tm.toSingleTapeTM rest_cfgs ++ τ2 A := by
            rw [hcfg] at hMatch'; exact hMatch'
          have h_step_cfg :
              tm.toSingleTapeTM.step cfg = some (stepResult tm.toSingleTapeTM q tape) := by
            rw [hcfg]; exact tm_step_running tm.toSingleTapeTM q tape
          have new_chain_step : Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
              (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) (stepResult tm.toSingleTapeTM q tape) :=
            chain_cfg.tail h_step_cfg
          cases mov with
          | none =>
            obtain ⟨A', hLen', hMem', hτ1Disj⟩ :=
              noMove_step_forced tm w_in q tape qNew w' h_tr
                rest_cfgs A h_mem hMatch''
            have hA'_len : A'.length ≤ n := by omega
            have h_stepRes : stepResult tm.toSingleTapeTM q tape = ⟨qNew, tape.write w'⟩ := by
              simp [stepResult, h_tr, BiTape.optionMove]
            have new_chain' : Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
                (SingleTapeTM.initCfg tm.toSingleTapeTM w_in) ⟨qNew, tape.write w'⟩ := by
              rw [← h_stepRes]; exact new_chain_step
            rcases hτ1Disj with hSep | hStart
            · refine ih A' (rest_cfgs ++ [⟨qNew, tape.write w'⟩]) ?_ hA'_len
                ?_ hMem' hSep
              · intro c hc
                rcases List.mem_append.mp hc with hr | hr
                · exact rest_chains c hr
                · rw [List.mem_singleton] at hr; subst hr; exact new_chain'
              · intro h_empty
                have := congrArg List.length h_empty
                simp [List.length_append] at this
            · refine ih A' (rest_cfgs ++ [⟨qNew, tape.write w'⟩,
                SingleTapeTM.initCfg tm.toSingleTapeTM w_in]) ?_ hA'_len ?_ hMem' hStart
              · intro c hc
                rcases List.mem_append.mp hc with hr | hr
                · exact rest_chains c hr
                · rcases List.mem_cons.mp hr with rfl | hr2
                  · exact new_chain'
                  · rw [List.mem_singleton] at hr2; subst hr2
                    exact Relation.ReflTransGen.refl
              · intro h_empty
                have := congrArg List.length h_empty
                simp [List.length_append] at this
          | some dir =>
            cases dir with
            | right =>
              cases h_right : tape.right.toList with
              | nil =>
                cases qNew with
                | none =>
                  refine ⟨(tape.write w').moveRight, ?_⟩
                  refine chain_cfg.tail ?_
                  change tm.toSingleTapeTM.step cfg = some _
                  rw [hcfg, ← tm_step_running]
                  congr 1
                  simp [stepResult, h_tr, BiTape.optionMove, BiTape.move]
                | some qNew_q =>
                  obtain ⟨A', hLen', hMem', hτ1⟩ :=
                    rightBoundary_step_forced tm w_in q tape
                      qNew_q w' h_tr h_right (Or.inl h_w_ne) rest_cfgs A h_mem hMatch''
                  have hA'_len : A'.length ≤ n := by omega
                  have h_stepRes :
                      stepResult tm.toSingleTapeTM q tape =
                        ⟨some qNew_q, (tape.write w').moveRight⟩ := by
                    simp [stepResult, h_tr, BiTape.optionMove, BiTape.move]
                  have new_chain' : Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
                      (SingleTapeTM.initCfg tm.toSingleTapeTM w_in)
                      ⟨some qNew_q, (tape.write w').moveRight⟩ := by
                    rw [← h_stepRes]; exact new_chain_step
                  refine ih A' (rest_cfgs ++ [⟨some qNew_q,
                    (tape.write w').moveRight⟩]) ?_ hA'_len ?_ hMem' hτ1
                  · intro c hc
                    rcases List.mem_append.mp hc with hr | hr
                    · exact rest_chains c hr
                    · rw [List.mem_singleton] at hr; subst hr; exact new_chain'
                  · intro h_empty
                    have := congrArg List.length h_empty
                    simp [List.length_append] at this
              | cons _ _ =>
                have h_right_ne : tape.right.toList ≠ [] := by
                  rw [h_right]; exact List.cons_ne_nil _ _
                obtain ⟨A', hLen', hMem', hτ1Disj⟩ :=
                  rightInterior_step_forced tm w_in q tape
                    qNew w' h_tr h_right_ne (Or.inl h_w_ne) rest_cfgs A h_mem hMatch''
                have hA'_len : A'.length ≤ n := by omega
                have h_stepRes :
                    stepResult tm.toSingleTapeTM q tape = ⟨qNew, (tape.write w').moveRight⟩ := by
                  simp [stepResult, h_tr, BiTape.optionMove, BiTape.move]
                have new_chain' : Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
                    (SingleTapeTM.initCfg tm.toSingleTapeTM w_in)
                    ⟨qNew, (tape.write w').moveRight⟩ := by
                  rw [← h_stepRes]; exact new_chain_step
                rcases hτ1Disj with hSep | hStart
                · refine ih A' (rest_cfgs ++ [⟨qNew, (tape.write w').moveRight⟩])
                    ?_ hA'_len ?_ hMem' hSep
                  · intro c hc
                    rcases List.mem_append.mp hc with hr | hr
                    · exact rest_chains c hr
                    · rw [List.mem_singleton] at hr; subst hr; exact new_chain'
                  · intro h_empty
                    have := congrArg List.length h_empty
                    simp [List.length_append] at this
                · refine ih A' (rest_cfgs ++ [⟨qNew, (tape.write w').moveRight⟩,
                    SingleTapeTM.initCfg tm.toSingleTapeTM w_in]) ?_ hA'_len ?_ hMem' hStart
                  · intro c hc
                    rcases List.mem_append.mp hc with hr | hr
                    · exact rest_chains c hr
                    · rcases List.mem_cons.mp hr with rfl | hr2
                      · exact new_chain'
                      · rw [List.mem_singleton] at hr2; subst hr2
                        exact Relation.ReflTransGen.refl
                  · intro h_empty
                    have := congrArg List.length h_empty
                    simp [List.length_append] at this
            | left =>
              cases h_left : tape.left.toList with
              | nil =>
                exfalso
                have h_no_lb := h_nlb cfg chain_cfg q tape hcfg h_left
                apply h_no_lb
                rw [h_tr]
              | cons _ _ =>
                have h_left_ne : tape.left.toList ≠ [] := by
                  rw [h_left]; exact List.cons_ne_nil _ _
                obtain ⟨A', hLen', hMem', hτ1Disj⟩ :=
                  leftInterior_step_forced tm w_in q tape
                    qNew w' h_tr h_left_ne (Or.inl h_w_ne) rest_cfgs A h_mem hMatch''
                have hA'_len : A'.length ≤ n := by omega
                have h_stepRes :
                    stepResult tm.toSingleTapeTM q tape = ⟨qNew, (tape.write w').moveLeft⟩ := by
                  simp [stepResult, h_tr, BiTape.optionMove, BiTape.move]
                have new_chain' : Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
                    (SingleTapeTM.initCfg tm.toSingleTapeTM w_in)
                    ⟨qNew, (tape.write w').moveLeft⟩ := by
                  rw [← h_stepRes]; exact new_chain_step
                rcases hτ1Disj with hSep | hStart
                · refine ih A' (rest_cfgs ++ [⟨qNew, (tape.write w').moveLeft⟩])
                    ?_ hA'_len ?_ hMem' hSep
                  · intro c hc
                    rcases List.mem_append.mp hc with hr | hr
                    · exact rest_chains c hr
                    · rw [List.mem_singleton] at hr; subst hr; exact new_chain'
                  · intro h_empty
                    have := congrArg List.length h_empty
                    simp [List.length_append] at this
                · refine ih A' (rest_cfgs ++ [⟨qNew, (tape.write w').moveLeft⟩,
                    SingleTapeTM.initCfg tm.toSingleTapeTM w_in]) ?_ hA'_len ?_ hMem' hStart
                  · intro c hc
                    rcases List.mem_append.mp hc with hr | hr
                    · exact rest_chains c hr
                    · rcases List.mem_cons.mp hr with rfl | hr2
                      · exact new_chain'
                      · rw [List.mem_singleton] at hr2; subst hr2
                        exact Relation.ReflTransGen.refl
                  · intro h_empty
                    have := congrArg List.length h_empty
                    simp [List.length_append] at this

/-- If the MPCP instance has a solution, then `tm.toSingleTapeTM` halts on `w`. -/
theorem halt_if_mHasSolution (tm : EncodableTM Symbol)
    (h_nbw : NoBlankWrites tm.toSingleTapeTM) (w : List Symbol)
    (h_nlb : NoLeftBoundary tm.toSingleTapeTM w) [Encodable Symbol]
    (h : MPCP.Solvable (startTile tm.toSingleTapeTM w) (haltTiles tm)) :
    Halts tm.toSingleTapeTM w := by
  obtain ⟨A, h_mem, h_match⟩ := h
  have h_match_cfg :
      τ1 A =
        encodeCfg tm.toSingleTapeTM (SingleTapeTM.initCfg tm.toSingleTapeTM w) ++ [#] ++ τ2 A := by
    have h_step : # :: τ1 A =
        # :: (encodeCfg tm.toSingleTapeTM (SingleTapeTM.initCfg tm.toSingleTapeTM w) ++ [#] ++
          τ2 A) := by
      have h_lhs : (startTile tm.toSingleTapeTM w).top ++ τ1 A = # :: τ1 A := by
        simp [startTile_top]
      have h_rhs : (startTile tm.toSingleTapeTM w).bot ++ τ2 A =
          # :: (encodeCfg tm.toSingleTapeTM (SingleTapeTM.initCfg tm.toSingleTapeTM w) ++ [#] ++
            τ2 A) := by
        simp [startTile_bot, List.append_assoc]
      rw [h_lhs, h_rhs] at h_match; exact h_match
    exact (List.cons.injEq _ _ _ _ |>.mp h_step).2
  have h_match_queue :
      τ1 A =
        queueEncoding tm.toSingleTapeTM [SingleTapeTM.initCfg tm.toSingleTapeTM w] ++ τ2 A := by
    rw [h_match_cfg]; simp [queueEncoding, List.append_assoc]
  exact backward_aux tm h_nbw w h_nlb A.length A
    [SingleTapeTM.initCfg tm.toSingleTapeTM w]
    (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact Relation.ReflTransGen.refl)
    (le_refl _) (List.cons_ne_nil _ _) h_mem h_match_queue

end DiagonaLean.Correspondence.MPCP.Reduction
