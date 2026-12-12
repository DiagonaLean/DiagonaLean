/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar
-/
module

public import DiagonaLean.Correspondence.MPCP.HaltToMPCP.Tiles
public import DiagonaLean.Foundations.Computability.Normalize.Conditions
public import DiagonaLean.Foundations.Computability.ListMachine

@[expose] public section

/-! # Halting gives a solution of the MPCP instance

For each step of a Turing machine, `stepTiles tm q t` is a block of tiles of `haltTiles tm` whose
top encodes the configuration before the step and whose bottom encodes the configuration after it;
`absorbAndFinish` erases a halted configuration. Stacking these blocks along a halting run gives a
solution of the MPCP instance `(startTile tm w, haltTiles tm)` (`mHasSolution_if_halt`), for a
machine that never writes a blank and never moves left at the left end of the tape.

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

/-- Tile sequence simulating a single no-move TM step. -/
def stepTilesNoMove (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    List (Tile (Alpha tm.State Symbol)) :=
  (t.left.toList.reverse.map (copyTile tm)) ++
  [noMoveTile tm q t.head qNew w] ++
  (t.right.toList.map (copyTile tm)) ++
  [sepTile tm]

/-- The top word of `noMoveTile tm q a qNew w` is `[↟ₛq, ↟ₜa]`. -/
@[simp]
theorem noMoveTile_top (tm : SingleTapeTM Symbol) (q : tm.State)
  (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (noMoveTile tm q a qNew w).top = [↟ₛq, ↟ₜa] := rfl

/-- The bottom word of `noMoveTile tm q a qNew w` is `[stateMarker tm qNew, ↟ₜw]`. -/
@[simp]
theorem noMoveTile_bot (tm : SingleTapeTM Symbol) (q : tm.State)
  (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (noMoveTile tm q a qNew w).bot = [stateMarker tm qNew, ↟ₜw] := rfl

/-- `τ1` of `stepTilesNoMove` reproduces the current configuration block. -/
theorem τ1_stepTilesNoMove (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    τ1 (stepTilesNoMove tm q qNew t w) = encodeRunningCfg tm q t ++ [#] := by
  simp only [stepTilesNoMove, τ1_append, τ1_cons, τ1_nil,
             τ1_map_copyTile, noMoveTile_top, sepTile_top,
             List.append_nil, encodeRunningCfg, liftTape_cons]
  simp [List.append_assoc]

/-- `τ2` of `stepTilesNoMove` produces the next configuration block. -/
theorem τ2_stepTilesNoMove (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    τ2 (stepTilesNoMove tm q qNew t w) =
      liftTape tm t.left.toList.reverse ++
      [stateMarker tm qNew] ++
      liftTape tm (w :: t.right.toList) ++
      [#] := by
  simp only [stepTilesNoMove, τ2_append, τ2_cons, τ2_nil,
             τ2_map_copyTile, noMoveTile_bot, sepTile_bot,
             List.append_nil, liftTape_cons]
  simp [List.append_assoc]

/-- Every tile in `stepTilesNoMove` belongs to `haltTiles tm`. -/
theorem stepTilesNoMove_subset_haltTiles (tm : EncodableTM Symbol)
    (q : tm.toSingleTapeTM.State) (a : Option Symbol) (qNew : Option tm.toSingleTapeTM.State)
    (t : BiTape Symbol) (w : Option Symbol)
    (htr : tm.toSingleTapeTM.tr q a = (⟨w, none⟩, qNew))
    (hhead : t.head = a)
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol]
    (htile : tile ∈ stepTilesNoMove tm.toSingleTapeTM q qNew t w) :
    tile ∈ haltTiles tm := by
  simp only [stepTilesNoMove, List.mem_append, List.mem_cons,
             List.not_mem_nil, or_false] at htile
  rcases htile with ((hl | rfl) | hr) | rfl
  · exact map_copyTile_subset_haltTiles tm _ tile hl
  · refine transitionTile_mem_haltTiles tm q a _ ?_
    simp only [transitionTilesFor]; rw [htr]; subst hhead
    exact List.mem_cons_self
  · exact map_copyTile_subset_haltTiles tm _ tile hr
  · exact sepTile_mem_haltTiles tm

/-- Tile sequence simulating a single right-move TM step in the interior. -/
def stepTilesRightInterior (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    List (Tile (Alpha tm.State Symbol)) :=
  (t.left.toList.reverse.map (copyTile tm)) ++
  [rightMoveTile tm q t.head qNew w] ++
  (t.right.toList.map (copyTile tm)) ++
  [sepTile tm]

/-- The top word of `rightMoveTile tm q a qNew w` is `[↟ₛq, ↟ₜa]`. -/
@[simp]
theorem rightMoveTile_top (tm : SingleTapeTM Symbol) (q : tm.State)
  (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (rightMoveTile tm q a qNew w).top = [↟ₛq, ↟ₜa] := rfl

/-- The bottom word of `rightMoveTile tm q a qNew w` is `[↟ₜw, stateMarker tm qNew]`. -/
@[simp]
theorem rightMoveTile_bot (tm : SingleTapeTM Symbol) (q : tm.State)
  (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (rightMoveTile tm q a qNew w).bot = [↟ₜw, stateMarker tm qNew] := rfl

/-- `τ1` of `stepTilesRightInterior` reproduces the current configuration block. -/
theorem τ1_stepTilesRightInterior (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    τ1 (stepTilesRightInterior tm q qNew t w) = encodeRunningCfg tm q t ++ [#] := by
  simp only [stepTilesRightInterior, τ1_append, τ1_cons, τ1_nil,
             τ1_map_copyTile, rightMoveTile_top, sepTile_top,
             List.append_nil, encodeRunningCfg, liftTape_cons]
  simp [List.append_assoc]

/-- `τ2` of `stepTilesRightInterior` is the lifted left tape, then `↟ₜw` and the new state
marker, then the lifted right tape and `#`. -/
theorem τ2_stepTilesRightInterior (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    τ2 (stepTilesRightInterior tm q qNew t w) =
      liftTape tm t.left.toList.reverse ++
      [↟ₜw, stateMarker tm qNew] ++
      liftTape tm t.right.toList ++
      [#] := by
  simp only [stepTilesRightInterior, τ2_append, τ2_cons, τ2_nil,
             τ2_map_copyTile, rightMoveTile_bot, sepTile_bot, List.append_nil]

/-- Every tile in `stepTilesRightInterior` belongs to `haltTiles tm`. -/
theorem stepTilesRightInterior_subset_haltTiles (tm : EncodableTM Symbol)
    (q : tm.toSingleTapeTM.State) (a : Option Symbol) (qNew : Option tm.toSingleTapeTM.State)
    (t : BiTape Symbol) (w : Option Symbol)
    (htr : tm.toSingleTapeTM.tr q a = (⟨w, some Turing.Dir.right⟩, qNew))
    (hhead : t.head = a)
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
    (htile : tile ∈ stepTilesRightInterior tm.toSingleTapeTM q qNew t w) [Encodable Symbol] :
    tile ∈ haltTiles tm := by
  simp only [stepTilesRightInterior, List.mem_append, List.mem_cons,
             List.not_mem_nil, or_false] at htile
  rcases htile with ((hl | rfl) | hr) | rfl
  · exact map_copyTile_subset_haltTiles tm _ tile hl
  · refine transitionTile_mem_haltTiles tm q a _ ?_
    simp only [transitionTilesFor]; rw [htr]; subst hhead
    exact List.mem_cons_self
  · exact map_copyTile_subset_haltTiles tm _ tile hr
  · exact sepTile_mem_haltTiles tm

/-- For a non-empty `StackTape`, the lifted head followed by the lifted tail is the lifted
`toList`. -/
theorem liftTape_head_cons_tail_toList (tm : SingleTapeTM Symbol)
    (xs : StackTape Symbol) (h : xs.toList ≠ []) :
    ↟ₜxs.head :: liftTape tm xs.tail.toList = liftTape tm xs.toList := by
  rw [show (↟ₜxs.head : Alpha tm.State Symbol) :: liftTape tm xs.tail.toList
       = liftTape tm (xs.head :: xs.tail.toList) from rfl,
      head_cons_tail_toList _ h]

/-- After a non-degenerate interior right-move step, the encoding of the configuration is the
lifted left tape, then `↟ₜw` and the new state marker, then the lifted right tape. -/
theorem encodeCfg_after_right_move_eq (tm : SingleTapeTM Symbol)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.left.toList ≠ [])
    (h_right_ne : t.right.toList ≠ []) :
    encodeCfg tm ⟨qNew, (t.write w).moveRight⟩ =
      liftTape tm t.left.toList.reverse ++
      [↟ₜw, stateMarker tm qNew] ++
      liftTape tm t.right.toList := by
  have h_left : ((t.write w).moveRight).left.toList = w :: t.left.toList :=
    cons_toList_of_nondeg w t.left h_nondeg
  have h_head : ((t.write w).moveRight).head = t.right.head := rfl
  have h_right : ((t.write w).moveRight).right.toList = t.right.tail.toList := rfl
  cases qNew with
  | none =>
    change encodeHaltedCfg tm _ = _
    simp only [encodeHaltedCfg, h_left, h_head, h_right,
               List.reverse_cons, liftTape_append, liftTape_cons,
               liftTape_nil, stateMarker_none]
    rw [liftTape_head_cons_tail_toList _ _ h_right_ne]; simp [List.append_assoc]
  | some q' =>
    change encodeRunningCfg tm q' _ = _
    simp only [encodeRunningCfg, h_left, h_head, h_right,
               List.reverse_cons, liftTape_append, liftTape_cons,
               liftTape_nil, stateMarker_some]
    rw [liftTape_head_cons_tail_toList _ _ h_right_ne]; simp [List.append_assoc]

/-- In the non-degenerate interior right-move case, `τ2 = encodeCfg(post-step) ++ [#]`. -/
theorem τ2_stepTilesRightInterior_eq_encodeCfg (tm : SingleTapeTM Symbol)
    (q : tm.State) (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.left.toList ≠ []) (h_right_ne : t.right.toList ≠ []) :
    τ2 (stepTilesRightInterior tm q qNew t w) =
      encodeCfg tm ⟨qNew, (t.write w).moveRight⟩ ++ [#] := by
  rw [τ2_stepTilesRightInterior,
      encodeCfg_after_right_move_eq tm qNew t w h_nondeg h_right_ne]

omit [Inhabited Symbol] [Fintype Symbol] in
/-- The `head` of a `StackTape` whose `toList` is empty is `none`. -/
theorem head_of_toList_eq_nil (xs : StackTape Symbol) (h : xs.toList = []) :
    xs.head = none := by
  obtain ⟨tl, hLast⟩ := xs; simp only at h; subst h; rfl

omit [Inhabited Symbol] [Fintype Symbol] in
/-- The `tail` of an empty `StackTape` is also empty. -/
theorem tail_toList_of_toList_eq_nil (xs : StackTape Symbol) (h : xs.toList = []) :
    xs.tail.toList = [] := by
  obtain ⟨tl, hLast⟩ := xs; simp only at h; subst h; rfl

/-- Tile sequence simulating a right-move step at the right boundary. -/
def stepTilesRightBoundary (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    List (Tile (Alpha tm.State Symbol)) :=
  (t.left.toList.reverse.map (copyTile tm)) ++
  [rightMoveBoundaryTile tm q t.head qNew w]

/-- The top word of `rightMoveBoundaryTile tm q a qNew w` is `[↟ₛq, ↟ₜa, #]`. -/
@[simp]
theorem rightMoveBoundaryTile_top (tm : SingleTapeTM Symbol)
  (q : tm.State) (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (rightMoveBoundaryTile tm q a qNew w).top = [↟ₛq, ↟ₜa, #] := rfl

/-- The bottom word of `rightMoveBoundaryTile tm q a qNew w` is
  `[↟ₜw, stateMarker tm qNew, ↟ₜnone, #]`. -/
@[simp]
theorem rightMoveBoundaryTile_bot (tm : SingleTapeTM Symbol)
  (q : tm.State) (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (rightMoveBoundaryTile tm q a qNew w).bot =
    [↟ₜw, stateMarker tm qNew, ↟ₜ(none : Option Symbol), #] := rfl

/-- `τ1` of `stepTilesRightBoundary` reproduces the current configuration block. -/
theorem τ1_stepTilesRightBoundary (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_right_empty : t.right.toList = []) :
    τ1 (stepTilesRightBoundary tm q qNew t w) = encodeRunningCfg tm q t ++ [#] := by
  simp only [stepTilesRightBoundary, τ1_append, τ1_cons, τ1_nil,
             τ1_map_copyTile, rightMoveBoundaryTile_top,
             List.append_nil, encodeRunningCfg, h_right_empty,
             liftTape_cons, liftTape_nil]
  simp [List.append_assoc]

/-- `τ2` of `stepTilesRightBoundary` is the lifted left tape, then `↟ₜw`, the new state marker,
a blank and `#`. -/
theorem τ2_stepTilesRightBoundary (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    τ2 (stepTilesRightBoundary tm q qNew t w) =
      liftTape tm t.left.toList.reverse ++
      [↟ₜw, stateMarker tm qNew, ↟ₜ(none : Option Symbol), #] := by
  simp only [stepTilesRightBoundary, τ2_append, τ2_cons, τ2_nil,
             τ2_map_copyTile, rightMoveBoundaryTile_bot, List.append_nil]

/-- Every tile in `stepTilesRightBoundary` belongs to `haltTiles tm`. -/
theorem stepTilesRightBoundary_subset_haltTiles (tm : EncodableTM Symbol)
    (q : tm.toSingleTapeTM.State) (a : Option Symbol) (qNew : Option tm.toSingleTapeTM.State)
    (t : BiTape Symbol) (w : Option Symbol)
    (htr : tm.toSingleTapeTM.tr q a = (⟨w, some Turing.Dir.right⟩, qNew))
    (hhead : t.head = a)
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
    (htile : tile ∈ stepTilesRightBoundary tm.toSingleTapeTM q qNew t w) [Encodable Symbol] :
    tile ∈ haltTiles tm := by
  simp only [stepTilesRightBoundary, List.mem_append, List.mem_cons,
             List.not_mem_nil, or_false] at htile
  rcases htile with hl | rfl
  · exact map_copyTile_subset_haltTiles tm _ tile hl
  · refine transitionTile_mem_haltTiles tm q a _ ?_
    simp only [transitionTilesFor]; rw [htr]; subst hhead
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- After a non-degenerate right-boundary move, the encoding of the configuration is the lifted
left tape, then `↟ₜw`, the new state marker and a blank. -/
theorem encodeCfg_after_right_move_boundary_eq (tm : SingleTapeTM Symbol)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.left.toList ≠ [])
    (h_right_empty : t.right.toList = []) :
    encodeCfg tm ⟨qNew, (t.write w).moveRight⟩ =
      liftTape tm t.left.toList.reverse ++
      [↟ₜw, stateMarker tm qNew, ↟ₜ(none : Option Symbol)] := by
  have h_left : ((t.write w).moveRight).left.toList = w :: t.left.toList :=
    cons_toList_of_nondeg w t.left h_nondeg
  have h_head : ((t.write w).moveRight).head = none :=
    head_of_toList_eq_nil _ h_right_empty
  have h_right : ((t.write w).moveRight).right.toList = [] :=
    tail_toList_of_toList_eq_nil _ h_right_empty
  cases qNew with
  | none =>
    change encodeHaltedCfg tm _ = _
    simp only [encodeHaltedCfg, h_left, h_head, h_right,
               List.reverse_cons, liftTape_append, liftTape_cons,
               liftTape_nil, stateMarker_none]
    simp [List.append_assoc]
  | some q' =>
    change encodeRunningCfg tm q' _ = _
    simp only [encodeRunningCfg, h_left, h_head, h_right,
               List.reverse_cons, liftTape_append, liftTape_cons,
               liftTape_nil, stateMarker_some]
    simp [List.append_assoc]

/-- In the non-degenerate right-boundary case, `τ2 = encodeCfg(post-step) ++ [#]`. -/
theorem τ2_stepTilesRightBoundary_eq_encodeCfg (tm : SingleTapeTM Symbol)
    (q : tm.State) (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.left.toList ≠ []) (h_right_empty : t.right.toList = []) :
    τ2 (stepTilesRightBoundary tm q qNew t w) =
      encodeCfg tm ⟨qNew, (t.write w).moveRight⟩ ++ [#] := by
  rw [τ2_stepTilesRightBoundary,
      encodeCfg_after_right_move_boundary_eq tm qNew t w h_nondeg h_right_empty]
  simp [List.append_assoc]

/-- `leftMoveTile` for symbol `b` belongs to `transitionTilesFor q a` for left moves. -/
theorem leftMoveTile_mem_transitionTilesFor (tm : SingleTapeTM Symbol)
    (q : tm.State) (a : Option Symbol) (w : Option Symbol)
    (qNew : Option tm.State) (b : Option Symbol)
    (htr : tm.tr q a = (⟨w, some Turing.Dir.left⟩, qNew)) [Encodable Symbol] :
    leftMoveTile tm q a qNew w b ∈ transitionTilesFor tm q a := by
  simp only [transitionTilesFor]; rw [htr]
  simp


/-- Tile sequence simulating a left-move step in the interior. -/
def stepTilesLeftInterior (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    List (Tile (Alpha tm.State Symbol)) :=
  (t.left.tail.toList.reverse.map (copyTile tm)) ++
  [leftMoveTile tm q t.head qNew w t.left.head] ++
  (t.right.toList.map (copyTile tm)) ++
  [sepTile tm]

/-- The top word of `leftMoveTile tm q a qNew w b` is `[↟ₜb, ↟ₛq, ↟ₜa]`. -/
@[simp]
theorem leftMoveTile_top (tm : SingleTapeTM Symbol) (q : tm.State)
  (a : Option Symbol) (qNew : Option tm.State) (w b : Option Symbol) :
  (leftMoveTile tm q a qNew w b).top = [↟ₜb, ↟ₛq, ↟ₜa] := rfl

/-- The bottom word of `leftMoveTile tm q a qNew w b` is `[stateMarker tm qNew, ↟ₜb, ↟ₜw]`. -/
@[simp]
theorem leftMoveTile_bot (tm : SingleTapeTM Symbol) (q : tm.State)
  (a : Option Symbol) (qNew : Option tm.State) (w b : Option Symbol) :
  (leftMoveTile tm q a qNew w b).bot = [stateMarker tm qNew, ↟ₜb, ↟ₜw] := rfl

/-- `τ1` of `stepTilesLeftInterior` reproduces the current configuration block. -/
theorem τ1_stepTilesLeftInterior (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_left_ne : t.left.toList ≠ []) :
    τ1 (stepTilesLeftInterior tm q qNew t w) = encodeRunningCfg tm q t ++ [#] := by
  simp only [stepTilesLeftInterior, τ1_append, τ1_cons, τ1_nil,
             τ1_map_copyTile, leftMoveTile_top, sepTile_top,
             List.append_nil, encodeRunningCfg, liftTape_cons]
  have h_split : t.left.toList.reverse = t.left.tail.toList.reverse ++ [t.left.head] := by
    conv_lhs => rw [← head_cons_tail_toList t.left h_left_ne]
    simp [List.reverse_cons]
  rw [h_split, liftTape_append, liftTape_cons, liftTape_nil]
  simp [List.append_assoc]

/-- `τ2` of `stepTilesLeftInterior` is the lifted tail of the left tape, then the new state
marker, the lifted left head and `↟ₜw`, then the lifted right tape and `#`. -/
theorem τ2_stepTilesLeftInterior (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    τ2 (stepTilesLeftInterior tm q qNew t w) =
      liftTape tm t.left.tail.toList.reverse ++
      [stateMarker tm qNew, ↟ₜt.left.head, ↟ₜw] ++
      liftTape tm t.right.toList ++
      [#] := by
  simp only [stepTilesLeftInterior, τ2_append, τ2_cons, τ2_nil,
             τ2_map_copyTile, leftMoveTile_bot, sepTile_bot, List.append_nil]

/-- Every tile in `stepTilesLeftInterior` belongs to `haltTiles tm`. -/
theorem stepTilesLeftInterior_subset_haltTiles (tm : EncodableTM Symbol)
    (q : tm.toSingleTapeTM.State) (a : Option Symbol) (qNew : Option tm.toSingleTapeTM.State)
    (t : BiTape Symbol) (w : Option Symbol)
    (htr : tm.toSingleTapeTM.tr q a = (⟨w, some Turing.Dir.left⟩, qNew))
    (hhead : t.head = a)
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
    (htile : tile ∈ stepTilesLeftInterior tm.toSingleTapeTM q qNew t w) [Encodable Symbol] :
    tile ∈ haltTiles tm := by
  simp only [stepTilesLeftInterior, List.mem_append, List.mem_cons,
             List.not_mem_nil, or_false] at htile
  rcases htile with ((hl | rfl) | hr) | rfl
  · exact map_copyTile_subset_haltTiles tm _ tile hl
  · refine transitionTile_mem_haltTiles tm q a _ ?_
    subst hhead
    exact leftMoveTile_mem_transitionTilesFor tm.toSingleTapeTM q t.head w qNew t.left.head htr
  · exact map_copyTile_subset_haltTiles tm _ tile hr
  · exact sepTile_mem_haltTiles tm

/-- After a non-degenerate interior left-move step, the encoding of the configuration is the
lifted tail of the left tape, then the new state marker, the lifted left head and `↟ₜw`, then the
lifted right tape. -/
theorem encodeCfg_after_left_move_eq (tm : SingleTapeTM Symbol)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.right.toList ≠ []) :
    encodeCfg tm ⟨qNew, (t.write w).moveLeft⟩ =
      liftTape tm t.left.tail.toList.reverse ++
      [stateMarker tm qNew, ↟ₜt.left.head, ↟ₜw] ++
      liftTape tm t.right.toList := by
  have h_left :
      ((t.write w).moveLeft).left.toList = t.left.tail.toList := rfl
  have h_head : ((t.write w).moveLeft).head = t.left.head := rfl
  have h_right :
      ((t.write w).moveLeft).right.toList = w :: t.right.toList := by
    change (StackTape.cons _ _).toList = _
    exact cons_toList_of_nondeg w t.right h_nondeg
  cases qNew with
  | none =>
    change encodeHaltedCfg tm _ = _
    simp only [encodeHaltedCfg, h_left, h_head, h_right,
               liftTape_cons, stateMarker_none]
    simp [List.append_assoc]
  | some q' =>
    change encodeRunningCfg tm q' _ = _
    simp only [encodeRunningCfg, h_left, h_head, h_right,
               liftTape_cons, stateMarker_some]
    simp [List.append_assoc]

/-- In the non-degenerate interior left-move case, `τ2 = encodeCfg(post-step) ++ [#]`. -/
theorem τ2_stepTilesLeftInterior_eq_encodeCfg (tm : SingleTapeTM Symbol)
    (q : tm.State) (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.right.toList ≠ []) :
    τ2 (stepTilesLeftInterior tm q qNew t w) =
      encodeCfg tm ⟨qNew, (t.write w).moveLeft⟩ ++ [#] := by
  rw [τ2_stepTilesLeftInterior,
      encodeCfg_after_left_move_eq tm qNew t w h_nondeg]

/-- Tile sequence simulating a left-move step at the left boundary. -/
def stepTilesLeftBoundary (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    List (Tile (Alpha tm.State Symbol)) :=
  [leftMoveBoundaryTile tm q t.head qNew w] ++
  (t.right.toList.map (copyTile tm)) ++
  [sepTile tm]

/-- The top word of `leftMoveBoundaryTile tm q a qNew w` is `[↟ₛq, ↟ₜa]`. -/
@[simp]
theorem leftMoveBoundaryTile_top (tm : SingleTapeTM Symbol)
  (q : tm.State) (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (leftMoveBoundaryTile tm q a qNew w).top = [↟ₛq, ↟ₜa] := rfl

/-- The bottom word of `leftMoveBoundaryTile tm q a qNew w` is
  `[stateMarker tm qNew, ↟ₜnone, ↟ₜw]`. -/
@[simp]
theorem leftMoveBoundaryTile_bot (tm : SingleTapeTM Symbol)
  (q : tm.State) (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
  (leftMoveBoundaryTile tm q a qNew w).bot =
    [stateMarker tm qNew, ↟ₜ(none : Option Symbol), ↟ₜw] := rfl

/-- `τ1` of `stepTilesLeftBoundary` reproduces the current configuration block. -/
theorem τ1_stepTilesLeftBoundary (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_left_empty : t.left.toList = []) :
    τ1 (stepTilesLeftBoundary tm q qNew t w) = encodeRunningCfg tm q t ++ [#] := by
  simp only [stepTilesLeftBoundary, τ1_append, τ1_cons, τ1_nil,
             τ1_map_copyTile, leftMoveBoundaryTile_top, sepTile_top,
             List.append_nil, encodeRunningCfg, h_left_empty,
             liftTape_cons, liftTape_nil, List.reverse_nil]
  simp

/-- `τ2` of `stepTilesLeftBoundary` is the new state marker, a blank and `↟ₜw`, then the lifted
right tape and `#`. -/
theorem τ2_stepTilesLeftBoundary (tm : SingleTapeTM Symbol) (q : tm.State)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol) :
    τ2 (stepTilesLeftBoundary tm q qNew t w) =
      [stateMarker tm qNew, ↟ₜ(none : Option Symbol), ↟ₜw] ++
      liftTape tm t.right.toList ++
      [#] := by
  simp only [stepTilesLeftBoundary, τ2_append, τ2_cons, τ2_nil,
             τ2_map_copyTile, leftMoveBoundaryTile_bot, sepTile_bot, List.append_nil]

/-- After a non-degenerate left-boundary move, the encoding of the configuration is the new state
marker, a blank and `↟ₜw`, then the lifted right tape. -/
theorem encodeCfg_after_left_move_boundary_eq (tm : SingleTapeTM Symbol)
    (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.right.toList ≠ [])
    (h_left_empty : t.left.toList = []) :
    encodeCfg tm ⟨qNew, (t.write w).moveLeft⟩ =
      [stateMarker tm qNew, ↟ₜ(none : Option Symbol), ↟ₜw] ++
      liftTape tm t.right.toList := by
  have h_left : ((t.write w).moveLeft).left.toList = [] :=
    tail_toList_of_toList_eq_nil _ h_left_empty
  have h_head : ((t.write w).moveLeft).head = none :=
    head_of_toList_eq_nil _ h_left_empty
  have h_right : ((t.write w).moveLeft).right.toList = w :: t.right.toList :=
    cons_toList_of_nondeg w t.right h_nondeg
  cases qNew with
  | none =>
    change encodeHaltedCfg tm _ = _
    simp only [encodeHaltedCfg, h_left, h_head, h_right,
               List.reverse_nil, liftTape_cons, liftTape_nil,
               stateMarker_none, List.nil_append, List.cons_append]
  | some q' =>
    change encodeRunningCfg tm q' _ = _
    simp only [encodeRunningCfg, h_left, h_head, h_right,
               List.reverse_nil, liftTape_cons, liftTape_nil,
               stateMarker_some, List.nil_append, List.cons_append]

/-- In the non-degenerate left-boundary case, `τ2 = encodeCfg(post-step) ++ [#]`. -/
theorem τ2_stepTilesLeftBoundary_eq_encodeCfg (tm : SingleTapeTM Symbol)
    (q : tm.State) (qNew : Option tm.State) (t : BiTape Symbol) (w : Option Symbol)
    (h_nondeg : w ≠ none ∨ t.right.toList ≠ []) (h_left_empty : t.left.toList = []) :
    τ2 (stepTilesLeftBoundary tm q qNew t w) =
      encodeCfg tm ⟨qNew, (t.write w).moveLeft⟩ ++ [#] := by
  rw [τ2_stepTilesLeftBoundary,
      encodeCfg_after_left_move_boundary_eq tm qNew t w h_nondeg h_left_empty]

/-- The list-parameterised halted encoding: `liftTape left.reverse ++ [h⊥] ++ liftTape right`. -/
def encodeHaltList (tm : SingleTapeTM Symbol)
    (left right : List (Option Symbol)) : List (Alpha tm.State Symbol) :=
  liftTape tm left.reverse ++ [h⊥] ++ liftTape tm right

/-- `encodeHaltedCfg tm t` equals `encodeHaltList tm t.left.toList (t.head :: t.right.toList)`. -/
theorem encodeHaltedCfg_eq_encodeHaltList (tm : SingleTapeTM Symbol) (t : BiTape Symbol) :
    encodeHaltedCfg tm t =
      encodeHaltList tm t.left.toList (t.head :: t.right.toList) := by
  simp [encodeHaltedCfg, encodeHaltList, List.append_assoc]

/-- The top word of `absorbLeftTile tm a` is `[↟ₜa, h⊥]`. -/
@[simp]
theorem absorbLeftTile_top (tm : SingleTapeTM Symbol) (a : Option Symbol) :
  (absorbLeftTile tm a).top = [↟ₜa, h⊥] := rfl

/-- The bottom word of `absorbLeftTile tm a` is `[h⊥]`. -/
@[simp]
theorem absorbLeftTile_bot (tm : SingleTapeTM Symbol) (a : Option Symbol) :
  (absorbLeftTile tm a).bot = [h⊥] := rfl

/-- The top word of `absorbRightTile tm a` is `[h⊥, ↟ₜa]`. -/
@[simp]
theorem absorbRightTile_top (tm : SingleTapeTM Symbol) (a : Option Symbol) :
  (absorbRightTile tm a).top = [h⊥, ↟ₜa] := rfl

/-- The bottom word of `absorbRightTile tm a` is `[h⊥]`. -/
@[simp]
theorem absorbRightTile_bot (tm : SingleTapeTM Symbol) (a : Option Symbol) :
  (absorbRightTile tm a).bot = [h⊥] := rfl

/-- Tile sequence for one absorb-left iteration: removes the innermost left symbol `l` from
  `encodeHaltList (l :: rest) right`. -/
def stepTilesAbsorbLeft (tm : SingleTapeTM Symbol)
    (l : Option Symbol) (rest right : List (Option Symbol)) :
    List (Tile (Alpha tm.State Symbol)) :=
  rest.reverse.map (copyTile tm) ++
  [absorbLeftTile tm l] ++
  right.map (copyTile tm) ++
  [sepTile tm]

/-- Tile sequence for one absorb-right iteration: removes the leftmost right symbol `r` from
  `encodeHaltList left (r :: rest)`. -/
def stepTilesAbsorbRight (tm : SingleTapeTM Symbol)
    (left : List (Option Symbol)) (r : Option Symbol) (rest : List (Option Symbol)) :
    List (Tile (Alpha tm.State Symbol)) :=
  left.reverse.map (copyTile tm) ++
  [absorbRightTile tm r] ++
  rest.map (copyTile tm) ++
  [sepTile tm]

/-- `τ1` of `stepTilesAbsorbLeft` reproduces `encodeHaltList (l :: rest) right ++ [#]`. -/
theorem τ1_stepTilesAbsorbLeft (tm : SingleTapeTM Symbol)
    (l : Option Symbol) (rest right : List (Option Symbol)) :
    τ1 (stepTilesAbsorbLeft tm l rest right) =
      encodeHaltList tm (l :: rest) right ++ [#] := by
  simp only [stepTilesAbsorbLeft, τ1_append, τ1_cons, τ1_nil,
             τ1_map_copyTile, absorbLeftTile_top, sepTile_top,
             List.append_nil, encodeHaltList,
             List.reverse_cons, liftTape_append, liftTape_cons, liftTape_nil]
  simp [List.append_assoc]

/-- `τ2` of `stepTilesAbsorbLeft` produces `encodeHaltList rest right ++ [#]`. -/
theorem τ2_stepTilesAbsorbLeft (tm : SingleTapeTM Symbol)
    (l : Option Symbol) (rest right : List (Option Symbol)) :
    τ2 (stepTilesAbsorbLeft tm l rest right) =
      encodeHaltList tm rest right ++ [#] := by
  simp only [stepTilesAbsorbLeft, τ2_append, τ2_cons, τ2_nil,
             τ2_map_copyTile, absorbLeftTile_bot, sepTile_bot,
             List.append_nil, encodeHaltList]

/-- `τ1` of `stepTilesAbsorbRight` reproduces `encodeHaltList left (r :: rest) ++ [#]`. -/
theorem τ1_stepTilesAbsorbRight (tm : SingleTapeTM Symbol)
    (left : List (Option Symbol)) (r : Option Symbol) (rest : List (Option Symbol)) :
    τ1 (stepTilesAbsorbRight tm left r rest) =
      encodeHaltList tm left (r :: rest) ++ [#] := by
  simp only [stepTilesAbsorbRight, τ1_append, τ1_cons, τ1_nil,
             τ1_map_copyTile, absorbRightTile_top, sepTile_top,
             List.append_nil, encodeHaltList, liftTape_cons]
  simp [List.append_assoc]

/-- `τ2` of `stepTilesAbsorbRight` produces `encodeHaltList left rest ++ [#]`. -/
theorem τ2_stepTilesAbsorbRight (tm : SingleTapeTM Symbol)
    (left : List (Option Symbol)) (r : Option Symbol) (rest : List (Option Symbol)) :
    τ2 (stepTilesAbsorbRight tm left r rest) =
      encodeHaltList tm left rest ++ [#] := by
  simp only [stepTilesAbsorbRight, τ2_append, τ2_cons, τ2_nil,
             τ2_map_copyTile, absorbRightTile_bot, sepTile_bot,
             List.append_nil, encodeHaltList]

/-- Every tile in `stepTilesAbsorbLeft` belongs to `haltTiles tm`. -/
theorem stepTilesAbsorbLeft_subset_haltTiles (tm : EncodableTM Symbol)
    (l : Option Symbol) (rest right : List (Option Symbol))
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
    (htile : tile ∈ stepTilesAbsorbLeft tm.toSingleTapeTM l rest right) [Encodable Symbol] :
    tile ∈ haltTiles tm := by
  simp only [stepTilesAbsorbLeft, List.mem_append, List.mem_cons,
             List.not_mem_nil, or_false] at htile
  rcases htile with ((hl | rfl) | hr) | rfl
  · exact map_copyTile_subset_haltTiles tm _ tile hl
  · exact absorbLeftTile_mem_haltTiles tm l
  · exact map_copyTile_subset_haltTiles tm _ tile hr
  · exact sepTile_mem_haltTiles tm

/-- Every tile in `stepTilesAbsorbRight` belongs to `haltTiles tm`. -/
theorem stepTilesAbsorbRight_subset_haltTiles (tm : EncodableTM Symbol)
    (left : List (Option Symbol)) (r : Option Symbol) (rest : List (Option Symbol))
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
    (htile : tile ∈ stepTilesAbsorbRight tm.toSingleTapeTM left r rest) [Encodable Symbol] :
    tile ∈ haltTiles tm := by
  simp only [stepTilesAbsorbRight, List.mem_append, List.mem_cons,
             List.not_mem_nil, or_false] at htile
  rcases htile with ((hl | rfl) | hr) | rfl
  · exact map_copyTile_subset_haltTiles tm _ tile hl
  · exact absorbRightTile_mem_haltTiles tm r
  · exact map_copyTile_subset_haltTiles tm _ tile hr
  · exact sepTile_mem_haltTiles tm

/-- The tile sequence that absorbs all remaining tape symbols around `h⊥` and closes the match with
  `finalTile`. -/
def absorbAndFinish (tm : SingleTapeTM Symbol) :
    List (Option Symbol) → List (Option Symbol) → Stack (Alpha tm.State Symbol)
  | [],        []        => [finalTile tm]
  | [],        r :: rest => stepTilesAbsorbRight tm [] r rest ++
                              absorbAndFinish tm [] rest
  | l :: rest, right    => stepTilesAbsorbLeft tm l rest right ++
                              absorbAndFinish tm rest right

/-- `absorbAndFinish` satisfies the matching invariant
`τ1 = encodeHaltList left right ++ [#] ++ τ2`. -/
theorem absorbAndFinish_matching (tm : SingleTapeTM Symbol)
    (left right : List (Option Symbol)) :
    τ1 (absorbAndFinish tm left right) =
      encodeHaltList tm left right ++ [#] ++
        τ2 (absorbAndFinish tm left right) := by
  induction left, right using absorbAndFinish.induct with
  | case1 => simp [absorbAndFinish, finalTile, encodeHaltList, liftTape]
  | case2 r rest ih =>
    simp only [absorbAndFinish, τ1_append, τ2_append,
               τ1_stepTilesAbsorbRight, τ2_stepTilesAbsorbRight, ih,
               List.append_assoc]
  | case3 l rest right ih =>
    simp only [absorbAndFinish, τ1_append, τ2_append,
               τ1_stepTilesAbsorbLeft, τ2_stepTilesAbsorbLeft, ih,
               List.append_assoc]

/-- Every tile in `absorbAndFinish` belongs to `haltTiles tm`. -/
theorem absorbAndFinish_subset_haltTiles (tm : EncodableTM Symbol)
    (left right : List (Option Symbol))
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
    (htile : tile ∈ absorbAndFinish tm.toSingleTapeTM left right) [Encodable Symbol] :
    tile ∈ haltTiles tm := by
  induction left, right using absorbAndFinish.induct with
  | case1 =>
    simp only [absorbAndFinish, List.mem_singleton] at htile
    rw [htile]; exact finalTile_mem_haltTiles tm
  | case2 r rest ih =>
    simp only [absorbAndFinish, List.mem_append] at htile
    rcases htile with hL | hR
    · exact stepTilesAbsorbRight_subset_haltTiles tm [] r rest tile hL
    · exact ih hR
  | case3 l rest right ih =>
    simp only [absorbAndFinish, List.mem_append] at htile
    rcases htile with hL | hR
    · exact stepTilesAbsorbLeft_subset_haltTiles tm l rest right tile hL
    · exact ih hR

/-- The configuration reached by a single TM step from `⟨some q, t⟩`. -/
def stepResult (tm : SingleTapeTM Symbol) (q : tm.State) (t : BiTape Symbol) :
    tm.Cfg :=
  ⟨(tm.tr q t.head).2,
    (t.write (tm.tr q t.head).1.symbol).optionMove (tm.tr q t.head).1.movement⟩

/-- A running configuration steps to `stepResult`. -/
@[simp]
theorem tm_step_running (tm : SingleTapeTM Symbol) (q : tm.State) (t : BiTape Symbol) :
    some (stepResult tm q t) = tm.step ⟨some q, t⟩ := by
  simp only [SingleTapeTM.step, stepResult]

/-- Dispatch the simulation tile sequence for one TM step. -/
def stepTilesAux (tm : SingleTapeTM Symbol) (q : tm.State) (t : BiTape Symbol)
    (w : Option Symbol) (mov : Option Turing.Dir) (qNew : Option tm.State) :
    Stack (Alpha tm.State Symbol) :=
  match mov with
  | none                    => stepTilesNoMove tm q qNew t w
  | some Turing.Dir.right   =>
      match t.right.toList with
      | []     => stepTilesRightBoundary tm q qNew t w
      | _ :: _ => stepTilesRightInterior tm q qNew t w
  | some Turing.Dir.left    =>
      match t.left.toList with
      | []     => stepTilesLeftBoundary tm q qNew t w
      | _ :: _ => stepTilesLeftInterior tm q qNew t w

/-- The simulation tile sequence for one running TM step. -/
def stepTiles (tm : SingleTapeTM Symbol) (q : tm.State) (t : BiTape Symbol) :
    Stack (Alpha tm.State Symbol) :=
  stepTilesAux tm q t (tm.tr q t.head).1.symbol
    (tm.tr q t.head).1.movement (tm.tr q t.head).2

/-- `τ1` of `stepTilesAux` reproduces the current configuration block. -/
theorem τ1_stepTilesAux (tm : SingleTapeTM Symbol) (q : tm.State)
    (t : BiTape Symbol) (w : Option Symbol) (mov : Option Turing.Dir)
    (qNew : Option tm.State) :
    τ1 (stepTilesAux tm q t w mov qNew) = encodeRunningCfg tm q t ++ [#] := by
  unfold stepTilesAux
  cases mov with
  | none => exact τ1_stepTilesNoMove tm q qNew t w
  | some dir => cases dir with
    | right =>
      cases h_right : t.right.toList with
      | nil => exact τ1_stepTilesRightBoundary tm q qNew t w h_right
      | cons _ _ => exact τ1_stepTilesRightInterior tm q qNew t w
    | left =>
      cases h_left : t.left.toList with
      | nil => exact τ1_stepTilesLeftBoundary tm q qNew t w h_left
      | cons _ _ =>
        refine τ1_stepTilesLeftInterior tm q qNew t w ?_
        rw [h_left]; exact List.cons_ne_nil _ _

/-- Every tile in `stepTilesAux` belongs to `haltTiles tm`, given no left-boundary. -/
theorem stepTilesAux_subset_haltTiles (tm : EncodableTM Symbol) (q : tm.toSingleTapeTM.State)
    (a : Option Symbol) (t : BiTape Symbol) (w : Option Symbol)
    (mov : Option Turing.Dir) (qNew : Option tm.toSingleTapeTM.State)
    (htr : tm.toSingleTapeTM.tr q a = (⟨w, mov⟩, qNew)) (hhead : t.head = a)
    (h_no_lb : mov = some Turing.Dir.left → t.left.toList ≠ [])
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol))
    (htile : tile ∈ stepTilesAux tm.toSingleTapeTM q t w mov qNew) [Encodable Symbol] :
    tile ∈ haltTiles tm := by
  unfold stepTilesAux at htile
  cases mov with
  | none => exact stepTilesNoMove_subset_haltTiles tm q a qNew t w htr hhead tile htile
  | some dir => cases dir with
    | right =>
      cases h_right : t.right.toList with
      | nil =>
        rw [h_right] at htile
        exact stepTilesRightBoundary_subset_haltTiles tm q a qNew t w htr hhead tile htile
      | cons _ _ =>
        rw [h_right] at htile
        exact stepTilesRightInterior_subset_haltTiles tm q a qNew t w htr hhead tile htile
    | left =>
      cases h_left : t.left.toList with
      | nil => exact absurd h_left (h_no_lb rfl)
      | cons _ _ =>
        rw [h_left] at htile
        exact stepTilesLeftInterior_subset_haltTiles tm q a qNew t w htr hhead tile htile

/-- `τ2` of `stepTilesAux` equals `encodeCfg(post-step) ++ [#]`, given `w ≠ none`. -/
theorem τ2_stepTilesAux (tm : SingleTapeTM Symbol) (q : tm.State)
    (t : BiTape Symbol) (w : Option Symbol) (mov : Option Turing.Dir)
    (qNew : Option tm.State) (h_w_ne : w ≠ none) :
    τ2 (stepTilesAux tm q t w mov qNew) =
      encodeCfg tm ⟨qNew, (t.write w).optionMove mov⟩ ++ [#] := by
  unfold stepTilesAux
  cases mov with
  | none =>
    rw [τ2_stepTilesNoMove]
    change _ = encodeCfg tm ⟨qNew, t.write w⟩ ++ [#]
    cases qNew with
    | none =>
      simp only [encodeCfg_halted, encodeHaltedCfg, BiTape.write,
                 stateMarker_none, liftTape_cons, List.append_assoc,
                 List.cons_append, List.nil_append]
    | some q' =>
      simp only [encodeCfg_running, encodeRunningCfg, BiTape.write,
                 stateMarker_some, liftTape_cons, List.append_assoc,
                 List.cons_append, List.nil_append]
  | some dir => cases dir with
    | right =>
      cases h_right : t.right.toList with
      | nil => exact τ2_stepTilesRightBoundary_eq_encodeCfg tm q qNew t w (Or.inl h_w_ne) h_right
      | cons _ _ =>
        refine τ2_stepTilesRightInterior_eq_encodeCfg tm q qNew t w (Or.inl h_w_ne) ?_
        rw [h_right]; exact List.cons_ne_nil _ _
    | left =>
      cases h_left : t.left.toList with
      | nil => exact τ2_stepTilesLeftBoundary_eq_encodeCfg tm q qNew t w (Or.inl h_w_ne) h_left
      | cons _ _ => exact τ2_stepTilesLeftInterior_eq_encodeCfg tm q qNew t w (Or.inl h_w_ne)

/-- `τ1` of `stepTiles` reproduces the current configuration block. -/
theorem τ1_stepTiles (tm : SingleTapeTM Symbol) (q : tm.State) (t : BiTape Symbol) :
    τ1 (stepTiles tm q t) = encodeRunningCfg tm q t ++ [#] := by
  unfold stepTiles; exact τ1_stepTilesAux tm q t _ _ _

/-- Every tile in `stepTiles` belongs to `haltTiles tm`, given no left-boundary. -/
theorem stepTiles_subset_haltTiles (tm : EncodableTM Symbol) (q : tm.toSingleTapeTM.State)
    (t : BiTape Symbol)
    (h_no_lb : (tm.toSingleTapeTM.tr q t.head).1.movement = some Turing.Dir.left →
      t.left.toList ≠ [])
    (tile : Tile (Alpha tm.toSingleTapeTM.State Symbol)) [Encodable Symbol]
    (htile : tile ∈ stepTiles tm.toSingleTapeTM q t) :
    tile ∈ haltTiles tm := by
  unfold stepTiles at htile
  have htr : tm.toSingleTapeTM.tr q t.head =
      (⟨(tm.toSingleTapeTM.tr q t.head).1.symbol, (tm.toSingleTapeTM.tr q t.head).1.movement⟩,
        (tm.toSingleTapeTM.tr q t.head).2) := by
    rcases tm.toSingleTapeTM.tr q t.head with ⟨⟨_, _⟩, _⟩; rfl
  exact stepTilesAux_subset_haltTiles tm q t.head t _ _ _ htr rfl h_no_lb tile htile

/-- `τ2` of `stepTiles` equals `encodeCfg(post-step) ++ [#]`, given `NoBlankWrites`. -/
theorem τ2_stepTiles (tm : SingleTapeTM Symbol) (h_nbw : NoBlankWrites tm)
    (q : tm.State) (t : BiTape Symbol) :
    τ2 (stepTiles tm q t) = encodeCfg tm (stepResult tm q t) ++ [#] := by
  unfold stepTiles stepResult
  exact τ2_stepTilesAux tm q t _ _ _ (h_nbw q t.head)

/-- If `cfg` is reachable from the initial configuration and halts in `n` steps, then some stack
`A` drawn from `haltTiles tm` satisfies `τ1 A = encodeCfg cfg ++ [#] ++ τ2 A`. -/
theorem forward_aux (tm : EncodableTM Symbol) (h_nbw : NoBlankWrites tm.toSingleTapeTM)
    (w : List Symbol) (h_nlb : NoLeftBoundary tm.toSingleTapeTM w) (target_tape : BiTape Symbol)
    [Encodable Symbol] :
    ∀ (cfg : tm.toSingleTapeTM.Cfg) (n : ℕ),
      Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
        (SingleTapeTM.initCfg tm.toSingleTapeTM w) cfg →
      Relation.RelatesInSteps tm.toSingleTapeTM.TransitionRelation cfg ⟨none, target_tape⟩ n →
      ∃ A : Stack (Alpha tm.toSingleTapeTM.State Symbol),
        (∀ tile ∈ A, tile ∈ haltTiles tm) ∧
        τ1 A = encodeCfg tm.toSingleTapeTM cfg ++ [#] ++ τ2 A := by
  intro cfg n h_reach h_chain
  induction n generalizing cfg with
  | zero =>
    have hzero : cfg = ⟨none, target_tape⟩ := h_chain.zero; subst hzero
    refine ⟨absorbAndFinish tm.toSingleTapeTM target_tape.left.toList
              (target_tape.head :: target_tape.right.toList), ?_, ?_⟩
    · intro tile htile; exact absorbAndFinish_subset_haltTiles tm _ _ tile htile
    · rw [show encodeCfg tm.toSingleTapeTM (⟨none, target_tape⟩ : tm.toSingleTapeTM.Cfg) =
            encodeHaltedCfg tm.toSingleTapeTM target_tape from rfl,
          encodeHaltedCfg_eq_encodeHaltList]
      exact absorbAndFinish_matching tm.toSingleTapeTM _ _
  | succ n ih =>
    obtain ⟨cfg', h_step, h_rest⟩ := h_chain.succ'
    cases hcfg : cfg with
    | mk state tape => cases state with
      | none =>
        rw [hcfg] at h_step
        unfold SingleTapeTM.TransitionRelation at h_step
        simp [SingleTapeTM.step] at h_step
      | some q =>
        rw [hcfg] at h_step
        unfold SingleTapeTM.TransitionRelation at h_step
        rw [← tm_step_running] at h_step
        have h_cfg' : cfg' = stepResult tm.toSingleTapeTM q tape :=
          (Option.some.inj h_step).symm; subst h_cfg'
        have h_no_lb : (tm.toSingleTapeTM.tr q tape.head).1.movement = some Turing.Dir.left →
            tape.left.toList ≠ [] := by
          intro h_mov h_empty
          have := h_nlb cfg (by simpa [hcfg] using h_reach) q tape hcfg h_empty
          exact this h_mov
        have h_reach' : Relation.ReflTransGen tm.toSingleTapeTM.TransitionRelation
            (SingleTapeTM.initCfg tm.toSingleTapeTM w) (stepResult tm.toSingleTapeTM q tape) := by
          refine h_reach.tail ?_
          change tm.toSingleTapeTM.step cfg = some (stepResult tm.toSingleTapeTM q tape)
          rw [hcfg]; exact tm_step_running tm.toSingleTapeTM q tape
        obtain ⟨A', hA'_mem, hA'_match⟩ := ih (stepResult tm.toSingleTapeTM q tape) h_reach' h_rest
        refine ⟨stepTiles tm.toSingleTapeTM q tape ++ A', ?_, ?_⟩
        · intro tile htile
          rw [List.mem_append] at htile
          rcases htile with hL | hR
          · exact stepTiles_subset_haltTiles tm q tape h_no_lb tile hL
          · exact hA'_mem tile hR
        · rw [τ1_append, τ2_append, τ1_stepTiles, τ2_stepTiles tm.toSingleTapeTM h_nbw, hA'_match]
          rw [encodeCfg_running]

/-- If `tm.toSingleTapeTM` halts on `w`, then the reduced MPCP instance has a solution. -/
theorem mHasSolution_if_halt (tm : EncodableTM Symbol)
    (h_nbw : NoBlankWrites tm.toSingleTapeTM) (w : List Symbol)
    (h_nlb : NoLeftBoundary tm.toSingleTapeTM w) (h : Halts tm.toSingleTapeTM w)
    [Encodable Symbol] :
    MPCP.Solvable (startTile tm.toSingleTapeTM w) (haltTiles tm) := by
  obtain ⟨target_tape, h_chain⟩ := h
  obtain ⟨n, h_chain_n⟩ := h_chain.relatesInSteps
  obtain ⟨A, hA_mem, hA_match⟩ :=
    forward_aux tm h_nbw w h_nlb target_tape
      (SingleTapeTM.initCfg tm.toSingleTapeTM w) n Relation.ReflTransGen.refl h_chain_n
  refine ⟨A, ?_, ?_⟩
  · intro tile htile; exact List.mem_cons_of_mem _ (hA_mem tile htile)
  · show (startTile tm.toSingleTapeTM w).top ++ τ1 A = (startTile tm.toSingleTapeTM w).bot ++ τ2 A
    rw [startTile_top, startTile_bot, hA_match]
    show [#] ++
        (encodeCfg tm.toSingleTapeTM (SingleTapeTM.initCfg tm.toSingleTapeTM w) ++ [#] ++ τ2 A) =
      (# :: encodeCfg tm.toSingleTapeTM (SingleTapeTM.initCfg tm.toSingleTapeTM w) ++ [#]) ++
        τ2 A
    simp [List.append_assoc]

end DiagonaLean.Correspondence.MPCP.Reduction
