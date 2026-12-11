/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar
-/
module

public import DiagonaLean.Machines.Halt.Encoding
public import DiagonaLean.Correspondence.MPCP.Basic

@[expose] public section

/-! # Tiles of the reduction from the halting problem to MPCP

The alphabet `Alpha` of the MPCP instance built from a Turing machine, the encoding of
configurations (`encodeCfg`, `block`), and the tiles of the Hopcroft–Ullman construction: the start
tile `startTile tm w`, the copy, separator, transition, absorb and final tiles, and the list
`haltTiles tm` of all tiles but the start tile, with a theorem for each kind of tile saying that it
belongs to `haltTiles tm`.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
* [Y. Forster, E. Heiter, G. Smolka,
  *Verification of PCP-Related Computational Reductions in Coq*][ForsterHeiterSmolka2018]
-/

namespace DiagonaLean.Correspondence.MPCP.Reduction

open Cslib.Turing DiagonaLean.Correspondence.PCP DiagonaLean.Machines.Halt.Encoding

/-- The alphabet of the reduced MPCP instance, extending the tape alphabet with TM state labels, a
  halt marker, and a configuration separator. -/
inductive Alpha (Q : Type) (S : Type) where
  /-- `tape` lifts a tape symbol of the original TM. -/
  | tape  : Option S → Alpha Q S
  /-- `state` lifts a TM state (used to mark the head position in a configuration encoding). -/
  | state : Q → Alpha Q S
  /-- `halt` marks the halted TM (cslib's halting state is `none`, which has no tag; we introduce
    `halt` as the encoding's marker). -/
  | halt  : Alpha Q S
  /-- `sep` is the `#` configuration separator. -/
  | sep   : Alpha Q S
  deriving DecidableEq

@[inherit_doc Alpha.tape]  prefix:max "↟ₜ" => Alpha.tape
@[inherit_doc Alpha.state] prefix:max "↟ₛ" => Alpha.state
@[inherit_doc Alpha.sep]   notation   "#"  => Alpha.sep
@[inherit_doc Alpha.halt]  notation   "h⊥" => Alpha.halt

/-- Map state labels inside an extended TM configuration alphabet. -/
def Alpha.map {Q Q' S : Type} (g : Q → Q') : Alpha Q S → Alpha Q' S
  | .tape s  => .tape s
  | .state q => .state (g q)
  | .halt    => .halt
  | .sep     => .sep

/-- `Alpha.map` preserves injectivity of state mappings. -/
theorem Alpha.map_injective {Q Q' S : Type} {g : Q → Q'} (hg : Function.Injective g) :
    Function.Injective (Alpha.map g : Alpha Q S → Alpha Q' S) := by
  intro x y hxy
  cases x <;> cases y <;>
    simp only [Alpha.map, reduceCtorEq, Alpha.tape.injEq, Alpha.state.injEq] at hxy ⊢ <;>
    first | exact hxy | exact hg hxy

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Lift a list of tape symbols to the extended alphabet. -/
def liftTape (tm : SingleTapeTM Symbol) (l : List (Option Symbol)) :
    List (Alpha tm.State Symbol) :=
  l.map Alpha.tape

/-- `liftTape` of the empty list is empty. -/
@[simp]
theorem liftTape_nil (tm : SingleTapeTM Symbol) :
    liftTape tm ([] : List (Option Symbol)) = [] := rfl

/-- `liftTape` of a cons list prepends the lifted head symbol. -/
@[simp]
theorem liftTape_cons (tm : SingleTapeTM Symbol) (a : Option Symbol)
    (l : List (Option Symbol)) :
    liftTape tm (a :: l) = ↟ₜa :: liftTape tm l := rfl

/-- `liftTape` distributes over list concatenation. -/
@[simp]
theorem liftTape_append (tm : SingleTapeTM Symbol) (l1 l2 : List (Option Symbol)) :
    liftTape tm (l1 ++ l2) = liftTape tm l1 ++ liftTape tm l2 := by
  simp [liftTape, List.map_append]

/-- Flatten a `BiTape` to a list: `left.reverse ++ [head] ++ right`. -/
def biTapeToList (t : BiTape Symbol) : List (Option Symbol) :=
  t.left.toList.reverse ++ t.head :: t.right.toList

/-- Encode a running configuration `⟨some q, t⟩` as `left.reverse ++ [↟ₛq, ↟ₜhead] ++ right`,
  placing the state marker immediately before the head symbol. -/
def encodeRunningCfg (tm : SingleTapeTM Symbol) (q : tm.State) (t : BiTape Symbol) :
    List (Alpha tm.State Symbol) :=
  liftTape tm t.left.toList.reverse ++ ↟ₛq :: liftTape tm (t.head :: t.right.toList)

/-- Encode a halted configuration `⟨none, t⟩` using `h⊥` in place of a state symbol. -/
def encodeHaltedCfg (tm : SingleTapeTM Symbol) (t : BiTape Symbol) :
    List (Alpha tm.State Symbol) :=
  liftTape tm t.left.toList.reverse ++ h⊥ :: liftTape tm (t.head :: t.right.toList)

/-- Encode an arbitrary configuration. -/
def encodeCfg (tm : SingleTapeTM Symbol) : tm.Cfg → List (Alpha tm.State Symbol)
  | ⟨some q, t⟩ => encodeRunningCfg tm q t
  | ⟨none,   t⟩ => encodeHaltedCfg tm t

/-- Wrap a configuration encoding in `#…#` separators. -/
def block (tm : SingleTapeTM Symbol) (cfg : tm.Cfg) :
    List (Alpha tm.State Symbol) :=
  # :: encodeCfg tm cfg ++ [#]

/-- The `#…#`-wrapped encoding of the initial configuration on input `w`. -/
def initBlock (tm : SingleTapeTM Symbol) (w : List Symbol) :
    List (Alpha tm.State Symbol) :=
  block tm (SingleTapeTM.initCfg tm w)

/-- `encodeCfg` unfolds to `encodeRunningCfg` on running configurations. -/
@[simp]
theorem encodeCfg_running (tm : SingleTapeTM Symbol) (q : tm.State)
    (t : BiTape Symbol) :
    encodeCfg tm { state := some q, BiTape := t } = encodeRunningCfg tm q t := rfl

/-- `encodeCfg` unfolds to `encodeHaltedCfg` on halted configurations. -/
@[simp]
theorem encodeCfg_halted (tm : SingleTapeTM Symbol) (t : BiTape Symbol) :
    encodeCfg tm { state := none, BiTape := t } = encodeHaltedCfg tm t := rfl

/-- The start tile: `top = [#]`, `bot = # :: encodeCfg(initCfg) ++ [#]`. Forces every MPCP solution
  to begin here, seeding the bottom with the initial configuration and establishing the simulation
  lookahead. -/
def startTile (tm : SingleTapeTM Symbol) (w : List Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [#]
  bot := # :: encodeCfg tm (SingleTapeTM.initCfg tm w) ++ [#]

/-- Copy tile for tape symbol `a`: `top = bot = [↟ₜa]`. Advances an unchanged tape symbol from one
  configuration to the next. -/
def copyTile (tm : SingleTapeTM Symbol) (a : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [↟ₜa]
  bot := [↟ₜa]

/-- Separator-copy tile: `top = bot = [#]`. Copies the configuration separator. -/
def sepTile (tm : SingleTapeTM Symbol) : Tile (Alpha tm.State Symbol) where
  top := [#]
  bot := [#]

/-- Encode a possibly-halting next state: `↟ₛq'` if continuing to `q'`, `h⊥` if halting. -/
def stateMarker (tm : SingleTapeTM Symbol) :
    Option tm.State → Alpha tm.State Symbol
  | some q' => ↟ₛq'
  | none    => h⊥

/-- Transition tile for a no-move step `q a → qNew w`:
  `top = [↟ₛq, ↟ₜa]`, `bot = [stateMarker qNew, ↟ₜw]`. -/
def noMoveTile (tm : SingleTapeTM Symbol) (q : tm.State)
    (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [↟ₛq, ↟ₜa]
  bot := [stateMarker tm qNew, ↟ₜw]

/-- Transition tile for a right-move step in the interior:
  `top = [↟ₛq, ↟ₜa]`, `bot = [↟ₜw, stateMarker qNew]`. -/
def rightMoveTile (tm : SingleTapeTM Symbol) (q : tm.State)
    (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [↟ₛq, ↟ₜa]
  bot := [↟ₜw, stateMarker tm qNew]

/-- Transition tile for a right-move step at the right boundary. Packages the closing `#` and an
  explicit blank for the new head: `top = [↟ₛq, ↟ₜa, #]`,
  `bot = [↟ₜw, stateMarker qNew, ↟ₜnone, #]`. -/
def rightMoveBoundaryTile (tm : SingleTapeTM Symbol) (q : tm.State)
    (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [↟ₛq, ↟ₜa, #]
  bot := [↟ₜw, stateMarker tm qNew, ↟ₜ(none : Option Symbol), #]

/-- Transition tile for a left-move step in the interior, with `b` the symbol immediately to the
  left of the head: `top = [↟ₜb, ↟ₛq, ↟ₜa]`, `bot = [stateMarker qNew, ↟ₜb, ↟ₜw]`. -/
def leftMoveTile (tm : SingleTapeTM Symbol) (q : tm.State)
    (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol)
    (b : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [↟ₜb, ↟ₛq, ↟ₜa]
  bot := [stateMarker tm qNew, ↟ₜb, ↟ₜw]

/-- Transition tile for a left-move step at the left boundary. Inserts an explicit blank as the new
  head: `top = [↟ₛq, ↟ₜa]`, `bot = [stateMarker qNew, ↟ₜnone, ↟ₜw]`. -/
def leftMoveBoundaryTile (tm : SingleTapeTM Symbol) (q : tm.State)
    (a : Option Symbol) (qNew : Option tm.State) (w : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [↟ₛq, ↟ₜa]
  bot := [stateMarker tm qNew, ↟ₜ(none : Option Symbol), ↟ₜw]

/-- Absorb tile for the symbol immediately to the left of `h⊥`: `top = [↟ₜa, h⊥]`, `bot = [h⊥]`. -/
def absorbLeftTile (tm : SingleTapeTM Symbol) (a : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [↟ₜa, h⊥]
  bot := [h⊥]

/-- Absorb tile for the symbol immediately to the right of `h⊥`: `top = [h⊥, ↟ₜa]`, `bot = [h⊥]`. -/
def absorbRightTile (tm : SingleTapeTM Symbol) (a : Option Symbol) :
    Tile (Alpha tm.State Symbol) where
  top := [h⊥, ↟ₜa]
  bot := [h⊥]

/-- The closing tile: `top = [h⊥, #, #]`, `bot = [#]`. Equalises top and bot after all tape symbols
  around `h⊥` have been absorbed. -/
def finalTile (tm : SingleTapeTM Symbol) : Tile (Alpha tm.State Symbol) where
  top := [h⊥, #, #]
  bot := [#]

/-- The top word of `copyTile tm a` is `[↟ₜa]`. -/
@[simp]
theorem copyTile_top (tm : SingleTapeTM Symbol) (a : Option Symbol) :
  (copyTile tm a).top = [↟ₜa] := rfl

/-- The bottom word of `copyTile tm a` is `[↟ₜa]`. -/
@[simp]
theorem copyTile_bot (tm : SingleTapeTM Symbol) (a : Option Symbol) :
  (copyTile tm a).bot = [↟ₜa] := rfl

/-- The top word of `sepTile tm` is `[#]`. -/
@[simp]
theorem sepTile_top (tm : SingleTapeTM Symbol) : (sepTile tm).top = [#] := rfl

/-- The bottom word of `sepTile tm` is `[#]`. -/
@[simp]
theorem sepTile_bot (tm : SingleTapeTM Symbol) : (sepTile tm).bot = [#] := rfl

/-- `stateMarker tm (some q')` equals `↟ₛq'`. -/
@[simp]
theorem stateMarker_some (tm : SingleTapeTM Symbol) (q' : tm.State) :
  stateMarker tm (some q') = ↟ₛq' := rfl

/-- `stateMarker tm none` equals `h⊥`. -/
@[simp]
theorem stateMarker_none (tm : SingleTapeTM Symbol) :
  stateMarker tm (none : Option tm.State) = h⊥ := rfl

/-- The top word of `finalTile tm` is `[h⊥, #, #]`. -/
@[simp]
theorem finalTile_top (tm : SingleTapeTM Symbol) :
  (finalTile tm).top = [h⊥, #, #] := rfl

/-- The bottom word of `finalTile tm` is `[#]`. -/
@[simp]
theorem finalTile_bot (tm : SingleTapeTM Symbol) :
  (finalTile tm).bot = [#] := rfl

/-- `enumerate α` lists every element of `α`. -/
def enumerate (α : Type) [Fintype α] [Encodable α] : List α :=
  (List.range ((Finset.univ.image (Encodable.encode (α := α))).sup id + 1)).filterMap
    Encodable.decode

/-- Every element of `α` belongs to `enumerate α`. -/
@[simp]
theorem mem_enumerate {α : Type} [Fintype α] [Encodable α] (a : α) : a ∈ enumerate α := by
  apply List.mem_filterMap.mpr
  refine ⟨Encodable.encode a, ?_, Encodable.encodek a⟩
  apply List.mem_range.mpr
  have h : Encodable.encode a ∈ Finset.image Encodable.encode Finset.univ :=
    Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hle : Encodable.encode a ≤ (Finset.image Encodable.encode (Finset.univ : Finset α)).sup id :=
    by simp [Finset.le_sup]
  omega

/-- Generates copy tiles for all tape symbols (including blanks) to propagate unmodified tape
  content between configurations. -/
def copyTiles (tm : SingleTapeTM Symbol) [Encodable Symbol] :
    List (Tile (Alpha tm.State Symbol)) :=
  (enumerate (Option Symbol)).map (copyTile tm)

/-- The left and right absorb tiles for tape symbol `a`. -/
def absorbTilesFor (tm : SingleTapeTM Symbol) (a : Option Symbol) :
    List (Tile (Alpha tm.State Symbol)) :=
  [absorbLeftTile tm a, absorbRightTile tm a]

/-- All halt-absorb tiles, two per tape symbol. -/
def absorbTiles (tm : SingleTapeTM Symbol) [Encodable Symbol] :
    List (Tile (Alpha tm.State Symbol)) :=
  (enumerate (Option Symbol)).flatMap (absorbTilesFor tm)

/-- The transition tiles for a single `(q, a)` input pair, dispatching on the movement direction.
  Right-move produces two tiles (interior and boundary); left-move produces one tile per possible
  left-neighbour symbol. -/
def transitionTilesFor (tm : SingleTapeTM Symbol) (q : tm.State)
    (a : Option Symbol) [Encodable Symbol] : List (Tile (Alpha tm.State Symbol)) :=
  match tm.tr q a with
  | (⟨w, none⟩, qNew) =>
      [noMoveTile tm q a qNew w]
  | (⟨w, some Turing.Dir.right⟩, qNew) =>
      [rightMoveTile tm q a qNew w, rightMoveBoundaryTile tm q a qNew w]
  | (⟨w, some Turing.Dir.left⟩, qNew) =>
      (enumerate (Option Symbol)).map
        (fun b => leftMoveTile tm q a qNew w b)

/-- All transition tiles, ranging over every `(q, a)` input pair. -/
def transitionTiles (tm : EncodableTM Symbol) [Encodable Symbol] :
    List (Tile (Alpha tm.State Symbol)) :=
  letI := tm.stateEncodable
  (enumerate (tm.State × Option Symbol)).flatMap
    (fun qa => transitionTilesFor tm.toSingleTapeTM qa.1 qa.2)

/-- The transition tiles are those of the pairs of a state and a cell. -/
theorem mem_transitionTiles [Encodable Symbol] (tm : EncodableTM Symbol)
    (x : Tile (Alpha tm.State Symbol)) :
    x ∈ transitionTiles tm ↔ ∃ q a, x ∈ transitionTilesFor tm.toSingleTapeTM q a := by
  let := tm.stateEncodable
  simp only [transitionTiles, List.mem_flatMap]
  exact ⟨fun ⟨qa, _, h⟩ => ⟨qa.1, qa.2, h⟩, fun ⟨q, a, h⟩ => ⟨(q, a), mem_enumerate _, h⟩⟩

/-- The full MPCP tile set for the reduction, excluding the start tile. Consists of copy tiles, the
  separator tile, all transition tiles, all absorb tiles, and the final tile. -/
def haltTiles (tm : EncodableTM Symbol) [Encodable Symbol] :
    Stack (Alpha tm.State Symbol) :=
  (copyTiles tm.toSingleTapeTM) ++
  [sepTile tm.toSingleTapeTM] ++
  transitionTiles tm ++
  absorbTiles tm.toSingleTapeTM ++
  [finalTile tm.toSingleTapeTM]

/-- The copy tile for `a` belongs to `haltTiles tm`. -/
theorem copyTile_mem_haltTiles (tm : EncodableTM Symbol) (a : Option Symbol) [Encodable Symbol] :
    copyTile tm.toSingleTapeTM a ∈ haltTiles tm := by
  refine List.mem_append_left _ ?_; refine List.mem_append_left _ ?_
  refine List.mem_append_left _ ?_; refine List.mem_append_left _ ?_
  refine List.mem_toArray.mp ?_
  simp[copyTile, copyTiles]


/-- The separator tile belongs to `haltTiles tm`. -/
theorem sepTile_mem_haltTiles (tm : EncodableTM Symbol) [Encodable Symbol] :
    sepTile tm.toSingleTapeTM ∈ haltTiles tm := by
  refine List.mem_append_left _ ?_; refine List.mem_append_left _ ?_
  refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- The final tile belongs to `haltTiles tm`. -/
theorem finalTile_mem_haltTiles (tm : EncodableTM Symbol) [Encodable Symbol] :
    finalTile tm.toSingleTapeTM ∈ haltTiles tm := by
  refine List.mem_append_right _ ?_
  exact List.mem_singleton.mpr rfl

/-- The left absorb tile for `a` belongs to `haltTiles tm`. -/
theorem absorbLeftTile_mem_haltTiles (tm : EncodableTM Symbol) (a : Option Symbol)
    [Encodable Symbol] :
    absorbLeftTile tm.toSingleTapeTM a ∈ haltTiles tm := by
  refine List.mem_append_left _ ?_; refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ?_
  use a
  simp[absorbLeftTile, absorbTilesFor]

/-- The right absorb tile for `a` belongs to `haltTiles tm`. -/
theorem absorbRightTile_mem_haltTiles (tm : EncodableTM Symbol) (a : Option Symbol)
    [Encodable Symbol] :
    absorbRightTile tm.toSingleTapeTM a ∈ haltTiles tm := by
  refine List.mem_append_left _ ?_; refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ?_
  use a
  simp[absorbRightTile, absorbTilesFor]

/-- Every tile produced by `transitionTilesFor tm q a` belongs to `transitionTiles tm`. -/
theorem transitionTilesFor_subset_transitionTiles (tm : EncodableTM Symbol)
    (q : tm.State) (a : Option Symbol) (t : Tile (Alpha tm.State Symbol)) [Encodable Symbol]
    (ht : t ∈ transitionTilesFor tm.toSingleTapeTM q a) :
    t ∈ transitionTiles tm := by
      unfold transitionTiles
      simp only [List.mem_flatMap, mem_enumerate, true_and, Prod.exists]
      use q, a

/-- Every transition tile belongs to `haltTiles tm`. -/
theorem transitionTile_mem_haltTiles (tm : EncodableTM Symbol) (q : tm.State)
    (a : Option Symbol) (t : Tile (Alpha tm.State Symbol)) [Encodable Symbol]
    (ht : t ∈ transitionTilesFor tm.toSingleTapeTM q a) :
    t ∈ haltTiles tm := by
  refine List.mem_append_left _ ?_; refine List.mem_append_left _ ?_
  refine List.mem_append_right _ ?_
  exact transitionTilesFor_subset_transitionTiles tm q a t ht

/-- `τ1` of a sequence of copy tiles equals the lifted tape list. -/
@[simp]
theorem τ1_map_copyTile (tm : SingleTapeTM Symbol) (syms : List (Option Symbol)) :
    τ1 (syms.map (copyTile tm)) = liftTape tm syms := by
  induction syms with
  | nil => rfl
  | cons a syms ih => simp [τ1_cons, ih, liftTape]

/-- `τ2` of a sequence of copy tiles equals the lifted tape list. -/
@[simp]
theorem τ2_map_copyTile (tm : SingleTapeTM Symbol) (syms : List (Option Symbol)) :
    τ2 (syms.map (copyTile tm)) = liftTape tm syms := by
  induction syms with
  | nil => rfl
  | cons a syms ih => simp [τ2_cons, ih, liftTape]

/-- Every tile in a sequence of copy tiles belongs to `haltTiles tm`. -/
theorem map_copyTile_subset_haltTiles (tm : EncodableTM Symbol)
    (syms : List (Option Symbol)) (t : Tile (Alpha tm.State Symbol)) [Encodable Symbol]
    (ht : t ∈ syms.map (copyTile tm.toSingleTapeTM)) :
    t ∈ haltTiles tm := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  exact copyTile_mem_haltTiles tm a

/-- The top word of `startTile tm w` is `[#]`. -/
@[simp]
theorem startTile_top (tm : SingleTapeTM Symbol) (w : List Symbol) :
  (startTile tm w).top = [#] := rfl

/-- The bottom word of `startTile tm w` is `# :: encodeCfg(initCfg) ++ [#]`. -/
@[simp]
theorem startTile_bot (tm : SingleTapeTM Symbol) (w : List Symbol) :
  (startTile tm w).bot =
    # :: encodeCfg tm (SingleTapeTM.initCfg tm w) ++ [#] := rfl

/-- `block tm cfg` unfolds to `# :: encodeCfg tm cfg ++ [#]`. -/
@[simp]
theorem block_eq (tm : SingleTapeTM Symbol) (cfg : tm.Cfg) :
  block tm cfg = # :: encodeCfg tm cfg ++ [#] := rfl

end DiagonaLean.Correspondence.MPCP.Reduction
