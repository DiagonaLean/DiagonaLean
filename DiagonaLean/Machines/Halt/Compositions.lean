/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Akhilesh Balaji
-/
module

public import Mathlib.Tactic.DeriveFintype
public import DiagonaLean.Machines.Halt.Basic
public import DiagonaLean.Machines.Halt.Helpers

@[expose] public section

/-! # Sequential composition and self-pairing

Sequential composition of single-tape TMs and the self-pairing machine `pairSelfTM`,
which computes `w ↦ encodePair w w = w ++ [true, true] ++ w`. Together these are used
to reduce `IsHaltDecider` to `IsSelfHaltDecider` by preprocessing the input.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
-/

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

open Cslib.Turing SingleTapeTM DiagonaLean.Machines.Halt.Helpers DiagonaLean.Machines.Halt.Encoding

namespace DiagonaLean.Machines.Halt.Compositions

/-- Projects a `tm1` configuration into the composed machine, mapping a halted `tm1`
configuration to the initial state of `tm2`. -/
def compCfgL (tm1 tm2 : SingleTapeTM Symbol) : tm1.Cfg → (compComputer tm1 tm2).Cfg
  | ⟨some q, t⟩ => ⟨some (Sum.inl q), t⟩
  | ⟨none, t⟩   => ⟨some (Sum.inr tm2.q₀), t⟩

/-- Projects a `tm2` configuration into the composed machine. -/
def compCfgR (tm1 tm2 : SingleTapeTM Symbol) : tm2.Cfg → (compComputer tm1 tm2).Cfg
  | ⟨st, t⟩ => ⟨Option.map Sum.inr st, t⟩

/-- A single step of `tm1` lifts to a single step of the composed machine. -/
theorem compCfgL_step {tm1 tm2 : SingleTapeTM Symbol} {a b : tm1.Cfg}
    (h : tm1.TransitionRelation a b) :
    (compComputer tm1 tm2).TransitionRelation (compCfgL tm1 tm2 a) (compCfgL tm1 tm2 b) := by
  obtain ⟨_ | q, t⟩ := a
  · exact absurd h not_transitionRelation_of_halted
  rcases htr : tm1.tr q t.head with ⟨⟨wr, dir⟩, q'⟩
  simp only [TransitionRelation, step, htr, Option.some.injEq] at h
  subst h
  cases q' <;> simp only [compCfgL, TransitionRelation, step, compComputer, htr, Option.map]

/-- A single step of `tm2` lifts to a single step of the composed machine. -/
theorem compCfgR_step {tm1 tm2 : SingleTapeTM Symbol} {a b : tm2.Cfg}
    (h : tm2.TransitionRelation a b) :
    (compComputer tm1 tm2).TransitionRelation (compCfgR tm1 tm2 a) (compCfgR tm1 tm2 b) := by
  obtain ⟨_ | q, t⟩ := a
  · exact absurd h not_transitionRelation_of_halted
  rcases htr : tm2.tr q t.head with ⟨⟨wr, dir⟩, q'⟩
  simp only [TransitionRelation, step, htr, Option.some.injEq] at h
  subst h
  cases q' <;> simp only [compCfgR, TransitionRelation, step, compComputer, htr, Option.map]

/-- If `tm1` outputs `mid` on `w`, then the composed machine runs from its initial
configuration on `w` to the initial state of `tm2` on the tape of `mid`. -/
theorem comp_left_trace {tm1 tm2 : SingleTapeTM Symbol} {w mid : List Symbol}
    (h : tm1.Outputs w mid) :
    Relation.ReflTransGen (compComputer tm1 tm2).TransitionRelation
      (SingleTapeTM.initCfg (compComputer tm1 tm2) w)
      ⟨some (Sum.inr tm2.q₀), BiTape.mk₁ mid⟩ := by
  have hlift := Relation.ReflTransGen.lift (compCfgL tm1 tm2)
    (fun _ _ hab => compCfgL_step hab) _ _ h
  simpa [Function.onFun, compCfgL, SingleTapeTM.initCfg, SingleTapeTM.haltCfg, compComputer]
    using hlift

/-- If `tm2` outputs `out` on `mid`, then the composed machine runs from the initial state of
`tm2` on the tape of `mid` to its halting configuration with output `out`. -/
theorem comp_right_trace {tm1 tm2 : SingleTapeTM Symbol} {mid out : List Symbol}
    (h : tm2.Outputs mid out) :
    Relation.ReflTransGen (compComputer tm1 tm2).TransitionRelation
      ⟨some (Sum.inr tm2.q₀), BiTape.mk₁ mid⟩
      (SingleTapeTM.haltCfg (compComputer tm1 tm2) out) := by
  have hlift := Relation.ReflTransGen.lift (compCfgR tm1 tm2)
    (fun _ _ hab => compCfgR_step hab) _ _ h
  simpa [Function.onFun, compCfgR, SingleTapeTM.initCfg, SingleTapeTM.haltCfg, compComputer]
    using hlift

/-- If `tm1` outputs `mid` from `w` and `tm2` outputs `out` from `mid`,
their sequential composition outputs `out` from `w`. -/
theorem compComputer_seq_outputs {tm1 tm2 : SingleTapeTM Symbol}
    {w mid out : List Symbol}
    (h1 : tm1.Outputs w mid)
    (h2 : tm2.Outputs mid out) :
    (compComputer tm1 tm2).Outputs w out :=
  (comp_left_trace h1).trans (comp_right_trace h2)

/-- States of `pairSelfTM`. `start` reads the next input symbol; `fwd1/2/3` scan right to
the write position; `ret1/2/3` scan back left to the hole; `fin2` and `finL` write the
separator and walk left to halt. -/
inductive PairSelfState where
  /-- Reading the next input symbol, or the blank after the input once the copy is complete. -/
  | start
  /-- Carrying `c` right over the rest of the input to the gap. -/
  | fwd1 (c : Bool)
  /-- Carrying `c` right over the second cell of the gap. -/
  | fwd2 (c : Bool)
  /-- Carrying `c` right over the partial copy, to write `c` at its end. -/
  | fwd3 (c : Bool)
  /-- Moving left over the partial copy to the gap, to restore `c` at the hole. -/
  | ret1 (c : Bool)
  /-- Moving left over the first cell of the gap, to restore `c` at the hole. -/
  | ret2 (c : Bool)
  /-- Moving left over the rest of the input to the hole, to write `c` back there. -/
  | ret3 (c : Bool)
  /-- Writing `true` into the second cell of the gap. -/
  | fin2
  /-- Moving left to the start of the tape, then halting. -/
  | finL
  deriving DecidableEq, Fintype, Inhabited

/-- Single-tape TM computing `w ↦ encodePair w w = w ++ [true, true] ++ w`.

On each iteration the machine reads symbol `w[i]`, blanks the cell, scans right over the
remaining input and the two-blank gap to the end of the partial copy, writes `w[i]` there,
scans back to the hole, restores `w[i]`, and advances to position `i+1`.
When the head reaches a blank in state `start` the copy is complete; the machine writes
`true` into the two gap cells, walks left to the beginning, and halts. -/
def pairSelfTM : SingleTapeTM Bool := {
  State := PairSelfState
  q₀ := PairSelfState.start
  tr := fun st sym => match st with
    | .start => match sym with
      | some c => (⟨none, some .right⟩, some (.fwd1 c))
      | none   => (⟨some true, some .right⟩, some .fin2)
    | .fwd1 c => match sym with
        | some _ => (⟨sym, some .right⟩, some (.fwd1 c))
        | none   => (⟨none, some .right⟩, some (.fwd2 c))
    | .fwd2 c => (⟨sym, some .right⟩, some (.fwd3 c))
    | .fwd3 c => match sym with
        | some _ => (⟨sym, some .right⟩, some (.fwd3 c))
        | none   => (⟨some c, some .left⟩, some (.ret1 c))
    | .ret1 c => match sym with
        | some _ => (⟨sym, some .left⟩, some (.ret1 c))
        | none   => (⟨none, some .left⟩, some (.ret2 c))
    | .ret2 c => (⟨sym, some .left⟩, some (.ret3 c))
    | .ret3 c => match sym with
        | some _ => (⟨sym, some .left⟩, some (.ret3 c))
        | none   => (⟨some c, some .right⟩, some .start)
    | .fin2 => (⟨some true, some .left⟩, some .finL)
    | .finL => match sym with
        | some _ => (⟨sym, some .left⟩, some .finL)
        | none   => (⟨none, some .right⟩, none)
}

namespace PairSelf
open PairSelfState

/-- Builds a `StackTape` from a list of cells; trailing blanks are trimmed by `StackTape.cons`. -/
def ofList (l : List (Option Bool)) : StackTape Bool := l.foldr StackTape.cons StackTape.nil

/-- `ofList []` is the empty tape. -/
@[simp]
theorem ofList_nil : ofList [] = StackTape.nil := rfl

/-- `ofList (a :: l)` is `StackTape.cons a (ofList l)`. -/
@[simp]
theorem ofList_cons (a : Option Bool) (l : List (Option Bool)) :
    ofList (a :: l) = StackTape.cons a (ofList l) := rfl

/-- The head of `ofList l` equals the first element of `l`, defaulting to `none`. -/
theorem ofList_headD (l : List (Option Bool)) : (ofList l).head = l.headD none := by
  cases l with
  | nil => rfl
  | cons a l => exact StackTape.head_cons a (ofList l)

/-- The tail of `ofList l` equals `ofList l.tail`. -/
theorem ofList_tail (l : List (Option Bool)) : (ofList l).tail = ofList l.tail := by
  cases l with
  | nil => rfl
  | cons a l => exact StackTape.tail_cons a (ofList l)

/-- Appending a trailing `none` to `ofList l` is a no-op. -/
theorem ofList_append_none (l : List (Option Bool)) : ofList (l ++ [none]) = ofList l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, ofList_cons, ih, ofList_cons]

/-- `ofList` of a list of data cells is `StackTape.mapSome`. -/
theorem ofList_map_some (l : List Bool) : ofList (l.map some) = StackTape.mapSome l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ofList_cons, ih]; rfl

/-- A `pairSelfTM` configuration in list form: `left` are the cells to the left of the head
(nearest first), `right` are the cells from the head rightwards. -/
def cfgOf (q : PairSelfState) (left right : List (Option Bool)) : pairSelfTM.Cfg :=
  ⟨some q, ⟨right.headD none, ofList left, ofList right.tail⟩⟩

/-- If the transition of `pairSelfTM` on the head cell moves right, then `cfgOf q left right`
steps to the configuration with the head one cell to the right. -/
theorem step_right {q q' : PairSelfState} {wr : Option Bool} {left right : List (Option Bool)}
    (h : pairSelfTM.tr q (right.headD none) = (⟨wr, some Turing.Dir.right⟩, some q')) :
    pairSelfTM.TransitionRelation (cfgOf q left right) (cfgOf q' (wr :: left) right.tail) := by
  simp only [TransitionRelation, step, cfgOf, h, BiTape.write, BiTape.optionMove, BiTape.move,
    BiTape.moveRight, ofList_headD, ofList_tail, ofList_cons]
  rfl

/-- If the transition of `pairSelfTM` on the head cell moves left, then `cfgOf q left right`
steps to the configuration with the head one cell to the left. -/
theorem step_left {q q' : PairSelfState} {wr : Option Bool} {left right : List (Option Bool)}
    (h : pairSelfTM.tr q (right.headD none) = (⟨wr, some Turing.Dir.left⟩, some q')) :
    pairSelfTM.TransitionRelation (cfgOf q left right)
      (cfgOf q' left.tail (left.headD none :: wr :: right.tail)) := by
  simp only [TransitionRelation, step, cfgOf, h, BiTape.write, BiTape.optionMove, BiTape.move,
    BiTape.moveLeft, ofList_headD, ofList_tail, ofList_cons, List.headD_cons, List.tail_cons]
  rfl

/-- In state `start` on a data cell `c`, `pairSelfTM` blanks the cell and carries `c` right. -/
theorem step_start (c : Bool) (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf .start left (some c :: right))
      (cfgOf (.fwd1 c) (none :: left) right) :=
  step_right rfl

/-- In state `fwd1 c` on the first cell of the gap, `pairSelfTM` moves right in state
`fwd2 c`. -/
theorem step_fwd1_gap (c : Bool) (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf (.fwd1 c) left (none :: right))
      (cfgOf (.fwd2 c) (none :: left) right) :=
  step_right rfl

/-- In state `fwd2 c`, `pairSelfTM` moves right over any cell in state `fwd3 c`. -/
theorem step_fwd2 (c : Bool) (x : Option Bool) (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf (.fwd2 c) left (x :: right))
      (cfgOf (.fwd3 c) (x :: left) right) :=
  step_right rfl

/-- In state `fwd3 c` past the end of the tape, `pairSelfTM` writes `c` and turns left in
state `ret1 c`. -/
theorem step_fwd3_end (c : Bool) (x : Option Bool) (left : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf (.fwd3 c) (x :: left) [])
      (cfgOf (.ret1 c) left [x, some c]) :=
  step_left rfl

/-- In state `ret1 c` on the second cell of the gap, `pairSelfTM` moves left in state
`ret2 c`. -/
theorem step_ret1_gap (c : Bool) (x : Option Bool) (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf (.ret1 c) (x :: left) (none :: right))
      (cfgOf (.ret2 c) left (x :: none :: right)) :=
  step_left rfl

/-- In state `ret2 c`, `pairSelfTM` moves left over any cell in state `ret3 c`. -/
theorem step_ret2 (c : Bool) (x y : Option Bool) (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf (.ret2 c) (x :: left) (y :: right))
      (cfgOf (.ret3 c) left (x :: y :: right)) :=
  step_left rfl

/-- In state `ret3 c` on the hole, `pairSelfTM` restores `c` and moves right in state
`start`. -/
theorem step_ret3_hole (c : Bool) (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf (.ret3 c) left (none :: right))
      (cfgOf .start (some c :: left) right) := by
  cases c <;> exact step_right rfl

/-- In state `start` on the first cell of the gap, `pairSelfTM` writes `true` and moves right
in state `fin2`. -/
theorem step_start_gap (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf .start left (none :: right))
      (cfgOf .fin2 (some true :: left) right) :=
  step_right rfl

/-- In state `fin2`, `pairSelfTM` writes `true` and moves left in state `finL`. -/
theorem step_fin2 (x y : Option Bool) (left right : List (Option Bool)) :
    pairSelfTM.TransitionRelation (cfgOf .fin2 (x :: left) (y :: right))
      (cfgOf .finL left (x :: some true :: right)) :=
  step_left rfl

/-- In state `finL` on the blank before the output `l`, `pairSelfTM` halts with output `l`. -/
theorem step_finL_halt (l : List Bool) :
    pairSelfTM.TransitionRelation (cfgOf .finL [] (none :: l.map some))
      (SingleTapeTM.haltCfg pairSelfTM l) := by
  cases l with
  | nil => rfl
  | cons a l =>
    have htr : pairSelfTM.tr .finL none = (⟨none, some .right⟩, none) := rfl
    simp only [TransitionRelation, step, cfgOf, haltCfg, BiTape.mk₁, List.headD_cons, htr,
      BiTape.write, BiTape.optionMove, BiTape.move, BiTape.moveRight, ofList_headD, ofList_tail,
      List.map_cons, List.tail_cons, ofList_map_some]
    rfl

/-- If state `q` moves right over every data cell without changing it, then `pairSelfTM` scans
right over the block `pre`. -/
theorem scan_right {q : PairSelfState}
    (hq : ∀ b : Bool, pairSelfTM.tr q (some b) = (⟨some b, some Turing.Dir.right⟩, some q))
    (pre : List Bool) (left right : List (Option Bool)) :
    Relation.ReflTransGen pairSelfTM.TransitionRelation
      (cfgOf q left (pre.map some ++ right))
      (cfgOf q (pre.reverse.map some ++ left) right) := by
  induction pre generalizing left right with
  | nil => rfl
  | cons a pre ih =>
    simp only [List.reverse_cons, List.map_append, List.append_assoc]
    exact Relation.ReflTransGen.head (step_right (hq a)) (ih (some a :: left) right)

/-- If state `q` moves left over every data cell without changing it, then `pairSelfTM` scans
left over the block `pre` and stops one cell past it. -/
theorem scan_left {q : PairSelfState}
    (hq : ∀ b : Bool, pairSelfTM.tr q (some b) = (⟨some b, some Turing.Dir.left⟩, some q))
    (pre : List Bool) (a : Bool) (left right : List (Option Bool)) :
    Relation.ReflTransGen pairSelfTM.TransitionRelation
      (cfgOf q (pre.map some ++ left) (some a :: right))
      (cfgOf q left.tail (left.headD none :: pre.reverse.map some ++ some a :: right)) := by
  induction pre generalizing a left right with
  | nil => exact Relation.ReflTransGen.single (step_left (hq a))
  | cons b pre ih =>
    simp only [List.reverse_cons, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append]
    exact Relation.ReflTransGen.head (step_left (hq a)) (ih b left (some a :: right))

/-- The prefix `w[0..i-1]` in head-first (reversed) order, as the left cells at iteration `i`. -/
def startLeft (w : List Bool) (i : ℕ) : List (Option Bool) := (w.take i).reverse.map some

/-- The cells from the head rightwards at iteration `i`:
`w[i..]`, the two-blank gap, then the partial copy `w[0..i-1]`. -/
def startRight (w : List Bool) (i : ℕ) : List (Option Bool) :=
  (w.drop i).map some ++ [none, none] ++ (w.take i).map some

/-- From state `fwd3 c` at the end of the partial copy, `pairSelfTM` writes `c` there and scans
back left over the copy to the gap. -/
theorem run_deposit (c : Bool) (zr : List Bool) (rest : List (Option Bool)) :
    Relation.ReflTransGen pairSelfTM.TransitionRelation
      (cfgOf (.fwd3 c) (zr.map some ++ none :: rest) [])
      (cfgOf (.ret1 c) rest (none :: zr.reverse.map some ++ [some c])) := by
  cases zr with
  | nil => exact Relation.ReflTransGen.single (step_fwd3_end c none rest)
  | cons z zs =>
    simp only [List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_nil, List.nil_append]
    exact Relation.ReflTransGen.head (step_fwd3_end c (some z) _)
      (scan_left (fun _ => rfl) zs z (none :: rest) [some c])

/-- From state `ret2 c`, `pairSelfTM` scans back left over the remaining input to the hole,
restores `c`, and steps right to the start of the next iteration. -/
theorem run_restore (c : Bool) (br : List Bool) (LA M : List (Option Bool)) :
  Relation.ReflTransGen pairSelfTM.TransitionRelation
    (cfgOf (.ret2 c) (br.map some ++ none :: LA) (none :: none :: M))
    (cfgOf .start (some c :: LA) (br.reverse.map some ++ none :: none :: M)) := by
  cases br with
  | nil =>
    exact Relation.ReflTransGen.head (step_ret2 c none none LA _)
      (Relation.ReflTransGen.single (step_ret3_hole c LA _))
  | cons d br =>
    simp only [List.map_cons, List.cons_append, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_nil, List.nil_append]
    exact Relation.ReflTransGen.head (step_ret2 c (some d) none _ _) <|
      (scan_left (fun _ => rfl) br d (none :: LA) _).tail (step_ret3_hole c LA _)

/-- One iteration of `pairSelfTM`: from state `start` on the data cell `c`, followed by the rest
`u` of the input, the gap and the partial copy `d`, the machine appends `c` to the copy and
returns to state `start` on the first cell of `u`. -/
theorem run_iteration (c : Bool) (u d : List Bool) (left : List (Option Bool)) :
    Relation.ReflTransGen pairSelfTM.TransitionRelation
      (cfgOf .start left (some c :: (u.map some ++ none :: none :: d.map some)))
      (cfgOf .start (some c :: left) (u.map some ++ none :: none :: (d.map some ++ [some c]))) := by
  have hcopy := scan_right (q := .fwd3 c) (fun _ => rfl) d
    (none :: none :: (u.reverse.map some ++ none :: left)) []
  have hdeposit := run_deposit c d.reverse (none :: (u.reverse.map some ++ none :: left))
  have hrestore := run_restore c u.reverse left (d.map some ++ [some c])
  rw [List.append_nil] at hcopy
  rw [List.reverse_reverse] at hdeposit hrestore
  exact Relation.ReflTransGen.head (step_start c left _) <|
    (scan_right (fun _ => rfl) u (none :: left) _).trans <|
    Relation.ReflTransGen.head (step_fwd1_gap c _ _) <|
    Relation.ReflTransGen.head (step_fwd2 c none _ _) <|
    hcopy.trans <| hdeposit.trans <|
    Relation.ReflTransGen.head (step_ret1_gap c none _ _) hrestore

/-- `pairSelfTM` runs from the start of iteration `i` to the start of iteration `i+1`. -/
theorem macro_step (w : List Bool) (i : ℕ) (hi : i < w.length) :
    Relation.ReflTransGen pairSelfTM.TransitionRelation
      (cfgOf .start (startLeft w i) (startRight w i))
      (cfgOf .start (startLeft w (i+1)) (startRight w (i+1))) := by
  simp only [startLeft, startRight, List.drop_eq_getElem_cons hi,
    List.take_succ_eq_append_getElem hi, List.reverse_append, List.map_append, List.map_cons,
    List.reverse_singleton, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
  exact run_iteration w[i] _ _ _

/-- After `i` iterations the machine is at the start of iteration `i`. -/
theorem loop (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    Relation.ReflTransGen pairSelfTM.TransitionRelation
      (cfgOf .start (startLeft w 0) (startRight w 0))
      (cfgOf .start (startLeft w i) (startRight w i)) := by
  induction i with
  | zero => exact .refl
  | succ k ih => exact (ih (by omega)).trans (macro_step w k (by omega))

/-- The initial configuration equals `cfgOf .start (startLeft w 0) (startRight w 0)`. -/
theorem init_eq (w : List Bool) :
    SingleTapeTM.initCfg pairSelfTM w = cfgOf .start (startLeft w 0) (startRight w 0) := by
  cases w with
  | nil => rfl
  | cons a w =>
    simp only [initCfg, cfgOf, startLeft, startRight, BiTape.mk₁, List.take_zero, List.drop_zero,
      List.map_cons, List.map_nil, List.reverse_nil, List.append_nil, List.cons_append,
      List.headD_cons, List.tail_cons, ofList_nil, StackTape.empty_eq_nil]
    rw [← ofList_map_some, ← ofList_append_none, ← ofList_append_none, List.append_assoc]
    rfl

/-- From the end of copying, `pairSelfTM` writes the separator and walks left to the halting
configuration with output `encodePair w w`. -/
theorem finalize (w : List Bool) :
    Relation.ReflTransGen pairSelfTM.TransitionRelation
      (cfgOf .start (startLeft w w.length) (startRight w w.length))
      (SingleTapeTM.haltCfg pairSelfTM (encodePair w w)) := by
  have hscan := scan_left (q := .finL) (fun _ => rfl) w.reverse true [] (some true :: w.map some)
  have hhalt := step_finL_halt (encodePair w w)
  rw [List.append_nil, List.reverse_reverse] at hscan
  rw [show (encodePair w w).map some = w.map some ++ some true :: some true :: w.map some by
    simp [encodePair]] at hhalt
  simp only [startLeft, startRight, List.take_length, List.drop_length, List.map_nil,
    List.nil_append, List.cons_append]
  exact Relation.ReflTransGen.head (step_start_gap _ _) <|
    Relation.ReflTransGen.head (step_fin2 _ _ _ _) <| hscan.tail hhalt
end PairSelf

/-- `pairSelfTM` outputs `encodePair w w` on input `w`. -/
theorem pairSelfTM_outputs (w : List Bool) : pairSelfTM.Outputs w (encodePair w w) := by
  have := (PairSelf.loop w w.length (le_refl _)).trans (PairSelf.finalize w)
  rwa [← PairSelf.init_eq w] at this

/-- `pairSelfTM` halts on every input. -/
theorem pairSelfTM_halts (w : List Bool) : Halts pairSelfTM w :=
  ⟨_, pairSelfTM_outputs w⟩

/-- The transition relation of `pairSelfTM` is deterministic. -/
theorem pairSelfTM_det {a b c : pairSelfTM.Cfg}
    (hab : pairSelfTM.TransitionRelation a b) (hac : pairSelfTM.TransitionRelation a c) :
    b = c :=
  transitionRelation_deterministic hab hac

/-- Any two halting configurations reachable from the same starting configuration are equal. -/
theorem pairSelfTM_reflTransGen_out_unique {a b c : pairSelfTM.Cfg}
    (hb : b.state = none) (hc : c.state = none)
    (hab : Relation.ReflTransGen pairSelfTM.TransitionRelation a b)
    (hac : Relation.ReflTransGen pairSelfTM.TransitionRelation a c) :
    b = c := by
  obtain ⟨_, bt⟩ := b
  obtain ⟨_, ct⟩ := c
  subst hb hc
  rcases reflTransGen_diamond (r := pairSelfTM.TransitionRelation) pairSelfTM_det hab hac with h | h
  · exact (eq_of_reflTransGen_halted h).symm
  · exact eq_of_reflTransGen_halted h

/-- `pairSelfTM` halts on every input, and its unique output on `w` is `encodePair w w`. -/
theorem pairSelfTM_correct (w : List Bool) :
    Halts pairSelfTM w ∧ ∀ out, pairSelfTM.Outputs w out ↔ out = encodePair w w :=
  ⟨pairSelfTM_halts w, fun _ =>
    ⟨fun h => outputs_unique h (pairSelfTM_outputs w), fun h => h ▸ pairSelfTM_outputs w⟩⟩

end DiagonaLean.Machines.Halt.Compositions
