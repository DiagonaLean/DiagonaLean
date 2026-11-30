/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import DiagonaLean

/-! # Evaluation of the reductions from halting

Run by `lake test`, or alone by `lake env lean test/EvalHaltTest.lean`. Each `#guard` runs a
compiled reduction from the halting problem on a small machine and checks a property of its output.
The machines are `haltTM`, which halts at once, `loopTM`, which never halts, and the canonical
machines `haltCanon` and `loopCanon`, with one state, that do the same.

* MPCP (`haltToMpcpNorm`, `canonInst`): for the halting machines, a list of tiles that solves the
  instance; for `loopCanon`, no transition tile writes the halt marker.
* String rewriting (`haltToSemiThue`, `canonToEmpty`): for the halting machines, a sequence of
  rewriting steps from the start string to the empty string; for the looping machines, an invariant
  that rules out such a sequence.
* Grammar membership (`haltToGrammarMem`, `canonGCode`, `ofSRS`): a derivation of the empty word,
  or the same invariant.
* Rabin's game (`haltToRabin`, a program of standard primitive recursive codes): a winning
  strategy of Player I, checked on its first moves, and the zero payoff of the looping machine.
* Rice's problem (`Rice.Reduction.reduction`): the data the program waits on, which halts in the
  simulation for `haltTM` only. The program itself is too large to build.
* UTM halting: the string a universal machine receives, worked out by hand.
* Team games (`haltToTeamReach`, `haltToTeamSafety`): their game for `haltTM` lists an edge
  for every position and pair of actions, too many to build in the interpreter, so the tests run
  the functions it is built from on the normalised machine. The computable reduction
  `listToTeamGame` is run on two list machines with one state, `tHalt`, which halts at once, and
  `tLoop`, which never halts: the tests follow edges of the coded game (`codedStep`).
-/

namespace DiagonaLean.Test.EvalHalt

open Cslib.Turing DiagonaLean.Halt DiagonaLean.Halt.Encoding DiagonaLean.Halt.Helpers
  DiagonaLean.Foundations.Computability DiagonaLean.Foundations.Computability.ListMachine
  DiagonaLean.Foundations.Computability.Normalize DiagonaLean.Foundations.Rewriting
  DiagonaLean.PCP DiagonaLean.MPCP.Reduction DiagonaLean.SemiThue.Reduction
  DiagonaLean.GrammarMem DiagonaLean.GrammarMem.Reduction DiagonaLean.TeamGame
  DiagonaLean.TeamGame.Reduction

/-! ### Machines and checkers -/

/-- `haltEnc` is `haltTM`, which halts at once on every input, with its encoding of states. -/
def haltEnc : EncodableTM Bool := ⟨haltTM, inferInstance⟩

/-- `loopEnc` is `loopTM`, which halts on no input, with its encoding of states. -/
def loopEnc : EncodableTM Bool := ⟨loopTM, inferInstance⟩

/-- `haltCanon` is the canonical machine with one state whose three rows are `0`: it halts at
once. -/
def haltCanon : CanonTM := ⟨(1, 0, [0, 0, 0]), rfl⟩

/-- `loopCanon` is the canonical machine with one state that rewrites the symbol it reads, stays,
and goes back to state `0`: it halts on no input. -/
def loopCanon : CanonTM :=
  ⟨(1, 0, [mkRow 0 0 1, mkRow 1 0 1, mkRow 2 0 1]), by simp [canonValid, rowValid]⟩

/-- `applyRuleAt R u (i, k)` rewrites `u` by rule number `i` of `R` at position `k`, or fails when
the left side of the rule does not occur in `u` at `k`. -/
def applyRuleAt {α : Type} [DecidableEq α] (R : SRS α) (u : List α) (s : ℕ × ℕ) :
    Option (List α) :=
  match R[s.1]? with
  | none => none
  | some r =>
    if (u.drop s.2).take r.lhs.length == r.lhs then
      some (u.take s.2 ++ r.rhs ++ u.drop (s.2 + r.lhs.length))
    else none

/-- `derivesBy R u steps` applies the steps `(i, k)` of `steps` to `u` in order, by
`applyRuleAt`. -/
def derivesBy {α : Type} [DecidableEq α] (R : SRS α) (u : List α) (steps : List (ℕ × ℕ)) :
    Option (List α) :=
  steps.foldlM (applyRuleAt R) u

/-- `noShrinkWithout R a` holds when every rule of `R` either has `a` on its left side, or has no
`a` on its right side and a right side at least as long as its left side. Then a word without `a`
rewrites only to words without `a` that are at least as long, so a non-empty word without `a`
never rewrites to the empty word. -/
def noShrinkWithout {α : Type} [DecidableEq α] (R : SRS α) (a : α) : Bool :=
  R.all fun r => r.lhs.contains a || (!r.rhs.contains a && r.lhs.length ≤ r.rhs.length)

/-- `isMpcpSolution x idx` holds when the tiles at the indices `idx` of `x.1 :: x.2` form a stack
`A` with `x.1.top ++ τ1 A = x.1.bot ++ τ2 A`: a solution of the MPCP instance `x`. -/
def isMpcpSolution {α : Type} [DecidableEq α] (x : Tile α × Stack α) (idx : List ℕ) : Bool :=
  let A := idx.filterMap fun i => (x.1 :: x.2)[i]?
  A.length == idx.length && x.1.top ++ τ1 A == x.1.bot ++ τ2 A

/-! ### MPCP -/

/-- `mpcpHaltSolution` lists the indices of a solution of the MPCP instance of `haltTM` on the
empty input, found by search. -/
def mpcpHaltSolution : List ℕ := [23, 4, 11, 6, 4, 625, 6, 628, 6, 632]

#guard isMpcpSolution (haltToMpcpNorm (haltEnc, [])) mpcpHaltSolution

/-- `mpcpCanonSolution` lists the indices of a solution of the MPCP instance of `haltCanon` on the
empty input, found by search. -/
def mpcpCanonSolution : List ℕ := [14, 4, 17, 6, 4, 289, 6, 292, 6, 296]

#guard isMpcpSolution (canonInst (haltCanon, [])) mpcpCanonSolution

-- The start tile has top `#`, and the stack has the separator tile and the final tile.
#guard (canonInst (haltCanon, [])).1.top == [#]
#guard (canonInst (haltCanon, [])).2.contains ⟨[#], [#]⟩
#guard (canonInst (haltCanon, [])).2.contains ⟨[h⊥, #, #], [#]⟩

-- A transition tile writes the halt marker for `haltCanon`, and none does for `loopCanon`.
#guard (transN haltCanon.table).any fun t => t.bot.contains h⊥
#guard (transN loopCanon.table).all fun t => !t.bot.contains h⊥

/-! ### String rewriting -/

-- The halting machines: a sequence of rewriting steps to the empty string, found by search.
#guard derivesBy (haltToSemiThue (haltEnc, [])).1 (haltToSemiThue (haltEnc, [])).2.1
  [(16, 1), (4, 2), (618, 2), (621, 1), (625, 0)] == some []
#guard derivesBy (canonToEmpty (haltCanon, [])).1 (canonToEmpty (haltCanon, [])).2
  [(7, 1), (10, 2), (282, 2), (285, 1), (289, 0)] == some []

-- The final rule erases `# h⊥ #`, and the start string of `haltCanon` starts in state `0`.
#guard (canonToEmpty (haltCanon, [])).1.contains ⟨[#, h⊥, #], []⟩
#guard (canonToEmpty (haltCanon, [])).2.take 2 == [#, ↟ₛ(Nat.pair 0 0)]

-- The looping machines: the start string has no halt marker and no rule creates one or shrinks
-- a word without one, so the start string never rewrites to the empty string.
#guard noShrinkWithout (haltToSemiThue (loopEnc, [])).1 h⊥ &&
  !(haltToSemiThue (loopEnc, [])).2.1.contains h⊥ && !(haltToSemiThue (loopEnc, [])).2.1.isEmpty
#guard noShrinkWithout (canonToEmpty (loopCanon, [])).1 h⊥ &&
  !(canonToEmpty (loopCanon, [])).2.contains h⊥ && !(canonToEmpty (loopCanon, [])).2.isEmpty

/-! ### Grammar membership -/

-- `ofSRS` on one rule: the start rule `[0] → u`, then the rule over the nonterminals `gSym`.
#guard ofSRS (T := Bool) [⟨[#], []⟩] [#, #] ==
  (0, [⟨[.inr 0], [gSym #, gSym #]⟩, ⟨[gSym #], []⟩])
#guard derivesBy (ofSRS (T := Bool) [⟨[#], []⟩] [#, #]).2 [.inr 0] [(0, 0), (1, 0), (1, 0)] ==
  some []

-- The halting machines: the start rule, then the rewriting steps above, shifted by one rule.
#guard derivesBy (haltToGrammarMem (T := Bool) (haltEnc, [])).1.2 [.inr 0]
  [(0, 0), (17, 1), (5, 2), (619, 2), (622, 1), (626, 0)] == some []
#guard derivesBy (canonGCode (T := Bool) (haltCanon, [])).2 [.inr 0]
  [(0, 0), (8, 1), (11, 2), (283, 2), (286, 1), (290, 0)] == some []

-- The looping machines: the same invariant, for the nonterminal of the halt marker.
#guard noShrinkWithout (haltToGrammarMem (T := Bool) (loopEnc, [])).1.2 (gSym h⊥)
#guard noShrinkWithout (canonGCode (T := Bool) (loopCanon, [])).2 (gSym h⊥)

/-! ### Rabin's game -/

-- The payoff program is built from the primitive recursive schemes alone (`boundedCode`); its
-- evaluation iterates the coded machine step by primitive recursion. `haltTM` halts within one
-- step, so Player I wins by opening with `1` and answering `j` with `1 + j`: the payoff of
-- `1 + j` is `1 + j`. Checked for the first replies.
#guard (List.range 50).all fun j =>
  (Rabin.Reduction.haltToRabin (haltEnc, [])).eval (1 + j) == 1 + j

-- The payoff of the looping machine is zero, so Player II wins by replying `1`.
#guard (List.range 50).all fun k => (Rabin.Reduction.haltToRabin (loopEnc, [])).eval k == 0

/-! ### Rice's problem -/

-- `Rice.Reduction.reduction w cT p` is `cT` composed with the waiter `w` curried at the code `n`
-- of `dataOf p`. `Code.curry` builds `Code.const n`, a term with `n` nodes, and `n` is about
-- `2 ^ 85` already for `haltTM`, so the tests check the data that the program waits on: its code
-- decodes back to it, and its simulation halts for `haltTM` and not for `loopTM`.
#guard Denumerable.ofNat (List (ℕ × ℕ) × SC) (Encodable.encode (dataOf (haltEnc, []))) ==
  dataOf (haltEnc, [])
#guard decide (Test (dataOf (haltEnc, [])) 1) && !decide (Test (dataOf (haltEnc, [])) 0)
#guard (List.range 50).all fun k => !decide (Test (dataOf (loopEnc, [])) k)

/-! ### UTM halting -/

/-- `haltTrBits i` is the code of the transition of `haltTM` on the symbol of index `i`: state `1`,
symbol `i`, halt, write symbol `i`, no move (index `3`). -/
def haltTrBits (i : ℕ) : List Bool :=
  encodeNat 1 ++ [true] ++ encodeNat i ++ [true, true] ++ encodeNat i ++ [true] ++ encodeNat 3

-- No reduction function is built for UTM halting: a universal machine receives
-- `encodePair (encodeBoolTM M) w`. For `haltTM` on `[true]`: start state `1`, three transitions
-- (on blank, `false`, `true`), then the input.
#guard encodePair (encodeBoolTM haltEnc) [true] ==
  encodeNat 1 ++ [true, true, true] ++ encodeNat 3 ++ [true, true, true, true] ++
    haltTrBits 3 ++ [true, true] ++ haltTrBits 1 ++ [true, true] ++ haltTrBits 2 ++
    [true, true] ++ [true]

/-! ### Team games

`haltToTeamGame` does not finish within 100 seconds on `haltTM`, so the functions below run
`teamSuccs`, the successor function that `haltToTeamGame` passes to `codeGame`, on the machine
`teamMachine` and the cells `teamCells` it is built from. -/

/-- In the reachability game of `p`, the Init check reaches `ok` when player 1 outputs the cells
of the initial row and then `fin`. -/
def initCheckRun (p : EncodableTM Bool × List Bool) : Bool :=
  letI := (normEnc p.1).stateEncodable
  letI : DecidableEq (normEnc p.1).State := Encodable.decidableEqOfEncodable _
  let moves := (teamCells p).map Move.out ++ [Move.fin]
  moves.foldl (fun pos a => (teamSuccs .reach p pos .idle a).headD .err) (Pos.init 0 true) ==
    Pos.ok

/-- In the game of `p`, Nature's moves from the start are the five checks, and in the
reachability variant player 0's `stop` while waiting starts the Eq check in stop mode. -/
def startMovesOk (p : EncodableTM Bool × List Bool) : Bool :=
  letI := (normEnc p.1).stateEncodable
  letI : DecidableEq (normEnc p.1).State := Encodable.decidableEqOfEncodable _
  teamSuccs .reach p .start .idle .idle ==
      [.wait false, .wait true, .init 0 true, .eq true false false, .succ₀] &&
    teamSuccs .reach p (.wait false) .stop .idle == [.eq true true false]

/-- The normalised machine of `p` has a halting head cell, and in the safety variant outputting it
leads to the bad position `hlt`. -/
def safetyHaltEdge (p : EncodableTM Bool × List Bool) : Bool :=
  letI := (normEnc p.1).stateEncodable
  letI := (normEnc p.1).stateFintype
  letI : DecidableEq (normEnc p.1).State := Encodable.decidableEqOfEncodable _
  let tm := teamMachine p
  match (allCells (enumAll tm.State) (enumAll (Option Sym2))).find? (isHaltCellB (tmAct tm)) with
  | some x => teamSuccs .safety p .start (.out x) .idle == [.hlt]
  | none => false

/-- The normalised machine of `p` has a halting head cell. -/
def hasHaltCell (p : EncodableTM Bool × List Bool) : Bool :=
  letI := (normEnc p.1).stateEncodable
  letI := (normEnc p.1).stateFintype
  letI : DecidableEq (normEnc p.1).State := Encodable.decidableEqOfEncodable _
  let tm := teamMachine p
  (allCells (enumAll tm.State) (enumAll (Option Sym2))).any (isHaltCellB (tmAct tm))

example (var : Variant) (p : EncodableTM Bool × List Bool) :
    haltToTeamGame var p =
      letI := (normEnc p.1).stateEncodable
      letI := (normEnc p.1).stateFintype
      (codeGame Encodable.encode Encodable.encode .start (teamSuccs var p) observe
        (allPos (enumAll (teamMachine p).State) (enumAll (Option Sym2)) (teamCells p).length)
        (allMoves (enumAll (teamMachine p).State) (enumAll (Option Sym2))) (goalOf var), 0) :=
  rfl

#guard goalOf (Q := ℕ) (Γ := ℕ) .reach == [.ok]
#guard goalOf (Q := ℕ) (Γ := ℕ) .safety == [.err, .hlt]
#guard initCheckRun (haltEnc, [true, false])
#guard startMovesOk (haltEnc, [])
#guard safetyHaltEdge (haltEnc, [])

-- The normalised machine of `loopTM` has no halting head cell, so no move leads to `hlt` in its
-- safety game, and no Eq check in stop mode passes in its reachability game.
#guard !hasHaltCell (loopEnc, [])

/-- `tHalt` has no rules, so its machine halts at once. -/
def tHalt : ListHalt.Program (Option Sym2) := []

/-- `tLoop` stays in state `0` on the blank forever. -/
def tLoop : ListHalt.Program (Option Sym2) := [((0, none), (.stay, 0, none))]

/-- The position of the coded game `G` after the actions `a₀` and `a₁` at `x`, along the first
listed edge, if there is one. -/
def codedStep (G : TeamGame.Game ℕ) (x a₀ a₁ : ℕ) : Option ℕ :=
  (G.edges.find? fun e => e.1 == x && e.2.1 == a₀ && e.2.2.1 == a₁).map (·.2.2.2)

/-- In the coded reachability game of `(p, q, tape)`, the Init check reaches `ok` when player 1
outputs the initial row and then `fin`. -/
def initCheckCoded (p : ListHalt.Program (Option Sym2)) (q : ℕ) (tape : List (Option Sym2)) :
    Bool :=
  let G := (listToTeamGame .reach (p, q, tape)).1
  let moves := (initRow q tape).map Move.out ++ [Move.fin]
  moves.foldl (fun x a => x.bind fun x => codedStep G x (moveCode .idle) (moveCode a))
      (some (posCode (.init 0 true))) == some (posCode .ok)

/-- In the coded safety game of `(p, 0, [])`, player 0's output of the head in state `0` on the
blank at the start leads to `hlt` iff that head halts. -/
def startHaltCoded (p : ListHalt.Program (Option Sym2)) : Bool :=
  codedStep (listToTeamGame .safety (p, 0, [])).1 (posCode .start) (moveCode (.out (.head 0 none)))
    (moveCode .idle) == some (posCode .hlt)

#guard initCheckCoded tHalt 0 []
#guard initCheckCoded tLoop 0 [none]
#guard startHaltCoded tHalt
#guard !startHaltCoded tLoop
#guard (listToTeamGame .reach (tHalt, 0, [])).1.goal == [posCode .ok]
#guard (listToTeamGame .safety (tLoop, 0, [])).1.goal == [posCode .err, posCode .hlt]

end DiagonaLean.Test.EvalHalt
