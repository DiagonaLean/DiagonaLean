/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.TeamGame.Coding
public import DiagonaLean.Games.TeamGame.Finite
public import DiagonaLean.Foundations.Computability.ListHalt
public import DiagonaLean.Foundations.Computability.DerivePrimcodable
public import DiagonaLean.Foundations.Computability.DerivePrimrec
public import DiagonaLean.Foundations.Computability.PrimrecRec

@[expose] public section

/-! # The game of a list machine given by a table is primitive recursive

Cells, actions, positions, variants and games are `Primcodable` (`derive_primcodable`). The
successors of a position (`succs`) take the transition function of a list machine, which is not
data. For a machine given by a table (`ListHalt.Program`), `succsP` computes them from the rules,
through versions of the local rule and the checks that read the rules (`localRuleP`, `chkP`) and
match on one argument at a time, as `primrec_rec` needs. They agree with the definitions on the
transition function of the table (`localRuleP_eq`, `chkP_eq`, `succsP_eq`), and they are primitive
recursive (`localRuleP_prim`, `chkP_prim`, `succsP_prim`), as are the observations and the lists
of positions and actions (`observe_prim`, `allPos_prim`, `allMoves_prim`).

## Main statements

* `succsP_eq`: `succsP` is `succs` on the transition function of the table.
* `succsP_prim`: `succsP` is primitive recursive.
-/

derive_primcodable DiagonaLean.Games.TeamGame.Cell
derive_primcodable DiagonaLean.Games.TeamGame.Move
derive_primcodable DiagonaLean.Games.TeamGame.Pos
derive_primcodable DiagonaLean.Games.TeamGame.Variant
derive_primcodable DiagonaLean.Games.TeamGame.Edge
derive_primcodable DiagonaLean.Games.TeamGame.Observation
derive_primcodable DiagonaLean.Games.TeamGame.Game

namespace DiagonaLean.Games.TeamGame

open DiagonaLean.Foundations.Computability DiagonaLean.Foundations.Computability.ListMachine

variable {Γ : Type} [DecidableEq Γ]

/-- The cell after a head in state `q` on `c` under the program `p`: the rule of `q` and `c`
read as in `afterHead`. -/
def afterHeadP (p : ListHalt.Program Γ) (q : ℕ) (c : Γ) : Cell ℕ Γ :=
  (ListHalt.rule? p q c).elim (.head q c) fun r =>
    if r.move = .stay then .head r.next r.write else .plain r.write

/-- The state that a head on `x` enters under the program `p` when its rule moves it in the
direction `d`, if it does. -/
def movesToP (p : ListHalt.Program Γ) (d : ListHalt.Move) : Cell ℕ Γ → Option ℕ
  | .plain _ => none
  | .head q c => (ListHalt.rule? p q c).bind fun r => if r.move = d then some r.next else none

/-- The local rule under the program `p`, with the middle cell last: `localRule`. -/
def localRuleP (p : ListHalt.Program Γ) (l : Option (Cell ℕ Γ)) (x : Cell ℕ Γ) :
    Cell ℕ Γ → Cell ℕ Γ
  | .head q c => afterHeadP p q c
  | .plain d => ((l.bind (movesToP p .right)).elim
      ((movesToP p .left x).elim (.plain d) fun q' => .head q' d)) fun q' => .head q' d

/-- A cell is a halting head under the program `p`: `isHaltCellB`. -/
def haltCellP (p : ListHalt.Program Γ) : Cell ℕ Γ → Bool
  | .plain _ => false
  | .head q c => !(ListHalt.rule? p q c).isSome

/-- A move outputs a halting head under the program `p`: `haltMove`. -/
def haltMoveP (p : ListHalt.Program Γ) : Move ℕ Γ → Bool
  | .out x => haltCellP p x
  | .fin => false
  | .stop => false
  | .idle => false


/-- The Eq check after player 0 outputs `x`, by the move of player 1. -/
def eqOutP (p : ListHalt.Program Γ) (s seen : Bool) (x : Cell ℕ Γ) : Move ℕ Γ → Pos ℕ Γ
  | .out y => if x = y then .eq false s (seen || haltCellP p x) else .err
  | .fin => .err
  | .stop => .err
  | .idle => .err

/-- The Eq check after player 0 ends its output, by the move of player 1. -/
def eqFinP (s seen : Bool) : Move ℕ Γ → Pos ℕ Γ
  | .out _ => .err
  | .fin => if s && !seen then .err else .ok
  | .stop => .err
  | .idle => .err

/-- The Eq check, by the move `a₁` of player 1 and then the move of player 0. -/
def eqStepP (p : ListHalt.Program Γ) (s seen : Bool) (a₁ : Move ℕ Γ) : Move ℕ Γ → Pos ℕ Γ
  | .out x => eqOutP p s seen x a₁
  | .fin => eqFinP s seen a₁
  | .stop => .err
  | .idle => .err

/-- The Succ check at player 0's trigger round, by the move of player 0. -/
def succ0P (bl : Γ) : Move ℕ Γ → Pos ℕ Γ
  | .out x => .succ true none x 0
  | .fin => .succ true none (.plain bl) 1
  | .stop => .err
  | .idle => .err

/-- The Succ check with player 0's cells `l` and `m` and next cell `x`, by the move of player 1:
its output must be the local rule at `m`, and the counter becomes `c`. -/
def succNextP (p : ListHalt.Program Γ) (l : Option (Cell ℕ Γ)) (m x : Cell ℕ Γ) (c : ℕ) :
    Move ℕ Γ → Pos ℕ Γ
  | .out y => if y = localRuleP p l x m then .succ false (some m) x c else .err
  | .fin => .err
  | .stop => .err
  | .idle => .err

/-- The Succ check before player 0's `fin`, by the move `a₁` of player 1 and then the move of
player 0. -/
def succZeroP (p : ListHalt.Program Γ) (bl : Γ) (l : Option (Cell ℕ Γ)) (m : Cell ℕ Γ)
    (a₁ : Move ℕ Γ) : Move ℕ Γ → Pos ℕ Γ
  | .out x => succNextP p l m x 0 a₁
  | .fin => succNextP p l m (.plain bl) 1 a₁
  | .stop => .err
  | .idle => .err

/-- A check that waits for player 1's `fin`. -/
def finOkP : Move ℕ Γ → Pos ℕ Γ
  | .out _ => .err
  | .fin => .ok
  | .stop => .err
  | .idle => .err

/-- The Succ check with player 0's cells `l` and `m` and counter `c`, by the moves of the two
players. -/
def succStepP (p : ListHalt.Program Γ) (bl : Γ) (l : Option (Cell ℕ Γ)) (m : Cell ℕ Γ) (c : ℕ)
    (a₀ a₁ : Move ℕ Γ) : Pos ℕ Γ :=
  if c = 0 then succZeroP p bl l m a₁ a₀
  else if c = 1 then succNextP p l m (.plain bl) 2 a₁
  else if c = 2 then finOkP a₁
  else .err

/-- The step of a checking position under the program `p`, with the position last: `chk`. -/
def chkP (p : ListHalt.Program Γ) (bl : Γ) (c₀ : List (Cell ℕ Γ)) (a₀ a₁ : Move ℕ Γ) :
    Pos ℕ Γ → Pos ℕ Γ
  | .start => .err
  | .wait _ => .err
  | .init i _ =>
    if i < c₀.length then (if a₁ = .out (c₀.getD i (.plain bl)) then .init (i + 1) false else .err)
    else (if a₁ = .fin then .ok else .err)
  | .eq _ s seen => eqStepP p s seen a₁ a₀
  | .succ₀ => succ0P bl a₀
  | .succ _ l m c => succStepP p bl l m c a₀ a₁
  | .ok => .ok
  | .err => .err
  | .hlt => .err

/-- The successors of a position under the program `p`: `succs`. -/
def succsP (p : ListHalt.Program Γ) (bl : Γ) (c₀ : List (Cell ℕ Γ)) (var : Variant)
    (q : Pos ℕ Γ) (a₀ a₁ : Move ℕ Γ) : List (Pos ℕ Γ) :=
  if isSink q then [q]
  else if var = .safety && (haltMoveP p a₀ || haltMoveP p a₁) then [.hlt]
  else if isWaiting q then
    (if var = .reach && a₀ = .stop && !(q == .start) then [.eq true true false] else natureMoves q)
  else [chkP p bl c₀ a₀ a₁ q]

/-- `isSink`, with one case per constructor. -/
def isSinkP : Pos ℕ Γ → Bool
  | .start => false
  | .wait _ => false
  | .init _ _ => false
  | .eq _ _ _ => false
  | .succ₀ => false
  | .succ _ _ _ _ => false
  | .ok => true
  | .err => true
  | .hlt => true

/-- `isWaiting`, with one case per constructor. -/
def isWaitingP : Pos ℕ Γ → Bool
  | .start => true
  | .wait _ => true
  | .init _ _ => false
  | .eq _ _ _ => false
  | .succ₀ => false
  | .succ _ _ _ _ => false
  | .ok => false
  | .err => false
  | .hlt => false

/-- `natureMoves`, with one case per constructor. -/
def natureMovesP : Pos ℕ Γ → List (Pos ℕ Γ)
  | .start => [.wait false, .wait true, .init 0 true, .eq true false false, .succ₀]
  | .wait b => if b then [.wait true, .succ₀] else [.wait false, .eq true false false]
  | .init _ _ => []
  | .eq _ _ _ => []
  | .succ₀ => []
  | .succ _ _ _ _ => []
  | .ok => []
  | .err => []
  | .hlt => []

/-- `observe`, with one case per constructor. -/
def observeP : Pos ℕ Γ → Bool × Bool
  | .start => (false, false)
  | .wait _ => (false, false)
  | .init _ b => (false, b)
  | .eq b _ _ => (b, b)
  | .succ₀ => (true, false)
  | .succ b _ _ _ => (false, b)
  | .ok => (false, false)
  | .err => (false, false)
  | .hlt => (false, false)

/-! ### Agreement with the definitions on transitions -/

/-- `afterHeadP` is `afterHead` under the transition of the program. -/
theorem afterHeadP_eq (p : ListHalt.Program Γ) (q : ℕ) (c : Γ) :
    afterHeadP p q c = afterHead q c (ListHalt.act p q c) := by
  unfold afterHeadP ListHalt.act
  cases ListHalt.rule? p q c with
  | none => rfl
  | some r =>
    obtain ⟨m, q', b⟩ := r
    cases m <;> simp [ListHalt.toAct, afterHead]

/-- `movesToP p .right` is the move to the right under the transition of the program. -/
theorem bind_movesToP_eq (p : ListHalt.Program Γ) (l : Option (Cell ℕ Γ)) :
    l.bind (movesToP p .right) = fromLeft (ListHalt.act p) l := by
  rcases l with _ | _ | ⟨q, c⟩
  · rfl
  · rfl
  · simp only [Option.bind_some, movesToP, fromLeft, ListHalt.act]
    cases ListHalt.rule? p q c with
    | none => rfl
    | some r =>
      obtain ⟨m, q', b⟩ := r
      cases m <;> simp [ListHalt.toAct]

/-- `movesToP p .left` is the move to the left under the transition of the program. -/
theorem movesToP_left_eq (p : ListHalt.Program Γ) (x : Cell ℕ Γ) :
    movesToP p .left x = fromRight (ListHalt.act p) x := by
  rcases x with _ | ⟨q, c⟩
  · rfl
  · simp only [movesToP, fromRight, ListHalt.act]
    cases ListHalt.rule? p q c with
    | none => rfl
    | some r =>
      obtain ⟨m, q', b⟩ := r
      cases m <;> simp [ListHalt.toAct]

/-- `localRuleP` is the local rule under the transition of the program. -/
theorem localRuleP_eq (p : ListHalt.Program Γ) (l : Option (Cell ℕ Γ)) (m x : Cell ℕ Γ) :
    localRuleP p l x m = localRule (ListHalt.act p) l m x := by
  rcases m with d | ⟨q, c⟩
  · simp only [localRuleP, localRule, bind_movesToP_eq, movesToP_left_eq]
    cases fromLeft (ListHalt.act p) l <;> cases fromRight (ListHalt.act p) x <;> rfl
  · exact afterHeadP_eq p q c

/-- `haltCellP` is `isHaltCellB` under the transition of the program. -/
theorem haltCellP_eq (p : ListHalt.Program Γ) (x : Cell ℕ Γ) :
    haltCellP p x = isHaltCellB (ListHalt.act p) x := by
  rcases x with _ | ⟨q, c⟩
  · rfl
  · simp only [haltCellP, isHaltCellB, ListHalt.act]
    cases ListHalt.rule? p q c with
    | none => rfl
    | some r =>
      obtain ⟨m, q', b⟩ := r
      cases m <;> simp [ListHalt.toAct]

/-- `haltMoveP` is `haltMove` under the transition of the program. -/
theorem haltMoveP_eq (p : ListHalt.Program Γ) (a : Move ℕ Γ) :
    haltMoveP p a = haltMove (ListHalt.act p) a := by
  cases a <;> simp [haltMoveP, haltMove, haltCellP_eq]

/-- `chkP` is `chk` under the transition of the program. -/
theorem chkP_eq (p : ListHalt.Program Γ) (bl : Γ) (c₀ : List (Cell ℕ Γ)) (q : Pos ℕ Γ)
    (a₀ a₁ : Move ℕ Γ) : chkP p bl c₀ a₀ a₁ q = chk (ListHalt.act p) bl c₀ q a₀ a₁ := by
  rcases q with _ | _ | ⟨i, _⟩ | ⟨_, s, seen⟩ | _ | ⟨_, l, m, _ | _ | _ | c⟩ | _ | _ | _
  · rfl
  · rfl
  · by_cases h : i < c₀.length
    · simp [chkP, chk, h]
    · simp [chkP, chk, h]
  all_goals rcases a₀ with x | _ | _ | _ <;> rcases a₁ with y | _ | _ | _ <;>
    simp [chkP, chk, eqStepP, eqOutP, eqFinP, succ0P, succStepP, succZeroP, succNextP, finOkP,
      haltCellP_eq, localRuleP_eq]

/-- `succsP` is `succs` under the transition of the program. -/
theorem succsP_eq (p : ListHalt.Program Γ) (bl : Γ) (c₀ : List (Cell ℕ Γ)) (var : Variant) :
    succsP p bl c₀ var = succs (ListHalt.act p) bl c₀ var := by
  funext q a₀ a₁
  simp only [succsP, succs, haltMoveP_eq, chkP_eq, bne]

/-! ### Primitive recursion -/

variable [Primcodable Γ]

/-- The default cell is the blank symbol without the head. -/
instance [Inhabited Γ] : Inhabited (Cell ℕ Γ) := ⟨.plain default⟩

/-- `afterHeadP` is primitive recursive. -/
@[fun_prop] theorem afterHeadP_prim :
    Primrec fun z : ListHalt.Program Γ × ℕ × Γ => afterHeadP z.1 z.2.1 z.2.2 := by
  unfold afterHeadP; fun_prop

/-- `movesToP` is primitive recursive. -/
@[fun_prop] theorem movesToP_prim :
    Primrec fun z : ListHalt.Program Γ × ListHalt.Move × Cell ℕ Γ => movesToP z.1 z.2.1 z.2.2 := by
  have h : Primrec₂ fun (q : ListHalt.Program Γ × ListHalt.Move) x => movesToP q.1 q.2 x := by
    primrec_rec
  exact h.comp (by fun_prop : Primrec fun z : ListHalt.Program Γ × ListHalt.Move × Cell ℕ Γ =>
      (z.1, z.2.1))
    (by fun_prop : Primrec fun z : ListHalt.Program Γ × ListHalt.Move × Cell ℕ Γ => z.2.2)

/-- `localRuleP` is primitive recursive. -/
@[fun_prop] theorem localRuleP_prim [Inhabited Γ] :
    Primrec fun z : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ × Cell ℕ Γ =>
      localRuleP z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have h : Primrec₂ fun (q : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ) m =>
      localRuleP q.1 q.2.1 q.2.2 m := by
    primrec_rec
  exact h.comp (by fun_prop : Primrec fun z : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ ×
      Cell ℕ Γ => (z.1, z.2.1, z.2.2.1))
    (by fun_prop : Primrec fun z : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ ×
      Cell ℕ Γ => z.2.2.2)

/-- `haltMoveP` is primitive recursive. -/
@[fun_prop] theorem haltMoveP_prim :
    Primrec fun z : ListHalt.Program Γ × Move ℕ Γ => haltMoveP z.1 z.2 := by
  have : Primrec fun z : ListHalt.Program Γ × Cell ℕ Γ => haltCellP z.1 z.2 :=
    (by primrec_rec : Primrec₂ (@haltCellP Γ _))
  exact (by primrec_rec : Primrec₂ (@haltMoveP Γ _))

/-- `eqStepP` is primitive recursive. -/
@[fun_prop] theorem eqStepP_prim :
    Primrec fun z : ListHalt.Program Γ × Bool × Bool × Move ℕ Γ × Move ℕ Γ =>
      eqStepP z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  have : Primrec fun z : ListHalt.Program Γ × Cell ℕ Γ => haltCellP z.1 z.2 :=
    (by primrec_rec : Primrec₂ (@haltCellP Γ _))
  have hout : Primrec₂ fun (q : ListHalt.Program Γ × Bool × Bool × Cell ℕ Γ) a =>
      eqOutP q.1 q.2.1 q.2.2.1 q.2.2.2 a := by
    primrec_rec
  have hfin : Primrec₂ fun (q : Bool × Bool) a => eqFinP (Γ := Γ) q.1 q.2 a := by
    primrec_rec
  have hout' : Primrec fun z : ListHalt.Program Γ × Bool × Bool × Cell ℕ Γ × Move ℕ Γ =>
      eqOutP z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 :=
    hout.comp (by fun_prop : Primrec fun z : ListHalt.Program Γ × Bool × Bool × Cell ℕ Γ ×
        Move ℕ Γ => (z.1, z.2.1, z.2.2.1, z.2.2.2.1))
      (by fun_prop : Primrec fun z : ListHalt.Program Γ × Bool × Bool × Cell ℕ Γ ×
        Move ℕ Γ => z.2.2.2.2)
  have hfin' : Primrec fun z : Bool × Bool × Move ℕ Γ => eqFinP z.1 z.2.1 z.2.2 :=
    hfin.comp (by fun_prop : Primrec fun z : Bool × Bool × Move ℕ Γ => (z.1, z.2.1))
      (by fun_prop : Primrec fun z : Bool × Bool × Move ℕ Γ => z.2.2)
  have h : Primrec₂ fun (q : ListHalt.Program Γ × Bool × Bool × Move ℕ Γ) a =>
      eqStepP q.1 q.2.1 q.2.2.1 q.2.2.2 a := by
    primrec_rec
  exact h.comp (by fun_prop : Primrec fun z : ListHalt.Program Γ × Bool × Bool × Move ℕ Γ ×
      Move ℕ Γ => (z.1, z.2.1, z.2.2.1, z.2.2.2.1))
    (by fun_prop : Primrec fun z : ListHalt.Program Γ × Bool × Bool × Move ℕ Γ ×
      Move ℕ Γ => z.2.2.2.2)

omit [DecidableEq Γ] in
/-- `succ0P` is primitive recursive. -/
@[fun_prop] theorem succ0P_prim : Primrec fun z : Γ × Move ℕ Γ => succ0P z.1 z.2 :=
  (by primrec_rec : Primrec₂ (@succ0P Γ))

/-- `succStepP` is primitive recursive. -/
@[fun_prop] theorem succStepP_prim [Inhabited Γ] :
    Primrec fun z : ListHalt.Program Γ × Γ × Option (Cell ℕ Γ) × Cell ℕ Γ × ℕ × Move ℕ Γ ×
        Move ℕ Γ =>
      succStepP z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 := by
  have hnext : Primrec₂ fun (q : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ × Cell ℕ Γ × ℕ)
      a => succNextP q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 a := by
    primrec_rec
  have hnext' : Primrec fun z : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ × Cell ℕ Γ × ℕ ×
      Move ℕ Γ => succNextP z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 :=
    hnext.comp (by fun_prop : Primrec fun z : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ ×
        Cell ℕ Γ × ℕ × Move ℕ Γ => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1))
      (by fun_prop : Primrec fun z : ListHalt.Program Γ × Option (Cell ℕ Γ) × Cell ℕ Γ ×
        Cell ℕ Γ × ℕ × Move ℕ Γ => z.2.2.2.2.2)
  have hzero : Primrec₂ fun (q : ListHalt.Program Γ × Γ × Option (Cell ℕ Γ) × Cell ℕ Γ × Move ℕ Γ)
      a => succZeroP q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 a := by
    primrec_rec
  have hzero' : Primrec fun z : ListHalt.Program Γ × Γ × Option (Cell ℕ Γ) × Cell ℕ Γ ×
      Move ℕ Γ × Move ℕ Γ => succZeroP z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 :=
    hzero.comp (by fun_prop : Primrec fun z : ListHalt.Program Γ × Γ × Option (Cell ℕ Γ) ×
        Cell ℕ Γ × Move ℕ Γ × Move ℕ Γ => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1))
      (by fun_prop : Primrec fun z : ListHalt.Program Γ × Γ × Option (Cell ℕ Γ) ×
        Cell ℕ Γ × Move ℕ Γ × Move ℕ Γ => z.2.2.2.2.2)
  have hfin : Primrec (@finOkP Γ) := by primrec_rec
  unfold succStepP
  fun_prop

/-- `chkP` is primitive recursive. -/
@[fun_prop] theorem chkP_prim [Inhabited Γ] :
    Primrec fun z : ListHalt.Program Γ × Γ × List (Cell ℕ Γ) × Move ℕ Γ × Move ℕ Γ × Pos ℕ Γ =>
      chkP z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by
  have h : Primrec₂ fun (q : ListHalt.Program Γ × Γ × List (Cell ℕ Γ) × Move ℕ Γ × Move ℕ Γ)
      x => chkP q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 x := by
    primrec_rec
  exact h.comp (by fun_prop : Primrec fun z : ListHalt.Program Γ × Γ × List (Cell ℕ Γ) ×
      Move ℕ Γ × Move ℕ Γ × Pos ℕ Γ => (z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1))
    (by fun_prop : Primrec fun z : ListHalt.Program Γ × Γ × List (Cell ℕ Γ) ×
      Move ℕ Γ × Move ℕ Γ × Pos ℕ Γ => z.2.2.2.2.2)

omit [DecidableEq Γ] in
/-- `isSink` is primitive recursive. -/
@[fun_prop] theorem isSink_prim : Primrec (@isSink ℕ Γ) :=
  (by primrec_rec : Primrec (@isSinkP Γ)).of_eq fun x => by cases x <;> rfl

omit [DecidableEq Γ] in
/-- `isWaiting` is primitive recursive. -/
@[fun_prop] theorem isWaiting_prim : Primrec (@isWaiting ℕ Γ) :=
  (by primrec_rec : Primrec (@isWaitingP Γ)).of_eq fun x => by cases x <;> rfl

omit [DecidableEq Γ] in
/-- `natureMoves` is primitive recursive. -/
@[fun_prop] theorem natureMoves_prim : Primrec (@natureMoves ℕ Γ) :=
  (by primrec_rec : Primrec (@natureMovesP Γ)).of_eq fun x => by
    rcases x with _ | (_ | _) <;> rfl

omit [DecidableEq Γ] in
/-- `observe` is primitive recursive. -/
@[fun_prop] theorem observe_prim : Primrec (@observe ℕ Γ) :=
  (by primrec_rec : Primrec (@observeP Γ)).of_eq fun x => by
    rcases x with _ | _ | ⟨_, _ | _⟩ | ⟨_ | _, _, _⟩ | _ | ⟨_ | _, _, _, _⟩ <;> rfl

/-- `succsP` is primitive recursive. -/
@[fun_prop] theorem succsP_prim [Inhabited Γ] :
    Primrec fun z : ListHalt.Program Γ × Γ × List (Cell ℕ Γ) × Variant × Pos ℕ Γ × Move ℕ Γ ×
        Move ℕ Γ => succsP z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2 := by
  unfold succsP
  fun_prop

end DiagonaLean.Games.TeamGame

namespace DiagonaLean.Games.TeamGame

derive_primrec allCells [Primcodable Q] [Primcodable Γ]

derive_primrec allMoves [Primcodable Q] [Primcodable Γ]

derive_primrec allPos [Primcodable Q] [Primcodable Γ]

end DiagonaLean.Games.TeamGame
