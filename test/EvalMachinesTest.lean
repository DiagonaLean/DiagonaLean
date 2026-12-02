/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import Cslib.Languages.CombinatoryLogic.Evaluation
import DiagonaLean.CFGame.Reductions.ListHalt_to_CFGame
import DiagonaLean.CM2.Reductions.ListHalt_to_CM2
import DiagonaLean.SKIConv.Reductions.HaltCanon_to_SKIConv
import DiagonaLean.BetaConv.Reductions.HaltCanon_to_BetaConv
import DiagonaLean.FinValid.Reductions.CM2_to_FinValidCode

/-! # Evaluation of the reductions to games, counter machines and combinators

Run by `lake test`, or alone by `lake env lean test/EvalMachinesTest.lean`. Each `#guard` runs a
compiled reduction on a small instance and checks a property of its output that fails if the
reduction is wrong.

* `listToCM2`: on list machines that halt, the two-counter program reaches an address outside the
  program within a bounded number of steps (`runCM2`). On a machine that loops and on a machine
  that gets stuck at the left end, the program repeats a configuration without halting, which
  proves it never halts.
* `listToCFGame`: on list machines that halt, Juliet wins the game by the strategy that follows the
  run (`stratWins`), under the test's statement of a round (`playAt`), with every leaf checked
  against the target.
  On machines that do not halt, an exhaustive search (`solveWins`) finds no strategy that wins
  within six rounds. The start word of one instance is compared with its value computed by hand.
* `machineCode` and `notC`: an evaluator of formula codes over `{0, …, N - 1}` (`evalF`) runs the
  code of a two-counter machine in the structure of its run (`runRel`). On a machine that halts
  after `k` steps it holds for `N = k + 1` and fails for `N = k`, where the last time has no
  successor; on a machine that never halts it fails for every `N` tried. `notC` negates.
* SKI convertibility and β-conversion: the reductions `canonRed U C` cannot be run on any
  canonical machine, because the instance holds the Church numeral of the code of the machine,
  which is above `10 ^ 20` for the smallest one. The tests run the instance builders they are
  defined from, `inst` and `linst`, with stand-ins for the universal term `U`, and reduce the
  instances by normal-order SKI steps (`skiRun`) and weak head β-steps (`whRun`) to `FF` or `TT`,
  as `inst_mRed_of_one` and `inst_mRed_of_zero` predict.
-/

namespace DiagonaLean.Test.EvalMachines

open Cslib SKI LambdaCalculus.LocallyNameless.Untyped
  DiagonaLean.Foundations.Computability.ListHalt DiagonaLean.CM2 DiagonaLean.CM2.Reduction
  DiagonaLean.CFGame DiagonaLean.CFGame.Reduction DiagonaLean.Foundations.CombinatoryLogic
  DiagonaLean.Foundations.LambdaCalculus

open Nat.Partrec (Code)

/-! ### List machines -/

/-- The machine with no rules halts at once. -/
def pHalt0 : Program Bool := []

/-- The machine writes `true`, moves right into state `1`, and halts there. -/
def pRight : Program Bool := [((0, false), (.right, 1, true))]

/-- The machine moves right, moves back left, rewrites the cell in place, and halts in state `3`. -/
def pBounce : Program Bool :=
  [((0, false), (.right, 1, true)), ((1, false), (.left, 2, true)), ((2, true), (.stay, 3, false))]

/-- The machine halts at once on the head cell `true`; on the tape `[true, false]` the reduction
loads a cell right of the head. -/
def pHalt2 : Program Bool := [((0, false), (.right, 1, true)), ((1, false), (.right, 2, true))]

/-- The machine stays in state `0` on the blank forever. -/
def pLoop : Program Bool := [((0, false), (.stay, 0, false))]

/-- The machine moves left at the left end, where it has no next configuration and does not
halt. -/
def pStuck : Program Bool := [((0, false), (.left, 0, false))]

/-! ### Two-counter machines -/

/-- `runCM2 n p s` is the configuration of the two-counter machine `p` after `n` steps from `s`,
or the configuration where it halts if that comes first. -/
def runCM2 : ℕ → List Instr → Config → Config
  | 0, _, s => s
  | n + 1, p, s => match step p s with
    | none => s
    | some t => runCM2 n p t

/-- `haltsWithin n p` holds when the program `p` reaches an address outside the program within
`n` steps from address `0` with both counters zero. -/
def haltsWithin (n : ℕ) (p : List Instr) : Bool := p.length ≤ (runCM2 n p ⟨0, 0, 0⟩).pc

/-- `cyclesAt a b p` holds when the program `p`, from address `0` with both counters zero, has not
halted after `a` steps and is in the same configuration after `a` and `a + b` steps. With
`0 < b` the machine then never halts. -/
def cyclesAt (a b : ℕ) (p : List Instr) : Bool :=
  !haltsWithin a p && runCM2 a p ⟨0, 0, 0⟩ == runCM2 (a + b) p ⟨0, 0, 0⟩

#guard haltsWithin 20 (listToCM2 false (pHalt0, 0, []))
#guard haltsWithin 200 (listToCM2 false (pRight, 0, []))
#guard haltsWithin 300 (listToCM2 false (pBounce, 0, []))
#guard haltsWithin 100 (listToCM2 false (pHalt2, 0, [true, false]))
#guard !haltsWithin 100 (listToCM2 false (pRight, 0, []))
#guard cyclesAt 5 2 (listToCM2 false (pLoop, 0, []))
#guard cyclesAt 5 14 (listToCM2 false (pStuck, 0, []))

/-! ### Context-free games -/

/-- The tag of a letter code: `1` for `#`, `2` for a tape cell, `3` for a head, `4` for a right
marker and `5` for a left marker (`DiagonaLean.CFGame.natLetterCode`). -/
def letterTag (a : ℕ) : ℕ := a.unpair.1

/-- `julietPos w` is the position where Juliet plays to follow the run of the machine: the cell
right of a right marker until it holds a head, then the marker; the cell left of a left marker
until it holds a head, then the marker; otherwise the head. -/
def julietPos (w : List ℕ) : ℕ :=
  match w.findIdx? (fun a => letterTag a == 4) with
  | some i =>
    if letterTag (w.getD (i + 1) 0) == 2 || letterTag (w.getD (i + 1) 0) == 1 then i + 1 else i
  | none => match w.findIdx? (fun a => letterTag a == 5) with
    | some i => if 0 < i && letterTag (w.getD (i - 1) 0) == 2 then i - 1 else i
    | none => (w.findIdx? (fun a => letterTag a == 3)).getD 0

/-- `replaceAt w i r` is the word `w` with its letter at position `i` replaced by the right side
of the rule `r`. -/
def replaceAt (w : List ℕ) (i : ℕ) (r : ℕ × ℕ × List ℕ) : List ℕ :=
  w.take i ++ r.2.1 :: r.2.2 ++ w.drop (i + 1)

/-- `playAt G w i k` holds when the letter at position `i` of `w` is a non-terminal of `G` and `k`
holds of every word Romeo can reach by a rule for it. -/
def playAt (G : Game ℕ) (w : List ℕ) (i : ℕ) (k : List ℕ → Bool) : Bool :=
  let rs := G.1.filter fun r => r.1 == w.getD i 0
  !rs.isEmpty && rs.all fun r => k (replaceAt w i r)

/-- `stratReach n G w` holds when `w` is in the target of `G`, or Juliet reaches the target within
`n` rounds by playing at `julietPos`, under the rules of a round as `playAt` states them; no
theorem here connects it to `Reach`. -/
def stratReach : ℕ → Game ℕ → List ℕ → Bool
  | 0, G, w => G.2.rmatch w
  | n + 1, G, w => G.2.rmatch w || playAt G w (julietPos w) (stratReach n G)

/-- `stratWins n G w` holds when Juliet, playing at `julietPos`, reaches the target within `n + 1`
rounds, with at least one round, under the rules of a round as `playAt` states them. -/
def stratWins (n : ℕ) (G : Game ℕ) (w : List ℕ) : Bool :=
  playAt G w (julietPos w) (stratReach n G)

/-- `solveReach n G w` holds when `w` is in the target of `G`, or some move of Juliet at some
position reaches the target within `n` rounds against every answer of Romeo. -/
def solveReach : ℕ → Game ℕ → List ℕ → Bool
  | 0, G, w => G.2.rmatch w
  | n + 1, G, w => G.2.rmatch w || (List.range w.length).any fun i => playAt G w i (solveReach n G)

/-- `solveWins n G w` holds when Juliet has a strategy from `w` that reaches the target of `G`
within `n + 1` rounds, with at least one round. -/
def solveWins (n : ℕ) (G : Game ℕ) (w : List ℕ) : Bool :=
  (List.range w.length).any fun i => playAt G w i (solveReach n G)

/-- `cfgWins n p tape` holds when Juliet wins the game of the instance `(p, 0, tape)` within
`n + 1` rounds by following the run. -/
def cfgWins (n : ℕ) (p : Program Bool) (tape : List Bool) : Bool :=
  stratWins n (listToCFGame false (p, 0, tape)).1 (listToCFGame false (p, 0, tape)).2

/-- `cfgSolves n p tape` holds when Juliet has a strategy that wins the game of the instance
`(p, 0, tape)` within `n + 1` rounds. -/
def cfgSolves (n : ℕ) (p : Program Bool) (tape : List Bool) : Bool :=
  solveWins n (listToCFGame false (p, 0, tape)).1 (listToCFGame false (p, 0, tape)).2

-- `$ · [0, false] · #`: `$` is `⟪0, 0⟫ = 0`, `[0, false]` is `⟪3, ⟪0, 0⟫⟫ = 12`, `#` is
-- `⟪1, 0⟫ = 2`.
#guard (listToCFGame false (pHalt0, 0, [])).2 == [0, 12, 2]
#guard cfgWins 0 pHalt0 []
#guard cfgWins 3 pRight []
#guard !cfgWins 2 pRight []
#guard cfgSolves 3 pRight []
#guard cfgWins 7 pBounce []
#guard cfgWins 0 pHalt2 [true, false]
#guard !cfgSolves 5 pLoop []
#guard !cfgSolves 5 pStuck []

/-! ### SKI convertibility -/

/-- `skiRun n x` is the term reached from `x` by at most `n` normal-order reduction steps
(`SKI.evalStep`), stopping at a redex-free term. -/
def skiRun : ℕ → SKI → SKI
  | 0, x => x
  | n + 1, x => match x.evalStep with
    | .inl _ => x
    | .inr y => skiRun n y

-- With `U = K ⬝ toChurch m`, the universal term answers `m` on every input: the instance reduces
-- to `FF` for `m = 1` and to `TT` for `m = 0`.
#guard skiRun 100 (inst (K ⬝ toChurch 1) .zero 3) == FF
#guard skiRun 100 (inst (K ⬝ toChurch 0) .zero 3) == TT
-- With `U = I`, the answer is the numeral `⟪encode c, n⟫` itself, which is `0` only for
-- `c = Code.zero` (code `0`) and `n = 0`.
#guard skiRun 100 (inst I .zero 0) == TT
#guard skiRun 100 (inst I .zero 1) == FF
#guard skiRun 100 (inst I .succ 0) == FF

/-! ### β-conversion -/

/-- `whStep M` is the weak head β-reduct of `M`, or `none` when `M` is in weak head normal form.
On closed terms the argument of a head redex is closed, so opening needs no shift. -/
def whStep : Term ℕ → Option (Term ℕ)
  | .app (.abs M) N => some (Term.open' M N)
  | .app M N => (whStep M).map (.app · N)
  | _ => Option.none

/-- `whRun n M` is the term reached from `M` by at most `n` weak head β-steps. -/
def whRun : ℕ → Term ℕ → Term ℕ
  | 0, M => M
  | n + 1, M => match whStep M with
    | Option.none => M
    | some N => whRun n N

-- The weak head normal forms of `tr FF` and `tr TT` are `λλ0` and `λλ1`.
#guard whRun 10 (tr FF) == .abs (.abs (.bvar 0))
#guard whRun 10 (tr TT) == .abs (.abs (.bvar 1))
#guard whRun 1000 (linst (K ⬝ toChurch 1) .succ 3) == whRun 10 (tr FF)
#guard whRun 1000 (linst (K ⬝ toChurch 0) .succ 3) == whRun 10 (tr TT)
#guard whRun 1000 (linst I .zero 0) == whRun 10 (tr TT)
#guard whRun 1000 (linst I .zero 3) == whRun 10 (tr FF)

/-! ### Finite validity -/

section FinValid

open DiagonaLean.FinValid DiagonaLean.FinValid.Reduction

/-- `evalT env t` is the value of the term code `t` when the variable `i` is `env[i]`. Function
symbols are `0`, and a missing variable is `0`. -/
def evalT (env : List ℕ) : TermCode → ℕ
  | .var i => env.getD i 0
  | .func _ _ => 0

/-- `evalF N R env φ` is the truth value of the formula code `φ` over `{0, …, N - 1}`, with the
relation symbol `r` applied to the values `xs` interpreted as `R r xs`. A quantifier binds the
next variable, as in Mathlib's `BoundedFormula`. -/
def evalF (N : ℕ) (R : ℕ → List ℕ → Bool) (env : List ℕ) : FormulaCode → Bool
  | .falsum => false
  | .equal t u => evalT env t == evalT env u
  | .rel r args => R r (args.map (evalT env))
  | .imp φ ψ => !evalF N R env φ || evalF N R env ψ
  | .all φ => (List.range N).all fun a => evalF N R (env ++ [a]) φ

/-- `runR p r xs` interprets the symbols of `machineCode p` in the run of `p`, as `runRel`. -/
def runR (p : List Instr) : ℕ → List ℕ → Bool
  | i, [t] => (runAt p t).pc == i
  | 0, [x, y] => decide (x < y)
  | 1, [t, x] => value (runAt p t) .fst == x
  | 2, [t, x] => value (runAt p t) .snd == x
  | _, _ => false

/-- `holds p N` evaluates `machineCode p` in the run of `p` on `{0, …, N - 1}`. -/
def holds (p : List Instr) (N : ℕ) : Bool := evalF N (runR p) [] (machineCode p)

/-- The machine increments the first counter, then decrements it and halts at address `2` after
two steps. -/
def cIncDec : List Instr := [.inc .fst 1, .dec .fst 2 2]

/-- The machine increments the first counter forever. -/
def cLoop : List Instr := [.inc .fst 0]

#guard holds cIncDec 3
#guard !holds cIncDec 2
#guard holds [] 1
#guard (List.range 5).all fun N => !holds cLoop (N + 1)
#guard evalF 3 (runR cIncDec) [] (notC (machineCode cIncDec)) == !holds cIncDec 3

end FinValid

end DiagonaLean.Test.EvalMachines
