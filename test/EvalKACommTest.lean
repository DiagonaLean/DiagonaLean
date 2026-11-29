/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import DiagonaLean.KAComm.TermEq.Reductions.Halt_to_TermEq
import DiagonaLean.KAComm.KATermEq.Reductions.Halt_to_KATermEq
import DiagonaLean.KAComm.TermEqBool.Reductions.Halt_to_TermEqBool
import DiagonaLean.KAComm.KATermEqBool.Reductions.Halt_to_KATermEqBool
import DiagonaLean.KAComm.LangEq.Reductions.Halt_to_LangEq
import DiagonaLean.KAComm.LangEqBool.Reductions.Halt_to_LangEqBool
import DiagonaLean.KAComm.ModelLe.Reductions.Halt_to_ModelLe
import DiagonaLean.KAComm.ModelLeBool.Reductions.Halt_to_ModelLeBool
import DiagonaLean.Halt.Helpers

/-! # Evaluation of the reductions to the Kleene algebra problems

Run by `lake test`, or alone by `lake env lean test/EvalKACommTest.lean`. Each `#guard` runs a
compiled function that a reduction to a problem of `KAComm/` is built from, on a small input, and
checks a property of its output.

* The four equality problems (`reduction`, `reductionB`, `canonReduction`, `canonReductionB`) send
  a machine to `rInst B.K l` or `sbI (rInst B.K l)`, where `l` is the tape of the race program. That
  tape holds the binary digits of the code of a program, and `tapeOf` computes them in as many steps
  as the code is large, so the tests run `rInst` on short tapes with the interpreter table `k0`, and
  `tapeOf` on a small number. For `TermEq` and `KATermEq`: the instance is `(e + f, f)`, its
  left-hand side starts with the initial configuration word, and its right-hand side holds the
  halting term, with letter codes worked out by hand from `letC`. For the `Bool` versions: decoding
  the words `1ⁿ0` gives back the letters of the instance over `ℕ`.
* The four language problems (`haltRed`, `haltEqRed`, `haltRedB`, `haltEqRedB`) on `haltTM` take
  about 90 seconds in the interpreter: the right-hand side `rhsHS` lists all letters by decoding
  every number up to the largest letter code, 813614, a dozen times. The theorems `haltRed_fst` and
  `haltEqRed_eq` check by `rfl` that the left-hand side is `haltLhs` and that `haltEqRed` is
  `(e + f, f)`. The tests evaluate `haltLhs` and the run term `haltCrun` of `rhsHS`: the left-hand
  side is the initial word followed by the star of one rule per scanned symbol, each moving to the
  halted state, and for `loopTM` no halted head letter occurs. For the `Bool` versions, `sbI`
  applied to these pieces keeps the shape `(e + f, f)` and decodes back.
-/

namespace DiagonaLean.Test.EvalKAComm

open Cslib.Turing DiagonaLean.KAComm.KleeneAlgebra DiagonaLean.KAComm.KleeneAlgebra.RExp
  DiagonaLean.KAComm.KleeneAlgebra.Enc DiagonaLean.KAComm.KleeneAlgebra.TD
  DiagonaLean.Foundations.Computability DiagonaLean.Halt.Encoding DiagonaLean.Halt.Helpers

/-! ### Inputs and helpers -/

/-- `rightLetters e` lists the letters of the right copy occurring in `e`, from left to right. -/
def rightLetters {α : Type} : RExp (α ⊕ α) → List α
  | .sym (.inr a) => [a]
  | .plus e f => rightLetters e ++ rightLetters f
  | .mul e f => rightLetters e ++ rightLetters f
  | .star e => rightLetters e
  | _ => []

/-- `leftLetters e` lists the letters of the left copy occurring in `e`, from left to right. -/
def leftLetters {α : Type} : RExp (α ⊕ α) → List α
  | .sym (.inl a) => [a]
  | .plus e f => leftLetters e ++ leftLetters f
  | .mul e f => leftLetters e ++ leftLetters f
  | .star e => leftLetters e
  | _ => []

/-- `decodesBack e e'` holds when decoding the words `1ⁿ0` of each side of `e'` gives the letters
of the same side of `e`. -/
def decodesBack (e : RExp (ℕ ⊕ ℕ)) (e' : RExp (Bool ⊕ Bool)) : Bool :=
  decW (leftLetters e') == leftLetters e && decW (rightLetters e') == rightLetters e

/-- `rN n` is the right copy of the one-letter word `n`, as `rS` builds it. -/
def rN (n : ℕ) : RExp (ℕ ⊕ ℕ) := mul (sym (.inr n)) one

/-- `k0` is an interpreter table with one state and no rows. -/
def k0 : UConst := ⟨0, [], 0⟩

/-- `haltEnc` is `haltTM`, which halts at once on every input, with its encoding of states. -/
def haltEnc : EncodableTM Bool := ⟨haltTM, inferInstance⟩

/-- `loopEnc` is `loopTM`, which never halts, with its encoding of states. -/
def loopEnc : EncodableTM Bool := ⟨loopTM, inferInstance⟩

/-- `haltLhs` is the left-hand side `(init [true])_r R_M∗` for `haltTM`, renamed to codes. -/
def haltLhs : RExp (ℕ ⊕ ℕ) := (lhsS haltTM [true]).map (dmap Encodable.encode)

/-- `loopLhs` is the left-hand side `(init [true])_r R_M∗` for `loopTM`, renamed to codes. -/
def loopLhs : RExp (ℕ ⊕ ℕ) := (lhsS loopTM [true]).map (dmap Encodable.encode)

/-- `haltCrun` is the run term `(C_M)_r` of `rhsHS haltTM`, renamed to codes. -/
def haltCrun : RExp (ℕ ⊕ ℕ) := (crunS haltTM).map (dmap Encodable.encode)

/-- `haltLetters` are the letters of `haltTM` whose head is in the halted state. -/
def haltLetters : List ℕ :=
  [none, some false, some true].map fun o =>
    Encodable.encode (Letter.head none o : Letter Bool haltTM.State)

/-- `loopHaltLetters` are the letters of `loopTM` whose head is in the halted state. -/
def loopHaltLetters : List ℕ :=
  [none, some false, some true].map fun o =>
    Encodable.encode (Letter.head none o : Letter Bool loopTM.State)

/-- The left-hand side of `haltRed (haltEnc, [true])` is `haltLhs`. -/
theorem haltRed_fst : (haltRed (haltEnc, [true])).1 = haltLhs := rfl

/-- The left-hand side of `haltRed (loopEnc, [true])` is `loopLhs`. -/
theorem haltRed_fst_loop : (haltRed (loopEnc, [true])).1 = loopLhs := rfl

/-- `haltEqRed (haltEnc, [true])` is `(e + f, f)`, where `e` is `haltLhs` and `f` is the
right-hand side of `haltRed`. -/
theorem haltEqRed_eq : haltEqRed (haltEnc, [true]) =
    (plus haltLhs (haltRed (haltEnc, [true])).2, (haltRed (haltEnc, [true])).2) := rfl

/-! ### `TermEq` (`reduction`, `canonReduction`) -/

-- The digits of `6` are `110`, written as the blocks `e1 e1 e0` after `e₀`.
#guard tapeOf ⟨k0, [true], [false, false], [true, false]⟩ 6 =
  [true, true, false, true, false, false, false]

-- The instance is `(e + f, f)`.
#guard match rInst k0 [] with
  | (.plus _ f, g) => f == g
  | _ => false

-- The left-hand side starts with the initial word `⊢ [q₀, blank] ⊣`. Its letter codes are
-- `pair 0 0 = 0`, `pair 3 (pair 1 0) = 14` and `pair 1 0 = 2`.
#guard match (rInst k0 []).1 with
  | .plus (.mul w (.star _)) _ =>
    w == mul (sym (.inr 0)) (mul (sym (.inr 14)) (mul (sym (.inr 2)) one))
  | _ => false

/-! ### `KATermEq` (`reduction`, `canonReduction`) -/

-- The right-hand side holds the halting term `⊢ blank∗ [halt, true] blank∗ ⊣`, with codes
-- `0`, `pair 2 0 = 6`, `pair 3 (pair 0 2) = 19`, `6` and `2`.
#guard match (rInst k0 [true]).2 with
  | .plus (.mul (.star _) (.plus _ h)) _ =>
    h == mul (mul (mul (mul (rN 0) (star (rN 6))) (rN 19)) (star (rN 6))) (rN 2)
  | _ => false

-- The left-hand side for the tape `[true]` starts with the same initial word.
#guard match (rInst k0 [true]).1 with
  | .plus (.mul w (.star _)) f =>
    w == mul (sym (.inr 0)) (mul (sym (.inr 14)) (mul (sym (.inr 2)) one)) &&
      f == (rInst k0 [true]).2
  | _ => false

/-! ### `TermEqBool` (`reductionB`, `canonReductionB`) -/

-- Decoding the words `1ⁿ0` gives back both sides of the instance over `ℕ`.
#guard decodesBack (rInst k0 []).1 (sbI (rInst k0 [])).1 &&
  decodesBack (rInst k0 []).2 (sbI (rInst k0 [])).2

-- The initial word `0 14 2` becomes `0 1¹⁴0 110`.
#guard (rightLetters (sbI (rInst k0 [])).1).take 19 =
  [false] ++ List.replicate 14 true ++ [false, true, true, false]

/-! ### `KATermEqBool` (`reductionB`, `canonReductionB`) -/

-- The instance over `{0, 1}` keeps the shape `(e + f, f)`.
#guard match sbI (rInst k0 [true]) with
  | (.plus _ f, g) => f == g
  | _ => false

-- The halting term `0 6∗ 19 6∗ 2` becomes `0 (1⁶0)∗ 1¹⁹0 (1⁶0)∗ 110`.
#guard match (sbI (rInst k0 [true])).2 with
  | .plus (.mul (.star _) (.plus _ h)) _ =>
    rightLetters h == [false] ++ List.replicate 6 true ++ [false] ++
      List.replicate 19 true ++ [false] ++ List.replicate 6 true ++ [false, true, true, false]
  | _ => false

/-! ### `ModelLe` (`haltRed`) -/

-- The left-hand side is the initial word `⊢ [q₀, true] ⊣` followed by the star of the three rules
-- of `haltTM`: on each scanned symbol `o`, rewrite `[q₀, o]` to `[halt, o]` in place.
#guard haltLhs ==
  (mul (rS [.lend, .head (some ()) (some true), .rend])
    (star (sumL ([none, some false, some true].map fun o =>
      ctxS haltTM [.head (some ()) o] [.head none o])))).map (dmap Encodable.encode)

-- The run term is `⊢ Cr∗ Hr Cr∗ ⊣`, with the three cells and the three running head letters.
#guard haltCrun ==
  (mul (mul (mul (mul (rS [.lend])
      (star (sumL ([none, some false, some true].map fun o => rS [.cell o]))))
      (sumL ([none, some false, some true].map fun o => rS [.head (some ()) o])))
      (star (sumL ([none, some false, some true].map fun o => rS [.cell o]))))
    (rS [.rend])).map (dmap Encodable.encode)

/-! ### `LangEq` (`haltEqRed`) -/

-- Each halted head letter of `haltTM` occurs on the right of the left-hand side.
#guard haltLetters.all fun a => a ∈ rightLetters haltLhs

-- No halted head letter of `loopTM` occurs in its left-hand side.
#guard (rightLetters loopLhs ++ leftLetters loopLhs).all fun a => a ∉ loopHaltLetters

/-! ### `LangEqBool` (`haltEqRedB`) -/

-- On the pieces of `haltEqRed`, `sbI` keeps the shape `(e + f, f)` and decodes back.
#guard match sbI (plus haltLhs haltCrun, haltCrun) with
  | (.plus e f, g) => f == g && decodesBack haltLhs e && decodesBack haltCrun g
  | _ => false

-- The initial word `⊢ [q₀, true] ⊣` starts with the word `110` of `⊢`, whose code is `2`.
#guard Encodable.encode (Letter.lend : Letter Bool haltTM.State) = 2 &&
  (rightLetters (sbB haltLhs)).take 3 = [true, true, false]

/-! ### `ModelLeBool` (`haltRedB`) -/

-- On the left-hand side and the run term of `haltRed`, `sbI` decodes back on both sides.
#guard decodesBack haltLhs (sbI (haltLhs, haltCrun)).1 &&
  decodesBack haltCrun (sbI (haltLhs, haltCrun)).2

-- A halted head letter `n` becomes the word `1ⁿ0` in the left-hand side over `{0, 1}`.
#guard haltLetters.all fun n =>
  decide ((false :: List.replicate n true ++ [false]) <:+: rightLetters (sbB haltLhs))

end DiagonaLean.Test.EvalKAComm
