/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.FinValid.Reductions.CM2_to_FinValidSat
public import DiagonaLean.FinValid.Reductions.FinSat_to_FinValid
public import DiagonaLean.Foundations.Computability.PrimrecRec

@[expose] public section

/-! # Halting of two-counter machines reduces to finite satisfiability, on codes

`machineCode p` is a code of `machineSentence p` (`toSentence_machineCode`), built from codes of
the same formulas (`ltC`, `succC`, `bodyC`, …) and of the connectives (`andC`, `orC`, `exC`,
`topC`, with `notC` from `FinSat_to_FinValid.lean`). It is primitive recursive (`machineCode_prim`),
so the reduction of `CM2_to_FinValidSat.lean` holds on codes with a computable function.

## Main statements

* `cm2_reducesto_finSatCode_spec`: `machineCode` reduces halting of two-counter machines to
  finite satisfiability of the sentences of codes.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Section 9.1,
  Theorem 9.2 and Corollary 9.3
-/

namespace DiagonaLean.FinValid.Reduction

open DiagonaLean.CM2 DiagonaLean.Synthetic.Definitions

/-! ### Codes of the connectives -/

/-- `andC φ ψ` is a code of `φ ⊓ ψ`. -/
def andC (φ ψ : FormulaCode) : FormulaCode := notC (.imp φ (notC ψ))

/-- `orC φ ψ` is a code of `φ ⊔ ψ`. -/
def orC (φ ψ : FormulaCode) : FormulaCode := .imp (notC φ) ψ

/-- `exC φ` is a code of `∃' φ`. -/
def exC (φ : FormulaCode) : FormulaCode := notC (.all (notC φ))

/-- `topC` is a code of `⊤`. -/
def topC : FormulaCode := notC .falsum

/-! ### Codes of the formulas of `machineSentence` -/

/-- `ltC x y` is a code of `x < y`. -/
def ltC (x y : ℕ) : FormulaCode := .rel 0 [.var x, .var y]

/-- `cntC c t x` is a code of "at time `t` the counter `c` holds `x`". -/
def cntC (c : Counter) (t x : ℕ) : FormulaCode := .rel (counterIndex c) [.var t, .var x]

/-- `stC i t` is a code of "at time `t` the machine is at address `i`". -/
def stC (i t : ℕ) : FormulaCode := .rel i [.var t]

/-- `firstC n x` is a code of `firstF x` with `n` bound variables. -/
def firstC (n x : ℕ) : FormulaCode := .all (notC (ltC n x))

/-- `succC n x y` is a code of `succF x y` with `n` bound variables. -/
def succC (n x y : ℕ) : FormulaCode := andC (ltC x y) (.all (notC (andC (ltC x n) (ltC n y))))

/-- `copyC n c t t'` is a code of `copyF c t t'` with `n` bound variables. -/
def copyC (n : ℕ) (c : Counter) (t t' : ℕ) : FormulaCode := .all (.imp (cntC c t n) (cntC c t' n))

/-- `orderC` is a code of `orderAx`. -/
def orderC : FormulaCode :=
  andC (.all (notC (ltC 0 0)))
    (andC (.all (.all (.all (.imp (ltC 0 1) (.imp (ltC 1 2) (ltC 0 2))))))
      (.all (.all (orC (ltC 0 1) (orC (.equal (.var 0) (.var 1)) (ltC 1 0))))))

/-- `initC` is a code of `initAx`. -/
def initC : FormulaCode :=
  exC (andC (firstC 1 0) (andC (stC 0 0) (andC (cntC .fst 0 0) (cntC .snd 0 0))))

/-- `bodyC ins` is a code of `bodyF ins`. -/
def bodyC : Instr → FormulaCode
  | .inc c n =>
    .all (.imp (cntC c 0 2)
      (exC (andC (succC 4 2 3)
        (andC (cntC c 1 3) (andC (copyC 4 (otherCounter c) 0 1) (stC n 1))))))
  | .dec c n z =>
    .all (.imp (cntC c 0 2)
      (andC
        (.imp (firstC 3 2) (andC (cntC c 1 2) (andC (copyC 3 (otherCounter c) 0 1) (stC z 1))))
        (.imp (notC (firstC 3 2))
          (exC (andC (succC 4 3 2)
            (andC (cntC c 1 3) (andC (copyC 4 (otherCounter c) 0 1) (stC n 1))))))))

/-- `stepC i ins` is a code of `stepAx i ins`. -/
def stepC (i : ℕ) (ins : Instr) : FormulaCode :=
  .all (.imp (stC i 0) (exC (andC (succC 2 0 1) (bodyC ins))))

/-- `stepAxiomsC p i` is a code of `stepAxioms p i`. -/
def stepAxiomsC (p : List Instr) (i : ℕ) : FormulaCode :=
  (p.zipIdx i).foldr (fun x acc => andC (stepC x.2 x.1) acc) topC

/-- **The reduction.** `machineCode p` is a code of `machineSentence p`. -/
def machineCode (p : List Instr) : FormulaCode := andC orderC (andC initC (stepAxiomsC p 0))

/-! ### The codes describe the formulas -/

/-- `orderC` describes `orderAx`. -/
theorem toSentence_orderC : orderC.toSentence = orderAx := rfl

/-- `initC` describes `initAx`. -/
theorem toSentence_initC : initC.toSentence = initAx := rfl

/-- `stepC i ins` describes `stepAx i ins`. -/
theorem toSentence_stepC (i : ℕ) (ins : Instr) : (stepC i ins).toSentence = stepAx i ins := by
  cases ins <;> rfl

/-- `stepAxiomsC p i` describes `stepAxioms p i`. -/
theorem toSentence_stepAxiomsC (p : List Instr) (i : ℕ) :
    (stepAxiomsC p i).toSentence = stepAxioms p i := by
  induction p generalizing i with
  | nil => rfl
  | cons ins p ih =>
    have h := ih (i + 1)
    simp only [stepAxiomsC, List.zipIdx_cons, List.foldr_cons] at h ⊢
    exact congrArg₂ (· ⊓ ·) (toSentence_stepC i ins) h

/-- `machineCode p` describes `machineSentence p`. -/
theorem toSentence_machineCode (p : List Instr) :
    (machineCode p).toSentence = machineSentence p :=
  congrArg₂ (· ⊓ ·) toSentence_orderC
    (congrArg₂ (· ⊓ ·) toSentence_initC (toSentence_stepAxiomsC p 0))

/-! ### Computability -/

derive_primrec andC

derive_primrec orC

derive_primrec exC

/-- `counterIndex` is primitive recursive. -/
@[fun_prop] theorem counterIndex_primrec : Primrec counterIndex := by primrec_rec

/-- `otherCounter` is primitive recursive. -/
@[fun_prop] theorem otherCounter_primrec : Primrec otherCounter := by primrec_rec

derive_primrec ltC

derive_primrec cntC

derive_primrec stC

derive_primrec firstC

derive_primrec succC

derive_primrec copyC

/-- `bodyC` is primitive recursive. -/
@[fun_prop] theorem bodyC_primrec : Primrec bodyC := by primrec_rec

derive_primrec stepC

derive_primrec stepAxiomsC

derive_primrec machineCode

/-! ### The reduction on codes -/

/-- `machineCode` witnesses the reduction from halting of two-counter machines to finite
satisfiability of the sentences of codes. -/
theorem cm2_reducesto_finSatCode_spec :
    CM2.DecisionProblem ⪯_s[machineCode] fun c : FormulaCode => FinitelySatisfiable c.toSentence :=
  fun p => by
    simp only [toSentence_machineCode]
    exact cm2_reducesto_finSat_spec p

end DiagonaLean.FinValid.Reduction
