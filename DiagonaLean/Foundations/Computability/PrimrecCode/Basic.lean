/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import Mathlib.Computability.Primrec.Basic

@[expose] public section

/-! # Programs for primitive recursive functions

Mathlib's `Nat.Primrec` is a proposition: a function `ℕ → ℕ` is primitive recursive. A program for
one is data, and that is what a decision problem takes as input. `PrimrecCode` has one constructor
for each constructor of `Nat.Primrec`, and `PrimrecCode.eval` reads each as the function the
constructor of `Nat.Primrec` names: the constant `0`, successor, the two components of Cantor's
pairing `Nat.unpair`, pairing of two functions, composition, and primitive recursion. So the
programs compute exactly the primitive recursive functions (`PrimrecCode.nat_primrec_iff`,
`Eval.lean`).

`const m` and `ident` are programs for the constant `m` and the identity, used to supply an argument
to a program (`Eval.lean`).

## Main definitions

* `PrimrecCode`, `PrimrecCode.eval`: programs and the functions they compute.
* `PrimrecCode.const`, `PrimrecCode.ident`: two derived programs.

## References

* Mathlib's `Nat.Primrec` (`Mathlib/Computability/Primrec.lean`)
-/

namespace DiagonaLean.Foundations.Computability

/-- A program for a primitive recursive function: one constructor for each constructor of
Mathlib's `Nat.Primrec`. -/
inductive PrimrecCode where
  /-- The constant `0`. -/
  | zero
  /-- Successor. -/
  | succ
  /-- The first component of Cantor's pairing. -/
  | left
  /-- The second component of Cantor's pairing. -/
  | right
  /-- `n ↦ Nat.pair (f n) (g n)`. -/
  | pair (f g : PrimrecCode)
  /-- `n ↦ f (g n)`. -/
  | comp (f g : PrimrecCode)
  /-- Primitive recursion on the second component, with parameter the first. -/
  | prec (base step : PrimrecCode)

namespace PrimrecCode

/-- The function a program computes, one clause for each constructor of `Nat.Primrec`. -/
def eval : PrimrecCode → ℕ → ℕ
  | zero => fun _ => 0
  | succ => Nat.succ
  | left => fun n => n.unpair.1
  | right => fun n => n.unpair.2
  | pair f g => fun n => Nat.pair (f.eval n) (g.eval n)
  | comp f g => fun n => f.eval (g.eval n)
  | prec f g => Nat.unpaired fun z n =>
      n.rec (f.eval z) fun y acc => g.eval (Nat.pair z (Nat.pair y acc))

/-- The program for the constant `m`: successor `m` times after `0`. -/
def const : ℕ → PrimrecCode
  | 0 => zero
  | m + 1 => comp succ (const m)

/-- The identity program: the pair of the two components. -/
def ident : PrimrecCode := pair left right

end PrimrecCode

end DiagonaLean.Foundations.Computability
