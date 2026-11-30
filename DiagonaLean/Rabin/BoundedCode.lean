/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/
module

public import DiagonaLean.Rabin.Basic
public import DiagonaLean.Foundations.Computability.OutputSearch
public import DiagonaLean.Foundations.Computability.PrimrecRec

@[expose] public section

/-! # A payoff program for the bounded halting test

`boundedCode d` is a payoff program, built from the primitive recursive schemes of `PayoffCode`
alone, that returns its input `k` when the machine with transition table and start configuration
`d` halts within `k` steps, and zero otherwise (`eval_boundedCode`). It iterates the program
`stepCode d.1` of one machine step (`eval_stepCode`) on the code of the start configuration, by
primitive recursion on `k`. The transition table is compiled into the program as a chain of
comparisons (`lookupTable`). The map `boundedCode` is primitive recursive (`boundedCode_primrec`).

## Main statements

* `eval_boundedCode`: `boundedCode d` computes the bounded halting test.
* `boundedCode_primrec`: `boundedCode` is primitive recursive.

## References

* [M. O. Rabin, *Effective computability of winning strategies*][Rabin1957]
-/

namespace DiagonaLean.Rabin

open DiagonaLean.Foundations.Computability

namespace PayoffCode

/-- The identity program. -/
def ident : PayoffCode := .pair .left .right

/-- `ident` computes the identity. -/
@[simp] theorem eval_ident (x : ℕ) : ident.eval x = x := by
  simp [ident, eval]

/-- `const n` returns `n` on every input. -/
def const : ℕ → PayoffCode
  | 0 => .zero
  | n + 1 => .comp .succ (const n)

/-- `const n` computes the constant `n`. -/
@[simp] theorem eval_const (n x : ℕ) : (const n).eval x = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [const, eval, ih]

/-- `const` is primitive recursive. -/
@[fun_prop] theorem const_primrec : Primrec const := by primrec_rec

/-- A primitive recursion whose step ignores the counter iterates the step on the base. -/
theorem rec_eq_iterate (f : ℕ → ℕ) (a n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) a (fun _ acc => f acc) n = f^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

/-- `pred u` returns the predecessor of the output of `u`. -/
def pred (u : PayoffCode) : PayoffCode := .comp (.prec .zero (.comp .left .right)) (.pair .zero u)

/-- `pred u` computes the predecessor of `u`. -/
@[simp] theorem eval_pred (u : PayoffCode) (x : ℕ) : (pred u).eval x = u.eval x - 1 := by
  simp only [pred, eval, Nat.unpaired, Nat.unpair_pair]
  cases u.eval x <;> rfl

derive_primrec pred

/-- `sub u v` returns the truncated difference of the outputs of `u` and `v`. -/
def sub (u v : PayoffCode) : PayoffCode :=
  .comp (.prec ident (pred (.comp .right .right))) (.pair u v)

/-- `sub u v` computes the truncated difference of `u` and `v`. -/
@[simp] theorem eval_sub (u v : PayoffCode) (x : ℕ) :
    (sub u v).eval x = u.eval x - v.eval x := by
  simp only [sub, eval, Nat.unpaired, Nat.unpair_pair, eval_ident, eval_pred]
  rw [rec_eq_iterate (· - 1), ← Nat.pred_iterate]
  rfl

derive_primrec sub

/-- `ifz c a b` runs `a` if the output of `c` is zero, and `b` otherwise. -/
def ifz (c a b : PayoffCode) : PayoffCode := .comp (.prec a (.comp b .left)) (.pair ident c)

/-- `ifz c a b` computes `a` where `c` vanishes, and `b` elsewhere. -/
@[simp] theorem eval_ifz (c a b : PayoffCode) (x : ℕ) :
    (ifz c a b).eval x = if c.eval x = 0 then a.eval x else b.eval x := by
  simp only [ifz, eval, Nat.unpaired, Nat.unpair_pair, eval_ident]
  cases c.eval x <;> rfl

derive_primrec ifz

/-- `ifEq u v a b` runs `a` if the outputs of `u` and `v` are equal, and `b` otherwise. -/
def ifEq (u v a b : PayoffCode) : PayoffCode := ifz (ifz (sub u v) (sub v u) (const 1)) a b

/-- `ifEq u v a b` computes `a` where `u` and `v` agree, and `b` elsewhere. -/
@[simp] theorem eval_ifEq (u v a b : PayoffCode) (x : ℕ) :
    (ifEq u v a b).eval x = if u.eval x = v.eval x then a.eval x else b.eval x := by
  simp only [ifEq, eval_ifz, eval_sub, eval_const]
  congr 1
  apply propext
  split <;> omega

derive_primrec ifEq

/-- `iter s step` returns `step` iterated `k` times on `s`, on the input `k`. -/
def iter (s : ℕ) (step : PayoffCode) : PayoffCode :=
  .comp (.prec (const s) (.comp step (.comp .right .right))) (.pair .zero ident)

/-- `iter s step` computes the iterates of `step` on `s`. -/
@[simp] theorem eval_iter (s : ℕ) (step : PayoffCode) (k : ℕ) :
    (iter s step).eval k = step.eval^[k] s := by
  simp only [iter, eval, Nat.unpaired, Nat.unpair_pair, eval_ident, eval_const]
  exact rec_eq_iterate step.eval s k

derive_primrec iter

/-- `lookupTable rows` returns, on a key, the value of the first entry of `rows` with that key,
and zero if there is none. -/
def lookupTable : List (ℕ × ℕ) → PayoffCode
  | [] => .zero
  | r :: rows => ifEq ident (const r.1) (const r.2) (lookupTable rows)

/-- `lookupTable rows` computes `lookup rows`. -/
@[simp] theorem eval_lookupTable (rows : List (ℕ × ℕ)) (x : ℕ) :
    (lookupTable rows).eval x = lookup rows x := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [lookupTable, eval_ifEq, eval_ident, eval_const, ih, lookup, List.foldr_cons]
    simp only [eq_comm]

/-- `lookupTable` is primitive recursive. -/
@[fun_prop] theorem lookupTable_primrec : Primrec lookupTable := by primrec_rec

/-- `headC u` returns the code of the first element, or zero, of the list coded by `u`. -/
def headC (u : PayoffCode) : PayoffCode := .comp .left (pred u)

derive_primrec headC

/-- `tailC u` returns the code of the tail of the list coded by `u`. -/
def tailC (u : PayoffCode) : PayoffCode := .comp .right (pred u)

derive_primrec tailC

/-- `consC a u` returns the code of the list with head `a` and tail coded by `u`. -/
def consC (a u : PayoffCode) : PayoffCode := .comp .succ (.pair a u)

derive_primrec consC

end PayoffCode

open PayoffCode

/-- Unpairing the predecessor of the code of a list gives its first element, or zero. -/
@[simp] theorem unpair_encode_sub_one_fst (l : List ℕ) :
    (Nat.unpair (Encodable.encode l - 1)).1 = l.headI := by
  cases l <;> simp [Encodable.encode_list_cons, Encodable.encode_list_nil]

/-- Unpairing the predecessor of the code of a list gives the code of its tail. -/
@[simp] theorem unpair_encode_sub_one_snd (l : List ℕ) :
    (Nat.unpair (Encodable.encode l - 1)).2 = Encodable.encode l.tail := by
  cases l <;> simp [Encodable.encode_list_cons, Encodable.encode_list_nil]

/-- The program of one step of the machine with transition table `rows`, on codes of numeric
configurations: it reads the state, the head symbol and the row of the table, and rebuilds the
configuration for each movement, as `sstep` does. -/
def stepCode (rows : List (ℕ × ℕ)) : PayoffCode :=
  let q : PayoffCode := .left
  let l : PayoffCode := .comp .left .right
  let h : PayoffCode := .comp .left (.comp .right .right)
  let r : PayoffCode := .comp .right (.comp .right .right)
  let row : PayoffCode := .comp (lookupTable rows) (.pair (pred q) h)
  let a : PayoffCode := .comp .left row
  let m : PayoffCode := .comp .left (.comp .right row)
  let x : PayoffCode := .comp .right (.comp .right row)
  ifz q ident
    (ifz m (.pair x (.pair l (.pair a r)))
      (ifEq m (const 1) (.pair x (.pair (tailC l) (.pair (headC l) (consC a r))))
        (.pair x (.pair (consC a l) (.pair (headC r) (tailC r))))))

derive_primrec stepCode

/-- `stepCode rows` computes `sstep rows` on codes of configurations. -/
theorem eval_stepCode (rows : List (ℕ × ℕ)) (c : SC) :
    (stepCode rows).eval (Encodable.encode c) = Encodable.encode (sstep rows c) := by
  obtain ⟨q, l, h, r⟩ := c
  have hs : sstep rows (q, l, h, r) = if q = 0 then (q, l, h, r)
      else if rowM (lookup rows (Nat.pair (q - 1) h)) = 0 then
        (rowX (lookup rows (Nat.pair (q - 1) h)), l, rowA (lookup rows (Nat.pair (q - 1) h)), r)
      else if rowM (lookup rows (Nat.pair (q - 1) h)) = 1 then
        (rowX (lookup rows (Nat.pair (q - 1) h)), l.tail, l.headI,
          rowA (lookup rows (Nat.pair (q - 1) h)) :: r)
      else
        (rowX (lookup rows (Nat.pair (q - 1) h)), rowA (lookup rows (Nat.pair (q - 1) h)) :: l,
          r.headI, r.tail) := rfl
  rw [hs]
  simp only [stepCode, eval_ifz, eval_ifEq, eval, eval_ident, eval_const, eval_pred,
    eval_lookupTable, headC, tailC, consC, Encodable.encode_prod_val, Encodable.encode_nat,
    Nat.unpair_pair, unpair_encode_sub_one_fst, unpair_encode_sub_one_snd]
  split_ifs <;> simp_all [rowA, rowM, rowX, Encodable.encode_prod_val, Encodable.encode_list_cons]

/-- **The bounded halting test as a payoff program.** `boundedCode d` returns its input `k` when
the machine with transition table and start configuration `d` halts within `k` steps, and zero
otherwise. -/
def boundedCode (d : List (ℕ × ℕ) × SC) : PayoffCode :=
  ifz (.comp .left (iter (Encodable.encode d.2) (stepCode d.1))) ident .zero

/-- `boundedCode d` computes the bounded halting test of `d`. -/
theorem eval_boundedCode (d : List (ℕ × ℕ) × SC) :
    (boundedCode d).eval = fun k => if Test d k then k else 0 := by
  funext k
  have hit : (stepCode d.1).eval^[k] (Encodable.encode d.2) =
      Encodable.encode ((sstep d.1)^[k] d.2) :=
    ((Function.Semiconj.iterate_right (f := Encodable.encode)
      (fun c => (eval_stepCode d.1 c).symm) k) d.2).symm
  simp only [boundedCode, eval_ifz, eval, eval_iter, hit, eval_ident, Test]
  have hq : (Nat.unpair (Encodable.encode ((sstep d.1)^[k] d.2))).1 = ((sstep d.1)^[k] d.2).1 := by
    rcases (sstep d.1)^[k] d.2 with ⟨q, rest⟩
    simp [Encodable.encode_prod_val]
  split_ifs <;> simp_all

/-- `boundedCode` is primitive recursive. -/
@[fun_prop] theorem boundedCode_primrec : Primrec boundedCode := by
  unfold boundedCode
  fun_prop

end DiagonaLean.Rabin
