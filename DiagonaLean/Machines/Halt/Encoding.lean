/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Akhilesh Balaji, Shashank Pandey
-/
module

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Encoding of Turing machines as binary strings

`encodeBoolTM` encodes a single-tape Turing machine over `Bool` as a binary string
(`List Bool`), following the Hopcroft-Ullman encoding
(Section 9.3 of [HopcroftMotwaniUllman2006]).

States, tape symbols, and head directions are assigned unary indices. A transition
`δ(q, x) = (q', sym, dir)` is encoded as five unary fields separated by `[true]` bits, where the
successor `q'` is optional: a halting transition, which still writes and moves, has successor
index `0`, and states have indices from `1`. Transitions are separated by `[true, true]`. The full
machine encoding prepends the initial state index and transition count, separated by longer `true`
sequences.

The code of a machine has a row for every state and every tape symbol (`toBoolMachineData`), so
it determines the machine's behaviour, including what it writes on its halting step.

All the encodings are invertible and injective.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
-/

open Cslib.Turing SingleTapeTM

namespace DiagonaLean.Machines.Halt.Encoding

/-- A `SingleTapeTM` bundled with an explicit, computable encoding of its state type into `ℕ`.
An arbitrary `SingleTapeTM`'s state type only carries a `Fintype` instance, and turning that
into a concrete `Encodable` instance in general needs classical choice (`Fintype.equivFin`
extracts a bijection with `Fin n` out of a `Trunc`, which needs choice to pick a
representative). Bundling the encoding as data instead lets reductions built by composing
already-encodable pieces (e.g. explicit enum/product state types) stay computable. -/
structure EncodableTM (Symbol : Type) [Inhabited Symbol] [Fintype Symbol] extends
    SingleTapeTM Symbol where
  /-- A chosen encoding of the state type into `ℕ`. -/
  stateEncodable : Encodable State

/-- Encodes a natural number `n` as a unary string of `n` `false` bits. -/
def encodeNat (n : ℕ) : List Bool := List.replicate n false

/-- `encodeNat 0` is the empty string. -/
@[simp]
theorem encodeNat_zero : encodeNat 0 = [] := rfl

/-- `encodeNat (n + 1)` is `false` followed by `encodeNat n`. -/
@[simp]
theorem encodeNat_succ (n : ℕ) :
    encodeNat (n + 1) = false :: encodeNat n := by simp [encodeNat, List.replicate_succ]

/-- Decodes a unary string back to a natural number. Returns `none` if the string contains
any `true` bits. -/
def decodeNat (l : List Bool) : Option ℕ :=
  if l.all (· == false) then some l.length
  else none

/-- `decodeNat` inverts `encodeNat`. -/
@[simp]
private theorem decodeNat_encodeNat (n : ℕ) : decodeNat (encodeNat n) = some n := by
  simp [decodeNat, encodeNat, List.all_replicate, List.length_replicate]

/-- Encodes a pair of binary strings as a single string, separating them with `[true, true]`.
The pair is recovered from the string when `a` has no `true` bits, which `decodePair` assumes
(`encodePair_injective`), or when both first components are machine codes `encodeBoolTM tm`
(`encodePair_encodeBoolTM_inj`). -/
def encodePair (a b : List Bool) : List Bool :=
  a ++ [true, true] ++ b

/-- Decodes a pair of binary strings encoded by `encodePair`. -/
def decodePair (l : List Bool) : Option (List Bool × List Bool) :=
  let (a, rest) := l.span (· == false)
  match rest with
  | true :: true :: b => some (a, b)
  | _                 => none

/-- If `a` has no `true` bits, then splitting `encodePair a b` at its first `true` gives `a`
and `true :: true :: b`. -/
private theorem span_encodePair (a b : List Bool) (ha : ∀ x ∈ a, x = false) :
    (encodePair a b).span (· == false) = (a, true :: true :: b) := by
  have hp : ∀ x ∈ a, (x == false) = true := fun x hx => by simp [ha x hx]
  rw [List.span_eq_takeWhile_dropWhile, encodePair, List.append_assoc,
      List.takeWhile_append_of_pos hp, List.dropWhile_append_of_pos hp]
  simp

/-- If `a` has no `true` bits, then `decodePair` inverts `encodePair a b`. -/
@[simp]
private theorem decodePair_encodePair (a b : List Bool) (ha : ∀ x ∈ a, x = false) :
    decodePair (encodePair a b) = some (a, b) := by
  unfold decodePair
  rw [span_encodePair a b ha]

/-- `encodePair` is injective on pairs whose first component contains no `true` bits. -/
theorem encodePair_injective :
    Function.Injective
      (fun p : {a : List Bool // ∀ x ∈ a, x = false} × List Bool =>
        encodePair p.1.1 p.2) := by
  intro p q h
  have hp := decodePair_encodePair p.1.1 p.2 p.1.2
  have hq := decodePair_encodePair q.1.1 q.2 q.1.2
  simp only at h
  rw [h, hq, Option.some_inj, Prod.mk.injEq] at hp
  exact Prod.ext (Subtype.ext hp.1.symm) hp.2.symm

/-- Enumerates a binary string as a natural number via binary interpretation,
with a leading 1 bit to preserve leading zeros. -/
def enumeratedBinaryString (w : List Bool) : ℕ :=
  w.foldl (fun acc b => acc * 2 + if b then 1 else 0) 1

/-- Inverse of `enumeratedBinaryString`: recovers a binary string from its enumeration index. -/
def unenumeratedBinaryString (n : ℕ) : List Bool := ((Nat.bits n).reverse).tail

/-- Folding the binary interpretation from `k` equals `k * 2 ^ w.length` plus the fold from `0`.
-/
private theorem foldl_eq (w : List Bool) (k : ℕ) :
    w.foldl (fun acc b => acc * 2 + if b then 1 else 0) k =
    k * 2 ^ w.length +
      w.foldl (fun acc b => acc * 2 + if b then 1 else 0) 0 := by
  induction w generalizing k with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl, List.length_cons, zero_mul, zero_add]
    have ih' := ih (if hd then 1 else 0)
    specialize ih (k * 2 + if hd then 1 else 0)
    rw [ih, ih']
    ring

/-- Assigns a unary index to a head direction: `left ↦ 1`, `right ↦ 2`, `none ↦ 3`. -/
def dirIdx (d : Option Turing.Dir) : ℕ :=
  match d with
  | some Turing.Dir.left  => 1
  | some Turing.Dir.right => 2
  | none                  => 3

/-- Decodes a direction index back to a head direction. -/
def decodeDirIdx (n : ℕ) : Option (Option Turing.Dir) :=
 match n with
 | 1 => some (some Turing.Dir.left)
 | 2 => some (some Turing.Dir.right)
 | 3 => some none
 | _ => none

/-- `decodeDirIdx` inverts `dirIdx`. -/
@[simp]
private theorem decodeDirIdx_dirIdx (d : Option Turing.Dir) : decodeDirIdx (dirIdx d) = some d := by
  cases d with
  | none => rfl
  | some dir => cases dir with | left => rfl | right => rfl

/-- `dirIdx` is injective. -/
@[simp]
theorem dirIdx_injective : Function.Injective dirIdx := by
  intro d1 d2 h
  replace h := congr_arg decodeDirIdx h
  simpa using h

/-- Assigns a unary index to a tape symbol: `false ↦ 1`, `true ↦ 2`, `blank ↦ 3`. -/
def boolSymbolIdx (s : Option Bool) : ℕ :=
  match s with
  | some false => 1
  | some true  => 2
  | none       => 3

/-- Decodes a symbol index back to a tape symbol. -/
def decodeBoolSymbolIdx (n : ℕ) : Option (Option Bool) :=
  match n with
    | 1 => some (some false)
    | 2 => some (some true)
    | 3 => some none
    | _ => none

/-- `decodeBoolSymbolIdx` inverts `boolSymbolIdx`. -/
@[simp]
private theorem decodeBoolSymbolIdx_boolSymbolIdx (d : Option Bool) :
    decodeBoolSymbolIdx (boolSymbolIdx d) = some d := by
  cases d with
  | none => rfl
  | some b => cases b with | true => rfl | false => rfl

/-- `boolSymbolIdx` is injective. -/
@[simp]
theorem boolSymbolIdx_injective : Function.Injective boolSymbolIdx := by
  intro s1 s2 h
  replace h := congr_arg decodeBoolSymbolIdx h
  simpa using h

/-- Assigns a unary index to a state, via the machine's `Encodable tm.State` instance,
shifted up by one so that no state ever gets index `0`. -/
def boolStateIdx (tm : EncodableTM Bool)
    (q : tm.State) : ℕ :=
  letI := tm.stateEncodable
  Encodable.encode q + 1

/-- Decodes a state index back to a state of `tm`. -/
def decodeBoolStateIdx (tm : EncodableTM Bool)
    (n : ℕ) : Option tm.State :=
  letI := tm.stateEncodable
  Encodable.decode (n - 1)

/-- `decodeBoolStateIdx tm` inverts `boolStateIdx tm`. -/
@[simp]
private theorem decodeBoolStateIdx_boolStateIdx (tm : EncodableTM Bool)
    (q : tm.State) : decodeBoolStateIdx tm (boolStateIdx tm q) = some q := by
  simp [boolStateIdx, decodeBoolStateIdx]

/-- `boolStateIdx` is injective. -/
theorem boolStateIdx_injective (tm : EncodableTM Bool) :
    Function.Injective (boolStateIdx tm) := by
  intro q1 q2 h
  replace h := congr_arg (fun x => decodeBoolStateIdx tm x) h
  simpa using h

/-- Assigns a unary index to an optional successor state: `0` halts, and a state gets its
`boolStateIdx`, which is never `0`. -/
def optStateIdx (tm : EncodableTM Bool) : Option tm.State → ℕ
  | none => 0
  | some q => boolStateIdx tm q

/-- Decodes an optional successor state index. -/
def decodeOptStateIdx (tm : EncodableTM Bool) (n : ℕ) : Option (Option tm.State) :=
  if n = 0 then some none else (decodeBoolStateIdx tm n).map some

/-- `decodeOptStateIdx tm` inverts `optStateIdx tm`. -/
@[simp]
private theorem decodeOptStateIdx_optStateIdx (tm : EncodableTM Bool) (q : Option tm.State) :
    decodeOptStateIdx tm (optStateIdx tm q) = some q := by
  cases q with
  | none => rfl
  | some q =>
    simp only [optStateIdx, decodeOptStateIdx, decodeBoolStateIdx_boolStateIdx, Option.map_some]
    simp [boolStateIdx]

/-- `optStateIdx` is injective. -/
theorem optStateIdx_injective (tm : EncodableTM Bool) : Function.Injective (optStateIdx tm) := by
  intro q1 q2 h
  replace h := congr_arg (decodeOptStateIdx tm) h
  simpa using h

/-- A transition encoded as a 5-tuple of unary indices `(q, x, q', sym, dir)`. -/
abbrev TransitionTuple := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Encodes a single transition `δ(q, x) = (q', sym, dir)` as a `TransitionTuple`; `q' = none`
halts. -/
def encodeBoolTransition' (tm : EncodableTM Bool)
    (q : tm.State) (x : Option Bool)
    (stmt : SingleTapeTM.Stmt Bool) (q' : Option tm.State) : TransitionTuple :=
  (boolStateIdx tm q, boolSymbolIdx x, optStateIdx tm q',
   boolSymbolIdx stmt.symbol, dirIdx stmt.movement)

/-- Decodes a `TransitionTuple` back to a transition. -/
def decodeBoolTransition' (tm : EncodableTM Bool)
    (encoded : TransitionTuple) :
    Option (tm.State × Option Bool × Option tm.State × Option Bool × Option Turing.Dir) :=
  let (i, j, k, l, m) := encoded
  match decodeBoolStateIdx tm i, decodeBoolSymbolIdx j, decodeOptStateIdx tm k,
        decodeBoolSymbolIdx l, decodeDirIdx m with
  | some q, some x, some q', some sym, some dir => some (q, x, q', sym, dir)
  | _, _, _, _, _ => none

/-- `decodeBoolTransition' tm` inverts `encodeBoolTransition' tm`. -/
@[simp]
private theorem decodeBoolTransition'_encodeBoolTransition'
    (tm : EncodableTM Bool)
    (q : tm.State) (x : Option Bool) (stmt : SingleTapeTM.Stmt Bool) (q' : Option tm.State) :
    decodeBoolTransition' tm (encodeBoolTransition' tm q x stmt q') =
    some (q, x, q', stmt.symbol, stmt.movement) := by
  unfold encodeBoolTransition' decodeBoolTransition'
  simp only [decodeBoolStateIdx_boolStateIdx, decodeBoolSymbolIdx_boolSymbolIdx,
             decodeOptStateIdx_optStateIdx, decodeDirIdx_dirIdx]

/-- `encodeBoolTransition'` is injective in all five components. -/
theorem encodeBoolTransition'_injective
    (tm : EncodableTM Bool)
    (q1 q2 : tm.State) (x1 x2 : Option Bool)
    (stmt1 stmt2 : SingleTapeTM.Stmt Bool) (q'1 q'2 : Option tm.State)
    (h : encodeBoolTransition' tm q1 x1 stmt1 q'1 = encodeBoolTransition' tm q2 x2 stmt2 q'2) :
    q1 = q2 ∧ x1 = x2 ∧ stmt1 = stmt2 ∧ q'1 = q'2 := by
  have h_decode := congr_arg (decodeBoolTransition' tm) h
  simp only [decodeBoolTransition'_encodeBoolTransition'] at h_decode
  injection h_decode with h_eq
  simp only [Prod.mk.injEq] at h_eq
  rcases h_eq with ⟨hq, hx, hq', hsym, hmov⟩
  cases stmt1; cases stmt2; simp_all

/-- Flattens a `TransitionTuple` to a binary string: five unary fields separated by `[true]`. -/
def flattenTransition (t : TransitionTuple) : List Bool :=
  let (i, j, k, l, m) := t
  encodeNat i ++ [true] ++ encodeNat j ++ [true] ++ encodeNat k ++ [true] ++
  encodeNat l ++ [true] ++ encodeNat m

/-- Reads a single `true`-terminated unary field off the front of a binary string,
returning the decoded number and the remaining string. -/
def readField : List Bool → Option (ℕ × List Bool)
  | []            => none
  | true :: rest  => some (0, rest)
  | false :: rest => (readField rest).map (fun p => (p.1 + 1, p.2))

/-- `readField` reads `n` off `encodeNat n ++ true :: rest` and leaves `rest`. -/
private theorem readField_append (n : ℕ) (rest : List Bool) :
    readField (encodeNat n ++ true :: rest) = some (n, rest) := by
  induction n with
  | zero => simp [readField]
  | succ n ih => simp [encodeNat_succ, readField, ih]

/-- Reads the last unary field of a transition, which has no terminating `true` bit.
Stops at the first `true` (or end of string) without consuming it. -/
def readLastField : List Bool → ℕ × List Bool
  | []            => (0, [])
  | false :: rest => let (n, l) := readLastField rest; (n + 1, l)
  | true :: rest  => (0, true :: rest)

/-- `readLastField` reads `n` off `encodeNat n` and leaves the empty string. -/
private theorem readLastField_encodeNat (n : ℕ) : readLastField (encodeNat n) = (n, []) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeNat_succ, readLastField, ih]

/-- `readLastField` reads `n` off `encodeNat n ++ true :: rest` and leaves `true :: rest`. -/
private theorem readLastField_encodeNat_true (n : ℕ) (rest : List Bool) :
    readLastField (encodeNat n ++ true :: rest) = (n, true :: rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeNat_succ, readLastField, ih]

/-- A transition record `(q, x, q', sym, dir)` for a `Bool`-tape TM; `q' = none` halts. -/
abbrev BoolTransData (tm : EncodableTM Bool) :=
  tm.State × Option Bool × Option tm.State × Option Bool × Option Turing.Dir

/-- Encodes a single transition to a binary string via `flattenTransition`. -/
def encodeBoolTransition (tm : EncodableTM Bool)
    (q : tm.State) (x : Option Bool) (stmt : SingleTapeTM.Stmt Bool) (q' : Option tm.State) :
    List Bool :=
  flattenTransition (encodeBoolTransition' tm q x stmt q')

/-- Decodes a binary string to a transition record and the remaining string. -/
def decodeBoolTransition (tm : EncodableTM Bool)
    (l : List Bool) : Option (BoolTransData tm × List Bool) := do
  let (i, l) ← readField l
  let (j, l) ← readField l
  let (k, l) ← readField l
  let (lIdx, l) ← readField l
  let (m, l) := readLastField l
  let q ← decodeBoolStateIdx tm i
  let x ← decodeBoolSymbolIdx j
  let q' ← decodeOptStateIdx tm k
  let sym ← decodeBoolSymbolIdx lIdx
  let dir ← decodeDirIdx m
  some ((q, x, q', sym, dir), l)

/-- `decodeBoolTransition tm` inverts `encodeBoolTransition tm` and leaves the empty string. -/
@[simp]
private theorem decodeBoolTransition_nil (tm : EncodableTM Bool)
    (q : tm.State) (x : Option Bool) (stmt : SingleTapeTM.Stmt Bool) (q' : Option tm.State) :
    decodeBoolTransition tm (encodeBoolTransition tm q x stmt q') =
      some ((q, x, q', stmt.symbol, stmt.movement), []) := by
  cases stmt
  unfold encodeBoolTransition decodeBoolTransition encodeBoolTransition' flattenTransition
  simp [List.append_assoc, List.cons_append, List.nil_append, readField_append,
        readLastField_encodeNat, decodeBoolStateIdx_boolStateIdx, decodeOptStateIdx_optStateIdx,
        decodeBoolSymbolIdx_boolSymbolIdx, decodeDirIdx_dirIdx, bind]

/-- `decodeBoolTransition tm` reads a transition off `encodeBoolTransition tm q x stmt q' ++
true :: rest` and leaves `true :: rest`. -/
@[simp]
private theorem decodeBoolTransition_true (tm : EncodableTM Bool)
    (q : tm.State) (x : Option Bool) (stmt : SingleTapeTM.Stmt Bool) (q' : Option tm.State)
    (rest : List Bool) :
    decodeBoolTransition tm (encodeBoolTransition tm q x stmt q' ++ true :: rest) =
      some ((q, x, q', stmt.symbol, stmt.movement), true :: rest) := by
  cases stmt
  unfold encodeBoolTransition decodeBoolTransition encodeBoolTransition' flattenTransition
  simp [List.append_assoc, List.cons_append, List.nil_append, readField_append,
        readLastField_encodeNat_true, decodeBoolStateIdx_boolStateIdx,
        decodeOptStateIdx_optStateIdx,
        decodeBoolSymbolIdx_boolSymbolIdx, decodeDirIdx_dirIdx, bind]

/-- Encodes a list of transition records as a binary string,
separating adjacent transitions with `[true, true]`. -/
def encodeBoolTr (tm : EncodableTM Bool) :
    List (BoolTransData tm) → List Bool
  | []      => []
  | [t]     => encodeBoolTransition tm t.1 t.2.1 ⟨t.2.2.2.1, t.2.2.2.2⟩ t.2.2.1
  | t :: t' :: ts =>
      encodeBoolTransition tm t.1 t.2.1 ⟨t.2.2.2.1, t.2.2.2.2⟩ t.2.2.1
        ++ [true, true] ++ encodeBoolTr tm (t' :: ts)

/-- Decodes up to `fuel` transition records from a binary string. -/
def decodeBoolTr (tm : EncodableTM Bool) :
    ℕ → List Bool → Option (List (BoolTransData tm) × List Bool)
  | 0, l => some ([], l)
  | fuel + 1, l => do
      let (t, l) ← decodeBoolTransition tm l
      match l with
      | true :: true :: l =>
          let (ts, rest) ← decodeBoolTr tm fuel l
          some (t :: ts, rest)
      | _ => some ([t], l)

/-- With fuel `ts.length`, `decodeBoolTr tm` inverts `encodeBoolTr tm` on `ts`. -/
@[simp]
private theorem decodeBoolTr_encodeBoolTr (tm : EncodableTM Bool)
    (ts : List (BoolTransData tm)) :
    decodeBoolTr tm ts.length (encodeBoolTr tm ts) = some (ts, []) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      obtain ⟨q, x, q', sym, dir⟩ := t
      cases ts with
      | nil =>
          unfold encodeBoolTr decodeBoolTr
          simp [decodeBoolTransition_nil]
      | cons t' ts' =>
          simp only [List.length]
          unfold encodeBoolTr decodeBoolTr
          simp only [List.append_assoc, List.length_cons] at *
          simp [bind, ih]

/-- The data needed to encode a `Bool`-tape TM: its initial state and transition table. -/
abbrev BoolMachineData (tm : EncodableTM Bool) :=
  tm.State × List (BoolTransData tm)

/-- Encodes a `BoolMachineData` record as a binary string. The format is:
`unary(q₀) ++ [true,true,true] ++ unary(n) ++ [true,true,true,true] ++ transitions`. -/
def encodeBoolTMData (tm : EncodableTM Bool)
    (md : BoolMachineData tm) : List Bool :=
  encodeNat (boolStateIdx tm md.1) ++ [true, true, true] ++
  encodeNat md.2.length ++ [true, true, true, true] ++
  encodeBoolTr tm md.2

/-- Decodes a binary string back to a `BoolMachineData` record. -/
def decodeBoolTMData (tm : EncodableTM Bool)
    (l : List Bool) : Option (BoolMachineData tm) := do
  let (i, l) ← readField l
  match l with
  | true :: true :: l =>
      let (n, l) ← readField l
      match l with
      | true :: true :: true :: l =>
          let q ← decodeBoolStateIdx tm i
          let (ts, _) ← decodeBoolTr tm n l
          some (q, ts)
      | _ => none
  | _ => none

/-- `decodeBoolTMData tm` inverts `encodeBoolTMData tm`. -/
@[simp]
private theorem decodeBoolTMData_encodeBoolTMData (tm : EncodableTM Bool)
    (md : BoolMachineData tm) :
    decodeBoolTMData tm (encodeBoolTMData tm md) = some md := by
  rcases md with ⟨q, ts⟩
  unfold encodeBoolTMData decodeBoolTMData
  simp [List.append_assoc, List.cons_append, List.nil_append,
        readField_append, decodeBoolStateIdx_boolStateIdx,
        decodeBoolTr_encodeBoolTr, bind]

/-- `encodeBoolTMData` is injective: distinct machine data records produce distinct encodings. -/
theorem encodeBoolTMData_injective (tm : EncodableTM Bool) :
    Function.Injective (encodeBoolTMData tm) := by
  intro md1 md2 h
  have := congr_arg (decodeBoolTMData tm) h
  simpa using this

end DiagonaLean.Machines.Halt.Encoding

namespace Cslib.Turing.SingleTapeTM

open DiagonaLean.Machines.Halt.Encoding

/-- Enumerates all states of `tm` computably from a supplied `Encodable tm.State` instance:
bounds the search by the largest `encode` value among `tm.State`'s (finitely many) elements
(computable via `Finset.sup`, unlike `Finset.toList`, which needs `Classical.choice`
(`Quot.out`) to pick a canonical list representative for the underlying permutation quotient),
then decodes every index up to that bound. Since `encode` is injective and `decode` inverts it
(`Encodable.encodek`), this recovers every state. -/
def statesList (tm : EncodableTM Bool) : List tm.State :=
  letI := tm.stateFintype
  letI := tm.stateEncodable
  (List.range (Finset.univ.sup (Encodable.encode : tm.State → ℕ) + 1)).filterMap Encodable.decode

/-- Extracts the `BoolMachineData` of a TM: its initial state paired with its transition on
every state (via `statesList`) and tape symbol, halting ones included, so that the code records
what the machine writes and how it moves on its halting step. -/
def toBoolMachineData (tm : EncodableTM Bool) :
    BoolMachineData tm :=
  (tm.q₀,
   (statesList tm ×ˢ [none, some false, some true]).map
     fun qx : tm.State × Option Bool =>
       ((qx.1, qx.2, (tm.tr qx.1 qx.2).2, (tm.tr qx.1 qx.2).1.symbol,
         (tm.tr qx.1 qx.2).1.movement) : BoolTransData tm))

end Cslib.Turing.SingleTapeTM

namespace DiagonaLean.Machines.Halt.Encoding

/-- Encodes a `Bool`-tape TM as a binary string by encoding its `toBoolMachineData`. -/
def encodeBoolTM (tm : EncodableTM Bool) :
    List Bool :=
  encodeBoolTMData tm (toBoolMachineData tm)

/-- Skips one transition, five unary fields as written by `flattenTransition`, off the front
of a binary string and returns the remaining string. -/
def skipTransition (l : List Bool) : Option (List Bool) := do
  let (_, l) ← readField l
  let (_, l) ← readField l
  let (_, l) ← readField l
  let (_, l) ← readField l
  some (readLastField l).2

/-- `skipTransition` skips `flattenTransition t` off `flattenTransition t ++ true :: rest` and
leaves `true :: rest`. -/
theorem skipTransition_flattenTransition (t : TransitionTuple) (rest : List Bool) :
    skipTransition (flattenTransition t ++ true :: rest) = some (true :: rest) := by
  obtain ⟨i, j, k, l, m⟩ := t
  simp [skipTransition, flattenTransition, List.append_assoc, readField_append,
    readLastField_encodeNat_true, bind]

/-- Skips `n` transitions separated by `[true, true]`, as written by `encodeBoolTr`, off the
front of a binary string and returns the remaining string. -/
def skipTr : ℕ → List Bool → Option (List Bool)
  | 0, l => some l
  | 1, l => skipTransition l
  | n + 2, l => (skipTransition l).bind fun l =>
      match l with
      | true :: true :: l => skipTr (n + 1) l
      | _ => none

/-- `skipTr ts.length` skips `encodeBoolTr tm ts` off `encodeBoolTr tm ts ++ true :: rest` and
leaves `true :: rest`. -/
theorem skipTr_encodeBoolTr (tm : EncodableTM Bool) (ts : List (BoolTransData tm))
    (rest : List Bool) :
    skipTr ts.length (encodeBoolTr tm ts ++ true :: rest) = some (true :: rest) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      cases ts with
      | nil =>
          simp only [encodeBoolTr, List.length_singleton, skipTr, encodeBoolTransition]
          exact skipTransition_flattenTransition _ rest
      | cons t' ts' =>
          simp only [List.length_cons] at ih ⊢
          simp only [encodeBoolTr, List.append_assoc, List.cons_append, List.nil_append,
            skipTr, encodeBoolTransition] at ih ⊢
          rw [skipTransition_flattenTransition]
          exact ih

/-- Skips the code of a machine, as written by `encodeBoolTMData`, off the front of a binary
string and returns the remaining string. It reads the initial-state field and the transition
count `n`, then skips `n` transitions, so it does not depend on the machine's state type. -/
def skipCode (l : List Bool) : Option (List Bool) := do
  let (_, l) ← readField l
  match l with
  | true :: true :: l =>
      let (n, l) ← readField l
      match l with
      | true :: true :: true :: l => skipTr n l
      | _ => none
  | _ => none

/-- `skipCode` skips `encodeBoolTMData tm md` off `encodeBoolTMData tm md ++ true :: rest` and
leaves `true :: rest`. -/
theorem skipCode_encodeBoolTMData (tm : EncodableTM Bool) (md : BoolMachineData tm)
    (rest : List Bool) :
    skipCode (encodeBoolTMData tm md ++ true :: rest) = some (true :: rest) := by
  obtain ⟨q, ts⟩ := md
  simp [skipCode, encodeBoolTMData, List.append_assoc, readField_append, bind,
    skipTr_encodeBoolTr]

/-- `skipCode` skips `encodeBoolTM tm` off `encodeBoolTM tm ++ true :: rest` and leaves
`true :: rest`. -/
theorem skipCode_encodeBoolTM (tm : EncodableTM Bool) (rest : List Bool) :
    skipCode (encodeBoolTM tm ++ true :: rest) = some (true :: rest) :=
  skipCode_encodeBoolTMData tm _ rest

/-- If `encodePair (encodeBoolTM tm₁) w₁ = encodePair (encodeBoolTM tm₂) w₂`, then the two
codes are equal and the two inputs are equal, for machines of possibly different state types.
-/
theorem encodePair_encodeBoolTM_inj {tm₁ tm₂ : EncodableTM Bool} {w₁ w₂ : List Bool}
    (h : encodePair (encodeBoolTM tm₁) w₁ = encodePair (encodeBoolTM tm₂) w₂) :
    encodeBoolTM tm₁ = encodeBoolTM tm₂ ∧ w₁ = w₂ := by
  simp only [encodePair, List.append_assoc, List.cons_append, List.nil_append] at h
  have hw : true :: true :: w₁ = true :: true :: w₂ := by
    have h' := congr_arg skipCode h
    rwa [skipCode_encodeBoolTM, skipCode_encodeBoolTM, Option.some_inj] at h'
  rw [hw] at h
  exact ⟨List.append_cancel_right h, by simpa using hw⟩

end DiagonaLean.Machines.Halt.Encoding
