/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.DerivePrimcodable

@[expose] public section

/-! # Encodings of types of Lean's core library

Mathlib gives no `Primcodable` instance for some types that definitions use: comparison results,
characters, strings, arrays, exceptions, and the states of `for` loops. This file gives them, with
`fun_prop` lemmas for the basic operations. Integers are in `IntCases.lean`.

## Main statements

* `Primcodable` for `Ordering`, `Except`, `ForInStep`, `MProd` (by `derive_primcodable`), `Char`,
  `String` and `Array`.
* `forIn_id_eq`: a `for` loop over a list in `Id.run do`, also with `break`, as a fold.
-/

universe u

derive_primcodable Ordering
derive_primcodable Except
derive_primcodable ForInStep

/-- Pairs of loop variables are pairs. -/
def DiagonaLean.Foundations.Computability.mprodEquiv {α β : Type u} : MProd α β ≃ α × β where
  toFun p := (p.1, p.2)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pairs of loop variables are encoded as pairs. -/
instance instPrimcodableMProd {α β : Type u} [Primcodable α] [Primcodable β] :
    Primcodable (MProd α β) :=
  Primcodable.ofEquiv _ DiagonaLean.Foundations.Computability.mprodEquiv

open DiagonaLean.Foundations.Computability in
/-- Definition by the components of a pair of loop variables. -/
theorem MProd.primrec_of_eqns {α β : Type u} {P σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable P] [Primcodable σ] {f : P → MProd α β → σ} (s : P → α → β → σ)
    (h : ∀ p a b, f p ⟨a, b⟩ = s p a b) (hs : Primrec fun q : P × α × β => s q.1 q.2.1 q.2.2) :
    Primrec₂ f := by
  have h₁ : Primrec fun q : P × MProd α β => mprodEquiv q.2 :=
    (Primrec.of_equiv (e := mprodEquiv)).comp Primrec.snd
  have h₂ : Primrec fun q : P × MProd α β => (q.1, mprodEquiv q.2) := by fun_prop
  exact (hs.comp h₂).of_eq fun q => (h q.1 q.2.1 q.2.2).symm

namespace DiagonaLean.Foundations.Computability

variable {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

/-- The numbers of characters, as a primitive recursive predicate. -/
theorem isValidChar_primrec : PrimrecPred Nat.isValidChar := by
  unfold Nat.isValidChar
  fun_prop

/-- Characters are the numbers of characters. -/
def charEquiv : Char ≃ {n : ℕ // n.isValidChar} where
  toFun c := ⟨c.toNat, c.valid⟩
  invFun n := Char.ofNatAux n.1 n.2
  left_inv c := by
    apply Char.ext
    apply UInt32.toNat_inj.1
    rfl
  right_inv n := by
    apply Subtype.ext
    rfl

/-- Characters are encoded by their numbers. -/
instance instPrimcodableChar : Primcodable Char :=
  haveI := Primcodable.subtype isValidChar_primrec
  Primcodable.ofEquiv _ charEquiv

/-- The number of a character is primitive recursive. -/
@[fun_prop] theorem prim_charToNat {f : α → Char} (hf : Primrec f) :
    Primrec fun x => (f x).toNat := by
  let := Primcodable.subtype isValidChar_primrec
  exact (Primrec.subtype_val.comp (Primrec.of_equiv (e := charEquiv))).comp hf

/-- Strings are lists of characters. -/
def stringEquiv : String ≃ List Char where
  toFun := String.toList
  invFun := String.ofList
  left_inv _ := String.ofList_toList
  right_inv _ := String.toList_ofList

/-- Strings are encoded by their lists of characters. -/
instance instPrimcodableString : Primcodable String := Primcodable.ofEquiv _ stringEquiv

/-- The list of characters of a string is primitive recursive. -/
@[fun_prop] theorem prim_stringToList {f : α → String} (hf : Primrec f) :
    Primrec fun x => (f x).toList := (Primrec.of_equiv (e := stringEquiv)).comp hf

/-- The string of a list of characters is primitive recursive. -/
@[fun_prop] theorem prim_stringOfList {f : α → List Char} (hf : Primrec f) :
    Primrec fun x => String.ofList (f x) := (Primrec.of_equiv_symm (e := stringEquiv)).comp hf

/-- The length of a string is primitive recursive. -/
@[fun_prop] theorem prim_stringLength {f : α → String} (hf : Primrec f) :
    Primrec fun x => (f x).length := by
  have : Primrec fun x => (f x).toList.length := by fun_prop
  exact this.of_eq fun x => String.length_toList

/-- Concatenation of strings is primitive recursive. -/
@[fun_prop] theorem prim_stringAppend {f g : α → String} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x ++ g x := by
  have : Primrec fun x => String.ofList ((f x).toList ++ (g x).toList) := by fun_prop
  exact this.of_eq fun x => by simp

/-- Adding a character to a string is primitive recursive. -/
@[fun_prop] theorem prim_stringPush {f : α → String} {g : α → Char} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun x => (f x).push (g x) := by
  have : Primrec fun x => String.ofList ((f x).toList ++ [g x]) := by fun_prop
  exact this.of_eq fun x => by apply String.toList_injective; simp

/-- Arrays are lists. -/
def arrayEquiv : Array β ≃ List β where
  toFun := Array.toList
  invFun := List.toArray
  left_inv _ := rfl
  right_inv _ := rfl

/-- Arrays are encoded by their lists. -/
instance instPrimcodableArray : Primcodable (Array β) := Primcodable.ofEquiv _ arrayEquiv

/-- The list of an array is primitive recursive. -/
@[fun_prop] theorem prim_arrayToList {f : α → Array β} (hf : Primrec f) :
    Primrec fun x => (f x).toList := (Primrec.of_equiv (e := arrayEquiv)).comp hf

/-- The array of a list is primitive recursive. -/
@[fun_prop] theorem prim_listToArray {f : α → List β} (hf : Primrec f) :
    Primrec fun x => (f x).toArray := (Primrec.of_equiv_symm (e := arrayEquiv)).comp hf

/-- A pair of loop variables is primitive recursive if its components are. -/
@[fun_prop] theorem prim_mprodMk {β γ : Type u} [Primcodable β] [Primcodable γ]
    {f : α → β} {g : α → γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => (⟨f x, g x⟩ : MProd β γ) :=
  (Primrec.of_equiv_symm (e := mprodEquiv)).comp (hf.pair hg)

/-- The first loop variable is primitive recursive. -/
@[fun_prop] theorem prim_mprodFst {β γ : Type u} [Primcodable β] [Primcodable γ]
    {f : α → MProd β γ} (hf : Primrec f) :
    Primrec fun x => (f x).fst :=
  Primrec.fst.comp ((Primrec.of_equiv (e := mprodEquiv)).comp hf)

/-- The second loop variable is primitive recursive. -/
@[fun_prop] theorem prim_mprodSnd {β γ : Type u} [Primcodable β] [Primcodable γ]
    {f : α → MProd β γ} (hf : Primrec f) :
    Primrec fun x => (f x).snd :=
  Primrec.snd.comp ((Primrec.of_equiv (e := mprodEquiv)).comp hf)

/-- The size of an array is primitive recursive. -/
@[fun_prop] theorem prim_arraySize {f : α → Array β} (hf : Primrec f) :
    Primrec fun x => (f x).size := by
  have : Primrec fun x => (f x).toList.length := by fun_prop
  exact this.of_eq fun x => Array.length_toList

/-- Adding an entry to an array is primitive recursive. -/
@[fun_prop] theorem prim_arrayPush {f : α → Array β} {g : α → β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun x => (f x).push (g x) := by
  have : Primrec fun x => ((f x).toList ++ [g x]).toArray := by fun_prop
  exact this.of_eq fun x => Array.toList_inj.1 (by simp)

/-- Concatenation of arrays is primitive recursive. -/
@[fun_prop] theorem prim_arrayAppend {f g : α → Array β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x ++ g x := by
  have : Primrec fun x => ((f x).toList ++ (g x).toList).toArray := by fun_prop
  exact this.of_eq fun x => by simp

/-- A lookup in an array is primitive recursive. -/
@[fun_prop] theorem prim_arrayGetElem? {f : α → Array β} {g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun x => (f x)[g x]? := by
  have : Primrec fun x => (f x).toList[g x]? := by fun_prop
  exact this.of_eq fun x => Array.getElem?_toList

/-- Mapping an array is primitive recursive. -/
@[fun_prop] theorem prim_arrayMap {f : α → Array β} {g : α → β → σ} (hf : Primrec f)
    (hg : Primrec fun p : α × β => g p.1 p.2) : Primrec fun x => (f x).map (g x) := by
  have : Primrec fun x => ((f x).toList.map (g x)).toArray := by fun_prop
  exact this.of_eq fun x => Array.toList_inj.1 (by simp)

/-- A comparison of numbers is primitive recursive. -/
@[fun_prop] theorem prim_natCompare {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => compare (f x) (g x) := by
  have : Primrec fun x => if f x < g x then Ordering.lt else
      if f x = g x then Ordering.eq else Ordering.gt := by fun_prop
  exact this.of_eq fun x => by simp [compare, compareOfLessAndEq]

/-- A `for` loop over a list in `Id.run do`: a fold whose state says whether the loop has stopped.
-/
theorem forIn_id_eq {α β : Type*} (l : List α) (b : β) (f : α → β → Id (ForInStep β)) :
    (forIn l b f : Id β).run = (l.foldl (fun (p : Bool × β) a => if p.1 then p else
      match (f a p.2).run with
      | .done b => (true, b)
      | .yield b => (false, b)) (false, b)).2 := by
  have stop : ∀ (l : List α) (b : β), (l.foldl (fun (p : Bool × β) a => if p.1 then p else
      match (f a p.2).run with
      | .done b => (true, b)
      | .yield b => (false, b)) (true, b)) = (true, b) := by
    intro l b
    induction l with
    | nil => rfl
    | cons a l ih => simpa using ih
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.foldl_cons]
    cases h : (f a b).run with
    | done c =>
      have h' : f a b = pure (.done c) := h
      simp [h', stop]
    | yield c =>
      have h' : f a b = pure (.yield c) := h
      simp [h', ih]

/-- The value of a choice in `Id`. -/
theorem id_run_ite {α : Type*} {c : Prop} [Decidable c] (x y : Id α) :
    (if c then x else y).run = if c then x.run else y.run := by
  split <;> rfl

end DiagonaLean.Foundations.Computability
