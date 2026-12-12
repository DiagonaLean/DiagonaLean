/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH, Claude Sonnet
-/
module

public import DiagonaLean.Machines.TwoCounter.Basic
public import DiagonaLean.Foundations.Computability.DerivePrimcodable

@[expose] public section

/-! # Coding two-counter machines

Instructions and configurations are `Primcodable`.
-/

derive_primcodable DiagonaLean.Machines.TwoCounter.Instruction

namespace DiagonaLean.Machines.TwoCounter

/-- A configuration is a pair of an address and the counter values. -/
def Config.equivProd : Config ≃ ℕ × (Counter → ℕ) where
  toFun s := (s.address, s.counters)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Config := Primcodable.ofEquiv _ Config.equivProd

/-- The address of a configuration is primitive recursive. -/
@[fun_prop] theorem address_prim : Primrec Config.address :=
  Primrec.fst.comp (Primrec.of_equiv (e := Config.equivProd))

/-- The counters of a configuration are primitive recursive. -/
@[fun_prop] theorem counters_prim : Primrec Config.counters :=
  Primrec.snd.comp (Primrec.of_equiv (e := Config.equivProd))

/-- Reading a counter of a configuration is primitive recursive. -/
@[fun_prop] theorem counter_prim {α : Type} [Primcodable α] {f : α → Config} {c : α → Counter}
    (hf : Primrec f) (hc : Primrec c) : Primrec fun x => (f x).counters (c x) :=
  Primrec.fin_app.comp (counters_prim.comp hf) hc

/-- A configuration built from a primitive recursive address and counters is primitive
recursive. -/
@[fun_prop] theorem config_mk_prim {α : Type} [Primcodable α] {f : α → ℕ} {g : α → Counter → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => (⟨f x, g x⟩ : Config) :=
  (Primrec.of_equiv_symm (e := Config.equivProd)).comp (hf.pair hg)

/-- Setting one counter is primitive recursive. -/
@[fun_prop] theorem update_counters_prim :
    Primrec fun x : (Counter → ℕ) × Counter × ℕ => Function.update x.1 x.2.1 x.2.2 :=
  Primrec.fin_curry.2 <| (Primrec.ite
    (Primrec.eq.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.fin_app.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun _ => by
      simp [Function.update_apply]

end DiagonaLean.Machines.TwoCounter
