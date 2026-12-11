/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.CFGame.Basic
public import DiagonaLean.Foundations.Computability.RegularExpression

@[expose] public section

/-! # Coding context-free games

A game is coded as the pair of its rules and its target (`Game.equivProd`), so games are
`Primcodable` and building one from primitive recursive rules and target is primitive recursive
(`Game.primrec_mk`).

## Main statements

* `Game.primrec_mk`: the constructor of games is primitive recursive.
-/

namespace DiagonaLean.Games.CFGame

variable {α : Type}

/-- A game is a pair of rules and target. -/
def Game.equivProd : Game α ≃ Rules α × RegularExpression α where
  toFun G := (G.rules, G.target)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Primcodable α] : Primcodable (Game α) := Primcodable.ofEquiv _ Game.equivProd

/-- A game built from primitive recursive rules and target is primitive recursive. -/
@[fun_prop] theorem Game.primrec_mk [Primcodable α] {β : Type} [Primcodable β] {f : β → Rules α}
    {g : β → RegularExpression α} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => (⟨f x, g x⟩ : Game α) :=
  (Primrec.of_equiv_symm (e := Game.equivProd)).comp (hf.pair hg)

end DiagonaLean.Games.CFGame
