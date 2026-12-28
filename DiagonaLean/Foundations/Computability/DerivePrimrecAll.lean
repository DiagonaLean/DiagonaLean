/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.DerivePrimcodable
public import DiagonaLean.Foundations.Computability.DerivePrimrec
public import DiagonaLean.Foundations.Computability.PrimrecAuto

public meta section

/-! # `derive_primrec_all`: a definition and its types, at once

`derive_primrec_all f` proves that `f` is primitive recursive with nothing prepared:

1. it finds the types that `f` and the definitions it is built from use, and derives the
   `Primcodable` instance of each that has none, the types of the fields first
   (`derive_primcodable`);
2. it states the `fun_prop` lemma of `f`, as `derive_primrec` does, under the name `f_prim`, with
   `[Primcodable α]` for each type parameter `α` of `f`;
3. it proves the lemma by `primrec_auto`.

A tactic cannot do this: the statement `Primrec f` needs the instances. What cannot be derived or
proved is reported: a type that `derive_primcodable` does not support by its error, and a part of
`f` without a rule as an unsolved goal. A type with a function as a field has no encoding and is
left out; if `f` needs it as data, the statement fails with the missing instance.

```lean
inductive Cmd where
  | push (n : ℕ)
  | add

structure Machine where
  code : List Cmd
  stack : List ℕ

def step (m : Machine) : Machine := …

derive_primrec_all step
#check step_prim  -- Primrec fun x => step x
```

The command builds syntax and elaborates it with `elabCommand`, like the two commands it uses, so
the kernel checks every declaration as if written by hand. -/

namespace DiagonaLean.Foundations.Computability.DerivePrimrecAll

open Lean Elab Command Meta DerivePrimrec

/-- The inductive types of the library and its users that occur in `f` and in the definitions it is
built from, and those of their fields, which come first. -/
def typesOf (f : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let isCore (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => Auto.coreRoots.contains env.header.moduleNames[i.toNat]!.getRoot
    | none => false
  let mut todo := #[f]
  let mut seen : NameSet := {}
  let mut found : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | continue
    match c with
    | .inductInfo ii =>
      unless isCore n || ii.type.getForallBody.isProp || isClass env n do found := found.push n
    | .ctorInfo ci => todo := todo.push ci.induct
    | .recInfo _ => todo := todo.push n.getPrefix
    | .defnInfo d =>
      if isCore n || (← isProp c.type) then continue
      todo := todo ++ c.type.getUsedConstants
      -- the equations of a recursive definition show its calls as written
      let body ← match ← getUnfoldEqnFor? n (nonRec := true) with
        | some e => pure (← getConstInfo e).type
        | none => pure d.value
      todo := todo ++ body.getUsedConstants
    | _ => continue
  -- the types of the fields first
  let mut order : Array Name := #[]
  for T in found do order ← visit isCore T order
  return order
where
  /-- `T` after the types of its fields. -/
  visit (isCore : Name → Bool) (T : Name) (order : Array Name) : MetaM (Array Name) := do
    let rec go (fuel : ℕ) (path : List Name) (T : Name) (order : Array Name) :
        MetaM (Array Name) := do
      match fuel with
      | 0 => return order
      | fuel + 1 =>
        if order.contains T || path.contains T || isCore T then return order
        let some (.inductInfo ii) := (← getEnv).find? T | return order
        let mut order := order
        for c in ii.ctors do
          for n in (← getConstInfoCtor c).type.getUsedConstants do
            if n != T then
              -- through abbreviations
              let ns ← match (← getEnv).find? n with
                | some (.defnInfo d) => pure d.value.getUsedConstants
                | _ => pure #[n]
              for n in ns do order ← go fuel (T :: path) n order
        return order.push T
    go 64 [] T order

/-- What to do with a type. -/
inductive Status where
  /-- It has an instance. -/
  | done
  /-- An instance is to be derived. -/
  | derive
  /-- It has a field that is a function or a proposition's proof, so it is not data. -/
  | notData

/-- Whether `T` has a `Primcodable` instance, or can have one. -/
def status (T : Name) : MetaM Status := do
  let info ← getConstInfoInduct T
  forallTelescope info.type fun ps _ => do
    let rec withInsts (qs : List Expr) (k : MetaM Status) : MetaM Status := do
      match qs with
      | [] => k
      | q :: qs =>
        if (← inferType q).isSort then
          withLocalDecl `inst .instImplicit (← mkAppM ``Primcodable #[q]) fun _ => withInsts qs k
        else withInsts qs k
    withInsts ps.toList do
      let ty := mkAppN (mkConst T (info.levelParams.map mkLevelParam)) ps
      let goal ← try mkAppM ``Primcodable #[ty] catch _ => return .notData
      if (← synthInstance? goal).isSome then return .done
      for c in info.ctors do
        let cty ← inferType (mkAppN (mkConst c (info.levelParams.map mkLevelParam)) ps)
        let ok ← forallTelescope cty fun xs _ => xs.allM fun x => do
          let t ← whnfR (← inferType x)
          return !t.isForall && !t.isSort
        unless ok do return .notData
      return .derive

/-- `derive_primrec_all f` derives the `Primcodable` instances that `f` needs, and states, proves
and registers the uncurried `fun_prop` lemma of `f`; see the module docstring. Extra binders after
`f` are added to the lemma. -/
elab (name := derivePrimrecAll) "derive_primrec_all " id:ident extra:(ppSpace bracketedBinder)* :
    command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  -- the types
  for T in ← liftTermElabM (typesOf f) do
    if let .derive ← liftTermElabM (status T) then
      elabCommand (← `(command| derive_primcodable $(mkCIdentFrom id T)))
      if (← get).messages.hasErrors then
        throwErrorAt id "derive_primrec_all: no `Primcodable` instance for `{T}`, which `{f}` uses"
  -- the lemma
  let { binders, tys, names, named, fns } ← readArgs f
  let n := tys.size
  -- `[Primcodable α]` for the type parameters that have none
  let params ← liftTermElabM do
    forallTelescope (← getConstInfo f).type fun xs _ => do
      let insts ← xs.filterMapM fun x => do
        let t ← inferType x
        return if t.isAppOfArity ``Primcodable 1 then some t.appArg! else none
      xs.filterMapM fun x => do
        let d ← x.fvarId!.getDecl
        return if d.type.isSort && !d.type.isProp && d.binderInfo != .default &&
          !insts.contains x then some d.userName else none
  let auto ← params.mapM fun p => `(bracketedBinder| [Primcodable $(mkIdent p)])
  withRef id do
    let univs := ((← getConstInfo f).levelParams.filter
      (!(← getScope).levelNames.contains ·)).toArray.map mkIdent
    let namedArgs ← named.mapM fun m =>
      `(Lean.Parser.Term.namedArgument| ($(mkIdent m) := $(mkIdent m)))
    let fI := mkCIdent f
    let fName := privateToUserName f
    let thm := mkIdent (`_root_ ++ fName.appendAfter "_prim")
    let doc := s!"`{fName}` is primitive recursive (generated by `derive_primrec_all`). "
    let docStx : TSyntax ``Lean.Parser.Command.docComment :=
      ⟨mkNode ``Lean.Parser.Command.docComment
        #[mkAtom "/--", mkNode ``Lean.Parser.Command.commentBody #[mkAtom doc, mkAtom "-/"]]⟩
    if fns.any Option.isSome then
      throwErrorAt id "derive_primrec_all: `{f}` has a function as an argument; state the lemma \
        for the functions it is used with, or use `derive_primrec`"
    let x := mkIdent (if names.contains `x then `x_derive_primrec else `x)
    let args ← liftMacroM <| (List.range n).toArray.mapM (projTerm x n)
    let dom ← (tys.toList.dropLast).foldrM (init := tys.back!) fun t acc => `($t × $acc)
    let cmd ← `(command| $docStx:docComment
      @[fun_prop] theorem $thm:ident $(binders ++ auto ++ extra):bracketedBinder* :
          Primrec fun $x : $dom => $fI $namedArgs:namedArgument* $args* := by
        primrec_auto)
    elabCommand (← if univs.isEmpty then pure cmd else `(command| universe $univs* in $cmd))

end DiagonaLean.Foundations.Computability.DerivePrimrecAll
