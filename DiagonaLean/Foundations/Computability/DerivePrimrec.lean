/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.Prim

public meta section

/-! # `derive_primrec`: the `fun_prop` lemma of a definition

`fun_prop` uses a lemma about a function `f` of several arguments when it is stated in uncurried
form, `Primrec fun x : A₁ × A₂ × A₃ => f x.1 x.2.1 x.2.2`, and then proves goals in which `f` is
applied to arbitrary primitive recursive arguments; no compositional lemma
(`Primrec g₁ → Primrec g₂ → Primrec fun x => f (g₁ x) (g₂ x)`) is needed.

`derive_primrec f` states that lemma for a definition `f`, proves it by `unfold f; fun_prop`, and
registers it with `@[fun_prop]`, as `f_prim` in the namespace of `f`. The implicit and instance
arguments of `f` stay arguments of the lemma; extra ones, such as `[Primcodable α]` when `f` only
asks for `[DecidableEq α]`, follow `f`: `derive_primrec f [Primcodable α]`. The explicit arguments
of `f` must not depend on each other. A recursive `f` needs `primrec_rec`, not this command.

The command builds the lemma as syntax, with quotations, from the argument types delaborated with
full names, and elaborates it with `elabCommand`, so the lemma is elaborated and checked by the
kernel as if written by hand. It changes the environment in no other
way, and the metaprogram check (`Synthetic/MetaprogramCheck.lean`) permits only the definition of
this command here. `#check` shows what it generated.

**Function arguments.** A function is not `Primcodable`, so an explicit argument of function type
`c : A → B`, such as a letterwise code, cannot be a component of the tuple. When `f` has one, the
lemma is stated in compositional form over a parameter type `X`: the function argument becomes a
function of the parameter, `c : X → A → B`, with the hypothesis
`Primrec fun p : X × A => c p.1 p.2` (uncurried, the form `fun_prop` uses for local hypotheses),
and every other explicit argument a function `g : X → T` with `Primrec g`:

```
Primrec fun x : X => f (c x) (g x)
```

`fun_prop` then proves goals in which the function argument depends on the input, such as
`fun P => P.encode (code P)`, layer by layer. A function argument of several arguments, or one
whose argument is itself a function, is not supported.
-/

namespace DiagonaLean.Foundations.Computability.DerivePrimrec

open Lean Elab Command Meta

/-- `e` as a term, with full names and with its proofs, so that it elaborates again. -/
def typeTerm (e : Expr) : MetaM Term :=
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.proofs true) <|
    PrettyPrinter.delab e

/-- The projection of argument `i` out of `n` from a right-nested tuple `x`. -/
def projTerm (x : Term) (n i : ℕ) : MacroM Term := do
  let mut pre := x
  for _ in List.range i do
    pre ← `($pre.2)
  if i + 1 = n then return pre
  `($pre.1)

/-- The arguments of a definition, as `readArgs` reads them. -/
structure Args where
  /-- The binders of the implicit and instance arguments. -/
  binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)
  /-- The types of the explicit arguments. -/
  tys : Array Term
  /-- The names of the implicit and instance arguments. -/
  names : Array Name
  /-- The names of the implicit arguments, which the generated application passes by name so
  that they need not be inferred. -/
  named : Array Name
  /-- For each explicit argument of function type `A → B`, the types `A` and `B`. -/
  fns : Array (Option (Term × Term))

/-- The arguments of `f`. -/
def readArgs (f : Name) : CommandElabM Args := do
  let info ← getConstInfo f
  liftTermElabM do
    forallTelescope info.type fun xs _ => do
      let mut binders := #[]
      let mut explicit : Array Expr := #[]
      let mut tys := #[]
      let mut names := #[]
      let mut named := #[]
      let mut fns : Array (Option (Term × Term)) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        unless d.binderInfo == .default do names := names.push d.userName
        let ty ← inferType x
        if explicit.any (ty.containsFVar ·.fvarId!) then
          throwError "derive_primrec: the type of the argument `{d.userName}` of `{f}` depends on \
            an earlier explicit argument, which is not supported"
        match d.binderInfo with
        | .default =>
          explicit := explicit.push x
          tys := tys.push (← typeTerm ty)
          match ty with
          | .forallE _ dom body _ =>
            if dom.isForall then
              throwError "derive_primrec: the function argument `{d.userName}` of `{f}` must have \
                a type `A → B` with `A` not a function type"
            if body.hasLooseBVars || body.isForall then
              throwError "derive_primrec: the function argument `{d.userName}` of `{f}` must have \
                a type `A → B` with `B` not a function type"
            fns := fns.push (some (← typeTerm dom, ← typeTerm body))
          | _ => fns := fns.push none
        | .instImplicit => binders := binders.push (← `(bracketedBinder| [$(← typeTerm ty)]))
        | .implicit | .strictImplicit =>
          binders := binders.push
            (← `(bracketedBinder| {$(mkIdent d.userName) : $(← typeTerm ty)}))
          named := named.push d.userName
      if tys.isEmpty then
        throwError "derive_primrec: `{f}` has no explicit argument"
      return { binders, tys, names, named, fns }

/-- `derive_primrec f` states, proves and registers the uncurried `fun_prop` lemma of `f`; see the
module docstring. Extra binders after `f` are added to the lemma. -/
elab (name := derivePrimrec) "derive_primrec " id:ident extra:(ppSpace bracketedBinder)* :
    command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let { binders, tys, names, named, fns } ← readArgs f
  let n := tys.size
  let generated := ["X_dp", "x_dp"] ++ (List.range n).flatMap fun i => [s!"g_dp_{i}", s!"hg_dp_{i}"]
  if fns.any Option.isSome then
    if let some m := names.find? (generated.contains ·.toString) then
      throwError "derive_primrec: rename the argument `{m}` of `{f}`; the generated code uses \
        that name"
  withRef id do
    let univs := ((← getConstInfo f).levelParams.filter
      (!(← getScope).levelNames.contains ·)).toArray.map mkIdent
    let namedArgs ← named.mapM fun m =>
      `(Lean.Parser.Term.namedArgument| ($(mkIdent m) := $(mkIdent m)))
    let fI := mkCIdent f
    let fName := privateToUserName f
    let thm := mkIdent (`_root_ ++ fName.appendAfter "_prim")
    let doc := s!"`{fName}` is primitive recursive (generated by `derive_primrec`). "
    let docStx : TSyntax ``Lean.Parser.Command.docComment :=
      ⟨mkNode ``Lean.Parser.Command.docComment
        #[mkAtom "/--", mkNode ``Lean.Parser.Command.commentBody #[mkAtom doc, mkAtom "-/"]]⟩
    let cmd ← if fns.all Option.isNone then do
        let x := mkIdent (if names.contains `x then `x_derive_primrec else `x)
        let args ← liftMacroM <| (List.range n).toArray.mapM (projTerm x n)
        let app ← `($fI $namedArgs:namedArgument* $args*)
        let dom ← (tys.toList.dropLast).foldrM (init := tys.back!) fun t acc => `($t × $acc)
        `(command| $docStx:docComment
          @[fun_prop] theorem $thm:ident $(binders ++ extra):bracketedBinder* :
              Primrec fun $x : $dom => $app := by
            unfold $fI:ident
            fun_prop)
      else do
        -- compositional form over a parameter type, for a function argument
        let X := mkIdent `X_dp
        let x := mkIdent `x_dp
        let gs := (List.range n).toArray.map fun i => mkIdent (.mkSimple s!"g_dp_{i}")
        let mut argBinders := #[← `(bracketedBinder| {$X : Type*}),
          ← `(bracketedBinder| [Primcodable $X])]
        for i in List.range n do
          let g := gs[i]!
          let hg := mkIdent (.mkSimple s!"hg_dp_{i}")
          match fns[i]! with
          | some (dom, cod) =>
            argBinders := argBinders.push (← `(bracketedBinder| {$g : $X → $dom → $cod}))
              |>.push (← `(bracketedBinder| ($hg : Primrec fun p : $X × $dom => $g p.1 p.2)))
          | none =>
            argBinders := argBinders.push (← `(bracketedBinder| {$g : $X → $(tys[i]!)}))
              |>.push (← `(bracketedBinder| ($hg : Primrec $g)))
        let args ← gs.mapM fun g => `($g $x)
        let app ← `($fI $namedArgs:namedArgument* $args*)
        `(command| $docStx:docComment
          @[fun_prop] theorem $thm:ident $(binders ++ extra ++ argBinders):bracketedBinder* :
              Primrec fun $x : $X => $app := by
            unfold $fI:ident
            fun_prop)
    elabCommand (← if univs.isEmpty then pure cmd else `(command| universe $univs* in $cmd))

end DiagonaLean.Foundations.Computability.DerivePrimrec
