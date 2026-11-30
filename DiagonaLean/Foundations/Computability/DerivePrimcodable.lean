/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.PolyTree

public meta section

/-! # `derive_primcodable`: inductive types as trees

`derive_primcodable T`, for an inductive type `T` whose parameters are types, in any universe (and
which has no indices and is not mutual), whose constructor fields are `T` itself
(applied to its parameters), `List T`, `Option T`, or data of `Primcodable` types, generates (with
`[Primcodable α]` for each parameter `α` where needed) what
`CombinatoryLogic/Primcodable.lean` writes by hand for SKI terms:

* `T.Shape`, the nested sum over the constructors of the tuples of their data fields, and `T.ar`,
  the number of recursive fields of each;
* `T.toTree`, `T.ofTree`, the round trips `T.ofTree_toTree`, `T.toTree_ofTree` and `T.treeEquiv`;
* `instance : Primcodable T`, through the tree (Theorem A);
* `T.toTree_primrec`, `T.ofTree_primrec`, and for each constructor `c` with fields `T.c_primrec`
  and the `fun_prop` lemma `T.prim_c`; for a structure, the `fun_prop` lemma `T.prim_f` of each
  projection `f`;
* `T.primrec_of_eqns`: structural recursion on `T` is primitive recursive, which `primrec_rec`
  uses (Theorem B).

**Nested types.** When some field has type `List T` or `Option T`, `T` is a nested inductive
type, and the shape of a node also records the length of each such list and whether each such
option is `some`, so that every tree is still the tree of a term and Theorems A and B apply
unchanged (`generateNested`). `ofTree` has one case per assignment of `true` and `false` to the
option fields of a constructor. The tree of a term is built by
structural recursion together with `T.toTreeL` on lists of terms, and the round trips are proved
by induction with a second motive for lists. In `T.primrec_of_eqns` the step of a constructor
sees its data and the result on each recursive field: a value for a field of type `T`, a list of
values (`xs.map (f p)`) for a field of type `List T`, an optional value (`o.map (f p)`) for a field
of type `Option T`. The proof cuts the children's results into
these pieces with `chunks`.

The command builds each declaration as syntax, with quotations, and elaborates it with
`elabCommand`, so every declaration is elaborated, checked by the kernel and compiled as if
written by hand. Field and parameter types enter as syntax delaborated from their expressions with
full names; the names of the library that the generated proofs use are resolved where the
quotations are written, and the variables of the proofs are hygienic. The declarations of `T` are
named `T.…` from the root namespace, by the name the user writes for `T`, so the command also works
in a namespace and on the private types of a `module`. It changes the environment in no other way,
and the metaprogram check (`Synthetic/MetaprogramCheck.lean`) permits only the definition of this
command here. `#print` shows what it generated.
-/

namespace DiagonaLean.Foundations.Computability.DerivePrimcodable

open Lean Elab Command Meta

/-- A bracketed binder: `{α : Type}`, `[Primcodable α]` or `(α : Type)`. -/
abbrev Binder := TSyntax ``Lean.Parser.Term.bracketedBinder

/-- A constructor field: recursive (of type `T`) or data, with its type. -/
structure Field where
  /-- Whether the field has type `T`, `List T` or `Option T`. -/
  isRec : Bool
  /-- Whether the field has type `List T` (then `isRec` is also set). -/
  isList : Bool := false
  /-- Whether the field has type `Option T` (then `isRec` is also set). -/
  isOpt : Bool := false
  /-- The type of a data field, as a term; unused for a recursive field. -/
  ty : Term := ⟨.missing⟩
  deriving Inhabited

/-- A constructor: its full name, the last component of that name, and its fields. -/
structure Ctor where
  /-- The full name. -/
  name : Name
  /-- The last component of the name, which names the lemmas of the constructor. -/
  short : String
  /-- The fields, in order. -/
  fields : Array Field
  deriving Inhabited

/-- The positions of the fields of `c`. -/
def Ctor.idxs (c : Ctor) : List ℕ := List.range c.fields.size

/-- The positions of the data fields of `c`. -/
def Ctor.dIdx (c : Ctor) : List ℕ := c.idxs.filter fun l => !c.fields[l]!.isRec

/-- The positions of the recursive fields of `c`. -/
def Ctor.rIdx (c : Ctor) : List ℕ := c.idxs.filter fun l => c.fields[l]!.isRec

/-- The positions of the fields of `c` of type `List T` or `Option T`. -/
def Ctor.lIdx (c : Ctor) : List ℕ :=
  c.idxs.filter fun l => c.fields[l]!.isList || c.fields[l]!.isOpt

/-- Field `l` of `c` has type `List T`. -/
def Ctor.isL (c : Ctor) (l : ℕ) : Bool := c.fields[l]!.isList

/-- Field `l` of `c` has type `Option T`. -/
def Ctor.isO (c : Ctor) (l : ℕ) : Bool := c.fields[l]!.isOpt

/-- The types of the data fields of `c`. -/
def Ctor.dataTys (c : Ctor) : List Term := c.dIdx.map fun l => c.fields[l]!.ty

/-- The number of recursive fields of `c`. -/
def Ctor.numRec (c : Ctor) : ℕ := c.rIdx.length

/-- The entries of `vs` at the positions `ls`. -/
def pick {α : Type} [Inhabited α] (vs : Array α) (ls : List ℕ) : List α := ls.map (vs[·]!)

/-- The identifiers `vs` as terms. -/
def terms (vs : List Ident) : List Term := vs.map fun v => v

/-- A variable of a generated proof, named `s` and hygienic, so that it neither captures nor is
captured by a name of the user. -/
def hyg (s : String) : MacroM Ident :=
  return mkIdent (← MonadQuotation.addMacroScope (Name.mkSimple s))

/-- A name bound in a generated statement, `s` as written: it shows in the statement, so it stays
readable, and `reserved` keeps the parameters of `T` from taking it. -/
def raw (s : String) : Ident := mkIdent (Name.mkSimple s)

/-- The hygienic variables `x0 x1 …` for the fields of `c`. -/
def Ctor.vars (c : Ctor) : MacroM (Array Ident) :=
  c.idxs.toArray.mapM fun l => hyg s!"x{l}"

/-- The statement variables `x0 x1 …` for the fields of `c`. -/
def Ctor.rawVars (c : Ctor) : Array Ident := c.idxs.toArray.map fun l => raw s!"x{l}"

/-- The doc comment `/-- s -/`. -/
def mkDoc (s : String) : TSyntax ``Lean.Parser.Command.docComment :=
  ⟨mkNode ``Lean.Parser.Command.docComment
    #[mkAtom "/--", mkNode ``Lean.Parser.Command.commentBody #[mkAtom (s ++ " "), mkAtom "-/"]]⟩

/-- `t₁ ⊕ (t₂ ⊕ …)`, with `Empty` for no summands. -/
def sumTy : List Term → MacroM Term
  | [] => `(Empty)
  | [t] => pure t
  | t :: ts => do `($t ⊕ $(← sumTy ts))

/-- `t₁ × (t₂ × …)`, with `Unit` for no factors. -/
def prodTy : List Term → MacroM Term
  | [] => `(Unit)
  | [t] => pure t
  | t :: ts => do `($t × $(← prodTy ts))

/-- `t₁ → t₂ → …`, with `Unit` for no types. -/
def arrows : List Term → MacroM Term
  | [] => `(Unit)
  | [t] => pure t
  | t :: ts => do `($t → $(← arrows ts))

/-- The tuple of `vs`: `()`, `v`, or `(v₁, v₂, …)`. -/
def tuple : List Term → MacroM Term
  | [] => `(())
  | [v] => pure v
  | v :: vs => `(($v, $(vs.toArray),*))

/-- `t₁ + t₂ + …`, with `0` for no terms. -/
def sumNat : List Term → MacroM Term
  | [] => `(0)
  | t :: ts => ts.foldlM (init := t) fun acc u => `($acc + $u)

/-- `l₁ ++ l₂ ++ …`, with `[]` for no lists. -/
def appendAll : List Term → MacroM Term
  | [] => `([])
  | t :: ts => ts.foldlM (init := t) fun acc u => `($acc ++ $u)

/-- The path (each step `1` or `2`) of component `l` of a right-nested tuple of `k` components. -/
def projPath (k l : ℕ) : List ℕ :=
  if k ≤ 1 then [] else List.replicate l 2 ++ if l + 1 == k then [] else [1]

/-- The projection of `t` along `path`: `t.2.1` for `[2, 1]`. -/
def pathTerm (t : Term) : List ℕ → MacroM Term
  | [] => pure t
  | i :: rest => do pathTerm (← if i == 1 then `($t.1) else `($t.2)) rest

/-- The projections of a tuple `t` with `k` components. -/
def projs (t : Term) (k : ℕ) : MacroM (List Term) :=
  (List.range k).mapM fun l => pathTerm t (projPath k l)

/-- A `Primrec` proof term for the projection along `path` of the variable of a function, built
from `Primrec.fst` and `Primrec.snd` rather than found by `fun_prop`. -/
def pathPrim (path : List ℕ) : MacroM Term := do
  path.foldlM (init := ← `(Primrec.id)) fun acc i =>
    if i == 1 then `(Primrec.fst.comp $acc) else `(Primrec.snd.comp $acc)

/-- A `Primrec` proof term for a tuple of projections along `paths`, as `tuple` writes it. -/
def tuplePrim : List (List ℕ) → MacroM Term
  | [] => `(Primrec.const ())
  | [p] => pathPrim p
  | p :: ps => do `(($(← pathPrim p)).pair $(← tuplePrim ps))

/-- `x` injected into summand `i` of a nested sum with `n` summands. -/
def inj (n i : ℕ) (x : Term) : MacroM Term := do
  if n == 1 then return x
  let mut e ← if i + 1 == n then pure x else `(Sum.inl $x)
  for _ in List.range i do
    e ← `(Sum.inr $e)
  return e

/-- The `rcases` pattern of a tuple of the variables `vs`. -/
def dataPat (vs : List Ident) : MacroM (TSyntax `rcasesPat) := do
  match vs with
  | [] => `(rcasesPat| ⟨⟩)
  | [v] => `(rcasesPat| $v:ident)
  | vs =>
    let ps ← vs.toArray.mapM fun v => `(Lean.Parser.Tactic.rcasesPatLo| $v:ident)
    `(rcasesPat| ⟨$ps,*⟩)

/-- The `rcases` alternatives `_ | _ | …`, `n` of them. -/
def holes (n : ℕ) : MacroM (Array (TSyntax `rcasesPat)) :=
  (List.range n).toArray.mapM fun _ => `(rcasesPat| _)

/-- The entries of a `simp` set. -/
def simpArgs (ts : Array Term) : MacroM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  ts.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)

/-- The function `fun s => Sum.elim arms[0] (fun s => …) s` on a nested sum, which maps summand `i`
by `arms[i]` (at least one). -/
def elimArms (arms : Array Term) : MacroM Term := do
  let mut e := arms.back!
  for i in (List.range (arms.size - 1)).reverse do
    e ← `(fun s => Sum.elim $(arms[i]!) $e s)
  return e

/-- Names the generated statements use for their own variables, which a parameter must not take. -/
def reserved : List String :=
  ["P", "σ", "β", "p", "q", "t", "f", "s", "d", "x", "y", "z", "a", "j", "rs", "cs", "hj", "ih",
    "i", "h", "hi", "l", "c", "step"]

/-- `e` as a term, with full names and with its proofs, so that it elaborates again. -/
def delabType (e : Expr) : MetaM Term :=
  withOptions (fun o => (o.setBool `pp.fullNames true).setBool `pp.proofs true) <|
    PrettyPrinter.delab e

/-- Reads the parameters (their names and types) and the constructors of `T`. -/
def readCtors (T : Name) : CommandElabM (Array (Ident × Term) × Array Ctor) := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? T |
    throwError "derive_primcodable: `{T}` is not an inductive type"
  unless ind.numIndices == 0 do
    throwError "derive_primcodable: `{T}` has indices, which are not supported"
  unless ind.all.length == 1 do
    throwError "derive_primcodable: `{T}` is mutual, which is not supported"
  liftTermElabM do
    forallBoundedTelescope ind.type ind.numParams fun ps _ => do
      let params ← ps.mapM fun x => do
        unless (← whnf (← inferType x)).isType do
          throwError "derive_primcodable: the parameter `{x}` of `{T}` is not a type"
        let n ← x.fvarId!.getUserName
        if reserved.contains n.toString then
          throwError "derive_primcodable: rename the parameter `{n}` of `{T}`; the generated \
            code uses that name"
        pure (mkIdent n, ← delabType (← inferType x))
      let self := mkAppN (mkConst T (ind.levelParams.map mkLevelParam)) ps
      let cs ← ind.ctors.toArray.mapM fun c => do
        let info ← getConstInfoCtor c
        let .str _ short := c | throwError "derive_primcodable: unexpected constructor name `{c}`"
        forallTelescopeReducing (← instantiateForall info.type ps) fun xs _ => do
          let fields ← xs.mapM fun x => do
            let ty ← inferType x
            if ty == self then return { isRec := true }
            if ty.isAppOfArity ``List 1 && ty.appArg! == self then
              return { isRec := true, isList := true }
            if ty.isAppOfArity ``Option 1 && ty.appArg! == self then
              return { isRec := true, isOpt := true }
            if (ty.find? (·.isConstOf T)).isSome then
              throwError "derive_primcodable: the field type `{ty}` of `{c}` mentions `{T}`; only \
                fields of type `{self}`, `List {self}` or `Option {self}` are supported"
            return { isRec := false, ty := ← delabType ty }
          return { name := c, short, fields }
      return (params, cs)

/-- What the declarations generated for `T` share. -/
structure Ctx where
  /-- `T`, by the name the user writes, without a private prefix. -/
  name : Name
  /-- The parameters of `T`. -/
  params : Array Ident
  /-- `{α : Type u}` for each parameter. -/
  implB : Array Binder
  /-- `[Primcodable α]` for each parameter. -/
  instB : Array Binder
  /-- `(α : Type u)` for each parameter. -/
  explB : Array Binder
  /-- `T α …`. -/
  ty : Term
  /-- `T.Shape α …`. -/
  shTy : Term
  /-- `T.ar`. -/
  ar : Ident
  /-- `PTree (T.Shape α …) T.ar`. -/
  tree : Term

/-- The generated declaration `T.s`, as the name it is declared under. -/
def Ctx.declId (x : Ctx) (s : String) : TSyntax ``Lean.Parser.Command.declId :=
  ⟨mkNode ``Lean.Parser.Command.declId
    #[mkIdent (`_root_ ++ x.name ++ Name.mkSimple s), mkNullNode]⟩

/-- The generated declaration `T.s`, as a name to use. -/
def Ctx.ref (x : Ctx) (s : String) : Ident := mkIdent (x.name ++ Name.mkSimple s)

/-- `f` with the parameters given explicitly, `@f α …`, or `f` if there are none. -/
def Ctx.at_ (x : Ctx) (f : Ident) : MacroM Term :=
  if x.params.isEmpty then pure f else `(@$f $(x.params)*)

/-- A theorem `f` with its parameters given by name, `f (α := α) …`, so that its instance
arguments are still found. -/
def Ctx.named (x : Ctx) (f : Ident) : MacroM Term := do
  if x.params.isEmpty then return f
  let args ← x.params.mapM fun p => `(Lean.Parser.Term.namedArgument| ($p := $p))
  `($f $args:namedArgument*)

/-- The context of the declarations for `T` with parameters `pts`. -/
def mkCtx (T : Name) (pts : Array (Ident × Term)) : MacroM Ctx := do
  let name := privateToUserName T
  let params : Array Ident := pts.map (·.1)
  let implB ← pts.mapM fun (p, ty) => `(bracketedBinder| {$p : $ty})
  let instB ← params.mapM fun p => `(bracketedBinder| [Primcodable $p])
  let explB ← pts.mapM fun (p, ty) => `(bracketedBinder| ($p : $ty))
  let args : Array Term := params.map fun p => p
  let ty := Syntax.mkApp (mkCIdent T) args
  let shTy := Syntax.mkApp (mkIdent (name ++ `Shape)) args
  let ar := mkIdent (name ++ `ar)
  let tree ← `(PTree $shTy $ar)
  return ⟨name, params, implB, instB, explB, ty, shTy, ar, tree⟩

/-- The constructor `c` with the parameters given explicitly. -/
def Ctx.ctor (x : Ctx) (c : Ctor) : MacroM Term := x.at_ (mkCIdent c.name)

/-! ### The declarations that both kinds of types share -/

/-- `T.Shape`, the nested sum `shape`. -/
def shapeCmd (x : Ctx) (doc : String) (shape : Term) : MacroM (TSyntax `command) :=
  `(command| $(mkDoc doc):docComment
    abbrev $(x.declId "Shape") $(x.explB):bracketedBinder* := $shape)

/-- `T.ar`, by the cases `pats` with values `rhss`. -/
def arCmd (x : Ctx) (doc : String) (pats rhss : Array Term) : MacroM (TSyntax `command) :=
  `(command| $(mkDoc doc):docComment
    def $(x.declId "ar") $(x.implB):bracketedBinder* : $(x.shTy) → ℕ
      $[| $pats => $rhss]*)

/-- `Fact (Primrec T.ar)`, from `ar` written as the nested `Sum.elim` `elimForm`. -/
def factArCmd (x : Ctx) (n : ℕ) (elimForm : Term) : MacroM (TSyntax `command) := do
  `(command| instance $(x.declId "factPrimrecAr"):declId $(x.implB ++ x.instB):bracketedBinder* :
      Fact (Primrec ($(x.ar) : $(x.shTy) → ℕ)) := ⟨by
    have h : Primrec (($elimForm) : $(x.shTy) → ℕ) := by fun_prop
    exact h.of_eq fun s => by rcases s with $(← holes n)|* <;> rfl⟩)

/-- `T.treeEquiv`, the instance `Primcodable T`, `T.toTree_primrec` and `T.ofTree_primrec`. -/
def equivCmds (x : Ctx) : MacroM (Array (TSyntax `command)) := do
  let t := toString x.name
  let toTree := x.ref "toTree"
  let ofTree := x.ref "ofTree"
  let equiv ← x.at_ (x.ref "treeEquiv")
  return #[
    ← `(command| $(mkDoc s!"`{t}` and its trees."):docComment
      def $(x.declId "treeEquiv") $(x.implB):bracketedBinder* : $(x.ty) ≃ $(x.tree) :=
        ⟨$toTree, $ofTree, $(x.ref "ofTree_toTree"), $(x.ref "toTree_ofTree")⟩),
    ← `(command| $(mkDoc s!"`{t}` is `Primcodable`, through its trees."):docComment
      instance $(x.declId "primcodable"):declId $(x.implB ++ x.instB):bracketedBinder* :
          Primcodable $(x.ty) :=
        Primcodable.ofEquiv _ $equiv),
    ← `(command| @[fun_prop]
      theorem $(x.declId "toTree_primrec") $(x.implB ++ x.instB):bracketedBinder* :
        Primrec $(← x.at_ toTree) := Primrec.of_equiv (e := $equiv)),
    ← `(command| @[fun_prop]
      theorem $(x.declId "ofTree_primrec") $(x.implB ++ x.instB):bracketedBinder* :
        Primrec $(← x.at_ ofTree) := Primrec.of_equiv_symm (e := $equiv))]

/-- The `fun_prop` lemma `T.prim_c` of a constructor `c` with fields of types `tys`, from
`T.c_primrec`. -/
def primCtorCmd (x : Ctx) (c : Ctor) (tys : List Term) : MacroM (TSyntax `command) := do
  let k := tys.length
  let β := raw "β"
  let xI := raw "x"
  let fs := (List.range k).toArray.map fun l => raw s!"f{l}"
  let hs := (List.range k).toArray.map fun l => raw s!"h{l}"
  let fArgs ← (fs.zip tys.toArray).mapM fun (f, ty) => `(bracketedBinder| {$f : $β → $ty})
  let hyps ← (hs.zip fs).mapM fun (h, f) => `(bracketedBinder| ($h : Primrec $f))
  let mut pairs : Term := hs.back!
  for l in (List.range (k - 1)).reverse do
    pairs ← `(($(hs[l]!)).pair $pairs)
  let app := Syntax.mkApp (← x.ctor c) (← fs.mapM fun f => `($f $xI))
  let bs := x.implB ++ x.instB ++
    #[← `(bracketedBinder| {$β : Type*}), ← `(bracketedBinder| [Primcodable $β])] ++ fArgs ++ hyps
  `(command| @[fun_prop] theorem $(x.declId s!"prim_{c.short}") $bs:bracketedBinder* :
      Primrec fun $xI => $app := ($(x.ref s!"{c.short}_primrec")).comp $pairs)

/-- The case analysis `Sum.elim (fun d => G j y d) (fun s => …) sv` on a value `sv` of the
summands from `j` on, out of `n`, with branch `G i y d` for summand `i` (`fuel` bounds the
recursion). -/
def sumElimTerm (G : ℕ → Term → Term → MacroM Term) (n : ℕ) :
    ℕ → ℕ → Term → Term → MacroM Term
  | 0, j, y, sv => G j y sv
  | fuel + 1, j, y, sv => do
    if j + 1 ≥ n then G j y sv else
    `(Sum.elim (fun d => $(← G j y (← `(d))))
      (fun s => $(← sumElimTerm G n fuel (j + 1) y (← `(s)))) $sv)

/-- The lines proving `hstep : Primrec fun q : Q => step q.1 q.2.1 q.2.2`, where the step does
case analysis on a shape in the nested sum `D₀ ⊕ (D₁ ⊕ …)`. `G i y d` is the branch of summand `i`,
for the step's input `y : Q` and data `d : Dᵢ`, and `hb i` proves `Primrec fun z : Q × Dᵢ =>
G i z.1 z.2`. The case analysis is proved from the last summand up, one lemma `eᵢ` per level over
`Q × (Dᵢ ⊕ …)`, so that no context grows with the number of constructors. -/
def sumStepLines (Q stepHead : Term) (Ds : Array Term)
    (G : ℕ → Term → Term → MacroM Term) (hb : ℕ → MacroM Term) :
    MacroM (Array (TSyntax `tactic)) := do
  let n := Ds.size
  let rests ← (List.range n).toArray.mapM fun i => sumTy (Ds.toList.drop i)
  let hbs ← (List.range n).toArray.mapM fun i => hyg s!"hb{i}"
  let es ← (List.range n).toArray.mapM fun i => hyg s!"e{i}"
  let z ← `(z)
  let z1 ← `(z.1)
  let z2 ← `(z.2)
  let mut out := #[]
  -- the branches, then the levels from the last summand up
  for i in List.range n do
    out := out.push (← `(tactic| have $(hbs[i]!) : Primrec fun $z : $Q × $(Ds[i]!) =>
      $(← G i z1 z2) := $(← hb i)))
  for i in (List.range n).reverse do
    let zTy ← `($Q × $(rests[i]!))
    if i + 1 == n then
      out := out.push (← `(tactic| have $(es[i]!) : Primrec fun $z : $zTy => $(← G i z1 z2) :=
        $(hbs[i]!)))
    else
      let liftD ← `(((Primrec.fst.comp Primrec.fst).pair Primrec.snd :
        Primrec fun $z : $zTy × $(Ds[i]!) => ($z.1.1, $z.2)))
      let liftR ← `(((Primrec.fst.comp Primrec.fst).pair Primrec.snd :
        Primrec fun $z : $zTy × $(rests[i + 1]!) => ($z.1.1, $z.2)))
      let d ← `(d)
      let s ← `(s)
      out := out.push (← `(tactic| have $(es[i]!) : Primrec fun $z : $zTy =>
          $(← sumElimTerm G n n i z1 z2) :=
        prim_sumElim (o := fun $z : $zTy => $z.2)
          (f := fun ($z : $zTy) ($d : $(Ds[i]!)) => $(← G i z1 d))
          (g := fun ($z : $zTy) ($s : $(rests[i + 1]!)) => $(← sumElimTerm G n n (i + 1) z1 s))
          Primrec.snd (($(hbs[i]!)).comp $liftD) (($(es[i + 1]!)).comp $liftR)))
  let q ← `(q)
  let head := Syntax.mkApp stepHead #[← `($q.1), ← `($q.2.1), ← `($q.2.2)]
  return out.push (← `(tactic| have hstep : Primrec fun $q : $Q => $head :=
    ($(es[0]!)).comp (Primrec.id.pair (Primrec.fst.comp Primrec.snd) :
      Primrec fun $q : $Q => ($q, $q.2.1))))

/-- The theorem `T.primrec_of_eqns` with binders `bs` and proof `tacs`, and the docstring `doc`. -/
def primrecOfEqnsCmd (x : Ctx) (doc : String) (bs : Array Binder) (tacs : Array (TSyntax `tactic)) :
    MacroM (TSyntax `command) := do
  `(command| $(mkDoc doc):docComment
    theorem $(x.declId "primrec_of_eqns") $bs:bracketedBinder* : Primrec₂ $(raw "f") := by
      $tacs*)

/-- The binders of `T.primrec_of_eqns` before the steps: the parameters and `{P σ : Type*}`,
their instances, and `{f : P → T → σ}`. -/
def eqnsBinders (x : Ctx) : MacroM (Array Binder) := do
  let P := raw "P"
  let σ := raw "σ"
  return x.implB ++ x.instB ++ #[← `(bracketedBinder| {$P $σ : Type*}),
    ← `(bracketedBinder| [Primcodable $P]), ← `(bracketedBinder| [Primcodable $σ]),
    ← `(bracketedBinder| [Inhabited $σ]), ← `(bracketedBinder| {$(raw "f") : $P → $(x.ty) → $σ})]

/-- The last step of the proof of `T.primrec_of_eqns`, from `heq` and `hstep`. -/
def eqnsExact (x : Ctx) : MacroM (TSyntax `tactic) := do
  `(tactic| exact ((PTree.fold_primrec hstep).comp Primrec.fst
      (($(← x.named (x.ref "toTree_primrec"))).comp Primrec.snd)).of_eq
    fun q => (heq q.1 q.2).symm)

/-! ### Types without fields of type `List T` or `Option T` -/

/-- The case of `T.toTree` for the constructor `c`, summand `i` of `n`. -/
def toTreeAlt (x : Ctx) (n i : ℕ) (c : Ctor) : MacroM (Term × Term) := do
  let vs ← c.vars
  let toTree := x.ref "toTree"
  let rv := pick vs c.rIdx
  let j ← hyg "j"
  let kids ← if rv.isEmpty then
      `(fun $j => absurd (Fin.isLt $j) (by simp [$(x.ar):ident]))
    else do
      let mut e ← `($toTree $(rv.getLast!))
      for l in (List.range (rv.length - 1)).reverse do
        e ← `(if Fin.val $j = $(quote l) then $toTree $(rv[l]!) else $e)
      `(fun $j => $e)
  let sh ← inj n i (← tuple (terms (pick vs c.dIdx)))
  return (Syntax.mkApp (mkCIdent c.name) (vs.map fun v => v), ← `(PTree.node $sh $kids))

/-- The case of `T.ofTree` for the constructor `c`, summand `i` of `n`. -/
def ofTreeAlt (x : Ctx) (n i : ℕ) (c : Ctor) : MacroM (Term × Term) := do
  let vs ← c.vars
  let cs ← hyg "cs"
  let args ← c.idxs.toArray.mapM fun l => do
    if c.fields[l]!.isRec then
      let j := ((List.range l).filter fun l' => c.fields[l']!.isRec).length
      `(($(x.ref "ofTree") ($cs ⟨$(quote j), by simp [$(x.ar):ident]⟩)))
    else pure (vs[l]! : Term)
  let pat ← `(PTree.node $(← inj n i (← tuple (terms (pick vs c.dIdx)))) $cs)
  return (pat, Syntax.mkApp (← x.ctor c) args)

/-- The case of `T.toTree_ofTree` for the constructor `c`. -/
def toTreeOfTreeCase (x : Ctx) (c : Ctor) : MacroM (TSyntax `tactic) := do
  let toTree := x.ref "toTree"
  let ofTree := x.ref "ofTree"
  let pre := #[← `(tactic| simp only [$ofTree:ident, $toTree:ident]), ← `(tactic| congr 1),
    ← `(tactic| funext ⟨j, hj⟩)]
  let m := c.numRec
  if m == 0 then
    let tacs := pre.push (← `(tactic| simp [$(x.ar):ident] at hj))
    return ← `(tactic| · $tacs*)
  let alts := (← holes m).push (← `(rcasesPat| j))
  let mut tacs := pre.push (← `(tactic| rcases j with $alts|*))
  for _ in List.range m do
    tacs := tacs.push (← `(tactic| · simp [ih]))
  tacs := tacs.push (← `(tactic| · first
      | omega
      | (revert hj; simp [$(x.ar):ident])
      | (revert hj; simp only [$(x.ar):ident]; omega)))
  `(tactic| · $tacs*)

/-- `T.toTree`, `T.ofTree` and the round trips `T.ofTree_toTree` and `T.toTree_ofTree`. -/
def treeCmds (x : Ctx) (cs : Array Ctor) : MacroM (Array (TSyntax `command)) := do
  let n := cs.size
  let toTree := x.ref "toTree"
  let ofTree := x.ref "ofTree"
  let toAlts ← (List.range n).toArray.mapM fun i => toTreeAlt x n i cs[i]!
  let toPats := toAlts.map (·.1)
  let toRhss := toAlts.map (·.2)
  let ofAlts ← (List.range n).toArray.mapM fun i => ofTreeAlt x n i cs[i]!
  let ofPats := ofAlts.map (·.1)
  let ofRhss := ofAlts.map (·.2)
  let xI := raw "x"
  let tI := raw "t"
  let rcPats ← cs.mapM fun c => do dataPat (pick (← c.vars) c.dIdx)
  let tacs := #[← `(tactic| rcases a with $rcPats|*)] ++ (← cs.mapM (toTreeOfTreeCase x))
  let seq ← `(tacticSeq| $tacs*)
  return #[
    ← `(command| $(mkDoc "A term as a tree."):docComment
      def $(x.declId "toTree") $(x.implB):bracketedBinder* : $(x.ty) → $(x.tree)
        $[| $toPats => $toRhss]*),
    ← `(command| $(mkDoc "A tree as a term."):docComment
      def $(x.declId "ofTree") $(x.implB):bracketedBinder* : $(x.tree) → $(x.ty)
        $[| $ofPats => $ofRhss]*),
    ← `(command| theorem $(x.declId "ofTree_toTree") $(x.implB):bracketedBinder*
        ($xI : $(x.ty)) : $ofTree ($toTree $xI) = $xI := by
      induction $xI:ident <;> simp_all [$toTree:ident, $ofTree:ident]),
    ← `(command| theorem $(x.declId "toTree_ofTree") $(x.implB):bracketedBinder*
        ($tI : $(x.tree)) : $toTree ($ofTree $tI) = $tI := by
      induction $tI:ident with
      | node a cs ih => $seq)]

/-- `T.c_primrec` for the constructor `c`, summand `i` of `n`. -/
def ctorPrimrecCmd (x : Ctx) (n i : ℕ) (c : Ctor) : MacroM (TSyntax `command) := do
  let k := c.fields.size
  let ofTree := x.ref "ofTree"
  let qTy ← prodTy (c.fields.toList.map fun f => if f.isRec then x.ty else f.ty)
  let q := raw "q"
  let qp ← projs q k
  let recQ ← (c.rIdx.map (qp[·]!)).toArray.mapM fun t => `($(x.ref "toTree") $t)
  let sh ← inj n i (← tuple (c.dIdx.map (qp[·]!)))
  let built ← `(Option.map $ofTree (PTree.mkOpt ($sh : $(x.shTy)) [$recQ,*]))
  let app := Syntax.mkApp (← x.ctor c) qp.toArray
  `(command| theorem $(x.declId s!"{c.short}_primrec") $(x.implB ++ x.instB):bracketedBinder* :
      Primrec fun $q : $qTy => $app := by
    have hs : ∀ $q : $qTy, Option.isSome $built := fun $q => by
      rw [PTree.mkOpt, dite_eq_left_of_eq_true (eq_true (by rfl))]; rfl
    have h : Primrec fun $q : $qTy => $built := by fun_prop
    exact (Primrec.option_get (h := hs) h).of_eq fun $q => by
      simp [PTree.mkOpt, $(x.ar):ident, $ofTree:ident, $(x.ref "ofTree_toTree"):ident])

/-- The `fun_prop` lemma `T.prim_f` of the projection `pn`, component `l` of `k`, of the
structure `T`. -/
def projCmd (x : Ctx) (T : Name) (k l : ℕ) (pn : Name) : MacroM (TSyntax `command) := do
  let mut comp ← `(PTree.shape_primrec.comp $(← x.named (x.ref "toTree_primrec")))
  if k != 1 then
    for _ in List.range l do
      comp ← `(Primrec.snd.comp $comp)
    if l + 1 < k then comp ← `(Primrec.fst.comp $comp)
  let t ← hyg "t"
  let sel ← pathTerm (← `(PTree.shape ($(x.ref "toTree") $t))) (projPath k l)
  let β := raw "β"
  let f := raw "f"
  let hf := raw "hf"
  let xI := raw "x"
  let bs := x.implB ++ x.instB ++ #[← `(bracketedBinder| {$β : Type*}),
    ← `(bracketedBinder| [Primcodable $β]), ← `(bracketedBinder| {$f : $β → $(x.ty)}),
    ← `(bracketedBinder| ($hf : Primrec $f))]
  `(command| $(mkDoc s!"The projection `{pn}` is primitive recursive."):docComment
    @[fun_prop] theorem $(x.declId s!"prim_{pn}") $bs:bracketedBinder* :
        Primrec fun $xI => $(mkCIdent (T ++ pn)) ($f $xI) := by
      have h : Primrec fun $t : $(x.ty) => $sel := $comp
      exact (h.of_eq fun $t => by cases $t:ident; rfl).comp $hf)

/-- The branch `g_c y.1 d₁ d₂ … y.2.2` of the step of `T.primrec_of_eqns` for summand `i`, on the
step's input `y` and the data `d` of the constructor. -/
def stepBranch (cs : Array Ctor) (i : ℕ) (y d : Term) : MacroM Term := do
  let c := cs[i]!
  let args := #[← `($y.1)] ++ (← projs d c.dataTys.length).toArray ++ #[← `($y.2.2)]
  return Syntax.mkApp (raw s!"g_{c.short}") args

/-- The proof of `Primrec fun z : Q × Dᵢ => stepBranch cs i z.1 z.2`, from `hg_c`. -/
def stepBranchPrim (Q : Term) (cs : Array Ctor) (i : ℕ) : MacroM Term := do
  let c := cs[i]!
  let k := c.dataTys.length
  let paths := (List.range k).map (2 :: projPath k ·) ++ [[1, 2, 2]]
  let z ← `(z)
  let args ← paths.mapM (pathTerm z)
  let pairT ← `(($(← pathPrim [1, 1])).pair $(← tuplePrim paths))
  `(($(raw s!"hg_{c.short}")).comp ($pairT :
      Primrec fun $z : $Q × $(← prodTy c.dataTys) => ($z.1.1, $(← tuple args))))

/-- `T.primrec_of_eqns`: structural recursion on `T` is primitive recursive. -/
def eqnsCmd (x : Ctx) (cs : Array Ctor) : MacroM (TSyntax `command) := do
  let n := cs.size
  let P := raw "P"
  let σ := raw "σ"
  let f := raw "f"
  let pR := raw "p"
  let qR := raw "q"
  let toTree := x.ref "toTree"
  let gs := cs.map fun c => raw s!"g_{c.short}"
  let hs := cs.map fun c => raw s!"h_{c.short}"
  let gArgs ← (cs.zip gs).mapM fun (c, g) => do
    `(bracketedBinder| ($g : $(← arrows ([(P : Term)] ++ c.dataTys ++ [← `(List $σ), σ]))))
  let hEqs ← (List.range n).toArray.mapM fun i => do
    let c := cs[i]!
    let g : Ident := gs[i]!
    let h : Ident := hs[i]!
    let fv : Array Ident := c.rawVars
    let lhs ← `($f $pR $(Syntax.mkApp (← x.ctor c) (fv.map fun v => (v : Term))))
    let rs ← (pick fv c.rIdx).toArray.mapM fun r => `($f $pR $r)
    let rhs := Syntax.mkApp g (#[(pR : Term)] ++ (terms (pick fv c.dIdx)).toArray ++
      #[← `([$rs,*])])
    let bs : Array Ident := #[pR] ++ fv
    `(bracketedBinder| ($h : ∀ $bs*, $lhs = $rhs))
  let hPrims ← (List.range n).toArray.mapM fun i => do
    let c := cs[i]!
    let dt := c.dataTys
    let qTy ← `($P × $(← prodTy (dt ++ [← `(List $σ)])))
    let qp ← projs (← `($qR.2)) (dt.length + 1)
    let g : Ident := gs[i]!
    let app := Syntax.mkApp g (#[← `($qR.1)] ++ qp.toArray)
    `(bracketedBinder| ($(raw s!"hg_{c.short}") : Primrec fun $qR : $qTy => $app))
  let Q ← `($P × ($(x.shTy) × List $σ))
  let p ← hyg "p"
  let s ← hyg "s"
  let rs ← hyg "rs"
  let d ← hyg "d"
  let branch (i : ℕ) (dt : Term) : MacroM Term := do
    let c := cs[i]!
    let g : Ident := gs[i]!
    return Syntax.mkApp g (#[(p : Term)] ++ (← projs dt c.dataTys.length).toArray ++
      #[(rs : Term)])
  let stepBody ← if n == 1 then branch 0 s else do
    let arms ← (List.range n).toArray.mapM fun i => do `(fun $d => $(← branch i d))
    `(($(← elimArms arms)) $s)
  let stepLam ← `(fun ($p : $P) ($s : $(x.shTy)) ($rs : List $σ) => $stepBody)
  let stepLines ← sumStepLines Q stepLam (← cs.mapM fun c => prodTy c.dataTys)
    (stepBranch cs) (stepBranchPrim Q cs)
  let xH ← hyg "x"
  let alts ← (List.range n).toArray.mapM fun i => do
    let c := cs[i]!
    let vs ← c.vars
    let ihs ← c.rIdx.toArray.mapM fun l => hyg s!"ih_x{l}"
    let h : Ident := hs[i]!
    let rules ← (#[h] ++ ihs).mapM fun h => `(Lean.Parser.Tactic.rwRule| $h:ident)
    let seq ← `(tacticSeq|
      rw [$rules,*]
      try simp [$toTree:ident, PTree.fold, List.ofFn, $(x.ar):ident, Fin.foldr_succ,
        Fin.foldr_zero])
    `(Lean.Parser.Tactic.inductionAlt|
      | $(mkIdent (Name.mkSimple c.short)):ident $[$(vs ++ ihs):ident]* => $seq)
  let foldX ← `(PTree.fold $stepLam $p ($toTree $xH))
  let heq ← `(tactic| have heq : ∀ $p:ident $xH:ident, $f $p $xH = $foldX := by
    intro $p $xH
    induction $xH:ident with $alts:inductionAlt*)
  let bs := (← eqnsBinders x) ++ gArgs ++ hEqs ++ hPrims
  primrecOfEqnsCmd x s!"**Structural recursion on `{x.name}` is primitive recursive.**" bs
    (stepLines ++ #[heq, ← eqnsExact x])

/-- The declarations for `T`, with no field of type `List T` or `Option T`; `projNames` are the
projections if `T` is a structure. -/
def generate (T : Name) (x : Ctx) (cs : Array Ctor) (projNames : Array Name) :
    MacroM (Array (TSyntax `command)) := do
  let n := cs.size
  let t := toString x.name
  let shape ← sumTy (← cs.toList.mapM fun c => prodTy c.dataTys)
  let mut out := #[← shapeCmd x
    s!"The shapes of `{t}`: one summand per constructor, holding its data." shape]
  let hole ← `(_)
  let pats ← (List.range n).toArray.mapM fun i => inj n i hole
  let rhss : Array Term := cs.map fun c => quote c.numRec
  out := out.push (← arCmd x "The number of recursive fields of each shape." pats rhss)
  let arms ← cs.mapM fun c => `(fun _ => $(quote c.numRec))
  out := out.push (← factArCmd x n (← elimArms arms))
  out := out ++ (← treeCmds x cs) ++ (← equivCmds x)
  for (c, i) in cs.toList.zipIdx do
    if c.fields.isEmpty then continue
    out := out.push (← ctorPrimrecCmd x n i c)
    let tys := c.fields.toList.map fun f => if f.isRec then x.ty else f.ty
    out := out.push (← primCtorCmd x c tys)
  -- projections of a structure: field `l` is a component of the root shape
  if n == 1 && projNames.size == cs[0]!.fields.size && cs[0]!.fields.all (!·.isRec) then
    for (pn, l) in projNames.toList.zipIdx do
      out := out.push (← projCmd x T projNames.size l pn)
  return out.push (← eqnsCmd x cs)

/-! ### Nested types: fields of type `List T` or `Option T` -/

/-- The component of the shape that records container field `l` of `c`: its length (`ℕ`) for a
list, whether it is `some` (`Bool`) for an option. -/
def compTy (c : Ctor) (l : ℕ) : MacroM Term := if c.isO l then `(Bool) else `(ℕ)

/-- The shape of the constructor `c` of a nested type: its data, then a component for each
container field. -/
def nestedD (c : Ctor) : MacroM Term := do
  prodTy (c.dataTys ++ (← c.lIdx.mapM (compTy c)))

/-- The types of the results on the recursive fields of `c` in the step of `T.primrec_of_eqns`. -/
def resTys (c : Ctor) (σ : Ident) : MacroM (List Term) :=
  c.rIdx.mapM fun l => if c.isL l then `(List $σ) else if c.isO l then `(Option $σ) else pure σ

/-- The number of children of field `l` of `c`, where `lens[l]` is the length of a list field or
the flag of an option field. -/
def cnt (c : Ctor) (lens : Array Term) (l : ℕ) : MacroM Term :=
  if c.isL l then pure lens[l]! else if c.isO l then `(Bool.toNat $(lens[l]!)) else `(1)

/-- The number of children of a node of the constructor `c`. -/
def arE (c : Ctor) (lens : Array Term) : MacroM Term := do
  sumNat (← c.rIdx.mapM (cnt c lens))

/-- The position of the first child of field `l` of `c` among the children of its node. -/
def offE (c : Ctor) (lens : Array Term) (l : ℕ) : MacroM Term := do
  sumNat (← (c.rIdx.filter (· < l)).mapM (cnt c lens))

/-- The lengths and flags of the container fields of `c` within the projections `ps` of its
shape, indexed by field. -/
def lensOf (c : Ctor) (ps : List Term) : MacroM (Array Term) := do
  let hole ← `(_)
  return c.idxs.toArray.map fun l =>
    if c.lIdx.contains l then ps[c.dIdx.length + c.lIdx.idxOf l]! else hole

/-- The children of a node of `c` whose fields are `v`: the trees of its recursive fields, in
order. -/
def kids (x : Ctx) (c : Ctor) (v : Array Term) : MacroM Term := do
  appendAll (← c.rIdx.mapM fun l =>
    if c.isL l then `(List.Vector.toList ($(x.ref "toTreeL") $(v[l]!)))
    else if c.isO l then `(List.Vector.toList ($(x.ref "toTreeO") $(v[l]!)))
    else `([$(x.ref "toTree") $(v[l]!)]))

/-- The tactic that computes the length of a list of children. -/
def lenTac : MacroM (TSyntax `tactic) :=
  `(tactic| simp only [List.length_append, List.length_singleton, List.Vector.toList_length,
    List.length_nil])

/-- The `simp` lemmas `T.toTreeL_eq` and `T.toTreeO_eq` of the helpers that exist. -/
def helperEqs (x : Ctx) (cs : Array Ctor) : Array Term :=
  (if cs.any (fun c => c.idxs.any c.isL) then #[(x.ref "toTreeL_eq" : Term)] else #[]) ++
    (if cs.any (fun c => c.idxs.any c.isO) then #[(x.ref "toTreeO_eq" : Term)] else #[])

/-- The case of `T.toTree` for the constructor `c` of a nested type, summand `i` of `n`. -/
def nestedToTreeAlt (x : Ctx) (n i : ℕ) (c : Ctor) : MacroM (Term × Term) := do
  let vs ← c.vars
  let comps ← c.lIdx.mapM fun l =>
    if c.isO l then `(Option.isSome $(vs[l]!)) else `(List.length $(vs[l]!))
  let sh ← inj n i (← tuple (terms (pick vs c.dIdx) ++ comps))
  let j ← hyg "j"
  let ch ← if c.rIdx.isEmpty then `(fun $j => absurd (Fin.isLt $j) (by simp [$(x.ar):ident]))
    else `(fun $j => ($(← kids x c (vs.map fun v => v)))[Fin.val $j]'(by
      have hj := Fin.isLt $j; simp only [$(x.ar):ident] at hj; (try $(← lenTac):tactic); omega))
  return (Syntax.mkApp (mkCIdent c.name) (vs.map fun v => v), ← `(PTree.node $sh $ch))

/-- The cases of `T.ofTree` for the constructor `c` of a nested type, summand `i` of `n`: one per
assignment of `true` and `false` to its option fields. -/
def nestedOfTreeAlts (x : Ctx) (n i : ℕ) (c : Ctor) : MacroM (Array (Term × Term)) := do
  let vs ← c.vars
  let ns ← c.idxs.toArray.mapM fun l => hyg s!"n{l}"
  let ofTree := x.ref "ofTree"
  let cs ← hyg "cs"
  let boolTac ← `(tactic| simp only [$(x.ar):ident, Bool.toNat_true, Bool.toNat_false])
  let oIdx := c.lIdx.filter c.isO
  let assigns : List (List Bool) :=
    oIdx.foldr (fun _ acc => acc.flatMap fun a => [true :: a, false :: a]) [[]]
  assigns.toArray.mapM fun bs => do
    let isTrue (l : ℕ) : Bool := (oIdx.idxOf? l).map (bs[·]!) == some true
    let vals ← c.idxs.toArray.mapM fun l => do
      if oIdx.contains l then (if isTrue l then `(true) else `(false)) else pure (ns[l]! : Term)
    let pat ← `(PTree.node
      $(← inj n i (← tuple (terms (pick vs c.dIdx) ++ pick vals c.lIdx))) $cs)
    let fargs ← c.idxs.toArray.mapM fun l => do
      let off ← offE c vals l
      if !c.fields[l]!.isRec then pure (vs[l]! : Term)
      else if c.isL l then
        let k ← hyg "i"
        `((List.ofFn fun $k : Fin $(ns[l]!) => $ofTree ($cs ⟨$off + Fin.val $k, by
          have hk := Fin.isLt $k; $boolTac:tactic <;> omega⟩)))
      else if c.isO l then
        if isTrue l then `((some ($ofTree ($cs ⟨$off, by $boolTac:tactic <;> omega⟩))))
        else `(none)
      else `(($ofTree ($cs ⟨$off, by $boolTac:tactic <;> omega⟩)))
    return (pat, Syntax.mkApp (← x.ctor c) fargs)

/-- `T.toTree` with its helpers `T.toTreeL` and `T.toTreeO` (those that exist), mutually. -/
def nestedToTreeCmd (x : Ctx) (cs : Array Ctor) : MacroM (TSyntax `command) := do
  let n := cs.size
  let toTree := x.ref "toTree"
  let alts ← (List.range n).toArray.mapM fun i => nestedToTreeAlt x n i cs[i]!
  let pats := alts.map (·.1)
  let rhss := alts.map (·.2)
  let mut defs := #[← `(command| $(mkDoc "A term as a tree."):docComment
    def $(x.declId "toTree") $(x.implB):bracketedBinder* : $(x.ty) → $(x.tree)
      $[| $pats => $rhss]*)]
  if cs.any (fun c => c.idxs.any c.isL) then
    defs := defs.push (← `(command| $(mkDoc "A list of terms as a vector of trees."):docComment
      def $(x.declId "toTreeL") $(x.implB):bracketedBinder* :
          (xs : List $(x.ty)) → List.Vector $(x.tree) (List.length xs)
        | [] => List.Vector.nil
        | xh :: xt => List.Vector.cons ($toTree xh) ($(x.ref "toTreeL") xt)))
  if cs.any (fun c => c.idxs.any c.isO) then
    defs := defs.push (← `(command| $(mkDoc "An optional term as a vector of trees."):docComment
      def $(x.declId "toTreeO") $(x.implB):bracketedBinder* :
          (o : Option $(x.ty)) → List.Vector $(x.tree) (Bool.toNat (Option.isSome o))
        | none => List.Vector.nil
        | some xh => List.Vector.cons ($toTree xh) List.Vector.nil))
  `(command| mutual $defs* end)

/-- The kinds of the auxiliary types of the nested type, numbered by first occurrence as Lean
numbers them: `true` for `Option T`, `false` for `List T`. -/
def auxKinds (cs : Array Ctor) : List Bool := Id.run do
  let mut acc : List Bool := []
  for c in cs do
    for l in c.idxs do
      if c.isL l && !acc.contains false then acc := acc ++ [false]
      if c.isO l && !acc.contains true then acc := acc ++ [true]
  return acc

/-- `T.rec` with a motive `fun xs => ∀ c ∈ xs, prop c` for each auxiliary type, where `c` is the
variable of `prop`. -/
def recWithMotives (T : Name) (cs : Array Ctor) (c : Ident) (prop : Term) : MacroM Term := do
  let xs ← hyg "xs"
  let motives ← (auxKinds cs).toArray.mapIdxM fun j _ =>
    `(Lean.Parser.Term.namedArgument|
      ($(raw s!"motive_{j + 2}") := fun $xs => ∀ $c:ident ∈ $xs, $prop))
  `($(mkCIdent (T ++ `rec)) $motives:namedArgument*)

/-- The cases of the auxiliary types in an induction with `recWithMotives`. -/
def auxCases (cs : Array Ctor) : MacroM (Array (TSyntax `tactic)) := do
  let mut out := #[]
  for o in auxKinds cs do
    out := out.push (← `(tactic| next => simp_all))
    if o then
      out := out.push (← `(tactic| next xh ihh d hd =>
        (simp only [Option.mem_def, Option.some.injEq] at hd); subst hd; exact ihh))
    else
      out := out.push (← `(tactic| next xh xt ihh iht d hd =>
        rcases List.mem_cons.1 hd with rfl | hd <;> simp_all))
  return out

/-- The tactic `next vs => tacs`. -/
def nextTac (vs : Array Ident) (tacs : Array (TSyntax `tactic)) :
    MacroM (TSyntax `tactic) := do
  let bis ← vs.mapM fun v => `(Lean.binderIdent| $v:ident)
  `(tactic| next $bis* => $tacs*)

/-- The case of `T.ofTree_toTree` for the constructor `c` of a nested type. -/
def nestedOfTreeToTreeCase (x : Ctx) (cs : Array Ctor) (c : Ctor) :
    MacroM (TSyntax `tactic) := do
  let toTree := x.ref "toTree"
  let ofTree := x.ref "ofTree"
  let vs ← c.vars
  let ihs ← c.rIdx.toArray.mapM fun l => hyg s!"ih{l}"
  if c.rIdx.isEmpty then
    return ← nextTac (vs ++ ihs) #[← `(tactic| simp [$toTree:ident, $ofTree:ident])]
  let he ← simpArgs (helperEqs x cs)
  let splits ← (c.lIdx.filter c.isO).toArray.mapM fun l => do
    let v : Ident := vs[l]!
    `(tactic| all_goals cases $v:ident)
  nextTac (vs ++ ihs) (splits ++ #[
    ← `(tactic| all_goals rw [$toTree:ident]),
    ← `(tactic| all_goals try simp only [Option.isSome_some, Option.isSome_none]),
    ← `(tactic| all_goals rw [$ofTree:ident]),
    ← `(tactic| all_goals congr 1),
    ← `(tactic| all_goals try (apply List.ext_getElem (by simp); intro i h1 h2)),
    ← `(tactic| all_goals
      try simp only [$he,*, Option.toList_some, Option.toList_none, List.map_cons,
        List.map_nil, Option.isSome_some, Option.isSome_none, dite_true, dite_false,
        Bool.false_eq_true, ↓reduceDIte]
      try simp only [List.getElem_ofFn]
      try simp (disch := (simp [$he,*]; try omega)) only
        [List.getElem_append_left, List.getElem_append_right]
      simp [$he,*, *])])

/-- The case of `T.toTree_ofTree` for the constructor `c` of a nested type. -/
def nestedToTreeOfTreeCase (x : Ctx) (cs : Array Ctor) (c : Ctor) :
    MacroM (TSyntax `tactic) := do
  let toTree := x.ref "toTree"
  let ofTree := x.ref "ofTree"
  let ar := x.ar
  if c.rIdx.isEmpty then
    let tacs := #[← `(tactic| simp only [$ofTree:ident, $toTree:ident]), ← `(tactic| congr 1),
      ← `(tactic| funext ⟨j, hj⟩), ← `(tactic| simp [$ar:ident] at hj)]
    return ← `(tactic| · $tacs*)
  let he ← simpArgs (helperEqs x cs)
  let ns ← c.idxs.toArray.mapM fun l => hyg s!"n{l}"
  let splits ← (c.lIdx.filter c.isO).toArray.mapM fun l => do
    let v : Ident := ns[l]!
    `(tactic| all_goals cases $v:ident)
  let tacs := splits ++ #[
    ← `(tactic| all_goals rw [$ofTree:ident, $toTree:ident]),
    ← `(tactic| all_goals refine PTree.node_congr (by simp) fun i hi => ?_),
    ← `(tactic| all_goals
      try simp only [$he,*, List.map_ofFn, dite_true, dite_false, ↓reduceDIte,
        List.map_cons, List.map_nil, Option.toList_some, Option.toList_none,
        Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
        Bool.toNat_true, Bool.toNat_false]
      simp only [$ar:ident, List.length_ofFn, Option.toList_some, Option.toList_none,
        Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
        Bool.toNat_true, Bool.toNat_false] at hi
      try simp only [List.getElem_append, List.getElem_singleton, List.length_append,
        List.length_singleton, List.length_ofFn, List.length_map, List.getElem_ofFn,
        List.getElem_map, Function.comp_apply, List.length_cons, List.length_nil,
        Option.toList_some, Option.toList_none, Option.isSome_some, Option.isSome_none,
        Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false, ih]
      (try split_ifs) <;> (try congr 1) <;> (try ext) <;> (try simp) <;> omega)]
  `(tactic| · $tacs*)

/-- `T.ofTree`, the lemmas of the helpers, and the round trips, for a nested type. -/
def nestedTreeCmds (T : Name) (x : Ctx) (cs : Array Ctor) :
    MacroM (Array (TSyntax `command)) := do
  let n := cs.size
  let toTree := x.ref "toTree"
  let ofTree := x.ref "ofTree"
  let alts := (← (List.range n).toArray.mapM fun i => nestedOfTreeAlts x n i cs[i]!).flatten
  let pats := alts.map (·.1)
  let rhss := alts.map (·.2)
  let mut out := #[← `(command| $(mkDoc "A tree as a term."):docComment
    def $(x.declId "ofTree") $(x.implB):bracketedBinder* : $(x.tree) → $(x.ty)
      $[| $pats => $rhss]*)]
  if cs.any (fun c => c.idxs.any c.isL) then
    let xs := raw "xs"
    out := out.push (← `(command| theorem $(x.declId "toTreeL_eq") $(x.implB):bracketedBinder*
        ($xs : List $(x.ty)) :
        List.Vector.toList ($(x.ref "toTreeL") $xs) = List.map $toTree $xs := by
      induction $xs:ident with
      | nil => rfl
      | cons xh xt ih => simp [$(x.ref "toTreeL"):ident, ih]))
  if cs.any (fun c => c.idxs.any c.isO) then
    let o := raw "o"
    out := out.push (← `(command| theorem $(x.declId "toTreeO_eq") $(x.implB):bracketedBinder*
        ($o : Option $(x.ty)) :
        List.Vector.toList ($(x.ref "toTreeO") $o) = List.map $toTree (Option.toList $o) := by
      cases $o:ident <;> rfl))
  let xI := raw "x"
  let c ← hyg "c"
  let rec_ ← recWithMotives T cs c (← `($ofTree ($toTree $c) = $c))
  let rtTacs := #[← `(tactic| induction $xI:ident using $rec_)] ++
    (← cs.mapM (nestedOfTreeToTreeCase x cs)) ++ (← auxCases cs)
  out := out.push (← `(command| theorem $(x.declId "ofTree_toTree") $(x.implB):bracketedBinder*
      ($xI : $(x.ty)) : $ofTree ($toTree $xI) = $xI := by
    $rtTacs*))
  let tI := raw "t"
  let rcPats ← cs.mapM fun c => do
    let vs ← c.vars
    let ns ← c.idxs.toArray.mapM fun l => hyg s!"n{l}"
    dataPat (pick vs c.dIdx ++ pick ns c.lIdx)
  let tacs := #[← `(tactic| rcases a with $rcPats|*)] ++
    (← cs.mapM (nestedToTreeOfTreeCase x cs))
  let seq ← `(tacticSeq| $tacs*)
  return out.push (← `(command| theorem $(x.declId "toTree_ofTree") $(x.implB):bracketedBinder*
      ($tI : $(x.tree)) : $toTree ($ofTree $tI) = $tI := by
    induction $tI:ident with
    | node a cs ih => $seq))

/-- `T.c_primrec` for the constructor `c` of a nested type, summand `i` of `n`. -/
def nestedCtorPrimrecCmd (x : Ctx) (cs : Array Ctor) (n i : ℕ) (c : Ctor) (tys : List Term) :
    MacroM (TSyntax `command) := do
  let k := c.fields.size
  let toTree := x.ref "toTree"
  let qTy ← prodTy tys
  let q := raw "q"
  let qp ← projs q k
  let comps ← c.lIdx.mapM fun l =>
    if c.isO l then `(Option.isSome $(qp[l]!)) else `(List.length $(qp[l]!))
  let sh ← inj n i (← tuple (c.dIdx.map (qp[·]!) ++ comps))
  let built ← `(Option.map $(x.ref "ofTree")
    (PTree.mkOpt ($sh : $(x.shTy)) $(← kids x c qp.toArray)))
  let ctorQ := Syntax.mkApp (← x.ctor c) qp.toArray
  let he ← simpArgs (helperEqs x cs)
  `(command| theorem $(x.declId s!"{c.short}_primrec") $(x.implB ++ x.instB):bracketedBinder* :
      Primrec fun $q : $qTy => $ctorQ := by
    have h : Primrec fun $q : $qTy => $built := by
      try simp only [$he,*]
      fun_prop
    have hs : ∀ $q : $qTy, $built = some $ctorQ := fun $q => by
      rw [PTree.mkOpt, dite_eq_left_of_eq_true (eq_true (by
        simp only [$(x.ar):ident]; (try $(← lenTac):tactic); try omega))]
      have hrt := $(x.ref "ofTree_toTree") $ctorQ
      rw [$toTree:ident] at hrt
      exact congrArg some hrt
    exact (Primrec.option_get (h := fun $q => by rw [hs $q]; rfl) h).of_eq fun $q =>
      Option.some_injective _ ((Option.some_get _).trans (hs $q)))

/-- The arguments of `g_c` in the step of `T.primrec_of_eqns` for a nested type, from the shape
`d` and the children's results `rs`: the data, then the result on each recursive field. -/
def nestedGArgs (c : Ctor) (d rs : Term) : MacroM (List Term) := do
  let k := c.dIdx.length + c.lIdx.length
  let ps ← projs d k
  let lens ← lensOf c ps
  let ch ← `(chunks [$((← c.rIdx.mapM (cnt c lens)).toArray),*] $rs)
  let res ← c.rIdx.zipIdx.mapM fun (l, j) =>
    if c.isL l then `(List.getD $ch $(quote j) [])
    else if c.isO l then `(List.head? (List.getD $ch $(quote j) []))
    else `(List.headI (List.getD $ch $(quote j) []))
  return ps.take c.dIdx.length ++ res

/-- The branch of the step of `T.primrec_of_eqns` for summand `i` of a nested type, on the step's
input `y` and the shape `d`. -/
def nestedBranch (cs : Array Ctor) (i : ℕ) (y d : Term) : MacroM Term := do
  let c := cs[i]!
  let args ← nestedGArgs c d (← `($y.2.2))
  return Syntax.mkApp (raw s!"g_{c.short}") (#[← `($y.1)] ++ args.toArray)

/-- The proof of `Primrec fun z : Q × Dᵢ => nestedBranch cs i z.1 z.2`, from `hg_c`. -/
def nestedBranchPrim (Q : Term) (cs : Array Ctor) (i : ℕ) : MacroM Term := do
  let c := cs[i]!
  let z ← `(z)
  let args ← nestedGArgs c (← `($z.2)) (← `($z.1.2.2))
  `(($(raw s!"hg_{c.short}")).comp (by fun_prop :
      Primrec fun $z : $Q × $(← nestedD c) => ($z.1.1, $(← tuple args))))

/-- The case of the induction in `T.primrec_of_eqns` for the constructor `c` of a nested type. -/
def nestedEqnsCase (x : Ctx) (cs : Array Ctor) (c : Ctor) (step : Ident) :
    MacroM (TSyntax `tactic) := do
  let vs ← c.vars
  let ihs ← c.rIdx.toArray.mapM fun l => hyg s!"ih{l}"
  let h := raw s!"h_{c.short}"
  let toTree := x.ref "toTree"
  if c.rIdx.isEmpty then
    return ← nextTac (vs ++ ihs)
      #[← `(tactic| rw [$h:ident, $toTree:ident, PTree.fold]), ← `(tactic| rfl)]
  let he ← simpArgs (helperEqs x cs)
  let backs ← c.rIdx.toArray.mapM fun l => do
    let ih := ihs[c.rIdx.idxOf l]!
    if c.isL l then `(Lean.Parser.Tactic.simpLemma| ← List.map_congr_left $ih)
    else if c.isO l then `(Lean.Parser.Tactic.simpLemma|
      ← List.map_congr_left (fun c hc => $ih c (Option.mem_def.2 (Option.mem_toList.1 hc))))
    else `(Lean.Parser.Tactic.simpLemma| ← $ih:ident)
  nextTac (vs ++ ihs) #[
    ← `(tactic| rw [$h:ident, $toTree:ident, PTree.fold, ofFn_getElem_eq_map' _ _ _ (by
        simp only [$(x.ar):ident]; try simp only [$he,*, List.length_append,
          List.length_singleton, List.length_map, length_toList_option]
        try omega)]),
    ← `(tactic| simp only [$he,*, List.map_append, List.map_map, List.map_cons, List.map_nil,
        Function.comp_def, $backs,*, List.append_assoc]),
    ← `(tactic| simp only [$step:ident, Sum.elim_inr, Sum.elim_inl]),
    ← `(tactic| repeat rw [chunks_cons_append _ _ _ _ (by simp [length_toList_option])]),
    ← `(tactic| try rw [chunks_singleton _ _ (by simp [length_toList_option])]),
    ← `(tactic| first | rfl | simp [head?_map_toList])]

/-- `T.primrec_of_eqns` for a nested type. -/
def nestedEqnsCmd (T : Name) (x : Ctx) (cs : Array Ctor) : MacroM (TSyntax `command) := do
  let n := cs.size
  let t := toString x.name
  let P := raw "P"
  let σ := raw "σ"
  let f := raw "f"
  let pR := raw "p"
  let qR := raw "q"
  let toTree := x.ref "toTree"
  let gArgs ← cs.mapM fun c => do
    `(bracketedBinder| ($(raw s!"g_{c.short}") :
      $(← arrows ([(P : Term)] ++ c.dataTys ++ (← resTys c σ) ++ [(σ : Term)]))))
  let hEqs ← cs.mapM fun c => do
    let fv : Array Ident := c.rawVars
    let lhs ← `($f $pR $(Syntax.mkApp (← x.ctor c) (fv.map fun v => (v : Term))))
    let res ← c.rIdx.toArray.mapM fun l =>
      if c.isL l then `(List.map ($f $pR) $(fv[l]!))
      else if c.isO l then `(Option.map ($f $pR) $(fv[l]!))
      else `($f $pR $(fv[l]!))
    let rhs := Syntax.mkApp (raw s!"g_{c.short}")
      (#[(pR : Term)] ++ (terms (pick fv c.dIdx)).toArray ++ res)
    let bs : Array Ident := #[pR] ++ fv
    `(bracketedBinder| ($(raw s!"h_{c.short}") : ∀ $bs*, $lhs = $rhs))
  let hPrims ← cs.mapM fun c => do
    let ts := c.dataTys ++ (← resTys c σ)
    let qp ← projs (← `($qR.2)) ts.length
    let app := Syntax.mkApp (raw s!"g_{c.short}") (#[← `($qR.1)] ++ qp.toArray)
    `(bracketedBinder| ($(raw s!"hg_{c.short}") :
      Primrec fun $qR : $P × $(← prodTy ts) => $app))
  let p ← hyg "p"
  let s ← hyg "s"
  let rs ← hyg "rs"
  let d ← hyg "d"
  let stepBody ← if n == 1 then pure (Syntax.mkApp (raw s!"g_{cs[0]!.short}")
      (#[(p : Term)] ++ (← nestedGArgs cs[0]! s rs).toArray))
    else do
      let arms ← cs.mapM fun c => do
        `(fun $d => $(Syntax.mkApp (raw s!"g_{c.short}")
          (#[(p : Term)] ++ (← nestedGArgs c d rs).toArray)))
      `(($(← elimArms arms)) $s)
  let Q ← `($P × ($(x.shTy) × List $σ))
  let step ← hyg "step"
  let stepLines ← sumStepLines Q step (← cs.mapM nestedD) (nestedBranch cs) (nestedBranchPrim Q cs)
  let xH ← hyg "x"
  let c ← hyg "c"
  let rec_ ← recWithMotives T cs c (← `($f $p $c = PTree.fold $step $p ($toTree $c)))
  let indTacs := #[← `(tactic| intro $p $xH), ← `(tactic| induction $xH:ident using $rec_)] ++
    (← cs.mapM fun c => nestedEqnsCase x cs c step) ++ (← auxCases cs)
  let foldX ← `(PTree.fold $step $p ($toTree $xH))
  let tacs := #[← `(tactic| let $step : $P → $(x.shTy) → List $σ → $σ :=
      fun $p $s $rs => $stepBody)] ++ stepLines ++
    #[← `(tactic| have heq : ∀ $p:ident $xH:ident, $f $p $xH = $foldX := by
        $indTacs*), ← eqnsExact x]
  let bs := (← eqnsBinders x) ++ gArgs ++ hEqs ++ hPrims
  primrecOfEqnsCmd x (s!"**Structural recursion on `{t}` is primitive recursive.** The step of a \
    constructor sees\nits data and the results on its recursive fields: a value for a field of \
    type `{t}`, a list of\nvalues for a field of type `List {t}`, an optional value for a field \
    of type `Option {t}`.") bs tacs

/-- The declarations for a nested `T`: some field has type `List T` or `Option T`. A node records
the length of each such list and whether each such option is `some` in its shape, so every tree is
the tree of a term. -/
def generateNested (T : Name) (x : Ctx) (cs : Array Ctor) :
    MacroM (Array (TSyntax `command)) := do
  let n := cs.size
  let t := toString x.name
  let shape ← sumTy (← cs.toList.mapM nestedD)
  let mut out := #[← shapeCmd x (s!"The shapes of `{t}`: one summand per constructor, holding its \
    data and the\nlength of each of its list fields.") shape]
  let mut pats := #[]
  let mut rhss := #[]
  for (c, i) in cs.toList.zipIdx do
    let ns ← c.idxs.toArray.mapM fun l => hyg s!"n{l}"
    let hole ← `(_)
    let pat ← if c.lIdx.isEmpty then pure hole else
      tuple (c.dIdx.map (fun _ => hole) ++ terms (pick ns c.lIdx))
    pats := pats.push (← inj n i pat)
    rhss := rhss.push (← arE c (ns.map fun v => v))
  out := out.push (← arCmd x "The number of children of each shape." pats rhss)
  let d ← hyg "d"
  let arms ← cs.mapM fun c => do
    `(fun $d => $(← arE c (← lensOf c (← projs d (c.dIdx.length + c.lIdx.length)))))
  out := out.push (← factArCmd x n (← elimArms arms))
  out := out.push (← nestedToTreeCmd x cs)
  out := out ++ (← nestedTreeCmds T x cs) ++ (← equivCmds x)
  for (c, i) in cs.toList.zipIdx do
    if c.fields.isEmpty then continue
    let tys ← c.idxs.mapM fun l =>
      if c.isL l then `(List $(x.ty)) else if c.isO l then `(Option $(x.ty))
      else pure (if c.fields[l]!.isRec then x.ty else c.fields[l]!.ty)
    out := out.push (← nestedCtorPrimrecCmd x cs n i c tys)
    out := out.push (← primCtorCmd x c tys)
  return out.push (← nestedEqnsCmd T x cs)

/-- `derive_primcodable T` makes `T` `Primcodable` through its trees; see the module docstring. -/
elab (name := derivePrimcodable) "derive_primcodable " id:ident : command => do
  let T ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let (params, cs) ← readCtors T
  let some (.inductInfo ind) := (← getEnv).find? T | unreachable!
  let inScope := (← getScope).levelNames
  let univs := (ind.levelParams.filter (!inScope.contains ·)).toArray.map mkIdent
  let env ← getEnv
  let projNames := if isStructure env T then getStructureFields env T else #[]
  withRef id do
    let cmds ← liftMacroM do
      let x ← mkCtx T params
      if cs.any (·.fields.any fun f => f.isList || f.isOpt) then generateNested T x cs
      else generate T x cs projNames
    for cmd in cmds do
      -- generic `simp` sets in generated proofs have unused entries by design
      let cmd ← `(command| set_option linter.unusedSimpArgs false in $cmd)
      elabCommand (← if univs.isEmpty then pure cmd else `(command| universe $univs* in $cmd))
end DiagonaLean.Foundations.Computability.DerivePrimcodable
