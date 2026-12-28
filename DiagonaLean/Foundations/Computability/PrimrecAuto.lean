/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Claude Opus
-/
module

public import DiagonaLean.Foundations.Computability.CoreTypes
public import DiagonaLean.Foundations.Computability.PrimrecRules

@[expose] public section

/-! # `primrec_auto`: primitive recursion by walking the call graph

`primrec_auto` proves `Primrec f`, `Primrec₂ f` or `Computable f` (through `Primrec f`) from the
definitions that `f` is built from, with no lemma about them stated first. It applies the theorems
of `PrimrecRules.lean`. It walks the body of `f`:

* a call of a definition with no `fun_prop` lemma: the lemma of that definition is proved first,
  once per choice of its fixed arguments (types, instances, functions), and used as a hypothesis.
  A definition whose function argument depends on the input is unfolded in place, or, if it is
  recursive, proved with the variables of that argument as further arguments;
* a `match`, on any terms, at any depth: it is split on the term it is stuck on, with the recursion
  principle of its type, `T.primrec_of_eqns` from `derive_primcodable`, or a theorem for `ℕ`,
  `List`, `Option`, `Sum`, `Bool` and products;
* a structural recursion, on any one argument with the others fixed: the same principle.
  Course-of-values recursion and nested types go through `primrec_rec`;
* any other recursion, with changing parameters, well-founded or mutual (`measureProof`): by
  `primrec_of_measure`, with the recursive calls read off the equation (`readCalls`), also those
  that `List.map`, `foldr`, `any`, `Option.map` and the like make for each entry, and the equation
  proved while reading (each step by a lemma, each `match` by its matcher or splitter, a script
  as fallback); or, if a call is
  inside the arguments of another, by `primrec_of_measure_nested`, with the equation read as a
  dialogue (`readDialogue`). The measures tried are that of `termination_by`, each number, length
  of a list and size of a term, and their sum (`measures`). The functions of a mutual recursion
  become one function on a sum;
* `if h : c then … else …`, where `h` is used in `l[i]`, `List.head`, `List.getLast` or
  `Option.get`: a lookup with an option (`dite_option`);
* `for` loops over lists and ranges in `Id.run do`, also with `break` but not with `return`, and
  sums over `Finset.range`: folds and sums of lists (`loopLemmas`);
* everything else: `fun_prop`.

```lean
def sq (n : ℕ) : ℕ := n * n + 3
def addAll : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, k => (sq x + k) :: addAll xs (k + x)

example : Primrec₂ addAll := by primrec_auto
```

It has no rule for a recursion without a measure in `ℕ` that it finds, such as a lexicographic one,
for a recursion that changes a function argument (continuations), for `Nat.find`, or for a type
without a recursion principle (use `derive_primcodable`). Nested calls need the decrease of the
measure to follow from the conditions in the equation.

**Goals left.** What the tactic cannot prove it leaves as goals, as small as it can: the lemma of
the one helper it has no rule for, or of a library function that `fun_prop` has no lemma about,
once however often it is used. If nothing was gained, so that the goal left would be the goal
itself, it fails, with the reason; so to see why a goal was left, call `primrec_auto` on it. The
goals left are `Primrec` goals also when the goal is `Computable f`, so they are false for a helper
that is computable but not primitive recursive, such as Ackermann's function.

The tactic adds no declarations, so the lemmas of the helpers are proved again by each call; state a
lemma with `@[fun_prop]` to reuse it.
-/

namespace DiagonaLean.Foundations.Computability.Auto

open Lean Meta Elab Tactic

meta section

/-- Fixed arguments of a helper: its lemma is cached under the helper applied to these. -/
structure Entry where
  /-- The helper as a function of its data arguments. -/
  key : Expr
  /-- `none` while the helper is being proved. -/
  proof? : Option Expr

/-- What to do with a call of a helper: use its lemma (none is needed without data arguments),
or replace the call by its unfolding. -/
inductive Outcome where
  /-- The lemma of the helper, if it has data arguments. -/
  | proved (pf : Option Expr)
  /-- The call, unfolded. -/
  | inline (e : Expr)
  /-- The call is `key` at `args`, and `key` has the lemma `pf`: the local variables in a function
  argument are arguments of `key` too. -/
  | lifted (key : Expr) (tys args : Array Expr) (pf : Expr)

/-- A `match` inside a body, as a function `val` of `n` variables of product type `D`, with a proof
that it is primitive recursive. -/
structure Aux where
  /-- The function. -/
  val : Expr
  /-- The number of its variables. -/
  n : ℕ
  /-- The product of their types. -/
  D : Expr
  /-- The proof. -/
  pf : Expr

/-- The proof of a subgoal, and the lemmas it uses that were added since the start. -/
structure Solved where
  /-- The proof. -/
  proof : Expr
  /-- Auxiliary lemmas of other tactics, which backtracking removes. -/
  aux : Array Name

/-- The state of one call of `primrec_auto`. -/
structure State where
  /-- The context of the goal. Cached lemmas live in it. -/
  base : LocalContext
  /-- The local instances of the goal. -/
  baseInsts : LocalInstances
  /-- The helpers proved, or being proved. -/
  cache : Array Entry := #[]
  /-- The proofs of `Primrec F` found, by `F`, for `F` without local variables. -/
  solved : Std.HashMap Expr Solved := {}
  /-- The helpers that could not be proved without leaving goals, with the reason. -/
  failed : Array (Expr × MessageData) := #[]
  /-- Leave what cannot be proved as a goal, instead of failing. -/
  lenient : Bool := false
  /-- Treat definitions of the core libraries as helpers too, where `fun_prop` has failed. -/
  deep : Bool := false
  /-- The goals left. -/
  left : Array MVarId := #[]
  /-- With `lenient`, a helper that needs its own lemma: its proof is given up as a whole. -/
  cycle : Option Expr := none

/-- The monad of `primrec_auto`. -/
abbrev M := StateRefT State TacticM

/-- Back to the state `s` and `t` after a failed attempt, keeping the complete proofs found and the
failures known since. -/
def rollback (s : State) (t : Tactic.SavedState) : M Unit := do
  let cur ← get
  let found := cur.cache.filter fun e =>
    e.proof?.any (!·.hasExprMVar) && !s.cache.any fun e' => e'.key == e.key && e'.proof?.isSome
  (t.restore : TacticM Unit)
  -- a proof may use an auxiliary lemma of `simp` that is gone now
  let env ← getEnv
  let found := found.filter fun e => e.proof?.any fun p =>
    (p.find? fun u => u.isConst && !env.contains u.constName!).isNone
  let old := s.cache.filter fun e => !found.any (·.key == e.key)
  set { s with
    cache := old ++ found, failed := cur.failed, cycle := cur.cycle, solved := cur.solved }

/-- Leaves the goal `ty`; returns its proof to be. The goal has the context of the goal of
`primrec_auto`, unless it mentions a later variable. -/
def leave (ty : Expr) : M Expr := do
  for g in (← get).left do
    if (← g.getType) == ty then return .mvar g
  let st ← get
  let g ← if (collectFVars {} ty).fvarIds.all st.base.contains then
      withLCtx st.base st.baseInsts <| mkFreshExprSyntheticOpaqueMVar ty
    else mkFreshExprSyntheticOpaqueMVar ty
  modify fun s => { s with left := s.left.push g.mvarId! }
  return g

/-- The libraries whose definitions are left to `fun_prop`. -/
def coreRoots : List Name := [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop]

/-- `fn` is a definition `fun_prop` knows nothing about; with `deep`, also one of `coreRoots`. -/
def isHelper (fn : Name) (deep : Bool) : MetaM Bool := do
  if fn == ``SizeOf.sizeOf then return true
  let env ← getEnv
  let some (.defnInfo _) := env.find? fn | return false
  if let some i := env.getModuleIdxFor? fn then
    if !deep && coreRoots.contains env.header.moduleNames[i.toNat]!.getRoot then return false
  if (← isMatcher fn) || isCasesOnRecursor env fn || env.isProjectionFn fn then return false
  if (← isReducible fn) || (← isInstance fn) then return false
  let thms ← Mathlib.Meta.FunProp.getTheoremsForFunction fn ``Primrec
  return !(thms.any (·.funPropName == ``Primrec))

/-- The projections of a right-nested tuple `p` with `n` components. -/
def projs (p : Expr) : ℕ → MetaM (Array Expr)
  | 0 => pure #[]
  | 1 => pure #[p]
  | k + 1 => do return #[← mkAppM ``Prod.fst #[p]] ++ (← projs (← mkAppM ``Prod.snd #[p]) k)

/-- The product of the types, or `Unit`. -/
def packTy : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit)
  | [t] => pure t
  | t :: ts => do mkAppM ``Prod #[t, ← packTy ts]

/-- The tuple of the values, or `()`. -/
def packVal : List Expr → MetaM Expr
  | [] => pure (mkConst ``Unit.unit)
  | [t] => pure t
  | t :: ts => do mkAppM ``Prod.mk #[t, ← packVal ts]

/-- Beta, `let`s, and projections of explicit pairs. -/
def tidy (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  Core.transform (← zetaReduce e) (post := fun t => do
    let t := t.headBeta
    if t.isAppOfArity ``Prod.fst 3 && t.appArg!.isAppOfArity ``Prod.mk 4 then
      return .visit t.appArg!.appFn!.appArg!
    if t.isAppOfArity ``Prod.snd 3 && t.appArg!.isAppOfArity ``Prod.mk 4 then
      return .visit t.appArg!.appArg!
    if let .proj ``Fin 0 i := t then
      if i.isAppOfArity ``Fin.mk 3 then return .visit i.getAppArgs[1]!
    if t.isAppOfArity ``Fin.val 2 && t.appArg!.isAppOfArity ``Fin.mk 3 then
      return .visit t.appArg!.getAppArgs[1]!
    return .done t)

/-- `ty` is a type with a `Primcodable` instance. -/
def hasPrimcodable (ty : Expr) : MetaM Bool := do
  try
    let .sort u ← whnf (← inferType ty) | return false
    if u.isZero then return false
    return (← synthInstance? (← mkAppM ``Primcodable #[ty])).isSome
  catch _ => return false

/-- A `casesOn` on some constructors, with a default, which Lean generates for a `match`. -/
def isSparse (n : Name) : Bool := match n with
  | .str _ s => "_sparseCasesOn".isPrefixOf s
  | _ => false

/-- A stuck `match` unfolded to the `casesOn` or the comparison with a literal at its head. -/
partial def expandMatch (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  let .const n lvls := e.getAppFn | return e
  unless (← isMatcher n) || isSparse n do return e
  let info ← getConstInfo n
  let some v := info.value? (allowOpaque := true) | return e
  let e' ← whnfCore ((v.instantiateLevelParams info.levelParams lvls).beta e.getAppArgs)
  -- a `casesOn` that stays stuck is kept folded
  if isSparse n && e'.getAppFn.constName?.any (· matches .str _ "rec") then return e
  expandMatch e'

/-- The term a stuck `match` (or `casesOn`) is waiting for. -/
partial def stuckOn (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfCore e
  let .const n lvls := e.getAppFn | return none
  let env ← getEnv
  if let some (.recInfo ri) := env.find? n then
    let some major := e.getAppArgs[ri.getMajorIdx]? | return none
    if let some d ← stuckOn major then return some d
    return some major
  if isCasesOnRecursor env n then
    let .inductInfo ii ← getConstInfo n.getPrefix | return none
    let major := e.getAppArgs[ii.numParams + 1 + ii.numIndices]!
    if let some d ← stuckOn major then return some d
    return some major
  if (← isMatcher n) || isSparse n then
    let info ← getConstInfo n
    let some v := info.value? (allowOpaque := true) | return none
    return ← stuckOn ((v.instantiateLevelParams info.levelParams lvls).beta e.getAppArgs)
  return none

/-- `t` is a full application of a `match`, a `casesOn` or a recursor. -/
def isMatchApp (t : Expr) : MetaM Bool := do
  let .const n _ := t.getAppFn | return false
  if let some i ← getMatcherInfo? n then return t.getAppNumArgs ≥ i.arity
  if let some (.recInfo ri) := (← getEnv).find? n then return t.getAppNumArgs > ri.getMajorIdx
  return isCasesOnRecursor (← getEnv) n || isSparse n

/-- The elements of `Fin n`, for a literal `n` up to 64, or of a type whose constructors have no
fields. -/
def elements (T : Expr) : MetaM (Option (Array Expr)) := do
  let T ← whnfR T
  if T.isAppOfArity ``Fin 1 then
    let some n ← evalNat (← instantiateMVars T.appArg!) | return none
    if n > 64 then return none
    return some (← (Array.range n).mapM fun k => do
      let v := mkRawNatLit k
      mkAppOptM ``Fin.mk #[T.appArg!, v, ← mkDecideProof (← mkAppM ``LT.lt #[v, T.appArg!])])
  let .const n lvls := T.getAppFn | return none
  let some (.inductInfo ii) := (← getEnv).find? n | return none
  if ii.numIndices > 0 || ii.type.isProp then return none
  let cs ← ii.ctors.mapM getConstInfoCtor
  unless cs.all (·.numFields == 0) do return none
  return some (cs.toArray.map fun c => mkAppN (mkConst c.name lvls) T.getAppArgs)

/-- The recursion principle for a type. -/
def ruleFor (ty : Expr) : MetaM (Option Name) := do
  let .const n _ := (← whnfR ty).getAppFn | return none
  match n with
  | ``Nat => return some ``primrec₂_of_nat_eqns
  | ``List => return some ``primrec₂_of_list_eqns
  | ``Option => return some ``of_option_eqns
  | ``Sum => return some ``of_sum_eqns
  | ``Bool => return some ``of_bool_eqns
  | ``Prod => return some ``of_prod_eqns
  | _ =>
    let r := n ++ `primrec_of_eqns
    return if (← getEnv).contains r then some r else none

/-! #### Reading a recursion off its equation -/

/-- The arguments of the recursive calls in a term: a list of known length, or a term for the
list. -/
inductive Calls where
  /-- A list of known length. -/
  | lit (xs : Array Expr)
  /-- A term for the list. -/
  | dyn (e : Expr)
deriving Inhabited

/-- A function of a recursion: the recursion is over the sum of the arguments of its functions, with
values in the sum of their values, or in the common type of the values. -/
structure Member where
  /-- The function. -/
  fn : Name
  /-- The function of its data arguments. -/
  key : Expr
  /-- The types of these. -/
  tys : Array Expr
  /-- Their product. -/
  D : Expr
  /-- The type of its values. -/
  σ : Expr
  /-- Its unfolding equation. -/
  eqn : Name
deriving Inhabited

/-- What `readCalls` needs to know about a recursion. -/
structure RecFn where
  /-- Its functions. -/
  members : Array Member
  /-- The type of all arguments. -/
  D : Expr
  /-- The type of all values. -/
  V : Expr
  /-- The default value, for lookups. -/
  dflt : Expr
  /-- The variables that the list of calls cannot mention: the values of the calls, and variables
  bound in the term. -/
  hidden : Array Expr
  /-- In proof mode, the function of the recursion on all arguments: `readCalls` then proves its
  reading. -/
  G? : Option Expr := none

/-- `x`, of the type at position `i` of `tys`, in the right-nested sum of `tys`. -/
def inject (tys : List Expr) (i : ℕ) (x : Expr) : MetaM Expr := do
  match tys, i with
  | [_], _ | [], _ => return x
  | t :: ts, 0 => mkAppOptM ``Sum.inl #[t, ← sumTy ts, x]
  | t :: ts, i + 1 => do mkAppOptM ``Sum.inr #[t, ← sumTy ts, ← inject ts i x]
where
  /-- The right-nested sum of the types. -/
  sumTy : List Expr → MetaM Expr
    | [] => pure (mkConst ``Empty)
    | [t] => pure t
    | t :: ts => do mkAppM ``Sum #[t, ← sumTy ts]

/-- The function on a right-nested sum that is `fs` on the summands. -/
def elimSum : List Expr → MetaM Expr
  | [] => throwError "primrec_auto: internal error (sum)"
  | [f] => pure f
  | f :: fs => do mkAppM ``Sum.elim #[f, ← elimSum fs]

/-- The values of all functions have one type. -/
def RecFn.oneType (r : RecFn) : Bool := r.members.all (·.σ == r.V)

/-- The value `v` of function `i`, as a value of the recursion. -/
def RecFn.toValue (r : RecFn) (i : ℕ) (v : Expr) : MetaM Expr :=
  if r.oneType then pure v else inject (r.members.map (·.σ)).toList i v

/-- The value of function `i`, from a value of the recursion. -/
def RecFn.ofValue (r : RecFn) (i : ℕ) (v : Expr) : MetaM Expr := do
  if r.oneType then return v
  let σ := r.members[i]!.σ
  let fs ← (List.range r.members.size).mapM fun j =>
    withLocalDeclD `v r.members[j]!.σ fun v => do
      mkLambdaFVars #[v] (← if i == j then pure v else mkAppOptM ``Inhabited.default #[σ, none])
  return (← elimSum fs).beta #[v]

/-- `e` mentions a function of the recursion. -/
def RecFn.occursIn (r : RecFn) (e : Expr) : Bool :=
  (e.find? fun t => r.members.any fun m => t.isConstOf m.fn).isSome

/-- The call `e`, as an argument of the recursion, and the function called. -/
def RecFn.call? (r : RecFn) (e : Expr) : MetaM (Option (ℕ × Expr)) := do
  for h : i in [0:r.members.size] do
    let m := r.members[i]
    unless e.getAppFn.isConstOf m.fn do continue
    let (ys, _, b) ← lambdaMetaTelescope m.key
    if ← isDefEq b e then
      let x ← packVal (← ys.mapM fun y => instantiateMVars y).toList
      return some (i, ← inject (r.members.map (·.D)).toList i x)
  return none

/-- The application `e` of a `match` to more arguments, with these moved into the branches. -/
def pushArgs (m : MatcherApp) : MetaM Expr := do
  if m.remaining.isEmpty then return m.toExpr
  let alts ← m.alts.mapM fun a => do
    let k ← forallTelescope (← inferType a) fun ys _ => pure ys.size
    -- the variables of the pattern come first, then the arguments of a function
    let k := min k (← lambdaTelescope a fun ys _ => pure ys.size)
    let n ← patternArity m a k
    lambdaBoundedTelescope a n fun ys b => mkLambdaFVars ys (b.beta m.remaining)
  let σ ← inferType m.toExpr
  let motive ← lambdaTelescope m.motive fun ys _ => mkLambdaFVars ys σ
  return { m with motive, alts, remaining := #[] }.toExpr
where
  /-- The number of variables of the pattern of the alternative `a`. -/
  patternArity (m : MatcherApp) (a : Expr) (dflt : ℕ) : MetaM ℕ := do
    let some i := m.alts.findIdx? (· == a) | return dflt
    let ty ← inferType (mkAppN (mkConst m.matcherName m.matcherLevels.toList) m.params)
    forallTelescope ty fun xs _ => do
      let x := xs[1 + m.discrs.size + i]!
      forallTelescope (← inferType x) fun ys _ => pure ys.size

/-- The list as a term. -/
def Calls.toTerm (D : Expr) : Calls → MetaM Expr
  | .lit xs => mkListLit D xs.toList
  | .dyn e => pure e

/-- Concatenation. -/
def Calls.append (D : Expr) : Calls → Calls → MetaM Calls
  | .lit xs, .lit ys => return .lit (xs ++ ys)
  | .lit #[], c | c, .lit #[] => return c
  | a, b => return .dyn (← mkAppM ``HAppend.hAppend #[← a.toTerm D, ← b.toTerm D])

/-- The values `rs` from position `off` on, without those of the calls `c`. -/
def Calls.skip (c : Calls) (rs : Expr) (off : ℕ) : MetaM (Expr × ℕ) := do
  match c with
  | .lit xs => return (rs, off + xs.size)
  | .dyn e =>
    let rs ← if off = 0 then pure rs else mkAppM ``List.drop #[mkNatLit off, rs]
    return (← mkAppM ``List.drop #[← mkAppM ``List.length #[e], rs], 0)

/-- The branches of a `match` application `m`, each with the number of variables of its pattern. -/
def branches (m : MatcherApp) : MetaM (Array (Expr × ℕ)) :=
  m.alts.mapM fun a => do
    return (a, ← forallTelescope (← inferType a) fun ys _ => pure ys.size)

/-- `m` with other branches, with values in `σ`. -/
def withBranches (m : MatcherApp) (σ : Expr) (alts : Array Expr) : MetaM Expr := do
  let motive ← lambdaTelescope m.motive fun ys _ => mkLambdaFVars ys σ
  let lvls ← match m.uElimPos? with
    | some i => pure (m.matcherLevels.set! i (← getLevel σ))
    | none => pure m.matcherLevels
  return { m with motive, matcherLevels := lvls, alts }.toExpr

/-! #### Proofs of the reading

In proof mode (`RecFn.G?` given), `readCalls` also proves that the term with the calls replaced
agrees with the term, once the values from position `off` on start with the values of the calls:
`∀ t, rs.drop off = c.map G ++ t → e' = e`. Each way of reading has its step (`read_getD`,
`read_left`, `read_dite`, …, in `PrimrecRules.lean`); a `match` is proved by its own matcher, whose
branches reduce on their patterns. A step that does not apply gives no proof, and the equation is
then proved by a script. -/

/-- The hypothesis of a proof of reading: the values from `off` on start with those of `c`. -/
def readHyp (G rs : Expr) (off : ℕ) (c t : Expr) : MetaM Expr := do
  mkEq (← mkAppM ``List.drop #[mkNatLit off, rs])
    (← mkAppM ``HAppend.hAppend #[← mkAppM ``List.map #[G, c], t])

/-- `fun t h => body t h`: a proof of `∀ t, rs.drop off = c.map G ++ t → e' = e`. -/
def readPf (r : RecFn) (G rs : Expr) (off : ℕ) (c : Calls) (e' e : Expr)
    (body : Expr → Expr → MetaM Expr) : MetaM Expr := do
  withLocalDeclD `t (← mkAppM ``List #[r.V]) fun t => do
    withLocalDeclD `h (← readHyp G rs off (← c.toTerm r.D) t) fun h => do
      mkLambdaFVars #[t, h] (← mkExpectedTypeHint (← body t h) (← mkEq e' e))

/-- From the hypothesis `h` for the calls `ab = a.append b`, the hypothesis for `a`, followed by
the values of `b` and then `t`. -/
def splitHyp (r : RecFn) (G rs : Expr) (off : ℕ) (a b ab : Calls) (t h : Expr) :
    MetaM (Expr × Expr) := do
  let u ← mkAppM ``HAppend.hAppend #[← mkAppM ``List.map #[G, ← b.toTerm r.D], t]
  let ty ← readHyp G rs off (← a.toTerm r.D) u
  let empty (c : Calls) : Bool := c matches .lit #[]
  let h' ← if empty a || empty b || ab matches .lit _ then pure h else mkAppM ``read_left #[h]
  return (← mkExpectedTypeHint h' ty, u)

/-- From the hypothesis `h` for the calls `a` followed by the values `u`, the hypothesis for the
values after `a`, as `Calls.skip` gives their position. -/
def skipHyp (rs : Expr) (off : ℕ) (a : Calls) (u h : Expr) : MetaM Expr := do
  let (rs', off') ← a.skip rs off
  let ty ← mkEq (← mkAppM ``List.drop #[mkNatLit off', rs']) u
  match a with
  | .lit #[] => mkExpectedTypeHint h ty
  | .lit _ => mkExpectedTypeHint (← mkAppM ``read_right_lit #[h]) ty
  | .dyn _ => mkExpectedTypeHint (← mkAppM ``read_right_dyn #[h]) ty

/-- The equation `eqn` of a matcher at its application `occ`, with its hypotheses (that the
earlier patterns do not apply) among `hyps`: the right-hand side and the proof. -/
def matchEqnAt (eqn : Name) (occ : Expr) (hyps : Array Expr) : MetaM (Expr × Expr) := do
  let thm ← mkConstWithFreshMVarLevels eqn
  let (xs, _, ty) ← forallMetaTelescopeReducing (← inferType thm)
  let some (_, l, r) := ty.eq? | throwError "primrec_auto: internal (match equation)"
  -- argument by argument: as a whole, the application on a pattern would reduce first
  unless l.getAppNumArgs == occ.getAppNumArgs && (← isDefEq l.getAppFn occ.getAppFn) &&
      (← (l.getAppArgs.zip occ.getAppArgs).allM fun (a, b) => isDefEq a b) do
    throwError "primrec_auto: internal (match equation)"
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let xt ← inferType x
      let some h ← hyps.findM? fun h => do isDefEq xt (← inferType h)
        | throwError "primrec_auto: internal (match hypothesis)"
      x.mvarId!.assign h
  return (← instantiateMVars r, ← instantiateMVars (mkAppN thm xs))

/-- The applications of the matcher `n` in `e`, cut to `arity` arguments, without repetitions. -/
partial def matcherApps (n : Name) (arity : ℕ) (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .app .. =>
    let acc := e.getAppArgs.foldl (fun acc a => matcherApps n arity a acc) acc
    if e.getAppFn.isConstOf n && e.getAppNumArgs ≥ arity && !e.hasLooseBVars then
      let occ := mkAppN e.getAppFn (e.getAppArgs.extract 0 arity)
      if acc.contains occ then acc else acc.push occ
    else acc
  | .lam _ t b _ | .forallE _ t b _ => matcherApps n arity b (matcherApps n arity t acc)
  | .mdata _ b => matcherApps n arity b acc
  | _ => acc

/-- `ty` with every application of the matcher `m` rewritten by its equation `eqn`, and a function
from proofs of the result to proofs of `ty`. -/
def rewriteMatches (m : MatcherApp) (eqn : Name) (hyps : Array Expr) (ty : Expr) :
    MetaM (Expr × (Expr → MetaM Expr)) := do
  let arity := m.params.size + 1 + m.discrs.size + m.alts.size
  -- the applications, without the arguments after the branches
  let occs := matcherApps m.matcherName arity ty #[]
  let mut ty' := ty
  let mut steps : Array (Expr × Expr) := #[]
  for occ in occs do
    let (rhs, eq) ← matchEqnAt eqn occ hyps
    let Φ ← withLocalDeclD `z (← inferType occ) fun z => do
      mkLambdaFVars #[z] (ty'.replace fun u => if u == occ then some z else none)
    steps := steps.push (Φ, eq)
    ty' := ty'.replace fun u => if u == occ then some rhs else none
  return (ty', fun pf => steps.foldrM (init := pf) fun (Φ, eq) pf => do
    mkEqMPR (← mkCongrArg Φ eq) pf)

/-- A proof of `P m.discrs` by the matcher of `m`, with the motive `P` on its discriminants:
`alt j ys ty` proves branch `j`, of type `ty`, under the variables `ys` of its pattern, `ks[j]` of
them. When a branch does not reduce on its pattern (the patterns overlap), by the splitter of the
matcher, rewriting each application of the matcher by its equation. -/
def matchElim (m : MatcherApp) (ks : Array ℕ) (P : Array Expr → MetaM Expr)
    (alt : ℕ → Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  let some i := m.uElimPos? | throwError "primrec_auto: a match that only eliminates into Prop"
  let lvls := m.matcherLevels.set! i Level.zero
  let motive ← lambdaBoundedTelescope m.motive m.discrs.size fun ds _ => do
    mkLambdaFVars ds (← P ds)
  for j in [0:m.alts.size] do
    unless m.altNumParams[j]! == ks[j]! do
      throwError "primrec_auto: a match whose branches are functions"
  let f := mkAppN (mkConst m.matcherName lvls.toList) (m.params.push motive ++ m.discrs)
  try
    let alts ← forallBoundedTelescope (← inferType f) m.alts.size fun as _ => do
      as.mapIdxM fun j a => do
        forallBoundedTelescope (← inferType a) ks[j]! fun ys body => do
          mkLambdaFVars ys (← alt j ys body.headBeta)
    return mkAppN f alts
  catch _ =>
    let eqns ← Match.getEquationsFor m.matcherName
    let sinfo := eqns.splitterMatchInfo
    let sl := (← getConstInfo eqns.splitterName).levelParams.length
    let lvls := if sl == lvls.size then lvls else lvls.eraseIdx! i
    let f := mkAppN (mkConst eqns.splitterName lvls.toList) (m.params.push motive ++ m.discrs)
    let alts ← forallBoundedTelescope (← inferType f) m.alts.size fun as _ => do
      as.mapIdxM fun j a => do
        forallBoundedTelescope (← inferType a) sinfo.altNumParams[j]! fun zs body => do
          -- the variables of the pattern, then the hypotheses that earlier patterns do not apply;
          -- a pattern without variables takes `()` in the matcher
          let k := ks[j]!
          let unitArg ← if k == 1 then do
              let some a := m.alts[j]? | pure false
              let aty ← inferType a
              pure (aty.isForall && aty.bindingDomain!.isConstOf ``Unit) else pure false
          let (ys, hyps) ← if unitArg && !(zs[0]?.isSome &&
                (← inferType zs[0]!).isConstOf ``Unit) then
              pure (#[mkConst ``Unit.unit], zs)
            else pure (zs.extract 0 k, zs.extract k zs.size)
          let (body', back) ← rewriteMatches m eqns.eqnNames[j]! hyps body.headBeta
          mkLambdaFVars zs (← back (← alt j ys body'))
    return mkAppN f alts

/-- A proof of `e'`'s agreement with `e`, when the two are applications of the same function to
arguments `as'` and `as` that agree by `pfs` (`none` for an argument that is unchanged). -/
def congrArgs (fn : Expr) (as' as : Array Expr) (pfs : Array (Option Expr)) : MetaM Expr := do
  let mut pf ← mkEqRefl fn
  for a' in as', a in as, p in pfs do
    pf ← match p with
      | none => if a' == a then mkCongrFun pf a else throwError "primrec_auto: internal (congr)"
      | some p => mkCongr pf p
  return pf

/-- What `readCalls` returns: the calls, the term with the calls replaced, and in proof mode a proof
that the two agree. -/
abbrev Read := Calls × Expr × Option Expr

/-- The recursive calls in `e`, and `e` with the calls replaced by their values: entry `i` of the
calls has entry `off + i` of `rs`. The branches of a `match` or an `if` list their own calls; when
the choice depends on the value of a call or on a bound variable, the calls of all branches are
listed. An operation on a list whose function makes calls (`listOp?`) lists the calls for all
entries, and is applied to the entries paired with the values of their calls. In proof mode, also a
proof of `∀ t, rs.drop off = c.map G ++ t → e' = e`, when every step has one. -/
partial def readCalls (r : RecFn) (rs : Expr) (off : ℕ) (e : Expr) : MetaM Read := do
  let has := r.occursIn
  -- a proof, in proof mode, from the proofs `ps` of the parts; `none` if a step fails
  let proof (ps : Array (Option Expr)) (c : Calls) (e' : Expr)
      (body : Expr → Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
    let some G := r.G? | return none
    if ps.any (·.isNone) then return none
    try some <$> readPf r G rs off c e' e (body G) catch _ => return none
  unless has e do
    return (.lit #[], e, ← proof #[] (.lit #[]) e fun _ _ _ => mkEqRefl e)
  let depends (e : Expr) : Bool := has e || r.hidden.any (e.containsFVar ·.fvarId!)
  let fail {β : Type} (m : MessageData) : MetaM β :=
    throwError "primrec_auto: the recursion {m}{indentExpr e}"
  -- a branch, under the variables of its pattern
  let branch (b : Expr) (k : ℕ) : MetaM (Expr × Expr × Option Expr) :=
    lambdaBoundedTelescope b k fun ys b => do
      let (c, b, p) ← readCalls r rs off b
      return (← mkLambdaFVars ys (← c.toTerm r.D), ← mkLambdaFVars ys b,
        ← p.mapM (mkLambdaFVars ys ·))
  let isChoice := e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5
  if isChoice || e.isAppOfArity ``Decidable.decide 2 then
    let c := e.getAppArgs[if isChoice then 1 else 0]!
    if has c then
      -- the calls in the condition come first, or the operation on a list that makes them; the
      -- `Decidable` instance mentions them too
      let some call := c.find? fun u => !u.hasLooseBVars &&
          (has u && (listOp? u).isSome || r.members.any fun m =>
            u.getAppFn.isConstOf m.fn && u.getAppNumArgs == m.key.getLambdaBody.getAppNumArgs)
        | fail "has a call under a binder in the condition of"
      let (c₁, v, p₁) ← readCalls r rs off call
      let (rs', off') ← c₁.skip rs off
      let e₂ := e.replace fun u => if u == call then some v else none
      let (c₂, e', p₂) ← readCalls r rs' off' e₂
      let cs ← c₁.append r.D c₂
      return (cs, e', ← proof #[p₁, p₂] cs e' fun G t h => do
        let (h₁, u) ← splitHyp r G rs off c₁ c₂ cs t h
        let h₂ ← skipHyp rs off c₁ u h₁
        -- the term as a function of the call
        let Φ ← withLocalDeclD `z (← inferType call) fun z => do
          mkLambdaFVars #[z] (e.replace fun u => if u == call then some z else none)
        check Φ
        mkEqTrans (mkApp2 p₂.get! t h₂) (← mkCongrArg Φ (mkApp2 p₁.get! u h₁)))
  if isChoice then
    let #[σ, c, inst, t, f] := e.getAppArgs | unreachable!
    if depends c then return ← readArgs e
    let k := if e.isAppOf ``dite then 1 else 0
    let (ht, t', pt) ← branch t k
    let (hf, f', pf) ← branch f k
    let free (h : Expr) : Bool := k = 0 || !h.bindingBody!.hasLooseBVars
    let h ← if free ht && free hf then
        let un (h : Expr) : Expr := if k = 0 then h else h.bindingBody!
        mkAppOptM ``ite #[none, c, inst, un ht, un hf]
      else mkAppOptM ``dite #[none, c, inst, ht, hf]
    let e' := mkAppN e.getAppFn #[σ, c, inst, t', f']
    return (.dyn h, e', ← proof #[pt, pf] (.dyn h) e' fun G tl hh => do
      -- everything as a function of the proof of the condition or of its negation
      let asFn (neg : Bool) (b : Expr) : MetaM Expr := do
        if k = 1 then return b
        withLocalDeclD `hc (if neg then mkNot c else c) fun hc => mkLambdaFVars #[hc] b
      let (L₁, L₂) := (← asFn false ht, ← asFn true hf)
      let D ← mkAppM ``List #[r.D]
      let hh' ← mkExpectedTypeHint hh
        (← readHyp G rs off (← mkAppOptM ``dite #[D, c, inst, L₁, L₂]) tl)
      let side (neg : Bool) (p : Expr) : MetaM Expr :=
        withLocalDeclD `hc (if neg then mkNot c else c) fun hc => do
          mkLambdaFVars #[hc] (if k = 1 then mkApp (mkApp p hc) tl else mkApp p tl)
      let res ← mkAppM ``read_dite #[hh', ← side false pt.get!, ← side true pf.get!]
      return res)
  if let some m ← matchMatcherApp? e then
    unless m.remaining.isEmpty do
      let pushed ← pushArgs m
      let (c, e', p) ← readCalls r rs off pushed
      return (c, e', ← proof #[p] c e' fun _ t h => do
        -- the arguments moved into the branches are the arguments of the `match`
        let back ← matchElim m m.altNumParams
          (fun ds => do mkEq (← pushArgs { m with discrs := ds }) { m with discrs := ds }.toExpr)
          fun _ _ ty => do
            let some (_, a, b) := ty.eq? | throwError "primrec_auto: internal (match)"
            unless ← isDefEq a b do throwError "primrec_auto: a match that does not reduce"
            mkEqRefl a
        mkEqTrans (mkApp2 p.get! t h) back)
    if !(m.discrs.any depends) then
      let bks ← branches m
      let bs ← bks.mapM fun (a, k) => branch a k
      let hs := bs.map (·.1)
      let alts := bs.map (·.2.1)
      let e' := { m with alts }.toExpr
      let D ← mkAppM ``List #[r.D]
      let H ← withBranches m D hs
      return (.dyn H, e', ← proof (bs.map (·.2.2)) (.dyn H) e' fun G t h => do
        let P (ds : Array Expr) : MetaM Expr := do
          let md := { m with discrs := ds }
          mkArrow (← readHyp G rs off (← withBranches md D hs) t)
            (← mkEq { md with alts }.toExpr md.toExpr)
        let el ← matchElim m (bks.map (·.2)) P fun j ys ty => do
          withLocalDeclD `h (← readHyp G rs off (hs[j]!.beta ys) t) fun h' => do
            let lam ← mkLambdaFVars #[h'] (mkApp2 ((bs[j]!.2.2.get!).beta ys) t h')
            unless ← isDefEq (← inferType lam) ty do
              throwError "primrec_auto: a match that does not reduce"
            return lam
        return mkApp el h)
  if let some m := r.members.find? fun m => e.getAppFn.isConstOf m.fn then
    if e.getAppArgs.any fun a => has a || r.hidden[0]?.any (a.containsFVar ·.fvarId!) then
      fail "has a call inside the arguments of another call:"
    if e.getAppNumArgs < m.key.getLambdaBody.getAppNumArgs then
      return ← readCalls r rs off (← etaExpand e)
    let some (i, arg) ← r.call? e | fail "has a call at other types or functions:"
    let e' ← r.ofValue i (← mkAppM ``List.getD #[rs, mkNatLit off, r.dflt])
    return (.lit #[arg], e', ← proof #[] (.lit #[arg]) e' fun _ _ h => do
      let ofV ← withLocalDeclD `v r.V fun v => do mkLambdaFVars #[v] (← r.ofValue i v)
      let pf ← mkCongrArg ofV (← mkAppM ``read_getD #[r.dflt, h])
      let some (_, _, b) := (← inferType pf).eq? | throwError "primrec_auto: internal (call)"
      unless ← isDefEq b e do throwError "primrec_auto: internal (call value)"
      return pf)
  if let some (fi, li, pos) := listOp? e then
    let args := e.getAppArgs
    let (f, l) := (args[fi]!, args[li]!)
    let others := (List.range args.size).filter fun i => i != fi && i != li
    if !has l && !(others.any fun i => has args[i]!) &&
        !r.hidden.any (l.containsFVar ·.fvarId!) then
      let lty ← whnfR (← inferType l)
      let α := lty.appArg!
      let Vs ← mkAppM ``List #[r.V]
      -- the function over an entry `q.1` with the values `q.2` of its calls, and the proof for it
      let read ← withLocalDeclD `q (← mkAppM ``Prod #[α, Vs]) fun q => do
        let vs ← mkAppM ``Prod.snd #[q]
        let fty ← inferType f
        let (c, b, p) ← withLocalDeclsD (← binders fty pos α) fun ys => do
          let ys := ys.insertIdx! pos (← mkAppM ``Prod.fst #[q])
          let others := ys.eraseIdx! pos
          let (c, b, p) ← readCalls { r with hidden := r.hidden ++ others } vs 0 (f.beta ys)
          let c ← c.toTerm r.D
          if others.any fun y => c.containsFVar y.fvarId! then
            fail "has a call that depends on a variable bound in"
          let zs := others.insertIdx! pos q
          return (c, ← mkLambdaFVars zs b, ← p.mapM (mkLambdaFVars zs ·))
        if c.containsFVar vs.appArg!.fvarId! && (c.find? (· == vs)).isSome then
          fail "has a call inside the arguments of another call:"
        return (← mkLambdaFVars #[q] c, b, p)
      let (c, f', pIn) := read
      -- the calls of an entry
      let h ← withLocalDeclD `y α fun y => do
        let d ← mkListLit r.V []
        mkLambdaFVars #[y] (← tidy (c.beta #[← mkAppM ``Prod.mk #[y, d]]))
      let rs' ← if off = 0 then pure rs else mkAppM ``List.drop #[mkNatLit off, rs]
      let isOpt := lty.isAppOfArity ``Option 1
      let l' ← mkAppM (if isOpt then ``optVals else ``withVals) #[h, l, rs']
      let entries ← if isOpt then mkAppM ``Option.toList #[l] else pure l
      let calls ← mkAppM ``List.flatMap #[h, entries]
      -- the types of entries are found again
      let explicit ← forallTelescope (← inferType e.getAppFn) fun xs _ => xs.mapM fun x =>
        return (← x.fvarId!.getBinderInfo).isExplicit
      let build (f' l' : Expr) : MetaM Expr := do
        let args' := (List.range args.size).toArray.map fun i =>
          if i == fi then some f' else if i == li then some l' else
            if explicit[i]! then some args[i]! else none
        mkAppOptM e.getAppFn.constName! args'
      let e' ← build f' l'
      return (.dyn calls, e', ← proof #[pIn] (.dyn calls) e' fun G t hh => do
        let pIn := pIn.get!
        -- the entries with the values of their calls
        let g ← withLocalDeclD `a α fun a => do
          mkLambdaFVars #[a] (← mkAppM ``Prod.mk #[a, ← mkAppM ``List.map #[G, h.beta #[a]]])
        let W ← mkAppM (if isOpt then ``read_optVals else ``read_withVals) #[h, l, hh]
        let Φ ← withLocalDeclD `L (← inferType l') fun L => do mkLambdaFVars #[L] (← build f' L)
        let step₁ ← mkCongrArg Φ W
        -- `f'` at an entry paired with its values is `f` at the entry
        let hf ← withLocalDeclsD (← binders (← inferType f) pos α) fun ys => do
          withLocalDeclD `a α fun a => do
            let zs := ys.insertIdx! pos a
            let ga := g.beta #[a]
            let X ← mkAppM ``List.map #[G, h.beta #[a]]
            let nil ← mkListLit r.V []
            let h0 ← mkExpectedTypeHint (← mkEqSymm (← mkAppM ``List.append_nil #[X]))
              (← readHyp G (← mkAppM ``Prod.snd #[ga]) 0 (h.beta #[a]) nil)
            mkLambdaFVars zs (mkApp2 (pIn.beta (ys.insertIdx! pos ga)) nil h0)
        let thm := match e.getAppFn.constName! with
          | ``List.map => ``read_map | ``List.flatMap => ``read_flatMap
          | ``List.filterMap => ``read_filterMap | ``List.foldr => ``read_foldr
          | ``List.foldl => ``read_foldl | ``List.any => ``read_any | ``List.all => ``read_all
          | ``List.countP => ``read_countP | ``Option.map => ``read_optionMap
          | ``Option.bind => ``read_optionBind | _ => ``read_optionElim
        let init := match e.getAppFn.constName! with
          | ``List.foldr | ``List.foldl | ``Option.elim => #[args[3]!]
          | _ => #[]
        let step₂ ← mkAppM thm (#[f, f', g] ++ init ++ #[l, hf])
        mkEqTrans step₁ step₂)
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun y => do
      let (c, b, p) ← readCalls { r with hidden := r.hidden.push y } rs off (b.instantiate1 y)
      if (← c.toTerm r.D).containsFVar y.fvarId! then
        fail "has a call that depends on a variable bound in"
      let e' ← mkLambdaFVars #[y] b
      -- the proof is built under `y`, and does not mention it
      let pf ← match r.G?, p with
        | some G, some p =>
          try some <$> readPf r G rs off c e' e fun t h => do
              mkFunExt (← mkLambdaFVars #[y] (mkApp2 p t h))
          catch _ => pure none
        | _, _ => pure none
      return (c, e', pf)
  | .app .. => readArgs e
  | _ => fail "has a function that is not applied in"
where
  /-- An operation that applies a function to the entries of a list, or the value of an option: the
  positions of the function and the list, and which argument of the function is the entry. -/
  listOp? (e : Expr) : Option (ℕ × ℕ × ℕ) := do
    let .const n _ := e.getAppFn | none
    let (arity, p) ← [(``List.map, 4, (2, 3, 0)), (``List.flatMap, 4, (2, 3, 0)),
      (``List.filterMap, 4, (2, 3, 0)), (``List.foldr, 5, (2, 4, 0)), (``List.foldl, 5, (2, 4, 1)),
      (``List.any, 3, (2, 1, 0)), (``List.all, 3, (2, 1, 0)), (``List.countP, 3, (1, 2, 0)),
      (``Option.map, 4, (2, 3, 0)), (``Option.bind, 4, (3, 2, 0)),
      (``Option.elim, 5, (4, 2, 0))].lookup n
    guard (e.getAppNumArgs == arity)
    return p
  /-- The binders of a function of type `ty`, without the one at `pos`. -/
  binders (ty : Expr) (pos : ℕ) (_α : Expr) : MetaM (Array (Name × (Array Expr → MetaM Expr))) :=
    forallBoundedTelescope ty (some (pos + 1 + (if pos = 0 then 1 else 0))) fun xs _ => do
      let mut out := #[]
      for h : i in [0:xs.size] do
        if i != pos then
          let t ← inferType xs[i]
          out := out.push (.mkSimple s!"b{i}", fun _ => pure t)
      return out
  /-- The calls of all arguments, one argument after the other. -/
  readArgs (e : Expr) : MetaM Read := do
    let mut cs := Calls.lit #[]
    let mut parts : Array (Calls × Calls × Expr × ℕ × Option Expr) := #[]
    let mut as := #[]
    let mut (rs', off') := (rs, off)
    for a in e.getAppArgs do
      let (c, a, p) ← readCalls r rs' off' a
      parts := parts.push (cs, c, rs', off', p)
      cs ← cs.append r.D c
      (rs', off') ← c.skip rs' off'
      as := as.push a
    let e' := mkAppN e.getAppFn as
    let some G := r.G? | return (cs, e', none)
    if parts.any (·.2.2.2.2.isNone) then return (cs, e', none)
    let pf ← try some <$> readPf r G rs off cs e' e (fun t h => do
        -- the values after each argument, from the last argument back
        let mut back := #[t]
        for (_, c, _) in parts.reverse do
          back := back.push
            (← mkAppM ``HAppend.hAppend #[← mkAppM ``List.map #[G, ← c.toTerm r.D], back.back!])
        let tails := back.reverse
        -- the hypothesis for the first argument, from that for all of them
        let mut hyp := h
        for j in (List.range parts.size).reverse do
          let (before, c, _) := parts[j]!
          let all ← before.append r.D c
          if j = 0 then break
          hyp := (← splitHyp r G rs off before c all tails[j + 1]! hyp).1
        -- each argument, and the hypothesis for the next
        let mut pfs := #[]
        for j in [0:parts.size] do
          let (_, c, rsj, offj, p) := parts[j]!
          let pj := if c matches .lit #[] then none else some (mkApp2 p.get! tails[j + 1]! hyp)
          pfs := pfs.push pj
          hyp ← skipHyp rsj offj c tails[j + 1]! hyp
        congrArgs e.getAppFn as e.getAppArgs pfs)
      catch _ => pure none
    return (cs, e', pf)

/-- `e` as a dialogue (see `primrec₂_of_nat_nested_eqns`), from the answers `as` to the first `j`
questions, which are replaced already: it asks for one call after the other, the inner ones first.
Also returns the largest number of questions. -/
partial def readDialogue (r : RecFn) (i : ℕ) (as : Expr) (j : ℕ) (e : Expr) :
    MetaM (Expr × ℕ) := do
  checkSystem "primrec_auto"
  let answer ← mkAppM ``Sum #[r.D, r.V]
  unless r.occursIn e do
    return (← mkAppOptM ``Sum.inr #[r.D, r.V, ← r.toValue i e], j)
  -- a choice made before any other call, around which the term `C` is built
  let choose (u : Expr) (C : Expr → Expr) : MetaM (Option (Expr × ℕ)) := do
    if u.isAppOfArity ``ite 5 || u.isAppOfArity ``dite 5 then
      let #[_, c, inst, t, f] := u.getAppArgs | unreachable!
      if r.occursIn c then return none
      let k := if u.isAppOf ``dite then 1 else 0
      let go (b : Expr) : MetaM (Expr × ℕ) := lambdaBoundedTelescope b k fun ys b => do
        let (p, n) ← readDialogue r i as j (C b)
        return (← mkLambdaFVars ys p, n)
      let (t, n₁) ← go t
      let (f, n₂) ← go f
      let f' := if k = 0 then ``ite else ``dite
      return some (← mkAppOptM f' #[answer, c, inst, t, f], max n₁ n₂)
    let some m ← matchMatcherApp? u | return none
    if m.discrs.any r.occursIn then return none
    let m := (← matchMatcherApp? (← pushArgs m)).getD m
    let bs : Array (Expr × ℕ) ← (← branches m).mapM fun (a, k) =>
        lambdaBoundedTelescope a k fun ys b => do
      let (p, n) ← readDialogue r i as j (C b)
      return (← mkLambdaFVars ys p, n)
    return some (← withBranches m answer (bs.map (·.1)), (bs.map (·.2)).foldl max j)
  if let some p ← choose e id then return p
  if let some (call : Expr) := ← ready e then
    let some (i', arg) ← r.call? call
      | throwError "primrec_auto: the recursion has a call at other types or functions:\
          {indentExpr call}"
    let v ← r.ofValue i' (← mkAppM ``List.getD #[as, mkNatLit j, r.dflt])
    let (p, n) ← readDialogue r i as (j + 1) (e.replace fun u => if u == call then some v else none)
    let ask ← mkAppOptM ``Sum.inl #[r.D, r.V, arg]
    return (← mkAppM ``ite #[← mkAppM ``LE.le #[← mkAppM ``List.length #[as], mkNatLit j], ask, p],
      n)
  -- a choice further inside
  let some u ← inner e
    | throwError "primrec_auto: the recursion has a call under a binder in{indentExpr e}"
  if let some p ← choose u fun b => e.replace fun t => if t == u then some b else none then return p
  throwError "primrec_auto: the recursion has a call under a binder in{indentExpr e}"
where
  /-- Whether `u` is an `if` or a `match`. -/
  isChoice (u : Expr) : MetaM Bool := do
    return u.isAppOfArity ``ite 5 || u.isAppOfArity ``dite 5 || (← matchMatcherApp? u).isSome
  /-- A call in `e` whose arguments contain no call, that is made whatever the choices are. -/
  ready (e : Expr) : MetaM (Option Expr) := do
    unless r.occursIn e do return none
    if let some m ← matchMatcherApp? e then return ← m.discrs.findSomeM? ready
    if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then return ← ready e.getAppArgs[1]!
    if e.isLambda then return none
    if let some a ← e.getAppArgs.findSomeM? ready then return some a
    if e.getAppArgs.any r.occursIn then return none
    let ok := !e.hasLooseBVars && r.members.any fun m =>
      e.getAppFn.isConstOf m.fn && e.getAppNumArgs == m.key.getLambdaBody.getAppNumArgs
    return if ok then some e else none
  /-- An outermost choice with a call in a branch and none in its condition. -/
  inner (e : Expr) : MetaM (Option Expr) := do
    unless r.occursIn e && !e.isLambda do return none
    if !e.hasLooseBVars && (← isChoice e) then return some e
    e.getAppArgs.findSomeM? inner

/-- The measure that Lean used to compile a well-founded recursion, at `e = fn args`. -/
def compiledMeasure (fn : Name) (e : Expr) : MetaM (Option Expr) := do
  let mut e := e
  for _ in [0:4] do
    if e.isAppOf ``WellFounded.Nat.fix then
      let args := e.getAppArgs
      unless args.size == 5 do return none
      return some (← tidy (← whnfCore (args[2]!.beta #[args[4]!])))
    let .const n lvls := e.getAppFn | return none
    unless n == fn || n.getString! == "_unary" || n.getString! == "_mutual" do return none
    let info ← getConstInfo n
    let some v := info.value? (allowOpaque := true) | return none
    e := (v.instantiateLevelParams info.levelParams lvls).beta e.getAppArgs
  return none

/-- Measures to try at the arguments `ps`: the compiled one; each number, length of a list and size
of a term of an inductive type; their sum; and each size of a list. -/
def measures (fn : Name) (e : Expr) (ps : Array Expr) : MetaM (Array Expr) := do
  let mut ms := #[]
  let mut sizes := #[]
  for p in ps do
    let ty ← whnfR (← inferType p)
    if ty.isConstOf ``Nat then ms := ms.push p
    else if ty.isAppOfArity ``List 1 then
      ms := ms.push (← mkAppM ``List.length #[p])
      sizes := sizes.push (← mkAppM ``sizeOf #[p])
    else if let .const n _ := ty.getAppFn then
      if (← getEnv).contains (n ++ `primrec_of_eqns) then
        ms := ms.push (← mkAppM ``sizeOf #[p])
  if ms.size > 1 then
    ms := ms.push (← ms[1:].foldlM (init := ms[0]!) fun a b => mkAppM ``HAdd.hAdd #[a, b])
  if let some m ← compiledMeasure fn e then ms := #[m] ++ ms
  return ms ++ sizes

/-- `e` simplified with the lemmas `lems` alone, with a proof of the equation. -/
def simpWith (lems : Array Name) (e : Expr) : MetaM (Expr × Expr) := do
  let mut thms : SimpTheorems := {}
  for l in lems do
    if (← getEnv).contains l then thms ← thms.addConst l
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (res, _) ← Meta.simp e ctx
  return (res.expr, ← res.getProof)

/-- The lemmas that turn loops and finite sums into folds and sums of lists. -/
def loopLemmas : Array Name :=
  #[``List.forIn_pure_yield_eq_foldl, ``Std.Legacy.Range.forIn_eq_forIn_range',
    ``range_size_eq, ``List.range'_eq_map_range, ``pure_bind, ``bind_pure,
    ``Id.run_bind, ``Id.run_pure, ``sum_range_eq_sum]

/-- A proof of `ty` by the tactic `tac`. -/
def byTactic (ty : Expr) (tac : Syntax) : TacticM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let saved ← getGoals
  setGoals [g.mvarId!]
  Tactic.withoutRecover (evalTactic tac)
  unless (← getGoals).isEmpty do throwError "primrec_auto: could not prove{indentExpr ty}"
  setGoals saved
  instantiateMVars g

mutual

/-- A proof of `Primrec F`, for `F = fun x => …`. For a `match` or an `if` with a hypothesis, which
are expensive, over the components of `x` that it uses, in the order of their use: branches that
differ only in the other variables are then the same goal, which is proved once. -/
partial def solve (F : Expr) : M Expr := do
  let F ← tidy (← if F.isLambda then pure F else etaExpand F)
  let .lam _ X b _ := F | return ← solveNew F
  unless b.isAppOfArity ``dite 5 || (← isMatchApp b) do return ← solveNew F
  let some (B, A) ← components X F | solveCached F
  -- `F` is `B` after `A`
  let pf ← mkAppM ``Primrec.comp #[← solveCached B, ← solveNew A]
  mkExpectedTypeHint pf (← mkAppM ``Primrec #[F])

/-- `F`, a function on `X`, as a function `B` of the tuple of the components of its argument that it
uses, in the order of their use, after the function `A` that gives the tuple; nothing if `F` uses
no component, or all of them. -/
partial def components (X F : Expr) : M (Option (Expr × Expr)) := do
  unless X.isAppOfArity ``Prod 2 do return none
  withLocalDeclD `x X fun x => do
    let body := F.beta #[x]
    let rec
      /-- Whether `e` is `x` or a component of it. -/
      isPath (e : Expr) : Bool := e == x ||
      ((e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && isPath e.appArg!)
    let found ← IO.mkRef (#[] : Array Expr)
    discard <| Core.transform body (pre := fun e => do
      if isPath e then
        unless (← found.get).contains e do found.modify (·.push e)
        return .done e
      return .continue)
    let ps ← found.get
    if ps.isEmpty || ps.contains x || ps.size ≥ width X then return none
    let tys ← ps.mapM fun p => inferType p
    let D ← packTy tys.toList
    let A ← mkLambdaFVars #[x] (← packVal ps.toList)
    let B ← withLocalDeclD `p D fun p => do
      let qs ← projs p ps.size
      mkLambdaFVars #[p] (body.replace fun e => (ps.idxOf? e).map (qs[·]!))
    let B ← tidy B
    return some (B, A)
where
  /-- The number of components of a product type. -/
  width (X : Expr) : ℕ :=
    if X.isAppOfArity ``Prod 2 then width X.appFn!.appArg! + width X.appArg! else 1

/-- `solveNew`, or an earlier proof. Only complete proofs without local variables are kept, so they
are valid wherever `F` occurs again. -/
partial def solveCached (F : Expr) : M Expr := do
  let env ← getEnv
  if let some p := (← get).solved[F]? then
    if p.aux.all (env.contains ·) then return p.proof
  let pf ← instantiateMVars (← solveNew F)
  let base := (← get).base
  let closed (e : Expr) : Bool := !e.hasFVar || (collectFVars {} e).fvarIds.all base.contains
  if closed F && !pf.hasExprMVar && closed pf then
    let aux := pf.getUsedConstants.filter fun c => (env.getModuleIdxFor? c).isNone
    modify fun s => { s with solved := s.solved.insert F ⟨pf, aux⟩ }
  return pf

/-- `solve`, without the earlier proofs. With `lenient`, what `solveCore` cannot do is left as a
goal. -/
partial def solveNew (F : Expr) : M Expr := do
  unless (← get).lenient do return ← solveCore F
  let s ← get
  let t ← (Tactic.saveState : TacticM Tactic.SavedState)
  try solveCore F
  catch ex =>
    if (← get).cycle.isSome then throw ex
    rollback s t
    leave (← mkAppM ``Primrec #[F])

/-- `solve` for a tidy function `F`, failing on a body that it cannot take apart. -/
partial def solveCore (F : Expr) : M Expr := withIncRecDepth do
  checkSystem "primrec_auto"
  let .lam _ X _ _ := F | throwError "primrec_auto: not a function: {F}"
  let outer ← getLCtx
  -- the body, with helpers proved and inner matches replaced by variables
  withLocalDeclD `x X fun x => do
    let body := F.beta #[x]
    if (body.find? fun t => [``Id.run, ``ForIn.forIn, ``Finset.sum].any t.isConstOf).isSome then
      let (body', pf) ← simpWith loopLemmas body
      -- a loop with a choice or a `break`
      let (body', pf) ← if (body'.find? (·.isConstOf ``ForIn.forIn)).isNone then pure (body', pf)
        else
          let (b, pf') ← simpWith (loopLemmas ++ #[``forIn_id_eq, ``id_run_ite]) body'
          pure (b, ← mkEqTrans pf pf')
      let body'' ← tidy body'
      if body'' != body then
        let pf' ← solve (← mkLambdaFVars #[x] body'')
        let all ← mkLambdaFVars #[x] (← mkEqSymm pf)
        let pf' ← mkExpectedTypeHint pf' (← mkAppM ``Primrec #[← mkLambdaFVars #[x] body'])
        return ← mkExpectedTypeHint (← mkAppM ``Primrec.of_eq #[pf', all])
          (← mkAppM ``Primrec #[← mkLambdaFVars #[x] body])
    if body.isAppOfArity ``dite 5 then return ← splitDite x body
    if ← isMatchApp body then
      return ← splitMatch x body
    let haves ← IO.mkRef (#[] : Array Expr)
    let auxs ← IO.mkRef (#[] : Array Aux)
    let body' ← walk outer haves auxs body
    let goalTy ← mkAppM ``Primrec #[← mkLambdaFVars #[x] body']
    let hs ← haves.get
    let as := (← auxs.get).toList
    unless (← get).lenient do
      let t ← (Tactic.saveState : TacticM Tactic.SavedState)
      let s ← get
      try return ← close hs as goalTy
      catch ex =>
        if s.deep then throw ex
        -- again, taking apart the functions of the core libraries
        rollback s t
        modify fun s => { s with deep := true }
        try
          let pf ← solveCore F
          modify fun s => { s with deep := false }
          return pf
        catch _ =>
          rollback s t
          throw ex
    let t ← (Tactic.saveState : TacticM Tactic.SavedState)
    try close hs as goalTy
    catch ex =>
      (t.restore : TacticM Unit)
      leaveCalls hs as goalTy body' ex

/-- `goalTy`, which `fun_prop` cannot prove, from lemmas about the functions of other libraries in
its body, which are left as goals: as few as `fun_prop` needs. -/
partial def leaveCalls (hs : Array Expr) (as : List Aux) (goalTy body : Expr) (ex : Exception) :
    M Expr := do
  let works (tys : Array Expr) : M Bool := do
    let t ← (Tactic.saveState : TacticM Tactic.SavedState)
    try
      let ls ← tys.mapM fun ty => mkFreshExprSyntheticOpaqueMVar ty
      discard <| close (hs ++ ls) as goalTy
      (t.restore : TacticM Unit)
      return true
    catch _ => (t.restore : TacticM Unit); return false
  let calls ← IO.mkRef (#[] : Array (Name × Expr))
  let rec
    /-- Collects the calls in `e`, under binders too. -/
    visit (e : Expr) : M Unit := do
    match e with
    | .lam n t b bi => withLocalDecl n bi t fun y => visit (b.instantiate1 y)
    | .app .. =>
      if let .const c _ := e.getAppFn then
        if let some (.defnInfo _) := (← getEnv).find? c then
          unless (← isMatchApp e) || (← isHelper c (← get).deep) || (← isInstance c) do
            if let some (key, tys, _) ← dataKey e then
              unless tys.isEmpty do
                let stmt ← uncurried key tys
                unless (← calls.get).any (·.2 == stmt) do calls.modify (·.push (c, stmt))
      for a in e.getAppArgs do visit a
    | _ => return
  visit body
  -- first those that `fun_prop` has no lemma about
  let cs ← calls.get
  let new ← cs.filterM fun (c, _) =>
    return (← Mathlib.Meta.FunProp.getTheoremsForFunction c ``Primrec).all
      (·.funPropName != ``Primrec)
  let mut tys := new.map (·.2)
  unless ← works tys do
    tys := cs.map (·.2)
    unless ← works tys do throw ex
  for ty in tys do
    let tys' := tys.filter (· != ty)
    if ← works tys' then tys := tys'
  let ls ← tys.mapM leave
  close (hs ++ ls) as goalTy

/-- `Primrec` of the function `key` of arguments of types `tys`, as a function of a tuple. -/
partial def uncurried (key : Expr) (tys : Array Expr) : M Expr := do
  withLocalDeclD `p (← packTy tys.toList) fun p => do
    mkAppM ``Primrec #[← mkLambdaFVars #[p] (key.beta (← projs p tys.size))]

/-- The function at the head of `e`, as a function of its data arguments, their types, and the
arguments in `e`. The other arguments must not depend on local variables, and the value must be
data. With `lift`, the local variables in a function argument become data arguments, which come
first. -/
partial def dataKey (e : Expr) (lift : Bool := false) :
    M (Option (Expr × Array Expr × Array Expr)) := do
  let args := e.getAppArgs
  let mut fixed ← args.mapM fun a => do
    isProof a <||> (do return !(← hasPrimcodable (← inferType a)))
  -- an argument that the type of a later one depends on is fixed
  let deps ← forallBoundedTelescope (← inferType e.getAppFn) args.size fun xs _ => do
    let tys ← xs.mapM fun x => inferType x
    return (List.range xs.size).filter fun i => (List.range xs.size).any fun j =>
      i < j && tys[j]!.containsFVar xs[i]!.fvarId!
  for i in deps do fixed := fixed.set! i true
  let st ← get
  let closed (a : Expr) : Bool := (collectFVars {} a).fvarIds.all st.base.contains
  let ty ← inferType e
  if ty.isProp || !(← hasPrimcodable ty) then return none
  let mut zs : Array Expr := #[]
  for a in args, f in fixed do
    if f && !closed a then
      unless lift && (← whnfR (← inferType a)).isForall && !(← isProof a) do return none
      for v in (collectFVars {} a).fvarIds do
        unless st.base.contains v || zs.contains (.fvar v) do
          unless ← hasPrimcodable (← v.getType) do return none
          zs := zs.push (.fvar v)
  let vars := (List.range args.size).filter fun i => !fixed[i]!
  let tys ← vars.toArray.mapM fun i => inferType args[i]!
  let key ← withLocalDeclsD (tys.mapIdx fun i t => (.mkSimple s!"y{i}", fun _ => pure t))
    fun ys => do
      let mut as := args
      for i in vars, y in ys do as := as.set! i y
      mkLambdaFVars (zs ++ ys) (mkAppN e.getAppFn as)
  return some (key, (← zs.mapM fun z => inferType z) ++ tys, zs ++ vars.toArray.map (args[·]!))

/-- `goalTy` by `fun_prop`, with the helper lemmas `hs` and with each auxiliary function replaced
by a variable. -/
partial def close (hs : Array Expr) (as : List Aux) (goalTy : Expr) :
    M Expr := do
  match as with
  | a :: as =>
    withLocalDeclD `aux (← inferType a.val) fun v => do
      let hty ← withLocalDeclD `p a.D fun p => do
        mkAppM ``Primrec #[← mkLambdaFVars #[p] (mkAppN v (← projs p a.n))]
      withLocalDeclD `haux hty fun hv => do
        let ty := goalTy.replace fun t => if t == a.val then some v else none
        let r ← close hs as ty
        return (← mkLambdaFVars #[v, hv] r).beta #[a.val, a.pf]
  | [] =>
    let g ← mkFreshExprSyntheticOpaqueMVar goalTy
    let mut gid := g.mvarId!
    for h in hs do
      let (_, g') ← (← gid.assert `hhelper (← inferType h) h).intro1
      gid := g'
    let saved ← getGoals
    setGoals [gid]
    try evalTactic (← `(tactic| fun_prop))
    catch ex => throwError "{ex.toMessageData}\n… in the goal{indentExpr goalTy}"
    unless (← getGoals).isEmpty do throwError "primrec_auto: goals left"
    setGoals saved
    instantiateMVars g

/-- Replaces the troublesome subterms of `e`. -/
partial def walk (outer : LocalContext) (haves : IO.Ref (Array Expr))
    (auxs : IO.Ref (Array Aux)) (e : Expr) : M Expr := do
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun y => do
      mkLambdaFVars #[y] (← walk outer haves auxs (b.instantiate1 y))
  | .mdata _ e => walk outer haves auxs e
  | .proj .. => return e
  | .app .. | .const .. =>
    let f := e.getAppFn
    if ← (isProof e <||> isType' e) then return e
    -- a `Decidable` instance mentions the terms it compares, so they are replaced in it too
    if ← isInst e then
      return mkAppN f (← e.getAppArgs.mapM (walk outer haves auxs))
    if e.isAppOfArity ``dite 5 || (← isMatchApp e) then
      -- the local variables it depends on
      let fvs := (collectFVars {} e).fvarIds.filter fun v => !outer.contains v
      let ys := (← sortFVars fvs)
      let val ← mkLambdaFVars ys e
      let tys ← ys.mapM fun y => inferType y
      let D ← packTy tys.toList
      let Q ← withLocalDeclD `p D fun p => do
        mkLambdaFVars #[p] (← tidy (val.beta (← projs p ys.size)))
      if ys.isEmpty then return e
      let pf ← solve Q
      -- restate the proof about `val`
      let stmt ← withLocalDeclD `p D fun p => do
        mkAppM ``Primrec #[← mkLambdaFVars #[p] (mkAppN val (← projs p ys.size))]
      let pf ← mkExpectedTypeHint pf stmt
      auxs.modify (·.push ⟨val, ys.size, D, pf⟩)
      return mkAppN val ys
    if e.isAppOfArity ``SizeOf.sizeOf 3 then
      -- `fun_prop` looks through the projection, so the size is an auxiliary function
      let some (key, tys, _) ← dataKey e | return e
      let .proved (some pf) ← helper ``SizeOf.sizeOf e | return e
      let some ty := tys[0]? | return e
      auxs.modify (·.push ⟨key, 1, ty, pf⟩)
      return .app key (← walk outer haves auxs e.appArg!)
    if let .const fn _ := f then
      if (← get).deep && (← getEnv).isProjectionFn fn && e.getAppNumArgs > 0 then
        if (← Mathlib.Meta.FunProp.getTheoremsForFunction fn ``Primrec).isEmpty then
          -- the operation of an instance
          if let some e' ← withReducibleAndInstances (unfoldProjInst? e) then
            return ← walk outer haves auxs (← tidy e'.headBeta)
      if ← isHelper fn (← get).deep then
        let ar ← forallTelescope (← inferType f) fun xs _ => pure xs.size
        if e.getAppNumArgs < ar then
          return ← walk outer haves auxs (← etaExpand e)
        match ← helper fn e with
        | .proved pf =>
          if let some pf := pf then
            unless (← haves.get).contains pf do haves.modify (·.push pf)
        | .inline e' => return ← walk outer haves auxs (← tidy e')
        | .lifted key tys args pf =>
          auxs.modify (·.push ⟨key, tys.size, ← packTy tys.toList, pf⟩)
          return mkAppN key (← args.mapM (walk outer haves auxs))
    let args ← e.getAppArgs.mapM (walk outer haves auxs)
    let f ← if f.isLambda then walk outer haves auxs f else pure f
    return mkAppN f args
  | _ => return e
where
  /-- Whether `e` is a type that is not a proposition. -/
  isType' (e : Expr) : MetaM Bool := do
    let t ← whnfR (← inferType e)
    return t.isSort && !t.isProp
  /-- Whether `e` is an instance of a class. -/
  isInst (e : Expr) : MetaM Bool := do
    return (← isClass? (← inferType e)).isSome
  /-- The variables `vs`, in the order of the context. -/
  sortFVars (vs : Array FVarId) : MetaM (Array Expr) := do
    let ds ← vs.mapM fun v => v.getDecl
    return (ds.qsort fun a b => a.index < b.index).map (·.toExpr)

/-- The lemma of the helper at the head of `e`, or `e` unfolded if it cannot have one. -/
partial def helper (fn : Name) (e : Expr) : M Outcome := do
  if let some (key, tys, _) ← dataKey e then
    return .proved (← if tys.isEmpty then pure none else some <$> helperLemma fn key tys)
  if let some e' ← unfoldHelper fn e then return .inline e'
  -- a recursion with a function argument that depends on the input
  let some (key, tys, args) ← dataKey e (lift := true)
    | throwError "primrec_auto: `{fn}` has an argument that is not data and cannot be unfolded"
  return .lifted key tys args (← helperLemma fn key tys)

/-- The lemma of the helper `fn`, as the function `key` of arguments of types `tys`. -/
partial def helperLemma (fn : Name) (key : Expr) (tys : Array Expr) : M Expr := do
  let st ← get
  if let some en := st.cache.find? (·.key == key) then
    match en.proof? with
    | some p => return p
    | none =>
      if st.lenient then modify fun s => { s with cycle := key }
      throwError "primrec_auto: `{fn}` calls itself in an unsupported way"
  let D ← packTy tys.toList
  let stmt ← uncurried key tys
  -- one attempt, which fails or records the lemma
  let attempt (lenient : Bool) : M Expr := do
    modify fun s => { s with lenient, cache := s.cache.push ⟨key, none⟩ }
    let pf ← withLCtx st.base st.baseInsts <| helperProof fn key D tys
    let pf ← instantiateMVars (← mkExpectedTypeHint pf stmt)
    modify fun s => { s with
      lenient := st.lenient, cache := (s.cache.filter (·.key != key)).push ⟨key, some pf⟩ }
    return pf
  let t ← (Tactic.saveState : TacticM Tactic.SavedState)
  let why ← match st.failed.find? (·.1 == key) with
    | some (_, m) => pure m
    | none =>
      try return ← attempt false
      catch ex =>
        let m := m!"{ex.toMessageData}\n… while proving the lemma of `{fn}`"
        rollback st t
        modify fun s => { s with failed := s.failed.push (key, m) }
        pure m
  unless st.lenient do throwError why
  -- again, leaving goals; the lemma itself is the goal if that fails too
  let s ← get
  try return ← attempt true
  catch ex =>
    if (← get).cycle.any (· != key) then throw ex
    rollback s t
    modify fun s => { s with cycle := none }
    let pf ← leave stmt
    modify fun s => { s with cache := s.cache.push ⟨key, some pf⟩ }
    return pf

/-- The definition of `fn` unfolded in `e`, unless it is recursive. -/
partial def unfoldHelper (fn : Name) (e : Expr) : M (Option Expr) := do
  let some (eqn : Name) ← getUnfoldEqnFor? fn (nonRec := true) | return none
  let rhs ← eqnRhs eqn e
  if (rhs.find? (·.isConstOf fn)).isSome then return none
  return some rhs

/-- The right-hand side of the equation `eqn` at `e = fn args`. -/
partial def eqnRhs (eqn : Name) (e : Expr) : M Expr := return (← eqnAt eqn e).1

/-- The right-hand side of the equation `eqn` at `e = fn args`, and the equation. The equation may
take fewer arguments, if the value of `fn` is a function. -/
partial def eqnAt (eqn : Name) (e : Expr) : M (Expr × Expr) := do
  let args := e.getAppArgs
  let head := mkConst eqn e.getAppFn.constLevels!
  let n ← forallTelescope (← inferType head) fun xs _ => pure xs.size
  let mut pf := mkAppN head args[:n].toArray
  let some (_, _, rhs) := (← inferType pf).eq?
    | throwError "primrec_auto: unexpected equation {eqn}"
  for a in args[n:] do pf ← mkCongrFun pf a
  return (rhs.beta args[n:].toArray, pf)

/-- The functions of the recursion of the helper `fn`: those of its mutual block that it reaches,
with their data arguments. The second value tells whether there is a recursive call. -/
partial def members (fn : Name) (key : Expr) (tys : Array Expr) : M (Array Member × Bool) := do
  let all := match ← getConstInfo fn with
    | .defnInfo d => fn :: d.all
    | _ => [fn]
  let mk (fn : Name) (key : Expr) (tys : Array Expr) : M Member := do
    let some eqn ← getUnfoldEqnFor? fn (nonRec := true)
      | throwError "primrec_auto: `{fn}` has no unfolding equation"
    let D ← packTy tys.toList
    let σ ← withLocalDeclD `p D fun p => do inferType (key.beta (← projs p tys.size))
    return { fn, key, tys, D, σ, eqn }
  let found ← IO.mkRef #[← mk fn key tys]
  let calls ← IO.mkRef false
  let rec
    /-- Collects the members of the mutual recursion that `e` calls. -/
    visit (e : Expr) : M Unit := do
    match e with
    | .lam n t b bi => withLocalDecl n bi t fun y => visit (b.instantiate1 y)
    | .app .. | .const .. =>
      if let .const c _ := e.getAppFn then
        if all.contains c then
          calls.set true
          let ar ← forallTelescope (← inferType e.getAppFn) fun xs _ => pure xs.size
          if e.getAppNumArgs < ar then return ← visit (← etaExpand e)
          let key? ← dataKey e
          let key? ← if key?.isSome then pure key? else dataKey e (lift := true)
          if let some (key, tys, _) := key? then
            unless (← found.get).any (·.key == key) do
              if (← found.get).size ≥ 8 then
                throwError "primrec_auto: `{fn}` calls itself at too many types or functions"
              let m ← mk c key tys
              found.modify (·.push m)
      for a in e.getAppArgs do visit a
    | _ => return
  let mut i := 0
  repeat
    let some m := (← found.get)[i]? | break
    withLocalDeclsD (m.tys.mapIdx fun i t => (.mkSimple s!"y{i}", fun _ => pure t)) fun ys => do
      visit (← tidy (← eqnRhs m.eqn (m.key.beta ys)))
    i := i + 1
  return (← found.get, ← calls.get)

/-- The proof for a helper: unfold it, or recurse on one of its arguments. -/
partial def helperProof (fn : Name) (key D : Expr) (tys : Array Expr) : M Expr := do
  let n := tys.size
  if fn == ``SizeOf.sizeOf then return ← sizeProof key
  let (ms, rec') ← members fn key tys
  let eqn := ms[0]!.eqn
  let unfolded ← withLocalDeclD `p D fun p => do
    mkLambdaFVars #[p] (← eqnRhs eqn (key.beta (← projs p n)))
  -- this goal occurs once, so it is not kept
  unless rec' do return ← solveNew (← tidy unfolded)
  if ms.size > 1 then return ← measureProof ms
  -- a recursion: try the arguments, the last first
  let mut errs : Array MessageData := #[]
  for i in (List.range n).reverse do
    let some rule ← ruleFor tys[i]! | continue
    let s ← get
    let sm ← (Tactic.saveState : TacticM Tactic.SavedState)
    try
      let rest := (List.range n).filter (· != i)
      let P ← packTy (rest.map (tys[·]!))
      let f ← withLocalDeclD `a P fun a => withLocalDeclD `t tys[i]! fun t => do
        let pa ← projs a (n - 1)
        let mut as := Array.replicate n t
        for j in rest, v in pa do as := as.set! j v
        mkLambdaFVars #[a, t] (key.beta as)
      let pf ← applyRule rule P tys[i]! f (some (fn, eqn))
      -- back to the tuple of all arguments
      let (A, B) ← withLocalDeclD `p D fun p => do
        let ps ← projs p n
        return (← mkLambdaFVars #[p] (← packVal (rest.map (ps[·]!))),
          ← mkLambdaFVars #[p] ps[i]!)
      return ← mkAppM ``Primrec₂.comp #[pf, ← solve A, ← solve B]
    catch ex =>
      errs := errs.push m!"on argument {i + 1}: {ex.toMessageData}"
      rollback s sm
  -- nested types and course-of-values recursion: `primrec_rec`, with the lemmas of the helpers
  if let some _ ← ruleFor tys.back! then
    let s ← get
    let sm ← (Tactic.saveState : TacticM Tactic.SavedState)
    try
      let P ← packTy (tys.toList.dropLast)
      let f ← withLocalDeclD `a P fun a => withLocalDeclD `t tys.back! fun t => do
        mkLambdaFVars #[a, t] (key.beta ((← projs a (n - 1)).push t))
      let hs ← helpersIn fn unfolded
      let goalTy ← if n == 1 then mkAppM ``Primrec #[key] else mkAppM ``Primrec₂ #[f]
      let g ← mkFreshExprSyntheticOpaqueMVar goalTy
      let mut gid := g.mvarId!
      for h in hs do
        let (_, g') ← (← gid.assert `hhelper (← inferType h) h).intro1
        gid := g'
      let saved ← getGoals
      setGoals [gid]
      evalTactic (← `(tactic| primrec_rec))
      setGoals saved
      let pf ← instantiateMVars g
      if n == 1 then return pf
      let (A, B) ← withLocalDeclD `p D fun p => do
        let ps ← projs p n
        return (← mkLambdaFVars #[p] (← packVal ps.toList.dropLast), ← mkLambdaFVars #[p] ps.back!)
      return ← mkAppM ``Primrec₂.comp #[pf, ← solve A, ← solve B]
    catch ex =>
      errs := errs.push ex.toMessageData
      rollback s sm
  -- changing parameters and well-founded recursion
  let s ← get
  let sm ← (Tactic.saveState : TacticM Tactic.SavedState)
  try return ← measureProof ms
  catch ex =>
    errs := errs.push ex.toMessageData
    rollback s sm
  throwError "primrec_auto: no supported recursion found for `{fn}`\n\
    {MessageData.joinSep errs.toList "\n"}"

/-- A proof that the size of a term of some type is primitive recursive. -/
partial def sizeProof (key : Expr) : M Expr := do
  let #[β, inst, _] := key.getLambdaBody.getAppArgs | throwError "primrec_auto: unexpected size"
  let size (β inst : Expr) : M Expr := withLocalDeclD `b β fun b => do
    match ← helper ``SizeOf.sizeOf (← mkAppOptM ``sizeOf #[β, inst, b]) with
    | .proved (some pf) => return pf
    | _ => throwError "primrec_auto: the size of `{β}` is not a function on data"
  let goal ← mkAppM ``Primrec #[← etaExpand key]
  let βr ← whnfR β
  if inst.isAppOf ``instSizeOfDefault then
    return ← mkExpectedTypeHint (← mkAppOptM ``prim_sizeOf_default #[β, none]) goal
  if βr.isConstOf ``Nat then
    return ← mkExpectedTypeHint (← mkAppOptM ``Primrec.id #[mkConst ``Nat, none]) goal
  let iargs := inst.getAppArgs
  if βr.isAppOfArity ``List 1 && iargs.size == 2 then
    return ← mkExpectedTypeHint
      (← mkAppM ``prim_sizeOf_list #[← size βr.appArg! iargs[1]!]) goal
  if βr.isAppOfArity ``Option 1 && iargs.size == 2 then
    return ← mkExpectedTypeHint
      (← mkAppM ``prim_sizeOf_option #[← size βr.appArg! iargs[1]!]) goal
  if βr.isAppOfArity ``Prod 2 && iargs.size == 4 then
    return ← mkExpectedTypeHint (← mkAppM ``prim_sizeOf_prod
      #[← size βr.getAppArgs[0]! iargs[2]!, ← size βr.getAppArgs[1]! iargs[3]!]) goal
  if let .const T _ := βr.getAppFn then
    if (← getEnv).contains (T ++ `primrec_of_eqns) then
      let f ← withLocalDeclD `u (mkConst ``Unit) fun u => withLocalDeclD `t β fun t => do
        mkLambdaFVars #[u, t] (key.beta #[t])
      let pf ← applyRule (T ++ `primrec_of_eqns) (mkConst ``Unit) β f (some (.anonymous, T))
      return ← mkExpectedTypeHint (← mkAppM ``primrec_of_unit₂ #[pf]) goal
  byTactic goal (← `(tactic| fun_prop))

/-- A recursion that decreases a measure, with changing parameters, for the functions `ms`: by
`primrec_of_measure` if the arguments of the calls do not depend on other calls, and by
`primrec_of_measure_nested` otherwise. The result is the lemma of the first function; those of the
others are cached. -/
partial def measureProof (ms : Array Member) : M Expr := do
  let Ds := (ms.map (·.D)).toList
  let D ← inject.sumTy Ds
  let V ← if ← ms.allM fun m => isDefEq m.σ ms[0]!.σ then pure ms[0]!.σ
    else inject.sumTy (ms.map (·.σ)).toList
  let ms := if V == ms[0]!.σ then ms.map ({ · with σ := V }) else ms
  let r₀ : RecFn := { members := ms, D, V, dflt := V, hidden := #[] }
  let G ← elimSum (← (List.range ms.size).mapM fun i => withLocalDeclD `p ms[i]!.D fun p => do
    mkLambdaFVars #[p] (← r₀.toValue i (ms[i]!.key.beta (← projs p ms[i]!.tys.size))))
  let pf ← withLocalDeclD `iV (← mkAppM ``Inhabited #[V]) fun iV => do
    let r := { r₀ with dflt := ← mkAppOptM ``Inhabited.default #[V, iV] }
    let s ← get
    let t ← (Tactic.saveState : TacticM Tactic.SavedState)
    let pf ← try flatProof r G
      catch ex =>
        rollback s t
        try nestedProof r G
        catch ex' => throwError "{ex.toMessageData}\n{ex'.toMessageData}"
    mkLambdaFVars #[iV] pf
  let pf ← mkAppM ``of_inhabited₁ #[pf]
  -- the lemma of each function
  let lemmas ← (List.range ms.size).toArray.mapM fun i => do
    let m := ms[i]!
    let stmt ← uncurried m.key m.tys
    if ms.size = 1 then return ← mkExpectedTypeHint pf stmt
    let emb ← withLocalDeclD `p m.D fun p => do mkLambdaFVars #[p] (← inject Ds i p)
    let pf ← mkAppM ``Primrec.comp #[pf, ← solve emb]
    if r₀.oneType then return ← mkExpectedTypeHint pf stmt
    let prj ← withLocalDeclD `v V fun v => do mkLambdaFVars #[v] (← r₀.ofValue i v)
    mkExpectedTypeHint (← mkAppM ``Primrec.comp #[← solve prj, pf]) stmt
  for i in [1:ms.size] do
    let pf ← instantiateMVars lemmas[i]!
    modify fun s => if s.cache.any (·.key == ms[i]!.key) then s else
      { s with cache := s.cache.push ⟨ms[i]!.key, some pf⟩ }
  return lemmas[0]!

/-- `∀ p, P p` on the sum of the arguments, from the statements for each function. -/
partial def forSum (P : Expr) (pfs : List Expr) : M Expr := do
  match pfs with
  | [pf] => return pf
  | pf :: pfs =>
    let .lam _ D _ _ := P | throwError "primrec_auto: internal error (sum)"
    let #[A, B] := D.getAppArgs | throwError "primrec_auto: internal error (sum)"
    let side (c : Name) (T : Expr) : M Expr := withLocalDeclD `a T fun a => do
      mkLambdaFVars #[a] (P.beta #[← mkAppOptM c #[A, B, a]])
    let (P₁, P₂) := (← side ``Sum.inl A, ← side ``Sum.inr B)
    let all (T P : Expr) : M Expr := withLocalDeclD `a T fun a => do
      mkForallFVars #[a] (P.beta #[a])
    let h₁ ← mkExpectedTypeHint pf (← all A P₁)
    let h₂ ← mkExpectedTypeHint (← forSum P₂ pfs) (← all B P₂)
    mkAppOptM ``forall_sum #[A, B, P, h₁, h₂]
  | [] => throwError "primrec_auto: internal error (sum)"

/-- The right-hand side of function `i` at `p`, and the equation, for values of the recursion. -/
partial def memberEqn (r : RecFn) (i : ℕ) (p : Expr) : M (Expr × Expr) := do
  let m := r.members[i]!
  let lhs := m.key.beta (← projs p m.tys.size)
  let (rhs, pf) ← eqnAt m.eqn lhs
  let rhs ← tidy rhs
  let pf ← mkExpectedTypeHint pf (← mkEq lhs rhs)
  -- a map over `l.attach` is a map over `l`
  let (rhs, pf) ← if (rhs.find? fun u => u.isConstOf ``List.attach ||
      u.isConstOf ``Option.attach).isNone then pure (rhs, pf) else
    let (rhs', eq) ← simpWith
      #[``List.map_subtype, ``List.flatMap_subtype, ``List.foldr_subtype, ``List.foldl_subtype,
        ``List.any_subtype, ``List.all_subtype, ``List.unattach_attach, ``Option.map_subtype,
        ``Option.bind_subtype, ``Option.unattach_attach] rhs
    pure (rhs', ← mkEqTrans pf eq)
  let f ← withLocalDeclD `v m.σ fun v => do mkLambdaFVars #[v] (← r.toValue i v)
  return (rhs, ← if r.oneType then pure pf else mkCongrArg f pf)

/-- A tactic that introduces the arguments of a function with `n` arguments. -/
partial def introArgs (n : ℕ) : M (TSyntax `tactic) := do
  let ids := (List.range n).toArray.map fun i => mkIdent (.mkSimple s!"y{i}")
  let pats ← ids.mapM fun i => `(rcasesPat| $i:ident)
  if h : ids.size = 1 then `(tactic| intro $(ids[0]):ident) else `(tactic| rintro ⟨$pats,*⟩)

/-- The measures to try, as functions on the sum of the arguments with their restrictions. -/
partial def measuresOf (r : RecFn) : M (Array (Expr × Array Expr)) := do
  let cs ← r.members.mapM fun m => withLocalDeclD `p m.D fun p => do
    let ps ← projs p m.tys.size
    (← measures m.fn (m.key.beta ps) ps).mapM fun e => mkLambdaFVars #[p] e
  let n := (cs.map (·.size)).foldl min (cs[0]!.size)
  (Array.range n).mapM fun k => do
    let parts := cs.map (·[k]!)
    return (← elimSum parts.toList, parts)

/-- The proof by `primrec_of_measure`. -/
partial def flatProof (r : RecFn) (G : Expr) : M Expr := do
  let n := r.members.size
  let listV ← mkAppM ``List #[r.V]
  let mut Hs := #[]
  let mut ss := #[]
  let mut prs := #[]
  for i in [0:n] do
    let (H, s, pr) ← withLocalDeclD `p r.members[i]!.D fun p =>
        withLocalDeclD `rs listV fun rs => do
      let (rhs, _) ← memberEqn r i p
      let (c, v, pr) ← readCalls { r with hidden := #[rs], G? := some G } rs 0 rhs
      return (← mkLambdaFVars #[p] (← c.toTerm r.D), ← mkLambdaFVars #[p, rs] (← r.toValue i v),
        ← pr.mapM (mkLambdaFVars #[p, rs] ·))
    check H
    check s
    Hs := Hs.push H
    ss := ss.push s
    prs := prs.push pr
  let H ← elimSum Hs.toList
  let s ← if n = 1 then pure ss[0]! else
    withLocalDeclD `p r.D fun p => withLocalDeclD `rs listV fun rs => do
      let fs ← (ss.zip r.members).mapM fun (s, m) => withLocalDeclD `a m.D fun a => do
        mkLambdaFVars #[a] (s.beta #[a, rs])
      mkLambdaFVars #[p, rs] (mkApp (← elimSum fs.toList) p)
  -- the equations
  let mut hgs := #[]
  for i in [0:n] do
    let m := r.members[i]!
    hgs := hgs.push (← withLocalDeclD `p m.D fun p => do
      let (_, eq) ← memberEqn r i p
      let some (_, _, mid) := (← inferType eq).eq? | throwError "primrec_auto: internal error"
      let vals ← mkAppM ``List.map #[G, Hs[i]!.beta #[p]]
      let ty ← mkForallFVars #[p] (← mkEq mid (ss[i]!.beta #[p, vals]))
      -- the proof built while reading the calls, if every step had one
      let direct? ← match prs[i]! with
        | none => pure none
        | some pr => try
            let nil ← mkListLit r.V []
            let Hp := Hs[i]!.beta #[p]
            let X ← mkAppM ``List.map #[G, Hp]
            let h0 ← mkExpectedTypeHint (← mkEqSymm (← mkAppM ``List.append_nil #[X]))
              (← readHyp G vals 0 Hp nil)
            let pv := mkApp2 (pr.beta #[p, vals]) nil h0
            let toV ← withLocalDeclD `v m.σ fun v => do mkLambdaFVars #[v] (← r.toValue i v)
            let pv ← if r.oneType then pure pv else mkCongrArg toV pv
            let pf ← mkLambdaFVars #[p] (← mkEqSymm pv)
            check pf
            if ← isDefEq (← inferType pf) ty then pure (some pf) else pure none
          catch _ => pure none
      let h ← if let some pf := direct? then pure pf else byTactic ty (← `(tactic| (
        $(← introArgs m.tys.size):tactic
        try dsimp only
        -- rewrite first: a split of an `if` would separate the two sides
        repeat' first
          | (simp only [withVals_append, withVals_self, optVals_append, optVals_self,
              drop_length_map_append, List.append_assoc, List.append_nil, ↓reduceIte,
              List.flatMap_map, List.foldr_map, List.foldl_map, List.any_map, List.all_map,
              List.filterMap_map, List.countP_map, Option.map_map, Option.bind_map,
              Option.elim_map, List.map_map,
              List.map_append, List.map_cons, List.map_nil, List.getD_cons_zero,
              List.getD_cons_succ, List.drop_zero, List.length_cons, List.length_nil,
              List.drop_succ_cons, List.cons_append, List.nil_append, Function.comp_def,
              Sum.elim_inl, Sum.elim_inr]; done)
          | split
        all_goals try (injections; subst_vars)
        all_goals first
          | with_reducible rfl
          | (simp only [withVals_append, withVals_self, optVals_append, optVals_self,
              drop_length_map_append, List.append_assoc, List.append_nil, ↓reduceIte,
              List.flatMap_map, List.foldr_map, List.foldl_map, List.any_map, List.all_map,
              List.filterMap_map, List.countP_map, Option.map_map, Option.bind_map,
              Option.elim_map, List.map_map,
              List.map_append, List.map_cons, List.map_nil, List.getD_cons_zero,
              List.getD_cons_succ, List.drop_zero, List.length_cons, List.length_nil,
              List.drop_succ_cons, List.cons_append, List.nil_append, Function.comp_def,
              Sum.elim_inl, Sum.elim_inr]; done)
          | rfl
          | (simp_all; done)
          | (simp_all [-not_le, -not_lt]; done)
          | (simp_all; omega)
          | (simp_all [withVals_append, withVals_self, optVals_append, optVals_self,
              drop_length_map_append, List.map_map,
              Function.comp_def]; done))))
      mkLambdaFVars #[p] (← mkEqTrans eq (h.beta #[p])))
  let hg ← withLocalDeclD `p r.D fun p => do
    let vals ← mkAppM ``List.map #[G, H.beta #[p]]
    forSum (← mkLambdaFVars #[p] (← mkEq (G.beta #[p]) (s.beta #[p, vals]))) hgs.toList
  -- a measure that decreases
  for (m, parts) in ← measuresOf r do
    let sm ← (Tactic.saveState : TacticM Tactic.SavedState)
    let hms? ← try
        some <$> (List.range n).mapM fun i => do
          let D := r.members[i]!.D
          let ty ← withLocalDeclD `a D fun a => withLocalDeclD `b r.D fun b => do
            let mem ← mkAppM ``Membership.mem #[Hs[i]!.beta #[a], b]
            let lt ← mkAppM ``LT.lt #[m.beta #[b], parts[i]!.beta #[a]]
            mkForallFVars #[a, b] (← mkArrow mem lt)
          byTactic ty (← `(tactic| (
            $(← introArgs r.members[i]!.tys.size):tactic
            intro b hb
            try dsimp only at hb ⊢
            repeat' split at hb
            all_goals try simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              false_or, List.mem_map, List.mem_flatMap, Option.mem_toList] at hb
            all_goals repeat' first
              | refine Or.elim hb (fun hb => ?_) (fun hb => ?_)
              | refine Exists.elim hb (fun _ hb => And.elim (fun hy hb => ?_) hb)
                first
                  | have := List.sizeOf_lt_of_mem hy
                  | have := sizeOf_lt_of_eq_some hy
            all_goals try subst hb
            all_goals first
              | omega | exact Nat.mod_lt _ (by omega) | (simp; done) | (simp; omega)
              | (simp_all; done) | (simp_all; omega) | (dsimp only; decreasing_tactic)
              | grind)))
      catch _ => (sm.restore : TacticM Unit); pure none
    let some hms := hms? | continue
    let hm ← withLocalDeclD `a r.D fun a => do
      let P ← withLocalDeclD `b r.D fun b => do
        let mem ← mkAppM ``Membership.mem #[H.beta #[a], b]
        mkForallFVars #[b] (← mkArrow mem (← mkAppM ``LT.lt #[m.beta #[b], m.beta #[a]]))
      forSum (← mkLambdaFVars #[a] P) hms
    return ← mkAppOptM ``primrec_of_measure #[r.D, r.V, none, none, G, m, H, s, hg, hm,
      ← solveAs m, ← solveAs H, ← solveStep s r.D listV]
  throwError "primrec_auto: no measure found that decreases in the recursive calls"

/-- A proof of `Primrec F`, for `F` as it is. -/
partial def solveAs (F : Expr) : M Expr := do
  mkExpectedTypeHint (← solve F) (← mkAppM ``Primrec #[F])

/-- A proof that the step `s` is primitive recursive in both arguments. -/
partial def solveStep (s A B : Expr) : M Expr := do
  withLocalDeclD `q (← mkAppM ``Prod #[A, B]) fun q => do
    let pf ← solve (← mkLambdaFVars #[q] (s.beta (← projs q 2)))
    mkExpectedTypeHint pf
      (← mkAppM ``Primrec #[← mkLambdaFVars #[q] (mkAppN s (← projs q 2))])

/-- The proof by `primrec_of_measure_nested`. -/
partial def nestedProof (r : RecFn) (G : Expr) : M Expr := do
  let n := r.members.size
  let listV ← mkAppM ``List #[r.V]
  let mut ss := #[]
  let mut c := 0
  for i in [0:n] do
    let (s, k) ← withLocalDeclD `p r.members[i]!.D fun p => withLocalDeclD `as listV fun as => do
      let (rhs, _) ← memberEqn r i p
      let (v, k) ← readDialogue r i as 0 rhs
      return (← mkLambdaFVars #[p, as] v, k)
    check s
    ss := ss.push s
    c := max c (k + 1)
  let s ← if n = 1 then pure ss[0]! else
    withLocalDeclD `p r.D fun p => withLocalDeclD `as listV fun as => do
      let fs ← (ss.zip r.members).mapM fun (s, m) => withLocalDeclD `a m.D fun a => do
        mkLambdaFVars #[a] (s.beta #[a, as])
      mkLambdaFVars #[p, as] (mkApp (← elimSum fs.toList) p)
  let nil ← mkListLit r.V []
  let stmt (m mp sp g : Expr) : M Expr := do
    mkEq (← mkAppM ``talkBelow #[m, mp, sp, G, mkNatLit c, nil]) (← mkAppM ``Option.some #[g])
  for (m, parts) in ← measuresOf r do
    let sm ← (Tactic.saveState : TacticM Tactic.SavedState)
    let hgs? ← try
        some <$> (List.range n).mapM fun i => do
          let mem := r.members[i]!
          withLocalDeclD `p mem.D fun p => do
            let (_, eq) ← memberEqn r i p
            let some (_, _, mid) := (← inferType eq).eq? | throwError "primrec_auto: internal error"
            let (mp, sp) := (parts[i]!.beta #[p], ss[i]!.beta #[p])
            let h ← byTactic (← mkForallFVars #[p] (← stmt m mp sp mid)) (← `(tactic| (
              $(← introArgs mem.tys.size):tactic
              try dsimp only
              repeat' split
              all_goals repeat (
                -- one round: its question or result, and the decrease
                rw [talkBelow]
                try simp only [List.length_nil, List.length_cons, List.nil_append,
                  List.cons_append, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add,
                  Nat.reduceAdd, Nat.reduceLeDiff, Nat.le_refl, Nat.not_succ_le_zero,
                  Sum.elim_inl, Sum.elim_inr, ↓reduceIte, ↓reduceDIte, *]
                try refine ite_none_eq (by first
                  | omega | (simp; done) | (simp; omega) | (simp_all; done) | (simp_all; omega)
                  | (dsimp only; decreasing_tactic)) ?_)
              all_goals first | done | rfl | (simp_all; done))))
            -- from the value of the equation back to `G`
            let P ← withLocalDeclD `v r.V fun v => do mkLambdaFVars #[v] (← stmt m mp sp v)
            mkLambdaFVars #[p] (← mkEqMP (← mkEqSymm (← mkCongrArg P eq)) (h.beta #[p]))
      catch _ => (sm.restore : TacticM Unit); pure none
    let some hgs := hgs? | continue
    let hg ← withLocalDeclD `a r.D fun a => do
      forSum (← mkLambdaFVars #[a] (← stmt m (m.beta #[a]) (s.beta #[a]) (G.beta #[a]))) hgs
    return ← mkAppOptM ``primrec_of_measure_nested #[r.D, r.V, none, none, G, m, s, mkNatLit c, hg,
      ← solveAs m, ← solveStep s r.D listV]
  throwError "primrec_auto: no measure found that decreases in the nested recursive calls"

/-- The lemmas of the helpers in `e`, other than `fn`. -/
partial def helpersIn (fn : Name) (e : Expr) : M (Array Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  let rec
    /-- Collects the helpers that `e` calls. -/
    visit (e : Expr) : M Unit := do
    match e with
    | .lam n t b bi => withLocalDecl n bi t fun y => visit (b.instantiate1 y)
    | .app .. =>
      if let .const c _ := e.getAppFn then
        if c != fn && (← isHelper c (← get).deep) then
          if let .proved (some pf) ← helper c e then
            unless (← found.get).contains pf do found.modify (·.push pf)
      for a in e.getAppArgs do visit a
    | _ => return
  visit e
  found.get

/-- `Primrec fun x => body`, for a `match` `body`: split on the term it is stuck on. -/
partial def splitMatch (x body : Expr) : M Expr := do
  let r ← if isSparse (body.getAppFn.constName?.getD .anonymous) then expandMatch body
    else whnfCore body
  unless ← isMatchApp r do return ← solve (← mkLambdaFVars #[x] r)
  let u ← expandMatch r
  if u.isAppOfArity ``dite 5 then
    let pf ← splitDite x u
    return ← mkExpectedTypeHint pf (← mkAppM ``Primrec #[← mkLambdaFVars #[x] body])
  let some d ← stuckOn r | throwError "primrec_auto: cannot read the match{indentExpr r}"
  -- a number below a literal bound is split as an element of `Fin`
  let d ← match d with
    | .proj ``Fin 0 i | .app (.app (.const ``Fin.val _) _) i =>
      pure (if (← elements (← inferType i)).isSome then i else d)
    | _ => pure d
  let T ← inferType d
  let X ← inferType x
  let r ← if (← kabstract r d).hasLooseBVars then pure r else pure u
  unless (← kabstract r d).hasLooseBVars do
    throwError "primrec_auto: cannot read the match{indentExpr r}"
  let finish (f pf : Expr) : M Expr := do
    let hd ← solve (← mkLambdaFVars #[x] d)
    let hid ← mkAppOptM ``Primrec.id #[X, none]
    let _ := f
    let res ← mkAppM ``Primrec₂.comp #[pf, hid, hd]
    mkExpectedTypeHint res (← mkAppM ``Primrec #[← mkLambdaFVars #[x] body])
  let some rule ← ruleFor T
    | let some es ← elements T
        | throwError "primrec_auto: no recursion principle for `{T}`; use `derive_primcodable`"
      let f ← withLocalDeclD `t T fun t => do
        mkLambdaFVars #[x, t] ((← kabstract r d).instantiate1 t)
      check f
      return ← finish f (← splitElements X T f es)
  let f ← withLocalDeclD `t T fun t => do
    mkLambdaFVars #[x, t] ((← kabstract r d).instantiate1 t)
  check f
  let pf ← applyRule rule X T f none
  let hd ← solve (← mkLambdaFVars #[x] d)
  let hid ← mkAppOptM ``Primrec.id #[X, none]
  let res ← mkAppM ``Primrec₂.comp #[pf, hid, hd]
  mkExpectedTypeHint res (← mkAppM ``Primrec #[← mkLambdaFVars #[x] body])

/-- `Primrec₂ f` from the elements `es` of the finite type `T`. -/
partial def splitElements (X T f : Expr) (es : Array Expr) : M Expr := do
  let all ← mkListLit T es.toList
  let hall ← byTactic
    (← withLocalDeclD `t T fun t => do
      mkForallFVars #[t] (← mkAppM ``Membership.mem #[all, t]))
    (← `(tactic| first | decide | (intro t; cases t <;> simp; done) | (intro t; nomatch t)))
  let at_ (t : Expr) : M Expr := withLocalDeclD `a X fun a => do
    mkAppM ``Primrec #[← mkLambdaFVars #[a] (mkApp2 f a t)]
  let P ← withLocalDeclD `t T fun t => do mkLambdaFVars #[t] (← at_ t)
  let mut h ← mkAppOptM ``elems_nil #[T, P]
  for e in es.reverse do
    let step ← withLocalDeclD `a X fun a => do mkLambdaFVars #[a] (← tidy (f.beta #[a, e]))
    let pf ← mkExpectedTypeHint (← solve step) (← at_ e)
    h ← mkAppOptM ``elems_cons #[T, P, e, none, pf, h]
  mkAppOptM ``of_elems #[none, none, none, none, none, none, f, all, hall, h]

/-- `Primrec fun x => if h : c then … else …`, where `h` is used at most in the partial
functions of `optionOf`. -/
partial def splitDite (x body : Expr) : M Expr := do
  let #[σ, c, inst, t, e] := body.getAppArgs | unreachable!
  let mk (b : Expr) : MetaM Expr := mkLambdaFVars #[x] b
  let el := e.beta #[← mkFreshExprMVar (mkNot c)]
  if (← instantiateMVars el).hasExprMVar then
    throwError "primrec_auto: the `else` branch uses its hypothesis{indentExpr body}"
  if t.isAppOf ``Eq.ndrec_symm then
    -- a literal pattern
    let eq ← mkAppOptM ``dite_lit #[none, none, none, none, inst, t.getAppArgs[3]!, el]
    let some (_, _, rhs) := (← inferType eq).eq? | unreachable!
    let f ← mk rhs
    let pf ← mkExpectedTypeHint (← solve f) (← mkAppM ``Primrec #[f])
    let all ← mkLambdaFVars #[x] (← mkEqSymm eq)
    return ← mkExpectedTypeHint (← mkAppM ``Primrec.of_eq #[pf, all])
      (← mkAppM ``Primrec #[← mk body])
  withLocalDeclD `h c fun h => do
    let th := t.beta #[h]
    unless th.containsFVar h.fvarId! do
      let it := mkAppN (mkConst ``ite body.getAppFn.constLevels!) #[σ, c, inst, th, el]
      let pf ← solve (← mk it)
      return ← mkExpectedTypeHint pf (← mkAppM ``Primrec #[← mk body])
    -- a partial function at `h`, as the value of an option
    let uses (u : Expr) : Bool := u.containsFVar h.fvarId! && !u.hasLooseBVars
    let some g := th.find? fun u => uses u && (optionOf u).isSome
      | -- a helper with a proof argument
        let some u := th.find? fun u => uses u && u.isApp && u.getAppFn.isConst &&
            u.getAppArgs.any (· == h)
          | throwError "primrec_auto: the `then` branch uses its hypothesis{indentExpr body}"
        unless ← isHelper u.getAppFn.constName! (← get).deep do
          throwError "primrec_auto: the `then` branch uses its hypothesis{indentExpr body}"
        let some u' ← unfoldHelper u.getAppFn.constName! u
          | throwError "primrec_auto: the `then` branch uses its hypothesis{indentExpr body}"
        let th ← tidy (th.replace fun t => if t == u then some u' else none)
        let pf ← splitDite x
          (mkAppN body.getAppFn #[σ, c, inst, ← mkLambdaFVars #[h] th, e])
        return ← mkExpectedTypeHint pf (← mkAppM ``Primrec #[← mk body])
    let some mkO := optionOf g | unreachable!
    let o ← mkO
    let ho ← byTactic (← mkForallFVars #[h] (← mkEq o (← mkAppM ``Option.some #[g])))
      (← `(tactic| (intro h; first
        | exact List.getElem?_eq_getElem _
        | exact List.head?_eq_some_head _
        | exact List.getLast?_eq_some_getLast _
        | simp)))
    let F ← withLocalDeclD `a (← inferType g) fun a => do
      mkLambdaFVars #[h, a] (th.replace fun t => if t == g then some a else none)
    let eq ← mkAppOptM ``dite_option #[none, none, c, inst, ← mkLambdaFVars #[h] o,
      ← mkLambdaFVars #[h] g, F, el, ho]
    let some (_, _, rhs) := (← inferType eq).eq? | unreachable!
    let rhs := rhs.headBeta
    let #[σ', c', inst', t', e'] := rhs.getAppArgs | unreachable!
    let rhs' := mkAppN rhs.getAppFn #[σ', c', inst', ← tidy t', e']
    let pf ← mkExpectedTypeHint (← splitDite x rhs') (← mkAppM ``Primrec #[← mk rhs])
    let all ← mkLambdaFVars #[x] (← mkEqSymm eq)
    mkExpectedTypeHint (← mkAppM ``Primrec.of_eq #[pf, all]) (← mkAppM ``Primrec #[← mk body])
where
  /-- The option with the value of the partial function `g`. -/
  optionOf (g : Expr) : Option (MetaM Expr) :=
    let a := g.getAppArgs
    if g.isAppOfArity ``getElem 8 && a[0]!.isAppOf ``List then
      some (mkAppM ``getElem? #[a[5]!, a[6]!])
    else if g.isAppOfArity ``List.head 3 then some (mkAppM ``List.head? #[a[1]!])
    else if g.isAppOfArity ``List.getLast 3 then some (mkAppM ``List.getLast? #[a[1]!])
    else if g.isAppOfArity ``Option.get 3 then some (pure a[1]!)
    else none

/-- `Primrec₂ f` by the principle `rule` of `T`. With `rec? = (fn, eqn)`, `f` is the recursive
function `fn`, unfolded by `eqn`. -/
partial def applyRule (rule : Name) (P T f : Expr) (rec? : Option (Name × Name)) : M Expr := do
  let goal ← mkAppM ``Primrec₂ #[f]
  let core := #[``primrec₂_of_nat_eqns, ``primrec₂_of_list_eqns, ``of_option_eqns, ``of_sum_eqns,
    ``of_bool_eqns, ``of_prod_eqns].contains rule
  if core then return ← applyEqns rule goal rec? false
  let σ ← inferType (f.beta #[← mkArbitrary P, ← mkArbitrary T])
  let iT ← mkAppM ``Inhabited #[T]
  let iσ ← mkAppM ``Inhabited #[σ]
  let pf ← withLocalDeclD `iT iT fun a => withLocalDeclD `iσ iσ fun b => do
    let r ← try applyEqns rule goal rec? false catch ex => do
      unless (← ex.toMessageData.toString).contains "subterm" do throw ex
      -- a right-hand side uses the subterms: prove the pair `(t, f a t)` instead
      let f₂ ← withLocalDeclD `a P fun p => withLocalDeclD `t T fun t => do
        mkLambdaFVars #[p, t] (← mkAppM ``Prod.mk #[t, f.beta #[p, t]])
      let pr ← applyEqns rule (← mkAppM ``Primrec₂ #[f₂]) rec? true
      let o ← mkFreshExprMVar goal
      let [g] ← o.mvarId!.apply (← mkConstWithFreshMVarLevels ``primrec₂_of_pair)
        | throwError "primrec_auto: internal error (pair)"
      g.assign pr
      instantiateMVars o
    mkLambdaFVars #[a, b] r
  mkAppM ``of_inhabited #[pf]
where
  /-- An unassigned value of type `t`. -/
  mkArbitrary (t : Expr) : MetaM Expr := mkFreshExprMVar t

/-- `goal`, `Primrec₂ f`, by the principle `rule`, with the steps read off the equations of `f`.
With `para`, `f` is the pair of its argument and the value. -/
partial def applyEqns (rule : Name) (goal : Expr) (rec? : Option (Name × Name)) (para : Bool) :
    M Expr := do
  let lem ← mkConstWithFreshMVarLevels rule
  let (mvs, bis, concl) ← forallMetaTelescope (← inferType lem)
  unless ← isDefEq concl goal do
    throwError "primrec_auto: `{rule}` does not apply to{indentExpr goal}"
  for mv in mvs, bi in bis do
    if bi.isInstImplicit && !(← mv.mvarId!.isAssigned) then
      unless ← isDefEq mv (← synthInstance (← inferType mv)) do
        throwError "primrec_auto: instance problem"
  -- the steps, read off the equations
  for mv in mvs do
    if ← mv.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← inferType mv)
    unless ← forallTelescope ty fun _ b => pure b.isEq do continue
    let pf ← forallTelescope ty fun xs b => do
      let some (_, lhs, rhs) := b.eq? | unreachable!
      let lhs ← tidy lhs
      -- the value of `f` at the constructor, with a proof
      let (val, prf) ← valueAt lhs
      -- abstract the arguments of the step
      let gArgs := rhs.getAppArgs
      let gm := rhs.getAppFn
      let g ← stepFn gArgs.toList xs val
      unless ← isDefEq gm g do throwError "primrec_auto: the step does not fit{indentExpr g}"
      if para && gArgs.any isMap then
        -- the list of subterms, rebuilt from the list of pairs
        let rhs ← tidy rhs
        let h ← byTactic (← mkEq val rhs) (← `(tactic| first
          | rfl
          | (simp only [List.map_map, Option.map_map, Function.comp_def, List.map_id',
              Option.map_id']; done)
          | (simp [Function.comp_def]; done)))
        return ← mkLambdaFVars xs
          (← mkExpectedTypeHint (← mkEqTrans prf h) (← instantiateMVars b))
      mkLambdaFVars xs (← mkExpectedTypeHint prf (← instantiateMVars b))
    unless ← isDefEq mv pf do throwError "primrec_auto: the equation does not fit"
  -- the steps are primitive recursive
  for mv in mvs do
    if ← mv.mvarId!.isAssigned then continue
    let ty ← whnfR (← instantiateMVars (← inferType mv))
    unless ty.isAppOfArity ``Primrec 5 do throwError "primrec_auto: unexpected hypothesis {ty}"
    mv.mvarId!.assign (← mkExpectedTypeHint (← solve ty.appArg!) ty)
  instantiateMVars (mkAppN lem mvs)
where
  /-- The value at a constructor and the proof of the equation. -/
  valueAt (lhs : Expr) : M (Expr × Expr) := do
    if para then
      -- `(t, f a t)`
      let (v, p) ← valueAt' lhs.getAppArgs[3]!
      let pr := lhs.appFn!
      return (mkApp pr v, ← mkCongrArg pr p)
    valueAt' lhs
  /-- The value at `lhs`, with a proof, by the recursor or by the equation of the function. -/
  valueAt' (lhs : Expr) : M (Expr × Expr) := do
    match rec? with
    | none => return (← whnfMatch lhs, ← mkEqRefl lhs)
    | some (_, eqn) =>
      if lhs.isAppOf ``SizeOf.sizeOf then
        -- `eqn` is the type
        let cs := (← getConstInfoInduct eqn).ctors.toArray.map (· ++ `sizeOf_spec)
        return ← simpWith (cs ++ #[``sizeOf_list_eq, ``sizeOf_option_eq]) lhs
      let (rhs, prf) ← eqnAt eqn lhs
      return (← whnfMatch (← tidy rhs), prf)
  /-- `e`, with a `match` at its head reduced. -/
  whnfMatch (e : Expr) : MetaM Expr := do
    if ← isMatchApp e then tidy (← expandMatch e) else return e
  /-- `fun args => val`, with each argument replaced in `val`: first the recursive values `f a t`
  and the lists of those, then the variables. -/
  stepFn (gArgs : List Expr) (xs : Array Expr) (val : Expr) : M Expr := do
    let tys ← gArgs.toArray.mapM fun a => inferType a
    withLocalDeclsD (tys.mapIdx fun i t => (.mkSimple s!"v{i}", fun _ => pure t)) fun vs => do
      let mut val := val
      for a in gArgs, v in vs do
        if a.isFVar then continue
        if let some (σ, es) ← listLit? a then
          let mut i := 0
          for e in es do
            let it ← mkAppM ``List.getD #[v, mkNatLit i, ← mkAppOptM ``Inhabited.default #[σ, none]]
            let e ← tidy e
            if para then
              val ← replaceTerm val e.getAppArgs[3]! (← mkAppM ``Prod.snd #[it])
              val := val.replaceFVar e.getAppArgs[2]! (← mkAppM ``Prod.fst #[it])
            else val ← replaceTerm val e it
            i := i + 1
        else if para && isMap a then
          -- `v` lists the pairs of the subterms in the field `x` and their values
          let #[α, _, f, x] := a.getAppArgs | unreachable!
          let map := a.getAppFn.constName!
          let vals ← withLocalDeclD `y α fun y => do
            let pr ← tidy (f.beta #[y])
            mkAppM map #[← mkLambdaFVars #[y] pr.getAppArgs[3]!, x]
          let snd ← withLocalDeclD `q (← inferType v).getAppArgs[0]! fun q => do
            mkAppM map #[← mkLambdaFVars #[q] (← mkAppM ``Prod.snd #[q]), v]
          let fst ← withLocalDeclD `q (← inferType v).getAppArgs[0]! fun q => do
            mkAppM map #[← mkLambdaFVars #[q] (← mkAppM ``Prod.fst #[q]), v]
          val ← replaceTerm val vals snd
          if x.isFVar then val := val.replaceFVar x fst
        else val ← replaceTerm val (← tidy a) v
      for a in gArgs, v in vs do
        if a.isFVar then val := val.replaceFVar a v
      if let some (fn, _) := rec? then
        if (val.find? (·.isConstOf fn)).isSome then
          throwError "primrec_auto: `{fn}` calls itself on something other than a direct subterm, \
            or with other parameters"
      for x in xs do
        if val.containsFVar x.fvarId! then
          throwError "primrec_auto: the value uses the subterm `{x}`"
      mkLambdaFVars vs val
  /-- The values at a list or an option of subterms. -/
  isMap (a : Expr) : Bool := a.isAppOfArity ``List.map 4 || a.isAppOfArity ``Option.map 4
  /-- `e` with `v` in place of `t`. -/
  replaceTerm (e t v : Expr) : MetaM Expr := do return (← kabstract e t).instantiate1 v
  /-- The type and the entries of a list literal. -/
  listLit? (e : Expr) : MetaM (Option (Expr × List Expr)) := do
    let e ← instantiateMVars e
    if e.isAppOfArity ``List.nil 1 then return some (e.appArg!, [])
    if e.isAppOfArity ``List.cons 3 then
      let some (σ, es) ← listLit? e.appArg! | return none
      return some (σ, e.appFn!.appArg! :: es)
    return none

end

/-- `primrec_auto` proves `Primrec f`, `Primrec₂ f` or `Computable f` from the definitions that `f`
is built from, and leaves as goals the lemmas it cannot prove; see the module docstring. -/
syntax (name := primrecAuto) "primrec_auto" : tactic

/-- The elaborator of `primrec_auto`. -/
@[tactic primrecAuto] def evalPrimrecAuto : Tactic := fun _ => withMainContext do
  let goal ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← goal.getType))
  unless tgt.isAppOfArity ``Primrec 5 || tgt.isAppOfArity ``Primrec₂ 7 ||
      tgt.isAppOfArity ``Computable 5 do
    throwError "primrec_auto: the goal is not `Primrec f`, `Primrec₂ f` or `Computable f`"
  let F ← start tgt
  let prove : M Expr := do
    let pf ← solve F
    if tgt.isAppOf ``Computable then mkAppM ``Primrec.to_comp #[pf] else return pf
  let ref ← IO.mkRef { base := ← getLCtx, baseInsts := ← getLocalInstances : State }
  let t ← Tactic.saveState
  let pf ← try prove ref
    catch ex =>
      -- again, leaving goals; the lemmas found are kept
      let empty : State := { base := ← getLCtx, baseInsts := ← getLocalInstances }
      rollback empty t ref
      ref.modify fun s => { s with lenient := true, cycle := none }
      let pf ← try prove ref catch _ => throw ex
      let start ← mkAppM ``Primrec #[F]
      for g in (← ref.get).left do
        if ← withReducible (isDefEq (← g.getType) start) then throw ex
      pure pf
  let pf ← instantiateMVars (← mkExpectedTypeHint pf tgt)
  goal.assign pf
  let used ← getMVars pf
  replaceMainGoal ((← ref.get).left.filter used.contains).toList
where
  /-- The function of the goal, of one argument. -/
  start (tgt : Expr) : MetaM Expr := do
    unless tgt.isAppOfArity ``Primrec₂ 7 do return tgt.appArg!
    let X ← mkAppM ``Prod #[tgt.getAppArgs[0]!, tgt.getAppArgs[1]!]
    withLocalDeclD `p X fun p => do mkLambdaFVars #[p] (tgt.appArg!.beta (← projs p 2))

end

end DiagonaLean.Foundations.Computability.Auto
