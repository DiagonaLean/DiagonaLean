# Key definitions, theorems and tactics

A map of what you reach for when proving a problem undecidable in DiagonaLean: the notions,
the theorems that connect them, the tactics, and the pitfalls that cost time. Names are as on
`main`; the deprecated aliases of former names were removed on 2026-11-27 and 2026-11-29. The rules
a result must follow are in [CONTRIBUTING.md](CONTRIBUTING.md).

## 1. Two layers of reductions

Every reduction is a function plus a proof that it reduces `p` to `q`. The two layers differ in how
the function's computability is certified.

| notation | definition | kind | meaning |
|---|---|---|---|
| `p ⪯_s[f] q` | `ReducesVia f p q` | `Prop` | `∀ x, p x ↔ q (f x)`; nothing about `f` |
| `p ⪯_s q` | `SynthReduction p q` | data | synthetic: `f` is computable because Lean compiles it (checked by `#check_reductions`) |
| `p ⪯[f] q` | `ComputablyReducesVia f p q` | `Prop` | `Computable f ∧ p ⪯_s[f] q` |
| `p ⪯ q` | `ComputableReduction p q` | data | proved: carries `Computable f`, kernel-checked |
| — | `ManyOneReducible p q` (Mathlib) | `Prop` | `∃ f, p ⪯[f] q` (`manyOneReducible_iff_exists`) |

`_s` reads "no proof of computability attached". Reductions are data (`Type`), so they are `def`s,
never `theorem`s; the correctness proof inside is the theorem (`src_reducesto_tgt_spec`).

**Halting reductions.**

| | synthetic | proved |
|---|---|---|
| source | `HaltProblem` (machines `EncodableTM Bool × List Bool`, not `Primcodable`) | `HaltCanon` (canonical machines `CanonTM × List Bool`, `Primcodable`) |
| reduction | `SynthHaltReduction P := HaltProblem ⪯_s P` | `HaltReduction P := HaltCanon ⪯ P` |
| hardness | — | `HaltHard P := Nonempty (HaltReduction P)` (a `Prop`, allowed) |

Files: `Synthetic/Definitions.lean`, `Synthetic/HaltReduction.lean`,
`Foundations/Computability/ComputableReduction.lean`, `Foundations/Computability/HaltCanon.lean`.

## 2. Moving between the layers

| from | to | by |
|---|---|---|
| `s : p ⪯_s q`, `h : Computable s.f` | `p ⪯ q` | `ComputableReduction.ofSynth s h` |
| `c : p ⪯ q` | `p ⪯_s q` | `c.toSynth` |
| `h : p ⪯[f] q` | `p ⪯ q` | `ComputableReduction.ofRed h`; back: `c.red` |
| `h : HaltReduction P` | `SynthHaltReduction P` | `h.toSynthHalt` (through the fixed bridge `synthHaltToCanon : HaltProblem ⪯_s HaltCanon`) |
| `h : HaltReduction p`, `r : p ⪯ q` | `HaltReduction q` | `h.trans r` |
| `h : SynthHaltReduction p`, `r : p ⪯_s q` | `SynthHaltReduction q` | `h.comp r` (`SynthHaltReduction.comp`) |
| `p ⪯_s q`, `q ⪯_s r` | `p ⪯_s r` | `SynthReduction.trans`; also `.refl`, `.compl` |

One synthetic step makes a chain synthetic. A proved halting reduction can only come from a proved
root (from `HaltCanon`); proving the last link computable does not upgrade a synthetic root.

## 3. From hardness to "no machine decides it"

| theorem | statement |
|---|---|
| `HaltHard.not_computablePred` | `HaltHard P → ¬ ComputablePred P` |
| `HaltHard.not_machineDecidable` | `HaltHard P → Computable enc → ¬ MachineDecidable enc P` |
| `haltHard_iff` | `HaltHard P ↔ ManyOneReducible HaltCanon P` |
| `haltHard_iff_manyOneReducible_haltK` | `HaltHard P ↔ ManyOneReducible HaltK P`, where `HaltK c := (c.eval 0).Dom` is Mathlib's halting problem on `Nat.Partrec.Code`; through `manyOneEquiv_haltCanon_haltK : ManyOneEquiv HaltCanon HaltK` and `manyOneReducible_haltK_of_rePred` (s-m-n, `Code.curry`) (`Foundations/Computability/HaltK.lean`) |
| `Undecidable P` | `¬ ComputablePred P` (an `abbrev`); `undecidable_iff`: no computable `f : β → Bool` with `Decider f P`; `Undecidable.not_machineDecidable`, `HaltHard.undecidable`, `HaltReduction.undecidable` (`Foundations/Computability/Undecidable.lean`) |
| `not_computablePred_haltCanon` | `¬ ComputablePred HaltCanon` |
| `not_computablePred_of_reduces` | `r : p ⪯_s q`, `Computable r.f`, `¬ ComputablePred p` → `¬ ComputablePred q` |
| `not_computablePred_of_selfHalt` | a computable map of machine codes that reduces self-halting gives `¬ ComputablePred` (the older route; new results go through `HaltHard`) |
| `not_machineDecidable_of_not_computablePred` | `Computable enc → ¬ ComputablePred P → ¬ MachineDecidable enc P` |
| `not_computablePred_of_bitsPair` | for an encoding `bitsPair (c a) (c b)` (the binary digits of a pair of codes) with a primitive recursive decoder `d` of `c`: `¬ MachineDecidable` under it gives `¬ ComputablePred` (used for the KAComm language problems `LangEq`, `ModelLe` and their `…Bool` forms; decoders `skcDec`, `tcDec`, `rcDec` from `TaggedCode.decode`, and `rcbDec` for KAComm over `Bool`, `KleeneAlgebra/BoolCode.lean`) |
| `machineDecidable_iff` | `MachineDecidable enc P ↔ ComputablePred P`, for a computable `enc` with a computable decoder `dec` (`dec (enc x) = some x`; `MachineBridge.lean`) |
| `ComputableReduction.manyOneReducible` | `p ⪯ q → ManyOneReducible p q` |
| `REPred.of_reduces`, `REPred.of_manyOneReducible` | r.e.-ness pulls back along reductions |

### Completeness and degrees

| theorem | statement |
|---|---|
| `REPred.of_exists_primrecPred` | `(∀ a, p a ↔ ∃ k, q a k)` with `q` primitive recursive → `REPred p` (`MachineBridge.lean`) |
| `REPred.of_exists_primrecPred_witness` | the same with witnesses `w` of any `Primcodable` type, such as the solutions themselves (`MachineBridge.lean`) |
| `exists_machine` | a partial recursive `g` as one fixed machine that halts on the tape of `n` **exactly** when `g n` is defined (`PartrecToCslib.lean`); the converse through the two custom layers is `eval_dom_of_simulation` (`Simulation.lean`) |
| `exists_halts_tape_iff_of_rePred` | `REPred p →` one machine halts on the primitive recursive tape of `a` exactly when `p a` (`HaltComplete.lean`); on raw bit strings, `exists_halts_iff_of_rePred` (`UTMHalt/UniversalTuringMachine/Existence.lean`) |
| `manyOneReducible_haltCanon_of_rePred` | `REPred p → ManyOneReducible p HaltCanon`: `HaltCanon` is complete for the r.e. predicates (`HaltComplete.lean`) |
| `ManyOneReducible.of_rePred_of_haltHard` | `REPred p → HaltHard q → ManyOneReducible p q` |
| `manyOneEquiv_of_haltHard_of_rePred` | halting-hard r.e. predicates are `ManyOneEquiv` |
| `CoHaltHard p` | `HaltHard (fun x => ¬ p x)`: the complement of `HaltCanon` reduces to `p` (`coHaltHard_iff`, `Foundations/Computability/CoHalt.lean`) |
| `HaltHard.coHaltHard_compl` | the complement of a halting-hard predicate is co-halting-hard |
| `CoHaltHard.not_computablePred`, `.not_machineDecidable`, `.not_rePred` | co-halting-hard predicates are undecidable and not r.e. (`haltCanon_rePred`, `not_rePred_compl_haltCanon`) |
| `ManyOneReducible.of_coRE_of_coHaltHard`, `manyOneEquiv_of_coHaltHard_of_coRE` | the degree of the complement of the halting problem |
| `EmpCFG.Code.empty_coHaltHard`, `EmpCFG.Code.empty_coRE`, `EmpCFG.Code.empty_not_rePred` | emptiness of the intersection of grammar codes is co-halting-hard and not r.e. (`EmpCFG/Emptiness.lean`) |
| `SemiThue.rePred`, `SKIConv.rePred`, `BetaConv.rePred` | the rewriting problems are r.e. (`X/RE.lean`) |
| `PCP.rePred`, `MPCP.rePred`, `MatMort.rePred` | PCP, MPCP and matrix mortality are r.e., by a search over solutions (`X/RE.lean`) |
| `KAComm.TermEq.rePred`, `KAComm.KATermEq.rePred`, and the `Bool` forms | the KAComm equality problems are r.e., by the proof search `checks_prim` (`X/RE.lean`) |
| `GrammarMem.rePred`, `GrammarMem.EmptyWord.rePred`, `EmpCFG.Code.rePred` | membership for grammar codes and intersection of grammar codes are r.e., through the search of `SemiThue.rePred` (`X/RE.lean`) |
| `REPred.of_reaches` | reaching a stopping configuration of a primitive recursive step function is r.e. (`Foundations/Computability/Reaches.lean`) |
| `CM2.rePred`, `ListHalt.rePred` | halting of two-counter machines and of list machines is r.e., by `REPred.of_reaches` (`CM2/RE.lean`, `Foundations/Computability/ListHaltRE.lean`) |
| `X.complete` | `REPred P ∧ ∀ q, REPred q → ManyOneReducible q P`: every problem that is halting-hard and r.e. is complete for the r.e. problems, stated by `re_results` (`Degrees/Complete.lean`) |
| `manyOneEquiv_of_complete p q` | two problems registered by `halt_results` and `re_results` are `ManyOneEquiv` (`Foundations/Computability/HaltResults.lean`) |
| `Degrees.semiThue_equiv_skiConv`, `skiConv_equiv_betaConv`, `semiThue_equiv_betaConv` | the three rewriting problems are many-one equivalent (`Degrees/Rewriting.lean`) |
| `MatrixGame.rePred` | whether Eve has a winning strategy is r.e., by a bounded search run on a whole level of the game tree at once (`winsList`, recursion on `ℕ` with one changing argument) (`MatrixGame/RE.lean`) |
| `Degrees.matMort_equiv_matrixGame` | matrix mortality and the matrix game are many-one equivalent (`Degrees/Matrices.lean`); their `X.complete` are in `Degrees/Complete.lean` |

### The arithmetical hierarchy

| theorem | statement |
|---|---|
| `IsSigma k p`, `IsPi k p` | `IsSigma 0 p` is `ComputablePred p`; `p` is `Σₖ₊₁` when `p a ↔ ∃ n, q (a, n)` with `q` a `Πₖ` predicate; `Πₖ` is the complement of `Σₖ`, and `Π₀` is computability too (`isPi_zero_iff`). Unfolded by `isSigma_zero_iff`, `isSigma_succ_iff`, `isPi_iff` (`Foundations/Arithmetical/Basic.lean`) |
| `UniversalSigma k`, `UniversalPi k` | the source of hardness for level `k`, on `Nat.Partrec.Code × ℕ`: `k` alternating quantifiers in front of a bounded run `Code.evaln`; `UniversalSigma 1 (c, x) ↔ (c.eval x).Dom` (`universalSigma_one_iff`) |
| `IsSigma.comp`, `IsSigma.of_manyOneReducible`, `IsSigma.and`, `IsSigma.or`, `IsPi.and`, `IsPi.or`, `IsSigma.isSigma_succ`, `IsSigma.isPi_succ`, `isSigma_of_computablePred` | each level is closed under computable preimages, `∧` and `∨`, and included in both levels above it (`Closure.lean`) |
| `IsSigma.exists`, `IsPi.forall`, `IsPi.exists`, `IsSigma.forall` | quantifiers over `ℕ`: `∃` keeps `Σₖ₊₁`, `∀` keeps `Πₖ₊₁`, and `∃` in front of `Πₖ` (`∀` in front of `Σₖ`) gives `Σₖ₊₁` (`Πₖ₊₁`); the predicate is curried, `q : α → ℕ → Prop`, so that `apply` finds it |
| `manyOneReducible_universalSigma`, `manyOneReducible_universalPi` | every `Σₖ₊₁` (`Πₖ₊₁`) predicate reduces to `UniversalSigma (k + 1)` (`UniversalPi (k + 1)`), by `a ↦ (c, encode a)` for a fixed code `c` (`Universal.lean`) |
| `isSigma_one_iff_rePred`, `isPi_one_iff_rePred_not` | `Σ₁` is `REPred`, `Π₁` is co-r.e. |
| `not_isPi_universalSigma`, `not_isSigma_universalPi` | the hierarchy theorem: `UniversalSigma (k + 1)` is not `Πₖ₊₁` |
| `SigmaHard k P`, `PiHard k P`, `SigmaReduction`, `PiReduction` | `UniversalSigma k ⪯ P`, `UniversalPi k ⪯ P`, as `HaltHard` with another source; reductions compose by `SigmaReduction.trans`, `PiReduction.trans`, and hardness transfers by `SigmaHard.of_manyOneReducible`, `PiHard.of_manyOneReducible` (`Hardness.lean`). `reduce_from` and `hard_reduce_from` start only from `HaltReduction`. Level 0 is degenerate, since `UniversalSigma 0` is computable |
| `sigmaHard_iff_forall`, `piHard_iff_forall`, `piHard_iff_sigmaHard_not` | for levels `k + 1`, hardness is many-one reducibility from every predicate of the level, over types in any universe (one direction for two predicates: `ManyOneReducible.of_isSigma_of_sigmaHard`, `.of_isPi_of_piHard`); `Πₖ`-hardness is `Σₖ`-hardness of the complement |
| `sigmaHard_one_iff_haltHard`, `piHard_one_iff_coHaltHard`, `SigmaHard.haltHard`, `PiHard.coHaltHard` | level 1 is `HaltHard` and `CoHaltHard`, through `manyOneEquiv_universalSigma_one_haltK`, and every higher level implies them |
| `SigmaHard.not_isPi`, `.not_isSigma_of_le`, `.not_isPi_of_le`, `.not_computablePred`, `.not_machineDecidable`, and for `PiHard` the same with `Σ` and `Π` exchanged | a `Σₖ₊₁`-hard predicate is not `Πₖ₊₁`, so not `Σₘ` for `m ≤ k`, not `Πₘ` for `m ≤ k + 1`, not computable and not decided by any machine |
| `SigmaHard.manyOneEquiv`, `PiHard.manyOneEquiv`, `manyOneEquiv_of_sigmaHard_of_isSigma`, `manyOneEquiv_of_piHard_of_isPi` | a complete predicate (hard and in the level) is many-one equivalent to the universal predicate of its level, so two complete predicates of a level are many-one equivalent |
| `Total`, `FiniteDomain`; `isPi_two_total`, `piHard_two_total`, `isSigma_two_finiteDomain`, `sigmaHard_two_finiteDomain` | `Total c`: `c` converges on every input; `FiniteDomain c`: on finitely many. `Total` is `Π₂`-complete, by `(c, x) ↦ c.curry x` (`totalReduction`), and `FiniteDomain` is `Σ₂`-complete (`finiteDomainReduction`); neither they nor their complements are r.e. (`not_rePred_total`, `not_rePred_not_total`, `not_rePred_finiteDomain`, `not_rePred_not_finiteDomain`) (`Domains.lean`) |

## 4. Alphabets: functors on codes

A problem whose instances are built from letters is a `CodeFunctor` (`Foundations/Codes/Functor.lean`):
encoding the letters by a good code preserves and reflects the problem. Then

| theorem | gives |
|---|---|
| `CodeFunctor.lift b0 b1 hne` | `F.Prob (over α) ⪯_s F.Prob (over β)` for two distinct letters of `β` |
| `CodeFunctor.undecidableOf` | a synthetic halting reduction over every alphabet with two letters |
| `CodeFunctor.not_computablePred_lift` | `¬ ComputablePred` over every nontrivial `Primcodable` alphabet |
| `CodeFunctor.manyOneEquiv` | the problem is many-one equivalent over any two nontrivial alphabets |
| `CodeFunctor.computableLift`, `haltReductionOf`, `haltHard_lift` | the proved versions, given `Computable (F.liftMap b0 b1)` (`ComputableLift.lean`) |

Functors in use: `mpcpFunctor`, `pcpFunctor`, `semiThueFunctor` (synchronizing codes, systems with
non-empty left sides), `ambCodeFunctor`. The letters are data, so a definition takes `b0 b1 hne`
explicitly (`…Over b0 b1 hne`); `Nontrivial α` is enough only for `Prop` results.

## 5. Tactics and commands

| tactic | use |
|---|---|
| `synth_reduce_from h with f [unfold \| using spec \| using fwd bwd]` | closes `SynthHaltReduction q` from a synthetic halting reduction `h` to `p` and a function `f` with `p ⪯_s[f] q`: the link is built from `f` and its correctness, with no bundled definition. With no `using`, leaves `forward` (`x`, `hp`) and `backward` (`x`, `hq`). `f` is checked at tactic time to be a compiled program. `h` may be a problem, found as `synthFromHalt`/`synthFromHaltBool` in its namespace. (`Foundations/Computability/ReduceFrom.lean`) |
| `hard_reduce_from h with f …` | the same forms for `HaltReduction q`, `HaltHard q`, `¬ ComputablePred q`, `¬ MachineDecidable enc q`: the link is `⟨f, Computable f, proof⟩`, `Computable f` closed by `fun_prop` or left open. `h` is a `HaltReduction`, `HaltHard p` (not for the data goal), `¬ ComputablePred p`, or a problem registered with `HaltSource` (data) / `HaltHardFact` (a proposition). `reduce_from h with …` picks between the two by the goal. Applied terms after `with`/`using` need parentheses. (`Foundations/Computability/ReduceFrom.lean`) |
| `hard_reduce_from h with f₁ using s₁, via r, with f₂ …` | a chain: links separated by commas, each `with f …` or `via r`, composed in order; also for `synth_reduce_from` and `reduce_from`. On a hard goal one computability goal per function or synthetic link, tagged `computable_f` (or `computable_i`). Every link but the last needs `using`. (`Foundations/Computability/ReduceFrom.lean`) |
| `upgrade s` | from a synthetic halting reduction `s : SynthHaltReduction q`, proves `HaltReduction q`, `HaltHard q`, `¬ ComputablePred q` or `¬ MachineDecidable enc q`: cuts the chain of `s` at the last problem with a proved halting reduction (`foo` for `synthFoo`, same explicit arguments; a hypothesis; `HaltSource`), and upgrades the synthetic links after it, one `Computable f` goal per link tried with `fun_prop` (tags as for chains). Errors name the chain when no cut exists, and a link whose types are not `Primcodable`. (`Foundations/Computability/Upgrade.lean`) |
| `reduce_from h via r` | closes `SynthHaltReduction q`, `HaltReduction q`, `HaltHard q`, `¬ ComputablePred q`, `¬ MachineDecidable enc q` from a halting reduction `h` to `p` and a link `r : p ⪯_s q` or `p ⪯ q`. The goal picks the layer. A synthetic link is upgraded with `ofSynth`, and its `Computable r.f` is closed by `fun_prop` when the link's function has a lemma. A synthetic `h` with a proved goal is an error. (`Foundations/Computability/ReduceFrom.lean`) |
| `halt_results P from r` | a command: from `r : HaltReduction P`, states the theorems `haltHard`, `not_computablePred` and `not_machineDecidable` in the current namespace. `r` may also be a proof of `HaltHard P`, when the reduction takes constants that exist only classically (`SKIConv/Undecidable.lean`: `exists_isUniversal.elim fun u hu => … ⟨fromHaltWith …⟩`). `halt_results P over_letters from r` states them over every nontrivial alphabet, from `r b0 b1 hne` (`HaltHard.of_letters`); `halt_results Name for …` puts them under `Name`. (`Foundations/Computability/HaltResults.lean`) |
| `re_results P from h` | a command, after `halt_results` for `P`: from `h : REPred P`, states `complete : REPred P ∧ ∀ q, REPred q → ManyOneReducible q P` and registers `REFact P`, so that `manyOneEquiv_of_complete p q` proves two registered problems many-one equivalent. `re_results Name for …` puts the theorem under `Name`. Every halting-hard r.e. problem is registered in `Degrees/Complete.lean`. (`Foundations/Computability/HaltResults.lean`) |
| `undec? from P`, `undec?`, `reduction_path`, `undec from P` | search the reduction graph (breadth first) for a route to the goal (`SynthHaltReduction q`, `¬ ComputablePred q`, `¬ MachineDecidable enc q`, `HaltReduction q`, `HaltHard q`): edges are closed `P ⪯_s Q` / `P ⪯ Q` definitions, `@[undecReduction]` first, then any in the imports; sources are `@[undecHardness]` theorems, which `halt_results` tags. `undec?` prints the route as `reduce_from h via r₁, via r₂, …`, the form library proofs use: the search forms are rejected in the library (`MetaprogramCheck`, rule `search`), since their route depends on the imports. `undec from h via r₁, …` follows a given route. (`Synthetic/Tactics/ReductionPath.lean`, `UndecFrom.lean`, `Foundations/Computability/UndecTransfer.lean`) |
| `code_lift F from h` | lifts `h` over the source alphabet to the goal's alphabet. A halting reduction `h` goes through `reduce_from h via` the lift (synthetic `F.lift` or proved `F.computableLift`, by the goal), so every `reduce_from` goal works, e.g. `HaltReduction (@MPCP.DecisionProblem α)` from `MPCP.fromHalt`; `h : ¬ ComputablePred` gives `¬ ComputablePred` and `¬ MachineDecidable`; `code_lift F` alone proves `ManyOneEquiv`. Needs `hne : b0 ≠ b1` in context for a halting reduction. (`Foundations/Codes/Tactic.lean`) |
| `reduce_from_pcp over_letters b0 b1 with f …` | `synth_reduce_from (PCP.synthFromHaltOver b0 b1 _) with f …`, the letters and `b0 ≠ b1` found automatically; `via R` is the older form |
| `fun_prop` | `Primrec`, `PrimrecPred`, `Computable` goals, from registered lemmas (`Foundations/Computability/Prim.lean`, `IntPrim.lean`, `MatrixPrim.lean`, `FinsetPrim.lean`) |
| `derive_primrec f [inst…]` | command: states `Primrec fun x : A₁ × A₂ => f x.1 x.2`, proves it by `unfold f; fun_prop`, registers it as `f_prim` with `@[fun_prop]` |
| `primrec_rec` | tactic for structural recursion on `ℕ`, `List`, or a type with `derive_primcodable`: `@[fun_prop] theorem f_primrec : Primrec f := by primrec_rec` |
| `derive_primcodable T` | command: `Primcodable T` for an inductive type (fields `T`, `List T`, `Option T`, `Primcodable` data), with constructor lemmas and `T.primrec_of_eqns` |
| `RegularExpression` | Mathlib's regular expressions are `Primcodable` by `derive_primcodable`, with `fun_prop` lemmas for `+`, `*`, `0`, `1` (`Foundations/Computability/RegularExpression.lean`) |
| `tm_computes F`, `tm_computer F` | a Turing machine computing a function (`Foundations/Computability/Computer.lean`) |
| `#check_reductions` (`local`) | checks every reduction's dependency closure for escape hatches; run by CI on the whole library |

## 6. Problems and their predicates

Every problem has a one-argument predicate `X.DecisionProblem` (an object of the category of
problems); proofs may use a curried form. MPCP: `MPCP.Solvable c P` (curried, used by the proofs)
and `MPCP.DecisionProblem (c, P)` (`decisionProblem_iff`, by `rfl`). Headline abbreviations at a
fixed type remain (`HaltProblem`, `MPCProblem`, `PCProblem`, KAComm `…BoolProblem`); the
duplicates `MatMortProblem`, `AmbigCFGProblem` and `EmpCFGProblem` were removed.

**Package names** live in the target's namespace: `Tgt.synthFromSrc` (a link), `Tgt.synthFromHalt`
(a halting reduction), `…Over b0 b1 hne`, `…Bool`, `synthCompl…` (the complement),
`X.synthAlphabetLift`; proved versions drop `synth` (`MPCP.fromHalt`, `MPCP.haltHard`).

**Proved halting reductions** (`HaltReduction`, 2026-11-23): the root `MPCP.fromHalt` (over
`Alpha ℕ Sym2`, through `canonInst = instOf c.start c.table w`, `MPCP/Reductions/HaltCanon_to_MPCP.lean`), and from it
`MPCP.fromHaltOver`/`…Bool`, `PCP.fromHalt`/`…Over`/`…Bool`, `MatMort.fromHalt`,
`MatrixGame.fromHalt` (from `MatMort.fromHalt` along `signGame`),
`ListHalt.fromHalt` (a second root: list machines given by a table, through `canonList`,
`Foundations/Computability/ListHalt.lean`; a simulation reduces from it with one function on tables)
and from it `CM2.fromHalt` (along `listToCM2`), `CFGame.fromHalt` (along `listToCFGame`) and
`TeamGame.fromHalt`, `TeamGame.complFromHalt` (along `listToTeamGame`, for reachability and the
complement of safety),
`EmpCFG.codeFromHaltTerm`, `AmbigCFG.codeFromHaltSum` (fixed terminal shapes) and, lifted to grammar
codes over every alphabet with two letters, `EmpCFG.codeFromHaltOver`, `AmbigCFG.codeFromHaltOver`.
Each problem states its consequences with `halt_results` (`X.haltHard`, `X.not_computablePred`,
`X.not_machineDecidable`, with a prefix such as `SemiThue.Pos.` or `EmpCFG.Code.` for a second
problem in the namespace). A second root from `HaltCanon`,
on the same table construction: `SemiThue.posFromHalt`/`…Over`, `SemiThue.fromHaltOver`/`…Bool`,
`SemiThue.toEmptyFromHalt` (`SemiThue/Undecidable.lean`, through `canonToEmpty`), and from it
`GrammarMem.emptyWordFromHalt`, `GrammarMem.fromHalt`. Constructions on tables share
`MPCP.Reduction.SameTable` (same lookup, same state numbers) and `CanonTM.sameTable`. Still only
synthetic: the grammar problems on
Mathlib's `ContextFreeGrammar` (not `Primcodable`), Rice, Rabin's game (`Rabin.not_computablePred`
from self-halting), and the KAComm language problems
`LangEq`, `ModelLe` and their `…Bool` forms (their reduction `haltRed` is built from a machine's
own state type, so making it computable on canonical machines is its own project). Their `¬ ComputablePred` results are kernel-checked all the same.
SKI, β, and KAComm's `KATermEq`, `TermEq` and their `…Bool` forms are halting-hard all the same
(`SKIConv.haltHard`, `BetaConv.haltHard`, `KAComm.KATermEq.haltHard`, …, in their
`Undecidable.lean`; the KAComm race on canonical data is `KAComm/KleeneAlgebra/CanonRace.lean`):
`HaltHard` is a
proposition, so the constants are obtained inside its proof, and the reduction from canonical
machines (`SKIConv.fromHaltWith U C …`, through `dataCanon` and `ProofRace.haltCanon_iff` in
`Foundations/Computability/CanonRace.lean`) is proved computable for each choice of them.

## 7. Pitfalls that cost time

* **`abbrev` link functions.** `fun_prop` unfolds reducible definitions before it looks up a
  lemma, so a lemma about an `abbrev` never fires. Make link functions `def`s with a
  `@[fun_prop]` lemma (`matImage` was an `abbrev` until 2026-11-23).
* **State `Primrec` lemmas uncurried for `fun_prop`.** `Primrec₂ f` is not what `fun_prop`
  matches; `derive_primrec` states `Primrec fun x => f x.1 x.2`. Keep a `Primrec₂` corollary if
  callers want one (`mpcpToPcp_primrec := mpcpToPcp_prim`).
* **`variable`s end with their namespace.** Re-opening `namespace Reduction` after an `end`
  needs the `variable {α} [Primcodable α]` again.
* **`Nat.pair` on literals** makes unification evaluate huge numbers: `attribute [local
  irreducible] Nat.pair` (as in `KAComm/KleeneAlgebra/Between.lean`).
* **Aliases.** An old name for data is `@[deprecated New (since := …)] abbrev old := @New`. An
  `alias` of a lemma breaks field notation on terms typed with the old name; restate the lemma.
* **Deprecations inside macros** are reported at the macro's call site, not at the name.
* **Packages declared from another namespace** use `def _root_.DiagonaLean.Tgt.synthFromSrc`,
  which keeps the file's `variable`s and `open`s.
* **Existence claims.** `∃ f, p ⪯_s[f] q` and `Nonempty (p ⪯_s q)` are vacuous and rejected;
  `HaltHard P` and `∃ f, p ⪯[f] q` (= `ManyOneReducible`) are meaningful and allowed.
* **No `native_decide`, `partial`, `implemented_by`, `sorry`, `noncomputable`** anywhere a
  reduction depends on (CONTRIBUTING 4).

## 8. Checking your work

* `lake build` for the library; `lake test` for the tests in `test/`, or
  `lake env lean test/ReduceFromTest.lean` for one of them.
* `scripts/ci-local.sh` runs everything CI runs (about 4 minutes: build, metaprogram and layering
  checks, lint, `fun_prop` tests, `#check_reductions` and its tests); `--style-only` checks the
  100-character limit on added lines in seconds.
* Run the full check once per coherent batch of changes, not after every small edit; it is the
  `reductions` step that takes the time.
