/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Correspondence.MPCP.Undecidable
public import DiagonaLean.Correspondence.MPCP.RE
public import DiagonaLean.Correspondence.PCP.Undecidable
public import DiagonaLean.Correspondence.PCP.RE
public import DiagonaLean.Rewriting.SemiThue.Undecidable
public import DiagonaLean.Rewriting.SemiThue.RE
public import DiagonaLean.Rewriting.SKIConv.Undecidable
public import DiagonaLean.Rewriting.SKIConv.RE
public import DiagonaLean.Rewriting.BetaConv.Undecidable
public import DiagonaLean.Rewriting.BetaConv.RE
public import DiagonaLean.Matrices.MatMort.Undecidable
public import DiagonaLean.Matrices.MatMort.RE
public import DiagonaLean.Games.MatrixGame.Undecidable
public import DiagonaLean.Games.MatrixGame.RE
public import DiagonaLean.KleeneAlgebra.TermEq.Undecidable
public import DiagonaLean.KleeneAlgebra.TermEq.RE
public import DiagonaLean.KleeneAlgebra.KATermEq.Undecidable
public import DiagonaLean.KleeneAlgebra.KATermEq.RE
public import DiagonaLean.KleeneAlgebra.TermEqBool.Undecidable
public import DiagonaLean.KleeneAlgebra.TermEqBool.RE
public import DiagonaLean.KleeneAlgebra.KATermEqBool.Undecidable
public import DiagonaLean.KleeneAlgebra.KATermEqBool.RE
public import DiagonaLean.Grammars.GrammarMem.Undecidable
public import DiagonaLean.Grammars.GrammarMem.RE
public import DiagonaLean.Grammars.EmpCFG.Undecidable
public import DiagonaLean.Grammars.EmpCFG.RE
public import DiagonaLean.Machines.TwoCounter.Undecidable
public import DiagonaLean.Machines.TwoCounter.RE
public import DiagonaLean.Foundations.Computability.ListHaltRE

@[expose] public section

/-! # Problems complete for the recursively enumerable problems

Each problem below is halting-hard (`X.haltHard`, by `halt_results`) and recursively enumerable
(`X.rePred`). The halting problem is complete for the recursively enumerable problems
(`manyOneReducible_haltCanon_of_rePred`), so each of them is: `re_results` states `X.complete`
(`REPred P ∧ ∀ q, REPred q → ManyOneReducible q P`, completeness in Rogers' sense), and registers
the problem so that any two of them are many-one equivalent by `manyOneEquiv_of_complete`.

## Main statements

* `MPCP.complete`, `PCP.complete`, `SemiThue.complete`, `SKIConv.complete`, `BetaConv.complete`,
  `MatMort.complete`, `MatrixGame.complete`: PCP, MPCP, string rewriting, SKI convertibility,
  β-conversion, matrix mortality and the matrix game.
* `TermEq.complete`, `KATermEq.complete` and their `Bool` forms.
* `GrammarMem.complete`, `GrammarMem.EmptyWord.complete`, `EmpCFG.Code.complete`.
* `TwoCounter.complete`, `ListHalt.complete`: halting of two-counter machines and of list machines.

## References

* H. Rogers, *Theory of Recursive Functions and Effective Computability* (1967), Section 7.2
-/

namespace DiagonaLean

open Foundations.Computability Foundations.Grammar

namespace Correspondence.MPCP

variable {α : Type} [Primcodable α] [Nontrivial α]

re_results (@DecisionProblem α) from rePred

end Correspondence.MPCP

namespace Correspondence.PCP

variable {α : Type} [Primcodable α] [Nontrivial α]

re_results (@DecisionProblem α) from rePred

end Correspondence.PCP

namespace Rewriting.SemiThue

variable {α : Type} [Primcodable α] [Nontrivial α]

re_results (@DecisionProblem α) from (by classical exact rePred)

end Rewriting.SemiThue

namespace Rewriting.SKIConv

re_results DecisionProblem from rePred

end Rewriting.SKIConv

namespace Rewriting.BetaConv

re_results DecisionProblem from rePred

end Rewriting.BetaConv

namespace Matrices.MatMort

re_results DecisionProblem from rePred

end Matrices.MatMort

namespace Games.MatrixGame

re_results DecisionProblem from rePred

end Games.MatrixGame

namespace KleeneAlgebra.TermEq

re_results DecisionProblem from rePred

end KleeneAlgebra.TermEq

namespace KleeneAlgebra.KATermEq

re_results DecisionProblem from rePred

end KleeneAlgebra.KATermEq

namespace KleeneAlgebra.TermEqBool

re_results DecisionProblem from rePred

end KleeneAlgebra.TermEqBool

namespace KleeneAlgebra.KATermEqBool

re_results DecisionProblem from rePred

end KleeneAlgebra.KATermEqBool

namespace Grammars.GrammarMem

variable {T : Type} [Primcodable T]

re_results (@DecisionProblem T) from rePred

re_results EmptyWord for (fun g : { g : GrammarCode T // IsType0 g } => EmptyWordProblem g.1)
  from EmptyWord.rePred

end Grammars.GrammarMem

namespace Grammars.EmpCFG

variable {α : Type} [Primcodable α] [DecidableEq α] [Nontrivial α]

re_results Code for (fun c : CFGCode α × CFGCode α => IntersectionNonempty c.1.toCFG c.2.toCFG)
  from Code.rePred

end Grammars.EmpCFG

namespace Machines.TwoCounter

re_results DecisionProblem from rePred

end Machines.TwoCounter

namespace Foundations.Computability.ListHalt

re_results (DecisionProblem (none : Option Normalize.Sym2)) from rePred none

end Foundations.Computability.ListHalt

end DiagonaLean
