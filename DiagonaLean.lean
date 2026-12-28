/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Aalok Thakkar, Akhilesh Balaji, Kshitij Salunke, Shashank Pandey
-/
module

-- Machines.

public import DiagonaLean.Machines.Halt.Basic
public import DiagonaLean.Machines.Halt.Encoding
public import DiagonaLean.Machines.Halt.Helpers
public import DiagonaLean.Machines.Halt.Compositions
public import DiagonaLean.Machines.Halt.Undecidable
public import DiagonaLean.Machines.Halt.Inseparable

public import DiagonaLean.Machines.UTMHalt.Basic
public import DiagonaLean.Machines.UTMHalt.UniversalTuringMachine.Basic
public import DiagonaLean.Machines.UTMHalt.UniversalTuringMachine.Translation
public import DiagonaLean.Machines.UTMHalt.UniversalTuringMachine.Existence
public import DiagonaLean.Machines.UTMHalt.Reductions.Halt_to_UTMHalt
public import DiagonaLean.Machines.UTMHalt.Undecidable

public import DiagonaLean.Machines.Rice.Basic
public import DiagonaLean.Machines.Rice.Reductions.HaltK_to_Rice
public import DiagonaLean.Machines.Rice.Reductions.Halt_to_Rice
public import DiagonaLean.Machines.Rice.SynthHardness
public import DiagonaLean.Machines.Rice.Undecidable

public import DiagonaLean.Machines.TwoCounter.Basic
public import DiagonaLean.Machines.TwoCounter.Assembly
public import DiagonaLean.Machines.TwoCounter.Arithmetic
public import DiagonaLean.Machines.TwoCounter.Registers
public import DiagonaLean.Machines.TwoCounter.Link
public import DiagonaLean.Machines.TwoCounter.Simulation
public import DiagonaLean.Machines.TwoCounter.Assembler
public import DiagonaLean.Machines.TwoCounter.Primcodable
public import DiagonaLean.Machines.TwoCounter.Reductions.ListHalt_to_TwoCounter
public import DiagonaLean.Machines.TwoCounter.Undecidable
public import DiagonaLean.Machines.TwoCounter.RE
public import DiagonaLean.Machines.TwoCounter.SynthHardness

-- Correspondence.

public import DiagonaLean.Correspondence.MPCP.Basic
public import DiagonaLean.Correspondence.MPCP.AlphabetLift
public import DiagonaLean.Correspondence.MPCP.Undecidable
public import DiagonaLean.Correspondence.MPCP.HaltToMPCP.Tiles
public import DiagonaLean.Correspondence.MPCP.HaltToMPCP.Forward
public import DiagonaLean.Correspondence.MPCP.HaltToMPCP.Backward
public import DiagonaLean.Correspondence.MPCP.Reductions.Halt_to_MPCP
public import DiagonaLean.Correspondence.MPCP.SynthHardness
public import DiagonaLean.Correspondence.MPCP.Reductions.HaltCanon_to_MPCP
public import DiagonaLean.Correspondence.MPCP.RE

public import DiagonaLean.Correspondence.PCP.Basic
public import DiagonaLean.Correspondence.PCP.AlphabetLift
public import DiagonaLean.Correspondence.PCP.Reductions.Halt_to_PCP
public import DiagonaLean.Correspondence.PCP.Reductions.MPCP_to_PCP
public import DiagonaLean.Correspondence.PCP.SynthHardness
public import DiagonaLean.Correspondence.PCP.Primrec
public import DiagonaLean.Correspondence.PCP.Undecidable
public import DiagonaLean.Correspondence.PCP.RE

-- Rewriting.

public import DiagonaLean.Rewriting.SemiThue.Basic
public import DiagonaLean.Rewriting.SemiThue.Reductions.Halt_to_SemiThue
public import DiagonaLean.Rewriting.SemiThue.Reductions.HaltCanon_to_SemiThue
public import DiagonaLean.Rewriting.SemiThue.AlphabetLift
public import DiagonaLean.Rewriting.SemiThue.Undecidable
public import DiagonaLean.Rewriting.SemiThue.RE
public import DiagonaLean.Rewriting.SemiThue.SynthHardness

public import DiagonaLean.Rewriting.BetaConv.Basic
public import DiagonaLean.Rewriting.BetaConv.Reductions.Halt_to_BetaConv
public import DiagonaLean.Rewriting.BetaConv.Reductions.HaltCanon_to_BetaConv
public import DiagonaLean.Rewriting.BetaConv.SynthHardness
public import DiagonaLean.Rewriting.BetaConv.Undecidable
public import DiagonaLean.Rewriting.BetaConv.RE

public import DiagonaLean.Rewriting.SKIConv.Basic
public import DiagonaLean.Rewriting.SKIConv.Reductions.Halt_to_SKIConv
public import DiagonaLean.Rewriting.SKIConv.Reductions.HaltCanon_to_SKIConv
public import DiagonaLean.Rewriting.SKIConv.SynthHardness
public import DiagonaLean.Rewriting.SKIConv.Undecidable
public import DiagonaLean.Rewriting.SKIConv.RE

-- Grammars.

public import DiagonaLean.Grammars.GrammarMem.Basic
public import DiagonaLean.Grammars.GrammarMem.Reductions.Halt_to_GrammarMem
public import DiagonaLean.Grammars.GrammarMem.Reductions.SemiThue_to_GrammarMem
public import DiagonaLean.Grammars.GrammarMem.Reductions.HaltCanon_to_GrammarMem
public import DiagonaLean.Grammars.GrammarMem.Undecidable
public import DiagonaLean.Grammars.GrammarMem.RE
public import DiagonaLean.Grammars.GrammarMem.SynthHardness

public import DiagonaLean.Grammars.AmbigCFG.Basic
public import DiagonaLean.Grammars.AmbigCFG.Reductions.PCP_to_AmbigCFG
public import DiagonaLean.Grammars.AmbigCFG.SynthHardness
public import DiagonaLean.Grammars.AmbigCFG.Reductions.PCP_to_AmbigCFGCode
public import DiagonaLean.Grammars.AmbigCFG.Undecidable
public import DiagonaLean.Grammars.AmbigCFG.Rename
public import DiagonaLean.Grammars.AmbigCFG.Encode
public import DiagonaLean.Grammars.AmbigCFG.AlphabetLift

public import DiagonaLean.Grammars.EmpCFG.Basic
public import DiagonaLean.Grammars.EmpCFG.Reductions.PCP_to_EmpCFG
public import DiagonaLean.Grammars.EmpCFG.SynthHardness
public import DiagonaLean.Grammars.EmpCFG.AlphabetLift
public import DiagonaLean.Grammars.EmpCFG.Reductions.PCP_to_EmpCFGCode
public import DiagonaLean.Grammars.EmpCFG.Undecidable
public import DiagonaLean.Grammars.EmpCFG.RE

-- Matrices.

public import DiagonaLean.Matrices.MatMort.Basic
public import DiagonaLean.Matrices.MatMort.Reductions.PCP_to_MatMort
public import DiagonaLean.Matrices.MatMort.SynthHardness
public import DiagonaLean.Matrices.MatMort.Primrec
public import DiagonaLean.Matrices.MatMort.Undecidable
public import DiagonaLean.Matrices.MatMort.RE

-- Games.

public import DiagonaLean.Games.Rabin.Basic
public import DiagonaLean.Games.Rabin.BoundedCode
public import DiagonaLean.Games.Rabin.FixedGame
public import DiagonaLean.Games.Rabin.Strategies
public import DiagonaLean.Games.Rabin.Reductions.Halt_to_Rabin
public import DiagonaLean.Games.Rabin.Undecidable
public import DiagonaLean.Games.Rabin.SynthHardness
public import DiagonaLean.Games.Rabin.ComputableStrategy

public import DiagonaLean.Games.MatrixGame.Basic
public import DiagonaLean.Games.MatrixGame.Search
public import DiagonaLean.Games.MatrixGame.Strategies
public import DiagonaLean.Games.MatrixGame.Reductions.MatMort_to_MatrixGame
public import DiagonaLean.Games.MatrixGame.Undecidable
public import DiagonaLean.Games.MatrixGame.RE
public import DiagonaLean.Games.MatrixGame.SynthHardness

public import DiagonaLean.Games.CFGame.Attractor
public import DiagonaLean.Games.CFGame.Basic
public import DiagonaLean.Games.CFGame.Primcodable
public import DiagonaLean.Games.CFGame.Simulation
public import DiagonaLean.Games.CFGame.Regular
public import DiagonaLean.Games.CFGame.Target
public import DiagonaLean.Games.CFGame.Rename
public import DiagonaLean.Games.CFGame.Codes
public import DiagonaLean.Games.CFGame.Reductions.ListHalt_to_CFGame
public import DiagonaLean.Games.CFGame.SynthHardness
public import DiagonaLean.Games.CFGame.Undecidable

public import DiagonaLean.Games.TeamGame.Basic
public import DiagonaLean.Games.TeamGame.Machine
public import DiagonaLean.Games.TeamGame.Construction
public import DiagonaLean.Games.TeamGame.Correctness
public import DiagonaLean.Games.TeamGame.Winning
public import DiagonaLean.Games.TeamGame.Coding
public import DiagonaLean.Games.TeamGame.Finite
public import DiagonaLean.Games.TeamGame.Primrec
public import DiagonaLean.Games.TeamGame.Reductions.Halt_to_TeamGame
public import DiagonaLean.Games.TeamGame.Reductions.ListHalt_to_TeamGame
public import DiagonaLean.Games.TeamGame.SynthHardness
public import DiagonaLean.Games.TeamGame.Undecidable

-- Kleene algebra.

public import DiagonaLean.KleeneAlgebra.TermEq.Basic
public import DiagonaLean.KleeneAlgebra.TermEq.Reductions.Halt_to_TermEq
public import DiagonaLean.KleeneAlgebra.TermEq.Reductions.HaltCanon_to_TermEq
public import DiagonaLean.KleeneAlgebra.TermEq.SynthHardness
public import DiagonaLean.KleeneAlgebra.TermEq.Undecidable
public import DiagonaLean.KleeneAlgebra.TermEq.RE

public import DiagonaLean.KleeneAlgebra.TermEqBool.Basic
public import DiagonaLean.KleeneAlgebra.TermEqBool.Reductions.Halt_to_TermEqBool
public import DiagonaLean.KleeneAlgebra.TermEqBool.Reductions.HaltCanon_to_TermEqBool
public import DiagonaLean.KleeneAlgebra.TermEqBool.SynthHardness
public import DiagonaLean.KleeneAlgebra.TermEqBool.Undecidable
public import DiagonaLean.KleeneAlgebra.TermEqBool.RE

public import DiagonaLean.KleeneAlgebra.KATermEq.Basic
public import DiagonaLean.KleeneAlgebra.KATermEq.Reductions.Halt_to_KATermEq
public import DiagonaLean.KleeneAlgebra.KATermEq.Reductions.HaltCanon_to_KATermEq
public import DiagonaLean.KleeneAlgebra.KATermEq.SynthHardness
public import DiagonaLean.KleeneAlgebra.KATermEq.Undecidable
public import DiagonaLean.KleeneAlgebra.KATermEq.RE

public import DiagonaLean.KleeneAlgebra.KATermEqBool.Basic
public import DiagonaLean.KleeneAlgebra.KATermEqBool.Reductions.Halt_to_KATermEqBool
public import DiagonaLean.KleeneAlgebra.KATermEqBool.Reductions.HaltCanon_to_KATermEqBool
public import DiagonaLean.KleeneAlgebra.KATermEqBool.SynthHardness
public import DiagonaLean.KleeneAlgebra.KATermEqBool.Undecidable
public import DiagonaLean.KleeneAlgebra.KATermEqBool.RE

public import DiagonaLean.KleeneAlgebra.LangEq.Basic
public import DiagonaLean.KleeneAlgebra.LangEq.Reductions.Halt_to_LangEq
public import DiagonaLean.KleeneAlgebra.LangEq.SynthHardness
public import DiagonaLean.KleeneAlgebra.LangEq.Undecidable

public import DiagonaLean.KleeneAlgebra.LangEqBool.Basic
public import DiagonaLean.KleeneAlgebra.LangEqBool.Reductions.Halt_to_LangEqBool
public import DiagonaLean.KleeneAlgebra.LangEqBool.SynthHardness
public import DiagonaLean.KleeneAlgebra.LangEqBool.Undecidable

public import DiagonaLean.KleeneAlgebra.ModelLe.Basic
public import DiagonaLean.KleeneAlgebra.ModelLe.Reductions.Halt_to_ModelLe
public import DiagonaLean.KleeneAlgebra.ModelLe.SynthHardness
public import DiagonaLean.KleeneAlgebra.ModelLe.Undecidable

public import DiagonaLean.KleeneAlgebra.ModelLeBool.Basic
public import DiagonaLean.KleeneAlgebra.ModelLeBool.Reductions.Halt_to_ModelLeBool
public import DiagonaLean.KleeneAlgebra.ModelLeBool.SynthHardness
public import DiagonaLean.KleeneAlgebra.ModelLeBool.Undecidable

-- Degrees.

public import DiagonaLean.Degrees.Complete
public import DiagonaLean.Degrees.Rewriting
public import DiagonaLean.Degrees.Matrices

-- Synthetic.

public import DiagonaLean.Synthetic.Definitions
public import DiagonaLean.Synthetic.ReductionChain
public import DiagonaLean.Synthetic.HaltReduction
public import DiagonaLean.Synthetic.Tactics.ReductionPath
public import DiagonaLean.Synthetic.Tactics.UndecFrom
public import DiagonaLean.Synthetic.Tactics.ReduceFromPCP
public import DiagonaLean.Synthetic.ReductionCheck
public import DiagonaLean.Synthetic.MetaprogramCheck
public import DiagonaLean.Synthetic.AxiomCheck

-- Foundations.

public import DiagonaLean.Foundations.Computability.Prim
public import DiagonaLean.Foundations.Computability.StackProof
public import DiagonaLean.Foundations.Computability.RegularExpression
public import DiagonaLean.Foundations.Computability.PrimrecRec
public import DiagonaLean.Foundations.Computability.PrimrecCode.Basic
public import DiagonaLean.Foundations.Computability.PrimrecCode.Eval
public import DiagonaLean.Foundations.Computability.PolyTree
public import DiagonaLean.Foundations.Computability.TaggedCode
public import DiagonaLean.Foundations.Computability.FinsetPrim
public import DiagonaLean.Foundations.Computability.IntPrim
public import DiagonaLean.Foundations.Computability.MatrixPrim
public import DiagonaLean.Foundations.Computability.DerivePrimcodable
public import DiagonaLean.Foundations.Computability.DerivePrimrec
public import DiagonaLean.Foundations.Computability.CoreTypes
public import DiagonaLean.Foundations.Computability.PrimrecRules
public import DiagonaLean.Foundations.Computability.PrimrecAuto
public import DiagonaLean.Foundations.Computability.IntCases
public import DiagonaLean.Foundations.Computability.DerivePrimrecAll
public import DiagonaLean.Foundations.Computability.ListConfig
public import DiagonaLean.Foundations.Computability.TM0ToCslib
public import DiagonaLean.Foundations.Computability.PartrecToCslib
public import DiagonaLean.Foundations.Computability.RunAfterWrite
public import DiagonaLean.Foundations.Computability.HaltSearch
public import DiagonaLean.Foundations.Computability.Interpreter
public import DiagonaLean.Foundations.Computability.Queue
public import DiagonaLean.Foundations.Computability.Compiler
public import DiagonaLean.Foundations.Computability.Computer
public import DiagonaLean.Foundations.Computability.CodeSim
public import DiagonaLean.Foundations.Computability.ProofRace
public import DiagonaLean.Foundations.Computability.OutputSearch
public import DiagonaLean.Foundations.Computability.MachineBridge
public import DiagonaLean.Foundations.Computability.MachineComputes
public import DiagonaLean.Foundations.Computability.ComputableReduction
public import DiagonaLean.Foundations.Computability.HaltCanon
public import DiagonaLean.Foundations.Computability.Simulation
public import DiagonaLean.Foundations.Computability.HaltComplete
public import DiagonaLean.Foundations.Computability.Undecidable
public import DiagonaLean.Foundations.Computability.CanonRace
public import DiagonaLean.Foundations.Computability.HaltResults
public import DiagonaLean.Foundations.Computability.ReduceFrom
public import DiagonaLean.Foundations.Computability.Upgrade
public import DiagonaLean.Foundations.Computability.UndecTransfer
public import DiagonaLean.Foundations.Computability.ListMachine
public import DiagonaLean.Foundations.Computability.ListMachine.Basic
public import DiagonaLean.Foundations.Computability.ListHalt
public import DiagonaLean.Foundations.Computability.ListHalt.Basic
public import DiagonaLean.Foundations.Computability.ListHaltRE
public import DiagonaLean.Foundations.Computability.Reaches
public import DiagonaLean.Foundations.Computability.CoHalt
public import DiagonaLean.Foundations.Computability.HaltK
public import DiagonaLean.Foundations.Computability.Normalize.Table
public import DiagonaLean.Foundations.Computability.Normalize.Conditions
public import DiagonaLean.Foundations.Computability.Normalize.Normalize
public import DiagonaLean.Foundations.Computability.Normalize.Cell
public import DiagonaLean.Foundations.Computability.Normalize.Halting
public import DiagonaLean.Foundations.Computability.Normalize.Input
public import DiagonaLean.Foundations.Computability.Normalize.Invariant
public import DiagonaLean.Foundations.Computability.Normalize.Machine
public import DiagonaLean.Foundations.Computability.Normalize.Properties
public import DiagonaLean.Foundations.Computability.Normalize.Sim
public import DiagonaLean.Foundations.Computability.Normalize.Steps

public import DiagonaLean.Foundations.Games.Basic
public import DiagonaLean.Foundations.Games.GaleStewart
public import DiagonaLean.Foundations.Games.Play

public import DiagonaLean.Foundations.Grammar.Code
public import DiagonaLean.Foundations.Rewriting.SRS
public import DiagonaLean.Foundations.Rewriting.Primcodable
public import DiagonaLean.Foundations.Grammar.ToSRS
public import DiagonaLean.Foundations.Grammar.Rewriting

public import DiagonaLean.Foundations.Codes.Basic
public import DiagonaLean.Foundations.Codes.Unary
public import DiagonaLean.Foundations.Codes.Correspondence
public import DiagonaLean.Foundations.Codes.Rewriting
public import DiagonaLean.Foundations.Codes.Grammar
public import DiagonaLean.Foundations.Codes.Functor
public import DiagonaLean.Foundations.Codes.ComputableLift
public import DiagonaLean.Foundations.Codes.Tactic

public import DiagonaLean.Foundations.CombinatoryLogic.Code
public import DiagonaLean.Foundations.CombinatoryLogic.Conv
public import DiagonaLean.Foundations.CombinatoryLogic.ProofSearch
public import DiagonaLean.Foundations.CombinatoryLogic.Race
public import DiagonaLean.Foundations.CombinatoryLogic.Primcodable

public import DiagonaLean.Foundations.LambdaCalculus.Code
public import DiagonaLean.Foundations.LambdaCalculus.Conv
public import DiagonaLean.Foundations.LambdaCalculus.ProofSearch
public import DiagonaLean.Foundations.LambdaCalculus.Translation
public import DiagonaLean.Foundations.LambdaCalculus.Race
public import DiagonaLean.Foundations.LambdaCalculus.Primcodable

public import DiagonaLean.Foundations.KleeneAlgebra.PreKleene
public import DiagonaLean.Foundations.KleeneAlgebra.PreKleeneNotKleene
public import DiagonaLean.Foundations.KleeneAlgebra.Free
public import DiagonaLean.Foundations.KleeneAlgebra.FiniteLangCounterexample
public import DiagonaLean.Foundations.KleeneAlgebra.FiniteLangExpansion
public import DiagonaLean.Foundations.KleeneAlgebra.SetStar
public import DiagonaLean.Foundations.KleeneAlgebra.Doubled
public import DiagonaLean.Foundations.KleeneAlgebra.Representable
public import DiagonaLean.Foundations.KleeneAlgebra.Automata
public import DiagonaLean.Foundations.KleeneAlgebra.Expansion
public import DiagonaLean.Foundations.KleeneAlgebra.BoundedOutput
public import DiagonaLean.Foundations.KleeneAlgebra.SingleStep
public import DiagonaLean.Foundations.KleeneAlgebra.Completeness
public import DiagonaLean.Foundations.KleeneAlgebra.Copy
public import DiagonaLean.Foundations.KleeneAlgebra.Syntax
public import DiagonaLean.Foundations.KleeneAlgebra.Soundness
public import DiagonaLean.Foundations.KleeneAlgebra.FreeKA
public import DiagonaLean.Foundations.KleeneAlgebra.Inequality
public import DiagonaLean.Foundations.KleeneAlgebra.Separation
public import DiagonaLean.Foundations.KleeneAlgebra.ExprCode
public import DiagonaLean.Foundations.KleeneAlgebra.RExpPrimcodable
public import DiagonaLean.Foundations.KleeneAlgebra.ProofSearch
public import DiagonaLean.Foundations.KleeneAlgebra.Instance
public import DiagonaLean.Foundations.KleeneAlgebra.InstanceCode
public import DiagonaLean.Foundations.KleeneAlgebra.BinarySubst
public import DiagonaLean.Foundations.KleeneAlgebra.Race
public import DiagonaLean.Foundations.KleeneAlgebra.BoolCode
public import DiagonaLean.Foundations.KleeneAlgebra.CanonRace
public import DiagonaLean.Foundations.KleeneAlgebra.Between
public import DiagonaLean.Foundations.KleeneAlgebra.MachineEncoding.Configurations
public import DiagonaLean.Foundations.KleeneAlgebra.MachineEncoding.Transition
public import DiagonaLean.Foundations.KleeneAlgebra.MachineEncoding.TraceCompleteness
public import DiagonaLean.Foundations.KleeneAlgebra.MachineEncoding.LanguageSoundness
public import DiagonaLean.Foundations.KleeneAlgebra.MachineEncoding.MachineTerms
public import DiagonaLean.Foundations.KleeneAlgebra.MachineEncoding.Halting

/-! # DiagonaLean

The root module. It imports every module of the library, so that `lake build` builds all of it
and the checks of `scripts/checks.txt` see all of it. -/
