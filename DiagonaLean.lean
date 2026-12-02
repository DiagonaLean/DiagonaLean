/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Aalok Thakkar, Akhilesh Balaji, Kshitij Salunke, Shashank Pandey
-/
module

public import DiagonaLean.Halt.Basic
public import DiagonaLean.Halt.Encoding
public import DiagonaLean.Halt.Helpers
public import DiagonaLean.Halt.Compositions
public import DiagonaLean.Halt.Undecidable
public import DiagonaLean.Halt.Inseparable

public import DiagonaLean.UTMHalt.Basic
public import DiagonaLean.UTMHalt.UniversalTuringMachine.Basic
public import DiagonaLean.UTMHalt.UniversalTuringMachine.Translation
public import DiagonaLean.UTMHalt.UniversalTuringMachine.Existence
public import DiagonaLean.UTMHalt.Reductions.Halt_to_UTMHalt
public import DiagonaLean.UTMHalt.Undecidable

public import DiagonaLean.MPCP.Basic
public import DiagonaLean.MPCP.AlphabetLift
public import DiagonaLean.MPCP.Undecidable
public import DiagonaLean.MPCP.HaltToMPCP.Tiles
public import DiagonaLean.MPCP.HaltToMPCP.Forward
public import DiagonaLean.MPCP.HaltToMPCP.Backward
public import DiagonaLean.MPCP.Reductions.Halt_to_MPCP
public import DiagonaLean.MPCP.SynthHardness
public import DiagonaLean.MPCP.Reductions.HaltCanon_to_MPCP
public import DiagonaLean.MPCP.RE
public import DiagonaLean.SemiThue.Basic
public import DiagonaLean.SemiThue.Reductions.Halt_to_SemiThue
public import DiagonaLean.SemiThue.Reductions.HaltCanon_to_SemiThue
public import DiagonaLean.SemiThue.AlphabetLift
public import DiagonaLean.SemiThue.Undecidable
public import DiagonaLean.SemiThue.RE
public import DiagonaLean.SemiThue.SynthHardness
public import DiagonaLean.GrammarMem.Basic
public import DiagonaLean.GrammarMem.Reductions.Halt_to_GrammarMem
public import DiagonaLean.GrammarMem.Reductions.SemiThue_to_GrammarMem
public import DiagonaLean.GrammarMem.Reductions.HaltCanon_to_GrammarMem
public import DiagonaLean.GrammarMem.Undecidable
public import DiagonaLean.GrammarMem.RE
public import DiagonaLean.GrammarMem.SynthHardness

public import DiagonaLean.PCP.Basic
public import DiagonaLean.PCP.AlphabetLift
public import DiagonaLean.PCP.Reductions.Halt_to_PCP
public import DiagonaLean.PCP.Reductions.MPCP_to_PCP
public import DiagonaLean.PCP.SynthHardness
public import DiagonaLean.PCP.Primrec
public import DiagonaLean.PCP.Undecidable
public import DiagonaLean.PCP.RE

public import DiagonaLean.AmbigCFG.Basic
public import DiagonaLean.AmbigCFG.Reductions.PCP_to_AmbigCFG
public import DiagonaLean.AmbigCFG.SynthHardness
public import DiagonaLean.AmbigCFG.Reductions.PCP_to_AmbigCFGCode
public import DiagonaLean.AmbigCFG.Undecidable
public import DiagonaLean.AmbigCFG.Rename
public import DiagonaLean.AmbigCFG.Encode
public import DiagonaLean.AmbigCFG.AlphabetLift

public import DiagonaLean.EmpCFG.Basic
public import DiagonaLean.EmpCFG.Reductions.PCP_to_EmpCFG
public import DiagonaLean.EmpCFG.SynthHardness
public import DiagonaLean.EmpCFG.AlphabetLift
public import DiagonaLean.EmpCFG.Reductions.PCP_to_EmpCFGCode
public import DiagonaLean.EmpCFG.Undecidable
public import DiagonaLean.EmpCFG.RE
public import DiagonaLean.EmpCFG.Emptiness

public import DiagonaLean.MatMort.Basic
public import DiagonaLean.MatMort.Reductions.PCP_to_MatMort
public import DiagonaLean.MatMort.SynthHardness
public import DiagonaLean.MatMort.Primrec
public import DiagonaLean.MatMort.Undecidable
public import DiagonaLean.MatMort.RE

public import DiagonaLean.KAComm.TermEq.Basic
public import DiagonaLean.KAComm.TermEq.Reductions.Halt_to_TermEq
public import DiagonaLean.KAComm.TermEq.Reductions.HaltCanon_to_TermEq
public import DiagonaLean.KAComm.TermEq.SynthHardness
public import DiagonaLean.KAComm.TermEq.Undecidable
public import DiagonaLean.KAComm.TermEq.RE
public import DiagonaLean.KAComm.TermEqBool.Basic
public import DiagonaLean.KAComm.TermEqBool.Reductions.Halt_to_TermEqBool
public import DiagonaLean.KAComm.TermEqBool.Reductions.HaltCanon_to_TermEqBool
public import DiagonaLean.KAComm.TermEqBool.SynthHardness
public import DiagonaLean.KAComm.TermEqBool.Undecidable
public import DiagonaLean.KAComm.TermEqBool.RE
public import DiagonaLean.KAComm.KATermEq.Basic
public import DiagonaLean.KAComm.KATermEq.Reductions.Halt_to_KATermEq
public import DiagonaLean.KAComm.KATermEq.Reductions.HaltCanon_to_KATermEq
public import DiagonaLean.KAComm.KATermEq.SynthHardness
public import DiagonaLean.KAComm.KATermEq.Undecidable
public import DiagonaLean.KAComm.KATermEq.RE
public import DiagonaLean.KAComm.KATermEqBool.Basic
public import DiagonaLean.KAComm.KATermEqBool.Reductions.Halt_to_KATermEqBool
public import DiagonaLean.KAComm.KATermEqBool.Reductions.HaltCanon_to_KATermEqBool
public import DiagonaLean.KAComm.KATermEqBool.SynthHardness
public import DiagonaLean.KAComm.KATermEqBool.Undecidable
public import DiagonaLean.KAComm.KATermEqBool.RE
public import DiagonaLean.KAComm.LangEq.Basic
public import DiagonaLean.KAComm.LangEq.Reductions.Halt_to_LangEq
public import DiagonaLean.KAComm.LangEq.SynthHardness
public import DiagonaLean.KAComm.LangEq.Undecidable
public import DiagonaLean.KAComm.LangEqBool.Basic
public import DiagonaLean.KAComm.LangEqBool.Reductions.Halt_to_LangEqBool
public import DiagonaLean.KAComm.LangEqBool.SynthHardness
public import DiagonaLean.KAComm.LangEqBool.Undecidable
public import DiagonaLean.KAComm.ModelLe.Basic
public import DiagonaLean.KAComm.ModelLe.Reductions.Halt_to_ModelLe
public import DiagonaLean.KAComm.ModelLe.SynthHardness
public import DiagonaLean.KAComm.ModelLe.Undecidable
public import DiagonaLean.KAComm.ModelLeBool.Basic
public import DiagonaLean.KAComm.ModelLeBool.Reductions.Halt_to_ModelLeBool
public import DiagonaLean.KAComm.ModelLeBool.SynthHardness
public import DiagonaLean.KAComm.ModelLeBool.Undecidable

public import DiagonaLean.SKIConv.Basic
public import DiagonaLean.SKIConv.Reductions.Halt_to_SKIConv
public import DiagonaLean.SKIConv.Reductions.HaltCanon_to_SKIConv
public import DiagonaLean.SKIConv.SynthHardness
public import DiagonaLean.SKIConv.Undecidable
public import DiagonaLean.SKIConv.RE

public import DiagonaLean.BetaConv.Basic
public import DiagonaLean.BetaConv.Reductions.Halt_to_BetaConv
public import DiagonaLean.BetaConv.Reductions.HaltCanon_to_BetaConv
public import DiagonaLean.BetaConv.SynthHardness
public import DiagonaLean.BetaConv.Undecidable
public import DiagonaLean.BetaConv.RE

public import DiagonaLean.Rice.Basic
public import DiagonaLean.Rice.Reductions.Halt_to_Rice
public import DiagonaLean.Rice.SynthHardness
public import DiagonaLean.Rice.Undecidable

public import DiagonaLean.Rabin.Basic
public import DiagonaLean.Rabin.BoundedCode
public import DiagonaLean.Rabin.FixedGame
public import DiagonaLean.Rabin.Strategies
public import DiagonaLean.Rabin.Reductions.Halt_to_Rabin
public import DiagonaLean.Rabin.Undecidable
public import DiagonaLean.Rabin.SynthHardness
public import DiagonaLean.Rabin.ComputableStrategy

public import DiagonaLean.MatrixGame.Basic
public import DiagonaLean.MatrixGame.Search
public import DiagonaLean.MatrixGame.Attractor
public import DiagonaLean.MatrixGame.Reductions.MatMort_to_MatrixGame
public import DiagonaLean.MatrixGame.Undecidable
public import DiagonaLean.MatrixGame.RE
public import DiagonaLean.MatrixGame.SynthHardness

public import DiagonaLean.CFGame.Basic
public import DiagonaLean.CFGame.Simulation
public import DiagonaLean.CFGame.Regular
public import DiagonaLean.CFGame.Target
public import DiagonaLean.CFGame.Rename
public import DiagonaLean.CFGame.Codes
public import DiagonaLean.CFGame.Reductions.ListHalt_to_CFGame
public import DiagonaLean.CFGame.SynthHardness
public import DiagonaLean.CFGame.Undecidable
public import DiagonaLean.TeamGame.Basic
public import DiagonaLean.TeamGame.Machine
public import DiagonaLean.TeamGame.Construction
public import DiagonaLean.TeamGame.Correctness
public import DiagonaLean.TeamGame.Winning
public import DiagonaLean.TeamGame.Coding
public import DiagonaLean.TeamGame.Finite
public import DiagonaLean.TeamGame.Primrec
public import DiagonaLean.TeamGame.Reductions.Halt_to_TeamGame
public import DiagonaLean.TeamGame.Reductions.ListHalt_to_TeamGame
public import DiagonaLean.TeamGame.SynthHardness
public import DiagonaLean.TeamGame.Undecidable

public import DiagonaLean.CM2.Basic
public import DiagonaLean.CM2.Assembly
public import DiagonaLean.CM2.Arithmetic
public import DiagonaLean.CM2.Registers
public import DiagonaLean.CM2.Link
public import DiagonaLean.CM2.Simulation
public import DiagonaLean.CM2.Assembler
public import DiagonaLean.CM2.Reductions.ListHalt_to_CM2
public import DiagonaLean.CM2.Undecidable
public import DiagonaLean.CM2.RE
public import DiagonaLean.CM2.SynthHardness

public import DiagonaLean.FinValid.Basic
public import DiagonaLean.FinValid.Code
public import DiagonaLean.FinValid.CM2ToFinSat.Sentence
public import DiagonaLean.FinValid.CM2ToFinSat.Forward
public import DiagonaLean.FinValid.CM2ToFinSat.Backward
public import DiagonaLean.FinValid.Reductions.CM2_to_FinValidSat
public import DiagonaLean.FinValid.Reductions.FinSat_to_FinValid
public import DiagonaLean.FinValid.Reductions.CM2_to_FinValidCode
public import DiagonaLean.FinValid.SynthHardness
public import DiagonaLean.FinValid.Undecidable

public import DiagonaLean.Synthetic.Definitions
public import DiagonaLean.Synthetic.ReductionChain
public import DiagonaLean.Synthetic.HaltReduction
public import DiagonaLean.Synthetic.Tactics.ReductionPath
public import DiagonaLean.Synthetic.Tactics.UndecFrom
public import DiagonaLean.Synthetic.Tactics.ReduceFromPCP
public import DiagonaLean.Synthetic.ReductionCheck
public import DiagonaLean.Synthetic.MetaprogramCheck
public import DiagonaLean.Synthetic.AxiomCheck

public import DiagonaLean.Foundations.Computability.Prim
public import DiagonaLean.Foundations.Computability.StackProof
public import DiagonaLean.Foundations.Computability.RegularExpression
public import DiagonaLean.Foundations.Computability.PrimrecRec
public import DiagonaLean.Foundations.Computability.PolyTree
public import DiagonaLean.Foundations.Computability.TaggedCode
public import DiagonaLean.Foundations.Computability.FinsetPrim
public import DiagonaLean.Foundations.Computability.IntPrim
public import DiagonaLean.Foundations.Computability.MatrixPrim
public import DiagonaLean.Foundations.Computability.DerivePrimcodable
public import DiagonaLean.Foundations.Computability.DerivePrimrec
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
public import DiagonaLean.Foundations.Computability.ListHalt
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

public import DiagonaLean.KAComm.KleeneAlgebra.PreKleene
public import DiagonaLean.KAComm.KleeneAlgebra.PreKleeneNotKleene
public import DiagonaLean.KAComm.KleeneAlgebra.Free
public import DiagonaLean.KAComm.KleeneAlgebra.FiniteLangCounterexample
public import DiagonaLean.KAComm.KleeneAlgebra.FiniteLangExpansion
public import DiagonaLean.KAComm.KleeneAlgebra.SetStar
public import DiagonaLean.KAComm.KleeneAlgebra.Doubled
public import DiagonaLean.KAComm.KleeneAlgebra.Representable
public import DiagonaLean.KAComm.KleeneAlgebra.Automata
public import DiagonaLean.KAComm.KleeneAlgebra.Expansion
public import DiagonaLean.KAComm.KleeneAlgebra.BoundedOutput
public import DiagonaLean.KAComm.KleeneAlgebra.SingleStep
public import DiagonaLean.KAComm.KleeneAlgebra.Completeness
public import DiagonaLean.KAComm.KleeneAlgebra.Copy
public import DiagonaLean.KAComm.KleeneAlgebra.Syntax
public import DiagonaLean.KAComm.KleeneAlgebra.Soundness
public import DiagonaLean.KAComm.KleeneAlgebra.FreeKA
public import DiagonaLean.KAComm.KleeneAlgebra.Inequality
public import DiagonaLean.KAComm.KleeneAlgebra.Separation
public import DiagonaLean.KAComm.KleeneAlgebra.ExprCode
public import DiagonaLean.KAComm.KleeneAlgebra.RExpPrimcodable
public import DiagonaLean.KAComm.KleeneAlgebra.ProofSearch
public import DiagonaLean.KAComm.KleeneAlgebra.Instance
public import DiagonaLean.KAComm.KleeneAlgebra.InstanceCode
public import DiagonaLean.KAComm.KleeneAlgebra.BinarySubst
public import DiagonaLean.KAComm.KleeneAlgebra.Race
public import DiagonaLean.KAComm.KleeneAlgebra.BoolCode
public import DiagonaLean.KAComm.KleeneAlgebra.CanonRace
public import DiagonaLean.KAComm.KleeneAlgebra.Between

public import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.Configurations
public import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.Transition
public import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.TraceCompleteness
public import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.LanguageSoundness
public import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.MachineTerms
public import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.Halting
public import DiagonaLean.Degrees.Complete
public import DiagonaLean.Degrees.Rewriting
public import DiagonaLean.Degrees.Matrices

/-! # DiagonaLean

The root module. It imports every module of the library, so that `lake build` builds all of it
and the checks of `scripts/checks.txt` see all of it. -/
