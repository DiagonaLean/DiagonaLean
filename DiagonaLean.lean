/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prathamesh TVH, Aalok Thakkar, Akhilesh Balaji, Kshitij Salunke, Shashank Pandey
-/

import DiagonaLean.Halt.Basic
import DiagonaLean.Halt.Encoding
import DiagonaLean.Halt.Helpers
import DiagonaLean.Halt.Compositions
import DiagonaLean.Halt.Undecidable
import DiagonaLean.Halt.Inseparable

import DiagonaLean.UTMHalt.Basic
import DiagonaLean.UTMHalt.UniversalTuringMachine.Basic
import DiagonaLean.UTMHalt.UniversalTuringMachine.Translation
import DiagonaLean.UTMHalt.Reductions.Halt_to_UTMHalt
import DiagonaLean.UTMHalt.Undecidable

import DiagonaLean.MPCP.Basic
import DiagonaLean.MPCP.AlphabetLift
import DiagonaLean.MPCP.Undecidable
import DiagonaLean.MPCP.Reductions.Halt_to_MPCP
import DiagonaLean.MPCP.SynthHardness
import DiagonaLean.MPCP.Reductions.HaltCanon_to_MPCP
import DiagonaLean.MPCP.RE
import DiagonaLean.SemiThue.Basic
import DiagonaLean.SemiThue.Reductions.Halt_to_SemiThue
import DiagonaLean.SemiThue.Reductions.HaltCanon_to_SemiThue
import DiagonaLean.SemiThue.AlphabetLift
import DiagonaLean.SemiThue.Undecidable
import DiagonaLean.SemiThue.RE
import DiagonaLean.SemiThue.SynthHardness
import DiagonaLean.GrammarMem.Basic
import DiagonaLean.GrammarMem.Reductions.Halt_to_GrammarMem
import DiagonaLean.GrammarMem.Reductions.SemiThue_to_GrammarMem
import DiagonaLean.GrammarMem.Reductions.HaltCanon_to_GrammarMem
import DiagonaLean.GrammarMem.Undecidable
import DiagonaLean.GrammarMem.RE
import DiagonaLean.GrammarMem.SynthHardness

import DiagonaLean.PCP.Basic
import DiagonaLean.PCP.AlphabetLift
import DiagonaLean.PCP.Reductions.Halt_to_PCP
import DiagonaLean.PCP.Reductions.MPCP_to_PCP
import DiagonaLean.PCP.SynthHardness
import DiagonaLean.PCP.Primrec
import DiagonaLean.PCP.Undecidable
import DiagonaLean.PCP.RE

import DiagonaLean.AmbigCFG.Basic
import DiagonaLean.AmbigCFG.Reductions.PCP_to_AmbigCFG
import DiagonaLean.AmbigCFG.SynthHardness
import DiagonaLean.AmbigCFG.Reductions.PCP_to_AmbigCFGCode
import DiagonaLean.AmbigCFG.Undecidable
import DiagonaLean.AmbigCFG.Rename
import DiagonaLean.AmbigCFG.Encode
import DiagonaLean.AmbigCFG.AlphabetLift

import DiagonaLean.EmpCFG.Basic
import DiagonaLean.EmpCFG.Reductions.PCP_to_EmpCFG
import DiagonaLean.EmpCFG.SynthHardness
import DiagonaLean.EmpCFG.AlphabetLift
import DiagonaLean.EmpCFG.Reductions.PCP_to_EmpCFGCode
import DiagonaLean.EmpCFG.Undecidable
import DiagonaLean.EmpCFG.RE
import DiagonaLean.EmpCFG.Emptiness

import DiagonaLean.MatMort.Basic
import DiagonaLean.MatMort.Reductions.PCP_to_MatMort
import DiagonaLean.MatMort.SynthHardness
import DiagonaLean.MatMort.Primrec
import DiagonaLean.MatMort.Undecidable
import DiagonaLean.MatMort.RE

import DiagonaLean.KAComm.TermEq.Basic
import DiagonaLean.KAComm.TermEq.Reductions.Halt_to_TermEq
import DiagonaLean.KAComm.TermEq.Reductions.HaltCanon_to_TermEq
import DiagonaLean.KAComm.TermEq.SynthHardness
import DiagonaLean.KAComm.TermEq.Undecidable
import DiagonaLean.KAComm.TermEq.RE
import DiagonaLean.KAComm.TermEqBool.Basic
import DiagonaLean.KAComm.TermEqBool.Reductions.Halt_to_TermEqBool
import DiagonaLean.KAComm.TermEqBool.Reductions.HaltCanon_to_TermEqBool
import DiagonaLean.KAComm.TermEqBool.SynthHardness
import DiagonaLean.KAComm.TermEqBool.Undecidable
import DiagonaLean.KAComm.TermEqBool.RE
import DiagonaLean.KAComm.KATermEq.Basic
import DiagonaLean.KAComm.KATermEq.Reductions.Halt_to_KATermEq
import DiagonaLean.KAComm.KATermEq.Reductions.HaltCanon_to_KATermEq
import DiagonaLean.KAComm.KATermEq.SynthHardness
import DiagonaLean.KAComm.KATermEq.Undecidable
import DiagonaLean.KAComm.KATermEq.RE
import DiagonaLean.KAComm.KATermEqBool.Basic
import DiagonaLean.KAComm.KATermEqBool.Reductions.Halt_to_KATermEqBool
import DiagonaLean.KAComm.KATermEqBool.Reductions.HaltCanon_to_KATermEqBool
import DiagonaLean.KAComm.KATermEqBool.SynthHardness
import DiagonaLean.KAComm.KATermEqBool.Undecidable
import DiagonaLean.KAComm.KATermEqBool.RE
import DiagonaLean.KAComm.LangEq.Basic
import DiagonaLean.KAComm.LangEq.Reductions.Halt_to_LangEq
import DiagonaLean.KAComm.LangEq.SynthHardness
import DiagonaLean.KAComm.LangEq.Undecidable
import DiagonaLean.KAComm.LangEqBool.Basic
import DiagonaLean.KAComm.LangEqBool.Reductions.Halt_to_LangEqBool
import DiagonaLean.KAComm.LangEqBool.SynthHardness
import DiagonaLean.KAComm.LangEqBool.Undecidable
import DiagonaLean.KAComm.ModelLe.Basic
import DiagonaLean.KAComm.ModelLe.Reductions.Halt_to_ModelLe
import DiagonaLean.KAComm.ModelLe.SynthHardness
import DiagonaLean.KAComm.ModelLe.Undecidable
import DiagonaLean.KAComm.ModelLeBool.Basic
import DiagonaLean.KAComm.ModelLeBool.Reductions.Halt_to_ModelLeBool
import DiagonaLean.KAComm.ModelLeBool.SynthHardness
import DiagonaLean.KAComm.ModelLeBool.Undecidable

import DiagonaLean.SKIConv.Basic
import DiagonaLean.SKIConv.Reductions.Halt_to_SKIConv
import DiagonaLean.SKIConv.Reductions.HaltCanon_to_SKIConv
import DiagonaLean.SKIConv.SynthHardness
import DiagonaLean.SKIConv.Undecidable
import DiagonaLean.SKIConv.RE

import DiagonaLean.BetaConv.Basic
import DiagonaLean.BetaConv.Reductions.Halt_to_BetaConv
import DiagonaLean.BetaConv.Reductions.HaltCanon_to_BetaConv
import DiagonaLean.BetaConv.SynthHardness
import DiagonaLean.BetaConv.Undecidable
import DiagonaLean.BetaConv.RE

import DiagonaLean.Rice.Basic
import DiagonaLean.Rice.Reductions.Halt_to_Rice
import DiagonaLean.Rice.SynthHardness
import DiagonaLean.Rice.Undecidable

import DiagonaLean.Rabin.Basic
import DiagonaLean.Rabin.FixedGame
import DiagonaLean.Rabin.Strategies
import DiagonaLean.Rabin.Reductions.Halt_to_Rabin
import DiagonaLean.Rabin.Undecidable
import DiagonaLean.Rabin.SynthHardness
import DiagonaLean.Rabin.ComputableStrategy

import DiagonaLean.MatrixGame.Basic
import DiagonaLean.MatrixGame.Search
import DiagonaLean.MatrixGame.Attractor
import DiagonaLean.MatrixGame.Reductions.MatMort_to_MatrixGame
import DiagonaLean.MatrixGame.Undecidable
import DiagonaLean.MatrixGame.RE
import DiagonaLean.MatrixGame.SynthHardness

import DiagonaLean.CFGame.Basic
import DiagonaLean.CFGame.Simulation
import DiagonaLean.CFGame.Regular
import DiagonaLean.CFGame.Target
import DiagonaLean.CFGame.Rename
import DiagonaLean.CFGame.Codes
import DiagonaLean.CFGame.Reductions.ListHalt_to_CFGame
import DiagonaLean.CFGame.SynthHardness
import DiagonaLean.CFGame.Undecidable
import DiagonaLean.TeamGame.Basic
import DiagonaLean.TeamGame.Machine
import DiagonaLean.TeamGame.Construction
import DiagonaLean.TeamGame.Correctness
import DiagonaLean.TeamGame.Winning
import DiagonaLean.TeamGame.Coding
import DiagonaLean.TeamGame.Finite
import DiagonaLean.TeamGame.Reductions.Halt_to_TeamGame
import DiagonaLean.TeamGame.SynthHardness

import DiagonaLean.CM2.Basic
import DiagonaLean.CM2.Assembly
import DiagonaLean.CM2.Arithmetic
import DiagonaLean.CM2.Registers
import DiagonaLean.CM2.Link
import DiagonaLean.CM2.Simulation
import DiagonaLean.CM2.Assembler
import DiagonaLean.CM2.Reductions.ListHalt_to_CM2
import DiagonaLean.CM2.Undecidable
import DiagonaLean.CM2.RE
import DiagonaLean.CM2.SynthHardness

import DiagonaLean.Synthetic.Definitions
import DiagonaLean.Synthetic.ReductionChain
import DiagonaLean.Synthetic.HaltReduction
import DiagonaLean.Synthetic.Tactics.ReductionPath
import DiagonaLean.Synthetic.Tactics.UndecFrom
import DiagonaLean.Synthetic.Tactics.ReduceFromPCP
import DiagonaLean.Synthetic.ReductionCheck
import DiagonaLean.Synthetic.MetaprogramCheck
import DiagonaLean.Synthetic.AxiomCheck

import DiagonaLean.Foundations.Computability.Prim
import DiagonaLean.Foundations.Computability.StackProof
import DiagonaLean.Foundations.Computability.RegularExpression
import DiagonaLean.Foundations.Computability.PrimrecRec
import DiagonaLean.Foundations.Computability.PolyTree
import DiagonaLean.Foundations.Computability.TaggedCode
import DiagonaLean.Foundations.Computability.FinsetPrim
import DiagonaLean.Foundations.Computability.IntPrim
import DiagonaLean.Foundations.Computability.MatrixPrim
import DiagonaLean.Foundations.Computability.DerivePrimcodable
import DiagonaLean.Foundations.Computability.DerivePrimrec
import DiagonaLean.Foundations.Computability.ListConfig
import DiagonaLean.Foundations.Computability.TM0ToCslib
import DiagonaLean.Foundations.Computability.PartrecToCslib
import DiagonaLean.Foundations.Computability.RunAfterWrite
import DiagonaLean.Foundations.Computability.HaltSearch
import DiagonaLean.Foundations.Computability.Interpreter
import DiagonaLean.Foundations.Computability.Queue
import DiagonaLean.Foundations.Computability.Compiler
import DiagonaLean.Foundations.Computability.Computer
import DiagonaLean.Foundations.Computability.CodeSim
import DiagonaLean.Foundations.Computability.ProofRace
import DiagonaLean.Foundations.Computability.OutputSearch
import DiagonaLean.Foundations.Computability.MachineBridge
import DiagonaLean.Foundations.Computability.MachineComputes
import DiagonaLean.Foundations.Computability.ComputableReduction
import DiagonaLean.Foundations.Computability.HaltCanon
import DiagonaLean.Foundations.Computability.Simulation
import DiagonaLean.Foundations.Computability.HaltComplete
import DiagonaLean.Foundations.Computability.Undecidable
import DiagonaLean.Foundations.Computability.CanonRace
import DiagonaLean.Foundations.Computability.HaltResults
import DiagonaLean.Foundations.Computability.ReduceFrom
import DiagonaLean.Foundations.Computability.Upgrade
import DiagonaLean.Foundations.Computability.UndecTransfer
import DiagonaLean.Foundations.Computability.ListMachine
import DiagonaLean.Foundations.Computability.ListHalt
import DiagonaLean.Foundations.Computability.ListHaltRE
import DiagonaLean.Foundations.Computability.Reaches
import DiagonaLean.Foundations.Computability.CoHalt
import DiagonaLean.Foundations.Computability.Normalize.Table
import DiagonaLean.Foundations.Computability.Normalize.Conditions
import DiagonaLean.Foundations.Computability.Normalize.Normalize
import DiagonaLean.Foundations.Computability.Normalize.Cell
import DiagonaLean.Foundations.Computability.Normalize.Halting
import DiagonaLean.Foundations.Computability.Normalize.Input
import DiagonaLean.Foundations.Computability.Normalize.Invariant
import DiagonaLean.Foundations.Computability.Normalize.Machine
import DiagonaLean.Foundations.Computability.Normalize.Properties
import DiagonaLean.Foundations.Computability.Normalize.Sim
import DiagonaLean.Foundations.Computability.Normalize.Steps

import DiagonaLean.Foundations.Grammar.Code
import DiagonaLean.Foundations.Rewriting.SRS
import DiagonaLean.Foundations.Rewriting.Primcodable
import DiagonaLean.Foundations.Grammar.ToSRS
import DiagonaLean.Foundations.Grammar.Rewriting

import DiagonaLean.Foundations.Codes.Basic
import DiagonaLean.Foundations.Codes.Unary
import DiagonaLean.Foundations.Codes.Correspondence
import DiagonaLean.Foundations.Codes.Rewriting
import DiagonaLean.Foundations.Codes.Grammar
import DiagonaLean.Foundations.Codes.Functor
import DiagonaLean.Foundations.Codes.ComputableLift
import DiagonaLean.Foundations.Codes.Tactic

import DiagonaLean.Foundations.CombinatoryLogic.Code
import DiagonaLean.Foundations.CombinatoryLogic.Conv
import DiagonaLean.Foundations.CombinatoryLogic.ProofSearch
import DiagonaLean.Foundations.CombinatoryLogic.Race
import DiagonaLean.Foundations.CombinatoryLogic.Primcodable

import DiagonaLean.Foundations.LambdaCalculus.Code
import DiagonaLean.Foundations.LambdaCalculus.Conv
import DiagonaLean.Foundations.LambdaCalculus.ProofSearch
import DiagonaLean.Foundations.LambdaCalculus.Translation
import DiagonaLean.Foundations.LambdaCalculus.Race
import DiagonaLean.Foundations.LambdaCalculus.Primcodable

import DiagonaLean.KAComm.KleeneAlgebra.PreKleene
import DiagonaLean.KAComm.KleeneAlgebra.PreKleeneNotKleene
import DiagonaLean.KAComm.KleeneAlgebra.Free
import DiagonaLean.KAComm.KleeneAlgebra.FiniteLangCounterexample
import DiagonaLean.KAComm.KleeneAlgebra.FiniteLangExpansion
import DiagonaLean.KAComm.KleeneAlgebra.SetStar
import DiagonaLean.KAComm.KleeneAlgebra.Doubled
import DiagonaLean.KAComm.KleeneAlgebra.Representable
import DiagonaLean.KAComm.KleeneAlgebra.Automata
import DiagonaLean.KAComm.KleeneAlgebra.Expansion
import DiagonaLean.KAComm.KleeneAlgebra.BoundedOutput
import DiagonaLean.KAComm.KleeneAlgebra.SingleStep
import DiagonaLean.KAComm.KleeneAlgebra.Completeness
import DiagonaLean.KAComm.KleeneAlgebra.Copy
import DiagonaLean.KAComm.KleeneAlgebra.Syntax
import DiagonaLean.KAComm.KleeneAlgebra.Soundness
import DiagonaLean.KAComm.KleeneAlgebra.FreeKA
import DiagonaLean.KAComm.KleeneAlgebra.Inequality
import DiagonaLean.KAComm.KleeneAlgebra.Separation
import DiagonaLean.KAComm.KleeneAlgebra.ExprCode
import DiagonaLean.KAComm.KleeneAlgebra.RExpPrimcodable
import DiagonaLean.KAComm.KleeneAlgebra.ProofSearch
import DiagonaLean.KAComm.KleeneAlgebra.Instance
import DiagonaLean.KAComm.KleeneAlgebra.InstanceCode
import DiagonaLean.KAComm.KleeneAlgebra.BinarySubst
import DiagonaLean.KAComm.KleeneAlgebra.Race
import DiagonaLean.KAComm.KleeneAlgebra.BoolCode
import DiagonaLean.KAComm.KleeneAlgebra.CanonRace
import DiagonaLean.KAComm.KleeneAlgebra.Between

import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.Configurations
import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.Transition
import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.TraceCompleteness
import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.LanguageSoundness
import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.MachineTerms
import DiagonaLean.KAComm.KleeneAlgebra.MachineEncoding.Halting
import DiagonaLean.Degrees.Complete
import DiagonaLean.Degrees.Rewriting
import DiagonaLean.Degrees.Matrices
import DiagonaLean.Aliases.MachineLevel

/-! # DiagonaLean

The root module. It imports every module of the library, so that `lake build` builds all of it
and the checks of `scripts/checks.txt` see all of it. -/
