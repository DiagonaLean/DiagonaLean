/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Claude Opus
-/

import DiagonaLean.PCP.Reductions.MPCP_to_PCP
import DiagonaLean.AmbigCFG.Reductions.PCP_to_AmbigCFGCode
import DiagonaLean.EmpCFG.Reductions.PCP_to_EmpCFGCode
import DiagonaLean.MatMort.Reductions.PCP_to_MatMort
import DiagonaLean.MatrixGame.Reductions.MatMort_to_MatrixGame
import DiagonaLean.MatrixGame.Search

/-! # Evaluation of the reductions to PCP, AmbigCFG, EmpCFG, MatMort and MatrixGame

Run by `lake test`, or alone by `lake env lean test/EvalPCPTest.lean`. Each `#guard` runs the
compiled reduction function on a small instance and checks a property of its output.

* `mpcpToPcp`: a solution of an MPCP instance, mapped as in `mpcp_to_pcp_solution`, is a solution
  of the output; the output of a small instance is the one computed by hand; a no-instance has no
  solution of at most five tiles.
* `ambCode`: a PCP solution gives two leftmost derivations, one through `A` and one through `B`,
  of the same terminal word; the output of a small instance is the one computed by hand.
* `empCode`: a PCP solution gives one word derived in both grammar codes; the output of a small
  instance is the one computed by hand.
* `matImage`: a PCP solution, with its first tile marked as in `matmort_of_pcp`, gives a list of
  matrices of the output whose product is zero; the output of a small instance is the one
  computed by hand.
* `signGame`: Eve wins within three rounds on the image of a solvable PCP instance, and not
  within three rounds on the image of an unsolvable one (`winsWithin`).

`haltToPcp` is not evaluated here: on the smallest machine it produces 635 tiles, and evaluating
it takes minutes (`DiagonaLean/Synthetic/EvalExample.lean`).
-/

namespace DiagonaLean.Test.EvalPCP

open DiagonaLean.PCP DiagonaLean.PCP.Reduction DiagonaLean.Foundations.Grammar
  DiagonaLean.AmbigCFG.Reduction DiagonaLean.EmpCFG.Reduction DiagonaLean.MatMort.Reduction
  DiagonaLean.MatrixGame DiagonaLean.MatrixGame.Reduction

/-! ### Helpers -/

/-- `pick P s` is the stack of the tiles of `P` at the indices `s`, skipping indices out of
range. -/
def pick {α : Type} (P : Stack α) (s : List ℕ) : Stack α := s.filterMap fun i => P[i]?

/-- `seqsOfLength n k` lists every sequence of `k` indices below `n`. -/
def seqsOfLength (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (seqsOfLength n k).flatMap fun s => (List.range n).map (· :: s)

/-- `boundedSolvable P k` holds when some sequence of between one and `k` tiles of `P` has equal
top and bottom concatenations. -/
def boundedSolvable {α : Type} [DecidableEq α] (P : Stack α) (k : ℕ) : Bool :=
  (List.range k).any fun j =>
    (seqsOfLength P.length (j + 1)).any fun s => τ1 (pick P s) == τ2 (pick P s)

/-- `applyRule c w k` rewrites the leftmost nonterminal of `w` by the rule `k` of the code `c`,
and fails if `w` has no nonterminal or the rule has another left-hand side. -/
def applyRule {T : Type} [DecidableEq T] (c : CFGCode T) (w : List (T ⊕ ℕ)) (k : ℕ) :
    Option (List (T ⊕ ℕ)) :=
  match w.findIdx? Sum.isRight, c.2[k]? with
  | some i, some r =>
    if w[i]? = some (.inr r.1) then some (w.take i ++ r.2 ++ w.drop (i + 1)) else none
  | _, _ => none

/-- `deriveWord c ks` applies the rules `ks` of `c` in a leftmost derivation from the start
symbol, and returns the word if it consists of terminals only. -/
def deriveWord {T : Type} [DecidableEq T] (c : CFGCode T) (ks : List ℕ) : Option (List T) := do
  let w ← ks.foldlM (applyRule c) [.inr c.1]
  w.mapM Sum.getLeft?

/-- `chainRules rec base s` is the list of rules `rec i` for every index `i` of `s` but the last,
followed by `base` of the last index. -/
def chainRules (rec base : ℕ → ℕ) (s : List ℕ) : List ℕ :=
  s.dropLast.map rec ++ (s.getLast?.map base).toList

/-- `mortalWitness K s` is `S`, the matrices of the tiles of `K` at the indices `s` with the first
one marked, and `T`, as in `matmort_of_pcp`. -/
def mortalWitness (K : Stack S23) : List ℕ → List (Matrix (Fin 3) (Fin 3) ℤ)
  | [] => [S, T]
  | i :: is => S :: markedW (K.getD i ⟨[], []⟩, true) ::
      (is.map fun j => markedW (K.getD j ⟨[], []⟩, false)) ++ [T]

/-! ### Instances -/

/-- The PCP instance `(a, baa)`, `(ab, aa)`, `(bba, bb)` over `Bool`, with `a = true`; its
solution is the tiles `2, 1, 2, 0`. -/
def classicBool : Stack Bool :=
  [⟨[true], [false, true, true]⟩, ⟨[true, false], [true, true]⟩,
    ⟨[false, false, true], [false, false]⟩]

/-- The same PCP instance over Paterson's alphabet `S23`, with `a = 0`. -/
def classicS23 : Stack S23 :=
  [⟨[0], [1, 0, 0]⟩, ⟨[0, 1], [0, 0]⟩, ⟨[1, 1, 0], [1, 1]⟩]

/-- The solution of `classicBool` and `classicS23`, as indices of tiles. -/
def classicSolution : List ℕ := [2, 1, 2, 0]

/-! ### PCP -/

/-- The first card of an MPCP instance with solution `c, r`: top `1`, bottom `10`. -/
def mpcpStart : Tile Bool := ⟨[true], [true, false]⟩

/-- The other cards: an empty card, which the reduction drops, and `r` with top `0`. -/
def mpcpRest : Stack Bool := [⟨[], []⟩, ⟨[false], []⟩]

-- The MPCP solution `c, r` maps to the start tile, the tile of `r` and the end tile.
#guard τ1 (pick (mpcpToPcp mpcpStart mpcpRest) [0, 2, 3]) ==
    τ2 (pick (mpcpToPcp mpcpStart mpcpRest) [0, 2, 3]) &&
  (pick (mpcpToPcp mpcpStart mpcpRest) [0, 2, 3]).length == 3

-- The output computed by hand from `tileStart`, `tileReg` and `tileEnd`.
#guard mpcpToPcp mpcpStart mpcpRest ==
  [⟨[₹, ⋕, ↟true], [₹, ⋕, ↟true, ⋕, ↟false, ⋕]⟩, ⟨[⋕, ↟true], [↟true, ⋕, ↟false, ⋕]⟩,
    ⟨[⋕, ↟false], []⟩, tileEnd]

-- A no-instance: the first card has top `1` and bottom `0`.
#guard !boundedSolvable (mpcpToPcp ⟨[true], [false]⟩ [⟨[false], [true]⟩]) 5

-- The yes-instance above has a solution of at most three tiles.
#guard boundedSolvable (mpcpToPcp mpcpStart mpcpRest) 3

/-! ### AmbigCFG -/

-- The solution gives two different leftmost derivations of the same terminal word.
#guard
  (deriveWord (ambCode classicBool)
      (0 :: chainRules (2 + 4 * ·) (3 + 4 * ·) classicSolution)).isSome &&
  deriveWord (ambCode classicBool) (0 :: chainRules (2 + 4 * ·) (3 + 4 * ·) classicSolution) ==
    deriveWord (ambCode classicBool) (1 :: chainRules (4 + 4 * ·) (5 + 4 * ·) classicSolution)

-- Without the last tile the two words differ.
#guard
  deriveWord (ambCode classicBool) (0 :: chainRules (2 + 4 * ·) (3 + 4 * ·) [2, 1, 2]) !=
    deriveWord (ambCode classicBool) (1 :: chainRules (4 + 4 * ·) (5 + 4 * ·) [2, 1, 2])

-- The output on the no-instance `(1, 0)` computed by hand from `ambPres`.
#guard ambCode [⟨[true], [false]⟩] ==
  (0, [(0, [.inr 1]), (0, [.inr 2]),
    (1, [.inl (.inl true), .inr 1, .inl (.inr 0)]), (1, [.inl (.inl true), .inl (.inr 0)]),
    (2, [.inl (.inl false), .inr 2, .inl (.inr 0)]), (2, [.inl (.inl false), .inl (.inr 0)])])

/-! ### EmpCFG -/

-- The solution gives a terminal word derived in both grammar codes.
#guard
  (deriveWord (empCode classicBool).1 (chainRules (2 * ·) (2 * · + 1) classicSolution)).isSome &&
  deriveWord (empCode classicBool).1 (chainRules (2 * ·) (2 * · + 1) classicSolution) ==
    deriveWord (empCode classicBool).2 (chainRules (2 * ·) (2 * · + 1) classicSolution)

-- The output on the no-instance `(1, 0)` computed by hand from `genPres`.
#guard empCode [(⟨[true], [false]⟩ : Tile Bool)] ==
  ((0, [(0, [.inl (.inl true), .inr 0, .inl (.inr ⟨[true], [false]⟩)]),
      (0, [.inl (.inl true), .inl (.inr ⟨[true], [false]⟩)])]),
    (0, [(0, [.inl (.inl false), .inr 0, .inl (.inr ⟨[true], [false]⟩)]),
      (0, [.inl (.inl false), .inl (.inr ⟨[true], [false]⟩)])]))

/-! ### MatMort -/

-- The solution gives matrices of the output whose product is zero.
#guard (mortalWitness classicS23 classicSolution).all (· ∈ matImage classicS23) &&
  (mortalWitness classicS23 classicSolution).prod == 0

-- Without the last tile the product is not zero.
#guard (mortalWitness classicS23 [2, 1, 2]).prod != 0

-- The output on the no-instance `(2, 3)` computed by hand: `S`, `T`, and the tile matrices
-- for the bottom words `3` and `13`.
#guard matImage [⟨[0], [1]⟩] =
  {S, T, !![10, 0, 0; 0, 10, 0; 2, 3, 1], !![10, 0, 0; 0, 100, 0; 2, 13, 1]}

/-! ### MatrixGame -/

-- Eve wins within three rounds on the image of the solvable instance `(2, 2)`.
#guard winsWithin (signGame (matImage [⟨[0], [0]⟩])) 3 1

-- Eve does not win within three rounds on the image of the unsolvable instance `(2, 3)`.
#guard !winsWithin (signGame (matImage [⟨[0], [1]⟩])) 3 1

end DiagonaLean.Test.EvalPCP
