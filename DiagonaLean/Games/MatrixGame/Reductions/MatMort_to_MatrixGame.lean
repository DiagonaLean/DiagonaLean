/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar, Prathamesh TVH
-/
module

public import DiagonaLean.Games.MatrixGame.Strategies
public import DiagonaLean.Matrices.MatMort.Basic
public import DiagonaLean.Foundations.Computability.FinsetPrim
public import DiagonaLean.Foundations.Computability.IntPrim
public import DiagonaLean.Foundations.Computability.MatrixPrim
public import DiagonaLean.Synthetic.Definitions
public import DiagonaLean.Synthetic.Tactics.ReductionPath

@[expose] public section

/-! # Matrix mortality reduces to the matrix game

`signGame moves` gives Eve the matrices `moves` and Adam the two signs `1` and `-1`, which only
change the sign of the product. If a word over `moves` has product zero, Eve wins by playing its
letters in order. Conversely, a winning strategy of Eve beats the Adam who always plays `1`, and
her moves in that play form a word with product zero. So `signGame` many-one reduces matrix
mortality to the matrix game (`matMort_reducesto_matrixGame_spec`, `MatrixGame.synthFromMatMort`).

## References

* [M. S. Paterson, *Unsolvability in 3 × 3 Matrices*][Paterson1970]
-/

namespace DiagonaLean.Games.MatrixGame.Reduction

open DiagonaLean.Foundations DiagonaLean.Matrices DiagonaLean.Games.MatrixGame
  DiagonaLean.Synthetic.Definitions

/-- The instance where Eve plays `moves` and Adam plays `1` or `-1`. -/
def signGame (moves : Finset Mat) : Instance := (moves, {1, -1})

/-- `signGame` is computable. -/
@[fun_prop] theorem computable_signGame : Computable signGame :=
  Computable.id.pair (Computable.const _)

/-- Against the two signs, the product after `k` rounds is that of Eve's moves, up to sign. -/
private theorem prod_history_signGame {moves : Finset Mat} {σ τ : Games.Strategy Mat}
    (hτ : (matrixGame moves {1, -1}).Legal 1 τ) (k : ℕ) :
    let eve := ((List.range k).map fun i => σ (Games.history σ τ (2 * i))).prod
    (Games.history σ τ (2 * k)).prod = eve ∨ (Games.history σ τ (2 * k)).prod = -eve := by
  intro eve
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    have hs := (legal_one_iff (moves, {1, -1}) τ).1 hτ
      (Games.history σ τ (2 * k) ++ [σ (Games.history σ τ (2 * k))]) (by simp [parity_simps])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [eve, Games.history_two_mul_succ, List.range_succ, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rcases ih with e | e <;> rcases hs with f | f <;> simp [e, f]

/-- A zero word over `moves` gives Eve a winning strategy: she plays its letters in order. -/
private theorem decisionProblem_signGame_of_word {moves : Finset Mat} {w : List Mat}
    (hw : ∀ a ∈ w, a ∈ moves) (hz : w.prod = 0) : DecisionProblem (signGame moves) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, a ∈ w :=
    List.exists_mem_of_ne_nil w fun h => by simp [h] at hz
  let σ : Games.Strategy Mat := fun h => w.getD (h.length / 2) a₀
  rw [decisionProblem_iff_exists_strategy]
  refine ⟨σ, (legal_zero_iff _ _).2 fun h _ => ?_, fun τ hτ => ⟨2 * w.length, ?_⟩⟩
  · refine hw _ ?_
    by_cases hlt : h.length / 2 < w.length
    · simp [σ, List.getD_eq_getElem?_getD, hlt]
    · simpa [σ, List.getD_eq_getElem?_getD, Nat.not_lt.1 hlt] using ha₀
  have hword : ((List.range w.length).map fun i => σ (Games.history σ τ (2 * i))) = w :=
    List.ext_getElem (by simp) fun i _ hi => by simp [σ, List.getD_eq_getElem?_getD, hi]
  have := prod_history_signGame (σ := σ) hτ w.length
  simp only [hword, hz, neg_zero, or_self] at this
  rw [one_mul, this]

/-- A winning strategy of Eve gives a zero word over `moves`: her moves against the Adam who always
plays `1`. -/
private theorem exists_word_of_decisionProblem_signGame {moves : Finset Mat}
    (h : DecisionProblem (signGame moves)) : MatMort.DecisionProblem moves := by
  obtain ⟨σ, hσ, hwin⟩ := (decisionProblem_iff_exists_strategy _).1 h
  have hτ : (matrixGame moves {1, -1}).Legal 1 fun _ => 1 :=
    (legal_one_iff (moves, {1, -1}) _).2 fun _ _ => by simp
  obtain ⟨n, hn⟩ := hwin _ hτ
  have h2n : (Games.history σ (fun _ => 1) (2 * n)).prod = 0 := by
    obtain ⟨l, hl⟩ := Games.history_prefix σ (fun _ => 1) (show n ≤ 2 * n by omega)
    rw [one_mul] at hn
    rw [← hl, List.prod_append, hn, zero_mul]
  refine ⟨(List.range n).map fun i => σ (Games.history σ (fun _ => 1) (2 * i)), fun a ha => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    exact (legal_zero_iff _ _).1 hσ _ (by simp)
  · rcases prod_history_signGame (σ := σ) hτ n with e | e <;> rw [h2n] at e
    · exact e.symm
    · exact neg_eq_zero.1 e.symm

/-- A finite set of matrices is mortal iff Eve wins `signGame` with it. -/
theorem matMort_reducesto_matrixGame_spec :
    MatMort.DecisionProblem ⪯_s[signGame] DecisionProblem := fun _ =>
  ⟨fun ⟨_, hw, hz⟩ => decisionProblem_signGame_of_word hw hz,
    exists_word_of_decisionProblem_signGame⟩

/-- **With Adam's moves fixed to `1` and `-1`, the matrix game is matrix mortality**: the move
sets with which Eve wins are exactly the mortal sets. -/
theorem _root_.DiagonaLean.Games.MatrixGame.setOf_signGame_eq_mortal :
    {eve : Finset Mat | DecisionProblem (eve, {1, -1})} =
      {M : Finset Mat | MatMort.DecisionProblem M} :=
  Set.ext fun M => (matMort_reducesto_matrixGame_spec M).symm

/-- The matrix game is displayed as "Matrix-game winner". -/
instance : Synthetic.ReductionChain.ProblemName DecisionProblem :=
  ⟨"Matrix-game winner"⟩

/-- **The reduction.** Matrix mortality many-one reduces to the matrix game through `signGame`. -/
@[undecReduction] def _root_.DiagonaLean.Games.MatrixGame.synthFromMatMort :
    MatMort.DecisionProblem ⪯_s DecisionProblem :=
  ⟨signGame, matMort_reducesto_matrixGame_spec⟩

end DiagonaLean.Games.MatrixGame.Reduction
