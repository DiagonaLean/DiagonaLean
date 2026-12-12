/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aalok Thakkar
-/
module

public import DiagonaLean.Foundations.Computability.Computer
public import DiagonaLean.Foundations.Computability.CoHalt
public import DiagonaLean.Machines.UTMHalt.UniversalTuringMachine.Translation

@[expose] public section

/-! # A weakly universal machine exists

Some machine is weakly universal (`exists_isWeaklyUniversal`). On a string `x`, the machine reads
a canonical machine off `x` (`parse x`) and an input (`instInput x`), and halts exactly when that
canonical machine halts on that input. The set of such strings is recursively enumerable, since
halting of canonical machines is (`haltCanon_rePred`), so one fixed machine halts exactly on it
(`exists_halts_iff_of_rePred`).

On an instance `encodePair (encodeBoolTM tm) w`, the parse ignores everything after the code of
`tm` (`parse_encodePair`), and `instInput` returns `w` (`instInput_encodePair`). Both are read off
the runs of `false` in `x` (`tokens`): the fourth token of a code is its number `n` of
transitions, and the code has `7 + max 1 (6 * n - 1)` tokens (`length_tokens_code`). On other
strings the machine does whatever this procedure gives, which `IsWeaklyUniversal` allows.

## Main statements

* `exists_halts_iff_of_rePred`: a machine that halts exactly on an r.e. set of strings.
* `exists_isWeaklyUniversal`: a weakly universal machine.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
-/

namespace DiagonaLean.Machines.UTMHalt.UniversalTuringMachine

open Cslib.Turing SingleTapeTM DiagonaLean.Machines.Halt DiagonaLean.Machines.Halt.Encoding
  DiagonaLean.Machines.Halt.Compositions DiagonaLean.Foundations.Computability

/-! ### Tokens of a concatenation -/

/-- The tokens of a string start with the first token. -/
theorem tokens_eq_cons (w : List Bool) :
    tokens w = (tokens w).headI :: (tokens w).tail := by
  cases w with
  | nil => rfl
  | cons b r => cases b <;> rfl

/-- Joining two strings with a `true` concatenates their tokens. -/
theorem tokens_append_true (a r : List Bool) :
    tokens (a ++ true :: r) = tokens a ++ tokens r := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    cases b with
    | true => simp only [List.cons_append, tokens_true, ih]
    | false =>
      simp only [List.cons_append, tokens_false, ih]
      rw [tokens_eq_cons a]
      simp

/-- The tokens of a string and their number add up to its length plus one. -/
theorem sum_add_length_tokens (w : List Bool) :
    (tokens w).sum + (tokens w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b r ih =>
    cases b with
    | true =>
      simp only [tokens_true, List.sum_cons, List.length_cons]
      omega
    | false =>
      rw [tokens_eq_cons r] at ih
      simp only [tokens_false, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-! ### Tokens of a code -/

/-- The transitions `ts` give `max 1 (6 * ts.length - 1)` tokens. -/
theorem length_tokens_encodeBoolTr (M : EncodableTM Bool) (ts : List (BoolTransData M)) :
    (tokens (encodeBoolTr M ts)).length = max 1 (6 * ts.length - 1) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil =>
      have : encodeBoolTr M [t] = flattenTransition (tupleOf M t) := rfl
      rw [this, tokens_flatten]
      simp [five]
    | cons t' ts =>
      have : encodeBoolTr M (t :: t' :: ts) =
          flattenTransition (tupleOf M t) ++ [true, true] ++ encodeBoolTr M (t' :: ts) := rfl
      rw [this, tokens_flatten_tt]
      simp only [List.length_append, List.length_cons] at ih ⊢
      simp only [five, List.length_cons, List.length_nil]
      omega

/-- The code of `M` has `7 + max 1 (6 * n - 1)` tokens, where `n` is its fourth token. -/
theorem length_tokens_code (M : EncodableTM Bool) :
    (tokens (encodeBoolTM M)).length = 7 + max 1 (6 * (tokens (encodeBoolTM M)).getD 3 0 - 1) := by
  rw [tokens_code]
  simp only [List.length_cons, List.getD_cons_succ, List.getD_cons_zero,
    length_tokens_encodeBoolTr]
  omega

/-- The table read off a code followed by `true` is the table read off the code. -/
theorem rowsC_code_append_true (M : EncodableTM Bool) (r : List Bool) :
    rowsC (encodeBoolTM M ++ true :: r) = rowsC (encodeBoolTM M) := by
  have hlen := length_tokens_code M
  have h3 : 3 < (tokens (encodeBoolTM M)).length := by omega
  unfold rowsC
  rw [tokens_append_true, List.getD_append _ _ _ _ h3]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hc : ∀ c < 5, 7 + (6 * i + c) < (tokens (encodeBoolTM M)).length := fun c hc => by
    omega
  simp only [rowTok, List.getD_append _ _ _ _ (hc 0 (by omega)),
    List.getD_append _ _ _ _ (hc 1 (by omega)), List.getD_append _ _ _ _ (hc 2 (by omega)),
    List.getD_append _ _ _ _ (hc 3 (by omega)), List.getD_append _ _ _ _ (hc 4 (by omega))]

/-- The canonical machine read off an instance is the one read off its machine code. -/
theorem parse_encodePair (M : EncodableTM Bool) (w : List Bool) :
    parse (encodePair (encodeBoolTM M) w) = parse (encodeBoolTM M) := by
  have he : encodePair (encodeBoolTM M) w = encodeBoolTM M ++ true :: true :: w := by
    simp [encodePair]
  have hr := rowsC_code_append_true M (true :: w)
  have hh : (tokens (encodeBoolTM M ++ true :: true :: w)).headI =
      (tokens (encodeBoolTM M)).headI := by
    rw [tokens_append_true, tokens_eq_cons (encodeBoolTM M)]
    rfl
  have hp : parseRow (encodeBoolTM M ++ true :: true :: w) = parseRow (encodeBoolTM M) := by
    funext n i
    simp only [parseRow, hr]
  apply Subtype.ext
  change parseRaw (encodePair (encodeBoolTM M) w) = parseRaw (encodeBoolTM M)
  rw [he]
  unfold parseRaw parseN
  rw [hr, hh, hp]

/-! ### The input of an instance -/

/-- The input read off a string: the string with its first `7 + max 1 (6 * n - 1) + 1` tokens
removed, where `n` is its fourth token. On an instance, this is the input
(`instInput_encodePair`). -/
def instInput (x : List Bool) : List Bool :=
  x.drop (x.length - (((tokens x).drop (8 + max 1 (6 * (tokens x).getD 3 0 - 1))).sum +
    ((tokens x).drop (8 + max 1 (6 * (tokens x).getD 3 0 - 1))).length - 1))

/-- `instInput` is primitive recursive. -/
theorem instInput_prim : Primrec instInput := by
  unfold instInput; fun_prop

/-- The input read off an instance is its input. -/
theorem instInput_encodePair (M : EncodableTM Bool) (w : List Bool) :
    instInput (encodePair (encodeBoolTM M) w) = w := by
  have he : encodePair (encodeBoolTM M) w = encodeBoolTM M ++ true :: true :: w := by
    simp [encodePair]
  have hlen := length_tokens_code M
  have ht : tokens (encodePair (encodeBoolTM M) w) =
      tokens (encodeBoolTM M) ++ 0 :: tokens w := by
    rw [he, tokens_append_true, tokens_true]
  have h3 : (tokens (encodePair (encodeBoolTM M) w)).getD 3 0 =
      (tokens (encodeBoolTM M)).getD 3 0 := by
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  have hd : (tokens (encodePair (encodeBoolTM M) w)).drop
      (8 + max 1 (6 * (tokens (encodePair (encodeBoolTM M) w)).getD 3 0 - 1)) = tokens w := by
    rw [h3, ht, show 8 + max 1 (6 * (tokens (encodeBoolTM M)).getD 3 0 - 1) =
      (tokens (encodeBoolTM M)).length + 1 by omega, List.drop_length_add_append]
    rfl
  have hw := sum_add_length_tokens w
  unfold instInput
  rw [hd, show (tokens w).sum + (tokens w).length - 1 = w.length by omega, he]
  have hl : (encodeBoolTM M ++ true :: true :: w).length - w.length =
      (encodeBoolTM M ++ [true, true]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  rw [hl, show encodeBoolTM M ++ true :: true :: w = encodeBoolTM M ++ [true, true] ++ w by simp,
    List.drop_left]

/-! ### The machine -/

/-- **A machine for an r.e. set of strings**: some machine halts on `x` exactly when `p x`. -/
theorem exists_halts_iff_of_rePred {p : List Bool → Prop} (hp : REPred p) :
    ∃ U : SingleTapeTM Bool, ∀ x, Halts U x ↔ p x := by
  obtain ⟨W, tape, ht, hW⟩ := exists_halts_tape_iff_of_rePred hp
  obtain ⟨R, hR⟩ := exists_computer tape ht.to_comp
  exact ⟨compComputer R W, fun x => (compComputer_halts_iff (hR x)).trans (hW x)⟩

/-- **A weakly universal machine exists.** -/
theorem exists_isWeaklyUniversal : ∃ U : SingleTapeTM Bool, IsWeaklyUniversal U := by
  have hre : REPred fun x => HaltCanon (parse x, instInput x) :=
    REPred.of_manyOneReducible ⟨fun x => (parse x, instInput x),
      (parse_prim.pair instInput_prim).to_comp, fun _ => Iff.rfl⟩ haltCanon_rePred
  obtain ⟨U, hU⟩ := exists_halts_iff_of_rePred hre
  refine ⟨U, fun tm w => ?_⟩
  rw [hU, HaltCanon, parse_encodePair, instInput_encodePair]
  exact halts_parse_code tm w

end DiagonaLean.Machines.UTMHalt.UniversalTuringMachine
