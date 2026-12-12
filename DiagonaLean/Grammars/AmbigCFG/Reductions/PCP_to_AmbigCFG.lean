/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Akhilesh Balaji
-/
module

public import DiagonaLean.Correspondence.PCP.Basic
public import DiagonaLean.Grammars.AmbigCFG.Basic
public import DiagonaLean.Synthetic.Tactics.ReduceFromPCP

@[expose] public section

/-! # PCP ⪯_s AmbigCFG

Reduction from PCP to CFG ambiguity. Given a PCP instance `P`, the grammar `P.toGrammar` is
ambiguous iff `P` has a solution. The main result is `pcp_iff_ambigcfg`.

## References

* [J. E. Hopcroft, R. Motwani, J. D. Ullman,
  *Introduction to Automata Theory, Languages, and Computation*][HopcroftMotwaniUllman2006]
  Theorem 9.20.
-/

variable {α : Type} [DecidableEq α]

namespace DiagonaLean.Correspondence.PCP

/-- The terminal alphabet for a PCP instance `P`: original symbols `α` together with one index token
  `aᵢ` per tile. -/
abbrev PCPAlpha (P : Stack α) : Type := Sum α (Fin P.length)

/-- Nonterminals of the combined PCP grammar. `S` is the fresh start symbol; `A` generates top-
  word encodings; `B` generates bottom-word encodings. -/
inductive PCPNonterm
  /-- The fresh start symbol. -/
  | S
  /-- The nonterminal generating the top words. -/
  | A
  /-- The nonterminal generating the bottom words. -/
  | B
  deriving DecidableEq, Repr

open PCPNonterm in
/-- `PCPNonterm` is finite, with elements `S`, `A` and `B`. -/
instance : Fintype PCPNonterm where
  elems := {S, A, B}
  complete x := by cases x <;> simp

/-- `PCPNonterm` is nonempty. -/
instance : Nonempty PCPNonterm := ⟨.S⟩

/-- Inject a word over `α` into terminal symbols of `PCPAlpha P`. -/
def liftWord {P : Stack α} (w : List α) : List (Symbol (PCPAlpha P) PCPNonterm) :=
  w.map (Symbol.terminal ∘ Sum.inl)

/-- The index terminal `aᵢ` for tile `i`. -/
abbrev idxSym {P : Stack α} (i : Fin P.length) : Symbol (PCPAlpha P) PCPNonterm :=
  Symbol.terminal (Sum.inr i)

/-- Recursive production `v → w · v · aᵢ`. -/
def recProd (v : PCPNonterm) {P : Stack α} (i : Fin P.length) (w : List α) :
    ContextFreeRule (PCPAlpha P) PCPNonterm where
  input  := v
  output := liftWord w ++ [Symbol.nonterminal v, idxSym i]

/-- Base production `v → w · aᵢ`. -/
def baseProd (v : PCPNonterm) {P : Stack α} (i : Fin P.length) (w : List α) :
    ContextFreeRule (PCPAlpha P) PCPNonterm where
  input  := v
  output := liftWord w ++ [idxSym i]

/-- For each tile `i`: `A → top(i) · A · aᵢ` and `A → top(i) · aᵢ`. -/
def rulesA (P : Stack α) : Finset (ContextFreeRule (PCPAlpha P) PCPNonterm) :=
  Finset.univ.biUnion fun i : Fin P.length =>
    {recProd PCPNonterm.A i P[i].top, baseProd PCPNonterm.A i P[i].top}

/-- For each tile `i`: `B → bot(i) · B · aᵢ` and `B → bot(i) · aᵢ`. -/
def rulesB (P : Stack α) : Finset (ContextFreeRule (PCPAlpha P) PCPNonterm) :=
  Finset.univ.biUnion fun i : Fin P.length =>
    {recProd PCPNonterm.B i P[i].bot, baseProd PCPNonterm.B i P[i].bot}

/-- Start productions: `S → A` and `S → B`. -/
def rulesS (P : Stack α) : Finset (ContextFreeRule (PCPAlpha P) PCPNonterm) :=
  { ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.A]⟩,
    ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.B]⟩ }

/-- The grammar `G(P)` for a PCP instance `P`.

`LA` consists of strings of the form `τ₁(A) ++ aᵢₘ … aᵢ₁`
and `LB` of strings of the form `τ₂(A) ++ aᵢₘ … aᵢ₁`
for a common reversed index sequence. A string lies in `LA ∩ LB`
iff the tiles `i₁, …, iₘ` form a PCP solution.
Such a string has two parse trees from `S` (one via `A`, one via `B`), so
`AmbigCFG.DecisionProblem G(P) ↔ PCP.DecisionProblem P` (`pcp_iff_ambigcfg`). -/
def Stack.toGrammar (P : Stack α) : ContextFreeGrammar (PCPAlpha P) where
  NT      := PCPNonterm
  initial := PCPNonterm.S
  rules   := rulesS P ∪ rulesA P ∪ rulesB P

end DiagonaLean.Correspondence.PCP

namespace DiagonaLean.Grammars.AmbigCFG.Reduction
open DiagonaLean.Correspondence DiagonaLean.Correspondence.PCP DiagonaLean.Grammars.AmbigCFG

variable {P : Stack α}

/-- The word encoded by a (possibly empty) index list `is` in the top grammar:
`encodeA [i₁, i₂, …, iₘ] = w_{i₁} w_{i₂} … w_{iₘ} aᵢₘ … aᵢ₂ aᵢ₁`,
i.e. top-words in forward order, index tokens in reverse order. -/
def encodeA (is : List (Fin P.length)) : List (PCPAlpha P) :=
  (τ1 (is.map (P[·]))).map Sum.inl ++ is.reverse.map Sum.inr

/-- Same encoding for the bottom grammar:
`encodeB [i₁, i₂, …, iₘ] = x_{i₁} x_{i₂} … x_{iₘ} aᵢₘ … aᵢ₂ aᵢ₁`. -/
def encodeB (is : List (Fin P.length)) : List (PCPAlpha P) :=
  (τ2 (is.map (P[·]))).map Sum.inl ++ is.reverse.map Sum.inr

omit [DecidableEq α] in
/-- `encodeA` of the empty index list is empty. -/
@[simp]
theorem encodeA_nil (P : Stack α) : encodeA ([] : List (Fin P.length)) = [] := by simp [encodeA]

omit [DecidableEq α] in
/-- `encodeB` of the empty index list is empty. -/
@[simp]
theorem encodeB_nil (P : Stack α) : encodeB ([] : List (Fin P.length)) = [] := by simp [encodeB]

omit [DecidableEq α] in
/-- `encodeA (i :: is) = wᵢ · encodeA is · aᵢ`, mirroring the recursive production `A → wᵢ A aᵢ`. -/
theorem encodeA_cons (i : Fin P.length) (is : List (Fin P.length)) :
    encodeA (i :: is) = P[i].top.map Sum.inl ++ encodeA is ++ [Sum.inr i] := by
  simp [encodeA, List.map_append, List.reverse_cons, List.append_assoc]

omit [DecidableEq α] in
/-- `encodeB (i :: is) = xᵢ · encodeB is · aᵢ`, mirroring the recursive production `B → xᵢ B aᵢ`. -/
theorem encodeB_cons (i : Fin P.length) (is : List (Fin P.length)) :
    encodeB (i :: is) = P[i].bot.map Sum.inl ++ encodeB is ++ [Sum.inr i] := by
  simp [encodeB, List.map_append, List.reverse_cons, List.append_assoc]

omit [DecidableEq α] in
/-- `encodeA [i] = wᵢ · aᵢ`, the singleton case of `encodeA_cons`. -/
theorem encodeA_singleton (i : Fin P.length) :
    encodeA [i] = P[i].top.map Sum.inl ++ [Sum.inr i] := by
  simp [encodeA_cons]

omit [DecidableEq α] in
/-- `encodeB [i] = xᵢ · aᵢ`, the singleton case of `encodeB_cons`. -/
theorem encodeB_singleton (i : Fin P.length) :
    encodeB [i] = P[i].bot.map Sum.inl ++ [Sum.inr i] := by
  simp [encodeB_cons]

omit [DecidableEq α] in
/-- `encodeA is = encodeB is` iff `τ1` and `τ2` agree on the chosen sub-stack. -/
theorem encodeA_eq_encodeB_iff {P : Stack α} {is : List (Fin P.length)} :
    encodeA is = encodeB is ↔
    τ1 (is.map (P[·])) = τ2 (is.map (P[·])) := by
  simp only [encodeA, encodeB, List.append_left_inj]
  apply Function.Injective.eq_iff ?_
  apply Function.Injective.list_map ?_
  exact Sum.inl_injective

/-- Extract the index sequence from an encoded word: keep the right-injections
(index tokens) and reverse. -/
def idxOf (w : List (PCPAlpha P)) : List (Fin P.length) :=
  (w.filterMap Sum.getRight?).reverse

omit [DecidableEq α] in
/-- `idxOf` is a left inverse of `encodeA`. -/
theorem idxOf_encodeA (is : List (Fin P.length)) : idxOf (encodeA is) = is := by
  simp only [idxOf, encodeA, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Sum.getRight?_inl, Sum.getRight?_inr, List.filterMap_none, List.filterMap_some,
    List.map_reverse, List.filterMap_reverse, List.nil_append, List.reverse_reverse]

omit [DecidableEq α] in
/-- `idxOf` is a left inverse of `encodeB`. -/
theorem idxOf_encodeB (is : List (Fin P.length)) : idxOf (encodeB is) = is := by
  simp only [idxOf, encodeB, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Sum.getRight?_inl, Sum.getRight?_inr, List.filterMap_none, List.filterMap_some,
    List.map_reverse, List.filterMap_reverse, List.nil_append, List.reverse_reverse]

omit [DecidableEq α] in
/-- `encodeA` is injective. -/
theorem encodeA_injective : Function.Injective (encodeA (P := P)) := by
  intro is js h
  have := congrArg (idxOf (P := P)) h
  rwa [idxOf_encodeA, idxOf_encodeA] at this

omit [DecidableEq α] in
/-- If a top-encoding equals a bot-encoding, the index lists coincide and
the chosen sub-stack is a PCP solution. -/
theorem encodeA_eq_encodeB_cross {is js : List (Fin P.length)}
    (h : encodeA is = encodeB js) :
    is = js ∧ τ1 (is.map (P[·])) = τ2 (is.map (P[·])) := by
  have hij : is = js := by
    have := congrArg (idxOf (P := P)) h
    rwa [idxOf_encodeA, idxOf_encodeB] at this
  subst hij
  exact ⟨rfl, encodeA_eq_encodeB_iff.1 h⟩

/-- `baseProd PCPNonterm.A i P[i].top` belongs to `(Stack.toGrammar P).rules`. -/
theorem baseA_mem (i : Fin P.length) :
    baseProd PCPNonterm.A i P[i].top ∈ (Stack.toGrammar P).rules := by
  simp only [Stack.toGrammar]
  apply Finset.mem_union.mpr; left
  apply Finset.mem_union.mpr; right
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩

/-- `recProd PCPNonterm.A i P[i].top` belongs to `(Stack.toGrammar P).rules`. -/
theorem recA_mem (i : Fin P.length) :
    recProd PCPNonterm.A i P[i].top ∈ (Stack.toGrammar P).rules := by
  simp only [Stack.toGrammar]
  apply Finset.mem_union.mpr; left
  apply Finset.mem_union.mpr; right
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩

/-- `baseProd PCPNonterm.B i P[i].bot` belongs to `(Stack.toGrammar P).rules`. -/
theorem baseB_mem (i : Fin P.length) :
    baseProd PCPNonterm.B i P[i].bot ∈ (Stack.toGrammar P).rules := by
  simp only [Stack.toGrammar]
  apply Finset.mem_union.mpr; right
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩

/-- `recProd PCPNonterm.B i P[i].bot` belongs to `(Stack.toGrammar P).rules`. -/
theorem recB_mem (i : Fin P.length) :
    recProd PCPNonterm.B i P[i].bot ∈ (Stack.toGrammar P).rules := by
  simp only [Stack.toGrammar]
  apply Finset.mem_union.mpr; right
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩

/-- `S → A` belongs to `(Stack.toGrammar P).rules`. -/
theorem SA_mem :
    (⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.A]⟩ :
      ContextFreeRule (PCPAlpha P) PCPNonterm) ∈ (Stack.toGrammar P).rules := by
  simp only [Stack.toGrammar]
  apply Finset.mem_union.mpr; left
  apply Finset.mem_union.mpr; left
  simp [rulesS]

/-- `S → B` belongs to `(Stack.toGrammar P).rules`. -/
theorem SB_mem :
    (⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.B]⟩ :
      ContextFreeRule (PCPAlpha P) PCPNonterm) ∈ (Stack.toGrammar P).rules := by
  simp only [Stack.toGrammar]
  apply Finset.mem_union.mpr; left
  apply Finset.mem_union.mpr; left
  simp [rulesS]

/-- Every rule of the combined grammar is one of: `S → A`, `S → B`,
`recProd A i`, `baseProd A i`, `recProd B i`, or `baseProd B i`. -/
theorem rule_shape {r : ContextFreeRule (PCPAlpha P) PCPNonterm}
    (hr : r ∈ (Stack.toGrammar P).rules) :
    r = ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.A]⟩ ∨
    r = ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.B]⟩ ∨
    (∃ i, r = recProd PCPNonterm.A i P[i].top) ∨
    (∃ i, r = baseProd PCPNonterm.A i P[i].top) ∨
    (∃ i, r = recProd PCPNonterm.B i P[i].bot) ∨
    (∃ i, r = baseProd PCPNonterm.B i P[i].bot) := by
  have hr' : r ∈ rulesS P ∪ rulesA P ∪ rulesB P := hr
  simp only [rulesS, rulesA, rulesB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_univ, true_and, exists_or, or_assoc] at hr'
  exact hr'

/-- The all-terminal forest for a base production `v → w · aᵢ`. -/
def liftForestBase (i : Fin P.length) (w : List α) :
    Forest (Stack.toGrammar P) (liftWord w ++ [idxSym i]) :=
  match w with
  | [] => .consT (Sum.inr i) .nil
  | a :: rest => .consT (Sum.inl a) (liftForestBase i rest)

/-- The forest for a recursive production `v → w · v · aᵢ`, given a subtree at `v`. -/
def liftForestRec (v : PCPNonterm) (i : Fin P.length) (w : List α)
    (child : ParseTree (Stack.toGrammar P) v) :
    Forest (Stack.toGrammar P) (liftWord w ++ [Symbol.nonterminal v, idxSym i]) :=
  match w with
  | [] => .consN child (.consT (Sum.inr i) .nil)
  | a :: rest => .consT (Sum.inl a) (liftForestRec v i rest child)

/-- The yield of `liftForestBase i w` is `w.map Sum.inl ++ [Sum.inr i]`. -/
theorem liftForestBase_yield (i : Fin P.length) (w : List α) :
    (liftForestBase (P := P) i w).yield = w.map Sum.inl ++ [Sum.inr i] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (List.cons (Sum.inl a)) ih

/-- The yield of `liftForestRec v i w child` is `w.map Sum.inl ++ child.yield ++ [Sum.inr i]`. -/
theorem liftForestRec_yield (v : PCPNonterm) (i : Fin P.length) (w : List α)
    (child : ParseTree (Stack.toGrammar P) v) :
    (liftForestRec v i w child).yield = w.map Sum.inl ++ (child.yield ++ [Sum.inr i]) := by
  induction w with
  | nil => simp only [liftForestRec, Forest.yield, List.map_nil, List.nil_append]
  | cons a w ih => exact congrArg (List.cons (Sum.inl a)) ih

/-- Canonical parse tree rooted at `A` for a nonempty index list. -/
def buildA : (is : List (Fin P.length)) → is ≠ [] → ParseTree (Stack.toGrammar P) PCPNonterm.A
  | [i], _ =>
      @.node _ (Stack.toGrammar P) (baseProd PCPNonterm.A i P[i].top) (baseA_mem i)
        (liftForestBase i P[i].top)
  | i :: j :: rest, _ =>
      @.node _ (Stack.toGrammar P) (recProd PCPNonterm.A i P[i].top) (recA_mem i)
        (liftForestRec PCPNonterm.A i P[i].top (buildA (j :: rest) (by simp)))

/-- Canonical parse tree rooted at `B` for a nonempty index list. -/
def buildB : (is : List (Fin P.length)) → is ≠ [] → ParseTree (Stack.toGrammar P) PCPNonterm.B
  | [i], _ =>
      @.node _ (Stack.toGrammar P) (baseProd PCPNonterm.B i P[i].bot) (baseB_mem i)
        (liftForestBase i P[i].bot)
  | i :: j :: rest, _ =>
      @.node _ (Stack.toGrammar P) (recProd PCPNonterm.B i P[i].bot) (recB_mem i)
        (liftForestRec PCPNonterm.B i P[i].bot (buildB (j :: rest) (by simp)))

/-- The yield of `buildA is h` is `encodeA is`, by recursion on `is` as in `buildA`. -/
theorem buildA_yield : ∀ (is : List (Fin P.length)) (h : is ≠ []),
    (buildA is h).yield = encodeA is
  | [i], _ => by
    change (liftForestBase (P := P) i P[i].top).yield = _
    rw [liftForestBase_yield, encodeA_singleton]
  | i :: j :: rest, _ => by
    change (liftForestRec PCPNonterm.A i P[i].top (buildA (j :: rest) (by simp))).yield = _
    rw [liftForestRec_yield, buildA_yield (j :: rest) (by simp), encodeA_cons i (j :: rest),
      List.append_assoc]

/-- The yield of `buildB is h` is `encodeB is`, by recursion on `is` as in `buildB`. -/
theorem buildB_yield : ∀ (is : List (Fin P.length)) (h : is ≠ []),
    (buildB is h).yield = encodeB is
  | [i], _ => by
    change (liftForestBase (P := P) i P[i].bot).yield = _
    rw [liftForestBase_yield, encodeB_singleton]
  | i :: j :: rest, _ => by
    change (liftForestRec PCPNonterm.B i P[i].bot (buildB (j :: rest) (by simp))).yield = _
    rw [liftForestRec_yield, buildB_yield (j :: rest) (by simp), encodeB_cons i (j :: rest),
      List.append_assoc]

/-- The unique forest over an empty symbol list is `.nil`. -/
theorem forest_nil_inv (f : Forest (Stack.toGrammar P) []) :
    f = .nil := by
  cases f; rfl

/-- Any forest headed by a terminal `t` is `.consT t rest` for some `rest`. -/
theorem forest_consT_inv {t : PCPAlpha P}
    {ss : List (Symbol (PCPAlpha P) PCPNonterm)}
    (f : Forest (Stack.toGrammar P) (Symbol.terminal t :: ss)) :
    ∃ rest, f = .consT t rest := by
  cases f with
  | consT t rest => exact ⟨rest, rfl⟩

/-- Any forest headed by a nonterminal `n` is `.consN child rest` for some `child` and `rest`. -/
theorem forest_consN_inv {n : PCPNonterm}
    {ss : List (Symbol (PCPAlpha P) PCPNonterm)}
    (f : Forest (Stack.toGrammar P) (Symbol.nonterminal n :: ss)) :
    ∃ (child : ParseTree (Stack.toGrammar P) n), ∃ rest, f = .consN child rest := by
  cases f with
  | consN child rest => exact ⟨child, rest, rfl⟩

/-- Any forest matching the shape of a base production is `liftForestBase i w`. -/
theorem forest_base_eq (i : Fin P.length) (w : List α)
    (f : Forest (Stack.toGrammar P) (liftWord w ++ [idxSym i])) :
    f = liftForestBase i w := by
  induction w with
  | nil =>
    obtain ⟨rest, rfl⟩ := forest_consT_inv f
    rw [forest_nil_inv rest]
    rfl
  | cons a w ih =>
    obtain ⟨rest, rfl⟩ := forest_consT_inv f
    rw [ih rest]
    rfl

/-- Any forest matching the shape of a recursive production is `liftForestRec v i w child`
for some subtree `child`. -/
theorem forest_rec_eq (v : PCPNonterm) (i : Fin P.length) (w : List α)
    (f : Forest (Stack.toGrammar P) (liftWord w ++ [Symbol.nonterminal v, idxSym i])) :
    ∃ child, f = liftForestRec v i w child := by
  induction w with
  | nil =>
    obtain ⟨child, rest, rfl⟩ := forest_consN_inv f
    obtain ⟨rest, rfl⟩ := forest_consT_inv rest
    rw [forest_nil_inv rest]
    exact ⟨child, rfl⟩
  | cons a w ih =>
    obtain ⟨rest, rfl⟩ := forest_consT_inv f
    obtain ⟨child, rfl⟩ := ih rest
    exact ⟨child, rfl⟩

/-- A parse tree rooted at `A` uses, at its root, either the base or the recursive
production of some tile `i`. -/
theorem ptA_inv {n : PCPNonterm} (t : ParseTree (Stack.toGrammar P) n)
    (hn : n = PCPNonterm.A) :
    (∃ i, HEq t (@ParseTree.node _ (Stack.toGrammar P)
      (baseProd PCPNonterm.A i P[i].top)
        (baseA_mem i) (liftForestBase i P[i].top))) ∨
    (∃ i, ∃ child : ParseTree (Stack.toGrammar P) PCPNonterm.A,
        HEq t (@ParseTree.node _ (Stack.toGrammar P)
          (recProd PCPNonterm.A i P[i].top)
            (recA_mem i) (liftForestRec PCPNonterm.A i P[i].top child))) := by
  obtain ⟨r, hr, c⟩ := t
  rcases rule_shape hr with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hn
  · cases hn
  · obtain ⟨child, rfl⟩ := forest_rec_eq PCPNonterm.A i P[i].top c
    exact Or.inr ⟨i, child, HEq.rfl⟩
  · rw [forest_base_eq i P[i].top c]
    exact Or.inl ⟨i, HEq.rfl⟩
  · cases hn
  · cases hn

/-- A parse tree rooted at `B` uses, at its root, either the base or the recursive
production of some tile `i`. -/
theorem ptB_inv {n : PCPNonterm} (t : ParseTree (Stack.toGrammar P) n)
    (hn : n = PCPNonterm.B) :
    (∃ i, HEq t (@ParseTree.node _ (Stack.toGrammar P)
      (baseProd PCPNonterm.B i P[i].bot)
        (baseB_mem i) (liftForestBase i P[i].bot))) ∨
    (∃ i, ∃ child : ParseTree (Stack.toGrammar P) PCPNonterm.B,
        HEq t (@ParseTree.node _ (Stack.toGrammar P)
          (recProd PCPNonterm.B i P[i].bot)
            (recB_mem i) (liftForestRec PCPNonterm.B i P[i].bot child))) := by
  obtain ⟨r, hr, c⟩ := t
  rcases rule_shape hr with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hn
  · cases hn
  · cases hn
  · cases hn
  · obtain ⟨child, rfl⟩ := forest_rec_eq PCPNonterm.B i P[i].bot c
    exact Or.inr ⟨i, child, HEq.rfl⟩
  · rw [forest_base_eq i P[i].bot c]
    exact Or.inl ⟨i, HEq.rfl⟩

/-- A parse tree rooted at `S` uses `S → A` or `S → B` at its root. -/
theorem ptS_inv {n : PCPNonterm} (t : ParseTree (Stack.toGrammar P) n)
    (hn : n = PCPNonterm.S) :
    (∃ child : ParseTree (Stack.toGrammar P) PCPNonterm.A,
        HEq t (@ParseTree.node _ (Stack.toGrammar P)
          ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.A]⟩ SA_mem
          (.consN child .nil))) ∨
    (∃ child : ParseTree (Stack.toGrammar P) PCPNonterm.B,
        HEq t (@ParseTree.node _ (Stack.toGrammar P)
          ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.B]⟩ SB_mem
          (.consN child .nil))) := by
  obtain ⟨r, hr, c⟩ := t
  rcases rule_shape hr with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨child, rest, rfl⟩ := forest_consN_inv c
    rw [forest_nil_inv rest]
    exact Or.inl ⟨child, HEq.rfl⟩
  · obtain ⟨child, rest, rfl⟩ := forest_consN_inv c
    rw [forest_nil_inv rest]
    exact Or.inr ⟨child, HEq.rfl⟩
  all_goals cases hn

/-- Every `A`-rooted parse tree is `buildA is h` for some nonempty index list `is`. -/
theorem ptA_char {n : PCPNonterm} (t : ParseTree (Stack.toGrammar P) n)
    (hn : n = PCPNonterm.A) :
    ∃ (is : List (Fin P.length)) (h : is ≠ []), HEq t (buildA is h) := by
  subst hn
  obtain ⟨m, hm⟩ : ∃ m, t.yield.length = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    rcases ptA_inv t rfl with ⟨i, hi⟩ | ⟨i, child, hi⟩
    · exact ⟨[i], List.cons_ne_nil i [], hi⟩
    obtain rfl := eq_of_heq hi
    have hlen : (liftForestRec PCPNonterm.A i P[i].top child).yield.length = m := hm
    rw [liftForestRec_yield, List.length_append, List.length_append, List.length_singleton] at hlen
    obtain ⟨_ | ⟨j, is⟩, his, hc⟩ := ih child.yield.length (by omega) child rfl
    · exact absurd rfl his
    obtain rfl := eq_of_heq hc
    exact ⟨i :: j :: is, List.cons_ne_nil i _, HEq.rfl⟩

/-- Every `B`-rooted parse tree is `buildB is h` for some nonempty index list `is`. -/
theorem ptB_char {n : PCPNonterm} (t : ParseTree (Stack.toGrammar P) n)
    (hn : n = PCPNonterm.B) :
    ∃ (is : List (Fin P.length)) (h : is ≠ []), HEq t (buildB is h) := by
  subst hn
  obtain ⟨m, hm⟩ : ∃ m, t.yield.length = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    rcases ptB_inv t rfl with ⟨i, hi⟩ | ⟨i, child, hi⟩
    · exact ⟨[i], List.cons_ne_nil i [], hi⟩
    obtain rfl := eq_of_heq hi
    have hlen : (liftForestRec PCPNonterm.B i P[i].bot child).yield.length = m := hm
    rw [liftForestRec_yield, List.length_append, List.length_append, List.length_singleton] at hlen
    obtain ⟨_ | ⟨j, is⟩, his, hc⟩ := ih child.yield.length (by omega) child rfl
    · exact absurd rfl his
    obtain rfl := eq_of_heq hc
    exact ⟨i :: j :: is, List.cons_ne_nil i _, HEq.rfl⟩

/-- `A`-rooted trees with equal yields are equal: the `A`-grammar is unambiguous. -/
theorem ptA_yield_inj (t₁ t₂ : ParseTree (Stack.toGrammar P) PCPNonterm.A)
    (hy : t₁.yield = t₂.yield) : t₁ = t₂ := by
  obtain ⟨is₁, h₁, he₁⟩ := ptA_char t₁ rfl
  obtain ⟨is₂, h₂, he₂⟩ := ptA_char t₂ rfl
  have e₁ := eq_of_heq he₁; have e₂ := eq_of_heq he₂
  rw [e₁, e₂] at hy ⊢
  rw [buildA_yield, buildA_yield] at hy
  have : is₁ = is₂ := encodeA_injective hy
  subst this; rfl

/-- `B`-rooted trees with equal yields are equal: the `B`-grammar is unambiguous. -/
theorem ptB_yield_inj (t₁ t₂ : ParseTree (Stack.toGrammar P) PCPNonterm.B)
    (hy : t₁.yield = t₂.yield) : t₁ = t₂ := by
  obtain ⟨is₁, h₁, he₁⟩ := ptB_char t₁ rfl
  obtain ⟨is₂, h₂, he₂⟩ := ptB_char t₂ rfl
  have e₁ := eq_of_heq he₁; have e₂ := eq_of_heq he₂
  rw [e₁, e₂] at hy ⊢
  rw [buildB_yield, buildB_yield] at hy
  have hb : encodeB is₁ = encodeB is₂ := hy
  have : is₁ = is₂ := by
    have := congrArg (idxOf (P := P)) hb
    rwa [idxOf_encodeB, idxOf_encodeB] at this
  subst this; rfl

/-- The yield of an `S → A` node equals the yield of its `A`-child. -/
theorem yield_SA (child : ParseTree (Stack.toGrammar P) PCPNonterm.A) :
    (@ParseTree.node _ (Stack.toGrammar P)
      ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.A]⟩ SA_mem
      (.consN child .nil)).yield = child.yield :=
  List.append_nil child.yield

/-- The yield of an `S → B` node equals the yield of its `B`-child. -/
theorem yield_SB (child : ParseTree (Stack.toGrammar P) PCPNonterm.B) :
    (@ParseTree.node _ (Stack.toGrammar P)
      ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.B]⟩ SB_mem
      (.consN child .nil)).yield = child.yield :=
  List.append_nil child.yield

omit [DecidableEq α] in
/-- Any sub-stack of `P` is `is.map (P[·])` for some index list `is`. -/
theorem exists_indexList (L : Stack α) (hsub : ∀ t ∈ L, t ∈ P) :
    ∃ is : List (Fin P.length), is.map (fun i => P[i]) = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons t L ih =>
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hsub t List.mem_cons_self)
    obtain ⟨is, his⟩ := ih fun t ht => hsub t (List.mem_cons_of_mem _ ht)
    exact ⟨i :: is, by rw [List.map_cons, his]; rfl⟩

/-- If `P` has a solution then `toGrammar P` is ambiguous. -/
theorem ambiguous_of_pcp (h : PCP.DecisionProblem P) :
    AmbigCFG.DecisionProblem (Stack.toGrammar P) := by
  obtain ⟨L, hLne, hLsub, hLeq⟩ := h
  obtain ⟨is, rfl⟩ := exists_indexList L hLsub
  have his : is ≠ [] := fun h => hLne (by rw [h, List.map_nil])
  refine ⟨@ParseTree.node _ (Stack.toGrammar P) ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.A]⟩
      SA_mem (.consN (buildA is his) .nil),
    @ParseTree.node _ (Stack.toGrammar P) ⟨PCPNonterm.S, [Symbol.nonterminal PCPNonterm.B]⟩
      SB_mem (.consN (buildB is his) .nil), fun h => ?_, ?_⟩
  · cases h
  · exact (yield_SA _).trans <| (buildA_yield is his).trans <|
      (encodeA_eq_encodeB_iff.mpr hLeq).trans <| (buildB_yield is his).symm.trans (yield_SB _).symm

/-- If an `A`-rooted tree and a `B`-rooted tree have the same yield, then `P` has a
solution. -/
theorem pcp_of_yield_eq (cA : ParseTree (Stack.toGrammar P) PCPNonterm.A)
    (cB : ParseTree (Stack.toGrammar P) PCPNonterm.B) (h : cA.yield = cB.yield) :
    PCP.DecisionProblem P := by
  obtain ⟨is, his, hA⟩ := ptA_char cA rfl
  obtain ⟨js, _, hB⟩ := ptB_char cB rfl
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  rw [buildA_yield, buildB_yield] at h
  obtain ⟨rfl, hτ⟩ := encodeA_eq_encodeB_cross h
  refine ⟨is.map (P[·]), fun h => his (List.map_eq_nil_iff.mp h), fun t ht => ?_, hτ⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
  exact List.getElem_mem i.isLt

/-- If `toGrammar P` is ambiguous then `P` has a solution. -/
theorem pcp_of_ambiguous (h : AmbigCFG.DecisionProblem (Stack.toGrammar P)) :
    PCP.DecisionProblem P := by
  obtain ⟨t1, t2, hne, hyield⟩ := h
  rcases ptS_inv t1 rfl with ⟨c1, h1⟩ | ⟨c1, h1⟩
  · obtain rfl := eq_of_heq h1
    rcases ptS_inv t2 rfl with ⟨c2, h2⟩ | ⟨c2, h2⟩
    · obtain rfl := eq_of_heq h2
      have hy := (yield_SA c1).symm.trans (hyield.trans (yield_SA c2))
      exact absurd (by rw [ptA_yield_inj c1 c2 hy]) hne
    · obtain rfl := eq_of_heq h2
      exact pcp_of_yield_eq c1 c2 ((yield_SA c1).symm.trans (hyield.trans (yield_SB c2)))
  · obtain rfl := eq_of_heq h1
    rcases ptS_inv t2 rfl with ⟨c2, h2⟩ | ⟨c2, h2⟩
    · obtain rfl := eq_of_heq h2
      exact pcp_of_yield_eq c2 c1 ((yield_SA c2).symm.trans (hyield.symm.trans (yield_SB c1)))
    · obtain rfl := eq_of_heq h2
      have hy := (yield_SB c1).symm.trans (hyield.trans (yield_SB c2))
      exact absurd (by rw [ptB_yield_inj c1 c2 hy]) hne

/-- `toGrammar P` is ambiguous iff `P` has a solution. -/
theorem pcp_iff_ambigcfg (P : Stack α) :
    PCP.DecisionProblem P ↔ AmbigCFG.DecisionProblem P.toGrammar :=
  ⟨ambiguous_of_pcp, pcp_of_ambiguous⟩

/-- A context-free grammar over `PCPAlpha` for *some* tile-count `n`, bundled into one
  fixed type. `Stack.toGrammar P`'s own alphabet `PCPAlpha P = Sum α (Fin P.length)`
  depends on `P.length`, so it can't itself be the codomain of a many-one reduction
  `Stack α → Y` for a single fixed `Y`, which `SynthHaltReduction` and `SynthReduction` need.
  Bundling the length alongside the grammar is the standard way to state "CFG
  ambiguity is undecidable" once instances don't all share one alphabet. -/
abbrev AmbigCFGInstance (α : Type) : Type 1 :=
  Σ n : ℕ, ContextFreeGrammar (Sum α (Fin n))

/-- **The reduction.** It sends a PCP instance to its grammar, bundled with its tile count. -/
def pcpToAmbigCFG (P : Stack α) : AmbigCFGInstance α := ⟨P.length, Stack.toGrammar P⟩

/-- `pcpToAmbigCFG` reduces PCP to CFG ambiguity: `P` has a solution iff its grammar is
  ambiguous. -/
theorem pcp_reducesto_ambigCFG_spec :
    @PCP.DecisionProblem α ⪯_s[pcpToAmbigCFG]
      fun G : AmbigCFGInstance α => AmbigCFG.DecisionProblem G.2 :=
  fun P => pcp_iff_ambigcfg P

end DiagonaLean.Grammars.AmbigCFG.Reduction
