module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Chattopadhyay, Arnab Chakrabarti,
   "Optimal Codeword Construction for DNA-based Finite Automata", arXiv:2206.01926,
   https://arxiv.org/abs/2206.01926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2206_01926.UpperBound

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# Auxiliary Digraph, Directed Path-Cover Heuristic, Complexity, Conflict Graph, and ILP

This module formalizes Sections 4.2, 4.3, 4.4, and 4.5 of
Anupam Chattopadhyay and Arnab Chakrabarti,
*"Optimal Codeword Construction for DNA-based Finite Automata"* (`arXiv:2206.01926`,
`main.tex`):

- The overlap (de Bruijn) digraph `overlapDigraph` (`main.tex:519-526`) and the non-palindrome
  auxiliary digraph `auxDigraph` ($G_A$, `main.tex:547`) over `Mathlib`'s `Digraph`:
  exact degree `|Σ|` on `overlapDigraph`, degree bounds `≤ |Σ|` (`≤ 4` for DNA) on `auxDigraph`,
  cycle existence (`main.tex:523`), and exact vertex count `|Σ|^l - |Σ|^⌈l/2⌉` (`main.tex:586`).
- Bijection `auxSimplePathEquiv` between simple directed `(p - l + 1)`-paths in `G_A` and words
  in `Σ^p` with distinct non-palindromic length-`l` subwords (`main.tex:537, 547`), plus a
  concrete witness `AACTT` (`p = 5, l = 2`) showing such a path can still fail Rule 3
  (`main.tex:547`).
- Worst-case complexity bounds (`main.tex:585-587`): at most `n * |Σ|^(p - l) ≤ |Σ|^l * |Σ|^(p - l)`
  directed walks of `S_max = p - l + 1` vertices in `G_A` and at most `|Σ|^l * |Σ|^l` pairwise
  conflict checks in Stage 2 (`4^l * 4^(S_max - 1)` and `4^l * 4^l` for DNA).
- Computable, provably terminating formalization of Algorithm 1 (`main.tex:551-583`, Stage 1
  greedy min-outdegree directed path-cover + Stage 2 self-conflict filtering and iterative
  max-degree conflict removal), proved always to output a `(p, l)`-distinguished language.
- The conflict graph `conflictGraph` ($G_{p,l}$, `main.tex:591-598`) over `Mathlib`'s
  `SimpleGraph`, exact equivalence between independent sets of `G_{p,l}` and
  `(p, l)`-distinguished languages, equality of maximum language size with `SimpleGraph.indepNum`,
  antitonicity of `indepNum` in `p` (`main.tex:652`), and equivalence with the 0-1 MIS ILP
  formulation (`main.tex:598`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2206_01926

/-! ## Overlap Digraph and Auxiliary Non-Palindrome Digraph $G_A$ (`main.tex:519-547`) -/

section AuxDigraph

variable {α : Type*}

/-- The overlap (de Bruijn) digraph on length-`l` words over `α` (`main.tex:519-521`):
there is a directed edge from `u` to `v` iff the last `l - 1` letters of `u` equal the
first `l - 1` letters of `v` (`u[2, l] = v[1, l - 1]`). -/
@[expose]
def overlapDigraph (α : Type*) (l : ℕ) : Digraph (Fin l → α) where
  Adj u v := ∀ i : Fin (l - 1), u ⟨i.1 + 1, by omega⟩ = v ⟨i.1, by omega⟩

/-- Decidability of adjacency in `overlapDigraph`. -/
instance instDecidableRelOverlapDigraph [DecidableEq α] (l : ℕ) :
    DecidableRel (overlapDigraph α l).Adj := by
  intro u v
  unfold overlapDigraph
  dsimp only
  infer_instance

/-- The vertex type of the auxiliary digraph $G_A$ (`main.tex:547`): non-palindromic length-`l`
words over a paired alphabet `P`. -/
abbrev AuxVertex (P : PairedAlphabet α) (l : ℕ) :=
  { u : Fin l → α // ¬ IsPalindrome P u }

/-- The auxiliary digraph $G_A$ (`main.tex:547`) induced by `overlapDigraph` on non-palindromic
length-`l` words. -/
@[expose]
def auxDigraph (P : PairedAlphabet α) (l : ℕ) : Digraph (AuxVertex P l) where
  Adj u v := (overlapDigraph α l).Adj u.1 v.1

/-- Decidability of adjacency in `auxDigraph`. -/
instance instDecidableRelAuxDigraph [DecidableEq α] (P : PairedAlphabet α) (l : ℕ) :
    DecidableRel (auxDigraph P l).Adj := by
  intro u v
  unfold auxDigraph
  dsimp only
  infer_instance

/-- Exact vertex count of $G_A$: `|V(G_A)| = |Σ|^l - |Σ|^⌈l/2⌉` (`main.tex:586`). -/
theorem card_auxVertex [Fintype α] [DecidableEq α] (P : PairedAlphabet α) (l : ℕ) :
    Fintype.card (AuxVertex P l) = (Fintype.card α) ^ l - (Fintype.card α) ^ ((l + 1) / 2) := by
  rw [Fintype.card_subtype, ← card_nonPalindromes P l]
  congr 1
  ext w
  simp [mem_nonPalindromes]

/-- Exact vertex count of the DNA auxiliary digraph $G_A$: `4^l - 4^⌈l/2⌉` (`main.tex:586`). -/
theorem card_auxVertex_dna (l : ℕ) :
    Fintype.card (AuxVertex dnaPairedAlphabet l) = 4 ^ l - 4 ^ ((l + 1) / 2) := by
  rw [card_auxVertex, card_dnaBase]

/-- Extending a length-`l` word `u` by shifting left and appending letter `a`. -/
private def shiftAppend {l : ℕ} (u : Fin l → α) (a : α) : Fin l → α :=
  fun i ↦ if h : i.1 + 1 < l then u ⟨i.1 + 1, h⟩ else a

/-- Prepending letter `a` and dropping the last letter of `u`. -/
private def prependShift {l : ℕ} (a : α) (u : Fin l → α) : Fin l → α :=
  fun i ↦
    match i.1, i.2 with
    | 0, _ => a
    | k + 1, hk => u ⟨k, by omega⟩

/-- Every vertex in `overlapDigraph α l` (`l ≥ 1`) has out-degree equal to `|Σ|`. -/
theorem overlapDigraph_outDegree [Fintype α] [DecidableEq α] {l : ℕ} (hl : 1 ≤ l)
    (u : Fin l → α) :
    (Finset.univ.filter fun v ↦ (overlapDigraph α l).Adj u v).card = Fintype.card α := by
  have heq : (Finset.univ.filter fun v ↦ (overlapDigraph α l).Adj u v) =
      Finset.univ.image (shiftAppend u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hadj
      refine ⟨v ⟨l - 1, by omega⟩, ?_⟩
      funext i
      unfold shiftAppend
      by_cases h : i.1 + 1 < l
      · simp only [h, ↓reduceDIte]
        exact hadj ⟨i.1, by omega⟩
      · simp only [h, ↓reduceDIte]
        have hi : i = ⟨l - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi]
    · rintro ⟨a, rfl⟩ i
      unfold shiftAppend
      have h : i.1 + 1 < l := by omega
      simp [h]
  have hinj : Function.Injective (shiftAppend u) := by
    intro a b hab
    have hlast := congrFun hab ⟨l - 1, by omega⟩
    unfold shiftAppend at hlast
    have hnot : ¬ (l - 1 + 1 < l) := by omega
    simpa [hnot] using hlast
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Every vertex in `overlapDigraph α l` (`l ≥ 1`) has in-degree equal to `|Σ|`. -/
theorem overlapDigraph_inDegree [Fintype α] [DecidableEq α] {l : ℕ} (hl : 1 ≤ l)
    (u : Fin l → α) :
    (Finset.univ.filter fun v ↦ (overlapDigraph α l).Adj v u).card = Fintype.card α := by
  have heq : (Finset.univ.filter fun v ↦ (overlapDigraph α l).Adj v u) =
      Finset.univ.image (fun a ↦ prependShift a u) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hadj
      refine ⟨v ⟨0, by omega⟩, ?_⟩
      funext i
      rcases i with ⟨k, hk⟩
      cases k with
      | zero => rfl
      | succ m =>
        unfold prependShift
        exact (hadj ⟨m, by omega⟩).symm
    · rintro ⟨a, rfl⟩ i
      rfl
  have hinj : Function.Injective (fun a ↦ prependShift a u) := by
    intro a b hab
    exact congrFun hab ⟨0, by omega⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-- Maximum out-degree bound on $G_A$ (`main.tex:525`): every vertex in `auxDigraph P l`
(`l ≥ 1`) has out-degree at most `|Σ|` (`≤ 4` for DNA). -/
theorem auxDigraph_outDegree_le [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (hl : 1 ≤ l) (u : AuxVertex P l) :
    (Finset.univ.filter fun v ↦ (auxDigraph P l).Adj u v).card ≤ Fintype.card α := by
  rw [← overlapDigraph_outDegree hl u.1]
  have hsub : (Finset.univ.filter fun v ↦ (auxDigraph P l).Adj u v).image Subtype.val ⊆
      Finset.univ.filter fun w ↦ (overlapDigraph α l).Adj u.1 w := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, hv.2⟩
  calc
    (Finset.univ.filter fun v ↦ (auxDigraph P l).Adj u v).card
      = ((Finset.univ.filter fun v ↦ (auxDigraph P l).Adj u v).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Finset.univ.filter fun w ↦ (overlapDigraph α l).Adj u.1 w).card :=
        Finset.card_le_card hsub

/-- Maximum in-degree bound on $G_A$ (`main.tex:524`): every vertex in `auxDigraph P l`
(`l ≥ 1`) has in-degree at most `|Σ|` (`≤ 4` for DNA). -/
theorem auxDigraph_inDegree_le [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (hl : 1 ≤ l) (u : AuxVertex P l) :
    (Finset.univ.filter fun v ↦ (auxDigraph P l).Adj v u).card ≤ Fintype.card α := by
  rw [← overlapDigraph_inDegree hl u.1]
  have hsub : (Finset.univ.filter fun v ↦ (auxDigraph P l).Adj v u).image Subtype.val ⊆
      Finset.univ.filter fun w ↦ (overlapDigraph α l).Adj w u.1 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, hv.2⟩
  calc
    (Finset.univ.filter fun v ↦ (auxDigraph P l).Adj v u).card
      = ((Finset.univ.filter fun v ↦ (auxDigraph P l).Adj v u).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Finset.univ.filter fun w ↦ (overlapDigraph α l).Adj w u.1).card :=
        Finset.card_le_card hsub

/-- DNA specialization of the degree bounds (`main.tex:524-525`): every vertex of the
DNA auxiliary graph `auxDigraph dnaPairedAlphabet 4` has in-degree `≤ 4` and out-degree `≤ 4`. -/
theorem auxDigraph_dna_four_degree_le (u : AuxVertex dnaPairedAlphabet 4) :
    (Finset.univ.filter fun v ↦ (auxDigraph dnaPairedAlphabet 4).Adj v u).card ≤ 4 ∧
      (Finset.univ.filter fun v ↦ (auxDigraph dnaPairedAlphabet 4).Adj u v).card ≤ 4 :=
  ⟨by simpa [card_dnaBase] using auxDigraph_inDegree_le dnaPairedAlphabet (by omega) u,
   by simpa [card_dnaBase] using auxDigraph_outDegree_le dnaPairedAlphabet (by omega) u⟩

/-- Cycle existence in $G_A$ (`main.tex:523`): for any nonempty paired alphabet and `l ≥ 2`,
every constant word `a⋯a` is a non-palindrome and forms a directed 1-cycle in `auxDigraph P l`. -/
theorem auxDigraph_exists_self_loop [Nonempty α] (P : PairedAlphabet α) {l : ℕ} (hl : 2 ≤ l) :
    ∃ v : AuxVertex P l, (auxDigraph P l).Adj v v := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have hnp : ¬ IsPalindrome P (fun _ : Fin l ↦ a) := by
    intro hpal
    have h0 := hpal ⟨0, by omega⟩
    exact P.comp_ne a h0.symm
  exact ⟨⟨fun _ ↦ a, hnp⟩, fun _ ↦ rfl⟩

private def fourCycleWord : Fin 4 → Fin 4 → DNABase
  | 0 => ![.A, .A, .A, .C]
  | 1 => ![.A, .A, .C, .A]
  | 2 => ![.A, .C, .A, .A]
  | 3 => ![.C, .A, .A, .A]

private theorem fourCycleWord_not_pal (i : Fin 4) :
    ¬ IsPalindrome dnaPairedAlphabet (fourCycleWord i) := by
  fin_cases i <;> decide

/-- Explicit simple directed 4-cycle `AAAC → AACA → ACAA → CAAA → AAAC` in
`auxDigraph dnaPairedAlphabet 4` (`main.tex:523`). -/
theorem auxDigraph_dna_four_exists_four_cycle :
    ∃ c : Fin 4 → AuxVertex dnaPairedAlphabet 4,
      Function.Injective c ∧
        (auxDigraph dnaPairedAlphabet 4).Adj (c 0) (c 1) ∧
        (auxDigraph dnaPairedAlphabet 4).Adj (c 1) (c 2) ∧
        (auxDigraph dnaPairedAlphabet 4).Adj (c 2) (c 3) ∧
        (auxDigraph dnaPairedAlphabet 4).Adj (c 3) (c 0) := by
  refine ⟨fun i ↦ ⟨fourCycleWord i, fourCycleWord_not_pal i⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hval : fourCycleWord i = fourCycleWord j := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hval; decide)
  · change (overlapDigraph DNABase 4).Adj (fourCycleWord 0) (fourCycleWord 1); decide
  · change (overlapDigraph DNABase 4).Adj (fourCycleWord 1) (fourCycleWord 2); decide
  · change (overlapDigraph DNABase 4).Adj (fourCycleWord 2) (fourCycleWord 3); decide
  · change (overlapDigraph DNABase 4).Adj (fourCycleWord 3) (fourCycleWord 0); decide

/-! ## Directed Walks, Simple Paths, Word Correspondence, and Complexity (`main.tex:537, 547`) -/

/-- A word `w : Fin p → α` satisfies Rules 1 and 2 internally (`main.tex:547`): its `p - l + 1`
length-`l` subwords are pairwise distinct and non-palindromic (possibly still containing a
subword and its complement). -/
def HasDistinctNonPalSubwords [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (w : Fin p → α) : Prop :=
  Function.Injective (subwordAt hlp w) ∧ ∀ u ∈ subwords hlp w, ¬ IsPalindrome P u

/-- A directed walk of `p - l + 1` vertices in `auxDigraph P l`. -/
@[expose]
def IsAuxWalk (P : PairedAlphabet α) {p l : ℕ} (_hlp : l ≤ p)
    (v : Fin (p - l + 1) → AuxVertex P l) : Prop :=
  ∀ i : Fin (p - l), (auxDigraph P l).Adj (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)

/-- Decidability of `IsAuxWalk`. -/
instance instDecidableIsAuxWalk [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (v : Fin (p - l + 1) → AuxVertex P l) : Decidable (IsAuxWalk P hlp v) := by
  unfold IsAuxWalk
  infer_instance

/-- A simple directed path of `p - l + 1` distinct vertices in `auxDigraph P l`
(`main.tex:537, 547`). -/
def IsAuxSimplePath (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (v : Fin (p - l + 1) → AuxVertex P l) : Prop :=
  IsAuxWalk P hlp v ∧ Function.Injective v

/-- Reconstructs the length-`p` word from a directed walk of `p - l + 1` vertices in
`auxDigraph P l` (`word(G_A, P)` in Algorithm 1, `main.tex:567`). -/
@[expose]
def walkToWord {P : PairedAlphabet α} {p l : ℕ} (_hl : 1 ≤ l) (_hlp : l ≤ p)
    (v : Fin (p - l + 1) → AuxVertex P l) : Fin p → α :=
  fun j ↦
    if hj : j.1 < l then
      (v ⟨0, by omega⟩).1 ⟨j.1, hj⟩
    else
      (v ⟨j.1 - l + 1, by omega⟩).1 ⟨l - 1, by omega⟩

/-- Key shift lemma: for a directed walk `v` in `auxDigraph P l`, the `k`-th length-`l`
subword of `walkToWord hl hlp v` equals `(v k).1`. -/
theorem subwordAt_walkToWord {P : PairedAlphabet α} {p l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p)
    {v : Fin (p - l + 1) → AuxVertex P l} (hv : IsAuxWalk P hlp v)
    (k : Fin (p - l + 1)) :
    subwordAt hlp (walkToWord hl hlp v) k = (v k).1 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    funext j
    rw [subwordAt_apply]
    simp [walkToWord, j.2]
  | succ m ih =>
    have hm : m < p - l + 1 := by omega
    have ih' := ih hm
    funext j
    by_cases hlast : j.1 + 1 < l
    · have hadj := hv ⟨m, by omega⟩ ⟨j.1, by omega⟩
      have hprev := congrFun ih' ⟨j.1 + 1, hlast⟩
      have hidx : (⟨m + 1 + j.1, by omega⟩ : Fin p) = ⟨m + (j.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change walkToWord hl hlp v ⟨m + 1 + j.1, by omega⟩ = (v ⟨m + 1, hk⟩).1 j
      rw [hidx]
      change subwordAt hlp (walkToWord hl hlp v) ⟨m, hm⟩ ⟨j.1 + 1, hlast⟩ = _
      rw [hprev]
      exact hadj
    · have hj : j.1 = l - 1 := by omega
      change walkToWord hl hlp v ⟨m + 1 + j.1, by omega⟩ = (v ⟨m + 1, hk⟩).1 j
      unfold walkToWord
      have hnot : ¬ (m + 1 + j.1 < l) := by omega
      simp only [hnot, ↓reduceDIte]
      have hk1 : (⟨m + 1 + j.1 - l + 1, by omega⟩ : Fin (p - l + 1)) = ⟨m + 1, hk⟩ :=
        Fin.ext (by dsimp; omega)
      have hj1 : (⟨l - 1, by omega⟩ : Fin l) = j := Fin.ext (by dsimp; omega)
      rw [hk1, hj1]

/-- Exact bijection (`main.tex:547`) between simple directed `(p - l + 1)`-paths in
`auxDigraph P l` and words in `Σ^p` with distinct non-palindromic length-`l` subwords. -/
def auxSimplePathEquiv [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hl : 1 ≤ l)
    (hlp : l ≤ p) :
    { v : Fin (p - l + 1) → AuxVertex P l // IsAuxSimplePath P hlp v } ≃
      { w : Fin p → α // HasDistinctNonPalSubwords P hlp w } where
  toFun v :=
    ⟨walkToWord hl hlp v.1, by
      refine ⟨?_, ?_⟩
      · intro k₁ k₂ hk
        rw [subwordAt_walkToWord hl hlp v.2.1 k₁, subwordAt_walkToWord hl hlp v.2.1 k₂] at hk
        exact v.2.2 (Subtype.ext hk)
      · intro u hu
        rw [mem_subwords_iff] at hu
        rcases hu with ⟨k, rfl⟩
        rw [subwordAt_walkToWord hl hlp v.2.1 k]
        exact (v.1 k).2⟩
  invFun w :=
    ⟨fun k ↦ ⟨subwordAt hlp w.1 k, w.2.2 _ (subwordAt_mem_subwords hlp w.1 k)⟩, by
      refine ⟨?_, ?_⟩
      · intro i j
        change w.1 ⟨i.1 + (j.1 + 1), by omega⟩ = w.1 ⟨i.1 + 1 + j.1, by omega⟩
        exact congrArg w.1 (Fin.ext (by dsimp; omega))
      · intro k₁ k₂ hk
        exact w.2.1 (congrArg Subtype.val hk)⟩
  left_inv v := by
    apply Subtype.ext
    funext k
    apply Subtype.ext
    exact subwordAt_walkToWord hl hlp v.2.1 k
  right_inv w := by
    apply Subtype.ext
    funext j
    unfold walkToWord
    by_cases hj : j.1 < l
    · simp only [hj, ↓reduceDIte]
      rw [subwordAt_apply]
      simp
    · simp only [hj, ↓reduceDIte]
      rw [subwordAt_apply]
      exact congrArg w.1 (Fin.ext (by dsimp; omega))

/-- Concrete witness illustrating the remark in `main.tex:547`: at `(p, l) = (5, 2)`, the DNA
word `AACTT` corresponds to a simple 4-vertex directed path `AA → AC → CT → TT` in `G_A`
(distinct non-palindromic subwords), yet is NOT `(5, 2)`-valid because `comp(AA) = TT`. -/
theorem auxSimplePath_not_necessarily_valid_witness :
    let w : Fin 5 → DNABase := ![.A, .A, .C, .T, .T]
    HasDistinctNonPalSubwords dnaPairedAlphabet (by omega : 2 ≤ 5) w ∧
      ¬ IsValidWord dnaPairedAlphabet (by omega : 2 ≤ 5) w := by
  intro w
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro k₁ k₂ hk
    fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (exfalso; revert hk; decide)
  · intro u hu
    rw [mem_subwords_iff] at hu
    rcases hu with ⟨k, rfl⟩
    fin_cases k <;> decide
  · decide

/-- Complexity bound for Stage 1 (`main.tex:585-586`): the number of directed walks of
`S_max = p - l + 1` vertices in `auxDigraph P l` is at most
`|V(G_A)| * |Σ|^(p - l) ≤ |Σ|^l * |Σ|^(p - l)`. -/
theorem card_auxWalks_le [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hl : 1 ≤ l) (hlp : l ≤ p) :
    Fintype.card { v : Fin (p - l + 1) → AuxVertex P l // IsAuxWalk P hlp v } ≤
      Fintype.card (AuxVertex P l) * (Fintype.card α) ^ (p - l) ∧
    Fintype.card (AuxVertex P l) * (Fintype.card α) ^ (p - l) ≤
      (Fintype.card α) ^ l * (Fintype.card α) ^ (p - l) := by
  let enc : { v : Fin (p - l + 1) → AuxVertex P l // IsAuxWalk P hlp v } →
      AuxVertex P l × (Fin (p - l) → α) :=
    fun v ↦ (v.1 ⟨0, by omega⟩, fun i ↦ (v.1 ⟨i.1 + 1, by omega⟩).1 ⟨l - 1, by omega⟩)
  have hinj : Function.Injective enc := by
    intro v₁ v₂ heq
    have h0 : v₁.1 ⟨0, by omega⟩ = v₂.1 ⟨0, by omega⟩ := congrArg Prod.fst heq
    have htail : ∀ i : Fin (p - l),
        (v₁.1 ⟨i.1 + 1, by omega⟩).1 ⟨l - 1, by omega⟩ =
          (v₂.1 ⟨i.1 + 1, by omega⟩).1 ⟨l - 1, by omega⟩ :=
      fun i ↦ congrFun (congrArg Prod.snd heq) i
    apply Subtype.ext
    funext ⟨k, hk⟩
    induction k with
    | zero => exact h0
    | succ m ih =>
      have hm := ih (by omega)
      apply Subtype.ext
      funext j
      by_cases hlast : j.1 + 1 < l
      · have h1 := v₁.2 ⟨m, by omega⟩ ⟨j.1, by omega⟩
        have h2 := v₂.2 ⟨m, by omega⟩ ⟨j.1, by omega⟩
        have hm' := congrFun (congrArg Subtype.val hm) ⟨j.1 + 1, hlast⟩
        rw [← h1, hm', h2]
      · have hj : j = ⟨l - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj]
        exact htail ⟨m, by omega⟩
  have h1 : Fintype.card { v : Fin (p - l + 1) → AuxVertex P l // IsAuxWalk P hlp v } ≤
      Fintype.card (AuxVertex P l) * (Fintype.card α) ^ (p - l) := by
    have hle := Fintype.card_le_of_injective enc hinj
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hle
  have h2 : Fintype.card (AuxVertex P l) ≤ (Fintype.card α) ^ l := by
    rw [card_auxVertex]
    exact Nat.sub_le _ _
  exact ⟨h1, Nat.mul_le_mul_right _ h2⟩

/-- Complexity bound for Stage 2 (`main.tex:586`): any collection `L₀` of length-`p` words
coming from vertex-disjoint directed `(p - l + 1)`-paths in `G_A` satisfies
`|L₀| ≤ |V(G_A)| / (p - l + 1) ≤ |Σ|^l`, so the number of ordered pairs `|L₀|^2` is at most
`|Σ|^l * |Σ|^l` (`4^l * 4^l` for DNA). -/
theorem stage1_card_and_pairs_le [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) {L₀ : Finset (Fin p → α)}
    (hvalid : ∀ w ∈ L₀, HasDistinctNonPalSubwords P hlp w)
    (hdisj : ∀ w ∈ L₀, ∀ w' ∈ L₀, w ≠ w' → Disjoint (subwords hlp w) (subwords hlp w')) :
    L₀.card * (p - l + 1) ≤ Fintype.card (AuxVertex P l) ∧
      L₀.card * L₀.card ≤ (Fintype.card α) ^ l * (Fintype.card α) ^ l := by
  have hsub : L₀.biUnion (subwords hlp) ⊆ nonPalindromes P l := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨w, hw, huw⟩
    rw [mem_nonPalindromes]
    exact (hvalid w hw).2 u huw
  have hpw : (L₀ : Set (Fin p → α)).PairwiseDisjoint (subwords hlp) :=
    fun w hw w' hw' hne ↦ hdisj w hw w' hw' hne
  have hcard_each : ∀ w ∈ L₀, (subwords hlp w).card = p - l + 1 := fun w hw ↦
    subwords_card_of_injective hlp (hvalid w hw).1
  have hmul : L₀.card * (p - l + 1) ≤ Fintype.card (AuxVertex P l) := by
    calc
      L₀.card * (p - l + 1) = ∑ _w ∈ L₀, (p - l + 1) := by simp
      _ = ∑ w ∈ L₀, (subwords hlp w).card := (Finset.sum_congr rfl hcard_each).symm
      _ = (L₀.biUnion (subwords hlp)).card := (Finset.card_biUnion hpw).symm
      _ ≤ (nonPalindromes P l).card := Finset.card_le_card hsub
      _ = Fintype.card (AuxVertex P l) := by rw [card_nonPalindromes, card_auxVertex]
  have hle_pow : L₀.card ≤ (Fintype.card α) ^ l := by
    have h1 : L₀.card ≤ L₀.card * (p - l + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : Fintype.card (AuxVertex P l) ≤ (Fintype.card α) ^ l := by
      rw [card_auxVertex]
      exact Nat.sub_le _ _
    exact le_trans h1 (le_trans hmul h2)
  exact ⟨hmul, Nat.mul_le_mul hle_pow hle_pow⟩

end AuxDigraph

/-! ## Heuristic Algorithm 1 (`main.tex:551-583`) -/

section HeuristicAlgorithm

variable {α : Type*}

/-- Deterministic argmin over a `List` scored by `f : V → ℕ`. -/
def pickMinBy {V : Type*} (f : V → ℕ) : List V → Option V
  | [] => none
  | x :: xs =>
    match pickMinBy f xs with
    | none => some x
    | some y => if f x ≤ f y then some x else some y

theorem pickMinBy_eq_none_iff {V : Type*} (f : V → ℕ) (xs : List V) :
    pickMinBy f xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [pickMinBy]
  | cons x tl =>
    simp only [pickMinBy, reduceCtorEq, iff_false]
    cases h : pickMinBy f tl with
    | none => simp
    | some y => by_cases hle : f x ≤ f y <;> simp [hle]

theorem pickMinBy_mem {V : Type*} (f : V → ℕ) :
    ∀ {xs : List V} {x : V}, pickMinBy f xs = some x → x ∈ xs
  | [], _, h => by simp [pickMinBy] at h
  | a :: tl, x, h => by
    simp only [pickMinBy] at h
    cases htl : pickMinBy f tl with
    | none =>
      rw [htl] at h
      cases h
      exact List.mem_cons_self
    | some y =>
      rw [htl] at h
      by_cases hle : f a ≤ f y
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_of_mem a (pickMinBy_mem f htl)

/-- Deterministic argmax over a `List` scored by `f : V → ℕ`. -/
def pickMaxBy {V : Type*} (f : V → ℕ) : List V → Option V
  | [] => none
  | x :: xs =>
    match pickMaxBy f xs with
    | none => some x
    | some y => if f y ≤ f x then some x else some y

theorem pickMaxBy_eq_none_iff {V : Type*} (f : V → ℕ) (xs : List V) :
    pickMaxBy f xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [pickMaxBy]
  | cons x tl =>
    simp only [pickMaxBy, reduceCtorEq, iff_false]
    cases h : pickMaxBy f tl with
    | none => simp
    | some y => by_cases hle : f y ≤ f x <;> simp [hle]

theorem pickMaxBy_mem {V : Type*} (f : V → ℕ) :
    ∀ {xs : List V} {x : V}, pickMaxBy f xs = some x → x ∈ xs
  | [], _, h => by simp [pickMaxBy] at h
  | a :: tl, x, h => by
    simp only [pickMaxBy] at h
    cases htl : pickMaxBy f tl with
    | none =>
      rw [htl] at h
      cases h
      exact List.mem_cons_self
    | some y =>
      rw [htl] at h
      by_cases hle : f y ≤ f a
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_of_mem a (pickMaxBy_mem f htl)

/-- Out-degree of a vertex `v` inside the induced subgraph of `auxDigraph P l` on `rem`. -/
def auxOutDeg [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (rem : Finset (AuxVertex P l)) (v : AuxVertex P l) : ℕ :=
  (rem.filter fun w ↦ (auxDigraph P l).Adj v w).card

theorem auxOutDeg_le_card [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (hl : 1 ≤ l) (rem : Finset (AuxVertex P l)) (v : AuxVertex P l) :
    auxOutDeg P rem v ≤ Fintype.card α := by
  calc
    auxOutDeg P rem v ≤ (Finset.univ.filter fun w ↦ (auxDigraph P l).Adj v w).card := by
      apply Finset.card_le_card
      intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, hw.2⟩
    _ ≤ Fintype.card α := auxDigraph_outDegree_le P hl v

/-- Greedily extends a simple directed path starting from `cur` for up to `steps` additional
edges inside `rem`, avoiding `visited`, always selecting an out-neighbor of minimum out-degree
(`main.tex:561-565`). Returns the path vertices in order starting with `cur`. -/
def greedyExtendPath [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (order : List (AuxVertex P l)) (rem : Finset (AuxVertex P l)) :
    ℕ → Finset (AuxVertex P l) → AuxVertex P l → List (AuxVertex P l)
  | 0, _, cur => [cur]
  | steps + 1, visited, cur =>
    let nbrs := order.filter fun w ↦ w ∈ rem ∧ w ∉ visited ∧ (auxDigraph P l).Adj cur w
    match pickMinBy (auxOutDeg P rem) nbrs with
    | none => [cur]
    | some nxt => cur :: greedyExtendPath P order rem steps (insert nxt visited) nxt

private theorem greedyExtendPath_spec [DecidableEq α] (P : PairedAlphabet α) {l : ℕ}
    (order : List (AuxVertex P l)) (rem : Finset (AuxVertex P l)) :
    ∀ (steps : ℕ) (visited : Finset (AuxVertex P l)) (cur : AuxVertex P l),
      cur ∈ rem → cur ∈ visited →
      (greedyExtendPath P order rem steps visited cur).head? = some cur ∧
        (∀ x ∈ greedyExtendPath P order rem steps visited cur, x ∈ rem) ∧
        (greedyExtendPath P order rem steps visited cur).Nodup ∧
        (∀ x ∈ (greedyExtendPath P order rem steps visited cur).tail, x ∉ visited) ∧
        (greedyExtendPath P order rem steps visited cur).IsChain (auxDigraph P l).Adj := by
  intro steps
  induction steps with
  | zero =>
    intro visited cur hcur _
    simp [greedyExtendPath, hcur]
  | succ k ih =>
    intro visited cur hcur hcurV
    simp only [greedyExtendPath]
    cases hpick : pickMinBy (auxOutDeg P rem)
        (order.filter fun w ↦ w ∈ rem ∧ w ∉ visited ∧ (auxDigraph P l).Adj cur w) with
    | none =>
      simp [hcur]
    | some nxt =>
      have hmem_nbrs := pickMinBy_mem _ hpick
      have hnxt_props := (List.mem_filter.mp hmem_nbrs).2
      simp only [decide_eq_true_eq] at hnxt_props
      rcases hnxt_props with ⟨hnxt_rem, hnxt_notV, hadj⟩
      have hrec := ih (insert nxt visited) nxt hnxt_rem (Finset.mem_insert_self _ _)
      rcases hrec with ⟨hhead, hall, hnodup, htail_notV, hchain⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcur
        · exact hall x hx'
      · rw [List.nodup_cons]
        refine ⟨?_, hnodup⟩
        intro hcur_in
        cases hpath : greedyExtendPath P order rem k (insert nxt visited) nxt with
        | nil => rw [hpath] at hhead; cases hhead
        | cons a tl =>
          rw [hpath] at hhead htail_notV hcur_in
          cases hhead
          rcases List.mem_cons.mp hcur_in with hEq | htl
          · exact hnxt_notV (hEq ▸ hcurV)
          · exact htail_notV cur htl (Finset.mem_insert_of_mem hcurV)
      · intro x hx
        simp only [List.tail_cons] at hx
        cases hpath : greedyExtendPath P order rem k (insert nxt visited) nxt with
        | nil => rw [hpath] at hx; cases hx
        | cons a tl =>
          rw [hpath] at hhead htail_notV hx
          cases hhead
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hnxt_notV
          · intro hxV
            exact htail_notV x htl (Finset.mem_insert_of_mem hxV)
      · dsimp only
        cases hpath : greedyExtendPath P order rem k (insert nxt visited) nxt with
        | nil => rw [hpath] at hhead; cases hhead
        | cons a tl =>
          rw [hpath] at hhead hchain
          cases hhead
          exact List.isChain_cons_cons.mpr ⟨hadj, hchain⟩

/-- Stage 1 of Algorithm 1 (`main.tex:555-572`): greedy vertex-disjoint directed path-cover on
`auxDigraph P l` controlled by increasing minimum out-degree threshold `deg`. -/
def stage1Loop [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hl : 1 ≤ l) (hlp : l ≤ p) (order : List (AuxVertex P l))
    (rem : Finset (AuxVertex P l)) (deg : ℕ) : List (Fin p → α) :=
  match hpick : pickMinBy (auxOutDeg P rem)
      (order.filter fun v ↦ v ∈ rem ∧ deg ≤ auxOutDeg P rem v) with
  | none => []
  | some v =>
    let path := greedyExtendPath P order rem (p - l) {v} v
    if hlen : path.length = p - l + 1 then
      let f : Fin (p - l + 1) → AuxVertex P l := fun k ↦ path[k.1]'(by omega)
      walkToWord hl hlp f :: stage1Loop P hl hlp order (rem \ path.toFinset) deg
    else
      stage1Loop P hl hlp order rem (deg + 1)
termination_by (rem.card, Fintype.card α + 1 - deg)
decreasing_by
  · have hmem_c := pickMinBy_mem _ hpick
    have hv_rem : v ∈ rem := by
      have h := (List.mem_filter.mp hmem_c).2
      simp only [decide_eq_true_eq] at h
      exact h.1
    have hv_path : v ∈ path := by
      have hhd := (greedyExtendPath_spec P order rem (p - l) {v} v hv_rem
        (Finset.mem_singleton_self v)).1
      exact List.mem_of_head? hhd
    have hlt : (rem \ path.toFinset).card < rem.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
      exact ⟨v, hv_rem, by simp [hv_path]⟩
    exact Prod.Lex.left _ _ hlt
  · have hmem_c := pickMinBy_mem _ hpick
    have hv_deg : deg ≤ auxOutDeg P rem v := by
      have h := (List.mem_filter.mp hmem_c).2
      simp only [decide_eq_true_eq] at h
      exact h.2
    have hbound : auxOutDeg P rem v ≤ Fintype.card α := auxOutDeg_le_card P hl rem v
    exact Prod.Lex.right _ (by omega)

/-- Stage 1 output invariant (`main.tex:549`): every word returned by `stage1Loop` has distinct
non-palindromic length-`l` subwords contained in `rem`, and distinct words in the output have
disjoint length-`l` subword sets. -/
theorem stage1Loop_invariant [Fintype α] [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hl : 1 ≤ l) (hlp : l ≤ p) (order : List (AuxVertex P l))
    (rem : Finset (AuxVertex P l)) (deg : ℕ) :
    (∀ w ∈ stage1Loop P hl hlp order rem deg,
      HasDistinctNonPalSubwords P hlp w ∧ subwords hlp w ⊆ rem.image Subtype.val) ∧
    (∀ w ∈ stage1Loop P hl hlp order rem deg,
      ∀ w' ∈ stage1Loop P hl hlp order rem deg,
      w ≠ w' → Disjoint (subwords hlp w) (subwords hlp w')) := by
  rw [stage1Loop]
  cases hpick : pickMinBy (auxOutDeg P rem)
      (order.filter fun v ↦ v ∈ rem ∧ deg ≤ auxOutDeg P rem v) with
  | none =>
    simp
  | some v =>
    dsimp only
    have hmem_c := pickMinBy_mem _ hpick
    have hv_props := (List.mem_filter.mp hmem_c).2
    simp only [decide_eq_true_eq] at hv_props
    have hv_rem : v ∈ rem := hv_props.1
    set path := greedyExtendPath P order rem (p - l) {v} v
    have hspec := greedyExtendPath_spec P order rem (p - l) {v} v hv_rem
      (Finset.mem_singleton_self v)
    rcases hspec with ⟨-, hall, hnodup, -, hchain⟩
    split
    · rename_i hlen
      have hplen : path.length = p - l + 1 := hlen
      have ih := stage1Loop_invariant P hl hlp order (rem \ path.toFinset) deg
      set f : Fin (p - l + 1) → AuxVertex P l := fun k ↦ path[k.1]'(by omega)
      have hf_walk : IsAuxWalk P hlp f := by
        intro i
        exact (List.isChain_iff_getElem.mp hchain) i.1 (by omega)
      have hf_inj : Function.Injective f := by
        intro k₁ k₂ hk
        have hidx : (⟨k₁.1, by omega⟩ : Fin path.length) = ⟨k₂.1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp hnodup) hk
        exact Fin.ext (Fin.mk.inj hidx)
      set w₀ := walkToWord hl hlp f
      have hsub_w₀ : subwords hlp w₀ = path.toFinset.image Subtype.val := by
        ext u
        simp only [mem_subwords_iff, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨k, rfl⟩
          rw [subwordAt_walkToWord hl hlp hf_walk k]
          exact ⟨f k, List.getElem_mem (by omega), rfl⟩
        · rintro ⟨x, hx, rfl⟩
          rcases List.getElem_of_mem hx with ⟨idx, hidx, rfl⟩
          refine ⟨⟨idx, by omega⟩, ?_⟩
          exact subwordAt_walkToWord hl hlp hf_walk ⟨idx, by omega⟩
      have hw₀_valid : HasDistinctNonPalSubwords P hlp w₀ :=
        (auxSimplePathEquiv P hl hlp ⟨f, hf_walk, hf_inj⟩).2
      have hw₀_sub : subwords hlp w₀ ⊆ rem.image Subtype.val := by
        rw [hsub_w₀]
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        exact Finset.mem_image_of_mem _ (hall x (List.mem_toFinset.mp hx))
      have hdisj_head : ∀ w' ∈ stage1Loop P hl hlp order (rem \ path.toFinset) deg,
          Disjoint (subwords hlp w₀) (subwords hlp w') := by
        intro w' hw'
        have hsub' := (ih.1 w' hw').2
        rw [hsub_w₀, Finset.disjoint_left]
        intro u hu₀ hu'
        rcases Finset.mem_image.mp hu₀ with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp (hsub' hu') with ⟨y, hy, hyx⟩
        have hxy : y = x := Subtype.ext hyx
        subst hxy
        exact (Finset.mem_sdiff.mp hy).2 hx
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨hw₀_valid, hw₀_sub⟩
        · refine ⟨(ih.1 w hw').1, subset_trans (ih.1 w hw').2 ?_⟩
          exact Finset.image_subset_image Finset.sdiff_subset
      · intro w hw w' hw' hne
        rcases List.mem_cons.mp hw with rfl | hwt <;>
          rcases List.mem_cons.mp hw' with rfl | hwt'
        · exact absurd rfl hne
        · exact hdisj_head w' hwt'
        · exact (hdisj_head w hwt).symm
        · exact ih.2 w hwt w' hwt' hne
    · exact stage1Loop_invariant P hl hlp order rem (deg + 1)
termination_by (rem.card, Fintype.card α + 1 - deg)
decreasing_by
  · apply Prod.Lex.left
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
    have hhead := (greedyExtendPath_spec P order rem (p - l) {v} v hv_rem
      (Finset.mem_singleton_self v)).1
    exact ⟨v, hv_rem, by simp [List.mem_of_head? hhead]⟩
  · have hv_deg : deg ≤ auxOutDeg P rem v := by
      have hp := (List.mem_filter.mp (pickMinBy_mem _ hpick)).2
      simp only [decide_eq_true_eq] at hp
      exact hp.2
    have hbound : auxOutDeg P rem v ≤ Fintype.card α := auxOutDeg_le_card P hl rem v
    exact Prod.Lex.right _ (by omega)

/-- Number of conflict neighbors of `w` inside `L` (`main.tex:573-578`). -/
def conflictDeg [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (L : Finset (Fin p → α)) (w : Fin p → α) : ℕ :=
  (L.filter fun w' ↦
    w' ≠ w ∧
      ¬ Disjoint (subwords hlp w ∪ compSubwords P hlp w)
        (subwords hlp w' ∪ compSubwords P hlp w')).card

/-- Stage 2 iterative conflict removal (`main.tex:573-578`): while the conflict graph on `L`
contains a vertex of degree `≥ 1`, remove a vertex of maximum conflict degree. -/
def removeConflictsLoop [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (orderW : List (Fin p → α)) (L : Finset (Fin p → α)) : Finset (Fin p → α) :=
  let active := orderW.filter fun w ↦ w ∈ L ∧ 0 < conflictDeg P hlp L w
  if hne : active ≠ [] then
    let opt := pickMaxBy (conflictDeg P hlp L) active
    have hsome : opt.isSome := by
      rw [Option.isSome_iff_ne_none]
      intro hnone
      exact hne ((pickMaxBy_eq_none_iff _ _).mp hnone)
    removeConflictsLoop P hlp orderW (L.erase (opt.get hsome))
  else
    L
termination_by L.card
decreasing_by
  have hmem := pickMaxBy_mem (conflictDeg P hlp L) (Option.some_get hsome).symm
  have hwL : opt.get hsome ∈ L := by
    simp only [active, List.mem_unattach, List.mem_filter, List.mem_attach, true_and,
      decide_eq_true_eq] at hmem
    rcases hmem with ⟨-, hL, -⟩
    exact hL
  exact Finset.card_erase_lt_of_mem hwL

/-- Stage 2 of Algorithm 1 (`main.tex:573-578, 583`): filters out self-conflicting words
(self-loops in `G_c`, `main.tex:547, 583`) and iteratively removes maximum-degree vertices
until no conflict edge remains. -/
def removeConflicts [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (words : List (Fin p → α)) : Finset (Fin p → α) :=
  removeConflictsLoop P hlp words (words.toFinset.filter (IsValidWord P hlp))

private theorem removeConflictsLoop_spec [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (orderW : List (Fin p → α)) (L : Finset (Fin p → α))
    (hcover : ∀ w ∈ L, w ∈ orderW) (hvalid : ∀ w ∈ L, IsValidWord P hlp w) :
    removeConflictsLoop P hlp orderW L ⊆ L ∧
      IsDistinguished P hlp (removeConflictsLoop P hlp orderW L) := by
  rw [removeConflictsLoop]
  dsimp only
  split
  · rename_i hne
    set active := orderW.filter fun w ↦ w ∈ L ∧ 0 < conflictDeg P hlp L w
    set opt := pickMaxBy (conflictDeg P hlp L) active
    have hsome : opt.isSome := by
      rw [Option.isSome_iff_ne_none]
      intro hnone
      exact hne ((pickMaxBy_eq_none_iff _ _).mp hnone)
    have ih := removeConflictsLoop_spec P hlp orderW (L.erase (opt.get hsome))
      (fun u hu ↦ hcover u (Finset.mem_of_mem_erase hu))
      (fun u hu ↦ hvalid u (Finset.mem_of_mem_erase hu))
    exact ⟨subset_trans ih.1 (Finset.erase_subset _ L), ih.2⟩
  · rename_i hnil
    push Not at hnil
    refine ⟨Finset.Subset.rfl, hvalid, ?_⟩
    intro w hw w' hw' hne
    have hdeg0 : conflictDeg P hlp L w = 0 := by
      by_contra hpos
      have hmem : w ∈ orderW.filter fun w ↦ w ∈ L ∧ 0 < conflictDeg P hlp L w := by
        rw [List.mem_filter]
        exact ⟨hcover w hw, by simp [hw, Nat.pos_of_ne_zero hpos]⟩
      rw [hnil] at hmem
      simp at hmem
    unfold conflictDeg at hdeg0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hdeg0
    have hnot := hdeg0 hw'
    push Not at hnot
    exact hnot hne.symm
termination_by L.card
decreasing_by
  have hmem := pickMaxBy_mem (conflictDeg P hlp L) (Option.some_get hsome).symm
  have hwL : opt.get hsome ∈ L := by
    have h := (List.mem_filter.mp hmem).2
    simp only [decide_eq_true_eq] at h
    exact h.1
  exact Finset.card_erase_lt_of_mem hwL

/-- Stage 2 soundness (`main.tex:573-578, 583`): for any input word list `words`,
`removeConflicts` terminates and outputs a `(p, l)`-distinguished subset of `words.toFinset`. -/
theorem removeConflicts_isDistinguished [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (words : List (Fin p → α)) :
    removeConflicts P hlp words ⊆ words.toFinset ∧
      IsDistinguished P hlp (removeConflicts P hlp words) := by
  have hspec := removeConflictsLoop_spec P hlp words (words.toFinset.filter (IsValidWord P hlp))
    (fun w hw ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)
    (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  exact ⟨subset_trans hspec.1 (Finset.filter_subset _ _), hspec.2⟩

/-- Complete Algorithm 1 (`main.tex:551-579`): runs Stage 1 (`stage1Loop`) on `G_A` starting
from `rem = Finset.univ` and `deg = 0`, followed by Stage 2 (`removeConflicts`). -/
def heuristicDistinguishedLanguage [Fintype α] [DecidableEq α] (P : PairedAlphabet α)
    {p l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p) (order : List (AuxVertex P l)) :
    Finset (Fin p → α) :=
  removeConflicts P hlp (stage1Loop P hl hlp order Finset.univ 0)

/-- Termination and correctness theorem for Algorithm 1 (`main.tex:551-583`): for any paired
alphabet `P`, parameters `1 ≤ l ≤ p`, and vertex tie-breaking order `order`, Algorithm 1
terminates and outputs a `(p, l)`-distinguished language. -/
theorem heuristicDistinguishedLanguage_isDistinguished [Fintype α] [DecidableEq α]
    (P : PairedAlphabet α) {p l : ℕ} (hl : 1 ≤ l) (hlp : l ≤ p)
    (order : List (AuxVertex P l)) :
    IsDistinguished P hlp (heuristicDistinguishedLanguage P hl hlp order) :=
  (removeConflicts_isDistinguished P hlp _).2

end HeuristicAlgorithm

/-! ## Conflict Graph $G_{p,l}$, Maximum Independent Set, and ILP (`main.tex:588-599`) -/

section ConflictGraphILP

variable {α : Type*}

/-- The vertex type of the conflict graph $G_{p,l}$ (`main.tex:591`): all `(p, l)`-valid words
in `Σ^p`. -/
abbrev ValidWord [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) :=
  { w : Fin p → α // IsValidWord P hlp w }

/-- The conflict graph $G_{p,l}$ (`main.tex:591-595`): two distinct `(p, l)`-valid words `u ≠ v`
are connected by an edge iff
`(sub_l(u) ∪ comp_l(u)) ∩ (sub_l(v) ∪ comp_l(v)) ≠ ∅`. -/
@[expose]
def conflictGraph [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) :
    SimpleGraph (ValidWord P hlp) where
  Adj u v :=
    u ≠ v ∧
      ((subwords hlp u.1 ∪ compSubwords P hlp u.1) ∩
        (subwords hlp v.1 ∪ compSubwords P hlp v.1)).Nonempty
  symm := ⟨fun _ _ ⟨hne, hne_inter⟩ ↦
    ⟨hne.symm, by simpa [Finset.inter_comm] using hne_inter⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `conflictGraph`. -/
instance instDecidableRelConflictGraph [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) : DecidableRel (conflictGraph P hlp).Adj := by
  intro u v
  unfold conflictGraph
  dsimp only
  infer_instance

/-- Main reduction theorem (`main.tex:596`): a set `X` of `(p, l)`-valid words is an
independent set in the conflict graph `G_{p,l}` if and only if its image in `Σ^p` is a
`(p, l)`-distinguished language. -/
theorem isIndepSet_conflictGraph_iff [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (X : Finset (ValidWord P hlp)) :
    (conflictGraph P hlp).IsIndepSet (X : Set (ValidWord P hlp)) ↔
      IsDistinguished P hlp (X.image Subtype.val) := by
  constructor
  · intro hind
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, -, rfl⟩
      exact u.2
    · intro w hw w' hw' hne
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hw' with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hne (congrArg Subtype.val h)
      have hnadj : ¬ (conflictGraph P hlp).Adj u v := hind hu hv huv
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
      intro hnon
      exact hnadj ⟨huv, hnon⟩
  · intro hdist u hu v hv huv hadj
    have hdisj := hdist.2 u.1 (Finset.mem_image_of_mem _ hu) v.1 (Finset.mem_image_of_mem _ hv)
      (fun h ↦ huv (Subtype.ext h))
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    exact (Finset.not_nonempty_iff_eq_empty.mpr hdisj) hadj.2

private def liftDistinguished [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p)
    (L : Finset (Fin p → α)) (hL : IsDistinguished P hlp L) : Finset (ValidWord P hlp) :=
  L.attach.map
    ({ toFun := fun w : { x // x ∈ L } ↦ ⟨w.1, hL.1 w.1 w.2⟩
       inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h) } :
      { x // x ∈ L } ↪ ValidWord P hlp)

private theorem mem_liftDistinguished [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (L : Finset (Fin p → α)) (hL : IsDistinguished P hlp L)
    (u : ValidWord P hlp) :
    u ∈ liftDistinguished P hlp L hL ↔ u.1 ∈ L := by
  unfold liftDistinguished
  rw [Finset.mem_map]
  constructor
  · rintro ⟨w, -, hwu⟩
    have hv : w.1 = u.1 := congrArg Subtype.val hwu
    exact hv ▸ w.2
  · intro hu
    exact ⟨⟨u.1, hu⟩, Finset.mem_attach _ _, rfl⟩

private theorem image_val_liftDistinguished [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p) (L : Finset (Fin p → α)) (hL : IsDistinguished P hlp L) :
    (liftDistinguished P hlp L hL).image Subtype.val = L := by
  ext w
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_liftDistinguished P hlp L hL u).mp hu
  · intro hw
    exact ⟨⟨w, hL.1 w hw⟩, (mem_liftDistinguished P hlp L hL ⟨w, hL.1 w hw⟩).mpr hw, rfl⟩

/-- Cardinality-preserving bijection between independent sets of `conflictGraph P hlp` and
`(p, l)`-distinguished languages in `Σ^p` (`main.tex:596`). -/
def indepSetEquivDistinguished [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) :
    { X : Finset (ValidWord P hlp) //
        (conflictGraph P hlp).IsIndepSet (X : Set (ValidWord P hlp)) } ≃
      { L : Finset (Fin p → α) // IsDistinguished P hlp L } where
  toFun X := ⟨X.1.image Subtype.val, (isIndepSet_conflictGraph_iff P hlp X.1).mp X.2⟩
  invFun L :=
    ⟨liftDistinguished P hlp L.1 L.2, by
      rw [isIndepSet_conflictGraph_iff, image_val_liftDistinguished]
      exact L.2⟩
  left_inv X := by
    apply Subtype.ext
    ext u
    rw [mem_liftDistinguished, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, hvu⟩
      have heq : v = u := Subtype.ext hvu
      exact heq ▸ hv
    · intro hu
      exact ⟨u, hu, rfl⟩
  right_inv L := by
    apply Subtype.ext
    exact image_val_liftDistinguished P hlp L.1 L.2

theorem indepSetEquivDistinguished_card [DecidableEq α] (P : PairedAlphabet α) {p l : ℕ}
    (hlp : l ≤ p)
    (X : { X : Finset (ValidWord P hlp) //
        (conflictGraph P hlp).IsIndepSet (X : Set (ValidWord P hlp)) }) :
    (indepSetEquivDistinguished P hlp X).1.card = X.1.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

/-- Maximum independent sets of `G_{p,l}` correspond exactly to maximum-cardinality
`(p, l)`-distinguished languages (`main.tex:596`). -/
theorem isMaximumIndepSet_conflictGraph_iff [Finite α] [DecidableEq α]
    (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) (X : Finset (ValidWord P hlp)) :
    (conflictGraph P hlp).IsMaximumIndepSet X ↔
      IsDistinguished P hlp (X.image Subtype.val) ∧
        ∀ L : Finset (Fin p → α), IsDistinguished P hlp L →
          L.card ≤ (X.image Subtype.val).card := by
  rw [SimpleGraph.isMaximumIndepSet_iff, isIndepSet_conflictGraph_iff,
    Finset.card_image_of_injective _ Subtype.val_injective]
  constructor
  · rintro ⟨hdist, hmax⟩
    refine ⟨hdist, fun L hL ↦ ?_⟩
    let Y := (indepSetEquivDistinguished P hlp).symm ⟨L, hL⟩
    have hYcard : Y.1.card = L.card := by
      have h := indepSetEquivDistinguished_card P hlp Y
      have hrt : (indepSetEquivDistinguished P hlp Y).1 = L := by
        simp [Y]
      rw [hrt] at h
      exact h.symm
    rw [← hYcard]
    exact hmax Y.1 Y.2
  · rintro ⟨hdist, hmax⟩
    refine ⟨hdist, fun Y hY ↦ ?_⟩
    have hcard := hmax (Y.image Subtype.val) ((isIndepSet_conflictGraph_iff P hlp Y).mp hY)
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hcard

/-- Every `(p, l)`-distinguished language has cardinality at most `(conflictGraph P hlp).indepNum`
(`main.tex:596`). -/
theorem card_le_indepNum_conflictGraph [Finite α] [DecidableEq α] (P : PairedAlphabet α)
    {p l : ℕ} (hlp : l ≤ p) {L : Finset (Fin p → α)} (hL : IsDistinguished P hlp L) :
    L.card ≤ (conflictGraph P hlp).indepNum := by
  let Y := (indepSetEquivDistinguished P hlp).symm ⟨L, hL⟩
  have hYcard : Y.1.card = L.card := by
    have h := indepSetEquivDistinguished_card P hlp Y
    have hrt : (indepSetEquivDistinguished P hlp Y).1 = L := by
      simp [Y]
    rw [hrt] at h
    exact h.symm
  rw [← hYcard]
  exact Y.2.card_le_indepNum

/-- Attainment of `(conflictGraph P hlp).indepNum` by a `(p, l)`-distinguished language. -/
theorem exists_distinguished_card_eq_indepNum [DecidableEq α]
    (P : PairedAlphabet α) {p l : ℕ} (hlp : l ≤ p) :
    ∃ L : Finset (Fin p → α),
      IsDistinguished P hlp L ∧ L.card = (conflictGraph P hlp).indepNum := by
  obtain ⟨X, hX⟩ := (conflictGraph P hlp).exists_isNIndepSet_indepNum
  refine ⟨X.image Subtype.val, (isIndepSet_conflictGraph_iff P hlp X).mp hX.1, ?_⟩
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hX.2]

/-- Upper bound on the independence number of `G_{p,l}` from Section 4.1. -/
theorem indepNum_conflictGraph_le_sharp [Fintype α] [DecidableEq α] (P : PairedAlphabet α)
    {p l : ℕ} (hlp : l ≤ p) :
    (conflictGraph P hlp).indepNum ≤ sharpUpperBound (Fintype.card α) p l := by
  obtain ⟨L, hL, hcard⟩ := exists_distinguished_card_eq_indepNum P hlp
  rw [← hcard]
  exact distinguished_card_le_sharp P hlp hL

/-- Antitonicity of the optimal codeword count in `p` for fixed `l` (`main.tex:652`):
if `l ≤ p₁ ≤ p₂`, then `α(G_{p₂, l}) ≤ α(G_{p₁, l})`. -/
theorem indepNum_conflictGraph_antitone [Finite α] [DecidableEq α] (P : PairedAlphabet α)
    {l p₁ p₂ : ℕ} (hlp₁ : l ≤ p₁) (hp : p₁ ≤ p₂) :
    (conflictGraph P (le_trans hlp₁ hp)).indepNum ≤ (conflictGraph P hlp₁).indepNum := by
  obtain ⟨L, hL, hcard⟩ := exists_distinguished_card_eq_indepNum P (le_trans hlp₁ hp)
  have htr := isDistinguished_image_truncateWord hlp₁ hp hL
  rw [← hcard, ← htr.2]
  exact card_le_indepNum_conflictGraph P hlp₁ htr.1

/-! ### 0-1 Integer Linear Program Formulation of Maximum Independent Set (`main.tex:598`) -/

/-- Feasibility of a 0-1 integer vector `x : V → ℤ` for the Maximum Independent Set ILP of
a simple graph `G` (`main.tex:598`): `x v ∈ {0, 1}` for every vertex `v`, and
`x u + x v ≤ 1` for every edge `G.Adj u v`. -/
def IsMISILPFeasible {V : Type*} (G : SimpleGraph V) (x : V → ℤ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ u v : V, G.Adj u v → x u + x v ≤ 1

/-- Exact equivalence between 0-1 MIS ILP feasible solutions on `conflictGraph P hlp` and
`(p, l)`-distinguished languages: the indicator vector of a set `X` is ILP-feasible iff
`X.image Subtype.val` is `(p, l)`-distinguished. -/
theorem isMISILPFeasible_conflictGraph_iff [Fintype α] [DecidableEq α] (P : PairedAlphabet α)
    {p l : ℕ} (hlp : l ≤ p) (x : ValidWord P hlp → ℤ) (hbin : ∀ v, x v = 0 ∨ x v = 1) :
    IsMISILPFeasible (conflictGraph P hlp) x ↔
      IsDistinguished P hlp ((Finset.univ.filter fun v ↦ x v = 1).image Subtype.val) := by
  rw [← isIndepSet_conflictGraph_iff]
  constructor
  · rintro ⟨-, hedge⟩ u hu v hv _ hadj
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    have hle := hedge u v hadj
    omega
  · intro hind
    refine ⟨hbin, fun u v hadj ↦ ?_⟩
    rcases hbin u with hu0 | hu1 <;> rcases hbin v with hv0 | hv1
    · omega
    · omega
    · omega
    · exfalso
      exact hind (by simp [hu1]) (by simp [hv1]) ((conflictGraph P hlp).ne_of_adj hadj) hadj

/-- Objective value identity: for any 0-1 vector `x : V → ℤ`, `∑ v, x v` equals the cardinality
of `{v | x v = 1}`. -/
theorem misILP_objective_eq_card {V : Type*} [Fintype V] (x : V → ℤ)
    (hbin : ∀ v : V, x v = 0 ∨ x v = 1) :
    (∑ v : V, x v) = ((Finset.univ.filter fun v : V ↦ x v = 1).card : ℤ) := by
  classical
  calc
    (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rcases hbin v with h0 | h1
      · simp [h0]
      · simp [h1]
    _ = ((Finset.univ.filter fun v : V ↦ x v = 1).card : ℤ) := by
      simp

/-- Optimality of the 0-1 MIS ILP on `conflictGraph P hlp` (`main.tex:598`): every feasible
ILP solution has objective value `≤ (conflictGraph P hlp).indepNum`, and the optimum equals
`(conflictGraph P hlp).indepNum`. -/
theorem misILP_optimum_eq_indepNum [Fintype α] [DecidableEq α] (P : PairedAlphabet α)
    {p l : ℕ} (hlp : l ≤ p) :
    (∀ x : ValidWord P hlp → ℤ,
      IsMISILPFeasible (conflictGraph P hlp) x →
        (∑ v : ValidWord P hlp, x v) ≤ ((conflictGraph P hlp).indepNum : ℤ)) ∧
    ∃ x : ValidWord P hlp → ℤ,
      IsMISILPFeasible (conflictGraph P hlp) x ∧
        (∑ v : ValidWord P hlp, x v) = ((conflictGraph P hlp).indepNum : ℤ) := by
  constructor
  · intro x hx
    rw [misILP_objective_eq_card x hx.1]
    have hdist := (isMISILPFeasible_conflictGraph_iff P hlp x hx.1).mp hx
    have hle := card_le_indepNum_conflictGraph P hlp hdist
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    exact_mod_cast hle
  · obtain ⟨X, hX⟩ := (conflictGraph P hlp).exists_isNIndepSet_indepNum
    let x : ValidWord P hlp → ℤ := fun v ↦ if v ∈ X then 1 else 0
    have hbin : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by
      by_cases hv : v ∈ X <;> simp [x, hv]
    have hfilt : (Finset.univ.filter fun v : ValidWord P hlp ↦ x v = 1) = X := by
      ext v
      by_cases hv : v ∈ X <;> simp [x, hv]
    refine ⟨x, ?_, ?_⟩
    · rw [isMISILPFeasible_conflictGraph_iff P hlp x hbin, hfilt]
      exact (isIndepSet_conflictGraph_iff P hlp X).mp hX.1
    · rw [misILP_objective_eq_card x hbin, hfilt, hX.2]

end ConflictGraphILP

end Papers.arxiv_2206_01926
