module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, Peter J. Cameron, T.
   Kavaskar, T. Tamizh Chelvam, "Induced subgraphs of zero-divisor graphs", arXiv:2207.11741
   (v1), https://arxiv.org/abs/2207.11741v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Papers.arxiv_2207_11741.IntersectionBoolean
public import Papers.arxiv_2207_11741.ThresholdCore

/-!
# The Chvátal–Hammer Theorem, Nested Split Graphs, and Threshold-Universal Classes

Building on `Papers.arxiv_2207_11741.ThresholdCore`, this module formalizes nested split graphs,
the Chvátal–Hammer characterization theorem, and threshold-universal graph classes from Section 3 of
Arunkumar, Cameron, Kavaskar, and Tamizh Chelvam (*Induced subgraphs of zero-divisor graphs*,
arXiv:2207.11741v1):

1. **Nested split graphs (`NSG`)**: `Papers.arxiv_2207_11741.NestedSplitVert`,
   `Papers.arxiv_2207_11741.nestedSplitGraph`,
   `Papers.arxiv_2207_11741.IsNestedSplitPartition`,
   `Papers.arxiv_2207_11741.IsNestedSplitGraph`, complement/hereditary closure, real-weight
   threshold realization, and finite isomorphism classification.
2. **Chvátal–Hammer theorem (`Papers.arxiv_2207_11741.tfae_isThresholdGraph`)**: 6-way
   equivalence on finite graphs, pairwise equivalences
   (`isThresholdGraph_iff_isCograph_and_isSplit`, etc.), and closure under adding isolated vertices
   or cliques of universal vertices.
3. **Threshold-universal (`t`-universal) graph classes and witnesses**:
   `Papers.arxiv_2207_11741.IsThresholdUniversalGraphClass`,
   `Papers.arxiv_2207_11741.thresholdGraphClass`, strict inclusion inside
   `Papers.arxiv_2207_11741.IsUniversalGraphClass`, and `[Nontrivial]` witnesses
   (`diamondGraph`, `nestedSplitGraph (h := 2) (fun _ ↦ 1) (fun _ ↦ 1)`, `pathGraph 4`,
   `cycleGraph 4`, `twoK2Graph`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2207_11741`:

* `NestedSplitVert`, `nestedSplitGraph`, `isThresholdGraph_nestedSplitGraph`,
  `IsNestedSplitPartition`, `embedding_isNestedSplitPartition`, `IsNestedSplitGraph`,
  `iso_isNestedSplitGraph_iff`, `isNestedSplitGraph_compl`,
  `IsNestedSplitGraph.isThresholdGraph`, `IsThresholdConstructible.isNestedSplitGraph`,
  `IsNestedSplitGraph.exists_iso_nestedSplitGraph`,
  `isNestedSplitGraph_iff_exists_iso_nestedSplitGraph`
* `tfae_isThresholdGraph`, `isThresholdGraph_iff_isEmpty_c4_p4_twoK2`,
  `isThresholdGraph_iff_isThresholdConstructible`, `isThresholdGraph_iff_isNestedSplitGraph`,
  `isThresholdGraph_iff_forall_induce_isIsolated_or_isUniversalVertex`,
  `isThresholdGraph_iff_exists_iso_nestedSplitGraph`,
  `isThresholdGraph_iff_isCograph_and_isSplit`, `isThresholdGraph_sum_bot`,
  `isThresholdGraph_join_bot`, `isThresholdGraph_sum_bot_of_finite`,
  `isThresholdGraph_join_top_of_finite`, `IsThresholdConstructible.isThresholdGraph`
* `IsThresholdUniversalGraphClass`, `IsThresholdUniversalGraphClass.exists_embedding`,
  `IsUniversalGraphClass.isThresholdUniversalGraphClass`, `thresholdGraphClass`,
  `isThresholdUniversalGraphClass_thresholdGraphClass`,
  `not_isUniversalGraphClass_thresholdGraphClass`
* `isThresholdConstructible_diamondGraph`, `diamondGraphIsoNestedSplitGraph`,
  `isNestedSplitGraph_diamondGraph`, `multiLevel_nestedSplitGraph_witness`,
  `not_isThresholdConstructible_pathGraph_four`, `not_isNestedSplitGraph_pathGraph_four`,
  `isCograph_twoK2Graph_and_not_isThresholdGraph`,
  `not_isThresholdUniversalGraphClass_completeGraphs`,
  `not_isThresholdUniversalGraphClass_bipartiteGraphs`

## Source correspondence

`main.tex` (`arXiv:2207.11741v1`, Section 3), all in
`namespace Papers.arxiv_2207_11741`:
* Definition (split and nested split graphs, lines 259–271): `NestedSplitVert`, `nestedSplitGraph`,
  `IsNestedSplitPartition`, `IsNestedSplitGraph`
* Chvátal–Hammer theorem (lines 272–283): `tfae_isThresholdGraph`,
  `isThresholdGraph_iff_isEmpty_c4_p4_twoK2`, `isThresholdGraph_iff_isThresholdConstructible`,
  `isThresholdGraph_iff_isNestedSplitGraph`,
  `isThresholdGraph_iff_forall_induce_isIsolated_or_isUniversalVertex`,
  `isThresholdGraph_iff_exists_iso_nestedSplitGraph`, `isThresholdGraph_iff_isCograph_and_isSplit`
* Definition (`t`-universality, lines 291–293): `IsThresholdUniversalGraphClass`,
  `IsThresholdUniversalGraphClass.exists_embedding`,
  `IsUniversalGraphClass.isThresholdUniversalGraphClass`, `thresholdGraphClass`,
  `isThresholdUniversalGraphClass_thresholdGraphClass`

## Formalization Notes

* Line 274 of `main.tex` reads "the following three properties
  are equivalent" while listing four conditions `(a)`–`(d)`; all four (together with two
  equivalent finite characterizations) are included in
  `Papers.arxiv_2207_11741.tfae_isThresholdGraph`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2207_11741

open SimpleGraph

/-! ### 1. Nested Split Graphs (`NSG`) -/

section NestedSplitGraph

/-- Vertex type `(Σ i : Fin h, Fin (m i)) ⊕ (Σ j : Fin h, Fin (n j))` of `nestedSplitGraph m n`,
representing the `i`-th independent-set cell `U_i` (left) and `j`-th clique cell `V_j` (right). -/
abbrev NestedSplitVert {h : ℕ} (m n : Fin h → ℕ) : Type :=
  (Σ i : Fin h, Fin (m i)) ⊕ (Σ j : Fin h, Fin (n j))

/-- The **nested split graph** `nestedSplitGraph m n` (`NSG(m₁, …, mₕ; n₁, …, nₕ)` in `0`-indexed
form): left vertices `.inl ⟨i, a⟩` form an independent set, right vertices `.inr ⟨j, b⟩` form a
clique, and `.inl ⟨i, a⟩` is adjacent to `.inr ⟨j, b⟩` if and only if `j.val ≤ i.val`. -/
def nestedSplitGraph {h : ℕ} (m n : Fin h → ℕ) : SimpleGraph (NestedSplitVert m n) where
  Adj
    | .inl _, .inl _ => False
    | .inr v₁, .inr v₂ => v₁ ≠ v₂
    | .inl u, .inr v | .inr v, .inl u => v.1.val ≤ u.1.val
  symm := ⟨fun x y h ↦ by
    rcases x with u₁ | v₁ <;> rcases y with u₂ | v₂
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | v
    · exact h
    · exact h rfl⟩

/-- Definitional expansion of adjacency in `Papers.arxiv_2207_11741.nestedSplitGraph`. -/
lemma nestedSplitGraph_def {h : ℕ} (m n : Fin h → ℕ) :
    (nestedSplitGraph m n).Adj = fun x y ↦ match x, y with
      | .inl _, .inl _ => False
      | .inr v₁, .inr v₂ => v₁ ≠ v₂
      | .inl u, .inr v | .inr v, .inl u => v.1.val ≤ u.1.val := rfl

/-- Left vertices in `nestedSplitGraph m n` are never adjacent. -/
@[simp]
theorem not_nestedSplitGraph_adj_inl_inl {h : ℕ} {m n : Fin h → ℕ}
    (u₁ u₂ : Σ i : Fin h, Fin (m i)) :
    ¬ (nestedSplitGraph m n).Adj (.inl u₁) (.inl u₂) := id

/-- Right vertices in `nestedSplitGraph m n` are adjacent if and only if they are distinct. -/
@[simp, grind =]
theorem nestedSplitGraph_adj_inr_inr {h : ℕ} {m n : Fin h → ℕ}
    {v₁ v₂ : Σ j : Fin h, Fin (n j)} :
    (nestedSplitGraph m n).Adj (.inr v₁) (.inr v₂) ↔ v₁ ≠ v₂ := Iff.rfl

/-- A left vertex `.inl u` and a right vertex `.inr v` are adjacent in `nestedSplitGraph m n` if
and only if `v.1.val ≤ u.1.val`. -/
@[simp, grind =]
theorem nestedSplitGraph_adj_inl_inr {h : ℕ} {m n : Fin h → ℕ}
    {u : Σ i : Fin h, Fin (m i)} {v : Σ j : Fin h, Fin (n j)} :
    (nestedSplitGraph m n).Adj (.inl u) (.inr v) ↔ v.1.val ≤ u.1.val := Iff.rfl

/-- A right vertex `.inr v` and a left vertex `.inl u` are adjacent in `nestedSplitGraph m n` if
and only if `v.1.val ≤ u.1.val`. -/
@[simp, grind =]
theorem nestedSplitGraph_adj_inr_inl {h : ℕ} {m n : Fin h → ℕ}
    {v : Σ j : Fin h, Fin (n j)} {u : Σ i : Fin h, Fin (m i)} :
    (nestedSplitGraph m n).Adj (.inr v) (.inl u) ↔ v.1.val ≤ u.1.val := Iff.rfl

/-- Decidable adjacency instance for `Papers.arxiv_2207_11741.nestedSplitGraph`. -/
instance instDecidableRelNestedSplitGraphAdj {h : ℕ} (m n : Fin h → ℕ) :
    DecidableRel (nestedSplitGraph m n).Adj
  | .inl _, .inl _ => isFalse id
  | .inr v₁, .inr v₂ => inferInstanceAs (Decidable (v₁ ≠ v₂))
  | .inl u, .inr v | .inr v, .inl u => inferInstanceAs (Decidable (v.1.val ≤ u.1.val))

/-- Vertex count of `nestedSplitGraph m n`: `(∑ i, m i) + ∑ j, n j`. -/
theorem card_nestedSplitVert {h : ℕ} (m n : Fin h → ℕ) :
    Fintype.card (NestedSplitVert m n) = (∑ i : Fin h, m i) + ∑ j : Fin h, n j := by
  simp [NestedSplitVert]

/-- Every `nestedSplitGraph m n` is a natural-number weighted threshold graph with weights
`i` on `U_i`, `2 * h + 1 - j` on `V_j`, and threshold `2 * h`. -/
theorem nestedSplitGraph_eq_weightedThresholdGraph {h : ℕ} (m n : Fin h → ℕ) :
    nestedSplitGraph m n =
      weightedThresholdGraph
        (fun x : NestedSplitVert m n ↦ match x with
          | .inl u => u.1.val
          | .inr v => 2 * h + 1 - v.1.val)
        (2 * h) := by
  ext x y
  rw [weightedThresholdGraph_adj]
  rcases x with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
  · have hi₁ : i₁.val < h := i₁.isLt
    have hi₂ : i₂.val < h := i₂.isLt
    simp only [not_nestedSplitGraph_adj_inl_inl, ne_eq, false_iff, not_and, not_lt]
    intro _; omega
  · have hj₂ : j₂.val < h := j₂.isLt
    simp only [nestedSplitGraph_adj_inl_inr, ne_eq, Sum.inl_ne_inr, not_false_eq_true, true_and]
    omega
  · have hj₁ : j₁.val < h := j₁.isLt
    simp only [nestedSplitGraph_adj_inr_inl, ne_eq, Sum.inr_ne_inl, not_false_eq_true, true_and]
    omega
  · have hj₁ : j₁.val < h := j₁.isLt
    have hj₂ : j₂.val < h := j₂.isLt
    simp only [nestedSplitGraph_adj_inr_inr, ne_eq, Sum.inr.injEq, iff_self_and]
    intro _; omega

/-- Every canonical nested split graph `nestedSplitGraph m n` is a threshold graph. -/
theorem isThresholdGraph_nestedSplitGraph {h : ℕ} (m n : Fin h → ℕ) :
    (nestedSplitGraph m n).IsThresholdGraph := by
  rw [nestedSplitGraph_eq_weightedThresholdGraph]
  exact isThresholdGraph_weightedThresholdGraph_nat _ _

section NestedSplitPartitionDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An `h`-level **nested split partition** of `G : SimpleGraph V` consists of pairwise disjoint
`h`-cell families `Ucell, Vcell : Fin h → Set V` such that `(⋃ j, Vcell j, ⋃ i, Ucell i)` is a
split partition of `G` (clique `⋃ j, Vcell j` and independent set `⋃ i, Ucell i`), and `u ∈ Ucell i`
is adjacent to `v ∈ Vcell j` if and only if `j.val ≤ i.val`. -/
def IsNestedSplitPartition (G : SimpleGraph V) {h : ℕ} (Ucell Vcell : Fin h → Set V) : Prop :=
  (Pairwise fun i₁ i₂ ↦ Disjoint (Ucell i₁) (Ucell i₂)) ∧
  (Pairwise fun j₁ j₂ ↦ Disjoint (Vcell j₁) (Vcell j₂)) ∧
  G.IsSplitPartition (⋃ j, Vcell j) (⋃ i, Ucell i) ∧
  ∀ ⦃i j : Fin h⦄ ⦃u v : V⦄, u ∈ Ucell i → v ∈ Vcell j → (G.Adj u v ↔ j.val ≤ i.val)

/-- Definitional expansion of `Papers.arxiv_2207_11741.IsNestedSplitPartition`. -/
lemma isNestedSplitPartition_def (G : SimpleGraph V) {h : ℕ} (Ucell Vcell : Fin h → Set V) :
    IsNestedSplitPartition G Ucell Vcell =
      ((Pairwise fun i₁ i₂ ↦ Disjoint (Ucell i₁) (Ucell i₂)) ∧
        (Pairwise fun j₁ j₂ ↦ Disjoint (Vcell j₁) (Vcell j₂)) ∧
        G.IsSplitPartition (⋃ j, Vcell j) (⋃ i, Ucell i) ∧
        ∀ ⦃i j : Fin h⦄ ⦃u v : V⦄, u ∈ Ucell i → v ∈ Vcell j → (G.Adj u v ↔ j.val ≤ i.val)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2207_11741.IsNestedSplitPartition`. -/
@[simp, grind =]
theorem isNestedSplitPartition_iff {h : ℕ} {Ucell Vcell : Fin h → Set V} :
    IsNestedSplitPartition G Ucell Vcell ↔
      (Pairwise fun i₁ i₂ ↦ Disjoint (Ucell i₁) (Ucell i₂)) ∧
        (Pairwise fun j₁ j₂ ↦ Disjoint (Vcell j₁) (Vcell j₂)) ∧
        G.IsSplitPartition (⋃ j, Vcell j) (⋃ i, Ucell i) ∧
        ∀ ⦃i j : Fin h⦄ ⦃u v : V⦄, u ∈ Ucell i → v ∈ Vcell j → (G.Adj u v ↔ j.val ≤ i.val) :=
  Iff.rfl

/-- The independent cells `Ucell` of a nested split partition are pairwise disjoint. -/
theorem IsNestedSplitPartition.pairwise_disjoint_left {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) :
    Pairwise fun i₁ i₂ ↦ Disjoint (Ucell i₁) (Ucell i₂) :=
  hpart.1

/-- The clique cells `Vcell` of a nested split partition are pairwise disjoint. -/
theorem IsNestedSplitPartition.pairwise_disjoint_right {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) :
    Pairwise fun j₁ j₂ ↦ Disjoint (Vcell j₁) (Vcell j₂) :=
  hpart.2.1

/-- The unions `(⋃ j, Vcell j, ⋃ i, Ucell i)` of a nested split partition form a split partition
of `G`. -/
theorem IsNestedSplitPartition.isSplitPartition {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) :
    G.IsSplitPartition (⋃ j, Vcell j) (⋃ i, Ucell i) :=
  hpart.2.2.1

/-- Cross-adjacency characterization of a nested split partition: `u ∈ Ucell i` and `v ∈ Vcell j`
are adjacent in `G` if and only if `j.val ≤ i.val`. -/
theorem IsNestedSplitPartition.adj_iff {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) {i j : Fin h} {u v : V}
    (hu : u ∈ Ucell i) (hv : v ∈ Vcell j) : G.Adj u v ↔ j.val ≤ i.val :=
  hpart.2.2.2 hu hv

/-- Every vertex belongs to either some `Ucell i` or some `Vcell j` in a nested split partition. -/
theorem IsNestedSplitPartition.exists_mem {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) (x : V) :
    (∃ i : Fin h, x ∈ Ucell i) ∨ (∃ j : Fin h, x ∈ Vcell j) := by
  rcases hpart.isSplitPartition.mem_or_mem x with hv | hu
  · exact Or.inr (Set.mem_iUnion.mp hv)
  · exact Or.inl (Set.mem_iUnion.mp hu)

/-- A nested split partition on a nonempty vertex type has `0 < h`. -/
theorem IsNestedSplitPartition.pos_of_nonempty [Nonempty V] {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) : 0 < h := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rcases hpart.exists_mem x with ⟨i, _⟩ | ⟨j, _⟩
  · exact Nat.pos_of_ne_zero (Fin.pos i).ne'
  · exact Nat.pos_of_ne_zero (Fin.pos j).ne'

/-- Pulling back a nested split partition along an induced graph embedding `f : H ↪g G` yields a
nested split partition of `H`. -/
theorem embedding_isNestedSplitPartition (f : H ↪g G) {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) :
    IsNestedSplitPartition H (fun i ↦ f ⁻¹' Ucell i) (fun j ↦ f ⁻¹' Vcell j) := by
  refine ⟨fun i₁ i₂ hne ↦ (hpart.1 hne).preimage f, fun j₁ j₂ hne ↦ (hpart.2.1 hne).preimage f,
    ?_, fun i j u v hu hv ↦ ?_⟩
  · rw [← Set.preimage_iUnion, ← Set.preimage_iUnion]
    exact f.isSplitPartition hpart.isSplitPartition
  · rw [← f.map_adj_iff]
    exact hpart.adj_iff hu hv

/-- Shifting and reversing roles of cells turns an `h`-level nested split partition of `G` into
an `(h + 1)`-level nested split partition of `Gᶜ`. -/
theorem IsNestedSplitPartition.compl {h : ℕ} {Ucell Vcell : Fin h → Set V}
    (hpart : IsNestedSplitPartition G Ucell Vcell) :
    IsNestedSplitPartition Gᶜ
      (fun l : Fin (h + 1) ↦ Fin.lastCases ∅ Vcell l)
      (fun k : Fin (h + 1) ↦ Fin.cases ∅ Ucell k) := by
  let U' : Fin (h + 1) → Set V := Fin.lastCases ∅ Vcell
  let V' : Fin (h + 1) → Set V := Fin.cases ∅ Ucell
  have hU'_disj : Pairwise fun l₁ l₂ ↦ Disjoint (U' l₁) (U' l₂) := fun l₁ l₂ hne ↦ by
    induction l₁ using Fin.lastCases with
    | last => simp [U']
    | cast j₁ => induction l₂ using Fin.lastCases with
      | last => simp [U']
      | cast j₂ => simpa [U'] using hpart.2.1 (fun heq ↦ hne (congrArg Fin.castSucc heq))
  have hV'_disj : Pairwise fun k₁ k₂ ↦ Disjoint (V' k₁) (V' k₂) := fun k₁ k₂ hne ↦ by
    induction k₁ using Fin.cases with
    | zero => simp [V']
    | succ i₁ => induction k₂ using Fin.cases with
      | zero => simp [V']
      | succ i₂ => simpa [V'] using hpart.1 (fun heq ↦ hne (congrArg Fin.succ heq))
  have hUnionU : (⋃ l : Fin (h + 1), U' l) = ⋃ j : Fin h, Vcell j := by
    ext x; simp only [Set.mem_iUnion, U']
    refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simpa using hj⟩⟩
    induction l using Fin.lastCases with
    | last => simp at hl
    | cast j => exact ⟨j, by simpa using hl⟩
  have hUnionV : (⋃ k : Fin (h + 1), V' k) = ⋃ i : Fin h, Ucell i := by
    ext x; simp only [Set.mem_iUnion, V']
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.succ, by simpa using hi⟩⟩
    induction k using Fin.cases with
    | zero => simp at hk
    | succ i => exact ⟨i, by simpa using hk⟩
  refine ⟨hU'_disj, hV'_disj, hUnionU ▸ hUnionV ▸ hpart.isSplitPartition.compl,
    fun l k v u hv hu ↦ ?_⟩
  induction l using Fin.lastCases with
  | last => simp at hv
  | cast j => induction k using Fin.cases with
    | zero => simp at hu
    | succ i =>
      simp only [Fin.lastCases_castSucc, Fin.cases_succ, Fin.val_succ,
        Fin.val_castSucc] at hv hu ⊢
      have hne : v ≠ u := fun heq ↦ Set.disjoint_left.mp hpart.isSplitPartition.disjoint
        (Set.mem_iUnion.mpr ⟨j, hv⟩) (heq ▸ Set.mem_iUnion.mpr ⟨i, hu⟩)
      rw [compl_adj, and_iff_right hne, adj_comm, hpart.adj_iff hu hv]
      omega

/-- A simple graph `G : SimpleGraph V` is a **nested split graph** if it admits a nested split
partition `IsNestedSplitPartition G Ucell Vcell` for some `h : ℕ`. -/
def IsNestedSplitGraph (G : SimpleGraph V) : Prop :=
  ∃ (h : ℕ) (Ucell Vcell : Fin h → Set V), IsNestedSplitPartition G Ucell Vcell

/-- Definitional expansion of `Papers.arxiv_2207_11741.IsNestedSplitGraph`. -/
lemma isNestedSplitGraph_def (G : SimpleGraph V) :
    IsNestedSplitGraph G =
      ∃ (h : ℕ) (Ucell Vcell : Fin h → Set V), IsNestedSplitPartition G Ucell Vcell := rfl

/-- Logical characterization of `Papers.arxiv_2207_11741.IsNestedSplitGraph`. -/
@[grind =]
theorem isNestedSplitGraph_iff :
    IsNestedSplitGraph G ↔
      ∃ (h : ℕ) (Ucell Vcell : Fin h → Set V), IsNestedSplitPartition G Ucell Vcell := Iff.rfl

/-- Every canonical nested split graph `nestedSplitGraph m n` is a nested split graph. -/
theorem isNestedSplitGraph_nestedSplitGraph {h : ℕ} (m n : Fin h → ℕ) :
    IsNestedSplitGraph (nestedSplitGraph m n) := by
  let Ucell : Fin h → Set (NestedSplitVert m n) :=
    fun i ↦ {x | ∃ a : Fin (m i), x = .inl ⟨i, a⟩}
  let Vcell : Fin h → Set (NestedSplitVert m n) :=
    fun j ↦ {x | ∃ b : Fin (n j), x = .inr ⟨j, b⟩}
  refine ⟨h, Ucell, Vcell, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨a₁, rfl⟩ ⟨a₂, heq⟩
    exact hne (congrArg Sigma.fst (Sum.inl.inj heq))
  · intro j₁ j₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨b₁, rfl⟩ ⟨b₂, heq⟩
    exact hne (congrArg Sigma.fst (Sum.inr.inj heq))
  · refine ⟨Set.disjoint_left.mpr ?_, Set.eq_univ_iff_forall.mpr ?_, ?_, ?_⟩
    · rintro x hxV hxU
      rw [Set.mem_iUnion] at hxV hxU
      rcases hxV with ⟨j, b, rfl⟩
      rcases hxU with ⟨i, a, heq⟩
      cases heq
    · rintro (⟨i, a⟩ | ⟨j, b⟩)
      · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, a, rfl⟩)
      · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨j, b, rfl⟩)
    · rintro x hx y hy hxy
      rw [Set.mem_iUnion] at hx hy
      rcases hx with ⟨j₁, b₁, rfl⟩
      rcases hy with ⟨j₂, b₂, rfl⟩
      exact Sum.inr_injective.ne_iff.mp hxy
    · rintro x hx y hy hxy
      rw [Set.mem_iUnion] at hx hy
      rcases hx with ⟨i₁, a₁, rfl⟩
      rcases hy with ⟨i₂, a₂, rfl⟩
      exact not_nestedSplitGraph_adj_inl_inl _ _
  · rintro i j u v ⟨a, rfl⟩ ⟨b, rfl⟩
    exact nestedSplitGraph_adj_inl_inr

/-- Pulling back along an induced graph embedding `f : H ↪g G` preserves
`Papers.arxiv_2207_11741.IsNestedSplitGraph`. -/
theorem IsNestedSplitGraph.comap (f : H ↪g G) (hG : IsNestedSplitGraph G) :
    IsNestedSplitGraph H := by
  obtain ⟨h, Ucell, Vcell, hpart⟩ := hG
  exact ⟨h, fun i ↦ f ⁻¹' Ucell i, fun j ↦ f ⁻¹' Vcell j,
    embedding_isNestedSplitPartition f hpart⟩

/-- Every induced subgraph of a nested split graph is a nested split graph. -/
theorem IsNestedSplitGraph.induce (hG : IsNestedSplitGraph G) (S : Set V) :
    IsNestedSplitGraph (G.induce S) :=
  hG.comap (Embedding.induce S)

/-- Graph isomorphisms preserve and reflect `Papers.arxiv_2207_11741.IsNestedSplitGraph`. -/
theorem iso_isNestedSplitGraph_iff (e : G ≃g H) :
    IsNestedSplitGraph G ↔ IsNestedSplitGraph H :=
  ⟨fun hG ↦ hG.comap e.symm.toEmbedding, fun hH ↦ hH.comap e.toEmbedding⟩

/-- Every nested split graph is a split graph. -/
theorem IsNestedSplitGraph.isSplit (hG : IsNestedSplitGraph G) : G.IsSplit := by
  obtain ⟨h, Ucell, Vcell, hpart⟩ := hG
  exact ⟨⋃ j, Vcell j, ⋃ i, Ucell i, hpart.isSplitPartition⟩

/-- The complement `Gᶜ` of any nested split graph `G` is a nested split graph. -/
theorem IsNestedSplitGraph.compl (hG : IsNestedSplitGraph G) : IsNestedSplitGraph Gᶜ := by
  obtain ⟨h, Ucell, Vcell, hpart⟩ := hG
  exact ⟨h + 1, _, _, hpart.compl⟩

/-- A graph's complement `Gᶜ` is a nested split graph if and only if `G` is a nested split
graph. -/
@[simp]
theorem isNestedSplitGraph_compl : IsNestedSplitGraph Gᶜ ↔ IsNestedSplitGraph G :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsNestedSplitGraph.compl⟩

/-- Every nested split graph (on an arbitrary, possibly infinite, vertex type) is a threshold
graph. -/
theorem IsNestedSplitGraph.isThresholdGraph (hG : IsNestedSplitGraph G) : G.IsThresholdGraph := by
  obtain ⟨h, Ucell, Vcell, hpart⟩ := hG
  classical
  let w : V → ℕ := fun x ↦
    if hx : ∃ i : Fin h, x ∈ Ucell i then (Classical.choose hx).val
    else 2 * h + 1 - (Classical.choose ((hpart.exists_mem x).resolve_left hx)).val
  have hw_U : ∀ {i : Fin h} {x : V}, x ∈ Ucell i → w x = i.val := by
    intro i x hx
    dsimp only [w]
    split_ifs with hex
    · have hi_eq : Classical.choose hex = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hpart.pairwise_disjoint_left hne) (Classical.choose_spec hex)
          hx
      rw [hi_eq]
    · exact absurd ⟨i, hx⟩ hex
  have hw_V : ∀ {j : Fin h} {x : V}, x ∈ Vcell j → w x = 2 * h + 1 - j.val := by
    intro j x hx
    dsimp only [w]
    split_ifs with hex
    · obtain ⟨i, hxi⟩ := hex
      exact absurd (Set.mem_iUnion.mpr ⟨i, hxi⟩)
        (Set.disjoint_left.mp hpart.isSplitPartition.disjoint (Set.mem_iUnion.mpr ⟨j, hx⟩))
    · have hj_eq : Classical.choose ((hpart.exists_mem x).resolve_left hex) = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hpart.pairwise_disjoint_right hne)
          (Classical.choose_spec ((hpart.exists_mem x).resolve_left hex)) hx
      rw [hj_eq]
  refine isThresholdGraph_of_adj_iff_le_add_nat w (2 * h + 1) fun {x y} hxy ↦ ?_
  rcases hpart.exists_mem x with ⟨i₁, hxU⟩ | ⟨j₁, hxV⟩ <;>
    rcases hpart.exists_mem y with ⟨i₂, hyU⟩ | ⟨j₂, hyV⟩
  · have hnadj : ¬ G.Adj x y :=
      hpart.isSplitPartition.isIndepSet (Set.mem_iUnion.mpr ⟨i₁, hxU⟩)
        (Set.mem_iUnion.mpr ⟨i₂, hyU⟩) hxy
    have hw1 := hw_U hxU; have hw2 := hw_U hyU
    have hi₁ : i₁.val < h := i₁.isLt; have hi₂ : i₂.val < h := i₂.isLt
    exact iff_of_false hnadj (by omega)
  · rw [hpart.adj_iff hxU hyV, hw_U hxU, hw_V hyV]
    have hj₂ : j₂.val < h := j₂.isLt
    omega
  · rw [adj_comm, hpart.adj_iff hyU hxV, hw_V hxV, hw_U hyU]
    have hj₁ : j₁.val < h := j₁.isLt
    omega
  · have hadj : G.Adj x y :=
      hpart.isSplitPartition.isClique (Set.mem_iUnion.mpr ⟨j₁, hxV⟩)
        (Set.mem_iUnion.mpr ⟨j₂, hyV⟩) hxy
    have hw1 := hw_V hxV; have hw2 := hw_V hyV
    have hj₁ : j₁.val < h := j₁.isLt; have hj₂ : j₂.val < h := j₂.isLt
    exact iff_of_true hadj (by omega)

private lemma pairwise_disjoint_cases_inl {h : ℕ} {f : Fin h → Set V}
    (hf : Pairwise fun i₁ i₂ ↦ Disjoint (f i₁) (f i₂)) (S : Set (V ⊕ PUnit.{u + 1}))
    (hS : ∀ x ∈ S, ∀ v : V, x ≠ Sum.inl v) :
    let g : Fin (h + 1) → Set (V ⊕ PUnit.{u + 1}) := Fin.cases S fun i ↦ Sum.inl '' f i
    Pairwise fun i₁ i₂ ↦ Disjoint (g i₁) (g i₂) := by
  intro g i₁ i₂ hne
  induction i₁ using Fin.cases with
  | zero =>
    induction i₂ using Fin.cases with
    | zero => exact absurd rfl hne
    | succ k₂ =>
      rw [Set.disjoint_left]
      rintro _ hx ⟨v, _, rfl⟩
      exact hS (Sum.inl v) hx v rfl
  | succ k₁ =>
    induction i₂ using Fin.cases with
    | zero =>
      rw [Set.disjoint_right]
      rintro _ hx ⟨v, _, rfl⟩
      exact hS (Sum.inl v) hx v rfl
    | succ k₂ =>
      have hne' : k₁ ≠ k₂ := fun heq ↦ hne (congrArg Fin.succ heq)
      simpa [g, Set.disjoint_image_iff Sum.inl_injective] using hf hne'

private lemma iUnion_cases_inl {h : ℕ} (f : Fin h → Set V)
    (S : Set (V ⊕ PUnit.{u + 1})) :
    let g : Fin (h + 1) → Set (V ⊕ PUnit.{u + 1}) := Fin.cases S fun j ↦ Sum.inl '' f j
    (⋃ i : Fin (h + 1), g i) = S ∪ Sum.inl '' (⋃ j : Fin h, f j) := by
  intro g
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact Or.inl hi
    | succ k =>
      rcases hi with ⟨v, hv, rfl⟩
      exact Or.inr ⟨v, ⟨k, hv⟩, rfl⟩
  · rintro (hx | ⟨v, ⟨k, hk⟩, rfl⟩)
    · exact ⟨0, hx⟩
    · exact ⟨k.succ, v, hk, rfl⟩

/-- Adding an isolated vertex preserves `Papers.arxiv_2207_11741.IsNestedSplitGraph`. -/
theorem IsNestedSplitGraph.addIsolated {V : Type u} {G : SimpleGraph V}
    (hG : IsNestedSplitGraph G) :
    IsNestedSplitGraph (G ⊕g (⊥ : SimpleGraph PUnit.{u + 1})) := by
  obtain ⟨h, Ucell, Vcell, hpart⟩ := hG
  let U' : Fin (h + 1) → Set (V ⊕ PUnit.{u + 1}) :=
    Fin.cases {Sum.inr PUnit.unit} (fun i ↦ Sum.inl '' Ucell i)
  let V' : Fin (h + 1) → Set (V ⊕ PUnit.{u + 1}) :=
    Fin.cases ∅ (fun j ↦ Sum.inl '' Vcell j)
  refine ⟨h + 1, U', V',
    pairwise_disjoint_cases_inl hpart.pairwise_disjoint_left _
      (fun _ hx _ heq ↦ by rw [hx] at heq; cases heq),
    pairwise_disjoint_cases_inl hpart.pairwise_disjoint_right _ (fun _ hx ↦ False.elim hx),
    ?_, fun i j u v hu hv ↦ ?_⟩
  · rw [iUnion_cases_inl Vcell ∅, iUnion_cases_inl Ucell {Sum.inr PUnit.unit}, Set.empty_union]
    refine ⟨Set.disjoint_left.mpr ?_, Set.eq_univ_iff_forall.mpr ?_, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ (heq | ⟨u, hu, heq⟩)
      · cases heq
      · exact Set.disjoint_left.mp hpart.isSplitPartition.disjoint hv (Sum.inl.inj heq ▸ hu)
    · rintro (x | ⟨⟨⟩⟩)
      · rcases hpart.isSplitPartition.mem_or_mem x with hxV | hxU
        · exact Or.inl ⟨x, hxV, rfl⟩
        · exact Or.inr (Or.inr ⟨x, hxU, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hne
      exact hpart.isSplitPartition.isClique hv₁ hv₂ (Sum.inl_injective.ne_iff.mp hne)
    · rintro _ (rfl | ⟨u₁, hu₁, rfl⟩) _ (rfl | ⟨u₂, hu₂, rfl⟩) hne hadj
      · exact hne rfl
      · simp at hadj
      · simp at hadj
      · exact hpart.isSplitPartition.isIndepSet hu₁ hu₂
          (Sum.inl_injective.ne_iff.mp hne) hadj
  · induction j using Fin.cases with
    | zero => simp [V'] at hv
    | succ k =>
      rcases hv with ⟨v₀, hv₀, rfl⟩
      induction i using Fin.cases with
      | zero =>
        simp only [U', Fin.cases_zero, Set.mem_singleton_iff] at hu
        subst hu; simp
      | succ l =>
        rcases hu with ⟨u₀, hu₀, rfl⟩
        simp only [sum_adj_inl, Fin.val_succ, add_le_add_iff_right]
        exact hpart.adj_iff hu₀ hv₀

private lemma compl_bot_punit :
    ((⊥ : SimpleGraph PUnit.{u + 1})ᶜ : SimpleGraph PUnit.{u + 1}) = ⊥ := by
  ext x y; simp [Subsingleton.elim x y]

/-- Adding a universal vertex preserves `Papers.arxiv_2207_11741.IsNestedSplitGraph`. -/
theorem IsNestedSplitGraph.addUniversal {V : Type u} {G : SimpleGraph V}
    (hG : IsNestedSplitGraph G) :
    IsNestedSplitGraph (G.join (⊥ : SimpleGraph PUnit.{u + 1})) := by
  rw [← isNestedSplitGraph_compl, compl_join_eq_sum_compl, compl_bot_punit]
  exact hG.compl.addIsolated

/-- Every threshold-constructible graph is a nested split graph. -/
theorem IsThresholdConstructible.isNestedSplitGraph {V : Type u} {G : SimpleGraph V}
    (h : IsThresholdConstructible G) : IsNestedSplitGraph G := by
  induction h with
  | of_isEmpty G =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, ?_,
      fun i ↦ Fin.elim0 i⟩
    refine ⟨Set.disjoint_left.mpr fun _ hx ↦ by simp at hx, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · ext x; exact IsEmpty.elim inferInstance x
    · simp at hx
    · simp at hx
  | addIsolated _ _ ih => exact ih.addIsolated
  | addUniversal _ _ ih => exact ih.addUniversal
  | of_iso e _ ih => exact (iso_isNestedSplitGraph_iff e).mp ih

private lemma sigma_fin_ext {h : ℕ} {f : Fin h → ℕ} {U : Fin h → Set V}
    (eU : ∀ i : Fin h, U i ≃ Fin (f i)) {i i' : Fin h} {a : Fin (f i)}
    (hi' : i' = i) (hmem : ((eU i).symm a).1 ∈ U i') :
    (⟨i', eU i' ⟨((eU i).symm a).1, hmem⟩⟩ : Σ k, Fin (f k)) = ⟨i, a⟩ := by
  subst hi'
  have hsub : (⟨((eU i').symm a).1, hmem⟩ : U i') = (eU i').symm a := Subtype.ext rfl
  rw [hsub, Equiv.apply_symm_apply]

/-- Every finite nested split graph is isomorphic to a canonical `nestedSplitGraph m n`. -/
theorem IsNestedSplitGraph.exists_iso_nestedSplitGraph [Finite V] (hG : IsNestedSplitGraph G) :
    ∃ (h : ℕ) (m n : Fin h → ℕ), Nonempty (G ≃g nestedSplitGraph m n) := by
  classical
  obtain ⟨h, Ucell, Vcell, hpart⟩ := hG
  let m : Fin h → ℕ := fun i ↦ Nat.card (Ucell i)
  let n : Fin h → ℕ := fun j ↦ Nat.card (Vcell j)
  let eU : ∀ i : Fin h, Ucell i ≃ Fin (m i) := fun i ↦ Finite.equivFin (Ucell i)
  let eV : ∀ j : Fin h, Vcell j ≃ Fin (n j) := fun j ↦ Finite.equivFin (Vcell j)
  let toV : NestedSplitVert m n → V :=
    Sum.elim (fun ⟨i, a⟩ ↦ ((eU i).symm a).1) (fun ⟨j, b⟩ ↦ ((eV j).symm b).1)
  let fromV : V → NestedSplitVert m n := fun x ↦
    if hx : ∃ i : Fin h, x ∈ Ucell i then
      let i := Classical.choose hx
      .inl ⟨i, eU i ⟨x, Classical.choose_spec hx⟩⟩
    else
      let j := Classical.choose ((hpart.exists_mem x).resolve_left hx)
      .inr ⟨j, eV j ⟨x, Classical.choose_spec ((hpart.exists_mem x).resolve_left hx)⟩⟩
  have hleft : ∀ z, fromV (toV z) = z := by
    rintro (⟨i, a⟩ | ⟨j, b⟩)
    · dsimp only [toV, Sum.elim_inl, fromV]
      split_ifs with hex
      · have hi_eq : Classical.choose hex = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hpart.pairwise_disjoint_left hne) (Classical.choose_spec hex)
            ((eU i).symm a).2
        exact congrArg Sum.inl (sigma_fin_ext eU hi_eq (Classical.choose_spec hex))
      · exact absurd ⟨i, ((eU i).symm a).2⟩ hex
    · dsimp only [toV, Sum.elim_inr, fromV]
      split_ifs with hex
      · obtain ⟨i, hi⟩ := hex
        exact absurd (Set.mem_iUnion.mpr ⟨i, hi⟩)
          (Set.disjoint_left.mp hpart.isSplitPartition.disjoint
            (Set.mem_iUnion.mpr ⟨j, ((eV j).symm b).2⟩))
      · have hj_eq :
            Classical.choose ((hpart.exists_mem ((eV j).symm b).1).resolve_left hex) = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hpart.pairwise_disjoint_right hne)
            (Classical.choose_spec ((hpart.exists_mem ((eV j).symm b).1).resolve_left hex))
            ((eV j).symm b).2
        exact congrArg Sum.inr (sigma_fin_ext eV hj_eq _)
  have hright : ∀ x, toV (fromV x) = x := fun x ↦ by
    dsimp only [fromV]
    split_ifs with hx <;> simp [toV]
  let eqv : NestedSplitVert m n ≃ V := ⟨toV, fromV, hleft, hright⟩
  let iso : nestedSplitGraph m n ≃g G :=
    { toEquiv := eqv
      map_rel_iff' {z₁ z₂} := by
        rcases z₁ with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases z₂ with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
        · simp only [eqv, Equiv.coe_fn_mk, toV, Sum.elim_inl, not_nestedSplitGraph_adj_inl_inl,
            iff_false]
          intro hadj
          exact hpart.isSplitPartition.isIndepSet
            (Set.mem_iUnion.mpr ⟨i₁, ((eU i₁).symm a₁).2⟩)
            (Set.mem_iUnion.mpr ⟨i₂, ((eU i₂).symm a₂).2⟩) hadj.ne hadj
        · simp only [eqv, Equiv.coe_fn_mk, toV, Sum.elim_inl, Sum.elim_inr,
            nestedSplitGraph_adj_inl_inr]
          exact hpart.adj_iff ((eU i₁).symm a₁).2 ((eV j₂).symm b₂).2
        · simp only [eqv, Equiv.coe_fn_mk, toV, Sum.elim_inr, Sum.elim_inl,
            nestedSplitGraph_adj_inr_inl]
          rw [adj_comm]
          exact hpart.adj_iff ((eU i₂).symm a₂).2 ((eV j₁).symm b₁).2
        · simp only [eqv, Equiv.coe_fn_mk, toV, Sum.elim_inr, nestedSplitGraph_adj_inr_inr]
          have hne_iff : ((eV j₁).symm b₁).1 ≠ ((eV j₂).symm b₂).1 ↔
              (⟨j₁, b₁⟩ : Σ j, Fin (n j)) ≠ ⟨j₂, b₂⟩ := by
            have := eqv.injective.ne_iff (x := .inr ⟨j₁, b₁⟩) (y := .inr ⟨j₂, b₂⟩)
            simpa [eqv, toV] using this
          refine ⟨fun hadj ↦ hne_iff.mp hadj.ne, fun hne ↦ ?_⟩
          exact hpart.isSplitPartition.isClique
            (Set.mem_iUnion.mpr ⟨j₁, ((eV j₁).symm b₁).2⟩)
            (Set.mem_iUnion.mpr ⟨j₂, ((eV j₂).symm b₂).2⟩) (hne_iff.mpr hne) }
  exact ⟨h, m, n, ⟨iso.symm⟩⟩

/-- A finite graph is a nested split graph if and only if it is isomorphic to
`nestedSplitGraph m n` for some level count `h : ℕ` and cell sizes `m n : Fin h → ℕ`. -/
theorem isNestedSplitGraph_iff_exists_iso_nestedSplitGraph [Finite V] :
    IsNestedSplitGraph G ↔ ∃ (h : ℕ) (m n : Fin h → ℕ), Nonempty (G ≃g nestedSplitGraph m n) :=
  ⟨IsNestedSplitGraph.exists_iso_nestedSplitGraph, fun ⟨_, m, n, ⟨e⟩⟩ ↦
    (iso_isNestedSplitGraph_iff e).mpr (isNestedSplitGraph_nestedSplitGraph m n)⟩

end NestedSplitPartitionDefs

end NestedSplitGraph

/-! ### 2. Chvátal–Hammer Equivalence Theorem -/

section ChvatalHammerEquivalence

/-- **Chvátal–Hammer Theorem**: for a simple graph `G` on a finite vertex type `V`, the following
six characterizations are equivalent:
1. `G` is a real-weighted threshold graph (`G.IsThresholdGraph`);
2. `G` avoids induced copies of `C₄`, `P₄`, and `2K₂`;
3. `G` is inductively constructible from empty graphs by adding isolated or universal vertices;
4. `G` admits an `h`-level nested split partition (`IsNestedSplitGraph G`);
5. every nonempty induced subgraph of `G` has an isolated vertex or a universal vertex;
6. `G` is isomorphic to `nestedSplitGraph m n` for some `h` and `m, n : Fin h → ℕ`. -/
theorem tfae_isThresholdGraph {V : Type u} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsThresholdGraph,
      IsEmpty (cycleGraph 4 ↪g G) ∧ G.IsCograph ∧ IsEmpty (twoK2Graph ↪g G),
      IsThresholdConstructible G,
      IsNestedSplitGraph G,
      ∀ S : Set V, S.Nonempty →
        ∃ v : S, (G.induce S).IsIsolated v ∨ IsUniversalVertex (G.induce S) v,
      ∃ (h : ℕ) (m n : Fin h → ℕ), Nonempty (G ≃g nestedSplitGraph m n)] := by
  tfae_have 1 → 2 := isEmpty_forbidden_of_isThresholdGraph
  tfae_have 2 → 5 := fun ⟨hC4, hP4, h2K2⟩ _ hS ↦
    exists_induce_isIsolated_or_isUniversalVertex_of_isEmpty_forbidden hC4 hP4 h2K2 hS
  tfae_have 5 → 3 := isThresholdConstructible_of_forall_induce_isIsolated_or_isUniversalVertex
  tfae_have 3 → 4 := IsThresholdConstructible.isNestedSplitGraph
  tfae_have 4 → 1 := IsNestedSplitGraph.isThresholdGraph
  tfae_have 4 ↔ 6 := isNestedSplitGraph_iff_exists_iso_nestedSplitGraph
  tfae_finish

section PairwiseEquivalences

variable {V : Type u} [Finite V] {G : SimpleGraph V}

/-- A finite simple graph is a threshold graph if and only if it is `{C₄, P₄, 2K₂}`-free. -/
theorem isThresholdGraph_iff_isEmpty_c4_p4_twoK2 :
    G.IsThresholdGraph ↔ IsEmpty (cycleGraph 4 ↪g G) ∧ G.IsCograph ∧ IsEmpty (twoK2Graph ↪g G) :=
  (tfae_isThresholdGraph G).out 1 2

/-- A finite simple graph is a threshold graph if and only if it is inductively constructible from
empty graphs by adding isolated or universal vertices. -/
theorem isThresholdGraph_iff_isThresholdConstructible :
    G.IsThresholdGraph ↔ IsThresholdConstructible G :=
  (tfae_isThresholdGraph G).out 1 3

/-- A finite simple graph is a threshold graph if and only if it is a nested split graph. -/
theorem isThresholdGraph_iff_isNestedSplitGraph :
    G.IsThresholdGraph ↔ IsNestedSplitGraph G :=
  (tfae_isThresholdGraph G).out 1 4

/-- A finite simple graph is a threshold graph if and only if every nonempty induced subgraph
possesses an isolated vertex or a universal vertex. -/
theorem isThresholdGraph_iff_forall_induce_isIsolated_or_isUniversalVertex :
    G.IsThresholdGraph ↔
      ∀ S : Set V, S.Nonempty →
        ∃ v : S, (G.induce S).IsIsolated v ∨ IsUniversalVertex (G.induce S) v :=
  (tfae_isThresholdGraph G).out 1 5

/-- A finite simple graph is a threshold graph if and only if it is isomorphic to
`nestedSplitGraph m n` for some `h` and `m, n : Fin h → ℕ`. -/
theorem isThresholdGraph_iff_exists_iso_nestedSplitGraph :
    G.IsThresholdGraph ↔ ∃ (h : ℕ) (m n : Fin h → ℕ), Nonempty (G ≃g nestedSplitGraph m n) :=
  (tfae_isThresholdGraph G).out 1 6

/-- A finite simple graph is a threshold graph if and only if it is both a cograph (`P₄`-free) and
a split graph (`{2K₂, C₄, C₅}`-free). -/
theorem isThresholdGraph_iff_isCograph_and_isSplit :
    G.IsThresholdGraph ↔ G.IsCograph ∧ G.IsSplit := by
  rw [isThresholdGraph_iff_isEmpty_c4_p4_twoK2, isSplit_iff_isEmpty_twoK2_c4_c5]
  refine ⟨fun ⟨hC4, hP4, h2K2⟩ ↦ ⟨hP4, h2K2, hC4, ⟨fun f ↦ ?_⟩⟩,
    fun ⟨hP4, h2K2, hC4, _⟩ ↦ ⟨hC4, hP4, h2K2⟩⟩
  let e : pathGraph 4 ↪g cycleGraph 5 :=
    { toFun := fun i ↦ ⟨i.val, by omega⟩
      inj' := fun i j hij ↦ Fin.ext (Fin.mk.inj hij)
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;> decide }
  exact hP4.false (f.comp e)

/-- Adding an isolated vertex preserves `IsThresholdGraph` on finite graphs. -/
theorem isThresholdGraph_sum_bot (hG : G.IsThresholdGraph) :
    (G ⊕g (⊥ : SimpleGraph PUnit.{u + 1})).IsThresholdGraph :=
  isThresholdGraph_iff_isThresholdConstructible.mpr
    (.addIsolated G (isThresholdGraph_iff_isThresholdConstructible.mp hG))

/-- Adding a universal vertex preserves `IsThresholdGraph` on finite graphs. -/
theorem isThresholdGraph_join_bot (hG : G.IsThresholdGraph) :
    (G.join (⊥ : SimpleGraph PUnit.{u + 1})).IsThresholdGraph :=
  isThresholdGraph_iff_isThresholdConstructible.mpr
    (.addUniversal G (isThresholdGraph_iff_isThresholdConstructible.mp hG))

private lemma sum_bot_embedding_left {U : Type*} {V : Type u} {W : Type*}
    {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H ↪g G ⊕g (⊥ : SimpleGraph W)) (hnoIso : ∀ a : U, ¬ H.IsIsolated a) :
    Nonempty (H ↪g G) := by
  classical
  have hleft : ∀ a : U, ∃ v : V, f a = .inl v := fun a ↦ by
    have hna := hnoIso a
    rw [IsIsolated] at hna
    push Not at hna
    obtain ⟨b, hab⟩ := hna
    have hadj := f.map_adj_iff.mpr hab
    rcases hfa : f a with v | _ <;> rcases hfb : f b with _ | _
    · exact ⟨v, rfl⟩
    · exact ⟨v, rfl⟩
    · simp [hfa, hfb] at hadj
    · simp [hfa, hfb] at hadj
  let g : U → V := fun a ↦ (hleft a).choose
  have hg : ∀ a, f a = .inl (g a) := fun a ↦ (hleft a).choose_spec
  exact ⟨{
    toFun := g
    inj' := fun a b hab ↦ f.injective (by rw [hg a, hg b, hab])
    map_rel_iff' := fun {a b} ↦ by
      change G.Adj (g a) (g b) ↔ H.Adj a b
      rw [← f.map_adj_iff, hg a, hg b, sum_adj_inl] }⟩

/-- Adding any finite set of isolated vertices preserves `IsThresholdGraph` on finite graphs. -/
theorem isThresholdGraph_sum_bot_of_finite {W : Type*} [Finite W] (hG : G.IsThresholdGraph) :
    (G ⊕g (⊥ : SimpleGraph W)).IsThresholdGraph := by
  have hG' : (G ⊕g (⊥ : SimpleGraph W)).IsCograph ∧ (G ⊕g (⊥ : SimpleGraph W)).IsSplit := by
    rw [isCograph_sum_iff, isSplit_iff_isEmpty_twoK2_c4_c5]
    have ⟨hC4, hP4, h2K2⟩ := isThresholdGraph_iff_isEmpty_c4_p4_twoK2.mp hG
    have hsplit : G.IsSplit := isSplit_of_isThresholdGraph hG
    rw [isSplit_iff_isEmpty_twoK2_c4_c5] at hsplit
    refine ⟨⟨hP4, isCograph_bot⟩, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
    · obtain ⟨g⟩ := sum_bot_embedding_left f fun a h ↦ by
        rcases a with u | u
        · exact h (.inl (u + 1)) (by fin_cases u <;> decide)
        · exact h (.inr (u + 1)) (by fin_cases u <;> decide)
      exact h2K2.false g
    · obtain ⟨g⟩ := sum_bot_embedding_left f fun a h ↦ h (a + 1) (by fin_cases a <;> decide)
      exact hC4.false g
    · obtain ⟨g⟩ := sum_bot_embedding_left f fun a h ↦ h (a + 1) (by fin_cases a <;> decide)
      exact hsplit.2.2.false g
  exact isThresholdGraph_iff_isCograph_and_isSplit.mpr hG'

/-- Adding any finite clique of universal vertices preserves `IsThresholdGraph` on finite graphs.
-/
theorem isThresholdGraph_join_top_of_finite {W : Type*} [Finite W] (hG : G.IsThresholdGraph) :
    (G.join (⊤ : SimpleGraph W)).IsThresholdGraph := by
  rw [← isThresholdGraph_compl, compl_join_eq_sum_compl, compl_top]
  exact isThresholdGraph_sum_bot_of_finite (isThresholdGraph_compl_of_isThresholdGraph hG)

end PairwiseEquivalences

/-- Every threshold-constructible graph is a threshold graph. -/
theorem IsThresholdConstructible.isThresholdGraph {V : Type u} {G : SimpleGraph V}
    (h : IsThresholdConstructible G) : G.IsThresholdGraph :=
  h.isNestedSplitGraph.isThresholdGraph

end ChvatalHammerEquivalence

/-! ### 3. Threshold-Universal Graph Classes (`t`-Universality) -/

section ThresholdUniversal

/-- A class `C` of graphs in universe `u` is *threshold-universal* (`t`-universal) if every
finite threshold graph in universe `u` embeds as an induced subgraph into some graph in `C`. -/
def IsThresholdUniversalGraphClass (C : Set (Σ W : Type u, SimpleGraph W)) : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
    G.IsThresholdGraph → ∃ H ∈ C, Nonempty (G ↪g H.2)

/-- Definitional equality for `Papers.arxiv_2207_11741.IsThresholdUniversalGraphClass`. -/
theorem isThresholdUniversalGraphClass_def (C : Set (Σ W : Type u, SimpleGraph W)) :
    IsThresholdUniversalGraphClass C =
      (∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.IsThresholdGraph → ∃ H ∈ C, Nonempty (G ↪g H.2)) := rfl

/-- Logical characterization of `Papers.arxiv_2207_11741.IsThresholdUniversalGraphClass`. -/
@[grind =]
theorem isThresholdUniversalGraphClass_iff {C : Set (Σ W : Type u, SimpleGraph W)} :
    IsThresholdUniversalGraphClass C ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.IsThresholdGraph → ∃ H ∈ C, Nonempty (G ↪g H.2) := Iff.rfl

/-- Universe-polymorphic elimination for `Papers.arxiv_2207_11741.IsThresholdUniversalGraphClass`:
any finite threshold graph in an arbitrary universe `v` embeds as an induced subgraph into a member
of `C`. -/
theorem IsThresholdUniversalGraphClass.exists_embedding {C : Set (Σ W : Type u, SimpleGraph W)}
    (hC : IsThresholdUniversalGraphClass C) {V : Type v} [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) :
    ∃ H ∈ C, Nonempty (G ↪g H.2) := by
  let e : V ≃ ULift.{u} (Fin (Nat.card V)) := (Finite.equivFin V).trans Equiv.ulift.symm
  let G' : SimpleGraph (ULift.{u} (Fin (Nat.card V))) := G.comap e.symm
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  obtain ⟨H, hH, ⟨f⟩⟩ := hC (ULift.{u} (Fin (Nat.card V))) G' (hiso.isThresholdGraph_iff.mp hG)
  exact ⟨H, hH, ⟨f.comp hiso.toEmbedding⟩⟩

/-- Monotonicity of threshold-universality under enlarging the graph class. -/
theorem IsThresholdUniversalGraphClass.mono {C C' : Set (Σ W : Type u, SimpleGraph W)}
    (hsub : C ⊆ C') (hC : IsThresholdUniversalGraphClass C) :
    IsThresholdUniversalGraphClass C' := by
  intro V _ G hG
  obtain ⟨H, hH, hex⟩ := hC V G hG
  exact ⟨H, hsub hH, hex⟩

/-- A graph class `C` is threshold-universal if every canonical nested split graph
`nestedSplitGraph m n` embeds as an induced subgraph into some graph in `C`. -/
theorem isThresholdUniversalGraphClass_of_forall_nestedSplitGraph_embedding
    {C : Set (Σ W : Type u, SimpleGraph W)}
    (hC : ∀ (h : ℕ) (m n : Fin h → ℕ), ∃ H ∈ C, Nonempty (nestedSplitGraph m n ↪g H.2)) :
    IsThresholdUniversalGraphClass C := by
  intro V _ G hG
  obtain ⟨h, m, n, ⟨e⟩⟩ := isThresholdGraph_iff_exists_iso_nestedSplitGraph.mp hG
  obtain ⟨H, hH, ⟨f⟩⟩ := hC h m n
  exact ⟨H, hH, ⟨f.comp e.toEmbedding⟩⟩

/-- Every universal graph class is threshold-universal. -/
theorem IsUniversalGraphClass.isThresholdUniversalGraphClass
    {C : Set (Σ W : Type u, SimpleGraph W)} (hC : IsUniversalGraphClass C) :
    IsThresholdUniversalGraphClass C :=
  fun V _ G _ ↦ hC V G

/-- The class of all finite threshold graphs in universe `u`. -/
def thresholdGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | Finite H.1 ∧ H.2.IsThresholdGraph}

/-- Definitional equality for `Papers.arxiv_2207_11741.thresholdGraphClass`. -/
theorem thresholdGraphClass_def :
    thresholdGraphClass.{u} =
      {H : Σ W : Type u, SimpleGraph W | Finite H.1 ∧ H.2.IsThresholdGraph} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2207_11741.thresholdGraphClass`. -/
@[simp, grind =]
theorem mem_thresholdGraphClass_iff {H : Σ W : Type u, SimpleGraph W} :
    H ∈ thresholdGraphClass.{u} ↔ Finite H.1 ∧ H.2.IsThresholdGraph := Iff.rfl

/-- `Papers.arxiv_2207_11741.thresholdGraphClass` is threshold-universal. -/
theorem isThresholdUniversalGraphClass_thresholdGraphClass :
    IsThresholdUniversalGraphClass thresholdGraphClass.{u} :=
  fun V _ G hG ↦ ⟨⟨V, G⟩, ⟨‹_›, hG⟩, ⟨Embedding.refl⟩⟩

/-- `Papers.arxiv_2207_11741.thresholdGraphClass` is not universal (separated by
`cycleGraph 4`). -/
theorem not_isUniversalGraphClass_thresholdGraphClass :
    ¬ IsUniversalGraphClass thresholdGraphClass.{u} := by
  intro hU
  obtain ⟨H, hH, ⟨f⟩⟩ := hU.exists_embedding (cycleGraph 4)
  exact not_isThresholdGraph_cycleGraph_four (f.isThresholdGraph hH.2)

end ThresholdUniversal

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- `diamondGraph` on `Fin 4` is inductively threshold-constructible. -/
theorem isThresholdConstructible_diamondGraph : IsThresholdConstructible diamondGraph :=
  isThresholdGraph_iff_isThresholdConstructible.mp isThresholdGraph_diamondGraph

/-- `diamondGraph` on `Fin 4` is a nested split graph, explicitly isomorphic to
`nestedSplitGraph (h := 1) (fun _ ↦ 2) (fun _ ↦ 2)` (`NSG(2; 2)`). -/
def diamondGraphIsoNestedSplitGraph :
    diamondGraph ≃g nestedSplitGraph (h := 1) (fun _ ↦ 2) (fun _ ↦ 2) where
  toFun
    | 0 => .inl ⟨0, 0⟩
    | 1 => .inr ⟨0, 0⟩
    | 2 => .inr ⟨0, 1⟩
    | 3 => .inl ⟨0, 1⟩
  invFun
    | .inl ⟨0, 0⟩ => 0
    | .inl ⟨0, 1⟩ => 3
    | .inr ⟨0, 0⟩ => 1
    | .inr ⟨0, 1⟩ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro (⟨i, a⟩ | ⟨j, b⟩)
    · fin_cases i; fin_cases a <;> rfl
    · fin_cases j; fin_cases b <;> rfl
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;> decide

/-- `diamondGraph` on `Fin 4` is a nested split graph. -/
theorem isNestedSplitGraph_diamondGraph : IsNestedSplitGraph diamondGraph :=
  isThresholdGraph_iff_isNestedSplitGraph.mp isThresholdGraph_diamondGraph

/-- Multi-level witness (`h = 2`): the paw graph `nestedSplitGraph (fun _ ↦ 1) (fun _ ↦ 1)` on `4`
vertices is a non-complete, non-edgeless threshold graph (and nested split graph) with a
degree-`3` universal vertex `.inr ⟨0, 0⟩` and a degree-`1` leaf `.inl ⟨0, 0⟩`. -/
theorem multiLevel_nestedSplitGraph_witness :
    let G := nestedSplitGraph (h := 2) (fun _ ↦ 1) (fun _ ↦ 1)
    G.IsThresholdGraph ∧ IsNestedSplitGraph G ∧ IsThresholdConstructible G ∧
      IsUniversalVertex G (.inr ⟨0, 0⟩) ∧ ¬ IsUniversalVertex G (.inl ⟨0, 0⟩) ∧
      ¬ G.IsIsolated (.inl ⟨0, 0⟩) := by
  let G := nestedSplitGraph (h := 2) (fun _ ↦ 1) (fun _ ↦ 1)
  have hT : G.IsThresholdGraph := isThresholdGraph_nestedSplitGraph _ _
  refine ⟨hT, isThresholdGraph_iff_isNestedSplitGraph.mp hT,
    isThresholdGraph_iff_isThresholdConstructible.mp hT, ?_, ?_, ?_⟩
  · rintro (⟨i, a⟩ | ⟨j, b⟩) hne
    · fin_cases i <;> fin_cases a <;> exact nestedSplitGraph_adj_inr_inl.mpr (by decide)
    · fin_cases j <;> fin_cases b
      · exact absurd rfl hne
      · exact nestedSplitGraph_adj_inr_inr.mpr (by decide)
  · intro h
    exact not_le_of_gt (by decide : (0 : ℕ) < 1)
      (nestedSplitGraph_adj_inl_inr.mp (h (.inr ⟨1, 0⟩) Sum.inl_ne_inr))
  · intro h
    exact h (.inr ⟨0, 0⟩) (nestedSplitGraph_adj_inl_inr.mpr (by decide))

/-- `pathGraph 4` is split yet neither threshold-constructible nor a nested split graph. -/
theorem not_isThresholdConstructible_pathGraph_four :
    ¬ IsThresholdConstructible (pathGraph 4) :=
  mt isThresholdGraph_iff_isThresholdConstructible.mpr not_isThresholdGraph_pathGraph_four

/-- `pathGraph 4` is not a nested split graph. -/
theorem not_isNestedSplitGraph_pathGraph_four : ¬ IsNestedSplitGraph (pathGraph 4) :=
  mt isThresholdGraph_iff_isNestedSplitGraph.mpr not_isThresholdGraph_pathGraph_four

/-- `twoK2Graph` is a cograph yet neither a threshold graph nor threshold-constructible. -/
theorem isCograph_twoK2Graph_and_not_isThresholdGraph :
    twoK2Graph.IsCograph ∧ ¬ twoK2Graph.IsThresholdGraph ∧ ¬ IsThresholdConstructible twoK2Graph :=
  ⟨isCograph_top.sum isCograph_top, not_isThresholdGraph_twoK2Graph,
    mt isThresholdGraph_iff_isThresholdConstructible.mpr not_isThresholdGraph_twoK2Graph⟩

/-- Negative witness for `IsThresholdUniversalGraphClass`: the class of complete graphs is not
threshold-universal (failing on the edgeless graph `⊥ : SimpleGraph (Fin 2)`). -/
theorem not_isThresholdUniversalGraphClass_completeGraphs :
    ¬ IsThresholdUniversalGraphClass {H : Σ W : Type, SimpleGraph W | H.2 = ⊤} := by
  intro hT
  obtain ⟨⟨W, H⟩, hH, ⟨f⟩⟩ := hT (Fin 2) ⊥ isThresholdGraph_bot
  dsimp only [Set.mem_ofPred_eq] at hH
  have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
  have hadj : H.Adj (f 0) (f 1) :=
    (congrArg (fun K : SimpleGraph W ↦ K.Adj (f 0) (f 1)) hH).mpr hne
  exact f.map_adj_iff.mp hadj

/-- Negative witness for `IsThresholdUniversalGraphClass`: the class of bipartite graphs is not
threshold-universal (failing on the triangle `⊤ : SimpleGraph (Fin 3)`). -/
theorem not_isThresholdUniversalGraphClass_bipartiteGraphs :
    ¬ IsThresholdUniversalGraphClass {H : Σ W : Type, SimpleGraph W | H.2.IsBipartite} := by
  intro hT
  obtain ⟨⟨W, H⟩, hH, ⟨f⟩⟩ := hT (Fin 3) ⊤ isThresholdGraph_top
  dsimp only [Set.mem_ofPred_eq] at hH
  obtain ⟨c⟩ := hH
  have h01 := c.valid (f.map_adj_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1))
  have h12 := c.valid (f.map_adj_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2))
  have h02 := c.valid (f.map_adj_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2))
  have h01' : (c (f 0)).val ≠ (c (f 1)).val := fun h ↦ h01 (Fin.ext h)
  have h12' : (c (f 1)).val ≠ (c (f 2)).val := fun h ↦ h12 (Fin.ext h)
  have h02' : (c (f 0)).val ≠ (c (f 2)).val := fun h ↦ h02 (Fin.ext h)
  have hlt0 := (c (f 0)).isLt
  have hlt1 := (c (f 1)).isLt
  have hlt2 := (c (f 2)).isLt
  omega

end Witnesses

end Papers.arxiv_2207_11741
