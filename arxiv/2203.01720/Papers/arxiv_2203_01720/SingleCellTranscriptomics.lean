module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klimm, "Topological data analysis
   of truncated contagion maps", arXiv:2203.01720 (v1), https://arxiv.org/abs/2203.01720, DOI:
   https://doi.org/10.1063/5.0090114. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Cell Transcriptomics Gene Filtering, k-NN Graphs, and Cell-Group Separation

Formalizes the single-cell transcriptomics pipeline and cell-group separation metric from
Florian Klimm, *Topological data analysis of truncated contagion maps*, `arXiv:2203.01720v1`,
Section VI ("Contagion maps of single-cell transcriptomics data", lines 359–379), under
standard Lean axioms.

Given a raw gene-by-cell expression count matrix $\mathbf{Count} \in \mathbb{N}^{G \times C}$,
quality-control filtering retains genes detected in at least `minCells` cells (with default
threshold `scanpyDefaultMinCells = 3`). Cells are then linked into a symmetric $k$-nearest-neighbor
similarity graph `kNearestNeighborGraph d k : SimpleGraph V`. To quantify separation among
annotated cell types `cellType : V → L`, the cell-group separation ratio
$$C = \frac{\mathrm{median}\{d(u, v) \mid \mathrm{cellType}(u) \neq \mathrm{cellType}(v)\}}
{\mathrm{median}\{d(u, v) \mid u \neq v,\; \mathrm{cellType}(u) = \mathrm{cellType}(v)\}}$$
is defined via `ProbabilityTheory.centralSampleMedian` on subtypes of distinct cell pairs.

## Main declarations

- **Gene expression filtering**: `scanpyDefaultMinCells`, `detectedCellCount`, `expressedGenes`,
  `expressedGenes_anti`, `expressedGeneFinset`, `card_expressedGeneFinset_anti`,
  `filteredOutGeneCount`.
- **Symmetric $k$-nearest-neighbor graphs**: `isKNearestNeighbor`, `kNearestNeighborGraph`,
  `kNearestNeighborGraph_adj`, `kNearestNeighborGraph_zero`, `kNearestNeighborGraph_mono`,
  `kNearestNeighborGraph_eq_top`, `kNearestNeighborGraph_same_label_of_separated`.
- **Cell-group separation ratio**: `withinClusterPairs`, `betweenClusterPairs`,
  `pairSetMedianDistance`, `withinMedianDistance`, `betweenMedianDistance`,
  `cellGroupSeparation`, `cellGroupSeparation_nonneg`, `cellGroupSeparation_scale`,
  `le_cellGroupSeparation_of_separated`, `one_lt_cellGroupSeparation_of_separated`.
- **Multi-stage mouse oocyte witness**: `OocyteStage`, `oocyteStage`, `oocyteProfile`,
  `oocyteDist`, `oocyteExpressionCount`, `withinMedianDistance_oocyteDist`,
  `betweenMedianDistance_oocyteDist`, `cellGroupSeparation_oocyteDist`,
  `kNearestNeighborGraph_oocyteDist_one_adj`.

## Source correspondence

- `topologicalAnalysisTruncated.tex`, Section VI (lines 359–379):
  - Gene expression count matrix and minimum-cell quality filtering (`minCells = 3`):
    `scanpyDefaultMinCells`, `detectedCellCount`, `expressedGenes`, `expressedGenes_anti`,
    `expressedGeneFinset`, `filteredOutGeneCount`.
  - Cell-similarity $k$-nearest-neighbor graph: `isKNearestNeighbor`, `kNearestNeighborGraph`,
    `kNearestNeighborGraph_zero`, `kNearestNeighborGraph_mono`, `kNearestNeighborGraph_eq_top`,
    `kNearestNeighborGraph_same_label_of_separated`.
  - Cell-group separation ratio $C$: `withinClusterPairs`, `betweenClusterPairs`,
    `withinMedianDistance`, `betweenMedianDistance`, `cellGroupSeparation`,
    `cellGroupSeparation_nonneg`, `cellGroupSeparation_scale`,
    `le_cellGroupSeparation_of_separated`, `one_lt_cellGroupSeparation_of_separated`.
  - Mouse oocyte developmental trajectory across primordial, growing, and antral stages:
    `OocyteStage`, `oocyteStage`, `oocyteDist`, `cellGroupSeparation_oocyteDist`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_01720

/-! ### 1. Gene expression count matrices and minimum-cell filtering -/

section GeneExpressionFiltering

/-- Standard minimum detected-cell threshold (`minCells = 3`) used in single-cell gene filtering
(Section VI, line 372). -/
def scanpyDefaultMinCells : ℕ := 3

/-- Number of cells `c : C` in which gene `g : G` has strictly positive expression count
`0 < count g c`. -/
def detectedCellCount {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (g : G) : ℕ :=
  (Finset.univ.filter fun c : C ↦ 0 < count g c).card

/-- Unfolding lemma for `detectedCellCount`. -/
theorem detectedCellCount_def {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (g : G) :
    detectedCellCount count g = (Finset.univ.filter fun c : C ↦ 0 < count g c).card :=
  rfl

/-- Set-cardinality characterization of `detectedCellCount`. -/
theorem detectedCellCount_eq_ncard {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (g : G) :
    detectedCellCount count g = {c : C | 0 < count g c}.ncard := by
  rw [detectedCellCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

/-- The detected cell count of any gene is bounded above by the total number of cells. -/
theorem detectedCellCount_le_card {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (g : G) :
    detectedCellCount count g ≤ Fintype.card C := by
  rw [detectedCellCount_def]
  exact Finset.card_filter_le _ _

/-- A gene has zero detected cells if and only if its expression count vanishes in every cell. -/
theorem detectedCellCount_eq_zero_iff {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (g : G) :
    detectedCellCount count g = 0 ↔ ∀ c : C, count g c = 0 := by
  simp [detectedCellCount_def, Finset.filter_eq_empty_iff]

/-- A gene has positive detected cell count if and only if it is expressed in at least one cell. -/
theorem detectedCellCount_pos_iff {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (g : G) :
    0 < detectedCellCount count g ↔ ∃ c : C, 0 < count g c := by
  simp [detectedCellCount_def, Finset.filter_nonempty_iff]

/-- Entrywise increase of expression counts cannot decrease `detectedCellCount`. -/
theorem detectedCellCount_mono {G C : Type*} [Fintype C] {count₁ count₂ : Matrix G C ℕ}
    (h : ∀ g c, count₁ g c ≤ count₂ g c) (g : G) :
    detectedCellCount count₁ g ≤ detectedCellCount count₂ g := by
  refine Finset.card_le_card fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact lt_of_lt_of_le hc (h g c)

/-- Set of genes expressed in at least `minCells` cells of the gene-by-cell count matrix
`count : Matrix G C ℕ`. -/
def expressedGenes {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (minCells : ℕ) : Set G :=
  {g : G | minCells ≤ detectedCellCount count g}

/-- Unfolding lemma for `expressedGenes`. -/
theorem expressedGenes_def {G C : Type*} [Fintype C] (count : Matrix G C ℕ) (minCells : ℕ) :
    expressedGenes count minCells = {g : G | minCells ≤ detectedCellCount count g} :=
  rfl

/-- Membership criterion for `expressedGenes`. -/
@[simp, grind =]
theorem mem_expressedGenes_iff {G C : Type*} [Fintype C] {count : Matrix G C ℕ}
    {minCells : ℕ} {g : G} :
    g ∈ expressedGenes count minCells ↔ minCells ≤ detectedCellCount count g :=
  Iff.rfl

/-- With threshold `minCells = 0`, every gene is retained. -/
@[simp]
theorem expressedGenes_zero {G C : Type*} [Fintype C] (count : Matrix G C ℕ) :
    expressedGenes count 0 = Set.univ := by
  ext g
  simp

/-- Antitonicity of `expressedGenes` in the threshold `minCells`: raising the minimum-cell
threshold retains a subset of genes. -/
theorem expressedGenes_anti {G C : Type*} [Fintype C] (count : Matrix G C ℕ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    expressedGenes count m₂ ⊆ expressedGenes count m₁ := fun _ hg ↦
  le_trans hm hg

/-- Monotonicity of `expressedGenes` under entrywise increases in expression counts. -/
theorem expressedGenes_mono_count {G C : Type*} [Fintype C] {count₁ count₂ : Matrix G C ℕ}
    (h : ∀ g c, count₁ g c ≤ count₂ g c) (minCells : ℕ) :
    expressedGenes count₁ minCells ⊆ expressedGenes count₂ minCells := fun g hg ↦
  le_trans hg (detectedCellCount_mono h g)

/-- Finite set of retained genes when the gene index type `G` is finite. -/
def expressedGeneFinset {G C : Type*} [Fintype G] [Fintype C]
    (count : Matrix G C ℕ) (minCells : ℕ) : Finset G :=
  Finset.univ.filter fun g : G ↦ minCells ≤ detectedCellCount count g

/-- Membership criterion for `expressedGeneFinset`. -/
@[simp, grind =]
theorem mem_expressedGeneFinset_iff {G C : Type*} [Fintype G] [Fintype C]
    {count : Matrix G C ℕ} {minCells : ℕ} {g : G} :
    g ∈ expressedGeneFinset count minCells ↔ minCells ≤ detectedCellCount count g := by
  simp [expressedGeneFinset]

/-- Coercion of `expressedGeneFinset` to `Set G` equals `expressedGenes`. -/
@[simp]
theorem coe_expressedGeneFinset {G C : Type*} [Fintype G] [Fintype C]
    (count : Matrix G C ℕ) (minCells : ℕ) :
    (expressedGeneFinset count minCells : Set G) = expressedGenes count minCells := by
  ext g
  simp

/-- Retained gene count decreases monotonically as `minCells` increases. -/
theorem card_expressedGeneFinset_anti {G C : Type*} [Fintype G] [Fintype C]
    (count : Matrix G C ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    (expressedGeneFinset count m₂).card ≤ (expressedGeneFinset count m₁).card := by
  refine Finset.card_le_card fun g hg ↦ ?_
  rw [mem_expressedGeneFinset_iff] at hg ⊢
  exact le_trans hm hg

/-- Number of genes filtered out for being detected in strictly fewer than `minCells` cells. -/
def filteredOutGeneCount {G C : Type*} [Fintype G] [Fintype C]
    (count : Matrix G C ℕ) (minCells : ℕ) : ℕ :=
  Fintype.card G - (expressedGeneFinset count minCells).card

/-- Raising `minCells` increases the number of filtered-out genes. -/
theorem filteredOutGeneCount_mono {G C : Type*} [Fintype G] [Fintype C]
    (count : Matrix G C ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    filteredOutGeneCount count m₁ ≤ filteredOutGeneCount count m₂ :=
  Nat.sub_le_sub_left (card_expressedGeneFinset_anti count hm) _

end GeneExpressionFiltering

/-! ### 2. Symmetric $k$-nearest-neighbor cell-similarity graphs -/

section KNearestNeighborGraph

/-- Directed $k$-nearest-neighbor relation: `v` is among the `k` nearest neighbors of `u` with
respect to `d` when `u ≠ v` and strictly fewer than `k` other vertices `w ≠ u` lie strictly
closer to `u` than `v`. -/
def isKNearestNeighbor {V : Type*} (d : V → V → ℝ) (k : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ {w : V | w ≠ u ∧ d u w < d u v}.ncard < k

/-- Unfolding lemma for `isKNearestNeighbor`. -/
theorem isKNearestNeighbor_def {V : Type*} (d : V → V → ℝ) (k : ℕ) (u v : V) :
    isKNearestNeighbor d k u v ↔
      u ≠ v ∧ {w : V | w ≠ u ∧ d u w < d u v}.ncard < k :=
  Iff.rfl

/-- Any $k$-nearest neighbor of `u` is distinct from `u`. -/
theorem isKNearestNeighbor_ne {V : Type*} {d : V → V → ℝ} {k : ℕ} {u v : V}
    (h : isKNearestNeighbor d k u v) : u ≠ v :=
  h.1

/-- For `k = 0`, no vertex is a $k$-nearest neighbor of any vertex. -/
@[simp]
theorem not_isKNearestNeighbor_zero {V : Type*} (d : V → V → ℝ) (u v : V) :
    ¬ isKNearestNeighbor d 0 u v := by
  simp [isKNearestNeighbor]

/-- Monotonicity of `isKNearestNeighbor` in the neighbor count `k`. -/
theorem isKNearestNeighbor_mono {V : Type*} (d : V → V → ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {u v : V} (h : isKNearestNeighbor d k₁ u v) :
    isKNearestNeighbor d k₂ u v :=
  ⟨h.1, lt_of_lt_of_le h.2 hk⟩

/-- Symmetric $k$-nearest-neighbor `SimpleGraph` on `V`, connecting distinct vertices `u` and `v`
whenever `v` is a $k$-nearest neighbor of `u` or `u` is a $k$-nearest neighbor of `v`. -/
def kNearestNeighborGraph {V : Type*} (d : V → V → ℝ) (k : ℕ) : SimpleGraph V where
  Adj u v := isKNearestNeighbor d k u v ∨ isKNearestNeighbor d k v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨hne, _⟩ | ⟨hne, _⟩ <;> exact hne rfl⟩

/-- Unfolding lemma for `kNearestNeighborGraph`. -/
theorem kNearestNeighborGraph_def {V : Type*} (d : V → V → ℝ) (k : ℕ) :
    kNearestNeighborGraph d k = {
      Adj := fun u v ↦ isKNearestNeighbor d k u v ∨ isKNearestNeighbor d k v u
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨hne, _⟩ | ⟨hne, _⟩ <;> exact hne rfl⟩
    } :=
  rfl

/-- Adjacency characterization for `kNearestNeighborGraph`. -/
@[simp, grind =]
theorem kNearestNeighborGraph_adj {V : Type*} (d : V → V → ℝ) (k : ℕ) (u v : V) :
    (kNearestNeighborGraph d k).Adj u v ↔
      isKNearestNeighbor d k u v ∨ isKNearestNeighbor d k v u :=
  Iff.rfl

/-- At `k = 0`, the $k$-nearest-neighbor graph has no edges (`⊥`). -/
@[simp]
theorem kNearestNeighborGraph_zero {V : Type*} (d : V → V → ℝ) :
    kNearestNeighborGraph d 0 = ⊥ := by
  ext u v
  simp

/-- Monotonicity of `kNearestNeighborGraph` in `k`. -/
theorem kNearestNeighborGraph_mono {V : Type*} (d : V → V → ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    kNearestNeighborGraph d k₁ ≤ kNearestNeighborGraph d k₂ := fun _ _ h ↦
  h.imp (isKNearestNeighbor_mono d hk) (isKNearestNeighbor_mono d hk)

/-- When `Fintype.card V ≤ k + 1`, every pair of distinct vertices is adjacent in
`kNearestNeighborGraph d k`, so the graph is complete (`⊤`). -/
theorem kNearestNeighborGraph_eq_top {V : Type*} [Fintype V] (d : V → V → ℝ) {k : ℕ}
    (hcard : Fintype.card V ≤ k + 1) :
    kNearestNeighborGraph d k = ⊤ := by
  classical
  ext u v
  simp only [kNearestNeighborGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ h.1.symm), fun huv ↦ Or.inl ⟨huv, ?_⟩⟩
  have hncard :
      {w : V | w ≠ u ∧ d u w < d u v}.ncard =
        (Finset.univ.filter fun w : V ↦ w ≠ u ∧ d u w < d u v).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have hsub : (Finset.univ.filter fun w : V ↦ w ≠ u ∧ d u w < d u v) ⊆ Finset.univ \ {u, v} := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
      not_or]
    refine ⟨hw.1, fun hwv ↦ ?_⟩
    subst hwv
    exact lt_irrefl _ hw.2
  have htwo : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hle : (Finset.univ.filter fun w : V ↦ w ≠ u ∧ d u w < d u v).card ≤ Fintype.card V - 2 := by
    calc
      (Finset.univ.filter fun w : V ↦ w ≠ u ∧ d u w < d u v).card
          ≤ (Finset.univ \ {u, v}).card := Finset.card_le_card hsub
      _ = Fintype.card V - 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, htwo]
  have htwo_le : 2 ≤ Fintype.card V := by
    rw [← htwo, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

private lemma isKNearestNeighbor_same_label_of_separated {V L : Type*} [Finite V]
    (d : V → V → ℝ) (cellType : V → L) (k : ℕ)
    (hsize : ∀ u : V, k + 1 ≤ {w : V | cellType w = cellType u}.ncard)
    (hsep : ∀ u w₁ w₂ : V, cellType w₁ = cellType u → cellType w₂ ≠ cellType u →
      d u w₁ < d u w₂)
    {u v : V} (h : isKNearestNeighbor d k u v) :
    cellType u = cellType v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra hne
  have hne' : cellType v ≠ cellType u := Ne.symm hne
  let C : Finset V := Finset.univ.filter fun w : V ↦ cellType w = cellType u
  let C' : Finset V := Finset.univ.filter fun w : V ↦ w ≠ u ∧ cellType w = cellType u
  have hC_card : {w : V | cellType w = cellType u}.ncard = C.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [C]
  have hN_card :
      {w : V | w ≠ u ∧ d u w < d u v}.ncard =
        (Finset.univ.filter fun w : V ↦ w ≠ u ∧ d u w < d u v).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have huC : u ∈ C := by simp [C]
  have hC'_eq : C' = C.erase u := by
    ext w
    simp [C, C']
  have hC'_card : k ≤ C'.card := by
    rw [hC'_eq, Finset.card_erase_of_mem huC, ← hC_card]
    have := hsize u
    omega
  have hsub : C' ⊆ Finset.univ.filter fun w : V ↦ w ≠ u ∧ d u w < d u v := by
    intro w hw
    simp only [C', Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, hsep u w v hw.2 hne'⟩
  have hle : C'.card ≤ (Finset.univ.filter fun w : V ↦ w ≠ u ∧ d u w < d u v).card :=
    Finset.card_le_card hsub
  have := h.2
  omega

/-- Cluster-purity recovery of the $k$-nearest-neighbor graph: if every cell-type cluster has at
least `k + 1` cells and every within-cluster distance is strictly smaller than every
between-cluster distance, then every edge in `kNearestNeighborGraph d k` connects two cells of
the same cell type. -/
theorem kNearestNeighborGraph_same_label_of_separated {V L : Type*} [Finite V]
    (d : V → V → ℝ) (cellType : V → L) (k : ℕ)
    (hsize : ∀ u : V, k + 1 ≤ {w : V | cellType w = cellType u}.ncard)
    (hsep : ∀ u w₁ w₂ : V, cellType w₁ = cellType u → cellType w₂ ≠ cellType u →
      d u w₁ < d u w₂)
    {u v : V} (hadj : (kNearestNeighborGraph d k).Adj u v) :
    cellType u = cellType v := by
  rcases hadj with huv | hvu
  · exact isKNearestNeighbor_same_label_of_separated d cellType k hsize hsep huv
  · exact (isKNearestNeighbor_same_label_of_separated d cellType k hsize hsep hvu).symm

/-- Corollary of `kNearestNeighborGraph_same_label_of_separated` under uniform within-cluster upper
bound `r_in` and between-cluster lower bound `r_out` with `r_in < r_out`. -/
theorem kNearestNeighborGraph_same_label_of_threshold_separated {V L : Type*} [Finite V]
    (d : V → V → ℝ) (cellType : V → L) (k : ℕ) {r_in r_out : ℝ}
    (hr_lt : r_in < r_out)
    (hsize : ∀ u : V, k + 1 ≤ {w : V | cellType w = cellType u}.ncard)
    (hwithin : ∀ u w : V, cellType w = cellType u → d u w ≤ r_in)
    (hbetween : ∀ u w : V, cellType w ≠ cellType u → r_out ≤ d u w)
    {u v : V} (hadj : (kNearestNeighborGraph d k).Adj u v) :
    cellType u = cellType v :=
  kNearestNeighborGraph_same_label_of_separated d cellType k hsize
    (fun u w₁ w₂ h₁ h₂ ↦ lt_of_le_of_lt (hwithin u w₁ h₁) (lt_of_lt_of_le hr_lt (hbetween u w₂ h₂)))
    hadj

end KNearestNeighborGraph

/-! ### 3. Within/between cluster median distances and cell-group separation $C$ -/

section CellGroupSeparation

/-- Ordered pairs of distinct cells `(u, v)` sharing the same cell-type annotation. -/
def withinClusterPairs {V L : Type*} (cellType : V → L) : Set (V × V) :=
  {p : V × V | p.1 ≠ p.2 ∧ cellType p.1 = cellType p.2}

/-- Ordered pairs of cells `(u, v)` with distinct cell-type annotations. -/
def betweenClusterPairs {V L : Type*} (cellType : V → L) : Set (V × V) :=
  {p : V × V | cellType p.1 ≠ cellType p.2}

/-- Unfolding lemma for `withinClusterPairs`. -/
theorem withinClusterPairs_def {V L : Type*} (cellType : V → L) :
    withinClusterPairs cellType = {p : V × V | p.1 ≠ p.2 ∧ cellType p.1 = cellType p.2} :=
  rfl

/-- Unfolding lemma for `betweenClusterPairs`. -/
theorem betweenClusterPairs_def {V L : Type*} (cellType : V → L) :
    betweenClusterPairs cellType = {p : V × V | cellType p.1 ≠ cellType p.2} :=
  rfl

/-- Membership criterion for `withinClusterPairs`. -/
@[simp, grind =]
theorem mem_withinClusterPairs_iff {V L : Type*} {cellType : V → L} {p : V × V} :
    p ∈ withinClusterPairs cellType ↔ p.1 ≠ p.2 ∧ cellType p.1 = cellType p.2 :=
  Iff.rfl

/-- Membership criterion for `betweenClusterPairs`. -/
@[simp, grind =]
theorem mem_betweenClusterPairs_iff {V L : Type*} {cellType : V → L} {p : V × V} :
    p ∈ betweenClusterPairs cellType ↔ cellType p.1 ≠ cellType p.2 :=
  Iff.rfl

/-- Any pair in `betweenClusterPairs` consists of distinct vertices. -/
theorem mem_betweenClusterPairs_ne {V L : Type*} {cellType : V → L} {p : V × V}
    (hp : p ∈ betweenClusterPairs cellType) : p.1 ≠ p.2 := fun h ↦
  hp (congrArg cellType h)

/-- Central order-statistic median of `d p.1 p.2` over a finite set of vertex pairs `S`, guarded
by `0` when `S` is empty. -/
noncomputable def pairSetMedianDistance {V : Type*} [Fintype V]
    (d : V → V → ℝ) (S : Set (V × V)) : ℝ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  if h : Nonempty S then
    have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
    exact ProbabilityTheory.centralSampleMedian fun i : Fin (Fintype.card S) ↦
      let p := (Fintype.equivFin S).symm i
      d p.1.1 p.1.2
  else
    exact 0

/-- When `S` is empty, `pairSetMedianDistance d S` equals `0`. -/
theorem pairSetMedianDistance_of_not_nonempty {V : Type*} [Fintype V]
    (d : V → V → ℝ) {S : Set (V × V)} (h : ¬ S.Nonempty) :
    pairSetMedianDistance d S = 0 := by
  classical
  have h' : ¬ Nonempty S := fun ⟨x⟩ ↦ h ⟨x.1, x.2⟩
  simp [pairSetMedianDistance, h']

/-- On the empty set of pairs, `pairSetMedianDistance` evaluates to `0`. -/
@[simp]
theorem pairSetMedianDistance_empty {V : Type*} [Fintype V] (d : V → V → ℝ) :
    pairSetMedianDistance d ∅ = 0 :=
  pairSetMedianDistance_of_not_nonempty d Set.not_nonempty_empty

/-- Explicit evaluation of `pairSetMedianDistance d S` via any finite enumeration `e : Fin K ≃ S`
with `[NeZero K]`. -/
theorem pairSetMedianDistance_eq_centralSampleMedian {V : Type*} [Fintype V]
    (d : V → V → ℝ) {S : Set (V × V)} {K : ℕ} [NeZero K] (e : Fin K ≃ S) :
    pairSetMedianDistance d S =
      ProbabilityTheory.centralSampleMedian fun i : Fin K ↦ d (e i).1.1 (e i).1.2 := by
  classical
  have hne : Nonempty S := ⟨e ⟨0, NeZero.pos K⟩⟩
  let _ : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = K := (Fintype.card_congr e).symm.trans (Fintype.card_fin K)
  simp only [pairSetMedianDistance, dite_eq_left]
  subst hcard
  let σ : Equiv.Perm (Fin (Fintype.card S)) := (Fintype.equivFin S).symm.trans e.symm
  have hcomp :
      (fun i : Fin (Fintype.card S) ↦ d ((Fintype.equivFin S).symm i).1.1
        ((Fintype.equivFin S).symm i).1.2) =
      (fun i : Fin (Fintype.card S) ↦ d (e i).1.1 (e i).1.2) ∘ σ := by
    ext i
    simp [σ]
  rw [hcomp]
  exact ProbabilityTheory.centralSampleMedian_comp_perm _ σ

/-- Nonnegativity of `pairSetMedianDistance` when `d` is nonnegative on `S`. -/
theorem pairSetMedianDistance_nonneg {V : Type*} [Fintype V]
    (d : V → V → ℝ) {S : Set (V × V)} (hd : ∀ p ∈ S, 0 ≤ d p.1 p.2) :
    0 ≤ pairSetMedianDistance d S := by
  by_cases hS : S.Nonempty
  · classical
    let _ : Fintype S := Fintype.ofFinite S
    have : Nonempty S := hS.to_subtype
    have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
    rw [pairSetMedianDistance_eq_centralSampleMedian d (Fintype.equivFin S).symm]
    exact ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg fun i ↦
      hd _ ((Fintype.equivFin S).symm i).2
  · rw [pairSetMedianDistance_of_not_nonempty d hS]

/-- Strict positivity of `pairSetMedianDistance` on a nonempty set of pairs with strictly
positive distances. -/
theorem pairSetMedianDistance_pos {V : Type*} [Fintype V]
    (d : V → V → ℝ) {S : Set (V × V)} (hS : S.Nonempty) (hd : ∀ p ∈ S, 0 < d p.1 p.2) :
    0 < pairSetMedianDistance d S := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Nonempty S := hS.to_subtype
  have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  rw [pairSetMedianDistance_eq_centralSampleMedian d (Fintype.equivFin S).symm]
  exact ProbabilityTheory.centralSampleMedian_pos_of_forall_pos fun i ↦
    hd _ ((Fintype.equivFin S).symm i).2

/-- Uniform lower bound on `pairSetMedianDistance` over a nonempty pair set `S`. -/
theorem le_pairSetMedianDistance_of_forall_le {V : Type*} [Fintype V]
    (d : V → V → ℝ) {S : Set (V × V)} (hS : S.Nonempty) {c : ℝ}
    (hc : ∀ p ∈ S, c ≤ d p.1 p.2) :
    c ≤ pairSetMedianDistance d S := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Nonempty S := hS.to_subtype
  have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  rw [pairSetMedianDistance_eq_centralSampleMedian d (Fintype.equivFin S).symm]
  exact ProbabilityTheory.le_centralSampleMedian_of_forall_le fun i ↦
    hc _ ((Fintype.equivFin S).symm i).2

/-- Uniform upper bound on `pairSetMedianDistance` over a nonempty pair set `S`. -/
theorem pairSetMedianDistance_le_of_forall_le {V : Type*} [Fintype V]
    (d : V → V → ℝ) {S : Set (V × V)} (hS : S.Nonempty) {c : ℝ}
    (hc : ∀ p ∈ S, d p.1 p.2 ≤ c) :
    pairSetMedianDistance d S ≤ c := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Nonempty S := hS.to_subtype
  have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
  rw [pairSetMedianDistance_eq_centralSampleMedian d (Fintype.equivFin S).symm]
  exact ProbabilityTheory.centralSampleMedian_le_of_forall_le fun i ↦
    hc _ ((Fintype.equivFin S).symm i).2

/-- Positive homogeneity of `pairSetMedianDistance` under nonnegative scaling `0 ≤ a`. -/
theorem pairSetMedianDistance_scale {V : Type*} [Fintype V]
    {a : ℝ} (ha : 0 ≤ a) (d : V → V → ℝ) (S : Set (V × V)) :
    pairSetMedianDistance (fun u v ↦ a * d u v) S = a * pairSetMedianDistance d S := by
  by_cases hS : S.Nonempty
  · classical
    let _ : Fintype S := Fintype.ofFinite S
    have : Nonempty S := hS.to_subtype
    have : NeZero (Fintype.card S) := ⟨Fintype.card_ne_zero⟩
    rw [pairSetMedianDistance_eq_centralSampleMedian _ (Fintype.equivFin S).symm,
      pairSetMedianDistance_eq_centralSampleMedian _ (Fintype.equivFin S).symm]
    exact ProbabilityTheory.centralSampleMedian_smul ha _
  · rw [pairSetMedianDistance_of_not_nonempty _ hS,
      pairSetMedianDistance_of_not_nonempty _ hS, mul_zero]

/-- Median distance between distinct cells of the same cell type. -/
noncomputable def withinMedianDistance {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) : ℝ :=
  pairSetMedianDistance d (withinClusterPairs cellType)

/-- Unfolding lemma for `withinMedianDistance`. -/
theorem withinMedianDistance_def {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) :
    withinMedianDistance d cellType = pairSetMedianDistance d (withinClusterPairs cellType) :=
  rfl

/-- Median distance between cells of different cell types. -/
noncomputable def betweenMedianDistance {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) : ℝ :=
  pairSetMedianDistance d (betweenClusterPairs cellType)

/-- Unfolding lemma for `betweenMedianDistance`. -/
theorem betweenMedianDistance_def {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) :
    betweenMedianDistance d cellType = pairSetMedianDistance d (betweenClusterPairs cellType) :=
  rfl

/-- **Cell-group separation** $C$ (Section VI, line 376): ratio of the median distance between
cells of different cell types to the median distance between distinct cells of the same cell
type. -/
noncomputable def cellGroupSeparation {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) : ℝ :=
  betweenMedianDistance d cellType / withinMedianDistance d cellType

/-- Unfolding lemma for `cellGroupSeparation`. -/
theorem cellGroupSeparation_def {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) :
    cellGroupSeparation d cellType =
      betweenMedianDistance d cellType / withinMedianDistance d cellType :=
  rfl

/-- Nonnegativity of `withinMedianDistance` for nonnegative dissimilarities. -/
theorem withinMedianDistance_nonneg {V L : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ u v : V, 0 ≤ d u v) (cellType : V → L) :
    0 ≤ withinMedianDistance d cellType :=
  pairSetMedianDistance_nonneg d fun p _ ↦ hd p.1 p.2

/-- Nonnegativity of `betweenMedianDistance` for nonnegative dissimilarities. -/
theorem betweenMedianDistance_nonneg {V L : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ u v : V, 0 ≤ d u v) (cellType : V → L) :
    0 ≤ betweenMedianDistance d cellType :=
  pairSetMedianDistance_nonneg d fun p _ ↦ hd p.1 p.2

/-- Nonnegativity of `cellGroupSeparation` for nonnegative dissimilarities. -/
theorem cellGroupSeparation_nonneg {V L : Type*} [Fintype V]
    {d : V → V → ℝ} (hd : ∀ u v : V, 0 ≤ d u v) (cellType : V → L) :
    0 ≤ cellGroupSeparation d cellType :=
  div_nonneg (betweenMedianDistance_nonneg hd cellType) (withinMedianDistance_nonneg hd cellType)

/-- Scaling `d` by `0 ≤ a` scales `withinMedianDistance` by `a`. -/
theorem withinMedianDistance_scale {V L : Type*} [Fintype V]
    {a : ℝ} (ha : 0 ≤ a) (d : V → V → ℝ) (cellType : V → L) :
    withinMedianDistance (fun u v ↦ a * d u v) cellType = a * withinMedianDistance d cellType :=
  pairSetMedianDistance_scale ha d (withinClusterPairs cellType)

/-- Scaling `d` by `0 ≤ a` scales `betweenMedianDistance` by `a`. -/
theorem betweenMedianDistance_scale {V L : Type*} [Fintype V]
    {a : ℝ} (ha : 0 ≤ a) (d : V → V → ℝ) (cellType : V → L) :
    betweenMedianDistance (fun u v ↦ a * d u v) cellType = a * betweenMedianDistance d cellType :=
  pairSetMedianDistance_scale ha d (betweenClusterPairs cellType)

/-- Positive scale invariance of `cellGroupSeparation`: multiplying all pairwise distances by
`a > 0` leaves `cellGroupSeparation` unchanged. -/
theorem cellGroupSeparation_scale {V L : Type*} [Fintype V]
    {a : ℝ} (ha : 0 < a) (d : V → V → ℝ) (cellType : V → L) :
    cellGroupSeparation (fun u v ↦ a * d u v) cellType = cellGroupSeparation d cellType := by
  rw [cellGroupSeparation_def, betweenMedianDistance_scale ha.le,
    withinMedianDistance_scale ha.le, mul_div_mul_left _ _ ha.ne', ← cellGroupSeparation_def]

/-- Quantitative lower bound on `cellGroupSeparation`: if distinct same-type pairs have positive
distances bounded above by `r_in` and different-type pairs have distances bounded below by
`r_out ≥ 0`, then `r_out / r_in ≤ cellGroupSeparation d cellType`. -/
theorem le_cellGroupSeparation_of_separated {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) {r_in r_out : ℝ}
    (hwithin_ne : (withinClusterPairs cellType).Nonempty)
    (hbetween_ne : (betweenClusterPairs cellType).Nonempty)
    (hr_out_nonneg : 0 ≤ r_out)
    (hwithin_pos : ∀ u v : V, u ≠ v → cellType u = cellType v → 0 < d u v)
    (hwithin_le : ∀ u v : V, u ≠ v → cellType u = cellType v → d u v ≤ r_in)
    (hbetween_ge : ∀ u v : V, cellType u ≠ cellType v → r_out ≤ d u v) :
    r_out / r_in ≤ cellGroupSeparation d cellType := by
  have hwithin_med_pos : 0 < withinMedianDistance d cellType :=
    pairSetMedianDistance_pos d hwithin_ne fun p hp ↦ hwithin_pos p.1 p.2 hp.1 hp.2
  have hwithin_med_le : withinMedianDistance d cellType ≤ r_in :=
    pairSetMedianDistance_le_of_forall_le d hwithin_ne fun p hp ↦ hwithin_le p.1 p.2 hp.1 hp.2
  have hbetween_med_ge : r_out ≤ betweenMedianDistance d cellType :=
    le_pairSetMedianDistance_of_forall_le d hbetween_ne fun p hp ↦ hbetween_ge p.1 p.2 hp
  rw [cellGroupSeparation_def]
  exact le_trans
    (div_le_div_of_nonneg_left hr_out_nonneg hwithin_med_pos hwithin_med_le)
    (div_le_div_of_nonneg_right hbetween_med_ge hwithin_med_pos.le)

/-- Strict separation corollary: when `0 < r_in < r_out` under the hypotheses of
`le_cellGroupSeparation_of_separated`, the cell-group separation satisfies
`1 < cellGroupSeparation d cellType`. -/
theorem one_lt_cellGroupSeparation_of_separated {V L : Type*} [Fintype V]
    (d : V → V → ℝ) (cellType : V → L) {r_in r_out : ℝ}
    (hwithin_ne : (withinClusterPairs cellType).Nonempty)
    (hbetween_ne : (betweenClusterPairs cellType).Nonempty)
    (hr_in_pos : 0 < r_in)
    (hr_lt : r_in < r_out)
    (hwithin_pos : ∀ u v : V, u ≠ v → cellType u = cellType v → 0 < d u v)
    (hwithin_le : ∀ u v : V, u ≠ v → cellType u = cellType v → d u v ≤ r_in)
    (hbetween_ge : ∀ u v : V, cellType u ≠ cellType v → r_out ≤ d u v) :
    1 < cellGroupSeparation d cellType := by
  have hbound : r_out / r_in ≤ cellGroupSeparation d cellType :=
    le_cellGroupSeparation_of_separated d cellType hwithin_ne hbetween_ne
      (le_trans hr_in_pos.le hr_lt.le) hwithin_pos hwithin_le hbetween_ge
  exact lt_of_lt_of_le ((one_lt_div hr_in_pos).mpr hr_lt) hbound

end CellGroupSeparation

/-! ### 4. Multi-stage mouse oocyte developmental separation witness on `Fin 6` -/

section OocyteWitness

/-- Three macroscopic mouse oocyte developmental stages distinguished in Section VI (line 374):
non-growing primordial oocytes (`primordial`), growing primary/secondary/tertiary oocytes
(`growing`), and fully-grown antral oocytes (`antral`). -/
inductive OocyteStage : Type
  | primordial
  | growing
  | antral
  deriving DecidableEq, Repr

/-- Stage assignment for a 6-cell mouse oocyte cohort (`0, 1` primordial; `2, 3` growing;
`4, 5` antral). -/
def oocyteStage : Fin 6 → OocyteStage
  | 0 => .primordial
  | 1 => .primordial
  | 2 => .growing
  | 3 => .growing
  | 4 => .antral
  | 5 => .antral

/-- One-dimensional developmental trajectory coordinate for the 6-cell oocyte cohort. -/
def oocyteProfile : Fin 6 → ℝ :=
  ![0, 1, 10, 11, 20, 21]

/-- Pairwise Euclidean distance along `oocyteProfile` on `Fin 6`. -/
def oocyteDist (i j : Fin 6) : ℝ :=
  |oocyteProfile i - oocyteProfile j|

/-- Example `5 × 6` gene-by-cell expression count matrix for the 6-cell oocyte cohort: genes `0`,
`1`, `2` are detected in `3` or `4` cells and pass `scanpyDefaultMinCells = 3`, whereas genes
`3` and `4` are detected in fewer than `3` cells and are filtered out. -/
def oocyteExpressionCount : Matrix (Fin 5) (Fin 6) ℕ :=
  Matrix.of fun g c ↦
    match g, c with
    | 0, 0 => 5 | 0, 1 => 4 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 0 | 0, 5 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 6 | 1, 3 => 7 | 1, 4 => 1 | 1, 5 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 8 | 2, 5 => 9
    | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => 0 | 3, 4 => 0 | 3, 5 => 0
    | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 2 | 4, 3 => 0 | 4, 4 => 0 | 4, 5 => 1

/-- Under `scanpyDefaultMinCells = 3`, genes `0`, `1`, `2` are retained and `2` sparse genes are
filtered out on `oocyteExpressionCount`. -/
theorem oocyteExpressionCount_filtering :
    expressedGeneFinset oocyteExpressionCount scanpyDefaultMinCells = {0, 1, 2} ∧
      filteredOutGeneCount oocyteExpressionCount scanpyDefaultMinCells = 2 := by
  have hfinset : expressedGeneFinset oocyteExpressionCount scanpyDefaultMinCells = {0, 1, 2} := by
    decide
  refine ⟨hfinset, ?_⟩
  simp [filteredOutGeneCount, hfinset]

private def oocyteWithinPair : Fin 6 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 0), (2, 3), (3, 2), (4, 5), (5, 4)]

private def oocyteWithinInv : Fin 6 × Fin 6 → Fin 6
  | (0, 1) => 0
  | (1, 0) => 1
  | (2, 3) => 2
  | (3, 2) => 3
  | (4, 5) => 4
  | (5, 4) => 5
  | _ => 0

private def oocyteWithinEquiv : Fin 6 ≃ withinClusterPairs oocyteStage where
  toFun i :=
    ⟨oocyteWithinPair i,
      by fin_cases i <;> simp only [mem_withinClusterPairs_iff, oocyteWithinPair] <;> decide⟩
  invFun p := oocyteWithinInv p.1
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    rw [mem_withinClusterPairs_iff] at hp
    apply Subtype.ext
    change oocyteWithinPair (oocyteWithinInv (a, b)) = (a, b)
    revert hp
    fin_cases a <;> fin_cases b <;>
      first
      | exact fun hp ↦ absurd hp (by decide)
      | exact fun _ ↦ by decide

/-- Exact within-cluster median distance for the 6-cell oocyte cohort (`= 1`). -/
theorem withinMedianDistance_oocyteDist :
    withinMedianDistance oocyteDist oocyteStage = 1 := by
  rw [withinMedianDistance_def, pairSetMedianDistance_eq_centralSampleMedian _ oocyteWithinEquiv]
  have hconst :
      (fun i : Fin 6 ↦ oocyteDist (oocyteWithinEquiv i).1.1 (oocyteWithinEquiv i).1.2) =
        fun _ : Fin 6 ↦ (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [oocyteWithinEquiv, oocyteWithinPair, oocyteDist, oocyteProfile] <;>
      norm_num
  rw [hconst, ProbabilityTheory.centralSampleMedian_const]

private def oocyteBetweenPair : Fin 24 → Fin 6 × Fin 6 :=
  ![(1, 2), (2, 1), (3, 4), (4, 3),
    (0, 2), (2, 0), (1, 3), (3, 1), (2, 4), (4, 2), (3, 5), (5, 3),
    (0, 3), (3, 0), (2, 5), (5, 2),
    (1, 4), (4, 1),
    (0, 4), (4, 0), (1, 5), (5, 1),
    (0, 5), (5, 0)]

private def oocyteBetweenInv : Fin 6 × Fin 6 → Fin 24
  | (1, 2) => 0  | (2, 1) => 1  | (3, 4) => 2  | (4, 3) => 3
  | (0, 2) => 4  | (2, 0) => 5  | (1, 3) => 6  | (3, 1) => 7
  | (2, 4) => 8  | (4, 2) => 9  | (3, 5) => 10 | (5, 3) => 11
  | (0, 3) => 12 | (3, 0) => 13 | (2, 5) => 14 | (5, 2) => 15
  | (1, 4) => 16 | (4, 1) => 17
  | (0, 4) => 18 | (4, 0) => 19 | (1, 5) => 20 | (5, 1) => 21
  | (0, 5) => 22 | (5, 0) => 23
  | _ => 0

private def oocyteBetweenEquiv : Fin 24 ≃ betweenClusterPairs oocyteStage where
  toFun i :=
    ⟨oocyteBetweenPair i,
      by fin_cases i <;> simp only [mem_betweenClusterPairs_iff, oocyteBetweenPair] <;> decide⟩
  invFun p := oocyteBetweenInv p.1
  left_inv i := by fin_cases i <;> decide
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hp⟩
    rw [mem_betweenClusterPairs_iff] at hp
    apply Subtype.ext
    change oocyteBetweenPair (oocyteBetweenInv (a, b)) = (a, b)
    revert hp
    fin_cases a <;> fin_cases b <;>
      first
      | exact fun hp ↦ absurd hp (by decide)
      | exact fun _ ↦ by decide

private def oocyteBetweenSortedNat : Fin 24 → ℕ :=
  ![9, 9, 9, 9, 10, 10, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 19, 19, 20, 20, 20, 20, 21, 21]

private def oocyteBetweenSorted (i : Fin 24) : ℝ :=
  (oocyteBetweenSortedNat i : ℝ)

private lemma oocyteBetween_tuple_eq :
    (fun i : Fin 24 ↦ oocyteDist (oocyteBetweenEquiv i).1.1 (oocyteBetweenEquiv i).1.2) =
      oocyteBetweenSorted := by
  ext i
  fin_cases i <;>
    simp [oocyteBetweenEquiv, oocyteBetweenPair, oocyteBetweenSorted,
      oocyteBetweenSortedNat, oocyteDist, oocyteProfile] <;>
    norm_num

/-- Exact between-cluster median distance for the 6-cell oocyte cohort (`= 21 / 2`). -/
theorem betweenMedianDistance_oocyteDist :
    betweenMedianDistance oocyteDist oocyteStage = 21 / 2 := by
  rw [betweenMedianDistance_def,
    pairSetMedianDistance_eq_centralSampleMedian _ oocyteBetweenEquiv, oocyteBetween_tuple_eq,
    ProbabilityTheory.centralSampleMedian_two_mul 12]
  have h11 : TauCeti.orderStatistic (⟨12 - 1, by omega⟩ : Fin 24) oocyteBetweenSorted = 10 := by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.orderStatistic_le_iff]
      have hcard :
          (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSorted i ≤ 10).card = 12 := by
        have hnat :
            (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSortedNat i ≤ 10).card = 12 := by
          decide
        simpa [oocyteBetweenSorted, Nat.cast_le] using hnat
      rw [hcard]
      decide
    · refine not_lt.mp fun hlt ↦ ?_
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hcard :
          (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSorted i < 10).card = 4 := by
        have hnat :
            (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSortedNat i < 10).card = 4 := by
          decide
        simpa [oocyteBetweenSorted, Nat.cast_lt] using hnat
      rw [hcard] at hlt
      exact absurd hlt (by decide)
  have h12 : TauCeti.orderStatistic (⟨12, by omega⟩ : Fin 24) oocyteBetweenSorted = 11 := by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.orderStatistic_le_iff]
      have hcard :
          (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSorted i ≤ 11).card = 16 := by
        have hnat :
            (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSortedNat i ≤ 11).card = 16 := by
          decide
        simpa [oocyteBetweenSorted, Nat.cast_le] using hnat
      rw [hcard]
      decide
    · refine not_lt.mp fun hlt ↦ ?_
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hcard :
          (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSorted i < 11).card = 12 := by
        have hnat :
            (Finset.univ.filter fun i : Fin 24 ↦ oocyteBetweenSortedNat i < 11).card = 12 := by
          decide
        simpa [oocyteBetweenSorted, Nat.cast_lt] using hnat
      rw [hcard] at hlt
      exact absurd hlt (by decide)
  rw [h11, h12]
  norm_num

/-- Exact cell-group separation `C = 21 / 2` (and hence `9 ≤ C` and `1 < C`) on the multi-stage
mouse oocyte witness across primordial, growing, and antral stages. -/
theorem cellGroupSeparation_oocyteDist :
    cellGroupSeparation oocyteDist oocyteStage = 21 / 2 := by
  rw [cellGroupSeparation_def, betweenMedianDistance_oocyteDist, withinMedianDistance_oocyteDist,
    div_one]

/-- Strict cell-group separation `1 < C` on the multi-stage oocyte witness. -/
theorem one_lt_cellGroupSeparation_oocyteDist :
    1 < cellGroupSeparation oocyteDist oocyteStage := by
  rw [cellGroupSeparation_oocyteDist]
  norm_num

/-- Exact recovery of oocyte developmental stages as connected components of the
`1`-nearest-neighbor graph on the 6-cell cohort. -/
theorem kNearestNeighborGraph_oocyteDist_one_adj (i j : Fin 6) :
    (kNearestNeighborGraph oocyteDist 1).Adj i j ↔ i ≠ j ∧ oocyteStage i = oocyteStage j := by
  have h1 : ∀ u w : Fin 6, oocyteStage w = oocyteStage u → oocyteDist u w ≤ 1 := by
    intro u w
    fin_cases u <;> fin_cases w <;> simp [oocyteStage, oocyteDist, oocyteProfile] <;> norm_num
  have h9 : ∀ u w : Fin 6, oocyteStage w ≠ oocyteStage u → 9 ≤ oocyteDist u w := by
    intro u w
    fin_cases u <;> fin_cases w <;> simp [oocyteStage, oocyteDist, oocyteProfile] <;> norm_num
  have hsize : ∀ u : Fin 6, 2 ≤ {w : Fin 6 | oocyteStage w = oocyteStage u}.ncard := by
    intro u
    fin_cases u
    · have hs : ({w : Fin 6 | oocyteStage w = oocyteStage ⟨0, by omega⟩} : Set (Fin 6)) =
          {0, 1} := by
        ext w; fin_cases w <;> simp [oocyteStage]
      rw [hs, Set.ncard_pair (by decide)]
    · have hs : ({w : Fin 6 | oocyteStage w = oocyteStage ⟨1, by omega⟩} : Set (Fin 6)) =
          {0, 1} := by
        ext w; fin_cases w <;> simp [oocyteStage]
      rw [hs, Set.ncard_pair (by decide)]
    · have hs : ({w : Fin 6 | oocyteStage w = oocyteStage ⟨2, by omega⟩} : Set (Fin 6)) =
          {2, 3} := by
        ext w; fin_cases w <;> simp [oocyteStage]
      rw [hs, Set.ncard_pair (by decide)]
    · have hs : ({w : Fin 6 | oocyteStage w = oocyteStage ⟨3, by omega⟩} : Set (Fin 6)) =
          {2, 3} := by
        ext w; fin_cases w <;> simp [oocyteStage]
      rw [hs, Set.ncard_pair (by decide)]
    · have hs : ({w : Fin 6 | oocyteStage w = oocyteStage ⟨4, by omega⟩} : Set (Fin 6)) =
          {4, 5} := by
        ext w; fin_cases w <;> simp [oocyteStage]
      rw [hs, Set.ncard_pair (by decide)]
    · have hs : ({w : Fin 6 | oocyteStage w = oocyteStage ⟨5, by omega⟩} : Set (Fin 6)) =
          {4, 5} := by
        ext w; fin_cases w <;> simp [oocyteStage]
      rw [hs, Set.ncard_pair (by decide)]
  refine ⟨fun hadj ↦ ⟨hadj.ne,
    kNearestNeighborGraph_same_label_of_threshold_separated oocyteDist oocyteStage 1
      (by norm_num : (1 : ℝ) < 9) hsize h1 h9 hadj⟩, ?_⟩
  rintro ⟨hne, hst⟩
  rw [kNearestNeighborGraph_adj]
  refine Or.inl ⟨hne, ?_⟩
  have hempty :
      ({w : Fin 6 | w ≠ i ∧ oocyteDist i w < oocyteDist i j} : Set (Fin 6)) = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hwi
    by_cases hwst : oocyteStage w = oocyteStage i
    · have hij : oocyteDist i j = 1 := by
        fin_cases i <;> fin_cases j <;> revert hne hst <;>
          simp [oocyteStage, oocyteDist, oocyteProfile] <;> norm_num
      have hiw : oocyteDist i w = 1 := by
        fin_cases i <;> fin_cases w <;> revert hwi hwst <;>
          simp [oocyteStage, oocyteDist, oocyteProfile] <;> norm_num
      linarith
    · exact le_trans (h1 i j hst.symm) (le_trans (by norm_num) (h9 i w hwst))
  rw [hempty]
  simp

end OocyteWitness

end Papers.arxiv_2203_01720
