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

public import Papers.arxiv_2203_01720.BifurcationAndComplexity
public import Papers.arxiv_2203_01720.TopologicalDataAnalysis
public import Papers.arxiv_2203_01720.SingleCellTranscriptomics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Truncated Contagion Pipeline and Benchmark Witnesses

Integrates the noisy geometric network models (`NoisyGeometricNetworks`), synchronous Watts
threshold dynamics (`WattsThresholdModel`), full and truncated contagion embeddings
(`ContagionMaps`), bifurcation regimes and complexity bounds (`BifurcationAndComplexity`),
Vietoris–Rips persistent homology over $\mathbb{Z}_2$ (`TopologicalDataAnalysis`), and
cell-group separation metrics (`SingleCellTranscriptomics`) from Florian Klimm, *Topological data
analysis of truncated contagion maps*, `arXiv:2203.01720v1`, under standard Lean axioms.

## Main declarations

- **Contagion-map persistent homology**: `contagionPersistenceDiagram`,
  `fullContagionPersistenceDiagram`, `finiteDimensional_contagionPersistenceDiagram`,
  `finiteDimensional_fullContagionPersistenceDiagram`,
  `contagionPersistenceDiagram_card_eq_full`,
  `truncatedContagionEmbedding_eq_full_of_globalCascade`, and
  `contagionPersistenceDiagram_eq_full_of_globalCascade`.
- **Contagion-map cell-group separation and two-cluster witness**:
  `contagionCellGroupSeparation`, `fullContagionCellGroupSeparation`,
  `contagionCellGroupSeparation_nonneg`, `fullContagionCellGroupSeparation_nonneg`,
  `contagionCellGroupSeparation_card_eq_full`,
  `contagionCellGroupSeparation_eq_full_of_globalCascade`, `twoClusterCellGraph`,
  `twoClusterCellType`, `dist_truncatedContagionEmbedding_twoClusterCellGraph_same`,
  `dist_truncatedContagionEmbedding_twoClusterCellGraph_diff`, and
  `twoClusterCellGraph_separation_witness`.
- **Joint intended-domain benchmark witnesses**: `isExclusivelyANC_benchmark_fifty`,
  `heuristicTruncation_fifty`, `pipeline_witness_fourHundred`, and `pipeline_witness_fifty`.

## Source correspondence

- `topologicalAnalysisTruncated.tex`, Sections II.C–II.E, III, V,
  and VI:
  - End-to-end Vietoris–Rips persistent homology of full and $s$-truncated contagion embeddings
    and exact recovery at $s = N$ or upon global cascade: `contagionPersistenceDiagram`,
    `fullContagionPersistenceDiagram`, `contagionPersistenceDiagram_card_eq_full`,
    `contagionPersistenceDiagram_eq_full_of_globalCascade`.
  - End-to-end cell-group separation ratio $C$ on contagion embeddings and two-cluster separation:
    `contagionCellGroupSeparation`, `fullContagionCellGroupSeparation`,
    `contagionCellGroupSeparation_card_eq_full`,
    `contagionCellGroupSeparation_eq_full_of_globalCascade`,
    `twoClusterCellGraph_separation_witness`.
  - Noisy ring lattice benchmarks $\mathrm{NRL}(400, 6, 2)$ ($\alpha = 1/3$, $T = 0.3$, $s^* = 40$)
    and $\mathrm{NRL}(50, 2, 2)$ ($\alpha = 1$, $T = 0.3$, $s^* = 5$):
    `pipeline_witness_fourHundred`, `pipeline_witness_fifty`.
-/

@[expose] public section

namespace Papers.arxiv_2203_01720

open CategoryTheory PaperLib.CategoryTheory

/-! ### 1. End-to-end contagion-map persistent homology -/

section ContagionPersistentHomology

universe u

/-- Degree-`k` Vietoris–Rips persistent homology diagram over `ZMod 2` for the `s`-truncated
contagion embedding `truncatedContagionEmbedding G T s` in `EuclideanSpace ℝ V`. -/
noncomputable def contagionPersistenceDiagram {V : Type u} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (s k : ℕ) : Preorder.Diagram ℝ (ModuleCat.{u} (ZMod 2)) :=
  vietorisRipsPersistenceDiagram
    (fun i j ↦ dist (truncatedContagionEmbedding G T s i) (truncatedContagionEmbedding G T s j)) k

/-- Definitional unfolding of `contagionPersistenceDiagram`. -/
theorem contagionPersistenceDiagram_def {V : Type u} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (s k : ℕ) :
    contagionPersistenceDiagram G T s k =
      vietorisRipsPersistenceDiagram
        (fun i j ↦
          dist (truncatedContagionEmbedding G T s i) (truncatedContagionEmbedding G T s j)) k :=
  rfl

/-- Degree-`k` Vietoris–Rips persistent homology diagram over `ZMod 2` for the full contagion
embedding `fullContagionEmbedding G T` in `EuclideanSpace ℝ V`. -/
noncomputable def fullContagionPersistenceDiagram {V : Type u} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (k : ℕ) : Preorder.Diagram ℝ (ModuleCat.{u} (ZMod 2)) :=
  vietorisRipsPersistenceDiagram
    (fun i j ↦ dist (fullContagionEmbedding G T i) (fullContagionEmbedding G T j)) k

/-- Definitional unfolding of `fullContagionPersistenceDiagram`. -/
theorem fullContagionPersistenceDiagram_def {V : Type u} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (k : ℕ) :
    fullContagionPersistenceDiagram G T k =
      vietorisRipsPersistenceDiagram
        (fun i j ↦ dist (fullContagionEmbedding G T i) (fullContagionEmbedding G T j)) k :=
  rfl

/-- Every scale fiber of `contagionPersistenceDiagram G T s k` on a finite vertex set `V` is
finite-dimensional over `ZMod 2`. -/
theorem finiteDimensional_contagionPersistenceDiagram {V : Type u} [Fintype V]
    (G : SimpleGraph V) (T : ℝ) (s k : ℕ) (α : ℝ) :
    FiniteDimensional (ZMod 2) ((contagionPersistenceDiagram G T s k).obj α) :=
  finiteDimensional_vietorisRipsPersistenceDiagram _ k α

/-- Every scale fiber of `fullContagionPersistenceDiagram G T k` on a finite vertex set `V` is
finite-dimensional over `ZMod 2`. -/
theorem finiteDimensional_fullContagionPersistenceDiagram {V : Type u} [Fintype V]
    (G : SimpleGraph V) (T : ℝ) (k : ℕ) (α : ℝ) :
    FiniteDimensional (ZMod 2) ((fullContagionPersistenceDiagram G T k).obj α) :=
  finiteDimensional_vietorisRipsPersistenceDiagram _ k α

/-- Exact persistent-homology recovery at `s = Fintype.card V`: for `0 ≤ T`, the truncated
contagion persistence diagram coincides with the full contagion persistence diagram. -/
theorem contagionPersistenceDiagram_card_eq_full {V : Type u} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) (k : ℕ) :
    contagionPersistenceDiagram G T (Fintype.card V) k = fullContagionPersistenceDiagram G T k := by
  rw [contagionPersistenceDiagram_def, fullContagionPersistenceDiagram_def,
    truncatedContagionEmbedding_card_eq_full G hT]

/-- If every cluster-seeded contagion reaches a global cascade by step `s₀ ≤ s`, then
`truncatedContagionEmbedding G T s` coincides with `fullContagionEmbedding G T`. -/
theorem truncatedContagionEmbedding_eq_full_of_globalCascade {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T : ℝ} {s₀ s : ℕ}
    (hgc : ∀ j : V, wtmActiveSet G T (clusterSeed G j) s₀ = Finset.univ) (hs : s₀ ≤ s) :
    truncatedContagionEmbedding G T s = fullContagionEmbedding G T := by
  have hmat := truncatedContagionMatrix_eq_full_of_globalCascade hgc hs
  ext i j
  simp only [truncatedContagionEmbedding_apply, fullContagionEmbedding_apply,
    ← truncatedContagionMatrix_apply, ← fullContagionMatrix_apply]
  exact congrArg (Nat.cast : ℕ → ℝ) (congrFun (congrFun hmat i) j)

/-- If every cluster-seeded contagion reaches a global cascade by step `s₀ ≤ s`, then
`contagionPersistenceDiagram G T s k` equals `fullContagionPersistenceDiagram G T k`. -/
theorem contagionPersistenceDiagram_eq_full_of_globalCascade {V : Type u} [Fintype V]
    {G : SimpleGraph V} {T : ℝ} {s₀ s : ℕ}
    (hgc : ∀ j : V, wtmActiveSet G T (clusterSeed G j) s₀ = Finset.univ) (hs : s₀ ≤ s) (k : ℕ) :
    contagionPersistenceDiagram G T s k = fullContagionPersistenceDiagram G T k := by
  rw [contagionPersistenceDiagram_def, fullContagionPersistenceDiagram_def,
    truncatedContagionEmbedding_eq_full_of_globalCascade hgc hs]

end ContagionPersistentHomology

/-! ### 2. End-to-end contagion-map cell-group separation and two-cluster witness -/

section ContagionCellGroupSeparation

/-- Cell-group separation ratio $C$ computed from pairwise Euclidean distances of the
`s`-truncated contagion map embedding `truncatedContagionEmbedding G T s`. -/
noncomputable def contagionCellGroupSeparation {V L : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (s : ℕ) (cellType : V → L) : ℝ :=
  cellGroupSeparation
    (fun i j ↦ dist (truncatedContagionEmbedding G T s i) (truncatedContagionEmbedding G T s j))
    cellType

/-- Definitional unfolding of `contagionCellGroupSeparation`. -/
theorem contagionCellGroupSeparation_def {V L : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (s : ℕ) (cellType : V → L) :
    contagionCellGroupSeparation G T s cellType =
      cellGroupSeparation
        (fun i j ↦
          dist (truncatedContagionEmbedding G T s i) (truncatedContagionEmbedding G T s j))
        cellType :=
  rfl

/-- Cell-group separation ratio $C$ computed from pairwise Euclidean distances of the full
contagion map embedding `fullContagionEmbedding G T`. -/
noncomputable def fullContagionCellGroupSeparation {V L : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (cellType : V → L) : ℝ :=
  cellGroupSeparation
    (fun i j ↦ dist (fullContagionEmbedding G T i) (fullContagionEmbedding G T j)) cellType

/-- Definitional unfolding of `fullContagionCellGroupSeparation`. -/
theorem fullContagionCellGroupSeparation_def {V L : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (cellType : V → L) :
    fullContagionCellGroupSeparation G T cellType =
      cellGroupSeparation
        (fun i j ↦ dist (fullContagionEmbedding G T i) (fullContagionEmbedding G T j)) cellType :=
  rfl

/-- Nonnegativity of `contagionCellGroupSeparation`. -/
theorem contagionCellGroupSeparation_nonneg {V L : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (s : ℕ) (cellType : V → L) :
    0 ≤ contagionCellGroupSeparation G T s cellType :=
  cellGroupSeparation_nonneg (fun _ _ ↦ dist_nonneg) cellType

/-- Nonnegativity of `fullContagionCellGroupSeparation`. -/
theorem fullContagionCellGroupSeparation_nonneg {V L : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (cellType : V → L) :
    0 ≤ fullContagionCellGroupSeparation G T cellType :=
  cellGroupSeparation_nonneg (fun _ _ ↦ dist_nonneg) cellType

/-- Exact cell-group separation recovery at `s = Fintype.card V` for `0 ≤ T`. -/
theorem contagionCellGroupSeparation_card_eq_full {V L : Type*} [Fintype V] (G : SimpleGraph V)
    {T : ℝ} (hT : 0 ≤ T) (cellType : V → L) :
    contagionCellGroupSeparation G T (Fintype.card V) cellType =
      fullContagionCellGroupSeparation G T cellType := by
  rw [contagionCellGroupSeparation_def, fullContagionCellGroupSeparation_def,
    truncatedContagionEmbedding_card_eq_full G hT]

/-- Exact cell-group separation recovery when every cluster-seeded contagion reaches a global
cascade by step `s₀ ≤ s`. -/
theorem contagionCellGroupSeparation_eq_full_of_globalCascade {V L : Type*} [Fintype V]
    {G : SimpleGraph V} {T : ℝ} {s₀ s : ℕ}
    (hgc : ∀ j : V, wtmActiveSet G T (clusterSeed G j) s₀ = Finset.univ) (hs : s₀ ≤ s)
    (cellType : V → L) :
    contagionCellGroupSeparation G T s cellType =
      fullContagionCellGroupSeparation G T cellType := by
  rw [contagionCellGroupSeparation_def, fullContagionCellGroupSeparation_def,
    truncatedContagionEmbedding_eq_full_of_globalCascade hgc hs]

/-- Two-component simple graph on `Fin 4` consisting of two disjoint edges `{0, 1}` and
`{2, 3}`. -/
def twoClusterCellGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ i.val / 2 = j.val / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Two-group cell-type annotation on `Fin 4` assigning label `0` to `{0, 1}` and `1` to
`{2, 3}`. -/
def twoClusterCellType (i : Fin 4) : Fin 2 :=
  ⟨i.val / 2, by omega⟩

private lemma twoClusterCellType_eq_iff (i j : Fin 4) :
    twoClusterCellType i = twoClusterCellType j ↔ i.val / 2 = j.val / 2 := by
  simp [twoClusterCellType, Fin.ext_iff]

private def twoClusterComponent (c : Fin 2) : Finset (Fin 4) :=
  Finset.univ.filter fun i : Fin 4 ↦ twoClusterCellType i = c

private lemma mem_twoClusterComponent_iff {c : Fin 2} {i : Fin 4} :
    i ∈ twoClusterComponent c ↔ twoClusterCellType i = c := by
  simp [twoClusterComponent]

private lemma clusterSeed_twoClusterCellGraph (j : Fin 4) :
    clusterSeed twoClusterCellGraph j = twoClusterComponent (twoClusterCellType j) := by
  ext i
  rw [mem_clusterSeed_iff, mem_twoClusterComponent_iff, twoClusterCellType_eq_iff]
  change (i = j ∨ j ≠ i ∧ j.val / 2 = i.val / 2) ↔ i.val / 2 = j.val / 2
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | ⟨_, h⟩)
    · rfl
    · exact h.symm
  · by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr ⟨Ne.symm hij, h.symm⟩

private lemma wtmStep_twoClusterComponent {T : ℝ} (hT : 0 ≤ T) (c : Fin 2) :
    wtmStep twoClusterCellGraph T (twoClusterComponent c) = twoClusterComponent c := by
  ext i
  rw [mem_wtmStep_iff]
  refine ⟨fun hi ↦ hi.elim id fun hact ↦ ?_, Or.inl⟩
  by_contra hnot
  have hcnt0 : activeNeighborCount twoClusterCellGraph (twoClusterComponent c) i = 0 := by
    by_contra hpos
    obtain ⟨m, hm, hadj⟩ := activeNeighborCount_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    rw [mem_twoClusterComponent_iff] at hm
    have hsame : twoClusterCellType i = twoClusterCellType m :=
      (twoClusterCellType_eq_iff i m).mpr hadj.2
    exact hnot (mem_twoClusterComponent_iff.mpr (hsame.trans hm))
  have hmul := (activatesAt_iff_mul_lt hT).mp hact
  rw [hcnt0, Nat.cast_zero] at hmul
  linarith [mul_nonneg hT (Nat.cast_nonneg ((twoClusterCellGraph.neighborSet i).ncard))]

private lemma wtmActiveSet_twoClusterComponent {T : ℝ} (hT : 0 ≤ T) (c : Fin 2) (t : ℕ) :
    wtmActiveSet twoClusterCellGraph T (twoClusterComponent c) t = twoClusterComponent c := by
  induction t with
  | zero => exact wtmActiveSet_zero _ _ _
  | succ t ih => rw [wtmActiveSet_succ, ih, wtmStep_twoClusterComponent hT c]

private lemma truncatedContagionEntry_twoClusterCellGraph {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (i j : Fin 4) :
    truncatedContagionEntry twoClusterCellGraph T s i j =
      if twoClusterCellType i = twoClusterCellType j then 0 else 2 * s := by
  by_cases hsame : twoClusterCellType i = twoClusterCellType j
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hsame hnot)]
    have hi_mem : i ∈ clusterSeed twoClusterCellGraph j := by
      rw [clusterSeed_twoClusterCellGraph, mem_twoClusterComponent_iff, hsame]
    have hact0 :
        wtmActivationTime twoClusterCellGraph T (clusterSeed twoClusterCellGraph j) i = 0 :=
      wtmActivationTime_eq_zero_iff.mpr hi_mem
    have hle :
        wtmActivationTime twoClusterCellGraph T (clusterSeed twoClusterCellGraph j) i ≤
          (s : ℕ∞) := by
      rw [hact0]; exact zero_le
    rw [truncatedContagionEntry_eq_of_le hle, hact0, ENat.toNat_zero]
  · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hsame)]
    have htop :
        wtmActivationTime twoClusterCellGraph T (clusterSeed twoClusterCellGraph j) i = ⊤ := by
      rw [wtmActivationTime_eq_top_iff]
      intro t ht
      rw [clusterSeed_twoClusterCellGraph, wtmActiveSet_twoClusterComponent hT,
        mem_twoClusterComponent_iff] at ht
      exact hsame ht
    exact truncatedContagionEntry_eq_two_mul_of_gt (htop ▸ ENat.natCast_lt_top s)

/-- Within-cluster truncated contagion embeddings on `twoClusterCellGraph` coincide (`dist = 0`)
for every `0 ≤ T` and `s : ℕ`. -/
theorem dist_truncatedContagionEmbedding_twoClusterCellGraph_same {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {i j : Fin 4} (hsame : twoClusterCellType i = twoClusterCellType j) :
    dist (truncatedContagionEmbedding twoClusterCellGraph T s i)
      (truncatedContagionEmbedding twoClusterCellGraph T s j) = 0 := by
  have heq : truncatedContagionEmbedding twoClusterCellGraph T s i =
      truncatedContagionEmbedding twoClusterCellGraph T s j := by
    ext m
    simp only [truncatedContagionEmbedding_apply,
      truncatedContagionEntry_twoClusterCellGraph hT s, hsame]
  rw [heq, dist_self]

/-- Between-cluster truncated contagion embeddings on `twoClusterCellGraph` are separated by
Euclidean distance `4 * s` for every `0 ≤ T` and `s : ℕ`. -/
theorem dist_truncatedContagionEmbedding_twoClusterCellGraph_diff {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    {i j : Fin 4} (hdiff : twoClusterCellType i ≠ twoClusterCellType j) :
    dist (truncatedContagionEmbedding twoClusterCellGraph T s i)
      (truncatedContagionEmbedding twoClusterCellGraph T s j) = 4 * (s : ℝ) := by
  have hsq :
      dist (truncatedContagionEmbedding twoClusterCellGraph T s i)
        (truncatedContagionEmbedding twoClusterCellGraph T s j) ^ 2 = (4 * (s : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_four]
    simp only [truncatedContagionEmbedding_apply,
      truncatedContagionEntry_twoClusterCellGraph hT s, Real.dist_eq]
    fin_cases i <;> fin_cases j
    all_goals
      try exact absurd rfl hdiff
    all_goals
      simp [twoClusterCellType]
      ring
  have hnonneg : 0 ≤ 4 * (s : ℝ) := by positivity
  nlinarith [dist_nonneg (x := truncatedContagionEmbedding twoClusterCellGraph T s i)
    (y := truncatedContagionEmbedding twoClusterCellGraph T s j)]

/-- **Two-cluster separation witness**: on `twoClusterCellGraph` with `0 ≤ T` and `0 < s`,
within-cluster embeddings coincide (`dist = 0`, `withinMedianDistance = 0`) while between-cluster
embeddings are strictly separated (`dist = 4 * s`, `betweenMedianDistance = 4 * s > 0`). -/
theorem twoClusterCellGraph_separation_witness {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 0 < s) :
    let d := fun i j : Fin 4 ↦
      dist (truncatedContagionEmbedding twoClusterCellGraph T s i)
        (truncatedContagionEmbedding twoClusterCellGraph T s j)
    (∀ i j : Fin 4, twoClusterCellType i = twoClusterCellType j → d i j = 0) ∧
      withinMedianDistance d twoClusterCellType = 0 ∧
      (∀ i j : Fin 4, twoClusterCellType i ≠ twoClusterCellType j → d i j = 4 * (s : ℝ)) ∧
      betweenMedianDistance d twoClusterCellType = 4 * (s : ℝ) ∧
      0 < betweenMedianDistance d twoClusterCellType := by
  intro d
  have hwithin_all : ∀ i j : Fin 4, twoClusterCellType i = twoClusterCellType j → d i j = 0 :=
    fun i j h ↦ dist_truncatedContagionEmbedding_twoClusterCellGraph_same hT s h
  have hbetween_all :
      ∀ i j : Fin 4, twoClusterCellType i ≠ twoClusterCellType j → d i j = 4 * (s : ℝ) :=
    fun i j h ↦ dist_truncatedContagionEmbedding_twoClusterCellGraph_diff hT s h
  have hwithin_ne : (withinClusterPairs twoClusterCellType).Nonempty :=
    ⟨(0, 1), by simp [mem_withinClusterPairs_iff, twoClusterCellType]⟩
  have hbetween_ne : (betweenClusterPairs twoClusterCellType).Nonempty :=
    ⟨(0, 2), by simp [mem_betweenClusterPairs_iff, twoClusterCellType]⟩
  have hwithin_med : withinMedianDistance d twoClusterCellType = 0 := by
    rw [withinMedianDistance_def]
    exact le_antisymm
      (pairSetMedianDistance_le_of_forall_le d hwithin_ne fun p hp ↦ (hwithin_all p.1 p.2 hp.2).le)
      (le_pairSetMedianDistance_of_forall_le d hwithin_ne fun p hp ↦ (hwithin_all p.1 p.2 hp.2).ge)
  have hbetween_med : betweenMedianDistance d twoClusterCellType = 4 * (s : ℝ) := by
    rw [betweenMedianDistance_def]
    exact le_antisymm
      (pairSetMedianDistance_le_of_forall_le d hbetween_ne fun p hp ↦ (hbetween_all p.1 p.2 hp).le)
      (le_pairSetMedianDistance_of_forall_le d hbetween_ne fun p hp ↦ (hbetween_all p.1 p.2 hp).ge)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  refine ⟨hwithin_all, hwithin_med, hbetween_all, hbetween_med, ?_⟩
  linarith

end ContagionCellGroupSeparation

/-! ### 3. Joint intended-domain benchmark witnesses -/

section BenchmarkWitnesses

/-- Benchmark threshold $T = 0.3$ at $\alpha = 2 / 2 = 1$ lies in `IsExclusivelyANC`. -/
theorem isExclusivelyANC_benchmark_fifty : IsExclusivelyANC (noisiness 2 2) 0.3 := by
  rw [isExclusivelyANC_iff, noisiness_fifty_two_two, wfpThreshold_apply, ancThreshold_apply]
  norm_num

/-- At `N = 50`, the heuristic truncation yields `s^* = 50 / 10 = 5`. -/
theorem heuristicTruncation_fifty : heuristicTruncation 50 = 5 := by decide

/-- **Joint pipeline witness for $\mathrm{NRL}(400, 6, 2)$**: simultaneously establishes noisy
ring lattice membership, noisiness $\alpha = 1/3$, exclusive WFP regime membership at $T = 0.3$,
heuristic truncation $s^* = 40$, WFP wavefront ball propagation, ANC non-geometric suppression,
strict computational complexity reduction ($400 \cdot 40 \cdot 8 < 400^2 \cdot 8$), and
finite-dimensionality of every scale fiber of `contagionPersistenceDiagram`. -/
theorem pipeline_witness_fourHundred :
    IsNoisyRingLattice 3 2 (chordJumpGraph 400 3 1) noisyRingLatticeFourHundred ∧
      noisiness 6 2 = 1 / 3 ∧
      IsExclusivelyWFP (noisiness 6 2) 0.3 ∧
      heuristicTruncation 400 = 40 ∧
      (∀ (j : Fin 400) (t : ℕ), 2 * (3 + t) < 400 →
        ∀ i : Fin 400, cyclicDist i j ≤ 3 + t →
          i ∈ wtmActiveSet noisyRingLatticeFourHundred 0.3
            (clusterSeed noisyRingLatticeFourHundred j) t) ∧
      (∀ (A : Finset (Fin 400)) (v : Fin 400),
        Disjoint ((ringLattice 400 3).neighborSet v) (A : Set (Fin 400)) →
          ¬ activatesAt noisyRingLatticeFourHundred 0.3 A v) ∧
      truncatedContagionStepWork 400 (heuristicTruncation 400) 8 <
        fullContagionWorkBound 400 8 ∧
      (∀ (k : ℕ) (α : ℝ),
        FiniteDimensional (ZMod 2)
          ((contagionPersistenceDiagram noisyRingLatticeFourHundred 0.3
            (heuristicTruncation 400) k).obj α)) := by
  have hNRL := isNoisyRingLattice_fourHundred
  have hWFP := isExclusivelyWFP_benchmark_three_tenths
  refine ⟨hNRL, noisiness_six_two, hWFP, heuristicTruncation_fourHundred, ?_, ?_, ?_, ?_⟩
  · intro j t ht i hi
    exact ringLattice_ball_subset_wtmActiveSet_of_lt_wfpThreshold hNRL (by omega)
      (by norm_num) hWFP.2.2 j ht hi
  · intro A v hdisj
    exact not_activatesAt_of_ancThreshold_le_of_disjoint_ringLattice hNRL (by omega)
      hWFP.2.1 hdisj
  · decide
  · intro k α
    exact finiteDimensional_contagionPersistenceDiagram
      noisyRingLatticeFourHundred 0.3 (heuristicTruncation 400) k α

/-- **Joint pipeline witness for $\mathrm{NRL}(50, 2, 2)$**: simultaneously establishes noisy
ring lattice membership, noisiness $\alpha = 1$, exclusive ANC regime membership at $T = 0.3$,
heuristic truncation $s^* = 5$, ANC non-geometric nucleation, strict computational complexity
reduction ($50 \cdot 5 \cdot 4 < 50^2 \cdot 4$), and finite-dimensionality of every scale fiber
of `contagionPersistenceDiagram`. -/
theorem pipeline_witness_fifty :
    IsNoisyRingLattice 1 2 (chordJumpGraph 50 1 1) noisyRingLatticeFifty ∧
      noisiness 2 2 = 1 ∧
      IsExclusivelyANC (noisiness 2 2) 0.3 ∧
      heuristicTruncation 50 = 5 ∧
      (∀ (A : Finset (Fin 50)) (v : Fin 50),
        (chordJumpGraph 50 1 1).neighborSet v ⊆ (A : Set (Fin 50)) →
          activatesAt noisyRingLatticeFifty 0.3 A v) ∧
      truncatedContagionStepWork 50 (heuristicTruncation 50) 4 <
        fullContagionWorkBound 50 4 ∧
      (∀ (k : ℕ) (α : ℝ),
        FiniteDimensional (ZMod 2)
          ((contagionPersistenceDiagram noisyRingLatticeFifty 0.3
            (heuristicTruncation 50) k).obj α)) := by
  have hNRL := isNoisyRingLattice_fifty
  have hANC := isExclusivelyANC_benchmark_fifty
  refine ⟨hNRL, noisiness_fifty_two_two, hANC, heuristicTruncation_fifty, ?_, ?_, ?_⟩
  · intro A v hsub
    exact activatesAt_of_lt_ancThreshold_of_subset_nonGeometric hNRL (by omega)
      (by norm_num) hANC.2.2 hsub
  · decide
  · intro k α
    exact finiteDimensional_contagionPersistenceDiagram
      noisyRingLatticeFifty 0.3 (heuristicTruncation 50) k α

end BenchmarkWitnesses

end Papers.arxiv_2203_01720
