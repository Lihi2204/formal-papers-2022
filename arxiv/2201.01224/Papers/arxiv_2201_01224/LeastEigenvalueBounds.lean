module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01224.EdgeCliquePartitionProperties
public import Papers.arxiv_2201_01224.GeneralizedLineGraphs

/-!
# Lower Bounds on the Least Eigenvalue of a Graph from Edge Clique Partitions

This module establishes the fundamental Section 3 spectral lower bound on the adjacency least
eigenvalue `SimpleGraph.adjMinEigenvalue` in terms of edge clique partitions (ECPs), vertex clique
degrees `ecpCliqueDegree`, and maximum clique degrees `maxEcpCliqueDegree`, together with
Hoffman's content lower bound, eigenspace characterization, strictness on `ex1Graph`, and the
generalized line graph vs. exceptional graph dichotomy at maximum clique degree `2`.

## Main declarations

* **ECP quadratic form and lower bound**:
  `IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree`,
  `IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree_nonneg`,
  `IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree_eq_zero_iff`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_of_mulVec_eq_smul`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_of_mem_spectrumMultiset`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_adjMinEigenvalue`,
  `IsEdgeCliquePartition.mem_eigenspace_neg_maxEcpCliqueDegree_of_cond`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_mem_spectrumMultiset_iff`.
* **Content bound, eigenspace, and optimal ECPs**:
  `neg_adjMinEigenvalue_le_edgeCliqueContent`,
  `IsEdgeCliquePartition.mem_eigenspace_neg_maxEcpCliqueDegree_iff`,
  `IsEdgeCliquePartition.ne_zero_and_mem_eigenspace_neg_maxEcpCliqueDegree_iff`,
  `IsEdgeCliquePartition.adjMinEigenvalue_eq_of_mem_spectrumMultiset`,
  `IsEdgeCliquePartition.maxEcpCliqueDegree_le_of_mem_spectrumMultiset`.
* **Clique degree `1` completeness and `5`-vertex benchmark strictness**:
  `IsEdgeCliquePartition.adj_of_adj_of_adj_of_maxEcpCliqueDegree_le_one`,
  `IsEdgeCliquePartition.adj_of_reachable_of_maxEcpCliqueDegree_eq_one`,
  `connected_eq_top_of_maxEcpCliqueDegree_eq_one`,
  `IsEdgeCliquePartition.eq_bot_of_maxEcpCliqueDegree_eq_zero`,
  `not_neg_two_mem_spectrumMultiset_ex1Graph`, `neg_two_lt_adjMinEigenvalue_ex1Graph`,
  `not_exists_ecp_neg_maxEcpCliqueDegree_mem_spectrumMultiset_ex1Graph`,
  `maxEcpCliqueDegree_eq_zero_or_one_of_embedding_ex1Graph`,
  `maxEcpCliqueDegree_eq_one_of_embedding_ex1Graph`.
* **Generalized line vs. exceptional graph dichotomy**:
  `IsEdgeCliquePartition.isGeneralizedLineGraph_or_exceptional_of_le_two`,
  `IsEdgeCliquePartition.isGeneralizedLineGraph_or_exceptional`.

## Source correspondence

Corresponds to Section 3 (, `main.tex:204-275`) of Domingos M. Cardoso,
Inês Serôdio Costa, and Rui Duarte, *Sharp bounds on the least eigenvalue of a graph determined
from edge clique partitions* (`arXiv:2201.01224`):
* , , , , ,
   (`main.tex:208-241`):
  `IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree`,
  `IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree_nonneg`,
  `IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree_eq_zero_iff`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_of_mulVec_eq_smul`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_of_mem_spectrumMultiset`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_adjMinEigenvalue`,
  `IsEdgeCliquePartition.mem_eigenspace_neg_maxEcpCliqueDegree_of_cond`,
  `IsEdgeCliquePartition.neg_maxEcpCliqueDegree_mem_spectrumMultiset_iff`.
* Unlabelled Hoffman content corollary (`main.tex:245-252`):
  `neg_adjMinEigenvalue_le_edgeCliqueContent`.
* Unlabelled eigenspace corollary (`main.tex:256-259`):
  `IsEdgeCliquePartition.mem_eigenspace_neg_maxEcpCliqueDegree_iff`,
  `IsEdgeCliquePartition.ne_zero_and_mem_eigenspace_neg_maxEcpCliqueDegree_iff`.
*  (`main.tex:261-263`):
  `IsEdgeCliquePartition.adjMinEigenvalue_eq_of_mem_spectrumMultiset`,
  `IsEdgeCliquePartition.maxEcpCliqueDegree_le_of_mem_spectrumMultiset`.
* Spectral strictness and interlacing discussion on `ex1Graph` (`main.tex:265-272`):
  `IsEdgeCliquePartition.adj_of_reachable_of_maxEcpCliqueDegree_eq_one`,
  `connected_eq_top_of_maxEcpCliqueDegree_eq_one`,
  `not_neg_two_mem_spectrumMultiset_ex1Graph`, `neg_two_lt_adjMinEigenvalue_ex1Graph`,
  `not_exists_ecp_neg_maxEcpCliqueDegree_mem_spectrumMultiset_ex1Graph`,
  `maxEcpCliqueDegree_eq_zero_or_one_of_embedding_ex1Graph`,
  `maxEcpCliqueDegree_eq_one_of_embedding_ex1Graph`.
* Generalized line vs. exceptional dichotomy (`main.tex:273-275`):
  `IsEdgeCliquePartition.isGeneralizedLineGraph_or_exceptional_of_le_two`,
  `IsEdgeCliquePartition.isGeneralizedLineGraph_or_exceptional`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. ECP Quadratic Form Identity and Zero-Attainment Characterization -/

section QuadraticForm

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_cliqueEdgeFinset_quad (K : Finset V) (X : V → ℝ) :
    (∑ u : V, ∑ v : V, if s(u, v) ∈ cliqueEdgeFinset K then X u * X v else 0) =
      (∑ v ∈ K, X v) ^ 2 - ∑ v ∈ K, X v ^ 2 := by
  have h1 : (∑ u : V, ∑ v : V, if s(u, v) ∈ cliqueEdgeFinset K then X u * X v else 0) =
      ∑ u ∈ K, ∑ v ∈ K, if u ≠ v then X u * X v else 0 := by
    simp_rw [mem_cliqueEdgeFinset]
    calc
      (∑ u : V, ∑ v : V, if u ∈ K ∧ v ∈ K ∧ u ≠ v then X u * X v else 0)
          = ∑ u : V,
              if u ∈ K then ∑ v : V, if v ∈ K ∧ u ≠ v then X u * X v else 0 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases hu : u ∈ K <;> simp [hu]
      _ = ∑ u ∈ K, ∑ v : V, if v ∈ K then if u ≠ v then X u * X v else 0 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_univ_mem]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases hv : v ∈ K <;> simp [hv]
      _ = ∑ u ∈ K, ∑ v ∈ K, if u ≠ v then X u * X v else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have h2 : (∑ u ∈ K, ∑ v ∈ K, if u ≠ v then X u * X v else 0) + ∑ u ∈ K, X u ^ 2 =
      (∑ v ∈ K, X v) ^ 2 := by
    rw [sq (∑ v ∈ K, X v), Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hdiag : X u ^ 2 = ∑ v ∈ K, if u = v then X u * X v else 0 := by
      rw [← Finset.sum_filter]
      have hflt : K.filter (fun v ↦ u = v) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ hu, h.symm⟩⟩
      rw [hflt, Finset.sum_singleton, sq]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v <;> simp [huv]
  linarith

/-- **Edge clique partition quadratic form identity**: for any edge clique partition `P` of a finite
simple graph `G` and any vector `X : V → ℝ`, shifting `X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X)` by
`maxEcpCliqueDegree P * (X ⬝ᵥ X)` decomposes into the sum of squared clique sums over `E' ∈ P` plus
the `maxEcpCliqueDegree P - ecpCliqueDegree P v` weighted vertex squares. -/
theorem IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (X : V → ℝ) :
    X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) + (maxEcpCliqueDegree P : ℝ) * (X ⬝ᵥ X) =
      (∑ E' ∈ P, (∑ v ∈ edgeEndVerts E', X v) ^ 2) +
        ∑ v : V, ((maxEcpCliqueDegree P : ℝ) - (ecpCliqueDegree P v : ℝ)) * X v ^ 2 := by
  have hadj : X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) =
      ∑ u : V, ∑ v : V, if s(u, v) ∈ G.edgeFinset then X u * X v else 0 := by
    simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hmem : s(u, v) ∈ G.edgeFinset ↔ G.Adj u v := mem_edgeFinset
    by_cases h : G.Adj u v <;> simp [hmem, h, mul_comm]
  have hpart (u v : V) :
      (if s(u, v) ∈ G.edgeFinset then X u * X v else 0) =
        ∑ E' ∈ P, if s(u, v) ∈ E' then X u * X v else 0 := by
    by_cases he : s(u, v) ∈ G.edgeFinset
    · obtain ⟨E₀, ⟨hE₀P, heE₀⟩, huniq⟩ := hP.unique_mem_of_mem_edgeFinset s(u, v) he
      simp only [he, ↓reduceIte]
      rw [Finset.sum_eq_single E₀]
      · simp only [heE₀, ↓reduceIte]
      · intro E' hE'P hne
        have hnot : s(u, v) ∉ E' := fun heE' ↦ hne (huniq E' ⟨hE'P, heE'⟩)
        simp only [hnot, ↓reduceIte]
      · intro habs; exact absurd hE₀P habs
    · simp only [he, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun E' hE'P ↦ ?_
      have hnot : s(u, v) ∉ E' := fun heE' ↦ he (hP.subset_edgeFinset hE'P heE')
      simp only [hnot, ↓reduceIte]
  have hsumP : X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) =
      (∑ E' ∈ P, (∑ v ∈ edgeEndVerts E', X v) ^ 2) -
        ∑ v : V, (ecpCliqueDegree P v : ℝ) * X v ^ 2 := by
    rw [hadj]
    simp_rw [hpart]
    conv_lhs =>
      arg 2; ext u
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hE : (∑ E' ∈ P, ∑ u : V, ∑ v : V, if s(u, v) ∈ E' then X u * X v else 0) =
        ∑ E' ∈ P, ((∑ v ∈ edgeEndVerts E', X v) ^ 2 - ∑ v ∈ edgeEndVerts E', X v ^ 2) := by
      refine Finset.sum_congr rfl fun E' hE' ↦ ?_
      conv_lhs =>
        arg 2; ext u; arg 2; ext v
        rw [hP.eq_cliqueEdgeFinset_edgeEndVerts E' hE']
      exact sum_cliqueEdgeFinset_quad (edgeEndVerts E') X
    rw [hE, Finset.sum_sub_distrib, sum_edgeEndVerts_eq_sum_ecpCliqueDegree_nsmul]
    simp [nsmul_eq_mul]
  have hnorm : (maxEcpCliqueDegree P : ℝ) * (X ⬝ᵥ X) =
      ∑ v : V, (maxEcpCliqueDegree P : ℝ) * X v ^ 2 := by
    simp [dotProduct, Finset.mul_sum, sq]
  rw [hsumP, hnorm, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- For any edge clique partition `P` of `G` and any vector `X : V → ℝ`,
`0 ≤ X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) + (maxEcpCliqueDegree P : ℝ) * (X ⬝ᵥ X)`. -/
theorem IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree_nonneg
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (X : V → ℝ) :
    0 ≤ X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) + (maxEcpCliqueDegree P : ℝ) * (X ⬝ᵥ X) := by
  rw [hP.dotProduct_adjMatrix_add_maxEcpCliqueDegree X]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun v _ ↦ ?_)
  refine mul_nonneg ?_ (sq_nonneg _)
  exact sub_nonneg.mpr (Nat.cast_le.mpr (ecpCliqueDegree_le_maxEcpCliqueDegree P v))

/-- The shifted quadratic form `X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) + (maxEcpCliqueDegree P : ℝ) * (X ⬝ᵥ X)`
vanishes if and only if `X` sums to `0` on every clique `edgeEndVerts E'` (`E' ∈ P`) and vanishes
at every vertex whose clique degree is not `maxEcpCliqueDegree P`. -/
theorem IsEdgeCliquePartition.dotProduct_adjMatrix_add_maxEcpCliqueDegree_eq_zero_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (X : V → ℝ) :
    X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) + (maxEcpCliqueDegree P : ℝ) * (X ⬝ᵥ X) = 0 ↔
      (∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0) ∧
        (∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0) := by
  rw [hP.dotProduct_adjMatrix_add_maxEcpCliqueDegree X]
  have h1_nn : ∀ E' ∈ P, 0 ≤ (∑ j ∈ edgeEndVerts E', X j) ^ 2 := fun _ _ ↦ sq_nonneg _
  have h2_nn : ∀ v ∈ (Finset.univ : Finset V),
      0 ≤ ((maxEcpCliqueDegree P : ℝ) - (ecpCliqueDegree P v : ℝ)) * X v ^ 2 := fun v _ ↦
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (ecpCliqueDegree_le_maxEcpCliqueDegree P v)))
      (sq_nonneg _)
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg h1_nn) (Finset.sum_nonneg h2_nn),
    Finset.sum_eq_zero_iff_of_nonneg h1_nn, Finset.sum_eq_zero_iff_of_nonneg h2_nn]
  refine and_congr ?_ ?_
  · exact forall₂_congr fun _ _ ↦ sq_eq_zero_iff
  · refine ⟨fun h v hne ↦ ?_, fun h v _ ↦ ?_⟩
    · have hv := mul_eq_zero.mp (h v (Finset.mem_univ v))
      rcases hv with hsub | hsq
      · exfalso
        apply hne
        exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hsub).symm
      · exact sq_eq_zero_iff.mp hsq
    · by_cases hne : ecpCliqueDegree P v = maxEcpCliqueDegree P
      · simp [hne]
      · simp [h v hne]

end QuadraticForm

/-! ### 2. ECP Lower Bound on Eigenvalues and Necessary and Sufficient Attainment Conditions -/

section MainLowerBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any edge clique partition `P` of `G`, every eigenvalue `μ : ℝ` of `G.adjMatrix ℝ` with a
nonzero real eigenvector `X` satisfies `-(maxEcpCliqueDegree P : ℝ) ≤ μ`. -/
theorem IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_of_mulVec_eq_smul
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) {X : V → ℝ} {μ : ℝ}
    (hX : X ≠ 0) (heig : G.adjMatrix ℝ *ᵥ X = μ • X) :
    -(maxEcpCliqueDegree P : ℝ) ≤ μ := by
  have hpos : 0 < X ⬝ᵥ X := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := X)).mpr hX
  have hnn := hP.dotProduct_adjMatrix_add_maxEcpCliqueDegree_nonneg X
  rw [heig, dotProduct_smul, smul_eq_mul, ← add_mul] at hnn
  have hsum : 0 ≤ μ + (maxEcpCliqueDegree P : ℝ) := nonneg_of_mul_nonneg_left hnn hpos
  linarith

/-- For any edge clique partition `P` of `G`, every eigenvalue `μ ∈ G.spectrumMultiset` satisfies
`-(maxEcpCliqueDegree P : ℝ) ≤ μ`. -/
theorem IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_of_mem_spectrumMultiset
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) {μ : ℝ} (hμ : μ ∈ G.spectrumMultiset) :
    -(maxEcpCliqueDegree P : ℝ) ≤ μ := by
  obtain ⟨X, hX, heig⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector μ).mp hμ
  exact hP.neg_maxEcpCliqueDegree_le_of_mulVec_eq_smul hX ((G.mem_eigenspace_iff μ X).mp heig)

/-- For any edge clique partition `P` of `G`, the adjacency least eigenvalue is bounded below by
`-(maxEcpCliqueDegree P : ℝ)`. -/
theorem IsEdgeCliquePartition.neg_maxEcpCliqueDegree_le_adjMinEigenvalue
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) :
    -(maxEcpCliqueDegree P : ℝ) ≤ G.adjMinEigenvalue := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjMinEigenvalue_isEmpty]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  · exact
      hP.neg_maxEcpCliqueDegree_le_of_mem_spectrumMultiset G.adjMinEigenvalue_mem_spectrumMultiset

/-- If `P` is an edge clique partition of `G` and `X : V → ℝ` sums to `0` on every clique
`edgeEndVerts E'` (`E' ∈ P`) while vanishing at all vertices with
`ecpCliqueDegree P v ≠ maxEcpCliqueDegree P`, then `X` lies in
`G.eigenspace (-(maxEcpCliqueDegree P : ℝ))`. -/
theorem IsEdgeCliquePartition.mem_eigenspace_neg_maxEcpCliqueDegree_of_cond
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) {X : V → ℝ}
    (hsum : ∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0)
    (hsupp : ∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0) :
    X ∈ G.eigenspace (-(maxEcpCliqueDegree P : ℝ)) := by
  by_cases hX : X = 0
  · subst hX; exact Submodule.zero_mem _
  · have hq0 : X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) + (maxEcpCliqueDegree P : ℝ) * (X ⬝ᵥ X) = 0 :=
      (hP.dotProduct_adjMatrix_add_maxEcpCliqueDegree_eq_zero_iff X).mpr ⟨hsum, hsupp⟩
    have hquad : X ⬝ᵥ (G.adjMatrix ℝ *ᵥ X) = (-(maxEcpCliqueDegree P : ℝ)) * (X ⬝ᵥ X) := by
      linarith
    have hle : G.adjMinEigenvalue ≤ -(maxEcpCliqueDegree P : ℝ) :=
      G.adjMinEigenvalue_le_of_dotProduct_mulVec hX hquad.le
    have hEq : G.adjMinEigenvalue = -(maxEcpCliqueDegree P : ℝ) :=
      le_antisymm hle hP.neg_maxEcpCliqueDegree_le_adjMinEigenvalue
    rw [← hEq, G.mem_eigenspace_adjMinEigenvalue_iff_dotProduct, hEq]
    exact hquad

/-- For any edge clique partition `P` of `G`, `-(maxEcpCliqueDegree P : ℝ)` is an adjacency
eigenvalue of `G` (`-(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset`) if and only if there exists
a nonzero vector `X : V → ℝ` summing to `0` on every clique `edgeEndVerts E'` (`E' ∈ P`) and
vanishing at every vertex `v` with `ecpCliqueDegree P v ≠ maxEcpCliqueDegree P`. -/
theorem IsEdgeCliquePartition.neg_maxEcpCliqueDegree_mem_spectrumMultiset_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) :
    -(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset ↔
      ∃ X : V → ℝ, X ≠ 0 ∧
        (∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0) ∧
        (∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0) := by
  rw [G.mem_spectrumMultiset_iff_exists_eigenvector]
  refine ⟨fun ⟨X, hX, heig⟩ ↦ ⟨X, hX, ?_⟩, fun ⟨X, hX, hsum, hsupp⟩ ↦
    ⟨X, hX, hP.mem_eigenspace_neg_maxEcpCliqueDegree_of_cond hsum hsupp⟩⟩
  rw [← hP.dotProduct_adjMatrix_add_maxEcpCliqueDegree_eq_zero_iff X]
  have hmul := (G.mem_eigenspace_iff (-(maxEcpCliqueDegree P : ℝ)) X).mp heig
  rw [hmul, dotProduct_smul, smul_eq_mul]
  ring

end MainLowerBound

/-! ### 3. Hoffman Content Lower Bound, Eigenspace Characterization, and Optimal ECPs -/

section Corollaries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hoffman content lower bound**: for every finite simple graph `G`, the negated adjacency least
eigenvalue `-G.adjMinEigenvalue` is at most the edge clique content `(edgeCliqueContent G : ℝ)`. -/
theorem neg_adjMinEigenvalue_le_edgeCliqueContent (G : SimpleGraph V) [DecidableRel G.Adj] :
    -G.adjMinEigenvalue ≤ (edgeCliqueContent G : ℝ) := by
  obtain ⟨P, hP⟩ := exists_isContentDecomp G
  have h1 : -(maxEcpCliqueDegree P : ℝ) ≤ G.adjMinEigenvalue :=
    hP.isEdgeCliquePartition.neg_maxEcpCliqueDegree_le_adjMinEigenvalue
  have h2 : (maxEcpCliqueDegree P : ℝ) ≤ (edgeCliqueContent G : ℝ) :=
    Nat.cast_le.mpr hP.maxEcpCliqueDegree_le_edgeCliqueContent
  linarith

/-- Full characterization of the eigenspace `G.eigenspace (-(maxEcpCliqueDegree P : ℝ))`
associated to an edge clique partition `P`: a vector `X : V → ℝ` lies in
`G.eigenspace (-(maxEcpCliqueDegree P : ℝ))` if and only if `X` sums to `0` on `edgeEndVerts E'`
for every `E' ∈ P` and vanishes whenever `ecpCliqueDegree P v ≠ maxEcpCliqueDegree P`. -/
theorem IsEdgeCliquePartition.mem_eigenspace_neg_maxEcpCliqueDegree_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (X : V → ℝ) :
    X ∈ G.eigenspace (-(maxEcpCliqueDegree P : ℝ)) ↔
      (∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0) ∧
        (∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0) := by
  refine ⟨fun heig ↦ ?_, fun ⟨hsum, hsupp⟩ ↦
    hP.mem_eigenspace_neg_maxEcpCliqueDegree_of_cond hsum hsupp⟩
  rw [← hP.dotProduct_adjMatrix_add_maxEcpCliqueDegree_eq_zero_iff X]
  have hmul := (G.mem_eigenspace_iff (-(maxEcpCliqueDegree P : ℝ)) X).mp heig
  rw [hmul, dotProduct_smul, smul_eq_mul]
  ring

/-- Nonzero-vector eigenspace equivalence: a vector `X : V → ℝ` is a nonzero eigenvector of `G`
for `-(maxEcpCliqueDegree P : ℝ)` if and only if `X ≠ 0`, `X` sums to `0` on every clique
`edgeEndVerts E'` (`E' ∈ P`), and `X` vanishes off vertices of maximum clique degree. -/
theorem IsEdgeCliquePartition.ne_zero_and_mem_eigenspace_neg_maxEcpCliqueDegree_iff
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (X : V → ℝ) :
    X ≠ 0 ∧ X ∈ G.eigenspace (-(maxEcpCliqueDegree P : ℝ)) ↔
      X ≠ 0 ∧ (∀ E' ∈ P, ∑ j ∈ edgeEndVerts E', X j = 0) ∧
        (∀ v : V, ecpCliqueDegree P v ≠ maxEcpCliqueDegree P → X v = 0) :=
  and_congr_right fun _ ↦ hP.mem_eigenspace_neg_maxEcpCliqueDegree_iff X

/-- If `P` is an edge clique partition of `G` and `-(maxEcpCliqueDegree P : ℝ)` belongs to
`G.spectrumMultiset`, then `-(maxEcpCliqueDegree P : ℝ)` equals the adjacency least eigenvalue
`G.adjMinEigenvalue`. -/
theorem IsEdgeCliquePartition.adjMinEigenvalue_eq_of_mem_spectrumMultiset
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P)
    (hmem : -(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset) :
    G.adjMinEigenvalue = -(maxEcpCliqueDegree P : ℝ) :=
  le_antisymm (G.adjMinEigenvalue_le_of_mem_spectrumMultiset hmem)
    hP.neg_maxEcpCliqueDegree_le_adjMinEigenvalue

/-- If `P` is an edge clique partition of `G` such that `-(maxEcpCliqueDegree P : ℝ)` belongs to
`G.spectrumMultiset`, then `maxEcpCliqueDegree P ≤ maxEcpCliqueDegree P'` for every edge clique
partition `P'` of `G`. -/
theorem IsEdgeCliquePartition.maxEcpCliqueDegree_le_of_mem_spectrumMultiset
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P)
    (hmem : -(maxEcpCliqueDegree P : ℝ) ∈ G.spectrumMultiset)
    {P' : Finset (Finset (Sym2 V))} (hP' : IsEdgeCliquePartition G P') :
    maxEcpCliqueDegree P ≤ maxEcpCliqueDegree P' := by
  have h1 : -(maxEcpCliqueDegree P' : ℝ) ≤ G.adjMinEigenvalue :=
    hP'.neg_maxEcpCliqueDegree_le_adjMinEigenvalue
  rw [hP.adjMinEigenvalue_eq_of_mem_spectrumMultiset hmem] at h1
  exact Nat.cast_le (α := ℝ).mp (neg_le_neg_iff.mp h1)

end Corollaries

/-! ### 4. Clique Degree `1` Completeness, `ex1Graph` Strictness, and Degree-`2` Dichotomy -/

section CliqueDegreeOneAndStrictness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `G` admits an edge clique partition `P` with `maxEcpCliqueDegree P ≤ 1`, then adjacency in
`G` is transitive on distinct vertices (`G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w`). -/
theorem IsEdgeCliquePartition.adj_of_adj_of_adj_of_maxEcpCliqueDegree_le_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (hm : maxEcpCliqueDegree P ≤ 1)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) :
    G.Adj u w := by
  obtain ⟨E₁, ⟨hE₁P, he₁⟩, _⟩ := hP.unique_mem_of_mem_edgeFinset s(u, v) (mem_edgeFinset.mpr huv)
  obtain ⟨E₂, ⟨hE₂P, he₂⟩, _⟩ := hP.unique_mem_of_mem_edgeFinset s(v, w) (mem_edgeFinset.mpr hvw)
  have hu₁ : u ∈ edgeEndVerts E₁ := mem_edgeEndVerts.mpr ⟨s(u, v), he₁, Sym2.mem_mk_left u v⟩
  have hv₁ : v ∈ edgeEndVerts E₁ := mem_edgeEndVerts.mpr ⟨s(u, v), he₁, Sym2.mem_mk_right u v⟩
  have hv₂ : v ∈ edgeEndVerts E₂ := mem_edgeEndVerts.mpr ⟨s(v, w), he₂, Sym2.mem_mk_left v w⟩
  have hw₂ : w ∈ edgeEndVerts E₂ := mem_edgeEndVerts.mpr ⟨s(v, w), he₂, Sym2.mem_mk_right v w⟩
  have hEq : E₁ = E₂ := by
    by_contra hne
    have hsub : ({E₁, E₂} : Finset (Finset (Sym2 V))) ⊆
        P.filter (fun E' ↦ v ∈ edgeEndVerts E') := by
      refine Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hE₁P, hv₁⟩, ?_⟩
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hE₂P, hv₂⟩)
    have hcard : 2 ≤ ecpCliqueDegree P v := by
      rw [ecpCliqueDegree_def, ← Finset.card_pair hne]
      exact Finset.card_le_card hsub
    have hle1 : ecpCliqueDegree P v ≤ 1 := (ecpCliqueDegree_le_maxEcpCliqueDegree P v).trans hm
    omega
  subst hEq
  exact hP.isClique_edgeEndVerts E₁ hE₁P hu₁ hw₂ huw

/-- If `G` admits an edge clique partition `P` with `maxEcpCliqueDegree P = 1`, then every
connected component of `G` is a clique: any two distinct reachable vertices are adjacent. -/
theorem IsEdgeCliquePartition.adj_of_reachable_of_maxEcpCliqueDegree_eq_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (hm : maxEcpCliqueDegree P = 1)
    {u w : V} (hr : G.Reachable u w) (huw : u ≠ w) :
    G.Adj u w := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact absurd rfl huw
  | @cons a b c hab p ih =>
    by_cases hbc : b = c
    · subst hbc; exact hab
    · exact hP.adj_of_adj_of_adj_of_maxEcpCliqueDegree_le_one hm.le hab (ih hbc) huw

/-- If a connected finite simple graph `G` admits an edge clique partition `P` with
`maxEcpCliqueDegree P = 1`, then `G` is the complete graph `⊤`. -/
theorem connected_eq_top_of_maxEcpCliqueDegree_eq_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hG : G.Connected) (hP : IsEdgeCliquePartition G P) (hm : maxEcpCliqueDegree P = 1) :
    G = ⊤ := by
  ext u v
  simp only [top_adj]
  exact ⟨Adj.ne, fun huv ↦ hP.adj_of_reachable_of_maxEcpCliqueDegree_eq_one hm (hG u v) huv⟩

/-- If an edge clique partition `P` of `G` has `maxEcpCliqueDegree P = 0`, then `G` is edgeless
(`G = ⊥`). -/
theorem IsEdgeCliquePartition.eq_bot_of_maxEcpCliqueDegree_eq_zero
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finset (Finset (Sym2 V))}
    (hP : IsEdgeCliquePartition G P) (hm : maxEcpCliqueDegree P = 0) :
    G = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  obtain ⟨E', ⟨hE'P, he⟩, _⟩ := hP.unique_mem_of_mem_edgeFinset s(u, v) (mem_edgeFinset.mpr huv)
  have hu : u ∈ edgeEndVerts E' := mem_edgeEndVerts.mpr ⟨s(u, v), he, Sym2.mem_mk_left u v⟩
  have hpos : 1 ≤ ecpCliqueDegree P u :=
    Finset.card_pos.mpr ⟨E', Finset.mem_filter.mpr ⟨hE'P, hu⟩⟩
  have hle0 : ecpCliqueDegree P u ≤ 0 := hm ▸ ecpCliqueDegree_le_maxEcpCliqueDegree P u
  omega

/-- On the `5`-vertex benchmark graph `ex1Graph`, `-2` is not an adjacency eigenvalue
(`(-2 : ℝ) ∉ ex1Graph.spectrumMultiset`). -/
theorem not_neg_two_mem_spectrumMultiset_ex1Graph :
    (-2 : ℝ) ∉ ex1Graph.spectrumMultiset := by
  have hm : (-2 : ℝ) = -(maxEcpCliqueDegree ex1ECP : ℝ) := by
    rw [maxEcpCliqueDegree_ex1ECP]; norm_num
  rw [hm, isEdgeCliquePartition_ex1ECP.neg_maxEcpCliqueDegree_mem_spectrumMultiset_iff]
  rintro ⟨X, hX, hsum, hsupp⟩
  apply hX
  have hdeg := ecpCliqueDegree_ex1ECP
  have h0 : X 0 = 0 := hsupp 0 (by rw [hdeg.2 0 (by decide), maxEcpCliqueDegree_ex1ECP]; decide)
  have h4 : X 4 = 0 := hsupp 4 (by rw [hdeg.2 4 (by decide), maxEcpCliqueDegree_ex1ECP]; decide)
  have hE1Mem : ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 5))) ∈ ex1ECP := by decide
  have hE2Mem : ({s(2, 3), s(3, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) ∈ ex1ECP := by decide
  have hE3Mem : ({s(1, 3)} : Finset (Sym2 (Fin 5))) ∈ ex1ECP := by decide
  have hV1 : edgeEndVerts ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 5))) =
      {0, 1, 2} := by decide
  have hV2 : edgeEndVerts ({s(2, 3), s(3, 4), s(4, 2)} : Finset (Sym2 (Fin 5))) =
      {2, 3, 4} := by decide
  have hV3 : edgeEndVerts ({s(1, 3)} : Finset (Sym2 (Fin 5))) = {1, 3} := by decide
  have hs1 := hsum _ hE1Mem
  have hs2 := hsum _ hE2Mem
  have hs3 := hsum _ hE3Mem
  rw [hV1] at hs1; rw [hV2] at hs2; rw [hV3] at hs3
  simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 2} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
    Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({3} : Finset (Fin 5))),
    Finset.sum_singleton] at hs1 hs2 hs3
  have h1 : X 1 = 0 := by linarith
  have h2 : X 2 = 0 := by linarith
  have h3 : X 3 = 0 := by linarith
  ext i
  fin_cases i <;> assumption

/-- The adjacency least eigenvalue of `ex1Graph` strictly exceeds `-2`. -/
theorem neg_two_lt_adjMinEigenvalue_ex1Graph :
    -2 < ex1Graph.adjMinEigenvalue := by
  have hle : -2 ≤ ex1Graph.adjMinEigenvalue := by
    simpa [maxEcpCliqueDegree_ex1ECP] using
      isEdgeCliquePartition_ex1ECP.neg_maxEcpCliqueDegree_le_adjMinEigenvalue
  refine lt_of_le_of_ne hle fun hEq ↦ not_neg_two_mem_spectrumMultiset_ex1Graph ?_
  rw [hEq]
  exact ex1Graph.adjMinEigenvalue_mem_spectrumMultiset

private lemma connected_ex1Graph : ex1Graph.Connected := by
  have h01 : ex1Graph.Adj 0 1 := by decide
  have h12 : ex1Graph.Adj 1 2 := by decide
  have h23 : ex1Graph.Adj 2 3 := by decide
  have h34 : ex1Graph.Adj 3 4 := by decide
  refine Connected.mk fun u v ↦ ?_
  have hr0 : ∀ w : Fin 5, ex1Graph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  exact (hr0 u).symm.trans (hr0 v)

/-- `ex1Graph` admits no edge clique partition `P` for which `-(maxEcpCliqueDegree P : ℝ)` is an
eigenvalue of `ex1Graph`. -/
theorem not_exists_ecp_neg_maxEcpCliqueDegree_mem_spectrumMultiset_ex1Graph :
    ¬ ∃ P, IsEdgeCliquePartition ex1Graph P ∧
      -(maxEcpCliqueDegree P : ℝ) ∈ ex1Graph.spectrumMultiset := by
  rintro ⟨P, hP, hmem⟩
  have hlt2 : maxEcpCliqueDegree P < 2 := by
    have hEq := hP.adjMinEigenvalue_eq_of_mem_spectrumMultiset hmem
    have hgt := neg_two_lt_adjMinEigenvalue_ex1Graph
    rw [hEq] at hgt
    have hreal : (maxEcpCliqueDegree P : ℝ) < (2 : ℕ) := by push_cast; linarith
    exact Nat.cast_lt (α := ℝ).mp hreal
  interval_cases hm : maxEcpCliqueDegree P
  · have hbot := hP.eq_bot_of_maxEcpCliqueDegree_eq_zero hm
    have hadj : ex1Graph.Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  · have htop := connected_eq_top_of_maxEcpCliqueDegree_eq_one connected_ex1Graph hP hm
    have hnadj : ¬ ex1Graph.Adj 0 4 := by decide
    rw [htop] at hnadj
    exact hnadj (by decide)

/-- By Cauchy interlacing and `neg_two_lt_adjMinEigenvalue_ex1Graph`, any nonempty embedded
(induced) subgraph `f : H ↪g ex1Graph` admitting an edge clique partition `P'` with
`-(maxEcpCliqueDegree P' : ℝ) ∈ H.spectrumMultiset` must satisfy
`maxEcpCliqueDegree P' = 0 ∨ maxEcpCliqueDegree P' = 1`. -/
theorem maxEcpCliqueDegree_eq_zero_or_one_of_embedding_ex1Graph
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (f : H ↪g ex1Graph)
    {P' : Finset (Finset (Sym2 W))} (hP' : IsEdgeCliquePartition H P')
    (hmem : -(maxEcpCliqueDegree P' : ℝ) ∈ H.spectrumMultiset) :
    maxEcpCliqueDegree P' = 0 ∨ maxEcpCliqueDegree P' = 1 := by
  have hinter : ex1Graph.adjMinEigenvalue ≤ H.adjMinEigenvalue := f.adjMinEigenvalue_le
  rw [hP'.adjMinEigenvalue_eq_of_mem_spectrumMultiset hmem] at hinter
  have hlt : (maxEcpCliqueDegree P' : ℝ) < (2 : ℕ) := by
    push_cast; linarith [neg_two_lt_adjMinEigenvalue_ex1Graph]
  have hnat : maxEcpCliqueDegree P' < 2 := Nat.cast_lt (α := ℝ).mp hlt
  omega

/-- Any nonempty embedded (induced) subgraph `f : H ↪g ex1Graph` with at least one edge (`H ≠ ⊥`)
admitting an edge clique partition `P'` with
`-(maxEcpCliqueDegree P' : ℝ) ∈ H.spectrumMultiset` must have `maxEcpCliqueDegree P' = 1`. -/
theorem maxEcpCliqueDegree_eq_one_of_embedding_ex1Graph
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (f : H ↪g ex1Graph) (hH : H ≠ ⊥)
    {P' : Finset (Finset (Sym2 W))} (hP' : IsEdgeCliquePartition H P')
    (hmem : -(maxEcpCliqueDegree P' : ℝ) ∈ H.spectrumMultiset) :
    maxEcpCliqueDegree P' = 1 := by
  rcases maxEcpCliqueDegree_eq_zero_or_one_of_embedding_ex1Graph f hP' hmem with h0 | h1
  · exact absurd (hP'.eq_bot_of_maxEcpCliqueDegree_eq_zero h0) hH
  · exact h1

/-- Every connected finite simple graph `G` admitting an edge clique partition `P` with
`maxEcpCliqueDegree P ≤ 2` is either a generalized line graph or an exceptional graph. -/
theorem IsEdgeCliquePartition.isGeneralizedLineGraph_or_exceptional_of_le_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hG : G.Connected) (hP : IsEdgeCliquePartition G P)
    (hm : maxEcpCliqueDegree P ≤ 2) :
    IsGeneralizedLineGraph G ∨ IsExceptionalGraph G := by
  by_cases hgen : IsGeneralizedLineGraph G
  · exact Or.inl hgen
  · refine Or.inr ((isExceptionalGraph_def G).mpr ⟨hG, ?_, hgen⟩)
    have h1 := hP.neg_maxEcpCliqueDegree_le_adjMinEigenvalue
    have h2 : (maxEcpCliqueDegree P : ℝ) ≤ 2 := by exact_mod_cast hm
    linarith

/-- Every connected finite simple graph `G` admitting an edge clique partition `P` with
`maxEcpCliqueDegree P = 2` is either a generalized line graph or an exceptional graph. -/
theorem IsEdgeCliquePartition.isGeneralizedLineGraph_or_exceptional
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : Finset (Finset (Sym2 V))} (hG : G.Connected) (hP : IsEdgeCliquePartition G P)
    (hm : maxEcpCliqueDegree P = 2) :
    IsGeneralizedLineGraph G ∨ IsExceptionalGraph G :=
  hP.isGeneralizedLineGraph_or_exceptional_of_le_two hG hm.le

end CliqueDegreeOneAndStrictness

end Papers.arxiv_2201_01224
