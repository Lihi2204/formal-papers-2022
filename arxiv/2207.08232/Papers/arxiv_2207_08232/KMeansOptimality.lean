module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Gabriele Oliva,
   Christoforos N. Hadjicostis, Karl H. Johansson, "Distributed Finite Time k-means Clustering
   with Quantized Communucation and Transmission Stopping", arXiv:2207.08232 (v1),
   https://arxiv.org/abs/2207.08232. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08232.Defs

/-!
# Quantized $k$-Means Clustering Objective, Lloyd Descent, and Problem P1 Optimality

This module formalizes Section IV of Apostolos I. Rikos, Gabriele Oliva,
Christoforos N. Hadjicostis, and Karl H. Johansson, *"Distributed Finite Time $k$-means Clustering
with Quantized Communucation and Transmission Stopping"* (`arXiv:2207.08232v1`) under standard Lean
axioms:

1. **Quantized observations and binary cluster-association matrices**:
   injectivity of the integer-quantized Euclidean embedding (`quantizedToEuclidean_injective`,
   `quantizedToEuclidean_inj`), nonnegativity of valid association matrices
   (`IsAssociationMatrix.nonneg`), and the bijection between valid binary association matrices and
   cluster assignment maps (`isAssociationMatrix_associationMatrixOfAssign`,
   `existsUnique_assign_of_isAssociationMatrix`).
2. **Objective equivalence and assignment-phase optimality**:
   equivalence of Problem **P1**'s `kmeansObjective` and the partition WCSS `distanceObjective`
   (`kmeansObjective_associationMatrixOfAssign_eq_distanceObjective`,
   `distanceObjective_eq_sum_univ`), nearest-centroid assignment existence
   (`isNearestAssignment_nearestClusterIndex`), and assignment-phase optimality for fixed centroids
   (`kmeansObjective_nearestAssignment_le`, `distanceObjective_nearestAssignment_le`).
3. **Refinement-phase optimality, quantized fraction coordinates, and Problem P1 fixed points**:
   exact integer-ratio coordinates of `refinementCentroid` on quantized observations
   (`refinementCentroid_quantized_coord_eq_div`), empirical centroid optimality and uniqueness
   (`distanceObjective_refinementCentroid_le`, `distanceObjective_eq_refinementCentroid_iff`),
   one-step Lloyd WCSS descent (`distanceObjective_lloydStep_le`), and block-coordinate local
   optimality of fixed points for Problem **P1**
   (`isLocallyOptimalKMeansSolution_of_fixedPoint`).

## Main declarations

- `Papers.arxiv_2207_08232.quantizedToEuclidean_injective`,
  `Papers.arxiv_2207_08232.quantizedToEuclidean_inj`
- `Papers.arxiv_2207_08232.IsAssociationMatrix.nonneg`,
  `Papers.arxiv_2207_08232.isAssociationMatrix_associationMatrixOfAssign`,
  `Papers.arxiv_2207_08232.existsUnique_assign_of_isAssociationMatrix`
- `Papers.arxiv_2207_08232.kmeansObjective_associationMatrixOfAssign_eq_distanceObjective`,
  `Papers.arxiv_2207_08232.distanceObjective_eq_sum_univ`,
  `Papers.arxiv_2207_08232.isNearestAssignment_nearestClusterIndex`,
  `Papers.arxiv_2207_08232.kmeansObjective_nearestAssignment_le`,
  `Papers.arxiv_2207_08232.distanceObjective_nearestAssignment_le`
- `Papers.arxiv_2207_08232.refinementCentroid_quantized_coord_eq_div`,
  `Papers.arxiv_2207_08232.distanceObjective_refinementCentroid_le`,
  `Papers.arxiv_2207_08232.distanceObjective_eq_refinementCentroid_iff`,
  `Papers.arxiv_2207_08232.distanceObjective_lloydStep_le`,
  `Papers.arxiv_2207_08232.isLocallyOptimalKMeansSolution_of_fixedPoint`

## Source correspondence

- `Paper.tex`:
  - Section IV:
    `quantizedToEuclidean_injective`, `quantizedToEuclidean_inj`, `IsAssociationMatrix.nonneg`,
    `isAssociationMatrix_associationMatrixOfAssign`, `existsUnique_assign_of_isAssociationMatrix`,
    `kmeansObjective_associationMatrixOfAssign_eq_distanceObjective`,
    `distanceObjective_eq_sum_univ`, `isNearestAssignment_nearestClusterIndex`,
    `kmeansObjective_nearestAssignment_le`, `distanceObjective_nearestAssignment_le`,
    `refinementCentroid_quantized_coord_eq_div`, `distanceObjective_refinementCentroid_le`,
    `distanceObjective_eq_refinementCentroid_iff`, `distanceObjective_lloydStep_le`,
    `isLocallyOptimalKMeansSolution_of_fixedPoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08232

open Finset Function

/-! ### Section IV: $k$-Means Clustering, Quantized Observations, and Problem P1 -/

section KMeansProblemP1
variable {V : Type*}

/-- The quantized-observation embedding `quantizedToEuclidean` is injective. -/
theorem quantizedToEuclidean_injective {d : ℕ} :
    Function.Injective (quantizedToEuclidean (d := d)) := by
  intro u v h
  ext a
  have ha : quantizedToEuclidean u a = quantizedToEuclidean v a := by rw [h]
  rw [quantizedToEuclidean_apply, quantizedToEuclidean_apply] at ha
  exact Int.cast_injective ha

/-- Two integer-quantized vectors have equal Euclidean embeddings if and only if they are equal. -/
@[simp] theorem quantizedToEuclidean_inj {d : ℕ} {u v : Fin d → ℤ} :
    quantizedToEuclidean u = quantizedToEuclidean v ↔ u = v := by
  exact quantizedToEuclidean_injective.eq_iff

/-- Every entry of a valid binary cluster-association matrix is nonnegative. -/
theorem IsAssociationMatrix.nonneg {k : ℕ} {r : Fin k → V → ℤ}
    (hr : IsAssociationMatrix r) (i : Fin k) (j : V) : 0 ≤ r i j := by
  rw [isAssociationMatrix_iff] at hr
  rcases hr.2 i j with h0 | h1 <;> omega

/-- The association matrix induced by any assignment map `assign : V → Fin k` satisfies
`IsAssociationMatrix`. -/
theorem isAssociationMatrix_associationMatrixOfAssign {k : ℕ} (assign : V → Fin k) :
    IsAssociationMatrix (associationMatrixOfAssign assign) := by
  rw [isAssociationMatrix_iff]
  refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · simp [associationMatrixOfAssign_apply]
  · simp only [associationMatrixOfAssign_apply]
    split_ifs <;> omega

/-- Every binary association matrix `r` satisfying `IsAssociationMatrix r` arises from a unique
cluster assignment map `assign : V → Fin k`. -/
theorem existsUnique_assign_of_isAssociationMatrix {k : ℕ} {r : Fin k → V → ℤ}
    (hr : IsAssociationMatrix r) :
    ∃! assign : V → Fin k, r = associationMatrixOfAssign assign := by
  have hr_pair := (isAssociationMatrix_iff r).mp hr
  have hex : ∀ j : V, ∃ i : Fin k, r i j = 1 := by
    intro j
    by_contra! hno
    have hzero : ∀ i : Fin k, r i j = 0 := fun i ↦ (hr_pair.2 i j).resolve_right (hno i)
    have hsum := hr_pair.1 j
    simp [hzero] at hsum
  let assign : V → Fin k := fun j ↦ Classical.choose (hex j)
  have hassign_one : ∀ j : V, r (assign j) j = 1 :=
    fun j ↦ Classical.choose_spec (hex j)
  have hEq : r = associationMatrixOfAssign assign := by
    ext i j
    rw [associationMatrixOfAssign_apply]
    split_ifs with hij
    · rw [← hij, hassign_one j]
    · rcases hr_pair.2 i j with h0 | h1
      · exact h0
      · exfalso
        have hsub : ({assign j, i} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ hr.nonneg l j
        rw [Finset.sum_pair hij, hassign_one j, h1, hr_pair.1 j] at hle
        omega
  refine ⟨assign, hEq, fun assign' h' ↦ ?_⟩
  funext j
  have hval : associationMatrixOfAssign assign (assign' j) j =
      associationMatrixOfAssign assign' (assign' j) j := by
    rw [← hEq, ← h']
  simp only [associationMatrixOfAssign_apply, ↓reduceIte] at hval
  split_ifs at hval with heq
  · exact heq.symm
  · omega

/-- On the binary association matrix `associationMatrixOfAssign assign`, `kmeansObjective` agrees
with `distanceObjective`. -/
theorem kmeansObjective_associationMatrixOfAssign_eq_distanceObjective [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    kmeansObjective (associationMatrixOfAssign assign) x c = distanceObjective assign x c := by
  rw [kmeansObjective_def, distanceObjective_def, ProbabilityTheory.partitionWCSS_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProbabilityTheory.clusterWCSS_apply, ProbabilityTheory.voronoiCluster_apply,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [associationMatrixOfAssign_apply]
  split_ifs <;> simp

/-- Single-sum representation of `distanceObjective` over all nodes `j : V`. -/
theorem distanceObjective_eq_sum_univ [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    distanceObjective assign x c = ∑ j : V, ‖x j - c (assign j)‖ ^ 2 := by
  rw [← kmeansObjective_associationMatrixOfAssign_eq_distanceObjective, kmeansObjective_def,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [associationMatrixOfAssign_apply]

/-- `nearestClusterIndex x c` satisfies the nearest-centroid assignment condition
`IsNearestAssignment`. -/
theorem isNearestAssignment_nearestClusterIndex {k d : ℕ} [NeZero k]
    (x : V → EuclideanSpace ℝ (Fin d)) (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsNearestAssignment (nearestClusterIndex x c) x c := by
  rw [isNearestAssignment_iff]
  intro j i
  rw [nearestClusterIndex_def]
  exact (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun l : Fin k ↦ ‖x j - c l‖ ^ 2)
      Finset.univ_nonempty)).2 i (Finset.mem_univ i)

/-- **Assignment phase optimality (`kmeansObjective`)**: any nearest-centroid assignment minimizes
`kmeansObjective` over all valid association matrices `r` for fixed centroids `c`. -/
theorem kmeansObjective_nearestAssignment_le [Fintype V] {k d : ℕ}
    {assign : V → Fin k} {x : V → EuclideanSpace ℝ (Fin d)}
    {c : Fin k → EuclideanSpace ℝ (Fin d)} (hnear : IsNearestAssignment assign x c)
    {r : Fin k → V → ℤ} (hr : IsAssociationMatrix r) :
    kmeansObjective (associationMatrixOfAssign assign) x c ≤ kmeansObjective r x c := by
  rw [isNearestAssignment_iff] at hnear
  have hr_sum := ((isAssociationMatrix_iff r).mp hr).1
  rw [kmeansObjective_associationMatrixOfAssign_eq_distanceObjective,
    distanceObjective_eq_sum_univ, kmeansObjective_def, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsum_one : ∑ i : Fin k, (r i j : ℝ) = 1 := by
    exact_mod_cast hr_sum j
  calc
    ‖x j - c (assign j)‖ ^ 2 = (∑ i : Fin k, (r i j : ℝ)) * ‖x j - c (assign j)‖ ^ 2 := by
      rw [hsum_one, one_mul]
    _ = ∑ i : Fin k, (r i j : ℝ) * ‖x j - c (assign j)‖ ^ 2 := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin k, (r i j : ℝ) * ‖x j - c i‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnn : (0 : ℝ) ≤ (r i j : ℝ) := by exact_mod_cast hr.nonneg i j
      exact mul_le_mul_of_nonneg_left (hnear j i) hnn

/-- **Assignment phase optimality (`distanceObjective`)**: any nearest-centroid assignment minimizes
`distanceObjective` over all cluster assignment maps `assign' : V → Fin k`. -/
theorem distanceObjective_nearestAssignment_le [Fintype V] {k d : ℕ}
    {assign : V → Fin k} {x : V → EuclideanSpace ℝ (Fin d)}
    {c : Fin k → EuclideanSpace ℝ (Fin d)} (hnear : IsNearestAssignment assign x c)
    (assign' : V → Fin k) :
    distanceObjective assign x c ≤ distanceObjective assign' x c := by
  rw [← kmeansObjective_associationMatrixOfAssign_eq_distanceObjective,
    ← kmeansObjective_associationMatrixOfAssign_eq_distanceObjective]
  exact kmeansObjective_nearestAssignment_le hnear
    (isAssociationMatrix_associationMatrixOfAssign assign')

/-- For integer-quantized observations `x j = quantizedToEuclidean (xℤ j)` and any nonempty cluster
`clusterMemberFinset assign i`, each coordinate `a : Fin d` of `refinementCentroid` is the exact
ratio of the two integer-quantized quantities `∑ j ∈ clusterMemberFinset assign i, xℤ j a` and
`(clusterMemberFinset assign i).card`. -/
theorem refinementCentroid_quantized_coord_eq_div [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (xℤ : V → Fin d → ℤ)
    (cOld : Fin k → EuclideanSpace ℝ (Fin d)) {i : Fin k}
    (h : (clusterMemberFinset assign i).Nonempty) (a : Fin d) :
    refinementCentroid assign (fun j ↦ quantizedToEuclidean (xℤ j)) cOld i a =
      (∑ j ∈ clusterMemberFinset assign i, xℤ j a : ℝ) /
        ((clusterMemberFinset assign i).card : ℝ) := by
  rw [refinementCentroid_of_nonempty _ _ h]
  have hcent := (clusterMemberFinset assign i).centroid_vsub_eq_smul_sum_vsub ℝ
    (p := fun j ↦ quantizedToEuclidean (xℤ j)) h 0
  simp only [vsub_eq_sub, sub_zero] at hcent
  rw [hcent]
  simp [div_eq_inv_mul]

/-- **Refinement phase optimality**: for any fixed cluster assignment `assign`, updating centroids
to `refinementCentroid assign x cOld` minimizes `distanceObjective assign x c` over all centroid
tuples `c`. -/
theorem distanceObjective_refinementCentroid_le [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (cOld c : Fin k → EuclideanSpace ℝ (Fin d)) :
    distanceObjective assign x (refinementCentroid assign x cOld) ≤
      distanceObjective assign x c := by
  rw [distanceObjective_def, distanceObjective_def,
    ProbabilityTheory.partitionWCSS_apply, ProbabilityTheory.partitionWCSS_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← clusterMemberFinset_def]
  by_cases hne : (clusterMemberFinset assign i).Nonempty
  · rw [refinementCentroid_of_nonempty _ _ hne]
    exact ProbabilityTheory.clusterWCSS_centroid_le (clusterMemberFinset assign i) x (c i)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, ProbabilityTheory.clusterWCSS_empty,
      ProbabilityTheory.clusterWCSS_empty]

/-- **Unique refinement optimality**: `c` achieves the minimal refinement objective
`distanceObjective assign x (refinementCentroid assign x c)` if and only if the centroid stopping
condition `refinementCentroid assign x c = c` holds. -/
theorem distanceObjective_eq_refinementCentroid_iff [Fintype V] {k d : ℕ}
    (assign : V → Fin k) (x : V → EuclideanSpace ℝ (Fin d))
    (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    distanceObjective assign x c = distanceObjective assign x (refinementCentroid assign x c) ↔
      refinementCentroid assign x c = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i a
  have hle : ∀ l ∈ (Finset.univ : Finset (Fin k)),
      ProbabilityTheory.clusterWCSS (clusterMemberFinset assign l) x
        (refinementCentroid assign x c l) ≤
      ProbabilityTheory.clusterWCSS (clusterMemberFinset assign l) x (c l) := by
    intro l _
    by_cases hne : (clusterMemberFinset assign l).Nonempty
    · rw [refinementCentroid_of_nonempty _ _ hne]
      exact ProbabilityTheory.clusterWCSS_centroid_le _ x (c l)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, ProbabilityTheory.clusterWCSS_empty,
        ProbabilityTheory.clusterWCSS_empty]
  have hsum :
      ∑ l : Fin k, ProbabilityTheory.clusterWCSS (clusterMemberFinset assign l) x
        (refinementCentroid assign x c l) =
      ∑ l : Fin k, ProbabilityTheory.clusterWCSS (clusterMemberFinset assign l) x (c l) := by
    simpa only [distanceObjective_def, ProbabilityTheory.partitionWCSS_apply,
      ← clusterMemberFinset_def] using h.symm
  have hi := (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)
  by_cases hne : (clusterMemberFinset assign i).Nonempty
  · rw [refinementCentroid_of_nonempty _ _ hne] at hi ⊢
    exact ((ProbabilityTheory.clusterWCSS_eq_centroid_iff hne x (c i)).mp hi.symm).symm ▸ rfl
  · rw [refinementCentroid_of_not_nonempty _ _ hne]

/-- **Lloyd one-step WCSS descent**: alternating a nearest-centroid assignment step (`hnear`) with a
refinement centroid update (`refinementCentroid`) monotonically decreases `distanceObjective`. -/
theorem distanceObjective_lloydStep_le [Fintype V] {k d : ℕ}
    {assign : V → Fin k} (assignOld : V → Fin k)
    (x : V → EuclideanSpace ℝ (Fin d)) (cOld : Fin k → EuclideanSpace ℝ (Fin d))
    (hnear : IsNearestAssignment assign x cOld) :
    distanceObjective assign x (refinementCentroid assign x cOld) ≤
      distanceObjective assignOld x cOld := by
  exact (distanceObjective_refinementCentroid_le assign x cOld cOld).trans
    (distanceObjective_nearestAssignment_le hnear assignOld)

/-- Any fixed point `(assign, c)` of the $k$-means iteration — where `assign` is a nearest-centroid
assignment for `c` (`IsNearestAssignment assign x c`) and `c` satisfies the centroid stopping
condition `refinementCentroid assign x c = c` — yields a locally optimal solution
`(associationMatrixOfAssign assign, c)` to Problem **P1**. -/
theorem isLocallyOptimalKMeansSolution_of_fixedPoint [Fintype V] {k d : ℕ}
    {assign : V → Fin k} {x : V → EuclideanSpace ℝ (Fin d)}
    {c : Fin k → EuclideanSpace ℝ (Fin d)}
    (hnear : IsNearestAssignment assign x c)
    (hfix : refinementCentroid assign x c = c) :
    IsLocallyOptimalKMeansSolution (associationMatrixOfAssign assign) x c := by
  rw [isLocallyOptimalKMeansSolution_iff]
  refine ⟨isAssociationMatrix_associationMatrixOfAssign assign,
    fun r' hr' ↦ kmeansObjective_nearestAssignment_le hnear hr', fun c' ↦ ?_⟩
  rw [kmeansObjective_associationMatrixOfAssign_eq_distanceObjective,
    kmeansObjective_associationMatrixOfAssign_eq_distanceObjective, ← hfix]
  exact distanceObjective_refinementCentroid_le assign x c c'

end KMeansProblemP1

end Papers.arxiv_2207_08232
