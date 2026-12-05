module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Pointwise optimal
   multivariate spline method for recovery of twice differentiable functions on a simplex",
   arXiv:2212.11070, https://arxiv.org/abs/2212.11070v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11070.ErrorFunction

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Partition Analysis and Orthogonal Subspace Decomposition

This module formalizes the geometric partition analysis from Section 5, Section 10, and the
Appendix of Borodachov (`arXiv:2212.11070`, `main.tex:365-405`, `1017-1102`, `1242-1276`),
using standard Lean axioms only:

- Face affine spans, barycentric characterizations, and closure of open faces `G_I`.
- Orthogonal decomposition `Q_I ⊕ H_I = ℝ^d` (`equidistantSubspace`, `coe_equidistantSubspace`,
  `lemma_L10a` at `main.tex:1243-1260`).
- Openness of `D_I ⊕ F_I^∘` (`lemma_L10` at `main.tex:1261-1276`).
- Partition of `ℝ^d` into convex cells `φ⁻¹(G_I) = G_I ⊕ (1 / 2)(F_I - c) = (1 / 2)(D_I ⊕ F_I)`
  with nonempty interiors (`nonempty_voronoiFaceInterior`, `prop_partition` at
  `main.tex:396-401`).
-/

namespace Papers.arxiv_2212_11070

public section

open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Face affine spans, barycentric characterizations, and circumcenter properties -/

/-- `faceAffineSpan T I` equals the affine span of the vertices of `faceSimplex T hI`. -/
theorem faceAffineSpan_eq_affineSpan_faceSimplex (T : SimplexD d) {I : Finset (Fin (d + 1))}
    (hI : I.Nonempty) :
    faceAffineSpan T I = affineSpan ℝ (Set.range (faceSimplex T hI).points) := by
  rw [faceAffineSpan_def, faceSimplex_def, Affine.Simplex.range_face_points]

/-- `faceAffineSpan T I` is nonempty whenever `I` is nonempty. -/
theorem nonempty_faceAffineSpan (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    Nonempty (faceAffineSpan T I) := by
  rcases hI with ⟨i, hi⟩
  refine ⟨⟨T.points i, ?_⟩⟩
  rw [faceAffineSpan_def]
  exact mem_affineSpan ℝ ⟨i, hi, rfl⟩

/-- The face circumcenter `c_I` lies in `faceAffineSpan T I`. -/
theorem faceCircumcenter_mem_faceAffineSpan (T : SimplexD d) {I : Finset (Fin (d + 1))}
    (hI : I.Nonempty) :
    faceCircumcenter T hI ∈ faceAffineSpan T I := by
  rw [faceCircumcenter_def, faceAffineSpan_eq_affineSpan_faceSimplex T hI]
  exact (faceSimplex T hI).circumcenter_mem_affineSpan

/-- Every vertex `v_i` (`i ∈ I`) lies at distance `faceCircumradius T hI` from
`faceCircumcenter T hI`. -/
theorem dist_faceCircumcenter_vertex (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty)
    {i : Fin (d + 1)} (hi : i ∈ I) :
    dist (faceCircumcenter T hI) (T.points i) = faceCircumradius T hI := by
  have hmem : T.points i ∈ Set.range (faceSimplex T hI).points := by
    rw [faceSimplex_def, Affine.Simplex.range_face_points]
    exact ⟨i, hi, rfl⟩
  rcases hmem with ⟨k, hk⟩
  rw [faceCircumcenter_def, faceCircumradius_def, ← hk, dist_comm]
  exact (faceSimplex T hI).dist_circumcenter_eq_circumradius k

/-- Norm form of `dist_faceCircumcenter_vertex`: `‖c_I - v_i‖ = R_I` for `i ∈ I`. -/
lemma norm_faceCircumcenter_sub_vertex (T : SimplexD d) {I : Finset (Fin (d + 1))}
    (hI : I.Nonempty) {i : Fin (d + 1)} (hi : i ∈ I) :
    ‖faceCircumcenter T hI - T.points i‖ = faceCircumradius T hI := by
  rw [← dist_eq_norm]
  exact dist_faceCircumcenter_vertex T hI hi

/-- A point belongs to `faceAffineSpan T I` iff all barycentric coordinates outside `I` vanish. -/
theorem mem_faceAffineSpan_iff (T : SimplexD d) (I : Finset (Fin (d + 1))) (x : E d) :
    x ∈ faceAffineSpan T I ↔ ∀ i ∉ I, baryCoord T i x = 0 := by
  constructor
  · intro hx i hi
    have hsub : faceAffineSpan T I ≤ AffineSubspace.comap (baryCoord T i)
        (AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ)) := by
      rw [faceAffineSpan_def, affineSpan_le]
      rintro y ⟨j, hj, rfl⟩
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      change baryCoord T i (T.points j) ∈ AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ)
      rw [baryCoord_apply_ne T hne]
      exact AffineSubspace.self_mem_mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ)
    have hmem := hsub hx
    change baryCoord T i x ∈ AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ) at hmem
    simpa [AffineSubspace.mem_mk'] using hmem
  · intro hzero
    have hsum1 : ∑ i ∈ I, baryCoord T i x = 1 := by
      have htot := sum_baryCoord T x
      rw [← Finset.sum_subset (Finset.subset_univ I)] at htot
      · exact htot
      · intro i _ hi
        exact hzero i hi
    have hsum_sub : ∑ i : I, baryCoord T i.1 x = 1 := by
      rw [Finset.sum_coe_sort I (fun i ↦ baryCoord T i x)]
      exact hsum1
    have hx_eq : x = (Finset.univ : Finset I).affineCombination ℝ (fun i : I ↦ T.points i.1)
        (fun i : I ↦ baryCoord T i.1 x) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_sub]
      rw [Finset.sum_coe_sort I (fun i ↦ baryCoord T i x • T.points i)]
      have htot := sum_baryCoord_smul T x
      rw [← Finset.sum_subset (Finset.subset_univ I)] at htot
      · exact htot.symm
      · intro i _ hi
        rw [hzero i hi, zero_smul]
    have hrange : Set.range (fun i : I ↦ T.points i.1) = T.points '' (I : Set (Fin (d + 1))) := by
      ext y
      simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, Set.mem_image, exists_prop]
    rw [hx_eq, faceAffineSpan_def, ← hrange]
    exact affineCombination_mem_affineSpan hsum_sub (fun i : I ↦ T.points i.1)

/-- A point belongs to `halfFaceAffineSpan T I` iff all `U`-barycentric coordinates outside `I`
vanish. -/
theorem mem_halfFaceAffineSpan_iff (T : SimplexD d) (I : Finset (Fin (d + 1))) (x : E d) :
    x ∈ halfFaceAffineSpan T I ↔ ∀ i ∉ I, halfBaryCoord T i x = 0 := by
  rw [halfFaceAffineSpan_def, ← faceAffineSpan_def]
  simpa only [halfBaryCoord_def] using mem_faceAffineSpan_iff (halfSimplex T) I x

/-- `halfFaceAffineSpan T I` and `faceAffineSpan T I` have the same direction submodule. -/
theorem direction_halfFaceAffineSpan (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    (halfFaceAffineSpan T I).direction = (faceAffineSpan T I).direction := by
  have himg : (halfSimplex T).points '' (I : Set (Fin (d + 1))) =
      halfMap T.circumcenter '' (T.points '' (I : Set (Fin (d + 1)))) := by
    ext y
    simp only [Set.mem_image, halfSimplex_points, halfMap_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨T.points i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [halfFaceAffineSpan_def, faceAffineSpan_def, himg, ← AffineSubspace.map_span,
    AffineSubspace.map_direction]
  have hlin : (halfMap T.circumcenter).linear = (1 / 2 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    have h := (halfMap T.circumcenter).map_vadd (0 : E d) v
    simp only [vadd_eq_add, add_zero, halfMap_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at h ⊢
    have h2 : (1 / 2 : ℝ) • (T.circumcenter + v) =
        (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • T.circumcenter := by
      rw [smul_add]; abel
    have h3 : (halfMap T.circumcenter).linear v + (1 / 2 : ℝ) • T.circumcenter =
        (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • T.circumcenter := h.symm.trans h2
    exact add_right_cancel h3
  rw [hlin]
  ext v
  simp only [Submodule.mem_map, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact Submodule.smul_mem _ _ hu
  · intro hv
    refine ⟨(2 : ℝ) • v, Submodule.smul_mem _ _ hv, ?_⟩
    rw [smul_smul]
    norm_num

/-- Every open face `D_I` is contained in `faceAffineSpan T I`. -/
theorem openFaceT_subset_faceAffineSpan (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    openFaceT T I ⊆ (faceAffineSpan T I : Set (E d)) := by
  intro x hx
  rw [mem_openFaceT_iff] at hx
  exact (mem_faceAffineSpan_iff T I x).2 hx.2

/-- Every open face `G_I` of `U` is contained in `halfFaceAffineSpan T I`. -/
theorem openFaceU_subset_halfFaceAffineSpan (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    openFaceU T I ⊆ (halfFaceAffineSpan T I : Set (E d)) := by
  intro x hx
  rw [mem_openFaceU_iff] at hx
  exact (mem_halfFaceAffineSpan_iff T I x).2 hx.2

/-- Every open face `G_I` of `U` is contained in `halfSimplexSet T`. -/
theorem openFaceU_subset_halfSimplexSet (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    openFaceU T I ⊆ halfSimplexSet T := by
  intro x hx
  rw [mem_openFaceU_iff] at hx
  rw [mem_halfSimplexSet_iff]
  intro i
  by_cases hi : i ∈ I
  · exact (hx.1 i hi).le
  · rw [hx.2 i hi]

/-- Every open face `D_I` for nonempty `I` is nonempty (contains its barycenter). -/
theorem nonempty_openFaceT (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    (openFaceT T I).Nonempty := by
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.2 hI.card_pos
  let w : Fin (d + 1) → ℝ := fun i ↦ if i ∈ I then (I.card : ℝ)⁻¹ else 0
  have hw1 : ∑ i : Fin (d + 1), w i = 1 := by
    simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  refine ⟨∑ i : Fin (d + 1), w i • T.points i, ?_⟩
  rw [mem_openFaceT_iff]
  constructor
  · intro i hi
    rw [baryCoord_sum_smul T hw1 i]
    simp [w, hi, inv_pos.2 hcard_pos]
  · intro i hi
    rw [baryCoord_sum_smul T hw1 i]
    simp [w, hi]

/-- Every open face `G_I` of `U` for nonempty `I` is nonempty. -/
theorem nonempty_openFaceU (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    (openFaceU T I).Nonempty := by
  rcases nonempty_openFaceT (halfSimplex T) hI with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [mem_openFaceU_iff]
  rw [mem_openFaceT_iff] at hx
  simpa only [halfBaryCoord_def] using hx

/-- The closure of `openFaceU T I` equals `halfSimplexSet T ∩ halfFaceAffineSpan T I`. -/
theorem closure_openFaceU_eq (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    closure (openFaceU T I) = halfSimplexSet T ∩ (halfFaceAffineSpan T I : Set (E d)) := by
  have hS_closed : IsClosed (halfSimplexSet T ∩ (halfFaceAffineSpan T I : Set (E d))) := by
    refine (isClosed_halfSimplexSet T).inter ?_
    have hq : (halfFaceAffineSpan T I : Set (E d)) =
        ⋂ i ∈ (Finset.univ \ I), {x | halfBaryCoord T i x = 0} := by
      ext x
      simp [SetLike.mem_coe, mem_halfFaceAffineSpan_iff]
    rw [hq]
    exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_halfBaryCoord T i) continuous_const
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hS_closed
    intro x hx
    exact ⟨openFaceU_subset_halfSimplexSet T I hx,
      openFaceU_subset_halfFaceAffineSpan T I hx⟩
  · intro y hy
    rcases nonempty_openFaceU T hI with ⟨z, hz⟩
    rw [mem_openFaceU_iff] at hz
    have hyU : ∀ i, 0 ≤ halfBaryCoord T i y := (mem_halfSimplexSet_iff T).1 hy.1
    have hyQ : ∀ i ∉ I, halfBaryCoord T i y = 0 := (mem_halfFaceAffineSpan_iff T I y).1 hy.2
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2 : ℝ) (ε / (2 * (‖z - y‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt1 : t < 1 := by linarith
    refine ⟨(1 - t) • y + t • z, ?_, ?_⟩
    · have hcomb : (1 - t) • y + t • z = AffineMap.lineMap y z t := by
        rw [AffineMap.lineMap_apply_module]
      rw [mem_openFaceU_iff]
      constructor
      · intro i hi
        rw [hcomb, (halfBaryCoord T i).apply_lineMap, AffineMap.lineMap_apply_module]
        have h1 : 0 ≤ (1 - t) * halfBaryCoord T i y := mul_nonneg (by linarith) (hyU i)
        have h2 : 0 < t * halfBaryCoord T i z := mul_pos ht_pos (hz.1 i hi)
        simp only [smul_eq_mul]
        linarith
      · intro i hi
        rw [hcomb, (halfBaryCoord T i).apply_lineMap, AffineMap.lineMap_apply_module]
        simp [hyQ i hi, hz.2 i hi]
    · have hsub : y - ((1 - t) • y + t • z) = (-t) • (z - y) := by
        rw [sub_smul, one_smul, neg_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have ht_eps : t ≤ ε / (2 * (‖z - y‖ + 1)) := min_le_right _ _
      have hden : (0 : ℝ) < ‖z - y‖ + 1 := by positivity
      calc t * ‖z - y‖ ≤ (ε / (2 * (‖z - y‖ + 1))) * ‖z - y‖ :=
            mul_le_mul_of_nonneg_right ht_eps (norm_nonneg _)
        _ < (ε / (2 * (‖z - y‖ + 1))) * (‖z - y‖ + 1) := by
            apply mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith

/-! ### Lemma `L10a` (`main.tex:1243-1260`) -/

/-- The affine subspace `H_I = c_I + Q_I^⊥` orthogonal to `Q_I` passing through `c_I`
(`main.tex:1258`). -/
noncomputable def equidistantSubspace (T : SimplexD d) {I : Finset (Fin (d + 1))}
    (hI : I.Nonempty) : AffineSubspace ℝ (E d) :=
  AffineSubspace.mk' (faceCircumcenter T hI) (faceAffineSpan T I).directionᗮ

/-- Definitional unfolding of `equidistantSubspace`. -/
lemma equidistantSubspace_def (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    equidistantSubspace T hI =
      AffineSubspace.mk' (faceCircumcenter T hI) (faceAffineSpan T I).directionᗮ := by rfl

/-- The direction of `equidistantSubspace T hI` is `(faceAffineSpan T I).directionᗮ`. -/
@[simp]
lemma direction_equidistantSubspace (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    (equidistantSubspace T hI).direction = (faceAffineSpan T I).directionᗮ := by
  rw [equidistantSubspace_def, AffineSubspace.direction_mk']

/-- The underlying set of `equidistantSubspace T hI` equals `equidistantSet T I`
(`main.tex:1249-1258`, eq. `5E`). -/
theorem coe_equidistantSubspace (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    (equidistantSubspace T hI : Set (E d)) = equidistantSet T I := by
  have heq_iff : ∀ (x : E d) {i j : Fin (d + 1)}, i ∈ I → j ∈ I →
      (dist x (T.points i) = dist x (T.points j) ↔
        ⟪T.points j - T.points i, x - faceCircumcenter T hI⟫ = 0) := by
    intro x i j hi hj
    have hri : ‖faceCircumcenter T hI - T.points i‖ = faceCircumradius T hI :=
      norm_faceCircumcenter_sub_vertex T hI hi
    have hrj : ‖faceCircumcenter T hI - T.points j‖ = faceCircumradius T hI :=
      norm_faceCircumcenter_sub_vertex T hI hj
    have hdiff_sq :
        ‖x - T.points i‖ ^ 2 - ‖x - T.points j‖ ^ 2 =
          2 * ⟪T.points j - T.points i, x - faceCircumcenter T hI⟫ := by
      have hi_eq : x - T.points i = (x - faceCircumcenter T hI) +
          (faceCircumcenter T hI - T.points i) := by abel
      have hj_eq : x - T.points j = (x - faceCircumcenter T hI) +
          (faceCircumcenter T hI - T.points j) := by abel
      rw [hi_eq, hj_eq, norm_add_sq_real, norm_add_sq_real, hri, hrj]
      have hsub : (faceCircumcenter T hI - T.points i) - (faceCircumcenter T hI - T.points j) =
          T.points j - T.points i := by abel
      have hinner :
          ⟪x - faceCircumcenter T hI, faceCircumcenter T hI - T.points i⟫ -
          ⟪x - faceCircumcenter T hI, faceCircumcenter T hI - T.points j⟫ =
          ⟪T.points j - T.points i, x - faceCircumcenter T hI⟫ := by
        rw [← inner_sub_right, hsub, real_inner_comm]
      linarith
    constructor
    · intro hd
      rw [dist_eq_norm, dist_eq_norm] at hd
      have h0 : ‖x - T.points i‖ ^ 2 - ‖x - T.points j‖ ^ 2 = 0 := by rw [hd, sub_self]
      linarith
    · intro h0
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖x - T.points i‖ ^ 2 = ‖x - T.points j‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (x - T.points i), norm_nonneg (x - T.points j)]
  ext x
  simp only [SetLike.mem_coe, equidistantSubspace_def, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal, mem_equidistantSet_iff]
  constructor
  · intro horth i hi j hj
    rw [heq_iff x hi hj]
    have hdir : T.points j - T.points i ∈ (faceAffineSpan T I).direction := by
      have h1 : T.points j ∈ faceAffineSpan T I := by
        rw [faceAffineSpan_def]; exact mem_affineSpan ℝ ⟨j, hj, rfl⟩
      have h2 : T.points i ∈ faceAffineSpan T I := by
        rw [faceAffineSpan_def]; exact mem_affineSpan ℝ ⟨i, hi, rfl⟩
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h2
    exact horth _ hdir
  · intro heq u hu
    rw [faceAffineSpan_def, direction_affineSpan, vectorSpan_def] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro w ⟨a, ⟨j, hj, rfl⟩, b, ⟨i, hi, rfl⟩, rfl⟩
      simpa [vsub_eq_sub] using (heq_iff x hi hj).1 (heq i hi j hj)
    · simp
    · intro w₁ w₂ _ _ h₁ h₂
      rw [inner_add_left, h₁, h₂, add_zero]
    · intro r w _ hw
      rw [inner_smul_left, hw, mul_zero]

/-- Lemma `L10a` (`main.tex:1243-1260`): for every nonempty `I ⊆ Σ`, `Q_I` and `H_I` are mutually
orthogonal affine subspaces of dimensions `#I - 1` and `d + 1 - #I` respectively, meeting
uniquely at `c_I`, and `Q_I ⊕ H_I = ℝ^d` with unique representation. -/
theorem lemma_L10a (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    AreMutuallyOrthogonal (faceAffineSpan T I : Set (E d)) (equidistantSet T I) ∧
    Module.finrank ℝ (faceAffineSpan T I).direction = I.card - 1 ∧
    Module.finrank ℝ (equidistantSubspace T hI).direction = d + 1 - I.card ∧
    (faceAffineSpan T I : Set (E d)) ∩ equidistantSet T I = {faceCircumcenter T hI} ∧
    ∀ x : E d, ∃! p : E d × E d,
      p.1 ∈ (faceAffineSpan T I : Set (E d)) ∧ p.2 ∈ equidistantSet T I ∧ p.1 + p.2 = x := by
  set S : Submodule ℝ (E d) := (faceAffineSpan T I).direction
  set cI : E d := faceCircumcenter T hI
  have hcI_Q : cI ∈ faceAffineSpan T I := faceCircumcenter_mem_faceAffineSpan T hI
  have hcI_H : cI ∈ equidistantSet T I := by
    rw [← coe_equidistantSubspace T hI]
    exact AffineSubspace.self_mem_mk' cI Sᗮ
  have horth : AreMutuallyOrthogonal (faceAffineSpan T I : Set (E d)) (equidistantSet T I) := by
    rw [areMutuallyOrthogonal_def]
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂
    have ha : a₁ - a₂ ∈ S := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction ha₁ ha₂
    have hb : b₁ - b₂ ∈ Sᗮ := by
      rw [← coe_equidistantSubspace T hI] at hb₁ hb₂
      have := AffineSubspace.vsub_mem_direction hb₁ hb₂
      simpa [vsub_eq_sub, direction_equidistantSubspace] using this
    exact (Submodule.mem_orthogonal S _).1 hb _ ha
  have hdimQ : Module.finrank ℝ S = I.card - 1 := by
    change Module.finrank ℝ (faceAffineSpan T I).direction = I.card - 1
    rw [faceAffineSpan_eq_affineSpan_faceSimplex T hI, direction_affineSpan]
    exact (faceSimplex T hI).independent.finrank_vectorSpan (Fintype.card_fin _)
  have hdimH : Module.finrank ℝ (equidistantSubspace T hI).direction = d + 1 - I.card := by
    rw [direction_equidistantSubspace]
    change Module.finrank ℝ Sᗮ = d + 1 - I.card
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin, hdimQ] at hsum
    have hcard_le : I.card ≤ d + 1 := by
      simpa using Finset.card_le_univ I
    have hcard_pos : 1 ≤ I.card := hI.card_pos
    omega
  have hinter : (faceAffineSpan T I : Set (E d)) ∩ equidistantSet T I = {cI} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxQ, hxH⟩
      have h1 : x - cI ∈ S := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxQ hcI_Q
      have h2 : x - cI ∈ Sᗮ := by
        rw [← coe_equidistantSubspace T hI] at hxH
        simpa [equidistantSubspace_def, AffineSubspace.mem_mk', vsub_eq_sub] using hxH
      have h0 : ⟪x - cI, x - cI⟫ = 0 := (Submodule.mem_orthogonal S _).1 h2 _ h1
      rw [inner_self_eq_zero] at h0
      exact sub_eq_zero.1 h0
    · rintro rfl
      exact ⟨hcI_Q, hcI_H⟩
  have hdecomp : ∀ x : E d, ∃! p : E d × E d,
      p.1 ∈ (faceAffineSpan T I : Set (E d)) ∧ p.2 ∈ equidistantSet T I ∧ p.1 + p.2 = x := by
    intro x
    let v : E d := x - (cI + cI)
    let u : E d := S.starProjection v
    let w : E d := v - u
    have hu : u ∈ S := Submodule.starProjection_apply_mem S v
    have hw : w ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
    refine ⟨(cI + u, cI + w), ⟨?_, ?_, ?_⟩, ?_⟩
    · change cI + u ∈ faceAffineSpan T I
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hu hcI_Q
    · rw [← coe_equidistantSubspace T hI]
      change cI + w ∈ equidistantSubspace T hI
      rw [equidistantSubspace_def, AffineSubspace.mem_mk']
      change cI + w - cI ∈ Sᗮ
      simpa using hw
    · simp only [w, v]; abel
    · rintro ⟨q, h⟩ ⟨hq, hh, hsum⟩
      have hq' : q - (cI + u) ∈ S := by
        have hcu : cI + u ∈ faceAffineSpan T I := by
          simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hu hcI_Q
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hq hcu
      have hh' : h - (cI + w) ∈ Sᗮ := by
        rw [← coe_equidistantSubspace T hI] at hh
        have hcw : cI + w ∈ equidistantSubspace T hI := by
          rw [equidistantSubspace_def, AffineSubspace.mem_mk']
          change cI + w - cI ∈ Sᗮ
          simpa using hw
        have := AffineSubspace.vsub_mem_direction hh hcw
        simpa [vsub_eq_sub, direction_equidistantSubspace] using this
      have htot : (cI + u) + (cI + w) = x := by simp only [w, v]; abel
      have hneg : q - (cI + u) = -(h - (cI + w)) := by
        change q + h = x at hsum
        rw [← htot] at hsum
        refine eq_neg_of_add_eq_zero_left ?_
        calc (q - (cI + u)) + (h - (cI + w)) = (q + h) - ((cI + u) + (cI + w)) := by abel
          _ = 0 := sub_eq_zero.2 hsum
      have h0 : ⟪q - (cI + u), q - (cI + u)⟫ = 0 := by
        have hmem_orth : q - (cI + u) ∈ Sᗮ := hneg ▸ Submodule.neg_mem Sᗮ hh'
        exact (Submodule.mem_orthogonal S _).1 hmem_orth _ hq'
      rw [inner_self_eq_zero] at h0
      have hq_eq : q = cI + u := sub_eq_zero.1 h0
      have hh_eq : h = cI + w := by
        change q + h = x at hsum
        rw [hq_eq] at hsum
        exact add_left_cancel (hsum.trans htot.symm)
      exact Prod.ext hq_eq hh_eq
  exact ⟨horth, hdimQ, hdimH, hinter, hdecomp⟩

/-! ### Lemma `L10` (`main.tex:1261-1276`) -/

/-- Characterization of `voronoiFaceInterior T I` via equidistant points with strictly smaller
distance to vertices in `I` than to vertices outside `I` (`main.tex:1267`). -/
theorem mem_voronoiFaceInterior_iff_dist_lt (T : SimplexD d) {I : Finset (Fin (d + 1))}
    (hI : I.Nonempty) (x : E d) :
    x ∈ voronoiFaceInterior T I ↔
      x ∈ equidistantSet T I ∧ ∀ j ∈ I, ∀ k ∉ I, dist x (T.points j) < dist x (T.points k) := by
  rw [mem_voronoiFaceInterior_iff, mem_equidistantSet_iff]
  constructor
  · rintro ⟨hmem, hnot⟩
    refine ⟨fun i hi j hj ↦ le_antisymm
        ((mem_voronoiCellV_iff T i x).1 (hmem i hi) j)
        ((mem_voronoiCellV_iff T j x).1 (hmem j hj) i),
      fun j hj k hk ↦ ?_⟩
    have hnk := hnot k hk
    rw [mem_voronoiCellV_iff] at hnk
    push Not at hnk
    rcases hnk with ⟨m, hm⟩
    exact lt_of_le_of_lt ((mem_voronoiCellV_iff T j x).1 (hmem j hj) m) hm
  · rintro ⟨heq, hlt⟩
    refine ⟨fun i hi ↦ (mem_voronoiCellV_iff T i x).2 fun m ↦ ?_, fun k hk hmemk ↦ ?_⟩
    · by_cases hm : m ∈ I
      · exact (heq i hi m hm).le
      · exact (hlt i hi m hm).le
    · rcases hI with ⟨j, hj⟩
      have hle := (mem_voronoiCellV_iff T k x).1 hmemk j
      linarith [hlt j hj k hk]

/-- Lemma `L10` (`main.tex:1261-1276`): for every nonempty subset `I ⊆ Σ` (in particular, every
nonempty proper subset as stated in `main.tex:1263`), the direct sum `D_I ⊕ F_I^∘` is open in
`ℝ^d`. -/
theorem lemma_L10 (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    IsOpen (Set.image2 (· + ·) (openFaceT T I) (voronoiFaceInterior T I)) := by
  have hL10a := lemma_L10a T hI
  have hUD_open : IsOpen (⋂ i ∈ I, {x : E d | 0 < baryCoord T i x}) :=
    isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const (continuous_baryCoord T i)
  have hUF_open : IsOpen (⋂ j ∈ I, ⋂ k ∈ (Finset.univ \ I),
      {x : E d | dist x (T.points j) < dist x (T.points k)}) := by
    refine isOpen_biInter_finset fun j _ ↦ isOpen_biInter_finset fun k _ ↦ ?_
    exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  rw [Metric.isOpen_iff]
  rintro x ⟨a, ha, b, hb, rfl⟩
  have haQ : a ∈ (faceAffineSpan T I : Set (E d)) := openFaceT_subset_faceAffineSpan T I ha
  have haUD : a ∈ ⋂ i ∈ I, {y : E d | 0 < baryCoord T i y} := by
    rw [mem_openFaceT_iff] at ha
    simpa using ha.1
  have hbH : b ∈ equidistantSet T I := ((mem_voronoiFaceInterior_iff_dist_lt T hI b).1 hb).1
  have hbUF : b ∈ ⋂ j ∈ I, ⋂ k ∈ (Finset.univ \ I),
      {y : E d | dist y (T.points j) < dist y (T.points k)} := by
    have hlt := ((mem_voronoiFaceInterior_iff_dist_lt T hI b).1 hb).2
    simpa using hlt
  rcases Metric.isOpen_iff.1 hUD_open a haUD with ⟨ε₁, hε₁, hball₁⟩
  rcases Metric.isOpen_iff.1 hUF_open b hbUF with ⟨ε₂, hε₂, hball₂⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy ↦ ?_⟩
  rcases (hL10a.2.2.2.2 y).exists with ⟨⟨q, h⟩, hqQ, hhH, hqh⟩
  have horth_def : ∀ a₁ ∈ (faceAffineSpan T I : Set (E d)), ∀ a₂ ∈ (faceAffineSpan T I : Set (E d)),
      ∀ b₁ ∈ equidistantSet T I, ∀ b₂ ∈ equidistantSet T I, ⟪a₁ - a₂, b₁ - b₂⟫ = 0 :=
    (areMutuallyOrthogonal_def _ _).mp hL10a.1
  have hperp : ⟪q - a, h - b⟫ = 0 := horth_def q hqQ a haQ h hhH b hbH
  have hpyth : ‖y - (a + b)‖ ^ 2 = ‖q - a‖ ^ 2 + ‖h - b‖ ^ 2 := by
    have hsub : y - (a + b) = (q - a) + (h - b) := by rw [← hqh]; abel
    rw [hsub, norm_add_sq_real, hperp]
    ring
  have hy_lt : ‖y - (a + b)‖ < min ε₁ ε₂ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hsq_lt : ‖q - a‖ ^ 2 + ‖h - b‖ ^ 2 < (min ε₁ ε₂) ^ 2 := by
    rw [← hpyth]
    exact sq_lt_sq' (by linarith [norm_nonneg (y - (a + b)), lt_min hε₁ hε₂]) hy_lt
  have hqa_lt : ‖q - a‖ < ε₁ := by
    have hsq1 : ‖q - a‖ ^ 2 < (min ε₁ ε₂) ^ 2 := by linarith [sq_nonneg ‖h - b‖]
    have h1 : ‖q - a‖ < min ε₁ ε₂ := by nlinarith [norm_nonneg (q - a), lt_min hε₁ hε₂]
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hhb_lt : ‖h - b‖ < ε₂ := by
    have hsq2 : ‖h - b‖ ^ 2 < (min ε₁ ε₂) ^ 2 := by linarith [sq_nonneg ‖q - a‖]
    have h2 : ‖h - b‖ < min ε₁ ε₂ := by nlinarith [norm_nonneg (h - b), lt_min hε₁ hε₂]
    exact lt_of_lt_of_le h2 (min_le_right _ _)
  have hqD : q ∈ openFaceT T I := by
    have hqUD : q ∈ ⋂ i ∈ I, {z : E d | 0 < baryCoord T i z} :=
      hball₁ (by simpa [Metric.mem_ball, dist_eq_norm] using hqa_lt)
    rw [mem_openFaceT_iff]
    exact ⟨by simpa using hqUD, (mem_faceAffineSpan_iff T I q).1 hqQ⟩
  have hhF : h ∈ voronoiFaceInterior T I := by
    have hhUF : h ∈ ⋂ j ∈ I, ⋂ k ∈ (Finset.univ \ I),
        {z : E d | dist z (T.points j) < dist z (T.points k)} :=
      hball₂ (by simpa [Metric.mem_ball, dist_eq_norm] using hhb_lt)
    rw [mem_voronoiFaceInterior_iff_dist_lt T hI]
    exact ⟨hhH, by simpa using hhUF⟩
  exact ⟨q, hqD, h, hhF, hqh⟩

/-! ### Proposition `partition` (`main.tex:396-401`, `1017-1102`) -/

/-- Helper: every Voronoi cell `voronoiCellV T i` is convex (`main.tex:1074`). -/
private lemma convex_voronoiCellV (T : SimplexD d) (i : Fin (d + 1)) :
    Convex ℝ (voronoiCellV T i) := by
  intro x hx y hy a b ha hb hab
  rw [mem_voronoiCellV_iff] at hx hy ⊢
  intro j
  have hle_iff : ∀ z : E d, dist z (T.points i) ≤ dist z (T.points j) ↔
      2 * ⟪z, T.points j - T.points i⟫ ≤ ‖T.points j‖ ^ 2 - ‖T.points i‖ ^ 2 := by
    intro z
    have hdiff : ‖z - T.points i‖ ^ 2 - ‖z - T.points j‖ ^ 2 =
        2 * ⟪z, T.points j - T.points i⟫ - (‖T.points j‖ ^ 2 - ‖T.points i‖ ^ 2) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
      ring
    rw [dist_eq_norm, dist_eq_norm]
    constructor
    · intro h
      have hsq : ‖z - T.points i‖ ^ 2 ≤ ‖z - T.points j‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (z - T.points i), norm_nonneg (z - T.points j)]) h
      linarith
    · intro h
      have hsq : ‖z - T.points i‖ ^ 2 ≤ ‖z - T.points j‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (z - T.points i), norm_nonneg (z - T.points j)]
  rw [hle_iff]
  have hx' := (hle_iff x).1 (hx j)
  have hy' := (hle_iff y).1 (hy j)
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  nlinarith

/-- Helper: `openFaceU T I` is convex. -/
private lemma convex_openFaceU (T : SimplexD d) (I : Finset (Fin (d + 1))) :
    Convex ℝ (openFaceU T I) := by
  intro x hx y hy a b ha hb hab
  rw [mem_openFaceU_iff] at hx hy ⊢
  have haff : ∀ j, halfBaryCoord T j (a • x + b • y) =
      a * halfBaryCoord T j x + b * halfBaryCoord T j y := by
    intro j
    have hcomb : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module]
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]
    rw [hcomb, (halfBaryCoord T j).apply_lineMap, AffineMap.lineMap_apply_module]
    have ha_eq : a = 1 - b := by linarith
    simp only [smul_eq_mul, ha_eq]
  constructor
  · intro j hj
    rw [haff j]
    have h1 := hx.1 j hj
    have h2 := hy.1 j hj
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  · intro j hj
    rw [haff j, hx.2 j hj, hy.2 j hj]
    ring

/-- Helper: for any `i`, when `Finset.univ.erase i` is nonempty, its Voronoi face interior
`F_{Σ \ {i}}^∘` is nonempty (`main.tex:1080-1084`). -/
private lemma nonempty_voronoiFaceInterior_erase (T : SimplexD d) (i : Fin (d + 1))
    (hJ : (Finset.univ.erase i).Nonempty) :
    (voronoiFaceInterior T (Finset.univ.erase i)).Nonempty := by
  set J : Finset (Fin (d + 1)) := Finset.univ.erase i
  set S : Submodule ℝ (E d) := (faceAffineSpan T J).direction
  have hL10a := lemma_L10a T hJ
  have hdim_orth : Module.finrank ℝ Sᗮ = 1 := by
    have h := hL10a.2.2.1
    rw [direction_equidistantSubspace] at h
    change Module.finrank ℝ Sᗮ = d + 1 - J.card at h
    have hcard : J.card = d := by
      simp [J, Finset.card_erase_of_mem]
    omega
  have hne_bot : Sᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim_orth
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨n, hnS, hn0⟩
  set cJ : E d := faceCircumcenter T hJ
  set RJ : ℝ := faceCircumradius T hJ
  have hcJ_Q : cJ ∈ faceAffineSpan T J := faceCircumcenter_mem_faceAffineSpan T hJ
  have hδ_ne : ⟪n, cJ - T.points i⟫ ≠ 0 := by
    intro hzero
    have hn_all : ∀ k : Fin (d + 1), ⟪n, T.points k - cJ⟫ = 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        have : T.points k - cJ = -(cJ - T.points k) := by abel
        rw [this, inner_neg_right, hzero, neg_zero]
      · have hkJ : k ∈ J := Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩
        have hdir : T.points k - cJ ∈ S := by
          have hkQ : T.points k ∈ faceAffineSpan T J := by
            rw [faceAffineSpan_def]; exact mem_affineSpan ℝ ⟨k, hkJ, rfl⟩
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hkQ hcJ_Q
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S n).1 hnS _ hdir
    have hn_top : n ∈ (⊤ : Submodule ℝ (E d))ᗮ := by
      have hdir_top : (affineSpan ℝ (Set.range T.points)).direction = ⊤ := by
        rw [affineSpan_simplex_eq_top T, AffineSubspace.direction_top]
      rw [← hdir_top, direction_affineSpan, vectorSpan_def, Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro w ⟨a, ⟨k₁, rfl⟩, b, ⟨k₂, rfl⟩, rfl⟩
        dsimp only
        have hsub : T.points k₁ -ᵥ T.points k₂ = (T.points k₁ - cJ) - (T.points k₂ - cJ) := by
          simp only [vsub_eq_sub]; abel
        rw [hsub, real_inner_comm, inner_sub_right, hn_all k₁, hn_all k₂, sub_self]
      · simp
      · intro w₁ w₂ _ _ h₁ h₂; rw [inner_add_left, h₁, h₂, add_zero]
      · intro r w _ hw; rw [inner_smul_left, hw, mul_zero]
    have hn_self : ⟪n, n⟫ = 0 := (Submodule.mem_orthogonal ⊤ n).1 hn_top n Submodule.mem_top
    exact hn0 (inner_self_eq_zero.1 hn_self)
  set δ : ℝ := ⟪n, cJ - T.points i⟫
  set t : ℝ := (RJ ^ 2 - ‖cJ - T.points i‖ ^ 2 + 1) / (2 * δ)
  refine ⟨cJ + t • n, ?_⟩
  rw [mem_voronoiFaceInterior_iff_dist_lt T hJ]
  have hdist_J : ∀ j ∈ J, ‖(cJ + t • n) - T.points j‖ ^ 2 = t ^ 2 * ‖n‖ ^ 2 + RJ ^ 2 := by
    intro j hj
    have hdir : cJ - T.points j ∈ S := by
      have hjQ : T.points j ∈ faceAffineSpan T J := by
        rw [faceAffineSpan_def]; exact mem_affineSpan ℝ ⟨j, hj, rfl⟩
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hcJ_Q hjQ
    have horth : ⟪cJ - T.points j, n⟫ = 0 := (Submodule.mem_orthogonal S n).1 hnS _ hdir
    have hsub : (cJ + t • n) - T.points j = (cJ - T.points j) + t • n := by abel
    rw [hsub, norm_add_sq_real, norm_faceCircumcenter_sub_vertex T hJ hj, inner_smul_right,
      horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hdist_i : ‖(cJ + t • n) - T.points i‖ ^ 2 = t ^ 2 * ‖n‖ ^ 2 + RJ ^ 2 + 1 := by
    have hsub : (cJ + t • n) - T.points i = (cJ - T.points i) + t • n := by abel
    rw [hsub, norm_add_sq_real, inner_smul_right, real_inner_comm n (cJ - T.points i),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2t : 2 * (t * δ) = RJ ^ 2 - ‖cJ - T.points i‖ ^ 2 + 1 := by
      simp only [t]
      field_simp [hδ_ne]
    change ‖cJ - T.points i‖ ^ 2 + 2 * (t * δ) + t ^ 2 * ‖n‖ ^ 2 = t ^ 2 * ‖n‖ ^ 2 + RJ ^ 2 + 1
    linarith
  constructor
  · rw [mem_equidistantSet_iff]
    intro j hj k hk
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖(cJ + t • n) - T.points j‖ ^ 2 = ‖(cJ + t • n) - T.points k‖ ^ 2 := by
      rw [hdist_J j hj, hdist_J k hk]
    nlinarith [norm_nonneg ((cJ + t • n) - T.points j), norm_nonneg ((cJ + t • n) - T.points k)]
  · intro j hj k hk
    have hki : k = i := by
      by_contra hne
      exact hk (Finset.mem_erase.2 ⟨hne, Finset.mem_univ k⟩)
    subst hki
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖(cJ + t • n) - T.points j‖ ^ 2 < ‖(cJ + t • n) - T.points k‖ ^ 2 := by
      rw [hdist_J j hj, hdist_i]
      linarith
    nlinarith [norm_nonneg ((cJ + t • n) - T.points j), norm_nonneg ((cJ + t • n) - T.points k)]

/-- For every nonempty subset `I ⊆ Σ`, the Voronoi face interior `F_I^∘` is nonempty
(`main.tex:1076-1100`). -/
theorem nonempty_voronoiFaceInterior (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    (voronoiFaceInterior T I).Nonempty := by
  by_cases hI_univ : I = Finset.univ
  · subst hI_univ
    refine ⟨T.circumcenter, ?_⟩
    rw [mem_voronoiFaceInterior_iff]
    refine ⟨fun i _ ↦ (mem_voronoiCellV_iff T i T.circumcenter).2 fun j ↦ ?_,
      fun i hi ↦ absurd (Finset.mem_univ i) hi⟩
    rw [dist_eq_norm, dist_eq_norm, norm_circumcenter_sub_vertex, norm_circumcenter_sub_vertex]
  · set K : Finset (Fin (d + 1)) := Finset.univ \ I
    have hK_ne : K.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hI_univ
      ext i
      simp only [Finset.mem_univ, iff_true]
      by_contra hi
      have : i ∈ K := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at this
      exact Finset.notMem_empty i this
    have herase_ne : ∀ k ∈ K, (Finset.univ.erase k).Nonempty := by
      intro k hk
      rcases hI with ⟨j, hj⟩
      have hjk : j ≠ k := fun h ↦ (Finset.mem_sdiff.1 hk).2 (h ▸ hj)
      exact ⟨j, Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩⟩
    classical
    let y : Fin (d + 1) → E d := fun k ↦
      if hk : k ∈ K then (nonempty_voronoiFaceInterior_erase T k (herase_ne k hk)).choose else 0
    have hy : ∀ k (hk : k ∈ K), y k ∈ voronoiFaceInterior T (Finset.univ.erase k) := fun k hk ↦ by
      simp only [y, dite_eq_left hk]
      exact (nonempty_voronoiFaceInterior_erase T k (herase_ne k hk)).choose_spec
    let α : ℝ := (K.card : ℝ)⁻¹
    have hK_pos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.2 hK_ne.card_pos
    have hα_pos : 0 < α := inv_pos.2 hK_pos
    have hsum_α : ∑ _k ∈ K, α = 1 := by
      simp [α, mul_inv_cancel₀ hK_pos.ne']
    let z : E d := ∑ k ∈ K, α • y k
    have hdiff_id : ∀ (j m : Fin (d + 1)),
        ‖z - T.points m‖ ^ 2 - ‖z - T.points j‖ ^ 2 =
          ∑ k ∈ K, α * (‖y k - T.points m‖ ^ 2 - ‖y k - T.points j‖ ^ 2) := by
      intro j m
      have h1 : ∀ w : E d, ‖w - T.points m‖ ^ 2 - ‖w - T.points j‖ ^ 2 =
          2 * ⟪w, T.points j - T.points m⟫ + ‖T.points m‖ ^ 2 - ‖T.points j‖ ^ 2 := by
        intro w
        rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
        ring
      rw [h1 z]
      have hinner : ⟪z, T.points j - T.points m⟫ =
          ∑ k ∈ K, α * ⟪y k, T.points j - T.points m⟫ := by
        simp only [z, sum_inner, inner_smul_left, conj_trivial]
      have hconst : ∑ _k ∈ K, α * (‖T.points m‖ ^ 2 - ‖T.points j‖ ^ 2) =
          ‖T.points m‖ ^ 2 - ‖T.points j‖ ^ 2 := by
        rw [← Finset.sum_mul, hsum_α, one_mul]
      calc 2 * ⟪z, T.points j - T.points m⟫ + ‖T.points m‖ ^ 2 - ‖T.points j‖ ^ 2
          = 2 * (∑ k ∈ K, α * ⟪y k, T.points j - T.points m⟫) +
              ∑ _k ∈ K, α * (‖T.points m‖ ^ 2 - ‖T.points j‖ ^ 2) := by
            rw [hinner, hconst]; ring
        _ = ∑ k ∈ K, α * (2 * ⟪y k, T.points j - T.points m⟫ +
              ‖T.points m‖ ^ 2 - ‖T.points j‖ ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1; ext k; ring
        _ = ∑ k ∈ K, α * (‖y k - T.points m‖ ^ 2 - ‖y k - T.points j‖ ^ 2) := by
            congr 1; ext k; rw [h1 (y k)]
    refine ⟨z, ?_⟩
    rw [mem_voronoiFaceInterior_iff_dist_lt T hI]
    constructor
    · rw [mem_equidistantSet_iff]
      intro j hj m hm
      rw [dist_eq_norm, dist_eq_norm]
      have h0 : ‖z - T.points m‖ ^ 2 - ‖z - T.points j‖ ^ 2 = 0 := by
        rw [hdiff_id j m]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hjk : j ∈ Finset.univ.erase k :=
          Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_sdiff.1 hk).2 (h ▸ hj), Finset.mem_univ j⟩
        have hmk : m ∈ Finset.univ.erase k :=
          Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_sdiff.1 hk).2 (h ▸ hm), Finset.mem_univ m⟩
        have heq_set := ((mem_voronoiFaceInterior_iff_dist_lt T (herase_ne k hk) _).1 (hy k hk)).1
        have heq := (mem_equidistantSet_iff T _ _).1 heq_set m hmk j hjk
        rw [dist_eq_norm, dist_eq_norm] at heq
        rw [heq, sub_self, mul_zero]
      nlinarith [norm_nonneg (z - T.points m), norm_nonneg (z - T.points j)]
    · intro j hj m hm
      have hmK : m ∈ K := Finset.mem_sdiff.2 ⟨Finset.mem_univ m, hm⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hpos : 0 < ‖z - T.points m‖ ^ 2 - ‖z - T.points j‖ ^ 2 := by
        rw [hdiff_id j m]
        have hsingle :
            ∑ k ∈ K, α * (‖y k - T.points m‖ ^ 2 - ‖y k - T.points j‖ ^ 2) =
            α * (‖y m - T.points m‖ ^ 2 - ‖y m - T.points j‖ ^ 2) := by
          refine Finset.sum_eq_single_of_mem m hmK fun k hk hkm ↦ ?_
          have hjk : j ∈ Finset.univ.erase k :=
            Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_sdiff.1 hk).2 (h ▸ hj), Finset.mem_univ j⟩
          have hmk : m ∈ Finset.univ.erase k :=
            Finset.mem_erase.2 ⟨hkm.symm, Finset.mem_univ m⟩
          have heq_set := ((mem_voronoiFaceInterior_iff_dist_lt T (herase_ne k hk) _).1 (hy k hk)).1
          have heq := (mem_equidistantSet_iff T _ _).1 heq_set m hmk j hjk
          rw [dist_eq_norm, dist_eq_norm] at heq
          rw [heq, sub_self, mul_zero]
        rw [hsingle]
        have hjm : j ∈ Finset.univ.erase m :=
          Finset.mem_erase.2 ⟨fun h ↦ hm (h ▸ hj), Finset.mem_univ j⟩
        have hlt := ((mem_voronoiFaceInterior_iff_dist_lt T (herase_ne m hmK) _).1 (hy m hmK)).2
          j hjm m (Finset.notMem_erase m _)
        rw [dist_eq_norm, dist_eq_norm] at hlt
        have hnn1 : 0 ≤ ‖y m - T.points j‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖y m - T.points m‖ := norm_nonneg _
        have hsq : ‖y m - T.points j‖ ^ 2 < ‖y m - T.points m‖ ^ 2 :=
          sq_lt_sq' (by linarith) hlt
        exact mul_pos hα_pos (sub_pos.2 hsq)
      nlinarith [norm_nonneg (z - T.points m), norm_nonneg (z - T.points j)]

/-- Proposition `partition` (`main.tex:396-401`, eq. `p2`, proved at `main.tex:1017-1102`):
for every nonempty `I ⊆ Σ`, `G_I` and `F_I` are mutually orthogonal, `φ⁻¹(G_I)` is convex with
nonempty interior, and `φ⁻¹(G_I) = G_I ⊕ (1 / 2)(F_I - c) = (1 / 2)(D_I ⊕ F_I)`. -/
theorem prop_partition (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    AreMutuallyOrthogonal (openFaceU T I) (voronoiFace T I) ∧
    Convex ℝ (projU T ⁻¹' openFaceU T I) ∧
    (interior (projU T ⁻¹' openFaceU T I)).Nonempty ∧
    projU T ⁻¹' openFaceU T I =
      Set.image2 (· + ·) (openFaceU T I)
        ((fun y ↦ (1 / 2 : ℝ) • (y - T.circumcenter)) '' voronoiFace T I) ∧
    projU T ⁻¹' openFaceU T I =
      (fun z ↦ (1 / 2 : ℝ) • z) '' Set.image2 (· + ·) (openFaceT T I) (voronoiFace T I) := by
  have hF_sub_H : voronoiFace T I ⊆ equidistantSet T I := by
    intro y hy
    rw [mem_voronoiFace_iff] at hy
    rw [mem_equidistantSet_iff]
    intro i hi j hj
    exact le_antisymm
      ((mem_voronoiCellV_iff T i y).1 (hy i hi) j)
      ((mem_voronoiCellV_iff T j y).1 (hy j hj) i)
  have horth : AreMutuallyOrthogonal (openFaceU T I) (voronoiFace T I) := by
    rw [areMutuallyOrthogonal_def]
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂
    have ha : a₁ - a₂ ∈ (faceAffineSpan T I).direction := by
      rw [← direction_halfFaceAffineSpan]
      have h1 := openFaceU_subset_halfFaceAffineSpan T I ha₁
      have h2 := openFaceU_subset_halfFaceAffineSpan T I ha₂
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h2
    have hb : b₁ - b₂ ∈ (faceAffineSpan T I).directionᗮ := by
      have h1 : b₁ ∈ equidistantSubspace T hI := by
        rw [← SetLike.mem_coe, coe_equidistantSubspace]; exact hF_sub_H hb₁
      have h2 : b₂ ∈ equidistantSubspace T hI := by
        rw [← SetLike.mem_coe, coe_equidistantSubspace]; exact hF_sub_H hb₂
      have := AffineSubspace.vsub_mem_direction h1 h2
      simpa [vsub_eq_sub, direction_equidistantSubspace] using this
    exact (Submodule.mem_orthogonal _ _).1 hb _ ha
  have hp2_1 : projU T ⁻¹' openFaceU T I =
      Set.image2 (· + ·) (openFaceU T I)
        ((fun y ↦ (1 / 2 : ℝ) • (y - T.circumcenter)) '' voronoiFace T I) := by
    ext x
    constructor
    · intro hx
      set u : E d := projU T x
      have hu : u ∈ openFaceU T I := hx
      rw [mem_openFaceU_iff] at hu
      have hineq : ∀ j : Fin (d + 1), ⟪x - u, (halfSimplex T).points j - u⟫ ≤ 0 :=
        fun j ↦ projU_inner_le_zero T x (halfVertex_mem_halfSimplexSet T j)
      have hsum_u : ∑ i ∈ I, halfBaryCoord T i u = 1 := by
        have htot := sum_halfBaryCoord T u
        rw [← Finset.sum_subset (Finset.subset_univ I)] at htot
        · exact htot
        · intro i _ hi; exact hu.2 i hi
      have hsum_vec : ∑ i ∈ I, halfBaryCoord T i u • ((halfSimplex T).points i - u) = 0 := by
        have htot := sum_halfBaryCoord_smul T u
        rw [← Finset.sum_subset (Finset.subset_univ I)] at htot
        · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, htot, hsum_u, one_smul,
            sub_self]
        · intro i _ hi; rw [hu.2 i hi, zero_smul]
      have hsum_zero :
          ∑ i ∈ I, halfBaryCoord T i u * ⟪x - u, (halfSimplex T).points i - u⟫ = 0 := by
        have : ∑ i ∈ I, halfBaryCoord T i u * ⟪x - u, (halfSimplex T).points i - u⟫ =
            ⟪x - u, ∑ i ∈ I, halfBaryCoord T i u • ((halfSimplex T).points i - u)⟫ := by
          simp only [inner_sum, inner_smul_right]
        rw [this, hsum_vec, inner_zero_right]
      have hzero_I : ∀ i ∈ I, ⟪x - u, (halfSimplex T).points i - u⟫ = 0 := by
        intro i hi
        have hnonpos : ∀ k ∈ I,
            halfBaryCoord T k u * ⟪x - u, (halfSimplex T).points k - u⟫ ≤ 0 := fun k hk ↦
          mul_nonpos_of_nonneg_of_nonpos (hu.1 k hk).le (hineq k)
        have hterm0 : halfBaryCoord T i u * ⟪x - u, (halfSimplex T).points i - u⟫ = 0 := by
          have hneg :
              ∑ k ∈ I, -(halfBaryCoord T k u * ⟪x - u, (halfSimplex T).points k - u⟫) = 0 := by
            rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg
            (fun k hk ↦ neg_nonneg.2 (hnonpos k hk))).1 hneg i hi
          linarith
        exact (mul_eq_zero.1 hterm0).resolve_left (hu.1 i hi).ne'
      set y : E d := (2 : ℝ) • (x - u) + T.circumcenter
      have hyF : y ∈ voronoiFace T I := by
        rw [mem_voronoiFace_iff]
        intro i hi
        rw [mem_voronoiCellV_iff]
        intro j
        have hdiff_sq : ‖y - T.points i‖ ^ 2 - ‖y - T.points j‖ ^ 2 =
            8 * ⟪x - u, (halfSimplex T).points j - u⟫ := by
          have hi_eq : y - T.points i = (2 : ℝ) • (x - u) + (T.circumcenter - T.points i) := by
            simp only [y]; abel
          have hj_eq : y - T.points j = (2 : ℝ) • (x - u) + (T.circumcenter - T.points j) := by
            simp only [y]; abel
          rw [hi_eq, hj_eq, norm_add_sq_real, norm_add_sq_real, norm_circumcenter_sub_vertex,
            norm_circumcenter_sub_vertex]
          have hsub_v : (T.circumcenter - T.points i) - (T.circumcenter - T.points j) =
              T.points j - T.points i := by abel
          have huv : T.points j - T.points i =
              (2 : ℝ) • ((halfSimplex T).points j - (halfSimplex T).points i) := by
            rw [halfSimplex_points_sub, smul_smul]; norm_num
          have hinner :
              ⟪(2 : ℝ) • (x - u), T.circumcenter - T.points i⟫ -
              ⟪(2 : ℝ) • (x - u), T.circumcenter - T.points j⟫ =
              4 * ⟪x - u, (halfSimplex T).points j - u⟫ := by
            rw [← inner_sub_right, hsub_v, huv, inner_smul_left, inner_smul_right]
            simp only [conj_trivial]
            have hsplit : (halfSimplex T).points j - (halfSimplex T).points i =
                ((halfSimplex T).points j - u) - ((halfSimplex T).points i - u) := by abel
            rw [hsplit, inner_sub_right, hzero_I i hi, sub_zero]
            ring
          linarith
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖y - T.points i‖ ^ 2 ≤ ‖y - T.points j‖ ^ 2 := by
          linarith [hineq j]
        nlinarith [norm_nonneg (y - T.points i), norm_nonneg (y - T.points j)]
      refine ⟨u, hx, (1 / 2 : ℝ) • (y - T.circumcenter), ⟨y, hyF, rfl⟩, ?_⟩
      simp only [y, add_sub_cancel_right, smul_smul]
      norm_num
    · rintro ⟨u, hu, _, ⟨y, hyF, rfl⟩, rfl⟩
      have hu_mem : u ∈ halfSimplexSet T := openFaceU_subset_halfSimplexSet T I hu
      have hy_le : ∀ i ∈ I, ∀ j : Fin (d + 1),
          ⟪y - T.circumcenter, (halfSimplex T).points j - (halfSimplex T).points i⟫ ≤ 0 := by
        intro i hi j
        have hdist : dist y (T.points i) ≤ dist y (T.points j) :=
          (mem_voronoiCellV_iff T i y).1 ((mem_voronoiFace_iff T I y).1 hyF i hi) j
        rw [dist_eq_norm, dist_eq_norm] at hdist
        have hsq : ‖y - T.points i‖ ^ 2 ≤ ‖y - T.points j‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (y - T.points i), norm_nonneg (y - T.points j)]) hdist
        have hid : ‖y - T.points i‖ ^ 2 - ‖y - T.points j‖ ^ 2 =
            4 * ⟪y - T.circumcenter, (halfSimplex T).points j - (halfSimplex T).points i⟫ := by
          have hi_eq : y - T.points i = (y - T.circumcenter) + (T.circumcenter - T.points i) := by
            abel
          have hj_eq : y - T.points j = (y - T.circumcenter) + (T.circumcenter - T.points j) := by
            abel
          rw [hi_eq, hj_eq, norm_add_sq_real, norm_add_sq_real, norm_circumcenter_sub_vertex,
            norm_circumcenter_sub_vertex]
          have hsub_v : (T.circumcenter - T.points i) - (T.circumcenter - T.points j) =
              T.points j - T.points i := by abel
          have huv : T.points j - T.points i =
              (2 : ℝ) • ((halfSimplex T).points j - (halfSimplex T).points i) := by
            rw [halfSimplex_points_sub, smul_smul]; norm_num
          have hinner :
              ⟪y - T.circumcenter, T.circumcenter - T.points i⟫ -
              ⟪y - T.circumcenter, T.circumcenter - T.points j⟫ =
              2 * ⟪y - T.circumcenter, (halfSimplex T).points j - (halfSimplex T).points i⟫ := by
            rw [← inner_sub_right, hsub_v, huv, inner_smul_right]
          linarith
        linarith
      have hy_eq : ∀ i ∈ I, ∀ j ∈ I,
          ⟪y - T.circumcenter, (halfSimplex T).points j - (halfSimplex T).points i⟫ = 0 := by
        intro i hi j hj
        have h1 := hy_le i hi j
        have h2 := hy_le j hj i
        have hneg : (halfSimplex T).points i - (halfSimplex T).points j =
            -((halfSimplex T).points j - (halfSimplex T).points i) := by abel
        rw [hneg, inner_neg_right] at h2
        linarith
      rcases hI with ⟨i₀, hi₀⟩
      have hu' := (mem_openFaceU_iff T I u).1 hu
      have hsum_u : ∑ i ∈ I, halfBaryCoord T i u = 1 := by
        have htot := sum_halfBaryCoord T u
        rw [← Finset.sum_subset (Finset.subset_univ I)] at htot
        · exact htot
        · intro i _ hi; exact hu'.2 i hi
      have hsum_vec : ∑ i ∈ I, halfBaryCoord T i u • ((halfSimplex T).points i - u) = 0 := by
        have htot := sum_halfBaryCoord_smul T u
        rw [← Finset.sum_subset (Finset.subset_univ I)] at htot
        · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, htot, hsum_u, one_smul,
            sub_self]
        · intro i _ hi; rw [hu'.2 i hi, zero_smul]
      have hval_i₀ : ⟪y - T.circumcenter, (halfSimplex T).points i₀ - u⟫ = 0 := by
        have hconst : ∀ i ∈ I,
            ⟪y - T.circumcenter, (halfSimplex T).points i - u⟫ =
            ⟪y - T.circumcenter, (halfSimplex T).points i₀ - u⟫ := by
          intro i hi
          have hsub : ((halfSimplex T).points i - u) - ((halfSimplex T).points i₀ - u) =
              (halfSimplex T).points i - (halfSimplex T).points i₀ := by abel
          have h0 : ⟪y - T.circumcenter, (halfSimplex T).points i - u⟫ -
              ⟪y - T.circumcenter, (halfSimplex T).points i₀ - u⟫ = 0 := by
            rw [← inner_sub_right, hsub]
            exact hy_eq i₀ hi₀ i hi
          linarith
        calc ⟪y - T.circumcenter, (halfSimplex T).points i₀ - u⟫
            = (∑ i ∈ I, halfBaryCoord T i u) *
                ⟪y - T.circumcenter, (halfSimplex T).points i₀ - u⟫ := by
              rw [hsum_u, one_mul]
          _ = ∑ i ∈ I, halfBaryCoord T i u *
                ⟪y - T.circumcenter, (halfSimplex T).points i - u⟫ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i hi ↦ by rw [hconst i hi]
          _ = ⟪y - T.circumcenter, ∑ i ∈ I,
                halfBaryCoord T i u • ((halfSimplex T).points i - u)⟫ := by
              simp only [inner_sum, inner_smul_right]
          _ = 0 := by rw [hsum_vec, inner_zero_right]
      have hproj_eq : projU T (u + (1 / 2 : ℝ) • (y - T.circumcenter)) = u := by
        rw [projU_eq_iff]
        refine ⟨hu_mem, fun t ht ↦ ?_⟩
        have ht_nn : ∀ j, 0 ≤ halfBaryCoord T j t := (mem_halfSimplexSet_iff T).1 ht
        have ht_sub : t - u = ∑ j : Fin (d + 1),
            halfBaryCoord T j t • ((halfSimplex T).points j - u) := by
          simp only [smul_sub, Finset.sum_sub_distrib, sum_halfBaryCoord_smul, ← Finset.sum_smul,
            sum_halfBaryCoord, one_smul]
        rw [add_sub_cancel_left, ht_sub, inner_sum]
        refine Finset.sum_nonpos fun j _ ↦ ?_
        rw [inner_smul_right, inner_smul_left]
        simp only [conj_trivial]
        have hj_le : ⟪y - T.circumcenter, (halfSimplex T).points j - u⟫ ≤ 0 := by
          have hsplit : (halfSimplex T).points j - u =
              ((halfSimplex T).points i₀ - u) +
              ((halfSimplex T).points j - (halfSimplex T).points i₀) := by abel
          rw [hsplit, inner_add_right, hval_i₀, zero_add]
          exact hy_le i₀ hi₀ j
        exact mul_nonpos_of_nonneg_of_nonpos (ht_nn j)
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hj_le)
      change projU T (u + (1 / 2 : ℝ) • (y - T.circumcenter)) ∈ openFaceU T I
      rw [hproj_eq]
      exact hu
  have hp2_2 : projU T ⁻¹' openFaceU T I =
      (fun z ↦ (1 / 2 : ℝ) • z) '' Set.image2 (· + ·) (openFaceT T I) (voronoiFace T I) := by
    rw [hp2_1, openFaceU_eq_image_halfMap]
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨a + y, ⟨a, ha, y, hy, rfl⟩, ?_⟩
      simp only [halfMap_apply, smul_add, smul_sub]
      abel
    · rintro ⟨_, ⟨a, ha, y, hy, rfl⟩, rfl⟩
      refine ⟨halfMap T.circumcenter a, ⟨a, ha, rfl⟩,
        (1 / 2 : ℝ) • (y - T.circumcenter), ⟨y, hy, rfl⟩, ?_⟩
      simp only [halfMap_apply, smul_add, smul_sub]
      abel
  have hconv : Convex ℝ (projU T ⁻¹' openFaceU T I) := by
    rw [hp2_1]
    have hF_conv : Convex ℝ (voronoiFace T I) := by
      rw [voronoiFace_def]
      exact convex_iInter fun i ↦ convex_iInter fun _ ↦ convex_voronoiCellV T i
    have hF_shift : Convex ℝ ((fun y ↦ (1 / 2 : ℝ) • (y - T.circumcenter)) '' voronoiFace T I) := by
      let f : E d →ᵃ[ℝ] E d :=
        { toFun := fun y ↦ (1 / 2 : ℝ) • (y - T.circumcenter)
          linear := (1 / 2 : ℝ) • LinearMap.id
          map_vadd' := fun p v ↦ by
            simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add, smul_sub]
            abel }
      exact hF_conv.affine_image f
    have hG_conv : Convex ℝ (openFaceU T I) := convex_openFaceU T I
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    rcases hx₁ with ⟨u₁, hu₁, z₁, hz₁, rfl⟩
    rcases hx₂ with ⟨u₂, hu₂, z₂, hz₂, rfl⟩
    refine ⟨a • u₁ + b • u₂, hG_conv hu₁ hu₂ ha hb hab,
      a • z₁ + b • z₂, hF_shift hz₁ hz₂ ha hb hab, ?_⟩
    simp only [smul_add]; abel
  have hint : (interior (projU T ⁻¹' openFaceU T I)).Nonempty := by
    have hW_open : IsOpen (Set.image2 (· + ·) (openFaceT T I) (voronoiFaceInterior T I)) :=
      lemma_L10 T hI
    have hW_ne : (Set.image2 (· + ·) (openFaceT T I) (voronoiFaceInterior T I)).Nonempty := by
      rcases nonempty_openFaceT T hI with ⟨a, ha⟩
      rcases nonempty_voronoiFaceInterior T hI with ⟨b, hb⟩
      exact ⟨a + b, a, ha, b, hb, rfl⟩
    have hopen_img : IsOpen ((fun z : E d ↦ (1 / 2 : ℝ) • z) ''
        Set.image2 (· + ·) (openFaceT T I) (voronoiFaceInterior T I)) :=
      (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).isOpenMap _ hW_open
    have hsub_img : (fun z : E d ↦ (1 / 2 : ℝ) • z) ''
        Set.image2 (· + ·) (openFaceT T I) (voronoiFaceInterior T I) ⊆
        projU T ⁻¹' openFaceU T I := by
      rw [hp2_2]
      rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, (voronoiFaceInterior_def T I ▸ hb).1, rfl⟩, rfl⟩
    exact (hW_ne.image _).mono (interior_maximal hsub_img hopen_img)
  exact ⟨horth, hconv, hint, hp2_1, hp2_2⟩

end

end Papers.arxiv_2212_11070
