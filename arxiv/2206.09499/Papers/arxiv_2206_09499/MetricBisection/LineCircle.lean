module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.HornAngle

/-!
# Metric Bisection of Rectilinear and Line-Circle Horn Angles

This module formalizes the rectilinear and line-circle metric bisection results from Section 2
of Sergiy Koshkin's *Bisecting horn angles* (`arXiv:2206.09499`) on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

- **Rectilinear angle bisectors**: `mem_metricBisectorLocus_affineLines_iff`,
  `angleBisector_mem_metricBisectorLocus`, `angleBisector_isMetricBisector`,
  `mem_metricBisectorLocus_affineLines_eq_angleBisector`,
  `metricBisectorInRegion_affineLines_eq_angleBisector`, `rectilinear_circularArc_midpoint_mem`,
  `rectilinear_perpChord_midpoint_eq`, `rectilinear_perpChord_orth`, and
  `rectilinear_perpChord_midpoint_mem`.
- **Line-circle horn angles (Theorem 1)**: `lineCircleHornRegion`, the focus-directrix geometric
  symptom `line_circle_metricBisector_symptom`, `parabolaLocus_subset_lineCircleHornRegion`,
  `theorem1_line_circle_metricBisector`, `theorem1_parabola_geometry`,
  `dist_focus_ge_of_mem_parabolaLocus`, `metricBisectorInRegion_line_circle_exterior`,
  `parabolaBisectorCurve`, and `isMetricBisector_range_parabolaBisectorCurve`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 2:
  rectilinear angle bisector (Figure 1(a)), line-circle geometric symptom and Theorem 1
  (Figures 1(b), 2(a), line 133).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

open AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace EuclideanSpace

private theorem dist_add_smul_rot90_sq
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (r : ℝ) :
    dist B (V + r • rot90 u) ^ 2 =
      ⟪B - V, u⟫_ℝ ^ 2 + (⟪B - V, rot90 u⟫_ℝ - r) ^ 2 := by
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  rw [dist_eq_norm, show B - (V + r • rot90 u) = (B - V) - r • rot90 u by abel,
    norm_sq_eq_inner_sq_add_inner_rot90_sq hu ((B - V) - r • rot90 u)]
  have h1 : ⟪(B - V) - r • rot90 u, u⟫_ℝ = ⟪B - V, u⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, inner_rot90_self, mul_zero, sub_zero]
  have h2 : ⟪(B - V) - r • rot90 u, rot90 u⟫_ℝ = ⟪B - V, rot90 u⟫_ℝ - r := by
    rw [inner_sub_left, real_inner_smul_left, hn2, mul_one]
  rw [h1, h2]

private theorem inner_add_smul_u_rot90
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (a b : ℝ) :
    ⟪a • u + b • rot90 u, u⟫_ℝ = a ∧ ⟪a • u + b • rot90 u, rot90 u⟫_ℝ = b := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  refine ⟨?_, ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      hu2, inner_rot90_self, mul_one, mul_zero, add_zero]
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_rot90, hn2, mul_zero, mul_one, zero_add]

private theorem inner_angleBisector_sub_rot90
    (V u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪(V + t • (u₁ + u₂)) - V, rot90 u₁⟫_ℝ = t * ⟪u₂, rot90 u₁⟫_ℝ ∧
      ⟪(V + t • (u₁ + u₂)) - V, rot90 u₂⟫_ℝ = -(t * ⟪u₂, rot90 u₁⟫_ℝ) := by
  have hsub : (V + t • (u₁ + u₂)) - V = t • u₁ + t • u₂ := by module
  have hanti : ⟪u₁, rot90 u₂⟫_ℝ = -⟪u₂, rot90 u₁⟫_ℝ := by
    rw [real_inner_comm, ← planarCross_eq_inner_rot90, planarCross_antisymm,
      planarCross_eq_inner_rot90, real_inner_comm]
  refine ⟨?_, ?_⟩
  · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_rot90, mul_zero, zero_add]
  · rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_rot90, mul_zero, add_zero, hanti]
    ring

/-! ### Rectilinear Angle Bisectors -/

section RectilinearBisector

/-- A point `B` lies on the metric bisector locus of two lines through `V` with unit direction
vectors `u₁` and `u₂` if and only if the magnitudes of its signed normal offsets
`⟪B - V, rot90 u₁⟫_ℝ` and `⟪B - V, rot90 u₂⟫_ℝ` coincide. -/
theorem mem_metricBisectorLocus_affineLines_iff
    {V u₁ u₂ B : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    B ∈ metricBisectorLocus (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2))) ↔
      |⟪B - V, rot90 u₁⟫_ℝ| = |⟪B - V, rot90 u₂⟫_ℝ| := by
  rw [mem_metricBisectorLocus_iff, infDist_affineLine_eq_abs_inner hu₁,
    infDist_affineLine_eq_abs_inner hu₂]

/-- Every point `V + t • (u₁ + u₂)` along the classical rectilinear bisector direction `u₁ + u₂`
of two unit direction vectors `u₁, u₂` is equidistant from `affineLine V u₁` and
`affineLine V u₂`. -/
theorem angleBisector_mem_metricBisectorLocus
    {V u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (t : ℝ) :
    V + t • (u₁ + u₂) ∈
      metricBisectorLocus (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_metricBisectorLocus_affineLines_iff hu₁ hu₂]
  rcases inner_angleBisector_sub_rot90 V u₁ u₂ t with ⟨h1, h2⟩
  rw [h1, h2, abs_neg]

/-- The line `Set.range (fun t : ℝ ↦ V + t • (u₁ + u₂))` is a metric bisector of the two lines
`affineLine V u₁` and `affineLine V u₂` for unit vectors `u₁` and `u₂`. -/
theorem angleBisector_isMetricBisector
    {V u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    IsMetricBisector (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (Set.range fun t : ℝ ↦ V + t • (u₁ + u₂)) := by
  rw [isMetricBisector_iff]
  rintro _ ⟨t, rfl⟩
  exact mem_metricBisectorLocus_iff.mp (angleBisector_mem_metricBisectorLocus hu₁ hu₂ t)

/-- **Uniqueness of the rectilinear angle bisector inside the sector (`arXiv:2206.09499`, Section 2,
line 115, Figure 1(a))**: for unit vectors `u₁, u₂` with positive opening angle
`0 < ⟪u₂, rot90 u₁⟫_ℝ`, a point `B` in the sector
`{B | 0 ≤ ⟪B - V, rot90 u₁⟫_ℝ ∧ ⟪B - V, rot90 u₂⟫_ℝ ≤ 0}` lies on
`metricBisectorLocus (affineLine V u₁) (affineLine V u₂)` if and only if `B = V + t • (u₁ + u₂)`
for some `0 ≤ t`. -/
theorem mem_metricBisectorLocus_affineLines_eq_angleBisector
    {V u₁ u₂ B : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hopen : 0 < ⟪u₂, rot90 u₁⟫_ℝ)
    (hsec : 0 ≤ ⟪B - V, rot90 u₁⟫_ℝ ∧ ⟪B - V, rot90 u₂⟫_ℝ ≤ 0) :
    B ∈ metricBisectorLocus (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∃ t : ℝ, 0 ≤ t ∧ B = V + t • (u₁ + u₂) := by
  constructor
  · intro hB
    rw [mem_metricBisectorLocus_affineLines_iff hu₁ hu₂,
      abs_of_nonneg hsec.1, abs_of_nonpos hsec.2] at hB
    have hsum : ⟪B - V, rot90 u₁⟫_ℝ + ⟪B - V, rot90 u₂⟫_ℝ = 0 := by linarith
    have hv_ne : u₁ + u₂ ≠ 0 := by
      intro hzero
      have hu₂_eq : u₂ = -u₁ := eq_neg_of_add_eq_zero_right hzero
      rw [hu₂_eq, inner_neg_left, inner_self_rot90, neg_zero] at hopen
      exact lt_irrefl 0 hopen
    have hv_pos : 0 < ‖u₁ + u₂‖ := norm_pos_iff.mpr hv_ne
    set e : EuclideanSpace ℝ (Fin 2) := ‖u₁ + u₂‖⁻¹ • (u₁ + u₂)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    have hrot_e : ⟪B - V, rot90 e⟫_ℝ = 0 := by
      have hre : rot90 e = ‖u₁ + u₂‖⁻¹ • (rot90 u₁ + rot90 u₂) := by
        simp only [e, rot90_smul, rot90_add]
      rw [hre, real_inner_smul_right, inner_add_right, hsum, mul_zero]
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one he (B - V)
    rw [hrot_e, zero_smul, add_zero] at hdecomp
    set t : ℝ := ⟪B - V, e⟫_ℝ * ‖u₁ + u₂‖⁻¹
    have hBV : B - V = t • (u₁ + u₂) := by
      calc
        B - V = ⟪B - V, e⟫_ℝ • e := hdecomp
        _ = ⟪B - V, e⟫_ℝ • (‖u₁ + u₂‖⁻¹ • (u₁ + u₂)) := rfl
        _ = t • (u₁ + u₂) := by simp only [t]; module
    have hB_eq : B = V + t • (u₁ + u₂) := by rw [← hBV, add_sub_cancel]
    have hinner1 : ⟪B - V, rot90 u₁⟫_ℝ = t * ⟪u₂, rot90 u₁⟫_ℝ := by
      rw [hB_eq]
      exact (inner_angleBisector_sub_rot90 V u₁ u₂ t).1
    have ht_nn : 0 ≤ t := by
      by_contra ht_neg
      push Not at ht_neg
      have hneg : ⟪B - V, rot90 u₁⟫_ℝ < 0 := by
        rw [hinner1]
        exact mul_neg_of_neg_of_pos ht_neg hopen
      linarith [hsec.1]
    exact ⟨t, ht_nn, hB_eq⟩
  · rintro ⟨t, _ht, rfl⟩
    exact angleBisector_mem_metricBisectorLocus hu₁ hu₂ t

/-- Set-level characterization of the metric bisector of two intersecting lines inside their
positive-opening angle sector. -/
theorem metricBisectorInRegion_affineLines_eq_angleBisector
    {V u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hopen : 0 < ⟪u₂, rot90 u₁⟫_ℝ) :
    metricBisectorInRegion (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2)))
        {B | 0 ≤ ⟪B - V, rot90 u₁⟫_ℝ ∧ ⟪B - V, rot90 u₂⟫_ℝ ≤ 0} =
      {B | ∃ t : ℝ, 0 ≤ t ∧ B = V + t • (u₁ + u₂)} := by
  ext B
  rw [mem_metricBisectorInRegion_iff, ← mem_metricBisectorLocus_iff,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsec, hmem⟩
    exact (mem_metricBisectorLocus_affineLines_eq_angleBisector hu₁ hu₂ hopen hsec).mp hmem
  · rintro ⟨t, ht, rfl⟩
    rcases inner_angleBisector_sub_rot90 V u₁ u₂ t with ⟨h1, h2⟩
    have hprod : 0 ≤ t * ⟪u₂, rot90 u₁⟫_ℝ := mul_nonneg ht hopen.le
    exact ⟨⟨by rw [h1]; exact hprod, by rw [h2]; exact neg_nonpos.mpr hprod⟩,
      angleBisector_mem_metricBisectorLocus hu₁ hu₂ t⟩

/-- **Circular-arc midpoint for rectilinear angles (`arXiv:2206.09499`, Section 2, line 165,
Figure 4(a))**: for two intersecting lines `affineLine V u₁` and `affineLine V u₂` with unit
direction vectors `‖u₁‖ = 1`, `‖u₂‖ = 1` and `u₁ + u₂ ≠ 0`, the circular-arc midpoint
`V + r • (‖u₁ + u₂‖⁻¹ • (u₁ + u₂))` lies on `metricBisectorLocus (affineLine V u₁)
(affineLine V u₂)`, has distance `|r|` from `V`, and is equidistant from `V + r • u₁` and
`V + r • u₂`. -/
theorem rectilinear_circularArc_midpoint_mem
    {V u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hne : u₁ + u₂ ≠ 0) (r : ℝ) :
    let M := V + r • (‖u₁ + u₂‖⁻¹ • (u₁ + u₂))
    M ∈ metricBisectorLocus (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist M V = |r| ∧
      dist M (V + r • u₁) = dist M (V + r • u₂) := by
  intro M
  have hv_pos : 0 < ‖u₁ + u₂‖ := norm_pos_iff.mpr hne
  set e : EuclideanSpace ℝ (Fin 2) := ‖u₁ + u₂‖⁻¹ • (u₁ + u₂)
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hM_eq : M = V + (r * ‖u₁ + u₂‖⁻¹) • (u₁ + u₂) := by
    simp only [M]; module
  have hmem :
      M ∈ metricBisectorLocus (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hM_eq]
    exact angleBisector_mem_metricBisectorLocus hu₁ hu₂ (r * ‖u₁ + u₂‖⁻¹)
  have hdistV : dist M V = |r| := by
    rw [show M = V + r • e from rfl, dist_self_add_left, norm_smul, Real.norm_eq_abs, he, mul_one]
  have hinner : ⟪e, u₁⟫_ℝ = ⟪e, u₂⟫_ℝ := by
    have hu1_sq : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
    have hu2_sq : ⟪u₂, u₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
    simp only [e, real_inner_smul_left, inner_add_left, hu1_sq, hu2_sq, real_inner_comm u₂ u₁]
    ring
  have hdist_end : dist M (V + r • u₁) = dist M (V + r • u₂) := by
    have hsq : dist M (V + r • u₁) ^ 2 = dist M (V + r • u₂) ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm,
        show M - (V + r • u₁) = r • e - r • u₁ by simp only [M, e]; module,
        show M - (V + r • u₂) = r • e - r • u₂ by simp only [M, e]; module,
        norm_sub_sq_real, norm_sub_sq_real, norm_smul r e, norm_smul r u₁, norm_smul r u₂,
        he, hu₁, hu₂, real_inner_smul_left (r := r), real_inner_smul_right (r := r),
        real_inner_smul_left (r := r), real_inner_smul_right (r := r), hinner]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  exact ⟨hmem, hdistV, hdist_end⟩

/-- **Perpendicular-chord midpoint identity for rectilinear angles (`arXiv:2206.09499`, Section 2,
line 165)**: for any `V u₁ u₂ : EuclideanSpace ℝ (Fin 2)` and `t : ℝ`, the midpoint of the chord
joining `V + (2 * t) • u₁` on `affineLine V u₁` to `V + (2 * t) • u₂` on `affineLine V u₂`
equals `V + t • (u₁ + u₂)`. -/
theorem rectilinear_perpChord_midpoint_eq
    (V u₁ u₂ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    midpoint ℝ (V + (2 * t) • u₁) (V + (2 * t) • u₂) = V + t • (u₁ + u₂) := by
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]
  module

/-- For unit direction vectors `‖u₁‖ = 1` and `‖u₂‖ = 1`, the chord joining `V + (2 * t) • u₁`
to `V + (2 * t) • u₂` passes through `V + t • (u₁ + u₂)` perpendicularly to `u₁ + u₂`. -/
theorem rectilinear_perpChord_orth
    {V u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (t : ℝ) :
    ⟪(V + (2 * t) • u₁) - (V + t • (u₁ + u₂)), u₁ + u₂⟫_ℝ = 0 ∧
      ⟪(V + (2 * t) • u₂) - (V + t • (u₁ + u₂)), u₁ + u₂⟫_ℝ = 0 := by
  have hu1_sq : ⟪u₁, u₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have hu2_sq : ⟪u₂, u₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
  have h1 : (V + (2 * t) • u₁) - (V + t • (u₁ + u₂)) = t • (u₁ - u₂) := by module
  have h2 : (V + (2 * t) • u₂) - (V + t • (u₁ + u₂)) = (-t) • (u₁ - u₂) := by module
  have horth : ⟪u₁ - u₂, u₁ + u₂⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, hu1_sq, hu2_sq, real_inner_comm u₂ u₁]
    ring
  rw [h1, h2, real_inner_smul_left, real_inner_smul_left, horth, mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

/-- Every perpendicular-chord midpoint `midpoint ℝ (V + (2 * t) • u₁) (V + (2 * t) • u₂)` lies on
`metricBisectorLocus (affineLine V u₁) (affineLine V u₂)` when `‖u₁‖ = 1` and `‖u₂‖ = 1`. -/
theorem rectilinear_perpChord_midpoint_mem
    {V u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (t : ℝ) :
    midpoint ℝ (V + (2 * t) • u₁) (V + (2 * t) • u₂) ∈
      metricBisectorLocus (affineLine V u₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (affineLine V u₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [rectilinear_perpChord_midpoint_eq]
  exact angleBisector_mem_metricBisectorLocus hu₁ hu₂ t

end RectilinearBisector

/-! ### Line-Circle Horn Angle and Theorem 1 -/

section LineCircleBisector

/-- The horn-angle sector between the tangent line `affineLine V u` and the circle of radius `R`
centered at `V + R • rot90 u`, consisting of points on the `+rot90 u` side of the tangent line
and exterior to (or on) the circle. -/
def lineCircleHornRegion (V u : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {B | 0 ≤ ⟪B - V, rot90 u⟫_ℝ ∧ R ≤ dist B (V + R • rot90 u)}

/-- Definitional unfolding of `lineCircleHornRegion`. -/
theorem lineCircleHornRegion_def (V u : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    lineCircleHornRegion V u R =
      {B | 0 ≤ ⟪B - V, rot90 u⟫_ℝ ∧ R ≤ dist B (V + R • rot90 u)} := by
  rfl

/-- Membership characterization of `lineCircleHornRegion`. -/
@[simp, grind =]
theorem mem_lineCircleHornRegion_iff {V u B : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    B ∈ lineCircleHornRegion V u R ↔
      0 ≤ ⟪B - V, rot90 u⟫_ℝ ∧ R ≤ dist B (V + R • rot90 u) := by
  rfl

/-- **Geometric symptom for line-circle metric bisectors**: for `B ∈ lineCircleHornRegion V u R`
with `‖u‖ = 1` and `0 < R`, let `O = V + R • rot90 u` be the circle center,
`A = V + ⟪B - V, u⟫_ℝ • u` be the orthogonal foot of `B` on `affineLine V u`,
`D = A - R • rot90 u` be the point on the directrix `affineLine (V - R • rot90 u) u` obtained by
extending `BA` by `R`, and `C = sphereRadialProj O R B` be the closest point to `B` on
`Sphere.mk O R`. Then `dist B O = R + dist B C`, `dist B D = dist B A + R`, `A`, `C`, `D` realize
the distances from `B` to the tangent line, circle, and directrix, and equidistance from the
tangent line and circle is equivalent to equidistance from `O` and the directrix. -/
theorem line_circle_metricBisector_symptom
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R)
    (hB : B ∈ lineCircleHornRegion V u R) :
    let O := V + R • rot90 u
    let A := V + ⟪B - V, u⟫_ℝ • u
    let D := A - R • rot90 u
    let C := sphereRadialProj O R B
    dist B O = R + dist B C ∧
    dist B D = dist B A + R ∧
    dist B A = Metric.infDist B (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) ∧
    dist B C = Metric.infDist B (Sphere.mk O R : Set (EuclideanSpace ℝ (Fin 2))) ∧
    dist B D =
      Metric.infDist B (affineLine (V - R • rot90 u) u : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (Metric.infDist B (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) =
        Metric.infDist B (Sphere.mk O R : Set (EuclideanSpace ℝ (Fin 2))) ↔
      dist B O =
        Metric.infDist B (affineLine (V - R • rot90 u) u : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro O A D C
  rcases mem_lineCircleHornRegion_iff.mp hB with ⟨hy_nn, hR_le⟩
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hBO_pos : 0 < ‖B - O‖ := lt_of_lt_of_le hR (by simpa [dist_eq_norm] using hR_le)
  have hBO_eq : dist B O = R + dist B C := by
    have hBC_vec : B - C = (1 - R / ‖B - O‖) • (B - O) := by
      simp only [C, sphereRadialProj_def]; module
    have hcoeff_nn : 0 ≤ 1 - R / ‖B - O‖ := by
      rw [sub_nonneg, div_le_one hBO_pos]
      simpa [dist_eq_norm] using hR_le
    have hBC : dist B C = dist B O - R := by
      rw [dist_eq_norm, hBC_vec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn,
        sub_mul, one_mul, div_mul_cancel₀ _ hBO_pos.ne', ← dist_eq_norm]
    linarith
  have hBA_vec : B - A = ⟪B - V, rot90 u⟫_ℝ • rot90 u := by
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - V)
    calc
      B - A = (B - V) - ⟪B - V, u⟫_ℝ • u := by simp only [A]; abel
      _ = ⟪B - V, rot90 u⟫_ℝ • rot90 u := by nth_rw 1 [hdecomp]; abel
  have hBA_eq : dist B A = ⟪B - V, rot90 u⟫_ℝ := by
    rw [dist_eq_norm, hBA_vec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hy_nn, hn, mul_one]
  have hBD_eq : dist B D = dist B A + R := by
    have hBD_vec : B - D = (⟪B - V, rot90 u⟫_ℝ + R) • rot90 u := by
      calc
        B - D = (B - A) + R • rot90 u := by simp only [D]; abel
        _ = (⟪B - V, rot90 u⟫_ℝ + R) • rot90 u := by rw [hBA_vec]; module
    rw [dist_eq_norm, hBD_vec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      hn, mul_one, hBA_eq]
  have hBA_inf :
      dist B A = Metric.infDist B (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [infDist_affineLine_eq_abs_inner hu, abs_of_nonneg hy_nn, hBA_eq]
  have hBC_inf :
      dist B C = Metric.infDist B (Sphere.mk O R : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [infDist_sphere_eq_abs_dist_sub_radius (Sphere.mk O R) hR.le B,
      abs_of_nonneg (sub_nonneg.mpr hR_le)]
    linarith
  have hBD_inf :
      dist B D =
        Metric.infDist B (affineLine (V - R • rot90 u) u : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [infDist_affineLine_eq_abs_inner hu,
      show B - (V - R • rot90 u) = (B - V) + R • rot90 u by abel,
      inner_add_left, real_inner_smul_left, hn2, mul_one,
      abs_of_nonneg (by linarith), hBD_eq, hBA_eq]
  refine ⟨hBO_eq, hBD_eq, hBA_inf, hBC_inf, hBD_inf, ?_⟩
  rw [← hBA_inf, ← hBC_inf, ← hBD_inf]
  exact ⟨fun hAC ↦ by linarith, fun hOD ↦ by linarith⟩

/-- Every point on the focus-directrix parabola `parabolaLocus (V + R • rot90 u)
(affineLine (V - R • rot90 u) u)` lies in `lineCircleHornRegion V u R`. -/
theorem parabolaLocus_subset_lineCircleHornRegion
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) ⊆
      lineCircleHornRegion V u R := by
  intro B hB
  have hcoord := (mem_parabolaLocus_iff_coord hu hR).mp hB
  have hy_nn : 0 ≤ ⟪B - V, rot90 u⟫_ℝ := by rw [hcoord]; positivity
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  have hdist : dist B (V + R • rot90 u) = ⟪B - V, rot90 u⟫_ℝ + R := by
    rw [mem_parabolaLocus_iff, infDist_affineLine_eq_abs_inner hu,
      show B - (V - R • rot90 u) = (B - V) + R • rot90 u by abel,
      inner_add_left, real_inner_smul_left, hn2, mul_one, abs_of_nonneg (by linarith)] at hB
    exact hB
  exact mem_lineCircleHornRegion_iff.mpr ⟨hy_nn, by linarith⟩

/-- **Theorem 1 (`arXiv:2206.09499`, Section 2)**: inside `lineCircleHornRegion V u R`, the
metric bisector of the tangent line `affineLine V u` and the circle `Sphere.mk (V + R • rot90 u) R`
is the parabola with focus at the circle center `V + R • rot90 u` and directrix
`affineLine (V - R • rot90 u) u`. -/
theorem theorem1_line_circle_metricBisector
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    metricBisectorInRegion (affineLine V u : Set (EuclideanSpace ℝ (Fin 2)))
        (Sphere.mk (V + R • rot90 u) R : Set (EuclideanSpace ℝ (Fin 2)))
        (lineCircleHornRegion V u R) =
      parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) := by
  apply Set.Subset.antisymm
  · intro B hB
    rcases mem_metricBisectorInRegion_iff.mp hB with ⟨hreg, heq⟩
    rw [mem_parabolaLocus_iff]
    exact (line_circle_metricBisector_symptom hu hR hreg).2.2.2.2.2.mp heq
  · intro B hB
    have hreg := parabolaLocus_subset_lineCircleHornRegion hu hR hB
    rw [mem_parabolaLocus_iff] at hB
    exact mem_metricBisectorInRegion_iff.mpr
      ⟨hreg, (line_circle_metricBisector_symptom hu hR hreg).2.2.2.2.2.mpr hB⟩

/-- **Theorem 1 focal-distance and parallel-directrix properties (`arXiv:2206.09499`, Section 2,
line 133)**: for `‖u‖ = 1` and `0 < R`, the vertex `V` lies on the parabolic bisector
`parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u)`, the focal distance
`dist V (V + R • rot90 u)` equals `R`, and the directrix `affineLine (V - R • rot90 u) u` is
parallel to the tangent line `affineLine V u`. -/
theorem theorem1_parabola_geometry
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    V ∈ parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) ∧
      dist V (V + R • rot90 u) = R ∧
      (affineLine (V - R • rot90 u) u).direction = (affineLine V u).direction := by
  refine ⟨self_mem_parabolaLocus hu hR, ?_, ?_⟩
  · rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_rot90, hu, mul_one]
  · rw [direction_affineLine, direction_affineLine]

/-- For `‖u‖ = 1` and `0 < R`, every point `B` on the focus-directrix parabola
`parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u)` has distance at least `R`
from the focus `V + R • rot90 u`, with equality `dist B (V + R • rot90 u) = R` if and only if
`B = V` (verifying that `V` is the vertex of the parabola in Theorem 1). -/
theorem dist_focus_ge_of_mem_parabolaLocus
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R)
    (hB : B ∈ parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u)) :
    R ≤ dist B (V + R • rot90 u) ∧ (dist B (V + R • rot90 u) = R ↔ B = V) := by
  have hcoord : ⟪B - V, rot90 u⟫_ℝ = ⟪B - V, u⟫_ℝ ^ 2 / (4 * R) :=
    (mem_parabolaLocus_iff_coord hu hR).mp hB
  have hy_nn : 0 ≤ ⟪B - V, rot90 u⟫_ℝ := by rw [hcoord]; positivity
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  have hdist : dist B (V + R • rot90 u) = ⟪B - V, u⟫_ℝ ^ 2 / (4 * R) + R := by
    have hpar := mem_parabolaLocus_iff.mp hB
    rw [infDist_affineLine_eq_abs_inner hu,
      show B - (V - R • rot90 u) = (B - V) + R • rot90 u by abel,
      inner_add_left, real_inner_smul_left, hn2, mul_one,
      abs_of_nonneg (by linarith), hcoord] at hpar
    exact hpar
  refine ⟨?_, ?_⟩
  · rw [hdist]
    have hnonneg : 0 ≤ ⟪B - V, u⟫_ℝ ^ 2 / (4 * R) := by positivity
    linarith
  · constructor
    · intro heq
      rw [hdist, add_eq_right, div_eq_zero_iff] at heq
      have hx0 : ⟪B - V, u⟫_ℝ = 0 :=
        sq_eq_zero_iff.mp (heq.resolve_right (by positivity))
      have hy0 : ⟪B - V, rot90 u⟫_ℝ = 0 := by rw [hcoord, hx0]; ring
      have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - V)
      rw [hx0, hy0, zero_smul, zero_smul, add_zero] at hdecomp
      exact sub_eq_zero.mp hdecomp
    · rintro rfl
      exact (theorem1_parabola_geometry hu hR).2.1

/-- Across the entire exterior `{B | R ≤ dist B (V + R • rot90 u)}` of the circle, the locus of
points equidistant from `affineLine V u` and `Sphere.mk (V + R • rot90 u) R` decomposes as the
union of the focus-directrix parabola and the outward normal ray
`{B | ⟪B - V, u⟫_ℝ = 0 ∧ ⟪B - V, rot90 u⟫_ℝ ≤ 0}`. -/
theorem metricBisectorInRegion_line_circle_exterior
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    metricBisectorInRegion (affineLine V u : Set (EuclideanSpace ℝ (Fin 2)))
        (Sphere.mk (V + R • rot90 u) R : Set (EuclideanSpace ℝ (Fin 2)))
        {B | R ≤ dist B (V + R • rot90 u)} =
      parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) ∪
        {B | ⟪B - V, u⟫_ℝ = 0 ∧ ⟪B - V, rot90 u⟫_ℝ ≤ 0} := by
  ext B
  have hd_sq := dist_add_smul_rot90_sq (B := B) (V := V) hu R
  rw [mem_metricBisectorInRegion_iff, Set.mem_ofPred_eq, Set.mem_union,
    mem_parabolaLocus_iff_coord hu hR, Set.mem_ofPred_eq,
    infDist_affineLine_eq_abs_inner hu,
    infDist_sphere_eq_abs_dist_sub_radius (Sphere.mk (V + R • rot90 u) R) hR.le B]
  set x := ⟪B - V, u⟫_ℝ
  set y := ⟪B - V, rot90 u⟫_ℝ
  constructor
  · rintro ⟨hR_le, heq⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hR_le)] at heq
    have hd_eq : dist B (V + R • rot90 u) = |y| + R := by linarith
    have hsq : (|y| + R) ^ 2 = x ^ 2 + (y - R) ^ 2 := by rw [← hd_eq, hd_sq]
    rw [add_sq, sq_abs] at hsq
    by_cases hy : 0 ≤ y
    · left
      rw [abs_of_nonneg hy] at hsq
      have hx4 : 4 * R * y = x ^ 2 := by linarith
      field_simp [hR.ne']; linarith
    · right
      push Not at hy
      rw [abs_of_neg hy] at hsq
      exact ⟨sq_eq_zero_iff.mp (by linarith), hy.le⟩
  · rintro (hpar | ⟨hx0, hy_le⟩)
    · have hmem : B ∈ parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) :=
        (mem_parabolaLocus_iff_coord hu hR).mpr hpar
      have hreg := parabolaLocus_subset_lineCircleHornRegion hu hR hmem
      have heq := (line_circle_metricBisector_symptom hu hR hreg).2.2.2.2.2.mpr
        ((mem_parabolaLocus_iff).mp hmem)
      rw [infDist_affineLine_eq_abs_inner hu,
        infDist_sphere_eq_abs_dist_sub_radius (Sphere.mk (V + R • rot90 u) R) hR.le B] at heq
      exact ⟨(mem_lineCircleHornRegion_iff.mp hreg).2, heq⟩
    · have hx0' : x = 0 := hx0
      have hd_eq : dist B (V + R • rot90 u) = R - y := by
        have hsq : dist B (V + R • rot90 u) ^ 2 = (R - y) ^ 2 := by rw [hd_sq, hx0']; ring
        exact (sq_eq_sq₀ dist_nonneg (by linarith)).mp hsq
      have hR_le : R ≤ dist B (V + R • rot90 u) := by linarith
      refine ⟨hR_le, ?_⟩
      rw [abs_of_nonpos hy_le, abs_of_nonneg (sub_nonneg.mpr hR_le)]
      linarith

/-- Explicit Cartesian parametrization of the parabolic metric bisector of `affineLine V u` and
`Sphere.mk (V + R • rot90 u) R` in the orthonormal frame `(u, rot90 u)` centered at `V`. -/
noncomputable def parabolaBisectorCurve
    (V u : EuclideanSpace ℝ (Fin 2)) (R t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  V + t • u + (t ^ 2 / (4 * R)) • rot90 u

/-- Definitional unfolding of `parabolaBisectorCurve`. -/
theorem parabolaBisectorCurve_def
    (V u : EuclideanSpace ℝ (Fin 2)) (R t : ℝ) :
    parabolaBisectorCurve V u R t = V + t • u + (t ^ 2 / (4 * R)) • rot90 u := by
  rfl

/-- Evaluation of `parabolaBisectorCurve` at any parameter `t`. -/
@[simp, grind =]
theorem parabolaBisectorCurve_apply
    (V u : EuclideanSpace ℝ (Fin 2)) (R t : ℝ) :
    parabolaBisectorCurve V u R t = V + t • u + (t ^ 2 / (4 * R)) • rot90 u := by
  rfl

/-- Every point `parabolaBisectorCurve V u R t` lies on the focus-directrix parabola
`parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u)`. -/
theorem parabolaBisectorCurve_mem_parabolaLocus
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    parabolaBisectorCurve V u R t ∈
      parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) := by
  rw [mem_parabolaLocus_iff_coord hu hR]
  have hsub : parabolaBisectorCurve V u R t - V = t • u + (t ^ 2 / (4 * R)) • rot90 u := by
    simp only [parabolaBisectorCurve_def]; abel
  rcases inner_add_smul_u_rot90 hu t (t ^ 2 / (4 * R)) with ⟨hx, hy⟩
  rw [hsub, hx, hy]

/-- The image of `parabolaBisectorCurve V u R` coincides with
`parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u)`. -/
theorem range_parabolaBisectorCurve_eq_parabolaLocus
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    Set.range (parabolaBisectorCurve V u R) =
      parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) := by
  ext B
  constructor
  · rintro ⟨t, rfl⟩
    exact parabolaBisectorCurve_mem_parabolaLocus hu hR t
  · intro hB
    refine ⟨⟪B - V, u⟫_ℝ, ?_⟩
    have hy := (mem_parabolaLocus_iff_coord hu hR).mp hB
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - V)
    rw [parabolaBisectorCurve_def, ← hy, add_assoc, ← hdecomp, add_sub_cancel]

/-- The parametrized curve `Set.range (parabolaBisectorCurve V u R)` is a metric bisector of
`affineLine V u` and `Sphere.mk (V + R • rot90 u) R`. -/
theorem isMetricBisector_range_parabolaBisectorCurve
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    IsMetricBisector (affineLine V u : Set (EuclideanSpace ℝ (Fin 2)))
      (Sphere.mk (V + R • rot90 u) R : Set (EuclideanSpace ℝ (Fin 2)))
      (Set.range (parabolaBisectorCurve V u R)) := by
  rw [range_parabolaBisectorCurve_eq_parabolaLocus hu hR,
    ← theorem1_line_circle_metricBisector hu hR]
  exact isMetricBisector_metricBisectorInRegion _ _ _

end LineCircleBisector

end Papers.arxiv_2206_09499
