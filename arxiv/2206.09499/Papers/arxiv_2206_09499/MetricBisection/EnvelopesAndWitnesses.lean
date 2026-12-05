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

public import Papers.arxiv_2206_09499.MetricBisection.LineCircle
public import Papers.arxiv_2206_09499.MetricBisection.CircleCircle
public import Papers.arxiv_2206_09499.MetricBisection.PappusChain

/-!
# Wavefront Envelopes, Alternative Bisectors, and Non-Vacuity Witnesses

This module formalizes the wavefront envelope tangency, alternative bisector inequivalence, and
non-vacuity witness results from Section 2 of Sergiy Koshkin's *Bisecting horn
angles* (`arXiv:2206.09499`) on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

- **Wavefront envelope tangency**: `wavefront_circle_isTangentAt_of_metricBisector`,
  `wavefront_circle_isTangent_sameSide_of_metricBisector`, and
  `wavefront_circle_isExtTangent_oppSide_of_metricBisector`.
- **Inequivalence of vertical-chord and circular-arc bisectors**:
  `verticalMidpoint_endpoints_mem`, `verticalBisector_not_mem_parabolaLocus`,
  `circularArcMidpoint_endpoints_mem`, and `circularArcBisector_not_mem_parabolaLocus`.
- **Concrete non-vacuity witnesses**: `metricBisection_nonvacuous_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 2,
  alternative bisectors and wavefront envelopes (Figures 4(a), 4(b), lines 165–176).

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

/-! ### Wavefront Envelope Tangency and Alternative Bisectors -/

section WavefrontAndVerticalBisector

private theorem dist_sphereRadialProj_of_le
    {B O : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : R ≤ dist B O) (hB : B ≠ O) :
    dist B (sphereRadialProj O R B) = dist B O - R := by
  have hvec : B - sphereRadialProj O R B = (1 - R / ‖B - O‖) • (B - O) := by
    simp only [sphereRadialProj_def]; module
  have hpos : 0 < ‖B - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hB)
  have hcoeff : 0 ≤ 1 - R / ‖B - O‖ := by
    rw [sub_nonneg, div_le_one hpos]; simpa [dist_eq_norm] using hR
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff,
    sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', ← dist_eq_norm]

private theorem dist_sphereRadialProj_of_ge
    {B O : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : dist B O ≤ R) (hB : B ≠ O) :
    dist B (sphereRadialProj O R B) = R - dist B O := by
  have hvec : B - sphereRadialProj O R B = (1 - R / ‖B - O‖) • (B - O) := by
    simp only [sphereRadialProj_def]; module
  have hpos : 0 < ‖B - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hB)
  have hcoeff : 1 - R / ‖B - O‖ ≤ 0 := by
    rw [sub_nonpos, one_le_div hpos]; simpa [dist_eq_norm] using hR
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs, abs_of_nonpos hcoeff,
    neg_sub, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul, ← dist_eq_norm]

/-- **Wavefront envelope tangency (`arXiv:2206.09499`, Section 2, Figure 4(b))**: for any point
`B` on the line-circle metric bisector with `R < dist B (V + R • rot90 u)`, the circular
wavefront `Sphere.mk B r` of radius `r = Metric.infDist B (affineLine V u)` is tangent to
`affineLine V u` at the orthogonal foot `V + ⟪B - V, u⟫_ℝ • u` and externally tangent to
`Sphere.mk (V + R • rot90 u) R` at `sphereRadialProj (V + R • rot90 u) R B`. -/
theorem wavefront_circle_isTangentAt_of_metricBisector
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R)
    (hB : B ∈ metricBisectorInRegion (affineLine V u : Set (EuclideanSpace ℝ (Fin 2)))
      (Sphere.mk (V + R • rot90 u) R : Set (EuclideanSpace ℝ (Fin 2)))
      (lineCircleHornRegion V u R))
    (hBR : R < dist B (V + R • rot90 u)) :
    let r := Metric.infDist B (affineLine V u : Set (EuclideanSpace ℝ (Fin 2)))
    (Sphere.mk B r).IsTangentAt (V + ⟪B - V, u⟫_ℝ • u) (affineLine V u) ∧
    (Sphere.mk B r).IsExtTangentAt (Sphere.mk (V + R • rot90 u) R)
      (sphereRadialProj (V + R • rot90 u) R B) := by
  intro r
  rcases mem_metricBisectorInRegion_iff.mp hB with ⟨hreg, heq⟩
  rcases line_circle_metricBisector_symptom hu hR hreg with
    ⟨hBO, _hBD, hBA_inf, hBC_inf, _hBD_inf, _hsymp⟩
  set O := V + R • rot90 u
  set A := V + ⟪B - V, u⟫_ℝ • u
  set C := sphereRadialProj O R B
  have hB_ne_O : B ≠ O := fun hEq ↦ by rw [hEq, dist_self] at hBR; linarith
  have hC_mem : C ∈ Sphere.mk O R := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_sphereRadialProj_center hR.le hB_ne_O
  have hBA_vec : B - A = ⟪B - V, rot90 u⟫_ℝ • rot90 u := by
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - V)
    calc
      B - A = (B - V) - ⟪B - V, u⟫_ℝ • u := by simp only [A]; abel
      _ = ⟪B - V, rot90 u⟫_ℝ • rot90 u := by nth_rw 1 [hdecomp]; abel
  refine ⟨⟨by rw [EuclideanGeometry.mem_sphere, dist_comm]; exact hBA_inf,
    mem_affineLine_iff_exists_smul.mpr ⟨⟪B - V, u⟫_ℝ, rfl⟩, ?_⟩, ?_⟩
  · intro P hP
    rcases mem_affineLine_iff_exists_smul.mp hP with ⟨t, rfl⟩
    rw [Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub,
      show V + t • u - A = (t - ⟪B - V, u⟫_ℝ) • u by simp only [A]; module,
      show A - B = -(⟪B - V, rot90 u⟫_ℝ • rot90 u) by rw [← neg_sub, hBA_vec],
      inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_rot90, mul_zero, mul_zero, neg_zero]
  · refine ⟨by rw [EuclideanGeometry.mem_sphere, dist_comm]; exact hBC_inf.trans heq.symm,
      hC_mem, dist_add_dist_eq_iff.mp ?_⟩
    have hCO : dist C O = R := EuclideanGeometry.mem_sphere.mp hC_mem
    linarith

/-- **Wavefront envelope tangency for same-side circle-circle metric bisectors (`arXiv:2206.09499`,
Section 2, line 176, Figure 4(b))**: for `B` on the metric bisector of `S₁ := Sphere.mk O₁ R₁`
and `S₂ := Sphere.mk O₂ R₂` inside `sameSideCircleHornRegion V u R₁ R₂` with `‖u‖ = 1` and
`0 < R₁, 0 < R₂`, the circular wavefront `Sphere.mk B r` of radius `r = Metric.infDist B S₁` is
externally tangent to `S₁` at `sphereRadialProj O₁ R₁ B` and internally tangent to `S₂` at
`sphereRadialProj O₂ R₂ B`. -/
theorem wavefront_circle_isTangent_sameSide_of_metricBisector
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hB : B ∈ metricBisectorInRegion
      (Sphere.mk (V + R₁ • rot90 u) R₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (Sphere.mk (V + R₂ • rot90 u) R₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (sameSideCircleHornRegion V u R₁ R₂)) :
    let S₁ := Sphere.mk (V + R₁ • rot90 u) R₁
    let S₂ := Sphere.mk (V + R₂ • rot90 u) R₂
    let r := Metric.infDist B (S₁ : Set (EuclideanSpace ℝ (Fin 2)))
    (Sphere.mk B r).IsExtTangentAt S₁ (sphereRadialProj S₁.center R₁ B) ∧
    (Sphere.mk B r).IsIntTangentAt S₂ (sphereRadialProj S₂.center R₂ B) := by
  intro S₁ S₂ r
  rcases mem_metricBisectorInRegion_iff.mp hB with ⟨hreg, heq⟩
  rcases mem_sameSideCircleHornRegion_iff.mp hreg with ⟨h1, h2⟩
  set C₁ := sphereRadialProj S₁.center R₁ B
  set C₂ := sphereRadialProj S₂.center R₂ B
  have hr_eq₁ : r = dist B S₁.center - R₁ := by
    have hinf := infDist_sphere_eq_abs_dist_sub_radius S₁ hR₁.le B
    rwa [abs_of_nonneg (sub_nonneg.mpr h1)] at hinf
  have hr_eq₂ : r = R₂ - dist B S₂.center := by
    have hinf := infDist_sphere_eq_abs_dist_sub_radius S₂ hR₂.le B
    rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hinf
    exact heq.trans (hinf.trans (by ring))
  have hB_ne₁ : B ≠ S₁.center := fun h ↦ by rw [h, dist_self] at h1; linarith
  have hB_ne₂ : B ≠ S₂.center := fun h ↦ by
    have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
    have hcenters : dist S₂.center S₁.center = |R₂ - R₁| := by
      dsimp only [S₁, S₂]
      rw [dist_eq_norm,
        show (V + R₂ • rot90 u) - (V + R₁ • rot90 u) = (R₂ - R₁) • rot90 u by module,
        norm_smul, Real.norm_eq_abs, hn, mul_one]
    have hR₂' : r = R₂ := by rw [hr_eq₂, h, dist_self, sub_zero]
    have hR₁' : r = |R₂ - R₁| - R₁ := by rw [hr_eq₁, h, hcenters]
    rcases abs_cases (R₂ - R₁) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hC₁_mem : C₁ ∈ S₁ := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_sphereRadialProj_center hR₁.le hB_ne₁
  have hC₂_mem : C₂ ∈ S₂ := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_sphereRadialProj_center hR₂.le hB_ne₂
  have hBC₁ : dist B C₁ = r := by rw [dist_sphereRadialProj_of_le h1 hB_ne₁, hr_eq₁]
  have hBC₂ : dist B C₂ = r := by rw [dist_sphereRadialProj_of_ge h2 hB_ne₂, hr_eq₂]
  refine ⟨⟨by rw [EuclideanGeometry.mem_sphere, dist_comm]; exact hBC₁, hC₁_mem,
      dist_add_dist_eq_iff.mp ?_⟩,
    ⟨by rw [EuclideanGeometry.mem_sphere, dist_comm]; exact hBC₂, hC₂_mem,
      dist_add_dist_eq_iff.mp ?_⟩⟩
  · have hC₁S : dist C₁ S₁.center = R₁ := EuclideanGeometry.mem_sphere.mp hC₁_mem
    linarith
  · have hC₂S : dist C₂ S₂.center = R₂ := EuclideanGeometry.mem_sphere.mp hC₂_mem
    rw [dist_comm S₂.center B, dist_comm S₂.center C₂]
    linarith

/-- **Wavefront envelope tangency for opposite-side circle-circle metric bisectors
(`arXiv:2206.09499`, Section 2, line 176, Figure 4(b))**: for `B` on the metric bisector of
`S₁ := Sphere.mk (V + R₁ • rot90 u) R₁` and `S₂ := Sphere.mk (V - R₂ • rot90 u) R₂` inside
`oppSideCircleHornRegion V u R₁ R₂` with `0 < R₁, 0 < R₂`, the circular wavefront `Sphere.mk B r`
of radius `r = Metric.infDist B S₁` is externally tangent to both `S₁` and `S₂` at
`sphereRadialProj S₁.center R₁ B` and `sphereRadialProj S₂.center R₂ B`. -/
theorem wavefront_circle_isExtTangent_oppSide_of_metricBisector
    {V u B : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hB : B ∈ metricBisectorInRegion
      (Sphere.mk (V + R₁ • rot90 u) R₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (Sphere.mk (V - R₂ • rot90 u) R₂ : Set (EuclideanSpace ℝ (Fin 2)))
      (oppSideCircleHornRegion V u R₁ R₂)) :
    let S₁ := Sphere.mk (V + R₁ • rot90 u) R₁
    let S₂ := Sphere.mk (V - R₂ • rot90 u) R₂
    let r := Metric.infDist B (S₁ : Set (EuclideanSpace ℝ (Fin 2)))
    (Sphere.mk B r).IsExtTangentAt S₁ (sphereRadialProj S₁.center R₁ B) ∧
    (Sphere.mk B r).IsExtTangentAt S₂ (sphereRadialProj S₂.center R₂ B) := by
  intro S₁ S₂ r
  rcases mem_metricBisectorInRegion_iff.mp hB with ⟨hreg, heq⟩
  rcases mem_oppSideCircleHornRegion_iff.mp hreg with ⟨h1, h2⟩
  set C₁ := sphereRadialProj S₁.center R₁ B
  set C₂ := sphereRadialProj S₂.center R₂ B
  have hB_ne₁ : B ≠ S₁.center := fun h ↦ by rw [h, dist_self] at h1; linarith
  have hB_ne₂ : B ≠ S₂.center := fun h ↦ by rw [h, dist_self] at h2; linarith
  have hC₁_mem : C₁ ∈ S₁ := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_sphereRadialProj_center hR₁.le hB_ne₁
  have hC₂_mem : C₂ ∈ S₂ := by
    rw [EuclideanGeometry.mem_sphere]
    exact dist_sphereRadialProj_center hR₂.le hB_ne₂
  have hr_eq₁ : r = dist B S₁.center - R₁ := by
    have hinf := infDist_sphere_eq_abs_dist_sub_radius S₁ hR₁.le B
    rwa [abs_of_nonneg (sub_nonneg.mpr h1)] at hinf
  have hr_eq₂ : r = dist B S₂.center - R₂ := by
    have hinf := infDist_sphere_eq_abs_dist_sub_radius S₂ hR₂.le B
    rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hinf
    exact heq.trans hinf
  have hBC₁ : dist B C₁ = r := by rw [dist_sphereRadialProj_of_le h1 hB_ne₁, hr_eq₁]
  have hBC₂ : dist B C₂ = r := by rw [dist_sphereRadialProj_of_le h2 hB_ne₂, hr_eq₂]
  refine ⟨⟨by rw [EuclideanGeometry.mem_sphere, dist_comm]; exact hBC₁, hC₁_mem,
      dist_add_dist_eq_iff.mp ?_⟩,
    ⟨by rw [EuclideanGeometry.mem_sphere, dist_comm]; exact hBC₂, hC₂_mem,
      dist_add_dist_eq_iff.mp ?_⟩⟩
  · have hC₁S : dist C₁ S₁.center = R₁ := EuclideanGeometry.mem_sphere.mp hC₁_mem
    linarith
  · have hC₂S : dist C₂ S₂.center = R₂ := EuclideanGeometry.mem_sphere.mp hC₂_mem
    linarith

/-- For `‖u‖ = 1`, `0 < R`, and `|x| ≤ R`, the vertical line at horizontal offset `x` meets
`affineLine V u` at `V + x • u` and the lower semicircle of `Sphere.mk (V + R • rot90 u) R` at
`V + x • u + (R - Real.sqrt (R ^ 2 - x ^ 2)) • rot90 u`. -/
theorem verticalMidpoint_endpoints_mem
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    V + x • u ∈ affineLine V u ∧
      V + x • u + (R - Real.sqrt (R ^ 2 - x ^ 2)) • rot90 u ∈
        Sphere.mk (V + R • rot90 u) R := by
  refine ⟨mem_affineLine_iff_exists_smul.mpr ⟨x, rfl⟩, ?_⟩
  rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
  have hx_sq : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq₀ (abs_nonneg x) hR.le |>.mpr hx
  have hsub : V + x • u + (R - Real.sqrt (R ^ 2 - x ^ 2)) • rot90 u - (V + R • rot90 u) =
      x • u + (-Real.sqrt (R ^ 2 - x ^ 2)) • rot90 u := by module
  rcases inner_add_smul_u_rot90 hu x (-Real.sqrt (R ^ 2 - x ^ 2)) with ⟨h1, h2⟩
  have hnorm_sq : ‖x • u + (-Real.sqrt (R ^ 2 - x ^ 2)) • rot90 u‖ ^ 2 = R ^ 2 := by
    rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu, h1, h2, neg_sq,
      Real.sq_sqrt (sub_nonneg.mpr hx_sq)]
    ring
  rw [hsub]
  exact (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hnorm_sq

/-- **Inequivalence of vertical chord midpoints and metric bisectors (`arXiv:2206.09499`,
Section 2, Figure 4(a))**: for `‖u‖ = 1`, `0 < R`, and `0 < |x| ≤ R`, the midpoint
`V + x • u + ((R - Real.sqrt (R ^ 2 - x ^ 2)) / 2) • rot90 u` of the vertical segment joining
`affineLine V u` to the lower semicircle of `Sphere.mk (V + R • rot90 u) R` does not lie on the
parabolic metric bisector `parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u)`. -/
theorem verticalBisector_not_mem_parabolaLocus
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R x : ℝ}
    (hR : 0 < R) (hx0 : 0 < |x|) (hx : |x| ≤ R) :
    V + x • u + ((R - Real.sqrt (R ^ 2 - x ^ 2)) / 2) • rot90 u ∉
      parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) := by
  intro hmem
  rw [mem_parabolaLocus_iff_coord hu hR] at hmem
  set P := V + x • u + ((R - Real.sqrt (R ^ 2 - x ^ 2)) / 2) • rot90 u
  have hsub : P - V = x • u + ((R - Real.sqrt (R ^ 2 - x ^ 2)) / 2) • rot90 u := by
    simp only [P]; abel
  rcases inner_add_smul_u_rot90 hu x ((R - Real.sqrt (R ^ 2 - x ^ 2)) / 2) with ⟨hx_in, hy_in⟩
  rw [hsub, hx_in, hy_in] at hmem
  have hx_sq : x ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq₀ (abs_nonneg x) hR.le |>.mpr hx
  have hsqrt_sq : Real.sqrt (R ^ 2 - x ^ 2) ^ 2 = R ^ 2 - x ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hx_sq)
  have hcleared : 4 * R * ((R - Real.sqrt (R ^ 2 - x ^ 2)) / 2) = x ^ 2 := by
    have := congrArg (fun t ↦ 4 * R * t) hmem
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hlin : 2 * R * Real.sqrt (R ^ 2 - x ^ 2) = 2 * R ^ 2 - x ^ 2 := by linarith
  have hpoly : 4 * R ^ 2 * (R ^ 2 - x ^ 2) = (2 * R ^ 2 - x ^ 2) ^ 2 := by
    calc
      4 * R ^ 2 * (R ^ 2 - x ^ 2) = (2 * R * Real.sqrt (R ^ 2 - x ^ 2)) ^ 2 := by
        rw [mul_pow, hsqrt_sq]; ring
      _ = (2 * R ^ 2 - x ^ 2) ^ 2 := by rw [hlin]
  have hx_eq : x = 0 := sq_eq_zero_iff.mp (by nlinarith)
  rw [hx_eq, abs_zero] at hx0
  exact lt_irrefl 0 hx0

private theorem add_smul_planarRot_sub_inner
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (r φ : ℝ) :
    ⟪(V + r • planarRot φ u) - V, u⟫_ℝ = r * Real.cos φ ∧
      ⟪(V + r • planarRot φ u) - V, rot90 u⟫_ℝ = r * Real.sin φ := by
  have hsub : (V + r • planarRot φ u) - V =
      (r * Real.cos φ) • u + (r * Real.sin φ) • rot90 u := by
    rw [add_sub_cancel_left, planarRot_apply, smul_add, smul_smul, smul_smul]
  rw [hsub]
  exact inner_add_smul_u_rot90 hu (r * Real.cos φ) (r * Real.sin φ)

/-- **Circular-arc endpoints and midpoint (`arXiv:2206.09499`, Section 2, line 165,
Figure 4(a))**: for `‖u‖ = 1`, `0 < R`, and `0 < θ < Real.pi / 2`, letting
`r = 2 * R * Real.sin θ`, the circle of radius `r` centered at `V` meets `affineLine V u` at
`V + r • u`, meets `Sphere.mk (V + R • rot90 u) R` at `V + r • planarRot θ u`, and has arc
midpoint `V + r • planarRot (θ / 2) u` at distance `r` from `V`. -/
theorem circularArcMidpoint_endpoints_mem
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R θ : ℝ}
    (hR : 0 < R) (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    let r := 2 * R * Real.sin θ
    (V + r • u ∈ affineLine V u ∧ dist (V + r • u) V = r) ∧
    (V + r • planarRot θ u ∈ Sphere.mk (V + R • rot90 u) R ∧
      dist (V + r • planarRot θ u) V = r) ∧
    dist (V + r • planarRot (θ / 2) u) V = r := by
  intro r
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  refine ⟨⟨mem_affineLine_iff_exists_smul.mpr ⟨r, rfl⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hu, mul_one]
  · rw [EuclideanGeometry.mem_sphere]
    have hsq : dist (V + r • planarRot θ u) (V + R • rot90 u) ^ 2 = R ^ 2 := by
      rw [dist_add_smul_rot90_sq hu R]
      rcases add_smul_planarRot_sub_inner hu r θ with ⟨hx, hy⟩
      rw [hx, hy]
      have hpyth := Real.sin_sq_add_cos_sq θ
      calc
        (r * Real.cos θ) ^ 2 + (r * Real.sin θ - R) ^ 2
          = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - 2 * R * r * Real.sin θ + R ^ 2 := by
              ring
        _ = r ^ 2 * 1 - 2 * R * r * Real.sin θ + R ^ 2 := by rw [hpyth]
        _ = R ^ 2 := by simp only [r]; ring
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
  · rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      LinearIsometryEquiv.norm_map, hu, mul_one]
  · rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      LinearIsometryEquiv.norm_map, hu, mul_one]

/-- **Inequivalence of circular-arc bisectors and metric bisectors (`arXiv:2206.09499`, Section 2,
line 165, Figure 4(a))**: for `‖u‖ = 1`, `0 < R`, and `0 < θ < Real.pi / 2`, letting
`r = 2 * R * Real.sin θ`, the circular-arc midpoint `V + r • planarRot (θ / 2) u` does not lie
on `parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u)`. -/
theorem circularArcBisector_not_mem_parabolaLocus
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R θ : ℝ}
    (hR : 0 < R) (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    let r := 2 * R * Real.sin θ
    V + r • planarRot (θ / 2) u ∉
      parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) := by
  intro r hmem
  rw [mem_parabolaLocus_iff_coord hu hR] at hmem
  rcases add_smul_planarRot_sub_inner hu r (θ / 2) with ⟨hx, hy⟩
  rw [hx, hy] at hmem
  have hpi := Real.pi_pos
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_half_lt : Real.cos (θ / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hr_eq : r = 4 * R * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h2 : θ = 2 * (θ / 2) := by ring
    calc
      r = 2 * R * Real.sin (2 * (θ / 2)) := by simp only [r, ← h2]
      _ = 2 * R * (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by rw [Real.sin_two_mul]
      _ = 4 * R * Real.sin (θ / 2) * Real.cos (θ / 2) := by ring
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  set y : ℝ := r * Real.sin (θ / 2)
  have hy_pos : 0 < y := mul_pos hr_pos hsin_half_pos
  have hdiv : (r * Real.cos (θ / 2)) ^ 2 / (4 * R) = y * Real.cos (θ / 2) ^ 3 := by
    have hpoly : (r * Real.cos (θ / 2)) ^ 2 = (4 * R) * (y * Real.cos (θ / 2) ^ 3) := by
      calc
        (r * Real.cos (θ / 2)) ^ 2
          = (4 * R * Real.sin (θ / 2) * Real.cos (θ / 2) * Real.cos (θ / 2)) ^ 2 := by
              rw [hr_eq]
        _ = (4 * R) * ((4 * R * Real.sin (θ / 2) * Real.cos (θ / 2)) *
              Real.sin (θ / 2) * Real.cos (θ / 2) ^ 3) := by ring
        _ = (4 * R) * (y * Real.cos (θ / 2) ^ 3) := by rw [← hr_eq]
    rw [hpoly, mul_div_cancel_left₀ _ (by positivity)]
  have hlt : y * Real.cos (θ / 2) ^ 3 < y := by
    have hcube : Real.cos (θ / 2) ^ 3 < 1 :=
      pow_lt_one₀ hcos_half_pos.le hcos_half_lt (by norm_num)
    nlinarith
  linarith

end WavefrontAndVerticalBisector

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private theorem dist_eq_of_sq_fin2 {P C : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (hsq : (P 0 - C 0) ^ 2 + (P 1 - C 1) ^ 2 = r ^ 2) :
    dist P C = r := by
  rw [dist_eq_norm]
  have hn : ‖P - C‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [PiLp.sub_apply] using hsq
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hn

/-- **Non-degenerate concrete witness theorem (`arXiv:2206.09499`, Section 2)**: explicit planar
instances (`V = 0`, `u = WithLp.toLp 2 ![1, 0]`, `R = 1`, `R₁ = 1`, `R₂ = 2`) with non-vertex
points (`B₁ = WithLp.toLp 2 ![2, 1]`, `O = WithLp.toLp 2 ![4 / 3, 2]`,
`B₂ = WithLp.toLp 2 ![4, 1]`) and concrete Pappus circle `Sphere.mk O (2 / 3)` (`0 < 2 / 3`)
witnessing non-vacuity of Theorem 1, Theorem 2 (same-side and opposite-side), and the Pappus
chain theorem. -/
theorem metricBisection_nonvacuous_witness :
    let V : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let R : ℝ := 1
    let R₁ : ℝ := 1
    let R₂ : ℝ := 2
    let B₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 3, 2]
    let r : ℝ := 2 / 3
    let B₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    let L : Set (EuclideanSpace ℝ (Fin 2)) := affineLine V u
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Sphere.mk (V + R • rot90 u) R
    let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := Sphere.mk (V + R₁ • rot90 u) R₁
    let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := Sphere.mk (V + R₂ • rot90 u) R₂
    let S₂' : Set (EuclideanSpace ℝ (Fin 2)) := Sphere.mk (V - R₂ • rot90 u) R₂
    ‖u‖ = 1 ∧ 0 < R ∧ 0 < R₁ ∧ R₁ < R₂ ∧ 0 < r ∧
    (B₁ ≠ V ∧ V ∈ metricBisectorInRegion L S (lineCircleHornRegion V u R) ∧
      B₁ ∈ metricBisectorInRegion L S (lineCircleHornRegion V u R) ∧
      dist V (V + R • rot90 u) = R) ∧
    (O ≠ V ∧ V ∈ metricBisectorInRegion S₁ S₂ (sameSideCircleHornRegion V u R₁ R₂) ∧
      O ∈ metricBisectorInRegion S₁ S₂ (sameSideCircleHornRegion V u R₁ R₂)) ∧
    (B₂ ≠ V ∧ V ∈ metricBisectorInRegion S₁ S₂' (oppSideCircleHornRegion V u R₁ R₂) ∧
      B₂ ∈ metricBisectorInRegion S₁ S₂' (oppSideCircleHornRegion V u R₁ R₂)) ∧
    ((Sphere.mk O r).IsExtTangent (Sphere.mk (V + R₁ • rot90 u) R₁) ∧
      (Sphere.mk O r).IsIntTangent (Sphere.mk (V + R₂ • rot90 u) R₂) ∧
      O ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂)) := by
  intro V u R R₁ R₂ B₁ O r B₂ L S S₁ S₂ S₂'
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
    nlinarith [norm_nonneg u]
  have hrot : rot90 u = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [u]
  have hR_pos : 0 < R := by norm_num [R]
  have hR₁_pos : 0 < R₁ := by norm_num [R₁]
  have hR₂_pos : 0 < R₂ := by norm_num [R₂]
  have hR₁₂ : R₁ < R₂ := by norm_num [R₁, R₂]
  have hr_pos : 0 < r := by norm_num [r]
  have hB₁_ne : B₁ ≠ V := fun h ↦ by have h0 := congrArg (· 0) h; norm_num [B₁, V] at h0
  have hB₁_eq : B₁ = parabolaBisectorCurve V u R 2 := by
    rw [parabolaBisectorCurve_def, hrot]; ext i; fin_cases i <;> norm_num [V, u, R, B₁]
  have hO_ne : O ≠ V := fun h ↦ by have h0 := congrArg (· 0) h; norm_num [O, V] at h0
  let P₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 8 / 5]
  have hext : (Sphere.mk O r).IsExtTangent (Sphere.mk (V + R₁ • rot90 u) R₁) := by
    refine ⟨P₁, dist_eq_of_sq_fin2 hr_pos.le (by norm_num [P₁, O, r]), ?_, ?_⟩
    · rw [EuclideanGeometry.mem_sphere, hrot]
      exact dist_eq_of_sq_fin2 hR₁_pos.le (by norm_num [P₁, V, R₁])
    · have hP₁_eq : P₁ = AffineMap.lineMap (Sphere.mk O r).center
          (Sphere.mk (V + R₁ • rot90 u) R₁).center ((2 : ℝ) / 5) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hrot]
        ext i; fin_cases i <;> norm_num [P₁, O, V, R₁]
      rw [hP₁_eq, wbtw_lineMap_iff]; right; norm_num
  let P₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hint : (Sphere.mk O r).IsIntTangent (Sphere.mk (V + R₂ • rot90 u) R₂) := by
    refine ⟨P₂, dist_eq_of_sq_fin2 hr_pos.le (by norm_num [P₂, O, r]), ?_, ?_⟩
    · rw [EuclideanGeometry.mem_sphere, hrot]
      exact dist_eq_of_sq_fin2 hR₂_pos.le (by norm_num [P₂, V, R₂])
    · have hO_eq : (Sphere.mk O r).center = AffineMap.lineMap
          (Sphere.mk (V + R₂ • rot90 u) R₂).center P₂ ((2 : ℝ) / 3) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hrot]
        ext i; fin_cases i <;> norm_num [P₂, O, V, R₂]
      rw [hO_eq, wbtw_lineMap_iff]; right; norm_num
  have hO_ell : O ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) :=
    pappusChain_center_mem_focalEllipseLocus_of_isTangent hu hR₁_pos hR₁₂ hr_pos hext hint
  have hB₂_ne : B₂ ≠ V := fun h ↦ by have h0 := congrArg (· 0) h; norm_num [B₂, V] at h0
  have hB₂_hyp : B₂ ∈ hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) := by
    rw [mem_hyperbolaBranchLocus_iff, hrot]
    have hd1 : dist B₂ (V + R₁ • WithLp.toLp 2 ![0, 1]) = 4 :=
      dist_eq_of_sq_fin2 (by norm_num) (by norm_num [B₂, V, R₁])
    have hd2 : dist B₂ (V - R₂ • WithLp.toLp 2 ![0, 1]) = 5 :=
      dist_eq_of_sq_fin2 (by norm_num) (by norm_num [B₂, V, R₂])
    rw [hd1, hd2]; norm_num [R₁, R₂]
  refine ⟨hu, hR_pos, hR₁_pos, hR₁₂, hr_pos, ⟨hB₁_ne, ?_, ?_, ?_⟩, ⟨hO_ne, ?_, ?_⟩,
    ⟨hB₂_ne, ?_, ?_⟩, ⟨hext, hint, hO_ell⟩⟩
  · dsimp only [L, S]; rw [theorem1_line_circle_metricBisector hu hR_pos]
    exact self_mem_parabolaLocus hu hR_pos
  · dsimp only [L, S]; rw [theorem1_line_circle_metricBisector hu hR_pos, hB₁_eq]
    exact parabolaBisectorCurve_mem_parabolaLocus hu hR_pos 2
  · exact (theorem1_parabola_geometry hu hR_pos).2.1
  · dsimp only [S₁, S₂]; rw [theorem2_circle_circle_sameSide_metricBisector hu hR₁_pos hR₁₂]
    exact self_mem_focalEllipseLocus hu hR₁_pos.le hR₂_pos.le
  · dsimp only [S₁, S₂]; rw [theorem2_circle_circle_sameSide_metricBisector hu hR₁_pos hR₁₂]
    exact hO_ell
  · dsimp only [S₁, S₂']; rw [theorem2_circle_circle_oppSide_metricBisector hu hR₁_pos hR₂_pos]
    exact self_mem_hyperbolaBranchLocus hu hR₁_pos.le hR₂_pos.le
  · dsimp only [S₁, S₂']; rw [theorem2_circle_circle_oppSide_metricBisector hu hR₁_pos hR₂_pos]
    exact hB₂_hyp

end NonVacuityWitnesses

end Papers.arxiv_2206_09499
