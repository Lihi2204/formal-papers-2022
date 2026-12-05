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
# Metric Bisection of Circle-Circle Horn Angles

This module formalizes Theorem 2 of Sergiy Koshkin's *Bisecting horn angles*
(`arXiv:2206.09499`, Section 2) on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms:

- **Same-side circles**: `sameSideCircleHornRegion`,
  `focalEllipseLocus_subset_sameSideCircleHornRegion`,
  `theorem2_circle_circle_sameSide_metricBisector`, and `theorem2_sameSide_majorAxis_vertex`
  (focal ellipse for two circles on the same side of their common tangent).
- **Opposite-side circles**: `oppSideCircleHornRegion`,
  `hyperbolaBranchLocus_subset_oppSideCircleHornRegion`,
  `theorem2_circle_circle_oppSide_metricBisector`, `theorem2_oppSide_transverseAxis_vertex`,
  `mem_hyperbolaBranchLocus_iff_coord`, and `mem_hyperbolaBranchLocus_eq_radius_iff_coord`
  (hyperbola branch or common tangent for two circles on opposite sides).

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 2,
  Theorem 2 (, Figures 2(b), 3(a), line 151).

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

/-! ### Circle-Circle Horn Angles and Theorem 2 -/

section CircleCircleBisector

/-- The horn-angle crescent between two circles on the same side of `affineLine V u` tangent at
`V` with radii `R₁ < R₂`, consisting of points exterior to (or on) the inner circle of radius
`R₁` and interior to (or on) the outer circle of radius `R₂`. -/
def sameSideCircleHornRegion (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {B | R₁ ≤ dist B (V + R₁ • rot90 u) ∧ dist B (V + R₂ • rot90 u) ≤ R₂}

/-- Definitional unfolding of `sameSideCircleHornRegion`. -/
theorem sameSideCircleHornRegion_def (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    sameSideCircleHornRegion V u R₁ R₂ =
      {B | R₁ ≤ dist B (V + R₁ • rot90 u) ∧ dist B (V + R₂ • rot90 u) ≤ R₂} := by
  rfl

/-- Membership characterization of `sameSideCircleHornRegion`. -/
@[simp, grind =]
theorem mem_sameSideCircleHornRegion_iff {V u B : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ} :
    B ∈ sameSideCircleHornRegion V u R₁ R₂ ↔
      R₁ ≤ dist B (V + R₁ • rot90 u) ∧ dist B (V + R₂ • rot90 u) ≤ R₂ := by
  rfl

/-- The common tangency vertex `V` belongs to `focalEllipseLocus (V + R₁ • rot90 u)
(V + R₂ • rot90 u) (R₁ + R₂)` whenever `‖u‖ = 1` and `0 ≤ R₁, 0 ≤ R₂`. -/
theorem self_mem_focalEllipseLocus
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    V ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  rw [mem_focalEllipseLocus_iff, dist_self_add_right, dist_self_add_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hR₁, abs_of_nonneg hR₂, hn, mul_one, mul_one]

/-- Every point on `focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂)` lies in
`sameSideCircleHornRegion V u R₁ R₂` when `‖u‖ = 1` and `R₁ < R₂`. -/
theorem focalEllipseLocus_subset_sameSideCircleHornRegion
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁₂ : R₁ < R₂) :
    focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) ⊆
      sameSideCircleHornRegion V u R₁ R₂ := by
  intro B hB
  rw [mem_focalEllipseLocus_iff] at hB
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hcenters : dist (V + R₁ • rot90 u) (V + R₂ • rot90 u) = R₂ - R₁ := by
    rw [dist_eq_norm,
      show (V + R₁ • rot90 u) - (V + R₂ • rot90 u) = (R₁ - R₂) • rot90 u by module,
      norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hR₁₂), hn, mul_one, neg_sub]
  have htri := dist_triangle B (V + R₁ • rot90 u) (V + R₂ • rot90 u)
  rw [hcenters] at htri
  exact mem_sameSideCircleHornRegion_iff.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 2, same-side case (`arXiv:2206.09499`, )**: for two circles on
the same side of their common tangent `affineLine V u` with radii `0 < R₁ < R₂`, the metric
bisector inside `sameSideCircleHornRegion V u R₁ R₂` is the ellipse passing through `V` with
foci at the centers `V + R₁ • rot90 u` and `V + R₂ • rot90 u` and major axis `R₁ + R₂`. -/
theorem theorem2_circle_circle_sameSide_metricBisector
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    metricBisectorInRegion
        (Sphere.mk (V + R₁ • rot90 u) R₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (Sphere.mk (V + R₂ • rot90 u) R₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (sameSideCircleHornRegion V u R₁ R₂) =
      focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  apply Set.Subset.antisymm
  · intro B hB
    rcases mem_metricBisectorInRegion_iff.mp hB with ⟨hreg, heq⟩
    rcases mem_sameSideCircleHornRegion_iff.mp hreg with ⟨h1, h2⟩
    rw [infDist_sphere_eq_abs_dist_sub_radius _ hR₁.le,
      infDist_sphere_eq_abs_dist_sub_radius _ hR₂.le,
      abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)] at heq
    exact mem_focalEllipseLocus_iff.mpr (by linarith)
  · intro B hB
    have hreg := focalEllipseLocus_subset_sameSideCircleHornRegion hu hR₁₂ hB
    rcases mem_sameSideCircleHornRegion_iff.mp hreg with ⟨h1, h2⟩
    rw [mem_focalEllipseLocus_iff] at hB
    refine mem_metricBisectorInRegion_iff.mpr ⟨hreg, ?_⟩
    rw [infDist_sphere_eq_abs_dist_sub_radius _ hR₁.le,
      infDist_sphere_eq_abs_dist_sub_radius _ hR₂.le,
      abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2)]
    linarith

/-- For two same-side circles tangent at `V` along unit direction `u` with radii `0 < R₁ < R₂`,
the antipodal major-axis vertex `E = V + (R₁ + R₂) • rot90 u` lies on the focal ellipse
`focalEllipseLocus O₁ O₂ (R₁ + R₂)` and satisfies the major-axis distance identities
`dist E O₁ + dist E O₂ = dist E O₁ + dist V O₁ = dist V E = R₁ + R₂`. -/
theorem theorem2_sameSide_majorAxis_vertex
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    let O₁ := V + R₁ • rot90 u
    let O₂ := V + R₂ • rot90 u
    let E := V + (R₁ + R₂) • rot90 u
    E ∈ focalEllipseLocus O₁ O₂ (R₁ + R₂) ∧
      dist V E = R₁ + R₂ ∧
      dist E O₁ + dist E O₂ = dist E O₁ + dist V O₁ ∧
      dist E O₁ + dist V O₁ = dist V E := by
  intro O₁ O₂ E
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hEO₁ : dist E O₁ = R₂ := by
    rw [dist_eq_norm,
      show E - O₁ = R₂ • rot90 u by simp only [E, O₁]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR₂, hn, mul_one]
  have hEO₂ : dist E O₂ = R₁ := by
    rw [dist_eq_norm,
      show E - O₂ = R₁ • rot90 u by simp only [E, O₂]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos hR₁, hn, mul_one]
  have hVO₁ : dist V O₁ = R₁ := by
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR₁, hn, mul_one]
  have hVE : dist V E = R₁ + R₂ := by
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hn, mul_one]
  refine ⟨?_, hVE, ?_, ?_⟩
  · rw [mem_focalEllipseLocus_iff, hEO₁, hEO₂, add_comm]
  · rw [hEO₁, hEO₂, hVO₁]
  · rw [hEO₁, hVO₁, hVE, add_comm]

/-- The horn-angle region between two externally tangent circles on opposite sides of
`affineLine V u` with radii `R₁` and `R₂`, consisting of points exterior to (or on) both
circles. -/
def oppSideCircleHornRegion (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {B | R₁ ≤ dist B (V + R₁ • rot90 u) ∧ R₂ ≤ dist B (V - R₂ • rot90 u)}

/-- Definitional unfolding of `oppSideCircleHornRegion`. -/
theorem oppSideCircleHornRegion_def (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ : ℝ) :
    oppSideCircleHornRegion V u R₁ R₂ =
      {B | R₁ ≤ dist B (V + R₁ • rot90 u) ∧ R₂ ≤ dist B (V - R₂ • rot90 u)} := by
  rfl

/-- Membership characterization of `oppSideCircleHornRegion`. -/
@[simp, grind =]
theorem mem_oppSideCircleHornRegion_iff {V u B : EuclideanSpace ℝ (Fin 2)} {R₁ R₂ : ℝ} :
    B ∈ oppSideCircleHornRegion V u R₁ R₂ ↔
      R₁ ≤ dist B (V + R₁ • rot90 u) ∧ R₂ ≤ dist B (V - R₂ • rot90 u) := by
  rfl

/-- The common tangency vertex `V` belongs to `hyperbolaBranchLocus (V + R₁ • rot90 u)
(V - R₂ • rot90 u) (R₁ - R₂)` whenever `‖u‖ = 1` and `0 ≤ R₁, 0 ≤ R₂`. -/
theorem self_mem_hyperbolaBranchLocus
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    V ∈ hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  rw [mem_hyperbolaBranchLocus_iff, dist_self_add_right, dist_self_sub_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hR₁, abs_of_nonneg hR₂, hn, mul_one, mul_one]

/-- Every point on `hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂)` lies in
`oppSideCircleHornRegion V u R₁ R₂` when `‖u‖ = 1` and `0 < R₁, 0 < R₂`. -/
theorem hyperbolaBranchLocus_subset_oppSideCircleHornRegion
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) ⊆
      oppSideCircleHornRegion V u R₁ R₂ := by
  intro B hB
  rw [mem_hyperbolaBranchLocus_iff] at hB
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hcenters : dist (V + R₁ • rot90 u) (V - R₂ • rot90 u) = R₁ + R₂ := by
    rw [dist_eq_norm,
      show (V + R₁ • rot90 u) - (V - R₂ • rot90 u) = (R₁ + R₂) • rot90 u by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hn, mul_one]
  have htri := dist_triangle (V + R₁ • rot90 u) B (V - R₂ • rot90 u)
  rw [hcenters, dist_comm (V + R₁ • rot90 u) B] at htri
  exact mem_oppSideCircleHornRegion_iff.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 2, opposite-side case (`arXiv:2206.09499`, )**: for two circles on
opposite sides of their common tangent `affineLine V u` with radii `0 < R₁` and `0 < R₂`, the
metric bisector inside `oppSideCircleHornRegion V u R₁ R₂` is the branch of the hyperbola
passing through `V` with foci `V + R₁ • rot90 u` and `V - R₂ • rot90 u` and signed distance
difference `R₁ - R₂` (degenerating to the common tangent line when `R₁ = R₂`). -/
theorem theorem2_circle_circle_oppSide_metricBisector
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    metricBisectorInRegion
        (Sphere.mk (V + R₁ • rot90 u) R₁ : Set (EuclideanSpace ℝ (Fin 2)))
        (Sphere.mk (V - R₂ • rot90 u) R₂ : Set (EuclideanSpace ℝ (Fin 2)))
        (oppSideCircleHornRegion V u R₁ R₂) =
      hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) := by
  apply Set.Subset.antisymm
  · intro B hB
    rcases mem_metricBisectorInRegion_iff.mp hB with ⟨hreg, heq⟩
    rcases mem_oppSideCircleHornRegion_iff.mp hreg with ⟨h1, h2⟩
    rw [infDist_sphere_eq_abs_dist_sub_radius _ hR₁.le,
      infDist_sphere_eq_abs_dist_sub_radius _ hR₂.le,
      abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)] at heq
    exact mem_hyperbolaBranchLocus_iff.mpr (by linarith)
  · intro B hB
    have hreg := hyperbolaBranchLocus_subset_oppSideCircleHornRegion hu hR₁ hR₂ hB
    rcases mem_oppSideCircleHornRegion_iff.mp hreg with ⟨h1, h2⟩
    rw [mem_hyperbolaBranchLocus_iff] at hB
    refine mem_metricBisectorInRegion_iff.mpr ⟨hreg, ?_⟩
    rw [infDist_sphere_eq_abs_dist_sub_radius _ hR₁.le,
      infDist_sphere_eq_abs_dist_sub_radius _ hR₂.le,
      abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith

/-- For two opposite-side circles tangent at `V` along unit direction `u` with radii `0 ≤ R₁`
and `0 ≤ R₂`, the opposite transverse-axis vertex `E = V + (R₁ - R₂) • rot90 u` satisfies
`dist E O₂ - dist E O₁ = R₁ - R₂` and `dist V E = |R₁ - R₂|`. -/
theorem theorem2_oppSide_transverseAxis_vertex
    {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    let E := V + (R₁ - R₂) • rot90 u
    let O₁ := V + R₁ • rot90 u
    let O₂ := V - R₂ • rot90 u
    dist E O₂ - dist E O₁ = R₁ - R₂ ∧ dist V E = |R₁ - R₂| := by
  intro E O₁ O₂
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hEO₂ : dist E O₂ = R₁ := by
    rw [dist_eq_norm,
      show E - O₂ = R₁ • rot90 u by simp only [E, O₂]; module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hR₁, hn, mul_one]
  have hEO₁ : dist E O₁ = R₂ := by
    rw [dist_eq_norm,
      show E - O₁ = (-R₂) • rot90 u by simp only [E, O₁]; module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hR₂, hn, mul_one]
  have hVE : dist V E = |R₁ - R₂| := by
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, hn, mul_one]
  exact ⟨by rw [hEO₂, hEO₁], hVE⟩

/-- Cartesian equation of `hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂)`
in the orthonormal frame `(u, rot90 u)` centered at `V` for unequal radii `R₁ ≠ R₂` (`0 < R₁`,
`0 < R₂`): `B` lies on the branch through `V` if and only if it satisfies the hyperbola equation
`(y - (R₁ - R₂) / 2) ^ 2 / ((R₁ - R₂) / 2) ^ 2 - x ^ 2 / (R₁ * R₂) = 1` together with the
branch-selection inequality `(R₁ - R₂) * y ≤ 0`. -/
theorem mem_hyperbolaBranchLocus_iff_coord
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₁₂ : R₁ ≠ R₂) :
    B ∈ hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) ↔
      (⟪B - V, rot90 u⟫_ℝ - (R₁ - R₂) / 2) ^ 2 / ((R₁ - R₂) / 2) ^ 2 -
        ⟪B - V, u⟫_ℝ ^ 2 / (R₁ * R₂) = 1 ∧
      (R₁ - R₂) * ⟪B - V, rot90 u⟫_ℝ ≤ 0 := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hd1_sq := dist_add_smul_rot90_sq (B := B) (V := V) hu R₁
  have hd2_sq : dist B (V - R₂ • rot90 u) ^ 2 =
      ⟪B - V, u⟫_ℝ ^ 2 + (⟪B - V, rot90 u⟫_ℝ + R₂) ^ 2 := by
    simpa [neg_smul, sub_eq_add_neg, sub_neg_eq_add] using
      dist_add_smul_rot90_sq (B := B) (V := V) hu (-R₂)
  have hd_sum_ge : R₁ + R₂ ≤ dist B (V + R₁ • rot90 u) + dist B (V - R₂ • rot90 u) := by
    have hcenters : dist (V + R₁ • rot90 u) (V - R₂ • rot90 u) = R₁ + R₂ := by
      rw [dist_eq_norm,
        show (V + R₁ • rot90 u) - (V - R₂ • rot90 u) = (R₁ + R₂) • rot90 u by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hn, mul_one]
    have htri := dist_triangle (V + R₁ • rot90 u) B (V - R₂ • rot90 u)
    rw [hcenters, dist_comm (V + R₁ • rot90 u) B] at htri
    exact htri
  have hd1_nn : 0 ≤ dist B (V + R₁ • rot90 u) := dist_nonneg
  have hd2_nn : 0 ≤ dist B (V - R₂ • rot90 u) := dist_nonneg
  rw [mem_hyperbolaBranchLocus_iff]
  generalize ⟪B - V, u⟫_ℝ = x at hd1_sq hd2_sq
  generalize ⟪B - V, rot90 u⟫_ℝ = y at hd1_sq hd2_sq
  generalize dist B (V + R₁ • rot90 u) = d₁ at hd1_sq hd1_nn hd_sum_ge
  generalize dist B (V - R₂ • rot90 u) = d₂ at hd2_sq hd2_nn hd_sum_ge
  have hdiff_ne : R₁ - R₂ ≠ 0 := sub_ne_zero.mpr hR₁₂
  have hsum_pos : 0 < R₁ + R₂ := by positivity
  have hprod_pos : 0 < R₁ * R₂ := by positivity
  constructor
  · intro hdiff
    have hsum_val : (R₁ - R₂) * (d₁ + d₂) = -(R₁ + R₂) * (2 * y - (R₁ - R₂)) := by
      calc
        (R₁ - R₂) * (d₁ + d₂) = (d₁ + d₂) * (d₁ - d₂) := by rw [hdiff]; ring
        _ = d₁ ^ 2 - d₂ ^ 2 := by ring
        _ = (x ^ 2 + (y - R₁) ^ 2) - (x ^ 2 + (y + R₂) ^ 2) := by rw [hd1_sq, hd2_sq]
        _ = -(R₁ + R₂) * (2 * y - (R₁ - R₂)) := by ring
    have hbranch : (R₁ - R₂) * y ≤ 0 := by
      rcases lt_or_gt_of_ne hR₁₂ with hlt | hgt
      · have h1 : (R₁ - R₂) * (d₁ + d₂) ≤ (R₁ - R₂) * (R₁ + R₂) :=
          mul_le_mul_of_nonpos_left hd_sum_ge (sub_nonpos.mpr hlt.le)
        have hy_nn : 0 ≤ y := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hy_nn
      · have h1 : (R₁ - R₂) * (R₁ + R₂) ≤ (R₁ - R₂) * (d₁ + d₂) :=
          mul_le_mul_of_nonneg_left hd_sum_ge (sub_nonneg.mpr hgt.le)
        have hy_np : y ≤ 0 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) hy_np
    have hd1_scaled : 2 * (R₁ - R₂) * d₁ =
        (R₁ - R₂) ^ 2 - (R₁ + R₂) * (2 * y - (R₁ - R₂)) := by
      have : (R₁ - R₂) * (d₁ - d₂) = (R₁ - R₂) ^ 2 := by rw [hdiff]; ring
      linarith
    have hsq1 : (2 * (R₁ - R₂) * d₁) ^ 2 =
        ((R₁ - R₂) ^ 2 - (R₁ + R₂) * (2 * y - (R₁ - R₂))) ^ 2 := by rw [hd1_scaled]
    have hpoly : 4 * R₁ * R₂ * (2 * y - (R₁ - R₂)) ^ 2 - 4 * (R₁ - R₂) ^ 2 * x ^ 2 =
        4 * R₁ * R₂ * (R₁ - R₂) ^ 2 := by
      have h1 : (2 * (R₁ - R₂) * d₁) ^ 2 = 4 * (R₁ - R₂) ^ 2 * (x ^ 2 + (y - R₁) ^ 2) := by
        calc
          (2 * (R₁ - R₂) * d₁) ^ 2 = 4 * (R₁ - R₂) ^ 2 * d₁ ^ 2 := by ring
          _ = 4 * (R₁ - R₂) ^ 2 * (x ^ 2 + (y - R₁) ^ 2) := by rw [hd1_sq]
      rw [h1] at hsq1; linarith
    refine ⟨?_, hbranch⟩
    field_simp [hdiff_ne, hprod_pos.ne']; linarith
  · rintro ⟨hcart, hbranch⟩
    have hpoly : 4 * R₁ * R₂ * (2 * y - (R₁ - R₂)) ^ 2 - 4 * (R₁ - R₂) ^ 2 * x ^ 2 =
        4 * R₁ * R₂ * (R₁ - R₂) ^ 2 := by
      have hcleared := congrArg (fun t ↦ 4 * R₁ * R₂ * (R₁ - R₂) ^ 2 * t) hcart
      have hdiv : 4 * R₁ * R₂ * (R₁ - R₂) ^ 2 *
          ((y - (R₁ - R₂) / 2) ^ 2 / ((R₁ - R₂) / 2) ^ 2 - x ^ 2 / (R₁ * R₂)) =
          4 * R₁ * R₂ * (2 * y - (R₁ - R₂)) ^ 2 - 4 * (R₁ - R₂) ^ 2 * x ^ 2 := by
        field_simp [hdiff_ne, hprod_pos.ne']
      rw [hdiv] at hcleared; linarith
    have hquad1 : (2 * (R₁ - R₂) * d₁) ^ 2 =
        ((R₁ - R₂) ^ 2 - (R₁ + R₂) * (2 * y - (R₁ - R₂))) ^ 2 := by
      calc
        (2 * (R₁ - R₂) * d₁) ^ 2 = 4 * (R₁ - R₂) ^ 2 * (x ^ 2 + (y - R₁) ^ 2) := by
          rw [← hd1_sq]; ring
        _ = (4 * R₁ * R₂ * (2 * y - (R₁ - R₂)) ^ 2 - 4 * R₁ * R₂ * (R₁ - R₂) ^ 2) +
              4 * (R₁ - R₂) ^ 2 * (y - R₁) ^ 2 := by linarith
        _ = ((R₁ - R₂) ^ 2 - (R₁ + R₂) * (2 * y - (R₁ - R₂))) ^ 2 := by ring
    have hquad2 : (2 * (R₁ - R₂) * d₂) ^ 2 =
        ((R₁ - R₂) ^ 2 + (R₁ + R₂) * (2 * y - (R₁ - R₂))) ^ 2 := by
      calc
        (2 * (R₁ - R₂) * d₂) ^ 2 = 4 * (R₁ - R₂) ^ 2 * (x ^ 2 + (y + R₂) ^ 2) := by
          rw [← hd2_sq]; ring
        _ = (4 * R₁ * R₂ * (2 * y - (R₁ - R₂)) ^ 2 - 4 * R₁ * R₂ * (R₁ - R₂) ^ 2) +
              4 * (R₁ - R₂) ^ 2 * (y + R₂) ^ 2 := by linarith
        _ = ((R₁ - R₂) ^ 2 + (R₁ + R₂) * (2 * y - (R₁ - R₂))) ^ 2 := by ring
    have hy_branch : (R₁ < R₂ ∧ 0 ≤ y) ∨ (R₂ < R₁ ∧ y ≤ 0) := by
      rcases lt_or_gt_of_ne hR₁₂ with hlt | hgt
      · left
        refine ⟨hlt, ?_⟩
        by_contra hy_neg; push Not at hy_neg
        have : 0 < (R₁ - R₂) * y := mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hy_neg
        linarith
      · right
        refine ⟨hgt, ?_⟩
        by_contra hy_pos; push Not at hy_pos
        have : 0 < (R₁ - R₂) * y := mul_pos (sub_pos.mpr hgt) hy_pos
        linarith
    have signed_sq_eq : ∀ {a b : ℝ}, a ^ 2 = b ^ 2 →
        (a ≤ 0 ∧ b ≤ 0) ∨ (0 ≤ a ∧ 0 ≤ b) → a = b := by
      intro a b hab hsgn
      rcases hsgn with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact neg_inj.mp ((sq_eq_sq₀ (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)).mp (by
          simp only [neg_sq]; exact hab))
      · exact (sq_eq_sq₀ ha hb).mp hab
    have hd1_scaled : 2 * (R₁ - R₂) * d₁ =
        (R₁ - R₂) ^ 2 - (R₁ + R₂) * (2 * y - (R₁ - R₂)) :=
      signed_sq_eq hquad1 <| hy_branch.imp
        (fun ⟨hlt, hy_nn⟩ ↦ ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hd1_nn, by nlinarith⟩)
        (fun ⟨hgt, hy_np⟩ ↦ ⟨mul_nonneg (by linarith) hd1_nn, by nlinarith⟩)
    have hd2_scaled : 2 * (R₁ - R₂) * d₂ =
        -((R₁ - R₂) ^ 2 + (R₁ + R₂) * (2 * y - (R₁ - R₂))) :=
      signed_sq_eq (by simp only [neg_sq]; exact hquad2) <| hy_branch.imp
        (fun ⟨hlt, hy_nn⟩ ↦ ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) hd2_nn, by nlinarith⟩)
        (fun ⟨hgt, hy_np⟩ ↦ ⟨mul_nonneg (by linarith) hd2_nn, by nlinarith⟩)
    have hdiff_scaled : 2 * (R₁ - R₂) * (d₁ - d₂) = 2 * (R₁ - R₂) * (R₁ - R₂) := by linarith
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hdiff_ne) hdiff_scaled

/-- For equal radii `R₁ = R₂ = R > 0`, `hyperbolaBranchLocus (V + R • rot90 u) (V - R • rot90 u) 0`
reduces to the common tangent line `⟪B - V, rot90 u⟫_ℝ = 0`. -/
theorem mem_hyperbolaBranchLocus_eq_radius_iff_coord
    {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    B ∈ hyperbolaBranchLocus (V + R • rot90 u) (V - R • rot90 u) 0 ↔
      ⟪B - V, rot90 u⟫_ℝ = 0 := by
  have hd1_sq := dist_add_smul_rot90_sq (B := B) (V := V) hu R
  have hd2_sq : dist B (V - R • rot90 u) ^ 2 =
      ⟪B - V, u⟫_ℝ ^ 2 + (⟪B - V, rot90 u⟫_ℝ + R) ^ 2 := by
    simpa [neg_smul, sub_eq_add_neg, sub_neg_eq_add] using
      dist_add_smul_rot90_sq (B := B) (V := V) hu (-R)
  rw [mem_hyperbolaBranchLocus_iff, sub_eq_zero,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, hd1_sq, hd2_sq]
  set y := ⟪B - V, rot90 u⟫_ℝ
  constructor
  · intro h
    have : 4 * R * y = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by positivity)
  · intro hy
    rw [hy]; ring

end CircleCircleBisector

end Papers.arxiv_2206_09499
