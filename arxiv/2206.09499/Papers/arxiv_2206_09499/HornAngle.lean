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

public import PaperLib.Geometry.Euclidean.CircleProjection
public import PaperLib.Geometry.Euclidean.Ellipse
public import PaperLib.Geometry.Euclidean.FocusDirectrixConic
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Geometry.Euclidean.Inversion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Planar Horn Angles, Distance to Lines and Circles, Generalized Circles, and Conic Loci

This module establishes the canonical Euclidean plane geometry infrastructure for Sergiy Koshkin's
*Bisecting horn angles* (`arXiv:2206.09499`, Sections 2–3) on `EuclideanSpace ℝ (Fin 2)`:

- **Affine tangent lines and point-to-side distances**: `affineLine V u` as an
  `AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))` (with `affineLine_eq_perpLine_rot90` bridging to
  `EuclideanGeometry.perpLine`), exact point-to-line distance formula
  `infDist_affineLine_eq_abs_inner`, exact point-to-circle distance
  `infDist_sphere_eq_abs_dist_sub_radius` via `EuclideanGeometry.sphereRadialProj`, and tangency
  characterizations (`isTangentAt_affineLine_iff`, `isIntTangentAt_sameSide`,
  `isExtTangentAt_oppSide`).
- **Metric bisectors (Definition 1)**: `IsMetricBisector`, `metricBisectorLocus`, and
  `metricBisectorInRegion` defined via `Metric.infDist`.
- **Generalized circles and signed curvature**: `genCircle V u κ` unifying tangent lines
  (`κ = 0`), circles above the tangent (`κ > 0`), and circles below the tangent (`κ < 0`),
  together with unit-speed smooth parametrizations `genCircleCurve V u κ` having constant
  `EuclideanGeometry.planarSignedCurvature` equal to `κ`.
- **Conic loci and ellipse bridge**: `parabolaLocus` (defined as
  `EuclideanGeometry.focusDirectrixConic F dir 1`), `focalEllipseLocus`, and
  `hyperbolaBranchLocus`, Cartesian coordinate characterizations, and identification of
  `focalEllipseLocus` with `EuclideanGeometry.axisEllipseBoundary`.

## Main declarations

- `Papers.arxiv_2206_09499.affineLine`,
  `Papers.arxiv_2206_09499.infDist_affineLine_eq_abs_inner`,
  `Papers.arxiv_2206_09499.infDist_sphere_eq_abs_dist_sub_radius`,
  `Papers.arxiv_2206_09499.isTangentAt_affineLine_iff`.
- `Papers.arxiv_2206_09499.IsMetricBisector`,
  `Papers.arxiv_2206_09499.metricBisectorLocus`,
  `Papers.arxiv_2206_09499.metricBisectorInRegion`.
- `Papers.arxiv_2206_09499.genCircle`,
  `Papers.arxiv_2206_09499.genCircle_zero_eq_affineLine`,
  `Papers.arxiv_2206_09499.genCircle_ne_zero_eq_sphere`,
  `Papers.arxiv_2206_09499.genCircleCurve`,
  `Papers.arxiv_2206_09499.planarSignedCurvature_genCircleCurve`.
- `Papers.arxiv_2206_09499.parabolaLocus`,
  `Papers.arxiv_2206_09499.focalEllipseLocus`,
  `Papers.arxiv_2206_09499.hyperbolaBranchLocus`,
  `Papers.arxiv_2206_09499.focalEllipseLocus_eq_axisEllipseBoundary`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`):
  - Section 2, Definition 1 (line 125): `IsMetricBisector`, `metricBisectorLocus`.
  - Section 2, Theorem 1 & Theorem 2 (, lines 127–152):
    `infDist_affineLine_eq_abs_inner`, `infDist_sphere_eq_abs_dist_sub_radius`,
    `parabolaLocus`, `focalEllipseLocus`, `hyperbolaBranchLocus`.
  - Section 3, signed curvature unification (lines 217–218):
    `genCircle`, `genCircleCurve`, `planarSignedCurvature_genCircleCurve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_09499

open AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace EuclideanSpace

/-! ### Section 1: Affine Lines, Tangency, and Point-to-Side Distances -/

section LinesAndCircles

/-- The affine line in `EuclideanSpace ℝ (Fin 2)` passing through `V` in direction `u`. -/
noncomputable def affineLine (V u : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' V (ℝ ∙ u)

/-- Definitional unfolding of `affineLine`. -/
theorem affineLine_def (V u : EuclideanSpace ℝ (Fin 2)) :
    affineLine V u = AffineSubspace.mk' V (ℝ ∙ u) := by
  rfl

/-- The base point `V` belongs to `affineLine V u`. -/
@[simp]
theorem self_mem_affineLine (V u : EuclideanSpace ℝ (Fin 2)) : V ∈ affineLine V u :=
  AffineSubspace.self_mem_mk' V (ℝ ∙ u)

/-- The direction submodule of `affineLine V u` is `ℝ ∙ u`. -/
@[simp]
theorem direction_affineLine (V u : EuclideanSpace ℝ (Fin 2)) :
    (affineLine V u).direction = ℝ ∙ u :=
  AffineSubspace.direction_mk' V (ℝ ∙ u)

/-- Parametric membership characterization of `affineLine V u`. -/
theorem mem_affineLine_iff_exists_smul {V u P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ affineLine V u ↔ ∃ t : ℝ, P = V + t • u := by
  rw [affineLine_def, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    rw [vsub_eq_sub] at ht
    exact ⟨t, by rw [← sub_add_cancel P V, ← ht, add_comm]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [vsub_eq_sub]⟩

/-- Normal-equation membership characterization of `affineLine V u` for a unit vector `u`. -/
theorem mem_affineLine_iff_inner_rot90 {V u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    P ∈ affineLine V u ↔ ⟪P - V, rot90 u⟫_ℝ = 0 := by
  rw [mem_affineLine_iff_exists_smul]
  constructor
  · rintro ⟨t, rfl⟩
    rw [add_sub_cancel_left, real_inner_smul_left, inner_self_rot90, mul_zero]
  · intro hperp
    refine ⟨⟪P - V, u⟫_ℝ, ?_⟩
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (P - V)
    rw [hperp, zero_smul, add_zero] at hdecomp
    rw [← hdecomp, add_sub_cancel]

/-- For a unit vector `u`, `affineLine V u` coincides with `EuclideanGeometry.perpLine V (rot90 u)`
from `PaperLib.Geometry.Euclidean.FocusDirectrixConic`. -/
theorem affineLine_eq_perpLine_rot90 {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    affineLine V u = EuclideanGeometry.perpLine V (rot90 u) := by
  ext P
  rw [mem_affineLine_iff_inner_rot90 hu, EuclideanGeometry.mem_perpLine_iff, real_inner_comm]

/-- Exact Euclidean distance from `B` to `affineLine V u` for a unit direction vector `u`. -/
theorem infDist_affineLine_eq_abs_inner {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    Metric.infDist B (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) =
      |⟪B - V, rot90 u⟫_ℝ| := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hne : (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨V, self_mem_affineLine V u⟩
  refine le_antisymm ?_ ?_
  · set P₀ : EuclideanSpace ℝ (Fin 2) := V + ⟪B - V, u⟫_ℝ • u
    have hP₀ : P₀ ∈ (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) :=
      mem_affineLine_iff_exists_smul.mpr ⟨⟪B - V, u⟫_ℝ, rfl⟩
    have hsub : B - P₀ = ⟪B - V, rot90 u⟫_ℝ • rot90 u := by
      have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - V)
      calc
        B - P₀ = (B - V) - ⟪B - V, u⟫_ℝ • u := by simp only [P₀]; abel
        _ = ⟪B - V, rot90 u⟫_ℝ • rot90 u := by nth_rw 1 [hdecomp]; abel
    calc
      Metric.infDist B (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) ≤ dist B P₀ :=
        Metric.infDist_le_dist_of_mem hP₀
      _ = |⟪B - V, rot90 u⟫_ℝ| := by
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hn, mul_one]
  · refine (Metric.le_infDist hne).mpr fun P hP ↦ ?_
    rw [SetLike.mem_coe, mem_affineLine_iff_exists_smul] at hP
    rcases hP with ⟨t, rfl⟩
    have hperp : ⟪B - (V + t • u), rot90 u⟫_ℝ = ⟪B - V, rot90 u⟫_ℝ := by
      rw [show B - (V + t • u) = (B - V) - t • u by abel, inner_sub_left,
        real_inner_smul_left, inner_self_rot90, mul_zero, sub_zero]
    have hsq : |⟪B - V, rot90 u⟫_ℝ| ^ 2 ≤ dist B (V + t • u) ^ 2 := by
      rw [sq_abs, dist_eq_norm, norm_sq_eq_inner_sq_add_inner_rot90_sq hu (B - (V + t • u)),
        hperp]
      linarith [sq_nonneg ⟪B - (V + t • u), u⟫_ℝ]
    exact (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp hsq

/-- Distance from any point `B` to a circle `s` of non-negative radius equals
`|dist B s.center - s.radius|`. -/
theorem infDist_sphere_eq_abs_dist_sub_radius
    (s : Sphere (EuclideanSpace ℝ (Fin 2))) (hs : 0 ≤ s.radius)
    (B : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist B (s : Set (EuclideanSpace ℝ (Fin 2))) = |dist B s.center - s.radius| := by
  have hne : (s : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    refine ⟨s.center + s.radius • WithLp.toLp 2 ![1, 0], ?_⟩
    rw [Sphere.mem_coe, EuclideanGeometry.mem_sphere', dist_self_add_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hs]
    have h1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]
    rw [h1, mul_one]
  refine le_antisymm ?_ ?_
  · by_cases hBc : B = s.center
    · obtain ⟨C, hC⟩ := hne
      calc
        Metric.infDist B (s : Set (EuclideanSpace ℝ (Fin 2))) ≤ dist B C :=
          Metric.infDist_le_dist_of_mem hC
        _ = s.radius := by rw [hBc, dist_comm]; exact EuclideanGeometry.mem_sphere.mp hC
        _ = |dist B s.center - s.radius| := by
          rw [hBc, dist_self, zero_sub, abs_neg, abs_of_nonneg hs]
    · have hC : sphereRadialProj s.center s.radius B ∈ (s : Set (EuclideanSpace ℝ (Fin 2))) :=
        sphereRadialProj_mem_sphere hs hBc
      have hdist : dist B (sphereRadialProj s.center s.radius B) =
          |dist B s.center - s.radius| := by
        rw [dist_eq_norm, sphereRadialProj_def,
          show B - (s.center + (s.radius / ‖B - s.center‖) • (B - s.center)) =
            (1 - s.radius / ‖B - s.center‖) • (B - s.center) by module,
          norm_smul, Real.norm_eq_abs]
        have hpos : 0 < ‖B - s.center‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBc)
        rw [show |1 - s.radius / ‖B - s.center‖| * ‖B - s.center‖ =
            |1 - s.radius / ‖B - s.center‖| * |‖B - s.center‖| by rw [abs_of_pos hpos],
          ← abs_mul, sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul, ← dist_eq_norm]
      exact (Metric.infDist_le_dist_of_mem hC).trans_eq hdist
  · refine (Metric.le_infDist hne).mpr fun C hC ↦ ?_
    have hCr : dist C s.center = s.radius := EuclideanGeometry.mem_sphere.mp hC
    rw [abs_sub_le_iff]
    constructor
    · linarith [dist_triangle B C s.center, dist_comm C s.center]
    · have htri := dist_triangle s.center B C
      rw [dist_comm s.center C, hCr, dist_comm s.center B] at htri
      linarith

/-- For a unit vector `u` and any `R : ℝ`, the circle `⟨V + R • rot90 u, |R|⟩` is tangent to
`affineLine V u` at `V`. -/
theorem isTangentAt_affineLine_mk {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (R : ℝ) :
    (Sphere.mk (V + R • rot90 u) |R|).IsTangentAt V (affineLine V u) := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  refine ⟨?_, self_mem_affineLine V u, ?_⟩
  · rw [EuclideanGeometry.mem_sphere', dist_self_add_left, norm_smul, Real.norm_eq_abs, hn, mul_one]
  · intro P hP
    rw [mem_affineLine_iff_inner_rot90 hu] at hP
    rw [Sphere.mem_orthRadius_iff_inner_left, vsub_eq_sub, vsub_eq_sub,
      show V - (V + R • rot90 u) = -(R • rot90 u) by abel, inner_neg_right,
      real_inner_smul_right, hP, mul_zero, neg_zero]

/-- Characterization of circles of positive radius tangent to `affineLine V u` at `V`:
their center lies on the perpendicular line `V + ℝ • rot90 u` at signed offset `± s.radius`. -/
theorem isTangentAt_affineLine_iff {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {s : Sphere (EuclideanSpace ℝ (Fin 2))} (hr : 0 < s.radius) :
    s.IsTangentAt V (affineLine V u) ↔
      s.center = V + s.radius • rot90 u ∨ s.center = V - s.radius • rot90 u := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  constructor
  · intro ht
    have hV : dist V s.center = s.radius := EuclideanGeometry.mem_sphere.mp ht.mem_sphere
    have horth : ⟪u, V - s.center⟫_ℝ = 0 := by
      have hu_mem : V + u ∈ affineLine V u :=
        mem_affineLine_iff_exists_smul.mpr ⟨1, by simp⟩
      simpa [vsub_eq_sub] using ht.inner_left_eq_zero_of_mem hu_mem
    have hdecomp := eq_inner_smul_add_rot90_of_norm_eq_one hu (s.center - V)
    have hinner_u : ⟪s.center - V, u⟫_ℝ = 0 := by
      rw [real_inner_comm, ← neg_sub, inner_neg_right, horth, neg_zero]
    rw [hinner_u, zero_smul, zero_add] at hdecomp
    have hnorm : |⟪s.center - V, rot90 u⟫_ℝ| = s.radius := by
      have h1 : ‖s.center - V‖ = ‖⟪s.center - V, rot90 u⟫_ℝ • rot90 u‖ := by
        rw [← hdecomp]
      rw [norm_smul, Real.norm_eq_abs, hn, mul_one, ← dist_eq_norm, dist_comm] at h1
      exact h1.symm.trans hV
    rcases (abs_eq hr.le).mp hnorm with hpos | hneg
    · left
      rw [← add_sub_cancel V s.center, hdecomp, hpos]
    · right
      rw [sub_eq_add_neg, ← add_sub_cancel V s.center, hdecomp, hneg, neg_smul]
  · rintro (hc | hc)
    · have h1 := isTangentAt_affineLine_mk (V := V) hu s.radius
      rwa [abs_of_pos hr, ← hc] at h1
    · have h1 := isTangentAt_affineLine_mk (V := V) hu (-s.radius)
      rw [abs_neg, abs_of_pos hr, neg_smul, ← sub_eq_add_neg, ← hc] at h1
      exact h1

/-- Two circles on the same side of `affineLine V u` tangent at `V` with `0 < R₁ < R₂` are
internally tangent at `V`. -/
theorem isIntTangentAt_sameSide {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    (Sphere.mk (V + R₁ • rot90 u) R₁).IsIntTangentAt (Sphere.mk (V + R₂ • rot90 u) R₂) V := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanGeometry.mem_sphere', dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR₁, hn, mul_one]
  · rw [EuclideanGeometry.mem_sphere', dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR₂, hn, mul_one]
  · rw [wbtw_iff_left_eq_or_right_mem_image_Ici]
    right
    refine ⟨R₂ / (R₂ - R₁), ?_, ?_⟩
    · rw [Set.mem_Ici, one_le_div (sub_pos.mpr hR₁₂)]
      linarith
    · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have hne : R₂ - R₁ ≠ 0 := sub_ne_zero.mpr hR₁₂.ne'
      have hcoeff : R₂ + (R₂ / (R₂ - R₁)) * (R₁ - R₂) = 0 := by field_simp [hne]; ring
      calc
        (R₂ / (R₂ - R₁)) • ((V + R₁ • rot90 u) - (V + R₂ • rot90 u)) + (V + R₂ • rot90 u)
          = V + (R₂ + (R₂ / (R₂ - R₁)) * (R₁ - R₂)) • rot90 u := by module
        _ = V := by rw [hcoeff, zero_smul, add_zero]

/-- Two circles on opposite sides of `affineLine V u` tangent at `V` with `0 < R₁, 0 < R₂` are
externally tangent at `V`. -/
theorem isExtTangentAt_oppSide {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    (Sphere.mk (V + R₁ • rot90 u) R₁).IsExtTangentAt (Sphere.mk (V - R₂ • rot90 u) R₂) V := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  refine ⟨?_, ?_, ?_⟩
  · rw [EuclideanGeometry.mem_sphere', dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR₁, hn, mul_one]
  · rw [EuclideanGeometry.mem_sphere', dist_self_sub_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR₂, hn, mul_one]
  · have hlin : V = AffineMap.lineMap (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ / (R₁ + R₂)) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have hne : R₁ + R₂ ≠ 0 := by positivity
      have hcoeff : R₁ + (R₁ / (R₁ + R₂)) * (-R₂ - R₁) = 0 := by field_simp [hne]; ring
      calc
        V = V + (R₁ + (R₁ / (R₁ + R₂)) * (-R₂ - R₁)) • rot90 u := by
              rw [hcoeff, zero_smul, add_zero]
        _ = (R₁ / (R₁ + R₂)) • ((V - R₂ • rot90 u) - (V + R₁ • rot90 u)) + (V + R₁ • rot90 u) := by
              module
    nth_rw 2 [hlin]
    rw [wbtw_lineMap_iff]
    right
    exact ⟨div_nonneg hR₁.le (by positivity), div_le_one_of_le₀ (by linarith) (by positivity)⟩

end LinesAndCircles

/-! ### Section 2: Metric Bisectors (Definition 1) -/

section MetricBisectorDef

/-- **Definition 1 (`main.tex` line 125)**: A curve (subset) `bisector` is a metric bisector of a
curvilinear angle with sides `side₁` and `side₂` if every point on `bisector` is equidistant from
`side₁` and `side₂`. -/
def IsMetricBisector (side₁ side₂ bisector : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ B ∈ bisector, Metric.infDist B side₁ = Metric.infDist B side₂

/-- Definitional unfolding of `IsMetricBisector`. -/
theorem isMetricBisector_def (side₁ side₂ bisector : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMetricBisector side₁ side₂ bisector =
      (∀ B ∈ bisector, Metric.infDist B side₁ = Metric.infDist B side₂) := by
  rfl

/-- Characterization of `IsMetricBisector`. -/
@[simp, grind =]
theorem isMetricBisector_iff {side₁ side₂ bisector : Set (EuclideanSpace ℝ (Fin 2))} :
    IsMetricBisector side₁ side₂ bisector ↔
      ∀ B ∈ bisector, Metric.infDist B side₁ = Metric.infDist B side₂ :=
  Iff.rfl

/-- Symmetry of `IsMetricBisector` in the two sides of the curvilinear angle. -/
theorem IsMetricBisector.symm {side₁ side₂ bisector : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsMetricBisector side₁ side₂ bisector) :
    IsMetricBisector side₂ side₁ bisector :=
  fun B hB ↦ (h B hB).symm

/-- The full planar locus of points equidistant from `side₁` and `side₂`. -/
def metricBisectorLocus (side₁ side₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {B | Metric.infDist B side₁ = Metric.infDist B side₂}

/-- Definitional unfolding of `metricBisectorLocus`. -/
theorem metricBisectorLocus_def (side₁ side₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    metricBisectorLocus side₁ side₂ = {B | Metric.infDist B side₁ = Metric.infDist B side₂} := by
  rfl

/-- Membership characterization of `metricBisectorLocus`. -/
@[simp, grind =]
theorem mem_metricBisectorLocus_iff {side₁ side₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {B : EuclideanSpace ℝ (Fin 2)} :
    B ∈ metricBisectorLocus side₁ side₂ ↔ Metric.infDist B side₁ = Metric.infDist B side₂ :=
  Iff.rfl

/-- The locus of points inside a horn-angle sector `region` equidistant from `side₁` and `side₂`. -/
def metricBisectorInRegion (side₁ side₂ region : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  region ∩ metricBisectorLocus side₁ side₂

/-- Definitional unfolding of `metricBisectorInRegion`. -/
theorem metricBisectorInRegion_def (side₁ side₂ region : Set (EuclideanSpace ℝ (Fin 2))) :
    metricBisectorInRegion side₁ side₂ region = region ∩ metricBisectorLocus side₁ side₂ := by
  rfl

/-- Membership characterization of `metricBisectorInRegion`. -/
@[simp, grind =]
theorem mem_metricBisectorInRegion_iff {side₁ side₂ region : Set (EuclideanSpace ℝ (Fin 2))}
    {B : EuclideanSpace ℝ (Fin 2)} :
    B ∈ metricBisectorInRegion side₁ side₂ region ↔
      B ∈ region ∧ Metric.infDist B side₁ = Metric.infDist B side₂ :=
  Iff.rfl

/-- `metricBisectorInRegion` is always a metric bisector of `side₁` and `side₂`. -/
theorem isMetricBisector_metricBisectorInRegion
    (side₁ side₂ region : Set (EuclideanSpace ℝ (Fin 2))) :
    IsMetricBisector side₁ side₂ (metricBisectorInRegion side₁ side₂ region) :=
  fun _ hB ↦ hB.2

end MetricBisectorDef

/-! ### Section 3: Generalized Circles and Signed Curvature -/

section GeneralizedCircles

/-- A generalized circle (line or circle) passing through `V` with tangent direction `u` and
signed curvature `κ : ℝ`, defined by `κ * ‖P - V‖ ^ 2 - 2 * ⟪P - V, rot90 u⟫_ℝ = 0`.
For `κ = 0` this is `affineLine V u`; for `κ > 0` (`κ < 0`) it is the circle of radius `|κ|⁻¹`
tangent to `affineLine V u` at `V` on the `+rot90 u` (`-rot90 u`) side. -/
def genCircle (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | κ * ‖P - V‖ ^ 2 - 2 * ⟪P - V, rot90 u⟫_ℝ = 0}

/-- Definitional unfolding of `genCircle`. -/
theorem genCircle_def (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) :
    genCircle V u κ = {P | κ * ‖P - V‖ ^ 2 - 2 * ⟪P - V, rot90 u⟫_ℝ = 0} := by
  rfl

/-- Membership characterization of `genCircle`. -/
@[simp, grind =]
theorem mem_genCircle_iff {V u P : EuclideanSpace ℝ (Fin 2)} {κ : ℝ} :
    P ∈ genCircle V u κ ↔ κ * ‖P - V‖ ^ 2 - 2 * ⟪P - V, rot90 u⟫_ℝ = 0 :=
  Iff.rfl

/-- The vertex `V` belongs to `genCircle V u κ` for every signed curvature `κ`. -/
theorem self_mem_genCircle (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) :
    V ∈ genCircle V u κ := by
  simp [genCircle]

/-- For `κ = 0` and unit `u`, `genCircle V u 0` coincides with `affineLine V u`. -/
theorem genCircle_zero_eq_affineLine {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    genCircle V u 0 = (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext P
  rw [mem_genCircle_iff, SetLike.mem_coe, mem_affineLine_iff_inner_rot90 hu]
  simp

/-- For `κ ≠ 0` and unit `u`, `genCircle V u κ` coincides with the sphere of center
`V + κ⁻¹ • rot90 u` and radius `|κ|⁻¹`. -/
theorem genCircle_ne_zero_eq_sphere {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {κ : ℝ}
    (hκ : κ ≠ 0) :
    genCircle V u κ =
      (Sphere.mk (V + κ⁻¹ • rot90 u) |κ|⁻¹ : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hn : ‖rot90 u‖ = 1 := by rw [norm_rot90, hu]
  ext P
  rw [mem_genCircle_iff, Sphere.mem_coe, EuclideanGeometry.mem_sphere, dist_eq_norm,
    show P - (V + κ⁻¹ • rot90 u) = (P - V) - κ⁻¹ • rot90 u by abel]
  have hsq_iff :
      ‖(P - V) - κ⁻¹ • rot90 u‖ = |κ|⁻¹ ↔ ‖(P - V) - κ⁻¹ • rot90 u‖ ^ 2 = (|κ|⁻¹) ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (abs_nonneg κ))).symm
  rw [hsq_iff, norm_sub_sq_real (P - V) (κ⁻¹ • rot90 u), norm_smul, Real.norm_eq_abs, hn, mul_one,
    real_inner_smul_right, inv_pow, sq_abs, sq_abs, inv_pow]
  constructor
  · intro h
    have h1 : ‖P - V‖ ^ 2 = 2 * κ⁻¹ * ⟪P - V, rot90 u⟫_ℝ := by
      have : κ * (‖P - V‖ ^ 2 - 2 * κ⁻¹ * ⟪P - V, rot90 u⟫_ℝ) = 0 := by
        calc
          κ * (‖P - V‖ ^ 2 - 2 * κ⁻¹ * ⟪P - V, rot90 u⟫_ℝ)
            = κ * ‖P - V‖ ^ 2 - 2 * (κ * κ⁻¹) * ⟪P - V, rot90 u⟫_ℝ := by ring
          _ = κ * ‖P - V‖ ^ 2 - 2 * ⟪P - V, rot90 u⟫_ℝ := by rw [mul_inv_cancel₀ hκ]; ring
          _ = 0 := h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hκ)
    linarith
  · intro h
    have h1 : ‖P - V‖ ^ 2 - 2 * κ⁻¹ * ⟪P - V, rot90 u⟫_ℝ = 0 := by linarith
    calc
      κ * ‖P - V‖ ^ 2 - 2 * ⟪P - V, rot90 u⟫_ℝ
        = κ * ‖P - V‖ ^ 2 - 2 * (κ * κ⁻¹) * ⟪P - V, rot90 u⟫_ℝ := by
          rw [mul_inv_cancel₀ hκ]; ring
      _ = κ * (‖P - V‖ ^ 2 - 2 * κ⁻¹ * ⟪P - V, rot90 u⟫_ℝ) := by ring
      _ = 0 := by rw [h1, mul_zero]

/-- Smooth unit-speed parametrization of `genCircle V u κ` passing through `V` at `t = 0` with
tangent vector `u` and constant signed curvature `κ` (unifying `κ = 0`, `κ > 0`, and `κ < 0`). -/
noncomputable def genCircleCurve (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if κ = 0 then V + t • u
  else V + κ⁻¹ • rot90 u - κ⁻¹ • rot90 (planarRot (κ * t) u)

/-- Evaluation of `genCircleCurve` at `t = 0` is always the vertex `V`. -/
@[simp]
theorem genCircleCurve_zero (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) :
    genCircleCurve V u κ 0 = V := by
  by_cases hκ : κ = 0 <;> simp [genCircleCurve, hκ]

/-- Every point of `genCircleCurve V u κ` lies on `genCircle V u κ`. -/
theorem genCircleCurve_mem_genCircle {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (κ t : ℝ) :
    genCircleCurve V u κ t ∈ genCircle V u κ := by
  by_cases hκ : κ = 0
  · subst hκ
    rw [genCircle_zero_eq_affineLine hu, SetLike.mem_coe, mem_affineLine_iff_exists_smul]
    exact ⟨t, by simp [genCircleCurve]⟩
  · rw [genCircle_ne_zero_eq_sphere hu hκ, Sphere.mem_coe, EuclideanGeometry.mem_sphere,
      dist_eq_norm]
    simp only [genCircleCurve, hκ, ↓reduceIte,
      show V + κ⁻¹ • rot90 u - κ⁻¹ • rot90 (planarRot (κ * t) u) - (V + κ⁻¹ • rot90 u) =
        -(κ⁻¹ • rot90 (planarRot (κ * t) u)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, norm_rot90, LinearIsometryEquiv.norm_map,
      hu, mul_one]

/-- First derivative of `genCircleCurve V u κ` is `planarRot (κ * t) u` for all `κ : ℝ`. -/
theorem hasDerivAt_genCircleCurve (V u : EuclideanSpace ℝ (Fin 2)) (κ t : ℝ) :
    HasDerivAt (genCircleCurve V u κ) (planarRot (κ * t) u) t := by
  by_cases hκ : κ = 0
  · subst hκ
    have hfun : genCircleCurve V u 0 = fun s ↦ V + s • u := by
      ext s; simp [genCircleCurve]
    rw [hfun, zero_mul, planarRot_zero]
    simpa using ((hasDerivAt_id (t : ℝ)).smul_const u).const_add V
  · have hfun : genCircleCurve V u κ =
        fun s ↦ V + κ⁻¹ • rot90 u - κ⁻¹ • rot90CLM (planarRot (κ * s) u) := by
      ext s; simp [genCircleCurve, hκ]
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id (t : ℝ)).const_mul κ
    have hrot : HasDerivAt (fun s ↦ planarRot (κ * s) u)
        (κ • rot90 (planarRot (κ * t) u)) t :=
      HasDerivAt.scomp t (hasDerivAt_planarRot_apply (κ * t) u) hlin
    have hclm : HasDerivAt (fun s ↦ κ⁻¹ • rot90CLM (planarRot (κ * s) u))
        (κ⁻¹ • rot90CLM (κ • rot90 (planarRot (κ * t) u))) t :=
      (rot90CLM.hasFDerivAt.comp_hasDerivAt t hrot).const_smul κ⁻¹
    convert hclm.const_sub (V + κ⁻¹ • rot90 u) using 1
    simp only [rot90CLM_apply, rot90_smul, rot90_rot90, smul_neg, smul_smul,
      inv_mul_cancel₀ hκ, one_smul]
    abel

/-- Derivative of `genCircleCurve V u κ` at any `t`. -/
theorem deriv_genCircleCurve (V u : EuclideanSpace ℝ (Fin 2)) (κ t : ℝ) :
    deriv (genCircleCurve V u κ) t = planarRot (κ * t) u :=
  (hasDerivAt_genCircleCurve V u κ t).deriv

/-- At `t = 0`, the velocity vector of `genCircleCurve V u κ` equals `u`. -/
@[simp]
theorem deriv_genCircleCurve_zero (V u : EuclideanSpace ℝ (Fin 2)) (κ : ℝ) :
    deriv (genCircleCurve V u κ) 0 = u := by
  simp [deriv_genCircleCurve]

/-- The parametrized curve `genCircleCurve V u κ` has constant signed curvature `κ` for every
`κ : ℝ` (positive for upper circles, zero for the tangent line, negative for lower circles). -/
theorem planarSignedCurvature_genCircleCurve {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (κ t : ℝ) :
    planarSignedCurvature (genCircleCurve V u κ) t = κ := by
  have hd1 : deriv (genCircleCurve V u κ) = fun s ↦ planarRot (κ * s) u :=
    funext (deriv_genCircleCurve V u κ)
  have hd2_at : HasDerivAt (deriv (genCircleCurve V u κ)) (κ • rot90 (planarRot (κ * t) u)) t := by
    rw [hd1]
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * s) κ t := by
      simpa using (hasDerivAt_id (t : ℝ)).const_mul κ
    exact HasDerivAt.scomp t (hasDerivAt_planarRot_apply (κ * t) u) hlin
  rw [planarSignedCurvature_def, hd2_at.deriv, deriv_genCircleCurve,
    LinearIsometryEquiv.norm_map, hu, one_pow, div_one, planarCross_smul_right,
    planarCross_self_rot90, LinearIsometryEquiv.norm_map, hu, one_pow, mul_one]

end GeneralizedCircles

/-! ### Section 4: Conic Loci (Parabola, Ellipse, Hyperbola) and Ellipse Bridge -/

section ConicLoci

/-- The parabola with focus `F` and directrix line `dir`: the unit-eccentricity specialization
`EuclideanGeometry.focusDirectrixConic F dir 1` of the canonical focus-directrix conic, i.e., the
locus of points equidistant from `F` and `dir`. -/
abbrev parabolaLocus (F : EuclideanSpace ℝ (Fin 2))
    (dir : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  focusDirectrixConic F dir 1

/-- Definitional unfolding of `parabolaLocus`. -/
theorem parabolaLocus_def (F : EuclideanSpace ℝ (Fin 2))
    (dir : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    parabolaLocus F dir =
      {B | dist B F = Metric.infDist B (dir : Set (EuclideanSpace ℝ (Fin 2)))} := by
  simp only [parabolaLocus, focusDirectrixConic_def, one_mul]

/-- Membership characterization of `parabolaLocus`. -/
@[grind =]
theorem mem_parabolaLocus_iff {F B : EuclideanSpace ℝ (Fin 2)}
    {dir : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    B ∈ parabolaLocus F dir ↔
      dist B F = Metric.infDist B (dir : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [parabolaLocus_def, Set.mem_ofPred_eq]

/-- The ellipse with foci `F₁, F₂` and major axis `majorAxis`: the locus of points whose sum of
distances to `F₁` and `F₂` equals `majorAxis`. -/
def focalEllipseLocus (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) (majorAxis : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {B | dist B F₁ + dist B F₂ = majorAxis}

/-- Definitional unfolding of `focalEllipseLocus`. -/
theorem focalEllipseLocus_def (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) (majorAxis : ℝ) :
    focalEllipseLocus F₁ F₂ majorAxis = {B | dist B F₁ + dist B F₂ = majorAxis} := by
  rfl

/-- Membership characterization of `focalEllipseLocus`. -/
@[simp, grind =]
theorem mem_focalEllipseLocus_iff {F₁ F₂ B : EuclideanSpace ℝ (Fin 2)} {majorAxis : ℝ} :
    B ∈ focalEllipseLocus F₁ F₂ majorAxis ↔ dist B F₁ + dist B F₂ = majorAxis :=
  Iff.rfl

/-- The branch of the hyperbola with foci `F₁, F₂` and signed focal-distance difference
`radiusDiff`: `{B | dist B F₁ - dist B F₂ = radiusDiff}`. -/
def hyperbolaBranchLocus (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) (radiusDiff : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {B | dist B F₁ - dist B F₂ = radiusDiff}

/-- Definitional unfolding of `hyperbolaBranchLocus`. -/
theorem hyperbolaBranchLocus_def (F₁ F₂ : EuclideanSpace ℝ (Fin 2)) (radiusDiff : ℝ) :
    hyperbolaBranchLocus F₁ F₂ radiusDiff = {B | dist B F₁ - dist B F₂ = radiusDiff} := by
  rfl

/-- Membership characterization of `hyperbolaBranchLocus`. -/
@[simp, grind =]
theorem mem_hyperbolaBranchLocus_iff {F₁ F₂ B : EuclideanSpace ℝ (Fin 2)} {radiusDiff : ℝ} :
    B ∈ hyperbolaBranchLocus F₁ F₂ radiusDiff ↔ dist B F₁ - dist B F₂ = radiusDiff :=
  Iff.rfl

/-- Cartesian equation of `parabolaLocus` in the frame `(u, rot90 u)` centered at vertex `V`
when focus is `V + R • rot90 u` and directrix is `affineLine (V - R • rot90 u) u` (`0 < R`). -/
theorem mem_parabolaLocus_iff_coord {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ}
    (hR : 0 < R) :
    B ∈ parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) ↔
      ⟪B - V, rot90 u⟫_ℝ = ⟪B - V, u⟫_ℝ ^ 2 / (4 * R) := by
  set n := rot90 u
  set x := ⟪B - V, u⟫_ℝ
  set y := ⟪B - V, n⟫_ℝ
  rw [mem_parabolaLocus_iff, infDist_affineLine_eq_abs_inner hu]
  have hsub_dir : B - (V - R • n) = (B - V) + R • n := by abel
  have hn2 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  have hinner_dir : ⟪B - (V - R • n), n⟫_ℝ = y + R := by
    rw [hsub_dir, inner_add_left, real_inner_smul_left, hn2, mul_one]
  rw [hinner_dir, dist_eq_norm, show B - (V + R • n) = (B - V) - R • n by abel]
  have hnorm_sq : ‖(B - V) - R • n‖ ^ 2 = x ^ 2 + (y - R) ^ 2 := by
    rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu ((B - V) - R • n)]
    have h1 : ⟪(B - V) - R • n, u⟫_ℝ = x := by
      rw [inner_sub_left, real_inner_smul_left, inner_rot90_self, mul_zero, sub_zero]
    have h2 : ⟪(B - V) - R • n, n⟫_ℝ = y - R := by
      rw [inner_sub_left, real_inner_smul_left, hn2, mul_one]
    rw [h1, h2]
  have hsq_iff : ‖(B - V) - R • n‖ = |y + R| ↔ ‖(B - V) - R • n‖ ^ 2 = |y + R| ^ 2 :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).symm
  rw [hsq_iff, hnorm_sq, sq_abs]
  constructor
  · intro h
    have hx4 : 4 * R * y = x ^ 2 := by linarith
    field_simp [hR.ne']
    linarith
  · intro hy
    have hx4 : 4 * R * y = x ^ 2 := by
      have hmul := congrArg (fun t ↦ (4 * R) * t) hy
      rwa [mul_div_cancel₀ _ (by positivity)] at hmul
    linarith

/-- The tangency vertex `V` belongs to `parabolaLocus (V + R • rot90 u)
(affineLine (V - R • rot90 u) u)` for `‖u‖ = 1` and `0 < R`. -/
theorem self_mem_parabolaLocus {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {R : ℝ}
    (hR : 0 < R) :
    V ∈ parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) := by
  rw [mem_parabolaLocus_iff_coord hu hR]
  simp

/-- Cartesian equation of `focalEllipseLocus` for foci `V + R₁ • rot90 u` and `V + R₂ • rot90 u`
and major axis `R₁ + R₂` (`0 < R₁, 0 < R₂`). -/
theorem mem_focalEllipseLocus_iff_coord {V u B : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    B ∈ focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) ↔
      ⟪B - V, u⟫_ℝ ^ 2 / (R₁ * R₂) +
        (⟪B - V, rot90 u⟫_ℝ - (R₁ + R₂) / 2) ^ 2 / ((R₁ + R₂) / 2) ^ 2 = 1 := by
  set n := rot90 u
  set x := ⟪B - V, u⟫_ℝ
  set y := ⟪B - V, n⟫_ℝ
  have hn2 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]
  have hd_sq : ∀ r : ℝ, dist B (V + r • n) ^ 2 = x ^ 2 + (y - r) ^ 2 := fun r ↦ by
    rw [dist_eq_norm, show B - (V + r • n) = (B - V) - r • n by abel,
      norm_sq_eq_inner_sq_add_inner_rot90_sq hu ((B - V) - r • n)]
    have h1 : ⟪(B - V) - r • n, u⟫_ℝ = x := by
      rw [inner_sub_left, real_inner_smul_left, inner_rot90_self, mul_zero, sub_zero]
    have h2 : ⟪(B - V) - r • n, n⟫_ℝ = y - r := by
      rw [inner_sub_left, real_inner_smul_left, hn2, mul_one]
    rw [h1, h2]
  have hd1_sq := hd_sq R₁
  have hd2_sq := hd_sq R₂
  have hd1_nn : 0 ≤ dist B (V + R₁ • n) := dist_nonneg
  have hd2_nn : 0 ≤ dist B (V + R₂ • n) := dist_nonneg
  generalize hd1_def : dist B (V + R₁ • n) = d₁ at hd1_sq hd1_nn
  generalize hd2_def : dist B (V + R₂ • n) = d₂ at hd2_sq hd2_nn
  have hsum_pos : 0 < R₁ + R₂ := by positivity
  have hprod_pos : 0 < R₁ * R₂ := by positivity
  rw [mem_focalEllipseLocus_iff, hd1_def, hd2_def]
  constructor
  · intro hsum
    have hdiff : d₁ - d₂ = (R₁ - R₂) * (R₁ + R₂ - 2 * y) / (R₁ + R₂) := by
      have hmul : (d₁ + d₂) * (d₁ - d₂) = (R₁ - R₂) * (R₁ + R₂ - 2 * y) := by
        calc
          (d₁ + d₂) * (d₁ - d₂) = d₁ ^ 2 - d₂ ^ 2 := by ring
          _ = (x ^ 2 + (y - R₁) ^ 2) - (x ^ 2 + (y - R₂) ^ 2) := by rw [hd1_sq, hd2_sq]
          _ = (R₁ - R₂) * (R₁ + R₂ - 2 * y) := by ring
      rw [hsum] at hmul
      field_simp [hsum_pos.ne']
      linarith
    have hd1_val : d₁ = ((R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y)) / (2 * (R₁ + R₂)) := by
      have hsum' : (R₁ + R₂) * (d₁ + d₂) = (R₁ + R₂) ^ 2 := by rw [hsum]; ring
      have hdiff' : (R₁ + R₂) * (d₁ - d₂) = (R₁ - R₂) * (R₁ + R₂ - 2 * y) := by
        rw [hdiff, mul_div_cancel₀ _ hsum_pos.ne']
      have h2 : 2 * (R₁ + R₂) * d₁ = (R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y) := by linarith
      field_simp [hsum_pos.ne']
      linarith
    have hsq1 : d₁ ^ 2 = x ^ 2 + (y - R₁) ^ 2 := hd1_sq
    rw [hd1_val] at hsq1
    have hpoly : 4 * (R₁ + R₂) ^ 2 * x ^ 2 + 4 * R₁ * R₂ * (2 * y - (R₁ + R₂)) ^ 2 =
        4 * R₁ * R₂ * (R₁ + R₂) ^ 2 := by
      have hcleared := congrArg (fun t ↦ (2 * (R₁ + R₂)) ^ 2 * t) hsq1
      have hdiv : (2 * (R₁ + R₂)) ^ 2 *
          (((R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y)) / (2 * (R₁ + R₂))) ^ 2 =
          ((R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y)) ^ 2 := by
        field_simp [hsum_pos.ne']
      rw [hdiv] at hcleared
      linarith
    field_simp [hprod_pos.ne', hsum_pos.ne']
    linarith
  · intro hcart
    have hpoly : 4 * (R₁ + R₂) ^ 2 * x ^ 2 + 4 * R₁ * R₂ * (2 * y - (R₁ + R₂)) ^ 2 =
        4 * R₁ * R₂ * (R₁ + R₂) ^ 2 := by
      have hcleared := congrArg (fun t ↦ 4 * R₁ * R₂ * (R₁ + R₂) ^ 2 * t) hcart
      have hdiv : 4 * R₁ * R₂ * (R₁ + R₂) ^ 2 *
          (x ^ 2 / (R₁ * R₂) + (y - (R₁ + R₂) / 2) ^ 2 / ((R₁ + R₂) / 2) ^ 2) =
          4 * (R₁ + R₂) ^ 2 * x ^ 2 + 4 * R₁ * R₂ * (2 * y - (R₁ + R₂)) ^ 2 := by
        field_simp [hprod_pos.ne', hsum_pos.ne']
      rw [hdiv] at hcleared
      linarith
    have hquad_d1 : (2 * (R₁ + R₂) * d₁) ^ 2 =
        ((R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y)) ^ 2 := by
      calc
        (2 * (R₁ + R₂) * d₁) ^ 2 = 4 * (R₁ + R₂) ^ 2 * (x ^ 2 + (y - R₁) ^ 2) := by
          rw [← hd1_sq]; ring
        _ = 4 * (R₁ + R₂) ^ 2 * x ^ 2 + 4 * (R₁ + R₂) ^ 2 * (y - R₁) ^ 2 := by ring
        _ = (4 * R₁ * R₂ * (R₁ + R₂) ^ 2 - 4 * R₁ * R₂ * (2 * y - (R₁ + R₂)) ^ 2) +
              4 * (R₁ + R₂) ^ 2 * (y - R₁) ^ 2 := by linarith
        _ = ((R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y)) ^ 2 := by ring
    have hquad_d2 : (2 * (R₁ + R₂) * d₂) ^ 2 =
        ((R₁ + R₂) ^ 2 - (R₁ - R₂) * (R₁ + R₂ - 2 * y)) ^ 2 := by
      calc
        (2 * (R₁ + R₂) * d₂) ^ 2 = 4 * (R₁ + R₂) ^ 2 * (x ^ 2 + (y - R₂) ^ 2) := by
          rw [← hd2_sq]; ring
        _ = 4 * (R₁ + R₂) ^ 2 * x ^ 2 + 4 * (R₁ + R₂) ^ 2 * (y - R₂) ^ 2 := by ring
        _ = (4 * R₁ * R₂ * (R₁ + R₂) ^ 2 - 4 * R₁ * R₂ * (2 * y - (R₁ + R₂)) ^ 2) +
              4 * (R₁ + R₂) ^ 2 * (y - R₂) ^ 2 := by linarith
        _ = ((R₁ + R₂) ^ 2 - (R₁ - R₂) * (R₁ + R₂ - 2 * y)) ^ 2 := by ring
    have hy_bound : (2 * y - (R₁ + R₂)) ^ 2 ≤ (R₁ + R₂) ^ 2 := by
      have : 4 * R₁ * R₂ * (2 * y - (R₁ + R₂)) ^ 2 ≤ 4 * R₁ * R₂ * (R₁ + R₂) ^ 2 := by
        nlinarith [sq_nonneg x]
      exact le_of_mul_le_mul_left this (by positivity)
    have h_abs_y : |2 * y - (R₁ + R₂)| ≤ R₁ + R₂ := by
      rw [← sq_le_sq₀ (abs_nonneg _) hsum_pos.le, sq_abs]
      exact hy_bound
    have h_abs_diff : |R₁ - R₂| ≤ R₁ + R₂ := by
      rw [abs_le]; constructor <;> linarith
    have h_prod_le : |(R₁ - R₂) * (R₁ + R₂ - 2 * y)| ≤ (R₁ + R₂) ^ 2 := by
      rw [abs_mul, abs_sub_comm (R₁ + R₂) (2 * y)]
      calc
        |R₁ - R₂| * |2 * y - (R₁ + R₂)| ≤ (R₁ + R₂) * (R₁ + R₂) :=
          mul_le_mul h_abs_diff h_abs_y (abs_nonneg _) hsum_pos.le
        _ = (R₁ + R₂) ^ 2 := (sq _).symm
    have hrhs1_nn : 0 ≤ (R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y) := by
      linarith [(abs_le.mp h_prod_le).1]
    have hrhs2_nn : 0 ≤ (R₁ + R₂) ^ 2 - (R₁ - R₂) * (R₁ + R₂ - 2 * y) := by
      linarith [(abs_le.mp h_prod_le).2]
    have hd1_eq : 2 * (R₁ + R₂) * d₁ = (R₁ + R₂) ^ 2 + (R₁ - R₂) * (R₁ + R₂ - 2 * y) :=
      (sq_eq_sq₀ (mul_nonneg (by positivity) hd1_nn) hrhs1_nn).mp hquad_d1
    have hd2_eq : 2 * (R₁ + R₂) * d₂ = (R₁ + R₂) ^ 2 - (R₁ - R₂) * (R₁ + R₂ - 2 * y) :=
      (sq_eq_sq₀ (mul_nonneg (by positivity) hd2_nn) hrhs2_nn).mp hquad_d2
    have hsum_scaled : 2 * (R₁ + R₂) * (d₁ + d₂) = 2 * (R₁ + R₂) * (R₁ + R₂) := by
      linarith
    exact mul_left_cancel₀ (by positivity) hsum_scaled

/-- Bridge to `PaperLib`'s `EuclideanGeometry.axisEllipseBoundary`: in the standard coordinate
frame `(V = 0, u = e₀)`, `focalEllipseLocus` for foci `(0, R₁)` and `(0, R₂)` equals
`axisEllipseBoundary (0, (R₁ + R₂) / 2) (√(R₁ * R₂)) ((R₁ + R₂) / 2)`. -/
theorem focalEllipseLocus_eq_axisEllipseBoundary {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    focalEllipseLocus (WithLp.toLp 2 ![0, R₁]) (WithLp.toLp 2 ![0, R₂]) (R₁ + R₂) =
      axisEllipseBoundary (WithLp.toLp 2 ![0, (R₁ + R₂) / 2])
        (Real.sqrt (R₁ * R₂)) ((R₁ + R₂) / 2) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0 : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e0]
    nlinarith [norm_nonneg e0]
  have hrot : rot90 e0 = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [e0]
  have hf1 : (0 : EuclideanSpace ℝ (Fin 2)) + R₁ • rot90 e0 = WithLp.toLp 2 ![0, R₁] := by
    rw [hrot]; ext i; fin_cases i <;> simp
  have hf2 : (0 : EuclideanSpace ℝ (Fin 2)) + R₂ • rot90 e0 = WithLp.toLp 2 ![0, R₂] := by
    rw [hrot]; ext i; fin_cases i <;> simp
  ext B
  rw [← hf1, ← hf2, mem_focalEllipseLocus_iff_coord he0 hR₁ hR₂, mem_axisEllipseBoundary_iff]
  have hBx : ⟪B - 0, e0⟫_ℝ = B 0 := by
    simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hBy : ⟪B - 0, rot90 e0⟫_ℝ = B 1 := by
    rw [hrot]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  rw [hBx, hBy, Real.sq_sqrt (by positivity)]
  simp

end ConicLoci

end Papers.arxiv_2206_09499
