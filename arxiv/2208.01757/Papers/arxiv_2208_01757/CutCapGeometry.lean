module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruibo Wang, Anna Talgat, Mustafa A. Kishk,
   Mohamed-Slim Alouini, "Conditional Contact Angle Distribution in LEO Satellite-Relayed
   Transmission", arXiv:2208.01757 (v1), https://arxiv.org/abs/2208.01757. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
import PaperLib.Geometry.Sphere.Girard
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cut Spherical Cap Geometry and Exact Surface Area (Lemma 1 & Appendix A)

This module formalizes the cut spherical cap geometry of Lemma 1 and Appendix A of
Wang–Talgat–Kishk–Alouini (`arXiv:2208.01757v1`) on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
under standard Lean axioms:

1. **Cut spherical caps (`cutSphericalCap`, `openCutSphericalCap`)**: intersections of a
   spherical cap of axis `u` and dome half-angle `θ_d / 2` with a cutting half-space whose
   bounding great circle is tilted by `θ_d / 2 - θ_o` from `u` toward an orthogonal vector `v`.
2. **Exact surface-area formula (`exactCutCapArea`)**: closed-form spherical surface area
   `2 * R_Sat ^ 2 * (arccos (sin (θ_d / 2 - θ_o) / sin (θ_d / 2)) -`
   `cos (θ_d / 2) * arccos (tan (θ_d / 2 - θ_o) / tan (θ_d / 2)))`,
   proved via `Girard.lean` (`toSphere_volume_sphericalTriangle`,
   `toSphere_volume_sphericalLune`, `toSphere_volume_greatCircle_eq_zero`) and
   `MeasureTheory.uniformSphereMeasure_real_closedSphericalCap` (`toSphere_volume_cutSphericalCap`,
   `uniformSphereMeasure_cutSphericalCap`, `uniformSphereMeasure_cutSphericalCap_radius`).
3. **Paper's Lemma 1 integral (`paperCutCapArea`)**: formalization of Eq. (2), integral-bound
   validity (`paperCutCapArea_bounds_lt`, Appendix A Eq. (14)), hemisphere evaluations
   (`paperCutCapArea_hemisphere_half`, `paperCutCapArea_symmetric_unit_integral`), and explicit
   discrepancy witnesses against `exactCutCapArea`.

## Main declarations

* `cutSphericalCap`, `openCutSphericalCap`, `cutSphericalCap_def`, `openCutSphericalCap_def`,
  `mem_cutSphericalCap_iff`, `mem_openCutSphericalCap_iff`, `measurableSet_cutSphericalCap`,
  `measurableSet_openCutSphericalCap`, `cutSphericalCap_eq_empty_of_zero`,
  `cutSphericalCap_eq_cap_of_full`, `mem_cutSphericalCap_iff_tan_le`.
* `exactCutCapArea`, `exactCutCapArea_def`, `exactCutCapArea_zero`, `exactCutCapArea_half`,
  `exactCutCapArea_full`, `exactCutCapArea_hemisphere_full`, `exactCutCapArea_add_complement`,
  `exactCutCapArea_nonneg`, `exactCutCapArea_le_cap`.
* `toSphere_volume_cutSphericalCap`, `uniformSphereMeasure_cutSphericalCap`,
  `uniformSphereMeasure_cutSphericalCap_radius`.
* `paperCutCapArea`, `paperCutCapArea_def`, `paperCutCapArea_bounds_lt`,
  `paperCutCapArea_hemisphere_half`, `paperCutCapArea_symmetric_unit_integral`,
  `paperCutCapArea_ne_exactCutCapArea_hemisphere_half`,
  `paperCutCapArea_ne_exactCutCapArea_interior`.
-/

public section

namespace Papers.arxiv_2208_01757

noncomputable section

open MeasureTheory Metric Set Real InnerProductGeometry
open scoped ENNReal RealInnerProductSpace Matrix

private lemma eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := by nlinarith

/-! ### Section 1: Cut Spherical Cap Definitions and Basic Properties -/

/-- The closed cut spherical cap on the unit 2-sphere with axis `u`, orthogonal cutting direction
`v`, cap dome angle `θ_d`, and cut dome angle `θ_o`. -/
def cutSphericalCap (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  closedSphericalCap u (cos (θ_d / 2)) ∩
    closedHemisphere (cos (θ_d / 2 - θ_o) • v - sin (θ_d / 2 - θ_o) • u)

/-- The open cut spherical cap on the unit 2-sphere with axis `u`, orthogonal cutting direction `v`,
cap dome angle `θ_d`, and cut dome angle `θ_o`. -/
def openCutSphericalCap (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  openSphericalCap u (cos (θ_d / 2)) ∩
    openHemisphere (cos (θ_d / 2 - θ_o) • v - sin (θ_d / 2 - θ_o) • u)

/-- Definitional unfolding of `cutSphericalCap`. -/
theorem cutSphericalCap_def (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    cutSphericalCap u v θ_d θ_o =
      closedSphericalCap u (cos (θ_d / 2)) ∩
        closedHemisphere (cos (θ_d / 2 - θ_o) • v - sin (θ_d / 2 - θ_o) • u) := by
  rfl

/-- Definitional unfolding of `openCutSphericalCap`. -/
theorem openCutSphericalCap_def (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    openCutSphericalCap u v θ_d θ_o =
      openSphericalCap u (cos (θ_d / 2)) ∩
        openHemisphere (cos (θ_d / 2 - θ_o) • v - sin (θ_d / 2 - θ_o) • u) := by
  rfl

/-- Membership characterization for `cutSphericalCap`. -/
@[simp, grind =]
theorem mem_cutSphericalCap_iff {u v : EuclideanSpace ℝ (Fin 3)} {θ_d θ_o : ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ cutSphericalCap u v θ_d θ_o ↔
      cos (θ_d / 2) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ ∧
        sin (θ_d / 2 - θ_o) * ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ ≤
          cos (θ_d / 2 - θ_o) * ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫ := by
  rw [cutSphericalCap_def]
  simp only [mem_inter_iff, mem_closedSphericalCap, mem_closedHemisphere, inner_sub_right,
    real_inner_smul_right, sub_nonneg]

/-- Membership characterization for `openCutSphericalCap`. -/
@[simp, grind =]
theorem mem_openCutSphericalCap_iff {u v : EuclideanSpace ℝ (Fin 3)} {θ_d θ_o : ℝ}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ openCutSphericalCap u v θ_d θ_o ↔
      cos (θ_d / 2) < ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ ∧
        sin (θ_d / 2 - θ_o) * ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ <
          cos (θ_d / 2 - θ_o) * ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫ := by
  rw [openCutSphericalCap_def]
  simp only [mem_inter_iff, mem_openSphericalCap, mem_openHemisphere, inner_sub_right,
    real_inner_smul_right, sub_pos]

/-- Every `cutSphericalCap` is closed in `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem isClosed_cutSphericalCap (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    IsClosed (cutSphericalCap u v θ_d θ_o) :=
  (isClosed_closedSphericalCap _ _).inter (isClosed_closedHemisphere _)

/-- Every `openCutSphericalCap` is open in `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem isOpen_openCutSphericalCap (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    IsOpen (openCutSphericalCap u v θ_d θ_o) :=
  (isOpen_openSphericalCap _ _).inter (isOpen_openHemisphere _)

/-- Every `cutSphericalCap` is Borel measurable. -/
theorem measurableSet_cutSphericalCap (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    MeasurableSet (cutSphericalCap u v θ_d θ_o) :=
  (isClosed_cutSphericalCap u v θ_d θ_o).measurableSet

/-- Every `openCutSphericalCap` is Borel measurable. -/
theorem measurableSet_openCutSphericalCap (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    MeasurableSet (openCutSphericalCap u v θ_d θ_o) :=
  (isOpen_openCutSphericalCap u v θ_d θ_o).measurableSet

/-- `openCutSphericalCap` is contained in `cutSphericalCap`. -/
theorem openCutSphericalCap_subset_cutSphericalCap (u v : EuclideanSpace ℝ (Fin 3)) (θ_d θ_o : ℝ) :
    openCutSphericalCap u v θ_d θ_o ⊆ cutSphericalCap u v θ_d θ_o :=
  fun _ hx ↦ mem_cutSphericalCap_iff.2
    ⟨(mem_openCutSphericalCap_iff.1 hx).1.le, (mem_openCutSphericalCap_iff.1 hx).2.le⟩

/-- Tangent-form membership equivalence for `cutSphericalCap` when `0 < cos (θ_d / 2 - θ_o)`. -/
theorem mem_cutSphericalCap_iff_tan_le {u v : EuclideanSpace ℝ (Fin 3)} {θ_d θ_o : ℝ}
    (hcos : 0 < cos (θ_d / 2 - θ_o)) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x ∈ cutSphericalCap u v θ_d θ_o ↔
      cos (θ_d / 2) ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ ∧
        tan (θ_d / 2 - θ_o) * ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ ≤
          ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫ := by
  rw [mem_cutSphericalCap_iff, tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ hcos]
  simp only [mul_comm ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫]

/-- Tangent-form membership equivalence for `openCutSphericalCap` when
`0 < cos (θ_d / 2 - θ_o)`. -/
theorem mem_openCutSphericalCap_iff_tan_lt {u v : EuclideanSpace ℝ (Fin 3)} {θ_d θ_o : ℝ}
    (hcos : 0 < cos (θ_d / 2 - θ_o)) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    x ∈ openCutSphericalCap u v θ_d θ_o ↔
      cos (θ_d / 2) < ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ ∧
        tan (θ_d / 2 - θ_o) * ⟪(x : EuclideanSpace ℝ (Fin 3)), u⟫ <
          ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫ := by
  rw [mem_openCutSphericalCap_iff, tan_eq_sin_div_cos, div_mul_eq_mul_div, div_lt_iff₀ hcos]
  simp only [mul_comm ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma sq_inner_add_sq_inner_le_one {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (x : sphere (0 : E3) 1) :
    ⟪(x : E3), u⟫ ^ 2 + ⟪(x : E3), v⟫ ^ 2 ≤ 1 := by
  have h1 : ⟪(x : E3), (x : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hu1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv1 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hnn : 0 ≤ ‖(x : E3) - ⟪(x : E3), u⟫ • u - ⟪(x : E3), v⟫ • v‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at hnn
  have hxu : ⟪u, (x : E3)⟫ = ⟪(x : E3), u⟫ := real_inner_comm _ _
  have hxv : ⟪v, (x : E3)⟫ = ⟪(x : E3), v⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h1, hu1, hv1, huv, hvu, hxu, hxv] at hnn
  nlinarith

private lemma norm_lincomb_unit {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ‖a • u + b • v‖ = 1 := by
  refine eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one ?_
  have hu1 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hv1 : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hu1, hv1, huv, hvu]
  nlinarith

/-- At `θ_o = 0`, `openCutSphericalCap u v θ_d 0` is empty. -/
theorem cutSphericalCap_eq_empty_of_zero {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {θ_d : ℝ} (hθ₀ : 0 ≤ θ_d) (hθπ : θ_d ≤ π) :
    openCutSphericalCap u v θ_d 0 = ∅ := by
  ext x
  simp only [mem_openCutSphericalCap_iff, sub_zero, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have hcos_nn : 0 ≤ cos (θ_d / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsin_nn : 0 ≤ sin (θ_d / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  rcases eq_or_lt_of_le hcos_nn with hcos0 | hcos_pos
  · have hsin1 : sin (θ_d / 2) = 1 := by nlinarith [sin_sq_add_cos_sq (θ_d / 2)]
    rw [← hcos0] at h1
    rw [← hcos0, hsin1, one_mul, zero_mul] at h2
    linarith
  · set p : E3 := cos (θ_d / 2) • u + sin (θ_d / 2) • v
    have hp : ‖p‖ = 1 :=
      norm_lincomb_unit hu hv huv _ _ (by linarith [sin_sq_add_cos_sq (θ_d / 2)])
    have hcs : ⟪(x : E3), p⟫ ≤ 1 := by
      simpa [norm_eq_of_mem_sphere x, hp] using real_inner_le_norm (x : E3) p
    have hinner : cos (θ_d / 2) * ⟪(x : E3), p⟫ =
        cos (θ_d / 2) ^ 2 * ⟪(x : E3), u⟫ + sin (θ_d / 2) * (cos (θ_d / 2) * ⟪(x : E3), v⟫) := by
      simp only [p, inner_add_right, real_inner_smul_right]; ring
    have hbound : cos (θ_d / 2) < cos (θ_d / 2) * ⟪(x : E3), p⟫ := by
      rcases eq_or_lt_of_le hsin_nn with hsin0 | hsin_pos
      · have hcos1 : cos (θ_d / 2) = 1 := by nlinarith [sin_sq_add_cos_sq (θ_d / 2)]
        rw [hcos1] at h1
        have : ⟪(x : E3), u⟫ ≤ 1 := by
          simpa [norm_eq_of_mem_sphere x, hu] using real_inner_le_norm (x : E3) u
        linarith
      · have := mul_lt_mul_of_pos_left h2 hsin_pos
        nlinarith [sin_sq_add_cos_sq (θ_d / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hcs hcos_nn]

/-- At `θ_o = θ_d`, `cutSphericalCap u v θ_d θ_d` coincides with the full closed spherical cap. -/
theorem cutSphericalCap_eq_cap_of_full {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {θ_d : ℝ} (hθ₀ : 0 ≤ θ_d) (hθπ : θ_d ≤ π) :
    cutSphericalCap u v θ_d θ_d = closedSphericalCap u (cos (θ_d / 2)) := by
  ext x
  rw [mem_cutSphericalCap_iff, mem_closedSphericalCap, show θ_d / 2 - θ_d = -(θ_d / 2) by ring,
    sin_neg, cos_neg]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
  have hcos_nn : 0 ≤ cos (θ_d / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsin_nn : 0 ≤ sin (θ_d / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hb := sq_inner_add_sq_inner_le_one hu hv huv x
  have hv_sq : ⟪(x : E3), v⟫ ^ 2 ≤ sin (θ_d / 2) ^ 2 := by nlinarith [sin_sq_add_cos_sq (θ_d / 2)]
  have hv_ge : -sin (θ_d / 2) ≤ ⟪(x : E3), v⟫ := (abs_le_of_sq_le_sq' hv_sq hsin_nn).1
  nlinarith [mul_le_mul_of_nonneg_left hv_ge hcos_nn]

/-- At `θ_o = θ_d`, `openCutSphericalCap u v θ_d θ_d` coincides with the full open spherical cap. -/
theorem openCutSphericalCap_eq_cap_of_full {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {θ_d : ℝ} (hθ₀ : 0 ≤ θ_d) (hθπ : θ_d ≤ π) :
    openCutSphericalCap u v θ_d θ_d = openSphericalCap u (cos (θ_d / 2)) := by
  ext x
  rw [mem_openCutSphericalCap_iff, mem_openSphericalCap,
    show θ_d / 2 - θ_d = -(θ_d / 2) by ring, sin_neg, cos_neg]
  refine ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, ?_⟩⟩
  have hcos_nn : 0 ≤ cos (θ_d / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hsin_nn : 0 ≤ sin (θ_d / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  rcases eq_or_lt_of_le hcos_nn with hcos0 | hcos_pos
  · have hsin1 : sin (θ_d / 2) = 1 := by nlinarith [sin_sq_add_cos_sq (θ_d / 2)]
    rw [← hcos0] at h1
    rw [← hcos0, hsin1]
    linarith
  · have hb := sq_inner_add_sq_inner_le_one hu hv huv x
    have hv_sq : ⟪(x : E3), v⟫ ^ 2 < sin (θ_d / 2) ^ 2 := by nlinarith [sin_sq_add_cos_sq (θ_d / 2)]
    have hv_gt : -sin (θ_d / 2) < ⟪(x : E3), v⟫ := by
      by_contra hle; push Not at hle
      nlinarith [sq_le_sq₀ hsin_nn (by linarith : 0 ≤ -⟪(x : E3), v⟫)]
    nlinarith [mul_lt_mul_of_pos_left hv_gt hcos_pos]

/-! ### Section 2: Exact Closed-Form Cut Spherical Cap Area -/

/-- Exact closed-form surface area of a cut spherical cap of radius `R_Sat`, cap dome angle `θ_d`,
and cut dome angle `θ_o`. -/
def exactCutCapArea (R_Sat θ_d θ_o : ℝ) : ℝ :=
  2 * R_Sat ^ 2 *
    (arccos (sin (θ_d / 2 - θ_o) / sin (θ_d / 2)) -
      cos (θ_d / 2) * arccos (tan (θ_d / 2 - θ_o) / tan (θ_d / 2)))

/-- Definitional unfolding of `exactCutCapArea`. -/
theorem exactCutCapArea_def (R_Sat θ_d θ_o : ℝ) :
    exactCutCapArea R_Sat θ_d θ_o =
      2 * R_Sat ^ 2 *
        (arccos (sin (θ_d / 2 - θ_o) / sin (θ_d / 2)) -
          cos (θ_d / 2) * arccos (tan (θ_d / 2 - θ_o) / tan (θ_d / 2))) := by
  rfl

/-- Radial scaling law for `exactCutCapArea`. -/
theorem exactCutCapArea_scale (R_Sat θ_d θ_o : ℝ) :
    exactCutCapArea R_Sat θ_d θ_o = R_Sat ^ 2 * exactCutCapArea 1 θ_d θ_o := by
  rw [exactCutCapArea_def, exactCutCapArea_def]; ring

/-- At `θ_o = 0`, `exactCutCapArea` vanishes for `0 ≤ θ_d ≤ π`. -/
theorem exactCutCapArea_zero (R_Sat : ℝ) {θ_d : ℝ} (hθ₀ : 0 ≤ θ_d) (hθπ : θ_d ≤ π) :
    exactCutCapArea R_Sat θ_d 0 = 0 := by
  rw [exactCutCapArea_def, sub_zero]
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos; · simp
  have hsin : sin (θ_d / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
  rw [div_self hsin, arccos_one, zero_sub]
  rcases eq_or_lt_of_le hθπ with rfl | hθ_lt; · simp
  have htan : tan (θ_d / 2) ≠ 0 :=
    (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).ne'
  rw [div_self htan, arccos_one]; ring

/-- At `θ_o = θ_d / 2`, `exactCutCapArea` equals half the cap area
`π * R_Sat ^ 2 * (1 - cos (θ_d / 2))`. -/
theorem exactCutCapArea_half (R_Sat θ_d : ℝ) :
    exactCutCapArea R_Sat θ_d (θ_d / 2) = π * R_Sat ^ 2 * (1 - cos (θ_d / 2)) := by
  rw [exactCutCapArea_def, sub_self, sin_zero, tan_zero, zero_div, zero_div, arccos_zero]; ring

/-- At `θ_o = θ_d`, `exactCutCapArea` equals the full cap area
`2π * R_Sat ^ 2 * (1 - cos (θ_d / 2))`. -/
theorem exactCutCapArea_full (R_Sat : ℝ) {θ_d : ℝ} (hθ₀ : 0 ≤ θ_d) (hθπ : θ_d ≤ π) :
    exactCutCapArea R_Sat θ_d θ_d = 2 * π * R_Sat ^ 2 * (1 - cos (θ_d / 2)) := by
  rw [exactCutCapArea_def, show θ_d / 2 - θ_d = -(θ_d / 2) by ring, sin_neg, tan_neg,
    neg_div, neg_div]
  rcases eq_or_lt_of_le hθ₀ with rfl | hθ_pos; · simp
  have hsin : sin (θ_d / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
  rw [div_self hsin, arccos_neg_one]
  rcases eq_or_lt_of_le hθπ with rfl | hθ_lt; · simp; ring
  have htan : tan (θ_d / 2) ≠ 0 :=
    (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)).ne'
  rw [div_self htan, arccos_neg_one]; ring

/-- Full-hemisphere specialization of `exactCutCapArea`. -/
theorem exactCutCapArea_hemisphere_full (R_Sat : ℝ) :
    exactCutCapArea R_Sat π π = 2 * π * R_Sat ^ 2 := by
  rw [exactCutCapArea_full R_Sat pi_pos.le le_rfl, cos_pi_div_two]; ring

/-- Hemisphere specialization of `exactCutCapArea` for `0 ≤ θ_o ≤ π`. -/
theorem exactCutCapArea_hemisphere (R_Sat : ℝ) {θ_o : ℝ} (h0 : 0 ≤ θ_o) (hπ : θ_o ≤ π) :
    exactCutCapArea R_Sat π θ_o = 2 * R_Sat ^ 2 * θ_o := by
  rw [exactCutCapArea_def, cos_pi_div_two, sin_pi_div_two, div_one, zero_mul, sub_zero,
    sin_pi_div_two_sub, arccos_cos h0 hπ]

/-- Complementary-cut additivity of `exactCutCapArea`. -/
theorem exactCutCapArea_add_complement (R_Sat θ_d θ_o : ℝ) :
    exactCutCapArea R_Sat θ_d θ_o + exactCutCapArea R_Sat θ_d (θ_d - θ_o) =
      2 * π * R_Sat ^ 2 * (1 - cos (θ_d / 2)) := by
  rw [exactCutCapArea_def, exactCutCapArea_def,
    show θ_d / 2 - (θ_d - θ_o) = -(θ_d / 2 - θ_o) by ring, sin_neg, tan_neg,
    neg_div, neg_div, arccos_neg, arccos_neg]
  ring

/-! ### Section 3: Exact Area Theorem via `Girard.lean` -/

private def eVec (i : Fin 3) : E3 := EuclideanSpace.single i 1
private def eSph (i : Fin 3) : sphere (0 : E3) 1 := ⟨eVec i, by simp [eVec]⟩

private lemma eVec_norm (i : Fin 3) : ‖eVec i‖ = 1 := by simp [eVec]
private lemma eVec_inner {i j : Fin 3} (hij : i ≠ j) : ⟪eVec i, eVec j⟫ = 0 := by
  simp [eVec, EuclideanSpace.inner_single_right, hij.symm]
private lemma eVec_inner_self (i : Fin 3) : ⟪eVec i, eVec i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, eVec_norm, one_pow]

private lemma exists_ortho_equiv_e2_e0 {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, e (eVec 2) = u ∧ e (eVec 0) = v := by
  let s : Set (Fin 3) := {0, 2}
  let w : Fin 3 → E3 := ![v, 0, u]
  have hon : Orthonormal ℝ (s.domRestrict w) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [w, hu, hv, huv, real_inner_comm u v ▸ huv]
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b.repr.symm, by simpa [eVec, w] using (b.repr_symm_single 2).trans (hb 2 (by simp [s])),
    by simpa [eVec, w] using (b.repr_symm_single 0).trans (hb 0 (by simp [s]))⟩

private lemma toSphere_fin3_ne_top (s : Set (sphere (0 : E3) 1)) :
    (volume : Measure E3).toSphere s ≠ ⊤ :=
  ((measure_mono (subset_univ s)).trans_lt (toSphere_volume_univ_fin3 ▸ ENNReal.ofReal_lt_top)).ne

private lemma toSphere_fin3_eq_mul_uniform (s : Set (sphere (0 : E3) 1)) :
    ((volume : Measure E3).toSphere s).toReal =
      4 * π * (TauCeti.Probability.uniformSphereMeasure E3).real s := by
  rw [Measure.real_def, TauCeti.Probability.uniformSphereMeasure_def, _root_.smul_apply,
    smul_eq_mul, toSphere_volume_univ_fin3, ENNReal.toReal_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
  field_simp

private lemma toSphere_closedCap_eq (ξ : sphere (0 : E3) 1) {r : ℝ} (hr : r ∈ Icc 0 π) :
    (volume : Measure E3).toSphere (closedSphericalCap (ξ : E3) (cos r)) =
      ENNReal.ofReal (2 * π * (1 - cos r)) := by
  have hr_eq : ((volume : Measure E3).toSphere (closedSphericalCap (ξ : E3) (cos r))).toReal =
      2 * π * (1 - cos r) := by
    rw [toSphere_fin3_eq_mul_uniform, uniformSphereMeasure_real_closedSphericalCap (by omega) ξ hr,
      sphereZonalNormConst_three, show (3 - 2 : ℕ) = 1 by rfl]
    simp [integral_sin]; ring
  rw [← ENNReal.ofReal_toReal (toSphere_fin3_ne_top _), hr_eq]

private lemma toSphere_measure_eq_of_sdiff_null {s t : Set (sphere (0 : E3) 1)} (hsub : t ⊆ s)
    (hnull : (volume : Measure E3).toSphere (s \ t) = 0) :
    (volume : Measure E3).toSphere s = (volume : Measure E3).toSphere t := by
  refine le_antisymm ?_ (measure_mono hsub)
  calc (volume : Measure E3).toSphere s
      = (volume : Measure E3).toSphere (t ∪ (s \ t)) := by rw [union_sdiff_cancel hsub]
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [hnull, add_zero]

private lemma toSphere_inner_eq_const_zero (ξ : sphere (0 : E3) 1) {r : ℝ} (hr : r ∈ Icc 0 π) :
    (volume : Measure E3).toSphere {x : sphere (0 : E3) 1 | ⟪(x : E3), (ξ : E3)⟫ = cos r} = 0 := by
  have hmem : ∀ ε > 0, ((volume : Measure E3).toSphere
      {x : sphere (0 : E3) 1 | ⟪(x : E3), (ξ : E3)⟫ = cos r}).toReal ≤ ε := by
    intro ε hε
    have hsing : ∀ p : sphere (0 : E3) 1, (volume : Measure E3).toSphere {p} = 0 := fun p ↦ by
      have hcap := toSphere_closedCap_eq p ⟨le_rfl, pi_pos.le⟩
      rw [cos_zero, closedSphericalCap_one, sub_self, mul_zero, ENNReal.ofReal_zero] at hcap
      exact hcap
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · have hsub : {x : sphere (0 : E3) 1 | ⟪(x : E3), (ξ : E3)⟫ = cos 0} ⊆ {ξ} := fun x hx ↦ by
        rw [mem_ofPred_eq, cos_zero] at hx
        exact mem_singleton_iff.2 (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
          (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere ξ)).1 hx))
      rw [measure_mono_null hsub (hsing ξ), ENNReal.toReal_zero]; exact hε.le
    rcases eq_or_lt_of_le hr.2 with rfl | hrπ
    · have hsub : {x : sphere (0 : E3) 1 | ⟪(x : E3), (ξ : E3)⟫ = cos π} ⊆ {-ξ} := fun x hx ↦ by
        rw [mem_ofPred_eq, cos_pi] at hx
        have hx' : ⟪(x : E3), (-ξ : sphere (0 : E3) 1)⟫ = 1 := by
          simp only [coe_neg_sphere, inner_neg_right, hx, neg_neg]
        exact mem_singleton_iff.2 (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
          (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere (-ξ))).1 hx'))
      rw [measure_mono_null hsub (hsing (-ξ)), ENNReal.toReal_zero]; exact hε.le
    obtain ⟨n, hn⟩ := exists_nat_gt (max (4 * π / ε) (max (1 / r) (1 / (π - r))))
    have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hn
    set δ : ℝ := 1 / (n : ℝ)
    have hδ_r : δ < r := by
      have := (div_lt_iff₀ hr0).1 (lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hn)
      rw [div_lt_iff₀ hn_pos]; linarith
    have hδ_π : δ < π - r := by
      have := (div_lt_iff₀ (sub_pos.2 hrπ)).1
        (lt_of_le_of_lt (le_max_of_le_right (le_max_right _ _)) hn)
      rw [div_lt_iff₀ hn_pos]; linarith
    have hA_mem : r + δ ∈ Icc 0 π := ⟨by linarith [one_div_pos.2 hn_pos], by linarith⟩
    have hB_mem : r - δ ∈ Icc 0 π := ⟨by linarith, by linarith [one_div_pos.2 hn_pos]⟩
    let A := closedSphericalCap (ξ : E3) (cos (r + δ))
    let B := closedSphericalCap (ξ : E3) (cos (r - δ))
    have hBA : B ⊆ A := closedSphericalCap_anti (ξ : E3)
      (strictAntiOn_cos.antitoneOn hB_mem hA_mem (by linarith [one_div_pos.2 hn_pos]))
    have hsub : {x : sphere (0 : E3) 1 | ⟪(x : E3), (ξ : E3)⟫ = cos r} ⊆ A \ B := fun x hx ↦ by
      rw [mem_ofPred_eq] at hx
      refine ⟨mem_closedSphericalCap.2
        (hx ▸ strictAntiOn_cos.antitoneOn hr hA_mem (by linarith [one_div_pos.2 hn_pos])), ?_⟩
      intro hxB; rw [mem_closedSphericalCap, hx] at hxB
      exact not_le_of_gt (strictAntiOn_cos hB_mem hr (by linarith [one_div_pos.2 hn_pos])) hxB
    have hle := ENNReal.toReal_mono (toSphere_fin3_ne_top _) (measure_mono hsub)
    rw [measure_sdiff hBA (isClosed_closedSphericalCap _ _).nullMeasurableSet
        (toSphere_fin3_ne_top B),
      ENNReal.toReal_sub_of_le (measure_mono hBA) (toSphere_fin3_ne_top _),
      toSphere_closedCap_eq ξ hA_mem, toSphere_closedCap_eq ξ hB_mem,
      ENNReal.toReal_ofReal (by nlinarith [pi_pos, cos_le_one (r + δ)]),
      ENNReal.toReal_ofReal (by nlinarith [pi_pos, cos_le_one (r - δ)])] at hle
    have hlip : cos (r - δ) - cos (r + δ) ≤ 2 * δ := by
      have h1 := abs_cos_sub_cos_le (r - δ) (r + δ)
      rw [show r - δ - (r + δ) = -(2 * δ) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * δ)] at h1
      exact (le_abs_self _).trans h1
    have h4 : 4 * π * δ < ε := by
      have := (div_lt_iff₀ hε).1 (lt_of_le_of_lt (le_max_left _ _) hn)
      dsimp only [δ]; rw [← mul_div_assoc, div_lt_iff₀ hn_pos]; linarith
    nlinarith [pi_pos]
  have hz : ((volume : Measure E3).toSphere
      {x : sphere (0 : E3) 1 | ⟪(x : E3), (ξ : E3)⟫ = cos r}).toReal = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hmem ε hε) ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal (toSphere_fin3_ne_top _), hz, ENNReal.ofReal_zero]

private lemma toSphere_openCap_eq (ξ : sphere (0 : E3) 1) {r : ℝ} (hr : r ∈ Icc 0 π) :
    (volume : Measure E3).toSphere (openSphericalCap (ξ : E3) (cos r)) =
      ENNReal.ofReal (2 * π * (1 - cos r)) := by
  have hdiff : closedSphericalCap (ξ : E3) (cos r) \ openSphericalCap (ξ : E3) (cos r) ⊆
      {x : sphere (0 : E3) 1 | ⟪(x : E3), (ξ : E3)⟫ = cos r} := fun x ⟨hc, ho⟩ ↦
    le_antisymm (not_lt.1 (mem_openSphericalCap.not.1 ho)) (mem_closedSphericalCap.1 hc)
  rw [← toSphere_measure_eq_of_sdiff_null (openSphericalCap_subset_closedSphericalCap _ _)
      (measure_mono_null hdiff (toSphere_inner_eq_const_zero ξ hr)),
    toSphere_closedCap_eq ξ hr]

private lemma toSphere_cut_eq_open {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) {θ_d : ℝ} (hθ₀ : 0 ≤ θ_d) (hθπ : θ_d ≤ π) (θ_o : ℝ) :
    (volume : Measure E3).toSphere (cutSphericalCap u v θ_d θ_o) =
      (volume : Measure E3).toSphere (openCutSphericalCap u v θ_d θ_o) := by
  let n : E3 := cos (θ_d / 2 - θ_o) • v - sin (θ_d / 2 - θ_o) • u
  have hn_norm : ‖n‖ = 1 := by
    simpa [n, sub_eq_add_neg, neg_smul] using norm_lincomb_unit hv hu
      (by rw [real_inner_comm, huv]) (cos (θ_d / 2 - θ_o)) (-sin (θ_d / 2 - θ_o))
      (by linarith [sin_sq_add_cos_sq (θ_d / 2 - θ_o)])
  have hdiff : cutSphericalCap u v θ_d θ_o \ openCutSphericalCap u v θ_d θ_o ⊆
      {x : sphere (0 : E3) 1 | ⟪(x : E3), u⟫ = cos (θ_d / 2)} ∪
        {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := fun x ⟨hc, ho⟩ ↦ by
    rw [cutSphericalCap_def, mem_inter_iff, mem_closedSphericalCap, mem_closedHemisphere] at hc
    rw [openCutSphericalCap_def, mem_inter_iff, mem_openSphericalCap, mem_openHemisphere,
      not_and, not_lt] at ho
    by_cases h1 : cos (θ_d / 2) < ⟪(x : E3), u⟫
    · exact Or.inr (le_antisymm (ho h1) hc.2)
    · exact Or.inl (le_antisymm (not_lt.1 h1) hc.1)
  refine toSphere_measure_eq_of_sdiff_null (openCutSphericalCap_subset_cutSphericalCap _ _ _ _) ?_
  refine le_antisymm ((measure_mono hdiff).trans ((measure_union_le _ _).trans ?_)) (by positivity)
  rw [toSphere_inner_eq_const_zero ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ ⟨by linarith, by linarith⟩,
    toSphere_volume_greatCircle_eq_zero (norm_ne_zero_iff.1 (hn_norm ▸ one_ne_zero)), zero_add]

private def rotZFun (θ : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2
    ![cos θ * x.ofLp 0 - sin θ * x.ofLp 1,
      sin θ * x.ofLp 0 + cos θ * x.ofLp 1, x.ofLp 2]

private def rotZ (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotZFun θ
  map_add' x y := by ext i; fin_cases i <;> simp [rotZFun] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [rotZFun] <;> ring
  invFun := rotZFun (-θ)
  left_inv x := by
    ext i; fin_cases i
    · simp [rotZFun]; linear_combination x.ofLp 0 * sin_sq_add_cos_sq θ
    · simp [rotZFun]; linear_combination x.ofLp 1 * sin_sq_add_cos_sq θ
    · simp [rotZFun]
  right_inv x := by
    ext i; fin_cases i
    · simp [rotZFun]; linear_combination x.ofLp 0 * sin_sq_add_cos_sq θ
    · simp [rotZFun]; linear_combination x.ofLp 1 * sin_sq_add_cos_sq θ
    · simp [rotZFun]
  norm_map' x := by
    change ‖rotZFun θ x‖ = ‖x‖
    refine eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotZFun,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * sin_sq_add_cos_sq θ

private def reflCoord (k : Fin 3) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 fun i ↦ if i = k then -x.ofLp i else x.ofLp i
  map_add' x y := by ext i; by_cases h : i = k <;> simp [h]; ring
  map_smul' c x := by ext i; by_cases h : i = k <;> simp [h]
  invFun x := WithLp.toLp 2 fun i ↦ if i = k then -x.ofLp i else x.ofLp i
  left_inv x := by ext i; by_cases h : i = k <;> simp [h]
  right_inv x := by ext i; by_cases h : i = k <;> simp [h]
  norm_map' x := eq_of_sq_eq_nonneg (norm_nonneg _) (norm_nonneg _) <| by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = k <;> simp [h]

private def sectorNormal (φ : ℝ) : E3 := WithLp.toLp 2 ![sin φ, -cos φ, 0]

private lemma sectorNormal_ne_zero (φ : ℝ) : sectorNormal φ ≠ 0 := fun h ↦ by
  have h0 : sin φ = 0 := by simpa [sectorNormal] using congrArg (fun v : E3 ↦ v.ofLp 0) h
  have h1 : cos φ = 0 := by simpa [sectorNormal] using congrArg (fun v : E3 ↦ v.ofLp 1) h
  nlinarith [sin_sq_add_cos_sq φ]

private def stdSector (a b : ℝ) : Set (sphere (0 : E3) 1) :=
  sphericalLune (-sectorNormal a) (sectorNormal b)

private lemma image_sphereEquiv_openCap (e : E3 ≃ₗᵢ[ℝ] E3) (a : E3) (t : ℝ) :
    e.sphereEquiv 1 '' openSphericalCap a t = openSphericalCap (e a) t := by
  ext y; simp only [mem_image, mem_openSphericalCap]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, fun hy ↦ ⟨e.symm.sphereEquiv 1 y,
    by simpa [LinearIsometryEquiv.inner_map_eq_flip] using hy, Subtype.ext (by simp)⟩⟩

private lemma image_sphereEquiv_openHemisphere (e : E3 ≃ₗᵢ[ℝ] E3) (a : E3) :
    e.sphereEquiv 1 '' openHemisphere a = openHemisphere (e a) := by
  rw [openHemisphere_def, openHemisphere_def]; exact image_sphereEquiv_openCap e a 0

private lemma image_sphereEquiv_stdSector_cap (θ a b t : ℝ) :
    (rotZ θ).sphereEquiv 1 '' (stdSector a b ∩ openSphericalCap (eVec 2) t) =
      stdSector (a + θ) (b + θ) ∩ openSphericalCap (eVec 2) t := by
  have hr2 : rotZ θ (eVec 2) = eVec 2 := by
    ext i; fin_cases i <;> simp [rotZ, rotZFun, eVec, EuclideanSpace.single]
  have hrs : ∀ φ, rotZ θ (sectorNormal φ) = sectorNormal (φ + θ) := fun φ ↦ by
    ext i; fin_cases i <;> simp [rotZ, rotZFun, sectorNormal, sin_add, cos_add] <;> ring
  rw [Set.image_inter (rotZ θ |>.sphereEquiv 1).injective, stdSector,
    image_sphereEquiv_sphericalLune, map_neg, hrs, hrs, image_sphereEquiv_openCap, hr2]
  rfl

private lemma toSphere_split_by_normal {s : Set (sphere (0 : E3) 1)}
    (hs : MeasurableSet s) {n : E3} (hn : n ≠ 0) :
    ((volume : Measure E3).toSphere s).toReal =
      ((volume : Measure E3).toSphere (s ∩ openHemisphere n)).toReal +
        ((volume : Measure E3).toSphere (s ∩ openHemisphere (-n))).toReal := by
  have hdisj : Disjoint (s ∩ openHemisphere n) (s ∩ openHemisphere (-n)) :=
    ((disjoint_openHemisphere_closedHemisphere_neg n).mono_right
      (openHemisphere_def (-n) ▸ closedHemisphere_def (-n) ▸
        openSphericalCap_subset_closedSphericalCap (-n) 0)).mono
      inter_subset_right inter_subset_right
  have hdiff : s \ (s ∩ openHemisphere n ∪ s ∩ openHemisphere (-n)) ⊆
      {x : sphere (0 : E3) 1 | ⟪(x : E3), n⟫ = 0} := fun x ⟨hxs, hnot⟩ ↦ by
    simp only [mem_union, mem_inter_iff, mem_openHemisphere, inner_neg_right,
      not_or, not_and, neg_pos] at hnot
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot.2 hxs hlt
    · exact hnot.1 hxs hgt
  rw [toSphere_measure_eq_of_sdiff_null (union_subset inter_subset_left inter_subset_left)
      (measure_mono_null hdiff (toSphere_volume_greatCircle_eq_zero hn)),
    measure_union hdisj (hs.inter (isOpen_openHemisphere (-n)).measurableSet),
    ENNReal.toReal_add (toSphere_fin3_ne_top _) (toSphere_fin3_ne_top _)]

private lemma toSphere_openCap_half {n : E3} (hn : ‖n‖ = 1) (hne2 : ⟪n, eVec 2⟫ = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π) :
    (volume : Measure E3).toSphere (openSphericalCap (eVec 2) (cos α) ∩ openHemisphere n) =
      ENNReal.ofReal (π * (1 - cos α)) := by
  obtain ⟨e, he2, he0⟩ := exists_ortho_equiv_e2_e0 (eVec_norm 2) hn (by rw [real_inner_comm, hne2])
  have hsplit := toSphere_split_by_normal (isOpen_openSphericalCap (eVec 2) (cos α)).measurableSet
    (norm_ne_zero_iff.1 (hn ▸ one_ne_zero))
  have hr2 : reflCoord 0 (eVec 2) = eVec 2 := by
    ext i; fin_cases i <;> simp [reflCoord, eVec, EuclideanSpace.single]
  have hr0 : reflCoord 0 (eVec 0) = -eVec 0 := by
    ext i; fin_cases i <;> simp [reflCoord, eVec, EuclideanSpace.single]
  have heq : (volume : Measure E3).toSphere
      (openSphericalCap (eVec 2) (cos α) ∩ openHemisphere n) =
      (volume : Measure E3).toSphere
        (openSphericalCap (eVec 2) (cos α) ∩ openHemisphere (-n)) := by
    have h1 : e.sphereEquiv 1 ''
        (openSphericalCap (eVec 2) (cos α) ∩ openHemisphere (eVec 0)) =
        openSphericalCap (eVec 2) (cos α) ∩ openHemisphere n := by
      rw [Set.image_inter (e.sphereEquiv 1).injective, image_sphereEquiv_openCap,
        image_sphereEquiv_openHemisphere, he2, he0]
    have h2 : e.sphereEquiv 1 ''
        (openSphericalCap (eVec 2) (cos α) ∩ openHemisphere (-eVec 0)) =
        openSphericalCap (eVec 2) (cos α) ∩ openHemisphere (-n) := by
      rw [Set.image_inter (e.sphereEquiv 1).injective, image_sphereEquiv_openCap,
        image_sphereEquiv_openHemisphere, he2, map_neg, he0]
    have h3 : (reflCoord 0).sphereEquiv 1 ''
        (openSphericalCap (eVec 2) (cos α) ∩ openHemisphere (eVec 0)) =
        openSphericalCap (eVec 2) (cos α) ∩ openHemisphere (-eVec 0) := by
      rw [Set.image_inter (reflCoord 0 |>.sphereEquiv 1).injective, image_sphereEquiv_openCap,
        image_sphereEquiv_openHemisphere, hr2, hr0]
    rw [← h1, ← h2, toSphere_volume_image_sphereEquiv, toSphere_volume_image_sphereEquiv, ← h3,
      toSphere_volume_image_sphereEquiv]
  have hcap := toSphere_openCap_eq (eSph 2) ⟨hα0, hαπ⟩
  change (volume : Measure E3).toSphere (openSphericalCap (eVec 2) (cos α)) = _ at hcap
  rw [heq, hcap, ENNReal.toReal_ofReal (by nlinarith [pi_pos, cos_le_one α])] at hsplit
  rw [← ENNReal.ofReal_toReal (toSphere_fin3_ne_top _), heq]
  exact congrArg ENNReal.ofReal (by linarith)

private lemma toSphere_stdSector_cap_add {a b c t : ℝ} (hab : a < b) (hbc : b < c)
    (hac : c - a ≤ π) :
    (volume : Measure E3).toSphere (stdSector a c ∩ openSphericalCap (eVec 2) t) =
      (volume : Measure E3).toSphere (stdSector a b ∩ openSphericalCap (eVec 2) t) +
        (volume : Measure E3).toSphere (stdSector b c ∩ openSphericalCap (eVec 2) t) := by
  have hsab : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsbc : 0 < sin (c - b) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsac : 0 ≤ sin (c - a) := sin_nonneg_of_nonneg_of_le_pi (by linarith) hac
  have hrel : sin (c - a) • sectorNormal b =
      sin (c - b) • sectorNormal a + sin (b - a) • sectorNormal c := by
    ext i; fin_cases i <;> simp [sectorNormal, sin_sub] <;> ring
  have hinner : ∀ x : sphere (0 : E3) 1, sin (c - a) * ⟪(x : E3), sectorNormal b⟫ =
      sin (c - b) * ⟪(x : E3), sectorNormal a⟫ +
        sin (b - a) * ⟪(x : E3), sectorNormal c⟫ := fun x ↦ by
    simpa [inner_add_right, real_inner_smul_right] using congrArg (fun v : E3 ↦ ⟪(x : E3), v⟫) hrel
  let C := openSphericalCap (eVec 2) t
  have hsub1 : stdSector a b ∩ C ⊆ stdSector a c ∩ C := fun x ⟨hx, hxc⟩ ↦ by
    simp only [stdSector, mem_inter_iff, mem_sphericalLune_iff, inner_neg_right] at hx ⊢
    exact ⟨⟨hx.1, by nlinarith [hinner x]⟩, hxc⟩
  have hsub2 : stdSector b c ∩ C ⊆ stdSector a c ∩ C := fun x ⟨hx, hxc⟩ ↦ by
    simp only [stdSector, mem_inter_iff, mem_sphericalLune_iff, inner_neg_right] at hx ⊢
    exact ⟨⟨by nlinarith [hinner x], hx.2⟩, hxc⟩
  have hdisj : Disjoint (stdSector a b ∩ C) (stdSector b c ∩ C) :=
    Set.disjoint_left.2 fun x h1 h2 ↦ by
      simp only [mem_inter_iff, stdSector, mem_sphericalLune_iff, inner_neg_right] at h1 h2
      linarith
  have hdiff : (stdSector a c ∩ C) \ ((stdSector a b ∩ C) ∪ (stdSector b c ∩ C)) ⊆
      {x : sphere (0 : E3) 1 | ⟪(x : E3), sectorNormal b⟫ = 0} := fun x ⟨⟨hac_x, hxc⟩, hnot⟩ ↦ by
    simp only [mem_union, mem_inter_iff, not_or, not_and, stdSector, mem_sphericalLune_iff,
      inner_neg_right] at hac_x hnot
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot.2 ⟨by linarith, hac_x.2⟩ hxc
    · exact hnot.1 ⟨hac_x.1, hgt⟩ hxc
  rw [toSphere_measure_eq_of_sdiff_null (union_subset hsub1 hsub2)
      (measure_mono_null hdiff (toSphere_volume_greatCircle_eq_zero (sectorNormal_ne_zero b))),
    measure_union hdisj
      ((measurableSet_sphericalLune _ _).inter (isOpen_openSphericalCap _ _).measurableSet)]

private lemma toSphere_stdSector_zero_cap {α t : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π)
    (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    (volume : Measure E3).toSphere (stdSector 0 t ∩ openSphericalCap (eVec 2) (cos α)) =
      ENNReal.ofReal (t * (1 - cos α)) := by
  let C := openSphericalCap (eVec 2) (cos α)
  let f : ℝ → ℝ := fun u ↦ ((volume : Measure E3).toSphere (stdSector 0 u ∩ C)).toReal
  have hf0 : f 0 = 0 := by
    simp [f, stdSector, sphericalLune_comm (-sectorNormal 0), sphericalLune_neg_right]
  have hfpi : f π = π * (1 - cos α) := by
    have hsec : sectorNormal π = -sectorNormal 0 := by ext i; fin_cases i <;> simp [sectorNormal]
    have h1 : stdSector 0 π = openHemisphere (-sectorNormal 0) := by
      rw [stdSector, hsec, sphericalLune_self]
    have hn : ‖-sectorNormal 0‖ = 1 := eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one <| by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sectorNormal]
    have hne : ⟪-sectorNormal 0, eVec 2⟫ = 0 := by
      rw [PiLp.inner_apply]; simp [sectorNormal, eVec]
    simp only [f, h1, inter_comm (openHemisphere _)]
    rw [toSphere_openCap_half hn hne hα0 hαπ,
      ENNReal.toReal_ofReal (by nlinarith [pi_pos, cos_le_one α])]
  have hf_add : ∀ {s u : ℝ}, 0 ≤ s → 0 ≤ u → s + u ≤ π → f (s + u) = f s + f u := by
    intro s u hs hu hsu
    rcases eq_or_lt_of_le hs with rfl | hs'; · simp [hf0]
    rcases eq_or_lt_of_le hu with rfl | hu'; · simp [hf0]
    have himg : (rotZ s).sphereEquiv 1 '' (stdSector 0 u ∩ C) = stdSector s (s + u) ∩ C := by
      simpa [zero_add, add_comm] using image_sphereEquiv_stdSector_cap s 0 u (cos α)
    dsimp only [f]
    rw [toSphere_stdSector_cap_add hs' (by linarith : s < s + u) (by linarith), ← himg,
      toSphere_volume_image_sphereEquiv,
      ENNReal.toReal_add (toSphere_fin3_ne_top _) (toSphere_fin3_ne_top _)]
  have hf_mono : ∀ {s u : ℝ}, 0 ≤ s → s ≤ u → u ≤ π → f s ≤ f u := by
    intro s u hs hsu hu
    have h := hf_add hs (sub_nonneg.2 hsu) (by linarith)
    rw [add_sub_cancel] at h
    linarith [ENNReal.toReal_nonneg (a := (volume : Measure E3).toSphere (stdSector 0 (u - s) ∩ C))]
  have hf_nat : ∀ (n k : ℕ), 0 < n → k ≤ n → f ((k : ℝ) * (π / n)) = (k : ℝ) * f (π / n) := by
    intro n k hn hk
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      have hstep : ((k + 1 : ℕ) : ℝ) * (π / n) = (k : ℝ) * (π / n) + π / n := by push_cast; ring
      have hle_pi : (k : ℝ) * (π / n) + π / n ≤ π := by
        rw [← hstep, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 hn)]
        nlinarith [pi_pos, show ((k + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.2 hk]
      rw [hstep, hf_add (by positivity) (by positivity) hle_pi, ih (Nat.le_of_succ_le hk)]
      push_cast; ring
  have hf_rat : ∀ (n k : ℕ), 0 < n → k ≤ n →
      f ((k : ℝ) * (π / n)) = ((k : ℝ) * (π / n)) * (1 - cos α) := fun n k hn hk ↦ by
    have h := hf_nat n n hn le_rfl
    rw [mul_div_cancel₀ _ (Nat.cast_pos.2 hn).ne', hfpi] at h
    rw [hf_nat n k hn hk, show f (π / n) = (π / n) * (1 - cos α) by field_simp at h ⊢; linarith]
    ring
  have hf_eq : f t = t * (1 - cos α) := by
    by_contra hne
    have hpos : 0 < |f t - t * (1 - cos α)| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / |f t - t * (1 - cos α)|)
    have hnR : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hn_pos : 0 < n := Nat.cast_pos.1 hnR
    let k := ⌊(n : ℝ) * t / π⌋₊
    have hkn : k ≤ n := Nat.floor_le_of_le <| (div_le_iff₀ pi_pos).2 (by nlinarith [pi_pos])
    have hk_le : (k : ℝ) * (π / n) ≤ t := by
      have := (le_div_iff₀ pi_pos).1 (Nat.floor_le (a := (n : ℝ) * t / π) (by positivity))
      rw [← mul_div_assoc, div_le_iff₀ hnR]; linarith
    have hlt_k1 : t < ((k + 1 : ℕ) : ℝ) * (π / n) := by
      have := (div_lt_iff₀ pi_pos).1 (Nat.lt_floor_add_one ((n : ℝ) * t / π))
      push_cast; rw [← mul_div_assoc, lt_div_iff₀ hnR]; linarith
    have h1c_nn : 0 ≤ 1 - cos α := sub_nonneg.2 (cos_le_one α)
    have h1c_le : 1 - cos α ≤ 2 := by linarith [neg_one_le_cos α]
    have hlo : ((k : ℝ) * (π / n)) * (1 - cos α) ≤ f t :=
      hf_rat n k hn_pos hkn ▸ hf_mono (by positivity) hk_le htπ
    have hhi : f t ≤ (((k + 1 : ℕ) : ℝ) * (π / n)) * (1 - cos α) := by
      by_cases hk1 : k + 1 ≤ n
      · rw [← hf_rat n (k + 1) hn_pos hk1]
        refine hf_mono ht0 hlt_k1.le ?_
        rw [← mul_div_assoc, div_le_iff₀ hnR]
        nlinarith [pi_pos, show ((k + 1 : ℕ) : ℝ) ≤ n from Nat.cast_le.2 hk1]
      · have hk1' : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_not_ge hk1
        have hpi_le : π ≤ ((k + 1 : ℕ) : ℝ) * (π / n) := by
          rw [← mul_div_assoc, le_div_iff₀ hnR]; nlinarith [pi_pos]
        have := mul_le_mul_of_nonneg_right hpi_le h1c_nn
        linarith [hfpi ▸ hf_mono ht0 htπ le_rfl]
    have hdiff : |f t - t * (1 - cos α)| ≤ 2 * (π / n) := by
      rw [abs_le]; push_cast at hlt_k1 hhi; constructor <;> nlinarith
    have hlt : 2 * (π / n) < |f t - t * (1 - cos α)| := by
      rw [div_lt_iff₀ hpos] at hn; rw [← mul_div_assoc, div_lt_iff₀ hnR]; linarith
    linarith
  rw [← ENNReal.ofReal_toReal (toSphere_fin3_ne_top _)]
  exact congrArg ENNReal.ofReal hf_eq

private lemma toSphere_stdSector_symm_cap {α ψ₀ : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ π)
    (hψ0 : 0 ≤ ψ₀) (hψπ : ψ₀ ≤ π / 2) :
    (volume : Measure E3).toSphere (stdSector (-ψ₀) ψ₀ ∩ openSphericalCap (eVec 2) (cos α)) =
      ENNReal.ofReal (2 * ψ₀ * (1 - cos α)) := by
  have himg : (rotZ (-ψ₀)).sphereEquiv 1 ''
      (stdSector 0 (2 * ψ₀) ∩ openSphericalCap (eVec 2) (cos α)) =
      stdSector (-ψ₀) ψ₀ ∩ openSphericalCap (eVec 2) (cos α) := by
    simpa [zero_add, show 2 * ψ₀ + -ψ₀ = ψ₀ by ring] using
      image_sphereEquiv_stdSector_cap (-ψ₀) 0 (2 * ψ₀) (cos α)
  rw [← himg, toSphere_volume_image_sphereEquiv,
    toSphere_stdSector_zero_cap hα0 hαπ (by linarith) (by linarith)]

private lemma toSphere_openCutCap_acute {α β : ℝ} (hβ0 : 0 < β) (hβα : β < α) (hα : α < π / 2) :
    (volume : Measure E3).toSphere (openCutSphericalCap (eVec 2) (eVec 0) (2 * α) (α - β)) =
      ENNReal.ofReal (exactCutCapArea 1 (2 * α) (α - β)) ∧
      0 ≤ exactCutCapArea 1 (2 * α) (α - β) := by
  have hα0 : 0 < α := lt_trans hβ0 hβα
  have hβπ : β < π / 2 := lt_trans hβα hα
  have hsα : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  have hcα : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα⟩
  have hsβ : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ0 (by linarith [pi_pos])
  have hcβ : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hβπ⟩
  have htα : 0 < tan α := tan_pos_of_pos_of_lt_pi_div_two hα0 hα
  have htβ : 0 < tan β := tan_pos_of_pos_of_lt_pi_div_two hβ0 hβπ
  have ht_lt : tan β < tan α :=
    strictMonoOn_tan ⟨by linarith [pi_pos], hβπ⟩ ⟨by linarith [pi_pos], hα⟩ hβα
  have hs_lt : sin β < sin α :=
    strictMonoOn_sin ⟨by linarith [pi_pos], hβπ.le⟩ ⟨by linarith [pi_pos], hα.le⟩ hβα
  have ht_mem : tan β / tan α ∈ Ioo 0 1 := ⟨div_pos htβ htα, (div_lt_one htα).2 ht_lt⟩
  have hs_mem : sin β / sin α ∈ Ioo 0 1 := ⟨div_pos hsβ hsα, (div_lt_one hsα).2 hs_lt⟩
  set ψ₀ : ℝ := arccos (tan β / tan α)
  have hψ_pos : 0 < ψ₀ :=
    arccos_one ▸ strictAntiOn_arccos ⟨by linarith [ht_mem.1], ht_mem.2.le⟩
      ⟨by norm_num, le_rfl⟩ ht_mem.2
  have hψ_lt : ψ₀ < π / 2 :=
    arccos_zero ▸ strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
      ⟨by linarith [ht_mem.1], ht_mem.2.le⟩ ht_mem.1
  have hcψ : cos ψ₀ = tan β / tan α := cos_arccos (by linarith [ht_mem.1]) ht_mem.2.le
  have hsψ_pos : 0 < sin ψ₀ := sin_pos_of_pos_of_lt_pi hψ_pos (by linarith [pi_pos])
  have hcψ_pos : 0 < cos ψ₀ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hψ_lt⟩
  have hsψ_eq : sin ψ₀ * (sin α * cos β) = √(sin α ^ 2 - sin β ^ 2) := by
    refine eq_of_sq_eq_nonneg (by positivity) (sqrt_nonneg _) ?_
    rw [mul_pow, mul_pow, sq_sqrt (by nlinarith),
      show sin ψ₀ ^ 2 = 1 - cos ψ₀ ^ 2 by linarith [sin_sq_add_cos_sq ψ₀],
      hcψ, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    field_simp [hcα.ne', hcβ.ne', hsα.ne']
    linear_combination sin α ^ 2 * sin_sq_add_cos_sq β - sin β ^ 2 * sin_sq_add_cos_sq α
  set px : ℝ := sin α * cos ψ₀
  set py : ℝ := sin α * sin ψ₀
  set pz : ℝ := cos α
  have hpx_eq : px = cos α * tan β := by
    dsimp only [px]; rw [hcψ, tan_eq_sin_div_cos, tan_eq_sin_div_cos]; field_simp [hcα.ne', hcβ.ne']
  have hpx_pos : 0 < px := mul_pos hsα hcψ_pos
  have hpy_pos : 0 < py := mul_pos hsα hsψ_pos
  have hp_norm : px ^ 2 + py ^ 2 + pz ^ 2 = 1 := by
    dsimp only [px, py, pz]
    linear_combination sin α ^ 2 * sin_sq_add_cos_sq ψ₀ + sin_sq_add_cos_sq α
  let Ppos : sphere (0 : E3) 1 := ⟨WithLp.toLp 2 ![px, py, pz], mem_sphere_zero_iff_norm.2 <|
    eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one <| by
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hp_norm⟩
  let Pneg : sphere (0 : E3) 1 := ⟨WithLp.toLp 2 ![px, -py, pz], mem_sphere_zero_iff_norm.2 <|
    eq_of_sq_eq_nonneg (norm_nonneg _) zero_le_one <| by
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hp_norm⟩
  have hli : LinearIndependent ℝ ![(eSph 2).1, Ppos.1, Pneg.1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 1 * px + g 2 * px = 0 := by
      simpa [eSph, eVec, Ppos, Pneg, Fin.sum_univ_three, EuclideanSpace.single] using
        congrArg (fun v : E3 ↦ v.ofLp 0) hg
    have h1 : g 1 * py + g 2 * (-py) = 0 := by
      simpa [eSph, eVec, Ppos, Pneg, Fin.sum_univ_three, EuclideanSpace.single] using
        congrArg (fun v : E3 ↦ v.ofLp 1) hg
    have h2 : g 0 + g 1 * pz + g 2 * pz = 0 := by
      simpa [eSph, eVec, Ppos, Pneg, Fin.sum_univ_three, EuclideanSpace.single] using
        congrArg (fun v : E3 ↦ v.ofLp 2) hg
    have hsum : (g 1 + g 2) * px = 0 := by linarith
    have hdiff : (g 1 - g 2) * py = 0 := by linarith
    have hg12 : g 1 + g 2 = 0 := (mul_eq_zero.1 hsum).resolve_right hpx_pos.ne'
    have hg1m2 : g 1 - g 2 = 0 := (mul_eq_zero.1 hdiff).resolve_right hpy_pos.ne'
    have hg1 : g 1 = 0 := by linarith
    have hg2 : g 2 = 0 := by linarith
    have hg0 : g 0 = 0 := by rw [hg1, hg2] at h2; linarith
    intro i; fin_cases i <;> assumption
  let n : E3 := cos β • eVec 0 - sin β • eVec 2
  have hn_vec : n = WithLp.toLp 2 ![cos β, 0, -sin β] := by
    ext i; fin_cases i <;> simp [n, eVec, EuclideanSpace.single]
  have hn_ne : n ≠ 0 := fun h0 ↦ by
    have : cos β = 0 := by simpa [hn_vec] using congrArg (fun v : E3 ↦ v.ofLp 0) h0
    linarith
  have htri_eq : sphericalTriangle (eSph 2) Ppos Pneg =
      stdSector (-ψ₀) ψ₀ ∩ openHemisphere (-n) := by
    let Δ : ℝ := 2 * px * py
    have hn1 : sphericalTriangleNormal (eSph 2).1 Ppos.1 Pneg.1 =
        (Δ * (2 * py * cos α / cos β)) • (-n) := by
      rw [sphericalTriangleNormal_def]
      have hcr : WithLp.toLp 2 (Ppos.1.ofLp ⨯₃ Pneg.1.ofLp) =
          (2 * py * cos α / cos β) • n := by
        ext i; fin_cases i
        · simp [Ppos, Pneg, hn_vec, cross_apply, pz]
          field_simp [hcβ.ne']; ring
        · simp [Ppos, Pneg, hn_vec, cross_apply, pz, mul_comm]
        · suffices -(px * py) - py * px = -(2 * py * cos α / cos β * sin β) by
            simpa [Ppos, Pneg, hn_vec, cross_apply]
          rw [hpx_eq, tan_eq_sin_div_cos]; field_simp [hcβ.ne']; ring
      have hdot : ⟪(eSph 2).1, WithLp.toLp 2 (Ppos.1.ofLp ⨯₃ Pneg.1.ofLp)⟫ = -Δ := by
        rw [hcr, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
        suffices (2 * py * cos α / cos β) * (-sin β) = -Δ by
          simpa [eSph, eVec, hn_vec, EuclideanSpace.single]
        dsimp only [Δ]; rw [hpx_eq, tan_eq_sin_div_cos]; field_simp [hcβ.ne']
      rw [hdot, hcr, neg_smul, smul_neg, smul_smul]
    have hn2 : sphericalTriangleNormal Ppos.1 Pneg.1 (eSph 2).1 =
        (Δ * sin α) • (-sectorNormal (-ψ₀)) := by
      rw [sphericalTriangleNormal_def]
      have hcr : WithLp.toLp 2 (Pneg.1.ofLp ⨯₃ (eSph 2).1.ofLp) =
          (-sin α) • (-sectorNormal (-ψ₀)) := by
        ext i; fin_cases i <;> simp [Pneg, eSph, eVec, sectorNormal, cross_apply,
          EuclideanSpace.single, px, py, sin_neg, cos_neg]
      have hdot : ⟪Ppos.1, WithLp.toLp 2 (Pneg.1.ofLp ⨯₃ (eSph 2).1.ofLp)⟫ = -Δ := by
        rw [hcr, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
        simp [Ppos, sectorNormal, sin_neg, cos_neg]
        dsimp only [Δ, px, py]; ring
      rw [hdot, hcr, smul_smul]; congr 1; ring
    have hn3 : sphericalTriangleNormal Pneg.1 (eSph 2).1 Ppos.1 =
        (Δ * sin α) • sectorNormal ψ₀ := by
      rw [sphericalTriangleNormal_def]
      have hcr : WithLp.toLp 2 ((eSph 2).1.ofLp ⨯₃ Ppos.1.ofLp) = (-sin α) • sectorNormal ψ₀ := by
        ext i; fin_cases i <;> simp [Ppos, eSph, eVec, sectorNormal, cross_apply,
          EuclideanSpace.single, px, py]
      have hdot : ⟪Pneg.1, WithLp.toLp 2 ((eSph 2).1.ofLp ⨯₃ Ppos.1.ofLp)⟫ = -Δ := by
        rw [hcr, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
        simp [Pneg, sectorNormal]
        dsimp only [Δ, px, py]; ring
      rw [hdot, hcr, smul_smul]; congr 1; ring
    have hc1 : 0 < Δ * (2 * py * cos α / cos β) := by positivity
    have hc2 : 0 < Δ * sin α := by positivity
    ext x
    simp only [mem_sphericalTriangle_iff, hn1, hn2, hn3, real_inner_smul_right,
      mul_pos_iff_of_pos_left hc1, mul_pos_iff_of_pos_left hc2, mem_inter_iff,
      stdSector, mem_sphericalLune_iff, mem_openHemisphere]
    tauto
  have htri_sub_cap : sphericalTriangle (eSph 2) Ppos Pneg ⊆ openSphericalCap (eVec 2) (cos α) := by
    intro x hx
    rw [htri_eq, mem_inter_iff, stdSector, mem_sphericalLune_iff, mem_openHemisphere,
      inner_neg_right] at hx
    rw [mem_openSphericalCap]
    rcases hx with ⟨⟨h1, h2⟩, h3⟩
    have hx_norm : (x : E3).ofLp 0 ^ 2 + (x : E3).ofLp 1 ^ 2 + (x : E3).ofLp 2 ^ 2 = 1 := by
      have hns := congrArg (· ^ 2) (norm_eq_of_mem_sphere x)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hns
      simpa [Real.norm_eq_abs, sq_abs] using hns
    have hx1 : ⟪(x : E3), sectorNormal (-ψ₀)⟫ =
        -((x : E3).ofLp 0 * sin ψ₀ + (x : E3).ofLp 1 * cos ψ₀) := by
      rw [PiLp.inner_apply]; simp [sectorNormal, sin_neg, cos_neg, Fin.sum_univ_three]; ring
    have hx2 : ⟪(x : E3), sectorNormal ψ₀⟫ =
        (x : E3).ofLp 0 * sin ψ₀ - (x : E3).ofLp 1 * cos ψ₀ := by
      rw [PiLp.inner_apply]; simp [sectorNormal, Fin.sum_univ_three]; ring
    have hxn : ⟪(x : E3), n⟫ = cos β * (x : E3).ofLp 0 - sin β * (x : E3).ofLp 2 := by
      rw [PiLp.inner_apply]; simp [hn_vec, Fin.sum_univ_three]; ring
    rw [hx1] at h1; rw [hx2] at h2; rw [inner_neg_right, hxn] at h3
    have hx0_pos : 0 < (x : E3).ofLp 0 := by nlinarith only [h1, h2, hsψ_pos]
    have hx2_pos : 0 < (x : E3).ofLp 2 := by nlinarith only [h3, hx0_pos, hsβ, hcβ]
    have hx0_lt : (x : E3).ofLp 0 < tan β * (x : E3).ofLp 2 := by
      rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, lt_div_iff₀ hcβ]; linarith only [h3]
    have hsum_sq : ((x : E3).ofLp 0 ^ 2 + (x : E3).ofLp 1 ^ 2) * cos ψ₀ ^ 2 <
        (x : E3).ofLp 0 ^ 2 := by nlinarith only [h1, h2, sin_sq_add_cos_sq ψ₀]
    have hcos_sq : cos α ^ 2 < (x : E3).ofLp 2 ^ 2 := by
      have hx0_sq : (x : E3).ofLp 0 ^ 2 < tan β ^ 2 * (x : E3).ofLp 2 ^ 2 := by
        simpa [mul_pow] using sq_lt_sq' (by nlinarith only [hx0_pos, htβ, hx2_pos]) hx0_lt
      have hcomb : (1 - (x : E3).ofLp 2 ^ 2) * (tan β / tan α) ^ 2 <
          tan β ^ 2 * (x : E3).ofLp 2 ^ 2 := by
        rw [← hcψ, show 1 - (x : E3).ofLp 2 ^ 2 = (x : E3).ofLp 0 ^ 2 + (x : E3).ofLp 1 ^ 2 by
          linarith only [hx_norm]]
        exact hsum_sq.trans hx0_sq
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos htα)] at hcomb
      have hdiv : 1 - (x : E3).ofLp 2 ^ 2 < tan α ^ 2 * (x : E3).ofLp 2 ^ 2 := by
        nlinarith only [hcomb, sq_pos_of_pos htβ]
      rw [tan_eq_sin_div_cos, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hcα)] at hdiv
      nlinarith only [hdiv, sin_sq_add_cos_sq α]
    simpa [PiLp.inner_apply, eVec, EuclideanSpace.single, Fin.sum_univ_three] using
      (sq_lt_sq₀ hcα.le hx2_pos.le).1 hcos_sq
  have hcut_sub_sec : openCutSphericalCap (eVec 2) (eVec 0) (2 * α) (α - β) ⊆
      stdSector (-ψ₀) ψ₀ := by
    intro x hx
    rw [mem_openCutSphericalCap_iff, show 2 * α / 2 = α by ring,
      show α - (α - β) = β by ring] at hx
    have hx_norm : (x : E3).ofLp 0 ^ 2 + (x : E3).ofLp 1 ^ 2 + (x : E3).ofLp 2 ^ 2 = 1 := by
      have hns := congrArg (· ^ 2) (norm_eq_of_mem_sphere x)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hns
      simpa [Real.norm_eq_abs, sq_abs] using hns
    have hx2_gt : cos α < (x : E3).ofLp 2 := by
      simpa [PiLp.inner_apply, eVec, EuclideanSpace.single, Fin.sum_univ_three] using hx.1
    have hx0_gt : tan β * (x : E3).ofLp 2 < (x : E3).ofLp 0 := by
      have h2' : ⟪(x : E3), eVec 2⟫ = (x : E3).ofLp 2 := by
        rw [PiLp.inner_apply]; simp [eVec, EuclideanSpace.single]
      have h0' : ⟪(x : E3), eVec 0⟫ = (x : E3).ofLp 0 := by
        rw [PiLp.inner_apply]; simp [eVec, EuclideanSpace.single]
      rw [h2', h0'] at hx; rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, div_lt_iff₀ hcβ]
      linarith only [hx.2]
    have hx0_pos : 0 < (x : E3).ofLp 0 := lt_trans (mul_pos htβ (lt_trans hcα hx2_gt)) hx0_gt
    have hx0_sq : tan β ^ 2 * (x : E3).ofLp 2 ^ 2 < (x : E3).ofLp 0 ^ 2 := by
      simpa [mul_pow] using sq_lt_sq' (by nlinarith only [hx0_pos, htβ, hcα, hx2_gt]) hx0_gt
    have hcos_sq : cos α ^ 2 < (x : E3).ofLp 2 ^ 2 :=
      sq_lt_sq' (by linarith only [hcα, hx2_gt]) hx2_gt
    have hcomb : ((x : E3).ofLp 0 ^ 2 + (x : E3).ofLp 1 ^ 2) * cos ψ₀ ^ 2 <
        (x : E3).ofLp 0 ^ 2 := by
      rw [hcψ, div_pow, show (x : E3).ofLp 0 ^ 2 + (x : E3).ofLp 1 ^ 2 =
        1 - (x : E3).ofLp 2 ^ 2 by linarith only [hx_norm],
        mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos htα)]
      have h1 : 1 - (x : E3).ofLp 2 ^ 2 < tan α ^ 2 * (x : E3).ofLp 2 ^ 2 := by
        rw [tan_eq_sin_div_cos, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hcα)]
        nlinarith only [hcos_sq, sin_sq_add_cos_sq α]
      nlinarith only [h1, hx0_sq, sq_pos_of_pos htβ, sq_pos_of_pos htα]
    have hx1_abs : |(x : E3).ofLp 1 * cos ψ₀| < (x : E3).ofLp 0 * sin ψ₀ := by
      have h1 : (x : E3).ofLp 1 ^ 2 * cos ψ₀ ^ 2 <
          (x : E3).ofLp 0 ^ 2 * (1 - cos ψ₀ ^ 2) := by linarith only [hcomb]
      rw [show 1 - cos ψ₀ ^ 2 = sin ψ₀ ^ 2 by linarith only [sin_sq_add_cos_sq ψ₀]] at h1
      have hsq : ((x : E3).ofLp 1 * cos ψ₀) ^ 2 < ((x : E3).ofLp 0 * sin ψ₀) ^ 2 := by
        calc ((x : E3).ofLp 1 * cos ψ₀) ^ 2 = (x : E3).ofLp 1 ^ 2 * cos ψ₀ ^ 2 := by ring
          _ < (x : E3).ofLp 0 ^ 2 * sin ψ₀ ^ 2 := h1
          _ = ((x : E3).ofLp 0 * sin ψ₀) ^ 2 := by ring
      have hsq' := sq_lt_sq.1 hsq
      rwa [abs_of_pos (mul_pos hx0_pos hsψ_pos)] at hsq'
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hx1_abs
    rw [stdSector, mem_sphericalLune_iff, inner_neg_right]
    have hx1 : ⟪(x : E3), sectorNormal (-ψ₀)⟫ =
        -(x : E3).ofLp 0 * sin ψ₀ - (x : E3).ofLp 1 * cos ψ₀ := by
      rw [PiLp.inner_apply]; simp [sectorNormal, sin_neg, cos_neg, Fin.sum_univ_three]; ring
    have hx2 : ⟪(x : E3), sectorNormal ψ₀⟫ =
        (x : E3).ofLp 0 * sin ψ₀ - (x : E3).ofLp 1 * cos ψ₀ := by
      rw [PiLp.inner_apply]; simp [sectorNormal, Fin.sum_univ_three]; ring
    rw [hx1, hx2]; exact ⟨by linarith, by linarith⟩
  let S := stdSector (-ψ₀) ψ₀ ∩ openSphericalCap (eVec 2) (cos α)
  have hS_pos : S ∩ openHemisphere n = openCutSphericalCap (eVec 2) (eVec 0) (2 * α) (α - β) := by
    ext x; simp only [S, mem_inter_iff, openCutSphericalCap_def, mem_openHemisphere]
    rw [show 2 * α / 2 = α by ring, show α - (α - β) = β by ring]
    exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩, fun ⟨h2, h3⟩ ↦ by
      have hmem : x ∈ openCutSphericalCap (eVec 2) (eVec 0) (2 * α) (α - β) := by
        rw [openCutSphericalCap_def, show 2 * α / 2 = α by ring, show α - (α - β) = β by ring,
          mem_inter_iff, mem_openHemisphere]
        exact ⟨h2, h3⟩
      exact ⟨⟨hcut_sub_sec hmem, h2⟩, h3⟩⟩
  have hS_neg : S ∩ openHemisphere (-n) = sphericalTriangle (eSph 2) Ppos Pneg := by
    ext x
    have hmem : x ∈ sphericalTriangle (eSph 2) Ppos Pneg ↔
        x ∈ stdSector (-ψ₀) ψ₀ ∧ x ∈ openHemisphere (-n) := by rw [htri_eq]; rfl
    refine ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ hmem.2 ⟨h1, h3⟩, fun hx ↦ ?_⟩
    obtain ⟨h1, h3⟩ := hmem.1 hx; exact ⟨⟨h1, htri_sub_cap hx⟩, h3⟩
  have hsplit := toSphere_split_by_normal (s := S)
    ((measurableSet_sphericalLune _ _).inter (isOpen_openSphericalCap _ _).measurableSet) hn_ne
  rw [hS_pos, hS_neg, toSphere_stdSector_symm_cap hα0.le (by linarith) hψ_pos.le hψ_lt.le,
    ENNReal.toReal_ofReal (by nlinarith [hψ_pos, cos_le_one α]),
    toSphere_volume_sphericalTriangle hli,
    ENNReal.toReal_ofReal (sphericalTriangleExcess_pos hli).le] at hsplit
  have h1_e2 : ⟪(eSph 2).1, Ppos.1⟫ = cos α := by
    rw [PiLp.inner_apply]; simp [eSph, eVec, Ppos, pz]
  have h1_e2m : ⟪(eSph 2).1, Pneg.1⟫ = cos α := by
    rw [PiLp.inner_apply]; simp [eSph, eVec, Pneg, pz]
  have hang_e2 : sphericalAngle Ppos (eSph 2) Pneg = 2 * ψ₀ := by
    rw [sphericalAngle_def, h1_e2, h1_e2m]
    let t1 : E3 := Ppos.1 - cos α • (eSph 2).1
    let t2 : E3 := Pneg.1 - cos α • (eSph 2).1
    have ht1 : t1 = WithLp.toLp 2 ![px, py, 0] := by
      ext i; fin_cases i <;> simp [t1, Ppos, eSph, eVec, pz, EuclideanSpace.single]
    have ht2 : t2 = WithLp.toLp 2 ![px, -py, 0] := by
      ext i; fin_cases i <;> simp [t2, Pneg, eSph, eVec, pz, EuclideanSpace.single]
    have hnt1 : ‖t1‖ = sin α := eq_of_sq_eq_nonneg (norm_nonneg _) hsα.le <| by
      rw [← real_inner_self_eq_norm_sq, ht1, PiLp.inner_apply]
      simp [Fin.sum_univ_three]
      dsimp only [px, py]; linear_combination sin α ^ 2 * sin_sq_add_cos_sq ψ₀
    have hnt2 : ‖t2‖ = sin α := eq_of_sq_eq_nonneg (norm_nonneg _) hsα.le <| by
      rw [← real_inner_self_eq_norm_sq, ht2, PiLp.inner_apply]
      simp [Fin.sum_univ_three]
      dsimp only [px, py]; linear_combination sin α ^ 2 * sin_sq_add_cos_sq ψ₀
    have htt : ⟪t1, t2⟫ = sin α ^ 2 * cos (2 * ψ₀) := by
      rw [ht1, ht2, PiLp.inner_apply]
      suffices px * px + (-py) * py + 0 * 0 = sin α ^ 2 * cos (2 * ψ₀) by
        simpa [Fin.sum_univ_three]
      rw [cos_two_mul']; dsimp only [px, py]
      nlinarith only [sin_sq_add_cos_sq ψ₀]
    exact injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith, by linarith⟩
      (by rw [cos_angle, hnt1, hnt2, htt]; field_simp [hsα.ne'])
  have hp_pm : ⟪Ppos.1, Pneg.1⟫ = 1 - 2 * py ^ 2 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, Ppos, Pneg]
    linarith only [hp_norm]
  have hcos_gamma : cos (sphericalAngle (eSph 2) Ppos Pneg) = √(1 - (sin β / sin α) ^ 2) := by
    rw [sphericalAngle_def]
    let u1 : E3 := (eSph 2).1 - ⟪Ppos.1, (eSph 2).1⟫ • Ppos.1
    let u2 : E3 := Pneg.1 - ⟪Ppos.1, Pneg.1⟫ • Ppos.1
    have hpu : ⟪Ppos.1, (eSph 2).1⟫ = cos α := by rw [real_inner_comm, h1_e2]
    have h1p : ⟪Ppos.1, Ppos.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere Ppos, one_pow]
    have hnu1 : ‖u1‖ = sin α := eq_of_sq_eq_nonneg (norm_nonneg _) hsα.le <| by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u1, hpu, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, h1p, h1_e2]
      rw [show ⟪(eSph 2).1, (eSph 2).1⟫ = 1 from eVec_inner_self 2]
      linear_combination -sin_sq_add_cos_sq α
    have hnu2 : ‖u2‖ = 2 * py * cos α / cos β := eq_of_sq_eq_nonneg (norm_nonneg _)
        (by positivity) <| by
      rw [← real_inner_self_eq_norm_sq]
      have hpn_p : ⟪Pneg.1, Ppos.1⟫ = 1 - 2 * py ^ 2 := by rw [real_inner_comm, hp_pm]
      have hm1 : ⟪Pneg.1, Pneg.1⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere Pneg, one_pow]
      have hxz : px ^ 2 + pz ^ 2 = (cos α / cos β) ^ 2 := by
        rw [hpx_eq, tan_eq_sin_div_cos]; dsimp only [pz]
        field_simp [hcβ.ne']; linear_combination cos α ^ 2 * sin_sq_add_cos_sq β
      have h1py : 1 - py ^ 2 = px ^ 2 + pz ^ 2 := by linarith only [hp_norm]
      have h4 : 1 - (1 - 2 * py ^ 2) ^ 2 = (2 * py * cos α / cos β) ^ 2 := by
        calc 1 - (1 - 2 * py ^ 2) ^ 2 = 4 * py ^ 2 * (1 - py ^ 2) := by ring
          _ = 4 * py ^ 2 * (px ^ 2 + pz ^ 2) := by rw [h1py]
          _ = 4 * py ^ 2 * (cos α / cos β) ^ 2 := by rw [hxz]
          _ = (2 * py * cos α / cos β) ^ 2 := by ring
      dsimp only [u2]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hp_pm, hpn_p, h1p, hm1]
      linarith only [h4]
    have hu12 : ⟪u1, u2⟫ = 2 * cos α * py ^ 2 := by
      dsimp only [u1, u2]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        h1_e2m, h1_e2, hpu, hp_pm, h1p]
      ring
    have hpy_eq : py = √(sin α ^ 2 - sin β ^ 2) / cos β := by
      dsimp only [py]; rw [← hsψ_eq]; field_simp [hcβ.ne']
    have hnonneg1 : 0 ≤ 1 - (sin β / sin α) ^ 2 := by
      rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_pos hsα)]
      nlinarith only [hs_lt, hsβ]
    have hnonneg2 : 0 ≤ sin α ^ 2 - sin β ^ 2 := by nlinarith only [hs_lt, hsβ]
    have hsqrt_eq : √(1 - (sin β / sin α) ^ 2) = √(sin α ^ 2 - sin β ^ 2) / sin α := by
      refine eq_of_sq_eq_nonneg (sqrt_nonneg _) (by positivity) ?_
      rw [sq_sqrt hnonneg1, div_pow, div_pow, sq_sqrt hnonneg2]
      field_simp [hsα.ne']
    have hsd_ne : √(sin α ^ 2 - sin β ^ 2) ≠ 0 :=
      (sqrt_pos.2 (by nlinarith only [hs_lt, hsβ] : 0 < sin α ^ 2 - sin β ^ 2)).ne'
    rw [cos_angle, hu12, hnu1, hnu2, hsqrt_eq, hpy_eq]
    field_simp [hsα.ne', hcα.ne', hcβ.ne', hsd_ne]; exact div_self hcα.ne'
  have hang_P : sphericalAngle (eSph 2) Ppos Pneg = π / 2 - arccos (sin β / sin α) := by
    have harc_mem : arccos (sin β / sin α) ∈ Icc 0 (π / 2) :=
      ⟨arccos_nonneg _, arccos_le_pi_div_two.2 hs_mem.1.le⟩
    exact injOn_cos ⟨by rw [sphericalAngle_def]; exact angle_nonneg _ _,
      by rw [sphericalAngle_def]; exact angle_le_pi _ _⟩
      ⟨by linarith [harc_mem.2], by linarith [harc_mem.1, pi_pos]⟩
      (hcos_gamma.trans (by rw [cos_pi_div_two_sub, sin_arccos]))
  have hang_Pm : sphericalAngle Ppos Pneg (eSph 2) = sphericalAngle (eSph 2) Ppos Pneg := by
    rw [sphericalAngle_comm Ppos Pneg (eSph 2), sphericalAngle_def, sphericalAngle_def]
    have hr2 : reflCoord 1 (eSph 2).1 = (eSph 2).1 := by
      ext i; fin_cases i <;> simp [reflCoord, eSph, eVec, EuclideanSpace.single]
    have hrp : reflCoord 1 Ppos.1 = Pneg.1 := by ext i; fin_cases i <;> simp [reflCoord, Ppos, Pneg]
    have hrm : reflCoord 1 Pneg.1 = Ppos.1 := by ext i; fin_cases i <;> simp [reflCoord, Ppos, Pneg]
    have hin1 : ⟪Pneg.1, (eSph 2).1⟫ = ⟪Ppos.1, (eSph 2).1⟫ := by
      rw [real_inner_comm, h1_e2m, real_inner_comm (eSph 2).1, h1_e2]
    have hw1 : reflCoord 1 ((eSph 2).1 - ⟪Ppos.1, (eSph 2).1⟫ • Ppos.1) =
        (eSph 2).1 - ⟪Pneg.1, (eSph 2).1⟫ • Pneg.1 := by
      rw [map_sub, map_smul, hr2, hrp, hin1]
    have hin2 : ⟪Pneg.1, Ppos.1⟫ = ⟪Ppos.1, Pneg.1⟫ := real_inner_comm _ _
    have hw2 : reflCoord 1 (Pneg.1 - ⟪Ppos.1, Pneg.1⟫ • Ppos.1) =
        Ppos.1 - ⟪Pneg.1, Ppos.1⟫ • Pneg.1 := by
      rw [map_sub, map_smul, hrm, hrp, hin2]
    refine injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ?_
    rw [← hw1, ← hw2, cos_angle, cos_angle, (reflCoord 1).inner_map_map,
      (reflCoord 1).norm_map, (reflCoord 1).norm_map]
  have hex : sphericalTriangleExcess (eSph 2) Ppos Pneg =
      2 * ψ₀ - 2 * arccos (sin β / sin α) := by
    rw [sphericalTriangleExcess_apply, hang_P, hang_Pm, hang_P,
      sphericalAngle_comm Pneg (eSph 2) Ppos, hang_e2]; ring
  have hreal : ((volume : Measure E3).toSphere
      (openCutSphericalCap (eVec 2) (eVec 0) (2 * α) (α - β))).toReal =
      exactCutCapArea 1 (2 * α) (α - β) := by
    rw [hex] at hsplit
    rw [exactCutCapArea_def, show 2 * α / 2 = α by ring, show α - (α - β) = β by ring,
      one_pow, mul_one]
    dsimp only [ψ₀] at hsplit; linarith
  exact ⟨by rw [← ENNReal.ofReal_toReal (toSphere_fin3_ne_top _), hreal],
    hreal ▸ ENNReal.toReal_nonneg⟩

/-- Nonnegativity of `exactCutCapArea` on the valid parameter domain. -/
theorem exactCutCapArea_nonneg (R_Sat : ℝ) {θ_d θ_o : ℝ} (hθd0 : 0 < θ_d) (hθdπ : θ_d ≤ π)
    (hθo0 : 0 ≤ θ_o) (hθod : θ_o ≤ θ_d) :
    0 ≤ exactCutCapArea R_Sat θ_d θ_o := by
  rw [exactCutCapArea_scale]; refine mul_nonneg (sq_nonneg R_Sat) ?_
  rcases eq_or_lt_of_le hθdπ with rfl | hθd_lt
  · rw [exactCutCapArea_hemisphere 1 hθo0 hθod]; linarith
  rcases eq_or_lt_of_le hθo0 with rfl | hθo_pos
  · rw [exactCutCapArea_zero 1 hθd0.le hθdπ]
  rcases eq_or_lt_of_le hθod with rfl | hθo_lt
  · rw [exactCutCapArea_full 1 hθd0.le hθdπ]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (cos_le_one _))
  rcases lt_trichotomy θ_o (θ_d / 2) with hlt | heq | hgt
  · simpa [show 2 * (θ_d / 2) = θ_d by ring, show θ_d / 2 - (θ_d / 2 - θ_o) = θ_o by ring] using
      (toSphere_openCutCap_acute (α := θ_d / 2) (β := θ_d / 2 - θ_o)
        (by linarith) (by linarith) (by linarith)).2
  · rw [heq, exactCutCapArea_half]; exact mul_nonneg (by positivity) (sub_nonneg.2 (cos_le_one _))
  · have hcomp := exactCutCapArea_add_complement 1 θ_d θ_o
    have hsub : openCutSphericalCap (eVec 2) (eVec 0) θ_d (θ_d - θ_o) ⊆
        openSphericalCap (eVec 2) (cos (θ_d / 2)) :=
      fun _ hx ↦ (openCutSphericalCap_def _ _ _ _ ▸ hx).1
    have hle_m := ENNReal.toReal_mono (toSphere_fin3_ne_top _) (measure_mono hsub)
    have hpair := toSphere_openCutCap_acute (α := θ_d / 2) (β := θ_d / 2 - (θ_d - θ_o))
      (by linarith) (by linarith) (by linarith)
    have hvol : (volume : Measure E3).toSphere
        (openCutSphericalCap (eVec 2) (eVec 0) θ_d (θ_d - θ_o)) =
        ENNReal.ofReal (exactCutCapArea 1 θ_d (θ_d - θ_o)) := by
      simpa [show 2 * (θ_d / 2) = θ_d by ring,
        show θ_d / 2 - (θ_d / 2 - (θ_d - θ_o)) = θ_d - θ_o by ring] using hpair.1
    have hnn : 0 ≤ exactCutCapArea 1 θ_d (θ_d - θ_o) := by
      simpa [show 2 * (θ_d / 2) = θ_d by ring,
        show θ_d / 2 - (θ_d / 2 - (θ_d - θ_o)) = θ_d - θ_o by ring] using hpair.2
    have hcap := toSphere_openCap_eq (eSph 2) (r := θ_d / 2) ⟨by linarith, by linarith⟩
    change (volume : Measure E3).toSphere (openSphericalCap (eVec 2) (cos (θ_d / 2))) = _ at hcap
    rw [hvol, hcap, ENNReal.toReal_ofReal hnn,
      ENNReal.toReal_ofReal (by nlinarith [pi_pos, cos_le_one (θ_d / 2)])] at hle_m
    linarith

/-- Upper bound: `exactCutCapArea` never exceeds the full cap area
`2π * R_Sat ^ 2 * (1 - cos (θ_d / 2))`. -/
theorem exactCutCapArea_le_cap (R_Sat : ℝ) {θ_d θ_o : ℝ} (hθd0 : 0 < θ_d) (hθdπ : θ_d ≤ π)
    (hθo0 : 0 ≤ θ_o) (hθod : θ_o ≤ θ_d) :
    exactCutCapArea R_Sat θ_d θ_o ≤ 2 * π * R_Sat ^ 2 * (1 - cos (θ_d / 2)) := by
  have hnn := exactCutCapArea_nonneg R_Sat hθd0 hθdπ (sub_nonneg.2 hθod) (by linarith)
  linarith [exactCutCapArea_add_complement R_Sat θ_d θ_o]

/-- **Exact Surface Measure of `openCutSphericalCap` on `S²`** via `Girard.lean`. -/
theorem toSphere_volume_openCutSphericalCap {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {θ_d θ_o : ℝ} (hθd0 : 0 < θ_d) (hθdπ : θ_d ≤ π)
    (hθo0 : 0 ≤ θ_o) (hθod : θ_o ≤ θ_d) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (openCutSphericalCap u v θ_d θ_o) =
      ENNReal.ofReal (exactCutCapArea 1 θ_d θ_o) := by
  obtain ⟨e, he2, he0⟩ := exists_ortho_equiv_e2_e0 hu hv huv
  have himg : e.sphereEquiv 1 '' openCutSphericalCap (eVec 2) (eVec 0) θ_d θ_o =
      openCutSphericalCap u v θ_d θ_o := by
    rw [openCutSphericalCap_def, openCutSphericalCap_def,
      Set.image_inter (e.sphereEquiv 1).injective, image_sphereEquiv_openCap,
      image_sphereEquiv_openHemisphere, map_sub, map_smul, map_smul, he2, he0]
  rw [← himg, toSphere_volume_image_sphereEquiv]
  rcases eq_or_lt_of_le hθo0 with rfl | hθo_pos
  · rw [cutSphericalCap_eq_empty_of_zero (eVec_norm 2) (eVec_norm 0)
      (eVec_inner (by decide)) hθd0.le hθdπ, measure_empty,
      exactCutCapArea_zero 1 hθd0.le hθdπ, ENNReal.ofReal_zero]
  rcases eq_or_lt_of_le hθod with rfl | hθo_lt
  · rw [openCutSphericalCap_eq_cap_of_full (eVec_norm 2) (eVec_norm 0)
      (eVec_inner (by decide)) hθd0.le hθdπ]
    have hcap := toSphere_openCap_eq (eSph 2) (r := θ_o / 2) ⟨by linarith, by linarith⟩
    change (volume : Measure E3).toSphere (openSphericalCap (eVec 2) (cos (θ_o / 2))) = _ at hcap
    rw [hcap, exactCutCapArea_full 1 hθd0.le hθdπ]; congr 1; ring
  rcases eq_or_lt_of_le hθdπ with rfl | hθd_lt
  · let n : E3 := cos (π / 2 - θ_o) • eVec 0 - sin (π / 2 - θ_o) • eVec 2
    have hn : ‖n‖ = 1 := by
      simpa [n, sub_eq_add_neg, neg_smul] using norm_lincomb_unit (eVec_norm 0) (eVec_norm 2)
        (eVec_inner (by decide)) (cos (π / 2 - θ_o)) (-sin (π / 2 - θ_o))
        (by linarith [sin_sq_add_cos_sq (π / 2 - θ_o)])
    have hlune : openCutSphericalCap (eVec 2) (eVec 0) π θ_o = sphericalLune (eVec 2) n := by
      rw [openCutSphericalCap_def, cos_pi_div_two, ← openHemisphere_def,
        sphericalLune_eq_inter_openHemisphere]
    have hang : angle (eVec 2) n = π - θ_o := by
      have hinn : ⟪eVec 2, n⟫ = cos (π - θ_o) := by
        simp only [n, inner_sub_right, real_inner_smul_right,
          eVec_inner (by decide : (2 : Fin 3) ≠ 0), eVec_inner_self 2, mul_zero, zero_sub,
          mul_one, sin_pi_div_two_sub, cos_pi_sub]
      have hcos := cos_angle_mul_norm_mul_norm (eVec 2) n
      rw [eVec_norm 2, hn, mul_one, mul_one, hinn] at hcos
      exact injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith, by linarith⟩ hcos
    rw [hlune, toSphere_volume_sphericalLune (eVec_norm 2) hn, hang,
      exactCutCapArea_hemisphere 1 hθo0 hθod]
    congr 1; ring
  rcases lt_trichotomy θ_o (θ_d / 2) with hlt | heq | hgt
  · simpa [show 2 * (θ_d / 2) = θ_d by ring, show θ_d / 2 - (θ_d / 2 - θ_o) = θ_o by ring] using
      (toSphere_openCutCap_acute (α := θ_d / 2) (β := θ_d / 2 - θ_o)
        (by linarith) (by linarith) (by linarith)).1
  · rw [heq, openCutSphericalCap_def, sub_self, cos_zero, sin_zero, one_smul, zero_smul,
      sub_zero, toSphere_openCap_half (eVec_norm 0) (eVec_inner (by decide)) (by linarith)
        (by linarith), exactCutCapArea_half]
    ring_nf
  · let θ_o' := θ_d - θ_o
    let n : E3 := cos (θ_d / 2 - θ_o) • eVec 0 - sin (θ_d / 2 - θ_o) • eVec 2
    have hn_norm : ‖n‖ = 1 := by
      simpa [n, sub_eq_add_neg, neg_smul] using norm_lincomb_unit (eVec_norm 0) (eVec_norm 2)
        (eVec_inner (by decide)) (cos (θ_d / 2 - θ_o)) (-sin (θ_d / 2 - θ_o))
        (by linarith [sin_sq_add_cos_sq (θ_d / 2 - θ_o)])
    have hr2 : reflCoord 0 (eVec 2) = eVec 2 := by
      ext i; fin_cases i <;> simp [reflCoord, eVec, EuclideanSpace.single]
    have hrn' : reflCoord 0 (cos (θ_d / 2 - θ_o') • eVec 0 - sin (θ_d / 2 - θ_o') • eVec 2) =
        -n := by
      have hang' : θ_d / 2 - θ_o' = -(θ_d / 2 - θ_o) := by dsimp only [θ_o']; ring
      rw [hang', cos_neg, sin_neg]
      ext i; fin_cases i <;> simp [reflCoord, n, eVec, EuclideanSpace.single]
    have himg' : (reflCoord 0).sphereEquiv 1 ''
        openCutSphericalCap (eVec 2) (eVec 0) θ_d θ_o' =
        openSphericalCap (eVec 2) (cos (θ_d / 2)) ∩ openHemisphere (-n) := by
      rw [openCutSphericalCap_def, Set.image_inter (reflCoord 0 |>.sphereEquiv 1).injective,
        image_sphereEquiv_openCap, image_sphereEquiv_openHemisphere, hr2, hrn']
    have hsplit := toSphere_split_by_normal
      (isOpen_openSphericalCap (eVec 2) (cos (θ_d / 2))).measurableSet
      (norm_ne_zero_iff.1 (hn_norm ▸ one_ne_zero))
    have h1' : (volume : Measure E3).toSphere
        (openCutSphericalCap (eVec 2) (eVec 0) θ_d θ_o') =
        ENNReal.ofReal (exactCutCapArea 1 θ_d θ_o') := by
      simpa [show 2 * (θ_d / 2) = θ_d by ring,
        show θ_d / 2 - (θ_d / 2 - θ_o') = θ_o' by ring] using
        (toSphere_openCutCap_acute (α := θ_d / 2) (β := θ_d / 2 - θ_o')
          (by linarith) (by linarith) (by linarith)).1
    have hnn' := exactCutCapArea_nonneg 1 hθd0 hθdπ (by linarith : 0 ≤ θ_o') (by linarith)
    have hcap := toSphere_openCap_eq (eSph 2) (r := θ_d / 2) ⟨by linarith, by linarith⟩
    change (volume : Measure E3).toSphere (openSphericalCap (eVec 2) (cos (θ_d / 2))) = _ at hcap
    rw [hcap, ENNReal.toReal_ofReal (by nlinarith [pi_pos, cos_le_one (θ_d / 2)]),
      ← himg', toSphere_volume_image_sphereEquiv, h1', ENNReal.toReal_ofReal hnn'] at hsplit
    have hreal : ((volume : Measure E3).toSphere
        (openCutSphericalCap (eVec 2) (eVec 0) θ_d θ_o)).toReal =
        exactCutCapArea 1 θ_d θ_o := by
      rw [openCutSphericalCap_def]; linarith [exactCutCapArea_add_complement 1 θ_d θ_o]
    rw [← ENNReal.ofReal_toReal (toSphere_fin3_ne_top _), hreal]

/-- **Exact Surface Measure of `cutSphericalCap` on `S²`** via `Girard.lean`. -/
theorem toSphere_volume_cutSphericalCap {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {θ_d θ_o : ℝ} (hθd0 : 0 < θ_d) (hθdπ : θ_d ≤ π)
    (hθo0 : 0 ≤ θ_o) (hθod : θ_o ≤ θ_d) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (cutSphericalCap u v θ_d θ_o) =
      ENNReal.ofReal (exactCutCapArea 1 θ_d θ_o) := by
  rw [toSphere_cut_eq_open hu hv huv hθd0.le hθdπ θ_o,
    toSphere_volume_openCutSphericalCap hu hv huv hθd0 hθdπ hθo0 hθod]

/-- Uniform probability measure of `cutSphericalCap` on the unit 2-sphere. -/
theorem uniformSphereMeasure_cutSphericalCap {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {θ_d θ_o : ℝ} (hθd0 : 0 < θ_d) (hθdπ : θ_d ≤ π)
    (hθo0 : 0 ≤ θ_o) (hθod : θ_o ≤ θ_d) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (cutSphericalCap u v θ_d θ_o) =
      exactCutCapArea 1 θ_d θ_o / (4 * π) := by
  have h := toSphere_fin3_eq_mul_uniform (cutSphericalCap u v θ_d θ_o)
  rw [toSphere_volume_cutSphericalCap hu hv huv hθd0 hθdπ hθo0 hθod,
    ENNReal.toReal_ofReal (exactCutCapArea_nonneg 1 hθd0 hθdπ hθo0 hθod)] at h
  have hpi : (4 * π : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢; linarith

/-- Radius-`R_Sat` rescaled uniform sphere probability of `cutSphericalCap`. -/
theorem uniformSphereMeasure_cutSphericalCap_radius {R_Sat : ℝ} (hR : 0 < R_Sat)
    {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {θ_d θ_o : ℝ} (hθd0 : 0 < θ_d) (hθdπ : θ_d ≤ π) (hθo0 : 0 ≤ θ_o) (hθod : θ_o ≤ θ_d) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).real
        (cutSphericalCap u v θ_d θ_o) =
      exactCutCapArea R_Sat θ_d θ_o / (4 * π * R_Sat ^ 2) := by
  rw [uniformSphereMeasure_cutSphericalCap hu hv huv hθd0 hθdπ hθo0 hθod,
    exactCutCapArea_scale R_Sat]
  field_simp [hR.ne']

/-! ### Section 4: Paper's Lemma 1 Integral Formula (`paperCutCapArea`) -/

/-- The integral formula claimed in Lemma 1 (Eq. (2)) of `arXiv:2208.01757v1` for the surface
area of a cut spherical cap. -/
def paperCutCapArea (R_Sat θ_d θ_o : ℝ) : ℝ :=
  ∫ l in (R_Sat * cos (θ_d / 2) * tan (θ_d / 2 - θ_o))..(R_Sat * sin (θ_d / 2)),
    2 * R_Sat * arcsin (√((R_Sat * sin (θ_d / 2)) ^ 2 - l ^ 2) / R_Sat)

/-- Definitional unfolding of `paperCutCapArea`. -/
theorem paperCutCapArea_def (R_Sat θ_d θ_o : ℝ) :
    paperCutCapArea R_Sat θ_d θ_o =
      ∫ l in (R_Sat * cos (θ_d / 2) * tan (θ_d / 2 - θ_o))..(R_Sat * sin (θ_d / 2)),
        2 * R_Sat * arcsin (√((R_Sat * sin (θ_d / 2)) ^ 2 - l ^ 2) / R_Sat) := by
  rfl

/-- Strict ordering of the integration limits of `paperCutCapArea` (Appendix A, Eq. (14)) on the
proper-cap domain `0 < θ_d < π`, `0 < θ_o`, and `-π / 2 < θ_d / 2 - θ_o`. -/
theorem paperCutCapArea_bounds_lt {R_Sat θ_d θ_o : ℝ} (hR : 0 < R_Sat) (hθd0 : 0 < θ_d)
    (hθdπ : θ_d < π) (hθo0 : 0 < θ_o) (hlow : -(π / 2) < θ_d / 2 - θ_o) :
    R_Sat * cos (θ_d / 2) * tan (θ_d / 2 - θ_o) < R_Sat * sin (θ_d / 2) := by
  have hc : 0 < cos (θ_d / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have htan : tan (θ_d / 2 - θ_o) < tan (θ_d / 2) :=
    strictMonoOn_tan ⟨hlow, by linarith⟩ ⟨by linarith [pi_pos], by linarith⟩ (by linarith)
  calc R_Sat * cos (θ_d / 2) * tan (θ_d / 2 - θ_o)
      < R_Sat * cos (θ_d / 2) * tan (θ_d / 2) := mul_lt_mul_of_pos_left htan (mul_pos hR hc)
    _ = R_Sat * sin (θ_d / 2) := by rw [tan_eq_sin_div_cos]; field_simp [hc.ne']

private lemma integral_zero_one_arcsin_sqrt :
    ∫ l in (0 : ℝ)..1, 2 * arcsin (√(1 - l ^ 2)) = 2 := by
  let g : ℝ → ℝ := fun l ↦ 2 * arcsin (√(1 - l ^ 2))
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := sin) (f' := cos) (g := g) (a := 0) (b := π / 2)
    (fun t _ ↦ hasDerivAt_sin t) continuous_cos.continuousOn (by fun_prop)
  rw [sin_zero, sin_pi_div_two] at hsub
  have heq : ∫ t in (0 : ℝ)..(π / 2), (g ∘ sin) t * cos t =
      ∫ t in (0 : ℝ)..(π / 2), 2 * (π / 2 - t) * cos t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by positivity)] at ht
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
    have hsq : √(1 - sin t ^ 2) = cos t := by
      rw [show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t], sqrt_sq hct]
    dsimp only [Function.comp_apply, g]
    rw [hsq, ← sin_pi_div_two_sub, arcsin_sin (by linarith [ht.2, pi_pos]) (by linarith [ht.1])]
  let H : ℝ → ℝ := fun t ↦ 2 * ((π / 2 - t) * sin t - cos t)
  have hFTC : ∫ t in (0 : ℝ)..(π / 2), 2 * (π / 2 - t) * cos t = H (π / 2) - H 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (fun t _ ↦ ?_)
      ((by fun_prop : Continuous fun t ↦ 2 * (π / 2 - t) * cos t).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun x : ℝ ↦ π / 2 - x) (-1) t := (hasDerivAt_id t).const_sub (π / 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ (π / 2 - x) * sin x)
        ((-1) * sin t + (π / 2 - t) * cos t) t := h1.mul (hasDerivAt_sin t)
    convert (h2.sub (hasDerivAt_cos t)).const_mul 2 using 1; ring
  rw [← hsub, heq, hFTC]; simp [H]

/-- Quarter-sphere evaluation of `paperCutCapArea` at `θ_d = π, θ_o = π / 2` (equals `2`,
contrasting with the exact area `π`). -/
theorem paperCutCapArea_hemisphere_half : paperCutCapArea 1 π (π / 2) = 2 := by
  rw [paperCutCapArea_def]
  simp only [cos_pi_div_two, sin_pi_div_two, mul_zero, zero_mul, mul_one, one_pow,
    div_one]
  exact integral_zero_one_arcsin_sqrt

/-- Symmetric unit-interval integral corresponding to the `θ_d → π⁻` full-cap limit of Eq. (2)
(equals `4 ≠ 2π`). -/
theorem paperCutCapArea_symmetric_unit_integral :
    ∫ l in (-1 : ℝ)..1, 2 * arcsin (√(1 - l ^ 2)) = 4 := by
  have hc : Continuous (fun l : ℝ ↦ 2 * arcsin (√(1 - l ^ 2))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)]
  have hev : ∫ l in (-1 : ℝ)..0, 2 * arcsin (√(1 - l ^ 2)) =
      ∫ l in (0 : ℝ)..1, 2 * arcsin (√(1 - l ^ 2)) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun l : ℝ ↦ 2 * arcsin (√(1 - l ^ 2)))
    simpa [neg_zero, neg_sq] using h.symm
  rw [hev, integral_zero_one_arcsin_sqrt]; norm_num

/-- Explicit hemisphere discrepancy: at `θ_d = π, θ_o = π / 2`, Eq. (2) evaluates to `2 ≠ π`. -/
theorem paperCutCapArea_ne_exactCutCapArea_hemisphere_half :
    paperCutCapArea 1 π (π / 2) ≠ exactCutCapArea 1 π (π / 2) := by
  rw [paperCutCapArea_hemisphere_half, exactCutCapArea_half 1 π, cos_pi_div_two]
  nlinarith [pi_gt_three]

/-- Interior discrepancy witness: there exist `0 < θ_d < π` and `0 < θ_o ≤ θ_d` where
`paperCutCapArea 1 θ_d θ_o ≠ exactCutCapArea 1 θ_d θ_o`. -/
theorem paperCutCapArea_ne_exactCutCapArea_interior :
    ∃ θ_d θ_o : ℝ, 0 < θ_d ∧ θ_d < π ∧ 0 < θ_o ∧ θ_o ≤ θ_d ∧
      paperCutCapArea 1 θ_d θ_o ≠ exactCutCapArea 1 θ_d θ_o := by
  let θ_d : ℝ := 2 * arccos (1 / 4)
  let θ_o : ℝ := arccos (1 / 4)
  have harc_pos : 0 < arccos (1 / 4) :=
    arccos_one ▸ strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have harc_lt : arccos (1 / 4) < π / 2 := arccos_zero ▸
    strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hcos : cos (θ_d / 2) = 1 / 4 := by
    rw [show θ_d / 2 = arccos (1 / 4) by dsimp only [θ_d]; ring]
    exact cos_arccos (by norm_num) (by norm_num)
  have hsin_pos : 0 < sin (θ_d / 2) :=
    sin_pos_of_pos_of_lt_pi (by simpa [θ_d] using harc_pos) (by linarith [pi_pos])
  have hpap_le : paperCutCapArea 1 θ_d θ_o ≤ 2 := by
    have hlow : cos (θ_d / 2) * tan (θ_d / 2 - θ_o) = 0 := by simp [θ_d, θ_o]
    have hc1 : Continuous fun l : ℝ ↦ 2 * arcsin (√(1 - l ^ 2)) := by fun_prop
    have hc2 : Continuous fun l : ℝ ↦ 2 * arcsin (√(sin (θ_d / 2) ^ 2 - l ^ 2)) := by fun_prop
    have h0_le : ∫ l in (0 : ℝ)..(sin (θ_d / 2)), 2 * arcsin (√(sin (θ_d / 2) ^ 2 - l ^ 2)) ≤
        ∫ l in (0 : ℝ)..(sin (θ_d / 2)), 2 * arcsin (√(1 - l ^ 2)) :=
      intervalIntegral.integral_mono_on hsin_pos.le (hc2.intervalIntegrable _ _)
        (hc1.intervalIntegrable _ _) fun l _ ↦
          mul_le_mul_of_nonneg_left (arcsin_le_arcsin (sqrt_le_sqrt (by
            nlinarith [sin_le_one (θ_d / 2), neg_one_le_sin (θ_d / 2)]))) zero_le_two
    have hnn : 0 ≤ ∫ l in (sin (θ_d / 2))..1, 2 * arcsin (√(1 - l ^ 2)) :=
      intervalIntegral.integral_nonneg (sin_le_one _) fun l _ ↦
        mul_nonneg zero_le_two (arcsin_nonneg.2 (sqrt_nonneg _))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (μ := volume) 0 (sin (θ_d / 2)))
      (hc1.intervalIntegrable (μ := volume) (sin (θ_d / 2)) 1)
    calc paperCutCapArea 1 θ_d θ_o
        = ∫ l in (0 : ℝ)..(sin (θ_d / 2)),
            2 * arcsin (√(sin (θ_d / 2) ^ 2 - l ^ 2)) := by
          simp [paperCutCapArea_def, hlow]
      _ ≤ ∫ l in (0 : ℝ)..(sin (θ_d / 2)), 2 * arcsin (√(1 - l ^ 2)) := h0_le
      _ ≤ ∫ l in (0 : ℝ)..1, 2 * arcsin (√(1 - l ^ 2)) := by linarith
      _ = 2 := integral_zero_one_arcsin_sqrt
  have hex : exactCutCapArea 1 θ_d θ_o = 3 * π / 4 := by
    rw [show θ_o = θ_d / 2 by simp [θ_d, θ_o], exactCutCapArea_half, hcos]; ring
  refine ⟨θ_d, θ_o, by dsimp [θ_d]; linarith, by dsimp [θ_d]; linarith, harc_pos,
    by dsimp [θ_d, θ_o]; linarith, ?_⟩
  linarith [pi_gt_three]

end

end Papers.arxiv_2208_01757
