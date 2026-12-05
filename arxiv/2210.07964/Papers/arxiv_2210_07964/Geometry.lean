module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area of a frustum of hemiellipsoid,
   through hypergeometric function approach", arXiv:2210.07964 (v1),
   https://arxiv.org/abs/2210.07964. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_07964.Defs

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Geometry and Integral Reduction of a Hemiellipsoid Frustum

Geometric model and integral reductions for the curved surface area of a frustum of the upper
hemiellipsoid $z = c \sqrt{1 - x^2 / a^2 - y^2 / b^2}$ bounded between the horizontal planes
$z = h$ and $z = H$ ($0 < h < H < c$), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_07964.graphImmersion_image_ellipticalAnnulus`: exact identification of the
  hemiellipsoid frustum with the graph immersion over the elliptical annulus.
* `Papers.arxiv_2210_07964.differentiableAt_hemiellipsoidHeight`,
  `partialX_hemiellipsoidHeight`, `partialY_hemiellipsoidHeight`,
  `surfaceAreaElement_hemiellipsoidGraph`.
* `Papers.arxiv_2210_07964.measure_hemiellipsoidFrustum_ne_top`,
  `frustumCurvedSurfaceArea_eq_elliptical_integral`,
  `frustumCurvedSurfaceArea_eq_circular_integral`,
  `frustumCurvedSurfaceArea_eq_polar_integral`,
  `frustumCurvedSurfaceArea_eq_polar_integral_swap`,
  `frustumCurvedSurfaceArea_pos`.

## Source correspondence

Formalizes material from `Frustum.tex` (`arXiv:2210.07964v1`):

* Section `\label{IP}`, Eq. (`a12.9`, L231) and Figure 1 (`10.jpg`, L233–239):
  `surfaceAreaElement_hemiellipsoidGraph`, `frustumCurvedSurfaceArea_eq_elliptical_integral`.
* Section `\label{T20.3}`, Eqs. (`p12.1`–`13x.120`, L386–441) and Figures 2–4 (`1113.jpg`,
  `1001.jpg`, `12121.jpg`): `graphImmersion_image_ellipticalAnnulus`,
  `partialX_hemiellipsoidHeight`, `partialY_hemiellipsoidHeight`,
  `frustumCurvedSurfaceArea_eq_circular_integral`, `frustumCurvedSurfaceArea_eq_polar_integral`,
  `frustumCurvedSurfaceArea_eq_polar_integral_swap`, `frustumCurvedSurfaceArea_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_07964

open Function MeasureTheory Measure Set WithLp
open scoped ENNReal Real Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Graph Parametrization, Partial Derivatives, and Surface Area Element -/

/-- Exact identification of the hemiellipsoid frustum with the graph image of
`hemiellipsoidHeight a b c` over `ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)`. -/
theorem graphImmersion_image_ellipticalAnnulus {a b c h H : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    TauCeti.graphImmersion (hemiellipsoidHeight a b c) ''
        ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h) =
      hemiellipsoidFrustum a b c h H := by
  have hc0 : c ≠ 0 := hc.ne'
  have hH0 : 0 < H := hh.trans hhH
  have hbeta_sq : frustumBeta c H ^ 2 = 1 - H ^ 2 / c ^ 2 :=
    frustumBeta_sq hc0 (sq_le_sq' (by linarith) hHc.le)
  have hgamma_sq : frustumGamma c h ^ 2 = 1 - h ^ 2 / c ^ 2 :=
    frustumGamma_sq hc0 (sq_le_sq' (by linarith) (hhH.le.trans hHc.le))
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ellipticalAnnulus_iff, hbeta_sq, hgamma_sq] at hp
    have hrad_ge : h ^ 2 / c ^ 2 ≤ 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 := by linarith
    have hrad_le : 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 ≤ H ^ 2 / c ^ 2 := by linarith
    have hrad_nn : 0 ≤ 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 :=
      le_trans (div_nonneg (sq_nonneg h) (sq_nonneg c)) hrad_ge
    have hg0 : TauCeti.graphImmersion (hemiellipsoidHeight a b c) p 0 = p 0 :=
      TauCeti.graphImmersion_castSucc (n := 2) (hemiellipsoidHeight a b c) p 0
    have hg1 : TauCeti.graphImmersion (hemiellipsoidHeight a b c) p 1 = p 1 :=
      TauCeti.graphImmersion_castSucc (n := 2) (hemiellipsoidHeight a b c) p 1
    have hg2 : TauCeti.graphImmersion (hemiellipsoidHeight a b c) p 2 =
        hemiellipsoidHeight a b c p :=
      TauCeti.graphImmersion_last (n := 2) (hemiellipsoidHeight a b c) p
    rw [mem_hemiellipsoidFrustum_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ellipsoidSurfaceSet_iff, hg0, hg1, hg2, hemiellipsoidHeight_apply]
      rw [mul_pow, Real.sq_sqrt hrad_nn, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc0)]
      ring
    · rw [hg2, hemiellipsoidHeight_apply]
      have hsq : (h / c) ^ 2 ≤ 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 := by
        rwa [div_pow]
      have hle : h / c ≤ Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
      calc
        h = c * (h / c) := (mul_div_cancel₀ h hc0).symm
        _ ≤ c * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :=
          mul_le_mul_of_nonneg_left hle hc.le
    · rw [hg2, hemiellipsoidHeight_apply]
      have hsq : 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 ≤ (H / c) ^ 2 := by
        rwa [div_pow]
      have hle : Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) ≤ H / c :=
        Real.sqrt_le_iff.mpr ⟨div_nonneg hH0.le hc.le, hsq⟩
      calc
        c * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) ≤ c * (H / c) :=
          mul_le_mul_of_nonneg_left hle hc.le
        _ = H := mul_div_cancel₀ H hc0
  · intro hq
    rcases mem_hemiellipsoidFrustum_iff.mp hq with ⟨hq_ell, hh_q, hq_H⟩
    rw [mem_ellipsoidSurfaceSet_iff] at hq_ell
    refine ⟨MinimalSurface.horizontalProj q, ?_, ?_⟩
    · rw [mem_ellipticalAnnulus_iff, hbeta_sq, hgamma_sq,
        MinimalSurface.horizontalProj_apply_zero, MinimalSurface.horizontalProj_apply_one]
      have hq0 : 0 ≤ q 2 := hh.le.trans hh_q
      have h1 : q 0 ^ 2 / a ^ 2 + q 1 ^ 2 / b ^ 2 = 1 - q 2 ^ 2 / c ^ 2 := by linarith
      rw [h1]
      have hsq1 : h ^ 2 ≤ q 2 ^ 2 := sq_le_sq' (by linarith) hh_q
      have hsq2 : q 2 ^ 2 ≤ H ^ 2 := sq_le_sq' (by linarith) hq_H
      constructor
      · have : q 2 ^ 2 / c ^ 2 ≤ H ^ 2 / c ^ 2 :=
          div_le_div_of_nonneg_right hsq2 (sq_nonneg c)
        linarith
      · have : h ^ 2 / c ^ 2 ≤ q 2 ^ 2 / c ^ 2 :=
          div_le_div_of_nonneg_right hsq1 (sq_nonneg c)
        linarith
    · refine MinimalSurface.eq_iff_horizontalProj_and_heightCoord.mpr ⟨?_, ?_⟩
      · exact MinimalSurface.horizontalProj_graphImmersion _ _
      · rw [MinimalSurface.heightCoord_graphImmersion, hemiellipsoidHeight_apply,
          MinimalSurface.horizontalProj_apply_zero, MinimalSurface.horizontalProj_apply_one,
          MinimalSurface.heightCoord_apply]
        have hrad : 1 - q 0 ^ 2 / a ^ 2 - q 1 ^ 2 / b ^ 2 = (q 2 / c) ^ 2 := by
          rw [div_pow]; linarith
        rw [hrad, Real.sqrt_sq (div_nonneg (hh.le.trans hh_q) hc.le), mul_div_cancel₀ _ hc0]

private theorem hasFDerivAt_hemiellipsoidHeight {a b c : ℝ} {p : ℝ²}
    (hp : 0 < 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :
    HasFDerivAt (hemiellipsoidHeight a b c)
      ((-c * p 0 / (a ^ 2 * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (-c * p 1 / (b ^ 2 * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2))) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
  have hp0 : HasFDerivAt (fun x : ℝ² ↦ x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun x : ℝ² ↦ x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq0 : HasFDerivAt (fun x : ℝ² ↦ x 0 ^ 2 / a ^ 2)
      ((2 * p 0 / a ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
    have hpow := (hp0.fun_mul hp0).const_mul ((a ^ 2)⁻¹)
    have hpow' : HasFDerivAt (fun x : ℝ² ↦ x 0 ^ 2 / a ^ 2)
        ((a ^ 2)⁻¹ • (p 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          p 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) p := by
      refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [sq, div_eq_inv_mul]
    refine hpow'.congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  have hsq1 : HasFDerivAt (fun x : ℝ² ↦ x 1 ^ 2 / b ^ 2)
      ((2 * p 1 / b ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p := by
    have hpow := (hp1.fun_mul hp1).const_mul ((b ^ 2)⁻¹)
    have hpow' : HasFDerivAt (fun x : ℝ² ↦ x 1 ^ 2 / b ^ 2)
        ((b ^ 2)⁻¹ • (p 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) +
          p 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) p := by
      refine hpow.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [sq, div_eq_inv_mul]
    refine hpow'.congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  have hrad : HasFDerivAt (fun x : ℝ² ↦ 1 - x 0 ^ 2 / a ^ 2 - x 1 ^ 2 / b ^ 2)
      (-((2 * p 0 / a ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
        (2 * p 1 / b ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    ((hasFDerivAt_const (1 : ℝ) p).sub hsq0).sub hsq1 |>.congr_fderiv (by simp)
  have hsqrt := (Real.hasDerivAt_sqrt hp.ne').comp_hasFDerivAt p hrad
  have hfull := hsqrt.const_mul c
  have hsqrt_ne : Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hp).ne'
  rw [hemiellipsoidHeight_def]
  refine hfull.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, FunLike.coe_sub, FunLike.coe_neg, Pi.sub_apply, Pi.neg_apply,
    PiLp.proj_apply, smul_eq_mul]
  field_simp [hsqrt_ne]
  ring

/-- Differentiability of `hemiellipsoidHeight a b c` on the interior elliptical disk
`1 - p₀² / a² - p₁² / b² > 0`. -/
theorem differentiableAt_hemiellipsoidHeight {a b c : ℝ} {p : ℝ²}
    (hp : 0 < 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :
    DifferentiableAt ℝ (hemiellipsoidHeight a b c) p :=
  (hasFDerivAt_hemiellipsoidHeight hp).differentiableAt

/-- First partial derivative `∂z / ∂x` of `hemiellipsoidHeight` (Eq. 3.3, `Frustum.tex:402`). -/
theorem partialX_hemiellipsoidHeight {a b c : ℝ} {p : ℝ²}
    (hp : 0 < 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :
    MinimalSurface.partialX (hemiellipsoidHeight a b c) p =
      -c * p 0 / (a ^ 2 * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)) := by
  rw [MinimalSurface.partialX_def, (hasFDerivAt_hemiellipsoidHeight hp).fderiv]
  simp

/-- Second partial derivative `∂z / ∂y` of `hemiellipsoidHeight` (Eq. 3.3, `Frustum.tex:402`). -/
theorem partialY_hemiellipsoidHeight {a b c : ℝ} {p : ℝ²}
    (hp : 0 < 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :
    MinimalSurface.partialY (hemiellipsoidHeight a b c) p =
      -c * p 1 / (b ^ 2 * Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)) := by
  rw [MinimalSurface.partialY_def, (hasFDerivAt_hemiellipsoidHeight hp).fderiv]
  simp

/-- Explicit formula for the parametric surface area element of the hemiellipsoid graph
(Eq. `a12.9` / Eq. 3.5, `Frustum.tex:231, 423`). -/
theorem surfaceAreaElement_hemiellipsoidGraph {a b c : ℝ} {p : ℝ²}
    (ha : a ≠ 0) (hb : b ≠ 0) (hp : 0 < 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :
    ParametricSurface.surfaceAreaElement
        (TauCeti.graphImmersion (hemiellipsoidHeight a b c)) p =
      Real.sqrt (1 + c ^ 2 * p 0 ^ 2 / (a ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)) +
        c ^ 2 * p 1 ^ 2 / (b ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2))) := by
  have hdiff : DifferentiableAt ℝ (hemiellipsoidHeight a b c) p :=
    differentiableAt_hemiellipsoidHeight hp
  rw [ParametricSurface.surfaceAreaElement_def,
    MinimalSurface.norm_normalCross_graphImmersion hdiff,
    MinimalSurface.graphAreaElement_eq_sqrt_partials, partialX_hemiellipsoidHeight hp,
    partialY_hemiellipsoidHeight hp]
  have hsqrt_sq : Real.sqrt (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) ^ 2 =
      1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 := Real.sq_sqrt hp.le
  congr 1
  simp_rw [div_pow, mul_pow, hsqrt_sq]
  have hr_ne : 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 ≠ 0 := hp.ne'
  field_simp [ha, hb, hr_ne]

/-! ### 2. Measure Finiteness and Elliptical / Circular / Polar Integral Reductions -/

private lemma differentiableAt_graphImmersion_of_differentiableAt {u : ℝ² → ℝ} {p : ℝ²}
    (hu : DifferentiableAt ℝ u p) : DifferentiableAt ℝ (TauCeti.graphImmersion u) p := by
  have heq : TauCeti.graphImmersion u =
      fun x ↦ MinimalSurface.horizontalIncl.toContinuousLinearMap x +
        u x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    funext (MinimalSurface.graphImmersion_eq_horizontalIncl_add u)
  rw [heq]
  exact MinimalSurface.horizontalIncl.toContinuousLinearMap.differentiableAt.add
    (hu.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))

private lemma ellipticalAnnulus_interior_bound {a b c h H : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c)
    {p : ℝ²} (hp : p ∈ ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)) :
    h ^ 2 / c ^ 2 ≤ 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 ∧
      0 < 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 := by
  have hgamma_sq : frustumGamma c h ^ 2 = 1 - h ^ 2 / c ^ 2 :=
    frustumGamma_sq hc.ne' (sq_le_sq' (by linarith) (hhH.le.trans hHc.le))
  rw [mem_ellipticalAnnulus_iff, hgamma_sq] at hp
  have h1 : h ^ 2 / c ^ 2 ≤ 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2 := by linarith
  have h2 : 0 < h ^ 2 / c ^ 2 := div_pos (sq_pos_of_pos hh) (sq_pos_of_pos hc)
  exact ⟨h1, h2.trans_le h1⟩

private noncomputable def ellipticalAreaDensity (a b c : ℝ) (p : ℝ²) : ℝ :=
  Real.sqrt (1 + c ^ 2 * p 0 ^ 2 / (a ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)) +
    c ^ 2 * p 1 ^ 2 / (b ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)))

private noncomputable def circularAreaDensity (a b c : ℝ) (q : ℝ²) : ℝ :=
  Real.sqrt (1 + c ^ 2 * q 0 ^ 2 / (a ^ 2 * (1 - q 0 ^ 2 - q 1 ^ 2)) +
    c ^ 2 * q 1 ^ 2 / (b ^ 2 * (1 - q 0 ^ 2 - q 1 ^ 2)))

private lemma continuousOn_ellipticalAreaDensity {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    ContinuousOn (ellipticalAreaDensity a b c)
      (ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)) := by
  have h0 : Continuous (fun p : ℝ² ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun p : ℝ² ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hrad_cont : Continuous (fun p : ℝ² ↦ 1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) :=
    (continuous_const.sub ((h0.pow 2).div_const _)).sub ((h1.pow 2).div_const _)
  have hden0 : ∀ p ∈ ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h),
      a ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) ≠ 0 := fun p hp ↦
    mul_ne_zero (pow_ne_zero 4 ha.ne')
      (ellipticalAnnulus_interior_bound hc hh hhH hHc hp).2.ne'
  have hden1 : ∀ p ∈ ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h),
      b ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2) ≠ 0 := fun p hp ↦
    mul_ne_zero (pow_ne_zero 4 hb.ne')
      (ellipticalAnnulus_interior_bound hc hh hhH hHc hp).2.ne'
  have ht1 : ContinuousOn (fun p : ℝ² ↦
      c ^ 2 * p 0 ^ 2 / (a ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)))
      (ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)) :=
    ContinuousOn.div (continuous_const.mul (h0.pow 2)).continuousOn
      (continuous_const.mul hrad_cont).continuousOn hden0
  have ht2 : ContinuousOn (fun p : ℝ² ↦
      c ^ 2 * p 1 ^ 2 / (b ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)))
      (ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)) :=
    ContinuousOn.div (continuous_const.mul (h1.pow 2)).continuousOn
      (continuous_const.mul hrad_cont).continuousOn hden1
  exact ((continuousOn_const.add ht1).add ht2).sqrt

private lemma isCompact_ellipticalAnnulus_of_pos {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    IsCompact (ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_ellipticalAnnulus _ _ _ _) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ²)]
  refine ⟨√(a ^ 2 + b ^ 2), fun p hp ↦ ?_⟩
  have hrad := (ellipticalAnnulus_interior_bound hc hh hhH hHc hp).2
  have hpx : p 0 ^ 2 / a ^ 2 ≤ 1 := by
    have : 0 ≤ p 1 ^ 2 / b ^ 2 := by positivity
    linarith
  have hpy : p 1 ^ 2 / b ^ 2 ≤ 1 := by
    have : 0 ≤ p 0 ^ 2 / a ^ 2 := by positivity
    linarith
  have hx : p 0 ^ 2 ≤ a ^ 2 := (div_le_one (sq_pos_of_pos ha)).mp hpx
  have hy : p 1 ^ 2 ≤ b ^ 2 := (div_le_one (sq_pos_of_pos hb)).mp hpy
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  linarith

private lemma integrableOn_ellipticalAreaDensity {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    IntegrableOn (ellipticalAreaDensity a b c)
      (ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)) :=
  (continuousOn_ellipticalAreaDensity ha hb hc hh hhH hHc).integrableOn_compact
    (isCompact_ellipticalAnnulus_of_pos ha hb hc hh hhH hHc)

private lemma euclideanHausdorffMeasure_hemiellipsoidFrustum_eq_lintegral {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    μHE[2] (hemiellipsoidFrustum a b c h H) =
      ∫⁻ p in ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h),
        ENNReal.ofReal (ellipticalAreaDensity a b c p) := by
  let E := ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h)
  rw [← graphImmersion_image_ellipticalAnnulus hc hh hhH hHc]
  have hdiff : ∀ p ∈ E,
      DifferentiableAt ℝ (TauCeti.graphImmersion (hemiellipsoidHeight a b c)) p :=
    fun p hp ↦ differentiableAt_graphImmersion_of_differentiableAt
      (differentiableAt_hemiellipsoidHeight
        (ellipticalAnnulus_interior_bound hc hh hhH hHc hp).2)
  have hreg : ∀ p ∈ E,
      ParametricSurface.surfaceAreaElement
        (TauCeti.graphImmersion (hemiellipsoidHeight a b c)) p ≠ 0 := by
    intro p hp
    rw [surfaceAreaElement_hemiellipsoidGraph ha.ne' hb.ne'
      (ellipticalAnnulus_interior_bound hc hh hhH hHc hp).2]
    have hpos : 0 < 1 + c ^ 2 * p 0 ^ 2 / (a ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)) +
        c ^ 2 * p 1 ^ 2 / (b ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)) := by
      have hp_pos := (ellipticalAnnulus_interior_bound hc hh hhH hHc hp).2
      positivity
    exact (Real.sqrt_pos.mpr hpos).ne'
  have hinj : Set.InjOn (TauCeti.graphImmersion (hemiellipsoidHeight a b c)) E :=
    fun x _ y _ hxy ↦ by
      have := congrArg MinimalSurface.horizontalProj hxy
      simpa [MinimalSurface.horizontalProj_graphImmersion] using this
  rw [ParametricSurface.euclideanHausdorffMeasure_image_eq_lintegral_surfaceAreaElement
    (measurableSet_ellipticalAnnulus _ _ _ _) hdiff hreg hinj]
  refine setLIntegral_congr_fun (measurableSet_ellipticalAnnulus _ _ _ _) fun p hp ↦ ?_
  rw [surfaceAreaElement_hemiellipsoidGraph ha.ne' hb.ne'
    (ellipticalAnnulus_interior_bound hc hh hhH hHc hp).2]
  rfl

/-- Finiteness of the 2-dimensional Hausdorff measure of `hemiellipsoidFrustum a b c h H`. -/
theorem measure_hemiellipsoidFrustum_ne_top {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    μHE[2] (hemiellipsoidFrustum a b c h H) ≠ ⊤ := by
  rw [euclideanHausdorffMeasure_hemiellipsoidFrustum_eq_lintegral ha hb hc hh hhH hHc]
  exact (integrableOn_ellipticalAreaDensity ha hb hc hh hhH hHc).setLIntegral_lt_top.ne

/-- Elliptical area integral representation of `frustumCurvedSurfaceArea`
(Eq. 3.5, `Frustum.tex:423`). -/
theorem frustumCurvedSurfaceArea_eq_elliptical_integral {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    frustumCurvedSurfaceArea a b c h H =
      ∫ p in ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h),
        Real.sqrt (1 + c ^ 2 * p 0 ^ 2 / (a ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2)) +
          c ^ 2 * p 1 ^ 2 / (b ^ 4 * (1 - p 0 ^ 2 / a ^ 2 - p 1 ^ 2 / b ^ 2))) := by
  rw [frustumCurvedSurfaceArea_def,
    euclideanHausdorffMeasure_hemiellipsoidFrustum_eq_lintegral ha hb hc hh hhH hHc]
  have hint := integrableOn_ellipticalAreaDensity ha hb hc hh hhH hHc
  have hnn : 0 ≤ᵐ[volume.restrict (ellipticalAnnulus a b (frustumBeta c H) (frustumGamma c h))]
      ellipticalAreaDensity a b c :=
    Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg (measurableSet_ellipticalAnnulus _ _ _ _)
      fun _ _ ↦ Real.sqrt_nonneg _

private noncomputable def eucl2EquivProd : ℝ × ℝ ≃ᵐ ℝ² :=
  (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma eucl2EquivProd_apply (q : ℝ × ℝ) :
    eucl2EquivProd q = WithLp.toLp 2 ![q.1, q.2] := by
  ext i
  fin_cases i <;> rfl

private lemma measurePreserving_eucl2EquivProd :
    MeasurePreserving eucl2EquivProd volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private lemma frustumCurvedSurfaceArea_eq_prod_circular_integral {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    frustumCurvedSurfaceArea a b c h H =
      a * b * ∫ w in {q : ℝ × ℝ | frustumBeta c H ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧
          q.1 ^ 2 + q.2 ^ 2 ≤ frustumGamma c h ^ 2},
        Real.sqrt (1 + c ^ 2 * w.1 ^ 2 / (a ^ 2 * (1 - w.1 ^ 2 - w.2 ^ 2)) +
          c ^ 2 * w.2 ^ 2 / (b ^ 2 * (1 - w.1 ^ 2 - w.2 ^ 2))) := by
  rw [frustumCurvedSurfaceArea_eq_elliptical_integral ha hb hc hh hhH hHc]
  let β := frustumBeta c H
  let γ := frustumGamma c h
  let E : Set ℝ² := ellipticalAnnulus a b β γ
  let S_ell : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | β ^ 2 ≤ p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ∧
      p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ≤ γ ^ 2}
  let S_circ : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | β ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ γ ^ 2}
  let f_ell : ℝ × ℝ → ℝ := fun p ↦
    Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (a ^ 4 * (1 - p.1 ^ 2 / a ^ 2 - p.2 ^ 2 / b ^ 2)) +
      c ^ 2 * p.2 ^ 2 / (b ^ 4 * (1 - p.1 ^ 2 / a ^ 2 - p.2 ^ 2 / b ^ 2)))
  have hpre : S_ell = eucl2EquivProd ⁻¹' E := by
    ext p
    simp [S_ell, E, eucl2EquivProd_apply]
  have hmp : ∫ p in E, ellipticalAreaDensity a b c p = ∫ p in S_ell, f_ell p := by
    rw [hpre, ← measurePreserving_eucl2EquivProd.setIntegral_preimage_emb
      eucl2EquivProd.measurableEmbedding (ellipticalAreaDensity a b c) E]
    refine setIntegral_congr_fun (measurableSet_ellipticalAnnulus _ _ _ _ |>.preimage
      eucl2EquivProd.measurable) fun p _ ↦ ?_
    simp [ellipticalAreaDensity, f_ell, eucl2EquivProd_apply]
  change ∫ p in E, ellipticalAreaDensity a b c p = _
  rw [hmp]
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a, 0; 0, b]).toContinuousLinearMap
  have hL_apply (w : ℝ × ℝ) : L w = (a * w.1, b * w.2) := by
    simp [L, Matrix.toLin_finTwoProd_apply]
  have hL_det : L.det = a * b := by
    simp [L, Matrix.det_fin_two_of]
  have him : L '' S_circ = S_ell := by
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hL_apply]
      simpa [S_ell, S_circ, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne'),
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hb.ne')] using hw
    · intro hp
      refine ⟨(p.1 / a, p.2 / b), ?_, ?_⟩
      · simpa [S_circ, S_ell, div_pow] using hp
      · rw [hL_apply]
        ext <;> simp [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne']
  have hS_circ_meas : MeasurableSet S_circ := by
    have hc_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
    exact isClosed_Icc.preimage hc_cont |>.measurableSet
  have hL_inj : Set.InjOn L S_circ := fun x _ y _ hxy ↦ by
    rw [hL_apply, hL_apply, Prod.mk.injEq] at hxy
    exact Prod.ext ((mul_right_inj' ha.ne').mp hxy.1) ((mul_right_inj' hb.ne').mp hxy.2)
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume hS_circ_meas
    (fun w _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hL_inj]
  have hab : |L.det| = a * b := by rw [hL_det, abs_of_pos (mul_pos ha hb)]
  simp_rw [hab, smul_eq_mul]
  rw [integral_const_mul]
  refine congrArg ((a * b) * ·) (setIntegral_congr_fun hS_circ_meas fun w _ ↦ ?_)
  rw [hL_apply]
  simp only [f_ell]
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hx1 : (a * w.1) ^ 2 / a ^ 2 = w.1 ^ 2 := by field_simp [ha0]
  have hy1 : (b * w.2) ^ 2 / b ^ 2 = w.2 ^ 2 := by field_simp [hb0]
  have hx2 : c ^ 2 * (a * w.1) ^ 2 / (a ^ 4 * (1 - (a * w.1) ^ 2 / a ^ 2 -
      (b * w.2) ^ 2 / b ^ 2)) =
      c ^ 2 * w.1 ^ 2 / (a ^ 2 * (1 - w.1 ^ 2 - w.2 ^ 2)) := by
    rw [hx1, hy1]
    field_simp [ha0]
  have hy2 : c ^ 2 * (b * w.2) ^ 2 / (b ^ 4 * (1 - (a * w.1) ^ 2 / a ^ 2 -
      (b * w.2) ^ 2 / b ^ 2)) =
      c ^ 2 * w.2 ^ 2 / (b ^ 2 * (1 - w.1 ^ 2 - w.2 ^ 2)) := by
    rw [hx1, hy1]
    field_simp [hb0]
  rw [hx2, hy2]

/-- Circular area integral representation of `frustumCurvedSurfaceArea`
(Eq. 3.6, `Frustum.tex:427`). -/
theorem frustumCurvedSurfaceArea_eq_circular_integral {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    frustumCurvedSurfaceArea a b c h H =
      a * b * ∫ q in circularAnnulus (frustumBeta c H) (frustumGamma c h),
        Real.sqrt (1 + c ^ 2 * q 0 ^ 2 / (a ^ 2 * (1 - q 0 ^ 2 - q 1 ^ 2)) +
          c ^ 2 * q 1 ^ 2 / (b ^ 2 * (1 - q 0 ^ 2 - q 1 ^ 2))) := by
  rw [frustumCurvedSurfaceArea_eq_prod_circular_integral ha hb hc hh hhH hHc]
  let C : Set ℝ² := circularAnnulus (frustumBeta c H) (frustumGamma c h)
  have hpre : {q : ℝ × ℝ | frustumBeta c H ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧
      q.1 ^ 2 + q.2 ^ 2 ≤ frustumGamma c h ^ 2} = eucl2EquivProd ⁻¹' C := by
    ext q
    simp [C, eucl2EquivProd_apply]
  change _ = a * b * ∫ q in C, circularAreaDensity a b c q
  rw [hpre, ← measurePreserving_eucl2EquivProd.setIntegral_preimage_emb
    eucl2EquivProd.measurableEmbedding (circularAreaDensity a b c) C]
  refine congrArg ((a * b) * ·) (setIntegral_congr_fun
    ((measurableSet_circularAnnulus _ _).preimage eucl2EquivProd.measurable) fun _ _ ↦ ?_)
  simp [circularAreaDensity, eucl2EquivProd_apply]

private lemma polarIntegrand_eq_frustumIntegrand {a b c : ℝ} {p : ℝ × ℝ}
    (hr : 1 - p.1 ^ 2 ≠ 0) :
    p.1 * Real.sqrt (1 + c ^ 2 * (p.1 * Real.cos p.2) ^ 2 /
        (a ^ 2 * (1 - (p.1 * Real.cos p.2) ^ 2 - (p.1 * Real.sin p.2) ^ 2)) +
      c ^ 2 * (p.1 * Real.sin p.2) ^ 2 /
        (b ^ 2 * (1 - (p.1 * Real.cos p.2) ^ 2 - (p.1 * Real.sin p.2) ^ 2))) =
      frustumIntegrand a b c p.1 p.2 := by
  have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    calc
      (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
          p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hden : 1 - (p.1 * Real.cos p.2) ^ 2 - (p.1 * Real.sin p.2) ^ 2 = 1 - p.1 ^ 2 := by
    linarith
  rw [hden, frustumIntegrand_apply, mul_comm p.1]
  congr 2
  field_simp [hr]
  ring

private lemma frustumCurvedSurfaceArea_eq_polar_prod_integral {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    frustumCurvedSurfaceArea a b c h H =
      a * b * ∫ p in Set.Ioc (frustumBeta c H) (frustumGamma c h) ×ˢ Set.Ioc (-Real.pi) Real.pi,
        frustumIntegrand a b c p.1 p.2 := by
  rw [frustumCurvedSurfaceArea_eq_prod_circular_integral ha hb hc hh hhH hHc]
  let β := frustumBeta c H
  let γ := frustumGamma c h
  have hH0 : 0 ≤ H := (hh.trans hhH).le
  have hbeta_pos : 0 < β := frustumBeta_pos hH0 hHc
  have hgamma_lt : γ < 1 := frustumGamma_lt_one hc.ne' hh.ne'
  have hbg : β < γ := frustumBeta_lt_frustumGamma hh.le hhH hHc.le
  let S_circ : Set (ℝ × ℝ) := {q : ℝ × ℝ | β ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ γ ^ 2}
  let g : ℝ × ℝ → ℝ := fun q ↦
    Real.sqrt (1 + c ^ 2 * q.1 ^ 2 / (a ^ 2 * (1 - q.1 ^ 2 - q.2 ^ 2)) +
      c ^ 2 * q.2 ^ 2 / (b ^ 2 * (1 - q.1 ^ 2 - q.2 ^ 2)))
  have hpolar : ∫ q in S_circ, g q =
      ∫ p in polarCoord.target, p.1 • S_circ.indicator g (polarCoord.symm p) := by
    rw [← integral_indicator (by
      have hc_cont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
      exact isClosed_Icc.preimage hc_cont |>.measurableSet)]
    exact (integral_comp_polarCoord_symm (S_circ.indicator g)).symm
  have htarget_eq : ∫ p in polarCoord.target, p.1 • S_circ.indicator g (polarCoord.symm p) =
      ∫ p in Set.Icc β γ ×ˢ Set.Ioo (-Real.pi) Real.pi, frustumIntegrand a b c p.1 p.2 := by
    have hsub : Set.Icc β γ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hbeta_pos.trans_le hr.1, hθ⟩
    rw [← integral_indicator polarCoord.open_target.measurableSet,
      ← integral_indicator (measurableSet_Icc.prod measurableSet_Ioo)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Set.Icc β γ ×ˢ Set.Ioo (-Real.pi) Real.pi
    · have hp_t : p ∈ polarCoord.target := hsub hp
      have hsymm : polarCoord.symm p ∈ S_circ := by
        simp only [S_circ, Set.mem_ofPred_eq, polarCoord_symm_apply]
        have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
          calc
            (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
                p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
            _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [htrig]
        exact ⟨pow_le_pow_left₀ hbeta_pos.le hp.1.1 2,
          pow_le_pow_left₀ (hbeta_pos.le.trans hp.1.1) hp.1.2 2⟩
      have hr1 : 1 - p.1 ^ 2 ≠ 0 := by
        have h1 : p.1 < 1 := hp.1.2.trans_lt hgamma_lt
        have h0 : 0 ≤ p.1 := hbeta_pos.le.trans hp.1.1
        nlinarith
      rw [Set.indicator_of_mem hp_t, Set.indicator_of_mem hp, Set.indicator_of_mem hsymm,
        smul_eq_mul, polarCoord_symm_apply]
      exact polarIntegrand_eq_frustumIntegrand (a := a) (b := b) (c := c) hr1
    · rw [Set.indicator_of_notMem hp]
      by_cases hp_t : p ∈ polarCoord.target
      · have hnot : polarCoord.symm p ∉ S_circ := by
          intro hmem
          simp only [S_circ, Set.mem_ofPred_eq, polarCoord_symm_apply] at hmem
          have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            calc
              (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
                  p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
              _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
          rw [htrig] at hmem
          have hr_ge : β ≤ p.1 := (sq_le_sq₀ hbeta_pos.le hp_t.1.le).mp hmem.1
          have hr_le : p.1 ≤ γ := (sq_le_sq₀ hp_t.1.le (hbeta_pos.le.trans hbg.le)).mp hmem.2
          exact hp ⟨⟨hr_ge, hr_le⟩, hp_t.2⟩
        rw [Set.indicator_of_mem hp_t, Set.indicator_of_notMem hnot, smul_zero]
      · rw [Set.indicator_of_notMem hp_t]
  have hae : (Set.Icc β γ ×ˢ Set.Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Ioc β γ ×ˢ Set.Ioc (-Real.pi) Real.pi := by
    have h1 : (Set.Icc β γ : Set ℝ) =ᵐ[volume] Set.Ioc β γ :=
      Ioo_ae_eq_Icc.symm.trans Ioo_ae_eq_Ioc
    exact Measure.set_prod_ae_eq h1 Ioo_ae_eq_Ioc
  rw [hpolar, htarget_eq, setIntegral_congr_set hae]

private lemma integrableOn_frustumIntegrand_prod {a b c h H : ℝ}
    (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    IntegrableOn (Function.uncurry (frustumIntegrand a b c))
      (Set.uIoc (frustumBeta c H) (frustumGamma c h) ×ˢ Set.uIoc (-Real.pi) Real.pi) := by
  have hβ_pos : 0 < frustumBeta c H := frustumBeta_pos (hh.trans hhH).le hHc
  have hγ_lt : frustumGamma c h < 1 := frustumGamma_lt_one hc.ne' hh.ne'
  have hbg : frustumBeta c H ≤ frustumGamma c h :=
    (frustumBeta_lt_frustumGamma hh.le hhH hHc.le).le
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ frustumIntegrand a b c p.1 p.2)
      (Set.Icc (frustumBeta c H) (frustumGamma c h) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    (continuousOn_frustumIntegrand a b c (by linarith) hγ_lt).mono
      (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hint : IntegrableOn (Function.uncurry (frustumIntegrand a b c))
      (Set.Icc (frustumBeta c H) (frustumGamma c h) ×ˢ Set.Icc (-Real.pi) Real.pi) :=
    hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hint.mono_set ?_
  rw [Set.uIoc_of_le hbg, Set.uIoc_of_le (by linarith [Real.pi_pos])]
  exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

/-- Polar double-integral formula for `frustumCurvedSurfaceArea`
(Eq. `13x.120`, `Frustum.tex:440`). -/
theorem frustumCurvedSurfaceArea_eq_polar_integral {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    frustumCurvedSurfaceArea a b c h H =
      a * b * ∫ θ in (-Real.pi)..Real.pi,
        ∫ r in (frustumBeta c H)..(frustumGamma c h), frustumIntegrand a b c r θ := by
  have hbg : frustumBeta c H ≤ frustumGamma c h :=
    (frustumBeta_lt_frustumGamma hh.le hhH hHc.le).le
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint := integrableOn_frustumIntegrand_prod (a := a) (b := b) hc hh hhH hHc
  have hint' : IntegrableOn (fun p : ℝ × ℝ ↦ frustumIntegrand a b c p.1 p.2)
      (Set.Ioc (frustumBeta c H) (frustumGamma c h) ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
    rwa [Set.uIoc_of_le hbg, Set.uIoc_of_le hpi] at hint
  rw [frustumCurvedSurfaceArea_eq_polar_prod_integral ha hb hc hh hhH hHc]
  congr 1
  rw [Measure.volume_eq_prod] at hint' ⊢
  rw [MeasureTheory.setIntegral_prod _ hint']
  simp_rw [← intervalIntegral.integral_of_le hpi, ← intervalIntegral.integral_of_le hbg]
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap (F := frustumIntegrand a b c) hint

/-- Radial-outer polar double-integral formula for `frustumCurvedSurfaceArea`. -/
theorem frustumCurvedSurfaceArea_eq_polar_integral_swap {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    frustumCurvedSurfaceArea a b c h H =
      a * b * ∫ r in (frustumBeta c H)..(frustumGamma c h),
        ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand a b c r θ := by
  rw [frustumCurvedSurfaceArea_eq_polar_integral ha hb hc hh hhH hHc]
  congr 1
  exact (MeasureTheory.intervalIntegral_intervalIntegral_swap (F := frustumIntegrand a b c)
    (integrableOn_frustumIntegrand_prod (a := a) (b := b) hc hh hhH hHc)).symm

/-- Strict positivity of `frustumCurvedSurfaceArea` whenever `0 < a`, `0 < b`, and
`0 < h < H < c`. -/
theorem frustumCurvedSurfaceArea_pos {a b c h H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hh : 0 < h) (hhH : h < H) (hHc : H < c) :
    0 < frustumCurvedSurfaceArea a b c h H := by
  rw [frustumCurvedSurfaceArea_eq_polar_integral_swap ha hb hc hh hhH hHc]
  have hβ : 0 < frustumBeta c H := frustumBeta_pos (hh.trans hhH).le hHc
  have hbg : frustumBeta c H < frustumGamma c h :=
    frustumBeta_lt_frustumGamma hh.le hhH hHc.le
  have hγ : frustumGamma c h < 1 := frustumGamma_lt_one hc.ne' hh.ne'
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h_inner_int : ∀ r ∈ Set.Icc (frustumBeta c H) (frustumGamma c h),
      IntervalIntegrable (fun θ ↦ frustumIntegrand a b c r θ) volume (-Real.pi) Real.pi := by
    intro r _
    have hcont_r : Continuous (fun θ : ℝ ↦ frustumIntegrand a b c r θ) := by
      simp_rw [frustumIntegrand_apply]
      fun_prop
    exact hcont_r.intervalIntegrable _ _
  have h_inner_lb : ∀ r ∈ Set.Icc (frustumBeta c H) (frustumGamma c h),
      2 * Real.pi * frustumBeta c H ≤
        ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand a b c r θ := by
    intro r hr
    have hconst : ∫ _θ in (-Real.pi)..Real.pi, frustumBeta c H =
        2 * Real.pi * frustumBeta c H := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hpi
      intervalIntegrable_const (h_inner_int r hr) fun θ _ ↦ ?_
    rw [frustumIntegrand_apply]
    have hrad_ge : 1 ≤ 1 + c ^ 2 * r ^ 2 / (1 - r ^ 2) *
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2) := by
      have h1r : 0 < 1 - r ^ 2 := by
        have hr1 : r < 1 := hr.2.trans_lt hγ
        have hr0 : 0 ≤ r := hβ.le.trans hr.1
        nlinarith
      exact le_add_of_nonneg_right (by positivity)
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + c ^ 2 * r ^ 2 / (1 - r ^ 2) *
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)) :=
      Real.one_le_sqrt.mpr hrad_ge
    calc
      frustumBeta c H ≤ r := hr.1
      _ = 1 * r := (one_mul r).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt_ge (hβ.le.trans hr.1)
  have h_outer_int : IntervalIntegrable
      (fun r ↦ ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand a b c r θ)
      volume (frustumBeta c H) (frustumGamma c h) := by
    have hint := integrableOn_frustumIntegrand_prod (a := a) (b := b) hc hh hhH hHc
    rw [Set.uIoc_of_le hbg.le, Set.uIoc_of_le hpi, IntegrableOn, Measure.volume_eq_prod,
      ← Measure.prod_restrict] at hint
    have hint_int := hint.integral_prod_left
    have hcongr : (fun x ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi,
          Function.uncurry (frustumIntegrand a b c) (x, θ)) =
        fun r ↦ ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand a b c r θ := by
      funext r
      exact (intervalIntegral.integral_of_le hpi).symm
    rw [hcongr] at hint_int
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hbg.le).mpr hint_int
  have h_outer_lb : (frustumGamma c h - frustumBeta c H) * (2 * Real.pi * frustumBeta c H) ≤
      ∫ r in (frustumBeta c H)..(frustumGamma c h),
        ∫ θ in (-Real.pi)..Real.pi, frustumIntegrand a b c r θ := by
    have hconst : ∫ _r in (frustumBeta c H)..(frustumGamma c h), (2 * Real.pi * frustumBeta c H) =
        (frustumGamma c h - frustumBeta c H) * (2 * Real.pi * frustumBeta c H) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hbg.le intervalIntegrable_const h_outer_int h_inner_lb
  have hpos_lb : 0 < a * b *
      ((frustumGamma c h - frustumBeta c H) * (2 * Real.pi * frustumBeta c H)) := by
    have hgb : 0 < frustumGamma c h - frustumBeta c H := sub_pos.mpr hbg
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  exact lt_of_lt_of_le hpos_lb
    (mul_le_mul_of_nonneg_left h_outer_lb (mul_pos ha hb).le)

end Papers.arxiv_2210_07964
