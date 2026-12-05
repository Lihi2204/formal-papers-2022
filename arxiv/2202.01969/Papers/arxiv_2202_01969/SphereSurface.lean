module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Amir Tafrishi, Ankit A. Ravankar,
   Jose Salazar, Yasuhisa Hirata, "A Novel Assistive Controller Based on Differential Geometry
   for Users of the Differential-Drive Wheeled Mobile Robots", arXiv:2202.01969 (v1),
   https://arxiv.org/abs/2202.01969. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_01969.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Extrinsic Differential Geometry of the Virtual Sphere and Spherical Cap

This module formalizes the extrinsic surface geometry of the virtual sphere of radius $R_v > 0$
using `ParametricSurface.gaussCurvature`, `ParametricSurface.firstFundForm`,
`ParametricSurface.secondFundFormMat`, and `ParametricSurface.normalCross`, proving constant
Gaussian curvature $K = 1 / R_v^2$, spherical-cap surface area $S_c = 2\pi R_v^2(1 - \cos\theta_0)$,
Archimedes' hat-box height relation, cap base diameter, and the Gauss–Bonnet curvature integral
$\iint_{S_c} K \, dS = S_c / R_v^2$, and bridges those extrinsic geometric quantities directly to
`sphericalCapArea`, `sphericalCapHeight`, `sphericalCapBaseDiam`, and `projectionAngleZeta`.

## Main declarations

* `Papers.arxiv_2202_01969.sphereParam`,
  `Papers.arxiv_2202_01969.norm_normalCross_sphereParam`,
  `Papers.arxiv_2202_01969.gaussCurvature_sphereParam`: spherical-coordinate parametrization,
  area element $R_v^2 \sin\theta$, and constant Gaussian curvature $1 / R_v^2$.
* `Papers.arxiv_2202_01969.sphericalCapSurfaceArea_integral`,
  `Papers.arxiv_2202_01969.archimedes_hat_box_height`,
  `Papers.arxiv_2202_01969.spherical_cap_base_diam_eq`,
  `Papers.arxiv_2202_01969.gaussBonnet_sphericalCap_integral`: spherical-cap surface area,
  height, base diameter, and integrated Gaussian curvature identities.
* `Papers.arxiv_2202_01969.sphericalCapColatitude`,
  `Papers.arxiv_2202_01969.sphericalCapSurfaceArea_integral_eq_sphericalCapArea`,
  `Papers.arxiv_2202_01969.gaussBonnet_sphericalCap_eq_abs_angle_diff`,
  `Papers.arxiv_2202_01969.sphericalCapHeight_eq_geometric_height`,
  `Papers.arxiv_2202_01969.sphericalCapBaseDiam_eq_geometric_chord`,
  `Papers.arxiv_2202_01969.projectionAngleZeta_eq_two_arctan_sin_colatitude`: identification of
  the controller's cap area, height, base diameter, Gauss–Bonnet angle difference, and projection
  angle with the extrinsic spherical cap of colatitude
  $\theta_0 = \arccos(1 - |\Delta\psi| / (2\pi))$.

## Source correspondence

* `Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), Section IV,
  , ,
  , and .

## Formalization Notes

* None in the extrinsic spherical-cap identities; the signed-vs-unsigned angle difference in
   vs.  is analyzed in
  `SphericalCapGeometry`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_01969

open scoped ContDiff Matrix RealInnerProductSpace

/-! ### Differential Geometry of the Sphere of Radius $R_v$ -/

/-- Spherical-coordinate parametrization
$\sigma(\theta, \phi) = (R_v \sin\theta \cos\phi, R_v \sin\theta \sin\phi, R_v \cos\theta)$
of the sphere of radius `R_v` in $\mathbb{R}^3$. -/
def sphereParam (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![R_v * Real.sin (p 0) * Real.cos (p 1),
      R_v * Real.sin (p 0) * Real.sin (p 1),
      R_v * Real.cos (p 0)]

theorem sphereParam_def (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sphereParam R_v p =
      WithLp.toLp 2
        ![R_v * Real.sin (p 0) * Real.cos (p 1),
          R_v * Real.sin (p 0) * Real.sin (p 1),
          R_v * Real.cos (p 0)] := by
  rfl

@[simp]
theorem sphereParam_apply_zero (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sphereParam R_v p 0 = R_v * Real.sin (p 0) * Real.cos (p 1) := by
  rfl

@[simp]
theorem sphereParam_apply_one (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sphereParam R_v p 1 = R_v * Real.sin (p 0) * Real.sin (p 1) := by
  rfl

@[simp]
theorem sphereParam_apply_two (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sphereParam R_v p 2 = R_v * Real.cos (p 0) := by
  rfl

private theorem norm_sq_sphereParam (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖sphereParam R_v p‖ ^ 2 = R_v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp only [sphereParam_apply_zero, sphereParam_apply_one, sphereParam_apply_two]
  have h1 : Real.cos (p 1) * Real.cos (p 1) + Real.sin (p 1) * Real.sin (p 1) = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq (p 1)
  have h0 : Real.sin (p 0) * Real.sin (p 0) + Real.cos (p 0) * Real.cos (p 0) = 1 := by
    simpa [sq] using Real.sin_sq_add_cos_sq (p 0)
  calc
    R_v * Real.sin (p 0) * Real.cos (p 1) * (R_v * Real.sin (p 0) * Real.cos (p 1)) +
        R_v * Real.sin (p 0) * Real.sin (p 1) * (R_v * Real.sin (p 0) * Real.sin (p 1)) +
        R_v * Real.cos (p 0) * (R_v * Real.cos (p 0))
      = R_v ^ 2 * (Real.sin (p 0) * Real.sin (p 0) *
          (Real.cos (p 1) * Real.cos (p 1) + Real.sin (p 1) * Real.sin (p 1)) +
          Real.cos (p 0) * Real.cos (p 0)) := by ring
    _ = R_v ^ 2 := by rw [h1, mul_one, h0, mul_one]

/-- Every point of `sphereParam R_v` has Euclidean distance `R_v` from the origin for `0 ≤ R_v`. -/
theorem norm_sphereParam {R_v : ℝ} (hR : 0 ≤ R_v) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖sphereParam R_v p‖ = R_v :=
  (sq_eq_sq₀ (norm_nonneg _) hR).mp (norm_sq_sphereParam R_v p)

private noncomputable def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

private theorem hasFDerivAt_sin_coord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q ↦ Real.sin (coordProj i q)) (Real.cos (p i) • coordProj i) p :=
  (Real.hasDerivAt_sin (coordProj i p)).comp_hasFDerivAt p (coordProj i).hasFDerivAt

private theorem hasFDerivAt_cos_coord (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q ↦ Real.cos (coordProj i q)) ((-Real.sin (p i)) • coordProj i) p :=
  (Real.hasDerivAt_cos (coordProj i p)).comp_hasFDerivAt p (coordProj i).hasFDerivAt

private theorem hasFDerivAt_sphereParam (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sphereParam R_v)
      (((R_v * Real.cos (p 0) * Real.cos (p 1)) • coordProj 0 +
          (-(R_v * Real.sin (p 0) * Real.sin (p 1))) • coordProj 1).smulRight
          (EuclideanSpace.single 0 1) +
        ((R_v * Real.cos (p 0) * Real.sin (p 1)) • coordProj 0 +
          (R_v * Real.sin (p 0) * Real.cos (p 1)) • coordProj 1).smulRight
          (EuclideanSpace.single 1 1) +
        ((-(R_v * Real.sin (p 0))) • coordProj 0).smulRight
          (EuclideanSpace.single 2 1)) p := by
  let P0 := coordProj 0
  let P1 := coordProj 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : sphereParam R_v = fun q ↦
      (R_v * Real.sin (P0 q) * Real.cos (P1 q)) • e0 +
        (R_v * Real.sin (P0 q) * Real.sin (P1 q)) • e1 +
        (R_v * Real.cos (P0 q)) • e2 := by
    funext q; ext k; fin_cases k <;> simp [sphereParam_def, P0, P1, coordProj, e0, e1, e2]
  have hs0 := (hasFDerivAt_sin_coord 0 p).const_mul R_v
  have hc0 := (hasFDerivAt_cos_coord 0 p).const_mul R_v
  have hs1 := hasFDerivAt_sin_coord 1 p
  have hc1 := hasFDerivAt_cos_coord 1 p
  have h0 : HasFDerivAt (fun q ↦ (R_v * Real.sin (P0 q) * Real.cos (P1 q)) • e0)
      (((R_v * Real.cos (p 0) * Real.cos (p 1)) • P0 +
        (-(R_v * Real.sin (p 0) * Real.sin (p 1))) • P1).smulRight e0) p := by
    convert (hs0.mul hc1).smul_const e0 using 2
    ext v; simp [P0, P1, coordProj]; ring
  have h1 : HasFDerivAt (fun q ↦ (R_v * Real.sin (P0 q) * Real.sin (P1 q)) • e1)
      (((R_v * Real.cos (p 0) * Real.sin (p 1)) • P0 +
        (R_v * Real.sin (p 0) * Real.cos (p 1)) • P1).smulRight e1) p := by
    convert (hs0.mul hs1).smul_const e1 using 2
    ext v; simp [P0, P1, coordProj]; ring
  have h2 : HasFDerivAt (fun q ↦ (R_v * Real.cos (P0 q)) • e2)
      (((-(R_v * Real.sin (p 0))) • P0).smulRight e2) p := by
    convert hc0.smul_const e2 using 2
    ext v; simp [P0, coordProj]; ring
  rw [hfun]
  exact (h0.fun_add h1).fun_add h2

/-- The polar coordinate tangent vector $\partial_\theta \sigma(\theta, \phi)$ of `sphereParam`. -/
theorem paramTangent_sphereParam_zero (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.paramTangent (sphereParam R_v) p 0 =
      WithLp.toLp 2
        ![R_v * Real.cos (p 0) * Real.cos (p 1),
          R_v * Real.cos (p 0) * Real.sin (p 1),
          -(R_v * Real.sin (p 0))] := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_sphereParam R_v p).fderiv]
  ext k; fin_cases k <;> simp [coordProj]

/-- The azimuthal coordinate tangent vector $\partial_\phi \sigma(\theta, \phi)$ of
`sphereParam`. -/
theorem paramTangent_sphereParam_one (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.paramTangent (sphereParam R_v) p 1 =
      WithLp.toLp 2
        ![-(R_v * Real.sin (p 0) * Real.sin (p 1)),
          R_v * Real.sin (p 0) * Real.cos (p 1),
          0] := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_sphereParam R_v p).fderiv]
  ext k; fin_cases k <;> simp [coordProj]

/-- The unnormalized normal $\partial_\theta\sigma \times \partial_\phi\sigma$ of `sphereParam`
equals $(R_v \sin\theta) \, \sigma(\theta, \phi)$. -/
theorem normalCross_sphereParam (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.normalCross (sphereParam R_v) p =
      (R_v * Real.sin (p 0)) • sphereParam R_v p := by
  rw [ParametricSurface.normalCross_def, paramTangent_sphereParam_zero,
    paramTangent_sphereParam_one]
  have h1 : Real.cos (p 1) * Real.cos (p 1) + Real.sin (p 1) * Real.sin (p 1) = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq (p 1)
  ext k
  fin_cases k
  · simp [cross_apply]
  · simp [cross_apply]
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
      cross_apply, PiLp.smul_apply, sphereParam_apply_two, smul_eq_mul]
    calc
      R_v * Real.cos (p 0) * Real.cos (p 1) * (R_v * Real.sin (p 0) * Real.cos (p 1)) -
          R_v * Real.cos (p 0) * Real.sin (p 1) * -(R_v * Real.sin (p 0) * Real.sin (p 1))
        = R_v * Real.sin (p 0) * (R_v * Real.cos (p 0)) *
            (Real.cos (p 1) * Real.cos (p 1) + Real.sin (p 1) * Real.sin (p 1)) := by ring
      _ = R_v * Real.sin (p 0) * (R_v * Real.cos (p 0)) := by rw [h1, mul_one]

/-- The surface area element $\|\partial_\theta\sigma \times \partial_\phi\sigma\|$ of
`sphereParam R_v` equals $R_v^2 \sin\theta$ for $0 \le R_v$ and $\theta \in [0, \pi]$. -/
theorem norm_normalCross_sphereParam {R_v : ℝ} (hR : 0 ≤ R_v)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ∈ Set.Icc 0 Real.pi) :
    ‖ParametricSurface.normalCross (sphereParam R_v) p‖ = R_v ^ 2 * Real.sin (p 0) := by
  have hsin : 0 ≤ Real.sin (p 0) := Real.sin_nonneg_of_mem_Icc hp
  rw [normalCross_sphereParam, norm_smul, Real.norm_of_nonneg (mul_nonneg hR hsin),
    norm_sphereParam hR]
  ring

private theorem firstFundForm_det_sphereParam (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (ParametricSurface.firstFundForm (sphereParam R_v) p).det =
      R_v ^ 4 * Real.sin (p 0) ^ 2 := by
  rw [ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, normalCross_sphereParam,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_sphereParam]
  ring

private theorem fderiv_paramTangent_sphereParam_zero (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (sphereParam R_v) q 0) p =
      (((R_v * Real.cos (p 0)) • ((-Real.sin (p 1)) • coordProj 1) +
          Real.cos (p 1) • (R_v • ((-Real.sin (p 0)) • coordProj 0))).smulRight
          (EuclideanSpace.single 0 1) +
        ((R_v * Real.cos (p 0)) • (Real.cos (p 1) • coordProj 1) +
          Real.sin (p 1) • (R_v • ((-Real.sin (p 0)) • coordProj 0))).smulRight
          (EuclideanSpace.single 1 1) +
        (-(R_v • (Real.cos (p 0) • coordProj 0))).smulRight
          (EuclideanSpace.single 2 1)) := by
  let P0 := coordProj 0
  let P1 := coordProj 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : (fun q ↦ ParametricSurface.paramTangent (sphereParam R_v) q 0) = fun q ↦
      (R_v * Real.cos (P0 q) * Real.cos (P1 q)) • e0 +
        (R_v * Real.cos (P0 q) * Real.sin (P1 q)) • e1 +
        (-(R_v * Real.sin (P0 q))) • e2 := by
    funext q; ext k
    fin_cases k <;> simp [paramTangent_sphereParam_zero, P0, P1, coordProj, e0, e1, e2]
  have hc0 := (hasFDerivAt_cos_coord 0 p).const_mul R_v
  have hs0 := ((hasFDerivAt_sin_coord 0 p).const_mul R_v).neg
  have h0 := (hc0.mul (hasFDerivAt_cos_coord 1 p)).smul_const e0
  have h1 := (hc0.mul (hasFDerivAt_sin_coord 1 p)).smul_const e1
  have h2 := hs0.smul_const e2
  have hd : HasFDerivAt
      (fun q ↦ (R_v * Real.cos (P0 q) * Real.cos (P1 q)) • e0 +
        (R_v * Real.cos (P0 q) * Real.sin (P1 q)) • e1 +
        (-(R_v * Real.sin (P0 q))) • e2) _ p :=
    (h0.fun_add h1).fun_add h2
  rw [hfun, hd.fderiv]
  rfl

private theorem fderiv_paramTangent_sphereParam_one (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (sphereParam R_v) q 1) p =
      ((-((R_v * Real.sin (p 0)) • (Real.cos (p 1) • coordProj 1) +
          Real.sin (p 1) • (R_v • (Real.cos (p 0) • coordProj 0)))).smulRight
          (EuclideanSpace.single 0 1) +
        ((R_v * Real.sin (p 0)) • ((-Real.sin (p 1)) • coordProj 1) +
          Real.cos (p 1) • (R_v • (Real.cos (p 0) • coordProj 0))).smulRight
          (EuclideanSpace.single 1 1)) := by
  let P0 := coordProj 0
  let P1 := coordProj 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hfun : (fun q ↦ ParametricSurface.paramTangent (sphereParam R_v) q 1) = fun q ↦
      (-(R_v * Real.sin (P0 q) * Real.sin (P1 q))) • e0 +
        (R_v * Real.sin (P0 q) * Real.cos (P1 q)) • e1 := by
    funext q; ext k
    fin_cases k <;> simp [paramTangent_sphereParam_one, P0, P1, coordProj, e0, e1]
  have hs0 := (hasFDerivAt_sin_coord 0 p).const_mul R_v
  have h0 := (hs0.mul (hasFDerivAt_sin_coord 1 p)).neg.smul_const e0
  have h1 := (hs0.mul (hasFDerivAt_cos_coord 1 p)).smul_const e1
  have hd : HasFDerivAt
      (fun q ↦ (-(R_v * Real.sin (P0 q) * Real.sin (P1 q))) • e0 +
        (R_v * Real.sin (P0 q) * Real.cos (P1 q)) • e1) _ p :=
    h0.fun_add h1
  rw [hfun, hd.fderiv]
  rfl

private theorem paramSecondDeriv_sphereParam_zero_zero (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.paramSecondDeriv (sphereParam R_v) p 0 0 =
      (-1 : ℝ) • sphereParam R_v p := by
  rw [ParametricSurface.paramSecondDeriv_def, fderiv_paramTangent_sphereParam_zero]
  ext k; fin_cases k <;> simp [coordProj] <;> ring

private theorem paramSecondDeriv_sphereParam_one_one (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.paramSecondDeriv (sphereParam R_v) p 1 1 =
      WithLp.toLp 2
        ![-(R_v * Real.sin (p 0) * Real.cos (p 1)),
          -(R_v * Real.sin (p 0) * Real.sin (p 1)),
          0] := by
  rw [ParametricSurface.paramSecondDeriv_def, fderiv_paramTangent_sphereParam_one]
  ext k; fin_cases k <;> simp [coordProj]

private theorem paramSecondDeriv_sphereParam_zero_one (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.paramSecondDeriv (sphereParam R_v) p 0 1 =
      WithLp.toLp 2
        ![-(R_v * Real.cos (p 0) * Real.sin (p 1)),
          R_v * Real.cos (p 0) * Real.cos (p 1),
          0] := by
  rw [ParametricSurface.paramSecondDeriv_def, fderiv_paramTangent_sphereParam_one]
  ext k; fin_cases k <;> simp [coordProj] <;> ring

private theorem paramSecondDeriv_sphereParam_one_zero (R_v : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ParametricSurface.paramSecondDeriv (sphereParam R_v) p 1 0 =
      ParametricSurface.paramSecondDeriv (sphereParam R_v) p 0 1 := by
  rw [ParametricSurface.paramSecondDeriv_def, paramSecondDeriv_sphereParam_zero_one,
    fderiv_paramTangent_sphereParam_zero]
  ext k; fin_cases k <;> simp [coordProj]

private theorem unitNormal_sphereParam {R_v : ℝ} (hR : 0 < R_v)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ∈ Set.Ioo 0 Real.pi) :
    ParametricSurface.unitNormal (sphereParam R_v) p = R_v⁻¹ • sphereParam R_v p := by
  have hsin : 0 < Real.sin (p 0) := Real.sin_pos_of_mem_Ioo hp
  rw [ParametricSurface.unitNormal_def,
    norm_normalCross_sphereParam hR.le ⟨hp.1.le, hp.2.le⟩, normalCross_sphereParam, smul_smul]
  congr 1
  field_simp [hR.ne', hsin.ne']

/-- At every regular point $\theta \in (0, \pi)$ of the sphere of radius $R_v > 0$, the Gaussian
curvature `ParametricSurface.gaussCurvature (sphereParam R_v) p` equals $1 / R_v^2$. -/
theorem gaussCurvature_sphereParam {R_v : ℝ} (hR : 0 < R_v)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ∈ Set.Ioo 0 Real.pi) :
    ParametricSurface.gaussCurvature (sphereParam R_v) p = 1 / R_v ^ 2 := by
  have hsin : 0 < Real.sin (p 0) := Real.sin_pos_of_mem_Ioo hp
  have hnc : ParametricSurface.normalCross (sphereParam R_v) p ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_normalCross_sphereParam hR.le ⟨hp.1.le, hp.2.le⟩]
    positivity
  have hun := unitNormal_sphereParam hR hp
  have h00 : ParametricSurface.secondFundFormMat (sphereParam R_v) p 0 0 = -R_v := by
    rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_sphereParam_zero_zero, hun,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sq_sphereParam]
    field_simp [hR.ne']
  have h11 : ParametricSurface.secondFundFormMat (sphereParam R_v) p 1 1 =
      -(R_v * Real.sin (p 0) ^ 2) := by
    rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_sphereParam_one_one, hun,
      real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, sphereParam_apply_zero,
      Matrix.cons_val_zero, mul_neg, sphereParam_apply_one, Matrix.cons_val_one,
      sphereParam_apply_two, Matrix.cons_val, mul_zero, add_zero]
    have h1 : Real.cos (p 1) * Real.cos (p 1) + Real.sin (p 1) * Real.sin (p 1) = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq (p 1)
    have hdot :
        -(R_v * Real.sin (p 0) * Real.cos (p 1) * (R_v * Real.sin (p 0) * Real.cos (p 1))) +
            -(R_v * Real.sin (p 0) * Real.sin (p 1) * (R_v * Real.sin (p 0) * Real.sin (p 1))) =
          -(R_v ^ 2 * Real.sin (p 0) ^ 2) := by
      calc
        -(R_v * Real.sin (p 0) * Real.cos (p 1) * (R_v * Real.sin (p 0) * Real.cos (p 1))) +
            -(R_v * Real.sin (p 0) * Real.sin (p 1) * (R_v * Real.sin (p 0) * Real.sin (p 1)))
          = -(R_v ^ 2 * Real.sin (p 0) ^ 2) *
              (Real.cos (p 1) * Real.cos (p 1) + Real.sin (p 1) * Real.sin (p 1)) := by ring
        _ = -(R_v ^ 2 * Real.sin (p 0) ^ 2) := by rw [h1, mul_one]
    rw [hdot]
    field_simp [hR.ne']
  have h01 : ParametricSurface.secondFundFormMat (sphereParam R_v) p 0 1 = 0 := by
    rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_sphereParam_zero_one, hun,
      real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, sphereParam_apply_zero,
      Matrix.cons_val_zero, mul_neg, sphereParam_apply_one, Matrix.cons_val_one,
      sphereParam_apply_two, Matrix.cons_val, mul_zero, add_zero, mul_eq_zero, inv_eq_zero]
    right; ring
  have h10 : ParametricSurface.secondFundFormMat (sphereParam R_v) p 1 0 = 0 := by
    rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_sphereParam_one_zero,
      ← ParametricSurface.secondFundFormMat_apply, h01]
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc, Matrix.det_fin_two,
    firstFundForm_det_sphereParam, h00, h11, h01, h10]
  field_simp [hR.ne', hsin.ne']
  ring

/-! ### Spherical-Cap Surface Area, Archimedes Hat-Box, and Gauss–Bonnet Integral -/

/-- The surface area of the spherical cap of colatitude $\theta_0 \in [0, \pi]$ on the sphere of
radius $R_v \ge 0$ equals $2\pi R_v^2 (1 - \cos\theta_0)$. -/
theorem sphericalCapSurfaceArea_integral {R_v θ₀ : ℝ} (hR : 0 ≤ R_v)
    (hθ : θ₀ ∈ Set.Icc 0 Real.pi) :
    ∫ θ in (0 : ℝ)..θ₀, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖ =
      2 * Real.pi * R_v ^ 2 * (1 - Real.cos θ₀) := by
  have hcongr : Set.EqOn
      (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖)
      (fun θ ↦ (2 * Real.pi * R_v ^ 2) * Real.sin θ)
      (Set.uIcc 0 θ₀) := by
    intro θ hθ_mem
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi := by
      rw [Set.uIcc_of_le hθ.1] at hθ_mem
      exact ⟨hθ_mem.1, hθ_mem.2.trans hθ.2⟩
    have hinner : ∀ φ : ℝ,
        ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖ =
          R_v ^ 2 * Real.sin θ := fun φ ↦
      norm_normalCross_sphereParam hR (p := WithLp.toLp 2 ![θ, φ]) hθ_icc
    simp only [hinner, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_sin, Real.cos_zero]

/-- Archimedes hat-box height relation $h_c = S_c / (2\pi R_v)$ for a spherical cap of colatitude
$\theta_0$ on a sphere of radius $R_v > 0$. -/
theorem archimedes_hat_box_height {R_v : ℝ} (hR : 0 < R_v) (θ₀ : ℝ) :
    let S_cap := 2 * Real.pi * R_v ^ 2 * (1 - Real.cos θ₀)
    let h_cap := R_v * (1 - Real.cos θ₀)
    h_cap = S_cap / (2 * Real.pi * R_v) := by
  dsimp only
  field_simp [hR.ne', Real.pi_ne_zero]

/-- Spherical-cap base diameter identity $a_c = 2 R_v \sin\theta_0 = 2\sqrt{S_c / \pi - h_c^2}$
for $0 < R_v$ and $\theta_0 \in [0, \pi]$. -/
theorem spherical_cap_base_diam_eq {R_v θ₀ : ℝ} (hR : 0 < R_v)
    (hθ : θ₀ ∈ Set.Icc 0 Real.pi) :
    let S_cap := 2 * Real.pi * R_v ^ 2 * (1 - Real.cos θ₀)
    let h_cap := R_v * (1 - Real.cos θ₀)
    2 * R_v * Real.sin θ₀ = 2 * Real.sqrt (S_cap / Real.pi - h_cap ^ 2) := by
  dsimp only
  have hrad :
      2 * Real.pi * R_v ^ 2 * (1 - Real.cos θ₀) / Real.pi - (R_v * (1 - Real.cos θ₀)) ^ 2 =
        (R_v * Real.sin θ₀) ^ 2 := by
    have hsc : Real.sin θ₀ ^ 2 = 1 - Real.cos θ₀ ^ 2 := Real.sin_sq θ₀
    calc
      2 * Real.pi * R_v ^ 2 * (1 - Real.cos θ₀) / Real.pi - (R_v * (1 - Real.cos θ₀)) ^ 2
        = 2 * R_v ^ 2 * (1 - Real.cos θ₀) - (R_v * (1 - Real.cos θ₀)) ^ 2 := by
            field_simp [Real.pi_ne_zero]
      _ = R_v ^ 2 * (1 - Real.cos θ₀ ^ 2) := by ring
      _ = (R_v * Real.sin θ₀) ^ 2 := by rw [← hsc]; ring
  rw [hrad, Real.sqrt_sq (mul_nonneg hR.le (Real.sin_nonneg_of_mem_Icc hθ))]
  ring

/-- Gauss–Bonnet curvature integral over a spherical cap of colatitude $\theta_0 \in [0, \pi]$ on
the sphere of radius $R_v > 0$: $\iint_{S_c} K \, dS = S_c / R_v^2$. -/
theorem gaussBonnet_sphericalCap_integral {R_v θ₀ : ℝ} (hR : 0 < R_v)
    (hθ : θ₀ ∈ Set.Icc 0 Real.pi) :
    ∫ θ in (0 : ℝ)..θ₀, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ParametricSurface.gaussCurvature (sphereParam R_v) (WithLp.toLp 2 ![θ, φ]) *
        ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖ =
      (2 * Real.pi * R_v ^ 2 * (1 - Real.cos θ₀)) / R_v ^ 2 := by
  have hpoint : ∀ θ ∈ Set.Icc 0 Real.pi, ∀ φ : ℝ,
      ParametricSurface.gaussCurvature (sphereParam R_v) (WithLp.toLp 2 ![θ, φ]) *
        ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖ =
      (1 / R_v ^ 2) *
        ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖ := by
    intro θ hθ_icc φ
    rcases eq_or_lt_of_le hθ_icc.1 with rfl | h0
    · have hnc0 :
          ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![0, φ])‖ = 0 := by
        simpa using norm_normalCross_sphereParam hR.le (p := WithLp.toLp 2 ![0, φ]) hθ_icc
      simp [hnc0]
    · rcases eq_or_lt_of_le hθ_icc.2 with rfl | hpi
      · have hncpi :
            ‖ParametricSurface.normalCross (sphereParam R_v)
              (WithLp.toLp 2 ![Real.pi, φ])‖ = 0 := by
          simpa using
            norm_normalCross_sphereParam hR.le (p := WithLp.toLp 2 ![Real.pi, φ]) hθ_icc
        simp [hncpi]
      · rw [gaussCurvature_sphereParam hR (p := WithLp.toLp 2 ![θ, φ]) ⟨h0, hpi⟩]
  have hcongr : Set.EqOn
      (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ParametricSurface.gaussCurvature (sphereParam R_v) (WithLp.toLp 2 ![θ, φ]) *
          ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖)
      (fun θ ↦ (1 / R_v ^ 2) * (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ])‖))
      (Set.uIcc 0 θ₀) := by
    intro θ hθ_mem
    have hθ_icc : θ ∈ Set.Icc 0 Real.pi := by
      rw [Set.uIcc_of_le hθ.1] at hθ_mem
      exact ⟨hθ_mem.1, hθ_mem.2.trans hθ.2⟩
    simp only [hpoint θ hθ_icc, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    sphericalCapSurfaceArea_integral hR.le hθ]
  ring

/-! ### Bridge to Controller Spherical-Cap Functions -/

/-- Colatitude $\theta_0 = \arccos(1 - |u'_{\psi,u} - \psi| / (2\pi))$ of the spherical cap on the
virtual sphere of radius $R_v$ whose Gauss–Bonnet total curvature equals $|u'_{\psi,u} - \psi|$. -/
def sphericalCapColatitude (φ ψ : ℝ) : ℝ :=
  Real.arccos (1 - |φ - ψ| / (2 * Real.pi))

theorem sphericalCapColatitude_def (φ ψ : ℝ) :
    sphericalCapColatitude φ ψ = Real.arccos (1 - |φ - ψ| / (2 * Real.pi)) := by
  rfl

@[simp]
theorem sphericalCapColatitude_diag (ψ : ℝ) :
    sphericalCapColatitude ψ ψ = 0 := by
  simp [sphericalCapColatitude]

/-- The colatitude `sphericalCapColatitude φ ψ` lies in `[0, π]` for all angles `φ, ψ`. -/
theorem sphericalCapColatitude_mem_Icc (φ ψ : ℝ) :
    sphericalCapColatitude φ ψ ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private theorem one_sub_cos_sphericalCapColatitude {φ ψ : ℝ} (hdiff : |φ - ψ| ≤ 4 * Real.pi) :
    1 - Real.cos (sphericalCapColatitude φ ψ) = |φ - ψ| / (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h0 : 0 ≤ |φ - ψ| / (2 * Real.pi) := div_nonneg (abs_nonneg _) hpi.le
  have h2 : |φ - ψ| / (2 * Real.pi) ≤ 2 := by
    rw [div_le_iff₀ hpi]
    linarith
  rw [sphericalCapColatitude_def, Real.cos_arccos (by linarith) (by linarith)]
  ring

/-- For $0 \le R_v$ and $|u'_{\psi,u} - \psi| \le 4\pi$, the surface area integral of
`sphereParam R_v` over colatitude `[0, sphericalCapColatitude φ ψ]` equals `sphericalCapArea`. -/
theorem sphericalCapSurfaceArea_integral_eq_sphericalCapArea {R_v φ ψ : ℝ} (hR : 0 ≤ R_v)
    (hdiff : |φ - ψ| ≤ 4 * Real.pi) :
    ∫ θ in (0 : ℝ)..sphericalCapColatitude φ ψ, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
      ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ'])‖ =
      sphericalCapArea R_v φ ψ := by
  rw [sphericalCapSurfaceArea_integral hR (sphericalCapColatitude_mem_Icc φ ψ),
    one_sub_cos_sphericalCapColatitude hdiff, sphericalCapArea_def]
  field_simp [Real.pi_ne_zero]

/-- For $0 < R_v$ and $|u'_{\psi,u} - \psi| \le 4\pi$, the Gauss–Bonnet Gaussian curvature integral
over the spherical cap of colatitude `sphericalCapColatitude φ ψ` equals `|φ - ψ|`. -/
theorem gaussBonnet_sphericalCap_eq_abs_angle_diff {R_v φ ψ : ℝ} (hR : 0 < R_v)
    (hdiff : |φ - ψ| ≤ 4 * Real.pi) :
    ∫ θ in (0 : ℝ)..sphericalCapColatitude φ ψ, ∫ φ' in (0 : ℝ)..(2 * Real.pi),
      ParametricSurface.gaussCurvature (sphereParam R_v) (WithLp.toLp 2 ![θ, φ']) *
        ‖ParametricSurface.normalCross (sphereParam R_v) (WithLp.toLp 2 ![θ, φ'])‖ =
      |φ - ψ| := by
  rw [gaussBonnet_sphericalCap_integral hR (sphericalCapColatitude_mem_Icc φ ψ),
    one_sub_cos_sphericalCapColatitude hdiff]
  field_simp [hR.ne', Real.pi_ne_zero]

/-- For $0 < R_v$ and $|u'_{\psi,u} - \psi| \le 4\pi$, `sphericalCapHeight` equals the geometric
vertical height $R_v (1 - \cos\theta_0)$ of the spherical cap on `sphereParam R_v`. -/
theorem sphericalCapHeight_eq_geometric_height {R_v φ ψ : ℝ} (hR : 0 < R_v)
    (hdiff : |φ - ψ| ≤ 4 * Real.pi) :
    sphericalCapHeight R_v φ ψ = R_v * (1 - Real.cos (sphericalCapColatitude φ ψ)) := by
  rw [sphericalCapHeight_def, sphericalCapArea_def, one_sub_cos_sphericalCapColatitude hdiff]
  field_simp [hR.ne', Real.pi_ne_zero]

/-- For $0 < R_v$ and $|u'_{\psi,u} - \psi| \le 4\pi$, `sphericalCapBaseDiam` equals the geometric
chord diameter $2 R_v \sin\theta_0$ of the boundary circle of the spherical cap. -/
theorem sphericalCapBaseDiam_eq_geometric_chord {R_v φ ψ : ℝ} (hR : 0 < R_v)
    (hdiff : |φ - ψ| ≤ 4 * Real.pi) :
    sphericalCapBaseDiam R_v φ ψ = 2 * R_v * Real.sin (sphericalCapColatitude φ ψ) := by
  have hdiam := spherical_cap_base_diam_eq hR (sphericalCapColatitude_mem_Icc φ ψ)
  dsimp only at hdiam
  have hS : 2 * Real.pi * R_v ^ 2 * (1 - Real.cos (sphericalCapColatitude φ ψ)) =
      sphericalCapArea R_v φ ψ := by
    rw [one_sub_cos_sphericalCapColatitude hdiff, sphericalCapArea_def]
    field_simp [Real.pi_ne_zero]
  have hh : R_v * (1 - Real.cos (sphericalCapColatitude φ ψ)) = sphericalCapHeight R_v φ ψ :=
    (sphericalCapHeight_eq_geometric_height hR hdiff).symm
  rw [hS, hh, ← sphericalCapBaseDiam_def] at hdiam
  exact hdiam.symm

/-- For $0 < R_v$ and $|u'_{\psi,u} - \psi| \le 4\pi$, `projectionAngleZeta` equals
$2 \arctan(\sin\theta_0)$ at cap colatitude `θ₀ = sphericalCapColatitude φ ψ`. -/
theorem projectionAngleZeta_eq_two_arctan_sin_colatitude {R_v φ ψ : ℝ} (hR : 0 < R_v)
    (hdiff : |φ - ψ| ≤ 4 * Real.pi) :
    projectionAngleZeta R_v φ ψ = 2 * Real.arctan (Real.sin (sphericalCapColatitude φ ψ)) := by
  rw [projectionAngleZeta_def, sphericalCapBaseDiam_eq_geometric_chord hR hdiff]
  congr 2
  field_simp [hR.ne']

end Papers.arxiv_2202_01969

end
