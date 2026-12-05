module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher K I Williams, "The Elliptical
   Quartic Exponential Distribution: An Annular Distribution Obtained via Maximum Entropy",
   arXiv:2210.04221 (v1), https://arxiv.org/abs/2210.04221. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ParabolicCylinder
public import Papers.arxiv_2210_04221.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Normalization Constant of the Annular Quartic Exponential Distribution

This module formalizes Section 1.2 of Christopher K I Williams, *The Elliptical Quartic Exponential
Distribution: An Annular Distribution Obtained via Maximum Entropy* (`arXiv:2210.04221v1`,
`ms.tex:171-228`):

* **Eq. (5)** (`normConst_eq_spherical_integral`, `normConst_eq_roundSphereVolume_mul_integral`):
  spherical-coordinate reduction of $Z_D(\lambda_1, \lambda_2)$ to a radial integral with unit
  sphere surface area $S_{D-1} = \mathrm{roundSphereVolume}(D - 1)$, plus $S_0 = 2$ and
  $S_1 = 2\pi$.
* **Radial $y = r^2$ substitution** (`integral_rpow_mul_radialProfile_eq_half_y`,
  `integral_pow_mul_radialProfile_eq_half_y`,
  `integral_pow_mul_radialProfile_eq_parabolicCylinder`):
  reusable substitution and parabolic cylinder evaluation for arbitrary radial powers $r^{m-1}$.
* **Eq. (6)** (`normConst_eq_half_sphere_integral_y`): reduction of $Z_D(\lambda_1, \lambda_2)$
  under $y = r^2$.
* **Eq. (7)** (`gradshteyn_ryzhik_3_462_1`): Gradshteyn and Ryzhik (2007), 3.462.1.
* **Eq. (8)** (`normConst_eq_parabolicCylinder`, `normConst_eq_pi_pow_parabolicCylinder`):
  closed-form expression for $Z_D(\lambda_1, \lambda_2)$ in terms of Weber's negative-order
  parabolic cylinder function $D_{-D/2}$.
* **Eq. (9)** (`normConst_two_eq_erf`, `normConst_two_eq_erfc`, `normConst_two_zero`,
  `normConst_two_zero_one_gt_one`): closed form in $D = 2$ via `TauCeti.Real.erf` and
  `TauCeti.Real.erfc`.
* **1D specialization and O'Toole (1933) power series** (`normConst_one_eq_integral_real`,
  `normConst_one_eq_parabolicCylinder`, `normConst_hasSum`, `normConst_one_hasSum`): reduction to
  a real-line integral, the $D = 1$ parabolic cylinder form, and the convergent series expansion
  in $\lambda_1 / \sqrt{\lambda_2}$ for all $D \ge 1$ and its $D = 1$ specialization.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2210_04221

/-! ### 1. Unit sphere surface areas and spherical integral representation (Eq. (5)) -/

/-- The surface area of the unit $0$-sphere $S^0 \subset \mathbb{R}$ is $S_0 = 2$. -/
theorem roundSphereVolume_zero_eq_two : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h1 : (((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [h1, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- The surface area of the unit circle $S^1 \subset \mathbb{R}^2$ is $S_1 = 2\pi$. -/
theorem roundSphereVolume_one_eq_two_pi : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one, Real.Gamma_one, div_one]

/-- Cancellation identity $(S_{D-1} / 2) \Gamma(D / 2) = \pi^{D / 2}$ for every $D \ge 1$. -/
theorem roundSphereVolume_half_mul_Gamma {D : ℕ} (hD : 1 ≤ D) :
    (TauCeti.roundSphereVolume (D - 1) / 2) * Real.Gamma ((D : ℝ) / 2) =
      Real.pi ^ ((D : ℝ) / 2) := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hcast : (((D - 1 : ℕ) : ℝ) + 1) / 2 = (D : ℝ) / 2 := by
    rw [Nat.cast_sub hD, Nat.cast_one]
    ring
  rw [hcast]
  have hDpos : (0 : ℝ) < (D : ℝ) / 2 := by positivity
  have hG : Real.Gamma ((D : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hDpos).ne'
  field_simp

/-- Factored spherical-coordinate representation of $Z_D(\lambda_1, \lambda_2)$:
$$Z_D(\lambda_1, \lambda_2) = S_{D-1} \int_0^\infty r^{D-1}
  e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr.$$ -/
theorem normConst_eq_roundSphereVolume_mul_integral {D : ℕ} (hD : 1 ≤ D) (lam₁ lam₂ : ℝ) :
    normConst D lam₁ lam₂ =
      TauCeti.roundSphereVolume (D - 1) *
        ∫ r in Ioi (0 : ℝ), r ^ (D - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
  rw [normConst_def]
  simpa only [unnormAnnular_eq_radialProfile, radialProfile_def] using
    integral_radial_eq_roundSphereVolume_mul hD (radialProfile lam₁ lam₂)

/-- Spherical-coordinate representation of the normalization constant $Z_D(\lambda_1, \lambda_2)$:
$$Z_D(\lambda_1, \lambda_2) = \int_0^\infty S_{D-1} r^{D-1}
  e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr.$$ -/
theorem normConst_eq_spherical_integral {D : ℕ} (hD : 1 ≤ D) (lam₁ lam₂ : ℝ) :
    normConst D lam₁ lam₂ =
      ∫ r in Ioi (0 : ℝ),
        TauCeti.roundSphereVolume (D - 1) * r ^ (D - 1) *
          Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
  rw [normConst_eq_roundSphereVolume_mul_integral hD, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  ring

/-! ### 2. General $y = r^2$ substitution and parabolic cylinder evaluation -/

/-- General change of variables $y = r^2$ ($dy = 2 r\,dr$) on $(0, \infty)$ for real radial power
$\alpha - 1$:
$$\int_0^\infty r^{\alpha - 1} e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr
  = \frac{1}{2} \int_0^\infty y^{\alpha / 2 - 1} e^{\lambda_1 y - \lambda_2 y^2}\,dy.$$ -/
theorem integral_rpow_mul_radialProfile_eq_half_y (α lam₁ lam₂ : ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (α - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)) =
      (1 / 2 : ℝ) *
        ∫ y in Ioi (0 : ℝ), y ^ (α / 2 - 1) * Real.exp (lam₁ * y - lam₂ * y ^ 2) := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact sq_pos_of_pos hr
    · intro hy
      exact ⟨√y, Real.sqrt_pos.mpr hy, Real.sq_sqrt (le_of_lt hy)⟩
  have hderiv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * r) (Ioi (0 : ℝ)) r := by
    intro r _
    exact ((hasDerivAt_pow 2 r).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    have hr₁0 : 0 < r₁ := hr₁
    have hr₂0 : 0 < r₂ := hr₂
    nlinarith
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun y : ℝ ↦ y ^ (α / 2 - 1) * Real.exp (lam₁ * y - lam₂ * y ^ 2))
  rw [himg] at hsub
  have hcongr :
      (∫ r in Ioi (0 : ℝ),
        |2 * r| • ((r ^ 2) ^ (α / 2 - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * (r ^ 2) ^ 2))) =
      2 * ∫ r in Ioi (0 : ℝ), r ^ (α - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    rw [smul_eq_mul, abs_of_pos (by linarith)]
    have hpow : r * (r ^ 2) ^ (α / 2 - 1) = r ^ (α - 1) := by
      calc
        r * (r ^ 2) ^ (α / 2 - 1)
          = r ^ (1 : ℝ) * (r ^ (2 : ℝ)) ^ (α / 2 - 1) := by
            rw [Real.rpow_one, Real.rpow_two]
        _ = r ^ (1 : ℝ) * r ^ (2 * (α / 2 - 1)) := by
            rw [← Real.rpow_mul hr0.le]
        _ = r ^ (1 + 2 * (α / 2 - 1)) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ (α - 1) := by congr 1; ring
    have hr4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
    rw [hr4]
    calc
      2 * r * ((r ^ 2) ^ (α / 2 - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4))
        = 2 * ((r * (r ^ 2) ^ (α / 2 - 1)) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)) := by ring
      _ = 2 * (r ^ (α - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)) := by rw [hpow]
  rw [hcongr] at hsub
  linarith

/-- Specialization of `integral_rpow_mul_radialProfile_eq_half_y` to natural-number radial powers
$m \ge 1$ (e.g. $m = k + D$ for $k$-th radial moments):
$$\int_0^\infty r^{m - 1} e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr
  = \frac{1}{2} \int_0^\infty y^{m / 2 - 1} e^{\lambda_1 y - \lambda_2 y^2}\,dy.$$ -/
theorem integral_pow_mul_radialProfile_eq_half_y {m : ℕ} (hm : 1 ≤ m) (lam₁ lam₂ : ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (m - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)) =
      (1 / 2 : ℝ) *
        ∫ y in Ioi (0 : ℝ), y ^ ((m : ℝ) / 2 - 1) * Real.exp (lam₁ * y - lam₂ * y ^ 2) := by
  have hcongr :
      (∫ r in Ioi (0 : ℝ), r ^ (m - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)) =
        ∫ r in Ioi (0 : ℝ), r ^ ((m : ℝ) - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hexp : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [← hexp, Real.rpow_natCast]
  rw [hcongr]
  exact integral_rpow_mul_radialProfile_eq_half_y (m : ℝ) lam₁ lam₂

/-- Closed-form parabolic cylinder evaluation of radial moment integrals for any $m \ge 1$ and
$\lambda_2 > 0$:
$$\int_0^\infty r^{m - 1} e^{\lambda_1 r^2 - \lambda_2 r^4}\,dr
  = \frac{1}{2} (2 \lambda_2)^{-m / 4} \Gamma(m / 2)
    \exp\left(\frac{\lambda_1^2}{8 \lambda_2}\right)
    D_{-m / 2}\left(\frac{-\lambda_1}{\sqrt{2 \lambda_2}}\right).$$ -/
theorem integral_pow_mul_radialProfile_eq_parabolicCylinder {m : ℕ} (hm : 1 ≤ m)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (m - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)) =
      (1 / 2 : ℝ) *
        ((2 * lam₂) ^ (-(m : ℝ) / 4) * Real.Gamma ((m : ℝ) / 2) *
          Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
          Real.parabolicCylinderDNeg ((m : ℝ) / 2) (-lam₁ / √(2 * lam₂))) := by
  rw [integral_pow_mul_radialProfile_eq_half_y hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  rw [Real.integral_rpow_mul_exp_sub_sq hm_pos hlam₂ lam₁]
  have hexp : -((m : ℝ) / 2) / 2 = -(m : ℝ) / 4 := by ring
  rw [hexp]

/-! ### 3. Substituted integral and Gradshteyn--Ryzhik 3.462.1 (Eqs. (6)--(8)) -/

/-- Substituted $y = r^2$ integral form of $Z_D(\lambda_1, \lambda_2)$ for $D \ge 1$:
$$Z_D(\lambda_1, \lambda_2) = \frac{S_{D-1}}{2}
  \int_0^\infty y^{D / 2 - 1} e^{\lambda_1 y - \lambda_2 y^2}\,dy.$$ -/
theorem normConst_eq_half_sphere_integral_y {D : ℕ} (hD : 1 ≤ D) (lam₁ lam₂ : ℝ) :
    normConst D lam₁ lam₂ =
      (TauCeti.roundSphereVolume (D - 1) / 2) *
        ∫ y in Ioi (0 : ℝ), y ^ ((D : ℝ) / 2 - 1) * Real.exp (lam₁ * y - lam₂ * y ^ 2) := by
  rw [normConst_eq_roundSphereVolume_mul_integral hD,
    integral_pow_mul_radialProfile_eq_half_y hD]
  ring

/-- Gradshteyn and Ryzhik (2007), equation 3.462.1: for $\nu > 0$, $\beta > 0$, and
$\gamma \in \mathbb{R}$,
$$\int_0^\infty y^{\nu - 1} e^{-\beta y^2 - \gamma y}\,dy
  = (2 \beta)^{-\nu / 2} \Gamma(\nu) \exp\left(\frac{\gamma^2}{8 \beta}\right)
    D_{-\nu}\left(\frac{\gamma}{\sqrt{2 \beta}}\right).$$ -/
theorem gradshteyn_ryzhik_3_462_1 {ν β : ℝ} (hν : 0 < ν) (hβ : 0 < β) (γ : ℝ) :
    (∫ y in Ioi (0 : ℝ), y ^ (ν - 1) * Real.exp (-β * y ^ 2 - γ * y)) =
      (2 * β) ^ (-ν / 2) * Real.Gamma ν * Real.exp (γ ^ 2 / (8 * β)) *
        Real.parabolicCylinderDNeg ν (γ / √(2 * β)) :=
  Real.integral_rpow_mul_exp_neg_sq_sub hν hβ γ

/-- Closed-form expression for the normalization constant $Z_D(\lambda_1, \lambda_2)$ in terms
of Weber's negative-order parabolic cylinder function ($D \ge 1$, $\lambda_2 > 0$):
$$Z_D(\lambda_1, \lambda_2) = \frac{S_{D-1}}{2} (2 \lambda_2)^{-D / 4} \Gamma(D / 2)
  \exp\left(\frac{\lambda_1^2}{8 \lambda_2}\right)
  D_{-D / 2}\left(\frac{-\lambda_1}{\sqrt{2 \lambda_2}}\right).$$ -/
theorem normConst_eq_parabolicCylinder {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    normConst D lam₁ lam₂ =
      (TauCeti.roundSphereVolume (D - 1) / 2) *
        (2 * lam₂) ^ (-(D : ℝ) / 4) * Real.Gamma ((D : ℝ) / 2) *
        Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
        Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂)) := by
  rw [normConst_eq_roundSphereVolume_mul_integral hD,
    integral_pow_mul_radialProfile_eq_parabolicCylinder hD hlam₂ lam₁]
  ring

/-- Simplified $\pi^{D / 2}$ form of `normConst_eq_parabolicCylinder` obtained by cancelling
$(S_{D-1} / 2) \Gamma(D / 2) = \pi^{D / 2}$:
$$Z_D(\lambda_1, \lambda_2) = \pi^{D / 2} (2 \lambda_2)^{-D / 4}
  \exp\left(\frac{\lambda_1^2}{8 \lambda_2}\right)
  D_{-D / 2}\left(\frac{-\lambda_1}{\sqrt{2 \lambda_2}}\right).$$ -/
theorem normConst_eq_pi_pow_parabolicCylinder {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    normConst D lam₁ lam₂ =
      Real.pi ^ ((D : ℝ) / 2) * (2 * lam₂) ^ (-(D : ℝ) / 4) *
        Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
        Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂)) := by
  rw [normConst_eq_parabolicCylinder hD hlam₂ lam₁]
  have hS := roundSphereVolume_half_mul_Gamma hD
  calc
    TauCeti.roundSphereVolume (D - 1) / 2 * (2 * lam₂) ^ (-(D : ℝ) / 4) *
        Real.Gamma ((D : ℝ) / 2) * Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
        Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂))
      = (TauCeti.roundSphereVolume (D - 1) / 2 * Real.Gamma ((D : ℝ) / 2)) *
          (2 * lam₂) ^ (-(D : ℝ) / 4) * Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂)) := by ring
    _ = Real.pi ^ ((D : ℝ) / 2) * (2 * lam₂) ^ (-(D : ℝ) / 4) *
          Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
          Real.parabolicCylinderDNeg ((D : ℝ) / 2) (-lam₁ / √(2 * lam₂)) := by rw [hS]

/-! ### 4. Closed form in dimension $D = 2$ (Eq. (9)) -/

/-- Closed-form expression for the $2$-dimensional normalization constant $Z_2(\lambda_1,
\lambda_2)$ in terms of the error function `TauCeti.Real.erf`:
$$Z_2(\lambda_1, \lambda_2) = \frac{\pi}{2} \sqrt{\frac{\pi}{\lambda_2}}
  \exp\left(\frac{\lambda_1^2}{4 \lambda_2}\right)
  \left(1 - \mathrm{erf}\left(\frac{-\lambda_1}{2 \sqrt{\lambda_2}}\right)\right).$$ -/
theorem normConst_two_eq_erf {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    normConst 2 lam₁ lam₂ =
      (Real.pi / 2) * √(Real.pi / lam₂) * Real.exp (lam₁ ^ 2 / (4 * lam₂)) *
        (1 - TauCeti.Real.erf (-lam₁ / (2 * √lam₂))) := by
  rw [normConst_eq_pi_pow_parabolicCylinder (D := 2) (by decide) hlam₂ lam₁]
  have h2div2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have hneg2div4 : -((2 : ℕ) : ℝ) / 4 = -(1 / 2 : ℝ) := by norm_num
  rw [h2div2, hneg2div4, Real.rpow_one, Real.parabolicCylinderDNeg_one_eq_erf]
  have h2lam₂_pos : 0 < 2 * lam₂ := by positivity
  have hsqrt_mul : √(2 * lam₂) = √2 * √lam₂ := Real.sqrt_mul two_pos.le lam₂
  have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsqrtlam₂ : √lam₂ ≠ 0 := (Real.sqrt_pos.mpr hlam₂).ne'
  have herf_arg : (-lam₁ / √(2 * lam₂)) / √2 = -lam₁ / (2 * √lam₂) := by
    rw [hsqrt_mul, div_div]
    congr 1
    calc
      √2 * √lam₂ * √2 = (√2 * √2) * √lam₂ := by ring
      _ = 2 * √lam₂ := by rw [Real.mul_self_sqrt two_pos.le]
  have hexp :
      Real.exp (lam₁ ^ 2 / (8 * lam₂)) * Real.exp ((-lam₁ / √(2 * lam₂)) ^ 2 / 4) =
        Real.exp (lam₁ ^ 2 / (4 * lam₂)) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, neg_sq, Real.sq_sqrt h2lam₂_pos.le]
    field_simp [hlam₂.ne']
    ring
  have hpref :
      Real.pi * (2 * lam₂) ^ (-(1 / 2 : ℝ)) * √(Real.pi / 2) =
        (Real.pi / 2) * √(Real.pi / lam₂) := by
    rw [Real.rpow_neg h2lam₂_pos.le, ← Real.sqrt_eq_rpow, hsqrt_mul,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
    field_simp
    rw [Real.sq_sqrt two_pos.le]
  rw [herf_arg]
  calc
    Real.pi * (2 * lam₂) ^ (-(1 / 2 : ℝ)) * Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
        (√(Real.pi / 2) * Real.exp ((-lam₁ / √(2 * lam₂)) ^ 2 / 4) *
          (1 - TauCeti.Real.erf (-lam₁ / (2 * √lam₂))))
      = (Real.pi * (2 * lam₂) ^ (-(1 / 2 : ℝ)) * √(Real.pi / 2)) *
          (Real.exp (lam₁ ^ 2 / (8 * lam₂)) * Real.exp ((-lam₁ / √(2 * lam₂)) ^ 2 / 4)) *
          (1 - TauCeti.Real.erf (-lam₁ / (2 * √lam₂))) := by ring
    _ = (Real.pi / 2) * √(Real.pi / lam₂) * Real.exp (lam₁ ^ 2 / (4 * lam₂)) *
          (1 - TauCeti.Real.erf (-lam₁ / (2 * √lam₂))) := by rw [hpref, hexp]

/-- Equivalent form of `normConst_two_eq_erf` in terms of the complementary error function
`TauCeti.Real.erfc`:
$$Z_2(\lambda_1, \lambda_2) = \frac{\pi}{2} \sqrt{\frac{\pi}{\lambda_2}}
  \exp\left(\frac{\lambda_1^2}{4 \lambda_2}\right)
  \mathrm{erfc}\left(\frac{-\lambda_1}{2 \sqrt{\lambda_2}}\right).$$ -/
theorem normConst_two_eq_erfc {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    normConst 2 lam₁ lam₂ =
      (Real.pi / 2) * √(Real.pi / lam₂) * Real.exp (lam₁ ^ 2 / (4 * lam₂)) *
        TauCeti.Real.erfc (-lam₁ / (2 * √lam₂)) := by
  rw [normConst_two_eq_erf hlam₂ lam₁, TauCeti.Real.erfc_def]

/-- Evaluation at $\lambda_1 = 0$ in dimension $D = 2$:
$$Z_2(0, \lambda_2) = \frac{\pi}{2} \sqrt{\frac{\pi}{\lambda_2}}.$$ -/
theorem normConst_two_zero {lam₂ : ℝ} (hlam₂ : 0 < lam₂) :
    normConst 2 0 lam₂ = (Real.pi / 2) * √(Real.pi / lam₂) := by
  rw [normConst_two_eq_erf hlam₂ 0]
  simp [TauCeti.Real.erf_zero]

/-- Strict lower bound $1 < Z_2(0, 1) = \pi^{3 / 2} / 2$. -/
theorem normConst_two_zero_one_gt_one : 1 < normConst 2 0 1 := by
  rw [normConst_two_zero one_pos, div_one]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hhalf : (1 : ℝ) < Real.pi / 2 := by linarith
  have hsqrt : (1 : ℝ) < √Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  nlinarith

/-! ### 5. One-dimensional specialization and O'Toole (1933) power series -/

/-- Canonical linear isometry equivalence $\mathbb{R} \simeq_{\ell^2} \mathbb{R}^1$. -/
private def realEquivEuclideanSpaceOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv x := by
    ext i
    fin_cases i
    rfl
  norm_map' t := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq_eq_abs t

/-- In dimension $D = 1$, the normalization constant $Z_1(\lambda_1, \lambda_2)$ equals the
ordinary Lebesgue integral over $\mathbb{R}$:
$$Z_1(\lambda_1, \lambda_2) = \int_{-\infty}^\infty e^{\lambda_1 x^2 - \lambda_2 x^4}\,dx.$$ -/
theorem normConst_one_eq_integral_real (lam₁ lam₂ : ℝ) :
    normConst 1 lam₁ lam₂ = ∫ x : ℝ, Real.exp (lam₁ * x ^ 2 - lam₂ * x ^ 4) := by
  rw [normConst_def]
  have hmp : MeasurePreserving realEquivEuclideanSpaceOne :=
    realEquivEuclideanSpaceOne.measurePreserving
  have hcomp := hmp.integral_comp realEquivEuclideanSpaceOne.toHomeomorph.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 1) ↦ unnormAnnular lam₁ lam₂ x)
  rw [← hcomp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [unnormAnnular_def, realEquivEuclideanSpaceOne.norm_map, Real.norm_eq_abs, sq_abs]
  have h4 : |t| ^ 4 = t ^ 4 := by
    calc
      |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  rw [h4]

/-- One-dimensional parabolic cylinder formula for $Z_1(\lambda_1, \lambda_2)$ ($\lambda_2 > 0$),
specializing Eq. (8) with $S_0 = 2$ and $\Gamma(1 / 2) = \sqrt{\pi}$:
$$Z_1(\lambda_1, \lambda_2) = \sqrt{\pi} (2 \lambda_2)^{-1 / 4}
  \exp\left(\frac{\lambda_1^2}{8 \lambda_2}\right)
  D_{-1 / 2}\left(\frac{-\lambda_1}{\sqrt{2 \lambda_2}}\right).$$ -/
theorem normConst_one_eq_parabolicCylinder {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    normConst 1 lam₁ lam₂ =
      √Real.pi * (2 * lam₂) ^ (-(1 / 4 : ℝ)) * Real.exp (lam₁ ^ 2 / (8 * lam₂)) *
        Real.parabolicCylinderDNeg (1 / 2) (-lam₁ / √(2 * lam₂)) := by
  rw [normConst_eq_parabolicCylinder (D := 1) le_rfl hlam₂ lam₁]
  simp only [Nat.sub_self, Nat.cast_one, roundSphereVolume_zero_eq_two, Real.Gamma_one_half_eq]
  have hneg : -(1 : ℝ) / 4 = -(1 / 4 : ℝ) := by ring
  rw [hneg]
  ring

/-- Auxiliary termwise evaluation of the radial Gamma integral arising in the power series for
$Z_D(\lambda_1, \lambda_2)$. -/
private theorem integral_radial_series_term {D : ℕ} (hD : 1 ≤ D)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) (n : ℕ) :
    (∫ r in Ioi (0 : ℝ),
      (lam₁ * r ^ 2) ^ n / (n.factorial : ℝ) * (r ^ (D - 1) * Real.exp (-lam₂ * r ^ 4))) =
    (1 / 4 : ℝ) * lam₂ ^ (-(D : ℝ) / 4) *
      (Real.Gamma (((D : ℝ) + 2 * (n : ℝ)) / 4) / (n.factorial : ℝ)) *
      (lam₁ / √lam₂) ^ n := by
  have hcongr :
      (∫ r in Ioi (0 : ℝ),
        (lam₁ * r ^ 2) ^ n / (n.factorial : ℝ) * (r ^ (D - 1) * Real.exp (-lam₂ * r ^ 4))) =
      (lam₁ ^ n / (n.factorial : ℝ)) *
        ∫ r in Ioi (0 : ℝ),
          r ^ ((D : ℝ) + 2 * (n : ℝ) - 1) * Real.exp (-lam₂ * r ^ (4 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hrpow4 : r ^ (4 : ℝ) = r ^ (4 : ℕ) := Real.rpow_natCast r 4
    have hnat : ((D - 1 + 2 * n : ℕ) : ℝ) = (D : ℝ) + 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_sub hD, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hrpow : r ^ ((D : ℝ) + 2 * (n : ℝ) - 1) = r ^ (D - 1) * (r ^ 2) ^ n := by
      rw [← hnat, Real.rpow_natCast, pow_add, pow_mul]
    rw [hrpow4, hrpow, mul_pow]
    ring
  rw [hcongr]
  have hq : (-1 : ℝ) < (D : ℝ) + 2 * (n : ℝ) - 1 := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 4) hq hlam₂]
  have harg : (D : ℝ) + 2 * (n : ℝ) - 1 + 1 = (D : ℝ) + 2 * (n : ℝ) := by ring
  rw [harg]
  have hpow_split :
      lam₂ ^ (-((D : ℝ) + 2 * (n : ℝ)) / 4) =
        lam₂ ^ (-(D : ℝ) / 4) * ((√lam₂) ^ n)⁻¹ := by
    have hexp : -((D : ℝ) + 2 * (n : ℝ)) / 4 = -(D : ℝ) / 4 + -((n : ℝ) / 2) := by ring
    rw [hexp, Real.rpow_add hlam₂, Real.rpow_neg hlam₂.le]
    congr 2
    calc
      lam₂ ^ ((n : ℝ) / 2) = lam₂ ^ ((1 / 2 : ℝ) * (n : ℝ)) := by congr 1; ring
      _ = (lam₂ ^ (1 / 2 : ℝ)) ^ (n : ℝ) := Real.rpow_mul hlam₂.le _ _
      _ = (√lam₂) ^ (n : ℝ) := by rw [← Real.sqrt_eq_rpow]
      _ = (√lam₂) ^ n := Real.rpow_natCast _ n
  rw [hpow_split, div_pow, div_eq_mul_inv (lam₁ ^ n)]
  ring

/-- Convergent power-series expansion of the normalization constant $Z_D(\lambda_1, \lambda_2)$
in powers of $\lambda_1 / \sqrt{\lambda_2}$ for every $D \ge 1$, $\lambda_1 \in \mathbb{R}$, and
$\lambda_2 > 0$:
$$Z_D(\lambda_1, \lambda_2) = \sum_{n=0}^{\infty}
  \frac{S_{D-1}}{4} \lambda_2^{-D / 4}
  \frac{\Gamma((D + 2n) / 4)}{n!}
  \left(\frac{\lambda_1}{\sqrt{\lambda_2}}\right)^n.$$ -/
theorem normConst_hasSum {D : ℕ} (hD : 1 ≤ D) {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (TauCeti.roundSphereVolume (D - 1) / 4) * lam₂ ^ (-(D : ℝ) / 4) *
          (Real.Gamma (((D : ℝ) + 2 * (n : ℝ)) / 4) / (n.factorial : ℝ)) *
          (lam₁ / √lam₂) ^ n)
      (normConst D lam₁ lam₂) := by
  let F : ℕ → ℝ → ℝ := fun n r ↦
    (lam₁ * r ^ 2) ^ n / (n.factorial : ℝ) * (r ^ (D - 1) * Real.exp (-lam₂ * r ^ 4))
  let B : ℕ → ℝ → ℝ := fun n r ↦
    (|lam₁| * r ^ 2) ^ n / (n.factorial : ℝ) * (r ^ (D - 1) * Real.exp (-lam₂ * r ^ 4))
  let f : ℝ → ℝ := fun r ↦ r ^ (D - 1) * Real.exp (lam₁ * r ^ 2 - lam₂ * r ^ 4)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) := by
    intro n
    exact ((((measurable_const.mul (measurable_id.pow_const 2)).pow_const n).div_const _).mul
      ((measurable_id.pow_const _).mul
        (Real.measurable_exp.comp
          (measurable_const.mul (measurable_id.pow_const 4))))).aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖F n r‖ ≤ B n r := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have htail : 0 ≤ r ^ (D - 1) * Real.exp (-lam₂ * r ^ 4) :=
      mul_nonneg (pow_nonneg hr0.le _) (Real.exp_pos _).le
    have hfac : 0 ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
    simp only [F, B, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg htail,
      abs_of_nonneg hfac, abs_of_nonneg (sq_nonneg r)]
    exact le_rfl
  have hB_hasSum : ∀ r : ℝ, HasSum (fun n ↦ B n r)
      (r ^ (D - 1) * Real.exp (|lam₁| * r ^ 2 - lam₂ * r ^ 4)) := by
    intro r
    have hexp : HasSum (fun n : ℕ ↦ (|lam₁| * r ^ 2) ^ n / (n.factorial : ℝ))
        (Real.exp (|lam₁| * r ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (|lam₁| * r ^ 2)
    have hmul := hexp.mul_right (r ^ (D - 1) * Real.exp (-lam₂ * r ^ 4))
    convert hmul using 1
    have hsplit : |lam₁| * r ^ 2 - lam₂ * r ^ 4 = |lam₁| * r ^ 2 + -lam₂ * r ^ 4 := by ring
    rw [hsplit, Real.exp_add]
    ring
  have hB_summable : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), Summable (fun n ↦ B n r) :=
    Filter.Eventually.of_forall fun r ↦ (hB_hasSum r).summable
  have hB_int : Integrable (fun r ↦ ∑' n, B n r) (volume.restrict (Ioi (0 : ℝ))) := by
    have hbase := integrableOn_pow_mul_radialProfile (D := D) hlam₂ |lam₁| 0
    refine hbase.congr (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [(hB_hasSum r).tsum_eq, zero_add, radialProfile_def]
  have hF_lim : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), HasSum (fun n ↦ F n r) (f r) := by
    refine Filter.Eventually.of_forall fun r ↦ ?_
    have hexp : HasSum (fun n : ℕ ↦ (lam₁ * r ^ 2) ^ n / (n.factorial : ℝ))
        (Real.exp (lam₁ * r ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (lam₁ * r ^ 2)
    have hmul := hexp.mul_right (r ^ (D - 1) * Real.exp (-lam₂ * r ^ 4))
    convert hmul using 1
    simp only [f]
    have hsplit : lam₁ * r ^ 2 - lam₂ * r ^ 4 = lam₁ * r ^ 2 + -lam₂ * r ^ 4 := by ring
    rw [hsplit, Real.exp_add]
    ring
  have hsum := hasSum_integral_of_dominated_convergence B hF_meas h_bound hB_summable hB_int hF_lim
  have hscaled := hsum.mul_left (TauCeti.roundSphereVolume (D - 1))
  rw [← normConst_eq_roundSphereVolume_mul_integral hD] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  simp only [F]
  rw [integral_radial_series_term hD hlam₂ lam₁ n]
  ring

/-- **O'Toole (1933), Equation (2)** (`ms.tex:223`): convergent power-series expansion of the
$1$-dimensional normalization constant $Z_1(\lambda_1, \lambda_2)$ for $\lambda_2 > 0$:
$$Z_1(\lambda_1, \lambda_2) = \sum_{n=0}^{\infty}
  \frac{1}{2 \lambda_2^{1 / 4}}
  \frac{\Gamma((2n + 1) / 4)}{n!}
  \left(\frac{\lambda_1}{\sqrt{\lambda_2}}\right)^n.$$ -/
theorem normConst_one_hasSum {lam₂ : ℝ} (hlam₂ : 0 < lam₂) (lam₁ : ℝ) :
    HasSum
      (fun n : ℕ ↦
        (2 * lam₂ ^ (1 / 4 : ℝ))⁻¹ *
          (Real.Gamma ((2 * (n : ℝ) + 1) / 4) / (n.factorial : ℝ)) *
          (lam₁ / √lam₂) ^ n)
      (normConst 1 lam₁ lam₂) := by
  refine (normConst_hasSum (D := 1) le_rfl hlam₂ lam₁).congr_fun fun n ↦ ?_
  simp only [Nat.sub_self, Nat.cast_one, roundSphereVolume_zero_eq_two]
  have hpow : lam₂ ^ (-(1 : ℝ) / 4) = (lam₂ ^ (1 / 4 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hlam₂.le]
    congr 1
    ring
  have harg : (1 + 2 * (n : ℝ)) / 4 = (2 * (n : ℝ) + 1) / 4 := by ring
  rw [hpow, harg, mul_inv]
  ring

end Papers.arxiv_2210_04221
