module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HankelTransform
public import Papers.arxiv_2203_00996.ExteriorBenchmarks

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Interior Unit-Disk Radial Gaussian Scattering and Hankel–Bessel Wave Solution

This module formalizes the interior transient acoustic wave scattering benchmark on the open unit
disk $\mathcal{D} \subset \mathbb{R}^2$ from Aldahham and Banjai (`arXiv:2203.00996v1`, Subsection
7.3), including the off-center radial Gaussian initial displacement, its $7 \cdot 10^{-13}$
boundary decay bound on $\partial\mathcal{D}$, the exact order-zero Hankel transform and inversion
identity via the two-dimensional Gaussian Fourier transform, the smooth radial Hankel–Bessel
solution of the classical 2D wave equation, the exterior MFS source ring at $R = 11/10$, and the
divergence counterexample for the printed `dt` integration differential typo. All declarations and
theorems in this file are proved under standard Lean axioms.

## Main declarations

* **Initial Gaussian pulse and boundary machine-precision bound**:
  `interiorCenter73`, `interiorGaussianInit`, `interiorGaussianInit_boundary_le_exp`,
  `exp_neg_225_div_8_lt_seven_mul_ten_zpow_neg_13`, `interiorGaussianInit_boundary_lt`.
* **Order-zero Hankel transform and radial Hankel–Bessel wave solution**:
  `gaussianHankelSpec`, `hankelTransform_gaussian_radial_eq`, `interiorIncidentWave`,
  `interiorIncidentWave_zero`, `deriv_interiorIncidentWave_zero`,
  `interiorIncidentWave_eq_re_fourierPhys2D`, `contDiff_two_interiorIncidentWave`,
  `acousticWaveOp_interiorIncidentWave`, `satisfiesClassicalWaveEq_interiorIncidentWave`,
  `interiorDirichletData73`.
* **Exterior MFS source placement for the interior unit-disk problem ($R = 11/10$)**:
  `diskSourcePt_notMem_closure_and_sep_of_one_lt`,
  `diskSourcePt_eleven_tenths_exterior_and_sep`.
* **Subsection 7.3 integration-differential erratum witnesses**:
  `interiorLiteralDtIntegral`, `not_integrableOn_cos_mul_Ioi`,
  `interiorLiteralDtIntegral_eq_zero_ne_init`.

## Source correspondence

* `template.tex`:
  * Subsection 7.1 & Subsection 7.3 (line 521 & lines 736–737, ):
    `diskSourcePt_notMem_closure_and_sep_of_one_lt`,
    `diskSourcePt_eleven_tenths_exterior_and_sep`.
  * Subsection 7.3 (lines 713–735): `interiorCenter73`, `interiorGaussianInit`,
    `interiorGaussianInit_boundary_lt`, `gaussianHankelSpec`,
    `hankelTransform_gaussian_radial_eq`, `interiorIncidentWave`,
    `interiorIncidentWave_zero`, `deriv_interiorIncidentWave_zero`,
    `contDiff_two_interiorIncidentWave`, `acousticWaveOp_interiorIncidentWave`,
    `satisfiesClassicalWaveEq_interiorIncidentWave`, `interiorDirichletData73`.

## Formalization Notes

* **Subsection 7.3 (line 724 of `arXiv:2203.00996v1`)**: In the radial Hankel representation of the
  interior incident wave, the integration differential is printed as $dt$ instead of $dk$:
  $\int_0^\infty F(k) J_0(k r) k \cos(k t)\,dt$. Integrating literally with respect to $t$ over
  $(0, \infty)$ diverges whenever $F(k) J_0(k r) k \ne 0$ (`not_integrableOn_cos_mul_Ioi`,
  `interiorLiteralDtIntegral_eq_zero_ne_init`), whereas integrating with respect to the radial
  wavenumber $k$ (`interiorIncidentWave`) yields the exact $C^2$ solution of the 2D wave equation
  recovering the prescribed Gaussian initial displacement and zero initial velocity
  (`interiorIncidentWave_zero`, `deriv_interiorIncidentWave_zero`,
  `acousticWaveOp_interiorIncidentWave`).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Real RealInnerProductSpace

namespace Papers.arxiv_2203_00996

/-! ### Subsection 7.3: Off-Center Gaussian Initial Data and Boundary Decay -/

/-- Center $x_0 = (1/4, 0) \in \mathcal{D}$ of the initial Gaussian pulse. -/
def interiorCenter73 : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 4, 0]

/-- Definitional unfolding of `interiorCenter73`. -/
theorem interiorCenter73_def : interiorCenter73 = (!₂[1 / 4, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rw [interiorCenter73]

/-- Initial Gaussian displacement $u^{\mathrm{inc}}(x, 0) = e^{-\frac{1}{2} a^2 \|x - x_0\|^2} =
e^{-50 \|x - x_0\|^2}$ with $a = 10$ and $x_0 = (1/4, 0)$. -/
def interiorGaussianInit (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-50 * ‖x - interiorCenter73‖ ^ 2)

/-- Definitional unfolding of `interiorGaussianInit`. -/
theorem interiorGaussianInit_def (x : EuclideanSpace ℝ (Fin 2)) :
    interiorGaussianInit x = Real.exp (-50 * ‖x - interiorCenter73‖ ^ 2) := by
  rw [interiorGaussianInit]

/-- On the unit circle $\|x\| = 1$, $\|x - x_0\| \ge 3/4$, so
$u^{\mathrm{inc}}(x, 0) \le e^{-50 \cdot (3/4)^2} = e^{-225/8}$. -/
theorem interiorGaussianInit_boundary_le_exp {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    interiorGaussianInit x ≤ Real.exp (-225 / 8) := by
  rw [interiorGaussianInit_def]
  have hx0 : ‖interiorCenter73‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [interiorCenter73]
  have hdist : 3 / 4 ≤ ‖x - interiorCenter73‖ := by
    have htri := norm_sub_norm_le x interiorCenter73
    linarith
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ ‖x - interiorCenter73‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hdist 2
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Verified numerical bound $e^{-225/8} < 7 \cdot 10^{-13}$ ($e^{-225/8} \approx 6.10 \times
10^{-13}$). -/
theorem exp_neg_225_div_8_lt_seven_mul_ten_zpow_neg_13 :
    Real.exp (-225 / 8) < 7 * (10 : ℝ) ^ (-13 : ℤ) := by
  have he : (27182818 / 10000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : (27182818 / 10000000 : ℝ) ^ 28 < Real.exp 28 := by
    have h1 := pow_lt_pow_left₀ he (by norm_num) (by decide : 28 ≠ 0)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h1
  have h18 : (1 / 8 : ℝ) + 1 < Real.exp (1 / 8) :=
    Real.add_one_lt_exp (x := (1 / 8 : ℝ)) (by norm_num)
  have hexp_split : Real.exp (225 / 8) = Real.exp 28 * Real.exp (1 / 8) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hprod : (27182818 / 10000000 : ℝ) ^ 28 * (9 / 8) < Real.exp (225 / 8) := by
    rw [hexp_split]
    exact mul_lt_mul'' hpow (by linarith) (by positivity) (by positivity)
  have hnum : (10 : ℝ) ^ 13 / 7 < (27182818 / 10000000 : ℝ) ^ 28 * (9 / 8) := by norm_num
  have hlt : (10 : ℝ) ^ 13 / 7 < Real.exp (225 / 8) := hnum.trans hprod
  rw [show (-225 / 8 : ℝ) = -(225 / 8) by ring, Real.exp_neg,
    show 7 * (10 : ℝ) ^ (-13 : ℤ) = ((10 : ℝ) ^ 13 / 7)⁻¹ by norm_num]
  exact inv_strictAnti₀ (by positivity) hlt

/-- On every boundary point $\|x\| = 1$ of the unit disk,
$0 < u^{\mathrm{inc}}(x, 0) < 7 \cdot 10^{-13}$. -/
theorem interiorGaussianInit_boundary_lt {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    0 < interiorGaussianInit x ∧ interiorGaussianInit x < 7 * (10 : ℝ) ^ (-13 : ℤ) :=
  ⟨Real.exp_pos _, (interiorGaussianInit_boundary_le_exp hx).trans_lt
    exp_neg_225_div_8_lt_seven_mul_ten_zpow_neg_13⟩

/-! ### Order-Zero Hankel Transform and Radial Hankel–Bessel Wave Solution -/

/-- Explicit Hankel spectral density $F(k) = \frac{1}{100} e^{-k^2 / 200}$ of the radial Gaussian
$e^{-50 r^2}$. -/
def gaussianHankelSpec (k : ℝ) : ℝ :=
  (1 / 100 : ℝ) * Real.exp (-k ^ 2 / 200)

/-- Definitional unfolding of `gaussianHankelSpec`. -/
theorem gaussianHankelSpec_def (k : ℝ) :
    gaussianHankelSpec k = (1 / 100 : ℝ) * Real.exp (-k ^ 2 / 200) := by
  rw [gaussianHankelSpec]

@[fun_prop]
private lemma continuous_gaussianHankelSpec : Continuous gaussianHankelSpec := by
  unfold gaussianHankelSpec; fun_prop

private lemma gaussianHankelSpec_nonneg (k : ℝ) : 0 ≤ gaussianHankelSpec k := by
  rw [gaussianHankelSpec_def]; positivity

private lemma integrableOn_gaussianHankel_pow (m : ℕ) :
    IntegrableOn (fun k : ℝ ↦ k ^ m * gaussianHankelSpec k) (Ioi 0) volume := by
  have hint := (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 200 : ℝ)) (by norm_num)
    (s := (m : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) m])).const_mul (1 / 100 : ℝ)
  refine Integrable.congr hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _
  rw [Real.rpow_natCast, gaussianHankelSpec_def]
  ring_nf

/-- **Order-zero Hankel transform of the Gaussian** and its Hankel inversion identity
$\int_0^\infty F(k) J_0(k r) k \, dk = e^{-50 r^2}$, proved by bridging the radial 2D Fourier
transform `MeasureTheory.fourier_angularMode` with the 2D Gaussian Fourier transform
`fourier_gaussian_innerProductSpace`. -/
theorem hankelTransform_gaussian_radial_eq (r : ℝ) :
    (MeasureTheory.hankelTransform 0 (fun s : ℝ ↦ (Real.exp (-50 * s ^ 2) : ℂ)) r =
      (gaussianHankelSpec r : ℂ)) ∧
    (∫ k in Ioi (0 : ℝ), gaussianHankelSpec k * Real.besselJ 0 (k * r) * k =
      Real.exp (-50 * r ^ 2)) := by
  let W : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Complex.exp (-(50 : ℂ) * (‖x‖ : ℂ) ^ 2)
  have hW_polar : ∀ s > 0, ∀ θ, W (MeasureTheory.polarVec2D s θ) =
      (Real.exp (-50 * s ^ 2) : ℂ) * Complex.exp (Complex.I * (0 : ℤ) * θ) := fun s hs θ ↦ by
    dsimp only [W]
    rw [MeasureTheory.norm_polarVec2D_of_nonneg hs.le, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hW_int : Integrable W volume := by
    simpa [W] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 2)) (b := (50 : ℂ)) (by norm_num) 0 0
  have hfour1 := MeasureTheory.fourier_angularMode hW_polar hW_int (r / (2 * Real.pi)) 0
  have hfour2 := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2)) (b := (50 : ℂ))
    (by norm_num) (MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0)
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℂ) / 2 = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have h2pi_mul : 2 * Real.pi * (r / (2 * Real.pi)) = r := by
    field_simp [Real.pi_ne_zero]
  simp only [zpow_zero, mul_one, Int.cast_zero, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero] at hfour1
  rw [h2pi_mul] at hfour1
  change 𝓕 W (MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0) = _ at hfour2
  rw [hdim, Complex.cpow_one] at hfour2
  have hnorm_sq : (‖MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0‖ : ℂ) ^ 2 =
      (((r / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) := by
    norm_cast
    rw [MeasureTheory.norm_polarVec2D, sq_abs]
  have hf_eq := hfour1.symm.trans hfour2
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfwd : MeasureTheory.hankelTransform 0 (fun s : ℝ ↦ (Real.exp (-50 * s ^ 2) : ℂ)) r =
      (gaussianHankelSpec r : ℂ) := by
    have hmul : 2 * (Real.pi : ℂ) *
        MeasureTheory.hankelTransform 0 (fun s : ℝ ↦ (Real.exp (-50 * s ^ 2) : ℂ)) r =
        2 * (Real.pi : ℂ) * (gaussianHankelSpec r : ℂ) := by
      rw [hf_eq, hnorm_sq, gaussianHankelSpec_def, Complex.ofReal_mul, Complex.ofReal_exp]
      have hreal : -(Real.pi) ^ 2 * ((r / (2 * Real.pi)) ^ 2) / 50 = -r ^ 2 / 200 := by
        field_simp [Real.pi_ne_zero]; ring
      have harg : -(Real.pi : ℂ) ^ 2 * (((r / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) / (50 : ℂ) =
          ((-r ^ 2 / 200 : ℝ) : ℂ) := by
        exact_mod_cast hreal
      rw [harg]
      norm_num; ring
    exact mul_left_cancel₀ h2pi_ne hmul
  refine ⟨hfwd, ?_⟩
  let G : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun ξ ↦ (1 / 100 : ℂ) * Complex.exp (-(1 / 200 : ℂ) * (‖ξ‖ : ℂ) ^ 2)
  have hG_polar : ∀ k > 0, ∀ φ, G (MeasureTheory.polarVec2D k φ) =
      (gaussianHankelSpec k : ℂ) * Complex.exp (Complex.I * (0 : ℤ) * φ) := fun k hk φ ↦ by
    dsimp only [G]
    rw [MeasureTheory.norm_polarVec2D_of_nonneg hk.le, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, gaussianHankelSpec_def, Complex.ofReal_mul, Complex.ofReal_exp]
    have harg : -(1 / 200 : ℂ) * (k : ℂ) ^ 2 = ((-k ^ 2 / 200 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]
    norm_num
  have hG_int : Integrable G volume := by
    have h0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 2)) (b := (1 / 200 : ℂ)) (by norm_num) 0 0
    simpa [G] using h0.const_mul (1 / 100 : ℂ)
  have hinv1 := MeasureTheory.fourier_angularMode hG_polar hG_int (r / (2 * Real.pi)) 0
  have hinv2 : 𝓕 G (MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0) =
      (1 / 100 : ℂ) * ((Real.pi / (1 / 200 : ℂ)) ^ (1 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * ‖MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0‖ ^ 2 /
          (1 / 200 : ℂ))) := by
    have hsmul : 𝓕 G (MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0) =
        (1 / 100 : ℂ) * 𝓕 (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (-(1 / 200 : ℂ) * (‖ξ‖ : ℂ) ^ 2))
          (MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0) := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [G]
      simp_rw [Circle.smul_def]
      ring
    rw [hsmul]
    congr 1
    simpa [hdim] using fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2))
      (b := (1 / 200 : ℂ)) (by norm_num) (MeasureTheory.polarVec2D (r / (2 * Real.pi)) 0)
  simp only [zpow_zero, mul_one, Int.cast_zero, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero] at hinv1
  rw [h2pi_mul] at hinv1
  rw [Complex.cpow_one, hnorm_sq] at hinv2
  have hinv_eq := hinv1.symm.trans hinv2
  have hH_eq : MeasureTheory.hankelTransform 0 (fun k : ℝ ↦ (gaussianHankelSpec k : ℂ)) r =
      (Real.exp (-50 * r ^ 2) : ℂ) := by
    have hmul : 2 * (Real.pi : ℂ) *
        MeasureTheory.hankelTransform 0 (fun k : ℝ ↦ (gaussianHankelSpec k : ℂ)) r =
        2 * (Real.pi : ℂ) * (Real.exp (-50 * r ^ 2) : ℂ) := by
      rw [hinv_eq, Complex.ofReal_exp]
      have hreal : -(Real.pi) ^ 2 * ((r / (2 * Real.pi)) ^ 2) / (1 / 200) = -50 * r ^ 2 := by
        field_simp [Real.pi_ne_zero]; ring
      have harg : -(Real.pi : ℂ) ^ 2 * (((r / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) / (1 / 200 : ℂ) =
          ((-50 * r ^ 2 : ℝ) : ℂ) := by
        rw [show (1 / 200 : ℂ) = ((1 / 200 : ℝ) : ℂ) by norm_num]
        exact_mod_cast hreal
      rw [harg]
      norm_num; ring
    exact mul_left_cancel₀ h2pi_ne hmul
  have hre := congrArg Complex.re hH_eq
  rw [MeasureTheory.hankelTransform_def] at hre
  have hcast : (∫ k in Ioi (0 : ℝ),
      (gaussianHankelSpec k : ℂ) * (Real.besselJ (0 : ℤ) (k * r) : ℂ) * (k : ℂ)) =
      ((∫ k in Ioi (0 : ℝ), gaussianHankelSpec k * Real.besselJ 0 (k * r) * k : ℝ) : ℂ) :=
    (setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by simp).trans integral_complex_ofReal
  rw [hcast, Complex.ofReal_re, Complex.ofReal_re] at hre
  exact hre

/-- Radial Hankel–Bessel representation of the interior incident wave
$u^{\mathrm{inc}}(x, t) = \int_0^\infty F(k) J_0(k \|x - x_0\|) k \cos(k t)\,dk$. -/
def interiorIncidentWave (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ k in Ioi (0 : ℝ),
    gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k * Real.cos (k * t)

/-- Definitional unfolding of `interiorIncidentWave`. -/
theorem interiorIncidentWave_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    interiorIncidentWave x t =
      ∫ k in Ioi (0 : ℝ),
        gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k *
          Real.cos (k * t) := by
  rw [interiorIncidentWave]

/-- **Initial displacement recovery** $u^{\mathrm{inc}}(x, 0) = e^{-50 \|x - x_0\|^2}$ for all
$x \in \mathbb{R}^2$. -/
theorem interiorIncidentWave_zero (x : EuclideanSpace ℝ (Fin 2)) :
    interiorIncidentWave x 0 = interiorGaussianInit x := by
  rw [interiorIncidentWave_def, interiorGaussianInit_def]
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact (hankelTransform_gaussian_radial_eq ‖x - interiorCenter73‖).2

private lemma mul_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a| * |b| ≤ 1 :=
  (mul_le_mul ha hb (abs_nonneg b) zero_le_one).trans_eq (one_mul 1)

private lemma continuous_besselJ_zero_mul (r : ℝ) :
    Continuous fun k : ℝ ↦ Real.besselJ 0 (k * r) := by
  simpa [Function.comp_def] using
    (Real.continuous_besselJ_int 0).comp (continuous_id.mul continuous_const)

private lemma norm_gaussianHankel_besselJ_mul_le {k r u : ℝ} (hk : 0 < k) (m : ℕ)
    (hu : |u| ≤ 1) :
    ‖gaussianHankelSpec k * Real.besselJ 0 (k * r) * k ^ m * u‖ ≤
      k ^ m * gaussianHankelSpec k := by
  have hJ : |Real.besselJ 0 (k * r)| ≤ 1 := by
    simpa using Real.abs_besselJ_int_le_one 0 (k * r)
  have hF_pos := gaussianHankelSpec_nonneg k
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hF_pos,
    abs_of_pos (pow_pos hk m)]
  calc gaussianHankelSpec k * |Real.besselJ 0 (k * r)| * k ^ m * |u|
      = (k ^ m * gaussianHankelSpec k) * (|Real.besselJ 0 (k * r)| * |u|) := by ring
    _ ≤ (k ^ m * gaussianHankelSpec k) * 1 :=
        mul_le_mul_of_nonneg_left (mul_abs_le_one hJ hu)
          (mul_nonneg (pow_pos hk m).le hF_pos)
    _ = k ^ m * gaussianHankelSpec k := mul_one _

private lemma hasDerivAt_interiorIncidentWave_time (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (interiorIncidentWave x)
      (∫ k in Ioi (0 : ℝ),
        -(gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k ^ 2 *
          Real.sin (k * t))) t := by
  let r := ‖x - interiorCenter73‖
  let F : ℝ → ℝ → ℝ := fun τ k ↦
    gaussianHankelSpec k * Real.besselJ 0 (k * r) * k * Real.cos (k * τ)
  let F' : ℝ → ℝ → ℝ := fun τ k ↦
    -(gaussianHankelSpec k * Real.besselJ 0 (k * r) * k ^ 2 * Real.sin (k * τ))
  have hJ_cont := continuous_besselJ_zero_mul r
  have hF_cont : ∀ τ, Continuous (F τ) := fun τ ↦ by dsimp only [F]; fun_prop
  have hF'_cont : ∀ τ, Continuous (F' τ) := fun τ ↦ by dsimp only [F']; fun_prop
  have hmeas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun τ ↦ (hF_cont τ).aestronglyMeasurable
  have hint : Integrable (F t) (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' (integrableOn_gaussianHankel_pow 1) (hF_cont t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simpa [F, pow_one] using
      norm_gaussianHankel_besselJ_mul_le (mem_Ioi.mp hk) 1 (Real.abs_cos_le_one (k * t))
  have hbound : ∀ᵐ k ∂volume.restrict (Ioi (0 : ℝ)), ∀ τ ∈ univ,
      ‖F' τ k‖ ≤ k ^ 2 * gaussianHankelSpec k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk τ _
    dsimp only [F']; rw [norm_neg]
    exact norm_gaussianHankel_besselJ_mul_le (mem_Ioi.mp hk) 2 (Real.abs_sin_le_one (k * τ))
  have hderiv : ∀ᵐ k ∂volume.restrict (Ioi (0 : ℝ)), ∀ τ ∈ univ,
      HasDerivAt (fun s ↦ F s k) (F' τ k) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _ τ _
    dsimp only [F, F']
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-Real.sin (k * τ) * k) τ := by
      simpa using ((hasDerivAt_id' τ).const_mul k).cos
    exact (hc.const_mul (gaussianHankelSpec k * Real.besselJ 0 (k * r) * k)).congr_deriv (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem hmeas hint
    (hF'_cont t).aestronglyMeasurable hbound (integrableOn_gaussianHankel_pow 2) hderiv).2

/-- **Homogeneous initial velocity** $\partial_t u^{\mathrm{inc}}(x, 0) = 0$ for all
$x \in \mathbb{R}^2$. -/
theorem deriv_interiorIncidentWave_zero (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (interiorIncidentWave x) 0 = 0 := by
  rw [(hasDerivAt_interiorIncidentWave_time x 0).deriv]
  simp [Real.sin_zero]

private lemma iteratedDeriv_two_interiorIncidentWave_time (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    iteratedDeriv 2 (interiorIncidentWave x) t =
      ∫ k in Ioi (0 : ℝ),
        -(gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k ^ 3 *
          Real.cos (k * t)) := by
  let r := ‖x - interiorCenter73‖
  let G : ℝ → ℝ → ℝ := fun τ k ↦
    -(gaussianHankelSpec k * Real.besselJ 0 (k * r) * k ^ 2 * Real.sin (k * τ))
  let G' : ℝ → ℝ → ℝ := fun τ k ↦
    -(gaussianHankelSpec k * Real.besselJ 0 (k * r) * k ^ 3 * Real.cos (k * τ))
  have hd1 : deriv (interiorIncidentWave x) = fun τ ↦ ∫ k in Ioi (0 : ℝ), G τ k :=
    funext fun τ ↦ (hasDerivAt_interiorIncidentWave_time x τ).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hJ_cont := continuous_besselJ_zero_mul r
  have hG_cont : ∀ τ, Continuous (G τ) := fun τ ↦ by dsimp only [G]; fun_prop
  have hG'_cont : Continuous (G' t) := by dsimp only [G']; fun_prop
  have hint : Integrable (G t) (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' (integrableOn_gaussianHankel_pow 2) (hG_cont t).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    dsimp only [G]; rw [norm_neg]
    exact norm_gaussianHankel_besselJ_mul_le (mem_Ioi.mp hk) 2 (Real.abs_sin_le_one (k * t))
  have hbound : ∀ᵐ k ∂volume.restrict (Ioi (0 : ℝ)), ∀ τ ∈ univ,
      ‖G' τ k‖ ≤ k ^ 3 * gaussianHankelSpec k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk τ _
    dsimp only [G']; rw [norm_neg]
    exact norm_gaussianHankel_besselJ_mul_le (mem_Ioi.mp hk) 3 (Real.abs_cos_le_one (k * τ))
  have hderiv : ∀ᵐ k ∂volume.restrict (Ioi (0 : ℝ)), ∀ τ ∈ univ,
      HasDerivAt (fun s ↦ G s k) (G' τ k) τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k _ τ _
    dsimp only [G, G']
    have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) (Real.cos (k * τ) * k) τ := by
      simpa using ((hasDerivAt_id' τ).const_mul k).sin
    exact ((hs.const_mul (gaussianHankelSpec k * Real.besselJ 0 (k * r) * k ^ 2)).neg).congr_deriv
      (by ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (Eventually.of_forall fun τ ↦ (hG_cont τ).aestronglyMeasurable) hint
    hG'_cont.aestronglyMeasurable hbound (integrableOn_gaussianHankel_pow 3) hderiv).2.deriv

private lemma eq_polarVec2D_norm_arg (v : EuclideanSpace ℝ (Fin 2)) :
    v = MeasureTheory.polarVec2D ‖v‖ (Complex.arg ⟨v 0, v 1⟩) := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hnorm : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := BoundaryElement.norm_toComplex v
    ext i; fin_cases i
    · change v 0 = MeasureTheory.polarVec2D ‖v‖ (Complex.arg ⟨v 0, v 1⟩) 0
      rw [MeasureTheory.polarVec2D_apply_zero, ← hnorm]
      exact (Complex.norm_mul_cos_arg ⟨v 0, v 1⟩).symm
    · change v 1 = MeasureTheory.polarVec2D ‖v‖ (Complex.arg ⟨v 0, v 1⟩) 1
      rw [MeasureTheory.polarVec2D_apply_one, ← hnorm]
      exact (Complex.norm_mul_sin_arg ⟨v 0, v 1⟩).symm

/-- Bridge expressing `interiorIncidentWave x t` as the real part of a 2D Fourier transform on
`EuclideanSpace ℝ (Fin 2)` with smooth radial factor `ξ ↦ cos(‖ξ‖ t)`. -/
theorem interiorIncidentWave_eq_re_fourierPhys2D (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    interiorIncidentWave x t =
      (MeasureTheory.fourierPhys2D
        (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ((gaussianHankelSpec ‖ξ‖ * Real.cos (‖ξ‖ * t) / (2 * Real.pi) : ℝ) : ℂ))
        (x - interiorCenter73)).re := by
  let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    ((gaussianHankelSpec ‖ξ‖ * Real.cos (‖ξ‖ * t) / (2 * Real.pi) : ℝ) : ℂ)
  have hH_polar : ∀ k > 0, ∀ φ, H (MeasureTheory.polarVec2D k φ) =
      ((gaussianHankelSpec k * Real.cos (k * t) / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (0 : ℤ) * φ) := fun k hk φ ↦ by
    dsimp only [H]
    rw [MeasureTheory.norm_polarVec2D_of_nonneg hk.le, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one]
  have hrad_int : IntegrableOn
      (fun k : ℝ ↦ ((gaussianHankelSpec k * Real.cos (k * t) / (2 * Real.pi) : ℝ) : ℂ) * (k : ℂ))
      (Ioi 0) volume := by
    rw [MeasureTheory.integrableOn_mul_ofReal_iff]
    refine ⟨(by fun_prop : Continuous fun k : ℝ ↦
        ((gaussianHankelSpec k * Real.cos (k * t) / (2 * Real.pi) : ℝ) : ℂ)).aestronglyMeasurable,
      Integrable.mono' ((integrableOn_gaussianHankel_pow 1).div_const (2 * Real.pi))
        (by fun_prop : Continuous fun k : ℝ ↦
          ‖((gaussianHankelSpec k * Real.cos (k * t) / (2 * Real.pi) : ℝ) : ℂ)‖ *
            k).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hF := gaussianHankelSpec_nonneg k
    have hk_pos : 0 < k := mem_Ioi.mp hk
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hk_pos.le), Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hF,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_one]
    calc gaussianHankelSpec k * |Real.cos (k * t)| / (2 * Real.pi) * k
        = (k * gaussianHankelSpec k / (2 * Real.pi)) * |Real.cos (k * t)| := by ring
      _ ≤ (k * gaussianHankelSpec k / (2 * Real.pi)) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (div_nonneg (mul_nonneg hk_pos.le hF) (by positivity))
      _ = k * gaussianHankelSpec k / (2 * Real.pi) := mul_one _
  let v := x - interiorCenter73
  have hf := MeasureTheory.fourierPhys2D_angularMode_of_radial hH_polar hrad_int ‖v‖
    (Complex.arg ⟨v 0, v 1⟩)
  rw [← eq_polarVec2D_norm_arg v] at hf
  simp only [zpow_zero, mul_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero] at hf
  rw [hf, MeasureTheory.hankelTransform_def]
  have hpull : 2 * (Real.pi : ℂ) *
      (∫ k in Ioi (0 : ℝ),
        ((gaussianHankelSpec k * Real.cos (k * t) / (2 * Real.pi) : ℝ) : ℂ) *
          (Real.besselJ (0 : ℤ) (k * ‖v‖) : ℂ) * (k : ℂ)) =
      ((∫ k in Ioi (0 : ℝ),
        gaussianHankelSpec k * Real.besselJ 0 (k * ‖v‖) * k * Real.cos (k * t) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    have hcongr : (∫ k in Ioi (0 : ℝ), 2 * (Real.pi : ℂ) *
        (((gaussianHankelSpec k * Real.cos (k * t) / (2 * Real.pi) : ℝ) : ℂ) *
          (Real.besselJ (0 : ℤ) (k * ‖v‖) : ℂ) * (k : ℂ))) =
        ∫ k in Ioi (0 : ℝ),
          ((gaussianHankelSpec k * Real.besselJ 0 (k * ‖v‖) * k * Real.cos (k * t) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [h2piC]
    exact hcongr.trans integral_complex_ofReal
  rw [hpull, Complex.ofReal_re, interiorIncidentWave_def]

private lemma integrable_pow_norm_gaussian2D (m : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ‖ξ‖ ^ m * gaussianHankelSpec ‖ξ‖) volume := by
  let W : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ ((‖ξ‖ ^ m * gaussianHankelSpec ‖ξ‖ : ℝ) : ℂ)
  have hW_polar : ∀ k > 0, ∀ φ, W (MeasureTheory.polarVec2D k φ) =
      ((k ^ m * gaussianHankelSpec k : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℤ) * φ) :=
    fun k hk φ ↦ by
      dsimp only [W]
      rw [MeasureTheory.norm_polarVec2D_of_nonneg hk.le, Int.cast_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one]
  have hW_int : Integrable W volume := by
    rw [MeasureTheory.integrable_angularMode_iff hW_polar,
      MeasureTheory.integrableOn_mul_ofReal_iff]
    refine ⟨(by fun_prop : Continuous fun k : ℝ ↦
        ((k ^ m * gaussianHankelSpec k : ℝ) : ℂ)).aestronglyMeasurable, ?_⟩
    refine Integrable.congr (integrableOn_gaussianHankel_pow (m + 1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk_pos : 0 < k := mem_Ioi.mp hk
    rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (pow_nonneg hk_pos.le m) (gaussianHankelSpec_nonneg k)), pow_succ]
    ring
  exact (Complex.reCLM.integrable_comp hW_int).congr (ae_of_all _ fun ξ ↦ by
    dsimp only [Function.comp_apply, W, Complex.reCLM_apply]
    exact Complex.ofReal_re _)

private def interiorFourierIntegrand (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * p.2) *
    Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ

private lemma interiorIncidentWave_eq_integral_fourier (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    interiorIncidentWave x t = ∫ ξ, interiorFourierIntegrand (x, t) ξ := by
  rw [interiorIncidentWave_eq_re_fourierPhys2D, MeasureTheory.fourierPhys2D_def]
  have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, x - interiorCenter73⟫_ℝ :=
    continuous_id.inner continuous_const
  have hint_c : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (⟪ξ, x - interiorCenter73⟫_ℝ : ℂ)) *
        ((gaussianHankelSpec ‖ξ‖ * Real.cos (‖ξ‖ * t) / (2 * Real.pi) : ℝ) : ℂ)) volume := by
    refine Integrable.mono' ((integrable_pow_norm_gaussian2D 0).div_const (2 * Real.pi))
      (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hF := gaussianHankelSpec_nonneg ‖ξ‖
    rw [norm_mul, show -Complex.I * (⟪ξ, x - interiorCenter73⟫_ℝ : ℂ) =
        ((-⟪ξ, x - interiorCenter73⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_nonneg hF, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      pow_zero, one_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hF (Real.abs_cos_le_one _)) (by positivity)
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply, interiorFourierIntegrand]
  rw [show -Complex.I * (⟪ξ, x - interiorCenter73⟫_ℝ : ℂ) =
      ((-⟪ξ, x - interiorCenter73⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_I_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  ring

private lemma opNorm_fst_prod_le :
    ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [ContinuousLinearMap.coe_fst', one_mul]
    exact le_max_left ‖p.1‖ ‖p.2‖

private lemma opNorm_snd_prod_le :
    ‖ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [ContinuousLinearMap.coe_snd', one_mul]
    exact le_max_right ‖p.1‖ ‖p.2‖

private def interiorFourierLt (ξ : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  ‖ξ‖ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ

private def interiorFourierLξ (ξ : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ ξ).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

private lemma continuous_and_norm_interiorFourierLt_Lξ :
    Continuous interiorFourierLt ∧ Continuous interiorFourierLξ ∧
      (∀ ξ, ‖interiorFourierLt ξ‖ ≤ ‖ξ‖) ∧ (∀ ξ, ‖interiorFourierLξ ξ‖ ≤ ‖ξ‖) := by
  refine ⟨continuous_norm.smul continuous_const,
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
      (EuclideanSpace ℝ (Fin 2)) ℝ).flip
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).continuous.comp
      (innerSL ℝ).continuous,
    fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · calc ‖interiorFourierLt ξ‖
        = ‖ξ‖ * ‖ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ‖ :=
          norm_smul_of_nonneg (norm_nonneg ξ) _
      _ ≤ ‖ξ‖ * 1 := mul_le_mul_of_nonneg_left opNorm_snd_prod_le (norm_nonneg ξ)
      _ = ‖ξ‖ := mul_one _
  · calc ‖interiorFourierLξ ξ‖
        ≤ ‖innerSL ℝ ξ‖ * ‖ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ξ‖ * 1 := mul_le_mul (by rw [innerSL_apply_norm])
          opNorm_fst_prod_le (norm_nonneg _) (norm_nonneg _)
      _ = ‖ξ‖ := mul_one _

private def interiorFourierPhi1 (p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.sin (‖ξ‖ * p.2) *
      Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ) • interiorFourierLt ξ +
  (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * p.2) *
      Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ) • interiorFourierLξ ξ

private lemma continuous_and_norm_interiorFourierPhi1 :
    (∀ p, Continuous (interiorFourierPhi1 p)) ∧
    (∀ ξ q, ‖interiorFourierPhi1 q ξ‖ ≤
      (1 / Real.pi) * (‖ξ‖ ^ 1 * gaussianHankelSpec ‖ξ‖)) := by
  obtain ⟨hLt_cont, hLξ_cont, hnorm_Lt, hnorm_Lξ⟩ := continuous_and_norm_interiorFourierLt_Lξ
  refine ⟨fun p ↦ ?_, fun ξ q ↦ ?_⟩
  · have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, p.1 - interiorCenter73⟫_ℝ :=
      continuous_id.inner continuous_const
    have hc1 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.sin (‖ξ‖ * p.2) *
          Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ := by fun_prop
    have hc2 : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * p.2) *
          Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ := by fun_prop
    exact (hc1.smul hLt_cont).add (hc2.smul hLξ_cont)
  · have hF : 0 ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      div_nonneg (gaussianHankelSpec_nonneg ‖ξ‖) (by positivity)
    let c1 := -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.sin (‖ξ‖ * q.2) *
      Real.cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ
    let c2 := -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * q.2) *
      Real.sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ
    change ‖c1 • interiorFourierLt ξ + c2 • interiorFourierLξ ξ‖ ≤ _
    have hc1 : |c1| ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) := by
      dsimp only [c1]
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hF, mul_assoc]
      exact mul_le_of_le_one_right hF
        (mul_abs_le_one (Real.abs_sin_le_one _) (Real.abs_cos_le_one _))
    have hc2 : |c2| ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) := by
      dsimp only [c2]
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hF, mul_assoc]
      exact mul_le_of_le_one_right hF
        (mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_sin_le_one _))
    have ht1 : ‖c1 • interiorFourierLt ξ‖ ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hc1 (hnorm_Lt ξ) (norm_nonneg _) hF
    have ht2 : ‖c2 • interiorFourierLξ ξ‖ ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hc2 (hnorm_Lξ ξ) (norm_nonneg _) hF
    calc ‖c1 • interiorFourierLt ξ + c2 • interiorFourierLξ ξ‖
        ≤ ‖c1 • interiorFourierLt ξ‖ + ‖c2 • interiorFourierLξ ξ‖ := norm_add_le _ _
      _ ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ +
            (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ := add_le_add ht1 ht2
      _ = (1 / Real.pi) * (‖ξ‖ ^ 1 * gaussianHankelSpec ‖ξ‖) := by rw [pow_one]; ring

private lemma hasFDerivAt_interiorFourierIntegrand_integral
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    HasFDerivAt (fun q ↦ ∫ ξ, interiorFourierIntegrand q ξ)
      (∫ ξ, interiorFourierPhi1 p ξ) p := by
  obtain ⟨hΦ₁_cont, hΦ₁_bound⟩ := continuous_and_norm_interiorFourierPhi1
  have hΦ_cont : ∀ q, Continuous (interiorFourierIntegrand q) := fun q ↦ by
    unfold interiorFourierIntegrand
    have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, q.1 - interiorCenter73⟫_ℝ :=
      continuous_id.inner continuous_const
    fun_prop
  have hΦ_deriv : ∀ ξ q,
      HasFDerivAt (fun r ↦ interiorFourierIntegrand r ξ) (interiorFourierPhi1 q ξ) q :=
    fun ξ q ↦ by
      unfold interiorFourierIntegrand
      have ht : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.cos (‖ξ‖ * r.2))
          ((-Real.sin (‖ξ‖ * q.2)) • interiorFourierLt ξ) q := by
        have hlin : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖ξ‖ * r.2)
            (interiorFourierLt ξ) q := by
          simpa [interiorFourierLt] using
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.const_mul ‖ξ‖
        exact (Real.hasDerivAt_cos (‖ξ‖ * q.2)).comp_hasFDerivAt q hlin
      have hx : HasFDerivAt
          (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.cos ⟪ξ, r.1 - interiorCenter73⟫_ℝ)
          ((-Real.sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ) • interiorFourierLξ ξ) q := by
        have hsub : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ r.1 - interiorCenter73)
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) q := by
          simpa using
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.sub_const
              interiorCenter73
        exact (Real.hasDerivAt_cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ).comp_hasFDerivAt q
          ((innerSL ℝ ξ).hasFDerivAt.comp q hsub)
      refine (((ht.const_mul (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi))).mul hx)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨vx, vt⟩
      dsimp only [interiorFourierPhi1, interiorFourierLt, interiorFourierLξ]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
        smul_eq_mul]
      ring
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
    (Eventually.of_forall fun q ↦ (hΦ_cont q).aestronglyMeasurable) ?_
    (hΦ₁_cont p).aestronglyMeasurable (ae_of_all _ fun ξ q _ ↦ hΦ₁_bound ξ q)
    ((integrable_pow_norm_gaussian2D 1).const_mul (1 / Real.pi))
    (ae_of_all _ fun ξ q _ ↦ hΦ_deriv ξ q)
  refine Integrable.mono' ((integrable_pow_norm_gaussian2D 0).div_const (2 * Real.pi))
    (hΦ_cont p).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [interiorFourierIntegrand]
  have hF := gaussianHankelSpec_nonneg ‖ξ‖
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hF,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_zero, one_mul, mul_assoc]
  exact mul_le_of_le_one_right (div_nonneg hF (by positivity))
    (mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))

private def interiorFourierPhi2 (w p : EuclideanSpace ℝ (Fin 2) × ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
  ((-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
      Real.cos (‖ξ‖ * p.2) * Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ +
    ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
      Real.sin (‖ξ‖ * p.2) * Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ) • interiorFourierLt ξ +
  (((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
      Real.sin (‖ξ‖ * p.2) * Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ +
    (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
      Real.cos (‖ξ‖ * p.2) * Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ) • interiorFourierLξ ξ

private lemma continuous_and_norm_interiorFourierPhi2 (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (∀ p, Continuous (interiorFourierPhi2 w p)) ∧
    (∀ ξ q, ‖interiorFourierPhi2 w q ξ‖ ≤
      ((|w.2| + ‖w.1‖) / Real.pi) * (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖)) := by
  obtain ⟨hLt_cont, hLξ_cont, hnorm_Lt, hnorm_Lξ⟩ := continuous_and_norm_interiorFourierLt_Lξ
  refine ⟨fun p ↦ ?_, fun ξ q ↦ ?_⟩
  · have hinner_w : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, w.1⟫_ℝ :=
      continuous_id.inner continuous_const
    have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, p.1 - interiorCenter73⟫_ℝ :=
      continuous_id.inner continuous_const
    have hd1_c : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
          Real.cos (‖ξ‖ * p.2) * Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ +
        ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
          Real.sin (‖ξ‖ * p.2) * Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ := by fun_prop
    have hd2_c : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
          Real.sin (‖ξ‖ * p.2) * Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ +
        (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
          Real.cos (‖ξ‖ * p.2) * Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ := by fun_prop
    exact (hd1_c.smul hLt_cont).add (hd2_c.smul hLξ_cont)
  · have hF : 0 ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      div_nonneg (gaussianHankelSpec_nonneg ‖ξ‖) (by positivity)
    have hcs : |⟪ξ, w.1⟫_ℝ| ≤ ‖ξ‖ * ‖w.1‖ := abs_real_inner_le_norm ξ w.1
    let d1 := (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
        Real.cos (‖ξ‖ * q.2) * Real.cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ +
      ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
        Real.sin (‖ξ‖ * q.2) * Real.sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ
    let d2 := (((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
        Real.sin (‖ξ‖ * q.2) * Real.sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ +
      (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
        Real.cos (‖ξ‖ * q.2) * Real.cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ)
    change ‖d1 • interiorFourierLt ξ + d2 • interiorFourierLξ ξ‖ ≤ _
    have hterm1 : |d1| ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ * (|w.2| + ‖w.1‖) := by
      dsimp only [d1]
      refine (abs_add_le _ _).trans ?_
      have ha : |(-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
          Real.cos (‖ξ‖ * q.2) * Real.cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ| ≤
          (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * |w.2|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hF, abs_mul,
          abs_of_nonneg (norm_nonneg ξ), mul_assoc (_ * _)]
        exact mul_le_of_le_one_right (by positivity)
          (mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
      have hb : |((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
          Real.sin (‖ξ‖ * q.2) * Real.sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ| ≤
          (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * ‖w.1‖) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hF, mul_assoc (_ * _)]
        exact (mul_le_of_le_one_right (by positivity)
          (mul_abs_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))).trans
          (mul_le_mul_of_nonneg_left hcs hF)
      linarith
    have hterm2 : |d2| ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ * (|w.2| + ‖w.1‖) := by
      dsimp only [d2]
      refine (abs_add_le _ _).trans ?_
      have ha : |((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
          Real.sin (‖ξ‖ * q.2) * Real.sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ| ≤
          (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * |w.2|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hF, abs_mul, abs_of_nonneg (norm_nonneg ξ),
          mul_assoc (_ * _)]
        exact mul_le_of_le_one_right (by positivity)
          (mul_abs_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
      have hb : |(-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
          Real.cos (‖ξ‖ * q.2) * Real.cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ| ≤
          (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * ‖w.1‖) := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hF, mul_assoc (_ * _)]
        exact (mul_le_of_le_one_right (by positivity)
          (mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))).trans
          (mul_le_mul_of_nonneg_left hcs hF)
      linarith
    have hs1 : ‖d1 • interiorFourierLt ξ‖ ≤
        ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ * (|w.2| + ‖w.1‖)) * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hterm1 (hnorm_Lt ξ) (norm_nonneg _) (by positivity)
    have hs2 : ‖d2 • interiorFourierLξ ξ‖ ≤
        ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ * (|w.2| + ‖w.1‖)) * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hterm2 (hnorm_Lξ ξ) (norm_nonneg _) (by positivity)
    calc ‖d1 • interiorFourierLt ξ + d2 • interiorFourierLξ ξ‖
        ≤ ‖d1 • interiorFourierLt ξ‖ + ‖d2 • interiorFourierLξ ξ‖ := norm_add_le _ _
      _ ≤ ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ * (|w.2| + ‖w.1‖)) * ‖ξ‖ +
            ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ * (|w.2| + ‖w.1‖)) * ‖ξ‖ :=
          add_le_add hs1 hs2
      _ = ((|w.2| + ‖w.1‖) / Real.pi) * (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖) := by ring

private lemma hasFDerivAt_interiorFourierPhi1_integral
    (w p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    HasFDerivAt (fun q ↦ ∫ ξ, interiorFourierPhi1 q ξ w)
      (∫ ξ, interiorFourierPhi2 w p ξ) p := by
  obtain ⟨hΦ₁_cont, hΦ₁_bound⟩ := continuous_and_norm_interiorFourierPhi1
  obtain ⟨hΦ₂w_cont, hΦ₂w_bound⟩ := continuous_and_norm_interiorFourierPhi2 w
  have hΦ₁_deriv : ∀ ξ q,
      HasFDerivAt (fun r ↦ interiorFourierPhi1 r ξ w) (interiorFourierPhi2 w q ξ) q := fun ξ q ↦ by
    have hval : ∀ r, interiorFourierPhi1 r ξ w =
        (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
          (Real.sin (‖ξ‖ * r.2) * Real.cos ⟪ξ, r.1 - interiorCenter73⟫_ℝ) +
        (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
          (Real.cos (‖ξ‖ * r.2) * Real.sin ⟪ξ, r.1 - interiorCenter73⟫_ℝ) := fun r ↦ by
      dsimp only [interiorFourierPhi1, interiorFourierLt, interiorFourierLξ]; simp; ring
    simp_rw [hval]
    have hlin_t : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ‖ξ‖ * r.2)
        (interiorFourierLt ξ) q := by
      simpa [interiorFourierLt] using
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.const_mul ‖ξ‖
    have hlin_x : HasFDerivAt
        (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪ξ, r.1 - interiorCenter73⟫_ℝ)
        (interiorFourierLξ ξ) q := by
      have hsub : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ r.1 - interiorCenter73)
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) q := by
        simpa using
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt.sub_const
            interiorCenter73
      exact (innerSL ℝ ξ).hasFDerivAt.comp q hsub
    have ht_sin : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.sin (‖ξ‖ * r.2))
        ((Real.cos (‖ξ‖ * q.2)) • interiorFourierLt ξ) q := by
      simpa [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) q (Real.hasDerivAt_sin (‖ξ‖ * q.2)) hlin_t
    have ht_cos : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.cos (‖ξ‖ * r.2))
        ((-Real.sin (‖ξ‖ * q.2)) • interiorFourierLt ξ) q := by
      simpa [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) q (Real.hasDerivAt_cos (‖ξ‖ * q.2)) hlin_t
    have hx_sin : HasFDerivAt
        (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.sin ⟪ξ, r.1 - interiorCenter73⟫_ℝ)
        ((Real.cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ) • interiorFourierLξ ξ) q := by
      simpa [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) q
          (Real.hasDerivAt_sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ) hlin_x
    have hx_cos : HasFDerivAt
        (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.cos ⟪ξ, r.1 - interiorCenter73⟫_ℝ)
        ((-Real.sin ⟪ξ, q.1 - interiorCenter73⟫_ℝ) • interiorFourierLξ ξ) q := by
      simpa [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) q
          (Real.hasDerivAt_cos ⟪ξ, q.1 - interiorCenter73⟫_ℝ) hlin_x
    refine (((ht_sin.mul hx_cos).const_mul
      (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2))).add
      ((ht_cos.mul hx_sin).const_mul
        (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨vx, vt⟩
    dsimp only [interiorFourierPhi2, interiorFourierLt, interiorFourierLξ]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      smul_eq_mul]
    ring
  have hΦ₁w_cont : ∀ q, Continuous (fun ξ ↦ interiorFourierPhi1 q ξ w) :=
    fun q ↦ (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hΦ₁_cont q)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
    (Eventually.of_forall fun q ↦ (hΦ₁w_cont q).aestronglyMeasurable) ?_
    (hΦ₂w_cont p).aestronglyMeasurable (ae_of_all _ fun ξ q _ ↦ hΦ₂w_bound ξ q)
    ((integrable_pow_norm_gaussian2D 2).const_mul ((|w.2| + ‖w.1‖) / Real.pi))
    (ae_of_all _ fun ξ q _ ↦ hΦ₁_deriv ξ q)
  refine Integrable.mono'
    ((integrable_pow_norm_gaussian2D 1).const_mul (‖w‖ / Real.pi))
    (hΦ₁w_cont p).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  calc ‖interiorFourierPhi1 p ξ w‖ ≤ ‖interiorFourierPhi1 p ξ‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm (interiorFourierPhi1 p ξ) w
    _ ≤ ((1 / Real.pi) * (‖ξ‖ ^ 1 * gaussianHankelSpec ‖ξ‖)) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (hΦ₁_bound ξ p) (norm_nonneg w)
    _ = (‖w‖ / Real.pi) * (‖ξ‖ ^ 1 * gaussianHankelSpec ‖ξ‖) := by ring

/-- Joint `C^2` smoothness of `Function.uncurry interiorIncidentWave` on `ℝ^2 × ℝ`, proved via its
2D Fourier space-time integral representation. -/
theorem contDiff_two_interiorIncidentWave :
    ContDiff ℝ 2 (Function.uncurry interiorIncidentWave) := by
  obtain ⟨hΦ₁_cont, hΦ₁_bound⟩ := continuous_and_norm_interiorFourierPhi1
  have hrep : Function.uncurry interiorIncidentWave =
      fun p ↦ ∫ ξ, interiorFourierIntegrand p ξ := by
    ext ⟨x, t⟩; exact interiorIncidentWave_eq_integral_fourier x t
  rw [hrep, show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_fderiv_apply]
  refine ⟨fun p ↦ (hasFDerivAt_interiorFourierIntegrand_integral p).differentiableAt,
    fun h ↦ by simp at h, fun w ↦ ?_⟩
  obtain ⟨hΦ₂w_cont, hΦ₂w_bound⟩ := continuous_and_norm_interiorFourierPhi2 w
  have hfw_eq : (fun p ↦ fderiv ℝ (fun q ↦ ∫ ξ, interiorFourierIntegrand q ξ) p w) =
      fun p ↦ ∫ ξ, interiorFourierPhi1 p ξ w := by
    ext p
    rw [(hasFDerivAt_interiorFourierIntegrand_integral p).fderiv]
    have hint1 : Integrable (interiorFourierPhi1 p) volume :=
      Integrable.mono' ((integrable_pow_norm_gaussian2D 1).const_mul (1 / Real.pi))
        (hΦ₁_cont p).aestronglyMeasurable (ae_of_all _ fun ξ ↦ hΦ₁_bound ξ p)
    exact ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hint1).symm
  rw [hfw_eq, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_fderiv_apply]
  refine ⟨fun p ↦ (hasFDerivAt_interiorFourierPhi1_integral w p).differentiableAt,
    fun h ↦ by simp at h, fun v ↦ ?_⟩
  rw [contDiff_zero]
  have hfv_eq : (fun p ↦ fderiv ℝ (fun q ↦ ∫ ξ, interiorFourierPhi1 q ξ w) p v) =
      fun p ↦ ∫ ξ, interiorFourierPhi2 w p ξ v := by
    ext p
    rw [(hasFDerivAt_interiorFourierPhi1_integral w p).fderiv]
    have hint2 : Integrable (interiorFourierPhi2 w p) volume :=
      Integrable.mono'
        ((integrable_pow_norm_gaussian2D 2).const_mul ((|w.2| + ‖w.1‖) / Real.pi))
        (hΦ₂w_cont p).aestronglyMeasurable (ae_of_all _ fun ξ ↦ hΦ₂w_bound ξ p)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint2).symm
  rw [hfv_eq]
  refine continuous_of_dominated
    (bound := fun ξ ↦ ((|w.2| + ‖w.1‖) / Real.pi * ‖v‖) * (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖))
    (fun p ↦ ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hΦ₂w_cont p)).aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun ξ ↦ ?_)
    ((integrable_pow_norm_gaussian2D 2).const_mul ((|w.2| + ‖w.1‖) / Real.pi * ‖v‖))
    (ae_of_all _ fun ξ ↦ ?_)
  · calc ‖interiorFourierPhi2 w p ξ v‖ ≤ ‖interiorFourierPhi2 w p ξ‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm (interiorFourierPhi2 w p ξ) v
      _ ≤ (((|w.2| + ‖w.1‖) / Real.pi) * (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (hΦ₂w_bound ξ p) (norm_nonneg v)
      _ = ((|w.2| + ‖w.1‖) / Real.pi * ‖v‖) * (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖) := by ring
  · have hval_v : (fun p ↦ interiorFourierPhi2 w p ξ v) =
        fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          ((-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
              Real.cos (‖ξ‖ * p.2) * Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ +
            ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
              Real.sin (‖ξ‖ * p.2) * Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ) * (‖ξ‖ * v.2) +
          (((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * w.2)) *
              Real.sin (‖ξ‖ * p.2) * Real.sin ⟪ξ, p.1 - interiorCenter73⟫_ℝ +
            (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ⟪ξ, w.1⟫_ℝ) *
              Real.cos (‖ξ‖ * p.2) * Real.cos ⟪ξ, p.1 - interiorCenter73⟫_ℝ) * ⟪ξ, v.1⟫_ℝ := by
      ext p; dsimp only [interiorFourierPhi2, interiorFourierLt, interiorFourierLξ]; simp
    rw [hval_v]
    have hsub : Continuous fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪ξ, p.1 - interiorCenter73⟫_ℝ :=
      continuous_const.inner (continuous_fst.sub continuous_const)
    fun_prop

private lemma fderiv_interiorIncidentWave_space_apply
    (t : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    (fun y ↦ fderiv ℝ (fun z ↦ interiorIncidentWave z t) y e) =
      fun y ↦ ∫ ξ : EuclideanSpace ℝ (Fin 2),
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
          Real.sin ⟪ξ, y - interiorCenter73⟫_ℝ * ⟪ξ, e⟫_ℝ := by
  let ψx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ξ ↦ interiorFourierIntegrand (y, t) ξ
  let ψx1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun y ξ ↦
    (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
      Real.sin ⟪ξ, y - interiorCenter73⟫_ℝ) • innerSL ℝ ξ
  have hψx_cont : ∀ z, Continuous (ψx z) := fun z ↦ by
    dsimp only [ψx, interiorFourierIntegrand]
    have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, z - interiorCenter73⟫_ℝ :=
      continuous_id.inner continuous_const
    fun_prop
  have hψx1_cont : ∀ z, Continuous (ψx1 z) := fun z ↦ by
    have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, z - interiorCenter73⟫_ℝ :=
      continuous_id.inner continuous_const
    have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
          Real.sin ⟪ξ, z - interiorCenter73⟫_ℝ := by fun_prop
    exact hc.smul (innerSL ℝ).continuous
  have hψx1_bound : ∀ ξ z,
      ‖ψx1 z ξ‖ ≤ ‖ξ‖ ^ 1 * gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) := fun ξ z ↦ by
    dsimp only [ψx1]
    have hF : 0 ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      div_nonneg (gaussianHankelSpec_nonneg ‖ξ‖) (by positivity)
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hF, pow_one]
    have htrig : |Real.cos (‖ξ‖ * t)| * |Real.sin ⟪ξ, z - interiorCenter73⟫_ℝ| ≤ 1 :=
      mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    have hle1 : (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) *
        (|Real.cos (‖ξ‖ * t)| * |Real.sin ⟪ξ, z - interiorCenter73⟫_ℝ|) ≤
        gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      mul_le_of_le_one_right hF htrig
    calc (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) * |Real.cos (‖ξ‖ * t)| *
            |Real.sin ⟪ξ, z - interiorCenter73⟫_ℝ|) * ‖ξ‖
        = (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) *
            (|Real.cos (‖ξ‖ * t)| * |Real.sin ⟪ξ, z - interiorCenter73⟫_ℝ|)) * ‖ξ‖ := by ring
      _ ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right hle1 (norm_nonneg ξ)
      _ = ‖ξ‖ * gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) := by ring
  have hd1 : ∀ y, HasFDerivAt (fun z ↦ ∫ ξ, ψx z ξ) (∫ ξ, ψx1 y ξ) y := fun y ↦ by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
      (Eventually.of_forall fun z ↦ (hψx_cont z).aestronglyMeasurable) ?_
      (hψx1_cont y).aestronglyMeasurable (ae_of_all _ fun ξ z _ ↦ hψx1_bound ξ z)
      ((integrable_pow_norm_gaussian2D 1).div_const (2 * Real.pi))
      (ae_of_all _ fun ξ z _ ↦ ?_)
    · refine Integrable.mono' ((integrable_pow_norm_gaussian2D 0).div_const (2 * Real.pi))
        (hψx_cont y).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [ψx, interiorFourierIntegrand]
      have hF := gaussianHankelSpec_nonneg ‖ξ‖
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg hF,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_zero, one_mul, mul_assoc]
      exact mul_le_of_le_one_right (div_nonneg hF (by positivity))
        (mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
    · dsimp only [ψx, interiorFourierIntegrand, ψx1]
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, w - interiorCenter73⟫_ℝ)
          (innerSL ℝ ξ) z :=
        ((innerSL ℝ ξ).hasFDerivAt.comp z
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.sub_const
            interiorCenter73)).congr_fderiv (ContinuousLinearMap.comp_id _)
      have hcos_d : HasFDerivAt
          (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.cos ⟪ξ, w - interiorCenter73⟫_ℝ)
          ((-Real.sin ⟪ξ, z - interiorCenter73⟫_ℝ) • innerSL ℝ ξ) z := by
        simpa [Function.comp_def] using
          HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) z
            (Real.hasDerivAt_cos ⟪ξ, z - interiorCenter73⟫_ℝ) hsub
      refine (hcos_d.const_mul
        ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t))).congr_fderiv ?_
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
  ext y
  have heq_fun : (fun z ↦ interiorIncidentWave z t) = fun z ↦ ∫ ξ, ψx z ξ :=
    funext fun z ↦ interiorIncidentWave_eq_integral_fourier z t
  rw [heq_fun, (hd1 y).fderiv]
  have hint1 : Integrable (ψx1 y) volume :=
    Integrable.mono' ((integrable_pow_norm_gaussian2D 1).div_const (2 * Real.pi))
      (hψx1_cont y).aestronglyMeasurable (ae_of_all _ fun ξ ↦ hψx1_bound ξ y)
  refine ((ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm hint1).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply, ψx1]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

private def interiorWaveDir1Integrand (t : ℝ) (e y ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
    Real.sin ⟪ξ, y - interiorCenter73⟫_ℝ * ⟪ξ, e⟫_ℝ

private def interiorWaveDir1Deriv (t : ℝ) (e y ξ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
    Real.cos ⟪ξ, y - interiorCenter73⟫_ℝ * ⟪ξ, e⟫_ℝ) • innerSL ℝ ξ

private lemma continuous_interiorWaveDir1Deriv (t : ℝ) (e y : EuclideanSpace ℝ (Fin 2)) :
    Continuous (interiorWaveDir1Deriv t e y) := by
  unfold interiorWaveDir1Deriv
  have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, y - interiorCenter73⟫_ℝ :=
    continuous_id.inner continuous_const
  have hine : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, e⟫_ℝ :=
    continuous_id.inner continuous_const
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
        Real.cos ⟪ξ, y - interiorCenter73⟫_ℝ * ⟪ξ, e⟫_ℝ := by fun_prop
  exact hc.smul (innerSL ℝ).continuous

private lemma norm_interiorWaveDir1Deriv_le (t : ℝ) (e y ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖interiorWaveDir1Deriv t e y ξ‖ ≤
      (‖e‖ / (2 * Real.pi)) * (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖) := by
  dsimp only [interiorWaveDir1Deriv]
  have hF : 0 ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
    div_nonneg (gaussianHankelSpec_nonneg ‖ξ‖) (by positivity)
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hF]
  have hcs : |⟪ξ, e⟫_ℝ| ≤ ‖ξ‖ * ‖e‖ := abs_real_inner_le_norm ξ e
  have htrig : |Real.cos (‖ξ‖ * t)| * |Real.cos ⟪ξ, y - interiorCenter73⟫_ℝ| ≤ 1 :=
    mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
  have hle1 : (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) *
      (|Real.cos (‖ξ‖ * t)| * |Real.cos ⟪ξ, y - interiorCenter73⟫_ℝ|) ≤
      gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
    mul_le_of_le_one_right hF htrig
  calc ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * |Real.cos (‖ξ‖ * t)| *
          |Real.cos ⟪ξ, y - interiorCenter73⟫_ℝ| * |⟪ξ, e⟫_ℝ|) * ‖ξ‖
      = ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) *
          (|Real.cos (‖ξ‖ * t)| * |Real.cos ⟪ξ, y - interiorCenter73⟫_ℝ|) *
          |⟪ξ, e⟫_ℝ|) * ‖ξ‖ := by ring
    _ ≤ ((gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * ‖e‖)) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hle1 hcs (abs_nonneg _) hF) (norm_nonneg ξ)
    _ = (‖e‖ / (2 * Real.pi)) * (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖) := by ring

private lemma hasFDerivAt_fderiv_interiorIncidentWave_space
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ interiorIncidentWave z t) y e)
      (∫ ξ, interiorWaveDir1Deriv t e x ξ) x := by
  have hφe_cont : ∀ y, Continuous (interiorWaveDir1Integrand t e y) := fun y ↦ by
    unfold interiorWaveDir1Integrand
    have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, y - interiorCenter73⟫_ℝ :=
      continuous_id.inner continuous_const
    have hine : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, e⟫_ℝ :=
      continuous_id.inner continuous_const
    fun_prop
  rw [fderiv_interiorIncidentWave_space_apply]
  change HasFDerivAt (fun y ↦ ∫ ξ, interiorWaveDir1Integrand t e y ξ)
    (∫ ξ, interiorWaveDir1Deriv t e x ξ) x
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
    (Eventually.of_forall fun y ↦ (hφe_cont y).aestronglyMeasurable) ?_
    (continuous_interiorWaveDir1Deriv t e x).aestronglyMeasurable
    (ae_of_all _ fun ξ y _ ↦ norm_interiorWaveDir1Deriv_le t e y ξ)
    ((integrable_pow_norm_gaussian2D 2).const_mul (‖e‖ / (2 * Real.pi)))
    (ae_of_all _ fun ξ y _ ↦ ?_)
  · refine Integrable.mono'
      ((integrable_pow_norm_gaussian2D 1).const_mul (‖e‖ / (2 * Real.pi)))
      (hφe_cont x).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [interiorWaveDir1Integrand]
    have hF : 0 ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      div_nonneg (gaussianHankelSpec_nonneg ‖ξ‖) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hF]
    have htrig : |Real.cos (‖ξ‖ * t)| * |Real.sin ⟪ξ, x - interiorCenter73⟫_ℝ| ≤ 1 :=
      mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    have hcs : |⟪ξ, e⟫_ℝ| ≤ ‖ξ‖ * ‖e‖ := abs_real_inner_le_norm ξ e
    have hle1 : (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) *
        (|Real.cos (‖ξ‖ * t)| * |Real.sin ⟪ξ, x - interiorCenter73⟫_ℝ|) ≤
        gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      mul_le_of_le_one_right hF htrig
    calc (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * |Real.cos (‖ξ‖ * t)| *
          |Real.sin ⟪ξ, x - interiorCenter73⟫_ℝ| * |⟪ξ, e⟫_ℝ|
        = (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) *
            (|Real.cos (‖ξ‖ * t)| * |Real.sin ⟪ξ, x - interiorCenter73⟫_ℝ|) *
            |⟪ξ, e⟫_ℝ| := by ring
      _ ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * (‖ξ‖ * ‖e‖) :=
            mul_le_mul hle1 hcs (abs_nonneg _) hF
      _ = (‖e‖ / (2 * Real.pi)) * (‖ξ‖ ^ 1 * gaussianHankelSpec ‖ξ‖) := by rw [pow_one]; ring
  · dsimp only [interiorWaveDir1Integrand, interiorWaveDir1Deriv]
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, w - interiorCenter73⟫_ℝ)
        (innerSL ℝ ξ) y :=
      ((innerSL ℝ ξ).hasFDerivAt.comp y
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.sub_const
          interiorCenter73)).congr_fderiv (ContinuousLinearMap.comp_id _)
    have hrew : (fun w ↦ -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
        Real.sin ⟪ξ, w - interiorCenter73⟫_ℝ * ⟪ξ, e⟫_ℝ) =
        fun w ↦ (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) * ⟪ξ, e⟫_ℝ) *
          Real.sin ⟪ξ, w - interiorCenter73⟫_ℝ := funext fun w ↦ by ring
    rw [hrew]
    have hsin_d : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ Real.sin ⟪ξ, w - interiorCenter73⟫_ℝ)
        ((Real.cos ⟪ξ, y - interiorCenter73⟫_ℝ) • innerSL ℝ ξ) y := by
      simpa [Function.comp_def] using
        HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) y
          (Real.hasDerivAt_sin ⟪ξ, y - interiorCenter73⟫_ℝ) hsub
    refine (hsin_d.const_mul
      (-(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) * ⟪ξ, e⟫_ℝ)).congr_fderiv
      ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring

private lemma fderiv_fderiv_interiorIncidentWave_space
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (e : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ interiorIncidentWave z t) y e) x e =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
          Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ * ⟪ξ, e⟫_ℝ ^ 2 := by
  rw [(hasFDerivAt_fderiv_interiorIncidentWave_space x t e).fderiv]
  have hint2 : Integrable (interiorWaveDir1Deriv t e x) volume :=
    Integrable.mono'
      ((integrable_pow_norm_gaussian2D 2).const_mul (‖e‖ / (2 * Real.pi)))
      (continuous_interiorWaveDir1Deriv t e x).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ norm_interiorWaveDir1Deriv_le t e x ξ)
  refine ((ContinuousLinearMap.apply ℝ ℝ e).integral_comp_comm hint2).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply, interiorWaveDir1Deriv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma differentiableAt_fderiv_interiorIncidentWave_space
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    DifferentiableAt ℝ (fderiv ℝ (fun y ↦ interiorIncidentWave y t)) x := by
  have hcomp : (fun y ↦ interiorIncidentWave y t) =
      Function.uncurry interiorIncidentWave ∘ fun y ↦ (y, t) :=
    funext fun y ↦ (Function.uncurry_apply_pair interiorIncidentWave y t).symm
  have hu_cd : ContDiff ℝ 2 (fun y ↦ interiorIncidentWave y t) := by
    rw [hcomp]
    exact contDiff_two_interiorIncidentWave.comp (contDiff_id.prodMk contDiff_const)
  exact (hu_cd.contDiffAt.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
    (by norm_num)

private lemma sum_fderiv_fderiv_interiorIncidentWave_eq
    (v : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ interiorIncidentWave z t) y (v i)) x (v i)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
          Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ * ‖ξ‖ ^ 2 := by
  have hint_v : ∀ i, Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
        Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ * ⟪ξ, v i⟫_ℝ ^ 2) volume := fun i ↦ by
    have hinner_i : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, v i⟫_ℝ :=
      continuous_id.inner continuous_const
    have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, x - interiorCenter73⟫_ℝ :=
      continuous_id.inner continuous_const
    have hcont_i : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
          Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ * ⟪ξ, v i⟫_ℝ ^ 2 := by fun_prop
    refine Integrable.mono' ((integrable_pow_norm_gaussian2D 2).div_const (2 * Real.pi))
      hcont_i.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    have hF : 0 ≤ gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      div_nonneg (gaussianHankelSpec_nonneg ‖ξ‖) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hF,
      abs_of_nonneg (sq_nonneg ⟪ξ, v i⟫_ℝ)]
    have hcs : |⟪ξ, v i⟫_ℝ| ≤ ‖ξ‖ := by
      simpa [v.orthonormal.norm_eq_one] using abs_real_inner_le_norm ξ (v i)
    have hsq : ⟪ξ, v i⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hle1 : (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) *
        (|Real.cos (‖ξ‖ * t)| * |Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ|) ≤
        gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
      mul_le_of_le_one_right hF (mul_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
    calc (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * |Real.cos (‖ξ‖ * t)| *
            |Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ| * ⟪ξ, v i⟫_ℝ ^ 2
        = (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) *
            (|Real.cos (‖ξ‖ * t)| * |Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ|) *
            ⟪ξ, v i⟫_ℝ ^ 2 := by ring
      _ ≤ (gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * ‖ξ‖ ^ 2 :=
            mul_le_mul hle1 hsq (sq_nonneg _) hF
      _ = ‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) := by ring
  rw [Fin.sum_univ_two, fderiv_fderiv_interiorIncidentWave_space,
    fderiv_fderiv_interiorIncidentWave_space, ← integral_add (hint_v 0) (hint_v 1)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hsum2 : ⟪ξ, v 0⟫_ℝ ^ 2 + ⟪ξ, v 1⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using v.sum_sq_inner_left ξ
  dsimp only
  rw [← mul_add, hsum2]

private lemma laplacian_interiorIncidentWave_fourier (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun y ↦ interiorIncidentWave y t) x =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
          Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ * ‖ξ‖ ^ 2 := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    (differentiableAt_fderiv_interiorIncidentWave_space x t)]
  exact sum_fderiv_fderiv_interiorIncidentWave_eq (EuclideanSpace.basisFun (Fin 2) ℝ) x t

private lemma laplacian_interiorIncidentWave_hankel (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Δ (fun y ↦ interiorIncidentWave y t) x =
      ∫ k in Ioi (0 : ℝ),
        -(gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k ^ 3 *
          Real.cos (k * t)) := by
  rw [laplacian_interiorIncidentWave_fourier]
  let H₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦
    ((-(gaussianHankelSpec ‖ξ‖ * ‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * t) / (2 * Real.pi)) : ℝ) : ℂ)
  have hH₂_polar : ∀ k > 0, ∀ φ, H₂ (MeasureTheory.polarVec2D k φ) =
      ((-(gaussianHankelSpec k * k ^ 2 * Real.cos (k * t) / (2 * Real.pi)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (0 : ℤ) * φ) := fun k hk φ ↦ by
    dsimp only [H₂]
    rw [MeasureTheory.norm_polarVec2D_of_nonneg hk.le, Int.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one]
  have hrad₂_int : IntegrableOn
      (fun k : ℝ ↦
        ((-(gaussianHankelSpec k * k ^ 2 * Real.cos (k * t) / (2 * Real.pi)) : ℝ) : ℂ) * (k : ℂ))
      (Ioi 0) volume := by
    rw [MeasureTheory.integrableOn_mul_ofReal_iff]
    refine ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
      Integrable.mono' ((integrableOn_gaussianHankel_pow 3).div_const (2 * Real.pi))
        (by fun_prop : Continuous _).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hF := gaussianHankelSpec_nonneg k
    have hk_pos : 0 < k := mem_Ioi.mp hk
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hk_pos.le), Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg hF,
      abs_of_nonneg (sq_nonneg k), abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc gaussianHankelSpec k * k ^ 2 * |Real.cos (k * t)| / (2 * Real.pi) * k
        = (k ^ 3 * gaussianHankelSpec k / (2 * Real.pi)) * |Real.cos (k * t)| := by ring
      _ ≤ k ^ 3 * gaussianHankelSpec k / (2 * Real.pi) :=
          mul_le_of_le_one_right (div_nonneg (mul_nonneg (pow_pos hk_pos 3).le hF) (by positivity))
            (Real.abs_cos_le_one _)
  let v := x - interiorCenter73
  have hf2 := MeasureTheory.fourierPhys2D_angularMode_of_radial hH₂_polar hrad₂_int ‖v‖
    (Complex.arg ⟨v 0, v 1⟩)
  rw [← eq_polarVec2D_norm_arg v] at hf2
  simp only [zpow_zero, mul_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero] at hf2
  have hre2 := congrArg Complex.re hf2
  have hlhs_re : (MeasureTheory.fourierPhys2D H₂ v).re =
      ∫ ξ : EuclideanSpace ℝ (Fin 2),
        -(gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * Real.cos (‖ξ‖ * t) *
          Real.cos ⟪ξ, x - interiorCenter73⟫_ℝ * ‖ξ‖ ^ 2 := by
    rw [MeasureTheory.fourierPhys2D_def, ← Complex.reCLM_apply]
    have hin : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ⟪ξ, v⟫_ℝ :=
      continuous_id.inner continuous_const
    have hint_c2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪ξ, v⟫_ℝ : ℂ)) * H₂ ξ) volume := by
      refine Integrable.mono' ((integrable_pow_norm_gaussian2D 2).div_const (2 * Real.pi))
        (by dsimp only [H₂]; fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [H₂]
      have hF := gaussianHankelSpec_nonneg ‖ξ‖
      rw [norm_mul, show -Complex.I * (⟪ξ, v⟫_ℝ : ℂ) =
          ((-⟪ξ, v⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_div, abs_mul, abs_mul, abs_of_nonneg hF, abs_of_nonneg (sq_nonneg ‖ξ‖),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      calc gaussianHankelSpec ‖ξ‖ * ‖ξ‖ ^ 2 * |Real.cos (‖ξ‖ * t)| / (2 * Real.pi)
          = (‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖ / (2 * Real.pi)) * |Real.cos (‖ξ‖ * t)| := by ring
        _ ≤ ‖ξ‖ ^ 2 * gaussianHankelSpec ‖ξ‖ / (2 * Real.pi) :=
            mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    rw [← ContinuousLinearMap.integral_comp_comm _ hint_c2]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply, H₂, v]
    rw [show -Complex.I * (⟪ξ, x - interiorCenter73⟫_ℝ : ℂ) =
        ((-⟪ξ, x - interiorCenter73⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_I_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero]
    ring
  have hcast : 2 * (Real.pi : ℂ) * MeasureTheory.hankelTransform 0
      (fun k : ℝ ↦
        ((-(gaussianHankelSpec k * k ^ 2 * Real.cos (k * t) / (2 * Real.pi)) : ℝ) : ℂ)) ‖v‖ =
      ((∫ k in Ioi (0 : ℝ),
        -(gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k ^ 3 *
          Real.cos (k * t)) : ℝ) : ℂ) := by
    rw [MeasureTheory.hankelTransform_def, ← integral_const_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_).trans integral_complex_ofReal
    have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    dsimp only [v]; push_cast; field_simp [h2piC]
  exact hlhs_re.symm.trans (hre2.trans (by rw [hcast, Complex.ofReal_re]))

/-- **Exact 2D acoustic wave equation**
$\partial_t^2 u^{\mathrm{inc}} - \Delta u^{\mathrm{inc}} = 0$ for `interiorIncidentWave` across all
$(x, t) \in \mathbb{R}^2 \times \mathbb{R}$. -/
theorem acousticWaveOp_interiorIncidentWave (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    TauCeti.acousticWaveOp 1 interiorIncidentWave x t = 0 := by
  rw [TauCeti.acousticWaveOp_def, iteratedDeriv_two_interiorIncidentWave_time,
    laplacian_interiorIncidentWave_hankel, inv_one, one_pow, one_mul, sub_self]

/-- Bundled `TauCeti.SatisfiesClassicalWaveEq 1` certificate for `interiorIncidentWave` on every
spatial domain `Ω ⊆ ℝ^2` (in particular `unitDisk2D`). -/
theorem satisfiesClassicalWaveEq_interiorIncidentWave (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.SatisfiesClassicalWaveEq 1 interiorIncidentWave Ω := by
  rw [TauCeti.satisfiesClassicalWaveEq_iff]
  exact ⟨zero_lt_one, contDiff_two_interiorIncidentWave.contDiffOn,
    fun x _ t ↦ acousticWaveOp_interiorIncidentWave x t⟩

/-- Sound-soft interior Dirichlet boundary datum $g(x, t) = -u^{\mathrm{inc}}(x, t)$ on the unit
circle $\partial \mathcal{D}$. -/
def interiorDirichletData73 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  -interiorIncidentWave x t

/-- Definitional unfolding of `interiorDirichletData73`. -/
theorem interiorDirichletData73_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    interiorDirichletData73 x t = -interiorIncidentWave x t := by
  rw [interiorDirichletData73]

/-! ### Exterior MFS Source Ring Placement ($R = 11/10$) for the Interior Unit-Disk Problem -/

/-- For every exterior source radius $R > 1$, every circular MFS source point `diskSourcePt R K j`
lies strictly outside the closed unit disk `closure unitDisk2D`, with uniform separation
$R - 1 \le \|x_m^{\mathcal{D}} - y_j^{\mathcal{D}}\|$ from every boundary collocation point. -/
theorem diskSourcePt_notMem_closure_and_sep_of_one_lt {R : ℝ} (hR : 1 < R)
    (M K : ℕ) (m : Fin M) (j : Fin K) :
    diskSourcePt R K j ∉ closure unitDisk2D ∧
      R - 1 ≤ ‖diskCollocPt M m - diskSourcePt R K j‖ := by
  have hclos : closure unitDisk2D ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [unitDisk2D_def]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hle : ‖diskSourcePt R K j‖ ≤ 1 := mem_closedBall_zero_iff.mp (hclos hmem)
    rw [norm_diskSourcePt, abs_of_pos (zero_lt_one.trans hR)] at hle
    linarith
  · have hsep := abs_one_sub_le_norm_diskCollocPt_sub_diskSourcePt R m j
    rw [abs_of_pos (zero_lt_one.trans hR), abs_sub_comm, abs_of_pos (sub_pos.mpr hR)] at hsep
    exact hsep

/-- At the interior benchmark source radius $R = 11/10$, every MFS source point
`diskSourcePt (11 / 10) K j` lies outside `closure unitDisk2D` and satisfies the uniform separation
$1/10 \le \|x_m^{\mathcal{D}} - y_j^{\mathcal{D}}\|$ from every `diskCollocPt M m`. -/
theorem diskSourcePt_eleven_tenths_exterior_and_sep (M K : ℕ) (m : Fin M) (j : Fin K) :
    diskSourcePt (11 / 10) K j ∉ closure unitDisk2D ∧
      (1 / 10 : ℝ) ≤ ‖diskCollocPt M m - diskSourcePt (11 / 10) K j‖ := by
  obtain ⟨hnot, hsep⟩ := diskSourcePt_notMem_closure_and_sep_of_one_lt
    (by norm_num : (1 : ℝ) < 11 / 10) M K m j
  exact ⟨hnot, (by norm_num : (1 / 10 : ℝ) ≤ 11 / 10 - 1).trans hsep⟩

/-! ### Subsection 7.3 Integration-Differential Typo Witnesses -/

/-- Literal formalization of the printed integral with dummy integration variable $t$:
$\int_0^\infty F(k) J_0(k \|x - x_0\|) k \cos(k t)\,dt$. -/
def interiorLiteralDtIntegral (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in Ioi (0 : ℝ),
    gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k * Real.cos (k * t)

/-- Definitional unfolding of `interiorLiteralDtIntegral`. -/
theorem interiorLiteralDtIntegral_def (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    interiorLiteralDtIntegral k x =
      ∫ t in Ioi (0 : ℝ),
        gaussianHankelSpec k * Real.besselJ 0 (k * ‖x - interiorCenter73‖) * k *
          Real.cos (k * t) := by
  rw [interiorLiteralDtIntegral]

/-- Non-integrability of $t \mapsto c \cos(k t)$ on $(0, \infty)$ for $c \ne 0$ and $k > 0$. -/
theorem not_integrableOn_cos_mul_Ioi {c k : ℝ} (hc : c ≠ 0) (hk : 0 < k) :
    ¬ IntegrableOn (fun t : ℝ ↦ c * Real.cos (k * t)) (Ioi 0) volume := by
  intro hint
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.cos (k * t)) (Ioi 0) volume :=
    Integrable.congr (hint.const_mul c⁻¹)
      (ae_of_all _ fun t ↦ by dsimp only; exact inv_mul_cancel_left₀ hc _)
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 h1 tendsto_id
  have heval : ∀ b : ℝ, ∫ t in (0 : ℝ)..b, Real.cos (k * t) = Real.sin (k * b) / k := fun b ↦ by
    have hd : ∀ t ∈ uIcc (0 : ℝ) b,
        HasDerivAt (fun τ : ℝ ↦ Real.sin (k * τ) / k) (Real.cos (k * t)) t := fun t _ ↦ by
      refine (((hasDerivAt_id' t).const_mul k).sin.div_const k).congr_deriv ?_
      field_simp [hk.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b)]
    simp
  have hsin_lim : Tendsto (fun b : ℝ ↦ Real.sin (k * b) / k) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.cos (k * t))) :=
    hlim.congr fun b ↦ heval b
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) * (2 * Real.pi) + Real.pi / 2) / k
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) * (2 * Real.pi)) / k
  have ha_top : Tendsto a atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < 2 * Real.pi)
      ).atTop_add tendsto_const_nhds).atTop_div_const hk
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by positivity : (0 : ℝ) < 2 * Real.pi)).atTop_div_const hk
  have hla : Tendsto (fun n : ℕ ↦ Real.sin (k * a n) / k) atTop (𝓝 (1 / k)) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp [a]
    rw [mul_div_cancel₀ _ hk.ne', add_comm, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hlb : Tendsto (fun n : ℕ ↦ Real.sin (k * b n) / k) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp [b]
    have h0 : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_nat_mul_two_pi 0 n
    rw [mul_div_cancel₀ _ hk.ne', h0, zero_div]
  have heq1 := tendsto_nhds_unique (hsin_lim.comp ha_top) hla
  have heq2 := tendsto_nhds_unique (hsin_lim.comp hb_top) hlb
  exact (one_div_ne_zero hk.ne') (heq1.symm.trans heq2)

/-- Concrete divergence witness at $k = 1$ and $x = x_0 = (1/4, 0)$: the integrand amplitude
$F(1) J_0(0) \cdot 1 = \frac{1}{100} e^{-1/200} > 0$, so the literal `dt` integral fails to be
integrable on $(0, \infty)$ (and evaluates under Bochner totalization to `0`, disagreeing with the
nonzero initial displacement $u^{\mathrm{inc}}(x_0, 0) = 1$). -/
theorem interiorLiteralDtIntegral_eq_zero_ne_init :
    ¬ IntegrableOn (fun t : ℝ ↦
        gaussianHankelSpec 1 * Real.besselJ 0 (1 * ‖interiorCenter73 - interiorCenter73‖) * 1 *
          Real.cos (1 * t)) (Ioi 0) volume ∧
      interiorLiteralDtIntegral 1 interiorCenter73 = 0 ∧
      interiorLiteralDtIntegral 1 interiorCenter73 ≠ interiorGaussianInit interiorCenter73 := by
  have hJ0 : Real.besselJ 0 0 = 1 := by simp [Real.besselJ_zero]
  have hamp_ne : gaussianHankelSpec 1 *
      Real.besselJ 0 (1 * ‖interiorCenter73 - interiorCenter73‖) * 1 ≠ 0 := by
    rw [sub_self, norm_zero, mul_zero, hJ0, mul_one, mul_one, gaussianHankelSpec_def]
    positivity
  have hnot : ¬ IntegrableOn (fun t : ℝ ↦
      gaussianHankelSpec 1 * Real.besselJ 0 (1 * ‖interiorCenter73 - interiorCenter73‖) * 1 *
        Real.cos (1 * t)) (Ioi 0) volume :=
    not_integrableOn_cos_mul_Ioi hamp_ne zero_lt_one
  have hzero : interiorLiteralDtIntegral 1 interiorCenter73 = 0 :=
    integral_undef hnot
  have hinit : interiorGaussianInit interiorCenter73 = 1 := by
    simp [interiorGaussianInit_def]
  exact ⟨hnot, hzero, by rw [hzero, hinit]; exact zero_ne_one⟩

end Papers.arxiv_2203_00996

end
