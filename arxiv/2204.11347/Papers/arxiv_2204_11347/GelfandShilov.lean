module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2204_11347.Defs
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.FourierRestriction.SteinTomasConv
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Two-Dimensional Gelfand–Shilov Analytic Family $I_z$ and Vertical Gamma Bounds

This module formalizes the two-dimensional Gelfand–Shilov analytic family of tempered
distributions $I_z$ (`gelfandShilovIz`), its unnormalized Fourier transform
$\widehat{I_z} = 2\pi I_{2-z}$ (correcting the factor $4\pi$ printed in Section 4 of Godoy and
Rocha, `arXiv:2204.11347`), and the vertical-line exponential growth bounds for the Gamma
prefactors along $\mathrm{Re}(z) = -(\alpha_1 + \alpha_2)/m$ and $\mathrm{Re}(z) = 2$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace ENNReal FourierTransform Real SchwartzMap

/-! ### Unnormalized Fourier transform on Schwartz space -/

/-- Rescaling equivalence $\xi \mapsto (2\pi)^{-1} \xi$ converting the normalized Fourier
transform into the unnormalized convention
$\widehat{\psi}(\xi) = \int e^{-i\langle x, \xi \rangle} \psi(x)$. -/
noncomputable def invTwoPiEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    V ≃L[ℝ] V where
  toFun := fun ξ ↦ (2 * π)⁻¹ • ξ
  invFun := fun ξ ↦ (2 * π) • ξ
  left_inv ξ := by
    dsimp only; rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  right_inv ξ := by
    dsimp only; rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  map_add' _ _ := smul_add _ _ _
  map_smul' r x := by simp only [RingHom.id_apply]; exact smul_comm (2 * π)⁻¹ r x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

/-- Unnormalized Fourier transform $\widehat{\psi}(\xi) = \int e^{-i\langle x, \xi \rangle} \psi(x)$
acting on Schwartz space. -/
noncomputable def fourierUnnormSchwartz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ψ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiEquiv V) (𝓕 ψ)

theorem fourierUnnormSchwartz_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ψ : 𝓢(V, ℂ)) :
    fourierUnnormSchwartz ψ =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiEquiv V) (𝓕 ψ) := by
  rw [fourierUnnormSchwartz]

@[simp]
theorem fourierUnnormSchwartz_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ψ : 𝓢(V, ℂ)) (ξ : V) :
    fourierUnnormSchwartz ψ ξ = fourierUnnorm (fun x ↦ ψ x) ξ := by
  rw [fourierUnnormSchwartz_def]
  change (𝓕 ψ) ((2 * π)⁻¹ • ξ) = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, fourierUnnorm_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right, smul_eq_mul,
    show 2 * π * -((2 * π)⁻¹ * ⟪x, ξ⟫_ℝ) = -⟪x, ξ⟫_ℝ by field_simp [h2pi]]
  push_cast
  rw [neg_mul]

theorem fourierUnnorm_gaussian_R2 {t : ℝ} (ht : 0 < t) (x : R2) :
    fourierUnnorm (fun ξ : R2 ↦ Complex.exp (-((t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) x =
      (π / (t : ℂ)) * Complex.exp (-((‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ)) := by
  have hfg := fourier_gaussian_innerProductSpace (V := R2) (b := (t : ℂ))
    (by simpa using ht) ((2 * π)⁻¹ • x)
  have hdim : Module.finrank ℝ R2 = 2 := by simp
  have h2pi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hft : fourierUnnorm (fun ξ : R2 ↦ Complex.exp (-((t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) x =
      (𝓕 fun ξ : R2 ↦ Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2)) ((2 * π)⁻¹ • x) := by
    rw [fourierUnnorm_apply, Real.fourier_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, inner_smul_right]
    congr 2
    · rw [show 2 * π * -((2 * π)⁻¹ * ⟪ξ, x⟫_ℝ) = -⟪ξ, x⟫_ℝ by field_simp [h2pi]]
      push_cast; rw [neg_mul]
    · push_cast; ring
  rw [hft, hfg, hdim]
  simp only [Nat.cast_ofNat, div_self (two_ne_zero' ℂ), Complex.cpow_one, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  congr 1
  push_cast
  ring_nf
  field_simp [hpi, htC]

/-! ### Radial and Gamma–Mellin integral identities -/

private lemma norm_cexp_neg_ofReal (x : ℝ) : ‖Complex.exp (-(x : ℂ))‖ = Real.exp (-x) := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]

private lemma ofReal_cpow_real_mul_eq {r : ℝ} (hr : 0 < r) (x : ℝ) (w : ℂ) :
    (((r : ℂ) ^ (x : ℂ)) ^ w) = (r : ℂ) ^ ((x : ℂ) * w) := by
  have hr_pow : 0 < r ^ x := Real.rpow_pos_of_pos hr x
  rw [← Complex.ofReal_cpow hr.le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pow.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr_pow.le, ← Complex.ofReal_log hr.le, Real.log_rpow hr]
  congr 1; push_cast; ring

private theorem integral_radial_R2 (f : ℝ → ℂ) :
    ∫ s : R2, f ‖s‖ = ((2 * π : ℝ) : ℂ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) * f r := by
  have hrad := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure R2)) f
  have hdim : Module.finrank ℝ R2 = 2 := by simp
  have hball : (volume : Measure R2).real (Metric.ball (0 : R2) 1) = π := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hrad, hdim, hball]
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem integral_Ioi_rpow_mul_cexp_neg_mul {w : ℂ} (hw : 0 < w.re) {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) * Complex.exp (-((a * u : ℝ) : ℂ)) =
      (a : ℂ) ^ (-w) * Complex.Gamma w := by
  have hchange := MeasureTheory.integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * Complex.exp (-(t : ℂ))) 0 ha
  rw [mul_zero] at hchange
  have hGamma : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-(t : ℂ)) =
      Complex.Gamma w := by
    rw [Complex.Gamma_eq_integral hw]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.ofReal_exp, Complex.ofReal_neg]; ring
  have hconj : ∫ u in Ioi (0 : ℝ), ((a * u : ℝ) : ℂ) ^ (w - 1) *
      Complex.exp (-((a * u : ℝ) : ℂ)) =
      (a : ℂ) ^ (w - 1) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) * Complex.exp (-((a * u : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hu.le]; ring
  rw [hGamma, hconj, Complex.real_smul] at hchange
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hmain : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (w - 1) * Complex.exp (-((a * u : ℝ) : ℂ)) =
      (a : ℂ) ^ (-(w - 1)) * ((a : ℂ)⁻¹ * Complex.Gamma w) := by
    apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl ha_ne))
    rw [hchange, ← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ ha_ne, add_neg_cancel,
      Complex.cpow_zero, one_mul, Complex.ofReal_inv]
  rw [hmain, ← mul_assoc, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ha_ne]
  congr 2; ring

private theorem integral_Ioi_rpow_mul_cexp_neg_sq {z : ℂ} (hz : 0 < z.re) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * Complex.Gamma (z / 2) := by
  have hz2 : 0 < (z / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hG := integral_Ioi_rpow_mul_cexp_neg_mul hz2 zero_lt_one
  simp only [one_mul, Complex.ofReal_one, Complex.one_cpow] at hG
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ sq_pos_of_pos hr,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi (0 : ℝ)) :=
    fun _ (hr₁ : 0 < _) _ (hr₂ : 0 < _) hEq ↦ by nlinarith
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Ioi 0) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    at hG
  have heq : ∫ r in Ioi (0 : ℝ), |2 * r| •
      (((r ^ 2 : ℝ) : ℂ) ^ (z / 2 - 1) * Complex.exp (-((r ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hpow : ((r ^ 2 : ℝ) : ℂ) ^ (z / 2 - 1) = (r : ℂ) ^ (z - 2) := by
      rw [Complex.ofReal_pow, ← Complex.cpow_natCast, Nat.cast_ofNat, ← Complex.ofReal_ofNat,
        ofReal_cpow_real_mul_eq hr 2]
      congr 1; push_cast; ring
    rw [abs_of_pos (mul_pos two_pos hr), Complex.real_smul, hpow]
    calc ((2 * r : ℝ) : ℂ) * ((r : ℂ) ^ (z - 2) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)))
        = (2 : ℂ) * (((r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ (z - 2)) *
            Complex.exp (-((r ^ 2 : ℝ) : ℂ))) := by
          push_cast; rw [Complex.cpow_one]; ring
      _ = (2 : ℂ) * ((r : ℂ) ^ (z - 1) * Complex.exp (-((r ^ 2 : ℝ) : ℂ))) := by
          rw [← Complex.cpow_add _ _ hr_ne]; congr 3; ring
  rw [heq] at hG; linear_combination (1 / 2 : ℂ) * hG

private theorem integral_Ioi_rpow_mul_cexp_neg_div {z : ℂ} (hz : 0 < z.re) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-z / 2 - 1) * Complex.exp (-((a / t : ℝ) : ℂ)) =
      (a : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := by
  have hz2 : 0 < (z / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hG := integral_Ioi_rpow_mul_cexp_neg_mul hz2 ha
  have himg : (fun u : ℝ ↦ u⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ inv_pos.mpr hu, fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩
  have hinj : InjOn (fun u : ℝ ↦ u⁻¹) (Ioi (0 : ℝ)) := fun _ _ _ _ hEq ↦ inv_injective hEq
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ x⁻¹) (-(u ^ 2)⁻¹) (Ioi 0) u :=
    fun _ (hu : 0 < _) ↦ (hasDerivAt_inv hu.ne').hasDerivWithinAt
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : ∫ u in Ioi (0 : ℝ), |-(u ^ 2)⁻¹| •
      (((u⁻¹ : ℝ) : ℂ) ^ (-z / 2 - 1) * Complex.exp (-((a / u⁻¹ : ℝ) : ℂ))) =
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (z / 2 - 1) * Complex.exp (-((a * u : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu)), Complex.real_smul,
      div_inv_eq_mul, Complex.ofReal_inv, Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    split_ifs with harg
    · exfalso; rw [Complex.arg_ofReal_of_nonneg hu.le] at harg; exact Real.pi_pos.ne' harg.symm
    · calc (↑(u ^ 2) : ℂ)⁻¹ *
            (((u : ℂ) ^ (-z / 2 - 1))⁻¹ * Complex.exp (-((a * u : ℝ) : ℂ)))
          = (((u : ℂ) ^ (-2 : ℂ)) * (u : ℂ) ^ (z / 2 + 1)) * Complex.exp (-((a * u : ℝ) : ℂ)) := by
            rw [Complex.ofReal_pow, ← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_neg,
              ← mul_assoc]
            congr 2
            congr 1; ring
        _ = (u : ℂ) ^ (z / 2 - 1) * Complex.exp (-((a * u : ℝ) : ℂ)) := by
            congr 1; rw [← Complex.cpow_add _ _ hu_ne]; congr 1; ring
  rw [hcongr, hG]; congr 2; ring

private theorem integral_R2_norm_rpow_mul_cexp_neg_sq {z : ℂ} (hz : 0 < z.re) :
    ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)) =
      (π : ℂ) * Complex.Gamma (z / 2) := by
  rw [integral_radial_R2 (fun r : ℝ ↦ ((r : ℂ) ^ (z - 2)) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)))]
  have heq : ∫ r in Ioi (0 : ℝ), (r : ℂ) * ((r : ℂ) ^ (z - 2) * Complex.exp (-((r ^ 2 : ℝ) : ℂ))) =
      ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    calc (r : ℂ) * ((r : ℂ) ^ (z - 2) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)))
        = ((r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ (z - 2)) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)) := by
          rw [Complex.cpow_one]; ring
      _ = (r : ℂ) ^ (z - 1) * Complex.exp (-((r ^ 2 : ℝ) : ℂ)) := by
          rw [← Complex.cpow_add _ _ hr_ne]; congr 2; ring
  rw [heq, integral_Ioi_rpow_mul_cexp_neg_sq hz]; push_cast; ring

/-! ### 2D Gelfand–Shilov analytic distribution family $I_z$ -/

/-- The two-dimensional Gelfand–Shilov analytic distribution family
$I_z(\psi) = \frac{2^{-z/2}}{\pi \Gamma(z/2)} \int_{\mathbb{R}^2} |s|^{z-2}
(\psi(s) - \psi(0) e^{-|s|^2})\,ds + 2^{-z/2}\psi(0)$,
holomorphic on $\{\mathrm{Re}(z) > -1\}$. -/
noncomputable def gelfandShilovIz (z : ℂ) (ψ : 𝓢(R2, ℂ)) : ℂ :=
  (2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2)) *
      (∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) *
        (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) +
    (2 : ℂ) ^ (-z / 2) * ψ 0

theorem gelfandShilovIz_def (z : ℂ) (ψ : 𝓢(R2, ℂ)) :
    gelfandShilovIz z ψ =
      (2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2)) *
          (∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) *
            (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) +
        (2 : ℂ) ^ (-z / 2) * ψ 0 := by
  rw [gelfandShilovIz]

private noncomputable def subGaussianSchwartz (ψ : 𝓢(R2, ℂ)) : 𝓢(R2, ℂ) :=
  ψ - ψ 0 • SchwartzMap.gaussian (V := R2) (b := 1) (by norm_num)

private theorem subGaussianSchwartz_apply (ψ : 𝓢(R2, ℂ)) (s : R2) :
    subGaussianSchwartz ψ s = ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)) := by
  simp [subGaussianSchwartz, SchwartzMap.gaussian_apply]

private theorem norm_subGaussianSchwartz_le_mul_norm (ψ : 𝓢(R2, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : R2, ‖subGaussianSchwartz ψ s‖ ≤ C * ‖s‖ := by
  let φ : 𝓢(R2, ℂ) := subGaussianSchwartz ψ
  obtain ⟨C, hder⟩ := φ.decay' 0 1
  have hC : 0 ≤ C := by
    have h0 := hder 0; simp only [norm_zero, pow_zero, one_mul] at h0
    exact (norm_nonneg _).trans h0
  refine ⟨C, hC, fun s ↦ ?_⟩
  have hder1 : ∀ x : R2, ‖iteratedFDeriv ℝ 1 (fun y : R2 ↦ φ y) x‖ ≤ C := fun x ↦ by
    have h1 := hder x
    simp only [pow_zero, one_mul] at h1
    exact h1
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x : R2 ↦ φ x) (f' := fun x : R2 ↦ fderiv ℝ (fun y : R2 ↦ φ y) x) (C := C)
    (fun x _ ↦ (φ.differentiableAt).hasFDerivAt.hasFDerivWithinAt)
    (fun x _ ↦ by simpa [norm_iteratedFDeriv_one] using hder1 x)
    convex_univ (mem_univ (0 : R2)) (mem_univ s)
  have h0 : φ 0 = 0 := by simp [φ, subGaussianSchwartz_apply]
  simpa [φ, h0, dist_zero_right] using hmv

private theorem aestronglyMeasurable_compl_zero {f : R2 → ℂ}
    (hf : ContinuousOn f ({0} : Set R2)ᶜ) : AEStronglyMeasurable f volume := by
  have hae : ∀ᵐ x : R2, x ∈ ({0} : Set R2)ᶜ :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : R2))
  rw [← Measure.restrict_eq_self_of_ae_mem hae]
  exact hf.aestronglyMeasurable (measurableSet_singleton (0 : R2)).compl

private theorem aestronglyMeasurable_norm_rpow_mul_schwartz (z : ℂ) (φ : 𝓢(R2, ℂ)) :
    AEStronglyMeasurable (fun s : R2 ↦ ((‖s‖ : ℂ) ^ (z - 2)) * φ s) volume :=
  aestronglyMeasurable_compl_zero <|
    ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.cpow_const fun _ hs ↦
      Or.inl (by simp [norm_pos_iff.mpr (mem_compl_singleton_iff.mp hs)])).mul
      φ.continuous.continuousOn

private theorem integrable_of_bound_ball_compl {f : R2 → ℂ}
    (hf_meas : AEStronglyMeasurable f volume) {C₀ C₁ p : ℝ} (hp : -2 < p)
    (hball : ∀ s : R2, s ≠ 0 → ‖s‖ < 1 → ‖f s‖ ≤ C₀ * ‖s‖ ^ p)
    (hcompl : ∀ s : R2, 1 ≤ ‖s‖ → ‖f s‖ ≤ C₁ * ‖s‖ ^ (-3 : ℝ)) :
    Integrable f volume := by
  rw [← integrable_norm_iff hf_meas]
  have hball_int : IntegrableOn (fun s : R2 ↦ ‖f s‖) (Metric.ball (0 : R2) 1) volume := by
    have hb : IntegrableOn (fun s : R2 ↦ ‖s‖ ^ p) (Metric.ball (0 : R2) 1) volume := by
      refine TauCeti.integrableOn_norm_rpow_ball ?_
      simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; linarith
    refine (hb.const_mul C₀).mono' hf_meas.norm.restrict ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : R2))),
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with s hs hlt
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hball s hs (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
  have hcompl_int : IntegrableOn (fun s : R2 ↦ ‖f s‖) (Metric.ball (0 : R2) 1)ᶜ volume := by
    have hsub : (Metric.ball (0 : R2) 1)ᶜ ⊆ (Metric.closedBall (0 : R2) (1 / 2))ᶜ := by
      intro s hs; simp only [mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right, not_lt, not_le] at hs ⊢; linarith
    have hc : IntegrableOn (fun s : R2 ↦ ‖s‖ ^ (-3 : ℝ))
        (Metric.closedBall (0 : R2) (1 / 2))ᶜ volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by norm_num)]
      simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; norm_num
    refine ((hc.mono_set hsub).const_mul C₁).mono' hf_meas.norm.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hcompl s (by simpa [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hs)
  simpa using hball_int.union hcompl_int

private theorem norm_rpow_mul_schwartz_compl_bound (p : ℝ) (φ : 𝓢(R2, ℂ)) :
    ∃ C₁ : ℝ, ∀ s : R2, 1 ≤ ‖s‖ → ‖s‖ ^ p * ‖φ s‖ ≤ C₁ * ‖s‖ ^ (-3 : ℝ) := by
  let N : ℕ := Nat.ceil (max 0 p) + 3
  obtain ⟨CN, hsupN⟩ := φ.decay' N 0
  simp only [norm_iteratedFDeriv_zero] at hsupN
  refine ⟨CN, fun s hs ↦ ?_⟩
  have hs0 : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one hs
  have hexp_le : p ≤ (N : ℝ) - 3 := by
    have h1 : p ≤ (Nat.ceil (max 0 p) : ℝ) := (le_max_right 0 p).trans (Nat.le_ceil _)
    simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hpow : ‖s‖ ^ p ≤ ‖s‖ ^ (-3 : ℝ) * ‖s‖ ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs0]
    exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have hdec : ‖s‖ ^ N * ‖φ s‖ ≤ CN := hsupN s
  calc ‖s‖ ^ p * ‖φ s‖ ≤ (‖s‖ ^ (-3 : ℝ) * ‖s‖ ^ N) * ‖φ s‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ‖s‖ ^ (-3 : ℝ) * (‖s‖ ^ N * ‖φ s‖) := by ring
    _ ≤ ‖s‖ ^ (-3 : ℝ) * CN := mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hs0.le _)
    _ = CN * ‖s‖ ^ (-3 : ℝ) := by ring

private theorem integrable_norm_rpow_mul_schwartz {z : ℂ} (hz : 0 < z.re) (ψ : 𝓢(R2, ℂ)) :
    Integrable (fun s : R2 ↦ ((‖s‖ : ℂ) ^ (z - 2)) * ψ s) := by
  obtain ⟨C0, hsup⟩ := ψ.decay' 0 0
  simp only [norm_iteratedFDeriv_zero] at hsup
  obtain ⟨C1, hcompl⟩ := norm_rpow_mul_schwartz_compl_bound (z.re - 2) ψ
  refine integrable_of_bound_ball_compl (aestronglyMeasurable_norm_rpow_mul_schwartz z ψ)
    (C₀ := C0) (C₁ := C1) (p := z.re - 2) (by linarith) (fun s hs _ ↦ ?_) (fun s hs ↦ ?_)
  · have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0, Complex.sub_re, Complex.re_ofNat]
    have hψs : ‖ψ s‖ ≤ C0 := by
      have h1 := hsup s
      simp only [pow_zero, one_mul] at h1
      exact h1
    nlinarith [Real.rpow_nonneg hs0.le (z.re - 2)]
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hs),
      Complex.sub_re, Complex.re_ofNat]
    exact hcompl s hs

private theorem integrable_norm_rpow_mul_sub_gaussian {z : ℂ} (hz : -1 < z.re) (ψ : 𝓢(R2, ℂ)) :
    Integrable (fun s : R2 ↦ ((‖s‖ : ℂ) ^ (z - 2)) *
      (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) := by
  let φ : 𝓢(R2, ℂ) := subGaussianSchwartz ψ
  have hcongr : (fun s : R2 ↦ ((‖s‖ : ℂ) ^ (z - 2)) *
      (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) =
      fun s : R2 ↦ ((‖s‖ : ℂ) ^ (z - 2)) * φ s := by ext s; rw [subGaussianSchwartz_apply]
  rw [hcongr]
  obtain ⟨C1, _, hlip⟩ := norm_subGaussianSchwartz_le_mul_norm ψ
  obtain ⟨C2, hcompl⟩ := norm_rpow_mul_schwartz_compl_bound (z.re - 2) φ
  refine integrable_of_bound_ball_compl (aestronglyMeasurable_norm_rpow_mul_schwartz z φ)
    (C₀ := C1) (C₁ := C2) (p := z.re - 1) (by linarith) (fun s hs _ ↦ ?_) (fun s hs ↦ ?_)
  · have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0, Complex.sub_re, Complex.re_ofNat]
    calc ‖s‖ ^ (z.re - 2) * ‖φ s‖ ≤ ‖s‖ ^ (z.re - 2) * (C1 * ‖s‖) :=
          mul_le_mul_of_nonneg_left (hlip s) (Real.rpow_nonneg hs0.le _)
      _ = C1 * (‖s‖ ^ (z.re - 2) * ‖s‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = C1 * ‖s‖ ^ (z.re - 1) := by rw [← Real.rpow_add hs0]; congr 2; ring
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le zero_lt_one hs),
      Complex.sub_re, Complex.re_ofNat]
    exact hcompl s hs

/-- For $\mathrm{Re}(z) > 0$, $I_z(\psi)$ reduces to the standard Riesz integral
$\frac{2^{-z/2}}{\pi \Gamma(z/2)} \int_{\mathbb{R}^2} |s|^{z-2} \psi(s)\,ds$. -/
theorem gelfandShilovIz_eq_integral_of_re_pos {z : ℂ} (hz : 0 < z.re) (ψ : 𝓢(R2, ℂ)) :
    gelfandShilovIz z ψ =
      (2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2)) *
        ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * ψ s := by
  rw [gelfandShilovIz_def]
  have hint1 := integrable_norm_rpow_mul_schwartz hz ψ
  have hint2 : Integrable (fun s : R2 ↦
      ((‖s‖ : ℂ) ^ (z - 2)) * (ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) := by
    have hg := integrable_norm_rpow_mul_schwartz hz
      (ψ 0 • SchwartzMap.gaussian (V := R2) (b := 1) (by norm_num))
    convert hg using 1; ext s; simp [SchwartzMap.gaussian_apply]
  have hsub : (∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) *
      (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) =
      (∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * ψ s) -
        ψ 0 * ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)) := by
    have hlin : (fun s : R2 ↦ ((‖s‖ : ℂ) ^ (z - 2)) *
        (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) =
        fun s : R2 ↦ ((‖s‖ : ℂ) ^ (z - 2)) * ψ s -
          ((‖s‖ : ℂ) ^ (z - 2)) * (ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ))) := by ext s; ring
    have hpull : (∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) *
        (ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) =
        ψ 0 * ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by ring)
    rw [hlin, integral_sub hint1 hint2, hpull]
  rw [hsub, integral_R2_norm_rpow_mul_cexp_neg_sq hz]
  have hz2 : 0 < (z / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hden_ne : (π : ℂ) * Complex.Gamma (z / 2) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.Gamma_ne_zero_of_re_pos hz2)
  rw [mul_sub, mul_left_comm _ (ψ 0), div_mul_cancel₀ _ hden_ne]
  ring

/-- At $z = 0$, $I_0 = \delta_0$, i.e., $I_0(\psi) = \psi(0)$. -/
@[simp]
theorem gelfandShilovIz_zero (ψ : 𝓢(R2, ℂ)) : gelfandShilovIz 0 ψ = ψ 0 := by
  rw [gelfandShilovIz_def, neg_zero, zero_div, Complex.Gamma_zero, mul_zero, div_zero, zero_mul,
    zero_add, Complex.cpow_zero, one_mul]

/-- At $z = 2$, $I_2(\psi) = \frac{1}{2\pi} \int_{\mathbb{R}^2} \psi(s)\,ds$. -/
theorem gelfandShilovIz_two (ψ : 𝓢(R2, ℂ)) :
    gelfandShilovIz 2 ψ = (1 / (2 * π : ℂ)) * ∫ s : R2, ψ s := by
  rw [gelfandShilovIz_eq_integral_of_re_pos (by norm_num)]
  have h2 : (2 : ℂ) ^ (-(2 : ℂ) / 2) = 1 / 2 := by
    rw [show -(2 : ℂ) / 2 = -1 by ring, Complex.cpow_neg_one]; norm_num
  have hg : Complex.Gamma ((2 : ℂ) / 2) = 1 := by
    rw [show (2 : ℂ) / 2 = 1 by ring, Complex.Gamma_one]
  rw [h2, hg]; simp only [sub_self, Complex.cpow_zero, one_mul, mul_one]; ring

/-- Holomorphicity of $z \mapsto I_z(\psi)$ on the open half-plane $\{\mathrm{Re}(z) > -1\}$. -/
theorem differentiableOn_gelfandShilovIz (ψ : 𝓢(R2, ℂ)) :
    DifferentiableOn ℂ (fun z ↦ gelfandShilovIz z ψ) {z : ℂ | -1 < z.re} := by
  have hpre : Differentiable ℂ (fun z : ℂ ↦
      (2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))) := by
    have h1 : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2)) :=
      (differentiable_id.neg.div_const 2).const_cpow (Or.inl two_ne_zero)
    have h2 : Differentiable ℂ (fun z : ℂ ↦ (Complex.Gamma (z / 2))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const 2)
    have heq : (fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))) =
        fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2) * (π : ℂ)⁻¹ * (Complex.Gamma (z / 2))⁻¹ := by
      ext z; rw [div_eq_mul_inv, mul_inv, mul_assoc]
    rw [heq]; exact (h1.mul_const _).mul h2
  have hconst : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (-z / 2) * ψ 0) :=
    ((differentiable_id.neg.div_const 2).const_cpow (Or.inl two_ne_zero)).mul_const _
  have hint_diff : DifferentiableOn ℂ (fun z : ℂ ↦
      ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) *
        (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) {z : ℂ | -1 < z.re} := by
    intro z₀ (hz₀ : -1 < z₀.re)
    let r : ℝ := (z₀.re + 1) / 2
    have hr : 0 < r := half_pos (by linarith)
    let a : ℝ := z₀.re - r
    have ha : -1 < a := by dsimp only [a, r]; linarith
    let b : ℝ := z₀.re + r
    let ε : ℝ := (a + 1) / 2
    have hε : 0 < ε := half_pos (by linarith)
    let φ : 𝓢(R2, ℂ) := subGaussianSchwartz ψ
    obtain ⟨C1, hC1, hlip⟩ := norm_subGaussianSchwartz_le_mul_norm ψ
    let N : ℕ := Nat.ceil (max 0 (b - 1)) + 3
    obtain ⟨CN, hsupN⟩ := φ.decay' N 0
    simp only [norm_iteratedFDeriv_zero] at hsupN
    have hCN : 0 ≤ CN := by
      have h0 := hsupN 0
      simp only [norm_zero, zero_pow (by omega : N ≠ 0), zero_mul] at h0
      exact h0
    let bound : R2 → ℝ := fun s ↦
      if ‖s‖ < 1 then (C1 / ε) * ‖s‖ ^ (a - ε - 1) else CN * ‖s‖ ^ (-3 : ℝ)
    have hbound_int : Integrable bound volume := by
      classical
      have hmeas : AEStronglyMeasurable (fun s : R2 ↦ (bound s : ℂ)) volume := by
        refine (Complex.measurable_ofReal.comp (Measurable.ite
          (measurableSet_lt continuous_norm.measurable measurable_const)
          (measurable_const.mul (continuous_norm.measurable.pow_const _))
          (measurable_const.mul (continuous_norm.measurable.pow_const _)))).aestronglyMeasurable
      have h1 := integrable_of_bound_ball_compl hmeas (C₀ := C1 / ε) (C₁ := CN)
        (p := a - ε - 1) (by dsimp only [ε]; linarith)
        (fun s _ hlt ↦ by
          dsimp only [bound]; split_ifs
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
        (fun s hge ↦ by
          dsimp only [bound]; split_ifs with hlt
          · linarith
          · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      rw [← integrable_norm_iff hmeas] at h1
      refine h1.congr (Filter.Eventually.of_forall fun s ↦ ?_)
      simp [Real.norm_of_nonneg
        (show 0 ≤ bound s from by dsimp only [bound]; split_ifs <;> positivity)]
    let F : ℂ → R2 → ℂ := fun z s ↦ ((‖s‖ : ℂ) ^ (z - 2)) * φ s
    let F' : ℂ → R2 → ℂ := fun z s ↦ ((‖s‖ : ℂ) ^ (z - 2)) * Complex.log (‖s‖ : ℂ) * φ s
    have hball_re : ∀ z ∈ Metric.ball z₀ r, a ≤ z.re ∧ z.re ≤ b := fun z hz ↦ by
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
      have h2 : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h3 := abs_lt.mp (h1.trans_lt h2)
      exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := z₀) (s := Metric.ball z₀ r) (bound := bound)
      (Metric.ball_mem_nhds z₀ hr)
      (Eventually.of_forall fun z ↦ aestronglyMeasurable_norm_rpow_mul_schwartz z φ)
      (by convert integrable_norm_rpow_mul_sub_gaussian hz₀ ψ using 1; ext s
          simp [F, φ, subGaussianSchwartz_apply])
      (aestronglyMeasurable_compl_zero <|
        ((((Complex.continuous_ofReal.comp continuous_norm).continuousOn.cpow_const fun _ hs ↦
          Or.inl (by simp [norm_pos_iff.mpr (mem_compl_singleton_iff.mp hs)])).mul
          (ContinuousOn.congr
            (f := fun s : R2 ↦ ((Real.log ‖s‖ : ℝ) : ℂ))
            (g := fun s : R2 ↦ Complex.log (‖s‖ : ℂ))
            (Complex.continuous_ofReal.comp_continuousOn
              (Real.continuousOn_log.comp continuous_norm.continuousOn fun _ hs ↦ by
                simp [norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hs)]))
            fun s _ ↦ (Complex.ofReal_log (norm_nonneg s)).symm)).mul φ.continuous.continuousOn))
      (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with s hs z hz
        have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
        have hlog : ‖Complex.log (‖s‖ : ℂ)‖ = |Real.log ‖s‖| := by
          rw [← Complex.ofReal_log hs0.le, Complex.norm_real, Real.norm_eq_abs]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0, hlog]
        simp only [Complex.sub_re, Complex.re_ofNat, bound]
        obtain ⟨hza, hzb⟩ := hball_re z hz
        split_ifs with hlt
        · have hpow : ‖s‖ ^ (z.re - 2) ≤ ‖s‖ ^ (a - 2) :=
            Real.rpow_le_rpow_of_exponent_ge hs0 hlt.le (by linarith)
          have hlog_le : |Real.log ‖s‖| ≤ (1 / ε) * ‖s‖ ^ (-ε) := by
            rw [abs_of_nonpos (Real.log_nonpos hs0.le hlt.le)]
            have h1 : ε * (-Real.log ‖s‖) = Real.log (‖s‖ ^ (-ε)) := by
              rw [Real.log_rpow hs0]; ring
            have h2 : Real.log (‖s‖ ^ (-ε)) ≤ ‖s‖ ^ (-ε) :=
              (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 _)).trans (by linarith)
            rw [one_div_mul_eq_div, le_div_iff₀' hε]; linarith
          calc ‖s‖ ^ (z.re - 2) * |Real.log ‖s‖| * ‖φ s‖
              ≤ ‖s‖ ^ (a - 2) * ((1 / ε) * ‖s‖ ^ (-ε)) * (C1 * ‖s‖) :=
                mul_le_mul (mul_le_mul hpow hlog_le (abs_nonneg _) (Real.rpow_nonneg hs0.le _))
                  (hlip s) (norm_nonneg _) (by positivity)
            _ = (C1 / ε) * (‖s‖ ^ (a - 2) * ‖s‖ ^ (-ε) * ‖s‖ ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = (C1 / ε) * ‖s‖ ^ (a - ε - 1) := by
                rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 2; ring
        · have hge : 1 ≤ ‖s‖ := not_lt.mp hlt
          have hlog_le : |Real.log ‖s‖| ≤ ‖s‖ := by
            rw [abs_of_nonneg (Real.log_nonneg hge)]
            exact (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
          have hexp_le : z.re - 1 ≤ (N : ℝ) - 3 := by
            have h1 : b - 1 ≤ (Nat.ceil (max 0 (b - 1)) : ℝ) :=
              (le_max_right 0 (b - 1)).trans (Nat.le_ceil _)
            simp only [N, Nat.cast_add, Nat.cast_ofNat]; linarith
          have hpow : ‖s‖ ^ (z.re - 2) * |Real.log ‖s‖| ≤ ‖s‖ ^ (-3 : ℝ) * ‖s‖ ^ N := by
            calc ‖s‖ ^ (z.re - 2) * |Real.log ‖s‖|
                ≤ ‖s‖ ^ (z.re - 2) * ‖s‖ ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
                  exact mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hs0.le _)
              _ = ‖s‖ ^ (z.re - 1) := by rw [← Real.rpow_add hs0]; congr 1; ring
              _ ≤ ‖s‖ ^ (-3 : ℝ) * ‖s‖ ^ N := by
                  rw [← Real.rpow_natCast, ← Real.rpow_add hs0]
                  exact Real.rpow_le_rpow_of_exponent_le hge (by linarith)
          calc ‖s‖ ^ (z.re - 2) * |Real.log ‖s‖| * ‖φ s‖
              ≤ (‖s‖ ^ (-3 : ℝ) * ‖s‖ ^ N) * ‖φ s‖ :=
                mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ = ‖s‖ ^ (-3 : ℝ) * (‖s‖ ^ N * ‖φ s‖) := by ring
            _ ≤ ‖s‖ ^ (-3 : ℝ) * CN :=
                mul_le_mul_of_nonneg_left (hsupN s) (Real.rpow_nonneg hs0.le _)
            _ = CN * ‖s‖ ^ (-3 : ℝ) := by ring)
      hbound_int
      (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with s hs z _
        have hs0 : (‖s‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)
        have h1 : HasDerivAt (fun ζ : ℂ ↦ (‖s‖ : ℂ) ^ (ζ - 2))
            ((‖s‖ : ℂ) ^ (z - 2) * Complex.log (‖s‖ : ℂ)) z := by
          simpa using ((hasDerivAt_id z).sub_const 2).const_cpow (Or.inl hs0)
        exact h1.mul_const (φ s))
    have hcongr : (fun z : ℂ ↦ ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) *
        (ψ s - ψ 0 * Complex.exp (-((‖s‖ ^ 2 : ℝ) : ℂ)))) = fun z ↦ ∫ s : R2, F z s := by
      ext z; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      simp [F, φ, subGaussianSchwartz_apply]
    rw [hcongr]; exact hderiv.2.differentiableAt.differentiableWithinAt
  refine ((hpre.differentiableOn.mul hint_diff).add hconst.differentiableOn).congr fun z _ ↦ ?_
  simp only [Pi.add_apply, Pi.mul_apply, gelfandShilovIz_def]

/-! ### Unnormalized Fourier transform $\widehat{I_z} = 2\pi I_{2-z}$ -/

private theorem integral_Ioi_rpow_mul_exp_neg_mul_real {w a : ℝ} (hw : 0 < w) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (w - 1) * Real.exp (-(a * t)) = a ^ (-w) * Real.Gamma w := by
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hC := congrArg Complex.re
    (integral_Ioi_rpow_mul_cexp_neg_mul (w := (w : ℂ)) (by simpa using hw) ha)
  have hint : Integrable (fun t : ℝ ↦
      (t : ℂ) ^ ((w : ℂ) - 1) * Complex.exp (-((a * t : ℝ) : ℂ))) μt := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hw ha).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
        Or.inl (by simpa using ht)).mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg).continuousOn
        ).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_cexp_neg_ofReal]
      simp
  have hre : (∫ t : ℝ, (t : ℂ) ^ ((w : ℂ) - 1) * Complex.exp (-((a * t : ℝ) : ℂ)) ∂μt).re =
      ∫ t : ℝ, t ^ (w - 1) * Real.exp (-(a * t)) ∂μt := by
    rw [← Complex.reCLM_apply]
    refine (Complex.reCLM.integral_comp_comm hint).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [Complex.reCLM_apply]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.le,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  change (∫ t : ℝ, (t : ℂ) ^ ((w : ℂ) - 1) * Complex.exp (-((a * t : ℝ) : ℂ)) ∂μt).re = _ at hC
  rw [hre, ← Complex.ofReal_neg, ← Complex.ofReal_cpow ha.le, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hC
  exact hC

private theorem integral_norm_rpow_mul_fourierUnnormSchwartz {z : ℂ}
    (hz0 : 0 < z.re) (hz2 : z.re < 2) (ψ : 𝓢(R2, ℂ)) :
    Complex.Gamma (1 - z / 2) *
        ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (z - 2)) * fourierUnnormSchwartz ψ ξ =
      (π : ℂ) * Complex.Gamma (z / 2) * (2 : ℂ) ^ z *
        ∫ x : R2, ((‖x‖ : ℂ) ^ (-z)) * ψ x := by
  let μt : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hw_re : 0 < (1 - z / 2).re := by
    rw [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
  have hz_half_re : 0 < (z / 2).re := by rw [Complex.div_ofNat_re]; linarith
  let H₁ : ℝ × R2 → ℂ := fun p ↦
    (p.1 : ℂ) ^ (-z / 2) * Complex.exp (-((p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)) *
      fourierUnnormSchwartz ψ p.2
  have hH₁_meas : AEStronglyMeasurable H₁ (μt.prod volume) := by
    have hcont : ContinuousOn H₁ (Ioi (0 : ℝ) ×ˢ univ) :=
      (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow_const
        fun _ hp ↦ Or.inl (by simpa using hp.1)).mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.comp
          (continuous_fst.mul ((continuous_norm.pow 2).comp continuous_snd))).neg
        ).continuousOn).mul
        ((fourierUnnormSchwartz ψ).continuous.comp continuous_snd).continuousOn
    have hrestr : (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set R2)) =
        μt.prod volume := by
      simpa [μt] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure R2))
          (Ioi (0 : ℝ)) (univ : Set R2)).symm
    rw [← hrestr]; exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have hH₁_int : Integrable H₁ (μt.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff' hH₁_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with ξ hξ
      have hξ_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
      have h1 : Integrable (fun t : ℝ ↦
          (t : ℂ) ^ ((1 - z / 2) - 1) * Complex.exp (-((‖ξ‖ ^ 2 * t : ℝ) : ℂ))) μt := by
        refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hw_re hξ_pos).mono' ?_ ?_
        · exact ((Complex.continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
            Or.inl (by simpa using ht)).mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).neg
            ).continuousOn).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_cexp_neg_ofReal]
          simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, mul_comm]
          exact le_rfl
      convert h1.mul_const (fourierUnnormSchwartz ψ ξ) using 1
      ext t; dsimp only [H₁]
      congr 1; congr 1
      · congr 1; ring
      · congr 2; push_cast; ring
    · have hint_ξ := integrable_norm_rpow_mul_schwartz (z := (z.re : ℂ)) (by simpa using hz0)
        (fourierUnnormSchwartz ψ)
      refine (hint_ξ.norm.const_mul (Real.Gamma (1 - z.re / 2))).congr ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with ξ hξ
      have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hinner : ∫ t : ℝ, ‖H₁ (t, ξ)‖ ∂μt =
          (∫ t in Ioi (0 : ℝ), t ^ ((1 - z.re / 2) - 1) * Real.exp (-(‖ξ‖ ^ 2 * t))) *
            ‖fourierUnnormSchwartz ψ ξ‖ := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        simp only [H₁, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, norm_cexp_neg_ofReal]
        congr 2
        · congr 1
          simp only [Complex.div_ofNat_re, Complex.neg_re]
          ring
        · ring_nf
      rw [hinner, integral_Ioi_rpow_mul_exp_neg_mul_real (by linarith) (sq_pos_of_pos hξ0),
        ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hξ0]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat, Nat.cast_ofNat]
      have hexp_eq : ‖ξ‖ ^ ((2 : ℝ) * -(1 - z.re / 2)) = ‖ξ‖ ^ (z.re - 2) := by congr 1; ring
      rw [hexp_eq]; ring
  have hlhs : Complex.Gamma (1 - z / 2) *
      ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (z - 2)) * fourierUnnormSchwartz ψ ξ =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-z / 2) *
        ∫ ξ : R2, Complex.exp (-((t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * fourierUnnormSchwartz ψ ξ := by
    have houter : Complex.Gamma (1 - z / 2) *
        ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (z - 2)) * fourierUnnormSchwartz ψ ξ =
        ∫ ξ : R2, ∫ t : ℝ, H₁ (t, ξ) ∂μt := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with ξ hξ
      have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hinner_t : ∫ t : ℝ, H₁ (t, ξ) ∂μt =
          (∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ ((1 - z / 2) - 1) * Complex.exp (-((‖ξ‖ ^ 2 * t : ℝ) : ℂ))) *
            fourierUnnormSchwartz ψ ξ := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [H₁]
        congr 1; congr 1
        · congr 1; ring
        · congr 2; push_cast; ring
      rw [hinner_t, integral_Ioi_rpow_mul_cexp_neg_mul hw_re (sq_pos_of_pos hξ0),
        Complex.ofReal_pow, ← Complex.cpow_natCast, Nat.cast_ofNat, ← Complex.ofReal_ofNat,
        ofReal_cpow_real_mul_eq hξ0 2]
      simp only [Complex.ofReal_ofNat]
      have hpow : (‖ξ‖ : ℂ) ^ ((2 : ℂ) * -(1 - z / 2)) = (‖ξ‖ : ℂ) ^ (z - 2) := by
        congr 1; ring
      rw [hpow]; ring
    rw [houter, ← MeasureTheory.integral_integral_swap hH₁_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [H₁]; ring
  have hgauss_swap : ∀ t : ℝ, 0 < t →
      ∫ ξ : R2, Complex.exp (-((t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * fourierUnnormSchwartz ψ ξ =
        ∫ x : R2, ψ x * ((π / (t : ℂ)) * Complex.exp (-((‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ))) := by
    intro t ht
    let H₂ : R2 × R2 → ℂ := fun p ↦
      Complex.exp (-((t * ‖p.1‖ ^ 2 : ℝ) : ℂ)) *
        (Complex.exp (-((⟪p.2, p.1⟫_ℝ : ℂ) * Complex.I)) * ψ p.2)
    have hH₂_cont : Continuous H₂ := by dsimp only [H₂]; fun_prop
    let g_t : 𝓢(R2, ℂ) := SchwartzMap.gaussian (V := R2) (b := (t : ℂ)) (by simpa using ht)
    have hH₂_int : Integrable H₂ (volume.prod volume) := by
      rw [MeasureTheory.integrable_prod_iff' hH₂_cont.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
      · refine (g_t.integrable.norm.mul_const ‖ψ x‖).mono'
          (hH₂_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
        filter_upwards with ξ
        simp [H₂, g_t, SchwartzMap.gaussian_apply, Complex.norm_exp, Complex.neg_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      · refine (ψ.integrable.norm.const_mul (∫ ξ : R2, ‖g_t ξ‖)).congr ?_
        filter_upwards with x
        have hinner : ∫ ξ : R2, ‖H₂ (ξ, x)‖ = (∫ ξ : R2, ‖g_t ξ‖) * ‖ψ x‖ := by
          rw [← integral_mul_const]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          simp [H₂, g_t, SchwartzMap.gaussian_apply, Complex.norm_exp, Complex.neg_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        rw [hinner, mul_comm]
    have h1 : ∫ ξ : R2, Complex.exp (-((t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * fourierUnnormSchwartz ψ ξ =
        ∫ ξ : R2, ∫ x : R2, H₂ (ξ, x) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only; rw [fourierUnnormSchwartz_apply, fourierUnnorm_apply, ← integral_const_mul]
    rw [h1, MeasureTheory.integral_integral_swap hH₂_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : ∫ ξ : R2, H₂ (ξ, x) =
        ψ x * fourierUnnorm (fun ξ : R2 ↦ Complex.exp (-((t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) x := by
      rw [fourierUnnorm_apply, ← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      simp only [H₂, real_inner_comm]; ring
    rw [hinner, fourierUnnorm_gaussian_R2 ht x]
  let H₃ : ℝ × R2 → ℂ := fun p ↦
    (p.1 : ℂ) ^ (-z / 2) *
      (ψ p.2 * ((π / (p.1 : ℂ)) * Complex.exp (-((‖p.2‖ ^ 2 / (4 * p.1) : ℝ) : ℂ))))
  have hH₃_meas : AEStronglyMeasurable H₃ (μt.prod volume) := by
    have hcont : ContinuousOn H₃ (Ioi (0 : ℝ) ×ˢ univ) := by
      have h1 : ContinuousOn (fun p : ℝ × R2 ↦ (p.1 : ℂ) ^ (-z / 2)) (Ioi (0 : ℝ) ×ˢ univ) :=
        (Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow_const fun _ hp ↦
          Or.inl (by simpa using hp.1)
      have h2 : ContinuousOn (fun p : ℝ × R2 ↦ (π : ℂ) / (p.1 : ℂ)) (Ioi (0 : ℝ) ×ˢ univ) :=
        continuousOn_const.div (Complex.continuous_ofReal.comp continuous_fst).continuousOn
          fun _ hp ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt hp.1)
      have hdiv : ContinuousOn (fun p : ℝ × R2 ↦ ‖p.2‖ ^ 2 / ((4 : ℝ) * p.1))
          (Ioi (0 : ℝ) ×ˢ univ) :=
        ContinuousOn.div
          ((continuous_norm.pow 2).comp continuous_snd).continuousOn
          (continuous_const.mul continuous_fst).continuousOn
          fun _ hp ↦ mul_ne_zero (by norm_num) (ne_of_gt hp.1)
      have h3 : ContinuousOn
          (fun p : ℝ × R2 ↦ Complex.exp (-((‖p.2‖ ^ 2 / (4 * p.1) : ℝ) : ℂ)))
          (Ioi (0 : ℝ) ×ˢ univ) :=
        Complex.continuous_exp.comp_continuousOn
          (Complex.continuous_ofReal.comp_continuousOn hdiv).neg
      exact (h1.mul ((ψ.continuous.comp continuous_snd).continuousOn.mul (h2.mul h3)))
    have hrestr : (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set R2)) =
        μt.prod volume := by
      simpa [μt] using
        (Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure R2))
          (Ioi (0 : ℝ)) (univ : Set R2)).symm
    rw [← hrestr]; exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have hH₃_int : Integrable H₃ (μt.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff' hH₃_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with x hx
      have hx_pos : 0 < ‖x‖ ^ 2 / 4 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by norm_num)
      have hdom := (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (a := z.re / 2) (r := ‖x‖ ^ 2 / 4)
        (by linarith) hx_pos).const_mul (π * ‖ψ x‖)
      refine hdom.mono' ?_ ?_
      · have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-z / 2)) (Ioi 0) :=
          Complex.continuous_ofReal.continuousOn.cpow_const fun _ (ht : 0 < _) ↦
            Or.inl (by simpa using ht)
        have h2 : ContinuousOn (fun t : ℝ ↦ (π : ℂ) / (t : ℂ)) (Ioi 0) :=
          continuousOn_const.div Complex.continuous_ofReal.continuousOn
            fun _ (ht : 0 < _) ↦ Complex.ofReal_ne_zero.mpr ht.ne'
        have hdiv : ContinuousOn (fun t : ℝ ↦ ‖x‖ ^ 2 / ((4 : ℝ) * t)) (Ioi 0) :=
          ContinuousOn.div continuousOn_const (continuous_const.mul continuous_id).continuousOn
            fun _ (ht : 0 < _) ↦ mul_ne_zero (by norm_num) ht.ne'
        have h3 : ContinuousOn (fun t : ℝ ↦ Complex.exp (-((‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ))) (Ioi 0) :=
          Complex.continuous_exp.comp_continuousOn
            (Complex.continuous_ofReal.comp_continuousOn hdiv).neg
        exact (h1.mul ((continuousOn_const (c := ψ x)).mul (h2.mul h3))).aestronglyMeasurable
          (μ := volume) measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        simp only [H₃, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg ht.le,
          norm_cexp_neg_ofReal]
        have hre_z : (-z / 2).re = -z.re / 2 := by
          simp only [Complex.div_ofNat_re, Complex.neg_re]
        have htpow : t ^ (-(z.re / 2 + 1)) = t ^ (-z.re / 2) * t⁻¹ := by
          rw [show -(z.re / 2 + 1) = -z.re / 2 + (-1 : ℝ) by ring, Real.rpow_add ht,
            Real.rpow_neg_one]
        rw [hre_z, htpow, show ‖x‖ ^ 2 / (4 * t) = ‖x‖ ^ 2 / 4 / t by ring]
        exact le_of_eq (by ring)
    · have hint_x := integrable_norm_rpow_mul_schwartz (z := ((2 - z.re : ℝ) : ℂ))
        (by simp; linarith) ψ
      refine (hint_x.norm.const_mul (π * Real.Gamma (z.re / 2) * (2 : ℝ) ^ z.re)).congr ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_pos : 0 < ‖x‖ ^ 2 / 4 := div_pos (sq_pos_of_pos hx0) (by norm_num)
      have hinner : ∫ t : ℝ, ‖H₃ (t, x)‖ ∂μt =
          (π * ‖ψ x‖) *
            ∫ t in Ioi (0 : ℝ), t ^ (-(z.re / 2 + 1)) * Real.exp (-(‖x‖ ^ 2 / 4 / t)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        simp only [H₃, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg ht.le,
          norm_cexp_neg_ofReal]
        have hre_z : (-z / 2).re = -z.re / 2 := by
          simp only [Complex.div_ofNat_re, Complex.neg_re]
        have htpow : t ^ (-(z.re / 2 + 1)) = t ^ (-z.re / 2) * t⁻¹ := by
          rw [show -(z.re / 2 + 1) = -z.re / 2 + (-1 : ℝ) by ring, Real.rpow_add ht,
            Real.rpow_neg_one]
        rw [hre_z, htpow, show ‖x‖ ^ 2 / (4 * t) = ‖x‖ ^ 2 / 4 / t by ring]; ring
      rw [hinner, TauCeti.integral_rpow_mul_exp_neg_div_Ioi (by linarith) hx_pos, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat]
      have hpow4 : (1 / (‖x‖ ^ 2 / 4)) ^ (z.re / 2) = (2 : ℝ) ^ z.re * ‖x‖ ^ (-z.re) := by
        have hbase : 1 / (‖x‖ ^ 2 / 4) = (2 : ℝ) ^ (2 : ℝ) * ‖x‖ ^ (-2 : ℝ) := by
          rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_neg hx0.le,
            show ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (2 : ℕ) by norm_cast]
          field_simp [hx0.ne']
        rw [hbase, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hx0.le, show (2 : ℝ) * (z.re / 2) = z.re by ring,
          show (-2 : ℝ) * (z.re / 2) = -z.re by ring]
      rw [hpow4, show (2 : ℝ) - z.re - 2 = -z.re by ring]; ring
  have hmid : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-z / 2) *
      ∫ ξ : R2, Complex.exp (-((t * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * fourierUnnormSchwartz ψ ξ =
      ∫ x : R2, ∫ t : ℝ, H₃ (t, x) ∂μt := by
    rw [← MeasureTheory.integral_integral_swap hH₃_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [hgauss_swap t ht, ← integral_const_mul]
  rw [hlhs, hmid, ← integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_pos : 0 < ‖x‖ ^ 2 / 4 := div_pos (sq_pos_of_pos hx0) (by norm_num)
  have hinner_t : ∫ t : ℝ, H₃ (t, x) ∂μt =
      (π : ℂ) * ψ x * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (-z / 2 - 1) * Complex.exp (-(((‖x‖ ^ 2 / 4) / t : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have htpow : (t : ℂ) ^ (-z / 2 - 1) = (t : ℂ) ^ (-z / 2) * (t : ℂ)⁻¹ := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ ht_ne, Complex.cpow_neg_one]
    simp only [H₃]; rw [htpow, show ‖x‖ ^ 2 / (4 * t) = (‖x‖ ^ 2 / 4) / t by ring]; ring
  rw [hinner_t, integral_Ioi_rpow_mul_cexp_neg_div hz0 hx_pos]
  have hpow4 : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) ^ (-z / 2) = (2 : ℂ) ^ z * (‖x‖ : ℂ) ^ (-z) := by
    have h4 : ((‖x‖ ^ 2 / 4 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) * ((((2 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; norm_num; ring
    rw [h4, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      Complex.ofReal_pow, ← Complex.cpow_natCast, Nat.cast_ofNat, ← Complex.ofReal_ofNat,
      ofReal_cpow_real_mul_eq hx0 2, Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    split_ifs with harg
    · exfalso
      rw [show (((2 : ℝ) ^ 2 : ℝ) : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (by norm_num)] at harg
      exact Real.pi_pos.ne' harg.symm
    · rw [← Complex.cpow_neg,
        show (((2 : ℝ) ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) ^ ((2 : ℝ) : ℂ) by norm_num,
        ofReal_cpow_real_mul_eq (two_pos : (0 : ℝ) < 2) 2]
      simp only [Complex.ofReal_ofNat]
      have h1 : (2 : ℂ) * (-z / 2) = -z := by ring
      have h2 : (2 : ℂ) * -(-z / 2) = z := by ring
      rw [h1, h2, mul_comm]
  rw [hpow4]; ring

/-- On the strip $-1 < \mathrm{Re}(z) < 3$, the unnormalized Fourier transform of $I_z$ satisfies
$\widehat{I_z}(\psi) := I_z(\widehat{\psi}) = 2\pi \, I_{2-z}(\psi)$. -/
theorem gelfandShilovIz_fourierUnnorm {z : ℂ} (hz0 : -1 < z.re) (hz2 : z.re < 3) (ψ : 𝓢(R2, ℂ)) :
    gelfandShilovIz z (fourierUnnormSchwartz ψ) = (2 * π : ℂ) * gelfandShilovIz (2 - z) ψ := by
  let U : Set ℂ := {w : ℂ | -1 < w.re ∧ w.re < 3}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_conn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 3)).isPreconnected
  let F : ℂ → ℂ := fun w ↦ gelfandShilovIz w (fourierUnnormSchwartz ψ)
  let G : ℂ → ℂ := fun w ↦ (2 * π : ℂ) * gelfandShilovIz (2 - w) ψ
  have hF_an : AnalyticOnNhd ℂ F U :=
    ((differentiableOn_gelfandShilovIz (fourierUnnormSchwartz ψ)).mono
      fun _ (hw : _ ∈ U) ↦ hw.1).analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := by
    have hdiff : DifferentiableOn ℂ G U := fun w hw ↦ by
      have hmap : DifferentiableAt ℂ (fun ζ : ℂ ↦ 2 - ζ) w :=
        (differentiableAt_const 2).sub differentiableAt_id
      have hw' : -1 < (2 - w).re := by rw [Complex.sub_re, Complex.re_ofNat]; linarith [hw.2]
      exact ((differentiableOn_gelfandShilovIz ψ (2 - w) hw').comp w
        hmap.differentiableWithinAt (fun ζ hζ ↦ by
          have hζ' : -1 < ζ.re ∧ ζ.re < 3 := hζ
          change -1 < (2 - ζ).re; rw [Complex.sub_re, Complex.re_ofNat]; linarith [hζ'.2])
        ).const_mul (2 * π : ℂ)
    exact hdiff.analyticOnNhd hU_open
  have hstrip : ∀ w : ℂ, 0 < w.re → w.re < 2 → F w = G w := by
    intro w hw0 hw2
    have hw2' : 0 < (2 - w).re := by rw [Complex.sub_re, Complex.re_ofNat]; linarith
    have hw_half : 0 < (w / 2).re := by rw [Complex.div_ofNat_re]; linarith
    have hw_one_sub : 0 < (1 - w / 2).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]; linarith
    dsimp only [F, G]
    rw [gelfandShilovIz_eq_integral_of_re_pos hw0 (fourierUnnormSchwartz ψ),
      gelfandShilovIz_eq_integral_of_re_pos hw2' ψ]
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hg1_ne : Complex.Gamma (w / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_half
    have hg2_ne : Complex.Gamma (1 - w / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_one_sub
    have hrel := integral_norm_rpow_mul_fourierUnnormSchwartz hw0 hw2 ψ
    have hden1 : (π : ℂ) * Complex.Gamma (w / 2) ≠ 0 := mul_ne_zero hpi_ne hg1_ne
    have hden2 : (π : ℂ) * Complex.Gamma (1 - w / 2) ≠ 0 := mul_ne_zero hpi_ne hg2_ne
    have hpow2 : (2 : ℂ) ^ (-w / 2) * (2 : ℂ) ^ w = (2 : ℂ) ^ (w / 2) := by
      rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    have hpow3 : (2 : ℂ) ^ (-(1 - w / 2)) * (2 : ℂ) = (2 : ℂ) ^ (w / 2) := by
      calc (2 : ℂ) ^ (-(1 - w / 2)) * (2 : ℂ)
          = (2 : ℂ) ^ (-(1 - w / 2)) * (2 : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = (2 : ℂ) ^ (w / 2) := by rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    have hw_sub : (2 - w) / 2 = 1 - w / 2 := by ring
    have hw_neg_sub : -(2 - w) / 2 = -(1 - w / 2) := by ring
    have hw_exp : (2 - w) - 2 = -w := by ring
    rw [hw_sub, hw_neg_sub, hw_exp]
    apply mul_left_cancel₀ (mul_ne_zero hden1 hden2)
    have hL : ((π : ℂ) * Complex.Gamma (w / 2) * ((π : ℂ) * Complex.Gamma (1 - w / 2))) *
        ((2 : ℂ) ^ (-w / 2) / ((π : ℂ) * Complex.Gamma (w / 2)) *
          ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (w - 2)) * fourierUnnormSchwartz ψ ξ) =
        (π : ℂ) * ((2 : ℂ) ^ (-w / 2) * (Complex.Gamma (1 - w / 2) *
          ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (w - 2)) * fourierUnnormSchwartz ψ ξ)) := by
      calc ((π : ℂ) * Complex.Gamma (w / 2) * ((π : ℂ) * Complex.Gamma (1 - w / 2))) *
            ((2 : ℂ) ^ (-w / 2) / ((π : ℂ) * Complex.Gamma (w / 2)) *
              ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (w - 2)) * fourierUnnormSchwartz ψ ξ)
          = (((π : ℂ) * Complex.Gamma (w / 2)) *
              ((2 : ℂ) ^ (-w / 2) / ((π : ℂ) * Complex.Gamma (w / 2)))) *
              ((π : ℂ) * Complex.Gamma (1 - w / 2) *
                ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (w - 2)) * fourierUnnormSchwartz ψ ξ) := by ring
        _ = (2 : ℂ) ^ (-w / 2) * ((π : ℂ) * Complex.Gamma (1 - w / 2) *
              ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (w - 2)) * fourierUnnormSchwartz ψ ξ) := by
            rw [mul_div_cancel₀ _ hden1]
        _ = (π : ℂ) * ((2 : ℂ) ^ (-w / 2) * (Complex.Gamma (1 - w / 2) *
              ∫ ξ : R2, ((‖ξ‖ : ℂ) ^ (w - 2)) * fourierUnnormSchwartz ψ ξ)) := by ring
    have hR : ((π : ℂ) * Complex.Gamma (w / 2) * ((π : ℂ) * Complex.Gamma (1 - w / 2))) *
        ((2 * π : ℂ) * ((2 : ℂ) ^ (-(1 - w / 2)) / ((π : ℂ) * Complex.Gamma (1 - w / 2)) *
          ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x)) =
        (π : ℂ) * (((2 : ℂ) ^ (-(1 - w / 2)) * (2 : ℂ)) *
          ((π : ℂ) * Complex.Gamma (w / 2) * ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x)) := by
      calc ((π : ℂ) * Complex.Gamma (w / 2) * ((π : ℂ) * Complex.Gamma (1 - w / 2))) *
            ((2 * π : ℂ) * ((2 : ℂ) ^ (-(1 - w / 2)) / ((π : ℂ) * Complex.Gamma (1 - w / 2)) *
              ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x))
          = (((π : ℂ) * Complex.Gamma (1 - w / 2)) *
              ((2 : ℂ) ^ (-(1 - w / 2)) / ((π : ℂ) * Complex.Gamma (1 - w / 2)))) *
              ((2 * π : ℂ) * ((π : ℂ) * Complex.Gamma (w / 2)) *
                ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x) := by ring
        _ = (2 : ℂ) ^ (-(1 - w / 2)) * ((2 * π : ℂ) * ((π : ℂ) * Complex.Gamma (w / 2)) *
              ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x) := by
            rw [mul_div_cancel₀ _ hden2]
        _ = (π : ℂ) * (((2 : ℂ) ^ (-(1 - w / 2)) * (2 : ℂ)) *
              ((π : ℂ) * Complex.Gamma (w / 2) * ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x)) := by ring
    rw [hL, hR, hrel]
    congr 1
    calc (2 : ℂ) ^ (-w / 2) * ((π : ℂ) * Complex.Gamma (w / 2) * (2 : ℂ) ^ w *
          ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x)
        = ((2 : ℂ) ^ (-w / 2) * (2 : ℂ) ^ w) *
            ((π : ℂ) * Complex.Gamma (w / 2) * ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x) := by ring
      _ = ((2 : ℂ) ^ (-(1 - w / 2)) * (2 : ℂ)) *
            ((π : ℂ) * Complex.Gamma (w / 2) * ∫ x : R2, ((‖x‖ : ℂ) ^ (-w)) * ψ x) := by
          rw [hpow2, hpow3]
  have hV_open : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (hV_open.mem_nhds (by simp))] with w hw
    exact hstrip w hw.1 hw.2
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conn (by simp [U]) hfreq ⟨hz0, hz2⟩

/-- Counterexample refuting the misprinted $4\pi$ prefactor in `main.tex` line 897: for the
standard Gaussian $\psi(s) = e^{-\|s\|^2/2}$ at $z = 0$,
$I_0(\widehat{\psi}) = 2\pi \neq 4\pi = 4\pi I_{2-0}(\psi)$. -/
theorem gelfandShilovIz_fourierUnnorm_gaussian_ne_four_pi :
    let ψ : 𝓢(R2, ℂ) := SchwartzMap.gaussian (V := R2) (b := (1 / 2 : ℂ)) (by norm_num)
    gelfandShilovIz 0 (fourierUnnormSchwartz ψ) ≠ (4 * π : ℂ) * gelfandShilovIz (2 - 0) ψ := by
  intro ψ
  have hft0 : fourierUnnormSchwartz ψ 0 = (2 * π : ℂ) := by
    rw [fourierUnnormSchwartz_apply]
    have hcongr : (fun s : R2 ↦ ψ s) =
        fun s : R2 ↦ Complex.exp (-(((1 / 2 : ℝ) * ‖s‖ ^ 2 : ℝ) : ℂ)) := by
      ext s; dsimp only [ψ]; rw [SchwartzMap.gaussian_apply]; congr 1; push_cast; ring
    rw [hcongr, fourierUnnorm_gaussian_R2 (by norm_num)]; norm_num; ring
  have hint : ∫ s : R2, ψ s = (2 * π : ℂ) := by
    rw [← hft0, fourierUnnormSchwartz_apply, fourierUnnorm_apply]; simp
  rw [gelfandShilovIz_zero, hft0, sub_zero, gelfandShilovIz_two, hint]
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  intro hEq
  have h24 : (2 * π : ℂ) = 4 * π := by
    calc (2 * π : ℂ) = (4 * π : ℂ) * ((1 / (2 * π : ℂ)) * (2 * π : ℂ)) := hEq
      _ = 4 * π := by field_simp [hpi_ne]
  exact mul_ne_zero two_ne_zero hpi_ne (by linear_combination -h24)

/-! ### Vertical-line Stirling growth bounds -/

/-- Vertical-line exponential growth bound on the left interpolation boundary
$\mathrm{Re}(z) = -(\alpha_1 + \alpha_2)/m$ (`main.tex` line 947). -/
theorem exists_exp_bound_gamma_left_line {α₁ α₂ m : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hm : 3 * (α₁ + α₂) ≤ m) :
    ∃ B₀ c₀ : ℝ, 0 < B₀ ∧ 0 ≤ c₀ ∧ c₀ < π / (2 + (α₁ + α₂) / m) ∧
      ∀ y : ℝ,
        let z : ℂ := -(((α₁ + α₂) / m : ℝ) : ℂ) + (y : ℂ) * Complex.I
        ‖(2 : ℂ) ^ (z / 2 + 1) / Complex.Gamma (1 - z / 2)‖ ≤ B₀ * Real.exp (c₀ * |y|) := by
  have hm_pos : 0 < m := by linarith
  set a : ℝ := (α₁ + α₂) / m
  have ha_pos : 0 < a := div_pos (add_pos hα₁ hα₂) hm_pos
  have ha_le : a ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hc₀_lt : π / 4 < π / (2 + a) :=
    div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
  obtain ⟨c₁, _, hc₁, _, hst⟩ := Complex.exists_vertical_Gamma_bounds (1 + a / 2)
  let f : ℝ → ℝ := fun y ↦
    let z : ℂ := -((a : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ‖(2 : ℂ) ^ (z / 2 + 1) / Complex.Gamma (1 - z / 2)‖
  have hre : ∀ y : ℝ, (1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2).re = 1 + a / 2 := by
    intro y; simp [Complex.div_ofNat_re]; ring
  have hf_cont : Continuous f := by
    refine Continuous.norm (Continuous.div ?_ ?_ fun y ↦ ?_)
    · have h1 : Continuous fun y : ℝ ↦ (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2 + 1 := by
        fun_prop
      exact h1.const_cpow (Or.inl two_ne_zero)
    · have harg : Continuous fun y : ℝ ↦ 1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2 := by
        fun_prop
      rw [continuous_iff_continuousAt]
      intro y
      have hd : DifferentiableAt ℂ Complex.Gamma
          (1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2) := by
        refine Complex.differentiableAt_Gamma _ fun k hk ↦ ?_
        have h1 := congrArg Complex.re hk
        rw [hre y, Complex.neg_re, Complex.natCast_re] at h1
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      exact ContinuousAt.comp
        (f := fun y : ℝ ↦ 1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2)
        (g := Complex.Gamma) hd.continuousAt harg.continuousAt
    · exact Complex.Gamma_ne_zero_of_re_pos (by rw [hre y]; linarith)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2)
    hf_cont.continuousOn
  set C_tail : ℝ := (2 : ℝ) ^ (-a / 2 + 1) / c₁
  refine ⟨max 1 (max M C_tail), π / 4, by positivity, by positivity, hc₀_lt, fun y ↦ ?_⟩
  dsimp only
  change f y ≤ max 1 (max M C_tail) * Real.exp (π / 4 * |y|)
  rcases le_total |y| 2 with hle2 | hge2
  · have hfy_le : f y ≤ M := by
      have h1 := hM y (abs_le.mp hle2)
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h1
    have hM_le : M ≤ max 1 (max M C_tail) := le_trans (le_max_left _ _) (le_max_right _ _)
    calc f y ≤ max 1 (max M C_tail) := hfy_le.trans hM_le
      _ = max 1 (max M C_tail) * 1 := (mul_one _).symm
      _ ≤ max 1 (max M C_tail) * Real.exp (π / 4 * |y|) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity))
            (le_trans zero_le_one (le_max_left _ _))
  · have hb1 : 1 ≤ |-y / 2| := by
      rw [abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
    have hgam_lo := (hst (-y / 2) hb1).1
    have harg_eq : ((1 + a / 2 : ℝ) : ℂ) + ((-y / 2 : ℝ) : ℂ) * Complex.I =
        1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2 := by push_cast; ring
    rw [harg_eq] at hgam_lo
    have hpow_ge : 1 ≤ |-y / 2| ^ (1 + a / 2 - 1 / 2) := Real.one_le_rpow hb1 (by linarith)
    have hexp_eq : Real.exp (-π * |-y / 2| / 2) = (Real.exp (π / 4 * |y|))⁻¹ := by
      rw [abs_div, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), ← Real.exp_neg]; congr 1; ring
    have hgam_ge : c₁ * (Real.exp (π / 4 * |y|))⁻¹ ≤
        ‖Complex.Gamma (1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2)‖ := by
      calc c₁ * (Real.exp (π / 4 * |y|))⁻¹
          = c₁ * 1 * Real.exp (-π * |-y / 2| / 2) := by rw [hexp_eq]; ring
        _ ≤ c₁ * |-y / 2| ^ (1 + a / 2 - 1 / 2) * Real.exp (-π * |-y / 2| / 2) := by gcongr
        _ ≤ ‖Complex.Gamma (1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2)‖ := hgam_lo
    have hnum_eq : ‖(2 : ℂ) ^ ((-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2 + 1)‖ =
        (2 : ℝ) ^ (-a / 2 + 1) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (two_pos : (0 : ℝ) < 2)]
      congr 1; simp [Complex.div_ofNat_re]
    have hC_le : C_tail ≤ max 1 (max M C_tail) := le_trans (le_max_right _ _) (le_max_right _ _)
    dsimp only [f]
    rw [norm_div, hnum_eq]
    calc (2 : ℝ) ^ (-a / 2 + 1) /
          ‖Complex.Gamma (1 - (-((a : ℝ) : ℂ) + (y : ℂ) * Complex.I) / 2)‖
        ≤ (2 : ℝ) ^ (-a / 2 + 1) / (c₁ * (Real.exp (π / 4 * |y|))⁻¹) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hgam_ge
      _ = C_tail * Real.exp (π / 4 * |y|) := by
          dsimp only [C_tail]; field_simp [hc₁.ne', (Real.exp_pos (π / 4 * |y|)).ne']
      _ ≤ max 1 (max M C_tail) * Real.exp (π / 4 * |y|) :=
          mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le

/-- Vertical-line exponential growth bound on the right interpolation boundary
$\mathrm{Re}(z) = 2$ (`main.tex` line 948). -/
theorem exists_exp_bound_gamma_right_line {α₁ α₂ m : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hm : 3 * (α₁ + α₂) ≤ m) :
    ∃ B₀ c₀ : ℝ, 0 < B₀ ∧ 0 ≤ c₀ ∧ c₀ < π / (2 + (α₁ + α₂) / m) ∧
      ∀ y : ℝ,
        let z : ℂ := 2 + (y : ℂ) * Complex.I
        ‖(2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))‖ ≤ B₀ * Real.exp (c₀ * |y|) := by
  have hm_pos : 0 < m := by linarith
  have ha_pos : 0 < (α₁ + α₂) / m := div_pos (add_pos hα₁ hα₂) hm_pos
  have ha_le : (α₁ + α₂) / m ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hc₀_lt : π / 4 < π / (2 + (α₁ + α₂) / m) :=
    div_lt_div_of_pos_left Real.pi_pos (by linarith) (by linarith)
  refine ⟨1 / (2 * π), π / 4, by positivity, by positivity, hc₀_lt, fun y ↦ ?_⟩
  dsimp only
  have hnum : ‖(2 : ℂ) ^ (-(2 + (y : ℂ) * Complex.I) / 2)‖ = 1 / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (two_pos : (0 : ℝ) < 2)]
    simp [Complex.div_ofNat_re, Real.rpow_neg_one]
  have harg : (2 + (y : ℂ) * Complex.I) / 2 = 1 + ((y / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hinv := Microlocal.inv_norm_Gamma_one_add_mul_I_le (y / 2)
  rw [show π * |y / 2| / 2 = π / 4 * |y| by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring]
    at hinv
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hnum, harg,
    div_eq_mul_inv, mul_inv]
  calc (1 / 2 : ℝ) * (π⁻¹ * ‖Complex.Gamma (1 + ((y / 2 : ℝ) : ℂ) * Complex.I)‖⁻¹)
      = (1 / (2 * π)) * ‖Complex.Gamma (1 + ((y / 2 : ℝ) : ℂ) * Complex.I)‖⁻¹ := by ring
    _ ≤ (1 / (2 * π)) * Real.exp (π / 4 * |y|) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)

end Papers.arxiv_2204_11347

end
