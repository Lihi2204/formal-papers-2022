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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2204_11347.GelfandShilov
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Gaussian Regularization of the Two-Dimensional Gelfand–Shilov Family

This module develops the normalized 2D heat-kernel Gaussian $\widetilde{G}_\varepsilon(u) =
\frac{1}{4\pi\varepsilon} e^{-\|u\|^2/(4\varepsilon)}$ (`gauss2D`), its Schwartz-space
translates (`gauss2DSchwartz`), and the analytic regularized family $I_z(\tau_u
\widetilde{G}_\varepsilon)$ (`gsGauss`), together with:
- vertical-line bounds on $\mathrm{Re}(z) = 2$ and $\mathrm{Re}(z) = -a$
  (`norm_gsGauss_re_two_le`, `exists_norm_two_pi_gsGauss_re_two_add_le`,
  `exists_norm_fourierUnnorm_cexp_neg_mul_gsGauss_le`),
- uniform vertical-strip growth bounds (`exists_norm_gsGauss_strip_bound`),
- spatial continuity (`continuous_gsGauss`), and
- Cauchy-integral derivative bounds in $z$ (`exists_hasDerivAt_gsGauss_bound`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace ENNReal FourierTransform Real SchwartzMap

/-! ### Elementary fractional-power and 2D heat-kernel Gaussian estimates -/

private lemma norm_cexp_neg_ofReal (x : ℝ) : ‖Complex.exp (-(x : ℂ))‖ = Real.exp (-x) := by
  rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]

private lemma rpow_add_le_add_rpow {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha0 : 0 < a) (ha1 : a ≤ 1) : (x + y) ^ a ≤ x ^ a + y ^ a := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, ha0.ne']
  · have hdiv_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ a := fun t ht0 ht1 ↦ by
      rcases eq_or_lt_of_le ht0 with rfl | htpos
      · simp [ha0.ne']
      · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge htpos ht1 ha1
    have h1 := hdiv_le (x / (x + y)) (div_nonneg hx hpos.le) ((div_le_one hpos).mpr (by linarith))
    have h2 := hdiv_le (y / (x + y)) (div_nonneg hy hpos.le) ((div_le_one hpos).mpr (by linarith))
    have hsum : 1 ≤ (x / (x + y)) ^ a + (y / (x + y)) ^ a := by
      calc (1 : ℝ) = x / (x + y) + y / (x + y) := by field_simp [hpos.ne']
        _ ≤ _ := add_le_add h1 h2
    rwa [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hpos a)] at hsum

/-- Normalized 2D heat-kernel Gaussian $\widetilde{G}_\varepsilon(u) =
\frac{1}{4\pi\varepsilon} e^{-\|u\|^2/(4\varepsilon)}$. -/
noncomputable def gauss2D (ε : ℝ) (u : R2) : ℂ :=
  ((1 / (4 * π * ε) : ℝ) : ℂ) * Complex.exp (-((‖u‖ ^ 2 / (4 * ε) : ℝ) : ℂ))

theorem gauss2D_def (ε : ℝ) (u : R2) :
    gauss2D ε u =
      ((1 / (4 * π * ε) : ℝ) : ℂ) * Complex.exp (-((‖u‖ ^ 2 / (4 * ε) : ℝ) : ℂ)) := by
  rw [gauss2D]

theorem continuous_gauss2D (ε : ℝ) : Continuous (gauss2D ε) := by
  rw [show gauss2D ε = fun u : R2 ↦ ((1 / (4 * π * ε) : ℝ) : ℂ) *
      Complex.exp (-((‖u‖ ^ 2 / (4 * ε) : ℝ) : ℂ)) by ext u; rw [gauss2D_def]]
  exact continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.comp ((continuous_norm.pow 2).div_const _)).neg)

theorem norm_gauss2D {ε : ℝ} (hε : 0 < ε) (u : R2) :
    ‖gauss2D ε u‖ = (1 / (4 * π * ε)) * Real.exp (-(‖u‖ ^ 2 / (4 * ε))) := by
  rw [gauss2D_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (4 * π * ε)), norm_cexp_neg_ofReal]

theorem integrable_gauss2D {ε : ℝ} (hε : 0 < ε) : Integrable (gauss2D ε) volume := by
  have hg := ((SchwartzMap.gaussian (V := R2) (b := (((4 * ε)⁻¹ : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity)).integrable (μ := volume)).const_mul
    ((1 / (4 * π * ε) : ℝ) : ℂ)
  refine hg.congr (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [gauss2D_def, SchwartzMap.gaussian_apply]
  congr 2; push_cast; ring

theorem integral_gauss2D {ε : ℝ} (hε : 0 < ε) : ∫ u : R2, gauss2D ε u = 1 := by
  have hft := fourierUnnorm_gaussian_R2 (t := 1 / (4 * ε)) (by positivity) 0
  rw [fourierUnnorm_apply] at hft
  have hcongr : (fun ξ : R2 ↦ Complex.exp (-((⟪ξ, (0 : R2)⟫_ℝ : ℂ) * Complex.I)) *
      Complex.exp (-(((1 / (4 * ε)) * ‖ξ‖ ^ 2 : ℝ) : ℂ))) =
      fun u : R2 ↦ ((4 * π * ε : ℝ) : ℂ) * gauss2D ε u := by
    ext u
    have h1 : ((4 * π * ε : ℝ) : ℂ) * ((1 / (4 * π * ε) : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [Real.pi_ne_zero, hε.ne']
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      one_mul, gauss2D_def]
    rw [← mul_assoc, h1, one_mul]; congr 2; push_cast; ring
  rw [hcongr, integral_const_mul, norm_zero, zero_pow two_ne_zero, zero_div,
    Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at hft
  have h4pe : ((4 * π * ε : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hε.ne')
  apply mul_left_cancel₀ h4pe
  rw [hft, mul_one]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.ofReal_ne_zero.mpr hε.ne']

theorem integral_norm_gauss2D {ε : ℝ} (hε : 0 < ε) : ∫ u : R2, ‖gauss2D ε u‖ = 1 := by
  have hre : Complex.reCLM (∫ u : R2, gauss2D ε u) = 1 := by
    rw [Complex.reCLM_apply, integral_gauss2D hε, Complex.one_re]
  rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM (integrable_gauss2D hε)] at hre
  rw [← hre]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [norm_gauss2D hε u, gauss2D_def, Complex.reCLM_apply, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem fourierUnnorm_gauss2D_sub {ε : ℝ} (hε : 0 < ε) (u s : R2) :
    fourierUnnorm (fun w : R2 ↦ gauss2D ε (w - u)) s =
      Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) := by
  rw [fourierUnnorm_apply, ← integral_add_right_eq_self
    (fun w : R2 ↦ Complex.exp (-((⟪w, s⟫_ℝ : ℂ) * Complex.I)) * gauss2D ε (w - u)) u]
  have hshift : (fun w : R2 ↦ Complex.exp (-((⟪w + u, s⟫_ℝ : ℂ) * Complex.I)) *
      gauss2D ε (w + u - u)) =
      fun w : R2 ↦ Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        ((1 / (4 * π * ε) : ℝ) : ℂ) *
        (Complex.exp (-((⟪w, s⟫_ℝ : ℂ) * Complex.I)) *
          Complex.exp (-(((1 / (4 * ε)) * ‖w‖ ^ 2 : ℝ) : ℂ))) := by
    ext w
    rw [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, add_mul, neg_add,
      Complex.exp_add, real_inner_comm u s, gauss2D_def,
      show ‖w‖ ^ 2 / (4 * ε) = 1 / (4 * ε) * ‖w‖ ^ 2 by ring]
    ring_nf
  rw [hshift, integral_const_mul]
  have hft := fourierUnnorm_gaussian_R2 (t := 1 / (4 * ε)) (by positivity) s
  rw [fourierUnnorm_apply] at hft
  rw [hft, mul_assoc]; congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  push_cast; field_simp [hpi, hεC]

private lemma norm_rpow_gauss2D_smul {ε a : ℝ} (hε : 0 < ε) (v : R2) :
    ‖Real.sqrt ε • v‖ ^ a * ‖gauss2D ε (Real.sqrt ε • v)‖ =
      ε⁻¹ * ε ^ (a / 2) * (‖v‖ ^ a * ‖gauss2D 1 v‖) := by
  have hr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg _),
    norm_gauss2D hε, norm_gauss2D one_pos, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow, Real.sq_sqrt hε.le,
    show Real.sqrt ε ^ a = ε ^ (a / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]; congr 1; ring,
    show ε * ‖v‖ ^ 2 / (4 * ε) = ‖v‖ ^ 2 / (4 * 1) by field_simp [hε.ne']]
  field_simp [hε.ne', Real.pi_ne_zero]

theorem integrable_norm_rpow_gauss2D {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Integrable (fun w : R2 ↦ ‖w‖ ^ a * ‖gauss2D ε w‖) volume := by
  have h1 : Integrable (fun v : R2 ↦ ‖v‖ ^ a * ‖gauss2D 1 v‖) volume := by
    have hg0 := (SchwartzMap.gaussian (V := R2) (b := (4 : ℂ)⁻¹)
      (by norm_num)).integrable_pow_mul volume 1
    have hdom : Integrable (fun v : R2 ↦ (‖v‖ + 1) * ‖gauss2D 1 v‖) volume := by
      have h' : (fun v : R2 ↦ (‖v‖ + 1) * ‖gauss2D 1 v‖) = fun v : R2 ↦
          (1 / (4 * π : ℝ)) * (‖v‖ ^ 1 *
            ‖(SchwartzMap.gaussian (V := R2) (b := (4 : ℂ)⁻¹) (by norm_num)) v‖) +
            ‖gauss2D 1 v‖ := by
        ext v; rw [norm_gauss2D one_pos, SchwartzMap.gaussian_apply]
        simp [Complex.norm_exp, ← Complex.ofReal_pow]; ring_nf
      rw [h']; exact (hg0.const_mul _).add (integrable_gauss2D one_pos).norm
    refine hdom.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr ha0).mul
        (continuous_gauss2D 1).norm).aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    have hv_le : ‖v‖ ^ a ≤ ‖v‖ + 1 := by
      rcases le_total ‖v‖ 1 with hv | hv
      · exact (Real.rpow_le_one (norm_nonneg _) hv ha0).trans (by linarith [norm_nonneg v])
      · exact (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hv ha1 :
          ‖v‖ ^ a ≤ ‖v‖).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hv_le (norm_nonneg _)
  have hr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have heq : (fun w : R2 ↦ ‖w‖ ^ a * ‖gauss2D ε w‖) = fun w : R2 ↦
      (ε⁻¹ * ε ^ (a / 2)) *
        (‖(Real.sqrt ε)⁻¹ • w‖ ^ a * ‖gauss2D 1 ((Real.sqrt ε)⁻¹ • w)‖) := by
    ext w
    conv_lhs => rw [← show Real.sqrt ε • ((Real.sqrt ε)⁻¹ • w) = w by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul], norm_rpow_gauss2D_smul hε]
  rw [heq]
  have hmp : Measure.map ((Real.sqrt ε)⁻¹ • ·) (volume : Measure R2) =
      ENNReal.ofReal ε • (volume : Measure R2) := by
    rw [Measure.map_addHaar_smul volume (inv_pos.mpr hr).ne',
      show Module.finrank ℝ R2 = 2 by simp, inv_pow, Real.sq_sqrt hε.le, inv_inv, abs_of_pos hε]
  have hm : Integrable (fun v : R2 ↦ ‖v‖ ^ a * ‖gauss2D 1 v‖)
      (Measure.map ((Real.sqrt ε)⁻¹ • ·) (volume : Measure R2)) := by
    rw [hmp]
    exact h1.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun w : R2 ↦
      ‖(Real.sqrt ε)⁻¹ • w‖ ^ a * ‖gauss2D 1 ((Real.sqrt ε)⁻¹ • w)‖) volume :=
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_const_smul (Real.sqrt ε)⁻¹).aemeasurable).1 hm
  exact hcomp.const_mul _

theorem integral_norm_rpow_gauss2D {ε a : ℝ} (hε : 0 < ε) :
    ∫ w : R2, ‖w‖ ^ a * ‖gauss2D ε w‖ =
      ε ^ (a / 2) * ∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖ := by
  have hr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  let e : R2 ≃ᵐ R2 :=
    { toFun := fun v ↦ Real.sqrt ε • v
      invFun := fun w ↦ (Real.sqrt ε)⁻¹ • w
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      right_inv := fun w ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      measurable_toFun := measurable_const_smul (Real.sqrt ε)
      measurable_invFun := measurable_const_smul (Real.sqrt ε)⁻¹ }
  have hmp : Measure.map e (volume : Measure R2) = ENNReal.ofReal ε⁻¹ • (volume : Measure R2) := by
    change Measure.map (Real.sqrt ε • ·) (volume : Measure R2) = _
    rw [Measure.map_addHaar_smul volume hr.ne', show Module.finrank ℝ R2 = 2 by simp,
      Real.sq_sqrt hε.le, abs_of_pos (inv_pos.mpr hε)]
  have hmap := e.measurableEmbedding.integral_map (fun w : R2 ↦ ‖w‖ ^ a * ‖gauss2D ε w‖)
    (μ := (volume : Measure R2))
  rw [hmp, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hε).le, smul_eq_mul] at hmap
  have hcomp : ∫ v : R2, ‖e v‖ ^ a * ‖gauss2D ε (e v)‖ =
      (ε⁻¹ * ε ^ (a / 2)) * ∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖ := by
    rw [← integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (norm_rpow_gauss2D_smul hε))
  apply mul_left_cancel₀ (inv_ne_zero hε.ne')
  rw [hmap, hcomp]; ring

/-! ### Schwartz-space Gaussian translates and the analytic family $I_z$ -/

/-- Translated 2D normalized Gaussian as a Schwartz function
$s \mapsto \widetilde{G}_\varepsilon(s - u)$. -/
noncomputable def gauss2DSchwartz {ε : ℝ} (hε : 0 < ε) (u : R2) : 𝓢(R2, ℂ) :=
  ((1 / (4 * π * ε) : ℝ) : ℂ) •
    (SchwartzMap.gaussian (V := R2) (b := (((4 * ε)⁻¹ : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)).compSubConstCLM ℂ u

@[simp]
theorem gauss2DSchwartz_apply {ε : ℝ} (hε : 0 < ε) (u s : R2) :
    gauss2DSchwartz hε u s = gauss2D ε (s - u) := by
  simp only [gauss2DSchwartz, smul_apply, smul_eq_mul,
    SchwartzMap.compSubConstCLM_apply, SchwartzMap.gaussian_apply, gauss2D_def]
  congr 2; push_cast; ring

theorem fourierUnnormSchwartz_gauss2DSchwartz {ε : ℝ} (hε : 0 < ε) (u s : R2) :
    fourierUnnormSchwartz (gauss2DSchwartz hε u) s =
      Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) := by
  rw [fourierUnnormSchwartz_apply]
  simpa [gauss2DSchwartz_apply] using fourierUnnorm_gauss2D_sub hε u s

/-- Analytic family $I_z(\tau_u \widetilde{G}_\varepsilon)$ evaluating $I_z$ on the translated
2D normalized Gaussian. -/
noncomputable def gsGauss {ε : ℝ} (hε : 0 < ε) (z : ℂ) (u : R2) : ℂ :=
  gelfandShilovIz z (gauss2DSchwartz hε u)

theorem gsGauss_def {ε : ℝ} (hε : 0 < ε) (z : ℂ) (u : R2) :
    gsGauss hε z u = gelfandShilovIz z (gauss2DSchwartz hε u) := by
  rw [gsGauss]

@[simp]
theorem gsGauss_zero {ε : ℝ} (hε : 0 < ε) (u : R2) :
    gsGauss hε 0 u = gauss2D ε u := by
  rw [gsGauss_def, gelfandShilovIz_zero, gauss2DSchwartz_apply, zero_sub, gauss2D_def, norm_neg,
    ← gauss2D_def]

theorem gsGauss_two {ε : ℝ} (hε : 0 < ε) (u : R2) :
    gsGauss hε 2 u = 1 / (2 * π : ℂ) := by
  rw [gsGauss_def, gelfandShilovIz_two]
  simp_rw [gauss2DSchwartz_apply]
  rw [integral_sub_right_eq_self (gauss2D ε) u, integral_gauss2D hε, mul_one]

theorem differentiableOn_gsGauss {ε : ℝ} (hε : 0 < ε) (u : R2) :
    DifferentiableOn ℂ (fun z ↦ gsGauss hε z u) {z : ℂ | -1 < z.re} := by
  simpa [gsGauss] using differentiableOn_gelfandShilovIz (gauss2DSchwartz hε u)

theorem gsGauss_eq_integral_of_re_pos {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : 0 < z.re) (u : R2) :
    gsGauss hε z u =
      (2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2)) *
        ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * gauss2D ε (s - u) := by
  rw [gsGauss_def, gelfandShilovIz_eq_integral_of_re_pos hz]
  simp_rw [gauss2DSchwartz_apply]

theorem gsGauss_eq_fourier_integral {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz0 : -1 < z.re)
    (hz2 : z.re < 2) (u : R2) :
    gsGauss hε z u =
      (2 : ℂ) ^ (z / 2) / (((4 * π ^ 2 : ℝ) : ℂ) * Complex.Gamma (1 - z / 2)) *
        ∫ s : R2, ((‖s‖ : ℂ) ^ (-z)) *
          (Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ))) := by
  have hw0 : -1 < (2 - z).re := by rw [Complex.sub_re, Complex.re_ofNat]; linarith
  have hw2 : (2 - z).re < 3 := by rw [Complex.sub_re, Complex.re_ofNat]; linarith
  have hw_pos : 0 < (2 - z).re := by rw [Complex.sub_re, Complex.re_ofNat]; linarith
  have hft := gelfandShilovIz_fourierUnnorm hw0 hw2 (gauss2DSchwartz hε u)
  rw [show 2 - (2 - z) = z by ring, ← gsGauss_def] at hft
  have h2pi : (2 * π : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdiv : gsGauss hε z u =
      (1 / (2 * π : ℂ)) *
        gelfandShilovIz (2 - z) (fourierUnnormSchwartz (gauss2DSchwartz hε u)) := by
    apply mul_left_cancel₀ h2pi; rw [← hft]; field_simp [h2pi]
  rw [hdiv, gelfandShilovIz_eq_integral_of_re_pos hw_pos]
  simp_rw [fourierUnnormSchwartz_gauss2DSchwartz hε u, show (2 - z) - 2 = -z by ring]
  rw [← mul_assoc]; congr 1
  have hpow : (2 : ℂ) ^ (-(2 - z) / 2) = (2 : ℂ) ^ (z / 2) * (2 : ℂ)⁻¹ := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
  rw [show (2 - z) / 2 = 1 - z / 2 by ring, hpow]; push_cast; ring

/-! ### Boundary-line, strip-growth, continuity, and Cauchy derivative bounds -/

theorem norm_gsGauss_re_two_le {ε : ℝ} (hε : 0 < ε) (y : ℝ) (u : R2) :
    let z : ℂ := 2 + (y : ℂ) * Complex.I
    ‖gsGauss hε z u‖ ≤ ‖(2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))‖ := by
  dsimp only
  set z : ℂ := 2 + (y : ℂ) * Complex.I
  rw [gsGauss_eq_integral_of_re_pos hε (by simp [z] : 0 < z.re), norm_mul]
  have hint_norm : ‖∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * gauss2D ε (s - u)‖ ≤ 1 := by
    calc ‖∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * gauss2D ε (s - u)‖
        ≤ ∫ s : R2, ‖((‖s‖ : ℂ) ^ (z - 2)) * gauss2D ε (s - u)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s : R2, ‖gauss2D ε (s - u)‖ := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            norm_nonneg _) ((integrable_gauss2D hε).norm.comp_sub_right u)
            (Filter.Eventually.of_forall fun s ↦ ?_)
          dsimp only
          by_cases hs : s = 0
          · subst hs; simp only [norm_zero, Complex.ofReal_zero]
            by_cases hz2 : z - 2 = 0
            · simp [hz2]
            · simp [Complex.zero_cpow hz2]
          · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hs)]; simp [z]
      _ = 1 := by
          rw [integral_sub_right_eq_self (fun w ↦ ‖gauss2D ε w‖) u, integral_norm_gauss2D hε]
  exact (mul_le_mul_of_nonneg_left hint_norm (norm_nonneg _)).trans_eq (mul_one _)

theorem exists_norm_two_pi_gsGauss_re_two_add_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ {ε : ℝ} (hε : 0 < ε) (y : ℝ) (u : R2),
      let z : ℂ := -((a : ℝ) : ℂ) + (y : ℂ) * Complex.I
      ‖(2 * π : ℂ) * gsGauss hε (2 - z) u‖ ≤
        ‖(2 : ℂ) ^ (z / 2 + 1) / Complex.Gamma (1 - z / 2)‖ * (‖u‖ ^ a + Ca * ε ^ (a / 2)) := by
  refine ⟨∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖,
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _),
    fun {ε} hε y u ↦ ?_⟩
  dsimp only
  set z : ℂ := -((a : ℝ) : ℂ) + (y : ℂ) * Complex.I
  rw [gsGauss_eq_integral_of_re_pos hε (by simp [z]; linarith : 0 < (2 - z).re), ← mul_assoc,
    norm_mul]
  have hpre : ‖(2 * π : ℂ) * ((2 : ℂ) ^ (-(2 - z) / 2) / ((π : ℂ) * Complex.Gamma ((2 - z) / 2)))‖
      ≤ ‖(2 : ℂ) ^ (z / 2 + 1) / Complex.Gamma (1 - z / 2)‖ := by
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpow : (2 : ℂ) ^ (-(2 - z) / 2) = (2 : ℂ) ^ (z / 2 + 1) * (2 : ℂ) ^ (-2 : ℂ) := by
      rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    have heq : (2 * π : ℂ) * ((2 : ℂ) ^ (-(2 - z) / 2) / ((π : ℂ) * Complex.Gamma ((2 - z) / 2))) =
        (1 / 2 : ℂ) * ((2 : ℂ) ^ (z / 2 + 1) / Complex.Gamma (1 - z / 2)) := by
      rw [show (2 - z) / 2 = 1 - z / 2 by ring, hpow,
        show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
      norm_num; field_simp [hpi]; ring
    rw [heq, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    nlinarith [norm_nonneg ((2 : ℂ) ^ (z / 2 + 1) / Complex.Gamma (1 - z / 2))]
  have hint_g : Integrable (fun w : R2 ↦ ‖gauss2D ε w‖) volume := (integrable_gauss2D hε).norm
  have hint_w : Integrable (fun w : R2 ↦ ‖w‖ ^ a * ‖gauss2D ε w‖) volume :=
    integrable_norm_rpow_gauss2D hε ha0.le ha1
  have hint_le : ‖∫ s : R2, ((‖s‖ : ℂ) ^ ((2 - z) - 2)) * gauss2D ε (s - u)‖ ≤
      ‖u‖ ^ a + (∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖) * ε ^ (a / 2) := by
    calc ‖∫ s : R2, ((‖s‖ : ℂ) ^ ((2 - z) - 2)) * gauss2D ε (s - u)‖
        ≤ ∫ s : R2, ‖((‖s‖ : ℂ) ^ ((2 - z) - 2)) * gauss2D ε (s - u)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ w : R2, ‖((‖w + u‖ : ℂ) ^ (-z)) * gauss2D ε w‖ := by
          rw [← integral_add_right_eq_self
            (fun s : R2 ↦ ‖((‖s‖ : ℂ) ^ ((2 - z) - 2)) * gauss2D ε (s - u)‖) u]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          simp only [add_sub_cancel_right, show (2 - z) - 2 = -z by ring]
      _ ≤ ∫ w : R2, (‖u‖ ^ a + ‖w‖ ^ a) * ‖gauss2D ε w‖ := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            norm_nonneg _)
            (((hint_g.const_mul (‖u‖ ^ a)).add hint_w).congr
              (Filter.Eventually.of_forall fun w ↦ by dsimp only [Pi.add_apply]; ring))
            (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hwu : w + u = 0
          · have hnz : -z ≠ 0 := fun h0 ↦ by
              have hr := congrArg Complex.re h0
              simp [z] at hr
              linarith
            rw [hwu, norm_zero, Complex.ofReal_zero, Complex.zero_cpow hnz, norm_zero]
            positivity
          · rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hwu), show (-z).re = a by
              simp [z]]
            exact (Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le w u).trans_eq (add_comm _ _))
              ha0.le).trans (rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) ha0 ha1)
      _ = ‖u‖ ^ a * (∫ w : R2, ‖gauss2D ε w‖) + ∫ w : R2, ‖w‖ ^ a * ‖gauss2D ε w‖ := by
          simp_rw [add_mul]
          rw [MeasureTheory.integral_add (hint_g.const_mul _) hint_w,
            MeasureTheory.integral_const_mul]
      _ = ‖u‖ ^ a + (∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖) * ε ^ (a / 2) := by
          rw [integral_norm_gauss2D hε, mul_one, integral_norm_rpow_gauss2D hε]; ring
  exact mul_le_mul hpre hint_le (norm_nonneg _) (norm_nonneg _)

private lemma integrable_norm_rpow_mul_cexp_neg_sq {ε p : ℝ} (hε : 0 < ε) (hp : -2 < p) :
    Integrable (fun s : R2 ↦ ‖s‖ ^ p * Real.exp (-(ε * ‖s‖ ^ 2))) volume := by
  have hmeas : AEStronglyMeasurable
      (fun s : R2 ↦ ‖s‖ ^ p * Real.exp (-(ε * ‖s‖ ^ 2))) volume := by
    have hae : ∀ᵐ s : R2, s ∈ ({0} : Set R2)ᶜ :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : R2))
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    have hcont : ContinuousOn (fun s : R2 ↦ ‖s‖ ^ p * Real.exp (-(ε * ‖s‖ ^ 2)))
        ({0} : Set R2)ᶜ := by
      refine ContinuousOn.mul
        ((continuous_norm (E := R2)).continuousOn.rpow_const fun _ hs ↦
          Or.inl (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hs))) ?_
      exact (Real.continuous_exp.comp
        ((continuous_const.mul ((continuous_norm (E := R2)).pow 2)).neg)).continuousOn
    exact hcont.aestronglyMeasurable (measurableSet_singleton (0 : R2)).compl
  have hb : IntegrableOn (fun s : R2 ↦ ‖s‖ ^ p * Real.exp (-(ε * ‖s‖ ^ 2)))
      (Metric.ball (0 : R2) 1) volume := by
    refine (TauCeti.integrableOn_norm_rpow_ball (by
      simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; linarith)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with s _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _))))
  let N : ℕ := Nat.ceil (max 0 p)
  have hc : IntegrableOn (fun s : R2 ↦ ‖s‖ ^ p * Real.exp (-(ε * ‖s‖ ^ 2)))
      (Metric.ball (0 : R2) 1)ᶜ volume := by
    let g := SchwartzMap.gaussian (V := R2) (b := (ε : ℂ)) (by simpa using hε)
    have hg : Integrable (fun s : R2 ↦ ‖s‖ ^ N * ‖g s‖) volume := g.integrable_pow_mul volume N
    refine hg.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with s hs
    have hge : 1 ≤ ‖s‖ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hpow : ‖s‖ ^ p ≤ ‖s‖ ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hge ((le_max_right 0 p).trans (Nat.le_ceil _))
    have hgn : ‖g s‖ = Real.exp (-(ε * ‖s‖ ^ 2)) := by
      simp [g, SchwartzMap.gaussian_apply, Complex.norm_exp, ← Complex.ofReal_pow]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le),
      hgn]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  simpa using hb.union hc

theorem exists_norm_fourierUnnorm_cexp_neg_mul_gsGauss_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ {ε : ℝ} (hε : 0 < ε) (y : ℝ) (ξ'' : R2),
      let z : ℂ := -((a : ℝ) : ℂ) + (y : ℂ) * Complex.I
      ‖fourierUnnorm (fun u : R2 ↦
          Complex.exp (-((ε * ‖u‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε z u) ξ''‖ ≤
        ‖(2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)‖ * (‖ξ''‖ ^ a + Ca * ε ^ (a / 2)) := by
  refine ⟨∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖,
    integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _),
    fun {ε} hε y ξ'' ↦ ?_⟩
  dsimp only
  set z : ℂ := -((a : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hnz : -z ≠ 0 := fun h0 ↦ by
    have hr := congrArg Complex.re h0
    simp [z] at hr
    linarith
  let pref : ℂ := (2 : ℂ) ^ (z / 2) / (((4 * π ^ 2 : ℝ) : ℂ) * Complex.Gamma (1 - z / 2))
  let H : R2 × R2 → ℂ := fun p ↦
    Complex.exp (-((⟪p.1, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I) * Complex.exp (-((ε * ‖p.1‖ ^ 2 : ℝ) : ℂ)) *
      (((‖p.2‖ : ℂ) ^ (-z)) *
        (Complex.exp (-((⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((ε * ‖p.2‖ ^ 2 : ℝ) : ℂ))))
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) := by
    have hae : ∀ᵐ p : R2 × R2 ∂(volume.prod volume), p ∈ (univ ×ˢ ({0} : Set R2)ᶜ) := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (compl_mem_ae_iff.mpr (measure_singleton (0 : R2)))] with p hp
      exact ⟨mem_univ _, hp⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    have hcont : ContinuousOn H (univ ×ˢ ({0} : Set R2)ᶜ) := by
      have h1 : ContinuousOn (fun p : R2 × R2 ↦ (‖p.2‖ : ℂ) ^ (-z))
          (univ ×ˢ ({0} : Set R2)ᶜ) :=
        (Complex.continuous_ofReal.comp
          (continuous_norm.comp continuous_snd)).continuousOn.cpow_const
          fun _ hp ↦ Or.inl (by simpa using norm_pos_iff.mpr (mem_compl_singleton_iff.mp hp.2))
      have hc : Continuous (fun p : R2 × R2 ↦
          Complex.exp (-((⟪p.1, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((ε * ‖p.1‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
      have hc2 : Continuous (fun p : R2 × R2 ↦
          Complex.exp (-((⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((ε * ‖p.2‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
      exact (hc.continuousOn.mul (h1.mul hc2.continuousOn))
    exact hcont.aestronglyMeasurable
      (MeasurableSet.univ.prod (measurableSet_singleton (0 : R2)).compl)
  have hH_int : Integrable H (volume.prod volume) := by
    let g_u : 𝓢(R2, ℂ) := SchwartzMap.gaussian (V := R2) (b := (ε : ℂ)) (by simpa using hε)
    have hdom : Integrable (fun p : R2 × R2 ↦
        ‖g_u p.1‖ * (‖p.2‖ ^ a * Real.exp (-(ε * ‖p.2‖ ^ 2)))) (volume.prod volume) :=
      (g_u.integrable (μ := volume)).norm.mul_prod
        (integrable_norm_rpow_mul_cexp_neg_sq hε (by linarith))
    refine hdom.mono' hH_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [H, g_u]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      show ‖Complex.exp (-((⟪p.1, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 by
        rw [Complex.norm_exp]; simp,
      show ‖Complex.exp (-((⟪p.2, p.1⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 by
        rw [Complex.norm_exp]; simp,
      one_mul, one_mul, norm_cexp_neg_ofReal, norm_cexp_neg_ofReal, SchwartzMap.gaussian_apply,
      Complex.norm_exp,
      show (-(ε : ℂ) * (‖p.1‖ : ℂ) ^ 2).re = -(ε * ‖p.1‖ ^ 2) by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring]
    by_cases hp2 : p.2 = 0
    · simp [hp2, Complex.zero_cpow hnz, Real.zero_rpow ha0.ne']
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hp2), show (-z).re = a by simp [z]]
  have hft_eq : fourierUnnorm (fun u : R2 ↦
      Complex.exp (-((ε * ‖u‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε z u) ξ'' =
      ((2 : ℂ) ^ (z / 2) / Complex.Gamma (1 - z / 2)) *
        ∫ s : R2, ((‖s‖ : ℂ) ^ (-z)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
          gauss2D ε (ξ'' + s) := by
    rw [fourierUnnorm_apply]
    have hcongr : (fun u : R2 ↦ Complex.exp (-((⟪u, ξ''⟫_ℝ : ℂ) * Complex.I)) *
        (Complex.exp (-((ε * ‖u‖ ^ 2 : ℝ) : ℂ)) * gsGauss hε z u)) =
        fun u : R2 ↦ pref * ∫ s : R2, H (u, s) := by
      ext u
      rw [gsGauss_eq_fourier_integral hε (by simp [z]; linarith) (by simp [z]; linarith)]
      change Complex.exp (-((⟪u, ξ''⟫_ℝ : ℂ) * Complex.I)) *
          (Complex.exp (-((ε * ‖u‖ ^ 2 : ℝ) : ℂ)) * (pref * ∫ s : R2, _)) =
        pref * ∫ s : R2, H (u, s)
      rw [mul_left_comm (Complex.exp (-((ε * ‖u‖ ^ 2 : ℝ) : ℂ))) pref,
        mul_left_comm (Complex.exp (-((⟪u, ξ''⟫_ℝ : ℂ) * Complex.I))) pref]
      congr 1
      rw [← integral_const_mul, ← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only [H]
      simp_rw [neg_mul]
      ring
    rw [hcongr]
    simp_rw [integral_const_mul]
    rw [MeasureTheory.integral_integral_swap hH_int]
    have hinner : ∫ s : R2, ∫ u : R2, H (u, s) =
        ((4 * π ^ 2 : ℝ) : ℂ) * ∫ s : R2, ((‖s‖ : ℂ) ^ (-z)) *
          Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) * gauss2D ε (ξ'' + s) := by
      rw [← integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      have hsplit_u : (fun u : R2 ↦ H (u, s)) = fun u : R2 ↦
          ((‖s‖ : ℂ) ^ (-z) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ))) *
            (Complex.exp (-((⟪u, ξ'' + s⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((ε * ‖u‖ ^ 2 : ℝ) : ℂ))) := by
        ext u
        have hexp_u : Complex.exp (-((⟪u, ξ'' + s⟫_ℝ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (-((⟪u, ξ''⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          rw [inner_add_right, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add,
            real_inner_comm s u]
        dsimp only [H]
        rw [hexp_u]
        ring
      dsimp only
      rw [hsplit_u, integral_const_mul]
      have hft_g := fourierUnnorm_gaussian_R2 hε (ξ'' + s)
      rw [fourierUnnorm_apply] at hft_g
      have hft_g' : (∫ u : R2, Complex.exp (-((⟪u, ξ'' + s⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((ε * ‖u‖ ^ 2 : ℝ) : ℂ))) =
          ((π : ℂ) / (ε : ℂ)) * Complex.exp (-((‖ξ'' + s‖ ^ 2 / (4 * ε) : ℝ) : ℂ)) := by
        rw [← hft_g]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [neg_mul]
      rw [hft_g', gauss2D_def]
      have h4pi : ((4 * π ^ 2 : ℝ) : ℂ) * ((1 / (4 * π * ε) : ℝ) : ℂ) = (π : ℂ) / (ε : ℂ) := by
        push_cast; field_simp [Real.pi_ne_zero, hε.ne']
      rw [← h4pi]
      ring
    rw [hinner, ← mul_assoc]
    congr 1
    dsimp only [pref]
    have h4pi_ne : ((4 * π ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
    field_simp [h4pi_ne]
  rw [hft_eq, norm_mul]
  have hint_g : Integrable (fun v : R2 ↦ ‖gauss2D ε v‖) volume := (integrable_gauss2D hε).norm
  have hint_w : Integrable (fun v : R2 ↦ ‖v‖ ^ a * ‖gauss2D ε v‖) volume :=
    integrable_norm_rpow_gauss2D hε ha0.le ha1.le
  have hint_le : ‖∫ s : R2, ((‖s‖ : ℂ) ^ (-z)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
      gauss2D ε (ξ'' + s)‖ ≤
      ‖ξ''‖ ^ a + (∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖) * ε ^ (a / 2) := by
    calc ‖∫ s : R2, ((‖s‖ : ℂ) ^ (-z)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
          gauss2D ε (ξ'' + s)‖
        ≤ ∫ s : R2, ‖((‖s‖ : ℂ) ^ (-z)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
            gauss2D ε (ξ'' + s)‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ v : R2, ‖((‖v - ξ''‖ : ℂ) ^ (-z)) * Complex.exp (-((ε * ‖v - ξ''‖ ^ 2 : ℝ) : ℂ)) *
            gauss2D ε v‖ := by
          rw [← integral_add_right_eq_self (fun s : R2 ↦
            ‖((‖s‖ : ℂ) ^ (-z)) * Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)) *
              gauss2D ε (ξ'' + s)‖) (-ξ'')]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
          simp only [← sub_eq_add_neg, add_sub_cancel]
      _ ≤ ∫ v : R2, (‖ξ''‖ ^ a + ‖v‖ ^ a) * ‖gauss2D ε v‖ := by
          refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            norm_nonneg _)
            (((hint_g.const_mul (‖ξ''‖ ^ a)).add hint_w).congr
              (Filter.Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring))
            (Filter.Eventually.of_forall fun v ↦ ?_)
          dsimp only
          rw [norm_mul, norm_mul, norm_cexp_neg_ofReal]
          have hexp1 : Real.exp (-(ε * ‖v - ξ''‖ ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
          have hpow : ‖(‖v - ξ''‖ : ℂ) ^ (-z)‖ ≤ ‖ξ''‖ ^ a + ‖v‖ ^ a := by
            by_cases hvx : v - ξ'' = 0
            · rw [hvx, norm_zero, Complex.ofReal_zero, Complex.zero_cpow hnz, norm_zero]
              positivity
            · rw [Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hvx),
                show (-z).re = a by simp [z]]
              exact (Real.rpow_le_rpow (norm_nonneg _)
                ((norm_sub_le v ξ'').trans_eq (add_comm _ _)) ha0.le).trans
                (rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) ha0 ha1.le)
          calc ‖(‖v - ξ''‖ : ℂ) ^ (-z)‖ * Real.exp (-(ε * ‖v - ξ''‖ ^ 2)) * ‖gauss2D ε v‖
              ≤ (‖ξ''‖ ^ a + ‖v‖ ^ a) * 1 * ‖gauss2D ε v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hpow hexp1 (Real.exp_pos _).le (by positivity))
                  (norm_nonneg _)
            _ = (‖ξ''‖ ^ a + ‖v‖ ^ a) * ‖gauss2D ε v‖ := by ring
      _ = ‖ξ''‖ ^ a + (∫ v : R2, ‖v‖ ^ a * ‖gauss2D 1 v‖) * ε ^ (a / 2) := by
          simp_rw [add_mul]
          rw [MeasureTheory.integral_add (hint_g.const_mul _) hint_w,
            MeasureTheory.integral_const_mul, integral_norm_gauss2D hε, mul_one,
            integral_norm_rpow_gauss2D hε]
          ring
  exact mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)

private lemma exists_inv_Gamma_strip_bound {a₀ a₁ : ℝ} (_ha : a₀ ≤ a₁) :
    ∃ B c : ℝ, 0 < B ∧ 0 ≤ c ∧
      ∀ w : ℂ, a₀ ≤ w.re → w.re ≤ a₁ → ‖(Complex.Gamma w)⁻¹‖ ≤ B * Real.exp (c * |w.im|) := by
  obtain ⟨c₁, _, hc₁, _, hst⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  let K : Set ℂ := Complex.equivRealProdCLM.symm '' (Icc a₀ a₁ ×ˢ Icc (-1 : ℝ) 1)
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  let N : ℕ := Nat.ceil (max 0 (1 / 2 - a₀))
  refine ⟨max 1 (max M₀ c₁⁻¹), (N : ℝ) + π / 2, by positivity, by positivity, fun w hw0 hw1 ↦ ?_⟩
  rcases le_total |w.im| 1 with him | him
  · have hwK : w ∈ K := ⟨(w.re, w.im), ⟨⟨hw0, hw1⟩, abs_le.mp him⟩, Complex.ext rfl rfl⟩
    have hM : ‖(Complex.Gamma w)⁻¹‖ ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ w hwK
    exact hM.trans ((le_max_left _ _).trans (le_max_right _ _) |>.trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
  · have hgam := (hst w.re ⟨hw0, hw1⟩ w.im him).1
    rw [show (w.re : ℂ) + (w.im : ℂ) * Complex.I = w by apply Complex.ext <;> simp] at hgam
    have hN : (1 / 2 : ℝ) - w.re ≤ N :=
      (by linarith [le_max_right (0 : ℝ) (1 / 2 - a₀)] : 1 / 2 - w.re ≤ max 0 (1 / 2 - a₀)).trans
        (Nat.le_ceil _)
    have hpow : Real.exp (-((N : ℝ) * |w.im|)) ≤ |w.im| ^ (w.re - 1 / 2) := by
      have h1 : |w.im| ^ (-(N : ℝ)) ≤ |w.im| ^ (w.re - 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le him (by linarith)
      have h2 : |w.im| ≤ Real.exp |w.im| := by linarith [Real.add_one_le_exp |w.im|]
      have h3 : |w.im| ^ (N : ℝ) ≤ Real.exp ((N : ℝ) * |w.im|) := by
        rw [mul_comm, Real.exp_mul]
        exact Real.rpow_le_rpow (abs_nonneg _) h2 (Nat.cast_nonneg N)
      rw [Real.rpow_neg (abs_nonneg _)] at h1
      rw [Real.exp_neg]
      exact (inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) h3).trans h1
    have hgam_ge : c₁ * Real.exp (-(((N : ℝ) + π / 2) * |w.im|)) ≤ ‖Complex.Gamma w‖ := by
      have hexp : Real.exp (-((N : ℝ) * |w.im|)) * Real.exp (-π * |w.im| / 2) =
          Real.exp (-(((N : ℝ) + π / 2) * |w.im|)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc c₁ * Real.exp (-(((N : ℝ) + π / 2) * |w.im|))
          = c₁ * Real.exp (-((N : ℝ) * |w.im|)) * Real.exp (-π * |w.im| / 2) := by
            rw [← hexp]; ring
        _ ≤ c₁ * |w.im| ^ (w.re - 1 / 2) * Real.exp (-π * |w.im| / 2) := by gcongr
        _ ≤ ‖Complex.Gamma w‖ := hgam
    rw [norm_inv]
    calc ‖Complex.Gamma w‖⁻¹ ≤ (c₁ * Real.exp (-(((N : ℝ) + π / 2) * |w.im|)))⁻¹ :=
          inv_anti₀ (by positivity) hgam_ge
      _ = c₁⁻¹ * Real.exp (((N : ℝ) + π / 2) * |w.im|) := by
          rw [mul_inv, ← Real.exp_neg, neg_neg]
      _ ≤ max 1 (max M₀ c₁⁻¹) * Real.exp (((N : ℝ) + π / 2) * |w.im|) := by
          gcongr; exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem exists_norm_gsGauss_strip_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧
      ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 → ∀ u : R2,
        ‖gsGauss hε z u‖ ≤ C * (1 + ‖u‖) * Real.exp (a * |z.im|) := by
  obtain ⟨Bg, cg, hBg, hcg, hgam_bd⟩ :=
    exists_inv_Gamma_strip_bound (a₀ := 1 / 4) (a₁ := 3 / 2) (by norm_num)
  have hb1 : Integrable (fun s : R2 ↦
      (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s +
        ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2))) volume := by
    have h1 : Integrable (fun s : R2 ↦
        (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (TauCeti.integrableOn_norm_rpow_ball (by
          simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; norm_num))
    exact h1.add (integrable_norm_rpow_mul_cexp_neg_sq hε (by norm_num))
  let I_f : ℝ := ∫ s : R2,
    (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s +
      ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2))
  have hIf_nn : 0 ≤ I_f := integral_nonneg fun s ↦ add_nonneg
    (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) s)
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
  let C₁ : ℝ := ((2 : ℝ) ^ (3 / 4 : ℝ) / (4 * π ^ 2)) * Bg * I_f
  have hI₁_int : Integrable (fun v : R2 ↦ ‖v‖ ^ (1 : ℝ) * ‖gauss2D ε v‖) volume :=
    integrable_norm_rpow_gauss2D hε zero_le_one le_rfl
  let I₁ : ℝ := ∫ v : R2, ‖v‖ ^ (1 : ℝ) * ‖gauss2D ε v‖
  let I_b : ℝ := ∫ s : R2, (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s
  let K₂ : ℝ := (1 / (4 * π * ε)) * I_b + 1 + I₁
  let C₂ : ℝ := ((2 : ℝ) ^ (-1 / 4 : ℝ) / π) * Bg * max 1 K₂
  refine ⟨max C₁ C₂, cg / 2, by positivity, by positivity, fun z hzlo hzhi u ↦ ?_⟩
  rcases le_or_gt z.re (3 / 2) with hz32 | hz32
  · rw [gsGauss_eq_fourier_integral hε (by linarith) (by linarith), norm_mul]
    have hre_sub : (1 - z / (2 : ℂ)).re = 1 - z.re / 2 := by simp
    have him_sub : (1 - z / (2 : ℂ)).im = -(z.im / 2) := by simp
    have hgam := hgam_bd (1 - z / 2) (by rw [hre_sub]; linarith) (by rw [hre_sub]; linarith)
    rw [him_sub, abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hgam
    have hnum : ‖(2 : ℂ) ^ (z / 2)‖ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have hre2 : (z / (2 : ℂ)).re = z.re / 2 := by simp
      conv_lhs => arg 1; arg 1; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (two_pos : (0 : ℝ) < 2), hre2]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hpref : ‖(2 : ℂ) ^ (z / 2) / (((4 * π ^ 2 : ℝ) : ℂ) * Complex.Gamma (1 - z / 2))‖ ≤
        ((2 : ℝ) ^ (3 / 4 : ℝ) / (4 * π ^ 2)) * Bg * Real.exp (cg / 2 * |z.im|) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_eq_mul_inv, mul_inv, ← mul_assoc, ← norm_inv]
      have h1 : ‖(2 : ℂ) ^ (z / 2)‖ * (4 * π ^ 2)⁻¹ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) / (4 * π ^ 2) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
      calc _ ≤ ((2 : ℝ) ^ (3 / 4 : ℝ) / (4 * π ^ 2)) * (Bg * Real.exp (cg * (|z.im| / 2))) :=
            mul_le_mul h1 hgam (norm_nonneg _) (by positivity)
        _ = _ := by rw [show cg * (|z.im| / 2) = cg / 2 * |z.im| by ring]; ring
    have hint_le : ‖∫ s : R2, ((‖s‖ : ℂ) ^ (-z)) *
        (Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ)))‖ ≤ I_f := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans
        (MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hb1 ?_)
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with s hs
      have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0, Complex.neg_re,
        norm_cexp_neg_ofReal, show ‖Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 by
          rw [Complex.norm_exp]; simp, one_mul]
      by_cases hball : ‖s‖ < 1
      · have hsm : s ∈ Metric.ball (0 : R2) 1 := by simpa [Metric.mem_ball, dist_zero_right]
        have hpow : ‖s‖ ^ (-z.re) ≤ ‖s‖ ^ (-3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hs0 hball.le (by linarith)
        have hexp : Real.exp (-(ε * ‖s‖ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
        have hpos_tail : 0 ≤ ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2)) :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
        calc ‖s‖ ^ (-z.re) * Real.exp (-(ε * ‖s‖ ^ 2)) ≤ ‖s‖ ^ (-3 / 2 : ℝ) * 1 :=
              mul_le_mul hpow hexp (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s +
                ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2)) := by
              rw [mul_one, Set.indicator_of_mem hsm]; linarith
      · have hge : 1 ≤ ‖s‖ := not_lt.mp hball
        have hpow : ‖s‖ ^ (-z.re) ≤ ‖s‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge (by linarith)
        have h0 : 0 ≤ (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s :=
          Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) s
        calc ‖s‖ ^ (-z.re) * Real.exp (-(ε * ‖s‖ ^ 2))
            ≤ ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
          _ ≤ (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s +
                ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2)) := by linarith
    calc _ ≤ ((2 : ℝ) ^ (3 / 4 : ℝ) / (4 * π ^ 2)) * Bg * Real.exp (cg / 2 * |z.im|) * I_f :=
          mul_le_mul hpref hint_le (norm_nonneg _) (by positivity)
      _ = C₁ * 1 * Real.exp (cg / 2 * |z.im|) := by dsimp only [C₁]; ring
      _ ≤ max C₁ C₂ * (1 + ‖u‖) * Real.exp (cg / 2 * |z.im|) := by
          gcongr
          · exact le_max_left _ _
          · linarith [norm_nonneg u]
  · rw [gsGauss_eq_integral_of_re_pos hε (by linarith), norm_mul]
    have hre_div : (z / (2 : ℂ)).re = z.re / 2 := by simp
    have him_div : (z / (2 : ℂ)).im = z.im / 2 := by simp
    have hgam := hgam_bd (z / 2) (by rw [hre_div]; linarith) (by rw [hre_div]; linarith)
    rw [him_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hgam
    have hnum : ‖(2 : ℂ) ^ (-z / 2)‖ ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) := by
      have hre2 : (-z / (2 : ℂ)).re = -(z.re / 2) := by simp; ring
      conv_lhs => arg 1; arg 1; rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (two_pos : (0 : ℝ) < 2), hre2]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hpref : ‖(2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2))‖ ≤
        ((2 : ℝ) ^ (-1 / 4 : ℝ) / π) * Bg * Real.exp (cg / 2 * |z.im|) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        div_eq_mul_inv, mul_inv, ← mul_assoc, ← norm_inv]
      have h1 : ‖(2 : ℂ) ^ (-z / 2)‖ * π⁻¹ ≤ (2 : ℝ) ^ (-1 / 4 : ℝ) / π := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
      calc _ ≤ ((2 : ℝ) ^ (-1 / 4 : ℝ) / π) * (Bg * Real.exp (cg * (|z.im| / 2))) :=
            mul_le_mul h1 hgam (norm_nonneg _) (by positivity)
        _ = _ := by rw [show cg * (|z.im| / 2) = cg / 2 * |z.im| by ring]; ring
    have hint_g : Integrable (fun v : R2 ↦ ‖gauss2D ε v‖) volume := (integrable_gauss2D hε).norm
    have hball_int : Integrable (fun s : R2 ↦
        (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (TauCeti.integrableOn_norm_rpow_ball (by
          simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; norm_num))
    let dom : R2 → ℝ := fun s ↦
      (1 / (4 * π * ε)) * (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s +
        (‖u‖ * ‖gauss2D ε (s - u)‖ + ‖s - u‖ ^ (1 : ℝ) * ‖gauss2D ε (s - u)‖)
    have hdom_int : Integrable dom volume :=
      (hball_int.const_mul _).add ((hint_g.const_mul ‖u‖).comp_sub_right u |>.add
        (hI₁_int.comp_sub_right u))
    have hint_le : ‖∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * gauss2D ε (s - u)‖ ≤
        max 1 K₂ * (1 + ‖u‖) := by
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans
        ((MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          hdom_int ?_).trans ?_)
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with s hs
        have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0, Complex.sub_re, Complex.re_ofNat]
        by_cases hball : ‖s‖ < 1
        · have hsm : s ∈ Metric.ball (0 : R2) 1 := by simpa [Metric.mem_ball, dist_zero_right]
          have hpow : ‖s‖ ^ (z.re - 2) ≤ ‖s‖ ^ (-3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hs0 hball.le (by linarith)
          have hg_le : ‖gauss2D ε (s - u)‖ ≤ 1 / (4 * π * ε) := by
            rw [norm_gauss2D hε]
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))))
          have hmul : ‖s‖ ^ (z.re - 2) * ‖gauss2D ε (s - u)‖ ≤
              (1 / (4 * π * ε)) * ‖s‖ ^ (-3 / 2 : ℝ) := by
            rw [mul_comm (1 / (4 * π * ε))]
            exact mul_le_mul hpow hg_le (norm_nonneg _) (by positivity)
          have hpos_tail : 0 ≤ ‖u‖ * ‖gauss2D ε (s - u)‖ +
              ‖s - u‖ ^ (1 : ℝ) * ‖gauss2D ε (s - u)‖ :=
            add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))
          dsimp only [dom]; rw [Set.indicator_of_mem hsm]
          linarith
        · have hge : 1 ≤ ‖s‖ := not_lt.mp hball
          have hpow : ‖s‖ ^ (z.re - 2) ≤ ‖s‖ := by
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le hge (by linarith : z.re - 2 ≤ 1)
          have htri : ‖s‖ ≤ ‖u‖ + ‖s - u‖ := by
            simpa [sub_add_cancel] using norm_add_le u (s - u)
          have hmul : ‖s‖ ^ (z.re - 2) * ‖gauss2D ε (s - u)‖ ≤
              ‖u‖ * ‖gauss2D ε (s - u)‖ + ‖s - u‖ ^ (1 : ℝ) * ‖gauss2D ε (s - u)‖ := by
            rw [Real.rpow_one, ← add_mul]
            exact mul_le_mul (hpow.trans htri) le_rfl (norm_nonneg _) (by positivity)
          dsimp only [dom]
          have hnn0 : 0 ≤ (1 / (4 * π * ε)) *
              (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-3 / 2 : ℝ)) s :=
            mul_nonneg (by positivity)
              (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) s)
          linarith
      · have hdom_le : ∫ s : R2, dom s ≤ K₂ + ‖u‖ := by
          have h1 : ∫ s : R2, (‖u‖ * ‖gauss2D ε (s - u)‖ +
              ‖s - u‖ ^ (1 : ℝ) * ‖gauss2D ε (s - u)‖) = ‖u‖ + I₁ := by
            rw [MeasureTheory.integral_add ((hint_g.const_mul _).comp_sub_right u)
              (hI₁_int.comp_sub_right u),
              integral_sub_right_eq_self (fun v ↦ ‖u‖ * ‖gauss2D ε v‖) u,
              MeasureTheory.integral_const_mul, integral_norm_gauss2D hε, mul_one,
              integral_sub_right_eq_self (fun v ↦ ‖v‖ ^ (1 : ℝ) * ‖gauss2D ε v‖) u]
          have h2 : Integrable (fun s : R2 ↦ ‖u‖ * ‖gauss2D ε (s - u)‖ +
              ‖s - u‖ ^ (1 : ℝ) * ‖gauss2D ε (s - u)‖) volume :=
            (((hint_g.const_mul ‖u‖).comp_sub_right u).add (hI₁_int.comp_sub_right u)).congr
              (Filter.Eventually.of_forall fun _ ↦ rfl)
          dsimp only [dom]
          rw [MeasureTheory.integral_add (hball_int.const_mul _) h2,
            MeasureTheory.integral_const_mul, h1]
          dsimp only [K₂, I_b]; linarith
        calc ∫ s : R2, dom s ≤ K₂ + ‖u‖ := hdom_le
          _ ≤ max 1 K₂ * (1 + ‖u‖) :=
              (add_le_add (le_max_right 1 K₂)
                (le_mul_of_one_le_left (norm_nonneg u) (le_max_left _ _))).trans_eq (by ring)
    calc _ ≤ ((2 : ℝ) ^ (-1 / 4 : ℝ) / π) * Bg * Real.exp (cg / 2 * |z.im|) *
            (max 1 K₂ * (1 + ‖u‖)) :=
          mul_le_mul hpref hint_le (norm_nonneg _) (by positivity)
      _ = C₂ * (1 + ‖u‖) * Real.exp (cg / 2 * |z.im|) := by dsimp only [C₂]; ring
      _ ≤ max C₁ C₂ * (1 + ‖u‖) * Real.exp (cg / 2 * |z.im|) := by gcongr; exact le_max_right _ _

theorem continuous_gsGauss {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : -1 < z.re) :
    Continuous (gsGauss hε z) := by
  by_cases hz2 : z.re < 2
  · have heq : gsGauss hε z = fun u : R2 ↦
        (2 : ℂ) ^ (z / 2) / (((4 * π ^ 2 : ℝ) : ℂ) * Complex.Gamma (1 - z / 2)) *
          ∫ s : R2, ((‖s‖ : ℂ) ^ (-z)) *
            (Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ))) :=
      funext (gsGauss_eq_fourier_integral hε hz hz2)
    rw [heq]
    let bound : R2 → ℝ := fun s ↦
      (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-z.re)) s +
        ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2))
    have hbound_int : Integrable bound volume :=
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (TauCeti.integrableOn_norm_rpow_ball (by
          simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat]; linarith))).add
        (integrable_norm_rpow_mul_cexp_neg_sq hε (by norm_num))
    refine continuous_const.mul (continuous_of_dominated (bound := bound) ?_ ?_ hbound_int ?_)
    · intro u
      have hae : ∀ᵐ s : R2, s ∈ ({0} : Set R2)ᶜ :=
        compl_mem_ae_iff.mpr (measure_singleton (0 : R2))
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      have h1 : ContinuousOn (fun s : R2 ↦ (‖s‖ : ℂ) ^ (-z)) ({0} : Set R2)ᶜ :=
        (Complex.continuous_ofReal.comp continuous_norm).continuousOn.cpow_const fun _ hs ↦
          Or.inl (by simpa using norm_pos_iff.mpr (mem_compl_singleton_iff.mp hs))
      have h2 : Continuous (fun s : R2 ↦ Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((ε * ‖s‖ ^ 2 : ℝ) : ℂ))) := by fun_prop
      exact (h1.mul h2.continuousOn).aestronglyMeasurable (measurableSet_singleton (0 : R2)).compl
    · intro u
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : R2))] with s hs
      have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs0, Complex.neg_re,
        norm_cexp_neg_ofReal, show ‖Complex.exp (-((⟪s, u⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ = 1 by
          rw [Complex.norm_exp]; simp, one_mul]
      by_cases hball : ‖s‖ < 1
      · have hsm : s ∈ Metric.ball (0 : R2) 1 := by simpa [Metric.mem_ball, dist_zero_right]
        have hexp1 : Real.exp (-(ε * ‖s‖ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε.le (sq_nonneg _)))
        have h1 : ‖s‖ ^ (-z.re) * Real.exp (-(ε * ‖s‖ ^ 2)) ≤ ‖s‖ ^ (-z.re) :=
          mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) hexp1
        have h2 : 0 ≤ ‖s‖ ^ (1 : ℝ) * Real.exp (-(ε * ‖s‖ ^ 2)) :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
        dsimp only [bound]
        rw [Set.indicator_of_mem hsm]
        linarith
      · have hge : 1 ≤ ‖s‖ := not_lt.mp hball
        have hpow : ‖s‖ ^ (-z.re) ≤ ‖s‖ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge (by linarith)
        have h0 : 0 ≤ (Metric.ball (0 : R2) 1).indicator (fun s ↦ ‖s‖ ^ (-z.re)) s :=
          Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) s
        dsimp only [bound]
        linarith [mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(ε * ‖s‖ ^ 2))).le]
    · filter_upwards with s; fun_prop
  · have hz_ge : 2 ≤ z.re := not_lt.mp hz2
    have heq : gsGauss hε z = fun u : R2 ↦
        (2 : ℂ) ^ (-z / 2) / ((π : ℂ) * Complex.Gamma (z / 2)) *
          ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * gauss2D ε (s - u) :=
      funext (gsGauss_eq_integral_of_re_pos hε (by linarith))
    rw [heq, continuous_iff_continuousAt]
    intro u₀
    refine continuousAt_const.mul ?_
    let N : ℕ := Nat.ceil (z.re - 2)
    let g4 : 𝓢(R2, ℂ) := SchwartzMap.gaussian (V := R2) (b := (((16 * ε)⁻¹ : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)
    have hg4_norm : ∀ v : R2, ‖g4 v‖ = Real.exp (-(‖v‖ ^ 2 / (16 * ε))) := fun v ↦ by
      simp only [g4, SchwartzMap.gaussian_apply, Complex.norm_exp, Complex.neg_re, neg_mul]
      congr 1
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    let C_e : ℝ := (1 / (4 * π * ε)) * Real.exp (1 / (4 * ε))
    let bound : R2 → ℝ := fun s ↦
      (1 + (2 : ℝ) ^ N * (‖s - u₀‖ ^ N + ‖u₀‖ ^ N)) * (C_e * ‖g4 (s - u₀)‖)
    have hbound_int : Integrable bound volume := by
      have h1 : Integrable (fun s : R2 ↦ ‖g4 (s - u₀)‖) volume :=
        (g4.integrable (μ := volume)).norm.comp_sub_right u₀
      have h2 : Integrable (fun s : R2 ↦ ‖s - u₀‖ ^ N * ‖g4 (s - u₀)‖) volume :=
        (g4.integrable_pow_mul volume N).comp_sub_right u₀
      have heq_b : bound = fun s : R2 ↦ C_e * ‖g4 (s - u₀)‖ +
          (2 : ℝ) ^ N * C_e * (‖s - u₀‖ ^ N * ‖g4 (s - u₀)‖) +
          (2 : ℝ) ^ N * ‖u₀‖ ^ N * C_e * ‖g4 (s - u₀)‖ := by
        ext s; dsimp only [bound]; ring
      rw [heq_b]
      exact ((h1.const_mul _).add (h2.const_mul _)).add (h1.const_mul _)
    have hcontOn : ContinuousOn
        (fun u : R2 ↦ ∫ s : R2, ((‖s‖ : ℂ) ^ (z - 2)) * gauss2D ε (s - u))
        (Metric.closedBall u₀ 1) := by
      refine continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · intro u _
        have hae : ∀ᵐ s : R2, s ∈ ({0} : Set R2)ᶜ :=
          compl_mem_ae_iff.mpr (measure_singleton (0 : R2))
        rw [← Measure.restrict_eq_self_of_ae_mem hae]
        have h1 : ContinuousOn (fun s : R2 ↦ (‖s‖ : ℂ) ^ (z - 2)) ({0} : Set R2)ᶜ :=
          (Complex.continuous_ofReal.comp continuous_norm).continuousOn.cpow_const fun _ hs ↦
            Or.inl (by simpa using norm_pos_iff.mpr (mem_compl_singleton_iff.mp hs))
        exact (h1.mul
          ((continuous_gauss2D ε).comp (continuous_id.sub continuous_const)).continuousOn
          ).aestronglyMeasurable (measurableSet_singleton (0 : R2)).compl
      · intro u hu
        have hu1 : ‖u - u₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        refine Filter.Eventually.of_forall fun s ↦ ?_
        rw [norm_mul]
        have hpow_le : ‖(‖s‖ : ℂ) ^ (z - 2)‖ ≤ 1 + (2 : ℝ) ^ N * (‖s - u₀‖ ^ N + ‖u₀‖ ^ N) := by
          have hpow1 : ‖(‖s‖ : ℂ) ^ (z - 2)‖ ≤ 1 + ‖s‖ ^ N := by
            by_cases hs : s = 0
            · subst hs; simp only [norm_zero, Complex.ofReal_zero]
              by_cases hz2eq : z - 2 = 0
              · simp [hz2eq]
              · rw [Complex.zero_cpow hz2eq, norm_zero]; positivity
            · have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr hs
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hs0, Complex.sub_re, Complex.re_ofNat]
              rcases le_total ‖s‖ 1 with hs1 | hs1
              · exact (Real.rpow_le_one hs0.le hs1 (by linarith)).trans
                  (by linarith [pow_nonneg hs0.le N])
              · calc ‖s‖ ^ (z.re - 2) ≤ ‖s‖ ^ (N : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hs1 (Nat.le_ceil (z.re - 2))
                  _ = ‖s‖ ^ N := Real.rpow_natCast _ _
                  _ ≤ 1 + ‖s‖ ^ N := by linarith
          have htri : ‖s‖ ^ N ≤ (2 : ℝ) ^ N * (‖s - u₀‖ ^ N + ‖u₀‖ ^ N) := by
            have hle : ‖s‖ ≤ 2 * max ‖s - u₀‖ ‖u₀‖ := by
              have h1 : ‖s‖ ≤ ‖s - u₀‖ + ‖u₀‖ := by
                simpa [sub_add_cancel] using norm_add_le (s - u₀) u₀
              linarith [le_max_left ‖s - u₀‖ ‖u₀‖, le_max_right ‖s - u₀‖ ‖u₀‖]
            calc ‖s‖ ^ N ≤ (2 * max ‖s - u₀‖ ‖u₀‖) ^ N := pow_le_pow_left₀ (norm_nonneg _) hle N
              _ = (2 : ℝ) ^ N * (max ‖s - u₀‖ ‖u₀‖) ^ N := mul_pow _ _ N
              _ ≤ (2 : ℝ) ^ N * (‖s - u₀‖ ^ N + ‖u₀‖ ^ N) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  rcases le_total ‖s - u₀‖ ‖u₀‖ with hm | hm
                  · rw [max_eq_right hm]; linarith [pow_nonneg (norm_nonneg (s - u₀)) N]
                  · rw [max_eq_left hm]; linarith [pow_nonneg (norm_nonneg u₀) N]
          linarith
        have hgauss_le : ‖gauss2D ε (s - u)‖ ≤ C_e * ‖g4 (s - u₀)‖ := by
          rw [norm_gauss2D hε, hg4_norm]
          rw [show C_e * Real.exp (-(‖s - u₀‖ ^ 2 / (16 * ε))) =
            (1 / (4 * π * ε)) * (Real.exp (1 / (4 * ε)) * Real.exp (-(‖s - u₀‖ ^ 2 / (16 * ε))))
            by dsimp only [C_e]; ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1 / (4 * π * ε))
          rcases lt_or_ge ‖s - u₀‖ 2 with hs2 | hs2
          · have hsq2 : ‖s - u₀‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s - u₀)]
            have hsq : ‖s - u₀‖ ^ 2 / (16 * ε) ≤ 1 / (4 * ε) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4) hε.le]
            have hexp1 : Real.exp (-(‖s - u‖ ^ 2 / (4 * ε))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity)))
            have hexp2 : 1 ≤ Real.exp (1 / (4 * ε)) * Real.exp (-(‖s - u₀‖ ^ 2 / (16 * ε))) := by
              rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
            exact hexp1.trans hexp2
          · have htri : ‖s - u₀‖ / 2 ≤ ‖s - u‖ := by
              have h1 : ‖s - u₀‖ ≤ ‖s - u‖ + ‖u - u₀‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (s - u) (u - u₀)
              linarith
            have hsq2 : ‖s - u₀‖ ^ 2 ≤ 4 * ‖s - u‖ ^ 2 := by
              nlinarith [norm_nonneg (s - u₀), norm_nonneg (s - u)]
            have hsq : ‖s - u₀‖ ^ 2 / (16 * ε) ≤ ‖s - u‖ ^ 2 / (4 * ε) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4) hε.le]
            have hexp1 : Real.exp (-(‖s - u‖ ^ 2 / (4 * ε))) ≤
                Real.exp (-(‖s - u₀‖ ^ 2 / (16 * ε))) :=
              Real.exp_le_exp.mpr (by linarith)
            exact hexp1.trans (le_mul_of_one_le_left (Real.exp_pos _).le
              (Real.one_le_exp (by positivity)))
        exact mul_le_mul hpow_le hgauss_le (norm_nonneg _) (by positivity)
      · filter_upwards with s
        exact (continuous_const.mul
          ((continuous_gauss2D ε).comp (continuous_const.sub continuous_id))).continuousOn
    exact hcontOn.continuousAt (Metric.closedBall_mem_nhds u₀ one_pos)

theorem exists_hasDerivAt_gsGauss_bound {ε : ℝ} (hε : 0 < ε) {w₀ : ℂ}
    (hwlo : -1 / 3 ≤ w₀.re) (hwhi : w₀.re ≤ 7 / 3) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : R2, ∀ w ∈ Metric.ball w₀ (1 / 24),
      HasDerivAt (fun ζ ↦ gsGauss hε ζ u) (deriv (fun ζ ↦ gsGauss hε ζ u) w) w ∧
        ‖deriv (fun ζ ↦ gsGauss hε ζ u) w‖ ≤ M * (1 + ‖u‖) := by
  obtain ⟨C, a, hC, ha, hstrip⟩ := exists_norm_gsGauss_strip_bound hε
  let M₀ : ℝ := C * Real.exp (a * (|w₀.im| + 1 / 12))
  refine ⟨48 * M₀, by positivity, fun u w hw ↦ ?_⟩
  let r : ℝ := 1 / 12
  have hr : (0 : ℝ) < r := by norm_num
  have hsub : Metric.closedBall w₀ r ⊆ {ζ : ℂ | -1 < ζ.re} := fun ζ hζ ↦ by
    have h1 : |ζ.re - w₀.re| ≤ ‖ζ - w₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (ζ - w₀)
    have h2 : ‖ζ - w₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
    have h3 := (abs_le.mp (h1.trans h2)).1
    dsimp only [r] at h3
    change -1 < ζ.re; linarith
  have hdiff : DifferentiableOn ℂ (fun ζ ↦ gsGauss hε ζ u) (Metric.closedBall w₀ r) :=
    (differentiableOn_gsGauss hε u).mono hsub
  have hw_ball : w ∈ Metric.ball w₀ r :=
    (Metric.ball_subset_ball (by norm_num : (1 / 24 : ℝ) ≤ r)) hw
  have hcirc_int : CircleIntegrable (fun ζ ↦ gsGauss hε ζ u) w₀ r :=
    (hdiff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hr.le
  have hnot_sp : w ∉ Metric.sphere w₀ |r| := by
    rw [abs_of_pos hr, Metric.mem_sphere, dist_eq_norm]
    exact ne_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball)
  have hd_circ := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hcirc_int hnot_sp).const_smul
    ((2 * π * Complex.I : ℂ)⁻¹)
  have hev : (fun ζ ↦ (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ z in C(w₀, r), (z - ζ)⁻¹ • gsGauss hε z u) =ᶠ[𝓝 w] fun ζ ↦ gsGauss hε ζ u := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) fun ζ hζ ↦ ?_
    dsimp only
    rw [hdiff.circleIntegral_sub_inv_smul hζ, inv_smul_smul₀]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd : HasDerivAt (fun ζ ↦ gsGauss hε ζ u)
      ((2 * π * Complex.I : ℂ)⁻¹ •
        ∮ z in C(w₀, r), (z - w) ^ (-2 : ℤ) • gsGauss hε z u) w :=
    hd_circ.congr_of_eventuallyEq hev.symm
  refine ⟨hd.congr_deriv hd.deriv.symm, ?_⟩
  rw [hd.deriv]
  have hsp_bd : ∀ z ∈ Metric.sphere w₀ r,
      ‖(z - w) ^ (-2 : ℤ) • gsGauss hε z u‖ ≤ 576 * (M₀ * (1 + ‖u‖)) := fun z hz ↦ by
    have hz_cb : z ∈ Metric.closedBall w₀ r := Metric.sphere_subset_closedBall hz
    have hre_dist : |z.re - w₀.re| ≤ ‖z - w₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - w₀)
    have him_dist : |z.im - w₀.im| ≤ ‖z - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - w₀)
    have hzr : ‖z - w₀‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    dsimp only [r] at hzr
    have hzre : -1 / 2 ≤ z.re ∧ z.re ≤ 3 := by
      have h := abs_le.mp (hre_dist.trans hzr.le)
      exact ⟨by linarith, by linarith⟩
    have hzim : |z.im| ≤ |w₀.im| + 1 / 12 := by
      have him_r : |z.im - w₀.im| ≤ 1 / 12 := him_dist.trans hzr.le
      calc |z.im| ≤ |w₀.im| + |z.im - w₀.im| := by
            simpa [sub_add_cancel] using
              (abs_add_le (z.im - w₀.im) w₀.im).trans_eq (add_comm _ _)
        _ ≤ |w₀.im| + 1 / 12 := by gcongr
    have hgs := (hstrip z hzre.1 hzre.2 u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzim ha)) (by positivity))
    have hzw_ge : (1 / 24 : ℝ) ≤ ‖z - w‖ := by
      have hw24 : ‖w - w₀‖ < 1 / 24 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have htri : ‖z - w₀‖ ≤ ‖z - w‖ + ‖w - w₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - w) (w - w₀)
      linarith
    have hinv2 : ‖(z - w) ^ (-2 : ℤ)‖ ≤ 576 := by
      rw [norm_zpow, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← one_div,
        div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < ‖z - w‖))]
      nlinarith
    rw [norm_smul]
    calc ‖(z - w) ^ (-2 : ℤ)‖ * ‖gsGauss hε z u‖
        ≤ 576 * (C * (1 + ‖u‖) * Real.exp (a * (|w₀.im| + 1 / 12))) :=
          mul_le_mul hinv2 hgs (norm_nonneg _) (by positivity)
      _ = 576 * (M₀ * (1 + ‖u‖)) := by dsimp only [M₀]; ring
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hsp_bd).trans ?_
  dsimp only [r]; linarith

end Papers.arxiv_2204_11347

end
