module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Younus Bhat, Aamir Hamid Dar, Didar
   Urynbassarova, Altyn Urynbassarova, "Quadratic phase wave packet transform", arXiv:2202.12942
   (v1), https://arxiv.org/abs/2202.12942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Ambiguity
public import PaperLib.Analysis.Gabor.GaussianWindow
public import Papers.arxiv_2202_12942.LogUncertainty
public import Papers.arxiv_2202_12942.QPWPTBounds
public import Papers.arxiv_2202_12942.QPWPTMoyalRecon
public import Papers.arxiv_2202_12942.QPWPTSpectral

/-!
# Genuine-Carrier Counterexamples for Section 3 QP-WPT Source Discrepancies

This module provides compiling, genuine-carrier counterexamples documenting the mathematical
discrepancies in Section 3 (`main.tex:258–483`) of `main.tex`
(`arXiv:2202.12942v1`, *"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid
Dar, Didar Urynbassarova, and Altyn Urynbassarova), under standard Lean axioms.

Every witness is constructed on genuine non-degenerate `L²(ℝ, ℂ)` carriers (`Gabor.gaussianWindow`
and `Gabor.gaussianWindowLp`) satisfying all standing hypotheses (`b ≠ 0`, `α > 0`), without
relying on any totalized default values.

## Main declarations

* `counterexample_qpwptFun_remark_specializations`, `counterexample_qpwptBounds_neg_b`
* `counterexample_qpwptFun_spectral_printed`, `counterexample_qpftKernel_arg_swap`
* `counterexample_qpwptFun_wftFun_pos_sign`, `counterexample_qpwptFun_paperFourier_unconj`
* `counterexample_subsection31_unnormalized_wavelet`, `counterexample_constant_one_not_memLp_two`

## Source correspondence

Corresponds to the Section 3 discrepancies recorded in `README.md#formalization-notes` for
`main.tex` (`arXiv:2202.12942v1`):

* Remark 3.1 (`main.tex:258–283`): `counterexample_qpwptFun_remark_specializations`.
* `\label{th1}` (`main.tex:286–287, 316`): `counterexample_qpwptFun_spectral_printed`,
  `counterexample_qpftKernel_arg_swap`.
* `\label{rel wft}` & `\label{rel ft}` (`main.tex:340, 544, 547`):
  `counterexample_qpwptFun_wftFun_pos_sign`, `counterexample_qpwptFun_paperFourier_unconj`.
* `\label{lem bdd}`, Theorem 3.3, Theorem 3.4 (`main.tex:350, 371, 377`):
  `counterexample_qpwptBounds_neg_b`.
* `\label{th recon}`, `\eqref{energy}`, Remark 3.7 (`\label{energy2}`), `\label{thm rep ker}`
  (`main.tex:401, 450, 454, 460`): `counterexample_subsection31_unnormalized_wavelet`,
  `counterexample_constant_one_not_memLp_two`.

See `README.md#formalization-notes` for full prose descriptions and repaired theorem mappings.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

private lemma integral_norm_gaussianWindow_sq :
    (∫ u : ℝ, ‖Gabor.gaussianWindow u‖ ^ 2) = 1 := by
  have hsq : ‖Gabor.gaussianWindowLp‖ ^ 2 =
      ∫ u : ℝ, ‖(Gabor.gaussianWindowLp : ℝ → ℂ) u‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) Gabor.gaussianWindowLp).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)
  rw [Gabor.norm_gaussianWindowLp, one_pow] at hsq
  rw [hsq, Gabor.gaussianWindowLp_def]
  exact integral_congr_ae (Gabor.memLp_two_gaussianWindow.coeFn_toLp.symm.mono fun u hu ↦ by
    dsimp only at hu ⊢; rw [← hu])

/-! ### 2b. Remark 3.1 Dilation Amplitude, Fresnel `d`, and Classical WPT Phase -/

private lemma gaussianWindow_mul_star_dilate (s : ℝ) (t : ℝ) :
    Gabor.gaussianWindow t * star (Gabor.gaussianWindow (t / s)) =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * (1 + s⁻¹ ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
  rw [Gabor.star_gaussianWindow, Gabor.gaussianWindow_apply, Gabor.gaussianWindow_apply]
  have hsqrt : ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add zero_lt_two, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  have h1 : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) =
      ((Real.sqrt 2 : ℝ) : ℂ) := by exact_mod_cast hsqrt
  calc (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi * t ^ 2 : ℝ)) *
        ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi * (t / s) ^ 2 : ℝ)))
      = ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-(Real.pi * t ^ 2 : ℝ)) *
            Complex.exp (-(Real.pi * (t / s) ^ 2 : ℝ))) := by ring
    _ = ((Real.sqrt 2 : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * (1 + s⁻¹ ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
        rw [h1, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma integral_gaussianWindow_mul_dilate_ne_zero (s : ℝ) :
    (∫ t : ℝ, Gabor.gaussianWindow t * star (Gabor.gaussianWindow ((t - 0) / s))) ≠ 0 := by
  have hcoeff_pos : 0 < Real.pi * (1 + s⁻¹ ^ 2) := by positivity
  let b₀ : ℂ := -((Real.pi * (1 + s⁻¹ ^ 2) : ℝ) : ℂ)
  have hb₀ : b₀.re < 0 := by
    simp only [b₀, Complex.neg_re, Complex.ofReal_re]
    linarith
  have hb₀_ne : -b₀ ≠ 0 := neg_ne_zero.mpr fun h ↦ by simp [h] at hb₀
  have hint : (∫ t : ℝ, Gabor.gaussianWindow t * star (Gabor.gaussianWindow ((t - 0) / s))) =
      ((Real.sqrt 2 : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (b₀ * (t : ℂ) ^ 2 + 0 * (t : ℂ) + 0) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [sub_zero, zero_mul, add_zero, add_zero]
    exact gaussianWindow_mul_star_dilate s t
  rw [hint, integral_cexp_quadratic hb₀ 0 0]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne') ?_
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [ne_eq, Complex.cpow_eq_zero_iff]
  rintro ⟨hz, _⟩
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hb₀_ne hz

/-- Omitting the `((Real.sqrt α)⁻¹ : ℂ)` amplitude normalization in the parameter specializations
of `qpwptFun` fails at `α = 4`, `ξ = 0`, `β = 0` on `Gabor.gaussianWindow` for the classical, LCT,
fractional, and Fresnel (`d = 1`) tuples; leaving `d` unsubstituted as `d = 0` fails for
`QPFTParam.fresnel 1` at `α = 1`; and `qpwptFun QPFTParam.classicalWPT` differs from `wptFun` by
the phase `exp (I * (π / 4 + ξ ^ 2))`. -/
theorem counterexample_qpwptFun_remark_specializations :
    let g := Gabor.gaussianWindow
    let μFresnel := QPFTParam.fresnel 1 one_ne_zero
    qpwptFun QPFTParam.classicalWPT g g 0 0 4 ≠
        (∫ t : ℝ, g t * qpftKernel QPFTParam.classicalWPT t 0 * star (g ((t - 0) / 4))) ∧
      qpwptFun (QPFTParam.lct 0 (-1) 0 (by norm_num)) g g 0 0 4 ≠
        (∫ t : ℝ, g t * qpftKernel (QPFTParam.lct 0 (-1) 0 (by norm_num)) t 0 *
          star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * (((0 : ℝ) / (2 * (-1)) * (t ^ 2 - 0 ^ 2) : ℝ) : ℂ))) ∧
      qpwptFun (QPFTParam.frft (Real.pi / 2) (by simp)) g g 0 0 4 ≠
        (∫ t : ℝ, g t * qpftKernel (QPFTParam.frft (Real.pi / 2) (by simp)) t 0 *
          star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((Real.cot (Real.pi / 2) * (t ^ 2 - 0 ^ 2) : ℝ) : ℂ))) ∧
      qpwptFun μFresnel g g 0 0 4 ≠
        (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (1 : ℝ) * (t - 0) : ℝ) : ℂ))) ∧
      qpwptFun μFresnel g g 0 0 1 ≠
        (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 1)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (0 : ℝ) * (t - 0) : ℝ) : ℂ))) ∧
      qpwptFun QPFTParam.classicalWPT g g 0 0 1 ≠ wptFun g g 0 0 1 := by
  intro g μFresnel
  have h4 : ((Real.sqrt 4)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hhalf_ne : ((2 : ℂ)⁻¹ - 1) ≠ 0 := by norm_num
  have hg4 : (∫ t : ℝ, g t * star (g ((t - 0) / 4))) ≠ 0 :=
    integral_gaussianWindow_mul_dilate_ne_zero 4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qpwptFun_classicalWPT, h4]
    have hint : (∫ t : ℝ, g t * qpftKernel QPFTParam.classicalWPT t 0 * star (g ((t - 0) / 4))) =
        qpftConst (-1) * ∫ t : ℝ, g t * star (g ((t - 0) / 4)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [qpftKernel_apply]
      simp only [QPFTParam.classicalWPT_a, QPFTParam.classicalWPT_b, QPFTParam.classicalWPT_c,
        QPFTParam.classicalWPT_d, QPFTParam.classicalWPT_e, zero_pow two_ne_zero, zero_mul,
        mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      ring
    rw [hint]
    intro heq
    have hmul : ((2 : ℂ)⁻¹ - 1) * (qpftConst (-1) * ∫ t : ℝ, g t * star (g ((t - 0) / 4))) = 0 := by
      linear_combination heq
    exact mul_ne_zero hhalf_ne (mul_ne_zero (qpftConst_ne_zero (by norm_num)) hg4) hmul
  · rw [qpwptFun_lct, h4]
    have hint : (∫ t : ℝ, g t * qpftKernel (QPFTParam.lct 0 (-1) 0 (by norm_num)) t 0 *
          star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * (((0 : ℝ) / (2 * (-1)) * (t ^ 2 - 0 ^ 2) : ℝ) : ℂ))) =
        qpftConst 1 * ∫ t : ℝ, g t * star (g ((t - 0) / 4)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [qpftKernel_apply]
      simp only [QPFTParam.lct_a, QPFTParam.lct_b, QPFTParam.lct_c, QPFTParam.lct_d,
        QPFTParam.lct_e, zero_div, zero_mul, mul_zero, add_zero, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, show (-1 : ℝ) / (-1 : ℝ) = 1 by norm_num]
      ring
    rw [hint]
    intro heq
    have hmul : ((2 : ℂ)⁻¹ - 1) * (qpftConst 1 * ∫ t : ℝ, g t * star (g ((t - 0) / 4))) = 0 := by
      linear_combination heq
    exact mul_ne_zero hhalf_ne (mul_ne_zero (qpftConst_ne_zero one_ne_zero) hg4) hmul
  · rw [qpwptFun_frft, h4]
    have hcot : Real.cot (Real.pi / 2) = 0 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    have hint : (∫ t : ℝ, g t * qpftKernel (QPFTParam.frft (Real.pi / 2) (by simp)) t 0 *
          star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((Real.cot (Real.pi / 2) * (t ^ 2 - 0 ^ 2) : ℝ) : ℂ))) =
        qpftConst (-1) * ∫ t : ℝ, g t * star (g ((t - 0) / 4)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [qpftKernel_apply]
      simp only [QPFTParam.frft_a, QPFTParam.frft_b, QPFTParam.frft_c, QPFTParam.frft_d,
        QPFTParam.frft_e, hcot, Real.sin_pi_div_two, inv_one, zero_mul, mul_zero, add_zero,
        Complex.ofReal_zero, Complex.exp_zero, mul_one]
      ring
    rw [hint]
    intro heq
    have hmul : ((2 : ℂ)⁻¹ - 1) * (qpftConst (-1) * ∫ t : ℝ, g t * star (g ((t - 0) / 4))) = 0 := by
      linear_combination heq
    exact mul_ne_zero hhalf_ne (mul_ne_zero (qpftConst_ne_zero (by norm_num)) hg4) hmul
  · rw [qpwptFun_fresnel, h4]
    let b₄ : ℂ := -((Real.pi * (17 / 16 : ℝ) : ℝ) : ℂ) + 2 * Complex.I
    have hb₄_re : b₄.re = -(Real.pi * (17 / 16 : ℝ)) := by simp [b₄]
    have hb₄ : b₄.re < 0 := by rw [hb₄_re]; linarith [Real.pi_pos]
    have hb₄_ne : -b₄ ≠ 0 := neg_ne_zero.mpr fun h ↦ by simp [h] at hb₄
    let C : ℂ := qpftConst 1 * ((Real.sqrt 2 : ℝ) : ℂ)
    have hC_ne : C ≠ 0 := mul_ne_zero (qpftConst_ne_zero one_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
    have hint_eq : (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (t - 0) : ℝ) : ℂ))) =
        ∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (1 : ℝ) * (t - 0) : ℝ) : ℂ)) := by
      simp only [one_mul]
    have hJ : (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (1 : ℝ) * (t - 0) : ℝ) : ℂ))) =
        C * ∫ t : ℝ, Complex.exp (b₄ * (t : ℂ) ^ 2 + (2 * Complex.I) * (t : ℂ) + 0) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      have hgg := gaussianWindow_mul_star_dilate 4 t
      have h1 : (Real.pi * (1 + (4 : ℝ)⁻¹ ^ 2) : ℝ) = Real.pi * (17 / 16 : ℝ) := by ring
      rw [h1] at hgg
      have hk : qpftKernel μFresnel t 0 =
          qpftConst 1 * Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) := by
        rw [qpftKernel_apply]
        simp [μFresnel, QPFTParam.fresnel_a, QPFTParam.fresnel_c, QPFTParam.fresnel_d,
          QPFTParam.fresnel_e]
      rw [hk, sub_zero, zero_pow two_ne_zero, sub_zero, one_mul]
      calc g t * (qpftConst 1 * Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ))) *
              star (g (t / 4)) * Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ))
          = qpftConst 1 * (g t * star (g (t / 4))) *
              (Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ))) := by ring
        _ = C * (Complex.exp (-((Real.pi * (17 / 16 : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ 2) *
              (Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)))) := by
            rw [hgg]; dsimp only [C]; ring
        _ = C * Complex.exp (b₄ * (t : ℂ) ^ 2 + (2 * Complex.I) * (t : ℂ) + 0) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; dsimp only [b₄]; push_cast; ring
    have hJ_ne : (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (1 : ℝ) * (t - 0) : ℝ) : ℂ))) ≠ 0 := by
      rw [hJ, integral_cexp_quadratic hb₄ (2 * Complex.I) 0]
      refine mul_ne_zero hC_ne (mul_ne_zero ?_ (Complex.exp_ne_zero _))
      rw [ne_eq, Complex.cpow_eq_zero_iff]
      rintro ⟨hz, _⟩
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hb₄_ne hz
    rw [hint_eq]
    intro heq
    have hmul : ((2 : ℂ)⁻¹ - 1) *
        (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 4)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (1 : ℝ) * (t - 0) : ℝ) : ℂ))) = 0 := by
      linear_combination heq
    exact mul_ne_zero hhalf_ne hJ_ne hmul
  · rw [qpwptFun_fresnel]
    simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul]
    let b₀ : ℂ := -2 * (Real.pi : ℂ) + 2 * Complex.I
    have hb₀_re : b₀.re = -(2 * Real.pi) := by simp [b₀]
    have hb₀ : b₀.re < 0 := by rw [hb₀_re]; linarith [Real.pi_pos]
    have hb₀_ne : b₀ ≠ 0 := fun h ↦ by simp [h] at hb₀
    let C : ℂ := qpftConst 1 * ((Real.sqrt 2 : ℝ) : ℂ)
    have hC_ne : C ≠ 0 := mul_ne_zero (qpftConst_ne_zero one_ne_zero)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
    have hlhs : (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 1)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (t - 0) : ℝ) : ℂ))) =
        C * ∫ t : ℝ, Complex.exp (b₀ * (t : ℂ) ^ 2 + (2 * Complex.I) * (t : ℂ) + 0) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      have hgg := gaussianWindow_mul_star_dilate 1 t
      rw [div_one] at hgg
      have h1 : (Real.pi * (1 + (1 : ℝ)⁻¹ ^ 2) : ℝ) = 2 * Real.pi := by ring
      rw [h1] at hgg
      have hk : qpftKernel μFresnel t 0 =
          qpftConst 1 * Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) := by
        rw [qpftKernel_apply]
        simp [μFresnel, QPFTParam.fresnel_a, QPFTParam.fresnel_c, QPFTParam.fresnel_d,
          QPFTParam.fresnel_e]
      rw [hk, sub_zero, div_one, zero_pow two_ne_zero, sub_zero]
      calc g t * (qpftConst 1 * Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ))) * star (g t) *
            Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ))
          = qpftConst 1 * (g t * star (g t)) *
              (Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ))) := by ring
        _ = C * (Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (t : ℂ) ^ 2) *
              (Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)))) := by
            rw [hgg]; dsimp only [C]; ring
        _ = C * Complex.exp (b₀ * (t : ℂ) ^ 2 + (2 * Complex.I) * (t : ℂ) + 0) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; dsimp only [b₀]; push_cast; ring
    have hrhs : (∫ t : ℝ, g t * qpftKernel μFresnel t 0 * star (g ((t - 0) / 1)) *
          Complex.exp (Complex.I * ((t ^ 2 - 0 ^ 2 + (0 : ℝ) * (t - 0) : ℝ) : ℂ))) =
        C * ∫ t : ℝ, Complex.exp (b₀ * (t : ℂ) ^ 2 + Complex.I * (t : ℂ) + 0) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      have hgg := gaussianWindow_mul_star_dilate 1 t
      rw [div_one] at hgg
      have h1 : (Real.pi * (1 + (1 : ℝ)⁻¹ ^ 2) : ℝ) = 2 * Real.pi := by ring
      rw [h1] at hgg
      have hk : qpftKernel μFresnel t 0 =
          qpftConst 1 * Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) := by
        rw [qpftKernel_apply]
        simp [μFresnel, QPFTParam.fresnel_a, QPFTParam.fresnel_c, QPFTParam.fresnel_d,
          QPFTParam.fresnel_e]
      rw [hk, sub_zero, div_one, zero_pow two_ne_zero, sub_zero, zero_mul, add_zero]
      calc g t * (qpftConst 1 * Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ))) * star (g t) *
            Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))
          = qpftConst 1 * (g t * star (g t)) *
              (Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))) := by ring
        _ = C * (Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * (t : ℂ) ^ 2) *
              (Complex.exp (Complex.I * ((t ^ 2 + t : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ)))) := by
            rw [hgg]; dsimp only [C]; ring
        _ = C * Complex.exp (b₀ * (t : ℂ) ^ 2 + Complex.I * (t : ℂ) + 0) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2; dsimp only [b₀]; push_cast; ring
    rw [hlhs, hrhs, integral_cexp_quadratic hb₀ (2 * Complex.I) 0,
      integral_cexp_quadratic hb₀ Complex.I 0]
    have hpow_ne : ((Real.pi : ℂ) / -b₀) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [ne_eq, Complex.cpow_eq_zero_iff]
      rintro ⟨hz, _⟩
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (neg_ne_zero.mpr hb₀_ne) hz
    intro heq
    have hexp_eq : Complex.exp (0 - (2 * Complex.I) ^ 2 / (4 * b₀)) =
        Complex.exp (0 - Complex.I ^ 2 / (4 * b₀)) :=
      mul_left_cancel₀ (mul_ne_zero hC_ne hpow_ne) (by simpa [mul_assoc] using heq)
    have hnorm_eq := congrArg norm hexp_eq
    rw [Complex.norm_exp, Complex.norm_exp] at hnorm_eq
    have hre_eq : (0 - (2 * Complex.I) ^ 2 / (4 * b₀)).re - (0 - Complex.I ^ 2 / (4 * b₀)).re = 0 :=
      sub_eq_zero.mpr (Real.exp_injective hnorm_eq)
    have hdiff : (0 - (2 * Complex.I) ^ 2 / (4 * b₀)) - (0 - Complex.I ^ 2 / (4 * b₀)) =
        (3 : ℂ) / (4 * b₀) := by
      calc (0 - (2 * Complex.I) ^ 2 / (4 * b₀)) - (0 - Complex.I ^ 2 / (4 * b₀))
          = (-(4 * Complex.I ^ 2) + Complex.I ^ 2) / (4 * b₀) := by ring
        _ = (-3 * (-1 : ℂ)) / (4 * b₀) := by rw [Complex.I_sq]; ring
        _ = (3 : ℂ) / (4 * b₀) := by ring
    have hre_neg : ((3 : ℂ) / (4 * b₀)).re < 0 := by
      rw [Complex.div_re, ← add_div]
      have h3 : (3 : ℂ).re = 3 := rfl
      have h3i : (3 : ℂ).im = 0 := rfl
      have h4b_ne : (4 * b₀ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hb₀_ne
      have hden : 0 < Complex.normSq (4 * b₀) := Complex.normSq_pos.mpr h4b_ne
      have hnum : (3 : ℂ).re * (4 * b₀).re + (3 : ℂ).im * (4 * b₀).im < 0 := by
        rw [h3, h3i, zero_mul, add_zero]
        have h4re : (4 * b₀).re = 4 * b₀.re := by simp
        rw [h4re]; linarith
      exact div_neg_of_neg_of_pos hnum hden
    rw [← Complex.sub_re, hdiff] at hre_eq
    linarith
  · rw [qpwptFun_classicalWPT_eq_wptFun]
    have hw_ne : wptFun g g 0 0 1 ≠ 0 := by
      rw [wptFun_def]
      refine mul_ne_zero ?_ ?_
      · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (mul_pos Real.two_pi_pos one_pos)).ne')
      · have heq_int : (∫ t : ℝ, g t * star (g ((t - 0) / 1)) *
              Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ))) =
            ∫ t : ℝ, g t * star (g ((t - 0) / 1)) := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [heq_int]
        exact integral_gaussianWindow_mul_dilate_ne_zero 1
    intro heq
    have hexp1 : Complex.exp (Complex.I * ((Real.pi / 4 + 0 ^ 2 : ℝ) : ℂ)) = 1 := by
      have hmul : (Complex.exp (Complex.I * ((Real.pi / 4 + 0 ^ 2 : ℝ) : ℂ)) - 1) *
          wptFun g g 0 0 1 = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hw_ne)
    have hre := congrArg Complex.re hexp1
    have hexp_re : (Complex.exp (Complex.I * ((Real.pi / 4 + 0 ^ 2 : ℝ) : ℂ))).re =
        Real.cos (Real.pi / 4) := by
      have harg : Complex.I * ((Real.pi / 4 + 0 ^ 2 : ℝ) : ℂ) =
          (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [hexp_re, Real.cos_pi_div_four, Complex.one_re] at hre
    have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith

/-! ### 9b. Negative-`b` Bound Counterexamples -/

/-- For negative bilinear coupling `μ.b = -1 < 0` (`QPFTParam.classicalWPT`) and
`g = Gabor.gaussianWindow`, the un-absoluted quotient `μ.b / (2 * π)` is strictly negative, while
both `‖qpwptFun μ g g 0 0 1‖` and the `L²_β` norm of `β ↦ qpwptFun μ g g 0 β 1` are strictly
positive, refuting pointwise and `L^p_β` upper bounds written with `Real.sqrt (μ.b / (2 * π))`. -/
theorem counterexample_qpwptBounds_neg_b :
    let μ := QPFTParam.classicalWPT
    let g := Gabor.gaussianWindow
    μ.b / (2 * Real.pi) < 0 ∧
      0 < ‖qpwptFun μ g g 0 0 1‖ ∧
      0 < (eLpNorm (fun β ↦ qpwptFun μ g g 0 β 1) (ENNReal.ofReal 2) volume).toReal ∧
      ¬ (‖qpwptFun μ g g 0 0 1‖ ≤
        (1 : ℝ) ^ (1 / (2 : ℝ) - 1 / 2) * Real.sqrt (μ.b / (2 * Real.pi)) *
          (eLpNorm g (ENNReal.ofReal 2) volume).toReal *
          (eLpNorm g (ENNReal.ofReal 2) volume).toReal) ∧
      ¬ ((eLpNorm (fun β ↦ qpwptFun μ g g 0 β 1) (ENNReal.ofReal 2) volume).toReal ≤
        (1 : ℝ) ^ (1 / (2 : ℝ) - 1 / 2) * Real.sqrt (μ.b / (2 * Real.pi)) *
          (eLpNorm g (ENNReal.ofReal 2) volume).toReal * ∫ t : ℝ, ‖g t‖) := by
  intro μ g
  let gLp := Gabor.gaussianWindowLp
  have hneg : μ.b / (2 * Real.pi) < 0 := by
    dsimp only [μ]
    rw [QPFTParam.classicalWPT_b]
    exact div_neg_of_neg_of_pos (by norm_num) Real.two_pi_pos
  have hsqrt_zero : Real.sqrt (μ.b / (2 * Real.pi)) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
  have hnorm_beta : ∀ β : ℝ, ‖qpwptFun μ g g 0 β 1‖ =
      Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2) * β ^ 2) := by
    intro β
    have hfun_eq : qpwptFun μ g g 0 β 1 = qpwpt μ gLp gLp one_pos 0 β := by
      dsimp only [gLp]
      rw [Gabor.gaussianWindowLp_def]
      exact (qpwpt_toLp_eq_qpwptFun μ Gabor.memLp_two_gaussianWindow
        Gabor.memLp_two_gaussianWindow one_pos 0 β).symm
    have hdil : dilateWaveletLp 1 one_pos gLp = gLp := by
      apply Lp.ext
      filter_upwards [coeFn_dilateWaveletLp 1 one_pos gLp] with t ht
      rw [ht, dilateWavelet_apply, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, div_one]
    have hchirp : qpwptChirpSignalLp μ gLp = qpftConst (-1) • gLp := by
      apply Lp.ext
      filter_upwards [coeFn_qpwptChirpSignalLp μ gLp,
        Lp.coeFn_smul (qpftConst (-1)) gLp] with t h1 h2
      rw [h1, qpwptChirpSignalFun_apply, h2, Pi.smul_apply, smul_eq_mul]
      dsimp only [μ]
      simp only [QPFTParam.classicalWPT_a, QPFTParam.classicalWPT_b, QPFTParam.classicalWPT_d,
        mul_zero, zero_mul, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [hfun_eq, norm_qpwpt_eq_norm_stft, hdil, hchirp, mul_zero, zero_div,
      Gabor.Euclidean.stft_smul_right, norm_mul]
    dsimp only [gLp]
    rw [← Gabor.Euclidean.gaussianWindowLp_real, Gabor.Euclidean.norm_stft_gaussianWindowLp,
      norm_qpftConst]
    norm_num
  have hpt_pos : 0 < ‖qpwptFun μ g g 0 0 1‖ := by
    rw [hnorm_beta 0, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]
    exact Real.sqrt_pos.mpr (div_pos one_pos Real.two_pi_pos)
  have hbeta_pos :
      0 < (eLpNorm (fun β ↦ qpwptFun μ g g 0 β 1) (ENNReal.ofReal 2) volume).toReal := by
    let F : ℝ → ℂ := fun β ↦ qpwptFun μ g g 0 β 1
    have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    have hmem : MemLp F (ENNReal.ofReal 2) volume :=
      memLp_qpwptFun_beta μ (by norm_num) one_pos (h2 ▸ Gabor.memLp_two_gaussianWindow)
        Gabor.integrable_gaussianWindow 0
    have hne_top : eLpNorm F (ENNReal.ofReal 2) volume ≠ ⊤ := hmem.eLpNorm_lt_top.ne
    have hne_zero : eLpNorm F (ENNReal.ofReal 2) volume ≠ 0 := by
      intro hzero
      rw [h2] at hzero
      have hF0 : F =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp hzero
      let s : Set ℝ := Icc (-1 : ℝ) 1
      have hvol_ne : (volume.restrict s) ≠ 0 := by
        intro hzs
        have h0s : volume s = 0 := by rw [← Measure.restrict_apply_univ, hzs]; rfl
        rw [Real.volume_Icc] at h0s
        norm_num at h0s
      have : (ae (volume.restrict s)).NeBot := ae_neBot.mpr hvol_ne
      obtain ⟨β, hβs, hβ0⟩ :=
        ((ae_restrict_mem (measurableSet_Icc : MeasurableSet s)).and
          (ae_restrict_of_ae hF0)).exists
      have hsq : β ^ 2 ≤ 1 := by nlinarith [hβs.1, hβs.2]
      have hc : 0 < Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2)) :=
        mul_pos (Real.sqrt_pos.mpr (div_pos one_pos Real.two_pi_pos)) (Real.exp_pos _)
      have hle : Real.sqrt (1 / (2 * Real.pi)) * Real.exp (-(Real.pi / 2)) ≤ ‖F β‖ := by
        dsimp only [F]
        rw [hnorm_beta β]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
        nlinarith [Real.pi_pos]
      have hnorm0 : ‖F β‖ = 0 := by simp [show F β = 0 from hβ0]
      linarith
    exact ENNReal.toReal_pos hne_zero hne_top
  refine ⟨hneg, hpt_pos, hbeta_pos, ?_, ?_⟩
  · rw [hsqrt_zero, mul_zero, zero_mul, zero_mul]
    exact not_le_of_gt hpt_pos
  · rw [hsqrt_zero, mul_zero, zero_mul, zero_mul]
    exact not_le_of_gt hbeta_pos

/-! ### 6. Unconjugated Second Factor and Swapped Kernel Arguments in Spectral QP-WPT -/

/-- Omitting complex conjugation on the second QPFT factor in the spectral representation of
`qpwptFun` yields `qpftConst (-1) * I ≠ qpftConst (-1)` on `Gabor.gaussianWindow` at
`μ = QPFTParam.fourier`, `α = 1`, `ξ = 0`, `β = 0`. -/
theorem counterexample_qpwptFun_spectral_printed :
    let μ := QPFTParam.fourier
    let g := Gabor.gaussianWindow
    qpwptFun μ g g 0 0 1 ≠ ((Real.sqrt 1 : ℝ) : ℂ) *
      ∫ w : ℝ, qpftKernel μ w 0 *
        Complex.exp
          (-Complex.I * ((μ.c * (1 * w) ^ 2 + μ.e * (1 * w) - 2 * μ.c * w * 0 : ℝ) : ℂ)) *
        qpftFun μ (fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * g t)
          (w + 0) *
        qpftFun μ (fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * g u)
          (1 * w) := by
  intro μ g
  have htrue := qpwptFun_eq_integral_qpftFun μ Gabor.integrable_gaussianWindow
    Gabor.memLp_two_gaussianWindow Gabor.integrable_gaussianWindow Gabor.memLp_two_gaussianWindow
    one_pos 0 0
  have hQg : ∀ w : ℝ, qpftFun QPFTParam.fourier g w =
      qpftConst (-1) * g (w / (2 * Real.pi)) := fun w ↦ by
    rw [qpftFun_eq_fourier]
    simp only [QPFTParam.fourier_a, QPFTParam.fourier_b, QPFTParam.fourier_c,
      QPFTParam.fourier_d, QPFTParam.fourier_e, zero_mul, add_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, neg_neg, mul_one]
    rw [show (fun t : ℝ ↦ g t) = g from rfl, Gabor.fourier_gaussianWindow]
  have hstar_Qg : ∀ w : ℝ, star (qpftFun QPFTParam.fourier g w) =
      star (qpftConst (-1)) * g (w / (2 * Real.pi)) := fun w ↦ by
    rw [hQg w, star_mul', Gabor.star_gaussianWindow]
  have hkernel : ∀ w : ℝ, qpftKernel QPFTParam.fourier w 0 = qpftConst (-1) := fun w ↦ by
    rw [qpftKernel_apply]
    simp [QPFTParam.fourier_a, QPFTParam.fourier_b, QPFTParam.fourier_c,
      QPFTParam.fourier_d, QPFTParam.fourier_e]
  have hint_g2 : (∫ w : ℝ, g (w / (2 * Real.pi)) * g (w / (2 * Real.pi))) = (2 * Real.pi : ℂ) := by
    have hreal : ∀ u : ℝ, g u * g u = ((‖g u‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
      have hs := Gabor.star_gaussianWindow u
      dsimp only [g]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, hs]
    simp_rw [hreal, div_eq_inv_mul]
    exact_mod_cast (by
      have hscale := Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖g u‖ ^ 2) (2 * Real.pi)⁻¹
      rw [inv_inv, abs_of_pos Real.two_pi_pos, smul_eq_mul] at hscale
      have hi : (∫ w : ℝ, ((‖g ((2 * Real.pi)⁻¹ * w)‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ w : ℝ, ‖g ((2 * Real.pi)⁻¹ * w)‖ ^ 2 : ℝ) : ℂ) := integral_ofReal
      rw [hi, hscale, integral_norm_gaussianWindow_sq, mul_one]; push_cast; rfl :
        (∫ w : ℝ, ((‖g ((2 * Real.pi)⁻¹ * w)‖ ^ 2 : ℝ) : ℂ)) = (2 * Real.pi : ℂ))
  have hfn_pos : (fun t : ℝ ↦
      Complex.exp (Complex.I *
        ((QPFTParam.fourier.a * t ^ 2 + QPFTParam.fourier.d * t : ℝ) : ℂ)) * g t) = g := by
    ext t; simp [QPFTParam.fourier_a, QPFTParam.fourier_d]
  have hfn_neg : (fun u : ℝ ↦
      Complex.exp (-Complex.I *
        ((QPFTParam.fourier.a * u ^ 2 + QPFTParam.fourier.d * u : ℝ) : ℂ)) * g u) = g := by
    ext u; simp [QPFTParam.fourier_a, QPFTParam.fourier_d]
  dsimp only [μ] at htrue ⊢
  rw [hfn_pos, hfn_neg] at htrue ⊢
  have hlhs : qpwptFun QPFTParam.fourier g g 0 0 1 = qpftConst (-1) := by
    have hint_eq : (∫ w : ℝ, Complex.exp (-Complex.I *
            ((QPFTParam.fourier.a * 0 ^ 2 + QPFTParam.fourier.b * 0 * w +
              QPFTParam.fourier.c * w ^ 2 + QPFTParam.fourier.d * 0 + QPFTParam.fourier.e * w -
              QPFTParam.fourier.c * (1 * w) ^ 2 - QPFTParam.fourier.e * (1 * w) +
              2 * QPFTParam.fourier.c * w * 0 : ℝ) : ℂ)) *
          qpftFun QPFTParam.fourier g (w + 0) *
          star (qpftFun QPFTParam.fourier g (1 * w))) =
        star (qpftConst (-1)) * qpftConst (-1) *
          ∫ w : ℝ, g (w / (2 * Real.pi)) * g (w / (2 * Real.pi)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      simp only [QPFTParam.fourier_a, QPFTParam.fourier_c, QPFTParam.fourier_d, QPFTParam.fourier_e,
        zero_mul, mul_zero, add_zero, sub_zero, one_mul, Complex.ofReal_zero, Complex.exp_zero]
      rw [hstar_Qg w, hQg w]; ring
    rw [htrue, hint_eq, QPFTParam.fourier_b, Real.sqrt_one, Complex.ofReal_one, one_mul, hint_g2,
      ← mul_assoc, ← mul_assoc (qpftConst (-1)), qpftConst_mul_star]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    norm_num; field_simp [hpi]
  have hrhs : ((Real.sqrt 1 : ℝ) : ℂ) *
      (∫ w : ℝ, qpftKernel QPFTParam.fourier w 0 *
        Complex.exp (-Complex.I *
          ((QPFTParam.fourier.c * (1 * w) ^ 2 + QPFTParam.fourier.e * (1 * w) -
            2 * QPFTParam.fourier.c * w * 0 : ℝ) : ℂ)) *
        qpftFun QPFTParam.fourier g (w + 0) *
        qpftFun QPFTParam.fourier g (1 * w)) = qpftConst (-1) * Complex.I := by
    rw [Real.sqrt_one, Complex.ofReal_one, one_mul]
    have hint_eq : (∫ w : ℝ, qpftKernel QPFTParam.fourier w 0 *
          Complex.exp (-Complex.I *
            ((QPFTParam.fourier.c * (1 * w) ^ 2 + QPFTParam.fourier.e * (1 * w) -
              2 * QPFTParam.fourier.c * w * 0 : ℝ) : ℂ)) *
          qpftFun QPFTParam.fourier g (w + 0) *
          qpftFun QPFTParam.fourier g (1 * w)) =
        qpftConst (-1) * (qpftConst (-1) ^ 2 *
          ∫ w : ℝ, g (w / (2 * Real.pi)) * g (w / (2 * Real.pi))) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      simp only [QPFTParam.fourier_c, QPFTParam.fourier_e, zero_mul, mul_zero, add_zero, sub_zero,
        one_mul, Complex.ofReal_zero, Complex.exp_zero]
      rw [hkernel w, hQg w]; ring
    rw [hint_eq, hint_g2, qpftConst_sq]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    calc qpftConst (-1) * (((-1 : ℝ) : ℂ) / (2 * Real.pi * Complex.I) * (2 * Real.pi))
        = qpftConst (-1) * ((-1 : ℂ) / Complex.I) := by push_cast; field_simp [hpi, hI]
      _ = qpftConst (-1) * Complex.I := by rw [neg_div, one_div, Complex.inv_I, neg_neg]
  rw [hlhs, hrhs]
  intro heq
  have hc : qpftConst (-1) ≠ 0 := qpftConst_ne_zero (by norm_num)
  have h1I : (1 : ℂ) = Complex.I := mul_left_cancel₀ hc (by simpa using heq)
  have hre := congrArg Complex.re h1I
  norm_num at hre

/-- `qpftKernel μ w β` is not symmetric in `(w, β)` when `d ≠ e`: at `μ = (0, 1, 0, 1, 0)`,
`w = 0`, and `β = π / 2`, `qpftKernel μ w β ≠ qpftKernel μ β w`. -/
theorem counterexample_qpftKernel_arg_swap :
    let μ : QPFTParam := ⟨0, 1, 0, 1, 0, one_ne_zero⟩
    qpftKernel μ 0 (Real.pi / 2) ≠ qpftKernel μ (Real.pi / 2) 0 := by
  intro μ
  rw [qpftKernel_apply, qpftKernel_apply]
  dsimp only [μ]
  simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  intro heq
  have h1I : (1 : ℂ) = Complex.I :=
    mul_left_cancel₀ (qpftConst_ne_zero one_ne_zero) (by simpa using heq)
  have hre := congrArg Complex.re h1I
  norm_num at hre

/-! ### 7. Frequency Sign `+b ξ` vs. `-b ξ` and Missing Conjugation in Bridge Lemmas -/

/-- Evaluating `wftFun` at `+b ξ` instead of `-b ξ` fails on `Gabor.gaussianWindow` at
`μ = (0, 1, 0, 0, 0)`, `α = 1`, `ξ = π`, and `β = 1`. -/
theorem counterexample_qpwptFun_wftFun_pos_sign :
    let μ : QPFTParam := ⟨0, 1, 0, 0, 0, one_ne_zero⟩
    let g := Gabor.gaussianWindow
    qpwptFun μ g g Real.pi 1 1 ≠
      Complex.exp
          (Complex.I * ((μ.c * Real.pi ^ 2 + μ.e * Real.pi - μ.a * 1 ^ 2 - μ.d * 1 : ℝ) : ℂ)) *
        wftFun (dilateWavelet 1 g) (qpwptChirpSignalFun μ g) (μ.b * Real.pi) 1 := by
  intro μ g
  rw [qpwptFun_eq_wftFun]
  dsimp only [μ]
  simp only [zero_mul, add_zero, sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, neg_one_mul]
  have hdil : dilateWavelet 1 g = g := by
    ext t; rw [dilateWavelet_apply]; simp
  have hchirp : qpwptChirpSignalFun ⟨0, 1, 0, 0, 0, one_ne_zero⟩ g =
      fun t ↦ qpftConst 1 * g t := by
    ext t; rw [qpwptChirpSignalFun_apply]; simp
  have hwft_stft : ∀ ω : ℝ, wftFun g (fun t ↦ qpftConst 1 * g t) (2 * Real.pi * ω) 1 =
      qpftConst 1 * Gabor.Euclidean.stft Gabor.gaussianWindowLp Gabor.gaussianWindowLp 1 ω := by
    intro ω
    rw [wftFun_def]
    have heq_int : (∫ t : ℝ, qpftConst 1 * g t * star (g (t - 1)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * ω : ℝ) : ℂ) * (t : ℂ))) =
        qpftConst 1 * Gabor.Euclidean.stftFun g g 1 ω := by
      rw [Gabor.Euclidean.stftFun_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial]
      have hexp : Complex.exp (-Complex.I * ((2 * Real.pi * ω : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ω * t : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp]; ring
    rw [heq_int, Gabor.gaussianWindowLp_def,
      Gabor.Euclidean.stft_toLp_eq_stftFun Gabor.memLp_two_gaussianWindow
        Gabor.memLp_two_gaussianWindow]
  have hw1 : wftFun g (fun t ↦ qpftConst 1 * g t) (-Real.pi) 1 =
      qpftConst 1 *
        Gabor.Euclidean.stft Gabor.gaussianWindowLp Gabor.gaussianWindowLp 1 (-1 / 2) := by
    rw [show -Real.pi = 2 * Real.pi * (-1 / 2 : ℝ) by ring, hwft_stft]
  have hw2 : wftFun g (fun t ↦ qpftConst 1 * g t) Real.pi 1 =
      qpftConst 1 *
        Gabor.Euclidean.stft Gabor.gaussianWindowLp Gabor.gaussianWindowLp 1 (1 / 2) := by
    rw [show Real.pi = 2 * Real.pi * (1 / 2 : ℝ) by ring, hwft_stft]
  rw [hdil, hchirp, hw1, hw2, ← Gabor.Euclidean.gaussianWindowLp_real,
    Gabor.Euclidean.stft_gaussianWindowLp, Gabor.Euclidean.stft_gaussianWindowLp]
  simp only [RCLike.inner_apply, conj_trivial, norm_one, one_pow, mul_one]
  have hexp1 : Complex.exp (-Real.pi * Complex.I * ((-1 / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show -Real.pi * Complex.I * ((-1 / 2 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hexp2 : Complex.exp (-Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) =
      -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  have hnorm_eq : (-(Real.pi / 2 * (1 + ‖(-1 / 2 : ℝ)‖ ^ 2) : ℝ) : ℂ) =
      (-(Real.pi / 2 * (1 + ‖(1 / 2 : ℝ)‖ ^ 2) : ℝ) : ℂ) := by
    congr 3; rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; norm_num
  rw [hexp1, hexp2, hnorm_eq]
  intro heq
  have hne : qpftConst 1 *
      Complex.exp (-(Real.pi / 2 * (1 + ‖(1 / 2 : ℝ)‖ ^ 2) : ℝ)) ≠ 0 :=
    mul_ne_zero (qpftConst_ne_zero one_ne_zero) (Complex.exp_ne_zero _)
  have h2 : (2 : ℂ) * Complex.I *
      (qpftConst 1 * Complex.exp (-(Real.pi / 2 * (1 + ‖(1 / 2 : ℝ)‖ ^ 2) : ℝ))) = 0 := by
    linear_combination heq
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hne h2

/-- Omitting complex conjugation on `dilateWavelet α ψ (t - β)` in the Fourier-bridge window
produces `+I` instead of `-I` on `ψ = I • Gabor.gaussianWindow` and `f = Gabor.gaussianWindow`. -/
theorem counterexample_qpwptFun_paperFourier_unconj :
    let μ : QPFTParam := ⟨0, 1, 0, 0, 0, one_ne_zero⟩
    let ψ : ℝ → ℂ := fun t ↦ Complex.I * Gabor.gaussianWindow t
    let f := Gabor.gaussianWindow
    let gUnconj : ℝ → ℂ := fun t ↦
      Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) * f t *
        dilateWavelet 1 ψ (t - 0)
    qpwptFun μ ψ f 0 0 1 ≠
      Complex.exp (Complex.I * ((μ.c * 0 ^ 2 + μ.e * 0 - μ.a * 0 ^ 2 - μ.d * 0 : ℝ) : ℂ)) *
        Complex.sqrt ((μ.b : ℂ) / Complex.I) * paperFourier gUnconj (μ.b * 0) := by
  intro μ ψ f gUnconj
  rw [qpwptFun_eq_paperFourier]
  dsimp only [μ, gUnconj]
  simp only [zero_pow two_ne_zero, mul_zero, add_zero, sub_zero, Complex.ofReal_zero,
    Complex.exp_zero, one_mul]
  have hconj : qpwptFourierWindowFun ⟨0, 1, 0, 0, 0, one_ne_zero⟩ ψ f 0 1 =
      fun t ↦ -Complex.I * (f t * f t) := by
    ext t
    rw [qpwptFourierWindowFun_apply, dilateWavelet_apply]
    dsimp only [ψ]
    rw [sub_zero, div_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul,
      star_mul', Complex.star_def, Complex.conj_I, ← Complex.star_def, Gabor.star_gaussianWindow]
    simp only [mul_zero, zero_mul, add_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    dsimp only [f]; ring
  have hunconj : (fun t : ℝ ↦
        Complex.exp (Complex.I * (((0 : ℝ) * t ^ 2 + 0 * t : ℝ) : ℂ)) * f t *
          dilateWavelet 1 ψ t) =
      fun t ↦ Complex.I * (f t * f t) := by
    ext t
    rw [dilateWavelet_apply]
    dsimp only [ψ]
    rw [div_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul]
    simp only [zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    dsimp only [f]; ring
  have hpf_smul : ∀ c : ℂ, paperFourier (fun t : ℝ ↦ c * (f t * f t)) 0 =
      c * paperFourier (fun t : ℝ ↦ f t * f t) 0 := fun c ↦ by
    rw [paperFourier_def, paperFourier_def]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [integral_const_mul]; ring
  rw [hconj, hunconj, hpf_smul (-Complex.I), hpf_smul Complex.I]
  have hpf_ne : paperFourier (fun t : ℝ ↦ f t * f t) 0 ≠ 0 := by
    rw [paperFourier_def]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hreal : ∀ t : ℝ, f t * f t = ((‖f t‖ ^ 2 : ℝ) : ℂ) := fun t ↦ by
      have hs := Gabor.star_gaussianWindow t
      dsimp only [f]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, hs]
    simp_rw [hreal]
    have hi : (∫ t : ℝ, ((‖f t‖ ^ 2 : ℝ) : ℂ)) = ((∫ t : ℝ, ‖f t‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hi, integral_norm_gaussianWindow_sq, Complex.ofReal_one, mul_one]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
  have hsqrt_ne : Complex.sqrt (((1 : ℝ) : ℂ) / Complex.I) ≠ 0 := by
    rw [Complex.sqrt, ne_eq, Complex.cpow_eq_zero_iff]
    rintro ⟨hz, _⟩
    rw [Complex.ofReal_one] at hz
    exact div_ne_zero one_ne_zero Complex.I_ne_zero hz
  intro heq
  have h2 : (2 : ℂ) * Complex.I * Complex.sqrt (((1 : ℝ) : ℂ) / Complex.I) *
      paperFourier (fun t : ℝ ↦ f t * f t) 0 = 0 := by linear_combination -heq
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsqrt_ne) hpf_ne h2

/-! ### 8. Omitted `‖ψ‖ = 1` Normalization in Reconstruction, Energy, and Reproducing Kernel -/

/-- For a non-unit wavelet `ψ = (2 : ℂ) • Gabor.gaussianWindowLp` (`‖ψ‖ = 2`), single-wavelet
reconstruction, energy conservation, and the reproducing-kernel fixed-point equation all acquire a
factor `‖ψ‖² = 4` and fail without `‖ψ‖ = 1`. -/
theorem counterexample_subsection31_unnormalized_wavelet :
    let μ := QPFTParam.classicalWPT
    let ψ : Lp ℂ 2 (volume : Measure ℝ) := (2 : ℂ) • Gabor.gaussianWindowLp
    let f : Lp ℂ 2 (volume : Measure ℝ) := Gabor.gaussianWindowLp
    qpwptSynthesis μ ψ one_pos (qpwptCLM μ ψ one_pos f) ≠ f ∧
      (∫ q : ℝ × ℝ, ‖qpwpt μ ψ f one_pos q.1 q.2‖ ^ 2) ≠ ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 ∧
      qpwpt μ ψ f one_pos 0 0 ≠
        ∫ q : ℝ × ℝ, qpwpt μ ψ f one_pos q.1 q.2 * qpwptReproKernel μ ψ one_pos q.1 q.2 0 0 := by
  intro μ ψ f
  have hψ_norm : ‖ψ‖ = 2 := by
    dsimp only [ψ]; rw [norm_smul, Complex.norm_ofNat, Gabor.norm_gaussianWindowLp, mul_one]
  have hf_norm : ‖f‖ = 1 := Gabor.norm_gaussianWindowLp
  refine ⟨?_, ?_, ?_⟩
  · rw [qpwptSynthesis_qpwptCLM_apply, inner_self_eq_norm_sq_to_K, hψ_norm]
    intro heq
    norm_num at heq
    have hsub : ((3 : ℂ) • f : Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
      calc (3 : ℂ) • f = ((4 : ℂ) - 1) • f := by norm_num
        _ = (4 : ℂ) • f - (1 : ℂ) • f := sub_smul 4 1 f
        _ = 0 := by rw [one_smul, heq, sub_self]
    exact smul_ne_zero (by norm_num) Gabor.gaussianWindowLp_ne_zero hsub
  · rw [integral_norm_qpwpt_sq, hψ_norm, hf_norm]
    have hf_sq : (∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2) = 1 := by
      have hsq : ‖f‖ ^ 2 = ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 := by
        rw [(inner_self_eq_norm_sq (𝕜 := ℂ) f).symm, L2.inner_def,
          ← integral_re (L2.integrable_inner f f)]
        exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f t))
      rwa [hf_norm, one_pow, eq_comm] at hsq
    rw [hf_sq]; norm_num
  · rw [← qpwpt_mul_norm_sq_eq_reproducing, hψ_norm]
    have hval_ne : qpwpt μ ψ f one_pos 0 0 ≠ 0 := by
      have hnorm := norm_qpwpt_eq_norm_stft μ ψ f one_pos 0 0
      intro h0
      rw [h0, norm_zero] at hnorm
      have hdil : dilateWaveletLp 1 one_pos ψ = ψ := by
        apply Lp.ext
        filter_upwards [coeFn_dilateWaveletLp 1 one_pos ψ] with t h1
        rw [h1, dilateWavelet_apply, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, div_one]
      have hchirp : qpwptChirpSignalLp μ f = qpftConst (-1) • Gabor.gaussianWindowLp := by
        apply Lp.ext
        filter_upwards [coeFn_qpwptChirpSignalLp μ f,
          Lp.coeFn_smul (qpftConst (-1)) Gabor.gaussianWindowLp] with t h1 h2
        rw [h1, qpwptChirpSignalFun_apply, h2, Pi.smul_apply, smul_eq_mul]
        dsimp only [μ, f]
        simp only [QPFTParam.classicalWPT_a, QPFTParam.classicalWPT_b, QPFTParam.classicalWPT_d,
          mul_zero, zero_mul, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      rw [hdil, hchirp, mul_zero, zero_div] at hnorm
      dsimp only [ψ] at hnorm
      rw [Gabor.Euclidean.stft_smul_left, Gabor.Euclidean.stft_smul_right, norm_mul, norm_mul,
        norm_star, Complex.norm_ofNat, ← Gabor.Euclidean.gaussianWindowLp_real,
        Gabor.Euclidean.norm_stft_gaussianWindowLp, norm_zero, zero_pow two_ne_zero, add_zero,
        mul_zero, Real.exp_zero, mul_one] at hnorm
      have hc : 0 < ‖qpftConst (-1)‖ := norm_pos_iff.mpr (qpftConst_ne_zero (by norm_num))
      linarith
    intro heq
    have h3 : (3 : ℂ) * qpwpt μ ψ f one_pos 0 0 = 0 := by
      have h4 : ((2 : ℝ) ^ 2 : ℂ) = 4 := by norm_num
      rw [h4] at heq
      linear_combination -heq
    exact mul_ne_zero (by norm_num) hval_ne h3

/-- The constant function `1 : ℝ → ℂ` does not belong to `L²(ℝ, ℂ)`. -/
theorem counterexample_constant_one_not_memLp_two :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℂ)) 2 (volume : Measure ℝ) := by
  intro hmem
  have hint := hmem.integrable_norm_pow two_ne_zero
  simp only [norm_one, one_pow] at hint
  have huniv : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) univ volume := hint.integrableOn
  rw [integrableOn_const_iff] at huniv
  rcases huniv with h0 | hfin
  · norm_num at h0
  · simp at hfin

end

end Papers.arxiv_2202_12942
