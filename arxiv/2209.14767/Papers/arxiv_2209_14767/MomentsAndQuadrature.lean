/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, "Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.14767 (v1), https://arxiv.org/abs/2209.14767. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14767.ChannelModel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.LauricellaPsi2
public import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre

import PaperLib.Probability.Distributions.CorrelatedRayleigh.Basic
import PaperLib.Probability.Distributions.CorrelatedRayleigh.Conditional
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Moments of Accumulated Mutual Information and Gauss–Laguerre Quadrature

Formalizes the exact multinomial–Laplace moment derivation (Appendix A) and Gauss–Laguerre /
Lauricella $\Psi_2^{(K)}$ quadrature approximation (Section III-B) of Zheng Shi, Haichuan Ding,
Shaodan Ma, and Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels*
(`arXiv:2209.14767v1`, `gamma_based_approximation.tex`).

## Main declarations

* `totalCorrStrength`, `lauricellaArg`, `condScaleWeight`: correlation strength, `ϖ_k`, `w_k`.
* `accumMutualInfoMoment_eq_integral_pdf`, `accumMutualInfoMoment_eq_multinomial_beaulieu`,
  `accumMutualInfoMoment_eq_beaulieu_integral`, `accumMutualInfoMoment_eq_multinomial_laplace`:
  PDF, Beaulieu, and multinomial–Laplace moment representations of `ℳ(i)` (Appendix A).
* `prod_hypergeometric0F1_laplace_eq_lauricellaPsi2`, `gaussLaguerreMomentApprox`,
  `gaussLaguerreMomentApprox_eq_quad_laplace`: Lauricella `Ψ₂^(K)` Laplace integral and
  `N_Q`-point Gauss–Laguerre approximation (Section III-B, Appendix A).
* `accumMutualInfoMoment_zero_laplace_eq_one`, `gaussLaguerreMomentApprox_zero_eq_one`,
  `gaussLaguerreMomentApprox_zero_finOne_lt_one`, `gaussLaguerreMomentApprox_finOne_zero_lam`,
  `accumMutualInfoMoment_finOne_eq_integral_exp`: `i = 0` checks and `K = 1` reductions.

## Source correspondence

`gamma_based_approximation.tex` (`arXiv:2209.14767v1`):
* `\label{eqn_M_fin_sec}`: `gaussLaguerreMomentApprox`, `gaussLaguerreMomentApprox_zero_eq_one`.
* `\label{dm}`: `\label{eqn_mom_exp}` (`accumMutualInfoMoment_eq_integral_pdf`),
  `\label{eqn_m_i_org}` (`accumMutualInfoMoment_eq_beaulieu_integral`),
  `\label{eqn_fur_mom}` (`accumMutualInfoMoment_eq_multinomial_beaulieu`),
  `\label{eqn:fur_mom_fur}` (`accumMutualInfoMoment_eq_multinomial_laplace`,
  `accumMutualInfoMoment_zero_laplace_eq_one`), `\label{eqn_mom_app_gauss}`
  (`gaussLaguerreMomentApprox_eq_quad_laplace`), `\label{eqn_use_int}`
  (`prod_hypergeometric0F1_laplace_eq_lauricellaPsi2`).

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_14767

/-! ### 1. Correlation Parameters, Lauricella Arguments, and Conditional Weights -/

section Parameters

private lemma one_sub_sq_pos {l : ℝ} (hl : |l| < 1) : 0 < 1 - l ^ 2 := by
  rw [← sq_abs l]; nlinarith [abs_nonneg l]

/-- Total correlation strength `∑ k, lam k ^ 2 / (1 - lam k ^ 2)` across `K` HARQ rounds. -/
def totalCorrStrength {K : ℕ} (lam : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)

/-- Definitional unfolding of `totalCorrStrength`. -/
theorem totalCorrStrength_def {K : ℕ} (lam : Fin K → ℝ) :
    totalCorrStrength lam = ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2) := by rfl

/-- Nonnegativity of `totalCorrStrength lam` whenever `|lam k| < 1` for all `k`. -/
theorem totalCorrStrength_nonneg {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, |lam k| < 1) :
    0 ≤ totalCorrStrength lam :=
  Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (one_sub_sq_pos (hlam k)).le

/-- Positivity of `1 + totalCorrStrength lam` whenever `|lam k| < 1` for all `k`. -/
theorem one_add_totalCorrStrength_pos {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, |lam k| < 1) :
    0 < 1 + totalCorrStrength lam := by linarith [totalCorrStrength_nonneg hlam]

/-- Vanishing of `totalCorrStrength` at zero correlation (`lam = 0`). -/
@[simp, grind =] theorem totalCorrStrength_zero {K : ℕ} :
    totalCorrStrength (0 : Fin K → ℝ) = 0 := by simp [totalCorrStrength_def]

/-- Vanishing of `totalCorrStrength lam` whenever `lam k = 0` for all `k`. -/
theorem totalCorrStrength_eq_zero_of {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, lam k = 0) :
    totalCorrStrength lam = 0 := by simp [totalCorrStrength_def, hlam]

/-- Lauricella argument `ϖ_k = (lam k ^ 2 / (1 - lam k ^ 2)) / (1 + totalCorrStrength lam)`. -/
def lauricellaArg {K : ℕ} (lam : Fin K → ℝ) (k : Fin K) : ℝ :=
  (lam k ^ 2 / (1 - lam k ^ 2)) / (1 + totalCorrStrength lam)

/-- Definitional unfolding of `lauricellaArg`. -/
theorem lauricellaArg_def {K : ℕ} (lam : Fin K → ℝ) :
    lauricellaArg lam = fun k ↦ (lam k ^ 2 / (1 - lam k ^ 2)) / (1 + totalCorrStrength lam) := by
  rfl

/-- Pointwise evaluation of `lauricellaArg`. -/
@[simp, grind =]
theorem lauricellaArg_apply {K : ℕ} (lam : Fin K → ℝ) (k : Fin K) :
    lauricellaArg lam k = (lam k ^ 2 / (1 - lam k ^ 2)) / (1 + totalCorrStrength lam) := by rfl

/-- Nonnegativity of `lauricellaArg lam k` whenever `|lam j| < 1` for all `j`. -/
theorem lauricellaArg_nonneg {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ j, |lam j| < 1) (k : Fin K) :
    0 ≤ lauricellaArg lam k :=
  div_nonneg (div_nonneg (sq_nonneg _) (one_sub_sq_pos (hlam k)).le)
    (one_add_totalCorrStrength_pos hlam).le

private lemma sum_lauricellaArg_eq {K : ℕ} (lam : Fin K → ℝ) :
    ∑ k : Fin K, lauricellaArg lam k = totalCorrStrength lam / (1 + totalCorrStrength lam) := by
  simp_rw [lauricellaArg_apply, ← Finset.sum_div, totalCorrStrength_def]

/-- Sum of `lauricellaArg lam` across all rounds is strictly less than `1`. -/
theorem sum_lauricellaArg_lt_one {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, |lam k| < 1) :
    ∑ k : Fin K, lauricellaArg lam k < 1 := by
  rw [sum_lauricellaArg_eq, div_lt_one (one_add_totalCorrStrength_pos hlam)]; linarith

/-- Complement identity `1 - ∑ k, lauricellaArg lam k = (1 + totalCorrStrength lam)⁻¹`. -/
theorem one_sub_sum_lauricellaArg {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, |lam k| < 1) :
    1 - ∑ k : Fin K, lauricellaArg lam k = (1 + totalCorrStrength lam)⁻¹ := by
  rw [sum_lauricellaArg_eq]; field_simp [(one_add_totalCorrStrength_pos hlam).ne']; ring

/-- Vanishing of `lauricellaArg` at zero correlation (`lam = 0`). -/
theorem lauricellaArg_zero {K : ℕ} (k : Fin K) :
    lauricellaArg (0 : Fin K → ℝ) k = 0 := by simp [lauricellaArg_apply]

/-- Vanishing of `lauricellaArg lam k` whenever `lam k = 0` for all `k`. -/
theorem lauricellaArg_eq_zero_of {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ j, lam j = 0) (k : Fin K) :
    lauricellaArg lam k = 0 := by simp [lauricellaArg_apply, hlam]

/-- Conditional SNR weight `w_k = 2 * (σ'_k)² * (1 - lam k ^ 2)` in Eq. `\ref{eqn_M_fin_sec}`. -/
def condScaleWeight {K : ℕ} (σ lam P noise : Fin K → ℝ) (k : Fin K) : ℝ :=
  snrMean P noise σ k * (1 - lam k ^ 2)

/-- Definitional unfolding of `condScaleWeight`. -/
theorem condScaleWeight_def {K : ℕ} (σ lam P noise : Fin K → ℝ) :
    condScaleWeight σ lam P noise = fun k ↦ snrMean P noise σ k * (1 - lam k ^ 2) := by rfl

/-- Pointwise evaluation of `condScaleWeight`. -/
@[simp, grind =]
theorem condScaleWeight_apply {K : ℕ} (σ lam P noise : Fin K → ℝ) (k : Fin K) :
    condScaleWeight σ lam P noise k = snrMean P noise σ k * (1 - lam k ^ 2) := by rfl

/-- Strict positivity of `condScaleWeight` under valid channel, power, and noise parameters. -/
theorem condScaleWeight_pos {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (k : Fin K) : 0 < condScaleWeight σ lam P noise k :=
  mul_pos (snrMean_pos hσ hP hN k) (one_sub_sq_pos (hlam k))

end Parameters

/-! ### 2. Exact Multinomial and Laplace Integral Derivation (Appendix A) -/

section MomentDerivation

private lemma continuous_hypergeometric0F1_one : Continuous (Complex.hypergeometric0F1 (1 : ℂ)) :=
  continuousOn_univ.mp (Complex.analyticOnNhd_hypergeometric0F1 fun n hn ↦ by
    have hre := congrArg Complex.re hn; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]).continuousOn

private lemma measurable_logb_one_add : Measurable fun u : ℝ ↦ Real.logb 2 (1 + u) :=
  (Real.measurable_log.comp (measurable_const.add measurable_id)).div_const _

private lemma zero_le_hypergeometric0F1_one {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (Complex.hypergeometric0F1 (1 : ℂ) (z : ℂ)).re := by
  have hsum := Complex.hasSum_hypergeometric0F1_ofReal (b := (1 : ℝ)) (fun n ↦ by positivity) z
  rw [Complex.ofReal_one] at hsum
  exact hsum.tsum_eq ▸ tsum_nonneg fun n ↦ by simp only [ascPochhammer_eval_one]; positivity

private lemma multinomial_cast_eq {K i : ℕ} {idx : Fin K → ℕ}
    (hidx : idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i) :
    (Nat.multinomial Finset.univ idx : ℝ) =
      (i.factorial : ℝ) * (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹ := by
  have hnat : (∏ k : Fin K, ((idx k).factorial : ℝ)) *
      (Nat.multinomial Finset.univ idx : ℝ) = (i.factorial : ℝ) := by
    exact_mod_cast (Finset.mem_piAntidiag.mp hidx).1 ▸ Nat.multinomial_spec Finset.univ idx
  have hne : (∏ k : Fin K, ((idx k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (idx k).factorial_ne_zero
  rw [← hnat]; field_simp [hne]

private lemma integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hm : Measurable f) (hnn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤) : Integrable f μ :=
  ⟨hm.aestronglyMeasurable, by
    rwa [hasFiniteIntegral_iff_norm,
      lintegral_congr_ae (hnn.mono fun x hx ↦ by rw [Real.norm_of_nonneg hx])]⟩

private lemma integrable_besselExpCondPDFReal_mul_logb_pow {c w t : ℝ}
    (hw : 0 < w) (hc : 0 ≤ c) (ht : 0 ≤ t) (m : ℕ) :
    Integrable (fun u : ℝ ↦
      besselExpCondPDFReal c w t u * (if 0 ≤ u then (Real.logb 2 (1 + u)) ^ m else 0)) := by
  let s : ℝ := (2 * w)⁻¹; have hs_pos : 0 < s := by positivity
  have hs_lt : s < w⁻¹ := by dsimp only [s]; rw [inv_lt_inv₀ (by positivity) hw]; linarith
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (s * u) * besselExpCondPDFReal c w t u) :=
    integrable_of_lintegral_ofReal_lt_top
      ((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (s * u)).mul
        (measurable_besselExpCondPDFReal c w t))
      (Filter.Eventually.of_forall fun u ↦
        mul_nonneg (Real.exp_pos _).le (besselExpCondPDFReal_nonneg hw hc ht u))
      ((lintegral_exp_mul_besselExpCondPDFReal hw hc ht hs_lt) ▸ ENNReal.ofReal_lt_top)
  let C : ℝ := ((Real.log 2)⁻¹ / s) ^ m * (m.factorial : ℝ)
  refine Integrable.mono' (hint_exp.const_mul C) ((measurable_besselExpCondPDFReal c w t).mul
    (Measurable.ite measurableSet_Ici (measurable_logb_one_add.pow_const m)
      measurable_const)).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : 0 ≤ u
  · have hlog_nn : 0 ≤ Real.logb 2 (1 + u) := Real.logb_nonneg one_lt_two (by linarith)
    have hC_eq : ((Real.log 2)⁻¹ * u) ^ m = C * ((s * u) ^ m / (m.factorial : ℝ)) := by
      dsimp only [C]; rw [mul_pow, div_pow, mul_pow]
      field_simp [hs_pos.ne', (Real.log_pos one_lt_two).ne',
        Nat.cast_ne_zero.mpr m.factorial_ne_zero]
    rw [ite_eq_left hu, Real.norm_of_nonneg
      (mul_nonneg (besselExpCondPDFReal_nonneg hw hc ht u) (pow_nonneg hlog_nn m))]
    refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hlog_nn
      ((roundMutualInfo_def u).symm ▸ roundMutualInfo_le_inv_log_mul hu) m).trans
      (hC_eq.symm ▸ mul_le_mul_of_nonneg_left
        (Real.pow_div_factorial_le_exp _ (mul_nonneg hs_pos.le hu) m) (by positivity)))
      (besselExpCondPDFReal_nonneg hw hc ht u)).trans_eq (by ring)
  · rw [ite_eq_right hu, mul_zero, norm_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Real.exp_pos _).le (besselExpCondPDFReal_nonneg hw hc ht u))

private lemma integrableOn_logb_pow_mul_exp_hypergeometric {c w t : ℝ}
    (hw : 0 < w) (hc : 0 ≤ c) (ht : 0 ≤ t) (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (Real.logb 2 (1 + x)) ^ m * Real.exp (-x / w) *
      (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re) (Set.Ioi 0) := by
  refine IntegrableOn.congr_fun
    (((integrable_besselExpCondPDFReal_mul_logb_pow hw hc ht m).integrableOn
      (s := Set.Ioi 0)).const_mul (w * Real.exp (c * t))) (fun x hx ↦ ?_) measurableSet_Ioi
  rw [ite_eq_left hx.le, besselExpCondPDFReal_of_nonneg c w t hx.le,
    show -c * t - x / w = -(c * t) + (-x / w) by ring, Real.exp_add]
  have he : Real.exp (c * t) * Real.exp (-(c * t)) = 1 := by rw [← Real.exp_add]; simp
  calc _ = (w * (1 / w)) * (Real.exp (c * t) * Real.exp (-(c * t))) *
      ((Real.logb 2 (1 + x)) ^ m * Real.exp (-x / w) *
        (Complex.hypergeometric0F1 (1 : ℂ) ((c * t * x / w : ℝ) : ℂ)).re) := by ring
    _ = _ := by rw [mul_one_div_cancel hw.ne', he, one_mul, one_mul]

private def laplaceInner (w c : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (Real.logb 2 (1 + w * y)) ^ m *
    (Complex.hypergeometric0F1 (1 : ℂ) ((c * y * t : ℝ) : ℂ)).re

private def beaulieuInner {K : ℕ} (σ lam P noise : Fin K → ℝ) (k : Fin K) (m : ℕ)
    (t : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (Real.logb 2 (1 + x)) ^ m *
    Real.exp (-x / condScaleWeight σ lam P noise k) *
    (Complex.hypergeometric0F1 (1 : ℂ) (((x * lam k ^ 2 * t) /
      (snrMean P noise σ k * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re

private lemma lintegral_besselExpCondPDFReal_mul_logb_pow_eq {c w t : ℝ}
    (hw : 0 < w) (hc : 0 ≤ c) (ht : 0 ≤ t) (m : ℕ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (besselExpCondPDFReal c w t u) *
        ENNReal.ofReal (if 0 ≤ u then (Real.logb 2 (1 + u)) ^ m else 0) =
      ENNReal.ofReal (Real.exp (-c * t) * laplaceInner w c m t) := by
  let f : ℝ → ℝ := fun u ↦
    besselExpCondPDFReal c w t u * (if 0 ≤ u then (Real.logb 2 (1 + u)) ^ m else 0)
  have hf_nn : ∀ u : ℝ, 0 ≤ f u := fun u ↦ by
    dsimp only [f]; by_cases hu : 0 ≤ u
    · exact (ite_eq_left hu).symm ▸ mul_nonneg (besselExpCondPDFReal_nonneg hw hc ht u)
        (pow_nonneg (Real.logb_nonneg one_lt_two (by linarith)) m)
    · rw [ite_eq_right hu, mul_zero]
  have hf_int := integrable_besselExpCondPDFReal_mul_logb_pow hw hc ht m
  simp_rw [← ENNReal.ofReal_mul (besselExpCondPDFReal_nonneg hw hc ht _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nn)]
  congr 1
  have hIoi : ∫ u : ℝ, f u = ∫ u in Set.Ioi (0 : ℝ), f u := by
    rw [← integral_add_compl measurableSet_Ici hf_int,
      setIntegral_eq_zero_of_forall_eq_zero (t := (Set.Ici (0 : ℝ))ᶜ) (f := f)
        fun u hu ↦ by dsimp only [f]; rw [ite_eq_right (by simpa using hu), mul_zero], add_zero]
    exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  let g : ℝ → ℝ := fun y ↦ Real.exp (-c * t) * (Real.exp (-y) * (Real.logb 2 (1 + w * y)) ^ m *
    (Complex.hypergeometric0F1 (1 : ℂ) ((c * y * t : ℝ) : ℂ)).re)
  have hg_eq : ∀ u ∈ Set.Ioi (0 : ℝ), f u = (1 / w) * g (u / w) := fun u hu ↦ by
    dsimp only [f, g]
    rw [ite_eq_left hu.le, besselExpCondPDFReal_of_nonneg c w t hu.le,
      show -c * t - u / w = -c * t + -(u / w) by ring, Real.exp_add,
      show c * t * u / w = c * (u / w) * t by ring, mul_div_cancel₀ u hw.ne']; ring
  rw [hIoi, setIntegral_congr_fun measurableSet_Ioi hg_eq,
    Quadrature.integral_Ioi_comp_div hw g, integral_const_mul, laplaceInner]

private lemma beaulieu_inner_integral_eq {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (m : ℕ) (k : Fin K) (t : ℝ) :
    laplaceInner (condScaleWeight σ lam P noise k) (lam k ^ 2 / (1 - lam k ^ 2)) m t =
      (condScaleWeight σ lam P noise k)⁻¹ * beaulieuInner σ lam P noise k m t := by
  have hw := condScaleWeight_pos hσ hlam hP hN k
  dsimp only [laplaceInner, beaulieuInner]
  rw [← Quadrature.integral_Ioi_comp_div hw (fun y : ℝ ↦
      Real.exp (-y) * (Real.logb 2 (1 + condScaleWeight σ lam P noise k * y)) ^ m *
        (Complex.hypergeometric0F1 (1 : ℂ)
          (((lam k ^ 2 / (1 - lam k ^ 2)) * y * t : ℝ) : ℂ)).re),
    ← one_div, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have harg : (lam k ^ 2 / (1 - lam k ^ 2)) * (x / condScaleWeight σ lam P noise k) * t =
      (x * lam k ^ 2 * t) / (snrMean P noise σ k * (1 - lam k ^ 2) ^ 2) := by
    rw [condScaleWeight_apply]
    field_simp [(one_sub_sq_pos (hlam k)).ne', (snrMean_pos hσ hP hN k).ne']
  rw [mul_div_cancel₀ x hw.ne', harg, ← neg_div]; ring

/-- Exact PDF integral formula for the `i`-th moment `ℳ(i)` (Appendix A, Eq. `\ref{eqn_mom_exp}`).
-/
theorem accumMutualInfoMoment_eq_integral_pdf {K : ℕ} (σ lam P noise : Fin K → ℝ) (i : ℕ) :
    accumMutualInfoMoment K σ lam P noise i =
      ∫ x : Fin K → ℝ,
        (accumMutualInfo x) ^ i * ProbabilityTheory.corrExpPDFReal (snrMean P noise σ) lam x := by
  rw [accumMutualInfoMoment_def, snrLaw_def, corrExpMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_corrExpPDF _ _)
      (Filter.Eventually.of_forall fun _ ↦ by rw [corrExpPDF_def]; exact ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, corrExpPDF_def,
    ENNReal.toReal_ofReal (corrExpPDFReal_nonneg _ _ _), mul_comm]

private lemma accumMutualInfo_pow_eq_multinomial {K : ℕ} {x : Fin K → ℝ}
    (hx : ∀ k, 0 ≤ x k) (i : ℕ) :
    (accumMutualInfo x) ^ i =
      ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
        (Nat.multinomial Finset.univ idx : ℝ) *
          ∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (idx k) else 0 := by
  rw [accumMutualInfo_def, Finset.sum_pow_eq_sum_piAntidiag]
  exact Finset.sum_congr rfl fun idx _ ↦ congrArg _
    (Finset.prod_congr rfl fun k _ ↦ by rw [ite_eq_left (hx k)])

private lemma integrable_prod_logb_pow {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) {idx : Fin K → ℕ}
    (hidx : idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i) :
    Integrable (fun x : Fin K → ℝ ↦
      ∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (idx k) else 0)
      (snrLaw K σ lam P noise) := by
  refine Integrable.mono' (integrable_accumMutualInfo_pow hσ hlam hP hN i)
    (Finset.measurable_prod _ fun k _ ↦ (Measurable.ite measurableSet_Ici
      (measurable_logb_one_add.pow_const _) measurable_const).comp
      (measurable_pi_apply k)).aestronglyMeasurable ?_
  rw [snrLaw_def]
  filter_upwards [ae_nonneg_corrExpMeasure (snrMean P noise σ) lam] with x hx
  have hx0 : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  have hprod_nn : ∀ j : Fin K → ℕ,
      0 ≤ ∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (j k) else 0 := fun j ↦
    Finset.prod_nonneg fun k _ ↦ by
      rw [ite_eq_left (hx0 k)]
      exact pow_nonneg (Real.logb_nonneg one_lt_two (by linarith [hx0 k])) _
  rw [Real.norm_of_nonneg (hprod_nn idx), accumMutualInfo_pow_eq_multinomial hx0 i]
  exact (le_mul_of_one_le_left (hprod_nn idx)
    (by exact_mod_cast Nat.multinomial_pos Finset.univ idx)).trans
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hprod_nn j)) hidx)

private lemma accumMutualInfoMoment_eq_multinomial_sum {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) :
    accumMutualInfoMoment K σ lam P noise i =
      ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
        (Nat.multinomial Finset.univ idx : ℝ) *
          ∫ x : Fin K → ℝ,
            (∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (idx k) else 0)
              ∂(snrLaw K σ lam P noise) := by
  rw [accumMutualInfoMoment_def]
  have hae : (fun x : Fin K → ℝ ↦ (accumMutualInfo x) ^ i) =ᵐ[snrLaw K σ lam P noise]
      fun x ↦ ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
        (Nat.multinomial Finset.univ idx : ℝ) *
          ∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (idx k) else 0 :=
    (snrLaw_def K σ lam P noise).symm ▸
      (ae_nonneg_corrExpMeasure (snrMean P noise σ) lam).mono fun _ hx ↦
        accumMutualInfo_pow_eq_multinomial (fun k ↦ (hx k).le) i
  rw [integral_congr_ae hae, integral_finsetSum _ fun idx hidx ↦
    (integrable_prod_logb_pow hσ hlam hP hN i hidx).const_mul _]
  exact Finset.sum_congr rfl fun idx _ ↦ integral_const_mul _ _

private lemma prod_logb_pow_integral_eq_laplace {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (idx : Fin K → ℕ)
    (hint : Integrable (fun x : Fin K → ℝ ↦
      ∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (idx k) else 0)
      (snrLaw K σ lam P noise)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 + totalCorrStrength lam) * t) *
        ∏ k : Fin K, laplaceInner (condScaleWeight σ lam P noise k)
          (lam k ^ 2 / (1 - lam k ^ 2)) (idx k) t) (Set.Ioi 0) ∧
      (∫ x : Fin K → ℝ, (∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (idx k) else 0)
          ∂(snrLaw K σ lam P noise)) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + totalCorrStrength lam) * t) *
          ∏ k : Fin K, laplaceInner (condScaleWeight σ lam P noise k)
            (lam k ^ 2 / (1 - lam k ^ 2)) (idx k) t := by
  let c : Fin K → ℝ := fun k ↦ lam k ^ 2 / (1 - lam k ^ 2)
  let w : Fin K → ℝ := condScaleWeight σ lam P noise
  let g : Fin K → ℝ → ℝ := fun k u ↦ if 0 ≤ u then (Real.logb 2 (1 + u)) ^ (idx k) else 0
  let G : Fin K → ℝ → ℝ≥0∞ := fun k u ↦ ENNReal.ofReal (g k u)
  have hw : ∀ k, 0 < w k := condScaleWeight_pos hσ hlam hP hN
  have hc : ∀ k, 0 ≤ c k := fun k ↦ div_nonneg (sq_nonneg _) (one_sub_sq_pos (hlam k)).le
  have hg_nn : ∀ k u, 0 ≤ g k u := fun k u ↦ by
    dsimp only [g]; by_cases hu : 0 ≤ u
    · exact (ite_eq_left hu).symm ▸ pow_nonneg (Real.logb_nonneg one_lt_two (by linarith)) _
    · rw [ite_eq_right hu]
  have hprod_nn : ∀ x : Fin K → ℝ, 0 ≤ ∏ k : Fin K, g k (x k) :=
    fun x ↦ Finset.prod_nonneg fun k _ ↦ hg_nn k (x k)
  have hof_prod : ∀ x : Fin K → ℝ,
      ENNReal.ofReal (∏ k : Fin K, g k (x k)) = ∏ k : Fin K, G k (x k) :=
    fun x ↦ ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hg_nn k (x k)
  have hinnerH_nn : ∀ k t, 0 ≤ t → 0 ≤ laplaceInner (w k) (c k) (idx k) t := fun k t ht ↦
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (Real.logb_nonneg one_lt_two (by linarith [mul_nonneg (hw k).le hy.le])) _))
      (zero_le_hypergeometric0F1_one (mul_nonneg (mul_nonneg (hc k) hy.le) ht))
  let outerF : ℝ → ℝ := fun t ↦
    Real.exp (-(1 + totalCorrStrength lam) * t) * ∏ k : Fin K, laplaceInner (w k) (c k) (idx k) t
  have hlint_eq :
      ENNReal.ofReal (∫ x : Fin K → ℝ, ∏ k : Fin K, g k (x k) ∂(snrLaw K σ lam P noise)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (outerF t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hprod_nn),
      lintegral_congr hof_prod, snrLaw_def, lintegral_corrExpMeasure_prod_eq (snrMean_pos hσ hP hN)
        hlam fun k ↦ (Measurable.ite measurableSet_Ici
          (measurable_logb_one_add.pow_const _) measurable_const).ennreal_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp_rw [← condScaleWeight_apply σ lam P noise]
    rw [Finset.prod_congr rfl fun k _ ↦
        lintegral_besselExpCondPDFReal_mul_logb_pow_eq (hw k) (hc k) ht.le (idx k),
      ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦
        mul_nonneg (Real.exp_pos _).le (hinnerH_nn k t ht.le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [c]; rw [totalCorrStrength_def]
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
  have hmeas_outerF : Measurable outerF :=
    (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-(1 + totalCorrStrength lam) * t)).mul
      (Finset.measurable_prod _ fun k _ ↦ ((Measurable.mul (Measurable.mul (by fun_prop)
        ((measurable_logb_one_add.comp (measurable_const.mul measurable_snd)).pow_const _))
        (Complex.continuous_re.comp (continuous_hypergeometric0F1_one.comp
          (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            c k * p.2 * p.1)))).measurable).stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Set.Ioi (0 : ℝ)))).measurable)
  have hnn_outerF : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ outerF t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun k _ ↦ hinnerH_nn k t ht.le)
  have hint_outerF : IntegrableOn outerF (Set.Ioi 0) :=
    integrable_of_lintegral_ofReal_lt_top hmeas_outerF hnn_outerF (hlint_eq ▸ ENNReal.ofReal_lt_top)
  have hof := hlint_eq ▸ ofReal_integral_eq_lintegral_ofReal hint_outerF hnn_outerF
  exact ⟨hint_outerF, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hprod_nn)
    (integral_nonneg_of_ae hnn_outerF)).mp hof.symm⟩

private lemma prod_logb_pow_integral_eq_beaulieu {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) {idx : Fin K → ℕ}
    (hidx : idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(1 + totalCorrStrength lam) * t) *
        ∏ k : Fin K, beaulieuInner σ lam P noise k (idx k) t) (Set.Ioi 0) ∧
      (∫ x : Fin K → ℝ, (∏ k : Fin K, if 0 ≤ x k then (Real.logb 2 (1 + x k)) ^ (idx k) else 0)
          ∂(snrLaw K σ lam P noise)) =
        (∏ k : Fin K, (condScaleWeight σ lam P noise k)⁻¹) *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + totalCorrStrength lam) * t) *
            ∏ k : Fin K, beaulieuInner σ lam P noise k (idx k) t := by
  obtain ⟨hint_lap, heq_lap⟩ := prod_logb_pow_integral_eq_laplace hσ hlam hP hN idx
    (integrable_prod_logb_pow hσ hlam hP hN i hidx)
  have hprod_eq : ∀ t : ℝ, (∏ k : Fin K, condScaleWeight σ lam P noise k) *
      ∏ k : Fin K, laplaceInner (condScaleWeight σ lam P noise k)
        (lam k ^ 2 / (1 - lam k ^ 2)) (idx k) t =
      ∏ k : Fin K, beaulieuInner σ lam P noise k (idx k) t := fun t ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [beaulieu_inner_integral_eq hσ hlam hP hN (idx k) k t,
        mul_inv_cancel_left₀ (condScaleWeight_pos hσ hlam hP hN k).ne']
  refine ⟨IntegrableOn.congr_fun (hint_lap.const_mul (∏ k : Fin K, condScaleWeight σ lam P noise k))
    (fun t _ ↦ by rw [mul_left_comm, hprod_eq t]) measurableSet_Ioi, heq_lap.trans ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [Finset.prod_congr rfl fun k _ ↦ beaulieu_inner_integral_eq hσ hlam hP hN (idx k) k t,
      Finset.prod_mul_distrib]; ring

/-- Multinomial Beaulieu integral representation of `ℳ(i)` before coordinate rescaling
(Appendix A, Eq. `\ref{eqn_fur_mom}`). -/
theorem accumMutualInfoMoment_eq_multinomial_beaulieu {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) :
    accumMutualInfoMoment K σ lam P noise i =
      (∏ k : Fin K, (condScaleWeight σ lam P noise k)⁻¹) *
        ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
          ((i.factorial : ℝ) * (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹) *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + totalCorrStrength lam) * t) *
              ∏ k : Fin K, ∫ x in Set.Ioi (0 : ℝ), (Real.logb 2 (1 + x)) ^ (idx k) *
                Real.exp (-x / condScaleWeight σ lam P noise k) *
                (Complex.hypergeometric0F1 (1 : ℂ) (((x * lam k ^ 2 * t) /
                  (snrMean P noise σ k * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re := by
  rw [accumMutualInfoMoment_eq_multinomial_sum hσ hlam hP hN i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  have heq := (prod_logb_pow_integral_eq_beaulieu hσ hlam hP hN i hidx).2
  dsimp only [beaulieuInner] at heq; rw [heq, multinomial_cast_eq hidx]; ring

/-- Beaulieu joint-integral formula for the `i`-th moment `ℳ(i)`
(Appendix A, Eq. `\ref{eqn_m_i_org}`). -/
theorem accumMutualInfoMoment_eq_beaulieu_integral {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) :
    accumMutualInfoMoment K σ lam P noise i =
      (∏ k : Fin K, (condScaleWeight σ lam P noise k)⁻¹) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + totalCorrStrength lam) * t) *
          ∫ x in Set.univ.pi (fun _ : Fin K ↦ Set.Ioi (0 : ℝ)),
            (accumMutualInfo x) ^ i *
              ∏ k : Fin K,
                Real.exp (-x k / condScaleWeight σ lam P noise k) *
                  (Complex.hypergeometric0F1 (1 : ℂ) (((x k * lam k ^ 2 * t) /
                    (snrMean P noise σ k * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re := by
  rw [accumMutualInfoMoment_eq_multinomial_beaulieu hσ hlam hP hN i]; congr 1
  let kern : Fin K → ℝ → ℝ → ℝ := fun k t x ↦
    Real.exp (-x / condScaleWeight σ lam P noise k) * (Complex.hypergeometric0F1 (1 : ℂ)
      (((x * lam k ^ 2 * t) / (snrMean P noise σ k * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re
  change (∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
    ((i.factorial : ℝ) * (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 + totalCorrStrength lam) * t) *
        ∏ k : Fin K, beaulieuInner σ lam P noise k (idx k) t) = _
  rw [Finset.sum_congr rfl fun idx _ ↦ (integral_const_mul _ _).symm,
    ← integral_finsetSum _ fun idx hidx ↦
      (prod_logb_pow_integral_eq_beaulieu hσ hlam hP hN i hidx).1.const_mul _]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hpi_eq : (volume : Measure (Fin K → ℝ)).restrict (Set.univ.pi (fun _ ↦ Set.Ioi 0)) =
      Measure.pi (fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  let fTerm : (Fin K → ℕ) → (Fin K → ℝ) → ℝ := fun idx x ↦
    (Nat.multinomial Finset.univ idx : ℝ) *
      ∏ k : Fin K, (Real.logb 2 (1 + x k)) ^ (idx k) * kern k t (x k)
  have hint_x : ∀ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
      IntegrableOn (fTerm idx) (Set.univ.pi (fun _ : Fin K ↦ Set.Ioi (0 : ℝ))) := fun idx _ ↦ by
    rw [IntegrableOn, hpi_eq]
    have hfac : ∀ k : Fin K, Integrable (fun x : ℝ ↦ (Real.logb 2 (1 + x)) ^ (idx k) * kern k t x)
        ((volume : Measure ℝ).restrict (Set.Ioi 0)) := fun k ↦
      (integrableOn_logb_pow_mul_exp_hypergeometric (condScaleWeight_pos hσ hlam hP hN k)
        (div_nonneg (sq_nonneg (lam k)) (one_sub_sq_pos (hlam k)).le) ht.le (idx k)).congr_fun
        (fun x _ ↦ by
          dsimp only [kern]; rw [condScaleWeight_apply, mul_assoc]; congr 2; congr 1
          field_simp [(one_sub_sq_pos (hlam k)).ne', (snrMean_pos hσ hP hN k).ne'])
        measurableSet_Ioi
    exact (Integrable.fintype_prod hfac).const_mul _
  have hpull : (∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
        ((i.factorial : ℝ) * (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹) *
          (Real.exp (-(1 + totalCorrStrength lam) * t) *
            ∏ k : Fin K, beaulieuInner σ lam P noise k (idx k) t)) =
      Real.exp (-(1 + totalCorrStrength lam) * t) *
        ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
          ∫ x in Set.univ.pi (fun _ : Fin K ↦ Set.Ioi (0 : ℝ)), fTerm idx x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    dsimp only [fTerm, kern, beaulieuInner]; simp_rw [mul_assoc]
    rw [← mul_assoc, ← multinomial_cast_eq hidx, hpi_eq, integral_const_mul,
      ← integral_fintype_prod_eq_prod
        (μ := fun _ : Fin K ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))]; ring
  rw [hpull, ← integral_finsetSum _ hint_x]; congr 1
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x _ ↦ ?_
  dsimp only [fTerm, kern]; simp_rw [Finset.prod_mul_distrib, ← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, accumMutualInfo_def, Finset.sum_pow_eq_sum_piAntidiag]

/-- Exact multinomial–Laplace moment representation of `ℳ(i)`
(Appendix A, Eq. `\ref{eqn:fur_mom_fur}`). -/
theorem accumMutualInfoMoment_eq_multinomial_laplace {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) :
    accumMutualInfoMoment K σ lam P noise i =
      ((i.factorial : ℝ) / (1 + totalCorrStrength lam)) *
        ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
          (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
              ∏ k : Fin K, ∫ y in Set.Ioi (0 : ℝ),
                Real.exp (-y) *
                  (Real.logb 2 (1 + condScaleWeight σ lam P noise k * y)) ^ (idx k) *
                  (Complex.hypergeometric0F1 (1 : ℂ)
                    ((lauricellaArg lam k * y * t : ℝ) : ℂ)).re := by
  rw [accumMutualInfoMoment_eq_multinomial_sum hσ hlam hP hN i, Finset.mul_sum]
  have hS_pos := one_add_totalCorrStrength_pos hlam
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  let F : ℝ → ℝ := fun t ↦ Real.exp (-(1 + totalCorrStrength lam) * t) *
    ∏ k : Fin K, laplaceInner (condScaleWeight σ lam P noise k)
      (lam k ^ 2 / (1 - lam k ^ 2)) (idx k) t
  have hF_eq : ∫ t in Set.Ioi (0 : ℝ), F t = (1 + totalCorrStrength lam)⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * ∏ k : Fin K,
        laplaceInner (condScaleWeight σ lam P noise k) (lauricellaArg lam k) (idx k) s := by
    rw [← Quadrature.integral_Ioi_comp_div hS_pos F, integral_const_mul, one_div]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_)
    dsimp only [F]
    rw [show -(1 + totalCorrStrength lam) * (s / (1 + totalCorrStrength lam)) = -s by
      field_simp [hS_pos.ne']]
    refine congrArg (Real.exp (-s) * ·) (Finset.prod_congr rfl fun k _ ↦
      setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
        rw [show (lam k ^ 2 / (1 - lam k ^ 2)) * y * (s / (1 + totalCorrStrength lam)) =
          lauricellaArg lam k * y * s by rw [lauricellaArg_apply]; ring])
  rw [(prod_logb_pow_integral_eq_laplace hσ hlam hP hN idx
    (integrable_prod_logb_pow hσ hlam hP hN i hidx)).2]
  change (Nat.multinomial Finset.univ idx : ℝ) * ∫ t in Set.Ioi (0 : ℝ), F t = _
  rw [multinomial_cast_eq hidx, hF_eq]; dsimp only [laplaceInner]; ring

end MomentDerivation

/-! ### 3. Lauricella Laplace Integral, Gauss–Laguerre Approximation, and Exact Checks -/

section QuadratureAndSpecialCases

/-- Laplace transform of `∏ l, ₀F₁(; 1; a_l z)` in terms of Lauricella's `Ψ₂^(K)`
(Appendix A, Eq. `\ref{eqn_use_int}`). -/
theorem prod_hypergeometric0F1_laplace_eq_lauricellaPsi2 {K : ℕ} (a : Fin K → ℝ) :
    ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) *
        ∏ l : Fin K, (Complex.hypergeometric0F1 (1 : ℂ) ((a l * z : ℝ) : ℂ)).re =
      Hypergeometric.lauricellaPsi2 1 (fun _ ↦ 1) a :=
  Hypergeometric.integral_Ioi_exp_neg_mul_prod_hypergeometric0F1_eq_lauricellaPsi2 a

/-- `N_Q`-point Gauss–Laguerre quadrature approximation to the `i`-th moment `ℳ(i)` of
accumulated mutual information (Section III-B, Eq. `\ref{eqn_M_fin_sec}`). -/
def gaussLaguerreMomentApprox (K NQ : ℕ) (σ lam P noise : Fin K → ℝ) (i : ℕ) : ℝ :=
  ((i.factorial : ℝ) / (1 + totalCorrStrength lam)) *
    ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
      (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹ * ∑ q : Fin K → Fin NQ,
        (∏ k : Fin K, Quadrature.gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) NQ (q k) *
          (Real.logb 2 (1 + condScaleWeight σ lam P noise k *
            Quadrature.gaussLaguerreNode 0 NQ (q k))) ^ (idx k)) *
          Hypergeometric.lauricellaPsi2 1 (fun _ ↦ 1)
            (fun k ↦ lauricellaArg lam k * Quadrature.gaussLaguerreNode 0 NQ (q k))

/-- Definitional unfolding of `gaussLaguerreMomentApprox`. -/
theorem gaussLaguerreMomentApprox_def (K NQ : ℕ) (σ lam P noise : Fin K → ℝ) (i : ℕ) :
    gaussLaguerreMomentApprox K NQ σ lam P noise i =
      ((i.factorial : ℝ) / (1 + totalCorrStrength lam)) *
        ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
          (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹ * ∑ q : Fin K → Fin NQ,
            (∏ k : Fin K, Quadrature.gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) NQ (q k) *
              (Real.logb 2 (1 + condScaleWeight σ lam P noise k *
                Quadrature.gaussLaguerreNode 0 NQ (q k))) ^ (idx k)) *
              Hypergeometric.lauricellaPsi2 1 (fun _ ↦ 1)
                (fun k ↦ lauricellaArg lam k * Quadrature.gaussLaguerreNode 0 NQ (q k)) := by rfl

/-- Equivalence between the quadrature-substituted Laplace integral in Eq. `\ref{eqn_mom_app_gauss}`
and the closed-form Lauricella `Ψ₂^(K)` formula `gaussLaguerreMomentApprox` in
Eq. `\ref{eqn_M_fin_sec}`. -/
theorem gaussLaguerreMomentApprox_eq_quad_laplace (K NQ : ℕ) (σ lam P noise : Fin K → ℝ)
    (i : ℕ) :
    gaussLaguerreMomentApprox K NQ σ lam P noise i =
      ((i.factorial : ℝ) / (1 + totalCorrStrength lam)) *
        ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) i,
          (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
              ∏ k : Fin K, ∑ q : Fin NQ,
                Quadrature.gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) NQ q *
                  (Real.logb 2 (1 + condScaleWeight σ lam P noise k *
                    Quadrature.gaussLaguerreNode 0 NQ q)) ^ (idx k) *
                  (Complex.hypergeometric0F1 (1 : ℂ) ((lauricellaArg lam k *
                    Quadrature.gaussLaguerreNode 0 NQ q * t : ℝ) : ℂ)).re := by
  rw [gaussLaguerreMomentApprox_def]; congr 1
  refine Finset.sum_congr rfl fun idx _ ↦ congrArg _ ?_
  let c : Fin K → Fin NQ → ℝ := fun k q ↦ Quadrature.gaussLaguerreWeight 0
    (neg_lt_zero.mpr one_pos) NQ q * (Real.logb 2 (1 + condScaleWeight σ lam P noise k *
      Quadrature.gaussLaguerreNode 0 NQ q)) ^ (idx k)
  let h : Fin K → Fin NQ → ℝ → ℝ := fun k q t ↦ (Complex.hypergeometric0F1 (1 : ℂ)
    ((lauricellaArg lam k * Quadrature.gaussLaguerreNode 0 NQ q * t : ℝ) : ℂ)).re
  have hcongr (t : ℝ) : Real.exp (-t) * ∏ k : Fin K, ∑ q : Fin NQ, c k q * h k q t =
      ∑ q : Fin K → Fin NQ, (∏ k : Fin K, c k (q k)) *
        (Real.exp (-t) * ∏ k : Fin K, h k (q k) t) := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [Finset.prod_mul_distrib]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hcongr t,
    integral_finsetSum Finset.univ fun q _ ↦
      (Hypergeometric.integrableOn_exp_neg_mul_prod_hypergeometric0F1
        (fun k ↦ lauricellaArg lam k * Quadrature.gaussLaguerreNode 0 NQ (q k))).const_mul _]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [integral_const_mul, prod_hypergeometric0F1_laplace_eq_lauricellaPsi2]

/-- Exact `i = 0` check on the multinomial–Laplace representation of Eq. `\ref{eqn:fur_mom_fur}`:
for every `K : ℕ` and valid correlation vector `|lam k| < 1`, the `i = 0` Laplace expression
evaluates identically to `1`. -/
theorem accumMutualInfoMoment_zero_laplace_eq_one {K : ℕ} (σ : Fin K → ℝ)
    {lam : Fin K → ℝ} (hlam : ∀ k, |lam k| < 1) (P noise : Fin K → ℝ) :
    (((0 : ℕ).factorial : ℝ) / (1 + totalCorrStrength lam)) *
      ∑ idx ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) 0,
        (∏ k : Fin K, ((idx k).factorial : ℝ))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) *
            ∏ k : Fin K, ∫ y in Set.Ioi (0 : ℝ),
              Real.exp (-y) *
                (Real.logb 2 (1 + condScaleWeight σ lam P noise k * y)) ^ (idx k) *
                (Complex.hypergeometric0F1 (1 : ℂ)
                  ((lauricellaArg lam k * y * t : ℝ) : ℂ)).re = 1 := by
  have hS_pos := one_add_totalCorrStrength_pos hlam
  rw [Finset.piAntidiag_zero, Finset.sum_singleton]
  simp only [Nat.factorial_zero, Nat.cast_one, Pi.zero_apply, Finset.prod_const_one, inv_one,
    one_mul, pow_zero, mul_one]
  have hinner : ∀ t : ℝ, ∀ k : Fin K, ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) *
      (Complex.hypergeometric0F1 (1 : ℂ) ((lauricellaArg lam k * y * t : ℝ) : ℂ)).re =
      Real.exp (lauricellaArg lam k * t) := fun t k ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ show Real.exp (-y) * _ =
        Real.exp (-y) * ∏ _l : Fin 1, (Complex.hypergeometric0F1 (1 : ℂ)
          ((![lauricellaArg lam k * t] _l * y : ℝ) : ℂ)).re by
        simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; ring_nf),
      prod_hypergeometric0F1_laplace_eq_lauricellaPsi2 ![lauricellaArg lam k * t],
      show (fun _ : Fin 1 ↦ (1 : ℝ)) = ![1] from by ext j; fin_cases j; rfl,
      Hypergeometric.lauricellaPsi2_finOne_one_one]
  have heq : (fun t : ℝ ↦ Real.exp (-t) * ∏ k : Fin K, ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) *
        (Complex.hypergeometric0F1 (1 : ℂ) ((lauricellaArg lam k * y * t : ℝ) : ℂ)).re) =
      fun t : ℝ ↦ Real.exp (-((1 + totalCorrStrength lam)⁻¹ * t)) := by
    ext t; rw [Finset.prod_congr rfl fun k _ ↦ hinner t k, ← Real.exp_sum, ← Finset.sum_mul,
      ← Real.exp_add, ← one_sub_sum_lauricellaArg hlam]; congr 1; ring
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1)
    (r := (1 + totalCorrStrength lam)⁻¹) zero_lt_one (inv_pos.mpr hS_pos)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, one_div,
    inv_inv, mul_one] at hgam
  rw [heq, hgam, one_div, inv_mul_cancel₀ hS_pos.ne']

/-- Exact `i = 0` check for `gaussLaguerreMomentApprox`: under uncorrelated fading (`lam = 0`)
and any positive quadrature order `0 < NQ`, the approximation equals `1` identically. -/
theorem gaussLaguerreMomentApprox_zero_eq_one {K NQ : ℕ} (hNQ : 0 < NQ)
    (σ : Fin K → ℝ) {lam : Fin K → ℝ} (hlam : ∀ k, lam k = 0) (P noise : Fin K → ℝ) :
    gaussLaguerreMomentApprox K NQ σ lam P noise 0 = 1 := by
  rw [gaussLaguerreMomentApprox_def, Finset.piAntidiag_zero, Finset.sum_singleton]
  simp only [Nat.factorial_zero, Nat.cast_one, Pi.zero_apply, Finset.prod_const_one, inv_one,
    pow_zero, mul_one, totalCorrStrength_eq_zero_of hlam, add_zero, div_one,
    lauricellaArg_eq_zero_of hlam, zero_mul, show (fun _ : Fin K ↦ (0 : ℝ)) = 0 from rfl,
    Hypergeometric.lauricellaPsi2_zero, ← Fintype.prod_sum,
    Quadrature.sum_gaussLaguerreWeight_zero_eq_one hNQ, Finset.prod_const_one]

/-- Sharpness of the `lam = 0` hypothesis in `gaussLaguerreMomentApprox_zero_eq_one`:
at `K = 1`, `NQ = 1`, and `lam = ![1 / 2]`, the `i = 0` Gauss–Laguerre approximation equals
`(3 / 4) * Real.exp (1 / 4) < 1`. -/
theorem gaussLaguerreMomentApprox_zero_finOne_lt_one (σ P noise : Fin 1 → ℝ) :
    gaussLaguerreMomentApprox 1 1 σ ![1 / 2] P noise 0 = (3 / 4 : ℝ) * Real.exp (1 / 4) ∧
      gaussLaguerreMomentApprox 1 1 σ ![1 / 2] P noise 0 < 1 := by
  have heq : gaussLaguerreMomentApprox 1 1 σ ![1 / 2] P noise 0 =
      (3 / 4 : ℝ) * Real.exp (1 / 4) := by
    have htot : totalCorrStrength ![1 / 2] = 1 / 3 := by
      rw [totalCorrStrength_def, Fin.sum_univ_one]; norm_num
    have hpsi : Hypergeometric.lauricellaPsi2 1 (fun _ ↦ 1)
        (fun k : Fin 1 ↦ lauricellaArg ![1 / 2] k * Quadrature.gaussLaguerreNode 0 1 0) =
        Real.exp (1 / 4) := by
      rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) = ![1] from by ext k; fin_cases k; rfl,
        show (fun k : Fin 1 ↦ lauricellaArg ![1 / 2] k * Quadrature.gaussLaguerreNode 0 1 0) =
          ![1 / 4] from by
          ext k; fin_cases k
          change lauricellaArg ![1 / 2] 0 * Quadrature.gaussLaguerreNode 0 1 0 = 1 / 4
          rw [lauricellaArg_apply, htot, Quadrature.gaussLaguerre_witness_one.1]; norm_num,
        Hypergeometric.lauricellaPsi2_finOne_one_one]
    rw [gaussLaguerreMomentApprox_def, Finset.piAntidiag_zero, Finset.sum_singleton,
      Finset.sum_eq_single (0 : Fin 1 → Fin 1)
        (fun q _ hq ↦ absurd (Subsingleton.elim q 0) hq) (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp only [Nat.factorial_zero, Nat.cast_one, Pi.zero_apply, Finset.prod_const_one, inv_one,
      one_mul, pow_zero, mul_one, htot, hpsi, Quadrature.gaussLaguerre_witness_one.2.1]; norm_num
  have hexp : (3 / 4 : ℝ) < Real.exp (-1 / 4) := by
    linarith [Real.add_one_lt_exp (show (-1 / 4 : ℝ) ≠ 0 by norm_num)]
  exact ⟨heq, heq ▸ (mul_lt_mul_of_pos_right hexp (Real.exp_pos _)).trans_eq
    (by rw [← Real.exp_add]; norm_num)⟩

/-- `K = 1`, `lam = 0` specialization of `gaussLaguerreMomentApprox`: reduces to the 1D
`NQ`-point Gauss–Laguerre quadrature of `y ↦ (Real.logb 2 (1 + snrMean P noise σ 0 * y)) ^ i`. -/
theorem gaussLaguerreMomentApprox_finOne_zero_lam (NQ : ℕ) (σ P noise : Fin 1 → ℝ) (i : ℕ) :
    gaussLaguerreMomentApprox 1 NQ σ 0 P noise i =
      ∑ q : Fin NQ,
        Quadrature.gaussLaguerreWeight 0 (neg_lt_zero.mpr one_pos) NQ q *
          (Real.logb 2 (1 + snrMean P noise σ 0 * Quadrature.gaussLaguerreNode 0 NQ q)) ^ i := by
  rw [gaussLaguerreMomentApprox_def,
    show Finset.piAntidiag (Finset.univ : Finset (Fin 1)) i = {fun _ ↦ i} from by
      ext idx; simp only [Finset.mem_piAntidiag, Fin.sum_univ_one, Finset.mem_singleton]
      exact ⟨fun ⟨hi, _⟩ ↦ funext fun k ↦ Fin.eq_zero k ▸ hi,
        fun h ↦ ⟨congrFun h 0, fun k _ ↦ Finset.mem_univ k⟩⟩,
    Finset.sum_singleton]
  simp only [totalCorrStrength_zero, add_zero, div_one, Fin.prod_univ_one, condScaleWeight_apply,
    Pi.zero_apply, zero_pow two_ne_zero, sub_zero, mul_one, lauricellaArg_zero, zero_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr i.factorial_ne_zero), one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin NQ)) _ _ fun q ↦ ?_
  simp only [Equiv.funUnique_apply, Fin.eq_zero (default : Fin 1),
    show (fun _k : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, Hypergeometric.lauricellaPsi2_zero, mul_one]

/-- Exact `K = 1` reduction of `accumMutualInfoMoment` for arbitrary `|lam 0| < 1`:
independently of `lam 0`, `ℳ(i) = ∫ y in Ioi 0, exp (-y) * (log₂(1 + snrMean 0 * y)) ^ i`. -/
theorem accumMutualInfoMoment_finOne_eq_integral_exp {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) :
    accumMutualInfoMoment 1 σ lam P noise i =
      ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-y) * (Real.logb 2 (1 + snrMean P noise σ 0 * y)) ^ i := by
  rw [accumMutualInfoMoment_def]
  simp_rw [show ∀ x : Fin 1 → ℝ, (accumMutualInfo x) ^ i = (Real.logb 2 (1 + x 0)) ^ i from
    fun x ↦ by rw [accumMutualInfo_def, Fin.sum_univ_one]]
  have hmap := integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
    (measurable_logb_one_add.pow_const i).aestronglyMeasurable (μ := snrLaw 1 σ lam P noise)
  have hw_pos := snrMean_pos hσ hP hN 0
  rw [← hmap, map_coord_snrLaw hσ hlam hP hN 0,
    Quadrature.integral_expMeasure_eq_Ioi (inv_pos.mpr hw_pos)]
  refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans
    (Quadrature.integral_Ioi_comp_div hw_pos
      (fun y : ℝ ↦ Real.exp (-y) * (Real.logb 2 (1 + snrMean P noise σ 0 * y)) ^ i))
  rw [mul_div_cancel₀ u hw_pos.ne', one_div, div_eq_inv_mul u]; ring

end QuadratureAndSpecialCases

end Papers.arxiv_2209_14767

end
