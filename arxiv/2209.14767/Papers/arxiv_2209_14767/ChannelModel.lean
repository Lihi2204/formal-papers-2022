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

public import PaperLib.Probability.Distributions.CorrelatedRayleigh.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# HARQ-IR Channel Model, Performance Metrics, and Moments

This module formalizes Section II (System Model), Section III-A (Performance Metrics), the
moment definition and integrability of Section III-B, and the `M = 1, 2` correlation-independence
property of Section V-B of Zheng Shi, Haichuan Ding, Shaodan Ma, and Kam-Weng Tam,
*Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels* (`arXiv:2209.14767v1`,
`gamma_based_approximation.tex`).

## Main declarations

* `Papers.«arxiv-2209.14767».rayleighChannelLaw`, `Papers.«arxiv-2209.14767».snrMean`,
  `Papers.«arxiv-2209.14767».snrFromAmp`, `Papers.«arxiv-2209.14767».snrLaw`,
  `Papers.«arxiv-2209.14767».rayleighChannelLaw_map_snrFromAmp`,
  `Papers.«arxiv-2209.14767».map_coord_snrLaw`,
  `Papers.«arxiv-2209.14767».receivedSignal_snr_eq`:
  time-correlated Rayleigh fading amplitudes, received signal SNR, and correlated exponential SNR
  law on `Fin K → ℝ`.
* `Papers.«arxiv-2209.14767».timeCorrCoeff`,
  `Papers.«arxiv-2209.14767».timeCorrCoeff_eq_of_ne`,
  `Papers.«arxiv-2209.14767».timeCorrCoeff_self_eq_one`,
  `Papers.«arxiv-2209.14767».not_eqn_cor_fa_diag`:
  squared-amplitude time correlation `ρ_{k,l} = λ_k² λ_l²` for distinct rounds `k ≠ l`, together
  with the diagonal `k = l` counterexample (`ρ_{k,k} = 1 ≠ λ_k⁴`).
* `Papers.«arxiv-2209.14767».roundMutualInfo`, `Papers.«arxiv-2209.14767».accumMutualInfo`,
  `Papers.«arxiv-2209.14767».accumMutualInfoLaw`, `Papers.«arxiv-2209.14767».outageProb`,
  `Papers.«arxiv-2209.14767».avgTransmissions`, `Papers.«arxiv-2209.14767».ltat`,
  `Papers.«arxiv-2209.14767».isFeasibleRate`, `Papers.«arxiv-2209.14767».optimalLTAT`,
  `Papers.«arxiv-2209.14767».isFeasibleRate_zero`,
  `Papers.«arxiv-2209.14767».outageProb_eq_cdf`, `Papers.«arxiv-2209.14767».outageProb_lt_one`,
  `Papers.«arxiv-2209.14767».avgTransmissions_finOne_eq_one`,
  `Papers.«arxiv-2209.14767».avgTransmissions_finTwo_indep_lam`:
  accumulated mutual information, outage probability, average number of transmissions, LTAT,
  and `M = 1, 2` invariance under time correlation.
* `Papers.«arxiv-2209.14767».accumMutualInfoMoment`,
  `Papers.«arxiv-2209.14767».integrable_accumMutualInfo_pow`,
  `Papers.«arxiv-2209.14767».accumMutualInfoMoment_zero`,
  `Papers.«arxiv-2209.14767».accumMutualInfoMoment_pos`,
  `Papers.«arxiv-2209.14767».accumMutualInfo_variance_pos`:
  existence, positivity, and strict positive variance of the `i`-th moment `ℳ(i)`.

## Source correspondence

`gamma_based_approximation.tex` (`arXiv:2209.14767v1`):
* `\label{sec_sys_mod}`, `\label{eqn_received_SD}`, `\label{eqn_corr_rayleigh}`,
  `\label{eqn_SNR_SD}`, `\label{eqn_Xl_pdf}`, `\label{eqn_joint_pdf_X}`,
  `\label{eqn_multual_inf_SD}`: Section 1 (`rayleighChannelLaw`, `snrLaw`, `roundMutualInfo`,
  `accumMutualInfo`).
* `\label{eqn_cor_fa}`: Section 2 (`timeCorrCoeff_eq_of_ne`, `not_eqn_cor_fa_diag`).
* `\label{eqn:def_out}`, `\label{eqn_mean_trans_num}`, `\label{eqn_ltat_asym}`,
  `\label{eqn_out_def}`, `\label{eqn_op2}`: Section 3 (`outageProb`, `avgTransmissions`, `ltat`,
  `isFeasibleRate`, `optimalLTAT`, `isFeasibleRate_zero`, `not_eqn_op2_min`).
* `\label{sec_sim}` (p. 560 `M = 1, 2` correlation invariance): Section 3.
* `\label{sec_per}` (`ℳ(i)` definition and moment variance positivity): Section 4.

## Formalization notes

* Eq. `\ref{eqn_cor_fa}` (`gamma_based_approximation.tex:85-89`) writes `ρ_{k,l} = λ_k² λ_l² < 1`
  for all `k, l ∈ [1, K]`. While this holds for `k ≠ l` (`timeCorrCoeff_eq_of_ne`), on the
  diagonal `k = l` the Pearson correlation equals `1 ≠ λ_k⁴` (`not_eqn_cor_fa_diag`).
* Eq. `\ref{eqn_op2}` (`gamma_based_approximation.tex:578-585`) prints `\min_{\mathcal{R}}`
  instead of `\max_{\mathcal{R}}` for maximizing LTAT (`isFeasibleRate`, `optimalLTAT`,
  `isFeasibleRate_zero`, `not_eqn_op2_min`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_14767

/-! ### 1. Correlated Rayleigh Fading and Received SNR Law -/

section ChannelAndSNR

/-- Multivariate correlated Rayleigh law for channel fading amplitudes `(|h₁|, …, |h_K|)`
with per-round Rayleigh scales `σ` (`E[|h_k|²] = 2 σ_k²`) and correlation parameters `lam`. -/
def rayleighChannelLaw (K : ℕ) (σ lam : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  ProbabilityTheory.corrRayleighMeasure σ lam

/-- Definitional unfolding of `rayleighChannelLaw`. -/
theorem rayleighChannelLaw_def (K : ℕ) (σ lam : Fin K → ℝ) :
    rayleighChannelLaw K σ lam = ProbabilityTheory.corrRayleighMeasure σ lam := by
  rfl

/-- `rayleighChannelLaw` is a probability measure when `0 < σ k` and `|lam k| < 1`. -/
theorem isProbabilityMeasure_rayleighChannelLaw {K : ℕ} {σ lam : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) :
    IsProbabilityMeasure (rayleighChannelLaw K σ lam) := by
  rw [rayleighChannelLaw_def]
  exact ProbabilityTheory.isProbabilityMeasure_corrRayleighMeasure hσ hlam

/-- Effective Rayleigh scale `σ'_l = √(P_l / 𝓝_l) * σ_l` for round `l`. -/
def effectiveRayleighScale (P noise σ : ℝ) : ℝ :=
  √(P / noise) * σ

/-- Definitional unfolding of `effectiveRayleighScale`. -/
theorem effectiveRayleighScale_def (P noise σ : ℝ) :
    effectiveRayleighScale P noise σ = √(P / noise) * σ := by
  rfl

/-- Positivity of `effectiveRayleighScale` when `0 < P`, `0 < noise`, and `0 < σ`. -/
theorem effectiveRayleighScale_pos {P noise σ : ℝ} (hP : 0 < P) (hN : 0 < noise)
    (hσ : 0 < σ) : 0 < effectiveRayleighScale P noise σ := by
  rw [effectiveRayleighScale_def]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos hP hN)) hσ

/-- Identity `2 * (σ'_l)² = 2 * σ_l² * (P_l / 𝓝_l)` when `0 ≤ P` and `0 ≤ noise`. -/
theorem two_mul_effectiveRayleighScale_sq {P noise σ : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ noise) :
    2 * effectiveRayleighScale P noise σ ^ 2 = 2 * σ ^ 2 * (P / noise) := by
  rw [effectiveRayleighScale_def, mul_pow, Real.sq_sqrt (div_nonneg hP hN)]
  ring

/-- Mean received SNR `2 * (σ'_l)² = 2 * σ_l² * (P_l / 𝓝_l)` in round `l`. -/
def snrMean {K : ℕ} (P noise σ : Fin K → ℝ) (l : Fin K) : ℝ :=
  2 * σ l ^ 2 * (P l / noise l)

/-- Definitional unfolding of `snrMean`. -/
theorem snrMean_def {K : ℕ} (P noise σ : Fin K → ℝ) :
    snrMean P noise σ = fun l ↦ 2 * σ l ^ 2 * (P l / noise l) := by
  rfl

/-- Pointwise evaluation of `snrMean`. -/
@[simp, grind =]
theorem snrMean_apply {K : ℕ} (P noise σ : Fin K → ℝ) (l : Fin K) :
    snrMean P noise σ l = 2 * σ l ^ 2 * (P l / noise l) := by
  rfl

/-- Strict positivity of `snrMean` under positive channel scales, powers, and noise variances. -/
theorem snrMean_pos {K : ℕ} {P noise σ : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) (l : Fin K) :
    0 < snrMean P noise σ l := by
  rw [snrMean_apply]
  exact mul_pos (mul_pos two_pos (sq_pos_of_pos (hσ l))) (div_pos (hP l) (hN l))

/-- Received SNR `γ_l = |h_l|² P_l / 𝓝_l` as a measurable map of channel amplitudes. -/
def snrFromAmp {K : ℕ} (P noise : Fin K → ℝ) (x : Fin K → ℝ) (l : Fin K) : ℝ :=
  (P l / noise l) * x l ^ 2

/-- Definitional unfolding of `snrFromAmp`. -/
theorem snrFromAmp_def {K : ℕ} (P noise : Fin K → ℝ) :
    snrFromAmp P noise = fun x l ↦ (P l / noise l) * x l ^ 2 := by
  rfl

/-- Coordinatewise evaluation of `snrFromAmp`. -/
@[simp, grind =]
theorem snrFromAmp_apply {K : ℕ} (P noise : Fin K → ℝ) (x : Fin K → ℝ) (l : Fin K) :
    snrFromAmp P noise x l = (P l / noise l) * x l ^ 2 := by
  rfl

/-- Borel measurability of `snrFromAmp`. -/
@[fun_prop]
theorem measurable_snrFromAmp {K : ℕ} (P noise : Fin K → ℝ) :
    Measurable (snrFromAmp P noise) := by
  rw [snrFromAmp_def]
  exact measurable_pi_iff.mpr fun l ↦ measurable_const.mul ((measurable_pi_apply l).pow_const 2)

/-- Instantaneous SNR under the complex block-fading channel `y = h • x + n` with `L` symbols
per packet, symbol energy `‖x‖² = L * P`, and per-dimension noise variance `𝓝`. -/
theorem receivedSignal_snr_eq {L : ℕ} (hL : 0 < L) {P noise : ℝ} (hN : 0 < noise)
    (h : ℂ) {x : Fin L → ℂ} (hx : (∑ i : Fin L, ‖x i‖ ^ 2) = (L : ℝ) * P) :
    (∑ i : Fin L, ‖h * x i‖ ^ 2) / ((L : ℝ) * noise) = ‖h‖ ^ 2 * P / noise := by
  have hsum : ∑ i : Fin L, ‖h * x i‖ ^ 2 = ‖h‖ ^ 2 * ∑ i : Fin L, ‖x i‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [hsum, hx]
  field_simp [hL0, hN.ne']

/-- Joint correlated exponential law of the received SNRs `(γ₁, …, γ_K)`. -/
def snrLaw (K : ℕ) (σ lam P noise : Fin K → ℝ) : Measure (Fin K → ℝ) :=
  ProbabilityTheory.corrExpMeasure (snrMean P noise σ) lam

/-- Definitional unfolding of `snrLaw`. -/
theorem snrLaw_def (K : ℕ) (σ lam P noise : Fin K → ℝ) :
    snrLaw K σ lam P noise = ProbabilityTheory.corrExpMeasure (snrMean P noise σ) lam := by
  rfl

/-- `snrLaw` is a probability measure under valid channel, power, and noise parameters. -/
theorem isProbabilityMeasure_snrLaw {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) : IsProbabilityMeasure (snrLaw K σ lam P noise) := by
  rw [snrLaw_def]
  exact ProbabilityTheory.isProbabilityMeasure_corrExpMeasure (snrMean_pos hσ hP hN) hlam

/-- Pushing `rayleighChannelLaw` forward under `snrFromAmp` yields `snrLaw`. -/
theorem rayleighChannelLaw_map_snrFromAmp {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) :
    (rayleighChannelLaw K σ lam).map (snrFromAmp P noise) = snrLaw K σ lam P noise := by
  rw [rayleighChannelLaw_def, snrLaw_def, snrFromAmp_def]
  have ha : ∀ k, 0 < P k / noise k := fun k ↦ div_pos (hP k) (hN k)
  simpa only [snrMean_def, mul_assoc, mul_left_comm, mul_comm] using
    ProbabilityTheory.corrRayleighMeasure_map_sq_mul ha hσ hlam

/-- Each coordinate marginal SNR `γ_l` has exponential distribution with rate `(snrMean l)⁻¹`. -/
theorem map_coord_snrLaw {K : ℕ} {σ lam P noise : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) (l : Fin K) :
    (snrLaw K σ lam P noise).map (fun x ↦ x l) =
      ProbabilityTheory.expMeasure (snrMean P noise σ l)⁻¹ := by
  rw [snrLaw_def]
  exact ProbabilityTheory.map_coord_corrExpMeasure (snrMean_pos hσ hP hN) hlam l

/-- Beaulieu–Hemachandra integral formula for the joint PDF of `(γ₁, …, γ_K)` on `ℝ^K_{\ge 0}`. -/
theorem snrPDFReal_eq_beaulieu {K : ℕ} {σ lam P noise x : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (hx : ∀ k, 0 ≤ x k) :
    ProbabilityTheory.corrExpPDFReal (snrMean P noise σ) lam x =
      (∏ k : Fin K, (snrMean P noise σ k * (1 - lam k ^ 2))⁻¹) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(1 + ∑ k : Fin K, lam k ^ 2 / (1 - lam k ^ 2)) * t) *
            ∏ k : Fin K, Real.exp (-x k / (snrMean P noise σ k * (1 - lam k ^ 2))) *
              (Complex.hypergeometric0F1 (1 : ℂ) (((x k * lam k ^ 2 * t) /
                (snrMean P noise σ k * (1 - lam k ^ 2) ^ 2) : ℝ) : ℂ)).re :=
  ProbabilityTheory.corrExpPDFReal_eq_beaulieu (snrMean_pos hσ hP hN) hlam hx

end ChannelAndSNR

/-! ### 2. Time Correlation Coefficients and Eq. `eqn_cor_fa` Discrepancy -/

section TimeCorrelation

/-- Pearson correlation coefficient `ρ_{k,l}` between squared channel amplitudes `|h_k|²` and
`|h_l|²` under `rayleighChannelLaw`. -/
def timeCorrCoeff (K : ℕ) (σ lam : Fin K → ℝ) (k l : Fin K) : ℝ :=
  covariance (fun x : Fin K → ℝ ↦ x k ^ 2) (fun x ↦ x l ^ 2) (rayleighChannelLaw K σ lam) /
    √(variance (fun x : Fin K → ℝ ↦ x k ^ 2) (rayleighChannelLaw K σ lam) *
      variance (fun x : Fin K → ℝ ↦ x l ^ 2) (rayleighChannelLaw K σ lam))

/-- Definitional unfolding of `timeCorrCoeff`. -/
theorem timeCorrCoeff_def (K : ℕ) (σ lam : Fin K → ℝ) (k l : Fin K) :
    timeCorrCoeff K σ lam k l =
      covariance (fun x : Fin K → ℝ ↦ x k ^ 2) (fun x ↦ x l ^ 2)
          (rayleighChannelLaw K σ lam) /
        √(variance (fun x : Fin K → ℝ ↦ x k ^ 2) (rayleighChannelLaw K σ lam) *
          variance (fun x : Fin K → ℝ ↦ x l ^ 2) (rayleighChannelLaw K σ lam)) := by
  rfl

/-- Sharp repair of Eq. `\ref{eqn_cor_fa}`: for distinct HARQ rounds `k ≠ l`,
`timeCorrCoeff K σ lam k l = lam k ^ 2 * lam l ^ 2 < 1`. -/
theorem timeCorrCoeff_eq_of_ne {K : ℕ} {σ lam : Fin K → ℝ} (hσ : ∀ j, 0 < σ j)
    (hlam : ∀ j, |lam j| < 1) {k l : Fin K} (hkl : k ≠ l) :
    timeCorrCoeff K σ lam k l = lam k ^ 2 * lam l ^ 2 ∧
      timeCorrCoeff K σ lam k l < 1 := by
  rw [timeCorrCoeff_def, rayleighChannelLaw_def,
    ProbabilityTheory.corr_sq_coord_corrRayleighMeasure_ne hσ hlam hkl]
  have hk : lam k ^ 2 < 1 := by
    rw [← sq_abs (lam k)]; nlinarith [abs_nonneg (lam k), hlam k]
  have hl : lam l ^ 2 < 1 := by
    rw [← sq_abs (lam l)]; nlinarith [abs_nonneg (lam l), hlam l]
  exact ⟨rfl, by nlinarith [sq_nonneg (lam k), sq_nonneg (lam l)]⟩

/-- Diagonal self-correlation `timeCorrCoeff K σ lam k k` equals `1`. -/
theorem timeCorrCoeff_self_eq_one {K : ℕ} {σ lam : Fin K → ℝ} (hσ : ∀ j, 0 < σ j)
    (hlam : ∀ j, |lam j| < 1) (k : Fin K) :
    timeCorrCoeff K σ lam k k = 1 := by
  rw [timeCorrCoeff_def, rayleighChannelLaw_def]
  exact ProbabilityTheory.corr_sq_coord_corrRayleighMeasure_self hσ hlam k

/-- Counterexample refuting the literal diagonal case `k = l` of Eq. `\ref{eqn_cor_fa}`:
even on a valid `K = 2` channel (`σ = 1`, `lam = 1/2`), `timeCorrCoeff 2 σ lam 0 0 = 1`, which
is neither equal to `lam 0 ^ 2 * lam 0 ^ 2` nor strictly less than `1`. -/
theorem not_eqn_cor_fa_diag :
    ∃ (σ lam : Fin 2 → ℝ), (∀ j, 0 < σ j) ∧ (∀ j, |lam j| < 1) ∧
      timeCorrCoeff 2 σ lam 0 0 ≠ lam 0 ^ 2 * lam 0 ^ 2 ∧
      ¬ (timeCorrCoeff 2 σ lam 0 0 < 1) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1 / 2, fun _ ↦ one_pos, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [timeCorrCoeff_self_eq_one (fun _ ↦ one_pos) (fun _ ↦ by norm_num) 0]
    norm_num
  · rw [timeCorrCoeff_self_eq_one (fun _ ↦ one_pos) (fun _ ↦ by norm_num) 0]
    norm_num

end TimeCorrelation

/-! ### 3. Mutual Information, Outage Probability, Average Transmissions, and LTAT -/

section PerformanceMetrics

/-- Mutual information `I_l = log₂(1 + γ_l)` acquired from round `l`. -/
def roundMutualInfo (g : ℝ) : ℝ :=
  Real.logb 2 (1 + g)

/-- Definitional unfolding of `roundMutualInfo`. -/
theorem roundMutualInfo_def (g : ℝ) :
    roundMutualInfo g = Real.logb 2 (1 + g) := by
  rfl

/-- Nonnegativity of `roundMutualInfo g` when `0 ≤ g`. -/
theorem roundMutualInfo_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ roundMutualInfo g := by
  rw [roundMutualInfo_def]
  exact Real.logb_nonneg one_lt_two (by linarith)

/-- Accumulated mutual information `I_K^{IR} = ∑_{l=1}^K log₂(1 + γ_l)` after `K` rounds. -/
def accumMutualInfo {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ l : Fin K, roundMutualInfo (x l)

/-- Definitional unfolding of `accumMutualInfo`. -/
theorem accumMutualInfo_def {K : ℕ} (x : Fin K → ℝ) :
    accumMutualInfo x = ∑ l : Fin K, Real.logb 2 (1 + x l) := by
  rfl

/-- Borel measurability of `accumMutualInfo`. -/
@[fun_prop]
theorem measurable_accumMutualInfo {K : ℕ} : Measurable (accumMutualInfo (K := K)) := by
  have heq : accumMutualInfo (K := K) = fun x ↦ ∑ l : Fin K, Real.log (1 + x l) / Real.log 2 := by
    ext x
    rw [accumMutualInfo_def]
    simp [Real.logb]
  rw [heq]
  exact Finset.measurable_sum _ fun l _ ↦
    (Real.measurable_log.comp (measurable_const.add (measurable_pi_apply l))).div_const _

/-- Nonnegativity of `accumMutualInfo x` when `∀ l, 0 ≤ x l`. -/
theorem accumMutualInfo_nonneg {K : ℕ} {x : Fin K → ℝ} (hx : ∀ l, 0 ≤ x l) :
    0 ≤ accumMutualInfo x := by
  rw [accumMutualInfo_def]
  exact Finset.sum_nonneg fun l _ ↦ Real.logb_nonneg one_lt_two (by linarith [hx l])

/-- Product-logarithm form `I_K^{IR} = log₂(∏ l, (1 + γ_l))` for nonnegative SNRs. -/
theorem accumMutualInfo_eq_logb_prod {K : ℕ} {x : Fin K → ℝ} (hx : ∀ l, 0 ≤ x l) :
    accumMutualInfo x = Real.logb 2 (∏ l : Fin K, (1 + x l)) := by
  rw [accumMutualInfo_def]
  simp only [Real.logb]
  have hprod : ∑ l : Fin K, Real.log (1 + x l) = Real.log (∏ l : Fin K, (1 + x l)) := by
    rw [Real.log_prod]
    intro l _
    linarith [hx l]
  rw [← Finset.sum_div, hprod]

/-- Upper linear bound `log₂(1 + g) ≤ (log 2)⁻¹ * g` for `0 ≤ g`. -/
theorem roundMutualInfo_le_inv_log_mul {g : ℝ} (hg : 0 ≤ g) :
    roundMutualInfo g ≤ (Real.log 2)⁻¹ * g := by
  rw [roundMutualInfo_def, Real.logb, div_eq_inv_mul]
  have hle : Real.log (1 + g) ≤ g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Real.log_pos one_lt_two).le)

/-- Probability distribution of accumulated mutual information `I_K^{IR}`. -/
def accumMutualInfoLaw (K : ℕ) (σ lam P noise : Fin K → ℝ) : Measure ℝ :=
  (snrLaw K σ lam P noise).map (accumMutualInfo (K := K))

/-- Definitional unfolding of `accumMutualInfoLaw`. -/
theorem accumMutualInfoLaw_def (K : ℕ) (σ lam P noise : Fin K → ℝ) :
    accumMutualInfoLaw K σ lam P noise =
      (snrLaw K σ lam P noise).map (accumMutualInfo (K := K)) := by
  rfl

/-- `accumMutualInfoLaw` is a probability measure under valid channel, power, and noise laws. -/
theorem isProbabilityMeasure_accumMutualInfoLaw {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) : IsProbabilityMeasure (accumMutualInfoLaw K σ lam P noise) := by
  rw [accumMutualInfoLaw_def]
  have _ := isProbabilityMeasure_snrLaw hσ hlam hP hN
  exact (Measure.isProbabilityMeasure_map_iff measurable_accumMutualInfo.aemeasurable).mpr
    inferInstance

/-- Almost-sure nonnegativity under `accumMutualInfoLaw`. -/
theorem ae_nonneg_accumMutualInfoLaw {K : ℕ} (σ lam P noise : Fin K → ℝ) :
    ∀ᵐ y ∂accumMutualInfoLaw K σ lam P noise, 0 ≤ y := by
  rw [accumMutualInfoLaw_def, ae_map_iff measurable_accumMutualInfo.aemeasurable measurableSet_Ici]
  have hnn : ∀ᵐ x ∂snrLaw K σ lam P noise, ∀ k, 0 < x k := by
    rw [snrLaw_def]; exact ProbabilityTheory.ae_nonneg_corrExpMeasure _ _
  filter_upwards [hnn] with x hx
  exact accumMutualInfo_nonneg fun k ↦ (hx k).le

private lemma volume_accumMutualInfo_eq_zero {n : ℕ} (r : ℝ) :
    (volume : Measure (Fin (n + 1) → ℝ))
      {x : Fin (n + 1) → ℝ | (∀ k, 0 ≤ x k) ∧ accumMutualInfo x = r} = 0 := by
  let S : Set (Fin (n + 1) → ℝ) := {x | (∀ k, 0 ≤ x k) ∧ accumMutualInfo x = r}
  have hnonneg_meas : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ k, 0 ≤ x k} := by
    have heq : {x : Fin (n + 1) → ℝ | ∀ k, 0 ≤ x k} = Set.univ.pi (fun _ ↦ Set.Ici 0) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ici, true_implies]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hS_meas : MeasurableSet S :=
    hnonneg_meas.inter (measurable_accumMutualInfo (measurableSet_singleton r))
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hslice : ∀ w : Fin n → ℝ,
      (volume : Measure ℝ) {a : ℝ | (a, w) ∈ e.symm ⁻¹' S} = 0 := fun w ↦ by
    have hsub : {a : ℝ | (a, w) ∈ e.symm ⁻¹' S}.Subsingleton := by
      intro a₁ ha₁ a₂ ha₂
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, e,
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons] at ha₁ ha₂
      have hsum₁ := ha₁.2
      have hsum₂ := ha₂.2
      rw [accumMutualInfo_def, Fin.sum_univ_succ] at hsum₁ hsum₂
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum₁ hsum₂
      have hlog : Real.logb 2 (1 + a₁) = Real.logb 2 (1 + a₂) := by linarith
      simp only [Real.logb] at hlog
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hln : Real.log (1 + a₁) = Real.log (1 + a₂) := (div_left_inj₀ hlog2).mp hlog
      have ha1_nn : 0 ≤ a₁ := by simpa using ha₁.1 0
      have ha2_nn : 0 ≤ a₂ := by simpa using ha₂.1 0
      have hexp := congrArg Real.exp hln
      rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hexp
      linarith
    exact hsub.measure_zero _
  have hprod0 : ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (e.symm ⁻¹' S) = 0 := by
    rw [Measure.prod_apply_symm (hS_meas.preimage e.symm.measurable)]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right
      (hS_meas.preimage e.symm.measurable)) |>.mpr (ae_of_all _ fun w ↦ ?_)
    exact hslice w
  have heq_map :
      (volume : Measure (Fin (n + 1) → ℝ)) S =
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (e.symm ⁻¹' S) := by
    have hpre : (Measure.map e volume) (e.symm ⁻¹' S) =
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (e.symm ⁻¹' S) := by
      rw [hmp.map_eq, Measure.volume_eq_prod]
    rw [Measure.map_apply e.measurable (hS_meas.preimage e.symm.measurable)] at hpre
    have heq_set : e ⁻¹' (e.symm ⁻¹' S) = S := by ext x; simp
    rwa [heq_set] at hpre
  exact heq_map.trans hprod0

/-- For `K ≥ 1`, `accumMutualInfoLaw K σ lam P noise` has no point masses (`NullSingletonClass`). -/
theorem nullSingletonClass_accumMutualInfoLaw {K : ℕ} (hK : 0 < K)
    (σ lam P noise : Fin K → ℝ) :
    NullSingletonClass (accumMutualInfoLaw K σ lam P noise) := by
  refine ⟨fun r ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [accumMutualInfoLaw_def, Measure.map_apply measurable_accumMutualInfo
    (measurableSet_singleton r), snrLaw_def, ProbabilityTheory.corrExpMeasure_def]
  have hnull : (volume : Measure (Fin (n + 1) → ℝ))
      {x : Fin (n + 1) → ℝ | (∀ k, 0 ≤ x k) ∧ accumMutualInfo x = r} = 0 :=
    volume_accumMutualInfo_eq_zero r
  have hpre_sub : (accumMutualInfo ⁻¹' {r}) ⊆
      {x : Fin (n + 1) → ℝ | (∀ k, 0 ≤ x k) ∧ accumMutualInfo x = r} ∪
        {y : Fin (n + 1) → ℝ | ¬ ∀ k, 0 ≤ y k} := by
    intro x hx
    by_cases hnn : ∀ k, 0 ≤ x k
    · exact Or.inl ⟨hnn, hx⟩
    · exact Or.inr hnn
  have hnot_nn : (volume : Measure (Fin (n + 1) → ℝ)).withDensity
      (ProbabilityTheory.corrExpPDF (snrMean P noise σ) lam)
      {y : Fin (n + 1) → ℝ | ¬ ∀ k, 0 ≤ y k} = 0 := by
    rw [withDensity_apply_eq_zero (ProbabilityTheory.measurable_corrExpPDF _ _)]
    have hempty :
        {x : Fin (n + 1) → ℝ | ProbabilityTheory.corrExpPDF (snrMean P noise σ) lam x ≠ 0} ∩
          {y : Fin (n + 1) → ℝ | ¬ ∀ k, 0 ≤ y k} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro hne k
      by_contra hk
      exact hne (ProbabilityTheory.corrExpPDF_of_neg (snrMean P noise σ) lam x (not_le.mp hk))
    rw [hempty, measure_empty]
  refine measure_mono_null hpre_sub (measure_union_null ?_ hnot_nn)
  exact withDensity_absolutelyContinuous _ _ hnull

/-- Outage probability `P_{out}^{IR}(K) = Pr(I_K^{IR} < R)` after `K` HARQ rounds. -/
def outageProb (K : ℕ) (σ lam P noise : Fin K → ℝ) (R : ℝ) : ℝ :=
  (accumMutualInfoLaw K σ lam P noise).real (Set.Iio R)

/-- Definitional unfolding of `outageProb`. -/
theorem outageProb_def (K : ℕ) (σ lam P noise : Fin K → ℝ) (R : ℝ) :
    outageProb K σ lam P noise R =
      (accumMutualInfoLaw K σ lam P noise).real (Set.Iio R) := by
  rfl

/-- `outageProb` expressed directly as an `snrLaw` event probability `Pr(I_K^{IR} < R)`. -/
theorem outageProb_eq_snrLaw (K : ℕ) (σ lam P noise : Fin K → ℝ) (R : ℝ) :
    outageProb K σ lam P noise R =
      (snrLaw K σ lam P noise).real {x : Fin K → ℝ | accumMutualInfo x < R} := by
  rw [outageProb_def, accumMutualInfoLaw_def, measureReal_def,
    Measure.map_apply measurable_accumMutualInfo measurableSet_Iio]
  rfl

/-- Equivalence `P_{out}^{IR}(K) = F_{I_K^{IR}}(R)` with the CDF of `I_K^{IR}` when `K ≥ 1`. -/
theorem outageProb_eq_cdf {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (R : ℝ) :
    outageProb K σ lam P noise R =
      ProbabilityTheory.cdf (accumMutualInfoLaw K σ lam P noise) R := by
  have _ := isProbabilityMeasure_accumMutualInfoLaw hσ hlam hP hN
  have _ := nullSingletonClass_accumMutualInfoLaw hK σ lam P noise
  rw [outageProb_def]
  exact (measureReal_congr Iio_ae_eq_Iic).trans (cdf_eq_real _ R).symm

/-- Nonnegativity `0 ≤ P_{out}^{IR}(K)`. -/
theorem outageProb_nonneg (K : ℕ) (σ lam P noise : Fin K → ℝ) (R : ℝ) :
    0 ≤ outageProb K σ lam P noise R :=
  measureReal_nonneg

/-- Unit upper bound `P_{out}^{IR}(K) ≤ 1` under valid channel, power, and noise laws. -/
theorem outageProb_le_one {K : ℕ} {σ lam P noise : Fin K → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) (R : ℝ) :
    outageProb K σ lam P noise R ≤ 1 := by
  have _ := isProbabilityMeasure_accumMutualInfoLaw hσ hlam hP hN
  exact measureReal_le_one

/-- For nonpositive transmission rate `R ≤ 0`, `outageProb K σ lam P noise R = 0`. -/
theorem outageProb_nonpos {K : ℕ} (σ lam P noise : Fin K → ℝ) {R : ℝ} (hR : R ≤ 0) :
    outageProb K σ lam P noise R = 0 := by
  rw [outageProb_def, measureReal_def]
  have h0 : accumMutualInfoLaw K σ lam P noise (Set.Iio R) = 0 := by
    have hae := ae_nonneg_accumMutualInfoLaw σ lam P noise
    rw [ae_iff] at hae
    exact measure_mono_null (fun y (hy : y < R) ↦ not_le.mpr (lt_of_lt_of_le hy hR)) hae
  rw [h0, ENNReal.toReal_zero]

private lemma corrExpMeasure_box_pos {K : ℕ} {μ lam : Fin K → ℝ} (hμ : ∀ k, 0 < μ k)
    (hlam : ∀ k, |lam k| < 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < ProbabilityTheory.corrExpMeasure μ lam (Set.univ.pi fun _ : Fin K ↦ Set.Ioo a b) := by
  let S : Set (Fin K → ℝ) := Set.univ.pi fun _ : Fin K ↦ Set.Ioo a b
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [ProbabilityTheory.corrExpMeasure_def, withDensity_apply _ hS]
  have hvol_pos : 0 < (volume : Measure (Fin K → ℝ)) S := by
    rw [volume_pi, Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_)
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hsub : S ⊆ Function.support (ProbabilityTheory.corrExpPDF μ lam) ∩ S := by
    intro x hx
    refine ⟨?_, hx⟩
    have hx0 : ∀ k, 0 ≤ x k := fun k ↦ ha.trans (le_of_lt (hx k (Set.mem_univ k)).1)
    rw [Function.mem_support, ProbabilityTheory.corrExpPDF_def]
    exact (ENNReal.ofReal_pos.mpr (ProbabilityTheory.corrExpPDFReal_pos hμ hlam hx0)).ne'
  exact (setLIntegral_pos_iff (ProbabilityTheory.measurable_corrExpPDF μ lam)).mpr
    (lt_of_lt_of_le hvol_pos (measure_mono hsub))

/-- Strict upper bound `outageProb K σ lam P noise R < 1` for `K ≥ 1` and any `R : ℝ`. -/
theorem outageProb_lt_one {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (R : ℝ) :
    outageProb K σ lam P noise R < 1 := by
  have _ := isProbabilityMeasure_snrLaw hσ hlam hP hN
  rw [outageProb_eq_snrLaw]
  let a : ℝ := (2 : ℝ) ^ max R 0
  let S : Set (Fin K → ℝ) := Set.univ.pi fun _ : Fin K ↦ Set.Ioo a (a + 1)
  have ha : 0 ≤ a := by positivity
  have hS_pos : 0 < snrLaw K σ lam P noise S := by
    rw [snrLaw_def]
    exact corrExpMeasure_box_pos (snrMean_pos hσ hP hN) hlam ha (lt_add_one a)
  have hS_sub : S ⊆ {x : Fin K → ℝ | R ≤ accumMutualInfo x} := fun x hx ↦ by
    have hk0 : Fin K := ⟨0, hK⟩
    have hx_pos : ∀ k, 0 ≤ x k := fun k ↦ ha.trans (le_of_lt (hx k (Set.mem_univ k)).1)
    have hge_a : a < x hk0 := (hx hk0 (Set.mem_univ hk0)).1
    have hlog_k0 : R ≤ Real.logb 2 (1 + x hk0) := by
      have h2R : (2 : ℝ) ^ R ≤ a := Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left R 0)
      have h1x : (2 : ℝ) ^ R < 1 + x hk0 := by linarith
      calc R = Real.logb 2 ((2 : ℝ) ^ R) := (Real.logb_rpow two_pos one_lt_two.ne').symm
        _ ≤ Real.logb 2 (1 + x hk0) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) h1x.le
    have hsum : Real.logb 2 (1 + x hk0) ≤ accumMutualInfo x := by
      rw [accumMutualInfo_def]
      exact Finset.single_le_sum (fun l _ ↦ roundMutualInfo_nonneg (hx_pos l)) (Finset.mem_univ hk0)
    exact hlog_k0.trans hsum
  have hcompl_pos : 0 < (snrLaw K σ lam P noise).real {x | R ≤ accumMutualInfo x} := by
    rw [measureReal_def]
    have hle : snrLaw K σ lam P noise S ≤ snrLaw K σ lam P noise {x | R ≤ accumMutualInfo x} :=
      measure_mono hS_sub
    have hne : snrLaw K σ lam P noise {x | R ≤ accumMutualInfo x} ≠ ⊤ := measure_ne_top _ _
    exact ENNReal.toReal_pos (hS_pos.trans_le hle).ne' hne
  have hcomp_eq : {x : Fin K → ℝ | accumMutualInfo x < R} =
      {x : Fin K → ℝ | R ≤ accumMutualInfo x}ᶜ := by
    ext x; simp
  rw [hcomp_eq, measureReal_compl (measurableSet_le measurable_const measurable_accumMutualInfo),
    measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith

/-- Average number of transmissions `𝓝̄ = 1 + ∑_{K=1}^{M-1} P_{out}^{IR}(K)`. -/
def avgTransmissions {M : ℕ} (σ lam P noise : Fin M → ℝ) (R : ℝ) : ℝ :=
  1 + ∑ K ∈ Finset.range (M - 1),
    if h : K + 1 ≤ M then
      outageProb (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
        (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) R
    else 0

/-- Definitional unfolding of `avgTransmissions`. -/
theorem avgTransmissions_def {M : ℕ} (σ lam P noise : Fin M → ℝ) (R : ℝ) :
    avgTransmissions σ lam P noise R =
      1 + ∑ K ∈ Finset.range (M - 1),
        if h : K + 1 ≤ M then
          outageProb (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
            (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) R
        else 0 := by
  rfl

/-- Lower bound `1 ≤ avgTransmissions σ lam P noise R`. -/
theorem one_le_avgTransmissions {M : ℕ} (σ lam P noise : Fin M → ℝ) (R : ℝ) :
    1 ≤ avgTransmissions σ lam P noise R := by
  rw [avgTransmissions_def]
  have hsum : 0 ≤ ∑ K ∈ Finset.range (M - 1),
      if h : K + 1 ≤ M then
        outageProb (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
          (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) R
      else 0 := by
    refine Finset.sum_nonneg fun K _ ↦ ?_
    split_ifs
    · exact outageProb_nonneg (K + 1) _ _ _ _ R
    · exact le_rfl
  linarith

/-- Strict positivity `0 < avgTransmissions σ lam P noise R`. -/
theorem avgTransmissions_pos {M : ℕ} (σ lam P noise : Fin M → ℝ) (R : ℝ) :
    0 < avgTransmissions σ lam P noise R :=
  lt_of_lt_of_le one_pos (one_le_avgTransmissions σ lam P noise R)

/-- Upper bound `avgTransmissions σ lam P noise R ≤ M` for `1 ≤ M` under valid parameters. -/
theorem avgTransmissions_le {M : ℕ} (hM : 1 ≤ M) {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (R : ℝ) :
    avgTransmissions σ lam P noise R ≤ (M : ℝ) := by
  rw [avgTransmissions_def]
  have hsum : ∑ K ∈ Finset.range (M - 1),
      (if h : K + 1 ≤ M then
        outageProb (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
          (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) R
      else 0) ≤ (M - 1 : ℕ) := by
    calc ∑ K ∈ Finset.range (M - 1), _
        ≤ ∑ _K ∈ Finset.range (M - 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun K _ ↦ ?_
          split_ifs with h
          · exact outageProb_le_one (fun k ↦ hσ _) (fun k ↦ hlam _) (fun k ↦ hP _) (fun k ↦ hN _) R
          · exact zero_le_one
      _ = ((M - 1 : ℕ) : ℝ) := by simp
  have hcast : (1 : ℝ) + ((M - 1 : ℕ) : ℝ) = (M : ℝ) := by
    rw [Nat.cast_sub hM, Nat.cast_one]
    ring
  linarith

/-- For `M = 1`, `avgTransmissions` equals `1` regardless of `lam`. -/
theorem avgTransmissions_finOne_eq_one (σ lam P noise : Fin 1 → ℝ) (R : ℝ) :
    avgTransmissions σ lam P noise R = 1 := by
  rw [avgTransmissions_def]
  simp

/-- Closed form for `outageProb 1` in terms of the marginal exponential law. -/
theorem outageProb_finOne_eq_expMeasure {σ lam P noise : Fin 1 → ℝ} (hσ : 0 < σ 0)
    (hlam : |lam 0| < 1) (hP : 0 < P 0) (hN : 0 < noise 0) (R : ℝ) :
    outageProb 1 σ lam P noise R =
      (ProbabilityTheory.expMeasure (snrMean P noise σ 0)⁻¹).real
        {u : ℝ | roundMutualInfo u < R} := by
  rw [outageProb_eq_snrLaw]
  have hpre : {x : Fin 1 → ℝ | accumMutualInfo x < R} =
      (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' {u : ℝ | roundMutualInfo u < R} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, accumMutualInfo_def,
      Fin.sum_univ_one, roundMutualInfo_def]
  have hmeas : MeasurableSet {u : ℝ | roundMutualInfo u < R} := by
    have heq : {u : ℝ | roundMutualInfo u < R} =
        {u : ℝ | Real.log (1 + u) / Real.log 2 < R} := by
      ext u; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, roundMutualInfo_def, Real.logb]
    rw [heq]
    exact measurableSet_lt
      ((Real.measurable_log.comp (measurable_const.add measurable_id)).div_const _)
      measurable_const
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) hmeas,
    map_coord_snrLaw (Fin.forall_fin_one.mpr hσ) (Fin.forall_fin_one.mpr hlam)
      (Fin.forall_fin_one.mpr hP) (Fin.forall_fin_one.mpr hN) 0,
    ← measureReal_def]

/-- For `M = 2`, `avgTransmissions` is independent of the correlation vector `lam`. -/
theorem avgTransmissions_finTwo_indep_lam {σ lam₁ lam₂ P noise : Fin 2 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam₁ : ∀ k, |lam₁ k| < 1) (hlam₂ : ∀ k, |lam₂ k| < 1)
    (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) (R : ℝ) :
    avgTransmissions σ lam₁ P noise R = avgTransmissions σ lam₂ P noise R := by
  rw [avgTransmissions_def, avgTransmissions_def]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton,
    show 0 + 1 ≤ 2 by decide, ↓reduceDIte]
  rw [outageProb_finOne_eq_expMeasure (hσ _) (hlam₁ _) (hP _) (hN _) R,
    outageProb_finOne_eq_expMeasure (hσ _) (hlam₂ _) (hP _) (hN _) R]

/-- Long term average throughput (LTAT) `R̄ = R * (1 - P_{out}^{IR}(M)) / 𝓝̄`. -/
def ltat {M : ℕ} (σ lam P noise : Fin M → ℝ) (R : ℝ) : ℝ :=
  R * (1 - outageProb M σ lam P noise R) / avgTransmissions σ lam P noise R

/-- Definitional unfolding of `ltat`. -/
theorem ltat_def {M : ℕ} (σ lam P noise : Fin M → ℝ) (R : ℝ) :
    ltat σ lam P noise R =
      R * (1 - outageProb M σ lam P noise R) / avgTransmissions σ lam P noise R := by
  rfl

/-- At `R = 0`, `ltat σ lam P noise 0 = 0`. -/
theorem ltat_zero {M : ℕ} (σ lam P noise : Fin M → ℝ) :
    ltat σ lam P noise 0 = 0 := by
  rw [ltat_def, zero_mul, zero_div]

/-- Strict positivity of `ltat σ lam P noise R` for `M ≥ 1`, `R > 0`, and valid parameters. -/
theorem ltat_pos {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    {R : ℝ} (hR : 0 < R) : 0 < ltat σ lam P noise R := by
  rw [ltat_def]
  have h1 : 0 < 1 - outageProb M σ lam P noise R :=
    sub_pos.mpr (outageProb_lt_one hM hσ hlam hP hN R)
  exact div_pos (mul_pos hR h1) (avgTransmissions_pos σ lam P noise R)

/-- Nonnegativity of `ltat σ lam P noise R` for `R ≥ 0` under valid channel parameters. -/
theorem ltat_nonneg {M : ℕ} {σ lam P noise : Fin M → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ ltat σ lam P noise R := by
  rw [ltat_def]
  have h1 : 0 ≤ 1 - outageProb M σ lam P noise R :=
    sub_nonneg.mpr (outageProb_le_one hσ hlam hP hN R)
  exact div_nonneg (mul_nonneg hR h1) (avgTransmissions_pos σ lam P noise R).le

/-- Exact identity `ltat σ lam P noise R = R` whenever `R ≤ 0`. -/
theorem ltat_of_nonpos {M : ℕ} (σ lam P noise : Fin M → ℝ) {R : ℝ} (hR : R ≤ 0) :
    ltat σ lam P noise R = R := by
  have havg : avgTransmissions σ lam P noise R = 1 := by
    rw [avgTransmissions_def]
    have hsum : ∑ K ∈ Finset.range (M - 1),
        (if h : K + 1 ≤ M then
          outageProb (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
            (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) R
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun K _ ↦ ?_
      split_ifs
      · exact outageProb_nonpos _ _ _ _ hR
      · rfl
    linarith
  rw [ltat_def, outageProb_nonpos σ lam P noise hR, havg, sub_zero, mul_one, div_one]

/-- Optimal rate design problem (Section V-C, Eq. `\ref{eqn_op2}` repaired to maximization):
maximize `ltat σ lam P noise R` over `R ≥ 0` subject to `outageProb M σ lam P noise R ≤ ε`. -/
def isFeasibleRate {M : ℕ} (σ lam P noise : Fin M → ℝ) (ε R : ℝ) : Prop :=
  0 ≤ R ∧ outageProb M σ lam P noise R ≤ ε

/-- Unfolding characterization of `isFeasibleRate`. -/
@[simp, grind =]
theorem isFeasibleRate_iff {M : ℕ} (σ lam P noise : Fin M → ℝ) (ε R : ℝ) :
    isFeasibleRate σ lam P noise ε R ↔ 0 ≤ R ∧ outageProb M σ lam P noise R ≤ ε :=
  Iff.rfl

/-- Optimum LTAT objective value `sup_{R ≥ 0, P_{out}(M) ≤ ε} ltat(R)`. -/
def optimalLTAT {M : ℕ} (σ lam P noise : Fin M → ℝ) (ε : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ R : ℝ, isFeasibleRate σ lam P noise ε R ∧ v = ltat σ lam P noise R}

/-- Definitional unfolding of `optimalLTAT`. -/
theorem optimalLTAT_def {M : ℕ} (σ lam P noise : Fin M → ℝ) (ε : ℝ) :
    optimalLTAT σ lam P noise ε =
      sSup {v : ℝ | ∃ R : ℝ, isFeasibleRate σ lam P noise ε R ∧ v = ltat σ lam P noise R} := by
  rfl

/-- Under `ε ≥ 0`, `R = 0` is feasible with `ltat = 0`, showing why minimizing LTAT (as misprinted
in Eq. `\ref{eqn_op2}`) trivially returns `0`, whereas maximizing over `ε > 0` yields `> 0`. -/
theorem isFeasibleRate_zero {M : ℕ} (σ lam P noise : Fin M → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    isFeasibleRate σ lam P noise ε 0 ∧ ltat σ lam P noise 0 = 0 := by
  refine ⟨⟨le_rfl, ?_⟩, ltat_zero σ lam P noise⟩
  rw [outageProb_nonpos σ lam P noise le_rfl]
  exact hε

/-- Disproof of the literal `\min_{\mathcal R}` formulation in Eq. `\ref{eqn_op2}`: on `R ≥ 0`,
`ltat` attains its minimum `0` at the feasible rate `R = 0` while every `R > 0` has `ltat > 0`;
on unrestricted `R ∈ ℝ`, every `R < 0` satisfies `outageProb ≤ ε` with `ltat = R < 0`
(unbounded below). -/
theorem not_eqn_op2_min {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (isFeasibleRate σ lam P noise ε 0 ∧ ltat σ lam P noise 0 = 0 ∧
      (∀ R : ℝ, 0 ≤ R → ltat σ lam P noise 0 ≤ ltat σ lam P noise R) ∧
      (∀ R : ℝ, 0 < R → 0 < ltat σ lam P noise R)) ∧
    (∀ R : ℝ, R < 0 → outageProb M σ lam P noise R ≤ ε ∧
      ltat σ lam P noise R = R ∧ ltat σ lam P noise R < 0) := by
  refine ⟨⟨(isFeasibleRate_zero σ lam P noise hε).1, ltat_zero σ lam P noise,
    fun R hR ↦ ?_, fun R hR ↦ ltat_pos hM hσ hlam hP hN hR⟩, fun R hR ↦ ?_⟩
  · rw [ltat_zero]
    exact ltat_nonneg hσ hlam hP hN hR
  · exact ⟨(outageProb_nonpos σ lam P noise hR.le).symm ▸ hε,
      ltat_of_nonpos σ lam P noise hR.le, (ltat_of_nonpos σ lam P noise hR.le).symm ▸ hR⟩

end PerformanceMetrics

/-! ### 4. Moments of Accumulated Mutual Information -/

section Moments

/-- Exact `i`-th raw moment `ℳ(i) = E[(I_K^{IR})^i]` of accumulated mutual information. -/
def accumMutualInfoMoment (K : ℕ) (σ lam P noise : Fin K → ℝ) (i : ℕ) : ℝ :=
  ∫ x : Fin K → ℝ, (accumMutualInfo x) ^ i ∂(snrLaw K σ lam P noise)

/-- Definitional unfolding of `accumMutualInfoMoment`. -/
theorem accumMutualInfoMoment_def (K : ℕ) (σ lam P noise : Fin K → ℝ) (i : ℕ) :
    accumMutualInfoMoment K σ lam P noise i =
      ∫ x : Fin K → ℝ, (accumMutualInfo x) ^ i ∂(snrLaw K σ lam P noise) := by
  rfl

/-- Integrability of `(accumMutualInfo x) ^ i` under `snrLaw` for all `i : ℕ`. -/
theorem integrable_accumMutualInfo_pow {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) :
    Integrable (fun x : Fin K → ℝ ↦ (accumMutualInfo x) ^ i) (snrLaw K σ lam P noise) := by
  let μ : Fin K → ℝ := snrMean P noise σ
  have hμ : ∀ k, 0 < μ k := snrMean_pos hσ hP hN
  let M_tot : ℝ := 1 + ∑ k : Fin K, μ k
  have hM_pos : 0 < M_tot := by
    have hsum : 0 ≤ ∑ k : Fin K, μ k := Finset.sum_nonneg fun k _ ↦ (hμ k).le
    linarith
  let s : ℝ := (2 * M_tot)⁻¹
  have hs_pos : 0 < s := by positivity
  have hs1 : ∀ k, s * (μ k * (1 - lam k ^ 2)) < 1 := fun k ↦ by
    have h1l : 1 - lam k ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
    have hk_le : μ k ≤ M_tot := by
      have hle : μ k ≤ ∑ j : Fin K, μ j :=
        Finset.single_le_sum (fun j _ ↦ (hμ j).le) (Finset.mem_univ k)
      linarith
    have h1l_nn : 0 ≤ 1 - lam k ^ 2 := by
      rw [← sq_abs (lam k)]; nlinarith [abs_nonneg (lam k), hlam k]
    have hμ_nn : 0 ≤ μ k := (hμ k).le
    calc s * (μ k * (1 - lam k ^ 2))
        ≤ s * (μ k * 1) := by gcongr
      _ = s * μ k := by rw [mul_one]
      _ ≤ s * M_tot := by gcongr
      _ = 1 / 2 := by dsimp only [s]; field_simp [hM_pos.ne']
      _ < 1 := by norm_num
  have hs2 : ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2)) < 1 := by
    have hhalf : ∀ k : Fin K, (1 : ℝ) / 2 ≤ 1 - s * μ k * (1 - lam k ^ 2) := fun k ↦ by
      have h1l : 1 - lam k ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
      have h1l_nn : 0 ≤ 1 - lam k ^ 2 := by
        rw [← sq_abs (lam k)]; nlinarith [abs_nonneg (lam k), hlam k]
      have hk_le : μ k ≤ M_tot := by
        have hle : μ k ≤ ∑ j : Fin K, μ j :=
          Finset.single_le_sum (fun j _ ↦ (hμ j).le) (Finset.mem_univ k)
        linarith
      have hμ_nn : 0 ≤ μ k := (hμ k).le
      have hprod : s * μ k * (1 - lam k ^ 2) ≤ 1 / 2 := by
        calc s * μ k * (1 - lam k ^ 2)
            ≤ s * M_tot * 1 := by gcongr
          _ = 1 / 2 := by dsimp only [s]; field_simp [hM_pos.ne']
      linarith
    have hterm_le : ∀ k : Fin K,
        (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2)) ≤ 2 * s * μ k := fun k ↦ by
      have hlam_sq : lam k ^ 2 ≤ 1 := by
        rw [← sq_abs (lam k)]; nlinarith [abs_nonneg (lam k), hlam k]
      have hden_pos : 0 < 1 - s * μ k * (1 - lam k ^ 2) := by linarith [hhalf k]
      have hμ_nn : 0 ≤ μ k := (hμ k).le
      have hsμ_nn : 0 ≤ s * μ k := mul_nonneg hs_pos.le hμ_nn
      calc (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2))
          ≤ (s * μ k * 1) / (1 / 2) :=
            div_le_div₀ (mul_nonneg hsμ_nn zero_le_one) (by gcongr) (by norm_num) (hhalf k)
        _ = 2 * s * μ k := by ring
    calc ∑ k : Fin K, (s * μ k * lam k ^ 2) / (1 - s * μ k * (1 - lam k ^ 2))
        ≤ ∑ k : Fin K, 2 * s * μ k := Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = 2 * s * ∑ k : Fin K, μ k := by rw [← Finset.mul_sum]
      _ < 2 * s * M_tot := by
          gcongr
          linarith
      _ = 1 := by dsimp only [s]; field_simp [hM_pos.ne']
  have hexp_int : Integrable (fun x : Fin K → ℝ ↦ Real.exp (s * ∑ k : Fin K, x k))
      (snrLaw K σ lam P noise) := by
    rw [snrLaw_def]
    exact ProbabilityTheory.integrable_exp_mul_sum_corrExpMeasure hμ hlam hs1 hs2
  let C : ℝ := (i.factorial : ℝ) / ((Real.log 2) * s) ^ i
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_nn : 0 ≤ C := by positivity
  have hdom : Integrable (fun x : Fin K → ℝ ↦ C * Real.exp (s * ∑ k : Fin K, x k))
      (snrLaw K σ lam P noise) := hexp_int.const_mul C
  refine Integrable.mono' hdom (measurable_accumMutualInfo.pow_const i).aestronglyMeasurable ?_
  rw [snrLaw_def]
  filter_upwards [ProbabilityTheory.ae_nonneg_corrExpMeasure μ lam] with x hx
  have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ (hx k).le
  have hI_nn : 0 ≤ accumMutualInfo x := accumMutualInfo_nonneg hx_nn
  have hS_nn : 0 ≤ ∑ k : Fin K, x k := Finset.sum_nonneg fun k _ ↦ hx_nn k
  have hI_le : accumMutualInfo x ≤ (Real.log 2)⁻¹ * ∑ k : Fin K, x k := by
    rw [accumMutualInfo_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ roundMutualInfo_le_inv_log_mul (hx_nn k)
  have hpow_le : (accumMutualInfo x) ^ i ≤ ((Real.log 2)⁻¹ * ∑ k : Fin K, x k) ^ i :=
    pow_le_pow_left₀ hI_nn hI_le i
  have hexp_bound : (s * ∑ k : Fin K, x k) ^ i / (i.factorial : ℝ) ≤
      Real.exp (s * ∑ k : Fin K, x k) :=
    Real.pow_div_factorial_le_exp _ (mul_nonneg hs_pos.le hS_nn) i
  rw [Real.norm_of_nonneg (pow_nonneg hI_nn i)]
  have hC_eq : ((Real.log 2)⁻¹ * ∑ k : Fin K, x k) ^ i =
      C * ((s * ∑ k : Fin K, x k) ^ i / (i.factorial : ℝ)) := by
    dsimp only [C]
    have hi_fac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    rw [mul_pow, mul_pow, mul_pow, inv_pow]
    field_simp [hlog2.ne', hs_pos.ne', hi_fac]
  calc (accumMutualInfo x) ^ i
      ≤ ((Real.log 2)⁻¹ * ∑ k : Fin K, x k) ^ i := hpow_le
    _ = C * ((s * ∑ k : Fin K, x k) ^ i / (i.factorial : ℝ)) := hC_eq
    _ ≤ C * Real.exp (s * ∑ k : Fin K, x k) := by
        gcongr

/-- Zero-th moment normalization `ℳ(0) = 1`. -/
@[simp]
theorem accumMutualInfoMoment_zero {K : ℕ} {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) :
    accumMutualInfoMoment K σ lam P noise 0 = 1 := by
  have _ := isProbabilityMeasure_snrLaw hσ hlam hP hN
  rw [accumMutualInfoMoment_def]
  simp

/-- Positivity of every `i`-th moment for `K ≥ 1` under valid parameters. -/
theorem accumMutualInfoMoment_pos {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (i : ℕ) :
    0 < accumMutualInfoMoment K σ lam P noise i := by
  have _ := isProbabilityMeasure_snrLaw hσ hlam hP hN
  rw [accumMutualInfoMoment_def]
  let S : Set (Fin K → ℝ) := Set.univ.pi fun _ : Fin K ↦ Set.Ioo (1 : ℝ) 2
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hS_pos : 0 < snrLaw K σ lam P noise S := by
    rw [snrLaw_def]
    exact corrExpMeasure_box_pos (snrMean_pos hσ hP hN) hlam zero_le_one one_lt_two
  have hnn : 0 ≤ᵐ[snrLaw K σ lam P noise] fun x : Fin K → ℝ ↦ (accumMutualInfo x) ^ i := by
    rw [snrLaw_def]
    filter_upwards [ProbabilityTheory.ae_nonneg_corrExpMeasure _ _] with x hx
    exact pow_nonneg (accumMutualInfo_nonneg fun k ↦ (hx k).le) i
  have hbound : ∀ x ∈ S, (1 : ℝ) ≤ (accumMutualInfo x) ^ i := fun x hx ↦ by
    have hk0 : Fin K := ⟨0, hK⟩
    have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ zero_le_one.trans (le_of_lt (hx k (Set.mem_univ k)).1)
    have h1x : (1 : ℝ) ≤ Real.logb 2 (1 + x hk0) := by
      have hgt : (2 : ℝ) ≤ 1 + x hk0 := by linarith [(hx hk0 (Set.mem_univ hk0)).1]
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 (1 + x hk0) := Real.logb_le_logb_of_le one_lt_two two_pos hgt
    have hI : 1 ≤ accumMutualInfo x := by
      rw [accumMutualInfo_def]
      exact h1x.trans (Finset.single_le_sum (fun l _ ↦ roundMutualInfo_nonneg (hx_nn l))
        (Finset.mem_univ hk0))
    exact one_le_pow₀ hI
  have hint := integrable_accumMutualInfo_pow hσ hlam hP hN i
  have hset : (snrLaw K σ lam P noise).real S * 1 ≤
      ∫ x in S, (accumMutualInfo x) ^ i ∂(snrLaw K σ lam P noise) := by
    have h1 : (snrLaw K σ lam P noise).real S * 1 =
        ∫ _ in S, (1 : ℝ) ∂(snrLaw K σ lam P noise) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [h1]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint.integrableOn hS_meas hbound
  have hle_full : ∫ x in S, (accumMutualInfo x) ^ i ∂(snrLaw K σ lam P noise) ≤
      ∫ x : Fin K → ℝ, (accumMutualInfo x) ^ i ∂(snrLaw K σ lam P noise) :=
    setIntegral_le_integral hint hnn
  have hS_real_pos : 0 < (snrLaw K σ lam P noise).real S :=
    ENNReal.toReal_pos hS_pos.ne' (measure_ne_top _ _)
  linarith

/-- Strict positivity of the variance `ℳ(2) - ℳ(1)² > 0` for `K ≥ 1` under valid parameters,
ensuring the moment-matched Gamma parameters `ζ` and `θ` have strictly positive denominators. -/
theorem accumMutualInfo_variance_pos {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) :
    0 < accumMutualInfoMoment K σ lam P noise 2 -
      accumMutualInfoMoment K σ lam P noise 1 ^ 2 := by
  have _ := isProbabilityMeasure_snrLaw hσ hlam hP hN
  let μ := snrLaw K σ lam P noise
  let f : (Fin K → ℝ) → ℝ := accumMutualInfo
  have hf1 : Integrable f μ := integrable_accumMutualInfo_pow hσ hlam hP hN 1 |>.congr
    (ae_of_all _ fun x ↦ by simp [f])
  have hf2 : Integrable (fun x ↦ f x ^ 2) μ := integrable_accumMutualInfo_pow hσ hlam hP hN 2
  let m : ℝ := accumMutualInfoMoment K σ lam P noise 1
  have hm : ∫ x, f x ∂μ = m := by
    dsimp only [m, μ, f]; rw [accumMutualInfoMoment_def]; simp_rw [pow_one]
  have hsq : ∫ x, (f x - m) ^ 2 ∂μ =
      accumMutualInfoMoment K σ lam P noise 2 - m ^ 2 := by
    have heq : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - 2 * m * f x + m ^ 2 := by
      ext x; ring
    have hint_sub : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) μ :=
      hf2.sub (hf1.const_mul (2 * m))
    rw [heq, integral_add hint_sub (integrable_const _),
      integral_sub hf2 (hf1.const_mul (2 * m)), integral_const_mul, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hm]
    change accumMutualInfoMoment K σ lam P noise 2 - 2 * m * m + m ^ 2 = _
    ring
  rw [← hsq]
  let ε : ℝ := Real.log 2 / (2 * (K : ℝ))
  have hε_pos : 0 < ε := div_pos (Real.log_pos one_lt_two) (by positivity)
  let S₁ : Set (Fin K → ℝ) := Set.univ.pi fun _ : Fin K ↦ Set.Ioo 0 ε
  let S₂ : Set (Fin K → ℝ) := Set.univ.pi fun _ : Fin K ↦ Set.Ioo 3 4
  have hS1_pos : 0 < μ S₁ := by
    rw [show μ = snrLaw K σ lam P noise from rfl, snrLaw_def]
    exact corrExpMeasure_box_pos (snrMean_pos hσ hP hN) hlam le_rfl hε_pos
  have hS2_pos : 0 < μ S₂ := by
    rw [show μ = snrLaw K σ lam P noise from rfl, snrLaw_def]
    exact corrExpMeasure_box_pos (snrMean_pos hσ hP hN) hlam (by norm_num) (by norm_num)
  have hS1_le : ∀ x ∈ S₁, f x ≤ 1 / 2 := fun x hx ↦ by
    have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ (hx k (Set.mem_univ k)).1.le
    calc f x = ∑ k : Fin K, roundMutualInfo (x k) := rfl
      _ ≤ ∑ k : Fin K, (Real.log 2)⁻¹ * x k :=
          Finset.sum_le_sum fun k _ ↦ roundMutualInfo_le_inv_log_mul (hx_nn k)
      _ ≤ ∑ _k : Fin K, (Real.log 2)⁻¹ * ε :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hx k (Set.mem_univ k)).2.le
              (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
      _ = (K : ℝ) * ((Real.log 2)⁻¹ * ε) := by simp
      _ = 1 / 2 := by
          dsimp only [ε]
          have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
          field_simp [hK0, (Real.log_pos one_lt_two).ne']
  have hS2_ge : ∀ x ∈ S₂, 2 ≤ f x := fun x hx ↦ by
    have hk0 : Fin K := ⟨0, hK⟩
    have hx_nn : ∀ k, 0 ≤ x k := fun k ↦ le_trans (by norm_num) (hx k (Set.mem_univ k)).1.le
    have h4 : (4 : ℝ) ≤ 1 + x hk0 := by linarith [(hx hk0 (Set.mem_univ hk0)).1]
    have hlog2 : 2 ≤ roundMutualInfo (x hk0) := by
      rw [roundMutualInfo_def]
      calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) :=
            (Real.logb_rpow two_pos one_lt_two.ne').symm
        _ = Real.logb 2 4 := by norm_num
        _ ≤ Real.logb 2 (1 + x hk0) := Real.logb_le_logb_of_le one_lt_two (by norm_num) h4
    exact hlog2.trans (Finset.single_le_sum (fun l _ ↦ roundMutualInfo_nonneg (hx_nn l))
      (Finset.mem_univ hk0))
  have hint_sq : Integrable (fun x ↦ (f x - m) ^ 2) μ := by
    have heq : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - (2 * m) * f x + m ^ 2 := by
      ext x; ring
    rw [heq]
    exact (hf2.sub (hf1.const_mul (2 * m))).add (integrable_const (m ^ 2))
  by_cases hm_lt : m < 5 / 4
  · have hbound : ∀ x ∈ S₂, (9 / 16 : ℝ) ≤ (f x - m) ^ 2 := fun x hx ↦ by
      have hdiff : 3 / 4 ≤ f x - m := by linarith [hS2_ge x hx]
      nlinarith
    have hS2_meas : MeasurableSet S₂ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hset : μ.real S₂ * (9 / 16) ≤ ∫ x in S₂, (f x - m) ^ 2 ∂μ := by
      have h1 : μ.real S₂ * (9 / 16) = ∫ _ in S₂, (9 / 16 : ℝ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
      rw [h1]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hint_sq.integrableOn hS2_meas hbound
    have hfull := setIntegral_le_integral (s := S₂) hint_sq (ae_of_all _ fun x ↦ sq_nonneg _)
    have hreal_pos : 0 < μ.real S₂ := ENNReal.toReal_pos hS2_pos.ne' (measure_ne_top _ _)
    linarith
  · push Not at hm_lt
    have hbound : ∀ x ∈ S₁, (9 / 16 : ℝ) ≤ (f x - m) ^ 2 := fun x hx ↦ by
      have hdiff : 3 / 4 ≤ m - f x := by linarith [hS1_le x hx]
      nlinarith
    have hS1_meas : MeasurableSet S₁ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hset : μ.real S₁ * (9 / 16) ≤ ∫ x in S₁, (f x - m) ^ 2 ∂μ := by
      have h1 : μ.real S₁ * (9 / 16) = ∫ _ in S₁, (9 / 16 : ℝ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
      rw [h1]
      exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hint_sq.integrableOn hS1_meas hbound
    have hfull := setIntegral_le_integral (s := S₁) hint_sq (ae_of_all _ fun x ↦ sq_nonneg _)
    have hreal_pos : 0 < μ.real S₁ := ENNReal.toReal_pos hS1_pos.ne' (measure_ne_top _ _)
    linarith

end Moments

end Papers.arxiv_2209_14767

end

