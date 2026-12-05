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
public import PaperLib.Probability.Distributions.CorrelatedRayleigh.ExponentialSum
public import PaperLib.Probability.Distributions.ExponentialSumCdf

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Full Diversity Order of HARQ-IR over Time-Correlated Rayleigh Fading Channels

This module formalizes Section IV (Diversity Order) of Zheng Shi, Haichuan Ding, Shaodan Ma, and
Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels*
(`arXiv:2209.14767v1`, `gamma_based_approximation.tex`).

## Main declarations

* `Papers.«arxiv-2209.14767».logb_one_add_sum_le_accumMutualInfo`,
  `Papers.«arxiv-2209.14767».accumMutualInfo_le_mul_logb`,
  `Papers.«arxiv-2209.14767».outageProb_logb_sandwich`,
  `Papers.«arxiv-2209.14767».outageProb_sandwich`: mutual-information bounds and outage
  probability sandwich in terms of total received SNR `Y = ∑ l, γ_l`.
* `Papers.«arxiv-2209.14767».corrMatrixE`,
  `Papers.«arxiv-2209.14767».corrMatrixE_eq_sqrt_timeCorrCoeff`,
  `Papers.«arxiv-2209.14767».corrMatrixE_posDef`, `Papers.«arxiv-2209.14767».snrMatrixB`,
  `Papers.«arxiv-2209.14767».sumSnrEigenvalue`, `Papers.«arxiv-2209.14767».sumSnrEigenvalue_pos`,
  `Papers.«arxiv-2209.14767».det_snrMatrixB_pos`,
  `Papers.«arxiv-2209.14767».sumSnrCdf_eq_lauricellaPhi2`,
  `Papers.«arxiv-2209.14767».sumSnrCdf_pos`, `Papers.«arxiv-2209.14767».outageProb_pos`:
  closed-form Lauricella `Φ₂^(M)` CDF for `Y` and strict positivity for `M ≥ 1` and `R > 0`.
* `Papers.«arxiv-2209.14767».equalSnrMean`, `Papers.«arxiv-2209.14767».snrMean_equalSnr`,
  `Papers.«arxiv-2209.14767».tendsto_log_det_B_div_log`,
  `Papers.«arxiv-2209.14767».tendsto_lauricellaPhi2_atTop`,
  `Papers.«arxiv-2209.14767».tendsto_log_lauricellaPhi2_div_log`,
  `Papers.«arxiv-2209.14767».diversityOrder_eq_M`,
  `Papers.«arxiv-2209.14767».outageProb_asymp_factor`: full diversity order `M` under partial
  time correlation (`|lam k| < 1`) and asymptotic prefactor `c(γ_T)`.
* `Papers.«arxiv-2209.14767».fullyCorrelatedOutageProb`,
  `Papers.«arxiv-2209.14767».fullyCorrelatedOutageProb_eq`,
  `Papers.«arxiv-2209.14767».fullyCorrelated_diversityOrder_eq_one`: exact outage probability and
  diversity-order collapse to `1` under fully correlated (`ρ_{k,l} = 1`) Rayleigh fading.

## Source correspondence

`gamma_based_approximation.tex` (`arXiv:2209.14767v1`, Section IV
`\label{sec:dive}`):
* `\label{eqn:ineqs}`, `\label{eqn:prob_ineqs}`, `\label{eqn:out_ineqs_rew}`:
  `logb_one_add_sum_le_accumMutualInfo`, `accumMutualInfo_le_mul_logb`,
  `outageProb_logb_sandwich`, `outageProb_sandwich`.
* `\label{theorem:CDF}`, `\label{eqn:cdf_Y_def_in_meijer_G}`, `\label{eqn:C_mat_def}`:
  `corrMatrixE`, `corrMatrixE_eq_sqrt_timeCorrCoeff`, `corrMatrixE_posDef`, `snrMatrixB`,
  `sumSnrEigenvalue`, `sumSnrCdf_eq_lauricellaPhi2`, `sumSnrCdf_pos`, `outageProb_pos`.
* `\label{eqn:diver_def}`, `\label{eqn:diversity_bet1}`–`\label{eqn:satis_c}`:
  `equalSnrMean`, `tendsto_log_det_B_div_log`, `tendsto_lauricellaPhi2_atTop`,
  `tendsto_log_lauricellaPhi2_div_log`, `diversityOrder_eq_M`, `outageProb_asymp_factor`.
* Remark 1 (`\label{eqn:rho_1_outage}`, `\label{eqn:rho_1_diversity_order}`):
  `fullyCorrelatedOutageProb`, `fullyCorrelatedOutageProb_eq`,
  `fullyCorrelated_diversityOrder_eq_one`.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_14767

/-! ### 1. Mutual-Information and Outage Probability Sandwiches -/

section Sandwiches

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ l ∈ s, 0 ≤ x l) :
    1 + ∑ l ∈ s, x l ≤ ∏ l ∈ s, (1 + x l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hxi : 0 ≤ x i := hx i (Finset.mem_insert_self i s)
      have hxs : ∀ l ∈ s, 0 ≤ x l := fun l hl ↦ hx l (Finset.mem_insert_of_mem hl)
      have hsum_nn : 0 ≤ ∑ l ∈ s, x l := Finset.sum_nonneg hxs
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      have hmul : (1 + x i) * (1 + ∑ l ∈ s, x l) ≤ (1 + x i) * ∏ l ∈ s, (1 + x l) :=
        mul_le_mul_of_nonneg_left (ih hxs) (by linarith)
      nlinarith

/-- Lower bound `log₂(1 + ∑ l, x l) ≤ I_M^{IR}(x)` for nonnegative round SNRs `x l ≥ 0`. -/
theorem logb_one_add_sum_le_accumMutualInfo {M : ℕ} {x : Fin M → ℝ} (hx : ∀ l, 0 ≤ x l) :
    Real.logb 2 (1 + ∑ l : Fin M, x l) ≤ accumMutualInfo x := by
  rw [accumMutualInfo_eq_logb_prod hx]
  have hsum_pos : 0 < 1 + ∑ l : Fin M, x l := by
    have hnn : 0 ≤ ∑ l : Fin M, x l := Finset.sum_nonneg fun l _ ↦ hx l
    linarith
  exact Real.logb_le_logb_of_le one_lt_two hsum_pos
    (one_add_sum_le_prod_one_add Finset.univ fun l _ ↦ hx l)

/-- Upper bound `I_M^{IR}(x) ≤ M * log₂(1 + M⁻¹ * ∑ l, x l)` for `M ≥ 1` and nonnegative
round SNRs `x l ≥ 0`, proved via the weighted AM-GM inequality. -/
theorem accumMutualInfo_le_mul_logb {M : ℕ} (hM : 0 < M) {x : Fin M → ℝ}
    (hx : ∀ l, 0 ≤ x l) :
    accumMutualInfo x ≤ (M : ℝ) * Real.logb 2 (1 + (M : ℝ)⁻¹ * ∑ l : Fin M, x l) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  let w : Fin M → ℝ := fun _ ↦ (M : ℝ)⁻¹
  let z : Fin M → ℝ := fun l ↦ 1 + x l
  have hw_nn : ∀ l ∈ Finset.univ, 0 ≤ w l := fun _ _ ↦ inv_nonneg.mpr hM_pos.le
  have hw_sum : ∑ l : Fin M, w l = 1 := by simp [w, mul_inv_cancel₀ hM_ne]
  have hz_nn : ∀ l ∈ Finset.univ, 0 ≤ z l := fun l _ ↦ by dsimp [z]; linarith [hx l]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
  rw [Real.finsetProd_rpow Finset.univ z hz_nn (M : ℝ)⁻¹] at hamgm
  have hmean : ∑ l : Fin M, w l * z l = 1 + (M : ℝ)⁻¹ * ∑ l : Fin M, x l := by
    dsimp only [w, z]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hM_ne]
  have hprod_pos : 0 < ∏ l : Fin M, (1 + x l) :=
    Finset.prod_pos fun l _ ↦ by linarith [hx l]
  have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hprod_pos _)
    (hamgm.trans_eq hmean)
  have hlog_lhs : Real.logb 2 ((∏ l : Fin M, z l) ^ (M : ℝ)⁻¹) =
      (M : ℝ)⁻¹ * Real.logb 2 (∏ l : Fin M, (1 + x l)) := by
    rw [Real.logb, Real.logb, Real.log_rpow hprod_pos, mul_div_assoc]
  rw [hlog_lhs] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hM_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul, ← accumMutualInfo_eq_logb_prod hx] at hmul

/-- Outage-probability sandwich in mutual-information form for `M ≥ 1` and valid channel, power,
and noise parameters. -/
theorem outageProb_logb_sandwich {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (R : ℝ) :
    (snrLaw M σ lam P noise).real
        {x : Fin M → ℝ |
          (M : ℝ) * Real.logb 2 (1 + (M : ℝ)⁻¹ * ∑ l : Fin M, x l) < R} ≤
      outageProb M σ lam P noise R ∧
    outageProb M σ lam P noise R ≤
      (snrLaw M σ lam P noise).real
        {x : Fin M → ℝ | Real.logb 2 (1 + ∑ l : Fin M, x l) < R} := by
  have _ := isProbabilityMeasure_snrLaw hσ hlam hP hN
  rw [outageProb_eq_snrLaw]
  have hae : ∀ᵐ x ∂snrLaw M σ lam P noise, ∀ k, 0 ≤ x k := by
    rw [snrLaw_def]
    filter_upwards [ProbabilityTheory.ae_nonneg_corrExpMeasure _ _] with x hx k
    exact (hx k).le
  refine ⟨ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_),
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)⟩
  · filter_upwards [hae] with x hx hlt
    exact (accumMutualInfo_le_mul_logb hM hx).trans_lt hlt
  · filter_upwards [hae] with x hx hlt
    exact (logb_one_add_sum_le_accumMutualInfo hx).trans_lt hlt

/-- Outage-probability sandwich in terms of the total received SNR `Y = ∑ l, γ_l` for `M ≥ 1`
and valid channel, power, and noise parameters. -/
theorem outageProb_sandwich {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (R : ℝ) :
    (snrLaw M σ lam P noise).real
        {x : Fin M → ℝ | ∑ l : Fin M, x l < (M : ℝ) * ((2 : ℝ) ^ (R / (M : ℝ)) - 1)} ≤
      outageProb M σ lam P noise R ∧
    outageProb M σ lam P noise R ≤
      (snrLaw M σ lam P noise).real
        {x : Fin M → ℝ | ∑ l : Fin M, x l < (2 : ℝ) ^ R - 1} := by
  have _ := isProbabilityMeasure_snrLaw hσ hlam hP hN
  have hsand := outageProb_logb_sandwich hM hσ hlam hP hN R
  have hae : ∀ᵐ x ∂snrLaw M σ lam P noise, ∀ k, 0 ≤ x k := by
    rw [snrLaw_def]
    filter_upwards [ProbabilityTheory.ae_nonneg_corrExpMeasure _ _] with x hx k
    exact (hx k).le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlo_eq :
      {x : Fin M → ℝ | ∑ l : Fin M, x l < (M : ℝ) * ((2 : ℝ) ^ (R / (M : ℝ)) - 1)} =ᵐ[
        snrLaw M σ lam P noise]
      {x : Fin M → ℝ | (M : ℝ) * Real.logb 2 (1 + (M : ℝ)⁻¹ * ∑ l : Fin M, x l) < R} := by
    filter_upwards [hae] with x hx
    have hsum_nn : 0 ≤ ∑ l : Fin M, x l := Finset.sum_nonneg fun l _ ↦ hx l
    have hpos : 0 < 1 + (M : ℝ)⁻¹ * ∑ l : Fin M, x l := by positivity
    rw [← lt_div_iff₀' hM_pos, Real.logb_lt_iff_lt_rpow one_lt_two hpos,
      show (M : ℝ)⁻¹ * ∑ l : Fin M, x l = (∑ l : Fin M, x l) / (M : ℝ) by ring,
      ← lt_sub_iff_add_lt', div_lt_iff₀' hM_pos]
  have hhi_eq :
      {x : Fin M → ℝ | Real.logb 2 (1 + ∑ l : Fin M, x l) < R} =ᵐ[snrLaw M σ lam P noise]
      {x : Fin M → ℝ | ∑ l : Fin M, x l < (2 : ℝ) ^ R - 1} := by
    filter_upwards [hae] with x hx
    have hsum_nn : 0 ≤ ∑ l : Fin M, x l := Finset.sum_nonneg fun l _ ↦ hx l
    have hpos : 0 < 1 + ∑ l : Fin M, x l := by linarith
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hpos]
    constructor <;> intro h <;> linarith
  exact ⟨(measureReal_congr hlo_eq).trans_le hsand.1,
    hsand.2.trans_eq (measureReal_congr hhi_eq)⟩

end Sandwiches

/-! ### 2. Closed-Form CDF of the Sum of Correlated SNRs -/

section SumSnrCdf

/-- Correlation matrix `E` with diagonal entries `1` and off-diagonal entries
`|lam i| * |lam j| = √(ρ_{i,j})`. -/
def corrMatrixE {M : ℕ} (lam : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ProbabilityTheory.corrExpCorrMatrix lam

/-- Definitional unfolding of `corrMatrixE`. -/
theorem corrMatrixE_def {M : ℕ} (lam : Fin M → ℝ) :
    corrMatrixE lam = ProbabilityTheory.corrExpCorrMatrix lam := by
  rfl

/-- Entrywise evaluation of `corrMatrixE`. -/
@[simp, grind =]
theorem corrMatrixE_apply {M : ℕ} (lam : Fin M → ℝ) (i j : Fin M) :
    corrMatrixE lam i j = if i = j then 1 else |lam i| * |lam j| := by
  rw [corrMatrixE_def, ProbabilityTheory.corrExpCorrMatrix_apply]

/-- Identification of `corrMatrixE` with the entrywise square root of the squared-amplitude
time correlation coefficients `timeCorrCoeff M σ lam i j`. -/
theorem corrMatrixE_eq_sqrt_timeCorrCoeff {M : ℕ} {σ lam : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) :
    corrMatrixE lam = Matrix.of (fun i j ↦ √(timeCorrCoeff M σ lam i j)) := by
  ext i j
  rw [Matrix.of_apply, corrMatrixE_apply]
  split_ifs with hij
  · subst hij
    rw [timeCorrCoeff_self_eq_one hσ hlam i, Real.sqrt_one]
  · rw [(timeCorrCoeff_eq_of_ne hσ hlam hij).1,
      show lam i ^ 2 * lam j ^ 2 = (|lam i| * |lam j|) ^ 2 by rw [mul_pow, sq_abs, sq_abs],
      Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _))]

/-- Positive definiteness of `corrMatrixE lam` whenever `∀ k, |lam k| < 1`. -/
theorem corrMatrixE_posDef {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, |lam k| < 1) :
    (corrMatrixE lam).PosDef := by
  rw [corrMatrixE_def]
  exact ProbabilityTheory.corrExpCorrMatrix_posDef hlam

/-- Scaled SNR correlation matrix `B = F * E` where `F = Matrix.diagonal (snrMean P noise σ)`
and `E = corrMatrixE lam`. -/
def snrMatrixB {M : ℕ} (σ lam P noise : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (snrMean P noise σ) * corrMatrixE lam

/-- Definitional unfolding of `snrMatrixB`. -/
theorem snrMatrixB_def {M : ℕ} (σ lam P noise : Fin M → ℝ) :
    snrMatrixB σ lam P noise = Matrix.diagonal (snrMean P noise σ) * corrMatrixE lam := by
  rfl

/-- Entrywise evaluation of `snrMatrixB`. -/
@[simp, grind =]
theorem snrMatrixB_apply {M : ℕ} (σ lam P noise : Fin M → ℝ) (i j : Fin M) :
    snrMatrixB σ lam P noise i j =
      (2 * σ i ^ 2 * (P i / noise i)) * (if i = j then 1 else |lam i| * |lam j|) := by
  rw [snrMatrixB_def, Matrix.diagonal_mul, snrMean_apply, corrMatrixE_apply]

/-- Eigenvalues `δ_k` of `snrMatrixB σ lam P noise` (equivalently of its positive definite
symmetrization `F^{1/2} * E * F^{1/2}`). -/
def sumSnrEigenvalue {M : ℕ} (σ lam P noise : Fin M → ℝ) (k : Fin M) : ℝ :=
  ProbabilityTheory.corrSumEigenvalue (snrMean P noise σ) lam k

/-- Definitional unfolding of `sumSnrEigenvalue`. -/
theorem sumSnrEigenvalue_def {M : ℕ} (σ lam P noise : Fin M → ℝ) :
    sumSnrEigenvalue σ lam P noise =
      ProbabilityTheory.corrSumEigenvalue (snrMean P noise σ) lam := by
  rfl

/-- Coordinatewise evaluation of `sumSnrEigenvalue`. -/
@[simp, grind =]
theorem sumSnrEigenvalue_apply {M : ℕ} (σ lam P noise : Fin M → ℝ) (k : Fin M) :
    sumSnrEigenvalue σ lam P noise k =
      ProbabilityTheory.corrSumEigenvalue (snrMean P noise σ) lam k := by
  rfl

/-- Strict positivity of every eigenvalue `sumSnrEigenvalue σ lam P noise k` under valid channel,
power, and noise parameters. -/
theorem sumSnrEigenvalue_pos {M : ℕ} {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) (k : Fin M) :
    0 < sumSnrEigenvalue σ lam P noise k := by
  rw [sumSnrEigenvalue_apply]
  exact ProbabilityTheory.corrSumEigenvalue_pos (snrMean_pos hσ hP hN) hlam k

/-- Strict positivity of `(snrMatrixB σ lam P noise).det` under valid channel, power, and noise
parameters. -/
theorem det_snrMatrixB_pos {M : ℕ} {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) :
    0 < (snrMatrixB σ lam P noise).det := by
  rw [snrMatrixB_def, corrMatrixE_def,
    ← ProbabilityTheory.prod_corrSumEigenvalue_eq_det (fun k ↦ (snrMean_pos hσ hP hN k).le)]
  exact Finset.prod_pos fun k _ ↦
    ProbabilityTheory.corrSumEigenvalue_pos (snrMean_pos hσ hP hN) hlam k

/-- Closed-form CDF of the total received SNR `Y = ∑ l, γ_l` in terms of the confluent
Lauricella function `Φ₂^(M)` for `M ≥ 1` and `y ≥ 0`. -/
theorem sumSnrCdf_eq_lauricellaPhi2 {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) {y : ℝ} (hy : 0 ≤ y) :
    (snrLaw M σ lam P noise).real {x : Fin M → ℝ | ∑ l : Fin M, x l < y} =
      (y ^ M / ((snrMatrixB σ lam P noise).det * Real.Gamma ((M : ℝ) + 1))) *
        Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun k : Fin M ↦ -(y / sumSnrEigenvalue σ lam P noise k)) := by
  rw [snrLaw_def,
    ProbabilityTheory.corrExpMeasure_real_sum_lt_eq_lauricellaPhi2 hM
      (snrMean_pos hσ hP hN) hlam hy,
    ← Real.Gamma_nat_eq_factorial M, ← corrMatrixE_def, ← snrMatrixB_def]
  simp_rw [sumSnrEigenvalue_apply]

/-- Strict positivity `0 < Pr(∑ l, γ_l < y)` for `M ≥ 1`, `y > 0`, and valid parameters. -/
theorem sumSnrCdf_pos {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) {y : ℝ} (hy : 0 < y) :
    0 < (snrLaw M σ lam P noise).real {x : Fin M → ℝ | ∑ l : Fin M, x l < y} := by
  rw [sumSnrCdf_eq_lauricellaPhi2 hM hσ hlam hP hN hy.le]
  have hdet : 0 < (snrMatrixB σ lam P noise).det := det_snrMatrixB_pos hσ hlam hP hN
  have hgam : 0 < Real.Gamma ((M : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hphi :
      0 < Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
        (fun k : Fin M ↦ -(y / sumSnrEigenvalue σ lam P noise k)) := by
    simpa only [sumSnrEigenvalue_apply] using
      ProbabilityTheory.lauricellaPhi2_one_nat_succ_pos_of_nonpos hM
        (fun k ↦ sumSnrEigenvalue_pos hσ hlam hP hN k) hy
  exact mul_pos (div_pos (pow_pos hy M) (mul_pos hdet hgam)) hphi

/-- Strict positivity `0 < outageProb M σ lam P noise R` for `M ≥ 1`, `R > 0`, and valid
parameters. -/
theorem outageProb_pos {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) {R : ℝ} (hR : 0 < R) :
    0 < outageProb M σ lam P noise R := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hy_pos : 0 < (M : ℝ) * ((2 : ℝ) ^ (R / (M : ℝ)) - 1) :=
    mul_pos hM_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR hM_pos)))
  exact (sumSnrCdf_pos hM hσ hlam hP hN hy_pos).trans_le
    (outageProb_sandwich hM hσ hlam hP hN R).1

end SumSnrCdf

/-! ### 3. Full Diversity Order under Equal Transmit SNR -/

section DiversityOrder

/-- Mean received SNR `2 * σ_k² * γ_T` in round `k` under equal per-round transmit SNR
`P_k / 𝓝_k = γ_T`. -/
def equalSnrMean {M : ℕ} (σ : Fin M → ℝ) (γT : ℝ) (k : Fin M) : ℝ :=
  2 * σ k ^ 2 * γT

/-- Definitional unfolding of `equalSnrMean`. -/
theorem equalSnrMean_def {M : ℕ} (σ : Fin M → ℝ) (γT : ℝ) :
    equalSnrMean σ γT = fun k ↦ 2 * σ k ^ 2 * γT := by
  rfl

/-- Coordinatewise evaluation of `equalSnrMean`. -/
@[simp, grind =]
theorem equalSnrMean_apply {M : ℕ} (σ : Fin M → ℝ) (γT : ℝ) (k : Fin M) :
    equalSnrMean σ γT k = 2 * σ k ^ 2 * γT := by
  rfl

/-- Pointwise identification of `snrMean` with `equalSnrMean` when `P j = γ_T * noise j` and
`noise k ≠ 0`. -/
theorem snrMean_equalSnr {M : ℕ} {σ noise : Fin M → ℝ} {γT : ℝ} {k : Fin M}
    (hk : noise k ≠ 0) :
    snrMean (fun j ↦ γT * noise j) noise σ k = equalSnrMean σ γT k := by
  rw [snrMean_apply, equalSnrMean_apply, mul_div_cancel_right₀ γT hk]

private lemma snrMean_equalSnr_fun {M : ℕ} {σ noise : Fin M → ℝ} (hN : ∀ k, noise k ≠ 0)
    (γT : ℝ) :
    snrMean (fun k ↦ γT * noise k) noise σ = equalSnrMean σ γT :=
  funext fun k ↦ snrMean_equalSnr (hN k)

private lemma snrMatrixB_equalSnr {M : ℕ} {σ lam noise : Fin M → ℝ}
    (hN : ∀ k, noise k ≠ 0) (γT : ℝ) :
    snrMatrixB σ lam (fun k ↦ γT * noise k) noise =
      γT • (Matrix.diagonal (equalSnrMean σ 1) * corrMatrixE lam) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, snrMatrixB_def, Matrix.diagonal_mul,
    Matrix.diagonal_mul, snrMean_equalSnr_fun hN, equalSnrMean_apply, equalSnrMean_apply]
  ring

private lemma det_baseMatrixG_pos {M : ℕ} {σ lam : Fin M → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) :
    0 < (Matrix.diagonal (equalSnrMean σ 1) * corrMatrixE lam).det := by
  rw [Matrix.det_mul, Matrix.det_diagonal]
  have hdiag : 0 < ∏ k : Fin M, equalSnrMean σ 1 k :=
    Finset.prod_pos fun k _ ↦ by
      rw [equalSnrMean_apply]
      exact mul_pos (mul_pos two_pos (sq_pos_of_pos (hσ k))) one_pos
  exact mul_pos hdiag (corrMatrixE_posDef hlam).det_pos

/-- High-SNR limit `log (det B) / log γ_T → M` under equal per-round transmit SNR
`P k = γ_T * noise k`. -/
theorem tendsto_log_det_B_div_log {M : ℕ} {σ lam noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hN : ∀ k, 0 < noise k) :
    Tendsto (fun γT : ℝ ↦
      Real.log ((snrMatrixB σ lam (fun k ↦ γT * noise k) noise).det) / Real.log γT)
      atTop (𝓝 (M : ℝ)) := by
  let G := Matrix.diagonal (equalSnrMean σ 1) * corrMatrixE lam
  have hG_pos : 0 < G.det := det_baseMatrixG_pos hσ hlam
  have hN_ne : ∀ k, noise k ≠ 0 := fun k ↦ (hN k).ne'
  have hlim_tail : Tendsto (fun γT : ℝ ↦ (M : ℝ) + Real.log G.det / Real.log γT)
      atTop (𝓝 (M : ℝ)) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine hlim_tail.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with γT hγT
  have hdet : (snrMatrixB σ lam (fun k ↦ γT * noise k) noise).det = γT ^ M * G.det := by
    rw [snrMatrixB_equalSnr hN_ne γT, Matrix.det_smul, Fintype.card_fin]
  rw [hdet, Real.log_mul (pow_pos (zero_lt_one.trans hγT) M).ne' hG_pos.ne', Real.log_pow,
    add_div, mul_div_cancel_right₀ _ (Real.log_pos hγT).ne']

/-- High-SNR limit `Φ₂^(M)(1, …, 1; M + 1; -y / δ) → 1` under equal per-round transmit SNR
`P k = γ_T * noise k`. -/
theorem tendsto_lauricellaPhi2_atTop {M : ℕ} {σ lam noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hN : ∀ k, 0 < noise k) (y : ℝ) :
    Tendsto (fun γT : ℝ ↦
      Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
        (fun k : Fin M ↦
          -(y / sumSnrEigenvalue σ lam (fun j ↦ γT * noise j) noise k)))
      atTop (𝓝 1) := by
  let C : ℝ := ∑ k : Fin M,
    (ProbabilityTheory.corrSumEigenvalue (equalSnrMean σ 1) lam k)⁻¹
  have hN_ne : ∀ k, noise k ≠ 0 := fun k ↦ (hN k).ne'
  have harg_zero : Tendsto (fun γT : ℝ ↦ |y| * γT⁻¹ * C) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := |y|)).mul tendsto_inv_atTop_zero).mul
        (tendsto_const_nhds (x := C))
  have hexp_zero : Tendsto (fun γT : ℝ ↦ Real.exp (|y| * γT⁻¹ * C) - 1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.exp_zero, sub_self] using
      (Real.continuous_exp.continuousAt.tendsto.comp harg_zero).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γT hγT
  let z : Fin M → ℝ := fun k ↦
    -(y / sumSnrEigenvalue σ lam (fun j ↦ γT * noise j) noise k)
  have hδ_pos := sumSnrEigenvalue_pos hσ hlam (fun k ↦ mul_pos hγT (hN k)) hN
  have heq_mean : (fun j : Fin M ↦ γT * equalSnrMean σ 1 j) = equalSnrMean σ γT :=
    funext fun j ↦ by rw [equalSnrMean_apply, equalSnrMean_apply]; ring
  have hsum_abs : ∑ k : Fin M, |z k| = |y| * γT⁻¹ * C := by
    have hterm : ∀ k : Fin M,
        |z k| = |y| * (ProbabilityTheory.corrSumEigenvalue
          (fun j ↦ γT * equalSnrMean σ 1 j) lam k)⁻¹ := fun k ↦ by
      dsimp only [z]
      rw [abs_neg, abs_div, abs_of_pos (hδ_pos k), div_eq_mul_inv, sumSnrEigenvalue_apply,
        snrMean_equalSnr_fun hN_ne, heq_mean]
    simp_rw [hterm, ← Finset.mul_sum,
      ProbabilityTheory.sum_inv_corrSumEigenvalue_smul hγT (μ := equalSnrMean σ 1) (lam := lam)]
    dsimp only [C]
    ring
  rw [Real.norm_eq_abs, ← hsum_abs]
  exact ProbabilityTheory.abs_lauricellaPhi2_one_sub_one_le_exp_sub_one M z

/-- High-SNR limit `log (Φ₂^(M)(1, …, 1; M + 1; -y / δ)) / log γ_T → 0` under equal
per-round transmit SNR `P k = γ_T * noise k`. -/
theorem tendsto_log_lauricellaPhi2_div_log {M : ℕ} {σ lam noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hN : ∀ k, 0 < noise k) (y : ℝ) :
    Tendsto (fun γT : ℝ ↦
      Real.log (Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
        (fun k : Fin M ↦
          -(y / sumSnrEigenvalue σ lam (fun j ↦ γT * noise j) noise k))) / Real.log γT)
      atTop (𝓝 0) := by
  have hlog_phi :
      Tendsto (fun γT : ℝ ↦
        Real.log (Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun k : Fin M ↦
            -(y / sumSnrEigenvalue σ lam (fun j ↦ γT * noise j) noise k))))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_lauricellaPhi2_atTop hσ hlam hN y)
  exact hlog_phi.div_atTop Real.tendsto_log_atTop

private lemma tendsto_neg_log_sumSnrCdf_div_log {M : ℕ} (hM : 0 < M)
    {σ lam noise : Fin M → ℝ} (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1)
    (hN : ∀ k, 0 < noise k) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun γT : ℝ ↦
      -Real.log ((snrLaw M σ lam (fun k ↦ γT * noise k) noise).real
        {x : Fin M → ℝ | ∑ l : Fin M, x l < y}) / Real.log γT)
      atTop (𝓝 (M : ℝ)) := by
  have h1 := tendsto_log_det_B_div_log hσ hlam hN
  have h2 : Tendsto (fun γT : ℝ ↦
      Real.log (y ^ M / Real.Gamma ((M : ℝ) + 1)) / Real.log γT) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h3 := tendsto_log_lauricellaPhi2_div_log hσ hlam hN y
  have hlim : Tendsto (fun γT : ℝ ↦
      Real.log ((snrMatrixB σ lam (fun k ↦ γT * noise k) noise).det) / Real.log γT -
        Real.log (y ^ M / Real.Gamma ((M : ℝ) + 1)) / Real.log γT -
        Real.log (Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
          (fun k : Fin M ↦
            -(y / sumSnrEigenvalue σ lam (fun j ↦ γT * noise j) noise k))) / Real.log γT)
      atTop (𝓝 (M : ℝ)) := by
    simpa only [sub_zero] using (h1.sub h2).sub h3
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γT hγT
  have hP : ∀ k, 0 < γT * noise k := fun k ↦ mul_pos hγT (hN k)
  rw [sumSnrCdf_eq_lauricellaPhi2 hM hσ hlam hP hN hy.le]
  have hdet_pos : 0 < (snrMatrixB σ lam (fun k ↦ γT * noise k) noise).det :=
    det_snrMatrixB_pos hσ hlam hP hN
  have hnum_pos : 0 < y ^ M / Real.Gamma ((M : ℝ) + 1) :=
    div_pos (pow_pos hy M) (Real.Gamma_pos_of_pos (by positivity))
  have hphi_pos :
      0 < Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ 1) ((M : ℝ) + 1)
        (fun k : Fin M ↦ -(y / sumSnrEigenvalue σ lam (fun j ↦ γT * noise j) noise k)) := by
    simpa only [sumSnrEigenvalue_apply] using
      ProbabilityTheory.lauricellaPhi2_one_nat_succ_pos_of_nonpos hM
        (fun k ↦ sumSnrEigenvalue_pos hσ hlam hP hN k) hy
  have hpre_eq :
      y ^ M / ((snrMatrixB σ lam (fun k ↦ γT * noise k) noise).det *
        Real.Gamma ((M : ℝ) + 1)) =
        (y ^ M / Real.Gamma ((M : ℝ) + 1)) /
          (snrMatrixB σ lam (fun k ↦ γT * noise k) noise).det := by
    ring
  rw [hpre_eq, Real.log_mul (div_pos hnum_pos hdet_pos).ne' hphi_pos.ne',
    Real.log_div hnum_pos.ne' hdet_pos.ne']
  ring

/-- **Full diversity order of HARQ-IR**: for `M ≥ 1`, `R > 0`, positive channel scales `σ k > 0`,
positive noise variances `noise k > 0`, and sub-unity time-correlation parameters `|lam k| < 1`,
the outage diversity order under equal transmit SNR `P k = γ_T * noise k` equals `M`. -/
theorem diversityOrder_eq_M {M : ℕ} (hM : 0 < M) {σ lam noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hN : ∀ k, 0 < noise k)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun γT : ℝ ↦
      -Real.log (outageProb M σ lam (fun k ↦ γT * noise k) noise R) / Real.log γT)
      atTop (𝓝 (M : ℝ)) := by
  let y₁ : ℝ := (M : ℝ) * ((2 : ℝ) ^ (R / (M : ℝ)) - 1)
  let y₂ : ℝ := (2 : ℝ) ^ R - 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hy₁ : 0 < y₁ :=
    mul_pos hM_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR hM_pos)))
  have hy₂ : 0 < y₂ := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_neg_log_sumSnrCdf_div_log hM hσ hlam hN hy₂)
    (tendsto_neg_log_sumSnrCdf_div_log hM hσ hlam hN hy₁) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γT hγT
    have hP : ∀ k, 0 < γT * noise k := fun k ↦ mul_pos (zero_lt_one.trans hγT) (hN k)
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (outageProb_pos hM hσ hlam hP hN hR)
        (outageProb_sandwich hM hσ hlam hP hN R).2))
      (Real.log_pos hγT).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γT hγT
    have hP : ∀ k, 0 < γT * noise k := fun k ↦ mul_pos (zero_lt_one.trans hγT) (hN k)
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (sumSnrCdf_pos hM hσ hlam hP hN hy₁)
        (outageProb_sandwich hM hσ hlam hP hN R).1))
      (Real.log_pos hγT).le

/-- Asymptotic factorization `P_{out}^{IR}(M) = c(γ_T) * γ_T ^ (-M)` with slowly varying
prefactor satisfying `log (c(γ_T)) / log γ_T → 0` as `γ_T → ∞`. -/
theorem outageProb_asymp_factor {M : ℕ} (hM : 0 < M) {σ lam noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hN : ∀ k, 0 < noise k)
    {R : ℝ} (hR : 0 < R) :
    let c : ℝ → ℝ :=
      fun γT ↦ γT ^ M * outageProb M σ lam (fun k ↦ γT * noise k) noise R
    (∀ γT : ℝ, 0 < γT →
      outageProb M σ lam (fun k ↦ γT * noise k) noise R = c γT * γT ^ (-(M : ℤ))) ∧
    Tendsto (fun γT : ℝ ↦ Real.log (c γT) / Real.log γT) atTop (𝓝 0) := by
  intro c
  refine ⟨fun γT hγT ↦ ?_, ?_⟩
  · dsimp only [c]
    rw [zpow_neg, zpow_natCast, mul_comm (γT ^ M), mul_assoc,
      mul_inv_cancel₀ (pow_pos hγT M).ne', mul_one]
  · have hlim : Tendsto (fun γT : ℝ ↦
        (M : ℝ) - (-Real.log (outageProb M σ lam (fun k ↦ γT * noise k) noise R) /
          Real.log γT)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := (M : ℝ))).sub (diversityOrder_eq_M hM hσ hlam hN hR)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γT hγT
    have hγT_pos : 0 < γT := zero_lt_one.trans hγT
    have hout_pos := outageProb_pos hM hσ hlam (fun k ↦ mul_pos hγT_pos (hN k)) hN hR
    dsimp only [c]
    rw [Real.log_mul (pow_pos hγT_pos M).ne' hout_pos.ne', Real.log_pow, add_div,
      mul_div_cancel_right₀ _ (Real.log_pos hγT).ne']
    ring

end DiversityOrder

/-! ### 4. Remark: Fully Correlated Rayleigh Channels (`ρ_{k,l} = 1`) -/

section FullyCorrelated

/-- Outage probability under a fully correlated (`ρ_{k,l} = 1`) quasi-static Rayleigh channel
where all `M` rounds share a single fading amplitude `h ~ Rayleigh(σ)` (`E[h²] = 2 σ²`) and
equal transmit SNR `γ_T`. -/
def fullyCorrelatedOutageProb (M : ℕ) (σ γT R : ℝ) : ℝ :=
  (ProbabilityTheory.rayleighMeasure σ).real
    {h : ℝ | (M : ℝ) * roundMutualInfo (h ^ 2 * γT) < R}

/-- Definitional unfolding of `fullyCorrelatedOutageProb`. -/
theorem fullyCorrelatedOutageProb_def (M : ℕ) (σ γT R : ℝ) :
    fullyCorrelatedOutageProb M σ γT R =
      (ProbabilityTheory.rayleighMeasure σ).real
        {h : ℝ | (M : ℝ) * roundMutualInfo (h ^ 2 * γT) < R} := by
  rfl

/-- Closed-form outage probability under fully correlated Rayleigh fading for `M ≥ 1`, `σ > 0`,
`γ_T > 0`, and `R ≥ 0`. -/
theorem fullyCorrelatedOutageProb_eq {M : ℕ} (hM : 0 < M) {σ γT R : ℝ}
    (hσ : 0 < σ) (hγT : 0 < γT) (hR : 0 ≤ R) :
    fullyCorrelatedOutageProb M σ γT R =
      1 - Real.exp (-((2 : ℝ) ^ (R / (M : ℝ)) - 1) / (2 * σ ^ 2 * γT)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let u : ℝ := ((2 : ℝ) ^ (R / (M : ℝ)) - 1) / γT
  have hu : 0 ≤ u :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (div_nonneg hR hM_pos.le))) hγT.le
  have hset_eq :
      {h : ℝ | (M : ℝ) * roundMutualInfo (h ^ 2 * γT) < R} =
        (fun h : ℝ ↦ h ^ 2) ⁻¹' Set.Iio u := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, roundMutualInfo_def]
    have hpos : 0 < 1 + h ^ 2 * γT := by positivity
    rw [← lt_div_iff₀' hM_pos, Real.logb_lt_iff_lt_rpow one_lt_two hpos]
    constructor <;> intro hlt
    · exact (lt_div_iff₀ hγT).mpr (by linarith)
    · linarith [(lt_div_iff₀ hγT).mp hlt]
  have _ : IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure σ) :=
    ProbabilityTheory.isProbabilityMeasure_rayleighMeasure hσ
  have hr : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (2 * σ ^ 2)⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  rw [fullyCorrelatedOutageProb_def, hset_eq, measureReal_def,
    ← Measure.map_apply (by fun_prop : Measurable fun h : ℝ ↦ h ^ 2) measurableSet_Iio,
    ProbabilityTheory.rayleighMeasure_map_sq hσ, ← measureReal_def,
    measureReal_congr Iio_ae_eq_Iic, ← compl_Ioi, measureReal_compl measurableSet_Ioi,
    probReal_univ, TauCeti.Probability.measureReal_Ioi_expMeasure hr u,
    ite_eq_left_iff.mpr fun h ↦ absurd hu h]
  congr 2
  dsimp only [u]
  field_simp [hσ.ne', hγT.ne']

private lemma tendsto_neg_log_one_sub_exp_neg_div_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun γT : ℝ ↦ -Real.log (1 - Real.exp (-(a / γT))) / Real.log γT)
      atTop (𝓝 1) := by
  have hlo : Tendsto (fun γT : ℝ ↦ 1 - Real.log a / Real.log γT) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hhi : Tendsto (fun γT : ℝ ↦ 1 - Real.log (a / 2) / Real.log γT) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (max a 1)] with γT hγT
    have hγT_gt1 : 1 < γT := (le_max_right a 1).trans_lt hγT
    have hγT_pos : 0 < γT := zero_lt_one.trans hγT_gt1
    have hlog_pos : 0 < Real.log γT := Real.log_pos hγT_gt1
    have hupper : 1 - Real.exp (-(a / γT)) ≤ a / γT := by
      linarith [Real.add_one_le_exp (-(a / γT))]
    have hout_pos : 0 < 1 - Real.exp (-(a / γT)) := by
      rw [sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
      exact div_pos ha hγT_pos
    have hlog_le : Real.log (1 - Real.exp (-(a / γT))) ≤ Real.log a - Real.log γT := by
      rw [← Real.log_div ha.ne' hγT_pos.ne']
      exact Real.log_le_log hout_pos hupper
    rw [show 1 - Real.log a / Real.log γT = -(Real.log a - Real.log γT) / Real.log γT by
      field_simp [hlog_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog_le) hlog_pos.le
  · filter_upwards [eventually_gt_atTop (max a 1)] with γT hγT
    have hγT_gt1 : 1 < γT := (le_max_right a 1).trans_lt hγT
    have hγT_gt_a : a < γT := (le_max_left a 1).trans_lt hγT
    have hγT_pos : 0 < γT := zero_lt_one.trans hγT_gt1
    have hlog_pos : 0 < Real.log γT := Real.log_pos hγT_gt1
    set x : ℝ := a / γT
    have hx_pos : 0 < x := div_pos ha hγT_pos
    have hx_lt1 : x < 1 := (div_lt_one hγT_pos).mpr hγT_gt_a
    have h1x_pos : 0 < 1 + x := by linarith
    have hexp_inv : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ h1x_pos (by linarith [Real.add_one_le_exp x])
    have hlower : a / (2 * γT) ≤ 1 - Real.exp (-x) := by
      have h1 : x / 2 ≤ x / (1 + x) :=
        div_le_div_of_nonneg_left hx_pos.le h1x_pos (by linarith)
      have h2 : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp [h1x_pos.ne']; ring
      have h3 : x / 2 = a / (2 * γT) := by dsimp only [x]; ring
      linarith
    have hlog_ge : Real.log (a / 2) - Real.log γT ≤ Real.log (1 - Real.exp (-x)) := by
      rw [← Real.log_div (half_pos ha).ne' hγT_pos.ne', show a / 2 / γT = a / (2 * γT) by ring]
      exact Real.log_le_log (div_pos ha (by positivity)) hlower
    rw [show 1 - Real.log (a / 2) / Real.log γT =
        -(Real.log (a / 2) - Real.log γT) / Real.log γT by
      field_simp [hlog_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (neg_le_neg hlog_ge) hlog_pos.le

/-- Under fully correlated Rayleigh fading (`ρ_{k,l} = 1`), the diversity order collapses to
`1` for any `M ≥ 1`, `σ > 0`, and `R > 0`. -/
theorem fullyCorrelated_diversityOrder_eq_one {M : ℕ} (hM : 0 < M) {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 < R) :
    Tendsto (fun γT : ℝ ↦ -Real.log (fullyCorrelatedOutageProb M σ γT R) / Real.log γT)
      atTop (𝓝 1) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let a : ℝ := ((2 : ℝ) ^ (R / (M : ℝ)) - 1) / (2 * σ ^ 2)
  have ha : 0 < a :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR hM_pos))) (by positivity)
  refine (tendsto_neg_log_one_sub_exp_neg_div_atTop ha).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γT hγT
  rw [fullyCorrelatedOutageProb_eq hM hσ hγT hR.le,
    show -((2 : ℝ) ^ (R / (M : ℝ)) - 1) / (2 * σ ^ 2 * γT) = -(a / γT) by dsimp only [a]; ring]

end FullyCorrelated

end Papers.arxiv_2209_14767

end
