module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Pinson, "Distributionally Robust
   Trading Strategies for Renewable Energy Producers", arXiv:2209.08639 (v3),
   https://arxiv.org/abs/2209.08639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08639.BernoulliRobust
public import Papers.arxiv_2209_08639.Evaluation
public import Papers.arxiv_2209_08639.FsdRobust

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Concrete `Beta(2, 6)` Benchmark Witnesses and Remark 2 Counterexample

This module collects the concrete `Beta(2, 6)` benchmark verifications for Proposition 1, Theorem 1,
and Theorem 2 (including all three Figure 2 parameter regimes and level-adjusted ambiguity) together
with the forward-revenue counterexample for Remark 2, re-exporting `FsdRobust` and
`BernoulliRobust`:

1. **Concrete `Beta(2, 6)` CDF and witnesses**: closed-form CDF `1 - (1 - x) ^ 6 * (1 + 6 * x)` on
   `[0, 1]`, exact value `4547 / 8192` at the mean `1 / 4`, and intended-domain witnesses
   inhabiting Proposition 1, Theorem 1 (double-power), all three Figure 2 regimes for Theorem 2, and
   level-adjusted Bernoulli ambiguity.
2. **Source discrepancies (Remark 2)**: `integral_id_le_of_cdf_le` and
   `worstCaseMeasure_not_max_neg_revenue` refuting the remark that `F^{\mathrm{ws}}` maximizes
   `𝔼[-R]` when retaining `-π_s * ω`.

## Main declarations

* `Papers.arxiv_2209_08639.cdf_betaTwoSix_of_mem_Icc`,
  `Papers.arxiv_2209_08639.cdf_betaTwoSix_quarter`,
  `Papers.arxiv_2209_08639.betaTwoSix_prop1_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo1_doublePower_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelA_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelB_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelC_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_levelAdjusted_witness`: exact `Beta(2, 6)` CDF and
  non-vacuity witnesses across Proposition 1, Theorem 1, and Theorem 2.
* `Papers.arxiv_2209_08639.integral_id_le_of_cdf_le`,
  `Papers.arxiv_2209_08639.worstCaseMeasure_not_max_neg_revenue`: FSD mean monotonicity and
  explicit forward-revenue counterexample on `[U[1/4, 1], U[0, 3/4]]`.

## Source correspondence

* Section 3.2 (`fig:DRnewsvendor-example`, Fig. 2) and Section 4 (`Beta(2, 6)` benchmark) of
  `arXiv:2209.08639v3` (`main.tex`, lines 459, 480, 499):
  `Papers.arxiv_2209_08639.cdf_betaTwoSix_of_mem_Icc`,
  `Papers.arxiv_2209_08639.cdf_betaTwoSix_quarter`,
  `Papers.arxiv_2209_08639.betaTwoSix_prop1_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo1_doublePower_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelA_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelB_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_uniform_panelC_witness`,
  `Papers.arxiv_2209_08639.betaTwoSix_theo2_levelAdjusted_witness`.
* Section 3.1 (Remark 2) of `arXiv:2209.08639v3` (`main.tex`,
  lines 394–395): `Papers.arxiv_2209_08639.integral_id_le_of_cdf_le`,
  `Papers.arxiv_2209_08639.worstCaseMeasure_not_max_neg_revenue`.

## Formalization Notes

* In Remark 2 (`main.tex`, Section 3.1, lines 394–395), shifting the
  right tail from `\hat{F}_\omega` to `\underline{F}_\omega` is stated to minimize forward revenue
  `\pi_s \omega` and yield the same worst-case distribution `F^{\mathrm{ws}}` whether or not
  `-\pi_s \omega` is retained. By FSD (`integral_id_le_of_cdf_le`), shifting to
  `\underline{F}_\omega` increases `\mathbb{E}[\omega]`, so for realistic spreads
  `0 < \pi_b < \pi_s`, `worstCaseMeasure` fails to maximize `\mathbb{E}[-R]`
  (`worstCaseMeasure_not_max_neg_revenue`). Theorem 1 holds for the normalized opportunity cost
  `\mathcal{L}` after dropping `-\pi_s \omega` (proved in `FsdRobust.lean`).
-/

public section

namespace Papers.arxiv_2209_08639

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Concrete `Beta(2, 6)` intended-domain witnesses (Fig. 2 & Section 4) -/

section BetaWitnesses

/-- Closed-form cumulative distribution function of `Beta(2, 6)` on `[0, 1]`:
`cdf (betaMeasure 2 6) x = 1 - (1 - x) ^ 6 * (1 + 6 * x)`. -/
theorem cdf_betaTwoSix_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) x =
      1 - (1 - x) ^ 6 * (1 + 6 * x) := by
  rw [TauCeti.Probability.cdf_betaMeasure_eq (by norm_num) (by norm_num) x,
    show (2 : ℝ) = 1 + 1 by norm_num,
    TauCeti.regularizedIncompleteBeta_add_one_left one_pos (by norm_num) hx.1 hx.2,
    TauCeti.regularizedIncompleteBeta_one_left (by norm_num) hx.1 hx.2,
    ProbabilityTheory.beta_one_left (by norm_num)]
  norm_cast
  ring

/-- Exact value of `cdf (betaMeasure 2 6)` at the mean `1 / 4`: `4547 / 8192`. -/
theorem cdf_betaTwoSix_quarter :
    ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) (1 / 4) = 4547 / 8192 := by
  rw [cdf_betaTwoSix_of_mem_Icc ⟨by norm_num, by norm_num⟩]
  norm_num

private lemma continuous_cdf_betaTwoSix :
    Continuous (ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6)) :=
  TauCeti.Probability.continuous_cdf_betaMeasure (by norm_num) (by norm_num)

private lemma betaTwoSix_quantile_lt_mean {τ : ℝ} (h0 : 0 < τ) (hτ : τ < 4547 / 8192) :
    (ProbabilityTheory.betaMeasure 2 6).quantile τ <
      ∫ ω, ω ∂(ProbabilityTheory.betaMeasure 2 6) := by
  rw [integral_id_betaTwoSix]
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have hτ1 : τ < 1 := hτ.trans (by norm_num)
  have hmem := ordConnected_Icc.quantile_mem
    (ae_mem_Icc_of_support_Icc betaTwoSix_support_Icc) h0 hτ1
  have hcdf_q := Measure.cdf_quantile _ continuous_cdf_betaTwoSix h0 hτ1
  by_contra! hge
  have hmono := strictMonoOn_cdf_betaTwoSix.monotoneOn ⟨by norm_num, by norm_num⟩ hmem hge
  rw [cdf_betaTwoSix_quarter, hcdf_q] at hmono; linarith

private lemma mean_lt_betaTwoSix_quantile {τ : ℝ} (hτ : 4547 / 8192 < τ) (h1 : τ < 1) :
    ∫ ω, ω ∂(ProbabilityTheory.betaMeasure 2 6) <
      (ProbabilityTheory.betaMeasure 2 6).quantile τ := by
  rw [integral_id_betaTwoSix]
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have h0 : 0 < τ := lt_trans (by norm_num) hτ
  have hmem := ordConnected_Icc.quantile_mem
    (ae_mem_Icc_of_support_Icc betaTwoSix_support_Icc) h0 h1
  have hcdf_q := Measure.cdf_quantile _ continuous_cdf_betaTwoSix h0 h1
  by_contra! hle
  have hmono := strictMonoOn_cdf_betaTwoSix.monotoneOn hmem ⟨by norm_num, by norm_num⟩ hle
  rw [cdf_betaTwoSix_quarter, hcdf_q] at hmono; linarith

/-- Concrete `Beta(2, 6)` quantile-optimality witness at `τ = 3 / 4`: the optimal offer
`(betaMeasure 2 6).quantile (3 / 4)` lies strictly in `(1 / 4, 1)` and globally minimizes
`expectedBernoulliLoss (betaMeasure 2 6) (3 / 4)`. -/
theorem betaTwoSix_prop1_witness :
    let μ := ProbabilityTheory.betaMeasure 2 6
    μ.quantile (3 / 4) ∈ Set.Ioo (1 / 4 : ℝ) 1 ∧
      IsMinOn (expectedBernoulliLoss μ (3 / 4)) Set.univ (μ.quantile (3 / 4)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have hq_gt : 1 / 4 < (ProbabilityTheory.betaMeasure 2 6).quantile (3 / 4) := by
    simpa only [integral_id_betaTwoSix] using
      mean_lt_betaTwoSix_quantile (τ := 3 / 4) (by norm_num) (by norm_num)
  have hq_lt1 : (ProbabilityTheory.betaMeasure 2 6).quantile (3 / 4) < 1 := by
    have hmem := ordConnected_Icc.quantile_mem (ae_mem_Icc_of_support_Icc betaTwoSix_support_Icc)
      (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    have hcdf_q := Measure.cdf_quantile (ProbabilityTheory.betaMeasure 2 6)
      continuous_cdf_betaTwoSix (t := 3 / 4) (by norm_num) (by norm_num)
    refine lt_of_le_of_ne hmem.2 fun heq ↦ ?_
    rw [heq, cdf_betaTwoSix_of_mem_Icc ⟨zero_le_one, le_rfl⟩] at hcdf_q; norm_num at hcdf_q
  exact ⟨⟨hq_gt, hq_lt1⟩, isMinOn_expectedBernoulliLoss_quantile
    (integrable_id_of_support_Icc betaTwoSix_support_Icc) ⟨by norm_num, by norm_num⟩⟩

/-- Concrete `Beta(2, 6)` double-power FSD-ambiguity witness at `ρ = 1 / 2` and `τ = 3 / 4`. -/
theorem betaTwoSix_theo1_doublePower_witness :
    let F := ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6)
    let hF := ProbabilityTheory.isCdf_cdf (ProbabilityTheory.betaMeasure 2 6)
    let hρ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    IsDeformationOperatorPair doublePowerUpperOp doublePowerLowerOp F ∧
      IsMinOn (fsdWorstCaseLoss (doublePowerLowerMeasure F hF hρ.2)
          (doublePowerUpperMeasure F hF hρ.2) (3 / 4))
        Set.univ (doublePowerFsdSolution F (1 / 2) (3 / 4)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have hF0 : ∀ x < 0, ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) x = 0 :=
    fun _ hx ↦ cdf_eq_zero_of_support_Icc betaTwoSix_support_Icc hx
  have hF1 : ∀ x ≥ 1, ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) x = 1 :=
    fun _ hx ↦ cdf_eq_one_of_support_Icc betaTwoSix_support_Icc hx
  have hFint : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) x ∧
        ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) x < 1 := by
    intro x hx
    have h0 : ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) 0 = 0 := by
      rw [cdf_betaTwoSix_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num
    have h1 : ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6) 1 = 1 := by
      rw [cdf_betaTwoSix_of_mem_Icc ⟨zero_le_one, le_rfl⟩]; norm_num
    exact ⟨h0 ▸ strictMonoOn_cdf_betaTwoSix ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
      h1 ▸ strictMonoOn_cdf_betaTwoSix ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2⟩
  exact ⟨isDeformationOperatorPair_doublePower (ProbabilityTheory.isCdf_cdf _) hF0 hF1 hFint,
    isMinOn_fsdWorstCaseLoss_doublePower _ (ProbabilityTheory.isCdf_cdf _) hF0 hF1
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩⟩

/-- Uniform Bernoulli-ambiguity witness (`τHat = 1 / 10`, `ε = 1 / 20`) on `Beta(2, 6)`:
`yStarBernoulli` lies in the upper-quantile regime `(betaMeasure 2 6).quantile (3 / 20) < 1 / 4`. -/
theorem betaTwoSix_theo2_uniform_panelA_witness :
    let μ := ProbabilityTheory.betaMeasure 2 6
    let τLo := uniformTauLower (1 / 10) (1 / 20)
    let τHi := uniformTauUpper (1 / 10) (1 / 20)
    yStarBernoulli μ τLo τHi = μ.quantile (3 / 20) ∧ yStarBernoulli μ τLo τHi < 1 / 4 ∧
      IsMinOn (bernoulliWorstCaseLoss μ τLo τHi) Set.univ (yStarBernoulli μ τLo τHi) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have hhi : uniformTauUpper (1 / 10) (1 / 20) = 3 / 20 := by rw [uniformTauUpper_def]; norm_num
  have hlt := betaTwoSix_quantile_lt_mean (τ := 3 / 20) (by norm_num) (by norm_num)
  have hy : yStarBernoulli (ProbabilityTheory.betaMeasure 2 6)
      (uniformTauLower (1 / 10) (1 / 20)) (uniformTauUpper (1 / 10) (1 / 20)) =
      (ProbabilityTheory.betaMeasure 2 6).quantile (3 / 20) := by
    rw [hhi, yStarBernoulli_eq_quantile_hi _ hlt]
  exact ⟨hy, by rwa [hy, ← integral_id_betaTwoSix], isMinOn_bernoulliWorstCaseLoss_uniformTauBall
    betaTwoSix_support_Icc ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

/-- Uniform Bernoulli-ambiguity witness (`τHat = 1 / 2`, `ε = 1 / 10`) on `Beta(2, 6)`:
`yStarBernoulli` saturates at the mean `1 / 4 = 𝔼[ω]`. -/
theorem betaTwoSix_theo2_uniform_panelB_witness :
    let μ := ProbabilityTheory.betaMeasure 2 6
    let τLo := uniformTauLower (1 / 2) (1 / 10)
    let τHi := uniformTauUpper (1 / 2) (1 / 10)
    yStarBernoulli μ τLo τHi = 1 / 4 ∧
      IsMinOn (bernoulliWorstCaseLoss μ τLo τHi) Set.univ (1 / 4) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have hlo : uniformTauLower (1 / 2) (1 / 10) = 2 / 5 := by rw [uniformTauLower_def]; norm_num
  have hhi : uniformTauUpper (1 / 2) (1 / 10) = 3 / 5 := by rw [uniformTauUpper_def]; norm_num
  have hy : yStarBernoulli (ProbabilityTheory.betaMeasure 2 6)
      (uniformTauLower (1 / 2) (1 / 10)) (uniformTauUpper (1 / 2) (1 / 10)) = 1 / 4 := by
    rw [hlo, hhi, yStarBernoulli_eq_mean _
      (betaTwoSix_quantile_lt_mean (by norm_num) (by norm_num)).le
      (mean_lt_betaTwoSix_quantile (by norm_num) (by norm_num)).le, integral_id_betaTwoSix]
  exact ⟨hy, hy ▸ isMinOn_bernoulliWorstCaseLoss_uniformTauBall betaTwoSix_support_Icc
    ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

/-- Uniform Bernoulli-ambiguity witness (`τHat = 4 / 5`, `ε = 1 / 20`) on `Beta(2, 6)`:
`yStarBernoulli` lies in the lower-quantile regime `1 / 4 < (betaMeasure 2 6).quantile (3 / 4)`. -/
theorem betaTwoSix_theo2_uniform_panelC_witness :
    let μ := ProbabilityTheory.betaMeasure 2 6
    let τLo := uniformTauLower (4 / 5) (1 / 20)
    let τHi := uniformTauUpper (4 / 5) (1 / 20)
    yStarBernoulli μ τLo τHi = μ.quantile (3 / 4) ∧ 1 / 4 < yStarBernoulli μ τLo τHi ∧
      IsMinOn (bernoulliWorstCaseLoss μ τLo τHi) Set.univ (yStarBernoulli μ τLo τHi) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have hlo : uniformTauLower (4 / 5) (1 / 20) = 3 / 4 := by rw [uniformTauLower_def]; norm_num
  have hhi : uniformTauUpper (4 / 5) (1 / 20) = 17 / 20 := by rw [uniformTauUpper_def]; norm_num
  have hq := (ProbabilityTheory.betaMeasure 2 6).monotoneOn_quantile
    (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (17 / 20 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num)
  have hgt := mean_lt_betaTwoSix_quantile (τ := 3 / 4) (by norm_num) (by norm_num)
  have hy : yStarBernoulli (ProbabilityTheory.betaMeasure 2 6)
      (uniformTauLower (4 / 5) (1 / 20)) (uniformTauUpper (4 / 5) (1 / 20)) =
      (ProbabilityTheory.betaMeasure 2 6).quantile (3 / 4) := by
    rw [hlo, hhi, yStarBernoulli_eq_quantile_lo _ hq hgt]
  exact ⟨hy, by rwa [hy, ← integral_id_betaTwoSix], isMinOn_bernoulliWorstCaseLoss_uniformTauBall
    betaTwoSix_support_Icc ⟨by norm_num, by norm_num⟩ (by norm_num)⟩

/-- Level-adjusted Bernoulli-ambiguity witness on `Beta(2, 6)` with parameters `τHat = 3 / 4`,
`ε = 1 / 4`, `θ = 1 / 2`: `yStarBernoulli` equals `(betaMeasure 2 6).quantile (19 / 32) > 1 / 4`. -/
theorem betaTwoSix_theo2_levelAdjusted_witness :
    let μ := ProbabilityTheory.betaMeasure 2 6
    let τLo := levelAdjustedTauLower (3 / 4) (1 / 4) (1 / 2)
    let τHi := levelAdjustedTauUpper (3 / 4) (1 / 4) (1 / 2)
    yStarBernoulli μ τLo τHi = μ.quantile (19 / 32) ∧ 1 / 4 < yStarBernoulli μ τLo τHi ∧
      IsMinOn (bernoulliWorstCaseLoss μ τLo τHi) Set.univ (yStarBernoulli μ τLo τHi) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) := isProbabilityMeasure_betaTwoSix
  have hrad : levelAdjustedRadius (3 / 4) (1 / 4) (1 / 2) = 5 / 32 := by
    rw [levelAdjustedRadius_def]; norm_num
  have hlo : levelAdjustedTauLower (3 / 4) (1 / 4) (1 / 2) = 19 / 32 := by
    rw [levelAdjustedTauLower_def, hrad]; norm_num
  have hhi : levelAdjustedTauUpper (3 / 4) (1 / 4) (1 / 2) = 29 / 32 := by
    rw [levelAdjustedTauUpper_def, hrad]; norm_num
  have hq := (ProbabilityTheory.betaMeasure 2 6).monotoneOn_quantile
    (by norm_num : (19 / 32 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (29 / 32 : ℝ) ∈ Set.Ioo 0 1)
    (by norm_num)
  have hgt := mean_lt_betaTwoSix_quantile (τ := 19 / 32) (by norm_num) (by norm_num)
  have hy : yStarBernoulli (ProbabilityTheory.betaMeasure 2 6)
      (levelAdjustedTauLower (3 / 4) (1 / 4) (1 / 2))
      (levelAdjustedTauUpper (3 / 4) (1 / 4) (1 / 2)) =
      (ProbabilityTheory.betaMeasure 2 6).quantile (19 / 32) := by
    rw [hlo, hhi, yStarBernoulli_eq_quantile_lo _ hq hgt]
  exact ⟨hy, by rwa [hy, ← integral_id_betaTwoSix],
    isMinOn_bernoulliWorstCaseLoss_levelAdjustedTauBall betaTwoSix_support_Icc
      ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)⟩

end BetaWitnesses

/-! ### Source discrepancy counterexample for Remark 2 -/

section SourceErrata

private lemma intervalIntegrable_cdf_sub {μ ν : Measure ℝ} (a b : ℝ) :
    IntervalIntegrable (fun x ↦ ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x)
      volume a b :=
  (monotone_cdf μ).intervalIntegrable.sub (monotone_cdf ν).intervalIntegrable

/-- First-order stochastic dominance `cdf μ_lo ≤ cdf μ` on `[0, 1]` implies `𝔼_μ[ω] ≤ 𝔼_{μ_lo}[ω]`:
shifting probability mass toward `1` (`μ_lo`) increases expected forward revenue `π_s * 𝔼[ω]`
when `π_s > 0`, rather than minimizing it. -/
theorem integral_id_le_of_cdf_le {μ_lo μ : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ x) :
    ∫ ω, ω ∂μ ≤ ∫ ω, ω ∂μ_lo := by
  rw [integral_id_eq_integral_one_sub_cdf hsupp, integral_id_eq_integral_one_sub_cdf hsupp_lo]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_const).sub (monotone_cdf μ).intervalIntegrable)
    ((intervalIntegrable_const).sub (monotone_cdf μ_lo).intervalIntegrable)
    fun x _ ↦ sub_le_sub_left (hle x) 1

/-- Forward-revenue counterexample for `worstCaseMeasure`: for `μ_lo = U[1/4, 1]`,
`μ_hi = U[0, 3/4]`, `τ = 1 / 2`, forward price `π_s = 10`, and balancing prices `π_b = 9` (long)
and `π_b = 11` (short), `worstCaseMeasure μ_lo μ_hi (1 / 2)` does not maximize expected negated
producer revenue at `y* = yStarFsd μ_lo μ_hi (1 / 2)` over `fsdAmbiguitySet μ_lo μ_hi`, as `μ_hi`
attains strictly higher expected negated revenue. -/
theorem worstCaseMeasure_not_max_neg_revenue :
    let μ_lo := TauCeti.Probability.uniformMeasure (1 / 4) 1
    let μ_hi := TauCeti.Probability.uniformMeasure 0 (3 / 4)
    let yStar := yStarFsd μ_lo μ_hi (1 / 2)
    let negRev (ω : ℝ) : ℝ :=
      (1 / 2) * (-producerRevenue yStar ω 10 9 1) +
        (1 / 2) * (-producerRevenue yStar ω 10 11 (-1))
    μ_hi ∈ fsdAmbiguitySet μ_lo μ_hi ∧
      ∫ ω, negRev ω ∂(worstCaseMeasure μ_lo μ_hi (1 / 2)) < ∫ ω, negRev ω ∂μ_hi := by
  let μ_lo := TauCeti.Probability.uniformMeasure (1 / 4) 1
  let μ_hi := TauCeti.Probability.uniformMeasure 0 (3 / 4)
  have hprob_lo := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (1 : ℝ) / 4)
    (b := 1) (by norm_num)
  have hprob_hi := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (0 : ℝ))
    (b := 3 / 4) (by norm_num)
  have hsupp_lo := uniformMeasure_support_Icc (a := (1 : ℝ) / 4) (b := 1) (by norm_num)
    (by norm_num) le_rfl
  have hsupp_hi := uniformMeasure_support_Icc (a := (0 : ℝ)) (b := 3 / 4) le_rfl
    (by norm_num) (by norm_num)
  have hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x := fun x ↦ by
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num),
      TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
    split_ifs <;> norm_num at * <;> linarith
  have hhi_mem := right_mem_fsdAmbiguitySet hsupp_hi hle
  have hτ_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hprob_ws, hsupp_ws, _⟩ := (mem_fsdAmbiguitySet_iff).mp
    (worstCaseMeasure_mem_fsdAmbiguitySet hsupp_lo hsupp_hi hle hτ_mem)
  let yStar := yStarFsd μ_lo μ_hi (1 / 2)
  let negRev (ω : ℝ) : ℝ := (1 / 2) * (-producerRevenue yStar ω 10 9 1) +
    (1 / 2) * (-producerRevenue yStar ω 10 11 (-1))
  have hyStar_eq : yStar = 1 / 2 := by
    dsimp only [yStar]; rw [yStarFsd_def,
      TauCeti.Probability.quantile_uniformMeasure (by norm_num) ⟨by norm_num, by norm_num⟩,
      TauCeti.Probability.quantile_uniformMeasure (by norm_num) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hnegRev_eq : ∀ ω : ℝ, negRev ω = -10 * ω + bernoulliLoss yStar ω (1 / 2) := fun ω ↦ by
    dsimp only [negRev]; rw [neg_producerRevenue_eq_penalties one_ne_zero,
      neg_producerRevenue_eq_penalties (by norm_num : (-1 : ℝ) ≠ 0),
      overagePenalty_of_nonneg zero_le_one, underagePenalty_of_nonneg zero_le_one,
      overagePenalty_of_neg (by norm_num : (-1 : ℝ) < 0),
      underagePenalty_of_neg (by norm_num : (-1 : ℝ) < 0), bernoulliLoss_def]; ring
  have hint_negRev : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      ∫ ω, negRev ω ∂ν = -(19 / 2) * (∫ ω, ω ∂ν) + expectedBernoulliLoss ν 0 yStar -
        (1 / 2) * yStar := fun ν _ hsupp_ν ↦ by
    have hint_id : Integrable (fun ω : ℝ ↦ ω) ν := integrable_id_of_support_Icc hsupp_ν
    rw [integral_congr_ae (Eventually.of_forall hnegRev_eq),
      integral_add (hint_id.const_mul (-10)) (integrable_bernoulliLoss hint_id yStar _),
      integral_const_mul, ← expectedBernoulliLoss_def,
      expectedBernoulliLoss_eq_integral_max_add hint_id (1 / 2) yStar,
      ← expectedBernoulliLoss_zero_tau ν yStar]; ring
  let μWs := worstCaseMeasure μ_lo μ_hi (1 / 2)
  have hdiff_eq : (∫ ω, negRev ω ∂μ_hi) - (∫ ω, negRev ω ∂μWs) =
      (19 / 2) * (∫ x in (0 : ℝ)..1,
          (ProbabilityTheory.cdf μ_hi x - ProbabilityTheory.cdf μWs x)) +
        (∫ x in (0 : ℝ)..(1 / 2),
          (ProbabilityTheory.cdf μ_hi x - ProbabilityTheory.cdf μWs x)) := by
    rw [hint_negRev μ_hi hsupp_hi, hint_negRev μWs hsupp_ws,
      integral_id_eq_integral_one_sub_cdf hsupp_hi, integral_id_eq_integral_one_sub_cdf hsupp_ws,
      expectedBernoulliLoss_eq_integral_cdf hsupp_hi 0
        (by rw [hyStar_eq]; exact ⟨by norm_num, by norm_num⟩),
      expectedBernoulliLoss_eq_integral_cdf hsupp_ws 0
        (by rw [hyStar_eq]; exact ⟨by norm_num, by norm_num⟩), hyStar_eq]
    have hsub1 : (∫ x in (0 : ℝ)..1, (1 - ProbabilityTheory.cdf μ_hi x)) -
          (∫ x in (0 : ℝ)..1, (1 - ProbabilityTheory.cdf μWs x)) =
        -(∫ x in (0 : ℝ)..1, (ProbabilityTheory.cdf μ_hi x - ProbabilityTheory.cdf μWs x)) := by
      rw [← intervalIntegral.integral_sub
        ((intervalIntegrable_const).sub (monotone_cdf μ_hi).intervalIntegrable)
        ((intervalIntegrable_const).sub (monotone_cdf μWs).intervalIntegrable),
        ← intervalIntegral.integral_neg]; congr 1; ext x; ring
    have hsub2 := (intervalIntegral.integral_sub (μ := volume)
      (monotone_cdf μ_hi).intervalIntegrable (monotone_cdf μWs).intervalIntegrable
      (a := (0 : ℝ)) (b := 1 / 2)).symm
    linear_combination -(19 / 2) * hsub1 + hsub2
  have hcdf_ws_le : ∀ x, ProbabilityTheory.cdf μWs x ≤ ProbabilityTheory.cdf μ_hi x := fun x ↦ by
    rw [cdf_worstCaseMeasure μ_lo μ_hi hτ_mem x, worstCaseCdf_apply]; exact min_le_right _ _
  have hnn : ∀ a b, a ≤ b → 0 ≤ ∫ x in a..b,
      (ProbabilityTheory.cdf μ_hi x - ProbabilityTheory.cdf μWs x) := fun a b hab ↦
    intervalIntegral.integral_nonneg hab fun x _ ↦ sub_nonneg.mpr (hcdf_ws_le x)
  have h1_pos : 0 < ∫ x in (0 : ℝ)..1,
      (ProbabilityTheory.cdf μ_hi x - ProbabilityTheory.cdf μWs x) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_sub (μ := μ_hi) (ν := μWs) 0 (3 / 4))
      (intervalIntegrable_cdf_sub (μ := μ_hi) (ν := μWs) (3 / 4) 1)
    have hb := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_sub (μ := μ_hi) (ν := μWs) (3 / 4) (7 / 8))
      (intervalIntegrable_cdf_sub (μ := μ_hi) (ν := μWs) (7 / 8) 1)
    have hc : 1 / 48 ≤ ∫ x in (3 / 4 : ℝ)..(7 / 8),
        (ProbabilityTheory.cdf μ_hi x - ProbabilityTheory.cdf μWs x) := by
      rw [show (1 / 48 : ℝ) = ∫ _ in (3 / 4 : ℝ)..(7 / 8), (1 / 6 : ℝ) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (intervalIntegrable_cdf_sub (3 / 4) (7 / 8)) fun x hx ↦ ?_
      have hhi1 : ProbabilityTheory.cdf μ_hi x = 1 := by
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num),
          ite_eq_right (by linarith [hx.1]), ite_eq_left hx.1]
      have hws_le : ProbabilityTheory.cdf μWs x ≤ 5 / 6 := by
        rw [cdf_worstCaseMeasure μ_lo μ_hi hτ_mem x, worstCaseCdf_apply]
        refine (min_le_left _ _).trans (max_le ?_ (by norm_num))
        rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num),
          ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.2])]
        norm_num at *; linarith [hx.2]
      linarith
    linarith [hnn 0 (3 / 4) (by norm_num), hnn (7 / 8) 1 (by norm_num)]
  exact ⟨hhi_mem, sub_pos.mp (by linarith [hnn 0 (1 / 2) (by norm_num)])⟩

end SourceErrata

end Papers.arxiv_2209_08639
