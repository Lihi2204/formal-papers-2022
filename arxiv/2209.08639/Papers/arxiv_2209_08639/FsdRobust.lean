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

public import Papers.arxiv_2209_08639.Deformation
public import Papers.arxiv_2209_08639.Market
public import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Distributionally Robust Trading Strategies under FSD-Ambiguity about `F_ω`

This module formalizes the distributionally robust Bernoulli newsvendor model under first-order
stochastic dominance (FSD) ambiguity about the generation distribution `F_ω`, the closed-form
optimal convex-combination offering strategy, saddle-point attainment at `worstCaseMeasure`, the
double-power FSD specialization, and the robust `ρ → 1⁻` limit theorem:

1. **Worst-case expected Bernoulli loss under FSD-ambiguity**: `fsdWorstCaseLoss`, uniform upper
   bounds on `[0, 1]`-supported measures, and optimal quantile convex combination `yStarFsd`.
2. **Saddle-point attainment and Theorem 1**: exact worst-case dominance
   `expectedBernoulliLoss_le_worstCaseMeasure_at_opt`, `fsdWorstCaseLoss_at_opt`, and global
   optimality `isMinOn_fsdWorstCaseLoss_yStarFsd` on arbitrary probability measures supported on
   `[0, 1]` without density assumptions.
3. **Double-power specialization and Corollary 1**: `doublePowerLowerMeasure`,
   `doublePowerUpperMeasure`, `doublePowerFsdSolution`, `isMinOn_fsdWorstCaseLoss_doublePower`,
   general quantile limit `tendsto_yStarFsd_deformation`, double-power limit
   `tendsto_doublePowerFsdSolution`, and comparison with the uniform `U[0, 1]` law.

## Main declarations

* `Papers.arxiv_2209_08639.fsdWorstCaseLoss`, `Papers.arxiv_2209_08639.yStarFsd`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_le_worstCaseMeasure_at_opt`,
  `Papers.arxiv_2209_08639.fsdWorstCaseLoss_at_opt`,
  `Papers.arxiv_2209_08639.isMinOn_fsdWorstCaseLoss_yStarFsd`: worst-case loss, saddle-point
  attainment, and closed-form optimal offer under general FSD-ambiguity.
* `Papers.arxiv_2209_08639.doublePowerLowerMeasure`,
  `Papers.arxiv_2209_08639.doublePowerUpperMeasure`,
  `Papers.arxiv_2209_08639.doublePowerFsdSolution`,
  `Papers.arxiv_2209_08639.isMinOn_fsdWorstCaseLoss_doublePower`: double-power FSD-ambiguity
  measures and closed-form solution.
* `Papers.arxiv_2209_08639.tendsto_yStarFsd_deformation`,
  `Papers.arxiv_2209_08639.tendsto_doublePowerFsdSolution`,
  `Papers.arxiv_2209_08639.genInvCdf_uniformUnit`,
  `Papers.arxiv_2209_08639.uniformMeasure_support_Icc`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_uniformUnit`: robust `ρ → 1⁻`
  convergence to `τ` and comparison with `U[0, 1]`.

## Source correspondence

* Section 3.1 (`eq:DRnews1`, `theo:DRBnewsvendor1`, `eq:DROsol1`, `corr:robnewsvendor1`, uniform
  remark) and Appendix B (`app:proofrobustnewsvendor1`) of `arXiv:2209.08639v3`
  (`main.tex`, lines 314–408 and 650–661):
  `Papers.arxiv_2209_08639.fsdWorstCaseLoss`, `Papers.arxiv_2209_08639.yStarFsd`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_le_worstCaseMeasure_at_opt`,
  `Papers.arxiv_2209_08639.fsdWorstCaseLoss_at_opt`,
  `Papers.arxiv_2209_08639.isMinOn_fsdWorstCaseLoss_yStarFsd`,
  `Papers.arxiv_2209_08639.doublePowerFsdSolution`,
  `Papers.arxiv_2209_08639.isMinOn_fsdWorstCaseLoss_doublePower`,
  `Papers.arxiv_2209_08639.tendsto_yStarFsd_deformation`,
  `Papers.arxiv_2209_08639.tendsto_doublePowerFsdSolution`,
  `Papers.arxiv_2209_08639.genInvCdf_uniformUnit`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_uniformUnit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_08639

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

section FsdRobust

/-- Worst-case expected Bernoulli opportunity cost over the FSD-ambiguity set
`fsdAmbiguitySet μ_lo μ_hi` at Bernoulli success probability `τ` and offer `y`. -/
noncomputable def fsdWorstCaseLoss (μ_lo μ_hi : Measure ℝ) (τ y : ℝ) : ℝ :=
  sSup {expectedBernoulliLoss μ τ y | μ ∈ fsdAmbiguitySet μ_lo μ_hi}

/-- Definitional unfolding of `Papers.arxiv_2209_08639.fsdWorstCaseLoss`. -/
theorem fsdWorstCaseLoss_def (μ_lo μ_hi : Measure ℝ) (τ y : ℝ) :
    fsdWorstCaseLoss μ_lo μ_hi τ y =
      sSup {expectedBernoulliLoss μ τ y | μ ∈ fsdAmbiguitySet μ_lo μ_hi} :=
  (rfl)

/-- Uniform upper bound on `expectedBernoulliLoss μ τ y` for probability measures `μ` supported
on `[0, 1]` and `τ ∈ [0, 1]`. -/
theorem expectedBernoulliLoss_le_of_support_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    expectedBernoulliLoss μ τ y ≤ 1 + |y| := by
  have hint : Integrable id μ := integrable_id_of_support_Icc hsupp
  rw [expectedBernoulliLoss_def]
  calc
    ∫ ω, bernoulliLoss y ω τ ∂μ ≤ ∫ _ : ℝ, (1 + |y|) ∂μ := by
      refine integral_mono_ae (integrable_bernoulliLoss hint y τ) (integrable_const (1 + |y|)) ?_
      filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with ω hω
      have h1 : max (ω - y) 0 ≤ 1 + |y| := max_le (by linarith [hω.2, neg_le_abs y]) (by positivity)
      have h2 : max (y - ω) 0 ≤ 1 + |y| :=
        max_le (by linarith [hω.1, le_abs_self y]) (by positivity)
      rw [bernoulliLoss_def]; nlinarith [hτ.1, hτ.2]
    _ = 1 + |y| := by simp

/-- For `τ ∈ [0, 1]` and any `y : ℝ`, the image of `fsdAmbiguitySet μ_lo μ_hi` under
`expectedBernoulliLoss · τ y` is bounded above. -/
theorem bddAbove_expectedBernoulliLoss_fsdAmbiguitySet (μ_lo μ_hi : Measure ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    BddAbove {expectedBernoulliLoss μ τ y | μ ∈ fsdAmbiguitySet μ_lo μ_hi} := by
  refine ⟨1 + |y|, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨_, hsupp, _⟩ := (mem_fsdAmbiguitySet_iff).mp hμ
  exact expectedBernoulliLoss_le_of_support_Icc hsupp hτ y

/-- Any measure in `fsdAmbiguitySet μ_lo μ_hi` has expected Bernoulli loss at most
`fsdWorstCaseLoss μ_lo μ_hi τ y` when `τ ∈ [0, 1]`. -/
theorem expectedBernoulliLoss_le_fsdWorstCaseLoss {μ_lo μ_hi μ : Measure ℝ}
    (hμ : μ ∈ fsdAmbiguitySet μ_lo μ_hi) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    expectedBernoulliLoss μ τ y ≤ fsdWorstCaseLoss μ_lo μ_hi τ y :=
  le_csSup (bddAbove_expectedBernoulliLoss_fsdAmbiguitySet μ_lo μ_hi hτ y) ⟨μ, hμ, rfl⟩

/-- Optimal distributionally robust offer `y* = τ * μ_lo.quantile τ + (1 - τ) * μ_hi.quantile τ`
under FSD-ambiguity `[μ_lo, μ_hi]` at target level `τ`. -/
noncomputable def yStarFsd (μ_lo μ_hi : Measure ℝ) (τ : ℝ) : ℝ :=
  τ * μ_lo.quantile τ + (1 - τ) * μ_hi.quantile τ

/-- Definitional unfolding of `Papers.arxiv_2209_08639.yStarFsd`. -/
theorem yStarFsd_def (μ_lo μ_hi : Measure ℝ) (τ : ℝ) :
    yStarFsd μ_lo μ_hi τ = τ * μ_lo.quantile τ + (1 - τ) * μ_hi.quantile τ :=
  (rfl)

/-- For `cdf μ_lo ≤ cdf μ_hi` and `τ ∈ (0, 1)`, the upper-CDF quantile `μ_hi.quantile τ` does not
exceed `yStarFsd μ_lo μ_hi τ`. -/
theorem quantile_hi_le_yStarFsd {μ_lo μ_hi : Measure ℝ}
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    μ_hi.quantile τ ≤ yStarFsd μ_lo μ_hi τ := by
  have hq := (Measure.cdf_le_iff_quantile_le μ_hi μ_lo).mp hle τ hτ.1 hτ.2
  rw [yStarFsd_def]; nlinarith [hτ.1, hq]

/-- For `cdf μ_lo ≤ cdf μ_hi` and `τ ∈ (0, 1)`, `yStarFsd μ_lo μ_hi τ` does not exceed the
lower-CDF quantile `μ_lo.quantile τ`. -/
theorem yStarFsd_le_quantile_lo {μ_lo μ_hi : Measure ℝ}
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    yStarFsd μ_lo μ_hi τ ≤ μ_lo.quantile τ := by
  have hq := (Measure.cdf_le_iff_quantile_le μ_hi μ_lo).mp hle τ hτ.1 hτ.2
  rw [yStarFsd_def]; nlinarith [hτ.2, hq]

/-- When `μ_lo` and `μ_hi` are probability measures supported on `[0, 1]` and `τ ∈ (0, 1)`,
`yStarFsd μ_lo μ_hi τ` lies in `[0, 1]`. -/
theorem yStarFsd_mem_Icc {μ_lo μ_hi : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ_hi]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp_hi : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    yStarFsd μ_lo μ_hi τ ∈ Set.Icc (0 : ℝ) 1 := by
  have hq_lo := ordConnected_Icc.quantile_mem (ae_mem_Icc_of_support_Icc hsupp_lo) hτ.1 hτ.2
  have hq_hi := ordConnected_Icc.quantile_mem (ae_mem_Icc_of_support_Icc hsupp_hi) hτ.1 hτ.2
  rw [yStarFsd_def]
  exact ⟨by nlinarith [hτ.1, hτ.2, hq_lo.1, hq_hi.1], by nlinarith [hτ.1, hτ.2, hq_lo.2, hq_hi.2]⟩

private lemma intervalIntegral_le_mul_of_forall_mem_Ioo {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ x ∈ Set.Ioo a b, f x ≤ c) :
    ∫ x in a..b, f x ≤ (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hf_on : IntegrableOn f (Set.Ioo a b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf).mono_set Set.Ioo_subset_Ioc_self
  have hc_on : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo a b) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  calc
    ∫ x in Set.Ioo a b, f x ≤ ∫ _ in Set.Ioo a b, c :=
      setIntegral_mono_on hf_on hc_on measurableSet_Ioo hbound
    _ = (b - a) * c := by rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]

private lemma intervalIntegrable_cdf_sub {μ ν : Measure ℝ} (a b : ℝ) :
    IntervalIntegrable (fun x ↦ ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x)
      volume a b :=
  (monotone_cdf μ).intervalIntegrable.sub (monotone_cdf ν).intervalIntegrable

/-- **Worst-case attainment at the FSD-optimal offer**: for every `μ ∈ fsdAmbiguitySet μ_lo μ_hi`
and `τ ∈ (0, 1)`, the expected Bernoulli loss at `yStarFsd μ_lo μ_hi τ` under `μ` is bounded
above by the expected Bernoulli loss under `worstCaseMeasure μ_lo μ_hi τ`. -/
theorem expectedBernoulliLoss_le_worstCaseMeasure_at_opt {μ_lo μ_hi μ : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ_hi]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp_hi : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    (hμ : μ ∈ fsdAmbiguitySet μ_lo μ_hi)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    expectedBernoulliLoss μ τ (yStarFsd μ_lo μ_hi τ) ≤
      expectedBernoulliLoss (worstCaseMeasure μ_lo μ_hi τ) τ (yStarFsd μ_lo μ_hi τ) := by
  obtain ⟨hprob_μ, hsupp_μ, hcdf_μ⟩ := (mem_fsdAmbiguitySet_iff).mp hμ
  have hτIcc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hws_mem := worstCaseMeasure_mem_fsdAmbiguitySet hsupp_lo hsupp_hi hle hτIcc
  obtain ⟨hprob_ws, hsupp_ws, _⟩ := (mem_fsdAmbiguitySet_iff).mp hws_mem
  let yStar := yStarFsd μ_lo μ_hi τ
  let qLo := μ_hi.quantile τ
  let qHi := μ_lo.quantile τ
  let μWs := worstCaseMeasure μ_lo μ_hi τ
  let c := ProbabilityTheory.cdf μ yStar
  have hqLo_mem := ordConnected_Icc.quantile_mem (ae_mem_Icc_of_support_Icc hsupp_hi) hτ.1 hτ.2
  have hqHi_mem := ordConnected_Icc.quantile_mem (ae_mem_Icc_of_support_Icc hsupp_lo) hτ.1 hτ.2
  have hqLo_le_y := quantile_hi_le_yStarFsd hle hτ
  have hy_le_qHi := yStarFsd_le_quantile_lo hle hτ
  have hy_mem : yStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hqLo_mem.1.trans hqLo_le_y, hy_le_qHi.trans hqHi_mem.2⟩
  have hdiff_left : ∫ x in (0 : ℝ)..yStar,
      (ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf μWs x) ≤ (c - τ) * (yStar - qLo) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_sub (μ := μ) (ν := μWs) 0 qLo)
      (intervalIntegrable_cdf_sub (μ := μ) (ν := μWs) qLo yStar)).symm
    have hp1 : ∫ x in (0 : ℝ)..qLo,
        (ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf μWs x) ≤ (qLo - 0) * 0 :=
      intervalIntegral_le_mul_of_forall_mem_Ioo hqLo_mem.1 (intervalIntegrable_cdf_sub 0 qLo)
        fun x hx ↦ by
          rw [cdf_worstCaseMeasure μ_lo μ_hi hτIcc x, worstCaseCdf_eq_hi_of_lt_quantile hτ hx.2]
          exact sub_nonpos.mpr (hcdf_μ x).2
    have hp2 : ∫ x in qLo..yStar,
        (ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf μWs x) ≤ (yStar - qLo) * (c - τ) :=
      intervalIntegral_le_mul_of_forall_mem_Ioo hqLo_le_y (intervalIntegrable_cdf_sub qLo yStar)
        fun x hx ↦ by
          have hμ_le : ProbabilityTheory.cdf μ x ≤ c := monotone_cdf μ hx.2.le
          have hτ_le : τ ≤ ProbabilityTheory.cdf μWs x := le_cdf_worstCaseMeasure hτ hx.1.le
          linarith
    linarith
  have hdiff_right : ∫ x in yStar..1,
      (ProbabilityTheory.cdf μWs x - ProbabilityTheory.cdf μ x) ≤ (τ - c) * (qHi - yStar) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_sub (μ := μWs) (ν := μ) yStar qHi)
      (intervalIntegrable_cdf_sub (μ := μWs) (ν := μ) qHi 1)).symm
    have hp1 : ∫ x in yStar..qHi,
        (ProbabilityTheory.cdf μWs x - ProbabilityTheory.cdf μ x) ≤ (qHi - yStar) * (τ - c) :=
      intervalIntegral_le_mul_of_forall_mem_Ioo hy_le_qHi (intervalIntegrable_cdf_sub yStar qHi)
        fun x hx ↦ by
          have hws_eq : ProbabilityTheory.cdf μWs x = τ := by
            rw [cdf_worstCaseMeasure μ_lo μ_hi hτIcc x]
            exact worstCaseCdf_eq_tau_of_mem_Ico hτ (hqLo_le_y.trans hx.1.le) hx.2
          have hc_le : c ≤ ProbabilityTheory.cdf μ x := monotone_cdf μ hx.1.le
          linarith
    have hp2 : ∫ x in qHi..1,
        (ProbabilityTheory.cdf μWs x - ProbabilityTheory.cdf μ x) ≤ (1 - qHi) * 0 :=
      intervalIntegral_le_mul_of_forall_mem_Ioo hqHi_mem.2 (intervalIntegrable_cdf_sub qHi 1)
        fun x hx ↦ by
          rw [cdf_worstCaseMeasure μ_lo μ_hi hτIcc x,
            worstCaseCdf_eq_lo_of_quantile_le hτ hle hx.1.le]
          exact sub_nonpos.mpr (hcdf_μ x).1
    linarith
  have hLμ := expectedBernoulliLoss_eq_integral_cdf hsupp_μ τ hy_mem
  have hLws' : expectedBernoulliLoss μWs τ yStar =
      (1 - τ) * (∫ x in (0 : ℝ)..yStar, ProbabilityTheory.cdf μWs x) +
        τ * (∫ x in yStar..1, (1 - ProbabilityTheory.cdf μWs x)) :=
    expectedBernoulliLoss_eq_integral_cdf hsupp_ws τ hy_mem
  have hsub_left : (∫ x in (0 : ℝ)..yStar, ProbabilityTheory.cdf μ x) -
        (∫ x in (0 : ℝ)..yStar, ProbabilityTheory.cdf μWs x) =
      ∫ x in (0 : ℝ)..yStar, (ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf μWs x) :=
    (intervalIntegral.integral_sub
      (monotone_cdf μ).intervalIntegrable (monotone_cdf μWs).intervalIntegrable).symm
  have hsub_right : (∫ x in yStar..1, (1 - ProbabilityTheory.cdf μ x)) -
        (∫ x in yStar..1, (1 - ProbabilityTheory.cdf μWs x)) =
      ∫ x in yStar..1, (ProbabilityTheory.cdf μWs x - ProbabilityTheory.cdf μ x) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_const).sub (monotone_cdf μ).intervalIntegrable)
      ((intervalIntegrable_const).sub (monotone_cdf μWs).intervalIntegrable)]
    congr 1; ext x; ring
  have hdiff_eq : expectedBernoulliLoss μ τ yStar - expectedBernoulliLoss μWs τ yStar =
      (1 - τ) * (∫ x in (0 : ℝ)..yStar,
          (ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf μWs x)) +
        τ * (∫ x in yStar..1, (ProbabilityTheory.cdf μWs x - ProbabilityTheory.cdf μ x)) := by
    rw [hLμ, hLws']; linear_combination (1 - τ) * hsub_left + τ * hsub_right
  have hcomb : (1 - τ) * ((c - τ) * (yStar - qLo)) + τ * ((τ - c) * (qHi - yStar)) = 0 := by
    dsimp only [yStar, qLo, qHi]; rw [yStarFsd_def]; ring
  have hle_zero : expectedBernoulliLoss μ τ yStar - expectedBernoulliLoss μWs τ yStar ≤ 0 := by
    rw [hdiff_eq]
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hdiff_left (sub_nonneg.mpr hτ.2.le))
      (mul_le_mul_of_nonneg_left hdiff_right hτ.1.le)
    exact hsum.trans_eq hcomb
  exact sub_nonpos.mp hle_zero

/-- At `yStarFsd μ_lo μ_hi τ`, the worst-case loss over `fsdAmbiguitySet μ_lo μ_hi` equals the
expected Bernoulli loss under `worstCaseMeasure μ_lo μ_hi τ`. -/
theorem fsdWorstCaseLoss_at_opt {μ_lo μ_hi : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ_hi]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp_hi : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    fsdWorstCaseLoss μ_lo μ_hi τ (yStarFsd μ_lo μ_hi τ) =
      expectedBernoulliLoss (worstCaseMeasure μ_lo μ_hi τ) τ (yStarFsd μ_lo μ_hi τ) := by
  have hτIcc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hws_mem := worstCaseMeasure_mem_fsdAmbiguitySet hsupp_lo hsupp_hi hle hτIcc
  refine le_antisymm ?_ (expectedBernoulliLoss_le_fsdWorstCaseLoss hws_mem hτIcc _)
  rw [fsdWorstCaseLoss_def]
  refine csSup_le ⟨_, ⟨worstCaseMeasure μ_lo μ_hi τ, hws_mem, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact expectedBernoulliLoss_le_worstCaseMeasure_at_opt hsupp_lo hsupp_hi hle hμ hτ

/-- `worstCaseMeasure μ_lo μ_hi τ` maximizes `μ ↦ expectedBernoulliLoss μ τ (yStarFsd μ_lo μ_hi τ)`
over `fsdAmbiguitySet μ_lo μ_hi`. -/
theorem isMaxOn_expectedBernoulliLoss_worstCaseMeasure {μ_lo μ_hi : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ_hi]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp_hi : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMaxOn (fun μ ↦ expectedBernoulliLoss μ τ (yStarFsd μ_lo μ_hi τ))
      (fsdAmbiguitySet μ_lo μ_hi) (worstCaseMeasure μ_lo μ_hi τ) :=
  fun _ hμ ↦ expectedBernoulliLoss_le_worstCaseMeasure_at_opt hsupp_lo hsupp_hi hle hμ hτ

/-- `yStarFsd μ_lo μ_hi τ` minimizes the expected Bernoulli loss under
`worstCaseMeasure μ_lo μ_hi τ` on `ℝ`. -/
theorem isMinOn_expectedBernoulliLoss_worstCaseMeasure {μ_lo μ_hi : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ_hi]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp_hi : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (expectedBernoulliLoss (worstCaseMeasure μ_lo μ_hi τ) τ) Set.univ
      (yStarFsd μ_lo μ_hi τ) := by
  have hws_mem := worstCaseMeasure_mem_fsdAmbiguitySet hsupp_lo hsupp_hi hle ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨hprob_ws, hsupp_ws, _⟩ := (mem_fsdAmbiguitySet_iff).mp hws_mem
  rw [isMinOn_expectedBernoulliLoss_iff (integrable_id_of_support_Icc hsupp_ws)]
  exact ⟨measureReal_Iio_worstCaseMeasure_le hτ (yStarFsd_le_quantile_lo hle hτ),
    le_cdf_worstCaseMeasure hτ (quantile_hi_le_yStarFsd hle hτ)⟩

/-- **Distributionally robust Bernoulli newsvendor optimality (FSD-ambiguity about `F_ω`)**:
under bounding probability measures `μ_lo` and `μ_hi` supported on `[0, 1]` with
`cdf μ_lo ≤ cdf μ_hi` and interior Bernoulli parameter `τ ∈ (0, 1)`, the convex combination
`yStarFsd μ_lo μ_hi τ = τ * μ_lo.quantile τ + (1 - τ) * μ_hi.quantile τ` globally minimizes
`fsdWorstCaseLoss μ_lo μ_hi τ` on `ℝ`. -/
theorem isMinOn_fsdWorstCaseLoss_yStarFsd {μ_lo μ_hi : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ_hi]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp_hi : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (fsdWorstCaseLoss μ_lo μ_hi τ) Set.univ (yStarFsd μ_lo μ_hi τ) := by
  have hτIcc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
  have hws_mem := worstCaseMeasure_mem_fsdAmbiguitySet hsupp_lo hsupp_hi hle hτIcc
  rw [isMinOn_univ_iff]; intro y
  calc
    fsdWorstCaseLoss μ_lo μ_hi τ (yStarFsd μ_lo μ_hi τ)
      = expectedBernoulliLoss (worstCaseMeasure μ_lo μ_hi τ) τ (yStarFsd μ_lo μ_hi τ) :=
        fsdWorstCaseLoss_at_opt hsupp_lo hsupp_hi hle hτ
    _ ≤ expectedBernoulliLoss (worstCaseMeasure μ_lo μ_hi τ) τ y :=
        (isMinOn_expectedBernoulliLoss_worstCaseMeasure hsupp_lo hsupp_hi hle hτ) (Set.mem_univ y)
    _ ≤ fsdWorstCaseLoss μ_lo μ_hi τ y := expectedBernoulliLoss_le_fsdWorstCaseLoss hws_mem hτIcc y

/-! #### Double-power FSD-ambiguity specialization and robust limit (`ρ → 1⁻`) -/

/-- Lower bounding Borel probability measure induced by applying `doublePowerLower ρ` (`ρ < 1`)
to a reference cumulative distribution function `F`. -/
noncomputable def doublePowerLowerMeasure (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ < 1) : Measure ℝ :=
  (hF.comp_isDistortionFun (isDistortionFun_doublePowerLower hρ)).toStieltjesFunction.measure

/-- Upper bounding Borel probability measure induced by applying `doublePowerUpper ρ` (`ρ < 1`)
to a reference cumulative distribution function `F`. -/
noncomputable def doublePowerUpperMeasure (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ < 1) : Measure ℝ :=
  (hF.comp_isDistortionFun (isDistortionFun_doublePowerUpper hρ)).toStieltjesFunction.measure

/-- Probability measure instance for `Papers.arxiv_2209_08639.doublePowerLowerMeasure`. -/
theorem isProbabilityMeasure_doublePowerLowerMeasure (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ < 1) : IsProbabilityMeasure (doublePowerLowerMeasure F hF hρ) :=
  (hF.comp_isDistortionFun (isDistortionFun_doublePowerLower hρ)).isProbabilityMeasure_measure

/-- Probability measure instance for `Papers.arxiv_2209_08639.doublePowerUpperMeasure`. -/
theorem isProbabilityMeasure_doublePowerUpperMeasure (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ < 1) : IsProbabilityMeasure (doublePowerUpperMeasure F hF hρ) :=
  (hF.comp_isDistortionFun (isDistortionFun_doublePowerUpper hρ)).isProbabilityMeasure_measure

/-- The CDF of `doublePowerLowerMeasure F hF hρ` equals `doublePowerLowerOp ρ F`. -/
@[simp]
theorem cdf_doublePowerLowerMeasure (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ < 1) (x : ℝ) :
    ProbabilityTheory.cdf (doublePowerLowerMeasure F hF hρ) x = doublePowerLowerOp ρ F x :=
  (congr_fun (hF.comp_isDistortionFun (isDistortionFun_doublePowerLower hρ)).cdf_measure x).trans
    (by rw [doublePowerLowerOp_def])

/-- The CDF of `doublePowerUpperMeasure F hF hρ` equals `doublePowerUpperOp ρ F`. -/
@[simp]
theorem cdf_doublePowerUpperMeasure (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ < 1) (x : ℝ) :
    ProbabilityTheory.cdf (doublePowerUpperMeasure F hF hρ) x = doublePowerUpperOp ρ F x :=
  (congr_fun (hF.comp_isDistortionFun (isDistortionFun_doublePowerUpper hρ)).cdf_measure x).trans
    (by rw [doublePowerUpperOp_def])

/-- When `F` is supported on `[0, 1]`, `doublePowerLowerMeasure F hF hρ` is supported on
`[0, 1]`. -/
theorem doublePowerLowerMeasure_support_Icc (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1, F x = 1) {ρ : ℝ} (hρ : ρ < 1) :
    doublePowerLowerMeasure F hF hρ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have := isProbabilityMeasure_doublePowerLowerMeasure F hF hρ
  rw [support_Icc_iff_cdf]
  exact ⟨fun x hx ↦ by rw [cdf_doublePowerLowerMeasure, doublePowerLowerOp_apply, hF0 x hx,
      doublePowerLower_at_zero hρ],
    by rw [cdf_doublePowerLowerMeasure, doublePowerLowerOp_apply, hF1 1 le_rfl,
      doublePowerLower_at_one hρ]⟩

/-- When `F` is supported on `[0, 1]`, `doublePowerUpperMeasure F hF hρ` is supported on
`[0, 1]`. -/
theorem doublePowerUpperMeasure_support_Icc (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1, F x = 1) {ρ : ℝ} (hρ : ρ < 1) :
    doublePowerUpperMeasure F hF hρ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have := isProbabilityMeasure_doublePowerUpperMeasure F hF hρ
  rw [support_Icc_iff_cdf]
  exact ⟨fun x hx ↦ by rw [cdf_doublePowerUpperMeasure, doublePowerUpperOp_apply, hF0 x hx,
      doublePowerUpper_at_zero hρ],
    by rw [cdf_doublePowerUpperMeasure, doublePowerUpperOp_apply, hF1 1 le_rfl,
      doublePowerUpper_at_one hρ]⟩

/-- For every `ρ ∈ [0, 1)`, the double-power lower CDF lies pointwise below the upper CDF. -/
theorem cdf_doublePowerLowerMeasure_le_upper (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) :
    ProbabilityTheory.cdf (doublePowerLowerMeasure F hF hρ.2) x ≤
      ProbabilityTheory.cdf (doublePowerUpperMeasure F hF hρ.2) x := by
  rw [cdf_doublePowerLowerMeasure, cdf_doublePowerUpperMeasure, doublePowerLowerOp_apply,
    doublePowerUpperOp_apply]
  have hlo : doublePowerLower ρ (F x) ≤ F x := by
    simpa only [doublePowerLower_zero] using
      doublePowerLower_anti_rho ⟨le_rfl, zero_lt_one⟩ hρ hρ.1 (hF.mem_Icc x)
  have hhi : F x ≤ doublePowerUpper ρ (F x) := by
    simpa only [doublePowerUpper_zero] using
      doublePowerUpper_mono_rho ⟨le_rfl, zero_lt_one⟩ hρ hρ.1 (hF.mem_Icc x)
  exact hlo.trans hhi

/-- Closed-form optimal offer under double-power FSD-ambiguity:
`τ * F⁻¹(doublePowerUpper ρ τ) + (1 - τ) * F⁻¹(doublePowerLower ρ τ)`. -/
noncomputable def doublePowerFsdSolution (F : ℝ → ℝ) (ρ τ : ℝ) : ℝ :=
  τ * ProbabilityTheory.genInvCdf F (doublePowerUpper ρ τ) +
    (1 - τ) * ProbabilityTheory.genInvCdf F (doublePowerLower ρ τ)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.doublePowerFsdSolution`. -/
theorem doublePowerFsdSolution_def (F : ℝ → ℝ) (ρ τ : ℝ) :
    doublePowerFsdSolution F ρ τ =
      τ * ProbabilityTheory.genInvCdf F (doublePowerUpper ρ τ) +
        (1 - τ) * ProbabilityTheory.genInvCdf F (doublePowerLower ρ τ) :=
  (rfl)

/-- At `ρ = 0`, `doublePowerFsdSolution F 0 τ` collapses to the classical quantile
`genInvCdf F τ`. -/
@[simp]
theorem doublePowerFsdSolution_zero (F : ℝ → ℝ) (τ : ℝ) :
    doublePowerFsdSolution F 0 τ = ProbabilityTheory.genInvCdf F τ := by
  rw [doublePowerFsdSolution_def, doublePowerUpper_zero, doublePowerLower_zero]; ring

/-- The FSD-optimal offer `yStarFsd` for the double-power bounding measures equals
`doublePowerFsdSolution F ρ τ`. -/
theorem yStarFsd_doublePower_eq (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    {ρ : ℝ} (hρ : ρ < 1) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    yStarFsd (doublePowerLowerMeasure F hF hρ) (doublePowerUpperMeasure F hF hρ) τ =
      doublePowerFsdSolution F ρ τ := by
  rw [yStarFsd_def, doublePowerFsdSolution_def, ← ProbabilityTheory.genInvCdf_cdf,
    ← ProbabilityTheory.genInvCdf_cdf,
    show ProbabilityTheory.cdf (doublePowerLowerMeasure F hF hρ) = doublePowerLowerOp ρ F from
      funext (cdf_doublePowerLowerMeasure F hF hρ),
    show ProbabilityTheory.cdf (doublePowerUpperMeasure F hF hρ) = doublePowerUpperOp ρ F from
      funext (cdf_doublePowerUpperMeasure F hF hρ),
    genInvCdf_doublePowerLowerOp hF hρ hτ, genInvCdf_doublePowerUpperOp hF hρ hτ]

/-- **Double-power FSD-ambiguity optimality**: for any reference CDF `F` supported on `[0, 1]`,
`ρ ∈ [0, 1)`, and `τ ∈ (0, 1)`, `doublePowerFsdSolution F ρ τ` globally minimizes the
double-power worst-case expected Bernoulli loss on `ℝ`. -/
theorem isMinOn_fsdWorstCaseLoss_doublePower (F : ℝ → ℝ) (hF : ProbabilityTheory.IsCdf F)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1, F x = 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    let μ_lo := doublePowerLowerMeasure F hF hρ.2
    let μ_hi := doublePowerUpperMeasure F hF hρ.2
    IsMinOn (fsdWorstCaseLoss μ_lo μ_hi τ) Set.univ (doublePowerFsdSolution F ρ τ) := by
  have := isProbabilityMeasure_doublePowerLowerMeasure F hF hρ.2
  have := isProbabilityMeasure_doublePowerUpperMeasure F hF hρ.2
  rw [← yStarFsd_doublePower_eq F hF hρ.2 ⟨hτ.1.le, hτ.2.le⟩]
  exact isMinOn_fsdWorstCaseLoss_yStarFsd (doublePowerLowerMeasure_support_Icc F hF hF0 hF1 hρ.2)
    (doublePowerUpperMeasure_support_Icc F hF hF0 hF1 hρ.2)
    (cdf_doublePowerLowerMeasure_le_upper F hF hρ) hτ

/-- Robust limit of FSD-ambiguity solutions for any deformation operator pair `(O_hi, O_lo)`:
for every `τ ∈ (0, 1)`, the convex combination of lower and upper deformed quantiles converges to
`τ` as `ρ → 1⁻`. -/
theorem tendsto_yStarFsd_deformation {O_hi O_lo : ℝ → (ℝ → ℝ) → (ℝ → ℝ)} {F : ℝ → ℝ}
    (hpair : IsDeformationOperatorPair O_hi O_lo F)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun ρ ↦ τ * ProbabilityTheory.genInvCdf (O_lo ρ F) τ +
        (1 - τ) * ProbabilityTheory.genInvCdf (O_hi ρ F) τ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds τ) := by
  simpa only [mul_one, mul_zero, add_zero] using
    (tendsto_const_nhds.mul (hpair.tendsto_genInvCdf_lo hτ)).add
      (tendsto_const_nhds.mul (hpair.tendsto_genInvCdf_hi hτ))

/-- **Robust limit of double-power FSD-ambiguity solutions**: for any CDF `F` supported on
`[0, 1]` with `0 < F x < 1` on `(0, 1)`, `doublePowerFsdSolution F ρ τ → τ` as `ρ → 1⁻`. -/
theorem tendsto_doublePowerFsdSolution {F : ℝ → ℝ} (hF : ProbabilityTheory.IsCdf F)
    (hF0 : ∀ x < 0, F x = 0) (hF1 : ∀ x ≥ 1, F x = 1)
    (hFint : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < F x ∧ F x < 1)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun ρ ↦ doublePowerFsdSolution F ρ τ)
      (nhdsWithin 1 (Set.Iio 1)) (nhds τ) := by
  have hpair := isDeformationOperatorPair_doublePower hF hF0 hF1 hFint
  refine (tendsto_yStarFsd_deformation hpair hτ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : ρ < 1)
  rw [doublePowerFsdSolution_def, genInvCdf_doublePowerLowerOp hF hρ ⟨hτ.1.le, hτ.2.le⟩,
    genInvCdf_doublePowerUpperOp hF hρ ⟨hτ.1.le, hτ.2.le⟩]

/-- For the standard uniform CDF `x ↦ max 0 (min 1 x)` on `[0, 1]`, the generalized inverse at any
level `τ ∈ [0, 1]` equals `τ`. -/
theorem genInvCdf_uniformUnit {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.genInvCdf (fun x : ℝ ↦ max 0 (min 1 x)) τ = τ := by
  rw [ProbabilityTheory.genInvCdf_apply]
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · have hset : {x : ℝ | (0 : ℝ) ≤ max 0 (min 1 x)} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_max_left _ _
    rw [hset, Real.sInf_univ]
  · have hset : {x : ℝ | τ ≤ max 0 (min 1 x)} = Set.Ici τ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ici, le_max_iff, le_min_iff]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd h0 hτ0.not_ge) (fun ⟨_, hx⟩ ↦ hx),
        fun h ↦ Or.inr ⟨hτ.2, h⟩⟩
    rw [hset, csInf_Ici]

/-- For `0 ≤ a < b ≤ 1`, the uniform probability measure `TauCeti.Probability.uniformMeasure a b`
gives zero measure to `(Set.Icc 0 1)ᶜ`. -/
theorem uniformMeasure_support_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    TauCeti.Probability.uniformMeasure a b (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [support_Icc_iff_cdf]
  exact ⟨fun x hx ↦ by rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_left (by linarith)],
    by rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_right (by linarith), ite_eq_left hb]⟩

/-- Under the standard uniform distribution `uniformMeasure 0 1` on `[0, 1]`, `τ` globally
minimizes `expectedBernoulliLoss (uniformMeasure 0 1) τ` for every `τ ∈ (0, 1)`. -/
theorem isMinOn_expectedBernoulliLoss_uniformUnit {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (expectedBernoulliLoss (TauCeti.Probability.uniformMeasure 0 1) τ) Set.univ τ := by
  have hsupp := uniformMeasure_support_Icc le_rfl zero_lt_one le_rfl
  have hq : (TauCeti.Probability.uniformMeasure 0 1).quantile τ = τ := by
    rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one hτ]; ring
  nth_rw 2 [← hq]
  exact isMinOn_expectedBernoulliLoss_quantile (integrable_id_of_support_Icc hsupp) hτ

end FsdRobust

end Papers.arxiv_2209_08639
