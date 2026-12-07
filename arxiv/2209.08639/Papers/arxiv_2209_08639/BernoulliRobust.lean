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

public import Papers.arxiv_2209_08639.Market

/-!
# Distributionally Robust Trading Strategies under Bernoulli Parameter Ambiguity

This module formalizes the distributionally robust Bernoulli newsvendor model under interval
ambiguity `[τ_lo, τ_hi]` about the Bernoulli success probability `τ` (representing market-regime
balance uncertainty `F_s`), the closed-form three-regime optimal offering rule, uniqueness, and
robust saturation limits:

1. **Worst-case expected Bernoulli loss**: `bernoulliWorstCaseLoss`, switching at the mean
   `𝔼[ω] = ∫ ω, ω ∂μ` between `τ_hi` (`y ≤ 𝔼[ω]`) and `τ_lo` (`𝔼[ω] ≤ y`).
2. **Closed-form optimal offer and Theorem 2**: three-regime strategy `yStarBernoulli`, global
   minimax optimality for interior intervals `(τ_lo, τ_hi) ⊆ (0, 1)` on arbitrary integrable laws
   (`isMinOn_bernoulliWorstCaseLoss_yStarBernoulli`) and for arbitrary closed subintervals
   `[τ_lo, τ_hi] ⊆ [0, 1]` on `[0, 1]`-supported laws
   (`isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc`), specialization to uniform and
   level-adjusted ambiguity balls, and uniqueness under strict CDF monotonicity
   (`eq_yStarBernoulli_of_isMinOn_bernoulliWorstCaseLoss`).
3. **Corollary 2 (robust limit and finite-radius saturation)**: optimality of the mean `𝔼[ω]` on
   `[0, 1]` (`isMinOn_bernoulliWorstCaseLoss_robust`), finite-radius saturation of `uniformTauBall`
   and `levelAdjustedTauBall`, and zero-radius collapse to `μ.quantile τHat`.

## Main declarations

* `Papers.arxiv_2209_08639.bernoulliWorstCaseLoss`,
  `Papers.arxiv_2209_08639.bernoulliWorstCaseLoss_eq_ite`,
  `Papers.arxiv_2209_08639.yStarBernoulli`,
  `Papers.arxiv_2209_08639.yStarBernoulli_eq_indicator_sum`: minimax objective, piecewise
  envelope, and closed-form three-regime solution.
* `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_yStarBernoulli`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_uniformTauBall`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_levelAdjustedTauBall`,
  `Papers.arxiv_2209_08639.eq_yStarBernoulli_of_isMinOn_bernoulliWorstCaseLoss`: minimax
  optimality, ambiguity-ball specializations, and uniqueness.
* `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_robust`,
  `Papers.arxiv_2209_08639.yStarBernoulli_zero_one`,
  `Papers.arxiv_2209_08639.uniformTauBall_worstCase_eq_robust`,
  `Papers.arxiv_2209_08639.levelAdjustedTauBall_worstCase_eq_robust`,
  `Papers.arxiv_2209_08639.yStarBernoulli_uniformTauBall_zero`,
  `Papers.arxiv_2209_08639.yStarBernoulli_levelAdjustedTauBall_zero`: robust saturation and
  zero-radius collapse.

## Source correspondence

* Section 3.2 (`eq:DRnews2`, `theo:DRBnewsvendor2`, `eq:DROsol2`, `corr:robnewsvendor2`), Appendix C
  (`app:proofDRnewsvendor2`), and Appendix D (`app:proofrobustnewsvendor2`) of `arXiv:2209.08639v3`
  (`main.tex`, lines 439–491 and 663–713):
  `Papers.arxiv_2209_08639.bernoulliWorstCaseLoss`,
  `Papers.arxiv_2209_08639.bernoulliWorstCaseLoss_eq_ite`,
  `Papers.arxiv_2209_08639.yStarBernoulli`,
  `Papers.arxiv_2209_08639.yStarBernoulli_eq_indicator_sum`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_yStarBernoulli`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_uniformTauBall`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_levelAdjustedTauBall`,
  `Papers.arxiv_2209_08639.eq_yStarBernoulli_of_isMinOn_bernoulliWorstCaseLoss`,
  `Papers.arxiv_2209_08639.isMinOn_bernoulliWorstCaseLoss_robust`,
  `Papers.arxiv_2209_08639.uniformTauBall_worstCase_eq_robust`,
  `Papers.arxiv_2209_08639.levelAdjustedTauBall_worstCase_eq_robust`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_08639

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

section BernoulliRobust

/-- Worst-case expected Bernoulli opportunity cost over the parameter interval `[τ_lo, τ_hi]` at
offer `y`. -/
noncomputable def bernoulliWorstCaseLoss (μ : Measure ℝ) (τ_lo τ_hi y : ℝ) : ℝ :=
  sSup {expectedBernoulliLoss μ τ y | τ ∈ Set.Icc τ_lo τ_hi}

/-- Definitional unfolding of `Papers.arxiv_2209_08639.bernoulliWorstCaseLoss`. -/
theorem bernoulliWorstCaseLoss_def (μ : Measure ℝ) (τ_lo τ_hi y : ℝ) :
    bernoulliWorstCaseLoss μ τ_lo τ_hi y =
      sSup {expectedBernoulliLoss μ τ y | τ ∈ Set.Icc τ_lo τ_hi} :=
  (rfl)

/-- For any integrable probability measure `μ`, `{expectedBernoulliLoss μ τ y | τ ∈ [τ_lo, τ_hi]}`
is bounded above. -/
theorem bddAbove_expectedBernoulliLoss_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ_lo τ_hi y : ℝ) :
    BddAbove {expectedBernoulliLoss μ τ y | τ ∈ Set.Icc τ_lo τ_hi} := by
  rcases le_or_gt τ_lo τ_hi with hτ | hτ
  · rcases le_total y (∫ ω, ω ∂μ) with hy | hy
    · exact ⟨expectedBernoulliLoss μ τ_hi y, fun _ ⟨τ, hm, he⟩ ↦
        he ▸ expectedBernoulliLoss_mono_tau hint hm.2 hy⟩
    · exact ⟨expectedBernoulliLoss μ τ_lo y, fun _ ⟨τ, hm, he⟩ ↦
        he ▸ expectedBernoulliLoss_anti_tau hint hm.1 hy⟩
  · have hempty : {expectedBernoulliLoss μ τ y | τ ∈ Set.Icc τ_lo τ_hi} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
        not_exists]; exact fun τ hm ↦ hτ.not_ge (hm.1.1.trans hm.1.2)
    rw [hempty]; exact bddAbove_empty

/-- For any Borel probability measure `μ` with finite first moment (`Integrable id μ`), when
`y ≤ ∫ ω, ω ∂μ` and `τ_lo ≤ τ_hi`, the worst-case expected Bernoulli loss over `[τ_lo, τ_hi]` is
attained at the upper endpoint `τ_hi`. -/
theorem bernoulliWorstCaseLoss_eq_of_le_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ_lo τ_hi y : ℝ} (hτ : τ_lo ≤ τ_hi) (hy : y ≤ ∫ ω, ω ∂μ) :
    bernoulliWorstCaseLoss μ τ_lo τ_hi y = expectedBernoulliLoss μ τ_hi y := by
  rw [bernoulliWorstCaseLoss_def]
  exact le_antisymm
    (csSup_le ⟨_, ⟨τ_hi, ⟨hτ, le_rfl⟩, rfl⟩⟩ fun _ ⟨_, hm, he⟩ ↦
      he ▸ expectedBernoulliLoss_mono_tau hint hm.2 hy)
    (le_csSup (bddAbove_expectedBernoulliLoss_Icc hint τ_lo τ_hi y) ⟨τ_hi, ⟨hτ, le_rfl⟩, rfl⟩)

/-- For any Borel probability measure `μ` with finite first moment (`Integrable id μ`), when
`∫ ω, ω ∂μ ≤ y` and `τ_lo ≤ τ_hi`, the worst-case expected Bernoulli loss over `[τ_lo, τ_hi]` is
attained at the lower endpoint `τ_lo`. -/
theorem bernoulliWorstCaseLoss_eq_of_mean_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ_lo τ_hi y : ℝ} (hτ : τ_lo ≤ τ_hi) (hy : ∫ ω, ω ∂μ ≤ y) :
    bernoulliWorstCaseLoss μ τ_lo τ_hi y = expectedBernoulliLoss μ τ_lo y := by
  rw [bernoulliWorstCaseLoss_def]
  exact le_antisymm
    (csSup_le ⟨_, ⟨τ_lo, ⟨le_rfl, hτ⟩, rfl⟩⟩ fun _ ⟨_, hm, he⟩ ↦
      he ▸ expectedBernoulliLoss_anti_tau hint hm.1 hy)
    (le_csSup (bddAbove_expectedBernoulliLoss_Icc hint τ_lo τ_hi y) ⟨τ_lo, ⟨le_rfl, hτ⟩, rfl⟩)

/-- Piecewise minimax envelope: for any Borel probability measure `μ` with finite first moment
(`Integrable id μ`) and `τ_lo ≤ τ_hi`, `bernoulliWorstCaseLoss μ τ_lo τ_hi y` switches at the
mean `∫ ω, ω ∂μ` between `τ_hi` and `τ_lo`. -/
theorem bernoulliWorstCaseLoss_eq_ite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ_lo τ_hi : ℝ} (hτ : τ_lo ≤ τ_hi) (y : ℝ) :
    bernoulliWorstCaseLoss μ τ_lo τ_hi y =
      if y ≤ ∫ ω, ω ∂μ then expectedBernoulliLoss μ τ_hi y
      else expectedBernoulliLoss μ τ_lo y := by
  split_ifs with hy
  · exact bernoulliWorstCaseLoss_eq_of_le_mean hint hτ hy
  · exact bernoulliWorstCaseLoss_eq_of_mean_le hint hτ (le_of_not_ge hy)

/-- For any Borel probability measure `μ` with finite first moment (`Integrable id μ`) and
`τ_lo ≤ τ_hi`, at the mean offer `y = ∫ ω, ω ∂μ`, `bernoulliWorstCaseLoss μ τ_lo τ_hi` agrees
with `expectedBernoulliLoss μ τ` for every `τ`. -/
theorem bernoulliWorstCaseLoss_at_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ_lo τ_hi : ℝ} (hτ : τ_lo ≤ τ_hi) (τ : ℝ) :
    bernoulliWorstCaseLoss μ τ_lo τ_hi (∫ ω, ω ∂μ) = expectedBernoulliLoss μ τ (∫ ω, ω ∂μ) := by
  rw [bernoulliWorstCaseLoss_eq_of_le_mean hint hτ le_rfl,
    expectedBernoulliLoss_eq_of_eq_mean hint τ_hi τ]

/-- Closed-form optimal offer under interval ambiguity `[τ_lo, τ_hi]` for `τ`:
`μ.quantile τ_hi` when `μ.quantile τ_hi < 𝔼[ω]`, `μ.quantile τ_lo` when `𝔼[ω] < μ.quantile τ_lo`,
and `𝔼[ω]` otherwise. -/
noncomputable def yStarBernoulli (μ : Measure ℝ) (τ_lo τ_hi : ℝ) : ℝ :=
  if μ.quantile τ_hi < ∫ ω, ω ∂μ then μ.quantile τ_hi
  else if ∫ ω, ω ∂μ < μ.quantile τ_lo then μ.quantile τ_lo
  else ∫ ω, ω ∂μ

/-- Definitional unfolding of `Papers.arxiv_2209_08639.yStarBernoulli`. -/
theorem yStarBernoulli_def (μ : Measure ℝ) (τ_lo τ_hi : ℝ) :
    yStarBernoulli μ τ_lo τ_hi =
      if μ.quantile τ_hi < ∫ ω, ω ∂μ then μ.quantile τ_hi
      else if ∫ ω, ω ∂μ < μ.quantile τ_lo then μ.quantile τ_lo
      else ∫ ω, ω ∂μ :=
  (rfl)

/-- For a degenerate interval `[τ, τ]`, `yStarBernoulli μ τ τ` collapses to `μ.quantile τ`. -/
@[simp]
theorem yStarBernoulli_self (μ : Measure ℝ) (τ : ℝ) :
    yStarBernoulli μ τ τ = μ.quantile τ := by
  rw [yStarBernoulli_def]
  rcases lt_trichotomy (μ.quantile τ) (∫ ω, ω ∂μ) with hlt | heq | hgt
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), heq]
  · rw [ite_eq_right (lt_asymm hgt), ite_eq_left hgt]

/-- Mutual exclusivity of the two tail regimes when `μ.quantile τ_lo ≤ μ.quantile τ_hi`. -/
theorem not_quantile_hi_lt_and_lt_quantile_lo (μ : Measure ℝ) {τ_lo τ_hi : ℝ}
    (hq : μ.quantile τ_lo ≤ μ.quantile τ_hi) :
    ¬ (μ.quantile τ_hi < ∫ ω, ω ∂μ ∧ ∫ ω, ω ∂μ < μ.quantile τ_lo) := by
  rintro ⟨h1, h2⟩
  linarith

/-- Indicator-sum presentation of `yStarBernoulli` over the three mean–quantile regimes whenever
`μ.quantile τ_lo ≤ μ.quantile τ_hi`. -/
theorem yStarBernoulli_eq_indicator_sum (μ : Measure ℝ) {τ_lo τ_hi : ℝ}
    (hq : μ.quantile τ_lo ≤ μ.quantile τ_hi) :
    yStarBernoulli μ τ_lo τ_hi =
      (if μ.quantile τ_hi < ∫ ω, ω ∂μ then (1 : ℝ) else 0) * μ.quantile τ_hi +
      (if ∫ ω, ω ∂μ < μ.quantile τ_lo then (1 : ℝ) else 0) * μ.quantile τ_lo +
      (if ∫ ω, ω ∂μ ≤ μ.quantile τ_hi ∧ μ.quantile τ_lo ≤ ∫ ω, ω ∂μ then (1 : ℝ) else 0) *
        ∫ ω, ω ∂μ := by
  rw [yStarBernoulli_def]
  by_cases h1 : μ.quantile τ_hi < ∫ ω, ω ∂μ
  · have h2 : ¬ ∫ ω, ω ∂μ < μ.quantile τ_lo := fun hlt ↦
      not_quantile_hi_lt_and_lt_quantile_lo μ hq ⟨h1, hlt⟩
    simp [h1, h2, h1.not_ge]
  · by_cases h2 : ∫ ω, ω ∂μ < μ.quantile τ_lo
    · simp [h1, h2, h2.not_ge]
    · simp [h1, h2, not_lt.mp h1, not_lt.mp h2]

/-- First regime simplification of `yStarBernoulli`: `μ.quantile τ_hi < 𝔼[ω]`. -/
theorem yStarBernoulli_eq_quantile_hi (μ : Measure ℝ) {τ_lo τ_hi : ℝ}
    (h : μ.quantile τ_hi < ∫ ω, ω ∂μ) :
    yStarBernoulli μ τ_lo τ_hi = μ.quantile τ_hi := by
  rw [yStarBernoulli_def, ite_eq_left h]

/-- Second regime simplification of `yStarBernoulli`: `𝔼[ω] < μ.quantile τ_lo`. -/
theorem yStarBernoulli_eq_quantile_lo (μ : Measure ℝ) {τ_lo τ_hi : ℝ}
    (hq : μ.quantile τ_lo ≤ μ.quantile τ_hi) (h : ∫ ω, ω ∂μ < μ.quantile τ_lo) :
    yStarBernoulli μ τ_lo τ_hi = μ.quantile τ_lo := by
  have h1 : ¬ μ.quantile τ_hi < ∫ ω, ω ∂μ := fun hlt ↦
    not_quantile_hi_lt_and_lt_quantile_lo μ hq ⟨hlt, h⟩
  rw [yStarBernoulli_def, ite_eq_right h1, ite_eq_left h]

/-- Third (mean) regime simplification of `yStarBernoulli`:
`μ.quantile τ_lo ≤ 𝔼[ω] ≤ μ.quantile τ_hi`. -/
theorem yStarBernoulli_eq_mean (μ : Measure ℝ) {τ_lo τ_hi : ℝ}
    (h1 : μ.quantile τ_lo ≤ ∫ ω, ω ∂μ) (h2 : ∫ ω, ω ∂μ ≤ μ.quantile τ_hi) :
    yStarBernoulli μ τ_lo τ_hi = ∫ ω, ω ∂μ := by
  rw [yStarBernoulli_def, ite_eq_right h2.not_gt, ite_eq_right h1.not_gt]

/-- For any Borel probability measure `μ` with finite first moment (`Integrable id μ`), left of
any cumulative crossing point (`μ.real (Iio q) ≤ τ`), `expectedBernoulliLoss μ τ` is antitone
(nonincreasing). -/
theorem expectedBernoulliLoss_antitoneOn_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ q : ℝ} (hq : μ.real (Set.Iio q) ≤ τ) :
    AntitoneOn (expectedBernoulliLoss μ τ) (Set.Iic q) := by
  intro y₁ _ y₂ hy₂ hy
  have hle := expectedBernoulliLoss_sub_le hint τ hy
  have hIio : μ.real (Set.Iio y₂) ≤ τ := (measureReal_mono (Set.Iio_subset_Iio hy₂)).trans hq
  have hnp : (y₂ - y₁) * (μ.real (Set.Iio y₂) - τ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) (sub_nonpos.mpr hIio)
  linarith

/-- For any Borel probability measure `μ` with finite first moment (`Integrable id μ`), right of
any cumulative crossing point (`τ ≤ cdf μ q`), `expectedBernoulliLoss μ τ` is monotone
(nondecreasing). -/
theorem expectedBernoulliLoss_monotoneOn_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ q : ℝ} (hq : τ ≤ ProbabilityTheory.cdf μ q) :
    MonotoneOn (expectedBernoulliLoss μ τ) (Set.Ici q) := by
  intro y₁ hy₁ y₂ _ hy
  have hge := expectedBernoulliLoss_sub_ge hint τ hy
  have hcdf : τ ≤ ProbabilityTheory.cdf μ y₁ := hq.trans (monotone_cdf μ hy₁)
  have hnn : 0 ≤ (y₂ - y₁) * (ProbabilityTheory.cdf μ y₁ - τ) :=
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hcdf)
  linarith

private lemma isMinOn_bernoulliWorstCaseLoss_of_quantile_bounds {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) {τ_lo τ_hi : ℝ}
    (hτ : τ_lo ≤ τ_hi) (hq : μ.quantile τ_lo ≤ μ.quantile τ_hi)
    (hIio_hi : μ.real (Set.Iio (μ.quantile τ_hi)) ≤ τ_hi)
    (hcdf_hi : τ_hi ≤ ProbabilityTheory.cdf μ (μ.quantile τ_hi))
    (hIio_lo : μ.real (Set.Iio (μ.quantile τ_lo)) ≤ τ_lo)
    (hcdf_lo : τ_lo ≤ ProbabilityTheory.cdf μ (μ.quantile τ_lo)) :
    IsMinOn (bernoulliWorstCaseLoss μ τ_lo τ_hi) Set.univ (yStarBernoulli μ τ_lo τ_hi) := by
  let m := ∫ ω, ω ∂μ
  let qLo := μ.quantile τ_lo
  let qHi := μ.quantile τ_hi
  have hanti_hi := expectedBernoulliLoss_antitoneOn_Iic hint hIio_hi
  have hmono_lo := expectedBernoulliLoss_monotoneOn_Ici hint hcdf_lo
  have hmin_hi := (isMinOn_expectedBernoulliLoss_iff hint τ_hi qHi).mpr ⟨hIio_hi, hcdf_hi⟩
  have hmin_lo := (isMinOn_expectedBernoulliLoss_iff hint τ_lo qLo).mpr ⟨hIio_lo, hcdf_lo⟩
  rw [isMinOn_univ_iff]
  intro y
  rw [bernoulliWorstCaseLoss_eq_ite hint hτ y]
  by_cases h1 : qHi < m
  · rw [yStarBernoulli_eq_quantile_hi μ h1, bernoulliWorstCaseLoss_eq_of_le_mean hint hτ h1.le]
    split_ifs with hym
    · exact hmin_hi (Set.mem_univ y)
    · have hmy : m ≤ y := le_of_not_ge hym
      exact (hmin_hi (Set.mem_univ m)).trans_eq (expectedBernoulliLoss_eq_of_eq_mean hint τ_hi τ_lo)
        |>.trans (hmono_lo (hq.trans h1.le) (hq.trans (h1.le.trans hmy)) hmy)
  · have hm_le_hi : m ≤ qHi := not_lt.mp h1
    by_cases h2 : m < qLo
    · rw [yStarBernoulli_eq_quantile_lo μ hq h2, bernoulliWorstCaseLoss_eq_of_mean_le hint hτ h2.le]
      split_ifs with hym
      · exact (hmin_lo (Set.mem_univ m)).trans_eq
          (expectedBernoulliLoss_eq_of_eq_mean hint τ_lo τ_hi)
          |>.trans (hanti_hi (hym.trans hm_le_hi) hm_le_hi hym)
      · exact hmin_lo (Set.mem_univ y)
    · have hlo_le_m : qLo ≤ m := not_lt.mp h2
      rw [yStarBernoulli_eq_mean μ hlo_le_m hm_le_hi, bernoulliWorstCaseLoss_at_mean hint hτ τ_hi]
      split_ifs with hym
      · exact hanti_hi (hym.trans hm_le_hi) hm_le_hi hym
      · rw [expectedBernoulliLoss_eq_of_eq_mean hint τ_hi τ_lo]
        exact hmono_lo hlo_le_m (hlo_le_m.trans (le_of_not_ge hym)) (le_of_not_ge hym)

/-- **Distributionally robust Bernoulli newsvendor optimality (interior ambiguity about `F_s`)**:
for any Borel probability measure `μ` with finite first moment and any interior interval
`0 < τ_lo ≤ τ_hi < 1`, `yStarBernoulli μ τ_lo τ_hi` globally minimizes
`bernoulliWorstCaseLoss μ τ_lo τ_hi` on `ℝ`. -/
theorem isMinOn_bernoulliWorstCaseLoss_yStarBernoulli {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ_lo τ_hi : ℝ}
    (hlo : 0 < τ_lo) (hτ : τ_lo ≤ τ_hi) (hhi : τ_hi < 1) :
    IsMinOn (bernoulliWorstCaseLoss μ τ_lo τ_hi) Set.univ (yStarBernoulli μ τ_lo τ_hi) := by
  have hlo1 : τ_lo < 1 := hτ.trans_lt hhi
  have hhi0 : 0 < τ_hi := hlo.trans_le hτ
  exact isMinOn_bernoulliWorstCaseLoss_of_quantile_bounds hint hτ
    (μ.monotoneOn_quantile ⟨hlo, hlo1⟩ ⟨hhi0, hhi⟩ hτ)
    (μ.measureReal_Iio_quantile_le hhi0) (μ.le_cdf_quantile hhi)
    (μ.measureReal_Iio_quantile_le hlo) (μ.le_cdf_quantile hlo1)

private lemma measureReal_Iio_quantile_le_of_support_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ : ℝ} (h0 : 0 ≤ τ) :
    μ.real (Set.Iio (μ.quantile τ)) ≤ τ := by
  rcases h0.eq_or_lt with rfl | hpos
  · rw [Measure.quantile_of_nonpos _ le_rfl]
    have hIio : μ (Set.Iio (0 : ℝ)) = 0 :=
      measure_mono_null (t := (Set.Icc (0 : ℝ) 1)ᶜ) (fun _ hx hmem ↦ hx.not_ge hmem.1) hsupp
    simp [Measure.real, hIio]
  · exact μ.measureReal_Iio_quantile_le hpos

private lemma le_cdf_quantile_of_support_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ : ℝ} (h1 : τ ≤ 1) :
    τ ≤ ProbabilityTheory.cdf μ (μ.quantile τ) := by
  rcases h1.eq_or_lt with rfl | hlt
  · have hne : {x : ℝ | 1 ≤ ProbabilityTheory.cdf μ x}.Nonempty :=
      ⟨1, (cdf_eq_one_of_support_Icc hsupp le_rfl).ge⟩
    have key : ∀ r : Set.Ioi (μ.quantile 1), (1 : ℝ) ≤ ProbabilityTheory.cdf μ r := by
      rintro ⟨r, hr⟩; rw [Set.mem_Ioi, Measure.quantile_def] at hr
      obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne hr
      exact hy.trans (monotone_cdf μ hyr.le)
    simpa only [StieltjesFunction.iInf_Ioi_eq] using le_ciInf key
  · exact μ.le_cdf_quantile hlt

private lemma quantile_mono_of_support_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ₁ τ₂ : ℝ}
    (h0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₂) (h1 : τ₂ ≤ 1) :
    μ.quantile τ₁ ≤ μ.quantile τ₂ := by
  rcases h0.eq_or_lt with rfl | h0'
  · rw [Measure.quantile_of_nonpos _ le_rfl]
    rcases h1.eq_or_lt with rfl | h1'
    · rw [Measure.quantile_def]
      refine le_csInf ⟨1, (cdf_eq_one_of_support_Icc hsupp le_rfl).ge⟩ fun x hx ↦ ?_
      by_contra! hlt
      have hx1 : (1 : ℝ) ≤ ProbabilityTheory.cdf μ x := hx
      linarith [cdf_eq_zero_of_support_Icc hsupp hlt]
    · rcases hτ.eq_or_lt with rfl | h2'
      · rw [Measure.quantile_of_nonpos _ le_rfl]
      · exact (ordConnected_Icc.quantile_mem (ae_mem_Icc_of_support_Icc hsupp) h2' h1').1
  · rcases h1.eq_or_lt with rfl | h1'
    · rw [Measure.quantile_def, Measure.quantile_def]
      exact csInf_le_csInf (μ.bddBelow_setOf_le_cdf h0')
        ⟨1, (cdf_eq_one_of_support_Icc hsupp le_rfl).ge⟩ fun _ hx ↦ hτ.trans hx
    · exact μ.monotoneOn_quantile ⟨h0', hτ.trans_lt h1'⟩ ⟨h0'.trans_le hτ, h1'⟩ hτ

/-- **Distributionally robust Bernoulli newsvendor optimality on `[0, 1]`**: for any Borel
probability measure `μ` supported on `[0, 1]` and any closed subinterval `[τ_lo, τ_hi] ⊆ [0, 1]`,
`yStarBernoulli μ τ_lo τ_hi` globally minimizes `bernoulliWorstCaseLoss μ τ_lo τ_hi` on `ℝ`. -/
theorem isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ_lo τ_hi : ℝ}
    (h0 : 0 ≤ τ_lo) (hτ : τ_lo ≤ τ_hi) (h1 : τ_hi ≤ 1) :
    IsMinOn (bernoulliWorstCaseLoss μ τ_lo τ_hi) Set.univ (yStarBernoulli μ τ_lo τ_hi) :=
  isMinOn_bernoulliWorstCaseLoss_of_quantile_bounds (integrable_id_of_support_Icc hsupp) hτ
    (quantile_mono_of_support_Icc hsupp h0 hτ h1)
    (measureReal_Iio_quantile_le_of_support_Icc hsupp (h0.trans hτ))
    (le_cdf_quantile_of_support_Icc hsupp h1)
    (measureReal_Iio_quantile_le_of_support_Icc hsupp h0)
    (le_cdf_quantile_of_support_Icc hsupp (hτ.trans h1))

/-- Distributionally robust optimality for uniform ambiguity sets: for `μ` supported on `[0, 1]`,
`τHat ∈ [0, 1]`, and `0 ≤ ε`, `yStarBernoulli` minimizes the worst-case loss over
`uniformTauBall τHat ε`. -/
theorem isMinOn_bernoulliWorstCaseLoss_uniformTauBall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τHat ε : ℝ}
    (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) :
    IsMinOn (bernoulliWorstCaseLoss μ (uniformTauLower τHat ε) (uniformTauUpper τHat ε))
      Set.univ (yStarBernoulli μ (uniformTauLower τHat ε) (uniformTauUpper τHat ε)) :=
  isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc hsupp
    (by rw [uniformTauLower_def]; exact le_max_right _ _)
    (uniformTauLower_le_uniformTauUpper hτ hε)
    (by rw [uniformTauUpper_def]; exact min_le_right _ _)

/-- Distributionally robust optimality for level-adjusted ambiguity sets: for `μ` supported on
`[0, 1]`, `τHat ∈ [0, 1]`, `0 ≤ ε`, and `θ ∈ [0, 1]`, `yStarBernoulli` minimizes the worst-case
loss over `levelAdjustedTauBall τHat ε θ`. -/
theorem isMinOn_bernoulliWorstCaseLoss_levelAdjustedTauBall {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τHat ε θ : ℝ}
    (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMinOn
      (bernoulliWorstCaseLoss μ (levelAdjustedTauLower τHat ε θ) (levelAdjustedTauUpper τHat ε θ))
      Set.univ
      (yStarBernoulli μ (levelAdjustedTauLower τHat ε θ) (levelAdjustedTauUpper τHat ε θ)) :=
  isMinOn_bernoulliWorstCaseLoss_yStarBernoulli_of_support_Icc hsupp
    (by rw [levelAdjustedTauLower_def]; exact le_max_right _ _)
    (levelAdjustedTauLower_le_levelAdjustedTauUpper hτ hε hθ0 hθ1)
    (by rw [levelAdjustedTauUpper_def]; exact min_le_right _ _)

private lemma quantile_mem_Icc_of_support_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    μ.quantile τ ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo := quantile_mono_of_support_Icc hsupp le_rfl h0 h1
  have hhi := quantile_mono_of_support_Icc hsupp h0 h1 le_rfl
  rw [Measure.quantile_of_nonpos _ le_rfl] at hlo
  exact ⟨hlo, hhi.trans (by
    rw [Measure.quantile_def]; exact csInf_le (μ.bddBelow_setOf_le_cdf zero_lt_one)
      (cdf_eq_one_of_support_Icc hsupp le_rfl).ge)⟩

private lemma integral_id_le_quantile_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∫ ω, ω ∂μ ≤ μ.quantile 1 := by
  have hcdf1 := le_antisymm (cdf_le_one μ _) (le_cdf_quantile_of_support_Icc hsupp le_rfl)
  have hae : ∀ᵐ ω ∂μ, ω ≤ μ.quantile 1 := by
    rw [ae_iff, show {ω : ℝ | ¬ ω ≤ μ.quantile 1} = Set.Ioi (μ.quantile 1) by ext ω; simp]
    exact (measureReal_eq_zero_iff (μ := μ) (s := Set.Ioi (μ.quantile 1))).mp
      (by rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf1, sub_self])
  calc
    ∫ ω, ω ∂μ ≤ ∫ _ : ℝ, μ.quantile 1 ∂μ :=
      integral_mono_ae (integrable_id_of_support_Icc hsupp) (integrable_const _) hae
    _ = μ.quantile 1 := by simp

private lemma expectedBernoulliLoss_strictAntiOn_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmono : StrictMonoOn (ProbabilityTheory.cdf μ) (Set.Icc 0 1))
    {τ q : ℝ} (hτ : 0 < τ) (hq_mem : q ∈ Set.Icc (0 : ℝ) 1)
    (hq : μ.real (Set.Iio q) ≤ τ) :
    StrictAntiOn (expectedBernoulliLoss μ τ) (Set.Iic q) := by
  have hint : Integrable id μ := integrable_id_of_support_Icc hsupp
  have hanti := expectedBernoulliLoss_antitoneOn_Iic hint hq
  intro y₁ _ y₂ hy₂ hy
  rcases le_or_gt y₂ 0 with hy2_le | hy2_pos
  · have hIio : μ.real (Set.Iio y₂) = 0 := by
      have hnull : μ (Set.Iio y₂) = 0 := measure_mono_null (t := (Set.Icc (0 : ℝ) 1)ᶜ)
        (fun _ hx hmem ↦ (hx.trans_le hy2_le).not_ge hmem.1) hsupp
      simp [Measure.real, hnull]
    have hle := expectedBernoulliLoss_sub_le hint τ hy.le
    rw [hIio] at hle
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hy) (by linarith : 0 - τ < 0)]
  · obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt hy hy2_pos)
    obtain ⟨e, hde, he2⟩ := exists_between hd2
    have hd0 : 0 < d := (le_max_right y₁ 0).trans_lt hd1
    have hy1_lt_d : y₁ < d := (le_max_left y₁ 0).trans_lt hd1
    have hcdf_lt := hmono ⟨hd0.le, (hde.trans he2).le.trans (hy₂.trans hq_mem.2)⟩
      ⟨(hd0.trans hde).le, he2.le.trans (hy₂.trans hq_mem.2)⟩ hde
    have hIio_d_lt : μ.real (Set.Iio d) < τ := by
      have h1 : μ.real (Set.Iio d) ≤ ProbabilityTheory.cdf μ d := by
        rw [cdf_eq_real]; exact measureReal_mono Set.Iio_subset_Iic_self
      have h2 : ProbabilityTheory.cdf μ e ≤ μ.real (Set.Iio y₂) := by
        rw [cdf_eq_real]; exact measureReal_mono (Set.Iic_subset_Iio.mpr he2)
      have h3 := measureReal_mono (μ := μ) (Set.Iio_subset_Iio hy₂)
      linarith
    have hle := expectedBernoulliLoss_sub_le hint τ hy1_lt_d.le
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hy1_lt_d) (sub_neg.mpr hIio_d_lt)
    exact (hanti (Set.mem_Iic.mpr ((hde.trans he2).le.trans hy₂)) hy₂ (hde.trans he2).le).trans_lt
      (by linarith)

private lemma expectedBernoulliLoss_strictMonoOn_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmono : StrictMonoOn (ProbabilityTheory.cdf μ) (Set.Icc 0 1))
    {τ q : ℝ} (hτ : τ < 1) (hq_mem : q ∈ Set.Icc (0 : ℝ) 1)
    (hq : τ ≤ ProbabilityTheory.cdf μ q) :
    StrictMonoOn (expectedBernoulliLoss μ τ) (Set.Ici q) := by
  have hint : Integrable id μ := integrable_id_of_support_Icc hsupp
  have hmon := expectedBernoulliLoss_monotoneOn_Ici hint hq
  intro y₁ hy₁ y₂ _ hy
  rcases le_or_gt 1 y₁ with hy1_ge | hy1_lt
  · have hge := expectedBernoulliLoss_sub_ge hint τ hy.le
    rw [cdf_eq_one_of_support_Icc hsupp hy1_ge] at hge
    nlinarith [mul_pos (sub_pos.mpr hy) (sub_pos.mpr hτ)]
  · obtain ⟨e, hy1e, he_min⟩ := exists_between (lt_min hy hy1_lt)
    have he2 := he_min.trans_le (min_le_left _ _)
    have hcdf_lt : τ < ProbabilityTheory.cdf μ e := (hq.trans (monotone_cdf μ hy₁)).trans_lt
      (hmono ⟨hq_mem.1.trans hy₁, hy1_lt.le⟩
        ⟨(hq_mem.1.trans hy₁).trans hy1e.le, (he_min.trans_le (min_le_right _ _)).le⟩ hy1e)
    have hge := expectedBernoulliLoss_sub_ge hint τ he2.le
    have hpos := mul_pos (sub_pos.mpr he2) (sub_pos.mpr hcdf_lt)
    exact (hmon hy₁ (hy₁.trans hy1e.le) hy1e.le).trans_lt (by linarith)

/-- **Uniqueness of the optimal offer under ambiguity about `F_s`**: if `μ` is supported on
`[0, 1]` with `cdf μ` strictly increasing on `[0, 1]`, then for every interval
`[τ_lo, τ_hi] ⊆ [0, 1]` not collapsing to `{0}` (`0 < τ_hi`) or `{1}` (`τ_lo < 1`),
`yStarBernoulli μ τ_lo τ_hi` is the unique global minimizer of `bernoulliWorstCaseLoss μ τ_lo τ_hi`
on `ℝ`. -/
theorem eq_yStarBernoulli_of_isMinOn_bernoulliWorstCaseLoss {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmono : StrictMonoOn (ProbabilityTheory.cdf μ) (Set.Icc 0 1))
    {τ_lo τ_hi y : ℝ} (h0 : 0 ≤ τ_lo) (hτ : τ_lo ≤ τ_hi) (h1 : τ_hi ≤ 1)
    (hhi_pos : 0 < τ_hi) (hlo_lt : τ_lo < 1)
    (hmin : IsMinOn (bernoulliWorstCaseLoss μ τ_lo τ_hi) Set.univ y) :
    y = yStarBernoulli μ τ_lo τ_hi := by
  have hint : Integrable id μ := integrable_id_of_support_Icc hsupp
  let m := ∫ ω, ω ∂μ
  let qLo := μ.quantile τ_lo
  let qHi := μ.quantile τ_hi
  have hq := quantile_mono_of_support_Icc hsupp h0 hτ h1
  have hqLo_mem := quantile_mem_Icc_of_support_Icc hsupp h0 (hτ.trans h1)
  have hqHi_mem := quantile_mem_Icc_of_support_Icc hsupp (h0.trans hτ) h1
  have hIio_hi := measureReal_Iio_quantile_le_of_support_Icc hsupp (h0.trans hτ)
  have hcdf_hi := le_cdf_quantile_of_support_Icc hsupp h1
  have hIio_lo := measureReal_Iio_quantile_le_of_support_Icc hsupp h0
  have hcdf_lo := le_cdf_quantile_of_support_Icc hsupp (hτ.trans h1)
  have hsAnti_hi := expectedBernoulliLoss_strictAntiOn_Iic hsupp hmono hhi_pos hqHi_mem hIio_hi
  have hsMono_lo := expectedBernoulliLoss_strictMonoOn_Ici hsupp hmono hlo_lt hqLo_mem hcdf_lo
  have hy_le := hmin (Set.mem_univ (yStarBernoulli μ τ_lo τ_hi))
  have hstrict_lt : ∀ y < yStarBernoulli μ τ_lo τ_hi,
      bernoulliWorstCaseLoss μ τ_lo τ_hi (yStarBernoulli μ τ_lo τ_hi) <
        bernoulliWorstCaseLoss μ τ_lo τ_hi y := by
    intro y hlt
    by_cases h1c : qHi < m
    · rw [yStarBernoulli_eq_quantile_hi μ h1c] at hlt ⊢
      rw [bernoulliWorstCaseLoss_eq_of_le_mean hint hτ h1c.le,
        bernoulliWorstCaseLoss_eq_of_le_mean hint hτ (hlt.le.trans h1c.le)]
      exact hsAnti_hi hlt.le le_rfl hlt
    · have hm_le_hi : m ≤ qHi := not_lt.mp h1c
      by_cases h2c : m < qLo
      · have hlo_pos : 0 < τ_lo := by
          by_contra! h0'; have hm0 := (integral_id_mem_Icc_of_support_Icc hsupp).1
          dsimp only [qLo] at h2c
          rw [le_antisymm h0' h0, Measure.quantile_of_nonpos _ le_rfl] at h2c; linarith
        have hsAnti_lo :=
          expectedBernoulliLoss_strictAntiOn_Iic hsupp hmono hlo_pos hqLo_mem hIio_lo
        rw [yStarBernoulli_eq_quantile_lo μ hq h2c] at hlt ⊢
        rw [bernoulliWorstCaseLoss_eq_of_mean_le hint hτ h2c.le,
          bernoulliWorstCaseLoss_eq_ite hint hτ y]
        split_ifs with hym
        · have hm_lt := hsAnti_lo h2c.le le_rfl h2c
          rw [expectedBernoulliLoss_eq_of_eq_mean hint τ_lo τ_hi] at hm_lt
          rcases hym.eq_or_lt with rfl | hym'
          · exact hm_lt
          · exact hm_lt.trans (hsAnti_hi (hym.trans hm_le_hi) hm_le_hi hym')
        · exact hsAnti_lo hlt.le le_rfl hlt
      · have hlo_le_m : qLo ≤ m := not_lt.mp h2c
        rw [yStarBernoulli_eq_mean μ hlo_le_m hm_le_hi] at hlt ⊢
        rw [bernoulliWorstCaseLoss_at_mean hint hτ τ_hi,
          bernoulliWorstCaseLoss_eq_of_le_mean hint hτ hlt.le]
        exact hsAnti_hi (hlt.le.trans hm_le_hi) hm_le_hi hlt
  have hstrict_gt : ∀ y, yStarBernoulli μ τ_lo τ_hi < y →
      bernoulliWorstCaseLoss μ τ_lo τ_hi (yStarBernoulli μ τ_lo τ_hi) <
        bernoulliWorstCaseLoss μ τ_lo τ_hi y := by
    intro y hgt
    by_cases h1c : qHi < m
    · have hhi_lt : τ_hi < 1 := by
        by_contra! h1'; have hm1 := integral_id_le_quantile_one hsupp
        dsimp only [qHi] at h1c; rw [le_antisymm h1 h1'] at h1c; linarith
      have hsMono_hi := expectedBernoulliLoss_strictMonoOn_Ici hsupp hmono hhi_lt hqHi_mem hcdf_hi
      rw [yStarBernoulli_eq_quantile_hi μ h1c] at hgt ⊢
      rw [bernoulliWorstCaseLoss_eq_of_le_mean hint hτ h1c.le,
        bernoulliWorstCaseLoss_eq_ite hint hτ y]
      split_ifs with hym
      · exact hsMono_hi le_rfl hgt.le hgt
      · have hm_lt := hsMono_hi le_rfl h1c.le h1c
        rw [expectedBernoulliLoss_eq_of_eq_mean hint τ_hi τ_lo] at hm_lt
        have hmy := lt_of_not_ge hym
        exact hm_lt.trans (hsMono_lo (hq.trans h1c.le) (hq.trans (h1c.le.trans hmy.le)) hmy)
    · have hm_le_hi : m ≤ qHi := not_lt.mp h1c
      by_cases h2c : m < qLo
      · rw [yStarBernoulli_eq_quantile_lo μ hq h2c] at hgt ⊢
        rw [bernoulliWorstCaseLoss_eq_of_mean_le hint hτ h2c.le,
          bernoulliWorstCaseLoss_eq_of_mean_le hint hτ (h2c.le.trans hgt.le)]
        exact hsMono_lo le_rfl hgt.le hgt
      · have hlo_le_m : qLo ≤ m := not_lt.mp h2c
        rw [yStarBernoulli_eq_mean μ hlo_le_m hm_le_hi] at hgt ⊢
        rw [bernoulliWorstCaseLoss_at_mean hint hτ τ_lo,
          bernoulliWorstCaseLoss_eq_of_mean_le hint hτ hgt.le]
        exact hsMono_lo hlo_le_m (hlo_le_m.trans hgt.le) hgt
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hstrict_lt y hlt).not_ge hy_le
  · exact (hstrict_gt y hgt).not_ge hy_le

/-! #### Corollary 2: Robust limit (`ε → ∞`) and large-radius saturation -/

/-- **Robust optimization limit (`τ ∈ [0, 1]`)**: for any Borel probability measure `μ` with
finite first moment, the mean `∫ ω, ω ∂μ` globally minimizes `bernoulliWorstCaseLoss μ 0 1`
on `ℝ`. -/
theorem isMinOn_bernoulliWorstCaseLoss_robust {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    IsMinOn (bernoulliWorstCaseLoss μ 0 1) Set.univ (∫ ω, ω ∂μ) := by
  rw [isMinOn_univ_iff]; intro y
  rw [bernoulliWorstCaseLoss_at_mean hint zero_le_one 1,
    bernoulliWorstCaseLoss_eq_ite hint zero_le_one]
  split_ifs with hy
  · rw [expectedBernoulliLoss_one_tau, expectedBernoulliLoss_one_tau]
    exact integral_mono_ae ((hint.sub (integrable_const _)).sup (integrable_const 0))
      ((hint.sub (integrable_const y)).sup (integrable_const 0))
      (Eventually.of_forall fun ω ↦ max_le_max_right 0 (sub_le_sub_left hy ω))
  · rw [expectedBernoulliLoss_eq_of_eq_mean hint 1 0, expectedBernoulliLoss_zero_tau,
      expectedBernoulliLoss_zero_tau]
    exact integral_mono_ae (((integrable_const _).sub hint).sup (integrable_const 0))
      (((integrable_const y).sub hint).sup (integrable_const 0))
      (Eventually.of_forall fun ω ↦ max_le_max_right 0 (sub_le_sub_right (le_of_not_ge hy) ω))

/-- At `[0, 1]`, `yStarBernoulli μ 0 1` equals `∫ ω, ω ∂μ` whenever `μ` is supported on `[0, 1]`. -/
theorem yStarBernoulli_zero_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    yStarBernoulli μ 0 1 = ∫ ω, ω ∂μ := by
  have h0 : μ.quantile 0 ≤ ∫ ω, ω ∂μ := by
    rw [Measure.quantile_of_nonpos _ le_rfl]; exact (integral_id_mem_Icc_of_support_Icc hsupp).1
  exact yStarBernoulli_eq_mean μ h0 (integral_id_le_quantile_one hsupp)

private lemma uniformTau_eq_zero_one {τHat ε : ℝ} (hε : max τHat (1 - τHat) ≤ ε) :
    uniformTauLower τHat ε = 0 ∧ uniformTauUpper τHat ε = 1 :=
  ⟨by rw [uniformTauLower_def]; exact max_eq_right (by linarith [le_max_left τHat (1 - τHat)]),
   by rw [uniformTauUpper_def]; exact min_eq_right (by linarith [le_max_right τHat (1 - τHat)])⟩

/-- Uniform ball saturation in the robust limit: for any Borel probability measure `μ` with finite
first moment (`Integrable id μ`), whenever `max τHat (1 - τHat) ≤ ε`, the uniform ambiguity ball
equals `[0, 1]` and `∫ ω, ω ∂μ` globally minimizes the uniform worst-case loss. -/
theorem uniformTauBall_worstCase_eq_robust {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τHat ε : ℝ} (hε : max τHat (1 - τHat) ≤ ε) :
    bernoulliWorstCaseLoss μ (uniformTauLower τHat ε) (uniformTauUpper τHat ε) =
        bernoulliWorstCaseLoss μ 0 1 ∧
      IsMinOn (bernoulliWorstCaseLoss μ (uniformTauLower τHat ε) (uniformTauUpper τHat ε))
        Set.univ (∫ ω, ω ∂μ) := by
  rw [(uniformTau_eq_zero_one hε).1, (uniformTau_eq_zero_one hε).2]
  exact ⟨rfl, isMinOn_bernoulliWorstCaseLoss_robust hint⟩

/-- Under `[0, 1]` support and `max τHat (1 - τHat) ≤ ε`, `yStarBernoulli` on the uniform ball
equals `∫ ω, ω ∂μ`. -/
theorem yStarBernoulli_uniformTauBall_eq_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τHat ε : ℝ} (hε : max τHat (1 - τHat) ≤ ε) :
    yStarBernoulli μ (uniformTauLower τHat ε) (uniformTauUpper τHat ε) = ∫ ω, ω ∂μ := by
  rw [(uniformTau_eq_zero_one hε).1, (uniformTau_eq_zero_one hε).2, yStarBernoulli_zero_one hsupp]

private lemma max_le_levelAdjustedRadius {τHat ε θ : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε : 1 / (1 - θ) ≤ ε) :
    max τHat (1 - τHat) ≤ levelAdjustedRadius τHat ε θ := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1 : (1 : ℝ) ≤ ε * (1 - θ) := by
    have hmul := mul_le_mul_of_nonneg_right hε hpos.le
    rwa [div_mul_cancel₀ 1 hpos.ne'] at hmul
  exact (max_le hτ.2 (by linarith [hτ.1])).trans (h1.trans
    (ge_levelAdjustedRadius_mul_one_sub ((div_pos zero_lt_one hpos).le.trans hε) hθ0))

/-- Level-adjusted ball saturation in the robust limit: for any Borel probability measure `μ` with
finite first moment (`Integrable id μ`), whenever `τHat ∈ [0, 1]`, `θ ∈ [0, 1)`, and
`1 / (1 - θ) ≤ ε`, the level-adjusted ambiguity ball equals `[0, 1]` and `∫ ω, ω ∂μ` globally
minimizes the level-adjusted worst-case loss. -/
theorem levelAdjustedTauBall_worstCase_eq_robust {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τHat ε θ : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε : 1 / (1 - θ) ≤ ε) :
    bernoulliWorstCaseLoss μ (levelAdjustedTauLower τHat ε θ) (levelAdjustedTauUpper τHat ε θ) =
        bernoulliWorstCaseLoss μ 0 1 ∧
      IsMinOn
        (bernoulliWorstCaseLoss μ (levelAdjustedTauLower τHat ε θ) (levelAdjustedTauUpper τHat ε θ))
        Set.univ (∫ ω, ω ∂μ) := by
  rw [levelAdjustedTauLower_eq_uniformTauLower, levelAdjustedTauUpper_eq_uniformTauUpper]
  exact uniformTauBall_worstCase_eq_robust hint (max_le_levelAdjustedRadius hτ hθ0 hθ1 hε)

/-- Under `[0, 1]` support, `τHat ∈ [0, 1]`, `θ ∈ [0, 1)`, and `1 / (1 - θ) ≤ ε`, `yStarBernoulli`
on the level-adjusted ball equals `∫ ω, ω ∂μ`. -/
theorem yStarBernoulli_levelAdjustedTauBall_eq_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {τHat ε θ : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε : 1 / (1 - θ) ≤ ε) :
    yStarBernoulli μ (levelAdjustedTauLower τHat ε θ) (levelAdjustedTauUpper τHat ε θ) =
      ∫ ω, ω ∂μ := by
  rw [levelAdjustedTauLower_eq_uniformTauLower, levelAdjustedTauUpper_eq_uniformTauUpper]
  exact yStarBernoulli_uniformTauBall_eq_mean hsupp (max_le_levelAdjustedRadius hτ hθ0 hθ1 hε)

/-- Zero-radius collapse for `yStarBernoulli` on the uniform ball around `τHat ∈ [0, 1]`. -/
@[simp]
theorem yStarBernoulli_uniformTauBall_zero (μ : Measure ℝ) {τHat : ℝ}
    (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) :
    yStarBernoulli μ (uniformTauLower τHat 0) (uniformTauUpper τHat 0) = μ.quantile τHat := by
  rw [uniformTauLower_def, uniformTauUpper_def, sub_zero, add_zero, max_eq_left hτ.1,
    min_eq_left hτ.2, yStarBernoulli_self]

/-- Zero-radius collapse for `yStarBernoulli` on the level-adjusted ball around `τHat ∈ [0, 1]`. -/
@[simp]
theorem yStarBernoulli_levelAdjustedTauBall_zero (μ : Measure ℝ) {τHat : ℝ}
    (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    yStarBernoulli μ (levelAdjustedTauLower τHat 0 θ) (levelAdjustedTauUpper τHat 0 θ) =
      μ.quantile τHat := by
  rw [levelAdjustedTauLower_eq_uniformTauLower, levelAdjustedTauUpper_eq_uniformTauUpper,
    levelAdjustedRadius_zero_eps, yStarBernoulli_uniformTauBall_zero μ hτ]

end BernoulliRobust

end Papers.arxiv_2209_08639
