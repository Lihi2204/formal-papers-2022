module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Pinson, "Distributionally Robust
   Trading Strategies for Renewable Energy Producers", arXiv:2209.08639 (v1),
   https://arxiv.org/abs/2209.08639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.CDF

import TauCeti.Probability.Cdf

/-!
# Performance Evaluation Metrics and the `Beta(2, 6)` Benchmark

This module formalizes the evaluation metrics used in the simulation study and empirical case
study, together with the concrete `Beta(2, 6)` benchmark distribution:

1. **Performance metrics**:
   - `improvementRatio lBN lDR lO = (lBN - lDR) / (lBN - lO)` measuring the relative reduction in
     expected loss of a distributionally robust strategy over the direct Bernoulli newsvendor
     benchmark toward the oracle (Section 4, eq. (22));
   - `regret rOracle rStrategy = rOracle - rStrategy`, `cumRegretDiff rDirect rDR n`, and
     `advantageRatio rDirect rDR` measuring per-period regret, cumulative regret improvement, and
     frequency of outperformance over the direct strategy (Section 5.2).
2. **Concrete `Beta(α, β)` and `Beta(2, 6)` benchmark properties**:
   - unit-interval support `betaMeasure α β (Set.Icc 0 1)ᶜ = 0`;
   - exact mean `∫ ω, ω ∂(betaMeasure α β) = α / (α + β)`;
   - strict monotonicity of `cdf (betaMeasure α β)` on `[0, 1]`;
   - specialization to `Beta(2, 6)`, establishing probability measure status, support on `[0, 1]`,
     mean `1 / 4`, and strict monotonicity of its cumulative distribution function on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2209_08639.improvementRatio`,
  `Papers.arxiv_2209_08639.improvementRatio_mem_Icc`: relative expected loss improvement metric
  and `[0, 1]` bounds.
* `Papers.arxiv_2209_08639.regret`, `Papers.arxiv_2209_08639.cumRegretDiff`,
  `Papers.arxiv_2209_08639.cumRegretDiff_eq_sum_regret_sub`,
  `Papers.arxiv_2209_08639.advantageRatio`, `Papers.arxiv_2209_08639.advantageRatio_mem_Icc`:
  regret, cumulative regret difference, and advantage ratio with monotonicity and bounds.
* `Papers.arxiv_2209_08639.betaMeasure_support_Icc`,
  `Papers.arxiv_2209_08639.integral_id_betaMeasure`,
  `Papers.arxiv_2209_08639.strictMonoOn_cdf_betaMeasure`: general `Beta(α, β)` support,
  expectation, and strict CDF monotonicity on `[0, 1]`.
* `Papers.arxiv_2209_08639.isProbabilityMeasure_betaTwoSix`,
  `Papers.arxiv_2209_08639.betaTwoSix_support_Icc`,
  `Papers.arxiv_2209_08639.integral_id_betaTwoSix`,
  `Papers.arxiv_2209_08639.strictMonoOn_cdf_betaTwoSix`: concrete `Beta(2, 6)` benchmark
  certification (`𝔼[ω] = 1 / 4`).

## Source correspondence

* Section 4 (Simulation Study, eq. (22)) of `arXiv:2209.08639`
  (`main.tex`, lines 509–515):
  `Papers.arxiv_2209_08639.improvementRatio`,
  `Papers.arxiv_2209_08639.improvementRatio_mem_Icc`,
  `Papers.arxiv_2209_08639.integral_id_betaTwoSix`.
* Section 5.2 (Results and Discussion, Table II and Fig. 5) of `arXiv:2209.08639`
  (`main.tex`, lines 559–588): `Papers.arxiv_2209_08639.regret`,
  `Papers.arxiv_2209_08639.cumRegretDiff`,
  `Papers.arxiv_2209_08639.cumRegretDiff_eq_sum_regret_sub`,
  `Papers.arxiv_2209_08639.advantageRatio`, `Papers.arxiv_2209_08639.advantageRatio_mem_Icc`.
* Section 3.2 (Fig. 2) and Section 4 of `arXiv:2209.08639`
  (`main.tex`, lines 459, 480, 499):
  `Papers.arxiv_2209_08639.betaMeasure_support_Icc`,
  `Papers.arxiv_2209_08639.integral_id_betaMeasure`,
  `Papers.arxiv_2209_08639.strictMonoOn_cdf_betaMeasure`,
  `Papers.arxiv_2209_08639.isProbabilityMeasure_betaTwoSix`,
  `Papers.arxiv_2209_08639.betaTwoSix_support_Icc`,
  `Papers.arxiv_2209_08639.integral_id_betaTwoSix`,
  `Papers.arxiv_2209_08639.strictMonoOn_cdf_betaTwoSix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_08639

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Performance evaluation metrics -/

section Metrics

/-- Relative expected-loss improvement ratio `(lBN - lDR) / (lBN - lO)` measuring how closely a
distributionally robust loss `lDR` improves upon the direct Bernoulli newsvendor loss `lBN`
toward the oracle loss `lO`. -/
noncomputable def improvementRatio (lBN lDR lO : ℝ) : ℝ :=
  (lBN - lDR) / (lBN - lO)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.improvementRatio`. -/
theorem improvementRatio_def (lBN lDR lO : ℝ) :
    improvementRatio lBN lDR lO = (lBN - lDR) / (lBN - lO) :=
  (rfl)

/-- When the distributionally robust loss equals the direct benchmark loss, the improvement ratio
is `0`. -/
@[simp]
theorem improvementRatio_self_left (lBN lO : ℝ) :
    improvementRatio lBN lBN lO = 0 := by
  rw [improvementRatio_def, sub_self, zero_div]

/-- When the distributionally robust loss matches the oracle loss (`lO ≠ lBN`), the improvement
ratio equals `1`. -/
theorem improvementRatio_self_right {lBN lO : ℝ} (hne : lBN ≠ lO) :
    improvementRatio lBN lO lO = 1 := by
  rw [improvementRatio_def, div_self (sub_ne_zero.mpr hne)]

/-- Lower expected loss `lDR₂ ≤ lDR₁` yields a larger improvement ratio whenever `lO < lBN`. -/
theorem improvementRatio_anti_mid {lBN lDR₁ lDR₂ lO : ℝ} (hlt : lO < lBN) (hle : lDR₂ ≤ lDR₁) :
    improvementRatio lBN lDR₁ lO ≤ improvementRatio lBN lDR₂ lO := by
  rw [improvementRatio_def, improvementRatio_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hle lBN) (sub_pos.mpr hlt).le

/-- Whenever `lO < lBN` and `lDR ≤ lBN`, `improvementRatio lBN lDR lO ≥ 0`. -/
theorem improvementRatio_nonneg {lBN lDR lO : ℝ} (hlt : lO < lBN) (hle : lDR ≤ lBN) :
    0 ≤ improvementRatio lBN lDR lO := by
  rw [improvementRatio_def]
  exact div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hlt).le

/-- Whenever `lO < lBN` and `lO ≤ lDR`, `improvementRatio lBN lDR lO ≤ 1`. -/
theorem improvementRatio_le_one {lBN lDR lO : ℝ} (hlt : lO < lBN) (hle : lO ≤ lDR) :
    improvementRatio lBN lDR lO ≤ 1 := by
  rw [improvementRatio_def, div_le_one (sub_pos.mpr hlt)]
  exact sub_le_sub_left hle lBN

/-- Whenever `lO < lBN` and `lDR ∈ [lO, lBN]`, `improvementRatio lBN lDR lO ∈ [0, 1]`. -/
theorem improvementRatio_mem_Icc {lBN lDR lO : ℝ} (hlt : lO < lBN)
    (hlo : lO ≤ lDR) (hhi : lDR ≤ lBN) :
    improvementRatio lBN lDR lO ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨improvementRatio_nonneg hlt hhi, improvementRatio_le_one hlt hlo⟩

/-- Per-period regret `rOracle - rStrategy` relative to the oracle revenue `rOracle`. -/
def regret (rOracle rStrategy : ℝ) : ℝ :=
  rOracle - rStrategy

/-- Definitional unfolding of `Papers.arxiv_2209_08639.regret`. -/
theorem regret_def (rOracle rStrategy : ℝ) :
    regret rOracle rStrategy = rOracle - rStrategy :=
  (rfl)

/-- The oracle incurs zero regret against itself. -/
@[simp]
theorem regret_self (rOracle : ℝ) :
    regret rOracle rOracle = 0 :=
  sub_self rOracle

/-- Regret is nonnegative whenever the strategy revenue does not exceed the oracle revenue. -/
theorem regret_nonneg {rOracle rStrategy : ℝ} (h : rStrategy ≤ rOracle) :
    0 ≤ regret rOracle rStrategy :=
  sub_nonneg.mpr h

/-- Higher strategy revenue produces lower regret. -/
theorem regret_anti_right {rOracle r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    regret rOracle r₂ ≤ regret rOracle r₁ :=
  sub_le_sub_left h rOracle

/-- Cumulative difference in revenue (equivalently, cumulative reduction in regret) over the first
`n` evaluation periods between a distributionally robust strategy `rDR` and the direct strategy
`rDirect`. -/
def cumRegretDiff (rDirect rDR : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (rDR k - rDirect k)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.cumRegretDiff`. -/
theorem cumRegretDiff_def (rDirect rDR : ℕ → ℝ) (n : ℕ) :
    cumRegretDiff rDirect rDR n = ∑ k ∈ Finset.range n, (rDR k - rDirect k) :=
  (rfl)

/-- Over zero periods, the cumulative regret difference is `0`. -/
@[simp]
theorem cumRegretDiff_zero (rDirect rDR : ℕ → ℝ) :
    cumRegretDiff rDirect rDR 0 = 0 := by
  rw [cumRegretDiff_def, Finset.range_zero, Finset.sum_empty]

/-- Step recurrence for `Papers.arxiv_2209_08639.cumRegretDiff`. -/
@[simp]
theorem cumRegretDiff_succ (rDirect rDR : ℕ → ℝ) (n : ℕ) :
    cumRegretDiff rDirect rDR (n + 1) = cumRegretDiff rDirect rDR n + (rDR n - rDirect n) := by
  rw [cumRegretDiff_def, cumRegretDiff_def, Finset.sum_range_succ]

/-- Comparing a strategy against itself yields zero cumulative regret difference. -/
@[simp]
theorem cumRegretDiff_self (r : ℕ → ℝ) (n : ℕ) :
    cumRegretDiff r r n = 0 := by
  rw [cumRegretDiff_def]
  simp

/-- The cumulative revenue gain `cumRegretDiff rDirect rDR n` equals the cumulative regret reduction
`∑ k < n, (regret (rO k) (rDirect k) - regret (rO k) (rDR k))` for any oracle revenue sequence
`rO`. -/
theorem cumRegretDiff_eq_sum_regret_sub (rO rDirect rDR : ℕ → ℝ) (n : ℕ) :
    cumRegretDiff rDirect rDR n =
      ∑ k ∈ Finset.range n, (regret (rO k) (rDirect k) - regret (rO k) (rDR k)) := by
  rw [cumRegretDiff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [regret_def, regret_def]
  ring

/-- If `rDirect k ≤ rDR k` for all `k < n`, then `cumRegretDiff rDirect rDR n` is nonnegative. -/
theorem cumRegretDiff_nonneg {rDirect rDR : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, rDirect k ≤ rDR k) :
    0 ≤ cumRegretDiff rDirect rDR n := by
  rw [cumRegretDiff_def]
  exact Finset.sum_nonneg fun k hk ↦ sub_nonneg.mpr (h k (Finset.mem_range.mp hk))

/-- If `rDirect k ≤ rDR k` for all `k`, then `cumRegretDiff rDirect rDR` is monotone in the horizon
`n`. -/
theorem monotone_cumRegretDiff {rDirect rDR : ℕ → ℝ} (h : ∀ k, rDirect k ≤ rDR k) :
    Monotone (cumRegretDiff rDirect rDR) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [cumRegretDiff_succ]
  linarith [h n]

/-- Advantage ratio: the fraction of periods `i : Fin n` in which the distributionally robust
revenue `rDR i` is at least as large as the direct benchmark revenue `rDirect i`. -/
noncomputable def advantageRatio {n : ℕ} (rDirect rDR : Fin n → ℝ) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter fun i ↦ rDirect i ≤ rDR i).card : ℝ) / n

/-- Definitional unfolding of `Papers.arxiv_2209_08639.advantageRatio`. -/
theorem advantageRatio_def {n : ℕ} (rDirect rDR : Fin n → ℝ)
    [DecidablePred fun i ↦ rDirect i ≤ rDR i] :
    advantageRatio rDirect rDR =
      ((Finset.univ.filter fun i ↦ rDirect i ≤ rDR i).card : ℝ) / n := by
  classical
  simp only [advantageRatio]
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The advantage ratio is always nonnegative. -/
theorem advantageRatio_nonneg {n : ℕ} (rDirect rDR : Fin n → ℝ) :
    0 ≤ advantageRatio rDirect rDR := by
  classical
  rw [advantageRatio_def]
  positivity

/-- The advantage ratio never exceeds `1`. -/
theorem advantageRatio_le_one {n : ℕ} (rDirect rDR : Fin n → ℝ) :
    advantageRatio rDirect rDR ≤ 1 := by
  classical
  rw [advantageRatio_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast (Finset.card_filter_le Finset.univ fun i ↦ rDirect i ≤ rDR i).trans_eq
      (Finset.card_fin n)

/-- The advantage ratio always lies in `[0, 1]`. -/
theorem advantageRatio_mem_Icc {n : ℕ} (rDirect rDR : Fin n → ℝ) :
    advantageRatio rDirect rDR ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨advantageRatio_nonneg rDirect rDR, advantageRatio_le_one rDirect rDR⟩

/-- When `rDirect ≤ rDR` pointwise and `0 < n`, the advantage ratio equals `1`. -/
theorem advantageRatio_eq_one_of_le {n : ℕ} (hn : 0 < n) {rDirect rDR : Fin n → ℝ}
    (h : ∀ i, rDirect i ≤ rDR i) :
    advantageRatio rDirect rDR = 1 := by
  classical
  rw [advantageRatio_def]
  have hfilt : (Finset.univ.filter fun i ↦ rDirect i ≤ rDR i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ h i
  rw [hfilt, Finset.card_fin, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-- Comparing a strategy against itself on a nonempty horizon yields advantage ratio `1`. -/
theorem advantageRatio_self {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) :
    advantageRatio r r = 1 :=
  advantageRatio_eq_one_of_le hn fun _ ↦ le_rfl

/-- Pointwise dominance `rDR₁ ≤ rDR₂` implies monotonicity of `advantageRatio`. -/
theorem advantageRatio_mono_right {n : ℕ} {rDirect rDR₁ rDR₂ : Fin n → ℝ}
    (h : ∀ i, rDR₁ i ≤ rDR₂ i) :
    advantageRatio rDirect rDR₁ ≤ advantageRatio rDirect rDR₂ := by
  classical
  rw [advantageRatio_def, advantageRatio_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (h i)

end Metrics

/-! ### Concrete `Beta(α, β)` and `Beta(2, 6)` benchmark verification -/

section BetaBenchmark

/-- For all real parameters `α` and `β`, `ProbabilityTheory.betaMeasure α β` assigns zero
measure to `(Set.Icc 0 1)ᶜ`. -/
theorem betaMeasure_support_Icc (α β : ℝ) :
    ProbabilityTheory.betaMeasure α β (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ ?_
  have hnot : ¬ (0 ≤ x ∧ x ≤ 1) := hx
  rcases not_and_or.mp hnot with hlt | hgt
  · exact betaPDF_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge hlt))
  · exact betaPDF_eq_zero_of_one_le (le_of_lt (lt_of_not_ge hgt))

private lemma measurable_betaPDF (α β : ℝ) : Measurable (betaPDF α β) :=
  (measurable_betaPDFReal α β).ennreal_ofReal

/-- For positive shape parameters `α, β > 0`, the expectation of a `Beta(α, β)` random variable
equals `α / (α + β)`. -/
theorem integral_id_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ ω, ω ∂(ProbabilityTheory.betaMeasure α β) = α / (α + β) := by
  have hα1 : 0 < α + 1 := add_pos hα zero_lt_one
  have hβ_ratio : beta (α + 1) β / beta α β = α / (α + β) := by
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
    have hαβ_ne : α + β ≠ 0 := (add_pos hα hβ).ne'
    rw [beta, beta, Real.Gamma_add_one hα.ne', add_right_comm α 1 β,
      Real.Gamma_add_one hαβ_ne]
    field_simp
  have hlin : ∫⁻ ω, ENNReal.ofReal ω ∂(ProbabilityTheory.betaMeasure α β) =
      ENNReal.ofReal (α / (α + β)) := by
    rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_betaPDF α β) ENNReal.measurable_ofReal]
    have hcongr : ∀ ω : ℝ, betaPDF α β ω * ENNReal.ofReal ω =
        ENNReal.ofReal (α / (α + β)) * betaPDF (α + 1) β ω := by
      intro ω
      by_cases hω : 0 < ω ∧ ω < 1
      · rw [betaPDF_of_pos_lt_one hω.1 hω.2, betaPDF_of_pos_lt_one hω.1 hω.2,
          ← ENNReal.ofReal_mul (by
            have h := betaPDFReal_pos hω.1 hω.2 hα hβ
            simpa [betaPDFReal, hω.1, hω.2] using h.le),
          ← ENNReal.ofReal_mul (div_nonneg hα.le (add_pos hα hβ).le)]
        congr 1
        have hpow : ω ^ (α - 1) * ω = ω ^ ((α + 1) - 1) := by
          rw [add_sub_cancel_right]
          conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add_one hω.1.ne']
        rw [← hβ_ratio]
        have hb1 : beta (α + 1) β ≠ 0 := (beta_pos hα1 hβ).ne'
        have hb0 : beta α β ≠ 0 := (beta_pos hα hβ).ne'
        calc
          1 / beta α β * ω ^ (α - 1) * (1 - ω) ^ (β - 1) * ω
              = 1 / beta α β * (ω ^ (α - 1) * ω) * (1 - ω) ^ (β - 1) := by ring
          _ = 1 / beta α β * ω ^ ((α + 1) - 1) * (1 - ω) ^ (β - 1) := by rw [hpow]
          _ = beta (α + 1) β / beta α β *
                (1 / beta (α + 1) β * ω ^ ((α + 1) - 1) * (1 - ω) ^ (β - 1)) := by
            field_simp
      · have hzero1 : betaPDF α β ω = 0 := by
          rcases not_and_or.mp hω with hle | hge
          · exact betaPDF_eq_zero_of_nonpos (not_lt.mp hle)
          · exact betaPDF_eq_zero_of_one_le (not_lt.mp hge)
        have hzero2 : betaPDF (α + 1) β ω = 0 := by
          rcases not_and_or.mp hω with hle | hge
          · exact betaPDF_eq_zero_of_nonpos (not_lt.mp hle)
          · exact betaPDF_eq_zero_of_one_le (not_lt.mp hge)
        rw [hzero1, hzero2, zero_mul, mul_zero]
    change ∫⁻ ω, betaPDF α β ω * ENNReal.ofReal ω = ENNReal.ofReal (α / (α + β))
    rw [lintegral_congr hcongr, lintegral_const_mul _ (measurable_betaPDF (α + 1) β),
      lintegral_betaPDF_eq_one hα1 hβ, mul_one]
  have hae : 0 ≤ᵐ[ProbabilityTheory.betaMeasure α β] fun ω : ℝ ↦ ω := by
    have hsupp := ae_iff.mpr (betaMeasure_support_Icc α β)
    exact hsupp.mono fun _ hω ↦ hω.1
  rw [integral_eq_lintegral_of_nonneg_ae hae continuous_id.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (div_nonneg hα.le (add_pos hα hβ).le)]

/-- For positive shape parameters `α, β > 0`, the cumulative distribution function of
`ProbabilityTheory.betaMeasure α β` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_cdf_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure α β)) (Set.Icc 0 1) := by
  have : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    isProbabilityMeasureBeta hα hβ
  intro a ha b hb hab
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt]
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioc]
  have hsub : Set.Ioo a b ⊆ Set.Ioc a b := Set.Ioo_subset_Ioc_self
  refine lt_of_lt_of_le ?_ (lintegral_mono_set hsub)
  have hpos_ae : ∀ x ∈ Set.Ioo a b, 0 < betaPDF α β x := by
    intro x hx
    have hx0 : 0 < x := ha.1.trans_lt hx.1
    have hx1 : x < 1 := hx.2.trans_le hb.2
    rw [betaPDF, ENNReal.ofReal_pos]
    exact betaPDFReal_pos hx0 hx1 hα hβ
  have hvol : (volume : Measure ℝ) (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  rw [pos_iff_ne_zero]
  intro hzero
  have hae : ∀ᵐ x : ℝ, x ∈ Set.Ioo a b → betaPDF α β x = 0 :=
    (setLIntegral_eq_zero_iff' measurableSet_Ioo (measurable_betaPDF α β).aemeasurable).mp hzero
  have hsub_null : (volume : Measure ℝ) (Set.Ioo a b) = 0 := by
    refine measure_mono_null (t := {x | ¬ (x ∈ Set.Ioo a b → betaPDF α β x = 0)}) ?_
      (ae_iff.mp hae)
    intro x hx
    push Not
    exact ⟨hx, (hpos_ae x hx).ne'⟩
  exact hvol hsub_null

/-- `Beta(2, 6)` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_betaTwoSix :
    IsProbabilityMeasure (ProbabilityTheory.betaMeasure 2 6) :=
  isProbabilityMeasureBeta (by norm_num) (by norm_num)

/-- `Beta(2, 6)` is supported on `[0, 1]`. -/
theorem betaTwoSix_support_Icc :
    ProbabilityTheory.betaMeasure 2 6 (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
  betaMeasure_support_Icc 2 6

/-- The expected value of a `Beta(2, 6)` random variable equals `1 / 4` (`0.25`). -/
theorem integral_id_betaTwoSix :
    ∫ ω, ω ∂(ProbabilityTheory.betaMeasure 2 6) = 1 / 4 := by
  rw [integral_id_betaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- The cumulative distribution function of `Beta(2, 6)` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_cdf_betaTwoSix :
    StrictMonoOn (ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure 2 6)) (Set.Icc 0 1) :=
  strictMonoOn_cdf_betaMeasure (by norm_num) (by norm_num)

end BetaBenchmark

end Papers.arxiv_2209_08639
