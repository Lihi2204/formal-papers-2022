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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2209_08639.AmbiguitySets

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-!
# Electricity Market Revenue, Bernoulli Newsvendor Cost, and Optimal Quantile Offering

This module formalizes the electricity market settlement mechanics, opportunity-cost reduction,
price-taker Bernoulli newsvendor expectation, cumulative distribution function integral
representations, convexity, differentiability, and quantile optimality theorems for renewable
energy producers in two-price balancing markets:

1. **Two-price electricity market settlement and opportunity cost**:
   `effectiveBalancingPrice`, `producerRevenue`, `overagePenalty`, `underagePenalty`,
   `penaltyRatio`, `scaledOpportunityCost`, and `bernoulliLoss`, together with the market price
   inequalities, the exact algebraic derivation from negated producer revenue to penalty-weighted
   positive-part deviations (together with oracle revenue at `s_L = 0`), and the reduction of
   uncertain market penalties to a `[0, 1]`-valued Bernoulli random variable.
2. **Expected Bernoulli opportunity cost, price-taker reduction, and CDF representation**:
   `expectedBernoulliLoss`, integrability under finite first moment, linear dependence on the
   Bernoulli parameter `τ`, the price-taker expectation identity reducing joint expectation over
   independent generation `ω` and Bernoulli market regime `s ~ Ber(1, 0, τ)` to
   `expectedBernoulliLoss`, the density integral representation on `[0, 1]`, and the general
   Fubini / Cavalieri representation in terms of `ProbabilityTheory.cdf μ` for arbitrary Borel
   probability measures supported on `[0, 1]`.
3. **Convexity, subgradient/derivative characterization, and optimal quantile offering**:
   convexity of `expectedBernoulliLoss μ τ`, exact difference bounds between `cdf μ` and left
   limits `μ.real (Set.Iio ·)`, differentiability with derivative `cdf μ y - τ` at every atomless
   point `μ {y} = 0`, exact characterization of global minimizers on `ℝ`, optimality of the
   generalized inverse `μ.quantile τ` for all `τ ∈ (0, 1)` (both for `expectedBernoulliLoss` and
   for the two-variable price-taker objective), endpoint minimizers at `τ = 0` and `τ = 1` under
   `[0, 1]` support, and uniqueness under strict monotonicity of `cdf μ`.

## Main declarations

* `Papers.arxiv_2209_08639.effectiveBalancingPrice`, `Papers.arxiv_2209_08639.producerRevenue`:
  two-price balancing settlement price and renewable producer revenue.
* `Papers.arxiv_2209_08639.overagePenalty`, `Papers.arxiv_2209_08639.underagePenalty`,
  `Papers.arxiv_2209_08639.penaltyRatio`, `Papers.arxiv_2209_08639.scaledOpportunityCost`,
  `Papers.arxiv_2209_08639.bernoulliLoss`: market imbalance penalties, normalized penalty ratio,
  scaled opportunity cost, and Bernoulli newsvendor loss.
* `Papers.arxiv_2209_08639.neg_producerRevenue_eq`,
  `Papers.arxiv_2209_08639.neg_producerRevenue_eq_penalties`,
  `Papers.arxiv_2209_08639.scaledOpportunityCost_eq_bernoulliLoss`: algebraic revenue-to-loss
  derivation and Bernoulli reduction.
* `Papers.arxiv_2209_08639.expectedBernoulliLoss`,
  `Papers.arxiv_2209_08639.integral_bernoulliLoss_eq_expectedBernoulliLoss`: expected Bernoulli
  opportunity cost and price-taker reduction under `IndepFun` and `HasLaw`.
* `Papers.arxiv_2209_08639.expectedBernoulliLoss_eq_integral_density`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_eq_integral_cdf`,
  `Papers.arxiv_2209_08639.integral_id_eq_integral_one_sub_cdf`: density and CDF integral
  formulas on `[0, 1]`.
* `Papers.arxiv_2209_08639.convexOn_expectedBernoulliLoss`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_sub_ge`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_sub_le`,
  `Papers.arxiv_2209_08639.hasDerivAt_expectedBernoulliLoss`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_iff`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_quantile`,
  `Papers.arxiv_2209_08639.isMinOn_integral_bernoulliLoss_quantile`,
  `Papers.arxiv_2209_08639.eq_quantile_of_isMinOn_expectedBernoulliLoss`: convexity, subgradient
  sandwich, derivative `F(y) - τ`, minimizer characterization, quantile optimality, and uniqueness.

## Source correspondence

* Section 2.2, two-price market settlement, imbalance penalties, price-taker assumption, and
  equations (`eq:revenue`), (`eq:overage`), (`eq:underage`), (`eq:lossderiv1`)–(`eq:lossderiv5`),
  (`eq:scaledopcost`), (`eq:Bernnews`), and (`eq:scaledopcost2`) of `arXiv:2209.08639`
  (`main.tex`, lines 177–284):
  `Papers.arxiv_2209_08639.effectiveBalancingPrice`,
  `Papers.arxiv_2209_08639.producerRevenue`,
  `Papers.arxiv_2209_08639.effectiveBalancingPrice_le_of_pos`,
  `Papers.arxiv_2209_08639.le_effectiveBalancingPrice_of_neg`,
  `Papers.arxiv_2209_08639.overagePenalty`, `Papers.arxiv_2209_08639.underagePenalty`,
  `Papers.arxiv_2209_08639.neg_producerRevenue_eq`,
  `Papers.arxiv_2209_08639.neg_producerRevenue_eq_penalties`,
  `Papers.arxiv_2209_08639.producerRevenue_zero_systemLength`,
  `Papers.arxiv_2209_08639.penaltyRatio`, `Papers.arxiv_2209_08639.scaledOpportunityCost`,
  `Papers.arxiv_2209_08639.bernoulliLoss`,
  `Papers.arxiv_2209_08639.scaledOpportunityCost_eq_bernoulliLoss`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss`,
  `Papers.arxiv_2209_08639.integral_bernoulliLoss_eq_expectedBernoulliLoss`.
* Section 2.2 (`prop:Bnewsvendor`) and Appendix A (`app:proofnewsvendor`) of
  `arXiv:2209.08639` (`main.tex`, lines 287–296 and 608–648):
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_eq_integral_density`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_eq_integral_cdf`,
  `Papers.arxiv_2209_08639.convexOn_expectedBernoulliLoss`,
  `Papers.arxiv_2209_08639.hasDerivAt_expectedBernoulliLoss`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_iff`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_quantile`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_zero_of_nonpos`,
  `Papers.arxiv_2209_08639.isMinOn_expectedBernoulliLoss_one_of_one_le`,
  `Papers.arxiv_2209_08639.isMinOn_integral_bernoulliLoss_quantile`,
  `Papers.arxiv_2209_08639.eq_quantile_of_isMinOn_expectedBernoulliLoss`.
* Appendix C (`app:proofDRnewsvendor2`, linearity in `τ`) of `arXiv:2209.08639`
  (`main.tex`, lines 670–682):
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_add_sub`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_mono_tau`,
  `Papers.arxiv_2209_08639.expectedBernoulliLoss_anti_tau`.

## Formalization Notes

* In (`eq:overage`) and (`eq:underage`) (eqs. `(3a)–(3b)`, lines 210–211 of `main.tex`), the
  unmultiplied chained equalities `π_o = (π_s - \tilde{π}_b) = (π_s - π_b) 1_{s_L ≥ 0}` and
  `π_u = (\tilde{π}_b - π_s) = (π_b - π_s) 1_{s_L < 0}` hold on the penalized imbalance regime
  `(ω - y) * s_L > 0`, whereas for `s_L > 0, ω ≤ y` (and `s_L < 0, y ≤ ω`) one has
  `\tilde{π}_b = π_s` while `(π_s - π_b) 1_{s_L ≥ 0} = π_s - π_b` and
  `(π_b - π_s) 1_{s_L < 0} = π_b - π_s` (`overagePenalty_pos_ne_sub_effectiveBalancingPrice`,
  `underagePenalty_neg_ne_sub_effectiveBalancingPrice`,
  `exists_penalty_ne_sub_effectiveBalancingPrice`). As noted on line 194 of `main.tex`, `s_L = 0`
  is set aside (`neg_producerRevenue_eq_penalties` requires `sL ≠ 0`), and the positive-part
  identities `π_o (ω - y)_+ = (π_s - \tilde{π}_b)(ω - y)_+` and
  `π_u (y - ω)_+ = (\tilde{π}_b - π_s)(y - ω)_+` hold for all `s_L ≠ 0`.
-/

public section

namespace Papers.arxiv_2209_08639

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### Section 1: Two-price electricity market revenue and Bernoulli opportunity cost -/

section MarketDefinitions

/-- Effective balancing settlement price `\tilde{π}_b` in a two-price electricity market:
deviations contributing to the system imbalance `(ω - y) * sL > 0` are settled at the balancing
price `πb`, whereas deviations opposing the system imbalance `(ω - y) * sL ≤ 0` are settled at
the forward price `πs`. -/
noncomputable def effectiveBalancingPrice (πs πb y ω sL : ℝ) : ℝ :=
  if 0 < (ω - y) * sL then πb else πs

/-- Unfolding identity for `effectiveBalancingPrice`. -/
theorem effectiveBalancingPrice_def (πs πb y ω sL : ℝ) :
    effectiveBalancingPrice πs πb y ω sL = if 0 < (ω - y) * sL then πb else πs :=
  (rfl)

@[simp]
theorem effectiveBalancingPrice_of_pos {πs πb y ω sL : ℝ} (h : 0 < (ω - y) * sL) :
    effectiveBalancingPrice πs πb y ω sL = πb := by
  rw [effectiveBalancingPrice_def, ite_eq_left h]

@[simp]
theorem effectiveBalancingPrice_of_nonpos {πs πb y ω sL : ℝ} (h : (ω - y) * sL ≤ 0) :
    effectiveBalancingPrice πs πb y ω sL = πs := by
  rw [effectiveBalancingPrice_def, ite_eq_right (not_lt.mpr h)]

/-- When the system length is zero, the effective balancing price equals the forward price. -/
theorem effectiveBalancingPrice_zero_systemLength (πs πb y ω : ℝ) :
    effectiveBalancingPrice πs πb y ω 0 = πs := by
  simp

/-- When realized generation matches the offer, the effective balancing price equals the forward
price. -/
theorem effectiveBalancingPrice_self (πs πb y sL : ℝ) :
    effectiveBalancingPrice πs πb y y sL = πs := by
  simp

/-- Revenue `R(y, ω, π_s, π_b)` of a renewable energy producer offering `y` at forward price `πs`
and realizing generation `ω` under two-price balancing settlement with balancing price `πb` and
system length `sL`. -/
noncomputable def producerRevenue (y ω πs πb sL : ℝ) : ℝ :=
  πs * y + effectiveBalancingPrice πs πb y ω sL * (ω - y)

/-- Unfolding identity for `producerRevenue`. -/
theorem producerRevenue_def (y ω πs πb sL : ℝ) :
    producerRevenue y ω πs πb sL = πs * y + effectiveBalancingPrice πs πb y ω sL * (ω - y) :=
  (rfl)

@[simp]
theorem producerRevenue_self (y πs πb sL : ℝ) :
    producerRevenue y y πs πb sL = πs * y := by
  simp [producerRevenue_def]

/-- When no system balancing is needed (`sL = 0`), the producer receives the oracle forward
revenue `πs * ω` regardless of the forward contract `y`. -/
@[simp]
theorem producerRevenue_zero_systemLength (y ω πs πb : ℝ) :
    producerRevenue y ω πs πb 0 = πs * ω := by
  rw [producerRevenue_def, effectiveBalancingPrice_zero_systemLength]
  ring

/-- Overage unit penalty `π_o = (π_s - π_b) 1_{s_L ≥ 0}` in a two-price balancing market. -/
noncomputable def overagePenalty (πs πb sL : ℝ) : ℝ :=
  if 0 ≤ sL then πs - πb else 0

/-- Unfolding identity for `overagePenalty`. -/
theorem overagePenalty_def (πs πb sL : ℝ) :
    overagePenalty πs πb sL = if 0 ≤ sL then πs - πb else 0 :=
  (rfl)

@[simp]
theorem overagePenalty_of_nonneg {πs πb sL : ℝ} (h : 0 ≤ sL) :
    overagePenalty πs πb sL = πs - πb := by
  rw [overagePenalty_def, ite_eq_left h]

@[simp]
theorem overagePenalty_of_neg {πs πb sL : ℝ} (h : sL < 0) :
    overagePenalty πs πb sL = 0 := by
  rw [overagePenalty_def, ite_eq_right (not_le.mpr h)]

/-- Underage unit penalty `π_u = (π_b - π_s) 1_{s_L < 0}` in a two-price balancing market. -/
noncomputable def underagePenalty (πs πb sL : ℝ) : ℝ :=
  if sL < 0 then πb - πs else 0

/-- Unfolding identity for `underagePenalty`. -/
theorem underagePenalty_def (πs πb sL : ℝ) :
    underagePenalty πs πb sL = if sL < 0 then πb - πs else 0 :=
  (rfl)

@[simp]
theorem underagePenalty_of_neg {πs πb sL : ℝ} (h : sL < 0) :
    underagePenalty πs πb sL = πb - πs := by
  rw [underagePenalty_def, ite_eq_left h]

@[simp]
theorem underagePenalty_of_nonneg {πs πb sL : ℝ} (h : 0 ≤ sL) :
    underagePenalty πs πb sL = 0 := by
  rw [underagePenalty_def, ite_eq_right (not_lt.mpr h)]

/-- Normalized overage penalty ratio `s = π_o / (π_o + π_u)`. -/
noncomputable def penaltyRatio (πo πu : ℝ) : ℝ :=
  πo / (πo + πu)

/-- Unfolding identity for `penaltyRatio`. -/
theorem penaltyRatio_def (πo πu : ℝ) :
    penaltyRatio πo πu = πo / (πo + πu) :=
  (rfl)

@[simp]
theorem penaltyRatio_zero_left (πu : ℝ) :
    penaltyRatio 0 πu = 0 := by
  simp [penaltyRatio_def]

@[simp]
theorem penaltyRatio_zero_right {πo : ℝ} (hπo : πo ≠ 0) :
    penaltyRatio πo 0 = 1 := by
  rw [penaltyRatio_def, add_zero, div_self hπo]

/-- Scaled opportunity cost `L(y, ω, π_o, π_u)` obtained by dividing the imbalance cost by
`π_o + π_u`. -/
noncomputable def scaledOpportunityCost (y ω πo πu : ℝ) : ℝ :=
  (πo / (πo + πu)) * max (ω - y) 0 + (πu / (πo + πu)) * max (y - ω) 0

/-- Unfolding identity for `scaledOpportunityCost`. -/
theorem scaledOpportunityCost_def (y ω πo πu : ℝ) :
    scaledOpportunityCost y ω πo πu =
      (πo / (πo + πu)) * max (ω - y) 0 + (πu / (πo + πu)) * max (y - ω) 0 :=
  (rfl)

@[simp]
theorem scaledOpportunityCost_self (y πo πu : ℝ) :
    scaledOpportunityCost y y πo πu = 0 := by
  simp [scaledOpportunityCost_def]

/-- Bernoulli newsvendor opportunity cost `L(y, ω, s) = s (ω - y)_+ + (1 - s) (y - ω)_+`. -/
def bernoulliLoss (y ω s : ℝ) : ℝ :=
  s * max (ω - y) 0 + (1 - s) * max (y - ω) 0

/-- Unfolding identity for `bernoulliLoss`. -/
theorem bernoulliLoss_def (y ω s : ℝ) :
    bernoulliLoss y ω s = s * max (ω - y) 0 + (1 - s) * max (y - ω) 0 :=
  (rfl)

@[simp]
theorem bernoulliLoss_self (y s : ℝ) :
    bernoulliLoss y y s = 0 := by
  simp [bernoulliLoss_def]

@[simp]
theorem bernoulliLoss_zero_right (y ω : ℝ) :
    bernoulliLoss y ω 0 = max (y - ω) 0 := by
  simp [bernoulliLoss_def]

@[simp]
theorem bernoulliLoss_one_right (y ω : ℝ) :
    bernoulliLoss y ω 1 = max (ω - y) 0 := by
  simp [bernoulliLoss_def]

/-- On the overproduction region `y ≤ ω`, `bernoulliLoss y ω s = s * (ω - y)`. -/
theorem bernoulliLoss_of_le {y ω s : ℝ} (h : y ≤ ω) :
    bernoulliLoss y ω s = s * (ω - y) := by
  rw [bernoulliLoss_def, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  ring

/-- On the underproduction region `ω ≤ y`, `bernoulliLoss y ω s = (1 - s) * (y - ω)`. -/
theorem bernoulliLoss_of_ge {y ω s : ℝ} (h : ω ≤ y) :
    bernoulliLoss y ω s = (1 - s) * (y - ω) := by
  rw [bernoulliLoss_def, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  ring

/-! #### Market settlement inequalities -/

/-- When the system is long (`0 < sL`) and the balancing price does not exceed the forward price
(`πb ≤ πs`), the effective balancing settlement price never exceeds `πs`. -/
theorem effectiveBalancingPrice_le_of_pos {πs πb y ω sL : ℝ}
    (hsL : 0 < sL) (hπ : πb ≤ πs) :
    effectiveBalancingPrice πs πb y ω sL ≤ πs := by
  rcases lt_or_ge y ω with hyω | hωy
  · rw [effectiveBalancingPrice_of_pos (mul_pos (sub_pos.mpr hyω) hsL)]
    exact hπ
  · rw [effectiveBalancingPrice_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hωy)
      hsL.le)]

/-- Unconditional upper bound on `effectiveBalancingPrice` whenever `πb ≤ πs`. -/
theorem effectiveBalancingPrice_le {πs πb y ω sL : ℝ} (hπ : πb ≤ πs) :
    effectiveBalancingPrice πs πb y ω sL ≤ πs := by
  rw [effectiveBalancingPrice_def]
  split_ifs
  · exact hπ
  · exact le_rfl

/-- When the system is short (`sL < 0`) and the balancing price is at least the forward price
(`πs ≤ πb`), the effective balancing settlement price is at least `πs`. -/
theorem le_effectiveBalancingPrice_of_neg {πs πb y ω sL : ℝ}
    (hsL : sL < 0) (hπ : πs ≤ πb) :
    πs ≤ effectiveBalancingPrice πs πb y ω sL := by
  rcases lt_or_ge ω y with hωy | hyω
  · rw [effectiveBalancingPrice_of_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hωy) hsL)]
    exact hπ
  · rw [effectiveBalancingPrice_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyω)
      hsL.le)]

/-- Unconditional lower bound on `effectiveBalancingPrice` whenever `πs ≤ πb`. -/
theorem le_effectiveBalancingPrice {πs πb y ω sL : ℝ} (hπ : πs ≤ πb) :
    πs ≤ effectiveBalancingPrice πs πb y ω sL := by
  rw [effectiveBalancingPrice_def]
  split_ifs
  · exact hπ
  · exact le_rfl

/-- Under the market regime inequality `0 ≤ sL → πb ≤ πs`, the overage penalty is nonnegative. -/
theorem overagePenalty_nonneg {πs πb sL : ℝ} (h : 0 ≤ sL → πb ≤ πs) :
    0 ≤ overagePenalty πs πb sL := by
  rw [overagePenalty_def]
  split_ifs with hsL
  · exact sub_nonneg.mpr (h hsL)
  · exact le_rfl

/-- Under the market regime inequality `sL < 0 → πs ≤ πb`, the underage penalty is nonnegative. -/
theorem underagePenalty_nonneg {πs πb sL : ℝ} (h : sL < 0 → πs ≤ πb) :
    0 ≤ underagePenalty πs πb sL := by
  rw [underagePenalty_def]
  split_ifs with hsL
  · exact sub_nonneg.mpr (h hsL)
  · exact le_rfl

/-- At least one of `overagePenalty` and `underagePenalty` vanishes at every system length `sL`. -/
@[simp]
theorem overagePenalty_mul_underagePenalty (πs πb sL : ℝ) :
    overagePenalty πs πb sL * underagePenalty πs πb sL = 0 := by
  rw [overagePenalty_def, underagePenalty_def]
  rcases lt_or_ge sL 0 with hsL | hsL <;> simp [hsL]

/-! #### Algebraic derivation from negated revenue to opportunity cost -/

/-- Exact algebraic decomposition of negated producer revenue into the decision-independent
forward benchmark `-πs * ω` plus positive-part overage and underage deviations against
`effectiveBalancingPrice`. -/
theorem neg_producerRevenue_eq (y ω πs πb sL : ℝ) :
    -producerRevenue y ω πs πb sL =
      -πs * ω + (πs - effectiveBalancingPrice πs πb y ω sL) * max (ω - y) 0 +
        (effectiveBalancingPrice πs πb y ω sL - πs) * max (y - ω) 0 := by
  rw [producerRevenue_def]
  rcases le_total y ω with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Whenever the system imbalance is nonzero (`sL ≠ 0`), negated producer revenue equals
`-πs * ω` plus the overage- and underage-penalized positive-part deviations. -/
theorem neg_producerRevenue_eq_penalties {y ω πs πb sL : ℝ} (hsL : sL ≠ 0) :
    -producerRevenue y ω πs πb sL =
      -πs * ω + overagePenalty πs πb sL * max (ω - y) 0 +
        underagePenalty πs πb sL * max (y - ω) 0 := by
  rw [neg_producerRevenue_eq]
  rcases lt_trichotomy sL 0 with hneg | rfl | hpos
  · rw [overagePenalty_of_neg hneg, underagePenalty_of_neg hneg]
    rcases lt_or_ge ω y with hωy | hyω
    · have hprod : 0 < (ω - y) * sL := mul_pos_of_neg_of_neg (sub_neg.mpr hωy) hneg
      rw [effectiveBalancingPrice_of_pos hprod, max_eq_right (sub_nonpos.mpr hωy.le)]
      ring
    · have hprod : (ω - y) * sL ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyω) hneg.le
      rw [effectiveBalancingPrice_of_nonpos hprod, max_eq_right (sub_nonpos.mpr hyω)]
      ring
  · exact absurd rfl hsL
  · rw [overagePenalty_of_nonneg hpos.le, underagePenalty_of_nonneg hpos.le]
    rcases lt_or_ge y ω with hyω | hωy
    · have hprod : 0 < (ω - y) * sL := mul_pos (sub_pos.mpr hyω) hpos
      rw [effectiveBalancingPrice_of_pos hprod, max_eq_right (sub_nonpos.mpr hyω.le)]
      ring
    · have hprod : (ω - y) * sL ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hωy) hpos.le
      rw [effectiveBalancingPrice_of_nonpos hprod, max_eq_right (sub_nonpos.mpr hωy)]
      ring

/-- When the system is long (`0 < sL`), `πs ≠ πb`, and the producer under-produces (`ω ≤ y`),
the unmultiplied coefficient `overagePenalty πs πb sL = πs - πb` differs from
`πs - effectiveBalancingPrice πs πb y ω sL = 0`. -/
theorem overagePenalty_pos_ne_sub_effectiveBalancingPrice {πs πb y ω sL : ℝ}
    (hπ : πs ≠ πb) (hsL : 0 < sL) (hωy : ω ≤ y) :
    overagePenalty πs πb sL ≠ πs - effectiveBalancingPrice πs πb y ω sL := by
  have hprod : (ω - y) * sL ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hωy) hsL.le
  rw [overagePenalty_of_nonneg hsL.le, effectiveBalancingPrice_of_nonpos hprod, sub_self]
  exact sub_ne_zero.mpr hπ

/-- When the system is short (`sL < 0`), `πs ≠ πb`, and the producer over-produces (`y ≤ ω`),
the unmultiplied coefficient `underagePenalty πs πb sL = πb - πs` differs from
`effectiveBalancingPrice πs πb y ω sL - πs = 0`. -/
theorem underagePenalty_neg_ne_sub_effectiveBalancingPrice {πs πb y ω sL : ℝ}
    (hπ : πs ≠ πb) (hsL : sL < 0) (hyω : y ≤ ω) :
    underagePenalty πs πb sL ≠ effectiveBalancingPrice πs πb y ω sL - πs := by
  have hprod : (ω - y) * sL ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyω) hsL.le
  rw [underagePenalty_of_neg hsL, effectiveBalancingPrice_of_nonpos hprod, sub_self]
  exact sub_ne_zero.mpr hπ.symm

/-- Concrete market-regime counterexamples with nonzero system imbalance (`sL ∈ {1, -1}`),
`y, ω ∈ [0, 1]`, and realistic balancing spreads (`πb ≤ πs` for `0 < sL`, `πs ≤ πb` for `sL < 0`),
showing that the unmultiplied coefficient equalities fail whenever the producer's imbalance
opposes the system imbalance. -/
theorem exists_penalty_ne_sub_effectiveBalancingPrice :
    overagePenalty 10 9 1 ≠ 10 - effectiveBalancingPrice 10 9 (3 / 5) (2 / 5) 1 ∧
      underagePenalty 10 11 (-1) ≠ effectiveBalancingPrice 10 11 (2 / 5) (3 / 5) (-1) - 10 :=
  ⟨overagePenalty_pos_ne_sub_effectiveBalancingPrice (by norm_num) zero_lt_one (by norm_num),
    underagePenalty_neg_ne_sub_effectiveBalancingPrice (by norm_num) (by norm_num) (by norm_num)⟩

/-! #### Bernoulli reduction of the penalty ratio -/

/-- In the long-system regime (`πo ≠ 0`, `πu = 0`), the penalty ratio equals `1` and its
complement equals `0`. -/
theorem penaltyRatio_eq_one_of_underage_zero {πo πu : ℝ} (hπo : πo ≠ 0) (hπu : πu = 0) :
    penaltyRatio πo πu = 1 ∧ 1 - penaltyRatio πo πu = 0 := by
  subst hπu
  have hr : penaltyRatio πo 0 = 1 := by
    rw [penaltyRatio_def, add_zero, div_self hπo]
  exact ⟨hr, by rw [hr, sub_self]⟩

/-- In the short-system regime (`πo = 0`, `πu ≠ 0`), the penalty ratio equals `0` and its
complement `1 - penaltyRatio πo πu = πu / (πo + πu)` equals `1`. -/
theorem penaltyRatio_eq_zero_of_overage_zero {πo πu : ℝ} (hπo : πo = 0) (hπu : πu ≠ 0) :
    penaltyRatio πo πu = 0 ∧ 1 - penaltyRatio πo πu = 1 := by
  subst hπo
  have hcompl : πu / (0 + πu) = 1 := by
    rw [zero_add, div_self hπu]
  have hr : penaltyRatio 0 πu = 1 - πu / (0 + πu) := by
    rw [hcompl, sub_self, penaltyRatio_zero_left]
  exact ⟨by rw [hr, hcompl, sub_self], by rw [hr, hcompl, sub_self, sub_zero]⟩

/-- Whenever `πo + πu ≠ 0`, the scaled opportunity cost coincides with `bernoulliLoss` evaluated at
`s = penaltyRatio πo πu`. -/
theorem scaledOpportunityCost_eq_bernoulliLoss {y ω πo πu : ℝ} (hsum : πo + πu ≠ 0) :
    scaledOpportunityCost y ω πo πu = bernoulliLoss y ω (penaltyRatio πo πu) := by
  rw [scaledOpportunityCost_def, bernoulliLoss_def, penaltyRatio_def]
  have h1 : 1 - πo / (πo + πu) = πu / (πo + πu) := by
    rw [one_sub_div hsum]
    ring
  rw [h1]

/-! #### Algebraic properties of `bernoulliLoss` -/

/-- Decomposition of `bernoulliLoss` separating the convex hinge `max (y - ω) 0` from the term
`s * (ω - y)` linear in both `s` and `y`. -/
theorem bernoulliLoss_eq_max_add (y ω s : ℝ) :
    bernoulliLoss y ω s = max (y - ω) 0 + s * (ω - y) := by
  rw [bernoulliLoss_def]
  rcases le_total y ω with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

/-- For `s ∈ [0, 1]`, the Bernoulli opportunity cost is nonnegative everywhere. -/
theorem bernoulliLoss_nonneg {y ω s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernoulliLoss y ω s := by
  rw [bernoulliLoss_def]
  exact add_nonneg
    (mul_nonneg hs.1 (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr hs.2) (le_max_right _ _))

/-- Pointwise linearity in the Bernoulli parameter: shifting `τ` by `δ` shifts `bernoulliLoss` by
`δ * (ω - y)`. -/
theorem bernoulliLoss_add_sub (y ω τ δ : ℝ) :
    bernoulliLoss y ω (τ + δ) - bernoulliLoss y ω τ = δ * (ω - y) := by
  rw [bernoulliLoss_eq_max_add, bernoulliLoss_eq_max_add]
  ring

/-- Pointwise lower subgradient bound for `bernoulliLoss · ω τ` across `y₁ ≤ y₂`. -/
theorem le_bernoulliLoss_sub {y₁ y₂ ω τ : ℝ} (hy : y₁ ≤ y₂) :
    (y₂ - y₁) * ((if ω ≤ y₁ then (1 : ℝ) else 0) - τ) ≤
      bernoulliLoss y₂ ω τ - bernoulliLoss y₁ ω τ := by
  rw [bernoulliLoss_eq_max_add, bernoulliLoss_eq_max_add]
  split_ifs with hω
  · rw [max_eq_left (sub_nonneg.mpr hω), max_eq_left (sub_nonneg.mpr (hω.trans hy))]
    linarith
  · push Not at hω
    rw [max_eq_right (sub_nonpos.mpr hω.le)]
    have hnn : 0 ≤ max (y₂ - ω) 0 := le_max_right _ _
    linarith

/-- Pointwise upper subgradient bound for `bernoulliLoss · ω τ` across `y₁ ≤ y₂`. -/
theorem bernoulliLoss_sub_le {y₁ y₂ ω τ : ℝ} (hy : y₁ ≤ y₂) :
    bernoulliLoss y₂ ω τ - bernoulliLoss y₁ ω τ ≤
      (y₂ - y₁) * ((if ω < y₂ then (1 : ℝ) else 0) - τ) := by
  rw [bernoulliLoss_eq_max_add, bernoulliLoss_eq_max_add]
  split_ifs with hω
  · rw [max_eq_left (sub_nonneg.mpr hω.le)]
    have hle : y₁ - ω ≤ max (y₁ - ω) 0 := le_max_left _ _
    linarith
  · push Not at hω
    rw [max_eq_right (sub_nonpos.mpr hω), max_eq_right (sub_nonpos.mpr (hy.trans hω))]
    linarith

/-- For every fixed `(ω, τ)`, the offer map `y ↦ bernoulliLoss y ω τ` is convex on `ℝ`. -/
theorem convexOn_bernoulliLoss (ω τ : ℝ) :
    ConvexOn ℝ Set.univ (fun y ↦ bernoulliLoss y ω τ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, bernoulliLoss_eq_max_add]
  have hmax : max (a * y₁ + b * y₂ - ω) 0 ≤ a * max (y₁ - ω) 0 + b * max (y₂ - ω) 0 := by
    have hsplit : a * y₁ + b * y₂ - ω = a * (y₁ - ω) + b * (y₂ - ω) := by
      calc
        a * y₁ + b * y₂ - ω = a * y₁ + b * y₂ - (a + b) * ω := by rw [hab, one_mul]
        _ = a * (y₁ - ω) + b * (y₂ - ω) := by ring
    rw [hsplit]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hlin : τ * (ω - (a * y₁ + b * y₂)) = a * (τ * (ω - y₁)) + b * (τ * (ω - y₂)) := by
    calc
      τ * (ω - (a * y₁ + b * y₂)) = τ * ((a + b) * ω - (a * y₁ + b * y₂)) := by rw [hab, one_mul]
      _ = a * (τ * (ω - y₁)) + b * (τ * (ω - y₂)) := by ring
  linarith

end MarketDefinitions

/-! ### Section 2: Expected Bernoulli opportunity cost, price-taker reduction, and CDF formula -/

section ExpectedBernoulliLoss

/-- Expected Bernoulli opportunity cost `E_{ω ~ μ}[L(y, ω, τ)] = ∫ ω, bernoulliLoss y ω τ ∂μ`. -/
noncomputable def expectedBernoulliLoss (μ : Measure ℝ) (τ y : ℝ) : ℝ :=
  ∫ ω, bernoulliLoss y ω τ ∂μ

/-- Unfolding identity for `expectedBernoulliLoss`. -/
theorem expectedBernoulliLoss_def (μ : Measure ℝ) (τ y : ℝ) :
    expectedBernoulliLoss μ τ y = ∫ ω, bernoulliLoss y ω τ ∂μ :=
  (rfl)

@[simp]
theorem expectedBernoulliLoss_zero_measure (τ y : ℝ) :
    expectedBernoulliLoss (0 : Measure ℝ) τ y = 0 := by
  simp [expectedBernoulliLoss_def]

@[simp]
theorem expectedBernoulliLoss_dirac (a τ y : ℝ) :
    expectedBernoulliLoss (Measure.dirac a) τ y = bernoulliLoss y a τ := by
  simp [expectedBernoulliLoss_def]

@[simp]
theorem expectedBernoulliLoss_zero_tau (μ : Measure ℝ) (y : ℝ) :
    expectedBernoulliLoss μ 0 y = ∫ ω, max (y - ω) 0 ∂μ := by
  simp [expectedBernoulliLoss_def]

@[simp]
theorem expectedBernoulliLoss_one_tau (μ : Measure ℝ) (y : ℝ) :
    expectedBernoulliLoss μ 1 y = ∫ ω, max (ω - y) 0 ∂μ := by
  simp [expectedBernoulliLoss_def]

private lemma integrable_max_sub_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    Integrable (fun ω : ℝ ↦ max (y - ω) 0) μ :=
  ((integrable_const y).sub hint).sup (integrable_const 0)

private lemma integrable_max_sub_zero_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y : ℝ) :
    Integrable (fun ω : ℝ ↦ max (ω - y) 0) μ :=
  (hint.sub (integrable_const y)).sup (integrable_const 0)

/-- For any Borel probability measure `μ` on `ℝ` with finite first moment (`Integrable id μ`),
`ω ↦ bernoulliLoss y ω τ` is `μ`-integrable for all `y, τ : ℝ`. -/
theorem integrable_bernoulliLoss {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (y τ : ℝ) :
    Integrable (fun ω ↦ bernoulliLoss y ω τ) μ := by
  have hlin : Integrable (fun ω : ℝ ↦ τ * (ω - y)) μ :=
    (hint.sub (integrable_const y)).const_mul τ
  exact ((integrable_max_sub_zero hint y).add hlin).congr
    (Eventually.of_forall fun ω ↦ (bernoulliLoss_eq_max_add y ω τ).symm)

/-- Decomposition of `expectedBernoulliLoss` into expected shortfall `∫ max (y - ω) 0 ∂μ` plus
affine drift `τ * ((∫ ω ∂μ) - y)` for any probability measure `μ` with finite first moment
(`Integrable id μ`). -/
theorem expectedBernoulliLoss_eq_integral_max_add {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ y : ℝ) :
    expectedBernoulliLoss μ τ y = (∫ ω, max (y - ω) 0 ∂μ) + τ * ((∫ ω, ω ∂μ) - y) := by
  rw [expectedBernoulliLoss_def]
  have hint' : Integrable (fun ω : ℝ ↦ ω) μ := hint
  have hcongr : (∫ ω, bernoulliLoss y ω τ ∂μ) = ∫ ω, (max (y - ω) 0 + τ * (ω - y)) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ bernoulliLoss_eq_max_add y ω τ)
  have hlin : Integrable (fun ω : ℝ ↦ τ * (ω - y)) μ :=
    (hint'.sub (integrable_const y)).const_mul τ
  rw [hcongr, integral_add (integrable_max_sub_zero hint y) hlin, integral_const_mul,
    integral_sub hint' (integrable_const y), integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Linear-in-`τ` increment identity for any probability measure `μ` with finite first moment
(`Integrable id μ`):
`expectedBernoulliLoss μ (τ + δ) y - expectedBernoulliLoss μ τ y = δ * ((∫ ω, ω ∂μ) - y)`. -/
theorem expectedBernoulliLoss_add_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ δ y : ℝ) :
    expectedBernoulliLoss μ (τ + δ) y - expectedBernoulliLoss μ τ y =
      δ * ((∫ ω, ω ∂μ) - y) := by
  rw [expectedBernoulliLoss_eq_integral_max_add hint (τ + δ) y,
    expectedBernoulliLoss_eq_integral_max_add hint τ y]
  ring

/-- For a probability measure `μ` with finite first moment (`Integrable id μ`), when the offer
`y` does not exceed the mean `∫ ω, ω ∂μ`, `expectedBernoulliLoss μ τ y` is monotone nondecreasing
in `τ`. -/
theorem expectedBernoulliLoss_mono_tau {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ₁ τ₂ y : ℝ} (hτ : τ₁ ≤ τ₂) (hy : y ≤ ∫ ω, ω ∂μ) :
    expectedBernoulliLoss μ τ₁ y ≤ expectedBernoulliLoss μ τ₂ y := by
  have hdiff := expectedBernoulliLoss_add_sub hint τ₁ (τ₂ - τ₁) y
  rw [add_sub_cancel] at hdiff
  have hnn : 0 ≤ (τ₂ - τ₁) * ((∫ ω, ω ∂μ) - y) :=
    mul_nonneg (sub_nonneg.mpr hτ) (sub_nonneg.mpr hy)
  linarith

/-- For a probability measure `μ` with finite first moment (`Integrable id μ`), when the offer
`y` is at least the mean `∫ ω, ω ∂μ`, `expectedBernoulliLoss μ τ y` is antitone (nonincreasing)
in `τ`. -/
theorem expectedBernoulliLoss_anti_tau {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ₁ τ₂ y : ℝ} (hτ : τ₁ ≤ τ₂) (hy : ∫ ω, ω ∂μ ≤ y) :
    expectedBernoulliLoss μ τ₂ y ≤ expectedBernoulliLoss μ τ₁ y := by
  have hdiff := expectedBernoulliLoss_add_sub hint τ₁ (τ₂ - τ₁) y
  rw [add_sub_cancel] at hdiff
  have hnp : (τ₂ - τ₁) * ((∫ ω, ω ∂μ) - y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hτ) (sub_nonpos.mpr hy)
  linarith

/-- For a probability measure `μ` with finite first moment (`Integrable id μ`), strict monotonicity
in `τ` when `y < ∫ ω, ω ∂μ` and `τ₁ < τ₂`. -/
theorem expectedBernoulliLoss_strictMono_tau {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ₁ τ₂ y : ℝ} (hτ : τ₁ < τ₂) (hy : y < ∫ ω, ω ∂μ) :
    expectedBernoulliLoss μ τ₁ y < expectedBernoulliLoss μ τ₂ y := by
  have hdiff := expectedBernoulliLoss_add_sub hint τ₁ (τ₂ - τ₁) y
  rw [add_sub_cancel] at hdiff
  have hpos : 0 < (τ₂ - τ₁) * ((∫ ω, ω ∂μ) - y) :=
    mul_pos (sub_pos.mpr hτ) (sub_pos.mpr hy)
  linarith

/-- For a probability measure `μ` with finite first moment (`Integrable id μ`), strict antitonicity
in `τ` when `∫ ω, ω ∂μ < y` and `τ₁ < τ₂`. -/
theorem expectedBernoulliLoss_strictAnti_tau {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ₁ τ₂ y : ℝ} (hτ : τ₁ < τ₂) (hy : ∫ ω, ω ∂μ < y) :
    expectedBernoulliLoss μ τ₂ y < expectedBernoulliLoss μ τ₁ y := by
  have hdiff := expectedBernoulliLoss_add_sub hint τ₁ (τ₂ - τ₁) y
  rw [add_sub_cancel] at hdiff
  have hneg : (τ₂ - τ₁) * ((∫ ω, ω ∂μ) - y) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hτ) (sub_neg.mpr hy)
  linarith

/-- For a probability measure `μ` with finite first moment (`Integrable id μ`), at the mean offer
`y = ∫ ω, ω ∂μ`, `expectedBernoulliLoss μ τ y` is independent of `τ`. -/
theorem expectedBernoulliLoss_eq_of_eq_mean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ₁ τ₂ : ℝ) :
    expectedBernoulliLoss μ τ₁ (∫ ω, ω ∂μ) = expectedBernoulliLoss μ τ₂ (∫ ω, ω ∂μ) := by
  rw [expectedBernoulliLoss_eq_integral_max_add hint τ₁,
    expectedBernoulliLoss_eq_integral_max_add hint τ₂, sub_self, mul_zero, mul_zero]

/-- For `τ ∈ [0, 1]`, the expected Bernoulli opportunity cost is nonnegative everywhere. -/
theorem expectedBernoulliLoss_nonneg {μ : Measure ℝ} (y : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ expectedBernoulliLoss μ τ y := by
  rw [expectedBernoulliLoss_def]
  exact integral_nonneg fun ω ↦ bernoulliLoss_nonneg hτ

/-! #### Price-taker independence and distribution reduction -/

/-- **Price-taker expectation reduction**: if renewable generation `ω_rv` (with law `μ`) and
Bernoulli penalty regime `s_rv` (with law `Ber(1, 0, τ)`) are independent random variables on a
probability space `(Ω, P)` and `ω_rv` is integrable, then the joint expected opportunity cost
equals `expectedBernoulliLoss μ τ y`. -/
theorem integral_bernoulliLoss_eq_expectedBernoulliLoss
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω_rv s_rv : Ω → ℝ} {μ : Measure ℝ} {τ : I}
    (hindep : IndepFun ω_rv s_rv P)
    (hω : HasLaw ω_rv μ P)
    (hs : HasLaw s_rv (bernoulliMeasure (1 : ℝ) 0 τ) P)
    (hint : Integrable ω_rv P) (y : ℝ) :
    ∫ a, bernoulliLoss y (ω_rv a) (s_rv a) ∂P = expectedBernoulliLoss μ (τ : ℝ) y := by
  have : IsProbabilityMeasure μ := hω.isProbabilityMeasure_iff.mp inferInstance
  have hint_μ : Integrable id μ := by
    rw [← hω.map_eq]
    exact integrable_map_measure aestronglyMeasurable_id hω.aemeasurable |>.mpr hint
  have hs_int : Integrable s_rv P :=
    hs.integrable (integrable_bernoulliMeasure (1 : ℝ) 0 τ id)
  have hs_mean : ∫ a, s_rv a ∂P = (τ : ℝ) := by
    rw [hs.integral_eq, integral_bernoulliMeasure]
    simp
  have hω_sub_int : Integrable (fun a ↦ ω_rv a - y) P := hint.sub (integrable_const y)
  have hmax_int : Integrable (fun a ↦ max (y - ω_rv a) 0) P :=
    ((integrable_const y).sub hint).sup (integrable_const 0)
  have hindep' : (fun a ↦ s_rv a) ⟂ᵢ[P] (fun a ↦ ω_rv a - y) :=
    hindep.symm.comp measurable_id (measurable_id.sub measurable_const)
  have hmul_int : Integrable (fun a ↦ s_rv a * (ω_rv a - y)) P :=
    hindep'.integrable_mul hs_int hω_sub_int
  have hcongr : (∫ a, bernoulliLoss y (ω_rv a) (s_rv a) ∂P) =
      ∫ a, (max (y - ω_rv a) 0 + s_rv a * (ω_rv a - y)) ∂P :=
    integral_congr_ae (Eventually.of_forall fun a ↦ bernoulliLoss_eq_max_add y (ω_rv a) (s_rv a))
  rw [hcongr, integral_add hmax_int hmul_int,
    hindep'.integral_fun_mul_eq_mul_integral hs_int.aestronglyMeasurable
      hω_sub_int.aestronglyMeasurable,
    hs_mean]
  have hmax_eq : (∫ a, max (y - ω_rv a) 0 ∂P) = ∫ ω, max (y - ω) 0 ∂μ :=
    hω.integral_comp (f := fun ω : ℝ ↦ max (y - ω) 0) (by fun_prop)
  have hω_mean : P[fun a ↦ ω_rv a - y] = (∫ ω, ω ∂μ) - y := by
    change (∫ a, (ω_rv a - y) ∂P) = (∫ ω, ω ∂μ) - y
    rw [integral_sub hint (integrable_const y), hω.integral_eq, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hmax_eq, hω_mean, expectedBernoulliLoss_eq_integral_max_add hint_μ]

/-! #### Density and Fubini CDF-integral representations on `[0, 1]` -/

/-- **Density integral representation**: when `μ = volume.withDensity (fun x ↦ ofReal (f x))` is
a Borel probability measure supported on `[0, 1]` with nonnegative measurable density `f`, the
expected Bernoulli loss at any `y ∈ [0, 1]` decomposes into the classical newsvendor interval
integrals over `0..y` and `y..1`. -/
theorem expectedBernoulliLoss_eq_integral_density
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hfm : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    (τ : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    expectedBernoulliLoss μ τ y =
      (1 - τ) * (∫ ω in (0 : ℝ)..y, (y - ω) * f ω) +
        τ * (∫ ω in y..1, (ω - y) * f ω) := by
  have hint_id : Integrable id μ := integrable_id_of_support_Icc hsupp
  have hrest : μ.restrict (Set.Icc (0 : ℝ) 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_of_support_Icc hsupp)
  have hsplit_Icc : Set.Icc (0 : ℝ) 1 = Set.Ioc 0 1 ∪ {(0 : ℝ)} := by
    ext x
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases hx0.lt_or_eq with hlt | rfl
      · exact Or.inl ⟨hlt, hx1⟩
      · exact Or.inr rfl
    · rintro (⟨hx0, hx1⟩ | rfl)
      · exact ⟨hx0.le, hx1⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hμ_zero : μ {(0 : ℝ)} = 0 := by
    rw [hμ, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hrest_Ioc : μ.restrict (Set.Ioc (0 : ℝ) 1) = μ := by
    ext s hs
    rw [Measure.restrict_apply hs]
    have h1 : μ s = (μ.restrict (Set.Icc (0 : ℝ) 1)) s := by rw [hrest]
    rw [h1, Measure.restrict_apply hs, hsplit_Icc, Set.inter_union_distrib_left]
    have hnull : μ (s ∩ {(0 : ℝ)}) = 0 := measure_mono_null Set.inter_subset_right hμ_zero
    have hdisj : Disjoint (s ∩ Set.Ioc (0 : ℝ) 1) (s ∩ {(0 : ℝ)}) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right
        (Set.disjoint_singleton_right.mpr fun h ↦ h.1.ne rfl)
    rw [measure_union hdisj (hs.inter (measurableSet_singleton 0)), hnull, add_zero]
  have hunion : Set.Ioc (0 : ℝ) y ∪ Set.Ioc y 1 = Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_union_Ioc_eq_Ioc hy.1 hy.2
  have hpart1 : ∫ ω, max (y - ω) 0 ∂μ = ∫ ω in (0 : ℝ)..y, (y - ω) * f ω := by
    have hmax_int : Integrable (fun ω ↦ max (y - ω) 0) μ := integrable_max_sub_zero hint_id y
    calc
      ∫ ω, max (y - ω) 0 ∂μ = ∫ ω in Set.Ioc 0 1, max (y - ω) 0 ∂μ := by rw [hrest_Ioc]
      _ = (∫ ω in Set.Ioc 0 y, max (y - ω) 0 ∂μ) + ∫ ω in Set.Ioc y 1, max (y - ω) 0 ∂μ := by
        rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          hmax_int.integrableOn hmax_int.integrableOn]
      _ = ∫ ω in Set.Ioc 0 y, (y - ω) ∂μ := by
        have hzero : ∫ ω in Set.Ioc y 1, max (y - ω) 0 ∂μ = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ max_eq_right (sub_nonpos.mpr hω.1.le)
        rw [hzero, add_zero]
        exact setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦
          max_eq_left (sub_nonneg.mpr hω.2)
      _ = ∫ ω in (0 : ℝ)..y, (y - ω) * f ω := by
        rw [hμ, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
          (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun ω ↦ y - ω) measurableSet_Ioc,
          intervalIntegral.integral_of_le hy.1]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hnn] with ω hω
        rw [ENNReal.toReal_ofReal hω, smul_eq_mul, mul_comm]
  have hpart2 : ∫ ω, max (ω - y) 0 ∂μ = ∫ ω in y..1, (ω - y) * f ω := by
    have hmax_int : Integrable (fun ω ↦ max (ω - y) 0) μ := integrable_max_sub_zero_left hint_id y
    calc
      ∫ ω, max (ω - y) 0 ∂μ = ∫ ω in Set.Ioc 0 1, max (ω - y) 0 ∂μ := by rw [hrest_Ioc]
      _ = (∫ ω in Set.Ioc 0 y, max (ω - y) 0 ∂μ) + ∫ ω in Set.Ioc y 1, max (ω - y) 0 ∂μ := by
        rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          hmax_int.integrableOn hmax_int.integrableOn]
      _ = ∫ ω in Set.Ioc y 1, (ω - y) ∂μ := by
        have hzero : ∫ ω in Set.Ioc 0 y, max (ω - y) 0 ∂μ = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ max_eq_right (sub_nonpos.mpr hω.2)
        rw [hzero, zero_add]
        exact setIntegral_congr_fun measurableSet_Ioc fun ω hω ↦
          max_eq_left (sub_nonneg.mpr hω.1.le)
      _ = ∫ ω in y..1, (ω - y) * f ω := by
        rw [hμ, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
          (hfm.ennreal_ofReal.mono_measure Measure.restrict_le_self)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun ω ↦ ω - y) measurableSet_Ioc,
          intervalIntegral.integral_of_le hy.2]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hnn] with ω hω
        rw [ENNReal.toReal_ofReal hω, smul_eq_mul, mul_comm]
  rw [expectedBernoulliLoss_def]
  have h1 : Integrable (fun ω ↦ τ * max (ω - y) 0) μ :=
    (integrable_max_sub_zero_left hint_id y).const_mul τ
  have h2 : Integrable (fun ω ↦ (1 - τ) * max (y - ω) 0) μ :=
    (integrable_max_sub_zero hint_id y).const_mul (1 - τ)
  have hexpand : (∫ ω, bernoulliLoss y ω τ ∂μ) =
      ∫ ω, (τ * max (ω - y) 0 + (1 - τ) * max (y - ω) 0) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ bernoulliLoss_def y ω τ)
  rw [hexpand, integral_add h1 h2, integral_const_mul, integral_const_mul, hpart1, hpart2]
  ring

private lemma integral_max_sub_eq_integral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {y : ℝ} (hy : 0 ≤ y) :
    ∫ ω, max (y - ω) 0 ∂μ = ∫ x in (0 : ℝ)..y, ProbabilityTheory.cdf μ x := by
  have hint_id : Integrable id μ := integrable_id_of_support_Icc hsupp
  have hmax_int : Integrable (fun ω ↦ max (y - ω) 0) μ := integrable_max_sub_zero hint_id y
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ max (y - ω) 0 := Eventually.of_forall fun _ ↦ le_max_right _ _
  have hbdd : (fun ω ↦ max (y - ω) 0) ≤ᵐ[μ] fun _ ↦ y := by
    filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with ω hω
    exact max_le (by linarith [hω.1]) hy
  rw [hmax_int.integral_eq_integral_Ioc_meas_le hnn hbdd]
  have hset : ∀ t ∈ Set.Ioc (0 : ℝ) y,
      μ.real {ω : ℝ | t ≤ max (y - ω) 0} = ProbabilityTheory.cdf μ (y - t) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have heq : {ω : ℝ | t ≤ max (y - ω) 0} = Set.Iic (y - t) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, le_max_iff]
      constructor
      · rintro (h | h0)
        · linarith
        · exact absurd ht0 (not_lt.mpr h0)
      · intro h
        exact Or.inl (by linarith)
    rw [heq, cdf_eq_real]
  calc
    ∫ t in Set.Ioc 0 y, μ.real {ω : ℝ | t ≤ max (y - ω) 0}
      = ∫ t in Set.Ioc 0 y, ProbabilityTheory.cdf μ (y - t) :=
        setIntegral_congr_fun measurableSet_Ioc hset
    _ = ∫ t in (0 : ℝ)..y, ProbabilityTheory.cdf μ (y - t) :=
        (intervalIntegral.integral_of_le hy).symm
    _ = ∫ x in y - y..y - 0, ProbabilityTheory.cdf μ x := by
        rw [intervalIntegral.integral_comp_sub_left (fun x ↦ ProbabilityTheory.cdf μ x) y]
    _ = ∫ x in (0 : ℝ)..y, ProbabilityTheory.cdf μ x := by
        rw [sub_self, sub_zero]

private lemma integral_max_sub_left_eq_integral_one_sub_cdf
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {y : ℝ} (hy : y ≤ 1) :
    ∫ ω, max (ω - y) 0 ∂μ = ∫ x in y..1, (1 - ProbabilityTheory.cdf μ x) := by
  have hint_id : Integrable id μ := integrable_id_of_support_Icc hsupp
  have hmax_int : Integrable (fun ω ↦ max (ω - y) 0) μ := integrable_max_sub_zero_left hint_id y
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ max (ω - y) 0 := Eventually.of_forall fun _ ↦ le_max_right _ _
  have hbdd : (fun ω ↦ max (ω - y) 0) ≤ᵐ[μ] fun _ ↦ 1 - y := by
    filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with ω hω
    exact max_le (by linarith [hω.2]) (sub_nonneg.mpr hy)
  rw [hmax_int.integral_eq_integral_meas_lt hnn]
  have hsdiff : ∫ t in Set.Ioi (0 : ℝ), μ.real {ω : ℝ | t < max (ω - y) 0} =
      ∫ t in Set.Ioc 0 (1 - y), μ.real {ω : ℝ | t < max (ω - y) 0} := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      nullMeasurableSet_Ioi Set.Ioc_subset_Ioi_self ?_
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht1 : 1 - y < t := by
      simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht
      exact ht.2 ht.1
    have hnull : μ {ω : ℝ | 1 - y < max (ω - y) 0} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hbdd] with ω hω using not_lt.mpr hω
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    exact Or.inl (measure_mono_null (fun ω hω ↦ ht1.trans hω) hnull)
  rw [hsdiff]
  have hset : ∀ t ∈ Set.Ioc (0 : ℝ) (1 - y),
      μ.real {ω : ℝ | t < max (ω - y) 0} = 1 - ProbabilityTheory.cdf μ (t + y) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have heq : {ω : ℝ | t < max (ω - y) 0} = Set.Ioi (t + y) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, lt_max_iff]
      constructor
      · rintro (h | h0)
        · linarith
        · exact absurd ht0 (not_lt.mpr h0.le)
      · intro h
        exact Or.inl (by linarith)
    rw [heq, Measure.measureReal_Ioi_eq_one_sub_cdf]
  calc
    ∫ t in Set.Ioc 0 (1 - y), μ.real {ω : ℝ | t < max (ω - y) 0}
      = ∫ t in Set.Ioc 0 (1 - y), (1 - ProbabilityTheory.cdf μ (t + y)) :=
        setIntegral_congr_fun measurableSet_Ioc hset
    _ = ∫ t in (0 : ℝ)..(1 - y), (1 - ProbabilityTheory.cdf μ (t + y)) :=
        (intervalIntegral.integral_of_le (sub_nonneg.mpr hy)).symm
    _ = ∫ x in 0 + y..(1 - y) + y, (1 - ProbabilityTheory.cdf μ x) := by
        rw [intervalIntegral.integral_comp_add_right
          (fun x ↦ 1 - ProbabilityTheory.cdf μ x) y]
    _ = ∫ x in y..1, (1 - ProbabilityTheory.cdf μ x) := by
        rw [zero_add, sub_add_cancel]

/-- **Mean identity via survival CDF**: for any Borel probability measure `μ` supported on
`[0, 1]`, the expected value `∫ ω, ω ∂μ` equals `∫ x in 0..1, (1 - cdf μ x)`. -/
theorem integral_id_eq_integral_one_sub_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∫ ω, ω ∂μ = ∫ x in (0 : ℝ)..1, (1 - ProbabilityTheory.cdf μ x) := by
  have hcongr : ∫ ω, ω ∂μ = ∫ ω, max (ω - 0) 0 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with ω hω
    rw [sub_zero, max_eq_left hω.1]
  rw [hcongr, integral_max_sub_left_eq_integral_one_sub_cdf hsupp zero_le_one]

/-- **Fubini / Cavalieri CDF-integral representation**: for any Borel probability measure `μ` on
`ℝ` supported on `[0, 1]`, any offer `y ∈ [0, 1]`, and any `τ : ℝ`,
`expectedBernoulliLoss μ τ y = (1 - τ) * ∫_0^y F(x) dx + τ * ∫_y^1 (1 - F(x)) dx`. -/
theorem expectedBernoulliLoss_eq_integral_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) (τ : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    expectedBernoulliLoss μ τ y =
      (1 - τ) * (∫ x in (0 : ℝ)..y, ProbabilityTheory.cdf μ x) +
        τ * (∫ x in y..1, (1 - ProbabilityTheory.cdf μ x)) := by
  have hint_id : Integrable id μ := integrable_id_of_support_Icc hsupp
  rw [expectedBernoulliLoss_def]
  have h1 : Integrable (fun ω ↦ τ * max (ω - y) 0) μ :=
    (integrable_max_sub_zero_left hint_id y).const_mul τ
  have h2 : Integrable (fun ω ↦ (1 - τ) * max (y - ω) 0) μ :=
    (integrable_max_sub_zero hint_id y).const_mul (1 - τ)
  have hexpand : (∫ ω, bernoulliLoss y ω τ ∂μ) =
      ∫ ω, (τ * max (ω - y) 0 + (1 - τ) * max (y - ω) 0) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ bernoulliLoss_def y ω τ)
  rw [hexpand, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_max_sub_eq_integral_cdf hsupp hy.1,
    integral_max_sub_left_eq_integral_one_sub_cdf hsupp hy.2]
  ring

end ExpectedBernoulliLoss

/-! ### Section 3: Convexity, differentiability, and Bernoulli newsvendor optimality -/

section NewsvendorOptimality

/-- For any Borel probability measure `μ` on `ℝ` with finite first moment and any `τ : ℝ`,
the expected Bernoulli opportunity cost `expectedBernoulliLoss μ τ` is convex on `ℝ`. -/
theorem convexOn_expectedBernoulliLoss {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ : ℝ) :
    ConvexOn ℝ Set.univ (expectedBernoulliLoss μ τ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [expectedBernoulliLoss_def, smul_eq_mul]
  have hi1 : Integrable (fun ω ↦ bernoulliLoss y₁ ω τ) μ := integrable_bernoulliLoss hint y₁ τ
  have hi2 : Integrable (fun ω ↦ bernoulliLoss y₂ ω τ) μ := integrable_bernoulliLoss hint y₂ τ
  have hia : Integrable (fun ω ↦ a * bernoulliLoss y₁ ω τ) μ := hi1.const_mul a
  have hib : Integrable (fun ω ↦ b * bernoulliLoss y₂ ω τ) μ := hi2.const_mul b
  rw [← integral_const_mul a, ← integral_const_mul b, ← integral_add hia hib]
  refine integral_mono_ae (integrable_bernoulliLoss hint (a * y₁ + b * y₂) τ) (hia.add hib) ?_
  exact Eventually.of_forall fun ω ↦
    (convexOn_bernoulliLoss ω τ).2 trivial trivial ha hb hab

/-- Lower subgradient inequality for any probability measure `μ` with finite first moment
(`Integrable id μ`) across `y₁ ≤ y₂`:
`(y₂ - y₁) * (cdf μ y₁ - τ) ≤ expectedBernoulliLoss μ τ y₂ - expectedBernoulliLoss μ τ y₁`. -/
theorem expectedBernoulliLoss_sub_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ : ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    (y₂ - y₁) * (ProbabilityTheory.cdf μ y₁ - τ) ≤
      expectedBernoulliLoss μ τ y₂ - expectedBernoulliLoss μ τ y₁ := by
  rw [expectedBernoulliLoss_def, expectedBernoulliLoss_def,
    ← integral_sub (integrable_bernoulliLoss hint y₂ τ) (integrable_bernoulliLoss hint y₁ τ)]
  have h_ind : Integrable (Set.indicator (Set.Iic y₁) (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h_lb : Integrable (fun ω ↦ (y₂ - y₁) * ((if ω ≤ y₁ then (1 : ℝ) else 0) - τ)) μ := by
    refine ((h_ind.sub (integrable_const τ)).const_mul (y₂ - y₁)).congr ?_
    exact Eventually.of_forall fun ω ↦ by simp [Set.indicator_apply]
  have hmono := integral_mono_ae h_lb
    ((integrable_bernoulliLoss hint y₂ τ).sub (integrable_bernoulliLoss hint y₁ τ))
    (Eventually.of_forall fun ω ↦ le_bernoulliLoss_sub hy)
  refine le_trans ?_ hmono
  rw [integral_const_mul]
  have heq : (∫ ω, ((if ω ≤ y₁ then (1 : ℝ) else 0) - τ) ∂μ) =
      ∫ ω, (Set.indicator (Set.Iic y₁) (1 : ℝ → ℝ) ω - τ) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Set.indicator_apply]
  rw [heq, integral_sub h_ind (integrable_const τ), integral_indicator_one measurableSet_Iic,
    ← cdf_eq_real, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Upper subgradient inequality for any probability measure `μ` with finite first moment
(`Integrable id μ`) across `y₁ ≤ y₂`:
`expectedBernoulliLoss μ τ y₂ - expectedBernoulliLoss μ τ y₁ ≤
  (y₂ - y₁) * (μ.real (Set.Iio y₂) - τ)`. -/
theorem expectedBernoulliLoss_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ : ℝ) {y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) :
    expectedBernoulliLoss μ τ y₂ - expectedBernoulliLoss μ τ y₁ ≤
      (y₂ - y₁) * (μ.real (Set.Iio y₂) - τ) := by
  rw [expectedBernoulliLoss_def, expectedBernoulliLoss_def,
    ← integral_sub (integrable_bernoulliLoss hint y₂ τ) (integrable_bernoulliLoss hint y₁ τ)]
  have h_ind : Integrable (Set.indicator (Set.Iio y₂) (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have h_ub : Integrable (fun ω ↦ (y₂ - y₁) * ((if ω < y₂ then (1 : ℝ) else 0) - τ)) μ := by
    refine ((h_ind.sub (integrable_const τ)).const_mul (y₂ - y₁)).congr ?_
    exact Eventually.of_forall fun ω ↦ by simp [Set.indicator_apply]
  have hmono := integral_mono_ae
    ((integrable_bernoulliLoss hint y₂ τ).sub (integrable_bernoulliLoss hint y₁ τ)) h_ub
    (Eventually.of_forall fun ω ↦ bernoulliLoss_sub_le hy)
  refine hmono.trans ?_
  rw [integral_const_mul]
  have heq : (∫ ω, ((if ω < y₂ then (1 : ℝ) else 0) - τ) ∂μ) =
      ∫ ω, (Set.indicator (Set.Iio y₂) (1 : ℝ → ℝ) ω - τ) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Set.indicator_apply]
  rw [heq, integral_sub h_ind (integrable_const τ), integral_indicator_one measurableSet_Iio,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Differentiability of expected Bernoulli opportunity cost**: for any Borel probability measure
`μ` with finite first moment (`Integrable id μ`), at every point `y` with no point mass
(`μ {y} = 0`), `expectedBernoulliLoss μ τ` has derivative `cdf μ y - τ`, matching
`(1 - τ) F(y) - τ (1 - F(y)) = F(y) - τ`. -/
theorem hasDerivAt_expectedBernoulliLoss {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ : ℝ) {y : ℝ} (hy : μ {y} = 0) :
    HasDerivAt (expectedBernoulliLoss μ τ) (ProbabilityTheory.cdf μ y - τ) y := by
  have hcont : ContinuousAt (ProbabilityTheory.cdf μ) y :=
    (Measure.continuousAt_cdf_iff μ y).mpr hy
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  have hIio_eq : μ.real (Set.Iio y) = ProbabilityTheory.cdf μ y := by
    rw [cdf_eq_real, measureReal_congr (Iio_ae_eq_Iic' hy)]
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hcont.tendsto.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hlt : z < y := hz
      have hpos : 0 < y - z := sub_pos.mpr hlt
      have hge := expectedBernoulliLoss_sub_ge hint τ hlt.le
      rw [slope_def_field]
      have hslope : (expectedBernoulliLoss μ τ z - expectedBernoulliLoss μ τ y) / (z - y) =
          (expectedBernoulliLoss μ τ y - expectedBernoulliLoss μ τ z) / (y - z) := by
        have hne : z - y ≠ 0 := sub_ne_zero.mpr hlt.ne
        field_simp [hne, hpos.ne']
        ring
      rw [hslope, le_div_iff₀ hpos]
      linarith
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hlt : z < y := hz
      have hpos : 0 < y - z := sub_pos.mpr hlt
      have hle := expectedBernoulliLoss_sub_le hint τ hlt.le
      rw [hIio_eq] at hle
      rw [slope_def_field]
      have hslope : (expectedBernoulliLoss μ τ z - expectedBernoulliLoss μ τ y) / (z - y) =
          (expectedBernoulliLoss μ τ y - expectedBernoulliLoss μ τ z) / (y - z) := by
        have hne : z - y ≠ 0 := sub_ne_zero.mpr hlt.ne
        field_simp [hne, hpos.ne']
        ring
      rw [hslope, div_le_iff₀ hpos]
      linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      ((hcont.tendsto.sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hlt : y < z := hz
      have hpos : 0 < z - y := sub_pos.mpr hlt
      have hge := expectedBernoulliLoss_sub_ge hint τ hlt.le
      rw [slope_def_field, le_div_iff₀ hpos]
      linarith
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hlt : y < z := hz
      have hpos : 0 < z - y := sub_pos.mpr hlt
      have hle := expectedBernoulliLoss_sub_le hint τ hlt.le
      have hIio_le : μ.real (Set.Iio z) ≤ ProbabilityTheory.cdf μ z := by
        rw [cdf_eq_real]
        exact measureReal_mono Set.Iio_subset_Iic_self
      rw [slope_def_field, div_le_iff₀ hpos]
      nlinarith

/-- For an atomless Borel probability measure `[NullSingletonClass μ]` with finite first moment,
`expectedBernoulliLoss μ τ` has derivative `cdf μ y - τ` everywhere on `ℝ`. -/
theorem hasDerivAt_expectedBernoulliLoss_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (τ y : ℝ) :
    HasDerivAt (expectedBernoulliLoss μ τ) (ProbabilityTheory.cdf μ y - τ) y :=
  hasDerivAt_expectedBernoulliLoss hint τ (measure_singleton y)

/-- Exact subdifferential optimality characterization: for any Borel probability measure `μ` with
finite first moment (`Integrable id μ`), `y` globally minimizes `expectedBernoulliLoss μ τ` on
`ℝ` if and only if `μ.real (Set.Iio y) ≤ τ ≤ cdf μ y`. -/
theorem isMinOn_expectedBernoulliLoss_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (τ y : ℝ) :
    IsMinOn (expectedBernoulliLoss μ τ) Set.univ y ↔
      μ.real (Set.Iio y) ≤ τ ∧ τ ≤ ProbabilityTheory.cdf μ y := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    constructor
    · rw [Measure.measureReal_Iio_le_iff_forall_cdf_le]
      intro z hzy
      have hpos : 0 < y - z := sub_pos.mpr hzy
      have hge := expectedBernoulliLoss_sub_ge hint τ hzy.le
      have hle : expectedBernoulliLoss μ τ y ≤ expectedBernoulliLoss μ τ z := hmin z
      nlinarith
    · by_contra! hgt
      have hcont : ContinuousWithinAt (ProbabilityTheory.cdf μ) (Set.Ici y) y :=
        (ProbabilityTheory.cdf μ).right_continuous y
      have hevt : ∀ᶠ z in 𝓝[>] y, ProbabilityTheory.cdf μ z < τ :=
        (hcont.mono_left (nhdsWithin_mono y Set.Ioi_subset_Ici_self)).eventually
          (eventually_lt_nhds hgt)
      obtain ⟨z, hz_gt, hz_lt⟩ := (hevt.and self_mem_nhdsWithin).exists
      have hzy : y < z := hz_lt
      have hpos : 0 < z - y := sub_pos.mpr hzy
      have hle := expectedBernoulliLoss_sub_le hint τ hzy.le
      have hIio_le : μ.real (Set.Iio z) ≤ ProbabilityTheory.cdf μ z := by
        rw [cdf_eq_real]
        exact measureReal_mono Set.Iio_subset_Iic_self
      have hmin_z : expectedBernoulliLoss μ τ y ≤ expectedBernoulliLoss μ τ z := hmin z
      nlinarith
  · rintro ⟨hleft, hright⟩ z
    rcases le_total y z with hyz | hzy
    · have hge := expectedBernoulliLoss_sub_ge hint τ hyz
      have hnn : 0 ≤ (z - y) * (ProbabilityTheory.cdf μ y - τ) :=
        mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hright)
      linarith
    · have hle := expectedBernoulliLoss_sub_le hint τ hzy
      have hnp : (y - z) * (μ.real (Set.Iio y) - τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hzy) (sub_nonpos.mpr hleft)
      linarith

/-- **Optimal quantile offering for the Bernoulli newsvendor problem**: for any Borel probability
measure `μ` on `ℝ` with finite first moment and any interior success probability `τ ∈ (0, 1)`,
the quantile `μ.quantile τ` is a global minimizer of `expectedBernoulliLoss μ τ` on `ℝ`. -/
theorem isMinOn_expectedBernoulliLoss_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (expectedBernoulliLoss μ τ) Set.univ (μ.quantile τ) := by
  rw [isMinOn_expectedBernoulliLoss_iff hint]
  exact ⟨μ.measureReal_Iio_quantile_le hτ.1, μ.le_cdf_quantile hτ.2⟩

/-- At the lower boundary `τ = 0`, any offer `y ≤ 0` (and in particular `y = 0`) globally
minimizes `expectedBernoulliLoss μ 0` whenever `μ` is supported on `[0, 1]`. -/
theorem isMinOn_expectedBernoulliLoss_zero_of_nonpos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {y : ℝ} (hy : y ≤ 0) :
    IsMinOn (expectedBernoulliLoss μ 0) Set.univ y := by
  rw [isMinOn_expectedBernoulliLoss_iff (integrable_id_of_support_Icc hsupp)]
  refine ⟨?_, cdf_nonneg μ y⟩
  have h0 : μ (Set.Iio y) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with ω hω
    exact not_lt.mpr (hy.trans hω.1)
  simp [Measure.real, h0]

/-- At `τ = 0`, `0` is a global minimizer of `expectedBernoulliLoss μ 0` when `μ` is supported
on `[0, 1]`. -/
theorem isMinOn_expectedBernoulliLoss_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    IsMinOn (expectedBernoulliLoss μ 0) Set.univ 0 :=
  isMinOn_expectedBernoulliLoss_zero_of_nonpos hsupp le_rfl

/-- At the upper boundary `τ = 1`, any offer `1 ≤ y` (and in particular `y = 1`) globally
minimizes `expectedBernoulliLoss μ 1` whenever `μ` is supported on `[0, 1]`. -/
theorem isMinOn_expectedBernoulliLoss_one_of_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {y : ℝ} (hy : 1 ≤ y) :
    IsMinOn (expectedBernoulliLoss μ 1) Set.univ y := by
  rw [isMinOn_expectedBernoulliLoss_iff (integrable_id_of_support_Icc hsupp)]
  exact ⟨measureReal_le_one, (cdf_eq_one_of_support_Icc hsupp hy).ge⟩

/-- At `τ = 1`, `1` is a global minimizer of `expectedBernoulliLoss μ 1` when `μ` is supported
on `[0, 1]`. -/
theorem isMinOn_expectedBernoulliLoss_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    IsMinOn (expectedBernoulliLoss μ 1) Set.univ 1 :=
  isMinOn_expectedBernoulliLoss_one_of_one_le hsupp le_rfl

/-- **Random-variable Bernoulli newsvendor optimality under price-taker independence**:
for independent generation `ω_rv` (with integrable law `μ`) and Bernoulli penalty variable `s_rv`
(with law `Ber(1, 0, τ)` and `0 < τ < 1`), `μ.quantile τ` globally minimizes the joint expected
opportunity cost `y ↦ ∫ a, bernoulliLoss y (ω_rv a) (s_rv a) ∂P`. -/
theorem isMinOn_integral_bernoulliLoss_quantile
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ω_rv s_rv : Ω → ℝ} {μ : Measure ℝ} {τ : I}
    (hindep : IndepFun ω_rv s_rv P)
    (hω : HasLaw ω_rv μ P)
    (hs : HasLaw s_rv (bernoulliMeasure (1 : ℝ) 0 τ) P)
    (hint : Integrable ω_rv P)
    (hτ : (τ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    IsMinOn (fun y ↦ ∫ a, bernoulliLoss y (ω_rv a) (s_rv a) ∂P) Set.univ
      (μ.quantile (τ : ℝ)) := by
  have : IsProbabilityMeasure μ := hω.isProbabilityMeasure_iff.mp inferInstance
  have hint_μ : Integrable id μ := by
    rw [← hω.map_eq]
    exact integrable_map_measure aestronglyMeasurable_id hω.aemeasurable |>.mpr hint
  have hfun : (fun y ↦ ∫ a, bernoulliLoss y (ω_rv a) (s_rv a) ∂P) =
      expectedBernoulliLoss μ (τ : ℝ) := by
    ext y
    exact integral_bernoulliLoss_eq_expectedBernoulliLoss hindep hω hs hint y
  rw [hfun]
  exact isMinOn_expectedBernoulliLoss_quantile hint_μ hτ

/-- **Uniqueness of the optimal quantile offer**: if `μ` is supported on `[0, 1]` and `cdf μ` is
strictly increasing on `[0, 1]`, then for every `τ ∈ (0, 1)`, `μ.quantile τ` is the unique global
minimizer of `expectedBernoulliLoss μ τ` on `ℝ`. -/
theorem eq_quantile_of_isMinOn_expectedBernoulliLoss {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmono : StrictMonoOn (ProbabilityTheory.cdf μ) (Set.Icc (0 : ℝ) 1))
    {τ y : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hmin : IsMinOn (expectedBernoulliLoss μ τ) Set.univ y) :
    y = μ.quantile τ := by
  have hint : Integrable id μ := integrable_id_of_support_Icc hsupp
  obtain ⟨hleft, hright⟩ := (isMinOn_expectedBernoulliLoss_iff hint τ y).mp hmin
  have hae : ∀ᵐ ω ∂μ, ω ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_of_support_Icc hsupp
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
    ordConnected_Icc.mem_of_measureReal_Iio_le_of_le_cdf hae hleft hright hτ.1 hτ.2
  have hq_mem : μ.quantile τ ∈ Set.Icc (0 : ℝ) 1 :=
    ordConnected_Icc.quantile_mem hae hτ.1 hτ.2
  have hq_le_y : μ.quantile τ ≤ y := (μ.quantile_le_iff hτ.1 hτ.2).mpr hright
  refine le_antisymm ?_ hq_le_y
  by_contra! hlt
  obtain ⟨c, hqc, hcy⟩ := exists_between hlt
  have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_mem.1.trans hqc.le, hcy.le.trans hy_mem.2⟩
  have hcdf_lt : ProbabilityTheory.cdf μ (μ.quantile τ) < ProbabilityTheory.cdf μ c :=
    hmono hq_mem hc_mem hqc
  have hτ_lt_c : τ < ProbabilityTheory.cdf μ c :=
    (μ.le_cdf_quantile hτ.2).trans_lt hcdf_lt
  have hc_le_left : ProbabilityTheory.cdf μ c ≤ μ.real (Set.Iio y) := by
    rw [cdf_eq_real]
    exact measureReal_mono (Set.Iic_subset_Iio.mpr hcy)
  linarith

end NewsvendorOptimality

end Papers.arxiv_2209_08639
