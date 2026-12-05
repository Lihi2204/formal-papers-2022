module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Capacity Scaling Law in Massive MIMO with Antenna Selection", arXiv:2208.04252
   (v1), https://arxiv.org/abs/2208.04252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2208_04252.SystemModel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gamma.Quantile

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Incomplete-Gamma Asymptotic Moments and Stigler Trimmed-Sum Analysis

This module formalizes the upper incomplete Gamma asymptotic expansion (NIST DLMF 8.11.2), the
asymptotic moment parameters $(\upsilon_k, \mu_k, \bar{\sigma}_k^2, \sigma_k^2)$ of Section III-B,
the large-$N$ limit theorems of the Appendix, and both the fixed-$L$ extreme-value counterexample
and the threshold-trimmed central limit theorem analysis for Lemma 1 of Chongjun Ouyang, Hao Xu,
Xujie Zang, and Hongwen Yang, *Capacity Scaling Law in Massive MIMO with Antenna Selection*
(`arXiv:2208.04252v1`).

## Main declarations

* `Papers.arxiv_2208_04252.upperIncompleteGamma_le_rpow_mul_exp_neg_of_le_one`,
  `Papers.arxiv_2208_04252.tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop`,
  `Papers.arxiv_2208_04252.mul_upperIncompleteGamma_div_sub_one_eq`,
  `Papers.arxiv_2208_04252.tendsto_mul_upperIncompleteGamma_div_sub_one`,
  `Papers.arxiv_2208_04252.tendsto_regularizedUpperGamma_div_atTop`,
  `Papers.arxiv_2208_04252.upperIncompleteGamma_add_two_of_pos_right`:
  leading-order and two-term asymptotic expansions of $\Upsilon(s, x) / (x^{s - 1} e^{-x})$ as
  $x \to \infty$ and second-order recurrence identity for $\Upsilon(s + 2, x)$.
* `Papers.arxiv_2208_04252.thresholdUpsilon`, `Papers.arxiv_2208_04252.asymptoticMean`,
  `Papers.arxiv_2208_04252.asymptoticTailVar`, `Papers.arxiv_2208_04252.asymptoticVar`:
  quantile threshold $\upsilon_k$ and moment parameters $\mu_k$, $\bar{\sigma}_k^2$, $\sigma_k^2$
  together with their Gamma-density tail-integral representations, recurrence forms, and strict
  positivity (`thresholdUpsilon_pos`, `asymptoticTailVar_nonneg`, `asymptoticVar_pos`).
* `Papers.arxiv_2208_04252.tendsto_thresholdUpsilon_atTop`,
  `Papers.arxiv_2208_04252.tendsto_asymptotic_analysis_basic`,
  `Papers.arxiv_2208_04252.tendsto_mul_thresholdUpsilon_div_log`,
  `Papers.arxiv_2208_04252.tendsto_thresholdUpsilon_div_log`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticMean_div_mul_thresholdUpsilon`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticMean_div_log`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticMean_atTop`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticMean_div_sub_thresholdUpsilon`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticVar_div_sq_thresholdUpsilon`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticVar_div_sq_asymptoticMean`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticVar_div_thresholdUpsilon_zero`,
  `Papers.arxiv_2208_04252.tendsto_asymptoticVar_div_asymptoticMean_zero`,
  `Papers.arxiv_2208_04252.tendsto_erf_neg_sq_asymptoticMean_div_asymptoticVar`:
  large-$N$ asymptotic limits of the Appendix and Section III-B.
* `Papers.arxiv_2208_04252.stiglerMean`, `Papers.arxiv_2208_04252.stiglerTailVar`,
  `Papers.arxiv_2208_04252.stiglerVar`,
  `Papers.arxiv_2208_04252.cdf_expMeasure_one_quantile_unique`,
  `Papers.arxiv_2208_04252.lemma0_fixed_L_counterexample`,
  `Papers.arxiv_2208_04252.not_tendstoInDistribution_standardized_topLSum_exp_one`,
  `Papers.arxiv_2208_04252.not_tendstoInDistribution_unstandardized_topLSum_exp_one`,
  `Papers.arxiv_2208_04252.not_tendstoInDistribution_topLSum_exp_one`,
  `Papers.arxiv_2208_04252.not_tendstoInDistribution_topLSum_of_iIndepFun_exp_one`,
  `Papers.arxiv_2208_04252.stiglerSummand`,
  `Papers.arxiv_2208_04252.integral_stiglerSummand`,
  `Papers.arxiv_2208_04252.variance_stiglerSummand`,
  `Papers.arxiv_2208_04252.tendstoInDistribution_stiglerSummand`:
  Stigler moment functionals, counterexamples disproving both standardized and unstandardized
  fixed-$L$ Gaussian convergence in Lemma 1 for Rayleigh fading ($m_k = 1$, $L = 1$), and
  repaired threshold-trimmed mean, variance, and central limit theorem.

## Source correspondence

* `conference_101719.tex`:
  - Section III-B, Lemma 1 (`\label{lemma0}`, lines 153–167), Eqs. (9)–(11)
  - Section III-B, Eqs. (12)–(16) (`\label{Basic_Asymptotic_1}`–`\label{Basic_Asymptotic_4}`,
    lines 170–179) and Eqs. (19)–(20) (lines 194–197)
  - Appendix, Eqs. (24)–(25) (`\label{Asymptotic_Analysis_Basic}`, lines 288–305)

## Formalization Notes

* In Section III-B, Lemma 1 (`\label{lemma0}`, lines 153–167 of `arXiv:2208.04252v1`), the paper
  cites Stigler (1973, pp. 473–475) for the claim that for fixed $L$ as $N \to \infty$, the sum of
  the top $L$ order statistics $Y_N^{(L)} = \sum_{l=1}^L x_{(l)}$ converges in distribution to a
  Gaussian law $\mathcal{N}(\mu_y, \sigma_y^2)$. Stigler's theorem applies to a fixed trimming
  proportion $p = L / N \in (0, 1)$ (where $L \to \infty$ linearly with $N$); for fixed $L$ (such
  as $L = 1$ with exponential / Rayleigh fading $m_k = 1$), $Y_N^{(1)} - \log N$ converges to a
  Gumbel distribution rather than a Gaussian (`cdf_expMeasure_one_quantile_unique`,
  `lemma0_fixed_L_counterexample`, `not_tendstoInDistribution_topLSum_exp_one`). The repaired
  fixed-threshold Stigler mean, variance, and CLT are proved in `integral_stiglerSummand`,
  `variance_stiglerSummand`, and `tendstoInDistribution_stiglerSummand`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped Topology Real NNReal

namespace Papers.arxiv_2208_04252

/-! ### Section 1: Upper Incomplete Gamma Asymptotic Expansion (NIST DLMF 8.11.2) -/

/-- Upper bound on the upper incomplete Gamma function for shape parameters `s ≤ 1`:
for `s ≤ 1` and `0 < x`, `Γ(s, x) ≤ x ^ (s - 1) * exp (-x)`. -/
theorem upperIncompleteGamma_le_rpow_mul_exp_neg_of_le_one {s x : ℝ} (hs : s ≤ 1) (hx : 0 < x) :
    Real.upperIncompleteGamma s x ≤ x ^ (s - 1) * Real.exp (-x) := by
  rw [Real.upperIncompleteGamma_eq_integral hx.le, ← Real.upperIncompleteGamma_one_left hx.le,
    Real.upperIncompleteGamma_eq_integral hx.le, ← integral_const_mul]
  refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hx)
    ((Real.integrableOn_rpow_mul_exp_neg_Ioi hx).const_mul (x ^ (s - 1)))
    measurableSet_Ioi fun t (ht : x < t) ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hx ht.le (by linarith)) (Real.exp_nonneg _)

private lemma tendsto_upperIncompleteGamma_div_of_le_one {s : ℝ} (hs : s ≤ 1) :
    Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma s x / (x ^ (s - 1) * Real.exp (-x)))
      atTop (𝓝 1) := by
  have hlow : Tendsto (fun x : ℝ ↦ 1 + (s - 1) / x) atTop (𝓝 1) := by
    simpa only [id_eq, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := s - 1)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (s - 1) hx
    rw [sub_add_cancel] at hrec
    have hub := upperIncompleteGamma_le_rpow_mul_exp_neg_of_le_one (by linarith : s - 1 ≤ 1) hx
    have hmul : (s - 1) * (x ^ (s - 1 - 1) * Real.exp (-x)) ≤
        (s - 1) * Real.upperIncompleteGamma (s - 1) x :=
      mul_le_mul_of_nonpos_left hub (by linarith)
    have hden : 0 < x ^ (s - 1) * Real.exp (-x) :=
      mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
    have hpow : x ^ (s - 1) = x ^ (s - 1 - 1) * x := by
      rw [Real.rpow_sub_one hx.ne' (s - 1), div_mul_cancel₀ _ hx.ne']
    calc
      1 + (s - 1) / x = ((s - 1) * (x ^ (s - 1 - 1) * Real.exp (-x)) +
          x ^ (s - 1) * Real.exp (-x)) / (x ^ (s - 1) * Real.exp (-x)) := by
        rw [add_div, div_self hden.ne', add_comm, hpow]; congr 1
        have hx1 : x ^ (s - 1 - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        have hexp : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hx.ne', hx1, hexp]
      _ ≤ Real.upperIncompleteGamma s x / (x ^ (s - 1) * Real.exp (-x)) := by
        rw [hrec]; exact div_le_div_of_nonneg_right (by linarith) hden.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (s - 1) hx
    rw [sub_add_cancel] at hrec
    have hden : 0 < x ^ (s - 1) * Real.exp (-x) :=
      mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
    have hnonpos : (s - 1) * Real.upperIncompleteGamma (s - 1) x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.upperIncompleteGamma_nonneg _ _)
    rw [hrec, div_le_iff₀ hden, one_mul]; linarith

private lemma tendsto_upperIncompleteGamma_div_step {s : ℝ}
    (h : Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma s x / (x ^ (s - 1) * Real.exp (-x)))
      atTop (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma (s + 1) x / (x ^ (s + 1 - 1) * Real.exp (-x)))
      atTop (𝓝 1) := by
  have hlim : Tendsto
      (fun x : ℝ ↦ 1 + (s / x) * (Real.upperIncompleteGamma s x / (x ^ (s - 1) * Real.exp (-x))))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := s)).div_atTop tendsto_id).mul h)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [add_sub_cancel_right, Real.upperIncompleteGamma_add_one_of_pos_right s hx]
  have hpow : x ^ s = x * x ^ (s - 1) := by
    rw [Real.rpow_sub_one hx.ne' s, mul_div_cancel₀ _ hx.ne']
  have hx1 : x ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hexp : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
  rw [hpow]; field_simp [hx.ne', hx1, hexp]; ring

private lemma tendsto_upperIncompleteGamma_div_add_nat (n : ℕ) {r : ℝ} (hr : r ≤ 1) :
    Tendsto (fun x : ℝ ↦
      Real.upperIncompleteGamma (r + (n : ℝ)) x / (x ^ (r + (n : ℝ) - 1) * Real.exp (-x)))
      atTop (𝓝 1) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, add_zero] using tendsto_upperIncompleteGamma_div_of_le_one hr
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
      tendsto_upperIncompleteGamma_div_step ih

/-- Leading-order asymptotic expansion of the upper incomplete Gamma function (NIST DLMF 8.11.2):
for every real shape parameter `s : ℝ`, `Γ(s, x) / (x ^ (s - 1) * exp (-x)) → 1` as `x → ∞`. -/
theorem tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop (s : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma s x / (x ^ (s - 1) * Real.exp (-x)))
      atTop (𝓝 1) := by
  simpa only [sub_add_cancel] using tendsto_upperIncompleteGamma_div_add_nat ⌈s⌉₊
    (by linarith [Nat.le_ceil s] : s - (⌈s⌉₊ : ℝ) ≤ 1)

/-- Two-term remainder identity for the upper incomplete Gamma function: for every `s : ℝ` and
`0 < y`,
`y * (Γ(s, y) / (y ^ (s - 1) * exp (-y)) - 1) = (s - 1) * (Γ(s - 1, y) / (y ^ (s - 2) *
exp (-y)))`. -/
theorem mul_upperIncompleteGamma_div_sub_one_eq (s : ℝ) {y : ℝ} (hy : 0 < y) :
    y * (Real.upperIncompleteGamma s y / (y ^ (s - 1) * Real.exp (-y)) - 1) =
      (s - 1) * (Real.upperIncompleteGamma (s - 1) y / (y ^ (s - 2) * Real.exp (-y))) := by
  have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (s - 1) hy
  rw [sub_add_cancel] at hrec
  have hpow : y ^ (s - 1) = y * y ^ (s - 2) := by
    rw [show s - 2 = (s - 1) - 1 by ring, Real.rpow_sub_one hy.ne' (s - 1)]
    field_simp [hy.ne']
  have hy1 : y ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hy2 : y ^ (s - 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hexp : Real.exp (-y) ≠ 0 := (Real.exp_pos _).ne'
  rw [hrec, hpow]; field_simp [hy.ne', hy1, hy2, hexp]; ring

/-- Two-term asymptotic limit for the upper incomplete Gamma function (NIST DLMF 8.11.2):
for every `s : ℝ`, `y * (Γ(s, y) / (y ^ (s - 1) * exp (-y)) - 1) → s - 1` as `y → ∞`. -/
theorem tendsto_mul_upperIncompleteGamma_div_sub_one (s : ℝ) :
    Tendsto
      (fun y : ℝ ↦ y * (Real.upperIncompleteGamma s y / (y ^ (s - 1) * Real.exp (-y)) - 1))
      atTop (𝓝 (s - 1)) := by
  have hlim : Tendsto (fun y : ℝ ↦ (s - 1) *
      (Real.upperIncompleteGamma (s - 1) y / (y ^ (s - 2) * Real.exp (-y))))
      atTop (𝓝 (s - 1)) := by
    simpa only [mul_one, show s - 1 - 1 = s - 2 by ring] using
      (tendsto_const_nhds (x := s - 1)).mul
        (tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop (s - 1))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  exact (mul_upperIncompleteGamma_div_sub_one_eq s hy).symm

/-- Leading-order asymptotic expansion of the regularized upper incomplete Gamma function:
for `0 < s`, `Q(s, x) / (x ^ (s - 1) * exp (-x) / Γ(s)) → 1` as `x → ∞`. -/
theorem tendsto_regularizedUpperGamma_div_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto
      (fun x : ℝ ↦ Real.regularizedUpperGamma s x / (x ^ (s - 1) * Real.exp (-x) / Real.Gamma s))
      atTop (𝓝 1) := by
  refine (tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop s).congr fun x ↦ ?_
  rw [Real.regularizedUpperGamma_of_pos_left hs,
    div_div_div_cancel_right₀ (Real.Gamma_pos_of_pos hs).ne']

/-- Second-order shift recurrence for the upper incomplete Gamma function:
for every `s : ℝ` and `0 < x`,
`Γ(s + 2, x) = (s + 1) * s * Γ(s, x) + (s + 1 + x) * x ^ s * exp (-x)`. -/
theorem upperIncompleteGamma_add_two_of_pos_right (s : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.upperIncompleteGamma (s + 2) x =
      (s + 1) * s * Real.upperIncompleteGamma s x + (s + 1 + x) * x ^ s * Real.exp (-x) := by
  have h2 : s + 2 = (s + 1) + 1 := by ring
  rw [h2, Real.upperIncompleteGamma_add_one_of_pos_right (s + 1) hx,
    Real.upperIncompleteGamma_add_one_of_pos_right s hx, Real.rpow_add_one hx.ne' s]; ring

/-- Strict lower bound `x * Γ(s, x) < Γ(s + 1, x)` for every `s : ℝ` and `0 < x`, reflecting
`∫ t in Ioi x, (t - x) * t ^ (s - 1) * exp (-t) > 0`. -/
theorem mul_upperIncompleteGamma_lt_add_one (s : ℝ) {x : ℝ} (hx : 0 < x) :
    x * Real.upperIncompleteGamma s x < Real.upperIncompleteGamma (s + 1) x := by
  have hint0 := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s) hx
  have hint1 := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s + 1) hx
  have hpoint : ∀ t ∈ Ioi x, t ^ (s + 1 - 1) * Real.exp (-t) - x * (t ^ (s - 1) * Real.exp (-t)) =
      (t - x) * (t ^ (s - 1) * Real.exp (-t)) := fun t (ht : x < t) ↦ by
    have ht0 : 0 < t := hx.trans ht
    rw [add_sub_cancel_right, Real.rpow_sub_one ht0.ne' s]; field_simp [ht0.ne']
  have hsub : Real.upperIncompleteGamma (s + 1) x - x * Real.upperIncompleteGamma s x =
      ∫ t in Ioi x, (t - x) * (t ^ (s - 1) * Real.exp (-t)) := by
    rw [Real.upperIncompleteGamma_eq_integral hx.le, Real.upperIncompleteGamma_eq_integral hx.le,
      ← integral_const_mul, ← integral_sub hint1 (hint0.const_mul x)]
    exact setIntegral_congr_fun measurableSet_Ioi hpoint
  rw [← sub_pos, hsub]
  refine (Real.upperIncompleteGamma_pos_of_pos_right
    (s := s) (by linarith : 0 < x + 1)).trans_le ?_
  rw [Real.upperIncompleteGamma_eq_integral (by linarith : 0 ≤ x + 1)]
  have hint_diff : IntegrableOn (fun t : ℝ ↦ (t - x) * (t ^ (s - 1) * Real.exp (-t))) (Ioi x) :=
    (hint1.sub (hint0.const_mul x)).congr_fun hpoint measurableSet_Ioi
  have hle1 : ∫ t in Ioi (x + 1), t ^ (s - 1) * Real.exp (-t) ≤
      ∫ t in Ioi (x + 1), (t - x) * (t ^ (s - 1) * Real.exp (-t)) :=
    setIntegral_mono_on (hint0.mono_set (Ioi_subset_Ioi (by linarith)))
      (hint_diff.mono_set (Ioi_subset_Ioi (by linarith))) measurableSet_Ioi
      fun t (ht : x + 1 < t) ↦
        le_mul_of_one_le_left
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _)) (by linarith)
  refine hle1.trans (setIntegral_mono_set hint_diff ?_ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
    exact mul_nonneg (by linarith)
      (mul_nonneg (Real.rpow_nonneg (hx.trans ht).le _) (Real.exp_nonneg _))
  · exact Eventually.of_forall fun t (ht : x + 1 < t) ↦ (by linarith : x < t)

/-! ### Section 2: Section III-B Equations (12)–(16) (`thresholdUpsilon`, `asymptoticMean`,
`asymptoticTailVar`, `asymptoticVar`) -/

/-- The quantile threshold $\upsilon_k = P^{-1}(m, 1 - L / N) / m$ for Nakagami-$m$ fading power
with shape/rate parameter `m`, selected antenna count `L`, and total BS antenna count `N`. -/
def thresholdUpsilon (m : ℝ) (L N : ℕ) : ℝ :=
  TauCeti.inverseRegularizedGamma m (1 - (L : ℝ) / (N : ℝ)) / m

/-- Unfolding lemma for `thresholdUpsilon`. -/
theorem thresholdUpsilon_def (m : ℝ) (L N : ℕ) :
    thresholdUpsilon m L N = TauCeti.inverseRegularizedGamma m (1 - (L : ℝ) / (N : ℝ)) / m := by
  rfl

private lemma one_sub_div_mem_Ioo {L N : ℕ} (hL : 0 < L) (hLN : L < N) :
    1 - (L : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hLN' : (L : ℝ) < (N : ℝ) := Nat.cast_lt.2 hLN
  have hN' : (0 : ℝ) < (N : ℝ) := hL'.trans hLN'
  exact ⟨by linarith [(div_lt_one hN').2 hLN'], by linarith [div_pos hL' hN']⟩

/-- For `0 < m` and `0 < L < N`, the quantile threshold `thresholdUpsilon m L N` is strictly
positive. -/
theorem thresholdUpsilon_pos {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L) (hLN : L < N) :
    0 < thresholdUpsilon m L N :=
  div_pos (TauCeti.inverseRegularizedGamma_pos hm (one_sub_div_mem_Ioo hL hLN)) hm

/-- Lower regularized incomplete Gamma evaluation at `m * thresholdUpsilon m L N`:
for `0 < m` and `0 < L < N`, `P(m, m * υ_k) = 1 - L / N`. -/
theorem regularizedGamma_mul_thresholdUpsilon {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hLN : L < N) :
    TauCeti.regularizedGamma m (m * thresholdUpsilon m L N) = 1 - (L : ℝ) / (N : ℝ) := by
  rw [thresholdUpsilon_def, mul_div_cancel₀ _ hm.ne',
    TauCeti.regularizedGamma_inverseRegularizedGamma hm (one_sub_div_mem_Ioo hL hLN)]

/-- Upper regularized incomplete Gamma evaluation at `m * thresholdUpsilon m L N`:
for `0 < m` and `0 < L < N`, `Q(m, m * thresholdUpsilon m L N) = L / N`. -/
theorem regularizedUpperGamma_mul_thresholdUpsilon {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hLN : L < N) :
    Real.regularizedUpperGamma m (m * thresholdUpsilon m L N) = (L : ℝ) / (N : ℝ) := by
  rw [Real.regularizedUpperGamma_eq_one_sub hm,
    regularizedGamma_mul_thresholdUpsilon hm hL hLN, sub_sub_cancel]

/-- Unnormalized upper incomplete Gamma identity at `m * thresholdUpsilon m L N`:
for `0 < m` and `0 < L < N`, `Γ(m, m * thresholdUpsilon m L N) / Γ(m) = L / N`. -/
theorem upperIncompleteGamma_mul_thresholdUpsilon_div_gamma {m : ℝ} {L N : ℕ} (hm : 0 < m)
    (hL : 0 < L) (hLN : L < N) :
    Real.upperIncompleteGamma m (m * thresholdUpsilon m L N) / Real.Gamma m =
      (L : ℝ) / (N : ℝ) := by
  rw [← Real.regularizedUpperGamma_of_pos_left hm,
    regularizedUpperGamma_mul_thresholdUpsilon hm hL hLN]

/-- Unnormalized upper incomplete Gamma evaluation `Γ(m, m * υ_k) = (L / N) * Γ(m)`. -/
theorem upperIncompleteGamma_mul_thresholdUpsilon {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hLN : L < N) :
    Real.upperIncompleteGamma m (m * thresholdUpsilon m L N) =
      (L : ℝ) / (N : ℝ) * Real.Gamma m := by
  rw [← upperIncompleteGamma_mul_thresholdUpsilon_div_gamma hm hL hLN,
    div_mul_cancel₀ _ (Real.Gamma_pos_of_pos hm).ne']

/-- General real-power tail moment of the Gamma density `gammaPDFReal m m`:
for `q : ℝ`, `0 < m`, and `0 ≤ a`,
`∫ x in Ioi a, x ^ q * gammaPDFReal m m x = Γ(m + q, m * a) / (m ^ q * Γ(m))`. -/
theorem integral_Ioi_rpow_mul_gammaPDFReal (q : ℝ) {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    ∫ x in Ioi a, x ^ q * ProbabilityTheory.gammaPDFReal m m x =
      Real.upperIncompleteGamma (m + q) (m * a) / (m ^ q * Real.Gamma m) := by
  have hcongr : ∫ x in Ioi a, x ^ q * ProbabilityTheory.gammaPDFReal m m x =
      ∫ x in Ioi a, (m ^ m / Real.Gamma m) * (x ^ (m + q - 1) * Real.exp (-(m * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : a < x) ↦ ?_
    have hx0 : 0 < x := ha.trans_lt hx
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx0.le]
    have hpow : x ^ q * x ^ (m - 1) = x ^ (m + q - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc
      x ^ q * (m ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-(m * x))) =
          (m ^ m / Real.Gamma m) * ((x ^ q * x ^ (m - 1)) * Real.exp (-(m * x))) := by ring
      _ = (m ^ m / Real.Gamma m) * (x ^ (m + q - 1) * Real.exp (-(m * x))) := by rw [hpow]
  rw [hcongr, integral_const_mul, Real.integral_Ioi_rpow_mul_exp_neg_mul (m + q) hm ha]
  have hm_pow : m ^ m * m ^ (-(m + q)) = (m ^ q)⁻¹ := by
    rw [← Real.rpow_add hm, show m + -(m + q) = -q by ring, Real.rpow_neg hm.le]
  calc
    m ^ m / Real.Gamma m * (m ^ (-(m + q)) * Real.upperIncompleteGamma (m + q) (m * a)) =
        (m ^ m * m ^ (-(m + q))) * Real.upperIncompleteGamma (m + q) (m * a) / Real.Gamma m := by
      ring
    _ = Real.upperIncompleteGamma (m + q) (m * a) / (m ^ q * Real.Gamma m) := by rw [hm_pow]; ring

private lemma integrableOn_rpow_mul_gammaPDFReal_Ioi (q : ℝ) {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ q * ProbabilityTheory.gammaPDFReal m m x) (Ioi a) := by
  have hbase : IntegrableOn
      (fun x : ℝ ↦ (m ^ m / Real.Gamma m) * (x ^ (m + q - 1) * Real.exp (-(m * x)))) (Ioi a) :=
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := m + q) hm ha).const_mul
      (m ^ m / Real.Gamma m)
  refine hbase.congr_fun (fun x (hx : a < x) ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := ha.trans hx
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx0.le]
  have hpow : x ^ q * x ^ (m - 1) = x ^ (m + q - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  calc
    (m ^ m / Real.Gamma m) * (x ^ (m + q - 1) * Real.exp (-(m * x))) =
        (m ^ m / Real.Gamma m) * ((x ^ q * x ^ (m - 1)) * Real.exp (-(m * x))) := by rw [hpow]
    _ = x ^ q * (m ^ m / Real.Gamma m * x ^ (m - 1) * Real.exp (-(m * x))) := by ring

/-- Tail probability integral of `gammaPDFReal m m` above `thresholdUpsilon m L N`:
for `0 < m` and `0 < L < N`,
`∫ x in Ioi (thresholdUpsilon m L N), gammaPDFReal m m x = L / N`. -/
theorem integral_Ioi_gammaPDFReal_thresholdUpsilon {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hLN : L < N) :
    ∫ x in Ioi (thresholdUpsilon m L N), ProbabilityTheory.gammaPDFReal m m x =
      (L : ℝ) / (N : ℝ) := by
  have h0 := integral_Ioi_rpow_mul_gammaPDFReal 0 hm (thresholdUpsilon_pos hm hL hLN).le
  simp only [Real.rpow_zero, one_mul, add_zero] at h0
  rw [h0, upperIncompleteGamma_mul_thresholdUpsilon_div_gamma hm hL hLN]

/-- The asymptotic mean parameter
$\mu = N \Upsilon(m + 1, m \upsilon) / (m \Gamma(m))$ evaluated at threshold
`υ = thresholdUpsilon m L N` for parameters `m`, `L`, and `N`. -/
def asymptoticMean (m : ℝ) (L N : ℕ) : ℝ :=
  (N : ℝ) * Real.upperIncompleteGamma (m + 1) (m * thresholdUpsilon m L N) / (m * Real.Gamma m)

/-- Unfolding lemma for `asymptoticMean`. -/
theorem asymptoticMean_def (m : ℝ) (L N : ℕ) :
    asymptoticMean m L N =
      (N : ℝ) * Real.upperIncompleteGamma (m + 1) (m * thresholdUpsilon m L N) /
        (m * Real.Gamma m) := by rfl

/-- Integral representation of `asymptoticMean`:
for `0 < m` and `0 < L < N`,
`asymptoticMean m L N = N * ∫ x in Ioi (thresholdUpsilon m L N), x * gammaPDFReal m m x`. -/
theorem asymptoticMean_eq_integral {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L) (hLN : L < N) :
    asymptoticMean m L N = (N : ℝ) *
      ∫ x in Ioi (thresholdUpsilon m L N), x * ProbabilityTheory.gammaPDFReal m m x := by
  have h1 := integral_Ioi_rpow_mul_gammaPDFReal 1 hm (thresholdUpsilon_pos hm hL hLN).le
  simp only [Real.rpow_one] at h1
  rw [h1, asymptoticMean_def, mul_div_assoc]

/-- Exact recurrence representation of `asymptoticMean m L N / L`:
for `0 < m` and `0 < L < N`,
`asymptoticMean m L N / L = 1 + (m * υ_k) ^ m * exp (-(m * υ_k)) / (m * Γ(m, m * υ_k))`. -/
theorem asymptoticMean_div_eq {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L) (hLN : L < N) :
    asymptoticMean m L N / (L : ℝ) =
      1 + (m * thresholdUpsilon m L N) ^ m * Real.exp (-(m * thresholdUpsilon m L N)) /
        (m * Real.upperIncompleteGamma m (m * thresholdUpsilon m L N)) := by
  have hυ : 0 < thresholdUpsilon m L N := thresholdUpsilon_pos hm hL hLN
  have hy : 0 < m * thresholdUpsilon m L N := mul_pos hm hυ
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL.trans hLN).ne'
  have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hU : Real.upperIncompleteGamma m (m * thresholdUpsilon m L N) ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right hy).ne'
  rw [asymptoticMean_def, Real.upperIncompleteGamma_add_one_of_pos_right m hy]
  have hGamma : (N : ℝ) / ((L : ℝ) * (m * Real.Gamma m)) =
      1 / (m * Real.upperIncompleteGamma m (m * thresholdUpsilon m L N)) := by
    rw [upperIncompleteGamma_mul_thresholdUpsilon hm hL hLN]; field_simp [hm.ne', hL', hN', hG]
  calc
    (N : ℝ) * (m * Real.upperIncompleteGamma m (m * thresholdUpsilon m L N) +
        (m * thresholdUpsilon m L N) ^ m * Real.exp (-(m * thresholdUpsilon m L N))) /
        (m * Real.Gamma m) / (L : ℝ) = ((N : ℝ) / ((L : ℝ) * (m * Real.Gamma m))) *
      (m * Real.upperIncompleteGamma m (m * thresholdUpsilon m L N) +
        (m * thresholdUpsilon m L N) ^ m * Real.exp (-(m * thresholdUpsilon m L N))) := by ring
    _ = 1 + (m * thresholdUpsilon m L N) ^ m * Real.exp (-(m * thresholdUpsilon m L N)) /
          (m * Real.upperIncompleteGamma m (m * thresholdUpsilon m L N)) := by
      rw [hGamma]; field_simp [hm.ne', hU]

/-- Strict inequality `thresholdUpsilon m L N < asymptoticMean m L N / L` for `0 < m` and
`0 < L < N` (the conditional mean above `υ_k` strictly exceeds the threshold `υ_k`). -/
theorem thresholdUpsilon_lt_asymptoticMean_div {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hLN : L < N) :
    thresholdUpsilon m L N < asymptoticMean m L N / (L : ℝ) := by
  have hυ : 0 < thresholdUpsilon m L N := thresholdUpsilon_pos hm hL hLN
  have hy : 0 < m * thresholdUpsilon m L N := mul_pos hm hυ
  have hlt := mul_upperIncompleteGamma_lt_add_one m hy
  have hU_pos : 0 < Real.upperIncompleteGamma m (m * thresholdUpsilon m L N) :=
    Real.upperIncompleteGamma_pos_of_pos_right hy
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL.trans hLN).ne'
  have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hquot : asymptoticMean m L N / (L : ℝ) =
      Real.upperIncompleteGamma (m + 1) (m * thresholdUpsilon m L N) /
        (m * Real.upperIncompleteGamma m (m * thresholdUpsilon m L N)) := by
    rw [asymptoticMean_def, upperIncompleteGamma_mul_thresholdUpsilon hm hL hLN]
    field_simp [hm.ne', hL', hN', hG]
  rw [hquot, lt_div_iff₀ (mul_pos hm hU_pos)]; linarith

/-- For `0 < m` and `0 < L < N`, `asymptoticMean m L N` is strictly positive. -/
theorem asymptoticMean_pos {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L) (hLN : L < N) :
    0 < asymptoticMean m L N :=
  (div_pos_iff_of_pos_right (Nat.cast_pos.2 hL)).1
    ((thresholdUpsilon_pos hm hL hLN).trans (thresholdUpsilon_lt_asymptoticMean_div hm hL hLN))

/-- The asymptotic conditional tail-variance parameter
$\bar{\sigma}^2 = \frac{N}{L m^2 \Gamma(m)} \Upsilon(m + 2, m \upsilon) - \frac{\mu^2}{L^2}$
for `υ = thresholdUpsilon m L N` and `μ = asymptoticMean m L N`. -/
def asymptoticTailVar (m : ℝ) (L N : ℕ) : ℝ :=
  (N : ℝ) / ((L : ℝ) * m ^ 2 * Real.Gamma m) *
      Real.upperIncompleteGamma (m + 2) (m * thresholdUpsilon m L N) -
    (asymptoticMean m L N) ^ 2 / (L : ℝ) ^ 2

/-- Unfolding lemma for `asymptoticTailVar`. -/
theorem asymptoticTailVar_def (m : ℝ) (L N : ℕ) :
    asymptoticTailVar m L N = (N : ℝ) / ((L : ℝ) * m ^ 2 * Real.Gamma m) *
      Real.upperIncompleteGamma (m + 2) (m * thresholdUpsilon m L N) -
        (asymptoticMean m L N) ^ 2 / (L : ℝ) ^ 2 := by rfl

/-- Integral representation of `asymptoticTailVar`: for `0 < m` and `0 < L < N`,
`asymptoticTailVar m L N = (N / L) * (∫ x in Ioi υ, x ^ 2 * gammaPDFReal m m x) - μ ^ 2 / L ^ 2`
where `υ = thresholdUpsilon m L N` and `μ = asymptoticMean m L N`. -/
theorem asymptoticTailVar_eq_integral {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L) (hLN : L < N) :
    asymptoticTailVar m L N = ((N : ℝ) / (L : ℝ)) *
      (∫ x in Ioi (thresholdUpsilon m L N), x ^ 2 * ProbabilityTheory.gammaPDFReal m m x) -
        (asymptoticMean m L N) ^ 2 / (L : ℝ) ^ 2 := by
  have h2 := integral_Ioi_rpow_mul_gammaPDFReal 2 hm (thresholdUpsilon_pos hm hL hLN).le
  have hcongr : ∫ x in Ioi (thresholdUpsilon m L N),
      x ^ 2 * ProbabilityTheory.gammaPDFReal m m x =
      ∫ x in Ioi (thresholdUpsilon m L N), x ^ (2 : ℝ) * ProbabilityTheory.gammaPDFReal m m x :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [Real.rpow_two]
  rw [hcongr, h2, Real.rpow_two, asymptoticTailVar_def]; ring

/-- Nonnegativity of `asymptoticTailVar m L N` for `0 < m` and `0 < L < N`, proved via its
centered second-moment integral representation
`(N / L) * ∫ x in Ioi υ_k, (x - μ_k / L) ^ 2 * gammaPDFReal m m x ≥ 0`. -/
theorem asymptoticTailVar_nonneg {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L) (hLN : L < N) :
    0 ≤ asymptoticTailVar m L N := by
  let υ := thresholdUpsilon m L N
  let c := asymptoticMean m L N / (L : ℝ)
  have hυ : 0 < υ := thresholdUpsilon_pos hm hL hLN
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (hL.trans hLN)
  have hint0 : IntegrableOn (ProbabilityTheory.gammaPDFReal m m) (Ioi υ) := by
    simpa only [Real.rpow_zero, one_mul] using integrableOn_rpow_mul_gammaPDFReal_Ioi 0 hm hυ
  have hint1 : IntegrableOn (fun x : ℝ ↦ x * ProbabilityTheory.gammaPDFReal m m x) (Ioi υ) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_gammaPDFReal_Ioi 1 hm hυ
  have hint2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * ProbabilityTheory.gammaPDFReal m m x) (Ioi υ) :=
    (integrableOn_rpow_mul_gammaPDFReal_Ioi 2 hm hυ).congr_fun
      (fun x _ ↦ by dsimp; rw [Real.rpow_two]) measurableSet_Ioi
  have hnonneg : 0 ≤ ((N : ℝ) / (L : ℝ)) *
      ∫ x in Ioi υ, (x - c) ^ 2 * ProbabilityTheory.gammaPDFReal m m x :=
    mul_nonneg (div_nonneg hN'.le hL'.le) (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      mul_nonneg (sq_nonneg _) (ProbabilityTheory.gammaPDFReal_nonneg hm hm x))
  have h123 : ∫ x in Ioi υ, (x - c) ^ 2 * ProbabilityTheory.gammaPDFReal m m x =
      ((∫ x in Ioi υ, x ^ 2 * ProbabilityTheory.gammaPDFReal m m x) -
        (2 * c) * ∫ x in Ioi υ, x * ProbabilityTheory.gammaPDFReal m m x) +
        c ^ 2 * ∫ x in Ioi υ, ProbabilityTheory.gammaPDFReal m m x := by
    have hpoint : (fun x : ℝ ↦ (x - c) ^ 2 * ProbabilityTheory.gammaPDFReal m m x) =
        fun x : ℝ ↦ (x ^ 2 * ProbabilityTheory.gammaPDFReal m m x -
          (2 * c) * (x * ProbabilityTheory.gammaPDFReal m m x)) +
          c ^ 2 * ProbabilityTheory.gammaPDFReal m m x := by ext x; ring
    rw [hpoint, integral_add (hint2.fun_sub (hint1.const_mul (2 * c))) (hint0.const_mul (c ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, integral_const_mul]
  rw [h123] at hnonneg
  have hI0 := integral_Ioi_gammaPDFReal_thresholdUpsilon hm hL hLN
  have hI1 : ∫ x in Ioi υ, x * ProbabilityTheory.gammaPDFReal m m x =
      ((L : ℝ) / (N : ℝ)) * c := by
    dsimp [υ, c]; rw [asymptoticMean_eq_integral hm hL hLN]; field_simp [hL'.ne', hN'.ne']
  rw [asymptoticTailVar_eq_integral hm hL hLN]
  dsimp [υ, c] at hI0 hI1 hnonneg ⊢
  rw [hI0, hI1] at hnonneg
  have halg : ((N : ℝ) / (L : ℝ)) *
      ((∫ x in Ioi (thresholdUpsilon m L N), x ^ 2 * ProbabilityTheory.gammaPDFReal m m x) -
        2 * (asymptoticMean m L N / (L : ℝ)) *
          ((L : ℝ) / (N : ℝ) * (asymptoticMean m L N / (L : ℝ))) +
        (asymptoticMean m L N / (L : ℝ)) ^ 2 * ((L : ℝ) / (N : ℝ))) =
      (N : ℝ) / (L : ℝ) *
        (∫ x in Ioi (thresholdUpsilon m L N), x ^ 2 * ProbabilityTheory.gammaPDFReal m m x) -
        asymptoticMean m L N ^ 2 / (L : ℝ) ^ 2 := by field_simp [hL'.ne', hN'.ne']; ring
  linarith

/-- The asymptotic variance parameter
$\sigma^2 = L \left(\bar{\sigma}^2 + (\upsilon - \mu / L)^2 (1 - L / N)\right)$ in terms of
`thresholdUpsilon m L N`, `asymptoticMean m L N`, and `asymptoticTailVar m L N`. -/
def asymptoticVar (m : ℝ) (L N : ℕ) : ℝ :=
  (L : ℝ) * (asymptoticTailVar m L N +
    (thresholdUpsilon m L N - asymptoticMean m L N / (L : ℝ)) ^ 2 * (1 - (L : ℝ) / (N : ℝ)))

/-- Unfolding lemma for `asymptoticVar`. -/
theorem asymptoticVar_def (m : ℝ) (L N : ℕ) :
    asymptoticVar m L N = (L : ℝ) * (asymptoticTailVar m L N +
      (thresholdUpsilon m L N - asymptoticMean m L N / (L : ℝ)) ^ 2 *
        (1 - (L : ℝ) / (N : ℝ))) := by rfl

/-- Strict positivity of `asymptoticVar m L N` for `0 < m` and `0 < L < N`. -/
theorem asymptoticVar_pos {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L) (hLN : L < N) :
    0 < asymptoticVar m L N := by
  rw [asymptoticVar_def]
  refine mul_pos (Nat.cast_pos.2 hL) (add_pos_of_nonneg_of_pos
    (asymptoticTailVar_nonneg hm hL hLN) ?_)
  exact mul_pos (sq_pos_of_ne_zero
    (sub_ne_zero.2 (thresholdUpsilon_lt_asymptoticMean_div hm hL hLN).ne))
    (one_sub_div_mem_Ioo hL hLN).1

/-! ### Section 3: Appendix Asymptotic Limits (Eqs. (24)–(25), Eqs. (19)–(20)) -/

/-- For fixed `0 < m` and `0 < L`, `thresholdUpsilon m L N → +∞` as `N → ∞`. -/
theorem tendsto_thresholdUpsilon_atTop {m : ℝ} {L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ thresholdUpsilon m L N) atTop atTop := by
  have hdiv : Tendsto (fun N : ℕ ↦ (L : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (L : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ ↦ 1 - (L : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have hlt : Tendsto (fun N : ℕ ↦ 1 - (L : ℝ) / (N : ℝ)) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 <| by
      filter_upwards [eventually_gt_atTop L] with N hLN; exact (one_sub_div_mem_Ioo hL hLN).2
  exact ((TauCeti.tendsto_inverseRegularizedGamma_nhdsLT_one hm).comp hlt).atTop_div_const hm

/-- Tail-density-to-probability ratio limit for `υ = thresholdUpsilon m L N` (`0 < m`, `0 < L`):
`((m * υ) ^ (m - 1) / (Γ(m) * exp (m * υ))) / (L / N) → 1` as `N → ∞`. -/
theorem tendsto_asymptotic_analysis_basic {m : ℝ} {L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ ((m * thresholdUpsilon m L N) ^ (m - 1) /
      (Real.Gamma m * Real.exp (m * thresholdUpsilon m L N))) / ((L : ℝ) / (N : ℝ)))
      atTop (𝓝 1) := by
  have hy : Tendsto (fun N : ℕ ↦ m * thresholdUpsilon m L N) atTop atTop :=
    (tendsto_thresholdUpsilon_atTop hm hL).const_mul_atTop hm
  have hQ := (tendsto_regularizedUpperGamma_div_atTop hm).comp hy
  have hQ_inv : Tendsto (fun N : ℕ ↦ (Real.regularizedUpperGamma m (m * thresholdUpsilon m L N) /
      ((m * thresholdUpsilon m L N) ^ (m - 1) *
        Real.exp (-(m * thresholdUpsilon m L N)) / Real.Gamma m))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, inv_one] using hQ.inv₀ one_ne_zero
  refine hQ_inv.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  rw [regularizedUpperGamma_mul_thresholdUpsilon hm hL hLN, Real.exp_neg, inv_div]
  congr 1; ring

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa only [pow_one, one_mul, add_zero] using
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- First-order logarithmic growth of the scaled threshold: for fixed `0 < m` and `0 < L`,
`m * thresholdUpsilon m L N / log N → 1` as `N → ∞`. -/
theorem tendsto_mul_thresholdUpsilon_div_log {m : ℝ} {L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ m * thresholdUpsilon m L N / Real.log (N : ℝ)) atTop (𝓝 1) := by
  let y : ℕ → ℝ := fun N ↦ m * thresholdUpsilon m L N
  let A : ℕ → ℝ := fun N ↦
    ((y N) ^ (m - 1) / (Real.Gamma m * Real.exp (y N))) / ((L : ℝ) / (N : ℝ))
  have hy : Tendsto y atTop atTop := (tendsto_thresholdUpsilon_atTop hm hL).const_mul_atTop hm
  have hA : Tendsto A atTop (𝓝 1) := tendsto_asymptotic_analysis_basic hm hL
  have hlogA : Tendsto (fun N : ℕ ↦ Real.log (A N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hA
  have h1 : Tendsto (fun N : ℕ ↦ Real.log (A N) / y N) atTop (𝓝 0) := hlogA.div_atTop hy
  have h2 : Tendsto (fun N : ℕ ↦ (m - 1) * (Real.log (y N) / y N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := m - 1)).mul (tendsto_log_div_self_atTop.comp hy)
  have h3 : Tendsto
      (fun N : ℕ ↦ (Real.log (Real.Gamma m) + Real.log (L : ℝ)) / y N) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log (Real.Gamma m) + Real.log (L : ℝ))).div_atTop hy
  have hcomb : Tendsto (fun N : ℕ ↦ 1 + Real.log (A N) / y N - (m - 1) * (Real.log (y N) / y N) +
      (Real.log (Real.Gamma m) + Real.log (L : ℝ)) / y N) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h1).sub h2).add h3
  have hlogN_div_y : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / y N) atTop (𝓝 1) := by
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop L] with N hLN
    have hyN : 0 < y N := mul_pos hm (thresholdUpsilon_pos hm hL hLN)
    have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (hL.trans hLN)
    have hG : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
    have hlog_eq : Real.log (A N) = (m - 1) * Real.log (y N) - Real.log (Real.Gamma m) - y N -
        Real.log (L : ℝ) + Real.log (N : ℝ) := by
      dsimp [A]
      rw [Real.log_div (div_pos (Real.rpow_pos_of_pos hyN _) (mul_pos hG (Real.exp_pos _))).ne'
          (div_pos hL' hN').ne',
        Real.log_div (Real.rpow_pos_of_pos hyN _).ne' (mul_pos hG (Real.exp_pos _)).ne',
        Real.log_mul hG.ne' (Real.exp_pos _).ne', Real.log_div hL'.ne' hN'.ne',
        Real.log_rpow hyN, Real.log_exp]; ring
    rw [hlog_eq]; field_simp [hyN.ne']; ring
  simpa only [inv_div, inv_one] using hlogN_div_y.inv₀ one_ne_zero

/-- First-order logarithmic growth of the quantile threshold: for fixed `0 < m` and `0 < L`,
`thresholdUpsilon m L N / (m⁻¹ * log N) → 1` as `N → ∞`. -/
theorem tendsto_thresholdUpsilon_div_log {m : ℝ} {L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ thresholdUpsilon m L N / (m⁻¹ * Real.log (N : ℝ))) atTop (𝓝 1) := by
  refine (tendsto_mul_thresholdUpsilon_div_log hm hL).congr fun N ↦ ?_
  rw [← div_div, div_inv_eq_mul, mul_comm (thresholdUpsilon m L N) m]

/-- Leading-order asymptotic equivalence between `asymptoticMean` and `L * thresholdUpsilon`:
for fixed `0 < m` and `0 < L`, `asymptoticMean m L N / (L * thresholdUpsilon m L N) → 1` as
`N → ∞`. -/
theorem tendsto_asymptoticMean_div_mul_thresholdUpsilon {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticMean m L N / ((L : ℝ) * thresholdUpsilon m L N))
      atTop (𝓝 1) := by
  have h0 : Tendsto (fun N : ℕ ↦ 1 / thresholdUpsilon m L N) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_thresholdUpsilon_atTop hm hL)
  have hsum : Tendsto (fun N : ℕ ↦ 1 / thresholdUpsilon m L N +
      (((m * thresholdUpsilon m L N) ^ (m - 1) /
        (Real.Gamma m * Real.exp (m * thresholdUpsilon m L N))) / ((L : ℝ) / (N : ℝ))))
      atTop (𝓝 1) := by
    simpa only [zero_add] using h0.add (tendsto_asymptotic_analysis_basic hm hL)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hυ : 0 < thresholdUpsilon m L N := thresholdUpsilon_pos hm hL hLN
  have hy : 0 < m * thresholdUpsilon m L N := mul_pos hm hυ
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL.trans hLN).ne'
  have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hdiv : asymptoticMean m L N / ((L : ℝ) * thresholdUpsilon m L N) =
      (asymptoticMean m L N / (L : ℝ)) / thresholdUpsilon m L N := by rw [div_div]
  rw [hdiv, asymptoticMean_div_eq hm hL hLN,
    upperIncompleteGamma_mul_thresholdUpsilon hm hL hLN,
    Real.rpow_sub_one hy.ne' m, Real.exp_neg]
  field_simp [hm.ne', hυ.ne', hL', hN', hG]

/-- Logarithmic scaling of the asymptotic mean $\mu_k$:
for fixed `0 < m` and `0 < L`, `asymptoticMean m L N / ((L / m) * log N) → 1` as `N → ∞`. -/
theorem tendsto_asymptoticMean_div_log {m : ℝ} {L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticMean m L N / ((L : ℝ) / m * Real.log (N : ℝ)))
      atTop (𝓝 1) := by
  have hmul := (tendsto_asymptoticMean_div_mul_thresholdUpsilon hm hL).mul
    (tendsto_thresholdUpsilon_div_log hm hL)
  rw [mul_one] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hυ : thresholdUpsilon m L N ≠ 0 := (thresholdUpsilon_pos hm hL hLN).ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  field_simp [hm.ne', hυ, hL']

/-- For fixed `0 < m` and `0 < L`, `asymptoticMean m L N → +∞` as `N → ∞`. -/
theorem tendsto_asymptoticMean_atTop {m : ℝ} {L : ℕ} (hm : 0 < m) (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticMean m L N) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_thresholdUpsilon_atTop hm hL).const_mul_atTop (Nat.cast_pos.2 hL))
  filter_upwards [eventually_gt_atTop L] with N hLN
  exact (le_div_iff₀' (Nat.cast_pos.2 hL)).1 (thresholdUpsilon_lt_asymptoticMean_div hm hL hLN).le

/-- Relative gap between `asymptoticMean m L N / L` and `thresholdUpsilon m L N` vanishes:
`(thresholdUpsilon m L N - asymptoticMean m L N / L) / thresholdUpsilon m L N → 0` as `N → ∞`. -/
theorem tendsto_thresholdUpsilon_sub_asymptoticMean_div {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦
      (thresholdUpsilon m L N - asymptoticMean m L N / (L : ℝ)) / thresholdUpsilon m L N)
      atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ ↦ 1 - asymptoticMean m L N / ((L : ℝ) * thresholdUpsilon m L N))
      atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_asymptoticMean_div_mul_thresholdUpsilon hm hL)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hυ : thresholdUpsilon m L N ≠ 0 := (thresholdUpsilon_pos hm hL hLN).ne'
  rw [sub_div, div_self hυ, div_div]

/-- Normalized conditional tail variance `asymptoticTailVar m L N / (thresholdUpsilon m L N) ^ 2`
tends to `0` as `N → ∞`. -/
theorem tendsto_asymptoticTailVar_div_sq_thresholdUpsilon {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticTailVar m L N / (thresholdUpsilon m L N) ^ 2)
      atTop (𝓝 0) := by
  let υ : ℕ → ℝ := fun N ↦ thresholdUpsilon m L N
  let Q : ℕ → ℝ := fun N ↦
    ((m * υ N) ^ (m - 1) / (Real.Gamma m * Real.exp (m * υ N))) / ((L : ℝ) / (N : ℝ))
  have hυ : Tendsto υ atTop atTop := tendsto_thresholdUpsilon_atTop hm hL
  have hQ : Tendsto Q atTop (𝓝 1) := tendsto_asymptotic_analysis_basic hm hL
  have hυ_sq : Tendsto (fun N : ℕ ↦ m * (υ N) ^ 2) atTop atTop :=
    ((hυ.atTop_mul_atTop₀ hυ).const_mul_atTop hm).congr fun N ↦ by ring
  have hinv2 : Tendsto (fun N : ℕ ↦ (m + 1) / (m * (υ N) ^ 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := m + 1)).div_atTop hυ_sq
  have hinv3 : Tendsto (fun N : ℕ ↦ (m + 1) / (m * υ N)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := m + 1)).div_atTop (hυ.const_mul_atTop hm)
  have hterm1 : Tendsto
      (fun N : ℕ ↦ (m + 1) / (m * (υ N) ^ 2) + ((m + 1) / (m * υ N) + 1) * Q N)
      atTop (𝓝 1) := by
    simpa using hinv2.add ((hinv3.add (tendsto_const_nhds (x := (1 : ℝ)))).mul hQ)
  have hterm2 : Tendsto
      (fun N : ℕ ↦ (asymptoticMean m L N / ((L : ℝ) * υ N)) ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using (tendsto_asymptoticMean_div_mul_thresholdUpsilon hm hL).pow 2
  have hdiff : Tendsto
      (fun N : ℕ ↦ ((m + 1) / (m * (υ N) ^ 2) + ((m + 1) / (m * υ N) + 1) * Q N) -
        (asymptoticMean m L N / ((L : ℝ) * υ N)) ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self] using hterm1.sub hterm2
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hυN : 0 < thresholdUpsilon m L N := thresholdUpsilon_pos hm hL hLN
  have hyN : 0 < m * thresholdUpsilon m L N := mul_pos hm hυN
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL.trans hLN).ne'
  have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  dsimp [υ, Q]
  rw [asymptoticTailVar_def, upperIncompleteGamma_add_two_of_pos_right m hyN,
    upperIncompleteGamma_mul_thresholdUpsilon hm hL hLN,
    Real.rpow_sub_one hyN.ne' m, Real.exp_neg]
  field_simp [hm.ne', hυN.ne', hL', hN', hG]

/-- Vanishing of the variance relative to `(L * thresholdUpsilon) ^ 2`: for fixed `0 < m` and
`0 < L`, `asymptoticVar m L N / (L ^ 2 * (thresholdUpsilon m L N) ^ 2) → 0` as `N → ∞`. -/
theorem tendsto_asymptoticVar_div_sq_thresholdUpsilon {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticVar m L N / ((L : ℝ) ^ 2 * (thresholdUpsilon m L N) ^ 2))
      atTop (𝓝 0) := by
  have h1 := tendsto_asymptoticTailVar_div_sq_thresholdUpsilon hm hL
  have h2 : Tendsto (fun N : ℕ ↦ ((thresholdUpsilon m L N - asymptoticMean m L N / (L : ℝ)) /
      thresholdUpsilon m L N) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_thresholdUpsilon_sub_asymptoticMean_div hm hL).pow 2
  have h3 : Tendsto (fun N : ℕ ↦ 1 - (L : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (L : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hcomb : Tendsto (fun N : ℕ ↦ (1 / (L : ℝ)) *
      (asymptoticTailVar m L N / (thresholdUpsilon m L N) ^ 2 +
        ((thresholdUpsilon m L N - asymptoticMean m L N / (L : ℝ)) /
          thresholdUpsilon m L N) ^ 2 * (1 - (L : ℝ) / (N : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 1 / (L : ℝ))).mul (h1.add (h2.mul h3))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hυ : thresholdUpsilon m L N ≠ 0 := (thresholdUpsilon_pos hm hL hLN).ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  rw [asymptoticVar_def]; field_simp [hυ, hL']

/-- Vanishing of the variance-to-mean-squared ratio: for fixed `0 < m` and `0 < L`,
`asymptoticVar m L N / (asymptoticMean m L N) ^ 2 → 0` as `N → ∞`. -/
theorem tendsto_asymptoticVar_div_sq_asymptoticMean {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticVar m L N / (asymptoticMean m L N) ^ 2) atTop (𝓝 0) := by
  have h1 := tendsto_asymptoticVar_div_sq_thresholdUpsilon hm hL
  have h2 : Tendsto
      (fun N : ℕ ↦ ((asymptoticMean m L N / ((L : ℝ) * thresholdUpsilon m L N)) ^ 2)⁻¹)
      atTop (𝓝 1) := by
    simpa using ((tendsto_asymptoticMean_div_mul_thresholdUpsilon hm hL).pow 2).inv₀
      (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hmul := h1.mul h2; rw [zero_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hυ : thresholdUpsilon m L N ≠ 0 := (thresholdUpsilon_pos hm hL hLN).ne'
  have hμ : asymptoticMean m L N ≠ 0 := (asymptoticMean_pos hm hL hLN).ne'
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  field_simp [hυ, hμ, hL']

/-- Two-term asymptotic limit of the threshold gap `μ_k / L - υ_k`: for every `0 < m` and `0 < L`,
`asymptoticMean m L N / L - thresholdUpsilon m L N → m⁻¹` as `N → ∞`. -/
theorem tendsto_asymptoticMean_div_sub_thresholdUpsilon {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticMean m L N / (L : ℝ) - thresholdUpsilon m L N)
      atTop (𝓝 m⁻¹) := by
  let y : ℕ → ℝ := fun N ↦ m * thresholdUpsilon m L N
  let E : ℕ → ℝ := fun N ↦
    Real.upperIncompleteGamma m (y N) / ((y N) ^ (m - 1) * Real.exp (-(y N)))
  have hy : Tendsto y atTop atTop := (tendsto_thresholdUpsilon_atTop hm hL).const_mul_atTop hm
  have hE : Tendsto E atTop (𝓝 1) :=
    (tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop m).comp hy
  have hrem : Tendsto (fun N : ℕ ↦ y N * (E N - 1)) atTop (𝓝 (m - 1)) :=
    (tendsto_mul_upperIncompleteGamma_div_sub_one m).comp hy
  have hlim : Tendsto (fun N : ℕ ↦ 1 - m⁻¹ * (y N * (E N - 1)) / E N) atTop (𝓝 m⁻¹) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := m⁻¹)).mul hrem).div hE one_ne_zero)
    rwa [show (1 - m⁻¹ * (m - 1) / 1 : ℝ) = m⁻¹ by field_simp [hm.ne']; ring] at h1
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hyN : 0 < y N := mul_pos hm (thresholdUpsilon_pos hm hL hLN)
  have hU : Real.upperIncompleteGamma m (y N) ≠ 0 :=
    (Real.upperIncompleteGamma_pos_of_pos_right hyN).ne'
  have hy1 : (y N) ^ (m - 1) ≠ 0 := (Real.rpow_pos_of_pos hyN _).ne'
  have hexp : Real.exp (-(y N)) ≠ 0 := (Real.exp_pos _).ne'
  have hpow : (y N) ^ m = y N * (y N) ^ (m - 1) := by
    rw [Real.rpow_sub_one hyN.ne' m, mul_div_cancel₀ _ hyN.ne']
  have hmυ : m * thresholdUpsilon m L N = y N := rfl
  have hy_eq : thresholdUpsilon m L N = y N / m := by dsimp only [y]; field_simp [hm.ne']
  rw [asymptoticMean_div_eq hm hL hLN, hmυ, hy_eq]
  dsimp only [E]; rw [hpow]; field_simp [hm.ne', hU, hy1, hexp]; ring

/-- Two-term asymptotic limit for `asymptoticVar` relative to `thresholdUpsilon`:
for every `0 < m` and `0 < L`, `asymptoticVar m L N / thresholdUpsilon m L N → 0` as `N → ∞`. -/
theorem tendsto_asymptoticVar_div_thresholdUpsilon_zero {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticVar m L N / thresholdUpsilon m L N) atTop (𝓝 0) := by
  let y : ℕ → ℝ := fun N ↦ m * thresholdUpsilon m L N
  let E : ℕ → ℝ := fun N ↦
    Real.upperIncompleteGamma m (y N) / ((y N) ^ (m - 1) * Real.exp (-(y N)))
  have hυ : Tendsto (fun N : ℕ ↦ thresholdUpsilon m L N) atTop atTop :=
    tendsto_thresholdUpsilon_atTop hm hL
  have hy : Tendsto y atTop atTop := hυ.const_mul_atTop hm
  have hE : Tendsto E atTop (𝓝 1) :=
    (tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop m).comp hy
  have hrem : Tendsto (fun N : ℕ ↦ y N * (E N - 1)) atTop (𝓝 (m - 1)) :=
    (tendsto_mul_upperIncompleteGamma_div_sub_one m).comp hy
  have htail_lim : Tendsto
      (fun N : ℕ ↦ 1 / y N + ((1 - m) / m) * (E N)⁻¹ + m⁻¹ * (y N * (E N - 1)) / (E N) ^ 2)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ ↦ ((1 - m) / m) * (E N)⁻¹) atTop (𝓝 ((1 - m) / m)) := by
      simpa only [inv_one, mul_one] using
        (tendsto_const_nhds (x := (1 - m) / m)).mul (hE.inv₀ one_ne_zero)
    have hadd := (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hy).add h2).add
      (((tendsto_const_nhds (x := m⁻¹)).mul hrem).div (hE.pow 2) (by norm_num))
    rwa [show (0 + (1 - m) / m + m⁻¹ * (m - 1) / 1 ^ 2 : ℝ) = 0 by
      field_simp [hm.ne']; ring] at hadd
  have htail : Tendsto (fun N : ℕ ↦ asymptoticTailVar m L N / thresholdUpsilon m L N)
      atTop (𝓝 0) := by
    refine htail_lim.congr' ?_
    filter_upwards [eventually_gt_atTop L] with N hLN
    have hyN : 0 < y N := mul_pos hm (thresholdUpsilon_pos hm hL hLN)
    have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hL.trans hLN).ne'
    have hG : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
    have hU : 0 < Real.upperIncompleteGamma m (y N) :=
      Real.upperIncompleteGamma_pos_of_pos_right hyN
    have hy1 : (y N) ^ (m - 1) ≠ 0 := (Real.rpow_pos_of_pos hyN _).ne'
    have hexp : Real.exp (-(y N)) ≠ 0 := (Real.exp_pos _).ne'
    have hEN : E N ≠ 0 := (div_pos hU (mul_pos (Real.rpow_pos_of_pos hyN _) (Real.exp_pos _))).ne'
    have hU_eq : Real.upperIncompleteGamma m (y N) =
        E N * ((y N) ^ (m - 1) * Real.exp (-(y N))) := by
      dsimp only [E]; exact (div_mul_cancel₀ _ (mul_ne_zero hy1 hexp)).symm
    have hN_eq : (N : ℝ) / ((L : ℝ) * m ^ 2 * Real.Gamma m) =
        1 / (m ^ 2 * Real.upperIncompleteGamma m (y N)) := by
      have hUG := upperIncompleteGamma_mul_thresholdUpsilon hm hL hLN
      change Real.upperIncompleteGamma m (y N) = (L : ℝ) / (N : ℝ) * Real.Gamma m at hUG
      rw [hUG]; field_simp [hm.ne', hL', hN', hG]
    have hpow : (y N) ^ m = y N * (y N) ^ (m - 1) := by
      rw [Real.rpow_sub_one hyN.ne' m, mul_div_cancel₀ _ hyN.ne']
    have hy_def : m * thresholdUpsilon m L N = y N := rfl
    rw [asymptoticTailVar_def, ← div_pow, asymptoticMean_div_eq hm hL hLN, hy_def,
      upperIncompleteGamma_add_two_of_pos_right m hyN, hN_eq, hU_eq, hpow,
      show thresholdUpsilon m L N = y N / m by dsimp only [y]; field_simp [hm.ne']]
    field_simp [hm.ne', hyN.ne', hEN, hy1, hexp]; ring
  have hgap : Tendsto (fun N : ℕ ↦
      ((thresholdUpsilon m L N - asymptoticMean m L N / (L : ℝ)) ^ 2 * (1 - (L : ℝ) / (N : ℝ))) /
        thresholdUpsilon m L N) atTop (𝓝 0) := by
    have h1sub : Tendsto (fun N : ℕ ↦ 1 - (L : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (L : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine (((tendsto_asymptoticMean_div_sub_thresholdUpsilon hm hL).pow 2).mul h1sub).div_atTop
      hυ |>.congr fun N ↦ ?_
    rw [sub_sq_comm]
  have htot := (tendsto_const_nhds (x := (L : ℝ))).mul (htail.add hgap)
  rw [add_zero, mul_zero] at htot
  exact htot.congr fun N ↦ by rw [asymptoticVar_def]; ring

/-- Two-term asymptotic limit for `asymptoticVar` relative to `asymptoticMean`:
for every `0 < m` and `0 < L`, `asymptoticVar m L N / asymptoticMean m L N → 0` as `N → ∞`. -/
theorem tendsto_asymptoticVar_div_asymptoticMean_zero {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ asymptoticVar m L N / asymptoticMean m L N) atTop (𝓝 0) := by
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hdiv := (tendsto_asymptoticVar_div_thresholdUpsilon_zero hm hL).div
    ((tendsto_asymptoticMean_div_mul_thresholdUpsilon hm hL).mul_const (L : ℝ)) (by simp [hL'])
  rw [zero_div] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop L] with N hLN
  have hυ : thresholdUpsilon m L N ≠ 0 := (thresholdUpsilon_pos hm hL hLN).ne'
  have hμ : asymptoticMean m L N ≠ 0 := (asymptoticMean_pos hm hL hLN).ne'
  change (asymptoticVar m L N / thresholdUpsilon m L N) /
      ((asymptoticMean m L N / ((L : ℝ) * thresholdUpsilon m L N)) * (L : ℝ)) =
    asymptoticVar m L N / asymptoticMean m L N
  field_simp [hυ, hμ, hL']

/-- Gaussian tail probability vanishing limit: for fixed `0 < m` and `0 < L`,
`(1 + erf (-(asymptoticMean m L N) ^ 2 / asymptoticVar m L N)) / 2 → 0` as `N → ∞`. -/
theorem tendsto_erf_neg_sq_asymptoticMean_div_asymptoticVar {m : ℝ} {L : ℕ} (hm : 0 < m)
    (hL : 0 < L) :
    Tendsto
      (fun N : ℕ ↦ (1 + Real.erf (-(asymptoticMean m L N) ^ 2 / asymptoticVar m L N)) / 2)
      atTop (𝓝 0) := by
  have hpos : Tendsto
      (fun N : ℕ ↦ asymptoticVar m L N / (asymptoticMean m L N) ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_asymptoticVar_div_sq_asymptoticMean hm hL) <| by
        filter_upwards [eventually_gt_atTop L] with N hLN
        exact div_pos (asymptoticVar_pos hm hL hLN) (sq_pos_of_pos (asymptoticMean_pos hm hL hLN))
  have hatBot : Tendsto
      (fun N : ℕ ↦ -(asymptoticMean m L N) ^ 2 / asymptoticVar m L N) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (hpos.inv_tendsto_nhdsGT_zero.congr fun N ↦ inv_div _ _)).congr
      fun N ↦ (neg_div _ _).symm
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
    (TauCeti.Real.tendsto_erf_atBot.comp hatBot)).div_const 2

/-! ### Section 4: Lemma 1 Formulas, Counterexample, and Repaired CLT -/

/-- Stigler upper-tail mean formula $N \int_{\upsilon}^{\infty} x \, d\mu(x)$ for quantile
threshold `υ`, sample size `N`, and measure `μ`. -/
def stiglerMean (υ : ℝ) (N : ℕ) (μ : Measure ℝ) : ℝ := (N : ℝ) * ∫ x in Ioi υ, x ∂μ

/-- Unfolding lemma for `stiglerMean`. -/
theorem stiglerMean_def (υ : ℝ) (N : ℕ) (μ : Measure ℝ) :
    stiglerMean υ N μ = (N : ℝ) * ∫ x in Ioi υ, x ∂μ := by rfl

/-- Stigler conditional tail-variance formula
$\frac{N}{L} \int_{\upsilon}^{\infty} x^2 \, d\mu(x) - \frac{\mu_y^2}{L^2}$, where
$\mu_y = \mathrm{stiglerMean}\ \upsilon\ N\ \mu$ for threshold `υ`, count `L`, and size `N`. -/
def stiglerTailVar (υ : ℝ) (L N : ℕ) (μ : Measure ℝ) : ℝ :=
  ((N : ℝ) / (L : ℝ)) * (∫ x in Ioi υ, x ^ 2 ∂μ) - (stiglerMean υ N μ) ^ 2 / (L : ℝ) ^ 2

/-- Unfolding lemma for `stiglerTailVar`. -/
theorem stiglerTailVar_def (υ : ℝ) (L N : ℕ) (μ : Measure ℝ) :
    stiglerTailVar υ L N μ =
      ((N : ℝ) / (L : ℝ)) * (∫ x in Ioi υ, x ^ 2 ∂μ) -
        (stiglerMean υ N μ) ^ 2 / (L : ℝ) ^ 2 := by rfl

/-- Stigler total variance formula
$L \left(\sigma^2 + (\upsilon - \mu_y / L)^2 (1 - L / N)\right)$ for threshold `υ`, count `L`,
size `N`, and measure `μ`, with `σ² = stiglerTailVar υ L N μ` and `μ_y = stiglerMean υ N μ`. -/
def stiglerVar (υ : ℝ) (L N : ℕ) (μ : Measure ℝ) : ℝ :=
  (L : ℝ) * (stiglerTailVar υ L N μ +
    (υ - stiglerMean υ N μ / (L : ℝ)) ^ 2 * (1 - (L : ℝ) / (N : ℝ)))

/-- Unfolding lemma for `stiglerVar`. -/
theorem stiglerVar_def (υ : ℝ) (L N : ℕ) (μ : Measure ℝ) :
    stiglerVar υ L N μ = (L : ℝ) * (stiglerTailVar υ L N μ +
      (υ - stiglerMean υ N μ / (L : ℝ)) ^ 2 * (1 - (L : ℝ) / (N : ℝ))) := by rfl

/-- For `0 < m` and `0 < L < N`, specializing `stiglerMean` to `gammaMeasure m m` at
`thresholdUpsilon m L N` recovers `asymptoticMean m L N`. -/
theorem stiglerMean_gammaMeasure_eq_asymptoticMean {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hLN : L < N) :
    stiglerMean (thresholdUpsilon m L N) N (ProbabilityTheory.gammaMeasure m m) =
      asymptoticMean m L N := by
  rw [stiglerMean_def, asymptoticMean_eq_integral hm hL hLN,
    ← integral_indicator measurableSet_Ioi, TauCeti.Probability.integral_gammaMeasure_eq hm hm,
    ← integral_indicator measurableSet_Ioi]
  congr 2; ext x
  by_cases hx : x ∈ Ioi (thresholdUpsilon m L N) <;> simp [hx, smul_eq_mul, mul_comm]

/-- For `0 < m` and `0 < L < N`, specializing `stiglerTailVar` to `gammaMeasure m m` at
`thresholdUpsilon m L N` recovers `asymptoticTailVar m L N`. -/
theorem stiglerTailVar_gammaMeasure_eq_asymptoticTailVar {m : ℝ} {L N : ℕ} (hm : 0 < m)
    (hL : 0 < L) (hLN : L < N) :
    stiglerTailVar (thresholdUpsilon m L N) L N (ProbabilityTheory.gammaMeasure m m) =
      asymptoticTailVar m L N := by
  rw [stiglerTailVar_def, stiglerMean_gammaMeasure_eq_asymptoticMean hm hL hLN,
    asymptoticTailVar_eq_integral hm hL hLN, ← integral_indicator measurableSet_Ioi,
    TauCeti.Probability.integral_gammaMeasure_eq hm hm, ← integral_indicator measurableSet_Ioi]
  congr 3; ext x
  by_cases hx : x ∈ Ioi (thresholdUpsilon m L N) <;> simp [hx, smul_eq_mul, mul_comm]

/-- For `0 < m` and `0 < L < N`, specializing `stiglerVar` to `gammaMeasure m m` at
`thresholdUpsilon m L N` recovers `asymptoticVar m L N`. -/
theorem stiglerVar_gammaMeasure_eq_asymptoticVar {m : ℝ} {L N : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hLN : L < N) :
    stiglerVar (thresholdUpsilon m L N) L N (ProbabilityTheory.gammaMeasure m m) =
      asymptoticVar m L N := by
  rw [stiglerVar_def, stiglerTailVar_gammaMeasure_eq_asymptoticTailVar hm hL hLN,
    stiglerMean_gammaMeasure_eq_asymptoticMean hm hL hLN, asymptoticVar_def]

/-- Closed-form evaluation of `thresholdUpsilon 1 1 N = log N` for Rayleigh fading (`m = 1`,
`L = 1`, `1 < N`). -/
theorem thresholdUpsilon_one_one {N : ℕ} (hN : 1 < N) :
    thresholdUpsilon 1 1 N = Real.log (N : ℝ) := by
  rw [thresholdUpsilon_def, div_one,
    TauCeti.inverseRegularizedGamma_one (one_sub_div_mem_Ioo zero_lt_one hN),
    Nat.cast_one, sub_sub_cancel, one_div, Real.log_inv, neg_neg]

/-- Closed-form evaluation of `asymptoticMean 1 1 N = log N + 1` for Rayleigh fading (`m = 1`,
`L = 1`, `1 < N`). -/
theorem asymptoticMean_one_one {N : ℕ} (hN : 1 < N) :
    asymptoticMean 1 1 N = Real.log (N : ℝ) + 1 := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hdiv := asymptoticMean_div_eq zero_lt_one zero_lt_one hN
  rw [Nat.cast_one, div_one, thresholdUpsilon_one_one hN, one_mul, Real.rpow_one,
    Real.upperIncompleteGamma_one_left hlog_pos.le, one_mul] at hdiv
  rw [hdiv, mul_div_cancel_right₀ _ (Real.exp_pos _).ne', add_comm]

/-- Closed-form evaluation of `asymptoticTailVar 1 1 N = 1` for Rayleigh fading (`m = 1`,
`L = 1`, `1 < N`). -/
theorem asymptoticTailVar_one_one {N : ℕ} (hN : 1 < N) : asymptoticTailVar 1 1 N = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hN)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  rw [asymptoticTailVar_def, asymptoticMean_one_one hN, thresholdUpsilon_one_one hN, one_mul,
    upperIncompleteGamma_add_two_of_pos_right 1 hlog_pos,
    Real.upperIncompleteGamma_one_left hlog_pos.le, Real.rpow_one, Real.Gamma_one,
    Nat.cast_one, Real.exp_neg, Real.exp_log hN_pos]
  field_simp [hN_pos.ne']; ring

/-- Closed-form evaluation of `asymptoticVar 1 1 N = 2 - 1 / N` for Rayleigh fading (`m = 1`,
`L = 1`, `1 < N`). -/
theorem asymptoticVar_one_one {N : ℕ} (hN : 1 < N) : asymptoticVar 1 1 N = 2 - 1 / (N : ℝ) := by
  rw [asymptoticVar_def, asymptoticTailVar_one_one hN, thresholdUpsilon_one_one hN,
    asymptoticMean_one_one hN, Nat.cast_one, div_one]; ring

private lemma tendsto_one_sub_exp_neg_one_div_pow :
    Tendsto (fun N : ℕ ↦ (1 - Real.exp (-1) / (N : ℝ)) ^ N)
      atTop (𝓝 (Real.exp (-Real.exp (-1)))) := by
  let c : ℝ := -Real.exp (-1)
  have hc_ne : c ≠ 0 := neg_ne_zero.2 (Real.exp_pos (-1)).ne'
  have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt Real.log 1 (1 + 0) := by simpa using Real.hasDerivAt_log one_ne_zero
    simpa only [Function.comp_def, one_mul] using h2.comp (0 : ℝ) h1
  have hslope := hderiv.tendsto_slope_zero
  simp only [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul] at hslope
  have ht0 : Tendsto (fun N : ℕ ↦ c / (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop
  have ht_ne : Tendsto (fun N : ℕ ↦ c / (N : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 <| by
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact div_ne_zero hc_ne (Nat.cast_ne_zero.2 hN.ne')
  have hmul : Tendsto (fun N : ℕ ↦ c * ((c / (N : ℝ))⁻¹ * Real.log (1 + c / (N : ℝ))))
      atTop (𝓝 c) := by
    simpa only [Function.comp_def, mul_one] using
      (tendsto_const_nhds (x := c)).mul (hslope.comp ht_ne)
  refine ((Real.continuous_exp.tendsto c).comp hmul).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hN)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hexp_lt1 : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]
    exact inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hdiv_lt1 : Real.exp (-1) / (N : ℝ) < 1 :=
    (div_lt_one hN_pos).2 (hexp_lt1.trans hN_gt1)
  have hbase_pos : 0 < 1 + c / (N : ℝ) := by dsimp [c]; rw [neg_div]; linarith
  dsimp only [Function.comp_def]
  have halg : c * ((c / (N : ℝ))⁻¹ * Real.log (1 + c / (N : ℝ))) =
      Real.log (1 + c / (N : ℝ)) * (N : ℝ) := by field_simp [hc_ne, hN_pos.ne']
  rw [halg, ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]
  dsimp [c]; rw [sub_eq_add_neg, neg_div]

/-- For `F = ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1)` and every `α ∈ Ioo 0 1`,
both quantile endpoints `sSup {x : ℝ | F x ≤ α}` and `sInf {x : ℝ | α ≤ F x}` equal
`-Real.log (1 - α)`. This establishes quantile uniqueness on `(0, 1)`; restricting to `(0, 1)`
avoids the degenerate `α = 1` case where `{x : ℝ | F x ≤ 1} = univ` is unbounded above and
`{x : ℝ | 1 ≤ F x} = ∅` is empty. -/
theorem cdf_expMeasure_one_quantile_unique {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    sSup {x : ℝ | ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x ≤ α} =
      -Real.log (1 - α) ∧
    sInf {x : ℝ | α ≤ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x} =
      -Real.log (1 - α) := by
  let q : ℝ := -Real.log (1 - α)
  have h1α_pos : 0 < 1 - α := by linarith [hα.2]
  have hq_pos : 0 < q := neg_pos.2 (Real.log_neg h1α_pos (by linarith [hα.1]))
  have hexp_q : Real.exp (-q) = 1 - α := by dsimp [q]; rw [neg_neg, Real.exp_log h1α_pos]
  have hset_le :
      {x : ℝ | ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x ≤ α} = Iic q := by
    ext x
    simp only [mem_ofPred_eq, mem_Iic, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x, one_mul]
    split_ifs with hx0
    · exact ⟨fun hx ↦ neg_le_neg_iff.1 (Real.exp_le_exp.1 (by linarith)),
        fun hxq ↦ by linarith [Real.exp_le_exp.2 (neg_le_neg hxq)]⟩
    · exact ⟨fun _ ↦ (not_le.1 hx0).le.trans hq_pos.le, fun _ ↦ hα.1.le⟩
  have hset_ge :
      {x : ℝ | α ≤ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x} = Ici q := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x, one_mul]
    split_ifs with hx0
    · exact ⟨fun hx ↦ neg_le_neg_iff.1 (Real.exp_le_exp.1 (by linarith)),
        fun hqx ↦ by linarith [Real.exp_le_exp.2 (neg_le_neg hqx)]⟩
    · exact ⟨fun h ↦ False.elim (hα.1.not_ge h), fun h ↦ False.elim (hx0 (hq_pos.le.trans h))⟩
  rw [hset_le, hset_ge, csSup_Iic, csInf_Ici]
  exact ⟨rfl, rfl⟩

/-- Counterexample showing that for fixed $L = 1$ on `expMeasure 1` (standard rate-1
exponential distribution), the asymptotic mean and variance do not yield a Gaussian limit:
1. The CDF $F = \mathrm{cdf}(\mathrm{expMeasure}\ 1)$ satisfies
   $\lim_{x \to \infty}[F(x) - F(-x)] = 1$;
2. For every $\alpha \in (0, 1)$, $\sup\{x : F(x) \le \alpha\} = \inf\{x : \alpha \le F(x)\} =
   -\log(1 - \alpha)$;
3. For every $N > 1$, $F(\log N) = 1 - 1 / N$, `asymptoticMean 1 1 N = log N + 1`,
   `asymptoticVar 1 1 N = 2 - 1 / N`, and $F(\mathrm{asymptoticMean}\ 1\ 1\ N)^N =
   (1 - e^{-1} / N)^N$;
4. As $N \to \infty$, $(1 - e^{-1} / N)^N \to \exp(-e^{-1})$;
5. $\exp(-e^{-1}) \ne 1 / 2$, contradicting standardized Gaussian convergence (whose CDF at $0$ is
   $1 / 2$). -/
theorem lemma0_fixed_L_counterexample :
    Tendsto (fun x : ℝ ↦ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x -
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) (-x)) atTop (𝓝 1) ∧
    (∀ α ∈ Ioo (0 : ℝ) 1,
      sSup {x : ℝ | ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x ≤ α} =
        -Real.log (1 - α) ∧
      sInf {x : ℝ | α ≤ ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) x} =
        -Real.log (1 - α)) ∧
    (∀ N : ℕ, 1 < N →
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) (Real.log (N : ℝ)) =
        1 - 1 / (N : ℝ) ∧
      asymptoticMean 1 1 N = Real.log (N : ℝ) + 1 ∧
      asymptoticVar 1 1 N = 2 - 1 / (N : ℝ) ∧
      (ProbabilityTheory.cdf (ProbabilityTheory.expMeasure 1) (asymptoticMean 1 1 N)) ^ N =
        (1 - Real.exp (-1) / (N : ℝ)) ^ N) ∧
    Tendsto (fun N : ℕ ↦ (1 - Real.exp (-1) / (N : ℝ)) ^ N)
      atTop (𝓝 (Real.exp (-Real.exp (-1)))) ∧
    Real.exp (-Real.exp (-1)) ≠ 1 / 2 := by
  refine ⟨?_, fun _ hα ↦ cdf_expMeasure_one_quantile_unique hα, ?_,
    tendsto_one_sub_exp_neg_one_div_pow, ?_⟩
  · have hlim : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one x,
      ProbabilityTheory.cdf_expMeasure_eq zero_lt_one (-x),
      ite_eq_left hx.le, ite_eq_right (not_le.2 (neg_lt_zero.2 hx)), one_mul, sub_zero]
  · intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hN)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
    refine ⟨?_, asymptoticMean_one_one hN, asymptoticVar_one_one hN, ?_⟩
    · rw [ProbabilityTheory.cdf_expMeasure_eq zero_lt_one, ite_eq_left hlog_pos.le,
        one_mul, Real.exp_neg, Real.exp_log hN_pos, one_div]
    · rw [asymptoticMean_one_one hN, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one,
        ite_eq_left (by linarith : 0 ≤ Real.log (N : ℝ) + 1), one_mul, neg_add,
        Real.exp_add, Real.exp_neg (Real.log (N : ℝ)), Real.exp_log hN_pos,
        mul_comm, div_eq_mul_inv]
  · have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ zero_lt_two hexp1
    have hexp_exp : 1 - Real.exp (-1) < Real.exp (-Real.exp (-1)) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.2 (Real.exp_pos (-1)).ne')]
    exact ne_of_gt (by linarith)

private lemma measurable_topLSum {N L : ℕ} : Measurable (fun x : Fin N → ℝ ↦ topLSum x L) := by
  simp_rw [topLSum_def]
  exact Finset.measurable_sum _ fun l _ ↦ (measurable_pi_apply l).comp measurable_descOrderStat

private lemma topLSum_one_le_iff {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (c : ℝ) :
    topLSum x 1 ≤ c ↔ ∀ i : Fin N, x i ≤ c := by
  refine ⟨fun h i ↦ ?_, fun hx ↦ ?_⟩
  · have hi : ({i} : Finset (Fin N)) ∈ candidateSubsets N 1 :=
      mem_candidateSubsets_iff.2 (Finset.card_singleton i)
    simpa only [Finset.sum_singleton] using (sum_le_topLSum_of_mem_candidateSubsets x hi).trans h
  · obtain ⟨S, hS, hsum⟩ := exists_mem_candidateSubsets_sum_eq_topLSum hN x
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (mem_candidateSubsets_iff.1 hS)
    rw [← hsum, Finset.sum_singleton]; exact hx i

private lemma cdf_map_pi_topLSum_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    ProbabilityTheory.cdf ((MeasureTheory.Measure.pi fun _ : Fin N ↦ μ).map
        (fun x : Fin N → ℝ ↦ topLSum x 1)) c = (ProbabilityTheory.cdf μ c) ^ N := by
  have hpre :
      (fun x : Fin N → ℝ ↦ topLSum x 1) ⁻¹' Iic c = Set.univ.pi fun _ : Fin N ↦ Iic c := by
    ext x; simp only [mem_preimage, mem_Iic, mem_univ_pi]; exact topLSum_one_le_iff hN x c
  rw [MeasureTheory.Measure.cdf_map _ _ (measurable_topLSum (L := 1)).aemeasurable, hpre,
    measureReal_def, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, ← ProbabilityTheory.cdf_eq_real, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

section ExpOneCounterexample

local instance instIsProbabilityMeasureExpMeasureOne :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one

/-- Standardized non-convergence to a Gaussian limit for the top-1 exponential order statistic
under `Measure.pi (fun _ : Fin N ↦ expMeasure 1)`: `(topLSum x 1 - asymptoticMean 1 1 N) /
Real.sqrt (asymptoticVar 1 1 N)` does not converge in distribution to `gaussianReal 0 1`. -/
theorem not_tendstoInDistribution_standardized_topLSum_exp_one
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) P') :
    ¬ MeasureTheory.TendstoInDistribution
        (fun (N : ℕ) (x : Fin N → ℝ) ↦
          (topLSum x 1 - asymptoticMean 1 1 N) / Real.sqrt (asymptoticVar 1 1 N))
        atTop Y (fun N ↦ MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1)
        P' := by
  intro h
  have hno : NullSingletonClass (P'.map Y) := by
    rw [hY.map_eq]; exact ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hcdf := h.tendsto_cdf 0
  rw [hY.map_eq, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hcdf
  have hcongr : Tendsto (fun N : ℕ ↦ (1 - Real.exp (-1) / (N : ℝ)) ^ N)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    refine hcdf.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hσ : 0 < Real.sqrt (asymptoticVar 1 1 N) :=
      Real.sqrt_pos.2 (asymptoticVar_pos zero_lt_one zero_lt_one hN)
    have hmeas : Measurable (fun x : Fin N → ℝ ↦
        (topLSum x 1 - asymptoticMean 1 1 N) / Real.sqrt (asymptoticVar 1 1 N)) :=
      ((measurable_topLSum (L := 1)).sub measurable_const).div_const _
    have hpre : (fun x : Fin N → ℝ ↦
        (topLSum x 1 - asymptoticMean 1 1 N) / Real.sqrt (asymptoticVar 1 1 N)) ⁻¹' Iic 0 =
        Set.univ.pi fun _ : Fin N ↦ Iic (asymptoticMean 1 1 N) := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_univ_pi, div_le_iff₀ hσ, zero_mul, sub_nonpos]
      exact topLSum_one_le_iff hN.le x (asymptoticMean 1 1 N)
    rw [MeasureTheory.Measure.cdf_map _ _ hmeas.aemeasurable, hpre, measureReal_def,
      MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, ← ProbabilityTheory.cdf_eq_real, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact (lemma0_fixed_L_counterexample.2.2.1 N hN).2.2.2
  exact lemma0_fixed_L_counterexample.2.2.2.2
    (tendsto_nhds_unique tendsto_one_sub_exp_neg_one_div_pow hcongr)

/-- Unstandardized non-convergence to a Gaussian limit for the top-1 exponential order statistic
under `Measure.pi (fun _ : Fin N ↦ expMeasure 1)`: `topLSum x 1` does not converge in
distribution to any fixed Gaussian law `gaussianReal μ v` (including `v = 0`). -/
theorem not_tendstoInDistribution_unstandardized_topLSum_exp_one
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : ℝ} {v : ℝ≥0} {Y : Ω' → ℝ}
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal μ v) P') :
    ¬ MeasureTheory.TendstoInDistribution (fun (N : ℕ) (x : Fin N → ℝ) ↦ topLSum x 1)
        atTop Y (fun N ↦ MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1)
        P' := by
  intro h
  let M : ℝ := max μ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hμ_lt : μ < M := lt_of_le_of_lt (le_max_left μ 0) (lt_add_one _)
  have hcont : ContinuousAt (ProbabilityTheory.cdf (P'.map Y)) M := by
    rw [hY.map_eq]
    rcases eq_or_ne v 0 with rfl | hv
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) M).congr ?_
      filter_upwards [Ioi_mem_nhds hμ_lt] with x (hx : μ < x)
      rw [TauCeti.Probability.cdf_gaussianReal_zero, ite_eq_left hx.le]
    · have _ : NullSingletonClass (ProbabilityTheory.gaussianReal μ v) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal hv
      exact (MeasureTheory.Measure.continuous_cdf_of_noAtoms _).continuousAt
  have hpos : 0 < ProbabilityTheory.cdf (P'.map Y) M := by
    rw [hY.map_eq]
    rcases eq_or_ne v 0 with rfl | hv
    · rw [TauCeti.Probability.cdf_gaussianReal_zero, ite_eq_left hμ_lt.le]; exact zero_lt_one
    · exact TauCeti.Probability.cdf_gaussianReal_pos μ hv M
  have hpow0 : Tendsto (fun N : ℕ ↦ (1 - Real.exp (-M)) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM_pos)).le)
      (sub_lt_self 1 (Real.exp_pos (-M)))
  have hcdf0 : Tendsto (fun N : ℕ ↦ ProbabilityTheory.cdf
      ((MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).map
        (fun x : Fin N → ℝ ↦ topLSum x 1)) M) atTop (𝓝 0) := by
    refine hpow0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [cdf_map_pi_topLSum_one (ProbabilityTheory.expMeasure 1) hN M,
      ProbabilityTheory.cdf_expMeasure_eq zero_lt_one M, one_mul, ite_eq_left hM_pos.le]
  exact hpos.ne' (tendsto_nhds_unique (h.tendsto_cdf_of_continuousAt hcont) hcdf0)

/-- Combined standardized and unstandardized non-convergence to a Gaussian limit for the top-1
exponential order statistic on `Measure.pi (fun _ : Fin N ↦ expMeasure 1)`: neither
`(topLSum x 1 - asymptoticMean 1 1 N) / Real.sqrt (asymptoticVar 1 1 N)` converges to
`gaussianReal 0 1`, nor does `topLSum x 1` converge to any `gaussianReal μ v`. -/
theorem not_tendstoInDistribution_topLSum_exp_one :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Y : Ω' → ℝ}, ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) P' →
      ¬ MeasureTheory.TendstoInDistribution
          (fun (N : ℕ) (x : Fin N → ℝ) ↦
            (topLSum x 1 - asymptoticMean 1 1 N) / Real.sqrt (asymptoticVar 1 1 N))
          atTop Y
          (fun N ↦ MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1)
          P') ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {μ : ℝ} {v : ℝ≥0} {Y : Ω' → ℝ},
      ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal μ v) P' →
      ¬ MeasureTheory.TendstoInDistribution
          (fun (N : ℕ) (x : Fin N → ℝ) ↦ topLSum x 1)
          atTop Y
          (fun N ↦ MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1)
          P') :=
  ⟨fun hY ↦ not_tendstoInDistribution_standardized_topLSum_exp_one hY,
    fun hY ↦ not_tendstoInDistribution_unstandardized_topLSum_exp_one hY⟩

/-- General probability-space formulation of `not_tendstoInDistribution_topLSum_exp_one` for any
i.i.d. sequence `X : ℕ → Ω → ℝ` with `HasLaw (X i) (expMeasure 1) P` and `iIndepFun X P`. -/
theorem not_tendstoInDistribution_topLSum_of_iIndepFun_exp_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i : ℕ, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.expMeasure 1) P)
    (hindep : ProbabilityTheory.iIndepFun X P) :
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Y : Ω' → ℝ}, ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) P' →
      ¬ MeasureTheory.TendstoInDistribution
          (fun (N : ℕ) ω ↦
            (topLSum (fun i : Fin N ↦ X i.val ω) 1 - asymptoticMean 1 1 N) /
              Real.sqrt (asymptoticVar 1 1 N))
          atTop Y (fun _ ↦ P) P') ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {μ : ℝ} {v : ℝ≥0} {Y : Ω' → ℝ},
      ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal μ v) P' →
      ¬ MeasureTheory.TendstoInDistribution
          (fun (N : ℕ) ω ↦ topLSum (fun i : Fin N ↦ X i.val ω) 1)
          atTop Y (fun _ ↦ P) P') := by
  have hpi : ∀ N : ℕ, ProbabilityTheory.HasLaw (fun ω (i : Fin N) ↦ X i.val ω)
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1) P := fun N ↦
    (hindep.precomp Fin.val_injective).hasLaw_pi (fun i ↦ hX i.val)
  constructor
  · intro Ω' _ P' _ Y hY h
    refine not_tendstoInDistribution_standardized_topLSum_exp_one hY ?_
    let g : (N : ℕ) → (Fin N → ℝ) → ℝ := fun N x ↦
      (topLSum x 1 - asymptoticMean 1 1 N) / Real.sqrt (asymptoticVar 1 1 N)
    have hmeas : ∀ N, Measurable (g N) := fun N ↦
      ((measurable_topLSum (L := 1)).sub measurable_const).div_const _
    refine ⟨fun N ↦ (hmeas N).aemeasurable, h.aemeasurable_limit, h.tendsto.congr fun N ↦ ?_⟩
    refine Subtype.ext ?_
    change P.map (fun ω ↦ g N (fun i : Fin N ↦ X i.val ω)) =
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).map (g N)
    rw [← (hpi N).map_eq, AEMeasurable.map_map_of_aemeasurable (hmeas N).aemeasurable
      (hpi N).aemeasurable]; rfl
  · intro Ω' _ P' _ μ v Y hY h
    refine not_tendstoInDistribution_unstandardized_topLSum_exp_one hY ?_
    refine ⟨fun _ ↦ (measurable_topLSum (L := 1)).aemeasurable, h.aemeasurable_limit,
      h.tendsto.congr fun N ↦ Subtype.ext ?_⟩
    change P.map (fun ω ↦ topLSum (fun i : Fin N ↦ X i.val ω) 1) =
      (MeasureTheory.Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1).map
        (fun x : Fin N → ℝ ↦ topLSum x 1)
    rw [← (hpi N).map_eq, AEMeasurable.map_map_of_aemeasurable
      (measurable_topLSum (L := 1)).aemeasurable (hpi N).aemeasurable]; rfl

end ExpOneCounterexample

/-- Stigler's threshold-censored upper summand `stiglerSummand υ x = if υ < x then x else υ`,
which equals `x` above the quantile threshold `υ` and `υ` at or below `υ`. -/
def stiglerSummand (υ x : ℝ) : ℝ := if υ < x then x else υ

/-- Unfolding lemma for `stiglerSummand`. -/
theorem stiglerSummand_def (υ x : ℝ) : stiglerSummand υ x = if υ < x then x else υ := by rfl

/-- Indicator decomposition `stiglerSummand υ x = (Ioi υ).indicator (fun t ↦ t - υ) x + υ`. -/
theorem stiglerSummand_eq_indicator_add (υ x : ℝ) :
    stiglerSummand υ x = (Ioi υ).indicator (fun t : ℝ ↦ t - υ) x + υ := by
  rw [stiglerSummand_def, indicator]; by_cases h : υ < x <;> simp [h]

private lemma sq_stiglerSummand_eq_indicator_add (υ x : ℝ) :
    (stiglerSummand υ x) ^ 2 = (Ioi υ).indicator (fun t : ℝ ↦ t ^ 2 - υ ^ 2) x + υ ^ 2 := by
  rw [stiglerSummand_def, indicator]; by_cases h : υ < x <;> simp [h]

/-- `stiglerSummand υ` is measurable for every threshold `υ : ℝ`. -/
@[fun_prop]
theorem measurable_stiglerSummand (υ : ℝ) : Measurable (stiglerSummand υ) :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

/-- Composing any `L^2(P)` random variable `Z` with `stiglerSummand υ` preserves `MemLp · 2 P`. -/
theorem memLp_comp_stiglerSummand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (υ : ℝ) (hZ : MemLp Z 2 P) :
    MemLp (fun ω ↦ stiglerSummand υ (Z ω)) 2 P := by
  refine (hZ.norm.add (memLp_const ‖υ‖)).mono'
    ((measurable_stiglerSummand υ).comp_aemeasurable
      hZ.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  dsimp [stiglerSummand]; split_ifs <;> simp

/-- If `id` belongs to `L^2(μ)` for a finite measure `μ`, then `stiglerSummand υ` belongs to
`L^2(μ)`. -/
theorem memLp_stiglerSummand {μ : Measure ℝ} [IsFiniteMeasure μ] (υ : ℝ)
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) : MemLp (stiglerSummand υ) 2 μ :=
  memLp_comp_stiglerSummand υ hμ

/-- Mean of Stigler's threshold-trimmed summand under any real probability measure `μ` with
`Integrable id μ`:
`∫ x, stiglerSummand υ x ∂μ = (∫ x in Ioi υ, x ∂μ) + (1 - μ.real (Ioi υ)) * υ`. -/
theorem integral_stiglerSummand {μ : Measure ℝ} [IsProbabilityMeasure μ] (υ : ℝ)
    (hμ : Integrable (id : ℝ → ℝ) μ) :
    ∫ x, stiglerSummand υ x ∂μ = (∫ x in Ioi υ, x ∂μ) + (1 - μ.real (Ioi υ)) * υ := by
  have hμ' : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hint_sub : IntegrableOn (fun x : ℝ ↦ x - υ) (Ioi υ) μ :=
    hμ'.integrableOn.sub (integrableOn_const (by simp))
  simp_rw [stiglerSummand_eq_indicator_add]
  rw [integral_add ((integrable_indicator_iff measurableSet_Ioi).2 hint_sub)
      (integrable_const υ),
    integral_indicator measurableSet_Ioi,
    integral_sub hμ'.integrableOn (integrableOn_const (by simp)),
    setIntegral_const, smul_eq_mul, integral_const, smul_eq_mul, probReal_univ]; ring

/-- Second moment of Stigler's threshold-trimmed summand under any real probability measure `μ`
with `MemLp id 2 μ`:
`∫ x, (stiglerSummand υ x) ^ 2 ∂μ = (∫ x in Ioi υ, x ^ 2 ∂μ) + (1 - μ.real (Ioi υ)) * υ ^ 2`. -/
theorem integral_sq_stiglerSummand {μ : Measure ℝ} [IsProbabilityMeasure μ] (υ : ℝ)
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) :
    ∫ x, (stiglerSummand υ x) ^ 2 ∂μ =
      (∫ x in Ioi υ, x ^ 2 ∂μ) + (1 - μ.real (Ioi υ)) * υ ^ 2 := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μ := hμ.integrable_sq
  have hint_sub : IntegrableOn (fun x : ℝ ↦ x ^ 2 - υ ^ 2) (Ioi υ) μ :=
    hsq.integrableOn.sub (integrableOn_const (by simp))
  simp_rw [sq_stiglerSummand_eq_indicator_add]
  rw [integral_add (integrable_indicator_iff measurableSet_Ioi |>.2 hint_sub)
      (integrable_const (υ ^ 2)), integral_indicator measurableSet_Ioi,
    integral_sub hsq.integrableOn (integrableOn_const (by simp)),
    setIntegral_const, smul_eq_mul, integral_const, smul_eq_mul, probReal_univ]; ring

/-- Repaired variance identity for the threshold-censored summand `stiglerSummand υ` under a
probability measure `μ` with `MemLp id 2 μ` and `p = μ.real (Ioi υ) > 0`:
`Var[stiglerSummand υ; μ] = p * ((∫_{Ioi υ} x^2 dμ) / p - ((∫_{Ioi υ} x dμ) / p)^2 +
(υ - (∫_{Ioi υ} x dμ) / p)^2 * (1 - p))`. -/
theorem variance_stiglerSummand {μ : Measure ℝ} [IsProbabilityMeasure μ] (υ : ℝ)
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) (hp : 0 < μ.real (Ioi υ)) :
    ProbabilityTheory.variance (stiglerSummand υ) μ =
      μ.real (Ioi υ) *
        ((∫ x in Ioi υ, x ^ 2 ∂μ) / μ.real (Ioi υ) -
          ((∫ x in Ioi υ, x ∂μ) / μ.real (Ioi υ)) ^ 2 +
          (υ - (∫ x in Ioi υ, x ∂μ) / μ.real (Ioi υ)) ^ 2 * (1 - μ.real (Ioi υ))) := by
  rw [ProbabilityTheory.variance_eq_sub (memLp_stiglerSummand υ hμ)]
  change (∫ x, (stiglerSummand υ x) ^ 2 ∂μ) - (∫ x, stiglerSummand υ x ∂μ) ^ 2 = _
  rw [integral_sq_stiglerSummand υ hμ, integral_stiglerSummand υ (hμ.integrable one_le_two)]
  field_simp [hp.ne']; ring

/-- When `μ` is a probability measure with `MemLp id 2 μ` and `μ.real (Ioi υ) = L / N`
(`0 < L`, `0 < N`), scaling `Var[stiglerSummand υ; μ]` by `N` yields `stiglerVar υ L N μ`. -/
theorem mul_variance_stiglerSummand_eq_stiglerVar {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (υ : ℝ) {L N : ℕ} (hL : 0 < L) (hN : 0 < N) (hμ : MemLp (id : ℝ → ℝ) 2 μ)
    (hp : μ.real (Ioi υ) = (L : ℝ) / (N : ℝ)) :
    (N : ℝ) * ProbabilityTheory.variance (stiglerSummand υ) μ = stiglerVar υ L N μ := by
  have hL' : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hp_pos : 0 < μ.real (Ioi υ) := by rw [hp]; exact div_pos hL' hN'
  rw [variance_stiglerSummand υ hμ hp_pos, hp, stiglerVar_def, stiglerTailVar_def,
    stiglerMean_def]
  field_simp [hL'.ne', hN'.ne']

/-- Repaired central limit theorem for the threshold-censored summand `stiglerSummand`: for any
i.i.d. sequence `X : ℕ → Ω → ℝ` with `MemLp (X 0) 2 P` and fixed threshold `υ : ℝ`, the
normalized sum of `stiglerSummand υ (X k ω)` converges in distribution as `n → ∞` to a
centered Gaussian law with variance `Var[fun ω ↦ stiglerSummand υ (X 0 ω); P]`. -/
theorem tendstoInDistribution_stiglerSummand
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Y : Ω' → ℝ} (υ : ℝ) (hX : MemLp (X 0) 2 P)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (hY : ProbabilityTheory.HasLaw Y
      (ProbabilityTheory.gaussianReal 0
        (ProbabilityTheory.variance (fun ω ↦ stiglerSummand υ (X 0 ω)) P).toNNReal) P') :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ *
        (∑ k ∈ Finset.range n, stiglerSummand υ (X k ω) -
          (n : ℝ) * ∫ ω', stiglerSummand υ (X 0 ω') ∂P))
      atTop Y (fun _ ↦ P) P' :=
  ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub hY
    (memLp_comp_stiglerSummand υ hX)
    (hindep.comp (fun _ ↦ stiglerSummand υ) (fun _ ↦ measurable_stiglerSummand υ))
    (fun i ↦ (hident i).comp (measurable_stiglerSummand υ))

end Papers.arxiv_2208_04252
