module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Cdf.Density
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue


/-!
# Fréchet $p$-Means, Domains, and True Skewness

This module defines the $p$-mean balance functional, the moment domain $\mathcal{D}_\mu$, the
unique Fréchet $p$-mean $\nu_p$, unique mode $\nu_0$, true positive / negative / non-negative
skewness, first-order and strict stochastic dominance, and Pearson's three skewness coefficients
for real probability laws under standard Lean axioms, establishing the foundational $p$-mean
characterizations and Pearson skewness sign unification from `arXiv:2209.11139v1`.

## Main declarations

* `pMeanDomain`, `pMeanBalance`, `pMean`, `pMean_isUniqueMin_rpow`: moment domain, signed balance
  functional, unique $p$-mean $\nu_p(\mu)$, and Fréchet $p$-mean equivalence.
* `IsUniqueMode`, `HasUniqueMedian`, `IsTrulyPositivelySkewedOnDomain`,
  `IsTrulyPositivelySkewed`, `IsTrulyNegativelySkewedOnDomain`, `IsTrulyNegativelySkewed`,
  `IsTrulyNonnegativelySkewed`, `IsSymmetricMeasure`, `IsStochasticDominance`,
  `IsStrictStochasticDominance`.
* `pearsonMomentSkewness`, `pearsonFirstSkewness`, `pearsonSecondSkewness`,
  `pMeanBalance_four_eq_neg_third_central_moment`, `third_central_moment_pos_iff`,
  `pearsonFirstSkewness_pos_iff`, `pearsonSecondSkewness_pos_iff`,
  `pearsonMomentSkewness_pos_iff`, `pearson_skewness_pos_of_isTrulyPositivelySkewed`.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 1: `pMeanBalance`, `pMean`, `pMeanDomain`,
  `pMean_isUniqueMin_rpow`, `IsTrulyPositivelySkewed`, `IsTrulyNegativelySkewed`,
  `IsStochasticDominance`, `IsStrictStochasticDominance`, `pearsonMomentSkewness`,
  `pearsonFirstSkewness`, `pearsonSecondSkewness`,
  `pearson_skewness_pos_of_isTrulyPositivelySkewed`.
- Section 2.3: `IsTrulyNonnegativelySkewed`,
  `isTrulyNonnegativelySkewed_of_isTrulyPositivelySkewedOnDomain`,
  `isTrulyNonnegativelySkewed_of_isSymmetricMeasure`.

## Formalization notes

See `Papers/arxiv_2209_11139/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 1. Moment domain and balance functional -/

/-- The moment domain $\mathcal{D}_\mu = \{p \ge 1 : \int |x|^{p-1}\,d\mu(x) < \infty\}$ on which
the $p$-mean balance equation is defined. -/
def pMeanDomain (μ : Measure ℝ) : Set ℝ :=
  {p : ℝ | 1 ≤ p ∧ Integrable (fun x : ℝ ↦ |x| ^ (p - 1)) μ}

/-- Defining membership characterization for `pMeanDomain`. -/
@[simp, grind =]
theorem mem_pMeanDomain_iff {μ : Measure ℝ} {p : ℝ} :
    p ∈ pMeanDomain μ ↔ 1 ≤ p ∧ Integrable (fun x : ℝ ↦ |x| ^ (p - 1)) μ := by
  rfl

/-- Every probability measure contains $1$ in its $p$-mean domain. -/
theorem one_mem_pMeanDomain (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (1 : ℝ) ∈ pMeanDomain μ := by
  rw [mem_pMeanDomain_iff]
  refine ⟨le_rfl, ?_⟩
  simp only [sub_self, Real.rpow_zero]
  exact integrable_const (1 : ℝ)

/-- The moment domain $\mathcal{D}_\mu$ is downward closed in $[1, \infty)$: if $1 \le q \le p$
and $p \in \mathcal{D}_\mu$, then $q \in \mathcal{D}_\mu$. -/
theorem mem_pMeanDomain_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {p q : ℝ}
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (hp : p ∈ pMeanDomain μ) : q ∈ pMeanDomain μ := by
  rw [mem_pMeanDomain_iff] at hp ⊢
  refine ⟨hq1, ?_⟩
  have hdom : Integrable (fun x : ℝ ↦ (1 : ℝ) + |x| ^ (p - 1)) μ :=
    (integrable_const (1 : ℝ)).add hp.2
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  by_cases hx : |x| ≤ 1
  · have h1 : |x| ^ (q - 1) ≤ 1 := by
      rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hxpos
      · rw [← hx0]
        rcases eq_or_lt_of_le (sub_nonneg.mpr hq1) with hq0 | hqpos
        · rw [← hq0, Real.rpow_zero]
        · rw [Real.zero_rpow hqpos.ne']; exact zero_le_one
      · exact Real.rpow_le_one hxpos.le hx (sub_nonneg.mpr hq1)
    linarith [Real.rpow_nonneg (abs_nonneg x) (p - 1)]
  · push Not at hx
    have hle : |x| ^ (q - 1) ≤ |x| ^ (p - 1) :=
      Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    linarith

/-- Elementary inequality $|x - a|^r \le 2^r (|x|^r + |a|^r)$ for $r \ge 0$. -/
theorem abs_sub_rpow_le {r : ℝ} (hr : 0 ≤ r) (x a : ℝ) :
    |x - a| ^ r ≤ (2 : ℝ) ^ r * (|x| ^ r + |a| ^ r) := by
  have h1 : |x - a| ≤ 2 * max |x| |a| := by
    calc |x - a| ≤ |x| + |a| := abs_sub x a
      _ ≤ max |x| |a| + max |x| |a| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |x| |a| := by ring
  have hmax : 0 ≤ max |x| |a| := le_trans (abs_nonneg x) (le_max_left _ _)
  calc |x - a| ^ r ≤ (2 * max |x| |a|) ^ r :=
        Real.rpow_le_rpow (abs_nonneg _) h1 hr
    _ = (2 : ℝ) ^ r * (max |x| |a|) ^ r := Real.mul_rpow (by norm_num) hmax
    _ ≤ (2 : ℝ) ^ r * (|x| ^ r + |a| ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total |x| |a| with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg x) r]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg a) r]

/-- If $p \in \mathcal{D}_\mu$, then $|x - a|^{p-1}$ is integrable for every $a \in \mathbb{R}$. -/
theorem integrable_abs_sub_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ pMeanDomain μ) (a : ℝ) :
    Integrable (fun x : ℝ ↦ |x - a| ^ (p - 1)) μ := by
  rw [mem_pMeanDomain_iff] at hp
  have hr : 0 ≤ p - 1 := sub_nonneg.mpr hp.1
  have hdom : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + |a| ^ (p - 1))) μ :=
    (hp.2.add (integrable_const _)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact abs_sub_rpow_le hr x a

/-- Positive-part power $(x - a)_+^{p-1}$ is integrable when $p \in \mathcal{D}_\mu$. -/
theorem integrable_posPart_sub_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ pMeanDomain μ) (a : ℝ) :
    Integrable (fun x : ℝ ↦ (max (x - a) 0) ^ (p - 1)) μ := by
  have hr : 0 ≤ p - 1 := sub_nonneg.mpr hp.1
  refine (integrable_abs_sub_rpow hp a).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hr

/-- Positive-part power $(a - x)_+^{p-1}$ is integrable when $p \in \mathcal{D}_\mu$. -/
theorem integrable_posPart_sub_left_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : p ∈ pMeanDomain μ) (a : ℝ) :
    Integrable (fun x : ℝ ↦ (max (a - x) 0) ^ (p - 1)) μ := by
  have hr : 0 ≤ p - 1 := sub_nonneg.mpr hp.1
  refine (integrable_abs_sub_rpow hp a).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  refine Real.rpow_le_rpow (le_max_right _ _) ?_ hr
  rw [abs_sub_comm]
  exact max_le (le_abs_self _) (abs_nonneg _)

/-- The $p$-mean balance functional
$\Phi_\mu(a, p) = \int (a - x)_+^{p-1}\,d\mu(x) - \int (x - a)_+^{p-1}\,d\mu(x)$.
For $p > 1$, $\nu_p$ is its unique zero. -/
def pMeanBalance (μ : Measure ℝ) (p a : ℝ) : ℝ :=
  (∫ x, (max (a - x) 0) ^ (p - 1) ∂μ) - ∫ x, (max (x - a) 0) ^ (p - 1) ∂μ

/-- Defining equation for `pMeanBalance`. -/
theorem pMeanBalance_def (μ : Measure ℝ) (p a : ℝ) :
    pMeanBalance μ p a =
      (∫ x, (max (a - x) 0) ^ (p - 1) ∂μ) - ∫ x, (max (x - a) 0) ^ (p - 1) ∂μ := by
  rfl

/-- For $p > 1$ and $p \in \mathcal{D}_\mu$, the balance functional is strictly increasing in
$a$. -/
theorem strictMono_pMeanBalance {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    StrictMono (pMeanBalance μ p) := by
  intro a b hab
  have hr : 0 < p - 1 := sub_pos.mpr hp1
  have hL1 := integrable_posPart_sub_left_rpow hp b
  have hL2 := integrable_posPart_sub_left_rpow hp a
  have hR1 := integrable_posPart_sub_rpow hp a
  have hR2 := integrable_posPart_sub_rpow hp b
  have hdiff : pMeanBalance μ p b - pMeanBalance μ p a =
      ∫ x, (((max (b - x) 0) ^ (p - 1) - (max (a - x) 0) ^ (p - 1)) +
        ((max (x - a) 0) ^ (p - 1) - (max (x - b) 0) ^ (p - 1))) ∂μ := by
    rw [pMeanBalance_def, pMeanBalance_def]
    have h1 := integral_sub hL1 hL2
    have h2 := integral_sub hR1 hR2
    have h3 := integral_add (hL1.sub hL2) (hR1.sub hR2)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    linarith
  rw [← sub_pos, hdiff]
  have hint : Integrable (fun x : ℝ ↦
      ((max (b - x) 0) ^ (p - 1) - (max (a - x) 0) ^ (p - 1)) +
        ((max (x - a) 0) ^ (p - 1) - (max (x - b) 0) ^ (p - 1))) μ :=
    (hL1.sub hL2).add (hR1.sub hR2)
  have hpos : ∀ x : ℝ, 0 < ((max (b - x) 0) ^ (p - 1) - (max (a - x) 0) ^ (p - 1)) +
      ((max (x - a) 0) ^ (p - 1) - (max (x - b) 0) ^ (p - 1)) := by
    intro x
    have h1 : (max (a - x) 0) ^ (p - 1) ≤ (max (b - x) 0) ^ (p - 1) :=
      Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith)) hr.le
    have h2 : (max (x - b) 0) ^ (p - 1) ≤ (max (x - a) 0) ^ (p - 1) :=
      Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith)) hr.le
    by_cases hx : x < b
    · have h1s : (max (a - x) 0) ^ (p - 1) < (max (b - x) 0) ^ (p - 1) := by
        refine Real.rpow_lt_rpow (le_max_right _ _) ?_ hr
        rw [max_eq_left (sub_nonneg.mpr hx.le)]
        exact max_lt (by linarith) (sub_pos.mpr hx)
      linarith
    · push Not at hx
      have h2s : (max (x - b) 0) ^ (p - 1) < (max (x - a) 0) ^ (p - 1) := by
        refine Real.rpow_lt_rpow (le_max_right _ _) ?_ hr
        rw [max_eq_left (by linarith : 0 ≤ x - a)]
        exact max_lt (by linarith) (by linarith)
      linarith
  have hlt := integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hint
  rw [hlt]
  have hsupp : Function.support (fun x : ℝ ↦
      ((max (b - x) 0) ^ (p - 1) - (max (a - x) 0) ^ (p - 1)) +
        ((max (x - a) 0) ^ (p - 1) - (max (x - b) 0) ^ (p - 1))) = univ := by
    ext x; simp [(hpos x).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- For $p > 1$ and $p \in \mathcal{D}_\mu$, the balance functional $a \mapsto \Phi_\mu(a, p)$
is continuous on $\mathbb{R}$. -/
theorem continuous_pMeanBalance {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    Continuous (pMeanBalance μ p) := by
  have hr : 0 < p - 1 := sub_pos.mpr hp1
  rw [continuous_iff_continuousAt]
  intro a₀
  have hcontL : ContinuousAt (fun a ↦ ∫ x, (max (a - x) 0) ^ (p - 1) ∂μ) a₀ := by
    refine continuousAt_of_dominated
      (bound := fun x ↦ (2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + (|a₀| + 1) ^ (p - 1))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun a ↦ (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds a₀ zero_lt_one] with a ha
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      have ha_abs : |a| ≤ |a₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ha
        linarith [abs_sub_abs_le_abs_sub a a₀]
      calc (max (a - x) 0) ^ (p - 1)
          ≤ |x - a| ^ (p - 1) := by
            refine Real.rpow_le_rpow (le_max_right _ _) ?_ hr.le
            rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)
        _ ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + |a| ^ (p - 1)) := abs_sub_rpow_le hr.le x a
        _ ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + (|a₀| + 1) ^ (p - 1)) := by gcongr
    · exact (hp.2.add (integrable_const _)).const_mul _
    · exact ae_of_all _ fun x ↦ Continuous.continuousAt (by fun_prop)
  have hcontR : ContinuousAt (fun a ↦ ∫ x, (max (x - a) 0) ^ (p - 1) ∂μ) a₀ := by
    refine continuousAt_of_dominated
      (bound := fun x ↦ (2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + (|a₀| + 1) ^ (p - 1))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun a ↦ (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds a₀ zero_lt_one] with a ha
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      have ha_abs : |a| ≤ |a₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at ha
        linarith [abs_sub_abs_le_abs_sub a a₀]
      calc (max (x - a) 0) ^ (p - 1)
          ≤ |x - a| ^ (p - 1) :=
            Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hr.le
        _ ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + |a| ^ (p - 1)) := abs_sub_rpow_le hr.le x a
        _ ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + (|a₀| + 1) ^ (p - 1)) := by gcongr
    · exact (hp.2.add (integrable_const _)).const_mul _
    · exact ae_of_all _ fun x ↦ Continuous.continuousAt (by fun_prop)
  exact hcontL.sub hcontR

/-- As $a \to +\infty$, the balance functional $\Phi_\mu(a, p)$ tends to $+\infty$ for $p > 1$. -/
theorem tendsto_pMeanBalance_atTop {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    Tendsto (pMeanBalance μ p) atTop atTop := by
  have hr : 0 < p - 1 := sub_pos.mpr hp1
  have htight : ∃ M : ℝ, 0 < M ∧ (1 / 2 : ℝ) ≤ μ.real (Iic M) := by
    have hlim := tendsto_cdf_atTop μ
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim (1 / 2) (by norm_num)
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    have h1 := hM (max M 1) (le_max_left _ _)
    rw [Real.dist_eq, cdf_eq_real] at h1
    linarith [(abs_lt.mp h1).1]
  obtain ⟨M, hM_pos, hM_prob⟩ := htight
  have hR_bound : ∀ a ≥ 0, ∫ x, (max (x - a) 0) ^ (p - 1) ∂μ ≤ ∫ x, |x| ^ (p - 1) ∂μ := by
    intro a ha
    refine integral_mono (integrable_posPart_sub_rpow hp a) hp.2 fun x ↦ ?_
    refine Real.rpow_le_rpow (le_max_right _ _) ?_ hr.le
    exact max_le (by linarith [le_abs_self x]) (abs_nonneg x)
  have hL_lower : ∀ a ≥ M, (a - M) ^ (p - 1) * (1 / 2) ≤ ∫ x, (max (a - x) 0) ^ (p - 1) ∂μ := by
    intro a ha
    have h1 : (a - M) ^ (p - 1) * μ.real (Iic M) ≤
        ∫ x in Iic M, (max (a - x) 0) ^ (p - 1) ∂μ := by
      have hc : ∫ _ in Iic M, (a - M) ^ (p - 1) ∂μ = μ.real (Iic M) * (a - M) ^ (p - 1) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [mul_comm, ← hc]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_posPart_sub_left_rpow hp a).integrableOn measurableSet_Iic fun x hx ↦ ?_
      refine Real.rpow_le_rpow (sub_nonneg.mpr ha) ?_ hr.le
      exact le_trans (by linarith [mem_Iic.mp hx]) (le_max_left _ _)
    have h2 : ∫ x in Iic M, (max (a - x) 0) ^ (p - 1) ∂μ ≤
        ∫ x, (max (a - x) 0) ^ (p - 1) ∂μ :=
      setIntegral_le_integral (integrable_posPart_sub_left_rpow hp a)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)
    have h3 : (a - M) ^ (p - 1) * (1 / 2) ≤ (a - M) ^ (p - 1) * μ.real (Iic M) :=
      mul_le_mul_of_nonneg_left hM_prob (Real.rpow_nonneg (sub_nonneg.mpr ha) _)
    linarith
  have hlin : Tendsto (fun a : ℝ ↦ (a - M) ^ (p - 1) * (1 / 2) - ∫ x, |x| ^ (p - 1) ∂μ)
      atTop atTop := by
    have hsub : Tendsto (fun a : ℝ ↦ a - M) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-M) tendsto_id
    have hrp : Tendsto (fun a : ℝ ↦ (a - M) ^ (p - 1)) atTop atTop :=
      (tendsto_rpow_atTop hr).comp hsub
    exact tendsto_atTop_add_const_right atTop _ (hrp.atTop_mul_const (by norm_num))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop M] with a ha
  rw [pMeanBalance_def]
  have ha0 : 0 ≤ a := hM_pos.le.trans ha
  linarith [hL_lower a ha, hR_bound a ha0]

/-- As $a \to -\infty$, the balance functional $\Phi_\mu(a, p)$ tends to $-\infty$ for $p > 1$. -/
theorem tendsto_pMeanBalance_atBot {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    Tendsto (pMeanBalance μ p) atBot atBot := by
  have hr : 0 < p - 1 := sub_pos.mpr hp1
  have htight : ∃ M : ℝ, 0 < M ∧ (1 / 2 : ℝ) ≤ μ.real (Ici (-M)) := by
    have hlim : Tendsto (fun x : ℝ ↦ cdf μ x) atBot (𝓝 0) := tendsto_cdf_atBot μ
    have hev : ∀ᶠ x in atBot, cdf μ x < 1 / 2 :=
      hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [eventually_atBot] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨max (-N + 1) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    set M := max (-N + 1) 1
    have hle : -M - 1 ≤ N := by
      have : -N + 1 ≤ M := le_max_left _ _
      linarith
    have h1 := hN (-M - 1) hle
    rw [cdf_eq_real] at h1
    have hcompl : μ.real (Iic (-M - 1)) + μ.real (Ioi (-M - 1)) = 1 := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, probReal_univ]
    have hsub : Ioi (-M - 1) ⊆ Ici (-M - 1 / 2) ∪ Ioo (-M - 1) (-M) := fun x hx ↦ by
      simp only [mem_Ioi, mem_union, mem_Ici, mem_Ioo] at hx ⊢
      rcases lt_or_ge x (-M) with hlt | hge
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl (by linarith)
    have hsub' : Ioi (-M - 1) ⊆ Ici (-M - 1) := Ioi_subset_Ici_self
    -- Simpler: use -M ≤ N directly instead of -M - 1 ≤ N!
    have hleM : -M ≤ N := by
      have : -N + 1 ≤ M := le_max_left _ _
      linarith
    have h1M := hN (-M) hleM
    rw [cdf_eq_real] at h1M
    have hcomplM : μ.real (Iic (-M)) + μ.real (Ioi (-M)) = 1 := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, probReal_univ]
    have hmono : μ.real (Ioi (-M)) ≤ μ.real (Ici (-M)) :=
      measureReal_mono Ioi_subset_Ici_self
    linarith
  obtain ⟨M, hM_pos, hM_prob⟩ := htight
  have hL_bound : ∀ a ≤ 0, ∫ x, (max (a - x) 0) ^ (p - 1) ∂μ ≤ ∫ x, |x| ^ (p - 1) ∂μ := by
    intro a ha
    refine integral_mono (integrable_posPart_sub_left_rpow hp a) hp.2 fun x ↦ ?_
    refine Real.rpow_le_rpow (le_max_right _ _) ?_ hr.le
    exact max_le (by linarith [neg_le_abs x]) (abs_nonneg x)
  have hR_lower : ∀ a ≤ -M, (-M - a) ^ (p - 1) * (1 / 2) ≤ ∫ x, (max (x - a) 0) ^ (p - 1) ∂μ := by
    intro a ha
    have h1 : (-M - a) ^ (p - 1) * μ.real (Ici (-M)) ≤
        ∫ x in Ici (-M), (max (x - a) 0) ^ (p - 1) ∂μ := by
      have hc : ∫ _ in Ici (-M), (-M - a) ^ (p - 1) ∂μ =
          μ.real (Ici (-M)) * (-M - a) ^ (p - 1) := by
        rw [setIntegral_const, smul_eq_mul]
      rw [mul_comm, ← hc]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_posPart_sub_rpow hp a).integrableOn measurableSet_Ici fun x hx ↦ ?_
      refine Real.rpow_le_rpow (sub_nonneg.mpr ha) ?_ hr.le
      exact le_trans (by linarith [mem_Ici.mp hx]) (le_max_left _ _)
    have h2 : ∫ x in Ici (-M), (max (x - a) 0) ^ (p - 1) ∂μ ≤
        ∫ x, (max (x - a) 0) ^ (p - 1) ∂μ :=
      setIntegral_le_integral (integrable_posPart_sub_rpow hp a)
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (le_max_right _ _) _)
    have h3 : (-M - a) ^ (p - 1) * (1 / 2) ≤ (-M - a) ^ (p - 1) * μ.real (Ici (-M)) :=
      mul_le_mul_of_nonneg_left hM_prob (Real.rpow_nonneg (sub_nonneg.mpr ha) _)
    linarith
  have hlin : Tendsto (fun a : ℝ ↦ (∫ x, |x| ^ (p - 1) ∂μ) - (-M - a) ^ (p - 1) * (1 / 2))
      atBot atBot := by
    have hneg : Tendsto (fun a : ℝ ↦ -M - a) atBot atTop := by
      have : (fun a : ℝ ↦ -M - a) = fun a ↦ -a + (-M) := by ext a; ring
      rw [this]
      exact tendsto_atTop_add_const_right atBot (-M) tendsto_neg_atBot_atTop
    have hrp : Tendsto (fun a : ℝ ↦ (-M - a) ^ (p - 1) * (1 / 2)) atBot atTop :=
      ((tendsto_rpow_atTop hr).comp hneg).atTop_mul_const (by norm_num)
    have hsub : Tendsto (fun a : ℝ ↦ -((-M - a) ^ (p - 1) * (1 / 2)) + ∫ x, |x| ^ (p - 1) ∂μ)
        atBot atBot :=
      tendsto_atBot_add_const_right atBot _ (tendsto_neg_atTop_atBot.comp hrp)
    exact hsub.congr fun a ↦ by ring
  refine tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [eventually_le_atBot (-M)] with a ha
  rw [pMeanBalance_def]
  have ha0 : a ≤ 0 := ha.trans (by linarith)
  linarith [hR_lower a ha, hL_bound a ha0]

/-- For every $p > 1$ in $\mathcal{D}_\mu$, there exists a unique $a \in \mathbb{R}$ solving the
$p$-mean balance equation $\Phi_\mu(a, p) = 0$. -/
theorem existsUnique_pMeanBalance_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    ∃! a : ℝ, pMeanBalance μ p a = 0 := by
  have hcont := continuous_pMeanBalance hp1 hp
  have hmono := strictMono_pMeanBalance hp1 hp
  have htop := tendsto_pMeanBalance_atTop hp1 hp
  have hbot := tendsto_pMeanBalance_atBot hp1 hp
  obtain ⟨b, hb⟩ := (htop.eventually (eventually_gt_atTop 0)).exists
  obtain ⟨a, ha⟩ := (hbot.eventually (eventually_lt_atBot 0)).exists
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    linarith [hmono h]
  have hzero : (0 : ℝ) ∈ Icc (pMeanBalance μ p a) (pMeanBalance μ p b) := ⟨ha.le, hb.le⟩
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab hcont.continuousOn hzero
  exact ⟨c, hc, fun y hy ↦ hmono.injective (hy.trans hc.symm)⟩

/-! ### 2. Definition of the $p$-mean $\nu_p$ and equivalence with Fréchet $p$-mean -/

/-- The Fréchet $p$-mean $\nu_p(\mu)$ of a probability measure $\mu$ on $\mathbb{R}$:
for $p > 1$ with $p \in \mathcal{D}_\mu$, the unique root of the balance equation
$\int (a - x)_+^{p-1}\,d\mu = \int (x - a)_+^{p-1}\,d\mu$; at $p = 1$, the lower median
`μ.quantile (1 / 2)`; and $0$ outside $[1, \infty) \cap \mathcal{D}_\mu$. -/
def pMean (μ : Measure ℝ) (p : ℝ) : ℝ := by
  classical
  exact if h : 1 < p ∧ p ∈ pMeanDomain μ ∧ IsProbabilityMeasure μ then
    have := h.2.2
    (existsUnique_pMeanBalance_eq_zero h.1 h.2.1).choose
  else if p = 1 then
    μ.quantile (1 / 2)
  else 0

/-- For $p > 1$ in $\mathcal{D}_\mu$, $\nu_p(\mu)$ satisfies the balance equation
$\Phi_\mu(\nu_p(\mu), p) = 0$. -/
theorem pMeanBalance_pMean {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    pMeanBalance μ p (pMean μ p) = 0 := by
  classical
  have hcond : 1 < p ∧ p ∈ pMeanDomain μ ∧ IsProbabilityMeasure μ := ⟨hp1, hp, inferInstance⟩
  have heq : pMean μ p = (existsUnique_pMeanBalance_eq_zero hp1 hp).choose := by
    simp only [pMean, dite_eq_left hcond]
  rw [heq]
  exact (existsUnique_pMeanBalance_eq_zero hp1 hp).choose_spec.1

/-- Balance equality $\int (x - \nu_p)_+^{p-1}\,d\mu = \int (\nu_p - x)_+^{p-1}\,d\mu$ for
$p > 1$ in $\mathcal{D}_\mu$. -/
theorem integral_posPart_sub_pMean_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    ∫ x, (max (x - pMean μ p) 0) ^ (p - 1) ∂μ =
      ∫ x, (max (pMean μ p - x) 0) ^ (p - 1) ∂μ := by
  have h := pMeanBalance_pMean hp1 hp
  rw [pMeanBalance_def, sub_eq_zero] at h
  exact h.symm

/-- Uniqueness characterization: for $p > 1$ in $\mathcal{D}_\mu$, $a = \nu_p(\mu)$ if and only
if $\Phi_\mu(a, p) = 0$. -/
theorem pMean_eq_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {p a : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    pMean μ p = a ↔ pMeanBalance μ p a = 0 := by
  constructor
  · rintro rfl; exact pMeanBalance_pMean hp1 hp
  · intro ha
    exact (strictMono_pMeanBalance hp1 hp).injective ((pMeanBalance_pMean hp1 hp).trans ha.symm)

/-- Comparison criterion: for $p > 1$ in $\mathcal{D}_\mu$, $a < \nu_p(\mu)$ iff
$\Phi_\mu(a, p) < 0$. -/
theorem lt_pMean_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {p a : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    a < pMean μ p ↔ pMeanBalance μ p a < 0 := by
  rw [← pMeanBalance_pMean hp1 hp, (strictMono_pMeanBalance hp1 hp).lt_iff_lt]

/-- Comparison criterion: for $p > 1$ in $\mathcal{D}_\mu$, $\nu_p(\mu) < a$ iff
$0 < \Phi_\mu(a, p)$. -/
theorem pMean_lt_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {p a : ℝ}
    (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    pMean μ p < a ↔ 0 < pMeanBalance μ p a := by
  rw [← pMeanBalance_pMean hp1 hp, (strictMono_pMeanBalance hp1 hp).lt_iff_lt]

/-- At $p = 1$, `pMean μ 1` equals the median `μ.quantile (1 / 2)`. -/
@[simp]
theorem pMean_one (μ : Measure ℝ) : pMean μ 1 = μ.quantile (1 / 2) := by
  classical
  have hnot : ¬(1 < (1 : ℝ) ∧ (1 : ℝ) ∈ pMeanDomain μ ∧ IsProbabilityMeasure μ) := by
    rintro ⟨h, _⟩; exact lt_irrefl _ h
  simp only [pMean, dite_eq_right hnot, ↓reduceIte]

/-- At $p = 2$, if $\mu$ has finite first moment then $\nu_2(\mu) = \int x\,d\mu(x)$. -/
theorem pMean_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x) μ) :
    pMean μ 2 = ∫ x, x ∂μ := by
  have hp : (2 : ℝ) ∈ pMeanDomain μ := by
    rw [mem_pMeanDomain_iff]
    refine ⟨by norm_num, ?_⟩
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hint.abs
  rw [pMean_eq_iff (by norm_num) hp, pMeanBalance_def]
  have h1 : ∀ x : ℝ, (max ((∫ y, y ∂μ) - x) 0) ^ ((2 : ℝ) - 1) -
      (max (x - ∫ y, y ∂μ) 0) ^ ((2 : ℝ) - 1) = (∫ y, y ∂μ) - x := by
    intro x
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rcases le_total x (∫ y, y ∂μ) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
  have hsub := integral_sub (integrable_posPart_sub_left_rpow hp (∫ y, y ∂μ))
    (integrable_posPart_sub_rpow hp (∫ y, y ∂μ))
  rw [← hsub]
  simp_rw [h1]
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul, sub_self]

/-- Derivative of $a \mapsto |x - a|^p$ is $p \bigl((a - x)_+^{p-1} - (x - a)_+^{p-1}\bigr)$
for $p > 1$. -/
private lemma hasDerivAt_abs_sub_rpow {p : ℝ} (hp1 : 1 < p) (x a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |x - t| ^ p)
      (p * ((max (a - x) 0) ^ (p - 1) - (max (x - a) 0) ^ (p - 1))) a := by
  rcases lt_trichotomy a x with hax | rfl | hxa
  · have hpos : 0 < x - a := sub_pos.mpr hax
    have hev : (fun t : ℝ ↦ |x - t| ^ p) =ᶠ[𝓝 a] fun t ↦ (x - t) ^ p := by
      filter_upwards [Iio_mem_nhds hax] with t ht
      rw [abs_of_pos (sub_pos.mpr ht)]
    have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) a := by
      simpa using (hasDerivAt_const a x).fun_sub (hasDerivAt_id a)
    have hd : HasDerivAt (fun t : ℝ ↦ (x - t) ^ p) (-1 * p * (x - a) ^ (p - 1)) a :=
      h1.rpow_const (Or.inl hpos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_right (sub_nonpos.mpr hax.le), Real.zero_rpow (sub_pos.mpr hp1).ne',
      max_eq_left hpos.le]
    ring
  · have hzero : p * ((max (a - a) 0) ^ (p - 1) - (max (a - a) 0) ^ (p - 1)) = 0 := by ring
    rw [hzero, hasDerivAt_iff_tendsto_slope_zero]
    simp only [sub_self, abs_zero, Real.zero_rpow (lt_trans zero_lt_one hp1).ne', sub_zero,
      smul_eq_mul]
    have hsimpl : (fun t : ℝ ↦ t⁻¹ * |a - (a + t)| ^ p) =ᶠ[𝓝[≠] 0]
        fun t ↦ (if 0 < t then (1 : ℝ) else -1) * |t| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      have hsub : |a - (a + t)| = |t| := by
        rw [show a - (a + t) = -t by ring, abs_neg]
      rw [hsub]
      have hrp : |t| ^ p = |t| * |t| ^ (p - 1) := by
        rw [← Real.rpow_one_add' (abs_nonneg t) (by linarith : 1 + (p - 1) ≠ 0),
          show 1 + (p - 1) = p by ring]
      rw [hrp]
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [ite_eq_right (not_lt.mpr hneg.le), abs_of_neg hneg]
        field_simp [ht0]
      · rw [ite_eq_left hpos, abs_of_pos hpos]
        field_simp [ht0]
    refine Tendsto.congr' hsimpl.symm ?_
    refine squeeze_zero_norm' ?_
      (show Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) by
        have hc : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp1).le).continuousAt
        have htend : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
          simpa only [abs_zero, Real.zero_rpow (sub_pos.mpr hp1).ne'] using hc.tendsto
        exact htend.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [Real.norm_eq_abs, abs_mul]
    have hsign : |(if (0 : ℝ) < t then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hsign, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  · have hpos : 0 < a - x := sub_pos.mpr hxa
    have hev : (fun t : ℝ ↦ |x - t| ^ p) =ᶠ[𝓝 a] fun t ↦ (t - x) ^ p := by
      filter_upwards [Ioi_mem_nhds hxa] with t ht
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht)]
    have h1 : HasDerivAt (fun t : ℝ ↦ t - x) 1 a := by
      simpa using (hasDerivAt_id a).fun_sub (hasDerivAt_const a x)
    have hd : HasDerivAt (fun t : ℝ ↦ (t - x) ^ p) (1 * p * (a - x) ^ (p - 1)) a :=
      h1.rpow_const (Or.inl hpos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [max_eq_right (sub_nonpos.mpr hxa.le), Real.zero_rpow (sub_pos.mpr hp1).ne',
      max_eq_left hpos.le]
    ring

/-- Equivalence of the balance-equation $p$-mean with the Fréchet $p$-mean minimizer
$\arg\min_{a \in \mathbb{R}} \mathbb{E}[|X - a|^p]$ when $p > 1$ and
$\mathbb{E}[|X|^p] < \infty$. -/
theorem pMean_isUniqueMin_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp1 : 1 < p) (hpmom : Integrable (fun x : ℝ ↦ |x| ^ p) μ) :
    (∀ a : ℝ, ∫ x, |x - pMean μ p| ^ p ∂μ ≤ ∫ x, |x - a| ^ p ∂μ) ∧
      ∀ a : ℝ, a ≠ pMean μ p → ∫ x, |x - pMean μ p| ^ p ∂μ < ∫ x, |x - a| ^ p ∂μ := by
  have hp1_dom : p + 1 ∈ pMeanDomain μ := by
    rw [mem_pMeanDomain_iff]
    exact ⟨by linarith, by simpa only [add_sub_cancel_right] using hpmom⟩
  have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hp1_dom
  have hderiv : ∀ a : ℝ, HasDerivAt (fun t ↦ ∫ x, |x - t| ^ p ∂μ) (p * pMeanBalance μ p a) a := by
    intro a
    have hr : 0 < p - 1 := sub_pos.mpr hp1
    have hbound : Integrable (fun x : ℝ ↦
        p * ((2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + (|a| + 1) ^ (p - 1)))) μ :=
      ((hp_dom.2.add (integrable_const _)).const_mul _).const_mul _
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a zero_lt_one)
      (F := fun t x ↦ |x - t| ^ p)
      (F' := fun t x ↦ p * ((max (t - x) 0) ^ (p - 1) - (max (x - t) 0) ^ (p - 1)))
      (bound := fun x ↦ p * ((2 : ℝ) ^ (p - 1) * (|x| ^ (p - 1) + (|a| + 1) ^ (p - 1))))
      (Eventually.of_forall fun t ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
      (by
        have hdom : Integrable (fun x : ℝ ↦ (2 : ℝ) ^ p * (|x| ^ p + |a| ^ p)) μ :=
          (hpmom.add (integrable_const _)).const_mul _
        refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact abs_sub_rpow_le (by linarith) x a)
      (by fun_prop : Measurable _).aestronglyMeasurable
      (ae_of_all _ fun x t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have ht_abs : |t| ≤ |a| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          linarith [abs_sub_abs_le_abs_sub t a]
        have hsub_le : |(max (t - x) 0) ^ (p - 1) - (max (x - t) 0) ^ (p - 1)| ≤
            |x - t| ^ (p - 1) := by
          rcases le_total x t with hxt | htx
          · rw [max_eq_left (sub_nonneg.mpr hxt), max_eq_right (sub_nonpos.mpr hxt),
              Real.zero_rpow hr.ne', sub_zero,
              abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hxt) _),
              abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxt)]
          · rw [max_eq_right (sub_nonpos.mpr htx), max_eq_left (sub_nonneg.mpr htx),
              Real.zero_rpow hr.ne', zero_sub, abs_neg,
              abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr htx) _),
              abs_of_nonneg (sub_nonneg.mpr htx)]
        exact hsub_le.trans ((abs_sub_rpow_le hr.le x t).trans (by gcongr)))
      hbound
      (ae_of_all _ fun x t _ ↦ hasDerivAt_abs_sub_rpow hp1 x t)
    refine hd.2.congr_deriv ?_
    rw [integral_const_mul, integral_sub (integrable_posPart_sub_left_rpow hp_dom a)
      (integrable_posPart_sub_rpow hp_dom a), pMeanBalance_def]
  have hstrict : ∀ a : ℝ, a ≠ pMean μ p →
      ∫ x, |x - pMean μ p| ^ p ∂μ < ∫ x, |x - a| ^ p ∂μ := by
    intro a ha
    have hcont : Continuous (fun t ↦ ∫ x, |x - t| ^ p ∂μ) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · have hmono : StrictMonoOn (fun t ↦ -(∫ x, |x - t| ^ p ∂μ)) (Icc a (pMean μ p)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.neg.continuousOn fun t ht ↦ ?_
        rw [interior_Icc, mem_Ioo] at ht
        rw [((hderiv t).fun_neg).deriv]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) ((lt_pMean_iff hp1 hp_dom).mp ht.2))
      have hneg := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
      linarith
    · have hmono : StrictMonoOn (fun t ↦ ∫ x, |x - t| ^ p ∂μ) (Icc (pMean μ p) a) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht ↦ ?_
        rw [interior_Icc, mem_Ioo] at ht
        rw [(hderiv t).deriv]
        exact mul_pos (by linarith) ((pMean_lt_iff hp1 hp_dom).mp ht.1)
      exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  refine ⟨fun a ↦ ?_, hstrict⟩
  rcases eq_or_ne a (pMean μ p) with rfl | hne
  · exact le_rfl
  · exact (hstrict a hne).le

/-! ### 3. Uniquely defined median, mode, true skewness, and stochastic dominance -/

/-- A probability measure $\mu$ has a uniquely defined median $m$ if $F_\mu(m) = 1/2$,
$F_\mu(x) < 1/2$ for $x < m$, and $F_\mu(x) > 1/2$ for $x > m$. -/
def HasUniqueMedian (μ : Measure ℝ) (m : ℝ) : Prop :=
  cdf μ m = 1 / 2 ∧ (∀ x < m, cdf μ x < 1 / 2) ∧ ∀ x > m, 1 / 2 < cdf μ x

/-- Defining characterization of `HasUniqueMedian`. -/
@[simp, grind =]
theorem hasUniqueMedian_iff {μ : Measure ℝ} {m : ℝ} :
    HasUniqueMedian μ m ↔
      cdf μ m = 1 / 2 ∧ (∀ x < m, cdf μ x < 1 / 2) ∧ ∀ x > m, 1 / 2 < cdf μ x := by
  rfl

/-- If $\mu$ has unique median $m$, then `pMean μ 1 = m`. -/
theorem pMean_one_eq_of_hasUniqueMedian {μ : Measure ℝ} {m : ℝ}
    (hm : HasUniqueMedian μ m) : pMean μ 1 = m := by
  rw [pMean_one]
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [Measure.quantile_le_iff μ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
  constructor
  · intro hx
    by_contra hlt
    push Not at hlt
    linarith [hm.2.1 x hlt]
  · intro hmx
    rcases eq_or_lt_of_le hmx with rfl | hlt
    · exact hm.1.ge
    · exact (hm.2.2 x hlt).le

/-- A density $f$ on an interval $I$ has unique mode $\nu_0 \in I$ if $f(x) < f(\nu_0)$ for every
$x \in I$ with $x \ne \nu_0$. -/
def IsUniqueMode (f : ℝ → ℝ) (I : Set ℝ) (ν₀ : ℝ) : Prop :=
  ν₀ ∈ I ∧ ∀ x ∈ I, x ≠ ν₀ → f x < f ν₀

/-- Defining characterization of `IsUniqueMode`. -/
@[simp, grind =]
theorem isUniqueMode_iff {f : ℝ → ℝ} {I : Set ℝ} {ν₀ : ℝ} :
    IsUniqueMode f I ν₀ ↔ ν₀ ∈ I ∧ ∀ x ∈ I, x ≠ ν₀ → f x < f ν₀ := by
  rfl

/-- True positive skewness on $\mathcal{D}_\mu \cap [1, \infty)$:
$\mathcal{D}_\mu$ has nonempty interior and $p \mapsto \nu_p(\mu)$ is strictly increasing on
$\mathcal{D}_\mu$. -/
def IsTrulyPositivelySkewedOnDomain (μ : Measure ℝ) : Prop :=
  (interior (pMeanDomain μ)).Nonempty ∧ StrictMonoOn (pMean μ) (pMeanDomain μ)

/-- Defining characterization of `IsTrulyPositivelySkewedOnDomain`. -/
@[simp, grind =]
theorem isTrulyPositivelySkewedOnDomain_iff {μ : Measure ℝ} :
    IsTrulyPositivelySkewedOnDomain μ ↔
      (interior (pMeanDomain μ)).Nonempty ∧ StrictMonoOn (pMean μ) (pMeanDomain μ) := by
  rfl

/-- True mode positive skewness (the standing definition of "true positive skewness" for
unimodal distributions in Kovchegov–Negrón–Pertel–Wang):
$\nu_p(\mu)$ is strictly increasing on $\mathcal{D}_\mu$ (with nonempty interior) and
$\nu_0 < \nu_p(\mu)$ for every $p \in \mathcal{D}_\mu$. -/
def IsTrulyPositivelySkewed (μ : Measure ℝ) (ν₀ : ℝ) : Prop :=
  IsTrulyPositivelySkewedOnDomain μ ∧ ∀ p ∈ pMeanDomain μ, ν₀ < pMean μ p

/-- Defining characterization of `IsTrulyPositivelySkewed`. -/
@[simp, grind =]
theorem isTrulyPositivelySkewed_iff {μ : Measure ℝ} {ν₀ : ℝ} :
    IsTrulyPositivelySkewed μ ν₀ ↔
      IsTrulyPositivelySkewedOnDomain μ ∧ ∀ p ∈ pMeanDomain μ, ν₀ < pMean μ p := by
  rfl

/-- True negative skewness on $\mathcal{D}_\mu$: $\mathcal{D}_\mu$ has nonempty interior and
$p \mapsto \nu_p(\mu)$ is strictly decreasing on $\mathcal{D}_\mu$. -/
def IsTrulyNegativelySkewedOnDomain (μ : Measure ℝ) : Prop :=
  (interior (pMeanDomain μ)).Nonempty ∧ StrictAntiOn (pMean μ) (pMeanDomain μ)

/-- Defining characterization of `IsTrulyNegativelySkewedOnDomain`. -/
@[simp, grind =]
theorem isTrulyNegativelySkewedOnDomain_iff {μ : Measure ℝ} :
    IsTrulyNegativelySkewedOnDomain μ ↔
      (interior (pMeanDomain μ)).Nonempty ∧ StrictAntiOn (pMean μ) (pMeanDomain μ) := by
  rfl

/-- True mode negative skewness for unimodal distributions with unique mode $\nu_0$. -/
def IsTrulyNegativelySkewed (μ : Measure ℝ) (ν₀ : ℝ) : Prop :=
  IsTrulyNegativelySkewedOnDomain μ ∧ ∀ p ∈ pMeanDomain μ, pMean μ p < ν₀

/-- Defining characterization of `IsTrulyNegativelySkewed`. -/
@[simp, grind =]
theorem isTrulyNegativelySkewed_iff {μ : Measure ℝ} {ν₀ : ℝ} :
    IsTrulyNegativelySkewed μ ν₀ ↔
      IsTrulyNegativelySkewedOnDomain μ ∧ ∀ p ∈ pMeanDomain μ, pMean μ p < ν₀ := by
  rfl

/-- True non-negative skewness: $p \mapsto \nu_p(\mu)$ is non-decreasing on
$\mathcal{D}_\mu$. -/
def IsTrulyNonnegativelySkewed (μ : Measure ℝ) : Prop :=
  MonotoneOn (pMean μ) (pMeanDomain μ)

/-- Defining characterization of `IsTrulyNonnegativelySkewed`. -/
@[simp, grind =]
theorem isTrulyNonnegativelySkewed_iff {μ : Measure ℝ} :
    IsTrulyNonnegativelySkewed μ ↔ MonotoneOn (pMean μ) (pMeanDomain μ) := by
  rfl

/-- A probability measure $\mu$ is symmetric about $c$ if its pushforward under $x \mapsto 2c - x$
equals $\mu$. -/
def IsSymmetricMeasure (μ : Measure ℝ) (c : ℝ) : Prop :=
  μ.map (fun x ↦ 2 * c - x) = μ

/-- Defining characterization of `IsSymmetricMeasure`. -/
@[simp, grind =]
theorem isSymmetricMeasure_iff {μ : Measure ℝ} {c : ℝ} :
    IsSymmetricMeasure μ c ↔ μ.map (fun x ↦ 2 * c - x) = μ := by
  rfl

/-- For a measure symmetric about $c$, $\nu_p(\mu) = c$ for all
$p \in \mathcal{D}_\mu \cap (1,\infty)$. -/
theorem pMean_eq_of_isSymmetricMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {c p : ℝ}
    (hsym : IsSymmetricMeasure μ c) (hp1 : 1 < p) (hp : p ∈ pMeanDomain μ) :
    pMean μ p = c := by
  rw [pMean_eq_iff hp1 hp, pMeanBalance_def]
  have hmeas : Measurable (fun x : ℝ ↦ 2 * c - x) := measurable_const.sub measurable_id
  have h1 : ∫ x, (max (c - x) 0) ^ (p - 1) ∂μ = ∫ x, (max (x - c) 0) ^ (p - 1) ∂μ := by
    conv_lhs => rw [← hsym]
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    congr 1; ext x
    ring_nf
  rw [h1, sub_self]


/-- First-order stochastic dominance: $\mu$ stochastically dominates $\eta$ if
$F_\mu(x) \le F_\eta(x)$ for every $x \in \mathbb{R}$. -/
def IsStochasticDominance (μ η : Measure ℝ) : Prop :=
  ∀ x : ℝ, cdf μ x ≤ cdf η x

/-- Defining characterization of `IsStochasticDominance`. -/
@[simp, grind =]
theorem isStochasticDominance_iff {μ η : Measure ℝ} :
    IsStochasticDominance μ η ↔ ∀ x : ℝ, cdf μ x ≤ cdf η x := by
  rfl

/-- Strict first-order stochastic dominance: $\mu$ strictly
stochastically dominates $\eta$ if $F_\mu(x) \le F_\eta(x)$ for all $x \in \mathbb{R}$ and
$F_\mu(x_0) < F_\eta(x_0)$ for some $x_0 \in \mathbb{R}$. -/
def IsStrictStochasticDominance (μ η : Measure ℝ) : Prop :=
  (∀ x : ℝ, cdf μ x ≤ cdf η x) ∧ ∃ x₀ : ℝ, cdf μ x₀ < cdf η x₀

/-- Defining characterization of `IsStrictStochasticDominance`. -/
@[simp, grind =]
theorem isStrictStochasticDominance_iff {μ η : Measure ℝ} :
    IsStrictStochasticDominance μ η ↔
      (∀ x : ℝ, cdf μ x ≤ cdf η x) ∧ ∃ x₀ : ℝ, cdf μ x₀ < cdf η x₀ := by
  rfl


/-- Every truly positively skewed probability measure on $\mathcal{D}_\mu$ is truly non-negatively
skewed. -/
theorem isTrulyNonnegativelySkewed_of_isTrulyPositivelySkewedOnDomain {μ : Measure ℝ}
    (h : IsTrulyPositivelySkewedOnDomain μ) : IsTrulyNonnegativelySkewed μ :=
  h.2.monotoneOn

/-- If $\mu$ is symmetric about $c$ and has unique median $c$, then $\nu_p(\mu) = c$ for every
$p \in \mathcal{D}_\mu$. -/
theorem pMean_eq_of_isSymmetricMeasure_of_hasUniqueMedian {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c p : ℝ} (hsym : IsSymmetricMeasure μ c) (hm : HasUniqueMedian μ c) (hp : p ∈ pMeanDomain μ) :
    pMean μ p = c :=
  (eq_or_lt_of_le hp.1).elim (fun h1 ↦ h1 ▸ pMean_one_eq_of_hasUniqueMedian hm)
    (fun hp1 ↦ pMean_eq_of_isSymmetricMeasure hsym hp1 hp)

/-- Every probability measure symmetric about $c$ with unique median $c$ is truly non-negatively
skewed. -/
theorem isTrulyNonnegativelySkewed_of_isSymmetricMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c : ℝ} (hsym : IsSymmetricMeasure μ c) (hm : HasUniqueMedian μ c) :
    IsTrulyNonnegativelySkewed μ := fun _ hp _ hq _ ↦ by
  rw [pMean_eq_of_isSymmetricMeasure_of_hasUniqueMedian hsym hm hp,
    pMean_eq_of_isSymmetricMeasure_of_hasUniqueMedian hsym hm hq]

/-! ### 6. Pearson's skewness coefficients and sign unification (Section 1) -/

/-- Pearson's moment coefficient of skewness (standardized third central moment)
$\gamma(\mu) = (\int (x - \int y\,d\mu)^3\,d\mu) / (\sqrt{\mathrm{Var}[\mathrm{id}; \mu]})^3$. -/
def pearsonMomentSkewness (μ : Measure ℝ) : ℝ :=
  (∫ x, (x - ∫ y, y ∂μ) ^ 3 ∂μ) / (Real.sqrt (variance id μ)) ^ 3

/-- Defining equation for `pearsonMomentSkewness`. -/
theorem pearsonMomentSkewness_def (μ : Measure ℝ) :
    pearsonMomentSkewness μ =
      (∫ x, (x - ∫ y, y ∂μ) ^ 3 ∂μ) / (Real.sqrt (variance id μ)) ^ 3 := by rfl

/-- Pearson's first skewness coefficient
$(\int x\,d\mu - \nu_0) / \sqrt{\mathrm{Var}[\mathrm{id}; \mu]}$ with respect to mode $\nu_0$. -/
def pearsonFirstSkewness (μ : Measure ℝ) (ν₀ : ℝ) : ℝ :=
  ((∫ x, x ∂μ) - ν₀) / Real.sqrt (variance id μ)

/-- Defining equation for `pearsonFirstSkewness`. -/
theorem pearsonFirstSkewness_def (μ : Measure ℝ) (ν₀ : ℝ) :
    pearsonFirstSkewness μ ν₀ = ((∫ x, x ∂μ) - ν₀) / Real.sqrt (variance id μ) := by rfl

/-- Pearson's second skewness coefficient
$3 (\int x\,d\mu - \nu_1(\mu)) / \sqrt{\mathrm{Var}[\mathrm{id}; \mu]}$. -/
def pearsonSecondSkewness (μ : Measure ℝ) : ℝ :=
  3 * ((∫ x, x ∂μ) - pMean μ 1) / Real.sqrt (variance id μ)

/-- Defining equation for `pearsonSecondSkewness`. -/
theorem pearsonSecondSkewness_def (μ : Measure ℝ) :
    pearsonSecondSkewness μ = 3 * ((∫ x, x ∂μ) - pMean μ 1) / Real.sqrt (variance id μ) := by rfl

/-- For a real probability measure with positive variance, Pearson's first skewness coefficient
with respect to $\nu_0$ is positive if and only if $\nu_0 < \nu_2(\mu)$. -/
theorem pearsonFirstSkewness_pos_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν₀ : ℝ}
    (hvar : 0 < variance id μ) : 0 < pearsonFirstSkewness μ ν₀ ↔ ν₀ < pMean μ 2 := by
  have hint : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable hvar.ne').integrable
      one_le_two
  rw [pearsonFirstSkewness_def, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hvar),
    pMean_two hint, sub_pos]

/-- For a real probability measure with positive variance, Pearson's second skewness coefficient
is positive if and only if $\nu_1(\mu) < \nu_2(\mu)$. -/
theorem pearsonSecondSkewness_pos_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hvar : 0 < variance id μ) : 0 < pearsonSecondSkewness μ ↔ pMean μ 1 < pMean μ 2 := by
  have hint : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable hvar.ne').integrable
      one_le_two
  rw [pearsonSecondSkewness_def, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hvar),
    mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 3), pMean_two hint, sub_pos]

/-- At $p = 4$, if $4 \in \mathcal{D}_\mu$ then the balance functional evaluated at the mean
$\nu_2(\mu)$ equals the negated third central moment $-\int (x - \int y\,d\mu)^3\,d\mu(x)$. -/
theorem pMeanBalance_four_eq_neg_third_central_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp4 : (4 : ℝ) ∈ pMeanDomain μ) :
    pMeanBalance μ 4 (pMean μ 2) = -∫ x, (x - ∫ y, y ∂μ) ^ 3 ∂μ := by
  have hp2 : (2 : ℝ) ∈ pMeanDomain μ := mem_pMeanDomain_of_le (by norm_num) (by norm_num) hp4
  have hint : Integrable (fun x : ℝ ↦ x) μ :=
    hp2.2.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one])
  rw [pMean_two hint, pMeanBalance_def,
    ← integral_sub (integrable_posPart_sub_left_rpow hp4 _) (integrable_posPart_sub_rpow hp4 _),
    ← integral_neg]
  congr 1; ext x
  rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  rcases le_total x (∫ y, y ∂μ) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring

/-- For a real probability measure with $4 \in \mathcal{D}_\mu$, the third central moment is
positive if and only if $\nu_2(\mu) < \nu_4(\mu)$. -/
theorem third_central_moment_pos_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp4 : (4 : ℝ) ∈ pMeanDomain μ) :
    0 < ∫ x, (x - ∫ y, y ∂μ) ^ 3 ∂μ ↔ pMean μ 2 < pMean μ 4 := by
  rw [lt_pMean_iff (by norm_num) hp4, pMeanBalance_four_eq_neg_third_central_moment hp4,
    neg_lt_zero]

/-- For a real probability measure with $4 \in \mathcal{D}_\mu$ and positive variance, Pearson's
moment coefficient of skewness is positive if and only if $\nu_2(\mu) < \nu_4(\mu)$. -/
theorem pearsonMomentSkewness_pos_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp4 : (4 : ℝ) ∈ pMeanDomain μ) (hvar : 0 < variance id μ) :
    0 < pearsonMomentSkewness μ ↔ pMean μ 2 < pMean μ 4 := by
  rw [pearsonMomentSkewness_def, div_pos_iff_of_pos_right (pow_pos (Real.sqrt_pos.mpr hvar) 3),
    third_central_moment_pos_iff hp4]

/-- Sign unification under true positive skewness: if $\mu$ is truly positively skewed with mode
$\nu_0$, $4 \in \mathcal{D}_\mu$, and $\mu$ has positive variance, then
$\nu_0 < \nu_1(\mu) < \nu_2(\mu) < \nu_4(\mu)$ and Pearson's first, second, and moment skewness
coefficients are all strictly positive. -/
theorem pearson_skewness_pos_of_isTrulyPositivelySkewed {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν₀ : ℝ} (hskew : IsTrulyPositivelySkewed μ ν₀) (hp4 : (4 : ℝ) ∈ pMeanDomain μ)
    (hvar : 0 < variance id μ) :
    ν₀ < pMean μ 1 ∧ pMean μ 1 < pMean μ 2 ∧ pMean μ 2 < pMean μ 4 ∧
      0 < pearsonFirstSkewness μ ν₀ ∧ 0 < pearsonSecondSkewness μ ∧
      0 < pearsonMomentSkewness μ := by
  have hp1 : (1 : ℝ) ∈ pMeanDomain μ := one_mem_pMeanDomain μ
  have hp2 : (2 : ℝ) ∈ pMeanDomain μ := mem_pMeanDomain_of_le (by norm_num) (by norm_num) hp4
  have h01 : ν₀ < pMean μ 1 := hskew.2 1 hp1
  have h12 : pMean μ 1 < pMean μ 2 := hskew.1.2 hp1 hp2 (by norm_num)
  have h24 : pMean μ 2 < pMean μ 4 := hskew.1.2 hp2 hp4 (by norm_num)
  exact ⟨h01, h12, h24, (pearsonFirstSkewness_pos_iff hvar).mpr (h01.trans h12),
    (pearsonSecondSkewness_pos_iff hvar).mpr h12,
    (pearsonMomentSkewness_pos_iff hp4 hvar).mpr h24⟩


end Papers.arxiv_2209_11139

end
