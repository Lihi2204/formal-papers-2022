module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_11315.DiscountKernel
public import TauCeti.Probability.Finance.BlackScholes.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Discrete and Continuous-Time Dye Threshold Equations

This module formalizes Section 3 and Section 3.1–3.2 of the paper on canonical probability
measure spaces (`MeasureTheory.ProbabilityMeasure ℝ` / `ProbabilityTheory.gaussianReal`),
connecting Dye's discrete-time non-disclosure indifference equation directly to Black–Scholes
lognormal risk-neutral put pricing (`TauCeti.BlackScholes`) and continuous-time passing to the
Poisson limit.

## Main declarations

- `Papers.arxiv_2210_11315.nonDisclosureVal`: the market valuation conditional on no disclosure
  at cutoff $\gamma$ under arrival probability $q$, prior mean $\gamma_t$, and partial-disclosure
  probability $\pi \in [0, 1]$, defined as $(p \gamma_t + \pi q \int_{[0,\gamma]} x\,d\mu) /
  (p + \pi q \mu([0, \gamma]))$.
- `Papers.arxiv_2210_11315.dyeThreshold_iff_put`,
  `Papers.arxiv_2210_11315.dyeThreshold_eq_riskNeutral`,
  `Papers.arxiv_2210_11315.integral_cdf_eq_protectivePut`: equivalence between `(indif)`,
  repaired `(cond)` / `(cond-π)`, `(put)`, `(r-n val)`, and Section 3 (ii)–(iii).
- `Papers.arxiv_2210_11315.minimum_principle_nonDisclosureVal`,
  `Papers.arxiv_2210_11315.strictMin_nonDisclosureVal`: Section 3 (i) Minimum Principle, showing
  that the Dye threshold $\gamma_s$ globally minimizes the non-disclosure valuation $W(\gamma)$ on
  $[0, \infty)$ under $\pi = 1$, strictly whenever $\mu$ charges the intervening interval.
- `Papers.arxiv_2210_11315.lognormal_protectivePut_eq`,
  `Papers.arxiv_2210_11315.tendsto_discreteLimit_protectivePut`: exact Black–Scholes evaluation
  $\mathbb{E}[(\gamma_t - X_s)^+] = \gamma_t (2\Phi(\sigma\sqrt{\Delta t}/2) - 1)$
  via `TauCeti.BlackScholes.riskNeutralPrice_put`, and Poisson-limit derivation of `(cont-eq)`.
- `Papers.arxiv_2210_11315.printed_cond_eq_counterexample`: explicit counterexample on
  $\mu = \frac{1}{2}(\delta_1 + \delta_3)$ demonstrating the missing factor $q$ in printed
  `(cond)` and `(cond-π)` (`lines 651–652, 681–682`).

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 3 (i) (`lines 588–594`): `minimum_principle_nonDisclosureVal`,
  `strictMin_nonDisclosureVal`.
- Section 3 (ii)–(iii) (`lines 595–621`): `dyeThreshold_eq_riskNeutral`,
  `dyeThreshold_iff_protectivePut`, `integral_cdf_eq_protectivePut`.
- Section 3.1 (`lines 624–686`): `nonDisclosureVal`, `dyeThreshold_iff_put`,
  `dyeThreshold_eq_riskNeutral`, `printed_cond_eq_counterexample`.
- Section 3.2 (`lines 687–733`): `lognormal_protectivePut_eq`, `continuousTime_protectivePut_rate`,
  `tendsto_lognormal_protectivePut`, `tendsto_discreteLimit_protectivePut`.

## Formalization Notes

In `arXiv:2210.11315v2` (`lines 651–652, 681–682`), equations `(cond)` and `(cond-π)` omit the
factor $q$ in the denominator (`p + Q_t(gamma_s)` instead of `p + q Q_t(gamma_s)`, and
`p + pi Q_t(gamma_s)` instead of `p + pi q Q_t(gamma_s)`). The repaired formulas match `(indif)`,
`(put)`, and `(r-n val)`, and `printed_cond_eq_counterexample` exhibits the discrepancy.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal

namespace Papers.arxiv_2210_11315

/-! ### Non-disclosure valuation, `(indif)`, `(cond-pi)`, `(put)`, `(r-n val)` -/

/-- Market conditional expectation given no disclosure at threshold $\gamma$, when private news
arrives with probability $q$ (with $p = 1 - q$), management follows sparing threshold reporting
with probability $\pi \in [0, 1]$, and $\mu$ is the conditional probability law of $X_s$ on
$[0, \infty)$:
$$W_\pi(\gamma) = \frac{(1 - q)\gamma_t + \pi q \int_{[0,\gamma]} x\,d\mu(x)}
  {(1 - q) + \pi q \mu([0, \gamma])}.$$ -/
def nonDisclosureVal (μ : Measure ℝ) (q pi γt γ : ℝ) : ℝ :=
  ((1 - q) * γt + pi * q * ∫ x in Icc 0 γ, x ∂μ) /
    ((1 - q) + pi * q * μ.real (Icc 0 γ))

/-- Unfolding lemma for `nonDisclosureVal`. -/
theorem nonDisclosureVal_def (μ : Measure ℝ) (q pi γt γ : ℝ) :
    nonDisclosureVal μ q pi γt γ =
      ((1 - q) * γt + pi * q * ∫ x in Icc 0 γ, x ∂μ) /
        ((1 - q) + pi * q * μ.real (Icc 0 γ)) :=
  rfl

/-- At $\pi = 0$ (candid reporting), `nonDisclosureVal` equals $\gamma_t$ whenever $q < 1$
(`line 685`). -/
@[simp]
theorem nonDisclosureVal_zero_pi (μ : Measure ℝ) {q : ℝ} (hq : q < 1) (γt γ : ℝ) :
    nonDisclosureVal μ q 0 γt γ = γt := by
  rw [nonDisclosureVal_def]
  have hp : 1 - q ≠ 0 := (sub_pos.2 hq).ne'
  simp only [zero_mul, add_zero]
  field_simp [hp]

/-- Positivity of the denominator in `nonDisclosureVal`. -/
theorem nonDisclosureVal_denom_pos (μ : Measure ℝ)
    {q pi : ℝ} (hq1 : q < 1) (hq0 : 0 ≤ q) (hpi0 : 0 ≤ pi) (γ : ℝ) :
    0 < (1 - q) + pi * q * μ.real (Icc 0 γ) := by
  have hp : 0 < 1 - q := sub_pos.2 hq1
  have hm : 0 ≤ μ.real (Icc 0 γ) := measureReal_nonneg
  positivity

private lemma setIntegral_sub_const_right (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : Set ℝ) (c : ℝ) (hint : IntegrableOn id s μ) :
    ∫ x in s, (c - x) ∂μ = c * μ.real s - ∫ x in s, x ∂μ := by
  have h : ∫ x in s, ((fun _ : ℝ ↦ c) x - id x) ∂μ =
      ∫ x in s, (fun _ : ℝ ↦ c) x ∂μ - ∫ x in s, id x ∂μ :=
    integral_sub integrableOn_const hint
  have hconst : ∫ x in s, (fun _ : ℝ ↦ c) x ∂μ = c * μ.real s := by
    rw [setIntegral_const, smul_eq_mul, mul_comm c]
  have hid : (∫ x in s, id x ∂μ) = ∫ x in s, x ∂μ := rfl
  rw [hconst, hid] at h
  exact h

private lemma setIntegral_sub_const_left (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : Set ℝ) (c : ℝ) (hint : IntegrableOn id s μ) :
    ∫ x in s, (x - c) ∂μ = ∫ x in s, x ∂μ - c * μ.real s := by
  have h : ∫ x in s, (id x - (fun _ : ℝ ↦ c) x) ∂μ =
      ∫ x in s, id x ∂μ - ∫ x in s, (fun _ : ℝ ↦ c) x ∂μ :=
    integral_sub hint integrableOn_const
  have hconst : ∫ x in s, (fun _ : ℝ ↦ c) x ∂μ = c * μ.real s := by
    rw [setIntegral_const, smul_eq_mul, mul_comm c]
  have hid : (∫ x in s, id x ∂μ) = ∫ x in s, x ∂μ := rfl
  rw [hconst, hid] at h
  exact h

/-- Identity relating `nonDisclosureVal μ q pi γt γ - γ` to the protective-put integral
$\int_{[0,\gamma]} (\gamma - x)\,d\mu(x)$ (`lines 650–662, 680–683`). -/
theorem nonDisclosureVal_sub_self_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q pi γt γ : ℝ} (hq1 : q < 1) (hq0 : 0 ≤ q) (hpi0 : 0 ≤ pi)
    (hint : IntegrableOn id (Icc 0 γ) μ) :
    nonDisclosureVal μ q pi γt γ - γ =
      ((1 - q) * (γt - γ) - pi * q * ∫ x in Icc 0 γ, (γ - x) ∂μ) /
        ((1 - q) + pi * q * μ.real (Icc 0 γ)) := by
  have hden : (1 - q) + pi * q * μ.real (Icc 0 γ) ≠ 0 :=
    (nonDisclosureVal_denom_pos μ hq1 hq0 hpi0 γ).ne'
  have hsplit := setIntegral_sub_const_right μ (Icc 0 γ) γ hint
  rw [nonDisclosureVal_def, div_sub' hden, hsplit]
  congr 1
  ring

/-- Equivalence between `(indif)` / repaired `(cond-π)` and the protective-put equation `(put)`
(`lines 630, 651–659, 681–685`):
`nonDisclosureVal μ q pi γt γs = γs` iff
`(1 - q) * (γt - γs) = pi * q * ∫ x in Icc 0 γs, (γs - x) ∂μ`. -/
theorem dyeThreshold_iff_put (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q pi γt γs : ℝ} (hq1 : q < 1) (hq0 : 0 ≤ q) (hpi0 : 0 ≤ pi)
    (hint : IntegrableOn id (Icc 0 γs) μ) :
    nonDisclosureVal μ q pi γt γs = γs ↔
      (1 - q) * (γt - γs) = pi * q * ∫ x in Icc 0 γs, (γs - x) ∂μ := by
  have hden := nonDisclosureVal_denom_pos μ hq1 hq0 hpi0 γs
  have hdiff := nonDisclosureVal_sub_self_eq (γt := γt) μ hq1 hq0 hpi0 hint
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff]
  constructor
  · rintro (hnum | h0)
    · linarith
    · exact absurd h0 hden.ne'
  · intro heq
    left
    linarith

/-- Specialization of `dyeThreshold_iff_put` to $\pi = 1$ giving Section 3 (iii) Interim
discount put form `(1 - q) / q * (γt - γs) = ∫ x in [0, γs], (γs - x) dμ` (`lines 614–616`). -/
theorem dyeThreshold_iff_protectivePut (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q γt γs : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hint : IntegrableOn id (Icc 0 γs) μ) :
    nonDisclosureVal μ q 1 γt γs = γs ↔
      (1 - q) / q * (γt - γs) = ∫ x in Icc 0 γs, (γs - x) ∂μ := by
  rw [dyeThreshold_iff_put μ hq1 hq0.le zero_le_one hint, one_mul]
  constructor <;> intro h
  · rw [div_mul_eq_mul_div, div_eq_iff hq0.ne']
    linarith
  · rw [div_mul_eq_mul_div, div_eq_iff hq0.ne'] at h
    linarith

/-- Risk-neutral valuation consistency `(r-n val)` / Section 3 (ii) (`lines 595–600, 665–674`):
when $\gamma_t = \mathbb{E}[X_s]$ for a law $\mu$ supported on $[0, \infty)$ and
`nonDisclosureVal μ q 1 γt γs = γs`, decomposing into disclosure
($\tau_D = q \mu((\gamma_s,\infty))$) and non-disclosure ($\tau_{ND} = 1 - \tau_D$) satisfies
$\gamma_t = q \int_{(\gamma_s,\infty)} x\,d\mu + (1 - q \mu((\gamma_s,\infty)))\gamma_s$. -/
theorem dyeThreshold_eq_riskNeutral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q γt γs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hγs : 0 ≤ γs)
    (hsupp : μ (Iio 0) = 0) (hint : Integrable id μ)
    (hmean : ∫ x, x ∂μ = γt)
    (heq : nonDisclosureVal μ q 1 γt γs = γs) :
    γt = q * ∫ x in Ioi γs, x ∂μ + (1 - q * μ.real (Ioi γs)) * γs := by
  have hput := (dyeThreshold_iff_put μ hq1 hq0 zero_le_one hint.integrableOn).1 heq
  have hdisj : Disjoint (Icc 0 γs) (Ioi γs) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_lt_of_ge hx1.2 hx2
  have hunion : Icc 0 γs ∪ Ioi γs = Ici 0 := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioi, mem_Ici]
    constructor
    · rintro (⟨h0, _⟩ | hgt)
      · exact h0
      · exact hγs.trans hgt.le
    · intro h0
      rcases le_or_gt x γs with hle | hgt
      · left; exact ⟨h0, hle⟩
      · right; exact hgt
  have hIci_int : ∫ x in Ici 0, x ∂μ = γt := by
    have hcompl : (Ici (0 : ℝ))ᶜ = Iio 0 := by ext x; simp
    have hzero : ∫ x in (Ici (0 : ℝ))ᶜ, x ∂μ = 0 := by
      rw [hcompl]
      exact setIntegral_measure_zero id hsupp
    have hadd := integral_add_compl (s := Ici (0 : ℝ)) measurableSet_Ici hint
    change (∫ x in Ici 0, x ∂μ) + (∫ x in (Ici 0)ᶜ, x ∂μ) = ∫ x, x ∂μ at hadd
    rw [hzero, add_zero] at hadd
    exact hadd.trans hmean
  have hsplit_int : ∫ x in Icc 0 γs, x ∂μ + ∫ x in Ioi γs, x ∂μ = γt := by
    have hu := setIntegral_union (f := id) hdisj measurableSet_Ioi
      hint.integrableOn hint.integrableOn
    simpa only [id_eq, hunion, hIci_int] using hu.symm
  have hm_Ici : μ.real (Ici (0 : ℝ)) = 1 := by
    have hcompl : (Ici (0 : ℝ))ᶜ = Iio 0 := by ext x; simp
    have hprob := measureReal_add_measureReal_compl (μ := μ) (s := Ici (0 : ℝ)) measurableSet_Ici
    have hzero : μ.real (Iio (0 : ℝ)) = 0 := by simp [measureReal_def, hsupp]
    rw [hcompl, hzero, add_zero, probReal_univ] at hprob
    exact hprob
  have hm_split : μ.real (Icc 0 γs) + μ.real (Ioi γs) = 1 := by
    rw [← measureReal_union hdisj measurableSet_Ioi, hunion, hm_Ici]
  have hconst := setIntegral_sub_const_right μ (Icc 0 γs) γs hint.integrableOn
  rw [one_mul, hconst] at hput
  have hq : q * (γs * μ.real (Icc 0 γs) - ∫ x in Icc 0 γs, x ∂μ) =
      q * γs * (1 - μ.real (Ioi γs)) - q * (γt - ∫ x in Ioi γs, x ∂μ) := by
    have hm1 : μ.real (Icc 0 γs) = 1 - μ.real (Ioi γs) := by linarith
    have hi1 : ∫ x in Icc 0 γs, x ∂μ = γt - ∫ x in Ioi γs, x ∂μ := by linarith
    rw [hm1, hi1]
    ring
  rw [hq] at hput
  linarith

/-- **Section 3 (i) Minimum Principle** (`lines 588–594`): for $\pi = 1$, $0 \le q < 1$, and a
probability law $\mu$ with finite mean, any solution $\gamma_s$ of
`nonDisclosureVal μ q 1 γt γs = γs` globally minimizes
`nonDisclosureVal μ q 1 γt ·` over all $\gamma \in \mathbb{R}$. -/
theorem minimum_principle_nonDisclosureVal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q γt γs γ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hint : Integrable id μ)
    (heq : nonDisclosureVal μ q 1 γt γs = γs) :
    nonDisclosureVal μ q 1 γt γs ≤ nonDisclosureVal μ q 1 γt γ := by
  have hden_pos : 0 < (1 - q) + 1 * q * μ.real (Icc 0 γ) :=
    nonDisclosureVal_denom_pos μ hq1 hq0 zero_le_one γ
  have hdiff_id : ((1 - q) + 1 * q * μ.real (Icc 0 γ)) *
      (nonDisclosureVal μ q 1 γt γ - γs) =
      (1 - q) * (γt - γs) + q * ∫ x in Icc 0 γ, (x - γs) ∂μ := by
    rw [nonDisclosureVal_def]
    have hsub := setIntegral_sub_const_left μ (Icc 0 γ) γs hint.integrableOn
    rw [div_sub' hden_pos.ne', mul_div_cancel₀ _ hden_pos.ne', hsub]
    ring
  have hput := (dyeThreshold_iff_put μ hq1 hq0 zero_le_one hint.integrableOn).1 heq
  rw [one_mul] at hput
  have hneg_put : (1 - q) * (γt - γs) = q * ∫ x in Icc 0 γs, (γs - x) ∂μ := hput
  have hsign : 0 ≤ (1 - q) * (γt - γs) + q * ∫ x in Icc 0 γ, (x - γs) ∂μ := by
    rw [hneg_put]
    have hint_diff : 0 ≤ ∫ x in Icc 0 γs, (γs - x) ∂μ + ∫ x in Icc 0 γ, (x - γs) ∂μ := by
      have hi1 : IntegrableOn (fun x ↦ γs - x) (Icc 0 γs) μ :=
        (integrable_const γs).integrableOn.sub hint.integrableOn
      have hi2 : IntegrableOn (fun x ↦ x - γs) (Icc 0 γ) μ :=
        hint.integrableOn.sub (integrable_const γs).integrableOn
      rcases le_or_gt γ γs with hle | hgt
      · have hsub : Icc 0 γ ⊆ Icc 0 γs := Icc_subset_Icc_right hle
        have hs_eq : ∫ x in Icc 0 γs, (γs - x) ∂μ =
            ∫ x in Icc 0 γ, (γs - x) ∂μ + ∫ x in (Icc 0 γs \ Icc 0 γ), (γs - x) ∂μ := by
          have hi1a : IntegrableOn (fun x ↦ γs - x) (Icc 0 γ) μ := hi1.mono_set hsub
          have hi1b : IntegrableOn (fun x ↦ γs - x) (Icc 0 γs \ Icc 0 γ) μ :=
            hi1.mono_set Set.sdiff_subset
          rw [← setIntegral_union disjoint_sdiff_self_right
            (measurableSet_Icc.diff measurableSet_Icc) hi1a hi1b, Set.union_sdiff_cancel hsub]
        have h1 : ∫ x in Icc 0 γ, (γs - x) ∂μ + ∫ x in Icc 0 γ, (x - γs) ∂μ = 0 := by
          have hi1a : IntegrableOn (fun x ↦ γs - x) (Icc 0 γ) μ := hi1.mono_set hsub
          rw [← integral_add hi1a hi2]
          simp
        have h2 : 0 ≤ ∫ x in (Icc 0 γs \ Icc 0 γ), (γs - x) ∂μ := by
          refine setIntegral_nonneg (measurableSet_Icc.diff measurableSet_Icc) fun x hx ↦ ?_
          linarith [hx.1.2]
        linarith
      · have hsub : Icc 0 γs ⊆ Icc 0 γ := Icc_subset_Icc_right hgt.le
        have hg_eq : ∫ x in Icc 0 γ, (x - γs) ∂μ =
            ∫ x in Icc 0 γs, (x - γs) ∂μ + ∫ x in (Icc 0 γ \ Icc 0 γs), (x - γs) ∂μ := by
          have hi2a : IntegrableOn (fun x ↦ x - γs) (Icc 0 γs) μ := hi2.mono_set hsub
          have hi2b : IntegrableOn (fun x ↦ x - γs) (Icc 0 γ \ Icc 0 γs) μ :=
            hi2.mono_set Set.sdiff_subset
          rw [← setIntegral_union disjoint_sdiff_self_right
            (measurableSet_Icc.diff measurableSet_Icc) hi2a hi2b, Set.union_sdiff_cancel hsub]
        have h1 : ∫ x in Icc 0 γs, (γs - x) ∂μ + ∫ x in Icc 0 γs, (x - γs) ∂μ = 0 := by
          have hi2a : IntegrableOn (fun x ↦ x - γs) (Icc 0 γs) μ := hi2.mono_set hsub
          rw [← integral_add hi1 hi2a]
          simp
        have h2 : 0 ≤ ∫ x in (Icc 0 γ \ Icc 0 γs), (x - γs) ∂μ := by
          refine setIntegral_nonneg (measurableSet_Icc.diff measurableSet_Icc) fun x hx ↦ ?_
          have hnot : ¬ (0 ≤ x ∧ x ≤ γs) := fun hmem ↦ hx.2 hmem
          have h0 : 0 ≤ x := hx.1.1
          have hlt : γs < x := lt_of_not_ge fun hle ↦ hnot ⟨h0, hle⟩
          linarith
        linarith
    have hmul : 0 ≤ q * (∫ x in Icc 0 γs, (γs - x) ∂μ + ∫ x in Icc 0 γ, (x - γs) ∂μ) :=
      mul_nonneg hq0 hint_diff
    linarith
  rw [← hdiff_id] at hsign
  have hle : 0 ≤ nonDisclosureVal μ q 1 γt γ - γs :=
    nonneg_of_mul_nonneg_right hsign hden_pos
  linarith [heq]

/-- **Strict uniqueness in Section 3 (i) Minimum Principle** (`lines 588–594`): when $0 < q < 1$
and $\mu$ assigns positive mass to every nondegenerate open subinterval of $[0, \infty)$, the Dye
threshold $\gamma_s \ge 0$ is the strict global minimizer of `nonDisclosureVal μ q 1 γt ·` on
$[0, \infty)$. -/
theorem strictMin_nonDisclosureVal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q γt γs γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hγs : 0 ≤ γs) (hγ : 0 ≤ γ) (hne : γ ≠ γs)
    (hpos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < μ.real (Ioo a b))
    (hint : Integrable id μ)
    (heq : nonDisclosureVal μ q 1 γt γs = γs) :
    nonDisclosureVal μ q 1 γt γs < nonDisclosureVal μ q 1 γt γ := by
  have hden_pos : 0 < (1 - q) + 1 * q * μ.real (Icc 0 γ) :=
    nonDisclosureVal_denom_pos μ hq1 hq0.le zero_le_one γ
  have hdiff_id : ((1 - q) + 1 * q * μ.real (Icc 0 γ)) *
      (nonDisclosureVal μ q 1 γt γ - γs) =
      (1 - q) * (γt - γs) + q * ∫ x in Icc 0 γ, (x - γs) ∂μ := by
    rw [nonDisclosureVal_def]
    have hsub := setIntegral_sub_const_left μ (Icc 0 γ) γs hint.integrableOn
    rw [div_sub' hden_pos.ne', mul_div_cancel₀ _ hden_pos.ne', hsub]
    ring
  have hput := (dyeThreshold_iff_put μ hq1 hq0.le zero_le_one hint.integrableOn).1 heq
  rw [one_mul] at hput
  have hi1 : IntegrableOn (fun x ↦ γs - x) (Icc 0 γs) μ :=
    (integrable_const γs).integrableOn.sub hint.integrableOn
  have hi2 : IntegrableOn (fun x ↦ x - γs) (Icc 0 γ) μ :=
    hint.integrableOn.sub (integrable_const γs).integrableOn
  have hint_pos : 0 < ∫ x in Icc 0 γs, (γs - x) ∂μ + ∫ x in Icc 0 γ, (x - γs) ∂μ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Icc 0 γ ⊆ Icc 0 γs := Icc_subset_Icc_right hlt.le
      have hs_eq : ∫ x in Icc 0 γs, (γs - x) ∂μ =
          ∫ x in Icc 0 γ, (γs - x) ∂μ + ∫ x in (Icc 0 γs \ Icc 0 γ), (γs - x) ∂μ := by
        rw [← setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Icc.diff measurableSet_Icc)
          (hi1.mono_set hsub) (hi1.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsub]
      have h1 : ∫ x in Icc 0 γ, (γs - x) ∂μ + ∫ x in Icc 0 γ, (x - γs) ∂μ = 0 := by
        rw [← integral_add (hi1.mono_set hsub) hi2]; simp
      have hsub_oo : Ioo γ γs ⊆ Icc 0 γs \ Icc 0 γ := fun x hx ↦
        ⟨⟨hγ.trans hx.1.le, hx.2.le⟩, fun hx0 ↦ not_lt_of_ge hx0.2 hx.1⟩
      have hi_diff : IntegrableOn (fun x ↦ γs - x) (Icc 0 γs \ Icc 0 γ) μ :=
        hi1.mono_set Set.sdiff_subset
      have hpos_oo : 0 < ∫ x in Ioo γ γs, (γs - x) ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsupp : Function.support (fun x ↦ γs - x) ∩ Ioo γ γs = Ioo γ γs := by
            ext x
            simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, mem_Ioo,
              and_iff_right_iff_imp]
            intro hx
            exact hx.2.ne'
          rw [hsupp]
          have hm : 0 < μ.real (Ioo γ γs) := hpos γ γs hγ hlt
          rw [measureReal_def] at hm
          exact (ENNReal.toReal_pos_iff.mp hm).1
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact sub_nonneg.2 hx.2.le
        · exact hi_diff.mono_set hsub_oo
      have hle_oo : ∫ x in Ioo γ γs, (γs - x) ∂μ ≤
          ∫ x in (Icc 0 γs \ Icc 0 γ), (γs - x) ∂μ := by
        refine setIntegral_mono_set hi_diff ?_ hsub_oo.eventuallySubset
        filter_upwards [ae_restrict_mem (measurableSet_Icc.diff measurableSet_Icc)] with x hx
        exact sub_nonneg.2 hx.1.2
      linarith
    · have hsub : Icc 0 γs ⊆ Icc 0 γ := Icc_subset_Icc_right hgt.le
      have hg_eq : ∫ x in Icc 0 γ, (x - γs) ∂μ =
          ∫ x in Icc 0 γs, (x - γs) ∂μ + ∫ x in (Icc 0 γ \ Icc 0 γs), (x - γs) ∂μ := by
        rw [← setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Icc.diff measurableSet_Icc)
          (hi2.mono_set hsub) (hi2.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hsub]
      have h1 : ∫ x in Icc 0 γs, (γs - x) ∂μ + ∫ x in Icc 0 γs, (x - γs) ∂μ = 0 := by
        rw [← integral_add hi1 (hi2.mono_set hsub)]; simp
      have hsub_oo : Ioo γs γ ⊆ Icc 0 γ \ Icc 0 γs := fun x hx ↦
        ⟨⟨hγs.trans hx.1.le, hx.2.le⟩, fun hx0 ↦ not_lt_of_ge hx0.2 hx.1⟩
      have hi_diff : IntegrableOn (fun x ↦ x - γs) (Icc 0 γ \ Icc 0 γs) μ :=
        hi2.mono_set Set.sdiff_subset
      have hpos_oo : 0 < ∫ x in Ioo γs γ, (x - γs) ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsupp : Function.support (fun x ↦ x - γs) ∩ Ioo γs γ = Ioo γs γ := by
            ext x
            simp only [mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero, mem_Ioo,
              and_iff_right_iff_imp]
            intro hx
            exact hx.1.ne'
          rw [hsupp]
          have hm : 0 < μ.real (Ioo γs γ) := hpos γs γ hγs hgt
          rw [measureReal_def] at hm
          exact (ENNReal.toReal_pos_iff.mp hm).1
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact sub_nonneg.2 hx.1.le
        · exact hi_diff.mono_set hsub_oo
      have hle_oo : ∫ x in Ioo γs γ, (x - γs) ∂μ ≤
          ∫ x in (Icc 0 γ \ Icc 0 γs), (x - γs) ∂μ := by
        refine setIntegral_mono_set hi_diff ?_ hsub_oo.eventuallySubset
        filter_upwards [ae_restrict_mem (measurableSet_Icc.diff measurableSet_Icc)] with x hx
        have hnot : ¬ (0 ≤ x ∧ x ≤ γs) := fun hmem ↦ hx.2 hmem
        have hlt : γs < x := lt_of_not_ge fun hle ↦ hnot ⟨hx.1.1, hle⟩
        exact sub_nonneg.2 hlt.le
      linarith
  have hsign : 0 < (1 - q) * (γt - γs) + q * ∫ x in Icc 0 γ, (x - γs) ∂μ := by
    have hmul : 0 < q * (∫ x in Icc 0 γs, (γs - x) ∂μ + ∫ x in Icc 0 γ, (x - γs) ∂μ) :=
      mul_pos hq0 hint_pos
    linarith [hput]
  rw [← hdiff_id] at hsign
  have hlt : 0 < nonDisclosureVal μ q 1 γt γ - γs :=
    pos_of_mul_pos_right hsign hden_pos.le
  linarith [heq]

/-- **Section 3 (iii) CDF-integral protective-put identity** (`lines 614–616`):
for any probability measure $\mu$ and threshold $\gamma_s \ge 0$,
$$\int_{0}^{\gamma_s} \mu([0, u])\,du = \int_{[0,\gamma_s]} (\gamma_s - x)\,d\mu(x).$$ -/
theorem integral_cdf_eq_protectivePut (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {γs : ℝ} (hγs : 0 ≤ γs) :
    ∫ u in (0 : ℝ)..γs, μ.real (Icc 0 u) = ∫ x in Icc 0 γs, (γs - x) ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 γs)
  let ρ : Measure ℝ := μ.restrict (Icc 0 γs)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by simp [ν]⟩
  have hρ_fin : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt (measure_mono (subset_univ _))
    (by simp)⟩
  let f : ℝ → ℝ → ℝ := fun u x ↦ if x ≤ u then 1 else 0
  have hf_meas : Measurable (Function.uncurry f) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      measurable_const measurable_const
  have hf_int : Integrable (Function.uncurry f) (ν.prod ρ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      dsimp [Function.uncurry, f]; split_ifs <;> norm_num)
  have hswap := integral_integral_swap hf_int
  have hlhs : ∫ u, (∫ x, f u x ∂ρ) ∂ν = ∫ u in (0 : ℝ)..γs, μ.real (Icc 0 u) := by
    rw [intervalIntegral.integral_of_le hγs]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hrestrict : ∫ x, f u x ∂ρ = ∫ x in Icc 0 γs, f u x ∂μ := rfl
    rw [hrestrict]
    have hsub : Icc 0 u ⊆ Icc 0 γs := Icc_subset_Icc_right hu.2
    have heq_on : EqOn (f u) ((Icc 0 u).indicator (fun _ ↦ (1 : ℝ))) (Icc 0 γs) := by
      intro x hx
      dsimp [f]
      rw [indicator_apply]
      by_cases hxu : x ≤ u <;> simp [hx.1, hxu]
    rw [setIntegral_congr_fun measurableSet_Icc heq_on, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right hsub, setIntegral_const, smul_eq_mul, mul_one]
  have hrhs : ∫ x, (∫ u, f u x ∂ν) ∂ρ = ∫ x in Icc 0 γs, (γs - x) ∂μ := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hset : ∫ u, f u x ∂ν = ∫ u in Ioc 0 γs, f u x ∂volume := rfl
    rw [hset]
    have hind : (fun u ↦ f u x) = (Ici x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; dsimp [f]; rw [indicator_apply]; simp
    rw [hind, setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    have hinter : volume (Ioc 0 γs ∩ Ici x) = volume (Ioc x γs) := by
      refine le_antisymm ?_ (measure_mono fun u ⟨hxu, huγ⟩ ↦ ⟨⟨hx.1.trans_lt hxu, huγ⟩, hxu.le⟩)
      calc volume (Ioc 0 γs ∩ Ici x)
          ≤ volume (Ioc x γs ∪ {x}) := measure_mono fun u ⟨⟨_, huγ⟩, hxu⟩ ↦
            (lt_or_eq_of_le hxu).imp (fun h ↦ ⟨h, huγ⟩) (fun h ↦ h.symm)
        _ ≤ volume (Ioc x γs) + volume ({x} : Set ℝ) := measure_union_le _ _
        _ = volume (Ioc x γs) := by simp
    rw [measureReal_def, hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hx.2)]
  rw [← hlhs, ← hrhs]
  exact hswap

/-! ### Continuous-time Black–Scholes lognormal protective-put identity -/

/-- Exact evaluation of the Black–Scholes protective put at zero drift when spot equals strike
$K = s > 0$ over maturity $\tau > 0$ (`lines 719–723`):
$$\mathbb{E}\bigl[(s - s e^{-\sigma^2 \tau / 2 + \sigma\sqrt{\tau} Z})^+\bigr] =
  s \bigl(2\Phi(\sigma\sqrt{\tau}/2) - 1\bigr).$$ -/
theorem lognormal_protectivePut_eq {s σ τ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hτ : 0 < τ) :
    ∫ z, (s - TauCeti.BlackScholes.terminalSpot s 0 σ τ z)⁺ ∂gaussianReal 0 1 =
      s * (2 * cdf (gaussianReal 0 1) (σ * √τ / 2) - 1) := by
  have hput := TauCeti.BlackScholes.riskNeutralPrice_put (r := 0) hs hσ hs hτ
  rw [TauCeti.BlackScholes.riskNeutralPrice_def, neg_zero, zero_mul, Real.exp_zero, one_mul,
    TauCeti.BlackScholes.putPrice_def] at hput
  have hdplus : TauCeti.BlackScholes.dPlus s 0 σ s τ = σ * √τ / 2 := by
    rw [TauCeti.BlackScholes.dPlus_def, div_self hs.ne', Real.log_one, zero_add, zero_add]
    have hne : √τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
    have hsq : σ ^ 2 / 2 * τ = σ * √τ * (σ * √τ / 2) := by
      calc σ ^ 2 / 2 * τ = σ ^ 2 * τ / 2 := by ring
        _ = σ ^ 2 * (√τ) ^ 2 / 2 := by rw [Real.sq_sqrt hτ.le]
        _ = σ * √τ * (σ * √τ / 2) := by ring
    rw [hsq, mul_div_cancel_left₀ _ (mul_ne_zero hσ.ne' hne)]
  have hdminus : TauCeti.BlackScholes.dMinus s 0 σ s τ = -(σ * √τ / 2) := by
    rw [TauCeti.BlackScholes.dMinus_def, hdplus]
    ring
  rw [hdplus, hdminus, neg_zero, zero_mul, Real.exp_zero, mul_one, neg_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at hput
  rw [hput]
  ring

/-- Continuous-time Black–Scholes protective-put rate (`lines 704–723`):
for observation variance $\sigma^2 (1 - t)^2$ at Poisson arrival intensity $\lambda$,
$\lambda \mathbb{E}[(\gamma_t - X_s)^+] = \lambda \gamma_t h(t)$. -/
theorem continuousTime_protectivePut_rate {lam γt σ t : ℝ} (hγ : 0 < γt) (hσ : 0 < σ)
    (ht : t < 1) :
    lam * ∫ z, (γt - TauCeti.BlackScholes.terminalSpot γt 0 σ ((1 - t) ^ 2) z)⁺
        ∂gaussianReal 0 1 =
      lam * γt * discountH σ t := by
  have hτ : 0 < (1 - t) ^ 2 := pow_pos (sub_pos.2 ht) 2
  rw [lognormal_protectivePut_eq hγ hσ hτ, Real.sqrt_sq (sub_pos.2 ht).le, discountH_def,
    stdNormCDF_def]
  ring

/-- Continuity of the Black–Scholes protective put along $s \to t$ when strike is $\gamma(s)$
and maturity is $(1 - s)^2$ (`lines 708–723`). -/
theorem tendsto_lognormal_protectivePut {γ : ℝ → ℝ} {σ t : ℝ}
    (hγ_cont : ContinuousAt γ t) (hγ_pos : 0 < γ t) (hσ : 0 < σ) (ht : t < 1) :
    Tendsto
      (fun s ↦ ∫ z, (γ s - TauCeti.BlackScholes.terminalSpot (γ t) 0 σ ((1 - s) ^ 2) z)⁺
        ∂gaussianReal 0 1)
      (𝓝 t) (𝓝 (γ t * discountH σ t)) := by
  have hτ_cont : ContinuousAt (fun s : ℝ ↦ (1 - s) ^ 2) t := by fun_prop
  have hτ_pos : 0 < (1 - t) ^ 2 := pow_pos (sub_pos.2 ht) 2
  have hsqrt_cont : ContinuousAt (fun s : ℝ ↦ σ * √((1 - s) ^ 2)) t :=
    continuousAt_const.mul hτ_cont.sqrt
  have hlog_cont : ContinuousAt (fun s : ℝ ↦ Real.log (γ t / γ s)) t :=
    (continuousAt_const.div hγ_cont hγ_pos.ne').log (div_pos hγ_pos hγ_pos).ne'
  have hdplus_cont : ContinuousAt (fun s : ℝ ↦
      TauCeti.BlackScholes.dPlus (γ t) 0 σ (γ s) ((1 - s) ^ 2)) t := by
    have heq : (fun s : ℝ ↦ TauCeti.BlackScholes.dPlus (γ t) 0 σ (γ s) ((1 - s) ^ 2)) =
        fun s ↦ (Real.log (γ t / γ s) + (0 + σ ^ 2 / 2) * (1 - s) ^ 2) /
          (σ * √((1 - s) ^ 2)) := by
      ext s; rw [TauCeti.BlackScholes.dPlus_def]
    rw [heq]
    exact (hlog_cont.add ((continuousAt_const).mul hτ_cont)).div hsqrt_cont
      (mul_pos hσ (Real.sqrt_pos.2 hτ_pos)).ne'
  have hdminus_cont : ContinuousAt (fun s : ℝ ↦
      TauCeti.BlackScholes.dMinus (γ t) 0 σ (γ s) ((1 - s) ^ 2)) t := by
    have heq : (fun s : ℝ ↦ TauCeti.BlackScholes.dMinus (γ t) 0 σ (γ s) ((1 - s) ^ 2)) =
        fun s ↦ TauCeti.BlackScholes.dPlus (γ t) 0 σ (γ s) ((1 - s) ^ 2) -
          σ * √((1 - s) ^ 2) := by
      ext s; rw [TauCeti.BlackScholes.dMinus_def]
    rw [heq]
    exact hdplus_cont.sub hsqrt_cont
  have hput_cont : ContinuousAt
      (fun s ↦ TauCeti.BlackScholes.putPrice (γ t) 0 σ (γ s) ((1 - s) ^ 2)) t := by
    have heq : (fun s ↦ TauCeti.BlackScholes.putPrice (γ t) 0 σ (γ s) ((1 - s) ^ 2)) =
        fun s ↦ γ s * cdf (gaussianReal 0 1)
              (-TauCeti.BlackScholes.dMinus (γ t) 0 σ (γ s) ((1 - s) ^ 2)) -
          γ t * cdf (gaussianReal 0 1)
            (-TauCeti.BlackScholes.dPlus (γ t) 0 σ (γ s) ((1 - s) ^ 2)) := by
      ext s
      rw [TauCeti.BlackScholes.putPrice_def]
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    rw [heq]
    have hcdf : Continuous (fun x : ℝ ↦ (cdf (gaussianReal 0 1) x : ℝ)) := by
      have heq_cdf : (fun x : ℝ ↦ (cdf (gaussianReal 0 1) x : ℝ)) = stdNormCDF :=
        funext fun x ↦ (stdNormCDF_def x).symm
      rw [heq_cdf]
      exact continuous_stdNormCDF
    have h1 := hγ_cont.mul (hcdf.continuousAt.comp hdminus_cont.neg)
    have h2 := (continuousAt_const (y := γ t)).mul (hcdf.continuousAt.comp hdplus_cont.neg)
    exact h1.sub h2
  have heq : ∀ᶠ s in 𝓝 t,
      ∫ z, (γ s - TauCeti.BlackScholes.terminalSpot (γ t) 0 σ ((1 - s) ^ 2) z)⁺
        ∂gaussianReal 0 1 =
      TauCeti.BlackScholes.putPrice (γ t) 0 σ (γ s) ((1 - s) ^ 2) := by
    have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < γ s := hγ_cont.eventually (Ioi_mem_nhds hγ_pos)
    have hlt_ev : ∀ᶠ s in 𝓝 t, s < 1 := eventually_lt_nhds ht
    filter_upwards [hpos_ev, hlt_ev] with s hs_pos hs_lt
    have hput := TauCeti.BlackScholes.riskNeutralPrice_put (r := 0) hγ_pos hσ hs_pos
      (pow_pos (sub_pos.2 hs_lt) 2)
    simpa [TauCeti.BlackScholes.riskNeutralPrice_def] using hput
  have hval : TauCeti.BlackScholes.putPrice (γ t) 0 σ (γ t) ((1 - t) ^ 2) =
      γ t * discountH σ t := by
    have hput := TauCeti.BlackScholes.riskNeutralPrice_put (r := 0) hγ_pos hσ hγ_pos
      (pow_pos (sub_pos.2 ht) 2)
    rw [TauCeti.BlackScholes.riskNeutralPrice_def, neg_zero, zero_mul, Real.exp_zero,
      one_mul] at hput
    have hr := continuousTime_protectivePut_rate (lam := 1) hγ_pos hσ ht
    simp only [one_mul] at hr
    exact hput.symm.trans hr
  rw [← hval]
  exact hput_cont.tendsto.congr' (EventuallyEq.symm heq)

/-- **Section 3.2 continuous-time equilibrium ODE limit `(cont-eq)`** (`lines 704–723`):
if discrete arrival probabilities satisfy $q(s) / (s - t) \to \lambda$ as $s \searrow t$, the
protective-put valuations satisfy $P(s) \to \gamma(t) h(t)$ as $s \searrow t$, and
$(1 - q(s)) (\gamma(t) - \gamma(s)) = q(s) P(s) + o(s - t)$, then $\gamma$ satisfies
$$-\gamma'(t) = \lambda \gamma(t) h(t).$$ -/
theorem tendsto_discreteLimit_protectivePut {γ q P rem : ℝ → ℝ} {γ' lam σ t : ℝ}
    (hγ : HasDerivAt γ γ' t)
    (hq : Tendsto (fun s ↦ q s / (s - t)) (𝓝[>] t) (𝓝 lam))
    (hP : Tendsto P (𝓝[>] t) (𝓝 (γ t * discountH σ t)))
    (hrem : Tendsto (fun s ↦ rem s / (s - t)) (𝓝[>] t) (𝓝 0))
    (heq : ∀ᶠ s in 𝓝[>] t, (1 - q s) * (γ t - γ s) = q s * P s + rem s) :
    -γ' = lam * γ t * discountH σ t := by
  have hsub_zero : Tendsto (fun s : ℝ ↦ s - t) (𝓝[>] t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ s - t) := continuous_id.sub continuous_const
    simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
  have hq_zero : Tendsto q (𝓝[>] t) (𝓝 0) := by
    have hmul : Tendsto (fun s ↦ (q s / (s - t)) * (s - t)) (𝓝[>] t) (𝓝 (lam * 0)) :=
      hq.mul hsub_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - t ≠ 0 := sub_ne_zero.2 (ne_of_gt hs)
    exact div_mul_cancel₀ (q s) hne
  have hslope : Tendsto (fun s ↦ (γ s - γ t) / (s - t)) (𝓝[>] t) (𝓝 γ') := by
    have hd := hγ.tendsto_slope_zero_right
    have hmap : Tendsto (fun s ↦ s - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_zero ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.2 hs
    exact (hd.comp hmap).congr' (Eventually.of_forall fun s ↦ by
      simp [smul_eq_mul, div_eq_inv_mul])
  have hlhs : Tendsto (fun s ↦ -(1 - q s) * ((γ s - γ t) / (s - t))) (𝓝[>] t) (𝓝 (-γ')) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_zero).neg.mul hslope
    simpa using h1
  have hrhs : Tendsto (fun s ↦ (q s / (s - t)) * P s + rem s / (s - t)) (𝓝[>] t)
      (𝓝 (lam * (γ t * discountH σ t))) := by
    simpa using (hq.mul hP).add hrem
  have heq_div : ∀ᶠ s in 𝓝[>] t,
      -(1 - q s) * ((γ s - γ t) / (s - t)) = (q s / (s - t)) * P s + rem s / (s - t) := by
    filter_upwards [heq, self_mem_nhdsWithin] with s h hs
    have hne : s - t ≠ 0 := sub_ne_zero.2 (ne_of_gt hs)
    calc -(1 - q s) * ((γ s - γ t) / (s - t))
        = ((1 - q s) * (γ t - γ s)) / (s - t) := by ring
      _ = (q s * P s + rem s) / (s - t) := by rw [h]
      _ = (q s / (s - t)) * P s + rem s / (s - t) := by ring
  have hrhs' := hlhs.congr' heq_div
  have huniq := tendsto_nhds_unique hrhs' hrhs
  linarith

/-- Counterexample showing that printed `(cond)` and `(cond-π)` (`lines 651–652, 681–682`)
with denominator `p + pi * Q_t(gamma_s)` (missing the factor `q` on `Q_t(gamma_s)`) disagree
with `(indif)` and `(put)` when $q = 1/2, \pi = 1, \gamma_t = 2$, and $X_s \sim
\frac{1}{2}(\delta_1 + \delta_3)$:
the true threshold solving `nonDisclosureVal μ (1/2) 1 2 γs = γs` is $\gamma_s = 5/3$, whereas
the printed `(cond)` RHS at $\gamma_s = 5/3$ evaluates to $5/4 \ne 5/3$. -/
theorem printed_cond_eq_counterexample :
    ∀ μ : Measure ℝ, μ = (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac 3 →
      nonDisclosureVal μ (1 / 2) 1 2 (5 / 3) = 5 / 3 ∧
        ((1 - (1 / 2 : ℝ)) * 2 + (1 / 2) * ∫ x in Icc (0 : ℝ) (5 / 3), x ∂μ) /
          ((1 - (1 / 2 : ℝ)) + μ.real (Icc (0 : ℝ) (5 / 3))) ≠ 5 / 3 := by
  rintro μ rfl
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) (5 / 3) := by norm_num
  have h3not : (3 : ℝ) ∉ Icc (0 : ℝ) (5 / 3) := by norm_num
  have hint : ∫ x in Icc (0 : ℝ) (5 / 3), x
      ∂((2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac 3) = 1 / 2 := by
    have hi1 : IntegrableOn (fun x : ℝ ↦ x) (Icc (0 : ℝ) (5 / 3))
        ((2⁻¹ : ENNReal) • Measure.dirac 1) :=
      ((integrable_dirac (a := (1 : ℝ)) (f := fun x : ℝ ↦ x)
        (by norm_num)).smul_measure (by simp)).restrict
    have hi2 : IntegrableOn (fun x : ℝ ↦ x) (Icc (0 : ℝ) (5 / 3))
        ((2⁻¹ : ENNReal) • Measure.dirac 3) :=
      ((integrable_dirac (a := (3 : ℝ)) (f := fun x : ℝ ↦ x)
        (by norm_num)).smul_measure (by simp)).restrict
    rw [Measure.restrict_add, integral_add_measure hi1 hi2, Measure.restrict_smul,
      integral_smul_measure, setIntegral_dirac (fun x : ℝ ↦ x) 1 (Icc (0 : ℝ) (5 / 3)),
      Measure.restrict_smul, integral_smul_measure,
      setIntegral_dirac (fun x : ℝ ↦ x) 3 (Icc (0 : ℝ) (5 / 3))]
    simp only [smul_eq_mul, h1mem, ↓reduceIte, h3not]
    norm_num
  have hm : ((2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) +
      (2⁻¹ : ENNReal) • Measure.dirac 3).real (Icc (0 : ℝ) (5 / 3)) = 1 / 2 := by
    rw [measureReal_def, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc,
      Measure.dirac_apply' _ measurableSet_Icc, indicator_of_mem h1mem, indicator_of_notMem h3not]
    norm_num
  rw [nonDisclosureVal_def, hm, hint]
  constructor <;> norm_num

end Papers.arxiv_2210_11315
