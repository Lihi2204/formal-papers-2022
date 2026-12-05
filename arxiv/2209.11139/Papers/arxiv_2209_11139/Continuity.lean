module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity of $p$-Means and Threshold Bootstrap Lemma

This module establishes right-continuity of $p \mapsto \nu_p(\mu)$ at $p = 1^+$ when $\mu$ has a
unique median, parametric differentiability in $p$ of the $p$-mean balance functional, interior
continuity of $p \mapsto \nu_p(\mu)$ on $\mathcal{D}_\mu \cap (1, \infty)$, and the open-closed
threshold bootstrap lemma under standard Lean axioms.

## Main declarations

* `tendsto_pMean_nhdsGT_one`: right-continuity $\nu_p(\mu) \to \nu_1(\mu)$ as $p \to 1^+$.
* `pMeanNumer`: logarithmic derivative numerator
  $\int (x - \nu_p)_+^{p-1}\log(x - \nu_p)\,d\mu -
  \int (\nu_p - x)_+^{p-1}\log(\nu_p - x)\,d\mu$.
* `integrable_posPart_rpow_mul_log`, `hasDerivAt_pMeanBalance_left`,
  `continuousAt_pMeanBalance_deriv_p`: integrability, $p$-derivative, and joint continuity of the
  logarithmic derivative of the balance functional.
* `continuousAt_pMean`: continuity of $p \mapsto \nu_p(\mu)$ at $p > 1$ when
  $p + \varepsilon \in \mathcal{D}_\mu$.
* `strictMonoOn_pMean_of_gt_threshold`: Lemma 2.10.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 1.1: `pMeanNumer`.
- Section 2.1 (`\label{nup C1}` continuity ingredients): `tendsto_pMean_nhdsGT_one`,
  `continuousAt_pMean`.
- Section 2.2: `strictMonoOn_pMean_of_gt_threshold`.

## Formalization notes

None in this module; see `Papers/arxiv_2209_11139/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 1. Continuity at $p = 1^+$ -/

/-- Continuity of $p \mapsto \nu_p(\mu)$ at $p = 1^+$ when $\mu$ has a unique median and a
moment above $1$: if $p_0 > 1$ lies in $\mathcal{D}_\mu$, then $\nu_p(\mu) \to \nu_1(\mu)$ as
$p \to 1^+$. -/
theorem tendsto_pMean_nhdsGT_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {m p₀ : ℝ}
    (hm : HasUniqueMedian μ m) (hp₀1 : 1 < p₀) (hp₀ : p₀ ∈ pMeanDomain μ) :
    Tendsto (pMean μ) (𝓝[>] 1) (𝓝 (pMean μ 1)) := by
  rw [pMean_one_eq_of_hasUniqueMedian hm, Metric.tendsto_nhds]
  rw [hasUniqueMedian_iff] at hm
  intro ε hε
  set a : ℝ := m - ε / 2
  set b : ℝ := m + ε / 2
  have ha_lt_m : a < m := by dsimp [a]; linarith
  have hm_lt_b : m < b := by dsimp [b]; linarith
  have hcdf_a : cdf μ a < 1 / 2 := hm.2.1 a ha_lt_m
  set a' : ℝ := m - ε / 4
  have ha_lt_a' : a < a' := by dsimp [a, a']; linarith
  have ha'_lt_m : a' < m := by dsimp [a']; linarith
  have hcdf_a' : cdf μ a' < 1 / 2 := hm.2.1 a' ha'_lt_m
  have hcompl_a' : μ.real (Iic a') + μ.real (Ioi a') = 1 := by
    rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Iic_union_Ioi, probReal_univ]
  have hprob_gt_a : 1 / 2 < μ.real (Ioi a) := by
    have h1 : μ.real (Ioi a') ≤ μ.real (Ioi a) := measureReal_mono (Ioi_subset_Ioi ha_lt_a'.le)
    rw [cdf_eq_real] at hcdf_a'
    linarith
  have hprob_lt_a : μ.real (Iio a) < 1 / 2 := by
    have h1 : μ.real (Iio a) ≤ μ.real (Iic a) := measureReal_mono Iio_subset_Iic_self
    rw [cdf_eq_real] at hcdf_a
    linarith
  have hcdf_b : 1 / 2 < cdf μ b := hm.2.2 b hm_lt_b
  set b' : ℝ := m + ε / 4
  have hm_lt_b' : m < b' := by dsimp [b']; linarith
  have hb'_lt_b : b' < b := by dsimp [b', b]; linarith
  have hcdf_b' : 1 / 2 < cdf μ b' := hm.2.2 b' hm_lt_b'
  have hprob_lt_b : 1 / 2 < μ.real (Iio b) := by
    have h1 : μ.real (Iic b') ≤ μ.real (Iio b) :=
      measureReal_mono (fun x hx ↦ lt_of_le_of_lt hx hb'_lt_b)
    rw [cdf_eq_real] at hcdf_b'
    linarith
  have hprob_gt_b : μ.real (Ioi b) < 1 / 2 := by
    have hcompl_b : μ.real (Iic b) + μ.real (Ioi b) = 1 := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, probReal_univ]
    rw [cdf_eq_real] at hcdf_b
    linarith
  have htend_left : ∀ c : ℝ,
      Tendsto (fun p : ℝ ↦ ∫ x, (max (c - x) 0) ^ (p - 1) ∂μ) (𝓝[>] 1) (𝓝 (μ.real (Iio c))) := by
    intro c
    have htarget : μ.real (Iio c) = ∫ x, (Iio c).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
      rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
    rw [htarget]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x ↦ (1 : ℝ) + |x - c| ^ (p₀ - 1)) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hp₀1] with p _
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hp₀1] with p hp
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      rcases le_or_gt (max (c - x) 0) 1 with hle | hgt
      · have h1 : (max (c - x) 0) ^ (p - 1) ≤ 1 := by
          rcases eq_or_lt_of_le (le_max_right (c - x) 0) with h0 | hpos
          · rw [← h0, Real.zero_rpow (sub_pos.mpr hp.1).ne']; exact zero_le_one
          · exact Real.rpow_le_one hpos.le hle (sub_pos.mpr hp.1).le
        linarith [Real.rpow_nonneg (abs_nonneg (x - c)) (p₀ - 1)]
      · have hle : (max (c - x) 0) ^ (p - 1) ≤ (max (c - x) 0) ^ (p₀ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith [hp.2])
        have h2 : (max (c - x) 0) ^ (p₀ - 1) ≤ |x - c| ^ (p₀ - 1) := by
          refine Real.rpow_le_rpow (le_max_right _ _) ?_ (sub_pos.mpr hp₀1).le
          rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)
        linarith
    · exact (integrable_const _).add (integrable_abs_sub_rpow hp₀ c)
    · refine ae_of_all _ fun x ↦ ?_
      by_cases hxc : x < c
      · rw [indicator_of_mem hxc]
        have hpos : 0 < c - x := sub_pos.mpr hxc
        have heq : (fun p : ℝ ↦ (max (c - x) 0) ^ (p - 1)) = fun p ↦ (c - x) ^ (p - 1) := by
          ext p; rw [max_eq_left hpos.le]
        rw [heq]
        have hc : ContinuousAt (fun p : ℝ ↦ (c - x) ^ (p - 1)) 1 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · rw [indicator_of_notMem hxc]
        have h0 : max (c - x) 0 = 0 := max_eq_right (by push Not at hxc; linarith)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        rw [h0, Real.zero_rpow (sub_pos.mpr hp).ne']
  have htend_right : ∀ c : ℝ,
      Tendsto (fun p : ℝ ↦ ∫ x, (max (x - c) 0) ^ (p - 1) ∂μ) (𝓝[>] 1) (𝓝 (μ.real (Ioi c))) := by
    intro c
    have htarget : μ.real (Ioi c) = ∫ x, (Ioi c).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one]
    rw [htarget]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun x ↦ (1 : ℝ) + |x - c| ^ (p₀ - 1)) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hp₀1] with p _
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT hp₀1] with p hp
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      rcases le_or_gt (max (x - c) 0) 1 with hle | hgt
      · have h1 : (max (x - c) 0) ^ (p - 1) ≤ 1 := by
          rcases eq_or_lt_of_le (le_max_right (x - c) 0) with h0 | hpos
          · rw [← h0, Real.zero_rpow (sub_pos.mpr hp.1).ne']; exact zero_le_one
          · exact Real.rpow_le_one hpos.le hle (sub_pos.mpr hp.1).le
        linarith [Real.rpow_nonneg (abs_nonneg (x - c)) (p₀ - 1)]
      · have hle : (max (x - c) 0) ^ (p - 1) ≤ (max (x - c) 0) ^ (p₀ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith [hp.2])
        have h2 : (max (x - c) 0) ^ (p₀ - 1) ≤ |x - c| ^ (p₀ - 1) :=
          Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _))
            (sub_pos.mpr hp₀1).le
        linarith
    · exact (integrable_const _).add (integrable_abs_sub_rpow hp₀ c)
    · refine ae_of_all _ fun x ↦ ?_
      by_cases hcx : c < x
      · rw [indicator_of_mem hcx]
        have hpos : 0 < x - c := sub_pos.mpr hcx
        have heq : (fun p : ℝ ↦ (max (x - c) 0) ^ (p - 1)) = fun p ↦ (x - c) ^ (p - 1) := by
          ext p; rw [max_eq_left hpos.le]
        rw [heq]
        have hc : ContinuousAt (fun p : ℝ ↦ (x - c) ^ (p - 1)) 1 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · rw [indicator_of_notMem hcx]
        have h0 : max (x - c) 0 = 0 := max_eq_right (by push Not at hcx; linarith)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        rw [h0, Real.zero_rpow (sub_pos.mpr hp).ne']
  have hbal_a : Tendsto (fun p : ℝ ↦ pMeanBalance μ p a) (𝓝[>] 1)
      (𝓝 (μ.real (Iio a) - μ.real (Ioi a))) :=
    ((htend_left a).sub (htend_right a)).congr fun p ↦ (pMeanBalance_def μ p a).symm
  have hbal_b : Tendsto (fun p : ℝ ↦ pMeanBalance μ p b) (𝓝[>] 1)
      (𝓝 (μ.real (Iio b) - μ.real (Ioi b))) :=
    ((htend_left b).sub (htend_right b)).congr fun p ↦ (pMeanBalance_def μ p b).symm
  have hev_a : ∀ᶠ p in 𝓝[>] 1, pMeanBalance μ p a < 0 :=
    hbal_a.eventually (Iio_mem_nhds (by linarith))
  have hev_b : ∀ᶠ p in 𝓝[>] 1, 0 < pMeanBalance μ p b :=
    hbal_b.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev_a, hev_b, Ioo_mem_nhdsGT hp₀1] with p hpa hpb hp_mem
  have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp_mem.1.le hp_mem.2.le hp₀
  have hgt : a < pMean μ p := (lt_pMean_iff hp_mem.1 hp_dom).mpr hpa
  have hlt : pMean μ p < b := (pMean_lt_iff hp_mem.1 hp_dom).mpr hpb
  rw [Real.dist_eq, abs_lt]
  dsimp [a, b] at hgt hlt
  constructor <;> linarith

/-! ### 2. Partial derivative in $p$, interior continuity, and Lemma 2.10 -/

/-- Numerator of $\frac{d\nu_p}{dp}$:
$\int (x - \nu_p)_+^{p-1} \log(x - \nu_p)\,d\mu -
\int (\nu_p - x)_+^{p-1} \log(\nu_p - x)\,d\mu$. -/
def pMeanNumer (μ : Measure ℝ) (p : ℝ) : ℝ :=
  (∫ x, (max (x - pMean μ p) 0) ^ (p - 1) * Real.log (max (x - pMean μ p) 0) ∂μ) -
    ∫ x, (max (pMean μ p - x) 0) ^ (p - 1) * Real.log (max (pMean μ p - x) 0) ∂μ

/-- Defining equation for `pMeanNumer`. -/
theorem pMeanNumer_def (μ : Measure ℝ) (p : ℝ) :
    pMeanNumer μ p =
      (∫ x, (max (x - pMean μ p) 0) ^ (p - 1) * Real.log (max (x - pMean μ p) 0) ∂μ) -
        ∫ x, (max (pMean μ p - x) 0) ^ (p - 1) * Real.log (max (pMean μ p - x) 0) ∂μ := by
  rfl

/-- Elementary bound $|u^r \log u| \le \frac{1}{\delta} + \frac{1}{\delta} u^{r + \delta}$ for all
$u \ge 0$, $r \ge \delta > 0$. -/
private lemma abs_rpow_mul_log_le {u r δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) (hr : δ ≤ r) :
    |u ^ r * Real.log u| ≤ δ⁻¹ + δ⁻¹ * u ^ (r + δ) := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [Real.log_zero, mul_zero, abs_zero]
    positivity
  · rcases le_or_gt u 1 with hu1 | hu1
    · have hlog_le : |Real.log u| = -Real.log u :=
        abs_of_nonpos (Real.log_nonpos hupos.le hu1)
      have h1 : -δ * Real.log u ≤ u ^ (-δ) := by
        have hexp : u ^ (-δ) = Real.exp (-δ * Real.log u) := by
          rw [Real.rpow_def_of_pos hupos]; ring_nf
        rw [hexp]
        exact (Real.add_one_le_exp _).trans' (by linarith)
      have h2 : u ^ r * (-Real.log u) ≤ δ⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hupos.le r)
        rw [← Real.rpow_add hupos] at hmul
        have hrpow_le1 : u ^ (r + -δ) ≤ 1 :=
          Real.rpow_le_one hupos.le hu1 (by linarith)
        have hdiv : u ^ r * (-Real.log u) * δ ≤ 1 := by
          calc u ^ r * (-Real.log u) * δ
              = u ^ r * (-δ * Real.log u) := by ring
            _ ≤ u ^ (r + -δ) := hmul
            _ ≤ 1 := hrpow_le1
        rwa [← le_div_iff₀ hδ, one_div] at hdiv
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hupos r), hlog_le]
      linarith [mul_nonneg (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg hupos.le (r + δ))]
    · have hlog_pos : |Real.log u| = Real.log u :=
        abs_of_pos (Real.log_pos hu1)
      have h1 : δ * Real.log u ≤ u ^ δ := by
        have hexp : u ^ δ = Real.exp (δ * Real.log u) := by
          rw [Real.rpow_def_of_pos hupos]; ring_nf
        rw [hexp]
        exact (Real.add_one_le_exp _).trans' (by linarith)
      have h2 : u ^ r * Real.log u ≤ δ⁻¹ * u ^ (r + δ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hupos.le r)
        rw [← Real.rpow_add hupos] at hmul
        have hdiv : u ^ r * Real.log u * δ ≤ u ^ (r + δ) := by linarith
        rw [mul_comm δ⁻¹, ← div_eq_mul_inv, le_div_iff₀ hδ]
        exact hdiv
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hupos r), hlog_pos]
      linarith [inv_pos.mpr hδ]

/-- Pointwise derivative with respect to $p$ of $p \mapsto u^{p - 1}$ for $u \ge 0$ and $p > 1$. -/
private lemma hasDerivAt_rpow_sub_one {u p : ℝ} (hu : 0 ≤ u) (hp1 : 1 < p) :
    HasDerivAt (fun q : ℝ ↦ u ^ (q - 1)) (u ^ (p - 1) * Real.log u) p := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · rw [Real.log_zero, mul_zero]
    have hev : (fun q : ℝ ↦ (0 : ℝ) ^ (q - 1)) =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hp1] with q hq
      exact Real.zero_rpow (sub_pos.mpr hq).ne'
    exact (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hev
  · have h1 : HasDerivAt (fun q : ℝ ↦ q - 1) 1 p := by
      simpa using (hasDerivAt_id p).fun_sub (hasDerivAt_const p 1)
    exact (h1.const_rpow hupos).congr_deriv (by ring)

/-- Integrability of $(x - a)_+^{p-1} \log(x - a)$ and $(a - x)_+^{p-1} \log(a - x)$ when $p > 1$
and $p + \varepsilon \in \mathcal{D}_\mu$. -/
theorem integrable_posPart_rpow_mul_log {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ) (a : ℝ) :
    Integrable (fun x : ℝ ↦ (max (x - a) 0) ^ (p - 1) * Real.log (max (x - a) 0)) μ ∧
      Integrable (fun x : ℝ ↦ (max (a - x) 0) ^ (p - 1) * Real.log (max (a - x) 0)) μ := by
  set δ : ℝ := min ((p - 1) / 2) ε
  have hδ : 0 < δ := lt_min (by linarith) hε
  have hr : δ ≤ p - 1 := le_trans (min_le_left _ _) (by linarith)
  have hpδ : p + δ ∈ pMeanDomain μ :=
    mem_pMeanDomain_of_le (by linarith) (by linarith [min_le_right ((p - 1) / 2) ε]) hpε
  have hexp_nn : 0 ≤ p + δ - 1 := by linarith
  have hdom : Integrable (fun x : ℝ ↦ δ⁻¹ + δ⁻¹ * |x - a| ^ (p + δ - 1)) μ :=
    (integrable_const _).add ((integrable_abs_sub_rpow hpδ a).const_mul _)
  constructor
  · refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_rpow_mul_log_le (le_max_right _ _) hδ hr).trans ?_
    rw [show p - 1 + δ = p + δ - 1 by ring]
    have hpow := Real.rpow_le_rpow (le_max_right _ _)
      (max_le (le_abs_self (x - a)) (abs_nonneg (x - a))) hexp_nn
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hδ.le))
  · refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_rpow_mul_log_le (le_max_right _ _) hδ hr).trans ?_
    rw [show p - 1 + δ = p + δ - 1 by ring]
    have hle : max (a - x) 0 ≤ |x - a| := by
      rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)
    have hpow := Real.rpow_le_rpow (le_max_right _ _) hle hexp_nn
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hδ.le))

/-- Partial derivative with respect to $p$ of `pMeanBalance μ p a`. -/
theorem hasDerivAt_pMeanBalance_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ) (a : ℝ) :
    HasDerivAt (fun q ↦ pMeanBalance μ q a)
      ((∫ x, (max (a - x) 0) ^ (p - 1) * Real.log (max (a - x) 0) ∂μ) -
        ∫ x, (max (x - a) 0) ^ (p - 1) * Real.log (max (x - a) 0) ∂μ) p := by
  set δ : ℝ := min ((p - 1) / 3) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith) (half_pos hε)
  have hp_sub_gt : 1 + 2 * δ ≤ p := by dsimp [δ]; linarith [min_le_left ((p - 1) / 3) (ε / 2)]
  have hp2δ_dom : p + 2 * δ ∈ pMeanDomain μ := by
    refine mem_pMeanDomain_of_le (by linarith) ?_ hpε
    have : δ ≤ ε / 2 := min_le_right _ _
    linarith
  have hdom_fn : Integrable (fun x : ℝ ↦
      δ⁻¹ + δ⁻¹ * ((1 : ℝ) + |x - a| ^ (p + 2 * δ - 1))) μ :=
    (integrable_const _).add
      (((integrable_const _).add (integrable_abs_sub_rpow hp2δ_dom a)).const_mul _)
  have hdL := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p hδ)
    (F := fun q x ↦ (max (a - x) 0) ^ (q - 1))
    (F' := fun q x ↦ (max (a - x) 0) ^ (q - 1) * Real.log (max (a - x) 0))
    (bound := fun x ↦ δ⁻¹ + δ⁻¹ * ((1 : ℝ) + |x - a| ^ (p + 2 * δ - 1)))
    (Eventually.of_forall fun q ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_posPart_sub_left_rpow (mem_pMeanDomain_of_le hp1.le (by linarith) hpε) a)
    (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_of_all _ fun x q hq ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hq
      have hq_lo : δ ≤ q - 1 := by linarith [(abs_lt.mp hq).1]
      have hq_hi : q - 1 + δ ≤ p + 2 * δ - 1 := by linarith [(abs_lt.mp hq).2]
      rw [Real.norm_eq_abs]
      refine (abs_rpow_mul_log_le (le_max_right _ _) hδ hq_lo).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
      rcases le_or_gt (max (a - x) 0) 1 with hle | hgt
      · have h1 : (max (a - x) 0) ^ (q - 1 + δ) ≤ 1 := by
          rcases eq_or_lt_of_le (le_max_right (a - x) 0) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith)]; exact zero_le_one
          · exact Real.rpow_le_one hpos.le hle (by linarith)
        linarith [Real.rpow_nonneg (abs_nonneg (x - a)) (p + 2 * δ - 1)]
      · have h1 : (max (a - x) 0) ^ (q - 1 + δ) ≤ (max (a - x) 0) ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le hq_hi
        have h2 : (max (a - x) 0) ^ (p + 2 * δ - 1) ≤ |x - a| ^ (p + 2 * δ - 1) := by
          refine Real.rpow_le_rpow (le_max_right _ _) ?_ (by linarith)
          rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)
        linarith)
    hdom_fn
    (ae_of_all _ fun x q hq ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hq
      exact hasDerivAt_rpow_sub_one (le_max_right _ _) (by linarith [(abs_lt.mp hq).1]))
  have hdR := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds p hδ)
    (F := fun q x ↦ (max (x - a) 0) ^ (q - 1))
    (F' := fun q x ↦ (max (x - a) 0) ^ (q - 1) * Real.log (max (x - a) 0))
    (bound := fun x ↦ δ⁻¹ + δ⁻¹ * ((1 : ℝ) + |x - a| ^ (p + 2 * δ - 1)))
    (Eventually.of_forall fun q ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    (integrable_posPart_sub_rpow (mem_pMeanDomain_of_le hp1.le (by linarith) hpε) a)
    (by fun_prop : Measurable _).aestronglyMeasurable
    (ae_of_all _ fun x q hq ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hq
      have hq_lo : δ ≤ q - 1 := by linarith [(abs_lt.mp hq).1]
      have hq_hi : q - 1 + δ ≤ p + 2 * δ - 1 := by linarith [(abs_lt.mp hq).2]
      rw [Real.norm_eq_abs]
      refine (abs_rpow_mul_log_le (le_max_right _ _) hδ hq_lo).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
      rcases le_or_gt (max (x - a) 0) 1 with hle | hgt
      · have h1 : (max (x - a) 0) ^ (q - 1 + δ) ≤ 1 := by
          rcases eq_or_lt_of_le (le_max_right (x - a) 0) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith)]; exact zero_le_one
          · exact Real.rpow_le_one hpos.le hle (by linarith)
        linarith [Real.rpow_nonneg (abs_nonneg (x - a)) (p + 2 * δ - 1)]
      · have h1 : (max (x - a) 0) ^ (q - 1 + δ) ≤ (max (x - a) 0) ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le hq_hi
        have h2 : (max (x - a) 0) ^ (p + 2 * δ - 1) ≤ |x - a| ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow (le_max_right _ _)
            (max_le (le_abs_self _) (abs_nonneg _)) (by linarith)
        linarith)
    hdom_fn
    (ae_of_all _ fun x q hq ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hq
      exact hasDerivAt_rpow_sub_one (le_max_right _ _) (by linarith [(abs_lt.mp hq).1]))
  exact (hdL.2.fun_sub hdR.2).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ pMeanBalance_def μ q a)

/-- Joint continuity of $(q, a) \mapsto \int (a - x)_+^{q-1} \log(a - x)\,d\mu -
\int (x - a)_+^{q-1} \log(x - a)\,d\mu$ at $(p, a_0)$ when $p > 1$ and
$p + \varepsilon \in \mathcal{D}_\mu$. -/
theorem continuousAt_pMeanBalance_deriv_p {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ) (a₀ : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ ↦
      (∫ x, (max (z.2 - x) 0) ^ (z.1 - 1) * Real.log (max (z.2 - x) 0) ∂μ) -
        ∫ x, (max (x - z.2) 0) ^ (z.1 - 1) * Real.log (max (x - z.2) 0) ∂μ) (p, a₀) := by
  set δ : ℝ := min ((p - 1) / 3) (ε / 2)
  have hδ : 0 < δ := lt_min (by linarith) (half_pos hε)
  have hp2δ : p + 2 * δ ∈ pMeanDomain μ := by
    refine mem_pMeanDomain_of_le (by linarith) ?_ hpε
    have : δ ≤ ε / 2 := min_le_right _ _
    linarith
  have hp2δ_int := (mem_pMeanDomain_iff.mp hp2δ).2
  have hdom : Integrable (fun x : ℝ ↦
      δ⁻¹ + δ⁻¹ * ((1 : ℝ) + (2 : ℝ) ^ (p + 2 * δ - 1) *
        (|x| ^ (p + 2 * δ - 1) + (|a₀| + 1) ^ (p + 2 * δ - 1)))) μ :=
    (integrable_const _).add
      (((integrable_const _).add
        ((hp2δ_int.add (integrable_const _)).const_mul _)).const_mul _)
  have hc_piece : ContinuousOn (fun u_r : ℝ × ℝ ↦ u_r.1 ^ u_r.2 * Real.log u_r.1)
      (Ici 0 ×ˢ Ioi 0) := by
    intro ⟨u, r⟩ ⟨hu, hr⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hu) with rfl | hupos
    · rw [Metric.continuousWithinAt_iff]
      intro η hη
      dsimp only
      rw [Real.zero_rpow (mem_Ioi.mp hr).ne', zero_mul]
      set ρ : ℝ := min (1 / 2) (min (r / 4) ((η * (r / 4)) ^ ((r / 4)⁻¹)))
      have hρ : 0 < ρ := lt_min (by norm_num)
        (lt_min (by linarith [mem_Ioi.mp hr])
          (Real.rpow_pos_of_pos (mul_pos hη (by linarith [mem_Ioi.mp hr])) _))
      refine ⟨ρ, hρ, fun ⟨u', r'⟩ ⟨hu', hr'⟩ hdist ↦ ?_⟩
      dsimp only
      rw [Real.dist_eq, sub_zero]
      rw [Prod.dist_eq] at hdist
      have hu'_lt : u' < ρ := by
        have := lt_of_le_of_lt (le_max_left _ _) hdist
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu'] at this
        exact this
      have hr'_gt : r / 2 < r' := by
        have := lt_of_le_of_lt (le_max_right _ _) hdist
        rw [Real.dist_eq] at this
        have hlt : ρ ≤ r / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith [(abs_lt.mp this).1]
      rcases eq_or_lt_of_le (mem_Ici.mp hu') with rfl | hu'_pos
      · rw [Real.log_zero, mul_zero, abs_zero]; exact hη
      · have hu'_lt1 : u' < 1 := lt_of_lt_of_le hu'_lt (le_trans (min_le_left _ _) (by norm_num))
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu'_pos _),
          abs_of_neg (Real.log_neg hu'_pos hu'_lt1)]
        have h1 : -(r / 4) * Real.log u' ≤ u' ^ (-(r / 4)) := by
          have hexp : u' ^ (-(r / 4)) = Real.exp (-(r / 4) * Real.log u') := by
            rw [Real.rpow_def_of_pos hu'_pos]; ring_nf
          rw [hexp]; exact (Real.add_one_le_exp _).trans' (by linarith)
        have h2 : u' ^ r' * (-Real.log u') ≤ (4 / r) * u' ^ (r / 4) := by
          have hrpos : 0 < r := hr
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hu'_pos.le r')
          rw [← Real.rpow_add hu'_pos] at hmul
          have h3 : u' ^ (r' + -(r / 4)) ≤ u' ^ (r / 4) :=
            Real.rpow_le_rpow_of_exponent_ge hu'_pos hu'_lt1.le (by linarith)
          have h4 : u' ^ r' * (-Real.log u') * (r / 4) ≤ u' ^ (r / 4) := by linarith
          have h5 := (le_div_iff₀ (by linarith : 0 < r / 4)).mpr h4
          exact h5.trans_eq (by ring)
        have hu'_le_pow : u' < (η * (r / 4)) ^ ((r / 4)⁻¹) :=
          lt_of_lt_of_le hu'_lt (le_trans (min_le_right _ _) (min_le_right _ _))
        have hr4_pos : 0 < r / 4 := by linarith [mem_Ioi.mp hr]
        have hu'_r4 : u' ^ (r / 4) < η * (r / 4) := by
          have := Real.rpow_lt_rpow hu'_pos.le hu'_le_pow hr4_pos
          rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hr4_pos.ne',
            Real.rpow_one] at this
        have h4r_pos : 0 < 4 / r := div_pos (by norm_num) hr
        calc u' ^ r' * (-Real.log u')
            ≤ (4 / r) * u' ^ (r / 4) := h2
          _ < (4 / r) * (η * (r / 4)) := mul_lt_mul_of_pos_left hu'_r4 h4r_pos
          _ = η := by field_simp [(mem_Ioi.mp hr).ne']
    · have hc_at : ContinuousAt (fun u_r : ℝ × ℝ ↦ u_r.1 ^ u_r.2 * Real.log u_r.1) (u, r) :=
        (continuousAt_fst.rpow continuousAt_snd (Or.inl hupos.ne')).mul
          ((Real.continuousAt_log hupos.ne').comp continuousAt_fst)
      exact hc_at.continuousWithinAt
  have hcontL : ContinuousAt (fun z : ℝ × ℝ ↦
      ∫ x, (max (z.2 - x) 0) ^ (z.1 - 1) * Real.log (max (z.2 - x) 0) ∂μ) (p, a₀) := by
    refine continuousAt_of_dominated
      (bound := fun x ↦ δ⁻¹ + δ⁻¹ * ((1 : ℝ) + (2 : ℝ) ^ (p + 2 * δ - 1) *
        (|x| ^ (p + 2 * δ - 1) + (|a₀| + 1) ^ (p + 2 * δ - 1)))) ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun z ↦ (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds p hδ)
        (Metric.ball_mem_nhds a₀ zero_lt_one)] with ⟨q, a⟩ ⟨hq, ha⟩
      refine ae_of_all _ fun x ↦ ?_
      dsimp only at hq ha ⊢
      rw [Metric.mem_ball, Real.dist_eq] at hq ha
      have hp_sub_gt : 1 + 2 * δ ≤ p := by dsimp [δ]; linarith [min_le_left ((p - 1) / 3) (ε / 2)]
      have hq_lo : δ ≤ q - 1 := by linarith [(abs_lt.mp hq).1]
      have hq_hi : q - 1 + δ ≤ p + 2 * δ - 1 := by linarith [(abs_lt.mp hq).2]
      have ha_abs : |a| ≤ |a₀| + 1 := by
        linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2, abs_sub_abs_le_abs_sub a a₀]
      rw [Real.norm_eq_abs]
      refine (abs_rpow_mul_log_le (le_max_right _ _) hδ hq_lo).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
      rcases le_or_gt (max (a - x) 0) 1 with hle | hgt
      · have h1 : (max (a - x) 0) ^ (q - 1 + δ) ≤ 1 := by
          rcases eq_or_lt_of_le (le_max_right (a - x) 0) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith)]; exact zero_le_one
          · exact Real.rpow_le_one hpos.le hle (by linarith)
        have hnn : 0 ≤ (2 : ℝ) ^ (p + 2 * δ - 1) *
            (|x| ^ (p + 2 * δ - 1) + (|a₀| + 1) ^ (p + 2 * δ - 1)) := by positivity
        linarith
      · have h1 : (max (a - x) 0) ^ (q - 1 + δ) ≤ (max (a - x) 0) ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le hq_hi
        have h2 : (max (a - x) 0) ^ (p + 2 * δ - 1) ≤ |x - a| ^ (p + 2 * δ - 1) := by
          refine Real.rpow_le_rpow (le_max_right _ _) ?_ (by linarith)
          rw [abs_sub_comm]; exact max_le (le_abs_self _) (abs_nonneg _)
        have h3 := abs_sub_rpow_le (by linarith : 0 ≤ p + 2 * δ - 1) x a
        have h4 : |a| ^ (p + 2 * δ - 1) ≤ (|a₀| + 1) ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow (abs_nonneg a) ha_abs (by linarith)
        have h2p_nn : 0 ≤ (2 : ℝ) ^ (p + 2 * δ - 1) := Real.rpow_nonneg zero_le_two _
        nlinarith
    · refine ae_of_all _ fun x ↦ ?_
      have hmap : ContinuousAt (fun z : ℝ × ℝ ↦ (max (z.2 - x) 0, z.1 - 1)) (p, a₀) := by fun_prop
      have hmem : (max (a₀ - x) 0, p - 1) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        ⟨le_max_right _ _, sub_pos.mpr hp1⟩
      have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (max (z.2 - x) 0, z.1 - 1))
          (Ioi (1 : ℝ) ×ˢ univ) (Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        fun z hz ↦ ⟨le_max_right _ _, sub_pos.mpr hz.1⟩
      have hnhds : Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (p, a₀) :=
        prod_mem_nhds (Ioi_mem_nhds hp1) univ_mem
      exact (hc_piece.continuousWithinAt hmem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hmap, Filter.mem_of_superset hnhds hmaps⟩)
  have hcontR : ContinuousAt (fun z : ℝ × ℝ ↦
      ∫ x, (max (x - z.2) 0) ^ (z.1 - 1) * Real.log (max (x - z.2) 0) ∂μ) (p, a₀) := by
    refine continuousAt_of_dominated
      (bound := fun x ↦ δ⁻¹ + δ⁻¹ * ((1 : ℝ) + (2 : ℝ) ^ (p + 2 * δ - 1) *
        (|x| ^ (p + 2 * δ - 1) + (|a₀| + 1) ^ (p + 2 * δ - 1)))) ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun z ↦ (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds p hδ)
        (Metric.ball_mem_nhds a₀ zero_lt_one)] with ⟨q, a⟩ ⟨hq, ha⟩
      refine ae_of_all _ fun x ↦ ?_
      dsimp only at hq ha ⊢
      rw [Metric.mem_ball, Real.dist_eq] at hq ha
      have hp_sub_gt : 1 + 2 * δ ≤ p := by dsimp [δ]; linarith [min_le_left ((p - 1) / 3) (ε / 2)]
      have hq_lo : δ ≤ q - 1 := by linarith [(abs_lt.mp hq).1]
      have hq_hi : q - 1 + δ ≤ p + 2 * δ - 1 := by linarith [(abs_lt.mp hq).2]
      have ha_abs : |a| ≤ |a₀| + 1 := by
        linarith [(abs_lt.mp ha).1, (abs_lt.mp ha).2, abs_sub_abs_le_abs_sub a a₀]
      rw [Real.norm_eq_abs]
      refine (abs_rpow_mul_log_le (le_max_right _ _) hδ hq_lo).trans ?_
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le))
      rcases le_or_gt (max (x - a) 0) 1 with hle | hgt
      · have h1 : (max (x - a) 0) ^ (q - 1 + δ) ≤ 1 := by
          rcases eq_or_lt_of_le (le_max_right (x - a) 0) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith)]; exact zero_le_one
          · exact Real.rpow_le_one hpos.le hle (by linarith)
        have hnn : 0 ≤ (2 : ℝ) ^ (p + 2 * δ - 1) *
            (|x| ^ (p + 2 * δ - 1) + (|a₀| + 1) ^ (p + 2 * δ - 1)) := by positivity
        linarith
      · have h1 : (max (x - a) 0) ^ (q - 1 + δ) ≤ (max (x - a) 0) ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hgt.le hq_hi
        have h2 : (max (x - a) 0) ^ (p + 2 * δ - 1) ≤ |x - a| ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow (le_max_right _ _)
            (max_le (le_abs_self _) (abs_nonneg _)) (by linarith)
        have h3 := abs_sub_rpow_le (by linarith : 0 ≤ p + 2 * δ - 1) x a
        have h4 : |a| ^ (p + 2 * δ - 1) ≤ (|a₀| + 1) ^ (p + 2 * δ - 1) :=
          Real.rpow_le_rpow (abs_nonneg a) ha_abs (by linarith)
        have h2p_nn : 0 ≤ (2 : ℝ) ^ (p + 2 * δ - 1) := Real.rpow_nonneg zero_le_two _
        nlinarith
    · refine ae_of_all _ fun x ↦ ?_
      have hmap : ContinuousAt (fun z : ℝ × ℝ ↦ (max (x - z.2) 0, z.1 - 1)) (p, a₀) := by fun_prop
      have hmem : (max (x - a₀) 0, p - 1) ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
        ⟨le_max_right _ _, sub_pos.mpr hp1⟩
      have hmaps : MapsTo (fun z : ℝ × ℝ ↦ (max (x - z.2) 0, z.1 - 1))
          (Ioi (1 : ℝ) ×ˢ univ) (Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        fun z hz ↦ ⟨le_max_right _ _, sub_pos.mpr hz.1⟩
      have hnhds : Ioi (1 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 (p, a₀) :=
        prod_mem_nhds (Ioi_mem_nhds hp1) univ_mem
      exact (hc_piece.continuousWithinAt hmem).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hmap, Filter.mem_of_superset hnhds hmaps⟩)
  exact hcontL.sub hcontR

/-- Continuity of $p \mapsto \nu_p(\mu)$ at any $p > 1$ when
$p + \varepsilon \in \mathcal{D}_\mu$. -/
theorem continuousAt_pMean {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ) :
    ContinuousAt (pMean μ) p := by
  have hp : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  rw [Metric.continuousAt_iff]
  intro η hη
  set a : ℝ := pMean μ p - η / 2
  set b : ℝ := pMean μ p + η / 2
  have hpa : pMeanBalance μ p a < 0 := (lt_pMean_iff hp1 hp).mp (by dsimp [a]; linarith)
  have hpb : 0 < pMeanBalance μ p b := (pMean_lt_iff hp1 hp).mp (by dsimp [b]; linarith)
  have hca : ContinuousAt (fun q ↦ pMeanBalance μ q a) p :=
    (hasDerivAt_pMeanBalance_left hp1 hε hpε a).continuousAt
  have hcb : ContinuousAt (fun q ↦ pMeanBalance μ q b) p :=
    (hasDerivAt_pMeanBalance_left hp1 hε hpε b).continuousAt
  have hev_a : ∀ᶠ q in 𝓝 p, pMeanBalance μ q a < 0 := hca.eventually (Iio_mem_nhds hpa)
  have hev_b : ∀ᶠ q in 𝓝 p, 0 < pMeanBalance μ q b := hcb.eventually (Ioi_mem_nhds hpb)
  have hev_q : ∀ᶠ q in 𝓝 p, 1 < q ∧ q < p + ε :=
    Ioo_mem_nhds hp1 (by linarith)
  have hev := (hev_a.and hev_b).and hev_q
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  obtain ⟨⟨hqa, hqb⟩, hq1, hq_lt⟩ := hball hq
  have hq_dom : q ∈ pMeanDomain μ := mem_pMeanDomain_of_le hq1.le hq_lt.le hpε
  have hgt : a < pMean μ q := (lt_pMean_iff hq1 hq_dom).mpr hqa
  have hlt : pMean μ q < b := (pMean_lt_iff hq1 hq_dom).mpr hqb
  rw [Real.dist_eq, abs_lt]
  dsimp [a, b] at hgt hlt
  constructor <;> linarith

/-- Suppose there exists $C \in \mathbb{R}$ such that on a
convex domain $S \subseteq [1, \infty)$ on which $p \mapsto \nu_p(\mu)$ is continuous, whenever
$p \in S$ satisfies $p > p'$ (with $p' \in S$) and $\nu_p(\mu) > C$, $p \mapsto \nu_p(\mu)$ is
differentiable at $p$ with $\frac{d}{dp}\nu_p(\mu) > 0$. If $\nu_{p'}(\mu) > C$, then
$\nu_p(\mu) > C$ for all $p \in S \cap [p', \infty)$ and $p \mapsto \nu_p(\mu)$ is strictly
increasing on $S \cap [p', \infty)$. -/
theorem strictMonoOn_pMean_of_gt_threshold {μ : Measure ℝ}
    {S : Set ℝ} {C p' : ℝ}
    (hS_conv : Convex ℝ S)
    (hcont : ContinuousOn (pMean μ) S)
    (hp' : p' ∈ S) (hgt_p' : C < pMean μ p')
    (hderiv_pos : ∀ p ∈ S, p' < p → C < pMean μ p →
      DifferentiableAt ℝ (pMean μ) p ∧ 0 < deriv (pMean μ) p) :
    (∀ p ∈ S, p' ≤ p → C < pMean μ p) ∧ StrictMonoOn (pMean μ) (S ∩ Ici p') := by
  have h_all_gt : ∀ p ∈ S, p' ≤ p → C < pMean μ p := by
    intro p₁ hp₁S hp'p₁
    by_contra hle
    push Not at hle
    have hp'_lt_p₁ : p' < p₁ := by
      rcases eq_or_lt_of_le hp'p₁ with rfl | hlt
      · linarith
      · exact hlt
    have hIcc_sub : Icc p' p₁ ⊆ S := hS_conv.ordConnected.out hp' hp₁S
    set B : Set ℝ := {q ∈ Icc p' p₁ | pMean μ q ≤ C}
    have hB_nonempty : B.Nonempty := ⟨p₁, ⟨hp'p₁, le_rfl⟩, hle⟩
    have hB_bdd : BddBelow B := ⟨p', fun q hq ↦ hq.1.1⟩
    set q₀ : ℝ := sInf B
    have hq₀_ge : p' ≤ q₀ := le_csInf hB_nonempty fun q hq ↦ hq.1.1
    have hq₀_le : q₀ ≤ p₁ := csInf_le hB_bdd ⟨⟨hp'p₁, le_rfl⟩, hle⟩
    have hB_closed : IsClosed B := by
      refine isClosed_iff_clusterPt.mpr fun x hx ↦ ?_
      have hx_cl : x ∈ closure (Icc p' p₁) :=
        closure_mono (fun y (hy : y ∈ B) ↦ hy.1) (mem_closure_iff_clusterPt.mpr hx)
      have hx_Icc : x ∈ Icc p' p₁ := isClosed_Icc.closure_subset hx_cl
      refine ⟨hx_Icc, ?_⟩
      by_contra hgt
      push Not at hgt
      have hc_x : ContinuousWithinAt (pMean μ) (Icc p' p₁) x :=
        (hcont.mono hIcc_sub) x hx_Icc
      have hev : ∀ᶠ y in 𝓝[Icc p' p₁] x, C < pMean μ y :=
        hc_x.eventually (Ioi_mem_nhds hgt)
      have hev_B : ∀ᶠ y in 𝓝[B] x, C < pMean μ y :=
        hev.filter_mono (nhdsWithin_mono x (fun y (hy : y ∈ B) ↦ hy.1))
      have hmem : ∀ᶠ y in 𝓝[B] x, C < pMean μ y ∧ y ∈ B :=
        hev_B.and self_mem_nhdsWithin
      have hne : (𝓝[B] x).NeBot := hx
      rcases hmem.exists with ⟨y, hgt_y, hyB⟩
      linarith [hyB.2]
    have hq₀_mem : q₀ ∈ B := hB_closed.csInf_mem hB_nonempty hB_bdd
    have hp'_lt_q₀ : p' < q₀ := lt_of_le_of_ne hq₀_ge fun heq ↦ by
      have hp'C : pMean μ p' ≤ C := heq ▸ hq₀_mem.2
      linarith
    have hmono : StrictMonoOn (pMean μ) (Icc p' q₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc p' q₀)
        (hcont.mono (fun r hr ↦ hIcc_sub ⟨hr.1, hr.2.trans hq₀_le⟩)) fun r hr ↦ ?_
      rw [interior_Icc, mem_Ioo] at hr
      have hrS : r ∈ S := hIcc_sub ⟨hr.1.le, hr.2.le.trans hq₀_le⟩
      have hr_notB : r ∉ B := fun hrB ↦ not_lt.mpr (csInf_le hB_bdd hrB) hr.2
      have hr_gt : C < pMean μ r := by
        by_contra hle_r
        push Not at hle_r
        exact hr_notB ⟨⟨hr.1.le, hr.2.le.trans hq₀_le⟩, hle_r⟩
      exact (hderiv_pos r hrS hr.1 hr_gt).2
    have hlt_q₀ := hmono ⟨le_rfl, hp'_lt_q₀.le⟩ ⟨hp'_lt_q₀.le, le_rfl⟩ hp'_lt_q₀
    linarith [hq₀_mem.2]
  refine ⟨h_all_gt, fun p₁ hp₁ p₂ hp₂ hp₁p₂ ↦ ?_⟩
  have hIcc_sub : Icc p₁ p₂ ⊆ S := hS_conv.ordConnected.out hp₁.1 hp₂.1
  refine strictMonoOn_of_deriv_pos (convex_Icc p₁ p₂) (hcont.mono hIcc_sub) (fun r hr ↦ ?_)
    ⟨le_rfl, hp₁p₂.le⟩ ⟨hp₁p₂.le, le_rfl⟩ hp₁p₂
  rw [interior_Icc, mem_Ioo] at hr
  have hrS : r ∈ S := hIcc_sub ⟨hr.1.le, hr.2.le⟩
  have hp'r : p' < r := lt_of_le_of_lt hp₁.2 hr.1
  exact (hderiv_pos r hrS hp'r (h_all_gt r hrS hp'r.le)).2

/-- The moment domain $\mathcal{D}_\mu$ of any probability measure is convex. -/
theorem convex_pMeanDomain (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Convex ℝ (pMeanDomain μ) := by
  intro p hp q hq a b ha hb hab
  simp only [smul_eq_mul]
  have hp1 : 1 ≤ p := (mem_pMeanDomain_iff.mp hp).1
  have hq1 : 1 ≤ q := (mem_pMeanDomain_iff.mp hq).1
  have hcomb1 : 1 ≤ a * p + b * q := by
    calc (1 : ℝ) = a * 1 + b * 1 := by linarith
      _ ≤ a * p + b * q := add_le_add (mul_le_mul_of_nonneg_left hp1 ha)
          (mul_le_mul_of_nonneg_left hq1 hb)
  rcases le_total p q with hpq | hqp
  · refine mem_pMeanDomain_of_le hcomb1 ?_ hq
    nlinarith
  · refine mem_pMeanDomain_of_le hcomb1 ?_ hp
    nlinarith

/-- Left-continuity of $p \mapsto \nu_p(\mu)$ at any $p_0 > 1$ in $\mathcal{D}_\mu$ (including a
possible finite right endpoint of $\mathcal{D}_\mu$). -/
theorem continuousWithinAt_pMean_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀ : p₀ ∈ pMeanDomain μ) :
    ContinuousWithinAt (pMean μ) (Iic p₀) p₀ := by
  have h_lo : ∀ᶠ q in 𝓝[≤] p₀, (1 + p₀) / 2 < q :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
  have hev_win : ∀ᶠ q in 𝓝[≤] p₀, (1 + p₀) / 2 < q ∧ q ≤ p₀ :=
    h_lo.and self_mem_nhdsWithin
  have hrpow_lim : ∀ u : ℝ, 0 ≤ u →
      Tendsto (fun q : ℝ ↦ u ^ (q - 1)) (𝓝[≤] p₀) (𝓝 (u ^ (p₀ - 1))) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hupos
    · rw [Real.zero_rpow (sub_pos.mpr hp₀1).ne']
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_lo] with q hq
      exact (Real.zero_rpow (by linarith : q - 1 ≠ 0)).symm
    · have hc : ContinuousAt (fun q : ℝ ↦ u ^ (q - 1)) p₀ :=
        (Real.continuousAt_const_rpow hupos.ne').comp
          (continuousAt_id.sub (continuousAt_const (y := (1 : ℝ))))
      exact hc.continuousWithinAt
  have hbal_left : ∀ a : ℝ, ContinuousWithinAt (fun q ↦ pMeanBalance μ q a) (Iic p₀) p₀ := by
    intro a
    have hdomL : Integrable (fun x : ℝ ↦ (1 : ℝ) + (max (a - x) 0) ^ (p₀ - 1)) μ :=
      (integrable_const 1).add (integrable_posPart_sub_left_rpow hp₀ a)
    have hdomR : Integrable (fun x : ℝ ↦ (1 : ℝ) + (max (x - a) 0) ^ (p₀ - 1)) μ :=
      (integrable_const 1).add (integrable_posPart_sub_rpow hp₀ a)
    have hlimL : Tendsto (fun q ↦ ∫ x, (max (a - x) 0) ^ (q - 1) ∂μ) (𝓝[≤] p₀)
        (𝓝 (∫ x, (max (a - x) 0) ^ (p₀ - 1) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (1 : ℝ) + (max (a - x) 0) ^ (p₀ - 1)) ?_ ?_ hdomL ?_
      · filter_upwards [h_lo] with q hq
        have hq0 : 0 ≤ q - 1 := by linarith
        fun_prop
      · filter_upwards [hev_win] with q ⟨hq_lo, hq_hi⟩
        refine ae_of_all _ fun x ↦ ?_
        have hu : 0 ≤ max (a - x) 0 := le_max_right _ _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hu _)]
        rcases le_or_gt (max (a - x) 0) 1 with hu1 | hu1
        · have hle1 : (max (a - x) 0) ^ (q - 1) ≤ 1 :=
            Real.rpow_le_one hu hu1 (by linarith : 0 ≤ q - 1)
          linarith [Real.rpow_nonneg hu (p₀ - 1)]
        · linarith [Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith : q - 1 ≤ p₀ - 1)]
      · exact ae_of_all _ fun x ↦ hrpow_lim (max (a - x) 0) (le_max_right _ _)
    have hlimR : Tendsto (fun q ↦ ∫ x, (max (x - a) 0) ^ (q - 1) ∂μ) (𝓝[≤] p₀)
        (𝓝 (∫ x, (max (x - a) 0) ^ (p₀ - 1) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (1 : ℝ) + (max (x - a) 0) ^ (p₀ - 1)) ?_ ?_ hdomR ?_
      · filter_upwards [h_lo] with q hq
        have hq0 : 0 ≤ q - 1 := by linarith
        fun_prop
      · filter_upwards [hev_win] with q ⟨hq_lo, hq_hi⟩
        refine ae_of_all _ fun x ↦ ?_
        have hu : 0 ≤ max (x - a) 0 := le_max_right _ _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hu _)]
        rcases le_or_gt (max (x - a) 0) 1 with hu1 | hu1
        · have hle1 : (max (x - a) 0) ^ (q - 1) ≤ 1 :=
            Real.rpow_le_one hu hu1 (by linarith : 0 ≤ q - 1)
          linarith [Real.rpow_nonneg hu (p₀ - 1)]
        · linarith [Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith : q - 1 ≤ p₀ - 1)]
      · exact ae_of_all _ fun x ↦ hrpow_lim (max (x - a) 0) (le_max_right _ _)
    have hsub := hlimL.sub hlimR
    rw [ContinuousWithinAt, pMeanBalance_def]
    exact hsub.congr fun q ↦ (pMeanBalance_def μ q a).symm
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro η hη
  set a : ℝ := pMean μ p₀ - η / 2
  set b : ℝ := pMean μ p₀ + η / 2
  have hpa : pMeanBalance μ p₀ a < 0 := (lt_pMean_iff hp₀1 hp₀).mp (by dsimp [a]; linarith)
  have hpb : 0 < pMeanBalance μ p₀ b := (pMean_lt_iff hp₀1 hp₀).mp (by dsimp [b]; linarith)
  have hev_a : ∀ᶠ q in 𝓝[≤] p₀, pMeanBalance μ q a < 0 :=
    (hbal_left a).eventually (Iio_mem_nhds hpa)
  have hev_b : ∀ᶠ q in 𝓝[≤] p₀, 0 < pMeanBalance μ q b :=
    (hbal_left b).eventually (Ioi_mem_nhds hpb)
  filter_upwards [hev_a, hev_b, hev_win] with q hqa hqb ⟨hq_lo, hq_le⟩
  have hq1 : 1 < q := by linarith
  have hq_dom : q ∈ pMeanDomain μ := mem_pMeanDomain_of_le hq1.le hq_le hp₀
  have hgt : a < pMean μ q := (lt_pMean_iff hq1 hq_dom).mpr hqa
  have hlt : pMean μ q < b := (pMean_lt_iff hq1 hq_dom).mpr hqb
  rw [Real.dist_eq, abs_lt]
  dsimp [a, b] at hgt hlt
  constructor <;> linarith

/-- Full-domain continuity: for any probability measure $\mu$ with a uniquely defined median $m$,
$p \mapsto \nu_p(\mu)$ is continuous on the entire moment domain $\mathcal{D}_\mu$. -/
theorem continuousOn_pMeanDomain {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m : ℝ} (hm : HasUniqueMedian μ m) :
    ContinuousOn (pMean μ) (pMeanDomain μ) := by
  intro p hp
  rcases eq_or_lt_of_le (mem_pMeanDomain_iff.mp hp).1 with rfl | hp1
  · by_cases hex : ∃ p₀ ∈ pMeanDomain μ, 1 < p₀
    · obtain ⟨p₀, hp₀, hp₀1⟩ := hex
      have hgt : ContinuousWithinAt (pMean μ) (Ioi 1) 1 :=
        tendsto_pMean_nhdsGT_one hm hp₀1 hp₀
      have hge : ContinuousWithinAt (pMean μ) (Ici 1) 1 :=
        continuousWithinAt_Ioi_iff_Ici.mp hgt
      exact hge.mono fun q hq ↦ (mem_pMeanDomain_iff.mp hq).1
    · push Not at hex
      have hsub : pMeanDomain μ ⊆ {(1 : ℝ)} := fun q hq ↦
        mem_singleton_iff.mpr (le_antisymm (hex q hq) (mem_pMeanDomain_iff.mp hq).1)
      exact (continuousWithinAt_singleton (f := pMean μ) (x := 1)).mono hsub
  · by_cases hex : ∃ q ∈ pMeanDomain μ, p < q
    · obtain ⟨q, hq, hpq⟩ := hex
      have hε : 0 < q - p := sub_pos.mpr hpq
      have hpε : p + (q - p) ∈ pMeanDomain μ := by
        simpa only [add_sub_cancel] using hq
      exact (continuousAt_pMean hp1 hε hpε).continuousWithinAt
    · push Not at hex
      exact (continuousWithinAt_pMean_Iic hp1 hp).mono fun q hq ↦ hex q hq

/-- Interior-derivative threshold bootstrap on $\mathcal{D}_\mu$: if $\mu$ has unique median $m$,
$p' \in \mathcal{D}_\mu$ satisfies $\nu_{p'}(\mu) > C$, and at every interior point $p > p'$ of
$\mathcal{D}_\mu$ (meaning $p + \varepsilon \in \mathcal{D}_\mu$ for some $\varepsilon > 0$) with
$\nu_p(\mu) > C$ the map $p \mapsto \nu_p(\mu)$ is differentiable with positive derivative, then
$\nu_p(\mu) > C$ for all $p \in \mathcal{D}_\mu \cap [p', \infty)$ and $p \mapsto \nu_p(\mu)$ is
strictly increasing on $\mathcal{D}_\mu \cap [p', \infty)$. -/
theorem strictMonoOn_pMeanDomain_of_gt_threshold {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m C p' : ℝ} (hm : HasUniqueMedian μ m)
    (hp' : p' ∈ pMeanDomain μ) (hgt_p' : C < pMean μ p')
    (hderiv_pos : ∀ p, p' < p → (∃ ε > 0, p + ε ∈ pMeanDomain μ) → C < pMean μ p →
      DifferentiableAt ℝ (pMean μ) p ∧ 0 < deriv (pMean μ) p) :
    (∀ p ∈ pMeanDomain μ, p' ≤ p → C < pMean μ p) ∧
      StrictMonoOn (pMean μ) (pMeanDomain μ ∩ Ici p') := by
  have hcont := continuousOn_pMeanDomain hm
  have hconv := convex_pMeanDomain μ
  have h_all_gt : ∀ p ∈ pMeanDomain μ, p' ≤ p → C < pMean μ p := by
    intro p₁ hp₁ hp'p₁
    rcases eq_or_lt_of_le hp'p₁ with rfl | hp'p₁_lt
    · exact hgt_p'
    have hIcc_sub : Icc p' p₁ ⊆ pMeanDomain μ := hconv.ordConnected.out hp' hp₁
    have hsub := strictMonoOn_pMean_of_gt_threshold (convex_Ico p' p₁)
      (hcont.mono (Ico_subset_Icc_self.trans hIcc_sub))
      ⟨le_rfl, hp'p₁_lt⟩ hgt_p' fun p hpIco hp'p hCp ↦
        hderiv_pos p hp'p ⟨p₁ - p, sub_pos.mpr hpIco.2, by simpa only [add_sub_cancel] using hp₁⟩
          hCp
    set pm : ℝ := (p' + p₁) / 2
    have hpm_lt : pm < p₁ := by dsimp [pm]; linarith
    have hp'_lt_pm : p' < pm := by dsimp [pm]; linarith
    have hpm_mem : pm ∈ Ico p' p₁ ∧ p' ≤ pm := ⟨⟨hp'_lt_pm.le, hpm_lt⟩, hp'_lt_pm.le⟩
    have hpm_gt : pMean μ p' < pMean μ pm :=
      hsub.2 ⟨⟨le_rfl, hp'p₁_lt⟩, le_rfl⟩ hpm_mem hp'_lt_pm
    have hp₁_gt_1 : 1 < p₁ := lt_of_le_of_lt (mem_pMeanDomain_iff.mp hp').1 hp'p₁_lt
    have hlim : Tendsto (pMean μ) (𝓝[<] p₁) (𝓝 (pMean μ p₁)) :=
      (continuousWithinAt_pMean_Iic hp₁_gt_1 hp₁).mono_left (nhdsWithin_mono p₁ Iio_subset_Iic_self)
    have h_gt_pm : ∀ᶠ q in 𝓝[<] p₁, pm < q := nhdsWithin_le_nhds (Ioi_mem_nhds hpm_lt)
    have hle_p₁ : pMean μ pm ≤ pMean μ p₁ := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [h_gt_pm, self_mem_nhdsWithin] with q hpmq hqp₁
      exact (hsub.2 hpm_mem ⟨⟨(hp'_lt_pm.trans hpmq).le, hqp₁⟩, (hp'_lt_pm.trans hpmq).le⟩ hpmq).le
    linarith
  refine ⟨h_all_gt, fun p₁ hp₁ p₂ hp₂ hp₁p₂ ↦ ?_⟩
  have hIcc_sub : Icc p₁ p₂ ⊆ pMeanDomain μ := hconv.ordConnected.out hp₁.1 hp₂.1
  refine strictMonoOn_of_deriv_pos (convex_Icc p₁ p₂) (hcont.mono hIcc_sub) (fun r hr ↦ ?_)
    ⟨le_rfl, hp₁p₂.le⟩ ⟨hp₁p₂.le, le_rfl⟩ hp₁p₂
  rw [interior_Icc, mem_Ioo] at hr
  have hr_dom : r ∈ pMeanDomain μ := hIcc_sub ⟨hr.1.le, hr.2.le⟩
  have hp'r : p' < r := lt_of_le_of_lt hp₁.2 hr.1
  exact (hderiv_pos r hp'r
    ⟨p₂ - r, sub_pos.mpr hr.2, by simpa only [add_sub_cancel] using hp₂.1⟩
    (h_all_gt r hr_dom hp'r.le)).2

end Papers.arxiv_2209_11139

end
