module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.DominanceCriteria
public import Papers.arxiv_2209_11139.InflectionCriteria
public import TauCeti.Probability.Distributions.LogLogistic.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Density

/-!
# True Positive Skewness of the Log-Logistic Distribution

This module formalizes Example 2.20 (Log-logistic distribution) from Kovchegov, Negrón, Pertel,
and Wang (`arXiv:2209.11139v1`) under standard Lean axioms, covering the general scale-shape
family `TauCeti.Probability.logLogisticMeasure a β` ($a > 0$, $\beta > 0$):

* Moment domain $\mathcal{D}_\mu = [1, 1 + \beta)$ (`pMeanDomain_logLogisticMeasure`).
* Unique median $\nu_1 = a$
  (`hasUniqueMedian_logLogisticMeasure`, `pMean_one_logLogisticMeasure`).
* Mode $\nu_0 = 0$ for $0 < \beta \le 1$ (with strictly decreasing density on $(0, \infty)$) and
  $\nu_0 = a ((\beta - 1) / (\beta + 1))^{1 / \beta}$ for $\beta > 1$ (continuous on $\mathbb{R}$,
  $C^2$ on $(0, \infty)$, unimodal with unique mode $\nu_0$).
* Exact second-derivative sign factorization via `logLogisticInflectionPoly` and exact
  inflection-point characterization for $1 < \beta \le 2$
  (`hasExactInflectionPoints_logLogisticPDFReal`), with $\theta^- \le 0 \iff \beta \le 2$,
  $\theta^+ > \nu_0 \iff \beta > 1$, and $\theta^+ < a \iff 1 \le \beta < 2$.
* Main theorem: $\mathrm{LogLogistic}(a, \beta)$ is truly positively skewed whenever
  $a > 0$ and $0 < \beta < 2$ (`isTrulyPositivelySkewed_logLogisticMeasure`).

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 2.4, Example 2.20 (`Log-logistic distribution`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_11139

open MeasureTheory ProbabilityTheory Filter Set Topology TauCeti.Probability
open scoped ENNReal NNReal ContDiff

/-! ### 1. Moment domain and unique median -/

private lemma logLogisticMeasure_withDensity (a β : ℝ) :
    logLogisticMeasure a β =
      volume.withDensity fun x ↦ ENNReal.ofReal (logLogisticPDFReal a β x) := by
  rw [logLogisticMeasure_eq_withDensity, funext (logLogisticPDF_eq_ofReal a β)]

private lemma map_scale_logLogisticMeasure_one {a β : ℝ} (ha : 0 < a) :
    (logLogisticMeasure 1 β).map (fun x ↦ a * x + 0) = logLogisticMeasure a β := by
  simpa only [add_zero, mul_one] using map_mul_logLogisticMeasure ha 1 β

private lemma logLogisticPDFReal_one_of_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    logLogisticPDFReal 1 β x = β * x ^ (β - 1) / (1 + x ^ β) ^ 2 := by
  simp [logLogisticPDFReal_of_pos zero_lt_one hβ hx]

private lemma logLogisticPDFReal_scale {a β : ℝ} (ha : 0 < a) (x : ℝ) :
    logLogisticPDFReal a β x = a⁻¹ * logLogisticPDFReal 1 β (a⁻¹ * x) := by
  by_cases hβ : 0 < β
  · rcases le_or_gt x 0 with hx | hx
    · have hax : a⁻¹ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ha.le) hx
      rw [logLogisticPDFReal_of_nonpos hx, logLogisticPDFReal_of_nonpos hax, mul_zero]
    · have hax : 0 < a⁻¹ * x := mul_pos (inv_pos.mpr ha) hx
      rw [logLogisticPDFReal_of_pos ha hβ hx, logLogisticPDFReal_one_of_pos hβ hax,
        show x / a = a⁻¹ * x by ring]
      ring
  · rw [logLogisticPDFReal_of_not_pos (fun h ↦ hβ h.2),
      logLogisticPDFReal_of_not_pos (fun h ↦ hβ h.2), mul_zero]

private lemma pMeanDomain_logLogisticMeasure_one {β : ℝ} (hβ : 0 < β) :
    pMeanDomain (logLogisticMeasure 1 β) = Ico 1 (1 + β) := by
  have : IsProbabilityMeasure (logLogisticMeasure 1 β) :=
    isProbabilityMeasure_logLogisticMeasure zero_lt_one hβ
  have hfm : AEMeasurable (logLogisticPDFReal 1 β) volume :=
    (measurable_logLogisticPDFReal 1 β).aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] logLogisticPDFReal 1 β :=
    ae_of_all _ (logLogisticPDFReal_nonneg 1 β)
  have hint_pdf : Integrable (logLogisticPDFReal 1 β) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity
      (logLogisticMeasure_withDensity 1 β) hfm hf_nn
  ext p
  rw [mem_pMeanDomain_iff, mem_Ico]
  refine and_congr_right fun hp1 ↦ ?_
  rw [logLogisticMeasure_withDensity,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn]
  simp_rw [smul_eq_mul]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ)), integrableOn_union]
  have hIic : IntegrableOn (fun x : ℝ ↦ logLogisticPDFReal 1 β x * |x| ^ (p - 1))
      (Iic 1) volume := by
    refine hint_pdf.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (logLogisticPDFReal_nonneg 1 β x)
      (Real.rpow_nonneg (abs_nonneg x) _))]
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [logLogisticPDFReal_of_nonpos hx0, zero_mul]
    · rw [abs_of_pos hx0]
      exact mul_le_of_le_one_right (logLogisticPDFReal_nonneg 1 β x)
        (Real.rpow_le_one hx0.le hx (sub_nonneg.mpr hp1))
  rw [and_iff_right hIic]
  have hpt : ∀ x > (1 : ℝ),
      logLogisticPDFReal 1 β x * |x| ^ (p - 1) =
        β * (x ^ (β - 1) * x ^ (p - 1) / (1 + x ^ β) ^ 2) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [logLogisticPDFReal_one_of_pos hβ hx0, abs_of_pos hx0]
    ring
  have hpow_div : ∀ x > (0 : ℝ), x ^ (β - 1) * x ^ (p - 1) / (x ^ β) ^ 2 = x ^ (p - β - 2) :=
    fun x hx0 ↦ by
      rw [← Real.rpow_two (x ^ β), ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
        ← Real.rpow_sub hx0]
      congr 1; ring
  constructor
  · intro hint
    have hlow : IntegrableOn (fun x : ℝ ↦ x ^ (p - β - 2)) (Ioi 1) volume := by
      refine (hint.const_mul (β / 4)⁻¹).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have h1x : 1 ≤ x ^ β := Real.one_le_rpow (mem_Ioi.mp hx).le hβ.le
      have hxβ_pos : 0 < x ^ β := by positivity
      have hden_le : (1 + x ^ β) ^ 2 ≤ 4 * (x ^ β) ^ 2 := by nlinarith
      have hdiv_le : x ^ (p - β - 2) ≤ 4 * (x ^ (β - 1) * x ^ (p - 1) / (1 + x ^ β) ^ 2) := by
        rw [← hpow_div x hx0, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ x ^ (β - 1) * x ^ (p - 1) := by positivity
        nlinarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), hpt x hx]
      calc x ^ (p - β - 2)
          ≤ 4 * (x ^ (β - 1) * x ^ (p - 1) / (1 + x ^ β) ^ 2) := hdiv_le
        _ = (β / 4)⁻¹ * (β * (x ^ (β - 1) * x ^ (p - 1) / (1 + x ^ β) ^ 2)) := by
            field_simp [hβ.ne']
    linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hlow]
  · intro hpβ
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (p - β - 2)) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)
    refine (hrpow.const_mul β).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxβ_pos : 0 < x ^ β := by positivity
    have hden_le : (x ^ β) ^ 2 ≤ (1 + x ^ β) ^ 2 := by nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (logLogisticPDFReal_nonneg 1 β x)
      (Real.rpow_nonneg (abs_nonneg x) _)), hpt x hx, ← hpow_div x hx0]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le) hβ.le

/-- For $a > 0$ and $\beta > 0$, the moment domain of $\mathrm{LogLogistic}(a, \beta)$ is
$[1, 1 + \beta)$. -/
theorem pMeanDomain_logLogisticMeasure {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    pMeanDomain (logLogisticMeasure a β) = Ico 1 (1 + β) := by
  have : IsProbabilityMeasure (logLogisticMeasure 1 β) :=
    isProbabilityMeasure_logLogisticMeasure zero_lt_one hβ
  rw [← map_scale_logLogisticMeasure_one ha, pMeanDomain_map_affine ha.ne',
    pMeanDomain_logLogisticMeasure_one hβ]

/-- For $a > 0$ and $\beta > 0$, the moment domain of $\mathrm{LogLogistic}(a, \beta)$ has
nonempty interior (containing $1 + \beta / 2$). -/
theorem nonempty_interior_pMeanDomain_logLogisticMeasure {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    (interior (pMeanDomain (logLogisticMeasure a β))).Nonempty := by
  rw [pMeanDomain_logLogisticMeasure ha hβ, interior_Ico]
  exact ⟨1 + β / 2, by linarith, by linarith⟩

/-- For $a > 0$ and $\beta > 0$, $a$ is the unique median of $\mathrm{LogLogistic}(a, \beta)$. -/
theorem hasUniqueMedian_logLogisticMeasure {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    HasUniqueMedian (logLogisticMeasure a β) a := by
  rw [hasUniqueMedian_iff]
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [cdf_logLogisticMeasure_eq ha hβ a, ite_eq_right_iff.mpr (fun h ↦ absurd ha h.not_gt),
      div_self ha.ne', Real.one_rpow]
    norm_num
  · rw [cdf_logLogisticMeasure_eq ha hβ x]
    split_ifs with hx0
    · norm_num
    · have hx_pos : 0 < x := lt_of_not_ge hx0
      have hpow_pos : 0 < (x / a) ^ β := Real.rpow_pos_of_pos (div_pos hx_pos ha) β
      have hneg_gt : 1 < (x / a) ^ (-β) := by
        rw [Real.rpow_neg (div_pos hx_pos ha).le]
        exact (one_lt_inv₀ hpow_pos).mpr
          (Real.rpow_lt_one (div_nonneg hx_pos.le ha.le) ((div_lt_one ha).mpr hx) hβ)
      simpa only [one_div] using
        inv_strictAnti₀ two_pos (by linarith : (2 : ℝ) < 1 + (x / a) ^ (-β))
  · have hx_pos : 0 < x := ha.trans hx
    rw [cdf_logLogisticMeasure_eq ha hβ x,
      ite_eq_right_iff.mpr (fun h ↦ absurd hx_pos h.not_gt)]
    have hpow_pos : 0 < (x / a) ^ (-β) := Real.rpow_pos_of_pos (div_pos hx_pos ha) (-β)
    have hneg_lt : (x / a) ^ (-β) < 1 := by
      rw [Real.rpow_neg (div_pos hx_pos ha).le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow ((one_lt_div ha).mpr hx) hβ)
    simpa only [one_div] using inv_strictAnti₀
      (by linarith : 0 < 1 + (x / a) ^ (-β)) (by linarith : 1 + (x / a) ^ (-β) < 2)

/-- For $a > 0$ and $\beta > 0$, the $1$-mean (median) of $\mathrm{LogLogistic}(a, \beta)$ is
$a$. -/
theorem pMean_one_logLogisticMeasure {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    pMean (logLogisticMeasure a β) 1 = a :=
  pMean_one_eq_of_hasUniqueMedian (hasUniqueMedian_logLogisticMeasure ha hβ)

/-! ### 2. Mode, decreasing case ($0 < \beta \le 1$), regularity, and unimodality ($\beta > 1$) -/

/-- Mode of $\mathrm{LogLogistic}(a, \beta)$: $0$ for $\beta \le 1$, and
$a ((\beta - 1) / (\beta + 1))^{1 / \beta}$ for $\beta > 1$. -/
def logLogisticMode (a β : ℝ) : ℝ :=
  if β ≤ 1 then 0 else a * ((β - 1) / (β + 1)) ^ (1 / β)

/-- Defining equation for `logLogisticMode`. -/
theorem logLogisticMode_def (a β : ℝ) :
    logLogisticMode a β = if β ≤ 1 then 0 else a * ((β - 1) / (β + 1)) ^ (1 / β) := by
  rfl

/-- For $\beta \le 1$, the mode of $\mathrm{LogLogistic}(a, \beta)$ is $0$. -/
@[simp]
theorem logLogisticMode_of_le_one {a β : ℝ} (hβ : β ≤ 1) : logLogisticMode a β = 0 := by
  rw [logLogisticMode_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβ h)]

/-- For $\beta > 1$, the mode of $\mathrm{LogLogistic}(a, \beta)$ is
$a ((\beta - 1) / (\beta + 1))^{1 / \beta}$. -/
@[simp]
theorem logLogisticMode_of_one_lt {a β : ℝ} (hβ : 1 < β) :
    logLogisticMode a β = a * ((β - 1) / (β + 1)) ^ (1 / β) := by
  rw [logLogisticMode_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hβ.not_ge)]

/-- For $a > 0$ and $\beta > 1$, `logLogisticMode a β` is strictly positive. -/
theorem logLogisticMode_pos {a β : ℝ} (ha : 0 < a) (hβ : 1 < β) :
    0 < logLogisticMode a β := by
  rw [logLogisticMode_of_one_lt hβ]
  have h1 : 0 < (β - 1) / (β + 1) := div_pos (by linarith) (by linarith)
  positivity

private lemma logLogisticMode_scale (a β : ℝ) :
    a * logLogisticMode 1 β = logLogisticMode a β := by
  rw [logLogisticMode_def, logLogisticMode_def]
  split_ifs <;> ring

private lemma logLogisticMode_one_rpow {β : ℝ} (hβ : 1 < β) :
    (logLogisticMode 1 β) ^ β = (β - 1) / (β + 1) := by
  have h1 : 0 < (β - 1) / (β + 1) := div_pos (by linarith) (by linarith)
  rw [logLogisticMode_of_one_lt hβ, one_mul, ← Real.rpow_mul h1.le,
    one_div_mul_cancel (by linarith : β ≠ 0), Real.rpow_one]

/-- For $a > 0$ and $0 < \beta \le 1$, the log-logistic density is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_logLogisticPDFReal_Ioi {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    StrictAntiOn (logLogisticPDFReal a β) (Ioi 0) := by
  intro x hx y hy hxy
  rw [logLogisticPDFReal_of_pos ha hβ0 hy, logLogisticPDFReal_of_pos ha hβ0 hx]
  have hux : 0 < x / a := div_pos hx ha
  have huy : 0 < y / a := div_pos hy ha
  have hpow : (y / a) ^ (β - 1) ≤ (x / a) ^ (β - 1) := by
    rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg huy.le, Real.rpow_neg hux.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hux _)
      (Real.rpow_le_rpow hux.le (div_lt_div_of_pos_right hxy ha).le (by linarith))
  have hden : (1 + (x / a) ^ β) ^ 2 < (1 + (y / a) ^ β) ^ 2 := by
    have hlt : 1 + (x / a) ^ β < 1 + (y / a) ^ β := by
      linarith [Real.rpow_lt_rpow hux.le (div_lt_div_of_pos_right hxy ha) hβ0]
    have hpos : 0 < 1 + (x / a) ^ β := by positivity
    nlinarith
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (div_pos hβ0 ha).le)
    (by positivity)).trans_lt (div_lt_div_of_pos_left
      (mul_pos (div_pos hβ0 ha) (Real.rpow_pos_of_pos hux _)) (by positivity) hden)

/-- For $a > 0$ and $\beta > 1$, `logLogisticPDFReal a β` is continuous on $\mathbb{R}$. -/
theorem continuous_logLogisticPDFReal {a β : ℝ} (ha : 0 < a) (hβ : 1 < β) :
    Continuous (logLogisticPDFReal a β) := by
  have heq : logLogisticPDFReal a β =
      fun x ↦ (β / a) * (max (x / a) 0) ^ (β - 1) / (1 + (max (x / a) 0) ^ β) ^ 2 := by
    ext x
    rcases le_or_gt x 0 with hx | hx
    · rw [logLogisticPDFReal_of_nonpos hx, max_eq_right (div_nonpos_of_nonpos_of_nonneg hx ha.le),
        Real.zero_rpow (by linarith), mul_zero, zero_div]
    · rw [logLogisticPDFReal_of_pos ha (by linarith) hx, max_eq_left (div_pos hx ha).le]
  rw [heq]
  have hmax : Continuous fun x : ℝ ↦ max (x / a) 0 :=
    (continuous_id.div_const a).max continuous_const
  refine (continuous_const.mul (hmax.rpow_const fun _ ↦ Or.inr (by linarith))).div
    ((continuous_const.add (hmax.rpow_const fun _ ↦ Or.inr (by linarith))).pow 2) fun x ↦ ?_
  have : 0 ≤ (max (x / a) 0) ^ β := Real.rpow_nonneg (le_max_right _ _) _
  positivity

/-- For $a > 0$ and $\beta > 0$, `logLogisticPDFReal a β` is $C^2$ on $(0, \infty)$. -/
theorem contDiffOn_logLogisticPDFReal {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    ContDiffOn ℝ 2 (logLogisticPDFReal a β) (Ioi 0) := by
  have hdiv : ContDiffOn ℝ 2 (fun x : ℝ ↦ x / a) (Ioi 0) := contDiffOn_id.div_const a
  refine ((contDiffOn_const.mul (hdiv.rpow_const_of_ne (fun x hx ↦ (div_pos hx ha).ne'))).div
    ((contDiffOn_const.add (hdiv.rpow_const_of_ne (fun x hx ↦ (div_pos hx ha).ne'))).pow 2)
    fun x hx ↦ ?_).congr fun x hx ↦ logLogisticPDFReal_of_pos ha hβ hx
  have : 0 < (x / a) ^ β := Real.rpow_pos_of_pos (div_pos hx ha) β
  positivity

private lemma hasDerivAt_logLogisticPDFReal_one {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (logLogisticPDFReal 1 β)
      (β * (x ^ (β - 2) * ((β - 1) - (β + 1) * x ^ β)) / (1 + x ^ β) ^ 3) x := by
  have hev : logLogisticPDFReal 1 β =ᶠ[𝓝 x]
      fun t : ℝ ↦ β * t ^ (β - 1) / (1 + t ^ β) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact logLogisticPDFReal_one_of_pos hβ ht
  have h1 : HasDerivAt (fun t : ℝ ↦ β * t ^ (β - 1)) (β * ((β - 1) * x ^ (β - 2))) x := by
    simpa only [one_mul, show β - 1 - 1 = β - 2 by ring] using
      ((hasDerivAt_id' x).rpow_const (p := β - 1) (Or.inl hx.ne')).const_mul β
  have h2_base : HasDerivAt (fun t : ℝ ↦ 1 + t ^ β) (β * x ^ (β - 1)) x := by
    simpa only [zero_add, one_mul] using
      (hasDerivAt_const x (1 : ℝ)).fun_add
        ((hasDerivAt_id' x).rpow_const (p := β) (Or.inl hx.ne'))
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ β) ^ 2)
      (2 * (1 + x ^ β) ^ 1 * (β * x ^ (β - 1))) x :=
    h2_base.pow 2
  have hden : 1 + x ^ β ≠ 0 := by positivity
  have hdiv := (h1.div h2 (pow_ne_zero 2 hden)).congr_of_eventuallyEq hev
  refine hdiv.congr_deriv ?_
  have hpow : (x ^ (β - 1)) ^ 2 = x ^ (β - 2) * x ^ β := by
    rw [sq, ← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  field_simp [hden]
  rw [hpow]
  ring

private lemma deriv_logLogisticPDFReal_one {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    deriv (logLogisticPDFReal 1 β) x =
      β * (x ^ (β - 2) * ((β - 1) - (β + 1) * x ^ β)) / (1 + x ^ β) ^ 3 :=
  (hasDerivAt_logLogisticPDFReal_one hβ hx).deriv

private lemma strictMono_strictAnti_one {β : ℝ} (hβ : 1 < β) :
    StrictMonoOn (logLogisticPDFReal 1 β) (Ioc 0 (logLogisticMode 1 β)) ∧
      StrictAntiOn (logLogisticPDFReal 1 β) (Ici (logLogisticMode 1 β)) := by
  have hβ0 : 0 < β := by linarith
  set ν₁ := logLogisticMode 1 β
  have hν₁_pos : 0 < ν₁ := logLogisticMode_pos zero_lt_one hβ
  have hν₁_pow : ν₁ ^ β = (β - 1) / (β + 1) := logLogisticMode_one_rpow hβ
  have hcont1 : Continuous (logLogisticPDFReal 1 β) :=
    continuous_logLogisticPDFReal zero_lt_one hβ
  refine ⟨?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ν₁) hcont1.continuousOn fun x hx ↦ ?_
    rw [interior_Ioc, mem_Ioo] at hx
    have hx0 : 0 < x := hx.1
    rw [deriv_logLogisticPDFReal_one hβ0 hx0]
    have hpow : x ^ β < (β - 1) / (β + 1) := hν₁_pow ▸ Real.rpow_lt_rpow hx0.le hx.2 hβ0
    have hfac : 0 < (β - 1) - (β + 1) * x ^ β := by
      have := mul_lt_mul_of_pos_left hpow (by linarith : 0 < β + 1)
      rw [mul_div_cancel₀ _ (by linarith : β + 1 ≠ 0)] at this
      linarith
    exact div_pos (mul_pos hβ0 (mul_pos (Real.rpow_pos_of_pos hx0 _) hfac))
      (pow_pos (add_pos one_pos (Real.rpow_pos_of_pos hx0 _)) 3)
  · refine strictAntiOn_of_deriv_neg (convex_Ici ν₁) hcont1.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx
    have hx0 : 0 < x := hν₁_pos.trans hx
    rw [deriv_logLogisticPDFReal_one hβ0 hx0]
    have hpow : (β - 1) / (β + 1) < x ^ β := hν₁_pow ▸ Real.rpow_lt_rpow hν₁_pos.le hx hβ0
    have hfac : (β - 1) - (β + 1) * x ^ β < 0 := by
      have := mul_lt_mul_of_pos_left hpow (by linarith : 0 < β + 1)
      rw [mul_div_cancel₀ _ (by linarith : β + 1 ≠ 0)] at this
      linarith
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hβ0 (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx0 _) hfac))
      (pow_pos (add_pos one_pos (Real.rpow_pos_of_pos hx0 _)) 3)

/-- For $a > 0$ and $\beta > 1$, `logLogisticPDFReal a β` is unimodal at `logLogisticMode a β`:
non-decreasing on $(0, \nu_0]$ and non-increasing on $[\nu_0, \infty)$. -/
theorem unimodal_logLogisticPDFReal {a β : ℝ} (ha : 0 < a) (hβ : 1 < β) :
    MonotoneOn (logLogisticPDFReal a β) (Ioc 0 (logLogisticMode a β)) ∧
      AntitoneOn (logLogisticPDFReal a β) (Ici (logLogisticMode a β)) := by
  obtain ⟨hmono1, hanti1⟩ := strictMono_strictAnti_one hβ
  have hmemIoc : ∀ {z}, z ∈ Ioc 0 (logLogisticMode a β) → a⁻¹ * z ∈ Ioc 0 (logLogisticMode 1 β) :=
    fun {z} hz ↦ ⟨mul_pos (inv_pos.mpr ha) hz.1,
      (inv_mul_le_iff₀ ha).mpr (by rw [logLogisticMode_scale a β]; exact hz.2)⟩
  have hmemIci : ∀ {z}, z ∈ Ici (logLogisticMode a β) → a⁻¹ * z ∈ Ici (logLogisticMode 1 β) :=
    fun {z} hz ↦ (le_inv_mul_iff₀ ha).mpr (by rw [logLogisticMode_scale a β]; exact hz)
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [logLogisticPDFReal_scale ha x, logLogisticPDFReal_scale ha y]
    exact mul_le_mul_of_nonneg_left
      (hmono1.monotoneOn (hmemIoc hx) (hmemIoc hy)
        (mul_le_mul_of_nonneg_left hxy (inv_pos.mpr ha).le))
      (inv_nonneg.mpr ha.le)
  · rw [logLogisticPDFReal_scale ha x, logLogisticPDFReal_scale ha y]
    exact mul_le_mul_of_nonneg_left
      (hanti1.antitoneOn (hmemIci hx) (hmemIci hy)
        (mul_le_mul_of_nonneg_left hxy (inv_pos.mpr ha).le))
      (inv_nonneg.mpr ha.le)

/-- For $a > 0$ and $\beta > 1$, `logLogisticMode a β` is the unique mode of
`logLogisticPDFReal a β` on $(0, \infty)$. -/
theorem isUniqueMode_logLogisticPDFReal {a β : ℝ} (ha : 0 < a) (hβ : 1 < β) :
    IsUniqueMode (logLogisticPDFReal a β) (Ioi 0) (logLogisticMode a β) := by
  obtain ⟨hm, ha1⟩ := strictMono_strictAnti_one hβ
  have hν₁_pos : 0 < logLogisticMode 1 β := logLogisticMode_pos zero_lt_one hβ
  rw [isUniqueMode_iff]
  refine ⟨logLogisticMode_pos ha hβ, fun x hx hne ↦ ?_⟩
  rw [logLogisticPDFReal_scale ha x, logLogisticPDFReal_scale ha (logLogisticMode a β),
    ← logLogisticMode_scale a β, inv_mul_cancel_left₀ ha.ne']
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr ha)
  have hne1 : a⁻¹ * x ≠ logLogisticMode 1 β := fun heq ↦ hne <| by
    rw [← mul_inv_cancel_left₀ ha.ne' x, heq, logLogisticMode_scale a β]
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · exact hm ⟨mul_pos (inv_pos.mpr ha) hx, hlt.le⟩ ⟨hν₁_pos, le_rfl⟩ hlt
  · exact ha1 (mem_Ici.mpr le_rfl) hgt.le hgt

/-! ### 3. Second derivative and inflection points ($\beta > 1$) -/

/-- Upper inflection point of $\mathrm{LogLogistic}(a, \beta)$ for $\beta > 1$:
$\theta^+ = a \bigl((2\beta^2 - 2 + \beta \sqrt{3\beta^2 - 3}) /
(\beta^2 + 3\beta + 2)\bigr)^{1 / \beta}$. -/
def logLogisticInflectionPlus (a β : ℝ) : ℝ :=
  a * ((2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2)) ^ (1 / β)

/-- Defining equation for `logLogisticInflectionPlus`. -/
theorem logLogisticInflectionPlus_def (a β : ℝ) :
    logLogisticInflectionPlus a β =
      a * ((2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2)) ^ (1 / β) := by
  rfl

/-- Lower inflection-point root in the variable $u = x^\beta$:
$(2\beta^2 - 2 - \beta \sqrt{3\beta^2 - 3}) / (\beta^2 + 3\beta + 2)$. -/
def logLogisticInflectionMinusSq (β : ℝ) : ℝ :=
  (2 * β ^ 2 - 2 - β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2)

/-- Defining equation for `logLogisticInflectionMinusSq`. -/
theorem logLogisticInflectionMinusSq_def (β : ℝ) :
    logLogisticInflectionMinusSq β =
      (2 * β ^ 2 - 2 - β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2) := by
  rfl

/-- Quadratic factor governing the sign of $f''(x; \beta)$ in the variable $u = x^\beta$:
$(\beta + 1)(\beta + 2) u^2 - 4(\beta^2 - 1) u + (\beta - 1)(\beta - 2)$. -/
def logLogisticInflectionPoly (β u : ℝ) : ℝ :=
  (β + 1) * (β + 2) * u ^ 2 - 4 * (β ^ 2 - 1) * u + (β - 1) * (β - 2)

/-- Defining equation for `logLogisticInflectionPoly`. -/
theorem logLogisticInflectionPoly_def (β u : ℝ) :
    logLogisticInflectionPoly β u =
      (β + 1) * (β + 2) * u ^ 2 - 4 * (β ^ 2 - 1) * u + (β - 1) * (β - 2) := by
  rfl

private lemma logLogisticInflectionPlus_scale (a β : ℝ) :
    a * logLogisticInflectionPlus 1 β = logLogisticInflectionPlus a β := by
  rw [logLogisticInflectionPlus_def, logLogisticInflectionPlus_def]
  ring

/-- Exact second derivative of the unit-scale log-logistic density on $(0, \infty)$:
$f''(x) = \beta x^{\beta - 3} P_\beta(x^\beta) / (1 + x^\beta)^4$. -/
theorem deriv2_logLogisticPDFReal_one {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    deriv (deriv (logLogisticPDFReal 1 β)) x =
      β * x ^ (β - 3) * logLogisticInflectionPoly β (x ^ β) / (1 + x ^ β) ^ 4 := by
  have hev : deriv (logLogisticPDFReal 1 β) =ᶠ[𝓝 x]
      fun t : ℝ ↦ β * (t ^ (β - 2) * ((β - 1) - (β + 1) * t ^ β)) / (1 + t ^ β) ^ 3 := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact deriv_logLogisticPDFReal_one hβ ht
  have htp1 : HasDerivAt (fun t : ℝ ↦ t ^ (β - 2)) ((β - 2) * x ^ (β - 3)) x := by
    simpa only [one_mul, show β - 2 - 1 = β - 3 by ring] using
      (hasDerivAt_id' x).rpow_const (p := β - 2) (Or.inl hx.ne')
  have htp2 : HasDerivAt (fun t : ℝ ↦ (β - 1) - (β + 1) * t ^ β)
      (-(β + 1) * (β * x ^ (β - 1))) x := by
    have hpow := ((hasDerivAt_id' x).rpow_const (p := β) (Or.inl hx.ne')).const_mul (β + 1)
    simpa only [one_mul, zero_sub, neg_mul] using (hasDerivAt_const x (β - 1)).fun_sub hpow
  have hnum : HasDerivAt (fun t : ℝ ↦ β * (t ^ (β - 2) * ((β - 1) - (β + 1) * t ^ β)))
      (β * ((β - 2) * x ^ (β - 3) * ((β - 1) - (β + 1) * x ^ β) +
        x ^ (β - 2) * (-(β + 1) * (β * x ^ (β - 1))))) x :=
    (htp1.mul htp2).const_mul β
  have hden_base : HasDerivAt (fun t : ℝ ↦ 1 + t ^ β) (β * x ^ (β - 1)) x := by
    simpa only [zero_add, one_mul] using
      (hasDerivAt_const x (1 : ℝ)).fun_add
        ((hasDerivAt_id' x).rpow_const (p := β) (Or.inl hx.ne'))
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ β) ^ 3)
      (3 * (1 + x ^ β) ^ 2 * (β * x ^ (β - 1))) x :=
    hden_base.pow 3
  have hne : 1 + x ^ β ≠ 0 := by positivity
  have hd := ((hnum.div hden (pow_ne_zero 3 hne)).congr_of_eventuallyEq hev).deriv
  have hx21 : x ^ (β - 2) * x ^ (β - 1) = x ^ (β - 3) * x ^ β := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]; congr 1; ring
  have hnum_eq :
      β * ((β - 2) * x ^ (β - 3) * ((β - 1) - (β + 1) * x ^ β) +
        x ^ (β - 2) * (-(β + 1) * (β * x ^ (β - 1)))) * (1 + x ^ β) ^ 3 -
      β * (x ^ (β - 2) * ((β - 1) - (β + 1) * x ^ β)) *
        (3 * (1 + x ^ β) ^ 2 * (β * x ^ (β - 1))) =
      β * x ^ (β - 3) * logLogisticInflectionPoly β (x ^ β) * (1 + x ^ β) ^ 2 := by
    rw [logLogisticInflectionPoly_def]
    have h1 : x ^ (β - 2) * (-(β + 1) * (β * x ^ (β - 1))) =
        -(β + 1) * β * (x ^ (β - 3) * x ^ β) := by rw [← hx21]; ring
    have h2 : β * (x ^ (β - 2) * ((β - 1) - (β + 1) * x ^ β)) *
          (3 * (1 + x ^ β) ^ 2 * (β * x ^ (β - 1))) =
        3 * β ^ 2 * ((β - 1) - (β + 1) * x ^ β) * (1 + x ^ β) ^ 2 *
          (x ^ (β - 3) * x ^ β) := by rw [← hx21]; ring
    rw [h1, h2]
    ring
  rw [hd, hnum_eq]
  field_simp [hne]

private lemma deriv2_logLogisticPDFReal_scale {a β x : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hx : 0 < x) :
    deriv (deriv (logLogisticPDFReal a β)) x =
      a⁻¹ ^ 3 * deriv (deriv (logLogisticPDFReal 1 β)) (a⁻¹ * x) := by
  have hev1 : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (logLogisticPDFReal a β)
        (a⁻¹ * a⁻¹ * deriv (logLogisticPDFReal 1 β) (a⁻¹ * y)) y := by
    intro y hy
    have hlin : HasDerivAt (fun t : ℝ ↦ a⁻¹ * t) a⁻¹ y := by
      simpa only [zero_mul, zero_add, mul_one] using
        (hasDerivAt_const y a⁻¹).fun_mul (hasDerivAt_id' y)
    have hdiff1 : DifferentiableOn ℝ (logLogisticPDFReal 1 β) (Ioi 0) :=
      (contDiffOn_logLogisticPDFReal zero_lt_one hβ).differentiableOn (by norm_num)
    have hd1 : HasDerivAt (logLogisticPDFReal 1 β)
        (deriv (logLogisticPDFReal 1 β) (a⁻¹ * y)) (a⁻¹ * y) :=
      (hdiff1 (a⁻¹ * y) (mul_pos (inv_pos.mpr ha) hy)).differentiableAt
        (Ioi_mem_nhds (mul_pos (inv_pos.mpr ha) hy)) |>.hasDerivAt
    refine (((hd1.comp y hlin).const_mul a⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ logLogisticPDFReal_scale (β := β) ha t)).congr_deriv
      (by ring)
  have hev2 : deriv (logLogisticPDFReal a β) =ᶠ[𝓝 x]
      fun t : ℝ ↦ a⁻¹ * a⁻¹ * deriv (logLogisticPDFReal 1 β) (a⁻¹ * t) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (hev1 ht).deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ a⁻¹ * t) a⁻¹ x := by
    simpa only [zero_mul, zero_add, mul_one] using
      (hasDerivAt_const x a⁻¹).fun_mul (hasDerivAt_id' x)
  have hd_one : HasDerivAt (deriv (logLogisticPDFReal 1 β))
      (deriv (deriv (logLogisticPDFReal 1 β)) (a⁻¹ * x)) (a⁻¹ * x) := by
    have hc1 : ContDiffOn ℝ 1 (deriv (logLogisticPDFReal 1 β)) (Ioi 0) :=
      (contDiffOn_logLogisticPDFReal zero_lt_one hβ).deriv_of_isOpen isOpen_Ioi (by norm_num)
    exact (hc1.differentiableOn one_ne_zero (a⁻¹ * x)
      (mul_pos (inv_pos.mpr ha) hx)).differentiableAt
      (Ioi_mem_nhds (mul_pos (inv_pos.mpr ha) hx)) |>.hasDerivAt
  have hcomp := ((hd_one.comp x hlin).const_mul (a⁻¹ * a⁻¹)).congr_of_eventuallyEq hev2
  rw [hcomp.deriv]
  ring

/-- Exact sign equivalence between the second derivative of `logLogisticPDFReal 1 β` on
$(0, \infty)$ and the quadratic `logLogisticInflectionPoly β (x ^ β)`. -/
theorem deriv2_logLogisticPDFReal_one_sign_iff {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) :
    (0 < deriv (deriv (logLogisticPDFReal 1 β)) x ↔
        0 < logLogisticInflectionPoly β (x ^ β)) ∧
      (deriv (deriv (logLogisticPDFReal 1 β)) x < 0 ↔
        logLogisticInflectionPoly β (x ^ β) < 0) ∧
      (deriv (deriv (logLogisticPDFReal 1 β)) x = 0 ↔
        logLogisticInflectionPoly β (x ^ β) = 0) := by
  have hc : 0 < β * x ^ (β - 3) / (1 + x ^ β) ^ 4 := by
    have : 0 < x ^ (β - 3) := Real.rpow_pos_of_pos hx _
    positivity
  rw [deriv2_logLogisticPDFReal_one hβ hx, mul_div_right_comm]
  exact ⟨mul_pos_iff_of_pos_left hc,
    by rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hc, neg_pos],
    ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc.ne', fun h ↦ by rw [h, mul_zero]⟩⟩

/-- Factorization of `logLogisticInflectionPoly` over its two real roots when $\beta > 1$. -/
theorem logLogisticInflectionPoly_eq_factor {β u : ℝ} (hβ : 1 < β) :
    logLogisticInflectionPoly β u =
      (β ^ 2 + 3 * β + 2) *
        (u - (2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2)) *
        (u - logLogisticInflectionMinusSq β) := by
  have hden : β ^ 2 + 3 * β + 2 ≠ 0 := by nlinarith
  set s : ℝ := Real.sqrt (3 * β ^ 2 - 3)
  have hs_sq : s ^ 2 = 3 * β ^ 2 - 3 := Real.sq_sqrt (by nlinarith)
  rw [logLogisticInflectionPoly_def, logLogisticInflectionMinusSq_def]
  change (β + 1) * (β + 2) * u ^ 2 - 4 * (β ^ 2 - 1) * u + (β - 1) * (β - 2) =
    (β ^ 2 + 3 * β + 2) * (u - (2 * β ^ 2 - 2 + β * s) / (β ^ 2 + 3 * β + 2)) *
      (u - (2 * β ^ 2 - 2 - β * s) / (β ^ 2 + 3 * β + 2))
  field_simp [hden]
  linear_combination β ^ 2 * hs_sq

private lemma logLogisticInflectionPlus_rpow {β : ℝ} (hβ : 1 < β) :
    (logLogisticInflectionPlus 1 β) ^ β =
      (2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2) := by
  have : 0 ≤ Real.sqrt (3 * β ^ 2 - 3) := Real.sqrt_nonneg _
  have hbase : 0 < (2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2) :=
    div_pos (by nlinarith) (by nlinarith)
  rw [logLogisticInflectionPlus_def, one_mul, ← Real.rpow_mul hbase.le,
    one_div_mul_cancel (by linarith : β ≠ 0), Real.rpow_one]

/-- For $\beta > 1$, `logLogisticInflectionMinusSq β` is nonpositive iff $\beta \le 2$. -/
theorem logLogisticInflectionMinusSq_nonpos_iff {β : ℝ} (hβ : 1 < β) :
    logLogisticInflectionMinusSq β ≤ 0 ↔ β ≤ 2 := by
  have hden : 0 < β ^ 2 + 3 * β + 2 := by nlinarith
  have hs_nn : 0 ≤ Real.sqrt (3 * β ^ 2 - 3) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (3 * β ^ 2 - 3) ^ 2 = 3 * β ^ 2 - 3 := Real.sq_sqrt (by nlinarith)
  have hsum : 0 < 2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3) := by nlinarith
  have hid : (2 * β ^ 2 - 2 - β * Real.sqrt (3 * β ^ 2 - 3)) *
      (2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3)) = (β ^ 2 - 1) * (β + 2) * (β - 2) := by
    linear_combination -(β ^ 2 * hs_sq)
  rw [logLogisticInflectionMinusSq_def, div_nonpos_iff]
  have hiff : 2 * β ^ 2 - 2 - β * Real.sqrt (3 * β ^ 2 - 3) ≤ 0 ↔ β ≤ 2 := ⟨fun h ↦ by
      have hmul : (β ^ 2 - 1) * (β + 2) * (β - 2) ≤ 0 :=
        hid ▸ mul_nonpos_of_nonpos_of_nonneg h hsum.le
      nlinarith [show 0 < (β ^ 2 - 1) * (β + 2) by nlinarith],
    fun h ↦ nonpos_of_mul_nonpos_left
      (hid ▸ mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.mpr h)) hsum⟩
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨hiff.mpr h, hden.le⟩⟩
  rcases h with ⟨_, h0⟩ | ⟨h0, _⟩
  · linarith
  · exact hiff.mp h0

/-- For $\beta > 1$, `logLogisticInflectionMinusSq β` is strictly positive iff $\beta > 2$. -/
theorem logLogisticInflectionMinusSq_pos_iff {β : ℝ} (hβ : 1 < β) :
    0 < logLogisticInflectionMinusSq β ↔ 2 < β := by
  rw [← not_le, logLogisticInflectionMinusSq_nonpos_iff hβ, not_le]

/-- For $a > 0$ and $\beta > 1$, `logLogisticInflectionPlus a β` is strictly positive. -/
theorem logLogisticInflectionPlus_pos {a β : ℝ} (ha : 0 < a) (hβ : 1 < β) :
    0 < logLogisticInflectionPlus a β := by
  have : 0 ≤ Real.sqrt (3 * β ^ 2 - 3) := Real.sqrt_nonneg _
  rw [logLogisticInflectionPlus_def]
  exact mul_pos ha (Real.rpow_pos_of_pos (div_pos (by nlinarith) (by nlinarith)) _)

/-- For $a > 0$ and $\beta > 1$, $\nu_0 < \theta^+$ holds. -/
theorem logLogisticMode_lt_logLogisticInflectionPlus {a β : ℝ} (ha : 0 < a) (hβ : 1 < β) :
    logLogisticMode a β < logLogisticInflectionPlus a β := by
  rw [← logLogisticMode_scale a β, ← logLogisticInflectionPlus_scale a β,
    mul_lt_mul_iff_right₀ ha, logLogisticMode_of_one_lt hβ, one_mul,
    logLogisticInflectionPlus_def, one_mul]
  refine Real.rpow_lt_rpow (div_pos (by linarith) (by linarith)).le ?_
    (one_div_pos.mpr (by linarith))
  rw [div_lt_div_iff₀ (by linarith : 0 < β + 1) (by nlinarith : 0 < β ^ 2 + 3 * β + 2)]
  have : 0 ≤ Real.sqrt (3 * β ^ 2 - 3) := Real.sqrt_nonneg _
  nlinarith

/-- For $a > 0$ and $\beta \ge 1$, $\nu_0 < \theta^+$ if and only if $\beta > 1$. -/
theorem logLogisticMode_lt_logLogisticInflectionPlus_iff {a β : ℝ} (ha : 0 < a) (hβ : 1 ≤ β) :
    logLogisticMode a β < logLogisticInflectionPlus a β ↔ 1 < β := by
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · simp [logLogisticInflectionPlus_def]
  · exact iff_of_true (logLogisticMode_lt_logLogisticInflectionPlus ha hgt) hgt

/-- For $\beta \ge 1$, $\theta^+(1, \beta) < 1$ if and only if $\beta < 2$. -/
theorem logLogisticInflectionPlus_one_lt_one_iff {β : ℝ} (hβ : 1 ≤ β) :
    logLogisticInflectionPlus 1 β < 1 ↔ β < 2 := by
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · norm_num [logLogisticInflectionPlus_def]
  · have hβ0 : 0 < β := by linarith
    have hpos : 0 < logLogisticInflectionPlus 1 β := logLogisticInflectionPlus_pos zero_lt_one hgt
    have hiff : logLogisticInflectionPlus 1 β < 1 ↔
        (2 * β ^ 2 - 2 + β * Real.sqrt (3 * β ^ 2 - 3)) / (β ^ 2 + 3 * β + 2) < 1 := by
      rw [← logLogisticInflectionPlus_rpow hgt]
      refine ⟨fun h ↦ by simpa only [Real.one_rpow] using Real.rpow_lt_rpow hpos.le h hβ0,
        fun h ↦ (Real.rpow_lt_rpow_iff hpos.le zero_le_one hβ0).mp
          (by simpa only [Real.one_rpow] using h)⟩
    rw [hiff, div_lt_one (by nlinarith)]
    have hs_nn : 0 ≤ Real.sqrt (3 * β ^ 2 - 3) := Real.sqrt_nonneg _
    have hs_sq : Real.sqrt (3 * β ^ 2 - 3) ^ 2 = 3 * β ^ 2 - 3 := Real.sq_sqrt (by nlinarith)
    have hprod_nn : 0 ≤ β * Real.sqrt (3 * β ^ 2 - 3) := mul_nonneg hβ0.le hs_nn
    have hid : (4 + 3 * β - β ^ 2) ^ 2 - (β * Real.sqrt (3 * β ^ 2 - 3)) ^ 2 =
        2 * (2 + β) * (2 - β) * (β ^ 2 + 3 * β + 2) := by linear_combination -(β ^ 2 * hs_sq)
    refine ⟨fun h ↦ ?_, fun hβ2 ↦ ?_⟩
    · have hpos_rhs : 0 < 4 + 3 * β - β ^ 2 := by nlinarith
      have hsq : (β * Real.sqrt (3 * β ^ 2 - 3)) ^ 2 < (4 + 3 * β - β ^ 2) ^ 2 := by nlinarith
      have hprod : 0 < 2 * (2 + β) * (2 - β) * (β ^ 2 + 3 * β + 2) := by rw [← hid]; linarith
      nlinarith [show 0 < 2 * (2 + β) * (β ^ 2 + 3 * β + 2) by nlinarith]
    · have hpos_rhs : 0 < 4 + 3 * β - β ^ 2 := by nlinarith
      have hprod : 0 < (4 + 3 * β - β ^ 2) ^ 2 - (β * Real.sqrt (3 * β ^ 2 - 3)) ^ 2 := by
        rw [hid]
        exact mul_pos (mul_pos (mul_pos two_pos (by linarith)) (sub_pos.mpr hβ2)) (by nlinarith)
      nlinarith

/-- For $a > 0$ and $\beta \ge 1$, $\theta^+(a, \beta) < a$ if and only if $\beta < 2$. -/
theorem logLogisticInflectionPlus_lt_scale_iff {a β : ℝ} (ha : 0 < a) (hβ : 1 ≤ β) :
    logLogisticInflectionPlus a β < a ↔ β < 2 := by
  rw [← logLogisticInflectionPlus_scale a β]
  simpa only [mul_one] using (mul_lt_mul_iff_right₀ ha (c := (1 : ℝ))).trans
    (logLogisticInflectionPlus_one_lt_one_iff hβ)

private lemma deriv2_logLogisticPDFReal_one_sign {β x : ℝ} (hβ1 : 1 < β) (hβ2 : β ≤ 2)
    (hx : 0 < x) :
    (x < logLogisticInflectionPlus 1 β → deriv (deriv (logLogisticPDFReal 1 β)) x < 0) ∧
      (x = logLogisticInflectionPlus 1 β → deriv (deriv (logLogisticPDFReal 1 β)) x = 0) ∧
      (logLogisticInflectionPlus 1 β < x → 0 < deriv (deriv (logLogisticPDFReal 1 β)) x) := by
  have hβ0 : 0 < β := by linarith
  have hθ_pos : 0 < logLogisticInflectionPlus 1 β :=
    logLogisticInflectionPlus_pos zero_lt_one hβ1
  have hu_le : logLogisticInflectionMinusSq β ≤ 0 :=
    (logLogisticInflectionMinusSq_nonpos_iff hβ1).mpr hβ2
  have hx_pow : 0 < x ^ β := Real.rpow_pos_of_pos hx β
  have hu_sub : 0 < x ^ β - logLogisticInflectionMinusSq β := by linarith
  have hA : 0 < β ^ 2 + 3 * β + 2 := by nlinarith
  have hpoly : logLogisticInflectionPoly β (x ^ β) =
      (β ^ 2 + 3 * β + 2) * (x ^ β - (logLogisticInflectionPlus 1 β) ^ β) *
        (x ^ β - logLogisticInflectionMinusSq β) := by
    rw [logLogisticInflectionPlus_rpow hβ1]
    exact logLogisticInflectionPoly_eq_factor hβ1
  obtain ⟨hs_pos, hs_neg, hs_zero⟩ := deriv2_logLogisticPDFReal_one_sign_iff hβ0 hx
  refine ⟨fun hlt ↦ hs_neg.mpr ?_, fun heq ↦ hs_zero.mpr ?_, fun hgt ↦ hs_pos.mpr ?_⟩
  · rw [hpoly]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hA (sub_neg.mpr (Real.rpow_lt_rpow hx.le hlt hβ0))) hu_sub
  · rw [hpoly, heq, sub_self, mul_zero, zero_mul]
  · rw [hpoly]
    exact mul_pos (mul_pos hA (sub_pos.mpr (Real.rpow_lt_rpow hθ_pos.le hgt hβ0))) hu_sub

/-- For $a > 0$ and $1 < \beta \le 2$, `logLogisticPDFReal a β` has the unique positive
sign-changing inflection point `logLogisticInflectionPlus a β`. -/
theorem hasExactInflectionPoints_logLogisticPDFReal {a β : ℝ} (ha : 0 < a) (hβ1 : 1 < β)
    (hβ2 : β ≤ 2) :
    HasExactInflectionPoints (logLogisticPDFReal a β) {logLogisticInflectionPlus a β} := by
  have hβ0 : 0 < β := by linarith
  have hθ_pos : 0 < logLogisticInflectionPlus a β := logLogisticInflectionPlus_pos ha hβ1
  have hscale_sign : ∀ x > 0,
      (x < logLogisticInflectionPlus a β → deriv (deriv (logLogisticPDFReal a β)) x < 0) ∧
      (x = logLogisticInflectionPlus a β → deriv (deriv (logLogisticPDFReal a β)) x = 0) ∧
      (logLogisticInflectionPlus a β < x → 0 < deriv (deriv (logLogisticPDFReal a β)) x) := by
    intro x hx
    have hsign := deriv2_logLogisticPDFReal_one_sign hβ1 hβ2 (mul_pos (inv_pos.mpr ha) hx)
    have heq_θ : a⁻¹ * logLogisticInflectionPlus a β = logLogisticInflectionPlus 1 β := by
      rw [← logLogisticInflectionPlus_scale a β, inv_mul_cancel_left₀ ha.ne']
    rw [deriv2_logLogisticPDFReal_scale ha hβ0 hx]
    have ha3 : 0 < a⁻¹ ^ 3 := pow_pos (inv_pos.mpr ha) 3
    refine ⟨fun hlt ↦ mul_neg_of_pos_of_neg ha3
        (hsign.1 (heq_θ ▸ mul_lt_mul_of_pos_left hlt (inv_pos.mpr ha))),
      fun heq ↦ mul_eq_zero_of_right _ (hsign.2.1 (by rw [heq, heq_θ])),
      fun hgt ↦ mul_pos ha3 (hsign.2.2 (heq_θ ▸ mul_lt_mul_of_pos_left hgt (inv_pos.mpr ha)))⟩
  rw [hasExactInflectionPoints_iff]
  refine ⟨fun x hx ↦ ?_, fun θ hθ ↦ ?_⟩
  · rw [Set.mem_sdiff, mem_Ioi, mem_singleton_iff] at hx
    rcases lt_or_gt_of_ne hx.2 with hlt | hgt
    · exact ((hscale_sign x hx.1).1 hlt).ne
    · exact ((hscale_sign x hx.1).2.2 hgt).ne'
  · rw [mem_singleton_iff] at hθ
    subst hθ
    refine ⟨hθ_pos, (hscale_sign _ hθ_pos).2.1 rfl, fun δ hδ ↦ ⟨?_, ?_⟩⟩
    · refine ⟨logLogisticInflectionPlus a β + δ / 2, ⟨⟨by linarith, by linarith⟩, ?_⟩,
        (hscale_sign _ (by linarith)).2.2 (by linarith)⟩
      rw [mem_Ioi]; linarith
    · set m : ℝ := min (logLogisticInflectionPlus a β / 2) (δ / 2)
      have hm_pos : 0 < m := lt_min (half_pos hθ_pos) (half_pos hδ)
      have hx₂_pos : 0 < logLogisticInflectionPlus a β - m := by
        dsimp [m]; linarith [min_le_left (logLogisticInflectionPlus a β / 2) (δ / 2)]
      have hx₂_gt : logLogisticInflectionPlus a β - δ < logLogisticInflectionPlus a β - m := by
        dsimp [m]; linarith [min_le_right (logLogisticInflectionPlus a β / 2) (δ / 2)]
      exact ⟨_, ⟨⟨hx₂_gt, by linarith⟩, hx₂_pos⟩, (hscale_sign _ hx₂_pos).1 (by linarith)⟩

/-! ### 4. Main theorem: Example 2.20 (True positive skewness of log-logistic laws) -/

/-- Unit-scale log-logistic skewness: for $0 < \beta < 2$, $\mathrm{LogLogistic}(1, \beta)$ is
truly positively skewed with mode `logLogisticMode 1 β`. -/
theorem isTrulyPositivelySkewed_logLogisticMeasure_one {β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) :
    IsTrulyPositivelySkewed (logLogisticMeasure 1 β) (logLogisticMode 1 β) := by
  have : IsProbabilityMeasure (logLogisticMeasure 1 β) :=
    isProbabilityMeasure_logLogisticMeasure zero_lt_one hβ0
  have hμ := logLogisticMeasure_withDensity 1 β
  have hfm : AEMeasurable (logLogisticPDFReal 1 β) volume :=
    (measurable_logLogisticPDFReal 1 β).aemeasurable
  have hf_out : ∀ x ≤ (0 : ℝ), logLogisticPDFReal 1 β x = 0 :=
    fun x hx ↦ logLogisticPDFReal_of_nonpos hx 1 β
  have hf_pos : ∀ x > (0 : ℝ), 0 < logLogisticPDFReal 1 β x :=
    fun x hx ↦ logLogisticPDFReal_pos zero_lt_one hβ0 hx
  have hdom : (interior (pMeanDomain (logLogisticMeasure 1 β))).Nonempty :=
    nonempty_interior_pMeanDomain_logLogisticMeasure zero_lt_one hβ0
  rcases le_or_gt β 1 with hβ1 | hβ1
  · rw [logLogisticMode_of_le_one hβ1]
    exact isTrulyPositivelySkewed_of_strictAntiOn_Ioi hμ hfm hf_out hf_pos
      (strictAntiOn_logLogisticPDFReal_Ioi zero_lt_one hβ0 hβ1) hdom
  · have hθ_gt : logLogisticMode 1 β < logLogisticInflectionPlus 1 β :=
      logLogisticMode_lt_logLogisticInflectionPlus zero_lt_one hβ1
    have hθ_lt1 : logLogisticInflectionPlus 1 β < 1 :=
      (logLogisticInflectionPlus_one_lt_one_iff hβ1.le).mpr hβ2
    have hmed : (logLogisticMode 1 β + logLogisticInflectionPlus 1 β) / 2 <
        pMean (logLogisticMeasure 1 β) 1 := by
      rw [pMean_one_logLogisticMeasure zero_lt_one hβ0]
      linarith
    exact isTrulyPositivelySkewed_of_one_inflectionPoint hμ hf_out hf_pos
      (contDiffOn_logLogisticPDFReal zero_lt_one hβ0)
      (unimodal_logLogisticPDFReal zero_lt_one hβ1)
      ⟨logLogisticMode_pos zero_lt_one hβ1, hθ_gt⟩
      (hasExactInflectionPoints_logLogisticPDFReal zero_lt_one hβ1 hβ2.le)
      hdom hmed

/-- Log-logistic skewness: for all $a > 0$ and $0 < \beta < 2$, $\mathrm{LogLogistic}(a, \beta)$ is
truly positively skewed with mode `logLogisticMode a β`. -/
theorem isTrulyPositivelySkewed_logLogisticMeasure {a β : ℝ} (ha : 0 < a) (hβ0 : 0 < β)
    (hβ2 : β < 2) :
    IsTrulyPositivelySkewed (logLogisticMeasure a β) (logLogisticMode a β) := by
  have : IsProbabilityMeasure (logLogisticMeasure 1 β) :=
    isProbabilityMeasure_logLogisticMeasure zero_lt_one hβ0
  have h1 := isTrulyPositivelySkewed_logLogisticMeasure_one hβ0 hβ2
  have h2 := h1.map_affine (s := 0) ha
  rwa [map_scale_logLogisticMeasure_one ha, add_zero, logLogisticMode_scale] at h2

end Papers.arxiv_2209_11139

end
