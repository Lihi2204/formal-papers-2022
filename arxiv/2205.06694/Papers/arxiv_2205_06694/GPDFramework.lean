module

/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments
import TauCeti.Probability.Distributions.GeneralizedPareto.Quantile
import TauCeti.Probability.Distributions.GeneralizedPareto.Relations
import TauCeti.Probability.Distributions.GeneralizedPareto.Threshold
import TauCeti.Probability.Distributions.Laplace.Quantile
import TauCeti.Probability.Distributions.TruncatedNormal.Moments
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Generalized Pareto Framework and Rank-$\hat{R}$ False-Negative Families

This module formalizes the three-parameter shifted generalized Pareto distribution (GPD)
framework used to construct families of distinct distributions with identical means and identical
means conditional on exceeding the median, together with the concrete rank-$\hat{R}$
false-negative examples from the paper.

## Main declarations

* `Papers.arxiv_2205_06694.gpdMeasure`: shifted three-parameter generalized Pareto probability
  measure $\mathrm{GPD}(\mu, \sigma, \xi)$, with
  `Papers.arxiv_2205_06694.isProbabilityMeasure_gpdMeasure`,
  `Papers.arxiv_2205_06694.cdf_gpdMeasure_eq`,
  `Papers.arxiv_2205_06694.integral_id_gpdMeasure`,
  `Papers.arxiv_2205_06694.quantile_gpdMeasure`,
  `Papers.arxiv_2205_06694.median_gpdMeasure`, and
  `Papers.arxiv_2205_06694.cond_Ioi_gpdMeasure`.
* `Papers.arxiv_2205_06694.gpdExcessFactor`, `Papers.arxiv_2205_06694.gpdExcessFactor_pos`,
  `Papers.arxiv_2205_06694.strictMonoOn_gpdExcessFactor`, and
  `Papers.arxiv_2205_06694.integral_id_cond_Ioi_median_gpdMeasure`: excess factor
  $\frac{2^\xi - 1}{\xi(1 - \xi)}$ (extended continuously to $\log 2$ at $\xi = 0$) and the
  mean-over-median formula for $\mathrm{GPD}(\mu, \sigma, \xi)$.
* `Papers.arxiv_2205_06694.gpd_equal_mean_and_mean_over_median_iff`,
  `Papers.arxiv_2205_06694.gpd_counterexample_parametrization`, and
  `Papers.arxiv_2205_06694.gpd_counterexample_ne_of_shape_ne`: the general GPD counterexample
  system and explicit parametrization producing distinct GPD laws with matching mean and mean over
  the median.
* `Papers.arxiv_2205_06694.gpdMeasure_zero_one_zero`,
  `Papers.arxiv_2205_06694.gpdMeasure_example3_uniform`, and
  `Papers.arxiv_2205_06694.expMeasure_one_and_uniform_example3_eq_mean_and_excess`: realization
  of $\mathrm{Exp}(1)$ and $\mathcal{U}(1 - 2\log 2, 1 + 2\log 2)$ as a GPD counterexample pair
  sharing mean $1$ and mean over the median $1 + \log 2$.
* `Papers.arxiv_2205_06694.false_negative_triple_uniform_gaussian_laplace` (with individual
  results for $\mathcal{U}(\mu - 2\sigma, \mu + 2\sigma)$,
  $\mathcal{N}(\mu, \frac{\pi}{2}\sigma^2)$, and $\mathcal{L}(\mu, \sigma)$): three pairwise
  distinct classical probability measures sharing mean $\mu$, median $\mu$, mean over the median
  $\mu + \sigma$, and centered excess $\sigma$.

## Source correspondence

Anchored to `arXiv:2205.06694`:

* `content/intro.tex` (lines 80--88): uniform, normal, and Laplace triple sharing
  mean $\mu$ and excess mean over the median $\sigma$.
* `content/local_rhat.tex` (lines 297--304): $\mathrm{Exp}(1)$ vs.
  $\mathcal{U}(1 - 2\log 2, 1 + 2\log 2)$ false-negative example.
* `content/appendix.tex` (lines 7--97):
  uniform--Laplace pair, three-parameter GPD distribution, threshold stability, mean over the
  median, general counterexample system `\label{eq:system}`, and $\mathrm{Exp}(1)$ vs. uniform
  parameter derivation.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06694

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal

/-! ### 1. Shifted Generalized Pareto Distribution -/

/-- The three-parameter shifted generalized Pareto measure `GPD(μ, σ, ξ)`, defined as the
pushforward of `generalizedParetoMeasure σ ξ` along the location shift `x ↦ μ + x`.
For `σ ≤ 0` this is the zero measure. -/
def gpdMeasure (μ σ ξ : ℝ) : Measure ℝ :=
  (generalizedParetoMeasure σ ξ).map (fun x ↦ μ + x)

/-- Unfolding lemma for `gpdMeasure`. -/
theorem gpdMeasure_def (μ σ ξ : ℝ) :
    gpdMeasure μ σ ξ = (generalizedParetoMeasure σ ξ).map (fun x ↦ μ + x) :=
  (rfl)

/-- For nonpositive scale `σ ≤ 0`, `gpdMeasure μ σ ξ` is the zero measure. -/
@[simp, grind =]
theorem gpdMeasure_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) (μ ξ : ℝ) :
    gpdMeasure μ σ ξ = 0 := by
  rw [gpdMeasure_def, generalizedParetoMeasure_of_nonpos hσ, Measure.map_zero]

/-- At location `0`, `gpdMeasure 0 σ ξ` coincides with `generalizedParetoMeasure σ ξ`. -/
@[simp, grind =]
theorem gpdMeasure_zero_loc (σ ξ : ℝ) :
    gpdMeasure 0 σ ξ = generalizedParetoMeasure σ ξ := by
  rw [gpdMeasure_def]
  simp only [zero_add]
  exact Measure.map_id

/-- Translating a shifted generalized Pareto measure shifts its location parameter. -/
@[simp, grind =]
theorem gpdMeasure_map_add_const (μ c σ ξ : ℝ) :
    (gpdMeasure μ σ ξ).map (fun x ↦ c + x) = gpdMeasure (c + μ) σ ξ := by
  rw [gpdMeasure_def, gpdMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

/-- At shape `0`, `gpdMeasure μ σ 0` is the exponential law of rate `σ⁻¹` shifted by `μ`. -/
theorem gpdMeasure_zero_shape (μ σ : ℝ) :
    gpdMeasure μ σ 0 = (expMeasure σ⁻¹).map (fun x ↦ μ + x) := by
  rw [gpdMeasure_def, generalizedParetoMeasure_zero]

/-- At shape `-1`, `gpdMeasure μ σ (-1)` is the uniform law on `Set.Ioc μ (μ + σ)` (and the zero
measure when `σ ≤ 0`). -/
theorem gpdMeasure_neg_one (μ σ : ℝ) :
    gpdMeasure μ σ (-1) = uniformMeasure μ (μ + σ) := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [gpdMeasure_of_nonpos hσ, uniformMeasure_eq_zero_of_le (by linarith)]
  · rw [gpdMeasure_def, generalizedParetoMeasure_neg_one,
      ← map_uniformMeasure_affine hσ,
      ← map_uniformMeasure_affine (a := μ) (b := μ + σ) (by linarith),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ring

/-- For positive scale `0 < σ`, `gpdMeasure μ σ ξ` is a probability measure. -/
theorem isProbabilityMeasure_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    IsProbabilityMeasure (gpdMeasure μ σ ξ) := by
  let _ : IsProbabilityMeasure (generalizedParetoMeasure σ ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hσ ξ
  rw [gpdMeasure_def]
  infer_instance

/-- Every singleton has zero measure under `gpdMeasure μ σ ξ`. -/
scoped instance nullSingletonClass_gpdMeasure (μ σ ξ : ℝ) :
    NullSingletonClass (gpdMeasure μ σ ξ) := by
  rw [gpdMeasure_def]
  exact Measure.nullSingletonClass_map_of_injective (by fun_prop) (add_right_injective μ)

/-- The cumulative distribution function of `gpdMeasure μ σ ξ` is continuous for `0 < σ`. -/
theorem continuous_cdf_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    Continuous (cdf (gpdMeasure μ σ ξ)) := by
  let _ : IsProbabilityMeasure (gpdMeasure μ σ ξ) := isProbabilityMeasure_gpdMeasure hσ μ ξ
  exact Measure.continuous_cdf_of_noAtoms _

/-- Closed-form cumulative distribution function of the shifted generalized Pareto law
`gpdMeasure μ σ ξ` for positive scale `0 < σ`. -/
theorem cdf_gpdMeasure_eq {σ : ℝ} (hσ : 0 < σ) (μ ξ x : ℝ) :
    cdf (gpdMeasure μ σ ξ) x =
      if x ≤ μ then 0
      else if ξ = 0 then 1 - Real.exp (-(x - μ) / σ)
      else if 0 < 1 + ξ * ((x - μ) / σ) then
        1 - (1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ)
      else 1 := by
  let _ : IsProbabilityMeasure (generalizedParetoMeasure σ ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hσ ξ
  have hmap : (fun y : ℝ ↦ μ + y) = fun y ↦ μ + 1 * y := by
    funext y
    ring
  rw [gpdMeasure_def, hmap, cdf_map_affine_of_pos (a := μ) (b := 1) one_pos, div_one,
    cdf_generalizedParetoMeasure_eq hσ ξ (x - μ)]
  have hle : x - μ ≤ 0 ↔ x ≤ μ := sub_nonpos
  have hdiv : 1 + ξ * (x - μ) / σ = 1 + ξ * ((x - μ) / σ) := by ring
  simp only [hle, hdiv]

/-- Below and up to its location parameter `μ`, the shifted GPD cdf vanishes. -/
theorem cdf_gpdMeasure_of_le {σ : ℝ} (hσ : 0 < σ) {μ x : ℝ} (hx : x ≤ μ) (ξ : ℝ) :
    cdf (gpdMeasure μ σ ξ) x = 0 := by
  rw [cdf_gpdMeasure_eq hσ, ite_eq_left hx]

/-- For negative shape `ξ < 0` and `μ - σ / ξ ≤ x`, the shifted GPD cdf equals `1`. -/
theorem cdf_gpdMeasure_eq_one_of_neg {σ : ℝ} (hσ : 0 < σ) {ξ : ℝ} (hξ : ξ < 0)
    {μ x : ℝ} (hx : μ - σ / ξ ≤ x) :
    cdf (gpdMeasure μ σ ξ) x = 1 := by
  have hnot : ¬ 0 < 1 + ξ * ((x - μ) / σ) := by
    rw [not_lt]
    have hsub : -σ / ξ ≤ x - μ := by
      rw [neg_div]
      linarith
    have h1 : (x - μ) * ξ ≤ -σ := (div_le_iff_of_neg hξ).1 hsub
    have h2 : ξ * ((x - μ) / σ) ≤ -1 := by
      rw [← mul_div_assoc, div_le_iff₀ hσ]
      linarith
    linarith
  have hgt : ¬ x ≤ μ := by
    have hpos : 0 < -(σ / ξ) := by
      rw [← neg_div]
      exact div_pos_of_neg_of_neg (neg_neg_of_pos hσ) hξ
    linarith
  rw [cdf_gpdMeasure_eq hσ, ite_eq_right hgt, ite_eq_right hξ.ne, ite_eq_right hnot]

/-- Strictly above its location parameter `μ`, the shifted GPD cdf is strictly positive. -/
theorem cdf_gpdMeasure_pos_of_lt {σ : ℝ} (hσ : 0 < σ) {μ x : ℝ} (hx : μ < x) (ξ : ℝ) :
    0 < cdf (gpdMeasure μ σ ξ) x := by
  rw [cdf_gpdMeasure_eq hσ, ite_eq_right (not_le.mpr hx)]
  split_ifs with hξ hw
  · have harg : -(x - μ) / σ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hx)) hσ
    linarith [Real.exp_lt_one_iff.mpr harg]
  · have hrpow : (1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ) < 1 := by
      rcases lt_or_gt_of_ne hξ with hξ_neg | hξ_pos
      · have hw_lt : 1 + ξ * ((x - μ) / σ) < 1 := by
          nlinarith [div_pos (sub_pos.mpr hx) hσ]
        exact Real.rpow_lt_one hw.le hw_lt (div_pos_of_neg_of_neg (by norm_num) hξ_neg)
      · have hw_gt : 1 < 1 + ξ * ((x - μ) / σ) := by
          nlinarith [div_pos (sub_pos.mpr hx) hσ]
        exact Real.rpow_lt_one_of_one_lt_of_neg hw_gt
          (div_neg_of_neg_of_pos (by norm_num) hξ_pos)
    linarith
  · exact zero_lt_one

/-- Two positive-scale shifted GPD measures with distinct locations are distinct. -/
theorem gpdMeasure_ne_of_loc_ne {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≠ μ₂) (ξ₁ ξ₂ : ℝ) :
    gpdMeasure μ₁ σ₁ ξ₁ ≠ gpdMeasure μ₂ σ₂ ξ₂ := by
  intro heq
  rcases lt_or_gt_of_ne hμ with hlt | hlt
  · have hpos := cdf_gpdMeasure_pos_of_lt hσ₁ hlt ξ₁
    rw [heq, cdf_gpdMeasure_of_le hσ₂ le_rfl ξ₂] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := cdf_gpdMeasure_pos_of_lt hσ₂ hlt ξ₂
    rw [← heq, cdf_gpdMeasure_of_le hσ₁ le_rfl ξ₁] at hpos
    exact lt_irrefl 0 hpos

/-- For positive scale `0 < σ`, the identity is integrable against `gpdMeasure μ σ ξ` if and only
if `ξ < 1`. -/
@[simp]
theorem integrable_id_gpdMeasure_iff {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    Integrable id (gpdMeasure μ σ ξ) ↔ ξ < 1 := by
  let _ : IsProbabilityMeasure (generalizedParetoMeasure σ ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hσ ξ
  have hmap : (fun y : ℝ ↦ μ + y) = fun y ↦ μ + 1 * y := by
    funext y
    ring
  rw [gpdMeasure_def, hmap, ← memLp_one_iff_integrable,
    memLp_id_map_affine_iff one_ne_zero, memLp_one_iff_integrable,
    integrable_id_generalizedParetoMeasure_iff hσ]

/-- The mean of a shifted generalized Pareto law `gpdMeasure μ σ ξ` for `0 < σ` and `ξ < 1` is
`μ + σ / (1 - ξ)`. -/
@[simp]
theorem integral_id_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {ξ : ℝ} (hξ : ξ < 1) :
    ∫ x, x ∂(gpdMeasure μ σ ξ) = μ + σ / (1 - ξ) := by
  let _ : IsProbabilityMeasure (generalizedParetoMeasure σ ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hσ ξ
  have hmap : (fun y : ℝ ↦ μ + y) = fun y ↦ μ + 1 * y := by
    funext y
    ring
  have hint : Integrable id (generalizedParetoMeasure σ ξ) :=
    (integrable_id_generalizedParetoMeasure_iff hσ).2 hξ
  rw [gpdMeasure_def, hmap, integral_id_map_affine hint, one_mul,
    integral_id_generalizedParetoMeasure hσ hξ]

/-- Quantile function of `gpdMeasure μ σ ξ` at an interior probability level `u ∈ (0, 1)`. -/
theorem quantile_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (gpdMeasure μ σ ξ).quantile u =
      if ξ = 0 then μ - σ * Real.log (1 - u)
      else μ + σ * ((1 - u) ^ (-ξ) - 1) / ξ := by
  let _ : IsProbabilityMeasure (generalizedParetoMeasure σ ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hσ ξ
  have hmap : (fun y : ℝ ↦ μ + y) = fun y ↦ μ + 1 * y := by
    funext y
    ring
  rw [gpdMeasure_def, hmap, quantile_map_affine_pos one_pos hu.1 hu.2, one_mul,
    quantile_generalizedParetoMeasure hσ ξ hu]
  split_ifs <;> ring

/-- The median `(gpdMeasure μ σ ξ).quantile (1 / 2)` of a positive-scale shifted generalized
Pareto law equals `μ + σ * Real.log 2` when `ξ = 0`, and `μ + σ * (2 ^ ξ - 1) / ξ` otherwise. -/
theorem median_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    (gpdMeasure μ σ ξ).quantile (1 / 2) =
      if ξ = 0 then μ + σ * Real.log 2 else μ + σ * ((2 : ℝ) ^ ξ - 1) / ξ := by
  have hu : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  rw [quantile_gpdMeasure hσ μ ξ hu]
  have hsub : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
  rw [hsub, Real.log_inv, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  split_ifs <;> ring

/-- Median of `gpdMeasure μ σ 0` (`0 < σ`). -/
theorem median_gpdMeasure_zero {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) :
    (gpdMeasure μ σ 0).quantile (1 / 2) = μ + σ * Real.log 2 := by
  rw [median_gpdMeasure hσ μ 0, ite_eq_left rfl]

/-- Median of `gpdMeasure μ σ ξ` for `0 < σ` and `ξ ≠ 0`. -/
theorem median_gpdMeasure_of_shape_ne_zero {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    (gpdMeasure μ σ ξ).quantile (1 / 2) = μ + σ * ((2 : ℝ) ^ ξ - 1) / ξ := by
  rw [median_gpdMeasure hσ μ ξ, ite_eq_right hξ]

/-- The cdf of `gpdMeasure μ σ ξ` evaluates to `1 / 2` at its median. -/
theorem cdf_median_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    cdf (gpdMeasure μ σ ξ) ((gpdMeasure μ σ ξ).quantile (1 / 2)) = 1 / 2 := by
  let _ : IsProbabilityMeasure (gpdMeasure μ σ ξ) := isProbabilityMeasure_gpdMeasure hσ μ ξ
  exact Measure.cdf_quantile_of_noAtoms _ (by norm_num) (by norm_num)

/-- **Threshold stability of the shifted GPD family.** Conditioning `gpdMeasure μ σ ξ` on exceeding
an admissible threshold `u ≥ μ` (with `0 < σ + ξ * (u - μ)`) yields
`gpdMeasure u (σ + ξ * (u - μ)) ξ`. -/
theorem cond_Ioi_gpdMeasure {σ : ℝ} (hσ : 0 < σ) {μ u ξ : ℝ} (hu : μ ≤ u)
    (hw : 0 < σ + ξ * (u - μ)) :
    ProbabilityTheory.cond (gpdMeasure μ σ ξ) (Ioi u) =
      gpdMeasure u (σ + ξ * (u - μ)) ξ := by
  have hlaw : HasLaw (fun x : ℝ ↦ μ + x) (gpdMeasure μ σ ξ) (generalizedParetoMeasure σ ξ) :=
    ⟨by fun_prop, (gpdMeasure_def μ σ ξ).symm⟩
  have hcond := (hlaw.cond (s := Ioi u) measurableSet_Ioi).map_eq
  have hpre : (fun x : ℝ ↦ μ + x) ⁻¹' Ioi u = Ioi (u - μ) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [hpre] at hcond
  have hthresh := congrArg (Measure.map fun z : ℝ ↦ u + z)
    (map_sub_cond_generalizedParetoMeasure hσ (sub_nonneg.mpr hu) hw)
  rw [← gpdMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)] at hthresh
  have hcomp : (fun z : ℝ ↦ u + z) ∘ (fun x : ℝ ↦ x - (u - μ)) = fun x : ℝ ↦ μ + x := by
    funext x
    simp only [Function.comp_apply]
    ring
  rw [hcomp, hcond] at hthresh
  exact hthresh

/-- The GPD mean-over-median excess factor: `Real.log 2` at `ξ = 0`, and
`((2 : ℝ) ^ ξ - 1) / (ξ * (1 - ξ))` for `ξ ≠ 0`. -/
def gpdExcessFactor (ξ : ℝ) : ℝ :=
  if ξ = 0 then Real.log 2 else ((2 : ℝ) ^ ξ - 1) / (ξ * (1 - ξ))

/-- Unfolding lemma for `gpdExcessFactor`. -/
theorem gpdExcessFactor_def (ξ : ℝ) :
    gpdExcessFactor ξ = if ξ = 0 then Real.log 2 else ((2 : ℝ) ^ ξ - 1) / (ξ * (1 - ξ)) :=
  (rfl)

/-- At shape zero, `gpdExcessFactor 0 = Real.log 2`. -/
@[simp, grind =]
theorem gpdExcessFactor_zero : gpdExcessFactor 0 = Real.log 2 := by
  rw [gpdExcessFactor_def, ite_eq_left rfl]

/-- For nonzero shape, `gpdExcessFactor ξ = ((2 : ℝ) ^ ξ - 1) / (ξ * (1 - ξ))`. -/
theorem gpdExcessFactor_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    gpdExcessFactor ξ = ((2 : ℝ) ^ ξ - 1) / (ξ * (1 - ξ)) := by
  rw [gpdExcessFactor_def, ite_eq_right hξ]

/-- At shape `-1`, `gpdExcessFactor (-1) = 1 / 4`. -/
@[simp]
theorem gpdExcessFactor_neg_one : gpdExcessFactor (-1) = 1 / 4 := by
  rw [gpdExcessFactor_of_ne_zero (by norm_num), Real.rpow_neg_one]
  norm_num

/-- For `ξ < 1`, the GPD mean-over-median excess factor is strictly positive. -/
theorem gpdExcessFactor_pos {ξ : ℝ} (hξ : ξ < 1) : 0 < gpdExcessFactor ξ := by
  by_cases h0 : ξ = 0
  · subst h0
    rw [gpdExcessFactor_zero]
    exact Real.log_pos one_lt_two
  · rw [gpdExcessFactor_of_ne_zero h0]
    have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hnum : (2 : ℝ) ^ ξ - 1 < 0 :=
        sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg)
      exact div_pos_of_neg_of_neg hnum (mul_neg_of_neg_of_pos hneg h1ξ)
    · have hnum : 0 < (2 : ℝ) ^ ξ - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hpos)
      exact div_pos hnum (mul_pos hpos h1ξ)

/-- Auxiliary median scale `(2 ^ ξ - 1) / ξ` (continuously extended by `Real.log 2` at `ξ = 0`),
so that `(gpdMeasure μ σ ξ).quantile (1 / 2) = μ + σ * gpdMedianScale ξ`. -/
private def gpdMedianScale (ξ : ℝ) : ℝ :=
  if ξ = 0 then Real.log 2 else ((2 : ℝ) ^ ξ - 1) / ξ

private lemma gpdMedianScale_eq_integral (ξ : ℝ) :
    gpdMedianScale ξ = ∫ t in (0 : ℝ)..Real.log 2, Real.exp (ξ * t) := by
  by_cases h0 : ξ = 0
  · subst h0
    simp [gpdMedianScale]
  · simp only [gpdMedianScale, h0, ↓reduceIte]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.log 2)
      Real.exp h0
    simp only [mul_zero, integral_exp, Real.exp_zero] at hcomp
    rw [hcomp, smul_eq_mul, Real.rpow_def_of_pos zero_lt_two, mul_comm (Real.log 2) ξ]
    ring

private lemma gpdMedianScale_pos (ξ : ℝ) : 0 < gpdMedianScale ξ := by
  by_cases h0 : ξ = 0
  · simp [gpdMedianScale, h0, Real.log_pos one_lt_two]
  · simp only [gpdMedianScale, h0, ↓reduceIte]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · exact div_pos_of_neg_of_neg
        (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg)) hneg
    · exact div_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two hpos)) hpos

private lemma strictMono_gpdMedianScale : StrictMono gpdMedianScale := by
  intro ξ₁ ξ₂ hlt
  rw [gpdMedianScale_eq_integral ξ₁, gpdMedianScale_eq_integral ξ₂]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmid : 0 < Real.log 2 / 2 := half_pos hlog
  have hc₁ : Continuous (fun t : ℝ ↦ Real.exp (ξ₁ * t)) := by fun_prop
  have hc₂ : Continuous (fun t : ℝ ↦ Real.exp (ξ₂ * t)) := by fun_prop
  have hle1 : ∫ t in (0 : ℝ)..(Real.log 2 / 2), Real.exp (ξ₁ * t) ≤
      ∫ t in (0 : ℝ)..(Real.log 2 / 2), Real.exp (ξ₂ * t) := by
    refine intervalIntegral.integral_mono_on hmid.le (hc₁.intervalIntegrable _ _)
      (hc₂.intervalIntegrable _ _) fun t ht ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le ht.1)
  have hδ : 0 < (ξ₂ - ξ₁) * (Real.log 2 / 2) := mul_pos (sub_pos.mpr hlt) hmid
  let c : ℝ := (Real.exp ((ξ₂ - ξ₁) * (Real.log 2 / 2)) - 1) * Real.exp (-|ξ₁| * Real.log 2)
  have hc_pos : 0 < c :=
    mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ)) (Real.exp_pos _)
  have hle2 : ∫ t in (Real.log 2 / 2)..Real.log 2, Real.exp (ξ₁ * t) <
      ∫ t in (Real.log 2 / 2)..Real.log 2, Real.exp (ξ₂ * t) := by
    have hlow : ∀ t ∈ Icc (Real.log 2 / 2) (Real.log 2),
        Real.exp (ξ₁ * t) + c ≤ Real.exp (ξ₂ * t) := by
      intro t ht
      have ht0 : 0 ≤ t := hmid.le.trans ht.1
      have hexp1 : Real.exp (-|ξ₁| * Real.log 2) ≤ Real.exp (ξ₁ * t) := by
        rw [Real.exp_le_exp]
        have h1 : -|ξ₁| * Real.log 2 ≤ -|ξ₁| * t := by
          exact mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr (abs_nonneg ξ₁))
        have h2 : -|ξ₁| * t ≤ ξ₁ * t := mul_le_mul_of_nonneg_right (neg_abs_le ξ₁) ht0
        exact h1.trans h2
      have hexp2 : Real.exp (ξ₁ * t + (ξ₂ - ξ₁) * (Real.log 2 / 2)) ≤ Real.exp (ξ₂ * t) := by
        rw [Real.exp_le_exp]
        have hmul : (ξ₂ - ξ₁) * (Real.log 2 / 2) ≤ (ξ₂ - ξ₁) * t :=
          mul_le_mul_of_nonneg_left ht.1 (sub_pos.mpr hlt).le
        linarith
      have hc_le : c ≤ (Real.exp ((ξ₂ - ξ₁) * (Real.log 2 / 2)) - 1) * Real.exp (ξ₁ * t) :=
        mul_le_mul_of_nonneg_left hexp1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ)).le
      rw [Real.exp_add] at hexp2
      calc Real.exp (ξ₁ * t) + c
          ≤ Real.exp (ξ₁ * t) + (Real.exp ((ξ₂ - ξ₁) * (Real.log 2 / 2)) - 1) *
              Real.exp (ξ₁ * t) := by linarith
        _ = Real.exp (ξ₁ * t) * Real.exp ((ξ₂ - ξ₁) * (Real.log 2 / 2)) := by ring
        _ ≤ Real.exp (ξ₂ * t) := hexp2
    have hint_c : IntervalIntegrable (fun t : ℝ ↦ Real.exp (ξ₁ * t) + c) volume
        (Real.log 2 / 2) (Real.log 2) :=
      (hc₁.add continuous_const).intervalIntegrable _ _
    have hstep := intervalIntegral.integral_mono_on (by linarith : Real.log 2 / 2 ≤ Real.log 2)
      hint_c (hc₂.intervalIntegrable _ _) hlow
    rw [intervalIntegral.integral_add (hc₁.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hstep
    have hpos_rhs : 0 < (Real.log 2 - Real.log 2 / 2) * c :=
      mul_pos (by linarith) hc_pos
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc₁.intervalIntegrable 0 (Real.log 2 / 2))
    (hc₁.intervalIntegrable (Real.log 2 / 2) (Real.log 2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc₂.intervalIntegrable 0 (Real.log 2 / 2))
      (hc₂.intervalIntegrable (Real.log 2 / 2) (Real.log 2))]
  linarith

private lemma gpdExcessFactor_eq_gpdMedianScale_div (ξ : ℝ) :
    gpdExcessFactor ξ = gpdMedianScale ξ / (1 - ξ) := by
  by_cases h0 : ξ = 0
  · subst h0
    simp [gpdExcessFactor_zero, gpdMedianScale]
  · rw [gpdExcessFactor_of_ne_zero h0]
    simp only [gpdMedianScale, h0, ↓reduceIte]
    by_cases h1 : 1 - ξ = 0
    · have hξ1 : ξ = 1 := by linarith
      subst hξ1
      simp
    · field_simp [h0, h1]

/-- The GPD excess factor `gpdExcessFactor` is strictly increasing on `Set.Iio 1`. -/
theorem strictMonoOn_gpdExcessFactor : StrictMonoOn gpdExcessFactor (Iio 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  rw [gpdExcessFactor_eq_gpdMedianScale_div, gpdExcessFactor_eq_gpdMedianScale_div]
  have h1 : 0 < 1 - ξ₁ := sub_pos.mpr hξ₁
  have h2 : 0 < 1 - ξ₂ := sub_pos.mpr hξ₂
  have hm := strictMono_gpdMedianScale hlt
  have hmp : 0 < gpdMedianScale ξ₂ := gpdMedianScale_pos ξ₂
  have hinv : (1 - ξ₁)⁻¹ < (1 - ξ₂)⁻¹ := by
    rw [inv_lt_inv₀ h1 h2]
    linarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul' hm.le hinv (inv_pos.mpr h1).le hmp

/-- Conditioning `gpdMeasure μ σ ξ` (`0 < σ`) on exceeding its median yields a GPD measure at
the median with updated scale `σ` (if `ξ = 0`) or `σ * 2 ^ ξ` (if `ξ ≠ 0`). -/
theorem cond_Ioi_median_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ ξ : ℝ) :
    ProbabilityTheory.cond (gpdMeasure μ σ ξ) (Ioi ((gpdMeasure μ σ ξ).quantile (1 / 2))) =
      gpdMeasure ((gpdMeasure μ σ ξ).quantile (1 / 2)) (if ξ = 0 then σ else σ * (2 : ℝ) ^ ξ)
        ξ := by
  have hle : μ ≤ (gpdMeasure μ σ ξ).quantile (1 / 2) := by
    rw [median_gpdMeasure hσ μ ξ]
    by_cases h0 : ξ = 0
    · simp only [h0, ↓reduceIte]
      linarith [mul_pos hσ (Real.log_pos one_lt_two)]
    · simp only [h0, ↓reduceIte]
      have hs : 0 < gpdMedianScale ξ := gpdMedianScale_pos ξ
      simp only [gpdMedianScale, h0, ↓reduceIte] at hs
      have hprod : 0 < σ * (((2 : ℝ) ^ ξ - 1) / ξ) := mul_pos hσ hs
      linarith [show σ * ((2 : ℝ) ^ ξ - 1) / ξ = σ * (((2 : ℝ) ^ ξ - 1) / ξ) by ring]
  have hscale_eq :
      σ + ξ * ((gpdMeasure μ σ ξ).quantile (1 / 2) - μ) =
        if ξ = 0 then σ else σ * (2 : ℝ) ^ ξ := by
    rw [median_gpdMeasure hσ μ ξ]
    by_cases h0 : ξ = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      field_simp
      ring
  have hscale_pos : 0 < σ + ξ * ((gpdMeasure μ σ ξ).quantile (1 / 2) - μ) := by
    rw [hscale_eq]
    split_ifs
    · exact hσ
    · exact mul_pos hσ (Real.rpow_pos_of_pos zero_lt_two ξ)
  rw [cond_Ioi_gpdMeasure hσ hle hscale_pos, hscale_eq]

/-- **Mean over the median for a shifted GPD law.** For `0 < σ` and `ξ < 1`, the expectation of
`gpdMeasure μ σ ξ` conditioned on exceeding its median equals its unconditional mean plus
`σ * gpdExcessFactor ξ`. -/
theorem integral_id_cond_Ioi_median_gpdMeasure {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {ξ : ℝ} (hξ : ξ < 1) :
    ∫ x, x ∂(ProbabilityTheory.cond (gpdMeasure μ σ ξ)
        (Ioi ((gpdMeasure μ σ ξ).quantile (1 / 2)))) =
      ∫ x, x ∂(gpdMeasure μ σ ξ) + σ * gpdExcessFactor ξ := by
  have hscale_pos : 0 < if ξ = 0 then σ else σ * (2 : ℝ) ^ ξ := by
    split_ifs
    · exact hσ
    · exact mul_pos hσ (Real.rpow_pos_of_pos zero_lt_two ξ)
  rw [cond_Ioi_median_gpdMeasure hσ μ ξ, integral_id_gpdMeasure hscale_pos _ hξ,
    integral_id_gpdMeasure hσ μ hξ, median_gpdMeasure hσ μ ξ]
  by_cases h0 : ξ = 0
  · subst h0
    simp only [↓reduceIte, sub_zero, div_one, gpdExcessFactor_zero]
    ring
  · simp only [h0, ↓reduceIte, gpdExcessFactor_of_ne_zero h0]
    have h1ξ : 1 - ξ ≠ 0 := (sub_pos.mpr hξ).ne'
    field_simp
    ring

/-- Explicit nonzero-shape mean over the median for `gpdMeasure μ σ ξ` (`0 < σ`, `ξ < 1`,
`ξ ≠ 0`). -/
theorem integral_id_cond_Ioi_median_gpdMeasure_of_ne_zero {σ : ℝ} (hσ : 0 < σ) (μ : ℝ)
    {ξ : ℝ} (hξ : ξ < 1) (hξ0 : ξ ≠ 0) :
    ∫ x, x ∂(ProbabilityTheory.cond (gpdMeasure μ σ ξ)
        (Ioi ((gpdMeasure μ σ ξ).quantile (1 / 2)))) =
      (μ + σ / (1 - ξ)) + σ * ((2 : ℝ) ^ ξ - 1) / (ξ * (1 - ξ)) := by
  rw [integral_id_cond_Ioi_median_gpdMeasure hσ μ hξ, integral_id_gpdMeasure hσ μ hξ,
    gpdExcessFactor_of_ne_zero hξ0]
  ring

/-! ### 2. General Counterexample Parametrization -/

/-- **Characterization of equal mean and equal mean over the median for two GPD laws.**
Two positive-scale shifted GPD distributions with finite means (`ξ₁ < 1`, `ξ₂ < 1`) share both
their unconditional mean and their mean conditional on exceeding the median if and only if their
parameters satisfy the two-equation system
`μ₁ + σ₁ / (1 - ξ₁) = μ₂ + σ₂ / (1 - ξ₂)` and
`σ₁ * gpdExcessFactor ξ₁ = σ₂ * gpdExcessFactor ξ₂`. -/
theorem gpd_equal_mean_and_mean_over_median_iff {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (μ₁ μ₂ : ℝ) {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ < 1) (hξ₂ : ξ₂ < 1) :
    (∫ x, x ∂(gpdMeasure μ₁ σ₁ ξ₁) = ∫ x, x ∂(gpdMeasure μ₂ σ₂ ξ₂) ∧
      ∫ x, x ∂(ProbabilityTheory.cond (gpdMeasure μ₁ σ₁ ξ₁)
          (Ioi ((gpdMeasure μ₁ σ₁ ξ₁).quantile (1 / 2)))) =
        ∫ x, x ∂(ProbabilityTheory.cond (gpdMeasure μ₂ σ₂ ξ₂)
          (Ioi ((gpdMeasure μ₂ σ₂ ξ₂).quantile (1 / 2))))) ↔
      (μ₁ + σ₁ / (1 - ξ₁) = μ₂ + σ₂ / (1 - ξ₂) ∧
        σ₁ * gpdExcessFactor ξ₁ = σ₂ * gpdExcessFactor ξ₂) := by
  rw [integral_id_cond_Ioi_median_gpdMeasure hσ₁ μ₁ hξ₁,
    integral_id_cond_Ioi_median_gpdMeasure hσ₂ μ₂ hξ₂,
    integral_id_gpdMeasure hσ₁ μ₁ hξ₁, integral_id_gpdMeasure hσ₂ μ₂ hξ₂]
  constructor
  · rintro ⟨hm, he⟩
    refine ⟨hm, ?_⟩
    linarith
  · rintro ⟨hm, he⟩
    exact ⟨hm, by rw [hm, he]⟩

/-- **General GPD counterexample parametrization.** Given shapes `ξ₁ < 1`, `ξ₂ < 1`, positive
scale `0 < σ₁`, and location `μ₁`, setting `lam := gpdExcessFactor ξ₁ / gpdExcessFactor ξ₂`,
`σ₂ := lam * σ₁`, and `μ₂ := μ₁ - σ₁ * (lam / (1 - ξ₂) - 1 / (1 - ξ₁))` yields positive scale
`0 < σ₂`, identical means, and identical means over the median. -/
theorem gpd_counterexample_parametrization {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (μ₁ : ℝ)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ < 1) (hξ₂ : ξ₂ < 1) :
    let lam := gpdExcessFactor ξ₁ / gpdExcessFactor ξ₂
    let σ₂ := lam * σ₁
    let μ₂ := μ₁ - σ₁ * (lam / (1 - ξ₂) - 1 / (1 - ξ₁))
    0 < σ₂ ∧
      ∫ x, x ∂(gpdMeasure μ₁ σ₁ ξ₁) = ∫ x, x ∂(gpdMeasure μ₂ σ₂ ξ₂) ∧
      ∫ x, x ∂(ProbabilityTheory.cond (gpdMeasure μ₁ σ₁ ξ₁)
          (Ioi ((gpdMeasure μ₁ σ₁ ξ₁).quantile (1 / 2)))) =
        ∫ x, x ∂(ProbabilityTheory.cond (gpdMeasure μ₂ σ₂ ξ₂)
          (Ioi ((gpdMeasure μ₂ σ₂ ξ₂).quantile (1 / 2)))) := by
  intro lam σ₂ μ₂
  have hf₁ : 0 < gpdExcessFactor ξ₁ := gpdExcessFactor_pos hξ₁
  have hf₂ : 0 < gpdExcessFactor ξ₂ := gpdExcessFactor_pos hξ₂
  have hlam : 0 < lam := div_pos hf₁ hf₂
  have hσ₂ : 0 < σ₂ := mul_pos hlam hσ₁
  refine ⟨hσ₂, ?_⟩
  rw [gpd_equal_mean_and_mean_over_median_iff hσ₁ hσ₂ μ₁ μ₂ hξ₁ hξ₂]
  constructor
  · dsimp only [μ₂, σ₂]
    ring
  · dsimp only [σ₂, lam]
    field_simp [hf₂.ne']

/-- When `ξ₁ ≠ ξ₂` in `gpd_counterexample_parametrization`, the two resulting GPD probability
measures are distinct. -/
theorem gpd_counterexample_ne_of_shape_ne {σ₁ : ℝ} (hσ₁ : 0 < σ₁) (μ₁ : ℝ)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ < 1) (hξ₂ : ξ₂ < 1) (hne : ξ₁ ≠ ξ₂) :
    let lam := gpdExcessFactor ξ₁ / gpdExcessFactor ξ₂
    let σ₂ := lam * σ₁
    let μ₂ := μ₁ - σ₁ * (lam / (1 - ξ₂) - 1 / (1 - ξ₁))
    gpdMeasure μ₁ σ₁ ξ₁ ≠ gpdMeasure μ₂ σ₂ ξ₂ := by
  intro lam σ₂ μ₂
  have hf₁ : 0 < gpdExcessFactor ξ₁ := gpdExcessFactor_pos hξ₁
  have hf₂ : 0 < gpdExcessFactor ξ₂ := gpdExcessFactor_pos hξ₂
  have hσ₂ : 0 < σ₂ := mul_pos (div_pos hf₁ hf₂) hσ₁
  have hμ : μ₁ ≠ μ₂ := by
    dsimp only [μ₂, lam]
    have hdiff : gpdExcessFactor ξ₁ / gpdExcessFactor ξ₂ / (1 - ξ₂) - 1 / (1 - ξ₁) ≠ 0 := by
      rw [gpdExcessFactor_eq_gpdMedianScale_div ξ₁, gpdExcessFactor_eq_gpdMedianScale_div ξ₂]
      have h1 : 1 - ξ₁ ≠ 0 := (sub_pos.mpr hξ₁).ne'
      have h2 : 1 - ξ₂ ≠ 0 := (sub_pos.mpr hξ₂).ne'
      have hm2 : gpdMedianScale ξ₂ ≠ 0 := (gpdMedianScale_pos ξ₂).ne'
      have heq : (gpdMedianScale ξ₁ / (1 - ξ₁)) / (gpdMedianScale ξ₂ / (1 - ξ₂)) / (1 - ξ₂) -
          1 / (1 - ξ₁) = (gpdMedianScale ξ₁ / gpdMedianScale ξ₂ - 1) / (1 - ξ₁) := by
        field_simp [h1, h2, hm2]
      rw [heq]
      apply div_ne_zero _ h1
      intro hratio
      have hmeq : gpdMedianScale ξ₁ = gpdMedianScale ξ₂ := by
        have := sub_eq_zero.mp hratio
        exact (div_eq_one_iff_eq hm2).mp this
      exact hne (strictMono_gpdMedianScale.injective hmeq)
    intro hloc
    have hzero : σ₁ * (gpdExcessFactor ξ₁ / gpdExcessFactor ξ₂ / (1 - ξ₂) - 1 / (1 - ξ₁)) = 0 :=
      by linarith
    exact hdiff ((mul_eq_zero.mp hzero).resolve_left hσ₁.ne')
  exact gpdMeasure_ne_of_loc_ne hσ₁ hσ₂ hμ ξ₁ ξ₂

/-! ### 3. Concrete Rank-$\hat{R}$ False-Negative Families -/

/-! #### 3a. Exponential vs. Uniform (`Exp(1)` vs. `U(1 - 2 log 2, 1 + 2 log 2)`) -/

/-- `gpdMeasure 0 1 0` is the unit-rate exponential distribution `expMeasure 1`. -/
theorem gpdMeasure_zero_one_zero :
    gpdMeasure 0 1 0 = expMeasure 1 := by
  rw [gpdMeasure_zero_loc, generalizedParetoMeasure_zero, inv_one]

/-- `gpdMeasure (1 - 2 * Real.log 2) (4 * Real.log 2) (-1)` is the uniform distribution on
`Set.Ioc (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)`. -/
theorem gpdMeasure_example3_uniform :
    gpdMeasure (1 - 2 * Real.log 2) (4 * Real.log 2) (-1) =
      uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2) := by
  rw [gpdMeasure_neg_one]
  ring_nf

/-- Explicit parameter evaluation for the `Exp(1)` vs. `U(1 - 2 log 2, 1 + 2 log 2)`
parametrization from `(μ₁, σ₁, ξ₁) = (0, 1, 0)` and `ξ₂ = -1`. -/
theorem example3_param_eval :
    gpdExcessFactor 0 / gpdExcessFactor (-1) = 4 * Real.log 2 ∧
      0 - 1 * (4 * Real.log 2 / (1 - (-1)) - 1 / (1 - 0)) = 1 - 2 * Real.log 2 ∧
      0 - 1 * ((gpdExcessFactor 0 / gpdExcessFactor (-1)) / (1 - (-1)) - 1 / (1 - 0)) =
        1 - 2 * Real.log 2 := by
  rw [gpdExcessFactor_zero, gpdExcessFactor_neg_one]
  refine ⟨by ring, by ring, by ring⟩

/-- The distributions `expMeasure 1` and `uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)`
are distinct probability measures sharing mean `1` and mean over the median `1 + Real.log 2`. -/
theorem expMeasure_one_and_uniform_example3_eq_mean_and_excess :
    IsProbabilityMeasure (expMeasure (1 : ℝ)) ∧
      IsProbabilityMeasure (uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)) ∧
      (∫ x, x ∂(expMeasure (1 : ℝ)) = 1) ∧
      (∫ x, x ∂(uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)) = 1) ∧
      (∫ x, x ∂(ProbabilityTheory.cond (expMeasure (1 : ℝ))
        (Ioi ((expMeasure (1 : ℝ)).quantile (1 / 2)))) = 1 + Real.log 2) ∧
      (∫ x, x ∂(ProbabilityTheory.cond (uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2))
        (Ioi ((uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)).quantile (1 / 2)))) =
          1 + Real.log 2) ∧
      expMeasure (1 : ℝ) ≠ uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprob_exp : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  have hprob_unif :
      IsProbabilityMeasure (uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)) :=
    isProbabilityMeasure_uniformMeasure (by linarith)
  have hparam := gpd_counterexample_parametrization (σ₁ := 1) one_pos 0
    (ξ₁ := 0) (ξ₂ := -1) zero_lt_one (by norm_num)
  obtain ⟨_, hmean_eq, hexcess_eq⟩ := hparam
  have hlam : gpdExcessFactor 0 / gpdExcessFactor (-1) = 4 * Real.log 2 :=
    example3_param_eval.1
  have hmu2 : 0 - 1 * (4 * Real.log 2 / (1 - (-1)) - 1 / (1 - 0)) = 1 - 2 * Real.log 2 := by
    ring
  rw [hlam, mul_one, hmu2, gpdMeasure_zero_one_zero, gpdMeasure_example3_uniform]
    at hmean_eq hexcess_eq
  have hmean_exp : ∫ x, x ∂(expMeasure (1 : ℝ)) = 1 := by
    rw [integral_id_expMeasure one_pos, inv_one]
  have hmean_unif :
      ∫ x, x ∂(uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)) = 1 := by
    rw [integral_id_uniformMeasure (by linarith)]
    ring
  have hexcess_exp :
      ∫ x, x ∂(ProbabilityTheory.cond (expMeasure (1 : ℝ))
        (Ioi ((expMeasure (1 : ℝ)).quantile (1 / 2)))) = 1 + Real.log 2 := by
    rw [← gpdMeasure_zero_one_zero,
      integral_id_cond_Ioi_median_gpdMeasure one_pos 0 zero_lt_one, gpdExcessFactor_zero,
      gpdMeasure_zero_one_zero, hmean_exp, one_mul]
  have hexcess_unif :
      ∫ x, x ∂(ProbabilityTheory.cond (uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2))
        (Ioi ((uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2)).quantile (1 / 2)))) =
          1 + Real.log 2 := by
    rw [← hexcess_eq, hexcess_exp]
  have hne : expMeasure (1 : ℝ) ≠ uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2) := by
    intro heq
    have hcdf_unif :
        cdf (uniformMeasure (1 - 2 * Real.log 2) (1 + 2 * Real.log 2))
          (1 + 2 * Real.log 2) = 1 := by
      rw [cdf_uniformMeasure (by linarith)]
      have h1 : ¬ 1 + 2 * Real.log 2 ≤ 1 - 2 * Real.log 2 := by linarith
      rw [ite_eq_right h1, ite_eq_left le_rfl]
    have hcdf_exp : cdf (expMeasure (1 : ℝ)) (1 + 2 * Real.log 2) < 1 :=
      cdf_expMeasure_lt_one one_pos _
    rw [heq, hcdf_unif] at hcdf_exp
    exact lt_irrefl 1 hcdf_exp
  exact ⟨hprob_exp, hprob_unif, hmean_exp, hmean_unif, hexcess_exp, hexcess_unif, hne⟩

/-! #### 3b. Uniform, Gaussian, and Laplace Triple -/

/-- Conditioning a uniform measure on `Set.Ioc a b` on exceeding a threshold `m ∈ [a, b)` gives the
uniform measure on `Set.Ioc m b`. -/
theorem cond_Ioi_uniformMeasure_of_le_lt {a m b : ℝ} (ham : a ≤ m) (hmb : m < b) :
    ProbabilityTheory.cond (uniformMeasure a b) (Ioi m) = uniformMeasure m b := by
  have hab : a < b := ham.trans_lt hmb
  let _ : IsProbabilityMeasure (uniformMeasure a b) := isProbabilityMeasure_uniformMeasure hab
  let _ : IsProbabilityMeasure (uniformMeasure m b) := isProbabilityMeasure_uniformMeasure hmb
  have hcdf_m : cdf (uniformMeasure a b) m = (m - a) / (b - a) := by
    rw [cdf_uniformMeasure hab]
    split_ifs with h1 h2
    · have hma : m = a := le_antisymm h1 ham
      simp [hma]
    · exact absurd (h2.trans_lt hmb) (lt_irrefl b)
    · rfl
  have hmass : uniformMeasure a b (Ioi m) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_m]
    have hdiv : (m - a) / (b - a) < 1 := (div_lt_one (sub_pos.mpr hab)).2 (by linarith)
    linarith
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond (uniformMeasure a b) (Ioi m)) :=
    cond_isProbabilityMeasure hmass
  apply Measure.eq_of_cdf
  ext x
  rw [Measure.cdf_cond _ hmass, cdf_uniformMeasure hmb,
    Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_m]
  by_cases hxm : x ≤ m
  · have hemp : Ioi m ∩ Iic x = ∅ := eq_empty_of_forall_notMem fun y hy ↦ by
      simp only [mem_inter_iff, mem_Ioi, mem_Iic] at hy
      linarith
    rw [ite_eq_left hxm, hemp, measureReal_empty, zero_div]
  · have hlt : m < x := lt_of_not_ge hxm
    have hinter : Ioi m ∩ Iic x = Ioc m x := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Iic, mem_Ioc]
    rw [ite_eq_right hxm, hinter, Measure.measureReal_Ioc_eq_cdf_sub _ hlt.le, hcdf_m,
      cdf_uniformMeasure hab, ite_eq_right (by linarith)]
    by_cases hbx : b ≤ x
    · rw [ite_eq_left hbx, ite_eq_left hbx]
      have hne : 1 - (m - a) / (b - a) ≠ 0 := by
        have hdiv : (m - a) / (b - a) < 1 := (div_lt_one (sub_pos.mpr hab)).2 (by linarith)
        linarith
      exact div_self hne
    · rw [ite_eq_right hbx, ite_eq_right hbx]
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hbm : b - m ≠ 0 := (sub_pos.mpr hmb).ne'
      field_simp [hba, hbm]
      ring

/-- Mean of `uniformMeasure (μ - 2 * σ) (μ + 2 * σ)` (`0 < σ`) is `μ`. -/
theorem integral_id_uniformMeasure_sub_add (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂(uniformMeasure (μ - 2 * σ) (μ + 2 * σ)) = μ := by
  rw [integral_id_uniformMeasure (by linarith)]
  ring

/-- The cdf of `uniformMeasure (μ - 2 * σ) (μ + 2 * σ)` (`0 < σ`) at `μ` is `1 / 2`. -/
theorem cdf_uniformMeasure_sub_add_self (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    cdf (uniformMeasure (μ - 2 * σ) (μ + 2 * σ)) μ = 1 / 2 := by
  rw [cdf_uniformMeasure (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
  field_simp [hσ.ne']
  ring

/-- The median `(uniformMeasure (μ - 2 * σ) (μ + 2 * σ)).quantile (1 / 2)` (`0 < σ`) is `μ`. -/
theorem quantile_uniformMeasure_sub_add_half (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (uniformMeasure (μ - 2 * σ) (μ + 2 * σ)).quantile (1 / 2) = μ := by
  rw [quantile_uniformMeasure (by linarith) ⟨by norm_num, by norm_num⟩]
  ring

/-- Mean over the median of `uniformMeasure (μ - 2 * σ) (μ + 2 * σ)` (`0 < σ`) is `μ + σ`. -/
theorem integral_id_cond_Ioi_uniformMeasure_sub_add (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂(ProbabilityTheory.cond (uniformMeasure (μ - 2 * σ) (μ + 2 * σ)) (Ioi μ)) =
      μ + σ := by
  rw [cond_Ioi_uniformMeasure_of_le_lt (by linarith) (by linarith),
    integral_id_uniformMeasure (by linarith)]
  ring

/-- Centered excess mean over the median of `uniformMeasure (μ - 2 * σ) (μ + 2 * σ)` (`0 < σ`)
is `σ`. -/
theorem integral_sub_cond_Ioi_uniformMeasure_sub_add (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, (x - μ) ∂(ProbabilityTheory.cond (uniformMeasure (μ - 2 * σ) (μ + 2 * σ)) (Ioi μ)) =
      σ := by
  rw [cond_Ioi_uniformMeasure_of_le_lt (by linarith) (by linarith)]
  let _ : IsProbabilityMeasure (uniformMeasure μ (μ + 2 * σ)) :=
    isProbabilityMeasure_uniformMeasure (by linarith)
  have hint : Integrable (fun x : ℝ ↦ x) (uniformMeasure μ (μ + 2 * σ)) := by
    apply integrable_uniformMeasure
    exact continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_sub hint (integrable_const μ), integral_id_uniformMeasure (by linarith),
    integral_const, probReal_univ, one_smul]
  ring

/-- The cdf of `gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))` (`0 < σ`)
at `μ` is `1 / 2`. -/
theorem cdf_gaussianReal_pi_half_sq_self (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    cdf (gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))) μ = 1 / 2 := by
  have hv : NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity) ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (mul_pos (div_pos Real.pi_pos zero_lt_two) (sq_pos_of_pos hσ)).ne'
  exact cdf_gaussianReal_self μ hv

/-- The median of `gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))` is `μ`. -/
theorem quantile_gaussianReal_pi_half_sq_half (μ σ : ℝ) :
    (gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))).quantile (1 / 2) = μ := by
  rw [quantile_gaussianReal μ _ ⟨by norm_num, by norm_num⟩]
  norm_num [Real.erfInv_zero]

/-- Mean over the median of `gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))`
(`0 < σ`) is `μ + σ`. -/
theorem integral_id_cond_Ioi_gaussianReal_pi_half_sq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂(ProbabilityTheory.cond
      (gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))) (Ioi μ)) = μ + σ := by
  let v : ℝ≥0 := NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity)
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (mul_pos (div_pos Real.pi_pos zero_lt_two) (sq_pos_of_pos hσ)).ne'
  have hs1 : Real.toEReal ⁻¹' Ioo (μ : EReal) ⊤ ⊆ Ioi μ := by
    intro x hx
    simpa [EReal.coe_lt_coe_iff] using hx.1
  have hs2 : Ioi μ ⊆ Real.toEReal ⁻¹' Icc (μ : EReal) ⊤ := by
    intro x hx
    exact ⟨EReal.coe_le_coe_iff.2 (mem_Ioi.mp hx).le, le_top⟩
  change ∫ x, x ∂(ProbabilityTheory.cond (gaussianReal μ v) (Ioi μ)) = μ + σ
  rw [← truncatedNormalMeasure_def,
    integral_id_truncatedNormalMeasure hv (EReal.coe_lt_top μ) hs1 hs2,
    gaussianPDFRealEReal_coe, gaussianPDFRealEReal_top, sub_zero,
    Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_gaussianReal_self μ hv]
  have hsqrt : √(2 * Real.pi * (v : ℝ)) = Real.pi * σ := by
    have hrad : 2 * Real.pi * (v : ℝ) = (Real.pi * σ) ^ 2 := by
      change 2 * Real.pi * ((Real.pi / 2) * σ ^ 2) = (Real.pi * σ) ^ 2
      ring
    rw [hrad, Real.sqrt_sq (mul_pos Real.pi_pos hσ).le]
  rw [gaussianPDFReal, sub_self, zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    hsqrt]
  change μ + ((Real.pi / 2) * σ ^ 2) * (Real.pi * σ)⁻¹ / (1 - 1 / 2) = μ + σ
  field_simp [Real.pi_pos.ne', hσ.ne']
  ring

/-- Centered excess mean over the median of
`gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))` (`0 < σ`) is `σ`. -/
theorem integral_sub_cond_Ioi_gaussianReal_pi_half_sq (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, (x - μ) ∂(ProbabilityTheory.cond
      (gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))) (Ioi μ)) = σ := by
  let v : ℝ≥0 := NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity)
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact (mul_pos (div_pos Real.pi_pos zero_lt_two) (sq_pos_of_pos hσ)).ne'
  have hprob : IsProbabilityMeasure (ProbabilityTheory.cond (gaussianReal μ v) (Ioi μ)) := by
    apply cond_isProbabilityMeasure
    rw [← measureReal_ne_zero_iff, Measure.measureReal_Ioi_eq_one_sub_cdf,
      cdf_gaussianReal_self μ hv]
    norm_num
  have hprob' : IsProbabilityMeasure (truncatedNormalMeasure μ v (Ioi μ)) := by
    rwa [truncatedNormalMeasure_def]
  have hint : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.cond (gaussianReal μ v) (Ioi μ)) := by
    rw [← truncatedNormalMeasure_def]
    exact (memLp_id_truncatedNormalMeasure μ v (Ioi μ) 1).integrable le_rfl
  change ∫ x, (x - μ) ∂(ProbabilityTheory.cond (gaussianReal μ v) (Ioi μ)) = σ
  rw [integral_sub hint (integrable_const μ),
    show ∫ x, x ∂(ProbabilityTheory.cond (gaussianReal μ v) (Ioi μ)) = μ + σ from
      integral_id_cond_Ioi_gaussianReal_pi_half_sq μ hσ,
    integral_const, probReal_univ, one_smul]
  ring

/-- The cdf of `laplaceMeasure μ σ` (`0 < σ`) at `μ` is `1 / 2`. -/
theorem cdf_laplaceMeasure_self (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    cdf (laplaceMeasure μ σ) μ = 1 / 2 := by
  rw [cdf_laplaceMeasure_eq hσ, ite_eq_right (lt_irrefl μ), sub_self, neg_zero, zero_div,
    Real.exp_zero]
  norm_num

/-- The median of `laplaceMeasure μ σ` (`0 < σ`) is `μ`. -/
theorem quantile_laplaceMeasure_half (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (laplaceMeasure μ σ).quantile (1 / 2) = μ := by
  rw [quantile_laplaceMeasure hσ ⟨by norm_num, by norm_num⟩, ite_eq_left le_rfl]
  norm_num

/-- Conditioning `laplaceMeasure μ σ` (`0 < σ`) on `Set.Ioi μ` produces the shifted exponential
GPD law `gpdMeasure μ σ 0`. -/
theorem cond_Ioi_laplaceMeasure_self (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.cond (laplaceMeasure μ σ) (Ioi μ) = gpdMeasure μ σ 0 := by
  let _ : IsProbabilityMeasure (laplaceMeasure μ σ) := isProbabilityMeasure_laplaceMeasure hσ μ
  let _ : IsProbabilityMeasure (gpdMeasure μ σ 0) := isProbabilityMeasure_gpdMeasure hσ μ 0
  have hmass : laplaceMeasure μ σ (Ioi μ) ≠ 0 := by
    rw [← measureReal_ne_zero_iff, Measure.measureReal_Ioi_eq_one_sub_cdf,
      cdf_laplaceMeasure_self μ hσ]
    norm_num
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond (laplaceMeasure μ σ) (Ioi μ)) :=
    cond_isProbabilityMeasure hmass
  apply Measure.eq_of_cdf
  ext x
  rw [Measure.cdf_cond _ hmass, cdf_gpdMeasure_eq hσ,
    Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_laplaceMeasure_self μ hσ]
  by_cases hx : x ≤ μ
  · have hemp : Ioi μ ∩ Iic x = ∅ := eq_empty_of_forall_notMem fun y hy ↦ by
      simp only [mem_inter_iff, mem_Ioi, mem_Iic] at hy
      linarith
    rw [ite_eq_left hx, hemp, measureReal_empty, zero_div]
  · have hlt : μ < x := lt_of_not_ge hx
    have hinter : Ioi μ ∩ Iic x = Ioc μ x := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Iic, mem_Ioc]
    rw [ite_eq_right hx, ite_eq_left rfl, hinter,
      Measure.measureReal_Ioc_eq_cdf_sub _ hlt.le, cdf_laplaceMeasure_self μ hσ,
      cdf_laplaceMeasure_eq hσ, ite_eq_right hlt.not_gt]
    ring

/-- Mean over the median of `laplaceMeasure μ σ` (`0 < σ`) is `μ + σ`. -/
theorem integral_id_cond_Ioi_laplaceMeasure_self (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ∂(ProbabilityTheory.cond (laplaceMeasure μ σ) (Ioi μ)) = μ + σ := by
  rw [cond_Ioi_laplaceMeasure_self μ hσ, integral_id_gpdMeasure hσ μ zero_lt_one, sub_zero, div_one]

/-- Centered excess mean over the median of `laplaceMeasure μ σ` (`0 < σ`) is `σ`. -/
theorem integral_sub_cond_Ioi_laplaceMeasure_self (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, (x - μ) ∂(ProbabilityTheory.cond (laplaceMeasure μ σ) (Ioi μ)) = σ := by
  rw [cond_Ioi_laplaceMeasure_self μ hσ]
  let _ : IsProbabilityMeasure (gpdMeasure μ σ 0) := isProbabilityMeasure_gpdMeasure hσ μ 0
  have hint : Integrable (fun x : ℝ ↦ x) (gpdMeasure μ σ 0) :=
    (integrable_id_gpdMeasure_iff hσ μ 0).2 zero_lt_one
  rw [integral_sub hint (integrable_const μ), integral_id_gpdMeasure hσ μ zero_lt_one,
    integral_const, probReal_univ, one_smul]
  ring

/-- **False-negative triple (`U(μ - 2σ, μ + 2σ)`, `N(μ, (π/2)σ²)`, `L(μ, σ)`).**
For any `μ : ℝ` and `0 < σ`, these three pairwise distinct probability measures all share mean `μ`,
median `μ` (`cdf ... μ = 1 / 2` and `.quantile (1 / 2) = μ`), mean over the median `μ + σ`, and
centered excess `σ`. -/
theorem false_negative_triple_uniform_gaussian_laplace (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    let U := uniformMeasure (μ - 2 * σ) (μ + 2 * σ)
    let G := gaussianReal μ (NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity))
    let L := laplaceMeasure μ σ
    IsProbabilityMeasure U ∧ IsProbabilityMeasure G ∧ IsProbabilityMeasure L ∧
      (∫ x, x ∂U = μ) ∧ (∫ x, x ∂G = μ) ∧ (∫ x, x ∂L = μ) ∧
      cdf U μ = 1 / 2 ∧ cdf G μ = 1 / 2 ∧ cdf L μ = 1 / 2 ∧
      U.quantile (1 / 2) = μ ∧ G.quantile (1 / 2) = μ ∧ L.quantile (1 / 2) = μ ∧
      (∫ x, x ∂(ProbabilityTheory.cond U (Ioi μ)) = μ + σ) ∧
      (∫ x, x ∂(ProbabilityTheory.cond G (Ioi μ)) = μ + σ) ∧
      (∫ x, x ∂(ProbabilityTheory.cond L (Ioi μ)) = μ + σ) ∧
      (∫ x, (x - μ) ∂(ProbabilityTheory.cond U (Ioi μ)) = σ) ∧
      (∫ x, (x - μ) ∂(ProbabilityTheory.cond G (Ioi μ)) = σ) ∧
      (∫ x, (x - μ) ∂(ProbabilityTheory.cond L (Ioi μ)) = σ) ∧
      U ≠ G ∧ U ≠ L ∧ G ≠ L := by
  intro U G L
  have hprobU : IsProbabilityMeasure U := isProbabilityMeasure_uniformMeasure (by linarith)
  have hprobG : IsProbabilityMeasure G := by
    dsimp [G]
    infer_instance
  have hprobL : IsProbabilityMeasure L := isProbabilityMeasure_laplaceMeasure hσ μ
  have hUG : U ≠ G := by
    intro heq
    have hcU : cdf U (μ + 2 * σ) = 1 := by
      rw [cdf_uniformMeasure (by linarith)]
      have h1 : ¬ μ + 2 * σ ≤ μ - 2 * σ := by linarith
      rw [ite_eq_right h1, ite_eq_left le_rfl]
    have hv : NNReal.mk ((Real.pi / 2) * σ ^ 2) (by positivity) ≠ 0 := by
      rw [← NNReal.coe_ne_zero]
      exact (mul_pos (div_pos Real.pi_pos zero_lt_two) (sq_pos_of_pos hσ)).ne'
    have hcG : cdf G (μ + 2 * σ) < 1 := cdf_gaussianReal_lt_one μ hv _
    rw [← heq, hcU] at hcG
    exact lt_irrefl 1 hcG
  have hUL : U ≠ L := by
    intro heq
    have hcU : cdf U (μ + 2 * σ) = 1 := by
      rw [cdf_uniformMeasure (by linarith)]
      have h1 : ¬ μ + 2 * σ ≤ μ - 2 * σ := by linarith
      rw [ite_eq_right h1, ite_eq_left le_rfl]
    have hcL : cdf L (μ + 2 * σ) < 1 := by
      rw [cdf_laplaceMeasure_eq hσ, ite_eq_right (by linarith)]
      linarith [Real.exp_pos (-(μ + 2 * σ - μ) / σ)]
    rw [← heq, hcU] at hcL
    exact lt_irrefl 1 hcL
  have hGL : G ≠ L := by
    intro heq
    have hvarG : Var[id; G] = (Real.pi / 2) * σ ^ 2 := by
      simp [G]
    have hvarL : Var[id; L] = 2 * σ ^ 2 := variance_id_laplaceMeasure hσ μ
    rw [heq, hvarL] at hvarG
    have hlt : (Real.pi / 2) * σ ^ 2 < 2 * σ ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_four]) (sq_pos_of_pos hσ)
    linarith
  exact ⟨hprobU, hprobG, hprobL,
    integral_id_uniformMeasure_sub_add μ hσ,
    integral_id_gaussianReal,
    integral_id_laplaceMeasure hσ μ,
    cdf_uniformMeasure_sub_add_self μ hσ,
    cdf_gaussianReal_pi_half_sq_self μ hσ,
    cdf_laplaceMeasure_self μ hσ,
    quantile_uniformMeasure_sub_add_half μ hσ,
    quantile_gaussianReal_pi_half_sq_half μ σ,
    quantile_laplaceMeasure_half μ hσ,
    integral_id_cond_Ioi_uniformMeasure_sub_add μ hσ,
    integral_id_cond_Ioi_gaussianReal_pi_half_sq μ hσ,
    integral_id_cond_Ioi_laplaceMeasure_self μ hσ,
    integral_sub_cond_Ioi_uniformMeasure_sub_add μ hσ,
    integral_sub_cond_Ioi_gaussianReal_pi_half_sq μ hσ,
    integral_sub_cond_Ioi_laplaceMeasure_self μ hσ,
    hUG, hUL, hGL⟩

end Papers.arxiv_2205_06694
