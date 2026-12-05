module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2209_11139.LogRatioCriterion
public import TauCeti.Probability.Distributions.SkewNormal.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Density

/-!
# True Skewness of the Skew-Normal Distribution

This module formalizes the true-skewness trichotomy of `TauCeti.Probability.skewNormalMeasure m s α`
(`s > 0`) from `arXiv:2209.11139v1` under standard Lean axioms: Sampford's upper bound
$M(x) < 4 / (\sqrt{x^2 + 8} + 3x)$ ($x > -1$) on `ProbabilityTheory.millsRatio`, strict positivity
$\psi'''(x) > 0$ of the third derivative of $\psi(x) = \log(\sqrt{2\pi}\,\Phi(x))$
(`logScaledGaussianCDF`), moment domain $[1, \infty)$, unique global mode `skewNormalMode m s α`,
unique median, true positive skewness for $\alpha > 0$, true negative skewness for $\alpha < 0$, and
symmetry (with constant $p$-means $m$ and true non-negative skewness) for $\alpha = 0$.

## Main declarations

* `millsRatio_lt_four_div_sqrt_add_three_mul`: Sampford's bound for $x > -1$.
* `logScaledGaussianCDF`, `deriv3_logScaledGaussianCDF_pos`,
  `strictMono_deriv2_logScaledGaussianCDF`.
* `pMeanDomain_skewNormalMeasure`, `skewNormalMode`, `isUniqueMode_skewNormalPDFReal`,
  `hasUniqueMedian_skewNormalMeasure`.
* `isTrulyPositivelySkewed_skewNormalMeasure_of_pos`,
  `isTrulyNegativelySkewed_skewNormalMeasure_of_neg`, `isSymmetricMeasure_skewNormalMeasure_zero`,
  `pMean_skewNormalMeasure_zero`, `isTrulyNonnegativelySkewed_skewNormalMeasure_zero`,
  `isTrulyPositivelySkewed_skewNormalMeasure_iff`, `isTrulyNegativelySkewed_skewNormalMeasure_iff`.

## Source correspondence & errata

`SkewnessJournalARXIV.tex`, Sections 2.2 and 3.3. No source discrepancies in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

open TauCeti.Probability

/-! ### 1. Sampford's upper bound on Mills' ratio -/

private lemma sampfordDenom_pos {x : ℝ} (hx : -1 < x) :
    0 < Real.sqrt (x ^ 2 + 8) + 3 * x := by
  have hs_pos : 0 < Real.sqrt (x ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : Real.sqrt (x ^ 2 + 8) ^ 2 = x ^ 2 + 8 := Real.sq_sqrt (by positivity)
  by_contra hle; push Not at hle
  nlinarith [mul_pos (by linarith : 0 < x + 1) (by linarith : 0 < 1 - x)]

private lemma hasDerivAt_sqrt_sq_add_eight (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8)) (x / Real.sqrt (x ^ 2 + 8)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 8) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (8 : ℝ)
  exact (h1.sqrt (by positivity)).congr_deriv
    (mul_div_mul_left x (Real.sqrt (x ^ 2 + 8)) two_ne_zero)

private lemma hasDerivAt_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).fun_neg.div_const (2 : ℝ)).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

private def sampfordDiff (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / 2) * (4 / (Real.sqrt (x ^ 2 + 8) + 3 * x) - millsRatio x)

private lemma hasDerivAt_sampfordDiff {x : ℝ} (hx : -1 < x) :
    HasDerivAt sampfordDiff
      (Real.exp (-x ^ 2 / 2) *
        (2 * (x * (x ^ 2 + 6) - (x ^ 2 + 2) * Real.sqrt (x ^ 2 + 8)) /
          (Real.sqrt (x ^ 2 + 8) * (Real.sqrt (x ^ 2 + 8) + 3 * x) ^ 2))) x := by
  set s : ℝ := Real.sqrt (x ^ 2 + 8)
  set d : ℝ := s + 3 * x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = x ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hd_pos : 0 < d := sampfordDenom_pos hx
  have hs_def : Real.sqrt (x ^ 2 + 8) = s := rfl
  have hd_def : s + 3 * x = d := rfl
  have hd_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 8) + 3 * t)
      ((x + 3 * s) / s) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
    refine ((hasDerivAt_sqrt_sq_add_eight x).fun_add hlin).congr_deriv ?_
    simp only [hs_def]; field_simp [hs_pos.ne']
  have hg_deriv : HasDerivAt (fun t : ℝ ↦ 4 / (Real.sqrt (t ^ 2 + 8) + 3 * t))
      (-4 * (x + 3 * s) / (s * d ^ 2)) x := by
    have hinv := (hd_deriv.fun_inv hd_pos.ne').const_mul (4 : ℝ)
    have heq : (fun t : ℝ ↦ 4 * (Real.sqrt (t ^ 2 + 8) + 3 * t)⁻¹) =
        fun t : ℝ ↦ 4 / (Real.sqrt (t ^ 2 + 8) + 3 * t) := funext fun _ ↦ div_eq_mul_inv _ _
    refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall
      (congr_fun heq))).congr_deriv ?_
    simp only [hs_def, hd_def]; field_simp [hs_pos.ne', hd_pos.ne']
  refine ((hasDerivAt_exp_neg_sq_div_two x).fun_mul
    (hg_deriv.fun_sub (hasDerivAt_millsRatio x))).congr_deriv ?_
  simp only [hs_def, hd_def]; field_simp [hs_pos.ne', hd_pos.ne']
  rw [← hd_def]; linear_combination (s + 2 * x) * hs_sq

private lemma sampfordDiff_deriv_neg {x : ℝ} (hx : -1 < x) : deriv sampfordDiff x < 0 := by
  rw [(hasDerivAt_sampfordDiff hx).deriv]
  set s : ℝ := Real.sqrt (x ^ 2 + 8)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = x ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hd_pos : 0 < s + 3 * x := sampfordDenom_pos hx
  have hnum_neg : x * (x ^ 2 + 6) < (x ^ 2 + 2) * s := by
    rcases le_or_gt x 0 with hx0 | hx0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity : 0 ≤ x ^ 2 + 6),
        show 0 < (x ^ 2 + 2) * s by positivity]
    · have hdiff : ((x ^ 2 + 2) * s) ^ 2 - (x * (x ^ 2 + 6)) ^ 2 = 32 := by
        linear_combination (x ^ 2 + 2) ^ 2 * hs_sq
      nlinarith [show 0 < (x ^ 2 + 2) * s + x * (x ^ 2 + 6) by positivity]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (by linarith) (by positivity))

private lemma tendsto_sampfordDiff_atTop : Tendsto sampfordDiff atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atTop_atBot.mpr fun b ↦ ⟨max 2 (-2 * b), fun x hx ↦ by
      nlinarith [le_max_left 2 (-2 * b), le_max_right 2 (-2 * b)]⟩)
  have hg_lim : Tendsto (fun x : ℝ ↦ 4 / (Real.sqrt (x ^ 2 + 8) + 3 * x)) atTop (𝓝 0) := by
    have hinv_lim : Tendsto (fun x : ℝ ↦ 4 / (3 * x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (4 / 3 : ℝ) * x⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (4 / 3 : ℝ)
      exact h0.congr fun x ↦ by ring
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ by positivity)
      (eventually_gt_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_) hinv_lim
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < x ^ 2 + 8)]
  have h1 : Tendsto (fun x : ℝ ↦
      Real.exp (-x ^ 2 / 2) * (4 / (Real.sqrt (x ^ 2 + 8) + 3 * x))) atTop (𝓝 0) := by
    simpa using hexp_lim.mul hg_lim
  have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * millsRatio x) atTop (𝓝 0) := by
    rw [show (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * millsRatio x) =
        fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * gaussianQ x by
      ext x; rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal x, gaussianPDFReal_zero_one x,
        show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']]
    simpa using tendsto_gaussianQ_atTop.const_mul (Real.sqrt (2 * Real.pi))
  have hsub : Tendsto (fun x : ℝ ↦
      Real.exp (-x ^ 2 / 2) * (4 / (Real.sqrt (x ^ 2 + 8) + 3 * x)) -
        Real.exp (-x ^ 2 / 2) * millsRatio x) atTop (𝓝 0) := by simpa using h1.sub h2
  exact hsub.congr fun x ↦ by dsimp [sampfordDiff]; ring

/-- Sampford's upper bound on the standard Gaussian Mills' ratio:
$M(x) < \frac{4}{\sqrt{x^2 + 8} + 3x}$ for every $x > -1$. -/
theorem millsRatio_lt_four_div_sqrt_add_three_mul {x : ℝ} (hx : -1 < x) :
    millsRatio x < 4 / (Real.sqrt (x ^ 2 + 8) + 3 * x) := by
  have hdiff_on : DifferentiableOn ℝ sampfordDiff (Ioi (-1)) := fun z hz ↦
    (hasDerivAt_sampfordDiff hz).differentiableAt.differentiableWithinAt
  have hanti : StrictAntiOn sampfordDiff (Ioi (-1)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (-1)) hdiff_on.continuousOn fun z hz ↦ ?_
    rw [interior_Ioi] at hz; exact sampfordDiff_deriv_neg hz
  have hy_mem : x + 1 ∈ Ioi (-1) := mem_Ioi.mpr (by linarith)
  have hdy_nonneg : 0 ≤ sampfordDiff (x + 1) := by
    refine le_of_tendsto tendsto_sampfordDiff_atTop ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with z hzy
    exact (eq_or_lt_of_le hzy).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      (hanti hy_mem (hy_mem.trans hlt) hlt).le
  have hdx_pos : 0 < sampfordDiff x := lt_of_le_of_lt hdy_nonneg (hanti hx hy_mem (lt_add_one x))
  linarith [(mul_pos_iff_of_pos_left (Real.exp_pos (-x ^ 2 / 2))).mp hdx_pos]

/-! ### 2. Positivity of $\psi'''(x)$ for the log-scaled Gaussian distribution function -/

/-- The log-scaled standard Gaussian distribution function
$\psi(x) = \log\bigl(\sqrt{2\pi}\,\Phi(x)\bigr)$. -/
def logScaledGaussianCDF (x : ℝ) : ℝ :=
  Real.log (Real.sqrt (2 * Real.pi) * cdf (gaussianReal 0 1) x)

/-- Defining formula for `logScaledGaussianCDF`. -/
theorem logScaledGaussianCDF_def (x : ℝ) :
    logScaledGaussianCDF x = Real.log (Real.sqrt (2 * Real.pi) * cdf (gaussianReal 0 1) x) := by
  rfl

private lemma logScaledGaussianCDF_eq (x : ℝ) :
    logScaledGaussianCDF x = -x ^ 2 / 2 + Real.log (millsRatio (-x)) := by
  have h1 : Real.sqrt (2 * Real.pi) * cdf (gaussianReal 0 1) x =
      Real.exp (-x ^ 2 / 2) * millsRatio (-x) := by
    have hq : cdf (gaussianReal 0 1) x = gaussianQ (-x) := by
      simpa using (gaussianQ_eq_cdf_neg (-x)).symm
    rw [hq, gaussianQ_eq_millsRatio_mul_gaussianPDFReal (-x), gaussianPDFReal_zero_one (-x),
      show -((-x) ^ 2 / 2) = -x ^ 2 / 2 by ring]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  rw [logScaledGaussianCDF_def, h1,
    Real.log_mul (Real.exp_pos _).ne' (millsRatio_ne_zero _), Real.log_exp]

private lemma hasDerivAt_millsRatio_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ millsRatio (-t)) (x * millsRatio (-x) + 1) x :=
  ((hasDerivAt_millsRatio (-x)).comp x (hasDerivAt_id x).fun_neg).congr_deriv (by ring)

private lemma hasDerivAt_inv_millsRatio_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (millsRatio (-t))⁻¹)
      (-(millsRatio (-x))⁻¹ * (x + (millsRatio (-x))⁻¹)) x := by
  refine ((hasDerivAt_millsRatio_neg x).fun_inv (millsRatio_ne_zero (-x))).congr_deriv ?_
  field_simp [millsRatio_ne_zero (-x)]

/-- First derivative of `logScaledGaussianCDF`: $\psi'(x) = M(-x)^{-1}$. -/
theorem hasDerivAt_logScaledGaussianCDF (x : ℝ) :
    HasDerivAt logScaledGaussianCDF (millsRatio (-x))⁻¹ x := by
  rw [funext logScaledGaussianCDF_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).fun_neg.div_const (2 : ℝ)).congr_deriv (by ring)
  refine (h1.fun_add ((hasDerivAt_millsRatio_neg x).log (millsRatio_ne_zero (-x)))).congr_deriv ?_
  field_simp [millsRatio_ne_zero (-x)]; ring

/-- Second derivative of `logScaledGaussianCDF`:
$\psi''(x) = -M(-x)^{-1}\bigl(x + M(-x)^{-1}\bigr)$. -/
theorem hasDerivAt_deriv_logScaledGaussianCDF (x : ℝ) :
    HasDerivAt (deriv logScaledGaussianCDF)
      (-(millsRatio (-x))⁻¹ * (x + (millsRatio (-x))⁻¹)) x := by
  rw [show deriv logScaledGaussianCDF = fun t : ℝ ↦ (millsRatio (-t))⁻¹ from
    funext fun t ↦ (hasDerivAt_logScaledGaussianCDF t).deriv]
  exact hasDerivAt_inv_millsRatio_neg x

/-- Third derivative formula for `logScaledGaussianCDF`:
$\psi'''(x) = M(-x)^{-3}\bigl((x^2 - 1) M(-x)^2 + 3x M(-x) + 2\bigr)$. -/
theorem hasDerivAt_deriv2_logScaledGaussianCDF (x : ℝ) :
    HasDerivAt (deriv (deriv logScaledGaussianCDF))
      ((millsRatio (-x))⁻¹ ^ 3 *
        ((x ^ 2 - 1) * millsRatio (-x) ^ 2 + 3 * x * millsRatio (-x) + 2)) x := by
  rw [show deriv (deriv logScaledGaussianCDF) =
      fun t : ℝ ↦ -(millsRatio (-t))⁻¹ * (t + (millsRatio (-t))⁻¹) from
    funext fun t ↦ (hasDerivAt_deriv_logScaledGaussianCDF t).deriv]
  have hh := hasDerivAt_inv_millsRatio_neg x
  refine (hh.fun_neg.fun_mul ((hasDerivAt_id x).fun_add hh)).congr_deriv ?_
  dsimp only [id_eq]; field_simp [millsRatio_ne_zero (-x)]; ring

/-- Everywhere positivity of the third logarithmic derivative $\psi'''(x) > 0$ of the scaled
standard Gaussian distribution function. -/
theorem deriv3_logScaledGaussianCDF_pos (x : ℝ) :
    0 < deriv (deriv (deriv logScaledGaussianCDF)) x := by
  rw [(hasDerivAt_deriv2_logScaledGaussianCDF x).deriv]
  set u : ℝ := millsRatio (-x)
  have hu_pos : 0 < u := millsRatio_pos (-x)
  refine mul_pos (pow_pos (inv_pos.mpr hu_pos) 3) ?_
  rcases le_or_gt 1 x with hx1 | hx1
  · linarith [mul_nonneg (by nlinarith : 0 ≤ x ^ 2 - 1) (sq_nonneg u),
      show 0 < 3 * x * u + 2 by positivity]
  · set s : ℝ := Real.sqrt (x ^ 2 + 8)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_sq : s ^ 2 = x ^ 2 + 8 := Real.sq_sqrt (by positivity)
    have hnx : -1 < -x := by linarith
    have hd_pos : 0 < s - 3 * x := by
      simpa [show (-x) ^ 2 = x ^ 2 by ring, sub_eq_add_neg, mul_neg] using sampfordDenom_pos hnx
    have hub : u < 4 / (s - 3 * x) := by
      simpa [u, show (-x) ^ 2 = x ^ 2 by ring, sub_eq_add_neg, mul_neg] using
        millsRatio_lt_four_div_sqrt_add_three_mul hnx
    have hfac1 : 0 < 4 - (s - 3 * x) * u := by linarith [(lt_div_iff₀' hd_pos).mp hub]
    have hfac2 : 0 < 4 + (s + 3 * x) * u := by linarith [show 0 < 2 * s * u by positivity]
    have hid : 8 * ((x ^ 2 - 1) * u ^ 2 + 3 * x * u + 2) =
        (4 - (s - 3 * x) * u) * (4 + (s + 3 * x) * u) := by linear_combination u ^ 2 * hs_sq
    linarith [hid ▸ mul_pos hfac1 hfac2]

/-- The second derivative $\psi''$ of `logScaledGaussianCDF` is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_deriv2_logScaledGaussianCDF :
    StrictMono (deriv (deriv logScaledGaussianCDF)) :=
  have : Differentiable ℝ (deriv (deriv logScaledGaussianCDF)) := fun x ↦
    (hasDerivAt_deriv2_logScaledGaussianCDF x).differentiableAt
  strictMono_of_deriv_pos deriv3_logScaledGaussianCDF_pos

/-! ### 3. Moment domain, unique median, and unique global mode -/

private lemma skewNormalMeasure_eq_withDensity_ofReal (m s α : ℝ) :
    skewNormalMeasure m s α =
      volume.withDensity fun x ↦ ENNReal.ofReal (skewNormalPDFReal m s α x) := by
  rw [skewNormalMeasure_eq_withDensity]; congr 1; ext x; exact skewNormalPDF_eq_ofReal m s α x

private lemma map_affine_std_skewNormalMeasure {s : ℝ} (hs : 0 < s) (m α : ℝ) :
    (skewNormalMeasure 0 1 α).map (fun x ↦ s * x + m) = skewNormalMeasure m s α := by
  rw [show (fun x : ℝ ↦ s * x + m) = fun x ↦ m + s * x by ext x; ring,
    map_affine_skewNormalMeasure 0 1 α hs.ne']
  simp [abs_of_pos hs, sign_pos hs]

private lemma integrable_rpow_gaussianReal_std {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun x : ℝ ↦ |x| ^ r) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (r * x) + Real.exp ((-r) * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal r).add (integrable_exp_mul_gaussianReal (-r))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r)]
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_lt_of_le hr with hr0 | hrpos
    · rw [← hr0, Real.rpow_zero, mul_zero, mul_zero, Real.exp_zero]; norm_num
    · rw [abs_zero, Real.zero_rpow hrpos.ne']; positivity
  · have hxpos : 0 < |x| := abs_pos.mpr hx
    rw [Real.rpow_def_of_pos hxpos]
    have hexp_le : Real.exp (Real.log |x| * r) ≤ Real.exp (r * |x|) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.log_le_sub_one_of_pos hxpos])
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hexp_le ⊢; linarith [Real.exp_pos ((-r) * x)]
    · rw [abs_of_neg hx0] at hexp_le ⊢
      rw [show r * -x = (-r) * x by ring] at hexp_le; linarith [Real.exp_pos (r * x)]

/-- Every skew-normal probability measure (`s > 0`) has moment domain
$\mathcal{D}_\mu = [1, \infty)$. -/
theorem pMeanDomain_skewNormalMeasure {m s : ℝ} (hs : 0 < s) (α : ℝ) :
    pMeanDomain (skewNormalMeasure m s α) = Ici 1 := by
  have : IsProbabilityMeasure (skewNormalMeasure 0 1 α) :=
    isProbabilityMeasure_skewNormalMeasure zero_lt_one 0 α
  rw [← map_affine_std_skewNormalMeasure hs m α, pMeanDomain_map_affine hs.ne']
  ext p; rw [mem_pMeanDomain_iff, mem_Ici]
  refine and_iff_left_of_imp fun hp1 ↦ ?_
  have hg_vol : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x • |x| ^ (p - 1)) volume :=
    (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul (μ := 0) (v := 1) one_ne_zero).mp
      (integrable_rpow_gaussianReal_std (sub_nonneg.mpr hp1))
  have hdom : Integrable (fun x : ℝ ↦ 2 * (gaussianPDFReal 0 1 x * |x| ^ (p - 1))) volume := by
    simpa only [smul_eq_mul] using hg_vol.const_mul (2 : ℝ)
  rw [skewNormalMeasure_eq_withDensity_ofReal 0 1 α,
    integrable_withDensity_ofReal_iff (measurable_skewNormalPDFReal 0 1 α).aemeasurable
      (ae_of_all _ (skewNormalPDFReal_nonneg 0 1 α))]
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hf_nn := skewNormalPDFReal_nonneg 0 1 α x
  have hrp_nn : 0 ≤ |x| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg x) _
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg hf_nn hrp_nn)]
  have hf_le : skewNormalPDFReal 0 1 α x ≤ 2 * gaussianPDFReal 0 1 x := by
    rw [skewNormalPDFReal_of_pos zero_lt_one]; simp only [div_one, sub_zero]
    nlinarith [(cdf_gaussianReal_lt_one 0 one_ne_zero (α * x)).le, gaussianPDFReal_nonneg 0 1 x]
  nlinarith

/-- Every skew-normal probability measure (`s > 0`) has a uniquely defined median equal to
`pMean (skewNormalMeasure m s α) 1`. -/
theorem hasUniqueMedian_skewNormalMeasure {m s : ℝ} (hs : 0 < s) (α : ℝ) :
    HasUniqueMedian (skewNormalMeasure m s α) (pMean (skewNormalMeasure m s α) 1) := by
  have : IsProbabilityMeasure (skewNormalMeasure m s α) :=
    isProbabilityMeasure_skewNormalMeasure hs m α
  obtain ⟨q, hq⟩ := hasUniqueMedian_of_withDensity_pos_univ
    (skewNormalMeasure_eq_withDensity_ofReal m s α)
    (measurable_skewNormalPDFReal m s α).aemeasurable (skewNormalPDFReal_pos hs m α)
  rwa [pMean_one_eq_of_hasUniqueMedian hq]

private def stdScore (α x : ℝ) : ℝ := -x + α * (millsRatio (-α * x))⁻¹

private lemma continuous_stdScore (α : ℝ) : Continuous (stdScore α) :=
  continuous_id.neg.add (continuous_const.mul
    ((continuous_millsRatio.comp (continuous_const.mul continuous_id)).inv₀
      fun _ ↦ millsRatio_ne_zero _))

private lemma strictAnti_inv_millsRatio_neg : StrictAnti (fun u : ℝ ↦ (millsRatio (-u))⁻¹) :=
  fun _ _ hu ↦ (inv_lt_inv₀ (millsRatio_pos _) (millsRatio_pos _)).mpr
    (strictAnti_millsRatio (neg_lt_neg hu))

private lemma strictAnti_stdScore (α : ℝ) : StrictAnti (stdScore α) := fun x₁ x₂ hx ↦ by
  dsimp [stdScore]
  have hterm : α * (millsRatio (-α * x₂))⁻¹ ≤ α * (millsRatio (-α * x₁))⁻¹ := by
    simp only [neg_mul]
    rcases lt_trichotomy α 0 with hα | rfl | hα
    · nlinarith [strictAnti_inv_millsRatio_neg (mul_lt_mul_of_neg_left hx hα)]
    · simp
    · nlinarith [strictAnti_inv_millsRatio_neg (mul_lt_mul_of_pos_left hx hα)]
  linarith

private lemma exists_stdScore_eq_zero_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    ∃ x : ℝ, stdScore α x = 0 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact ⟨0, by simp [stdScore]⟩
  · set b : ℝ := α * (millsRatio 0)⁻¹
    have hb : 0 < b := mul_pos hα_pos (inv_pos.mpr (millsRatio_pos 0))
    have h0 : 0 ≤ stdScore α 0 := by dsimp [stdScore]; rw [mul_zero, neg_zero]; linarith
    have h1 : stdScore α b ≤ 0 := by
      dsimp [stdScore]
      have hlt := strictAnti_inv_millsRatio_neg (mul_pos hα_pos hb)
      simp only [neg_zero] at hlt
      linarith [show α * (millsRatio (-α * b))⁻¹ < α * (millsRatio 0)⁻¹ by
        simpa only [neg_mul] using mul_lt_mul_of_pos_left hlt hα_pos]
    obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc' hb.le (continuous_stdScore α).continuousOn
      ⟨h1, h0⟩
    exact ⟨x₀, hx₀⟩

private lemma existsUnique_stdScore_eq_zero (α : ℝ) : ∃! x : ℝ, stdScore α x = 0 := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h₁ h₂ ↦
    (strictAnti_stdScore α).injective (h₁.trans h₂.symm)
  rcases le_or_gt 0 α with hα | hα
  · exact exists_stdScore_eq_zero_of_nonneg hα
  · obtain ⟨x₀, hx₀⟩ := exists_stdScore_eq_zero_of_nonneg (neg_nonneg.mpr hα.le)
    refine ⟨-x₀, ?_⟩; dsimp [stdScore] at hx₀ ⊢
    rw [show -α * -x₀ = α * x₀ by ring]; rw [show - -α * x₀ = α * x₀ by ring] at hx₀; linarith

private def stdSkewNormalMode (α : ℝ) : ℝ := (existsUnique_stdScore_eq_zero α).choose

private lemma stdScore_stdSkewNormalMode (α : ℝ) : stdScore α (stdSkewNormalMode α) = 0 :=
  (existsUnique_stdScore_eq_zero α).choose_spec.1

private lemma stdSkewNormalMode_eq_iff {α x : ℝ} :
    stdSkewNormalMode α = x ↔ stdScore α x = 0 :=
  ⟨fun h ↦ h ▸ stdScore_stdSkewNormalMode α,
    fun hx ↦ ((existsUnique_stdScore_eq_zero α).choose_spec.2 x hx).symm⟩

/-- Unique global mode $\nu_0(m, s, \alpha) = m + s\,\nu_0(0, 1, \alpha)$ of the skew-normal
density, where $\nu_0(0, 1, \alpha)$ solves $-x + \alpha\,M(-\alpha x)^{-1} = 0$. -/
def skewNormalMode (m s α : ℝ) : ℝ := m + s * stdSkewNormalMode α

/-- Affine representation of `skewNormalMode` in terms of `skewNormalMode 0 1 α`. -/
theorem skewNormalMode_eq_add_mul (m s α : ℝ) :
    skewNormalMode m s α = m + s * skewNormalMode 0 1 α := by dsimp [skewNormalMode]; ring

/-- Critical-point equation satisfied by the standard skew-normal mode `skewNormalMode 0 1 α`. -/
theorem skewNormalMode_std_spec (α : ℝ) :
    -skewNormalMode 0 1 α + α * (millsRatio (-α * skewNormalMode 0 1 α))⁻¹ = 0 := by
  rw [show skewNormalMode 0 1 α = stdSkewNormalMode α by dsimp [skewNormalMode]; ring]
  exact stdScore_stdSkewNormalMode α

/-- Order characterization of `skewNormalMode 0 1 α < x` via the log-density derivative sign. -/
theorem skewNormalMode_std_lt_iff {α x : ℝ} :
    skewNormalMode 0 1 α < x ↔ -x + α * (millsRatio (-α * x))⁻¹ < 0 := by
  rw [show skewNormalMode 0 1 α = stdSkewNormalMode α by dsimp [skewNormalMode]; ring]
  change stdSkewNormalMode α < x ↔ stdScore α x < 0
  rw [← stdScore_stdSkewNormalMode α]; exact ((strictAnti_stdScore α).lt_iff_gt).symm

/-- At shape parameter $\alpha = 0$, the skew-normal mode equals the location parameter $m$. -/
@[simp]
theorem skewNormalMode_zero_shape (m s : ℝ) : skewNormalMode m s 0 = m := by
  simp [skewNormalMode, stdSkewNormalMode_eq_iff.mpr (by simp [stdScore] : stdScore 0 0 = 0)]

/-- Reflection equivariance of the skew-normal mode under $(m, \alpha) \mapsto (-m, -\alpha)$. -/
@[simp]
theorem skewNormalMode_neg (m s α : ℝ) :
    skewNormalMode (-m) s (-α) = -skewNormalMode m s α := by
  have hneg : stdSkewNormalMode (-α) = -stdSkewNormalMode α := by
    rw [stdSkewNormalMode_eq_iff]; have hspec := stdScore_stdSkewNormalMode α
    dsimp [stdScore] at hspec ⊢
    rw [show - -α * -stdSkewNormalMode α = -α * stdSkewNormalMode α by ring]; linarith
  dsimp [skewNormalMode]; rw [hneg]; ring

private lemma skewNormalPDFReal_std_eq_const_mul_exp (α x : ℝ) :
    skewNormalPDFReal 0 1 α x =
      (2 * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        Real.exp (-x ^ 2 / 2 + logScaledGaussianCDF (α * x)) := by
  rw [skewNormalPDFReal_of_pos zero_lt_one, gaussianPDFReal_zero_one]; simp only [div_one, sub_zero]
  have hrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp_log : Real.exp (logScaledGaussianCDF (α * x)) =
      Real.sqrt (2 * Real.pi) * cdf (gaussianReal 0 1) (α * x) :=
    Real.exp_log (mul_pos hrt_pos (cdf_gaussianReal_pos 0 one_ne_zero (α * x)))
  rw [Real.exp_add, hexp_log, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]; field_simp [hrt_pos.ne']

/-- For every $s > 0$ and $m, \alpha \in \mathbb{R}$, `skewNormalMode m s α` is the unique global
mode of `skewNormalPDFReal m s α` on $\mathbb{R}$. -/
theorem isUniqueMode_skewNormalPDFReal {m s : ℝ} (hs : 0 < s) (α : ℝ) :
    IsUniqueMode (skewNormalPDFReal m s α) univ (skewNormalMode m s α) := by
  have hstd : ∀ y : ℝ, y ≠ stdSkewNormalMode α →
      skewNormalPDFReal 0 1 α y < skewNormalPDFReal 0 1 α (stdSkewNormalMode α) := by
    intro y hy
    set ν₀ : ℝ := stdSkewNormalMode α
    set L : ℝ → ℝ := fun t ↦ -t ^ 2 / 2 + logScaledGaussianCDF (α * t)
    have hL_deriv : ∀ t : ℝ, HasDerivAt L (stdScore α t) t := fun t ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-t) t :=
        ((hasDerivAt_pow 2 t).fun_neg.div_const (2 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u ↦ logScaledGaussianCDF (α * u))
          (α * (millsRatio (-α * t))⁻¹) t :=
        ((hasDerivAt_logScaledGaussianCDF (α * t)).comp t
          ((hasDerivAt_id t).const_mul α)).congr_deriv (by rw [neg_mul]; ring)
      exact h1.fun_add h2
    have hL_cont : Continuous L :=
      continuous_iff_continuousAt.mpr fun t ↦ (hL_deriv t).continuousAt
    have hL_lt : L y < L ν₀ := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · refine strictMonoOn_of_deriv_pos (convex_Iic ν₀) hL_cont.continuousOn (fun t ht ↦ ?_)
          hlt.le le_rfl hlt
        rw [interior_Iic, mem_Iio] at ht
        rw [(hL_deriv t).deriv, ← stdScore_stdSkewNormalMode α]; exact strictAnti_stdScore α ht
      · refine strictAntiOn_of_deriv_neg (convex_Ici ν₀) hL_cont.continuousOn (fun t ht ↦ ?_)
          le_rfl hgt.le hgt
        rw [interior_Ici, mem_Ioi] at ht
        rw [(hL_deriv t).deriv, ← stdScore_stdSkewNormalMode α]; exact strictAnti_stdScore α ht
    rw [skewNormalPDFReal_std_eq_const_mul_exp α y, skewNormalPDFReal_std_eq_const_mul_exp α ν₀]
    have hc_pos : 0 < 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
      have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      positivity
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hL_lt) hc_pos
  rw [isUniqueMode_iff]; refine ⟨mem_univ _, fun x _ hx ↦ ?_⟩
  have hscale : ∀ z : ℝ, skewNormalPDFReal m s α z =
      s⁻¹ * skewNormalPDFReal 0 1 α ((z - m) / s) := fun z ↦ by
    rw [skewNormalPDFReal_of_pos hs, skewNormalPDFReal_of_pos zero_lt_one]
    simp only [div_one, sub_zero]; ring
  rw [hscale x, hscale (skewNormalMode m s α),
    show (skewNormalMode m s α - m) / s = stdSkewNormalMode α by
      dsimp [skewNormalMode]; field_simp [hs.ne']; ring]
  exact mul_lt_mul_of_pos_left (hstd _ fun h ↦ hx (by
    dsimp [skewNormalMode]; rw [← h]; field_simp [hs.ne']; ring)) (inv_pos.mpr hs)

/-! ### 4. Log-ratio concavity and true skewness trichotomy -/

private lemma stdLogRatio_eq (α ν x : ℝ) :
    Real.log (skewNormalPDFReal 0 1 α (ν - x) / skewNormalPDFReal 0 1 α (ν + x)) =
      2 * ν * x + logScaledGaussianCDF (α * (ν - x)) - logScaledGaussianCDF (α * (ν + x)) := by
  rw [skewNormalPDFReal_std_eq_const_mul_exp α (ν - x),
    skewNormalPDFReal_std_eq_const_mul_exp α (ν + x)]
  have hc_ne : 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 := by
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [mul_div_mul_left _ _ hc_ne, ← Real.exp_sub, Real.log_exp]; ring

private lemma hasDerivAt_comp_sub_mul {g : ℝ → ℝ} {d : ℝ} (α ν x : ℝ)
    (hg : HasDerivAt g d (α * (ν - x))) :
    HasDerivAt (fun y ↦ g (α * (ν - y))) (-(α * d)) x :=
  (hg.comp x (((hasDerivAt_const x ν).fun_sub (hasDerivAt_id x)).const_mul α)).congr_deriv (by ring)

private lemma hasDerivAt_comp_add_mul {g : ℝ → ℝ} {d : ℝ} (α ν x : ℝ)
    (hg : HasDerivAt g d (α * (ν + x))) :
    HasDerivAt (fun y ↦ g (α * (ν + y))) (α * d) x :=
  (hg.comp x (((hasDerivAt_const x ν).fun_add (hasDerivAt_id x)).const_mul α)).congr_deriv (by ring)

private lemma hasDerivAt_stdLogRatio (α ν x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (skewNormalPDFReal 0 1 α (ν - y) /
        skewNormalPDFReal 0 1 α (ν + y)))
      (2 * ν - α * deriv logScaledGaussianCDF (α * (ν - x)) -
        α * deriv logScaledGaussianCDF (α * (ν + x))) x := by
  rw [funext (stdLogRatio_eq α ν)]
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * ν * y) (2 * ν) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * ν)
  have h2 := hasDerivAt_comp_sub_mul α ν x
    (hasDerivAt_logScaledGaussianCDF (α * (ν - x))).differentiableAt.hasDerivAt
  have h3 := hasDerivAt_comp_add_mul α ν x
    (hasDerivAt_logScaledGaussianCDF (α * (ν + x))).differentiableAt.hasDerivAt
  exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by ring)

private lemma hasDerivAt_deriv_stdLogRatio (α ν x : ℝ) :
    HasDerivAt (deriv (fun y ↦ Real.log (skewNormalPDFReal 0 1 α (ν - y) /
        skewNormalPDFReal 0 1 α (ν + y))))
      (α ^ 2 * deriv (deriv logScaledGaussianCDF) (α * (ν - x)) -
        α ^ 2 * deriv (deriv logScaledGaussianCDF) (α * (ν + x))) x := by
  rw [show deriv (fun y ↦ Real.log (skewNormalPDFReal 0 1 α (ν - y) /
        skewNormalPDFReal 0 1 α (ν + y))) =
      fun y ↦ 2 * ν - α * deriv logScaledGaussianCDF (α * (ν - y)) -
        α * deriv logScaledGaussianCDF (α * (ν + y)) from
    funext fun y ↦ (hasDerivAt_stdLogRatio α ν y).deriv]
  have h1 : HasDerivAt (fun _ : ℝ ↦ 2 * ν) 0 x := hasDerivAt_const x (2 * ν)
  have h2 := (hasDerivAt_comp_sub_mul α ν x
    (hasDerivAt_deriv_logScaledGaussianCDF (α * (ν - x))).differentiableAt.hasDerivAt).const_mul α
  have h3 := (hasDerivAt_comp_add_mul α ν x
    (hasDerivAt_deriv_logScaledGaussianCDF (α * (ν + x))).differentiableAt.hasDerivAt).const_mul α
  exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by ring)

private lemma stdLogRatio_deriv_zero_pos_iff {α ν : ℝ} :
    0 < deriv (fun y ↦ Real.log (skewNormalPDFReal 0 1 α (ν - y) /
        skewNormalPDFReal 0 1 α (ν + y))) 0 ↔ skewNormalMode 0 1 α < ν := by
  rw [(hasDerivAt_stdLogRatio α ν 0).deriv, sub_zero, add_zero,
    (hasDerivAt_logScaledGaussianCDF (α * ν)).deriv, skewNormalMode_std_lt_iff,
    show -(α * ν) = -α * ν by ring]
  constructor <;> intro h <;> linarith

private lemma exists_stdLogRatio_deriv_neg {α : ℝ} (hα : 0 < α) (ν : ℝ) :
    ∃ x₁ > 0, deriv (fun y ↦ Real.log (skewNormalPDFReal 0 1 α (ν - y) /
        skewNormalPDFReal 0 1 α (ν + y))) x₁ < 0 := by
  set x₁ : ℝ := max 1 (ν + (max 0 (2 * ν) + 1) / α ^ 2)
  refine ⟨x₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  rw [(hasDerivAt_stdLogRatio α ν x₁).deriv,
    (hasDerivAt_logScaledGaussianCDF (α * (ν - x₁))).deriv,
    (hasDerivAt_logScaledGaussianCDF (α * (ν + x₁))).deriv]
  set t : ℝ := α * (x₁ - ν)
  have hx₁_ge : (max 0 (2 * ν) + 1) / α ^ 2 ≤ x₁ - ν := by
    linarith [le_max_right 1 (ν + (max 0 (2 * ν) + 1) / α ^ 2)]
  have ht_ge : (max 0 (2 * ν) + 1) / α ≤ t :=
    calc (max 0 (2 * ν) + 1) / α = α * ((max 0 (2 * ν) + 1) / α ^ 2) := by field_simp [hα.ne']
      _ ≤ α * (x₁ - ν) := mul_le_mul_of_nonneg_left hx₁_ge hα.le
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have ht_lt_inv : t < (millsRatio t)⁻¹ :=
    (lt_inv_comm₀ (millsRatio_pos t) ht_pos).mp (millsRatio_lt_inv ht_pos)
  have hterm1 : 2 * ν + 1 < α * (millsRatio (-(α * (ν - x₁))))⁻¹ := by
    rw [show -(α * (ν - x₁)) = t by dsimp [t]; ring]
    have h1 : max 0 (2 * ν) + 1 ≤ α * t := by
      simpa [mul_div_cancel₀ _ hα.ne'] using mul_le_mul_of_nonneg_left ht_ge hα.le
    linarith [mul_lt_mul_of_pos_left ht_lt_inv hα, le_max_right (0 : ℝ) (2 * ν)]
  linarith [mul_pos hα (inv_pos.mpr (millsRatio_pos (-(α * (ν + x₁)))))]

private lemma skewNormalMode_std_lt_median_of_pos {α : ℝ} (hα : 0 < α) :
    skewNormalMode 0 1 α < pMean (skewNormalMeasure 0 1 α) 1 := by
  set μ := skewNormalMeasure 0 1 α
  set f := skewNormalPDFReal 0 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_skewNormalMeasure zero_lt_one 0 α
  set ν₁ : ℝ := pMean μ 1
  rw [← stdLogRatio_deriv_zero_pos_iff]
  set R : ℝ → ℝ := fun y ↦ Real.log (f (ν₁ - y) / f (ν₁ + y))
  have hf_pos : ∀ x, 0 < f x := skewNormalPDFReal_pos zero_lt_one 0 α
  have hf_int : Integrable f volume := integrable_skewNormalPDFReal 0 1 α
  have hR0 : R 0 = 0 := by
    dsimp [R]; rw [sub_zero, add_zero, div_self (hf_pos ν₁).ne', Real.log_one]
  have hR_cont : Continuous R :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdLogRatio α ν₁ x).continuousAt
  have hdR_cont : Continuous (deriv R) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_deriv_stdLogRatio α ν₁ x).continuousAt
  by_contra hd0_le; push Not at hd0_le
  have hdR_anti : StrictAntiOn (deriv R) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hdR_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx; rw [(hasDerivAt_deriv_stdLogRatio α ν₁ x).deriv]
    nlinarith [strictMono_deriv2_logScaledGaussianCDF
      (show α * (ν₁ - x) < α * (ν₁ + x) by nlinarith), pow_pos hα 2]
  have hR_anti : StrictAntiOn R (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hR_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, mem_Ioi] at hx; exact lt_of_lt_of_le (hdR_anti le_rfl hx.le hx) hd0_le
  have hlt_pt : ∀ x ∈ Ioi (0 : ℝ), f (ν₁ - x) < f (ν₁ + x) := fun x hx ↦ by
    have hRx : R x < 0 := hR0 ▸ hR_anti le_rfl hx.le hx
    exact (div_lt_one (hf_pos _)).mp
      (((Real.log_lt_iff_lt_exp (div_pos (hf_pos _) (hf_pos _))).mp hRx).trans_eq Real.exp_zero)
  have hcdf_eq : ∫ y in Iic ν₁, f y = 1 / 2 := by
    have h1 := (hasUniqueMedian_iff.mp
      (hasUniqueMedian_skewNormalMeasure (m := 0) (s := 1) zero_lt_one α)).1
    rwa [cdf_eq_real, Measure.real, skewNormalMeasure_apply 0 1 α (Iic ν₁),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ (hf_pos y).le)] at h1
  have hIoi_eq : ∫ y in Ioi ν₁, f y = 1 / 2 := by
    have htot := setIntegral_union (Iic_disjoint_Ioi (le_rfl : ν₁ ≤ ν₁)) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn
    rw [Iic_union_Ioi, setIntegral_univ, integral_skewNormalPDFReal zero_lt_one 0 α, hcdf_eq]
      at htot
    linarith
  have hR_int_eq : ∫ x in Ioi (0 : ℝ), f (ν₁ + x) = ∫ y in Ioi ν₁, f y := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (μ := volume) ((Ioi ν₁).indicator f) ν₁]
    congr 1; ext x; by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx), indicator_of_mem (mem_Ioi.mpr (by linarith))]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show ν₁ + x ∉ Ioi ν₁ by simp; linarith)]
  have hL_int_eq : ∫ x in Ioi (0 : ℝ), f (ν₁ - x) = ∫ y in Iic ν₁, f y := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Iio,
      ← integral_sub_left_eq_self ((Iio ν₁).indicator f) volume ν₁]
    congr 1; ext x; by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx), indicator_of_mem (mem_Iio.mpr (by linarith))]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show ν₁ - x ∉ Iio ν₁ by simp; linarith)]
  have hiR : IntegrableOn (fun x : ℝ ↦ f (ν₁ + x)) (Ioi 0) volume :=
    ((measurePreserving_add_left volume ν₁).integrable_comp_of_integrable hf_int).integrableOn
  have hiL : IntegrableOn (fun x : ℝ ↦ f (ν₁ - x)) (Ioi 0) volume := by
    have hmp : MeasurePreserving (fun x : ℝ ↦ ν₁ - x) volume volume := by
      simpa only [show ((fun y : ℝ ↦ ν₁ + y) ∘ fun y : ℝ ↦ -y) = fun y ↦ ν₁ - y by
        ext y; simp [sub_eq_add_neg]] using
          (measurePreserving_add_left volume ν₁).comp (Measure.measurePreserving_neg volume)
    exact (hmp.integrable_comp_of_integrable hf_int).integrableOn
  have hint_zero : ∫ x in Ioi (0 : ℝ), (f (ν₁ + x) - f (ν₁ - x)) = 0 := by
    rw [integral_sub hiR hiL, hR_int_eq, hL_int_eq, hIoi_eq, hcdf_eq, sub_self]
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), (f (ν₁ + x) - f (ν₁ - x)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (sub_pos.mpr (hlt_pt x hx)).le)
      (hiR.sub hiL)]
    have hsupp : Function.support (fun x ↦ f (ν₁ + x) - f (ν₁ - x)) ∩ Ioi 0 = Ioi 0 :=
      inter_eq_right.mpr fun x hx ↦ (sub_pos.mpr (hlt_pt x hx)).ne'
    simp [hsupp]
  linarith

/-- For shape parameter $\alpha > 0$ and scale $s > 0$, the skew-normal distribution
`skewNormalMeasure m s α` is truly positively skewed with respect to its unique mode
`skewNormalMode m s α`. -/
theorem isTrulyPositivelySkewed_skewNormalMeasure_of_pos {m s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    IsTrulyPositivelySkewed (skewNormalMeasure m s α) (skewNormalMode m s α) := by
  set μ₀ := skewNormalMeasure 0 1 α
  set f₀ := skewNormalPDFReal 0 1 α
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_skewNormalMeasure zero_lt_one 0 α
  have hf_cont : Continuous f₀ := by
    rw [show f₀ = _ from funext (skewNormalPDFReal_std_eq_const_mul_exp α)]
    have hlog_cont : Continuous logScaledGaussianCDF :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_logScaledGaussianCDF x).continuousAt
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_pow 2).neg.div_const 2).add (hlog_cont.comp (continuous_const.mul
        continuous_id))))
  have hdom : pMeanDomain μ₀ = Ici 1 := pMeanDomain_skewNormalMeasure zero_lt_one α
  have hstep : ∀ p : ℝ, 1 < p → skewNormalMode 0 1 α < pMean μ₀ p ∧ 0 < deriv (pMean μ₀) p := by
    intro p hp1
    have hpε : p + 1 ∈ pMeanDomain μ₀ := by rw [hdom, mem_Ici]; linarith
    have hres := deriv_pMean_pos_and_deriv_zero_pos_of_deriv2_neg_logRatio
      (skewNormalMeasure_eq_withDensity_ofReal 0 1 α)
      (measurable_skewNormalPDFReal 0 1 α).aemeasurable
      (skewNormalPDFReal_pos zero_lt_one 0 α) hf_cont hp1 zero_lt_one hpε
      (fun x ↦ (hasDerivAt_stdLogRatio α (pMean μ₀ p) x).differentiableAt)
      (fun x _ ↦ (hasDerivAt_deriv_stdLogRatio α (pMean μ₀ p) x).differentiableAt
        |>.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hasDerivAt_deriv_stdLogRatio α (pMean μ₀ p) x).deriv]
        nlinarith [strictMono_deriv2_logScaledGaussianCDF
          (show α * (pMean μ₀ p - x) < α * (pMean μ₀ p + x) by nlinarith), pow_pos hα 2])
      (exists_stdLogRatio_deriv_neg hα (pMean μ₀ p))
    exact ⟨stdLogRatio_deriv_zero_pos_iff.mp hres.1, hres.2⟩
  have hcont_pMean : ContinuousOn (pMean μ₀) (Ici 1) :=
    hdom ▸ continuousOn_pMeanDomain (hasUniqueMedian_skewNormalMeasure zero_lt_one α)
  have hmono : StrictMonoOn (pMean μ₀) (pMeanDomain μ₀) := by
    rw [hdom]; refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont_pMean fun p hp ↦ ?_
    rw [interior_Ici, mem_Ioi] at hp; exact (hstep p hp).2
  have hstd_tps : IsTrulyPositivelySkewed μ₀ (skewNormalMode 0 1 α) := by
    rw [isTrulyPositivelySkewed_iff, isTrulyPositivelySkewedOnDomain_iff]
    refine ⟨⟨⟨2, by rw [hdom, interior_Ici, mem_Ioi]; norm_num⟩, hmono⟩, fun p hp ↦ ?_⟩
    rw [hdom, mem_Ici] at hp
    exact (eq_or_lt_of_le hp).elim (fun h ↦ h ▸ skewNormalMode_std_lt_median_of_pos hα)
      fun hp1 ↦ (hstep p hp1).1
  have hmap := hstd_tps.map_affine (c := s) (s := m) hs
  rwa [map_affine_std_skewNormalMeasure hs m α,
    show s * skewNormalMode 0 1 α + m = skewNormalMode m s α by
      rw [skewNormalMode_eq_add_mul m s α]; ring] at hmap

/-- For shape parameter $\alpha < 0$ and scale $s > 0$, the skew-normal distribution
`skewNormalMeasure m s α` is truly negatively skewed with respect to its unique mode
`skewNormalMode m s α`. -/
theorem isTrulyNegativelySkewed_skewNormalMeasure_of_neg {m s α : ℝ} (hs : 0 < s) (hα : α < 0) :
    IsTrulyNegativelySkewed (skewNormalMeasure m s α) (skewNormalMode m s α) := by
  have : IsProbabilityMeasure (skewNormalMeasure (-m) s (-α)) :=
    isProbabilityMeasure_skewNormalMeasure hs (-m) (-α)
  have : NullSingletonClass (skewNormalMeasure (-m) s (-α)) :=
    ⟨fun x ↦ by rw [skewNormalMeasure_eq_withDensity,
      withDensity_apply _ (measurableSet_singleton x)]; simp⟩
  have hneg := (isTrulyPositivelySkewed_skewNormalMeasure_of_pos (m := -m) hs
    (neg_pos.mpr hα)).map_neg (hasUniqueMedian_skewNormalMeasure (m := -m) hs (-α))
  have hmap_eq : (skewNormalMeasure (-m) s (-α)).map Neg.neg = skewNormalMeasure m s α := by
    simpa [Neg.neg] using map_neg_skewNormalMeasure (-m) s (-α)
  rwa [hmap_eq, skewNormalMode_neg, neg_neg] at hneg

/-- At shape parameter $\alpha = 0$, the skew-normal measure `skewNormalMeasure m s 0` is symmetric
about its location parameter $m$. -/
theorem isSymmetricMeasure_skewNormalMeasure_zero (m s : ℝ) :
    IsSymmetricMeasure (skewNormalMeasure m s 0) m := by
  rw [isSymmetricMeasure_iff, show (fun x : ℝ ↦ 2 * m - x) = fun x ↦ 2 * m + (-1 : ℝ) * x by
    ext x; ring, map_affine_skewNormalMeasure m s 0 (by norm_num)]
  simp only [neg_mul, one_mul, abs_neg, abs_one, mul_zero]
  rw [show 2 * m + -m = m by ring]

private lemma hasUniqueMedian_skewNormalMeasure_zero {m s : ℝ} (hs : 0 < s) :
    HasUniqueMedian (skewNormalMeasure m s 0) m := by
  have hcdf_m : cdf (skewNormalMeasure m s 0) m = 1 / 2 := by
    rw [skewNormalMeasure_zero_shape hs m]
    exact cdf_gaussianReal_self m (by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity)
  have hmono := strictMono_cdf_skewNormalMeasure hs m 0
  exact hasUniqueMedian_iff.mpr ⟨hcdf_m, fun _ hx ↦ hcdf_m ▸ hmono hx,
    fun _ hx ↦ hcdf_m ▸ hmono hx⟩

/-- At shape parameter $\alpha = 0$ and scale $s > 0$, every $p$-mean ($p \ge 1$) of
`skewNormalMeasure m s 0` equals $m$. -/
theorem pMean_skewNormalMeasure_zero {m s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p) :
    pMean (skewNormalMeasure m s 0) p = m := by
  have : IsProbabilityMeasure (skewNormalMeasure m s 0) :=
    isProbabilityMeasure_skewNormalMeasure hs m 0
  exact pMean_eq_of_isSymmetricMeasure_of_hasUniqueMedian
    (isSymmetricMeasure_skewNormalMeasure_zero m s) (hasUniqueMedian_skewNormalMeasure_zero hs)
    (by rwa [pMeanDomain_skewNormalMeasure hs 0, mem_Ici])

/-- At shape parameter $\alpha = 0$ and scale $s > 0$, `skewNormalMeasure m s 0` is truly
non-negatively skewed. -/
theorem isTrulyNonnegativelySkewed_skewNormalMeasure_zero (m : ℝ) {s : ℝ} (hs : 0 < s) :
    IsTrulyNonnegativelySkewed (skewNormalMeasure m s 0) := by
  have : IsProbabilityMeasure (skewNormalMeasure m s 0) :=
    isProbabilityMeasure_skewNormalMeasure hs m 0
  exact isTrulyNonnegativelySkewed_of_isSymmetricMeasure
    (isSymmetricMeasure_skewNormalMeasure_zero m s) (hasUniqueMedian_skewNormalMeasure_zero hs)

/-- For $s > 0$, `skewNormalMeasure m s α` is truly positively skewed with respect to its mode
`skewNormalMode m s α` if and only if $\alpha > 0$. -/
theorem isTrulyPositivelySkewed_skewNormalMeasure_iff {m s α : ℝ} (hs : 0 < s) :
    IsTrulyPositivelySkewed (skewNormalMeasure m s α) (skewNormalMode m s α) ↔ 0 < α := by
  refine ⟨fun h ↦ ?_, isTrulyPositivelySkewed_skewNormalMeasure_of_pos hs⟩
  have h1 : (1 : ℝ) ∈ pMeanDomain (skewNormalMeasure m s α) := by
    rw [pMeanDomain_skewNormalMeasure hs α]; exact le_rfl
  have h2 : (2 : ℝ) ∈ pMeanDomain (skewNormalMeasure m s α) := by
    rw [pMeanDomain_skewNormalMeasure hs α]; norm_num
  have hlt := (isTrulyPositivelySkewedOnDomain_iff.mp (isTrulyPositivelySkewed_iff.mp h).1).2
    h1 h2 one_lt_two
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · have hneg := isTrulyNegativelySkewed_skewNormalMeasure_of_neg (m := m) hs hα
    linarith [(isTrulyNegativelySkewedOnDomain_iff.mp (isTrulyNegativelySkewed_iff.mp hneg).1).2
      h1 h2 one_lt_two]
  · rw [pMean_skewNormalMeasure_zero hs le_rfl, pMean_skewNormalMeasure_zero hs one_le_two] at hlt
    exact (lt_irrefl m hlt).elim
  · exact hα

/-- For $s > 0$, `skewNormalMeasure m s α` is truly negatively skewed with respect to its mode
`skewNormalMode m s α` if and only if $\alpha < 0$. -/
theorem isTrulyNegativelySkewed_skewNormalMeasure_iff {m s α : ℝ} (hs : 0 < s) :
    IsTrulyNegativelySkewed (skewNormalMeasure m s α) (skewNormalMode m s α) ↔ α < 0 := by
  refine ⟨fun h ↦ ?_, isTrulyNegativelySkewed_skewNormalMeasure_of_neg hs⟩
  have h1 : (1 : ℝ) ∈ pMeanDomain (skewNormalMeasure m s α) := by
    rw [pMeanDomain_skewNormalMeasure hs α]; exact le_rfl
  have h2 : (2 : ℝ) ∈ pMeanDomain (skewNormalMeasure m s α) := by
    rw [pMeanDomain_skewNormalMeasure hs α]; norm_num
  have hgt := (isTrulyNegativelySkewedOnDomain_iff.mp (isTrulyNegativelySkewed_iff.mp h).1).2
    h1 h2 one_lt_two
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · exact hα
  · rw [pMean_skewNormalMeasure_zero hs le_rfl, pMean_skewNormalMeasure_zero hs one_le_two] at hgt
    exact (lt_irrefl m hgt).elim
  · have hpos := isTrulyPositivelySkewed_skewNormalMeasure_of_pos (m := m) hs hα
    linarith [(isTrulyPositivelySkewedOnDomain_iff.mp (isTrulyPositivelySkewed_iff.mp hpos).1).2
      h1 h2 one_lt_two]

end Papers.arxiv_2209_11139

end
