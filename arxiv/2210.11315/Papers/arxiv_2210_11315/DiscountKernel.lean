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

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.Smooth

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Discount Kernel for Dynamic Voluntary Disclosure

This module formalizes the standard Gaussian protective-put discount kernel $h(t) =
2\Phi(\sigma(1-t)/2) - 1$, its cumulative integral $g(t) = \int_0^t h(u)\,du$, and the
hazard-curvature ratio $\eta(t) = -h'(t)/h(t)^2$ on top of `TauCeti`'s Gaussian CDF and
`PaperLib`'s Gaussian tail theories.

## Main declarations

- `Papers.arxiv_2210_11315.stdNormCDF`: the standard Gaussian CDF $\Phi$.
- `Papers.arxiv_2210_11315.discountH`, `Papers.arxiv_2210_11315.discountHDeriv`,
  `Papers.arxiv_2210_11315.discountHSecondDeriv`: the discount kernel $h(t)$ and its first two
  derivatives, together with `lemma1_discountH` (Lemma 1) and strict concavity on $(-\infty, 1]$.
- `Papers.arxiv_2210_11315.discountG`, `Papers.arxiv_2210_11315.discountG_eq_closedForm`,
  `Papers.arxiv_2210_11315.discountG_one_eq_closedForm`: the cumulative integral $g(t)$ and its
  closed-form Appendix B.1 evaluation.
- `Papers.arxiv_2210_11315.etaRatio`, `Papers.arxiv_2210_11315.strictMonoOn_etaRatio_Iio`,
  `Papers.arxiv_2210_11315.tendsto_etaRatio_one_left`,
  `Papers.arxiv_2210_11315.discountH_mul_exp_min_endpoints`: strict monotonicity and blowup of
  $\eta(t) = -h'(t)/h(t)^2$, and unimodality of $t \mapsto h(t) e^{\lambda g(t)}$ on $[0, 1)$.

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 2 (`lines 344–350`), Section 3.2 (`lines 721–725`): `discountH`, `discountG`.
- Section 5 Lemma 1 (`lines 1147–1164`): `lemma1_discountH`.
- Section 5 Corollary 2 (`line 1134`): `strictAntiOn_one_sub_mul_discountH`.
- Appendix A (`lines 1891–1899`), Section 6 (`lines 1487, 1612–1618`): `etaRatio`,
  `strictMonoOn_etaRatio_Iio`, `discountH_mul_exp_min_endpoints`.
- Appendix B.1 (`lines 1910–1948`): `discountG_eq_closedForm`, `discountG_one_eq_closedForm`.

## Formalization Notes

Minor print typos in Appendix B.1 (`lines 1954, 1960`) are excluded; the exact closed-form
identity (`lines 1943–1948`) holds identically.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2210_11315

/-! ### Standard Gaussian CDF and protective-put discount kernel -/

/-- The standard normal cumulative distribution function $\Phi(x) = \mathbb{P}(Z \le x)$ for
$Z \sim \mathcal{N}(0, 1)$. -/
def stdNormCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Unfolding lemma for `stdNormCDF`. -/
theorem stdNormCDF_def (x : ℝ) :
    stdNormCDF x = cdf (gaussianReal 0 1) x := by
  rfl

/-- Representation of `stdNormCDF` via the error function. -/
theorem stdNormCDF_eq_half_add_erf (x : ℝ) :
    stdNormCDF x = (1 + TauCeti.Real.erf (x / √2)) / 2 := by
  simpa [stdNormCDF_def] using TauCeti.Probability.cdf_gaussianReal_zero_one x

/-- Symmetry $\Phi(-x) = 1 - \Phi(x)$ of the standard normal CDF. -/
theorem stdNormCDF_neg (x : ℝ) : stdNormCDF (-x) = 1 - stdNormCDF x := by
  simpa [stdNormCDF_def] using TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- At the origin, $\Phi(0) = 1 / 2$. -/
@[simp]
theorem stdNormCDF_zero : stdNormCDF 0 = 1 / 2 := by
  have h := stdNormCDF_neg 0
  rw [neg_zero] at h
  linarith

/-- The standard normal CDF is strictly positive everywhere. -/
theorem stdNormCDF_pos (x : ℝ) : 0 < stdNormCDF x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- The standard normal CDF is strictly less than $1$ everywhere. -/
theorem stdNormCDF_lt_one (x : ℝ) : stdNormCDF x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- The standard normal CDF is strictly increasing. -/
theorem strictMono_stdNormCDF : StrictMono stdNormCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Derivative of `stdNormCDF` is the standard normal density $\phi(x)$. -/
theorem hasDerivAt_stdNormCDF (x : ℝ) :
    HasDerivAt stdNormCDF (gaussianPDFReal 0 1 x) x := by
  have heq : stdNormCDF = cdf (gaussianReal 0 1) := funext stdNormCDF_def
  rw [heq]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) x

/-- Continuity of `stdNormCDF`. -/
theorem continuous_stdNormCDF : Continuous stdNormCDF :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_stdNormCDF x).continuousAt

/-- Smoothness of `stdNormCDF`. -/
theorem contDiff_stdNormCDF (n : ℕ∞) : ContDiff ℝ n stdNormCDF := by
  have heq : stdNormCDF = cdf (gaussianReal 0 1) := funext stdNormCDF_def
  rw [heq]
  exact TauCeti.Probability.contDiff_cdf_gaussianReal (m := 0) (v := 1) (n := n) one_ne_zero

/-- Exact formula for `gaussianPDFReal 0 1 x`. -/
private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

/-- The instantaneous per-unit protective-put discount kernel
$h(t) = 2\Phi(\sigma(1 - t)/2) - 1$. -/
def discountH (σ t : ℝ) : ℝ :=
  2 * stdNormCDF (σ * (1 - t) / 2) - 1

/-- Unfolding lemma for `discountH`. -/
theorem discountH_def (σ t : ℝ) :
    discountH σ t = 2 * stdNormCDF (σ * (1 - t) / 2) - 1 := by
  rfl

/-- Representation of `discountH` via the error function $\mathrm{erf}(\sigma(1-t)/(2\sqrt{2}))$. -/
theorem discountH_eq_erf (σ t : ℝ) :
    discountH σ t = TauCeti.Real.erf (σ * (1 - t) / (2 * √2)) := by
  rw [discountH_def, stdNormCDF_eq_half_add_erf]
  have hdiv : σ * (1 - t) / 2 / √2 = σ * (1 - t) / (2 * √2) := by ring
  rw [hdiv]
  ring

/-- Representation of `discountH` via the Gaussian tail function $Q$. -/
theorem discountH_eq_one_sub_two_gaussianQ (σ t : ℝ) :
    discountH σ t = 1 - 2 * gaussianQ (σ * (1 - t) / 2) := by
  rw [discountH_def, stdNormCDF_def, gaussianQ_eq_one_sub_cdf]
  ring

/-- At maturity $t = 1$, $h(1) = 0$. -/
@[simp]
theorem discountH_one (σ : ℝ) : discountH σ 1 = 0 := by
  simp [discountH_def]

/-- For $\sigma > 0$ and $t < 1$, $h(t) > 0$. -/
theorem discountH_pos {σ t : ℝ} (hσ : 0 < σ) (ht : t < 1) : 0 < discountH σ t := by
  rw [discountH_def]
  have hlt : 0 < σ * (1 - t) / 2 := div_pos (mul_pos hσ (sub_pos.2 ht)) two_pos
  have hcdf : 1 / 2 < stdNormCDF (σ * (1 - t) / 2) := by
    simpa [stdNormCDF_zero] using strictMono_stdNormCDF hlt
  linarith

/-- For $\sigma \ge 0$ and $t \le 1$, $h(t) \ge 0$. -/
theorem discountH_nonneg {σ t : ℝ} (hσ : 0 ≤ σ) (ht : t ≤ 1) : 0 ≤ discountH σ t := by
  rw [discountH_def]
  have hle : 0 ≤ σ * (1 - t) / 2 := div_nonneg (mul_nonneg hσ (sub_nonneg.2 ht)) two_pos.le
  have hcdf : 1 / 2 ≤ stdNormCDF (σ * (1 - t) / 2) := by
    simpa [stdNormCDF_zero] using strictMono_stdNormCDF.monotone hle
  linarith

/-- Everywhere, $h(t) < 1$. -/
theorem discountH_lt_one (σ t : ℝ) : discountH σ t < 1 := by
  rw [discountH_def]
  linarith [stdNormCDF_lt_one (σ * (1 - t) / 2)]

/-- Everywhere, $-1 < h(t)$. -/
theorem neg_one_lt_discountH (σ t : ℝ) : -1 < discountH σ t := by
  rw [discountH_def]
  linarith [stdNormCDF_pos (σ * (1 - t) / 2)]

/-- Closed-form first derivative $h'(t) = -(\sigma / \sqrt{2\pi}) \exp(-\sigma^2(1-t)^2/8)$. -/
def discountHDeriv (σ t : ℝ) : ℝ :=
  -(σ / √(2 * π)) * Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8))

/-- Unfolding lemma for `discountHDeriv`. -/
theorem discountHDeriv_def (σ t : ℝ) :
    discountHDeriv σ t = -(σ / √(2 * π)) * Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8)) := by
  rfl

/-- Exact derivative of `discountH σ` at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_discountH (σ t : ℝ) :
    HasDerivAt (discountH σ) (discountHDeriv σ t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hin : HasDerivAt (fun s : ℝ ↦ σ * (1 - s) / 2) (-σ / 2) t := by
    convert (h1.const_mul σ).div_const 2 using 1
    ring
  have hcomp := (hasDerivAt_stdNormCDF (σ * (1 - t) / 2)).comp t hin
  have hfull := (hcomp.const_mul 2).fun_sub (hasDerivAt_const t (1 : ℝ))
  have heq : (fun x ↦ 2 * (stdNormCDF ∘ fun s ↦ σ * (1 - s) / 2) x - 1) = discountH σ := by
    ext s; simp [discountH_def]
  rw [heq] at hfull
  refine hfull.congr_deriv ?_
  rw [discountHDeriv_def, gaussianPDFReal_zero_one_eq]
  have hsq : -(σ * (1 - t) / 2) ^ 2 / 2 = -(σ ^ 2 * (1 - t) ^ 2 / 8) := by ring
  rw [hsq]
  ring

/-- `deriv` of `discountH σ`. -/
theorem deriv_discountH (σ t : ℝ) :
    deriv (discountH σ) t = discountHDeriv σ t :=
  (hasDerivAt_discountH σ t).deriv

/-- Continuity of `discountH σ`. -/
theorem continuous_discountH (σ : ℝ) : Continuous (discountH σ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_discountH σ t).continuousAt

/-- Smoothness of `discountH σ`. -/
theorem contDiff_discountH (σ : ℝ) (n : ℕ∞) : ContDiff ℝ n (discountH σ) := by
  have hlin : ContDiff ℝ n (fun t : ℝ ↦ σ * (1 - t) / 2) := by fun_prop
  exact (contDiff_const.mul ((contDiff_stdNormCDF n).comp hlin)).sub contDiff_const

/-- Continuity of `discountHDeriv σ`. -/
theorem continuous_discountHDeriv (σ : ℝ) : Continuous (discountHDeriv σ) := by
  have heq : discountHDeriv σ =
      fun t ↦ -(σ / √(2 * π)) * Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8)) :=
    funext (discountHDeriv_def σ)
  rw [heq]
  fun_prop

/-- For $\sigma > 0$, $h'(t) < 0$ everywhere. -/
theorem discountHDeriv_neg {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : discountHDeriv σ t < 0 := by
  rw [discountHDeriv_def]
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hexp : 0 < Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8)) := Real.exp_pos _
  nlinarith [div_pos hσ hpi]

/-- For $\sigma > 0$, $h$ is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_discountH {σ : ℝ} (hσ : 0 < σ) : StrictAnti (discountH σ) :=
  strictAnti_of_deriv_neg fun t ↦ by rw [deriv_discountH]; exact discountHDeriv_neg hσ t

/-- **Lemma 1** (`lines 1147–1164`): for $\sigma > 0$, $h$ is strictly decreasing on
$\mathbb{R}$ with $h(1) = 0$, $0 < h(0) < 1$, and $0 \le h(t) < 1$ on $[0, 1]$. -/
theorem lemma1_discountH {σ : ℝ} (hσ : 0 < σ) :
    StrictAnti (discountH σ) ∧ discountH σ 1 = 0 ∧ 0 < discountH σ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ discountH σ t ∧ discountH σ t < 1 :=
  ⟨strictAnti_discountH hσ, discountH_one σ, discountH_pos hσ one_pos,
    fun t ht ↦ ⟨discountH_nonneg hσ.le ht.2, discountH_lt_one σ t⟩⟩

/-- Closed-form second derivative
$h''(t) = -(\sigma^3 (1 - t) / (4 \sqrt{2\pi})) \exp(-\sigma^2(1-t)^2/8)$. -/
def discountHSecondDeriv (σ t : ℝ) : ℝ :=
  -(σ ^ 3 * (1 - t) / (4 * √(2 * π))) * Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8))

/-- Unfolding lemma for `discountHSecondDeriv`. -/
theorem discountHSecondDeriv_def (σ t : ℝ) :
    discountHSecondDeriv σ t =
      -(σ ^ 3 * (1 - t) / (4 * √(2 * π))) * Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8)) := by
  rfl

/-- Exact derivative of `discountHDeriv σ`. -/
theorem hasDerivAt_discountHDeriv (σ t : ℝ) :
    HasDerivAt (discountHDeriv σ) (discountHSecondDeriv σ t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ -(σ ^ 2 * (1 - s) ^ 2 / 8))
      (σ ^ 2 * (1 - t) / 4) t := by
    convert ((h1.pow 2).const_mul (σ ^ 2) |>.div_const 8 |>.neg) using 1
    ring
  have hfull := (hexp_arg.exp).const_mul (-(σ / √(2 * π)))
  have heq : (fun x ↦ -(σ / √(2 * π)) * Real.exp (-(σ ^ 2 * (1 - x) ^ 2 / 8))) =
      discountHDeriv σ := by
    ext s; simp [discountHDeriv_def]
  rw [heq] at hfull
  refine hfull.congr_deriv ?_
  rw [discountHSecondDeriv_def]
  ring

/-- For $\sigma > 0$ and $t < 1$, $h''(t) < 0$. -/
theorem discountHSecondDeriv_neg {σ t : ℝ} (hσ : 0 < σ) (ht : t < 1) :
    discountHSecondDeriv σ t < 0 := by
  rw [discountHSecondDeriv_def]
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have hexp : 0 < Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8)) := Real.exp_pos _
  have hfac : 0 < σ ^ 3 * (1 - t) / (4 * √(2 * π)) :=
    div_pos (mul_pos (pow_pos hσ 3) (sub_pos.2 ht)) (by positivity)
  nlinarith

/-- For $\sigma > 0$, `discountH σ` is strictly concave on $(-\infty, 1]$. -/
theorem strictConcaveOn_discountH_Iic {σ : ℝ} (hσ : 0 < σ) :
    StrictConcaveOn ℝ (Iic 1) (discountH σ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Iic 1) (continuous_discountH σ).continuousOn ?_
  intro x hx
  rw [interior_Iic] at hx
  have h1 : deriv (discountH σ) = discountHDeriv σ := funext (deriv_discountH σ)
  have h2 : deriv^[2] (discountH σ) x = discountHSecondDeriv σ x := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply, h1]
    exact (hasDerivAt_discountHDeriv σ x).deriv
  rw [h2]
  exact discountHSecondDeriv_neg hσ hx

/-- For $\sigma > 0$, `discountH σ` is concave on $[0, 1]$. -/
theorem concaveOn_discountH_Icc {σ : ℝ} (hσ : 0 < σ) :
    ConcaveOn ℝ (Icc 0 1) (discountH σ) :=
  (strictConcaveOn_discountH_Iic hσ).concaveOn.subset Icc_subset_Iic_self (convex_Icc 0 1)

/-- Chord upper bound on $h$: for $\sigma \ge 0$ and $t \le 1$,
$h(t) \le \frac{\sigma}{\sqrt{2\pi}} (1 - t)$. -/
theorem discountH_le_linear {σ t : ℝ} (hσ : 0 ≤ σ) (ht : t ≤ 1) :
    discountH σ t ≤ σ / √(2 * π) * (1 - t) := by
  have hle : ∀ u ∈ Ico t 1, -discountHDeriv σ u ≤ σ / √(2 * π) := fun u _ ↦ by
    rw [discountHDeriv_def, neg_mul, neg_neg]
    have hpi : 0 ≤ σ / √(2 * π) := div_nonneg hσ (Real.sqrt_nonneg _)
    exact mul_le_of_le_one_right hpi (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc t 1)
    (fun s _ ↦ (hasDerivAt_discountH σ s).neg.continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_discountH σ u).neg.differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      rw [(hasDerivAt_discountH σ u).neg.deriv]
      exact hle u ⟨hu.1.le, hu.2⟩) t (left_mem_Icc.2 ht) 1 (right_mem_Icc.2 ht) ht
  simpa [discountH_one] using hmvt

/-- Chernoff lower bound on $h$: for $t \le 1$,
$1 - \exp(-\sigma^2(1-t)^2/8) \le h(t)$ when $\sigma \ge 0$. -/
theorem one_sub_exp_le_discountH {σ t : ℝ} (hσ : 0 ≤ σ) (ht : t ≤ 1) :
    1 - Real.exp (-(σ ^ 2 * (1 - t) ^ 2 / 8)) ≤ discountH σ t := by
  rw [discountH_eq_one_sub_two_gaussianQ]
  have hx : 0 ≤ σ * (1 - t) / 2 := div_nonneg (mul_nonneg hσ (sub_nonneg.2 ht)) two_pos.le
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two hx
  have hsq : -(σ * (1 - t) / 2) ^ 2 / 2 = -(σ ^ 2 * (1 - t) ^ 2 / 8) := by ring
  rw [hsq] at hq
  linarith

/-- Integral lower bound on $\Phi(x) - 1/2$: for $0 \le a \le b$,
$(b - a)\phi(b) \le \Phi(b) - \Phi(a)$. -/
theorem mul_gaussianPDFReal_le_stdNormCDF_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * gaussianPDFReal 0 1 b ≤ stdNormCDF b - stdNormCDF a := by
  have hint : IntervalIntegrable (gaussianPDFReal 0 1) volume a b :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hftc : ∫ u in a..b, gaussianPDFReal 0 1 u = stdNormCDF b - stdNormCDF a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_stdNormCDF u) hint
  rw [← hftc]
  have hconst : (b - a) * gaussianPDFReal 0 1 b = ∫ _ in a..b, gaussianPDFReal 0 1 b := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun u hu ↦ ?_
  rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hu2 : u ^ 2 ≤ b ^ 2 := by nlinarith [hu.1, hu.2, ha]
  linarith

/-- Midpoint-style lower bound on `discountH σ 0`: for $0 \le \sigma$,
$(\sigma / 2) (\phi(\sigma/4) + \phi(\sigma/2)) \le h(0)$. -/
theorem two_step_gaussianPDFReal_le_discountH_zero {σ : ℝ} (hσ : 0 ≤ σ) :
    (σ / 2) * (gaussianPDFReal 0 1 (σ / 4) + gaussianPDFReal 0 1 (σ / 2)) ≤ discountH σ 0 := by
  have h1 := mul_gaussianPDFReal_le_stdNormCDF_sub (a := 0) (b := σ / 4) le_rfl (by linarith)
  have h2 := mul_gaussianPDFReal_le_stdNormCDF_sub (a := σ / 4) (b := σ / 2)
    (by linarith) (by linarith)
  have hz : stdNormCDF 0 = 1 / 2 := stdNormCDF_zero
  have h0 : σ * (1 - 0) / 2 = σ / 2 := by ring
  rw [discountH_def, h0]
  linarith

/-- Concavity chord lower bound: for $\sigma > 0$ and $a \le t \le 1$,
$(1 - a) h(t) \ge (1 - t) h(a)$. -/
theorem mul_discountH_le_chord {σ a t : ℝ} (hσ : 0 < σ) (ha : a ≤ t) (ht : t ≤ 1) :
    (1 - t) * discountH σ a ≤ (1 - a) * discountH σ t := by
  by_cases ha1 : a = 1
  · have ht1 : t = 1 := le_antisymm ht (ha1 ▸ ha)
    simp [ha1, ht1]
  · have hlt : a < 1 := lt_of_le_of_ne (ha.trans ht) ha1
    have hden : 0 < 1 - a := sub_pos.2 hlt
    let s : ℝ := (t - a) / (1 - a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 ha) hden.le
    have hs1 : s ≤ 1 := (div_le_one hden).2 (by linarith)
    have hcomb : (1 - s) * a + s * 1 = t := by
      dsimp [s]
      field_simp [hden.ne']
      ring
    have hconc := (strictConcaveOn_discountH_Iic hσ).concaveOn.2
      (show a ∈ Iic 1 from hlt.le) (show (1 : ℝ) ∈ Iic 1 from le_rfl)
      (sub_nonneg.2 hs1) hs0 (by ring)
    simp only [smul_eq_mul, hcomb, discountH_one, mul_zero, add_zero] at hconc
    have h1s : 1 - s = (1 - t) / (1 - a) := by
      dsimp [s]
      field_simp [hden.ne']
      ring
    rw [h1s, div_mul_eq_mul_div, div_le_iff₀ hden] at hconc
    linarith

/-- Strict concavity chord bound: for $\sigma > 0$ and $a < t < 1$,
$(1 - a) h(t) > (1 - t) h(a)$. -/
theorem mul_discountH_lt_chord {σ a t : ℝ} (hσ : 0 < σ) (ha : a < t) (ht : t < 1) :
    (1 - t) * discountH σ a < (1 - a) * discountH σ t := by
  have hlt : a < 1 := ha.trans ht
  have hden : 0 < 1 - a := sub_pos.2 hlt
  let s : ℝ := (t - a) / (1 - a)
  have hs0 : 0 < s := div_pos (sub_pos.2 ha) hden
  have hs1 : s < 1 := (div_lt_one hden).2 (by linarith)
  have hcomb : (1 - s) * a + s * 1 = t := by
    dsimp [s]
    field_simp [hden.ne']
    ring
  have hconc := (strictConcaveOn_discountH_Iic hσ).2
    (show a ∈ Iic 1 from hlt.le) (show (1 : ℝ) ∈ Iic 1 from le_rfl)
    hlt.ne (sub_pos.2 hs1) hs0 (by ring)
  simp only [smul_eq_mul, hcomb, discountH_one, mul_zero, add_zero] at hconc
  have h1s : 1 - s = (1 - t) / (1 - a) := by
    dsimp [s]
    field_simp [hden.ne']
    ring
  rw [h1s, div_mul_eq_mul_div, div_lt_iff₀ hden] at hconc
  linarith

/-- For $\sigma > 0$, $t \mapsto (1 - t) h(t)$ is strictly decreasing on $(-\infty, 1]$. -/
theorem strictAntiOn_one_sub_mul_discountH {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun t ↦ (1 - t) * discountH σ t) (Iic 1) := by
  intro a ha b hb hab
  by_cases hb1 : b = 1
  · subst hb1
    simp only [sub_self, zero_mul]
    exact mul_pos (sub_pos.2 hab) (discountH_pos hσ hab)
  · have hb_lt : b < 1 := lt_of_le_of_ne hb hb1
    have h1 : (1 - b) * discountH σ b < (1 - b) * discountH σ a :=
      mul_lt_mul_of_pos_left (strictAnti_discountH hσ hab) (sub_pos.2 hb_lt)
    have h2 : (1 - b) * discountH σ a ≤ (1 - a) * discountH σ a :=
      mul_le_mul_of_nonneg_right (by linarith) (discountH_nonneg hσ.le ha)
    exact h1.trans_le h2

/-! ### Cumulative discount integral $g(t)$ and Appendix B.1 closed form -/

/-- The cumulative protective-put discount kernel $g(t) = \int_0^t h(u)\,du$. -/
def discountG (σ t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, discountH σ u

/-- Unfolding lemma for `discountG`. -/
theorem discountG_def (σ t : ℝ) :
    discountG σ t = ∫ u in (0 : ℝ)..t, discountH σ u := by
  rfl

/-- At $t = 0$, $g(0) = 0$. -/
@[simp]
theorem discountG_zero (σ : ℝ) : discountG σ 0 = 0 := by
  simp [discountG_def]

/-- Fundamental theorem of calculus for `discountG`: $g'(t) = h(t)$. -/
theorem hasDerivAt_discountG (σ t : ℝ) :
    HasDerivAt (discountG σ) (discountH σ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_discountH σ).intervalIntegrable 0 t)
    (Continuous.stronglyMeasurableAtFilter (continuous_discountH σ) volume (𝓝 t))
    (continuous_discountH σ).continuousAt

/-- `deriv` of `discountG σ`. -/
theorem deriv_discountG (σ t : ℝ) :
    deriv (discountG σ) t = discountH σ t :=
  (hasDerivAt_discountG σ t).deriv

/-- Continuity of `discountG σ`. -/
theorem continuous_discountG (σ : ℝ) : Continuous (discountG σ) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_discountG σ t).continuousAt

/-- For $\sigma > 0$, $g$ is strictly increasing on $(-\infty, 1]$. -/
theorem strictMonoOn_discountG_Iic {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (discountG σ) (Iic 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 1) (continuous_discountG σ).continuousOn ?_
  intro t ht
  rw [interior_Iic] at ht
  rw [deriv_discountG]
  exact discountH_pos hσ ht

/-- For $\sigma > 0$ and $0 < t \le 1$, $g(t) > 0$. -/
theorem discountG_pos {σ t : ℝ} (hσ : 0 < σ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < discountG σ t := by
  simpa [discountG_zero] using
    strictMonoOn_discountG_Iic hσ (show (0 : ℝ) ∈ Iic 1 by norm_num) ht1 ht0

/-- For $\sigma \ge 0$ and $0 \le t \le 1$, $g(t) \ge 0$. -/
theorem discountG_nonneg {σ t : ℝ} (hσ : 0 ≤ σ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ discountG σ t := by
  rw [discountG_def]
  exact intervalIntegral.integral_nonneg ht0 fun u hu ↦ discountH_nonneg hσ (hu.2.trans ht1)

/-- Strict upper bound $g(t) < t$ for $t > 0$. -/
theorem discountG_lt_self (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    discountG σ t < t := by
  have hlt : discountG σ t - discountG σ 0 < 1 * (t - 0) := by
    refine Convex.image_sub_lt_mul_sub_of_deriv_lt (convex_Icc 0 t)
      (continuous_discountG σ).continuousOn
      (fun u _ ↦ (hasDerivAt_discountG σ u).differentiableAt.differentiableWithinAt)
      (fun u _ ↦ by rw [deriv_discountG]; exact discountH_lt_one σ u)
      0 (left_mem_Icc.2 ht.le) t (right_mem_Icc.2 ht.le) ht
  simpa using hlt

/-- For $0 \le a \le b \le 1$ and $\sigma > 0$, $g(b) - g(a) \ge (b - a) h(b)$. -/
theorem mul_discountH_le_discountG_sub {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (b - a) * discountH σ b ≤ discountG σ b - discountG σ a := by
  have hdiff : discountG σ b - discountG σ a = ∫ u in a..b, discountH σ u := by
    rw [discountG_def, discountG_def,
      intervalIntegral.integral_interval_sub_left
        ((continuous_discountH σ).intervalIntegrable 0 b)
        ((continuous_discountH σ).intervalIntegrable 0 a)]
  rw [hdiff]
  have hconst : (b - a) * discountH σ b = ∫ _ in a..b, discountH σ b := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    ((continuous_discountH σ).intervalIntegrable a b)
    fun u hu ↦ (strictAnti_discountH hσ).antitone hu.2

/-- Trapezoid lower bound on `discountG` from concavity of `discountH` on $(-\infty, 1]$:
for $\sigma > 0$ and $a < b \le 1$,
$\frac{b - a}{2} (h(a) + h(b)) < g(b) - g(a)$. -/
theorem trapezoid_lt_discountG_sub {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) (hb : b ≤ 1) :
    (b - a) / 2 * (discountH σ a + discountH σ b) < discountG σ b - discountG σ a := by
  have hdiff : discountG σ b - discountG σ a = ∫ u in a..b, discountH σ u := by
    rw [discountG_def, discountG_def,
      intervalIntegral.integral_interval_sub_left
        ((continuous_discountH σ).intervalIntegrable 0 b)
        ((continuous_discountH σ).intervalIntegrable 0 a)]
  rw [hdiff]
  let L : ℝ → ℝ := fun u ↦ discountH σ a + (discountH σ b - discountH σ a) / (b - a) * (u - a)
  have hL_int : ∫ u in a..b, L u = (b - a) / 2 * (discountH σ a + discountH σ b) := by
    have hL_deriv : ∀ u ∈ uIcc a b,
        HasDerivAt (fun x ↦ discountH σ a * (x - a) +
          (discountH σ b - discountH σ a) / (b - a) * (x - a) ^ 2 / 2) (L u) u := by
      intro u _
      have hsub : HasDerivAt (fun x : ℝ ↦ x - a) 1 u := by
        simpa using (hasDerivAt_id u).fun_sub (hasDerivAt_const u a)
      have h1 := hsub.const_mul (discountH σ a)
      have h2 := ((hsub.pow 2).const_mul ((discountH σ b - discountH σ a) / (b - a))).div_const 2
      convert h1.fun_add h2 using 1
      dsimp [L]
      ring
    have hint : IntervalIntegrable L volume a b := by
      have hcont : Continuous L := by dsimp [L]; fun_prop
      exact hcont.intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv hint]
    have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
    field_simp [hne]
    ring
  rw [← hL_int]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab ?_
    (continuous_discountH σ).continuousOn ?_ ?_
  · have hcont : Continuous L := by dsimp [L]; fun_prop
    exact hcont.continuousOn
  · intro u hu
    let t : ℝ := (u - a) / (b - a)
    have hden : 0 < b - a := sub_pos.2 hab
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hu.1.le) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith [hu.2])
    have hcomb : (1 - t) * a + t * b = u := by
      dsimp [t]; field_simp [hden.ne']; ring
    have hconc := (strictConcaveOn_discountH_Iic hσ).concaveOn.2
      (show a ∈ Iic 1 from (hab.le.trans hb)) (show b ∈ Iic 1 from hb)
      (sub_nonneg.2 ht1) ht0 (by ring)
    simp only [smul_eq_mul, hcomb] at hconc
    refine le_trans ?_ hconc
    dsimp [L, t]
    field_simp [hden.ne']
    ring_nf
    rfl
  · let m : ℝ := (a + b) / 2
    refine ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩, ?_⟩
    have hconc := (strictConcaveOn_discountH_Iic hσ).2
      (show a ∈ Iic 1 from (hab.le.trans hb)) (show b ∈ Iic 1 from hb)
      hab.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have hm1 : (1 / 2 : ℝ) * a + 1 / 2 * b = m := by dsimp [m]; ring
    have hm2 : L m = 1 / 2 * discountH σ a + 1 / 2 * discountH σ b := by
      dsimp [L, m]
      have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
      field_simp [hne]
      ring
    rw [hm1] at hconc
    rw [hm2]
    exact hconc

/-- Tail bound $g(1) - g(t) \le \frac{\sigma}{2\sqrt{2\pi}} (1 - t)^2$ for $\sigma \ge 0$ and
$t \le 1$. -/
theorem discountG_one_sub_le {σ t : ℝ} (hσ : 0 ≤ σ) (ht : t ≤ 1) :
    discountG σ 1 - discountG σ t ≤ σ / (2 * √(2 * π)) * (1 - t) ^ 2 := by
  have hdiff : discountG σ 1 - discountG σ t = ∫ u in t..1, discountH σ u := by
    rw [discountG_def, discountG_def,
      intervalIntegral.integral_interval_sub_left
        ((continuous_discountH σ).intervalIntegrable 0 1)
        ((continuous_discountH σ).intervalIntegrable 0 t)]
  rw [hdiff]
  have hint : IntervalIntegrable (fun u ↦ σ / √(2 * π) * (1 - u)) volume t 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ σ / √(2 * π) * (1 - u)).intervalIntegrable t 1
  have hmono := intervalIntegral.integral_mono_on ht
    ((continuous_discountH σ).intervalIntegrable t 1) hint
    fun u hu ↦ discountH_le_linear hσ hu.2
  have hprim : ∀ u ∈ uIcc t 1,
      HasDerivAt (fun x ↦ -(σ / (2 * √(2 * π)) * (1 - x) ^ 2))
        (σ / √(2 * π) * (1 - u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    convert ((h1.pow 2).const_mul (σ / (2 * √(2 * π)))).neg using 1
    ring
  have hval : ∫ u in t..1, σ / √(2 * π) * (1 - u) = σ / (2 * √(2 * π)) * (1 - t) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
    ring
  exact hmono.trans_eq hval

/-- **Appendix B.1 closed form** (`lines 1938–1948`): for $\sigma \ne 0$, letting
$a = \sigma / 2$,
$$g(s) = 2\left(\Phi(a) + (s - 1)\Phi(a(1 - s)) +
  \frac{1}{a\sqrt{2\pi}}\bigl(e^{-a^2/2} - e^{-a^2(1 - s)^2/2}\bigr)\right) - s.$$ -/
theorem discountG_eq_closedForm {σ : ℝ} (hσ : σ ≠ 0) (s : ℝ) :
    discountG σ s =
      2 * (stdNormCDF (σ / 2) + (s - 1) * stdNormCDF (σ / 2 * (1 - s)) +
        (Real.exp (-(σ / 2) ^ 2 / 2) - Real.exp (-(σ / 2) ^ 2 * (1 - s) ^ 2 / 2)) /
          (σ / 2 * √(2 * π))) - s := by
  let a : ℝ := σ / 2
  have ha : a ≠ 0 := div_ne_zero hσ two_ne_zero
  let F : ℝ → ℝ := fun u ↦
    2 * (stdNormCDF a + (u - 1) * stdNormCDF (a * (1 - u)) +
      (Real.exp (-a ^ 2 / 2) - Real.exp (-a ^ 2 * (1 - u) ^ 2 / 2)) /
        (a * √(2 * π))) - u
  have hderiv : ∀ u ∈ uIcc 0 s, HasDerivAt F (discountH σ u) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have hlin : HasDerivAt (fun x : ℝ ↦ a * (1 - x)) (-a) u := by
      convert h1.const_mul a using 1
      ring
    have hcdf : HasDerivAt (fun x : ℝ ↦ stdNormCDF (a * (1 - x)))
        (gaussianPDFReal 0 1 (a * (1 - u)) * (-a)) u :=
      (hasDerivAt_stdNormCDF (a * (1 - u))).comp u hlin
    have hu1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 u := by
      simpa using (hasDerivAt_id u).fun_sub (hasDerivAt_const u (1 : ℝ))
    have hprod := hu1.fun_mul hcdf
    have hexp_arg : HasDerivAt (fun x : ℝ ↦ -a ^ 2 * (1 - x) ^ 2 / 2)
        (a ^ 2 * (1 - u)) u := by
      convert (((h1.pow 2).const_mul (-a ^ 2)).div_const 2) using 1
      ring
    have hterm := (((hasDerivAt_const u (Real.exp (-a ^ 2 / 2))).fun_sub
      hexp_arg.exp).div_const (a * √(2 * π)))
    have hF := (((hasDerivAt_const u (stdNormCDF a)).fun_add hprod).fun_add hterm).const_mul 2
      |>.fun_sub (hasDerivAt_id u)
    have hFeq : (fun i ↦ 2 * (stdNormCDF a + (i - 1) * stdNormCDF (a * (1 - i)) +
        (Real.exp (-a ^ 2 / 2) - Real.exp (-a ^ 2 * (1 - i) ^ 2 / 2)) / (a * √(2 * π))) -
        id i) = F := by
      ext x; simp [F]
    rw [hFeq] at hF
    refine hF.congr_deriv ?_
    rw [discountH_def, gaussianPDFReal_zero_one_eq]
    have hmul : σ * (1 - u) / 2 = a * (1 - u) := by dsimp [a]; ring
    have hsq : -(a * (1 - u)) ^ 2 / 2 = -a ^ 2 * (1 - u) ^ 2 / 2 := by ring
    have hpi : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [hmul, hsq]
    field_simp [ha, hpi]
    ring
  have hint : IntervalIntegrable (discountH σ) volume 0 s :=
    (continuous_discountH σ).intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by
    dsimp [F, a]
    simp only [sub_zero, mul_one, one_pow, zero_sub, neg_one_mul]
    ring
  rw [discountG_def, hftc, hF0, sub_zero]

/-- Closed-form value $g(1)$ (`line 1947`). -/
theorem discountG_one_eq_closedForm {σ : ℝ} (hσ : σ ≠ 0) :
    discountG σ 1 =
      2 * (stdNormCDF (σ / 2) +
        (Real.exp (-(σ / 2) ^ 2 / 2) - 1) / (σ / 2 * √(2 * π))) - 1 := by
  rw [discountG_eq_closedForm hσ 1]
  simp

/-! ### Hazard-curvature ratio $\eta(t) = -h'(t)/h(t)^2$ and unimodality of $h e^{\lambda g}$ -/

/-- The hazard-curvature ratio $\eta(t) = -h'(t) / h(t)^2$. -/
def etaRatio (σ t : ℝ) : ℝ :=
  -discountHDeriv σ t / (discountH σ t) ^ 2

/-- Unfolding lemma for `etaRatio`. -/
theorem etaRatio_def (σ t : ℝ) :
    etaRatio σ t = -discountHDeriv σ t / (discountH σ t) ^ 2 := by
  rfl

/-- For $\sigma > 0$ and $t < 1$, $\eta(t) > 0$. -/
theorem etaRatio_pos {σ t : ℝ} (hσ : 0 < σ) (ht : t < 1) : 0 < etaRatio σ t := by
  rw [etaRatio_def]
  exact div_pos (neg_pos.2 (discountHDeriv_neg hσ t)) (pow_pos (discountH_pos hσ ht) 2)

/-- Continuity of `etaRatio σ` on $(-\infty, 1)$ when $\sigma > 0$. -/
theorem continuousOn_etaRatio_Iio {σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn (etaRatio σ) (Iio 1) := by
  refine ContinuousOn.div (continuous_discountHDeriv σ).neg.continuousOn
    ((continuous_discountH σ).pow 2).continuousOn fun t ht ↦ ?_
  exact pow_ne_zero 2 (discountH_pos hσ ht).ne'

/-- **Strict monotonicity of $\eta$** (`lines 1891–1899`, `2615–2618`): for $\sigma > 0$,
$\eta(t) = -h'(t)/h(t)^2$ is strictly increasing on $(-\infty, 1)$. -/
theorem strictMonoOn_etaRatio_Iio {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (etaRatio σ) (Iio 1) := by
  intro a ha b hb hab
  rw [etaRatio_def, etaRatio_def]
  have hnum_le : -discountHDeriv σ a < -discountHDeriv σ b := by
    rw [discountHDeriv_def, discountHDeriv_def, neg_mul, neg_neg, neg_mul, neg_neg]
    have hpi : 0 < σ / √(2 * π) := div_pos hσ (Real.sqrt_pos.2 (by positivity))
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hpi
    have hlt1 : 1 - b < 1 - a := sub_lt_sub_left hab 1
    have h0b : 0 < 1 - b := sub_pos.2 hb
    have hsq : (1 - b) ^ 2 < (1 - a) ^ 2 := by nlinarith
    have hs2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    nlinarith
  have hden_pos : 0 < (discountH σ b) ^ 2 := pow_pos (discountH_pos hσ hb) 2
  have hden_lt : (discountH σ b) ^ 2 < (discountH σ a) ^ 2 := by
    have ha0 : 0 < discountH σ a := discountH_pos hσ ha
    have hb0 : 0 < discountH σ b := discountH_pos hσ hb
    have hba : discountH σ b < discountH σ a := strictAnti_discountH hσ hab
    nlinarith
  have h1 : -discountHDeriv σ a / (discountH σ a) ^ 2 <
      -discountHDeriv σ a / (discountH σ b) ^ 2 :=
    div_lt_div_of_pos_left (neg_pos.2 (discountHDeriv_neg hσ a)) hden_pos hden_lt
  have h2 : -discountHDeriv σ a / (discountH σ b) ^ 2 <
      -discountHDeriv σ b / (discountH σ b) ^ 2 :=
    div_lt_div_of_pos_right hnum_le hden_pos
  exact h1.trans h2

/-- As $t \to 1^-$, $\eta(t) \to +\infty$ for $\sigma > 0$. -/
theorem tendsto_etaRatio_one_left {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (etaRatio σ) (𝓝[<] 1) atTop := by
  have hnum : Tendsto (fun t ↦ -discountHDeriv σ t) (𝓝[<] 1) (𝓝 (σ / √(2 * π))) := by
    have hc : Continuous (fun t ↦ -discountHDeriv σ t) := (continuous_discountHDeriv σ).neg
    have hlim := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa [discountHDeriv_def] using hlim
  have hden_pos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < (discountH σ t) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact pow_pos (discountH_pos hσ ht) 2
  have hden_zero : Tendsto (fun t ↦ (discountH σ t) ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun t ↦ (discountH σ t) ^ 2) := (continuous_discountH σ).pow 2
    have hlim := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa [discountH_one] using hlim
  have hinv : Tendsto (fun t ↦ ((discountH σ t) ^ 2)⁻¹) (𝓝[<] 1) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hden_zero hden_pos)
  have hmul : Tendsto (fun t ↦ -discountHDeriv σ t * ((discountH σ t) ^ 2)⁻¹) (𝓝[<] 1) atTop :=
    Tendsto.pos_mul_atTop (div_pos hσ (Real.sqrt_pos.2 (by positivity))) hnum hinv
  have hdef : etaRatio σ = fun t ↦ -discountHDeriv σ t * ((discountH σ t) ^ 2)⁻¹ :=
    funext fun t ↦ by simp [etaRatio_def, div_eq_mul_inv]
  rw [hdef]
  exact hmul

/-- Derivative of $t \mapsto h(t) e^{\lambda g(t)}$ (`lines 2603–2605`). -/
theorem hasDerivAt_discountH_mul_exp (σ lam t : ℝ) :
    HasDerivAt (fun s ↦ discountH σ s * Real.exp (lam * discountG σ s))
      (Real.exp (lam * discountG σ t) *
        (discountHDeriv σ t + lam * (discountH σ t) ^ 2)) t := by
  have h1 := hasDerivAt_discountH σ t
  have h2 := ((hasDerivAt_discountG σ t).const_mul lam).exp
  convert h1.fun_mul h2 using 1
  ring

/-- Rewritten derivative sign form: for $t < 1$ and $\sigma > 0$,
$(h(t) e^{\lambda g(t)})' = h(t)^2 e^{\lambda g(t)} (\lambda - \eta(t))$. -/
theorem hasDerivAt_discountH_mul_exp_sub_eta {σ : ℝ} (hσ : 0 < σ) (lam : ℝ)
    {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ discountH σ s * Real.exp (lam * discountG σ s))
      ((discountH σ t) ^ 2 * Real.exp (lam * discountG σ t) * (lam - etaRatio σ t)) t := by
  have hh : discountH σ t ≠ 0 := (discountH_pos hσ ht).ne'
  convert hasDerivAt_discountH_mul_exp σ lam t using 1
  rw [etaRatio_def]
  field_simp [hh]
  ring

/-- If $\lambda \le \eta(a)$ on $[a, b] \subseteq (-\infty, 1]$, then
$t \mapsto h(t) e^{\lambda g(t)}$ is strictly decreasing on $[a, b]$. -/
theorem strictAntiOn_discountH_mul_exp_of_le_etaRatio {σ lam a b : ℝ} (hσ : 0 < σ)
    (ha1 : a < 1) (hb1 : b ≤ 1) (hle : lam ≤ etaRatio σ a) :
    StrictAntiOn (fun t ↦ discountH σ t * Real.exp (lam * discountG σ t)) (Icc a b) := by
  by_cases hab : b ≤ a
  · intro x hx y hy hxy
    exfalso; linarith [hx.1, hy.2, hab]
  · push Not at hab
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) ?_ ?_
    · exact ((continuous_discountH σ).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ)))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : t < 1 := ht.2.trans_le hb1
      rw [(hasDerivAt_discountH_mul_exp_sub_eta hσ lam ht1).deriv]
      have heta : etaRatio σ a < etaRatio σ t :=
        strictMonoOn_etaRatio_Iio hσ ha1 ht1 ht.1
      have hneg : lam - etaRatio σ t < 0 := by linarith
      have hpos : 0 < (discountH σ t) ^ 2 * Real.exp (lam * discountG σ t) :=
        mul_pos (pow_pos (discountH_pos hσ ht1) 2) (Real.exp_pos _)
      exact mul_neg_of_pos_of_neg hpos hneg

/-- If $\eta(b) \le \lambda$ with $b < 1$, then $t \mapsto h(t) e^{\lambda g(t)}$ is strictly
increasing on $[a, b]$. -/
theorem strictMonoOn_discountH_mul_exp_of_etaRatio_le {σ lam a b : ℝ} (hσ : 0 < σ)
    (hb1 : b < 1) (hle : etaRatio σ b ≤ lam) :
    StrictMonoOn (fun t ↦ discountH σ t * Real.exp (lam * discountG σ t)) (Icc a b) := by
  by_cases hab : b ≤ a
  · intro x hx y hy hxy
    exfalso; linarith [hx.1, hy.2, hab]
  · push Not at hab
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ ?_
    · exact ((continuous_discountH σ).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ)))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : t < 1 := ht.2.trans hb1
      rw [(hasDerivAt_discountH_mul_exp_sub_eta hσ lam ht1).deriv]
      have heta : etaRatio σ t < etaRatio σ b :=
        strictMonoOn_etaRatio_Iio hσ ht1 hb1 ht.2
      have hpos1 : 0 < lam - etaRatio σ t := by linarith
      have hpos2 : 0 < (discountH σ t) ^ 2 * Real.exp (lam * discountG σ t) :=
        mul_pos (pow_pos (discountH_pos hσ ht1) 2) (Real.exp_pos _)
      exact mul_pos hpos2 hpos1

/-- **Unimodality endpoint-minimum principle on $[a, b] \subseteq (-\infty, 1)$**:
if $\sigma > 0$, $a < t < b < 1$, then $h(t)e^{\lambda g(t)} >
\min\{h(a)e^{\lambda g(a)}, h(b)e^{\lambda g(b)}\}$. -/
theorem discountH_mul_exp_min_endpoints {σ lam a b t : ℝ} (hσ : 0 < σ)
    (hat : a < t) (htb : t < b) (hb1 : b < 1) :
    min (discountH σ a * Real.exp (lam * discountG σ a))
        (discountH σ b * Real.exp (lam * discountG σ b)) <
      discountH σ t * Real.exp (lam * discountG σ t) := by
  have ht1 : t < 1 := htb.trans hb1
  by_cases hle : lam ≤ etaRatio σ t
  · have hanti := strictAntiOn_discountH_mul_exp_of_le_etaRatio hσ ht1 hb1.le hle
    exact lt_of_le_of_lt (min_le_right _ _)
      (hanti (left_mem_Icc.2 htb.le) (right_mem_Icc.2 htb.le) htb)
  · push Not at hle
    have hmono := strictMonoOn_discountH_mul_exp_of_etaRatio_le (a := a) hσ ht1 hle.le
    exact lt_of_le_of_lt (min_le_left _ _)
      (hmono (left_mem_Icc.2 hat.le) (right_mem_Icc.2 hat.le) hat)

/-- Exact characterization of $h(t) e^{\lambda g(t)} > h(b) e^{\lambda g(b)}$ on $[a, b)$ for
$a < b < 1$: it holds for all $t \in [a, b)$ iff it holds at the left endpoint $t = a$. -/
theorem forall_discountH_mul_exp_gt_iff {σ lam a b : ℝ} (hσ : 0 < σ)
    (hab : a < b) (hb1 : b < 1) :
    (∀ t ∈ Ico a b,
      discountH σ b * Real.exp (lam * discountG σ b) <
        discountH σ t * Real.exp (lam * discountG σ t)) ↔
      discountH σ b * Real.exp (lam * discountG σ b) <
        discountH σ a * Real.exp (lam * discountG σ a) := by
  refine ⟨fun h ↦ h a ⟨le_rfl, hab⟩, fun ha t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact ha
  · have hmin : discountH σ b * Real.exp (lam * discountG σ b) ≤
        min (discountH σ a * Real.exp (lam * discountG σ a))
          (discountH σ b * Real.exp (lam * discountG σ b)) :=
      le_min ha.le le_rfl
    exact hmin.trans_lt (discountH_mul_exp_min_endpoints hσ hat ht.2 hb1)

/-- If $h(a) e^{\lambda g(a)} \ge h(b) e^{\lambda g(b)}$ with $a < b < 1$ and $\sigma > 0$, then
necessarily $\lambda < \eta(b)$. -/
theorem lt_etaRatio_of_discountH_mul_exp_le {σ lam a b : ℝ} (hσ : 0 < σ)
    (hab : a < b) (hb1 : b < 1)
    (hle : discountH σ b * Real.exp (lam * discountG σ b) ≤
      discountH σ a * Real.exp (lam * discountG σ a)) :
    lam < etaRatio σ b := by
  by_contra hge
  push Not at hge
  have hmono := strictMonoOn_discountH_mul_exp_of_etaRatio_le (a := a) hσ hb1 hge
  have hlt := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  linarith

end Papers.arxiv_2210_11315
