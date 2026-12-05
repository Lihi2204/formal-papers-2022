module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Edge Scaling Function and Incomplete Gamma/Beta Asymptotics for 2D Coulomb Gases

This module develops, under standard Lean axioms, the special-function identities and asymptotic
estimates underlying the number-variance universality and solvable-ensemble analyses for
rotational invariant two-dimensional Coulomb gases:

1. **Universal edge scaling function (`edgeScalingFun`)**: integrability of
   `erfc t * erfc (-t) = 1 - erf t ^ 2` on `ℝ` and `(-∞, S]`, the closed-form evaluation of
   `edgeScalingFun S`, its derivative, strict monotonicity, range `(0, 1)`, value `1 / 2` at `0`,
   limits `0` and `1` at `∓∞`, and the full-line integral `∫ t, (1 - erf t ^ 2) / 4 = 1 / √(2π)`.
2. **Incomplete Gamma identities and all-orders Ginibre expansion**: exact interval integral of
   `Real.regularizedUpperGamma N`, infinite series evaluations of `TauCeti.regularizedGamma` over
   all positive integers and all positive even integers, the recursively defined polynomial family
   `ginibrePolyB` (`b_k`), the all-orders Poincaré asymptotic expansion of
   `TauCeti.regularizedGamma N (x * N)` for `x ∈ (0, 1)`, and the Chernoff-type upper bound on
   `Real.regularizedUpperGamma N (N * (1 + x))` for `1 ≤ N` and `0 < x`.
3. **Small-argument incomplete Gamma asymptotics and Beta-to-Gamma Poisson limits**: sharp
   two-sided power bounds and `z → 0⁺` asymptotic equivalence for `TauCeti.regularizedGamma α z`
   and its lattice-shifted infinite sums, uniform convergence of
   `TauCeti.regularizedIncompleteBeta α M (u / M)` to `TauCeti.regularizedGamma α u` on compact
   intervals `[0, u_max]` as `M → +∞`, and the uniform summable product bound on
   `TauCeti.regularizedIncompleteBeta k (M + 1) x` across `k ≥ 1` for `M ≥ 4 * Λ` and
   `0 ≤ x ≤ Λ / M`.

## Main declarations (in `Papers.arxiv_2206_08815`)

* `erfc_mul_erfc_neg`, `integrable_one_sub_erf_sq`, `integrable_erfc_mul_erfc_neg`,
  `integrableOn_erfc_mul_erfc_neg_Iic`, `edgeScalingFun`, `edgeScalingFun_def`,
  `edgeScalingFun_eq_closedForm`, `hasDerivAt_edgeScalingFun`, `continuous_edgeScalingFun`,
  `edgeScalingFun_zero`, `tendsto_edgeScalingFun_atBot`, `tendsto_edgeScalingFun_atTop`,
  `edgeScalingFun_pos`, `edgeScalingFun_lt_one`, `strictMono_edgeScalingFun`,
  `integral_one_sub_erf_sq_div_four`.
* `integral_regularizedUpperGamma_eq_sum`, `integral_regularizedUpperGamma`,
  `integral_regularizedUpperGamma_eq_regularizedGamma`, `sum_range_regularizedGamma_add_one`,
  `hasSum_regularizedGamma_add_one`, `tsum_regularizedGamma_add_one`,
  `hasSum_regularizedGamma_two_mul_add_two`, `tsum_regularizedGamma_two_mul_add_two`,
  `ginibrePolyB`, `ginibrePolyB_zero_def`, `ginibrePolyB_succ_def`, `ginibrePolynomial`,
  `ginibrePolynomial_zero`, `ginibrePolynomial_succ`, `ginibrePolyB_eq_eval`,
  `contDiff_ginibrePolyB`, `ginibrePolyB_zero`, `ginibrePolyB_one`, `ginibrePolyB_two`,
  `isBigO_regularizedGamma_mul_natCast_sub_sum`, `regularizedUpperGamma_mul_one_add_le_exp`.
* `regularizedGamma_bounds`, `isEquivalent_regularizedGamma_nhdsGT_zero`,
  `summable_regularizedGamma_add_mul`,
  `summable_regularizedGamma_mul_regularizedUpperGamma_add_mul`,
  `isEquivalent_tsum_regularizedGamma_nhdsGT_zero`,
  `isEquivalent_tsum_regularizedGamma_mul_regularizedUpperGamma_nhdsGT_zero`,
  `tendstoUniformlyOn_regularizedIncompleteBeta_div`, `tendsto_regularizedIncompleteBeta_div`,
  `tendsto_regularizedIncompleteBeta_of_tendsto_mul`,
  `regularizedIncompleteBeta_natCast_le_prod`,
  `regularizedIncompleteBeta_natCast_le_prod_quarter`, `summable_prod_div_add_quarter`,
  `summable_prod_div_add_div`.

## Source correspondence

* `ABEv2.tex`:
  - Eq. `\eqref{f(SS)}` (line 436), line 442, Eq. `\eqref{erf int real axis}` (lines 1354–1358),
    and lines 1372–1379: `edgeScalingFun`, `edgeScalingFun_eq_closedForm`,
    `tendsto_edgeScalingFun_atTop`, `integral_one_sub_erf_sq_div_four`.
  - Eq. `\eqref{bk functions}` (line 1178), lines 1247–1282, and Eq. `\eqref{sum of P}`
    (line 1297): `ginibrePolyB`, `integral_regularizedUpperGamma`,
    `isBigO_regularizedGamma_mul_natCast_sub_sum`, `tsum_regularizedGamma_add_one`,
    `tsum_regularizedGamma_two_mul_add_two`.
  - Lines 513–518 (`\eqref{EVMLsmallT}`): `regularizedGamma_bounds`,
    `isEquivalent_regularizedGamma_nhdsGT_zero`, `isEquivalent_tsum_regularizedGamma_nhdsGT_zero`,
    `isEquivalent_tsum_regularizedGamma_mul_regularizedUpperGamma_nhdsGT_zero`.
  - Lines 1724–1776: `tendstoUniformlyOn_regularizedIncompleteBeta_div`,
    `tendsto_regularizedIncompleteBeta_of_tendsto_mul`,
    `regularizedIncompleteBeta_natCast_le_prod`, `summable_prod_div_add_quarter`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2206_08815

/-! ### 1. Universal edge scaling function `edgeScalingFun` -/

/-- Algebraic complement product identity `erfc t * erfc (-t) = 1 - erf t ^ 2`. -/
theorem erfc_mul_erfc_neg (t : ℝ) :
    TauCeti.Real.erfc t * TauCeti.Real.erfc (-t) = 1 - TauCeti.Real.erf t ^ 2 := by
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]; ring

private lemma one_sub_erf_sq_nonneg (t : ℝ) : 0 ≤ 1 - TauCeti.Real.erf t ^ 2 := by
  rw [← erfc_mul_erfc_neg]
  exact mul_nonneg (TauCeti.Real.erfc_pos t).le (TauCeti.Real.erfc_pos (-t)).le

private lemma one_sub_erf_sq_le_gaussian (t : ℝ) :
    1 - TauCeti.Real.erf t ^ 2 ≤
      max (Real.exp 1) (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2) := by
  rcases le_or_gt |t| 1 with ht | ht
  · have ht2 : t ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc
      1 - TauCeti.Real.erf t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (TauCeti.Real.erf t)]
      _ ≤ Real.exp 1 * Real.exp (-t ^ 2) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      _ ≤ max (Real.exp 1) (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hpos : 0 < |t| := zero_lt_one.trans ht
    have hsq_erf : TauCeti.Real.erf |t| ^ 2 = TauCeti.Real.erf t ^ 2 := by
      rcases le_total 0 t with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, TauCeti.Real.erf_neg, neg_sq]
    have herfc_lt := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hpos
    rw [TauCeti.Real.erfcAsympSum_def] at herfc_lt
    simp only [Nat.mul_zero, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one, sq_abs] at herfc_lt
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have herfc_le : TauCeti.Real.erfc |t| ≤ Real.exp (-t ^ 2) / Real.sqrt Real.pi := by
      refine herfc_lt.le.trans ((div_le_div_iff₀ (mul_pos hpi_pos hpos) hpi_pos).mpr ?_)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hpi_pos.le ht.le) (Real.exp_pos _).le
    calc
      1 - TauCeti.Real.erf t ^ 2 = TauCeti.Real.erfc |t| * TauCeti.Real.erfc (-|t|) := by
        rw [← hsq_erf, erfc_mul_erfc_neg]
      _ ≤ (Real.exp (-t ^ 2) / Real.sqrt Real.pi) * 2 :=
        mul_le_mul herfc_le (TauCeti.Real.erfc_lt_two (-|t|)).le
          (TauCeti.Real.erfc_pos _).le (by positivity)
      _ = (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2) := by ring
      _ ≤ max (Real.exp 1) (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Full-line integrability of `1 - erf t ^ 2`. -/
theorem integrable_one_sub_erf_sq : Integrable (fun t : ℝ ↦ 1 - TauCeti.Real.erf t ^ 2) := by
  have hg : Integrable
      (fun t : ℝ ↦ max (Real.exp 1) (2 / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul
      (max (Real.exp 1) (2 / Real.sqrt Real.pi))
  refine hg.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (one_sub_erf_sq_nonneg t)]
  exact one_sub_erf_sq_le_gaussian t

/-- Full-line integrability of `erfc t * erfc (-t)`. -/
theorem integrable_erfc_mul_erfc_neg :
    Integrable (fun t : ℝ ↦ TauCeti.Real.erfc t * TauCeti.Real.erfc (-t)) :=
  integrable_one_sub_erf_sq.congr (Eventually.of_forall fun t ↦ (erfc_mul_erfc_neg t).symm)

/-- Integrability of `erfc t * erfc (-t)` on every lower half-line `(-∞, S]`. -/
theorem integrableOn_erfc_mul_erfc_neg_Iic (S : ℝ) :
    IntegrableOn (fun t : ℝ ↦ TauCeti.Real.erfc t * TauCeti.Real.erfc (-t)) (Iic S) :=
  integrable_erfc_mul_erfc_neg.integrableOn

/-- Universal edge scaling function
`f(S) = √(2π) * ∫ t in Set.Iic S, erfc t * erfc (-t) / 4` governing the edge number variance. -/
def edgeScalingFun (S : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ t in Iic S, TauCeti.Real.erfc t * TauCeti.Real.erfc (-t) / 4

/-- Defining formula for `edgeScalingFun`. -/
theorem edgeScalingFun_def (S : ℝ) :
    edgeScalingFun S =
      Real.sqrt (2 * Real.pi) *
        ∫ t in Iic S, TauCeti.Real.erfc t * TauCeti.Real.erfc (-t) / 4 := by rfl

private def edgeClosedForm (S : ℝ) : ℝ :=
  TauCeti.Real.erfc (-Real.sqrt 2 * S) / 2 -
    Real.exp (-S ^ 2) / Real.sqrt 2 * TauCeti.Real.erf S +
    Real.sqrt (Real.pi / 2) * S * (TauCeti.Real.erfc S * TauCeti.Real.erfc (-S) / 2)

private lemma hasDerivAt_edgeClosedForm (S : ℝ) :
    HasDerivAt edgeClosedForm
      (Real.sqrt (2 * Real.pi) * (TauCeti.Real.erfc S * TauCeti.Real.erfc (-S) / 4)) S := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ TauCeti.Real.erfc (-Real.sqrt 2 * x) / 2)
      ((-(2 / Real.sqrt Real.pi * Real.exp (-(-Real.sqrt 2 * S) ^ 2))) * (-Real.sqrt 2) / 2) S :=
    (((TauCeti.Real.hasDerivAt_erfc (-Real.sqrt 2 * S)).comp S
      ((hasDerivAt_id S).const_mul (-Real.sqrt 2))).div_const 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2) / Real.sqrt 2 * TauCeti.Real.erf x)
      ((Real.exp (-S ^ 2) * (-(2 * S)) / Real.sqrt 2) * TauCeti.Real.erf S +
        (Real.exp (-S ^ 2) / Real.sqrt 2) * (2 / Real.sqrt Real.pi * Real.exp (-S ^ 2))) S := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2))
        (Real.exp (-S ^ 2) * (-(2 * S))) S := by simpa using ((hasDerivAt_pow 2 S).neg).exp
    exact (hexp.div_const (Real.sqrt 2)).mul (TauCeti.Real.hasDerivAt_erf S)
  have hd3 : HasDerivAt
      (fun x : ℝ ↦ Real.sqrt (Real.pi / 2) * x *
        (TauCeti.Real.erfc x * TauCeti.Real.erfc (-x) / 2))
      (Real.sqrt (Real.pi / 2) * (1 - TauCeti.Real.erf S ^ 2) / 2 +
        Real.sqrt (Real.pi / 2) * S *
          (-(2 * TauCeti.Real.erf S * (2 / Real.sqrt Real.pi * Real.exp (-S ^ 2))) / 2)) S := by
    have hfun : (fun x : ℝ ↦ Real.sqrt (Real.pi / 2) * x *
        (TauCeti.Real.erfc x * TauCeti.Real.erfc (-x) / 2)) =
        fun x : ℝ ↦ (Real.sqrt (Real.pi / 2) * x) * ((1 - TauCeti.Real.erf x ^ 2) / 2) := by
      ext x; rw [erfc_mul_erfc_neg]
    rw [hfun]
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.sqrt (Real.pi / 2) * x)
        (Real.sqrt (Real.pi / 2)) S := by
      simpa using (hasDerivAt_id S).const_mul (Real.sqrt (Real.pi / 2))
    have hsq : HasDerivAt (fun x : ℝ ↦ (1 - TauCeti.Real.erf x ^ 2) / 2)
        (-(2 * TauCeti.Real.erf S * (2 / Real.sqrt Real.pi * Real.exp (-S ^ 2))) / 2) S := by
      simpa only [Pi.pow_apply] using
        ((((TauCeti.Real.hasDerivAt_erf S).pow 2).const_sub 1).div_const 2).congr_deriv (by ring)
    exact (hlin.mul hsq).congr_deriv (by ring)
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  have hsq2 : (-Real.sqrt 2 * S) ^ 2 = 2 * S ^ 2 := by
    rw [mul_pow, neg_sq, Real.sq_sqrt zero_le_two]
  have hexp2 : Real.exp (-(2 * S ^ 2)) = Real.exp (-S ^ 2) * Real.exp (-S ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hr2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [hsq2, hexp2, erfc_mul_erfc_neg, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two]
  field_simp [hpi, hr2]
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
  ring_nf; rw [Real.sq_sqrt Real.pi_pos.le]; ring

private lemma tendsto_mul_one_sub_erf_sq_atTop :
    Tendsto (fun x : ℝ ↦ x * (1 - TauCeti.Real.erf x ^ 2)) atTop (𝓝 0) := by
  let C := max (Real.exp 1) (2 / Real.sqrt Real.pi)
  have hexp : Tendsto (fun x : ℝ ↦ C * (x ^ (1 : ℕ) * Real.exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [Real.norm_of_nonneg (mul_nonneg hx0 (one_sub_erf_sq_nonneg x)), pow_one]
  calc
    x * (1 - TauCeti.Real.erf x ^ 2) ≤ x * (C * Real.exp (-x ^ 2)) :=
      mul_le_mul_of_nonneg_left (one_sub_erf_sq_le_gaussian x) hx0
    _ = C * (x * Real.exp (-x ^ 2)) := by ring
    _ ≤ C * (x * Real.exp (-x)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx0) (by positivity)

private lemma tendsto_edgeClosedForm_atBot : Tendsto edgeClosedForm atBot (𝓝 0) := by
  have ht1 : Tendsto (fun S : ℝ ↦ TauCeti.Real.erfc (-Real.sqrt 2 * S) / 2) atBot (𝓝 0) := by
    have hlin : Tendsto (fun S : ℝ ↦ -Real.sqrt 2 * S) atBot atTop :=
      (tendsto_neg_atBot_atTop.const_mul_atTop (Real.sqrt_pos.mpr two_pos)).congr fun S ↦ by ring
    have hc := (TauCeti.Real.tendsto_erfc_atTop.comp hlin).div_const 2
    rwa [zero_div] at hc
  have ht2 : Tendsto
      (fun S : ℝ ↦ Real.exp (-S ^ 2) / Real.sqrt 2 * TauCeti.Real.erf S) atBot (𝓝 0) := by
    have hsq : Tendsto (fun S : ℝ ↦ -S ^ 2) atBot atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        tendsto_neg_atBot_atTop)).congr fun S ↦ by simp
    have hc := ((Real.tendsto_exp_atBot.comp hsq).div_const (Real.sqrt 2)).mul
      TauCeti.Real.tendsto_erf_atBot
    rwa [zero_div, zero_mul] at hc
  have ht3 : Tendsto
      (fun S : ℝ ↦ Real.sqrt (Real.pi / 2) * S *
        (TauCeti.Real.erfc S * TauCeti.Real.erfc (-S) / 2)) atBot (𝓝 0) := by
    have h := (tendsto_mul_one_sub_erf_sq_atTop.comp tendsto_neg_atBot_atTop).const_mul
      (-Real.sqrt (Real.pi / 2) / 2)
    rw [mul_zero] at h
    exact h.congr fun S ↦ by
      simp only [Function.comp_apply, TauCeti.Real.erf_neg, neg_sq, erfc_mul_erfc_neg]; ring
  have h := (ht1.sub ht2).add ht3
  rw [sub_zero, add_zero] at h
  exact h

private lemma tendsto_edgeClosedForm_atTop : Tendsto edgeClosedForm atTop (𝓝 1) := by
  have ht1 : Tendsto (fun S : ℝ ↦ TauCeti.Real.erfc (-Real.sqrt 2 * S) / 2) atTop (𝓝 1) := by
    have hlin : Tendsto (fun S : ℝ ↦ -Real.sqrt 2 * S) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr two_pos))).congr
        fun S ↦ by simp
    have hc := (TauCeti.Real.tendsto_erfc_atBot.comp hlin).div_const 2
    rwa [div_self two_ne_zero] at hc
  have ht2 : Tendsto
      (fun S : ℝ ↦ Real.exp (-S ^ 2) / Real.sqrt 2 * TauCeti.Real.erf S) atTop (𝓝 0) := by
    have hsq : Tendsto (fun S : ℝ ↦ -S ^ 2) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hc := ((Real.tendsto_exp_atBot.comp hsq).div_const (Real.sqrt 2)).mul
      TauCeti.Real.tendsto_erf_atTop
    rwa [zero_div, zero_mul] at hc
  have ht3 : Tendsto
      (fun S : ℝ ↦ Real.sqrt (Real.pi / 2) * S *
        (TauCeti.Real.erfc S * TauCeti.Real.erfc (-S) / 2)) atTop (𝓝 0) := by
    have h := tendsto_mul_one_sub_erf_sq_atTop.const_mul (Real.sqrt (Real.pi / 2) / 2)
    rw [mul_zero] at h
    exact h.congr fun S ↦ by rw [erfc_mul_erfc_neg]; ring
  have h := (ht1.sub ht2).add ht3
  rw [sub_zero, add_zero] at h
  exact h

/-- Closed-form evaluation of `edgeScalingFun` in terms of `erf`, `erfc`, and Gaussian weights. -/
theorem edgeScalingFun_eq_closedForm (S : ℝ) :
    edgeScalingFun S = TauCeti.Real.erfc (-Real.sqrt 2 * S) / 2 -
      Real.exp (-S ^ 2) / Real.sqrt 2 * TauCeti.Real.erf S +
      Real.sqrt (Real.pi / 2) * S * (TauCeti.Real.erfc S * TauCeti.Real.erfc (-S) / 2) := by
  have hint := ((integrableOn_erfc_mul_erfc_neg_Iic S).div_const 4).const_mul
    (Real.sqrt (2 * Real.pi))
  have hftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_edgeClosedForm t) hint tendsto_edgeClosedForm_atBot
  rwa [MeasureTheory.integral_const_mul, sub_zero] at hftc

/-- Derivative of `edgeScalingFun`. -/
theorem hasDerivAt_edgeScalingFun (S : ℝ) :
    HasDerivAt edgeScalingFun
      (Real.sqrt (2 * Real.pi) * (TauCeti.Real.erfc S * TauCeti.Real.erfc (-S) / 4)) S := by
  rw [funext edgeScalingFun_eq_closedForm]; exact hasDerivAt_edgeClosedForm S

/-- Continuity of `edgeScalingFun`. -/
@[fun_prop]
theorem continuous_edgeScalingFun : Continuous edgeScalingFun :=
  Differentiable.continuous fun S ↦ (hasDerivAt_edgeScalingFun S).differentiableAt

/-- At the origin, `edgeScalingFun 0 = 1 / 2`. -/
@[simp]
theorem edgeScalingFun_zero : edgeScalingFun 0 = 1 / 2 := by rw [edgeScalingFun_eq_closedForm]; simp

/-- `edgeScalingFun S` tends to `0` as `S → -∞`. -/
theorem tendsto_edgeScalingFun_atBot : Tendsto edgeScalingFun atBot (𝓝 0) := by
  rw [funext edgeScalingFun_eq_closedForm]; exact tendsto_edgeClosedForm_atBot

/-- `edgeScalingFun S` tends to `1` as `S → +∞`. -/
theorem tendsto_edgeScalingFun_atTop : Tendsto edgeScalingFun atTop (𝓝 1) := by
  rw [funext edgeScalingFun_eq_closedForm]; exact tendsto_edgeClosedForm_atTop

/-- `edgeScalingFun` is strictly increasing on `ℝ`. -/
theorem strictMono_edgeScalingFun : StrictMono edgeScalingFun :=
  strictMono_of_hasDerivAt_pos hasDerivAt_edgeScalingFun fun S ↦ by
    have h1 := TauCeti.Real.erfc_pos S; have h2 := TauCeti.Real.erfc_pos (-S); positivity

/-- `edgeScalingFun S` is strictly positive for every `S : ℝ`. -/
theorem edgeScalingFun_pos (S : ℝ) : 0 < edgeScalingFun S := by
  refine (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Iic fun t _ ↦ ?_)).trans_lt
    (strictMono_edgeScalingFun (sub_one_lt S))
  have h1 := TauCeti.Real.erfc_pos t; have h2 := TauCeti.Real.erfc_pos (-t); positivity

/-- `edgeScalingFun S` is strictly bounded above by `1` for every `S : ℝ`. -/
theorem edgeScalingFun_lt_one (S : ℝ) : edgeScalingFun S < 1 :=
  (strictMono_edgeScalingFun (lt_add_one S)).trans_le <|
    ge_of_tendsto tendsto_edgeScalingFun_atTop <|
      eventually_atTop.2 ⟨S + 1, fun _ hy ↦ strictMono_edgeScalingFun.monotone hy⟩

/-- Full-line integral `∫ t : ℝ, (1 - erf t ^ 2) / 4 = 1 / √(2π)`. -/
theorem integral_one_sub_erf_sq_div_four :
    (∫ t : ℝ, (1 - TauCeti.Real.erf t ^ 2) / 4) = 1 / Real.sqrt (2 * Real.pi) := by
  have hderiv : ∀ t : ℝ, HasDerivAt edgeClosedForm
      (Real.sqrt (2 * Real.pi) * ((1 - TauCeti.Real.erf t ^ 2) / 4)) t := fun t ↦ by
    rw [← erfc_mul_erfc_neg]; exact hasDerivAt_edgeClosedForm t
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    ((integrable_one_sub_erf_sq.div_const 4).const_mul (Real.sqrt (2 * Real.pi)))
    tendsto_edgeClosedForm_atBot tendsto_edgeClosedForm_atTop
  rw [MeasureTheory.integral_const_mul, sub_zero] at hftc
  exact eq_div_of_mul_eq (by positivity) (by linarith)

/-! ### 2. Incomplete Gamma identities and all-orders Ginibre asymptotic series -/

private lemma hasSum_pow_div_factorial (y : ℝ) :
    HasSum (fun n : ℕ ↦ y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y).congr fun _ ↦ by
    simp [div_eq_inv_mul, mul_comm]

private lemma sum_pow_div_factorial_le_exp {y : ℝ} (hy : 0 ≤ y) (s : Finset ℕ) :
    ∑ k ∈ s, y ^ k / (k.factorial : ℝ) ≤ Real.exp y :=
  (hasSum_pow_div_factorial y).summable.sum_le_tsum s
    (fun _ _ ↦ by positivity) |>.trans_eq (hasSum_pow_div_factorial y).tsum_eq

private lemma integral_exp_neg_mul_pow_div_factorial (k : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) =
      TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) b := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hb,
    Nat.cast_succ, add_sub_cancel_right, Real.Gamma_nat_eq_factorial,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := (Set.uIcc_of_le hb ▸ hx).1
  rw [Real.rpow_natCast]; ring

/-- Finite sum of `TauCeti.regularizedGamma (k + 1) b` as an interval integral of
`Real.regularizedUpperGamma N`. -/
theorem integral_regularizedUpperGamma_eq_sum {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, Real.regularizedUpperGamma (N : ℝ) x) =
      ∑ k ∈ Finset.range N, TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) b := by
  have hN0 : N ≠ 0 := by omega
  have hsum_int : ∀ n : ℕ,
      (∫ x in (0 : ℝ)..b, ∑ k ∈ Finset.range n, Real.exp (-x) * (x ^ k / (k.factorial : ℝ))) =
        ∑ k ∈ Finset.range n, TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) b := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
        ih, integral_exp_neg_mul_pow_div_factorial n hb]
  rw [← hsum_int N]
  exact intervalIntegral.integral_congr fun x hx ↦ by
    rw [Real.regularizedUpperGamma_natCast hN0 (Set.uIcc_of_le hb ▸ hx).1, Finset.mul_sum]

/-- Exact interval integral of `Real.regularizedUpperGamma N` over `[0, b]` for `1 ≤ N` and
`0 ≤ b`. -/
theorem integral_regularizedUpperGamma {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, Real.regularizedUpperGamma (N : ℝ) x) =
      (N : ℝ) + (b - (N : ℝ)) * Real.regularizedUpperGamma (N : ℝ) b -
        b ^ N * Real.exp (-b) / ((N - 1).factorial : ℝ) := by
  rw [integral_regularizedUpperGamma_eq_sum hN hb]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.sub_self,
      Nat.factorial_zero, div_one, pow_one]
    rw [TauCeti.regularizedGamma_one hb, Real.regularizedUpperGamma_one_left hb]; ring
  | succ m ih =>
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Finset.sum_range_succ, ih (Nat.succ_pos m),
      show ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    have hP : TauCeti.regularizedGamma (((m + 1 : ℕ) : ℝ) + 1) b =
        1 - Real.regularizedUpperGamma (((m + 1 : ℕ) : ℝ) + 1) b := by
      rw [Real.regularizedUpperGamma_eq_one_sub (by positivity)]; ring
    have hrec := Real.regularizedUpperGamma_add_one (s := ((m + 1 : ℕ) : ℝ)) hm_pos hb
    rw [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hrec
    have hQ : Real.regularizedUpperGamma ((m + 1 : ℕ) : ℝ) b =
        Real.regularizedUpperGamma (((m + 1 : ℕ) : ℝ) + 1) b -
          b ^ (m + 1) * Real.exp (-b) / ((m + 1).factorial : ℝ) := by linarith
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hP, hQ]; simp only [Nat.add_sub_cancel]
    rw [hfac, pow_succ b (m + 1)]; field_simp [hfac_ne, hm_pos.ne']; ring

/-- Equivalent `TauCeti.regularizedGamma` form of the interval integral of
`Real.regularizedUpperGamma N` over `[0, b]`. -/
theorem integral_regularizedUpperGamma_eq_regularizedGamma {N : ℕ} (hN : 1 ≤ N) {b : ℝ}
    (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, Real.regularizedUpperGamma (N : ℝ) x) =
      b + ((N : ℝ) - b) * TauCeti.regularizedGamma (N : ℝ) b -
        b ^ N * Real.exp (-b) / ((N - 1).factorial : ℝ) := by
  rw [integral_regularizedUpperGamma hN hb,
    Real.regularizedUpperGamma_eq_one_sub (Nat.cast_pos.mpr (by omega)) b]; ring

/-- Closed form for the finite sum `∑ k < N, TauCeti.regularizedGamma (k + 1) b` (`1 ≤ N`,
`0 ≤ b`). -/
theorem sum_range_regularizedGamma_add_one {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 ≤ b) :
    ∑ k ∈ Finset.range N, TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) b =
      b + ((N : ℝ) - b) * TauCeti.regularizedGamma (N : ℝ) b -
        b ^ N * Real.exp (-b) / ((N - 1).factorial : ℝ) := by
  rw [← integral_regularizedUpperGamma_eq_sum hN hb,
    integral_regularizedUpperGamma_eq_regularizedGamma hN hb]

/-- Two-sided small-argument bounds for `TauCeti.regularizedGamma α z` (`0 < α`, `0 ≤ z`). -/
theorem regularizedGamma_bounds {α z : ℝ} (hα : 0 < α) (hz : 0 ≤ z) :
    Real.exp (-z) * (z ^ α / Real.Gamma (α + 1)) ≤ TauCeti.regularizedGamma α z ∧
      TauCeti.regularizedGamma α z ≤ z ^ α / Real.Gamma (α + 1) := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hz]
  have hint_f := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < α - 1) 0 z
  have hint_p := intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < α - 1)
    (a := 0) (b := z)
  have hp_val : (∫ t in (0 : ℝ)..z, t ^ (α - 1)) = z ^ α / α := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero]
  have hGamma : α * Real.Gamma α = Real.Gamma (α + 1) := (Real.Gamma_add_one hα.ne').symm
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  constructor
  · have hlo : (∫ t in (0 : ℝ)..z, Real.exp (-z) * t ^ (α - 1)) ≤
        ∫ t in (0 : ℝ)..z, t ^ (α - 1) * Real.exp (-t) :=
      intervalIntegral.integral_mono_on hz (hint_p.const_mul _) hint_f fun t ht ↦ by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2]))
          (Real.rpow_nonneg ht.1 _)
    rw [intervalIntegral.integral_const_mul, hp_val] at hlo
    calc
      Real.exp (-z) * (z ^ α / Real.Gamma (α + 1))
        = (Real.exp (-z) * (z ^ α / α)) / Real.Gamma α := by
          rw [← hGamma]; field_simp [hα.ne', hG_pos.ne']
      _ ≤ (∫ t in (0 : ℝ)..z, t ^ (α - 1) * Real.exp (-t)) / Real.Gamma α :=
          div_le_div_of_nonneg_right hlo hG_pos.le
  · have hhi : (∫ t in (0 : ℝ)..z, t ^ (α - 1) * Real.exp (-t)) ≤ ∫ t in (0 : ℝ)..z, t ^ (α - 1) :=
      intervalIntegral.integral_mono_on hz hint_f hint_p fun t ht ↦
        mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
          (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
    rw [hp_val] at hhi
    exact (div_le_div_of_nonneg_right hhi hG_pos.le).trans_eq (by rw [div_div, hGamma])

/-- For `0 ≤ x`, the series `∑_{k ≥ 0} P(k + 1, x)` has sum `x`. -/
theorem hasSum_regularizedGamma_add_one {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) x) x := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ TauCeti.regularizedGamma_nonneg _ _,
    ← tendsto_add_atTop_iff_nat 1]
  have hpow0 : Tendsto (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (hasSum_pow_div_factorial x).summable.tendsto_atTop_zero
  have hpow1 : Tendsto (fun m : ℕ ↦ x ^ (m + 1) / ((m + 1).factorial : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpow0
  have ht1 : Tendsto
      (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) - x) * TauCeti.regularizedGamma ((m + 1 : ℕ) : ℝ) x)
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun m : ℕ ↦ x * (x ^ m / (m.factorial : ℝ)) +
        x * (x ^ (m + 1) / ((m + 1).factorial : ℝ))) atTop (𝓝 0) := by
      simpa using (hpow0.const_mul x).add (hpow1.const_mul x)
    refine squeeze_zero_norm' (Eventually.of_forall fun m ↦ ?_) hmaj
    have hP0 := TauCeti.regularizedGamma_nonneg ((m + 1 : ℕ) : ℝ) x
    have hPle : TauCeti.regularizedGamma ((m + 1 : ℕ) : ℝ) x ≤
        x ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      have hb := (regularizedGamma_bounds (α := ((m + 1 : ℕ) : ℝ)) (by positivity) hx).2
      rwa [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
    have habs : |((m + 1 : ℕ) : ℝ) - x| ≤ ((m + 1 : ℕ) : ℝ) + x :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hx])
    have hid : (((m + 1 : ℕ) : ℝ) + x) * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) =
        x * (x ^ m / (m.factorial : ℝ)) + x * (x ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      rw [pow_succ x m, Nat.factorial_succ, Nat.cast_mul]
      field_simp [(by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]
    exact (mul_le_mul habs hPle hP0 (by positivity)).trans_eq hid
  have ht2 : Tendsto (fun m : ℕ ↦ x ^ (m + 1) * Real.exp (-x) / (m.factorial : ℝ)) atTop (𝓝 0) := by
    have h := hpow0.const_mul (x * Real.exp (-x)); rw [mul_zero] at h
    exact h.congr fun m ↦ by rw [pow_succ]; ring
  have hlim : Tendsto
      (fun m : ℕ ↦ x + (((m + 1 : ℕ) : ℝ) - x) * TauCeti.regularizedGamma ((m + 1 : ℕ) : ℝ) x -
        x ^ (m + 1) * Real.exp (-x) / (m.factorial : ℝ)) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds.add ht1).sub ht2
  exact hlim.congr fun m ↦ (sum_range_regularizedGamma_add_one (Nat.succ_pos m) hx).symm

/-- For `0 ≤ x`, `∑' k : ℕ, P(k + 1, x) = x`. -/
theorem tsum_regularizedGamma_add_one {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, TauCeti.regularizedGamma ((k + 1 : ℕ) : ℝ) x) = x :=
  (hasSum_regularizedGamma_add_one hx).tsum_eq

private lemma sum_range_two_mul_regularizedGamma (N : ℕ) (y : ℝ) :
    ∑ j ∈ Finset.range (2 * N), TauCeti.regularizedGamma ((j + 1 : ℕ) : ℝ) y =
      ∑ k ∈ Finset.range N, (TauCeti.regularizedGamma ((2 * k + 1 : ℕ) : ℝ) y +
        TauCeti.regularizedGamma ((2 * k + 2 : ℕ) : ℝ) y) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_odd_pow_div_factorial (N : ℕ) (y : ℝ) :
    2 * ∑ k ∈ Finset.range N, y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
      ∑ j ∈ Finset.range (2 * N), (y ^ j / (j.factorial : ℝ) - (-y) ^ j / (j.factorial : ℝ)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-y) ^ (2 * n) = y ^ (2 * n) := by rw [pow_mul, pow_mul, neg_sq]
    rw [pow_succ (-y), heven, mul_neg, ← pow_succ, sub_self, add_zero]; ring

/-- For `0 ≤ x`, the even-index series `∑_{k ≥ 0} P(2k + 2, 2x)` has sum
`x - (1 - exp (-4x)) / 4`. -/
theorem hasSum_regularizedGamma_two_mul_add_two {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ TauCeti.regularizedGamma ((2 * k + 2 : ℕ) : ℝ) (2 * x))
      (x - (1 - Real.exp (-4 * x)) / 4) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ TauCeti.regularizedGamma_nonneg _ _]
  let y := 2 * x
  have hy : 0 ≤ y := by positivity
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    StrictMono.tendsto_atTop fun _ _ hab ↦ by omega
  have ht_all : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range (2 * N), TauCeti.regularizedGamma ((j + 1 : ℕ) : ℝ) y)
      atTop (𝓝 y) :=
    (hasSum_regularizedGamma_add_one hy).tendsto_sum_nat.comp h2N
  have ht_sinh : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range (2 * N),
        (y ^ j / (j.factorial : ℝ) - (-y) ^ j / (j.factorial : ℝ)))
      atTop (𝓝 (Real.exp y - Real.exp (-y))) := by
    have h1 := (hasSum_pow_div_factorial y).tendsto_sum_nat.comp h2N
    have h2 := (hasSum_pow_div_factorial (-y)).tendsto_sum_nat.comp h2N
    simpa [Finset.sum_sub_distrib] using h1.sub h2
  have hid : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, TauCeti.regularizedGamma ((2 * k + 2 : ℕ) : ℝ) y =
        (1 / 2 : ℝ) *
          (∑ j ∈ Finset.range (2 * N), TauCeti.regularizedGamma ((j + 1 : ℕ) : ℝ) y) -
          (Real.exp (-y) / 4) *
            ∑ j ∈ Finset.range (2 * N),
              (y ^ j / (j.factorial : ℝ) - (-y) ^ j / (j.factorial : ℝ)) := fun N ↦ by
    rw [sum_range_two_mul_regularizedGamma, ← sum_range_odd_pow_div_factorial]
    have hterm : ∀ k : ℕ,
        TauCeti.regularizedGamma ((2 * k + 2 : ℕ) : ℝ) y =
          (1 / 2 : ℝ) *
            (TauCeti.regularizedGamma ((2 * k + 1 : ℕ) : ℝ) y +
              TauCeti.regularizedGamma ((2 * k + 2 : ℕ) : ℝ) y) -
            (Real.exp (-y) / 2) * (y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := fun k ↦ by
      have hk_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
      have hrec := TauCeti.regularizedGamma_add_one hk_pos hy
      rw [Real.rpow_natCast, Real.Gamma_nat_eq_factorial,
        show ((2 * k + 1 : ℕ) : ℝ) + 1 = ((2 * k + 2 : ℕ) : ℝ) by push_cast; ring] at hrec
      linear_combination (1 / 2 : ℝ) * hrec
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]; ring
  have hlim := (ht_all.const_mul (1 / 2 : ℝ)).sub (ht_sinh.const_mul (Real.exp (-y) / 4))
  have hval : (1 / 2 : ℝ) * y - (Real.exp (-y) / 4) * (Real.exp y - Real.exp (-y)) =
      x - (1 - Real.exp (-4 * x)) / 4 := by
    have he1 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have he2 : Real.exp (-y) * Real.exp (-y) = Real.exp (-4 * x) := by
      rw [← Real.exp_add]; congr 1; dsimp [y]; ring
    dsimp [y] at he1 ⊢
    linear_combination -(1 / 4 : ℝ) * he1 + (1 / 4 : ℝ) * he2
  rw [hval] at hlim
  exact hlim.congr fun N ↦ (hid N).symm

/-- For `0 ≤ x`, `∑' k : ℕ, P(2k + 2, 2x) = x - (1 - exp (-4x)) / 4`. -/
theorem tsum_regularizedGamma_two_mul_add_two {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, TauCeti.regularizedGamma ((2 * k + 2 : ℕ) : ℝ) (2 * x)) =
      x - (1 - Real.exp (-4 * x)) / 4 :=
  (hasSum_regularizedGamma_two_mul_add_two hx).tsum_eq

/-- Recursively defined Ginibre asymptotic numerator functions `b_k : ℝ → ℝ` with `b_0(x) = 1`
and `b_{k+1}(x) = x * (1 - x) * b_k'(x) + (2k + 1) * x * b_k(x)`. -/
def ginibrePolyB : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 =>
      fun x ↦ x * (1 - x) * deriv (ginibrePolyB k) x + (2 * (k : ℝ) + 1) * x * ginibrePolyB k x

/-- Base unfolding `ginibrePolyB 0 = fun _ ↦ 1`. -/
theorem ginibrePolyB_zero_def : ginibrePolyB 0 = fun _ ↦ 1 := by rfl

/-- Step unfolding for `ginibrePolyB (k + 1)`. -/
theorem ginibrePolyB_succ_def (k : ℕ) :
    ginibrePolyB (k + 1) =
      fun x ↦ x * (1 - x) * deriv (ginibrePolyB k) x +
        (2 * (k : ℝ) + 1) * x * ginibrePolyB k x := by rfl

/-- Explicit `Polynomial ℝ` representation underlying `ginibrePolyB`. -/
def ginibrePolynomial : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 =>
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (ginibrePolynomial k) +
        Polynomial.C (2 * (k : ℝ) + 1) * Polynomial.X * ginibrePolynomial k

/-- Base unfolding `ginibrePolynomial 0 = 1`. -/
theorem ginibrePolynomial_zero : ginibrePolynomial 0 = 1 := by rfl

/-- Step unfolding for `ginibrePolynomial (k + 1)`. -/
theorem ginibrePolynomial_succ (k : ℕ) :
    ginibrePolynomial (k + 1) =
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (ginibrePolynomial k) +
        Polynomial.C (2 * (k : ℝ) + 1) * Polynomial.X * ginibrePolynomial k := by rfl

/-- Evaluation of `ginibrePolynomial k` agrees everywhere with `ginibrePolyB k`. -/
theorem ginibrePolyB_eq_eval (k : ℕ) (x : ℝ) :
    ginibrePolyB k x = (ginibrePolynomial k).eval x := by
  induction k generalizing x with
  | zero => simp [ginibrePolyB, ginibrePolynomial]
  | succ k ih =>
    have hfun : ginibrePolyB k = fun y ↦ (ginibrePolynomial k).eval y := funext ih
    rw [ginibrePolyB_succ_def, ginibrePolynomial_succ, hfun]
    dsimp only
    rw [(ginibrePolynomial k).deriv]; simp

/-- Every `ginibrePolyB k` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_ginibrePolyB (k : ℕ) : ContDiff ℝ ⊤ (ginibrePolyB k) := by
  have hpoly : ∀ p : Polynomial ℝ, ContDiff ℝ ⊤ (fun x : ℝ ↦ p.eval x) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa [Polynomial.eval_add] using hp.add hq
    | monomial n a =>
      have hm : (fun x : ℝ ↦ (Polynomial.monomial n a).eval x) = fun x : ℝ ↦ a * x ^ n := by
        ext x; simp
      rw [hm]; fun_prop
  rw [funext (ginibrePolyB_eq_eval k)]
  exact hpoly (ginibrePolynomial k)

/-- At `k = 0`, `ginibrePolyB 0 x = 1`. -/
@[simp]
theorem ginibrePolyB_zero (x : ℝ) : ginibrePolyB 0 x = 1 := by rfl

/-- At `k = 1`, `ginibrePolyB 1 x = x`. -/
@[simp]
theorem ginibrePolyB_one (x : ℝ) : ginibrePolyB 1 x = x := by
  rw [ginibrePolyB_eq_eval]; simp [ginibrePolynomial]

/-- At `k = 2`, `ginibrePolyB 2 x = x + 2 * x ^ 2`. -/
theorem ginibrePolyB_two (x : ℝ) : ginibrePolyB 2 x = x + 2 * x ^ 2 := by
  rw [ginibrePolyB_eq_eval]; simp [ginibrePolynomial]; ring

private def ginibreInt (N k : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x,
    (ginibrePolyB k u / (1 - u) ^ (2 * k)) * u ^ (N - 1) * Real.exp (-(N : ℝ) * u)

private lemma regularizedGamma_mul_natCast_eq_ginibreInt {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : 0 ≤ x) :
    TauCeti.regularizedGamma (N : ℝ) (x * (N : ℝ)) =
      (N : ℝ) * (N : ℝ) ^ N / (N.factorial : ℝ) * ginibreInt N 0 x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hN_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hxN : 0 ≤ x * ((m + 1 : ℕ) : ℝ) := mul_nonneg hx hN_pos.le
  have hcongr : (∫ t in (0 : ℝ)..(x * ((m + 1 : ℕ) : ℝ)),
      t ^ (((m + 1 : ℕ) : ℝ) - 1) * Real.exp (-t)) =
      ∫ t in (0 : ℝ)..(x * ((m + 1 : ℕ) : ℝ)), t ^ m * Real.exp (-t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (Set.uIcc_of_le hxN ▸ ht).1
    rw [Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast]
  have hcomp := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ ↦ t ^ m * Real.exp (-t)) hN_pos.ne' (a := 0) (b := x)
  simp only [zero_mul, smul_eq_mul] at hcomp
  have hint_scale : (∫ u in (0 : ℝ)..x,
      (u * ((m + 1 : ℕ) : ℝ)) ^ m * Real.exp (-(u * ((m + 1 : ℕ) : ℝ)))) =
      ((m + 1 : ℕ) : ℝ) ^ m * ginibreInt (m + 1) 0 x := by
    dsimp [ginibreInt]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [ginibrePolyB_zero, pow_zero, div_one, one_mul]
    rw [mul_pow]; ring_nf
  have hmain : (∫ t in (0 : ℝ)..(x * ((m + 1 : ℕ) : ℝ)), t ^ m * Real.exp (-t)) =
      ((m + 1 : ℕ) : ℝ) ^ (m + 1) * ginibreInt (m + 1) 0 x := by
    calc
      (∫ t in (0 : ℝ)..(x * ((m + 1 : ℕ) : ℝ)), t ^ m * Real.exp (-t))
        = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹ *
            ∫ t in (0 : ℝ)..(x * ((m + 1 : ℕ) : ℝ)), t ^ m * Real.exp (-t)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      _ = ((m + 1 : ℕ) : ℝ) ^ (m + 1) * ginibreInt (m + 1) 0 x := by
          rw [← hcomp, hint_scale, ← mul_assoc, ← pow_succ']
  have hGamma : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    rw [Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hxN, hcongr,
    hmain, hGamma, hfac]
  field_simp [hN_pos.ne', hfac_ne]

private lemma ginibreInt_ibp {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ginibreInt N (k + 1) x + (N : ℝ) * ginibreInt N k x =
      (ginibrePolyB k x / (1 - x) ^ (2 * k + 1)) * x ^ N * Real.exp (-(N : ℝ) * x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let H : ℝ → ℝ := fun u ↦
    (ginibrePolyB k u / (1 - u) ^ (2 * k + 1)) * u ^ (m + 1) * Real.exp (-((m + 1 : ℕ) : ℝ) * u)
  let f1 : ℝ → ℝ := fun u ↦
    (ginibrePolyB (k + 1) u / (1 - u) ^ (2 * (k + 1))) * u ^ m *
      Real.exp (-((m + 1 : ℕ) : ℝ) * u)
  let f0 : ℝ → ℝ := fun u ↦
    (ginibrePolyB k u / (1 - u) ^ (2 * k)) * u ^ m * Real.exp (-((m + 1 : ℕ) : ℝ) * u)
  have h1u_ne : ∀ u ∈ Set.uIcc (0 : ℝ) x, 1 - u ≠ 0 := fun u hu ↦ by
    linarith [(Set.uIcc_of_le hx0 ▸ hu).2]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt H (f1 u + ((m + 1 : ℕ) : ℝ) * f0 u) u := fun u hu ↦ by
    have h1u : 1 - u ≠ 0 := h1u_ne u hu
    have hb : HasDerivAt (ginibrePolyB k) (deriv (ginibrePolyB k) u) u :=
      ((contDiff_ginibrePolyB k).differentiable (by simp) u).hasDerivAt
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * (1 - u) ^ (2 * k) * (-1)) u := by
      simpa only [Function.comp_def, Nat.add_sub_cancel] using
        (hasDerivAt_pow (2 * k + 1) (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)
    have hq := hb.div hd (pow_ne_zero _ h1u)
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * u ^ m) u := by
      simpa using hasDerivAt_pow (m + 1) u
    have hp2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-((m + 1 : ℕ) : ℝ) * t))
        (Real.exp (-((m + 1 : ℕ) : ℝ) * u) * (-((m + 1 : ℕ) : ℝ))) u := by
      simpa using ((hasDerivAt_id u).const_mul (-((m + 1 : ℕ) : ℝ))).exp
    refine ((hq.mul hp1).mul hp2).congr_deriv ?_
    dsimp [f1, f0]; rw [ginibrePolyB_succ_def]; push_cast
    rw [← pow_mul, pow_succ u m, show (2 * k + 1) * 2 = 2 * k + (2 * k + 2) by ring, pow_add,
      show 2 * (k + 1) = 2 * k + 2 by ring, pow_one]
    field_simp [h1u]; ring
  have hcont_b (j : ℕ) : ContinuousOn
      (fun u : ℝ ↦ (ginibrePolyB j u / (1 - u) ^ (2 * j)) * u ^ m *
        Real.exp (-((m + 1 : ℕ) : ℝ) * u)) (Set.uIcc 0 x) :=
    (((contDiff_ginibrePolyB j).continuous.continuousOn.div
      (Continuous.continuousOn (by fun_prop)) fun u hu ↦ pow_ne_zero _ (h1u_ne u hu)).mul
      (Continuous.continuousOn (by fun_prop))).mul (Continuous.continuousOn (by fun_prop))
  have hint1 : IntervalIntegrable f1 volume 0 x := (hcont_b (k + 1)).intervalIntegrable
  have hint0 : IntervalIntegrable f0 volume 0 x := (hcont_b k).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add (hint0.const_mul _))
  rw [intervalIntegral.integral_add hint1 (hint0.const_mul _), intervalIntegral.integral_const_mul,
    show H 0 = 0 by simp [H], sub_zero] at hftc
  simpa [ginibreInt, f1, f0, H] using hftc

private lemma ginibreInt_zero_bounds {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ ginibreInt N 0 x ∧
      ginibreInt N 0 x ≤ x ^ N * Real.exp (-(N : ℝ) * x) / ((1 - x) * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h0_nonneg : 0 ≤ ginibreInt N 0 x :=
    intervalIntegral.integral_nonneg hx0 fun u hu ↦ by
      simp only [ginibrePolyB_zero, Nat.mul_zero, pow_zero, div_one, one_mul]
      exact mul_nonneg (pow_nonneg hu.1 _) (Real.exp_pos _).le
  have h1_nonneg : 0 ≤ ginibreInt N 1 x :=
    intervalIntegral.integral_nonneg hx0 fun u hu ↦ by
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hu0 := hu.1
      rw [ginibrePolyB_one]; positivity
  have hibp := ginibreInt_ibp hN 0 hx0 hx1
  simp only [ginibrePolyB_zero, Nat.mul_zero, zero_add, pow_one] at hibp
  refine ⟨h0_nonneg, (le_div_iff₀ (mul_pos (sub_pos.mpr hx1) hN_pos)).mpr ?_⟩
  have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  have hibp' : (1 - x) * ginibreInt N 1 x + ginibreInt N 0 x * ((1 - x) * (N : ℝ)) =
      x ^ N * Real.exp (-(N : ℝ) * x) := by
    calc
      (1 - x) * ginibreInt N 1 x + ginibreInt N 0 x * ((1 - x) * (N : ℝ))
        = (1 - x) * (ginibreInt N 1 x + (N : ℝ) * ginibreInt N 0 x) := by ring
      _ = (1 - x) * (1 / (1 - x) * x ^ N * Real.exp (-(N : ℝ) * x)) := by rw [hibp]
      _ = x ^ N * Real.exp (-(N : ℝ) * x) := by field_simp [h1x_ne]
  linarith [mul_nonneg (sub_pos.mpr hx1).le h1_nonneg]

private lemma ginibreInt_zero_eq_sum_add_rem {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) (M : ℕ) :
    ginibreInt N 0 x =
      x ^ N * Real.exp (-(N : ℝ) * x) *
        (∑ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ k * ginibrePolyB k x / ((1 - x) ^ (2 * k + 1) * (N : ℝ) ^ (k + 1))) +
      (-1 : ℝ) ^ (M + 1) / (N : ℝ) ^ (M + 1) * ginibreInt N (M + 1) x := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
  induction M with
  | zero =>
    have hibp := ginibreInt_ibp hN 0 hx0 hx1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, Nat.mul_zero, zero_add,
      pow_one] at hibp ⊢
    field_simp [hN_ne, h1x_ne] at hibp ⊢
    linear_combination hibp
  | succ m ih =>
    have hibp := ginibreInt_ibp hN (m + 1) hx0 hx1
    have h0 : ginibreInt N (m + 1) x =
        ((ginibrePolyB (m + 1) x / (1 - x) ^ (2 * (m + 1) + 1)) * x ^ N * Real.exp (-(N : ℝ) * x) -
          ginibreInt N (m + 1 + 1) x) / (N : ℝ) := by
      rw [eq_div_iff hN_ne]; linarith
    have hstep : (-1 : ℝ) ^ (m + 1) / (N : ℝ) ^ (m + 1) * ginibreInt N (m + 1) x =
        x ^ N * Real.exp (-(N : ℝ) * x) *
          ((-1 : ℝ) ^ (m + 1) * ginibrePolyB (m + 1) x /
            ((1 - x) ^ (2 * (m + 1) + 1) * (N : ℝ) ^ (m + 1 + 1))) +
          (-1 : ℝ) ^ (m + 1 + 1) / (N : ℝ) ^ (m + 1 + 1) * ginibreInt N (m + 1 + 1) x := by
      rw [h0, pow_succ (-1 : ℝ) (m + 1), pow_succ (N : ℝ) (m + 1)]
      field_simp [hN_ne, h1x_ne]; ring
    rw [ih, hstep, Finset.sum_range_succ (n := m + 1)]; ring

/-- **All-orders Poincaré asymptotic expansion** of `TauCeti.regularizedGamma N (x * N)` as
`N → ∞` for fixed `x ∈ (0, 1)` and arbitrary truncation order `M : ℕ`. -/
theorem isBigO_regularizedGamma_mul_natCast_sub_sum {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (M : ℕ) :
    (fun N : ℕ ↦
      TauCeti.regularizedGamma (N : ℝ) (x * (N : ℝ)) -
        (x * (N : ℝ)) ^ N * Real.exp (-(x * (N : ℝ))) / (N.factorial : ℝ) *
          ∑ k ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ k * ginibrePolyB k x / ((1 - x) ^ (2 * k + 1) * (N : ℝ) ^ k))
      =O[atTop]
    (fun N : ℕ ↦
      (x * (N : ℝ)) ^ N * Real.exp (-(x * (N : ℝ))) / (N.factorial : ℝ) / (N : ℝ) ^ (M + 1)) := by
  have hx_pos : 0 < x := hx.1
  have hcont : ContinuousOn
      (fun u : ℝ ↦ ginibrePolyB (M + 1) u / (1 - u) ^ (2 * (M + 1))) (Icc 0 x) :=
    (contDiff_ginibrePolyB (M + 1)).continuous.continuousOn.div
      (Continuous.continuousOn (by fun_prop)) fun u hu ↦ pow_ne_zero _ (by linarith [hu.2, hx.2])
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hx.1.le⟩)
  refine Asymptotics.isBigO_iff.2 ⟨C / (1 - x), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hxN_pos : 0 < x * (N : ℝ) := mul_pos hx_pos hN_pos
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := hfac_pos.ne'
  have hrem_eq : TauCeti.regularizedGamma (N : ℝ) (x * (N : ℝ)) -
      (x * (N : ℝ)) ^ N * Real.exp (-(x * (N : ℝ))) / (N.factorial : ℝ) *
        ∑ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ k * ginibrePolyB k x / ((1 - x) ^ (2 * k + 1) * (N : ℝ) ^ k) =
      (-1 : ℝ) ^ (M + 1) * ((N : ℝ) ^ N / (N.factorial : ℝ)) / (N : ℝ) ^ M *
        ginibreInt N (M + 1) x := by
    rw [regularizedGamma_mul_natCast_eq_ginibreInt hN hx.1.le,
      ginibreInt_zero_eq_sum_add_rem hN hx.1.le hx.2 M, mul_add, ← mul_assoc]
    have hsum_eq : (N : ℝ) * (N : ℝ) ^ N / (N.factorial : ℝ) *
        (x ^ N * Real.exp (-(N : ℝ) * x)) *
          (∑ k ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ k * ginibrePolyB k x / ((1 - x) ^ (2 * k + 1) * (N : ℝ) ^ (k + 1))) =
        (x * (N : ℝ)) ^ N * Real.exp (-(x * (N : ℝ))) / (N.factorial : ℝ) *
          ∑ k ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ k * ginibrePolyB k x / ((1 - x) ^ (2 * k + 1) * (N : ℝ) ^ k) := by
      rw [mul_pow x (N : ℝ) N, show -(x * (N : ℝ)) = -(N : ℝ) * x by ring,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ (N : ℝ) k]; field_simp [hN_ne, hfac_ne, (sub_pos.mpr hx.2).ne']
    rw [hsum_eq, add_sub_cancel_left, pow_succ (N : ℝ) M]; field_simp [hN_ne, hfac_ne]
  have hInt_bound : |ginibreInt N (M + 1) x| ≤
      C * (x ^ N * Real.exp (-(N : ℝ) * x) / ((1 - x) * (N : ℝ))) := by
    have h1 : |ginibreInt N (M + 1) x| ≤
        ∫ u in (0 : ℝ)..x,
          ‖(ginibrePolyB (M + 1) u / (1 - u) ^ (2 * (M + 1))) * u ^ (N - 1) *
            Real.exp (-(N : ℝ) * u)‖ :=
      Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hx.1.le
    have h2 : (∫ u in (0 : ℝ)..x,
        ‖(ginibrePolyB (M + 1) u / (1 - u) ^ (2 * (M + 1))) * u ^ (N - 1) *
          Real.exp (-(N : ℝ) * u)‖) ≤
        ∫ u in (0 : ℝ)..x, C * (u ^ (N - 1) * Real.exp (-(N : ℝ) * u)) := by
      refine intervalIntegral.integral_mono_on hx.1.le ?_ ?_ fun u hu ↦ ?_
      · exact (hcont.mul (Continuous.continuousOn (by fun_prop)) |>.mul
          (Continuous.continuousOn (by fun_prop))).norm.intervalIntegrable_of_Icc hx.1.le
      · exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hx.1.le
      · rw [norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hu.1 _),
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC u hu)
          (mul_nonneg (pow_nonneg hu.1 _) (Real.exp_pos _).le)
    rw [intervalIntegral.integral_const_mul,
      show (∫ u in (0 : ℝ)..x, u ^ (N - 1) * Real.exp (-(N : ℝ) * u)) = ginibreInt N 0 x by
        dsimp [ginibreInt]; simp only [ginibrePolyB_zero, pow_zero, div_one, one_mul]] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (ginibreInt_zero_bounds hN hx.1.le hx.2).2 hC0)
  have hrhs_pos : 0 < (x * (N : ℝ)) ^ N * Real.exp (-(x * (N : ℝ))) /
      (N.factorial : ℝ) / (N : ℝ) ^ (M + 1) := by positivity
  rw [hrem_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrhs_pos, abs_mul, abs_div,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity : 0 < (N : ℝ) ^ N / (N.factorial : ℝ)),
    abs_of_pos (by positivity : 0 < (N : ℝ) ^ M)]
  have hscale : (N : ℝ) ^ N / (N.factorial : ℝ) / (N : ℝ) ^ M *
      (C * (x ^ N * Real.exp (-(N : ℝ) * x) / ((1 - x) * (N : ℝ)))) =
      C / (1 - x) *
        ((x * (N : ℝ)) ^ N * Real.exp (-(x * (N : ℝ))) / (N.factorial : ℝ) /
          (N : ℝ) ^ (M + 1)) := by
    rw [mul_pow x (N : ℝ) N, pow_succ (N : ℝ) M, show -(x * (N : ℝ)) = -(N : ℝ) * x by ring]
    field_simp [hN_ne, hfac_ne, (sub_pos.mpr hx.2).ne']
  exact (mul_le_mul_of_nonneg_left hInt_bound (by positivity)).trans_eq hscale

/-- Chernoff-type upper bound on `Real.regularizedUpperGamma`: for `1 ≤ N` and `0 < x`,
`Q(N, N * (1 + x)) ≤ exp (N * (log (1 + x) - x))`. -/
theorem regularizedUpperGamma_mul_one_add_le_exp {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 < x) :
    Real.regularizedUpperGamma (N : ℝ) ((N : ℝ) * (1 + x)) ≤
      Real.exp ((N : ℝ) * (Real.log (1 + x) - x)) := by
  have hN0 : N ≠ 0 := by omega
  have h1x : 1 ≤ 1 + x := by linarith
  rw [Real.regularizedUpperGamma_natCast hN0 (by positivity)]
  have hsum_le : ∑ k ∈ Finset.range N, ((N : ℝ) * (1 + x)) ^ k / (k.factorial : ℝ) ≤
      (1 + x) ^ N * ∑ k ∈ Finset.range N, (N : ℝ) ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hp : (1 + x) ^ k ≤ (1 + x) ^ N :=
      pow_le_pow_right₀ h1x (Nat.le_of_lt (Finset.mem_range.mp hk))
    rw [mul_pow, mul_comm ((N : ℝ) ^ k), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have hexp_N := sum_pow_div_factorial_le_exp (Nat.cast_nonneg N) (Finset.range N)
  have hpow_exp : (1 + x) ^ N = Real.exp ((N : ℝ) * Real.log (1 + x)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  calc
    Real.exp (-((N : ℝ) * (1 + x))) *
        ∑ k ∈ Finset.range N, ((N : ℝ) * (1 + x)) ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-((N : ℝ) * (1 + x))) * ((1 + x) ^ N * Real.exp (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (hsum_le.trans (mul_le_mul_of_nonneg_left hexp_N (by positivity))) (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ) * (Real.log (1 + x) - x)) := by
        rw [hpow_exp, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ### 3. Small-argument incomplete Gamma asymptotics and Beta-to-Gamma Poisson limits -/

/-- Small-argument asymptotic equivalence `P(α, z) ~ z ^ α / Γ(α + 1)` as `z → 0⁺` (`0 < α`). -/
theorem isEquivalent_regularizedGamma_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    (fun z : ℝ ↦ TauCeti.regularizedGamma α z) ~[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ α / Real.Gamma (α + 1)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-z)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun z : ℝ ↦ Real.exp (-z)) := by fun_prop
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (hc.continuousAt (x := 0)).tendsto
    rwa [neg_zero, Real.exp_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    exact (le_div_iff₀ (div_pos (Real.rpow_pos_of_pos hz α)
      (Real.Gamma_pos_of_pos (by linarith)))).mpr (regularizedGamma_bounds hα hz.le).1
  · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    exact (div_le_one (div_pos (Real.rpow_pos_of_pos hz α)
      (Real.Gamma_pos_of_pos (by linarith)))).mpr (regularizedGamma_bounds hα hz.le).2

private lemma abs_exp_sub_one_le_two_mul {d : ℝ} (hd : |d| ≤ 1 / 2) :
    |Real.exp d - 1| ≤ 2 * |d| := by
  have hd_lo : -(1 / 2 : ℝ) ≤ d := (abs_le.mp hd).1
  have hd_hi : d ≤ 1 / 2 := (abs_le.mp hd).2
  have h1 : d ≤ Real.exp d - 1 := by linarith [Real.add_one_le_exp d]
  have h2 : 1 - d ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
  have hpos : 0 < 1 - d := by linarith
  have hexp_le : Real.exp d ≤ 1 / (1 - d) := (le_div_iff₀ hpos).mpr <| by
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos d).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hdiv : d / (1 - d) ≤ 2 * |d| :=
    (div_le_iff₀ hpos).mpr (by nlinarith [le_abs_self d, abs_nonneg d])
  have hsub : 1 / (1 - d) - 1 = d / (1 - d) := by field_simp [hpos.ne']; ring
  exact abs_le.mpr ⟨by linarith [neg_abs_le d, abs_nonneg d], by linarith⟩

private lemma tendsto_Gamma_add_div_rpow_mul_Gamma {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M : ℝ ↦ Real.Gamma (α + M) / (M ^ α * Real.Gamma M)) atTop (𝓝 1) := by
  have hlog_lim : Tendsto (fun M : ℝ ↦ (M + α - 1 / 2) * Real.log (1 + α / M) - α +
      Real.binetMu (α + M) - Real.binetMu M) atTop (𝓝 0) := by
    have hinv : Tendsto (fun M : ℝ ↦ α / M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hlog0 : Tendsto (fun M : ℝ ↦ Real.log (1 + α / M)) atTop (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℝ ↦ Real.log (1 + w)) 0 :=
        ContinuousAt.log (by fun_prop) (by norm_num)
      have h := hc.tendsto.comp hinv; rw [add_zero, Real.log_one] at h; exact h.congr fun _ ↦ rfl
    have hMlog : Tendsto (fun M : ℝ ↦ M * Real.log (1 + α / M)) atTop (𝓝 α) := by
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun M : ℝ ↦ 2 * α ^ 2 / M) atTop (𝓝 0))
      filter_upwards [eventually_ge_atTop (2 * α + 1)] with M hM
      have hM_pos : 0 < M := by linarith
      let w := α / M
      have hw0 : 0 < w := div_pos hα hM_pos
      have hw_half : w ≤ 1 / 2 := (div_le_div_iff₀ hM_pos two_pos).mpr (by linarith)
      have hlb := Real.abs_log_sub_add_sum_range_le (x := -w)
        (by rw [abs_neg, abs_of_pos hw0]; linarith) 1
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
        div_one, sub_neg_eq_add, abs_neg, abs_of_pos hw0] at hlb
      rw [show -w + Real.log (1 + w) = Real.log (1 + w) - w by ring,
        show w ^ (1 + 1) = w ^ 2 by ring] at hlb
      have h1 : |Real.log (1 + w) - w| ≤ 2 * w ^ 2 :=
        hlb.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg w, hw_half]))
      rw [Real.norm_eq_abs, show M * Real.log (1 + α / M) - α = M * (Real.log (1 + w) - w) by
        dsimp [w]; field_simp [hM_pos.ne'], abs_mul, abs_of_pos hM_pos]
      exact (mul_le_mul_of_nonneg_left h1 hM_pos.le).trans_eq
        (by dsimp [w]; field_simp [hM_pos.ne'])
    have hmu1 : Tendsto (fun M : ℝ ↦ Real.binetMu (α + M)) atTop (𝓝 0) :=
      squeeze_zero'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hM ↦ (Real.binetMu_pos (by linarith)).le)
        (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hM ↦
          (Real.binetMu_lt_inv_twelve_mul (by linarith)).le)
        (tendsto_const_nhds.div_atTop
          ((tendsto_const_nhds.add_atTop tendsto_id).const_mul_atTop (by norm_num)))
    have hmu2 : Tendsto Real.binetMu atTop (𝓝 0) :=
      squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hM ↦ (Real.binetMu_pos hM).le)
        (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hM ↦ (Real.binetMu_lt_inv_twelve_mul hM).le)
        (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num)))
    have hmain_log := (((hMlog.add (hlog0.const_mul (α - 1 / 2))).sub_const α).add hmu1).sub hmu2
    rw [show α + (α - 1 / 2) * 0 - α + 0 - 0 = (0 : ℝ) by ring] at hmain_log
    exact hmain_log.congr fun _ ↦ by ring
  have hexp_lim : Tendsto (fun M : ℝ ↦ Real.exp ((M + α - 1 / 2) * Real.log (1 + α / M) - α +
      Real.binetMu (α + M) - Real.binetMu M)) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hlog_lim
    rw [Real.exp_zero] at h; exact h.congr fun _ ↦ rfl
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hαM : 0 < α + M := add_pos hα hM
  have hpos_q : 0 < Real.Gamma (α + M) / (M ^ α * Real.Gamma M) :=
    div_pos (Real.Gamma_pos_of_pos hαM)
      (mul_pos (Real.rpow_pos_of_pos hM α) (Real.Gamma_pos_of_pos hM))
  have hlog_add : Real.log (α + M) = Real.log M + Real.log (1 + α / M) := by
    rw [show α + M = M * (1 + α / M) by field_simp [hM.ne']; ring,
      Real.log_mul hM.ne' (by positivity)]
  rw [← Real.exp_log hpos_q]; congr 1
  rw [Real.log_div (Real.Gamma_pos_of_pos hαM).ne'
    (mul_pos (Real.rpow_pos_of_pos hM α) (Real.Gamma_pos_of_pos hM)).ne',
    Real.log_mul (Real.rpow_pos_of_pos hM α).ne' (Real.Gamma_pos_of_pos hM).ne',
    Real.log_rpow hM, Real.log_Gamma_eq_binetMu hαM, Real.log_Gamma_eq_binetMu hM, hlog_add]; ring

private lemma summable_rpow_div_Gamma_add_mul {α₀ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ)
    {z : ℝ} (hz : 0 < z) :
    Summable (fun j : ℕ ↦ z ^ (α₀ + δ * (j : ℝ)) / Real.Gamma (α₀ + δ * (j : ℝ) + 1)) := by
  let a : ℕ → ℝ := fun j ↦ z ^ (α₀ + δ * (j : ℝ)) / Real.Gamma (α₀ + δ * (j : ℝ) + 1)
  have ha_pos : ∀ j : ℕ, 0 < a j := fun _ ↦
    div_pos (Real.rpow_pos_of_pos hz _) (Real.Gamma_pos_of_pos (by positivity))
  have hMj : Tendsto (fun j : ℕ ↦ α₀ + δ * (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_left _ α₀ (tendsto_natCast_atTop_atTop.const_mul_atTop hδ))
  have hrat : Tendsto (fun j : ℕ ↦ a (j + 1) / a j) atTop (𝓝 0) := by
    have hp : Tendsto (fun j : ℕ ↦ (α₀ + δ * (j : ℝ) + 1) ^ (-δ)) atTop (𝓝 0) :=
      (((tendsto_rpow_atTop hδ).comp hMj).inv_tendsto_atTop).congr fun j ↦
        (Real.rpow_neg (by positivity : 0 ≤ α₀ + δ * (j : ℝ) + 1) δ).symm
    have hg : Tendsto (fun j : ℕ ↦ (Real.Gamma (δ + (α₀ + δ * (j : ℝ) + 1)) /
        ((α₀ + δ * (j : ℝ) + 1) ^ δ * Real.Gamma (α₀ + δ * (j : ℝ) + 1)))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_Gamma_add_div_rpow_mul_Gamma hδ).comp hMj).inv₀ one_ne_zero
    have hprod := (hp.const_mul (z ^ δ)).mul hg; rw [mul_zero, zero_mul] at hprod
    refine hprod.congr fun j ↦ ?_
    dsimp [a]; have hM_pos : 0 < α₀ + δ * (j : ℝ) + 1 := by positivity
    rw [show α₀ + δ * ((j + 1 : ℕ) : ℝ) + 1 = δ + (α₀ + δ * (j : ℝ) + 1) by push_cast; ring,
      show α₀ + δ * ((j + 1 : ℕ) : ℝ) = (α₀ + δ * (j : ℝ)) + δ by push_cast; ring,
      Real.rpow_add hz, Real.rpow_neg hM_pos.le]
    field_simp [(Real.rpow_pos_of_pos hz (α₀ + δ * (j : ℝ))).ne',
      (Real.rpow_pos_of_pos hM_pos δ).ne', (Real.Gamma_pos_of_pos hM_pos).ne',
      (Real.Gamma_pos_of_pos (add_pos hδ hM_pos)).ne']
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hrat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
  rw [Real.norm_of_nonneg (ha_pos (j + 1)).le, Real.norm_of_nonneg (ha_pos j).le]
  exact ((div_lt_iff₀ (ha_pos j)).mp hj).le

/-- Summability of `j ↦ P(α₀ + δ * j, z)` for `0 < α₀`, `0 < δ`, and all `z : ℝ`. -/
theorem summable_regularizedGamma_add_mul {α₀ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ) (z : ℝ) :
    Summable (fun j : ℕ ↦ TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z) := by
  rcases le_or_gt z 0 with hz | hz
  · exact summable_zero.congr fun _ ↦ (TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ hz).symm
  · exact Summable.of_nonneg_of_le (fun _ ↦ TauCeti.regularizedGamma_nonneg _ _)
      (fun _ ↦ (regularizedGamma_bounds (by positivity) hz.le).2)
      (summable_rpow_div_Gamma_add_mul hα₀ hδ hz)

/-- Summability of `j ↦ P(α₀ + δ * j, z) * Q(α₀ + δ * j, z)` for `0 < α₀`, `0 < δ`, and all
`z : ℝ`. -/
theorem summable_regularizedGamma_mul_regularizedUpperGamma_add_mul {α₀ δ : ℝ} (hα₀ : 0 < α₀)
    (hδ : 0 < δ) (z : ℝ) :
    Summable (fun j : ℕ ↦ TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z *
      Real.regularizedUpperGamma (α₀ + δ * (j : ℝ)) z) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (TauCeti.regularizedGamma_nonneg _ _)
      (Real.regularizedUpperGamma_nonneg _ _))
    (fun _ ↦ mul_le_of_le_one_right (TauCeti.regularizedGamma_nonneg _ _)
      (Real.regularizedUpperGamma_le_one _ _))
    (summable_regularizedGamma_add_mul hα₀ hδ z)

private lemma isLittleO_tsum_tail_regularizedGamma {α₀ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ) :
    (fun z : ℝ ↦ ∑' k : ℕ, TauCeti.regularizedGamma (α₀ + δ * ((k + 1 : ℕ) : ℝ)) z)
      =o[𝓝[>] 0] (fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1)) := by
  have hsum1 : Summable (fun k : ℕ ↦ (1 : ℝ) / Real.Gamma (α₀ + δ * ((k + 1 : ℕ) : ℝ) + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_rpow_div_Gamma_add_mul hα₀ hδ zero_lt_one)).congr
      fun _ ↦ by simp
  let C := ∑' k : ℕ, (1 : ℝ) / Real.Gamma (α₀ + δ * ((k + 1 : ℕ) : ℝ) + 1)
  have htend : Tendsto (fun z : ℝ ↦
      (∑' k : ℕ, TauCeti.regularizedGamma (α₀ + δ * ((k + 1 : ℕ) : ℝ)) z) /
        (z ^ α₀ / Real.Gamma (α₀ + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hmaj : Tendsto (fun z : ℝ ↦ C * Real.Gamma (α₀ + 1) * z ^ δ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun z : ℝ ↦ C * Real.Gamma (α₀ + 1) * z ^ δ) :=
        continuous_const.mul (Real.continuous_rpow_const hδ.le)
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (hc.continuousAt (x := 0)).tendsto
      rwa [Real.zero_rpow hδ.ne', mul_zero] at ht
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with z ⟨hz0, hz1⟩
    have htsum_nonneg : 0 ≤ ∑' k : ℕ, TauCeti.regularizedGamma (α₀ + δ * ((k + 1 : ℕ) : ℝ)) z :=
      tsum_nonneg fun _ ↦ TauCeti.regularizedGamma_nonneg _ _
    have hden_pos : 0 < z ^ α₀ / Real.Gamma (α₀ + 1) :=
      div_pos (Real.rpow_pos_of_pos hz0 _) (Real.Gamma_pos_of_pos (by linarith))
    have htsum_le : (∑' k : ℕ, TauCeti.regularizedGamma (α₀ + δ * ((k + 1 : ℕ) : ℝ)) z) ≤
        z ^ (α₀ + δ) * C := by
      rw [← tsum_mul_left]
      refine ((summable_nat_add_iff 1).mpr
        (summable_regularizedGamma_add_mul hα₀ hδ z)).tsum_le_tsum (fun k ↦ ?_) (hsum1.mul_left _)
      refine (regularizedGamma_bounds (α := α₀ + δ * ((k + 1 : ℕ) : ℝ)) (by positivity) hz0.le).2
        |>.trans ?_
      rw [show α₀ + δ * ((k + 1 : ℕ) : ℝ) = (α₀ + δ) + δ * (k : ℝ) by push_cast; ring,
        Real.rpow_add hz0, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.rpow_le_one hz0.le hz1 (by positivity))
          (Real.Gamma_pos_of_pos (by positivity)).le) (Real.rpow_nonneg hz0.le _)
    rw [Real.norm_of_nonneg (div_nonneg htsum_nonneg hden_pos.le)]
    refine (div_le_div_of_nonneg_right htsum_le hden_pos.le).trans_eq ?_
    rw [Real.rpow_add hz0]
    field_simp [(Real.rpow_pos_of_pos hz0 α₀).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < α₀ + 1)).ne']
  exact (Asymptotics.isLittleO_iff_tendsto' <| by
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z) h0
    exact absurd h0 (div_pos (Real.rpow_pos_of_pos hz α₀)
      (Real.Gamma_pos_of_pos (by linarith))).ne').mpr htend

/-- Small-argument asymptotic equivalence `∑' j, P(α₀ + δ * j, z) ~ z ^ α₀ / Γ(α₀ + 1)` as
`z → 0⁺` (`0 < α₀`, `0 < δ`). -/
theorem isEquivalent_tsum_regularizedGamma_nhdsGT_zero {α₀ δ : ℝ} (hα₀ : 0 < α₀) (hδ : 0 < δ) :
    (fun z : ℝ ↦ ∑' j : ℕ, TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z) ~[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1)) :=
  ((isEquivalent_regularizedGamma_nhdsGT_zero hα₀).add_isLittleO
    (isLittleO_tsum_tail_regularizedGamma hα₀ hδ)).congr_left (Eventually.of_forall fun z ↦ by
      simpa using (summable_regularizedGamma_add_mul hα₀ hδ z).tsum_eq_zero_add.symm)

/-- Small-argument asymptotic equivalence
`∑' j, P(α₀ + δ * j, z) * Q(α₀ + δ * j, z) ~ z ^ α₀ / Γ(α₀ + 1)` as `z → 0⁺`
(`0 < α₀`, `0 < δ`). -/
theorem isEquivalent_tsum_regularizedGamma_mul_regularizedUpperGamma_nhdsGT_zero {α₀ δ : ℝ}
    (hα₀ : 0 < α₀) (hδ : 0 < δ) :
    (fun z : ℝ ↦ ∑' j : ℕ, TauCeti.regularizedGamma (α₀ + δ * (j : ℝ)) z *
      Real.regularizedUpperGamma (α₀ + δ * (j : ℝ)) z) ~[𝓝[>] 0]
      (fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1)) := by
  have hQ_one : (fun z : ℝ ↦ Real.regularizedUpperGamma α₀ z) ~[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hc := Real.continuous_regularizedUpperGamma α₀
    have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (hc.continuousAt (x := 0)).tendsto
    rw [Real.regularizedUpperGamma_zero_right hα₀] at ht
    exact ht.congr fun _ ↦ (div_one _).symm
  have h0_equiv :
      (fun z : ℝ ↦ TauCeti.regularizedGamma α₀ z * Real.regularizedUpperGamma α₀ z) ~[𝓝[>] 0]
        (fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1)) :=
    ((isEquivalent_regularizedGamma_nhdsGT_zero hα₀).mul hQ_one).congr_right
      (Eventually.of_forall fun _ ↦ mul_one _)
  have htail_littleO : (fun z : ℝ ↦ ∑' k : ℕ,
      TauCeti.regularizedGamma (α₀ + δ * ((k + 1 : ℕ) : ℝ)) z *
        Real.regularizedUpperGamma (α₀ + δ * ((k + 1 : ℕ) : ℝ)) z)
      =o[𝓝[>] 0] (fun z : ℝ ↦ z ^ α₀ / Real.Gamma (α₀ + 1)) := by
    refine (Asymptotics.isBigO_of_le _ fun z ↦ ?_).trans_isLittleO
      (isLittleO_tsum_tail_regularizedGamma hα₀ hδ)
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ mul_nonneg (TauCeti.regularizedGamma_nonneg _ _)
        (Real.regularizedUpperGamma_nonneg _ _)),
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ TauCeti.regularizedGamma_nonneg _ _)]
    exact ((summable_nat_add_iff 1).mpr
      (summable_regularizedGamma_mul_regularizedUpperGamma_add_mul hα₀ hδ z)).tsum_le_tsum
      (fun _ ↦ mul_le_of_le_one_right (TauCeti.regularizedGamma_nonneg _ _)
        (Real.regularizedUpperGamma_le_one _ _))
      ((summable_nat_add_iff 1).mpr (summable_regularizedGamma_add_mul hα₀ hδ z))
  exact (h0_equiv.add_isLittleO htail_littleO).congr_left (Eventually.of_forall fun z ↦ by
    simpa using
      (summable_regularizedGamma_mul_regularizedUpperGamma_add_mul hα₀ hδ z).tsum_eq_zero_add.symm)

/-- **Uniform Beta-to-Gamma Poisson limit**: for `0 < α` and `0 ≤ u_max`,
`TauCeti.regularizedIncompleteBeta α M (u / M)` converges uniformly for `u ∈ Set.Icc 0 u_max` to
`TauCeti.regularizedGamma α u` as `M → +∞`. -/
theorem tendstoUniformlyOn_regularizedIncompleteBeta_div {α u_max : ℝ} (hα : 0 < α)
    (hu : 0 ≤ u_max) :
    TendstoUniformlyOn (fun (M : ℝ) (u : ℝ) ↦ TauCeti.regularizedIncompleteBeta α M (u / M))
      (TauCeti.regularizedGamma α) atTop (Icc 0 u_max) := by
  let R : ℝ → ℝ := fun M ↦ Real.Gamma (α + M) / (M ^ α * Real.Gamma M)
  let K : ℝ := 4 * (u_max ^ 2 + u_max) * (u_max ^ α / (α * Real.Gamma α))
  have hR : Tendsto R atTop (𝓝 1) := tendsto_Gamma_add_div_rpow_mul_Gamma hα
  have hR_sub : Tendsto (fun M : ℝ ↦ |R M - 1|) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hR)
  have hKM : Tendsto (fun M : ℝ ↦ 2 * (K / M) + |R M - 1|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ 2 * (K / M)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (2 : ℝ)
    simpa using h1.add hR_sub
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hR_le2 : ∀ᶠ M : ℝ in atTop, |R M| ≤ 2 := by
    filter_upwards [hR_sub.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1))] with M hM
    calc
      |R M| = |(R M - 1) + 1| := by ring_nf
      _ ≤ |R M - 1| + |1| := abs_add_le _ _
      _ ≤ 2 := by norm_num at hM ⊢; linarith
  filter_upwards [eventually_ge_atTop (max (2 * u_max + 2) (4 * (u_max ^ 2 + u_max) + 1)),
    hR_le2, hKM.eventually (gt_mem_nhds hε)] with M hM_lo hR2 hKM_lt u ⟨hu0, hu_max⟩
  have hM1 : 2 * u_max + 2 ≤ M := (le_max_left _ _).trans hM_lo
  have hM2 : 4 * (u_max ^ 2 + u_max) + 1 ≤ M := (le_max_right _ _).trans hM_lo
  have hM_pos : 0 < M := by linarith
  have huM_mem : u / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hu0 hM_pos.le, (div_le_one hM_pos).mpr (by linarith)⟩
  let G : ℝ := (∫ s in (0 : ℝ)..u, s ^ (α - 1) * (1 - s / M) ^ (M - 1)) / Real.Gamma α
  have hbeta_eq : TauCeti.regularizedIncompleteBeta α M (u / M) = R M * G := by
    rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hα hM_pos huM_mem, ProbabilityTheory.beta]
    have hcomp := intervalIntegral.integral_comp_div
      (fun t : ℝ ↦ t ^ (α - 1) * (1 - t) ^ (M - 1)) hM_pos.ne' (a := 0) (b := u)
    simp only [zero_div, smul_eq_mul] at hcomp
    have hdiv_eq : (∫ t in (0 : ℝ)..(u / M), t ^ (α - 1) * (1 - t) ^ (M - 1)) =
        M⁻¹ * ∫ s in (0 : ℝ)..u, (s / M) ^ (α - 1) * (1 - s / M) ^ (M - 1) := by
      rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
    have hpow : M⁻¹ * (M ^ (α - 1))⁻¹ = M ^ (-α) := by
      rw [← Real.rpow_neg_one M, ← Real.rpow_neg hM_pos.le, ← Real.rpow_add hM_pos]; congr 1; ring
    have hscale : M⁻¹ * (∫ s in (0 : ℝ)..u, (s / M) ^ (α - 1) * (1 - s / M) ^ (M - 1)) =
        M ^ (-α) * ∫ s in (0 : ℝ)..u, s ^ (α - 1) * (1 - s / M) ^ (M - 1) := by
      rw [show (∫ s in (0 : ℝ)..u, (s / M) ^ (α - 1) * (1 - s / M) ^ (M - 1)) =
        ∫ s in (0 : ℝ)..u, (M ^ (α - 1))⁻¹ * (s ^ (α - 1) * (1 - s / M) ^ (M - 1)) from
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Real.div_rpow (Set.uIcc_of_le hu0 ▸ hs).1 hM_pos.le]; ring,
        intervalIntegral.integral_const_mul, ← mul_assoc, hpow]
    rw [hdiv_eq, hscale, Real.rpow_neg hM_pos.le]; dsimp [R, G]
    field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos hM_pos).ne',
      (Real.Gamma_pos_of_pos (add_pos hα hM_pos)).ne', (Real.rpow_pos_of_pos hM_pos α).ne']
  have hG_diff : |G - TauCeti.regularizedGamma α u| ≤ K / M := by
    rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hu0]
    dsimp [G]; rw [← sub_div, abs_div, abs_of_pos (Real.Gamma_pos_of_pos hα)]
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ s ^ (α - 1) * (1 - s / M) ^ (M - 1)) volume 0 u := by
      refine (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn ?_
      refine ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl ?_
      have hlt : s / M < 1 := (div_lt_one hM_pos).mpr (by linarith [(Set.uIcc_of_le hu0 ▸ hs).2])
      linarith
    have hint2 := TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < α - 1) 0 u
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hp_bound : ∀ s ∈ Icc (0 : ℝ) u,
        |(1 - s / M) ^ (M - 1) - Real.exp (-s)| ≤ 4 * (u_max ^ 2 + u_max) / M := by
      intro s ⟨hs0, hsu⟩
      let w := s / M
      have hw0 : 0 ≤ w := div_nonneg hs0 hM_pos.le
      have hw_half : w ≤ 1 / 2 := (div_le_div_iff₀ hM_pos two_pos).mpr (by linarith)
      have h1w_pos : 0 < 1 - w := by linarith
      let d := (M - 1) * Real.log (1 - w) + s
      have hlog1 : |Real.log (1 - w) + w| ≤ 2 * w ^ 2 := by
        have hb := Real.abs_log_sub_add_sum_range_le (x := w)
          (by rw [abs_of_nonneg hw0]; linarith) 1
        simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
          div_one, abs_of_nonneg hw0] at hb
        rw [add_comm, show w ^ (1 + 1) = w ^ 2 by ring] at hb
        exact hb.trans ((div_le_iff₀ h1w_pos).mpr (by nlinarith [sq_nonneg w, hw_half]))
      have hlog0 : |Real.log (1 - w)| ≤ 2 * w := by
        have hb := Real.abs_log_sub_add_sum_range_le (x := w)
          (by rw [abs_of_nonneg hw0]; linarith) 0
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, abs_of_nonneg hw0] at hb
        exact hb.trans ((div_le_iff₀ h1w_pos).mpr (by nlinarith [hw0, hw_half]))
      have hd_bound : |d| ≤ 2 * (u_max ^ 2 + u_max) / M := by
        have hd_split : d = M * (Real.log (1 - w) + w) - Real.log (1 - w) := by
          dsimp [d, w]; field_simp [hM_pos.ne']; ring
        have hs2 : s ^ 2 ≤ u_max ^ 2 := pow_le_pow_left₀ hs0 (hsu.trans hu_max) 2
        have hMw : M * (2 * w ^ 2) ≤ 2 * u_max ^ 2 / M :=
          (by dsimp [w]; field_simp [hM_pos.ne'] : M * (2 * w ^ 2) = 2 * s ^ 2 / M).trans_le
            (div_le_div_of_nonneg_right (by linarith) hM_pos.le)
        have h2w : 2 * w ≤ 2 * u_max / M :=
          (by dsimp [w]; ring : 2 * w = 2 * s / M).trans_le
            (div_le_div_of_nonneg_right (by linarith) hM_pos.le)
        rw [hd_split]
        exact ((abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos hM_pos])).trans
          ((add_le_add (mul_le_mul_of_nonneg_left hlog1 hM_pos.le) hlog0).trans
            ((add_le_add hMw h2w).trans_eq (by ring)))
      have hd_half : |d| ≤ 1 / 2 :=
        hd_bound.trans ((div_le_div_iff₀ hM_pos two_pos).mpr (by linarith))
      have hrpow_eq : (1 - w) ^ (M - 1) - Real.exp (-s) = Real.exp (-s) * (Real.exp d - 1) := by
        symm; rw [mul_sub, mul_one, ← Real.exp_add, Real.rpow_def_of_pos h1w_pos]
        congr 2; dsimp [d]; ring
      rw [hrpow_eq, abs_mul, abs_of_pos (Real.exp_pos (-s))]
      calc
        Real.exp (-s) * |Real.exp d - 1|
          ≤ 1 * (2 * |d|) := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
              (abs_exp_sub_one_le_two_mul hd_half) (abs_nonneg _) zero_le_one
        _ = 2 * |d| := one_mul _
        _ ≤ 2 * (2 * (u_max ^ 2 + u_max) / M) := mul_le_mul_of_nonneg_left hd_bound zero_le_two
        _ = 4 * (u_max ^ 2 + u_max) / M := by ring
    have hint_norm : |∫ s in (0 : ℝ)..u,
        (s ^ (α - 1) * (1 - s / M) ^ (M - 1) - s ^ (α - 1) * Real.exp (-s))| ≤
        ∫ s in (0 : ℝ)..u, (4 * (u_max ^ 2 + u_max) / M) * s ^ (α - 1) := by
      refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm hu0).trans ?_
      refine intervalIntegral.integral_mono_on hu0 (hint1.sub hint2).norm
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _) fun s hs ↦ ?_
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs.1 _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hp_bound s hs) (Real.rpow_nonneg hs.1 _)
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)), sub_add_cancel,
      Real.zero_rpow hα.ne', sub_zero] at hint_norm
    have hu_pow : u ^ α ≤ u_max ^ α := Real.rpow_le_rpow hu0 hu_max hα.le
    refine (div_le_div_of_nonneg_right hint_norm (Real.Gamma_pos_of_pos hα).le).trans ?_
    refine (by gcongr : ((4 * (u_max ^ 2 + u_max) / M) * (u ^ α / α)) / Real.Gamma α ≤
      ((4 * (u_max ^ 2 + u_max) / M) * (u_max ^ α / α)) / Real.Gamma α).trans_eq ?_
    dsimp [K]; ring
  rw [Real.dist_eq, hbeta_eq, show TauCeti.regularizedGamma α u - R M * G =
    -(R M * (G - TauCeti.regularizedGamma α u)) - (R M - 1) * TauCeti.regularizedGamma α u by ring]
  have hP_le1 : |TauCeti.regularizedGamma α u| ≤ 1 :=
    (abs_of_nonneg (TauCeti.regularizedGamma_nonneg α u)).trans_le
      (TauCeti.regularizedGamma_le_one α u)
  refine (abs_sub _ _).trans_lt (lt_of_le_of_lt ?_ hKM_lt)
  rw [abs_neg, abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hR2 hG_diff (abs_nonneg _) zero_le_two)
    (mul_le_mul_of_nonneg_left hP_le1 (abs_nonneg _))).trans_eq (by ring)

/-- Pointwise Beta-to-Gamma Poisson limit: for `0 < α` and `u : ℝ`,
`TauCeti.regularizedIncompleteBeta α M (u / M)` tends to `TauCeti.regularizedGamma α u` as
`M → +∞`. -/
theorem tendsto_regularizedIncompleteBeta_div {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Tendsto (fun M : ℝ ↦ TauCeti.regularizedIncompleteBeta α M (u / M)) atTop
      (𝓝 (TauCeti.regularizedGamma α u)) := by
  rcases lt_or_ge u 0 with hu | hu
  · rw [TauCeti.regularizedGamma_eq_zero_of_nonpos_right α hu.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    exact (TauCeti.regularizedIncompleteBeta_eq_zero_of_neg α M (div_neg_of_neg_of_pos hu hM)).symm
  · exact (tendstoUniformlyOn_regularizedIncompleteBeta_div hα hu).tendsto_at ⟨hu, le_rfl⟩

/-- Sequential/filter Beta-to-Gamma Poisson limit: whenever `x_i ≥ 0` eventually, `M_i → +∞`, and
`M_i * x_i → u`, `TauCeti.regularizedIncompleteBeta α (M_i) (x_i)` tends to
`TauCeti.regularizedGamma α u`. -/
theorem tendsto_regularizedIncompleteBeta_of_tendsto_mul {ι : Type*} {l : Filter ι} {α u : ℝ}
    (hα : 0 < α) {M x : ι → ℝ} (hx : ∀ᶠ i in l, 0 ≤ x i) (hM : Tendsto M l atTop)
    (hMx : Tendsto (fun i ↦ M i * x i) l (𝓝 u)) :
    Tendsto (fun i ↦ TauCeti.regularizedIncompleteBeta α (M i) (x i)) l
      (𝓝 (TauCeti.regularizedGamma α u)) := by
  let u_max := max u 0 + 1
  have hunif := tendstoUniformlyOn_regularizedIncompleteBeta_div hα (by positivity : 0 ≤ u_max)
  have hP_cont : Tendsto (fun i ↦ TauCeti.regularizedGamma α (M i * x i)) l
      (𝓝 (TauCeti.regularizedGamma α u)) :=
    (TauCeti.continuous_regularizedGamma α).continuousAt.tendsto.comp hMx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev_unif := (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)).filter_mono hM
  have hev_cont := Metric.tendsto_nhds.mp hP_cont (ε / 2) (half_pos hε)
  have hev_u_lt : ∀ᶠ i in l, M i * x i < u_max :=
    hMx.eventually (gt_mem_nhds (by dsimp [u_max]; linarith [le_max_left u 0]))
  filter_upwards [hx, hM.eventually_gt_atTop 0, hev_u_lt, hev_unif, hev_cont] with
    i hxi hMi hu_lt hunif_i hcont_i
  have hd1 := hunif_i (M i * x i) ⟨mul_nonneg hMi.le hxi, hu_lt.le⟩
  rw [mul_div_cancel_left₀ (x i) hMi.ne', dist_comm] at hd1
  exact (dist_triangle _ (TauCeti.regularizedGamma α (M i * x i)) _).trans_lt
    (by linarith [hd1, hcont_i])

private lemma prod_Icc_cast_eq_factorial (k : ℕ) :
    ∏ r ∈ Finset.Icc 1 k, (r : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma prod_Icc_add_mul_Gamma {M : ℝ} (hM : 0 < M + 1) (k : ℕ) :
    (∏ r ∈ Finset.Icc 1 k, (M + (r : ℝ))) * Real.Gamma (M + 1) =
      Real.Gamma ((k : ℝ) + (M + 1)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), mul_right_comm, ih, Nat.cast_succ,
      show (n : ℝ) + 1 + (M + 1) = ((n : ℝ) + (M + 1)) + 1 by ring,
      Real.Gamma_add_one (by positivity)]; ring

/-- Dominated product upper bound on `TauCeti.regularizedIncompleteBeta k (M + 1) x`:
for `0 < Λ`, `4 * Λ ≤ M`, `0 ≤ x ≤ Λ / M`, and `1 ≤ k`,
`I_x(k, M + 1) ≤ ∏ r ∈ Finset.Icc 1 k, (Λ / r + Λ / M)`. -/
theorem regularizedIncompleteBeta_natCast_le_prod {Λ M x : ℝ} (hΛ : 0 < Λ) (hM : 4 * Λ ≤ M)
    (hx0 : 0 ≤ x) (hxM : x ≤ Λ / M) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.regularizedIncompleteBeta (k : ℝ) (M + 1) x ≤
      ∏ r ∈ Finset.Icc 1 k, (Λ / (r : ℝ) + Λ / M) := by
  have hM_pos : 0 < M := by linarith
  have hM1_pos : 0 < M + 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : x ≤ 1 := hxM.trans ((div_le_one hM_pos).mpr (by linarith))
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hk_pos hM1_pos ⟨hx0, hx1⟩]
  have hint_le : (∫ t in (0 : ℝ)..x, t ^ ((k : ℝ) - 1) * (1 - t) ^ (M + 1 - 1)) ≤
      x ^ k / (k : ℝ) := by
    have hII1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hk_pos hM1_pos
      (u := 0) (v := x) ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩
    have hII2 := intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < (k : ℝ) - 1)
      (a := 0) (b := x)
    have hle := intervalIntegral.integral_mono_on hx0 hII1 hII2 fun t ht ↦
      mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
        (Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) (by linarith))
    rwa [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (k : ℝ) - 1)), sub_add_cancel,
      Real.zero_rpow hk_pos.ne', sub_zero, Real.rpow_natCast] at hle
  have hbeta_ident : (x ^ k / (k : ℝ)) / ProbabilityTheory.beta (k : ℝ) (M + 1) =
      ∏ r ∈ Finset.Icc 1 k, (x * (M + (r : ℝ)) / (r : ℝ)) := by
    rw [ProbabilityTheory.beta]
    have hGk : (k : ℝ) * Real.Gamma (k : ℝ) = ∏ r ∈ Finset.Icc 1 k, (r : ℝ) := by
      rw [← Real.Gamma_add_one hk_pos.ne', Real.Gamma_nat_eq_factorial, prod_Icc_cast_eq_factorial]
    have hGM := prod_Icc_add_mul_Gamma hM1_pos k
    have hpow_prod : x ^ k = ∏ _r ∈ Finset.Icc 1 k, x := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hpr_ne : (∏ r ∈ Finset.Icc 1 k, (r : ℝ)) ≠ 0 := by
      rw [prod_Icc_cast_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← hpow_prod, ← hGk, ← hGM]
    field_simp [hk_pos.ne', (Real.Gamma_pos_of_pos hk_pos).ne', (Real.Gamma_pos_of_pos hM1_pos).ne',
      (Real.Gamma_pos_of_pos (add_pos hk_pos hM1_pos)).ne', hpr_ne]
  have hprod_le : ∏ r ∈ Finset.Icc 1 k, (x * (M + (r : ℝ)) / (r : ℝ)) ≤
      ∏ r ∈ Finset.Icc 1 k, (Λ / (r : ℝ) + Λ / M) := by
    gcongr with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) :=
      lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxM (by positivity))
      hr_pos.le).trans_eq (by field_simp [hM_pos.ne', hr_pos.ne'])
  exact (div_le_div_of_nonneg_right hint_le
    (ProbabilityTheory.beta_pos hk_pos hM1_pos).le).trans (hbeta_ident.trans_le hprod_le)

/-- Uniform `M`-independent product upper bound on
`TauCeti.regularizedIncompleteBeta k (M + 1) x` for `M ≥ 4 * Λ` and `0 ≤ x ≤ Λ / M`. -/
theorem regularizedIncompleteBeta_natCast_le_prod_quarter {Λ M x : ℝ} (hΛ : 0 < Λ)
    (hM : 4 * Λ ≤ M) (hx0 : 0 ≤ x) (hxM : x ≤ Λ / M) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.regularizedIncompleteBeta (k : ℝ) (M + 1) x ≤
      ∏ r ∈ Finset.Icc 1 k, (Λ / (r : ℝ) + 1 / 4) := by
  have hM_pos : 0 < M := by linarith
  have hquarter : Λ / M ≤ 1 / 4 := (div_le_div_iff₀ hM_pos (by norm_num)).mpr (by linarith)
  refine (regularizedIncompleteBeta_natCast_le_prod hΛ hM hx0 hxM hk).trans ?_
  gcongr

/-- Summability in `k : ℕ` of the `M`-independent dominating product
`∏ r ∈ Finset.Icc 1 k, (Λ / r + 1 / 4)` (`0 < Λ`). -/
theorem summable_prod_div_add_quarter {Λ : ℝ} (hΛ : 0 < Λ) :
    Summable (fun k : ℕ ↦ ∏ r ∈ Finset.Icc 1 k, (Λ / (r : ℝ) + 1 / 4)) := by
  let g : ℕ → ℝ := fun k ↦ ∏ r ∈ Finset.Icc 1 k, (Λ / (r : ℝ) + 1 / 4)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦
    Finset.prod_nonneg fun r hr ↦ by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1
      positivity
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * Λ)] with k hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hstep : g (k + 1) = g k * (Λ / ((k + 1 : ℕ) : ℝ) + 1 / 4) :=
    Finset.prod_Icc_succ_top (Nat.succ_pos k) _
  have hdiv : Λ / ((k + 1 : ℕ) : ℝ) ≤ 1 / 4 :=
    (div_le_div_iff₀ hk1_pos (by norm_num)).mpr (by push_cast; linarith)
  rw [Real.norm_of_nonneg (hg_nonneg (k + 1)), Real.norm_of_nonneg (hg_nonneg k), hstep,
    mul_comm (1 / 2 : ℝ) (g k)]
  exact mul_le_mul_of_nonneg_left (by linarith) (hg_nonneg k)

/-- Summability in `k : ℕ` of `∏ r ∈ Finset.Icc 1 k, (Λ / r + Λ / M)` for `0 < Λ` and
`4 * Λ ≤ M`. -/
theorem summable_prod_div_add_div {Λ M : ℝ} (hΛ : 0 < Λ) (hM : 4 * Λ ≤ M) :
    Summable (fun k : ℕ ↦ ∏ r ∈ Finset.Icc 1 k, (Λ / (r : ℝ) + Λ / M)) := by
  have hM_pos : 0 < M := by linarith
  have hquarter : Λ / M ≤ 1 / 4 := (div_le_div_iff₀ hM_pos (by norm_num)).mpr (by linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun r hr ↦ ?_) (fun _ ↦ by gcongr)
    (summable_prod_div_add_quarter hΛ)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hr).1
  positivity

end Papers.arxiv_2206_08815
