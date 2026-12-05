module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommarivaa, Marco Vianello, "InRS:
   implementing the indicator function of NURBS-shaped planar domains", arXiv:2201.02393,
   https://arxiv.org/abs/2201.02393. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Geometry.PlanarCurve.RayCrossing
public import Papers.arxiv_2201_02393.Defs
public import Papers.arxiv_2201_02393.NurbsCurves

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous

/-!
# Piecewise-Span Winding Number Fallback, Quadrature Rounding, and Normalization Analysis

This module formalizes the winding-number fallback indicator for NURBS and rational spline planar
Jordan domains from Section 2 of Alvise Sommariva and Marco Vianello, *"inRS: implementing the
indicator function of NURBS-shaped planar domains"*, `arXiv:2201.02393v1`
(`inrs0.tex`, lines 436–466, Equations (10)–(11)), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02393.RationalSplineSpan.windingIntegrand`,
  `Papers.arxiv_2201_02393.RationalSplineSpan.contDiffOn_windingIntegrand`,
  `Papers.arxiv_2201_02393.RationalSplineSpan.intervalIntegrable_windingIntegrand`: explicit
  rational Wronskian integrand on each local span, `C^∞` smoothness off the span trace, and
  interval integrability.
* `Papers.arxiv_2201_02393.RationalSplineCurve.realWindingIntegrand_eq_span_windingIntegrand`,
  `Papers.arxiv_2201_02393.RationalSplineCurve.windingNumber`,
  `Papers.arxiv_2201_02393.RationalSplineCurve.signedWindingNumber`,
  `Papers.arxiv_2201_02393.RationalSplineCurve.windingNumber_eq_realWindingNumber`,
  `Papers.arxiv_2201_02393.RationalSplineCurve.windingNumber_eq_ite_of_jordanSign_eq_one`,
  `Papers.arxiv_2201_02393.RationalSplineCurve.signedWindingNumber_eq_ite`,
  `Papers.arxiv_2201_02393.RationalSplineCurve.round_approx_eq_windingNumber`: piecewise-span
  winding integral decomposition, agreement with `Geometry.realWindingNumber`, the
  counterclockwise indicator identity, orientation-independent signed indicator, and exact integer
  recovery from any quadrature approximation with absolute error strictly less than `1 / 2`.
* `Papers.arxiv_2201_02393.jordanSign_unitCircleNurbsCurve`,
  `Papers.arxiv_2201_02393.jordanSign_unitCircleNurbsClockwise`: orientation signs `+1` and `-1`
  on the counterclockwise and clockwise four-arc degree-2 NURBS unit circles.
* `Papers.arxiv_2201_02393.literalSourceWindingEq10`,
  `Papers.arxiv_2201_02393.literalSourceWindingEq10_eq_mul`,
  `Papers.arxiv_2201_02393.literalSourceWindingEq10_eq_windingNumber_iff`,
  `Papers.arxiv_2201_02393.literalSourceWindingEq10_unitCircleNurbsCurve_zero`: exact scaling
  analysis and concrete NURBS unit-circle counterexample (`π / 2 ∉ ℤ`) for the literal prefactor
  `1 / (tMax - tMin)` in Equation (10) versus `1 / (2 * π)`.

## Source correspondence

* Equation (10) (, `inrs0.tex:438-451`):
  `RationalSplineSpan.windingIntegrand`, `RationalSplineCurve.windingNumber`,
  `RationalSplineCurve.windingNumber_eq_realWindingNumber`, `literalSourceWindingEq10`.
* Smoothness and quadrature error `< 1/2` (`inrs0.tex:457-465`):
  `RationalSplineSpan.contDiffOn_windingIntegrand`,
  `RationalSplineCurve.round_approx_eq_windingNumber`,
  `RationalSplineCurve.round_approx_eq_ite_of_jordanSign_eq_one`.
* Equation (11) (, `inrs0.tex:452-456`):
  `RationalSplineCurve.windingNumber_eq_ite_of_jordanSign_eq_one`,
  `RationalSplineCurve.windingNumber_eq_one_iff_mem_domain`,
  `RationalSplineCurve.signedWindingNumber_eq_ite`, `jordanSign_unitCircleNurbsCurve`,
  `jordanSign_unitCircleNurbsClockwise`.

## Formalization Notes

* In Equation (10) (, `inrs0.tex:439,445`), the winding number integral is
  written with prefactor `1 / length(I)` (`1 / (c.tMax - c.tMin)`) instead of the standard angular
  normalization `1 / (2 * π)`. Because the angular differential is `dθ` rather than normalized
  parameter length, the literal formula `literalSourceWindingEq10 c P` equals
  `((2 * π) / (c.tMax - c.tMin)) * c.windingNumber P` (`literalSourceWindingEq10_eq_mul`) and
  agrees with the integer-valued topological winding number inside `c.domain` if and only if
  `c.tMax - c.tMin = 2 * π` (`literalSourceWindingEq10_eq_windingNumber_iff`). On the four-arc
  degree-2 NURBS unit circle `unitCircleNurbsCurve` parametrized on `[0, 4]` at the interior point
  `0`, the literal formula evaluates to `π / 2 ∉ ℤ` rather than `1`
  (`literalSourceWindingEq10_unitCircleNurbsCurve_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_02393

/-! ### 1. Explicit Rational Span Winding Integrand -/

namespace RationalSplineSpan

/-- Explicit rational integrand for the winding-number contribution of a rational spline span `s`
about a query point `P : ℂ`. -/
def windingIntegrand (s : RationalSplineSpan) (P : ℂ) (t : ℝ) : ℝ :=
  ((s.wronskianY.eval t / s.z.eval t ^ 2) * (s.alpha t - P.re) -
    (s.wronskianX.eval t / s.v.eval t ^ 2) * (s.beta t - P.im)) /
  ((s.alpha t - P.re) ^ 2 + (s.beta t - P.im) ^ 2)

/-- Definitional formula for `RationalSplineSpan.windingIntegrand`. -/
theorem windingIntegrand_def (s : RationalSplineSpan) (P : ℂ) (t : ℝ) :
    s.windingIntegrand P t =
      ((s.wronskianY.eval t / s.z.eval t ^ 2) * (s.alpha t - P.re) -
        (s.wronskianX.eval t / s.v.eval t ^ 2) * (s.beta t - P.im)) /
      ((s.alpha t - P.re) ^ 2 + (s.beta t - P.im) ^ 2) := by
  rfl

private lemma dist_sq_ne_zero_of_notMem_trace {s : RationalSplineSpan} {P : ℂ}
    (hP : P ∉ s.trace) {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    (s.alpha t - P.re) ^ 2 + (s.beta t - P.im) ^ 2 ≠ 0 := by
  intro hzero
  have hre : s.alpha t - P.re = 0 := by
    nlinarith [sq_nonneg (s.alpha t - P.re), sq_nonneg (s.beta t - P.im)]
  have him : s.beta t - P.im = 0 := by
    nlinarith [sq_nonneg (s.alpha t - P.re), sq_nonneg (s.beta t - P.im)]
  refine hP ?_
  rw [s.trace_def]
  refine ⟨t, ht, Complex.ext ?_ ?_⟩
  · rw [s.eval_re]; linarith
  · rw [s.eval_im]; linarith

private lemma poly_contDiffOn_top (p : Polynomial ℝ) (S : Set ℝ) :
    ContDiffOn ℝ ⊤ (fun t ↦ p.eval t) S :=
  (by simpa using p.contDiff_aeval (𝕜 := ℝ) ⊤ : ContDiff ℝ ⊤ (fun x : ℝ ↦ p.eval x)).contDiffOn

/-- Smoothness of `s.windingIntegrand P` of order `⊤` on `[s.t0, s.t1]` whenever `P ∉ s.trace`. -/
theorem contDiffOn_windingIntegrand (s : RationalSplineSpan) {P : ℂ} (hP : P ∉ s.trace) :
    ContDiffOn ℝ ⊤ (s.windingIntegrand P) (Set.Icc s.t0 s.t1) := by
  have hdx : ContDiffOn ℝ ⊤ (fun t ↦ s.wronskianX.eval t / s.v.eval t ^ 2) (Set.Icc s.t0 s.t1) :=
    (poly_contDiffOn_top s.wronskianX _).div ((poly_contDiffOn_top s.v _).pow 2)
      fun t ht ↦ pow_ne_zero 2 (s.hv_ne t ht)
  have hdy : ContDiffOn ℝ ⊤ (fun t ↦ s.wronskianY.eval t / s.z.eval t ^ 2) (Set.Icc s.t0 s.t1) :=
    (poly_contDiffOn_top s.wronskianY _).div ((poly_contDiffOn_top s.z _).pow 2)
      fun t ht ↦ pow_ne_zero 2 (s.hz_ne t ht)
  have ha : ContDiffOn ℝ ⊤ (fun t ↦ s.alpha t - P.re) (Set.Icc s.t0 s.t1) :=
    s.contDiffOn_alpha_top.sub contDiffOn_const
  have hb : ContDiffOn ℝ ⊤ (fun t ↦ s.beta t - P.im) (Set.Icc s.t0 s.t1) :=
    s.contDiffOn_beta_top.sub contDiffOn_const
  exact ((hdy.mul ha).sub (hdx.mul hb)).div ((ha.pow 2).add (hb.pow 2))
    fun _ ht ↦ dist_sq_ne_zero_of_notMem_trace hP ht

/-- Interval integrability of `s.windingIntegrand P` on `s.t0..s.t1` whenever `P ∉ s.trace`. -/
theorem intervalIntegrable_windingIntegrand (s : RationalSplineSpan) {P : ℂ} (hP : P ∉ s.trace) :
    IntervalIntegrable (s.windingIntegrand P) MeasureTheory.volume s.t0 s.t1 :=
  (s.contDiffOn_windingIntegrand hP).continuousOn.intervalIntegrable_of_Icc s.ht.le

end RationalSplineSpan

/-! ### 2. Piecewise-Span Winding Number, Indicator Identities, and Quadrature Rounding -/

namespace RationalSplineCurve

/-- On the open interior `(s.t0, s.t1)` of the `j`-th span of `c`, the general contour integrand
`TauCeti.Contour.realWindingIntegrand (c.eval t - P) (deriv c.eval t)` equals the rational formula
`c.allSpans[j].windingIntegrand P t`. -/
theorem realWindingIntegrand_eq_span_windingIntegrand (c : RationalSplineCurve) {j : ℕ}
    (hj : j < c.allSpans.length) (P : ℂ) {t : ℝ}
    (ht : t ∈ Set.Ioo c.allSpans[j].t0 c.allSpans[j].t1) :
    TauCeti.Contour.realWindingIntegrand (c.eval t - P) (deriv c.eval t) =
      c.allSpans[j].windingIntegrand P t := by
  have hd := (c.hasDerivAt_eval_of_mem_span_Ioo hj ht).deriv
  have hev := c.eval_eq_span_eval hj (Set.Ioo_subset_Icc_self ht)
  rw [TauCeti.Contour.realWindingIntegrand_eq_div, hev, hd,
    RationalSplineSpan.windingIntegrand_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, RationalSplineSpan.eval_re,
    RationalSplineSpan.eval_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add, sq]
  ring

/-- Piecewise-span winding number of a closed rational spline curve `c` about `P`, normalized by
`1 / (2 * π)`. -/
def windingNumber (c : RationalSplineCurve) (P : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∑ j : Fin c.allSpans.length,
    ∫ t in c.allSpans[j].t0..c.allSpans[j].t1, c.allSpans[j].windingIntegrand P t

/-- Definitional formula for `RationalSplineCurve.windingNumber`. -/
theorem windingNumber_def (c : RationalSplineCurve) (P : ℂ) :
    c.windingNumber P =
      (1 / (2 * Real.pi)) * ∑ j : Fin c.allSpans.length,
        ∫ t in c.allSpans[j].t0..c.allSpans[j].t1, c.allSpans[j].windingIntegrand P t := by
  rfl

/-- Orientation-independent winding indicator `(jordanSign c.eval c.tMin c.tMax : ℝ) *
c.windingNumber P`. -/
def signedWindingNumber (c : RationalSplineCurve) (P : ℂ) : ℝ :=
  (TauCeti.Contour.jordanSign c.eval c.tMin c.tMax : ℝ) * c.windingNumber P

/-- Definitional formula for `RationalSplineCurve.signedWindingNumber`. -/
theorem signedWindingNumber_def (c : RationalSplineCurve) (P : ℂ) :
    c.signedWindingNumber P =
      (TauCeti.Contour.jordanSign c.eval c.tMin c.tMax : ℝ) * c.windingNumber P := by
  rfl

private lemma notMem_span_trace_of_notMem_trace (c : RationalSplineCurve) {j : ℕ}
    (hj : j < c.allSpans.length) {P : ℂ} (hP : P ∉ c.trace) :
    P ∉ c.allSpans[j].trace := by
  intro hmem
  refine hP ?_
  rw [← c.iUnion_allSpans_trace]
  exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hmem⟩

private lemma image_uIcc_eq_trace (c : RationalSplineCurve) :
    c.eval '' Set.uIcc c.tMin c.tMax = c.trace := by
  rw [Set.uIcc_of_le c.tMin_le_tMax, c.trace_def]

/-- For every point `P ∉ c.trace`, the piecewise-span sum `c.windingNumber P` agrees with the
global contour winding integral `Geometry.realWindingNumber c.eval c.tMin c.tMax P`. -/
theorem windingNumber_eq_realWindingNumber (c : RationalSplineCurve) {P : ℂ} (hP : P ∉ c.trace) :
    c.windingNumber P = Geometry.realWindingNumber c.eval c.tMin c.tMax P := by
  rw [c.windingNumber_def, Geometry.realWindingNumber_def]
  congr 1
  let f : ℝ → ℝ := fun t ↦ TauCeti.Contour.realWindingIntegrand (c.eval t - P) (deriv c.eval t)
  let a : ℕ → ℝ := fun k ↦ if hk : k < c.allSpans.length then c.allSpans[k].t0 else c.tMax
  have ha0 : a 0 = c.tMin := by
    dsimp [a]
    rw [dite_eq_left c.allSpans_length_pos, ← c.allSpans_head_t0, List.head_eq_getElem]
  have han : a c.allSpans.length = c.tMax := by
    dsimp [a]
    exact dite_eq_right (lt_irrefl _)
  have ha_succ : ∀ k (hk : k < c.allSpans.length), a (k + 1) = c.allSpans[k].t1 := fun k hk ↦ by
    dsimp [a]
    by_cases hk1 : k + 1 < c.allSpans.length
    · rw [dite_eq_left hk1]
      exact (c.allSpans_contiguous k hk1).symm
    · rw [dite_eq_right hk1, ← c.allSpans_getLast_t1, List.getLast_eq_getElem]
      congr 2
      omega
  have hint : ∀ k < c.allSpans.length,
      IntervalIntegrable f MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k hk
    have ha_k : a k = c.allSpans[k].t0 := dite_eq_left hk
    rw [ha_k, ha_succ k hk]
    have hPk := c.notMem_span_trace_of_notMem_trace hk hP
    refine (c.allSpans[k].intervalIntegrable_windingIntegrand hPk).congr_uIoo ?_
    rw [Set.uIoo_of_le c.allSpans[k].ht.le]
    exact fun t ht ↦ (c.realWindingIntegrand_eq_span_windingIntegrand hk P ht).symm
  let g : ℕ → ℝ := fun k ↦
    if hk : k < c.allSpans.length then
      ∫ t in c.allSpans[k].t0..c.allSpans[k].t1, c.allSpans[k].windingIntegrand P t
    else 0
  have hfin : (∑ j : Fin c.allSpans.length,
      ∫ t in c.allSpans[j].t0..c.allSpans[j].t1, c.allSpans[j].windingIntegrand P t) =
      ∑ j : Fin c.allSpans.length, g j.val := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g]
    rw [dite_eq_left j.isLt]
  rw [hfin, Fin.sum_univ_eq_sum_range g c.allSpans.length]
  have hsum_congr :
      (∑ k ∈ Finset.range c.allSpans.length, g k) =
        ∑ k ∈ Finset.range c.allSpans.length, ∫ t in a k..a (k + 1), f t := by
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    have hk : k < c.allSpans.length := Finset.mem_range.mp hk_mem
    have ha_k : a k = c.allSpans[k].t0 := dite_eq_left hk
    dsimp [g]
    rw [dite_eq_left hk, ha_k, ha_succ k hk]
    exact intervalIntegral.integral_congr_Ioo_of_le c.allSpans[k].ht.le
      fun t ht ↦ (c.realWindingIntegrand_eq_span_windingIntegrand hk P ht).symm
  rw [hsum_congr, intervalIntegral.sum_integral_adjacent_intervals hint, ha0, han]

/-- For every point `P ∉ c.trace`, `c.signedWindingNumber P` agrees with
`Geometry.signedWindingIndicator c.eval c.tMin c.tMax P`. -/
theorem signedWindingNumber_eq_signedWindingIndicator (c : RationalSplineCurve) {P : ℂ}
    (hP : P ∉ c.trace) :
    c.signedWindingNumber P = Geometry.signedWindingIndicator c.eval c.tMin c.tMax P := by
  rw [c.signedWindingNumber_def, Geometry.signedWindingIndicator_def,
    c.windingNumber_eq_realWindingNumber hP]

/-- The topological orientation sign `jordanSign c.eval c.tMin c.tMax` of any closed rational
spline curve is either `1` or `-1`. -/
theorem jordanSign_eval_eq_one_or_neg_one (c : RationalSplineCurve) :
    TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1 ∨
      TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = -1 :=
  c.isPiecewiseC1On_eval.absolutelyContinuousOnInterval.jordanSign_eq_one_or_neg_one
    c.tMin_lt_tMax c.eval_closed c.eval_injOn

/-- Off `c.trace`, `c.windingNumber P` equals `jordanSign c.eval c.tMin c.tMax` inside `c.domain`
and `0` outside `c.domain`. -/
theorem windingNumber_eq_ite (c : RationalSplineCurve) {P : ℂ} [Decidable (P ∈ c.domain)]
    (hP : P ∉ c.trace) :
    c.windingNumber P =
      if P ∈ c.domain then (TauCeti.Contour.jordanSign c.eval c.tMin c.tMax : ℝ) else 0 := by
  rw [c.windingNumber_eq_realWindingNumber hP]
  split_ifs with hmem
  · refine Geometry.realWindingNumber_eq_jordanSign_of_mem_filledHull_sdiff
      c.tMin_lt_tMax c.isPiecewiseC1On_eval c.eval_closed c.eval_injOn ?_
    rwa [c.image_uIcc_eq_trace, ← c.domain_def]
  · refine Geometry.realWindingNumber_eq_zero_of_notMem_filledHull
      c.isPiecewiseC1On_eval c.eval_closed ?_
    rw [c.image_uIcc_eq_trace]
    intro hH
    exact hmem (by rw [c.domain_def]; exact ⟨hH, hP⟩)

/-- For a counterclockwise-oriented curve (`jordanSign = 1`) and any `P ∉ c.trace`,
`c.windingNumber P` is the indicator `if P ∈ c.domain then 1 else 0`. -/
theorem windingNumber_eq_ite_of_jordanSign_eq_one (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) {P : ℂ}
    [Decidable (P ∈ c.domain)] (hP : P ∉ c.trace) :
    c.windingNumber P = if P ∈ c.domain then 1 else 0 := by
  rw [c.windingNumber_eq_ite hP, hpos, Int.cast_one]

/-- For a counterclockwise-oriented curve (`jordanSign = 1`) and any `P ∉ c.trace`,
`c.windingNumber P = 1` if and only if `P ∈ c.domain`. -/
theorem windingNumber_eq_one_iff_mem_domain (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) {P : ℂ} (hP : P ∉ c.trace) :
    c.windingNumber P = 1 ↔ P ∈ c.domain := by
  classical
  rw [c.windingNumber_eq_ite_of_jordanSign_eq_one hpos hP]
  split_ifs with hmem <;> simp [hmem]

/-- For every closed rational spline curve `c` (regardless of orientation) and any `P ∉ c.trace`,
`c.signedWindingNumber P` is the indicator `if P ∈ c.domain then 1 else 0`. -/
theorem signedWindingNumber_eq_ite (c : RationalSplineCurve) {P : ℂ} [Decidable (P ∈ c.domain)]
    (hP : P ∉ c.trace) :
    c.signedWindingNumber P = if P ∈ c.domain then 1 else 0 := by
  rw [c.signedWindingNumber_def, c.windingNumber_eq_ite hP]
  rcases c.jordanSign_eval_eq_one_or_neg_one with h | h <;> split_ifs <;> simp [h]

/-- Off `c.trace`, `c.signedWindingNumber P = 1` if and only if `P ∈ c.domain`. -/
theorem signedWindingNumber_eq_one_iff_mem_domain (c : RationalSplineCurve) {P : ℂ}
    (hP : P ∉ c.trace) :
    c.signedWindingNumber P = 1 ↔ P ∈ c.domain := by
  classical
  rw [c.signedWindingNumber_eq_ite hP]
  split_ifs with hmem <;> simp [hmem]

/-- Off `c.trace`, `c.windingNumber P` is an exact integer `n`, and any numerical quadrature
approximation `q : ℝ` with error `|q - c.windingNumber P| < 1 / 2` rounds exactly to `n`. -/
theorem round_approx_eq_windingNumber (c : RationalSplineCurve) {P : ℂ} [Decidable (P ∈ c.domain)]
    (hP : P ∉ c.trace) :
    ∃ n : ℤ,
      n = (if P ∈ c.domain then TauCeti.Contour.jordanSign c.eval c.tMin c.tMax else 0) ∧
      c.windingNumber P = (n : ℝ) ∧
      ∀ q : ℝ, |q - c.windingNumber P| < 1 / 2 → round q = n := by
  let n : ℤ := if P ∈ c.domain then TauCeti.Contour.jordanSign c.eval c.tMin c.tMax else 0
  have hwn : c.windingNumber P = (n : ℝ) := by
    rw [c.windingNumber_eq_ite hP]
    dsimp [n]
    split_ifs <;> simp
  refine ⟨n, rfl, hwn, fun q hq ↦ ?_⟩
  rw [hwn] at hq
  obtain ⟨hl, hr⟩ := abs_sub_lt_iff.mp hq
  exact round_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- For a counterclockwise-oriented curve (`jordanSign = 1`) and `P ∉ c.trace`, rounding any
quadrature approximation `q` satisfying `|q - c.windingNumber P| < 1 / 2` yields `1` inside
`c.domain` and `0` outside `c.domain`. -/
theorem round_approx_eq_ite_of_jordanSign_eq_one (c : RationalSplineCurve)
    (hpos : TauCeti.Contour.jordanSign c.eval c.tMin c.tMax = 1) {P : ℂ}
    [Decidable (P ∈ c.domain)] (hP : P ∉ c.trace)
    {q : ℝ} (hq : |q - c.windingNumber P| < 1 / 2) :
    round q = if P ∈ c.domain then 1 else 0 := by
  obtain ⟨n, hn, _, hround⟩ := c.round_approx_eq_windingNumber hP
  rw [hround q hq, hn, hpos]

end RationalSplineCurve

/-! ### 3. Orientation Signs on NURBS Circles and Parameter-Length Normalization Counterexample -/

private lemma windingIntegrand_quarterArc_zero_eq {s : RationalSplineSpan} {k : ℕ} {rot : ℂ}
    (hrot : rot.re ^ 2 + rot.im ^ 2 = 1)
    (hu : s.u = Polynomial.C rot.re * (1 - (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) +
      Polynomial.C (-rot.im) * (2 * (Polynomial.X - Polynomial.C (k : ℝ))))
    (hv : s.v = 1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2)
    (hw : s.w = Polynomial.C rot.im * (1 - (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) +
      Polynomial.C rot.re * (2 * (Polynomial.X - Polynomial.C (k : ℝ))))
    (hz : s.z = 1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) (t : ℝ) :
    s.windingIntegrand 0 t = 2 / (1 + (t - k) ^ 2) := by
  have hden : 1 + (t - (k : ℝ)) ^ 2 ≠ 0 := by positivity
  have hnorm : s.alpha t ^ 2 + s.beta t ^ 2 = 1 := by
    rw [s.alpha_def, s.beta_def, hu, hv, hw, hz]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    field_simp
    linear_combination ((1 - (t - (k : ℝ)) ^ 2) ^ 2 + 4 * (t - (k : ℝ)) ^ 2) * hrot
  rw [s.windingIntegrand_def, Complex.zero_re, Complex.zero_im, sub_zero, sub_zero, hnorm, div_one,
    s.alpha_def, s.beta_def, s.wronskianX_def, s.wronskianY_def, hu, hv, hw, hz]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X,
    Polynomial.derivative_one, Polynomial.derivative_ofNat, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_ofNat,
    Nat.cast_ofNat]
  field_simp
  linear_combination 2 * (1 + (t - (k : ℝ)) ^ 2) ^ 2 * hrot

private lemma quarterArc_integral_pos {k : ℕ} {rot : ℂ} (hrot : rot.re ^ 2 + rot.im ^ 2 = 1) :
    0 < ∫ t in (quarterArcSpan k rot 1).t0..(quarterArcSpan k rot 1).t1,
      (quarterArcSpan k rot 1).windingIntegrand 0 t := by
  obtain ⟨ht0, ht1, _, _, hu, hv, hw, hz⟩ := quarterArcSpan_def k rot 1
  rw [mul_one] at hu hw
  have heq : (fun t ↦ (quarterArcSpan k rot 1).windingIntegrand 0 t) =
      fun t ↦ 2 / (1 + (t - (k : ℝ)) ^ 2) :=
    funext (windingIntegrand_quarterArc_zero_eq hrot hu hv hw hz)
  rw [ht0, ht1, heq]
  have hcont : Continuous (fun t : ℝ ↦ 2 / (1 + (t - (k : ℝ)) ^ 2)) :=
    continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      fun t ↦ by positivity
  exact intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _)
    (fun t ↦ by positivity) (by linarith)

private lemma sum_span_integrals_eq_list_sum (L : List RationalSplineSpan) (P : ℂ) :
    ∀ (ss : List RationalSplineSpan), ss = L →
      (∑ j : Fin ss.length, ∫ t in ss[j].t0..ss[j].t1, ss[j].windingIntegrand P t) =
        (L.map fun s ↦ ∫ t in s.t0..s.t1, s.windingIntegrand P t).sum := by
  rintro ss rfl
  induction ss with
  | nil => simp
  | cons s rest ih =>
    refine (Fin.sum_univ_succ _).trans ?_
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]

/-- The four-arc degree-2 NURBS unit circle `unitCircleNurbsCurve` is counterclockwise oriented
(`jordanSign = 1`). -/
theorem jordanSign_unitCircleNurbsCurve :
    TauCeti.Contour.jordanSign unitCircleNurbsCurve.eval
      unitCircleNurbsCurve.tMin unitCircleNurbsCurve.tMax = 1 := by
  classical
  have h0_trace : (0 : ℂ) ∉ unitCircleNurbsCurve.trace := by
    rw [unitCircleNurbsCurve_trace]; simp
  have h0_dom : (0 : ℂ) ∈ unitCircleNurbsCurve.domain := by
    rw [unitCircleNurbsCurve_domain]; simp
  have hsum_pos : 0 < ∑ j : Fin unitCircleNurbsCurve.allSpans.length,
      ∫ t in unitCircleNurbsCurve.allSpans[j].t0..unitCircleNurbsCurve.allSpans[j].t1,
        unitCircleNurbsCurve.allSpans[j].windingIntegrand 0 t := by
    rw [sum_span_integrals_eq_list_sum _ 0 unitCircleNurbsCurve.allSpans
      (unitCircleNurbsCurve_allSpans.trans (circleSpans_def 1))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hp0 := quarterArc_integral_pos (k := 0) (rot := 1) (by simp)
    have hp1 := quarterArc_integral_pos (k := 1) (rot := (1 : ℝ) • Complex.I) (by simp)
    have hp2 := quarterArc_integral_pos (k := 2) (rot := -1) (by simp)
    have hp3 := quarterArc_integral_pos (k := 3) (rot := (-(1 : ℝ)) • Complex.I) (by simp)
    linarith
  have hwn_pos : 0 < unitCircleNurbsCurve.windingNumber 0 := by
    rw [unitCircleNurbsCurve.windingNumber_def]
    exact mul_pos (one_div_pos.mpr Real.two_pi_pos) hsum_pos
  have hwn_js : unitCircleNurbsCurve.windingNumber 0 =
      (TauCeti.Contour.jordanSign unitCircleNurbsCurve.eval
        unitCircleNurbsCurve.tMin unitCircleNurbsCurve.tMax : ℝ) := by
    rw [unitCircleNurbsCurve.windingNumber_eq_ite h0_trace, ite_eq_left h0_dom]
  rcases unitCircleNurbsCurve.jordanSign_eval_eq_one_or_neg_one with h | h
  · exact h
  · exfalso
    rw [hwn_js, h, Int.cast_neg, Int.cast_one] at hwn_pos
    linarith

private lemma realWindingIntegrand_star (z v : ℂ) :
    TauCeti.Contour.realWindingIntegrand (star z) (star v) =
      -TauCeti.Contour.realWindingIntegrand z v := by
  rw [TauCeti.Contour.realWindingIntegrand_eq_div, TauCeti.Contour.realWindingIntegrand_eq_div]
  simp only [Complex.star_def, Complex.normSq_conj, Complex.conj_re, Complex.conj_im]
  ring

/-- The clockwise four-arc degree-2 NURBS unit circle `unitCircleNurbsClockwise` has orientation
sign `jordanSign = -1`. -/
theorem jordanSign_unitCircleNurbsClockwise :
    TauCeti.Contour.jordanSign unitCircleNurbsClockwise.eval
      unitCircleNurbsClockwise.tMin unitCircleNurbsClockwise.tMax = -1 := by
  classical
  have h0_trace_ccw : (0 : ℂ) ∉ unitCircleNurbsCurve.trace := by
    rw [unitCircleNurbsCurve_trace]; simp
  have h0_trace_cw : (0 : ℂ) ∉ unitCircleNurbsClockwise.trace := by
    rw [unitCircleNurbsClockwise_trace]; simp
  have h0_dom_ccw : (0 : ℂ) ∈ unitCircleNurbsCurve.domain := by
    rw [unitCircleNurbsCurve_domain]; simp
  have h0_dom_cw : (0 : ℂ) ∈ unitCircleNurbsClockwise.domain := by
    rw [unitCircleNurbsClockwise_domain]; simp
  have hwn_ccw : unitCircleNurbsCurve.windingNumber 0 = 1 := by
    rw [unitCircleNurbsCurve.windingNumber_eq_ite_of_jordanSign_eq_one
      jordanSign_unitCircleNurbsCurve h0_trace_ccw, ite_eq_left h0_dom_ccw]
  have hwn_cw : unitCircleNurbsClockwise.windingNumber 0 =
      (TauCeti.Contour.jordanSign unitCircleNurbsClockwise.eval
        unitCircleNurbsClockwise.tMin unitCircleNurbsClockwise.tMax : ℝ) := by
    rw [unitCircleNurbsClockwise.windingNumber_eq_ite h0_trace_cw, ite_eq_left h0_dom_cw]
  obtain ⟨P, hP_cnt, hdiff⟩ :=
    unitCircleNurbsCurve.isPiecewiseC1On_eval.exists_countable_differentiableAt
  rw [unitCircleNurbsCurve_tMin, unitCircleNurbsCurve_tMax] at hdiff
  have hnull : MeasureTheory.volume (insert (4 : ℝ) P) = 0 :=
    (hP_cnt.insert 4).measure_zero _
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 4 →
      TauCeti.Contour.realWindingIntegrand (unitCircleNurbsClockwise.eval t - 0)
        (deriv unitCircleNurbsClockwise.eval t) =
      -TauCeti.Contour.realWindingIntegrand (unitCircleNurbsCurve.eval t - 0)
        (deriv unitCircleNurbsCurve.eval t) := by
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hnull] with t ht_not htu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at htu
    have ht4 : t ≠ 4 := fun h ↦ ht_not (h ▸ Set.mem_insert 4 P)
    have htP : t ∉ P := fun h ↦ ht_not (Set.mem_insert_of_mem 4 h)
    have htIoo : t ∈ Set.Ioo (0 : ℝ) 4 := ⟨htu.1, lt_of_le_of_ne htu.2 ht4⟩
    have hd : DifferentiableAt ℝ unitCircleNurbsCurve.eval t :=
      hdiff t ⟨⟨by simpa using htIoo.1, by simpa using htIoo.2⟩, htP⟩
    let conjCLM : ℂ →L[ℝ] ℂ := (RCLike.conjLIE (K := ℂ)).toLinearIsometry.toContinuousLinearMap
    have hconj_apply : ∀ z : ℂ, conjCLM z = star z := fun _ ↦ rfl
    have hd_star : HasDerivAt (fun s ↦ star (unitCircleNurbsCurve.eval s))
        (star (deriv unitCircleNurbsCurve.eval t)) t := by
      simpa only [Function.comp_def, hconj_apply] using
        conjCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
    have hd_cw : HasDerivAt unitCircleNurbsClockwise.eval
        (star (deriv unitCircleNurbsCurve.eval t)) t :=
      hd_star.congr_of_eventuallyEq <|
        Filter.mem_of_superset (Ioo_mem_nhds htIoo.1 htIoo.2) fun s hs ↦
          unitCircleNurbsClockwise_eval_eq_star ⟨hs.1.le, hs.2.le⟩
    rw [sub_zero, sub_zero, unitCircleNurbsClockwise_eval_eq_star ⟨htIoo.1.le, htIoo.2.le⟩,
      hd_cw.deriv, realWindingIntegrand_star]
  have hint_eq : unitCircleNurbsClockwise.windingNumber 0 =
      -unitCircleNurbsCurve.windingNumber 0 := by
    rw [unitCircleNurbsClockwise.windingNumber_eq_realWindingNumber h0_trace_cw,
      unitCircleNurbsCurve.windingNumber_eq_realWindingNumber h0_trace_ccw,
      Geometry.realWindingNumber_def, Geometry.realWindingNumber_def,
      unitCircleNurbsClockwise_tMin, unitCircleNurbsClockwise_tMax,
      unitCircleNurbsCurve_tMin, unitCircleNurbsCurve_tMax,
      intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg, mul_neg]
  rw [hwn_cw, hwn_ccw, ← Int.cast_one, ← Int.cast_neg] at hint_eq
  exact Int.cast_injective hint_eq

/-- Literal transcription of the parameter-length-normalized piecewise-span winding formula, which
multiplies by `1 / (c.tMax - c.tMin)` instead of `1 / (2 * π)`. -/
def literalSourceWindingEq10 (c : RationalSplineCurve) (P : ℂ) : ℝ :=
  (1 / (c.tMax - c.tMin)) * ∑ j : Fin c.allSpans.length,
    ∫ t in c.allSpans[j].t0..c.allSpans[j].t1, c.allSpans[j].windingIntegrand P t

/-- Definitional formula for `literalSourceWindingEq10`. -/
theorem literalSourceWindingEq10_def (c : RationalSplineCurve) (P : ℂ) :
    literalSourceWindingEq10 c P =
      (1 / (c.tMax - c.tMin)) * ∑ j : Fin c.allSpans.length,
        ∫ t in c.allSpans[j].t0..c.allSpans[j].t1, c.allSpans[j].windingIntegrand P t := by
  rfl

/-- Exact scaling relation `literalSourceWindingEq10 c P = ((2 * π) / (c.tMax - c.tMin)) *
c.windingNumber P`. -/
theorem literalSourceWindingEq10_eq_mul (c : RationalSplineCurve) (P : ℂ) :
    literalSourceWindingEq10 c P = ((2 * Real.pi) / (c.tMax - c.tMin)) * c.windingNumber P := by
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hlen : c.tMax - c.tMin ≠ 0 := (sub_pos.mpr c.tMin_lt_tMax).ne'
  rw [literalSourceWindingEq10_def, c.windingNumber_def]
  field_simp

/-- At any interior point `P ∈ c.domain`, `literalSourceWindingEq10 c P` agrees with the
topological winding number `c.windingNumber P` if and only if `c.tMax - c.tMin = 2 * π`. -/
theorem literalSourceWindingEq10_eq_windingNumber_iff (c : RationalSplineCurve) {P : ℂ}
    (hP : P ∈ c.domain) :
    literalSourceWindingEq10 c P = c.windingNumber P ↔ c.tMax - c.tMin = 2 * Real.pi := by
  classical
  have hnot_trace : P ∉ c.trace := by
    rw [c.domain_def] at hP
    exact hP.2
  have hwn_ne : c.windingNumber P ≠ 0 := by
    rw [c.windingNumber_eq_ite hnot_trace, ite_eq_left hP]
    rcases c.jordanSign_eval_eq_one_or_neg_one with h | h <;> simp [h]
  have hlen_pos : 0 < c.tMax - c.tMin := sub_pos.mpr c.tMin_lt_tMax
  rw [literalSourceWindingEq10_eq_mul]
  constructor
  · intro heq
    have h1 : (2 * Real.pi) / (c.tMax - c.tMin) = 1 :=
      mul_right_cancel₀ hwn_ne (heq.trans (one_mul _).symm)
    exact ((div_eq_one_iff_eq hlen_pos.ne').mp h1).symm
  · intro hlen
    rw [hlen, div_self Real.two_pi_pos.ne', one_mul]

/-- Genuine NURBS unit-circle counterexample to parameter-length normalization: `0` lies inside
the counterclockwise unit circle `unitCircleNurbsCurve` on `[0, 4]`, yet
`literalSourceWindingEq10 unitCircleNurbsCurve 0 = π / 2`, which neither equals `1` nor belongs to
`ℤ`. -/
theorem literalSourceWindingEq10_unitCircleNurbsCurve_zero :
    TauCeti.Contour.jordanSign unitCircleNurbsCurve.eval
        unitCircleNurbsCurve.tMin unitCircleNurbsCurve.tMax = 1 ∧
      (0 : ℂ) ∈ unitCircleNurbsCurve.domain ∧
      literalSourceWindingEq10 unitCircleNurbsCurve 0 = Real.pi / 2 ∧
      literalSourceWindingEq10 unitCircleNurbsCurve 0 ≠ 1 ∧
      ¬ ∃ n : ℤ, literalSourceWindingEq10 unitCircleNurbsCurve 0 = (n : ℝ) := by
  classical
  have h0_trace : (0 : ℂ) ∉ unitCircleNurbsCurve.trace := by
    rw [unitCircleNurbsCurve_trace]; simp
  have h0_dom : (0 : ℂ) ∈ unitCircleNurbsCurve.domain := by
    rw [unitCircleNurbsCurve_domain]; simp
  have hwn1 : unitCircleNurbsCurve.windingNumber 0 = 1 := by
    rw [unitCircleNurbsCurve.windingNumber_eq_ite_of_jordanSign_eq_one
      jordanSign_unitCircleNurbsCurve h0_trace, ite_eq_left h0_dom]
  have heq10 : literalSourceWindingEq10 unitCircleNurbsCurve 0 = Real.pi / 2 := by
    rw [literalSourceWindingEq10_eq_mul, unitCircleNurbsCurve_tMin, unitCircleNurbsCurve_tMax,
      hwn1]
    ring
  have hne1 : literalSourceWindingEq10 unitCircleNurbsCurve 0 ≠ 1 := by
    rw [heq10]
    linarith [Real.pi_gt_three]
  have hnot_int : ¬ ∃ n : ℤ, literalSourceWindingEq10 unitCircleNurbsCurve 0 = (n : ℝ) := by
    rintro ⟨n, hn⟩
    rw [heq10] at hn
    have hgt1 : (1 : ℝ) < (n : ℝ) := by linarith [Real.pi_gt_three]
    have hlt2 : (n : ℝ) < (2 : ℝ) := by linarith [Real.pi_lt_four]
    have hn_gt : (1 : ℤ) < n := by exact_mod_cast hgt1
    have hn_lt : n < (2 : ℤ) := by exact_mod_cast hlt2
    omega
  exact ⟨jordanSign_unitCircleNurbsCurve, h0_dom, heq10, hne1, hnot_int⟩

end Papers.arxiv_2201_02393

end
