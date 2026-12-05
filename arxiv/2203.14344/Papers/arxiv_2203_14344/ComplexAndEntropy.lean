module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.GiniMean
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.RealSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Papers.arxiv_2203_14344.Means

import PaperLib.NumberTheory.ModularForms.JacobiTheta.TripleProduct
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Complex AM–GM, Characterization of Binary Means and Entropy, du Plessis, and Jacobi Theta

This module formalizes Section 2.6–2.9 of S. M. Sitnik's paper `arXiv:2203.14344v1`:
complexifications of the AM–GM inequality and its separating quartic curve, the characterization
of symmetric continuous binary means and generalized binary entropies (including Shannon and
Rényi entropies), classical integral and normed-space inequalities in mean form, the du Plessis
estimate for Sobolev/Riesz kernels on $\mathbb{R}^n$, and the global minimum and exponential
upper bound for Jacobi's third theta function $\vartheta_3(z, q)$.

## Main declarations

* `Papers.arxiv_2203_14344.complexAmGmPoly`,
  `Papers.arxiv_2203_14344.complexAmGmInnerRadius`,
  `Papers.arxiv_2203_14344.complexAmGmOuterRadius`,
  `Papers.arxiv_2203_14344.complexAmGmInnerRadius_pos`,
  `Papers.arxiv_2203_14344.complexAmGmInnerRadius_le_one`,
  `Papers.arxiv_2203_14344.one_le_complexAmGmOuterRadius`,
  `Papers.arxiv_2203_14344.complexAmGmInnerRadius_zero`,
  `Papers.arxiv_2203_14344.complexAmGmOuterRadius_zero`,
  `Papers.arxiv_2203_14344.complexAmGmInnerRadius_pi`,
  `Papers.arxiv_2203_14344.complexAmGmOuterRadius_pi`,
  `Papers.arxiv_2203_14344.complex_am_gm_iff_poly`,
  `Papers.arxiv_2203_14344.isCompact_complexAmGmCurve`,
  `Papers.arxiv_2203_14344.isOpen_complexAmGm_rev`,
  `Papers.arxiv_2203_14344.isBounded_complexAmGm_rev`,
  `Papers.arxiv_2203_14344.frontier_complexAmGm_rev`,
  `Papers.arxiv_2203_14344.complex_am_gm_real_iff`,
  `Papers.arxiv_2203_14344.complex_am_gm_imag_iff`,
  `Papers.arxiv_2203_14344.complex_am_gm_polar_eq_iff`,
  `Papers.arxiv_2203_14344.complex_am_gm_modulus`,
  `Papers.arxiv_2203_14344.complex_am_gm_modulus_inside_disk_counterexample`:
  separating quartic curve, topological boundary characterization, polar branches, real/imaginary
  slices, and modulus complexification.
* `Papers.arxiv_2203_14344.IsMeanProfile`,
  `Papers.arxiv_2203_14344.IsMeanProfile.pos`,
  `Papers.arxiv_2203_14344.isMeanProfile_const_half`,
  `Papers.arxiv_2203_14344.isMeanProfile_geom`,
  `Papers.arxiv_2203_14344.exists_meanProfile_of_mean`,
  `Papers.arxiv_2203_14344.isPosAbstractMean_of_meanProfile`,
  `Papers.arxiv_2203_14344.generalizedEntropy`,
  `Papers.arxiv_2203_14344.generalizedEntropy_eq_of_mean`,
  `Papers.arxiv_2203_14344.shannonEntropy_eq_generalizedEntropy`,
  `Papers.arxiv_2203_14344.shannonEntropyReal_eq_generalizedEntropy`,
  `Papers.arxiv_2203_14344.renyiEntropy_eq_generalizedEntropy`:
  characterization of binary means and generalized binary entropies bridged to
  `InformationTheory.shannonEntropyReal` and `Convex.giniMean`.
* `Papers.arxiv_2203_14344.intervalMeanIntegral`,
  `Papers.arxiv_2203_14344.intervalSqrtIntegral`,
  `Papers.arxiv_2203_14344.cauchy_bunyakovskii_mean_form`,
  `Papers.arxiv_2203_14344.holder_mean_form`,
  `Papers.arxiv_2203_14344.minkowski_mean_form`,
  `Papers.arxiv_2203_14344.triangle_ineq_arithMean`:
  Cauchy–Bunyakovskii, Hölder, Minkowski, and triangle inequalities in mean form.
* `Papers.arxiv_2203_14344.duPlessis_pointwise`,
  `Papers.arxiv_2203_14344.duPlessis_sobolev_kernel`,
  `Papers.arxiv_2203_14344.duPlessis_integral_bound`:
  du Plessis pointwise, kernel, and integral estimates on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2203_14344.jacobiTheta3`,
  `Papers.arxiv_2203_14344.jacobiTheta3_eq_re_jacobiTheta₂`,
  `Papers.arxiv_2203_14344.jacobiTheta3_eq_tprod`,
  `Papers.arxiv_2203_14344.tendsto_jacobiTheta3_prod`,
  `Papers.arxiv_2203_14344.jacobiTheta3_min_at_pi_div_two`,
  `Papers.arxiv_2203_14344.jacobiTheta3_isLeast_at_pi_div_two`,
  `Papers.arxiv_2203_14344.sInf_jacobiTheta3_eq`,
  `Papers.arxiv_2203_14344.jacobiTheta3_min_le_exp`:
  Jacobi third theta function (via `Real.jacobiThetaSeries`), bridge to `jacobiTheta₂`, triple
  product, minimum and infimum at $\pi / 2$, and exponential upper bound.

## Source correspondence

* `arxivKB.tex` (`arXiv:2203.14344v1`):
  * Subsection 2.6 (, , , ,
    lines 468–563): `complexAmGmPoly`, `complexAmGmInnerRadius`, `complexAmGmOuterRadius`,
    `complexAmGmInnerRadius_pos`, `complexAmGmInnerRadius_le_one`,
    `one_le_complexAmGmOuterRadius`, `complexAmGmInnerRadius_zero`,
    `complexAmGmOuterRadius_zero`, `complexAmGmInnerRadius_pi`, `complexAmGmOuterRadius_pi`,
    `complex_am_gm_iff_poly`, `complex_am_gm_eq_iff_poly`, `isCompact_complexAmGmCurve`,
    `isOpen_complexAmGm_rev`, `isBounded_complexAmGm_rev`, `frontier_complexAmGm_rev`,
    `complex_am_gm_trichotomy`, `complex_am_gm_real_iff`, `complex_am_gm_imag_iff`,
    `complex_am_gm_polar_eq_iff`, `complex_am_gm_polar_gt_iff`, `complex_am_gm_polar_lt_iff`,
    `complex_am_gm_modulus`, `complex_am_gm_modulus_eq_iff`,
    `complex_am_gm_modulus_inside_disk_counterexample`.
  * Subsection 2.7 (, , , lines 574–650): `IsMeanProfile`,
    `IsMeanProfile.pos`, `isMeanProfile_const_half`, `isMeanProfile_geom`,
    `exists_meanProfile_of_mean`, `isPosAbstractMean_of_meanProfile`, `generalizedEntropy`,
    `generalizedEntropy_eq_of_mean`, `generalizedEntropy_of_meanProfile`,
    `shannonEntropy_eq_generalizedEntropy`, `shannonEntropyReal_eq_generalizedEntropy`,
    `renyiEntropy_eq_generalizedEntropy`.
  * Subsection 2.8 (, , , , ,
    lines 652–694): `intervalMeanIntegral`, `intervalSqrtIntegral`,
    `cauchy_bunyakovskii_mean_form`, `holder_mean_form`, `minkowski_mean_form`,
    `triangle_ineq_arithMean`.
  * Subsection 2.9.1 (, lines 700–715): `duPlessis_pointwise`,
    `duPlessis_sobolev_kernel`, `duPlessis_integral_bound`.
  * Subsection 2.9.2 (, , lines 717–736): `jacobiTheta3`,
    `jacobiTheta3_add_pi`, `jacobiTheta3_neg`, `jacobiTheta3_pi_sub`,
    `jacobiTheta3_eq_re_jacobiTheta₂`, `jacobiTheta3_eq_tprod`, `tendsto_jacobiTheta3_prod`,
    `jacobiTheta3_min_at_pi_div_two`, `jacobiTheta3_isLeast_at_pi_div_two`,
    `sInf_jacobiTheta3_eq`, `jacobiTheta3_min_le_exp`.

## Formalization notes

* Line 561 of `arxivKB.tex` (`arXiv:2203.14344v1`) remarks that
  the second complexified inequality $|s| \le ((|s| + 1) / 2)^2$ in `\eqref{com5}` holds on and
  outside the unit disk and fails inside it. In fact $((|s| + 1) / 2)^2 - |s| = ((|s| - 1) / 2)^2
  \ge 0$ holds for every $s \in \mathbb{C}$, with equality if and only if $|s| = 1$ and strict
  inequality throughout the open unit disk (formalized in `complex_am_gm_modulus`,
  `complex_am_gm_modulus_eq_iff`, and `complex_am_gm_modulus_inside_disk_counterexample`).
-/

public section

open Filter Real Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2203_14344

/-! ### 1. Complex AM–GM Inequality and Its Separating Quartic Curve -/

section ComplexAmGm

/-- Separating quartic polynomial
$P(x, y) = x^4 + y^4 + 2x^2y^2 + 4x^3 + 4xy^2 - 10x^2 - 14y^2 + 4x + 1$
associated with the complexified AM–GM inequality $|s| \le |(s + 1)/2|^2$ for $s = x + iy$. -/
def complexAmGmPoly (x y : ℝ) : ℝ :=
  x ^ 4 + y ^ 4 + 2 * x ^ 2 * y ^ 2 + 4 * x ^ 3 + 4 * x * y ^ 2 -
    10 * x ^ 2 - 14 * y ^ 2 + 4 * x + 1

theorem complexAmGmPoly_def (x y : ℝ) :
    complexAmGmPoly x y =
      x ^ 4 + y ^ 4 + 2 * x ^ 2 * y ^ 2 + 4 * x ^ 3 + 4 * x * y ^ 2 -
        10 * x ^ 2 - 14 * y ^ 2 + 4 * x + 1 := by rfl

/-- Inner polar radius $r_-(\varphi) = 2 - \cos \varphi - \sqrt{(2 - \cos \varphi)^2 - 1}$ of
the complex AM–GM separating quartic curve. -/
noncomputable def complexAmGmInnerRadius (φ : ℝ) : ℝ :=
  2 - Real.cos φ - Real.sqrt ((2 - Real.cos φ) ^ 2 - 1)

theorem complexAmGmInnerRadius_def (φ : ℝ) :
    complexAmGmInnerRadius φ = 2 - Real.cos φ - Real.sqrt ((2 - Real.cos φ) ^ 2 - 1) := by rfl

/-- Outer polar radius $r_+(\varphi) = 2 - \cos \varphi + \sqrt{(2 - \cos \varphi)^2 - 1}$ of
the complex AM–GM separating quartic curve. -/
noncomputable def complexAmGmOuterRadius (φ : ℝ) : ℝ :=
  2 - Real.cos φ + Real.sqrt ((2 - Real.cos φ) ^ 2 - 1)

theorem complexAmGmOuterRadius_def (φ : ℝ) :
    complexAmGmOuterRadius φ = 2 - Real.cos φ + Real.sqrt ((2 - Real.cos φ) ^ 2 - 1) := by rfl

/-- Strict positivity of the inner polar radius $r_-(\varphi) > 0$ for all angles
$\varphi \in \mathbb{R}$. -/
theorem complexAmGmInnerRadius_pos (φ : ℝ) : 0 < complexAmGmInnerRadius φ := by
  have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hrad : 0 ≤ (2 - Real.cos φ) ^ 2 - 1 := by nlinarith
  have hsq := Real.sq_sqrt hrad
  have hsqrt : 0 ≤ Real.sqrt ((2 - Real.cos φ) ^ 2 - 1) := Real.sqrt_nonneg _
  rw [complexAmGmInnerRadius_def]
  nlinarith

/-- Upper bound $r_-(\varphi) \le 1$ for the inner polar branch of the complex AM–GM separating
curve. -/
theorem complexAmGmInnerRadius_le_one (φ : ℝ) : complexAmGmInnerRadius φ ≤ 1 := by
  have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hrad : 0 ≤ (2 - Real.cos φ) ^ 2 - 1 := by nlinarith
  have hsq := Real.sq_sqrt hrad
  have hsqrt : 0 ≤ Real.sqrt ((2 - Real.cos φ) ^ 2 - 1) := Real.sqrt_nonneg _
  rw [complexAmGmInnerRadius_def]
  nlinarith

/-- Lower bound $1 \le r_+(\varphi)$ for the outer polar branch of the complex AM–GM separating
curve. -/
theorem one_le_complexAmGmOuterRadius (φ : ℝ) : 1 ≤ complexAmGmOuterRadius φ := by
  rw [complexAmGmOuterRadius_def]
  linarith [Real.cos_le_one φ, Real.sqrt_nonneg ((2 - Real.cos φ) ^ 2 - 1)]

/-- At $\varphi = 0$, the inner polar branch meets the unit circle: $r_-(0) = 1$. -/
theorem complexAmGmInnerRadius_zero : complexAmGmInnerRadius 0 = 1 := by
  rw [complexAmGmInnerRadius_def, Real.cos_zero]
  norm_num

/-- At $\varphi = 0$, the outer polar branch meets the unit circle: $r_+(0) = 1$. -/
theorem complexAmGmOuterRadius_zero : complexAmGmOuterRadius 0 = 1 := by
  rw [complexAmGmOuterRadius_def, Real.cos_zero]
  norm_num

/-- At $\varphi = \pi$, the inner polar branch attains its minimum radius
$r_-(\pi) = 3 - 2\sqrt{2}$. -/
theorem complexAmGmInnerRadius_pi :
    complexAmGmInnerRadius Real.pi = 3 - 2 * Real.sqrt 2 := by
  rw [complexAmGmInnerRadius_def, Real.cos_pi]
  have h8 : Real.sqrt ((2 - -1) ^ 2 - 1) = 2 * Real.sqrt 2 := by
    rw [show (2 - (-1 : ℝ)) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]
  ring

/-- At $\varphi = \pi$, the outer polar branch attains its maximum radius
$r_+(\pi) = 3 + 2\sqrt{2}$. -/
theorem complexAmGmOuterRadius_pi :
    complexAmGmOuterRadius Real.pi = 3 + 2 * Real.sqrt 2 := by
  rw [complexAmGmOuterRadius_def, Real.cos_pi]
  have h8 : Real.sqrt ((2 - -1) ^ 2 - 1) = 2 * Real.sqrt 2 := by
    rw [show (2 - (-1 : ℝ)) ^ 2 - 1 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8]
  ring

private lemma norm_add_one_div_two_sq (s : ℂ) :
    ‖(s + 1) / 2‖ ^ 2 = ((s.re + 1) ^ 2 + s.im ^ 2) / 4 := by
  rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  ring

private lemma complex_am_gm_sq_diff (s : ℂ) :
    (‖(s + 1) / 2‖ ^ 2) ^ 2 - ‖s‖ ^ 2 = complexAmGmPoly s.re s.im / 16 := by
  rw [norm_add_one_div_two_sq, Complex.sq_norm, Complex.normSq_apply, complexAmGmPoly_def]
  ring

/-- The complex AM–GM inequality $|s| \le |(s + 1)/2|^2$ holds if and only if
`complexAmGmPoly s.re s.im ≥ 0`. -/
theorem complex_am_gm_iff_poly (s : ℂ) :
    ‖s‖ ≤ ‖(s + 1) / 2‖ ^ 2 ↔ 0 ≤ complexAmGmPoly s.re s.im := by
  rw [← sq_le_sq₀ (norm_nonneg s) (sq_nonneg _)]
  have h := complex_am_gm_sq_diff s
  constructor <;> intro hle <;> linarith

/-- Equality $|s| = |(s + 1)/2|^2$ holds if and only if $s$ lies on the quartic curve
`complexAmGmPoly s.re s.im = 0`. -/
theorem complex_am_gm_eq_iff_poly (s : ℂ) :
    ‖s‖ = ‖(s + 1) / 2‖ ^ 2 ↔ complexAmGmPoly s.re s.im = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg s) (sq_nonneg _)]
  have h := complex_am_gm_sq_diff s
  constructor <;> intro heq <;> linarith

private lemma polar_diff_eq {r φ : ℝ} (hr : 0 ≤ r) :
    ‖((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) + 1) / 2‖ ^ 2 -
        ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ =
      (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) / 4 := by
  have hnorm : ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre : ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re = r * Real.cos φ := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).im = r * Real.sin φ := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hrad : 0 ≤ (2 - Real.cos φ) ^ 2 - 1 := by
    have hle : Real.cos φ ≤ 1 := Real.cos_le_one φ
    nlinarith
  have hsq := Real.sq_sqrt hrad
  rw [norm_add_one_div_two_sq, hnorm, hre, him, complexAmGmInnerRadius_def,
    complexAmGmOuterRadius_def]
  have hnum : (r * Real.cos φ + 1) ^ 2 + (r * Real.sin φ) ^ 2 =
      r ^ 2 + 2 * r * Real.cos φ + 1 := by
    calc (r * Real.cos φ + 1) ^ 2 + (r * Real.sin φ) ^ 2
        = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + 2 * r * Real.cos φ + 1 := by ring
      _ = r ^ 2 + 2 * r * Real.cos φ + 1 := by rw [hcs, mul_one]
  rw [hnum]
  nlinarith

private lemma inner_le_outer (φ : ℝ) :
    complexAmGmInnerRadius φ ≤ complexAmGmOuterRadius φ := by
  rw [complexAmGmInnerRadius_def, complexAmGmOuterRadius_def]
  linarith [Real.sqrt_nonneg ((2 - Real.cos φ) ^ 2 - 1)]

/-- Polar equality characterization of the complex AM–GM separating curve: for $r \ge 0$,
$|r e^{i\varphi}| = |(r e^{i\varphi} + 1)/2|^2$ if and only if $r = r_-(\varphi)$ or
$r = r_+(\varphi)$. -/
theorem complex_am_gm_polar_eq_iff {r φ : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ =
        ‖((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) + 1) / 2‖ ^ 2 ↔
      r = complexAmGmInnerRadius φ ∨ r = complexAmGmOuterRadius φ := by
  have h := polar_diff_eq (φ := φ) hr
  constructor
  · intro heq
    have hmul : (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl) <;> linarith

/-- Polar characterization of the reverse-inequality region: for $r \ge 0$,
$|(r e^{i\varphi} + 1)/2|^2 < |r e^{i\varphi}|$ if and only if
$r_-(\varphi) < r < r_+(\varphi)$. -/
theorem complex_am_gm_polar_gt_iff {r φ : ℝ} (hr : 0 ≤ r) :
    ‖((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) + 1) / 2‖ ^ 2 <
        ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ↔
      complexAmGmInnerRadius φ < r ∧ r < complexAmGmOuterRadius φ := by
  have h := polar_diff_eq (φ := φ) hr
  have hle := inner_le_outer φ
  constructor
  · intro hlt
    have hneg : (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) < 0 := by linarith
    constructor <;> by_contra h' <;> push Not at h' <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hneg : (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
    linarith

/-- Polar characterization of the strict AM–GM region: for $r \ge 0$,
$|r e^{i\varphi}| < |(r e^{i\varphi} + 1)/2|^2$ if and only if $r < r_-(\varphi)$ or
$r_+(\varphi) < r$. -/
theorem complex_am_gm_polar_lt_iff {r φ : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ <
        ‖((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) + 1) / 2‖ ^ 2 ↔
      r < complexAmGmInnerRadius φ ∨ complexAmGmOuterRadius φ < r := by
  have h := polar_diff_eq (φ := φ) hr
  have hle := inner_le_outer φ
  constructor
  · intro hlt
    have hpos : 0 < (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) := by linarith
    by_contra h'
    push Not at h'
    have hnp : (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h'.1) (sub_nonpos.mpr h'.2)
    linarith
  · rintro (h1 | h2)
    · have hpos : 0 < (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr (lt_of_lt_of_le h1 hle))
      linarith
    · have hpos : 0 < (r - complexAmGmInnerRadius φ) * (r - complexAmGmOuterRadius φ) :=
        mul_pos (sub_pos.mpr (lt_of_le_of_lt hle h2)) (sub_pos.mpr h2)
      linarith

/-- Every point $s \in \mathbb{C}$ on the complex AM–GM separating curve satisfies
$|s| \le 3 + 2\sqrt{2}$. -/
theorem norm_le_of_complex_am_gm_eq {s : ℂ} (h : ‖s‖ = ‖(s + 1) / 2‖ ^ 2) :
    ‖s‖ ≤ 3 + 2 * Real.sqrt 2 := by
  have h4 : ‖s + 1‖ ^ 2 = 4 * ‖s‖ := by
    rw [norm_div, div_pow, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
    linarith
  have htri : |‖s‖ - 1| ≤ ‖s + 1‖ := by
    simpa [sub_neg_eq_add] using abs_norm_sub_norm_le s (-1 : ℂ)
  have hsq : (‖s‖ - 1) ^ 2 ≤ 4 * ‖s‖ := by
    rw [← sq_abs, ← h4]
    exact sq_le_sq' (by linarith [norm_nonneg (s + 1), abs_nonneg (‖s‖ - 1)]) htri
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- The separating curve $\{s \in \mathbb{C} \mid |s| = |(s + 1)/2|^2\}$ is compact. -/
theorem isCompact_complexAmGmCurve :
    IsCompact {s : ℂ | ‖s‖ = ‖(s + 1) / 2‖ ^ 2} := by
  have hcl : IsClosed {s : ℂ | ‖s‖ = ‖(s + 1) / 2‖ ^ 2} :=
    isClosed_eq continuous_norm
      ((((continuous_id.add continuous_const).div_const 2).norm).pow 2)
  refine (isCompact_closedBall (0 : ℂ) (3 + 2 * Real.sqrt 2)).of_isClosed_subset hcl ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_complex_am_gm_eq hs

/-- The reverse-inequality region $\{s \in \mathbb{C} \mid |(s + 1)/2|^2 < |s|\}$ is open. -/
theorem isOpen_complexAmGm_rev : IsOpen {s : ℂ | ‖(s + 1) / 2‖ ^ 2 < ‖s‖} :=
  isOpen_lt ((((continuous_id.add continuous_const).div_const 2).norm).pow 2) continuous_norm

/-- The reverse-inequality region $\{s \in \mathbb{C} \mid |(s + 1)/2|^2 < |s|\}$ is bounded,
with every point satisfying $|s| \le 3 + 2\sqrt{2}$. -/
theorem isBounded_complexAmGm_rev : Bornology.IsBounded {s : ℂ | ‖(s + 1) / 2‖ ^ 2 < ‖s‖} := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3 + 2 * Real.sqrt 2)).subset ?_
  intro s hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have h4 : ‖s + 1‖ ^ 2 ≤ 4 * ‖s‖ := by
    have hs' : ‖(s + 1) / 2‖ ^ 2 < ‖s‖ := hs
    rw [norm_div, div_pow, show ‖(2 : ℂ)‖ = 2 by norm_num] at hs'
    linarith
  have htri : |‖s‖ - 1| ≤ ‖s + 1‖ := by
    simpa [sub_neg_eq_add] using abs_norm_sub_norm_le s (-1 : ℂ)
  have hsq : (‖s‖ - 1) ^ 2 ≤ 4 * ‖s‖ := by
    rw [← sq_abs]
    exact le_trans (sq_le_sq' (by linarith [norm_nonneg (s + 1), abs_nonneg (‖s‖ - 1)]) htri) h4
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- The frontier of the open bounded reverse-inequality region
$\{s \in \mathbb{C} \mid |(s + 1)/2|^2 < |s|\}$ is precisely the compact separating quartic curve
$\{s \in \mathbb{C} \mid |s| = |(s + 1)/2|^2\}$. -/
theorem frontier_complexAmGm_rev :
    frontier {s : ℂ | ‖(s + 1) / 2‖ ^ 2 < ‖s‖} = {s : ℂ | ‖s‖ = ‖(s + 1) / 2‖ ^ 2} := by
  set U : Set ℂ := {s : ℂ | ‖(s + 1) / 2‖ ^ 2 < ‖s‖}
  ext s
  rw [frontier, isOpen_complexAmGm_rev.interior_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hcl, hnotU⟩
    have hge : ‖s‖ ≤ ‖(s + 1) / 2‖ ^ 2 := le_of_not_gt hnotU
    have hsub : U ⊆ {z : ℂ | ‖(z + 1) / 2‖ ^ 2 ≤ ‖z‖} :=
      fun _ hz ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hz))
    have hclosed : IsClosed {z : ℂ | ‖(z + 1) / 2‖ ^ 2 ≤ ‖z‖} :=
      isClosed_le ((((continuous_id.add continuous_const).div_const 2).norm).pow 2) continuous_norm
    have hle : ‖(s + 1) / 2‖ ^ 2 ≤ ‖s‖ := closure_minimal hsub hclosed hcl
    exact le_antisymm hge hle
  · intro hs
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by
      rw [mem_ofPred_eq] at hs
      change ¬‖(s + 1) / 2‖ ^ 2 < ‖s‖
      rw [hs]
      exact lt_irrefl _⟩
    by_cases hs1 : s = 1
    · subst hs1
      set δ : ℝ := min (ε / 2) 1
      have hδpos : 0 < δ := lt_min (half_pos hε) zero_lt_one
      have hδle1 : δ ≤ 1 := min_le_right _ _
      refine ⟨1 + (δ : ℂ) * Complex.I, ?_, ?_⟩
      · have hpoly : complexAmGmPoly (1 + (δ : ℂ) * Complex.I).re
            (1 + (δ : ℂ) * Complex.I).im < 0 := by
          simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, complexAmGmPoly_def]
          have hδsq : δ ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_pos_of_pos hδpos]
        have hdiff := complex_am_gm_sq_diff (1 + (δ : ℂ) * Complex.I)
        have hsqlt : (‖(1 + (δ : ℂ) * Complex.I + 1) / 2‖ ^ 2) ^ 2 <
            ‖1 + (δ : ℂ) * Complex.I‖ ^ 2 := by linarith
        exact (sq_lt_sq₀ (sq_nonneg _) (norm_nonneg _)).mp hsqlt
      · rw [dist_eq_norm, show (1 : ℂ) - (1 + (δ : ℂ) * Complex.I) = -((δ : ℂ) * Complex.I) by
          ring, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδpos.le,
          Complex.norm_I, mul_one]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · set φ : ℝ := Complex.arg s
      set r : ℝ := ‖s‖
      have hpol : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = s :=
        Complex.norm_mul_exp_arg_mul_I s
      have hr_branch : r = complexAmGmInnerRadius φ ∨ r = complexAmGmOuterRadius φ := by
        have hpol_eq := complex_am_gm_polar_eq_iff (φ := φ) (norm_nonneg s)
        rw [hpol] at hpol_eq
        exact hpol_eq.mp hs
      have hcos_lt : Real.cos φ < 1 := by
        refine lt_of_le_of_ne (Real.cos_le_one φ) fun hcos1 ↦ hs1 ?_
        have hsin0 : Real.sin φ = 0 := by
          have hcs := Real.cos_sq_add_sin_sq φ
          rw [hcos1, one_pow] at hcs
          exact sq_eq_zero_iff.mp (by linarith)
        have hrad0 : Real.sqrt ((2 - (1 : ℝ)) ^ 2 - 1) = 0 := by norm_num
        have hr1 : r = 1 := by
          rcases hr_branch with h | h <;>
            · simp only [complexAmGmInnerRadius_def, complexAmGmOuterRadius_def, hcos1] at h
              linarith [hrad0]
        have hexp1 : Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos1, hsin0]
          simp
        rw [← hpol, hr1, hexp1]; simp
      have hrad_pos : 0 < Real.sqrt ((2 - Real.cos φ) ^ 2 - 1) :=
        Real.sqrt_pos.mpr (by nlinarith [Real.cos_le_one φ])
      have hlt_rad : complexAmGmInnerRadius φ < complexAmGmOuterRadius φ := by
        rw [complexAmGmInnerRadius_def, complexAmGmOuterRadius_def]; linarith
      set δ : ℝ := min (ε / 2) ((complexAmGmOuterRadius φ - complexAmGmInnerRadius φ) / 2)
      have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hlt_rad))
      have hδltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have hδltgap : δ < complexAmGmOuterRadius φ - complexAmGmInnerRadius φ :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hlt_rad))
      rcases hr_branch with hr_eq | hr_eq
      · set r' : ℝ := r + δ
        have hr'_pos : 0 < r' := by linarith [complexAmGmInnerRadius_pos φ]
        refine ⟨(r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I), ?_, ?_⟩
        · exact (complex_am_gm_polar_gt_iff hr'_pos.le).mpr ⟨by linarith, by linarith⟩
        · rw [dist_eq_norm, ← hpol, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            show (r : ℂ) - (r' : ℂ) = ((-δ : ℝ) : ℂ) by simp only [r']; push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδpos]
          exact hδltε
      · set r' : ℝ := r - δ
        have hr'_pos : 0 < r' := by linarith [complexAmGmInnerRadius_pos φ]
        refine ⟨(r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I), ?_, ?_⟩
        · exact (complex_am_gm_polar_gt_iff hr'_pos.le).mpr ⟨by linarith, by linarith⟩
        · rw [dist_eq_norm, ← hpol, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            show (r : ℂ) - (r' : ℂ) = ((δ : ℝ) : ℂ) by simp only [r']; push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg hδpos.le]
          exact hδltε

/-- Exact sign trichotomy for $|s|$ vs. $|(s + 1)/2|^2$ on $\mathbb{C}$ in terms of the polar
branches $r_\pm(\arg s)$ and the separating quartic polynomial. -/
theorem complex_am_gm_trichotomy (s : ℂ) :
    (‖s‖ < ‖(s + 1) / 2‖ ^ 2 ↔
      ‖s‖ < complexAmGmInnerRadius (Complex.arg s) ∨
        complexAmGmOuterRadius (Complex.arg s) < ‖s‖) ∧
    (‖(s + 1) / 2‖ ^ 2 < ‖s‖ ↔
      complexAmGmInnerRadius (Complex.arg s) < ‖s‖ ∧
        ‖s‖ < complexAmGmOuterRadius (Complex.arg s)) ∧
    (‖s‖ = ‖(s + 1) / 2‖ ^ 2 ↔ complexAmGmPoly s.re s.im = 0) := by
  have hpol : (‖s‖ : ℂ) * Complex.exp ((Complex.arg s : ℂ) * Complex.I) = s :=
    Complex.norm_mul_exp_arg_mul_I s
  refine ⟨?_, ?_, complex_am_gm_eq_iff_poly s⟩
  · simpa only [hpol] using complex_am_gm_polar_lt_iff (φ := Complex.arg s) (norm_nonneg s)
  · simpa only [hpol] using complex_am_gm_polar_gt_iff (φ := Complex.arg s) (norm_nonneg s)

/-- Real-axis slice of the complex AM–GM inequality: for $x \in \mathbb{R}$,
$|x| \le |(x + 1)/2|^2$ if and only if $x \le -3 - 2\sqrt{2}$ or $-3 + 2\sqrt{2} \le x$. -/
theorem complex_am_gm_real_iff (x : ℝ) :
    ‖(x : ℂ)‖ ≤ ‖((x : ℂ) + 1) / 2‖ ^ 2 ↔
      x ≤ -3 - 2 * Real.sqrt 2 ∨ -3 + 2 * Real.sqrt 2 ≤ x := by
  have hlhs : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hrhs : ‖((x : ℂ) + 1) / 2‖ ^ 2 = ((x + 1) / 2) ^ 2 := by
    rw [norm_add_one_div_two_sq, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [hlhs, hrhs]
  have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlt3 : 2 * Real.sqrt 2 < 3 := by nlinarith
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact ⟨fun _ ↦ Or.inr (by linarith), fun _ ↦ by nlinarith [sq_nonneg (x - 1)]⟩
  · rw [abs_of_neg hx]
    constructor
    · intro hle
      have hquad : (2 * Real.sqrt 2) ^ 2 ≤ (x + 3) ^ 2 := by nlinarith
      rcases le_total (x + 3) 0 with h3 | h3
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
    · rintro (h1 | h2) <;> nlinarith

/-- Purely imaginary slice of the complex AM–GM inequality: for $y \in \mathbb{R}$,
$|iy| \le |(iy + 1)/2|^2$ if and only if $y \le -2 - \sqrt{3}$,
$-2 + \sqrt{3} \le y \le 2 - \sqrt{3}$, or $2 + \sqrt{3} \le y$. -/
theorem complex_am_gm_imag_iff (y : ℝ) :
    ‖(y : ℂ) * Complex.I‖ ≤ ‖((y : ℂ) * Complex.I + 1) / 2‖ ^ 2 ↔
      y ≤ -2 - Real.sqrt 3 ∨
        (-2 + Real.sqrt 3 ≤ y ∧ y ≤ 2 - Real.sqrt 3) ∨
        2 + Real.sqrt 3 ≤ y := by
  have hlhs : ‖(y : ℂ) * Complex.I‖ = |y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hrhs : ‖((y : ℂ) * Complex.I + 1) / 2‖ ^ 2 = (1 + y ^ 2) / 4 := by
    rw [norm_add_one_div_two_sq]; simp
  rw [hlhs, hrhs]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
  constructor
  · intro hle
    have hquad : Real.sqrt 3 ^ 2 ≤ (|y| - 2) ^ 2 := by nlinarith
    rcases le_total |y| 2 with h2 | h2
    · have habs : |y| ≤ 2 - Real.sqrt 3 := by nlinarith
      exact Or.inr (Or.inl ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩)
    · have habs : 2 + Real.sqrt 3 ≤ |y| := by nlinarith
      rcases le_abs.mp habs with hpos | hneg
      · exact Or.inr (Or.inr hpos)
      · exact Or.inl (by linarith)
  · rintro (h1 | ⟨h1, h2⟩ | h2)
    · have : 2 + Real.sqrt 3 ≤ |y| := by rw [abs_of_nonpos (by linarith)]; linarith
      nlinarith
    · have : |y| ≤ 2 - Real.sqrt 3 := abs_le.mpr ⟨by linarith, h2⟩
      nlinarith
    · have : 2 + Real.sqrt 3 ≤ |y| := by rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith

/-- Second complexified AM–GM inequality: $|s| \le ((|s| + 1) / 2)^2$ holds for all
$s \in \mathbb{C}$, including inside the open unit disk. -/
theorem complex_am_gm_modulus (s : ℂ) : ‖s‖ ≤ ((‖s‖ + 1) / 2) ^ 2 := by
  nlinarith [sq_nonneg ((‖s‖ - 1) / 2)]

/-- Equality in the modulus AM–GM inequality $|s| = ((|s| + 1) / 2)^2$ holds if and only if
$|s| = 1$. -/
theorem complex_am_gm_modulus_eq_iff (s : ℂ) :
    ‖s‖ = ((‖s‖ + 1) / 2) ^ 2 ↔ ‖s‖ = 1 := by
  constructor
  · intro h
    have h0 : (‖s‖ - 1) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp h0]
  · intro h; rw [h]; norm_num

/-- Counterexamples inside the open unit disk ($s = 0$ and $s = 1/2$) demonstrating strict
inequality $|s| < ((|s| + 1) / 2)^2$, correcting the prose remark claiming failure inside the
unit disk. -/
theorem complex_am_gm_modulus_inside_disk_counterexample :
    (‖(0 : ℂ)‖ < 1 ∧ ‖(0 : ℂ)‖ < ((‖(0 : ℂ)‖ + 1) / 2) ^ 2) ∧
    (‖(1 / 2 : ℂ)‖ < 1 ∧ ‖(1 / 2 : ℂ)‖ < ((‖(1 / 2 : ℂ)‖ + 1) / 2) ^ 2) := by
  norm_num

end ComplexAmGm

/-! ### 2. Characterization of Symmetric Continuous Binary Means and Generalized Entropy -/

section MeanCharacterization

/-- Profile function $h : \mathbb{R} \to \mathbb{R}$ characterizing a symmetric continuous
positive binary mean via $M(x, y) = (x + y) h(\ln(y / x))$. -/
structure IsMeanProfile (h : ℝ → ℝ) : Prop where
  /-- Continuity of $h$ on $\mathbb{R}$. -/
  continuous : Continuous h
  /-- Evenness: $h(-t) = h(t)$ for all $t \in \mathbb{R}$. -/
  even : ∀ t : ℝ, h (-t) = h t
  /-- Normalization at the origin: $h(0) = 1 / 2$. -/
  at_zero : h 0 = 1 / 2
  /-- Monotonicity ratio bounds for $0 \le t_1 \le t_2$. -/
  ratio_bounds : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ →
    Real.exp t₁ * (Real.exp t₂ + 1) / (Real.exp t₂ * (Real.exp t₁ + 1)) ≤ h t₁ / h t₂ ∧
    h t₁ / h t₂ ≤ (Real.exp t₂ + 1) / (Real.exp t₁ + 1)

/-- Strict positivity $h(t) > 0$ for all $t \in \mathbb{R}$, deduced from `at_zero`, `even`,
and the lower ratio bound at $(0, |t|)$. -/
theorem IsMeanProfile.pos {h : ℝ → ℝ} (hh : IsMeanProfile h) (t : ℝ) : 0 < h t := by
  have hlb := (hh.ratio_bounds le_rfl (abs_nonneg t)).1
  rw [hh.at_zero, Real.exp_zero] at hlb
  have hdiv : 0 < (1 / 2 : ℝ) / h |t| :=
    lt_of_lt_of_le (by positivity) hlb
  have habs : 0 < h |t| := by
    by_contra hle
    push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) hle]
  rcases abs_choice t with h_eq | h_eq
  · rwa [h_eq] at habs
  · rwa [h_eq, hh.even] at habs

/-- Unconditional witness for `IsMeanProfile`: the constant profile $h(t) = 1 / 2$ generating
the arithmetic mean $A(x, y) = (x + y) / 2$. -/
theorem isMeanProfile_const_half : IsMeanProfile (fun _ ↦ 1 / 2) := by
  refine ⟨continuous_const, fun _ ↦ rfl, rfl, fun t₁ t₂ _ hle ↦ ?_⟩
  have hexp : Real.exp t₁ ≤ Real.exp t₂ := Real.exp_le_exp.mpr hle
  have h1 : (1 / 2 : ℝ) / (1 / 2) = 1 := by norm_num
  rw [h1]
  refine ⟨(div_le_one (by positivity)).mpr (by nlinarith),
    (one_le_div (by positivity)).mpr (by linarith)⟩

/-- Unconditional non-constant witness for `IsMeanProfile`: the profile
$h(t) = e^{t / 2} / (1 + e^t)$ generating the geometric mean $G(x, y) = \sqrt{xy}$. -/
theorem isMeanProfile_geom : IsMeanProfile (fun t ↦ Real.exp (t / 2) / (1 + Real.exp t)) := by
  refine ⟨(Real.continuous_exp.comp (continuous_id.div_const 2)).div
    (continuous_const.add Real.continuous_exp) fun _ ↦ by positivity, ?_, ?_, ?_⟩
  · intro t
    have he : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg, Real.exp_neg, he]
    field_simp [(Real.exp_pos (t / 2)).ne', (by positivity : 1 + Real.exp (t / 2) *
      Real.exp (t / 2) ≠ 0)]
    ring
  · norm_num
  · intro t₁ t₂ _ hle
    set u₁ := Real.exp (t₁ / 2)
    set u₂ := Real.exp (t₂ / 2)
    have hu₁ : 0 < u₁ := Real.exp_pos _
    have hu₂ : 0 < u₂ := Real.exp_pos _
    have hu₁₂ : u₁ ≤ u₂ := Real.exp_le_exp.mpr (by linarith)
    have he₁ : Real.exp t₁ = u₁ ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have he₂ : Real.exp t₂ = u₂ ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [he₁, he₂]
    have hrat : (u₁ / (1 + u₁ ^ 2)) / (u₂ / (1 + u₂ ^ 2)) =
        (u₁ / u₂) * ((u₂ ^ 2 + 1) / (u₁ ^ 2 + 1)) := by
      field_simp [hu₂.ne', (by positivity : 1 + u₁ ^ 2 ≠ 0),
        (by positivity : 1 + u₂ ^ 2 ≠ 0)]
      ring
    rw [hrat]
    have hq : u₁ / u₂ ≤ 1 := (div_le_one hu₂).mpr hu₁₂
    have hfac : 0 ≤ (u₂ ^ 2 + 1) / (u₁ ^ 2 + 1) := by positivity
    constructor
    · have hsq : u₁ ^ 2 / u₂ ^ 2 ≤ u₁ / u₂ := by
        rw [← div_pow, sq]
        exact mul_le_of_le_one_left (div_nonneg hu₁.le hu₂.le) hq
      simpa [div_mul_div_comm] using mul_le_mul_of_nonneg_right hsq hfac
    · simpa using mul_le_mul_of_nonneg_right hq hfac

/-- Every symmetric continuous positive abstract mean $M$ on $(0, \infty)^2$ admits a unique
profile function $h$ satisfying `IsMeanProfile h` such that
$M(x, y) = (x + y) h(\ln(y / x))$ for all $x, y > 0$. -/
theorem exists_meanProfile_of_mean {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    (hsym : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → M x y = M y x)
    (hcont : ContinuousOn (Function.uncurry M) (Ioi 0 ×ˢ Ioi 0)) :
    ∃! h : ℝ → ℝ, IsMeanProfile h ∧
      ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → M x y = (x + y) * h (Real.log (y / x)) := by
  let h : ℝ → ℝ := fun t ↦ M 1 (Real.exp t) / (1 + Real.exp t)
  have hh_prof : IsMeanProfile h := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hnum : Continuous fun t : ℝ ↦ M 1 (Real.exp t) := by
        have hg : Continuous fun t : ℝ ↦ ((1 : ℝ), Real.exp t) :=
          continuous_const.prodMk Real.continuous_exp
        exact hcont.comp_continuous hg fun t ↦ ⟨zero_lt_one, Real.exp_pos t⟩
      exact hnum.div (continuous_const.add Real.continuous_exp) fun t ↦ by positivity
    · intro t
      dsimp only [h]
      have het : 0 < Real.exp t := Real.exp_pos t
      have hhom := hM.homogeneous het zero_lt_one (Real.exp_pos (-t))
      rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        hsym het zero_lt_one] at hhom
      have hden : 1 + Real.exp (-t) = (1 + Real.exp t) / Real.exp t := by
        rw [Real.exp_neg]; field_simp [het.ne']; ring
      rw [hden, div_div_eq_mul_div, mul_comm (M 1 (Real.exp (-t))), ← hhom]
    · dsimp only [h]
      rw [Real.exp_zero, hM.unbiased zero_lt_one]; norm_num
    · intro t₁ t₂ _ hle
      dsimp only [h]
      set u₁ := Real.exp t₁
      set u₂ := Real.exp t₂
      have hu₁ : 0 < u₁ := Real.exp_pos t₁
      have hu₂ : 0 < u₂ := Real.exp_pos t₂
      have hu₁₂ : u₁ ≤ u₂ := Real.exp_le_exp.mpr hle
      have hM₁ : 0 < M 1 u₁ := hM.pos zero_lt_one hu₁
      have hM₂ : 0 < M 1 u₂ := hM.pos zero_lt_one hu₂
      have hrat : (M 1 u₁ / (1 + u₁)) / (M 1 u₂ / (1 + u₂)) =
          (M 1 u₁ / M 1 u₂) * ((u₂ + 1) / (u₁ + 1)) := by
        field_simp [hM₂.ne', (by linarith : 1 + u₁ ≠ 0), (by linarith : 1 + u₂ ≠ 0)]
        ring
      rw [hrat]
      constructor
      · have hhom1 : u₁ * M 1 u₂ = M u₁ (u₁ * u₂) := by
          rw [← hM.homogeneous hu₁ zero_lt_one hu₂, mul_one]
        have hhom2 : u₂ * M 1 u₁ = M u₂ (u₁ * u₂) := by
          rw [← hM.homogeneous hu₂ zero_lt_one hu₁, mul_one, mul_comm u₂ u₁]
        have hmono : u₁ * M 1 u₂ ≤ u₂ * M 1 u₁ := by
          rw [hhom1, hhom2]
          exact hM.mono_left hu₁ hu₁₂ (mul_pos hu₁ hu₂)
        have hdiv : u₁ / u₂ ≤ M 1 u₁ / M 1 u₂ :=
          (div_le_div_iff₀ hu₂ hM₂).mpr (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hdiv (div_nonneg (by positivity) (by positivity) :
          0 ≤ (u₂ + 1) / (u₁ + 1))
        simpa [div_mul_div_comm] using hmul
      · have hmono : M 1 u₁ ≤ M 1 u₂ := hM.mono_right zero_lt_one hu₁ hu₁₂
        have hdiv : M 1 u₁ / M 1 u₂ ≤ 1 := (div_le_one hM₂).mpr hmono
        have hmul := mul_le_mul_of_nonneg_right hdiv (div_nonneg (by positivity) (by positivity) :
          0 ≤ (u₂ + 1) / (u₁ + 1))
        simpa using hmul
  refine ⟨h, ⟨hh_prof, ?_⟩, ?_⟩
  · intro x y hx hy
    dsimp only [h]
    rw [Real.exp_log (div_pos hy hx)]
    have hxy : 1 + y / x = (x + y) / x := by field_simp [hx.ne']
    have hhom : x * M 1 (y / x) = M x y := by
      rw [← hM.homogeneous hx zero_lt_one (div_pos hy hx), mul_one, mul_div_cancel₀ _ hx.ne']
    rw [hxy, ← hhom]
    field_simp [hx.ne', (add_pos hx hy).ne']
  · rintro h' ⟨_, hrep⟩
    funext t
    have h1 := hrep zero_lt_one (Real.exp_pos t)
    rw [div_one, Real.log_exp] at h1
    dsimp only [h]
    rw [h1, mul_div_cancel_left₀ _ (by positivity)]

private lemma mul_add_one_mono_of_isMeanProfile {h : ℝ → ℝ} (hh : IsMeanProfile h)
    {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    (Real.exp t₁ + 1) * h t₁ ≤ (Real.exp t₂ + 1) * h t₂ := by
  have hnonneg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      (Real.exp a + 1) * h a ≤ (Real.exp b + 1) * h b := by
    intro a b ha hab
    have hub := (hh.ratio_bounds ha hab).2
    have hmul := (div_le_div_iff₀ (hh.pos b) (by positivity : 0 < Real.exp a + 1)).mp hub
    linarith
  have hnonpos : ∀ ⦃a b : ℝ⦄, a ≤ b → b ≤ 0 →
      (Real.exp a + 1) * h a ≤ (Real.exp b + 1) * h b := by
    intro a b hab hb
    have hlb := (hh.ratio_bounds (neg_nonneg.mpr hb) (neg_le_neg hab)).1
    rw [hh.even b, hh.even a] at hlb
    have hrew : Real.exp (-b) * (Real.exp (-a) + 1) /
        (Real.exp (-a) * (Real.exp (-b) + 1)) = (Real.exp a + 1) / (Real.exp b + 1) := by
      rw [Real.exp_neg, Real.exp_neg]
      have ha' : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
      have hb' : Real.exp b ≠ 0 := (Real.exp_pos b).ne'
      have h1 : (Real.exp b)⁻¹ + 1 ≠ 0 := by positivity
      have h2 : Real.exp b + 1 ≠ 0 := by positivity
      field_simp [ha', hb', h1, h2]
      ring
    rw [hrew] at hlb
    have hmul := (div_le_div_iff₀ (by positivity : 0 < Real.exp b + 1) (hh.pos a)).mp hlb
    linarith
  rcases le_total 0 t₁ with ht₁ | ht₁
  · exact hnonneg ht₁ hle
  · rcases le_total t₂ 0 with ht₂ | ht₂
    · exact hnonpos hle ht₂
    · exact le_trans (hnonpos ht₁ le_rfl) (hnonneg le_rfl ht₂)

/-- Conversely, every profile function $h$ satisfying `IsMeanProfile h` generates a symmetric
continuous positive abstract mean $M(x, y) = (x + y) h(\ln(y / x))$ on $(0, \infty)^2$. -/
theorem isPosAbstractMean_of_meanProfile {h : ℝ → ℝ} (hh : IsMeanProfile h) :
    IsPosAbstractMean (fun x y ↦ (x + y) * h (Real.log (y / x))) ∧
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      (x + y) * h (Real.log (y / x)) = (y + x) * h (Real.log (x / y))) ∧
    ContinuousOn (Function.uncurry fun x y ↦ (x + y) * h (Real.log (y / x)))
      (Ioi 0 ×ˢ Ioi 0) := by
  have hsym : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y →
      (x + y) * h (Real.log (y / x)) = (y + x) * h (Real.log (x / y)) := by
    intro x y hx hy
    have hlog : Real.log (x / y) = -Real.log (y / x) := by
      rw [Real.log_div hx.ne' hy.ne', Real.log_div hy.ne' hx.ne']; ring
    rw [hlog, hh.even, add_comm]
  have hmr : ∀ ⦃x y₁ y₂ : ℝ⦄, 0 < x → 0 < y₁ → y₁ ≤ y₂ →
      (x + y₁) * h (Real.log (y₁ / x)) ≤ (x + y₂) * h (Real.log (y₂ / x)) := by
    intro x y₁ y₂ hx hy₁ hle
    have hy₂ : 0 < y₂ := lt_of_lt_of_le hy₁ hle
    have hlog_le : Real.log (y₁ / x) ≤ Real.log (y₂ / x) :=
      Real.log_le_log (div_pos hy₁ hx) (div_le_div_of_nonneg_right hle hx.le)
    have hmono := mul_add_one_mono_of_isMeanProfile hh hlog_le
    rw [Real.exp_log (div_pos hy₁ hx), Real.exp_log (div_pos hy₂ hx)] at hmono
    have hxmul := mul_le_mul_of_nonneg_left hmono hx.le
    have h1 : x * ((y₁ / x + 1) * h (Real.log (y₁ / x))) =
        (x + y₁) * h (Real.log (y₁ / x)) := by field_simp [hx.ne']; ring
    have h2 : x * ((y₂ / x + 1) * h (Real.log (y₂ / x))) =
        (x + y₂) * h (Real.log (y₂ / x)) := by field_simp [hx.ne']; ring
    rwa [h1, h2] at hxmul
  refine ⟨IsPosAbstractMean.of_unbiased_hom_mono ?_ ?_ ?_ hmr, hsym, ?_⟩
  · intro x hx
    rw [div_self hx.ne', Real.log_one, hh.at_zero]; ring
  · intro a x y ha hx _
    rw [mul_div_mul_left _ _ ha.ne']; ring
  · intro x₁ x₂ y hx₁ hle hy
    have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hle
    rw [hsym hx₁ hy, hsym hx₂ hy]
    exact hmr hy hx₁ hle
  · refine (continuous_fst.add continuous_snd).continuousOn.mul ?_
    refine hh.continuous.comp_continuousOn ?_
    refine ContinuousOn.log (continuous_snd.continuousOn.div continuous_fst.continuousOn
      fun p hp ↦ hp.1.ne') fun p hp ↦ (div_pos hp.2 hp.1).ne'

/-- Generalized binary entropy $H(p_1, p_2) = -\ln M(p_1, p_2)$ induced by a binary mean $M$. -/
noncomputable def generalizedEntropy (M : ℝ → ℝ → ℝ) (p₁ p₂ : ℝ) : ℝ :=
  -Real.log (M p₁ p₂)

theorem generalizedEntropy_def (M : ℝ → ℝ → ℝ) (p₁ p₂ : ℝ) :
    generalizedEntropy M p₁ p₂ = -Real.log (M p₁ p₂) := by rfl

/-- Characterization of generalized binary entropies: for any symmetric continuous positive
abstract mean $M$, there exists a unique profile $h$ satisfying `IsMeanProfile h` such that
$H(p_1, p_2) = -\ln(p_1 + p_2) - \ln h(\ln(p_2 / p_1))$ for all $p_1, p_2 > 0$. -/
theorem generalizedEntropy_eq_of_mean {M : ℝ → ℝ → ℝ} (hM : IsPosAbstractMean M)
    (hsym : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → M x y = M y x)
    (hcont : ContinuousOn (Function.uncurry M) (Ioi 0 ×ˢ Ioi 0)) :
    ∃! h : ℝ → ℝ, IsMeanProfile h ∧
      ∀ ⦃p₁ p₂ : ℝ⦄, 0 < p₁ → 0 < p₂ →
        generalizedEntropy M p₁ p₂ =
          -Real.log (p₁ + p₂) - Real.log (h (Real.log (p₂ / p₁))) := by
  obtain ⟨h, ⟨hh, hrep⟩, huniq⟩ := exists_meanProfile_of_mean hM hsym hcont
  refine ⟨h, ⟨hh, ?_⟩, ?_⟩
  · intro p₁ p₂ hp₁ hp₂
    rw [generalizedEntropy_def, hrep hp₁ hp₂,
      Real.log_mul (add_pos hp₁ hp₂).ne' (hh.pos _).ne']
    ring
  · rintro h' ⟨hh', hrep'⟩
    refine huniq h' ⟨hh', fun x y hx hy ↦ ?_⟩
    have hlog := hrep' hx hy
    rw [generalizedEntropy_def] at hlog
    have heq : Real.log (M x y) = Real.log ((x + y) * h' (Real.log (y / x))) := by
      rw [Real.log_mul (add_pos hx hy).ne' (hh'.pos _).ne']
      linarith
    exact Real.log_injOn_pos (hM.pos hx hy) (mul_pos (add_pos hx hy) (hh'.pos _)) heq

/-- Converse characterization of generalized binary entropies from a profile function $h$
satisfying `IsMeanProfile h`. -/
theorem generalizedEntropy_of_meanProfile {h : ℝ → ℝ} (hh : IsMeanProfile h) :
    let M : ℝ → ℝ → ℝ := fun x y ↦ (x + y) * h (Real.log (y / x))
    IsPosAbstractMean M ∧
    (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → M x y = M y x) ∧
    ContinuousOn (Function.uncurry M) (Ioi 0 ×ˢ Ioi 0) ∧
    ∀ ⦃p₁ p₂ : ℝ⦄, 0 < p₁ → 0 < p₂ →
      generalizedEntropy M p₁ p₂ =
        -Real.log (p₁ + p₂) - Real.log (h (Real.log (p₂ / p₁))) := by
  obtain ⟨hM, hsym, hcont⟩ := isPosAbstractMean_of_meanProfile hh
  refine ⟨hM, hsym, hcont, fun p₁ p₂ hp₁ hp₂ ↦ ?_⟩
  rw [generalizedEntropy_def, Real.log_mul (add_pos hp₁ hp₂).ne' (hh.pos _).ne']
  ring

/-- Shannon binary entropy as generalized entropy of the self-weighted geometric mean
$G_{p_1, p_2}(p_1, p_2) = p_1^{p_1} p_2^{p_2}$. -/
theorem shannonEntropy_eq_generalizedEntropy {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    generalizedEntropy (fun x y ↦ weightedGeomMean x y x y) p₁ p₂ =
      -p₁ * Real.log p₁ - p₂ * Real.log p₂ := by
  rw [generalizedEntropy_def, weightedGeomMean_def,
    Real.log_mul (Real.rpow_pos_of_pos hp₁ p₁).ne' (Real.rpow_pos_of_pos hp₂ p₂).ne',
    Real.log_rpow hp₁, Real.log_rpow hp₂]
  ring

/-- Bridge between the canonical Shannon entropy `InformationTheory.shannonEntropyReal` of a
binary `PMF Bool` and `generalizedEntropy` of the self-weighted geometric mean. -/
theorem shannonEntropyReal_eq_generalizedEntropy (p : PMF Bool)
    (ht : 0 < (p true).toReal) (hf : 0 < (p false).toReal) :
    InformationTheory.shannonEntropyReal p.toMeasure =
      generalizedEntropy (fun x y ↦ weightedGeomMean x y x y)
        (p true).toReal (p false).toReal := by
  rw [InformationTheory.shannonEntropyReal_toMeasure,
    InformationTheory.pmfShannonEntropyReal_def, Fintype.sum_bool,
    Real.negMulLog, Real.negMulLog, shannonEntropy_eq_generalizedEntropy ht hf]
  ring

/-- Rényi binary entropy of order $\alpha \neq 1$ as generalized entropy of Gini's mean
$Gi_{1, \alpha}(p_1, p_2)$ on the probability simplex $p_1 + p_2 = 1$. -/
theorem renyiEntropy_eq_generalizedEntropy {p₁ p₂ α : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hsum : p₁ + p₂ = 1) (hα : α ≠ 1) :
    generalizedEntropy (giniMean 1 α) p₁ p₂ =
      (1 / (1 - α)) * Real.log (p₁ ^ α + p₂ ^ α) := by
  have h1α : (1 : ℝ) ≠ α := Ne.symm hα
  have hden : 0 < p₁ ^ α + p₂ ^ α :=
    add_pos (Real.rpow_pos_of_pos hp₁ α) (Real.rpow_pos_of_pos hp₂ α)
  have hgini : giniMean 1 α p₁ p₂ = Convex.giniMean 1 α ![p₁, p₂] := giniMean_def 1 α p₁ p₂
  rw [generalizedEntropy_def, hgini, Convex.giniMean_apply_of_ne (Ne.symm hα) ![p₁, p₂],
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.rpow_one, hsum]
  rw [Real.log_rpow (div_pos zero_lt_one hden), Real.log_div one_ne_zero hden.ne', Real.log_one]
  ring

end MeanCharacterization

/-! ### 3. Classical Inequalities Expressed in Mean Form -/

section ClassicalMeanForms

/-- Integral functional $J(f) = \int_a^b f(x)\,dx$. -/
noncomputable def intervalMeanIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, f x

theorem intervalMeanIntegral_def (a b : ℝ) (f : ℝ → ℝ) :
    intervalMeanIntegral a b f = ∫ x in a..b, f x := by rfl

/-- Square-root integral functional $K(f) = \sqrt{\int_a^b f(x)\,dx}$. -/
noncomputable def intervalSqrtIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in a..b, f x)

theorem intervalSqrtIntegral_def (a b : ℝ) (f : ℝ → ℝ) :
    intervalSqrtIntegral a b f = Real.sqrt (∫ x in a..b, f x) := by rfl

private lemma integral_mul_eq_zero_of_integral_rpow_eq_zero {a b p : ℝ} (hab : a ≤ b) (hp : 0 < p)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hzero : ∫ x in a..b, f x ^ p = 0) :
    ∫ x in a..b, f x * g x = 0 := by
  rw [intervalIntegral.integral_of_le hab] at hzero ⊢
  have hf_p : ContinuousOn (fun x ↦ f x ^ p) (Icc a b) :=
    hf.rpow_const fun _ _ ↦ Or.inr hp.le
  have hint : IntegrableOn (fun x ↦ f x ^ p) (Ioc a b) volume :=
    hf_p.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x ↦ f x ^ p := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun x hx ↦
      Real.rpow_nonneg (hf0 x (Ioc_subset_Icc_self hx)) p
  have hae : (fun x ↦ f x ^ p) =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  have hmul : (fun x ↦ f x * g x) =ᵐ[volume.restrict (Ioc a b)] 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with x hx hmem
    have hfx : f x = 0 :=
      (Real.rpow_eq_zero (hf0 x (Ioc_subset_Icc_self hmem)) hp.ne').mp hx
    simp [hfx]
  rw [integral_congr_ae hmul]
  simp

/-- Hölder's inequality in mean form: for continuous nonnegative $f, g$ on $[a, b]$ and conjugate
exponents $p, q > 1$ with $1/p + 1/q = 1$,
$J(G(f, g)^2) \le G_{1/p, 1/q}(J(f^p), J(g^q))$. -/
theorem holder_mean_form {a b p q : ℝ} (hab : a ≤ b) (hp : 1 < p) (hq : 1 < q)
    (hpq : 1 / p + 1 / q = 1) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    intervalMeanIntegral a b (fun x ↦ (geomMean (f x) (g x)) ^ 2) ≤
      weightedGeomMean (1 / p) (1 / q)
        (intervalMeanIntegral a b (fun x ↦ f x ^ p))
        (intervalMeanIntegral a b (fun x ↦ g x ^ q)) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [intervalMeanIntegral_def, intervalMeanIntegral_def, intervalMeanIntegral_def,
    weightedGeomMean_def]
  have hfg_eq : ∫ x in a..b, (geomMean (f x) (g x)) ^ 2 = ∫ x in a..b, f x * g x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    rw [geomMean_def, Real.sq_sqrt (mul_nonneg (hf0 x hx) (hg0 x hx))]
  rw [hfg_eq]
  set A := ∫ x in a..b, f x ^ p
  set B := ∫ x in a..b, g x ^ q
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x hx ↦
    Real.rpow_nonneg (hf0 x hx) p
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hab fun x hx ↦
    Real.rpow_nonneg (hg0 x hx) q
  rcases eq_or_lt_of_le hA0 with hA | hA
  · rw [integral_mul_eq_zero_of_integral_rpow_eq_zero hab hp0 hf hf0 hA.symm]
    exact mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  rcases eq_or_lt_of_le hB0 with hB | hB
  · have hzero := integral_mul_eq_zero_of_integral_rpow_eq_zero (g := f) hab hq0 hg hg0 hB.symm
    have hcomm : ∫ x in a..b, f x * g x = ∫ x in a..b, g x * f x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm (f x) (g x)
    rw [hcomm, hzero]
    exact mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
  have hAp : 0 < A ^ (1 / p) := Real.rpow_pos_of_pos hA _
  have hBq : 0 < B ^ (1 / q) := Real.rpow_pos_of_pos hB _
  have hfp_int : IntervalIntegrable (fun x ↦ f x ^ p) volume a b :=
    (hf.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hab
  have hgq_int : IntervalIntegrable (fun x ↦ g x ^ q) volume a b :=
    (hg.rpow_const fun _ _ ↦ Or.inr hq0.le).intervalIntegrable_of_Icc hab
  have hfg_int : IntervalIntegrable (fun x ↦ f x * g x / (A ^ (1 / p) * B ^ (1 / q))) volume a b :=
    ((hf.mul hg).intervalIntegrable_of_Icc hab).div_const _
  have hrhs_int : IntervalIntegrable
      (fun x ↦ (1 / p) * (f x ^ p / A) + (1 / q) * (g x ^ q / B)) volume a b :=
    ((hfp_int.div_const A).const_mul (1 / p)).add ((hgq_int.div_const B).const_mul (1 / q))
  have hmono := intervalIntegral.integral_mono_on hab hfg_int hrhs_int fun x hx ↦ by
    have hy := Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr hp0.le)
      (one_div_nonneg.mpr hq0.le) (div_nonneg (Real.rpow_nonneg (hf0 x hx) p) hA.le)
      (div_nonneg (Real.rpow_nonneg (hg0 x hx) q) hB.le) hpq
    rw [Real.div_rpow (Real.rpow_nonneg (hf0 x hx) p) hA.le,
      Real.div_rpow (Real.rpow_nonneg (hg0 x hx) q) hB.le,
      ← Real.rpow_mul (hf0 x hx), ← Real.rpow_mul (hg0 x hx),
      mul_one_div_cancel hp0.ne', mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one,
      div_mul_div_comm] at hy
    exact hy
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((hfp_int.div_const A).const_mul _) ((hgq_int.div_const B).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    div_self hA.ne', div_self hB.ne', mul_one, mul_one, hpq] at hmono
  exact (div_le_one (mul_pos hAp hBq)).mp hmono

/-- Cauchy–Bunyakovskii inequality in mean form: for continuous nonnegative $f, g$ on $[a, b]$,
$J(G(f, g)^2) \le G(J(f^2), J(g^2))$. -/
theorem cauchy_bunyakovskii_mean_form {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    intervalMeanIntegral a b (fun x ↦ (geomMean (f x) (g x)) ^ 2) ≤
      geomMean (intervalMeanIntegral a b (fun x ↦ f x ^ 2))
        (intervalMeanIntegral a b (fun x ↦ g x ^ 2)) := by
  have h := holder_mean_form hab (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 2)
    (by norm_num) hf hg hf0 hg0
  have hA0 : 0 ≤ intervalMeanIntegral a b (fun x ↦ f x ^ 2) :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (f x)
  have hB0 : 0 ≤ intervalMeanIntegral a b (fun x ↦ g x ^ 2) :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (g x)
  have hrew_f : (fun x ↦ f x ^ (2 : ℝ)) = fun x ↦ f x ^ 2 := funext fun x ↦ Real.rpow_two (f x)
  have hrew_g : (fun x ↦ g x ^ (2 : ℝ)) = fun x ↦ g x ^ 2 := funext fun x ↦ Real.rpow_two (g x)
  rw [hrew_f, hrew_g, weightedGeomMean_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_mul hA0, ← geomMean_def] at h
  exact h

/-- Minkowski's $L^2$ inequality in mean form: for continuous nonnegative $f, g$ on $[a, b]$,
$K(A(f, g)^2) \le A(K(f^2), K(g^2))$. -/
theorem minkowski_mean_form {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    intervalSqrtIntegral a b (fun x ↦ (arithMean (f x) (g x)) ^ 2) ≤
      arithMean (intervalSqrtIntegral a b (fun x ↦ f x ^ 2))
        (intervalSqrtIntegral a b (fun x ↦ g x ^ 2)) := by
  have hcb := cauchy_bunyakovskii_mean_form hab hf hg hf0 hg0
  rw [intervalMeanIntegral_def, intervalMeanIntegral_def, intervalMeanIntegral_def,
    geomMean_def] at hcb
  have hfg_eq : ∫ x in a..b, (geomMean (f x) (g x)) ^ 2 = ∫ x in a..b, f x * g x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    rw [geomMean_def, Real.sq_sqrt (mul_nonneg (hf0 x hx) (hg0 x hx))]
  rw [hfg_eq] at hcb
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, g x ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (f x)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (g x)
  have hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hexp : ∫ x in a..b, (arithMean (f x) (g x)) ^ 2 =
      (A + 2 * (∫ x in a..b, f x * g x) + B) / 4 := by
    have hpt : (fun x ↦ (arithMean (f x) (g x)) ^ 2) =
        fun x ↦ (f x ^ 2 + 2 * (f x * g x) + g x ^ 2) / 4 := funext fun x ↦ by
      rw [arithMean_def]; ring
    rw [hpt, intervalIntegral.integral_div,
      intervalIntegral.integral_add (hf2.add (hfg.const_mul 2)) hg2,
      intervalIntegral.integral_add hf2 (hfg.const_mul 2),
      intervalIntegral.integral_const_mul]
  rw [intervalSqrtIntegral_def, intervalSqrtIntegral_def, intervalSqrtIntegral_def,
    arithMean_def, hexp]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_pow, add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0, mul_assoc, ← Real.sqrt_mul hA0]
  linarith

/-- The triangle inequality in any real seminormed vector space expressed via the arithmetic mean:
$\|\frac{1}{2}(x + y)\| \le A(\|x\|, \|y\|)$. -/
theorem triangle_ineq_arithMean {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) : ‖(1 / 2 : ℝ) • (x + y)‖ ≤ arithMean ‖x‖ ‖y‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), arithMean_def]
  linarith [norm_add_le x y]

end ClassicalMeanForms

/-! ### 4. Du Plessis Pointwise, Kernel, and Integral Estimates -/

section DuPlessis

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (a : ι → ℝ) (p : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∏ i ∈ s, a i) ^ p = ∏ i ∈ s, a i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (ha i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)]

/-- Pointwise du Plessis inequality on $\mathbb{R}^n$:
$n^{n / 2} \prod_{k = 1}^n |x_k| \le \|x\|^n$. -/
theorem duPlessis_pointwise {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) ^ ((n : ℝ) / 2) * ∏ k : Fin n, |x k| ≤ ‖x‖ ^ n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n ↦ (1 : ℝ) / n) (fun k : Fin n ↦ x k ^ 2)
    (fun _ _ ↦ by positivity)
    (by simp [hnR.ne'])
    (fun k _ ↦ sq_nonneg (x k))
  have hnorm : ∑ k : Fin n, (1 : ℝ) / n * x k ^ 2 = ‖x‖ ^ 2 / n := by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hlhs : ∏ k : Fin n, (x k ^ 2) ^ ((1 : ℝ) / n) =
      (∏ k : Fin n, |x k|) ^ ((2 : ℝ) / n) := by
    rw [finset_prod_rpow_eq Finset.univ (fun k ↦ |x k|) ((2 : ℝ) / n) (fun _ _ ↦ abs_nonneg _)]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← sq_abs (x k), ← Real.rpow_two |x k|, ← Real.rpow_mul (abs_nonneg _)]
    ring_nf
  rw [hlhs, hnorm] at ham
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) _)
    ham (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  rw [← Real.rpow_mul (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _),
    show (2 : ℝ) / n * ((n : ℝ) / 2) = 1 by field_simp [hnR.ne'], Real.rpow_one,
    Real.div_rpow (sq_nonneg ‖x‖) hnR.le, ← Real.rpow_two ‖x‖,
    ← Real.rpow_mul (norm_nonneg x), show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring,
    Real.rpow_natCast] at hpow
  have hmul := (le_div_iff₀ (Real.rpow_pos_of_pos hnR _)).mp hpow
  linarith

/-- Pointwise du Plessis estimate for the Sobolev/Riesz kernel on $\mathbb{R}^n$: for
$n > 0$, $\alpha < n$, and $x_k \neq y_k$ for all $k$,
$\|x - y\|^{-(n - \alpha)} \le n^{-(n - \alpha)/2} \prod_{k = 1}^n |x_k - y_k|^{-(1 - \alpha/n)}$.
-/
theorem duPlessis_sobolev_kernel {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α < n)
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : ∀ k : Fin n, x k ≠ y k) :
    1 / ‖x - y‖ ^ ((n : ℝ) - α) ≤
      (n : ℝ) ^ (-((n : ℝ) - α) / 2) / ∏ k : Fin n, |x k - y k| ^ (1 - α / n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hna : 0 < (n : ℝ) - α := sub_pos.mpr hα
  have hp : 0 < 1 - α / n := by
    have h1 : 1 - α / n = ((n : ℝ) - α) / n := by field_simp [hnR.ne']
    rw [h1]
    exact div_pos hna hnR
  have hpt := duPlessis_pointwise hn (x - y)
  have hsub : ∀ k : Fin n, |(x - y) k| = |x k - y k| := fun _ ↦ rfl
  simp_rw [hsub] at hpt
  have hprod_pos : 0 < ∏ k : Fin n, |x k - y k| :=
    Finset.prod_pos fun k _ ↦ abs_pos.mpr (sub_ne_zero.mpr (hxy k))
  have hlhs_pos : 0 < (n : ℝ) ^ ((n : ℝ) / 2) * ∏ k : Fin n, |x k - y k| :=
    mul_pos (Real.rpow_pos_of_pos hnR _) hprod_pos
  have hpow := Real.rpow_le_rpow hlhs_pos.le hpt hp.le
  have hexp1 : (n : ℝ) / 2 * (1 - α / n) = ((n : ℝ) - α) / 2 := by field_simp [hnR.ne']
  have hexp2 : (n : ℝ) * (1 - α / n) = (n : ℝ) - α := by field_simp [hnR.ne']
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hnR _).le hprod_pos.le,
    ← Real.rpow_mul hnR.le, hexp1,
    finset_prod_rpow_eq Finset.univ (fun k ↦ |x k - y k|) (1 - α / n) (fun _ _ ↦ abs_nonneg _),
    ← Real.rpow_natCast ‖x - y‖ n, ← Real.rpow_mul (norm_nonneg _), hexp2] at hpow
  have hden1 : 0 < (n : ℝ) ^ (((n : ℝ) - α) / 2) *
      ∏ k : Fin n, |x k - y k| ^ (1 - α / n) :=
    mul_pos (Real.rpow_pos_of_pos hnR _)
      (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hxy k))) _)
  have hinv := one_div_le_one_div_of_le hden1 hpow
  have hrhs : 1 / ((n : ℝ) ^ (((n : ℝ) - α) / 2) * ∏ k : Fin n, |x k - y k| ^ (1 - α / n)) =
      (n : ℝ) ^ (-((n : ℝ) - α) / 2) / ∏ k : Fin n, |x k - y k| ^ (1 - α / n) := by
    rw [show -((n : ℝ) - α) / 2 = -(((n : ℝ) - α) / 2) by ring, Real.rpow_neg hnR.le,
      inv_eq_one_div, div_div]
  rwa [hrhs] at hinv

private lemma ae_coord_ne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ k : Fin n, x k ≠ y k := by
  have hnull : ∀ k : Fin n, volume {y : EuclideanSpace ℝ (Fin n) | x k = y k} = 0 := by
    intro k
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      LinearMap.ker (EuclideanSpace.proj k).toLinearMap
    have hSne : S ≠ ⊤ := by
      intro htop
      have hmem : EuclideanSpace.single k (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
      simp [S] at hmem
    have hpre : {y : EuclideanSpace ℝ (Fin n) | x k = y k} =
        (fun y : EuclideanSpace ℝ (Fin n) ↦ y + (-x)) ⁻¹' (S : Set _) := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, EuclideanSpace.proj, PiLp.proj_apply, ← sub_eq_add_neg,
        PiLp.sub_apply, sub_eq_zero]
      exact eq_comm
    rw [hpre, measure_preimage_add_right volume (-x) (S : Set _)]
    exact Measure.addHaar_submodule volume S hSne
  have hunion : volume (⋃ k : Fin n, {y : EuclideanSpace ℝ (Fin n) | x k = y k}) = 0 :=
    measure_iUnion_null hnull
  have hcompl : {a : EuclideanSpace ℝ (Fin n) | ¬∀ k : Fin n, x k ≠ a k} =
      ⋃ k : Fin n, {y : EuclideanSpace ℝ (Fin n) | x k = y k} := by
    ext y; simp
  rw [ae_iff, hcompl]
  exact hunion

/-- Integral form of the du Plessis estimate: for $n > 0$, $\alpha \le n$, and a
measurable function $f : \mathbb{R}^n \to \mathbb{R}$ whose coordinate-product kernel majorant
is integrable,
$\int_{\mathbb{R}^n} \frac{|f(y)|}{\|x - y\|^{n - \alpha}}\,dy \le
n^{-(n - \alpha)/2} \int_{\mathbb{R}^n} \frac{|f(y)|}{\prod_k |x_k - y_k|^{1 - \alpha/n}}\,dy$.
-/
theorem duPlessis_integral_bound {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f)
    (hInt : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      |f y| / ∏ k : Fin n, |x k - y k| ^ (1 - α / n)) volume) :
    ∫ y : EuclideanSpace ℝ (Fin n), |f y| / ‖x - y‖ ^ ((n : ℝ) - α) ≤
      (n : ℝ) ^ (-((n : ℝ) - α) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin n), |f y| / ∏ k : Fin n, |x k - y k| ^ (1 - α / n) := by
  rcases eq_or_lt_of_le hα with rfl | hαlt
  · have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    simp [div_self hnR]
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      |f y| / ‖x - y‖ ^ ((n : ℝ) - α) ≤
        (n : ℝ) ^ (-((n : ℝ) - α) / 2) *
          (|f y| / ∏ k : Fin n, |x k - y k| ^ (1 - α / n)) := by
    filter_upwards [ae_coord_ne x] with y hy
    have hk := duPlessis_sobolev_kernel hn hαlt x y hy
    have hmul := mul_le_mul_of_nonneg_left hk (abs_nonneg (f y))
    have hL : |f y| * (1 / ‖x - y‖ ^ ((n : ℝ) - α)) = |f y| / ‖x - y‖ ^ ((n : ℝ) - α) := by ring
    have hR : |f y| * ((n : ℝ) ^ (-((n : ℝ) - α) / 2) / ∏ k : Fin n, |x k - y k| ^ (1 - α / n)) =
        (n : ℝ) ^ (-((n : ℝ) - α) / 2) *
          (|f y| / ∏ k : Fin n, |x k - y k| ^ (1 - α / n)) := by ring
    rwa [hL, hR] at hmul
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ |f y| / ‖x - y‖ ^ ((n : ℝ) - α)) volume :=
    ((continuous_abs.measurable.comp hf).div
      (((continuous_const.sub continuous_id).norm.measurable).pow_const
        ((n : ℝ) - α))).aestronglyMeasurable
  have hInt_lhs : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ |f y| / ‖x - y‖ ^ ((n : ℝ) - α)) volume := by
    refine (hInt.const_mul ((n : ℝ) ^ (-((n : ℝ) - α) / 2))).mono' hmeas ?_
    filter_upwards [hae] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hy
  rw [← integral_const_mul]
  exact integral_mono_ae hInt_lhs (hInt.const_mul _) hae

end DuPlessis

/-! ### 5. Jacobi Third Theta Function, Triple Product, and Global Minimum -/

section JacobiTheta

/-- Jacobi's third theta function
$\vartheta_3(z, q) = 1 + 2 \sum_{k = 1}^\infty q^{k^2} \cos(2 k z)$ for $z, q \in \mathbb{R}$,
defined via `Real.jacobiThetaSeries`. -/
noncomputable abbrev jacobiTheta3 (z q : ℝ) : ℝ :=
  Real.jacobiThetaSeries q z

theorem jacobiTheta3_def (z q : ℝ) :
    jacobiTheta3 z q = 1 + 2 * ∑' k : ℕ, q ^ ((k + 1) ^ 2) * Real.cos (2 * (k + 1) * z) := by
  rw [jacobiTheta3, Real.jacobiThetaSeries_def]
  congr 2
  exact tsum_congr fun k ↦ by push_cast; rfl

/-- Periodicity of $\vartheta_3(z, q)$ with period $\pi$ in $z$. -/
theorem jacobiTheta3_add_pi (z q : ℝ) : jacobiTheta3 (z + Real.pi) q = jacobiTheta3 z q := by
  rw [jacobiTheta3_def, jacobiTheta3_def]
  congr 2
  refine tsum_congr fun k ↦ ?_
  have harg : 2 * ((k : ℝ) + 1) * (z + Real.pi) =
      2 * ((k : ℝ) + 1) * z + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Even symmetry $\vartheta_3(-z, q) = \vartheta_3(z, q)$. -/
theorem jacobiTheta3_neg (z q : ℝ) : jacobiTheta3 (-z) q = jacobiTheta3 z q := by
  rw [jacobiTheta3_def, jacobiTheta3_def]
  congr 2
  refine tsum_congr fun k ↦ ?_
  rw [show 2 * ((k : ℝ) + 1) * -z = -(2 * ((k : ℝ) + 1) * z) by ring, Real.cos_neg]

/-- Reflection symmetry $\vartheta_3(\pi - z, q) = \vartheta_3(z, q)$. -/
theorem jacobiTheta3_pi_sub (z q : ℝ) : jacobiTheta3 (Real.pi - z) q = jacobiTheta3 z q := by
  rw [show Real.pi - z = -z + Real.pi by ring, jacobiTheta3_add_pi, jacobiTheta3_neg]

/-- Real Jacobi triple product identity for $\vartheta_3(z, q)$ for $|q| < 1$ and
$z \in \mathbb{R}$, via `Real.jacobiThetaSeries_eq_tprod`. -/
theorem jacobiTheta3_eq_tprod {q : ℝ} (hq : |q| < 1) (z : ℝ) :
    jacobiTheta3 z q =
      ∏' m : ℕ, (1 - q ^ (2 * (m + 1))) *
        (1 + 2 * Real.cos (2 * z) * q ^ (2 * m + 1) + q ^ (4 * m + 2)) :=
  Real.jacobiThetaSeries_eq_tprod hq z

private lemma complex_tripleFactor_eq_ofReal (q z : ℝ) (m : ℕ) :
    (1 - (q : ℂ) ^ (2 * (m + 1))) *
      (1 + (q : ℂ) ^ (2 * m + 1) * Complex.exp ((z : ℂ) * Complex.I) ^ 2) *
      (1 + (q : ℂ) ^ (2 * m + 1) / Complex.exp ((z : ℂ) * Complex.I) ^ 2) =
    (((1 - q ^ (2 * (m + 1))) *
      (1 + 2 * Real.cos (2 * z) * q ^ (2 * m + 1) + q ^ (4 * m + 2)) : ℝ) : ℂ) := by
  have hy2 : Complex.exp ((z : ℂ) * Complex.I) ^ 2 =
      Complex.exp (((2 * z : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hdiv : (q : ℂ) ^ (2 * m + 1) / Complex.exp ((z : ℂ) * Complex.I) ^ 2 =
      (q : ℂ) ^ (2 * m + 1) * Complex.exp (-(((2 * z : ℝ) : ℂ) * Complex.I)) := by
    rw [hy2, div_eq_mul_inv, Complex.exp_neg]
  have hcos : Complex.exp (((2 * z : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-(((2 * z : ℝ) : ℂ) * Complex.I)) = 2 * (Real.cos (2 * z) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]; ring
  have hexp1 : Complex.exp (((2 * z : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((2 * z : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpow : ((q : ℂ) ^ (2 * m + 1)) ^ 2 = ((q ^ (4 * m + 2) : ℝ) : ℂ) := by
    push_cast; rw [← pow_mul]; congr 1; omega
  rw [hdiv, hy2]
  have halg : (1 - (q : ℂ) ^ (2 * (m + 1))) *
        (1 + (q : ℂ) ^ (2 * m + 1) * Complex.exp (((2 * z : ℝ) : ℂ) * Complex.I)) *
        (1 + (q : ℂ) ^ (2 * m + 1) * Complex.exp (-(((2 * z : ℝ) : ℂ) * Complex.I))) =
      (1 - (q : ℂ) ^ (2 * (m + 1))) *
        (1 + (q : ℂ) ^ (2 * m + 1) *
          (Complex.exp (((2 * z : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-(((2 * z : ℝ) : ℂ) * Complex.I))) +
          ((q : ℂ) ^ (2 * m + 1)) ^ 2 *
            (Complex.exp (((2 * z : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((2 * z : ℝ) : ℂ) * Complex.I)))) := by ring
  rw [halg, hcos, hexp1, hpow]; push_cast; ring

private lemma multipliable_real_tripleFactor {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    Multipliable fun n : ℕ ↦ (1 - q ^ (2 * (n + 1))) *
      (1 + 2 * Real.cos (2 * z) * q ^ (2 * n + 1) + q ^ (4 * n + 2)) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  obtain ⟨L, hL⟩ := (Complex.multipliable_jacobi_triple_product hq_norm
    (Complex.exp ((z : ℂ) * Complex.I))).congr (complex_tripleFactor_eq_ofReal q z)
  refine ⟨L.re, ((Complex.continuous_re.tendsto L).comp hL).congr fun s ↦ ?_⟩
  simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]

private lemma jacobiTheta3_eq_tsum_int {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    (jacobiTheta3 z q : ℂ) =
      ∑' n : ℤ, (q : ℂ) ^ (n.natAbs ^ 2) * Complex.exp (2 * Complex.I * n * z) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hreal :
      (∏' m : ℕ, (((1 - q ^ (2 * (m + 1))) *
        (1 + 2 * Real.cos (2 * z) * q ^ (2 * m + 1) + q ^ (4 * m + 2)) : ℝ) : ℂ)) =
      ((∏' m : ℕ, (1 - q ^ (2 * (m + 1))) *
        (1 + 2 * Real.cos (2 * z) * q ^ (2 * m + 1) + q ^ (4 * m + 2)) : ℝ) : ℂ) :=
    ((multipliable_real_tripleFactor hq0 hq1 z).hasProd.map
      Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  rw [jacobiTheta3_eq_tprod (abs_lt.mpr ⟨by linarith, hq1⟩) z, ← hreal,
    ← tprod_congr (complex_tripleFactor_eq_ofReal q z),
    Complex.jacobi_triple_product hq_norm (Complex.exp_ne_zero _)]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_int_mul]; congr 2; push_cast; ring

/-- Bridge to Mathlib's two-variable Jacobi theta function `jacobiTheta₂`: for $0 < q < 1$ and
$z \in \mathbb{R}$,
$\vartheta_3(z, q) = \theta(z / \pi, -(i \ln q) / \pi)$. -/
theorem jacobiTheta3_eq_re_jacobiTheta₂ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    (jacobiTheta3 z q : ℂ) =
      jacobiTheta₂ ((z : ℂ) / Real.pi) (-(Complex.I * Real.log q) / Real.pi) := by
  rw [jacobiTheta3_eq_tsum_int hq0 hq1 z, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((z : ℂ) / Real.pi) +
      (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (-(Complex.I * Real.log q) / Real.pi) =
      ((n.natAbs ^ 2 : ℕ) : ℂ) * (Real.log q : ℂ) + 2 * Complex.I * (n : ℂ) * z := by
    have hnsq : (n : ℂ) ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℂ) := by
      have hz : (n : ℤ) ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      rw [← Int.cast_pow, hz, Int.cast_natCast]
    rw [hnsq]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hpi]
    linear_combination -(((n.natAbs ^ 2 : ℕ) : ℂ) * (Real.log q : ℂ)) * hI2
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq0]

/-- Real Jacobi triple product limit for $\vartheta_3(z, q)$: for $0 < q < 1$ and
$z \in \mathbb{R}$,
$\prod_{n = 0}^{N - 1} (1 - q^{2(n + 1)}) (1 + 2 q^{2n + 1} \cos(2z) + q^{4n + 2}) \to
\vartheta_3(z, q)$ as $N \to \infty$. -/
theorem tendsto_jacobiTheta3_prod {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    Tendsto (fun N : ℕ ↦ ∏ n ∈ Finset.range N,
        (1 - q ^ (2 * (n + 1))) *
          (1 + 2 * q ^ (2 * n + 1) * Real.cos (2 * z) + q ^ (4 * n + 2)))
      atTop (𝓝 (jacobiTheta3 z q)) := by
  have htend := (multipliable_real_tripleFactor hq0 hq1 z).hasProd.tendsto_prod_nat
  rw [← jacobiTheta3_eq_tprod (abs_lt.mpr ⟨by linarith, hq1⟩) z] at htend
  exact htend.congr fun N ↦ Finset.prod_congr rfl fun n _ ↦ by ring

/-- Positivity and global minimum of Jacobi's third theta function at $z = \pi / 2$: for
$0 < q < 1$ and all $z \in \mathbb{R}$,
$0 < \vartheta_3(\pi / 2, q) \le \vartheta_3(z, q)$. -/
theorem jacobiTheta3_min_at_pi_div_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    0 < jacobiTheta3 (Real.pi / 2) q ∧ jacobiTheta3 (Real.pi / 2) q ≤ jacobiTheta3 z q := by
  have hlim_pi := tendsto_jacobiTheta3_prod hq0 hq1 (Real.pi / 2)
  have hlim_z := tendsto_jacobiTheta3_prod hq0 hq1 z
  have hcos_pi : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  constructor
  · exact Real.jacobiThetaSeries_pos (abs_lt.mpr ⟨by linarith, hq1⟩) (Real.pi / 2)
  · refine le_of_tendsto_of_tendsto hlim_pi hlim_z (Eventually.of_forall fun N ↦ ?_)
    refine Finset.prod_le_prod₀ (fun n _ ↦ ?_) fun n _ ↦ ?_
    · have h1 : 0 ≤ 1 - q ^ (2 * (n + 1)) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
      have h2 : 1 + 2 * q ^ (2 * n + 1) * Real.cos (2 * (Real.pi / 2)) + q ^ (4 * n + 2) =
          (1 - q ^ (2 * n + 1)) ^ 2 := by
        rw [hcos_pi, show 4 * n + 2 = (2 * n + 1) * 2 by omega, pow_mul]; ring
      rw [h2]; positivity
    · have h1 : 0 ≤ 1 - q ^ (2 * (n + 1)) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
      refine mul_le_mul_of_nonneg_left ?_ h1
      rw [hcos_pi]
      have hle : -1 ≤ Real.cos (2 * z) := Real.neg_one_le_cos (2 * z)
      have hqpow : 0 ≤ 2 * q ^ (2 * n + 1) := by positivity
      nlinarith

/-- Global minimum characterization: for $0 < q < 1$, $\vartheta_3(\pi / 2, q)$
is the least element of the range of $z \mapsto \vartheta_3(z, q)$. -/
theorem jacobiTheta3_isLeast_at_pi_div_two {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsLeast (Set.range fun z : ℝ ↦ jacobiTheta3 z q) (jacobiTheta3 (Real.pi / 2) q) := by
  refine ⟨⟨Real.pi / 2, rfl⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (jacobiTheta3_min_at_pi_div_two hq0 hq1 z).2

/-- Exact infimum formula: for $0 < q < 1$,
$m(q) = \inf_{z \in \mathbb{R}} \vartheta_3(z, q) = \vartheta_3(\pi / 2, q)$. -/
theorem sInf_jacobiTheta3_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    sInf (Set.range fun z : ℝ ↦ jacobiTheta3 z q) = jacobiTheta3 (Real.pi / 2) q :=
  (jacobiTheta3_isLeast_at_pi_div_two hq0 hq1).csInf_eq

/-- Exponential upper bound for the minimum of Jacobi's third theta function:
for $0 < q < 1$,
$\vartheta_3(\pi / 2, q) \le \exp\!\left(-\frac{q^2 + 2q}{1 - q^2}\right)$. -/
theorem jacobiTheta3_min_le_exp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    jacobiTheta3 (Real.pi / 2) q ≤ Real.exp (-(q ^ 2 + 2 * q) / (1 - q ^ 2)) := by
  have hlim_pi := tendsto_jacobiTheta3_prod hq0 hq1 (Real.pi / 2)
  have hcos_pi : Real.cos (2 * (Real.pi / 2)) = -1 := by
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have hgeom : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (q ^ 2) ^ n) atTop
      (𝓝 ((1 - q ^ 2)⁻¹)) :=
    (hasSum_geometric_of_lt_one (sq_nonneg q) hq2_lt).tendsto_sum_nat
  have hlim_rhs : Tendsto
      (fun N : ℕ ↦ Real.exp (-(q ^ 2 + 2 * q) * ∑ n ∈ Finset.range N, (q ^ 2) ^ n))
      atTop (𝓝 (Real.exp (-(q ^ 2 + 2 * q) / (1 - q ^ 2)))) := by
    rw [div_eq_mul_inv]
    exact (Real.continuous_exp.tendsto _).comp (hgeom.const_mul _)
  refine le_of_tendsto_of_tendsto hlim_pi hlim_rhs (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun n _ ↦ ?_) fun n _ ↦ ?_
  · have h1 : 0 ≤ 1 - q ^ (2 * (n + 1)) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
    have h2 : 1 + 2 * q ^ (2 * n + 1) * Real.cos (2 * (Real.pi / 2)) + q ^ (4 * n + 2) =
        (1 - q ^ (2 * n + 1)) ^ 2 := by
      rw [hcos_pi, show 4 * n + 2 = (2 * n + 1) * 2 by omega, pow_mul]; ring
    rw [h2]; positivity
  · have h1_nn : 0 ≤ 1 - q ^ (2 * (n + 1)) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
    have h2_nn : 0 ≤ 1 - q ^ (2 * n + 1) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
    have h2_eq : 1 + 2 * q ^ (2 * n + 1) * Real.cos (2 * (Real.pi / 2)) + q ^ (4 * n + 2) =
        (1 - q ^ (2 * n + 1)) ^ 2 := by
      rw [hcos_pi, show 4 * n + 2 = (2 * n + 1) * 2 by omega, pow_mul]; ring
    have he1 : 1 - q ^ (2 * (n + 1)) ≤ Real.exp (-q ^ (2 * (n + 1))) := by
      linarith [Real.add_one_le_exp (-q ^ (2 * (n + 1)))]
    have he2 : 1 - q ^ (2 * n + 1) ≤ Real.exp (-q ^ (2 * n + 1)) := by
      linarith [Real.add_one_le_exp (-q ^ (2 * n + 1))]
    have he2sq : (1 - q ^ (2 * n + 1)) ^ 2 ≤ Real.exp (-(2 * q ^ (2 * n + 1))) := by
      calc (1 - q ^ (2 * n + 1)) ^ 2
          ≤ Real.exp (-q ^ (2 * n + 1)) ^ 2 :=
            sq_le_sq' (by linarith [Real.exp_pos (-q ^ (2 * n + 1))]) he2
        _ = Real.exp (-(2 * q ^ (2 * n + 1))) := by rw [sq, ← Real.exp_add]; ring_nf
    rw [h2_eq]
    calc (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1)) ^ 2
        ≤ Real.exp (-q ^ (2 * (n + 1))) * Real.exp (-(2 * q ^ (2 * n + 1))) :=
          mul_le_mul he1 he2sq (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(q ^ 2 + 2 * q) * (q ^ 2) ^ n) := by
          rw [← Real.exp_add]
          congr 1
          have ha : q ^ (2 * (n + 1)) = q ^ 2 * (q ^ 2) ^ n := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
          have hb : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
            rw [← pow_mul, ← pow_succ']
          rw [ha, hb]; ring

end JacobiTheta

end Papers.arxiv_2203_14344
