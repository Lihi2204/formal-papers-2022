module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.Duhamel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.PDE.Wave.DAlembert

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Characteristic Weights, Integral Operators, and Norms for 1D Derivative Wave Equations

This module sets up the foundational definitions, characteristic weight equivalences, linear
and Duhamel wave operators, classical and integral solution predicates, weighted supremum norms,
and lifespan weight functions for one-dimensional semilinear wave equations of derivative type
with characteristic weights, formalizing the framework of Shunsuke Kitamura (`arXiv:2211.12295`).

## Main declarations

* `Papers.arxiv_2211_12295.jBracket`, `Papers.arxiv_2211_12295.jBracket_add_jBracket_lower`,
  `Papers.arxiv_2211_12295.jBracket_add_jBracket_upper`,
  `Papers.arxiv_2211_12295.jBracket_sub_jBracket_lower`,
  `Papers.arxiv_2211_12295.jBracket_sub_jBracket_upper`,
  `Papers.arxiv_2211_12295.contDiff_jBracket`, `Papers.arxiv_2211_12295.hasDerivAt_jBracket`
* `Papers.arxiv_2211_12295.charKernel`, `Papers.arxiv_2211_12295.charKernel_upper`,
  `Papers.arxiv_2211_12295.charKernel_lower`, `Papers.arxiv_2211_12295.contDiff_charKernel`,
  `Papers.arxiv_2211_12295.hasDerivAt_charKernel_fst`
* `Papers.arxiv_2211_12295.freeWave`, `Papers.arxiv_2211_12295.freeWaveDt`,
  `Papers.arxiv_2211_12295.freeWaveDx`, `Papers.arxiv_2211_12295.freeWaveDtx`,
  `Papers.arxiv_2211_12295.freeWaveDxx`, `Papers.arxiv_2211_12295.duhamelOp`,
  `Papers.arxiv_2211_12295.duhamelDtOp`, `Papers.arxiv_2211_12295.duhamelDxOp`,
  and their linearity, monotonicity, and finite-speed support propagation properties
* `Papers.arxiv_2211_12295.IsClassicalWaveSol`,
  `Papers.arxiv_2211_12295.IsIntegralDerivSol`,
  `Papers.arxiv_2211_12295.isIntegralDerivSol_iff`
* `Papers.arxiv_2211_12295.charNormWeight`, `Papers.arxiv_2211_12295.paperWeight`,
  `Papers.arxiv_2211_12295.weightedNorm`, `Papers.arxiv_2211_12295.paperNorm`,
  `Papers.arxiv_2211_12295.lifespanWeightE`, `Papers.arxiv_2211_12295.lifespanWeightD`

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Sections 1–4.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Japanese bracket and characteristic bracket equivalences -/

section JapaneseBracket

/-- The Japanese bracket `\langle x \rangle = \sqrt{1 + x^2}` on `ℝ`. -/
def jBracket (x : ℝ) : ℝ :=
  Real.sqrt (1 + x ^ 2)

/-- Unfolds `jBracket x` to `Real.sqrt (1 + x ^ 2)`. -/
theorem jBracket_def (x : ℝ) : jBracket x = Real.sqrt (1 + x ^ 2) :=
  rfl

/-- Evenness of the Japanese bracket: `\langle -x \rangle = \langle x \rangle`. -/
@[simp, grind =]
theorem jBracket_neg (x : ℝ) : jBracket (-x) = jBracket x := by
  simp [jBracket_def]

/-- Value of the Japanese bracket at zero: `\langle 0 \rangle = 1`. -/
@[simp]
theorem jBracket_zero : jBracket 0 = 1 := by
  simp [jBracket_def]

/-- The Japanese bracket is bounded below by `1`. -/
theorem one_le_jBracket (x : ℝ) : 1 ≤ jBracket x := by
  rw [jBracket_def]
  exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])

/-- The Japanese bracket is strictly positive everywhere. -/
theorem jBracket_pos (x : ℝ) : 0 < jBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_jBracket x)

/-- The Japanese bracket is nonnegative everywhere. -/
theorem jBracket_nonneg (x : ℝ) : 0 ≤ jBracket x :=
  (jBracket_pos x).le

/-- The Japanese bracket is nonzero everywhere. -/
theorem jBracket_ne_zero (x : ℝ) : jBracket x ≠ 0 :=
  (jBracket_pos x).ne'

/-- Strict inequality `|x| < \langle x \rangle`. -/
theorem abs_lt_jBracket (x : ℝ) : |x| < jBracket x := by
  rw [jBracket_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (lt_one_add _)

/-- Non-strict inequality `|x| ≤ \langle x \rangle`. -/
theorem abs_le_jBracket (x : ℝ) : |x| ≤ jBracket x :=
  (abs_lt_jBracket x).le

/-- Subadditivity upper bound `\langle x \rangle ≤ 1 + |x|`. -/
theorem jBracket_le_one_add_abs (x : ℝ) : jBracket x ≤ 1 + |x| := by
  rw [jBracket_def, Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg x, sq_abs x]

/-- Squaring identity `\langle x \rangle ^ 2 = 1 + x ^ 2`. -/
theorem jBracket_sq (x : ℝ) : jBracket x ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Lower characteristic bracket equivalence for `t + \langle x \rangle` when `0 ≤ t`:
`2⁻¹ * (1 + t + |x|) ≤ \langle t + \langle x \rangle \rangle`. -/
theorem jBracket_add_jBracket_lower (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    2⁻¹ * (1 + t + |x|) ≤ jBracket (t + jBracket x) := by
  rw [jBracket_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hx : |x| ≤ jBracket x := abs_le_jBracket x
  have h1 : (t + |x|) ^ 2 ≤ (t + jBracket x) ^ 2 := by
    nlinarith [abs_nonneg x]
  nlinarith [sq_nonneg (t + |x| - 1)]

/-- Upper characteristic bracket equivalence for `t + \langle x \rangle` when `0 ≤ t`:
`\langle t + \langle x \rangle \rangle ≤ \sqrt{2} * (1 + t + |x|)`. -/
theorem jBracket_add_jBracket_upper (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    jBracket (t + jBracket x) ≤ Real.sqrt 2 * (1 + t + |x|) := by
  rw [jBracket_def, Real.sqrt_le_left (by positivity)]
  have hx : jBracket x ≤ 1 + |x| := jBracket_le_one_add_abs x
  have hpos : 0 < jBracket x := jBracket_pos x
  have h1 : (t + jBracket x) ^ 2 ≤ (1 + t + |x|) ^ 2 := by
    nlinarith [abs_nonneg x]
  have h2 : (1 : ℝ) ≤ (1 + t + |x|) ^ 2 := by
    nlinarith [abs_nonneg x]
  calc
    1 + (t + jBracket x) ^ 2 ≤ 2 * (1 + t + |x|) ^ 2 := by linarith
    _ = (Real.sqrt 2 * (1 + t + |x|)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Lower characteristic bracket equivalence for `t - \langle x \rangle`:
`3⁻¹ * (1 + |t - (|x|)|) ≤ \langle t - \langle x \rangle \rangle`. -/
theorem jBracket_sub_jBracket_lower (x t : ℝ) :
    3⁻¹ * (1 + |t - (|x|)|) ≤ jBracket (t - jBracket x) := by
  rw [jBracket_def]
  refine Real.le_sqrt_of_sq_le ?_
  have hdiff : |jBracket x - (|x|)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le_jBracket x))]
    linarith [jBracket_le_one_add_abs x]
  have htri : |t - (|x|)| ≤ |t - jBracket x| + 1 := by
    calc
      |t - (|x|)| = |(t - jBracket x) + (jBracket x - (|x|))| := by ring_nf
      _ ≤ |t - jBracket x| + |jBracket x - (|x|)| := abs_add_le _ _
      _ ≤ |t - jBracket x| + 1 := add_le_add_right hdiff _
  have hsq : (1 + |t - (|x|)|) ^ 2 ≤ (2 + |t - jBracket x|) ^ 2 := by
    nlinarith [abs_nonneg (t - (|x|)), abs_nonneg (t - jBracket x)]
  have hquad : (2 + |t - jBracket x|) ^ 2 ≤ 9 * (1 + (t - jBracket x) ^ 2) := by
    rw [← sq_abs (t - jBracket x)]
    nlinarith [sq_nonneg (2 * |t - jBracket x| - 1)]
  linarith

/-- Upper characteristic bracket equivalence for `t - \langle x \rangle`:
`\langle t - \langle x \rangle \rangle ≤ \sqrt{2} * (1 + |t - (|x|)|)`. -/
theorem jBracket_sub_jBracket_upper (x t : ℝ) :
    jBracket (t - jBracket x) ≤ Real.sqrt 2 * (1 + |t - (|x|)|) := by
  rw [jBracket_def, Real.sqrt_le_left (by positivity)]
  have hdiff : |jBracket x - (|x|)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (abs_le_jBracket x))]
    linarith [jBracket_le_one_add_abs x]
  have htri : |t - jBracket x| ≤ 1 + |t - (|x|)| := by
    calc
      |t - jBracket x| = |(t - (|x|)) - (jBracket x - (|x|))| := by ring_nf
      _ ≤ |t - (|x|)| + |jBracket x - (|x|)| := abs_sub _ _
      _ ≤ 1 + |t - (|x|)| := by linarith
  have hsq : (t - jBracket x) ^ 2 ≤ (1 + |t - (|x|)|) ^ 2 := by
    rw [← sq_abs (t - jBracket x)]
    nlinarith [abs_nonneg (t - jBracket x), abs_nonneg (t - (|x|))]
  have h1 : (1 : ℝ) ≤ (1 + |t - (|x|)|) ^ 2 := by
    nlinarith [abs_nonneg (t - (|x|))]
  calc
    1 + (t - jBracket x) ^ 2 ≤ 2 * (1 + |t - (|x|)|) ^ 2 := by linarith
    _ = (Real.sqrt 2 * (1 + |t - (|x|)|)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]

/-- Smoothness of the Japanese bracket on `ℝ` to arbitrary order. -/
theorem contDiff_jBracket {n : WithTop ℕ∞} : ContDiff ℝ n jBracket := by
  have hbase : ContDiff ℝ n fun x : ℝ ↦ 1 + x ^ 2 :=
    contDiff_const.add (contDiff_id.pow 2)
  have heq : jBracket = fun x : ℝ ↦ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
    ext x
    rw [jBracket_def, Real.sqrt_eq_rpow]
  rw [heq]
  exact ContDiff.rpow_const_of_ne hbase (fun x ↦ by positivity)

/-- Derivative of the Japanese bracket at `x`:
`\frac{d}{dx} \langle x \rangle = x / \langle x \rangle`. -/
theorem hasDerivAt_jBracket (x : ℝ) : HasDerivAt jBracket (x / jBracket x) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x |>.pow 2 |>.const_add 1)
  have hpow := HasDerivAt.rpow_const (p := (2 : ℝ)⁻¹) hinner (Or.inl (by positivity))
  refine hpow.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_) |>.congr_deriv ?_
  · rw [jBracket_def, Real.sqrt_eq_rpow]
    norm_num
  · have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [jBracket_def, Real.sqrt_eq_rpow,
      show (2 : ℝ)⁻¹ - 1 = -(2 : ℝ)⁻¹ by norm_num, Real.rpow_neg hpos.le]
    field_simp

/-- Explicit `deriv` formula for the Japanese bracket. -/
theorem deriv_jBracket (x : ℝ) : deriv jBracket x = x / jBracket x :=
  (hasDerivAt_jBracket x).deriv

/-- Strict unit bound `|x / \langle x \rangle| < 1`. -/
theorem abs_div_jBracket_lt_one (x : ℝ) : |x / jBracket x| < 1 := by
  rw [abs_div, abs_of_pos (jBracket_pos x), div_lt_one (jBracket_pos x)]
  exact abs_lt_jBracket x

/-- Unit bound `|x / \langle x \rangle| ≤ 1`. -/
theorem abs_div_jBracket_le_one (x : ℝ) : |x / jBracket x| ≤ 1 :=
  (abs_div_jBracket_lt_one x).le

end JapaneseBracket

/-! ### 2. Characteristic weight kernel -/

section CharacteristicKernel

/-- The characteristic weight kernel
`\langle t + \langle x \rangle \rangle^{-(1+a)} \langle t - \langle x \rangle \rangle^{-(1+b)}`.
-/
def charKernel (a b x t : ℝ) : ℝ :=
  (jBracket (t + jBracket x)) ^ (-(1 + a)) * (jBracket (t - jBracket x)) ^ (-(1 + b))

/-- Unfolds `charKernel a b x t` to the product of characteristic brackets. -/
theorem charKernel_def (a b x t : ℝ) :
    charKernel a b x t =
      (jBracket (t + jBracket x)) ^ (-(1 + a)) * (jBracket (t - jBracket x)) ^ (-(1 + b)) :=
  rfl

/-- Positivity of `charKernel a b x t` for all parameters and space-time points. -/
theorem charKernel_pos (a b x t : ℝ) : 0 < charKernel a b x t :=
  mul_pos (Real.rpow_pos_of_pos (jBracket_pos _) _) (Real.rpow_pos_of_pos (jBracket_pos _) _)

/-- Nonnegativity of `charKernel a b x t`. -/
theorem charKernel_nonneg (a b x t : ℝ) : 0 ≤ charKernel a b x t :=
  (charKernel_pos a b x t).le

/-- Nonvanishing of `charKernel a b x t`. -/
theorem charKernel_ne_zero (a b x t : ℝ) : charKernel a b x t ≠ 0 :=
  (charKernel_pos a b x t).ne'

/-- Spatial reflection invariance of `charKernel`: `charKernel a b (-x) t = charKernel a b x t`. -/
@[simp, grind =]
theorem charKernel_neg_left (a b x t : ℝ) : charKernel a b (-x) t = charKernel a b x t := by
  simp [charKernel_def]

/-- Quotient representation of `charKernel` as the reciprocal of characteristic bracket powers. -/
theorem charKernel_eq_div (a b x t : ℝ) :
    charKernel a b x t =
      1 / ((jBracket (t + jBracket x)) ^ (1 + a) * (jBracket (t - jBracket x)) ^ (1 + b)) := by
  rw [charKernel_def, Real.rpow_neg (jBracket_nonneg _), Real.rpow_neg (jBracket_nonneg _)]
  ring

private lemma rpow_bounds_of_inv_mul_le_of_le_mul {c d u v : ℝ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hdc : d ≤ c) (hv : 0 < v) (hlo : c⁻¹ * v ≤ u) (hhi : u ≤ d * v) (r : ℝ) :
    c ^ (-|r|) * v ^ r ≤ u ^ r ∧ u ^ r ≤ c ^ |r| * v ^ r := by
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos (inv_pos.mpr hc_pos) hv) hlo
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr, Real.rpow_neg hc_pos.le, ← Real.inv_rpow hc_pos.le,
      ← Real.mul_rpow (inv_nonneg.mpr hc_pos.le) hv.le]
    refine ⟨Real.rpow_le_rpow (by positivity) hlo hr, ?_⟩
    calc
      u ^ r ≤ (d * v) ^ r := Real.rpow_le_rpow hu_pos.le hhi hr
      _ = d ^ r * v ^ r := Real.mul_rpow hd_pos.le hv.le
      _ ≤ c ^ r * v ^ r :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd_pos.le hdc hr)
          (Real.rpow_nonneg hv.le r)
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
    rw [abs_of_nonpos hr, neg_neg]
    refine ⟨?_, ?_⟩
    · have hcd_r : c ^ r ≤ d ^ r := by
        rw [← neg_neg r, Real.rpow_neg hc_pos.le, Real.rpow_neg hd_pos.le,
          ← Real.inv_rpow hc_pos.le, ← Real.inv_rpow hd_pos.le]
        exact Real.rpow_le_rpow (inv_nonneg.mpr hc_pos.le)
          (inv_anti₀ hd_pos hdc) hnr
      calc
        c ^ r * v ^ r ≤ d ^ r * v ^ r :=
          mul_le_mul_of_nonneg_right hcd_r (Real.rpow_nonneg hv.le r)
        _ = (d * v) ^ r := (Real.mul_rpow hd_pos.le hv.le).symm
        _ ≤ u ^ r := Real.rpow_le_rpow_of_nonpos hu_pos hhi hr
    · calc
        u ^ r ≤ (c⁻¹ * v) ^ r :=
          Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hc_pos) hv) hlo hr
        _ = (c⁻¹) ^ r * v ^ r := Real.mul_rpow (inv_nonneg.mpr hc_pos.le) hv.le
        _ = c ^ (-r) * v ^ r := by
          rw [Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le]

private lemma charKernel_rpow_factor_bounds (a b x t : ℝ) (ht : 0 ≤ t) :
    ((2 : ℝ) ^ (-|1 + a|) * (1 + t + |x|) ^ (-(1 + a)) ≤
        (jBracket (t + jBracket x)) ^ (-(1 + a)) ∧
      (jBracket (t + jBracket x)) ^ (-(1 + a)) ≤
        (2 : ℝ) ^ |1 + a| * (1 + t + |x|) ^ (-(1 + a))) ∧
    ((3 : ℝ) ^ (-|1 + b|) * (1 + |t - (|x|)|) ^ (-(1 + b)) ≤
        (jBracket (t - jBracket x)) ^ (-(1 + b)) ∧
      (jBracket (t - jBracket x)) ^ (-(1 + b)) ≤
        (3 : ℝ) ^ |1 + b| * (1 + |t - (|x|)|) ^ (-(1 + b))) := by
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hsqrt2_le3 : Real.sqrt 2 ≤ 3 := hsqrt2_le2.trans (by norm_num)
  have h1 := rpow_bounds_of_inv_mul_le_of_le_mul (by norm_num) hsqrt2_ge hsqrt2_le2
    (by positivity) (jBracket_add_jBracket_lower x ht) (jBracket_add_jBracket_upper x ht)
    (-(1 + a))
  have h2 := rpow_bounds_of_inv_mul_le_of_le_mul (by norm_num) hsqrt2_ge hsqrt2_le3
    (by positivity) (jBracket_sub_jBracket_lower x t) (jBracket_sub_jBracket_upper x t)
    (-(1 + b))
  rw [abs_neg] at h1 h2
  exact ⟨h1, h2⟩

/-- Upper equivalence bound for `charKernel a b x t` in terms of
`(1 + t + |x|)^{-(1+a)} (1 + |t - (|x|)|)^{-(1+b)}` when `0 ≤ t`. -/
theorem charKernel_upper (a b x t : ℝ) (ht : 0 ≤ t) :
    charKernel a b x t ≤
      (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| *
        ((1 + t + |x|) ^ (-(1 + a)) * (1 + |t - (|x|)|) ^ (-(1 + b))) := by
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := charKernel_rpow_factor_bounds a b x t ht
  rw [charKernel_def]
  calc
    (jBracket (t + jBracket x)) ^ (-(1 + a)) * (jBracket (t - jBracket x)) ^ (-(1 + b))
      ≤ ((2 : ℝ) ^ |1 + a| * (1 + t + |x|) ^ (-(1 + a))) *
          ((3 : ℝ) ^ |1 + b| * (1 + |t - (|x|)|) ^ (-(1 + b))) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (jBracket_nonneg _) _) (by positivity)
    _ = (2 : ℝ) ^ |1 + a| * (3 : ℝ) ^ |1 + b| *
          ((1 + t + |x|) ^ (-(1 + a)) * (1 + |t - (|x|)|) ^ (-(1 + b))) := by ring

/-- Lower equivalence bound for `charKernel a b x t` in terms of
`(1 + t + |x|)^{-(1+a)} (1 + |t - (|x|)|)^{-(1+b)}` when `0 ≤ t`. -/
theorem charKernel_lower (a b x t : ℝ) (ht : 0 ≤ t) :
    (2 : ℝ) ^ (-|1 + a|) * (3 : ℝ) ^ (-|1 + b|) *
        ((1 + t + |x|) ^ (-(1 + a)) * (1 + |t - (|x|)|) ^ (-(1 + b))) ≤
      charKernel a b x t := by
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := charKernel_rpow_factor_bounds a b x t ht
  rw [charKernel_def]
  calc
    (2 : ℝ) ^ (-|1 + a|) * (3 : ℝ) ^ (-|1 + b|) *
        ((1 + t + |x|) ^ (-(1 + a)) * (1 + |t - (|x|)|) ^ (-(1 + b)))
      = ((2 : ℝ) ^ (-|1 + a|) * (1 + t + |x|) ^ (-(1 + a))) *
          ((3 : ℝ) ^ (-|1 + b|) * (1 + |t - (|x|)|) ^ (-(1 + b))) := by ring
    _ ≤ (jBracket (t + jBracket x)) ^ (-(1 + a)) * (jBracket (t - jBracket x)) ^ (-(1 + b)) :=
        mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (jBracket_nonneg _) _)

/-- Smoothness of `Function.uncurry (charKernel a b)` on `ℝ × ℝ` to arbitrary order. -/
theorem contDiff_charKernel (a b : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry (charKernel a b)) := by
  have hplus : ContDiff ℝ n fun p : ℝ × ℝ ↦ jBracket (p.2 + jBracket p.1) :=
    contDiff_jBracket.comp (contDiff_snd.add (contDiff_jBracket.comp contDiff_fst))
  have hminus : ContDiff ℝ n fun p : ℝ × ℝ ↦ jBracket (p.2 - jBracket p.1) :=
    contDiff_jBracket.comp (contDiff_snd.sub (contDiff_jBracket.comp contDiff_fst))
  exact (ContDiff.rpow_const_of_ne hplus (fun p ↦ jBracket_ne_zero _)).mul
    (ContDiff.rpow_const_of_ne hminus (fun p ↦ jBracket_ne_zero _))

/-- Spatial derivative of `y ↦ charKernel a b y t` at `x`. -/
theorem hasDerivAt_charKernel_fst (a b x t : ℝ) :
    HasDerivAt (fun y ↦ charKernel a b y t)
      (-(1 + a) * (x / jBracket x) * ((t + jBracket x) / jBracket (t + jBracket x)) *
          charKernel (a + 1) b x t +
        (1 + b) * (x / jBracket x) * ((t - jBracket x) / jBracket (t - jBracket x)) *
          charKernel a (b + 1) x t)
      x := by
  have harg1 : HasDerivAt (fun y ↦ t + jBracket y) (x / jBracket x) x := by
    simpa using (hasDerivAt_jBracket x).const_add t
  have harg2 : HasDerivAt (fun y ↦ t - jBracket y) (-(x / jBracket x)) x := by
    simpa using (hasDerivAt_jBracket x).const_sub t
  have hj1 := HasDerivAt.scomp x (hasDerivAt_jBracket (t + jBracket x)) harg1
  have hj2 := HasDerivAt.scomp x (hasDerivAt_jBracket (t - jBracket x)) harg2
  have hp1 := HasDerivAt.rpow_const (p := -(1 + a)) hj1 (Or.inl (jBracket_ne_zero _))
  have hp2 := HasDerivAt.rpow_const (p := -(1 + b)) hj2 (Or.inl (jBracket_ne_zero _))
  refine (hp1.mul hp2).congr_deriv ?_
  have e1 : -(1 + a) - 1 = -(1 + (a + 1)) := by ring
  have e2 : -(1 + b) - 1 = -(1 + (b + 1)) := by ring
  simp only [Function.comp_apply, smul_eq_mul]
  rw [charKernel_def (a + 1) b x t, charKernel_def a (b + 1) x t, e1, e2]
  ring

/-- Explicit `deriv` formula for `y ↦ charKernel a b y t` at `x`. -/
theorem deriv_charKernel_fst (a b x t : ℝ) :
    deriv (fun y ↦ charKernel a b y t) x =
      -(1 + a) * (x / jBracket x) * ((t + jBracket x) / jBracket (t + jBracket x)) *
          charKernel (a + 1) b x t +
        (1 + b) * (x / jBracket x) * ((t - jBracket x) / jBracket (t - jBracket x)) *
          charKernel a (b + 1) x t :=
  (hasDerivAt_charKernel_fst a b x t).deriv

end CharacteristicKernel

/-! ### 3. Free wave operators, Duhamel operators, and support propagation -/

section Operators

/-- Solution `u⁰(x, t)` of the 1D homogeneous wave equation with initial displacement `f` and
initial velocity `g` at `t = 0`. -/
def freeWave (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  TauCeti.PDE.dAlembert f g t x

/-- Time derivative `u⁰_t(x, t)` of the free wave with initial data `(f, g)`. -/
def freeWaveDt (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  2⁻¹ * (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t))

/-- Space derivative `u⁰_x(x, t)` of the free wave with initial data `(f, g)`. -/
def freeWaveDx (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  2⁻¹ * (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t))

/-- Mixed second derivative `u⁰_{tx}(x, t)` of the free wave with initial data `(f, g)`. -/
def freeWaveDtx (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  2⁻¹ * (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) + deriv g (x - t))

/-- Second spatial derivative `u⁰_{xx}(x, t)` of the free wave with initial data `(f, g)`. -/
def freeWaveDxx (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  2⁻¹ * (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t) - deriv g (x - t))

/-- Weighted Duhamel integral operator `L_{a,b}(v)(x, t)` for the 1D wave equation. -/
def duhamelOp (a b : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  TauCeti.PDE.waveDuhamel (fun s y ↦ v y s * charKernel a b y s) t x

/-- Time-differentiated weighted Duhamel operator `L'_{a,b}(v)(x, t)`. -/
def duhamelDtOp (a b : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2⁻¹ * (∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s) +
    2⁻¹ * (∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s)

/-- Space-differentiated weighted Duhamel operator `\overline{L'_{a,b}}(v)(x, t)`. -/
def duhamelDxOp (a b : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2⁻¹ * (∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s) -
    2⁻¹ * (∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s)

theorem freeWave_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave f g x t = TauCeti.PDE.dAlembert f g t x :=
  rfl

theorem freeWaveDt_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDt f g x t = 2⁻¹ * (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)) :=
  rfl

theorem freeWaveDx_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDx f g x t = 2⁻¹ * (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)) :=
  rfl

theorem freeWaveDtx_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDtx f g x t =
      2⁻¹ * (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) +
        deriv g (x + t) + deriv g (x - t)) :=
  rfl

theorem freeWaveDxx_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWaveDxx f g x t =
      2⁻¹ * (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) +
        deriv g (x + t) - deriv g (x - t)) :=
  rfl

theorem duhamelOp_def (a b : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelOp a b v x t =
      TauCeti.PDE.waveDuhamel (fun s y ↦ v y s * charKernel a b y s) t x :=
  rfl

theorem duhamelDtOp_def (a b : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelDtOp a b v x t =
      2⁻¹ * (∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s) +
        2⁻¹ * (∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s) :=
  rfl

theorem duhamelDxOp_def (a b : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelDxOp a b v x t =
      2⁻¹ * (∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s) -
        2⁻¹ * (∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s) :=
  rfl

@[simp]
theorem freeWave_zero_time (f g : ℝ → ℝ) (x : ℝ) : freeWave f g x 0 = f x := by
  simp [freeWave_def]

@[simp]
theorem freeWaveDt_zero_time (f g : ℝ → ℝ) (x : ℝ) : freeWaveDt f g x 0 = g x := by
  simp [freeWaveDt_def]
  ring

@[simp]
theorem freeWaveDx_zero_time (f g : ℝ → ℝ) (x : ℝ) : freeWaveDx f g x 0 = deriv f x := by
  simp [freeWaveDx_def]
  ring

@[simp]
theorem freeWaveDtx_zero_time (f g : ℝ → ℝ) (x : ℝ) : freeWaveDtx f g x 0 = deriv g x := by
  simp [freeWaveDtx_def]
  ring

@[simp]
theorem freeWaveDxx_zero_time (f g : ℝ → ℝ) (x : ℝ) :
    freeWaveDxx f g x 0 = deriv (deriv f) x := by
  simp [freeWaveDxx_def]
  ring

@[simp]
theorem duhamelOp_zero_time (a b : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelOp a b v x 0 = 0 := by
  simp [duhamelOp_def]

@[simp]
theorem duhamelDtOp_zero_time (a b : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelDtOp a b v x 0 = 0 := by
  simp [duhamelDtOp_def]

@[simp]
theorem duhamelDxOp_zero_time (a b : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelDxOp a b v x 0 = 0 := by
  simp [duhamelDxOp_def]

private lemma mapsTo_char_ray_uIcc (x t : ℝ) :
    MapsTo (fun s ↦ (x + t - s, s)) (Set.uIcc 0 t)
        (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) ∧
      MapsTo (fun s ↦ (x - t + s, s)) (Set.uIcc 0 t)
        (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) := by
  constructor <;> intro s hs <;> refine ⟨?_, hs⟩ <;> rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hs
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [Set.uIcc_of_ge ht] at hs
    rw [Set.uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [Set.uIcc_of_le ht] at hs
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rw [Set.uIcc_of_ge ht] at hs
    rw [Set.uIcc_of_ge (by linarith)]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma intervalIntegrable_char_rays {a b x t : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t)) :
    IntervalIntegrable (fun s ↦ v (x + t - s) s * charKernel a b (x + t - s) s) volume 0 t ∧
      IntervalIntegrable (fun s ↦ v (x - t + s) s * charKernel a b (x - t + s) s) volume 0 t := by
  have hk : Continuous (Function.uncurry (charKernel a b)) :=
    (contDiff_charKernel a b (n := 0)).continuous
  have hprod : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2 * charKernel a b q.1 q.2)
      (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) :=
    hv.mul hk.continuousOn
  have hmaps := mapsTo_char_ray_uIcc x t
  refine ⟨?_, ?_⟩
  · exact (hprod.comp ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
      hmaps.1).intervalIntegrable
  · exact (hprod.comp ((continuous_const.add continuous_id).prodMk continuous_id).continuousOn
      hmaps.2).intervalIntegrable

/-- Additivity of `duhamelDtOp` on jointly continuous sources over the characteristic rectangle. -/
theorem duhamelDtOp_add {a b x t : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ}
    (hv₁ : ContinuousOn (Function.uncurry v₁) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t)) :
    duhamelDtOp a b (v₁ + v₂) x t = duhamelDtOp a b v₁ x t + duhamelDtOp a b v₂ x t := by
  obtain ⟨h1p, h1m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₁
  obtain ⟨h2p, h2m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₂
  simp only [duhamelDtOp_def, Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add h1p h2p, intervalIntegral.integral_add h1m h2m]
  ring

/-- Scalar homogeneity of `duhamelDtOp`. -/
theorem duhamelDtOp_smul (a b c : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelDtOp a b (c • v) x t = c * duhamelDtOp a b v x t := by
  simp only [duhamelDtOp_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

/-- Subtractivity of `duhamelDtOp` on jointly continuous sources over the characteristic
rectangle. -/
theorem duhamelDtOp_sub {a b x t : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ}
    (hv₁ : ContinuousOn (Function.uncurry v₁) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t)) :
    duhamelDtOp a b (v₁ - v₂) x t = duhamelDtOp a b v₁ x t - duhamelDtOp a b v₂ x t := by
  obtain ⟨h1p, h1m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₁
  obtain ⟨h2p, h2m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₂
  simp only [duhamelDtOp_def, Pi.sub_apply, sub_mul]
  rw [intervalIntegral.integral_sub h1p h2p, intervalIntegral.integral_sub h1m h2m]
  ring

/-- Additivity of `duhamelDxOp` on jointly continuous sources over the characteristic rectangle. -/
theorem duhamelDxOp_add {a b x t : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ}
    (hv₁ : ContinuousOn (Function.uncurry v₁) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t)) :
    duhamelDxOp a b (v₁ + v₂) x t = duhamelDxOp a b v₁ x t + duhamelDxOp a b v₂ x t := by
  obtain ⟨h1p, h1m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₁
  obtain ⟨h2p, h2m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₂
  simp only [duhamelDxOp_def, Pi.add_apply, add_mul]
  rw [intervalIntegral.integral_add h1p h2p, intervalIntegral.integral_add h1m h2m]
  ring

/-- Scalar homogeneity of `duhamelDxOp`. -/
theorem duhamelDxOp_smul (a b c : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelDxOp a b (c • v) x t = c * duhamelDxOp a b v x t := by
  simp only [duhamelDxOp_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]
  ring

/-- Nonnegativity of `duhamelDtOp` for `0 ≤ t` and nonnegative sources on the cone. -/
theorem duhamelDtOp_nonneg {a b x t : ℝ} {v : ℝ → ℝ → ℝ} (ht : 0 ≤ t)
    (hv : ∀ y ∈ Set.Icc (x - t) (x + t), ∀ s ∈ Set.Icc 0 t, 0 ≤ v y s) :
    0 ≤ duhamelDtOp a b v x t := by
  rw [duhamelDtOp_def]
  refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
  · refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    exact mul_nonneg (hv _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ s hs)
      (charKernel_nonneg _ _ _ _)
  · refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    exact mul_nonneg (hv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ s hs)
      (charKernel_nonneg _ _ _ _)

/-- Pointwise monotonicity of `duhamelDtOp` on the characteristic cone for `0 ≤ t`. -/
theorem duhamelDtOp_mono {a b x t : ℝ} {v₁ v₂ : ℝ → ℝ → ℝ} (ht : 0 ≤ t)
    (hv₁ : ContinuousOn (Function.uncurry v₁) (Set.Icc (x - t) (x + t) ×ˢ Set.Icc 0 t))
    (hv₂ : ContinuousOn (Function.uncurry v₂) (Set.Icc (x - t) (x + t) ×ˢ Set.Icc 0 t))
    (hle : ∀ y ∈ Set.Icc (x - t) (x + t), ∀ s ∈ Set.Icc 0 t, v₁ y s ≤ v₂ y s) :
    duhamelDtOp a b v₁ x t ≤ duhamelDtOp a b v₂ x t := by
  have hv₁' : ContinuousOn (Function.uncurry v₁) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) := by
    rwa [Set.uIcc_of_le ht, Set.uIcc_of_le (by linarith)]
  have hv₂' : ContinuousOn (Function.uncurry v₂) (Set.uIcc (x - t) (x + t) ×ˢ Set.uIcc 0 t) := by
    rwa [Set.uIcc_of_le ht, Set.uIcc_of_le (by linarith)]
  obtain ⟨h1p, h1m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₁'
  obtain ⟨h2p, h2m⟩ := intervalIntegrable_char_rays (a := a) (b := b) hv₂'
  rw [duhamelDtOp_def, duhamelDtOp_def]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · refine intervalIntegral.integral_mono_on ht h1p h2p fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (hle _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ s hs) (charKernel_nonneg _ _ _ _)
  · refine intervalIntegral.integral_mono_on ht h1m h2m fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (hle _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ s hs) (charKernel_nonneg _ _ _ _)

/-- Triangle inequality bound `|duhamelDtOp a b v x t| ≤ duhamelDtOp a b (fun y s ↦ |v y s|) x t`
for `0 ≤ t`. -/
theorem abs_duhamelDtOp_le {a b x t : ℝ} (ht : 0 ≤ t) (v : ℝ → ℝ → ℝ) :
    |duhamelDtOp a b v x t| ≤ duhamelDtOp a b (fun y s ↦ |v y s|) x t := by
  rw [duhamelDtOp_def, duhamelDtOp_def]
  have hp : |∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s| ≤
      ∫ s in (0 : ℝ)..t, |v (x + t - s) s| * charKernel a b (x + t - s) s := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans_eq ?_
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [abs_mul, abs_of_pos (charKernel_pos _ _ _ _)]
  have hm : |∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s| ≤
      ∫ s in (0 : ℝ)..t, |v (x - t + s) s| * charKernel a b (x - t + s) s := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans_eq ?_
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [abs_mul, abs_of_pos (charKernel_pos _ _ _ _)]
  calc
    |2⁻¹ * (∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s) +
        2⁻¹ * (∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s)|
      ≤ |2⁻¹ * (∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s)| +
          |2⁻¹ * (∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s)| :=
        abs_add_le _ _
    _ = 2⁻¹ * |∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s| +
          2⁻¹ * |∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2⁻¹ * (∫ s in (0 : ℝ)..t, |v (x + t - s) s| * charKernel a b (x + t - s) s) +
          2⁻¹ * (∫ s in (0 : ℝ)..t, |v (x - t + s) s| * charKernel a b (x - t + s) s) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
          (mul_le_mul_of_nonneg_left hm (by norm_num))

private lemma eq_zero_and_deriv_eq_zero_of_notMem_tsupport {h : ℝ → ℝ} {z : ℝ}
    (hz : z ∉ tsupport h) : h z = 0 ∧ deriv h z = 0 := by
  have hmem : z ∉ Function.support h := fun hsupp ↦ hz (subset_tsupport h hsupp)
  have hval : h z = 0 := Function.notMem_support.mp hmem
  have hev : h =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport (f := h)).isOpen_compl.mem_nhds hz] with y hy
    exact Function.notMem_support.mp fun hsupp ↦ hy (subset_tsupport h hsupp)
  exact ⟨hval, by rw [hev.deriv_eq]; simp⟩

private lemma tsupport_deriv_subset_self (h : ℝ → ℝ) : tsupport (deriv h) ⊆ tsupport h := by
  refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport (f := h))
  by_contra hnot
  exact (Function.mem_support.mp hy) (eq_zero_and_deriv_eq_zero_of_notMem_tsupport hnot).2

private lemma notMem_tsupport_of_Icc_of_abs_gt {R z : ℝ} {h : ℝ → ℝ}
    (hh : tsupport h ⊆ Set.Icc (-R) R) (hz : R < |z|) : z ∉ tsupport h := by
  intro hmem
  have hIcc := hh hmem
  rw [Set.mem_Icc, ← abs_le] at hIcc
  linarith

private lemma abs_gt_of_notMem_strip {R x t : ℝ} (ht : 0 ≤ t)
    (hx : ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R)) :
    R < |x + t| ∧ R < |x - t| := by
  have hlt : |x| < t - R ∨ t + R < |x| := by
    by_contra hneg
    push Not at hneg
    exact hx ⟨max_le (abs_nonneg x) hneg.1, hneg.2⟩
  rcases hlt with h1 | h2
  · have hx1 : x ≤ |x| := le_abs_self x
    have hx2 : -x ≤ |x| := neg_le_abs x
    have hxp : R < x + t := by linarith
    have hxm : R < -(x - t) := by linarith
    exact ⟨lt_of_lt_of_le hxp (le_abs_self _), lt_of_lt_of_le hxm (neg_le_abs _)⟩
  · have hp : t + R < |x + t| + t := by
      calc
        t + R < |x| := h2
        _ = |(x + t) - t| := by ring_nf
        _ ≤ |x + t| + |t| := abs_sub _ _
        _ = |x + t| + t := by rw [abs_of_nonneg ht]
    have hm : t + R < |x - t| + t := by
      calc
        t + R < |x| := h2
        _ = |(x - t) + t| := by ring_nf
        _ ≤ |x - t| + |t| := abs_add_le _ _
        _ = |x - t| + t := by rw [abs_of_nonneg ht]
    exact ⟨by linarith, by linarith⟩

/-- **Huygens' principle for `freeWaveDt`**: if the initial data have support in `[-R, R]`, then
`freeWaveDt f g x t = 0` outside the strip `max 0 (t - R) ≤ |x| ≤ t + R` for `0 ≤ t`. -/
theorem freeWaveDt_eq_zero_of_notMem_strip {R : ℝ} {f g : ℝ → ℝ}
    (hf : tsupport f ⊆ Set.Icc (-R) R) (hg : tsupport g ⊆ Set.Icc (-R) R)
    {x t : ℝ} (ht : 0 ≤ t) (hx : ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R)) :
    freeWaveDt f g x t = 0 := by
  obtain ⟨hp, hm⟩ := abs_gt_of_notMem_strip ht hx
  rw [freeWaveDt_def,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hf hp)).2,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hf hm)).2,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hg hp)).1,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hg hm)).1]
  ring

/-- **Huygens' principle for `freeWaveDtx`**: if the initial data have support in `[-R, R]`, then
`freeWaveDtx f g x t = 0` outside the strip `max 0 (t - R) ≤ |x| ≤ t + R` for `0 ≤ t`. -/
theorem freeWaveDtx_eq_zero_of_notMem_strip {R : ℝ} {f g : ℝ → ℝ}
    (hf : tsupport f ⊆ Set.Icc (-R) R) (hg : tsupport g ⊆ Set.Icc (-R) R)
    {x t : ℝ} (ht : 0 ≤ t) (hx : ¬ (max 0 (t - R) ≤ |x| ∧ |x| ≤ t + R)) :
    freeWaveDtx f g x t = 0 := by
  obtain ⟨hp, hm⟩ := abs_gt_of_notMem_strip ht hx
  have hf' : tsupport (deriv f) ⊆ Set.Icc (-R) R :=
    (tsupport_deriv_subset_self f).trans hf
  rw [freeWaveDtx_def,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hf' hp)).2,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hf' hm)).2,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hg hp)).2,
    (eq_zero_and_deriv_eq_zero_of_notMem_tsupport
      (notMem_tsupport_of_Icc_of_abs_gt hg hm)).2]
  ring

private lemma ray_abs_gt_of_cone {R x t s : ℝ} (hx : t + R < |x|) (hs : s ∈ Set.Icc 0 t) :
    s + R < |x + t - s| ∧ s + R < |x - t + s| := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hp : t + R < |x + t - s| + (t - s) := by
    calc
      t + R < |x| := hx
      _ = |(x + t - s) - (t - s)| := by ring_nf
      _ ≤ |x + t - s| + |t - s| := abs_sub _ _
      _ = |x + t - s| + (t - s) := by rw [abs_of_nonneg hts]
  have hm : t + R < |x - t + s| + (t - s) := by
    calc
      t + R < |x| := hx
      _ = |(x - t + s) + (t - s)| := by ring_nf
      _ ≤ |x - t + s| + |t - s| := abs_add_le _ _
      _ = |x - t + s| + (t - s) := by rw [abs_of_nonneg hts]
  exact ⟨by linarith, by linarith⟩

private lemma char_ray_integrals_eq_zero (a b : ℝ) {R : ℝ} {v : ℝ → ℝ → ℝ}
    {x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 t, s + R < |y| → v y s = 0) :
    (∫ s in (0 : ℝ)..t, v (x + t - s) s * charKernel a b (x + t - s) s = 0) ∧
      (∫ s in (0 : ℝ)..t, v (x - t + s) s * charKernel a b (x - t + s) s = 0) := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht] at hs
    rw [hv _ s hs (ray_abs_gt_of_cone hx hs).1, zero_mul]
  · rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht] at hs
    rw [hv _ s hs (ray_abs_gt_of_cone hx hs).2, zero_mul]

/-- **Finite speed of propagation for `duhamelDtOp`**: if `v y s = 0` for `|y| > s + R`, then
`duhamelDtOp a b v x t = 0` whenever `|x| > t + R` and `0 ≤ t`. -/
theorem duhamelDtOp_eq_zero_of_cone_support {a b R : ℝ} {v : ℝ → ℝ → ℝ}
    {x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 t, s + R < |y| → v y s = 0) :
    duhamelDtOp a b v x t = 0 := by
  obtain ⟨hp, hm⟩ := char_ray_integrals_eq_zero a b ht hx hv
  rw [duhamelDtOp_def, hp, hm]
  ring

/-- **Finite speed of propagation for `duhamelDxOp`**: if `v y s = 0` for `|y| > s + R`, then
`duhamelDxOp a b v x t = 0` whenever `|x| > t + R` and `0 ≤ t`. -/
theorem duhamelDxOp_eq_zero_of_cone_support {a b R : ℝ} {v : ℝ → ℝ → ℝ}
    {x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 t, s + R < |y| → v y s = 0) :
    duhamelDxOp a b v x t = 0 := by
  obtain ⟨hp, hm⟩ := char_ray_integrals_eq_zero a b ht hx hv
  rw [duhamelDxOp_def, hp, hm]
  ring

/-- **Finite speed of propagation for `duhamelOp`**: if `v y s = 0` for `|y| > s + R`, then
`duhamelOp a b v x t = 0` whenever `|x| > t + R` and `0 ≤ t`. -/
theorem duhamelOp_eq_zero_of_cone_support {a b R : ℝ} {v : ℝ → ℝ → ℝ}
    {x t : ℝ} (ht : 0 ≤ t) (hx : t + R < |x|)
    (hv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 t, s + R < |y| → v y s = 0) :
    duhamelOp a b v x t = 0 := by
  rw [duhamelOp_def, TauCeti.PDE.waveDuhamel_def, smul_eq_mul]
  have hout :
      ∫ s in (0 : ℝ)..t, ∫ y in x - t + s..x + t - s, v y s * charKernel a b y s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht] at hs
    have hle : x - t + s ≤ x + t - s := by linarith [hs.2]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hle] at hy
    have hyx : |x - y| ≤ t - s := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hy_gt : s + R < |y| := by
      have htri : |x| ≤ |y| + |x - y| := by
        calc
          |x| = |y + (x - y)| := by ring_nf
          _ ≤ |y| + |x - y| := abs_add_le _ _
      linarith
    rw [hv y s hs hy_gt, zero_mul]
  rw [hout, mul_zero]

end Operators

/-! ### 4. Classical and integral solution predicates -/

section Solutions

/-- Predicate asserting that `u : ℝ → ℝ → ℝ` is a `C²` classical solution on `ℝ × [0, T]` of the
characteristic-weighted semilinear wave initial value problem
`u_{tt} - u_{xx} = |u_t|^p charKernel a b x t` with initial data `(eps * f, eps * g)`. -/
def IsClassicalWaveSol (p a b eps T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t - deriv (deriv (fun y ↦ u y t)) x =
        |deriv (fun s ↦ u x s) t| ^ p * charKernel a b x t) ∧
    (∀ x : ℝ, u x 0 = eps * f x ∧
      derivWithin (fun s ↦ u x s) (Set.Icc 0 T) 0 = eps * g x)

/-- Predicate asserting that `U : ℝ → ℝ → ℝ` is a continuous, cone-supported solution on
`ℝ × [0, T]` of the associated derivative integral equation
`U = eps * freeWaveDt f g + duhamelDtOp a b (|U|^p)`. -/
def IsIntegralDerivSol (p a b eps R T : ℝ) (f g : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) ∧
    tsupport (fun q : ℝ × ℝ ↦ if q.2 ∈ Set.Icc 0 T then U q.1 q.2 else 0) ⊆
      {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 T ∧ |q.1| ≤ q.2 + R} ∧
    (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      U x t = eps * freeWaveDt f g x t + duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t)

/-- Equivalence between `IsIntegralDerivSol` and the pointwise cone-vanishing formulation
replacing the topological support inclusion by `∀ x, ∀ t ∈ [0, T], t + R < |x| → U x t = 0`. -/
theorem isIntegralDerivSol_iff (p a b eps R T : ℝ) (f g : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    IsIntegralDerivSol p a b eps R T f g U ↔
      ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
          U x t = eps * freeWaveDt f g x t + duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t) := by
  let W : ℝ × ℝ → ℝ := fun q ↦ if q.2 ∈ Set.Icc 0 T then U q.1 q.2 else 0
  let K : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 T ∧ |q.1| ≤ q.2 + R}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (Prod.snd ⁻¹' Set.Icc (0 : ℝ) T) :=
      IsClosed.preimage (continuous_snd : Continuous fun q : ℝ × ℝ ↦ q.2) isClosed_Icc
    have h2 : IsClosed {q : ℝ × ℝ | |q.1| - q.2 ≤ R} :=
      isClosed_le (continuous_fst.abs.sub continuous_snd) continuous_const
    convert h1.inter h2 using 1
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, sub_le_iff_le_add,
      add_comm R q.2, K]
  have hsupp_iff : tsupport W ⊆ K ↔ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0 := by
    constructor
    · intro hsub x t ht hx
      have hnotK : (x, t) ∉ K := fun hq ↦ by linarith [hq.2]
      have hnotS : (x, t) ∉ Function.support W := fun hs ↦ hnotK (hsub (subset_tsupport W hs))
      have hW : W (x, t) = 0 := Function.notMem_support.mp hnotS
      simp only [W, ht, ↓reduceIte] at hW
      exact hW
    · intro hvan
      refine closure_minimal (fun q hq ↦ ?_) hK_closed
      have hne : W q ≠ 0 := Function.mem_support.mp hq
      by_cases hqt : q.2 ∈ Set.Icc 0 T
      · refine ⟨hqt, ?_⟩
        by_contra hlt
        push Not at hlt
        have hUq : U q.1 q.2 = 0 := hvan q.1 q.2 hqt hlt
        simp only [W, hqt, ↓reduceIte, hUq] at hne
        exact hne rfl
      · simp only [W, hqt, ↓reduceIte] at hne
        exact absurd rfl hne
  simp only [IsIntegralDerivSol, W, K] at *
  rw [hsupp_iff]

end Solutions

/-! ### 5. Characteristic weights, weighted norms, and lifespan weight functions -/

section WeightsAndNorms

/-- Characteristic norm weight `w(x, t)` with regularized logarithmic term
`Real.log (t + |x| + 2 * R)` when `a = 0` and `t - |x| ≤ R` so that `w > 0` for all `R ≥ 1`
and `t ≥ 0`. -/
def charNormWeight (R a x t : ℝ) : ℝ :=
  if R < t - |x| then
    if a < -1 then (1 + t + |x|) ^ (1 + a)
    else (1 + t - |x|) ^ (1 + a)
  else
    if 0 < a then 1
    else if a = 0 then (Real.log (t + |x| + 2 * R))⁻¹
    else (t + |x| + R) ^ a

/-- Literal characteristic norm weight from the paper using `Real.log (t + |x| + R)` when
`a = 0` and `t - |x| ≤ R`. -/
def paperWeight (R a x t : ℝ) : ℝ :=
  if R < t - |x| then
    if a < -1 then (1 + t + |x|) ^ (1 + a)
    else (1 + t - |x|) ^ (1 + a)
  else
    if 0 < a then 1
    else if a = 0 then (Real.log (t + |x| + R))⁻¹
    else (t + |x| + R) ^ a

/-- Spatial reflection invariance of `charNormWeight`. -/
@[simp, grind =]
theorem charNormWeight_neg_left (R a x t : ℝ) :
    charNormWeight R a (-x) t = charNormWeight R a x t := by
  simp [charNormWeight, abs_neg]

/-- Definitional expansion of `charNormWeight`. -/
theorem charNormWeight_def (R a x t : ℝ) :
    charNormWeight R a x t =
      if R < t - |x| then
        if a < -1 then (1 + t + |x|) ^ (1 + a)
        else (1 + t - |x|) ^ (1 + a)
      else
        if 0 < a then 1
        else if a = 0 then (Real.log (t + |x| + 2 * R))⁻¹
        else (t + |x| + R) ^ a :=
  rfl

/-- Spatial reflection invariance of `paperWeight`. -/
@[simp, grind =]
theorem paperWeight_neg_left (R a x t : ℝ) :
    paperWeight R a (-x) t = paperWeight R a x t := by
  simp [paperWeight, abs_neg]

/-- Definitional expansion of `paperWeight`. -/
theorem paperWeight_def (R a x t : ℝ) :
    paperWeight R a x t =
      if R < t - |x| then
        if a < -1 then (1 + t + |x|) ^ (1 + a)
        else (1 + t - |x|) ^ (1 + a)
      else
        if 0 < a then 1
        else if a = 0 then (Real.log (t + |x| + R))⁻¹
        else (t + |x| + R) ^ a :=
  rfl

/-- `paperWeight` coincides with `charNormWeight` whenever `a ≠ 0`. -/
theorem paperWeight_eq_charNormWeight_of_ne_zero {a : ℝ} (ha : a ≠ 0) (R x t : ℝ) :
    paperWeight R a x t = charNormWeight R a x t := by
  simp only [paperWeight, charNormWeight, ha, ↓reduceIte]

/-- Strict positivity of `charNormWeight R a x t` for `1 ≤ R`, `0 ≤ t`, and arbitrary `x : ℝ`. -/
theorem charNormWeight_pos {R : ℝ} (hR : 1 ≤ R) (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < charNormWeight R a x t := by
  unfold charNormWeight
  split_ifs with hcone ha1 ha0 ha_eq
  · exact Real.rpow_pos_of_pos (by linarith [abs_nonneg x]) _
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact zero_lt_one
  · exact inv_pos.mpr (Real.log_pos (by linarith [abs_nonneg x]))
  · exact Real.rpow_pos_of_pos (by linarith [abs_nonneg x]) _

/-- Strict positivity of `paperWeight R a x t` for `1 < R`, `0 ≤ t`, and arbitrary `x : ℝ`. -/
theorem paperWeight_pos_of_one_lt {R : ℝ} (hR : 1 < R) (a x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < paperWeight R a x t := by
  unfold paperWeight
  split_ifs with hcone ha1 ha0 ha_eq
  · exact Real.rpow_pos_of_pos (by linarith [abs_nonneg x]) _
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact zero_lt_one
  · exact inv_pos.mpr (Real.log_pos (by linarith [abs_nonneg x]))
  · exact Real.rpow_pos_of_pos (by linarith [abs_nonneg x]) _

/-- Positive lower and upper bounds for `charNormWeight` on the characteristic cone
`{q : ℝ × ℝ | q.2 ∈ Set.Icc 0 T ∧ |q.1| ≤ q.2 + R}` when `1 ≤ R` and `0 ≤ T`. -/
theorem charNormWeight_bounds_on_cone {R a T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ q ∈ {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 T ∧ |q.1| ≤ q.2 + R},
        c ≤ charNormWeight R a q.1 q.2 ∧ charNormWeight R a q.1 q.2 ≤ C := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rcases lt_or_ge a (-1) with ha_lt | ha_ge
    · refine ⟨min ((1 + 2 * T + R) ^ (1 + a)) ((2 * T + 2 * R) ^ a), 1,
        lt_min (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _),
        zero_lt_one, ?_⟩
      rintro ⟨x, t⟩ ⟨⟨ht0, htT⟩, hx⟩
      have h1a : 1 + a < 0 := by linarith
      have hnot0 : ¬ (0 < a) := by linarith
      have hne0 : a ≠ 0 := by linarith
      unfold charNormWeight
      simp only [ha_lt, hnot0, hne0, ↓reduceIte]
      split_ifs with hcone
      · have hle : 1 + t + |x| ≤ 1 + 2 * T + R := by linarith
        have hpos : 0 < 1 + t + |x| := by linarith [abs_nonneg x]
        refine ⟨(min_le_left _ _).trans
          (Real.rpow_le_rpow_of_nonpos hpos hle h1a.le), ?_⟩
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) h1a.le
      · have hle : t + |x| + R ≤ 2 * T + 2 * R := by linarith
        have hpos : 0 < t + |x| + R := by linarith [abs_nonneg x]
        refine ⟨(min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos hpos hle ha_neg.le), ?_⟩
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) ha_neg.le
    · refine ⟨(2 * T + 2 * R) ^ a, (1 + T) ^ (1 + a),
        Real.rpow_pos_of_pos (by linarith) _, Real.rpow_pos_of_pos (by linarith) _, ?_⟩
      rintro ⟨x, t⟩ ⟨⟨ht0, htT⟩, hx⟩
      have h1a : 0 ≤ 1 + a := by linarith
      have hnot : ¬ (a < -1) := not_lt.mpr ha_ge
      have hnot0 : ¬ (0 < a) := not_lt.mpr ha_neg.le
      have hne0 : a ≠ 0 := ha_neg.ne
      unfold charNormWeight
      simp only [hnot, hnot0, hne0, ↓reduceIte]
      split_ifs with hcone
      · have hge1 : 1 ≤ 1 + t - |x| := by linarith
        have hle : 1 + t - |x| ≤ 1 + T := by linarith [abs_nonneg x]
        have h1_le : (1 : ℝ) ≤ (1 + t - |x|) ^ (1 + a) :=
          Real.one_le_rpow hge1 h1a
        have hc_le : (2 * T + 2 * R) ^ a ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) ha_neg.le
        exact ⟨hc_le.trans h1_le, Real.rpow_le_rpow (by linarith) hle h1a⟩
      · have hpos : 0 < t + |x| + R := by linarith [abs_nonneg x]
        have hge1 : 1 ≤ t + |x| + R := by linarith [abs_nonneg x]
        have hle : t + |x| + R ≤ 2 * T + 2 * R := by linarith
        have hw_le1 : (t + |x| + R) ^ a ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hge1 ha_neg.le
        have h1_leC : (1 : ℝ) ≤ (1 + T) ^ (1 + a) :=
          Real.one_le_rpow (by linarith) h1a
        exact ⟨Real.rpow_le_rpow_of_nonpos hpos hle ha_neg.le, hw_le1.trans h1_leC⟩
  · refine ⟨min 1 (Real.log (2 * T + 3 * R))⁻¹, max (1 + T) (Real.log 2)⁻¹,
      lt_min zero_lt_one (inv_pos.mpr (Real.log_pos (by linarith))),
      lt_max_iff.mpr (Or.inl (by linarith)), ?_⟩
    rintro ⟨x, t⟩ ⟨⟨ht0, htT⟩, hx⟩
    unfold charNormWeight
    simp only [show ¬ ((0 : ℝ) < -1) by norm_num, lt_irrefl, ↓reduceIte, add_zero,
      Real.rpow_one]
    split_ifs with hcone
    · refine ⟨(min_le_left _ _).trans (by linarith), ?_⟩
      exact (by linarith [abs_nonneg x] : 1 + t - |x| ≤ 1 + T).trans (le_max_left _ _)
    · have hlog_lo : Real.log 2 ≤ Real.log (t + |x| + 2 * R) :=
        Real.log_le_log (by norm_num) (by linarith [abs_nonneg x])
      have hlog_hi : Real.log (t + |x| + 2 * R) ≤ Real.log (2 * T + 3 * R) :=
        Real.log_le_log (by linarith [abs_nonneg x]) (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog_pos : 0 < Real.log (t + |x| + 2 * R) := lt_of_lt_of_le hlog2_pos hlog_lo
      refine ⟨(min_le_right _ _).trans (inv_anti₀ hlog_pos hlog_hi), ?_⟩
      exact (inv_anti₀ hlog2_pos hlog_lo).trans (le_max_right _ _)
  · refine ⟨1, (1 + T) ^ (1 + a), zero_lt_one, Real.rpow_pos_of_pos (by linarith) _, ?_⟩
    rintro ⟨x, t⟩ ⟨⟨ht0, htT⟩, hx⟩
    have h1a : 0 ≤ 1 + a := by linarith
    have hnot : ¬ (a < -1) := by linarith
    unfold charNormWeight
    simp only [hnot, ha_pos, ↓reduceIte]
    split_ifs with hcone
    · have hge1 : 1 ≤ 1 + t - |x| := by linarith
      have hle : 1 + t - |x| ≤ 1 + T := by linarith [abs_nonneg x]
      exact ⟨Real.one_le_rpow hge1 h1a, Real.rpow_le_rpow (by linarith) hle h1a⟩
    · exact ⟨le_rfl, Real.one_le_rpow (by linarith) h1a⟩

/-- Weighted supremum norm `\|U\| = \sup_{(x, t) \in \mathbb{R} \times [0, T]} |w(x, t) U(x, t)|`
using `charNormWeight`. -/
def weightedNorm (R a T : ℝ) (U : ℝ → ℝ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U x t| }

/-- Weighted supremum norm using the literal `paperWeight`. -/
def paperNorm (R a T : ℝ) (U : ℝ → ℝ → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |paperWeight R a x t * U x t| }

theorem weightedNorm_def (R a T : ℝ) (U : ℝ → ℝ → ℝ) :
    weightedNorm R a T U =
      sSup { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U x t| } :=
  rfl

/-- Definitional expansion of `paperNorm`. -/
theorem paperNorm_def (R a T : ℝ) (U : ℝ → ℝ → ℝ) :
    paperNorm R a T U =
      sSup { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |paperWeight R a x t * U x t| } :=
  rfl

/-- Nonnegativity of `weightedNorm`. -/
theorem weightedNorm_nonneg (R a T : ℝ) (U : ℝ → ℝ → ℝ) : 0 ≤ weightedNorm R a T U := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨x, t, _, rfl⟩
  exact abs_nonneg _

/-- Boundedness of the weighted pointwise norm set for a continuous function supported in the
forward cone `|x| ≤ t + R` on `ℝ × [0, T]` when `1 ≤ R` and `0 ≤ T`. -/
theorem bddAbove_weightedNorm_set {R a T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T)
    {U : ℝ → ℝ → ℝ} (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) :
    BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U x t| } := by
  obtain ⟨_, C, _, hC, hbounds⟩ := charNormWeight_bounds_on_cone (a := a) hR hT
  let K : Set (ℝ × ℝ) := Set.Icc (-(T + R)) (T + R) ×ˢ Set.Icc 0 T
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Icc 0 T := Set.prod_mono (Set.subset_univ _) Subset.rfl
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hU_cont.mono hK_sub)
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  refine ⟨C * M', ?_⟩
  rintro r ⟨x, t, ht, rfl⟩
  by_cases hcone : t + R < |x|
  · rw [hU_supp x t ht hcone, mul_zero, abs_zero]
    exact mul_nonneg hC.le hM'_nonneg
  · push Not at hcone
    have hw_le : charNormWeight R a x t ≤ C := (hbounds (x, t) ⟨ht, hcone⟩).2
    have hw_nonneg : 0 ≤ charNormWeight R a x t := (charNormWeight_pos hR a x ht.1).le
    have hx_Icc : x ∈ Set.Icc (-(T + R)) (T + R) := abs_le.mp (by linarith [ht.2])
    have hU_le : |U x t| ≤ M' := (hM (x, t) ⟨hx_Icc, ht⟩).trans (le_max_left M 0)
    rw [abs_mul, abs_of_nonneg hw_nonneg]
    exact mul_le_mul hw_le hU_le (abs_nonneg _) hC.le

/-- Pointwise weighted bound `|charNormWeight R a x t * U x t| ≤ weightedNorm R a T U`. -/
theorem abs_mul_charNormWeight_le_weightedNorm {R a T : ℝ} {U : ℝ → ℝ → ℝ}
    (hbdd : BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U x t| })
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |charNormWeight R a x t * U x t| ≤ weightedNorm R a T U :=
  le_csSup hbdd ⟨x, t, ht, rfl⟩

/-- Pointwise unweighted bound `|U x t| ≤ (charNormWeight R a x t)⁻¹ * weightedNorm R a T U`. -/
theorem abs_le_inv_charNormWeight_mul_weightedNorm {R a T : ℝ} (hR : 1 ≤ R) {U : ℝ → ℝ → ℝ}
    (hbdd : BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U x t| })
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |U x t| ≤ (charNormWeight R a x t)⁻¹ * weightedNorm R a T U := by
  have hw_pos : 0 < charNormWeight R a x t := charNormWeight_pos hR a x ht.1
  have hmul := abs_mul_charNormWeight_le_weightedNorm hbdd x ht
  rw [abs_mul, abs_of_pos hw_pos] at hmul
  calc
    |U x t| = (charNormWeight R a x t)⁻¹ * (charNormWeight R a x t * |U x t|) := by
      field_simp
    _ ≤ (charNormWeight R a x t)⁻¹ * weightedNorm R a T U :=
      mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hw_pos.le)

/-- Supremum characterization: if `|charNormWeight R a x t * U x t| ≤ M` for all `x` and
`t ∈ [0, T]` with `0 ≤ M`, then `weightedNorm R a T U ≤ M`. -/
theorem weightedNorm_le {R a T M : ℝ} (hM : 0 ≤ M) {U : ℝ → ℝ → ℝ}
    (h : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |charNormWeight R a x t * U x t| ≤ M) :
    weightedNorm R a T U ≤ M := by
  refine Real.sSup_le ?_ hM
  rintro r ⟨x, t, ht, rfl⟩
  exact h x t ht

/-- Triangle inequality for `weightedNorm`. -/
theorem weightedNorm_add_le {R a T : ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hbdd₁ :
      BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U₁ x t| })
    (hbdd₂ :
      BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U₂ x t| }) :
    weightedNorm R a T (U₁ + U₂) ≤ weightedNorm R a T U₁ + weightedNorm R a T U₂ := by
  refine weightedNorm_le
    (add_nonneg (weightedNorm_nonneg R a T U₁) (weightedNorm_nonneg R a T U₂)) ?_
  intro x t ht
  simp only [Pi.add_apply, mul_add]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_mul_charNormWeight_le_weightedNorm hbdd₁ x ht)
    (abs_mul_charNormWeight_le_weightedNorm hbdd₂ x ht))

/-- Absolute homogeneity of `weightedNorm` under scalar multiplication. -/
theorem weightedNorm_smul (R a T c : ℝ) (U : ℝ → ℝ → ℝ) :
    weightedNorm R a T (c • U) = |c| * weightedNorm R a T U := by
  let S : Set ℝ := { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U x t| }
  have hS_nonneg : ∀ r ∈ S, 0 ≤ r := by
    rintro r ⟨x, t, _, rfl⟩
    exact abs_nonneg _
  have himg : { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * (c • U) x t| } =
      (|c| * ·) '' S := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Pi.smul_apply, smul_eq_mul, S]
    constructor
    · rintro ⟨x, t, ht, rfl⟩
      refine ⟨|charNormWeight R a x t * U x t|, ⟨x, t, ht, rfl⟩, ?_⟩
      rw [← abs_mul]
      congr 1
      ring
    · rintro ⟨s, ⟨x, t, ht, rfl⟩, rfl⟩
      refine ⟨x, t, ht, ?_⟩
      rw [← abs_mul]
      congr 1
      ring
  rw [weightedNorm_def, weightedNorm_def]
  change sSup { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T,
      r = |charNormWeight R a x t * (c • U) x t| } = |c| * sSup S
  rw [himg]
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [abs_zero, zero_mul]
    rcases S.eq_empty_or_nonempty with hS | ⟨s₀, hs₀⟩
    · simp [hS]
    · have himg0 : (fun _ : ℝ ↦ (0 : ℝ)) '' S = {0} := by
        ext r
        simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨s₀, hs₀, h.symm⟩⟩
      rw [himg0, csSup_singleton]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    rcases S.eq_empty_or_nonempty with hS | hS_ne
    · simp [hS]
    · by_cases hbdd : BddAbove S
      · rcases hbdd with ⟨M, hM⟩
        have hbdd' : BddAbove S := ⟨M, hM⟩
        have hbdd_img : BddAbove ((|c| * ·) '' S) :=
          ⟨|c| * M, by rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hs) hc_pos.le⟩
        refine le_antisymm ?_ ?_
        · refine Real.sSup_le ?_ (mul_nonneg hc_pos.le (Real.sSup_nonneg hS_nonneg))
          rintro _ ⟨s, hs, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hbdd' hs) hc_pos.le
        · have hle_inv : sSup S ≤ |c|⁻¹ * sSup ((|c| * ·) '' S) := by
            refine csSup_le hS_ne fun s hs ↦ ?_
            have hmem : |c| * s ∈ (|c| * ·) '' S := ⟨s, hs, rfl⟩
            have hle : |c| * s ≤ sSup ((|c| * ·) '' S) := le_csSup hbdd_img hmem
            calc
              s = |c|⁻¹ * (|c| * s) := by field_simp
              _ ≤ |c|⁻¹ * sSup ((|c| * ·) '' S) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
          calc
            |c| * sSup S ≤ |c| * (|c|⁻¹ * sSup ((|c| * ·) '' S)) :=
              mul_le_mul_of_nonneg_left hle_inv hc_pos.le
            _ = sSup ((|c| * ·) '' S) := by field_simp
      · have hnot_img : ¬ BddAbove ((|c| * ·) '' S) := by
          rintro ⟨M, hM⟩
          refine hbdd ⟨|c|⁻¹ * M, fun s hs ↦ ?_⟩
          have hle : |c| * s ≤ M := hM ⟨s, hs, rfl⟩
          calc
            s = |c|⁻¹ * (|c| * s) := by field_simp
            _ ≤ |c|⁻¹ * M := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_pos.le)
        rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnot_img, mul_zero]

/-- Subtractive triangle inequality for `weightedNorm`. -/
theorem weightedNorm_sub_le {R a T : ℝ} {U₁ U₂ : ℝ → ℝ → ℝ}
    (hbdd₁ :
      BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U₁ x t| })
    (hbdd₂ :
      BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U₂ x t| }) :
    weightedNorm R a T (U₁ - U₂) ≤ weightedNorm R a T U₁ + weightedNorm R a T U₂ := by
  have hbdd_neg :
      BddAbove
        { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * (-U₂) x t| } := by
    simpa [mul_neg, abs_neg] using hbdd₂
  rw [sub_eq_add_neg]
  refine (weightedNorm_add_le hbdd₁ hbdd_neg).trans_eq ?_
  have hneg : weightedNorm R a T (-U₂) = weightedNorm R a T U₂ := by
    have hsm := weightedNorm_smul R a T (-1) U₂
    simpa [neg_one_smul] using hsm
  rw [hneg]

/-- The weighted norm of the zero function is `0`. -/
@[simp]
theorem weightedNorm_zero (R a T : ℝ) : weightedNorm R a T 0 = 0 := by
  simpa using weightedNorm_smul R a T 0 0

/-- Vanishing of `weightedNorm R a T U` is equivalent to vanishing of `U` on `ℝ × [0, T]` when
`1 ≤ R` and the weighted norm set is bounded above. -/
theorem weightedNorm_eq_zero_iff {R a T : ℝ} (hR : 1 ≤ R) {U : ℝ → ℝ → ℝ}
    (hbdd : BddAbove { r : ℝ | ∃ x : ℝ, ∃ t ∈ Set.Icc 0 T, r = |charNormWeight R a x t * U x t| }) :
    weightedNorm R a T U = 0 ↔ ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, U x t = 0 := by
  constructor
  · intro h0 x t ht
    have hle := abs_mul_charNormWeight_le_weightedNorm hbdd x ht
    rw [h0] at hle
    have hmul0 : charNormWeight R a x t * U x t = 0 :=
      abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    exact (mul_eq_zero.mp hmul0).resolve_left (charNormWeight_pos hR a x ht.1).ne'
  · intro hU
    refine le_antisymm (weightedNorm_le le_rfl fun x t ht ↦ ?_) (weightedNorm_nonneg R a T U)
    rw [hU x t ht, mul_zero, abs_zero]

/-- Lifespan growth factor `E_{a, b}(T)` governing the nonlinear integral estimate. -/
def lifespanWeightE (p a b R T : ℝ) : ℝ :=
  if 0 < a ∧ 0 < p * (1 + a) + b then 1
  else if a = 0 ∧ -p ≤ b then (Real.log (T + 3 * R)) ^ p
  else if 0 < a ∧ p * (1 + a) + b = 0 then Real.log (T + 3 * R)
  else if a < 0 ∧ -p ≤ b then (T + 2 * R) ^ (-a * p)
  else (T + 2 * R) ^ (-p * (1 + a) - b)

/-- Lifespan growth factor `D_a(T)` governing the linear-nonlinear cross integral estimate. -/
def lifespanWeightD (a R T : ℝ) : ℝ :=
  if 0 < a then 1
  else if a = 0 then Real.log (T + 3 * R)
  else (T + 2 * R) ^ (-a)

theorem lifespanWeightD_of_pos {a : ℝ} (ha : 0 < a) (R T : ℝ) : lifespanWeightD a R T = 1 := by
  simp [lifespanWeightD, ha]

theorem lifespanWeightD_of_zero (R T : ℝ) : lifespanWeightD 0 R T = Real.log (T + 3 * R) := by
  simp [lifespanWeightD]

theorem lifespanWeightD_of_neg {a : ℝ} (ha : a < 0) (R T : ℝ) :
    lifespanWeightD a R T = (T + 2 * R) ^ (-a) := by
  simp [lifespanWeightD, not_lt.mpr ha.le, ha.ne]

theorem lifespanWeightE_of_pos_of_pos {p a b : ℝ} (ha : 0 < a) (hab : 0 < p * (1 + a) + b)
    (R T : ℝ) : lifespanWeightE p a b R T = 1 := by
  simp [lifespanWeightE, ha, hab]

theorem lifespanWeightE_of_zero {p b : ℝ} (hb : -p ≤ b) (R T : ℝ) :
    lifespanWeightE p 0 b R T = (Real.log (T + 3 * R)) ^ p := by
  simp [lifespanWeightE, hb]

theorem lifespanWeightE_of_pos_of_zero {p a b : ℝ} (ha : 0 < a) (hab : p * (1 + a) + b = 0)
    (R T : ℝ) : lifespanWeightE p a b R T = Real.log (T + 3 * R) := by
  simp [lifespanWeightE, ha, ha.ne', hab]

theorem lifespanWeightE_of_neg_of_ge {p a b : ℝ} (ha : a < 0)
    (hb : -p ≤ b) (R T : ℝ) :
    lifespanWeightE p a b R T = (T + 2 * R) ^ (-a * p) := by
  have h1 : ¬ (0 < a ∧ 0 < p * (1 + a) + b) := fun h ↦ by linarith [h.1]
  have ha0 : a ≠ 0 := ha.ne
  have h3 : ¬ (0 < a ∧ p * (1 + a) + b = 0) := fun h ↦ by linarith [h.1]
  simp only [lifespanWeightE, h1, ha0, false_and, h3, ha, hb, and_self, ↓reduceIte]

theorem lifespanWeightE_of_lt_of_lt {p a b : ℝ} (hab : p * (1 + a) + b < 0)
    (hb : b < -p) (R T : ℝ) :
    lifespanWeightE p a b R T = (T + 2 * R) ^ (-p * (1 + a) - b) := by
  have h1 : ¬ (0 < a ∧ 0 < p * (1 + a) + b) := fun h ↦ by linarith [h.2]
  have h2 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.2]
  have h3 : ¬ (0 < a ∧ p * (1 + a) + b = 0) := fun h ↦ by linarith [h.2]
  have h4 : ¬ (a < 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.2]
  simp only [lifespanWeightE, h1, h2, h3, h4, ↓reduceIte]

private lemma one_lt_log_add_three_mul {R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    1 < Real.log (T + 3 * R) := by
  have hexp : Real.exp 1 < T + 3 * R :=
    lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_add_three_mul_le_add_two_mul {R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    Real.log (T + 3 * R) ≤ T + 2 * R := by
  set u : ℝ := T + 2 * R
  have hu2 : 2 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hle2u : T + 3 * R ≤ 2 * u := by linarith
  have hlog_mono : Real.log (T + 3 * R) ≤ Real.log (2 * u) :=
    Real.log_le_log (by linarith) hle2u
  have hlog_mul : Real.log (2 * u) = Real.log 2 + Real.log u :=
    Real.log_mul (by norm_num) hu_pos.ne'
  have hlog2 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  linarith

/-- Lower bound `1 ≤ lifespanWeightD a R T` for `1 ≤ R` and `0 ≤ T`. -/
theorem one_le_lifespanWeightD {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    1 ≤ lifespanWeightD a R T := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [lifespanWeightD_of_neg ha]
    exact Real.one_le_rpow (by linarith) (by linarith)
  · rw [lifespanWeightD_of_zero]
    exact (one_lt_log_add_three_mul hR hT).le
  · rw [lifespanWeightD_of_pos ha]

/-- Positivity of `lifespanWeightD a R T` for `1 ≤ R` and `0 ≤ T`. -/
theorem lifespanWeightD_pos {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    0 < lifespanWeightD a R T :=
  lt_of_lt_of_le zero_lt_one (one_le_lifespanWeightD hR hT)

/-- Lower bound `1 ≤ lifespanWeightE p a b R T` for `1 < p`, `1 ≤ R`, and `0 ≤ T`. -/
theorem one_le_lifespanWeightE {p a b R T : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T) :
    1 ≤ lifespanWeightE p a b R T := by
  have hlog1 : 1 ≤ Real.log (T + 3 * R) := (one_lt_log_add_three_mul hR hT).le
  have hS2 : 1 ≤ T + 2 * R := by linarith
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases le_or_gt (-p) b with hb | hb
    · rw [lifespanWeightE_of_neg_of_ge ha hb]
      exact Real.one_le_rpow hS2 (mul_nonneg (by linarith) (by linarith))
    · have hab : p * (1 + a) + b < 0 := by
        have hpa : p * (1 + a) < p := by nlinarith
        linarith
      rw [lifespanWeightE_of_lt_of_lt hab hb]
      exact Real.one_le_rpow hS2 (by linarith)
  · rcases le_or_gt (-p) b with hb | hb
    · rw [lifespanWeightE_of_zero hb]
      exact Real.one_le_rpow hlog1 (by linarith)
    · have hab : p * (1 + (0 : ℝ)) + b < 0 := by linarith
      rw [lifespanWeightE_of_lt_of_lt hab hb]
      exact Real.one_le_rpow hS2 (by linarith)
  · rcases lt_trichotomy (p * (1 + a) + b) 0 with hab | hab | hab
    · have hb : b < -p := by
        have hpa : p < p * (1 + a) := by nlinarith
        linarith
      rw [lifespanWeightE_of_lt_of_lt hab hb]
      exact Real.one_le_rpow hS2 (by linarith)
    · rw [lifespanWeightE_of_pos_of_zero ha hab]
      exact hlog1
    · rw [lifespanWeightE_of_pos_of_pos ha hab]

/-- Positivity of `lifespanWeightE p a b R T` for `1 < p`, `1 ≤ R`, and `0 ≤ T`. -/
theorem lifespanWeightE_pos {p a b R T : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T) :
    0 < lifespanWeightE p a b R T :=
  lt_of_lt_of_le zero_lt_one (one_le_lifespanWeightE hp hR hT)

/-- Parameter monotonicity `lifespanWeightD (a + 1) R T ≤ lifespanWeightD a R T` for
`1 ≤ R` and `0 ≤ T`. -/
theorem lifespanWeightD_add_one_le {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    lifespanWeightD (a + 1) R T ≤ lifespanWeightD a R T := by
  rcases lt_trichotomy (a + 1) 0 with ha1 | ha1 | ha1
  · rw [lifespanWeightD_of_neg ha1, lifespanWeightD_of_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · have ha : a = -1 := by linarith
    rw [ha1, ha, lifespanWeightD_of_zero, lifespanWeightD_of_neg (by norm_num)]
    simpa using log_add_three_mul_le_add_two_mul hR hT
  · rw [lifespanWeightD_of_pos ha1]
    exact one_le_lifespanWeightD hR hT

/-- Parameter monotonicity `lifespanWeightE p (a + 1) b R T ≤ lifespanWeightE p a b R T` for
`1 < p`, `1 ≤ R`, and `0 ≤ T`. -/
theorem lifespanWeightE_add_one_left_le {p a b R T : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (hT : 0 ≤ T) :
    lifespanWeightE p (a + 1) b R T ≤ lifespanWeightE p a b R T := by
  have hp0 : 0 < p := by linarith
  have hS2 : 1 ≤ T + 2 * R := by linarith
  have hlog_pos : 0 < Real.log (T + 3 * R) :=
    lt_of_lt_of_le zero_lt_one (one_lt_log_add_three_mul hR hT).le
  have hlog_le_S2 : Real.log (T + 3 * R) ≤ T + 2 * R :=
    log_add_three_mul_le_add_two_mul hR hT
  rcases lt_trichotomy (a + 1) 0 with ha1 | ha1 | ha1
  · rcases le_or_gt (-p) b with hb | hb
    · rw [lifespanWeightE_of_neg_of_ge ha1 hb, lifespanWeightE_of_neg_of_ge (by linarith) hb]
      exact Real.rpow_le_rpow_of_exponent_le hS2 (by nlinarith)
    · have hab1 : p * (1 + (a + 1)) + b < 0 := by
        have hpa : p * (1 + (a + 1)) < p := by nlinarith
        linarith
      rw [lifespanWeightE_of_lt_of_lt hab1 hb, lifespanWeightE_of_lt_of_lt (by linarith) hb]
      exact Real.rpow_le_rpow_of_exponent_le hS2 (by nlinarith)
  · have ha : a = -1 := by linarith
    rcases le_or_gt (-p) b with hb | hb
    · rw [ha1, ha, lifespanWeightE_of_zero hb, lifespanWeightE_of_neg_of_ge (by norm_num) hb]
      simp only [neg_neg, one_mul]
      exact Real.rpow_le_rpow hlog_pos.le hlog_le_S2 hp0.le
    · have hab1 : p * (1 + (a + 1)) + b < 0 := by
        rw [ha1]
        linarith
      rw [lifespanWeightE_of_lt_of_lt hab1 hb, lifespanWeightE_of_lt_of_lt (by linarith) hb]
      exact Real.rpow_le_rpow_of_exponent_le hS2 (by nlinarith)
  · rcases lt_trichotomy (p * (1 + (a + 1)) + b) 0 with hab1 | hab1 | hab1
    · have hb : b < -p := by
        have hpa : p < p * (1 + (a + 1)) := by nlinarith
        linarith
      rw [lifespanWeightE_of_lt_of_lt hab1 hb, lifespanWeightE_of_lt_of_lt (by linarith) hb]
      exact Real.rpow_le_rpow_of_exponent_le hS2 (by nlinarith)
    · have hb : b < -p := by
        have hpa : p < p * (1 + (a + 1)) := by nlinarith
        linarith
      have hab : p * (1 + a) + b < 0 := by linarith
      rw [lifespanWeightE_of_pos_of_zero ha1 hab1, lifespanWeightE_of_lt_of_lt hab hb]
      have heq : -p * (1 + a) - b = p := by linarith
      rw [heq]
      calc
        Real.log (T + 3 * R) ≤ T + 2 * R := hlog_le_S2
        _ = (T + 2 * R) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (T + 2 * R) ^ p := Real.rpow_le_rpow_of_exponent_le hS2 hp.le
    · rw [lifespanWeightE_of_pos_of_pos ha1 hab1]
      exact one_le_lifespanWeightE hp hR hT

end WeightsAndNorms

end Papers.arxiv_2211_12295

end
