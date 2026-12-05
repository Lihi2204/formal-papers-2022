module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran, "New
   Hohlov Type Integral Operator involving Clausen's Hypergeometric Functions",
   arXiv:2205.13389, https://arxiv.org/abs/2205.13389. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Clausen's Hypergeometric Function, Pfaff Continuation, and Clausen's Squaring Identity

This module formalizes the hypergeometric function foundations from Section 1 of
K. Chandrasekran and D. J. Prabhakaran, *New Hohlov Type Integral Operator involving Clausen's
Hypergeometric Functions* (`arXiv:2205.13389`):

1. **Analytic continuation of Gauss's `${}_2F_1` across `z = -1`** (`gaussHypergeomCont`,
   `realGaussHypergeomCont`): Pfaff analytic continuation from the open unit disc to
   `Metric.ball (0 : ℂ) 1 ∪ {z : ℂ | z.re < 1 / 2}`, complex analyticity in `z` and in the
   parameters `b` and `c`, radial boundary limits as `x → -1⁺`, Euler Beta integral
   representations, positivity, and monotonicity bounds at `z = -1`.
2. **Clausen's hypergeometric function `${}_3F_2`** (`clausenHypergeom`, `realClausenHypergeom`):
   unit-disc convergence and analyticity, upper-lower parameter cancellation from `${}_4F_3`, the
   rising-Pochhammer norm inequality `|(a)_n| ≤ (|a|)_n`, and Clausen's classical squaring identity
   `({}_2F_1(a, b; a + b + 1 / 2; z)) ^ 2 = {}_3F_2(2a, 2b, a + b; 2a + 2b, a + b + 1 / 2; z)`.

## Main declarations

* `Papers.arxiv_2205_13389.gaussHypergeomCont`,
  `Papers.arxiv_2205_13389.realGaussHypergeomCont`,
  `Papers.arxiv_2205_13389.ofReal_realGaussHypergeomCont`,
  `Papers.arxiv_2205_13389.gaussHypergeomCont_eq_pfaff`,
  `Papers.arxiv_2205_13389.analyticOnNhd_gaussHypergeomCont`,
  `Papers.arxiv_2205_13389.differentiableOn_gaussHypergeomCont_neg_one_param`,
  `Papers.arxiv_2205_13389.differentiable_gaussHypergeomCont_neg_one_second_param`,
  `Papers.arxiv_2205_13389.gaussHypergeomCont_neg_one_eq_gamma_mul_betaIntegral`,
  `Papers.arxiv_2205_13389.realGaussHypergeomCont_neg_one_eq_euler_integral`,
  `Papers.arxiv_2205_13389.realGaussHypergeomCont_neg_one_pos`,
  `Papers.arxiv_2205_13389.realGaussHypergeomCont_neg_one_le_one_of_nonneg`,
  `Papers.arxiv_2205_13389.one_le_realGaussHypergeomCont_neg_one_of_nonpos`.
* `Papers.arxiv_2205_13389.norm_ascPochhammer_eval_le`.
* `Papers.arxiv_2205_13389.clausenHypergeom`,
  `Papers.arxiv_2205_13389.realClausenHypergeom`,
  `Papers.arxiv_2205_13389.clausenHypergeom_eq_generalized_four_three`,
  `Papers.arxiv_2205_13389.summable_norm_clausenHypergeom`,
  `Papers.arxiv_2205_13389.hasSum_clausenHypergeom`,
  `Papers.arxiv_2205_13389.analyticOnNhd_clausenHypergeom_ball`,
  `Papers.arxiv_2205_13389.ordinaryHypergeometric_sq_eq_clausenHypergeom`.

## Source correspondence

* `main.tex` (Section 1, lines 190–213):
  - Line 191 / lines 391, 479, 539, 577, 611, 653: `norm_ascPochhammer_eval_le`.
  - Line 202 (Clausen's squaring identity): `ordinaryHypergeometric_sq_eq_clausenHypergeom`.
  - Lines 206–212 (`{}_3F_2` definition and `${}_4F_3` cancellation): `clausenHypergeom`,
    `realClausenHypergeom`, `hasSum_clausenHypergeom`, `analyticOnNhd_clausenHypergeom_ball`,
    `clausenHypergeom_eq_generalized_four_three`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_13389

open Filter Finset MeasureTheory Metric Polynomial Set
open scoped Nat Topology

/-! ### 1. Analytic Continuation of Gauss's `${}_2F_1` Across `z = -1` -/

/-- Analytic continuation of Gauss's hypergeometric function `${}_2F_1(a, b; c; z)` from the open
unit disc to `Metric.ball (0 : ℂ) 1 ∪ {z : ℂ | z.re < 1 / 2}` via Pfaff's transformation. -/
noncomputable def gaussHypergeomCont (a b c z : ℂ) : ℂ :=
  if ‖z‖ < 1 then ordinaryHypergeometric a b c z
  else (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1))

/-- Definitional expansion of `gaussHypergeomCont`. -/
theorem gaussHypergeomCont_def (a b c z : ℂ) :
    gaussHypergeomCont a b c z =
      if ‖z‖ < 1 then ordinaryHypergeometric a b c z
      else (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := rfl

/-- Real analytic continuation of Gauss's hypergeometric function `${}_2F_1(a, b; c; x)` from
`(-1, 1)` to `(-∞, 1)` via Pfaff's transformation. -/
noncomputable def realGaussHypergeomCont (a b c x : ℝ) : ℝ :=
  if |x| < 1 then ordinaryHypergeometric a b c x
  else (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))

/-- Definitional expansion of `realGaussHypergeomCont`. -/
theorem realGaussHypergeomCont_def (a b c x : ℝ) :
    realGaussHypergeomCont a b c x =
      if |x| < 1 then ordinaryHypergeometric a b c x
      else (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := rfl

/-- On `‖z‖ < 1`, `gaussHypergeomCont` agrees with `ordinaryHypergeometric`. -/
theorem gaussHypergeomCont_of_norm_lt_one (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    gaussHypergeomCont a b c z = ordinaryHypergeometric a b c z := by
  rw [gaussHypergeomCont_def, ite_eq_left hz]

/-- On `1 ≤ ‖z‖`, `gaussHypergeomCont` is given by Pfaff's transformation formula. -/
theorem gaussHypergeomCont_of_one_le_norm (a b c : ℂ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    gaussHypergeomCont a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  rw [gaussHypergeomCont_def, ite_eq_right (not_lt.mpr hz)]

/-- On `|x| < 1`, `realGaussHypergeomCont` agrees with `ordinaryHypergeometric`. -/
theorem realGaussHypergeomCont_of_abs_lt_one (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    realGaussHypergeomCont a b c x = ordinaryHypergeometric a b c x := by
  rw [realGaussHypergeomCont_def, ite_eq_left hx]

/-- On `1 ≤ |x|`, `realGaussHypergeomCont` is given by Pfaff's transformation formula. -/
theorem realGaussHypergeomCont_of_one_le_abs (a b c : ℝ) {x : ℝ} (hx : 1 ≤ |x|) :
    realGaussHypergeomCont a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := by
  rw [realGaussHypergeomCont_def, ite_eq_right (not_lt.mpr hx)]

/-- Value of `gaussHypergeomCont` at `z = 0`. -/
@[simp]
theorem gaussHypergeomCont_zero (a b c : ℂ) : gaussHypergeomCont a b c 0 = 1 := by
  rw [gaussHypergeomCont_of_norm_lt_one a b c (by simp), ordinaryHypergeometric_zero]

/-- Value of `gaussHypergeomCont` at `z = -1` via the convergent `1 / 2`-series. -/
@[simp]
theorem gaussHypergeomCont_neg_one (a b c : ℂ) :
    gaussHypergeomCont a b c (-1) =
      (2 : ℂ) ^ (-a) * ordinaryHypergeometric a (c - b) c (1 / 2) := by
  rw [gaussHypergeomCont_of_one_le_norm a b c (by simp)]
  congr 1
  · norm_num
  · congr 1
    norm_num

/-- Value of `realGaussHypergeomCont` at `x = -1` via the convergent `1 / 2`-series. -/
@[simp]
theorem realGaussHypergeomCont_neg_one (a b c : ℝ) :
    realGaussHypergeomCont a b c (-1) =
      (2 : ℝ) ^ (-a) * ordinaryHypergeometric a (c - b) c (1 / 2) := by
  rw [realGaussHypergeomCont_of_one_le_abs a b c (by simp)]
  congr 1
  · norm_num
  · congr 1
    norm_num

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul]
  push_cast
  have hpoch : ∀ r : ℝ, Complex.ofReal ((ascPochhammer ℝ n).eval r) =
      (ascPochhammer ℂ n).eval (r : ℂ) := fun r ↦ by
    change Complex.ofRealHom ((ascPochhammer ℝ n).eval r) = _
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
    rfl
  rw [hpoch a, hpoch b, hpoch c]

/-- Compatibility of `realGaussHypergeomCont` with `gaussHypergeomCont` under casting `ℝ → ℂ`
for all `x < 1`. -/
theorem ofReal_realGaussHypergeomCont {a b c x : ℝ} (hx : x < 1) :
    ((realGaussHypergeomCont a b c x : ℝ) : ℂ) =
      gaussHypergeomCont (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  by_cases habs : |x| < 1
  · have hnorm : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using habs
    rw [realGaussHypergeomCont_of_abs_lt_one a b c habs,
      gaussHypergeomCont_of_norm_lt_one _ _ _ hnorm, ofReal_ordinaryHypergeometric]
  · have hge : 1 ≤ |x| := not_lt.mp habs
    have hnorm : 1 ≤ ‖(x : ℂ)‖ := by simpa [Complex.norm_real] using hge
    have h1x : 0 ≤ 1 - x := by linarith
    rw [realGaussHypergeomCont_of_one_le_abs a b c hge,
      gaussHypergeomCont_of_one_le_norm _ _ _ hnorm, Complex.ofReal_mul,
      Complex.ofReal_cpow h1x, ofReal_ordinaryHypergeometric]
    push_cast
    rfl

/-- Compatibility of `realGaussHypergeomCont` with `gaussHypergeomCont` at `x = -1`. -/
theorem ofReal_realGaussHypergeomCont_neg_one (a b c : ℝ) :
    ((realGaussHypergeomCont a b c (-1) : ℝ) : ℂ) =
      gaussHypergeomCont (a : ℂ) (b : ℂ) (c : ℂ) (-1) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    ofReal_realGaussHypergeomCont (a := a) (b := b) (c := c) (x := -1) (by norm_num)

private lemma norm_div_sub_one_lt_one_iff_re_lt_half {z : ℂ} (hz : z ≠ 1) :
    ‖z / (z - 1)‖ < 1 ↔ z.re < 1 / 2 := by
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hz1), ← sq_lt_sq₀ (norm_nonneg z) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  constructor <;> intro h <;> linarith

private lemma slitPlane_one_sub_of_re_lt_one {z : ℂ} (hz : z.re < 1) :
    1 - z ∈ Complex.slitPlane :=
  Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith)

private lemma hasSum_one_sub_cpow_neg_complex (a : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) ((1 - w) ^ (-a)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := a) hw
  rw [one_div, ← Complex.cpow_neg] at h
  refine h.congr_fun fun n ↦ ?_
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
  have hn : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  congr 1
  rw [div_eq_iff hn, ← hmc, mul_comm]

/-- Triangle inequality for the rising Pochhammer symbol:
`‖(z)_n‖ ≤ (‖z‖)_n` for all `z : ℂ` and `n : ℕ`. -/
theorem norm_ascPochhammer_eval_le (z : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval z‖ ≤ (ascPochhammer ℝ n).eval ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hstep : ‖z + (n : ℂ)‖ ≤ ‖z‖ + (n : ℝ) := by
      simpa [Complex.norm_natCast] using norm_add_le z (n : ℂ)
    have hnn : 0 ≤ (ascPochhammer ℝ n).eval ‖z‖ := by
      clear ih hstep
      induction n with
      | zero => simp
      | succ m ihm => rw [ascPochhammer_succ_eval]; positivity
    exact mul_le_mul ih hstep (norm_nonneg _) hnn

private def pfaffDoubleTerm (a b c z : ℂ) (p : ℕ × ℕ) : ℂ :=
  ((-1 : ℂ) ^ p.1 * ordinaryHypergeometricCoefficient a (c - b) c p.1) *
    ((ascPochhammer ℂ p.2).eval (a + p.1) / (p.2 ! : ℂ)) * z ^ (p.1 + p.2)

private lemma real_hasSum_one_sub_rpow_neg (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / (n ! : ℝ) * r ^ n) ((1 - r) ^ (-a)) := by
  have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := a) hr
  rw [one_div, ← Real.rpow_neg (by linarith [(abs_lt.mp hr).2])] at h
  refine h.congr_fun fun n ↦ ?_
  have hmc := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at hmc
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  congr 1
  rw [div_eq_iff hn, ← hmc, mul_comm]

private lemma summable_pfaffDoubleTerm_norm (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Summable (fun p : ℕ × ℕ ↦ ‖pfaffDoubleTerm a b c z p‖) := by
  have hz1 : ‖z‖ < 1 := lt_trans hz (by norm_num)
  have hz_sub_pos : 0 < 1 - ‖z‖ := by linarith
  have hq : ‖z‖ / (1 - ‖z‖) < 1 := (div_lt_one hz_sub_pos).mpr (by linarith)
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  have hpoch_le : ∀ k j : ℕ, ‖(ascPochhammer ℂ j).eval (a + k)‖ ≤
      (ascPochhammer ℝ j).eval (‖a‖ + 1 + k) := fun k j ↦ by
    refine (norm_ascPochhammer_eval_le (a + k) j).trans ?_
    have hle : ‖a + (k : ℂ)‖ ≤ ‖a‖ + 1 + (k : ℝ) := by
      have h1 := norm_add_le a (k : ℂ); rw [Complex.norm_natCast] at h1; linarith
    clear hz_sub_pos hq
    induction j with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hpos_m : 0 ≤ (ascPochhammer ℝ m).eval (‖a‖ + 1 + (k : ℝ)) :=
        (ascPochhammer_pos m (‖a‖ + 1 + (k : ℝ)) (by positivity)).le
      exact mul_le_mul ih (by linarith) (by positivity) hpos_m
  have hinner : ∀ k : ℕ, Summable (fun j : ℕ ↦ ‖pfaffDoubleTerm a b c z (k, j)‖) := fun k ↦ by
    have hreal := (real_hasSum_one_sub_rpow_neg (‖a‖ + 1 + k)
      (by rwa [abs_of_nonneg (norm_nonneg z)])).summable
    refine (hreal.mul_left ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k *
      z ^ k‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    have h1 : ‖pfaffDoubleTerm a b c z (k, j)‖ =
        ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k‖ *
          (‖(ascPochhammer ℂ j).eval (a + k)‖ / (j ! : ℝ) * ‖z‖ ^ j) := by
      simp only [pfaffDoubleTerm, pow_add, norm_mul, norm_div, norm_pow, Complex.norm_natCast]; ring
    rw [h1]; have := hpoch_le k j; gcongr
  refine ⟨hinner, ?_⟩
  have houter : Summable (fun k : ℕ ↦ ‖ordinaryHypergeometricCoefficient a (c - b) c k‖ *
      (‖z‖ / (1 - ‖z‖)) ^ k) := by
    have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a (c - b) c
    have hmem : ((‖z‖ / (1 - ‖z‖) : ℝ) : ℂ) ∈
        Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ a (c - b) c).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg z) hz_sub_pos.le)]
        exact ENNReal.ofReal_lt_one.mpr hq)
    refine ((ordinaryHypergeometricSeries ℂ a (c - b) c).summable_norm_apply hmem).congr
      fun k ↦ ?_
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg z) hz_sub_pos.le)]
  refine (houter.mul_left ((1 - ‖z‖) ^ (-(‖a‖ + 1)))).of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hmaj : ∑' j : ℕ, ‖pfaffDoubleTerm a b c z (k, j)‖ ≤
      ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k‖ *
        (1 - ‖z‖) ^ (-(‖a‖ + 1 + k)) := by
    have hreal := real_hasSum_one_sub_rpow_neg (‖a‖ + 1 + k)
      (by rwa [abs_of_nonneg (norm_nonneg z)])
    rw [← hreal.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) (hinner k) (hreal.summable.mul_left _)
    have h1 : ‖pfaffDoubleTerm a b c z (k, j)‖ =
        ‖(-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * z ^ k‖ *
          (‖(ascPochhammer ℂ j).eval (a + k)‖ / (j ! : ℝ) * ‖z‖ ^ j) := by
      simp only [pfaffDoubleTerm, pow_add, norm_mul, norm_div, norm_pow, Complex.norm_natCast]; ring
    rw [h1]; have := hpoch_le k j; gcongr
  refine hmaj.trans_eq ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    show -(‖a‖ + 1 + (k : ℝ)) = -(‖a‖ + 1) + -(k : ℝ) by ring,
    Real.rpow_add hz_sub_pos, Real.rpow_neg hz_sub_pos.le, Real.rpow_neg hz_sub_pos.le,
    Real.rpow_natCast, div_pow]
  ring

private lemma pfaff_transform_complex (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) (hz' : ‖z / (z - 1)‖ < 1) :
    ordinaryHypergeometric a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  have hhalf : ∀ w : ℂ, ‖w‖ < 1 / 2 → ordinaryHypergeometric a b c w =
      (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1)) := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := lt_trans hw (by norm_num)
    have h1w_norm : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
    have hw_sub_pos : 0 < 1 - ‖w‖ := by linarith
    have hw_div : ‖w / (w - 1)‖ < 1 := by
      rw [norm_div, norm_sub_rev]
      exact (div_le_div_of_nonneg_left (norm_nonneg w) hw_sub_pos h1w_norm).trans_lt
        ((div_lt_one hw_sub_pos).mpr (by linarith))
    have hF_sum : Summable (pfaffDoubleTerm a b c w) :=
      (summable_pfaffDoubleTerm_norm a b c hw).of_norm
    have hF_col : ∀ k : ℕ, Summable (fun j : ℕ ↦ pfaffDoubleTerm a b c w (k, j)) := fun k ↦
      hF_sum.comp_injective (Prod.mk_right_injective k)
    have hrhs : (∑' k : ℕ, ∑' j : ℕ, pfaffDoubleTerm a b c w (k, j)) =
        (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1)) := by
      have h1w_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero
        (slitPlane_one_sub_of_re_lt_one ((Complex.re_le_norm w).trans_lt hw1))
      have hterm : ∀ k : ℕ, (∑' j : ℕ, pfaffDoubleTerm a b c w (k, j)) = (1 - w) ^ (-a) *
          (ordinaryHypergeometricCoefficient a (c - b) c k * (w / (w - 1)) ^ k) := fun k ↦ by
        have hbin := ((hasSum_one_sub_cpow_neg_complex (a + k) hw1).mul_left
          ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * w ^ k)).tsum_eq
        have hpow : (1 - w) ^ (-(a + k)) = (1 - w) ^ (-a) * (1 - w) ^ (-(k : ℤ)) := by
          rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ h1w_ne]; congr 1; push_cast; ring
        have hwdiv : (-1 : ℂ) ^ k * w ^ k * (1 - w) ^ (-(k : ℤ)) = (w / (w - 1)) ^ k := by
          rw [zpow_neg, zpow_natCast, div_pow, show w - 1 = (-1 : ℂ) * (1 - w) by ring, mul_pow]
          field_simp [pow_ne_zero k h1w_ne, pow_ne_zero k (by norm_num : (-1 : ℂ) ≠ 0)]
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
        rw [show (∑' j : ℕ, pfaffDoubleTerm a b c w (k, j)) =
          ∑' j : ℕ, ((-1 : ℂ) ^ k * ordinaryHypergeometricCoefficient a (c - b) c k * w ^ k) *
            ((ascPochhammer ℂ j).eval (a + k) / (j ! : ℂ) * w ^ j) from
          tsum_congr fun j ↦ by dsimp [pfaffDoubleTerm]; rw [pow_add]; ring, hbin, hpow]
        linear_combination
          ((1 - w) ^ (-a) * ordinaryHypergeometricCoefficient a (c - b) c k) * hwdiv
      simp_rw [hterm, tsum_mul_left, (hasSum_ordinaryHypergeometric a (c - b) c hw_div).tsum_eq]
    have hlhs : (∑' p : ℕ × ℕ, pfaffDoubleTerm a b c w p) = ordinaryHypergeometric a b c w := by
      let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
        { toFun := fun s ↦ (s.2.1, s.1 - s.2.1)
          invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
          left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
            have hn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
            exact Sigma.ext hn ((Fin.heq_ext_iff (congrArg Nat.succ hn)).mpr rfl)
          right_inv := fun ⟨k, j⟩ ↦ by simp }
      have hsum_sig := (Equiv.hasSum_iff e).mpr hF_sum.hasSum
      rw [← hsum_sig.tsum_eq, hsum_sig.summable.tsum_sigma' (fun _ ↦ Summable.of_finite),
        ← (hasSum_ordinaryHypergeometric a b c hw1).tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rw [tsum_fintype, show (∑ b_1 : Fin (n + 1), (pfaffDoubleTerm a b c w ∘ ⇑e) ⟨n, b_1⟩) =
        ∑ k ∈ range (n + 1), pfaffDoubleTerm a b c w (k, n - k) from
          Fin.sum_univ_eq_sum_range (fun k ↦ pfaffDoubleTerm a b c w (k, n - k)) n.succ]
      have hcv := ordinaryHypergeometric_neg_natCast_one (𝕂 := ℂ) n (c - b) fun j _ ↦ hc j
      rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
        tsum_eq_sum (s := range (n + 1)) (fun k hk ↦ by
          rw [ascPochhammer_eval_neg_natCast_of_lt (by rw [Finset.mem_range, not_lt] at hk; omega)]
          simp), show c - (c - b) = b by ring] at hcv
      have hcv' : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1 : ℂ) ^ k *
          (ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c =
          (ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c := by
        rw [← hcv]; refine sum_congr rfl fun k _ ↦ ?_
        have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hneg := (div_eq_iff hk_ne).mp
          (Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k)
        simp only [smul_eq_mul, one_pow, mul_one]; rw [hneg]; field_simp [hk_ne]
      have hterm_n : ∀ k ∈ range (n + 1), pfaffDoubleTerm a b c w (k, n - k) =
          ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * w ^ n) * ((n.choose k : ℂ) * (-1 : ℂ) ^ k *
            (ascPochhammer ℂ k).eval (c - b) / (ascPochhammer ℂ k).eval c) := fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have ha_split : (ascPochhammer ℂ n).eval a =
            (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ (n - k)).eval (a + k) := by
          conv_lhs => rw [← Nat.add_sub_of_le hkn, Hypergeometric.ascPochhammer_eval_add]
        have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
        have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hch : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        have hchoose_ne : (n.choose k : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
        dsimp only [pfaffDoubleTerm]
        rw [Nat.add_sub_cancel' hkn, ordinaryHypergeometricCoefficient, ha_split, ← hch]
        field_simp [hn_ne, hk_ne, hnk_ne, hchoose_ne]
      rw [sum_congr rfl hterm_n, ← mul_sum, hcv', ordinaryHypergeometricCoefficient]; ring
    rw [← hlhs, hF_sum.tsum_prod' hF_col, hrhs]
  let U : Set ℂ := Metric.ball 0 1 ∩ {w : ℂ | w.re < 1 / 2}
  have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; exact lt_irrefl 1 hz
  have hf_ana : AnalyticOnNhd ℂ (ordinaryHypergeometric a b c) U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c).mono Set.inter_subset_left
  have hg_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1))) U := by
    intro w hw
    have hw_half : w.re < 1 / 2 := hw.2
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw_half; norm_num at hw_half
    have hw_div : ‖w / (w - 1)‖ < 1 := (norm_div_sub_one_lt_one_iff_re_lt_half hw_ne1).mpr hw_half
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
      (slitPlane_one_sub_of_re_lt_one (show w.re < 1 by linarith))).mul
      (AnalyticAt.comp (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (c - b) c _
        (by simpa [Metric.mem_ball, dist_zero_right] using hw_div))
        (analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw_ne1)))
  have hev : (ordinaryHypergeometric a b c) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (1 - w) ^ (-a) * ordinaryHypergeometric a (c - b) c (w / (w - 1)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with w hw
    exact hhalf w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana
    (((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt (1 / 2))).isPreconnected)
    ⟨Metric.mem_ball_self zero_lt_one, by norm_num⟩ hev
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz,
      (norm_div_sub_one_lt_one_iff_re_lt_half hz_ne1).mp hz'⟩

/-- On the entire half-plane `{z : ℂ | z.re < 1 / 2}`, `gaussHypergeomCont` coincides with Pfaff's
transformation formula whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem gaussHypergeomCont_eq_pfaff {a b c z : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hz : z.re < 1 / 2) :
    gaussHypergeomCont a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := by
  by_cases hnorm : ‖z‖ < 1
  · have hz1 : z ≠ 1 := fun h ↦ by subst h; norm_num at hz
    rw [gaussHypergeomCont_of_norm_lt_one a b c hnorm]
    exact pfaff_transform_complex a b hc hnorm ((norm_div_sub_one_lt_one_iff_re_lt_half hz1).mpr hz)
  · exact gaussHypergeomCont_of_one_le_norm a b c (not_lt.mp hnorm)

/-- `gaussHypergeomCont a b c` is complex analytic on the union
`Metric.ball (0 : ℂ) 1 ∪ {z : ℂ | z.re < 1 / 2}` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem analyticOnNhd_gaussHypergeomCont {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    AnalyticOnNhd ℂ (gaussHypergeomCont a b c)
      (Metric.ball 0 1 ∪ {z : ℂ | z.re < 1 / 2}) := by
  intro z hz
  rcases hz with hz_ball | hz_half
  · refine (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c z hz_ball).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
    exact (gaussHypergeomCont_of_norm_lt_one a b c (mem_ball_zero_iff.mp hw)).symm
  · have hz_lt : z.re < 1 / 2 := hz_half
    have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hz_lt; norm_num at hz_lt
    have hz_div : ‖z / (z - 1)‖ < 1 := (norm_div_sub_one_lt_one_iff_re_lt_half hz_ne1).mpr hz_lt
    have hpow : AnalyticAt ℂ (fun u : ℂ ↦ (1 - u) ^ (-a)) z :=
      (analyticAt_const.sub analyticAt_id).cpow analyticAt_const
        (slitPlane_one_sub_of_re_lt_one (show z.re < 1 by linarith))
    have hdiv : AnalyticAt ℂ (fun u : ℂ ↦ u / (u - 1)) z :=
      analyticAt_id.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz_ne1)
    have h2F1 : AnalyticAt ℂ (ordinaryHypergeometric a (c - b) c) (z / (z - 1)) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (c - b) c _
        (by simpa [Metric.mem_ball, dist_zero_right] using hz_div)
    refine (hpow.mul (AnalyticAt.comp h2F1 hdiv)).congr ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz_half] with w hw
    exact (gaussHypergeomCont_eq_pfaff hc hw).symm

/-- `gaussHypergeomCont a b c` is complex analytic at `z = -1` whenever `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem analyticAt_gaussHypergeomCont_neg_one {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    AnalyticAt ℂ (gaussHypergeomCont a b c) (-1) :=
  analyticOnNhd_gaussHypergeomCont hc (-1) (Or.inr (by norm_num))

/-- Radial right-hand limit of `ordinaryHypergeometric a b c (x : ℂ)` at `x = -1`. -/
theorem tendsto_ordinaryHypergeometric_nhdsGT_neg_one {a b c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b c (x : ℂ))
      (𝓝[>] (-1 : ℝ)) (𝓝 (gaussHypergeomCont a b c (-1))) := by
  have hana : AnalyticAt ℂ (gaussHypergeomCont a b c) ((-1 : ℝ) : ℂ) := by
    simpa using analyticAt_gaussHypergeomCont_neg_one (a := a) (b := b) hc
  have hcont : ContinuousAt (gaussHypergeomCont a b c ∘ Complex.ofReal) (-1 : ℝ) :=
    ContinuousAt.comp hana.continuousAt Complex.continuous_ofReal.continuousAt
  refine (show Tendsto (fun x : ℝ ↦ gaussHypergeomCont a b c (x : ℂ)) (𝓝[>] (-1 : ℝ))
      (𝓝 (gaussHypergeomCont a b c (-1))) by
    simpa [Function.comp_def] using hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with x hx
  exact gaussHypergeomCont_of_norm_lt_one a b c
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx.1, hx.2⟩)

/-- Radial right-hand limit of real `ordinaryHypergeometric a b c x` at `x = -1`. -/
theorem tendsto_real_ordinaryHypergeometric_nhdsGT_neg_one {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) :
    Tendsto (fun x : ℝ ↦ ordinaryHypergeometric a b c x)
      (𝓝[>] (-1 : ℝ)) (𝓝 (realGaussHypergeomCont a b c (-1))) := by
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hC := (Complex.continuous_re.tendsto _).comp
    (tendsto_ordinaryHypergeometric_nhdsGT_neg_one (a := a) (b := b) hcC)
  rw [← ofReal_realGaussHypergeomCont_neg_one a b c, Complex.ofReal_re] at hC
  exact hC.congr fun x ↦ by dsimp; rw [← ofReal_ordinaryHypergeometric, Complex.ofReal_re]

private lemma differentiable_ascPochhammer_eval (n : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ (ascPochhammer ℂ n).eval z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (fun z : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval z) =
      fun z ↦ (ascPochhammer ℂ n).eval z * (z + n) from funext (ascPochhammer_succ_eval n)]
    exact ih.mul (differentiable_id.add (differentiable_const _))

private lemma norm_ascPochhammer_eval_ge_of_re_ge {z : ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hz : σ ≤ z.re) (n : ℕ) :
    (ascPochhammer ℝ n).eval σ ≤ ‖(ascPochhammer ℂ n).eval z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hstep : σ + (n : ℝ) ≤ ‖z + (n : ℂ)‖ :=
      (show σ + (n : ℝ) ≤ (z + (n : ℂ)).re by simp; linarith).trans (Complex.re_le_norm _)
    have hnn : 0 ≤ (ascPochhammer ℝ n).eval σ := by
      clear ih hstep; induction n with
      | zero => simp
      | succ m ihm => rw [ascPochhammer_succ_eval]; positivity
    exact mul_le_mul ih hstep (by positivity) (norm_nonneg _)

/-- Complex differentiability of `(u, v)`-parameterized `gaussHypergeomCont a u v (-1)` along any
holomorphic parameter curve `(u w, v w)` whenever `0 < (v w).re` on an open set `U`. -/
private lemma differentiableOn_gaussHypergeomCont_neg_one_comp (a : ℂ) {u v : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hu : DifferentiableOn ℂ u U) (hv : DifferentiableOn ℂ v U)
    (hre : ∀ w ∈ U, 0 < (v w).re) :
    DifferentiableOn ℂ (fun w : ℂ ↦ gaussHypergeomCont a (u w) (v w) (-1)) U := by
  intro w₀ hw₀
  have hcont_v := ((hv w₀ hw₀).differentiableAt (hU.mem_nhds hw₀)).continuousAt
  have hcont_u := ((hu w₀ hw₀).differentiableAt (hU.mem_nhds hw₀)).continuousAt
  set σ : ℝ := (v w₀).re / 2 with hσ_def
  have hσ_pos : 0 < σ := half_pos (hre w₀ hw₀)
  have hev_U : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ σ ≤ (v w).re ∧ ‖v w - u w‖ ≤ ‖v w₀ - u w₀‖ + 1 := by
    filter_upwards [hU.mem_nhds hw₀,
      (Complex.continuous_re.continuousAt.comp hcont_v).eventually
        (Ioi_mem_nhds (show σ < (v w₀).re by rw [hσ_def]; linarith [hre w₀ hw₀])),
      (continuous_norm.continuousAt.comp (hcont_v.sub hcont_u)).eventually
        (Iio_mem_nhds (show ‖v w₀ - u w₀‖ < ‖v w₀ - u w₀‖ + 1 by linarith))]
      with w hw1 hw2 hw3 using ⟨hw1, hw2.le, hw3.le⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_U
  set B : ℝ := ‖v w₀ - u w₀‖ + 1 with hB_def
  let F : ℕ → ℂ → ℂ := fun n w ↦
    ordinaryHypergeometricCoefficient a (v w - u w) (v w) n * ((1 / 2 : ℂ) ^ n)
  let M : ℕ → ℝ := fun n ↦
    ‖ordinaryHypergeometricCoefficient (‖a‖ : ℝ) B σ n‖ * (1 / 2 : ℝ) ^ n
  have hM_sum : Summable M := by
    have hmem : (1 / 2 : ℝ) ∈
        Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ ‖a‖ B σ).radius :=
      Metric.eball_subset_eball (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ ‖a‖ B σ)
        (by rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
              abs_of_pos (by norm_num)]; exact ENNReal.ofReal_lt_one.mpr (by norm_num))
    refine ((ordinaryHypergeometricSeries ℝ ‖a‖ B σ).summable_norm_apply hmem).congr fun n ↦ ?_
    rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball w₀ δ) := fun n w hw ↦ by
    have hw_info := hball w hw
    have hu_d := (hu w hw_info.1).differentiableAt (hU.mem_nhds hw_info.1)
    have hv_d := (hv w hw_info.1).differentiableAt (hU.mem_nhds hw_info.1)
    have hpoch_vu := DifferentiableAt.comp (g := fun y ↦ (ascPochhammer ℂ n).eval y)
      (f := fun z ↦ v z - u z) w (differentiable_ascPochhammer_eval n _) (hv_d.sub hu_d)
    have hpoch_v := DifferentiableAt.comp (g := fun y ↦ (ascPochhammer ℂ n).eval y) (f := v) w
      (differentiable_ascPochhammer_eval n _) hv_d
    have hpv_ne : (ascPochhammer ℂ n).eval (v w) ≠ 0 := norm_pos_iff.mp
      ((ascPochhammer_pos n σ hσ_pos).trans_le
        (norm_ascPochhammer_eval_ge_of_re_ge hσ_pos.le hw_info.2.1 n))
    dsimp only [F, ordinaryHypergeometricCoefficient]
    exact (((((differentiableAt_const _).mul hpoch_vu).mul
      (hpoch_v.inv hpv_ne)).mul (differentiableAt_const _))).differentiableWithinAt
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball w₀ δ → ‖F n w‖ ≤ M n := fun n w hw ↦ by
    have hw_info := hball w hw
    have ha_le := norm_ascPochhammer_eval_le a n
    have hB_pos : 0 < B := by rw [hB_def]; positivity
    have hvu_le : ‖(ascPochhammer ℂ n).eval (v w - u w)‖ ≤ (ascPochhammer ℝ n).eval B := by
      refine (norm_ascPochhammer_eval_le (v w - u w) n).trans ?_
      have hle_B : ‖v w - u w‖ ≤ B := hw_info.2.2
      clear hw hw_info ha_le; induction n with
      | zero => simp
      | succ m ihm =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        exact mul_le_mul ihm (by linarith) (by positivity) (ascPochhammer_pos m B hB_pos).le
    have hσn_pos : 0 < (ascPochhammer ℝ n).eval σ := ascPochhammer_pos n σ hσ_pos
    have hv_ge : (ascPochhammer ℝ n).eval σ ≤ ‖(ascPochhammer ℂ n).eval (v w)‖ :=
      norm_ascPochhammer_eval_ge_of_re_ge hσ_pos.le hw_info.2.1 n
    have hinv_le : ‖((ascPochhammer ℂ n).eval (v w))⁻¹‖ ≤ ((ascPochhammer ℝ n).eval σ)⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ hσn_pos hv_ge
    have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
    have hB_nn : 0 ≤ (ascPochhammer ℝ n).eval B := (ascPochhammer_pos n B hB_pos).le
    have ha_nn : 0 ≤ (ascPochhammer ℝ n).eval ‖a‖ := (norm_nonneg _).trans ha_le
    dsimp only [F, M, ordinaryHypergeometricCoefficient]
    simp only [norm_mul, norm_inv, Complex.norm_natCast, Real.norm_eq_abs, norm_pow, norm_div,
      norm_one, Complex.norm_ofNat, abs_of_pos hn_pos, abs_of_nonneg ha_nn,
      abs_of_nonneg hB_nn, abs_of_pos hσn_pos]; gcongr
  have htsum_diff := Complex.differentiableOn_tsum_of_summable_norm hM_sum hF_diff
    Metric.isOpen_ball hF_le
  have hd_inner : DifferentiableAt ℂ (fun z ↦ (2 : ℂ) ^ (-a) * ∑' n : ℕ, F n z) w₀ :=
    (differentiableAt_const _).mul ((htsum_diff w₀ (Metric.mem_ball_self hδ_pos)).differentiableAt
      (Metric.ball_mem_nhds w₀ hδ_pos))
  refine (hd_inner.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds w₀ hδ_pos] with z _
  rw [gaussHypergeomCont_neg_one, (hasSum_ordinaryHypergeometric a (v z - u z) (v z)
    (z := (1 / 2 : ℂ)) (by norm_num)).tsum_eq.symm]

/-- Complex differentiability of `c ↦ gaussHypergeomCont a b c (-1)` on `{c : ℂ | 0 < c.re}`. -/
theorem differentiableOn_gaussHypergeomCont_neg_one_param (a b : ℂ) :
    DifferentiableOn ℂ (fun c : ℂ ↦ gaussHypergeomCont a b c (-1)) {c : ℂ | 0 < c.re} :=
  differentiableOn_gaussHypergeomCont_neg_one_comp a
    (isOpen_lt continuous_const Complex.continuous_re) (differentiableOn_const b)
    differentiableOn_id fun _ hc ↦ hc

/-- Complex analyticity of `c ↦ gaussHypergeomCont a b c (-1)` on `{c : ℂ | 0 < c.re}`. -/
theorem analyticOnNhd_gaussHypergeomCont_neg_one_param (a b : ℂ) :
    AnalyticOnNhd ℂ (fun c : ℂ ↦ gaussHypergeomCont a b c (-1)) {c : ℂ | 0 < c.re} :=
  (differentiableOn_gaussHypergeomCont_neg_one_param a b).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_re)

/-- Complex differentiability of `b ↦ gaussHypergeomCont a b c (-1)` on `ℂ` whenever `0 < c.re`. -/
theorem differentiable_gaussHypergeomCont_neg_one_second_param (a : ℂ) {c : ℂ} (hc : 0 < c.re) :
    Differentiable ℂ (fun b : ℂ ↦ gaussHypergeomCont a b c (-1)) :=
  differentiableOn_univ.mp (differentiableOn_gaussHypergeomCont_neg_one_comp a isOpen_univ
    differentiableOn_id (differentiableOn_const c) fun _ _ ↦ hc)

/-- **Euler Beta integral representation for `gaussHypergeomCont` at `z = -1`**: for `a, b, c : ℂ`
with `0 < b.re` and `0 < (c - b).re`,
`gaussHypergeomCont a b c (-1) = Γ(c) / (Γ(b) * Γ(c - b)) *`
`∫ t in Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a)`. -/
theorem gaussHypergeomCont_neg_one_eq_gamma_mul_betaIntegral {a b c : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) :
    gaussHypergeomCont a b c (-1) =
      Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) *
        ∫ t in Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * ((1 + t : ℝ) : ℂ) ^ (-a) := by
  have hc_re : 0 < c.re := by linarith [Complex.sub_re c b]
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n h0 ↦ by
    have : c.re + (n : ℝ) = 0 := by simpa using congrArg Complex.re h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let F : ℝ → ℝ → ℂ := fun x t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * (1 - (t : ℂ) * (x : ℂ)) ^ (-a)
  let f : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (b - 1) * ((1 - t : ℝ) : ℂ) ^ (c - b - 1) * ((1 + t : ℝ) : ℂ) ^ (-a)
  set C_maj : ℝ := max 1 ((2 : ℝ) ^ (-a.re))
  let bound : ℝ → ℝ := fun t ↦ C_maj * (t ^ (b.re - 1) * (1 - t) ^ ((c - b).re - 1))
  have hbound_int : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hb, hcb⟩).const_mul C_maj
  have hF_meas : ∀ᶠ x : ℝ in 𝓝[>] (-1 : ℝ),
      AEStronglyMeasurable (F x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with x hx
    exact (Complex.integrableOn_eulerHypergeometricIntegrand (a := a)
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx.1, by linarith [hx.2]⟩)
      hb hcb).aestronglyMeasurable
  have hF_bound : ∀ᶠ x : ℝ in 𝓝[>] (-1 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F x t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt_gt1 : 1 < 1 - t * x := by nlinarith [ht.1, ht.2, hx.1, hx.2]
    have h1xt_lt2 : 1 - t * x < 2 := by nlinarith [ht.1, ht.2, hx.1, hx.2]
    have h1xt_pos : 0 < 1 - t * x := by linarith
    have hpow_le : (1 - t * x) ^ (-a.re) ≤ C_maj := by
      rcases le_or_gt (-a.re) 0 with hle | hgt
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h1xt_gt1.le hle).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow h1xt_pos.le h1xt_lt2.le hgt.le).trans (le_max_right _ _)
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
      Complex.norm_cpow_eq_rpow_re_of_pos h1t,
      show (1 : ℂ) - (t : ℂ) * (x : ℂ) = ((1 - t * x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h1xt_pos]
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re]
    have hprod_nn := mul_nonneg (Real.rpow_nonneg ht.1.le (b.re - 1))
      (Real.rpow_nonneg h1t.le ((c - b).re - 1))
    exact (mul_le_mul_of_nonneg_left hpow_le hprod_nn).trans_eq (mul_comm _ _)
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun x : ℝ ↦ F x t) (𝓝[>] (-1 : ℝ)) (𝓝 (f t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 - (t : ℂ) * (x : ℂ)) ^ (-a)) (-1 : ℝ) :=
      ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]; linarith [ht.1]))
    have hval : (1 - (t : ℂ) * ((-1 : ℝ) : ℂ)) ^ (-a) = ((1 + t : ℝ) : ℂ) ^ (-a) := by
      congr 1; push_cast; ring
    exact tendsto_const_nhds.mul (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hint_lim := (tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    hbound_int hF_lim).const_mul (Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)))
  have hev_eq : (fun x : ℝ ↦ ordinaryHypergeometric a b c (x : ℂ)) =ᶠ[𝓝[>] (-1 : ℝ)]
      fun x : ℝ ↦ Complex.Gamma c / (Complex.Gamma b * Complex.Gamma (c - b)) *
        ∫ t in Ioo (0 : ℝ) 1, F x t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with x hx
    exact Complex.ordinaryHypergeometric_eq_gamma_mul_betaIntegral
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hx.1, by linarith [hx.2]⟩) hb hcb
  exact tendsto_nhds_unique
    ((tendsto_ordinaryHypergeometric_nhdsGT_neg_one hc_ne).congr' hev_eq) hint_lim

/-- **Real Euler Beta integral representation for `realGaussHypergeomCont` at `x = -1`**:
for real `a, b, c` with `0 < b` and `b < c`,
`realGaussHypergeomCont a b c (-1) = Γ(c) / (Γ(b) * Γ(c - b)) *`
`∫ t in Ioo 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a)`. -/
theorem realGaussHypergeomCont_neg_one_eq_euler_integral (a : ℝ) {b c : ℝ}
    (hb : 0 < b) (hbc : b < c) :
    realGaussHypergeomCont a b c (-1) =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a) := by
  have hC := gaussHypergeomCont_neg_one_eq_gamma_mul_betaIntegral (a := (a : ℂ))
    (b := (b : ℂ)) (c := (c : ℂ)) (by simpa using hb) (by simpa using sub_pos.mpr hbc)
  rw [← ofReal_realGaussHypergeomCont_neg_one a b c] at hC
  have hcast_int : (∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ ((b : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - (b : ℂ) - 1) *
          ((1 + t : ℝ) : ℂ) ^ (-(a : ℂ))) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a) : ℝ) : ℂ) := by
    calc (∫ t in Ioo (0 : ℝ) 1,
            (t : ℂ) ^ ((b : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((c : ℂ) - (b : ℂ) - 1) *
              ((1 + t : ℝ) : ℂ) ^ (-(a : ℂ)))
        = ∫ t in Ioo (0 : ℝ) 1,
            ((t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
            Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le), Complex.ofReal_cpow (by linarith [ht.1])]
          push_cast; rfl
      _ = _ := integral_ofReal
  rw [hcast_int, show (c : ℂ) - (b : ℂ) = ((c - b : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hC
  exact Complex.ofReal_injective (by simpa using hC)

private lemma real_beta_integral_eq_gamma_div {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) =
      Real.Gamma b * Real.Gamma (c - b) / Real.Gamma c := by
  have h := realGaussHypergeomCont_neg_one_eq_euler_integral 0 hb hbc
  have h0 : realGaussHypergeomCont 0 b c (-1) = 1 := by
    rw [realGaussHypergeomCont_neg_one]
    simp [ordinaryHypergeometric_eq_tsum, ascPochhammer_eval_zero]
  rw [h0] at h; simp only [neg_zero, Real.rpow_zero, mul_one] at h
  have hGb := (Real.Gamma_pos_of_pos hb).ne'
  have hGcb := (Real.Gamma_pos_of_pos (sub_pos.mpr hbc)).ne'
  have hGc := (Real.Gamma_pos_of_pos (hb.trans hbc)).ne'
  field_simp [hGb, hGcb, hGc] at h ⊢; linarith

private lemma integrableOn_real_euler_neg_one (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a))
      (Ioo (0 : ℝ) 1) volume := by
  have hbi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hb, sub_pos.mpr hbc⟩)
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-a)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_of_forall_continuousAt fun t ht ↦
      ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by linarith [ht.1]))
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hbi.mul_continuousOn hcont)

/-- Strict positivity `0 < realGaussHypergeomCont a b c (-1)` for any real `a` when
`0 < b` and `b < c`. -/
theorem realGaussHypergeomCont_neg_one_pos (a : ℝ) {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    0 < realGaussHypergeomCont a b c (-1) := by
  rw [realGaussHypergeomCont_neg_one_eq_euler_integral a hb hbc]
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hc : 0 < c := hb.trans hbc
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos hc)
    (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))) ?_
  set m : ℝ := min 1 ((2 : ℝ) ^ (-a))
  have hm_pos : 0 < m := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _)
  have hbeta_int := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hb, hcb⟩
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1, m * (t ^ (b - 1) * (1 - t) ^ (c - b - 1)) ≤
      t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 + t) ^ (-a) := fun t ht ↦ by
    have hm_le : m ≤ (1 + t) ^ (-a) := by
      rcases le_or_gt (-a) 0 with hle_a | hgt_a
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith [ht.2]) hle_a)
      · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [ht.1]) hgt_a.le)
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hm_le
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)))
  have hint_pos : 0 < ∫ t in Ioo (0 : ℝ) 1, m * (t ^ (b - 1) * (1 - t) ^ (c - b - 1)) := by
    rw [integral_const_mul, real_beta_integral_eq_gamma_div hb hbc]
    exact mul_pos hm_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))
      (Real.Gamma_pos_of_pos hc))
  exact hint_pos.trans_le (setIntegral_mono_on (hbeta_int.const_mul m)
    (integrableOn_real_euler_neg_one a hb hbc) measurableSet_Ioo hle)

/-- Upper bound `realGaussHypergeomCont a b c (-1) ≤ 1` when `0 ≤ a`, `0 < b`, and `b < c`. -/
theorem realGaussHypergeomCont_neg_one_le_one_of_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hbc : b < c) :
    realGaussHypergeomCont a b c (-1) ≤ 1 := by
  rw [realGaussHypergeomCont_neg_one_eq_euler_integral a hb hbc]
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hGb := Real.Gamma_pos_of_pos hb; have hGcb := Real.Gamma_pos_of_pos hcb
  have hGc := Real.Gamma_pos_of_pos (hb.trans hbc)
  have hmono := setIntegral_mono_on (integrableOn_real_euler_neg_one a hb hbc)
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hb, hcb⟩) measurableSet_Ioo fun t ht ↦
      mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (neg_nonpos.mpr ha))
  refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
  rw [real_beta_integral_eq_gamma_div hb hbc]; field_simp [hGb.ne', hGcb.ne', hGc.ne']

/-- Lower bound `1 ≤ realGaussHypergeomCont a b c (-1)` when `a ≤ 0`, `0 < b`, and `b < c`. -/
theorem one_le_realGaussHypergeomCont_neg_one_of_nonpos {a b c : ℝ}
    (ha : a ≤ 0) (hb : 0 < b) (hbc : b < c) :
    1 ≤ realGaussHypergeomCont a b c (-1) := by
  rw [realGaussHypergeomCont_neg_one_eq_euler_integral a hb hbc]
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hGb := Real.Gamma_pos_of_pos hb; have hGcb := Real.Gamma_pos_of_pos hcb
  have hGc := Real.Gamma_pos_of_pos (hb.trans hbc)
  have hmono := setIntegral_mono_on ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff).mpr ⟨hb, hcb⟩)
    (integrableOn_real_euler_neg_one a hb hbc) measurableSet_Ioo fun t ht ↦
      le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
        (Real.one_le_rpow (by linarith [ht.1]) (neg_nonneg.mpr ha))
  refine (?_ : 1 = Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
    ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1)).trans_le
    (mul_le_mul_of_nonneg_left hmono (by positivity))
  rw [real_beta_integral_eq_gamma_div hb hbc]; field_simp [hGb.ne', hGcb.ne', hGc.ne']

/-! ### 2. Clausen's Hypergeometric Function `${}_3F_2` and Squaring Identity -/

/-- Clausen's hypergeometric series `${}_3F_2(a_1, a_2, a_3; b_1, b_2; z)` evaluated via
`Hypergeometric.generalized`. -/
noncomputable def clausenHypergeom {K : Type*} [Field K] [TopologicalSpace K]
    (a₁ a₂ a₃ b₁ b₂ z : K) : K :=
  Hypergeometric.generalized ![a₁, a₂, a₃] ![b₁, b₂] z

/-- Definitional expansion of `clausenHypergeom`. -/
theorem clausenHypergeom_def {K : Type*} [Field K] [TopologicalSpace K]
    (a₁ a₂ a₃ b₁ b₂ z : K) :
    clausenHypergeom a₁ a₂ a₃ b₁ b₂ z =
      Hypergeometric.generalized ![a₁, a₂, a₃] ![b₁, b₂] z := rfl

/-- Real specialization of `clausenHypergeom`. -/
noncomputable def realClausenHypergeom (a₁ a₂ a₃ b₁ b₂ x : ℝ) : ℝ :=
  clausenHypergeom a₁ a₂ a₃ b₁ b₂ x

/-- Definitional expansion of `realClausenHypergeom`. -/
theorem realClausenHypergeom_def (a₁ a₂ a₃ b₁ b₂ x : ℝ) :
    realClausenHypergeom a₁ a₂ a₃ b₁ b₂ x = clausenHypergeom a₁ a₂ a₃ b₁ b₂ x := rfl

/-- Series expansion of `clausenHypergeom` in terms of rising Pochhammer symbols. -/
theorem clausenHypergeom_eq_tsum {K : Type*} [Field K] [TopologicalSpace K]
    (a₁ a₂ a₃ b₁ b₂ z : K) :
    clausenHypergeom a₁ a₂ a₃ b₁ b₂ z =
      ∑' n : ℕ, ((ascPochhammer K n).eval a₁ * (ascPochhammer K n).eval a₂ *
        (ascPochhammer K n).eval a₃) / ((ascPochhammer K n).eval b₁ *
        (ascPochhammer K n).eval b₂ * (n ! : K)) * z ^ n := by
  rw [clausenHypergeom_def, Hypergeometric.generalized_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- Casting compatibility of `realClausenHypergeom` into `ℂ`. -/
theorem ofReal_realClausenHypergeom (a₁ a₂ a₃ b₁ b₂ x : ℝ) :
    ((realClausenHypergeom a₁ a₂ a₃ b₁ b₂ x : ℝ) : ℂ) =
      clausenHypergeom (a₁ : ℂ) (a₂ : ℂ) (a₃ : ℂ) (b₁ : ℂ) (b₂ : ℂ) (x : ℂ) := by
  rw [realClausenHypergeom_def, clausenHypergeom_eq_tsum, clausenHypergeom_eq_tsum,
    Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpoch : ∀ r : ℝ, (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (r : ℂ) := by
    induction n with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      simp only [ascPochhammer_succ_eval, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_natCast, ih]
  push_cast
  rw [hpoch a₁, hpoch a₂, hpoch a₃, hpoch b₁, hpoch b₂]

/-- Parameter cancellation from `${}_4F_3` to `${}_3F_2`: when `(c)_k ≠ 0` for all `k : ℕ`,
`${}_4F_3(c, a_1, a_2, a_3; c, b_1, b_2; z) = {}_3F_2(a_1, a_2, a_3; b_1, b_2; z)`. -/
theorem clausenHypergeom_eq_generalized_four_three {K : Type*} [Field K] [TopologicalSpace K]
    {c : K} (a₁ a₂ a₃ b₁ b₂ z : K) (hc : ∀ k : ℕ, (ascPochhammer K k).eval c ≠ 0) :
    Hypergeometric.generalized ![c, a₁, a₂, a₃] ![c, b₁, b₂] z =
      clausenHypergeom a₁ a₂ a₃ b₁ b₂ z := by
  rw [Hypergeometric.generalized_def, clausenHypergeom_def, Hypergeometric.generalized_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  field_simp [hc n]

private lemma clausen_coeff_ratio_tendsto_zero (a₁ a₂ a₃ b₁ b₂ : ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) :
    ∃ (N : ℕ) (r : ℝ), r < 1 ∧ 0 < r ∧ ∀ n ≥ N,
      ‖((ascPochhammer ℂ (n + 1)).eval a₁ * (ascPochhammer ℂ (n + 1)).eval a₂ *
        (ascPochhammer ℂ (n + 1)).eval a₃) / ((ascPochhammer ℂ (n + 1)).eval b₁ *
        (ascPochhammer ℂ (n + 1)).eval b₂ * ((n + 1)! : ℂ)) * z ^ (n + 1)‖ ≤
      r * ‖((ascPochhammer ℂ n).eval a₁ * (ascPochhammer ℂ n).eval a₂ *
        (ascPochhammer ℂ n).eval a₃) / ((ascPochhammer ℂ n).eval b₁ *
        (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨1, 1 / 2, by norm_num, by norm_num, fun n hn ↦ ?_⟩
    simp [Nat.ne_of_gt hn]
  · set q : ℝ := (‖z‖ + 1) / 2 with hq_def
    have hqz : ‖z‖ < q := by rw [hq_def]; linarith
    have hq1 : q < 1 := by rw [hq_def]; linarith
    have hq0 : 0 < q := (norm_pos_iff.mpr hz0).trans hqz
    have hlim : Tendsto (fun n : ℕ ↦
        ‖(a₁ + n) * (a₂ + n) * (a₃ + n) / ((b₁ + n) * (b₂ + n) * (n + 1))‖ * ‖z‖)
        atTop (𝓝 ‖z‖) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [norm_inv, Complex.norm_natCast] using h
      have hdiv : ∀ c : ℂ, Tendsto (fun n : ℕ ↦ c / (n : ℂ) + 1) atTop (𝓝 1) := fun c ↦ by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hinv).add tendsto_const_nhds
      have hden : Tendsto (fun n : ℕ ↦ (1 : ℂ) + 1 / (n : ℂ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hinv
      have h1 : Tendsto (fun n : ℕ ↦ (a₁ / (n : ℂ) + 1) * (a₂ / (n : ℂ) + 1) *
          (a₃ / (n : ℂ) + 1) / ((b₁ / (n : ℂ) + 1) * (b₂ / (n : ℂ) + 1) *
          (1 + 1 / (n : ℂ)))) atTop (𝓝 1) := by
        have h := (((hdiv a₁).mul (hdiv a₂)).mul (hdiv a₃)).div
          (((hdiv b₁).mul (hdiv b₂)).mul hden) (by norm_num)
        refine h.congr (fun n ↦ ?_) |>.trans ?_
        · simp [Pi.div_apply]
        · norm_num
      have hev : (fun n : ℕ ↦ ‖(a₁ + n) * (a₂ + n) * (a₃ + n) /
          ((b₁ + n) * (b₂ + n) * (n + 1))‖ * ‖z‖) =ᶠ[atTop]
          fun n : ℕ ↦ ‖(a₁ / (n : ℂ) + 1) * (a₂ / (n : ℂ) + 1) * (a₃ / (n : ℂ) + 1) /
          ((b₁ / (n : ℂ) + 1) * (b₂ / (n : ℂ) + 1) * (1 + 1 / (n : ℂ)))‖ * ‖z‖ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        congr 2; field_simp [hn0]
      have hnorm : Tendsto (fun n : ℕ ↦ ‖(a₁ / (n : ℂ) + 1) * (a₂ / (n : ℂ) + 1) *
          (a₃ / (n : ℂ) + 1) / ((b₁ / (n : ℂ) + 1) * (b₂ / (n : ℂ) + 1) *
          (1 + 1 / (n : ℂ)))‖ * ‖z‖) atTop (𝓝 (‖(1 : ℂ)‖ * ‖z‖)) :=
        (h1.norm).mul tendsto_const_nhds
      rw [norm_one, one_mul] at hnorm
      exact hnorm.congr' hev.symm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hqz))
    refine ⟨N, q, hq1, hq0, fun n hn ↦ ?_⟩
    have hle := (hN n hn).le
    have hrec : ((ascPochhammer ℂ (n + 1)).eval a₁ * (ascPochhammer ℂ (n + 1)).eval a₂ *
        (ascPochhammer ℂ (n + 1)).eval a₃) / ((ascPochhammer ℂ (n + 1)).eval b₁ *
        (ascPochhammer ℂ (n + 1)).eval b₂ * ((n + 1)! : ℂ)) * z ^ (n + 1) =
        ((a₁ + n) * (a₂ + n) * (a₃ + n) / ((b₁ + n) * (b₂ + n) * (n + 1))) * z *
        (((ascPochhammer ℂ n).eval a₁ * (ascPochhammer ℂ n).eval a₂ *
        (ascPochhammer ℂ n).eval a₃) / ((ascPochhammer ℂ n).eval b₁ *
        (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n) := by
      simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      have hbn₁ : (ascPochhammer ℂ n).eval b₁ ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
        exact hb₁ k (by linear_combination hk)
      have hbn₂ : (ascPochhammer ℂ n).eval b₂ ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
        exact hb₂ k (by linear_combination hk)
      have hb₁_n : b₁ + n ≠ 0 := hb₁ n
      have hb₂_n : b₂ + n ≠ 0 := hb₂ n
      have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hbn₁, hbn₂, hb₁_n, hb₂_n, hn_fac, hn1]
    rw [hrec, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Unit-disc convergence of Clausen's `${}_3F_2` series (norm summability). -/
theorem summable_norm_clausenHypergeom {a₁ a₂ a₃ b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖((ascPochhammer ℂ n).eval a₁ * (ascPochhammer ℂ n).eval a₂ *
      (ascPochhammer ℂ n).eval a₃) / ((ascPochhammer ℂ n).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n‖) := by
  obtain ⟨N, r, hr1, hr0, hstep⟩ := clausen_coeff_ratio_tendsto_zero a₁ a₂ a₃ b₁ b₂ hz hb₁ hb₂
  let u : ℕ → ℝ := fun n ↦ ‖((ascPochhammer ℂ n).eval a₁ * (ascPochhammer ℂ n).eval a₂ *
    (ascPochhammer ℂ n).eval a₃) / ((ascPochhammer ℂ n).eval b₁ *
    (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n‖
  have hgeom : Summable (fun k : ℕ ↦ u N * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left (u N)
  have htail : Summable (fun k : ℕ ↦ u (N + k)) := by
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, pow_succ]
      calc u (N + k + 1) ≤ r * u (N + k) := hstep (N + k) (by omega)
        _ ≤ r * (u N * r ^ k) := mul_le_mul_of_nonneg_left ih hr0.le
        _ = u N * (r ^ k * r) := by ring
  rw [← summable_nat_add_iff N]
  exact htail.congr fun k ↦ by dsimp only [u]; rw [Nat.add_comm N k]

/-- Unit-disc `HasSum` representation of `clausenHypergeom`. -/
theorem hasSum_clausenHypergeom {a₁ a₂ a₃ b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℂ n).eval a₁ * (ascPochhammer ℂ n).eval a₂ *
      (ascPochhammer ℂ n).eval a₃) / ((ascPochhammer ℂ n).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n)
      (clausenHypergeom a₁ a₂ a₃ b₁ b₂ z) := by
  rw [clausenHypergeom_eq_tsum]
  exact (summable_norm_clausenHypergeom hb₁ hb₂ hz).of_norm.hasSum

/-- Complex analyticity of `z ↦ clausenHypergeom a₁ a₂ a₃ b₁ b₂ z` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_clausenHypergeom_ball {a₁ a₂ a₃ b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) :
    AnalyticOnNhd ℂ (clausenHypergeom a₁ a₂ a₃ b₁ b₂) (Metric.ball 0 1) := by
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) Metric.isOpen_ball
  have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set R : ℝ := (‖z₀‖ + 1) / 2 with hR_def
  have hR_lt : R < 1 := by rw [hR_def]; linarith
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hR_pos : 0 < R := (norm_nonneg z₀).trans_lt hz₀R
  let F : ℕ → ℂ → ℂ := fun n z ↦ ((ascPochhammer ℂ n).eval a₁ *
    (ascPochhammer ℂ n).eval a₂ * (ascPochhammer ℂ n).eval a₃) /
    ((ascPochhammer ℂ n).eval b₁ * (ascPochhammer ℂ n).eval b₂ * (n ! : ℂ)) * z ^ n
  let M : ℕ → ℝ := fun n ↦ ‖F n (R : ℂ)‖
  have hM_sum : Summable M := summable_norm_clausenHypergeom hb₁ hb₂
    (by rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; exact hR_lt)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball 0 R) := fun n ↦
    ((differentiable_id.pow n).const_mul _).differentiableOn
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → ‖F n w‖ ≤ M n := fun n w hw ↦ by
    have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    dsimp only [M, F]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    gcongr
  have hdiff :=
    Complex.differentiableOn_tsum_of_summable_norm hM_sum hF_diff Metric.isOpen_ball hF_le
  have hfun : (fun z ↦ ∑' n : ℕ, F n z) = clausenHypergeom a₁ a₂ a₃ b₁ b₂ :=
    funext fun z ↦ (clausenHypergeom_eq_tsum a₁ a₂ a₃ b₁ b₂ z).symm
  rw [hfun] at hdiff
  exact ((hdiff z₀ (mem_ball_zero_iff.mpr hz₀R)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀R))).differentiableWithinAt

private lemma taylorCoeffZero_deriv_eq (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (deriv f) n = (n + 1 : ℂ) * Complex.taylorCoeffZero f (n + 1) := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma taylorCoeffZero_iteratedDeriv_two_eq (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (iteratedDeriv 2 f) n =
      (n + 2 : ℂ) * (n + 1 : ℂ) * Complex.taylorCoeffZero f (n + 2) := by
  have h : iteratedDeriv 2 f = deriv (deriv f) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h, taylorCoeffZero_deriv_eq, taylorCoeffZero_deriv_eq]
  push_cast; ring

private lemma taylorCoeffZero_iteratedDeriv_three_eq (f : ℂ → ℂ) (n : ℕ) :
    Complex.taylorCoeffZero (iteratedDeriv 3 f) n =
      (n + 3 : ℂ) * (n + 2 : ℂ) * (n + 1 : ℂ) * Complex.taylorCoeffZero f (n + 3) := by
  have h : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) := by
    ext t; rw [iteratedDeriv_succ]
  rw [h, taylorCoeffZero_deriv_eq, taylorCoeffZero_iteratedDeriv_two_eq]
  push_cast; ring

private lemma hasSum_deriv_ordinaryHypergeometric (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * ordinaryHypergeometricCoefficient a b c (n + 1)) *
        z ^ n) (deriv (ordinaryHypergeometric a b c) z) := by
  have hana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c
  have hcoeff : ∀ n : ℕ, Complex.taylorCoeffZero (ordinaryHypergeometric a b c) n =
      ordinaryHypergeometricCoefficient a b c n := fun n ↦
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hu ↦
      hasSum_ordinaryHypergeometric a b c (mem_ball_zero_iff.mp hu)) n
  refine (Complex.hasSum_taylorCoeffZero_mul_pow (hana.deriv.differentiableOn)
    (mem_ball_zero_iff.mpr hz)).congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_deriv_eq, hcoeff]

private lemma hasSum_shift_nat {f : ℕ → ℂ} {s : ℂ} (k : ℕ) (h : HasSum f s) :
    HasSum (fun m : ℕ ↦ if m < k then 0 else f (m - k)) s := by
  refine (hasSum_nat_add_iff' k).mp ?_
  have hzero : ∑ i ∈ Finset.range k, (if i < k then (0 : ℂ) else f (i - k)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [Finset.mem_range.mp hi]
  rw [hzero, sub_zero]
  exact h.congr_fun fun n ↦ by
    have hn : ¬(n + k < k) := by omega
    simp [hn]

private lemma gauss_ode_ordinaryHypergeometric (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * iteratedDeriv 2 (ordinaryHypergeometric a b c) z +
      (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c) z -
      a * b * ordinaryHypergeometric a b c z = 0 := by
  let coeff := ordinaryHypergeometricCoefficient a b c
  have hrec : ∀ n : ℕ, ((n + 1 : ℂ) * ((n : ℂ) + c) * coeff (n + 1)) =
      (a + n) * (b + n) * coeff n := fun n ↦ by
    have hcn : (ascPochhammer ℂ n).eval c ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      exact hc k (by linear_combination hk)
    have hcn1 : c + n ≠ 0 := hc n
    have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [coeff, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hcn, hcn1, hn_fac, hn1]; ring
  have hhas0 : HasSum (fun n : ℕ ↦ coeff n * z ^ n) (ordinaryHypergeometric a b c z) :=
    hasSum_ordinaryHypergeometric a b c hz
  have hhas1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * coeff (n + 1)) * z ^ n)
      (deriv (ordinaryHypergeometric a b c) z) :=
    hasSum_deriv_ordinaryHypergeometric a b c hz
  have hhas2 : HasSum (fun n : ℕ ↦ ((n + 2 : ℂ) * (n + 1 : ℂ) * coeff (n + 2)) * z ^ n)
      (iteratedDeriv 2 (ordinaryHypergeometric a b c) z) := by
    have hana := TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c
    have hcoeff : ∀ n : ℕ, Complex.taylorCoeffZero (ordinaryHypergeometric a b c) n = coeff n :=
      fun n ↦ Complex.taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hu ↦
        hasSum_ordinaryHypergeometric a b c (mem_ball_zero_iff.mp hu)) n
    have hd2 : HasSum (fun n : ℕ ↦
        Complex.taylorCoeffZero (deriv (deriv (ordinaryHypergeometric a b c))) n * z ^ n)
        (deriv (deriv (ordinaryHypergeometric a b c)) z) :=
      Complex.hasSum_taylorCoeffZero_mul_pow (hana.deriv.deriv.differentiableOn)
        (mem_ball_zero_iff.mpr hz)
    rw [show deriv (deriv (ordinaryHypergeometric a b c)) =
        iteratedDeriv 2 (ordinaryHypergeometric a b c) from by
      ext u; rw [iteratedDeriv_succ, iteratedDeriv_one]] at hd2
    refine hd2.congr_fun fun n ↦ ?_
    rw [taylorCoeffZero_iteratedDeriv_two_eq, hcoeff (n + 2)]
  have hs_z2 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * (n : ℂ) * coeff (n + 1)) * z ^ n)
      (z * iteratedDeriv 2 (ordinaryHypergeometric a b c) z) := by
    refine (hasSum_shift_nat 1 (hhas2.mul_left z)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k => simp [Nat.cast_add, pow_succ]; ring
  have hs_z2_sq : HasSum (fun n : ℕ ↦ ((n : ℂ) * (n - 1 : ℂ) * coeff n) * z ^ n)
      (z ^ 2 * iteratedDeriv 2 (ordinaryHypergeometric a b c) z) := by
    refine (hasSum_shift_nat 2 (hhas2.mul_left (z ^ 2))).congr_fun fun n ↦ ?_
    rcases n with _ | _ | k
    · simp
    · simp
    · simp [Nat.cast_add, pow_add, pow_two]; ring
  have hs_z1 : HasSum (fun n : ℕ ↦ ((n : ℂ) * coeff n) * z ^ n)
      (z * deriv (ordinaryHypergeometric a b c) z) := by
    refine (hasSum_shift_nat 1 (hhas1.mul_left z)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k => simp [Nat.cast_add, pow_succ]; ring
  have hcomb : HasSum (fun n : ℕ ↦
      (((n + 1 : ℂ) * ((n : ℂ) + c) * coeff (n + 1)) -
        ((a + n) * (b + n) * coeff n)) * z ^ n)
      (z * (1 - z) * iteratedDeriv 2 (ordinaryHypergeometric a b c) z +
        (c - (a + b + 1) * z) * deriv (ordinaryHypergeometric a b c) z -
        a * b * ordinaryHypergeometric a b c z) := by
    have hsum := (((hs_z2.sub hs_z2_sq).add ((hhas1.mul_left c).sub
      (hs_z1.mul_left (a + b + 1)))).sub (hhas0.mul_left (a * b)))
    convert hsum using 1
    · ext n; ring
    · ring
  have heq : (fun n : ℕ ↦ (((n + 1 : ℂ) * ((n : ℂ) + c) * coeff (n + 1)) -
      ((a + n) * (b + n) * coeff n)) * z ^ n) = fun _ : ℕ ↦ (0 : ℂ) := by
    ext n; rw [hrec n, sub_self, zero_mul]
  rw [heq] at hcomb
  exact hcomb.unique hasSum_zero

/-- **Clausen's squaring identity**: for all `a, b : ℂ` and `z : ℂ` with `‖z‖ < 1`
(assuming non-pole lower parameters `a + b + 1 / 2 + n ≠ 0` and `2 * a + 2 * b + n ≠ 0` for
all `n : ℕ`),
`({}_2F_1(a, b; a + b + 1 / 2; z)) ^ 2 = {}_3F_2(2a, 2b, a + b; 2a + 2b, a + b + 1 / 2; z)`. -/
theorem ordinaryHypergeometric_sq_eq_clausenHypergeom (a b : ℂ)
    (hc : ∀ n : ℕ, a + b + 1 / 2 + n ≠ 0) (h2ab : ∀ n : ℕ, 2 * a + 2 * b + n ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (ordinaryHypergeometric a b (a + b + 1 / 2) z) ^ 2 =
      clausenHypergeom (2 * a) (2 * b) (a + b) (2 * a + 2 * b) (a + b + 1 / 2) z := by
  set c : ℂ := a + b + 1 / 2 with hc_def
  let y : ℂ → ℂ := ordinaryHypergeometric a b c
  let w : ℂ → ℂ := fun u ↦ (y u) ^ 2
  have hana_y : AnalyticOnNhd ℂ y (Metric.ball 0 1) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c
  have hana_w : AnalyticOnNhd ℂ w (Metric.ball 0 1) := hana_y.pow 2
  have hana_dy : AnalyticOnNhd ℂ (deriv y) (Metric.ball 0 1) := hana_y.deriv
  have hana_d2y : AnalyticOnNhd ℂ (iteratedDeriv 2 y) (Metric.ball 0 1) :=
    hana_dy.deriv.congr Metric.isOpen_ball (fun t _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one])
  have hd_y : ∀ u ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ y u :=
    fun u hu ↦ (hana_y u hu).differentiableAt
  have hd_y1 : ∀ u ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ (deriv y) u :=
    fun u hu ↦ (hana_dy u hu).differentiableAt
  have hd_y2 : ∀ u ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ (iteratedDeriv 2 y) u :=
    fun u hu ↦ (hana_d2y u hu).differentiableAt
  have hode0 : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      u * (1 - u) * iteratedDeriv 2 y u + (c - (a + b + 1) * u) * deriv y u - a * b * y u = 0 :=
    fun u hu ↦ gauss_ode_ordinaryHypergeometric a b hc (mem_ball_zero_iff.mp hu)
  have hode1 : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      u * (1 - u) * iteratedDeriv 3 y u +
        (1 - 2 * u + c - (a + b + 1) * u) * iteratedDeriv 2 y u -
        (a + b + 1 + a * b) * deriv y u = 0 := fun u hu ↦ by
    have hev : (fun t ↦ t * (1 - t) * iteratedDeriv 2 y t + (c - (a + b + 1) * t) * deriv y t -
        a * b * y t) =ᶠ[𝓝 u] fun _ ↦ (0 : ℂ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun t ht ↦ hode0 t ht
    have hderiv_zero : deriv (fun t ↦ t * (1 - t) * iteratedDeriv 2 y t +
        (c - (a + b + 1) * t) * deriv y t - a * b * y t) u = 0 := by
      rw [hev.deriv_eq, deriv_const]
    have h1 : HasDerivAt (fun t : ℂ ↦ t * (1 - t)) (1 - 2 * u) u := by
      have h := (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id u))
      exact h.congr_deriv (by change (1 : ℂ) * (1 - u) + u * (0 - 1) = 1 - 2 * u; ring)
    have h2 : HasDerivAt (iteratedDeriv 2 y) (iteratedDeriv 3 y u) u := by
      rw [show iteratedDeriv 3 y u = deriv (iteratedDeriv 2 y) u from by
        rw [iteratedDeriv_succ (n := 2) (f := y)]]
      exact (hd_y2 u hu).hasDerivAt
    have h3 : HasDerivAt (fun t : ℂ ↦ c - (a + b + 1) * t) (-(a + b + 1)) u := by
      have h := (hasDerivAt_const u c).sub ((hasDerivAt_const u (a + b + 1)).mul (hasDerivAt_id u))
      exact h.congr_deriv (by change 0 - (0 * u + (a + b + 1) * 1) = -(a + b + 1); ring)
    have h4 : HasDerivAt (deriv y) (iteratedDeriv 2 y u) u := by
      rw [show iteratedDeriv 2 y u = deriv (deriv y) u from by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hd_y1 u hu).hasDerivAt
    have h5 : HasDerivAt (fun t ↦ a * b * y t) (a * b * deriv y u) u := by
      have h := (hasDerivAt_const u (a * b)).mul (hd_y u hu).hasDerivAt
      exact h.congr_deriv (by ring)
    have hdL : HasDerivAt (fun t ↦ t * (1 - t) * iteratedDeriv 2 y t +
        (c - (a + b + 1) * t) * deriv y t - a * b * y t)
        (((1 - 2 * u) * iteratedDeriv 2 y u + u * (1 - u) * iteratedDeriv 3 y u) +
          (-(a + b + 1) * deriv y u + (c - (a + b + 1) * u) * iteratedDeriv 2 y u) -
          a * b * deriv y u) u :=
      ((h1.mul h2).add (h3.mul h4)).sub h5
    rw [hdL.deriv] at hderiv_zero
    linear_combination hderiv_zero
  have hw_deriv1 : ∀ u ∈ Metric.ball (0 : ℂ) 1, deriv w u = 2 * y u * deriv y u := fun u hu ↦ by
    have h : HasDerivAt (fun t ↦ y t ^ 2) (2 * y u * deriv y u) u :=
      ((hd_y u hu).hasDerivAt.pow 2).congr_deriv (by ring)
    exact h.deriv
  have hw_deriv2 : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv 2 w u = 2 * (deriv y u) ^ 2 + 2 * y u * iteratedDeriv 2 y u := fun u hu ↦ by
    have hev : deriv w =ᶠ[𝓝 u] fun t ↦ 2 * y t * deriv y t :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun t ht ↦ hw_deriv1 t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have h4 : HasDerivAt (deriv y) (iteratedDeriv 2 y u) u := by
      rw [show iteratedDeriv 2 y u = deriv (deriv y) u from by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (hd_y1 u hu).hasDerivAt
    have h2y : HasDerivAt (fun t ↦ 2 * y t) (2 * deriv y u) u :=
      ((hasDerivAt_const u (2 : ℂ)).mul (hd_y u hu).hasDerivAt).congr_deriv (by ring)
    exact ((h2y.mul h4).congr_deriv (by ring)).deriv
  have hw_deriv3 : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv 3 w u = 6 * deriv y u * iteratedDeriv 2 y u + 2 * y u * iteratedDeriv 3 y u :=
    fun u hu ↦ by
      have hev : iteratedDeriv 2 w =ᶠ[𝓝 u] fun t ↦
          2 * (deriv y t) ^ 2 + 2 * y t * iteratedDeriv 2 y t :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun t ht ↦ hw_deriv2 t ht
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have h4 : HasDerivAt (deriv y) (iteratedDeriv 2 y u) u := by
        rw [show iteratedDeriv 2 y u = deriv (deriv y) u from by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact (hd_y1 u hu).hasDerivAt
      have h5 : HasDerivAt (iteratedDeriv 2 y) (iteratedDeriv 3 y u) u := by
        rw [show iteratedDeriv 3 y u = deriv (iteratedDeriv 2 y) u from by
          rw [iteratedDeriv_succ (n := 2) (f := y)]]
        exact (hd_y2 u hu).hasDerivAt
      have h2y : HasDerivAt (fun t ↦ 2 * y t) (2 * deriv y u) u :=
        ((hasDerivAt_const u (2 : ℂ)).mul (hd_y u hu).hasDerivAt).congr_deriv (by ring)
      have h2dy2 : HasDerivAt (fun t ↦ 2 * deriv y t ^ 2)
          (4 * deriv y u * iteratedDeriv 2 y u) u :=
        ((hasDerivAt_const u (2 : ℂ)).mul (h4.pow 2)).congr_deriv (by ring)
      exact ((h2dy2.add (h2y.mul h5)).congr_deriv (by ring)).deriv
  let coeff_w := Complex.taylorCoeffZero w
  have hhas_w : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ coeff_w n * u ^ n) (w u) :=
    fun u hu ↦ Complex.hasSum_taylorCoeffZero_mul_pow hana_w.differentiableOn hu
  have hw_ode : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      (u * deriv w u + 3 * u ^ 2 * iteratedDeriv 2 w u + u ^ 3 * iteratedDeriv 3 w u) +
        ((2 * (a + b) - 1) + (a + b - 1 / 2)) *
          (u * deriv w u + u ^ 2 * iteratedDeriv 2 w u) +
        (2 * (a + b) - 1) * (a + b - 1 / 2) * (u * deriv w u) -
        u * ((u * deriv w u + 3 * u ^ 2 * iteratedDeriv 2 w u + u ^ 3 * iteratedDeriv 3 w u) +
          (2 * a + 2 * b + (a + b)) * (u * deriv w u + u ^ 2 * iteratedDeriv 2 w u) +
          (4 * a * b + 2 * a * (a + b) + 2 * b * (a + b)) * (u * deriv w u) +
          (4 * a * b * (a + b)) * w u) = 0 := fun u hu ↦ by
    rw [hw_deriv1 u hu, hw_deriv2 u hu, hw_deriv3 u hu]
    have hL0 := hode0 u hu; have hL1 := hode1 u hu
    have hpoly :
        (u * (2 * y u * deriv y u) +
            3 * u ^ 2 * (2 * deriv y u ^ 2 + 2 * y u * iteratedDeriv 2 y u) +
            u ^ 3 * (6 * deriv y u * iteratedDeriv 2 y u + 2 * y u * iteratedDeriv 3 y u)) +
          ((2 * (a + b) - 1) + (a + b - 1 / 2)) *
            (u * (2 * y u * deriv y u) +
              u ^ 2 * (2 * deriv y u ^ 2 + 2 * y u * iteratedDeriv 2 y u)) +
          (2 * (a + b) - 1) * (a + b - 1 / 2) * (u * (2 * y u * deriv y u)) -
          u * ((u * (2 * y u * deriv y u) +
              3 * u ^ 2 * (2 * deriv y u ^ 2 + 2 * y u * iteratedDeriv 2 y u) +
              u ^ 3 * (6 * deriv y u * iteratedDeriv 2 y u + 2 * y u * iteratedDeriv 3 y u)) +
            (2 * a + 2 * b + (a + b)) *
              (u * (2 * y u * deriv y u) +
                u ^ 2 * (2 * deriv y u ^ 2 + 2 * y u * iteratedDeriv 2 y u)) +
            (4 * a * b + 2 * a * (a + b) + 2 * b * (a + b)) * (u * (2 * y u * deriv y u)) +
            4 * a * b * (a + b) * y u ^ 2) =
        2 * u ^ 2 * y u * (u * (1 - u) * iteratedDeriv 3 y u +
            (1 - 2 * u + c - (a + b + 1) * u) * iteratedDeriv 2 y u -
            (a + b + 1 + a * b) * deriv y u) +
        2 * u * (3 * u * deriv y u + 2 * (a + b) * y u) *
          (u * (1 - u) * iteratedDeriv 2 y u + (c - (a + b + 1) * u) * deriv y u -
            a * b * y u) := by
      rw [hc_def]; ring
    rw [hpoly, hL1, hL0]; ring
  have hw_rec : ∀ n : ℕ,
      ((n + 1 : ℂ) * ((n : ℂ) + 2 * a + 2 * b) * ((n : ℂ) + a + b + 1 / 2) * coeff_w (n + 1)) =
        (2 * a + n) * (2 * b + n) * (a + b + n) * coeff_w n := by
    let p_rhs : ℕ → ℂ := fun m ↦
      ((m : ℂ) * ((m : ℂ) + 2 * a + 2 * b - 1) * ((m : ℂ) + a + b - 1 / 2) * coeff_w m) -
      (if m = 0 then 0 else ((2 * a + (m - 1 : ℕ)) * (2 * b + (m - 1 : ℕ)) *
        (a + b + (m - 1 : ℕ)) * coeff_w (m - 1)))
    have hp_zero : ∀ m : ℕ, p_rhs m = 0 := by
      have hode_sum : ∀ u ∈ Metric.ball (0 : ℂ) 1,
          HasSum (fun m : ℕ ↦ p_rhs m * u ^ m) 0 := fun u hu ↦ by
        have h0 := hhas_w u hu
        have h1 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * coeff_w (n + 1)) * u ^ n) (deriv w u) := by
          refine (Complex.hasSum_taylorCoeffZero_mul_pow hana_w.deriv.differentiableOn hu).congr_fun
            fun n ↦ ?_
          rw [taylorCoeffZero_deriv_eq]
        have h2 : HasSum (fun n : ℕ ↦ ((n + 2 : ℂ) * (n + 1 : ℂ) * coeff_w (n + 2)) * u ^ n)
            (iteratedDeriv 2 w u) := by
          have hs := Complex.hasSum_taylorCoeffZero_mul_pow hana_w.deriv.deriv.differentiableOn hu
          rw [show deriv (deriv w) = iteratedDeriv 2 w from by
            ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]] at hs
          refine hs.congr_fun fun n ↦ ?_
          rw [taylorCoeffZero_iteratedDeriv_two_eq]
        have h3 : HasSum (fun n : ℕ ↦ ((n + 3 : ℂ) * (n + 2 : ℂ) * (n + 1 : ℂ) *
            coeff_w (n + 3)) * u ^ n) (iteratedDeriv 3 w u) := by
          have hs := Complex.hasSum_taylorCoeffZero_mul_pow
            hana_w.deriv.deriv.deriv.differentiableOn hu
          rw [show deriv (deriv (deriv w)) = iteratedDeriv 3 w from by
            ext t; rw [iteratedDeriv_succ (n := 2), iteratedDeriv_succ, iteratedDeriv_one]] at hs
          refine hs.congr_fun fun n ↦ ?_
          rw [taylorCoeffZero_iteratedDeriv_three_eq]
        have hs1 : HasSum (fun m : ℕ ↦ ((m : ℂ) * coeff_w m) * u ^ m) (u * deriv w u) := by
          refine (hasSum_shift_nat 1 (h1.mul_left u)).congr_fun fun m ↦ ?_
          cases m with
          | zero => simp
          | succ k => simp [Nat.cast_add, pow_succ]; ring
        have hs2 : HasSum (fun m : ℕ ↦ ((m : ℂ) * (m - 1 : ℂ) * coeff_w m) * u ^ m)
            (u ^ 2 * iteratedDeriv 2 w u) := by
          refine (hasSum_shift_nat 2 (h2.mul_left (u ^ 2))).congr_fun fun m ↦ ?_
          rcases m with _ | _ | k
          · simp
          · simp
          · simp [Nat.cast_add, pow_add, pow_two]; ring
        have hs3 : HasSum (fun m : ℕ ↦ ((m : ℂ) * (m - 1 : ℂ) * (m - 2 : ℂ) * coeff_w m) * u ^ m)
            (u ^ 3 * iteratedDeriv 3 w u) := by
          refine (hasSum_shift_nat 3 (h3.mul_left (u ^ 3))).congr_fun fun m ↦ ?_
          rcases m with _ | _ | _ | k
          · simp
          · simp
          · simp
          · simp only [show ¬(k + 1 + 1 + 1 < 3) by omega, ↓reduceIte,
              show k + 1 + 1 + 1 - 3 = k by omega, Nat.cast_add, Nat.cast_one, pow_add,
              pow_three]
            ring
        have hth2 := hs1.add hs2
        have hth3 := (hs1.add (hs2.mul_left 3)).add hs3
        have hPR := (hth3.add (hth2.mul_left ((2 * (a + b) - 1) + (a + b - 1 / 2)))).add
          (hs1.mul_left ((2 * (a + b) - 1) * (a + b - 1 / 2)))
        have hPL := ((hth3.add (hth2.mul_left (2 * a + 2 * b + (a + b)))).add
          (hs1.mul_left (4 * a * b + 2 * a * (a + b) + 2 * b * (a + b)))).add
          (h0.mul_left (4 * a * b * (a + b)))
        have huPL : HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℂ) else
            (((m - 1 : ℕ) : ℂ) ^ 3 + (2 * a + 2 * b + (a + b)) * ((m - 1 : ℕ) : ℂ) ^ 2 +
              (4 * a * b + 2 * a * (a + b) + 2 * b * (a + b)) * ((m - 1 : ℕ) : ℂ) +
              4 * a * b * (a + b)) * coeff_w (m - 1) * u ^ m)
            (u * (u * deriv w u + 3 * (u ^ 2 * iteratedDeriv 2 w u) +
              u ^ 3 * iteratedDeriv 3 w u +
              (2 * a + 2 * b + (a + b)) * (u * deriv w u + u ^ 2 * iteratedDeriv 2 w u) +
              (4 * a * b + 2 * a * (a + b) + 2 * b * (a + b)) * (u * deriv w u) +
              4 * a * b * (a + b) * w u)) := by
          refine (hasSum_shift_nat 1 (hPL.mul_left u)).congr_fun fun m ↦ ?_
          cases m with
          | zero => simp
          | succ k => simp [pow_succ]; ring
        have hdiff := hPR.sub huPL
        have hode_u :
            (u * deriv w u + 3 * (u ^ 2 * iteratedDeriv 2 w u) + u ^ 3 * iteratedDeriv 3 w u +
                (2 * (a + b) - 1 + (a + b - 1 / 2)) *
                  (u * deriv w u + u ^ 2 * iteratedDeriv 2 w u) +
              (2 * (a + b) - 1) * (a + b - 1 / 2) * (u * deriv w u)) -
            u * (u * deriv w u + 3 * (u ^ 2 * iteratedDeriv 2 w u) + u ^ 3 * iteratedDeriv 3 w u +
                (2 * a + 2 * b + (a + b)) * (u * deriv w u + u ^ 2 * iteratedDeriv 2 w u) +
              (4 * a * b + 2 * a * (a + b) + 2 * b * (a + b)) * (u * deriv w u) +
              4 * a * b * (a + b) * w u) = 0 := by linear_combination hw_ode u hu
        rw [hode_u] at hdiff
        refine hdiff.congr_fun fun m ↦ ?_
        cases m with
        | zero => simp [p_rhs]
        | succ k =>
          simp only [p_rhs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
      have huniq := Complex.taylorCoeffZero_eq_of_hasSum_on_ball (f := fun _ ↦ (0 : ℂ)) hode_sum
      intro m
      have hm := huniq m
      simp only [Complex.taylorCoeffZero_def, iteratedDeriv_const] at hm
      cases m with
      | zero => simpa using hm.symm
      | succ k => simpa [zero_div] using hm.symm
    intro n
    have hp := hp_zero (n + 1)
    simp only [p_rhs, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hp
    linear_combination hp
  have hcoeff_eq : ∀ n : ℕ, coeff_w n =
      ((ascPochhammer ℂ n).eval (2 * a) * (ascPochhammer ℂ n).eval (2 * b) *
          (ascPochhammer ℂ n).eval (a + b)) /
        ((ascPochhammer ℂ n).eval (2 * a + 2 * b) *
          (ascPochhammer ℂ n).eval (a + b + 1 / 2) * (n ! : ℂ)) := fun n ↦ by
    induction n with
    | zero => simp [coeff_w, w, Complex.taylorCoeffZero_zero, y]
    | succ n ih =>
      have hc_n := hc n; have h2ab_n := h2ab n
      have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hc_poch : (ascPochhammer ℂ n).eval (a + b + 1 / 2) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
        exact hc k (by linear_combination hk)
      have h2ab_poch : (ascPochhammer ℂ n).eval (2 * a + 2 * b) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
        exact h2ab k (by linear_combination hk)
      have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hden_ne : (n + 1 : ℂ) * ((n : ℂ) + 2 * a + 2 * b) *
          ((n : ℂ) + a + b + 1 / 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hn1 (by intro h; exact h2ab_n (by linear_combination h)))
          (by intro h; exact hc_n (by linear_combination h))
      have hcoeff_succ : coeff_w (n + 1) =
          (2 * a + n) * (2 * b + n) * (a + b + n) * coeff_w n /
            ((n + 1 : ℂ) * ((n : ℂ) + 2 * a + 2 * b) * ((n : ℂ) + a + b + 1 / 2)) :=
        (eq_div_iff hden_ne).mpr (by linear_combination hw_rec n)
      rw [hcoeff_succ, ih]
      simp only [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp [hn1, hc_n, h2ab_n, hc_poch, h2ab_poch, hn_fac]; ring
  exact ((hhas_w z (mem_ball_zero_iff.mpr hz)).congr_fun fun n ↦
    by rw [← hcoeff_eq n]).unique (hasSum_clausenHypergeom h2ab hc hz)

end Papers.arxiv_2205_13389
