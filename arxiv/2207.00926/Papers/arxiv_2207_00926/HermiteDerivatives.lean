module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Smooth
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Hermite Polynomial Expansions, Mixed Derivatives, and Bivariate Gaussian Rejection Covariances

This module formalizes the Hermite-polynomial evaluation, Gaussian-CDF mixed-derivative, and
bivariate Gaussian rejection-covariance derivative infrastructure needed for the asymptotic
variance and covariance-sign analysis of the false discovery proportion (`FDP`).

## Main definitions

* `Papers.arxiv_2207_00926.gHermite`: the probabilists' Hermite polynomial evaluated on `ℝ`.
* `Papers.arxiv_2207_00926.Ccoef`: the Gaussian-Hermite expansion coefficients `C^a_{t/2}(i)`.
* `Papers.arxiv_2207_00926.fPartialFun`: the three-parameter conditional Gaussian tail
  probability `f_{\{t_1, t_2, t_3\}}(\rho_1, \rho_2, \rho_3; a, t)`.
* `Papers.arxiv_2207_00926.corr2x2`: the `2 × 2` correlation matrix with off-diagonal `ρ`.
* `Papers.arxiv_2207_00926.bivariateRejectCov`: covariance of two-sided rejection indicators
  for a bivariate normal vector with unit variances and correlation `ρ`.
* `Papers.arxiv_2207_00926.bivariateRejectDeriv`: the closed-form four-exponential derivative of
  `bivariateRejectCov` with respect to `ρ`.

## Main results

* `Papers.arxiv_2207_00926.gHermite_zero` through `gHermite_eight`: explicit polynomial formulas
  for orders `0` through `8`.
* `Papers.arxiv_2207_00926.integral_gHermite_gaussianReal` and
  `integral_gHermite_mul_gaussianReal`: Gaussian expectation and orthogonality of Hermite
  polynomials.
* `Papers.arxiv_2207_00926.Ccoef_two_sub_eq_of_zero_mean`, `Ccoef_diff_zero_odd`,
  `Ccoef_diff_two_zero`, `Ccoef_diff_one`, `Ccoef_diff_two`, `Ccoef_diff_three`,
  `abs_Ccoef_succ_le`: parity symmetries, difference formulas, and uniform bounds for `Ccoef`.
* `Papers.arxiv_2207_00926.lem3_mixed_deriv`: closed-form formula for all mixed partial
  derivatives of `fPartialFun` at `(0, 0, 0)`.
* `Papers.arxiv_2207_00926.bivariateRejectCov_zero`,
  `continuousOn_bivariateRejectCov`, and `hasDerivAt_bivariateRejectCov`: zero-correlation
  vanishing, continuity on `[-1, 1]`, and correlation derivative on `(-1, 1)`.

## Source correspondence

`Supp.tex`:
* `\label{lem-3}` (lines 202–223) and `\label{eq-lem3-0}`: `gHermite`, `gHermite_zero`–
  `gHermite_eight`, `integral_gHermite_gaussianReal`, `integral_gHermite_mul_gaussianReal`,
  `Ccoef`, `Ccoef_two_sub_eq_of_zero_mean`, `fPartialFun`, `lem3_mixed_deriv`.
* Proof of `\label{lem-4}` (lines 322–368): `Ccoef_diff_zero_odd`, `Ccoef_diff_two_zero`,
  `Ccoef_diff_one`, `Ccoef_diff_two`, `Ccoef_diff_three`, `abs_Ccoef_succ_le`.
* `\label{lem-1}` (lines 805–832): `corr2x2`, `bivariateRejectCov`, `bivariateRejectDeriv`,
  `bivariateRejectCov_zero`, `continuousOn_bivariateRejectCov`, `hasDerivAt_bivariateRejectCov`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2207_00926

/-! ## Probabilists' Hermite polynomials and Gaussian orthogonality -/

/-- The `i`-th probabilists' Hermite polynomial evaluated at `x : ℝ`. -/
def gHermite (i : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (Polynomial.hermite i)

/-- Unfolding formula for `gHermite`. -/
theorem gHermite_def (i : ℕ) (x : ℝ) :
    gHermite i x = Polynomial.aeval x (Polynomial.hermite i) := (rfl)

/-- The zeroth probabilists' Hermite polynomial is identically `1`. -/
@[simp]
theorem gHermite_zero (x : ℝ) : gHermite 0 x = 1 := by
  simp [gHermite]

/-- The first probabilists' Hermite polynomial is `x`. -/
@[simp]
theorem gHermite_one (x : ℝ) : gHermite 1 x = x := by
  simp [gHermite]

/-- One-step recurrence for `gHermite`: `H_{i+1}(x) = x H_i(x) - i H_{i-1}(x)`. -/
theorem gHermite_succ (i : ℕ) (x : ℝ) :
    gHermite (i + 1) x = x * gHermite i x - (i : ℝ) * gHermite (i - 1) x := by
  rw [gHermite, Polynomial.hermite_succ, Polynomial.derivative_hermite]
  simp [gHermite, nsmul_eq_mul]

/-- Three-term recurrence for `gHermite`: `H_{i+2}(x) = x H_{i+1}(x) - (i + 1) H_i(x)`. -/
theorem gHermite_add_two (i : ℕ) (x : ℝ) :
    gHermite (i + 2) x = x * gHermite (i + 1) x - (i + 1 : ℝ) * gHermite i x := by
  rw [gHermite, Polynomial.hermite_add_two]
  simp [gHermite, nsmul_eq_mul]

/-- Parity of `gHermite`: `H_i(-x) = (-1)^i H_i(x)`. -/
theorem gHermite_neg (i : ℕ) (x : ℝ) :
    gHermite i (-x) = (-1) ^ i * gHermite i x := by
  simp [gHermite]

/-- Explicit formula `H_2(x) = x^2 - 1`. -/
theorem gHermite_two (x : ℝ) : gHermite 2 x = x ^ 2 - 1 := by
  rw [gHermite_add_two 0, gHermite_one, gHermite_zero]; ring

/-- Explicit formula `H_3(x) = x^3 - 3x`. -/
theorem gHermite_three (x : ℝ) : gHermite 3 x = x ^ 3 - 3 * x := by
  rw [gHermite_add_two 1, gHermite_two, gHermite_one]; ring

/-- Explicit formula `H_4(x) = x^4 - 6x^2 + 3`. -/
theorem gHermite_four (x : ℝ) : gHermite 4 x = x ^ 4 - 6 * x ^ 2 + 3 := by
  rw [gHermite_add_two 2, gHermite_three, gHermite_two]; ring

/-- Explicit formula `H_5(x) = x^5 - 10x^3 + 15x`. -/
theorem gHermite_five (x : ℝ) : gHermite 5 x = x ^ 5 - 10 * x ^ 3 + 15 * x := by
  rw [gHermite_add_two 3, gHermite_four, gHermite_three]; ring

/-- Explicit formula `H_6(x) = x^6 - 15x^4 + 45x^2 - 15`. -/
theorem gHermite_six (x : ℝ) :
    gHermite 6 x = x ^ 6 - 15 * x ^ 4 + 45 * x ^ 2 - 15 := by
  rw [gHermite_add_two 4, gHermite_five, gHermite_four]; ring

/-- Explicit formula `H_7(x) = x^7 - 21x^5 + 105x^3 - 105x`. -/
theorem gHermite_seven (x : ℝ) :
    gHermite 7 x = x ^ 7 - 21 * x ^ 5 + 105 * x ^ 3 - 105 * x := by
  rw [gHermite_add_two 5, gHermite_six, gHermite_five]; ring

/-- Explicit formula `H_8(x) = x^8 - 28x^6 + 210x^4 - 420x^2 + 105`. -/
theorem gHermite_eight (x : ℝ) :
    gHermite 8 x = x ^ 8 - 28 * x ^ 6 + 210 * x ^ 4 - 420 * x ^ 2 + 105 := by
  rw [gHermite_add_two 6, gHermite_seven, gHermite_six]; ring

/-- Each probabilists' Hermite polynomial is smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_gHermite (i : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (gHermite i) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [show gHermite 0 = fun _ => 1 from funext gHermite_zero]
    exact contDiff_const
  | one =>
    rw [show gHermite 1 = id from funext gHermite_one]
    exact contDiff_id
  | more m ih0 ih1 =>
    rw [show gHermite (m + 2) = fun x => x * gHermite (m + 1) x - (m + 1 : ℝ) * gHermite m x from
      funext (gHermite_add_two m)]
    exact (contDiff_id.mul ih1).sub (contDiff_const.mul ih0)

/-- Derivative of `gHermite`: `H_i'(x) = i H_{i-1}(x)`. -/
theorem hasDerivAt_gHermite (i : ℕ) (x : ℝ) :
    HasDerivAt (gHermite i) ((i : ℝ) * gHermite (i - 1) x) x := by
  have h := (Polynomial.hermite i).hasDerivAt_aeval x
  rw [Polynomial.derivative_hermite, map_nsmul, nsmul_eq_mul] at h
  change HasDerivAt (fun y => Polynomial.aeval y (Polynomial.hermite i)) _ x at h
  exact h

/-- Any product of two Hermite polynomials is integrable under `gaussianReal 0 1`. -/
theorem integrable_gHermite_mul_gaussianReal (i j : ℕ) :
    Integrable (fun x => gHermite i x * gHermite j x) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have h := TauCeti.integrable_aeval_mul_gaussian (Polynomial.hermite i * Polynomial.hermite j)
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • (gHermite i x * gHermite j x)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite i * Polynomial.hermite j) *
          Real.exp (-(x ^ 2 / 2))) := by
    ext x
    rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one, gHermite, gHermite, map_mul]
    ring
  rw [heq]
  exact h.const_mul _

/-- Each Hermite polynomial is integrable under `gaussianReal 0 1`. -/
theorem integrable_gHermite_gaussianReal (i : ℕ) :
    Integrable (gHermite i) (gaussianReal 0 1) := by
  simpa [gHermite_zero, one_mul] using integrable_gHermite_mul_gaussianReal 0 i

/-- For `i ≥ 1`, `gHermite i` has zero mean under the standard normal law. -/
theorem integral_gHermite_gaussianReal {i : ℕ} (hi : 1 ≤ i) :
    ∫ x, gHermite i x ∂gaussianReal 0 1 = 0 := by
  have h := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 i
  have hne : (0 : ℕ) ≠ i := Nat.ne_of_lt (Nat.succ_le_iff.mp hi)
  rw [ite_eq_right hne] at h
  simpa [gHermite] using h

/-- Orthogonality of the probabilists' Hermite polynomials under `gaussianReal 0 1`. -/
theorem integral_gHermite_mul_gaussianReal (i j : ℕ) :
    ∫ x, gHermite i x * gHermite j x ∂gaussianReal 0 1 =
      if i = j then (i.factorial : ℝ) else 0 := by
  have h := TauCeti.integral_hermite_mul_hermite_gaussianReal i j
  split_ifs with hij
  · subst hij; simpa [gHermite] using h
  · simpa [gHermite, hij] using h

/-! ## Expansion coefficients `Ccoef`, parity, differences, and uniform bounds -/

/-- Gaussian-Hermite derivative expansion coefficient `C^a_{t/2}(i)` at quantile `z_{t/2}` and
signal mean `μa`. Evaluating at `2 - t` corresponds to `C^a_{1 - t/2}(i)`. -/
def Ccoef (t μa : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (t / 2) - μa)
  else
    -gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (t / 2) - μa) *
      gHermite (i - 1) ((gaussianReal 0 1).quantile (t / 2) - μa)

/-- Unfolding formula for `Ccoef`. -/
theorem Ccoef_def (t μa : ℝ) (i : ℕ) :
    Ccoef t μa i =
      if i = 0 then
        cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (t / 2) - μa)
      else
        -gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (t / 2) - μa) *
          gHermite (i - 1) ((gaussianReal 0 1).quantile (t / 2) - μa) := (rfl)

/-- Value of `Ccoef` at order `0`. -/
@[simp]
theorem Ccoef_zero (t μa : ℝ) :
    Ccoef t μa 0 = cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile (t / 2) - μa) := by
  simp [Ccoef]

/-- Value of `Ccoef` at successor order `i + 1`. -/
@[simp]
theorem Ccoef_succ (t μa : ℝ) (i : ℕ) :
    Ccoef t μa (i + 1) =
      -gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (t / 2) - μa) *
        gHermite i ((gaussianReal 0 1).quantile (t / 2) - μa) := by
  simp [Ccoef]

private lemma quantile_half_neg {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (gaussianReal 0 1).quantile (t / 2) < 0 :=
  quantile_gaussianReal_zero_one_lt_zero ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma quantile_two_sub_half {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (gaussianReal 0 1).quantile ((2 - t) / 2) = -((gaussianReal 0 1).quantile (t / 2)) := by
  have ht2 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [show (2 - t) / 2 = 1 - t / 2 by ring]
  exact quantile_gaussianReal_zero_one_one_sub ht2

/-- Parity relation under zero mean (`μa = 0`) for `i ≥ 1` and `t ∈ (0, 1)`:
`C^0_{1-t/2}(i)` equals `C^0_{t/2}(i)` for odd `i` and `-C^0_{t/2}(i)` for even `i`. -/
theorem Ccoef_two_sub_eq_of_zero_mean {t : ℝ} {i : ℕ} (ht : t ∈ Ioo 0 1) (hi : 1 ≤ i) :
    Ccoef (2 - t) 0 i = if Odd i then Ccoef t 0 i else -Ccoef t 0 i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [Ccoef_succ, Ccoef_succ, quantile_two_sub_half ht, sub_zero, sub_zero,
    TauCeti.Probability.gaussianPDFReal_zero_neg, gHermite_neg]
  by_cases hodd : Odd (k + 1)
  · rw [ite_eq_left hodd]
    have heven : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
    rw [heven.neg_one_pow]; ring
  · rw [ite_eq_right hodd]
    have hodd_k : Odd k := not_not.mp fun hn => hodd (Nat.odd_add_one.mpr hn)
    rw [hodd_k.neg_one_pow]; ring

/-- Under zero mean, odd-order differences `C^0_{t/2}(i) - C^0_{1-t/2}(i)` vanish for
`t ∈ (0, 1)`. -/
theorem Ccoef_diff_zero_odd {t : ℝ} {i : ℕ} (ht : t ∈ Ioo 0 1) (hi : Odd i) :
    Ccoef t 0 i - Ccoef (2 - t) 0 i = 0 := by
  rw [Ccoef_two_sub_eq_of_zero_mean ht hi.pos, ite_eq_left hi, sub_self]

/-- Under zero mean, the order-`2` difference `C^0_{t/2}(2) - C^0_{1-t/2}(2)` equals
`-2 \phi(z_{t/2}) z_{t/2}` for `t ∈ (0, 1)`. -/
theorem Ccoef_diff_two_zero {t : ℝ} (ht : t ∈ Ioo 0 1) :
    Ccoef t 0 2 - Ccoef (2 - t) 0 2 =
      -2 * gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (t / 2)) *
        (gaussianReal 0 1).quantile (t / 2) := by
  have hne : ¬ Odd (2 : ℕ) := by decide
  rw [Ccoef_two_sub_eq_of_zero_mean ht (by decide), ite_eq_right hne, sub_neg_eq_add,
    Ccoef_succ, sub_zero, gHermite_one]
  ring

private lemma gaussianPDFReal_quantile_sub_eq {t : ℝ} (ht : t ∈ Ioo 0 1) (μa : ℝ) :
    gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile (t / 2) - μa) =
      gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile (t / 2)| + μa) := by
  rw [abs_of_neg (quantile_half_neg ht), ← TauCeti.Probability.gaussianPDFReal_zero_neg]
  congr 1; ring

/-- Order-`1` difference formula for `t ∈ (0, 1)` and arbitrary mean `μa`. -/
theorem Ccoef_diff_one {t : ℝ} (ht : t ∈ Ioo 0 1) (μa : ℝ) :
    Ccoef t μa 1 - Ccoef (2 - t) μa 1 =
      -gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile (t / 2)| + μa) +
        gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile (t / 2)| - μa) := by
  rw [Ccoef_succ, Ccoef_succ, quantile_two_sub_half ht, gHermite_zero, gHermite_zero,
    gaussianPDFReal_quantile_sub_eq ht μa, abs_of_neg (quantile_half_neg ht)]
  ring

/-- Order-`2` difference formula for `t ∈ (0, 1)` and arbitrary mean `μa`. -/
theorem Ccoef_diff_two {t : ℝ} (ht : t ∈ Ioo 0 1) (μa : ℝ) :
    Ccoef t μa 2 - Ccoef (2 - t) μa 2 =
      gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile (t / 2)| + μa) *
          (|(gaussianReal 0 1).quantile (t / 2)| + μa) +
        gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile (t / 2)| - μa) *
          (|(gaussianReal 0 1).quantile (t / 2)| - μa) := by
  rw [Ccoef_succ, Ccoef_succ, quantile_two_sub_half ht, gHermite_one, gHermite_one,
    gaussianPDFReal_quantile_sub_eq ht μa, abs_of_neg (quantile_half_neg ht)]
  ring

/-- Order-`3` difference formula for `t ∈ (0, 1)` and arbitrary mean `μa`. -/
theorem Ccoef_diff_three {t : ℝ} (ht : t ∈ Ioo 0 1) (μa : ℝ) :
    Ccoef t μa 3 - Ccoef (2 - t) μa 3 =
      -gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile (t / 2)| + μa) *
          ((|(gaussianReal 0 1).quantile (t / 2)| + μa) ^ 2 - 1) +
        gaussianPDFReal 0 1 (|(gaussianReal 0 1).quantile (t / 2)| - μa) *
          ((|(gaussianReal 0 1).quantile (t / 2)| - μa) ^ 2 - 1) := by
  rw [Ccoef_succ, Ccoef_succ, quantile_two_sub_half ht, gHermite_two, gHermite_two,
    gaussianPDFReal_quantile_sub_eq ht μa, abs_of_neg (quantile_half_neg ht)]
  ring

private lemma abs_pow_mul_exp_neg_sq_div_two_le (j : ℕ) (y : ℝ) :
    |y| ^ j * Real.exp (-(y ^ 2 / 2)) ≤ 1 + (2 : ℝ) ^ j * (j.factorial : ℝ) := by
  have hexp_le_one : Real.exp (-(y ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rcases le_or_gt |y| 1 with hy | hy
  · have h1 : |y| ^ j * Real.exp (-(y ^ 2 / 2)) ≤ 1 := by
      simpa using mul_le_mul (pow_le_one₀ (abs_nonneg y) hy) hexp_le_one
        (Real.exp_pos _).le zero_le_one
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j * (j.factorial : ℝ) by positivity]
  · have hpow : |y| ^ j ≤ |y| ^ (2 * j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · exact pow_le_pow_right₀ hy.le (by omega)
    have hsq : |y| ^ (2 * j) = (2 : ℝ) ^ j * (y ^ 2 / 2) ^ j := by
      rw [pow_mul, sq_abs, ← mul_pow]; ring
    have hexp := Real.pow_div_factorial_le_exp (x := y ^ 2 / 2) (by positivity) j
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr j.factorial_pos
    have hmul : (y ^ 2 / 2) ^ j * Real.exp (-(y ^ 2 / 2)) ≤ (j.factorial : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_right hexp hfac_pos.le
      rw [div_mul_cancel₀ _ hfac_pos.ne'] at this; linarith
    have hbound : |y| ^ j * Real.exp (-(y ^ 2 / 2)) ≤ (2 : ℝ) ^ j * (j.factorial : ℝ) := by
      calc |y| ^ j * Real.exp (-(y ^ 2 / 2))
          ≤ (2 : ℝ) ^ j * (y ^ 2 / 2) ^ j * Real.exp (-(y ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right (hpow.trans_eq hsq) (Real.exp_pos _).le
        _ = (2 : ℝ) ^ j * ((y ^ 2 / 2) ^ j * Real.exp (-(y ^ 2 / 2))) := by ring
        _ ≤ (2 : ℝ) ^ j * (j.factorial : ℝ) := mul_le_mul_of_nonneg_left hmul (by positivity)
    linarith

/-- Every `gaussianPDFReal 0 1 y * gHermite n y` is uniformly bounded on `ℝ`. -/
theorem abs_gaussianPDFReal_mul_gHermite_le (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |gaussianPDFReal 0 1 y * gHermite n y| ≤ M := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let M : ℝ := c * ∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
    |((Polynomial.hermite n).coeff j : ℝ)| * (1 + (2 : ℝ) ^ j * (j.factorial : ℝ))
  refine ⟨M, mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (by positivity)), fun y => ?_⟩
  have haeval : gHermite n y =
      ∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
        ((Polynomial.hermite n).coeff j : ℝ) * y ^ j := by
    rw [gHermite, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Algebra.smul_def]
  have hmul_sum : |∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
        ((Polynomial.hermite n).coeff j : ℝ) * y ^ j| * Real.exp (-(y ^ 2 / 2)) =
      |∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
        ((Polynomial.hermite n).coeff j : ℝ) * y ^ j * Real.exp (-(y ^ 2 / 2))| := by
    symm
    rw [← Finset.sum_mul, abs_mul, abs_of_pos (Real.exp_pos (-(y ^ 2 / 2)))]
  have hsum : |∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
      ((Polynomial.hermite n).coeff j : ℝ) * y ^ j * Real.exp (-(y ^ 2 / 2))| ≤
      ∑ j ∈ Finset.range ((Polynomial.hermite n).natDegree + 1),
        |((Polynomial.hermite n).coeff j : ℝ)| * (1 + (2 : ℝ) ^ j * (j.factorial : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_assoc, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_div_two_le j y) (abs_nonneg _)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_assoc, abs_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), haeval,
    mul_comm (Real.exp _), abs_mul, abs_of_pos (Real.exp_pos (-(y ^ 2 / 2))), hmul_sum]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Uniform bound on `|Ccoef t μa k|` for `k ≥ 1`, independent of `t` and `μa`. -/
theorem abs_Ccoef_succ_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t μa : ℝ, |Ccoef t μa k| ≤ M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨M, hM0, hM⟩ := abs_gaussianPDFReal_mul_gHermite_le m
  refine ⟨M, hM0, fun t μa => ?_⟩
  rw [Ccoef_succ, neg_mul, abs_neg]
  exact hM _

/-! ## Mixed partial derivatives of `f_{\{t_1, t_2, t_3\}}(\rho_1, \rho_2, \rho_3; a, t)` -/

/-- The three-parameter normal CDF `f_{\{t_1, t_2, t_3\}}(\rho_1, \rho_2, \rho_3; a, t)`. -/
def fPartialFun (x1 x2 x3 t μa ρ1 ρ2 ρ3 : ℝ) : ℝ :=
  cdf (gaussianReal 0 1)
    (((gaussianReal 0 1).quantile (t / 2) - μa - ρ1 * x1 - ρ2 * x2 - ρ3 * x3) /
      Real.sqrt (1 - ρ1 ^ 2 - ρ2 ^ 2 - ρ3 ^ 2))

/-- Unfolding formula for `fPartialFun`. -/
theorem fPartialFun_def (x1 x2 x3 t μa ρ1 ρ2 ρ3 : ℝ) :
    fPartialFun x1 x2 x3 t μa ρ1 ρ2 ρ3 =
      cdf (gaussianReal 0 1)
        (((gaussianReal 0 1).quantile (t / 2) - μa - ρ1 * x1 - ρ2 * x2 - ρ3 * x3) /
          Real.sqrt (1 - ρ1 ^ 2 - ρ2 ^ 2 - ρ3 ^ 2)) := (rfl)

/-- The `n`-th derivative of the standard Gaussian density is `(-1)^n \phi(x) H_n(x)`. -/
theorem iteratedDeriv_gaussianPDFReal_zero_one (n : ℕ) (x : ℝ) :
    iteratedDeriv n (gaussianPDFReal 0 1) x =
      (-1) ^ n * gaussianPDFReal 0 1 x * gHermite n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (gaussianPDFReal 0 1) =
        fun z => (-1) ^ n * gaussianPDFReal 0 1 z * gHermite n z from funext ih]
    have hd1 : HasDerivAt (fun z => (-1) ^ n * gaussianPDFReal 0 1 z)
        ((-1) ^ n * (-(x - 0) / (1 : ℝ≥0) * gaussianPDFReal 0 1 x)) x :=
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).const_mul ((-1) ^ n)
    have hd := (hd1.mul (hasDerivAt_gHermite n x)).deriv
    change deriv (fun z => (-1) ^ n * gaussianPDFReal 0 1 z * gHermite n z) x = _ at hd
    rw [hd, gHermite_succ]
    simp only [sub_zero, NNReal.coe_one, div_one, pow_succ]
    ring

/-- The `k`-th derivative of the standard Gaussian CDF satisfies
`(-1)^k \Phi^{(k)}(x) = -\phi(x) H_{k-1}(x)` for `k ≥ 1` and `\Phi(x)` for `k = 0`. -/
theorem iteratedDeriv_cdf_gaussianReal_zero_one (k : ℕ) (x : ℝ) :
    (-1) ^ k * iteratedDeriv k (cdf (gaussianReal 0 1)) x =
      if k = 0 then cdf (gaussianReal 0 1) x
      else -gaussianPDFReal 0 1 x * gHermite (k - 1) x := by
  cases k with
  | zero => simp
  | succ n =>
    have hderiv : deriv (cdf (gaussianReal 0 1)) = gaussianPDFReal 0 1 :=
      funext fun z => (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).deriv
    rw [ite_eq_right (Nat.succ_ne_zero n), iteratedDeriv_succ', hderiv,
      iteratedDeriv_gaussianPDFReal_zero_one]
    simp only [Nat.succ_sub_one, pow_succ]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-gaussianPDFReal 0 1 x * gHermite n x) * hsq

private lemma iteratedDeriv_cdf_succ_eq (m : ℕ) (z : ℝ) :
    iteratedDeriv (m + 1) (cdf (gaussianReal 0 1)) z =
      (-1) ^ m * gaussianPDFReal 0 1 z * gHermite m z := by
  have hm := iteratedDeriv_cdf_gaussianReal_zero_one (m + 1) z
  rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one] at hm
  calc iteratedDeriv (m + 1) (cdf (gaussianReal 0 1)) z
      = (-1) ^ (m + 1) * ((-1) ^ (m + 1) *
          iteratedDeriv (m + 1) (cdf (gaussianReal 0 1)) z) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ = (-1) ^ m * gaussianPDFReal 0 1 z * gHermite m z := by
        rw [hm, pow_succ]; ring

private lemma iteratedDeriv_cdf_ode (k : ℕ) (z : ℝ) :
    iteratedDeriv (k + 2) (cdf (gaussianReal 0 1)) z +
      z * iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z +
      (k : ℝ) * iteratedDeriv k (cdf (gaussianReal 0 1)) z = 0 := by
  cases k with
  | zero =>
    rw [iteratedDeriv_cdf_succ_eq 1 z, iteratedDeriv_cdf_succ_eq 0 z, gHermite_one, gHermite_zero]
    simp only [pow_one, pow_zero, one_mul, mul_one, Nat.cast_zero, zero_mul, add_zero]; ring
  | succ m =>
    rw [iteratedDeriv_cdf_succ_eq (m + 2), iteratedDeriv_cdf_succ_eq (m + 1),
      iteratedDeriv_cdf_succ_eq m, gHermite_add_two m z]
    push_cast; rw [pow_succ (-1 : ℝ) (m + 1), pow_succ (-1 : ℝ) m]; ring

private lemma contDiff_iteratedDeriv_cdf (k n : ℕ) :
    ContDiff ℝ n (iteratedDeriv k (cdf (gaussianReal 0 1))) := by
  cases k with
  | zero =>
    rw [iteratedDeriv_zero]
    exact TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := n)
  | succ m =>
    rw [show iteratedDeriv (m + 1) (cdf (gaussianReal 0 1)) =
        fun z => (-1) ^ m * gaussianPDFReal 0 1 z * gHermite m z from
      funext (iteratedDeriv_cdf_succ_eq m)]
    exact ((contDiff_const.mul (TauCeti.Probability.contDiff_gaussianPDFReal 0 1)).mul
      (contDiff_gHermite m))

private lemma hasDerivAt_iteratedDeriv_cdf (k : ℕ) (z : ℝ) :
    HasDerivAt (iteratedDeriv k (cdf (gaussianReal 0 1)))
      (iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z) z := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k (cdf (gaussianReal 0 1))) z :=
    ((contDiff_iteratedDeriv_cdf k 1).differentiable one_ne_zero) z
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

private def dFun (x w s : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (Real.sqrt (s - r ^ 2))⁻¹ ^ k *
    iteratedDeriv k (cdf (gaussianReal 0 1)) ((w - r * x) / Real.sqrt (s - r ^ 2))

private lemma dFun_zero (x w s r : ℝ) :
    dFun x w s 0 r = cdf (gaussianReal 0 1) ((w - r * x) / Real.sqrt (s - r ^ 2)) := by
  simp [dFun]

private lemma dFun_at_zero {x w s : ℝ} (k : ℕ) :
    dFun x w s k 0 =
      (Real.sqrt s)⁻¹ ^ k * iteratedDeriv k (cdf (gaussianReal 0 1)) (w / Real.sqrt s) := by
  simp [dFun]

private lemma contDiffAt_dFun {x w s : ℝ} (hs : 0 < s) (k n : ℕ) :
    ContDiffAt ℝ n (dFun x w s k) 0 := by
  have hsub : ContDiffAt ℝ n (fun r : ℝ => s - r ^ 2) 0 :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hne : s - (0 : ℝ) ^ 2 ≠ 0 := by simpa using hs.ne'
  have hsqrt : ContDiffAt ℝ n (fun r : ℝ => Real.sqrt (s - r ^ 2)) 0 := hsub.sqrt hne
  have hsqrt_ne : Real.sqrt (s - (0 : ℝ) ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (by simpa using hs)
  have hpow : ContDiffAt ℝ n (fun r : ℝ => (Real.sqrt (s - r ^ 2))⁻¹ ^ k) 0 :=
    (hsqrt.inv hsqrt_ne).pow k
  have harg : ContDiffAt ℝ n (fun r : ℝ => (w - r * x) / Real.sqrt (s - r ^ 2)) 0 :=
    (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).div hsqrt hsqrt_ne
  have hcdf : ContDiffAt ℝ n (iteratedDeriv k (cdf (gaussianReal 0 1)))
      ((w - 0 * x) / Real.sqrt (s - 0 ^ 2)) :=
    (contDiff_iteratedDeriv_cdf k n).contDiffAt
  have hcomp : ContDiffAt ℝ n
      (fun r => iteratedDeriv k (cdf (gaussianReal 0 1))
        ((w - r * x) / Real.sqrt (s - r ^ 2))) 0 := by
    simpa [Function.comp_def] using hcdf.comp 0 harg
  exact hpow.mul hcomp

private lemma hasDerivAt_dFun {x w s r : ℝ} (hr : r ^ 2 < s) (k : ℕ) :
    HasDerivAt (dFun x w s k)
      (-x * dFun x w s (k + 1) r - r * dFun x w s (k + 2) r) r := by
  have hu_pos : 0 < s - r ^ 2 := sub_pos.mpr hr
  set σ : ℝ := Real.sqrt (s - r ^ 2)
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  set z : ℝ := (w - r * x) / σ
  have hu : HasDerivAt (fun r' : ℝ => s - r' ^ 2) (-2 * r) r := by
    have h := (hasDerivAt_pow 2 r).const_sub s; convert h using 1; ring
  have hσ : HasDerivAt (fun r' : ℝ => Real.sqrt (s - r' ^ 2)) (-r / σ) r := by
    refine (hu.sqrt hu_pos.ne').congr_deriv ?_
    change (-2 * r) / (2 * σ) = -r / σ; field_simp [hσ_ne]
  have hinv : HasDerivAt (fun r' : ℝ => (Real.sqrt (s - r' ^ 2))⁻¹) (r / σ ^ 3) r := by
    refine (hσ.inv hσ_ne).congr_deriv ?_; change -(-r / σ) / σ ^ 2 = r / σ ^ 3; field_simp [hσ_ne]
  have hpow : HasDerivAt (fun r' : ℝ => (Real.sqrt (s - r' ^ 2))⁻¹ ^ k)
      ((k : ℝ) * (σ⁻¹) ^ k * r / σ ^ 2) r := by
    refine (hinv.pow k).congr_deriv ?_
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ, σ]; field_simp [hσ_ne]
  have hnum : HasDerivAt (fun r' : ℝ => w - r' * x) (-x) r := by
    simpa using ((hasDerivAt_id r).mul_const x).const_sub w
  have hz : HasDerivAt (fun r' : ℝ => (w - r' * x) / Real.sqrt (s - r' ^ 2))
      (-x / σ + r * z / σ ^ 2) r := by
    refine (hnum.div hσ hσ_ne).congr_deriv ?_
    change (-x * σ - (w - r * x) * (-r / σ)) / σ ^ 2 = -x / σ + r * z / σ ^ 2
    simp only [z]; field_simp [hσ_ne]; ring
  have hcdf : HasDerivAt
      (fun r' : ℝ => iteratedDeriv k (cdf (gaussianReal 0 1))
        ((w - r' * x) / Real.sqrt (s - r' ^ 2)))
      (iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z * (-x / σ + r * z / σ ^ 2)) r := by
    simpa [Function.comp_def] using (hasDerivAt_iteratedDeriv_cdf k z).comp r hz
  refine (hpow.mul hcdf).congr_deriv ?_
  have hcancel : (k : ℝ) * iteratedDeriv k (cdf (gaussianReal 0 1)) z +
      z * iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z =
      -iteratedDeriv (k + 2) (cdf (gaussianReal 0 1)) z := by
    linarith [iteratedDeriv_cdf_ode k z]
  simp only [dFun]; dsimp only [σ]
  have hsplit : (k : ℝ) * ((Real.sqrt (s - r ^ 2))⁻¹) ^ k * r / (Real.sqrt (s - r ^ 2)) ^ 2 *
        iteratedDeriv k (cdf (gaussianReal 0 1)) z +
      ((Real.sqrt (s - r ^ 2))⁻¹) ^ k *
        (iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z *
          (-x / Real.sqrt (s - r ^ 2) + r * z / (Real.sqrt (s - r ^ 2)) ^ 2)) =
      -x * (((Real.sqrt (s - r ^ 2))⁻¹) ^ (k + 1) *
          iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z) +
        r * (((Real.sqrt (s - r ^ 2))⁻¹) ^ (k + 2) *
          ((k : ℝ) * iteratedDeriv k (cdf (gaussianReal 0 1)) z +
            z * iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z)) := by
    simp only [pow_succ]; field_simp [hσ_ne]; ring
  change (k : ℝ) * (σ⁻¹) ^ k * r / σ ^ 2 * iteratedDeriv k (cdf (gaussianReal 0 1)) z +
      (σ⁻¹) ^ k * (iteratedDeriv (k + 1) (cdf (gaussianReal 0 1)) z *
        (-x / σ + r * z / σ ^ 2)) = _
  dsimp only [σ] at hsplit ⊢; rw [hsplit, hcancel]; ring

private lemma iteratedDeriv_dFun {x w s : ℝ} (hs : 0 < s) (n k : ℕ) :
    iteratedDeriv n (dFun x w s k) 0 =
      gHermite n x * (-1) ^ n * dFun x w s (n + k) 0 := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [gHermite_zero]
  | one =>
    rw [iteratedDeriv_one, (hasDerivAt_dFun (by simpa using hs) k).deriv, gHermite_one,
      Nat.add_comm 1 k]
    ring
  | more m ih0 ih1 =>
    have hnhds : {r : ℝ | r ^ 2 < s} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt (continuous_pow 2) continuous_const).mem_nhds (by simpa using hs)
    have hev : deriv (dFun x w s k) =ᶠ[𝓝 (0 : ℝ)]
        fun r => -x * dFun x w s (k + 1) r - r * dFun x w s (k + 2) r := by
      filter_upwards [hnhds] with r hr
      exact (hasDerivAt_dFun hr k).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq (m + 1)]
    have hcd1 : ContDiffAt ℝ (m + 1) (fun r => -x * dFun x w s (k + 1) r) 0 :=
      contDiffAt_const.mul (contDiffAt_dFun hs (k + 1) (m + 1))
    have hcd2 : ContDiffAt ℝ (m + 1) (fun r : ℝ => r * dFun x w s (k + 2) r) 0 :=
      contDiffAt_id.mul (contDiffAt_dFun hs (k + 2) (m + 1))
    rw [iteratedDeriv_fun_sub hcd1 hcd2, iteratedDeriv_const_mul_field]
    have hmul : iteratedDeriv (m + 1) (fun r : ℝ => r * dFun x w s (k + 2) r) 0 =
        (m + 1 : ℝ) * iteratedDeriv m (dFun x w s (k + 2)) 0 := by
      change iteratedDeriv (m + 1) (fun r : ℝ => id r * dFun x w s (k + 2) r) 0 = _
      rw [iteratedDeriv_fun_mul (f := id) (g := dFun x w s (k + 2))
        contDiffAt_id (contDiffAt_dFun hs (k + 2) (m + 1))]
      rw [Finset.sum_eq_single 1]
      · simp only [Nat.choose_one_right, iteratedDeriv_id, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, one_ne_zero]
      · intro i _ hi
        simp [iteratedDeriv_id, hi]
      · simp
    rw [hmul, ih1 (k + 1), ih0 (k + 2)]
    rw [show m + 1 + (k + 1) = m + 2 + k by omega,
      show m + (k + 2) = m + 2 + k by omega, gHermite_add_two]
    rw [pow_succ (-1 : ℝ) (m + 1), pow_succ (-1 : ℝ) m]
    ring

/-- Closed-form formula for every mixed partial derivative `(i_1, i_2, i_3)` of
`fPartialFun` evaluated at `(0, 0, 0)`. -/
theorem lem3_mixed_deriv (x1 x2 x3 t μa : ℝ) (i1 i2 i3 : ℕ) :
    iteratedDeriv i1 (fun ρ1 =>
      iteratedDeriv i2 (fun ρ2 =>
        iteratedDeriv i3 (fun ρ3 => fPartialFun x1 x2 x3 t μa ρ1 ρ2 ρ3) 0) 0) 0 =
      Ccoef t μa (i1 + i2 + i3) * gHermite i1 x1 * gHermite i2 x2 * gHermite i3 x3 := by
  set z0 : ℝ := (gaussianReal 0 1).quantile (t / 2) - μa
  have hstep3 : ∀ ρ1 ρ2 : ℝ, ρ1 ^ 2 + ρ2 ^ 2 < 1 →
      iteratedDeriv i3 (fun ρ3 => fPartialFun x1 x2 x3 t μa ρ1 ρ2 ρ3) 0 =
        gHermite i3 x3 * (-1) ^ i3 *
          dFun x2 (z0 - ρ1 * x1) (1 - ρ1 ^ 2) i3 ρ2 := by
    intro ρ1 ρ2 hρ12
    have hs : 0 < 1 - ρ1 ^ 2 - ρ2 ^ 2 := by linarith
    have hf : (fun ρ3 => fPartialFun x1 x2 x3 t μa ρ1 ρ2 ρ3) =
        dFun x3 (z0 - ρ1 * x1 - ρ2 * x2) (1 - ρ1 ^ 2 - ρ2 ^ 2) 0 := by
      ext ρ3
      rw [fPartialFun, dFun_zero]
    rw [hf, iteratedDeriv_dFun hs i3 0, Nat.add_zero, dFun_at_zero]
    simp only [dFun]
  have hstep2 : ∀ ρ1 : ℝ, ρ1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) →
      iteratedDeriv i2 (fun ρ2 =>
        iteratedDeriv i3 (fun ρ3 => fPartialFun x1 x2 x3 t μa ρ1 ρ2 ρ3) 0) 0 =
        gHermite i3 x3 * (-1) ^ i3 * gHermite i2 x2 * (-1) ^ i2 *
          dFun x1 z0 1 (i2 + i3) ρ1 := by
    intro ρ1 hρ1
    have hρ1_sq : ρ1 ^ 2 < 1 / 4 := by nlinarith [hρ1.1, hρ1.2]
    have hnhds2 : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hev2 : (fun ρ2 =>
        iteratedDeriv i3 (fun ρ3 => fPartialFun x1 x2 x3 t μa ρ1 ρ2 ρ3) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun ρ2 => gHermite i3 x3 * (-1) ^ i3 *
          dFun x2 (z0 - ρ1 * x1) (1 - ρ1 ^ 2) i3 ρ2 := by
      filter_upwards [hnhds2] with ρ2 hρ2
      have hρ2_sq : ρ2 ^ 2 < 1 / 4 := by nlinarith [hρ2.1, hρ2.2]
      exact hstep3 ρ1 ρ2 (by linarith)
    rw [hev2.iteratedDeriv_eq i2, iteratedDeriv_const_mul_field,
      iteratedDeriv_dFun (by linarith : 0 < 1 - ρ1 ^ 2) i2 i3, dFun_at_zero]
    simp only [dFun]
    ring
  have hnhds1 : Ioo (-1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hev1 : (fun ρ1 => iteratedDeriv i2 (fun ρ2 =>
      iteratedDeriv i3 (fun ρ3 => fPartialFun x1 x2 x3 t μa ρ1 ρ2 ρ3) 0) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun ρ1 => gHermite i3 x3 * (-1) ^ i3 * gHermite i2 x2 * (-1) ^ i2 *
        dFun x1 z0 1 (i2 + i3) ρ1 := by
    filter_upwards [hnhds1] with ρ1 hρ1; exact hstep2 ρ1 hρ1
  rw [hev1.iteratedDeriv_eq i1, iteratedDeriv_const_mul_field,
    iteratedDeriv_dFun zero_lt_one i1 (i2 + i3), dFun_at_zero]
  simp only [Real.sqrt_one, inv_one, one_pow, one_mul, div_one]
  have hpow : (-1 : ℝ) ^ i3 * (-1) ^ i2 * (-1) ^ i1 = (-1) ^ (i1 + i2 + i3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hcoef : (-1) ^ (i1 + i2 + i3) *
      iteratedDeriv (i1 + i2 + i3) (cdf (gaussianReal 0 1)) z0 = Ccoef t μa (i1 + i2 + i3) := by
    rw [iteratedDeriv_cdf_gaussianReal_zero_one, Ccoef_def]
  rw [← hcoef, ← hpow, show i1 + (i2 + i3) = i1 + i2 + i3 by omega]; ring

/-! ## Bivariate Gaussian rejection covariance and correlation derivative -/

/-- The `2 × 2` correlation matrix with unit diagonal and off-diagonal entry `ρ`. -/
def corr2x2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => if a = b then 1 else ρ

/-- Unfolding formula for `corr2x2`. -/
theorem corr2x2_def (ρ : ℝ) :
    corr2x2 ρ = Matrix.of fun a b => if a = b then 1 else ρ := (rfl)

/-- Entrywise evaluation of `corr2x2`. -/
@[simp]
theorem corr2x2_apply (ρ : ℝ) (a b : Fin 2) :
    corr2x2 ρ a b = if a = b then 1 else ρ := (rfl)

/-- Determinant of `corr2x2 ρ`: `1 - ρ^2`. -/
theorem corr2x2_det (ρ : ℝ) : (corr2x2 ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_fin_two]; simp [corr2x2]; ring

/-- `corr2x2 ρ` is Hermitian (symmetric over `ℝ`). -/
theorem corr2x2_isHermitian (ρ : ℝ) : (corr2x2 ρ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [corr2x2]

private lemma corr2x2_dotProduct_mulVec (ρ : ℝ) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (corr2x2 ρ).mulVec x = (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, corr2x2_apply, Fin.isValue]
  norm_num; ring

/-- `corr2x2 ρ` is positive semidefinite for `|ρ| ≤ 1`. -/
theorem corr2x2_posSemidef {ρ : ℝ} (hρ : |ρ| ≤ 1) : (corr2x2 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨corr2x2_isHermitian ρ, fun x => ?_⟩
  rw [corr2x2_dotProduct_mulVec]
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
  positivity

/-- `corr2x2 ρ` is positive definite for `|ρ| < 1`. -/
theorem corr2x2_posDef {ρ : ℝ} (hρ : |ρ| < 1) : (corr2x2 ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨corr2x2_isHermitian ρ, fun x hx => ?_⟩
  rw [corr2x2_dotProduct_mulVec]
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hnonneg : 0 ≤ (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg h1.le (sq_nonneg _))
  refine lt_of_le_of_ne hnonneg fun heq => ?_
  have hz2 : (1 - ρ ^ 2) * x 1 ^ 2 = 0 := by
    linarith [sq_nonneg (x 0 + ρ * x 1), mul_nonneg h1.le (sq_nonneg (x 1))]
  have hx1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left h1.ne')
  have hz1 : (x 0 + ρ * x 1) ^ 2 = 0 := by linarith [mul_nonneg h1.le (sq_nonneg (x 1))]
  have hx0 : x 0 = 0 := by simpa [hx1] using sq_eq_zero_iff.mp hz1
  exact hx (funext fun i => by fin_cases i <;> assumption)

/-- Covariance of two-sided rejection indicators `1(|Z_1| > |z_{t/2}|)` and
`1(|Z_2| > |z_{t/2}|)` for `(Z_1, Z_2)^T \sim N((\mu_1, \mu_2)^T, corr2x2 ρ)`. -/
def bivariateRejectCov (μ1 μ2 t ρ : ℝ) : ℝ :=
  cov[fun z : EuclideanSpace ℝ (Fin 2) =>
      if |(gaussianReal 0 1).quantile (t / 2)| < |z 0| then (1 : ℝ) else 0,
    fun z : EuclideanSpace ℝ (Fin 2) =>
      if |(gaussianReal 0 1).quantile (t / 2)| < |z 1| then (1 : ℝ) else 0;
    multivariateGaussian (WithLp.toLp 2 ![μ1, μ2]) (corr2x2 ρ)]

/-- Unfolding formula for `bivariateRejectCov`. -/
theorem bivariateRejectCov_def (μ1 μ2 t ρ : ℝ) :
    bivariateRejectCov μ1 μ2 t ρ =
      cov[fun z : EuclideanSpace ℝ (Fin 2) =>
          if |(gaussianReal 0 1).quantile (t / 2)| < |z 0| then (1 : ℝ) else 0,
        fun z : EuclideanSpace ℝ (Fin 2) =>
          if |(gaussianReal 0 1).quantile (t / 2)| < |z 1| then (1 : ℝ) else 0;
        multivariateGaussian (WithLp.toLp 2 ![μ1, μ2]) (corr2x2 ρ)] := (rfl)

/-- Closed-form derivative of `bivariateRejectCov` with respect to `ρ`. -/
def bivariateRejectDeriv (μ1 μ2 t ρ : ℝ) : ℝ :=
  let z := (gaussianReal 0 1).quantile (t / 2)
  let μ1m := μ1 + z
  let μ1p := μ1 - z
  let μ2m := μ2 + z
  let μ2p := μ2 - z
  (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
    (Real.exp (-((μ1m ^ 2 + μ2m ^ 2 - 2 * ρ * μ1m * μ2m) / (2 * (1 - ρ ^ 2)))) +
     Real.exp (-((μ1p ^ 2 + μ2p ^ 2 - 2 * ρ * μ1p * μ2p) / (2 * (1 - ρ ^ 2)))) -
     Real.exp (-((μ1m ^ 2 + μ2p ^ 2 - 2 * ρ * μ1m * μ2p) / (2 * (1 - ρ ^ 2)))) -
     Real.exp (-((μ1p ^ 2 + μ2m ^ 2 - 2 * ρ * μ1p * μ2m) / (2 * (1 - ρ ^ 2)))))

/-- Unfolding formula for `bivariateRejectDeriv`. -/
theorem bivariateRejectDeriv_def (μ1 μ2 t ρ : ℝ) :
    bivariateRejectDeriv μ1 μ2 t ρ =
      let z := (gaussianReal 0 1).quantile (t / 2)
      let μ1m := μ1 + z
      let μ1p := μ1 - z
      let μ2m := μ2 + z
      let μ2p := μ2 - z
      (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
        (Real.exp (-((μ1m ^ 2 + μ2m ^ 2 - 2 * ρ * μ1m * μ2m) / (2 * (1 - ρ ^ 2)))) +
         Real.exp (-((μ1p ^ 2 + μ2p ^ 2 - 2 * ρ * μ1p * μ2p) / (2 * (1 - ρ ^ 2)))) -
         Real.exp (-((μ1m ^ 2 + μ2p ^ 2 - 2 * ρ * μ1m * μ2p) / (2 * (1 - ρ ^ 2)))) -
         Real.exp (-((μ1p ^ 2 + μ2m ^ 2 - 2 * ρ * μ1p * μ2m) / (2 * (1 - ρ ^ 2))))) := (rfl)

private def bivariateAffine (μ1 μ2 ρ : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![μ1 + p.1, μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2]

private lemma measurable_bivariateAffine (μ1 μ2 ρ : ℝ) :
    Measurable (bivariateAffine μ1 μ2 ρ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp ?_
  exact measurable_pi_iff.mpr fun i => by fin_cases i <;> dsimp <;> fun_prop

private lemma multivariateGaussian_corr2x2_eq_map_prod {μ1 μ2 ρ : ℝ} (hρ : |ρ| ≤ 1) :
    multivariateGaussian (WithLp.toLp 2 ![μ1, μ2]) (corr2x2 ρ) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (bivariateAffine μ1 μ2 ρ) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![ρ, Real.sqrt (1 - ρ ^ 2)]]
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ1, μ2]
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
  have h11 : ρ * ρ + Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 := by
    rw [Real.mul_self_sqrt h1ρ, ← sq]; ring
  have hcov : A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * A.transpose = corr2x2 ρ := by
    rw [Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [A, corr2x2, h11]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one A m
  have h0m : A.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) + m = m := by simp
  rw [h0m, hcov] at haff
  rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  have hpi0 : (Measure.pi fun i : Fin 2 => gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1) =
      Measure.pi fun _ : Fin 2 => γ := by
    simp [γ]
  rw [hpi0]
  have hpi : (Measure.pi fun _ : Fin 2 => γ) =
      (γ.prod γ).map (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm :=
    ((measurePreserving_piFinTwo (fun _ : Fin 2 => γ)).symm).map_eq.symm
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  ext i
  change ((Matrix.toLpLin 2 2 A (WithLp.toLp 2 _)).ofLp i) + m.ofLp i =
    (bivariateAffine μ1 μ2 ρ p).ofLp i
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  fin_cases i <;>
    simp [bivariateAffine, A, m, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      MeasurableEquiv.piFinTwo] <;> ring

private lemma bivariateRejectCov_eq_integral_prod {μ1 μ2 t ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateRejectCov μ1 μ2 t ρ =
      (∫ p : ℝ × ℝ,
          (if |(gaussianReal 0 1).quantile (t / 2)| < |μ1 + p.1| then (1 : ℝ) else 0) *
            (if |(gaussianReal 0 1).quantile (t / 2)| <
                |μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| then (1 : ℝ) else 0)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) -
        (∫ x : ℝ, (if |(gaussianReal 0 1).quantile (t / 2)| < |μ1 + x| then (1 : ℝ) else 0)
          ∂gaussianReal 0 1) *
        (∫ y : ℝ, (if |(gaussianReal 0 1).quantile (t / 2)| < |μ2 + y| then (1 : ℝ) else 0)
          ∂gaussianReal 0 1) := by
  let c : ℝ := |(gaussianReal 0 1).quantile (t / 2)|
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian (WithLp.toLp 2 ![μ1, μ2]) (corr2x2 ρ)
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => if c < |z 0| then 1 else 0
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => if c < |z 1| then 1 else 0
  have hf0_meas : Measurable f0 :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const
  have hf1_meas : Measurable f1 :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const
  have hf0_mem : MemLp f0 2 μ :=
    MemLp.of_bound hf0_meas.aestronglyMeasurable 1
      (ae_of_all _ fun z => by dsimp [f0]; split_ifs <;> norm_num)
  have hf1_mem : MemLp f1 2 μ :=
    MemLp.of_bound hf1_meas.aestronglyMeasurable 1
      (ae_of_all _ fun z => by dsimp [f1]; split_ifs <;> norm_num)
  rw [bivariateRejectCov_def, ProbabilityTheory.covariance_eq_sub hf0_mem hf1_mem]
  have hmap := multivariateGaussian_corr2x2_eq_map_prod (μ1 := μ1) (μ2 := μ2) hρ
  have haff_meas : Measurable (bivariateAffine μ1 μ2 ρ) := measurable_bivariateAffine μ1 μ2 ρ
  have h01 : ∀ p : ℝ × ℝ, f0 (bivariateAffine μ1 μ2 ρ p) =
      if c < |μ1 + p.1| then 1 else 0 := fun _ => rfl
  have h02 : ∀ p : ℝ × ℝ, f1 (bivariateAffine μ1 μ2 ρ p) =
      if c < |μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| then 1 else 0 := fun _ => rfl
  have hint12 : ∫ z, f0 z * f1 z ∂μ =
      ∫ p : ℝ × ℝ, (if c < |μ1 + p.1| then (1 : ℝ) else 0) *
        (if c < |μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| then (1 : ℝ) else 0)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    dsimp only [μ]; change ∫ z, (f0 * f1) z ∂_ = _
    rw [hmap, integral_map haff_meas.aemeasurable ((hf0_meas.mul hf1_meas).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_apply, Pi.mul_apply]; rw [h01, h02]
  have hint1 : ∫ z, f0 z ∂μ =
      ∫ x : ℝ, (if c < |μ1 + x| then (1 : ℝ) else 0) ∂gaussianReal 0 1 := by
    dsimp only [μ]
    rw [hmap, integral_map haff_meas.aemeasurable hf0_meas.aestronglyMeasurable]
    rw [show (fun p : ℝ × ℝ => f0 (bivariateAffine μ1 μ2 ρ p)) =
        fun p : ℝ × ℝ => if c < |μ1 + p.1| then (1 : ℝ) else 0 from funext h01]
    have hi : Integrable (fun p : ℝ × ℝ => if c < |μ1 + p.1| then (1 : ℝ) else 0)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
          measurable_const measurable_const).aestronglyMeasurable
      · dsimp; split_ifs <;> norm_num
    rw [integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [integral_const (if c < |μ1 + x| then (1 : ℝ) else 0), probReal_univ, one_smul]
  have hint2 : ∫ z, f1 z ∂μ =
      ∫ y : ℝ, (if c < |μ2 + y| then (1 : ℝ) else 0) ∂gaussianReal 0 1 := by
    dsimp only [μ]
    rw [hmap, integral_map haff_meas.aemeasurable hf1_meas.aestronglyMeasurable]
    rw [show (fun p : ℝ × ℝ => f1 (bivariateAffine μ1 μ2 ρ p)) = fun p : ℝ × ℝ =>
        if c < |μ2 + (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)| then (1 : ℝ) else 0 from
      funext fun p => by rw [h02, add_assoc]]
    have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_le.mp hρ]
    have hcomb : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ => ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) = gaussianReal 0 1 := by
      refine TauCeti.Probability.gaussianReal_map_linear_combination ρ (Real.sqrt (1 - ρ ^ 2)) ?_
      rw [Real.sq_sqrt h1ρ]; ring
    have hmeas_g : Measurable (fun y : ℝ => if c < |μ2 + y| then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        measurable_const measurable_const
    have hid := integral_map (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (by fun_prop : AEMeasurable (fun p : ℝ × ℝ => ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) _)
      hmeas_g.aestronglyMeasurable
    rw [hcomb] at hid; exact hid.symm
  change (∫ z, f0 z * f1 z ∂μ) - (∫ z, f0 z ∂μ) * (∫ z, f1 z ∂μ) = _
  rw [hint12, hint1, hint2]

/-- At zero correlation (`ρ = 0`), the rejection covariance vanishes. -/
theorem bivariateRejectCov_zero (μ1 μ2 t : ℝ) :
    bivariateRejectCov μ1 μ2 t 0 = 0 := by
  rw [bivariateRejectCov_eq_integral_prod (by norm_num : |(0 : ℝ)| ≤ 1)]
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, Real.sqrt_one, one_mul]
  rw [integral_prod_mul (f := fun x : ℝ =>
        if |(gaussianReal 0 1).quantile (t / 2)| < |μ1 + x| then (1 : ℝ) else 0)
      (g := fun y : ℝ =>
        if |(gaussianReal 0 1).quantile (t / 2)| < |μ2 + y| then (1 : ℝ) else 0)]
  ring

/-- The bivariate rejection covariance is continuous in `ρ` on the closed interval `[-1, 1]`. -/
theorem continuousOn_bivariateRejectCov (μ1 μ2 t : ℝ) :
    ContinuousOn (bivariateRejectCov μ1 μ2 t) (Set.Icc (-1 : ℝ) 1) := by
  let c : ℝ := |(gaussianReal 0 1).quantile (t / 2)|
  let I1 : ℝ → ℝ := fun x => if c < |μ1 + x| then 1 else 0
  let I2 : ℝ → ℝ × ℝ → ℝ := fun ρ p =>
    if c < |μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| then 1 else 0
  let constTerm : ℝ :=
    (∫ x : ℝ, I1 x ∂gaussianReal 0 1) *
      (∫ y : ℝ, (if c < |μ2 + y| then (1 : ℝ) else 0) ∂gaussianReal 0 1)
  have hcont_int : ContinuousOn
      (fun ρ => (∫ p : ℝ × ℝ, I1 p.1 * I2 ρ p ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) -
        constTerm) (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.sub (fun ρ₀ hρ₀ => ?_) continuousOn_const
    refine continuousWithinAt_of_dominated (bound := fun _ : ℝ × ℝ => (1 : ℝ)) ?_ ?_
      (integrable_const (1 : ℝ)) ?_
    · refine Eventually.of_forall fun ρ => ?_
      exact ((Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        measurable_const measurable_const).mul (Measurable.ite (measurableSet_lt measurable_const
          (by fun_prop)) measurable_const measurable_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun ρ => ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 : |I1 p.1| ≤ 1 := by dsimp [I1]; split_ifs <;> norm_num
      have hb2 : |I2 ρ p| ≤ 1 := by dsimp [I2]; split_ifs <;> norm_num
      simpa using mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one
    · let L0 : ℝ × ℝ → ℝ := fun p => ρ₀ * p.1 + Real.sqrt (1 - ρ₀ ^ 2) * p.2
      have h1ρ₀ : 0 ≤ 1 - ρ₀ ^ 2 := by nlinarith [hρ₀.1, hρ₀.2]
      have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map L0 = gaussianReal 0 1 := by
        refine TauCeti.Probability.gaussianReal_map_linear_combination
          ρ₀ (Real.sqrt (1 - ρ₀ ^ 2)) ?_
        rw [Real.sq_sqrt h1ρ₀]; ring
      have hnull_y : ∀ᵐ y ∂gaussianReal 0 1, |μ2 + y| ≠ c := by
        have hzero : gaussianReal 0 1 {c - μ2, -c - μ2} = 0 := by
          have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
          exact (Set.toFinite _).measure_zero _
        rw [ae_iff]
        refine measure_mono_null (fun y hy => ?_) hzero
        simp only [Set.mem_ofPred_eq, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        dsimp only [c] at hy ⊢
        rcases abs_eq (abs_nonneg _ : 0 ≤ |(gaussianReal 0 1).quantile (t / 2)|) |>.mp hy with
          h | h <;> [left; right] <;> linarith
      have hnull_p : ∀ᵐ p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)), |μ2 + L0 p| ≠ c := by
        have hae : ∀ᵐ y ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map L0), |μ2 + y| ≠ c := by
          rwa [hmap]
        exact (ae_map_iff (by fun_prop : Measurable L0).aemeasurable
          ((measurableSet_singleton c).compl.preimage (by fun_prop))).mp hae
      filter_upwards [hnull_p] with p hp
      have hg_cont : Continuous (fun ρ : ℝ => |μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2|) := by
        fun_prop
      have hne : |μ2 + ρ₀ * p.1 + Real.sqrt (1 - ρ₀ ^ 2) * p.2| ≠ c := by
        simpa [L0, add_assoc] using hp
      have hcont_at : ContinuousAt (fun ρ => I1 p.1 * I2 ρ p) ρ₀ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hev : ∀ᶠ ρ in 𝓝 ρ₀, |μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| < c :=
            hg_cont.continuousAt.eventually (gt_mem_nhds hlt)
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [hev] with ρ hρ; simp [I2, not_lt.mpr hρ.le]
        · have hev : ∀ᶠ ρ in 𝓝 ρ₀, c < |μ2 + ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2| :=
            hg_cont.continuousAt.eventually (lt_mem_nhds hgt)
          refine (continuousAt_const (y := I1 p.1)).congr ?_
          filter_upwards [hev] with ρ hρ; simp [I2, hρ]
      exact hcont_at.continuousWithinAt
  exact hcont_int.congr fun ρ hρ => bivariateRejectCov_eq_integral_prod (abs_le.mpr hρ)

private lemma gaussianPDFReal_zero_one_le (y : ℝ) :
    gaussianPDFReal 0 1 y ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(y ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma integrable_gaussianPDFReal_mul_abs :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * |x|) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mp (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  simpa [smul_eq_mul] using h

private def gRejectAux (ρ σ a x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 ((a + ρ * x) / σ) *
    (x + a * ρ) / ((1 - ρ ^ 2) * σ)

private def hRejectAux (ρ σ a x : ℝ) : ℝ :=
  -(2 * Real.pi * σ)⁻¹ *
    Real.exp (-(x ^ 2 + 2 * ρ * a * x + a ^ 2) / (2 * (1 - ρ ^ 2)))

private lemma abs_gRejectAux_le {r D0 : ℝ} (hD0 : 0 < D0) (hr : |r| < 1)
    (hden : D0 ≤ (1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) (a x : ℝ) :
    |gRejectAux r (Real.sqrt (1 - r ^ 2)) a x| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ / D0 *
        (gaussianPDFReal 0 1 x * |x| + |a| * gaussianPDFReal 0 1 x) := by
  have hden_pos : 0 < (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) := hD0.trans_le hden
  have hφ_le := gaussianPDFReal_zero_one_le ((a + r * x) / Real.sqrt (1 - r ^ 2))
  have hxa : |x + a * r| ≤ |x| + |a| := by
    calc |x + a * r| ≤ |x| + |a * r| := abs_add_le _ _
      _ = |x| + |a| * |r| := by rw [abs_mul]
      _ ≤ |x| + |a| * 1 := add_le_add_right (mul_le_mul_of_nonneg_left hr.le (abs_nonneg _)) _
      _ = |x| + |a| := by ring
  rw [gRejectAux, abs_div, abs_mul, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
    abs_of_pos hden_pos]
  have hnum : gaussianPDFReal 0 1 x *
        gaussianPDFReal 0 1 ((a + r * x) / Real.sqrt (1 - r ^ 2)) * |x + a * r| ≤
      gaussianPDFReal 0 1 x * (Real.sqrt (2 * Real.pi))⁻¹ * (|x| + |a|) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hφ_le (gaussianPDFReal_nonneg 0 1 x))
      hxa (abs_nonneg _) (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (by positivity))
  calc gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 ((a + r * x) / Real.sqrt (1 - r ^ 2)) *
        |x + a * r| / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2))
      ≤ gaussianPDFReal 0 1 x * (Real.sqrt (2 * Real.pi))⁻¹ * (|x| + |a|) /
          ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ gaussianPDFReal 0 1 x * (Real.sqrt (2 * Real.pi))⁻¹ * (|x| + |a|) / D0 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (by positivity))
            (by positivity)) hD0 hden
    _ = (Real.sqrt (2 * Real.pi))⁻¹ / D0 *
          (gaussianPDFReal 0 1 x * |x| + |a| * gaussianPDFReal 0 1 x) := by ring

private lemma integrable_gRejectAux {ρ : ℝ} (hρ : |ρ| < 1) (a : ℝ) :
    Integrable (gRejectAux ρ (Real.sqrt (1 - ρ ^ 2)) a) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hden : 0 < (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) :=
    mul_pos h1ρ (Real.sqrt_pos.mpr h1ρ)
  have hbound_int : Integrable (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ / ((1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2)) *
        (gaussianPDFReal 0 1 x * |x| + |a| * gaussianPDFReal 0 1 x)) :=
    (integrable_gaussianPDFReal_mul_abs.add
      ((integrable_gaussianPDFReal 0 1).const_mul |a|)).const_mul _
  refine hbound_int.mono' (by unfold gRejectAux; fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_gRejectAux_le hden hρ le_rfl a x

private lemma hasDerivAt_hRejectAux {ρ : ℝ} (hρ : |ρ| < 1) (a x : ℝ) :
    HasDerivAt (hRejectAux ρ (Real.sqrt (1 - ρ ^ 2)) a)
      (gRejectAux ρ (Real.sqrt (1 - ρ ^ 2)) a x) x := by
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hσ : 0 < σ := Real.sqrt_pos.mpr h1ρ
  have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  have hexp_d : HasDerivAt
      (fun y : ℝ => -(y ^ 2 + 2 * ρ * a * y + a ^ 2) / (2 * (1 - ρ ^ 2)))
      (-(2 * x + 2 * ρ * a) / (2 * (1 - ρ ^ 2))) x := by
    have h1 := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul (2 * ρ * a))).add_const
      (a ^ 2)
    simpa using (h1.neg.div_const (2 * (1 - ρ ^ 2)))
  refine (hexp_d.exp.const_mul (-(2 * Real.pi * σ)⁻¹)).congr_deriv ?_
  have hprod : gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 ((a + ρ * x) / σ) =
      (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + 2 * ρ * a * x + a ^ 2) / (2 * (1 - ρ ^ 2))) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one]
    have hpi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have harg : -(x ^ 2 / 2) + -(((a + ρ * x) / σ) ^ 2 / 2) =
        -(x ^ 2 + 2 * ρ * a * x + a ^ 2) / (2 * (1 - ρ ^ 2)) := by
      rw [div_pow, hσ_sq]; field_simp [h1ρ.ne']; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(((a + ρ * x) / σ) ^ 2 / 2)))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(((a + ρ * x) / σ) ^ 2 / 2))) := by ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 / 2) + -(((a + ρ * x) / σ) ^ 2 / 2)) := by
            rw [hpi, Real.exp_add]
      _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + 2 * ρ * a * x + a ^ 2) / (2 * (1 - ρ ^ 2))) := by
            rw [harg]
  rw [gRejectAux, hprod]
  field_simp [h1ρ.ne', hσ.ne', Real.pi_ne_zero]

private lemma tendsto_hRejectAux_atTop {ρ : ℝ} (hρ : |ρ| < 1) (a : ℝ) :
    Tendsto (hRejectAux ρ (Real.sqrt (1 - ρ ^ 2)) a) atTop (𝓝 0) := by
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have harg : Tendsto (fun x : ℝ => -(x ^ 2 + 2 * ρ * a * x + a ^ 2) / (2 * (1 - ρ ^ 2)))
      atTop atBot := by
    rw [tendsto_atBot]
    intro b
    have hsq : ∀ x : ℝ, (x + ρ * a) ^ 2 ≤ x ^ 2 + 2 * ρ * a * x + a ^ 2 := fun x => by
      have : 0 ≤ (1 - ρ ^ 2) * a ^ 2 := mul_nonneg h1ρ.le (sq_nonneg a); linarith
    have hM : 0 ≤ Real.sqrt (max 0 (-b * (2 * (1 - ρ ^ 2)))) := Real.sqrt_nonneg _
    refine eventually_atTop.mpr ⟨Real.sqrt (max 0 (-b * (2 * (1 - ρ ^ 2)))) - ρ * a, fun x hx => ?_⟩
    have hsq2 : max 0 (-b * (2 * (1 - ρ ^ 2))) ≤ (x + ρ * a) ^ 2 := by
      calc max 0 (-b * (2 * (1 - ρ ^ 2)))
          = (Real.sqrt (max 0 (-b * (2 * (1 - ρ ^ 2))))) ^ 2 :=
            (Real.sq_sqrt (le_max_left _ _)).symm
        _ ≤ (x + ρ * a) ^ 2 := pow_le_pow_left₀ hM (by linarith) 2
    have hnum : -b * (2 * (1 - ρ ^ 2)) ≤ x ^ 2 + 2 * ρ * a * x + a ^ 2 :=
      (le_max_right _ _).trans (hsq2.trans (hsq x))
    rw [div_le_iff₀ (by positivity)]; linarith
  have hexp := Real.tendsto_exp_atBot.comp harg
  have hmul : Tendsto (fun x : ℝ => -(2 * Real.pi * σ)⁻¹ *
      (Real.exp ∘ fun x : ℝ => -(x ^ 2 + 2 * ρ * a * x + a ^ 2) / (2 * (1 - ρ ^ 2))) x)
      atTop (𝓝 (-(2 * Real.pi * σ)⁻¹ * 0)) := tendsto_const_nhds.mul hexp
  change Tendsto (fun x : ℝ => -(2 * Real.pi * σ)⁻¹ *
      Real.exp (-(x ^ 2 + 2 * ρ * a * x + a ^ 2) / (2 * (1 - ρ ^ 2)))) atTop (𝓝 0)
  simpa only [Function.comp_apply, mul_zero] using hmul

private lemma tendsto_hRejectAux_atBot {ρ : ℝ} (hρ : |ρ| < 1) (a : ℝ) :
    Tendsto (hRejectAux ρ (Real.sqrt (1 - ρ ^ 2)) a) atBot (𝓝 0) := by
  have h := (tendsto_hRejectAux_atTop hρ (-a)).comp tendsto_neg_atBot_atTop
  refine h.congr fun x => ?_
  simp only [Function.comp_def, hRejectAux]
  ring_nf

/-- Derivative of the bivariate Gaussian rejection covariance with respect to correlation `ρ`
for threshold `t ∈ (0, 1)` and correlation `|ρ| < 1`. -/
theorem hasDerivAt_bivariateRejectCov {μ1 μ2 t ρ : ℝ} (ht : t ∈ Set.Ioo 0 1) (hρ : |ρ| < 1) :
    HasDerivAt (bivariateRejectCov μ1 μ2 t) (bivariateRejectDeriv μ1 μ2 t ρ) ρ := by
  let γ : Measure ℝ := gaussianReal 0 1
  let z : ℝ := (gaussianReal 0 1).quantile (t / 2)
  have hz : z < 0 := quantile_half_neg ht
  have habs_z : |(gaussianReal 0 1).quantile (t / 2)| = -z := abs_of_neg hz
  let μ1m : ℝ := μ1 + z
  let μ1p : ℝ := μ1 - z
  let μ2m : ℝ := μ2 + z
  let μ2p : ℝ := μ2 - z
  let I1 : ℝ → ℝ := fun x => if -z < |μ1 + x| then 1 else 0
  let constTerm : ℝ :=
    (∫ x : ℝ, I1 x ∂γ) * (∫ y : ℝ, (if -z < |μ2 + y| then (1 : ℝ) else 0) ∂γ)
  let F : ℝ → ℝ → ℝ := fun r x =>
    I1 x * gaussianPDFReal 0 1 x *
      (1 - cdf γ ((μ2p + r * x) / Real.sqrt (1 - r ^ 2)) +
        cdf γ ((μ2m + r * x) / Real.sqrt (1 - r ^ 2)))
  let F' : ℝ → ℝ → ℝ := fun r x =>
    I1 x * (-gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2p x +
      gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2m x)
  have hcov_eq : ∀ r : ℝ, |r| < 1 →
      bivariateRejectCov μ1 μ2 t r = (∫ x : ℝ, F r x) - constTerm := by
    intro r hr
    rw [bivariateRejectCov_eq_integral_prod hr.le]
    simp_rw [habs_z]
    congr 1
    have hinner : ∀ x : ℝ,
        (∫ y : ℝ, (if -z < |μ2 + r * x + Real.sqrt (1 - r ^ 2) * y| then (1 : ℝ) else 0) ∂γ) =
          1 - cdf γ ((μ2p + r * x) / Real.sqrt (1 - r ^ 2)) +
            cdf γ ((μ2m + r * x) / Real.sqrt (1 - r ^ 2)) := by
      intro x
      set σ : ℝ := Real.sqrt (1 - r ^ 2)
      have h1r : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr]
      have hσ : 0 < σ := Real.sqrt_pos.mpr h1r
      let a : ℝ := -(μ2p + r * x) / σ
      let b : ℝ := -(μ2m + r * x) / σ
      have hab : a < b := by
        simp only [a, b, μ2p, μ2m]; rw [div_lt_div_iff_of_pos_right hσ]; linarith
      have hind : (fun y : ℝ => if -z < |μ2 + r * x + σ * y| then (1 : ℝ) else 0) =
          fun y => (Iio a).indicator 1 y + (Ioi b).indicator 1 y := by
        ext y
        have hiff : -z < |μ2 + r * x + σ * y| ↔ y < a ∨ b < y := by
          rw [lt_abs]
          have hlt : -z < -(μ2 + r * x + σ * y) ↔ y < a := by
            simp only [a, μ2p]; rw [lt_div_iff₀ hσ]; constructor <;> intro h <;> linarith
          have hgt : -z < μ2 + r * x + σ * y ↔ b < y := by
            simp only [b, μ2m]; rw [div_lt_iff₀ hσ]; constructor <;> intro h <;> linarith
          rw [hlt, hgt, or_comm]
        by_cases h1 : y < a
        · have h2 : ¬ b < y := fun h => h.not_gt (h1.trans hab)
          simp [hiff.mpr (Or.inl h1), h1, h2]
        · by_cases h2 : b < y
          · simp [hiff.mpr (Or.inr h2), h1, h2]
          · have hnot : ¬ (-z < |μ2 + r * x + σ * y|) := fun h => by
              rcases hiff.mp h with h' | h' <;> contradiction
            simp [hnot, h1, h2]
      rw [hind, integral_add (f := (Iio a).indicator 1) (g := (Ioi b).indicator 1)
          (Integrable.indicator (integrable_const _) measurableSet_Iio)
          (Integrable.indicator (integrable_const _) measurableSet_Ioi),
        integral_indicator_one measurableSet_Iio, integral_indicator_one measurableSet_Ioi]
      have ha_eq : γ.real (Iio a) = 1 - cdf γ ((μ2p + r * x) / σ) := by
        have hno : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
        have hmeas : γ.real (Iio a) = γ.real (Iic a) := by
          simp only [measureReal_def]
          rw [← Set.Iio_union_right,
            measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl a))
              (measurableSet_singleton a), measure_singleton, add_zero]
        rw [hmeas, ← cdf_eq_real]
        simpa [γ, a, neg_div] using
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg ((μ2p + r * x) / σ)
      have hb_eq : γ.real (Ioi b) = cdf γ ((μ2m + r * x) / σ) := by
        rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero b]
        simp only [γ, zero_sub, NNReal.coe_one, Real.sqrt_one, div_one, b]; congr 1; ring
      rw [ha_eq, hb_eq]
    have hprod_int : Integrable (fun p : ℝ × ℝ => I1 p.1 *
        (if -z < |μ2 + r * p.1 + Real.sqrt (1 - r ^ 2) * p.2| then (1 : ℝ) else 0))
        (γ.prod γ) := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
      · exact ((Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
          measurable_const measurable_const).mul
          (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
            measurable_const measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 : |I1 p.1| ≤ 1 := by dsimp [I1]; split_ifs <;> norm_num
        have h2 : |(if -z < |μ2 + r * p.1 + Real.sqrt (1 - r ^ 2) * p.2|
            then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    rw [integral_prod _ hprod_int]
    have hout : (fun x : ℝ => ∫ y : ℝ,
        (I1 (x, y).1 * if -z < |μ2 + r * (x, y).1 + Real.sqrt (1 - r ^ 2) * (x, y).2|
          then (1 : ℝ) else 0) ∂γ) =
        fun x => I1 x * (1 - cdf γ ((μ2p + r * x) / Real.sqrt (1 - r ^ 2)) +
          cdf γ ((μ2m + r * x) / Real.sqrt (1 - r ^ 2))) := by
      ext x; dsimp only; rw [integral_const_mul, hinner]
    rw [hout, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F]; rw [smul_eq_mul]; ring
  have hev : (fun r => bivariateRejectCov μ1 μ2 t r) =ᶠ[𝓝 ρ]
      fun r => (∫ x : ℝ, F r x) - constTerm := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hρ] with r hr
    exact hcov_eq r hr
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  rw [show bivariateRejectDeriv μ1 μ2 t ρ = bivariateRejectDeriv μ1 μ2 t ρ - 0 by ring]
  refine HasDerivAt.sub ?_ (hasDerivAt_const ρ constTerm)
  let δ : ℝ := (1 - |ρ|) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := (1 + |ρ|) / 2
  have hM_lt : M < 1 := by dsimp [M]; linarith
  have h1M : 0 < 1 - M ^ 2 := by
    have hM0 : 0 ≤ M := by dsimp [M]; linarith [abs_nonneg ρ]
    nlinarith
  let D0 : ℝ := (1 - M ^ 2) * Real.sqrt (1 - M ^ 2)
  have hD0 : 0 < D0 := mul_pos h1M (Real.sqrt_pos.mpr h1M)
  let cφ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  let bound : ℝ → ℝ := fun x =>
    cφ / D0 * (2 * (gaussianPDFReal 0 1 x * |x|) + (|μ2p| + |μ2m|) * gaussianPDFReal 0 1 x)
  have hbound_int : Integrable bound :=
    ((integrable_gaussianPDFReal_mul_abs.const_mul 2).add
      ((integrable_gaussianPDFReal 0 1).const_mul (|μ2p| + |μ2m|))).const_mul (cφ / D0)
  have hF_meas : ∀ᶠ r in 𝓝 ρ, AEStronglyMeasurable (F r) volume := by
    refine Eventually.of_forall fun r => ?_
    have hI1 : Measurable I1 :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        measurable_const measurable_const
    have hcdf : Measurable (cdf γ) := (monotone_cdf γ).measurable
    exact ((hI1.mul (measurable_gaussianPDFReal 0 1)).mul
      ((measurable_const.sub (hcdf.comp (by fun_prop : Measurable fun x =>
        (μ2p + r * x) / Real.sqrt (1 - r ^ 2)))).add (hcdf.comp (by fun_prop :
          Measurable fun x => (μ2m + r * x) / Real.sqrt (1 - r ^ 2))))).aestronglyMeasurable
  have hF_int : Integrable (F ρ) volume := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul 3).mono' hF_meas.self_of_nhds
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    have hI1_le : |I1 x| ≤ 1 := by dsimp [I1]; split_ifs <;> norm_num
    have h3 : |1 - cdf γ ((μ2p + ρ * x) / Real.sqrt (1 - ρ ^ 2)) +
        cdf γ ((μ2m + ρ * x) / Real.sqrt (1 - ρ ^ 2))| ≤ 3 := by
      have := cdf_nonneg γ ((μ2p + ρ * x) / Real.sqrt (1 - ρ ^ 2))
      have := cdf_le_one γ ((μ2p + ρ * x) / Real.sqrt (1 - ρ ^ 2))
      have := cdf_nonneg γ ((μ2m + ρ * x) / Real.sqrt (1 - ρ ^ 2))
      have := cdf_le_one γ ((μ2m + ρ * x) / Real.sqrt (1 - ρ ^ 2))
      rw [abs_le]; constructor <;> linarith
    calc |I1 x| * gaussianPDFReal 0 1 x *
          |1 - cdf γ ((μ2p + ρ * x) / Real.sqrt (1 - ρ ^ 2)) +
            cdf γ ((μ2m + ρ * x) / Real.sqrt (1 - ρ ^ 2))|
        ≤ 1 * gaussianPDFReal 0 1 x * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hI1_le (gaussianPDFReal_nonneg 0 1 x))
            h3 (abs_nonneg _) (mul_nonneg zero_le_one (gaussianPDFReal_nonneg 0 1 x))
      _ = 3 * gaussianPDFReal 0 1 x := by ring
  have hF'_meas : AEStronglyMeasurable (F' ρ) volume := by
    have hI1 : Measurable I1 :=
      Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        measurable_const measurable_const
    exact (hI1.mul ((by unfold gRejectAux; fun_prop : Measurable _).neg.add
      (by unfold gRejectAux; fun_prop))).aestronglyMeasurable
  have hball_bound : ∀ r ∈ Metric.ball ρ δ, |r| < M := fun r hr => by
    have hdr := Metric.mem_ball.mp hr
    rw [Real.dist_eq] at hdr
    calc |r| = |(r - ρ) + ρ| := by ring_nf
      _ ≤ |r - ρ| + |ρ| := abs_add_le _ _
      _ < δ + |ρ| := by linarith
      _ = M := by simp only [δ, M]; ring
  have hbound : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball ρ δ, ‖F' r x‖ ≤ bound x := by
    refine ae_of_all _ fun x r hr => ?_
    have hrM : |r| < M := hball_bound r hr
    have hr1 : |r| < 1 := hrM.trans hM_lt
    have h1r : 1 - M ^ 2 ≤ 1 - r ^ 2 := by
      have hsq : r ^ 2 ≤ M ^ 2 := by rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hrM.le 2
      linarith
    have hden_ge : D0 ≤ (1 - r ^ 2) * Real.sqrt (1 - r ^ 2) :=
      mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) (h1M.le.trans h1r)
    have hI1_le : |I1 x| ≤ 1 := by dsimp [I1]; split_ifs <;> norm_num
    rw [Real.norm_eq_abs]; dsimp only [F']; rw [abs_mul]
    calc |I1 x| * |-gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2p x +
          gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2m x|
        ≤ 1 * (|gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2p x| +
            |gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2m x|) := by
          refine mul_le_mul hI1_le ?_ (abs_nonneg _) zero_le_one
          simpa [abs_neg] using abs_add_le
            (-gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2p x)
            (gRejectAux r (Real.sqrt (1 - r ^ 2)) μ2m x)
      _ ≤ bound x := by
          have hp := abs_gRejectAux_le hD0 hr1 hden_ge μ2p x
          have hm := abs_gRejectAux_le hD0 hr1 hden_ge μ2m x
          dsimp [bound, cφ]; linarith
  have hdiff : ∀ᵐ x ∂volume, ∀ r ∈ Metric.ball ρ δ,
      HasDerivAt (fun r' => F r' x) (F' r x) r := by
    refine ae_of_all _ fun x r hr => ?_
    have hr1 : |r| < 1 := (hball_bound r hr).trans hM_lt
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.mp hr1]
    have hσ_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1r).ne'
    have hσ_sq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
    have harg_d : ∀ a : ℝ, HasDerivAt (fun r' => (a + r' * x) / Real.sqrt (1 - r' ^ 2))
        ((x + a * r) / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2))) r := fun a => by
      have hnum : HasDerivAt (fun r' : ℝ => a + r' * x) x r := by
        simpa using ((hasDerivAt_id r).mul_const x).const_add a
      have hden_u : HasDerivAt (fun r' : ℝ => 1 - r' ^ 2) (-2 * r) r := by
        have h := (hasDerivAt_pow 2 r).const_sub 1; convert h using 1; ring
      have hden : HasDerivAt (fun r' : ℝ => Real.sqrt (1 - r' ^ 2))
          (-r / Real.sqrt (1 - r ^ 2)) r := by
        refine (hden_u.sqrt h1r.ne').congr_deriv ?_; field_simp [hσ_ne]
      refine (hnum.div hden hσ_ne).congr_deriv ?_
      change (x * Real.sqrt (1 - r ^ 2) - (a + r * x) * (-r / Real.sqrt (1 - r ^ 2))) /
          Real.sqrt (1 - r ^ 2) ^ 2 = (x + a * r) / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2))
      rw [hσ_sq]; field_simp [h1r.ne', hσ_ne]; linear_combination x * hσ_sq
    have hcdf_d : ∀ a : ℝ, HasDerivAt
        (fun r' => cdf γ ((a + r' * x) / Real.sqrt (1 - r' ^ 2)))
        (gaussianPDFReal 0 1 ((a + r * x) / Real.sqrt (1 - r ^ 2)) *
          ((x + a * r) / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2)))) r := fun a => by
      simpa [Function.comp_def] using
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
          ((a + r * x) / Real.sqrt (1 - r ^ 2))).comp r (harg_d a)
    have hfull := (((hasDerivAt_const r (1 : ℝ)).sub (hcdf_d μ2p)).add
      (hcdf_d μ2m)).const_mul (I1 x * gaussianPDFReal 0 1 x)
    refine hfull.congr_deriv ?_; simp only [F', gRejectAux, zero_sub]; ring
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ρ hδ) hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have heval : (∫ x : ℝ, F' ρ x) = bivariateRejectDeriv μ1 μ2 t ρ := by
    set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
    have hsplit : ∀ x : ℝ, F' ρ x =
        (Iio (-μ1p)).indicator (fun y => -gRejectAux ρ σ μ2p y + gRejectAux ρ σ μ2m y) x +
          (Ioi (-μ1m)).indicator (fun y => -gRejectAux ρ σ μ2p y + gRejectAux ρ σ μ2m y) x := by
      intro x
      have hiff : -z < |μ1 + x| ↔ x < -μ1p ∨ -μ1m < x := by
        rw [lt_abs]
        have h1 : -z < -(μ1 + x) ↔ x < -μ1p := by
          simp only [μ1p]; constructor <;> intro h <;> linarith
        have h2 : -z < μ1 + x ↔ -μ1m < x := by
          simp only [μ1m]; constructor <;> intro h <;> linarith
        rw [h1, h2, or_comm]
      by_cases hx1 : x < -μ1p
      · have hx2 : ¬ (-μ1m < x) := fun h => h.not_gt (hx1.trans (by simp [μ1p, μ1m]; linarith))
        simp [F', I1, hiff.mpr (Or.inl hx1), hx1, hx2, σ]
      · by_cases hx2 : -μ1m < x
        · simp [F', I1, hiff.mpr (Or.inr hx2), hx1, hx2, σ]
        · have hnot : ¬ (-z < |μ1 + x|) := fun h => by
            rcases hiff.mp h with h' | h' <;> contradiction
          simp [F', I1, hnot, hx1, hx2]
    have hg_int : Integrable (fun y => -gRejectAux ρ σ μ2p y + gRejectAux ρ σ μ2m y) :=
      (integrable_gRejectAux hρ μ2p).neg.add (integrable_gRejectAux hρ μ2m)
    simp_rw [hsplit]
    rw [integral_add (hg_int.indicator measurableSet_Iio) (hg_int.indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iio, integral_indicator measurableSet_Ioi]
    have hint_left : ∀ a : ℝ,
        (∫ y in Iio (-μ1p), gRejectAux ρ σ a y) = hRejectAux ρ σ a (-μ1p) := fun a => by
      rw [← integral_Iic_eq_integral_Iio]
      simpa [σ, sub_zero] using integral_Iic_of_hasDerivAt_of_tendsto' (a := -μ1p)
        (fun y _ => hasDerivAt_hRejectAux hρ a y)
        (integrable_gRejectAux hρ a).integrableOn (tendsto_hRejectAux_atBot hρ a)
    have hint_right : ∀ a : ℝ,
        (∫ y in Ioi (-μ1m), gRejectAux ρ σ a y) = -hRejectAux ρ σ a (-μ1m) := fun a => by
      simpa [σ, zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := -μ1m)
        (fun y _ => hasDerivAt_hRejectAux hρ a y)
        (integrable_gRejectAux hρ a).integrableOn (tendsto_hRejectAux_atTop hρ a)
    have hsplit_set : ∀ s : Set ℝ,
        (∫ y in s, (-gRejectAux ρ σ μ2p y + gRejectAux ρ σ μ2m y)) =
          -(∫ y in s, gRejectAux ρ σ μ2p y) + (∫ y in s, gRejectAux ρ σ μ2m y) := fun s => by
      rw [integral_add (f := fun y => -gRejectAux ρ σ μ2p y)
          (g := fun y => gRejectAux ρ σ μ2m y)
          (integrable_gRejectAux hρ μ2p).neg.integrableOn
          (integrable_gRejectAux hρ μ2m).integrableOn, integral_neg]
    rw [hsplit_set (Iio (-μ1p)), hsplit_set (Ioi (-μ1m)),
      hint_left μ2p, hint_left μ2m, hint_right μ2p, hint_right μ2m]
    simp only [hRejectAux, bivariateRejectDeriv, neg_div]
    have hexp_eq : ∀ u v : ℝ,
        ((-u) ^ 2 + 2 * ρ * v * (-u) + v ^ 2) / (2 * (1 - ρ ^ 2)) =
          (u ^ 2 + v ^ 2 - 2 * ρ * u * v) / (2 * (1 - ρ ^ 2)) := fun u v => by ring
    simp only [hexp_eq]; dsimp only [z, μ1m, μ1p, μ2m, μ2p, σ]; ring
  rwa [heval] at hderiv_int

end Papers.arxiv_2207_00926
