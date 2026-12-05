module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import PaperLib.Data.Nat.DoubleFactorial
public import PaperLib.Probability.Distributions.BivariateGaussian
public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Probability.Distributions.HermiteLpNorm
public import PaperLib.Probability.Gaussian.KibbleSlepian.HermiteIdentities
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SpecialFunctions.Mehler
import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Bivariate Gaussian Moments, Poisson–Mehler Expansion, and Binomial–Double-Factorial Identities

This module formalizes the Gaussian probabilistic machinery and the first two main complex
polynomial identities of Paweł J. Szabłowski, *Polynomial identities that involve binomial
coefficients, double and rising factorials and their probabilistic interpretations and proofs*
(`arXiv:2206.02201`), under standard Lean axioms, re-exporting canonical carriers
`ProbabilityTheory.normHermite` and `ProbabilityTheory.bivariateStdGaussianPDFReal` along with
Hermite polynomial identities from `PaperLib`.

## Main declarations

- **Orthonormal Hermite polynomials & correlated standard bivariate normal density**:
  `normHermite` (abbreviation for `ProbabilityTheory.normHermite`), `normHermite_def`,
  `normHermite_zero`, `normHermite_one`,
  `normHermite_neg`, `integral_normHermite_mul_gaussianReal`,
  `integral_normHermite_mul_gaussianPDFReal`,
  `bivariateStdNormalPDF` (abbreviation for `ProbabilityTheory.bivariateStdGaussianPDFReal`),
  `bivariateStdNormalPDF_def`, `bivariateStdNormalPDF_of_mem_Ioo`,
  `bivariateStdNormalPDF_zero`, `bivariateStdNormalPDF_nonneg`,
  `bivariateStdNormalPDF_pos`,
  `bivariateStdGaussian_eq_withDensity`,
  `integral_bivariateStdGaussian_eq_integral_bivariateStdNormalPDF`,
  `integral_bivariateStdNormalPDF`,
  `hasSum_normHermite_bivariateStdNormalPDF`,
  `tsum_normHermite_bivariateStdNormalPDF`.
- **Source statement discrepancy witnesses for the bivariate density and Lancaster prefactor**:
  `bivariateStdNormalPDFLiteral`,
  `bivariateStdNormalPDFLiteral_def`,
  `integral_bivariateStdNormalPDFLiteral`,
  `integral_bivariateStdNormalPDFLiteral_half`,
  `integral_bivariateStdNormalPDFLiteral_half_ne_one`,
  `bivariateStdNormalPDF_zero_zero_one_ne_sq_mul_tsum`,
  `bivariateStdNormalPDFLiteral_zero_zero_one_ne_sq_mul_tsum`.
- **Hermite monomial and translation expansions, Gaussian Hermite moments, and difference moments**:
  `pow_eq_sum_aeval_hermite`, `aeval_hermite_add`,
  `gaussianMomentHermite`, `gaussianMomentHermite_def`,
  `gaussianMomentHermite_zero_left`,
  `gaussianMomentHermite_eq_gaussianHermiteCoeff_div_sqrt`,
  `gaussianMomentHermite_eq_ite`,
  `integral_normHermite_mul_exp_gaussianReal`,
  `hasSum_pow_mul_exp_hermite_moment`,
  `integral_pow_mul_pow_bivariateStdGaussian`,
  `map_sub_bivariateStdGaussian`,
  `integral_exp_mul_sub_bivariateStdGaussian`,
  `integral_sub_pow_bivariateStdGaussian`.
- **Probabilistic derivations on `(-1, 1)` and complex polynomial identities**:
  `factorial_two_mul_div_mul_one_add_pow_of_mem_Ioo`,
  `one_add_pow_eq_sum_choose_mul_choose_of_mem_Ioo`,
  `factorial_two_mul_div_mul_one_add_pow`,
  `one_add_pow_eq_sum_choose_mul_choose`,
  `one_add_pow_eq_sum_choose_mul_ringChoose`.

## Source correspondence

- `main.tex`:
  - `\label{Main}`, assertion i (`\label{G1}`, lines 117–121) and proof (lines 724–760):
    `factorial_two_mul_div_mul_one_add_pow_of_mem_Ioo`,
    `factorial_two_mul_div_mul_one_add_pow`.
  - `\label{Main}`, assertion ii (`\label{G2}`, lines 123–128) and proof (lines 762–792):
    `one_add_pow_eq_sum_choose_mul_choose_of_mem_Ioo`,
    `one_add_pow_eq_sum_choose_mul_choose`,
    `one_add_pow_eq_sum_choose_mul_ringChoose`.
  - `\label{2xN}` (lines 431–434): `bivariateStdNormalPDF`,
    `bivariateStdNormalPDF_of_mem_Ioo`,
    `bivariateStdGaussian_eq_withDensity`,
    `integral_bivariateStdNormalPDF` (repaired normalization), together with
    `bivariateStdNormalPDFLiteral` and
    `integral_bivariateStdNormalPDFLiteral_half_ne_one`.
  - `\label{MN}` (lines 458–469): `normHermite`,
    `hasSum_normHermite_bivariateStdNormalPDF`,
    `tsum_normHermite_bivariateStdNormalPDF` (repaired marginal product),
    together with `bivariateStdNormalPDF_zero_zero_one_ne_sq_mul_tsum`.
  - `\label{ortH}` (lines 478–482): `integral_normHermite_mul_gaussianReal`,
    `integral_normHermite_mul_gaussianPDFReal`.
  - `\label{ExpH}` (lines 537–540, Gaussian case):
    `integral_pow_mul_pow_bivariateStdGaussian`.
  - `\label{Gaussian}`, and `\label{nG}` (lines 546–604):
    `pow_eq_sum_aeval_hermite`, `aeval_hermite_add`,
    `gaussianMomentHermite`, `gaussianMomentHermite_eq_ite`,
    `integral_normHermite_mul_exp_gaussianReal`,
    `hasSum_pow_mul_exp_hermite_moment`,
    `integral_exp_mul_sub_bivariateStdGaussian`,
    `integral_sub_pow_bivariateStdGaussian`.

## Formalization notes

- In equation (3.1) (`\label{2xN}`, line 432), the normalizing denominator of the bivariate standard
  normal density is printed as `2 * π * (1 - ρ ^ 2)` rather than `2 * π * √(1 - ρ ^ 2)`. For
  `ρ = 1 / 2` (`|ρ| < 1`), the literal formula integrates over `ℝ × ℝ` to `(√(3 / 4))⁻¹ ≠ 1`
  (`integral_bivariateStdNormalPDFLiteral_half_ne_one`), whereas the repaired
  density `bivariateStdNormalPDF` integrates to `1` and represents
  `ProbabilityTheory.bivariateStdGaussian` for all `|ρ| < 1`.
- In equation (3.2) (`\label{MN}`, line 459), the marginal prefactor of the Poisson–Mehler
  expansion is printed as `f_N(x) * f_N(x)` instead of `f_N(x) * f_N(y)`. At `ρ = 0`, `x = 0`,
  `y = 1`, the literal right-hand side equals `(2 * π)⁻¹` whereas the joint density equals
  `(2 * π)⁻¹ * exp (-1 / 2)`
  (`bivariateStdNormalPDF_zero_zero_one_ne_sq_mul_tsum`); replacing the second
  factor by `f_N(y)` yields `hasSum_normHermite_bivariateStdNormalPDF`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_02201

open MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Nat

/-! ### 1. Orthonormal Hermite Polynomials, Bivariate Normal Density, and Poisson–Mehler -/


/-- The `n`-th orthonormal probabilists' Hermite polynomial `h_n(x) = H_n(x) / √(n!)` evaluated at
`x : ℝ`, normalized with respect to the standard Gaussian measure `gaussianReal 0 1`. -/
abbrev normHermite (n : ℕ) (x : ℝ) : ℝ := ProbabilityTheory.normHermite n x

/-- Definitional expansion of `normHermite`. -/
theorem normHermite_def (n : ℕ) (x : ℝ) :
    normHermite n x = aeval x (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ) :=
  ProbabilityTheory.normHermite_def n x

/-- Value of `normHermite 0 x = 1`. -/
theorem normHermite_zero (x : ℝ) : normHermite 0 x = 1 :=
  ProbabilityTheory.normHermite_zero x

/-- Value of `normHermite 1 x = x`. -/
theorem normHermite_one (x : ℝ) : normHermite 1 x = x :=
  ProbabilityTheory.normHermite_one x

/-- Parity of the orthonormal Hermite polynomials: `h_n(-x) = (-1)^n h_n(x)`. -/
theorem normHermite_neg (n : ℕ) (x : ℝ) :
    normHermite n (-x) = (-1 : ℝ) ^ n * normHermite n x :=
  ProbabilityTheory.normHermite_neg n x

/-- Orthonormality of `normHermite` under the standard Gaussian measure `gaussianReal 0 1`:
`∫ x, normHermite n x * normHermite m x ∂(gaussianReal 0 1) = δ_{n, m}`. -/
theorem integral_normHermite_mul_gaussianReal (n m : ℕ) :
    ∫ x, normHermite n x * normHermite m x ∂(gaussianReal 0 1) =
      if n = m then 1 else 0 :=
  ProbabilityTheory.integral_normHermite_mul_normHermite_gaussianReal n m

/-- Density-form orthonormality of `normHermite` on `ℝ` against `gaussianPDFReal 0 1`. -/
theorem integral_normHermite_mul_gaussianPDFReal (n m : ℕ) :
    ∫ x, normHermite n x * normHermite m x * gaussianPDFReal 0 1 x =
      if n = m then 1 else 0 := by
  rw [← integral_normHermite_mul_gaussianReal n m,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])

/-- The correlated standard bivariate normal probability density function on `ℝ × ℝ` with
correlation parameter `ρ`, equal to
`f_N(x, y | ρ) = (2 * π * √(1 - ρ^2))⁻¹ * exp (-(x^2 - 2 * ρ * x * y + y^2) / (2 * (1 - ρ^2)))`
for `|ρ| < 1` and `0` otherwise. -/
abbrev bivariateStdNormalPDF (ρ x y : ℝ) : ℝ :=
  ProbabilityTheory.bivariateStdGaussianPDFReal ρ x y

/-- Definitional formula for `bivariateStdNormalPDF`. -/
theorem bivariateStdNormalPDF_def (ρ x y : ℝ) :
    bivariateStdNormalPDF ρ x y =
      if |ρ| < 1 then
        (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
          Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
      else 0 :=
  ProbabilityTheory.bivariateStdGaussianPDFReal_def ρ x y

/-- Explicit formula for `bivariateStdNormalPDF` when `ρ ∈ (-1, 1)`. -/
theorem bivariateStdNormalPDF_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (x y : ℝ) :
    bivariateStdNormalPDF ρ x y =
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) :=
  ProbabilityTheory.bivariateStdGaussianPDFReal_of_mem_Ioo hρ x y

/-- At correlation `ρ = 0`, `bivariateStdNormalPDF 0 x y` factors into the product of two standard
univariate normal densities. -/
theorem bivariateStdNormalPDF_zero (x y : ℝ) :
    bivariateStdNormalPDF 0 x y = gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y :=
  ProbabilityTheory.bivariateStdGaussianPDFReal_zero x y

/-- `bivariateStdNormalPDF ρ x y` is nonnegative for all `ρ, x, y : ℝ`. -/
theorem bivariateStdNormalPDF_nonneg (ρ x y : ℝ) : 0 ≤ bivariateStdNormalPDF ρ x y :=
  ProbabilityTheory.bivariateStdGaussianPDFReal_nonneg ρ x y

/-- `bivariateStdNormalPDF ρ x y` is strictly positive whenever `|ρ| < 1`. -/
theorem bivariateStdNormalPDF_pos {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    0 < bivariateStdNormalPDF ρ x y :=
  ProbabilityTheory.bivariateStdGaussianPDFReal_pos (abs_lt.mp hρ) x y

/-- For `|ρ| < 1`, the standard bivariate Gaussian measure `bivariateStdGaussian ρ` is Lebesgue
measure on `ℝ × ℝ` weighted by `bivariateStdNormalPDF ρ`. -/
theorem bivariateStdGaussian_eq_withDensity {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateStdGaussian ρ =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateStdNormalPDF ρ p.1 p.2)) :=
  ProbabilityTheory.bivariateStdGaussian_eq_withDensity_of_mem_Ioo (abs_lt.mp hρ)

/-- Integration against `bivariateStdGaussian ρ` for `|ρ| < 1` equals Lebesgue integration on
`ℝ × ℝ` against `bivariateStdNormalPDF ρ`. -/
theorem integral_bivariateStdGaussian_eq_integral_bivariateStdNormalPDF {ρ : ℝ} (hρ : |ρ| < 1)
    (f : ℝ × ℝ → ℝ) :
    ∫ p, f p ∂(bivariateStdGaussian ρ) =
      ∫ p : ℝ × ℝ, bivariateStdNormalPDF ρ p.1 p.2 * f p := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateStdNormalPDF ρ p.1 p.2)) := by
    refine (?_ : Measurable fun p : ℝ × ℝ ↦ bivariateStdNormalPDF ρ p.1 p.2).ennreal_ofReal
    simp_rw [bivariateStdNormalPDF_of_mem_Ioo (abs_lt.mp hρ)]; fun_prop
  rw [bivariateStdGaussian_eq_withDensity hρ,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (bivariateStdNormalPDF_nonneg ρ p.1 p.2), smul_eq_mul]

/-- Total-mass normalization of `bivariateStdNormalPDF ρ` on `ℝ × ℝ` for `|ρ| < 1`:
`∫ p : ℝ × ℝ, bivariateStdNormalPDF ρ p.1 p.2 = 1`. -/
theorem integral_bivariateStdNormalPDF {ρ : ℝ} (hρ : |ρ| < 1) :
    (∫ p : ℝ × ℝ, bivariateStdNormalPDF ρ p.1 p.2) = 1 := by
  have h := integral_bivariateStdGaussian_eq_integral_bivariateStdNormalPDF hρ (fun _ ↦ 1)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  exact h.symm

/-- The literal formula printed in equation (3.1) of `arXiv:2206.02201`, with
denominator `2 * π * (1 - ρ^2)` in place of `2 * π * √(1 - ρ^2)`. -/
def bivariateStdNormalPDFLiteral (ρ x y : ℝ) : ℝ :=
  1 / (2 * Real.pi * (1 - ρ ^ 2)) *
    Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))))

/-- Definitional formula for `bivariateStdNormalPDFLiteral`. -/
theorem bivariateStdNormalPDFLiteral_def (ρ x y : ℝ) :
    bivariateStdNormalPDFLiteral ρ x y =
      1 / (2 * Real.pi * (1 - ρ ^ 2)) *
        Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) := rfl

/-- For every `|ρ| < 1`, the literal formula `bivariateStdNormalPDFLiteral ρ` integrates over
`ℝ × ℝ` to `(√(1 - ρ^2))⁻¹`. -/
theorem integral_bivariateStdNormalPDFLiteral {ρ : ℝ} (hρ : |ρ| < 1) :
    (∫ p : ℝ × ℝ, bivariateStdNormalPDFLiteral ρ p.1 p.2) = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
  have hρ2 : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
  have hsq : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 :=
    Real.mul_self_sqrt (sub_pos.mpr hρ2).le
  have hpt : (fun p : ℝ × ℝ ↦ bivariateStdNormalPDFLiteral ρ p.1 p.2) =
      fun p : ℝ × ℝ ↦ (Real.sqrt (1 - ρ ^ 2))⁻¹ * bivariateStdNormalPDF ρ p.1 p.2 := by
    ext p
    rw [bivariateStdNormalPDFLiteral_def, bivariateStdNormalPDF_of_mem_Ioo (abs_lt.mp hρ), neg_div]
    nth_rw 1 [← hsq]; rw [one_div, mul_inv, mul_inv]; ring
  rw [hpt, integral_const_mul, integral_bivariateStdNormalPDF hρ, mul_one]

/-- At `ρ = 1 / 2` (`|ρ| < 1`), the literal formula `bivariateStdNormalPDFLiteral (1 / 2)`
integrates over `ℝ × ℝ` to `(√(3 / 4))⁻¹`. -/
theorem integral_bivariateStdNormalPDFLiteral_half :
    (∫ p : ℝ × ℝ, bivariateStdNormalPDFLiteral (1 / 2) p.1 p.2) = (Real.sqrt (3 / 4))⁻¹ := by
  rw [integral_bivariateStdNormalPDFLiteral (by norm_num : |(1 / 2 : ℝ)| < 1)]; norm_num

/-- Counterexample to unit normalization of the literal formula `bivariateStdNormalPDFLiteral` in
equation (3.1): at `ρ = 1 / 2` (`|ρ| < 1`), its integral over `ℝ × ℝ` is not `1`. -/
theorem integral_bivariateStdNormalPDFLiteral_half_ne_one :
    (∫ p : ℝ × ℝ, bivariateStdNormalPDFLiteral (1 / 2) p.1 p.2) ≠ 1 := by
  rw [integral_bivariateStdNormalPDFLiteral_half]
  intro h
  have h2 : (Real.sqrt (3 / 4)) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) (inv_eq_one.mp h)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)] at h2
  norm_num at h2

/-- Counterexample to the literal `f_N(x) * f_N(x)` prefactor in equation (3.2):
at `ρ = 0` (`|ρ| < 1`), `x = 0`, and `y = 1`, `bivariateStdNormalPDF 0 0 1` differs from
`f_N(0) * f_N(0) * ∑' n, 0^n * h_n(0) * h_n(1)`. -/
theorem bivariateStdNormalPDF_zero_zero_one_ne_sq_mul_tsum :
    bivariateStdNormalPDF 0 0 1 ≠
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 0 *
        ∑' n : ℕ, (0 : ℝ) ^ n * normHermite n 0 * normHermite n 1 := by
  have htsum : (∑' n : ℕ, (0 : ℝ) ^ n * normHermite n 0 * normHermite n 1) = 1 := by
    rw [tsum_eq_single 0]; · simp
    intro n hn; simp [zero_pow hn]
  rw [htsum, mul_one, bivariateStdNormalPDF_zero]
  intro heq
  have h0_pos : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have h1 : gaussianPDFReal 0 1 1 = gaussianPDFReal 0 1 0 := mul_left_cancel₀ h0_pos.ne' heq
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one] at h1
  have hpi_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have harg := Real.exp_injective (mul_left_cancel₀ hpi_pos.ne' h1)
  norm_num at harg

/-- Counterexample to the literal `f_N(x) * f_N(x)` prefactor in equation (3.2)
evaluated against `bivariateStdNormalPDFLiteral` as well: at `ρ = 0`, `x = 0`, `y = 1`, the two
sides still disagree. -/
theorem bivariateStdNormalPDFLiteral_zero_zero_one_ne_sq_mul_tsum :
    bivariateStdNormalPDFLiteral 0 0 1 ≠
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 0 *
        ∑' n : ℕ, (0 : ℝ) ^ n * normHermite n 0 * normHermite n 1 := by
  have heq0 : bivariateStdNormalPDFLiteral 0 0 1 = bivariateStdNormalPDF 0 0 1 := by
    rw [bivariateStdNormalPDFLiteral_def,
      bivariateStdNormalPDF_of_mem_Ioo (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)]
    simp; norm_num
  rw [heq0]; exact bivariateStdNormalPDF_zero_zero_one_ne_sq_mul_tsum

/-- **Poisson–Mehler Lancaster expansion of the standard bivariate normal density**
(`\label{MN}`, repaired): for `|ρ| < 1` and all `x, y : ℝ`,
`∑' n, f_N(x) * f_N(y) * (ρ^n * h_n(x) * h_n(y)) = bivariateStdNormalPDF ρ x y`. -/
theorem hasSum_normHermite_bivariateStdNormalPDF {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasSum
      (fun n : ℕ ↦
        gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
          (ρ ^ n * normHermite n x * normHermite n y))
      (bivariateStdNormalPDF ρ x y) := by
  have hρ2 : ρ ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) hρ two_ne_zero
  have hsub : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ2
  have hbase := (Real.hasSum_hermite_bilinear hρ x y).mul_left
    (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y)
  have hrhs : gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
      (1 / Real.sqrt (1 - ρ ^ 2) *
        Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) =
      bivariateStdNormalPDF ρ x y := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      bivariateStdNormalPDF_of_mem_Ioo (abs_lt.mp hρ)]
    have h2pi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hexp : -(x ^ 2 / 2) + -(y ^ 2 / 2) +
          -((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))) =
        -(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by
      field_simp [hsub.ne']; ring
    have hpref : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        (1 / Real.sqrt (1 - ρ ^ 2)) = (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ := by
      rw [← mul_inv, h2pi_sq, one_div, ← mul_inv]
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2))) *
          (1 / Real.sqrt (1 - ρ ^ 2) *
            Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2)))))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
            (1 / Real.sqrt (1 - ρ ^ 2))) *
            (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2)) *
              Real.exp (-((ρ ^ 2 * (x ^ 2 + y ^ 2) - 2 * ρ * x * y) / (2 * (1 - ρ ^ 2))))) := by
          ring
      _ = (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
            Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) := by
          rw [hpref, ← Real.exp_add, ← Real.exp_add, hexp]
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [normHermite_def, normHermite_def]
  have hfac_sq : Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) = (n.factorial : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)
  congr 1; rw [mul_assoc (ρ ^ n), div_mul_div_comm, hfac_sq]; ring

/-- `tsum` form of the repaired Poisson–Mehler expansion for `|ρ| < 1`. -/
theorem tsum_normHermite_bivariateStdNormalPDF {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y *
        (∑' n : ℕ, ρ ^ n * normHermite n x * normHermite n y) =
      bivariateStdNormalPDF ρ x y := by
  have hpos : 0 < gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y :=
    mul_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (gaussianPDFReal_pos 0 1 y one_ne_zero)
  have hsum : HasSum (fun n : ℕ ↦ ρ ^ n * normHermite n x * normHermite n y)
      ((gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y)⁻¹ * bivariateStdNormalPDF ρ x y) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] using
      (hasSum_normHermite_bivariateStdNormalPDF hρ x y).mul_left
        (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y)⁻¹
  rw [hsum.tsum_eq, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]


/-! ### 2. Hermite Monomial & Translation Expansions, `H_{j,n}`, `m_n(t)`, and Difference Moments -/


/-- **Monomial expansion in probabilists' Hermite polynomials**: for every `j : ℕ` and `x : ℝ`,
`x^j = ∑ m ∈ range (j / 2 + 1), (j! / (2^m * m! * (j - 2m)!)) * H_{j - 2m}(x)`. -/
theorem pow_eq_sum_aeval_hermite (j : ℕ) (x : ℝ) :
    x ^ j =
      ∑ m ∈ Finset.range (j / 2 + 1),
        ((j.factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ) * ((j - 2 * m).factorial : ℝ))) *
          aeval x (Polynomial.hermite (j - 2 * m)) :=
  PaperLib.Polynomial.pow_eq_sum_aeval_hermite_div j x

/-- **Translation (binomial Appell) formula for probabilists' Hermite polynomials**: for every
`n : ℕ` and `x, y : ℝ`,
`H_n(x + y) = ∑ j ∈ range (n + 1), n.choose j * H_j(x) * y ^ (n - j)`. -/
theorem aeval_hermite_add (n : ℕ) (x y : ℝ) :
    aeval (x + y) (Polynomial.hermite n) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * aeval x (Polynomial.hermite j) * y ^ (n - j) := by
  rw [add_comm x y, PaperLib.Polynomial.aeval_add_hermite, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.choose_symm hjn, Nat.sub_sub_self hjn]; ring

/-- The Gaussian monomial-Hermite moment `H_{j, n} = E[X^j h_n(X)]` for `X ~ N(0, 1)`. -/
def gaussianMomentHermite (j n : ℕ) : ℝ :=
  ∫ x, x ^ j * normHermite n x ∂(gaussianReal 0 1)

/-- Definitional formula for `gaussianMomentHermite`. -/
theorem gaussianMomentHermite_def (j n : ℕ) :
    gaussianMomentHermite j n = ∫ x, x ^ j * normHermite n x ∂(gaussianReal 0 1) := rfl

@[simp]
theorem gaussianMomentHermite_zero_left (n : ℕ) :
    gaussianMomentHermite 0 n = if n = 0 then 1 else 0 := by
  have h := integral_normHermite_mul_gaussianReal 0 n
  simp only [normHermite_zero, one_mul, eq_comm (a := (0 : ℕ))] at h
  simpa [gaussianMomentHermite_def] using h

/-- `gaussianMomentHermite j n` equals the `n`-th unnormalized Hermite coefficient of `x ↦ x^j`
divided by `√(n!)`. -/
theorem gaussianMomentHermite_eq_gaussianHermiteCoeff_div_sqrt (j n : ℕ) :
    gaussianMomentHermite j n =
      gaussianHermiteCoeff (fun x : ℝ ↦ x ^ j) n / Real.sqrt (n.factorial : ℝ) := by
  rw [gaussianMomentHermite_def, gaussianHermiteCoeff_apply]
  have hfn : (fun x : ℝ ↦ x ^ j * normHermite n x) =
      fun x : ℝ ↦ (x ^ j * aeval x (Polynomial.hermite n)) * (Real.sqrt (n.factorial : ℝ))⁻¹ := by
    ext x; rw [normHermite_def, div_eq_mul_inv, mul_assoc]
  rw [hfn, integral_mul_const, div_eq_mul_inv]

/-- **Closed-form evaluation of `gaussianMomentHermite`**:
`H_{j, n} = j! / (2^((j - n)/2) * ((j - n)/2)! * √(n!))` when `n ≤ j` and `j - n` is even, and `0`
otherwise. -/
theorem gaussianMomentHermite_eq_ite (j n : ℕ) :
    gaussianMomentHermite j n =
      if n ≤ j ∧ Even (j - n) then
        (j.factorial : ℝ) /
          ((2 : ℝ) ^ ((j - n) / 2) * (((j - n) / 2).factorial : ℝ) *
            Real.sqrt (n.factorial : ℝ))
      else 0 := by
  rw [gaussianMomentHermite_eq_gaussianHermiteCoeff_div_sqrt, gaussianHermiteCoeff_apply]
  have hfn : (fun x : ℝ ↦ x ^ j * aeval x (Polynomial.hermite n)) =
      fun x : ℝ ↦ ∑ m ∈ Finset.range (j / 2 + 1),
        ((j.factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ) * ((j - 2 * m).factorial : ℝ))) *
          (aeval x (Polynomial.hermite (j - 2 * m)) * aeval x (Polynomial.hermite n)) := by
    ext x; rw [pow_eq_sum_aeval_hermite j x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ m ∈ Finset.range (j / 2 + 1),
      Integrable (fun x : ℝ ↦
        ((j.factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ) * ((j - 2 * m).factorial : ℝ))) *
          (aeval x (Polynomial.hermite (j - 2 * m)) * aeval x (Polynomial.hermite n)))
        (gaussianReal 0 1) := fun m _ ↦ by
    have hp : ∀ d : ℕ, MemLp (fun x : ℝ ↦ aeval x (Polynomial.hermite d)) 2 (gaussianReal 0 1) :=
      fun d ↦ by
        simpa only [TauCeti.eval_hermiteℝ] using
          TauCeti.memLp_two_eval_gaussianReal 0 1 (TauCeti.hermiteℝ d)
    exact ((hp (j - 2 * m)).integrable_mul (hp n)).const_mul _
  rw [hfn, integral_finsetSum _ hint]
  simp_rw [integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with hcond
  · rcases hcond with ⟨hnj, ⟨m₀, hm₀⟩⟩
    rw [show (j - n) / 2 = m₀ by omega]
    have hm₀_mem : m₀ ∈ Finset.range (j / 2 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m₀]
    · rw [show j - 2 * m₀ = n by omega, ite_eq_left rfl]
      have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hsqrt_ne : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr n.factorial_pos)).ne'
      have h2m_ne : (2 : ℝ) ^ m₀ ≠ 0 := pow_ne_zero m₀ two_ne_zero
      have hmf_ne : (m₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m₀.factorial_ne_zero
      field_simp [hn_ne, hsqrt_ne, h2m_ne, hmf_ne]
    · intro m hm hne; rw [Finset.mem_range] at hm
      simp [ite_eq_right (by omega : j - 2 * m ≠ n)]
    · intro hnot; exact absurd hm₀_mem hnot
  · rw [Finset.sum_eq_zero, zero_div]
    intro m hm; rw [Finset.mem_range] at hm
    simp [ite_eq_right (fun heq : j - 2 * m = n ↦ hcond ⟨by omega, ⟨m, by omega⟩⟩)]

/-- **Exponential Hermite moment `m_n(t)`**: for all `n : ℕ` and `t : ℝ`,
`∫ x, normHermite n x * exp (t * x) ∂(gaussianReal 0 1) = t^n * exp (t^2 / 2) / √(n!)`. -/
theorem integral_normHermite_mul_exp_gaussianReal (n : ℕ) (t : ℝ) :
    ∫ x, normHermite n x * Real.exp (t * x) ∂(gaussianReal 0 1) =
      t ^ n * Real.exp (t ^ 2 / 2) / Real.sqrt (n.factorial : ℝ) := by
  have hfun : (fun x : ℝ ↦ normHermite n x * Real.exp (t * x)) =
      fun x : ℝ ↦ Real.exp (t ^ 2 / 2) * (normHermite n x * Real.exp (t * x - t ^ 2 / 2)) := by
    ext x; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [hfun, integral_const_mul,
    ProbabilityTheory.integral_normHermite_mul_exp_gaussianReal n t]
  ring

/-- Series identity `∑' n, ρ^n * m_n(t) * m_n(-t) = exp (t^2 * (1 - ρ))` underlying the difference
moment-generating function calculation in Section 3.1, Case 1. -/
theorem hasSum_pow_mul_exp_hermite_moment (ρ t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        ρ ^ n * (∫ x, normHermite n x * Real.exp (t * x) ∂(gaussianReal 0 1)) *
          (∫ y, normHermite n y * Real.exp (-t * y) ∂(gaussianReal 0 1)))
      (Real.exp (t ^ 2 * (1 - ρ))) := by
  simp_rw [integral_normHermite_mul_exp_gaussianReal]
  have hexp_sum : HasSum (fun n : ℕ ↦ Real.exp (t ^ 2) * ((-ρ * t ^ 2) ^ n / (n.factorial : ℝ)))
      (Real.exp (t ^ 2 * (1 - ρ))) := by
    have h0 : HasSum (fun n : ℕ ↦ (-ρ * t ^ 2) ^ n / (n.factorial : ℝ))
        (Real.exp (-ρ * t ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-ρ * t ^ 2)
    have h1 := h0.mul_left (Real.exp (t ^ 2))
    rwa [← Real.exp_add, show t ^ 2 + -ρ * t ^ 2 = t ^ 2 * (1 - ρ) by ring] at h1
  refine hexp_sum.congr_fun fun n ↦ ?_
  have hfac_sq : Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) = (n.factorial : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)
  have hexp_sq : Real.exp (t ^ 2 / 2) * Real.exp ((-t) ^ 2 / 2) = Real.exp (t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow : ρ ^ n * t ^ n * (-t) ^ n = (-ρ * t ^ 2) ^ n := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  exact (calc
    Real.exp (t ^ 2) * ((-ρ * t ^ 2) ^ n / (n.factorial : ℝ))
      = ((-ρ * t ^ 2) ^ n * (Real.exp (t ^ 2 / 2) * Real.exp ((-t) ^ 2 / 2))) /
          (Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) := by
        rw [hexp_sq, hfac_sq]; ring
    _ = ρ ^ n * (t ^ n * Real.exp (t ^ 2 / 2) / Real.sqrt (n.factorial : ℝ)) *
          ((-t) ^ n * Real.exp ((-t) ^ 2 / 2) / Real.sqrt (n.factorial : ℝ)) := by
        rw [← hpow]; ring).symm

/-- **Bivariate Gaussian polynomial cross-moment expansion**: for `ρ ∈ [-1, 1]`
and `m, k : ℕ`,
`E[X^m Y^k] = ∑ j ∈ range (min m k + 1), ρ^j * H_{m, j} * H_{k, j}`. -/
theorem integral_pow_mul_pow_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (m k : ℕ) :
    ∫ p, p.1 ^ m * p.2 ^ k ∂(bivariateStdGaussian ρ) =
      ∑ j ∈ Finset.range (min m k + 1),
        ρ ^ j * gaussianMomentHermite m j * gaussianMomentHermite k j := by
  have hlp : ∀ d : ℕ, MemLp (fun x : ℝ ↦ x ^ d) 2 (gaussianReal 0 1) := fun d ↦ by
    simpa using TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ d)
  rw [integral_mul_bivariateStdGaussian_eq_tsum (hlp m) (hlp k) hρ]
  have hterm : ∀ j : ℕ,
      gaussianHermiteCoeff (fun x : ℝ ↦ x ^ m) j *
          gaussianHermiteCoeff (fun x : ℝ ↦ x ^ k) j / (j.factorial : ℝ) * ρ ^ j =
        ρ ^ j * gaussianMomentHermite m j * gaussianMomentHermite k j := fun j ↦ by
    rw [gaussianMomentHermite_eq_gaussianHermiteCoeff_div_sqrt,
      gaussianMomentHermite_eq_gaussianHermiteCoeff_div_sqrt]
    have hfac_sq : Real.sqrt (j.factorial : ℝ) * Real.sqrt (j.factorial : ℝ) = (j.factorial : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg j.factorial)
    rw [mul_assoc (ρ ^ j), div_mul_div_comm, hfac_sq]; ring
  simp_rw [hterm]
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rcases (by omega : m < j ∨ k < j) with hmj | hkj
  · rw [gaussianMomentHermite_eq_ite m j, ite_eq_right (by omega), mul_zero, zero_mul]
  · rw [gaussianMomentHermite_eq_ite k j, ite_eq_right (by omega), mul_zero]

/-- For `ρ ∈ [-1, 1]`, the difference `p ↦ p.1 - p.2` under `bivariateStdGaussian ρ` has centered
Gaussian law `gaussianReal 0 (Real.toNNReal (2 * (1 - ρ)))`. -/
theorem map_sub_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (bivariateStdGaussian ρ).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      gaussianReal 0 (Real.toNNReal (2 * (1 - ρ))) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by
    simpa only [sq_abs] using pow_le_one₀ (n := 2) (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩)
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  rw [bivariateStdGaussian_def, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + σ * p.2)) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
        Prod.map (fun u : ℝ ↦ (1 - ρ) * u) (fun v : ℝ ↦ (-σ) * v) := by
    ext p; dsimp only [Function.comp_apply, Prod.map]; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ← Measure.conv,
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  simp only [mul_zero, add_zero, mul_one]; congr 1
  apply NNReal.coe_injective
  simp only [NNReal.coe_add, NNReal.coe_mk,
    Real.coe_toNNReal _ (by linarith [hρ.2] : 0 ≤ 2 * (1 - ρ))]
  rw [neg_sq, show σ ^ 2 = 1 - ρ ^ 2 from Real.sq_sqrt (sub_nonneg.mpr hρ2)]; ring

/-- **Difference moment-generating function** of `bivariateStdGaussian ρ`: for `ρ ∈ [-1, 1]` and
`t : ℝ`, `∫ p, exp (t * (p.1 - p.2)) ∂(bivariateStdGaussian ρ) = exp (t^2 * (1 - ρ))`. -/
theorem integral_exp_mul_sub_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    ∫ p, Real.exp (t * (p.1 - p.2)) ∂(bivariateStdGaussian ρ) = Real.exp (t ^ 2 * (1 - ρ)) := by
  have hmeas_sub : Measurable (fun p : ℝ × ℝ ↦ p.1 - p.2) := by fun_prop
  have hmeas_exp : Measurable (fun z : ℝ ↦ Real.exp (t * z)) := by fun_prop
  have hmap : ∫ p, Real.exp (t * (p.1 - p.2)) ∂(bivariateStdGaussian ρ) =
      ∫ z : ℝ, Real.exp (t * z) ∂((bivariateStdGaussian ρ).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) :=
    (integral_map hmeas_sub.aemeasurable hmeas_exp.aestronglyMeasurable).symm
  rw [hmap, map_sub_bivariateStdGaussian hρ]
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := Real.toNNReal (2 * (1 - ρ)))) t
  simp only [mgf] at hmgf
  rw [hmgf, Real.coe_toNNReal _ (by linarith [hρ.2] : 0 ≤ 2 * (1 - ρ))]; congr 1; ring

/-- **Difference moments of `bivariateStdGaussian ρ`**: for `ρ ∈ [-1, 1]` and
`n : ℕ`, `E[(X - Y)^n] = 0` if `n` is odd and `(n! / (n / 2)!) * (1 - ρ)^(n / 2)` if `n` is even.
-/
theorem integral_sub_pow_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    ∫ p, (p.1 - p.2) ^ n ∂(bivariateStdGaussian ρ) =
      if Odd n then 0 else (n.factorial : ℝ) / ((n / 2).factorial : ℝ) * (1 - ρ) ^ (n / 2) := by
  set v : ℝ≥0 := Real.toNNReal (2 * (1 - ρ))
  have hmap : ∫ p, (p.1 - p.2) ^ n ∂(bivariateStdGaussian ρ) =
      ∫ z : ℝ, z ^ n ∂(gaussianReal 0 v) := by
    rw [← map_sub_bivariateStdGaussian hρ, integral_map (by fun_prop) (by fun_prop)]
  rw [hmap]
  split_ifs with hodd
  · rcases hodd with ⟨k, rfl⟩
    simpa [centralMoment, integral_id_gaussianReal] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v k
  · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    rw [← two_mul]
    have hev := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k
    simp only [sub_zero] at hev
    rw [hev, Nat.mul_div_cancel_left k zero_lt_two,
      show (v : ℝ) = 2 * (1 - ρ) from Real.coe_toNNReal _ (by linarith [hρ.2]),
      mul_pow, Nat.cast_factorial_two_mul (R := ℝ) k,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
    ring

/-! ### 3. Probabilistic Proofs on `(-1, 1)` and Complex Polynomial Identities -/

private lemma integral_pow_two_mul_gaussianReal_zero_one (j : ℕ) :
    ∫ u : ℝ, u ^ (2 * j) ∂(gaussianReal 0 1) = ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) := by
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 j
  simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h
  rw [h, ← Nat.intDoubleFactorial_two_mul_sub_one j]

private lemma integral_pow_odd_gaussianReal_zero_one {l : ℕ} (hl : Odd l) :
    ∫ u : ℝ, u ^ l ∂(gaussianReal 0 1) = 0 := by
  rcases hl with ⟨j, rfl⟩
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 j

/-- Probabilistic derivation of assertion (i) for `ρ ∈ (-1, 1)` by evaluating
`E[(X - Y)^(2k)]` under `bivariateStdGaussian (-ρ)` in two ways. -/
theorem factorial_two_mul_div_mul_one_add_pow_of_mem_Ioo (k : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 + ρ) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℝ) * (1 + ρ) ^ (2 * k - 2 * j) * (1 - ρ ^ 2) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℝ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℝ) := by
  have hnegρ : -ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hρ2 : 0 ≤ 1 - ρ ^ 2 := by
    have hlt : ρ ^ 2 < 1 := by
      simpa [sq_abs] using pow_lt_one₀ (abs_nonneg ρ) (abs_lt.mpr ⟨hρ.1, hρ.2⟩) two_ne_zero
    linarith
  have hlhs : ∫ p, (p.1 - p.2) ^ (2 * k) ∂(bivariateStdGaussian (-ρ)) =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 + ρ) ^ k := by
    rw [integral_sub_pow_bivariateStdGaussian hnegρ (2 * k),
      ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul k)),
      Nat.mul_div_cancel_left k zero_lt_two, sub_neg_eq_add]
  rw [← hlhs, bivariateStdGaussian_def, integral_map (by fun_prop) (by fun_prop)]
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  simp_rw [show Real.sqrt (1 - (-ρ) ^ 2) = σ by rw [neg_sq]]
  have hexpand : (fun p : ℝ × ℝ ↦ (p.1 - (-ρ * p.1 + σ * p.2)) ^ (2 * k)) =
      fun p : ℝ × ℝ ↦ ∑ l ∈ Finset.range (2 * k + 1),
        (((2 * k).choose l : ℝ) * (1 + ρ) ^ (2 * k - l) * (-σ) ^ l) *
          (p.1 ^ (2 * k - l) * p.2 ^ l) := by
    ext p; rw [show p.1 - (-ρ * p.1 + σ * p.2) = (-σ * p.2) + ((1 + ρ) * p.1) by ring, add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, mul_pow]; ring
  have hint : ∀ l ∈ Finset.range (2 * k + 1),
      Integrable (fun p : ℝ × ℝ ↦
        (((2 * k).choose l : ℝ) * (1 + ρ) ^ (2 * k - l) * (-σ) ^ l) *
          (p.1 ^ (2 * k - l) * p.2 ^ l))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun l _ ↦
    ((TauCeti.integrable_pow_gaussianReal 0 1 (2 * k - l)).mul_prod
      (TauCeti.integrable_pow_gaussianReal 0 1 l)).const_mul _
  rw [hexpand, integral_finsetSum _ hint]
  have hprod_split : (∑ l ∈ Finset.range (2 * k + 1),
        ∫ p : ℝ × ℝ, (((2 * k).choose l : ℝ) * (1 + ρ) ^ (2 * k - l) * (-σ) ^ l) *
          (p.1 ^ (2 * k - l) * p.2 ^ l) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ∑ l ∈ Finset.range (2 * k + 1),
        (((2 * k).choose l : ℝ) * (1 + ρ) ^ (2 * k - l) * (-σ) ^ l) *
          ((∫ u : ℝ, u ^ (2 * k - l) ∂(gaussianReal 0 1)) *
            (∫ v : ℝ, v ^ l ∂(gaussianReal 0 1))) :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [integral_const_mul, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (fun u : ℝ ↦ u ^ (2 * k - l)) (fun v : ℝ ↦ v ^ l)]
  rw [hprod_split]
  have hsub_range : (∑ l ∈ Finset.range (2 * k + 1),
        (((2 * k).choose l : ℝ) * (1 + ρ) ^ (2 * k - l) * (-σ) ^ l) *
          ((∫ u : ℝ, u ^ (2 * k - l) ∂(gaussianReal 0 1)) *
            (∫ v : ℝ, v ^ l ∂(gaussianReal 0 1)))) =
      ∑ l ∈ (Finset.range (k + 1)).image (fun j : ℕ ↦ 2 * j),
        (((2 * k).choose l : ℝ) * (1 + ρ) ^ (2 * k - l) * (-σ) ^ l) *
          ((∫ u : ℝ, u ^ (2 * k - l) ∂(gaussianReal 0 1)) *
            (∫ v : ℝ, v ^ l ∂(gaussianReal 0 1))) := by
    symm; refine Finset.sum_subset ?_ ?_
    · intro l hl; rcases Finset.mem_image.mp hl with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj ⊢; omega
    · intro l hl hnot; rw [Finset.mem_range] at hl
      rcases Nat.even_or_odd l with ⟨j, rfl⟩ | hodd
      · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), two_mul j⟩) hnot
      · rw [integral_pow_odd_gaussianReal_zero_one hodd, mul_zero, mul_zero]
  rw [hsub_range, Finset.sum_image (fun j₁ _ j₂ _ heq ↦ by omega)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub_int : 2 * (k : ℤ) - 2 * (j : ℤ) - 1 = 2 * ((k - j : ℕ) : ℤ) - 1 := by omega
  have hσ_pow : (-σ) ^ (2 * j) = (1 - ρ ^ 2) ^ j := by
    rw [neg_pow, Even.neg_one_pow (even_two_mul j), one_mul, pow_mul, Real.sq_sqrt hρ2]
  rw [integral_pow_two_mul_gaussianReal_zero_one j,
    show 2 * k - 2 * j = 2 * (k - j) by omega,
    integral_pow_two_mul_gaussianReal_zero_one (k - j), ← hsub_int, hσ_pow]; ring

private lemma hermite_cross_coeff_eq {k n m : ℕ} (hn : n ≤ k) (hm : m ≤ k - n) :
    let s := n + 2 * m
    ((2 * k).choose s : ℝ) *
      ((s.factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) *
      (((2 * k - s).factorial : ℝ) /
        ((2 : ℝ) ^ (k - n - m) * ((k - n - m).factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) =
    ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 / (2 : ℝ) ^ k) *
      (2 : ℝ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ) := by
  intro s
  have hsqrt_sq : Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) = (n.factorial : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg n.factorial)
  have hch_2k : ((2 * k).choose s : ℝ) * (s.factorial : ℝ) * ((2 * k - s).factorial : ℝ) =
      ((2 * k).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ 2 * k)
  have hch_kn : (k.choose n : ℝ) * (n.factorial : ℝ) * ((k - n).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have hch_knm : ((k - n).choose m : ℝ) * (m.factorial : ℝ) * ((k - n - m).factorial : ℝ) =
      ((k - n).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hpow2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (k - n - m) * (2 : ℝ) ^ n = (2 : ℝ) ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hknmf_ne : ((k - n - m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (k - n - m).factorial_ne_zero
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have h2knm_ne : (2 : ℝ) ^ (k - n - m) ≠ 0 := pow_ne_zero (k - n - m) two_ne_zero
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hlhs_div : ((2 * k).choose s : ℝ) *
      ((s.factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) *
      (((2 * k - s).factorial : ℝ) /
        ((2 : ℝ) ^ (k - n - m) * ((k - n - m).factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) =
      ((2 * k).factorial : ℝ) /
        ((2 : ℝ) ^ m * (2 : ℝ) ^ (k - n - m) * (m.factorial : ℝ) *
          ((k - n - m).factorial : ℝ) * (n.factorial : ℝ)) := by
    rw [mul_assoc (((2 * k).choose s : ℝ)), div_mul_div_comm, ← mul_div_assoc,
      ← mul_assoc (((2 * k).choose s : ℝ)), hch_2k]; congr 1
    calc
      (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ) *
          ((2 : ℝ) ^ (k - n - m) * ((k - n - m).factorial : ℝ) * Real.sqrt (n.factorial : ℝ))
        = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - n - m) * (m.factorial : ℝ) *
            ((k - n - m).factorial : ℝ) *
            (Real.sqrt (n.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) := by ring
      _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (k - n - m) * (m.factorial : ℝ) *
            ((k - n - m).factorial : ℝ) * (n.factorial : ℝ) := by rw [hsqrt_sq]
  have hden_ne : (2 : ℝ) ^ m * (2 : ℝ) ^ (k - n - m) * (m.factorial : ℝ) *
      ((k - n - m).factorial : ℝ) * (n.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2m_ne h2knm_ne) hmf_ne) hknmf_ne) hnf_ne
  rw [hlhs_div, div_eq_iff hden_ne]
  have hrhs_mul : ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 / (2 : ℝ) ^ k) *
        (2 : ℝ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ) *
        ((2 : ℝ) ^ m * (2 : ℝ) ^ (k - n - m) * (m.factorial : ℝ) *
          ((k - n - m).factorial : ℝ) * (n.factorial : ℝ)) =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 / (2 : ℝ) ^ k) *
        (((2 : ℝ) ^ m * (2 : ℝ) ^ (k - n - m) * (2 : ℝ) ^ n) *
          ((k.choose n : ℝ) * (n.factorial : ℝ) *
            (((k - n).choose m : ℝ) * (m.factorial : ℝ) * ((k - n - m).factorial : ℝ)))) := by
    ring
  rw [hrhs_mul, hpow2, hch_knm, hch_kn]; field_simp [hkf_ne, h2k_ne]

private lemma sum_choose_mul_choose_reindex (k : ℕ) (ρ : ℝ) :
    (∑ n ∈ Finset.range (k + 1),
        ∑ m ∈ Finset.range (k - n + 1),
          (2 * ρ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ)) =
      ∑ j ∈ Finset.range (2 * k + 1),
        ∑ m ∈ Finset.range (j / 2 + 1),
          (2 * ρ) ^ (j - 2 * m) * (k.choose (j - 2 * m) : ℝ) *
            ((k + 2 * m - j).choose m : ℝ) := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (k + 1)).sigma fun n ↦ Finset.range (k - n + 1)
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range (2 * k + 1)).sigma fun j ↦ Finset.range (j / 2 + 1)
  let ψ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦ ⟨p.1 + 2 * p.2, p.2⟩
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun q ↦
    (2 * ρ) ^ (q.1 - 2 * q.2) * (k.choose (q.1 - 2 * q.2) : ℝ) *
      ((k + 2 * q.2 - q.1).choose q.2 : ℝ)
  have hψ_inj : Set.InjOn ψ S := by
    intro ⟨n₁, m₁⟩ _ ⟨n₂, m₂⟩ _ heq
    simp only [ψ, Sigma.mk.inj_iff, heq_eq_eq] at heq
    have hm_eq : m₁ = m₂ := heq.2
    have hn_eq : n₁ = n₂ := by omega
    subst hm_eq hn_eq; rfl
  have hψ_sub : S.image ψ ⊆ T := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨⟨n, m⟩, hnm, rfl⟩
    simp only [S, T, ψ, Finset.mem_sigma, Finset.mem_range] at hnm ⊢
    exact ⟨by omega, by omega⟩
  have hψ_zero : ∀ q ∈ T, q ∉ S.image ψ → g q = 0 := by
    rintro ⟨j, m⟩ hq hnot
    simp only [T, Finset.mem_sigma, Finset.mem_range] at hq
    by_cases hjk : j - 2 * m ≤ k
    · by_cases hmk : m ≤ k + 2 * m - j
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨⟨j - 2 * m, m⟩, ?_, ?_⟩
        · simp only [S, Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
        · simp only [ψ]; congr 1; omega
      · simp only [g, Nat.choose_eq_zero_of_lt (not_le.mp hmk), Nat.cast_zero, mul_zero]
    · simp only [g, Nat.choose_eq_zero_of_lt (not_le.mp hjk), Nat.cast_zero, mul_zero, zero_mul]
  rw [Finset.sum_sigma' (Finset.range (k + 1)) (fun n ↦ Finset.range (k - n + 1)),
    Finset.sum_sigma' (Finset.range (2 * k + 1)) (fun j ↦ Finset.range (j / 2 + 1))]
  change (∑ p ∈ S, (2 * ρ) ^ p.1 * (k.choose p.1 : ℝ) * ((k - p.1).choose p.2 : ℝ)) =
    ∑ q ∈ T, g q
  rw [← Finset.sum_subset hψ_sub hψ_zero, Finset.sum_image hψ_inj]
  refine Finset.sum_congr rfl fun ⟨n, m⟩ hnm ↦ ?_
  simp only [S, Finset.mem_sigma, Finset.mem_range] at hnm
  simp only [ψ, g, show n + 2 * m - 2 * m = n by omega,
    show k + 2 * m - (n + 2 * m) = k - n by omega]

/-- Probabilistic derivation of assertion (ii) for `ρ ∈ (-1, 1)` by expanding
`E[(X - Y)^(2k)]` under `bivariateStdGaussian (-ρ)` into cross-moments `E[X^s Y^(2k - s)]` and
evaluating via `gaussianMomentHermite`. -/
theorem one_add_pow_eq_sum_choose_mul_choose_of_mem_Ioo (k : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + ρ) ^ k =
      (1 / (2 : ℝ) ^ k) *
        ∑ j ∈ Finset.range (2 * k + 1),
          ∑ m ∈ Finset.range (j / 2 + 1),
            (2 * ρ) ^ (j - 2 * m) * (k.choose (j - 2 * m) : ℝ) *
              ((k + 2 * m - j).choose m : ℝ) := by
  have hnegρ : -ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hlhs : ∫ p, (p.1 - p.2) ^ (2 * k) ∂(bivariateStdGaussian (-ρ)) =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 + ρ) ^ k := by
    rw [integral_sub_pow_bivariateStdGaussian hnegρ (2 * k),
      ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul k)),
      Nat.mul_div_cancel_left k zero_lt_two, sub_neg_eq_add]
  have hbin : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (2 * k)) =
      fun p : ℝ × ℝ ↦ ∑ s ∈ Finset.range (2 * k + 1),
        ((-1 : ℝ) ^ s * ((2 * k).choose s : ℝ)) * (p.1 ^ s * p.2 ^ (2 * k - s)) := by
    ext p
    rw [← (even_two_mul k).neg_pow (p.1 - p.2), show -(p.1 - p.2) = (-p.1) + p.2 by ring, add_pow]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [neg_pow]; ring
  have hlp : ∀ d : ℕ, MemLp (fun x : ℝ ↦ x ^ d) 2 (gaussianReal 0 1) := fun d ↦ by
    simpa using TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ d)
  have hint : ∀ s ∈ Finset.range (2 * k + 1),
      Integrable (fun p : ℝ × ℝ ↦
        ((-1 : ℝ) ^ s * ((2 * k).choose s : ℝ)) * (p.1 ^ s * p.2 ^ (2 * k - s)))
        (bivariateStdGaussian (-ρ)) := fun s _ ↦
    (((hlp s).comp_measurePreserving
        (measurePreserving_fst_bivariateStdGaussian (-ρ))).integrable_mul
      ((hlp (2 * k - s)).comp_measurePreserving
        (measurePreserving_snd_bivariateStdGaussian hnegρ))).const_mul _
  rw [hbin, integral_finsetSum _ hint] at hlhs
  simp_rw [integral_const_mul, integral_pow_mul_pow_bivariateStdGaussian hnegρ] at hlhs
  have hext_inner : ∀ s ∈ Finset.range (2 * k + 1),
      (∑ n ∈ Finset.range (min s (2 * k - s) + 1),
          (-ρ) ^ n * gaussianMomentHermite s n * gaussianMomentHermite (2 * k - s) n) =
        ∑ n ∈ Finset.range (k + 1),
          (-ρ) ^ n * gaussianMomentHermite s n * gaussianMomentHermite (2 * k - s) n := by
    intro s hs; rw [Finset.mem_range] at hs
    refine Finset.sum_subset (by intro n hn; rw [Finset.mem_range] at hn ⊢; omega) ?_
    intro n _ hn_not; rw [Finset.mem_range, not_lt] at hn_not
    rcases (by omega : s < n ∨ 2 * k - s < n) with hsn | hksn
    · rw [gaussianMomentHermite_eq_ite s n, ite_eq_right (by omega), mul_zero, zero_mul]
    · rw [gaussianMomentHermite_eq_ite (2 * k - s) n, ite_eq_right (by omega), mul_zero]
  have hlhs2 : (∑ s ∈ Finset.range (2 * k + 1),
        ((-1 : ℝ) ^ s * ((2 * k).choose s : ℝ)) *
          ∑ n ∈ Finset.range (k + 1),
            (-ρ) ^ n * gaussianMomentHermite s n * gaussianMomentHermite (2 * k - s) n) =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 + ρ) ^ k := by
    rw [← hlhs]; exact Finset.sum_congr rfl fun s hs ↦ by rw [hext_inner s hs]
  simp_rw [Finset.mul_sum] at hlhs2; rw [Finset.sum_comm] at hlhs2
  have hinner_n : ∀ n ∈ Finset.range (k + 1),
      (∑ s ∈ Finset.range (2 * k + 1),
          ((-1 : ℝ) ^ s * ((2 * k).choose s : ℝ)) *
            ((-ρ) ^ n * gaussianMomentHermite s n * gaussianMomentHermite (2 * k - s) n)) =
        (((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 / (2 : ℝ) ^ k)) *
          ∑ m ∈ Finset.range (k - n + 1),
            (2 * ρ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ) := by
    intro n hn; rw [Finset.mem_range] at hn
    have hsub_s : (∑ s ∈ Finset.range (2 * k + 1),
          ((-1 : ℝ) ^ s * ((2 * k).choose s : ℝ)) *
            ((-ρ) ^ n * gaussianMomentHermite s n * gaussianMomentHermite (2 * k - s) n)) =
        ∑ s ∈ (Finset.range (k - n + 1)).image (fun m : ℕ ↦ n + 2 * m),
          ((-1 : ℝ) ^ s * ((2 * k).choose s : ℝ)) *
            ((-ρ) ^ n * gaussianMomentHermite s n * gaussianMomentHermite (2 * k - s) n) := by
      symm; refine Finset.sum_subset ?_ ?_
      · intro s hs; rcases Finset.mem_image.mp hs with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm ⊢; omega
      · intro s hs hnot; rw [Finset.mem_range] at hs
        by_cases h1 : n ≤ s ∧ Even (s - n)
        · by_cases h2 : n ≤ 2 * k - s ∧ Even (2 * k - s - n)
          · rcases h1.2 with ⟨m, hm⟩
            exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), by omega⟩) hnot
          · rw [gaussianMomentHermite_eq_ite (2 * k - s) n, ite_eq_right h2, mul_zero, mul_zero]
        · rw [gaussianMomentHermite_eq_ite s n, ite_eq_right h1, mul_zero, zero_mul, mul_zero]
    rw [hsub_s, Finset.sum_image (fun m₁ _ m₂ _ heq ↦ by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    set s : ℕ := n + 2 * m
    have hs1 : n ≤ s ∧ Even (s - n) := ⟨by omega, ⟨m, by omega⟩⟩
    have hs2 : n ≤ 2 * k - s ∧ Even (2 * k - s - n) := ⟨by omega, ⟨k - n - m, by omega⟩⟩
    rw [gaussianMomentHermite_eq_ite s n, ite_eq_left hs1,
      gaussianMomentHermite_eq_ite (2 * k - s) n, ite_eq_left hs2,
      show (s - n) / 2 = m by omega, show (2 * k - s - n) / 2 = k - n - m by omega]
    have hsign : (-1 : ℝ) ^ s * (-ρ) ^ n = ρ ^ n := by
      dsimp only [s]
      rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, neg_eq_neg_one_mul ρ, mul_pow,
        ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hcoeff := hermite_cross_coeff_eq (by omega : n ≤ k) (by omega : m ≤ k - n)
    dsimp only at hcoeff
    calc
      ((-1 : ℝ) ^ s * ((2 * k).choose s : ℝ)) *
          ((-ρ) ^ n *
            ((s.factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) *
            (((2 * k - s).factorial : ℝ) /
              ((2 : ℝ) ^ (k - n - m) * ((k - n - m).factorial : ℝ) *
                Real.sqrt (n.factorial : ℝ))))
        = ((-1 : ℝ) ^ s * (-ρ) ^ n) *
            (((2 * k).choose s : ℝ) *
              ((s.factorial : ℝ) /
                ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) *
              (((2 * k - s).factorial : ℝ) /
                ((2 : ℝ) ^ (k - n - m) * ((k - n - m).factorial : ℝ) *
                  Real.sqrt (n.factorial : ℝ)))) := by ring
      _ = ρ ^ n *
            (((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 / (2 : ℝ) ^ k) *
              (2 : ℝ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ)) := by rw [hsign, hcoeff]
      _ = ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 / (2 : ℝ) ^ k) *
            ((2 * ρ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ)) := by rw [mul_pow]; ring
  have hlhs3 : (((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 / (2 : ℝ) ^ k)) *
        (∑ n ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.range (k - n + 1),
            (2 * ρ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ)) =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) * (1 + ρ) ^ k := by
    rw [Finset.mul_sum, ← hlhs2]
    exact (Finset.sum_congr rfl fun n hn ↦ hinner_n n hn).symm
  have hfac_ratio_ne : ((2 * k).factorial : ℝ) / (k.factorial : ℝ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero)
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have hcancel : (1 + ρ) ^ k = (1 / (2 : ℝ) ^ k) *
      ∑ n ∈ Finset.range (k + 1),
        ∑ m ∈ Finset.range (k - n + 1),
          (2 * ρ) ^ n * (k.choose n : ℝ) * ((k - n).choose m : ℝ) :=
    mul_left_cancel₀ hfac_ratio_ne (by linarith [hlhs3])
  rw [hcancel, sum_choose_mul_choose_reindex k ρ]



private lemma eval_eq_complex_of_eval_ofReal_Ioo_eq (P Q : ℂ[X])
    (h : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, P.eval (r : ℂ) = Q.eval (r : ℂ)) (ρ : ℂ) :
    P.eval ρ = Q.eval ρ := by
  have hinf : ((fun r : ℝ ↦ (r : ℂ)) '' Set.Ioo (-1 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).image Complex.ofReal_injective.injOn
  have hsub : (fun r : ℝ ↦ (r : ℂ)) '' Set.Ioo (-1 : ℝ) 1 ⊆
      { z : ℂ | P.eval z = Q.eval z } := by rintro _ ⟨r, hr, rfl⟩; exact h r hr
  rw [Polynomial.eq_of_infinite_eval_eq P Q (hinf.mono hsub)]

/-- **Assertion (i) of the main identity** over `ℂ`: for all `k : ℕ` and `ρ : ℂ`,
`((2k)! / k!) * (1 + ρ)^k =
  ∑ j ∈ range (k + 1), (2k).choose (2j) * (1 + ρ)^(2k - 2j) * (1 - ρ^2)^j *
    (2j - 1)!! * (2k - 2j - 1)!!`,
lifted to all `ρ : ℂ` from the bivariate Gaussian moment identity on `(-1, 1)`. -/
theorem factorial_two_mul_div_mul_one_add_pow (k : ℕ) (ρ : ℂ) :
    ((2 * k).factorial : ℂ) / (k.factorial : ℂ) * (1 + ρ) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℂ) * (1 + ρ) ^ (2 * k - 2 * j) * (1 - ρ ^ 2) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℂ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℂ) := by
  let P : ℂ[X] := C (((2 * k).factorial : ℂ) / (k.factorial : ℂ)) * (1 + X) ^ k
  let Q : ℂ[X] := ∑ j ∈ Finset.range (k + 1),
    C (((2 * k).choose (2 * j) : ℂ)) * (1 + X) ^ (2 * k - 2 * j) * (1 - X ^ 2) ^ j *
      C (((2 * (j : ℤ) - 1).doubleFactorial : ℂ)) *
      C (((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℂ))
  have heval_P : ∀ z : ℂ, P.eval z =
      ((2 * k).factorial : ℂ) / (k.factorial : ℂ) * (1 + z) ^ k := fun z ↦ by simp [P]
  have heval_Q : ∀ z : ℂ, Q.eval z =
      ∑ j ∈ Finset.range (k + 1),
        ((2 * k).choose (2 * j) : ℂ) * (1 + z) ^ (2 * k - 2 * j) * (1 - z ^ 2) ^ j *
          ((2 * (j : ℤ) - 1).doubleFactorial : ℂ) *
          ((2 * (k : ℤ) - 2 * (j : ℤ) - 1).doubleFactorial : ℂ) := fun z ↦ by
    simp [Q, ← coe_aeval_eq_eval]
  rw [← heval_P ρ, ← heval_Q ρ]
  refine eval_eq_complex_of_eval_ofReal_Ioo_eq P Q (fun r hr ↦ ?_) ρ
  rw [heval_P, heval_Q]
  have hcast := congrArg (Complex.ofReal : ℝ → ℂ)
    (factorial_two_mul_div_mul_one_add_pow_of_mem_Ioo k hr)
  push_cast at hcast; exact hcast

/-- **Assertion (ii) of the main identity** over `ℂ`: for all `k : ℕ` and `ρ : ℂ`,
`(1 + ρ)^k = (1 / 2^k) * ∑ j ∈ range (2k + 1), ∑ m ∈ range (j / 2 + 1),
  (2ρ)^(j - 2m) * k.choose (j - 2m) * (k + 2m - j).choose m`,
lifted to all `ρ : ℂ` from the bivariate Gaussian Hermite cross-moment identity on `(-1, 1)`. -/
theorem one_add_pow_eq_sum_choose_mul_choose (k : ℕ) (ρ : ℂ) :
    (1 + ρ) ^ k =
      (1 / (2 : ℂ) ^ k) *
        ∑ j ∈ Finset.range (2 * k + 1),
          ∑ m ∈ Finset.range (j / 2 + 1),
            (2 * ρ) ^ (j - 2 * m) * (k.choose (j - 2 * m) : ℂ) *
              ((k + 2 * m - j).choose m : ℂ) := by
  let P : ℂ[X] := (1 + X) ^ k
  let Q : ℂ[X] := C (1 / (2 : ℂ) ^ k) *
    ∑ j ∈ Finset.range (2 * k + 1),
      ∑ m ∈ Finset.range (j / 2 + 1),
        (2 * X) ^ (j - 2 * m) * C (k.choose (j - 2 * m) : ℂ) *
          C ((k + 2 * m - j).choose m : ℂ)
  have heval_P : ∀ z : ℂ, P.eval z = (1 + z) ^ k := fun z ↦ by simp [P]
  have heval_Q : ∀ z : ℂ, Q.eval z =
      (1 / (2 : ℂ) ^ k) *
        ∑ j ∈ Finset.range (2 * k + 1),
          ∑ m ∈ Finset.range (j / 2 + 1),
            (2 * z) ^ (j - 2 * m) * (k.choose (j - 2 * m) : ℂ) *
              ((k + 2 * m - j).choose m : ℂ) := fun z ↦ by
    simp [Q, ← coe_aeval_eq_eval, map_ofNat]
  rw [← heval_P ρ, ← heval_Q ρ]
  refine eval_eq_complex_of_eval_ofReal_Ioo_eq P Q (fun r hr ↦ ?_) ρ
  rw [heval_P, heval_Q]
  have hcast := congrArg (Complex.ofReal : ℝ → ℂ)
    (one_add_pow_eq_sum_choose_mul_choose_of_mem_Ioo k hr)
  push_cast at hcast; exact hcast

/-- Companion form of assertion (ii) using `Ring.choose` on `ℂ` for the upper
argument `k - j + 2m`, agreeing term-by-term with `one_add_pow_eq_sum_choose_mul_choose`. -/
theorem one_add_pow_eq_sum_choose_mul_ringChoose (k : ℕ) (ρ : ℂ) :
    (1 + ρ) ^ k =
      (1 / (2 : ℂ) ^ k) *
        ∑ j ∈ Finset.range (2 * k + 1),
          ∑ m ∈ Finset.range (j / 2 + 1),
            (2 * ρ) ^ (j - 2 * m) * (k.choose (j - 2 * m) : ℂ) *
              Ring.choose ((k : ℂ) - (j : ℂ) + 2 * (m : ℂ)) m := by
  rw [one_add_pow_eq_sum_choose_mul_choose k ρ]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  by_cases hjk : j - 2 * m ≤ k
  · have harg : (k : ℂ) - (j : ℂ) + 2 * (m : ℂ) = ((k + 2 * m - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : j ≤ k + 2 * m)]; push_cast; ring
    rw [harg, Ring.choose_natCast]
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hjk), Nat.cast_zero, mul_zero, zero_mul, zero_mul]


end Papers.arxiv_2206_02201
