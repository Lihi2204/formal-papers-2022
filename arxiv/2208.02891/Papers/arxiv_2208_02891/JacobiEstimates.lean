module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jebalia, Abderrazek Karoui, "A
   Stable Jacobi polynomials based least squares regression estimator associated with an ANOVA
   decomposition model", arXiv:2208.02891, https://arxiv.org/abs/2208.02891. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02891.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiFourierBessel

import PaperLib.Analysis.OrthogonalPolynomials.JacobiMaximum
import PaperLib.Analysis.SpecialFunctions.GammaBatir
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 2 Jacobi, Bessel, and Gamma Estimates (`arXiv:2208.02891`)

This module formalizes Section 2 of `arXiv:2208.02891` under standard Lean axioms:

1. Fourier–Bessel transforms of symmetric orthonormal Jacobi polynomials `pTilde α m` against
   the weight `wAlpha α`, the Bessel upper bound `|J_μ(x)| ≤ |x|^μ / (2^μ Γ(μ + 1))` for all
   `μ ≥ -1/2` and `x ∈ ℝ`, and Batir's double-sided Gamma bounds
   (`Gamma_add_one_le_batir`, `batir_le_Gamma_add_one`, `lm:useful`).
2. Tight double-sided bounds `(CAlpha α ^ 2)⁻¹ ≤ hAlpha α 0 ≤ 2 * π` across both `α ≥ 0` and
   `-1/2 ≤ α < 0` (`lm:h`).
3. Uniform sup-norm bounds on `pTilde α k` over `[-1, 1]` for `k = 0`, `α = -1/2`, and
   `α > -1/2`, `k ≥ 1` (`prop:boundsalpha`).
4. Partial-sum bounds
   `∑_{k=0}^N ‖pTilde α k‖_∞ ≤ η_α (N + 1)^{α + 3/2} / (α + 3/2)` (`bound_Sum`).

## Source correspondence

* `Paper1_Jebalia_Karoui_2022.tex` (lines 193–391):
  `\label{lm:useful}`, `\label{bound_Sum}`.
-/

public section

namespace Papers.arxiv_2208_02891

open MeasureTheory Polynomial
open scoped BigOperators Nat

noncomputable section

/-! ### 1. Lemma 1: Fourier–Bessel Identities, Bessel Bounds, and Batir Bounds -/

section Lemma1

private lemma intervalIntegral_congr_Ioo_neg_one_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} (h : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_exp_mul_pTilde_mul_wAlpha_eq (α : ℝ) (m : ℕ) (x : ℝ) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * (((pTilde α m).eval y : ℝ) : ℂ) *
          ((wAlpha α y : ℝ) : ℂ) =
      ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((Polynomial.orthonormalJacobiPoly α α m).eval y : ℝ) : ℂ) *
          ((Polynomial.jacobiWeight α α y : ℝ) : ℂ) := by
  refine intervalIntegral_congr_Ioo_neg_one_one fun y hy ↦ ?_
  rw [pTilde_def, wAlpha_eq_jacobiWeight hy]

/-- Fourier–Bessel integral identity for symmetric orthonormal Jacobi polynomials (`0 < x`). -/
theorem integral_exp_mul_pTilde_mul_wAlpha {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (m : ℕ)
    (hm : 1 ≤ m ∨ -(1 / 2 : ℝ) < α) {x : ℝ} (hx : 0 < x) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * (((pTilde α m).eval y : ℝ) : ℂ) *
          ((wAlpha α y : ℝ) : ℂ) =
      Complex.I ^ m * (Real.sqrt Real.pi : ℂ) *
        (Real.sqrt (2 * (m : ℝ) + 2 * α + 1) : ℂ) *
        (Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) : ℂ) *
        ((Real.besselJ ((m : ℝ) + α + 1 / 2) x / x ^ (α + 1 / 2) : ℝ) : ℂ) := by
  rw [intervalIntegral_exp_mul_pTilde_mul_wAlpha_eq]
  exact Polynomial.integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight hα m hm hx

/-- Negative-frequency Fourier–Bessel identity for symmetric orthonormal Jacobi polynomials
(`x < 0`). -/
theorem integral_exp_mul_pTilde_mul_wAlpha_neg {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (m : ℕ)
    (hm : 1 ≤ m ∨ -(1 / 2 : ℝ) < α) {x : ℝ} (hx : x < 0) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * (((pTilde α m).eval y : ℝ) : ℂ) *
          ((wAlpha α y : ℝ) : ℂ) =
      (-1 : ℂ) ^ m * Complex.I ^ m * (Real.sqrt Real.pi : ℂ) *
        (Real.sqrt (2 * (m : ℝ) + 2 * α + 1) : ℂ) *
        (Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) : ℂ) *
        ((Real.besselJ ((m : ℝ) + α + 1 / 2) |x| / |x| ^ (α + 1 / 2) : ℝ) : ℂ) := by
  rw [intervalIntegral_exp_mul_pTilde_mul_wAlpha_eq]
  exact Polynomial.integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight_neg hα m hm hx

/-- Complex Fourier–Bessel identity for symmetric orthonormal Jacobi polynomials (`x ≠ 0`). -/
theorem integral_exp_mul_pTilde_mul_wAlpha_complex {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (m : ℕ)
    (hm : 1 ≤ m ∨ -(1 / 2 : ℝ) < α) {x : ℝ} (hx : x ≠ 0) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) * (((pTilde α m).eval y : ℝ) : ℂ) *
          ((wAlpha α y : ℝ) : ℂ) =
      Complex.I ^ m * (Real.sqrt Real.pi : ℂ) *
        (Real.sqrt (2 * (m : ℝ) + 2 * α + 1) : ℂ) *
        (Real.sqrt (Real.Gamma ((m : ℝ) + 2 * α + 1) / Real.Gamma ((m : ℝ) + 1)) : ℂ) *
        (Complex.besselJ ((m : ℝ) + α + 1 / 2 : ℂ) (x : ℂ) /
          (x : ℂ) ^ ((α + 1 / 2 : ℝ) : ℂ)) := by
  rw [intervalIntegral_exp_mul_pTilde_mul_wAlpha_eq]
  exact Polynomial.integral_exp_mul_orthonormalJacobiPoly_mul_jacobiWeight_complex hα m hm hx

/-- Chebyshev degree-zero Fourier–Bessel identity (`α = -1 / 2`, `m = 0`) for all `x : ℝ`. -/
theorem integral_exp_mul_pTilde_neg_half_zero (x : ℝ) :
    ∫ y in (-1 : ℝ)..1,
        Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) *
          (((pTilde (-(1 / 2 : ℝ)) 0).eval y : ℝ) : ℂ) *
          ((wAlpha (-(1 / 2 : ℝ)) y : ℝ) : ℂ) =
      (Real.sqrt Real.pi * Real.besselJ 0 x : ℂ) := by
  rw [intervalIntegral_exp_mul_pTilde_mul_wAlpha_eq]
  exact Polynomial.integral_exp_mul_orthonormalJacobiPoly_neg_half_zero x

/-- Zero-frequency integral of `pTilde α m * wAlpha α` over `[-1, 1]` for `-1 < α`. -/
theorem integral_pTilde_mul_wAlpha {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∫ y in (-1 : ℝ)..1, (pTilde α m).eval y * wAlpha α y =
      if m = 0 then Real.sqrt (hAlpha α 0) else 0 := by
  have hrew : ∫ y in (-1 : ℝ)..1, (pTilde α m).eval y * wAlpha α y =
      ∫ y in (-1 : ℝ)..1,
        (Polynomial.orthonormalJacobiPoly α α m).eval y * Polynomial.jacobiWeight α α y := by
    refine intervalIntegral_congr_Ioo_neg_one_one fun y hy ↦ ?_
    rw [pTilde_def, wAlpha_eq_jacobiWeight hy]
  rw [hrew, Polynomial.integral_orthonormalJacobiPoly_mul_jacobiWeight hα m, hAlpha_def]

private lemma abs_besselJ_pos_le {μ x : ℝ} (hμ : -(1 / 2 : ℝ) ≤ μ) (hx : 0 < x) :
    |Real.besselJ μ x| ≤ x ^ μ / (2 ^ μ * Real.Gamma (μ + 1)) := by
  rcases eq_or_lt_of_le hμ with rfl | hμlt
  · rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, Real.besselJ_neg_one_half hx, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hcos : Real.sqrt (2 / (Real.pi * x)) * |Real.cos x| ≤
        Real.sqrt (2 / (Real.pi * x)) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one x)
    refine hcos.trans_eq ?_
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx.le,
      Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hxne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    rw [Real.sqrt_div two_pos.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp [hxne, hpine, h2ne]
  · have h := Real.abs_besselJ_le_div_Gamma (by linarith : (-1 : ℝ) / 2 < μ) hx
    rwa [Real.div_rpow hx.le two_pos.le, div_div] at h

/-- Upper bound `‖Complex.besselJ μ x‖ ≤ |x|^μ / (2^μ Γ(μ + 1))` for all `μ ≥ -1 / 2` and
`x : ℝ`. -/
theorem norm_complex_besselJ_le_abs_rpow_div_Gamma {μ : ℝ} (hμ : -(1 / 2 : ℝ) ≤ μ) (x : ℝ) :
    ‖Complex.besselJ (μ : ℂ) (x : ℂ)‖ ≤ |x| ^ μ / (2 ^ μ * Real.Gamma (μ + 1)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxp : 0 < |x| := abs_pos.mpr hx.ne
    have hx2 : x / 2 ≤ 0 := by linarith
    have hneg2 : (-(x / 2 : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) / 2 := by
      rw [abs_of_neg hx]; push_cast; ring
    have hsq : -((x : ℂ) / 2) ^ 2 = -(((|x| : ℝ) : ℂ) / 2) ^ 2 := by
      have hnegx : (x : ℂ) = -((|x| : ℝ) : ℂ) := by
        rw [abs_of_neg hx]; push_cast; ring
      nth_rw 1 [hnegx]; ring
    have hcpow : ((x : ℂ) / 2) ^ (μ : ℂ) =
        (((|x| : ℝ) : ℂ) / 2) ^ (μ : ℂ) * Complex.exp (Real.pi * Complex.I * (μ : ℂ)) := by
      have hx2c : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hx2c, Complex.ofReal_cpow_of_nonpos hx2 (μ : ℂ), hneg2]
    have hbess : Complex.besselJ (μ : ℂ) (x : ℂ) =
        Complex.exp (Real.pi * Complex.I * (μ : ℂ)) *
          Complex.besselJ (μ : ℂ) ((|x| : ℝ) : ℂ) := by
      rw [Complex.besselJ_def]
      dsimp only
      rw [hcpow, hsq]
      ring
    have hexp_norm : ‖Complex.exp (Real.pi * Complex.I * (μ : ℂ))‖ = 1 := by
      rw [show (Real.pi : ℂ) * Complex.I * (μ : ℂ) = ((Real.pi * μ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hbess, norm_mul, hexp_norm, one_mul, ← Real.ofReal_besselJ_of_pos μ hxp,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_besselJ_pos_le hμ hxp
  · rw [Complex.ofReal_zero, Complex.besselJ_zero, abs_zero]
    split_ifs with hμ0
    · have hμr : μ = 0 := Complex.ofReal_eq_zero.mp hμ0
      simp [hμr]
    · have hμr : μ ≠ 0 := fun h ↦ hμ0 (by rw [h, Complex.ofReal_zero])
      rw [Real.zero_rpow hμr, zero_div, norm_zero]
  · rw [← Real.ofReal_besselJ_of_pos μ hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    exact abs_besselJ_pos_le hμ hx

/-- Lemma 1(2): `|J_μ(x)| ≤ |x|^μ / (2^μ Γ(μ + 1))` for all
`μ ≥ -1 / 2` and `x ∈ ℝ`. -/
theorem abs_besselJ_le_abs_rpow_div_Gamma {μ : ℝ} (hμ : -(1 / 2 : ℝ) ≤ μ) (x : ℝ) :
    |Real.besselJ μ x| ≤ |x| ^ μ / (2 ^ μ * Real.Gamma (μ + 1)) := by
  rw [Real.besselJ_eq_re]
  exact (Complex.abs_re_le_norm _).trans (norm_complex_besselJ_le_abs_rpow_div_Gamma hμ x)

/-- Lemma 1(3) upper bound: Batir's upper bound for `Γ(x + 1)`. -/
theorem Gamma_add_one_le_batir {x : ℝ} (hx : -(1 / 2 : ℝ) < x) :
    Real.Gamma (x + 1) ≤ Real.sqrt (2 * Real.pi) * ((x + 1 / 2) / Real.exp 1) ^ (x + 1 / 2) :=
  Real.Gamma_le_batir hx

/-- Lemma 1(3) lower bound: Batir's lower bound for `Γ(x + 1)`. -/
theorem batir_le_Gamma_add_one {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (2 * Real.exp 1) * ((x + 1 / 2) / Real.exp 1) ^ (x + 1 / 2) ≤ Real.Gamma (x + 1) :=
  Real.batir_le_Gamma hx

end Lemma1

/-! ### 2. Lemma 2: Bounds for `hAlpha α 0` -/

section Lemma2

private lemma CAlpha_pos {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) : 0 < CAlpha α := by
  rw [CAlpha_def]
  exact Real.rpow_pos_of_pos (mul_pos (div_pos Real.pi_pos (Real.exp_pos 2)) (by linarith)) _

private lemma CAlpha_sq_eq {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) :
    CAlpha α ^ 2 = Real.sqrt (Real.pi * (α + 3 / 4)) / Real.exp 1 := by
  have hB : 0 < Real.pi / Real.exp 2 * (α + 3 / 4) :=
    mul_pos (div_pos Real.pi_pos (Real.exp_pos 2)) (by linarith)
  rw [CAlpha_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hB.le]
  norm_num [← Real.sqrt_eq_rpow]
  rw [show Real.pi / Real.exp 2 * (α + 3 / 4) =
      (Real.pi * (α + 3 / 4)) / (Real.exp 1) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num; ring,
    Real.sqrt_div (mul_nonneg Real.pi_pos.le (by linarith)),
    Real.sqrt_sq (Real.exp_pos 1).le]

private lemma inv_hAlpha_zero_eq_Gamma {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) :
    (hAlpha α 0)⁻¹ =
      Real.Gamma (2 * α + 2) / ((2 : ℝ) ^ (2 * α + 1) * (Real.Gamma (α + 1)) ^ 2) := by
  rw [hAlpha_zero_eq (by linarith), ProbabilityTheory.beta,
    show α + 1 + (α + 1) = 2 * α + 2 by ring, sq]
  field_simp

private lemma rpow_add_half {a : ℝ} (ha : 0 < a) (b : ℝ) :
    a ^ (b + 1 / 2) = a ^ b * Real.sqrt a := by
  rw [Real.rpow_add ha, ← Real.sqrt_eq_rpow]

private lemma exp_three_halves :
    Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.sqrt (Real.exp 1) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.exp_add, Real.sqrt_eq_rpow, Real.exp_one_rpow]

private lemma batir_sq_le_Gamma_sq {α : ℝ} (hα : 0 ≤ α) :
    2 * Real.exp 1 * ((α + 1 / 2) / Real.exp 1) ^ (2 * α + 1) ≤ Real.Gamma (α + 1) ^ 2 := by
  have hsq := pow_le_pow_left₀ (by positivity) (batir_le_Gamma_add_one hα) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (by positivity)] at hsq
  rwa [show (α + 1 / 2) * ((2 : ℕ) : ℝ) = 2 * α + 1 by push_cast; ring] at hsq

private lemma inv_CAlpha_sq_le_hAlpha_zero_nonneg {α : ℝ} (hα : 0 ≤ α) :
    (CAlpha α ^ 2)⁻¹ ≤ hAlpha α 0 := by
  have hCpos : 0 < CAlpha α := CAlpha_pos (by linarith)
  have hhpos : 0 < hAlpha α 0 := hAlpha_pos (by linarith) 0
  rw [inv_le_comm₀ (pow_pos hCpos 2) hhpos]
  rw [inv_hAlpha_zero_eq_Gamma (by linarith), CAlpha_sq_eq (by linarith)]
  have hnum : Real.Gamma (2 * α + 2) ≤
      Real.sqrt (2 * Real.pi) * ((2 * α + 3 / 2) / Real.exp 1) ^ (2 * α + 3 / 2) := by
    have h := Gamma_add_one_le_batir (x := 2 * α + 1) (by linarith)
    rwa [show (2 * α + 1) + 1 = 2 * α + 2 by ring,
      show (2 * α + 1) + 1 / 2 = 2 * α + 3 / 2 by ring] at h
  have ha12_pos : 0 < α + 1 / 2 := by linarith
  have ha34_pos : 0 < α + 3 / 4 := by linarith
  have hden2 : (2 : ℝ) ^ (2 * α + 1) * (2 * Real.exp 1) *
      ((α + 1 / 2) / Real.exp 1) ^ (2 * α + 1) ≤
      (2 : ℝ) ^ (2 * α + 1) * (Real.Gamma (α + 1)) ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (batir_sq_le_Gamma_sq hα) (Real.rpow_nonneg two_pos.le _)
  have hden_pos : 0 < (2 : ℝ) ^ (2 * α + 1) * (2 * Real.exp 1) *
      ((α + 1 / 2) / Real.exp 1) ^ (2 * α + 1) := by positivity
  have hstep1 : Real.Gamma (2 * α + 2) / ((2 : ℝ) ^ (2 * α + 1) * (Real.Gamma (α + 1)) ^ 2) ≤
      Real.sqrt (2 * Real.pi) * ((2 * α + 3 / 2) / Real.exp 1) ^ (2 * α + 3 / 2) /
        ((2 : ℝ) ^ (2 * α + 1) * (2 * Real.exp 1) *
          ((α + 1 / 2) / Real.exp 1) ^ (2 * α + 1)) :=
    div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (div_nonneg (by linarith) (Real.exp_pos 1).le) _)) hnum hden_pos hden2
  have hexp_bound : ((α + 3 / 4) / (α + 1 / 2)) ^ (2 * α + 1) ≤ Real.exp (1 / 2) := by
    have hadd : (α + 3 / 4) / (α + 1 / 2) ≤ Real.exp ((1 / 2) / (2 * α + 1)) := by
      have hid : (α + 3 / 4) / (α + 1 / 2) = (1 / 2) / (2 * α + 1) + 1 := by
        field_simp [ha12_pos.ne', (by linarith : (2 * α + 1 : ℝ) ≠ 0)]
        ring
      rw [hid]
      exact Real.add_one_le_exp _
    have hrp := Real.rpow_le_rpow (by positivity) hadd (by linarith : (0 : ℝ) ≤ 2 * α + 1)
    rwa [← Real.exp_mul, div_mul_cancel₀ _ (by linarith : (2 * α + 1 : ℝ) ≠ 0)] at hrp
  have hrewrite : Real.sqrt (2 * Real.pi) * ((2 * α + 3 / 2) / Real.exp 1) ^ (2 * α + 3 / 2) /
        ((2 : ℝ) ^ (2 * α + 1) * (2 * Real.exp 1) *
          ((α + 1 / 2) / Real.exp 1) ^ (2 * α + 1)) =
      Real.sqrt (Real.pi * (α + 3 / 4)) / Real.exp (3 / 2) *
        ((α + 3 / 4) / (α + 1 / 2)) ^ (2 * α + 1) := by
    have h2 : (2 * α + 3 / 2) / Real.exp 1 = 2 * ((α + 3 / 4) / Real.exp 1) := by ring
    rw [h2, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow ha34_pos.le (Real.exp_pos 1).le,
      Real.div_rpow ha12_pos.le (Real.exp_pos 1).le,
      Real.div_rpow ha34_pos.le ha12_pos.le,
      show (2 * α + 3 / 2 : ℝ) = (2 * α + 1) + 1 / 2 by ring,
      rpow_add_half two_pos, rpow_add_half ha34_pos, rpow_add_half (Real.exp_pos 1)]
    rw [exp_three_halves, Real.sqrt_mul two_pos.le, Real.sqrt_mul Real.pi_pos.le]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hstep2 : Real.sqrt (Real.pi * (α + 3 / 4)) / Real.exp (3 / 2) *
        ((α + 3 / 4) / (α + 1 / 2)) ^ (2 * α + 1) ≤
      Real.sqrt (Real.pi * (α + 3 / 4)) / Real.exp (3 / 2) * Real.exp (1 / 2) := by
    gcongr
  have hexp_simpl : Real.sqrt (Real.pi * (α + 3 / 4)) / Real.exp (3 / 2) * Real.exp (1 / 2) =
      Real.sqrt (Real.pi * (α + 3 / 4)) / Real.exp 1 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.exp_add]
    field_simp [(Real.exp_pos 1).ne', (Real.exp_pos (1 / 2 : ℝ)).ne']
  exact hstep1.trans (hrewrite ▸ hstep2.trans_eq hexp_simpl)

private lemma two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log (1 + u) - Real.log (1 - u) := by
  let ψ : ℝ → ℝ := fun v ↦ Real.log (1 + v) - Real.log (1 - v) - 2 * v
  have hderiv : ∀ v ∈ Set.Ioo 0 u, HasDerivAt ψ
      (1 / (1 + v) + 1 / (1 - v) - 2) v := by
    intro v hv
    have h1p : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + v)) v := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 v := (hasDerivAt_id v).const_add 1
      simpa [one_div] using hlin.log (by linarith [hv.1, hv.2])
    have h1m : HasDerivAt (fun x ↦ Real.log (1 - x)) (-1 / (1 - v)) v := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) v := (hasDerivAt_id v).const_sub 1
      simpa [neg_div] using hlin.log (by linarith [hv.1, hv.2, hu1])
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 v := by
      simpa using (hasDerivAt_id v).const_mul 2
    exact ((h1p.sub h1m).sub h2).congr_deriv (by ring)
  have hcont : ContinuousOn ψ (Set.Icc 0 u) := by
    refine ((ContinuousOn.log ?_ ?_).sub (ContinuousOn.log ?_ ?_)).sub ?_
    · fun_prop
    · intro v hv; exact ne_of_gt (by linarith [hv.1])
    · fun_prop
    · intro v hv; exact ne_of_gt (by linarith [hv.2, hu1])
    · fun_prop
  have hdiff : DifferentiableOn ℝ ψ (interior (Set.Icc 0 u)) := by
    intro v hv; rw [interior_Icc] at hv
    exact (hderiv v hv).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn ψ (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff fun v hv ↦ ?_
    rw [interior_Icc] at hv
    rw [(hderiv v hv).deriv]
    have hp1 : 0 < 1 + v := by linarith [hv.1]
    have hm1 : 0 < 1 - v := by linarith [hv.2, hu1]
    have hid : 1 / (1 + v) + 1 / (1 - v) - 2 = 2 * v ^ 2 / ((1 + v) * (1 - v)) := by
      field_simp [hp1.ne', hm1.ne']; ring
    rw [hid]
    exact div_nonneg (mul_nonneg zero_le_two (sq_nonneg v)) (mul_pos hp1 hm1).le
  have h0 : ψ 0 ≤ ψ u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  linarith

private lemma antitoneOn_binet_g :
    AntitoneOn (fun t : ℝ ↦ 1 / (24 * t) - 1 / (6 * (t + 1)) + 1 / (180 * (t + 1) ^ 3))
      (Set.Icc (1 / 2 : ℝ) 1) := by
  let g : ℝ → ℝ := fun t ↦ 1 / (24 * t) - 1 / (6 * (t + 1)) + 1 / (180 * (t + 1) ^ 3)
  change AntitoneOn g (Set.Icc (1 / 2 : ℝ) 1)
  have hderiv : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
      HasDerivAt g (-(1 / (24 * t ^ 2)) + 1 / (6 * (t + 1) ^ 2) - 1 / (60 * (t + 1) ^ 4)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 / (24 * x)) (-(1 / (24 * t ^ 2))) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id' t).const_mul 24)
        (mul_ne_zero (by norm_num) ht0.ne')
      refine hd.congr_deriv ?_
      field_simp [ht0.ne']; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 / (6 * (x + 1))) (-(1 / (6 * (t + 1) ^ 2))) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).div
        (((hasDerivAt_id' t).add_const 1).const_mul 6) (mul_ne_zero (by norm_num) ht1.ne')
      refine hd.congr_deriv ?_
      field_simp [ht1.ne']; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ 1 / (180 * (x + 1) ^ 3))
        (-(1 / (60 * (t + 1) ^ 4))) t := by
      have hadd : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id' t).add_const 1
      have hpow : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 3) (↑3 * (t + 1) ^ (3 - 1) * 1) t :=
        hadd.pow 3
      have hd := (hasDerivAt_const t (1 : ℝ)).div (hpow.const_mul 180)
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht1.ne'))
      refine hd.congr_deriv ?_
      field_simp [ht1.ne']; ring
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  have hcont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
    · exact continuousOn_const.div (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.1])
    · exact continuousOn_const.div (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.1])
    · exact continuousOn_const.div (by fun_prop) fun t ht ↦ by
        have ht1 : 0 < t + 1 := by linarith [ht.1]
        positivity
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc (1 / 2 : ℝ) 1)) := by
    intro t ht; rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2 : ℝ) 1) hcont hdiff fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hderiv t ht).deriv]
  have ht0 : 0 < t := by linarith [ht.1]
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  have hsq : 24 * t ^ 2 ≤ 6 * (t + 1) ^ 2 := by nlinarith [ht.2]
  have hinv : 1 / (6 * (t + 1) ^ 2) ≤ 1 / (24 * t ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
  have hpos3 : 0 ≤ 1 / (60 * (t + 1) ^ 4) := by positivity
  linarith

private lemma monotoneOn_binet_phi :
    MonotoneOn (fun t : ℝ ↦
      (1 / 2 : ℝ) * (Real.log (t - 1 / 4) - Real.log t) +
        (2 * t + 1) * (Real.log (t + 1) - Real.log t)) (Set.Icc (1 / 2 : ℝ) 1) := by
  let phi : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (Real.log (t - 1 / 4) - Real.log t) +
      (2 * t + 1) * (Real.log (t + 1) - Real.log t)
  change MonotoneOn phi (Set.Icc (1 / 2 : ℝ) 1)
  have hderiv : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
      HasDerivAt phi (1 / (8 * t * (t - 1 / 4)) + 2 * (Real.log (t + 1) - Real.log t) -
        (2 * t + 1) / (t * (t + 1))) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have ht14 : 0 < t - 1 / 4 := by linarith [ht.1]
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have hlog14 : HasDerivAt (fun x ↦ Real.log (x - 1 / 4)) (t - 1 / 4)⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 4 : ℝ)).log ht14.ne'
    have hlog0 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hlog1 : HasDerivAt (fun x ↦ Real.log (x + 1)) (t + 1)⁻¹ t := by
      simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).log ht1.ne'
    have hA : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (Real.log (x - 1 / 4) - Real.log x))
        ((1 / 2 : ℝ) * ((t - 1 / 4)⁻¹ - t⁻¹)) t := (hlog14.sub hlog0).const_mul _
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 1
    have hB : HasDerivAt (fun x ↦ (2 * x + 1) * (Real.log (x + 1) - Real.log x))
        (2 * (Real.log (t + 1) - Real.log t) + (2 * t + 1) * ((t + 1)⁻¹ - t⁻¹)) t :=
      hlin.mul (hlog1.sub hlog0)
    have h14_eq : (1 / 2 : ℝ) * ((t - 1 / 4)⁻¹ - t⁻¹) = 1 / (8 * t * (t - 1 / 4)) := by
      set u := 4 * t - 1
      have hu : u ≠ 0 := by dsimp [u]; linarith [ht.1]
      have hid : t - 1 / 4 = u / 4 := by dsimp [u]; ring
      rw [hid]; field_simp [ht0.ne', hu]; dsimp [u]; ring
    have h1_eq : (2 * t + 1) * ((t + 1)⁻¹ - t⁻¹) = -((2 * t + 1) / (t * (t + 1))) := by
      field_simp [ht0.ne', ht1.ne']; ring
    refine (hA.add hB).congr_deriv ?_
    rw [h14_eq, h1_eq]
    ring
  have hcont : ContinuousOn phi (Set.Icc (1 / 2 : ℝ) 1) := by
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact ContinuousOn.log (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.1])
      · exact ContinuousOn.log continuousOn_id fun t ht ↦ ne_of_gt (by linarith [ht.1])
    · refine ContinuousOn.mul (by fun_prop) (ContinuousOn.sub ?_ ?_)
      · exact ContinuousOn.log (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.1])
      · exact ContinuousOn.log continuousOn_id fun t ht ↦ ne_of_gt (by linarith [ht.1])
  have hdiff : DifferentiableOn ℝ phi (interior (Set.Icc (1 / 2 : ℝ) 1)) := by
    intro t ht; rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) 1) hcont hdiff fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hderiv t ht).deriv]
  have ht0 : 0 < t := by linarith [ht.1]
  have ht14 : 0 < t - 1 / 4 := by linarith [ht.1]
  have ht1 : 0 < t + 1 := by linarith [ht.1]
  have h2t1 : 0 < 2 * t + 1 := by linarith [ht.1]
  have hlog_ge : 2 / (2 * t + 1) ≤ Real.log (t + 1) - Real.log t := by
    have hu := two_mul_le_log_one_add_div_one_sub (u := 1 / (2 * t + 1))
      (by positivity) (by rw [div_lt_one h2t1]; linarith [ht.1])
    have h1p : 1 + 1 / (2 * t + 1) = 2 * (t + 1) / (2 * t + 1) := by
      field_simp [h2t1.ne']; ring
    have h1m : 1 - 1 / (2 * t + 1) = 2 * t / (2 * t + 1) := by
      field_simp [h2t1.ne']; ring
    have hlogeq : Real.log (1 + 1 / (2 * t + 1)) - Real.log (1 - 1 / (2 * t + 1)) =
        Real.log (t + 1) - Real.log t := by
      rw [h1p, h1m, Real.log_div (by positivity) h2t1.ne',
        Real.log_div (by positivity) h2t1.ne',
        Real.log_mul two_ne_zero ht1.ne', Real.log_mul two_ne_zero ht0.ne']
      ring
    rw [hlogeq, ← mul_div_assoc, mul_one] at hu
    exact hu
  have h4log : 4 / (2 * t + 1) ≤ 2 * (Real.log (t + 1) - Real.log t) := by
    have h := mul_le_mul_of_nonneg_left hlog_ge zero_le_two
    rwa [show (2 : ℝ) * (2 / (2 * t + 1)) = 4 / (2 * t + 1) by ring] at h
  have hnum_nonneg : 0 ≤ (3 - 2 * t) * (1 - t) :=
    mul_nonneg (by linarith [ht.2]) (by linarith [ht.2])
  have hden_pos : 0 < 8 * t * (t - 1 / 4) * (t + 1) * (2 * t + 1) := by positivity
  have halg : 1 / (8 * t * (t - 1 / 4)) + 4 / (2 * t + 1) - (2 * t + 1) / (t * (t + 1)) =
      (3 - 2 * t) * (1 - t) / (8 * t * (t - 1 / 4) * (t + 1) * (2 * t + 1)) := by
    set u := 4 * t - 1
    have hu : u ≠ 0 := by dsimp [u]; linarith [ht.1]
    have hid : t - 1 / 4 = u / 4 := by dsimp [u]; ring
    rw [hid]
    field_simp [ht0.ne', ht1.ne', h2t1.ne', hu]
    dsimp [u]; ring
  linarith [div_nonneg hnum_nonneg hden_pos.le]

private lemma numeric_binet_bound :
    (14453 : ℝ) / 4860 < Real.log (9 * Real.pi / Real.sqrt 2) := by
  have hrhs_pos : 0 < 9 * Real.pi / Real.sqrt 2 := by positivity
  rw [Real.lt_log_iff_exp_lt hrhs_pos]
  have hexp_split : Real.exp (14453 / 4860) = Real.exp 1 ^ 3 * Real.exp (-(127 / 4860)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; norm_num
  have hexp_neg : Real.exp (-(127 / 4860)) ≤ 4860 / 4987 := by
    have h1 : (4987 : ℝ) / 4860 ≤ Real.exp (127 / 4860) := by
      linarith [Real.add_one_le_exp (127 / 4860 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hupper : Real.exp (14453 / 4860) < 2.7182818286 ^ 3 * (4860 / 4987) := by
    rw [hexp_split]
    have hcube : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    calc Real.exp 1 ^ 3 * Real.exp (-(127 / 4860))
        ≤ Real.exp 1 ^ 3 * (4860 / 4987) := by gcongr
      _ < 2.7182818286 ^ 3 * (4860 / 4987) := by gcongr
  have hsq : (2.7182818286 ^ 3 * (4860 / 4987) : ℝ) ^ 2 < (9 * Real.pi / Real.sqrt 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt two_pos.le]
    have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 :=
      pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
    nlinarith
  have hlt_sq : Real.exp (14453 / 4860) ^ 2 < (9 * Real.pi / Real.sqrt 2) ^ 2 :=
    (pow_lt_pow_left₀ hupper (Real.exp_pos _).le (by norm_num)).trans hsq
  exact lt_of_pow_lt_pow_left₀ 2 hrhs_pos.le hlt_sq

private lemma inv_CAlpha_sq_le_hAlpha_zero_neg {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (hα0 : α < 0) :
    (CAlpha α ^ 2)⁻¹ ≤ hAlpha α 0 := by
  have hCpos : 0 < CAlpha α := CAlpha_pos hα
  have hhpos : 0 < hAlpha α 0 := hAlpha_pos (by linarith) 0
  rw [inv_le_comm₀ (pow_pos hCpos 2) hhpos]
  set s : ℝ := α + 1
  have hs_lo : 1 / 2 ≤ s := by dsimp [s]; linarith
  have hs_hi : s < 1 := by dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s + 1 := by linarith
  have hs14_pos : 0 < s - 1 / 4 := by linarith
  have ha34_pos : 0 < α + 3 / 4 := by linarith
  rw [← Real.log_le_log_iff (inv_pos.mpr hhpos) (pow_pos hCpos 2)]
  have hinv_eq : (hAlpha α 0)⁻¹ =
      Real.Gamma (2 * s) / ((2 : ℝ) ^ (2 * s - 1) * (Real.Gamma s) ^ 2) := by
    rw [inv_hAlpha_zero_eq_Gamma hα]
    congr 2 <;> [ring; (congr 1; ring)]
  have hlog_lhs : Real.log ((hAlpha α 0)⁻¹) =
      (1 / 2 : ℝ) * Real.log s - (1 / 2 : ℝ) * Real.log Real.pi +
        Real.binetMu (2 * s) - 2 * Real.binetMu s := by
    rw [hinv_eq, Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne' (by positivity),
      Real.log_mul (by positivity) (pow_ne_zero 2 (Real.Gamma_pos_of_pos hs_pos).ne'),
      Real.log_rpow two_pos, Real.log_pow, Nat.cast_ofNat,
      Real.log_Gamma_eq_binetMu (by linarith : 0 < 2 * s),
      Real.log_Gamma_eq_binetMu hs_pos,
      Real.log_mul two_ne_zero hs_pos.ne', Real.log_mul two_ne_zero Real.pi_ne_zero]
    ring
  have hlog_rhs : Real.log (CAlpha α ^ 2) =
      (1 / 2 : ℝ) * Real.log Real.pi + (1 / 2 : ℝ) * Real.log (s - 1 / 4) - 1 := by
    rw [CAlpha_sq_eq hα,
      Real.log_div (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos 1).ne',
      Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
      Real.log_mul Real.pi_ne_zero ha34_pos.ne',
      show α + 3 / 4 = s - 1 / 4 by dsimp [s]; ring]
    ring
  have hmu2s : Real.binetMu (2 * s) < 1 / (24 * s) := by
    have h := Real.binetMu_lt_inv_twelve_mul (by linarith : 0 < 2 * s)
    rwa [show 12 * (2 * s) = 24 * s by ring] at h
  have hmus_rec : Real.binetMu s =
      Real.binetMu (s + 1) + (s + 1 / 2) * Real.log ((s + 1) / s) - 1 := by
    linarith [Real.binetMu_sub_add_one hs_pos]
  have hmus1 : 1 / (12 * (s + 1)) - 1 / (360 * (s + 1) ^ 3) < Real.binetMu (s + 1) := by
    have h2 := Real.neg_one_pow_mul_binetMu_sub_sum_pos hs1_pos 2
    have hb4 : bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      mul_zero, mul_one, Nat.reduceAdd, Nat.reduceMul, pow_one, bernoulli_two, hb4] at h2
    push_cast at h2
    have h2eq : (6 : ℝ)⁻¹ / (2 * (0 + 1) * (2 * 0 + 1) * (s + 1)) +
        (-1 / 30 : ℝ) / (2 * (1 + 1) * (2 * 1 + 1) * (s + 1) ^ 3) =
        1 / (12 * (s + 1)) - 1 / (360 * (s + 1) ^ 3) := by
      field_simp [hs1_pos.ne']; ring
    have hsq1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [h2eq, hsq1, one_mul] at h2
    linarith
  have h2mus1 : 1 / (6 * (s + 1)) - 1 / (180 * (s + 1) ^ 3) < 2 * Real.binetMu (s + 1) := by
    have h := mul_lt_mul_of_pos_left hmus1 zero_lt_two
    have heq : 2 * (1 / (12 * (s + 1)) - 1 / (360 * (s + 1) ^ 3)) =
        1 / (6 * (s + 1)) - 1 / (180 * (s + 1) ^ 3) := by
      field_simp [hs1_pos.ne']; ring
    rwa [heq] at h
  have hg_le : 1 / (24 * s) - 1 / (6 * (s + 1)) + 1 / (180 * (s + 1) ^ 3) ≤ -127 / 4860 := by
    have h := antitoneOn_binet_g ⟨by norm_num, by norm_num⟩ ⟨hs_lo, hs_hi.le⟩ hs_lo
    have h12 : (1 : ℝ) / (24 * (1 / 2)) - 1 / (6 * ((1 / 2) + 1)) +
        1 / (180 * ((1 / 2) + 1) ^ 3) = -127 / 4860 := by norm_num
    exact h.trans_eq h12
  have hphi_ge : -(1 / 2 : ℝ) * Real.log 2 + 2 * Real.log 3 ≤
      (1 / 2 : ℝ) * (Real.log (s - 1 / 4) - Real.log s) +
        (2 * s + 1) * (Real.log (s + 1) - Real.log s) := by
    have h := monotoneOn_binet_phi ⟨by norm_num, by norm_num⟩ ⟨hs_lo, hs_hi.le⟩ hs_lo
    have hhalf : (1 / 2 : ℝ) * (Real.log ((1 / 2 : ℝ) - 1 / 4) - Real.log (1 / 2 : ℝ)) +
        (2 * (1 / 2 : ℝ) + 1) * (Real.log ((1 / 2 : ℝ) + 1) - Real.log (1 / 2 : ℝ)) =
        -(1 / 2 : ℝ) * Real.log 2 + 2 * Real.log 3 := by
      have h14 : (1 / 2 : ℝ) - 1 / 4 = 2⁻¹ ^ 2 := by norm_num
      have h32 : (1 / 2 : ℝ) + 1 = 3 * 2⁻¹ := by norm_num
      have h12 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
      rw [h14, h32, h12, Real.log_pow, Real.log_mul (by norm_num) (by norm_num), Real.log_inv]
      push_cast; ring
    linarith
  have hlog_diff : (s + 1 / 2) * Real.log ((s + 1) / s) =
      (2 * s + 1) / 2 * (Real.log (s + 1) - Real.log s) := by
    rw [Real.log_div hs1_pos.ne' hs_pos.ne']; ring
  have hnum : (14453 : ℝ) / 4860 < Real.log (9 * Real.pi / Real.sqrt 2) := numeric_binet_bound
  have hlog9 : Real.log (9 * Real.pi / Real.sqrt 2) =
      2 * Real.log 3 + Real.log Real.pi - (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr two_pos).ne',
      Real.log_mul (by norm_num) Real.pi_ne_zero,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Real.sqrt_eq_rpow, Real.log_rpow two_pos]
    push_cast; ring
  have hmus2 : 2 * Real.binetMu s =
      2 * Real.binetMu (s + 1) + (2 * s + 1) * (Real.log (s + 1) - Real.log s) - 2 := by
    rw [hmus_rec, hlog_diff]; ring
  rw [mul_sub] at hphi_ge
  rw [hlog_lhs, hlog_rhs]
  linarith

/-- Lemma 2 lower bound: `(CAlpha α ^ 2)⁻¹ ≤ hAlpha α 0` for `α ≥ -1 / 2`. -/
theorem inv_CAlpha_sq_le_hAlpha_zero {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) :
    (CAlpha α ^ 2)⁻¹ ≤ hAlpha α 0 := by
  rcases le_or_gt 0 α with hpos | hneg
  · exact inv_CAlpha_sq_le_hAlpha_zero_nonneg hpos
  · exact inv_CAlpha_sq_le_hAlpha_zero_neg hα hneg

/-- Lemma 2 upper bound: `hAlpha α 0 ≤ 2 * π` for `α ≥ -1 / 2`. -/
theorem hAlpha_zero_le_two_pi {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) : hAlpha α 0 ≤ 2 * Real.pi := by
  have hint_w : ∀ β : ℝ, -1 < β →
      IntervalIntegrable (Polynomial.jacobiWeight β β) volume (-1) 1 :=
    fun β hβ ↦ by
      have h := Polynomial.intervalIntegrable_jacobiWeight_mul (α := β) (β := β) hβ hβ
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1) 1))
      have heq : (fun x : ℝ ↦ (1 - x) ^ β * (1 + x) ^ β * (1 : ℝ)) =
          Polynomial.jacobiWeight β β := by
        ext x; rw [Polynomial.jacobiWeight_def, mul_one]
      rwa [← heq]
  have hint_a := hint_w α (by linarith)
  have hint_c := hint_w (-(1 / 2 : ℝ)) (by norm_num)
  have hle_cheb : hAlpha α 0 ≤ hAlpha (-(1 / 2 : ℝ)) 0 := by
    rw [hAlpha_def, hAlpha_def, Polynomial.jacobiNormSq_def, Polynomial.jacobiNormSq_def]
    simp only [Polynomial.jacobiPoly_zero, Polynomial.eval_one, one_pow, mul_one]
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hint_a)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hint_c)
      measurableSet_Ioo fun x hx ↦ ?_
    rw [← wAlpha_eq_jacobiWeight hx, ← wAlpha_eq_jacobiWeight hx, wAlpha_def, wAlpha_def]
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hle1 hα
  have hcheb : hAlpha (-(1 / 2 : ℝ)) 0 = Real.pi := by
    rw [hAlpha_def, Polynomial.jacobiNormSq_def]
    simpa [Polynomial.jacobiWeight_def] using Polynomial.jacobiPoly_chebyshev_zero_norm
  linarith [Real.pi_pos]

/-- Lemma 2: `(CAlpha α ^ 2)⁻¹ ≤ hAlpha α 0 ∧ hAlpha α 0 ≤ 2 * π` for
`α ≥ -1 / 2`. -/
theorem hAlpha_zero_bounds {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) :
    (CAlpha α ^ 2)⁻¹ ≤ hAlpha α 0 ∧ hAlpha α 0 ≤ 2 * Real.pi :=
  ⟨inv_CAlpha_sq_le_hAlpha_zero hα, hAlpha_zero_le_two_pi hα⟩

end Lemma2

/-! ### 3. Proposition 1: Uniform Bounds on `‖pTilde α k‖_∞` -/

section Proposition1

private lemma ascPochhammer_eval_mul_Gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (ascPochhammer ℝ n).eval s * Real.Gamma s = Real.Gamma (s + n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_assoc, mul_comm (s + (k : ℝ)) (Real.Gamma s), ← mul_assoc,
      ih, mul_comm _ (s + (k : ℝ)), ← Real.Gamma_add_one (by linarith [k.cast_nonneg (α := ℝ)])]
    congr 1; push_cast; ring

private lemma choose_add_eq_Gamma_div {α : ℝ} (hα : -1 < α) (k : ℕ) :
    Ring.choose (α + k) k = Real.Gamma ((k : ℝ) + α + 1) / (Real.Gamma (α + 1) * (k ! : ℝ)) := by
  have h1 : (k ! : ℝ) * Ring.choose ((α + 1) + k - 1) k = (ascPochhammer ℝ k).eval (α + 1) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) k
    simpa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] using h
  rw [show α + 1 + (k : ℝ) - 1 = α + k by ring] at h1
  have h2 := ascPochhammer_eval_mul_Gamma (by linarith : 0 < α + 1) k
  rw [← h1] at h2
  have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [show α + 1 + (k : ℝ) = (k : ℝ) + α + 1 by ring] at h2
  field_simp [hG, hk]
  linarith

/-- Proposition 1: for `α ≥ -1 / 2` and all `x : ℝ`,
`|(pTilde α 0).eval x| ≤ CAlpha α`. -/
theorem abs_pTilde_zero_le {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (x : ℝ) :
    |(pTilde α 0).eval x| ≤ CAlpha α := by
  rw [pTilde_eval, Polynomial.jacobiPoly_zero, Polynomial.eval_one, mul_one,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Real.sqrt_inv]
  have hC : 0 < CAlpha α := CAlpha_pos hα
  have hh : 0 < hAlpha α 0 := hAlpha_pos (by linarith) 0
  have hinv : (hAlpha α 0)⁻¹ ≤ CAlpha α ^ 2 := by
    rw [← inv_inv (CAlpha α ^ 2)]
    exact inv_anti₀ (inv_pos.mpr (pow_pos hC 2)) (inv_CAlpha_sq_le_hAlpha_zero hα)
  exact (Real.sqrt_le_sqrt hinv).trans_eq (Real.sqrt_sq hC.le)

/-- Proposition 1 (`\label{Jacobi_ineq1}`, `α = -1 / 2`): for `k ≥ 1` and `x ∈ [-1, 1]`,
`|(pTilde (-(1 / 2)) k).eval x| ≤ 2 / √π`. -/
theorem abs_pTilde_neg_half_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(pTilde (-(1 / 2 : ℝ)) k).eval x| ≤ 2 / Real.sqrt Real.pi := by
  have hk0 : k ≠ 0 := by omega
  have hα : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  have hmax : (-1 / 2 : ℝ) ≤ max (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) := by norm_num
  have hch_le : |(Polynomial.jacobiPoly ℝ (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) k).eval x| ≤
      Ring.choose (-(1 / 2 : ℝ) + k) k := by
    simpa only [max_self] using Polynomial.abs_eval_jacobiPoly_le_choose_max hα hα hmax k hx
  have hch_eq : Ring.choose (-(1 / 2 : ℝ) + k) k =
      Real.Gamma ((k : ℝ) + 1 / 2) / (Real.sqrt Real.pi * (k ! : ℝ)) := by
    rw [choose_add_eq_Gamma_div hα k,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq,
      show (k : ℝ) + -(1 / 2 : ℝ) + 1 = (k : ℝ) + 1 / 2 by ring]
  have hh_eq : hAlpha (-(1 / 2 : ℝ)) k =
      (Real.Gamma ((k : ℝ) + 1 / 2)) ^ 2 / (2 * (k ! : ℝ) ^ 2) := by
    rw [hAlpha_eq hα (Or.inl hk0),
      show 2 * (-(1 / 2 : ℝ)) + 1 = 0 by ring, Real.rpow_zero, one_mul,
      show (k : ℝ) + -(1 / 2 : ℝ) + 1 = (k : ℝ) + 1 / 2 by ring,
      show 2 * (k : ℝ) + 2 * (-(1 / 2 : ℝ)) + 1 = 2 * (k : ℝ) by ring,
      show (k : ℝ) + 2 * (-(1 / 2 : ℝ)) + 1 = (k : ℝ) by ring]
    have hGk : (k : ℝ) * Real.Gamma (k : ℝ) = (k ! : ℝ) := by
      rw [← Real.Gamma_add_one (Nat.cast_ne_zero.mpr hk0), Real.Gamma_nat_eq_factorial]
    rw [show (k ! : ℝ) * (2 * (k : ℝ)) * Real.Gamma (k : ℝ) =
      2 * (k ! : ℝ) * ((k : ℝ) * Real.Gamma (k : ℝ)) by ring, hGk]
    ring
  have hGk12_pos : 0 < Real.Gamma ((k : ℝ) + 1 / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hsqrt_h : Real.sqrt (hAlpha (-(1 / 2 : ℝ)) k) =
      Real.Gamma ((k : ℝ) + 1 / 2) / (Real.sqrt 2 * (k ! : ℝ)) := by
    rw [hh_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hGk12_pos.le,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq (Nat.cast_nonneg _)]
  have heval_le : |(pTilde (-(1 / 2 : ℝ)) k).eval x| ≤ Real.sqrt 2 / Real.sqrt Real.pi := by
    rw [pTilde_eval, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (Real.sqrt (hAlpha (-(1 / 2 : ℝ)) k))⁻¹ *
          |(Polynomial.jacobiPoly ℝ (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ)) k).eval x|
        ≤ (Real.sqrt (hAlpha (-(1 / 2 : ℝ)) k))⁻¹ * Ring.choose (-(1 / 2 : ℝ) + k) k := by
          gcongr
      _ = Real.sqrt 2 / Real.sqrt Real.pi := by
          rw [hsqrt_h, hch_eq]
          have hGne : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := hGk12_pos.ne'
          have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
          have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hGne, hfac, hpine]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nth_rw 2 [← Real.sqrt_sq zero_le_two]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact heval_le.trans (div_le_div_of_nonneg_right hs2 (Real.sqrt_nonneg _))

private lemma etaAlpha_pos {α : ℝ} : 0 < etaAlpha α := by
  rw [etaAlpha_def]
  positivity

private lemma etaAlpha_sq_eq (α : ℝ) :
    etaAlpha α ^ 2 = Real.sqrt Real.pi * Real.exp (2 * α + 3 / 2) / 2 := by
  have hpi2 : (Real.pi ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast (Real.pi ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul Real.pi_pos.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hexp2 : (Real.exp (α + 3 / 4)) ^ 2 = Real.exp (2 * α + 3 / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [etaAlpha_def, div_pow, mul_pow, Real.sq_sqrt zero_le_two, hpi2, hexp2]

private lemma abs_pTilde_sq_bound_eq {α : ℝ} (hα : -(1 / 2 : ℝ) < α) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(pTilde α k).eval x| ^ 2 ≤
      ((k : ℝ) + α + 1 / 2) / ((2 : ℝ) ^ (2 * α) * Real.Gamma (α + 1) ^ 2) *
        (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) := by
  have hk0 : k ≠ 0 := by omega
  have hα1 : -1 < α := by linarith
  have hmax : (-1 / 2 : ℝ) ≤ max α α := by rw [max_self]; linarith
  have hch_le : |(Polynomial.jacobiPoly ℝ α α k).eval x| ≤ Ring.choose (α + k) k := by
    simpa only [max_self] using Polynomial.abs_eval_jacobiPoly_le_choose_max hα1 hα1 hmax k hx
  have hch_eq : Ring.choose (α + k) k =
      Real.Gamma ((k : ℝ) + α + 1) / (Real.Gamma (α + 1) * (k ! : ℝ)) :=
    choose_add_eq_Gamma_div hα1 k
  have hh_eq : hAlpha α k =
      (2 : ℝ) ^ (2 * α + 1) * (Real.Gamma ((k : ℝ) + α + 1)) ^ 2 /
        ((k ! : ℝ) * (2 * (k : ℝ) + 2 * α + 1) * Real.Gamma ((k : ℝ) + 2 * α + 1)) :=
    hAlpha_eq hα1 (Or.inl hk0)
  have hh_pos : 0 < hAlpha α k := hAlpha_pos hα1 k
  have hsq_le : |(pTilde α k).eval x| ^ 2 ≤ Ring.choose (α + k) k ^ 2 / hAlpha α k := by
    rw [pTilde_eval, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
      inv_pow, Real.sq_sqrt hh_pos.le, div_eq_mul_inv, mul_comm]
    gcongr
  refine hsq_le.trans_eq ?_
  rw [hch_eq, hh_eq, Real.Gamma_nat_eq_factorial]
  have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((k : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [k.cast_nonneg (α := ℝ)])).ne'
  have hG3 : Real.Gamma ((k : ℝ) + 2 * α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk])).ne'
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2pow : (2 : ℝ) ^ (2 * α + 1) = (2 : ℝ) ^ (2 * α) * 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
  have h2k : 2 * (k : ℝ) + 2 * α + 1 = 2 * ((k : ℝ) + α + 1 / 2) := by ring
  rw [h2pow, h2k]
  field_simp [hG1, hG2, hG3, hfac]

private lemma k_ratio_rpow_le_exp {α : ℝ} {k : ℕ}
    (hka : 0 < (k : ℝ) + 2 * α + 1 / 2) :
    (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) ≤ Real.exp (2 * α) := by
  have hk12_pos : 0 < (k : ℝ) + 1 / 2 := by positivity
  have hadd : ((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2) ≤
      Real.exp ((2 * α) / ((k : ℝ) + 1 / 2)) := by
    have hid : ((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2) =
        (2 * α) / ((k : ℝ) + 1 / 2) + 1 := by
      field_simp [hk12_pos.ne']; ring
    rw [hid]
    exact Real.add_one_le_exp _
  have hr := Real.rpow_le_rpow (div_pos hka hk12_pos).le hadd hk12_pos.le
  rwa [← Real.exp_mul, div_mul_cancel₀ _ hk12_pos.ne'] at hr

private lemma k2a_rpow_split {a : ℝ} (ha : 0 < a) (k : ℕ) (α : ℝ) :
    a ^ ((k : ℝ) + 2 * α + 1 / 2) = a ^ ((k : ℝ) + 1 / 2) * a ^ (2 * α) := by
  rw [show (k : ℝ) + 2 * α + 1 / 2 = ((k : ℝ) + 1 / 2) + 2 * α by ring, Real.rpow_add ha]

private lemma abs_pTilde_pos_sq_nonneg {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + α + 1 / 2) / ((2 : ℝ) ^ (2 * α) * Real.Gamma (α + 1) ^ 2) *
        (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) ≤
      Real.sqrt Real.pi * Real.exp (2 * α + 3 / 2) / 2 * (k : ℝ) ^ (2 * α + 1) := by
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have ha12_pos : 0 < α + 1 / 2 := by linarith
  have ha34_pos : 0 < α + 3 / 4 := by linarith
  have ha32_pos : 0 < α + 3 / 2 := by linarith
  have hk2a_pos : 0 < (k : ℝ) + 2 * α + 1 / 2 := by linarith
  have hk12_pos : 0 < (k : ℝ) + 1 / 2 := by linarith
  have hGnum := Gamma_add_one_le_batir (x := (k : ℝ) + 2 * α) (by linarith)
  rw [show ((k : ℝ) + 2 * α) + 1 / 2 = (k : ℝ) + 2 * α + 1 / 2 by ring] at hGnum
  have hGkden := batir_le_Gamma_add_one hk_pos.le
  have hGaden := batir_sq_le_Gamma_sq hα
  have hLHS_le : ((k : ℝ) + α + 1 / 2) / ((2 : ℝ) ^ (2 * α) * Real.Gamma (α + 1) ^ 2) *
        (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) ≤
      ((k : ℝ) + α + 1 / 2) /
          ((2 : ℝ) ^ (2 * α) * (2 * Real.exp 1 * ((α + 1 / 2) / Real.exp 1) ^ (2 * α + 1))) *
        (Real.sqrt (2 * Real.pi) *
            (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) /
          (Real.sqrt (2 * Real.exp 1) *
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2))) := by
    gcongr
  have hstep_kratio := k_ratio_rpow_le_exp hk2a_pos
  have hk_lin1 : (k : ℝ) + α + 1 / 2 ≤ (k : ℝ) * (α + 3 / 2) := by nlinarith
  have hk_lin2 : (k : ℝ) + 2 * α + 1 / 2 ≤ (k : ℝ) * (2 * (α + 3 / 4)) := by nlinarith
  have hk_pow2a : ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) ≤
      (k : ℝ) ^ (2 * α) * (2 : ℝ) ^ (2 * α) * (α + 3 / 4) ^ (2 * α) := by
    have h1 := Real.rpow_le_rpow hk2a_pos.le hk_lin2 (by linarith : (0 : ℝ) ≤ 2 * α)
    rwa [Real.mul_rpow hk_pos.le (by positivity), Real.mul_rpow two_pos.le ha34_pos.le,
      ← mul_assoc] at h1
  have ha_exp2 : ((α + 3 / 4) / (α + 1 / 2)) ^ (2 * α) * ((α + 3 / 2) / (α + 1 / 2)) ≤
      Real.exp 2 := by
    have hle1 : (α + 3 / 4) / (α + 1 / 2) ≤ (α + 3 / 2) / (α + 1 / 2) :=
      div_le_div_of_nonneg_right (by linarith) ha12_pos.le
    have hpow : ((α + 3 / 4) / (α + 1 / 2)) ^ (2 * α) ≤
        ((α + 3 / 2) / (α + 1 / 2)) ^ (2 * α) :=
      Real.rpow_le_rpow (by positivity) hle1 (by linarith : (0 : ℝ) ≤ 2 * α)
    have hmul : ((α + 3 / 4) / (α + 1 / 2)) ^ (2 * α) * ((α + 3 / 2) / (α + 1 / 2)) ≤
        ((α + 3 / 2) / (α + 1 / 2)) ^ (2 * α + 1) := by
      rw [Real.rpow_add (div_pos ha32_pos ha12_pos), Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have hexp1 : (α + 3 / 2) / (α + 1 / 2) ≤ Real.exp (1 / (α + 1 / 2)) := by
      have hid : (α + 3 / 2) / (α + 1 / 2) = 1 / (α + 1 / 2) + 1 := by
        field_simp [ha12_pos.ne']; ring
      rw [hid]; exact Real.add_one_le_exp _
    have hr := Real.rpow_le_rpow (by positivity) hexp1 (by linarith : (0 : ℝ) ≤ 2 * α + 1)
    rw [← Real.exp_mul, show 1 / (α + 1 / 2) * (2 * α + 1) = 2 by
      field_simp [ha12_pos.ne']] at hr
    exact hmul.trans hr
  have hrewrite_rhs :
      ((k : ℝ) + α + 1 / 2) /
          ((2 : ℝ) ^ (2 * α) * (2 * Real.exp 1 * ((α + 1 / 2) / Real.exp 1) ^ (2 * α + 1))) *
        (Real.sqrt (2 * Real.pi) *
            (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) /
          (Real.sqrt (2 * Real.exp 1) *
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2))) =
      Real.sqrt Real.pi / (2 * Real.exp (1 / 2)) *
        (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) *
        ((((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α)) /
          ((2 : ℝ) ^ (2 * α) * (α + 1 / 2) ^ (2 * α + 1))) := by
    have he32 : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
      rw [Real.sqrt_eq_rpow, Real.exp_one_rpow]
    have he_exp : Real.exp 1 ^ (2 * α + 1) = Real.exp 1 ^ (2 * α) * Real.exp 1 := by
      rw [Real.rpow_add (Real.exp_pos 1), Real.rpow_one]
    rw [Real.div_rpow hk2a_pos.le (Real.exp_pos 1).le,
      Real.div_rpow hk12_pos.le (Real.exp_pos 1).le,
      Real.div_rpow ha12_pos.le (Real.exp_pos 1).le,
      Real.div_rpow hk2a_pos.le hk12_pos.le,
      k2a_rpow_split hk2a_pos k α, k2a_rpow_split (Real.exp_pos 1) k α,
      he32, he_exp, Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le]
    field_simp
  have hmid :
      (((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α)) /
          ((2 : ℝ) ^ (2 * α) * (α + 1 / 2) ^ (2 * α + 1)) ≤
        (k : ℝ) ^ (2 * α + 1) * Real.exp 2 := by
    have hnum_le : ((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) ≤
        ((k : ℝ) * (α + 3 / 2)) *
          ((k : ℝ) ^ (2 * α) * (2 : ℝ) ^ (2 * α) * (α + 3 / 4) ^ (2 * α)) :=
      mul_le_mul hk_lin1 hk_pow2a (by positivity) (by positivity)
    have hdiv_le := div_le_div_of_nonneg_right hnum_le
      (by positivity : 0 ≤ (2 : ℝ) ^ (2 * α) * (α + 1 / 2) ^ (2 * α + 1))
    refine hdiv_le.trans ?_
    have hrew_mid : ((k : ℝ) * (α + 3 / 2)) *
          ((k : ℝ) ^ (2 * α) * (2 : ℝ) ^ (2 * α) * (α + 3 / 4) ^ (2 * α)) /
          ((2 : ℝ) ^ (2 * α) * (α + 1 / 2) ^ (2 * α + 1)) =
        (k : ℝ) ^ (2 * α + 1) *
          (((α + 3 / 4) / (α + 1 / 2)) ^ (2 * α) * ((α + 3 / 2) / (α + 1 / 2))) := by
      rw [Real.div_rpow ha34_pos.le ha12_pos.le,
        show (k : ℝ) ^ (2 * α + 1) = (k : ℝ) ^ (2 * α) * (k : ℝ) by
          rw [Real.rpow_add hk_pos, Real.rpow_one],
        show (α + 1 / 2) ^ (2 * α + 1) = (α + 1 / 2) ^ (2 * α) * (α + 1 / 2) by
          rw [Real.rpow_add ha12_pos, Real.rpow_one]]
      field_simp
    rw [hrew_mid]
    gcongr
  have hcomb :
      Real.sqrt Real.pi / (2 * Real.exp (1 / 2)) *
          (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) *
          ((((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α)) /
            ((2 : ℝ) ^ (2 * α) * (α + 1 / 2) ^ (2 * α + 1))) ≤
        Real.sqrt Real.pi / (2 * Real.exp (1 / 2)) * Real.exp (2 * α) *
          ((k : ℝ) ^ (2 * α + 1) * Real.exp 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hstep_kratio (by positivity))
      hmid (by positivity) (by positivity)
  have hfin : Real.sqrt Real.pi / (2 * Real.exp (1 / 2)) * Real.exp (2 * α) *
        ((k : ℝ) ^ (2 * α + 1) * Real.exp 2) =
      Real.sqrt Real.pi * Real.exp (2 * α + 3 / 2) / 2 * (k : ℝ) ^ (2 * α + 1) := by
    have hexp_comb : Real.exp (2 * α) * Real.exp 2 / Real.exp (1 / 2) =
        Real.exp (2 * α + 3 / 2) := by
      rw [← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    rw [← hexp_comb]
    field_simp [(Real.exp_pos (1 / 2 : ℝ)).ne']
  exact hLHS_le.trans (hrewrite_rhs ▸ hcomb.trans_eq hfin)

private lemma abs_pTilde_pos_sq_neg_one {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (hα0 : α < 0) :
    ((1 : ℝ) + α + 1 / 2) / ((2 : ℝ) ^ (2 * α) * Real.Gamma (α + 1) ^ 2) *
        (Real.Gamma ((1 : ℝ) + 2 * α + 1) / Real.Gamma ((1 : ℝ) + 1)) ≤
      Real.sqrt Real.pi * Real.exp (2 * α + 3 / 2) / 2 * (1 : ℝ) ^ (2 * α + 1) := by
  have ha1_pos : 0 < α + 1 := by linarith
  have hdup : Real.Gamma (2 * α + 2) =
      (2 : ℝ) ^ (2 * α + 1) / Real.sqrt Real.pi * Real.Gamma (α + 1) *
        Real.Gamma (α + 3 / 2) := by
    have h := Real.Gamma_mul_Gamma_add_half (α + 1)
    rw [show 2 * (α + 1) = 2 * α + 2 by ring,
      show α + 1 + 1 / 2 = α + 3 / 2 by ring,
      show 1 - (2 * α + 2) = -(2 * α + 1) by ring, Real.rpow_neg two_pos.le] at h
    have h2ne : (2 : ℝ) ^ (2 * α + 1) ≠ 0 := by positivity
    have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h2ne, hpine] at h ⊢
    linarith
  have hG_upper : Real.Gamma (α + 3 / 2) ≤ 1 := by
    have ht0 : 0 ≤ α + 1 / 2 := by linarith
    have h1t0 : 0 ≤ 1 - (α + 1 / 2) := by linarith
    have hconv := Real.convexOn_Gamma.2
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) h1t0 ht0 (by ring)
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one] at hconv
    rw [show (1 - (α + 1 / 2)) + (α + 1 / 2) * 2 = α + 3 / 2 by ring] at hconv
    linarith
  have hG_lower : 1 ≤ Real.Gamma (α + 1) := by
    have h1ma_pos : 0 < 1 - α := by linarith
    let u : ℝ := (-α) / (1 - α)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) h1ma_pos.le
    have h1mu0 : 0 ≤ 1 - u := by
      rw [sub_nonneg, div_le_one h1ma_pos]; linarith
    have hconv := Real.convexOn_Gamma.2
      (Set.mem_Ioi.mpr ha1_pos)
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) h1mu0 hu0 (by ring)
    have hpt : (1 - u) * (α + 1) + u * 2 = 1 := by
      dsimp [u]; field_simp [h1ma_pos.ne']; ring
    simp only [smul_eq_mul, Real.Gamma_two, mul_one] at hconv
    rw [hpt, Real.Gamma_one] at hconv
    have h1mu_pos : 0 < 1 - u := by
      dsimp [u]; rw [sub_pos, div_lt_one h1ma_pos]; linarith
    nlinarith
  have hG_ratio : Real.Gamma (α + 3 / 2) / Real.Gamma (α + 1) ≤ 1 :=
    (div_le_one (Real.Gamma_pos_of_pos ha1_pos)).2 (hG_upper.trans hG_lower)
  have hrewrite :
      ((1 : ℝ) + α + 1 / 2) / ((2 : ℝ) ^ (2 * α) * Real.Gamma (α + 1) ^ 2) *
          (Real.Gamma ((1 : ℝ) + 2 * α + 1) / Real.Gamma ((1 : ℝ) + 1)) =
        2 * (α + 3 / 2) / Real.sqrt Real.pi *
          (Real.Gamma (α + 3 / 2) / Real.Gamma (α + 1)) := by
    rw [show (1 : ℝ) + 2 * α + 1 = 2 * α + 2 by ring,
      show (1 : ℝ) + 1 = 2 by ring, Real.Gamma_two, div_one, hdup,
      show (1 : ℝ) + α + 1 / 2 = α + 3 / 2 by ring,
      show (2 : ℝ) ^ (2 * α + 1) = (2 : ℝ) ^ (2 * α) * 2 by
        rw [Real.rpow_add two_pos, Real.rpow_one]]
    have h2ane : (2 : ℝ) ^ (2 * α) ≠ 0 := by positivity
    have hGne : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha1_pos).ne'
    have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [h2ane, hGne, hpine]
  have ha32_pos : 0 < α + 3 / 2 := by linarith
  have hstep1 : 2 * (α + 3 / 2) / Real.sqrt Real.pi *
        (Real.Gamma (α + 3 / 2) / Real.Gamma (α + 1)) ≤
      2 * (α + 3 / 2) / Real.sqrt Real.pi :=
    mul_le_of_le_one_right (div_nonneg (mul_nonneg zero_le_two ha32_pos.le)
      (Real.sqrt_nonneg _)) hG_ratio
  have hexp_a : α + 3 / 2 ≤ Real.exp (2 * α + 1) := by
    have h1 := Real.add_one_le_exp (α + 1 / 2)
    have h2 : Real.exp (α + 1 / 2) ≤ Real.exp (2 * α + 1) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have h4_le : (4 : ℝ) ≤ Real.pi * Real.exp (1 / 2) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hsq : (4 : ℝ) ^ 2 < (Real.pi * Real.exp (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, he_sq]
      nlinarith
    exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq).le
  have hfin : 2 * (α + 3 / 2) / Real.sqrt Real.pi ≤
      Real.sqrt Real.pi * Real.exp (2 * α + 3 / 2) / 2 * (1 : ℝ) ^ (2 * α + 1) := by
    rw [Real.one_rpow, mul_one]
    have hpine : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    rw [div_le_div_iff₀ hpine zero_lt_two, mul_right_comm (Real.sqrt Real.pi),
      Real.mul_self_sqrt Real.pi_pos.le]
    have hexp_split : Real.exp (2 * α + 3 / 2) = Real.exp (1 / 2) * Real.exp (2 * α + 1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    calc 2 * (α + 3 / 2) * 2
        = 4 * (α + 3 / 2) := by ring
      _ ≤ 4 * Real.exp (2 * α + 1) := by gcongr
      _ ≤ (Real.pi * Real.exp (1 / 2)) * Real.exp (2 * α + 1) := by gcongr
      _ = Real.pi * (Real.exp (1 / 2) * Real.exp (2 * α + 1)) := by ring
  exact hrewrite ▸ hstep1.trans hfin

private lemma neg_ge_two_factor_le {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (hα0 : α < 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + α + 1 / 2) * ((α + 1) / (α + 3 / 2)) ^ 2 *
        (((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) / (2 : ℝ) ^ (2 * α)) ≤
      (k : ℝ) ^ (2 * α + 1) := by
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have ha1_pos : 0 < α + 1 := by linarith
  have ha32_pos : 0 < α + 3 / 2 := by linarith
  have hk2a_pos : 0 < (k : ℝ) + 2 * α + 1 / 2 := by linarith
  have hk_rew : (k : ℝ) ^ (2 * α + 1) = (k : ℝ) * (k : ℝ) ^ (2 * α) := by
    rw [Real.rpow_add hk_pos, Real.rpow_one, mul_comm]
  rcases le_or_gt α (-(1 / 4 : ℝ)) with hq | hq
  · have hk2a_ge : (3 / 4 : ℝ) * k ≤ (k : ℝ) + 2 * α + 1 / 2 := by nlinarith
    have hrpow_k : ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) ≤
        (3 / 4 : ℝ) ^ (2 * α) * (k : ℝ) ^ (2 * α) := by
      rw [← Real.mul_rpow (by norm_num) hk_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hk2a_ge (by linarith)
    have h2a_div : ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) / (2 : ℝ) ^ (2 * α) ≤
        (8 / 3 : ℝ) ^ (-(2 * α)) * (k : ℝ) ^ (2 * α) := by
      refine (div_le_div_of_nonneg_right hrpow_k (Real.rpow_nonneg two_pos.le _)).trans_eq ?_
      rw [mul_div_right_comm, ← Real.div_rpow (by norm_num) two_pos.le,
        show (3 / 4 : ℝ) / 2 = (8 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rcases le_or_gt α (-(3 / 8 : ℝ)) with h38 | h38
    · have hk1 : (k : ℝ) + α + 1 / 2 ≤ (17 / 16 : ℝ) * k := by nlinarith
      have ha_sq : ((α + 1) / (α + 3 / 2)) ^ 2 ≤ (5 / 9 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ha1_pos.le ha32_pos.le)
          ((div_le_iff₀ ha32_pos).mpr (by linarith)) 2
      have h83 : (8 / 3 : ℝ) ^ (-(2 * α)) ≤ 8 / 3 := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8 / 3)
          (by linarith : -(2 * α) ≤ 1)
        rwa [Real.rpow_one] at h1
      have hprod := mul_le_mul (mul_le_mul hk1 ha_sq (by positivity) (by positivity))
        (h2a_div.trans (mul_le_mul_of_nonneg_right h83 (Real.rpow_nonneg hk_pos.le _)))
        (div_nonneg (Real.rpow_nonneg hk2a_pos.le _) (Real.rpow_nonneg two_pos.le _))
        (by positivity)
      calc _ ≤ ((17 / 16 : ℝ) * k) * (5 / 9 : ℝ) ^ 2 * ((8 / 3 : ℝ) * (k : ℝ) ^ (2 * α)) := hprod
        _ = (425 / 486 : ℝ) * ((k : ℝ) * (k : ℝ) ^ (2 * α)) := by ring
        _ ≤ 1 * ((k : ℝ) * (k : ℝ) ^ (2 * α)) := by gcongr; norm_num
        _ = (k : ℝ) ^ (2 * α + 1) := by rw [← hk_rew, one_mul]
    · have hk1 : (k : ℝ) + α + 1 / 2 ≤ (9 / 8 : ℝ) * k := by nlinarith
      have ha_sq : ((α + 1) / (α + 3 / 2)) ^ 2 ≤ (3 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ha1_pos.le ha32_pos.le)
          ((div_le_iff₀ ha32_pos).mpr (by linarith)) 2
      have h83 : (8 / 3 : ℝ) ^ (-(2 * α)) ≤ 9 / 4 := by
        have h1 : (8 / 3 : ℝ) ^ (-(2 * α)) ≤ (8 / 3 : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8 / 3) (by linarith)
        refine h1.trans ?_
        have h4 : ((8 / 3 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 < (9 / 4 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast ((8 / 3 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact (lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4).le
      have hprod := mul_le_mul (mul_le_mul hk1 ha_sq (by positivity) (by positivity))
        (h2a_div.trans (mul_le_mul_of_nonneg_right h83 (Real.rpow_nonneg hk_pos.le _)))
        (div_nonneg (Real.rpow_nonneg hk2a_pos.le _) (Real.rpow_nonneg two_pos.le _))
        (by positivity)
      calc _ ≤ ((9 / 8 : ℝ) * k) * (3 / 5 : ℝ) ^ 2 * ((9 / 4 : ℝ) * (k : ℝ) ^ (2 * α)) := hprod
        _ = (729 / 800 : ℝ) * ((k : ℝ) * (k : ℝ) ^ (2 * α)) := by ring
        _ ≤ 1 * ((k : ℝ) * (k : ℝ) ^ (2 * α)) := by gcongr; norm_num
        _ = (k : ℝ) ^ (2 * α + 1) := by rw [← hk_rew, one_mul]
  · have hrpow_k : ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) ≤ (k : ℝ) ^ (2 * α) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by linarith)
    have h2a_div : ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) / (2 : ℝ) ^ (2 * α) ≤
        (3 / 2 : ℝ) * (k : ℝ) ^ (2 * α) := by
      have h2inv : ((2 : ℝ) ^ (2 * α))⁻¹ ≤ 3 / 2 := by
        rw [← Real.rpow_neg two_pos.le]
        have h1 : (2 : ℝ) ^ (-(2 * α)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        refine h1.trans ?_
        rw [← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt 2 ^ 2 < (3 / 2 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt zero_le_two]; norm_num
        exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq).le
      calc ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) / (2 : ℝ) ^ (2 * α)
          ≤ (k : ℝ) ^ (2 * α) / (2 : ℝ) ^ (2 * α) :=
            div_le_div_of_nonneg_right hrpow_k (Real.rpow_nonneg two_pos.le _)
        _ = ((2 : ℝ) ^ (2 * α))⁻¹ * (k : ℝ) ^ (2 * α) := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ (3 / 2 : ℝ) * (k : ℝ) ^ (2 * α) :=
            mul_le_mul_of_nonneg_right h2inv (Real.rpow_nonneg hk_pos.le _)
    have hk1 : (k : ℝ) + α + 1 / 2 ≤ (5 / 4 : ℝ) * k := by nlinarith
    have ha_sq : ((α + 1) / (α + 3 / 2)) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg ha1_pos.le ha32_pos.le)
        ((div_le_iff₀ ha32_pos).mpr (by linarith)) 2
    have hprod := mul_le_mul (mul_le_mul hk1 ha_sq (by positivity) (by positivity))
      h2a_div (div_nonneg (Real.rpow_nonneg hk2a_pos.le _) (Real.rpow_nonneg two_pos.le _))
      (by positivity)
    calc _ ≤ ((5 / 4 : ℝ) * k) * (2 / 3 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (k : ℝ) ^ (2 * α)) := hprod
      _ = (5 / 6 : ℝ) * ((k : ℝ) * (k : ℝ) ^ (2 * α)) := by ring
      _ ≤ 1 * ((k : ℝ) * (k : ℝ) ^ (2 * α)) := by gcongr; norm_num
      _ = (k : ℝ) ^ (2 * α + 1) := by rw [← hk_rew, one_mul]

private lemma abs_pTilde_pos_sq_neg_ge_two {α : ℝ} (hα : -(1 / 2 : ℝ) < α) (hα0 : α < 0)
    {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ) + α + 1 / 2) / ((2 : ℝ) ^ (2 * α) * Real.Gamma (α + 1) ^ 2) *
        (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) ≤
      Real.sqrt Real.pi * Real.exp (2 * α + 3 / 2) / 2 * (k : ℝ) ^ (2 * α + 1) := by
  have hk_ge : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have ha1_pos : 0 < α + 1 := by linarith
  have ha32_pos : 0 < α + 3 / 2 := by linarith
  have hk2a_pos : 0 < (k : ℝ) + 2 * α + 1 / 2 := by linarith
  have hk12_pos : 0 < (k : ℝ) + 1 / 2 := by linarith
  have hka12_pos : 0 < (k : ℝ) + α + 1 / 2 := by linarith
  have hGnum := Gamma_add_one_le_batir (x := (k : ℝ) + 2 * α) (by linarith)
  rw [show ((k : ℝ) + 2 * α) + 1 / 2 = (k : ℝ) + 2 * α + 1 / 2 by ring] at hGnum
  have hGkden := batir_le_Gamma_add_one hk_pos.le
  have hGaden1 : Real.sqrt (2 * Real.exp 1) / (α + 1) *
      ((α + 3 / 2) / Real.exp 1) ^ (α + 3 / 2) ≤ Real.Gamma (α + 1) := by
    have hb := batir_le_Gamma_add_one ha1_pos.le
    rw [show (α + 1) + 1 = α + 2 by ring, show (α + 1) + 1 / 2 = α + 3 / 2 by ring] at hb
    have hrec : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
      simpa [show (α + 1) + 1 = α + 2 by ring] using Real.Gamma_add_one ha1_pos.ne'
    rw [hrec] at hb
    have hdiv := div_le_div_of_nonneg_right hb ha1_pos.le
    rw [mul_div_cancel_left₀ _ ha1_pos.ne'] at hdiv
    linarith [hdiv, show Real.sqrt (2 * Real.exp 1) / (α + 1) *
        ((α + 3 / 2) / Real.exp 1) ^ (α + 3 / 2) =
      Real.sqrt (2 * Real.exp 1) * ((α + 3 / 2) / Real.exp 1) ^ (α + 3 / 2) / (α + 1) by ring]
  have hGaden : 2 * Real.exp 1 / (α + 1) ^ 2 *
      ((α + 3 / 2) / Real.exp 1) ^ (2 * α + 3) ≤ Real.Gamma (α + 1) ^ 2 := by
    have hbase_nn : 0 ≤ (α + 3 / 2) / Real.exp 1 := div_nonneg ha32_pos.le (Real.exp_pos 1).le
    have hrhs_nn : 0 ≤ Real.sqrt (2 * Real.exp 1) / (α + 1) *
        ((α + 3 / 2) / Real.exp 1) ^ (α + 3 / 2) :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg _) ha1_pos.le) (Real.rpow_nonneg hbase_nn _)
    have hsq := pow_le_pow_left₀ hrhs_nn hGaden1 2
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (((α + 3 / 2) / Real.exp 1) ^ (α + 3 / 2)) 2,
      ← Real.rpow_mul hbase_nn] at hsq
    rwa [show (α + 3 / 2) * ((2 : ℕ) : ℝ) = 2 * α + 3 by push_cast; ring] at hsq
  have hGk2a_pos : 0 < Real.Gamma ((k : ℝ) + 2 * α + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hGk1_pos : 0 < Real.Gamma ((k : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hLHS_le : ((k : ℝ) + α + 1 / 2) / ((2 : ℝ) ^ (2 * α) * Real.Gamma (α + 1) ^ 2) *
        (Real.Gamma ((k : ℝ) + 2 * α + 1) / Real.Gamma ((k : ℝ) + 1)) ≤
      ((k : ℝ) + α + 1 / 2) /
          ((2 : ℝ) ^ (2 * α) * (2 * Real.exp 1 / (α + 1) ^ 2 *
            ((α + 3 / 2) / Real.exp 1) ^ (2 * α + 3))) *
        (Real.sqrt (2 * Real.pi) *
            (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) /
          (Real.sqrt (2 * Real.exp 1) *
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2))) := by
    have hden_a_pos : 0 < (2 : ℝ) ^ (2 * α) * (2 * Real.exp 1 / (α + 1) ^ 2 *
        ((α + 3 / 2) / Real.exp 1) ^ (2 * α + 3)) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _)
        (mul_pos (div_pos (mul_pos two_pos (Real.exp_pos 1)) (sq_pos_of_pos ha1_pos))
          (Real.rpow_pos_of_pos (div_pos ha32_pos (Real.exp_pos 1)) _))
    have hden_k_pos : 0 < Real.sqrt (2 * Real.exp 1) *
        (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2) :=
      mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos (Real.exp_pos 1)))
        (Real.rpow_pos_of_pos (div_pos hk12_pos (Real.exp_pos 1)) _)
    have hnum_nn : 0 ≤ Real.sqrt (2 * Real.pi) *
        (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) :=
      mul_nonneg (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (div_nonneg hk2a_pos.le (Real.exp_pos 1).le) _)
    have h1 := div_le_div_of_nonneg_left hka12_pos.le hden_a_pos
      (mul_le_mul_of_nonneg_left hGaden (Real.rpow_nonneg two_pos.le _))
    have h2 := div_le_div₀ hnum_nn hGnum hden_k_pos hGkden
    exact mul_le_mul h1 h2 (div_nonneg hGk2a_pos.le hGk1_pos.le)
      (div_nonneg hka12_pos.le hden_a_pos.le)
  have hstep_kratio := k_ratio_rpow_le_exp hk2a_pos
  have hrewrite_rhs :
      ((k : ℝ) + α + 1 / 2) /
          ((2 : ℝ) ^ (2 * α) * (2 * Real.exp 1 / (α + 1) ^ 2 *
            ((α + 3 / 2) / Real.exp 1) ^ (2 * α + 3))) *
        (Real.sqrt (2 * Real.pi) *
            (((k : ℝ) + 2 * α + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 2 * α + 1 / 2) /
          (Real.sqrt (2 * Real.exp 1) *
            (((k : ℝ) + 1 / 2) / Real.exp 1) ^ ((k : ℝ) + 1 / 2))) =
      Real.sqrt Real.pi * Real.exp (3 / 2) / 2 *
        (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) *
        ((((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) * (α + 1) ^ 2) /
          ((2 : ℝ) ^ (2 * α) * (α + 3 / 2) ^ (2 * α + 3))) := by
    have he2a3 : Real.exp 1 ^ (2 * α + 3) = Real.exp 1 ^ (2 * α) * Real.exp 1 ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (Real.exp 1) 3, ← Real.rpow_add (Real.exp_pos 1)]; ring_nf
    rw [Real.div_rpow hk2a_pos.le (Real.exp_pos 1).le,
      Real.div_rpow hk12_pos.le (Real.exp_pos 1).le,
      Real.div_rpow ha32_pos.le (Real.exp_pos 1).le,
      Real.div_rpow hk2a_pos.le hk12_pos.le,
      k2a_rpow_split hk2a_pos k α, k2a_rpow_split (Real.exp_pos 1) k α,
      exp_three_halves, he2a3, Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le]
    field_simp
    rw [Real.sq_sqrt (Real.exp_pos 1).le]
    ring
  have hsub_le :
      (((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) * (α + 1) ^ 2) /
          ((2 : ℝ) ^ (2 * α) * (α + 3 / 2) ^ (2 * α + 3)) ≤
        (k : ℝ) ^ (2 * α + 1) := by
    have ha32_pow_ge1 : 1 ≤ (α + 3 / 2) ^ (2 * α + 1) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have hrew : (((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) *
          (α + 1) ^ 2) / ((2 : ℝ) ^ (2 * α) * (α + 3 / 2) ^ (2 * α + 3)) =
        ((k : ℝ) + α + 1 / 2) * ((α + 1) / (α + 3 / 2)) ^ 2 *
          (((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) / (2 : ℝ) ^ (2 * α)) /
            (α + 3 / 2) ^ (2 * α + 1) := by
      rw [div_pow, show (α + 3 / 2) ^ (2 * α + 3) =
        (α + 3 / 2) ^ (2 * α + 1) * (α + 3 / 2) ^ (2 : ℕ) by
          rw [← Real.rpow_natCast (α + 3 / 2) 2, ← Real.rpow_add ha32_pos]; ring_nf]
      field_simp
    have hnum_nn : 0 ≤ ((k : ℝ) + α + 1 / 2) * ((α + 1) / (α + 3 / 2)) ^ 2 *
        (((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) / (2 : ℝ) ^ (2 * α)) :=
      mul_nonneg (mul_nonneg hka12_pos.le (sq_nonneg _))
        (div_nonneg (Real.rpow_nonneg hk2a_pos.le _) (Real.rpow_nonneg two_pos.le _))
    exact (hrew ▸ div_le_self hnum_nn ha32_pow_ge1).trans (neg_ge_two_factor_le hα hα0 hk)
  have hcomb :
      Real.sqrt Real.pi * Real.exp (3 / 2) / 2 *
          (((k : ℝ) + 2 * α + 1 / 2) / ((k : ℝ) + 1 / 2)) ^ ((k : ℝ) + 1 / 2) *
          ((((k : ℝ) + α + 1 / 2) * ((k : ℝ) + 2 * α + 1 / 2) ^ (2 * α) * (α + 1) ^ 2) /
            ((2 : ℝ) ^ (2 * α) * (α + 3 / 2) ^ (2 * α + 3))) ≤
        Real.sqrt Real.pi * Real.exp (3 / 2) / 2 * Real.exp (2 * α) * (k : ℝ) ^ (2 * α + 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hstep_kratio (by positivity))
      hsub_le (by positivity) (by positivity)
  have hfin : Real.sqrt Real.pi * Real.exp (3 / 2) / 2 * Real.exp (2 * α) *
        (k : ℝ) ^ (2 * α + 1) =
      Real.sqrt Real.pi * Real.exp (2 * α + 3 / 2) / 2 * (k : ℝ) ^ (2 * α + 1) := by
    rw [show Real.exp (2 * α + 3 / 2) = Real.exp (3 / 2) * Real.exp (2 * α) by
      rw [← Real.exp_add]; ring_nf]
    ring
  exact hLHS_le.trans (hrewrite_rhs ▸ hcomb.trans_eq hfin)

/-- Proposition 1 (`\label{Jacobi_ineq1}`, `α > -1 / 2`): for `k ≥ 1` and `x ∈ [-1, 1]`,
`|(pTilde α k).eval x| ≤ etaAlpha α * k ^ (α + 1 / 2)`. -/
theorem abs_pTilde_pos_le {α : ℝ} (hα : -(1 / 2 : ℝ) < α) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(pTilde α k).eval x| ≤ etaAlpha α * (k : ℝ) ^ (α + 1 / 2) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hrhs_nonneg : 0 ≤ etaAlpha α * (k : ℝ) ^ (α + 1 / 2) :=
    mul_nonneg etaAlpha_pos.le (Real.rpow_nonneg hk_pos.le _)
  have hsq : |(pTilde α k).eval x| ^ 2 ≤ (etaAlpha α * (k : ℝ) ^ (α + 1 / 2)) ^ 2 := by
    rw [mul_pow, etaAlpha_sq_eq, ← Real.rpow_natCast ((k : ℝ) ^ (α + 1 / 2)) 2,
      ← Real.rpow_mul hk_pos.le,
      show (α + 1 / 2) * ((2 : ℕ) : ℝ) = 2 * α + 1 by push_cast; ring]
    refine (abs_pTilde_sq_bound_eq hα hk hx).trans ?_
    rcases le_or_gt 0 α with hnonneg | hneg
    · exact abs_pTilde_pos_sq_nonneg hnonneg hk
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · simpa only [Nat.cast_one] using abs_pTilde_pos_sq_neg_one hα hneg
      · exact abs_pTilde_pos_sq_neg_ge_two hα hneg hk2
  exact le_of_sq_le_sq hsq hrhs_nonneg

end Proposition1

/-! ### 4. Corollary 1: Partial Sum Bounds -/

section Corollary1

private lemma etaAlpha_pow_four (α : ℝ) :
    etaAlpha α ^ 4 = Real.pi * Real.exp (4 * α + 3) / 4 := by
  have hpi4 : (Real.pi ^ (1 / 4 : ℝ)) ^ 4 = Real.pi := by
    rw [← Real.rpow_natCast (Real.pi ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul Real.pi_pos.le]
    norm_num
  have hexp4 : (Real.exp (α + 3 / 4)) ^ 4 = Real.exp (4 * α + 3) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hs2 : (Real.sqrt 2) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
  rw [etaAlpha_def, div_pow, mul_pow, hpi4, hexp4, hs2]

/-- Corollary 1 (`\label{bound_Sum}` constant comparison): for `α ≥ -1 / 2`,
`CAlpha α ≤ etaAlpha α / (α + 3 / 2)`. -/
theorem CAlpha_le_etaAlpha_div {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) :
    CAlpha α ≤ etaAlpha α / (α + 3 / 2) := by
  have ha34_pos : 0 < α + 3 / 4 := by linarith
  have ha32_pos : 0 < α + 3 / 2 := by linarith
  have hC_pos : 0 < CAlpha α := CAlpha_pos hα
  have hR_pos : 0 < etaAlpha α / (α + 3 / 2) := div_pos etaAlpha_pos ha32_pos
  have h4_lhs : CAlpha α ^ 4 = Real.pi / Real.exp 2 * (α + 3 / 4) := by
    rw [CAlpha_def, ← Real.rpow_natCast _ 4,
      ← Real.rpow_mul (mul_pos (div_pos Real.pi_pos (Real.exp_pos 2)) ha34_pos).le]
    norm_num
  have h4_rhs : (etaAlpha α / (α + 3 / 2)) ^ 4 =
      Real.pi * Real.exp (4 * α + 3) / (4 * (α + 3 / 2) ^ 4) := by
    rw [div_pow, etaAlpha_pow_four, div_div, mul_comm 4]
  have hadd : (4 / 5 : ℝ) * (α + 3 / 2) ≤ Real.exp ((4 / 5 : ℝ) * (α + 3 / 2) - 1) := by
    linarith [Real.add_one_le_exp ((4 / 5 : ℝ) * (α + 3 / 2) - 1)]
  have hpow5 : ((4 / 5 : ℝ) * (α + 3 / 2)) ^ 5 ≤ Real.exp (4 * α + 1) := by
    have h := pow_le_pow_left₀ (by positivity) hadd 5
    rwa [← Real.exp_nat_mul,
      show ((5 : ℕ) : ℝ) * ((4 / 5 : ℝ) * (α + 3 / 2) - 1) = 4 * α + 1 by push_cast; ring] at h
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have h16_lt_e4 : (3125 : ℝ) / 256 ≤ Real.exp 4 := by
    have hpow4 : (2 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
      pow_le_pow_left₀ zero_le_two h2_lt_e.le 4
    rw [← Real.exp_nat_mul] at hpow4
    norm_num at hpow4
    linarith
  have hcore : 4 * (α + 3 / 4) * (α + 3 / 2) ^ 4 ≤ Real.exp (4 * α + 5) := by
    calc 4 * (α + 3 / 4) * (α + 3 / 2) ^ 4
        ≤ 4 * (α + 3 / 2) * (α + 3 / 2) ^ 4 := by gcongr; linarith
      _ = (3125 / 256 : ℝ) * ((4 / 5 : ℝ) * (α + 3 / 2)) ^ 5 := by ring
      _ ≤ Real.exp 4 * Real.exp (4 * α + 1) :=
          mul_le_mul h16_lt_e4 hpow5 (by positivity) (by positivity)
      _ = Real.exp (4 * α + 5) := by rw [← Real.exp_add]; ring_nf
  have hpow4_le : CAlpha α ^ 4 ≤ (etaAlpha α / (α + 3 / 2)) ^ 4 := by
    rw [h4_lhs, h4_rhs, div_mul_eq_mul_div,
      div_le_div_iff₀ (Real.exp_pos 2) (by positivity)]
    have hexp_eq : Real.exp (4 * α + 3) * Real.exp 2 = Real.exp (4 * α + 5) := by
      rw [← Real.exp_add]; ring_nf
    calc Real.pi * (α + 3 / 4) * (4 * (α + 3 / 2) ^ 4)
        = Real.pi * (4 * (α + 3 / 4) * (α + 3 / 2) ^ 4) := by ring
      _ ≤ Real.pi * Real.exp (4 * α + 5) := by gcongr
      _ = Real.pi * Real.exp (4 * α + 3) * Real.exp 2 := by rw [← hexp_eq]; ring
  exact le_of_pow_le_pow_left₀ (by norm_num) hR_pos.le hpow4_le

private lemma two_div_sqrt_pi_le_etaAlpha_neg_half :
    2 / Real.sqrt Real.pi ≤ etaAlpha (-(1 / 2 : ℝ)) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlhs4 : (2 / Real.sqrt Real.pi) ^ 4 = 16 / Real.pi ^ 2 := by
    rw [div_pow, show (Real.sqrt Real.pi) ^ 4 = Real.pi ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]]
    norm_num
  have hrhs4 : etaAlpha (-(1 / 2 : ℝ)) ^ 4 = Real.pi * Real.exp 1 / 4 := by
    rw [etaAlpha_pow_four]; norm_num
  have hpow4_le : (2 / Real.sqrt Real.pi) ^ 4 ≤ etaAlpha (-(1 / 2 : ℝ)) ^ 4 := by
    rw [hlhs4, hrhs4, div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hpi3 : (27 : ℝ) < Real.pi ^ 3 := by nlinarith
    calc 16 * 4 = (64 : ℝ) := by norm_num
      _ ≤ 27 * 2.7182818283 := by norm_num
      _ ≤ Real.pi ^ 3 * Real.exp 1 := by gcongr
      _ = Real.pi * Real.exp 1 * Real.pi ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) etaAlpha_pos.le hpow4_le

private lemma pTilde_term_bound {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(pTilde α k).eval x| ≤
      etaAlpha α * (if k = 0 then (α + 3 / 2)⁻¹ else (k : ℝ) ^ (α + 1 / 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [↓reduceIte]
    rw [← div_eq_mul_inv]
    exact (abs_pTilde_zero_le hα x).trans (CAlpha_le_etaAlpha_div hα)
  · simp only [hk.ne', ↓reduceIte]
    rcases eq_or_lt_of_le hα with rfl | hαlt
    · have h1 : |(pTilde (-(1 / 2 : ℝ)) k).eval x| ≤ 2 / Real.sqrt Real.pi :=
        abs_pTilde_neg_half_le hk hx
      have h2 := two_div_sqrt_pi_le_etaAlpha_neg_half
      simpa [show (-(1 / 2 : ℝ)) + 1 / 2 = 0 by norm_num] using h1.trans h2
    · exact abs_pTilde_pos_le hαlt hk hx

private lemma sum_pTilde_term_bound_le {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        etaAlpha α * (if k = 0 then (α + 3 / 2)⁻¹ else (k : ℝ) ^ (α + 1 / 2)) ≤
      etaAlpha α * ((N : ℝ) + 1) ^ (α + 3 / 2) / (α + 3 / 2) := by
  rw [← Finset.mul_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ etaAlpha_pos.le
  rcases eq_or_lt_of_le hα with rfl | hαlt
  · rw [show -(1 / 2 : ℝ) + 3 / 2 = 1 by norm_num, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
    have hterm1 : ∀ k ∈ Finset.range (N + 1),
        (if k = 0 then (1 : ℝ)⁻¹ else (k : ℝ) ^ (0 : ℝ)) = 1 := fun k _ ↦ by
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Real.rpow_one, div_one]
    push_cast
    exact le_rfl
  · have hNpos : 0 < N + 1 := by omega
    have hsum_split :
        ∑ k ∈ Finset.range (N + 1), (if k = 0 then (α + 3 / 2)⁻¹ else (k : ℝ) ^ (α + 1 / 2)) =
          (∫ t in (0 : ℝ)..1, t ^ (α + 1 / 2)) +
            ∑ k ∈ Finset.Ico 1 (N + 1), (k : ℝ) ^ (α + 1 / 2) := by
      have hit0 : (if (0 : ℕ) = 0 then (α + 3 / 2)⁻¹
          else ((0 : ℕ) : ℝ) ^ (α + 1 / 2)) = (α + 3 / 2)⁻¹ :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hint0 : ∫ t in (0 : ℝ)..1, t ^ (α + 1 / 2) = (α + 3 / 2)⁻¹ := by
        rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
          sub_zero, show α + 1 / 2 + 1 = α + 3 / 2 by ring, one_div]
      have hico : ∑ k ∈ Finset.Ico 1 (N + 1),
            (if k = 0 then (α + 3 / 2)⁻¹ else (k : ℝ) ^ (α + 1 / 2)) =
          ∑ k ∈ Finset.Ico 1 (N + 1), (k : ℝ) ^ (α + 1 / 2) :=
        Finset.sum_congr rfl fun k hk ↦
          ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Ico.mp hk).1; omega
      rw [Finset.sum_range_eq_add_Ico _ hNpos, hit0, hico, ← hint0]
    have hint_k : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ^ (α + 1 / 2) ≤ ∫ t in (k : ℝ)..((k : ℝ) + 1), t ^ (α + 1 / 2) := by
      intro k hk
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α + 1 / 2)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
      have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (α + 1 / 2)) volume (k : ℝ) ((k : ℝ) + 1) :=
        hcont.intervalIntegrable_of_Icc (by linarith)
      have hconst : ∫ _ in (k : ℝ)..((k : ℝ) + 1), (k : ℝ) ^ (α + 1 / 2) =
          (k : ℝ) ^ (α + 1 / 2) := by simp
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint
        fun t ht ↦ Real.rpow_le_rpow hk0 ht.1 (by linarith)
    have hsum_int :
        (∫ t in (0 : ℝ)..1, t ^ (α + 1 / 2)) +
          ∑ k ∈ Finset.Ico 1 (N + 1), (k : ℝ) ^ (α + 1 / 2) ≤
        ∑ k ∈ Finset.range (N + 1), ∫ t in (k : ℝ)..((k : ℝ) + 1), t ^ (α + 1 / 2) := by
      rw [Finset.sum_range_eq_add_Ico _ hNpos, Nat.cast_zero, zero_add]
      exact add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ hint_k k (Finset.mem_Ico.mp hk).1)
    have htelescope :
        ∑ k ∈ Finset.range (N + 1), ∫ t in (k : ℝ)..((k : ℝ) + 1), t ^ (α + 1 / 2) =
          ∫ t in (0 : ℝ)..((N : ℝ) + 1), t ^ (α + 1 / 2) := by
      have hint_all : ∀ k < N + 1,
          IntervalIntegrable (fun t : ℝ ↦ t ^ (α + 1 / 2)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro k _
        have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (α + 1 / 2))
            (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
          continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
        exact hcont.intervalIntegrable_of_Icc (by push_cast; linarith)
      have h := intervalIntegral.sum_integral_adjacent_intervals hint_all
      simpa [Nat.cast_add, Nat.cast_one] using h
    have heval_N :
        ∫ t in (0 : ℝ)..((N : ℝ) + 1), t ^ (α + 1 / 2) =
          ((N : ℝ) + 1) ^ (α + 3 / 2) / (α + 3 / 2) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
        show α + 1 / 2 + 1 = α + 3 / 2 by ring]
    exact hsum_split ▸ hsum_int.trans_eq (htelescope.trans heval_N)

/-- Corollary 1: for `α ≥ -1 / 2`, `N ≥ 1`, and any points
`x_k ∈ [-1, 1]`, `∑_{k=0}^N |pTilde α k (x_k)| ≤ η_α (N + 1)^{α + 3/2} / (α + 3/2)`. -/
theorem sum_abs_pTilde_le {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin (N + 1) → ℝ) (hx : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ k : Fin (N + 1), |(pTilde α k).eval (x k)| ≤
      etaAlpha α * ((N : ℝ) + 1) ^ (α + 3 / 2) / (α + 3 / 2) := by
  have h1 : ∑ k : Fin (N + 1), |(pTilde α k).eval (x k)| ≤
      ∑ k : Fin (N + 1),
        etaAlpha α * (if (k : ℕ) = 0 then (α + 3 / 2)⁻¹ else ((k : ℕ) : ℝ) ^ (α + 1 / 2)) :=
    Finset.sum_le_sum fun k _ ↦ pTilde_term_bound hα k (hx k)
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ etaAlpha α * (if k = 0 then (α + 3 / 2)⁻¹ else (k : ℝ) ^ (α + 1 / 2)))] at h1
  exact h1.trans (sum_pTilde_term_bound_le hα hN)

/-- Corollary 1 (`\label{bound_Sum}`, `sSup` form): for `α ≥ -1 / 2` and `N ≥ 1`,
`∑_{k=0}^N sSup_{x ∈ [-1, 1]} |pTilde α k (x)| ≤ η_α (N + 1)^{α + 3/2} / (α + 3/2)`. -/
theorem sum_sSup_abs_pTilde_le {α : ℝ} (hα : -(1 / 2 : ℝ) ≤ α) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1),
        sSup ((fun x ↦ |(pTilde α k).eval x|) '' Set.Icc (-1 : ℝ) 1) ≤
      etaAlpha α * ((N : ℝ) + 1) ^ (α + 3 / 2) / (α + 3 / 2) := by
  have hne : ∀ k : ℕ, ((fun x ↦ |(pTilde α k).eval x|) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
    fun k ↦ ⟨|(pTilde α k).eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hterm : ∑ k ∈ Finset.range (N + 1),
        sSup ((fun x ↦ |(pTilde α k).eval x|) '' Set.Icc (-1 : ℝ) 1) ≤
      ∑ k ∈ Finset.range (N + 1),
        etaAlpha α * (if k = 0 then (α + 3 / 2)⁻¹ else (k : ℝ) ^ (α + 1 / 2)) := by
    refine Finset.sum_le_sum fun k _ ↦ csSup_le (hne k) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact pTilde_term_bound hα k hx
  exact hterm.trans (sum_pTilde_term_bound_le hα hN)

end Corollary1

end

end Papers.arxiv_2208_02891
