module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, and Iryna Tarasenko,
"An extremal problem for odd univalent polynomials", arXiv:2208.02054 (2022-08-03),
https://arxiv.org/abs/2208.02054.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_02054.ExtremalProblem

import PaperLib.Analysis.SpecialFunctions.TrigProducts
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

/-!
# Boundary Parameterization and Statements A–C for the Extremal Polynomial

This module develops the boundary curve `t ↦ (extBoundaryRe N t, extBoundaryIm N t)` of the
extremal odd polynomial `Papers.arxiv_2208_02054.extPolynomial N` along the unit circle
`e^{it}` and proves Statements A, B, and C from Section 3 of Dmitrishin, Gray, Stokolos, and
Tarasenko (`arXiv:2208.02054`, `2022-08-03`):

1. **Boundary parameterization, symmetries, and trigonometric closed forms**:
   `Papers.arxiv_2208_02054.extBoundaryRe` (`u(t)`) and
   `Papers.arxiv_2208_02054.extBoundaryIm` (`v(t)`), continuity and smoothness, parity and
   half-period reflections, and rational trigonometric formulas away from
   `cos (2t) = cos (π / (N + 1))`.
2. **Statement A**:
   strict positivity `0 < extBoundaryIm N t` on `(0, π / 2]` and nonnegativity
   `0 ≤ extBoundaryIm N t` on `[0, π / 2]` for every `1 ≤ N`, using the Gradshteyn--Ryzhik sine
   product factorization and continuity at `t₀ = π / (2N + 2)`.
3. **Statement B**:
   for `2 ≤ N`, `extBoundaryRe N` is strictly positive and strictly decreasing on
   `[0, 3π / (2N + 2))`, and for every `1 ≤ N`, `extBoundaryRe N` is strictly decreasing on
   `[0, π / (N + 1)]`.
4. **Statement C**:
   for `2 ≤ N` and `t ∈ (π / (N + 1), π / 2]`, `extBoundaryRe N t < extBoundaryRe N (π / (N + 1))`.

## Main declarations

* `Papers.arxiv_2208_02054.extBoundaryRe`, `Papers.arxiv_2208_02054.extBoundaryRe_def`,
  `Papers.arxiv_2208_02054.extBoundaryIm`, `Papers.arxiv_2208_02054.extBoundaryIm_def`,
  `Papers.arxiv_2208_02054.extPolynomial_eval_exp_eq`,
  `Papers.arxiv_2208_02054.continuous_extBoundaryRe`,
  `Papers.arxiv_2208_02054.continuous_extBoundaryIm`,
  `Papers.arxiv_2208_02054.contDiff_extBoundaryIm`.
* `Papers.arxiv_2208_02054.extBoundaryRe_neg`, `Papers.arxiv_2208_02054.extBoundaryIm_neg`,
  `Papers.arxiv_2208_02054.extBoundaryRe_pi_sub`,
  `Papers.arxiv_2208_02054.extBoundaryIm_pi_sub`,
  `Papers.arxiv_2208_02054.extBoundaryIm_zero`,
  `Papers.arxiv_2208_02054.extBoundaryRe_pi_div_two`,
  `Papers.arxiv_2208_02054.extBoundaryIm_pi_div_two`,
  `Papers.arxiv_2208_02054.extBoundaryRe_eq_trig`,
  `Papers.arxiv_2208_02054.extBoundaryIm_eq_trig`.
* `Papers.arxiv_2208_02054.extBoundaryIm_pos_of_mem_Ioc`,
  `Papers.arxiv_2208_02054.extBoundaryIm_nonneg_of_mem_Icc`,
  `Papers.arxiv_2208_02054.extBoundaryRe_strictAntiOn_Ico`,
  `Papers.arxiv_2208_02054.extBoundaryRe_strictAntiOn`,
  `Papers.arxiv_2208_02054.extBoundaryRe_pos_of_mem_Ico`,
  `Papers.arxiv_2208_02054.extBoundaryRe_pi_div_add_one_pos`,
  `Papers.arxiv_2208_02054.extBoundaryRe_lt_of_mem_Ioc`.

## Source correspondence

In `Brandt-CMFT_UPDATED.tex` (`arXiv:2208.02054`):

* Section 3 (definitions of `u(t)` and `v(t)`):
  `Papers.arxiv_2208_02054.extBoundaryRe`, `Papers.arxiv_2208_02054.extBoundaryIm`,
  `Papers.arxiv_2208_02054.extBoundaryRe_eq_trig`,
  `Papers.arxiv_2208_02054.extBoundaryIm_eq_trig`.
* Statement A and Section 3.1:
  `Papers.arxiv_2208_02054.extBoundaryIm_pos_of_mem_Ioc`,
  `Papers.arxiv_2208_02054.extBoundaryIm_nonneg_of_mem_Icc`.
* Statement B and Section 3.1:
  `Papers.arxiv_2208_02054.extBoundaryRe_strictAntiOn_Ico`,
  `Papers.arxiv_2208_02054.extBoundaryRe_strictAntiOn`,
  `Papers.arxiv_2208_02054.extBoundaryRe_pos_of_mem_Ico`,
  `Papers.arxiv_2208_02054.extBoundaryRe_pi_div_add_one_pos`.
* Statement C and Section 3.2:
  `Papers.arxiv_2208_02054.extBoundaryRe_lt_of_mem_Ioc`.

## Formalization Notes

* In the proof of Statement B (lines 429--446), the paper prints the parity cases `N` even and
  `N` odd swapped in the product factorizations of `cos ((N + 1) t)`. Here the exact parity-matched
  identities `Real.cos_two_mul_add_one_eq_prod` (for `N` even) and `Real.cos_two_mul_eq_prod`
  (for `N` odd) are used.
-/

public section

namespace Papers.arxiv_2208_02054

open Metric Set
open scoped Polynomial Real Topology

/-! ### 1. Boundary real and imaginary curves and trigonometric formulas -/

/-- The real part `u(t) = Re((extPolynomial N)_ℂ(exp (t * I)))` along the unit circle. -/
noncomputable def extBoundaryRe (N : ℕ) (t : ℝ) : ℝ :=
  (((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).re

/-- Definitional formula for `Papers.arxiv_2208_02054.extBoundaryRe`. -/
theorem extBoundaryRe_def (N : ℕ) (t : ℝ) :
    extBoundaryRe N t =
      (((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).re := by
  rfl

/-- The imaginary part `v(t) = Im((extPolynomial N)_ℂ(exp (t * I)))` along the unit circle. -/
noncomputable def extBoundaryIm (N : ℕ) (t : ℝ) : ℝ :=
  (((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).im

/-- Definitional formula for `Papers.arxiv_2208_02054.extBoundaryIm`. -/
theorem extBoundaryIm_def (N : ℕ) (t : ℝ) :
    extBoundaryIm N t =
      (((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))).im := by
  rfl

/-- Complex value of `(extPolynomial N)_ℂ(exp (t * I))` in terms of `extBoundaryRe` and
`extBoundaryIm`. -/
theorem extPolynomial_eval_exp_eq (N : ℕ) (t : ℝ) :
    ((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I)) =
      (extBoundaryRe N t : ℂ) + (extBoundaryIm N t : ℂ) * Complex.I :=
  (Complex.re_add_im _).symm

private lemma continuous_extPolynomial_exp (N : ℕ) :
    Continuous (fun t : ℝ ↦
      ((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I))) :=
  ((extPolynomial N).map (algebraMap ℝ ℂ)).differentiable.continuous.comp
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))

/-- Continuity of `extBoundaryRe N` everywhere on `ℝ`. -/
theorem continuous_extBoundaryRe (N : ℕ) : Continuous (extBoundaryRe N) :=
  Complex.continuous_re.comp (continuous_extPolynomial_exp N)

/-- Continuity of `extBoundaryIm N` everywhere on `ℝ`. -/
theorem continuous_extBoundaryIm (N : ℕ) : Continuous (extBoundaryIm N) :=
  Complex.continuous_im.comp (continuous_extPolynomial_exp N)

/-- Smoothness (`ContDiff ℝ ⊤`) of `extBoundaryIm N` everywhere on `ℝ`. -/
theorem contDiff_extBoundaryIm (N : ℕ) : ContDiff ℝ ⊤ (extBoundaryIm N) := by
  have hfun : extBoundaryIm N =
      fun t ↦ ∑ j ∈ Finset.range N, extCoeff N j * Real.sin ((2 * (j : ℝ) + 1) * t) := by
    ext t
    rw [extBoundaryIm_def, extPolynomial_def, oddRealPoly_complex_eval_exp_im]
  rw [hfun]
  fun_prop

private lemma exp_neg_mul_I_eq_conj (t : ℝ) :
    Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [← Complex.exp_conj]; congr 1; simp

private lemma exp_pi_sub_mul_I_eq_neg_conj (t : ℝ) :
    Complex.exp (((Real.pi - t : ℝ) : ℂ) * Complex.I) =
      -starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [← Complex.exp_conj, show ((Real.pi - t : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + (-(t : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  simp [mul_neg]

/-- Even symmetry `u(-t) = u(t)` (`1 ≤ N`). -/
theorem extBoundaryRe_neg {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    extBoundaryRe N (-t) = extBoundaryRe N t := by
  have hnorm := isNormalizedOddRealPoly_extPolynomial hN
  rw [extBoundaryRe_def, extBoundaryRe_def, exp_neg_mul_I_eq_conj, hnorm.eval_conj, Complex.conj_re]

/-- Odd symmetry `v(-t) = -v(t)` (`1 ≤ N`). -/
theorem extBoundaryIm_neg {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    extBoundaryIm N (-t) = -extBoundaryIm N t := by
  have hnorm := isNormalizedOddRealPoly_extPolynomial hN
  rw [extBoundaryIm_def, extBoundaryIm_def, exp_neg_mul_I_eq_conj, hnorm.eval_conj, Complex.conj_im]

/-- Odd reflection `u(π - t) = -u(t)` (`1 ≤ N`). -/
theorem extBoundaryRe_pi_sub {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    extBoundaryRe N (Real.pi - t) = -extBoundaryRe N t := by
  have hnorm := isNormalizedOddRealPoly_extPolynomial hN
  rw [extBoundaryRe_def, extBoundaryRe_def, exp_pi_sub_mul_I_eq_neg_conj, hnorm.eval_neg,
    hnorm.eval_conj, Complex.neg_re, Complex.conj_re]

/-- Even reflection `v(π - t) = v(t)` (`1 ≤ N`). -/
theorem extBoundaryIm_pi_sub {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    extBoundaryIm N (Real.pi - t) = extBoundaryIm N t := by
  have hnorm := isNormalizedOddRealPoly_extPolynomial hN
  rw [extBoundaryIm_def, extBoundaryIm_def, exp_pi_sub_mul_I_eq_neg_conj, hnorm.eval_neg,
    hnorm.eval_conj, Complex.neg_im, Complex.conj_im, neg_neg]

@[simp]
theorem extBoundaryIm_zero {N : ℕ} (hN : 1 ≤ N) : extBoundaryIm N 0 = 0 := by
  have h := extBoundaryIm_neg hN 0; rw [neg_zero] at h; linarith

@[simp]
theorem extBoundaryRe_pi_div_two {N : ℕ} (hN : 1 ≤ N) : extBoundaryRe N (Real.pi / 2) = 0 := by
  have h := extBoundaryRe_pi_sub hN (Real.pi / 2)
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h; linarith

@[simp]
theorem extBoundaryIm_pi_div_two {N : ℕ} (hN : 1 ≤ N) :
    extBoundaryIm N (Real.pi / 2) = extremalValue N := by
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
  rw [extBoundaryIm_def, hexp, ← imagEvalAtI_eq_im, imagEvalAtI_extPolynomial hN]

private lemma pi_div_add_one_eq_two_mul (N : ℕ) :
    Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / (2 * (N : ℝ) + 2)) := by
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]

private lemma sin_alpha_pos (N : ℕ) : 0 < Real.sin (Real.pi / (2 * (N : ℝ) + 2)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

private lemma exp_add_exp_neg (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
      (2 * Real.cos θ : ℝ) := by
  rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_sub_exp_neg (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin θ : ℝ) := by
  rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma extPolynomial_eval_exp_trig {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : Real.cos (2 * t) ≠ Real.cos (Real.pi / ((N : ℝ) + 1))) :
    ((extPolynomial N).map (algebraMap ℝ ℂ)).eval (Complex.exp ((t : ℂ) * Complex.I)) =
      (((4 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 / ((N : ℝ) + 1)) *
          (Real.cos t * Real.cos (((N : ℝ) + 1) * t) ^ 2) /
          (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2 : ℝ) : ℂ) +
        Complex.I *
          (((Real.sin ((2 * (N : ℝ) + 2) * t) * Real.cos t *
              (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) -
            ((N : ℝ) + 1) * Real.sin t *
              (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)))) /
            (((N : ℝ) + 1) *
              (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2) : ℝ) : ℂ) := by
  let z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  let δ : ℝ := Real.pi / ((N : ℝ) + 1)
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let Δ : ℝ := Real.cos (2 * t) - Real.cos δ
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr ht
  have hΔC : ((Δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  have hz_denom : z ^ 4 - 2 * z ^ 2 * (Real.cos δ : ℂ) + 1 =
      Complex.exp (2 * (t : ℂ) * Complex.I) * ((2 * Δ : ℝ) : ℂ) := by
    have h := extDenomPoly_complex_eval_exp_mul_I N t
    rw [extDenomPoly_complex_eval] at h
    simpa [z, δ, Δ] using h
  have hz_denom_ne : z ^ 4 - 2 * z ^ 2 * (Real.cos δ : ℂ) + 1 ≠ 0 := by
    rw [hz_denom]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hΔ))
  have hev := extPolynomial_complex_eval_eq_two hN (z := z) hz_denom_ne
  change (((extPolynomial N).map (algebraMap ℝ ℂ)).eval z) = _
  rw [hev, hz_denom]
  have hz2 : z ^ 2 = Complex.exp (2 * (t : ℂ) * Complex.I) := by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hcos_t : z + z⁻¹ = (2 * Real.cos t : ℂ) := by
    rw [show z⁻¹ = Complex.exp (-(t : ℂ) * Complex.I) by dsimp [z]; rw [← Complex.exp_neg, neg_mul]]
    simpa [z] using exp_add_exp_neg t
  have hsin_t : z - z⁻¹ = 2 * Complex.I * (Real.sin t : ℂ) := by
    rw [show z⁻¹ = Complex.exp (-(t : ℂ) * Complex.I) by dsimp [z]; rw [← Complex.exp_neg, neg_mul]]
    simpa [z] using exp_sub_exp_neg t
  let w : ℂ := Complex.exp (((((N : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hcos_Nt : w + w⁻¹ = (2 * Real.cos (((N : ℝ) + 1) * t) : ℂ) := by
    rw [show w⁻¹ = Complex.exp (-((((N : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I) by
      dsimp [w]; rw [← Complex.exp_neg, neg_mul]]
    simpa [w] using exp_add_exp_neg (((N : ℝ) + 1) * t)
  have hz_pow_half : w ^ 2 = z ^ (2 * N + 2) := by
    dsimp [w, z]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hterm1 :
      -(z * (z ^ 2 - 1) / (z ^ 2 * ((2 * Δ : ℝ) : ℂ))) =
        -(Complex.I * ((Real.sin t / Δ : ℝ) : ℂ)) := by
    have h1 : z * (z ^ 2 - 1) / (z ^ 2 * ((2 * Δ : ℝ) : ℂ)) =
        (z - z⁻¹) / ((2 * Δ : ℝ) : ℂ) := by field_simp [hz_ne, hΔC]
    rw [h1, hsin_t]; push_cast; field_simp [hΔC]
  have hw_rect : w = (Real.cos (((N : ℝ) + 1) * t) : ℂ) +
      Complex.I * (Real.sin (((N : ℝ) + 1) * t) : ℂ) := by
    dsimp [w]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hNC_ne : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast hN_ne
  have hterm2 :
      4 * (Real.sin α : ℂ) ^ 2 *
          (z ^ 3 * (z ^ 2 + 1) * (z ^ (2 * N + 2) + 1) /
            (((N : ℂ) + 1) * (z ^ 2 * ((2 * Δ : ℝ) : ℂ)) ^ 2)) =
        (((4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
            (Real.cos t * Real.cos (((N : ℝ) + 1) * t) ^ 2) / Δ ^ 2 : ℝ) : ℂ)) +
          Complex.I *
            (((4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
              (Real.cos t * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t)) /
                Δ ^ 2 : ℝ) : ℂ)) := by
    have hz_split : z ^ 3 * (z ^ 2 + 1) * (z ^ (2 * N + 2) + 1) / (z ^ 2) ^ 2 =
        (z + z⁻¹) * (w ^ 2 + 1) := by rw [← hz_pow_half]; field_simp [hz_ne]
    have hw_sq : w ^ 2 + 1 = w * (w + w⁻¹) := by field_simp [hw_ne]
    have hden1 : ((N : ℂ) + 1) * (z ^ 2 * ((2 * Δ : ℝ) : ℂ)) ^ 2 =
        (z ^ 2) ^ 2 * (((N : ℂ) + 1) * ((4 * Δ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    have hquot : z ^ 3 * (z ^ 2 + 1) * (z ^ (2 * N + 2) + 1) /
          (((N : ℂ) + 1) * (z ^ 2 * ((2 * Δ : ℝ) : ℂ)) ^ 2) =
        ((Real.cos t * Real.cos (((N : ℝ) + 1) * t) ^ 2 / (((N : ℝ) + 1) * Δ ^ 2) : ℝ) : ℂ) +
          Complex.I *
            ((Real.cos t * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t) /
              (((N : ℝ) + 1) * Δ ^ 2) : ℝ) : ℂ) := by
      rw [hden1, ← div_div, hz_split, hw_sq, hcos_t, hcos_Nt, hw_rect]
      push_cast; field_simp [hNC_ne, hΔC]; ring
    rw [hquot]; push_cast; field_simp [hNC_ne, hΔC]
  have h1cos : 4 * Real.sin α ^ 2 = 2 * (1 - Real.cos δ) := by
    rw [show δ = 2 * α from pi_div_add_one_eq_two_mul N, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq α]
  have hsin_dbl : 2 * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t) =
      Real.sin ((2 * (N : ℝ) + 2) * t) := by
    have h := (Real.sin_two_mul (((N : ℝ) + 1) * t)).symm
    rwa [show 2 * (((N : ℝ) + 1) * t) = (2 * (N : ℝ) + 2) * t by ring] at h
  have him_eq :
      -(Real.sin t / Δ) +
          4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
            (Real.cos t * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t)) / Δ ^ 2 =
        (Real.sin ((2 * (N : ℝ) + 2) * t) * Real.cos t * (1 - Real.cos δ) -
          ((N : ℝ) + 1) * Real.sin t * Δ) / (((N : ℝ) + 1) * Δ ^ 2) := by
    calc -(Real.sin t / Δ) +
          4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
            (Real.cos t * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t)) / Δ ^ 2
        = -(Real.sin t / Δ) + (1 - Real.cos δ) / ((N : ℝ) + 1) *
            (Real.cos t * (2 * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t))) /
            Δ ^ 2 := by rw [h1cos]; ring
      _ = _ := by rw [hsin_dbl]; field_simp [hN_ne, hΔ]; ring
  rw [← hz2, hterm1, hterm2]
  dsimp only [α, Δ, δ] at him_eq ⊢
  rw [show -(Complex.I * ((Real.sin t / Δ : ℝ) : ℂ)) +
      ((((4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
          (Real.cos t * Real.cos (((N : ℝ) + 1) * t) ^ 2) / Δ ^ 2 : ℝ) : ℂ)) +
        Complex.I *
          (((4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
            (Real.cos t * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t)) /
              Δ ^ 2 : ℝ) : ℂ))) =
      ((((4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
          (Real.cos t * Real.cos (((N : ℝ) + 1) * t) ^ 2) / Δ ^ 2 : ℝ) : ℂ)) +
        Complex.I *
          ((-(Real.sin t / Δ) +
            4 * Real.sin α ^ 2 / ((N : ℝ) + 1) *
              (Real.cos t * Real.sin (((N : ℝ) + 1) * t) * Real.cos (((N : ℝ) + 1) * t)) /
                Δ ^ 2 : ℝ) : ℂ)) by push_cast; ring,
    him_eq]

/-- Closed-form trigonometric expression for `u(t)` away from `cos (2t) = cos (π / (N + 1))`. -/
theorem extBoundaryRe_eq_trig {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : Real.cos (2 * t) ≠ Real.cos (Real.pi / ((N : ℝ) + 1))) :
    extBoundaryRe N t =
      (4 * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 / ((N : ℝ) + 1)) *
        (Real.cos t * Real.cos (((N : ℝ) + 1) * t) ^ 2) /
          (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2 := by
  rw [extBoundaryRe_def, extPolynomial_eval_exp_trig hN ht, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

/-- Closed-form trigonometric expression for `v(t)` away from `cos (2t) = cos (π / (N + 1))`. -/
theorem extBoundaryIm_eq_trig {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : Real.cos (2 * t) ≠ Real.cos (Real.pi / ((N : ℝ) + 1))) :
    extBoundaryIm N t =
      (Real.sin ((2 * (N : ℝ) + 2) * t) * Real.cos t *
          (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) -
        ((N : ℝ) + 1) * Real.sin t *
          (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)))) /
        (((N : ℝ) + 1) * (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2) := by
  rw [extBoundaryIm_def, extPolynomial_eval_exp_trig hN ht, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cos_two_mul_sub_cos_eq (t θ : ℝ) :
    Real.cos (2 * t) - Real.cos (2 * θ) = 2 * (Real.sin θ ^ 2 - Real.sin t ^ 2) := by
  rw [Real.cos_two_mul, Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq θ]

private lemma one_sub_cos_two_mul (θ : ℝ) :
    1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
  rw [Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma cos_two_mul_ne_of_mem_Ico {N : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) (htne : t ≠ Real.pi / (2 * (N : ℝ) + 2)) :
    Real.cos (2 * t) ≠ Real.cos (Real.pi / ((N : ℝ) + 1)) := by
  intro hcos
  apply htne
  have harg := pi_div_add_one_eq_two_mul N
  rw [harg] at hcos
  have h1 : 2 * t ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have h2 : 2 * (Real.pi / (2 * (N : ℝ) + 2)) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, ?_⟩
    rw [← harg, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  linarith [Real.injOn_cos h1 h2 hcos]

/-! ### 2. Statement A: positivity of `v(t)` on `(0, π / 2]` -/

private lemma prod_insert_one_Icc (m : ℕ) (hm : 1 ≤ m) (f : ℕ → ℝ) :
    ∏ k ∈ Finset.Icc 1 m, f k = f 1 * ∏ k ∈ Finset.Icc 2 m, f k := by
  have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert (by simp)]

private lemma extBoundaryIm_prod_formula {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) (htne : t ≠ Real.pi / (2 * (N : ℝ) + 2)) :
    extBoundaryIm N t =
      (Real.sin t / (Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) *
        (1 / 2 - Real.cos t ^ 2 *
          ∏ k ∈ Finset.Icc 2 N,
            (1 - Real.sin t ^ 2 /
              Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hcos_ne := cos_two_mul_ne_of_mem_Ico ht0 ht1 htne
  rw [extBoundaryIm_eq_trig hN hcos_ne]
  have hδ := pi_div_add_one_eq_two_mul N
  have hΔ : Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)) =
      2 * (Real.sin α ^ 2 - Real.sin t ^ 2) := by rw [hδ, cos_two_mul_sub_cos_eq]
  have hΔ_ne : Real.sin t ^ 2 - Real.sin α ^ 2 ≠ 0 := fun h0 ↦ hcos_ne <| by
    rw [← sub_eq_zero, hδ, cos_two_mul_sub_cos_eq]; linarith
  have hΔ'_ne : Real.sin α ^ 2 - Real.sin t ^ 2 ≠ 0 := fun h0 ↦ hΔ_ne (by linarith)
  have h1cos : 1 - Real.cos (Real.pi / ((N : ℝ) + 1)) = 2 * Real.sin α ^ 2 := by
    rw [hδ, one_sub_cos_two_mul]
  let f : ℕ → ℝ := fun k ↦
    1 - Real.sin t ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2
  have hsin_prod : Real.sin ((2 * (N : ℝ) + 2) * t) =
      2 * ((N : ℝ) + 1) * Real.sin t * Real.cos t * ∏ k ∈ Finset.Icc 1 N, f k := by
    have h := Real.sin_two_mul_eq_prod (N + 1) (by omega) t
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast, Nat.add_sub_cancel] at h
    rw [show (2 * (N : ℝ) + 2) * t = 2 * ((N : ℝ) + 1) * t by ring, h]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp [f]
    rw [show 2 * (N : ℝ) + 2 = 2 * ((N : ℝ) + 1) by ring]
  have hsinα_ne : Real.sin α ≠ 0 := (sin_alpha_pos N).ne'
  have hf1 : f 1 = -(Real.sin t ^ 2 - Real.sin α ^ 2) / Real.sin α ^ 2 := by
    dsimp [f]
    rw [Nat.cast_one, one_mul]
    change 1 - Real.sin t ^ 2 / Real.sin α ^ 2 = -(Real.sin t ^ 2 - Real.sin α ^ 2) / Real.sin α ^ 2
    rw [one_sub_div (pow_ne_zero 2 hsinα_ne)]
    ring
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [hsin_prod, prod_insert_one_Icc N hN f, hf1, h1cos, hΔ]
  set P : ℝ := ∏ k ∈ Finset.Icc 2 N, f k
  set S : ℝ := Real.sin α
  set T : ℝ := Real.sin t
  have hS_ne : S ≠ 0 := hsinα_ne
  have hΔ_ne' : T ^ 2 - S ^ 2 ≠ 0 := hΔ_ne
  have hΔ'_ne' : S ^ 2 - T ^ 2 ≠ 0 := hΔ'_ne
  change (2 * ((N : ℝ) + 1) * T * Real.cos t *
        ((-(T ^ 2 - S ^ 2) / S ^ 2) * P) * Real.cos t * (2 * S ^ 2) -
      ((N : ℝ) + 1) * T * (2 * (S ^ 2 - T ^ 2))) /
      (((N : ℝ) + 1) * (2 * (S ^ 2 - T ^ 2)) ^ 2) =
    (T / (T ^ 2 - S ^ 2)) * (1 / 2 - Real.cos t ^ 2 * P)
  field_simp [hN_ne, hS_ne, hΔ_ne', hΔ'_ne']
  ring

private lemma pi_div_add_one_le_pi_div_two {N : ℕ} (hN : 2 ≤ N) :
    Real.pi / ((N : ℝ) + 1) ≤ Real.pi / 2 := by
  rw [div_le_div_iff₀ (by positivity) zero_lt_two]
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith [Real.pi_pos]

private lemma one_lt_add_one_mul_sin_pi_div {N : ℕ} (hN : 2 ≤ N) :
    1 < ((N : ℝ) + 1) * Real.sin (Real.pi / ((N : ℝ) + 1)) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hx : Real.pi / ((N : ℝ) + 1) ∈ Set.Ioo 0 (Real.pi / 2) := by
    refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
    rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
    linarith
  have hj := Real.mul_lt_sin hx.1 hx.2
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcalc : ((N : ℝ) + 1) * ((2 / Real.pi) * (Real.pi / ((N : ℝ) + 1))) = 2 := by
    field_simp [hden, hpi]
  nlinarith [mul_lt_mul_of_pos_left hj (by positivity : (0 : ℝ) < (N : ℝ) + 1)]

private lemma sin_sq_div_sin_sq_lt_one {t θ : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < θ)
    (hθ0 : 0 < θ) (hθ_pi2 : θ ≤ Real.pi / 2) :
    Real.sin t ^ 2 / Real.sin θ ^ 2 < 1 := by
  have hsin_lt : Real.sin t < Real.sin θ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_pi2 ht_lt
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [hθ_pi2, Real.pi_pos])
  have hsin_t_nn : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [ht_lt, hθ_pi2, Real.pi_pos])
  rw [div_lt_one (pow_pos hsin_pos 2)]
  exact sq_lt_sq' (by linarith) hsin_lt

private lemma prod_sin_factor_pos_on_Ioo_alpha {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < Real.pi / ((N : ℝ) + 1)) :
    0 < ∏ k ∈ Finset.Icc 2 N,
      (1 - Real.sin t ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) := by
  refine Finset.prod_pos fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
  let θ : ℝ := (k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)
  have hθ0 : 0 < θ := div_pos (mul_pos (by linarith) Real.pi_pos) (by positivity)
  have hθ_pi2 : θ ≤ Real.pi / 2 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
  have hmul : 2 * ((N : ℝ) + 1) ≤ (k : ℝ) * ((N : ℝ) + 1) := by nlinarith
  have ht_lt : t < θ := ht1.trans_le (by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hmul Real.pi_pos.le])
  exact sub_pos.mpr (sin_sq_div_sin_sq_lt_one ht0 ht_lt hθ0 hθ_pi2)

private lemma prod_sin_factor_antitoneOn {N : ℕ} (hN : 2 ≤ N) :
    AntitoneOn
      (fun t : ℝ ↦ ∏ k ∈ Finset.Icc 2 N,
        (1 - Real.sin t ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2))
      (Set.Ico 0 (Real.pi / ((N : ℝ) + 1))) := by
  intro t₁ ht₁ t₂ ht₂ hle
  refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
    let θ : ℝ := (k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)
    have hθ0 : 0 < θ := div_pos (mul_pos (by linarith) Real.pi_pos) (by positivity)
    have hθ_pi2 : θ ≤ Real.pi / 2 := by
      dsimp [θ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
    have hmul : 2 * ((N : ℝ) + 1) ≤ (k : ℝ) * ((N : ℝ) + 1) := by nlinarith
    have ht_lt : t₂ < θ := ht₂.2.trans_le (by
      dsimp [θ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hmul Real.pi_pos.le])
    exact sub_nonneg.mpr (sin_sq_div_sin_sq_lt_one ht₂.1 ht_lt hθ0 hθ_pi2).le
  · have hle_pi2 := pi_div_add_one_le_pi_div_two hN
    have hsin_le : Real.sin t₁ ≤ Real.sin t₂ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht₁.1, Real.pi_pos])
        (ht₂.2.le.trans hle_pi2) hle
    have hsin1_nn : 0 ≤ Real.sin t₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht₁.1 (by linarith [ht₁.2, hle_pi2, Real.pi_pos])
    have hsq : Real.sin t₁ ^ 2 ≤ Real.sin t₂ ^ 2 := by nlinarith
    exact sub_le_sub_left (div_le_div_of_nonneg_right hsq (sq_nonneg _)) 1

private lemma prod_sin_factor_at_alpha {N : ℕ} (hN : 2 ≤ N) :
    Real.cos (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 *
        ∏ k ∈ Finset.Icc 2 N,
          (1 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 /
            Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) = 1 / 2 := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let t1 : ℝ := Real.pi / ((N : ℝ) + 1)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt_t1 : α < t1 := by
    dsimp [α, t1]
    rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
    linarith
  have ht1_le : t1 ≤ Real.pi / 2 := pi_div_add_one_le_pi_div_two hN
  let P : ℝ → ℝ := fun t ↦ ∏ k ∈ Finset.Icc 2 N,
    (1 - Real.sin t ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2)
  have hP_cont : Continuous P := by fun_prop
  let h : ℝ → ℝ := fun t ↦ 1 / 2 - Real.cos t ^ 2 * P t
  have hh_cont : Continuous h := by fun_prop
  have hsin_α_pos : 0 < Real.sin α := sin_alpha_pos N
  have hlim_zero : Filter.Tendsto h (𝓝[>] α) (𝓝 0) := by
    let q : ℝ → ℝ := fun t ↦ (Real.sin t ^ 2 - Real.sin α ^ 2) / Real.sin t
    have hq_lim : Filter.Tendsto q (𝓝[>] α) (𝓝 0) := by
      have hc : ContinuousAt q α :=
        ((Real.continuous_sin.pow 2).sub continuous_const).continuousAt.div
          Real.continuous_sin.continuousAt hsin_α_pos.ne'
      have hqα : q α = 0 := by simp [q]
      rw [← hqα]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hv_lim : Filter.Tendsto (extBoundaryIm N) (𝓝[>] α) (𝓝 (extBoundaryIm N α)) :=
      (continuous_extBoundaryIm N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hmul := hv_lim.mul hq_lim
    rw [mul_zero] at hmul
    have hev : (fun t ↦ extBoundaryIm N t * q t) =ᶠ[𝓝[>] α] h := by
      filter_upwards [Ioo_mem_nhdsGT hα_lt_t1] with t ht
      have ht_pos : 0 < t := hα_pos.trans ht.1
      have ht_pi2 : t ≤ Real.pi / 2 := (ht.2.trans_le ht1_le).le
      have hsin_t_pos : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [ht_pi2, Real.pi_pos])
      have hsin_lt : Real.sin α < Real.sin t :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht_pi2 ht.1
      have hsin_α_nn : 0 ≤ Real.sin α := hsin_α_pos.le
      have hΔ : Real.sin t ^ 2 - Real.sin α ^ 2 ≠ 0 := by nlinarith
      set prodP : ℝ := ∏ k ∈ Finset.Icc 2 N,
        (1 - Real.sin t ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2)
      rw [extBoundaryIm_prod_formula (by omega) ht_pos.le ht_pi2 ht.1.ne']
      dsimp [q, h, P, α]
      set S : ℝ := Real.sin (Real.pi / (2 * (N : ℝ) + 2))
      set T : ℝ := Real.sin t
      have hT_ne : T ≠ 0 := hsin_t_pos.ne'
      have hΔ' : T ^ 2 - S ^ 2 ≠ 0 := hΔ
      change (T / (T ^ 2 - S ^ 2)) * (1 / 2 - Real.cos t ^ 2 * prodP) *
          ((T ^ 2 - S ^ 2) / T) =
        1 / 2 - Real.cos t ^ 2 * prodP
      field_simp [hT_ne, hΔ']
    exact hmul.congr' hev
  have hhα : h α = 0 :=
    tendsto_nhds_unique (hh_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim_zero
  dsimp [h, P, α] at hhα
  linarith

private lemma extBoundaryIm_pos_on_Ioo_pi_div {N : ℕ} (hN : 2 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / ((N : ℝ) + 1))) :
    0 < extBoundaryIm N t := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let t1 : ℝ := Real.pi / ((N : ℝ) + 1)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have ht1_le : t1 ≤ Real.pi / 2 := pi_div_add_one_le_pi_div_two hN
  have hα_lt_t1 : α < t1 := by
    dsimp [α, t1]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
    linarith
  let P : ℝ → ℝ := fun s ↦ ∏ k ∈ Finset.Icc 2 N,
    (1 - Real.sin s ^ 2 / Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2)
  have hP_anti := prod_sin_factor_antitoneOn hN
  have hP_alpha_pos : 0 < P α := prod_sin_factor_pos_on_Ioo_alpha hN hα_pos.le hα_lt_t1
  have hP_eq : Real.cos α ^ 2 * P α = 1 / 2 := prod_sin_factor_at_alpha hN
  have hsin_α_pos : 0 < Real.sin α := sin_alpha_pos N
  have hcos_sq_sub : ∀ s : ℝ, Real.cos s ^ 2 - Real.cos α ^ 2 = Real.sin α ^ 2 - Real.sin s ^ 2 :=
    fun s ↦ by linarith [Real.sin_sq_add_cos_sq s, Real.sin_sq_add_cos_sq α]
  have hlow_left : ∀ s ∈ Set.Ioo 0 α, Real.sin s * P α ≤ extBoundaryIm N s := by
    intro s hs
    have hs_pi2 : s ≤ Real.pi / 2 := (hs.2.trans hα_lt_t1).le.trans ht1_le
    have hsin_s_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs_pi2, Real.pi_pos])
    have hsin_lt : Real.sin s < Real.sin α :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hs.1, Real.pi_pos])
        (hα_lt_t1.le.trans ht1_le) hs.2
    have hsin_s_nn : 0 ≤ Real.sin s := hsin_s_pos.le
    have hΔ_pos : 0 < Real.sin α ^ 2 - Real.sin s ^ 2 := by nlinarith
    have hPs : P α ≤ P s :=
      hP_anti ⟨hs.1.le, hs.2.trans hα_lt_t1⟩ ⟨hα_pos.le, hα_lt_t1⟩ hs.2.le
    have hfactor : (Real.sin α ^ 2 - Real.sin s ^ 2) * P α ≤ Real.cos s ^ 2 * P s - 1 / 2 := by
      have hdiff : Real.cos s ^ 2 * P s - 1 / 2 =
          (Real.sin α ^ 2 - Real.sin s ^ 2) * P s + Real.cos α ^ 2 * (P s - P α) := by
        rw [← hP_eq, ← hcos_sq_sub s]; ring
      nlinarith [mul_le_mul_of_nonneg_left hPs hΔ_pos.le,
        mul_nonneg (sq_nonneg (Real.cos α)) (sub_nonneg.mpr hPs)]
    rw [extBoundaryIm_prod_formula (by omega) hs.1.le hs_pi2 hs.2.ne]
    change Real.sin s * P α ≤
      (Real.sin s / (Real.sin s ^ 2 - Real.sin α ^ 2)) * (1 / 2 - Real.cos s ^ 2 * P s)
    rw [show (Real.sin s / (Real.sin s ^ 2 - Real.sin α ^ 2)) * (1 / 2 - Real.cos s ^ 2 * P s) =
        (Real.sin s / (Real.sin α ^ 2 - Real.sin s ^ 2)) * (Real.cos s ^ 2 * P s - 1 / 2) by
      have hne : Real.sin s ^ 2 - Real.sin α ^ 2 ≠ 0 := by nlinarith
      field_simp [hne]; ring]
    calc Real.sin s * P α
        = (Real.sin s / (Real.sin α ^ 2 - Real.sin s ^ 2)) *
            ((Real.sin α ^ 2 - Real.sin s ^ 2) * P α) := by field_simp [hΔ_pos.ne']
      _ ≤ (Real.sin s / (Real.sin α ^ 2 - Real.sin s ^ 2)) * (Real.cos s ^ 2 * P s - 1 / 2) :=
          mul_le_mul_of_nonneg_left hfactor (div_nonneg hsin_s_pos.le hΔ_pos.le)
  rcases lt_trichotomy t α with hlt | rfl | hgt
  · have hsin_t_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, ht1_le, Real.pi_pos])
    exact lt_of_lt_of_le (mul_pos hsin_t_pos hP_alpha_pos) (hlow_left t ⟨ht.1, hlt⟩)
  · have hlim_lhs : Filter.Tendsto (fun s ↦ Real.sin s * P α) (𝓝[<] α)
        (𝓝 (Real.sin α * P α)) :=
      (Real.continuous_sin.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_rhs : Filter.Tendsto (extBoundaryIm N) (𝓝[<] α) (𝓝 (extBoundaryIm N α)) :=
      (continuous_extBoundaryIm N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle : Real.sin α * P α ≤ extBoundaryIm N α :=
      le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hα_pos) hlow_left)
    exact lt_of_lt_of_le (mul_pos hsin_α_pos hP_alpha_pos) hle
  · have ht_pi2 : t ≤ Real.pi / 2 := ht.2.le.trans ht1_le
    have hsin_t_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht_pi2, Real.pi_pos])
    have hsin_lt : Real.sin α < Real.sin t :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht_pi2 hgt
    have hsin_α_nn : 0 ≤ Real.sin α := hsin_α_pos.le
    have hΔ_pos : 0 < Real.sin t ^ 2 - Real.sin α ^ 2 := by nlinarith
    have hPt : P t ≤ P α := hP_anti ⟨hα_pos.le, hα_lt_t1⟩ ⟨ht.1.le, ht.2⟩ hgt.le
    have hcos_lt : Real.cos t < Real.cos α :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hα_pos.le (ht_pi2.trans (by linarith [Real.pi_pos])) hgt
    have hcos_t_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht_pi2⟩
    have hcos_sq_lt : Real.cos t ^ 2 < Real.cos α ^ 2 := by nlinarith
    have hfactor : 0 < 1 / 2 - Real.cos t ^ 2 * P t := by
      have h1 : Real.cos t ^ 2 * P t ≤ Real.cos t ^ 2 * P α :=
        mul_le_mul_of_nonneg_left hPt (sq_nonneg _)
      have h2 : Real.cos t ^ 2 * P α < Real.cos α ^ 2 * P α :=
        mul_lt_mul_of_pos_right hcos_sq_lt hP_alpha_pos
      linarith
    rw [extBoundaryIm_prod_formula (by omega) ht.1.le ht_pi2 hgt.ne']
    exact mul_pos (div_pos hsin_t_pos hΔ_pos) hfactor

private lemma extBoundaryIm_pos_on_Icc_pi_div_to_pi_div_two {N : ℕ} (hN : 2 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) :
    0 < extBoundaryIm N t := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let t1 : ℝ := Real.pi / ((N : ℝ) + 1)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have ht1_pos : 0 < t1 := div_pos Real.pi_pos (by positivity)
  have ht1_le : t1 ≤ Real.pi / 2 := pi_div_add_one_le_pi_div_two hN
  have hα_lt_t1 : α < t1 := by
    dsimp [α, t1]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
    linarith
  have ht_ne_α : t ≠ α := fun h ↦ by linarith [ht.1]
  have hcos_ne := cos_two_mul_ne_of_mem_Ico (ht1_pos.le.trans ht.1) ht.2 ht_ne_α
  rw [extBoundaryIm_eq_trig (by omega) hcos_ne]
  have hδ := pi_div_add_one_eq_two_mul N
  have hΔ : Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)) =
      2 * (Real.sin α ^ 2 - Real.sin t ^ 2) := by rw [hδ, cos_two_mul_sub_cos_eq]
  have h1cos : 1 - Real.cos (Real.pi / ((N : ℝ) + 1)) = 2 * Real.sin α ^ 2 := by
    rw [hδ, one_sub_cos_two_mul]
  have hsin_α_pos : 0 < Real.sin α := sin_alpha_pos N
  have hsin_α_lt : Real.sin α < Real.sin t1 :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) ht1_le hα_lt_t1
  have hsin_t1_le : Real.sin t1 ≤ Real.sin t :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht1_pos, Real.pi_pos]) ht.2 ht.1
  have hsin_t1_pos : 0 < Real.sin t1 := hsin_α_pos.trans hsin_α_lt
  have hsin_t_pos : 0 < Real.sin t := hsin_t1_pos.trans_le hsin_t1_le
  have hsin_α_nn : 0 ≤ Real.sin α := hsin_α_pos.le
  have hdiff_t1 : 0 < Real.sin t1 ^ 2 - Real.sin α ^ 2 := by nlinarith
  have hdiff_mono : Real.sin t1 * (Real.sin t1 ^ 2 - Real.sin α ^ 2) ≤
      Real.sin t * (Real.sin t ^ 2 - Real.sin α ^ 2) :=
    mul_le_mul hsin_t1_le (by nlinarith) hdiff_t1.le hsin_t_pos.le
  have h1_lt_factor : 1 < ((N : ℝ) + 1) * Real.sin t1 * (1 + 2 * Real.cos t1) := by
    have h1_lt := one_lt_add_one_mul_sin_pi_div hN
    have hcos_t1_nn : 0 ≤ Real.cos t1 :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht1_pos, Real.pi_pos], ht1_le⟩
    nlinarith
  have hsin_dbl_t1 : Real.sin t1 = 2 * Real.sin α * Real.cos α := by
    have h := Real.sin_two_mul α; rwa [← hδ] at h
  have hcos_dbl_t1 : Real.cos t1 = 1 - 2 * Real.sin α ^ 2 := by
    have h := Real.cos_two_mul α; rw [← hδ] at h; linarith [Real.sin_sq_add_cos_sq α]
  have hcos_sq_α : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  have htrig_id :
      Real.sin t1 * (Real.sin t1 ^ 2 - Real.sin α ^ 2) =
        Real.sin α ^ 2 * (Real.sin t1 * (1 + 2 * Real.cos t1)) := by
    rw [hsin_dbl_t1, hcos_dbl_t1]
    calc 2 * Real.sin α * Real.cos α * ((2 * Real.sin α * Real.cos α) ^ 2 - Real.sin α ^ 2)
        = 2 * Real.sin α ^ 3 * Real.cos α * (4 * Real.cos α ^ 2 - 1) := by ring
      _ = 2 * Real.sin α ^ 3 * Real.cos α * (4 * (1 - Real.sin α ^ 2) - 1) := by rw [hcos_sq_α]
      _ = Real.sin α ^ 2 * (2 * Real.sin α * Real.cos α * (1 + 2 * (1 - 2 * Real.sin α ^ 2))) := by
          ring
  have hbound0 :
      0 < -2 * Real.sin α ^ 2 +
          2 * ((N : ℝ) + 1) * Real.sin t1 * (Real.sin t1 ^ 2 - Real.sin α ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left h1_lt_factor (mul_pos two_pos (sq_pos_of_pos hsin_α_pos))
    have hrew : 2 * Real.sin α ^ 2 * (((N : ℝ) + 1) * Real.sin t1 * (1 + 2 * Real.cos t1)) =
        2 * ((N : ℝ) + 1) * (Real.sin α ^ 2 * (Real.sin t1 * (1 + 2 * Real.cos t1))) := by ring
    rw [hrew, ← htrig_id] at hmul
    linarith
  have hsin_ge_neg1 : -1 ≤ Real.sin ((2 * (N : ℝ) + 2) * t) * Real.cos t := by
    nlinarith [abs_le.mp (Real.abs_sin_le_one ((2 * (N : ℝ) + 2) * t)),
      abs_le.mp (Real.abs_cos_le_one t)]
  have hnum_pos :
      0 < Real.sin ((2 * (N : ℝ) + 2) * t) * Real.cos t *
            (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) -
          ((N : ℝ) + 1) * Real.sin t *
            (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) := by
    rw [h1cos, hΔ]
    have hterm1 : -2 * Real.sin α ^ 2 ≤
        Real.sin ((2 * (N : ℝ) + 2) * t) * Real.cos t * (2 * Real.sin α ^ 2) := by
      nlinarith [sq_nonneg (Real.sin α)]
    have hterm2 : 2 * ((N : ℝ) + 1) * Real.sin t1 * (Real.sin t1 ^ 2 - Real.sin α ^ 2) ≤
        -(((N : ℝ) + 1) * Real.sin t * (2 * (Real.sin α ^ 2 - Real.sin t ^ 2))) := by
      rw [show -(((N : ℝ) + 1) * Real.sin t * (2 * (Real.sin α ^ 2 - Real.sin t ^ 2))) =
          2 * ((N : ℝ) + 1) * (Real.sin t * (Real.sin t ^ 2 - Real.sin α ^ 2)) by ring]
      linarith [mul_le_mul_of_nonneg_left hdiff_mono (by positivity : (0 : ℝ) ≤ 2 * ((N : ℝ) + 1))]
    linarith
  exact div_pos hnum_pos
    (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hcos_ne)))

/-- Strict positivity on `(0, π / 2]`: `0 < extBoundaryIm N t` for all `1 ≤ N` and
`t ∈ (0, π / 2]`. -/
theorem extBoundaryIm_pos_of_mem_Ioc {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 (Real.pi / 2)) : 0 < extBoundaryIm N t := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hexp : extBoundaryIm 1 t = Real.sin t := by
      rw [extBoundaryIm_def, extPolynomial_one]; simp [Complex.exp_ofReal_mul_I_im]
    rw [hexp]; exact Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  · rcases lt_or_ge t (Real.pi / ((N : ℝ) + 1)) with hlt | hge
    · exact extBoundaryIm_pos_on_Ioo_pi_div hN2 ⟨ht.1, hlt⟩
    · exact extBoundaryIm_pos_on_Icc_pi_div_to_pi_div_two hN2 ⟨hge, ht.2⟩

/-- Nonnegativity on `[0, π / 2]`: `0 ≤ extBoundaryIm N t` for all `1 ≤ N` and
`t ∈ [0, π / 2]`. -/
theorem extBoundaryIm_nonneg_of_mem_Icc {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : 0 ≤ extBoundaryIm N t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [extBoundaryIm_zero hN]
  · exact (extBoundaryIm_pos_of_mem_Ioc hN ⟨ht_pos, ht.2⟩).le

/-! ### 3. Statement B: positivity and strict antitonicity of `u(t)` -/

private lemma extBoundaryRe_prod_formula {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) (htne : t ≠ Real.pi / (2 * (N : ℝ) + 2)) :
    extBoundaryRe N t =
      (1 / (((N : ℝ) + 1) * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) *
        Real.cos t *
          (if Even N then
            Real.cos t ^ 2 *
              ∏ k ∈ Finset.Icc 2 (N / 2),
                (1 - Real.sin t ^ 2 /
                  Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2
          else
            ∏ k ∈ Finset.Icc 2 ((N + 1) / 2),
              (1 - Real.sin t ^ 2 /
                Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hcos_ne := cos_two_mul_ne_of_mem_Ico ht0 ht1 htne
  rw [extBoundaryRe_eq_trig (by omega) hcos_ne]
  have hδ := pi_div_add_one_eq_two_mul N
  have hΔ : Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1)) =
      2 * (Real.sin α ^ 2 - Real.sin t ^ 2) := by rw [hδ, cos_two_mul_sub_cos_eq]
  have hsin_α_pos : 0 < Real.sin α := sin_alpha_pos N
  have hΔ_ne : Real.sin α ^ 2 - Real.sin t ^ 2 ≠ 0 := fun h0 ↦ hcos_ne <| by
    rw [← sub_eq_zero, hδ, cos_two_mul_sub_cos_eq]; linarith
  have hN_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [hΔ]
  let f : ℕ → ℝ := fun k ↦
    1 - Real.sin t ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2
  dsimp only [α] at hsin_α_pos hΔ_ne
  have hf1 : f 1 = -(Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2) /
      Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    dsimp [f]
    rw [Nat.cast_one, show (2 * (1 : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2) =
        Real.pi / (2 * (N : ℝ) + 2) by ring,
      one_sub_div (sq_pos_of_pos hsin_α_pos).ne']
    ring
  have hsq_eq : (-(Real.sin t ^ 2 - Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) ^ 2 =
      (Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2 - Real.sin t ^ 2) ^ 2 := by ring
  by_cases hNeven : Even N
  · simp only [hNeven, ↓reduceIte]
    obtain ⟨r, hr⟩ := hNeven
    have hdiv2 : N / 2 = r := by omega
    have hcos_prod := Real.cos_two_mul_add_one_eq_prod r t
    have hN1 : (N : ℝ) + 1 = 2 * (r : ℝ) + 1 := by exact_mod_cast show N + 1 = 2 * r + 1 by omega
    have hden4 : 4 * (r : ℝ) + 2 = 2 * (N : ℝ) + 2 := by linarith
    rw [← hN1, hden4] at hcos_prod
    change _ = (1 / (((N : ℝ) + 1) * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) * Real.cos t *
      (Real.cos t ^ 2 * ∏ k ∈ Finset.Icc 2 (N / 2), f k ^ 2)
    rw [hcos_prod, prod_insert_one_Icc r (by omega) f, hf1, mul_pow, mul_pow, div_pow,
      Finset.prod_pow, hdiv2, hsq_eq]
    set S : ℝ := Real.sin (Real.pi / (2 * (N : ℝ) + 2))
    set T : ℝ := Real.sin t
    set P : ℝ := ∏ k ∈ Finset.Icc 2 r, f k
    have hS_ne : S ≠ 0 := hsin_α_pos.ne'
    have hΔ_ne' : S ^ 2 - T ^ 2 ≠ 0 := hΔ_ne
    change 4 * S ^ 2 / ((N : ℝ) + 1) *
        (Real.cos t * (Real.cos t ^ 2 * ((S ^ 2 - T ^ 2) ^ 2 / (S ^ 2) ^ 2 * P ^ 2))) /
        (2 * (S ^ 2 - T ^ 2)) ^ 2 =
      1 / (((N : ℝ) + 1) * S ^ 2) * Real.cos t * (Real.cos t ^ 2 * P ^ 2)
    field_simp [hN_ne, hS_ne, hΔ_ne']
    ring
  · simp only [hNeven, ↓reduceIte]
    obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hNeven
    have hdiv2 : (N + 1) / 2 = r + 1 := by omega
    have hcos_prod := Real.cos_two_mul_eq_prod (r + 1) t
    have hN1 : (N : ℝ) + 1 = 2 * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast show N + 1 = 2 * (r + 1) by omega
    have hden4 : 4 * ((r + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 2 := by linarith
    rw [← hN1, hden4] at hcos_prod
    change _ = (1 / (((N : ℝ) + 1) * Real.sin (Real.pi / (2 * (N : ℝ) + 2)) ^ 2)) * Real.cos t *
      ∏ k ∈ Finset.Icc 2 ((N + 1) / 2), f k ^ 2
    rw [hcos_prod, prod_insert_one_Icc (r + 1) (by omega) f, hf1, mul_pow, div_pow,
      Finset.prod_pow, hdiv2, hsq_eq]
    set S : ℝ := Real.sin (Real.pi / (2 * (N : ℝ) + 2))
    set T : ℝ := Real.sin t
    set P : ℝ := ∏ k ∈ Finset.Icc 2 (r + 1), f k
    have hS_ne : S ≠ 0 := hsin_α_pos.ne'
    have hΔ_ne' : S ^ 2 - T ^ 2 ≠ 0 := hΔ_ne
    change 4 * S ^ 2 / ((N : ℝ) + 1) *
        (Real.cos t * ((S ^ 2 - T ^ 2) ^ 2 / (S ^ 2) ^ 2 * P ^ 2)) /
        (2 * (S ^ 2 - T ^ 2)) ^ 2 =
      1 / (((N : ℝ) + 1) * S ^ 2) * Real.cos t * P ^ 2
    field_simp [hN_ne, hS_ne, hΔ_ne']
    ring

private lemma prod_odd_factor_pos_and_anti {N m : ℕ} {t₁ t₂ : ℝ}
    (hb_le_pi2 : 3 * Real.pi / (2 * (N : ℝ) + 2) ≤ Real.pi / 2)
    (ht₁ : t₁ ∈ Set.Ico 0 (3 * Real.pi / (2 * (N : ℝ) + 2)))
    (ht₂ : t₂ ∈ Set.Ico 0 (3 * Real.pi / (2 * (N : ℝ) + 2)))
    (hlt : t₁ < t₂)
    (hm_bnd : ∀ k ∈ Finset.Icc 2 m, 3 ≤ 2 * k - 1 ∧ 2 * k - 1 ≤ N + 1) :
    0 < ∏ k ∈ Finset.Icc 2 m,
        (1 - Real.sin t₂ ^ 2 /
          Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2 ∧
      ∏ k ∈ Finset.Icc 2 m,
        (1 - Real.sin t₂ ^ 2 /
          Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2 ≤
      ∏ k ∈ Finset.Icc 2 m,
        (1 - Real.sin t₁ ^ 2 /
          Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2 := by
  let b : ℝ := 3 * Real.pi / (2 * (N : ℝ) + 2)
  have hsin_lt : Real.sin t₁ < Real.sin t₂ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht₁.1, Real.pi_pos])
      (ht₂.2.le.trans hb_le_pi2) hlt
  have hsin1_nn : 0 ≤ Real.sin t₁ :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht₁.1 (by linarith [ht₁.2, hb_le_pi2, Real.pi_pos])
  have hsin_sq_lt : Real.sin t₁ ^ 2 < Real.sin t₂ ^ 2 := by nlinarith
  have hkb_real : ∀ k ∈ Finset.Icc 2 m,
      (3 : ℝ) ≤ 2 * (k : ℝ) - 1 ∧ 2 * (k : ℝ) - 1 ≤ (N : ℝ) + 1 := fun k hk ↦ by
    have hkb := hm_bnd k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hle : ((2 * k - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hkb.2
    exact ⟨by linarith, by linarith⟩
  have hfactor_pos : ∀ t ∈ Set.Ico 0 b, ∀ k ∈ Finset.Icc 2 m,
      0 < 1 - Real.sin t ^ 2 /
        Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    intro t ht k hk
    have hkb := hkb_real k hk
    let θ : ℝ := (2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)
    have hθ_pos : 0 < θ := div_pos (mul_pos (by linarith [hkb.1]) Real.pi_pos) (by positivity)
    have hθ_pi2 : θ ≤ Real.pi / 2 := by
      dsimp [θ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [hkb.2, Real.pi_pos]
    have hmul : 3 * (2 * (N : ℝ) + 2) ≤ (2 * (k : ℝ) - 1) * (2 * (N : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hkb.1 (by positivity)
    have ht_lt : t < θ := ht.2.trans_le (by
      dsimp [b, θ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hmul Real.pi_pos.le])
    exact sub_pos.mpr (sin_sq_div_sin_sq_lt_one ht.1 ht_lt hθ_pos hθ_pi2)
  refine ⟨Finset.prod_pos fun k hk ↦ sq_pos_of_pos (hfactor_pos t₂ ht₂ k hk), ?_⟩
  refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun k hk ↦ ?_)
  have hp1 := hfactor_pos t₁ ht₁ k hk
  have hp2 := hfactor_pos t₂ ht₂ k hk
  have hkb := hkb_real k hk
  have hden_pos : 0 < Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 := by
    refine sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi
      (div_pos (mul_pos (by linarith [hkb.1]) Real.pi_pos) (by positivity)) ?_)
    rw [div_lt_iff₀ (by positivity)]; nlinarith [hkb.2, Real.pi_pos]
  have hf_le :
      1 - Real.sin t₂ ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 ≤
      1 - Real.sin t₁ ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2 :=
    sub_le_sub_left (div_le_div_of_nonneg_right hsin_sq_lt.le hden_pos.le) 1
  nlinarith

/-- For `2 ≤ N`, `extBoundaryRe N` is strictly decreasing on `[0, 3π / (2N + 2))`. -/
theorem extBoundaryRe_strictAntiOn_Ico {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (extBoundaryRe N) (Set.Ico 0 (3 * Real.pi / (2 * (N : ℝ) + 2))) := by
  let b : ℝ := 3 * Real.pi / (2 * (N : ℝ) + 2)
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  have hb_le_pi2 : b ≤ Real.pi / 2 := by
    dsimp [b]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  let G : ℝ → ℝ := fun t ↦
    (1 / (((N : ℝ) + 1) * Real.sin α ^ 2)) * Real.cos t *
      (if Even N then
        Real.cos t ^ 2 *
          ∏ k ∈ Finset.Icc 2 (N / 2),
            (1 - Real.sin t ^ 2 /
              Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2
      else
        ∏ k ∈ Finset.Icc 2 ((N + 1) / 2),
          (1 - Real.sin t ^ 2 /
            Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2)
  have hG_cont : Continuous G := by
    dsimp [G]; split_ifs <;> fun_prop
  have hsin_α_pos : 0 < Real.sin α := sin_alpha_pos N
  have hG_strictAnti : StrictAntiOn G (Set.Ico 0 b) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hcos_pos1 : 0 < Real.cos t₁ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2.trans_le hb_le_pi2⟩
    have hcos_pos2 : 0 < Real.cos t₂ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2.trans_le hb_le_pi2⟩
    have hcos_lt : Real.cos t₂ < Real.cos t₁ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi ht₁.1
        (ht₂.2.le.trans (by linarith [hb_le_pi2, Real.pi_pos])) hlt
    have hcoeff_pos : 0 < 1 / (((N : ℝ) + 1) * Real.sin α ^ 2) := by positivity
    dsimp [G]
    by_cases hNeven : Even N
    · simp only [hNeven, ↓reduceIte]
      have ⟨hp2, hprod_le⟩ := prod_odd_factor_pos_and_anti (m := N / 2) hb_le_pi2 ht₁ ht₂ hlt
        fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
      have hcos_cube_lt : Real.cos t₂ ^ 3 < Real.cos t₁ ^ 3 :=
        pow_lt_pow_left₀ hcos_lt hcos_pos2.le (by norm_num)
      set P1 := ∏ k ∈ Finset.Icc 2 (N / 2),
        (1 - Real.sin t₁ ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2
      set P2 := ∏ k ∈ Finset.Icc 2 (N / 2),
        (1 - Real.sin t₂ ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2
      have h1 : Real.cos t₂ * (Real.cos t₂ ^ 2 * P2) < Real.cos t₁ * (Real.cos t₁ ^ 2 * P1) := by
        calc Real.cos t₂ * (Real.cos t₂ ^ 2 * P2)
            = Real.cos t₂ ^ 3 * P2 := by ring
          _ < Real.cos t₁ ^ 3 * P2 := mul_lt_mul_of_pos_right hcos_cube_lt hp2
          _ ≤ Real.cos t₁ ^ 3 * P1 := mul_le_mul_of_nonneg_left hprod_le (pow_nonneg hcos_pos1.le 3)
          _ = Real.cos t₁ * (Real.cos t₁ ^ 2 * P1) := by ring
      nlinarith
    · simp only [hNeven, ↓reduceIte]
      have ⟨hp2, hprod_le⟩ := prod_odd_factor_pos_and_anti (m := (N + 1) / 2) hb_le_pi2 ht₁ ht₂ hlt
        fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega
      set P1 := ∏ k ∈ Finset.Icc 2 ((N + 1) / 2),
        (1 - Real.sin t₁ ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2
      set P2 := ∏ k ∈ Finset.Icc 2 ((N + 1) / 2),
        (1 - Real.sin t₂ ^ 2 / Real.sin ((2 * (k : ℝ) - 1) * Real.pi / (2 * (N : ℝ) + 2)) ^ 2) ^ 2
      have h1 : Real.cos t₂ * P2 < Real.cos t₁ * P1 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hcos_lt hp2)
          (mul_le_mul_of_nonneg_left hprod_le hcos_pos1.le)
      nlinarith
  have hEq : ∀ t ∈ Set.Ico 0 b, extBoundaryRe N t = G t := by
    intro t ht
    by_cases hne : t = α
    · subst hne
      have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
      have hlim1 : Filter.Tendsto (extBoundaryRe N) (𝓝[<] α) (𝓝 (extBoundaryRe N α)) :=
        (continuous_extBoundaryRe N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Filter.Tendsto G (𝓝[<] α) (𝓝 (G α)) :=
        hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hα_le_b : α ≤ b := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (by positivity)
      have hev : extBoundaryRe N =ᶠ[𝓝[<] α] G := by
        filter_upwards [Ioo_mem_nhdsLT hα_pos] with s hs
        exact extBoundaryRe_prod_formula hN hs.1.le (hs.2.le.trans (hα_le_b.trans hb_le_pi2))
          hs.2.ne
      exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)
    · exact extBoundaryRe_prod_formula hN ht.1 (ht.2.le.trans hb_le_pi2) hne
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [hEq t₁ ht₁, hEq t₂ ht₂]
  exact hG_strictAnti ht₁ ht₂ hlt

/-- For every `1 ≤ N`, `extBoundaryRe N` is strictly decreasing on `[0, π / (N + 1)]`. -/
theorem extBoundaryRe_strictAntiOn {N : ℕ} (hN : 1 ≤ N) :
    StrictAntiOn (extBoundaryRe N) (Set.Icc 0 (Real.pi / ((N : ℝ) + 1))) := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hcos : ∀ t : ℝ, extBoundaryRe 1 t = Real.cos t := fun t ↦ by
      rw [extBoundaryRe_def, extPolynomial_one]; simp [Complex.exp_ofReal_mul_I_re]
    intro t₁ ht₁ t₂ ht₂ hlt
    rw [hcos t₁, hcos t₂, show Real.pi / (((1 : ℕ) : ℝ) + 1) = Real.pi / 2 by norm_num] at *
    exact Real.cos_lt_cos_of_nonneg_of_le_pi ht₁.1 (ht₂.2.trans (by linarith [Real.pi_pos])) hlt
  · have hsub : Set.Icc 0 (Real.pi / ((N : ℝ) + 1)) ⊆
        Set.Ico 0 (3 * Real.pi / (2 * (N : ℝ) + 2)) := fun t ht ↦ by
      refine ⟨ht.1, ht.2.trans_lt ?_⟩
      have h1 : Real.pi / ((N : ℝ) + 1) = 2 * Real.pi / (2 * (N : ℝ) + 2) := by
        have hden : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]
      rw [h1, div_lt_div_iff_of_pos_right (by positivity)]; linarith [Real.pi_pos]
    exact (extBoundaryRe_strictAntiOn_Ico hN2).mono hsub

/-- For `2 ≤ N` and `t ∈ [0, 3π / (2N + 2))`, `0 < extBoundaryRe N t`. -/
theorem extBoundaryRe_pos_of_mem_Ico {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (3 * Real.pi / (2 * (N : ℝ) + 2))) : 0 < extBoundaryRe N t := by
  let b : ℝ := 3 * Real.pi / (2 * (N : ℝ) + 2)
  have hb_le_pi2 : b ≤ Real.pi / 2 := by
    dsimp [b]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  have hmid : t < (t + b) / 2 := by linarith [ht.2]
  have hmem_mid : (t + b) / 2 ∈ Set.Ico 0 b := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  have hgt := extBoundaryRe_strictAntiOn_Ico hN ht hmem_mid hmid
  have hnonneg : 0 ≤ extBoundaryRe N ((t + b) / 2) := by
    have h := (isOddSemidiscRHPPoly_extPolynomial (N := N) (by omega)).re_exp_mul_I_nonneg
      ((t + b) / 2) ⟨hmem_mid.1, hmem_mid.2.le.trans hb_le_pi2⟩
    simpa only [extBoundaryRe_def] using h
  exact lt_of_le_of_lt hnonneg hgt

/-- For `2 ≤ N`, `0 < extBoundaryRe N (π / (N + 1))`. -/
theorem extBoundaryRe_pi_div_add_one_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < extBoundaryRe N (Real.pi / ((N : ℝ) + 1)) := by
  refine extBoundaryRe_pos_of_mem_Ico hN ⟨div_nonneg Real.pi_pos.le (by positivity), ?_⟩
  have h1 : Real.pi / ((N : ℝ) + 1) = 2 * Real.pi / (2 * (N : ℝ) + 2) := by
    have hden : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  rw [h1, div_lt_div_iff_of_pos_right (by positivity)]; linarith [Real.pi_pos]

/-! ### 4. Statement C: `u(t) < u(π / (N + 1))` on `(π / (N + 1), π / 2]` -/

private lemma rational_div_sq_sq_lt {x y a : ℝ}
    (hx0 : 0 ≤ x) (hxy : x < y) (hy_lt : y < a) :
    x / (x ^ 2 - a ^ 2) ^ 2 < y / (y ^ 2 - a ^ 2) ^ 2 := by
  have ha2_x2 : 0 < a ^ 2 - x ^ 2 := by nlinarith
  have ha2_y2 : 0 < a ^ 2 - y ^ 2 := by nlinarith
  rw [show (x ^ 2 - a ^ 2) ^ 2 = (a ^ 2 - x ^ 2) ^ 2 by ring,
    show (y ^ 2 - a ^ 2) ^ 2 = (a ^ 2 - y ^ 2) ^ 2 by ring]
  have hstep1 : x / (a ^ 2 - x ^ 2) ^ 2 < y / (a ^ 2 - x ^ 2) ^ 2 :=
    div_lt_div_of_pos_right hxy (sq_pos_of_pos ha2_x2)
  have hden_lt : (a ^ 2 - y ^ 2) ^ 2 < (a ^ 2 - x ^ 2) ^ 2 := by
    have hlt : a ^ 2 - y ^ 2 < a ^ 2 - x ^ 2 := by nlinarith
    nlinarith
  have hstep2 : y / (a ^ 2 - x ^ 2) ^ 2 ≤ y / (a ^ 2 - y ^ 2) ^ 2 :=
    div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos ha2_y2) hden_lt.le
  exact lt_of_lt_of_le hstep1 hstep2

/-- For `2 ≤ N` and `t ∈ (π / (N + 1), π / 2]`,
`extBoundaryRe N t < extBoundaryRe N (π / (N + 1))`. -/
theorem extBoundaryRe_lt_of_mem_Ioc {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Ioc (Real.pi / ((N : ℝ) + 1)) (Real.pi / 2)) :
    extBoundaryRe N t < extBoundaryRe N (Real.pi / ((N : ℝ) + 1)) := by
  let α : ℝ := Real.pi / (2 * (N : ℝ) + 2)
  let t1 : ℝ := Real.pi / ((N : ℝ) + 1)
  have hα_pos : 0 < α := div_pos Real.pi_pos (by positivity)
  have hα_lt_t1 : α < t1 := by
    dsimp [α, t1]; rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by positivity)]
    linarith
  have ht1_le : t1 ≤ Real.pi / 2 := pi_div_add_one_le_pi_div_two hN
  have ht_pos : 0 < t := (div_pos Real.pi_pos (by positivity)).trans ht.1
  have hcos_ne_t := cos_two_mul_ne_of_mem_Ico ht_pos.le ht.2 (by linarith [ht.1])
  have hcos_ne_t1 := cos_two_mul_ne_of_mem_Ico (div_nonneg Real.pi_pos.le (by positivity))
    ht1_le hα_lt_t1.ne'
  rw [extBoundaryRe_eq_trig (by omega) hcos_ne_t, extBoundaryRe_eq_trig (by omega) hcos_ne_t1]
  have hc_pos : 0 < 4 * Real.sin α ^ 2 / ((N : ℝ) + 1) :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos (sin_alpha_pos N))) (by positivity)
  have hcos_t_nn : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht_pos, Real.pi_pos], ht.2⟩
  have hcos_t_lt : Real.cos t < Real.cos t1 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (by positivity))
      (ht.2.trans (by linarith [Real.pi_pos])) ht.1
  have hcos_t1_lt_a : Real.cos t1 < Real.cos α :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hα_pos.le (ht1_le.trans (by linarith [Real.pi_pos])) hα_lt_t1
  have hrat := rational_div_sq_sq_lt hcos_t_nn hcos_t_lt hcos_t1_lt_a
  have hdouble : ∀ s : ℝ, Real.cos (2 * s) - Real.cos (Real.pi / ((N : ℝ) + 1)) =
      2 * (Real.cos s ^ 2 - Real.cos α ^ 2) := fun s ↦ by
    rw [pi_div_add_one_eq_two_mul N, Real.cos_two_mul, Real.cos_two_mul]; ring
  have hcos_Nt_le : Real.cos (((N : ℝ) + 1) * t) ^ 2 ≤ 1 := by
    have h := Real.abs_cos_le_one (((N : ℝ) + 1) * t)
    nlinarith [abs_le.mp h]
  have hcos_Nt1_sq : Real.cos (((N : ℝ) + 1) * t1) ^ 2 = 1 := by
    have harg : ((N : ℝ) + 1) * t1 = Real.pi := by
      have hden : (N : ℝ) + 1 ≠ 0 := by positivity
      dsimp [t1]; field_simp [hden]
    rw [harg, Real.cos_pi]; norm_num
  have h1 :
      Real.cos t * Real.cos (((N : ℝ) + 1) * t) ^ 2 /
          (Real.cos (2 * t) - Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2 ≤
        Real.cos t / (4 * (Real.cos t ^ 2 - Real.cos α ^ 2) ^ 2) := by
    rw [hdouble t, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hcos_t_nn hcos_Nt_le) (by positivity)
  have h2 :
      Real.cos t1 * Real.cos (((N : ℝ) + 1) * t1) ^ 2 /
          (Real.cos (2 * t1) - Real.cos (Real.pi / ((N : ℝ) + 1))) ^ 2 =
        Real.cos t1 / (4 * (Real.cos t1 ^ 2 - Real.cos α ^ 2) ^ 2) := by
    rw [hcos_Nt1_sq, mul_one, hdouble t1, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  have h3 :
      Real.cos t / (4 * (Real.cos t ^ 2 - Real.cos α ^ 2) ^ 2) <
        Real.cos t1 / (4 * (Real.cos t1 ^ 2 - Real.cos α ^ 2) ^ 2) := by
    have h4 := div_lt_div_of_pos_right hrat (by norm_num : (0 : ℝ) < 4)
    simpa only [div_div, mul_comm _ (4 : ℝ)] using h4
  have hfull := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 (lt_of_lt_of_eq h3 h2.symm)) hc_pos
  dsimp only [α, t1] at hfull
  simpa only [mul_div_assoc] using hfull

end Papers.arxiv_2208_02054
