module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15485.SpecialFunctions

/-!
# Section 5 Special-Value Evaluations for the Double Chebyshev Series

Formalization of Examples 5.4 and 5.5 from Section 5 of `arXiv:2210.15485v1` (*A Double Chebyshev
Series: Derivation And Evaluation*, by Robert Reynolds and Allan Stauffer).

## Main results

* `Papers.«arxiv-2210.15485».example_5_4_rhs_eq` — Example 5.4 (`main.tex:416-430`), specializing
  `prodCosClosedForm` at `a = e^4 / π`, `k = -1/2`, `α = π/2`, `β = π/4` in terms of `Complex.erf`
  and `Complex.erfc`.
* `Papers.«arxiv-2210.15485».example_5_5_golden_ratio_rhs_eq` — Example 5.5 (`main.tex:435-448`),
  evaluating `chebyClosedFormReduced` at the golden-ratio arguments `α = √5`, `β = √5 / 2` for all
  `a ≠ 0` (`a : ℂ`) and `k : ℂ` in terms of `Complex.expIntegralE (1 - k)`.
-/

public section

noncomputable section

open Complex Finset
open scoped BigOperators Nat

namespace Papers.arxiv_2210_15485

/-! ### Helper lemmas for principal-branch powers and eighth roots of unity -/

private lemma exp_ofReal_mul_I_cpow {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) (s : ℂ) :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ s = Complex.exp ((θ : ℂ) * Complex.I * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using hlo) (by simpa using hhi)]

private lemma neg_one_cpow_eq_exp (s : ℂ) :
    (-1 : ℂ) ^ s = Complex.exp ((Real.pi : ℂ) * Complex.I * s) := by
  have h1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := Complex.exp_pi_mul_I.symm
  rw [h1, exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) le_rfl s]

private lemma exp_I_pi_div_four :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

private lemma exp_neg_I_pi_div_four :
    Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

private lemma exp_I_pi_div_two :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma exp_neg_I_pi_div_two :
    Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma exp_four_mul_exp_ofReal_mul_I_cpow_half {θ : ℝ}
    (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) :
    (Complex.exp 4 * Complex.exp ((θ : ℂ) * Complex.I)) ^ ((1 : ℂ) / 2) =
      Complex.exp 2 * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
  have h4 : Complex.exp 4 = ((Real.exp 4 : ℝ) : ℂ) := by push_cast; rfl
  have hy : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have h2 : Complex.exp 2 = ((Real.exp 2 : ℝ) : ℂ) := by push_cast; rfl
  have hr_half : ((Real.exp 4 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((Real.exp 2 : ℝ) : ℂ) := by
    rw [hy, ← Complex.ofReal_cpow (Real.exp_nonneg 4), ← Real.exp_mul]; congr 1; norm_num
  rw [h4, ofReal_pos_mul_cpow (Real.exp_pos 4), exp_ofReal_mul_I_cpow hlo hhi, hr_half, ← h2]
  congr 2; push_cast; ring

private lemma neg_ofReal_pos_cpow_half {r : ℝ} (hr : 0 < r) :
    (-(r : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) * Complex.I := by
  have hneg : (-(r : ℂ)) = (r : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I]; ring
  have hy : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have hr_half : (r : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) := by
    rw [hy, ← Complex.ofReal_cpow hr.le, ← Real.sqrt_eq_rpow]
  have hexp_half : Complex.exp ((Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2)) = Complex.I := by
    convert exp_I_pi_div_two using 2; push_cast; ring
  rw [hneg, ofReal_pos_mul_cpow hr,
    exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) le_rfl, hr_half, hexp_half]

/-! ### Cyclotomic coefficient identities for Example 5.4 -/

private lemma ex54_sqrt2_eq_zeta :
    let ζ : ℂ := Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)
    (Real.sqrt 2 : ℂ) = ζ ^ 2 + ζ⁻¹ ^ 2 := by
  intro ζ
  have h1 := exp_I_pi_div_four
  have h2 := exp_neg_I_pi_div_four
  have hζ2 : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = ζ ^ 2 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζn2 : Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = ζ⁻¹ ^ 2 := by
    dsimp [ζ]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hζ2] at h1; rw [hζn2] at h2
  linear_combination -h1 - h2

private lemma ex54_exp_neg2_mul_exp2 : Complex.exp (-2) * Complex.exp 2 = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma ex54_const_cancel {ζ : ℂ} (hζ : ζ ≠ 0) (hζ4 : ζ ^ 4 = Complex.I)
    (hsqrt2 : (Real.sqrt 2 : ℂ) = ζ ^ 2 + ζ⁻¹ ^ 2)
    (hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0) :
    1 / (4 * -(1 / 2 : ℂ) * Complex.I * (1 / 2 : ℂ) * Complex.exp (-2) *
        (0 - (Real.sqrt 2 : ℂ) / 2)) *
      (ζ⁻¹ ^ 2 * (ζ ^ 6 * Complex.exp 2) + ζ ^ 2 * (ζ ^ 2 * Complex.exp 2) +
        Complex.I * ζ⁻¹ * (Real.sqrt 2 : ℂ) * (ζ ^ 7 * Complex.exp 2) +
        (1 / Complex.I) * ζ * (Real.sqrt 2 : ℂ) * (ζ * Complex.exp 2)) = 0 := by
  have hI_sq : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [Complex.I_ne_zero, hζ, hsqrt2_ne]
  rw [hsqrt2]
  field_simp [hζ]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI_sq]; ring
  rw [hζ4]; ring_nf; rw [hI_sq, hI3, hI4]; ring

private lemma ex54_coeff_E1 {ζ : ℂ} (hζ : ζ ≠ 0)
    (hζ4 : ζ ^ 4 = Complex.I) (hζ8 : ζ ^ 8 = -1)
    (hsqrt2 : (Real.sqrt 2 : ℂ) = ζ ^ 2 + ζ⁻¹ ^ 2)
    (hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0) :
    1 / (4 * -(1 / 2 : ℂ) * Complex.I * (1 / 2 : ℂ) * Complex.exp (-2) *
        (0 - (Real.sqrt 2 : ℂ) / 2)) *
      (-Complex.I * ζ⁻¹ ^ 2 * (1 / 2 : ℂ) * (0 + (Real.sqrt 2 : ℂ) / 2) * (1 / 1) -
        ζ⁻¹ ^ 2 / 2) =
    ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (2 + Complex.I * (Real.sqrt 2 : ℂ)) := by
  field_simp [Complex.I_ne_zero, hζ, hsqrt2_ne]
  simp only [mul_assoc, mul_left_comm (Complex.exp (-2)), ex54_exp_neg2_mul_exp2, one_mul]
  rw [hsqrt2]; field_simp [hζ]
  linear_combination
    (Complex.I * (1 + 2 * ζ ^ 4 + ζ ^ 8) +
      (1 + 2 * ζ ^ 2 + 2 * ζ ^ 4 + 2 * ζ ^ 6 + ζ ^ 8) + 2 * ζ ^ 2) * Complex.I_sq +
    (-(1 + Complex.I)) * hζ8 + (-2 - (2 - 2 * Complex.I) * ζ ^ 2) * hζ4

private lemma ex54_coeff_E2 {ζ : ℂ} (hζ : ζ ≠ 0)
    (hζ4 : ζ ^ 4 = Complex.I) (hζ8 : ζ ^ 8 = -1)
    (hsqrt2 : (Real.sqrt 2 : ℂ) = ζ ^ 2 + ζ⁻¹ ^ 2)
    (hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0) :
    1 / (4 * -(1 / 2 : ℂ) * Complex.I * (1 / 2 : ℂ) * Complex.exp (-2) *
        (0 - (Real.sqrt 2 : ℂ) / 2)) *
      (ζ ^ 2 * ζ⁻¹ * (1 / 2 : ℂ) * (0 + (Real.sqrt 2 : ℂ) / 2) * (Real.sqrt 2 : ℂ) -
        Complex.I * ζ⁻¹ * (Real.sqrt 2 : ℂ) / 2) =
    ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (2 * ζ ^ 7) := by
  field_simp [Complex.I_ne_zero, hζ, hsqrt2_ne]
  simp only [mul_assoc, mul_left_comm (Complex.exp (-2)), ex54_exp_neg2_mul_exp2, mul_one]
  rw [hsqrt2]; field_simp [hζ]
  linear_combination
    (-(Complex.exp 2 * ζ ^ 2) - Complex.exp 2 * Complex.I * ζ ^ 2 +
      2 * Complex.exp 2 * ζ ^ 6 + 2 * Complex.exp 2 * Complex.I * ζ ^ 6 +
      (-1 + Complex.I) + (-1 + 3 * Complex.I) * ζ ^ 2 * Complex.exp 2) * hζ4 +
    (2 * Complex.exp 2 * Complex.I * ζ ^ 2 - 2 * Complex.exp 2 * ζ ^ 2 +
      (-2 + Complex.I) + (-1 + Complex.I) * ζ ^ 4 - 4 * Complex.I * ζ ^ 2 * Complex.exp 2) * hζ8 +
    (2 * Complex.exp 2 * ζ ^ 10 + (-ζ ^ 2 + 2 * ζ ^ 6 + ζ ^ 8 - 2 * ζ ^ 10) * Complex.exp 2 +
      ζ ^ 8 + ζ ^ 12 + 1 + 3 * ζ ^ 2 * Complex.exp 2 - ζ ^ 8 * Complex.exp 2) * Complex.I_sq

private lemma ex54_coeff_E3 {ζ : ℂ} (hζ : ζ ≠ 0)
    (hζ4 : ζ ^ 4 = Complex.I) (hζ8 : ζ ^ 8 = -1)
    (hsqrt2 : (Real.sqrt 2 : ℂ) = ζ ^ 2 + ζ⁻¹ ^ 2)
    (hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0) :
    1 / (4 * -(1 / 2 : ℂ) * Complex.I * (1 / 2 : ℂ) * Complex.exp (-2) *
        (0 - (Real.sqrt 2 : ℂ) / 2)) *
      (-(1 / ζ ^ 2) * ζ * (1 / 2 : ℂ) * (0 + (Real.sqrt 2 : ℂ) / 2) * (Real.sqrt 2 : ℂ) +
        (1 / Complex.I) * ζ * (Real.sqrt 2 : ℂ) / 2) =
    ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (2 * ζ ^ 5) := by
  field_simp [Complex.I_ne_zero, hζ, hsqrt2_ne]
  simp only [mul_assoc, mul_left_comm (Complex.exp (-2)), ex54_exp_neg2_mul_exp2, mul_one]
  rw [hsqrt2]; field_simp [hζ]
  linear_combination
    (-(Complex.exp 2 * Complex.I * ζ ^ 2) + Complex.exp 2 * ζ ^ 2 +
      2 * Complex.exp 2 * ζ ^ 4 + 2 * Complex.exp 2 * Complex.I * ζ ^ 4 + (-1 + 3 * Complex.I) +
      (-2 + 2 * Complex.I + (-1 + Complex.I) * ζ ^ 2) * Complex.exp 2) * hζ4 +
    (2 * Complex.exp 2 * ζ ^ 8 + (-ζ ^ 2 + 2 * ζ ^ 4 - 2 * ζ ^ 8) * Complex.exp 2 +
      ζ ^ 8 + ζ ^ 8 * Complex.I + ζ ^ 12 + ζ ^ 12 * Complex.I +
      3 + (ζ ^ 2 + 2) * Complex.exp 2) * Complex.I_sq +
    (-3 + (-1 - Complex.I) * ζ ^ 4 + (-2 - 2 * Complex.I) * Complex.exp 2) * hζ8

private lemma ex54_coeff_E4 {ζ : ℂ} (hζ : ζ ≠ 0)
    (hζ4 : ζ ^ 4 = Complex.I) (hζ8 : ζ ^ 8 = -1)
    (hsqrt2 : (Real.sqrt 2 : ℂ) = ζ ^ 2 + ζ⁻¹ ^ 2)
    (hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0) :
    1 / (4 * -(1 / 2 : ℂ) * Complex.I * (1 / 2 : ℂ) * Complex.exp (-2) *
        (0 - (Real.sqrt 2 : ℂ) / 2)) *
      ((1 / Complex.I) * ζ ^ 2 * (1 / 2 : ℂ) * (0 + (Real.sqrt 2 : ℂ) / 2) * (1 / 1) +
        ζ ^ 2 / 2) =
    -(((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 *
        ((Real.sqrt 2 : ℂ) + 2 * Complex.I)) := by
  field_simp [Complex.I_ne_zero, hζ, hsqrt2_ne]
  simp only [mul_assoc, mul_left_comm (Complex.exp (-2)), ex54_exp_neg2_mul_exp2, mul_one]
  rw [hsqrt2]; field_simp [hζ]
  linear_combination
    (-2 * ζ ^ 2 * Complex.I - 2 * ζ ^ 2 - 2 * ζ ^ 4 - 2 * ζ ^ 4 * Complex.I -
      2 * ζ ^ 6 * Complex.I - 2 * ζ ^ 6 - ζ ^ 8 - ζ ^ 8 * Complex.I - 1 - Complex.I +
      (ζ ^ 2 - ζ ^ 4 * Complex.I + 2) * Complex.exp 2 +
      (-2 * ζ ^ 2 * Complex.I ^ 2 - 2 * ζ ^ 2 + 2 * ζ ^ 6 - 2 * ζ ^ 6 * Complex.I ^ 2 + 2 +
        (-2 * ζ ^ 2 + ζ ^ 4 * Complex.I - 4) * Complex.exp 2) +
      4 * ζ ^ 2 + 2 * ζ ^ 6 + (ζ ^ 2 + 2) * Complex.exp 2) * Complex.I_sq +
    (-1 + Complex.I - Complex.I * Complex.exp 2 + Complex.I * Complex.exp 2) * hζ8 +
    (2 * Complex.I - (2 + 2 * Complex.I) * ζ ^ 2 +
      (-2 * Complex.I - 1 - (Complex.I + 1) * ζ ^ 2) * Complex.exp 2 +
      (1 + 2 * Complex.I + (1 + Complex.I) * ζ ^ 2) * Complex.exp 2) * hζ4

/-! ### Example 5.4: Evaluation in Terms of `erf` and `erfc` -/

/-- Example 5.4 (`main.tex:416-430`): specialization of `prodCosClosedForm` at `a = e^4 / π`,
`k = -1/2`, `α = π/2`, `β = π/4` in terms of `Complex.erf` and `Complex.erfc`, using DLMF 8.4.1
(`incompleteGamma_one_half`) and DLMF 8.4.6 (`incompleteGamma_three_halves`) on the principal
branch of `(w_j^2)^(1/2)`. -/
theorem example_5_4_rhs_eq :
    prodCosClosedForm (Complex.exp 4 / (Real.pi : ℂ)) (-(1 / 2 : ℂ))
        ((Real.pi : ℂ) / 2) ((Real.pi : ℂ) / 4) =
      ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (Real.sqrt Real.pi : ℂ) *
        ((2 + Complex.I * (Real.sqrt 2 : ℂ)) * Complex.exp (-Complex.I * Complex.exp 4) *
            (Complex.erf ((-1 : ℂ) ^ ((3 : ℂ) / 4) * Complex.exp 2) + 1)
          + 2 * (-1 : ℂ) ^ ((7 : ℂ) / 8) *
              Complex.exp (-((-1 : ℂ) ^ ((3 : ℂ) / 4)) * Complex.exp 4) *
              (Complex.erf ((-1 : ℂ) ^ ((7 : ℂ) / 8) * Complex.exp 2) + 1)
          + 2 * (-1 : ℂ) ^ ((5 : ℂ) / 8) *
              Complex.exp ((-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 4) *
              Complex.erfc ((-1 : ℂ) ^ ((1 : ℂ) / 8) * Complex.exp 2)
          - ((Real.sqrt 2 : ℂ) + 2 * Complex.I) * Complex.exp (Complex.I * Complex.exp 4) *
              Complex.erfc ((-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 2)) := by
  rw [prodCosClosedForm_def]
  dsimp only
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcos_a : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by
    have h : ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsin_a : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
    have h : ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hcos_b : Complex.cos ((Real.pi : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    have h : ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; rfl
  have hsin_b : Complex.sin ((Real.pi : ℂ) / 4) = (Real.sqrt 2 : ℂ) / 2 := by
    have h : ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ← Complex.ofReal_sin, Real.sin_pi_div_four]; push_cast; rfl
  have he_na : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) = -Complex.I := by
    convert exp_neg_I_pi_div_two using 2; push_cast; ring
  have he_pa : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    convert exp_I_pi_div_two using 2; push_cast; ring
  have he_nb : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 4)) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I) := by
    convert exp_neg_I_pi_div_four using 2; push_cast; ring
  have he_pb : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I) := by
    convert exp_I_pi_div_four using 2; push_cast; ring
  rw [hcos_a, hsin_a, hcos_b, hsin_b, he_na, he_pa, he_nb, he_pb]
  have hk1 : 1 + -(1 / 2 : ℂ) = (1 : ℂ) / 2 := by ring
  have hk2 : 2 + -(1 / 2 : ℂ) = (3 : ℂ) / 2 := by ring
  have hap : Complex.exp 4 / (Real.pi : ℂ) * (Real.pi : ℂ) = Complex.exp 4 :=
    div_mul_cancel₀ _ hpi
  have hapk : (Complex.exp 4) ^ (-(1 / 2 : ℂ)) = Complex.exp (-2) := by
    have h4 : Complex.exp 4 = ((Real.exp 4 : ℝ) : ℂ) := by push_cast; rfl
    have hy : (-(1 / 2 : ℂ)) = (((-(1 / 2 : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [h4, hy, ← Complex.ofReal_cpow (Real.exp_nonneg 4), ← Real.exp_mul]; push_cast; congr 1; ring
  rw [hk1, hk2, hap, hapk]
  set w1 : ℂ := (-1 : ℂ) ^ ((3 : ℂ) / 4) * Complex.exp 2
  set w2 : ℂ := (-1 : ℂ) ^ ((7 : ℂ) / 8) * Complex.exp 2
  set w3 : ℂ := (-1 : ℂ) ^ ((1 : ℂ) / 8) * Complex.exp 2
  set w4 : ℂ := (-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 2
  have hw1_sq : Complex.exp 4 / (Real.pi : ℂ) * (-Complex.I) * (Real.pi : ℂ) = w1 ^ 2 := by
    have hc : Complex.exp 4 / (Real.pi : ℂ) * (-Complex.I) * (Real.pi : ℂ) =
        -Complex.I * Complex.exp 4 := by field_simp [hpi]
    rw [hc]; dsimp [w1]
    rw [mul_pow, neg_one_cpow_eq_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * ((Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4)) =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, exp_neg_I_pi_div_two]
    push_cast; norm_num
  have hw2_sq : Complex.exp 4 / (Real.pi : ℂ) *
      (((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I)) * (Real.pi : ℂ) = w2 ^ 2 := by
    have hc : Complex.exp 4 / (Real.pi : ℂ) *
        (((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I)) * (Real.pi : ℂ) =
        (((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I)) * Complex.exp 4 := by field_simp [hpi]
    rw [hc]; dsimp [w2]
    rw [mul_pow, neg_one_cpow_eq_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * ((Real.pi : ℂ) * Complex.I * ((7 : ℂ) / 8)) =
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, exp_neg_I_pi_div_four]
    push_cast; norm_num
  have hw3_sq : Complex.exp 4 / (Real.pi : ℂ) *
      (((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)) * (Real.pi : ℂ) = w3 ^ 2 := by
    have hc : Complex.exp 4 / (Real.pi : ℂ) *
        (((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)) * (Real.pi : ℂ) =
        (((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)) * Complex.exp 4 := by field_simp [hpi]
    rw [hc]; dsimp [w3]
    rw [mul_pow, neg_one_cpow_eq_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * ((Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 8)) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, exp_I_pi_div_four]; push_cast; norm_num
  have hw4_sq : Complex.exp 4 / (Real.pi : ℂ) * Complex.I * (Real.pi : ℂ) = w4 ^ 2 := by
    have hc : Complex.exp 4 / (Real.pi : ℂ) * Complex.I * (Real.pi : ℂ) =
        Complex.I * Complex.exp 4 := by field_simp [hpi]
    rw [hc]; dsimp [w4]
    rw [mul_pow, neg_one_cpow_eq_exp, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * ((Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 4)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, exp_I_pi_div_two]; push_cast; norm_num
  rw [hw1_sq, hw2_sq, hw3_sq, hw4_sq]
  have hw1_ne : w1 ≠ 0 := mul_ne_zero (by rw [neg_one_cpow_eq_exp]; exact Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)
  have hw2_ne : w2 ≠ 0 := mul_ne_zero (by rw [neg_one_cpow_eq_exp]; exact Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)
  have hw3_ne : w3 ≠ 0 := mul_ne_zero (by rw [neg_one_cpow_eq_exp]; exact Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)
  have hw4_ne : w4 ≠ 0 := mul_ne_zero (by rw [neg_one_cpow_eq_exp]; exact Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)
  have hw1_sqrt : ((-w1) ^ 2) ^ ((1 : ℂ) / 2) = -w1 := by
    have hsq : (-w1) ^ 2 =
        Complex.exp 4 * Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [neg_sq, ← hw1_sq, ← exp_neg_I_pi_div_two]; field_simp [hpi]
    rw [hsq, exp_four_mul_exp_ofReal_mul_I_cpow_half (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    dsimp [w1]; rw [neg_one_cpow_eq_exp, mul_comm (Complex.exp 2)]
    have harg : (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4) =
        (((-(Real.pi / 2) / 2 : ℝ)) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hw2_sqrt : ((-w2) ^ 2) ^ ((1 : ℂ) / 2) = -w2 := by
    have hsq : (-w2) ^ 2 =
        Complex.exp 4 * Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      rw [neg_sq, ← hw2_sq, ← exp_neg_I_pi_div_four]; field_simp [hpi]
    rw [hsq, exp_four_mul_exp_ofReal_mul_I_cpow_half (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    dsimp [w2]; rw [neg_one_cpow_eq_exp, mul_comm (Complex.exp 2)]
    have harg : (Real.pi : ℂ) * Complex.I * ((7 : ℂ) / 8) =
        (((-(Real.pi / 4) / 2 : ℝ)) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hw3_sqrt : (w3 ^ 2) ^ ((1 : ℂ) / 2) = w3 := by
    have hsq : w3 ^ 2 =
        Complex.exp 4 * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      rw [← hw3_sq, ← exp_I_pi_div_four]; field_simp [hpi]
    rw [hsq, exp_four_mul_exp_ofReal_mul_I_cpow_half (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    dsimp [w3]; rw [neg_one_cpow_eq_exp, mul_comm (Complex.exp 2)]; congr 2; push_cast; ring
  have hw4_sqrt : (w4 ^ 2) ^ ((1 : ℂ) / 2) = w4 := by
    have hsq : w4 ^ 2 =
        Complex.exp 4 * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← hw4_sq]
      have hc : Complex.exp 4 / (Real.pi : ℂ) * Complex.I * (Real.pi : ℂ) =
          Complex.exp 4 * Complex.I := by field_simp [hpi]
      rw [hc, exp_I_pi_div_two]
    rw [hsq, exp_four_mul_exp_ofReal_mul_I_cpow_half (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    dsimp [w4]; rw [neg_one_cpow_eq_exp, mul_comm (Complex.exp 2)]; congr 2; push_cast; ring
  rw [← neg_sq w1, ← neg_sq w2]
  rw [incompleteGamma_one_half hw1_sqrt, incompleteGamma_one_half hw2_sqrt,
    incompleteGamma_one_half hw3_sqrt, incompleteGamma_one_half hw4_sqrt,
    incompleteGamma_three_halves (neg_ne_zero.mpr hw1_ne) hw1_sqrt,
    incompleteGamma_three_halves (neg_ne_zero.mpr hw2_ne) hw2_sqrt,
    incompleteGamma_three_halves hw3_ne hw3_sqrt,
    incompleteGamma_three_halves hw4_ne hw4_sqrt,
    neg_sq w1, neg_sq w2]
  set ζ : ℂ := Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have h_negI_pow : (-Complex.I) ^ (-(-(1 / 2 : ℂ))) = ζ ^ (-2 : ℤ) := by
    have hpow : -(-(1 / 2 : ℂ)) = (1 : ℂ) / 2 := by ring
    rw [hpow, ← exp_neg_I_pi_div_two,
      exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    dsimp [ζ]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have h_posI_pow : (Complex.I) ^ (-(-(1 / 2 : ℂ))) = ζ ^ (2 : ℤ) := by
    have hpow : -(-(1 / 2 : ℂ)) = (1 : ℂ) / 2 := by ring
    rw [hpow, ← exp_I_pi_div_two,
      exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    dsimp [ζ]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have h_nb_pow : (((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I)) ^ (-(1 / 2 : ℂ)) = ζ := by
    rw [← exp_neg_I_pi_div_four,
      exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    dsimp [ζ]; congr 1; push_cast; ring
  have h_pb_pow : (((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)) ^ (-(1 / 2 : ℂ)) = ζ ^ (-1 : ℤ) := by
    rw [← exp_I_pi_div_four,
      exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    dsimp [ζ]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  rw [h_negI_pow, h_posI_pow, h_nb_pow, h_pb_pow]
  have hexp_sq (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hw1_sq_val : w1 ^ 2 = -Complex.I * Complex.exp 4 := by rw [← hw1_sq]; field_simp [hpi]
  have hw4_sq_val : w4 ^ 2 = Complex.I * Complex.exp 4 := by rw [← hw4_sq]; field_simp [hpi]
  have hw2_sq_val : w2 ^ 2 = -((-1 : ℂ) ^ ((3 : ℂ) / 4)) * Complex.exp 4 := by
    rw [← hw2_sq, neg_one_cpow_eq_exp, ← exp_neg_I_pi_div_four]
    have hc : Complex.exp 4 / (Real.pi : ℂ) *
        Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) * (Real.pi : ℂ) =
        Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) * Complex.exp 4 := by
      field_simp [hpi]
    rw [hc]; congr 1
    have harg : (Real.pi : ℂ) * Complex.I * ((3 : ℂ) / 4) =
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hw3_sq_val : w3 ^ 2 = (-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 4 := by
    rw [← hw3_sq, neg_one_cpow_eq_exp, ← exp_I_pi_div_four]
    have hc : Complex.exp 4 / (Real.pi : ℂ) *
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (Real.pi : ℂ) =
        Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * Complex.exp 4 := by
      field_simp [hpi]
    rw [hc]; congr 2; push_cast; ring
  have hm34 : (-1 : ℂ) ^ ((3 : ℂ) / 4) = ζ ^ 6 := by
    rw [neg_one_cpow_eq_exp]; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm78 : (-1 : ℂ) ^ ((7 : ℂ) / 8) = ζ ^ 7 := by
    rw [neg_one_cpow_eq_exp]; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm58 : (-1 : ℂ) ^ ((5 : ℂ) / 8) = ζ ^ 5 := by
    rw [neg_one_cpow_eq_exp]; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hm18 : (-1 : ℂ) ^ ((1 : ℂ) / 8) = ζ := by
    rw [neg_one_cpow_eq_exp]; dsimp [ζ]; congr 1; push_cast; ring
  have hm14 : (-1 : ℂ) ^ ((1 : ℂ) / 4) = ζ ^ 2 := by
    rw [neg_one_cpow_eq_exp]; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ4 : ζ ^ 4 = Complex.I := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; conv_rhs => rw [← exp_I_pi_div_two]
    congr 1; push_cast; ring
  have hζ8 : ζ ^ 8 = -1 := by calc ζ ^ 8 = (ζ ^ 4) ^ 2 := by ring
                                _ = -1 := by rw [hζ4, Complex.I_sq]
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hinv_sqrt2 : 1 / ((Real.sqrt 2 : ℂ) / 2) = (Real.sqrt 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← sq]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [one_div_div, ← h2, mul_div_cancel_right₀ _ hsqrt2_ne]
  rw [Complex.exp_add (w1 ^ 2) (Complex.I * ((Real.pi : ℂ) / 2)),
    Complex.exp_sub (w4 ^ 2) (Complex.I * ((Real.pi : ℂ) / 2)),
    Complex.exp_add (w2 ^ 2) (Complex.I * ((Real.pi : ℂ) / 4)),
    Complex.exp_sub (w3 ^ 2) (Complex.I * ((Real.pi : ℂ) / 4)),
    Complex.exp_add (w1 ^ 2) (2 * Complex.I * ((Real.pi : ℂ) / 2)),
    Complex.exp_sub (w4 ^ 2) (2 * Complex.I * ((Real.pi : ℂ) / 2)),
    Complex.exp_add (w2 ^ 2) (2 * Complex.I * ((Real.pi : ℂ) / 4)),
    Complex.exp_sub (w3 ^ 2) (2 * Complex.I * ((Real.pi : ℂ) / 4))]
  have he_pi : Complex.exp (2 * Complex.I * ((Real.pi : ℂ) / 2)) = -1 := by
    have h : 2 * Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) * Complex.I := by ring
    rw [h, Complex.exp_pi_mul_I]
  have he_pi2 : Complex.exp (2 * Complex.I * ((Real.pi : ℂ) / 4)) = Complex.I := by
    convert exp_I_pi_div_two using 2; push_cast; ring
  have he_b1 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) = ζ ^ 2 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [he_pi, he_pi2, he_pa, he_b1]
  have herfc_neg_w1 : (-w1).erfc = w1.erf + 1 := by
    rw [Complex.erfc_def (-w1), Complex.erf_neg w1, sub_neg_eq_add, add_comm]
  have herfc_neg_w2 : (-w2).erfc = w2.erf + 1 := by
    rw [Complex.erfc_def (-w2), Complex.erf_neg w2, sub_neg_eq_add, add_comm]
  rw [herfc_neg_w1, herfc_neg_w2]
  have hw1_val : w1 = ζ ^ 6 * Complex.exp 2 := by dsimp [w1]; rw [hm34]
  have hw2_val : w2 = ζ ^ 7 * Complex.exp 2 := by dsimp [w2]; rw [hm78]
  have hw3_val : w3 = ζ * Complex.exp 2 := by dsimp [w3]; rw [hm18]
  have hw4_val : w4 = ζ ^ 2 * Complex.exp 2 := by dsimp [w4]; rw [hm14]
  have hsqrt2 : (Real.sqrt 2 : ℂ) = ζ ^ 2 + ζ⁻¹ ^ 2 := ex54_sqrt2_eq_zeta
  rw [hw1_sq_val, hw2_sq_val, hw3_sq_val, hw4_sq_val, hm34, hm78, hm58, hm14,
    zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat,
    hw1_val, hw2_val, hw3_val, hw4_val, hinv_sqrt2]
  simp only [pow_one]
  set pref : ℂ := 1 / (4 * -(1 / 2 : ℂ) * Complex.I * (1 / 2 : ℂ) * Complex.exp (-2) *
    (0 - (Real.sqrt 2 : ℂ) / 2))
  linear_combination
    ex54_const_cancel hζ hζ4 hsqrt2 hsqrt2_ne +
    Complex.exp (-Complex.I * Complex.exp 4) * (Real.sqrt Real.pi : ℂ) *
        ((ζ ^ 6 * Complex.exp 2).erf + 1) * ex54_coeff_E1 hζ hζ4 hζ8 hsqrt2 hsqrt2_ne +
    Complex.exp (-ζ ^ 6 * Complex.exp 4) * (Real.sqrt Real.pi : ℂ) *
        ((ζ ^ 7 * Complex.exp 2).erf + 1) * ex54_coeff_E2 hζ hζ4 hζ8 hsqrt2 hsqrt2_ne +
    Complex.exp (ζ ^ 2 * Complex.exp 4) * (Real.sqrt Real.pi : ℂ) *
        (ζ * Complex.exp 2).erfc * ex54_coeff_E3 hζ hζ4 hζ8 hsqrt2 hsqrt2_ne +
    Complex.exp (Complex.I * Complex.exp 4) * (Real.sqrt Real.pi : ℂ) *
        (ζ ^ 2 * Complex.exp 2).erfc * ex54_coeff_E4 hζ hζ4 hζ8 hsqrt2 hsqrt2_ne +
    pref * (ζ⁻¹ ^ 2 * (ζ ^ 6 * Complex.exp 2)) * hexp_sq (-Complex.I * Complex.exp 4) +
    pref * (Complex.I * ζ⁻¹ * (Real.sqrt 2 : ℂ) * (ζ ^ 7 * Complex.exp 2)) *
      hexp_sq (-ζ ^ 6 * Complex.exp 4) +
    pref * ((1 / Complex.I) * ζ * (Real.sqrt 2 : ℂ) * (ζ * Complex.exp 2)) *
      hexp_sq (ζ ^ 2 * Complex.exp 4) +
    pref * (ζ ^ 2 * (ζ ^ 2 * Complex.exp 2)) * hexp_sq (Complex.I * Complex.exp 4)

/-! ### Example 5.5: The Golden Ratio -/

/-- Example 5.5 (`main.tex:435-448`, The Golden Ratio): evaluation of `chebyClosedFormReduced`
at `α = √5` and `β = √5 / 2` for any nonzero `a : ℂ` and `k : ℂ` in terms of
`Complex.expIntegralE (1 - k)`. -/
theorem example_5_5_golden_ratio_rhs_eq {a : ℂ} (ha : a ≠ 0) (k : ℂ) :
    chebyClosedFormReduced a k (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ) / 2) =
      1 / k + (1 / (4 * (Real.sqrt 5 : ℂ))) *
        ((4 + (Real.sqrt 5 : ℂ)) *
            Complex.exp ((-2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
            Complex.expIntegralE (1 - k)
              ((-2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))
          + (-1 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - k)
                ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))
          + (1 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - k)
                ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))
          + (-4 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - k)
                ((2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ))) := by
  rw [chebyClosedFormReduced_def]
  dsimp only
  have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h1a : 1 - (Real.sqrt 5 : ℂ) ^ 2 = -((4 : ℝ) : ℂ) := by push_cast; linear_combination -hsq5
  have h1b : 1 - ((Real.sqrt 5 : ℂ) / 2) ^ 2 = -((1 / 4 : ℝ) : ℂ) := by
    push_cast; linear_combination -(1 / 4 : ℂ) * hsq5
  have hsa : (-((4 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) = 2 * Complex.I := by
    rw [neg_ofReal_pos_cpow_half (by norm_num : (0 : ℝ) < 4)]
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4]; push_cast; rfl
  have hsb : (-((1 / 4 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) = (1 / 2 : ℂ) * Complex.I := by
    rw [neg_ofReal_pos_cpow_half (by norm_num : (0 : ℝ) < 1 / 4)]
    have hsq : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; push_cast; rfl
  rw [h1a, h1b, hsa, hsb]
  have hw1 : (Real.sqrt 5 : ℂ) + Complex.I * (2 * Complex.I) =
      (((-2 + Real.sqrt 5 : ℝ)) : ℂ) := by
    have hI2 : Complex.I * (2 * Complex.I) = -2 := by linear_combination 2 * Complex.I_sq
    rw [hI2]; push_cast; ring
  have hw2 : (Real.sqrt 5 : ℂ) - Complex.I * (2 * Complex.I) =
      (((2 + Real.sqrt 5 : ℝ)) : ℂ) := by
    have hI2 : Complex.I * (2 * Complex.I) = -2 := by linear_combination 2 * Complex.I_sq
    rw [hI2]; push_cast; ring
  have hw3 : (Real.sqrt 5 : ℂ) / 2 + Complex.I * ((1 / 2 : ℂ) * Complex.I) =
      (((1 / 2 * (-1 + Real.sqrt 5) : ℝ)) : ℂ) := by
    have hI2 : Complex.I * ((1 / 2 : ℂ) * Complex.I) = -(1 / 2 : ℂ) := by
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
    rw [hI2]; push_cast; ring
  have hw4 : (Real.sqrt 5 : ℂ) / 2 - Complex.I * ((1 / 2 : ℂ) * Complex.I) =
      (((1 / 2 * (1 + Real.sqrt 5) : ℝ)) : ℂ) := by
    have hI2 : Complex.I * ((1 / 2 : ℂ) * Complex.I) = -(1 / 2 : ℂ) := by
      linear_combination (1 / 2 : ℂ) * Complex.I_sq
    rw [hI2]; push_cast; ring
  rw [hw1, hw2, hw3, hw4]
  have h2_lt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1_pos : (0 : ℝ) < -2 + Real.sqrt 5 := by linarith
  have hr2_pos : (0 : ℝ) < 2 + Real.sqrt 5 := by linarith
  have hr3_pos : (0 : ℝ) < 1 / 2 * (-1 + Real.sqrt 5) := by linarith
  have hr4_pos : (0 : ℝ) < 1 / 2 * (1 + Real.sqrt 5) := by linarith
  have hk_sub1 : (1 - k) - 1 = -k := by ring
  have hk_sub2 : 1 - (1 - k) = k := by ring
  rw [Complex.expIntegralE_apply, Complex.expIntegralE_apply,
    Complex.expIntegralE_apply, Complex.expIntegralE_apply,
    hk_sub1, hk_sub2,
    mul_assoc (-2 + (Real.sqrt 5 : ℂ)),
    mul_assoc ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ))),
    mul_assoc ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ))),
    mul_assoc (2 + (Real.sqrt 5 : ℂ))]
  have hr1_cast : (-2 + (Real.sqrt 5 : ℂ)) = (((-2 + Real.sqrt 5 : ℝ)) : ℂ) := by push_cast; ring
  have hr2_cast : (2 + (Real.sqrt 5 : ℂ)) = (((2 + Real.sqrt 5 : ℝ)) : ℂ) := by push_cast; ring
  have hr3_cast : (1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) =
      (((1 / 2 * (-1 + Real.sqrt 5) : ℝ)) : ℂ) := by push_cast; ring
  have hr4_cast : (1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) =
      (((1 / 2 * (1 + Real.sqrt 5) : ℝ)) : ℂ) := by push_cast; ring
  rw [hr1_cast, hr2_cast, hr3_cast, hr4_cast,
    ofReal_pos_mul_cpow hr1_pos (a * (Real.pi : ℂ)) (-k),
    ofReal_pos_mul_cpow hr2_pos (a * (Real.pi : ℂ)) (-k),
    ofReal_pos_mul_cpow hr3_pos (a * (Real.pi : ℂ)) (-k),
    ofReal_pos_mul_cpow hr4_pos (a * (Real.pi : ℂ)) (-k)]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hap : a * (Real.pi : ℂ) ≠ 0 := mul_ne_zero ha hpi
  have hapk_ne : (a * (Real.pi : ℂ)) ^ k ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hap]; exact Complex.exp_ne_zero _
  rw [Complex.cpow_neg (a * (Real.pi : ℂ)) k]
  have hsq5_ne : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 5)
  have hr1_ne : (((-2 + Real.sqrt 5 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hr1_pos.ne'
  have hr2_ne : (((2 + Real.sqrt 5 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hr2_pos.ne'
  have hr3_ne : (((1 / 2 * (-1 + Real.sqrt 5) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hr3_pos.ne'
  have hr4_ne : (((1 / 2 * (1 + Real.sqrt 5) : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hr4_pos.ne'
  push_cast at hr1_ne hr2_ne hr3_ne hr4_ne ⊢
  have hr3_ne' : -1 + (Real.sqrt 5 : ℂ) ≠ 0 := by
    intro h; apply hr3_ne; linear_combination (1 / 2 : ℂ) * h
  have hr4_ne' : 1 + (Real.sqrt 5 : ℂ) ≠ 0 := by
    intro h; apply hr4_ne; linear_combination (1 / 2 : ℂ) * h
  have hc1 :
      (1 / (4 * ((Real.sqrt 5 : ℂ) - (Real.sqrt 5 : ℂ) / 2))) *
        ((1 - ((Real.sqrt 5 : ℂ) / 2) * (-2 + (Real.sqrt 5 : ℂ))) / (-2 + (Real.sqrt 5 : ℂ))) =
      (1 / (4 * (Real.sqrt 5 : ℂ))) * (4 + (Real.sqrt 5 : ℂ)) := by
    field_simp [hsq5_ne, hr1_ne]; linear_combination -2 * hsq5
  have hc2 :
      (1 / (4 * ((Real.sqrt 5 : ℂ) - (Real.sqrt 5 : ℂ) / 2))) *
        ((1 - ((Real.sqrt 5 : ℂ) / 2) * (2 + (Real.sqrt 5 : ℂ))) / (2 + (Real.sqrt 5 : ℂ))) =
      (1 / (4 * (Real.sqrt 5 : ℂ))) * (-4 + (Real.sqrt 5 : ℂ)) := by
    field_simp [hsq5_ne, hr2_ne]; linear_combination -2 * hsq5
  have hc3 :
      -(1 / (4 * ((Real.sqrt 5 : ℂ) - (Real.sqrt 5 : ℂ) / 2))) *
        ((1 - (Real.sqrt 5 : ℂ) * ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)))) /
          ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)))) =
      (1 / (4 * (Real.sqrt 5 : ℂ))) * (-1 + (Real.sqrt 5 : ℂ)) := by
    field_simp [hsq5_ne, hr3_ne, hr3_ne']; linear_combination hsq5
  have hc4 :
      -(1 / (4 * ((Real.sqrt 5 : ℂ) - (Real.sqrt 5 : ℂ) / 2))) *
        ((1 - (Real.sqrt 5 : ℂ) * ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)))) /
          ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)))) =
      (1 / (4 * (Real.sqrt 5 : ℂ))) * (1 + (Real.sqrt 5 : ℂ)) := by
    field_simp [hsq5_ne, hr4_ne, hr4_ne']; linear_combination hsq5
  have harg1 : (a * (Real.pi : ℂ)) * (-2 + (Real.sqrt 5 : ℂ)) =
      (-2 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)) := by ring
  have harg2 : (a * (Real.pi : ℂ)) * (2 + (Real.sqrt 5 : ℂ)) =
      (2 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)) := by ring
  have harg3 : (a * (Real.pi : ℂ)) * (1 / 2 * (-1 + (Real.sqrt 5 : ℂ))) =
      1 / 2 * (-1 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)) := by ring
  have harg4 : (a * (Real.pi : ℂ)) * (1 / 2 * (1 + (Real.sqrt 5 : ℂ))) =
      1 / 2 * (1 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)) := by ring
  have hsplit :
      1 / (4 * ((Real.sqrt 5 : ℂ) - (Real.sqrt 5 : ℂ) / 2) * (a * (Real.pi : ℂ)) ^ k) =
        (1 / (4 * ((Real.sqrt 5 : ℂ) - (Real.sqrt 5 : ℂ) / 2))) *
          ((a * (Real.pi : ℂ)) ^ k)⁻¹ := by
    field_simp [hsq5_ne, hapk_ne]
  rw [harg1, harg2, harg3, harg4, hsplit]
  linear_combination
    ((a * (Real.pi : ℂ)) ^ k)⁻¹ *
      (Complex.exp ((-2 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ))) *
        (-2 + (Real.sqrt 5 : ℂ)) ^ (-k) *
        Complex.incompleteGamma k ((-2 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)))) * hc1 +
    ((a * (Real.pi : ℂ)) ^ k)⁻¹ *
      (Complex.exp ((2 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ))) *
        (2 + (Real.sqrt 5 : ℂ)) ^ (-k) *
        Complex.incompleteGamma k ((2 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)))) * hc2 +
    ((a * (Real.pi : ℂ)) ^ k)⁻¹ *
      (Complex.exp (1 / 2 * (-1 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ))) *
        (1 / 2 * (-1 + (Real.sqrt 5 : ℂ))) ^ (-k) *
        Complex.incompleteGamma k (1 / 2 * (-1 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)))) *
        hc3 +
    ((a * (Real.pi : ℂ)) ^ k)⁻¹ *
      (Complex.exp (1 / 2 * (1 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ))) *
        (1 / 2 * (1 + (Real.sqrt 5 : ℂ))) ^ (-k) *
        Complex.incompleteGamma k (1 / 2 * (1 + (Real.sqrt 5 : ℂ)) * (a * (Real.pi : ℂ)))) * hc4

end Papers.arxiv_2210_15485

end
