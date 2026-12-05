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

public import Papers.arxiv_2210_15485.NonSummability

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Counterexamples to Unrestricted Non-Positive-Integer Series Statements

Formal disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
unrestricted `k ∈ ℂ` series identities in `arXiv:2210.15485v1` (*A Double Chebyshev Series:
Derivation And Evaluation*, by Robert Reynolds and Allan Stauffer), showing that Theorem 5.1,
Propositions 5.2–5.3, Example 5.5, and Example 6.1 fail whenever `k ∉ ℤ_{≥ 1}` (even when all
denominators are nonzero), confirming the necessity of the repaired `k = N + 1` (`N : ℕ`) domain.

## Main results

* `Papers.«arxiv-2210.15485».not_theorem_5_1_unrestricted` — disproof of the unrestricted `k ∈ ℂ`
  statement of Theorem 5.1 (`eq:cheby`, `main.tex:325-367`).
* `Papers.«arxiv-2210.15485».not_proposition_5_2_unrestricted` — disproof of the unrestricted
  `k ∈ ℂ` statement of Proposition 5.2 (`main.tex:372-376`).
* `Papers.«arxiv-2210.15485».not_proposition_5_3_unrestricted` — disproof of the unrestricted
  `k ∈ ℂ` statement of Proposition 5.3 (`eq:prod_cos`, `main.tex:381-411`).
* `Papers.«arxiv-2210.15485».not_example_5_5_unrestricted` — disproof of the unrestricted
  `k ∈ ℂ` statement of Example 5.5 (`main.tex:435-448`).
* `Papers.«arxiv-2210.15485».not_example_6_1_unrestricted` — disproof of the unrestricted
  `k ∈ ℂ` statement of Example 6.1 (`main.tex:457-464`).
-/

public section

noncomputable section

open Complex Finset Filter
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2210_15485

private lemma exp_ofReal_mul_I_cpow {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) (s : ℂ) :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ s = Complex.exp ((θ : ℂ) * Complex.I * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using hlo) (by simpa using hhi)]

private lemma neg_one_cpow_eq_exp (s : ℂ) :
    (-1 : ℂ) ^ s = Complex.exp ((Real.pi : ℂ) * Complex.I * s) := by
  have h1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := Complex.exp_pi_mul_I.symm
  rw [h1, exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) le_rfl s]

private lemma ofReal_pos_cpow_half {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) := by
  have hy : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hy, ← Complex.ofReal_cpow hr.le, ← Real.sqrt_eq_rpow]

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

private lemma exp_mul_expIntegralE_half_ofReal_pos {r : ℝ} (hr : 0 < r) :
    Complex.exp (r : ℂ) * Complex.expIntegralE (1 - (1 / 2 : ℂ)) (r : ℂ) =
      (((Real.exp r * (Real.sqrt r)⁻¹ * Real.sqrt Real.pi *
        TauCeti.Real.erfc (Real.sqrt r)) : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt r : ℂ) ^ 2) = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  have hsqrt : ((Real.sqrt r : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) := by
    rw [hsq, ofReal_pos_cpow_half hr]
  have h1 : (1 - (1 / 2 : ℂ)) - 1 = -((1 : ℂ) / 2) := by ring
  have h2 : (1 : ℂ) - (1 - (1 / 2 : ℂ)) = (1 : ℂ) / 2 := by ring
  rw [Complex.expIntegralE_apply, h1, h2, Complex.cpow_neg, ofReal_pos_cpow_half hr, ← hsq,
    incompleteGamma_one_half hsqrt, hsq, Complex.erfc_ofReal]
  push_cast; ring

private lemma norm_exp_mul_expIntegralE_half_lt {r : ℝ} (hr : 0 < r) :
    ‖Complex.exp (r : ℂ) * Complex.expIntegralE (1 - (1 / 2 : ℂ)) (r : ℂ)‖ < 1 / r := by
  have hsq : ((Real.sqrt r : ℂ) ^ 2) = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  have hsqrt : ((Real.sqrt r : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = (Real.sqrt r : ℂ) := by
    rw [hsq, ofReal_pos_cpow_half hr]
  have h1 : (1 - (1 / 2 : ℂ)) - 1 = -((1 : ℂ) / 2) := by ring
  have h2 : (1 : ℂ) - (1 - (1 / 2 : ℂ)) = (1 : ℂ) / 2 := by ring
  rw [Complex.expIntegralE_apply, h1, h2, Complex.cpow_neg, ofReal_pos_cpow_half hr, ← hsq,
    incompleteGamma_one_half hsqrt]
  have herfc := Complex.norm_erfc_lt_exp_div_of_re_pos
    (by rw [Complex.ofReal_re]; exact Real.sqrt_pos.mpr hr)
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow (by norm_num : 2 ≠ 0),
    zero_sub, Real.sq_sqrt hr.le] at herfc
  have hexp_eq : ‖Complex.exp ((Real.sqrt r : ℂ) ^ 2)‖ = Real.exp r := by
    rw [hsq, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le]
  have hinv_eq : ‖(Real.sqrt r : ℂ)⁻¹‖ = (Real.sqrt r)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  have hpi_eq : ‖(Real.sqrt Real.pi : ℂ)‖ = Real.sqrt Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg Real.pi)]
  rw [norm_mul, norm_mul, norm_mul, hexp_eq, hinv_eq, hpi_eq, ← mul_assoc, ← mul_assoc]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_cancel : Real.exp r * Real.exp (-r) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp r * (Real.sqrt r)⁻¹ * Real.sqrt Real.pi * ‖Complex.erfc (Real.sqrt r : ℂ)‖
      < Real.exp r * (Real.sqrt r)⁻¹ * Real.sqrt Real.pi *
          (Real.exp (-r) / (Real.sqrt r * Real.sqrt Real.pi)) :=
        mul_lt_mul_of_pos_left herfc (by positivity)
    _ = (Real.exp r * Real.exp (-r)) * (Real.sqrt Real.pi / Real.sqrt Real.pi) /
          (Real.sqrt r * Real.sqrt r) := by ring
    _ = 1 / r := by rw [hexp_cancel, div_self hpi_ne, mul_one, Real.mul_self_sqrt hr.le]

private lemma norm_chebyReduced_term_lt_one {γ : ℂ} (hγ : ‖γ‖ ≤ 1) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi / 2) :
    let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    ‖((1 - γ * w) / w) * Complex.exp (((10 : ℝ) : ℂ) * w) * w ^ (-((1 : ℂ) / 2)) *
        Complex.incompleteGamma ((1 : ℂ) / 2) (((10 : ℝ) : ℂ) * w)‖ < 1 := by
  intro w
  set u : ℂ := (Real.sqrt 10 : ℂ) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
  have hsq10 : (Real.sqrt 10 : ℂ) ^ 2 = ((10 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  have hu_sq : u ^ 2 = ((10 : ℝ) : ℂ) * w := by
    dsimp [u, w]; rw [mul_pow, ← Complex.exp_nat_mul, hsq10]; congr 2; push_cast; ring
  have hlo : -Real.pi < θ := by linarith [abs_le.mp hθ, Real.pi_pos]
  have hhi : θ ≤ Real.pi := by linarith [abs_le.mp hθ, Real.pi_pos]
  have hu_sqrt : (u ^ 2) ^ ((1 : ℂ) / 2) = u := by
    rw [hu_sq, ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 10),
      ofReal_pos_cpow_half (by norm_num : (0 : ℝ) < 10)]
    dsimp [u, w]
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simpa using hlo) (by simpa using hhi)]
    congr 2; push_cast; ring
  rw [← hu_sq, incompleteGamma_one_half hu_sqrt]
  have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hcoeff_le : ‖(1 - γ * w) / w‖ ≤ 2 := by
    rw [norm_div, hw_norm, div_one]
    calc ‖1 - γ * w‖ ≤ ‖(1 : ℂ)‖ + ‖γ * w‖ := norm_sub_le _ _
      _ = 1 + ‖γ‖ := by rw [norm_one, norm_mul, hw_norm, mul_one]
      _ ≤ 2 := by linarith
  have hnorm_w_cpow : ‖w ^ (-((1 : ℂ) / 2))‖ = 1 := by
    dsimp [w]
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simpa using hlo) (by simpa using hhi),
      show (θ : ℂ) * Complex.I * (-((1 : ℂ) / 2)) = (((-θ / 2 : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hu_re_gt : 2 < u.re := by
    have hre : u.re = Real.sqrt 10 * Real.cos (θ / 2) := by
      dsimp [u]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hre]
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (θ / 2) := by
      rw [← Real.cos_pi_div_four, ← Real.cos_abs (θ / 2)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hmul_eq : Real.sqrt 10 * (Real.sqrt 2 / 2) = Real.sqrt 5 := by
      calc Real.sqrt 10 * (Real.sqrt 2 / 2) = Real.sqrt 20 / 2 := by
            rw [← mul_div_assoc, ← Real.sqrt_mul (by norm_num)]; norm_num
        _ = (2 * Real.sqrt 5) / 2 := by
            rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt 5 := by ring
    have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hle : Real.sqrt 5 ≤ Real.sqrt 10 * Real.cos (θ / 2) := by
      rw [← hmul_eq]; exact mul_le_mul_of_nonneg_left hcos_ge (Real.sqrt_nonneg 10)
    linarith
  have herfc := Complex.norm_erfc_lt_exp_div_of_re_pos (by linarith)
  have hnorm_exp : ‖Complex.exp (u ^ 2)‖ = Real.exp (u.re ^ 2 - u.im ^ 2) := by
    rw [Complex.norm_exp, sq, Complex.mul_re]; ring_nf
  have hpi_eq : ‖(Real.sqrt Real.pi : ℂ)‖ = Real.sqrt Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg Real.pi)]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_cancel : Real.exp (u.re ^ 2 - u.im ^ 2) * Real.exp (u.im ^ 2 - u.re ^ 2) = 1 := by
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  have htail : ‖Complex.exp (u ^ 2) * w ^ (-((1 : ℂ) / 2)) *
      ((Real.sqrt Real.pi : ℂ) * Complex.erfc u)‖ < 1 / 2 := by
    rw [norm_mul, norm_mul, norm_mul, hnorm_exp, hnorm_w_cpow, mul_one, hpi_eq, ← mul_assoc]
    calc Real.exp (u.re ^ 2 - u.im ^ 2) * Real.sqrt Real.pi * ‖Complex.erfc u‖
        < Real.exp (u.re ^ 2 - u.im ^ 2) * Real.sqrt Real.pi *
            (Real.exp (u.im ^ 2 - u.re ^ 2) / (u.re * Real.sqrt Real.pi)) :=
          mul_lt_mul_of_pos_left herfc (by positivity)
      _ = (Real.exp (u.re ^ 2 - u.im ^ 2) * Real.exp (u.im ^ 2 - u.re ^ 2)) *
            (Real.sqrt Real.pi / Real.sqrt Real.pi) / u.re := by ring
      _ = 1 / u.re := by rw [hexp_cancel, div_self hpi_ne, mul_one]
      _ < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hu_re_gt
  rw [mul_assoc, mul_assoc, norm_mul]
  calc ‖(1 - γ * w) / w‖ * ‖Complex.exp (u ^ 2) * (w ^ (-((1 : ℂ) / 2)) *
          ((Real.sqrt Real.pi : ℂ) * Complex.erfc u))‖
      ≤ 2 * ‖Complex.exp (u ^ 2) * w ^ (-((1 : ℂ) / 2)) *
          ((Real.sqrt Real.pi : ℂ) * Complex.erfc u)‖ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
    _ < 2 * (1 / 2) := mul_lt_mul_of_pos_left htail (by norm_num)
    _ = 1 := by norm_num

private lemma norm_chebyClosedForm_counterexample_sub_two_lt :
    ‖chebyClosedForm (10 / (Real.pi : ℂ)) ((1 : ℂ) / 2) 0 ((Real.sqrt 2 : ℂ) / 2) - 2‖ < 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : (10 / (Real.pi : ℂ)) ≠ 0 := div_ne_zero (by norm_num) hpi
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hαβ : (0 : ℂ) ≠ (Real.sqrt 2 : ℂ) / 2 := fun h ↦ hsqrt2_ne (by linear_combination -2 * h)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hβ1 : ((Real.sqrt 2 : ℂ) / 2) ^ 2 ≠ 1 := fun h ↦ by
    have h2 : ((Real.sqrt 2 : ℂ) / 2) ^ 2 = 1 / 2 := by linear_combination (1 / 4 : ℂ) * hsq2
    rw [h2] at h; norm_num at h
  have hap_eq : (10 / (Real.pi : ℂ)) * (Real.pi : ℂ) = ((10 : ℝ) : ℂ) := by
    rw [div_mul_cancel₀ _ hpi]; norm_num
  have hbranch :
      let sa : ℂ := (1 - (0 : ℂ) ^ 2) ^ ((1 : ℂ) / 2)
      let sb : ℂ := (1 - ((Real.sqrt 2 : ℂ) / 2) ^ 2) ^ ((1 : ℂ) / 2)
      let ap : ℂ := (10 / (Real.pi : ℂ)) * (Real.pi : ℂ)
      (ap * (0 + Complex.I * sa)) ^ ((1 : ℂ) / 2) =
        ap ^ ((1 : ℂ) / 2) * (0 + Complex.I * sa) ^ ((1 : ℂ) / 2) ∧
      (ap * (0 - Complex.I * sa)) ^ ((1 : ℂ) / 2) =
        ap ^ ((1 : ℂ) / 2) * (0 - Complex.I * sa) ^ ((1 : ℂ) / 2) ∧
      (ap * ((Real.sqrt 2 : ℂ) / 2 + Complex.I * sb)) ^ ((1 : ℂ) / 2) =
        ap ^ ((1 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2 + Complex.I * sb) ^ ((1 : ℂ) / 2) ∧
      (ap * ((Real.sqrt 2 : ℂ) / 2 - Complex.I * sb)) ^ ((1 : ℂ) / 2) =
        ap ^ ((1 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2 - Complex.I * sb) ^ ((1 : ℂ) / 2) := by
    dsimp only; rw [hap_eq]
    refine ⟨ofReal_pos_mul_cpow (by norm_num) _ _, ofReal_pos_mul_cpow (by norm_num) _ _,
      ofReal_pos_mul_cpow (by norm_num) _ _, ofReal_pos_mul_cpow (by norm_num) _ _⟩
  rw [chebyClosedForm_eq_reduced ha (by norm_num) (by norm_num) hαβ (by norm_num) hβ1 hbranch,
    chebyClosedFormReduced_def]; dsimp only
  have hsa : (1 - (0 : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = 1 := by simp
  have hsb : (1 - ((Real.sqrt 2 : ℂ) / 2) ^ 2) ^ ((1 : ℂ) / 2) = (Real.sqrt 2 : ℂ) / 2 := by
    have h12 : 1 - ((Real.sqrt 2 : ℂ) / 2) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -(1 / 4 : ℂ) * hsq2
    have hhalf : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_eq_one_div,
        div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num), one_mul,
        Real.mul_self_sqrt (by norm_num)]
    rw [h12, ofReal_pos_cpow_half (by norm_num : (0 : ℝ) < 1 / 2), hhalf]; push_cast; ring
  rw [hsa, hsb, hap_eq]
  set w1 := Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)
  set w2 := Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  set w3 := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  set w4 := Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)
  have hw1 : (0 : ℂ) + Complex.I * 1 = w1 := by dsimp [w1]; rw [exp_I_pi_div_two]; ring
  have hw2 : (0 : ℂ) - Complex.I * 1 = w2 := by dsimp [w2]; rw [exp_neg_I_pi_div_two]; ring
  have hw3 : (Real.sqrt 2 : ℂ) / 2 + Complex.I * ((Real.sqrt 2 : ℂ) / 2) = w3 := by
    dsimp [w3]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  have hw4 : (Real.sqrt 2 : ℂ) / 2 - Complex.I * ((Real.sqrt 2 : ℂ) / 2) = w4 := by
    dsimp [w4]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring
  rw [hw1, hw2, hw3, hw4, show (1 : ℂ) / ((1 : ℂ) / 2) = 2 by norm_num, add_sub_cancel_left,
    norm_mul]
  have hβ_norm : ‖(Real.sqrt 2 : ℂ) / 2‖ ≤ 1 := by
    have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_two]
    linarith
  have ht1 := norm_chebyReduced_term_lt_one hβ_norm (θ := Real.pi / 2)
    (by rw [abs_of_pos (by positivity)])
  have ht2 := norm_chebyReduced_term_lt_one hβ_norm (θ := -(Real.pi / 2))
    (by rw [abs_neg, abs_of_pos (by positivity)])
  have ht3 := norm_chebyReduced_term_lt_one (by simp : ‖(0 : ℂ)‖ ≤ 1) (θ := Real.pi / 4)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have ht4 := norm_chebyReduced_term_lt_one (by simp : ‖(0 : ℂ)‖ ≤ 1) (θ := -(Real.pi / 4))
    (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have hpref : ‖1 / (4 * ((0 : ℂ) - (Real.sqrt 2 : ℂ) / 2) * ((10 : ℝ) : ℂ) ^ ((1 : ℂ) / 2))‖ <
      1 / 4 := by
    rw [ofReal_pos_cpow_half (by norm_num : (0 : ℝ) < 10)]
    have hden : 4 * ((0 : ℂ) - (Real.sqrt 2 : ℂ) / 2) * (Real.sqrt 10 : ℂ) =
        -((2 * Real.sqrt 2 * Real.sqrt 10 : ℝ) : ℂ) := by push_cast; ring
    rw [hden, norm_div, norm_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h2 : (3 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  set T1 := (1 - (Real.sqrt 2 : ℂ) / 2 * w1) / w1 * Complex.exp (((10 : ℝ) : ℂ) * w1) *
    w1 ^ (-((1 : ℂ) / 2)) * Complex.incompleteGamma ((1 : ℂ) / 2) (((10 : ℝ) : ℂ) * w1)
  set T2 := (1 - (Real.sqrt 2 : ℂ) / 2 * w2) / w2 * Complex.exp (((10 : ℝ) : ℂ) * w2) *
    w2 ^ (-((1 : ℂ) / 2)) * Complex.incompleteGamma ((1 : ℂ) / 2) (((10 : ℝ) : ℂ) * w2)
  set T3 := (1 - (0 : ℂ) * w3) / w3 * Complex.exp (((10 : ℝ) : ℂ) * w3) *
    w3 ^ (-((1 : ℂ) / 2)) * Complex.incompleteGamma ((1 : ℂ) / 2) (((10 : ℝ) : ℂ) * w3)
  set T4 := (1 - (0 : ℂ) * w4) / w4 * Complex.exp (((10 : ℝ) : ℂ) * w4) *
    w4 ^ (-((1 : ℂ) / 2)) * Complex.incompleteGamma ((1 : ℂ) / 2) (((10 : ℝ) : ℂ) * w4)
  have hsum_lt : ‖T1 + T2 - T3 - T4‖ < 4 := by
    have h1 := norm_sub_le (T1 + T2 - T3) T4; have h2 := norm_sub_le (T1 + T2) T3
    have h3 := norm_add_le T1 T2
    change ‖T1‖ < 1 at ht1; change ‖T2‖ < 1 at ht2
    change ‖T3‖ < 1 at ht3; change ‖T4‖ < 1 at ht4; linarith
  calc ‖1 / (4 * ((0 : ℂ) - (Real.sqrt 2 : ℂ) / 2) * ((10 : ℝ) : ℂ) ^ ((1 : ℂ) / 2))‖ *
        ‖T1 + T2 - T3 - T4‖
      ≤ (1 / 4) * ‖T1 + T2 - T3 - T4‖ := mul_le_mul_of_nonneg_right hpref.le (norm_nonneg _)
    _ < (1 / 4) * 4 := mul_lt_mul_of_pos_left hsum_lt (by norm_num)
    _ = 1 := by norm_num

/-- Counterexample showing Theorem 5.1 (`eq:cheby`) fails when `k ∉ ℤ_{≥ 1}`: at
`a = 10 / π`, `k = 1 / 2`, `α = 0`, `β = √2 / 2`, the divergent left-hand side evaluates to `0`
while the right-hand side lies in the open unit disk around `2`. -/
theorem not_theorem_5_1_unrestricted :
    ¬ (∀ a k α β : ℂ, a ≠ 0 → k ≠ 0 → k + 1 ≠ 0 → α ≠ β → α ^ 2 ≠ 1 → β ^ 2 ≠ 1 →
      chebyDoubleSeries a k α β = chebyClosedForm a k α β) := by
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : (10 / (Real.pi : ℂ)) ≠ 0 := div_ne_zero (by norm_num) hpi
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hαβ : (0 : ℂ) ≠ (Real.sqrt 2 : ℂ) / 2 := fun h0 ↦ hsqrt2_ne (by linear_combination -2 * h0)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hβ1 : ((Real.sqrt 2 : ℂ) / 2) ^ 2 ≠ 1 := fun h1 ↦ by
    have h2 : ((Real.sqrt 2 : ℂ) / 2) ^ 2 = 1 / 2 := by linear_combination (1 / 4 : ℂ) * hsq2
    rw [h2] at h1; norm_num at h1
  have heq := h (10 / (Real.pi : ℂ)) ((1 : ℂ) / 2) 0 ((Real.sqrt 2 : ℂ) / 2)
    ha (by norm_num) (by norm_num) hαβ (by norm_num) hβ1
  have hlhs : chebyDoubleSeries (10 / (Real.pi : ℂ)) ((1 : ℂ) / 2) 0 ((Real.sqrt 2 : ℂ) / 2) = 0 :=
    chebyDoubleSeries_eq_zero_of_not_nat_succ ha fun N hN ↦ by
      have hre := congrArg Complex.re hN; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hlt := norm_chebyClosedForm_counterexample_sub_two_lt
  rw [← heq, hlhs, zero_sub, norm_neg, norm_ofNat] at hlt; norm_num at hlt

/-- Counterexample showing Proposition 5.2 (`main.tex:372-376`) fails outside `k ∈ ℤ_{≥ 1}`:
at `a = 1 / π`, `k = 1 / 2`, the divergent left-hand side is `0` while the right-hand side has
real part strictly greater than `3`. -/
theorem not_proposition_5_2_unrestricted :
    ¬ (∀ a k : ℂ, a ≠ 0 → k ≠ 0 →
      chebyDoubleSeries a k 1 1 =
        1 + 1 / k +
          Complex.exp (a * (Real.pi : ℂ)) * (1 + k - a * (Real.pi : ℂ)) *
            Complex.expIntegralE (1 - k) (a * (Real.pi : ℂ))) := by
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have heq := h (1 / (Real.pi : ℂ)) ((1 : ℂ) / 2) (one_div_ne_zero hpi) (by norm_num)
  have hlhs : chebyDoubleSeries (1 / (Real.pi : ℂ)) ((1 : ℂ) / 2) 1 1 = 0 := by
    rw [chebyDoubleSeries_def]
    exact tsum_eq_zero_of_not_summable not_summable_chebyDoubleSeriesTerm_one_half
  have hap : (1 / (Real.pi : ℂ)) * (Real.pi : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [one_div_mul_cancel hpi, Complex.ofReal_one]
  rw [hlhs, hap] at heq
  have hre0 := congrArg Complex.re heq
  have hrhs :
      1 + 1 / ((1 : ℂ) / 2) +
        Complex.exp ((1 : ℝ) : ℂ) * (1 + (1 : ℂ) / 2 - ((1 : ℝ) : ℂ)) *
          Complex.expIntegralE (1 - (1 : ℂ) / 2) ((1 : ℝ) : ℂ) =
      3 + ((1 / 2 : ℝ) : ℂ) * (Complex.exp ((1 : ℝ) : ℂ) *
        Complex.expIntegralE (1 - (1 : ℂ) / 2) ((1 : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_one]; push_cast; ring
  rw [hrhs, exp_mul_expIntegralE_half_ofReal_pos one_pos, Complex.add_re,
    Complex.re_ofReal_mul] at hre0
  have hre : (0 : ℝ) = 3 + (1 / 2) * (Real.exp 1 * (Real.sqrt 1)⁻¹ * Real.sqrt Real.pi *
      TauCeti.Real.erfc (Real.sqrt 1)) := by
    simpa only [Complex.zero_re, Complex.ofReal_re, Complex.re_ofNat] using hre0
  have herfc_pos : 0 < TauCeti.Real.erfc (Real.sqrt 1) := TauCeti.Real.erfc_pos _
  have hpos : 0 < Real.exp 1 * (Real.sqrt 1)⁻¹ * Real.sqrt Real.pi *
      TauCeti.Real.erfc (Real.sqrt 1) := by positivity
  linarith

private lemma prodCosClosedForm_eq_chebyClosedForm_of_pos_sin {a k : ℂ} {α β : ℝ}
    (ha : a ≠ 0) (hk0 : k ≠ 0) (hk1 : k + 1 ≠ 0)
    (hsinα_pos : 0 < Real.sin α) (hsinβ_pos : 0 < Real.sin β)
    (hcos : Complex.cos (α : ℂ) ≠ Complex.cos (β : ℂ))
    (hlo : -Real.pi < β) (hhi : β < Real.pi) :
    prodCosClosedForm a k (α : ℂ) (β : ℂ) =
      chebyClosedForm a k (Complex.cos (α : ℂ)) (Complex.cos (β : ℂ)) := by
  rw [prodCosClosedForm_def, chebyClosedForm_def]; dsimp only
  have hsin_sqrt : ∀ θ : ℝ, 0 < Real.sin θ →
      (1 - Complex.cos (θ : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = Complex.sin (θ : ℂ) := fun θ hθ ↦ by
    have hsq : 1 - Complex.cos (θ : ℂ) ^ 2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos]; norm_cast; linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, ofReal_pos_cpow_half (sq_pos_of_pos hθ), Real.sqrt_sq hθ.le, Complex.ofReal_sin]
  have hw_pos : ∀ θ : ℝ,
      Complex.cos (θ : ℂ) + Complex.I * Complex.sin (θ : ℂ) =
        Complex.exp (Complex.I * (θ : ℂ)) := fun θ ↦ by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; ring
  have hw_neg : ∀ θ : ℝ,
      Complex.cos (θ : ℂ) - Complex.I * Complex.sin (θ : ℂ) =
        Complex.exp (-Complex.I * (θ : ℂ)) := fun θ ↦ by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]; ring
  rw [hsin_sqrt α hsinα_pos, hsin_sqrt β hsinβ_pos, hw_pos α, hw_neg α, hw_pos β, hw_neg β]
  have h1 : Complex.log (Complex.exp (Complex.I * (β : ℂ))) = Complex.I * (β : ℂ) :=
    Complex.log_exp (by simpa [Complex.mul_im] using hlo) (by simpa [Complex.mul_im] using hhi.le)
  have h2 : Complex.log (Complex.exp (-Complex.I * (β : ℂ))) = -Complex.I * (β : ℂ) :=
    Complex.log_exp (by simpa [Complex.mul_im] using show -Real.pi < -β by linarith)
      (by simpa [Complex.mul_im] using show -β ≤ Real.pi by linarith)
  have hβ_neg :
      (Complex.exp (Complex.I * (β : ℂ))) ^ (-k) = (Complex.exp (-Complex.I * (β : ℂ))) ^ k := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), h1, h2]; congr 1; ring
  have hβ_pos :
      (Complex.exp (-Complex.I * (β : ℂ))) ^ (-k) = (Complex.exp (Complex.I * (β : ℂ))) ^ k := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), h1, h2]; congr 1; ring
  have hcp1 : ∀ z : ℂ, Complex.exp z ^ (-k - 1) = Complex.exp z ^ (-k) * Complex.exp (-z) :=
    fun z ↦ by
      rw [Complex.cpow_sub _ _ (Complex.exp_ne_zero z), Complex.cpow_one, div_eq_mul_inv,
        ← Complex.exp_neg]
  have hcp2 : ∀ z : ℂ,
      Complex.exp z ^ (-k - 2) = Complex.exp z ^ (-k) * Complex.exp (-2 * z) := fun z ↦ by
    rw [show -k - 2 = -k - (2 : ℂ) by ring, Complex.cpow_sub _ _ (Complex.exp_ne_zero z),
      Complex.cpow_two, div_eq_mul_inv, ← inv_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 2; ring
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hapk : (a * (Real.pi : ℂ)) ^ k ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha hpi)]; exact Complex.exp_ne_zero _
  have hsinα : Complex.sin (α : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact_mod_cast hsinα_pos.ne'
  have hsinβ : Complex.sin (β : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact_mod_cast hsinβ_pos.ne'
  have hdiff : Complex.cos (α : ℂ) - Complex.cos (β : ℂ) ≠ 0 := sub_ne_zero.mpr hcos
  have hcomm : ∀ x : ℂ, a * x * (Real.pi : ℂ) = a * (Real.pi : ℂ) * x := fun x ↦ by ring
  rw [add_comm 1 k, add_comm 2 k, hcomm, hcomm, hcomm, hcomm,
    Complex.exp_add (a * (Real.pi : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) (Complex.I * (α : ℂ)),
    Complex.exp_sub (a * (Real.pi : ℂ) * Complex.exp (Complex.I * (α : ℂ))) (Complex.I * (α : ℂ)),
    Complex.exp_add (a * (Real.pi : ℂ) * Complex.exp (-Complex.I * (β : ℂ))) (Complex.I * (β : ℂ)),
    Complex.exp_sub (a * (Real.pi : ℂ) * Complex.exp (Complex.I * (β : ℂ))) (Complex.I * (β : ℂ)),
    Complex.exp_add _ (2 * Complex.I * (α : ℂ)), Complex.exp_sub _ (2 * Complex.I * (α : ℂ)),
    Complex.exp_add _ (2 * Complex.I * (β : ℂ)), Complex.exp_sub _ (2 * Complex.I * (β : ℂ)),
    hcp1, hcp1, hcp1, hcp1, hcp2, hcp2, hcp2, hcp2, hβ_neg, hβ_pos]
  have hdiv1 : ∀ z θ : ℂ, z / Complex.exp (Complex.I * θ) = z * Complex.exp (-Complex.I * θ) :=
    fun z θ ↦ by rw [div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  have hdiv2 : ∀ z θ : ℂ,
      z / Complex.exp (2 * Complex.I * θ) = z * Complex.exp (-2 * Complex.I * θ) :=
    fun z θ ↦ by rw [div_eq_mul_inv, ← Complex.exp_neg]; congr 2; ring
  simp only [neg_mul, neg_neg, hdiv1, hdiv2]
  field_simp [Complex.I_ne_zero, hk0, hk1, hapk, hsinα, hsinβ, hdiff]; ring

/-- Counterexample showing Proposition 5.3 (`eq:prod_cos`, `main.tex:382-411`) fails when
`k ∉ ℤ_{≥ 1}`: at `a = 10 / π`, `k = 1 / 2`, `α = π / 2`, `β = π / 4`, the divergent left-hand
side evaluates to `0` while `prodCosClosedForm` agrees with `chebyClosedForm` in the unit disk
around `2`. -/
theorem not_proposition_5_3_unrestricted :
    ¬ (∀ a k α β : ℂ, a ≠ 0 → k ≠ 0 → k + 1 ≠ 0 →
      Complex.sin α ≠ 0 → Complex.sin β ≠ 0 → Complex.cos α ≠ Complex.cos β →
      chebyDoubleSeries a k (Complex.cos α) (Complex.cos β) = prodCosClosedForm a k α β) := by
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : (10 / (Real.pi : ℂ)) ≠ 0 := div_ne_zero (by norm_num) hpi
  have hsinα_pos : 0 < Real.sin (Real.pi / 2) := by rw [Real.sin_pi_div_two]; norm_num
  have hsinβ_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcosα : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hcosβ : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]; push_cast; rfl
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) ≠ Complex.cos ((Real.pi / 4 : ℝ) : ℂ) := by
    rw [hcosα, hcosβ]; exact fun h0 ↦ hsqrt2_ne (by linear_combination -2 * h0)
  have hsinαC : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact_mod_cast hsinα_pos.ne'
  have hsinβC : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]; exact_mod_cast hsinβ_pos.ne'
  have heq := h (10 / (Real.pi : ℂ)) ((1 : ℂ) / 2) ((Real.pi / 2 : ℝ) : ℂ)
    ((Real.pi / 4 : ℝ) : ℂ) ha (by norm_num) (by norm_num) hsinαC hsinβC hcos
  have hlhs : chebyDoubleSeries (10 / (Real.pi : ℂ)) ((1 : ℂ) / 2)
      (Complex.cos ((Real.pi / 2 : ℝ) : ℂ)) (Complex.cos ((Real.pi / 4 : ℝ) : ℂ)) = 0 :=
    chebyDoubleSeries_eq_zero_of_not_nat_succ ha fun N hN ↦ by
      have hre := congrArg Complex.re hN; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hrhs := prodCosClosedForm_eq_chebyClosedForm_of_pos_sin (k := (1 : ℂ) / 2) ha (by norm_num)
    (by norm_num) hsinα_pos hsinβ_pos hcos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hcosα, hcosβ] at hrhs
  have hlt := norm_chebyClosedForm_counterexample_sub_two_lt
  rw [← hrhs, ← heq, hlhs, zero_sub, norm_neg, norm_ofNat] at hlt; norm_num at hlt

private lemma ex55_term_re_pos {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    0 < ((c : ℂ) * Complex.exp (r : ℂ) * Complex.expIntegralE (1 - (1 : ℂ) / 2) (r : ℂ)).re := by
  rw [mul_assoc, exp_mul_expIntegralE_half_ofReal_pos hr, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have herfc := TauCeti.Real.erfc_pos (Real.sqrt r); positivity

/-- Counterexample showing Example 5.5 (`main.tex:437-448`, The Golden Ratio) fails outside
`k ∈ ℤ_{≥ 1}`: at `a = 1 / π`, `k = 1 / 2`, the divergent left-hand side is `0` while the
right-hand side has real part strictly greater than `31 / 16`. -/
theorem not_example_5_5_unrestricted :
    ¬ (∀ a k : ℂ, a ≠ 0 → k ≠ 0 →
      chebyDoubleSeries a k (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ) / 2) =
        1 / k + (1 / (4 * (Real.sqrt 5 : ℂ))) *
          ((4 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((-2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - k) ((-2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) +
            (-1 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - k)
                ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) +
            (1 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - k)
                ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) +
            (-4 + (Real.sqrt 5 : ℂ)) *
              Complex.exp ((2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)) *
              Complex.expIntegralE (1 - k) ((2 + (Real.sqrt 5 : ℂ)) * a * (Real.pi : ℂ)))) := by
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : (1 / (Real.pi : ℂ)) ≠ 0 := one_div_ne_zero hpi
  have heq := h (1 / (Real.pi : ℂ)) ((1 : ℂ) / 2) ha (by norm_num)
  have hlhs :
      chebyDoubleSeries (1 / (Real.pi : ℂ)) ((1 : ℂ) / 2)
        (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ) / 2) = 0 :=
    chebyDoubleSeries_eq_zero_of_not_nat_succ ha fun N hN ↦ by
      have hre := congrArg Complex.re hN; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) N]
  have h2_lt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt_4 : Real.sqrt 5 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set r₁ : ℝ := -2 + Real.sqrt 5; set r₂ : ℝ := 1 / 2 * (-1 + Real.sqrt 5)
  set r₃ : ℝ := 1 / 2 * (1 + Real.sqrt 5); set r₄ : ℝ := 2 + Real.sqrt 5
  have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₃ : 0 < r₃ := by dsimp [r₃]; linarith
  have hr₄ : 4 < r₄ := by dsimp [r₄]; linarith
  have hap : ∀ x : ℂ, x * (1 / (Real.pi : ℂ)) * (Real.pi : ℂ) = x := fun x ↦ by
    rw [mul_assoc, one_div_mul_cancel hpi, mul_one]
  rw [hlhs, hap, hap, hap, hap] at heq
  have hr_cast : (-2 + (Real.sqrt 5 : ℂ) = (r₁ : ℂ)) ∧
      ((1 / 2 : ℂ) * (-1 + (Real.sqrt 5 : ℂ)) = (r₂ : ℂ)) ∧
      ((1 / 2 : ℂ) * (1 + (Real.sqrt 5 : ℂ)) = (r₃ : ℂ)) ∧ (2 + (Real.sqrt 5 : ℂ) = (r₄ : ℂ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [dsimp [r₁]; dsimp [r₂]; dsimp [r₃]; dsimp [r₄]] <;>
      push_cast <;> ring
  have hc_cast : (4 + (Real.sqrt 5 : ℂ) = ((4 + Real.sqrt 5 : ℝ) : ℂ)) ∧
      (-1 + (Real.sqrt 5 : ℂ) = ((-1 + Real.sqrt 5 : ℝ) : ℂ)) ∧
      (1 + (Real.sqrt 5 : ℂ) = ((1 + Real.sqrt 5 : ℝ) : ℂ)) := by
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring
  rw [hr_cast.1, hr_cast.2.1, hr_cast.2.2.1, hr_cast.2.2.2,
    hc_cast.1, hc_cast.2.1, hc_cast.2.2] at heq
  have ht1 := ex55_term_re_pos (c := 4 + Real.sqrt 5) (r := r₁) (by linarith) hr₁
  have ht2 := ex55_term_re_pos (c := -1 + Real.sqrt 5) (r := r₂) (by linarith) hr₂
  have ht3 := ex55_term_re_pos (c := 1 + Real.sqrt 5) (r := r₃) (by linarith) hr₃
  have ht4_re : -(1 / 2 : ℝ) < ((-4 + (Real.sqrt 5 : ℂ)) * Complex.exp (r₄ : ℂ) *
      Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₄ : ℂ)).re := by
    have hc4 : ‖(-4 + (Real.sqrt 5 : ℂ))‖ < 2 := by
      rw [show (-4 + (Real.sqrt 5 : ℂ)) = ((-4 + Real.sqrt 5 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonpos (by linarith)]; linarith
    have he4 := norm_exp_mul_expIntegralE_half_lt (by linarith : 0 < r₄)
    have h14 : 1 / r₄ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hr₄
    have hnorm : ‖(-4 + (Real.sqrt 5 : ℂ)) * Complex.exp (r₄ : ℂ) *
        Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₄ : ℂ)‖ < 1 / 2 := by
      rw [mul_assoc, norm_mul]
      calc ‖(-4 + (Real.sqrt 5 : ℂ))‖ *
            ‖Complex.exp (r₄ : ℂ) * Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₄ : ℂ)‖
          ≤ 2 * ‖Complex.exp (r₄ : ℂ) * Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₄ : ℂ)‖ :=
            mul_le_mul_of_nonneg_right hc4.le (norm_nonneg _)
        _ < 2 * (1 / r₄) := mul_lt_mul_of_pos_left he4 (by norm_num)
        _ < 2 * (1 / 4) := mul_lt_mul_of_pos_left h14 (by norm_num)
        _ = 1 / 2 := by norm_num
    linarith [neg_le_abs ((-4 + (Real.sqrt 5 : ℂ)) * Complex.exp (r₄ : ℂ) *
      Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₄ : ℂ)).re,
      Complex.abs_re_le_norm ((-4 + (Real.sqrt 5 : ℂ)) * Complex.exp (r₄ : ℂ) *
        Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₄ : ℂ))]
  have hre0 := congrArg Complex.re heq
  have h1k : (1 / ((1 : ℂ) / 2)).re = 2 := by norm_num
  have hpref : (1 / (4 * (Real.sqrt 5 : ℂ))) = (((1 / (4 * Real.sqrt 5) : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [Complex.zero_re, Complex.add_re, h1k, hpref, Complex.re_ofReal_mul] at hre0
  simp only [Complex.add_re] at hre0
  set S :=
    (((4 + Real.sqrt 5 : ℝ) : ℂ) * Complex.exp (r₁ : ℂ) *
        Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₁ : ℂ)).re +
      (((-1 + Real.sqrt 5 : ℝ) : ℂ) * Complex.exp (r₂ : ℂ) *
        Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₂ : ℂ)).re +
      (((1 + Real.sqrt 5 : ℝ) : ℂ) * Complex.exp (r₃ : ℂ) *
        Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₃ : ℂ)).re +
      ((-4 + (Real.sqrt 5 : ℂ)) * Complex.exp (r₄ : ℂ) *
        Complex.expIntegralE (1 - (1 : ℂ) / 2) (r₄ : ℂ)).re
  have hS : -(1 / 2 : ℝ) < S := by dsimp [S]; linarith
  have hpref_pos : 0 < 1 / (4 * Real.sqrt 5) := by positivity
  have hpref_lt : 1 / (4 * Real.sqrt 5) < 1 / 8 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
  have hmul : -(1 / 16 : ℝ) < (1 / (4 * Real.sqrt 5)) * S := by nlinarith
  change (0 : ℝ) = 2 + (1 / (4 * Real.sqrt 5)) * S at hre0
  linarith

private lemma im_tricomiIncompleteGamma_one_half_neg_one :
    (Complex.tricomiIncompleteGamma ((1 : ℂ) / 2) (-1)).im = 0 := by
  have hne : ∀ n : ℕ, ((1 : ℂ) / 2) ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have him := Complex.imCLM.hasSum
    (Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast hne (-1))
  have hzero : (fun n : ℕ ↦
      Complex.imCLM ((Complex.Gamma ((1 : ℂ) / 2))⁻¹ *
        ((-(-1 : ℂ)) ^ n / ((n.factorial : ℂ) * ((1 : ℂ) / 2 + (n : ℂ)))))) =
      fun _ : ℕ ↦ (0 : ℝ) := by
    ext n; simp only [Complex.imCLM_apply]
    rw [Complex.Gamma_one_half_eq, ofReal_pos_cpow_half Real.pi_pos]
    have hcast : ((Real.sqrt Real.pi : ℂ))⁻¹ *
          ((-(-1 : ℂ)) ^ n / ((n.factorial : ℂ) * ((1 : ℂ) / 2 + (n : ℂ)))) =
        (((Real.sqrt Real.pi)⁻¹ * (1 / ((n.factorial : ℝ) * (1 / 2 + (n : ℝ)))) : ℝ) : ℂ) := by
      push_cast; norm_num
    rw [hcast, Complex.ofReal_im]
  rw [hzero] at him; exact him.unique hasSum_zero

/-- Counterexample showing Example 6.1 (`main.tex:459-462`) fails outside `k ∈ ℤ_{≥ 1}`:
at `a = 1 / π`, `k = 1 / 2`, the divergent left-hand side is `0` while the right-hand side has
imaginary part `-(5 / 2) * exp (-1) * √π ≠ 0`. -/
theorem not_example_6_1_unrestricted :
    ¬ (∀ a k : ℂ, a ≠ 0 → k ≠ 0 →
      let pi : ℂ := (Real.pi : ℂ);
      ∑' p : ℕ × ℕ,
        ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd 1 1 p.1 p.2) /
          ((a * pi) ^ (p.1 + p.2) *
            Hypergeometric.bilateralPochhammer k (1 - ((p.1 + p.2 : ℕ) : ℤ))) =
        (Complex.exp (-(a + Complex.I * k) * pi) / ((a * pi) ^ k * k)) *
          (k * (1 + k + a * pi) * Complex.incompleteGamma k (-a * pi) +
            Complex.exp (a * pi) *
              (((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (1 + k) * pi ^ k -
                Complex.exp ((a + Complex.I * k) * pi) * k * (1 + k - a * pi) *
                  Complex.incompleteGamma k (a * pi)))) := by
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ha : (1 / (Real.pi : ℂ)) ≠ 0 := one_div_ne_zero hpi
  have hk_not_nat : ∀ N : ℕ, ((1 : ℂ) / 2) ≠ (N : ℂ) + 1 := fun N hN ↦ by
    have hre := congrArg Complex.re hN; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) N]
  have heq := h (1 / (Real.pi : ℂ)) ((1 : ℂ) / 2) ha (by norm_num); dsimp only at heq
  have hlhs_not :
      ¬ Summable fun p : ℕ × ℕ ↦
        ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd 1 1 p.1 p.2) /
          (((1 / (Real.pi : ℂ)) * (Real.pi : ℂ)) ^ (p.1 + p.2) *
            Hypergeometric.bilateralPochhammer ((1 : ℂ) / 2) (1 - ((p.1 + p.2 : ℕ) : ℤ))) := by
    simpa using not_summable_neg_sub_self_of_not_nat_succ ha (le_rfl : (1 : ℝ) ≤ 1) hk_not_nat
  rw [tsum_eq_zero_of_not_summable hlhs_not] at heq
  have hap : (1 / (Real.pi : ℂ)) * (Real.pi : ℂ) = 1 := one_div_mul_cancel hpi
  have hpow_diff : (-(1 / (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) -
      (1 / (Real.pi : ℂ)) ^ ((1 : ℂ) / 2) *
        Complex.exp (Complex.I * ((1 : ℂ) / 2) * (Real.pi : ℂ)) = 0 := by
    have hpos : (0 : ℝ) < 1 / Real.pi := one_div_pos.mpr Real.pi_pos
    have h1 : (1 / (Real.pi : ℂ)) = (((1 / Real.pi : ℝ)) : ℂ) := by push_cast; rfl
    have h2 : (-(1 / (Real.pi : ℂ))) =
        (((1 / Real.pi : ℝ)) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      rw [Complex.exp_pi_mul_I]; push_cast; ring
    rw [h2, ofReal_pos_mul_cpow hpos,
      exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) le_rfl, h1,
      show (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2) =
        Complex.I * ((1 : ℂ) / 2) * (Real.pi : ℂ) by ring, sub_self]
  have hexp_neg :
      Complex.exp (-(1 / (Real.pi : ℂ) + Complex.I * ((1 : ℂ) / 2)) * (Real.pi : ℂ)) =
        -Complex.I * Complex.exp (-1) := by
    rw [show -(1 / (Real.pi : ℂ) + Complex.I * ((1 : ℂ) / 2)) * (Real.pi : ℂ) =
        -1 + (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
      calc _ = -((1 / (Real.pi : ℂ)) * (Real.pi : ℂ)) -
            Complex.I * ((1 : ℂ) / 2) * (Real.pi : ℂ) := by ring
        _ = _ := by rw [hap]; push_cast; ring,
      Complex.exp_add, exp_neg_I_pi_div_two]; ring
  have hexp_pos :
      Complex.exp ((1 / (Real.pi : ℂ) + Complex.I * ((1 : ℂ) / 2)) * (Real.pi : ℂ)) =
        Complex.I * Complex.exp 1 := by
    rw [show (1 / (Real.pi : ℂ) + Complex.I * ((1 : ℂ) / 2)) * (Real.pi : ℂ) =
        1 + (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
      calc _ = (1 / (Real.pi : ℂ)) * (Real.pi : ℂ) +
            Complex.I * ((1 : ℂ) / 2) * (Real.pi : ℂ) := by ring
        _ = _ := by rw [hap]; push_cast; ring,
      Complex.exp_add, exp_I_pi_div_two]; ring
  have hug_neg1 : Complex.incompleteGamma ((1 : ℂ) / 2) (-1) = (Real.sqrt Real.pi : ℂ) *
      (1 - Complex.I * ((Complex.tricomiIncompleteGamma ((1 : ℂ) / 2) (-1)).re : ℂ)) := by
    have hnot : ∀ n : ℕ, ((1 : ℂ) / 2) ≠ -(n : ℂ) := fun n hN ↦ by
      have hre := congrArg Complex.re hN; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.incompleteGamma_of_ne_neg_nat (by norm_num) hnot, Complex.Gamma_one_half_eq,
      ofReal_pos_cpow_half Real.pi_pos]
    have hpow_i : (-1 : ℂ) ^ ((1 : ℂ) / 2) = Complex.I := by
      rw [neg_one_cpow_eq_exp, show (Real.pi : ℂ) * Complex.I * ((1 : ℂ) / 2) =
        (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring, exp_I_pi_div_two]
    have htric : Complex.tricomiIncompleteGamma ((1 : ℂ) / 2) (-1) =
        ((Complex.tricomiIncompleteGamma ((1 : ℂ) / 2) (-1)).re : ℂ) := by
      apply Complex.ext <;> [rfl; simpa using im_tricomiIncompleteGamma_one_half_neg_one]
    conv_lhs => rw [hpow_i, htric]
  have hug_pos1 : Complex.incompleteGamma ((1 : ℂ) / 2) 1 =
      (Real.sqrt Real.pi : ℂ) * (TauCeti.Real.erfc 1 : ℂ) := by
    have h := incompleteGamma_one_half (by simp : ((1 : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = 1)
    rw [one_pow] at h; rw [h, ← Complex.ofReal_one, Complex.erfc_ofReal]
  rw [hap, hpow_diff, hexp_neg, hexp_pos, show -(1 / (Real.pi : ℂ)) * (Real.pi : ℂ) = -1 by
    rw [neg_mul, hap], hug_neg1, hug_pos1] at heq
  set γ : ℝ := (Complex.tricomiIncompleteGamma ((1 : ℂ) / 2) (-1)).re
  set e1 : ℝ := TauCeti.Real.erfc 1
  have him0 := congrArg Complex.im heq
  have hexp_prod : Complex.exp (-1) * Complex.exp 1 = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsimp :
      (-Complex.I * Complex.exp (-1) / (1 ^ ((1 : ℂ) / 2) * ((1 : ℂ) / 2))) *
        ((1 : ℂ) / 2 * (1 + (1 : ℂ) / 2 + 1) *
            ((Real.sqrt Real.pi : ℂ) * (1 - Complex.I * (γ : ℂ))) +
          Complex.exp 1 *
            (0 * (1 + (1 : ℂ) / 2) * (Real.pi : ℂ) ^ ((1 : ℂ) / 2) -
              Complex.I * Complex.exp 1 * ((1 : ℂ) / 2) * (1 + (1 : ℂ) / 2 - 1) *
                ((Real.sqrt Real.pi : ℂ) * (e1 : ℂ)))) =
      (((-(5 / 2 : ℝ) * Real.exp (-1) * Real.sqrt Real.pi : ℝ) : ℂ) * Complex.I) +
        (((-(5 / 2 : ℝ) * Real.exp (-1) * Real.sqrt Real.pi * γ -
          (1 / 2) * Real.exp 1 * Real.sqrt Real.pi * e1 : ℝ) : ℂ)) := by
    have h1 : (1 : ℂ) ^ ((1 : ℂ) / 2) = 1 := Complex.one_cpow _
    have hexp_n1 : Complex.exp (-1) = ((Real.exp (-1) : ℝ) : ℂ) := by push_cast; rfl
    have hexp_p1 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1]
    calc _ = (-(5 / 2 : ℂ) * Complex.exp (-1) * (Real.sqrt Real.pi : ℂ)) * Complex.I +
              Complex.I ^ 2 * (5 / 2 : ℂ) * Complex.exp (-1) * (Real.sqrt Real.pi : ℂ) * (γ : ℂ) +
              Complex.I ^ 2 * (1 / 2 : ℂ) * (Complex.exp (-1) * Complex.exp 1) * Complex.exp 1 *
                (Real.sqrt Real.pi : ℂ) * (e1 : ℂ) := by ring
      _ = _ := by rw [Complex.I_sq, hexp_prod, hexp_n1, hexp_p1]; push_cast; ring
  rw [hsimp] at him0
  simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him0
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  nlinarith

end Papers.arxiv_2210_15485

end
