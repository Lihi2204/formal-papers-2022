/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Oskar Mathiasen,
   "BBP-type formulas -- an elementary approach", arXiv:2208.07696,
   https://arxiv.org/abs/2208.07696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BBPFormula
public import Papers.arxiv_2208_07696.PisotTable

/-!
# BBP-Type Formulas in Pisot Bases (`arXiv:2208.07696v1`, Section 4)

Formalizes Section 4 (lines 375–446) of S. Kristensen and O. Mathiasen, *"BBP-type formulas ---
an elementary approach"* (`arXiv:2208.07696v1`, `main.tex`),
excluding the parameter sensitivity remark at line 447 (formalized in `Algorithm.lean`) and
re-exporting the Table 2 Pisot bases from `Papers.arxiv_2208_07696.PisotTable`.

## Main declarations

* **Golden-ratio `φ` Errata 1–4 disproofs & repairs (L398–424)**:
  `Papers.arxiv_2208_07696.phi_printed_formula1_ne_zero` ..
  `Papers.arxiv_2208_07696.phi_printed_formula4_ne_zero` (with exact nonzero evaluations `_eq`),
  `Papers.arxiv_2208_07696.phi_null_formula1_repaired` ..
  `Papers.arxiv_2208_07696.phi_null_formula4_repaired`,
  and reduced-period formulas `Papers.arxiv_2208_07696.phi_null_formula1_b10`,
  `Papers.arxiv_2208_07696.phi_null_formula2_b30`,
  `Papers.arxiv_2208_07696.phi_null_formula3_b30`.
* **Golden-ratio `π` formula (Erratum 5, L425–429)**:
  `Papers.arxiv_2208_07696.phi_pi_formula_neg`,
  `Papers.arxiv_2208_07696.phi_pi_formula_b30`,
  `Papers.arxiv_2208_07696.phi_pi_formula_b60`,
  `Papers.arxiv_2208_07696.phi_pi_printed_ne`.
* **Pisot base `ψ = √3 + 1` formulas (L431–445)**:
  `Papers.arxiv_2208_07696.psi_eq_table2Root2`, `Papers.arxiv_2208_07696.isPisot_psi`,
  `Papers.arxiv_2208_07696.psi_null_formula`, `Papers.arxiv_2208_07696.psi_pi_formula_2`,
  `Papers.arxiv_2208_07696.psi_pi_formula_5`.
* **Joint intended-domain non-vacuity**:
  `Papers.arxiv_2208_07696.pisot_bases_intended_domain_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 375–446):

* Table 2 (`\label{table:formulas2}`, lines 379–396): via `PisotTable`.
* Golden-ratio null formulas (lines 398–424):
  `phi_printed_formula1_ne_zero` .. `phi_printed_formula4_ne_zero`,
  `phi_null_formula1_repaired` .. `phi_null_formula4_repaired`,
  `phi_null_formula1_b10`, `phi_null_formula2_b30`, `phi_null_formula3_b30`.
* Golden-ratio $\pi$ formula (lines 425–429):
  `phi_pi_formula_neg`, `phi_pi_formula_b30`, `phi_pi_formula_b60`, `phi_pi_printed_ne`.
* Pisot base $\psi = \sqrt{3} + 1$ formulas (lines 431–445):
  `psi_eq_table2Root2`, `isPisot_psi`, `psi_null_formula`, `psi_pi_formula_2`,
  `psi_pi_formula_5`.

## Formalization Notes

1. **Lines 401–402 (Golden-ratio null formula 1)**: The printed sign `-(bbp 18 + bbp 24)` equals
   `-2π/5 ≠ 0` (`phi_printed_formula1_ne_zero`), omitting a closing parenthesis and flipping the
   second sign; the true relation is `bbp 18 - bbp 24 = 0` (`phi_null_formula1_repaired`, reducing
   at period `10` to `phi_null_formula1_b10`).
2. **Lines 407–408 (Golden-ratio null formula 2)**: The printed sign `-(bbp 14 + bbp 26)` equals
   `-π/3 ≠ 0` (`phi_printed_formula2_ne_zero`); the true relation is `bbp 14 - bbp 26 = 0`
   (`phi_null_formula2_repaired`, reducing at period `30` to `phi_null_formula2_b30`).
3. **Lines 413–414 (Golden-ratio null formula 3)**: The printed sign `-(bbp 8 + bbp 28)` equals
   `-π/5 ≠ 0` (`phi_printed_formula3_ne_zero`); the true relation is `bbp 8 - bbp 28 = 0`
   (`phi_null_formula3_repaired`, reducing at period `30` to `phi_null_formula3_b30`).
4. **Lines 420–422 (Golden-ratio null formula 4)**: The printed sign `-(bbp 8 - bbp 9 + bbp 21)`
   equals `-π/5 ≠ 0` (`phi_printed_formula4_ne_zero`); the true relation is
   `bbp 8 + bbp 9 - bbp 21 = 0` (`phi_null_formula4_repaired`).
5. **Line 427 (Golden-ratio $\pi$ formula at odd period $b = 15$)**: Since $b = 15$ is odd, the
   Circle-to-BBP theorem gives the alternating base $-\phi^{15}$ (`phi_pi_formula_neg`), whereas the
   positive-base series `10 * bbp 1 (φ ^ 15) (ctb 15 φ⁻¹ 2)` is strictly unequal to $\pi$
   (`phi_pi_printed_ne`). Positive-base repairs hold at even periods `b = 30` (`phi_pi_formula_b30`)
   and `b = 60` (`phi_pi_formula_b60`).
-/

public section

namespace Papers.arxiv_2208_07696

open scoped Real goldenRatio

/-! ### Golden-Ratio `φ` BBP Null Formulas and `π` Formula -/

section GoldenRatioFormulas

private lemma inv_phi_pos : 0 < φ⁻¹ := inv_pos.mpr Real.goldenRatio_pos

private lemma inv_phi_lt_one : φ⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma inv_phi_pow_gt_one (b : ℕ) (hb : 0 < b) : 1 < φ ^ b :=
  one_lt_pow₀ Real.one_lt_goldenRatio hb.ne'

private lemma inv_phi_eq_phi_sub_one : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

private lemma inv_phi_sq : φ⁻¹ ^ 2 = 1 - φ⁻¹ := by
  have hinv := inv_phi_eq_phi_sub_one
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  nlinarith

private lemma cos_pi_div_five_eq : Real.cos (π / 5) = φ / 2 := by
  rw [Real.cos_pi_div_five]
  ring

private lemma sin_pi_div_ten_eq : Real.sin (π / 10) = φ⁻¹ / 2 := by
  have hang : π / 10 = π / 2 - 2 * (π / 5) := by ring
  rw [hang, Real.sin_pi_div_two_sub, Real.cos_two_mul, cos_pi_div_five_eq]
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hinv := inv_phi_eq_phi_sub_one
  linarith

private lemma cos_two_pi_div_five_eq : Real.cos (2 * π / 5) = φ⁻¹ / 2 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, cos_pi_div_five_eq]
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hinv := inv_phi_eq_phi_sub_one
  linarith

private lemma sin_two_pi_div_five_eq : Real.sin (2 * π / 5) = φ * Real.sin (π / 5) := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.sin_two_mul, cos_pi_div_five_eq]
  ring

private lemma ofReal_add_ofReal_mul_I_re (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma ofReal_add_ofReal_mul_I_im (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma one_add_ofReal_mul_exp_I_eq (r θ : ℝ) :
    1 + (r : ℂ) * Complex.exp (Complex.I * θ) =
      ((1 + r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma re_one_add_ofReal_mul_exp_I (r θ : ℝ) :
    (1 + (r : ℂ) * Complex.exp (Complex.I * θ)).re = 1 + r * Real.cos θ := by
  rw [one_add_ofReal_mul_exp_I_eq, ofReal_add_ofReal_mul_I_re]

private lemma im_one_add_ofReal_mul_exp_I (r θ : ℝ) :
    (1 + (r : ℂ) * Complex.exp (Complex.I * θ)).im = r * Real.sin θ := by
  rw [one_add_ofReal_mul_exp_I_eq, ofReal_add_ofReal_mul_I_im]

private lemma complex_mul_add_I_eq (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I) =
      ((a * c - b * d : ℝ) : ℂ) + ((a * d + b * c : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma complex_mul_conj_add_I_eq (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I) * starRingEnd ℂ ((c : ℂ) + (d : ℂ) * Complex.I) =
      ((a * c + b * d : ℝ) : ℂ) + ((b * c - a * d : ℝ) : ℂ) * Complex.I := by
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma arg_eq_of_cos_im_eq_sin_re {z : ℂ} {θ : ℝ} (hθ : θ ∈ Set.Ioc (-π) π)
    (hcos : 0 < Real.cos θ) (hre : 0 < z.re) (heq : Real.cos θ * z.im = Real.sin θ * z.re) :
    z.arg = θ := by
  let m : ℝ := z.re / Real.cos θ
  have hm_pos : 0 < m := div_pos hre hcos
  have hzre : z.re = m * Real.cos θ := (div_mul_cancel₀ z.re hcos.ne').symm
  have hzim : z.im = m * Real.sin θ := by
    dsimp [m]
    field_simp [hcos.ne']
    linarith
  have hre_im : z = ((m * Real.cos θ : ℝ) : ℂ) + ((m * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [ofReal_add_ofReal_mul_I_re, hzre]
    · rw [ofReal_add_ofReal_mul_I_im, hzim]
  have hz : z = (m : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [hre_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  conv_lhs => rw [hz]
  exact Complex.arg_mul_cos_add_sin_mul_I hm_pos hθ

private lemma phi_circle_re_pos (θ : ℝ) :
    0 < (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * θ)).re := by
  rw [re_one_add_ofReal_mul_exp_I]
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hmul : -φ⁻¹ ≤ φ⁻¹ * Real.cos θ := by nlinarith [inv_phi_pos]
  linarith [inv_phi_lt_one]

private lemma arg_phi_three_pi_div_five :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 5 : ℝ))) = π / 5 := by
  have hcos3 : Real.cos (3 * π / 5) = -(φ⁻¹ / 2) := by
    rw [show 3 * π / 5 = π - 2 * π / 5 by ring, Real.cos_pi_sub, cos_two_pi_div_five_eq]
  have hsin3 : Real.sin (3 * π / 5) = φ * Real.sin (π / 5) := by
    rw [show 3 * π / 5 = π - 2 * π / 5 by ring, Real.sin_pi_sub, sin_two_pi_div_five_eq]
  have hzre : (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 5 : ℝ))).re = φ / 2 := by
    rw [re_one_add_ofReal_mul_exp_I, hcos3,
      show 1 + φ⁻¹ * -(φ⁻¹ / 2) = 1 - φ⁻¹ ^ 2 / 2 by ring, inv_phi_sq]
    have hinv := inv_phi_eq_phi_sub_one
    linarith
  have hzim : (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 5 : ℝ))).im =
      Real.sin (π / 5) := by
    rw [im_one_add_ofReal_mul_exp_I, hsin3, ← mul_assoc,
      inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_mul]
  refine arg_eq_of_cos_im_eq_sin_re ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [cos_pi_div_five_eq]; linarith [Real.goldenRatio_pos])
    (phi_circle_re_pos _) ?_
  rw [hzre, hzim, cos_pi_div_five_eq]
  ring

private lemma arg_phi_four_pi_div_five :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * π / 5 : ℝ))) = π / 5 := by
  have hcos4 : Real.cos (4 * π / 5) = -(φ / 2) := by
    rw [show 4 * π / 5 = π - π / 5 by ring, Real.cos_pi_sub, cos_pi_div_five_eq]
  have hsin4 : Real.sin (4 * π / 5) = Real.sin (π / 5) := by
    rw [show 4 * π / 5 = π - π / 5 by ring, Real.sin_pi_sub]
  have hzre : (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * π / 5 : ℝ))).re = 1 / 2 := by
    rw [re_one_add_ofReal_mul_exp_I, hcos4, mul_neg, mul_div_assoc',
      inv_mul_cancel₀ Real.goldenRatio_ne_zero]
    norm_num
  have hzim : (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * π / 5 : ℝ))).im =
      φ⁻¹ * Real.sin (π / 5) := by
    rw [im_one_add_ofReal_mul_exp_I, hsin4]
  refine arg_eq_of_cos_im_eq_sin_re ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [cos_pi_div_five_eq]; linarith [Real.goldenRatio_pos])
    (phi_circle_re_pos _) ?_
  rw [hzre, hzim, cos_pi_div_five_eq]
  calc
    φ / 2 * (φ⁻¹ * Real.sin (π / 5)) = (φ * φ⁻¹) * (Real.sin (π / 5) * (1 / 2)) := by ring
    _ = Real.sin (π / 5) * (1 / 2) := by
      rw [mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_mul]

private lemma arg_phi_eq_pi_div_six {θ : ℝ} (hsin : Real.sin (θ - π / 6) = φ / 2) :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) = π / 6 := by
  refine arg_eq_of_cos_im_eq_sin_re ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (by rw [Real.cos_pi_div_six]; positivity) (phi_circle_re_pos θ) ?_
  rw [re_one_add_ofReal_mul_exp_I, im_one_add_ofReal_mul_exp_I]
  have hsub := Real.sin_sub θ (π / 6)
  rw [hsin] at hsub
  have hrel : Real.cos (π / 6) * (φ⁻¹ * Real.sin θ) - Real.sin (π / 6) * (1 + φ⁻¹ * Real.cos θ) =
      φ⁻¹ * (Real.sin θ * Real.cos (π / 6) - Real.cos θ * Real.sin (π / 6)) -
        Real.sin (π / 6) := by ring
  rw [← hsub] at hrel
  have hcancel : φ⁻¹ * (φ / 2) = 1 / 2 := by
    rw [mul_div_assoc', inv_mul_cancel₀ Real.goldenRatio_ne_zero]
  rw [Real.sin_pi_div_six] at hrel ⊢
  linarith

private lemma arg_phi_seven_pi_div_fifteen :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (7 * π / 15 : ℝ))) = π / 6 := by
  refine arg_phi_eq_pi_div_six ?_
  rw [show 7 * π / 15 - π / 6 = π / 2 - π / 5 by ring, Real.sin_pi_div_two_sub,
    cos_pi_div_five_eq]

private lemma arg_phi_thirteen_pi_div_fifteen :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (13 * π / 15 : ℝ))) = π / 6 := by
  refine arg_phi_eq_pi_div_six ?_
  rw [show 13 * π / 15 - π / 6 = π / 2 + π / 5 by ring, Real.sin_add, Real.sin_pi_div_two,
    Real.cos_pi_div_two, cos_pi_div_five_eq]
  ring

private lemma arg_phi_eq_pi_div_ten {θ : ℝ} (hsin : Real.sin (θ - π / 10) = 1 / 2) :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) = π / 10 := by
  have hcos_pos : 0 < Real.cos (π / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine arg_eq_of_cos_im_eq_sin_re ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    hcos_pos (phi_circle_re_pos θ) ?_
  rw [re_one_add_ofReal_mul_exp_I, im_one_add_ofReal_mul_exp_I]
  have hsub := Real.sin_sub θ (π / 10)
  rw [hsin] at hsub
  have hrel : Real.cos (π / 10) * (φ⁻¹ * Real.sin θ) -
      Real.sin (π / 10) * (1 + φ⁻¹ * Real.cos θ) =
      φ⁻¹ * (Real.sin θ * Real.cos (π / 10) - Real.cos θ * Real.sin (π / 10)) -
        Real.sin (π / 10) := by ring
  rw [← hsub] at hrel
  rw [sin_pi_div_ten_eq] at hrel ⊢
  linarith

private lemma arg_phi_four_pi_div_fifteen :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (4 * π / 15 : ℝ))) = π / 10 := by
  refine arg_phi_eq_pi_div_ten ?_
  rw [show 4 * π / 15 - π / 10 = π / 6 by ring, Real.sin_pi_div_six]

private lemma arg_phi_fourteen_pi_div_fifteen :
    Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (14 * π / 15 : ℝ))) =
      π / 10 := by
  refine arg_phi_eq_pi_div_ten ?_
  rw [show 14 * π / 15 - π / 10 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]

private lemma bbp_phi_eq_arg_angle {b : ℕ} (hb : 0 < b) (h2 : Even b) (a : ℤ) (θ : ℝ)
    (hθ : (a : ℝ) / (b : ℝ) * (2 * π) = θ) :
    Real.bbp 1 (φ ^ b) (Real.ctb b φ⁻¹ a) =
      Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * θ)) := by
  have h := Real.arg_one_add_mul_exp_I_eq_bbp hb h2 inv_phi_pos inv_phi_lt_one a
  rw [show (1 : ℝ) / φ⁻¹ ^ b = φ ^ b by rw [inv_pow, div_inv_eq_mul, one_mul],
    show Complex.I * (((a : ℤ) : ℝ) / (b : ℕ) * (2 * π)) = Complex.I * (θ : ℂ) by
      rw [← hθ]; push_cast; rfl] at h
  exact h.symm

/-- Exact evaluation of the first printed golden-ratio null formula:
`-(bbp 18 + bbp 24) = -(2 * π / 5)`. -/
theorem phi_printed_formula1_eq :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 18) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 24)) = -(2 * π / 5) := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 18 (3 * π / 5) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 24 (4 * π / 5) (by norm_num; ring),
    arg_phi_three_pi_div_five, arg_phi_four_pi_div_five]
  ring

/-- Disproof of the first printed golden-ratio null formula: `-(bbp 18 + bbp 24) ≠ 0`. -/
theorem phi_printed_formula1_ne_zero :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 18) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 24)) ≠ 0 := by
  rw [phi_printed_formula1_eq]
  have hpi := Real.pi_pos
  linarith

/-- Repaired first golden-ratio null formula at period `60`: `bbp 18 - bbp 24 = 0`. -/
theorem phi_null_formula1_repaired :
    Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 18) -
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 24) = 0 := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 18 (3 * π / 5) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 24 (4 * π / 5) (by norm_num; ring),
    arg_phi_three_pi_div_five, arg_phi_four_pi_div_five, sub_self]

/-- Reduced-period first golden-ratio null formula at period `10`: `bbp 3 - bbp 4 = 0`. -/
theorem phi_null_formula1_b10 :
    Real.bbp 1 (φ ^ 10) (Real.ctb 10 φ⁻¹ 3) -
        Real.bbp 1 (φ ^ 10) (Real.ctb 10 φ⁻¹ 4) = 0 := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨5, rfl⟩ 3 (3 * π / 5) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨5, rfl⟩ 4 (4 * π / 5) (by norm_num; ring),
    arg_phi_three_pi_div_five, arg_phi_four_pi_div_five, sub_self]

/-- Exact evaluation of the second printed golden-ratio null formula:
`-(bbp 14 + bbp 26) = -(π / 3)`. -/
theorem phi_printed_formula2_eq :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 14) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 26)) = -(π / 3) := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 14 (7 * π / 15) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 26 (13 * π / 15) (by norm_num; ring),
    arg_phi_seven_pi_div_fifteen, arg_phi_thirteen_pi_div_fifteen]
  ring

/-- Disproof of the second printed golden-ratio null formula: `-(bbp 14 + bbp 26) ≠ 0`. -/
theorem phi_printed_formula2_ne_zero :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 14) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 26)) ≠ 0 := by
  rw [phi_printed_formula2_eq]
  have hpi := Real.pi_pos
  linarith

/-- Repaired second golden-ratio null formula at period `60`: `bbp 14 - bbp 26 = 0`. -/
theorem phi_null_formula2_repaired :
    Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 14) -
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 26) = 0 := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 14 (7 * π / 15) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 26 (13 * π / 15) (by norm_num; ring),
    arg_phi_seven_pi_div_fifteen, arg_phi_thirteen_pi_div_fifteen, sub_self]

/-- Reduced-period second golden-ratio null formula at period `30`: `bbp 7 - bbp 13 = 0`. -/
theorem phi_null_formula2_b30 :
    Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 7) -
        Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 13) = 0 := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨15, rfl⟩ 7 (7 * π / 15) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨15, rfl⟩ 13 (13 * π / 15) (by norm_num; ring),
    arg_phi_seven_pi_div_fifteen, arg_phi_thirteen_pi_div_fifteen, sub_self]

/-- Exact evaluation of the third printed golden-ratio null formula:
`-(bbp 8 + bbp 28) = -(π / 5)`. -/
theorem phi_printed_formula3_eq :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 28)) = -(π / 5) := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 8 (4 * π / 15) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 28 (14 * π / 15) (by norm_num; ring),
    arg_phi_four_pi_div_fifteen, arg_phi_fourteen_pi_div_fifteen]
  ring

/-- Disproof of the third printed golden-ratio null formula: `-(bbp 8 + bbp 28) ≠ 0`. -/
theorem phi_printed_formula3_ne_zero :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 28)) ≠ 0 := by
  rw [phi_printed_formula3_eq]
  have hpi := Real.pi_pos
  linarith

/-- Repaired third golden-ratio null formula at period `60`: `bbp 8 - bbp 28 = 0`. -/
theorem phi_null_formula3_repaired :
    Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) -
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 28) = 0 := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 8 (4 * π / 15) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 28 (14 * π / 15) (by norm_num; ring),
    arg_phi_four_pi_div_fifteen, arg_phi_fourteen_pi_div_fifteen, sub_self]

/-- Reduced-period third golden-ratio null formula at period `30`: `bbp 4 - bbp 14 = 0`. -/
theorem phi_null_formula3_b30 :
    Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 4) -
        Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 14) = 0 := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨15, rfl⟩ 4 (4 * π / 15) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨15, rfl⟩ 14 (14 * π / 15) (by norm_num; ring),
    arg_phi_four_pi_div_fifteen, arg_phi_fourteen_pi_div_fifteen, sub_self]

private lemma z9_eq :
    1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 10 : ℝ)) =
      ((1 + φ⁻¹ * Real.sin (π / 5) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [one_add_ofReal_mul_exp_I_eq, show (3 * π / 10 : ℝ) = π / 2 - π / 5 by ring,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, cos_pi_div_five_eq,
    mul_div_assoc', inv_mul_cancel₀ Real.goldenRatio_ne_zero]

private lemma z21_eq :
    1 + ((φ⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (7 * π / 10 : ℝ)) =
      ((1 - φ⁻¹ * Real.sin (π / 5) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [one_add_ofReal_mul_exp_I_eq, show (7 * π / 10 : ℝ) = π / 2 + π / 5 by ring,
    Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two, cos_pi_div_five_eq]
  have hre' : 1 + φ⁻¹ * (0 * (φ / 2) - 1 * Real.sin (π / 5)) = 1 - φ⁻¹ * Real.sin (π / 5) := by
    ring
  have him' : φ⁻¹ * (1 * (φ / 2) + 0 * Real.sin (π / 5)) = 1 / 2 := by
    calc φ⁻¹ * (1 * (φ / 2) + 0 * Real.sin (π / 5)) = (φ⁻¹ * φ) / 2 := by ring
      _ = 1 / 2 := by rw [inv_mul_cancel₀ Real.goldenRatio_ne_zero]
  rw [hre', him']

/-- Repaired fourth golden-ratio null formula at period `60`: `bbp 8 + bbp 9 - bbp 21 = 0`. -/
theorem phi_null_formula4_repaired :
    Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 9) -
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 21) = 0 := by
  rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 8 (4 * π / 15) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 9 (3 * π / 10) (by norm_num; ring),
    bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 21 (7 * π / 10) (by norm_num; ring),
    arg_phi_four_pi_div_fifteen, z9_eq, z21_eq]
  let z9 : ℂ := ((1 + φ⁻¹ * Real.sin (π / 5) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  let z21 : ℂ := ((1 - φ⁻¹ * Real.sin (π / 5) : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
  change π / 10 + z9.arg - z21.arg = 0
  have hsin_pos5 : 0 < Real.sin (π / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_le5 : Real.sin (π / 5) ≤ 1 := Real.sin_le_one _
  have hz9_re : 0 < z9.re := by
    dsimp [z9]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    nlinarith [inv_phi_pos]
  have hz21_re : 0 < z21.re := by
    dsimp [z21]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    nlinarith [inv_phi_pos, inv_phi_lt_one]
  have hz9_ne : z9 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz9_re; exact lt_irrefl 0 hz9_re
  have hz21_ne : z21 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz21_re; exact lt_irrefl 0 hz21_re
  have hconj_arg : (starRingEnd ℂ z21).arg = -z21.arg := by
    rw [Complex.arg_conj]
    have hlt : z21.arg < π := Complex.arg_lt_pi_iff.mpr (Or.inl hz21_re.le)
    simp [hlt.ne]
  have hexp_arg : (Complex.exp ((π / 10 : ℝ) * Complex.I)).arg = π / 10 := by
    rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let c : Fin 3 → ℂ := ![Complex.exp ((π / 10 : ℝ) * Complex.I), z9, starRingEnd ℂ z21]
  let w : Fin 3 → ℤ := ![1, 1, 1]
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact Complex.exp_ne_zero _
    · exact hz9_ne
    · exact (map_ne_zero _).mpr hz21_ne
  have hsin_double : Real.sin (π / 5) = φ⁻¹ * Real.cos (π / 10) := by
    rw [show π / 5 = 2 * (π / 10) by ring, Real.sin_two_mul, sin_pi_div_ten_eq]
    ring
  have hsin_sq : Real.sin (π / 5) ^ 2 = (3 - φ) / 4 := by
    have h1 := Real.sin_sq_add_cos_sq (π / 5)
    rw [cos_pi_div_five_eq] at h1
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    linarith
  have hcos_sq : Real.cos (π / 10) ^ 2 = (2 + φ) / 4 := by
    have h1 := Real.sin_sq_add_cos_sq (π / 10)
    rw [sin_pi_div_ten_eq] at h1
    have hsq_inv := inv_phi_sq
    have hpow2 : (φ⁻¹ / 2) ^ 2 = (1 - φ⁻¹) / 4 := by rw [div_pow, hsq_inv]; norm_num
    have hinv := inv_phi_eq_phi_sub_one
    linarith
  have hP_eq : z9 * starRingEnd ℂ z21 =
      (((2 * φ - 1) / 2 : ℝ) : ℂ) + ((-(φ⁻¹ * Real.sin (π / 5)) : ℝ) : ℂ) * Complex.I := by
    dsimp [z9, z21]
    rw [complex_mul_conj_add_I_eq]
    congr 2
    · have hsub : (1 + φ⁻¹ * Real.sin (π / 5)) * (1 - φ⁻¹ * Real.sin (π / 5)) + 1 / 2 * (1 / 2) =
          5 / 4 - φ⁻¹ ^ 2 * Real.sin (π / 5) ^ 2 := by ring
      have hsq : φ⁻¹ ^ 2 * Real.sin (π / 5) ^ 2 = (1 - φ⁻¹) * ((3 - φ) / 4) := by
        rw [inv_phi_sq, hsin_sq]
      have hinv := inv_phi_eq_phi_sub_one
      have hsq2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
      nlinarith
    · congr 1
      ring
  have hprod_eq : ∏ i : Fin 3, c i ^ (w i) =
      (((Real.cos (π / 10) * ((2 * φ - 1) / 2) -
          Real.sin (π / 10) * -(φ⁻¹ * Real.sin (π / 5)) : ℝ) : ℂ) +
        ((Real.cos (π / 10) * -(φ⁻¹ * Real.sin (π / 5)) +
          Real.sin (π / 10) * ((2 * φ - 1) / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [Fin.prod_univ_three]
    change Complex.exp ((π / 10 : ℝ) * Complex.I) ^ (1 : ℤ) * z9 ^ (1 : ℤ) *
        (starRingEnd ℂ z21) ^ (1 : ℤ) = _
    rw [zpow_one, zpow_one, zpow_one, mul_assoc, hP_eq, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, complex_mul_add_I_eq]
  have him : (∏ i : Fin 3, c i ^ (w i)).im = 0 := by
    rw [hprod_eq, ofReal_add_ofReal_mul_I_im, hsin_double,
      show Real.cos (π / 10) * -(φ⁻¹ * (φ⁻¹ * Real.cos (π / 10))) +
        Real.sin (π / 10) * ((2 * φ - 1) / 2) =
        -(φ⁻¹ ^ 2 * Real.cos (π / 10) ^ 2) + Real.sin (π / 10) * ((2 * φ - 1) / 2) by ring,
      hcos_sq, sin_pi_div_ten_eq, inv_phi_sq]
    have hinv := inv_phi_eq_phi_sub_one
    have hsq2 : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    nlinarith
  have hre : 0 < (∏ i : Fin 3, c i ^ (w i)).re := by
    rw [hprod_eq, ofReal_add_ofReal_mul_I_re]
    have hcos_pos : 0 < Real.cos (π / 10) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin10_pos : 0 < Real.sin (π / 10) := by rw [sin_pi_div_ten_eq]; positivity
    have hphi_pos : 0 < (2 * φ - 1) / 2 := by linarith [Real.one_lt_goldenRatio]
    have hterm1 : 0 < Real.cos (π / 10) * ((2 * φ - 1) / 2) := mul_pos hcos_pos hphi_pos
    have hterm2 : 0 ≤ Real.sin (π / 10) * (φ⁻¹ * Real.sin (π / 5)) :=
      mul_nonneg hsin10_pos.le (mul_nonneg inv_phi_pos.le hsin_pos5.le)
    linarith
  have hsum_eq : ∑ i : Fin 3, (w i : ℝ) * (c i).arg = π / 10 + z9.arg - z21.arg := by
    rw [Fin.sum_univ_three]
    change ((1 : ℤ) : ℝ) * (Complex.exp ((π / 10 : ℝ) * Complex.I)).arg +
      ((1 : ℤ) : ℝ) * z9.arg + ((1 : ℤ) : ℝ) * (starRingEnd ℂ z21).arg =
      π / 10 + z9.arg - z21.arg
    rw [hexp_arg, hconj_arg]
    norm_num
    ring
  have hbound : |∑ i : Fin 3, (w i : ℝ) * (c i).arg| < 2 * π := by
    rw [hsum_eq]
    have h9 : |z9.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz9_re)
    have h21 : |z21.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz21_re)
    rw [abs_lt] at h9 h21 ⊢
    constructor <;> linarith [Real.pi_pos]
  have hzero := Real.sum_mul_arg_eq_zero_of_prod_re_pos hc w him hre hbound
  linarith [hsum_eq]

/-- Exact evaluation of the fourth printed golden-ratio null formula:
`-(bbp 8 - bbp 9 + bbp 21) = -(π / 5)`. -/
theorem phi_printed_formula4_eq :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) -
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 9) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 21)) = -(π / 5) := by
  have h8 : Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) = π / 10 := by
    rw [bbp_phi_eq_arg_angle (by norm_num) ⟨30, rfl⟩ 8 (4 * π / 15) (by norm_num; ring),
      arg_phi_four_pi_div_fifteen]
  have hnull := phi_null_formula4_repaired
  linarith

/-- Disproof of the fourth printed golden-ratio null formula:
`-(bbp 8 - bbp 9 + bbp 21) ≠ 0`. -/
theorem phi_printed_formula4_ne_zero :
    -(Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) -
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 9) +
        Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 21)) ≠ 0 := by
  rw [phi_printed_formula4_eq]
  have hpi := Real.pi_pos
  linarith

/-- Signed-base golden-ratio `π` formula at odd period `b = 15`:
`π = 10 * Real.bbp 1 (-(φ ^ 15)) (Real.ctb 15 φ⁻¹ 2)`. -/
theorem phi_pi_formula_neg :
    π = 10 * Real.bbp 1 (-(φ ^ 15)) (Real.ctb 15 φ⁻¹ 2) := by
  have h := Real.arg_one_add_mul_exp_I_eq_bbp_signed (b := 15) (by norm_num)
    inv_phi_pos.ne' (abs_lt.mpr ⟨by linarith [inv_phi_pos], inv_phi_lt_one⟩) 2
  rw [show (-1 : ℝ) ^ 15 / φ⁻¹ ^ 15 = -(φ ^ 15) by
    rw [show (-1 : ℝ) ^ 15 = -1 by norm_num, inv_pow, neg_div, div_inv_eq_mul, one_mul]] at h
  have harg : Complex.arg (1 + ((φ⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((2 : ℤ) : ℝ) / (15 : ℕ) * (2 * π)))) = π / 10 := by
    rw [show Complex.I * (((2 : ℤ) : ℝ) / (15 : ℕ) * (2 * π)) =
        Complex.I * ((4 * π / 15 : ℝ) : ℂ) by push_cast; ring]
    exact arg_phi_four_pi_div_fifteen
  rw [harg] at h
  linarith

/-- Positive-base golden-ratio `π` formula at period `b = 30`:
`π = 10 * Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 4)`. -/
theorem phi_pi_formula_b30 :
    π = 10 * Real.bbp 1 (φ ^ 30) (Real.ctb 30 φ⁻¹ 4) := by
  have h := bbp_phi_eq_arg_angle (b := 30) (by norm_num) ⟨15, rfl⟩ 4 (4 * π / 15)
    (by norm_num; ring)
  rw [arg_phi_four_pi_div_fifteen] at h
  linarith

/-- Positive-base golden-ratio `π` formula at period `b = 60`:
`π = 10 * Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8)`. -/
theorem phi_pi_formula_b60 :
    π = 10 * Real.bbp 1 (φ ^ 60) (Real.ctb 60 φ⁻¹ 8) := by
  have h8 := bbp_phi_eq_arg_angle (b := 60) (by norm_num) ⟨30, rfl⟩ 8 (4 * π / 15)
    (by norm_num; ring)
  rw [arg_phi_four_pi_div_fifteen] at h8
  linarith

private noncomputable def phiCtb15Term (j : ℕ) : ℝ :=
  if h : j < 15 then Real.ctb 15 φ⁻¹ 2 ⟨j, h⟩ / (15 + (j + 1 : ℕ)) else 0

private lemma phiCtb15Term_eq (k : Fin 15) :
    phiCtb15Term k.1 = φ⁻¹ ^ (k.1 + 1) * (-1 : ℝ) ^ k.1 *
      Real.sin (((k.1 : ℝ) + 1) * (4 * π / 15)) / (15 + (k.1 + 1 : ℕ)) := by
  simp only [phiCtb15Term, k.isLt, dite_true, Real.ctb_apply]
  have hang : ((k.1 : ℝ) + 1) * (((2 : ℤ) : ℝ) / (15 : ℕ) * (2 * π)) =
      ((k.1 : ℝ) + 1) * (4 * π / 15) := by
    push_cast
    ring
  rw [hang]

private lemma phi_ctb15_tail_abs_le :
    |∑ j ∈ Finset.Ico 6 15, phiCtb15Term j| ≤ φ⁻¹ ^ 5 / 22 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.Ico 6 15, |phiCtb15Term j| ≤ φ⁻¹ ^ (j + 1) / 22 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    simp only [phiCtb15Term, hj.2, dite_true, Real.ctb_apply]
    rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos inv_phi_pos, abs_of_pos (by positivity : (0 : ℝ) < 15 + (j + 1 : ℕ))]
    have h1 : φ⁻¹ ^ (j + 1) * |Real.sin (((j : ℝ) + 1) * (((2 : ℤ) : ℝ) / 15 * (2 * π)))| ≤
        φ⁻¹ ^ (j + 1) := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg inv_phi_pos.le _)
    have h22 : (22 : ℝ) ≤ 15 + (j + 1 : ℕ) := by exact_mod_cast (by omega : 22 ≤ 15 + (j + 1))
    calc φ⁻¹ ^ (j + 1) * |Real.sin (((j : ℝ) + 1) * (((2 : ℤ) : ℝ) / 15 * (2 * π)))| /
          (15 + (j + 1 : ℕ))
        ≤ φ⁻¹ ^ (j + 1) / (15 + (j + 1 : ℕ)) :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ φ⁻¹ ^ (j + 1) / 22 :=
          div_le_div_of_nonneg_left (pow_nonneg inv_phi_pos.le _) (by norm_num) h22
  have hgeo : ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1) ≤ φ⁻¹ ^ 5 := by
    have htele : (1 - φ⁻¹) * ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1) = φ⁻¹ ^ 7 - φ⁻¹ ^ 16 := by
      have hsum_eq : ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1) =
          ∑ k ∈ Finset.range 9, φ⁻¹ ^ (k + 7) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring_nf
      rw [hsum_eq, Finset.mul_sum]
      have hterm_eq : ∀ k : ℕ, (1 - φ⁻¹) * φ⁻¹ ^ (k + 7) = φ⁻¹ ^ (k + 7) - φ⁻¹ ^ (k + 8) :=
        fun k ↦ by
          rw [sub_mul, one_mul, mul_comm φ⁻¹ _, ← pow_succ, show (k + 7) + 1 = k + 8 by omega]
      simp_rw [hterm_eq]
      rw [Finset.sum_range_sub' (fun k ↦ φ⁻¹ ^ (k + 7)) 9]
    have hpos_den : 0 < 1 - φ⁻¹ := by linarith [inv_phi_lt_one]
    have hlt : (1 - φ⁻¹) * ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1) ≤ φ⁻¹ ^ 7 := by
      linarith [pow_nonneg inv_phi_pos.le 16]
    have hlt2 : φ⁻¹ ^ 2 * ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1) ≤ φ⁻¹ ^ 2 * φ⁻¹ ^ 5 := by
      calc φ⁻¹ ^ 2 * ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1)
          = (1 - φ⁻¹) * ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1) := by rw [inv_phi_sq]
        _ ≤ φ⁻¹ ^ 7 := hlt
        _ = φ⁻¹ ^ 2 * φ⁻¹ ^ 5 := by ring
    exact le_of_mul_le_mul_left hlt2 (pow_pos inv_phi_pos 2)
  calc ∑ j ∈ Finset.Ico 6 15, |phiCtb15Term j|
      ≤ ∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1) / 22 := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.Ico 6 15, φ⁻¹ ^ (j + 1)) / 22 := (Finset.sum_div _ _ _).symm
    _ ≤ φ⁻¹ ^ 5 / 22 := div_le_div_of_nonneg_right hgeo (by norm_num)

private lemma phi_ctb15_sum_one_pos :
    0.002 < ∑ j : Fin 15, Real.ctb 15 φ⁻¹ 2 j / (((1 : ℕ) : ℝ) * 15 + (j.1 + 1 : ℕ)) := by
  have hsplit : ∑ j : Fin 15, Real.ctb 15 φ⁻¹ 2 j / (((1 : ℕ) : ℝ) * 15 + (j.1 + 1 : ℕ)) =
      ∑ j ∈ Finset.range 15, phiCtb15Term j := by
    rw [← Fin.sum_univ_eq_sum_range phiCtb15Term 15]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [phiCtb15Term, j.isLt]
  have hsplit6 : ∑ j ∈ Finset.range 15, phiCtb15Term j =
      (∑ j ∈ Finset.range 6, phiCtb15Term j) + (∑ j ∈ Finset.Ico 6 15, phiCtb15Term j) := by
    rw [← Finset.sum_range_add_sum_Ico phiCtb15Term (by norm_num : 6 ≤ 15)]
  rw [hsplit, hsplit6]
  have hr_bounds : 0.618033 < φ⁻¹ ∧ φ⁻¹ < 0.618034 := by
    obtain ⟨hlo, hhi⟩ := table2Root1_bounds
    rw [table2Root1_def] at hlo hhi
    rw [inv_phi_eq_phi_sub_one]
    exact ⟨by linarith, by linarith⟩
  have hpow5 : φ⁻¹ ^ 5 < 0.0902 := by
    have hlt5 : φ⁻¹ ^ 5 < (0.618034 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hr_bounds.2 inv_phi_pos.le (by norm_num)
    have hnum5 : (0.618034 : ℝ) ^ 5 < 0.0902 := by norm_num
    linarith
  have hA0 : 0.027 < phiCtb15Term 0 := by
    have hs2 : 1.414 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsin : √2 / 2 < Real.sin (4 * π / 15) := by
      rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hf0 : phiCtb15Term 0 = φ⁻¹ * Real.sin (4 * π / 15) / 16 := by
      have h := phiCtb15Term_eq 0
      rw [show (0 : Fin 15).1 = 0 from rfl, zero_add, pow_one, pow_zero, mul_one,
        Nat.cast_zero, zero_add, one_mul, show (15 : ℝ) + ((1 : ℕ) : ℝ) = 16 by norm_num] at h
      exact h
    rw [hf0]
    nlinarith [hr_bounds.1]
  have hA1 : -0.0225 < phiCtb15Term 1 := by
    have hf1 : phiCtb15Term 1 = -(φ⁻¹ ^ 2 * Real.sin (8 * π / 15)) / 17 := by
      have h := phiCtb15Term_eq 1
      rw [show (1 : Fin 15).1 = 1 from rfl, pow_one, Nat.cast_one,
        show ((1 : ℝ) + 1) * (4 * π / 15) = 8 * π / 15 by ring,
        show (15 : ℝ) + ((1 + 1 : ℕ) : ℝ) = 17 by norm_num] at h
      rw [h]; ring
    have hsin : |Real.sin (8 * π / 15)| ≤ 1 := Real.abs_sin_le_one _
    have hsq : φ⁻¹ ^ 2 < 0.382 := by rw [inv_phi_sq]; linarith [hr_bounds.1]
    have habs : |phiCtb15Term 1| ≤ 0.382 / 17 := by
      rw [hf1, abs_div, abs_neg, abs_mul, abs_of_pos (pow_pos inv_phi_pos 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 17)]
      have hmul : φ⁻¹ ^ 2 * |Real.sin (8 * π / 15)| ≤ 0.382 * 1 :=
        mul_le_mul hsq.le hsin (abs_nonneg _) (by positivity)
      linarith
    linarith [(abs_le.mp habs).1]
  have hA2 : 0.0065 < phiCtb15Term 2 := by
    have hsin : 1 / 2 < Real.sin (12 * π / 15) := by
      rw [show 12 * π / 15 = π - π / 5 by ring, Real.sin_pi_sub, ← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
    have hf2 : phiCtb15Term 2 = φ⁻¹ ^ 3 * Real.sin (12 * π / 15) / 18 := by
      have h := phiCtb15Term_eq 2
      rw [show (2 : Fin 15).1 = 2 from rfl, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one,
        Nat.cast_ofNat, show ((2 : ℝ) + 1) * (4 * π / 15) = 12 * π / 15 by ring,
        show (15 : ℝ) + ((2 + 1 : ℕ) : ℝ) = 18 by norm_num] at h
      exact h
    have hc2 : (0.618033 : ℝ) ^ 3 < φ⁻¹ ^ 3 :=
      pow_lt_pow_left₀ hr_bounds.1 (by norm_num) (by norm_num)
    have hc1 : (0.236 : ℝ) < (0.618033 : ℝ) ^ 3 := by norm_num
    have hcube : 0.236 < φ⁻¹ ^ 3 := hc1.trans hc2
    rw [hf2]
    nlinarith
  have hA3 : 0 < phiCtb15Term 3 := by
    have hsin : Real.sin (16 * π / 15) < 0 := by
      rw [show 16 * π / 15 = π + π / 15 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi]
      have hpos := Real.sin_pos_of_pos_of_lt_pi
        (by linarith [Real.pi_pos] : 0 < π / 15) (by linarith [Real.pi_pos])
      linarith
    have hf3 : phiCtb15Term 3 = -(φ⁻¹ ^ 4 * Real.sin (16 * π / 15)) / 19 := by
      have h := phiCtb15Term_eq 3
      rw [show (3 : Fin 15).1 = 3 from rfl, show (-1 : ℝ) ^ 3 = -1 by norm_num,
        Nat.cast_ofNat, show ((3 : ℝ) + 1) * (4 * π / 15) = 16 * π / 15 by ring,
        show (15 : ℝ) + ((3 + 1 : ℕ) : ℝ) = 19 by norm_num] at h
      rw [h]; ring
    rw [hf3]
    have hpow4 : 0 < φ⁻¹ ^ 4 := pow_pos inv_phi_pos 4
    nlinarith
  have hA4 : -0.0046 < phiCtb15Term 4 := by
    have hf4 : phiCtb15Term 4 = φ⁻¹ ^ 5 * Real.sin (20 * π / 15) / 20 := by
      have h := phiCtb15Term_eq 4
      rw [show (4 : Fin 15).1 = 4 from rfl, show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one,
        Nat.cast_ofNat, show ((4 : ℝ) + 1) * (4 * π / 15) = 20 * π / 15 by ring,
        show (15 : ℝ) + ((4 + 1 : ℕ) : ℝ) = 20 by norm_num] at h
      exact h
    have hsin : |Real.sin (20 * π / 15)| ≤ 1 := Real.abs_sin_le_one _
    have habs : |phiCtb15Term 4| ≤ 0.0902 / 20 := by
      rw [hf4, abs_div, abs_mul, abs_of_pos (pow_pos inv_phi_pos 5),
        abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      have hmul : φ⁻¹ ^ 5 * |Real.sin (20 * π / 15)| ≤ 0.0902 * 1 :=
        mul_le_mul hpow5.le hsin (abs_nonneg _) (by positivity)
      linarith
    linarith [(abs_le.mp habs).1]
  have hA5 : 0 < phiCtb15Term 5 := by
    have hsin : Real.sin (24 * π / 15) < 0 := by
      rw [show 24 * π / 15 = π + 3 * π / 5 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi]
      have hpos := Real.sin_pos_of_pos_of_lt_pi
        (by linarith [Real.pi_pos] : 0 < 3 * π / 5) (by linarith [Real.pi_pos])
      linarith
    have hf5 : phiCtb15Term 5 = -(φ⁻¹ ^ 6 * Real.sin (24 * π / 15)) / 21 := by
      have h := phiCtb15Term_eq 5
      rw [show (5 : Fin 15).1 = 5 from rfl, show (-1 : ℝ) ^ 5 = -1 by norm_num,
        Nat.cast_ofNat, show ((5 : ℝ) + 1) * (4 * π / 15) = 24 * π / 15 by ring,
        show (15 : ℝ) + ((5 + 1 : ℕ) : ℝ) = 21 by norm_num] at h
      rw [h]; ring
    rw [hf5]
    have hpow6 : 0 < φ⁻¹ ^ 6 := pow_pos inv_phi_pos 6
    nlinarith
  have hhead : 0.0064 < ∑ j ∈ Finset.range 6, phiCtb15Term j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    linarith
  have htail_ge : -0.0041 < ∑ j ∈ Finset.Ico 6 15, phiCtb15Term j := by
    linarith [(abs_le.mp phi_ctb15_tail_abs_le).1]
  linarith

private lemma phi_ctb15_sum_abs_le : ∑ j : Fin 15, |Real.ctb 15 φ⁻¹ 2 j| ≤ 2 := by
  have hle : ∑ j : Fin 15, |Real.ctb 15 φ⁻¹ 2 j| ≤ ∑ j : Fin 15, φ⁻¹ ^ (j.1 + 1) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.ctb_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos inv_phi_pos]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
      (pow_nonneg inv_phi_pos.le _)
  have hgeo : ∑ j : Fin 15, φ⁻¹ ^ (j.1 + 1) ≤ φ := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ φ⁻¹ ^ (k + 1))]
    have htele : (1 - φ⁻¹) * ∑ k ∈ Finset.range 15, φ⁻¹ ^ (k + 1) = φ⁻¹ - φ⁻¹ ^ 16 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : ℕ, (1 - φ⁻¹) * φ⁻¹ ^ (k + 1) = φ⁻¹ ^ (k + 1) - φ⁻¹ ^ (k + 2) :=
        fun k ↦ by
          rw [sub_mul, one_mul, mul_comm φ⁻¹ _, ← pow_succ, show (k + 1) + 1 = k + 2 by omega]
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun k ↦ φ⁻¹ ^ (k + 1)) 15]
      ring
    have hlt : (1 - φ⁻¹) * ∑ k ∈ Finset.range 15, φ⁻¹ ^ (k + 1) ≤ φ⁻¹ := by
      linarith [pow_nonneg inv_phi_pos.le 16]
    have hphi_eq : φ⁻¹ = φ⁻¹ ^ 2 * φ := by
      have hinv := inv_phi_eq_phi_sub_one
      have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
      nlinarith [inv_phi_sq]
    have hlt2 : φ⁻¹ ^ 2 * ∑ k ∈ Finset.range 15, φ⁻¹ ^ (k + 1) ≤ φ⁻¹ ^ 2 * φ := by
      calc φ⁻¹ ^ 2 * ∑ k ∈ Finset.range 15, φ⁻¹ ^ (k + 1)
          = (1 - φ⁻¹) * ∑ k ∈ Finset.range 15, φ⁻¹ ^ (k + 1) := by rw [inv_phi_sq]
        _ ≤ φ⁻¹ := hlt
        _ = φ⁻¹ ^ 2 * φ := hphi_eq
    exact le_of_mul_le_mul_left hlt2 (pow_pos inv_phi_pos 2)
  exact hle.trans (hgeo.trans Real.goldenRatio_lt_two.le)

/-- Disproof of the positive-base golden-ratio `π` formula at odd period `b = 15`:
`π ≠ 10 * Real.bbp 1 (φ ^ 15) (Real.ctb 15 φ⁻¹ 2)`. -/
theorem phi_pi_printed_ne :
    π ≠ 10 * Real.bbp 1 (φ ^ 15) (Real.ctb 15 φ⁻¹ 2) := by
  rw [phi_pi_formula_neg]
  intro h
  have heq : Real.bbp 1 (-(φ ^ 15)) (Real.ctb 15 φ⁻¹ 2) =
      Real.bbp 1 (φ ^ 15) (Real.ctb 15 φ⁻¹ 2) := by linarith
  let A : Fin 15 → ℝ := Real.ctb 15 φ⁻¹ 2
  let S : ℕ → ℝ := fun k ↦ ∑ j : Fin 15, A j / ((k : ℝ) * 15 + (j.1 + 1 : ℕ))
  have hb_pos : 1 < |φ ^ 15| := by
    rw [abs_of_pos (pow_pos Real.goldenRatio_pos 15)]
    exact inv_phi_pow_gt_one 15 (by norm_num)
  have hb_neg : 1 < |-(φ ^ 15)| := by simpa [abs_neg] using hb_pos
  have hsum_pos : Summable (fun k : ℕ ↦ ((φ ^ 15) ^ k)⁻¹ * S k) := by
    simpa [S] using Real.summable_bbp 1 (b := φ ^ 15) hb_pos A
  have hsum_neg : Summable (fun k : ℕ ↦ ((-(φ ^ 15)) ^ k)⁻¹ * S k) := by
    simpa [S] using Real.summable_bbp 1 (b := -(φ ^ 15)) hb_neg A
  let D : ℕ → ℝ := fun k ↦ (((φ ^ 15) ^ k)⁻¹ - ((-(φ ^ 15)) ^ k)⁻¹) * S k
  have hsum_D : Summable D := (hsum_pos.sub hsum_neg).congr fun k ↦ by dsimp [D]; ring
  have hD_zero : ∑' k : ℕ, D k = 0 := by
    have h1 : Real.bbp 1 (φ ^ 15) A - Real.bbp 1 (-(φ ^ 15)) A = 0 := by linarith
    rw [Real.bbp_def, Real.bbp_def] at h1
    simp only [Nat.cast_ofNat, pow_one] at h1
    rw [← hsum_pos.tsum_sub hsum_neg] at h1
    simpa [D, sub_mul] using h1
  have hsplit := hsum_D.tsum_eq_zero_add
  have hsplit2 := ((summable_nat_add_iff 1).mpr hsum_D).tsum_eq_zero_add
  have hD0 : D 0 = 0 := by simp [D]
  have hD1 : D 1 = 2 * (φ ^ 15)⁻¹ * S 1 := by
    simp only [D, pow_one, inv_neg]; ring
  have hS1 : 0.002 < S 1 := by simpa [S, A] using phi_ctb15_sum_one_pos
  have hD1_gt : 0.004 / φ ^ 15 < D 1 := by
    rw [hD1]
    have hphi15 : 0 < φ ^ 15 := pow_pos Real.goldenRatio_pos 15
    calc 0.004 / φ ^ 15 = 2 * (φ ^ 15)⁻¹ * 0.002 := by ring
      _ < 2 * (φ ^ 15)⁻¹ * S 1 := by gcongr
  have hsumA_le : ∑ j : Fin 15, |A j| ≤ 2 := phi_ctb15_sum_abs_le
  have hSk_bound : ∀ k : ℕ, 2 ≤ k → |S k| ≤ 1 / 15 := fun k hk ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 15)),
        |A j / ((k : ℝ) * 15 + (j.1 + 1 : ℕ))| ≤ |A j| / 30 := fun j _ ↦ by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) * 15 + (j.1 + 1 : ℕ))]
      have h30 : (30 : ℝ) ≤ (k : ℝ) * 15 + (j.1 + 1 : ℕ) := by
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        have hj1 : (1 : ℝ) ≤ (j.1 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j.1
        linarith
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h30
    calc ∑ j : Fin 15, |A j / ((k : ℝ) * 15 + (j.1 + 1 : ℕ))|
        ≤ ∑ j : Fin 15, |A j| / 30 := Finset.sum_le_sum hterm
      _ = (∑ j : Fin 15, |A j|) / 30 := (Finset.sum_div _ _ _).symm
      _ ≤ 2 / 30 := div_le_div_of_nonneg_right hsumA_le (by norm_num)
      _ = 1 / 15 := by norm_num
  have hD_tail_le : ∀ m : ℕ, |D (m + 2)| ≤ (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ (m + 2) := fun m ↦ by
    dsimp [D]
    rw [abs_mul]
    have hcoeff : |((φ ^ 15) ^ (m + 2))⁻¹ - ((-(φ ^ 15)) ^ (m + 2))⁻¹| ≤
        2 * ((φ ^ 15)⁻¹) ^ (m + 2) := by
      have h1 : |((φ ^ 15) ^ (m + 2))⁻¹| = ((φ ^ 15)⁻¹) ^ (m + 2) := by
        rw [abs_inv, abs_pow, abs_of_pos (pow_pos Real.goldenRatio_pos 15), inv_pow]
      have h2 : |((-(φ ^ 15)) ^ (m + 2))⁻¹| = ((φ ^ 15)⁻¹) ^ (m + 2) := by
        rw [abs_inv, abs_pow, abs_neg, abs_of_pos (pow_pos Real.goldenRatio_pos 15), inv_pow]
      linarith [abs_sub ((φ ^ 15) ^ (m + 2))⁻¹ ((-(φ ^ 15)) ^ (m + 2))⁻¹]
    calc |((φ ^ 15) ^ (m + 2))⁻¹ - ((-(φ ^ 15)) ^ (m + 2))⁻¹| * |S (m + 2)|
        ≤ (2 * ((φ ^ 15)⁻¹) ^ (m + 2)) * (1 / 15) :=
          mul_le_mul hcoeff (hSk_bound (m + 2) (by omega)) (abs_nonneg _) (by positivity)
      _ = (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ (m + 2) := by ring
  have hphi_lo : 1.6 < φ := by
    obtain ⟨h1, _⟩ := table2Root1_bounds
    rw [table2Root1_def] at h1
    linarith
  have hphi15_gt : 1000 < φ ^ 15 := by
    have hpow : (1.6 : ℝ) ^ 15 < φ ^ 15 := pow_lt_pow_left₀ hphi_lo (by norm_num) (by norm_num)
    have hnum : (1000 : ℝ) < (1.6 : ℝ) ^ 15 := by norm_num
    linarith
  have hr15_lt : (φ ^ 15)⁻¹ < 1 / 1000 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hphi15_gt
  have hgeom_sum : Summable (fun m : ℕ ↦ (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ (m + 2)) := by
    have hs := summable_geometric_of_lt_one (inv_nonneg.mpr (pow_nonneg Real.goldenRatio_pos.le 15))
      (hr15_lt.trans (by norm_num))
    exact ((hs.mul_left (((φ ^ 15)⁻¹) ^ 2)).mul_left (2 / 15 : ℝ)).congr fun m ↦ by
      rw [pow_add]; ring
  have htail_sum_norm :
      |∑' m : ℕ, D (m + 2)| ≤ ∑' m : ℕ, (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ (m + 2) := by
    have hsum_tail := (summable_nat_add_iff 2).mpr hsum_D
    exact (norm_tsum_le_tsum_norm hsum_tail.norm).trans
      (hsum_tail.norm.tsum_le_tsum
        (fun m ↦ by simpa [Real.norm_eq_abs] using hD_tail_le m) hgeom_sum)
  have hgeom_val : ∑' m : ℕ, (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ (m + 2) =
      (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ 2 * (1 - (φ ^ 15)⁻¹)⁻¹ := by
    have hrew : (fun m : ℕ ↦ (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ (m + 2)) =
        fun m : ℕ ↦ ((2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ 2) * ((φ ^ 15)⁻¹) ^ m := by
      ext m; rw [pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one
      (inv_nonneg.mpr (pow_nonneg Real.goldenRatio_pos.le 15)) (hr15_lt.trans (by norm_num))]
  have htail_small : |∑' m : ℕ, D (m + 2)| < 0.001 / φ ^ 15 := by
    have hden : 1 / 2 < 1 - (φ ^ 15)⁻¹ := by linarith
    have hinv_den : (1 - (φ ^ 15)⁻¹)⁻¹ < 2 := by
      rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    have hpos1 : 0 < (φ ^ 15)⁻¹ := inv_pos.mpr (pow_pos Real.goldenRatio_pos 15)
    have hcalc : (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ 2 * (1 - (φ ^ 15)⁻¹)⁻¹ <
        (4 / 15 : ℝ) * (φ ^ 15)⁻¹ * (1 / 1000) := by
      calc (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ 2 * (1 - (φ ^ 15)⁻¹)⁻¹
          < (2 / 15 : ℝ) * ((φ ^ 15)⁻¹) ^ 2 * 2 := by gcongr
        _ = (4 / 15 : ℝ) * (φ ^ 15)⁻¹ * (φ ^ 15)⁻¹ := by ring
        _ < (4 / 15 : ℝ) * (φ ^ 15)⁻¹ * (1 / 1000) := by gcongr
    have hnum : (4 / 15 : ℝ) * (φ ^ 15)⁻¹ * (1 / 1000) < 0.001 / φ ^ 15 := by
      calc (4 / 15 : ℝ) * (φ ^ 15)⁻¹ * (1 / 1000)
          = ((4 / 15 : ℝ) * (1 / 1000)) * (φ ^ 15)⁻¹ := by ring
        _ < 0.001 * (φ ^ 15)⁻¹ := mul_lt_mul_of_pos_right (by norm_num) hpos1
        _ = 0.001 / φ ^ 15 := (div_eq_mul_inv _ _).symm
    linarith [htail_sum_norm, hgeom_val]
  have htsum_eq : ∑' k : ℕ, D k = D 1 + ∑' m : ℕ, D (m + 2) := by
    rw [hsplit, hD0, zero_add, hsplit2]
  rw [htsum_eq] at hD_zero
  have hpos3 : (0 : ℝ) < 0.003 / φ ^ 15 :=
    div_pos (by norm_num) (pow_pos Real.goldenRatio_pos 15)
  have hsub3 : (0.003 : ℝ) / φ ^ 15 = 0.004 / φ ^ 15 - 0.001 / φ ^ 15 := by ring
  linarith [(abs_lt.mp htail_small).1]

end GoldenRatioFormulas

/-! ### Pisot Base `ψ = √3 + 1` Formulas (L431–445) -/

section PsiFormulas

/-- Coincidence of `table2Root2` (`1 + √3`) with `√3 + 1`. -/
theorem psi_eq_table2Root2 : √3 + 1 = table2Root2 := by
  rw [table2Root2_def, add_comm]

/-- `√3 + 1` is a Pisot number. -/
theorem isPisot_psi : TauCeti.IsPisot (√3 + 1) := by
  rw [psi_eq_table2Root2]
  exact isPisot_table2Root2

private lemma inv_psi_eq : (√3 + 1)⁻¹ = (√3 - 1) / 2 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : √3 + 1 ≠ 0 := by positivity
  field_simp
  linarith

private lemma inv_psi_pos : (0 : ℝ) < (√3 + 1)⁻¹ := by positivity

private lemma inv_psi_lt_one : (√3 + 1)⁻¹ < 1 := by
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.sqrt_nonneg 3, show (0 : ℝ) < √3 by positivity]

private lemma z_psi_5_eq :
    1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (((5 : ℤ) : ℝ) / 12 * (2 * π))) =
      (((√3 + 1) / 4 : ℝ) : ℂ) + (((√3 - 1) / 4 : ℝ) : ℂ) * Complex.I := by
  rw [show Complex.I * (((5 : ℤ) : ℝ) / 12 * (2 * π)) = ((π - π / 6 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six, inv_psi_eq]
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> linarith

private lemma z_psi_2_eq :
    1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (((2 : ℤ) : ℝ) / 12 * (2 * π))) =
      ((√3 : ℝ) : ℂ) *
        (1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((5 : ℤ) : ℝ) / 12 * (2 * π)))) := by
  rw [z_psi_5_eq, show Complex.I * (((2 : ℤ) : ℝ) / 12 * (2 * π)) =
      ((π / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three, inv_psi_eq]
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp <;> linarith

private lemma arg_psi_5 :
    Complex.arg (1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)))) = π / 12 := by
  let z : ℂ := (((√3 + 1) / 4 : ℝ) : ℂ) + (((√3 - 1) / 4 : ℝ) : ℂ) * Complex.I
  have hz : 1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π))) = z := by
    rw [show (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π) : ℂ) = (((5 : ℤ) : ℝ) / 12 * (2 * π) : ℂ) by
      push_cast; rfl]
    exact z_psi_5_eq
  rw [hz]
  have hre : 0 < z.re := by
    dsimp [z]
    rw [Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
    positivity
  have him : 0 < z.im := by
    dsimp [z]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have h1 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have harg_pos : 0 < z.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h ↦ ?_
    have h0 := (Complex.arg_eq_zero_iff.mp h.symm).2
    linarith
  have harg_lt : z.arg < π / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hz_sq : z ^ 2 = ((1 / 2 : ℝ) : ℂ) * Complex.exp ((π / 6 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    dsimp [z]
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add]
      linarith
    · simp only [sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, mul_one,
        zero_add, Complex.mul_re]
      linarith
  have harg_sq : (z ^ 2).arg = π / 6 := by
    rw [hz_sq, Complex.arg_real_mul _ (by norm_num), Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmul : (z * z).arg = z.arg + z.arg :=
    Complex.arg_mul (fun h ↦ by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre)
      (fun h ↦ by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre)
      ⟨by linarith, by linarith⟩
  rw [sq, hmul] at harg_sq
  linarith

private lemma arg_psi_2 :
    Complex.arg (1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((2 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)))) = π / 12 := by
  have hz2 : 1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((2 : ℤ) : ℝ) / (12 : ℕ) * (2 * π))) =
      ((√3 : ℝ) : ℂ) * (1 + (((√3 + 1)⁻¹ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)))) := by
    rw [show (((2 : ℤ) : ℝ) / (12 : ℕ) * (2 * π) : ℂ) = (((2 : ℤ) : ℝ) / 12 * (2 * π) : ℂ) by
        push_cast; rfl,
      show (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π) : ℂ) = (((5 : ℤ) : ℝ) / 12 * (2 * π) : ℂ) by
        push_cast; rfl]
    exact z_psi_2_eq
  rw [hz2, Complex.arg_real_mul _ (by positivity)]
  exact arg_psi_5

/-- Formula for `π` in Pisot base `ψ = √3 + 1` at `a = 2`, `b = 12`:
`π = 12 * Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 2)`. -/
theorem psi_pi_formula_2 :
    π = 12 * Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 2) := by
  have h := Real.arg_one_add_mul_exp_I_eq_bbp (b := 12) (by norm_num) ⟨6, rfl⟩
    inv_psi_pos inv_psi_lt_one 2
  rw [show (1 : ℝ) / (√3 + 1)⁻¹ ^ 12 = (√3 + 1) ^ 12 by rw [inv_pow, div_inv_eq_mul, one_mul],
    arg_psi_2] at h
  linarith

/-- Formula for `π` in Pisot base `ψ = √3 + 1` at `a = 5`, `b = 12`:
`π = 12 * Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 5)`. -/
theorem psi_pi_formula_5 :
    π = 12 * Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 5) := by
  have h := Real.arg_one_add_mul_exp_I_eq_bbp (b := 12) (by norm_num) ⟨6, rfl⟩
    inv_psi_pos inv_psi_lt_one 5
  rw [show (1 : ℝ) / (√3 + 1)⁻¹ ^ 12 = (√3 + 1) ^ 12 by rw [inv_pow, div_inv_eq_mul, one_mul],
    arg_psi_5] at h
  linarith

/-- Null formula in Pisot base `ψ = √3 + 1` at `b = 12`:
`0 = Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 2) -
Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 5)`. -/
theorem psi_null_formula :
    0 = Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 2) -
        Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 5) := by
  linarith [psi_pi_formula_2, psi_pi_formula_5]

end PsiFormulas

/-! ### Joint Intended-Domain Non-Vacuity -/

section Witness

/-- Joint intended-domain non-vacuity witness across the Pisot bases `φ`, `√3 + 1`,
`table2Root7`, and `table2Root8`, certifying simultaneous Pisotness, BBP convergence (`1 < |b|`),
nonvanishing Circle-to-BBP vectors, exact `π` evaluation at `ψ = √3 + 1`, and the odd-period
positive-base `π` non-equality at `φ ^ 15`. -/
theorem pisot_bases_intended_domain_witness :
    TauCeti.IsPisot φ ∧ TauCeti.IsPisot (√3 + 1) ∧ TauCeti.IsPisot table2Root7 ∧
      TauCeti.IsPisot table2Root8 ∧ 1 < φ ^ 60 ∧ 1 < (√3 + 1) ^ 12 ∧
      Real.ctb 60 φ⁻¹ 8 ≠ 0 ∧ Real.ctb 12 (√3 + 1)⁻¹ 2 ≠ 0 ∧
      Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 2) = π / 12 ∧
      Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 2) ≠ 0 ∧
      10 * Real.bbp 1 (φ ^ 15) (Real.ctb 15 φ⁻¹ 2) ≠ π := by
  have hctb60 : Real.ctb 60 φ⁻¹ 8 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [Real.ctb_apply, Pi.zero_apply] at h0
    rw [show (((0 : Fin 60).1 : ℝ) + 1) * (((8 : ℤ) : ℝ) / (60 : ℕ) * (2 * π)) =
        4 * π / 15 by norm_num; ring] at h0
    have hsin : 0 < Real.sin (4 * π / 15) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hpos : 0 < φ⁻¹ ^ 1 * (-1 : ℝ) ^ 0 * Real.sin (4 * π / 15) := by
      simpa using mul_pos inv_phi_pos hsin
    exact hpos.ne' (by simpa using h0)
  have hctb12 : Real.ctb 12 (√3 + 1)⁻¹ 2 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [Real.ctb_apply, Pi.zero_apply] at h0
    rw [show (((0 : Fin 12).1 : ℝ) + 1) * (((2 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)) =
        π / 3 by norm_num; ring, Real.sin_pi_div_three] at h0
    have hpos : 0 < (√3 + 1)⁻¹ ^ 1 * (-1 : ℝ) ^ 0 * (√3 / 2) := by
      simpa using mul_pos inv_psi_pos (by positivity : (0 : ℝ) < √3 / 2)
    exact hpos.ne' (by simpa using h0)
  have hpsi_val : Real.bbp 1 ((√3 + 1) ^ 12) (Real.ctb 12 (√3 + 1)⁻¹ 2) = π / 12 := by
    linarith [psi_pi_formula_2]
  have hpsi12 : 1 < (√3 + 1) ^ 12 := by
    have h1 : 1 < √3 + 1 := by linarith [show (0 : ℝ) < √3 by positivity]
    exact one_lt_pow₀ h1 (by norm_num)
  refine ⟨TauCeti.isPisot_goldenRatio, isPisot_psi, isPisot_table2Root7, isPisot_table2Root8,
    inv_phi_pow_gt_one 60 (by norm_num), hpsi12, hctb60, hctb12, hpsi_val, ?_,
    phi_pi_printed_ne.symm⟩
  rw [hpsi_val]
  exact (div_pos Real.pi_pos (by norm_num)).ne'

end Witness

end Papers.arxiv_2208_07696
