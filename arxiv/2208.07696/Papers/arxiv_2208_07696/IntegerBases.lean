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
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Integer-Base BBP Formulas (`arXiv:2208.07696v1`, Sections 3–4)

Formalizes the integer-base computational and geometric results of S. Kristensen and O. Mathiasen,
*"BBP-type formulas --- an elementary approach"* (`arXiv:2208.07696v1`,
`main.tex`, lines 280–308 and 310–374), building on
`PaperLib.Analysis.SpecialFunctions.BBPFormula`.

## Main declarations

* `Papers.arxiv_2208_07696.lafont_c5_c11_eq`, `Papers.arxiv_2208_07696.lafont_collinear`,
  `Papers.arxiv_2208_07696.lafont_null_eq`, `Papers.arxiv_2208_07696.lafont_null_formula`:
  exact expressions, collinearity on `ℂ`, individual evaluations (`π / 6`), and Lafont's
  base-`2 ^ 12`, length-`24` null formula.
* `Papers.arxiv_2208_07696.table1_param_consistency`: consistency of `(Even b, 0 < b, 0 < r < 1,
  1 / r ^ b = base)` across all five rows of Table 1.
* `Papers.arxiv_2208_07696.bailey40_term20_zero`,
  `Papers.arxiv_2208_07696.bailey40_prod_eq_five_eighths`,
  `Papers.arxiv_2208_07696.abs_arg_one_add_inv_sqrt_two_mul_le`,
  `Papers.arxiv_2208_07696.bailey40_null_unscaled`,
  `Papers.arxiv_2208_07696.bailey40_null_formula`: vanishing of the half-period term `a = 20`,
  exact cyclotomic-algebraic product identity `5 / 8`, quadrant-angle bound
  `|arg (1 + (1 / √2) * u)| ≤ π / 4`, and Bailey's base-`2 ^ 20`, length-`40` null formula.
* `Papers.arxiv_2208_07696.adegokeVec`, `Papers.arxiv_2208_07696.adegokeVec_def`,
  `Papers.arxiv_2208_07696.adegoke_printed_coeff_counterexample`,
  `Papers.arxiv_2208_07696.adegoke_ctb_repaired_eq`,
  `Papers.arxiv_2208_07696.adegoke_collinear`,
  `Papers.arxiv_2208_07696.adegoke_null_formula_printed`,
  `Papers.arxiv_2208_07696.adegoke_null_formula_repaired`,
  `Papers.arxiv_2208_07696.adegoke_null_formula_integer`: Adegoke's base-`729`, length-`12` null
  formula, the `386√3` vs `486√3` coefficient erratum disproof, its repaired vector equality,
  and its pure integer-coefficient form.
* `Papers.arxiv_2208_07696.sqrtThreePiVec`, `Papers.arxiv_2208_07696.sqrtThreePiVec_def`,
  `Papers.arxiv_2208_07696.sqrt_three_pi_ctb_formula`,
  `Papers.arxiv_2208_07696.sqrt_three_pi_vec_eq`,
  `Papers.arxiv_2208_07696.sqrt_three_pi_formula`: the new base-`2 ^ 12`, length-`24` BBP-type
  formula for `√3 * π` in both `Real.ctb` and explicit integer-vector form.
* `Papers.arxiv_2208_07696.integer_bases_intended_domain_witness`: joint intended-domain
  non-vacuity witness across Lafont, Bailey-40, Adegoke, and `√3 * π`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.07696v1`, lines 280–308,
310–374):

* Eq. `\eqref{eq:lafont}` and Figure 2 (`\label{fig:null-formula}`, lines 280–308):
  `lafont_c5_c11_eq`, `lafont_collinear`, `lafont_null_eq`, `lafont_null_formula`.
* Table 1 (`\label{table:zero_formulas1}`, lines 314–328): `table1_param_consistency`.
* Bailey length-40 null formula (lines 332–342): `bailey40_term20_zero`,
  `bailey40_prod_eq_five_eighths`, `abs_arg_one_add_inv_sqrt_two_mul_le`,
  `bailey40_null_unscaled`, `bailey40_null_formula`.
* Adegoke's formula (`\eqref{eq:zero}`, lines 344–354): `adegokeVec`, `adegokeVec_def`,
  `adegoke_printed_coeff_counterexample`, `adegoke_ctb_repaired_eq`, `adegoke_collinear`,
  `adegoke_null_formula_printed`, `adegoke_null_formula_repaired`,
  `adegoke_null_formula_integer`.
* New `√3 * π` formula (lines 356–373): `sqrtThreePiVec`, `sqrtThreePiVec_def`,
  `sqrt_three_pi_ctb_formula`, `sqrt_three_pi_vec_eq`, `sqrt_three_pi_formula`.

## Formalization Notes

* Line 347 of `main.tex` (`arXiv:2208.07696v1`, `\eqref{eq:zero}`)
  prints the leading factor `386\sqrt{3}` instead of `486\sqrt{3}`. Because the difference of the
  two `bbp` values is zero, `\eqref{eq:zero}` as a real equation remains true
  (`adegoke_null_formula_printed`), but expanding
  `(386 * √3) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5)` does not yield `adegokeVec`
  (its `0`-th coordinate is `193 ≠ 243`: `adegoke_printed_coeff_counterexample`). The true
  integer-clearing prefactor is `486 * √3` (`adegoke_ctb_repaired_eq`,
  `adegoke_null_formula_repaired`), matching `0 = Real.bbp 1 729 adegokeVec`
  (`adegoke_null_formula_integer`).
-/

public section

namespace Papers.arxiv_2208_07696

open scoped Real

/-! ### Shared square-root and base-power helpers -/

section Helpers

private lemma inv_sqrt_pos {a : ℝ} (ha : 0 < a) : (0 : ℝ) < 1 / √a := by positivity

private lemma inv_sqrt_lt_one {a : ℝ} (ha : 1 < a) : (1 / √a : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  calc
    (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ < √a := Real.sqrt_lt_sqrt (by norm_num) ha

private lemma one_div_inv_sqrt_pow_two_mul {a : ℝ} (ha : 0 < a) (k : ℕ) :
    1 / (1 / √a : ℝ) ^ (2 * k) = a ^ k := by
  have hsq : (1 / √a : ℝ) ^ 2 = 1 / a := by
    rw [div_pow, one_pow, Real.sq_sqrt ha.le]
  rw [pow_mul, hsq, one_div_pow, one_div_one_div]

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (√a) ^ n = a ^ (n / 2) * (if n % 2 = 0 then 1 else √a) := by
  have hq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [hq, pow_add, pow_mul, Real.sq_sqrt ha]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm]

private lemma arg_of_pos_smul_exp {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ1 : -π < θ) (hθ2 : θ ≤ π) :
    Complex.arg ((r : ℝ) • Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  rw [Complex.real_smul, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2]
  exact ⟨hθ1, by linarith⟩

end Helpers

/-! ### Lafont's Null Formula (`\eqref{eq:lafont}`, Figure 2) -/

section Lafont

private lemma cos_five_pi_div_twelve :
    Real.cos ((5 : ℝ) / 12 * π) = (√2 / 2) * (√3 / 2 - 1 / 2) := by
  rw [show (5 : ℝ) / 12 * π = π / 4 + π / 6 by ring, Real.cos_add,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_six]
  ring

private lemma sin_five_pi_div_twelve :
    Real.sin ((5 : ℝ) / 12 * π) = (√2 / 2) * (√3 / 2 + 1 / 2) := by
  rw [show (5 : ℝ) / 12 * π = π / 4 + π / 6 by ring, Real.sin_add,
    Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring

private lemma cos_eleven_pi_div_twelve :
    Real.cos ((11 : ℝ) / 12 * π) = -((√2 / 2) * (√3 / 2 + 1 / 2)) := by
  rw [show (11 : ℝ) / 12 * π = (5 : ℝ) / 12 * π + π / 2 by ring, Real.cos_add_pi_div_two,
    sin_five_pi_div_twelve]

private lemma sin_eleven_pi_div_twelve :
    Real.sin ((11 : ℝ) / 12 * π) = (√2 / 2) * (√3 / 2 - 1 / 2) := by
  rw [show (11 : ℝ) / 12 * π = (5 : ℝ) / 12 * π + π / 2 by ring, Real.sin_add_pi_div_two,
    cos_five_pi_div_twelve]

private lemma arg_sqrt_three_add_I :
    Complex.arg ((√3 : ℂ) + Complex.I) = π / 6 := by
  have h : (√3 : ℂ) + Complex.I = (2 : ℝ) • Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.real_smul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    apply Complex.ext <;> simp
    ring
  rw [h]
  exact arg_of_pos_smul_exp (by norm_num) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Exact factored forms, proportionality ratio `2 + √3`, and principal arguments `π / 6` for the
two complex points `C5` and `C11` appearing in Lafont's null formula. -/
theorem lafont_c5_c11_eq :
    let C5 : ℂ := 1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 : ℝ) / 12 * π))
    let C11 : ℂ := 1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((11 : ℝ) / 12 * π))
    C5 = ((√3 + 1) / 4 : ℝ) • ((√3 : ℂ) + Complex.I) ∧
      C11 = ((√3 - 1) / 4 : ℝ) • ((√3 : ℂ) + Complex.I) ∧
      C5 = (2 + √3 : ℝ) • C11 ∧
      Complex.arg C5 = π / 6 ∧
      Complex.arg C11 = π / 6 := by
  intro C5 C11
  have hsq2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq3 : (√3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs2ne : √2 ≠ 0 := by positivity
  have hC5 : C5 = ((√3 + 1) / 4 : ℝ) • ((√3 : ℂ) + Complex.I) := by
    dsimp [C5]
    rw [show Complex.I * ((5 : ℂ) / 12 * (π : ℂ)) =
        (((5 : ℝ) / 12 * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_five_pi_div_twelve, sin_five_pi_div_twelve]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      field_simp [hs2ne]
      nlinarith [hsq2, hsq3]
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      field_simp [hs2ne]
      nlinarith [hsq2]
  have hC11 : C11 = ((√3 - 1) / 4 : ℝ) • ((√3 : ℂ) + Complex.I) := by
    dsimp [C11]
    rw [show Complex.I * ((11 : ℂ) / 12 * (π : ℂ)) =
        (((11 : ℝ) / 12 * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_eleven_pi_div_twelve, sin_eleven_pi_div_twelve]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      field_simp [hs2ne]
      nlinarith [hsq2, hsq3]
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      field_simp [hs2ne]
      nlinarith [hsq2]
  have hratio : C5 = (2 + √3 : ℝ) • C11 := by
    rw [hC5, hC11, smul_smul]
    congr 1
    nlinarith [hsq3]
  have h1_lt_s3 : (1 : ℝ) < √3 := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc5_pos : 0 < (√3 + 1) / 4 := by positivity
  have hc11_pos : 0 < (√3 - 1) / 4 := by linarith
  have harg5 : Complex.arg C5 = π / 6 := by
    rw [hC5, Complex.real_smul, Complex.arg_real_mul _ hc5_pos, arg_sqrt_three_add_I]
  have harg11 : Complex.arg C11 = π / 6 := by
    rw [hC11, Complex.real_smul, Complex.arg_real_mul _ hc11_pos, arg_sqrt_three_add_I]
  exact ⟨hC5, hC11, hratio, harg5, harg11⟩

/-- Normalized circle angles `5 / 24 * (2 * π)` and `11 / 24 * (2 * π)` equal `5 / 12 * π` and
`11 / 12 * π`, and the three points `0`, `C5`, `C11` in `ℂ` are `ℝ`-collinear. -/
theorem lafont_collinear :
    let C5 : ℂ := 1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 : ℝ) / 12 * π))
    let C11 : ℂ := 1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((11 : ℝ) / 12 * π))
    (1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 : ℝ) / 24 * (2 * π))) = C5 ∧
      1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((11 : ℝ) / 24 * (2 * π))) = C11) ∧
    Collinear ℝ ({(0 : ℂ), C5, C11} : Set ℂ) := by
  intro C5 C11
  have hnorm5 : 1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 : ℝ) / 24 * (2 * π))) =
      C5 := by
    dsimp [C5]; congr 3; ring
  have hnorm11 : 1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((11 : ℝ) / 24 * (2 * π))) =
      C11 := by
    dsimp [C11]; congr 3; ring
  have hcol : Collinear ℝ ({(0 : ℂ), C5, C11} : Set ℂ) := by
    rw [collinear_iff_of_mem (Set.mem_insert (0 : ℂ) _)]
    refine ⟨C11, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨2 + √3, by rw [vadd_eq_add, add_zero]; exact lafont_c5_c11_eq.2.2.1⟩
    · exact ⟨1, by simp⟩
  exact ⟨⟨hnorm5, hnorm11⟩, hcol⟩

/-- Evaluation of both `Real.ctb 24 (1 / √2) 5` and `Real.ctb 24 (1 / √2) 11` BBP series to
`π / 6`. -/
theorem lafont_null_eq :
    Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 5) = π / 6 ∧
      Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 11) = π / 6 := by
  have hbase : (1 : ℝ) / (1 / √2 : ℝ) ^ 24 = 2 ^ 12 := by
    simpa [show 2 * 12 = 24 by norm_num] using
      one_div_inv_sqrt_pow_two_mul (a := 2) (by norm_num) 12
  have h5 := Real.arg_one_add_mul_exp_I_eq_bbp (b := 24) (by norm_num) ⟨12, rfl⟩
    (inv_sqrt_pos (a := 2) (by norm_num)) (inv_sqrt_lt_one (a := 2) (by norm_num)) 5
  have h11 := Real.arg_one_add_mul_exp_I_eq_bbp (b := 24) (by norm_num) ⟨12, rfl⟩
    (inv_sqrt_pos (a := 2) (by norm_num)) (inv_sqrt_lt_one (a := 2) (by norm_num)) 11
  rw [hbase] at h5 h11
  have harg5 : Complex.arg (1 + ((1 / √2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((5 : ℤ) : ℝ) / (24 : ℕ) * (2 * π)))) = π / 6 := by
    rw [show (((5 : ℤ) : ℝ) / (24 : ℕ) * (2 * π) : ℂ) = ((5 : ℝ) / 12 * π : ℂ) by
      push_cast; ring]
    exact lafont_c5_c11_eq.2.2.2.1
  have harg11 : Complex.arg (1 + ((1 / √2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((11 : ℤ) : ℝ) / (24 : ℕ) * (2 * π)))) = π / 6 := by
    rw [show (((11 : ℤ) : ℝ) / (24 : ℕ) * (2 * π) : ℂ) = ((11 : ℝ) / 12 * π : ℂ) by
      push_cast; ring]
    exact lafont_c5_c11_eq.2.2.2.2
  exact ⟨h5.symm.trans harg5, h11.symm.trans harg11⟩

/-- Lafont's base-`2 ^ 12`, length-`24` null formula. -/
theorem lafont_null_formula :
    0 = (2 ^ 12 : ℝ) * (Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 5) -
      Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 11)) := by
  rw [lafont_null_eq.1, lafont_null_eq.2]
  ring

end Lafont

/-! ### Table 1 Parameter Consistency -/

section Table1

/-- Consistency of the five integer-base parameter triples `(base, r, b)` for bases `2 ^ 4`,
`2 ^ 6`, `2 ^ 12`, `2 ^ 20`, and `3 ^ 6`: each satisfies `Even b`, `0 < b`, `0 < r < 1`, and
`1 / r ^ b = base`. -/
theorem table1_param_consistency :
    (Even (8 : ℕ) ∧ 0 < (8 : ℕ) ∧ 0 < (1 / √2 : ℝ) ∧ (1 / √2 : ℝ) < 1 ∧
      1 / (1 / √2 : ℝ) ^ 8 = (2 ^ 4 : ℝ)) ∧
    (Even (6 : ℕ) ∧ 0 < (6 : ℕ) ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      1 / (1 / 2 : ℝ) ^ 6 = (2 ^ 6 : ℝ)) ∧
    (Even (24 : ℕ) ∧ 0 < (24 : ℕ) ∧ 0 < (1 / √2 : ℝ) ∧ (1 / √2 : ℝ) < 1 ∧
      1 / (1 / √2 : ℝ) ^ 24 = (2 ^ 12 : ℝ)) ∧
    (Even (40 : ℕ) ∧ 0 < (40 : ℕ) ∧ 0 < (1 / √2 : ℝ) ∧ (1 / √2 : ℝ) < 1 ∧
      1 / (1 / √2 : ℝ) ^ 40 = (2 ^ 20 : ℝ)) ∧
    (Even (12 : ℕ) ∧ 0 < (12 : ℕ) ∧ 0 < (1 / √3 : ℝ) ∧ (1 / √3 : ℝ) < 1 ∧
      1 / (1 / √3 : ℝ) ^ 12 = (3 ^ 6 : ℝ)) := by
  have hr2p : (0 : ℝ) < 1 / √2 := inv_sqrt_pos (by norm_num)
  have hr2l : (1 / √2 : ℝ) < 1 := inv_sqrt_lt_one (by norm_num)
  have hr3p : (0 : ℝ) < 1 / √3 := inv_sqrt_pos (by norm_num)
  have hr3l : (1 / √3 : ℝ) < 1 := inv_sqrt_lt_one (by norm_num)
  refine ⟨⟨⟨4, rfl⟩, by norm_num, hr2p, hr2l, ?_⟩,
    ⟨⟨3, rfl⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨⟨12, rfl⟩, by norm_num, hr2p, hr2l, ?_⟩,
    ⟨⟨20, rfl⟩, by norm_num, hr2p, hr2l, ?_⟩,
    ⟨⟨6, rfl⟩, by norm_num, hr3p, hr3l, ?_⟩⟩
  · simpa [show 2 * 4 = 8 by norm_num] using one_div_inv_sqrt_pow_two_mul (a := 2) (by norm_num) 4
  · simpa [show 2 * 12 = 24 by norm_num] using
      one_div_inv_sqrt_pow_two_mul (a := 2) (by norm_num) 12
  · simpa [show 2 * 20 = 40 by norm_num] using
      one_div_inv_sqrt_pow_two_mul (a := 2) (by norm_num) 20
  · simpa [show 2 * 6 = 12 by norm_num] using one_div_inv_sqrt_pow_two_mul (a := 3) (by norm_num) 6

end Table1

/-! ### Bailey's Base-`2 ^ 20`, Length-`40` Null Formula -/

section Bailey40

/-- The half-period vector `Real.ctb 40 (1 / √2) 20` vanishes identically. -/
theorem bailey40_term20_zero : Real.ctb 40 (1 / √2) 20 = 0 :=
  Real.ctb_half ⟨20, rfl⟩ (1 / √2)

private lemma bailey40_poly_eval (ζ r : ℂ) (hr2 : r ^ 2 = 1 / 2) (hζ20 : ζ ^ 20 = -1)
    (hζ10 : ζ ^ 10 = Complex.I) (hζ5 : ζ ^ 5 = r * (1 + Complex.I))
    (hζ15 : ζ ^ 15 = r * (-1 + Complex.I)) (hphi : ζ ^ 16 - ζ ^ 12 + ζ ^ 8 - ζ ^ 4 + 1 = 0) :
    (1 + r * ζ ^ 3) * (1 + r * ζ ^ 5) * (1 + r * ζ ^ 11) * (1 - r * ζ ^ 7) *
      (1 - r * ζ ^ 5) * (1 + r * ζ ^ 19) = (5 / 8 : ℂ) := by
  have h20_1 : ζ ^ 20 + 1 = 0 := by linear_combination hζ20
  have hr2_1 : r ^ 2 - 1 / 2 = 0 := by linear_combination hr2
  have h5_15 : (1 + r * ζ ^ 5) * (1 - r * ζ ^ 5) = 1 - 1 / 2 * ζ ^ 10 := by
    linear_combination -(ζ ^ 10) * hr2_1
  have h3_13 : (1 + r * ζ ^ 3) * (1 - r * ζ ^ 7) = (1 - 1 / 2 * ζ ^ 10) + r * (ζ ^ 3 - ζ ^ 7) := by
    linear_combination -(ζ ^ 10) * hr2_1
  have h11_19 : (1 + r * ζ ^ 11) * (1 + r * ζ ^ 19) =
      (1 - 1 / 2 * ζ ^ 10) + r * (ζ ^ 11 + ζ ^ 19) := by
    linear_combination (r ^ 2 * ζ ^ 10) * h20_1 - ζ ^ 10 * hr2_1
  have hA : (1 - 1 / 2 * ζ ^ 10) ^ 3 +
      1 / 2 * (1 - 1 / 2 * ζ ^ 10) * (ζ ^ 3 - ζ ^ 7) * (ζ ^ 11 + ζ ^ 19) =
      1 / 2 - 7 / 8 * ζ ^ 10 := by
    linear_combination
      (3 / 4 + 1 / 2 * ζ ^ 2 - 1 / 4 * ζ ^ 4 - 1 / 2 * ζ ^ 6 + 1 / 4 * ζ ^ 8 -
        1 / 8 * ζ ^ 10 - 1 / 4 * ζ ^ 12 + 1 / 4 * ζ ^ 16) * h20_1 +
      (-(1 / 4) - 1 / 2 * ζ ^ 2) * hphi
  have hB : (1 - 1 / 2 * ζ ^ 10) ^ 2 * ((ζ ^ 3 - ζ ^ 7) + (ζ ^ 11 + ζ ^ 19)) =
      ζ ^ 5 + 3 / 4 * ζ ^ 15 := by
    linear_combination
      (-ζ + 1 / 4 * ζ ^ 3 - 1 / 4 * ζ ^ 7 - ζ ^ 9 + 1 / 4 * ζ ^ 11 + 1 / 4 * ζ ^ 19) * h20_1 +
      (ζ + 3 / 4 * ζ ^ 3) * hphi
  have hpoly : (1 + r * ζ ^ 3) * (1 + r * ζ ^ 5) * (1 + r * ζ ^ 11) * (1 - r * ζ ^ 7) *
      (1 - r * ζ ^ 5) * (1 + r * ζ ^ 19) =
      (1 / 2 - 7 / 8 * ζ ^ 10) + r * (ζ ^ 5 + 3 / 4 * ζ ^ 15) := by
    calc
      (1 + r * ζ ^ 3) * (1 + r * ζ ^ 5) * (1 + r * ζ ^ 11) * (1 - r * ζ ^ 7) *
          (1 - r * ζ ^ 5) * (1 + r * ζ ^ 19)
          = ((1 + r * ζ ^ 5) * (1 - r * ζ ^ 5)) * ((1 + r * ζ ^ 3) * (1 - r * ζ ^ 7)) *
              ((1 + r * ζ ^ 11) * (1 + r * ζ ^ 19)) := by ring
      _ = (1 - 1 / 2 * ζ ^ 10) * ((1 - 1 / 2 * ζ ^ 10) + r * (ζ ^ 3 - ζ ^ 7)) *
            ((1 - 1 / 2 * ζ ^ 10) + r * (ζ ^ 11 + ζ ^ 19)) := by rw [h5_15, h3_13, h11_19]
      _ = (1 / 2 - 7 / 8 * ζ ^ 10) + r * (ζ ^ 5 + 3 / 4 * ζ ^ 15) := by
          linear_combination hA + r * hB +
            (1 - 1 / 2 * ζ ^ 10) * (ζ ^ 3 - ζ ^ 7) * (ζ ^ 11 + ζ ^ 19) * hr2_1
  rw [hpoly, hζ10, hζ5, hζ15]
  linear_combination (1 / 4 + 7 / 4 * Complex.I) * hr2_1

/-- Exact cyclotomic-algebraic identity underlying Bailey's length-40 null formula:
`c 3 * c 5 * c 11 * conj (c 13) * conj (c 15) * c 19 = 5 / 8`. -/
theorem bailey40_prod_eq_five_eighths :
    let c : ℤ → ℂ := fun a ↦
      1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / 40 * (2 * π)))
    c 3 * c 5 * c 11 * starRingEnd ℂ (c 13) * starRingEnd ℂ (c 15) * c 19 = (5 / 8 : ℂ) := by
  intro c
  let ζ : ℂ := Complex.exp (((π / 20 : ℝ) : ℂ) * Complex.I)
  let r : ℂ := ((1 / √2 : ℝ) : ℂ)
  have hsq2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [← Complex.ofReal_pow, div_pow, one_pow, hsq2]
    push_cast; norm_num
  have hζ20 : ζ ^ 20 = -1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul,
      show (20 : ℕ) * (((π / 20 : ℝ) : ℂ) * Complex.I) = (π : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_pi_mul_I]
  have hζ10 : ζ ^ 10 = Complex.I := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul,
      show (10 : ℕ) * (((π / 20 : ℝ) : ℂ) * Complex.I) = (π : ℂ) / 2 * Complex.I by
        push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hζ5 : ζ ^ 5 = r * (1 + Complex.I) := by
    dsimp [ζ, r]
    rw [← Complex.exp_nat_mul,
      show (5 : ℕ) * (((π / 20 : ℝ) : ℂ) * Complex.I) = ((π / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs2ne : √2 ≠ 0 := by positivity
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, Complex.one_re]
      field_simp [hs2ne]
      nlinarith [hsq2]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, Complex.one_im]
      field_simp [hs2ne]
      nlinarith [hsq2]
  have hζ15 : ζ ^ 15 = r * (-1 + Complex.I) := by
    calc
      ζ ^ 15 = ζ ^ 10 * ζ ^ 5 := by ring
      _ = Complex.I * (r * (1 + Complex.I)) := by rw [hζ10, hζ5]
      _ = r * (-1 + Complex.I) := by linear_combination r * Complex.I_sq
  have hphi : ζ ^ 16 - ζ ^ 12 + ζ ^ 8 - ζ ^ 4 + 1 = 0 := by
    have h4_ne : ζ ^ 4 + 1 ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      have h4eq : ζ ^ 4 = Complex.exp (((π / 5 : ℝ) : ℂ) * Complex.I) := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [h4eq, Complex.add_im, Complex.one_im, add_zero, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.zero_im] at him
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one] at him
      have hpos : 0 < Real.sin (π / 5) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      linarith
    have hprod : (ζ ^ 4 + 1) * (ζ ^ 16 - ζ ^ 12 + ζ ^ 8 - ζ ^ 4 + 1) = 0 := by
      linear_combination hζ20
    exact (mul_eq_zero.mp hprod).resolve_left h4_ne
  have hexp : ∀ a : ℤ, Complex.exp (Complex.I * ((a : ℂ) / 40 * (2 * (π : ℂ)))) = ζ ^ a := by
    intro a
    dsimp [ζ]
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hc_eq : ∀ a : ℤ, c a = 1 + r * ζ ^ a := fun a ↦ by
    dsimp [c, r]
    rw [hexp a]
  have hc_conj : ∀ n : ℕ, n ≤ 20 → starRingEnd ℂ (c (n : ℤ)) = 1 - r * ζ ^ (20 - n) := by
    intro n hn
    have hconj_ζ : starRingEnd ℂ ζ = ζ ^ (-1 : ℤ) := by
      dsimp [ζ]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        ← Complex.exp_int_mul]
      congr 1; push_cast; ring
    have hz_neg : ζ ^ (-(n : ℤ)) = -(ζ ^ (20 - n)) := by
      have hmul : -(ζ ^ (20 - n)) * ζ ^ (n : ℤ) = 1 := by
        rw [zpow_natCast, neg_mul, ← pow_add, Nat.sub_add_cancel hn, hζ20, neg_neg]
      exact (zpow_neg ζ n).trans (inv_eq_of_mul_eq_one_left hmul)
    rw [hc_eq (n : ℤ), map_add, map_one, map_mul, Complex.conj_ofReal, map_zpow₀, hconj_ζ,
      ← zpow_mul, neg_one_mul, hz_neg, mul_neg, ← sub_eq_add_neg]
  rw [hc_eq 3, hc_eq 5, hc_eq 11, show (13 : ℤ) = ((13 : ℕ) : ℤ) by rfl, hc_conj 13 (by norm_num),
    show (15 : ℤ) = ((15 : ℕ) : ℤ) by rfl, hc_conj 15 (by norm_num), hc_eq 19]
  simp only [zpow_ofNat, Nat.reduceSub]
  exact bailey40_poly_eval ζ r hr2 hζ20 hζ10 hζ5 hζ15 hphi

/-- Tangent-cone bound for the circle of radius `1 / √2` centered at `1`: every point
`1 + (1 / √2) * u` with `‖u‖ = 1` has `|Complex.arg (1 + (1 / √2) * u)| ≤ π / 4`. -/
theorem abs_arg_one_add_inv_sqrt_two_mul_le (u : ℂ) (hu : ‖u‖ = 1) :
    |Complex.arg (1 + ((1 / √2 : ℝ) : ℂ) * u)| ≤ π / 4 := by
  let z : ℂ := 1 + ((1 / √2 : ℝ) : ℂ) * u
  have hsq2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) hu
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    rw [sq, sq]
    exact h
  have hre : z.re = 1 + (1 / √2) * u.re := by
    dsimp [z]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : z.im = (1 / √2) * u.im := by
    dsimp [z]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
  have hu_re_ge : -1 ≤ u.re := by
    have hle : u.re ^ 2 ≤ 1 := by linarith [sq_nonneg u.im]
    by_contra h
    push Not at h
    nlinarith
  have hzre_pos : 0 < z.re := by
    have hr_lt : (1 / √2 : ℝ) < 1 := inv_sqrt_lt_one (by norm_num)
    have hmul : -(1 / √2 : ℝ) ≤ (1 / √2) * u.re := by
      nlinarith [inv_sqrt_pos (a := 2) (by norm_num)]
    linarith
  have him_le_re : |z.im| ≤ z.re := by
    have hdiff : z.re ^ 2 - z.im ^ 2 = (u.re + 1 / √2) ^ 2 := by
      rw [hre, him]
      have h12 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
      calc
        (1 + 1 / √2 * u.re) ^ 2 - (1 / √2 * u.im) ^ 2
            = 1 + 2 * (1 / √2) * u.re + (1 / √2) ^ 2 * u.re ^ 2 - (1 / √2) ^ 2 * u.im ^ 2 := by
              ring
        _ = 1 + 2 * (1 / √2) * u.re + (1 / 2) * u.re ^ 2 - (1 / 2) * (1 - u.re ^ 2) := by
              rw [h12, show u.im ^ 2 = 1 - u.re ^ 2 by linarith]
        _ = (u.re + 1 / √2) ^ 2 := by rw [add_sq, h12]; ring
    have hsq_le : z.im ^ 2 ≤ z.re ^ 2 := by linarith [sq_nonneg (u.re + 1 / √2)]
    rw [← abs_of_pos hzre_pos]
    exact sq_le_sq.mp hsq_le
  have hlt : |Complex.arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre_pos)
  have harg_eq : Complex.arg z = Real.arctan (z.im / z.re) := by
    have htan : Real.tan (Complex.arg z) = z.im / z.re := Complex.tan_arg z
    conv_lhs => rw [← Real.arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2, htan]
  have hdiv : |z.im / z.re| ≤ 1 := by
    rw [abs_div, abs_of_pos hzre_pos, div_le_one hzre_pos]
    exact him_le_re
  rw [harg_eq, abs_le]
  have hb := abs_le.mp hdiv
  constructor
  · calc
      -(π / 4) = Real.arctan (-1) := by rw [Real.arctan_neg, Real.arctan_one]
      _ ≤ Real.arctan (z.im / z.re) := Real.arctan_mono hb.1
  · calc
      Real.arctan (z.im / z.re) ≤ Real.arctan 1 := Real.arctan_mono hb.2
      _ = π / 4 := Real.arctan_one

/-- Unscaled form of Bailey's base-`2 ^ 20`, length-`40` null formula. -/
theorem bailey40_null_unscaled :
    0 = Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 3) +
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 5) +
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 11) -
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 13) -
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 15) +
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 19) -
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 20) := by
  let a : Fin 6 → ℤ := ![3, 5, 11, 13, 15, 19]
  let w : Fin 6 → ℤ := ![1, 1, 1, -1, -1, 1]
  let c : ℤ → ℂ := fun k ↦
    1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((k : ℝ) / 40 * (2 * π)))
  have hrp : (0 : ℝ) < 1 / √2 := inv_sqrt_pos (by norm_num)
  have hrl : (1 / √2 : ℝ) < 1 := inv_sqrt_lt_one (by norm_num)
  have hbase : (1 : ℝ) / (1 / √2 : ℝ) ^ 40 = 2 ^ 20 := by
    simpa [show 2 * 20 = 40 by norm_num] using
      one_div_inv_sqrt_pow_two_mul (a := 2) (by norm_num) 20
  have hc_ne : ∀ k : ℤ, c k ≠ 0 := fun k hk ↦ by
    have hre : (c k).re = 1 + (1 / √2) * Real.cos ((k : ℝ) / 40 * (2 * π)) := by
      dsimp [c]
      rw [show Complex.I * ((k : ℂ) / 40 * (2 * (π : ℂ))) =
          (((k : ℝ) / 40 * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have hcos : -1 ≤ Real.cos ((k : ℝ) / 40 * (2 * π)) := Real.neg_one_le_cos _
    have hpos : 0 < (c k).re := by nlinarith [hrp, hrl]
    rw [hk, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hprod_eq : ∏ i : Fin 6, c (a i) ^ (w i) =
      ((5 / 8 / (Complex.normSq (c 13) * Complex.normSq (c 15)) : ℝ) : ℂ) := by
    have hzinv : ∀ z : ℂ, z ≠ 0 → z ^ (-1 : ℤ) = starRingEnd ℂ z / (Complex.normSq z : ℂ) := by
      intro z hz
      have hmul := Complex.mul_conj z
      have hns : (Complex.normSq z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hz).ne'
      rw [zpow_neg_one, eq_div_iff hns, ← hmul]
      calc
        z⁻¹ * (z * starRingEnd ℂ z) = (z⁻¹ * z) * starRingEnd ℂ z := by ring
        _ = starRingEnd ℂ z := by rw [inv_mul_cancel₀ hz, one_mul]
    simp only [Fin.prod_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, a, w, zpow_one]
    rw [hzinv (c 13) (hc_ne 13), hzinv (c 15) (hc_ne 15)]
    have hprod58 : c 3 * c 5 * c 11 * starRingEnd ℂ (c 13) * starRingEnd ℂ (c 15) * c 19 =
        (5 / 8 : ℂ) := bailey40_prod_eq_five_eighths
    calc
      c 3 * c 5 * c 11 * (starRingEnd ℂ (c 13) / (Complex.normSq (c 13) : ℂ)) *
          (starRingEnd ℂ (c 15) / (Complex.normSq (c 15) : ℂ)) * c 19
          = (c 3 * c 5 * c 11 * starRingEnd ℂ (c 13) * starRingEnd ℂ (c 15) * c 19) /
              ((Complex.normSq (c 13) : ℂ) * (Complex.normSq (c 15) : ℂ)) := by ring
      _ = ((5 / 8 : ℂ) / ((Complex.normSq (c 13) : ℂ) * (Complex.normSq (c 15) : ℂ))) := by
          rw [hprod58]
      _ = ((5 / 8 / (Complex.normSq (c 13) * Complex.normSq (c 15)) : ℝ) : ℂ) := by
          push_cast; ring
  have him : (∏ i : Fin 6, (1 + ((1 / √2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((a i : ℝ) / (40 : ℕ) * (2 * π)))) ^ (w i)).im = 0 := by
    have hcast : ∀ i : Fin 6, 1 + ((1 / √2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a i : ℝ) / (40 : ℕ) * (2 * π))) = c (a i) := fun i ↦ by
      dsimp [c]
    simp_rw [hcast]
    rw [hprod_eq, Complex.ofReal_im]
  have hre : 0 < (∏ i : Fin 6, (1 + ((1 / √2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((a i : ℝ) / (40 : ℕ) * (2 * π)))) ^ (w i)).re := by
    have hcast : ∀ i : Fin 6, 1 + ((1 / √2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a i : ℝ) / (40 : ℕ) * (2 * π))) = c (a i) := fun i ↦ by
      dsimp [c]
    simp_rw [hcast]
    rw [hprod_eq, Complex.ofReal_re]
    exact div_pos (by norm_num)
      (mul_pos (Complex.normSq_pos.mpr (hc_ne 13)) (Complex.normSq_pos.mpr (hc_ne 15)))
  have h1base : 1 < |1 / (1 / √2 : ℝ) ^ 40| := by rw [hbase]; norm_num
  have hbound : |Real.bbp 1 (1 / (1 / √2 : ℝ) ^ 40)
      (∑ i : Fin 6, (w i : ℝ) • Real.ctb 40 (1 / √2) (a i))| < 2 * π := by
    rw [Real.bbp_sum 1 h1base Finset.univ (fun i ↦ (w i : ℝ)) (fun i ↦ Real.ctb 40 (1 / √2) (a i))]
    have hterm : ∀ i : Fin 6,
        |(w i : ℝ) * Real.bbp 1 (1 / (1 / √2 : ℝ) ^ 40) (Real.ctb 40 (1 / √2) (a i))| ≤
          π / 4 := fun i ↦ by
      rw [← Real.arg_one_add_mul_exp_I_eq_bbp (b := 40) (by norm_num) ⟨20, rfl⟩ hrp hrl (a i)]
      have hwabs : |(w i : ℝ)| = 1 := by fin_cases i <;> norm_num [w]
      rw [abs_mul, hwabs, one_mul]
      refine abs_arg_one_add_inv_sqrt_two_mul_le _ ?_
      rw [show Complex.I * ((a i : ℝ) / (40 : ℕ) * (2 * π)) =
          (((a i : ℝ) / 40 * (2 * π) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    calc
      |∑ i : Fin 6, (w i : ℝ) *
          Real.bbp 1 (1 / (1 / √2 : ℝ) ^ 40) (Real.ctb 40 (1 / √2) (a i))|
          ≤ ∑ i : Fin 6, |(w i : ℝ) *
              Real.bbp 1 (1 / (1 / √2 : ℝ) ^ 40) (Real.ctb 40 (1 / √2) (a i))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 6, (π / 4) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 6 * (π / 4) := by simp
      _ < 2 * π := by linarith [Real.pi_pos]
  have hzero := Real.bbp_sum_eq_zero_of_prod_re_pos (b := 40) (by norm_num) ⟨20, rfl⟩
    hrp hrl a w him hre hbound
  rw [Real.bbp_sum 1 h1base Finset.univ (fun i ↦ (w i : ℝ)) (fun i ↦ Real.ctb 40 (1 / √2) (a i)),
    hbase] at hzero
  simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, a, w, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul] at hzero
  have h20 : Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 20) = 0 := by
    rw [bailey40_term20_zero, Real.bbp_zero_coeff]
  linarith

/-- Bailey's base-`2 ^ 20`, length-`40` null formula (with `2 ^ 20` prefactor and half-period term
`20`). -/
theorem bailey40_null_formula :
    0 = (2 ^ 20 : ℝ) * (Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 3) +
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 5) +
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 11) -
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 13) -
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 15) +
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 19) -
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 20)) := by
  rw [← bailey40_null_unscaled, mul_zero]

end Bailey40

/-! ### Adegoke's Formula (`\eqref{eq:zero}`) and Erratum 6 -/

section Adegoke

/-- Integer coefficient vector of Adegoke's base-`729`, length-`12` null formula. -/
def adegokeVec : Fin 12 → ℝ :=
  ![243, -243, -324, -81, 27, 0, -9, 9, 12, 3, -1, 0]

/-- Definitional unfolding of `adegokeVec`. -/
theorem adegokeVec_def :
    adegokeVec = ![243, -243, -324, -81, 27, 0, -9, 9, 12, 3, -1, 0] := by rfl

private lemma sin_nat_mul_pi_div_two (n : ℕ) :
    Real.sin ((n : ℝ) * (π / 2)) =
      if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else if n % 4 = 2 then 0 else -1 := by
  have hq : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hang : (n : ℝ) * (π / 2) =
      ((n % 4 : ℕ) : ℝ) * (π / 2) + ((n / 4 : ℕ) : ℤ) * (2 * π) := by
    conv_lhs => rw [hq]
    rw [Int.cast_natCast]; push_cast; ring
  rw [hang, Real.sin_add_int_mul_two_pi]
  have hm : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 4
  · simp
  · simp [Real.sin_pi_div_two]
  · simp only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    rw [show (2 : ℝ) * (π / 2) = π by ring, Real.sin_pi]
  · simp only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff]
    rw [show (3 : ℝ) * (π / 2) = π + π / 2 by ring, Real.sin_add, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_two]
    norm_num

private lemma sin_nat_mul_five_pi_div_six (n : ℕ) :
    Real.sin ((n : ℝ) * (5 * π / 6)) =
      Real.sin (((n % 12 : ℕ) : ℝ) * (5 * π / 6)) := by
  have hq : n = 12 * (n / 12) + n % 12 := (Nat.div_add_mod n 12).symm
  have hang : (n : ℝ) * (5 * π / 6) =
      ((n % 12 : ℕ) : ℝ) * (5 * π / 6) + ((5 * (n / 12) : ℕ) : ℤ) * (2 * π) := by
    conv_lhs => rw [hq]
    rw [Int.cast_natCast]; push_cast; ring
  rw [hang, Real.sin_add_int_mul_two_pi]

private lemma sin_five_pi_div_six_cases (m : ℕ) (hm : m < 12) :
    Real.sin ((m : ℝ) * (5 * π / 6)) =
      if m = 0 ∨ m = 6 then 0
      else if m = 1 ∨ m = 5 then 1 / 2
      else if m = 2 ∨ m = 4 then -(√3 / 2)
      else if m = 3 then 1
      else if m = 7 ∨ m = 11 then -(1 / 2)
      else if m = 8 ∨ m = 10 then √3 / 2
      else -1 := by
  have hpi6 : Real.sin (π / 6) = 1 / 2 := Real.sin_pi_div_six
  have hpi3 : Real.sin (π / 3) = √3 / 2 := Real.sin_pi_div_three
  have hpi2 : Real.sin (π / 2) = 1 := Real.sin_pi_div_two
  interval_cases m <;> norm_num
  · rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, hpi6]
  · rw [show 2 * (5 * π / 6) = 2 * π - π / 3 by ring, Real.sin_two_pi_sub, hpi3]
  · rw [show 3 * (5 * π / 6) = π / 2 + 1 * (2 * π) by ring,
      show (1 : ℝ) * (2 * π) = ((1 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, hpi2]
  · rw [show 4 * (5 * π / 6) = (π + π / 3) + 1 * (2 * π) by ring,
      show (1 : ℝ) * (2 * π) = ((1 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, Real.sin_add, Real.sin_pi, Real.cos_pi, hpi3]
    ring
  · rw [show 5 * (5 * π / 6) = π / 6 + 2 * (2 * π) by ring,
      show (2 : ℝ) * (2 * π) = ((2 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, hpi6]
  · rw [show 6 * (5 * π / 6) = π + 2 * (2 * π) by ring,
      show (2 : ℝ) * (2 * π) = ((2 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, Real.sin_pi]
  · rw [show 7 * (5 * π / 6) = -(π / 6) + 3 * (2 * π) by ring,
      show (3 : ℝ) * (2 * π) = ((3 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, Real.sin_neg, hpi6]
  · rw [show 8 * (5 * π / 6) = (π - π / 3) + 3 * (2 * π) by ring,
      show (3 : ℝ) * (2 * π) = ((3 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, Real.sin_pi_sub, hpi3]
  · rw [show 9 * (5 * π / 6) = -(π / 2) + 4 * (2 * π) by ring,
      show (4 : ℝ) * (2 * π) = ((4 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, Real.sin_neg, hpi2]
  · rw [show 10 * (5 * π / 6) = π / 3 + 4 * (2 * π) by ring,
      show (4 : ℝ) * (2 * π) = ((4 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, hpi3]
  · rw [show 11 * (5 * π / 6) = (π + π / 6) + 4 * (2 * π) by ring,
      show (4 : ℝ) * (2 * π) = ((4 : ℤ) : ℝ) * (2 * π) by norm_num,
      Real.sin_add_int_mul_two_pi, Real.sin_add, Real.sin_pi, Real.cos_pi, hpi6]
    ring

/-- Counterexample showing that scaling `Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5` by
`386 * √3` fails to equal `adegokeVec`, yielding `193` instead of `243` in coordinate `0`. -/
theorem adegoke_printed_coeff_counterexample :
    ((386 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5)) ≠ adegokeVec ∧
      ((386 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5)) 0 = 193 ∧
      adegokeVec 0 = 243 := by
  have hs3ne : √3 ≠ 0 := by positivity
  have h0 : ((386 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5)) 0 = 193 := by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Real.ctb_apply, Fin.val_zero, zero_add,
      pow_one, pow_zero, mul_one]
    rw [show (((0 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)) = π / 2 by
        push_cast; ring,
      show (((0 : ℕ) : ℝ) + 1) * (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)) = 5 * π / 6 by
        push_cast; ring,
      Real.sin_pi_div_two, show (5 * π / 6 : ℝ) = π - π / 6 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
    field_simp [hs3ne]
    norm_num
  have ha0 : adegokeVec 0 = 243 := by rw [adegokeVec_def]; norm_num
  refine ⟨fun h ↦ ?_, h0, ha0⟩
  have heq := congrFun h 0
  rw [h0, ha0] at heq
  norm_num at heq

/-- Repaired Adegoke vector identity: scaling `Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5`
by `486 * √3` yields the exact integer vector `adegokeVec`. -/
theorem adegoke_ctb_repaired_eq :
    (486 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5) = adegokeVec := by
  have hsq3 : (√3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs3ne : √3 ≠ 0 := by positivity
  rw [adegokeVec_def]
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Real.ctb_apply]
  rw [show ((j.1 : ℝ) + 1) * (((3 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)) =
      ((j.1 + 1 : ℕ) : ℝ) * (π / 2) by push_cast; ring,
    show ((j.1 : ℝ) + 1) * (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)) =
      ((j.1 + 1 : ℕ) : ℝ) * (5 * π / 6) by push_cast; ring,
    sin_nat_mul_pi_div_two, sin_nat_mul_five_pi_div_six, div_pow, one_pow,
    sqrt_pow_eq (by norm_num : (0 : ℝ) ≤ 3)]
  fin_cases j <;>
    rw [sin_five_pi_div_six_cases _ (by norm_num)] <;>
    norm_num <;>
    (field_simp [hs3ne]; nlinarith [hsq3])

/-- Collinearity and proportionality explaining Adegoke's null formula:
`1 + (1 / √3) * exp (I * (5 / 6 * π)) = (1 / 2) • (1 + (1 / √3) * exp (I * (π / 2)))`, and both
points have principal argument `π / 6` and are `ℝ`-collinear with `0`. -/
theorem adegoke_collinear :
    let C3 : ℂ := 1 + ((1 / √3 : ℝ) : ℂ) * Complex.exp (Complex.I * (π / 2))
    let C5 : ℂ := 1 + ((1 / √3 : ℝ) : ℂ) * Complex.exp (Complex.I * ((5 : ℝ) / 6 * π))
    C5 = (1 / 2 : ℝ) • C3 ∧
      Collinear ℝ ({(0 : ℂ), C3, C5} : Set ℂ) ∧
      Complex.arg C3 = π / 6 ∧
      Complex.arg C5 = π / 6 := by
  intro C3 C5
  have hsq3 : (√3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs3ne : √3 ≠ 0 := by positivity
  have hC3 : C3 = 1 + ((1 / √3 : ℝ) : ℂ) * Complex.I := by
    dsimp [C3]
    rw [show Complex.I * ((π : ℂ) / 2) = (π : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hC5 : C5 = (1 / 2 : ℝ) • C3 := by
    dsimp [C5]
    rw [hC3, show Complex.I * ((5 : ℂ) / 6 * (π : ℂ)) =
        (((5 : ℝ) / 6 * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (5 : ℝ) / 6 * π = π - π / 6 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      field_simp [hs3ne]
      nlinarith [hsq3]
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      field_simp [hs3ne]
      norm_num
  have hcol : Collinear ℝ ({(0 : ℂ), C3, C5} : Set ℂ) := by
    rw [collinear_iff_of_mem (Set.mem_insert (0 : ℂ) _)]
    refine ⟨C3, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1 / 2, by simp [hC5]⟩
  have harg3 : Complex.arg C3 = π / 6 := by
    have hpolar : C3 = (2 / √3 : ℝ) • Complex.exp (((π / 6 : ℝ) : ℂ) * Complex.I) := by
      rw [hC3, Complex.real_smul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_six, Real.sin_pi_div_six]
      apply Complex.ext <;> simp; field_simp [hs3ne]; nlinarith [hsq3]
    rw [hpolar]
    exact arg_of_pos_smul_exp (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have harg5 : Complex.arg C5 = π / 6 := by
    rw [hC5, Complex.real_smul, Complex.arg_real_mul _ (by norm_num), harg3]
  exact ⟨hC5, hcol, harg3, harg5⟩

private lemma adegoke_bbp_eq :
    Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 3) = π / 6 ∧
      Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 5) = π / 6 := by
  have hbase : (1 : ℝ) / (1 / √3 : ℝ) ^ 12 = 3 ^ 6 := by
    simpa [show 2 * 6 = 12 by norm_num] using one_div_inv_sqrt_pow_two_mul (a := 3) (by norm_num) 6
  have h3 := Real.arg_one_add_mul_exp_I_eq_bbp (b := 12) (by norm_num) ⟨6, rfl⟩
    (inv_sqrt_pos (a := 3) (by norm_num)) (inv_sqrt_lt_one (a := 3) (by norm_num)) 3
  have h5 := Real.arg_one_add_mul_exp_I_eq_bbp (b := 12) (by norm_num) ⟨6, rfl⟩
    (inv_sqrt_pos (a := 3) (by norm_num)) (inv_sqrt_lt_one (a := 3) (by norm_num)) 5
  rw [hbase] at h3 h5
  have harg3 : Complex.arg (1 + ((1 / √3 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((3 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)))) = π / 6 := by
    rw [show (((3 : ℤ) : ℝ) / (12 : ℕ) * (2 * π) : ℂ) = (π : ℂ) / 2 by push_cast; ring]
    exact adegoke_collinear.2.2.1
  have harg5 : Complex.arg (1 + ((1 / √3 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π)))) = π / 6 := by
    rw [show (((5 : ℤ) : ℝ) / (12 : ℕ) * (2 * π) : ℂ) = ((5 : ℝ) / 6 * π : ℂ) by
      push_cast; ring]
    exact adegoke_collinear.2.2.2
  exact ⟨h3.symm.trans harg3, h5.symm.trans harg5⟩

/-- Base-`3 ^ 6`, length-`12` null relation with prefactor `386 * √3` (true in `ℝ` because the
parenthesized difference vanishes). -/
theorem adegoke_null_formula_printed :
    0 = (386 * √3 : ℝ) * (Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 3) -
      Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 5)) := by
  rw [adegoke_bbp_eq.1, adegoke_bbp_eq.2]
  ring

/-- Base-`3 ^ 6`, length-`12` null relation with the integer-clearing prefactor `486 * √3`. -/
theorem adegoke_null_formula_repaired :
    0 = (486 * √3 : ℝ) * (Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 3) -
      Real.bbp 1 (3 ^ 6) (Real.ctb 12 (1 / √3) 5)) := by
  rw [adegoke_bbp_eq.1, adegoke_bbp_eq.2]
  ring

/-- Pure integer-coefficient form of Adegoke's base-`729`, length-`12` null formula. -/
theorem adegoke_null_formula_integer :
    0 = Real.bbp 1 729 adegokeVec := by
  have hb : (1 : ℝ) < |(729 : ℝ)| := by norm_num
  rw [← adegoke_ctb_repaired_eq, Real.bbp_smul 1 hb, Real.bbp_sub 1 hb,
    show (729 : ℝ) = 3 ^ 6 by norm_num]
  exact adegoke_null_formula_repaired

end Adegoke

/-! ### New `√3 * π` Formula -/

section SqrtThreePi

/-- Integer coefficient vector `A` of the base-`2 ^ 12`, length-`24` BBP-type formula for
`√3 * π`. -/
def sqrtThreePiVec : Fin 24 → ℝ :=
  ![2 ^ 11, 0, 0, 2 ^ 10, 2 ^ 9, 0, 2 ^ 8, 2 ^ 8, 0, 0, 2 ^ 6, 0,
    -(2 ^ 5), 0, 0, -(2 ^ 4), -(2 ^ 3), 0, -(2 ^ 2), -(2 ^ 2), 0, 0, -1, 0]

/-- Definitional unfolding of `sqrtThreePiVec`. -/
theorem sqrtThreePiVec_def :
    sqrtThreePiVec =
      ![2 ^ 11, 0, 0, 2 ^ 10, 2 ^ 9, 0, 2 ^ 8, 2 ^ 8, 0, 0, 2 ^ 6, 0,
        -(2 ^ 5), 0, 0, -(2 ^ 4), -(2 ^ 3), 0, -(2 ^ 2), -(2 ^ 2), 0, 0, -1, 0] := by rfl

private lemma sin_nat_mul_two_pi_div_three (n : ℕ) :
    Real.sin ((n : ℝ) * (2 * π / 3)) =
      if n % 3 = 0 then 0 else if n % 3 = 1 then √3 / 2 else -(√3 / 2) := by
  have hq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hang : (n : ℝ) * (2 * π / 3) =
      ((n % 3 : ℕ) : ℝ) * (2 * π / 3) + ((n / 3 : ℕ) : ℤ) * (2 * π) := by
    conv_lhs => rw [hq]
    rw [Int.cast_natCast]; push_cast; ring
  rw [hang, Real.sin_add_int_mul_two_pi]
  have hm : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 3
  · simp
  · simp only [Nat.cast_one, one_mul, one_ne_zero, ↓reduceIte]
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  · simp only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    rw [show (2 : ℝ) * (2 * π / 3) = π + π / 3 by ring, Real.sin_add, Real.sin_pi,
      Real.cos_pi, Real.sin_pi_div_three]
    ring

private lemma cos_nat_mul_pi_div_four (n : ℕ) :
    Real.cos ((n : ℝ) * (π / 4)) =
      if n % 8 = 0 then 1
      else if n % 8 = 1 ∨ n % 8 = 7 then √2 / 2
      else if n % 8 = 2 ∨ n % 8 = 6 then 0
      else if n % 8 = 3 ∨ n % 8 = 5 then -(√2 / 2)
      else -1 := by
  have hq : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  have hang : (n : ℝ) * (π / 4) =
      ((n % 8 : ℕ) : ℝ) * (π / 4) + ((n / 8 : ℕ) : ℤ) * (2 * π) := by
    conv_lhs => rw [hq]
    rw [Int.cast_natCast]; push_cast; ring
  rw [hang, Real.cos_add_int_mul_two_pi]
  have hm : n % 8 < 8 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 8 <;> norm_num [Real.cos_pi_div_four]
  · rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
  · rw [show (3 : ℝ) * (π / 4) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  · rw [show (4 : ℝ) * (π / 4) = π by ring, Real.cos_pi]
  · rw [show (5 : ℝ) * (π / 4) = π + π / 4 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_four]
    ring
  · rw [show (6 : ℝ) * (π / 4) = π + π / 2 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_two]
    ring
  · rw [show (7 : ℝ) * (π / 4) = 2 * π - π / 4 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_four]

/-- Circle-to-BBP form of the new `√3 * π` identity:
`√3 * π = (3 * √3) * (bbp 1 (2 ^ 12) (ctb 24 (1 / √2) 5) + bbp 1 (2 ^ 12) (ctb 24 (1 / √2) 11))`. -/
theorem sqrt_three_pi_ctb_formula :
    √3 * π = (3 * √3) * (Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 5) +
      Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 11)) := by
  rw [lafont_null_eq.1, lafont_null_eq.2]
  ring

/-- Vector expansion showing `(9 / 2 ^ 12) • sqrtThreePiVec` equals
`(3 * √3) • (Real.ctb 24 (1 / √2) 5 + Real.ctb 24 (1 / √2) 11)`. -/
theorem sqrt_three_pi_vec_eq :
    (9 / (2 ^ 12 : ℝ)) • sqrtThreePiVec =
      (3 * √3) • (Real.ctb 24 (1 / √2) 5 + Real.ctb 24 (1 / √2) 11) := by
  have hsq2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq3 : (√3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs2ne : √2 ≠ 0 := by positivity
  rw [sqrtThreePiVec_def]
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Real.ctb_apply]
  have hsin_sum :
      Real.sin (((j.1 : ℝ) + 1) * (((5 : ℤ) : ℝ) / (24 : ℕ) * (2 * π))) +
      Real.sin (((j.1 : ℝ) + 1) * (((11 : ℤ) : ℝ) / (24 : ℕ) * (2 * π))) =
      2 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * (2 * π / 3)) *
        Real.cos (((j.1 + 1 : ℕ) : ℝ) * (π / 4)) := by
    rw [Real.sin_add_sin]
    have h1 : (((j.1 : ℝ) + 1) * (((5 : ℤ) : ℝ) / (24 : ℕ) * (2 * π)) +
        ((j.1 : ℝ) + 1) * (((11 : ℤ) : ℝ) / (24 : ℕ) * (2 * π))) / 2 =
        ((j.1 + 1 : ℕ) : ℝ) * (2 * π / 3) := by push_cast; ring
    have h2 : (((j.1 : ℝ) + 1) * (((5 : ℤ) : ℝ) / (24 : ℕ) * (2 * π)) -
        ((j.1 : ℝ) + 1) * (((11 : ℤ) : ℝ) / (24 : ℕ) * (2 * π))) / 2 =
        -(((j.1 + 1 : ℕ) : ℝ) * (π / 4)) := by push_cast; ring
    rw [h1, h2, Real.cos_neg]
  have hrhs :
      (3 * √3) * ((1 / √2) ^ (j.1 + 1) * (-1) ^ j.1 *
          Real.sin (((j.1 : ℝ) + 1) * (((5 : ℤ) : ℝ) / (24 : ℕ) * (2 * π))) +
        (1 / √2) ^ (j.1 + 1) * (-1) ^ j.1 *
          Real.sin (((j.1 : ℝ) + 1) * (((11 : ℤ) : ℝ) / (24 : ℕ) * (2 * π)))) =
      (3 * √3) * ((1 / √2) ^ (j.1 + 1) * (-1) ^ j.1 *
        (2 * Real.sin (((j.1 + 1 : ℕ) : ℝ) * (2 * π / 3)) *
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * (π / 4)))) := by
    rw [← mul_add, hsin_sum]
  rw [hrhs, sin_nat_mul_two_pi_div_three, cos_nat_mul_pi_div_four, div_pow, one_pow,
    sqrt_pow_eq (by norm_num : (0 : ℝ) ≤ 2)]
  fin_cases j <;>
    norm_num <;>
    (field_simp [hs2ne]; nlinarith [hsq2, hsq3])

/-- New base-`2 ^ 12`, length-`24` BBP-type formula for `√3 * π`:
`√3 * π = (9 / 2 ^ 12) * Real.bbp 1 (2 ^ 12) sqrtThreePiVec`. -/
theorem sqrt_three_pi_formula :
    √3 * π = (9 / (2 ^ 12 : ℝ)) * Real.bbp 1 (2 ^ 12) sqrtThreePiVec := by
  have hb : (1 : ℝ) < |(2 ^ 12 : ℝ)| := by norm_num
  have hbbp := congrArg (Real.bbp 1 (2 ^ 12)) sqrt_three_pi_vec_eq
  rw [Real.bbp_smul 1 hb, Real.bbp_smul 1 hb, Real.bbp_add 1 hb] at hbbp
  rw [hbbp, ← sqrt_three_pi_ctb_formula]

end SqrtThreePi

/-! ### Joint Intended-Domain Non-Vacuity -/

section Witness

/-- Joint intended-domain non-vacuity witness across the integer-base BBP identities:
nontriviality of Lafont's difference (`ctb 24 (1 / √2) 5 ≠ ctb 24 (1 / √2) 11` and nonzero
`π / 6` BBP values), Bailey-40's nonzero term `ctb 40 (1 / √2) 3` and nonzero `bbp` value,
Adegoke's nonzero `adegokeVec`, the `386 * √3` vs `486 * √3` scaling mismatch, and the nonzero
`√3 * π` BBP series `Real.bbp 1 (2 ^ 12) sqrtThreePiVec ≠ 0`. -/
theorem integer_bases_intended_domain_witness :
    Real.ctb 24 (1 / √2) 5 ≠ 0 ∧
      Real.ctb 24 (1 / √2) 11 ≠ 0 ∧
      Real.ctb 24 (1 / √2) 5 ≠ Real.ctb 24 (1 / √2) 11 ∧
      Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 5) ≠ 0 ∧
      Real.ctb 40 (1 / √2) 3 ≠ 0 ∧
      Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 3) ≠ 0 ∧
      adegokeVec ≠ 0 ∧
      ((386 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5)) ≠ adegokeVec ∧
      (486 * √3 : ℝ) • (Real.ctb 12 (1 / √3) 3 - Real.ctb 12 (1 / √3) 5) = adegokeVec ∧
      sqrtThreePiVec ≠ 0 ∧
      Real.bbp 1 (2 ^ 12) sqrtThreePiVec ≠ 0 := by
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have h24_5_ne : Real.ctb 24 (1 / √2) 5 ≠ 0 := by
    intro h
    have hbbp := congrArg (Real.bbp 1 (2 ^ 12)) h
    rw [Real.bbp_zero_coeff, lafont_null_eq.1] at hbbp
    linarith
  have h24_11_ne : Real.ctb 24 (1 / √2) 11 ≠ 0 := by
    intro h
    have hbbp := congrArg (Real.bbp 1 (2 ^ 12)) h
    rw [Real.bbp_zero_coeff, lafont_null_eq.2] at hbbp
    linarith
  have h24_diff_ne : Real.ctb 24 (1 / √2) 5 ≠ Real.ctb 24 (1 / √2) 11 := by
    intro h
    have h0 := congrFun h 0
    rw [Real.ctb_apply, Real.ctb_apply] at h0
    rw [show (((0 : Fin 24).1 : ℝ) + 1) * (((5 : ℤ) : ℝ) / (24 : ℕ) * (2 * π)) =
        (5 : ℝ) / 12 * π by norm_num; ring,
      show (((0 : Fin 24).1 : ℝ) + 1) * (((11 : ℤ) : ℝ) / (24 : ℕ) * (2 * π)) =
        (11 : ℝ) / 12 * π by norm_num; ring,
      sin_five_pi_div_twelve, sin_eleven_pi_div_twelve] at h0
    have hpow_ne : (1 / √2 : ℝ) ^ (0 + 1) * (-1) ^ 0 ≠ 0 := by positivity
    have hsin_eq := mul_left_cancel₀ hpow_ne h0
    have h_eq := mul_left_cancel₀ (by positivity : √2 / 2 ≠ 0) hsin_eq
    linarith
  have hbbp24_ne : Real.bbp 1 (2 ^ 12) (Real.ctb 24 (1 / √2) 5) ≠ 0 := by
    rw [lafont_null_eq.1]
    positivity
  have h40_3_bbp_ne : Real.bbp 1 (2 ^ 20) (Real.ctb 40 (1 / √2) 3) ≠ 0 := by
    have hbase : (1 : ℝ) / (1 / √2 : ℝ) ^ 40 = 2 ^ 20 := by
      simpa [show 2 * 20 = 40 by norm_num] using
        one_div_inv_sqrt_pow_two_mul (a := 2) (by norm_num) 20
    have harg := Real.arg_one_add_mul_exp_I_eq_bbp (b := 40) (by norm_num) ⟨20, rfl⟩
      (inv_sqrt_pos (a := 2) (by norm_num)) (inv_sqrt_lt_one (a := 2) (by norm_num)) 3
    rw [hbase] at harg
    rw [← harg]
    have him_pos : 0 < (1 + ((1 / √2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((3 : ℤ) : ℝ) / (40 : ℕ) * (2 * π)))).im := by
      rw [show Complex.I * (((3 : ℤ) : ℝ) / (40 : ℕ) * (2 * π)) =
          (((3 * π / 20 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      ring_nf
      exact mul_pos (by positivity)
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))
    intro hz
    have hre_nonneg := (Complex.arg_eq_zero_iff.mp hz).2
    linarith
  have h40_3_ne : Real.ctb 40 (1 / √2) 3 ≠ 0 := by
    intro h
    rw [h, Real.bbp_zero_coeff] at h40_3_bbp_ne
    exact h40_3_bbp_ne rfl
  have hadegoke_ne : adegokeVec ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [adegoke_printed_coeff_counterexample.2.2, Pi.zero_apply] at h0
    norm_num at h0
  have hvec_ne : sqrtThreePiVec ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [sqrtThreePiVec_def, Matrix.cons_val_zero, Pi.zero_apply] at h0
    norm_num at h0
  have hbbp_s3_ne : Real.bbp 1 (2 ^ 12) sqrtThreePiVec ≠ 0 := by
    intro h
    have hf := sqrt_three_pi_formula
    rw [h, mul_zero] at hf
    have hpos : 0 < √3 * π := mul_pos (by positivity) hpi_pos
    linarith
  exact ⟨h24_5_ne, h24_11_ne, h24_diff_ne, hbbp24_ne, h40_3_ne, h40_3_bbp_ne,
    hadegoke_ne, adegoke_printed_coeff_counterexample.1, adegoke_ctb_repaired_eq,
    hvec_ne, hbbp_s3_ne⟩

end Witness

end Papers.arxiv_2208_07696
