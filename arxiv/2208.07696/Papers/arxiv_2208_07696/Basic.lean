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
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Complex.Angle

/-!
# Foundations of the Circle-to-BBP Method (`arXiv:2208.07696v1`, Sections 1–2)

Formalizes Sections 1 and 2 of S. Kristensen and O. Mathiasen, *"BBP-type formulas --- an
elementary approach"* (`arXiv:2208.07696v1`, `main.tex`,
lines 108–222), building on the reusable BBP and Circle-to-BBP theory in
`PaperLib.Analysis.SpecialFunctions.BBPFormula`.

## Main declarations

* `Papers.arxiv_2208_07696.classical_bbp_pi`,
  `Papers.arxiv_2208_07696.classical_bbp_pi_tsum`: the classical base-$16$, length-$8$
  Bailey--Borwein--Plouffe formula for $\pi$ in `Real.bbp` and explicit series forms.
* `Papers.arxiv_2208_07696.bbp_nat_eq`, `Papers.arxiv_2208_07696.summable_bbp_nat`,
  `Papers.arxiv_2208_07696.hasSum_bbp_nat`,
  `Papers.arxiv_2208_07696.not_summable_bbp_nat_one`: natural-number bridge to `Real.bbp`,
  convergence for `1 < b`, and divergence sharpness at `b = 1`.
* `Papers.arxiv_2208_07696.thm_main`, `Papers.arxiv_2208_07696.odd_base_sharpness`: the main
  Circle-to-BBP identity for `Complex.arg (1 + r * exp (I * θ))` with even positive denominator
  `b` and `0 < r < 1`, together with an odd-base sharpness counterexample at `b = 3`.
* `Papers.arxiv_2208_07696.log_norm_bbp_remark`,
  `Papers.arxiv_2208_07696.log_two_bbp_formula`: the real-part cosine Circle-to-BBP identity
  for `Real.log ‖1 + r * exp (I * θ)‖` and its specialization at `(r, a, b) = (1 / √2, 3, 8)`
  yielding a base-$16$, length-$8$ BBP formula for `Real.log 2`.
* `Papers.arxiv_2208_07696.ferguson_bailey_arno_example`,
  `Papers.arxiv_2208_07696.triangle_circle_geometry`,
  `Papers.arxiv_2208_07696.ferguson_triangle_isosceles`: the Ferguson--Bailey--Arno formula for
  `π / 4` and the genuine Euclidean triangle geometry (`InnerProductGeometry.angle`,
  `Metric.sphere`, `dist` on `ℂ`) interpreting `A = 0`, `B = 1`, `C = 1 + r * exp (I * θ)` and
  the isosceles right triangle at `(r, θ) = (1 / √2, 3 * π / 4)`.
* `Papers.arxiv_2208_07696.bbpLinear`, `Papers.arxiv_2208_07696.bbpLinear_apply`,
  `Papers.arxiv_2208_07696.bbp_isLinearMap`, `Papers.arxiv_2208_07696.bbp_add`,
  `Papers.arxiv_2208_07696.bbp_smul`: `ℝ`-linearity of `Real.bbp d b` on `Fin n → ℝ` for
  `1 < b`.
* `Papers.arxiv_2208_07696.ctb_mem_def`, `Papers.arxiv_2208_07696.ctb_mem_arg_eq`,
  `Papers.arxiv_2208_07696.lemma3_periodic`, `Papers.arxiv_2208_07696.lemma3_zero`,
  `Papers.arxiv_2208_07696.lemma3_half`, `Papers.arxiv_2208_07696.lemma3_reflection_int`,
  `Papers.arxiv_2208_07696.lemma3_reflection_nat`,
  `Papers.arxiv_2208_07696.ctb_nat_sub_sharpness`: explicit Circle-to-BBP map characterization
  on `ℝ × ℕ`, `b`-periodicity, reflection and vanishing symmetries (with the `a ≤ b`
  natural-subtraction guard), and a counterexample at `(b, a, r) = (4, 5, 1 / 2)` when `a > b`.
* `Papers.arxiv_2208_07696.basic_intended_domain_witness`: concrete joint intended-domain
  non-vacuity witness at `(d, b, r, a) = (1, 8, 1 / √2, 3)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.07696v1`, lines 108–222):

* Eq. `\eqref{eq:BBP}` (lines 111–113, 127–129): `Papers.arxiv_2208_07696.classical_bbp_pi`,
  `Papers.arxiv_2208_07696.classical_bbp_pi_tsum`.
* Definition 1 (lines 118–124): `Papers.arxiv_2208_07696.bbp_nat_eq`,
  `Papers.arxiv_2208_07696.summable_bbp_nat`, `Papers.arxiv_2208_07696.hasSum_bbp_nat`,
  `Papers.arxiv_2208_07696.not_summable_bbp_nat_one`.
* Theorem 1 (`\label{thm:main}`, lines 142–149): `Papers.arxiv_2208_07696.thm_main`,
  `Papers.arxiv_2208_07696.odd_base_sharpness`.
* Real-part logarithm remark and $\log 2$ example (line 171):
  `Papers.arxiv_2208_07696.log_norm_bbp_remark`,
  `Papers.arxiv_2208_07696.log_two_bbp_formula`.
* Ferguson--Bailey--Arno example and Figure 1 (`\label{fig:triangle1}`, lines 173–197):
  `Papers.arxiv_2208_07696.ferguson_bailey_arno_example`,
  `Papers.arxiv_2208_07696.triangle_circle_geometry`,
  `Papers.arxiv_2208_07696.ferguson_triangle_isosceles`.
* Lemma 2 (lines 201–203): `Papers.arxiv_2208_07696.bbpLinear`,
  `Papers.arxiv_2208_07696.bbpLinear_apply`, `Papers.arxiv_2208_07696.bbp_isLinearMap`,
  `Papers.arxiv_2208_07696.bbp_add`, `Papers.arxiv_2208_07696.bbp_smul`.
* Definition of $\mathrm{CTB}_b$ and Lemma 3 (lines 207–221):
  `Papers.arxiv_2208_07696.ctb_mem_def`, `Papers.arxiv_2208_07696.ctb_mem_arg_eq`,
  `Papers.arxiv_2208_07696.lemma3_periodic`, `Papers.arxiv_2208_07696.lemma3_zero`,
  `Papers.arxiv_2208_07696.lemma3_half`, `Papers.arxiv_2208_07696.lemma3_reflection_int`,
  `Papers.arxiv_2208_07696.lemma3_reflection_nat`,
  `Papers.arxiv_2208_07696.ctb_nat_sub_sharpness`.

## Formalization Notes

* Line 179 of `main.tex` (`arXiv:2208.07696v1`) contains a minor
  prose slip, writing the angle at $B = 1$ in the triangle $(A, B, C) = (0, 1, 1 + r e^{i\theta})$
  as $\pi - 2\theta\pi$ (conflating $\theta = \frac{a}{b} 2\pi$ with $\frac{a}{b}$). The true
  unoriented angle at $B$ for $\theta \in (0, \pi)$ is $\pi - \theta$, as proved in
  `Papers.arxiv_2208_07696.triangle_circle_geometry`.
-/

public section

namespace Papers.arxiv_2208_07696

open scoped Real

/-! ### Classical BBP formula and Definition 1 -/

section Introduction

/-- The classical base-`16`, length-`8` Bailey--Borwein--Plouffe formula for `π`. -/
theorem classical_bbp_pi :
    π = Real.bbp 1 16 ![4, 0, 0, -2, -1, -1, 0, 0] :=
  Real.pi_eq_bbp_sixteen_eight

/-- Explicit series form of the classical Bailey--Borwein--Plouffe formula for `π`. -/
theorem classical_bbp_pi_tsum :
    π = ∑' k : ℕ, (1 / (16 : ℝ) ^ k) *
      (4 / (8 * (k : ℝ) + 1) + (-2) / (8 * (k : ℝ) + 4) +
        (-1) / (8 * (k : ℝ) + 5) + (-1) / (8 * (k : ℝ) + 6)) := by
  rw [Real.pi_eq_tsum_sixteen_eight]
  refine tsum_congr fun k ↦ ?_
  ring

/-- Bridge identity identifying `Real.bbp d (b : ℝ) A` with the `1`-indexed BBP series over
natural-number parameters `d, b, n : ℕ`. -/
theorem bbp_nat_eq (d b n : ℕ) (A : Fin n → ℝ) :
    Real.bbp d (b : ℝ) A =
      ∑' k : ℕ, ((b : ℝ) ^ k)⁻¹ *
        ∑ j : Fin n, A j / (((k * n + (j.1 + 1) : ℕ) : ℝ) ^ d) := by
  rw [Real.bbp_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rfl

/-- Convergence of the `1`-indexed BBP series over natural-number parameters when `1 < b`. -/
theorem summable_bbp_nat (d : ℕ) {b : ℕ} (hb : 1 < b) {n : ℕ} (A : Fin n → ℝ) :
    Summable (fun k : ℕ ↦
      ((b : ℝ) ^ k)⁻¹ * ∑ j : Fin n, A j / (((k * n + (j.1 + 1) : ℕ) : ℝ) ^ d)) := by
  have hb' : 1 < |(b : ℝ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg b)]
    exact_mod_cast hb
  refine (Real.summable_bbp d hb' A).congr fun k ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rfl

/-- `HasSum` form of the `1`-indexed BBP series over natural-number parameters when `1 < b`. -/
theorem hasSum_bbp_nat (d : ℕ) {b : ℕ} (hb : 1 < b) {n : ℕ} (A : Fin n → ℝ) :
    HasSum (fun k : ℕ ↦
      ((b : ℝ) ^ k)⁻¹ * ∑ j : Fin n, A j / (((k * n + (j.1 + 1) : ℕ) : ℝ) ^ d))
      (Real.bbp d (b : ℝ) A) := by
  rw [bbp_nat_eq]
  exact (summable_bbp_nat d hb A).hasSum

/-- Sharpness witness for `1 < b`: at `b = 1`, the degree-`1`, length-`1` BBP series with
coefficient `![1]` diverges. -/
theorem not_summable_bbp_nat_one :
    ¬ Summable (fun k : ℕ ↦
      (((1 : ℕ) : ℝ) ^ k)⁻¹ *
        ∑ j : Fin 1, (![1] : Fin 1 → ℝ) j / (((k * 1 + (j.1 + 1) : ℕ) : ℝ) ^ 1)) := by
  intro h
  refine Real.not_summable_bbp_one (h.congr fun k ↦ ?_)
  congr 1
  · norm_num
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rfl

end Introduction

/-! ### Main Circle-to-BBP theorem and real-part logarithm identity -/

section MainTheorem

/-- For a positive even integer `b`, `0 < r < 1`, and `a : ℤ`, `Complex.arg (1 + r * exp (I * θ))`
with `θ = a / b * (2 * π)` equals the degree-`1`, base-`1 / r ^ b` BBP series with signed sine
coefficients `r ^ (j + 1) * (-1) ^ (j + 2) * Real.sin ((j + 1) * θ)`, and equivalently with
`Real.ctb b r a`. -/
theorem thm_main {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (a : ℤ) :
    Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) =
        Real.bbp 1 (1 / r ^ b) (fun j : Fin b ↦
          r ^ (j.1 + 1) * (-1 : ℝ) ^ (j.1 + 2) *
            Real.sin (((j.1 + 1 : ℕ) : ℝ) * ((a : ℝ) / b * (2 * π)))) ∧
      Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) =
        Real.bbp 1 (1 / r ^ b) (Real.ctb b r a) := by
  have hctb : Real.bbp 1 (1 / r ^ b) (Real.ctb b r a) =
      Real.bbp 1 (1 / r ^ b) (fun j : Fin b ↦
        r ^ (j.1 + 1) * (-1 : ℝ) ^ (j.1 + 2) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * ((a : ℝ) / b * (2 * π)))) := by
    congr 1
    ext j
    have hsign : (-1 : ℝ) ^ (j.1 + 2) = (-1 : ℝ) ^ j.1 := by rw [pow_add]; norm_num
    rw [Real.ctb_apply, hsign]
    push_cast
    ring
  have harg := Real.arg_one_add_mul_exp_I_eq_bbp hb h2 hr0 hr1 a
  exact ⟨harg.trans hctb, harg⟩

/-- Sharpness of the even-base hypothesis: there exist positive odd `b`, `r ∈ (0, 1)`, and
`a : ℤ` for which the positive-base Circle-to-BBP argument identity fails. -/
theorem odd_base_sharpness :
    ∃ (b : ℕ) (r : ℝ) (a : ℤ), 0 < b ∧ ¬ Even b ∧ 0 < r ∧ r < 1 ∧
      Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) ≠
        Real.bbp 1 (1 / r ^ b) (Real.ctb b r a) :=
  ⟨3, 1 / 2, 1, by norm_num, by decide, by norm_num, by norm_num,
    Real.not_arg_one_add_mul_exp_I_eq_bbp_odd⟩

/-- Real-part Circle-to-BBP identity: for a positive even integer `b`, `0 < r < 1`, and `a : ℤ`,
`Real.log ‖1 + r * exp (I * (a / b * (2 * π)))‖` equals both
`(1 / 2) * Real.log (1 + r ^ 2 + 2 * r * Real.cos (a / b * (2 * π)))` and the cosine BBP series
`Real.bbp 1 (1 / r ^ b) (Real.ctbCos b r a)`. -/
theorem log_norm_bbp_remark {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (a : ℤ) :
    Real.log ‖1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))‖ =
        (1 / 2) * Real.log (1 + r ^ 2 + 2 * r * Real.cos ((a : ℝ) / b * (2 * π))) ∧
      Real.log ‖1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))‖ =
        Real.bbp 1 (1 / r ^ b) (Real.ctbCos b r a) := by
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  have h1 := Real.log_norm_one_add_mul_exp_I_eq hr_abs ((a : ℝ) / b * (2 * π))
  have h2_eq := Real.log_norm_one_add_mul_exp_I_eq_bbp hb h2 hr0 hr1 a
  refine ⟨?_, h2_eq⟩
  convert h1 using 2
  push_cast
  rfl

private lemma one_div_sqrt_two_pos : (0 : ℝ) < 1 / √2 := by positivity

private lemma one_div_sqrt_two_lt_one : (1 / √2 : ℝ) < 1 := by
  rw [div_lt_one (by positivity)]
  calc
    (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ < √2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma one_div_sqrt_two_pow_eight : (1 / √2 : ℝ) ^ 8 = 1 / 16 := by
  have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  calc
    (1 / √2 : ℝ) ^ 8 = ((1 / √2 : ℝ) ^ 2) ^ 4 := by ring
    _ = (1 / 2 : ℝ) ^ 4 := by rw [hsq]
    _ = 1 / 16 := by norm_num

private lemma cos_three_pi_div_four : Real.cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

private lemma sin_three_pi_div_four : Real.sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma ctbCos_eight_three :
    (-2 : ℝ) • Real.ctbCos 8 (1 / √2) 3 = ![1, 0, -1 / 2, -1 / 2, -1 / 4, 0, 1 / 8, 1 / 8] := by
  have hsq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : (√2) ^ 6 = (8 : ℝ) := by
    calc (√2) ^ 6 = ((√2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hsq]; norm_num
  have h8 : (√2) ^ 8 = (16 : ℝ) := by
    calc (√2) ^ 8 = ((√2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [hsq]; norm_num
  have hcos_neg_pi_div_4 : Real.cos (-(π / 4)) = √2 / 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_four]
  have hcos_neg_pi_div_2 : Real.cos (-(π / 2)) = 0 := by
    rw [Real.cos_neg, Real.cos_pi_div_two]
  have hcos_neg_three_pi_div_4 : Real.cos (-(3 * π / 4)) = -(√2 / 2) := by
    rw [Real.cos_neg, cos_three_pi_div_four]
  have h2pi : ∀ (x : ℝ) (k : ℤ), Real.cos (x + (k : ℝ) * (2 * π)) = Real.cos x :=
    fun x k ↦ Real.cos_add_int_mul_two_pi x k
  ext j
  fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul, Real.ctbCos_apply]
  · rw [show (((0 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        3 * π / 4 by norm_num; ring, cos_three_pi_div_four]
    norm_num; field_simp
  · rw [show (((1 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        -(π / 2) + ((1 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, hcos_neg_pi_div_2]
    norm_num
  · rw [show (((2 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        π / 4 + ((1 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.cos_pi_div_four]
    norm_num; field_simp; nlinarith [hsq]
  · rw [show (((3 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        π + ((1 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.cos_pi]
    norm_num; field_simp; nlinarith [hsq]
  · rw [show (((4 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        -(π / 4) + ((2 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, hcos_neg_pi_div_4]
    norm_num; field_simp; nlinarith [hsq]
  · rw [show (((5 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        π / 2 + ((2 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.cos_pi_div_two]
    norm_num
  · rw [show (((6 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        -(3 * π / 4) + ((3 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, hcos_neg_three_pi_div_4]
    norm_num; field_simp; linarith [h6]
  · rw [show (((7 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        0 + ((3 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.cos_zero]
    norm_num; field_simp; linarith [h8]

/-- Specialization of the real-part Circle-to-BBP identity to `r = 1 / √2`, `a = 3`, `b = 8`,
yielding a base-`16`, length-`8` BBP formula for `Real.log 2`. -/
theorem log_two_bbp_formula :
    Real.log 2 = Real.bbp 1 16 ![1, 0, -1 / 2, -1 / 2, -1 / 4, 0, 1 / 8, 1 / 8] := by
  have hbbp := Real.one_half_log_eq_bbp (b := 8) (by norm_num) ⟨4, rfl⟩
    one_div_sqrt_two_pos one_div_sqrt_two_lt_one 3
  have harg : 1 + (1 / √2 : ℝ) ^ 2 +
      2 * (1 / √2 : ℝ) * Real.cos (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) = 1 / 2 := by
    rw [show ((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π) = 3 * π / 4 by push_cast; ring,
      cos_three_pi_div_four]
    have hsq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith [hsq]
  have hbase : (1 : ℝ) / (1 / √2 : ℝ) ^ 8 = 16 := by
    rw [one_div_sqrt_two_pow_eight]
    norm_num
  rw [harg, hbase, one_div, Real.log_inv] at hbbp
  have hsmul := Real.bbp_smul 1 (b := 16) (by norm_num) (-2) (Real.ctbCos 8 (1 / √2) 3)
  rw [ctbCos_eight_three, ← hbbp] at hsmul
  linarith

end MainTheorem

/-! ### Ferguson--Bailey--Arno example and Figure 1 triangle geometry -/

section FergusonExample

private lemma ctb_eight_three :
    Real.ctb 8 (1 / √2) 3 = ![1 / 2, 1 / 2, 1 / 4, 0, -1 / 8, -1 / 8, -1 / 16, 0] := by
  have hsq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : (√2) ^ 4 = (4 : ℝ) := by
    calc (√2) ^ 4 = ((√2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq]; norm_num
  have h6 : (√2) ^ 6 = (8 : ℝ) := by
    calc (√2) ^ 6 = ((√2) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hsq]; norm_num
  have hsin_neg_pi_div_4 : Real.sin (-(π / 4)) = -(√2 / 2) := by
    rw [Real.sin_neg, Real.sin_pi_div_four]
  have hsin_neg_pi_div_2 : Real.sin (-(π / 2)) = -1 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]
  have hsin_neg_three_pi_div_4 : Real.sin (-(3 * π / 4)) = -(√2 / 2) := by
    rw [Real.sin_neg, sin_three_pi_div_four]
  have h2pi : ∀ (x : ℝ) (k : ℤ), Real.sin (x + (k : ℝ) * (2 * π)) = Real.sin x :=
    fun x k ↦ Real.sin_add_int_mul_two_pi x k
  ext j
  fin_cases j <;> simp only [Real.ctb_apply]
  · rw [show (((0 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        3 * π / 4 by norm_num; ring, sin_three_pi_div_four]
    norm_num; field_simp
  · rw [show (((1 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        -(π / 2) + ((1 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, hsin_neg_pi_div_2]
    norm_num
  · rw [show (((2 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        π / 4 + ((1 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.sin_pi_div_four]
    norm_num; field_simp; linarith [hsq]
  · rw [show (((3 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        π + ((1 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.sin_pi]
    norm_num
  · rw [show (((4 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        -(π / 4) + ((2 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, hsin_neg_pi_div_4]
    norm_num; field_simp; linarith [h4]
  · rw [show (((5 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        π / 2 + ((2 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.sin_pi_div_two]
    norm_num; field_simp; linarith [h6]
  · rw [show (((6 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        -(3 * π / 4) + ((3 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, hsin_neg_three_pi_div_4]
    norm_num; field_simp; linarith [h6]
  · rw [show (((7 : ℕ) : ℝ) + 1) * (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π)) =
        0 + ((3 : ℤ) : ℝ) * (2 * π) by norm_num; ring, h2pi, Real.sin_zero]
    norm_num

private lemma ferguson_point_eq :
    1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4)) =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I := by
  have hsq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : √2 ≠ 0 := by positivity
  rw [show Complex.I * (3 * π / 4) = ((3 * π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_three_pi_div_four, sin_three_pi_div_four,
    show (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I
      by push_cast; rfl]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
    field_simp [hsqrt_ne]
    nlinarith [hsq]
  · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
    field_simp [hsqrt_ne]
    nlinarith [hsq]

private lemma arg_half_add_half_I :
    Complex.arg ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) = π / 4 := by
  have hz : (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I =
      ((1 / √2 : ℝ) : ℂ) * Complex.exp ((π / 4 : ℝ) * Complex.I) := by
    have hsq : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hsqrt_ne : √2 ≠ 0 := by positivity
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four,
      show (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I =
        ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; rfl]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]
      field_simp [hsqrt_ne]
      nlinarith [hsq]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      field_simp [hsqrt_ne]
      nlinarith [hsq]
  rw [hz, Complex.arg_real_mul _ one_div_sqrt_two_pos, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The Ferguson--Bailey--Arno formula for `π / 4`: evaluating `Real.ctb 8 (1 / √2) 3` and
specializing the main Circle-to-BBP identity at `r = 1 / √2`, `a = 3`, `b = 8`. -/
theorem ferguson_bailey_arno_example :
    Real.ctb 8 (1 / √2) 3 = ![1 / 2, 1 / 2, 1 / 4, 0, -1 / 8, -1 / 8, -1 / 16, 0] ∧
      π / 4 = Complex.arg (1 + ((1 / √2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((3 : ℝ) / 8 * (2 * π)))) ∧
      π / 4 = Real.bbp 1 16 ![1 / 2, 1 / 2, 1 / 4, 0, -1 / 8, -1 / 8, -1 / 16, 0] := by
  have hmain := (thm_main (b := 8) (by norm_num) ⟨4, rfl⟩
    one_div_sqrt_two_pos one_div_sqrt_two_lt_one 3).2
  have hbase : (1 : ℝ) / (1 / √2 : ℝ) ^ 8 = 16 := by
    rw [one_div_sqrt_two_pow_eight]
    norm_num
  have hang : ((3 : ℝ) / 8 * (2 * π) : ℂ) = (((3 : ℤ) : ℝ) / (8 : ℕ) * (2 * π) : ℂ) := by
    push_cast
    ring
  have harg : Complex.arg (1 + ((1 / √2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((3 : ℝ) / 8 * (2 * π)))) = π / 4 := by
    rw [show Complex.I * ((3 : ℝ) / 8 * (2 * π)) = Complex.I * (3 * π / 4) by push_cast; ring,
      ferguson_point_eq, arg_half_add_half_I]
  rw [hbase, ctb_eight_three, ← hang] at hmain
  refine ⟨ctb_eight_three, harg.symm, ?_⟩
  exact (harg.symm).trans hmain

/-- General triangle-and-circle geometric interpretation on `ℂ`: for `r > 0` and `θ ∈ (0, π)`,
with `A = 0`, `B = 1`, and `C = 1 + r * exp (I * θ)`, the point `C` lies on the circle of center
`B` and radius `r`, the unoriented Euclidean angle at `B` is `π - θ`, and the angle at `A` equals
`Complex.arg (1 + r * exp (I * θ))`. -/
theorem triangle_circle_geometry {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 π) :
    (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) ∈ Metric.sphere (1 : ℂ) r ∧
      dist (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) 1 = r ∧
      InnerProductGeometry.angle
          ((1 + (r : ℂ) * Complex.exp (Complex.I * θ)) - 1) ((0 : ℂ) - 1) = π - θ ∧
      InnerProductGeometry.angle
          ((1 + (r : ℂ) * Complex.exp (Complex.I * θ)) - 0) ((1 : ℂ) - 0) =
        Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hexp_norm : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hdist : dist (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) 1 = r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le, hexp_norm,
      mul_one]
  have hsphere : (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) ∈ Metric.sphere (1 : ℂ) r := by
    simpa [Metric.mem_sphere] using hdist
  have hcb_ne : (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) - 1 ≠ 0 := by
    rw [add_sub_cancel_left]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hab_ne : (0 : ℂ) - 1 ≠ 0 := by norm_num
  have hangleB : InnerProductGeometry.angle
      ((1 + (r : ℂ) * Complex.exp (Complex.I * θ)) - 1) ((0 : ℂ) - 1) = π - θ := by
    rw [Complex.angle_eq_abs_arg hcb_ne hab_ne, add_sub_cancel_left, zero_sub, div_neg, div_one]
    have hneg : -((r : ℂ) * Complex.exp (Complex.I * θ)) =
        (r : ℂ) * Complex.exp (((θ - π : ℝ) : ℂ) * Complex.I) := by
      have hexp : Complex.exp (((θ - π : ℝ) : ℂ) * Complex.I) =
          -Complex.exp (Complex.I * θ) := by
        rw [show ((θ - π : ℝ) : ℂ) * Complex.I = Complex.I * θ - π * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      rw [hexp, mul_neg]
    rw [hneg, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
    · rw [abs_of_neg (sub_neg.mpr hθ.2), neg_sub]
    · exact ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hC_im : 0 < (1 + (r : ℂ) * Complex.exp (Complex.I * θ)).im := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add,
      mul_one]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hC_ne : 1 + (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := by
    intro h
    rw [h, Complex.zero_im] at hC_im
    exact lt_irrefl 0 hC_im
  have hangleA : InnerProductGeometry.angle
      ((1 + (r : ℂ) * Complex.exp (Complex.I * θ)) - 0) ((1 : ℂ) - 0) =
      Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) := by
    rw [sub_zero, sub_zero, Complex.angle_one_right hC_ne, abs_of_nonneg]
    rw [Complex.arg_of_im_pos hC_im]
    exact Real.arccos_nonneg _
  exact ⟨hsphere, hdist, hangleB, hangleA⟩

/-- Geometric characterization of the Ferguson--Bailey--Arno triangle `(0, 1, C_ex)` with
`C_ex = 1 + (1 / √2) * exp (I * (3 * π / 4)) = 1 / 2 + (1 / 2) * I`: it is an isosceles right
triangle with equal legs `dist C_ex 0 = 1 / √2` and `dist C_ex 1 = 1 / √2`, base angles `π / 4` at
`0` and `1`, and right angle `π / 2` at `C_ex`. -/
theorem ferguson_triangle_isosceles :
    1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4)) =
        (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∧
      dist (1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4))) 0 = 1 / √2 ∧
      dist (1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4))) 1 = 1 / √2 ∧
      InnerProductGeometry.angle
          ((1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4))) - 0)
          ((1 : ℂ) - 0) = π / 4 ∧
      InnerProductGeometry.angle
          ((1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4))) - 1)
          ((0 : ℂ) - 1) = π / 4 ∧
      InnerProductGeometry.angle
          (0 - (1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4))))
          (1 - (1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4)))) = π / 2 := by
  have hθ : (3 * π / 4 : ℝ) ∈ Set.Ioo 0 π :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨_, hdist1, hangleB, hangleA⟩ :=
    triangle_circle_geometry one_div_sqrt_two_pos hθ
  have hpt := ferguson_point_eq
  have hcexp : Complex.I * (3 * (π : ℂ) / 4) = Complex.I * ((3 * π / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  have hdist0 : dist ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) 0 = 1 / √2 := by
    rw [dist_zero_right, Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      mul_zero, add_zero, mul_one]
    norm_num
  have hangleA' : InnerProductGeometry.angle
      ((1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4))) - 0) ((1 : ℂ) - 0) =
      π / 4 := by
    rw [hcexp, hangleA, ← hcexp, hpt, arg_half_add_half_I]
  have hangleB' : InnerProductGeometry.angle
      ((1 + ((1 / √2 : ℝ) : ℂ) * Complex.exp (Complex.I * (3 * π / 4))) - 1) ((0 : ℂ) - 1) =
      π / 4 := by
    rw [hcexp, hangleB]
    ring
  have hangleC : InnerProductGeometry.angle
      (0 - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I))
      (1 - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) = π / 2 := by
    have h0 : 0 - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    have h1 : 1 - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    rw [Complex.angle_eq_abs_arg h0 h1]
    have hquot : (0 - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) /
        (1 - ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I)) = -Complex.I := by
      rw [div_eq_iff h1]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hquot, Complex.arg_neg_I, abs_neg, abs_of_pos (by positivity)]
  refine ⟨hpt, ?_, ?_, hangleA', hangleB', ?_⟩
  · rwa [hpt]
  · rwa [hcexp]
  · rwa [hpt]

end FergusonExample

/-! ### Linearity of BBP series and Circle-to-BBP symmetries -/

section LinearityAndCTB

/-- Bundled `ℝ`-linear map `A ↦ Real.bbp d b A` on `Fin n → ℝ` for `1 < b`. -/
noncomputable def bbpLinear (d n : ℕ) {b : ℝ} (hb : 1 < b) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  Real.bbpLinearMap d (lt_of_lt_of_le hb (le_abs_self b)) n

/-- Evaluation of `bbpLinear`. -/
@[simp]
theorem bbpLinear_apply (d n : ℕ) {b : ℝ} (hb : 1 < b) (A : Fin n → ℝ) :
    bbpLinear d n hb A = Real.bbp d b A := by rfl

/-- Linearity of `fun A : Fin n → ℝ ↦ Real.bbp d b A` for `1 < b`. -/
theorem bbp_isLinearMap (d n : ℕ) {b : ℝ} (hb : 1 < b) :
    IsLinearMap ℝ (fun A : Fin n → ℝ ↦ Real.bbp d b A) :=
  ⟨Real.bbp_add d (lt_of_lt_of_le hb (le_abs_self b)),
    Real.bbp_smul d (lt_of_lt_of_le hb (le_abs_self b))⟩

/-- Additivity of `Real.bbp d b` in the coefficient vector for `1 < b`. -/
theorem bbp_add (d : ℕ) {b : ℝ} (hb : 1 < b) {n : ℕ} (A B : Fin n → ℝ) :
    Real.bbp d b (A + B) = Real.bbp d b A + Real.bbp d b B :=
  Real.bbp_add d (lt_of_lt_of_le hb (le_abs_self b)) A B

/-- Scalar homogeneity of `Real.bbp d b` in the coefficient vector for `1 < b`. -/
theorem bbp_smul (d : ℕ) {b : ℝ} (hb : 1 < b) {n : ℕ} (c : ℝ) (A : Fin n → ℝ) :
    Real.bbp d b (c • A) = c * Real.bbp d b A :=
  Real.bbp_smul d (lt_of_lt_of_le hb (le_abs_self b)) c A

/-- Coordinate characterization of `Real.ctb b r (a : ℤ)` matching the `1`-indexed
Circle-to-BBP definition on `ℝ × ℕ`. -/
theorem ctb_mem_def (b : ℕ) (r : ℝ) (a : ℕ) :
    Real.ctb b r (a : ℤ) = fun j : Fin b ↦
      r ^ (j.1 + 1) * (-1 : ℝ) ^ (j.1 + 2) *
        Real.sin (((j.1 + 1 : ℕ) : ℝ) * a / b * (2 * π)) := by
  ext j
  have hsign : (-1 : ℝ) ^ (j.1 + 2) = (-1 : ℝ) ^ j.1 := by rw [pow_add]; norm_num
  have hang : ((j.1 : ℝ) + 1) * (((a : ℤ) : ℝ) / b * (2 * π)) =
      ((j.1 + 1 : ℕ) : ℝ) * a / b * (2 * π) := by
    push_cast
    ring
  rw [Real.ctb_apply, hsign, hang]

/-- For a positive even integer `b`, `r ∈ (0, 1)`, and `a : ℕ`, `Real.bbp 1 (1 / r ^ b)`
applied to `Real.ctb b r a` equals `Complex.arg (1 + r * exp (I * (a / b * (2 * π))))`. -/
theorem ctb_mem_arg_eq {b : ℕ} (hb : 0 < b) (h2 : Even b) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (a : ℕ) :
    Real.bbp 1 (1 / r ^ b) (Real.ctb b r (a : ℤ)) =
      Complex.arg (1 + (r : ℂ) * Complex.exp (Complex.I * ((a : ℝ) / b * (2 * π)))) := by
  simpa using (Real.arg_one_add_mul_exp_I_eq_bbp hb h2 hr.1 hr.2 a).symm

/-- Periodicity of `Real.ctb` with period `b`: `Real.ctb b r (a + b) = Real.ctb b r a`. -/
theorem lemma3_periodic (b : ℕ) (r : ℝ) (a : ℤ) :
    Real.ctb b r (a + b) = Real.ctb b r a :=
  Real.ctb_add_self b r a

/-- Vanishing of `Real.ctb` at `a = 0`. -/
theorem lemma3_zero (b : ℕ) (r : ℝ) : Real.ctb b r 0 = 0 :=
  Real.ctb_zero b r

/-- Half-period vanishing of `Real.ctb` when `b` is even. -/
theorem lemma3_half {b : ℕ} (h2 : Even b) (r : ℝ) :
    Real.ctb b r ((b / 2 : ℕ) : ℤ) = 0 :=
  Real.ctb_half h2 r

/-- Integer reflection symmetry `Real.ctb b r a = -Real.ctb b r ((b : ℤ) - a)`. -/
theorem lemma3_reflection_int (b : ℕ) (r : ℝ) (a : ℤ) :
    Real.ctb b r a = -Real.ctb b r ((b : ℤ) - a) := by
  rw [Real.ctb_sub, neg_neg]

/-- Natural-number reflection symmetry `Real.ctb b r a = -Real.ctb b r ((b - a : ℕ) : ℤ)`
guarded by `a ≤ b`. -/
theorem lemma3_reflection_nat {b : ℕ} (r : ℝ) {a : ℕ} (ha : a ≤ b) :
    Real.ctb b r a = -Real.ctb b r ((b - a : ℕ) : ℤ) := by
  rw [Real.ctb_nat_sub r ha, neg_neg]

/-- Sharpness witness for the `a ≤ b` guard in `lemma3_reflection_nat`: at `b = 4`, `a = 5`, and
`r = 1 / 2`, truncated natural subtraction yields `4 - 5 = 0` and breaks the reflection identity. -/
theorem ctb_nat_sub_sharpness :
    Real.ctb 4 (1 / 2) ((4 - 5 : ℕ) : ℤ) ≠ -Real.ctb 4 (1 / 2) 5 := by
  intro h
  have h0 := congrFun h 0
  rw [show ((4 - 5 : ℕ) : ℤ) = 0 by decide, Real.ctb_zero, Pi.zero_apply, Pi.neg_apply,
    Real.ctb_apply] at h0
  rw [show (((0 : Fin 4).1 : ℝ) + 1) * (((5 : ℤ) : ℝ) / (4 : ℕ) * (2 * π)) =
      π / 2 + ((1 : ℤ) : ℝ) * (2 * π) by norm_num; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two] at h0
  norm_num at h0

/-! ### Joint intended-domain non-vacuity -/

/-- Joint intended-domain non-vacuity witness at `(d, b, r, a) = (1, 8, 1 / √2, 3)`: all main
hypotheses hold simultaneously, the Circle-to-BBP vector is nonzero, and the resulting BBP series
evaluates to `π / 4 ≠ 0`. -/
theorem basic_intended_domain_witness :
    0 < (8 : ℕ) ∧ Even (8 : ℕ) ∧ 0 < (1 / √2 : ℝ) ∧ (1 / √2 : ℝ) < 1 ∧
      1 < 1 / (1 / √2 : ℝ) ^ 8 ∧ Real.ctb 8 (1 / √2) 3 ≠ 0 ∧
      Real.bbp 1 (1 / (1 / √2 : ℝ) ^ 8) (Real.ctb 8 (1 / √2) 3) = π / 4 ∧
      Real.bbp 1 (1 / (1 / √2 : ℝ) ^ 8) (Real.ctb 8 (1 / √2) 3) ≠ 0 := by
  have hbase : (1 : ℝ) / (1 / √2 : ℝ) ^ 8 = 16 := by
    rw [one_div_sqrt_two_pow_eight]
    norm_num
  have hctb_ne : Real.ctb 8 (1 / √2) 3 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [ctb_eight_three, Pi.zero_apply, Matrix.cons_val_zero] at h0
    norm_num at h0
  obtain ⟨hctb_vec, _, hbbp_pi⟩ := ferguson_bailey_arno_example
  have hbbp_val : Real.bbp 1 (1 / (1 / √2 : ℝ) ^ 8) (Real.ctb 8 (1 / √2) 3) = π / 4 := by
    rw [hbase, hctb_vec, ← hbbp_pi]
  refine ⟨by norm_num, ⟨4, rfl⟩, one_div_sqrt_two_pos, one_div_sqrt_two_lt_one,
    by rw [hbase]; norm_num, hctb_ne, hbbp_val, ?_⟩
  rw [hbbp_val]
  exact (by positivity : 0 < π / 4).ne'

end LinearityAndCTB

end Papers.arxiv_2208_07696
