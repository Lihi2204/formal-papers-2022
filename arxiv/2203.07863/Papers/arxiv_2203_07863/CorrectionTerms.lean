module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "An asymptotic approximation for
   the Riemann zeta function revisited", arXiv:2203.07863 (v2), https://arxiv.org/abs/2203.07863.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07863.TemmeAsymptotics

/-!
# Explicit Correction Coefficients `d_{r,k}` and `D_k(m)` for `T_m(ω)`

This module formalizes Section 3 of R. B. Paris, "An asymptotic approximation for the Riemann zeta
function revisited" (`arXiv:2203.07863v2`, lines 177--252) under standard Lean axioms, building on
`Papers.arxiv_2203_07863.TemmeAsymptotics`.

1. **Coefficients `d_{r,k}(ω)` (`coeffD`)**: defines `coeffD r k ω` via `temmeAlpha` and the
   bivariate cotangent--cosecant polynomials `Complex.cscSeriesCoeffPoly`, proves vanishing for
   `2 * r < k` (`coeffD_eq_zero_of_lt`), simplifies the range for `k ≤ 2 * r`, and establishes all
   explicit values for `0 ≤ r ≤ 3` (including `coeffD 3 2 ω = 0`).
2. **Closed-form expansion of `B_r(ω)`**: proves `coeffB_eq_csc_mul_sum_coeffD`, expressing each
   `coeffB r ω` on the pole-free domain `ω / π ∈ Complex.integerComplement` as `csc ω` times a
   polynomial in `1 / ω` of degree at most `2 * r`, and verifies the explicit `B_1(ω)` formula.
3. **Resummation `D_k(m; ω)` (`bigD`) and Theorem 2**: defines `bigD k m ω`, proves the descending
   expansion `corrT_eq_csc_mul_sum_bigD` for `m ≥ 1`, proves the step recurrence `bigD_succ` for
   all `k ≤ 2 * m`, and verifies all 16 explicit formulas for `1 ≤ m ≤ 4` and `0 ≤ k ≤ 2 * m - 2`.
4. **Section 3 errata counterexamples**: constructs explicit critical-line witnesses on genuine
   `omega t` refuting the misprinted `d_{13}` label at line 211 and both variants of the
   misprinted `d_{r,k}` formula at line 215.

## Main declarations

* `Papers.arxiv_2203_07863.coeffD`, `Papers.arxiv_2203_07863.coeffD_eq_zero_of_lt`,
  `Papers.arxiv_2203_07863.coeffD_eq_sum_of_le`: expansion coefficients `d_{r,k}(ω)` and explicit
  table `coeffD_0_0`, `coeffD_1_0`--`coeffD_1_3`, `coeffD_2_0`--`coeffD_2_4`,
  `coeffD_3_0`--`coeffD_3_6`.
* `Papers.arxiv_2203_07863.coeffB_eq_csc_mul_sum_coeffD`,
  `Papers.arxiv_2203_07863.coeffB_one_eq`: closed-form descending-`ω` series for `B_r(ω)` and
  explicit `B_1(ω)` evaluation.
* `Papers.arxiv_2203_07863.bigD`, `Papers.arxiv_2203_07863.corrT_eq_csc_mul_sum_bigD`,
  `Papers.arxiv_2203_07863.bigD_succ`: resummed coefficients `D_k(m; ω)`, Theorem 2 expansion of
  `T_m(ω)`, recurrence, and explicit evaluations `bigD_0_1_eq`--`bigD_6_4_eq`.
* `Papers.arxiv_2203_07863.coeffD_1_3_ne_neg_one_sixth`,
  `Papers.arxiv_2203_07863.misprintedCoeffD_line215`,
  `Papers.arxiv_2203_07863.misprintedCoeffD_pStar_only`,
  `Papers.arxiv_2203_07863.exists_omega_re_eq_five_pi_div_two`,
  `Papers.arxiv_2203_07863.section3_line215_errata_counterexample`: genuine critical-line
  counterexamples for the two Section 3 errata.

## Source correspondence

* `main.tex` (Section 3, lines 177--252):
  - Eq. `(3.1)` (, line 183) and `B_1(ω)` (lines 206--211):
    `coeffB_one_eq`, `coeffD_0_0`, `coeffD_1_0`--`coeffD_1_2`.
  - Unnumbered `B_r(ω)` expansion (line 213): `coeffD`, `coeffB_eq_csc_mul_sum_coeffD`.
  - Eqs. `(3.2)`--`(3.3)` (Theorem 2, lines 220--229): `bigD`, `corrT_eq_csc_mul_sum_bigD`.
  - Unnumbered `D_k(m+1)` recurrence (line 232): `bigD_succ`.
  - Explicit `D_k(m)` table (`1 ≤ m ≤ 4`, lines 234--251): `bigD_0_1_eq`--`bigD_6_4_eq`,
    `coeffD_3_2` (footnote 2).
-/

@[expose] public section

noncomputable section

open Complex (I)

namespace Papers.arxiv_2203_07863

/-! ### 1. Coefficients `d_{r,k}` (`coeffD`) and explicit table (`0 ≤ r ≤ 3`) -/

/-- The expansion coefficient `d_{r,k}(ω)` of `ω^{-k}` in `sin ω * B_r(ω)`, formed from
`temmeAlpha (k - p) r` and the bivariate cotangent--cosecant polynomials
`Complex.cscSeriesCoeffPoly p (2 * r + p - k)`. -/
def coeffD (r k : ℕ) (ω : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (k + 1)).filter (fun p ↦ k ≤ 2 * r + p),
    (-2 : ℂ) ^ (k - p) * (temmeAlpha (k - p) r : ℂ) /
      ((2 * r + p - k).factorial : ℂ) *
      Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r + p - k))
        (Complex.cot ω) (Complex.sin ω)⁻¹

/-- Definitional unfolding lemma for `coeffD`. -/
theorem coeffD_def (r k : ℕ) (ω : ℂ) :
    coeffD r k ω =
      ∑ p ∈ (Finset.range (k + 1)).filter (fun p ↦ k ≤ 2 * r + p),
        (-2 : ℂ) ^ (k - p) * (temmeAlpha (k - p) r : ℂ) /
          ((2 * r + p - k).factorial : ℂ) *
          Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r + p - k))
            (Complex.cot ω) (Complex.sin ω)⁻¹ :=
  rfl

/-- Vanishing of `coeffD r k ω` whenever `2 * r < k`. -/
theorem coeffD_eq_zero_of_lt {r k : ℕ} (h : 2 * r < k) (ω : ℂ) : coeffD r k ω = 0 := by
  rw [coeffD_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hp
  have hlt : 2 * r + p - k < p := by omega
  rw [Complex.cscSeriesCoeffPoly_of_lt hlt, Complex.evalBivariateIntPoly_zero, mul_zero]

/-- Simplification of `coeffD r k ω` to an unfiltered sum over `Finset.range (k + 1)` when
`k ≤ 2 * r`. -/
theorem coeffD_eq_sum_of_le {r k : ℕ} (h : k ≤ 2 * r) (ω : ℂ) :
    coeffD r k ω =
      ∑ p ∈ Finset.range (k + 1),
        (-2 : ℂ) ^ (k - p) * (temmeAlpha (k - p) r : ℂ) /
          ((2 * r + p - k).factorial : ℂ) *
          Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r + p - k))
            (Complex.cot ω) (Complex.sin ω)⁻¹ := by
  rw [coeffD_def, Finset.filter_true_of_mem]
  intro p _
  omega

private lemma coeffD_term_eq {j r p m : ℕ} {a : ℚ} {P : Polynomial (Polynomial ℤ)}
    (ha : temmeAlpha j r = a) (hP : Complex.cscSeriesCoeffPoly p m = P) (ω : ℂ) :
    (-2 : ℂ) ^ j * (temmeAlpha j r : ℂ) / (m.factorial : ℂ) *
        Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p m)
          (Complex.cot ω) (Complex.sin ω)⁻¹ =
      (((-2 : ℚ) ^ j * a / (m.factorial : ℚ) : ℚ) : ℂ) *
        Complex.evalBivariateIntPoly P (Complex.cot ω) (Complex.sin ω)⁻¹ := by
  rw [ha, hP]
  push_cast
  rfl

/-- Explicit coefficient `d_{0,0}(ω) = 1`. -/
theorem coeffD_0_0 (ω : ℂ) : coeffD 0 0 ω = 1 := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_one]
  simp [temmeAlpha_0_0]

/-- Explicit coefficient `d_{1,0}(ω) = (1 / 2) * (cot^2 ω + csc^2 ω)`. -/
theorem coeffD_1_0 (ω : ℂ) :
    coeffD 1 0 ω = (1 / 2 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_0_1 Complex.cscSeriesCoeffPoly_zero_two]
  simp

/-- Explicit coefficient `d_{1,1}(ω) = -(1 / 2) * cot ω`. -/
theorem coeffD_1_1 (ω : ℂ) : coeffD 1 1 ω = -(1 / 2 : ℂ) * Complex.cot ω := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_1_1 Complex.cscSeriesCoeffPoly_zero_one,
    coeffD_term_eq temmeAlpha_0_1 Complex.cscSeriesCoeffPoly_one_two]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{1,2}(ω) = -(1 / 6)`. -/
theorem coeffD_1_2 (ω : ℂ) : coeffD 1 2 ω = -(1 / 6 : ℂ) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, coeffD_term_eq temmeAlpha_2_1 Complex.cscSeriesCoeffPoly_zero_zero,
    coeffD_term_eq temmeAlpha_1_1 Complex.cscSeriesCoeffPoly_one_one,
    coeffD_term_eq temmeAlpha_0_1 Complex.cscSeriesCoeffPoly_two_two]
  simp
  norm_num

/-- Vanishing coefficient `d_{1,3}(ω) = 0`. -/
theorem coeffD_1_3 (ω : ℂ) : coeffD 1 3 ω = 0 :=
  coeffD_eq_zero_of_lt (by omega) ω

/-- Explicit coefficient `d_{2,0}(ω) = (1 / 8) * (cot^4 ω + 18 cot^2 ω csc^2 ω + 5 csc^4 ω)`. -/
theorem coeffD_2_0 (ω : ℂ) :
    coeffD 2 0 ω =
      (1 / 8 : ℂ) *
        (Complex.cot ω ^ 4 + 18 * Complex.cot ω ^ 2 * (Complex.sin ω)⁻¹ ^ 2 +
          5 * (Complex.sin ω)⁻¹ ^ 4) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_0_2 Complex.cscSeriesCoeffPoly_zero_four]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{2,1}(ω) = -(5 / 12) * (cot^3 ω + 5 cot ω csc^2 ω)`. -/
theorem coeffD_2_1 (ω : ℂ) :
    coeffD 2 1 ω =
      -(5 / 12 : ℂ) * (Complex.cot ω ^ 3 + 5 * Complex.cot ω * (Complex.sin ω)⁻¹ ^ 2) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_1_2 Complex.cscSeriesCoeffPoly_zero_three,
    coeffD_term_eq temmeAlpha_0_2 Complex.cscSeriesCoeffPoly_one_four]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{2,2}(ω) = -(5 / 24) * (cot^2 ω + csc^2 ω)`. -/
theorem coeffD_2_2 (ω : ℂ) :
    coeffD 2 2 ω = -(5 / 24 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, coeffD_term_eq temmeAlpha_2_2 Complex.cscSeriesCoeffPoly_zero_two,
    coeffD_term_eq temmeAlpha_1_2 Complex.cscSeriesCoeffPoly_one_three,
    coeffD_term_eq temmeAlpha_0_2 Complex.cscSeriesCoeffPoly_two_four]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{2,3}(ω) = -(1 / 24) * cot ω`. -/
theorem coeffD_2_3 (ω : ℂ) : coeffD 2 3 ω = -(1 / 24 : ℂ) * Complex.cot ω := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_3_2 Complex.cscSeriesCoeffPoly_zero_one,
    coeffD_term_eq temmeAlpha_2_2 Complex.cscSeriesCoeffPoly_one_two,
    coeffD_term_eq temmeAlpha_1_2 Complex.cscSeriesCoeffPoly_two_three,
    coeffD_term_eq temmeAlpha_0_2 Complex.cscSeriesCoeffPoly_three_four]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{2,4}(ω) = 1 / 72`. -/
theorem coeffD_2_4 (ω : ℂ) : coeffD 2 4 ω = (1 / 72 : ℂ) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_4_2 Complex.cscSeriesCoeffPoly_zero_zero,
    coeffD_term_eq temmeAlpha_3_2 Complex.cscSeriesCoeffPoly_one_one,
    coeffD_term_eq temmeAlpha_2_2 Complex.cscSeriesCoeffPoly_two_two,
    coeffD_term_eq temmeAlpha_1_2 Complex.cscSeriesCoeffPoly_three_three,
    coeffD_term_eq temmeAlpha_0_2 Complex.cscSeriesCoeffPoly_four_four]
  simp
  norm_num

/-- Explicit coefficient `d_{3,0}(ω)`. -/
theorem coeffD_3_0 (ω : ℂ) :
    coeffD 3 0 ω =
      (1 / 48 : ℂ) *
        (Complex.cot ω ^ 6 + 179 * Complex.cot ω ^ 4 * (Complex.sin ω)⁻¹ ^ 2 +
          479 * Complex.cot ω ^ 2 * (Complex.sin ω)⁻¹ ^ 4 + 61 * (Complex.sin ω)⁻¹ ^ 6) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_0_3 Complex.cscSeriesCoeffPoly_zero_six]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{3,1}(ω)`. -/
theorem coeffD_3_1 (ω : ℂ) :
    coeffD 3 1 ω =
      -(7 / 48 : ℂ) *
        (Complex.cot ω ^ 5 + 58 * Complex.cot ω ^ 3 * (Complex.sin ω)⁻¹ ^ 2 +
          61 * Complex.cot ω * (Complex.sin ω)⁻¹ ^ 4) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_1_3 Complex.cscSeriesCoeffPoly_zero_five,
    coeffD_term_eq temmeAlpha_0_3 Complex.cscSeriesCoeffPoly_one_six]
  simp
  norm_num
  ring

/-- Explicit vanishing coefficient `d_{3,2}(ω) = 0`. -/
theorem coeffD_3_2 (ω : ℂ) : coeffD 3 2 ω = 0 := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, coeffD_term_eq temmeAlpha_2_3 Complex.cscSeriesCoeffPoly_zero_four,
    coeffD_term_eq temmeAlpha_1_3 Complex.cscSeriesCoeffPoly_one_five,
    coeffD_term_eq temmeAlpha_0_3 Complex.cscSeriesCoeffPoly_two_six]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{3,3}(ω) = (7 / 36) * (cot^3 ω + 5 cot ω csc^2 ω)`. -/
theorem coeffD_3_3 (ω : ℂ) :
    coeffD 3 3 ω =
      (7 / 36 : ℂ) * (Complex.cot ω ^ 3 + 5 * Complex.cot ω * (Complex.sin ω)⁻¹ ^ 2) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_3_3 Complex.cscSeriesCoeffPoly_zero_three,
    coeffD_term_eq temmeAlpha_2_3 Complex.cscSeriesCoeffPoly_one_four,
    coeffD_term_eq temmeAlpha_1_3 Complex.cscSeriesCoeffPoly_two_five,
    coeffD_term_eq temmeAlpha_0_3 Complex.cscSeriesCoeffPoly_three_six]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{3,4}(ω) = (49 / 144) * (cot^2 ω + csc^2 ω)`. -/
theorem coeffD_3_4 (ω : ℂ) :
    coeffD 3 4 ω = (49 / 144 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_4_3 Complex.cscSeriesCoeffPoly_zero_two,
    coeffD_term_eq temmeAlpha_3_3 Complex.cscSeriesCoeffPoly_one_three,
    coeffD_term_eq temmeAlpha_2_3 Complex.cscSeriesCoeffPoly_two_four,
    coeffD_term_eq temmeAlpha_1_3 Complex.cscSeriesCoeffPoly_three_five,
    coeffD_term_eq temmeAlpha_0_3 Complex.cscSeriesCoeffPoly_four_six]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{3,5}(ω) = (47 / 144) * cot ω`. -/
theorem coeffD_3_5 (ω : ℂ) : coeffD 3 5 ω = (47 / 144 : ℂ) * Complex.cot ω := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_5_3 Complex.cscSeriesCoeffPoly_zero_one,
    coeffD_term_eq temmeAlpha_4_3 Complex.cscSeriesCoeffPoly_one_two,
    coeffD_term_eq temmeAlpha_3_3 Complex.cscSeriesCoeffPoly_two_three,
    coeffD_term_eq temmeAlpha_2_3 Complex.cscSeriesCoeffPoly_three_four,
    coeffD_term_eq temmeAlpha_1_3 Complex.cscSeriesCoeffPoly_four_five,
    coeffD_term_eq temmeAlpha_0_3 Complex.cscSeriesCoeffPoly_five_six]
  simp
  norm_num
  ring

/-- Explicit coefficient `d_{3,6}(ω) = 1003 / 6480`. -/
theorem coeffD_3_6 (ω : ℂ) : coeffD 3 6 ω = (1003 / 6480 : ℂ) := by
  rw [coeffD_eq_sum_of_le (by omega), Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one,
    coeffD_term_eq temmeAlpha_6_3 Complex.cscSeriesCoeffPoly_zero_zero,
    coeffD_term_eq temmeAlpha_5_3 Complex.cscSeriesCoeffPoly_one_one,
    coeffD_term_eq temmeAlpha_4_3 Complex.cscSeriesCoeffPoly_two_two,
    coeffD_term_eq temmeAlpha_3_3 Complex.cscSeriesCoeffPoly_three_three,
    coeffD_term_eq temmeAlpha_2_3 Complex.cscSeriesCoeffPoly_four_four,
    coeffD_term_eq temmeAlpha_1_3 Complex.cscSeriesCoeffPoly_five_five,
    coeffD_term_eq temmeAlpha_0_3 Complex.cscSeriesCoeffPoly_six_six]
  simp
  norm_num

/-! ### 2. Closed-form expansion of `B_r(ω)` -/

/-- Descending-`ω` expansion of `coeffB r ω` on the pole-free domain:
`B_r(ω) = csc ω * ∑_{k=0}^{2r} d_{r,k}(ω) / ω^k`. -/
theorem coeffB_eq_csc_mul_sum_coeffD (r : ℕ) {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ Complex.integerComplement) :
    coeffB r ω =
      (Complex.sin ω)⁻¹ * ∑ k ∈ Finset.range (2 * r + 1), coeffD r k ω / ω ^ k := by
  have hω0 : ω ≠ 0 := Complex.ne_zero_of_div_pi_mem_integerComplement hω
  have hL :
      coeffB r ω =
        (Complex.sin ω)⁻¹ *
          ∑ j ∈ Finset.range (2 * r + 1), ∑ p ∈ Finset.range (2 * r - j + 1),
            ((-2 : ℂ) ^ j * (temmeAlpha j r : ℂ) / ((2 * r - j).factorial : ℂ) *
              Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r - j))
                (Complex.cot ω) (Complex.sin ω)⁻¹) / ω ^ (j + p) := by
    rw [coeffB_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ 2 * r := Nat.lt_succ_iff.mp hj
    have hsucc : 2 * r + 1 - j = (2 * r - j) + 1 := by omega
    rw [hsucc, Complex.cscSeries_succ_eq_sum (2 * r - j) hω]
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hωj : ω ^ j ≠ 0 := pow_ne_zero j hω0
    have hfac : (((2 * r - j).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_pow, pow_add,
      show (-2 : ℂ) ^ j = (-1 : ℂ) ^ j * (2 : ℂ) ^ j by rw [← neg_one_mul, mul_pow]]
    field_simp [hω0, hωj, hfac]
  have hR :
      ∑ k ∈ Finset.range (2 * r + 1), coeffD r k ω / ω ^ k =
        ∑ k ∈ Finset.range (2 * r + 1), ∑ p ∈ Finset.range (k + 1),
          ((-2 : ℂ) ^ (k - p) * (temmeAlpha (k - p) r : ℂ) /
              ((2 * r + p - k).factorial : ℂ) *
            Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r + p - k))
              (Complex.cot ω) (Complex.sin ω)⁻¹) / ω ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [coeffD_eq_sum_of_le (Nat.lt_succ_iff.mp hk), Finset.sum_div]
  rw [hL, hR]
  congr 1
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.2⟩) (fun y ↦ ⟨y.1 - y.2, y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, p⟩ hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx ⊢
    dsimp only at hx ⊢
    omega
  · rintro ⟨k, p⟩ hy
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy ⊢
    dsimp only at hy ⊢
    omega
  · rintro ⟨j, p⟩ _
    simp
  · rintro ⟨k, p⟩ hy
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy
    simp [Nat.sub_add_cancel (Nat.lt_succ_iff.mp hy.2)]
  · rintro ⟨j, p⟩ hx
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
    simp [show j + p - p = j by omega, show 2 * r + p - (j + p) = 2 * r - j by omega]

/-- Expansion of `B_1(ω)` in terms of `Complex.cscSeries 1..3`. -/
theorem coeffB_one_eq_cscSeries (ω : ℂ) :
    coeffB 1 ω =
      Complex.cscSeries 3 ω - (2 / ω) * Complex.cscSeries 2 ω +
        (1 / (3 * ω ^ 2)) * Complex.cscSeries 1 ω := by
  rw [coeffB_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    temmeAlpha_0_1, temmeAlpha_1_1, temmeAlpha_2_1]
  simp [div_pow]
  ring

/-- Explicit expansion of `B_1(ω)` on the pole-free domain. -/
theorem coeffB_one_eq {ω : ℂ} (hω : ω / (Real.pi : ℂ) ∈ Complex.integerComplement) :
    coeffB 1 ω =
      (Complex.sin ω)⁻¹ *
        ((1 / 2 : ℂ) * (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) -
          (1 / 2 : ℂ) * Complex.cot ω / ω - (1 / 6 : ℂ) / ω ^ 2) := by
  rw [coeffB_eq_csc_mul_sum_coeffD 1 hω, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, coeffD_1_0, coeffD_1_1, coeffD_1_2]
  simp only [pow_zero, div_one, pow_one]
  ring

/-! ### 3. Resummation `D_k(m; ω)` (`bigD`), Theorem 2, and explicit table (`1 ≤ m ≤ 4`) -/

/-- Resummed coefficient `D_k(m; ω) = ∑_{r = ⌈k/2⌉}^{m-1} (π i / 4)^r * d_{r,k}(ω)`. -/
def bigD (k m : ℕ) (ω : ℂ) : ℂ :=
  ∑ r ∈ Finset.Ico ((k + 1) / 2) m, ((Real.pi : ℂ) * I / 4) ^ r * coeffD r k ω

/-- Definitional unfolding lemma for `bigD`. -/
theorem bigD_def (k m : ℕ) (ω : ℂ) :
    bigD k m ω =
      ∑ r ∈ Finset.Ico ((k + 1) / 2) m, ((Real.pi : ℂ) * I / 4) ^ r * coeffD r k ω :=
  rfl

/-- At `m = 0`, `bigD k 0 ω = 0`. -/
@[simp, grind =]
theorem bigD_zero (k : ℕ) (ω : ℂ) : bigD k 0 ω = 0 := by
  simp [bigD_def]

/-- Vanishing of `bigD k m ω` when `m ≤ (k + 1) / 2`. -/
theorem bigD_of_le_half {k m : ℕ} (h : m ≤ (k + 1) / 2) (ω : ℂ) : bigD k m ω = 0 := by
  rw [bigD_def, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]

/-- Step recurrence `D_k(m + 1; ω) = D_k(m; ω) + (π i / 4)^m * d_{m,k}(ω)` whenever
`k ≤ 2 * m`. -/
theorem bigD_succ {k m : ℕ} (hk : k ≤ 2 * m) (ω : ℂ) :
    bigD k (m + 1) ω = bigD k m ω + ((Real.pi : ℂ) * I / 4) ^ m * coeffD m k ω := by
  rw [bigD_def, bigD_def, Finset.sum_Ico_succ_top (by omega)]

/-- Descending-`ω` expansion of `T_m(ω)` for `m ≥ 1` on the pole-free domain:
`T_m(ω) = csc ω * ∑_{k=0}^{2m-2} D_k(m; ω) / ω^k`. -/
theorem corrT_eq_csc_mul_sum_bigD {m : ℕ} (hm : 1 ≤ m) {ω : ℂ}
    (hω : ω / (Real.pi : ℂ) ∈ Complex.integerComplement) :
    corrT m ω =
      (Complex.sin ω)⁻¹ * ∑ k ∈ Finset.range (2 * m - 1), bigD k m ω / ω ^ k := by
  rw [corrT_def]
  have h1 :
      ∑ r ∈ Finset.range m, ((Real.pi : ℂ) * I / 4) ^ r * coeffB r ω =
        (Complex.sin ω)⁻¹ *
          ∑ r ∈ Finset.range m, ∑ k ∈ Finset.range (2 * m - 1),
            ((Real.pi : ℂ) * I / 4) ^ r * coeffD r k ω / ω ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [coeffB_eq_csc_mul_sum_coeffD r hω, mul_left_comm, Finset.mul_sum]
    congr 1
    simp_rw [← mul_div_assoc]
    have hsub : Finset.range (2 * r + 1) ⊆ Finset.range (2 * m - 1) := by
      intro k hk'
      rw [Finset.mem_range] at hk' ⊢
      omega
    refine Finset.sum_subset hsub fun k _ hk' ↦ ?_
    rw [Finset.mem_range, not_lt] at hk'
    rw [coeffD_eq_zero_of_lt (by omega), mul_zero, zero_div]
  rw [h1, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bigD_def, Finset.sum_div]
  refine (Finset.sum_subset (fun r hr ↦ ?_) fun r hr hr' ↦ ?_).symm
  · rw [Finset.mem_Ico] at hr
    exact Finset.mem_range.mpr hr.2
  · rw [Finset.mem_range] at hr
    rw [Finset.mem_Ico, not_and] at hr'
    have hlt : r < (k + 1) / 2 := by omega
    rw [coeffD_eq_zero_of_lt (by omega), mul_zero, zero_div]

/-- Explicit value `D_0(1; ω) = 1`. -/
theorem bigD_0_1_eq (ω : ℂ) : bigD 0 1 ω = 1 := by
  rw [bigD_succ (by omega), bigD_zero, zero_add, pow_zero, one_mul, coeffD_0_0]

/-- Explicit value `D_0(2; ω)`. -/
theorem bigD_0_2_eq (ω : ℂ) :
    bigD 0 2 ω =
      bigD 0 1 ω + (1 / 2 : ℂ) * ((Real.pi : ℂ) * I / 4) *
        (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) := by
  rw [bigD_succ (by omega), coeffD_1_0]
  ring

/-- Explicit value `D_1(2; ω)`. -/
theorem bigD_1_2_eq (ω : ℂ) :
    bigD 1 2 ω = -(1 / 2 : ℂ) * ((Real.pi : ℂ) * I / 4) * Complex.cot ω := by
  rw [bigD_succ (by omega), bigD_of_le_half (by omega), zero_add, coeffD_1_1]
  ring

/-- Explicit value `D_2(2; ω)`. -/
theorem bigD_2_2_eq (ω : ℂ) :
    bigD 2 2 ω = -(1 / 6 : ℂ) * ((Real.pi : ℂ) * I / 4) := by
  rw [bigD_succ (by omega), bigD_of_le_half (by omega), zero_add, coeffD_1_2]
  ring

/-- Explicit value `D_0(3; ω)`. -/
theorem bigD_0_3_eq (ω : ℂ) :
    bigD 0 3 ω =
      bigD 0 2 ω + (1 / 8 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 2 *
        (Complex.cot ω ^ 4 + 18 * Complex.cot ω ^ 2 * (Complex.sin ω)⁻¹ ^ 2 +
          5 * (Complex.sin ω)⁻¹ ^ 4) := by
  rw [bigD_succ (by omega), coeffD_2_0]
  ring

/-- Explicit value `D_1(3; ω)`. -/
theorem bigD_1_3_eq (ω : ℂ) :
    bigD 1 3 ω =
      bigD 1 2 ω - (5 / 12 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 2 *
        (Complex.cot ω ^ 3 + 5 * Complex.cot ω * (Complex.sin ω)⁻¹ ^ 2) := by
  rw [bigD_succ (by omega), coeffD_2_1]
  ring

/-- Explicit value `D_2(3; ω)`. -/
theorem bigD_2_3_eq (ω : ℂ) :
    bigD 2 3 ω =
      bigD 2 2 ω - (5 / 24 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 2 *
        (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) := by
  rw [bigD_succ (by omega), coeffD_2_2]
  ring

/-- Explicit value `D_3(3; ω)`. -/
theorem bigD_3_3_eq (ω : ℂ) :
    bigD 3 3 ω = -(1 / 24 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 2 * Complex.cot ω := by
  rw [bigD_succ (by omega), bigD_of_le_half (by omega), zero_add, coeffD_2_3]
  ring

/-- Explicit value `D_4(3; ω)`. -/
theorem bigD_4_3_eq (ω : ℂ) :
    bigD 4 3 ω = (1 / 72 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 2 := by
  rw [bigD_succ (by omega), bigD_of_le_half (by omega), zero_add, coeffD_2_4]
  ring

/-- Explicit value `D_0(4; ω)`. -/
theorem bigD_0_4_eq (ω : ℂ) :
    bigD 0 4 ω =
      bigD 0 3 ω + (1 / 48 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 3 *
        (Complex.cot ω ^ 6 + 179 * Complex.cot ω ^ 4 * (Complex.sin ω)⁻¹ ^ 2 +
          479 * Complex.cot ω ^ 2 * (Complex.sin ω)⁻¹ ^ 4 + 61 * (Complex.sin ω)⁻¹ ^ 6) := by
  rw [bigD_succ (by omega), coeffD_3_0]
  ring

/-- Explicit value `D_1(4; ω)`. -/
theorem bigD_1_4_eq (ω : ℂ) :
    bigD 1 4 ω =
      bigD 1 3 ω - (7 / 48 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 3 *
        (Complex.cot ω ^ 5 + 58 * Complex.cot ω ^ 3 * (Complex.sin ω)⁻¹ ^ 2 +
          61 * Complex.cot ω * (Complex.sin ω)⁻¹ ^ 4) := by
  rw [bigD_succ (by omega), coeffD_3_1]
  ring

/-- Explicit value `D_2(4; ω) = D_2(3; ω)`. -/
theorem bigD_2_4_eq (ω : ℂ) : bigD 2 4 ω = bigD 2 3 ω := by
  rw [bigD_succ (by omega), coeffD_3_2, mul_zero, add_zero]

/-- Explicit value `D_3(4; ω)`. -/
theorem bigD_3_4_eq (ω : ℂ) :
    bigD 3 4 ω =
      bigD 3 3 ω + (7 / 36 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 3 *
        (Complex.cot ω ^ 3 + 5 * Complex.cot ω * (Complex.sin ω)⁻¹ ^ 2) := by
  rw [bigD_succ (by omega), coeffD_3_3]
  ring

/-- Explicit value `D_4(4; ω)`. -/
theorem bigD_4_4_eq (ω : ℂ) :
    bigD 4 4 ω =
      bigD 4 3 ω + (49 / 144 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 3 *
        (Complex.cot ω ^ 2 + (Complex.sin ω)⁻¹ ^ 2) := by
  rw [bigD_succ (by omega), coeffD_3_4]
  ring

/-- Explicit value `D_5(4; ω)`. -/
theorem bigD_5_4_eq (ω : ℂ) :
    bigD 5 4 ω = (47 / 144 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 3 * Complex.cot ω := by
  rw [bigD_succ (by omega), bigD_of_le_half (by omega), zero_add, coeffD_3_5]
  ring

/-- Explicit value `D_6(4; ω)`. -/
theorem bigD_6_4_eq (ω : ℂ) :
    bigD 6 4 ω = (1003 / 6480 : ℂ) * ((Real.pi : ℂ) * I / 4) ^ 3 := by
  rw [bigD_succ (by omega), bigD_of_le_half (by omega), zero_add, coeffD_3_6]
  ring

/-! ### 4. Section 3 errata counterexamples on the critical line -/

/-- Witness refuting the misprinted `d_{13}` label for `-(1/6)` at every critical-line point
`omega t`. -/
theorem coeffD_1_3_ne_neg_one_sixth (t : ℝ) : coeffD 1 3 (omega t) ≠ -(1 / 6 : ℂ) := by
  rw [coeffD_1_3]
  norm_num

/-- Literal evaluation of the misprinted `d_{r,k}` formula (using `temmeAlpha r (k - p)` and
`p* = 2 * r - k + p + 1`). -/
def misprintedCoeffD_line215 (r k : ℕ) (ω : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (k + 1)).filter (fun p ↦ k ≤ 2 * r + p),
    (-2 : ℂ) ^ (k - p) * (temmeAlpha r (k - p) : ℂ) /
      ((p + 2 * r - k).factorial : ℂ) *
      Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r - k + p + 1))
        (Complex.cot ω) (Complex.sin ω)⁻¹

/-- Definitional unfolding lemma for `misprintedCoeffD_line215`. -/
theorem misprintedCoeffD_line215_def (r k : ℕ) (ω : ℂ) :
    misprintedCoeffD_line215 r k ω =
      ∑ p ∈ (Finset.range (k + 1)).filter (fun p ↦ k ≤ 2 * r + p),
        (-2 : ℂ) ^ (k - p) * (temmeAlpha r (k - p) : ℂ) /
          ((p + 2 * r - k).factorial : ℂ) *
          Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r - k + p + 1))
            (Complex.cot ω) (Complex.sin ω)⁻¹ :=
  rfl

/-- Variant of `coeffD` isolating the `p* = 2 * r - k + p + 1` subscript shift while keeping
`temmeAlpha (k - p) r` and index `p`. -/
def misprintedCoeffD_pStar_only (r k : ℕ) (ω : ℂ) : ℂ :=
  ∑ p ∈ (Finset.range (k + 1)).filter (fun p ↦ k ≤ 2 * r + p),
    (-2 : ℂ) ^ (k - p) * (temmeAlpha (k - p) r : ℂ) /
      ((2 * r + p - k).factorial : ℂ) *
      Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r - k + p + 1))
        (Complex.cot ω) (Complex.sin ω)⁻¹

/-- Definitional unfolding lemma for `misprintedCoeffD_pStar_only`. -/
theorem misprintedCoeffD_pStar_only_def (r k : ℕ) (ω : ℂ) :
    misprintedCoeffD_pStar_only r k ω =
      ∑ p ∈ (Finset.range (k + 1)).filter (fun p ↦ k ≤ 2 * r + p),
        (-2 : ℂ) ^ (k - p) * (temmeAlpha (k - p) r : ℂ) /
          ((2 * r + p - k).factorial : ℂ) *
          Complex.evalBivariateIntPoly (Complex.cscSeriesCoeffPoly p (2 * r - k + p + 1))
            (Complex.cot ω) (Complex.sin ω)⁻¹ :=
  rfl

/-- At `(r, k) = (1, 0)`, `misprintedCoeffD_line215 1 0 ω = 0` identically. -/
theorem misprintedCoeffD_line215_one_zero (ω : ℂ) : misprintedCoeffD_line215 1 0 ω = 0 := by
  rw [misprintedCoeffD_line215_def, Finset.filter_true_of_mem (fun p _ ↦ by omega),
    Finset.sum_range_one]
  have h0 : temmeAlpha 1 0 = 0 := temmeAlpha_eq_zero_of_lt (by omega)
  simp [h0]

/-- At `(r, k) = (1, 0)`, `misprintedCoeffD_pStar_only 1 0 ω` equals
`(1 / 2) * (cot^3 ω + 5 cot ω csc^2 ω)`. -/
theorem misprintedCoeffD_pStar_only_one_zero (ω : ℂ) :
    misprintedCoeffD_pStar_only 1 0 ω =
      (1 / 2 : ℂ) * (Complex.cot ω ^ 3 + 5 * Complex.cot ω * (Complex.sin ω)⁻¹ ^ 2) := by
  rw [misprintedCoeffD_pStar_only_def, Finset.filter_true_of_mem (fun p _ ↦ by omega),
    Finset.sum_range_one]
  simp [temmeAlpha_0_1, Complex.cscSeriesCoeffPoly_zero_three]
  ring

private lemma omega_re_sq_sub_im_sq (t : ℝ) :
    (omega t).re ^ 2 - (omega t).im ^ 2 = Real.pi * t / 2 := by
  have h := congrArg Complex.re (sq_omega_eq t)
  rw [pow_two, Complex.mul_re, ← pow_two, ← pow_two] at h
  simpa using h

private lemma two_mul_omega_re_mul_im (t : ℝ) :
    2 * (omega t).re * (omega t).im = -(Real.pi / 4) := by
  have h := congrArg Complex.im (sq_omega_eq t)
  rw [pow_two, Complex.mul_im] at h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_sub] at h
  linarith

private lemma continuous_omega_re : Continuous fun t : ℝ ↦ (omega t).re := by
  let g : ℝ → ℂ := fun t ↦ ((Real.pi * t / 2 : ℝ) : ℂ) - ((Real.pi / 4 : ℝ) : ℂ) * I
  have hg_cont : Continuous g := by fun_prop
  have hg_eq : ∀ t : ℝ, omega t = Complex.sqrt (g t) := by
    intro t
    rw [omega_def, critS_def]
    congr 1
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    dsimp [g]
    field_simp [h2I]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hsqrt : Continuous fun t : ℝ ↦ Complex.sqrt (g t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hslit : g t ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      simp [g, Real.pi_ne_zero]
    have hcont_sqrt : ContinuousAt Complex.sqrt (g t) := by
      change ContinuousAt (fun z : ℂ ↦ z ^ (2⁻¹ : ℂ)) (g t)
      exact continuousAt_id.cpow continuousAt_const (Complex.mem_slitPlane_iff.mp hslit)
    exact hcont_sqrt.comp hg_cont.continuousAt
  have homega : Continuous omega := hsqrt.congr fun t ↦ (hg_eq t).symm
  exact Complex.continuous_re.comp homega

/-- Existence of a positive critical-line parameter `t > 0` where `(omega t).re = 5 * π / 2`. -/
theorem exists_omega_re_eq_five_pi_div_two :
    ∃ t : ℝ, 0 < t ∧ (omega t).re = 5 * Real.pi / 2 := by
  have h0_sq : (omega 0).re ^ 2 = Real.pi / 8 := by
    have h1 := omega_re_sq_sub_im_sq 0
    have h2 := two_mul_omega_re_mul_im 0
    rw [mul_zero, zero_div] at h1
    have hre2 : (omega 0).re ^ 2 = (omega 0).im ^ 2 := sub_eq_zero.mp h1
    have hprod_sq : (2 * (omega 0).re * (omega 0).im) ^ 2 = (-(Real.pi / 4)) ^ 2 := by
      rw [h2]
    have hfac : ((omega 0).re ^ 2 - Real.pi / 8) * ((omega 0).re ^ 2 + Real.pi / 8) = 0 := by
      have h4 : 4 * ((omega 0).re ^ 2) ^ 2 = Real.pi ^ 2 / 16 := by
        calc
          4 * ((omega 0).re ^ 2) ^ 2 = 4 * (omega 0).re ^ 2 * (omega 0).im ^ 2 := by
            rw [← hre2]; ring
          _ = (2 * (omega 0).re * (omega 0).im) ^ 2 := by ring
          _ = (-(Real.pi / 4)) ^ 2 := hprod_sq
          _ = Real.pi ^ 2 / 16 := by ring
      linear_combination h4 / 4
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · exfalso; linarith [sq_nonneg (omega 0).re, Real.pi_pos]
  have h0_lt : (omega 0).re < 5 * Real.pi / 2 := by
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have hsq_lt : (omega 0).re ^ 2 < (5 * Real.pi / 2) ^ 2 := by
      rw [h0_sq]
      nlinarith
    nlinarith [re_omega_pos 0, Real.pi_pos]
  have h15_gt : 5 * Real.pi / 2 < (omega (15 * Real.pi)).re := by
    have h1 := omega_re_sq_sub_im_sq (15 * Real.pi)
    have hsq_gt : (5 * Real.pi / 2) ^ 2 < (omega (15 * Real.pi)).re ^ 2 := by
      have hre_ge : (omega (15 * Real.pi)).re ^ 2 =
          15 * Real.pi ^ 2 / 2 + (omega (15 * Real.pi)).im ^ 2 := by
        linarith
      rw [hre_ge]
      nlinarith [sq_nonneg (omega (15 * Real.pi)).im, Real.pi_pos]
    nlinarith [re_omega_pos (15 * Real.pi), Real.pi_pos]
  have hivt := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 15 * Real.pi)
    continuous_omega_re.continuousOn
  obtain ⟨t, ht_mem, ht_eq⟩ := hivt ⟨h0_lt.le, h15_gt.le⟩
  have ht_pos : 0 < t := by
    rcases lt_or_eq_of_le ht_mem.1 with hlt | rfl
    · exact hlt
    · exfalso
      linarith
  exact ⟨t, ht_pos, ht_eq⟩

private lemma omega_im_of_re_eq_five_pi_div_two {t : ℝ}
    (hre : (omega t).re = 5 * Real.pi / 2) : (omega t).im = -(1 / 20 : ℝ) := by
  have h := two_mul_omega_re_mul_im t
  rw [hre] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at h ⊢
  linarith

private lemma sin_inv_and_cot_at_five_pi_div_two {ω : ℂ}
    (hre : ω.re = 5 * Real.pi / 2) (him : ω.im = -(1 / 20 : ℝ)) :
    (Complex.sin ω)⁻¹ = (((Real.cosh (1 / 20) : ℝ)⁻¹ : ℝ) : ℂ) ∧
      Complex.cot ω = ((Real.sinh (1 / 20) / Real.cosh (1 / 20) : ℝ) : ℂ) * I := by
  have hω : ω = ((Real.pi : ℂ) + (Real.pi : ℂ)) +
      ((Real.pi / 2 : ℂ) + ((-(1 / 20 : ℝ) : ℝ) : ℂ) * I) := by
    apply Complex.ext
    · simp [hre]; ring
    · simp [him]
  have hsin2 : Complex.sin ((Real.pi : ℂ) + (Real.pi : ℂ)) = 0 := by
    rw [Complex.sin_add, Complex.sin_pi, Complex.cos_pi]; ring
  have hcos2 : Complex.cos ((Real.pi : ℂ) + (Real.pi : ℂ)) = 1 := by
    rw [Complex.cos_add, Complex.sin_pi, Complex.cos_pi]; ring
  have hsin : Complex.sin ω = (Real.cosh (1 / 20) : ℂ) := by
    rw [hω, Complex.sin_add, hsin2, hcos2, zero_mul, one_mul, zero_add,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, zero_mul, add_zero,
      one_mul, Complex.cos_mul_I, ← Complex.ofReal_cosh, Real.cosh_neg]
  have hcos : Complex.cos ω = ((Real.sinh (1 / 20) : ℝ) : ℂ) * I := by
    rw [hω, Complex.cos_add, hsin2, hcos2, zero_mul, one_mul, sub_zero,
      Complex.cos_add, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, zero_sub,
      one_mul, Complex.sin_mul_I, ← Complex.ofReal_sinh, Real.sinh_neg]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hsin]
    push_cast
    rfl
  · rw [Complex.cot_eq_cos_div_sin, hcos, hsin]
    push_cast
    ring

private lemma cosh_one_div_twenty_sq_lt_two : Real.cosh (1 / 20) ^ 2 < 2 := by
  have h1 : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20)) := by
    linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
  have h2 : Real.exp (1 / 20) ≤ 20 / 19 := by
    rw [← neg_neg (1 / 20 : ℝ), Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have h3 : Real.exp (-(1 / 20)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hcosh_le : Real.cosh (1 / 20) ≤ 39 / 38 := by
    rw [Real.cosh_eq]
    linarith
  have hcosh_pos : 0 < Real.cosh (1 / 20) := Real.cosh_pos _
  nlinarith

/-- Explicit critical-line counterexamples refuting both `misprintedCoeffD_line215` and
`misprintedCoeffD_pStar_only` at `t > 0` with `(omega t).re = 5 * π / 2` and
`(omega t).im = -1 / 20`. -/
theorem section3_line215_errata_counterexample :
    ∃ t : ℝ, 0 < t ∧ (omega t).re = 5 * Real.pi / 2 ∧ (omega t).im = -(1 / 20 : ℝ) ∧
      0 < (coeffD 1 0 (omega t)).re ∧ (coeffD 1 0 (omega t)).im = 0 ∧
      misprintedCoeffD_line215 1 0 (omega t) = 0 ∧
      (misprintedCoeffD_pStar_only 1 0 (omega t)).re = 0 ∧
      misprintedCoeffD_line215 1 0 (omega t) ≠ coeffD 1 0 (omega t) ∧
      misprintedCoeffD_pStar_only 1 0 (omega t) ≠ coeffD 1 0 (omega t) := by
  obtain ⟨t, ht_pos, hre⟩ := exists_omega_re_eq_five_pi_div_two
  have him : (omega t).im = -(1 / 20 : ℝ) := omega_im_of_re_eq_five_pi_div_two hre
  obtain ⟨hsin_inv, hcot⟩ := sin_inv_and_cot_at_five_pi_div_two hre him
  let a : ℝ := Real.sinh (1 / 20) / Real.cosh (1 / 20)
  let b : ℝ := (Real.cosh (1 / 20))⁻¹
  have hd_eq : coeffD 1 0 (omega t) = (((1 / 2 : ℝ) * (b ^ 2 - a ^ 2) : ℝ) : ℂ) := by
    rw [coeffD_1_0, hsin_inv, hcot]
    change (1 / 2 : ℂ) * (((a : ℂ) * I) ^ 2 + (b : ℂ) ^ 2) = _
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  have hd_re_pos : 0 < (coeffD 1 0 (omega t)).re := by
    rw [hd_eq, Complex.ofReal_re]
    have hcosh_pos : 0 < Real.cosh (1 / 20) := Real.cosh_pos _
    have hid := Real.cosh_sq_sub_sinh_sq (1 / 20)
    have hnum : 0 < 2 - Real.cosh (1 / 20) ^ 2 := by linarith [cosh_one_div_twenty_sq_lt_two]
    have hdiff : b ^ 2 - a ^ 2 = (2 - Real.cosh (1 / 20) ^ 2) / Real.cosh (1 / 20) ^ 2 := by
      dsimp [a, b]
      field_simp [hcosh_pos.ne']
      linarith
    rw [hdiff]
    exact mul_pos (by norm_num) (div_pos hnum (sq_pos_of_pos hcosh_pos))
  have hd_im_zero : (coeffD 1 0 (omega t)).im = 0 := by
    rw [hd_eq, Complex.ofReal_im]
  have hmis215 : misprintedCoeffD_line215 1 0 (omega t) = 0 :=
    misprintedCoeffD_line215_one_zero (omega t)
  have hpstar_eq :
      misprintedCoeffD_pStar_only 1 0 (omega t) =
        (((1 / 2 : ℝ) * (-a ^ 3 + 5 * a * b ^ 2) : ℝ) : ℂ) * I := by
    rw [misprintedCoeffD_pStar_only_one_zero, hsin_inv, hcot]
    change (1 / 2 : ℂ) * (((a : ℂ) * I) ^ 3 + 5 * ((a : ℂ) * I) * (b : ℂ) ^ 2) = _
    rw [mul_pow, show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
    push_cast
    ring
  have hpstar_re_zero : (misprintedCoeffD_pStar_only 1 0 (omega t)).re = 0 := by
    rw [hpstar_eq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  have hne1 : misprintedCoeffD_line215 1 0 (omega t) ≠ coeffD 1 0 (omega t) := by
    intro h
    rw [hmis215] at h
    have hre0 := congrArg Complex.re h
    rw [Complex.zero_re] at hre0
    exact hd_re_pos.ne hre0
  have hne2 : misprintedCoeffD_pStar_only 1 0 (omega t) ≠ coeffD 1 0 (omega t) := by
    intro h
    have hre0 := congrArg Complex.re h
    rw [hpstar_re_zero] at hre0
    exact hd_re_pos.ne hre0
  exact ⟨t, ht_pos, hre, him, hd_re_pos, hd_im_zero, hmis215, hpstar_re_zero, hne1, hne2⟩

end Papers.arxiv_2203_07863

end
