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

public import Papers.arxiv_2210_15485.NegativeIndexBinet

/-!
# Section 6 Negative-Index Parity Examples

Formalization of all five closed-form evaluations in Section 6 (`main.tex:457-548`) of
`arXiv:2210.15485v1` (*A Double Chebyshev Series: Derivation And Evaluation*, by Robert Reynolds
and Allan Stauffer) at `k = N + 1` (`N : ℕ`) and for every nonzero complex parameter `a : ℂ`
(`a ≠ 0`), derived from the general negative-index parity difference identity
(`chebyDoubleSeries_neg_sub_self_nat_succ`) and Binet-root templates in
`Papers.«arxiv-2210.15485».NegativeIndexBinet`.

## Main declarations

* `Papers.«arxiv-2210.15485».example_6_1_one` — Example 6.1 (`main.tex:459-462`, `α = β = 1`).
* `Papers.«arxiv-2210.15485».example_6_2_two` — Example 6.2 (`main.tex:471-482`, `α = β = 2`),
  expressed in terms of the generalized exponential integral `Complex.expIntegralE (1 - k)`.
* `Papers.«arxiv-2210.15485».example_6_3_three` — Example 6.3 (`main.tex:491-504`, `α = β = 3`).
* `Papers.«arxiv-2210.15485».example_6_4_four` — Example 6.4 (`main.tex:513-524`, `α = β = 4`).
* `Papers.«arxiv-2210.15485».example_6_5_five` — Example 6.5 (`main.tex:533-546`, `α = β = 5`).
-/

public section

noncomputable section

open Complex Finset Filter
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2210_15485

/-! ### Private Helpers for Section 6 Specializations -/

private lemma exp_sub_I_nat_succ_mul_pi (N : ℕ) (w : ℂ) :
    Complex.exp (w - Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ)) =
      (-1 : ℂ) ^ (N + 1) * Complex.exp w := by
  have hsplit : w - Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ) =
      w + -(Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ)) := by ring
  rw [hsplit, Complex.exp_add, Complex.exp_neg, exp_I_nat_succ_mul_pi N,
    ← inv_pow, inv_neg, inv_one, mul_comm]

private lemma neg_pow_sub_self_exp_I_pi (N : ℕ) (a : ℂ) :
    (-a) ^ (N + 1) - a ^ (N + 1) * Complex.exp (Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ)) =
      0 := by
  rw [exp_I_nat_succ_mul_pi N, neg_pow]
  ring

private lemma neg_one_pow_mul_two_eq_one (N : ℕ) : (-1 : ℂ) ^ (N * 2) = 1 := by
  rw [mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma cpow_nat_succ (w : ℂ) (N : ℕ) : w ^ ((N : ℂ) + 1) = w ^ (N + 1) := by
  rw [← Complex.cpow_natCast]; push_cast; rfl

private lemma cpow_neg_nat_succ (w : ℂ) (N : ℕ) : w ^ (-((N : ℂ) + 1)) = (w ^ (N + 1))⁻¹ := by
  rw [Complex.cpow_neg, cpow_nat_succ]

private lemma antidiag_one_one_diff_term (N : ℕ) (z : ℂ) (d : ℕ) :
    (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) / z ^ d) *
        (∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd (-1) (-1) p.1 p.2) -
      (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) / z ^ d) *
        (∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd 1 1 p.1 p.2) =
    (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * ((d : ℂ) + 1) * ((-1) / z) ^ d) -
      (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * ((d : ℂ) + 1) * (1 / z) ^ d) := by
  have hs1 : ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd 1 1 p.1 p.2 = (d : ℂ) + 1 := by
    simp
  have hs2 : ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd (-1) (-1) p.1 p.2 =
      (-1 : ℂ) ^ d * ((d : ℂ) + 1) := by
    have hdiff : ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd (-1) (-1) p.1 p.2 -
        ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd 1 1 p.1 p.2 =
        (-1 + (-1 : ℂ) ^ d) * ((d : ℂ) + 1) := by
      rw [← Finset.sum_sub_distrib, ← hs1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [chebyshevDoubleProd_neg_sub_self, Finset.mem_antidiagonal.mp hp]
    rw [hs1] at hdiff
    linear_combination hdiff
  rw [hs1, hs2, neg_div, neg_pow]
  ring

/-! ### Example 6.1 (`main.tex:459-462`, `α = β = 1`) -/

/-- **Example 6.1** (`main.tex:459-462`): closed-form evaluation at `α = β = 1` and
`k = N + 1` (`N : ℕ`) for every nonzero `a : ℂ`. -/
theorem example_6_1_one (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    let k : ℂ := (N : ℂ) + 1
    let pi : ℂ := (Real.pi : ℂ)
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd 1 1 p.1 p.2) /
        ((a * pi) ^ (p.1 + p.2) * Hypergeometric.bilateralPochhammer k (1 - ((p.1 +
          p.2 : ℕ) : ℤ))) =
      (Complex.exp (-(a + Complex.I * k) * pi) / ((a * pi) ^ k * k)) *
        (k * (1 + k + a * pi) * Complex.incompleteGamma k (-a * pi) +
          Complex.exp (a * pi) *
            (((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (1 + k) * pi ^ k -
              Complex.exp ((a + Complex.I * k) * pi) * k * (1 + k - a * pi) *
                Complex.incompleteGamma k (a * pi))) := by
  dsimp only
  set k : ℂ := (N : ℂ) + 1
  set pi : ℂ := (Real.pi : ℂ)
  set z : ℂ := a * pi
  have hpi : pi ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : z ≠ 0 := mul_ne_zero ha hpi
  have hk : k ≠ 0 := by dsimp [k]; exact_mod_cast Nat.succ_ne_zero N
  rw [chebyDoubleSeries_neg_sub_self_nat_succ N a 1 1,
    chebyDoubleSeries_nat_succ_eq_sum, chebyDoubleSeries_nat_succ_eq_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun d _ ↦ antidiag_one_one_diff_term N z d, Finset.sum_sub_distrib,
    sum_range_factorial_succ_mul_div_pow N (by norm_num : (-1 : ℂ) ≠ 0) hz,
    sum_range_factorial_succ_mul_div_pow N (by norm_num : (1 : ℂ) ≠ 0) hz]
  have hexp1 : Complex.exp (-(a + Complex.I * k) * pi) =
      (-1 : ℂ) ^ (N + 1) * Complex.exp (-z) := by
    have harg : -(a + Complex.I * k) * pi = -z - Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ) := by
      dsimp [k, pi, z]; ring
    rw [harg, exp_sub_I_nat_succ_mul_pi]
  have hexp2 : Complex.exp ((a + Complex.I * k) * pi) =
      (-1 : ℂ) ^ (N + 1) * Complex.exp z := by
    have harg : (a + Complex.I * k) * pi = z + Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ) := by
      dsimp [k, pi, z]; ring
    rw [harg, Complex.exp_add, exp_I_nat_succ_mul_pi N, mul_comm]
  rw [hexp1, hexp2]
  dsimp only [k]
  rw [cpow_nat_succ z N, cpow_nat_succ (-a) N, cpow_nat_succ a N, cpow_nat_succ pi N,
    neg_pow_sub_self_exp_I_pi]
  have hexp_inv : Complex.exp (-z) = (Complex.exp z)⁻¹ := Complex.exp_neg z
  have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hz1 : z / -1 = -z := by rw [div_neg, div_one]
  have hz2 : z / 1 = z := div_one z
  have hneg_a : -a * pi = -z := by dsimp [z]; ring
  rw [hz1, hz2, hneg_a, hexp_inv]
  have hzk : z ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hz
  have hpow_neg : (-1 / z) ^ (N + 1) = (-1 : ℂ) ^ (N + 1) / z ^ (N + 1) := div_pow (-1) z (N + 1)
  have hpow_pos : (1 / z) ^ (N + 1) = 1 / z ^ (N + 1) := by rw [div_pow, one_pow]
  rw [hpow_neg, hpow_pos]
  have hk' : (N : ℂ) + 1 ≠ 0 := hk
  field_simp [hk', hzk, hexp_ne]
  ring_nf
  simp only [neg_one_pow_mul_two_eq_one]
  ring

/-! ### Example 6.2 (`main.tex:471-482`, `α = β = 2`) -/

private lemma example_6_2_pow_ratios (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    let pi : ℂ := (Real.pi : ℂ)
    let s3 : ℂ := (Real.sqrt 3 : ℂ)
    (((-2 + s3) * pi) ^ (N + 1) * (a ^ (N + 1)) *
        ((-((-2 + s3) * a * pi)) ^ (N + 1))⁻¹ = (-1 : ℂ) ^ (N + 1)) ∧
    (((-2 + s3) * pi) ^ (N + 1) * (-a) ^ (N + 1) *
        (((-2 + s3) * a * pi) ^ (N + 1))⁻¹ = (-1 : ℂ) ^ (N + 1)) ∧
    (((-2 + s3) * pi) ^ (N + 1) * (-a) ^ (N + 1) *
        ((-((2 + s3) * a * pi)) ^ (N + 1))⁻¹ =
        (-1 : ℂ) ^ (N + 1) * ((2 - s3) ^ 2) ^ (N + 1)) ∧
    (((-2 + s3) * pi) ^ (N + 1) * (a ^ (N + 1)) *
        (((2 + s3) * a * pi) ^ (N + 1))⁻¹ =
        (-1 : ℂ) ^ (N + 1) * ((2 - s3) ^ 2) ^ (N + 1)) := by
  dsimp only
  set pi : ℂ := (Real.pi : ℂ)
  set s3 : ℂ := (Real.sqrt 3 : ℂ)
  have hs3_sq : s3 ^ 2 = (2 : ℂ) ^ 2 - 1 := by
    dsimp [s3]; norm_cast; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hpi : pi ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr_ne : 2 + s3 ≠ 0 := fun h ↦ by
    have : s3 ^ 2 = (-2) ^ 2 := congrArg (· ^ 2) (eq_neg_of_add_eq_zero_right h)
    rw [hs3_sq] at this; norm_num at this
  have hrinv_ne : 2 - s3 ≠ 0 := fun h ↦ by
    have : s3 ^ 2 = 2 ^ 2 := congrArg (· ^ 2) (sub_eq_zero.mp h).symm
    rw [hs3_sq] at this; norm_num at this
  have h_inv_rel : (2 - s3) * (2 + s3) = 1 := by
    calc (2 - s3) * (2 + s3) = 2 ^ 2 - s3 ^ 2 := by ring
      _ = 1 := by rw [hs3_sq]; ring
  have hsign2 : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
  have hnz1 : ((-2 + s3) * pi) ^ (N + 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by intro h; apply hrinv_ne; linear_combination -h) hpi)
  have hnz2 : a ^ (N + 1) ≠ 0 := pow_ne_zero _ ha
  have hinv1 : ((-1 : ℂ) ^ (N + 1))⁻¹ = (-1 : ℂ) ^ (N + 1) := by rw [← inv_pow, inv_neg, inv_one]
  have hsq_eq : ((-2 + s3) * pi) ^ (N + 1) * (((2 + s3) * pi) ^ (N + 1))⁻¹ =
      (-1 : ℂ) ^ (N + 1) * ((2 - s3) ^ 2) ^ (N + 1) := by
    rw [← inv_pow, ← mul_pow, ← neg_pow]; congr 1
    field_simp [hr_ne, hpi]; linear_combination (2 - s3) * h_inv_rel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hneg : -((-2 + s3) * a * pi) = -(1 : ℂ) * (((-2 + s3) * pi) * a) := by ring
    rw [hneg, mul_pow (-(1 : ℂ)), neg_pow 1 (N + 1), one_pow, mul_one, mul_inv,
      mul_pow ((-2 + s3) * pi), hinv1]
    field_simp [hnz1, hnz2]
  · have hpos : (-2 + s3) * a * pi = ((-2 + s3) * pi) * a := by ring
    rw [hpos, mul_pow ((-2 + s3) * pi), mul_inv, neg_pow a (N + 1)]
    field_simp [hnz1, hnz2]
  · have hneg : -((2 + s3) * a * pi) = -(1 : ℂ) * (((2 + s3) * pi) * a) := by ring
    rw [hneg, mul_pow (-(1 : ℂ)), neg_pow 1 (N + 1), one_pow, mul_one,
      mul_inv ((-1 : ℂ) ^ (N + 1)), mul_pow ((2 + s3) * pi),
      mul_inv (((2 + s3) * pi) ^ (N + 1)), neg_pow a (N + 1), hinv1]
    calc ((-2 + s3) * pi) ^ (N + 1) * ((-1 : ℂ) ^ (N + 1) * a ^ (N + 1)) *
          ((-1 : ℂ) ^ (N + 1) * ((((2 + s3) * pi) ^ (N + 1))⁻¹ * (a ^ (N + 1))⁻¹))
        = ((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1)) * (a ^ (N + 1) * (a ^ (N + 1))⁻¹) *
            (((-2 + s3) * pi) ^ (N + 1) * (((2 + s3) * pi) ^ (N + 1))⁻¹) := by ring
      _ = (-1 : ℂ) ^ (N + 1) * ((2 - s3) ^ 2) ^ (N + 1) := by
          rw [hsign2, mul_inv_cancel₀ hnz2, hsq_eq, one_mul, one_mul]
  · have hpos : (2 + s3) * a * pi = ((2 + s3) * pi) * a := by ring
    rw [hpos, mul_pow ((2 + s3) * pi), mul_inv]
    calc ((-2 + s3) * pi) ^ (N + 1) * a ^ (N + 1) *
          ((((2 + s3) * pi) ^ (N + 1))⁻¹ * (a ^ (N + 1))⁻¹)
        = (a ^ (N + 1) * (a ^ (N + 1))⁻¹) *
            (((-2 + s3) * pi) ^ (N + 1) * (((2 + s3) * pi) ^ (N + 1))⁻¹) := by ring
      _ = (-1 : ℂ) ^ (N + 1) * ((2 - s3) ^ 2) ^ (N + 1) := by
          rw [mul_inv_cancel₀ hnz2, hsq_eq, one_mul]

/-- **Example 6.2** (`main.tex:471-482`): closed-form evaluation at `α = β = 2` and
`k = N + 1` (`N : ℕ`) for every nonzero `a : ℂ`. -/
theorem example_6_2_two (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    let k : ℂ := (N : ℂ) + 1
    let pi : ℂ := (Real.pi : ℂ)
    let s3 : ℂ := (Real.sqrt 3 : ℂ)
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd 2 2 p.1 p.2) /
        ((a * pi) ^ (p.1 + p.2) * Hypergeometric.bilateralPochhammer k (1 - ((p.1 +
          p.2 : ℕ) : ℤ))) =
      (a ^ (-k) * Complex.exp (-((2 + s3) * a + Complex.I * k) * pi) / (12 * k)) *
        (6 * Complex.exp ((2 + s3) * a * pi) *
            ((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (2 + k) +
          k *
            (-a ^ k * Complex.exp (4 * a * pi + Complex.I * k * pi) *
                (6 + 2 * s3 + 3 * k + 3 * (-2 + s3) * a * pi) *
                Complex.expIntegralE (1 - k) (-((-2 + s3) * a * pi)) +
              (-a) ^ k * Complex.exp (2 * s3 * a * pi) *
                (6 + 2 * s3 + 3 * k - 3 * (-2 + s3) * a * pi) *
                Complex.expIntegralE (1 - k) ((-2 + s3) * a * pi) +
              (-a) ^ k * (6 - 2 * s3 + 3 * k + 3 * (2 + s3) * a * pi) *
                Complex.expIntegralE (1 - k) (-((2 + s3) * a * pi)) +
              a ^ k * Complex.exp ((2 * (2 + s3) * a + Complex.I * k) * pi) *
                (-6 + 2 * s3 - 3 * k + 3 * (2 + s3) * a * pi) *
                Complex.expIntegralE (1 - k) ((2 + s3) * a * pi))) := by
  dsimp only
  have hs3_sq : ((Real.sqrt 3 : ℂ)) ^ 2 = (2 : ℂ) ^ 2 - 1 := by
    norm_cast; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [chebyDoubleSeries_neg_sub_self_nat_succ_even_form N ha hs3_ne hs3_sq]
  set k : ℂ := (N : ℂ) + 1
  set pi : ℂ := (Real.pi : ℂ)
  set s3 : ℂ := (Real.sqrt 3 : ℂ)
  have hpi : pi ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hrinv_ne : -2 + s3 ≠ 0 := fun h ↦ by
    have : s3 ^ 2 = 2 ^ 2 := congrArg (· ^ 2) (by linear_combination h : s3 = 2)
    rw [hs3_sq] at this; norm_num at this
  have hexp_out : Complex.exp (-((2 + s3) * a + Complex.I * k) * pi) =
      (-1 : ℂ) ^ (N + 1) * Complex.exp (-((2 + s3) * a * pi)) := by
    have harg : -((2 + s3) * a + Complex.I * k) * pi =
        -((2 + s3) * a * pi) - Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ) := by
      dsimp only [k, pi]; ring
    rw [harg, exp_sub_I_nat_succ_mul_pi]
  rw [hexp_out]
  dsimp only [k]
  rw [expIntegralE_one_sub_nat_succ, expIntegralE_one_sub_nat_succ,
    expIntegralE_one_sub_nat_succ, expIntegralE_one_sub_nat_succ,
    cpow_neg_nat_succ a N, cpow_neg_nat_succ ((-2 + s3) * pi) N,
    cpow_nat_succ (-a) N, cpow_nat_succ a N, cpow_nat_succ ((2 - s3) * pi) N,
    cpow_nat_succ ((2 - s3) ^ 2) N, neg_pow_sub_self_exp_I_pi]
  obtain ⟨h1, h2, h3, h4⟩ := example_6_2_pow_ratios N ha
  have h_coeff :
      -a ^ (N + 1) * Complex.exp (4 * a * pi + Complex.I * ((N : ℂ) + 1) * pi) *
          (6 + 2 * s3 + 3 * ((N : ℂ) + 1) + 3 * (-2 + s3) * a * pi) *
          (((-((-2 + s3) * a * pi)) ^ (N + 1))⁻¹ *
            Complex.incompleteGamma ((N : ℂ) + 1) (-((-2 + s3) * a * pi))) +
        (-a) ^ (N + 1) * Complex.exp (2 * s3 * a * pi) *
          (6 + 2 * s3 + 3 * ((N : ℂ) + 1) - 3 * (-2 + s3) * a * pi) *
          ((((-2 + s3) * a * pi) ^ (N + 1))⁻¹ *
            Complex.incompleteGamma ((N : ℂ) + 1) ((-2 + s3) * a * pi)) +
        (-a) ^ (N + 1) *
          (6 - 2 * s3 + 3 * ((N : ℂ) + 1) + 3 * (2 + s3) * a * pi) *
          (((-((2 + s3) * a * pi)) ^ (N + 1))⁻¹ *
            Complex.incompleteGamma ((N : ℂ) + 1) (-((2 + s3) * a * pi))) +
        a ^ (N + 1) *
          Complex.exp ((2 * (2 + s3) * a + Complex.I * ((N : ℂ) + 1)) * pi) *
          (-6 + 2 * s3 - 3 * ((N : ℂ) + 1) + 3 * (2 + s3) * a * pi) *
          ((((2 + s3) * a * pi) ^ (N + 1))⁻¹ *
            Complex.incompleteGamma ((N : ℂ) + 1) ((2 + s3) * a * pi)) =
      (((-2 + s3) * pi) ^ (N + 1))⁻¹ * ((-1 : ℂ) ^ (N + 1) *
        (-Complex.exp (2 * (2 : ℂ) * a * pi + Complex.I * ((N : ℂ) + 1) * pi) *
            (2 * s3 ^ 2 + 2 * s3 + s3 ^ 2 * ((N : ℂ) + 1) + s3 ^ 2 * (-2 + s3) * a * pi) *
            Complex.incompleteGamma ((N : ℂ) + 1) (-((-2 + s3) * a * pi)) +
          Complex.exp (2 * s3 * a * pi) *
            (2 * s3 ^ 2 + 2 * s3 + s3 ^ 2 * ((N : ℂ) + 1) - s3 ^ 2 * (-2 + s3) * a * pi) *
            Complex.incompleteGamma ((N : ℂ) + 1) ((-2 + s3) * a * pi) +
          ((2 - s3) ^ 2) ^ (N + 1) *
            ((2 * s3 ^ 2 - 2 * s3 + s3 ^ 2 * ((N : ℂ) + 1) + s3 ^ 2 * (2 + s3) * a * pi) *
                Complex.incompleteGamma ((N : ℂ) + 1) (-((2 + s3) * a * pi)) +
              Complex.exp ((2 * (2 + s3) * a + Complex.I * ((N : ℂ) + 1)) * pi) *
                (-2 * s3 ^ 2 + 2 * s3 - s3 ^ 2 * ((N : ℂ) + 1) + s3 ^ 2 * (2 + s3) * a * pi) *
                Complex.incompleteGamma ((N : ℂ) + 1) ((2 + s3) * a * pi)))) := by
    have hnz : ((-2 + s3) * pi) ^ (N + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero hrinv_ne hpi)
    rw [eq_inv_mul_iff_mul_eq₀ hnz]
    calc
      ((-2 + s3) * pi) ^ (N + 1) * _ =
          -(((-2 + s3) * pi) ^ (N + 1) * a ^ (N + 1) *
              ((-((-2 + s3) * a * pi)) ^ (N + 1))⁻¹) *
            Complex.exp (4 * a * pi + Complex.I * ((N : ℂ) + 1) * pi) *
            (6 + 2 * s3 + 3 * ((N : ℂ) + 1) + 3 * (-2 + s3) * a * pi) *
            Complex.incompleteGamma ((N : ℂ) + 1) (-((-2 + s3) * a * pi)) +
          (((-2 + s3) * pi) ^ (N + 1) * (-a) ^ (N + 1) *
              (((-2 + s3) * a * pi) ^ (N + 1))⁻¹) *
            Complex.exp (2 * s3 * a * pi) *
            (6 + 2 * s3 + 3 * ((N : ℂ) + 1) - 3 * (-2 + s3) * a * pi) *
            Complex.incompleteGamma ((N : ℂ) + 1) ((-2 + s3) * a * pi) +
          (((-2 + s3) * pi) ^ (N + 1) * (-a) ^ (N + 1) *
              ((-((2 + s3) * a * pi)) ^ (N + 1))⁻¹) *
            (6 - 2 * s3 + 3 * ((N : ℂ) + 1) + 3 * (2 + s3) * a * pi) *
            Complex.incompleteGamma ((N : ℂ) + 1) (-((2 + s3) * a * pi)) +
          (((-2 + s3) * pi) ^ (N + 1) * a ^ (N + 1) *
              (((2 + s3) * a * pi) ^ (N + 1))⁻¹) *
            Complex.exp ((2 * (2 + s3) * a + Complex.I * ((N : ℂ) + 1)) * pi) *
            (-6 + 2 * s3 - 3 * ((N : ℂ) + 1) + 3 * (2 + s3) * a * pi) *
            Complex.incompleteGamma ((N : ℂ) + 1) ((2 + s3) * a * pi) := by ring
      _ = _ := by
        have h4_eq : (2 : ℂ) * 2 = 4 := by norm_num
        rw [h1, h2, h3, h4, hs3_sq, h4_eq]
        ring
  rw [h_coeff, hs3_sq]
  ring_nf
  simp only [neg_one_pow_mul_two_eq_one]
  ring

/-! ### Example 6.3 (`main.tex:491-504`, `α = β = 3`) -/

/-- **Example 6.3** (`main.tex:491-504`): closed-form evaluation at `α = β = 3` and
`k = N + 1` (`N : ℕ`) for every nonzero `a : ℂ`. -/
theorem example_6_3_three (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    let k : ℂ := (N : ℂ) + 1
    let pi : ℂ := (Real.pi : ℂ)
    let s2 : ℂ := (Real.sqrt 2 : ℂ)
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd 3 3 p.1 p.2) /
        ((a * pi) ^ (p.1 + p.2) * Hypergeometric.bilateralPochhammer k (1 - ((p.1 +
          p.2 : ℕ) : ℤ))) =
      (1 / (16 * k)) * (-3 + 2 * s2) ^ (-2 * k) * a ^ (-k) * ((-3 + 2 * s2) * a) ^ (-k) *
        Complex.exp ((-((3 + 2 * s2) * a) + 2 * Complex.I * k) * pi) *
        (-((3 + 2 * s2) * pi)) ^ (-k) *
        (8 * (3 - 2 * s2) ^ (2 * k) * (-a) ^ k * Complex.exp ((3 + 2 * s2) * a * pi) *
            ((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (2 + k) * pi ^ k +
          (3 - 2 * s2) ^ (3 * k) * (-a) ^ k * k *
            (8 - 3 * s2 + 4 * k + 4 * (3 + 2 * s2) * a * pi) *
            Complex.incompleteGamma k (-((3 + 2 * s2) * a * pi)) +
          ((-3 + 2 * s2) * a) ^ k * k *
            (-Complex.exp (6 * a * pi + Complex.I * k * pi) *
                (8 + 3 * s2 + 4 * k + 4 * (-3 + 2 * s2) * a * pi) *
                Complex.incompleteGamma k ((3 - 2 * s2) * a * pi) +
              Complex.exp (4 * s2 * a * pi) *
                ((8 + 3 * s2 + 4 * k + 4 * (3 - 2 * s2) * a * pi) *
                    Complex.incompleteGamma k ((-3 + 2 * s2) * a * pi) +
                  (3 - 2 * s2) ^ (2 * k) * Complex.exp (6 * a * pi + Complex.I * k * pi) *
                    (-8 + 3 * s2 - 4 * k + 4 * (3 + 2 * s2) * a * pi) *
                    Complex.incompleteGamma k ((3 + 2 * s2) * a * pi)))) := by
  dsimp only
  have hs_sq : (2 * (Real.sqrt 2 : ℂ)) ^ 2 = (3 : ℂ) ^ 2 - 1 := by
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    linear_combination 4 * h2
  have hs_ne : 2 * (Real.sqrt 2 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have h8 : (3 : ℂ) ^ 2 - 1 = 8 := by norm_num
  have h4 : (8 : ℂ) / 2 = 4 := by norm_num
  have h6 : (2 : ℂ) * 3 = 6 := by norm_num
  have h4s2 : (2 : ℂ) * (2 * (Real.sqrt 2 : ℂ)) = 4 * (Real.sqrt 2 : ℂ) := by ring
  rw [chebyDoubleSeries_neg_sub_self_nat_succ_odd_form N ha hs_ne hs_sq, hs_sq, h8, h4, h6, h4s2]
  ring

/-! ### Example 6.4 (`main.tex:513-524`, `α = β = 4`) -/

/-- **Example 6.4** (`main.tex:513-524`): closed-form evaluation at `α = β = 4` and
`k = N + 1` (`N : ℕ`) for every nonzero `a : ℂ`. -/
theorem example_6_4_four (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    let k : ℂ := (N : ℂ) + 1
    let pi : ℂ := (Real.pi : ℂ)
    let s15 : ℂ := (Real.sqrt 15 : ℂ)
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd 4 4 p.1 p.2) /
        ((a * pi) ^ (p.1 + p.2) * Hypergeometric.bilateralPochhammer k (1 - ((p.1 +
          p.2 : ℕ) : ℤ))) =
      (a ^ (-k) * Complex.exp (-((4 + s15) * a * pi)) * ((-4 + s15) * pi) ^ (-k) / (60 * k)) *
        (30 * Complex.exp ((4 + s15) * a * pi) *
            ((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (2 + k) *
            ((4 - s15) * pi) ^ k -
          Complex.exp (8 * a * pi + Complex.I * k * pi) * k *
            (30 + 4 * s15 + 15 * k + 15 * (-4 + s15) * a * pi) *
            Complex.incompleteGamma k (-((-4 + s15) * a * pi)) +
          Complex.exp (2 * s15 * a * pi) * k *
            (30 + 4 * s15 + 15 * k - 15 * (-4 + s15) * a * pi) *
            Complex.incompleteGamma k ((-4 + s15) * a * pi) +
          (31 - 8 * s15) ^ k * k *
            ((30 - 4 * s15 + 15 * k + 15 * (4 + s15) * a * pi) *
                Complex.incompleteGamma k (-((4 + s15) * a * pi)) +
              Complex.exp ((2 * (4 + s15) * a + Complex.I * k) * pi) *
                (-30 + 4 * s15 - 15 * k + 15 * (4 + s15) * a * pi) *
                Complex.incompleteGamma k ((4 + s15) * a * pi))) := by
  dsimp only
  have hs_sq : ((Real.sqrt 15 : ℂ)) ^ 2 = (4 : ℂ) ^ 2 - 1 := by
    norm_cast; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hs_ne : (Real.sqrt 15 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [chebyDoubleSeries_neg_sub_self_nat_succ_even_form N ha hs_ne hs_sq]
  have hsq_31 : ((4 : ℂ) - (Real.sqrt 15 : ℂ)) ^ 2 = 31 - 8 * (Real.sqrt 15 : ℂ) := by
    linear_combination hs_sq
  rw [hsq_31, hs_sq]
  norm_num

/-! ### Example 6.5 (`main.tex:533-546`, `α = β = 5`) -/

/-- **Example 6.5** (`main.tex:533-546`): closed-form evaluation at `α = β = 5` and
`k = N + 1` (`N : ℕ`) for every nonzero `a : ℂ`. -/
theorem example_6_5_five (N : ℕ) {a : ℂ} (ha : a ≠ 0) :
    let k : ℂ := (N : ℂ) + 1
    let pi : ℂ := (Real.pi : ℂ)
    let s6 : ℂ := (Real.sqrt 6 : ℂ)
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd 5 5 p.1 p.2) /
        ((a * pi) ^ (p.1 + p.2) * Hypergeometric.bilateralPochhammer k (1 - ((p.1 +
          p.2 : ℕ) : ℤ))) =
      ((-5 + 2 * s6) ^ (-2 * k) * a ^ (-k) * ((-5 + 2 * s6) * a) ^ (-k) / (48 * k)) *
        Complex.exp ((-((5 + 2 * s6) * a) + 2 * Complex.I * k) * pi) *
        (-((5 + 2 * s6) * pi)) ^ (-k) *
        (24 * (5 - 2 * s6) ^ (2 * k) * (-a) ^ k * Complex.exp ((5 + 2 * s6) * a * pi) *
            ((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (2 + k) * pi ^ k +
          (5 - 2 * s6) ^ (3 * k) * (-a) ^ k * k *
            (24 - 5 * s6 + 12 * k + 12 * (5 + 2 * s6) * a * pi) *
            Complex.incompleteGamma k (-((5 + 2 * s6) * a * pi)) +
          ((-5 + 2 * s6) * a) ^ k * k *
            (-Complex.exp (10 * a * pi + Complex.I * k * pi) *
                (24 + 5 * s6 + 12 * k + 12 * (-5 + 2 * s6) * a * pi) *
                Complex.incompleteGamma k ((5 - 2 * s6) * a * pi) +
              Complex.exp (4 * s6 * a * pi) *
                ((24 + 5 * s6 + 12 * k + 12 * (5 - 2 * s6) * a * pi) *
                    Complex.incompleteGamma k ((-5 + 2 * s6) * a * pi) +
                  (5 - 2 * s6) ^ (2 * k) * Complex.exp (10 * a * pi + Complex.I * k * pi) *
                    (-24 + 5 * s6 - 12 * k + 12 * (5 + 2 * s6) * a * pi) *
                    Complex.incompleteGamma k ((5 + 2 * s6) * a * pi)))) := by
  dsimp only
  have hs_sq : (2 * (Real.sqrt 6 : ℂ)) ^ 2 = (5 : ℂ) ^ 2 - 1 := by
    have h6 : ((Real.sqrt 6 : ℂ)) ^ 2 = 6 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    linear_combination 4 * h6
  have hs_ne : 2 * (Real.sqrt 6 : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have h24 : (5 : ℂ) ^ 2 - 1 = 24 := by norm_num
  have h12 : (24 : ℂ) / 2 = 12 := by norm_num
  have h10 : (2 : ℂ) * 5 = 10 := by norm_num
  have h4s6 : (2 : ℂ) * (2 * (Real.sqrt 6 : ℂ)) = 4 * (Real.sqrt 6 : ℂ) := by ring
  rw [chebyDoubleSeries_neg_sub_self_nat_succ_odd_form N ha hs_ne hs_sq, hs_sq, h24, h12, h10, h4s6]
  ring

end Papers.arxiv_2210_15485

end
