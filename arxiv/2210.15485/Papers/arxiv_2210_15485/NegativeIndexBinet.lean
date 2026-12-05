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
# Negative-Index Parity Difference and Binet Antidiagonal Summation

Binet-root antidiagonal summation formulas, truncated exponential-gamma identities, and general
even/odd algebraic templates for Section 6 (`main.tex:453-548`) of `arXiv:2210.15485v1`
(*A Double Chebyshev Series: Derivation And Evaluation*, by Robert Reynolds and Allan Stauffer).

## Main declarations

* `Papers.«arxiv-2210.15485».chebyDoubleSeries_neg_sub_self_nat_succ` — negative-index parity
  difference identity (`main.tex:455`) at `k = N + 1` (`N : ℕ`).
* `Papers.«arxiv-2210.15485».binet_root_props` — reciprocal and quadratic relations for the Binet
  root `r = m + s` when `s ≠ 0` and `s^2 = m^2 - 1`.
* `Papers.«arxiv-2210.15485».chebyDoubleSeries_neg_sub_self_nat_succ_even_form` — general
  four-term upper incomplete gamma identity for any nonzero `a : ℂ` and `s^2 = m^2 - 1`.
* `Papers.«arxiv-2210.15485».chebyDoubleSeries_neg_sub_self_nat_succ_odd_form` — general
  pre-factored upper incomplete gamma identity for any nonzero `a : ℂ` and `s^2 = m^2 - 1`.
-/

public section

noncomputable section

open Complex Finset Filter
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2210_15485

/-! ### General Negative-Index Parity Difference (`main.tex:455`) -/

/-- General negative-index parity difference at `k = N + 1` (`N : ℕ`, `main.tex:455`):
replacing `(α, β) ↦ (-α, -β)` and subtracting yields the parity factor `-1 + (-1)^(n + p)`. -/
theorem chebyDoubleSeries_neg_sub_self_nat_succ (N : ℕ) (a α β : ℂ) :
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd α β p.1 p.2) /
        ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer ((N : ℂ) + 1)
            (1 - ((p.1 + p.2 : ℕ) : ℤ))) =
      chebyDoubleSeries a ((N : ℂ) + 1) (-α) (-β) -
        chebyDoubleSeries a ((N : ℂ) + 1) α β := by
  rw [chebyDoubleSeries_def, chebyDoubleSeries_def,
    ← (summable_chebyDoubleSeriesTerm_nat_succ a (-α) (-β) N).tsum_sub
      (summable_chebyDoubleSeriesTerm_nat_succ a α β N)]
  refine tsum_congr fun p ↦ ?_
  simp only [chebyDoubleSeriesTerm_def, ← sub_div, chebyshevDoubleProd_neg_sub_self]

/-! ### Integer-Shift Complex Power and Exponential-Integral Helpers -/

private lemma cpow_nat_succ (w : ℂ) (N : ℕ) : w ^ ((N : ℂ) + 1) = w ^ (N + 1) := by
  rw [← Complex.cpow_natCast]; push_cast; rfl

private lemma cpow_neg_nat_succ (w : ℂ) (N : ℕ) : w ^ (-((N : ℂ) + 1)) = (w ^ (N + 1))⁻¹ := by
  rw [Complex.cpow_neg, cpow_nat_succ]

private lemma cpow_two_mul_nat_succ (w : ℂ) (N : ℕ) :
    w ^ (2 * ((N : ℂ) + 1)) = (w ^ 2) ^ (N + 1) := by
  have h : (2 : ℂ) * ((N : ℂ) + 1) = (((2 * (N + 1)) : ℕ) : ℂ) := by push_cast; ring
  rw [h, Complex.cpow_natCast, pow_mul]

private lemma cpow_neg_two_mul_nat_succ (w : ℂ) (N : ℕ) :
    w ^ (-2 * ((N : ℂ) + 1)) = ((w ^ 2) ^ (N + 1))⁻¹ := by
  have h : (-2 : ℂ) * ((N : ℂ) + 1) = -(2 * ((N : ℂ) + 1)) := by ring
  rw [h, Complex.cpow_neg, cpow_two_mul_nat_succ]

private lemma cpow_three_mul_nat_succ (w : ℂ) (N : ℕ) :
    w ^ (3 * ((N : ℂ) + 1)) = (w ^ 3) ^ (N + 1) := by
  have h : (3 : ℂ) * ((N : ℂ) + 1) = (((3 * (N + 1)) : ℕ) : ℂ) := by push_cast; ring
  rw [h, Complex.cpow_natCast, pow_mul]

private lemma exp_nat_mul_pi_mul_I (n : ℕ) :
    Complex.exp ((n : ℂ) * (Real.pi : ℂ) * Complex.I) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, ih, one_mul, Complex.exp_pi_mul_I, pow_succ]

/-- Exponential identity `exp (I * (N + 1) * π) = (-1) ^ (N + 1)`. -/
theorem exp_I_nat_succ_mul_pi (N : ℕ) :
    Complex.exp (Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ)) = (-1 : ℂ) ^ (N + 1) := by
  have h : Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ) =
      (((N + 1 : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, exp_nat_mul_pi_mul_I]

private lemma exp_two_I_nat_succ_mul_pi (N : ℕ) :
    Complex.exp (2 * Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ)) = 1 := by
  have h : 2 * Complex.I * ((N : ℂ) + 1) * (Real.pi : ℂ) =
      (((2 * (N + 1) : ℕ) : ℂ) * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, exp_nat_mul_pi_mul_I, Even.neg_one_pow (even_two_mul _)]

/-- Generalized exponential integral `E_{1 - (N + 1)}(w)` in terms of
`Complex.incompleteGamma`. -/
theorem expIntegralE_one_sub_nat_succ (N : ℕ) (w : ℂ) :
    Complex.expIntegralE (1 - ((N : ℂ) + 1)) w =
      (w ^ (N + 1))⁻¹ * Complex.incompleteGamma ((N : ℂ) + 1) w := by
  rw [Complex.expIntegralE_apply, sub_sub_cancel_left, sub_sub_cancel, cpow_neg_nat_succ]

/-! ### Binet Antidiagonal and Truncated Exponential-Gamma Summation -/

private lemma eval_T_of_add_inv_eq {x r : ℂ} (hr : r ≠ 0) (hsum : r + r⁻¹ = 2 * x) (n : ℕ) :
    (Polynomial.Chebyshev.T ℂ n).eval x = (r ^ n + (r⁻¹) ^ n) / 2 := by
  have h2 := Polynomial.Chebyshev.two_mul_eval_T_of_mul_eq_one hsum (mul_inv_cancel₀ hr) n
  linear_combination h2 / 2

private lemma sum_antidiagonal_chebyshevDoubleProd_diag {x r : ℂ}
    (hr : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (hsum : r + r⁻¹ = 2 * x) (d : ℕ) :
    ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd x x p.1 p.2 =
      ((d : ℂ) + 1) / 4 * (r ^ d + (r⁻¹) ^ d) +
        (1 / (2 * (r - r⁻¹))) * (r ^ (d + 1) - (r⁻¹) ^ (d + 1)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
  have hterm : ∀ i ∈ Finset.range (d + 1),
      chebyshevDoubleProd x x i (d - i) =
        (r ^ d + (r⁻¹) ^ d) / 4 + ((r⁻¹) ^ d / 4) * (r ^ 2) ^ i +
          (r ^ d / 4) * ((r⁻¹) ^ 2) ^ i := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [chebyshevDoubleProd_def, eval_T_of_add_inv_eq hr hsum i,
      eval_T_of_add_inv_eq hr hsum (d - i)]
    have h1 : r ^ i * r ^ (d - i) = r ^ d := by rw [← pow_add, Nat.add_sub_of_le hid]
    have h2 : (r⁻¹) ^ i * (r⁻¹) ^ (d - i) = (r⁻¹) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hid]
    have h3 : r ^ i * (r⁻¹) ^ (d - i) = (r⁻¹) ^ d * (r ^ 2) ^ i := by
      calc r ^ i * (r⁻¹) ^ (d - i)
          = (r ^ i * (r⁻¹) ^ i) * (r ^ i * (r⁻¹) ^ (d - i)) := by
            rw [← mul_pow, hrr, one_pow, one_mul]
        _ = ((r⁻¹) ^ i * (r⁻¹) ^ (d - i)) * (r ^ 2) ^ i := by
            rw [← pow_mul, mul_comm 2 i, pow_mul]; ring
        _ = (r⁻¹) ^ d * (r ^ 2) ^ i := by rw [← pow_add, Nat.add_sub_of_le hid]
    have h4 : (r⁻¹) ^ i * r ^ (d - i) = r ^ d * ((r⁻¹) ^ 2) ^ i := by
      calc (r⁻¹) ^ i * r ^ (d - i)
          = (r ^ i * (r⁻¹) ^ i) * ((r⁻¹) ^ i * r ^ (d - i)) := by
            rw [← mul_pow, hrr, one_pow, one_mul]
        _ = (r ^ i * r ^ (d - i)) * ((r⁻¹) ^ 2) ^ i := by
            rw [← pow_mul, mul_comm 2 i, pow_mul]; ring
        _ = r ^ d * ((r⁻¹) ^ 2) ^ i := by rw [← pow_add, Nat.add_sub_of_le hid]
    rw [show ((r ^ i + (r⁻¹) ^ i) / 2) * ((r ^ (d - i) + (r⁻¹) ^ (d - i)) / 2) =
        (r ^ i * r ^ (d - i) + (r⁻¹) ^ i * (r⁻¹) ^ (d - i)) / 4 +
          (r ^ i * (r⁻¹) ^ (d - i)) / 4 + ((r⁻¹) ^ i * r ^ (d - i)) / 4 by ring, h1, h2, h3, h4]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    ← Finset.mul_sum, ← Finset.mul_sum, geom_sum_eq hr2]
  have hrinv2 : (r⁻¹) ^ 2 ≠ 1 := fun h ↦ hr2 <| by
    have hmul : r ^ 2 * (r⁻¹) ^ 2 = 1 := by rw [← mul_pow, hrr, one_pow]
    rwa [h, mul_one] at hmul
  rw [geom_sum_eq hrinv2]
  have hsub_ne : r - r⁻¹ ≠ 0 := fun h ↦ hr2 <| by
    have h1 : r = r⁻¹ := sub_eq_zero.mp h
    rw [sq, ← hrr]; nth_rw 2 [h1]
  have hsub2_ne : r ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2
  have hinv_sub2_ne : (r⁻¹) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hrinv2
  have hgeom1 : ((r⁻¹) ^ d / 4) * (((r ^ 2) ^ (d + 1) - 1) / (r ^ 2 - 1)) =
      (1 / (4 * (r - r⁻¹))) * (r ^ (d + 1) - (r⁻¹) ^ (d + 1)) := by
    have hp1 : (r⁻¹) ^ d * (r ^ 2) ^ (d + 1) = r ^ (d + 2) := by
      calc (r⁻¹) ^ d * (r ^ 2) ^ (d + 1) = (r⁻¹) ^ d * (r ^ d * r ^ (d + 2)) := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ = (r * r⁻¹) ^ d * r ^ (d + 2) := by rw [mul_pow]; ring
        _ = r ^ (d + 2) := by rw [hrr, one_pow, one_mul]
    rw [one_div_mul_eq_div, eq_div_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hsub_ne)]
    calc ((r⁻¹) ^ d / 4) * (((r ^ 2) ^ (d + 1) - 1) / (r ^ 2 - 1)) * (4 * (r - r⁻¹))
        = ((r⁻¹) ^ d * (r ^ 2) ^ (d + 1) - (r⁻¹) ^ d) * ((r - r⁻¹) / (r ^ 2 - 1)) := by ring
      _ = (r ^ (d + 2) - (r⁻¹) ^ d) * ((r - r⁻¹) / (r ^ 2 - 1)) := by rw [hp1]
      _ = r ^ (d + 1) - (r⁻¹) ^ (d + 1) := by
          rw [← mul_div_assoc, div_eq_iff hsub2_ne]
          calc (r ^ (d + 2) - (r⁻¹) ^ d) * (r - r⁻¹)
              = r ^ (d + 1) * (r * r - r * r⁻¹) - (r⁻¹) ^ d * (r - r⁻¹) := by
                rw [pow_succ r (d + 1)]; ring
            _ = r ^ (d + 1) * (r ^ 2 - 1) - (r⁻¹) ^ d * ((r * r⁻¹) * r - r⁻¹) := by
                rw [hrr, one_mul, ← sq]
            _ = (r ^ (d + 1) - (r⁻¹) ^ (d + 1)) * (r ^ 2 - 1) := by
                rw [pow_succ (r⁻¹) d]; ring
  have hgeom2 : (r ^ d / 4) * ((((r⁻¹) ^ 2) ^ (d + 1) - 1) / ((r⁻¹) ^ 2 - 1)) =
      (1 / (4 * (r - r⁻¹))) * (r ^ (d + 1) - (r⁻¹) ^ (d + 1)) := by
    have hp2 : r ^ d * ((r⁻¹) ^ 2) ^ (d + 1) = (r⁻¹) ^ (d + 2) := by
      calc r ^ d * ((r⁻¹) ^ 2) ^ (d + 1) = r ^ d * ((r⁻¹) ^ d * (r⁻¹) ^ (d + 2)) := by
            rw [← pow_mul, ← pow_add]; ring_nf
        _ = (r * r⁻¹) ^ d * (r⁻¹) ^ (d + 2) := by rw [mul_pow]; ring
        _ = (r⁻¹) ^ (d + 2) := by rw [hrr, one_pow, one_mul]
    rw [one_div_mul_eq_div, eq_div_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hsub_ne)]
    calc (r ^ d / 4) * ((((r⁻¹) ^ 2) ^ (d + 1) - 1) / ((r⁻¹) ^ 2 - 1)) * (4 * (r - r⁻¹))
        = (r ^ d * ((r⁻¹) ^ 2) ^ (d + 1) - r ^ d) * ((r - r⁻¹) / ((r⁻¹) ^ 2 - 1)) := by ring
      _ = ((r⁻¹) ^ (d + 2) - r ^ d) * ((r - r⁻¹) / ((r⁻¹) ^ 2 - 1)) := by rw [hp2]
      _ = r ^ (d + 1) - (r⁻¹) ^ (d + 1) := by
          rw [← mul_div_assoc, div_eq_iff hinv_sub2_ne]
          calc ((r⁻¹) ^ (d + 2) - r ^ d) * (r - r⁻¹)
              = (r⁻¹) ^ (d + 1) * (r * r⁻¹) - (r⁻¹) ^ (d + 3) - r ^ d * r + r ^ d * r⁻¹ := by
                rw [pow_succ (r⁻¹) (d + 1), pow_succ (r⁻¹) (d + 2)]; ring
            _ = (r⁻¹) ^ (d + 1) - (r⁻¹) ^ (d + 3) - r ^ d * r + r ^ d * (r * r⁻¹) * r⁻¹ := by
                rw [hrr]; ring
            _ = (r ^ (d + 1) - (r⁻¹) ^ (d + 1)) * ((r⁻¹) ^ 2 - 1) := by
                rw [pow_add (r⁻¹) (d + 1) 2, pow_succ r d]; ring
  rw [hgeom1, hgeom2]
  field_simp [hsub_ne]
  ring

private lemma exp_mul_incompleteGamma_nat_add_one (N : ℕ) {u z : ℂ} :
    Complex.exp (z / u) * Complex.incompleteGamma ((N : ℂ) + 1) (z / u) =
      (N.factorial : ℂ) * ∑ j ∈ Finset.range (N + 1), (z / u) ^ j / (j.factorial : ℂ) := by
  have hexp : Complex.exp (z / u) * Complex.exp (-(z / u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Complex.incompleteGamma_nat_add_one N (z / u),
    ← mul_assoc (Complex.exp (z / u)), ← mul_assoc (Complex.exp (z / u)),
    mul_comm (Complex.exp (z / u)) (N.factorial : ℂ), mul_assoc (N.factorial : ℂ),
    hexp, mul_one]

private lemma div_pow_nat_sub {N j : ℕ} (hj : j ≤ N + 1) {u z : ℂ} (hu : u ≠ 0) (hz : z ≠ 0) :
    (u / z) ^ (N + 1 - j) = (u / z) ^ (N + 1) * (z / u) ^ j := by
  have hid : N + 1 = (N + 1 - j) + j := (Nat.sub_add_cancel hj).symm
  have hinv : (u / z) ^ j * (z / u) ^ j = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hz, div_self hu, one_pow]
  calc (u / z) ^ (N + 1 - j) = (u / z) ^ (N + 1 - j) * ((u / z) ^ j * (z / u) ^ j) := by
        rw [hinv, mul_one]
    _ = (u / z) ^ (N + 1) * (z / u) ^ j := by rw [← mul_assoc, ← pow_add, ← hid]

private lemma sum_range_factorial_div_pow (N : ℕ) {u z : ℂ} (hu : u ≠ 0) (hz : z ≠ 0) :
    ∑ d ∈ Finset.range (N + 2),
        ((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * (u / z) ^ d =
      1 / ((N : ℂ) + 1) + (u / z) ^ (N + 1) *
        (Complex.exp (z / u) * Complex.incompleteGamma ((N : ℂ) + 1) (z / u)) := by
  have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hrefl : ∀ x, N + 2 - 1 - x = N + 1 - x := fun x ↦ by omega
  rw [exp_mul_incompleteGamma_nat_add_one N,
    ← Finset.sum_range_reflect, Finset.sum_range_succ]
  simp only [hrefl]
  have hzero : ((N.factorial : ℂ) / ((N + 1 - (N + 1 - (N + 1))).factorial : ℂ)) *
      (u / z) ^ (N + 1 - (N + 1)) = 1 / ((N : ℂ) + 1) := by
    have hsub0 : N + 1 - (N + 1 - (N + 1)) = N + 1 := by omega
    rw [hsub0, Nat.sub_self, pow_zero, mul_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_comm ((N : ℂ) + 1) (N.factorial : ℂ), div_mul_eq_div_div, div_self hNfac]
  rw [hzero, add_comm]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ N + 1 := by have := Finset.mem_range.mp hj; omega
  have hsub : N + 1 - (N + 1 - j) = j := by omega
  rw [hsub, div_pow_nat_sub hjle hu hz]
  ring

/-- Truncated factorial-weighted power sum with factor `d + 1` expressed via
`Complex.incompleteGamma`. -/
theorem sum_range_factorial_succ_mul_div_pow (N : ℕ) {u z : ℂ} (hu : u ≠ 0) (hz : z ≠ 0) :
    ∑ d ∈ Finset.range (N + 2),
        ((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * ((d : ℂ) + 1) * (u / z) ^ d =
      1 + 1 / ((N : ℂ) + 1) + (u / z) ^ (N + 1) * (((N : ℂ) + 2 - z / u) *
        (Complex.exp (z / u) * Complex.incompleteGamma ((N : ℂ) + 1) (z / u))) := by
  have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  set F : ℂ := Complex.exp (z / u) * Complex.incompleteGamma ((N : ℂ) + 1) (z / u)
  have hF :
      F = (N.factorial : ℂ) * ∑ j ∈ Finset.range (N + 1), (z / u) ^ j / (j.factorial : ℂ) :=
    exp_mul_incompleteGamma_nat_add_one N
  have hjsum : (N.factorial : ℂ) *
      ∑ j ∈ Finset.range (N + 1), (j : ℂ) * ((z / u) ^ j / (j.factorial : ℂ)) =
      (z / u) * F - (z / u) ^ (N + 1) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, hF,
      Finset.sum_range_succ, mul_add]
    have htail : (N.factorial : ℂ) *
        ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) * ((z / u) ^ (k + 1) / ((k + 1).factorial : ℂ)) =
        (z / u) * ((N.factorial : ℂ) *
          ∑ k ∈ Finset.range N, (z / u) ^ k / (k.factorial : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [hk1]
    rw [htail, mul_div_cancel₀ _ hNfac]
    ring
  have hrefl : ∀ x, N + 2 - 1 - x = N + 1 - x := fun x ↦ by omega
  rw [← Finset.sum_range_reflect, Finset.sum_range_succ]
  simp only [hrefl]
  have hzero : ((N.factorial : ℂ) / ((N + 1 - (N + 1 - (N + 1))).factorial : ℂ)) *
      (((N + 1 - (N + 1) : ℕ) : ℂ) + 1) * (u / z) ^ (N + 1 - (N + 1)) = 1 / ((N : ℂ) + 1) := by
    have hsub0 : N + 1 - (N + 1 - (N + 1)) = N + 1 := by omega
    rw [hsub0, Nat.sub_self, Nat.cast_zero, zero_add, mul_one, pow_zero, mul_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm ((N : ℂ) + 1) (N.factorial : ℂ), div_mul_eq_div_div, div_self hNfac]
  rw [hzero]
  have hbody : ∑ j ∈ Finset.range (N + 1),
      ((N.factorial : ℂ) / ((N + 1 - (N + 1 - j)).factorial : ℂ)) *
        (((N + 1 - j : ℕ) : ℂ) + 1) * (u / z) ^ (N + 1 - j) =
      (u / z) ^ (N + 1) * (((N : ℂ) + 2) * F -
        (N.factorial : ℂ) *
          ∑ j ∈ Finset.range (N + 1), (j : ℂ) * ((z / u) ^ j / (j.factorial : ℂ))) := by
    rw [hF, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ N + 1 := by have := Finset.mem_range.mp hj; omega
    have hsub : N + 1 - (N + 1 - j) = j := by omega
    have hcast : (((N + 1 - j : ℕ) : ℂ) + 1) = ((N : ℂ) + 2) - (j : ℂ) := by
      rw [Nat.cast_sub hjle]; push_cast; ring
    rw [hsub, hcast, div_pow_nat_sub hjle hu hz]
    ring
  rw [hbody, hjsum]
  have hcancel : (u / z) ^ (N + 1) * (z / u) ^ (N + 1) = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ hz, div_self hu, one_pow]
  calc (u / z) ^ (N + 1) * (((N : ℂ) + 2) * F - ((z / u) * F - (z / u) ^ (N + 1))) +
        1 / ((N : ℂ) + 1)
      = (u / z) ^ (N + 1) * (((N : ℂ) + 2 - z / u) * F) +
          ((u / z) ^ (N + 1) * (z / u) ^ (N + 1)) + 1 / ((N : ℂ) + 1) := by ring
    _ = 1 + 1 / ((N : ℂ) + 1) +
          (u / z) ^ (N + 1) * (((N : ℂ) + 2 - z / u) * F) := by rw [hcancel]; ring

private lemma neg_div_pow (u z : ℂ) (n : ℕ) : (-u / z) ^ n = (-1 : ℂ) ^ n * (u / z) ^ n := by
  rw [neg_div, neg_pow]

private lemma chebyDoubleSeries_neg_sub_self_nat_succ_binet (N : ℕ) {z x r : ℂ}
    (hz : z ≠ 0) (hr : r ≠ 0) (hr2 : r ^ 2 ≠ 1) (hsum : r + r⁻¹ = 2 * x) :
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd x x p.1 p.2) /
        (z ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer ((N : ℂ) + 1)
            (1 - ((p.1 + p.2 : ℕ) : ℤ))) =
      let k : ℂ := (N : ℂ) + 1
      let c : ℂ := r - r⁻¹
      let F : ℂ → ℂ := fun w ↦ Complex.exp w * Complex.incompleteGamma k w
      ((-r / z) ^ (N + 1) * ((k + 1 + z / r) / 4 + r / (2 * c)) * F (-z / r) -
        (r / z) ^ (N + 1) * ((k + 1 - z / r) / 4 + r / (2 * c)) * F (z / r)) +
      ((-r⁻¹ / z) ^ (N + 1) * ((k + 1 + z * r) / 4 - r⁻¹ / (2 * c)) * F (-z * r) -
        (r⁻¹ / z) ^ (N + 1) * ((k + 1 - z * r) / 4 - r⁻¹ / (2 * c)) * F (z * r)) := by
  let a0 : ℂ := z / (Real.pi : ℂ)
  have ha0 : a0 * (Real.pi : ℂ) = z :=
    div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have htsum : ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd x x p.1 p.2) /
        (z ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer ((N : ℂ) + 1)
            (1 - ((p.1 + p.2 : ℕ) : ℤ))) =
      chebyDoubleSeries a0 ((N : ℂ) + 1) (-x) (-x) -
        chebyDoubleSeries a0 ((N : ℂ) + 1) x x := by
    simpa only [ha0] using chebyDoubleSeries_neg_sub_self_nat_succ N a0 x x
  rw [htsum, chebyDoubleSeries_nat_succ_eq_sum, chebyDoubleSeries_nat_succ_eq_sum,
    ← Finset.sum_sub_distrib]
  simp only [ha0]
  have hterm : ∀ d ∈ Finset.range (N + 2),
      (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) / z ^ d) *
          (∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd (-x) (-x) p.1 p.2) -
        (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) / z ^ d) *
          (∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd x x p.1 p.2) =
      (1 / 4) * ((((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * ((d : ℂ) + 1) *
          ((-r) / z) ^ d) -
        (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * ((d : ℂ) + 1) * (r / z) ^ d)) +
      (1 / 4) * ((((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * ((d : ℂ) + 1) *
          ((-r⁻¹) / z) ^ d) -
        (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * ((d : ℂ) + 1) * (r⁻¹ / z) ^ d)) +
      (r / (2 * (r - r⁻¹))) * ((((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) *
          ((-r) / z) ^ d) -
        (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * (r / z) ^ d)) -
      (r⁻¹ / (2 * (r - r⁻¹))) * ((((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) *
          ((-r⁻¹) / z) ^ d) -
        (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * (r⁻¹ / z) ^ d)) := by
    intro d _
    have hanti : ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd (-x) (-x) p.1 p.2 -
        ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd x x p.1 p.2 =
        (-1 + (-1 : ℂ) ^ d) *
          ∑ p ∈ Finset.antidiagonal d, chebyshevDoubleProd x x p.1 p.2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [chebyshevDoubleProd_neg_sub_self, Finset.mem_antidiagonal.mp hp]
    rw [← mul_sub, hanti, sum_antidiagonal_chebyshevDoubleProd_diag hr hr2 hsum d]
    have hp1 : (-1 + (-1 : ℂ) ^ d) * (r ^ d / z ^ d) = (-r / z) ^ d - (r / z) ^ d := by
      rw [← div_pow, neg_div_pow]; ring
    have hp2 : (-1 + (-1 : ℂ) ^ d) * ((r⁻¹) ^ d / z ^ d) = (-r⁻¹ / z) ^ d - (r⁻¹ / z) ^ d := by
      rw [← div_pow, neg_div_pow]; ring
    rw [pow_succ r d, pow_succ (r⁻¹) d]
    linear_combination (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) *
      (((d : ℂ) + 1) / 4)) * (hp1 + hp2) +
      (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * (r / (2 * (r - r⁻¹)))) * hp1 -
      (((N.factorial : ℂ) / ((N + 1 - d).factorial : ℂ)) * (r⁻¹ / (2 * (r - r⁻¹)))) * hp2
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnr : -r ≠ 0 := neg_ne_zero.mpr hr
  have hrinv : r⁻¹ ≠ 0 := inv_ne_zero hr
  have hnrinv : -r⁻¹ ≠ 0 := neg_ne_zero.mpr hrinv
  rw [sum_range_factorial_succ_mul_div_pow N hnr hz,
    sum_range_factorial_succ_mul_div_pow N hr hz,
    sum_range_factorial_succ_mul_div_pow N hnrinv hz,
    sum_range_factorial_succ_mul_div_pow N hrinv hz,
    sum_range_factorial_div_pow N hnr hz,
    sum_range_factorial_div_pow N hr hz,
    sum_range_factorial_div_pow N hnrinv hz,
    sum_range_factorial_div_pow N hrinv hz]
  rw [show z / -r = -z / r by rw [div_neg, neg_div],
    show z / -r⁻¹ = -z * r by rw [div_neg, div_inv_eq_mul, neg_mul], div_inv_eq_mul]
  ring

/-! ### Binet Root Properties and Even/Odd Algebraic Templates -/

/-- Shared properties of the Binet root `r = m + s` when `s ≠ 0` and `s^2 = m^2 - 1`. -/
theorem binet_root_props {m s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 = m ^ 2 - 1) :
    (m + s)⁻¹ = m - s ∧ m + s ≠ 0 ∧ (m + s) ^ 2 ≠ 1 ∧ (m + s) + (m + s)⁻¹ = 2 * m := by
  have hr_inv : (m + s)⁻¹ = m - s := by
    rw [inv_eq_of_mul_eq_one_right]; linear_combination -hs2
  have hr : m + s ≠ 0 := fun h ↦ one_ne_zero <| by
    have h1 : m ^ 2 - s ^ 2 = 0 := by linear_combination (m - s) * h
    have h2 : m ^ 2 - (m ^ 2 - 1) = 0 := by rwa [hs2] at h1
    linear_combination h2
  have hr2 : (m + s) ^ 2 ≠ 1 := fun h ↦ hs <| by
    have hdiff : (m + s) - (m + s)⁻¹ = 0 := by
      have : (m + s) * ((m + s) - (m + s)⁻¹) = 0 := by
        rw [mul_sub, mul_inv_cancel₀ hr]; linear_combination h
      exact (mul_eq_zero.mp this).resolve_left hr
    have h2s : 2 * s = 0 := by
      have : (m + s) - (m + s)⁻¹ = 2 * s := by rw [hr_inv]; ring
      rwa [← this]
    exact (mul_eq_zero.mp h2s).resolve_left (by norm_num)
  exact ⟨hr_inv, hr, hr2, by rw [hr_inv]; ring⟩

private lemma binet_gamma_sign_flip {N : ℕ} (u z : ℂ) {w E1 E2 G : ℂ} (hexp : E1 * E2 =
    Complex.exp w) :
    (-u / z) ^ (N + 1) * ((-1 : ℂ) ^ (N + 1) * (E1 * E2 * G)) =
      (u / z) ^ (N + 1) * (Complex.exp w * G) := by
  have hsign2 : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
  rw [hexp, neg_div_pow]
  calc ((-1 : ℂ) ^ (N + 1) * (u / z) ^ (N + 1)) * ((-1 : ℂ) ^ (N + 1) * (Complex.exp w * G))
      = ((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1)) * ((u / z) ^ (N + 1) * (Complex.exp w * G)) := by
        ring
    _ = (u / z) ^ (N + 1) * (Complex.exp w * G) := by rw [hsign2, one_mul]

/-- Shared algebraic template for the even-parameter examples (`m = 2, 4`) at `k = N + 1` and any
nonzero `a : ℂ`. -/
theorem chebyDoubleSeries_neg_sub_self_nat_succ_even_form (N : ℕ) {a : ℂ} (ha : a ≠ 0)
    {m s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 = m ^ 2 - 1) :
    let k : ℂ := (N : ℂ) + 1
    let pi : ℂ := (Real.pi : ℂ)
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd m m p.1 p.2) /
        ((a * pi) ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer k (1 - ((p.1 + p.2 : ℕ) : ℤ))) =
      (a ^ (-k) * Complex.exp (-((m + s) * a * pi)) * ((-m + s) * pi) ^ (-k) /
          (4 * s ^ 2 * k)) *
        (2 * s ^ 2 * Complex.exp ((m + s) * a * pi) *
            ((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (2 + k) *
            ((m - s) * pi) ^ k -
          Complex.exp (2 * m * a * pi + Complex.I * k * pi) * k *
            (2 * s ^ 2 + m * s + s ^ 2 * k + s ^ 2 * (-m + s) * a * pi) *
            Complex.incompleteGamma k (-((-m + s) * a * pi)) +
          Complex.exp (2 * s * a * pi) * k *
            (2 * s ^ 2 + m * s + s ^ 2 * k - s ^ 2 * (-m + s) * a * pi) *
            Complex.incompleteGamma k ((-m + s) * a * pi) +
          ((m - s) ^ 2) ^ k * k *
            ((2 * s ^ 2 - m * s + s ^ 2 * k + s ^ 2 * (m + s) * a * pi) *
                Complex.incompleteGamma k (-((m + s) * a * pi)) +
              Complex.exp ((2 * (m + s) * a + Complex.I * k) * pi) *
                (-2 * s ^ 2 + m * s - s ^ 2 * k + s ^ 2 * (m + s) * a * pi) *
                Complex.incompleteGamma k ((m + s) * a * pi))) := by
  dsimp only
  set k : ℂ := (N : ℂ) + 1; set pi : ℂ := (Real.pi : ℂ); set z : ℂ := a * pi; set r : ℂ := m + s
  obtain ⟨hr_inv, hr, hr2, hsum⟩ := binet_root_props hs hs2
  have hpi : pi ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : z ≠ 0 := mul_ne_zero ha hpi
  have hk : k ≠ 0 := by dsimp [k]; exact_mod_cast Nat.succ_ne_zero N
  rw [chebyDoubleSeries_neg_sub_self_nat_succ_binet N hz hr hr2 hsum]; dsimp only
  rw [exp_I_nat_succ_mul_pi N]
  have hexp_t1 : Complex.exp (2 * m * a * pi + Complex.I * k * pi) =
      (-1 : ℂ) ^ (N + 1) * Complex.exp (2 * m * z) := by
    rw [show 2 * m * a * pi + Complex.I * k * pi = 2 * m * z + Complex.I * k * pi by
      dsimp [z]; ring, Complex.exp_add, exp_I_nat_succ_mul_pi N, mul_comm]
  have hexp_t4 : Complex.exp ((2 * (m + s) * a + Complex.I * k) * pi) =
      (-1 : ℂ) ^ (N + 1) * Complex.exp (2 * r * z) := by
    rw [show (2 * (m + s) * a + Complex.I * k) * pi = 2 * r * z + Complex.I * k * pi by
      dsimp [r, z]; ring, Complex.exp_add, exp_I_nat_succ_mul_pi N, mul_comm]
  rw [hexp_t1, hexp_t4]; dsimp only [k]
  rw [cpow_neg_nat_succ a N, cpow_neg_nat_succ ((-m + s) * pi) N,
    cpow_nat_succ (-a) N, cpow_nat_succ a N, cpow_nat_succ ((m - s) * pi) N,
    cpow_nat_succ ((m - s) ^ 2) N]
  have hvanish : (-a) ^ (N + 1) - a ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 0 := by rw [neg_pow]; ring
  have harg1 : -((-m + s) * a * pi) = z / r := by rw [div_eq_mul_inv, hr_inv]; dsimp [z]; ring
  have harg2 : (-m + s) * a * pi = -z / r := by rw [div_eq_mul_inv, hr_inv]; dsimp [z]; ring
  have harg3 : -((m + s) * a * pi) = -z * r := by dsimp [r, z]; ring
  have harg4 : (m + s) * a * pi = z * r := by dsimp [r, z]; ring
  rw [hvanish, harg1, harg2, harg3, harg4]
  set E0 : ℂ := Complex.exp (-((m + s) * a * pi))
  have he1 : E0 * Complex.exp (2 * m * z) = Complex.exp (z / r) := by
    dsimp [E0]; rw [← Complex.exp_add]; congr 1; rw [div_eq_mul_inv, hr_inv]; dsimp [r, z]; ring
  have he2 : E0 * Complex.exp (2 * s * a * pi) = Complex.exp (-z / r) := by
    dsimp [E0]; rw [← Complex.exp_add]; congr 1; rw [div_eq_mul_inv, hr_inv]; dsimp [r, z]; ring
  have he3 : E0 = Complex.exp (-z * r) := by dsimp [E0]; congr 1
  have he4 : E0 * Complex.exp (2 * r * z) = Complex.exp (z * r) := by
    dsimp [E0]; rw [← Complex.exp_add]; congr 1; dsimp [r, z]; ring
  set P : ℂ := (a ^ (N + 1))⁻¹ * (((-m + s) * pi) ^ (N + 1))⁻¹
  have hbase : P = (-r / z) ^ (N + 1) := by
    dsimp [P]
    rw [← inv_pow, ← inv_pow, ← mul_pow]; congr 1
    rw [← mul_inv, show a * ((-m + s) * pi) = -(z / r) by
      rw [div_eq_mul_inv, hr_inv]; dsimp [z]; ring, inv_neg, inv_div, neg_div]
  have hbase_r2 : P * ((m - s) ^ 2) ^ (N + 1) = (-r⁻¹ / z) ^ (N + 1) := by
    rw [hbase, ← hr_inv, ← mul_pow (-r / z) (r⁻¹ ^ 2) (N + 1)]; congr 1; field_simp [hr]
  have hsplit_rhs : ∀ A1 A2 A3 A4 B G1 G2 G3 G4 : ℂ,
      (P * E0 / (4 * s ^ 2 * ((N : ℂ) + 1))) *
        (2 * s ^ 2 * Complex.exp (z * r) * 0 * (2 + ((N : ℂ) + 1)) * ((m - s) * pi) ^ (N + 1) -
          (-1 : ℂ) ^ (N + 1) * Complex.exp (2 * m * z) * ((N : ℂ) + 1) * A2 * G2 +
          Complex.exp (2 * s * a * pi) * ((N : ℂ) + 1) * A1 * G1 +
          B * ((N : ℂ) + 1) *
            (A3 * G3 + (-1 : ℂ) ^ (N + 1) * Complex.exp (2 * r * z) * A4 * G4)) =
      ((P * (E0 * Complex.exp (2 * s * a * pi) * G1)) *
        (((N : ℂ) + 1) / (4 * s ^ 2 * ((N : ℂ) + 1))) * A1) -
      ((P * ((-1 : ℂ) ^ (N + 1) * (E0 * Complex.exp (2 * m * z) * G2))) *
        (((N : ℂ) + 1) / (4 * s ^ 2 * ((N : ℂ) + 1))) * A2) +
      (((P * B) * (E0 * G3)) * (((N : ℂ) + 1) / (4 * s ^ 2 * ((N : ℂ) + 1))) * A3) +
      (((P * B) * ((-1 : ℂ) ^ (N + 1) * (E0 * Complex.exp (2 * r * z) * G4))) *
        (((N : ℂ) + 1) / (4 * s ^ 2 * ((N : ℂ) + 1))) * A4) := fun _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [show (a ^ (N + 1))⁻¹ * Complex.exp (-z * r) * (((-m + s) * pi) ^ (N + 1))⁻¹ /
        (4 * s ^ 2 * ((N : ℂ) + 1)) = P * E0 / (4 * s ^ 2 * ((N : ℂ) + 1)) by
      dsimp [P]; rw [he3]; ring,
    hsplit_rhs, hbase_r2, hbase, he2,
    binet_gamma_sign_flip r z he1, binet_gamma_sign_flip r⁻¹ z he4,
    he3, show ((N : ℂ) + 1) / (4 * s ^ 2 * ((N : ℂ) + 1)) = 1 / (4 * s ^ 2) by
      have hk' : (N : ℂ) + 1 ≠ 0 := hk; field_simp [hk', hs],
    show r - r⁻¹ = 2 * s by rw [hr_inv]; dsimp [r]; ring, harg1.symm, harg4.symm, hr_inv]
  dsimp only [r]; field_simp [hs, ha]; ring

/-- Shared algebraic template for the odd-parameter examples (`m = 3, 5`) at `k = N + 1` and any
nonzero `a : ℂ`. -/
theorem chebyDoubleSeries_neg_sub_self_nat_succ_odd_form (N : ℕ) {a : ℂ} (ha : a ≠ 0)
    {m s : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 = m ^ 2 - 1) :
    let k : ℂ := (N : ℂ) + 1
    let pi : ℂ := (Real.pi : ℂ)
    ∑' p : ℕ × ℕ,
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd m m p.1 p.2) /
        ((a * pi) ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer k (1 - ((p.1 + p.2 : ℕ) : ℤ))) =
      (1 / (2 * s ^ 2 * k)) * (-m + s) ^ (-2 * k) * a ^ (-k) * ((-m + s) * a) ^ (-k) *
        Complex.exp ((-((m + s) * a) + 2 * Complex.I * k) * pi) *
        (-((m + s) * pi)) ^ (-k) *
        (s ^ 2 * (m - s) ^ (2 * k) * (-a) ^ k * Complex.exp ((m + s) * a * pi) *
            ((-a) ^ k - a ^ k * Complex.exp (Complex.I * k * pi)) * (2 + k) * pi ^ k +
          (m - s) ^ (3 * k) * (-a) ^ k * k *
            (s ^ 2 - m * s / 2 + (s ^ 2 / 2) * k + (s ^ 2 / 2) * (m + s) * a * pi) *
            Complex.incompleteGamma k (-((m + s) * a * pi)) +
          ((-m + s) * a) ^ k * k *
            (-Complex.exp (2 * m * a * pi + Complex.I * k * pi) *
                (s ^ 2 + m * s / 2 + (s ^ 2 / 2) * k + (s ^ 2 / 2) * (-m + s) * a * pi) *
                Complex.incompleteGamma k ((m - s) * a * pi) +
              Complex.exp (2 * s * a * pi) *
                ((s ^ 2 + m * s / 2 + (s ^ 2 / 2) * k + (s ^ 2 / 2) * (m - s) * a * pi) *
                    Complex.incompleteGamma k ((-m + s) * a * pi) +
                  (m - s) ^ (2 * k) * Complex.exp (2 * m * a * pi + Complex.I * k * pi) *
                    (-s ^ 2 + m * s / 2 - (s ^ 2 / 2) * k + (s ^ 2 / 2) * (m + s) * a * pi) *
                    Complex.incompleteGamma k ((m + s) * a * pi)))) := by
  dsimp only
  set k : ℂ := (N : ℂ) + 1; set pi : ℂ := (Real.pi : ℂ); set z : ℂ := a * pi; set r : ℂ := m + s
  obtain ⟨hr_inv, hr, hr2, hsum⟩ := binet_root_props hs hs2
  have hpi : pi ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : z ≠ 0 := mul_ne_zero ha hpi
  have hk : k ≠ 0 := by dsimp [k]; exact_mod_cast Nat.succ_ne_zero N
  rw [chebyDoubleSeries_neg_sub_self_nat_succ_binet N hz hr hr2 hsum]; dsimp only
  have hexp_out : Complex.exp ((-((m + s) * a) + 2 * Complex.I * k) * pi) =
      Complex.exp (-(z * r)) := by
    rw [show (-((m + s) * a) + 2 * Complex.I * k) * pi = -(z * r) + 2 * Complex.I * k * pi by
      dsimp [r, z]; ring, Complex.exp_add, exp_two_I_nat_succ_mul_pi N, mul_one]
  have hexp_t : Complex.exp (2 * m * a * pi + Complex.I * k * pi) =
      (-1 : ℂ) ^ (N + 1) * Complex.exp (2 * m * z) := by
    rw [show 2 * m * a * pi + Complex.I * k * pi = 2 * m * z + Complex.I * k * pi by
      dsimp [z]; ring, Complex.exp_add, exp_I_nat_succ_mul_pi N, mul_comm]
  rw [hexp_out, hexp_t, exp_I_nat_succ_mul_pi N]; dsimp only [k]
  rw [cpow_neg_two_mul_nat_succ (-m + s) N, cpow_neg_nat_succ a N,
    cpow_neg_nat_succ ((-m + s) * a) N, cpow_neg_nat_succ (-((m + s) * pi)) N,
    cpow_two_mul_nat_succ (m - s) N, cpow_nat_succ (-a) N, cpow_nat_succ a N,
    cpow_nat_succ pi N, cpow_three_mul_nat_succ (m - s) N, cpow_nat_succ ((-m + s) * a) N]
  have hvanish : (-a) ^ (N + 1) - a ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 0 := by rw [neg_pow]; ring
  have harg1 : (m - s) * a * pi = z / r := by rw [div_eq_mul_inv, hr_inv]; dsimp [z]; ring
  have harg2 : (-m + s) * a * pi = -z / r := by rw [div_eq_mul_inv, hr_inv]; dsimp [z]; ring
  have harg3 : -((m + s) * a * pi) = -z * r := by dsimp [r, z]; ring
  have harg4 : (m + s) * a * pi = z * r := by dsimp [r, z]; ring
  rw [hvanish, harg1, harg2, harg3, harg4]
  set E0 : ℂ := Complex.exp (-(z * r))
  have he1 : E0 * Complex.exp (2 * m * z) = Complex.exp (z / r) := by
    dsimp [E0]; rw [← Complex.exp_add]; congr 1; rw [div_eq_mul_inv, hr_inv]; dsimp [r]; ring
  have he2 : E0 * Complex.exp (2 * s * a * pi) = Complex.exp (-z / r) := by
    dsimp [E0]; rw [← Complex.exp_add]; congr 1; rw [div_eq_mul_inv, hr_inv]; dsimp [r, z]; ring
  have he3 : E0 = Complex.exp (-z * r) := by dsimp [E0]; congr 1; ring
  have he4 : E0 * (Complex.exp (2 * s * a * pi) * Complex.exp (2 * m * z)) =
      Complex.exp (z * r) := by
    dsimp [E0]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [r, z]; ring
  set Q : ℂ := (((-m + s) ^ 2) ^ (N + 1))⁻¹ * (a ^ (N + 1))⁻¹ *
    (((-m + s) * a) ^ (N + 1))⁻¹ * ((-((m + s) * pi)) ^ (N + 1))⁻¹
  have hout_base : Q = (r ^ 2 / (a * z)) ^ (N + 1) := by
    dsimp [Q]
    have hms2 : (-m + s) ^ 2 = (r⁻¹) ^ 2 := by rw [hr_inv]; ring
    have hms_a : (-m + s) * a = -(r⁻¹ * a) := by rw [hr_inv]; ring
    have hmp_pi : -((m + s) * pi) = -(r * pi) := by dsimp [r]
    rw [hms2, hms_a, hmp_pi, neg_pow (r⁻¹ * a) (N + 1), neg_pow (r * pi) (N + 1)]
    have hsign2 : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    calc (((r⁻¹) ^ 2) ^ (N + 1))⁻¹ * (a ^ (N + 1))⁻¹ *
          (((-1 : ℂ) ^ (N + 1) * (r⁻¹ * a) ^ (N + 1))⁻¹) *
          (((-1 : ℂ) ^ (N + 1) * (r * pi) ^ (N + 1))⁻¹)
        = (((-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1))⁻¹) *
            ((((r⁻¹) ^ 2) ^ (N + 1))⁻¹ * (a ^ (N + 1))⁻¹ *
              ((r⁻¹ * a) ^ (N + 1))⁻¹ * ((r * pi) ^ (N + 1))⁻¹) := by
          rw [mul_inv, mul_inv]; ring
      _ = (r ^ 2 / (a * z)) ^ (N + 1) := by
          rw [hsign2, inv_one, one_mul, ← pow_mul, ← inv_pow, ← inv_pow, ← inv_pow,
            ← inv_pow, inv_inv r, pow_mul r 2 (N + 1), ← mul_pow, ← mul_pow, ← mul_pow]
          congr 1; dsimp [z]; field_simp [hr, ha, hpi]
  have hp_r : Q * ((-m + s) * a) ^ (N + 1) = (-r / z) ^ (N + 1) := by
    rw [hout_base]; have : (-m + s) * a = -(r⁻¹ * a) := by rw [hr_inv]; ring
    rw [this, ← mul_pow]; congr 1; field_simp [hr, ha]
  have hp_rinv : Q * (((m - s) ^ 3) ^ (N + 1) * (-a) ^ (N + 1)) = (-r⁻¹ / z) ^ (N + 1) := by
    rw [← mul_assoc, hout_base, ← hr_inv, ← mul_pow, ← mul_pow]; congr 1; field_simp [hr, ha]
    dsimp [r]; field_simp [hr]
  have hp_rinv2 : Q * (((-m + s) * a) ^ (N + 1) * ((m - s) ^ 2) ^ (N + 1)) =
      (-r⁻¹ / z) ^ (N + 1) := by
    rw [← mul_assoc, hp_r, ← hr_inv,
      ← mul_pow]; congr 1; field_simp [hr]; dsimp [r]; field_simp [hr]
  have hsplit_rhs : ∀ A1 A2 A3 A4 B1 B2 B3 G1 G2 G3 G4 : ℂ,
      (1 / (2 * s ^ 2 * ((N : ℂ) + 1))) * Q * E0 *
        (s ^ 2 * B3 * (-a) ^ (N + 1) * Complex.exp (z * r) * 0 * (2 + ((N : ℂ) + 1)) *
            pi ^ (N + 1) +
          B2 * ((N : ℂ) + 1) * A3 * G3 +
          B1 * ((N : ℂ) + 1) *
            (-((-1 : ℂ) ^ (N + 1) * Complex.exp (2 * m * z)) * A2 * G2 +
              Complex.exp (2 * s * a * pi) *
                (A1 * G1 + B3 * ((-1 : ℂ) ^ (N + 1) * Complex.exp (2 * m * z)) * A4 * G4))) =
      (((Q * B1) * (E0 * Complex.exp (2 * s * a * pi) * G1)) *
        (((N : ℂ) + 1) / (2 * s ^ 2 * ((N : ℂ) + 1))) * A1) -
      (((Q * B1) * ((-1 : ℂ) ^ (N + 1) * (E0 * Complex.exp (2 * m * z) * G2))) *
        (((N : ℂ) + 1) / (2 * s ^ 2 * ((N : ℂ) + 1))) * A2) +
      (((Q * B2) * (E0 * G3)) * (((N : ℂ) + 1) / (2 * s ^ 2 * ((N : ℂ) + 1))) * A3) +
      (((Q * (B1 * B3)) * ((-1 : ℂ) ^ (N + 1) *
          (E0 * (Complex.exp (2 * s * a * pi) * Complex.exp (2 * m * z)) * G4))) *
        (((N : ℂ) + 1) / (2 * s ^ 2 * ((N : ℂ) + 1))) * A4) := fun _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [show (1 / (2 * s ^ 2 * ((N : ℂ) + 1))) * (((-m + s) ^ 2) ^ (N + 1))⁻¹ *
        (a ^ (N + 1))⁻¹ * (((-m + s) * a) ^ (N + 1))⁻¹ * E0 *
        ((-((m + s) * pi)) ^ (N + 1))⁻¹ = (1 / (2 * s ^ 2 * ((N : ℂ) + 1))) * Q * E0 by
      dsimp [Q]; ring,
    hsplit_rhs, hp_r, hp_rinv, hp_rinv2, he2,
    binet_gamma_sign_flip r z he1, binet_gamma_sign_flip r⁻¹ z he4,
    he3, show ((N : ℂ) + 1) / (2 * s ^ 2 * ((N : ℂ) + 1)) = 1 / (2 * s ^ 2) by
      have hk' : (N : ℂ) + 1 ≠ 0 := hk; field_simp [hk', hs],
    show r - r⁻¹ = 2 * s by rw [hr_inv]; dsimp [r]; ring, harg1.symm, harg4.symm, hr_inv]
  dsimp only [r]; field_simp [hs]; ring

end Papers.arxiv_2210_15485

end
