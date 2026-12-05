module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Tien Dung, "Some identities for the
   Narayana polynomial and its derivatives", arXiv:2206.08949 (v1),
   https://arxiv.org/abs/2206.08949v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_08949.SemicircularExpectation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Lassalle's Sequence and Polynomial Recurrence for Narayana Polynomials

Formalizes Lassalle's auxiliary integer sequence `A_n`, the binomial formula for Catalan numbers,
and Lassalle's recurrence for the Narayana polynomials (in polynomial, finite-sum evaluation, and
infinite-series `tsum` forms) discussed in Section 1, Remark 1.1 of Nguyen Tien Dung's preprint
(arXiv:2206.08949v1).

## Main declarations

* `Papers.arxiv_2206_08949.catalan_cast_eq_one_div_mul_choose`: field-valued formula
  `C_n = (1 / (n + 1)) * C(2n, n)` for Catalan numbers.
* `Papers.arxiv_2206_08949.lassalleSeq`, `Papers.arxiv_2206_08949.lassalleSeq_zero`,
  `Papers.arxiv_2206_08949.lassalleSeq_succ`, `Papers.arxiv_2206_08949.lassalleSeq_one`,
  `Papers.arxiv_2206_08949.lassalleSeq_two`, `Papers.arxiv_2206_08949.lassalleSeq_three`,
  `Papers.arxiv_2206_08949.lassalleSeq_recurrence`: Lassalle's integer sequence `A_n` and its
  defining Catalan recurrence.
* `Papers.arxiv_2206_08949.lassalle_recurrence`,
  `Papers.arxiv_2206_08949.lassalle_recurrence_of_le`,
  `Papers.arxiv_2206_08949.eval_lassalle_recurrence`,
  `Papers.arxiv_2206_08949.aeval_complex_lassalle_recurrence`,
  `Papers.arxiv_2206_08949.summable_lassalle_recurrence_term`,
  `Papers.arxiv_2206_08949.tsum_eval_lassalle_recurrence`: Lassalle's recurrence for Narayana
  polynomials in `Polynomial ℝ`, over `ℝ` and `ℂ`, and as a convergent series over `n ≥ 1`.

## Source correspondence

* `main.tex` (`arXiv:2206.08949v1`, Section 1):
  - Remark 1.1 & Eq. (1.6): `catalan_cast_eq_one_div_mul_choose`,
    `lassalleSeq`, `lassalleSeq_one`, `lassalleSeq_recurrence`, `lassalle_recurrence`,
    `lassalle_recurrence_of_le`, `eval_lassalle_recurrence`, `aeval_complex_lassalle_recurrence`,
    `summable_lassalle_recurrence_term`, `tsum_eval_lassalle_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08949

open MeasureTheory ProbabilityTheory Real

section LassalleSequence

/-- Explicit formula `C_n = (1 / (n + 1)) * C(2n, n)` for the Catalan numbers in any
characteristic-zero field `K`. -/
theorem catalan_cast_eq_one_div_mul_choose (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (catalan n : K) = (1 / ((n : K) + 1)) * ((2 * n).choose n : K) := by
  have hn : (n : K) + 1 ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hmul : ((n : K) + 1) * (catalan n : K) = ((2 * n).choose n : K) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [one_div, inv_mul_eq_div, eq_div_iff hn]
  linear_combination hmul

/-- Lassalle's integer sequence `A_n` (`lassalleSeq 0 = 0`, `lassalleSeq 1 = 1`,
`lassalleSeq 2 = 1`, `lassalleSeq 3 = 5`, ...), defined recursively in terms of Catalan
numbers and odd-indexed binomial coefficients. -/
def lassalleSeq : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    (-1 : ℤ) ^ n * (catalan (n + 1) : ℤ) +
      ∑ j ∈ (Finset.Icc 1 n).attach,
        (-1 : ℤ) ^ (n + j.1) * (((2 * (n + 1) - 1).choose (2 * j.1 - 1)) : ℤ) *
          lassalleSeq j.1 * (catalan (n + 1 - j.1) : ℤ)
termination_by n => n
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).2
  omega

@[simp]
theorem lassalleSeq_zero : lassalleSeq 0 = 0 := by
  rw [lassalleSeq]

/-- Recursive step for Lassalle's integer sequence `lassalleSeq (n + 1)`. -/
theorem lassalleSeq_succ (n : ℕ) :
    lassalleSeq (n + 1) =
      (-1 : ℤ) ^ n * (catalan (n + 1) : ℤ) +
        ∑ j ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ (n + j) * (((2 * (n + 1) - 1).choose (2 * j - 1)) : ℤ) *
            lassalleSeq j * (catalan (n + 1 - j) : ℤ) := by
  conv_lhs => rw [lassalleSeq]
  rw [Finset.sum_attach (Finset.Icc 1 n) fun j ↦
    (-1 : ℤ) ^ (n + j) * (((2 * (n + 1) - 1).choose (2 * j - 1)) : ℤ) *
      lassalleSeq j * (catalan (n + 1 - j) : ℤ)]

@[simp]
theorem lassalleSeq_one : lassalleSeq 1 = 1 := by
  rw [lassalleSeq_succ 0]
  simp

/-- Second value of Lassalle's integer sequence: `lassalleSeq 2 = 1`. -/
theorem lassalleSeq_two : lassalleSeq 2 = 1 := by
  rw [lassalleSeq_succ 1]
  simp [catalan_two]

/-- Third value of Lassalle's integer sequence: `lassalleSeq 3 = 5`. -/
theorem lassalleSeq_three : lassalleSeq 3 = 5 := by
  rw [lassalleSeq_succ 2]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hc1 : Nat.choose 5 1 = 5 := by decide
  have hc3 : Nat.choose 5 3 = 10 := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [lassalleSeq_two, catalan_two, catalan_three, hc1, hc3]

/-- Defining recurrence for Lassalle's sequence `A_n` for `1 ≤ n`:
`(-1)^(n - 1) A_n = C_n + \sum_{j=1}^{n-1} (-1)^j \binom{2n-1}{2j-1} A_j C_{n-j}`. -/
theorem lassalleSeq_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℤ) ^ (n - 1) * lassalleSeq n =
      (catalan n : ℤ) +
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (-1 : ℤ) ^ j * (((2 * n - 1).choose (2 * j - 1)) : ℤ) *
            lassalleSeq j * (catalan (n - j) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, lassalleSeq_succ m, mul_add, Finset.mul_sum]
  have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [← mul_assoc, hsq, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m + j) = (-1 : ℤ) ^ j := by
    rw [← pow_add, show m + (m + j) = 2 * m + j by omega, pow_add, pow_mul]
    norm_num
  calc
    (-1 : ℤ) ^ m *
        ((-1 : ℤ) ^ (m + j) * (((2 * (m + 1) - 1).choose (2 * j - 1)) : ℤ) *
          lassalleSeq j * (catalan (m + 1 - j) : ℤ))
      = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ (m + j)) *
          (((2 * (m + 1) - 1).choose (2 * j - 1)) : ℤ) *
          lassalleSeq j * (catalan (m + 1 - j) : ℤ) := by ring
    _ = _ := by rw [hpow]

private lemma powerSeries_derivative_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + PowerSeries.derivative f * g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [map_add, PowerSeries.coeff_derivative]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b g), Finset.sum_mul]
  have hsplit : (∑ k ∈ Finset.range (n + 1).succ,
      PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g * ((n : R) + 1)) =
      (∑ k ∈ Finset.range (n + 1).succ,
        PowerSeries.coeff k f *
          (PowerSeries.coeff (n + 1 - k) g * (((n + 1 - k : ℕ) : R)))) +
      (∑ k ∈ Finset.range (n + 1).succ,
        (PowerSeries.coeff k f * ((k : ℕ) : R)) * PowerSeries.coeff (n + 1 - k) g) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((n : R) + 1) = ((k : ℕ) : R) + ((n + 1 - k : ℕ) : R) := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' hk']
    rw [hcast]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ _ (n + 1), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b (PowerSeries.derivative g))]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, PowerSeries.coeff_derivative]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
  · rw [Finset.sum_range_succ' _ (n + 1), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (PowerSeries.derivative f) * PowerSeries.coeff b g)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, PowerSeries.coeff_derivative]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - (k + 1) = n - k by omega, Nat.cast_add, Nat.cast_one]

private noncomputable def lassalleF : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun k ↦
    if Even k then
      Polynomial.C ((catalan (k / 2) : ℝ) / ((Nat.factorial k : ℕ) : ℝ)) *
        Polynomial.X ^ (k / 2)
    else 0

private noncomputable def lassalleG : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun k ↦
    if Odd k then
      Polynomial.C
        (((((-1 : ℤ) ^ ((k - 1) / 2) * lassalleSeq ((k + 1) / 2)) : ℤ) : ℝ) /
          ((Nat.factorial k : ℕ) : ℝ)) *
        Polynomial.X ^ ((k - 1) / 2)
    else 0

private noncomputable def lassalleE : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun k ↦
    Polynomial.C (1 / ((Nat.factorial k : ℕ) : ℝ)) * (1 + Polynomial.X) ^ k

private lemma coeff_lassalleF (k : ℕ) :
    PowerSeries.coeff k lassalleF =
      if Even k then
        Polynomial.C ((catalan (k / 2) : ℝ) / ((Nat.factorial k : ℕ) : ℝ)) *
          Polynomial.X ^ (k / 2)
      else 0 :=
  PowerSeries.coeff_mk k _

private lemma coeff_lassalleG (k : ℕ) :
    PowerSeries.coeff k lassalleG =
      if Odd k then
        Polynomial.C
          (((((-1 : ℤ) ^ ((k - 1) / 2) * lassalleSeq ((k + 1) / 2)) : ℤ) : ℝ) /
            ((Nat.factorial k : ℕ) : ℝ)) *
          Polynomial.X ^ ((k - 1) / 2)
      else 0 :=
  PowerSeries.coeff_mk k _

private lemma coeff_lassalleE (k : ℕ) :
    PowerSeries.coeff k lassalleE =
      Polynomial.C (1 / ((Nat.factorial k : ℕ) : ℝ)) * (1 + Polynomial.X) ^ k :=
  PowerSeries.coeff_mk k _

private lemma derivative_lassalleE :
    PowerSeries.derivative lassalleE = PowerSeries.C (1 + Polynomial.X) * lassalleE := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_lassalleE, coeff_lassalleE]
  have hfac : ((Nat.factorial (n + 1) : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * ((Nat.factorial n : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnat : ((n : Polynomial ℝ) + 1) = Polynomial.C ((n + 1 : ℕ) : ℝ) := by simp
  rw [hnat, mul_right_comm, ← Polynomial.C_mul]
  have hsc : (1 / ((Nat.factorial (n + 1) : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) =
      1 / ((Nat.factorial n : ℕ) : ℝ) := by
    rw [hfac]
    field_simp
  rw [hsc, pow_succ']
  ring

private lemma C_X_mul_lassalleG_mul_lassalleF :
    PowerSeries.C Polynomial.X * (lassalleG * lassalleF) = PowerSeries.derivative lassalleF := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a lassalleG * PowerSeries.coeff b lassalleF),
    PowerSeries.coeff_derivative, coeff_lassalleF]
  rcases Nat.even_or_odd n with hn | hn
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn.add_one), zero_mul]
    have hzero : (∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i lassalleG * PowerSeries.coeff (n - i) lassalleF) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases Nat.even_or_odd i with hi_even | hi_odd
      · rw [coeff_lassalleG, ite_eq_right (Nat.not_odd_iff_even.mpr hi_even), zero_mul]
      · have hni_odd : Odd (n - i) := by
          rcases hn with ⟨k, rfl⟩
          rcases hi_odd with ⟨j, rfl⟩
          exact ⟨k - j - 1, by have := hin; omega⟩
        rw [coeff_lassalleF, ite_eq_right (Nat.not_even_iff_odd.mpr hni_odd), mul_zero]
    rw [hzero, mul_zero]
  · rcases hn with ⟨m, rfl⟩
    rw [ite_eq_left ⟨m + 1, by omega⟩]
    have hbij : (∑ i ∈ Finset.range (2 * m + 1 + 1),
        PowerSeries.coeff i lassalleG * PowerSeries.coeff (2 * m + 1 - i) lassalleF) =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          PowerSeries.coeff (2 * j - 1) lassalleG *
            PowerSeries.coeff (2 * (m + 1 - j)) lassalleF := by
      have hfilter : (∑ i ∈ Finset.range (2 * m + 1 + 1),
          PowerSeries.coeff i lassalleG * PowerSeries.coeff (2 * m + 1 - i) lassalleF) =
          ∑ i ∈ (Finset.range (2 * m + 1 + 1)).filter Odd,
            PowerSeries.coeff i lassalleG * PowerSeries.coeff (2 * m + 1 - i) lassalleF := by
        refine (Finset.sum_filter_of_ne fun i _ hi ↦ ?_).symm
        by_contra hodd
        rw [coeff_lassalleG, ite_eq_right hodd, zero_mul] at hi
        exact hi rfl
      rw [hfilter]
      refine (Finset.sum_bij (fun j _ ↦ 2 * j - 1) ?_ ?_ ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j - 1, by omega⟩⟩
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi.2 with ⟨k, rfl⟩
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [show 2 * m + 1 - (2 * j - 1) = 2 * (m + 1 - j) by omega]
    rw [hbij, Finset.mul_sum]
    have hterm : (∑ j ∈ Finset.Icc 1 (m + 1),
        Polynomial.X *
          (PowerSeries.coeff (2 * j - 1) lassalleG *
            PowerSeries.coeff (2 * (m + 1 - j)) lassalleF)) =
        Polynomial.C (1 / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) * Polynomial.X ^ (m + 1) *
          ∑ j ∈ Finset.Icc 1 (m + 1),
            Polynomial.C
              ((((-1 : ℤ) ^ (j - 1) * (((2 * m + 1).choose (2 * j - 1) : ℕ) : ℤ) *
                lassalleSeq j * (catalan (m + 1 - j) : ℤ)) : ℤ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj1 : 1 ≤ j := hj.1
      have hjm : j ≤ m + 1 := hj.2
      have hodd : Odd (2 * j - 1) := ⟨j - 1, by omega⟩
      rw [coeff_lassalleG]
      simp only [hodd, ↓reduceIte]
      rw [coeff_lassalleF, ite_eq_left (even_two_mul _),
        show (2 * j - 1 - 1) / 2 = j - 1 by omega, show (2 * j - 1 + 1) / 2 = j by omega,
        Nat.mul_div_right _ zero_lt_two]
      have hX : (Polynomial.X : Polynomial ℝ) *
          (Polynomial.X ^ (j - 1) * Polynomial.X ^ (m + 1 - j)) =
          Polynomial.X ^ (m + 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      have hchoose : (((2 * m + 1).choose (2 * j - 1) : ℕ) : ℝ) *
          ((Nat.factorial (2 * j - 1) : ℕ) : ℝ) *
          ((Nat.factorial (2 * (m + 1 - j)) : ℕ) : ℝ) =
          ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j - 1 ≤ 2 * m + 1)
        rw [show (2 * m + 1) - (2 * j - 1) = 2 * (m + 1 - j) by omega] at hnat
        exact_mod_cast hnat
      have hf1 : ((Nat.factorial (2 * j - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hf2 : ((Nat.factorial (2 * (m + 1 - j)) : ℕ) : ℝ) ≠ 0 := by positivity
      have hfm : ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      have hC1 : Polynomial.C
            (((-1 : ℝ) ^ (j - 1) * (lassalleSeq j : ℝ)) /
              ((Nat.factorial (2 * j - 1) : ℕ) : ℝ)) *
          Polynomial.C
            ((catalan (m + 1 - j) : ℝ) / ((Nat.factorial (2 * (m + 1 - j)) : ℕ) : ℝ)) =
          Polynomial.C (1 / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) *
            Polynomial.C
              ((-1 : ℝ) ^ (j - 1) * (((2 * m + 1).choose (2 * j - 1) : ℕ) : ℝ) *
                (lassalleSeq j : ℝ) * (catalan (m + 1 - j) : ℝ)) := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul]
        congr 1
        field_simp
        rw [← hchoose]
        ring
      calc
        Polynomial.X *
            (Polynomial.C
                (((-1 : ℝ) ^ (j - 1) * (lassalleSeq j : ℝ)) /
                  ((Nat.factorial (2 * j - 1) : ℕ) : ℝ)) *
              Polynomial.X ^ (j - 1) *
              (Polynomial.C
                  ((catalan (m + 1 - j) : ℝ) /
                    ((Nat.factorial (2 * (m + 1 - j)) : ℕ) : ℝ)) *
                Polynomial.X ^ (m + 1 - j)))
          = (Polynomial.C
                (((-1 : ℝ) ^ (j - 1) * (lassalleSeq j : ℝ)) /
                  ((Nat.factorial (2 * j - 1) : ℕ) : ℝ)) *
              Polynomial.C
                ((catalan (m + 1 - j) : ℝ) /
                  ((Nat.factorial (2 * (m + 1 - j)) : ℕ) : ℝ))) *
              (Polynomial.X * (Polynomial.X ^ (j - 1) * Polynomial.X ^ (m + 1 - j))) := by ring
        _ = _ := by rw [hC1, hX]; ring
    rw [hterm, ← map_sum, ← Int.cast_sum]
    have hsum_int : (∑ j ∈ Finset.Icc 1 (m + 1),
        (-1 : ℤ) ^ (j - 1) * (((2 * m + 1).choose (2 * j - 1) : ℕ) : ℤ) *
          lassalleSeq j * (catalan (m + 1 - j) : ℤ)) =
        (catalan (m + 1) : ℤ) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hrec := lassalleSeq_recurrence (n := m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hrec
      have htop : (-1 : ℤ) ^ (m + 1 - 1) *
          (((2 * m + 1).choose (2 * (m + 1) - 1) : ℕ) : ℤ) *
          lassalleSeq (m + 1) * (catalan (m + 1 - (m + 1)) : ℤ) =
          (-1 : ℤ) ^ m * lassalleSeq (m + 1) := by
        rw [Nat.add_sub_cancel, Nat.sub_self, catalan_zero,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.choose_self]
        simp
      have hrest : (∑ j ∈ Finset.Icc 1 m,
          (-1 : ℤ) ^ (j - 1) * (((2 * m + 1).choose (2 * j - 1) : ℕ) : ℤ) *
            lassalleSeq j * (catalan (m + 1 - j) : ℤ)) =
          - ∑ j ∈ Finset.Icc 1 m,
            (-1 : ℤ) ^ j * (((2 * (m + 1) - 1).choose (2 * j - 1)) : ℤ) *
              lassalleSeq j * (catalan (m + 1 - j) : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hsign : (-1 : ℤ) ^ (j - 1) = - (-1 : ℤ) ^ j := by
          conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          ring
        rw [hsign, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        ring
      rw [htop, hrest]
      linarith
    have hnat : ((2 * m + 1 : ℕ) : Polynomial ℝ) + 1 =
        Polynomial.C ((2 * m + 1 + 1 : ℕ) : ℝ) := by
      rw [map_natCast Polynomial.C (2 * m + 1 + 1)]
      conv_rhs => rw [Nat.cast_add, Nat.cast_one]
    rw [hsum_int, Int.cast_natCast, show (2 * m + 1 + 1) / 2 = m + 1 by omega, hnat]
    have hfac : ((Nat.factorial (2 * m + 1 + 1) : ℕ) : ℝ) =
        ((2 * m + 1 + 1 : ℕ) : ℝ) * ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((2 * m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_right_comm, ← Polynomial.C_mul]
    have hsc : (1 / ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) * (catalan (m + 1) : ℝ) =
        ((catalan (m + 1) : ℝ) / ((Nat.factorial (2 * m + 1 + 1) : ℕ) : ℝ)) *
          ((2 * m + 1 + 1 : ℕ) : ℝ) := by
      rw [hfac]
      field_simp
    rw [hsc, Polynomial.C_mul]
    ring

private lemma sum_choose_mul_catalan_poly_eq (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose (2 * m) : ℝ) * (catalan m : ℝ)) *
          Polynomial.X ^ m * (1 + Polynomial.X) ^ (n - 2 * m)) =
      narayanaPoly (n + 1) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono fun z hz ↦ ?_)
  rw [Set.mem_Ioi] at hz
  rw [Set.mem_ofPred_eq, narayanaPoly_eval_eq_integral_semicircleMeasure (Nat.succ_pos n) hz.le,
    show n + 1 - 1 = n by omega]
  have hexp : (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ n) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (2 * √z) ^ j * (1 + z) ^ (n - j)) * x ^ j := by
    ext x
    rw [add_comm (1 + z) (2 * √z * x), add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, MeasureTheory.integral_finsetSum _ (fun j _ ↦
    (TauCeti.Probability.integrable_pow_semicircleMeasure j).const_mul _)]
  have hterm : (∑ j ∈ Finset.range (n + 1),
      ∫ x, ((n.choose j : ℝ) * (2 * √z) ^ j * (1 + z) ^ (n - j)) * x ^ j
        ∂TauCeti.Probability.semicircleMeasure) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (2 * √z) ^ j * (1 + z) ^ (n - j) *
          (if Even j then (catalan (j / 2) : ℝ) / 4 ^ (j / 2) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right m zero_lt_two,
        TauCeti.Probability.integral_pow_two_mul_semicircleMeasure]
    · have hnot : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)
      simp [hnot, TauCeti.Probability.integral_pow_two_mul_add_one_semicircleMeasure]
  rw [hterm]
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) Even]
  have hodd : (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ Even j),
      (n.choose j : ℝ) * (2 * √z) ^ j * (1 + z) ^ (n - j) *
        (if Even j then (catalan (j / 2) : ℝ) / 4 ^ (j / 2) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [(Finset.mem_filter.mp hj).2]
  rw [hodd, add_zero]
  have heven : (∑ j ∈ (Finset.range (n + 1)).filter Even,
      (n.choose j : ℝ) * (2 * √z) ^ j * (1 + z) ^ (n - j) *
        (if Even j then (catalan (j / 2) : ℝ) / 4 ^ (j / 2) else 0)) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose (2 * m) : ℝ) * (catalan m : ℝ) * z ^ m * (1 + z) ^ (n - 2 * m) := by
    have hsub : (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 * m ≤ n),
        (n.choose (2 * m) : ℝ) * (catalan m : ℝ) * z ^ m * (1 + z) ^ (n - 2 * m)) =
        ∑ m ∈ Finset.range (n + 1),
          (n.choose (2 * m) : ℝ) * (catalan m : ℝ) * z ^ m * (1 + z) ^ (n - 2 * m) := by
      refine Finset.sum_filter_of_ne fun m _ hm ↦ ?_
      by_contra hle
      push Not at hle
      rw [Nat.choose_eq_zero_of_lt hle] at hm
      simp at hm
    rw [← hsub]
    refine (Finset.sum_bij (fun m _ ↦ 2 * m) ?_ ?_ ?_ ?_).symm
    · intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_range.mpr (by omega), even_two_mul m⟩
    · intro m₁ _ m₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      rcases hj.2 with ⟨m, rfl⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, two_mul m⟩
    · intro m _
      simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right m zero_lt_two]
      have h4 : (2 * √z) ^ (2 * m) / (4 : ℝ) ^ m = z ^ m := by
        rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt hz.le]
        have h24 : (2 : ℝ) ^ 2 = 4 := by norm_num
        rw [h24, mul_div_cancel_left₀ _ (pow_ne_zero m (by norm_num))]
      calc
        (n.choose (2 * m) : ℝ) * (catalan m : ℝ) * z ^ m * (1 + z) ^ (n - 2 * m)
          = (n.choose (2 * m) : ℝ) * (catalan m : ℝ) *
              ((2 * √z) ^ (2 * m) / (4 : ℝ) ^ m) * (1 + z) ^ (n - 2 * m) := by rw [h4]
        _ = _ := by ring
  rw [heven, ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_one]

private lemma coeff_lassalleE_mul_lassalleF (n : ℕ) :
    PowerSeries.coeff n (lassalleE * lassalleF) =
      Polynomial.C (1 / ((Nat.factorial n : ℕ) : ℝ)) * narayanaPoly (n + 1) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a lassalleE * PowerSeries.coeff b lassalleF)]
  have hfilter : (∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i lassalleE * PowerSeries.coeff (n - i) lassalleF) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ Even (n - i)),
        PowerSeries.coeff i lassalleE * PowerSeries.coeff (n - i) lassalleF := by
    refine (Finset.sum_filter_of_ne fun i _ hi ↦ ?_).symm
    by_contra hev
    rw [coeff_lassalleF, ite_eq_right hev, mul_zero] at hi
    exact hi rfl
  rw [hfilter]
  have hbij : (∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ Even (n - i)),
      PowerSeries.coeff i lassalleE * PowerSeries.coeff (n - i) lassalleF) =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 * m ≤ n),
        PowerSeries.coeff (n - 2 * m) lassalleE * PowerSeries.coeff (2 * m) lassalleF := by
    refine (Finset.sum_bij (fun m _ ↦ n - 2 * m) ?_ ?_ ?_ ?_).symm
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨by omega, ⟨m, by omega⟩⟩
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_filter] at hm₁ hm₂
      omega
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rcases hi.2 with ⟨m, hm⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
      omega
    · intro m hm
      have hm2 : 2 * m ≤ n := (Finset.mem_filter.mp hm).2
      rw [Nat.sub_sub_self hm2]
  rw [hbij]
  have hterm : (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 * m ≤ n),
      PowerSeries.coeff (n - 2 * m) lassalleE * PowerSeries.coeff (2 * m) lassalleF) =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 * m ≤ n),
        Polynomial.C (1 / ((Nat.factorial n : ℕ) : ℝ)) *
          (Polynomial.C ((n.choose (2 * m) : ℝ) * (catalan m : ℝ)) *
            Polynomial.X ^ m * (1 + Polynomial.X) ^ (n - 2 * m)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm2 : 2 * m ≤ n := (Finset.mem_filter.mp hm).2
    rw [coeff_lassalleE, coeff_lassalleF, ite_eq_left (even_two_mul m),
      Nat.mul_div_right m zero_lt_two]
    have hchoose : ((n.choose (2 * m) : ℕ) : ℝ) * ((Nat.factorial (2 * m) : ℕ) : ℝ) *
        ((Nat.factorial (n - 2 * m) : ℕ) : ℝ) = ((Nat.factorial n : ℕ) : ℝ) :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm2
    have hf1 : ((Nat.factorial (2 * m) : ℕ) : ℝ) ≠ 0 := by positivity
    have hf2 : ((Nat.factorial (n - 2 * m) : ℕ) : ℝ) ≠ 0 := by positivity
    have hfn : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := by positivity
    have hC : Polynomial.C (1 / ((Nat.factorial (n - 2 * m) : ℕ) : ℝ)) *
        Polynomial.C ((catalan m : ℝ) / ((Nat.factorial (2 * m) : ℕ) : ℝ)) =
        Polynomial.C (1 / ((Nat.factorial n : ℕ) : ℝ)) *
          Polynomial.C ((n.choose (2 * m) : ℝ) * (catalan m : ℝ)) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 1
      field_simp
      linear_combination -(catalan m : ℝ) * hchoose
    calc
      Polynomial.C (1 / ((Nat.factorial (n - 2 * m) : ℕ) : ℝ)) *
          (1 + Polynomial.X) ^ (n - 2 * m) *
          (Polynomial.C ((catalan m : ℝ) / ((Nat.factorial (2 * m) : ℕ) : ℝ)) *
            Polynomial.X ^ m)
        = (Polynomial.C (1 / ((Nat.factorial (n - 2 * m) : ℕ) : ℝ)) *
            Polynomial.C ((catalan m : ℝ) / ((Nat.factorial (2 * m) : ℕ) : ℝ))) *
            (Polynomial.X ^ m * (1 + Polynomial.X) ^ (n - 2 * m)) := by ring
      _ = _ := by rw [hC]; ring
  rw [hterm, ← Finset.mul_sum]
  have hext : (∑ m ∈ (Finset.range (n + 1)).filter (fun m ↦ 2 * m ≤ n),
      Polynomial.C ((n.choose (2 * m) : ℝ) * (catalan m : ℝ)) *
        Polynomial.X ^ m * (1 + Polynomial.X) ^ (n - 2 * m)) =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose (2 * m) : ℝ) * (catalan m : ℝ)) *
          Polynomial.X ^ m * (1 + Polynomial.X) ^ (n - 2 * m) := by
    refine Finset.sum_filter_of_ne fun m _ hm ↦ ?_
    by_contra hle
    push Not at hle
    rw [Nat.choose_eq_zero_of_lt hle] at hm
    simp at hm
  rw [hext, sum_choose_mul_catalan_poly_eq n]

/-- Lassalle's polynomial recurrence for Narayana polynomials (`1 ≤ r`):
`(X + 1) \mathcal{N}_r(X) - \mathcal{N}_{r+1}(X) =
\sum_{n=1}^{\lfloor r/2 \rfloor} (-X)^n \binom{r-1}{2n-1} A_n \mathcal{N}_{r-2n+1}(X)`. -/
theorem lassalle_recurrence {r : ℕ} (hr : 1 ≤ r) :
    (Polynomial.X + 1) * narayanaPoly r - narayanaPoly (r + 1) =
      ∑ n ∈ Finset.Icc 1 (r / 2),
        (-Polynomial.X) ^ n *
          Polynomial.C (((((r - 1).choose (2 * n - 1) : ℤ) * lassalleSeq n) : ℤ) : ℝ) *
          narayanaPoly (r - 2 * n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  have hps : PowerSeries.derivative (lassalleE * lassalleF) =
      PowerSeries.C (1 + Polynomial.X) * (lassalleE * lassalleF) +
        (PowerSeries.C Polynomial.X * lassalleG) * (lassalleE * lassalleF) := by
    rw [powerSeries_derivative_mul, derivative_lassalleE, ← C_X_mul_lassalleG_mul_lassalleF]
    ring
  have hcoeff := congrArg (PowerSeries.coeff m) hps
  rw [map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    coeff_lassalleE_mul_lassalleF (m + 1), coeff_lassalleE_mul_lassalleF m] at hcoeff
  have hfac_m1 : ((Nat.factorial (m + 1) : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hlhs : Polynomial.C (1 / ((Nat.factorial (m + 1) : ℕ) : ℝ)) *
      narayanaPoly (m + 1 + 1) * ((m : Polynomial ℝ) + 1) =
      Polynomial.C (1 / ((Nat.factorial m : ℕ) : ℝ)) * narayanaPoly (m + 1 + 1) := by
    have hnat : ((m : Polynomial ℝ) + 1) = Polynomial.C ((m + 1 : ℕ) : ℝ) := by
      rw [map_natCast Polynomial.C (m + 1), Nat.cast_add, Nat.cast_one]
    rw [hnat, mul_right_comm, ← Polynomial.C_mul]
    congr 1
    rw [hfac_m1]
    field_simp
  have hterm_sum : PowerSeries.coeff m
      ((PowerSeries.C Polynomial.X * lassalleG) * (lassalleE * lassalleF)) =
      - (Polynomial.C (1 / ((Nat.factorial m : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Icc 1 ((m + 1) / 2),
            (-Polynomial.X) ^ n *
              Polynomial.C ((((m.choose (2 * n - 1) : ℤ) * lassalleSeq n : ℤ) : ℝ)) *
              narayanaPoly (m + 1 - 2 * n + 1)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (PowerSeries.C Polynomial.X * lassalleG) *
        PowerSeries.coeff b (lassalleE * lassalleF))]
    have hfilter : (∑ i ∈ Finset.range (m + 1),
        PowerSeries.coeff i (PowerSeries.C Polynomial.X * lassalleG) *
          PowerSeries.coeff (m - i) (lassalleE * lassalleF)) =
        ∑ i ∈ (Finset.range (m + 1)).filter Odd,
          PowerSeries.coeff i (PowerSeries.C Polynomial.X * lassalleG) *
            PowerSeries.coeff (m - i) (lassalleE * lassalleF) := by
      refine (Finset.sum_filter_of_ne fun i _ hi ↦ ?_).symm
      by_contra hodd
      rw [PowerSeries.coeff_C_mul, coeff_lassalleG, ite_eq_right hodd, mul_zero, zero_mul] at hi
      exact hi rfl
    rw [hfilter]
    have hbij : (∑ i ∈ (Finset.range (m + 1)).filter Odd,
        PowerSeries.coeff i (PowerSeries.C Polynomial.X * lassalleG) *
          PowerSeries.coeff (m - i) (lassalleE * lassalleF)) =
        ∑ n ∈ Finset.Icc 1 ((m + 1) / 2),
          PowerSeries.coeff (2 * n - 1) (PowerSeries.C Polynomial.X * lassalleG) *
            PowerSeries.coeff (m - (2 * n - 1)) (lassalleE * lassalleF) := by
      refine (Finset.sum_bij (fun n _ ↦ 2 * n - 1) ?_ ?_ ?_ ?_).symm
      · intro n hn
        rw [Finset.mem_Icc] at hn
        have h2n : 2 * n ≤ m + 1 := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨n - 1, by omega⟩⟩
      · intro n₁ hn₁ n₂ hn₂ h
        rw [Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi.2 with ⟨k, rfl⟩
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _
        rfl
    rw [hbij, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have h2n : 2 * n ≤ m + 1 := by omega
    have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
    rw [PowerSeries.coeff_C_mul, coeff_lassalleG]
    simp only [hodd, ↓reduceIte]
    rw [coeff_lassalleE_mul_lassalleF (m - (2 * n - 1)),
      show (2 * n - 1 - 1) / 2 = n - 1 by omega, show (2 * n - 1 + 1) / 2 = n by omega,
      show m - (2 * n - 1) + 1 = m + 1 - 2 * n + 1 by omega]
    have hchoose : ((m.choose (2 * n - 1) : ℕ) : ℝ) *
        ((Nat.factorial (2 * n - 1) : ℕ) : ℝ) *
        ((Nat.factorial (m - (2 * n - 1)) : ℕ) : ℝ) = ((Nat.factorial m : ℕ) : ℝ) :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : 2 * n - 1 ≤ m)
    have hf1 : ((Nat.factorial (2 * n - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hf2 : ((Nat.factorial (m - (2 * n - 1)) : ℕ) : ℝ) ≠ 0 := by positivity
    have hfm : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := by positivity
    have hX : (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ (n - 1) = Polynomial.X ^ n := by
      rw [← pow_succ']
      congr 1
      omega
    have hnegX : (-Polynomial.X : Polynomial ℝ) ^ n =
        Polynomial.C ((-1 : ℝ) ^ n) * Polynomial.X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp
    have hsign : (-1 : ℝ) ^ (n - 1) = - (-1 : ℝ) ^ n := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      ring
    push_cast
    rw [hnegX]
    have hC : Polynomial.C
          (((-1 : ℝ) ^ (n - 1) * (lassalleSeq n : ℝ)) /
            ((Nat.factorial (2 * n - 1) : ℕ) : ℝ)) *
        Polynomial.C (1 / ((Nat.factorial (m - (2 * n - 1)) : ℕ) : ℝ)) =
        - (Polynomial.C (1 / ((Nat.factorial m : ℕ) : ℝ)) *
          Polynomial.C ((-1 : ℝ) ^ n) *
          Polynomial.C (((m.choose (2 * n - 1) : ℕ) : ℝ) * (lassalleSeq n : ℝ))) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_neg]
      congr 1
      rw [hsign]
      field_simp
      rw [← hchoose]
      ring
    calc
      Polynomial.X *
          (Polynomial.C
              (((-1 : ℝ) ^ (n - 1) * (lassalleSeq n : ℝ)) /
                ((Nat.factorial (2 * n - 1) : ℕ) : ℝ)) *
            Polynomial.X ^ (n - 1)) *
          (Polynomial.C (1 / ((Nat.factorial (m - (2 * n - 1)) : ℕ) : ℝ)) *
            narayanaPoly (m + 1 - 2 * n + 1))
        = (Polynomial.C
              (((-1 : ℝ) ^ (n - 1) * (lassalleSeq n : ℝ)) /
                ((Nat.factorial (2 * n - 1) : ℕ) : ℝ)) *
            Polynomial.C (1 / ((Nat.factorial (m - (2 * n - 1)) : ℕ) : ℝ))) *
            (Polynomial.X * Polynomial.X ^ (n - 1)) * narayanaPoly (m + 1 - 2 * n + 1) := by ring
      _ = _ := by rw [hC, hX]; ring
  rw [hlhs, hterm_sum] at hcoeff
  have hfac_ne : Polynomial.C (1 / ((Nat.factorial m : ℕ) : ℝ)) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    positivity
  apply mul_left_cancel₀ hfac_ne
  linear_combination -hcoeff

/-- Extended-range version of Lassalle's polynomial recurrence for any `N ≥ r / 2`. -/
theorem lassalle_recurrence_of_le {r N : ℕ} (hr : 1 ≤ r) (hN : r / 2 ≤ N) :
    (Polynomial.X + 1) * narayanaPoly r - narayanaPoly (r + 1) =
      ∑ n ∈ Finset.Icc 1 N,
        (-Polynomial.X) ^ n *
          Polynomial.C (((((r - 1).choose (2 * n - 1) : ℤ) * lassalleSeq n) : ℤ) : ℝ) *
          narayanaPoly (r - 2 * n + 1) := by
  rw [lassalle_recurrence hr]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hn1 hn2 ↦ ?_
  rw [Finset.mem_Icc] at hn1 hn2
  have hlt : r - 1 < 2 * n - 1 := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- Pointwise real evaluation of Lassalle's recurrence for Narayana polynomials (`1 ≤ r`). -/
theorem eval_lassalle_recurrence {r : ℕ} (hr : 1 ≤ r) (z : ℝ) :
    (z + 1) * (narayanaPoly r).eval z - (narayanaPoly (r + 1)).eval z =
      ∑ n ∈ Finset.Icc 1 (r / 2),
        (-z) ^ n * (((((r - 1).choose (2 * n - 1) : ℤ) * lassalleSeq n) : ℤ) : ℝ) *
          (narayanaPoly (r - 2 * n + 1)).eval z := by
  have h := congrArg (Polynomial.eval z) (lassalle_recurrence hr)
  rw [← Polynomial.coe_evalRingHom, map_sub, map_mul, map_add, map_one, map_sum,
    Polynomial.coe_evalRingHom] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_C] at h
  exact h

/-- Pointwise complex evaluation of Lassalle's recurrence for Narayana polynomials (`1 ≤ r`). -/
theorem aeval_complex_lassalle_recurrence {r : ℕ} (hr : 1 ≤ r) (z : ℂ) :
    (z + 1) * Polynomial.aeval z (narayanaPoly r) - Polynomial.aeval z (narayanaPoly (r + 1)) =
      ∑ n ∈ Finset.Icc 1 (r / 2),
        (-z) ^ n * (((((r - 1).choose (2 * n - 1) : ℤ) * lassalleSeq n) : ℤ) : ℂ) *
          Polynomial.aeval z (narayanaPoly (r - 2 * n + 1)) := by
  have h := congrArg (Polynomial.aeval z) (lassalle_recurrence hr)
  simp only [map_sub, map_mul, map_add, map_one, map_sum, Polynomial.aeval_X,
    map_pow, map_neg, map_intCast] at h
  exact h

/-- Summability over `n ≥ 1` of the finitely supported series in Lassalle's recurrence. -/
theorem summable_lassalle_recurrence_term (r : ℕ) (z : ℝ) :
    Summable fun n : {k : ℕ // 1 ≤ k} ↦
      (-z) ^ (n : ℕ) *
        (((((r - 1).choose (2 * (n : ℕ) - 1) : ℤ) * lassalleSeq n) : ℤ) : ℝ) *
        (narayanaPoly (r + 1 - 2 * (n : ℕ))).eval z := by
  refine summable_of_ne_finset_zero (s := (Finset.Icc 1 (r / 2)).subtype (1 ≤ ·)) fun n hn ↦ ?_
  rw [Finset.mem_subtype, Finset.mem_Icc] at hn
  have hn1 : 1 ≤ (n : ℕ) := n.2
  have hlt : r - 1 < 2 * (n : ℕ) - 1 := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- Convergent-series (`∑' n : {k : ℕ // 1 ≤ k}`) form of Lassalle's recurrence for Narayana
polynomials (`1 ≤ r`). -/
theorem tsum_eval_lassalle_recurrence {r : ℕ} (hr : 1 ≤ r) (z : ℝ) :
    (z + 1) * (narayanaPoly r).eval z - (narayanaPoly (r + 1)).eval z =
      ∑' n : {k : ℕ // 1 ≤ k},
        (-z) ^ (n : ℕ) *
          (((((r - 1).choose (2 * (n : ℕ) - 1) : ℤ) * lassalleSeq n) : ℤ) : ℝ) *
          (narayanaPoly (r + 1 - 2 * (n : ℕ))).eval z := by
  rw [eval_lassalle_recurrence hr z,
    tsum_eq_sum (s := (Finset.Icc 1 (r / 2)).subtype (1 ≤ ·)) fun n hn ↦ ?_]
  · have hsub := Finset.sum_subtype_of_mem
      (f := fun k : ℕ ↦
        (-z) ^ k * (((((r - 1).choose (2 * k - 1) : ℤ) * lassalleSeq k) : ℤ) : ℝ) *
          (narayanaPoly (r + 1 - 2 * k)).eval z)
      (s := Finset.Icc 1 (r / 2)) (p := (1 ≤ ·))
      (fun k hk ↦ (Finset.mem_Icc.mp hk).1)
    rw [hsub]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : 2 * n ≤ r := by
      have := (Finset.mem_Icc.mp hn).2
      omega
    rw [show r + 1 - 2 * n = r - 2 * n + 1 by omega]
  · rw [Finset.mem_subtype, Finset.mem_Icc] at hn
    have hn1 : 1 ≤ (n : ℕ) := n.2
    have hlt : r - 1 < 2 * (n : ℕ) - 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

end LassalleSequence

end Papers.arxiv_2206_08949
