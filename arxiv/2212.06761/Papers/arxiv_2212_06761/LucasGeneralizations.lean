module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and Taras Goy,
"Some notes on a Fibonacci–Lucas identity", arXiv:2212.06761 (v2),
https://arxiv.org/abs/2212.06761. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Generalized Lucas Summation Identities (`arXiv:2212.06761v2`, Sections 1, 2, and 5)

This module formalizes Section 1 (*Motivation*), Section 2 (*Additional polynomial
generalizations*), and the Jacobsthal and Jacobsthal–Lucas summation identities of Section 5
(*Conclusion*) from Kunle Adegoke, Robert Frontczak, and Taras Goy, *"Some notes on a
Fibonacci–Lucas identity"* (`arXiv:2212.06761v2`), under standard Lean axioms.

The two-sided generalized Lucas sequences $u_k(y, z)$ and $v_k(y, z)$ are modeled directly via
`LinearRecurrence.lucasUZ y z k` and `LinearRecurrence.lucasVZ y z k` on `ℂ`, the two-sided
Fibonacci and Lucas sequences via `Int.fib` and `Int.lucas`, and the non-negative Jacobsthal and
Jacobsthal–Lucas sequences via `Nat.jacobsthal` and `Nat.jacobsthalLucas`. Both standard closed
intervals (`Finset.Icc`, `Finset.range`) and arbitrary two-sided integer endpoints
(`Int.orientedSum`) are formalized.

## Main declarations

* `Papers.arxiv_2212_06761.intFib_neg_complex`,
  `Papers.arxiv_2212_06761.intLucas_neg_complex`,
  `Papers.arxiv_2212_06761.intFib_eq_goldenRatio_sub_div`,
  `Papers.arxiv_2212_06761.intLucas_eq_goldenRatio_add`:
  two-sided reflection laws on `ℂ` and Binet formulas on `ℝ` for `Int.fib` and `Int.lucas`.
* `Papers.arxiv_2212_06761.edgar_sum_Icc`, `Papers.arxiv_2212_06761.edgar_sum_range`,
  `Papers.arxiv_2212_06761.edgar_orientedSum`, `Papers.arxiv_2212_06761.dpl_sum_Icc`,
  `Papers.arxiv_2212_06761.dpl_sum_range`, `Papers.arxiv_2212_06761.dpl_orientedSum`:
  Edgar–Bhatnagar Fibonacci–Lucas identity and Bhatnagar's alternating identity.
* `Papers.arxiv_2212_06761.tele_id1_Icc`,
  `Papers.arxiv_2212_06761.tele_id1_orientedSum`,
  `Papers.arxiv_2212_06761.tele_id2_Icc`,
  `Papers.arxiv_2212_06761.tele_id2_orientedSum`: telescoping and alternating telescoping
  identities for real two-sided sequences `ℤ → ℝ`.
* `Papers.arxiv_2212_06761.lucas_step_div_first`,
  `Papers.arxiv_2212_06761.lucas_step_div_second`,
  `Papers.arxiv_2212_06761.sum_Icc_lucas_first`,
  `Papers.arxiv_2212_06761.sum_Icc_lucas_second`,
  `Papers.arxiv_2212_06761.orientedSum_lucas_first`,
  `Papers.arxiv_2212_06761.orientedSum_lucas_second`:
  rational-power step identities and main weighted summation theorems for generalized Lucas
  sequences, together with `r = 1, j = 0` specializations and auxiliary `x ↦ -x` companions.
* `Papers.arxiv_2212_06761.lucas_alt_step_zpow_first`,
  `Papers.arxiv_2212_06761.lucas_alt_step_zpow_second`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_lucas_first`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_lucas_second`,
  `Papers.arxiv_2212_06761.orientedSum_alt_lucas_first`,
  `Papers.arxiv_2212_06761.orientedSum_alt_lucas_second`:
  alternating step identities and alternating summation theorems for generalized Lucas sequences.
* `Papers.arxiv_2212_06761.sum_Icc_jacobsthal_first`,
  `Papers.arxiv_2212_06761.sum_Icc_jacobsthal_second`,
  `Papers.arxiv_2212_06761.orientedSum_jacobsthal_first`,
  `Papers.arxiv_2212_06761.orientedSum_jacobsthal_second`,
  `Papers.arxiv_2212_06761.sum_Icc_nat_jacobsthal_first`,
  `Papers.arxiv_2212_06761.sum_Icc_nat_jacobsthal_second`:
  two-sided and `ℕ`-indexed Jacobsthal and Jacobsthal–Lucas summation identities.

## Source correspondence

* `main.tex` (`arXiv:2212.06761v2`):
  * Section 1 (*Motivation*, lines 95–128):
    * Negative-subscript reflection and Binet forms, lines 102–108
      (`Papers.arxiv_2212_06761.intFib_neg_complex`,
      `Papers.arxiv_2212_06761.intLucas_neg_complex`,
      `Papers.arxiv_2212_06761.intFib_eq_goldenRatio_sub_div`,
      `Papers.arxiv_2212_06761.intLucas_eq_goldenRatio_add`)
    * , line 115 (`Papers.arxiv_2212_06761.edgar_sum_Icc`,
      `Papers.arxiv_2212_06761.edgar_sum_range`, `Papers.arxiv_2212_06761.edgar_orientedSum`)
    * , line 121 (`Papers.arxiv_2212_06761.dpl_sum_Icc`,
      `Papers.arxiv_2212_06761.dpl_sum_range`, `Papers.arxiv_2212_06761.dpl_orientedSum`)
  * Section 2 (*Additional polynomial generalizations*, lines 130–271):
    * Characteristic roots and Binet forms, lines 151–160
      (`Papers.arxiv_2212_06761.sub_sq_eq_discriminant`,
      `Papers.arxiv_2212_06761.lucasVZ_eq_add_zpow_of_roots`,
      `Papers.arxiv_2212_06761.lucasUZ_eq_div_zpow_of_roots`)
    *  and , lines 163–170
      (`Papers.arxiv_2212_06761.tele_id1_Icc`,
      `Papers.arxiv_2212_06761.tele_id1_orientedSum`,
      `Papers.arxiv_2212_06761.tele_id2_Icc`,
      `Papers.arxiv_2212_06761.tele_id2_orientedSum`)
    * , , , ,
      , , lines 171–199
      (`Papers.arxiv_2212_06761.lucasUZ_succ_add_mul_pred`,
      `Papers.arxiv_2212_06761.lucasVZ_succ_add_mul_pred`,
      `Papers.arxiv_2212_06761.lucasVZ_eq_succ_sub_mul_pred`,
      `Papers.arxiv_2212_06761.discriminant_mul_lucasUZ_eq_succ_sub_mul_pred`,
      `Papers.arxiv_2212_06761.lucas_step_first`,
      `Papers.arxiv_2212_06761.lucas_step_second`,
      `Papers.arxiv_2212_06761.lucas_step_div_first`,
      `Papers.arxiv_2212_06761.lucas_step_div_second`)
    * , lines 200–215
      (`Papers.arxiv_2212_06761.sum_Icc_lucas_first`,
      `Papers.arxiv_2212_06761.sum_Icc_lucas_second`,
      `Papers.arxiv_2212_06761.sum_Icc_lucas_second_of_nonneg`,
      `Papers.arxiv_2212_06761.orientedSum_lucas_first`,
      `Papers.arxiv_2212_06761.orientedSum_lucas_second`)
    * Specializations at `r = 1, j = 0` (Remark 1, lines 216–219) and auxiliary `x ↦ -x`
      companions
      (`Papers.arxiv_2212_06761.sum_Icc_zero_lucas_first`,
      `Papers.arxiv_2212_06761.sum_Icc_zero_lucas_second`,
      `Papers.arxiv_2212_06761.orientedSum_zero_lucas_first`,
      `Papers.arxiv_2212_06761.orientedSum_zero_lucas_second`,
      `Papers.arxiv_2212_06761.sum_Icc_lucas_neg_x_first`,
      `Papers.arxiv_2212_06761.sum_Icc_lucas_neg_x_second`,
      `Papers.arxiv_2212_06761.orientedSum_lucas_neg_x_first`,
      `Papers.arxiv_2212_06761.orientedSum_lucas_neg_x_second`)
    *  and , lines 220–248
      (`Papers.arxiv_2212_06761.lucas_alt_step_first_shifted`,
      `Papers.arxiv_2212_06761.lucas_alt_step_first`,
      `Papers.arxiv_2212_06761.lucas_alt_step_second`,
      `Papers.arxiv_2212_06761.lucas_alt_step_zpow_first`,
      `Papers.arxiv_2212_06761.lucas_alt_step_zpow_second`)
    * , lines 249–267
      (`Papers.arxiv_2212_06761.sum_Icc_alt_lucas_first`,
      `Papers.arxiv_2212_06761.sum_Icc_alt_lucas_second`,
      `Papers.arxiv_2212_06761.sum_Icc_alt_lucas_second_of_nonneg`,
      `Papers.arxiv_2212_06761.orientedSum_alt_lucas_first`,
      `Papers.arxiv_2212_06761.orientedSum_alt_lucas_second`)
  * Section 5 (*Conclusion* Jacobsthal identities, lines 563–572):
    * Jacobsthal and Jacobsthal–Lucas sums, lines 566–571
      (`Papers.arxiv_2212_06761.sum_Icc_jacobsthal_first`,
      `Papers.arxiv_2212_06761.sum_Icc_jacobsthal_second`,
      `Papers.arxiv_2212_06761.orientedSum_jacobsthal_first`,
      `Papers.arxiv_2212_06761.orientedSum_jacobsthal_second`,
      `Papers.arxiv_2212_06761.sum_Icc_nat_jacobsthal_first`,
      `Papers.arxiv_2212_06761.sum_Icc_nat_jacobsthal_second`)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_06761

open LinearRecurrence

private lemma sum_Icc_nat_eq_sum_Icc_int {M : Type*} [AddCommMonoid M] (c n : ℕ) (f : ℕ → M)
    (g : ℤ → M) (hfg : ∀ k, c ≤ k → k ≤ n → f k = g k) :
    ∑ k ∈ Finset.Icc c n, f k = ∑ j ∈ Finset.Icc (c : ℤ) (n : ℤ), g j := by
  refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ hab
    exact Int.ofNat.inj hab
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨j.natAbs, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
  · intro k hk
    exact hfg k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

private lemma sum_range_eq_sum_Icc_int {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (g : ℤ → M) (hfg : ∀ k ≤ n, f k = g k) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ j ∈ Finset.Icc 0 (n : ℤ), g j := by
  rw [Nat.range_succ_eq_Icc_zero]
  simpa using sum_Icc_nat_eq_sum_Icc_int 0 n f g (fun k _ hk ↦ hfg k hk)

private lemma zpow_nonneg_succ (r : ℂ) {m : ℤ} (hm : 0 ≤ m) :
    r ^ (m + 1) = r ^ m * r := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  norm_cast

private lemma zpow_mul_lucasUZ_succ (x y z : ℂ) (k : ℤ) :
    x ^ (k + 1) * lucasUZ y z (k + 1) = x ^ k * x * lucasUZ y z (k + 1) := by
  by_cases hx : x = 0
  · subst hx
    by_cases hk1 : k = -1
    · subst hk1
      simp
    · by_cases hk0 : k = 0
      · subst hk0
        simp
      · rw [zero_zpow _ (by omega : k + 1 ≠ 0), zero_zpow _ hk0]
        simp
  · rw [zpow_add_one₀ hx k]

/-! ### Section 1: Two-sided Fibonacci and Lucas reflection, Binet forms, and motivating sums -/

section FieldBridge

variable {K : Type*} [Field K]

/-- Over any field `K`, the two-sided Fibonacci integer `Int.fib k` cast into `K` coincides with
`lucasUZ (1 : K) (-1) k` for all `k : ℤ`. -/
theorem cast_intFib_eq_lucasUZ (k : ℤ) :
    (Int.fib k : K) = lucasUZ (1 : K) (-1) k := by
  cases k with
  | ofNat n =>
    simp [lucasU_one_neg_one_eq_fib]
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, Int.fib_neg_natCast, lucasUZ_neg_natCast,
      lucasU_one_neg_one_eq_fib, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, pow_succ (-1 : K) (n + 1), mul_neg, mul_one]
    have hpow : (-1 : K) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (neg_ne_zero.mpr one_ne_zero)
    have hsq : ((-1 : K) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination -(Nat.fib (n + 1) : K) * hsq

/-- Over any field `K`, the two-sided Lucas integer `Int.lucas k` cast into `K` coincides with
`lucasVZ (1 : K) (-1) k` for all `k : ℤ`. -/
theorem cast_intLucas_eq_lucasVZ (k : ℤ) :
    (Int.lucas k : K) = lucasVZ (1 : K) (-1) k := by
  cases k with
  | ofNat n =>
    have h1 := Polynomial.eval_one_lucasPoly K n
    have h2 := Polynomial.eval_lucasPoly_eq_lucasV (1 : K) n
    change (Int.lucas (n : ℤ) : K) = lucasVZ (1 : K) (-1) (n : ℤ)
    rw [Int.lucas_natCast, Int.cast_natCast, lucasVZ_natCast]
    exact h1.symm.trans h2
  | negSucc n =>
    have h1 := Polynomial.eval_one_lucasPoly K (n + 1)
    have h2 := Polynomial.eval_lucasPoly_eq_lucasV (1 : K) (n + 1)
    have hV : (Nat.lucas (n + 1) : K) = lucasV (1 : K) (-1) (n + 1) := h1.symm.trans h2
    rw [Int.negSucc_eq, ← Nat.cast_add_one, Int.lucas_neg_natCast, lucasVZ_neg_natCast,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, hV]
    have hpow : (-1 : K) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (neg_ne_zero.mpr one_ne_zero)
    have hsq : ((-1 : K) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination lucasV (1 : K) (-1) (n + 1) * hsq

end FieldBridge

/-- Negative-subscript reflection `(Int.fib (-n) : ℂ) = (-1) ^ (n - 1) * (Int.fib n : ℂ)` for all
`n : ℤ`. -/
theorem intFib_neg_complex (n : ℤ) :
    (Int.fib (-n) : ℂ) = (-1 : ℂ) ^ (n - 1) * (Int.fib n : ℂ) := by
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [cast_intFib_eq_lucasUZ, cast_intFib_eq_lucasUZ, lucasUZ_neg hneg1 n]
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ hneg1 n n, ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  have hn1 : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
    rw [zpow_sub₀ hneg1, zpow_one, div_neg, div_one]
  have hpow : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n hneg1
  rw [hn1]
  field_simp
  linear_combination lucasUZ (1 : ℂ) (-1) n * hsq

/-- Negative-subscript reflection `(Int.lucas (-n) : ℂ) = (-1) ^ n * (Int.lucas n : ℂ)` for all
`n : ℤ`. -/
theorem intLucas_neg_complex (n : ℤ) :
    (Int.lucas (-n) : ℂ) = (-1 : ℂ) ^ n * (Int.lucas n : ℂ) := by
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [cast_intLucas_eq_lucasVZ, cast_intLucas_eq_lucasVZ, lucasVZ_neg hneg1 n]
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ hneg1 n n, ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
  have hpow : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero n hneg1
  field_simp
  linear_combination -lucasVZ (1 : ℂ) (-1) n * hsq

/-- Two-sided Binet formula `(Int.fib n : ℝ) = (φ ^ n - ψ ^ n) / (φ - ψ)` for all `n : ℤ`, where
`φ = Real.goldenRatio` and `ψ = Real.goldenConj`. -/
theorem intFib_eq_goldenRatio_sub_div (n : ℤ) :
    (Int.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.coe_intFib_eq, Real.goldenRatio_sub_goldenConj]

/-- Two-sided Binet formula `(Int.lucas n : ℝ) = φ ^ n + ψ ^ n` for all `n : ℤ`, where
`φ = Real.goldenRatio` and `ψ = Real.goldenConj`. -/
theorem intLucas_eq_goldenRatio_add (n : ℤ) :
    (Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have h := lucasVZ_eq_add_zpow Real.goldenRatio_ne_zero Real.goldenConj_ne_zero n
  rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj] at h
  rw [cast_intLucas_eq_lucasVZ, h]

private lemma int_lucas_eq_fib_add (k : ℤ) :
    Int.lucas k = Int.fib (k - 1) + Int.fib (k + 1) := by
  have h := congrArg (Polynomial.eval (1 : ℤ)) (Polynomial.lucasPolyZ_eq_add (R := ℤ) k)
  simpa only [Polynomial.eval_add, Polynomial.eval_one_lucasPolyZ,
    Polynomial.eval_one_fibonacciPolyZ, Int.cast_id] using h

private lemma fib_lucas_edgar_step (x : ℂ) (k : ℤ) :
    (Int.lucas k : ℂ) + (x - 2) * (Int.fib (k + 1) : ℂ) =
      x * (Int.fib (k + 1) : ℂ) - (Int.fib k : ℂ) := by
  have hL : (Int.lucas k : ℂ) = (Int.fib (k - 1) : ℂ) + (Int.fib (k + 1) : ℂ) := by
    exact_mod_cast int_lucas_eq_fib_add k
  have hF : (Int.fib (k + 1) : ℂ) = (Int.fib k : ℂ) + (Int.fib (k - 1) : ℂ) := by
    have h := Int.fib_add_two (k - 1)
    rw [show k - 1 + 2 = k + 1 by omega, sub_add_cancel] at h
    have h' : Int.fib (k + 1) = Int.fib k + Int.fib (k - 1) := by omega
    exact_mod_cast h'
  linear_combination hL - hF

private lemma fib_lucas_dpl_step (x : ℂ) (k : ℤ) :
    (Int.lucas (k + 1) : ℂ) + (x - 2) * (Int.fib k : ℂ) =
      (Int.fib (k + 1) : ℂ) + x * (Int.fib k : ℂ) := by
  have hL : (Int.lucas (k + 1) : ℂ) = (Int.fib k : ℂ) + (Int.fib (k + 2) : ℂ) := by
    have h := int_lucas_eq_fib_add (k + 1)
    rw [add_sub_cancel_right, show k + 1 + 1 = k + 2 by omega] at h
    exact_mod_cast h
  have hF : (Int.fib (k + 2) : ℂ) = (Int.fib (k + 1) : ℂ) + (Int.fib k : ℂ) := by
    have h := Int.fib_add_two k
    have h' : Int.fib (k + 2) = Int.fib (k + 1) + Int.fib k := by omega
    exact_mod_cast h'
  linear_combination hL + hF

/-- **Edgar's Fibonacci–Lucas identity (`Finset.Icc 0 n` form).** For all `x : ℂ` and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, x ^ k * (L_k + (x - 2) * F_{k + 1}) = x ^ (n + 1) * F_{n + 1}`. -/
theorem edgar_sum_Icc (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, x ^ k * ((Int.lucas k : ℂ) + (x - 2) * (Int.fib (k + 1) : ℂ)) =
      x ^ (n + 1) * (Int.fib (n + 1) : ℂ) := by
  let F : ℤ → ℂ := fun k ↦ x ^ k * (Int.fib k : ℂ)
  have hcongr : ∀ k ∈ Finset.Icc 0 n,
      x ^ k * ((Int.lucas k : ℂ) + (x - 2) * (Int.fib (k + 1) : ℂ)) = F (k + 1) - F k := by
    intro k hk
    have hk0 : 0 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [F]
    rw [fib_lucas_edgar_step, zpow_nonneg_succ x hk0]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub (by omega : (0 : ℤ) - 1 ≤ n) F]
  simp [F]

/-- **Edgar's Fibonacci–Lucas identity (`Finset.range` form).** For all `x : ℂ` and `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), x ^ k * (L_k + (x - 2) * F_{k + 1}) = x ^ (n + 1) * F_{n + 1}`. -/
theorem edgar_sum_range (x : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * ((Nat.lucas k : ℂ) + (x - 2) * (Nat.fib (k + 1) : ℂ)) =
      x ^ (n + 1) * (Nat.fib (n + 1) : ℂ) := by
  rw [sum_range_eq_sum_Icc_int n _
    (fun j ↦ x ^ j * ((Int.lucas j : ℂ) + (x - 2) * (Int.fib (j + 1) : ℂ)))
    (fun k _ ↦ by
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        Int.lucas_natCast, Int.fib_natCast]
      push_cast; rfl),
    edgar_sum_Icc x (n := (n : ℤ)) (by omega),
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, Int.fib_natCast]
  push_cast; rfl

/-- **Edgar's Fibonacci–Lucas identity (two-sided `Int.orientedSum` form).** For all `x : ℂ` with
`x ≠ 0` and all `n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ x ^ k * (L_k + (x - 2) * F_{k + 1})) = x ^ (n + 1) * F_{n + 1}`. -/
theorem edgar_orientedSum (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ x ^ k * ((Int.lucas k : ℂ) + (x - 2) * (Int.fib (k + 1) : ℂ))) =
      x ^ (n + 1) * (Int.fib (n + 1) : ℂ) := by
  let F : ℤ → ℂ := fun k ↦ x ^ k * (Int.fib k : ℂ)
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      x ^ k * ((Int.lucas k : ℂ) + (x - 2) * (Int.fib (k + 1) : ℂ)) = F (k + 1) - F k := by
    intro k _
    dsimp only [F]
    rw [fib_lucas_edgar_step, zpow_add_one₀ hx k]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_succ_sub 0 n F]
  simp [F]

/-- **Dafnis–Philippou–Livieris alternating identity (`Finset.Icc 0 n` form).** For all `x : ℂ`
and `-1 ≤ n`,
`∑ k ∈ Finset.Icc 0 n, (-1) ^ k * x ^ (n - k) * (L_{k + 1} + (x - 2) * F_k) =
  (-1) ^ n * F_{n + 1}`. -/
theorem dpl_sum_Icc (x : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ k * x ^ (n - k) * ((Int.lucas (k + 1) : ℂ) + (x - 2) * (Int.fib k : ℂ)) =
      (-1 : ℂ) ^ n * (Int.fib (n + 1) : ℂ) := by
  let g : ℤ → ℂ := fun k ↦ x ^ (n - k + 1) * (Int.fib k : ℂ)
  have hcongr : ∀ k ∈ Finset.Icc 0 n,
      (-1 : ℂ) ^ k * x ^ (n - k) * ((Int.lucas (k + 1) : ℂ) + (x - 2) * (Int.fib k : ℂ)) =
        (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k hk
    have hkn : 0 ≤ n - k := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    dsimp only [g]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [fib_lucas_dpl_step, i1, zpow_nonneg_succ x hkn]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_neg_one_zpow_mul_succ_add (by omega) g]
  dsimp only [g]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top]
  simp

/-- **Dafnis–Philippou–Livieris alternating identity (`Finset.range` form).** For all `x : ℂ` and
`n : ℕ`,
`∑ k ∈ Finset.range (n + 1), (-1) ^ k * x ^ (n - k) * (L_{k + 1} + (x - 2) * F_k) =
  (-1) ^ n * F_{n + 1}`. -/
theorem dpl_sum_range (x : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * x ^ (n - k) * ((Nat.lucas (k + 1) : ℂ) + (x - 2) * (Nat.fib k : ℂ)) =
      (-1 : ℂ) ^ n * (Nat.fib (n + 1) : ℂ) := by
  rw [sum_range_eq_sum_Icc_int n _
    (fun j ↦ (-1 : ℂ) ^ j * x ^ ((n : ℤ) - j) *
      ((Int.lucas (j + 1) : ℂ) + (x - 2) * (Int.fib j : ℂ)))
    (fun k hkn ↦ by
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
        show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega,
        zpow_natCast, zpow_natCast, Int.lucas_natCast, Int.fib_natCast]
      push_cast; rfl),
    dpl_sum_Icc x (n := (n : ℤ)) (by omega),
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, Int.fib_natCast]
  push_cast; rfl

/-- **Dafnis–Philippou–Livieris alternating identity (two-sided `Int.orientedSum` form).** For all
`x : ℂ` with `x ≠ 0` and all `n : ℤ`,
`Int.orientedSum 0 n (fun k ↦ (-1) ^ k * x ^ (n - k) * (L_{k + 1} + (x - 2) * F_k)) =
  (-1) ^ n * F_{n + 1}`. -/
theorem dpl_orientedSum (x : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          (-1 : ℂ) ^ k * x ^ (n - k) * ((Int.lucas (k + 1) : ℂ) + (x - 2) * (Int.fib k : ℂ))) =
      (-1 : ℂ) ^ n * (Int.fib (n + 1) : ℂ) := by
  let g : ℤ → ℂ := fun k ↦ x ^ (n - k + 1) * (Int.fib k : ℂ)
  have hcongr : ∀ k ∈ Finset.Icc (min 0 (n + 1)) (max n (0 - 1)),
      (-1 : ℂ) ^ k * x ^ (n - k) * ((Int.lucas (k + 1) : ℂ) + (x - 2) * (Int.fib k : ℂ)) =
        (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k _
    dsimp only [g]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [fib_lucas_dpl_step, i1, zpow_add_one₀ hx (n - k)]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_neg_one_zpow_mul_succ_add 0 n g]
  dsimp only [g]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top]
  simp

/-! ### Section 2: Characteristic roots, real telescoping lemmas, and generalized Lucas sums -/

/-- Discriminant identity `(τ - σ) ^ 2 = y ^ 2 - 4 * z` for characteristic roots satisfying
`τ + σ = y` and `τ * σ = z`. -/
theorem sub_sq_eq_discriminant {y z τ σ : ℂ} (hsum : τ + σ = y) (hmul : τ * σ = z) :
    (τ - σ) ^ 2 = y ^ 2 - 4 * z := by
  subst hsum
  subst hmul
  ring

/-- Two-sided Binet formula `v_n(y, z) = τ ^ n + σ ^ n` over `ℂ` for `z ≠ 0` and characteristic
roots satisfying `τ + σ = y` and `τ * σ = z`. -/
theorem lucasVZ_eq_add_zpow_of_roots {y z τ σ : ℂ} (hz : z ≠ 0) (hsum : τ + σ = y)
    (hmul : τ * σ = z) (n : ℤ) :
    lucasVZ y z n = τ ^ n + σ ^ n := by
  have hτ : τ ≠ 0 := left_ne_zero_of_mul (hmul ▸ hz)
  have hσ : σ ≠ 0 := right_ne_zero_of_mul (hmul ▸ hz)
  subst hsum
  subst hmul
  exact lucasVZ_eq_add_zpow hτ hσ n

/-- Two-sided Binet formula `u_n(y, z) = (τ ^ n - σ ^ n) / (τ - σ)` over `ℂ` for `z ≠ 0` and
distinct characteristic roots satisfying `τ + σ = y` and `τ * σ = z`. -/
theorem lucasUZ_eq_div_zpow_of_roots {y z τ σ : ℂ} (hz : z ≠ 0) (hsum : τ + σ = y)
    (hmul : τ * σ = z) (hne : τ ≠ σ) (n : ℤ) :
    lucasUZ y z n = (τ ^ n - σ ^ n) / (τ - σ) := by
  have hτ : τ ≠ 0 := left_ne_zero_of_mul (hmul ▸ hz)
  have hσ : σ ≠ 0 := right_ne_zero_of_mul (hmul ▸ hz)
  subst hsum
  subst hmul
  exact lucasUZ_eq_div_zpow hτ hσ hne n

/-- Closed-interval telescoping sum `∑ k ∈ Finset.Icc c n, (f (k + 1) - f k) = f (n + 1) - f c`
for a real sequence `f : ℤ → ℝ` and `c - 1 ≤ n`. -/
theorem tele_id1_Icc (f : ℤ → ℝ) {c n : ℤ} (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n, (f (k + 1) - f k) = f (n + 1) - f c :=
  Finset.sum_Icc_succ_sub hcn f

/-- Unconditional two-sided telescoping sum `Int.orientedSum c n (fun k ↦ f (k + 1) - f k) =
f (n + 1) - f c` for a real sequence `f : ℤ → ℝ` and arbitrary `c, n : ℤ`. -/
theorem tele_id1_orientedSum (f : ℤ → ℝ) (c n : ℤ) :
    Int.orientedSum c n (fun k ↦ f (k + 1) - f k) = f (n + 1) - f c :=
  Int.orientedSum_succ_sub c n f

/-- Closed-interval alternating telescoping sum
`∑ k ∈ Finset.Icc c n, (-1) ^ k * (f (k + 1) + f k) = (-1) ^ n * f (n + 1) + (-1) ^ c * f c`
for a real sequence `f : ℤ → ℝ` and `c - 1 ≤ n`. -/
theorem tele_id2_Icc (f : ℤ → ℝ) {c n : ℤ} (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n, (-1 : ℝ) ^ k * (f (k + 1) + f k) =
      (-1 : ℝ) ^ n * f (n + 1) + (-1 : ℝ) ^ c * f c :=
  Finset.sum_Icc_neg_one_zpow_mul_succ_add hcn f

/-- Unconditional two-sided alternating telescoping sum
`Int.orientedSum c n (fun k ↦ (-1) ^ k * (f (k + 1) + f k)) =
  (-1) ^ n * f (n + 1) + (-1) ^ c * f c`
for a real sequence `f : ℤ → ℝ` and arbitrary `c, n : ℤ`. -/
theorem tele_id2_orientedSum (f : ℤ → ℝ) (c n : ℤ) :
    Int.orientedSum c n (fun k ↦ (-1 : ℝ) ^ k * (f (k + 1) + f k)) =
      (-1 : ℝ) ^ n * f (n + 1) + (-1 : ℝ) ^ c * f c :=
  Int.orientedSum_neg_one_zpow_mul_succ_add c n f

/-- Symmetric recurrence `u_{k + 1}(y, z) + z * u_{k - 1}(y, z) = y * u_k(y, z)` over `ℂ` for
`z ≠ 0` and all `k : ℤ`. -/
theorem lucasUZ_succ_add_mul_pred {y z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    lucasUZ y z (k + 1) + z * lucasUZ y z (k - 1) = y * lucasUZ y z k := by
  linear_combination lucasUZ_add_one (p := y) hz k

/-- Symmetric recurrence `v_{k + 1}(y, z) + z * v_{k - 1}(y, z) = y * v_k(y, z)` over `ℂ` for
`z ≠ 0` and all `k : ℤ`. -/
theorem lucasVZ_succ_add_mul_pred {y z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    lucasVZ y z (k + 1) + z * lucasVZ y z (k - 1) = y * lucasVZ y z k := by
  linear_combination lucasVZ_add_one (p := y) hz k

/-- Companion identity `v_k(y, z) = u_{k + 1}(y, z) - z * u_{k - 1}(y, z)` over `ℂ` for `z ≠ 0`
and all `k : ℤ`. -/
theorem lucasVZ_eq_succ_sub_mul_pred {y z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    lucasVZ y z k = lucasUZ y z (k + 1) - z * lucasUZ y z (k - 1) :=
  lucasVZ_eq_sub hz k

/-- Discriminant companion identity `(y ^ 2 - 4 * z) * u_k(y, z) = v_{k + 1}(y, z) -
z * v_{k - 1}(y, z)` over `ℂ` for `z ≠ 0` and all `k : ℤ`. -/
theorem discriminant_mul_lucasUZ_eq_succ_sub_mul_pred {y z : ℂ} (hz : z ≠ 0) (k : ℤ) :
    (y ^ 2 - 4 * z) * lucasUZ y z k = lucasVZ y z (k + 1) - z * lucasVZ y z (k - 1) :=
  discriminant_mul_lucasUZ_eq_sub hz k

/-- Division-free first Lucas step identity
`r * v_k(y, z) + (x * y - 2 * r) * u_{k + 1}(y, z) = y * (x * u_{k + 1}(y, z) - r * u_k(y, z))`
over `ℂ` for `z ≠ 0` and all `k : ℤ`. -/
theorem lucas_step_first (x y z r : ℂ) (hz : z ≠ 0) (k : ℤ) :
    r * lucasVZ y z k + (x * y - 2 * r) * lucasUZ y z (k + 1) =
      y * (x * lucasUZ y z (k + 1) - r * lucasUZ y z k) := by
  have h1 := lucasVZ_eq_sub (p := y) hz k
  have h2 := lucasUZ_succ_add_mul_pred (y := y) hz k
  linear_combination r * h1 - r * h2

/-- Division-free second Lucas step identity
`(y ^ 2 - 4 * z) * r * u_k(y, z) + (x * y - 2 * r) * v_{k + 1}(y, z) =
  y * (x * v_{k + 1}(y, z) - r * v_k(y, z))`
over `ℂ` for `z ≠ 0` and all `k : ℤ`. -/
theorem lucas_step_second (x y z r : ℂ) (hz : z ≠ 0) (k : ℤ) :
    (y ^ 2 - 4 * z) * r * lucasUZ y z k + (x * y - 2 * r) * lucasVZ y z (k + 1) =
      y * (x * lucasVZ y z (k + 1) - r * lucasVZ y z k) := by
  have h1 := discriminant_mul_lucasUZ_eq_sub (p := y) hz k
  have h2 := lucasVZ_succ_add_mul_pred (y := y) hz k
  linear_combination r * h1 - r * h2

/-- Rational-power first Lucas step identity over `ℂ` for `z ≠ 0`, `r ≠ 0`, and all `x, y : ℂ` and
`k : ℤ` (holding unconditionally at `x = 0, k = -1` since `u_0(y, z) = 0`). -/
theorem lucas_step_div_first (x y z r : ℂ) (hz : z ≠ 0) (hr : r ≠ 0) (k : ℤ) :
    (x ^ k / r ^ k) * (r * lucasVZ y z k + (x * y - 2 * r) * lucasUZ y z (k + 1)) =
      y * ((x ^ (k + 1) / r ^ k) * lucasUZ y z (k + 1) -
        (x ^ k / r ^ (k - 1)) * lucasUZ y z k) := by
  have hmul := zpow_mul_lucasUZ_succ x y z k
  have hrk : r ^ k = r ^ (k - 1) * r := by
    rw [← zpow_add_one₀ hr (k - 1), sub_add_cancel]
  have hrpow : r ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) hr
  rw [lucas_step_first x y z r hz k, hrk]
  have hsub :
      (x ^ (k + 1) / (r ^ (k - 1) * r)) * lucasUZ y z (k + 1) =
        (x ^ k * x / (r ^ (k - 1) * r)) * lucasUZ y z (k + 1) := by
    rw [div_mul_eq_mul_div, hmul, div_mul_eq_mul_div]
  rw [hsub]
  field_simp

/-- Rational-power second Lucas step identity over `ℂ` for `z ≠ 0`, `r ≠ 0`, `k : ℤ`, and
`0 ≤ k ∨ x ≠ 0`. -/
theorem lucas_step_div_second (x y z r : ℂ) (hz : z ≠ 0) (hr : r ≠ 0) (k : ℤ)
    (hx : 0 ≤ k ∨ x ≠ 0) :
    (x ^ k / r ^ k) * ((y ^ 2 - 4 * z) * r * lucasUZ y z k +
        (x * y - 2 * r) * lucasVZ y z (k + 1)) =
      y * ((x ^ (k + 1) / r ^ k) * lucasVZ y z (k + 1) -
        (x ^ k / r ^ (k - 1)) * lucasVZ y z k) := by
  have hxk : x ^ (k + 1) = x ^ k * x := by
    rcases hx with hk | hx0
    · exact zpow_nonneg_succ x hk
    · exact zpow_add_one₀ hx0 k
  have hrk : r ^ k = r ^ (k - 1) * r := by
    rw [← zpow_add_one₀ hr (k - 1), sub_add_cancel]
  have hrpow : r ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) hr
  rw [lucas_step_second x y z r hz k, hxk, hrk]
  field_simp

/-- **First generalized Lucas summation identity (`Finset.Icc c n` form).** Over `ℂ`, for all
`x, y, z, r : ℂ` with `z ≠ 0` and all `c, n : ℤ` with `c - 1 ≤ n`,
`∑ k ∈ Finset.Icc c n, r ^ (n - k) * x ^ k * (r * v_k(y, z) + (x * y - 2 * r) * u_{k + 1}(y, z)) =
  x ^ (n + 1) * y * u_{n + 1}(y, z) - r ^ (n - c + 1) * x ^ c * y * u_c(y, z)`. -/
theorem sum_Icc_lucas_first (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k * (r * lucasVZ y z k + (x * y - 2 * r) * lucasUZ y z (k + 1)) =
      x ^ (n + 1) * y * lucasUZ y z (n + 1) -
        r ^ (n - c + 1) * x ^ c * y * lucasUZ y z c := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * lucasUZ y z k
  have hcongr : ∀ k ∈ Finset.Icc c n,
      r ^ (n - k) * x ^ k * (r * lucasVZ y z k + (x * y - 2 * r) * lucasUZ y z (k + 1)) =
        F (k + 1) - F k := by
    intro k hk
    have hkn : 0 ≤ n - k := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    have hrstep : r ^ (n - k + 1) = r ^ (n - k) * r := zpow_nonneg_succ r hkn
    have hmul := zpow_mul_lucasUZ_succ x y z k
    dsimp only [F]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [lucas_step_first x y z r hz k, i1, hrstep]
    linear_combination -r ^ (n - k) * y * hmul
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub hcn F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul]

/-- **Second generalized Lucas summation identity (`Finset.Icc c n` form).** Over `ℂ`, for `z ≠ 0`,
`c - 1 ≤ n`, and `0 ≤ c ∨ x ≠ 0`,
`∑ k ∈ Finset.Icc c n,
  r ^ (n - k) * x ^ k * ((y ^ 2 - 4 * z) * r * u_k(y, z) + (x * y - 2 * r) * v_{k + 1}(y, z)) =
  x ^ (n + 1) * y * v_{n + 1}(y, z) - r ^ (n - c + 1) * x ^ c * y * v_c(y, z)`. -/
theorem sum_Icc_lucas_second (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hcn : c - 1 ≤ n)
    (hx : 0 ≤ c ∨ x ≠ 0) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z k + (x * y - 2 * r) * lucasVZ y z (k + 1)) =
      x ^ (n + 1) * y * lucasVZ y z (n + 1) -
        r ^ (n - c + 1) * x ^ c * y * lucasVZ y z c := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * lucasVZ y z k
  have hcongr : ∀ k ∈ Finset.Icc c n,
      r ^ (n - k) * x ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z k + (x * y - 2 * r) * lucasVZ y z (k + 1)) =
        F (k + 1) - F k := by
    intro k hk
    have hck : c ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : 0 ≤ n - k := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    have hrstep : r ^ (n - k + 1) = r ^ (n - k) * r := zpow_nonneg_succ r hkn
    have hxstep : x ^ (k + 1) = x ^ k * x := by
      rcases hx with hc0 | hx0
      · exact zpow_nonneg_succ x (hc0.trans hck)
      · exact zpow_add_one₀ hx0 k
    dsimp only [F]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [lucas_step_second x y z r hz k, i1, hrstep, hxstep]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub hcn F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul]

/-- Non-negative lower-endpoint specialization of `sum_Icc_lucas_second` for `0 ≤ c` and
`c - 1 ≤ n`, requiring neither `x ≠ 0` nor `r ≠ 0`. -/
theorem sum_Icc_lucas_second_of_nonneg (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hc : 0 ≤ c)
    (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z k + (x * y - 2 * r) * lucasVZ y z (k + 1)) =
      x ^ (n + 1) * y * lucasVZ y z (n + 1) -
        r ^ (n - c + 1) * x ^ c * y * lucasVZ y z c :=
  sum_Icc_lucas_second x y z r hz hcn (Or.inl hc)

/-- **First generalized Lucas summation identity (two-sided `Int.orientedSum` form).** Over `ℂ`,
for `z ≠ 0`, `x ≠ 0`, `r ≠ 0`, and all `c, n : ℤ`,
`Int.orientedSum c n (fun k ↦ r ^ (n - k) * x ^ k *
  (r * v_k(y, z) + (x * y - 2 * r) * u_{k + 1}(y, z))) =
  x ^ (n + 1) * y * u_{n + 1}(y, z) - r ^ (n - c + 1) * x ^ c * y * u_c(y, z)`. -/
theorem orientedSum_lucas_first (x y z r : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0) (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦ r ^ (n - k) * x ^ k *
          (r * lucasVZ y z k + (x * y - 2 * r) * lucasUZ y z (k + 1))) =
      x ^ (n + 1) * y * lucasUZ y z (n + 1) -
        r ^ (n - c + 1) * x ^ c * y * lucasUZ y z c := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * lucasUZ y z k
  have hcongr : ∀ k ∈ Finset.Icc (min c (n + 1)) (max n (c - 1)),
      r ^ (n - k) * x ^ k * (r * lucasVZ y z k + (x * y - 2 * r) * lucasUZ y z (k + 1)) =
        F (k + 1) - F k := by
    intro k _
    dsimp only [F]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [lucas_step_first x y z r hz k, i1, zpow_add_one₀ hr (n - k), zpow_add_one₀ hx k]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_succ_sub c n F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul]

/-- **Second generalized Lucas summation identity (two-sided `Int.orientedSum` form).** Over `ℂ`,
for `z ≠ 0`, `x ≠ 0`, `r ≠ 0`, and all `c, n : ℤ`,
`Int.orientedSum c n (fun k ↦ r ^ (n - k) * x ^ k *
  ((y ^ 2 - 4 * z) * r * u_k(y, z) + (x * y - 2 * r) * v_{k + 1}(y, z))) =
  x ^ (n + 1) * y * v_{n + 1}(y, z) - r ^ (n - c + 1) * x ^ c * y * v_c(y, z)`. -/
theorem orientedSum_lucas_second (x y z r : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0) (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          r ^ (n - k) * x ^ k *
            ((y ^ 2 - 4 * z) * r * lucasUZ y z k + (x * y - 2 * r) * lucasVZ y z (k + 1))) =
      x ^ (n + 1) * y * lucasVZ y z (n + 1) -
        r ^ (n - c + 1) * x ^ c * y * lucasVZ y z c := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * lucasVZ y z k
  have hcongr : ∀ k ∈ Finset.Icc (min c (n + 1)) (max n (c - 1)),
      r ^ (n - k) * x ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z k + (x * y - 2 * r) * lucasVZ y z (k + 1)) =
        F (k + 1) - F k := by
    intro k _
    dsimp only [F]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [lucas_step_second x y z r hz k, i1, zpow_add_one₀ hr (n - k), zpow_add_one₀ hx k]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_succ_sub c n F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul]

/-! #### Specializations at `r = 1, c = 0` and companion identities under `x ↦ -x` -/

/-- Specialization of `sum_Icc_lucas_first` at `r = 1, c = 0` (Abd-Elhameed–Zeyada identity) over
`ℂ` for `z ≠ 0` and `-1 ≤ n`. -/
theorem sum_Icc_zero_lucas_first (x y z : ℂ) (hz : z ≠ 0) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, x ^ k * (lucasVZ y z k + (x * y - 2) * lucasUZ y z (k + 1)) =
      x ^ (n + 1) * y * lucasUZ y z (n + 1) := by
  have h := sum_Icc_lucas_first x y z 1 hz (c := 0) (n := n) (by omega)
  simpa using h

/-- Specialization of `sum_Icc_lucas_second` at `r = 1, c = 0` over `ℂ` for `z ≠ 0` and
`-1 ≤ n`. -/
theorem sum_Icc_zero_lucas_second (x y z : ℂ) (hz : z ≠ 0) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((y ^ 2 - 4 * z) * lucasUZ y z k + (x * y - 2) * lucasVZ y z (k + 1)) =
      x ^ (n + 1) * y * lucasVZ y z (n + 1) - 2 * y := by
  have h := sum_Icc_lucas_second_of_nonneg x y z 1 hz (c := 0) (n := n) le_rfl (by omega)
  simpa [mul_comm] using h

/-- Two-sided `Int.orientedSum` specialization at `r = 1, c = 0` of the first Lucas sum over `ℂ`
for `z ≠ 0`, `x ≠ 0`, and all `n : ℤ`. -/
theorem orientedSum_zero_lucas_first (x y z : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ x ^ k * (lucasVZ y z k + (x * y - 2) * lucasUZ y z (k + 1))) =
      x ^ (n + 1) * y * lucasUZ y z (n + 1) := by
  have h := orientedSum_lucas_first x y z 1 hz hx one_ne_zero 0 n
  simpa using h

/-- Two-sided `Int.orientedSum` specialization at `r = 1, c = 0` of the second Lucas sum over `ℂ`
for `z ≠ 0`, `x ≠ 0`, and all `n : ℤ`. -/
theorem orientedSum_zero_lucas_second (x y z : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦
          x ^ k * ((y ^ 2 - 4 * z) * lucasUZ y z k + (x * y - 2) * lucasVZ y z (k + 1))) =
      x ^ (n + 1) * y * lucasVZ y z (n + 1) - 2 * y := by
  have h := orientedSum_lucas_second x y z 1 hz hx one_ne_zero 0 n
  simpa [mul_comm] using h

private lemma neg_zpow_eq (x : ℂ) (k : ℤ) : (-x) ^ k = (-1 : ℂ) ^ k * x ^ k := by
  rw [← neg_one_mul x, mul_zpow]

/-- Companion alternating sum obtained by substituting `x ↦ -x` into `sum_Icc_lucas_first`
(`Finset.Icc c n` form, `z ≠ 0`, `c - 1 ≤ n`). -/
theorem sum_Icc_lucas_neg_x_first (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
          ((x * y + 2 * r) * lucasUZ y z (k + 1) - r * lucasVZ y z k) =
      (-1 : ℂ) ^ n * x ^ (n + 1) * y * lucasUZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ (n - c + 1) * x ^ c * y * lucasUZ y z c := by
  have h := sum_Icc_lucas_first (-x) y z r hz hcn
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hlhs :
      ∑ k ∈ Finset.Icc c n,
          r ^ (n - k) * (-x) ^ k * (r * lucasVZ y z k + (-x * y - 2 * r) * lucasUZ y z (k + 1)) =
        -∑ k ∈ Finset.Icc c n,
          (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
            ((x * y + 2 * r) * lucasUZ y z (k + 1) - r * lucasVZ y z k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_zpow_eq]
    ring
  rw [hlhs, neg_zpow_eq x (n + 1), neg_zpow_eq x c, zpow_add_one₀ hneg1 n] at h
  linear_combination -h

/-- Companion alternating sum obtained by substituting `x ↦ -x` into `sum_Icc_lucas_second`
(`Finset.Icc c n` form, `z ≠ 0`, `c - 1 ≤ n`, `0 ≤ c ∨ x ≠ 0`). -/
theorem sum_Icc_lucas_neg_x_second (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hcn : c - 1 ≤ n)
    (hx : 0 ≤ c ∨ x ≠ 0) :
    ∑ k ∈ Finset.Icc c n,
        (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
          ((x * y + 2 * r) * lucasVZ y z (k + 1) - (y ^ 2 - 4 * z) * r * lucasUZ y z k) =
      (-1 : ℂ) ^ n * x ^ (n + 1) * y * lucasVZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ (n - c + 1) * x ^ c * y * lucasVZ y z c := by
  have hx' : 0 ≤ c ∨ -x ≠ 0 := hx.imp_right neg_ne_zero.mpr
  have h := sum_Icc_lucas_second (-x) y z r hz hcn hx'
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hlhs :
      ∑ k ∈ Finset.Icc c n,
          r ^ (n - k) * (-x) ^ k *
            ((y ^ 2 - 4 * z) * r * lucasUZ y z k + (-x * y - 2 * r) * lucasVZ y z (k + 1)) =
        -∑ k ∈ Finset.Icc c n,
          (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
            ((x * y + 2 * r) * lucasVZ y z (k + 1) - (y ^ 2 - 4 * z) * r * lucasUZ y z k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [neg_zpow_eq]
    ring
  rw [hlhs, neg_zpow_eq x (n + 1), neg_zpow_eq x c, zpow_add_one₀ hneg1 n] at h
  linear_combination -h

/-- Two-sided `Int.orientedSum` companion identity obtained by substituting `x ↦ -x` into
`orientedSum_lucas_first` (`z ≠ 0`, `x ≠ 0`, `r ≠ 0`, all `c, n : ℤ`). -/
theorem orientedSum_lucas_neg_x_first (x y z r : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
            ((x * y + 2 * r) * lucasUZ y z (k + 1) - r * lucasVZ y z k)) =
      (-1 : ℂ) ^ n * x ^ (n + 1) * y * lucasUZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ (n - c + 1) * x ^ c * y * lucasUZ y z c := by
  have h := orientedSum_lucas_first (-x) y z r hz (neg_ne_zero.mpr hx) hr c n
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hcongr :
      Int.orientedSum c n
          (fun k ↦ r ^ (n - k) * (-x) ^ k *
            (r * lucasVZ y z k + (-x * y - 2 * r) * lucasUZ y z (k + 1))) =
        -Int.orientedSum c n
          (fun k ↦
            (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
              ((x * y + 2 * r) * lucasUZ y z (k + 1) - r * lucasVZ y z k)) := by
    rw [← Int.orientedSum_neg]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [neg_zpow_eq]
    ring
  rw [hcongr, neg_zpow_eq x (n + 1), neg_zpow_eq x c, zpow_add_one₀ hneg1 n] at h
  linear_combination -h

/-- Two-sided `Int.orientedSum` companion identity obtained by substituting `x ↦ -x` into
`orientedSum_lucas_second` (`z ≠ 0`, `x ≠ 0`, `r ≠ 0`, all `c, n : ℤ`). -/
theorem orientedSum_lucas_neg_x_second (x y z r : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
            ((x * y + 2 * r) * lucasVZ y z (k + 1) - (y ^ 2 - 4 * z) * r * lucasUZ y z k)) =
      (-1 : ℂ) ^ n * x ^ (n + 1) * y * lucasVZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ (n - c + 1) * x ^ c * y * lucasVZ y z c := by
  have h := orientedSum_lucas_second (-x) y z r hz (neg_ne_zero.mpr hx) hr c n
  have hneg1 : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hcongr :
      Int.orientedSum c n
          (fun k ↦ r ^ (n - k) * (-x) ^ k *
            ((y ^ 2 - 4 * z) * r * lucasUZ y z k + (-x * y - 2 * r) * lucasVZ y z (k + 1))) =
        -Int.orientedSum c n
          (fun k ↦
            (-1 : ℂ) ^ k * r ^ (n - k) * x ^ k *
              ((x * y + 2 * r) * lucasVZ y z (k + 1) - (y ^ 2 - 4 * z) * r * lucasUZ y z k)) := by
    rw [← Int.orientedSum_neg]
    refine Int.orientedSum_congr fun k _ ↦ ?_
    rw [neg_zpow_eq]
    ring
  rw [hcongr, neg_zpow_eq x (n + 1), neg_zpow_eq x c, zpow_add_one₀ hneg1 n] at h
  linear_combination -h

/-! #### Alternating step identities and alternating generalized Lucas sums -/

/-- Shifted division-free alternating Lucas step identity
`r * v_k(y, z) + (x * y + 2 * r * z) * u_{k - 1}(y, z) =
  r * y * u_k(y, z) + x * y * u_{k - 1}(y, z)` over `ℂ` for `z ≠ 0` and all `k : ℤ`. -/
theorem lucas_alt_step_first_shifted (x y z r : ℂ) (hz : z ≠ 0) (k : ℤ) :
    r * lucasVZ y z k + (x * y + 2 * r * z) * lucasUZ y z (k - 1) =
      r * y * lucasUZ y z k + x * y * lucasUZ y z (k - 1) := by
  rw [lucasVZ_eq_mul_sub hz k]
  ring

/-- Division-free first alternating Lucas step identity
`r * v_{k + 1}(y, z) + (x * y + 2 * r * z) * u_k(y, z) = y * (r * u_{k + 1}(y, z) + x * u_k(y, z))`
over `ℂ` for `z ≠ 0` and all `k : ℤ`. -/
theorem lucas_alt_step_first (x y z r : ℂ) (hz : z ≠ 0) (k : ℤ) :
    r * lucasVZ y z (k + 1) + (x * y + 2 * r * z) * lucasUZ y z k =
      y * (r * lucasUZ y z (k + 1) + x * lucasUZ y z k) := by
  have h := lucas_alt_step_first_shifted x y z r hz (k + 1)
  rw [add_sub_cancel_right] at h
  linear_combination h

/-- Division-free second alternating Lucas step identity
`(y ^ 2 - 4 * z) * r * u_{k + 1}(y, z) + (x * y + 2 * r * z) * v_k(y, z) =
  y * (r * v_{k + 1}(y, z) + x * v_k(y, z))`
over `ℂ` for `z ≠ 0` and all `k : ℤ`. -/
theorem lucas_alt_step_second (x y z r : ℂ) (hz : z ≠ 0) (k : ℤ) :
    (y ^ 2 - 4 * z) * r * lucasUZ y z (k + 1) + (x * y + 2 * r * z) * lucasVZ y z k =
      y * (r * lucasVZ y z (k + 1) + x * lucasVZ y z k) := by
  have h1 := discriminant_mul_lucasUZ_eq_sub (p := y) hz (k + 1)
  have h2 := lucasVZ_add_two (p := y) hz k
  rw [add_sub_cancel_right, show k + 1 + 1 = k + 2 by ring] at h1
  linear_combination r * h1 + r * h2

/-- Weighted first alternating Lucas step identity over `ℂ` for `z ≠ 0` and `k ≤ n ∨ x ≠ 0`
(requiring no nonzero hypothesis on `r` since `u_0(y, z) = 0`). -/
theorem lucas_alt_step_zpow_first (x y z r : ℂ) (hz : z ≠ 0) (k n : ℤ) (hx : k ≤ n ∨ x ≠ 0) :
    x ^ (n - k) * r ^ k * (r * lucasVZ y z (k + 1) + (x * y + 2 * r * z) * lucasUZ y z k) =
      y * (r ^ (k + 1) * x ^ (n - k) * lucasUZ y z (k + 1) +
        r ^ k * x ^ (n - k + 1) * lucasUZ y z k) := by
  have hrmul := zpow_mul_lucasUZ_succ r y z k
  have hxstep : x ^ (n - k + 1) = x ^ (n - k) * x := by
    rcases hx with hkn | hx0
    · exact zpow_nonneg_succ x (by omega)
    · exact zpow_add_one₀ hx0 (n - k)
  rw [lucas_alt_step_first x y z r hz k, hxstep]
  linear_combination -y * x ^ (n - k) * hrmul

/-- Weighted second alternating Lucas step identity over `ℂ` for `z ≠ 0`, `k ≤ n ∨ x ≠ 0`, and
`0 ≤ k ∨ r ≠ 0`. -/
theorem lucas_alt_step_zpow_second (x y z r : ℂ) (hz : z ≠ 0) (k n : ℤ)
    (hx : k ≤ n ∨ x ≠ 0) (hr : 0 ≤ k ∨ r ≠ 0) :
    x ^ (n - k) * r ^ k *
        ((y ^ 2 - 4 * z) * r * lucasUZ y z (k + 1) + (x * y + 2 * r * z) * lucasVZ y z k) =
      y * (r ^ (k + 1) * x ^ (n - k) * lucasVZ y z (k + 1) +
        r ^ k * x ^ (n - k + 1) * lucasVZ y z k) := by
  have hxstep : x ^ (n - k + 1) = x ^ (n - k) * x := by
    rcases hx with hkn | hx0
    · exact zpow_nonneg_succ x (by omega)
    · exact zpow_add_one₀ hx0 (n - k)
  have hrstep : r ^ (k + 1) = r ^ k * r := by
    rcases hr with hk0 | hr0
    · exact zpow_nonneg_succ r hk0
    · exact zpow_add_one₀ hr0 k
  rw [lucas_alt_step_second x y z r hz k, hxstep, hrstep]
  ring

/-- **First alternating generalized Lucas summation identity (`Finset.Icc c n` form).** Over `ℂ`,
for all `x, y, z, r : ℂ` with `z ≠ 0` and all `c, n : ℤ` with `c - 1 ≤ n`,
`∑ k ∈ Finset.Icc c n, (-1) ^ k * x ^ (n - k) * r ^ k *
  (r * v_{k + 1}(y, z) + (x * y + 2 * r * z) * u_k(y, z)) =
  (-1) ^ n * y * r ^ (n + 1) * u_{n + 1}(y, z) +
    (-1) ^ c * r ^ c * y * x ^ (n - c + 1) * u_c(y, z)`. -/
theorem sum_Icc_alt_lucas_first (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
          (r * lucasVZ y z (k + 1) + (x * y + 2 * r * z) * lucasUZ y z k) =
      (-1 : ℂ) ^ n * y * r ^ (n + 1) * lucasUZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ c * y * x ^ (n - c + 1) * lucasUZ y z c := by
  let g : ℤ → ℂ := fun k ↦ r ^ k * y * x ^ (n - k + 1) * lucasUZ y z k
  have hcongr : ∀ k ∈ Finset.Icc c n,
      (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
          (r * lucasVZ y z (k + 1) + (x * y + 2 * r * z) * lucasUZ y z k) =
        (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hstep := lucas_alt_step_zpow_first x y z r hz k n (Or.inl hkn)
    dsimp only [g]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [i1]
    linear_combination (-1 : ℂ) ^ k * hstep
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_neg_one_zpow_mul_succ_add hcn g]
  dsimp only [g]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, mul_one]
  ring

/-- **Second alternating generalized Lucas summation identity (`Finset.Icc c n` form).** Over `ℂ`,
for `z ≠ 0`, `c - 1 ≤ n`, and `0 ≤ c ∨ r ≠ 0`,
`∑ k ∈ Finset.Icc c n, (-1) ^ k * x ^ (n - k) * r ^ k *
  ((y ^ 2 - 4 * z) * r * u_{k + 1}(y, z) + (x * y + 2 * r * z) * v_k(y, z)) =
  (-1) ^ n * y * r ^ (n + 1) * v_{n + 1}(y, z) +
    (-1) ^ c * r ^ c * y * x ^ (n - c + 1) * v_c(y, z)`. -/
theorem sum_Icc_alt_lucas_second (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hcn : c - 1 ≤ n)
    (hr : 0 ≤ c ∨ r ≠ 0) :
    ∑ k ∈ Finset.Icc c n,
        (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z (k + 1) + (x * y + 2 * r * z) * lucasVZ y z k) =
      (-1 : ℂ) ^ n * y * r ^ (n + 1) * lucasVZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ c * y * x ^ (n - c + 1) * lucasVZ y z c := by
  let g : ℤ → ℂ := fun k ↦ r ^ k * y * x ^ (n - k + 1) * lucasVZ y z k
  have hcongr : ∀ k ∈ Finset.Icc c n,
      (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z (k + 1) + (x * y + 2 * r * z) * lucasVZ y z k) =
        (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k hk
    have hck : c ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hrk : 0 ≤ k ∨ r ≠ 0 := hr.imp_left (fun hc0 ↦ hc0.trans hck)
    have hstep := lucas_alt_step_zpow_second x y z r hz k n (Or.inl hkn) hrk
    dsimp only [g]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [i1]
    linear_combination (-1 : ℂ) ^ k * hstep
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_neg_one_zpow_mul_succ_add hcn g]
  dsimp only [g]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, mul_one]
  ring

/-- Non-negative lower-endpoint specialization of `sum_Icc_alt_lucas_second` for `0 ≤ c` and
`c - 1 ≤ n`, requiring neither `x ≠ 0` nor `r ≠ 0`. -/
theorem sum_Icc_alt_lucas_second_of_nonneg (x y z r : ℂ) (hz : z ≠ 0) {c n : ℤ} (hc : 0 ≤ c)
    (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z (k + 1) + (x * y + 2 * r * z) * lucasVZ y z k) =
      (-1 : ℂ) ^ n * y * r ^ (n + 1) * lucasVZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ c * y * x ^ (n - c + 1) * lucasVZ y z c :=
  sum_Icc_alt_lucas_second x y z r hz hcn (Or.inl hc)

/-- **First alternating generalized Lucas summation identity (two-sided `Int.orientedSum` form).**
Over `ℂ`, for `z ≠ 0`, `x ≠ 0`, `r ≠ 0`, and all `c, n : ℤ`. -/
theorem orientedSum_alt_lucas_first (x y z r : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
            (r * lucasVZ y z (k + 1) + (x * y + 2 * r * z) * lucasUZ y z k)) =
      (-1 : ℂ) ^ n * y * r ^ (n + 1) * lucasUZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ c * y * x ^ (n - c + 1) * lucasUZ y z c := by
  let g : ℤ → ℂ := fun k ↦ r ^ k * y * x ^ (n - k + 1) * lucasUZ y z k
  have hcongr : ∀ k ∈ Finset.Icc (min c (n + 1)) (max n (c - 1)),
      (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
          (r * lucasVZ y z (k + 1) + (x * y + 2 * r * z) * lucasUZ y z k) =
        (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k _
    dsimp only [g]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [lucas_alt_step_first x y z r hz k, i1, zpow_add_one₀ hr k, zpow_add_one₀ hx (n - k)]
    ring
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_neg_one_zpow_mul_succ_add c n g]
  dsimp only [g]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, mul_one]
  ring

/-- **Second alternating generalized Lucas summation identity (two-sided `Int.orientedSum` form).**
Over `ℂ`, for `z ≠ 0`, `x ≠ 0`, `r ≠ 0`, and all `c, n : ℤ`. -/
theorem orientedSum_alt_lucas_second (x y z r : ℂ) (hz : z ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
            ((y ^ 2 - 4 * z) * r * lucasUZ y z (k + 1) + (x * y + 2 * r * z) * lucasVZ y z k)) =
      (-1 : ℂ) ^ n * y * r ^ (n + 1) * lucasVZ y z (n + 1) +
        (-1 : ℂ) ^ c * r ^ c * y * x ^ (n - c + 1) * lucasVZ y z c := by
  let g : ℤ → ℂ := fun k ↦ r ^ k * y * x ^ (n - k + 1) * lucasVZ y z k
  have hcongr : ∀ k ∈ Finset.Icc (min c (n + 1)) (max n (c - 1)),
      (-1 : ℂ) ^ k * x ^ (n - k) * r ^ k *
          ((y ^ 2 - 4 * z) * r * lucasUZ y z (k + 1) + (x * y + 2 * r * z) * lucasVZ y z k) =
        (-1 : ℂ) ^ k * (g (k + 1) + g k) := by
    intro k _
    have hstep := lucas_alt_step_zpow_second x y z r hz k n (Or.inr hx) (Or.inr hr)
    dsimp only [g]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [i1]
    linear_combination (-1 : ℂ) ^ k * hstep
  rw [Int.orientedSum_congr hcongr, Int.orientedSum_neg_one_zpow_mul_succ_add c n g]
  dsimp only [g]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, mul_one]
  ring

/-! ### Section 5: Jacobsthal and Jacobsthal–Lucas summation identities -/

/-- Closed-interval first Jacobsthal–Lucas summation identity (`y = 1, z = -2`) over `ℂ` for all
`x, r : ℂ` and `c - 1 ≤ n`. -/
theorem sum_Icc_jacobsthal_first (x r : ℂ) {c n : ℤ} (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          (r * lucasVZ 1 (-2) k + (x - 2 * r) * lucasUZ 1 (-2) (k + 1)) =
      x ^ (n + 1) * lucasUZ 1 (-2) (n + 1) -
        r ^ (n - c + 1) * x ^ c * lucasUZ 1 (-2) c := by
  have hz : (-2 : ℂ) ≠ 0 := by norm_num
  have h := sum_Icc_lucas_first x 1 (-2) r hz hcn
  simpa only [mul_one] using h

/-- Closed-interval second Jacobsthal–Lucas summation identity (`y = 1, z = -2`, discriminant `9`)
over `ℂ` for `c - 1 ≤ n` and `0 ≤ c ∨ x ≠ 0`. -/
theorem sum_Icc_jacobsthal_second (x r : ℂ) {c n : ℤ} (hcn : c - 1 ≤ n) (hx : 0 ≤ c ∨ x ≠ 0) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          (9 * r * lucasUZ 1 (-2) k + (x - 2 * r) * lucasVZ 1 (-2) (k + 1)) =
      x ^ (n + 1) * lucasVZ 1 (-2) (n + 1) -
        r ^ (n - c + 1) * x ^ c * lucasVZ 1 (-2) c := by
  have hz : (-2 : ℂ) ≠ 0 := by norm_num
  have h := sum_Icc_lucas_second x 1 (-2) r hz hcn hx
  have hdisc : (1 : ℂ) ^ 2 - 4 * (-2) = 9 := by norm_num
  rw [hdisc] at h
  simpa only [mul_one] using h

/-- Two-sided `Int.orientedSum` first Jacobsthal–Lucas summation identity over `ℂ` for `x ≠ 0`,
`r ≠ 0`, and all `c, n : ℤ`. -/
theorem orientedSum_jacobsthal_first (x r : ℂ) (hx : x ≠ 0) (hr : r ≠ 0) (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          r ^ (n - k) * x ^ k *
            (r * lucasVZ 1 (-2) k + (x - 2 * r) * lucasUZ 1 (-2) (k + 1))) =
      x ^ (n + 1) * lucasUZ 1 (-2) (n + 1) -
        r ^ (n - c + 1) * x ^ c * lucasUZ 1 (-2) c := by
  have hz : (-2 : ℂ) ≠ 0 := by norm_num
  have h := orientedSum_lucas_first x 1 (-2) r hz hx hr c n
  simpa only [mul_one] using h

/-- Two-sided `Int.orientedSum` second Jacobsthal–Lucas summation identity over `ℂ` for `x ≠ 0`,
`r ≠ 0`, and all `c, n : ℤ`. -/
theorem orientedSum_jacobsthal_second (x r : ℂ) (hx : x ≠ 0) (hr : r ≠ 0) (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          r ^ (n - k) * x ^ k *
            (9 * r * lucasUZ 1 (-2) k + (x - 2 * r) * lucasVZ 1 (-2) (k + 1))) =
      x ^ (n + 1) * lucasVZ 1 (-2) (n + 1) -
        r ^ (n - c + 1) * x ^ c * lucasVZ 1 (-2) c := by
  have hz : (-2 : ℂ) ≠ 0 := by norm_num
  have h := orientedSum_lucas_second x 1 (-2) r hz hx hr c n
  have hdisc : (1 : ℂ) ^ 2 - 4 * (-2) = 9 := by norm_num
  rw [hdisc] at h
  simpa only [mul_one] using h

/-- `ℕ`-indexed first Jacobsthal–Lucas summation identity directly on `Nat.jacobsthal` and
`Nat.jacobsthalLucas` for `c ≤ n + 1` over `ℂ`. -/
theorem sum_Icc_nat_jacobsthal_first (x r : ℂ) {c n : ℕ} (hcn : c ≤ n + 1) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          (r * (Nat.jacobsthalLucas k : ℂ) + (x - 2 * r) * (Nat.jacobsthal (k + 1) : ℂ)) =
      x ^ (n + 1) * (Nat.jacobsthal (n + 1) : ℂ) -
        r ^ (n + 1 - c) * x ^ c * (Nat.jacobsthal c : ℂ) := by
  rw [sum_Icc_nat_eq_sum_Icc_int c n _
    (fun j ↦ r ^ ((n : ℤ) - j) * x ^ j *
      (r * lucasVZ 1 (-2) j + (x - 2 * r) * lucasUZ 1 (-2) (j + 1)))
    (fun k _ hkn ↦ by
      rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, zpow_natCast, lucasVZ_natCast, lucasUZ_natCast,
        ← Nat.cast_jacobsthalLucas_eq_lucasV, ← Nat.cast_jacobsthal_eq_lucasU]),
    sum_Icc_jacobsthal_first x r (c := (c : ℤ)) (n := (n : ℤ)) (by omega),
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    show (n : ℤ) - (c : ℤ) + 1 = ((n + 1 - c : ℕ) : ℤ) by omega,
    zpow_natCast, zpow_natCast, zpow_natCast, lucasUZ_natCast, lucasUZ_natCast,
    ← Nat.cast_jacobsthal_eq_lucasU, ← Nat.cast_jacobsthal_eq_lucasU]

/-- `ℕ`-indexed second Jacobsthal–Lucas summation identity directly on `Nat.jacobsthal` and
`Nat.jacobsthalLucas` for `c ≤ n + 1` over `ℂ`. -/
theorem sum_Icc_nat_jacobsthal_second (x r : ℂ) {c n : ℕ} (hcn : c ≤ n + 1) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          (9 * r * (Nat.jacobsthal k : ℂ) + (x - 2 * r) * (Nat.jacobsthalLucas (k + 1) : ℂ)) =
      x ^ (n + 1) * (Nat.jacobsthalLucas (n + 1) : ℂ) -
        r ^ (n + 1 - c) * x ^ c * (Nat.jacobsthalLucas c : ℂ) := by
  rw [sum_Icc_nat_eq_sum_Icc_int c n _
    (fun j ↦ r ^ ((n : ℤ) - j) * x ^ j *
      (9 * r * lucasUZ 1 (-2) j + (x - 2 * r) * lucasVZ 1 (-2) (j + 1)))
    (fun k _ hkn ↦ by
      rw [show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, zpow_natCast, lucasUZ_natCast, lucasVZ_natCast,
        ← Nat.cast_jacobsthal_eq_lucasU, ← Nat.cast_jacobsthalLucas_eq_lucasV]),
    sum_Icc_jacobsthal_second x r (c := (c : ℤ)) (n := (n : ℤ)) (by omega)
      (Or.inl (Nat.cast_nonneg c)),
    show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
    show (n : ℤ) - (c : ℤ) + 1 = ((n + 1 - c : ℕ) : ℤ) by omega,
    zpow_natCast, zpow_natCast, zpow_natCast, lucasVZ_natCast, lucasVZ_natCast,
    ← Nat.cast_jacobsthalLucas_eq_lucasV, ← Nat.cast_jacobsthalLucas_eq_lucasV]

/-! ### Non-degenerate complex intended-domain witnesses -/

private lemma two_add_I_ne_zero : (2 : ℂ) + Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private lemma one_sub_I_ne_zero : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private lemma two_add_I_zpow_neg_one :
    ((2 : ℂ) + Complex.I) ^ (-1 : ℤ) = (2 - Complex.I) / 5 := by
  rw [zpow_neg_one, eq_div_iff (by norm_num : (5 : ℂ) ≠ 0)]
  calc
    ((2 : ℂ) + Complex.I)⁻¹ * 5
      = ((2 : ℂ) + Complex.I)⁻¹ * (((2 : ℂ) + Complex.I) * (2 - Complex.I)) := by
        congr 1
        calc
          (5 : ℂ) = 4 - (-1) := by norm_num
          _ = 4 - Complex.I ^ 2 := by rw [Complex.I_sq]
          _ = ((2 : ℂ) + Complex.I) * (2 - Complex.I) := by ring
    _ = 2 - Complex.I := by
        rw [← mul_assoc, inv_mul_cancel₀ two_add_I_ne_zero, one_mul]

/-- Non-degenerate complex witness for `orientedSum_lucas_first` and `orientedSum_jacobsthal_first`
at `x = 2 + I`, `y = 1`, `z = -2`, `r = 1 - I`, `c = -1`, `n = 2` (spanning negative, zero, and
positive indices), evaluating explicitly to `(34 / 5) + (163 / 5) * I` in `ℂ`. -/
theorem orientedSum_jacobsthal_first_witness :
    Int.orientedSum (-1) 2
        (fun k ↦
          (1 - Complex.I) ^ (2 - k) * (2 + Complex.I) ^ k *
            ((1 - Complex.I) * lucasVZ 1 (-2) k +
              ((2 + Complex.I) - 2 * (1 - Complex.I)) * lucasUZ 1 (-2) (k + 1))) =
      (34 / 5 : ℂ) + (163 / 5 : ℂ) * Complex.I := by
  rw [orientedSum_jacobsthal_first (2 + Complex.I) (1 - Complex.I)
    two_add_I_ne_zero one_sub_I_ne_zero (-1) 2]
  have hU3 : lucasUZ (1 : ℂ) (-2) (2 + 1) = 3 := by
    rw [show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by norm_num, lucasUZ_natCast,
      ← Nat.cast_jacobsthal_eq_lucasU, Nat.jacobsthal_three]
    norm_num
  have hUm1 : lucasUZ (1 : ℂ) (-2) (-1) = 1 / 2 := by
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, lucasUZ_neg_natCast]
    norm_num
  rw [hU3, hUm1, two_add_I_zpow_neg_one]
  apply Complex.ext <;> norm_num [zpow_ofNat, pow_succ, pow_two]

/-- Non-degenerate complex witness for `orientedSum_alt_lucas_first` at `x = 2 + I`, `y = 1`,
`z = -2`, `r = 1 - I`, `c = 1`, `n = -2` (reversed orientation `n < c - 1`). -/
theorem orientedSum_alt_lucas_first_reversed_witness :
    Int.orientedSum 1 (-2)
        (fun k ↦
          (-1 : ℂ) ^ k * (2 + Complex.I) ^ (-2 - k) * (1 - Complex.I) ^ k *
            ((1 - Complex.I) * lucasVZ 1 (-2) (k + 1) +
              ((2 + Complex.I) * 1 + 2 * (1 - Complex.I) * (-2)) * lucasUZ 1 (-2) k)) =
      (-1 : ℂ) ^ (-2 : ℤ) * 1 * (1 - Complex.I) ^ (-2 + 1 : ℤ) * lucasUZ 1 (-2) (-2 + 1) +
        (-1 : ℂ) ^ (1 : ℤ) * (1 - Complex.I) ^ (1 : ℤ) * 1 *
          (2 + Complex.I) ^ (-2 - 1 + 1 : ℤ) * lucasUZ 1 (-2) 1 :=
  orientedSum_alt_lucas_first (2 + Complex.I) 1 (-2) (1 - Complex.I)
    (by norm_num) two_add_I_ne_zero one_sub_I_ne_zero 1 (-2)

/-- Non-degenerate complex witness for `edgar_sum_range` and `dpl_sum_range` at `x = 2 + I`,
`n = 2`. -/
theorem edgar_dpl_sum_range_witness :
    ∑ k ∈ Finset.range 3,
        (2 + Complex.I) ^ k * ((Nat.lucas k : ℂ) + (2 + Complex.I - 2) * (Nat.fib (k + 1) : ℂ)) =
      4 + 22 * Complex.I ∧
    ∑ k ∈ Finset.range 3,
        (-1 : ℂ) ^ k * (2 + Complex.I) ^ (2 - k) *
          ((Nat.lucas (k + 1) : ℂ) + (2 + Complex.I - 2) * (Nat.fib k : ℂ)) =
      2 := by
  rw [edgar_sum_range (2 + Complex.I) 2, dpl_sum_range (2 + Complex.I) 2]
  have hfib : Nat.fib 3 = 2 := by decide
  rw [hfib]
  constructor <;> (apply Complex.ext <;> norm_num [pow_succ, pow_two])

end Papers.arxiv_2212_06761
