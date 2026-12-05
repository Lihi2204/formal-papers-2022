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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Chebyshev Polynomial Summation Identities (`arXiv:2212.06761v2`, Section 4)

This module formalizes Section 4 (*Extension to Chebyshev polynomials*) of Kunle Adegoke,
Robert Frontczak, and Taras Goy, *"Some notes on a Fibonacci–Lucas identity"*
(`arXiv:2212.06761v2`), directly on Mathlib's canonical two-sided Chebyshev polynomial families
`Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U`.

All proofs are carried out unconditionally under standard Lean axioms. Both closed-interval
(`Finset.Icc` and `Finset.range`) and arbitrary-order two-sided (`Int.orientedSum`) formulations
are established, together with polynomial-ring generalizations over arbitrary commutative rings,
the explicit correspondence with the two-sided Lucas sequences `LinearRecurrence.lucasUZ` and
`LinearRecurrence.lucasVZ`, the half-angle complex evaluation lemma, and
its alternating even-subscript corollary over `Finset.Icc 0 n`.

## Main declarations

* `Papers.arxiv_2212_06761.eval_T_neg`, `Papers.arxiv_2212_06761.eval_U_neg`,
  `Papers.arxiv_2212_06761.eval_U_neg_three`, `Papers.arxiv_2212_06761.eval_T_eq`,
  `Papers.arxiv_2212_06761.eval_U_eq`: negative-subscript reflection, explicit `U_{-3}(y) = -2y`
  value, and two-sided evaluation recurrences for `T` and `U` over any commutative ring.
* `Papers.arxiv_2212_06761.two_mul_eval_T_eq_sub`,
  `Papers.arxiv_2212_06761.two_mul_sq_sub_one_mul_eval_U_eq_sub`,
  `Papers.arxiv_2212_06761.chebyshev_step_first`,
  `Papers.arxiv_2212_06761.chebyshev_step_second`: coupled difference and step identities over
  any commutative ring.
* `Papers.arxiv_2212_06761.cheb_id1`, `Papers.arxiv_2212_06761.cheb_id2`: two-sided
  rational-power telescoping step identities over `ℂ`.
* `Papers.arxiv_2212_06761.sum_Icc_nat_chebyshev_first`,
  `Papers.arxiv_2212_06761.sum_Icc_nat_chebyshev_second`,
  `Papers.arxiv_2212_06761.sum_Icc_chebyshev_first`,
  `Papers.arxiv_2212_06761.sum_Icc_chebyshev_second`,
  `Papers.arxiv_2212_06761.orientedSum_chebyshev_first`,
  `Papers.arxiv_2212_06761.orientedSum_chebyshev_second`: main weighted Chebyshev summation
  identities (, lower index `j` in the paper) on `ℕ`-intervals over
  commutative rings, `ℤ`-intervals `Finset.Icc c n` (`c - 1 ≤ n`) over `ℂ`, and arbitrary
  two-sided integer endpoints via `Int.orientedSum` over `ℂ`.
* `Papers.arxiv_2212_06761.sum_Icc_zero_chebyshev_first`,
  `Papers.arxiv_2212_06761.sum_Icc_zero_chebyshev_second`,
  `Papers.arxiv_2212_06761.orientedSum_zero_chebyshev_first`,
  `Papers.arxiv_2212_06761.orientedSum_zero_chebyshev_second`,
  `Papers.arxiv_2212_06761.sum_range_chebyshev_first`,
  `Papers.arxiv_2212_06761.sum_range_chebyshev_second`: specializations at `r = 1, j = 0` (`c = 0`
  in Lean).
* `Papers.arxiv_2212_06761.eval_U_sq_add_two_div_two`,
  `Papers.arxiv_2212_06761.eval_T_sq_add_two_div_two`: complex evaluation identities for
  `U_n((x ^ 2 + 2) / 2)` and `T_n((x ^ 2 + 2) / 2)`.
* `Papers.arxiv_2212_06761.sum_Icc_alt_chebyshev_even_first`,
  `Papers.arxiv_2212_06761.sum_Icc_alt_chebyshev_even_second`: alternating even-subscript
  Chebyshev summation corollary over `Finset.Icc 0 n` for all `x, y : ℂ` and `n : ℕ`.
* `Papers.arxiv_2212_06761.eval_U_eq_lucasUZ`,
  `Papers.arxiv_2212_06761.two_mul_eval_T_eq_lucasVZ`: bridge between two-sided Chebyshev
  evaluations and `LinearRecurrence.lucasUZ` / `LinearRecurrence.lucasVZ` at `(2 * y, 1)`.

## Source correspondence

* `main.tex`, Section 4 (lines 461–548):
  * Negative-subscript and proof recurrence identities, lines 464–507 and line 544
    (`Papers.arxiv_2212_06761.eval_T_neg`, `Papers.arxiv_2212_06761.eval_U_neg`,
    `Papers.arxiv_2212_06761.eval_U_neg_three`, `Papers.arxiv_2212_06761.eval_T_eq`,
    `Papers.arxiv_2212_06761.eval_U_eq`,
    `Papers.arxiv_2212_06761.two_mul_eval_T_eq_sub`,
    `Papers.arxiv_2212_06761.two_mul_sq_sub_one_mul_eval_U_eq_sub`,
    `Papers.arxiv_2212_06761.chebyshev_step_first`,
    `Papers.arxiv_2212_06761.chebyshev_step_second`)
  *  and , lines 472–481
    (`Papers.arxiv_2212_06761.cheb_id1`, `Papers.arxiv_2212_06761.cheb_id2`)
  * Main Chebyshev summation theorem (, lower index `j`), lines 509–526
    (`Papers.arxiv_2212_06761.sum_Icc_nat_chebyshev_first`,
    `Papers.arxiv_2212_06761.sum_Icc_nat_chebyshev_second`,
    `Papers.arxiv_2212_06761.sum_Icc_chebyshev_first`,
    `Papers.arxiv_2212_06761.sum_Icc_chebyshev_second`,
    `Papers.arxiv_2212_06761.sum_Icc_chebyshev_second_of_nonneg`,
    `Papers.arxiv_2212_06761.orientedSum_chebyshev_first`,
    `Papers.arxiv_2212_06761.orientedSum_chebyshev_second`)
  * Specializations at `r = 1, j = 0`, lines 515–522
    (`Papers.arxiv_2212_06761.sum_Icc_zero_chebyshev_first`,
    `Papers.arxiv_2212_06761.sum_Icc_zero_chebyshev_second`,
    `Papers.arxiv_2212_06761.orientedSum_zero_chebyshev_first`,
    `Papers.arxiv_2212_06761.orientedSum_zero_chebyshev_second`,
    `Papers.arxiv_2212_06761.sum_range_chebyshev_first`,
    `Papers.arxiv_2212_06761.sum_range_chebyshev_second`)
  * Lemma , lines 527–536
    (`Papers.arxiv_2212_06761.eval_U_sq_add_two_div_two`,
    `Papers.arxiv_2212_06761.eval_T_sq_add_two_div_two`)
  * Corollary (even-subscript alternating Chebyshev sums), lines 537–548
    (`Papers.arxiv_2212_06761.sum_Icc_alt_chebyshev_even_first`,
    `Papers.arxiv_2212_06761.sum_Icc_alt_chebyshev_even_second`)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_06761

open Polynomial.Chebyshev

/-! ### Negative-subscript, coupled difference, and polynomial summation identities -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Even negative-index symmetry `(T R (-n)).eval y = (T R n).eval y` for Chebyshev polynomials of
the first kind over any commutative ring `R`. -/
theorem eval_T_neg (y : R) (n : ℤ) :
    (T R (-n)).eval y = (T R n).eval y := by
  rw [T_neg]

/-- Negative-subscript recurrence `(U R (-n)).eval y = 2 * y * (U R (-(n - 1))).eval y -
(U R (-(n - 2))).eval y` for Chebyshev polynomials of the second kind over any commutative ring
`R`. -/
theorem eval_U_neg (y : R) (n : ℤ) :
    (U R (-n)).eval y = 2 * y * (U R (-(n - 1))).eval y - (U R (-(n - 2))).eval y := by
  have h := congrArg (Polynomial.eval y) (U_sub_two R (-n + 2))
  have i0 : -n + 2 - 2 = -n := by ring
  have i1 : -n + 2 - 1 = -(n - 1) := by ring
  have i2 : -n + 2 = -(n - 2) := by ring
  rw [i0, i1, i2] at h
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] using h

/-- Explicit evaluation `(U R (-3)).eval y = -(2 * y)` for all `y` over any commutative ring
`R`, matching the Section 4 corollary note `U_{-3}(y) = -2y`. -/
theorem eval_U_neg_three (y : R) : (U R (-3)).eval y = -(2 * y) := by
  have h := eval_U_neg y 3
  have i1 : -((3 : ℤ) - 1) = -2 := by ring
  have i2 : -((3 : ℤ) - 2) = -1 := by ring
  rw [i1, i2, U_neg_two, U_neg_one] at h
  simp only [Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_zero, sub_zero, mul_neg,
    mul_one] at h
  exact h

/-- Two-sided second-order recurrence `(T R k).eval y = 2 * y * (T R (k - 1)).eval y -
(T R (k - 2)).eval y` for all `k : ℤ` over any commutative ring `R`. -/
theorem eval_T_eq (y : R) (k : ℤ) :
    (T R k).eval y = 2 * y * (T R (k - 1)).eval y - (T R (k - 2)).eval y := by
  have h := congrArg (Polynomial.eval y) (T_eq R k)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] using h

/-- Two-sided second-order recurrence `(U R k).eval y = 2 * y * (U R (k - 1)).eval y -
(U R (k - 2)).eval y` for all `k : ℤ` over any commutative ring `R`. -/
theorem eval_U_eq (y : R) (k : ℤ) :
    (U R k).eval y = 2 * y * (U R (k - 1)).eval y - (U R (k - 2)).eval y := by
  have h := congrArg (Polynomial.eval y) (U_eq R k)
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] using h

/-- Coupled Chebyshev relation `2 * T_k(y) = U_k(y) - U_{k - 2}(y)` for all `k : ℤ` over any
commutative ring `R`. -/
theorem two_mul_eval_T_eq_sub (y : R) (k : ℤ) :
    2 * (T R k).eval y = (U R k).eval y - (U R (k - 2)).eval y := by
  have h := congrArg (Polynomial.eval y) (two_mul_T_eq_U_sub_U R (k - 2))
  rw [sub_add_cancel] at h
  simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub] using h

/-- Coupled Chebyshev discriminant relation `2 * (y ^ 2 - 1) * U_{k - 2}(y) = T_k(y) - T_{k - 2}(y)`
for all `k : ℤ` over any commutative ring `R`. -/
theorem two_mul_sq_sub_one_mul_eval_U_eq_sub (y : R) (k : ℤ) :
    2 * (y ^ 2 - 1) * (U R (k - 2)).eval y = (T R k).eval y - (T R (k - 2)).eval y := by
  have hpoly : 2 * (Polynomial.X ^ 2 - 1) * U R (k - 2) = T R k - T R (k - 2) := by
    have h1 := one_sub_X_sq_mul_U_eq_pol_in_T R (k - 2)
    have h2 := T_eq R k
    have i1 : k - 2 + 1 = k - 1 := by ring
    have i2 : k - 2 + 2 = k := by ring
    rw [i1, i2] at h1
    linear_combination -2 * h1 + h2
  have heval := congrArg (Polynomial.eval y) hpoly
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X] using heval

/-- Division-free first Chebyshev telescoping step
`r * T_k(y) + (x * y - r) * U_k(y) = y * (x * U_k(y) - r * U_{k - 1}(y))` for all `k : ℤ` over any
commutative ring `R`. -/
theorem chebyshev_step_first (x y r : R) (k : ℤ) :
    r * (T R k).eval y + (x * y - r) * (U R k).eval y =
      y * (x * (U R k).eval y - r * (U R (k - 1)).eval y) := by
  have hT := congrArg (Polynomial.eval y) (T_eq_U_sub_X_mul_U R k)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hT
  rw [hT]
  ring

/-- Division-free second Chebyshev telescoping step
`(y ^ 2 - 1) * r * U_{k - 2}(y) + (x * y - r) * T_k(y) = y * (x * T_k(y) - r * T_{k - 1}(y))`
for all `k : ℤ` over any commutative ring `R`. -/
theorem chebyshev_step_second (x y r : R) (k : ℤ) :
    (y ^ 2 - 1) * r * (U R (k - 2)).eval y + (x * y - r) * (T R k).eval y =
      y * (x * (T R k).eval y - r * (T R (k - 1)).eval y) := by
  have hU := congrArg (Polynomial.eval y) (one_sub_X_sq_mul_U_eq_pol_in_T R (k - 2))
  have i1 : k - 2 + 1 = k - 1 := by ring
  have i2 : k - 2 + 2 = k := by ring
  rw [i1, i2] at hU
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X] at hU
  linear_combination -r * hU

private lemma sum_Icc_nat_succ_sub {c n : ℕ} (hcn : c ≤ n + 1) (F : ℕ → R) :
    ∑ k ∈ Finset.Icc c n, (F (k + 1) - F k) = F (n + 1) - F c := by
  let G : ℤ → R := fun j ↦ if 0 ≤ j then F j.natAbs else 0
  have hbij : ∑ k ∈ Finset.Icc c n, (F (k + 1) - F k) =
      ∑ j ∈ Finset.Icc (c : ℤ) (n : ℤ), (G (j + 1) - G j) := by
    refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a _ b _ hab
      exact Int.ofNat.inj hab
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j.natAbs, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro k _
      have hpos1 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
      have hpos0 : (0 : ℤ) ≤ (k : ℤ) := by omega
      have hnat1 : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      have hnat0 : (k : ℤ).natAbs = k := Int.natAbs_natCast k
      simp only [G, hpos1, hpos0, ↓reduceIte, hnat1, hnat0]
  rw [hbij, Finset.sum_Icc_succ_sub (by omega)]
  have hpos_top : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
  have hnat_top : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have hpos_bot : (0 : ℤ) ≤ (c : ℤ) := by omega
  simp only [G, hpos_top, hpos_bot, ↓reduceIte, hnat_top, Int.natAbs_natCast]

/-- Non-negative interval first Chebyshev summation identity over an arbitrary commutative ring `R`
for `c ≤ n + 1`. -/
theorem sum_Icc_nat_chebyshev_first (x y r : R) {c n : ℕ} (hcn : c ≤ n + 1) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k * (r * (T R k).eval y + (x * y - r) * (U R k).eval y) =
      x ^ (n + 1) * y * (U R n).eval y -
        r ^ (n + 1 - c) * x ^ c * y * (U R ((c : ℤ) - 1)).eval y := by
  let F : ℕ → R := fun k ↦ r ^ (n + 1 - k) * x ^ k * y * (U R ((k : ℤ) - 1)).eval y
  have hcongr : ∀ k ∈ Finset.Icc c n,
      r ^ (n - k) * x ^ k * (r * (T R k).eval y + (x * y - r) * (U R k).eval y) =
        F (k + 1) - F k := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsub1 : n + 1 - (k + 1) = n - k := by omega
    have hsub0 : n + 1 - k = (n - k) + 1 := by omega
    have hkcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    dsimp only [F]
    rw [chebyshev_step_first, hsub1, hsub0, hkcast, pow_succ, pow_succ]
    ring
  rw [Finset.sum_congr rfl hcongr, sum_Icc_nat_succ_sub hcn F]
  dsimp only [F]
  have hcast_top : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [Nat.sub_self, pow_zero, one_mul, hcast_top]

/-- Non-negative interval second Chebyshev summation identity over an arbitrary commutative ring `R`
for `c ≤ n + 1`. -/
theorem sum_Icc_nat_chebyshev_second (x y r : R) {c n : ℕ} (hcn : c ≤ n + 1) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          ((y ^ 2 - 1) * r * (U R ((k : ℤ) - 2)).eval y + (x * y - r) * (T R k).eval y) =
      x ^ (n + 1) * y * (T R n).eval y -
        r ^ (n + 1 - c) * x ^ c * y * (T R ((c : ℤ) - 1)).eval y := by
  let F : ℕ → R := fun k ↦ r ^ (n + 1 - k) * x ^ k * y * (T R ((k : ℤ) - 1)).eval y
  have hcongr : ∀ k ∈ Finset.Icc c n,
      r ^ (n - k) * x ^ k *
          ((y ^ 2 - 1) * r * (U R ((k : ℤ) - 2)).eval y + (x * y - r) * (T R k).eval y) =
        F (k + 1) - F k := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hsub1 : n + 1 - (k + 1) = n - k := by omega
    have hsub0 : n + 1 - k = (n - k) + 1 := by omega
    have hkcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    dsimp only [F]
    rw [chebyshev_step_second, hsub1, hsub0, hkcast, pow_succ, pow_succ]
    ring
  rw [Finset.sum_congr rfl hcongr, sum_Icc_nat_succ_sub hcn F]
  dsimp only [F]
  have hcast_top : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [Nat.sub_self, pow_zero, one_mul, hcast_top]

/-- Polynomial specialization of the first Chebyshev sum at `r = 1, c = 0` over `Finset.range` in
any commutative ring `R`. -/
theorem sum_range_chebyshev_first (x y : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * ((T R k).eval y + (x * y - 1) * (U R k).eval y) =
      x ^ (n + 1) * y * (U R n).eval y := by
  have h := sum_Icc_nat_chebyshev_first x y 1 (c := 0) (n := n) (Nat.zero_le (n + 1))
  rw [← Nat.range_succ_eq_Icc_zero] at h
  simpa [U_neg_one] using h

/-- Polynomial specialization of the second Chebyshev sum at `r = 1, c = 0` over `Finset.range` in
any commutative ring `R`. -/
theorem sum_range_chebyshev_second (x y : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * ((y ^ 2 - 1) * (U R ((k : ℤ) - 2)).eval y + (x * y - 1) * (T R k).eval y) =
      x ^ (n + 1) * y * (T R n).eval y - y ^ 2 := by
  have h := sum_Icc_nat_chebyshev_second x y 1 (c := 0) (n := n) (Nat.zero_le (n + 1))
  rw [← Nat.range_succ_eq_Icc_zero] at h
  have hTm1 : (T R (-1)).eval y = y := by rw [T_neg_one, Polynomial.eval_X]
  simpa [hTm1, sq] using h

end CommRing

/-! ### Connection to two-sided Lucas sequences over a field -/

section Field

variable {K : Type*} [Field K]

/-- Over any field `K`, the two-sided Chebyshev polynomial `U_k(y)` coincides with the shifted
two-sided Lucas sequence `LinearRecurrence.lucasUZ (2 * y) 1 (k + 1)` for all `k : ℤ`. -/
theorem eval_U_eq_lucasUZ (y : K) (k : ℤ) :
    (U K k).eval y = LinearRecurrence.lucasUZ (2 * y) 1 (k + 1) := by
  induction k using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have h2 : (1 : ℤ) + 1 = ((0 + 2 : ℕ) : ℤ) := by norm_num
    rw [U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, h2,
      LinearRecurrence.lucasUZ_natCast, LinearRecurrence.lucasU_add_two]
    simp
  | add_two n ih1 ih2 =>
    have hU := eval_U_eq y ((n : ℤ) + 2)
    have hL := LinearRecurrence.lucasUZ_add_two (p := 2 * y) (one_ne_zero : (1 : K) ≠ 0)
      ((n : ℤ) + 1)
    have i1 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
    have i2 : (n : ℤ) + 2 - 2 = (n : ℤ) := by ring
    have i3 : (n : ℤ) + 1 + 2 = (n : ℤ) + 2 + 1 := by ring
    rw [i1, i2] at hU
    rw [i3] at hL
    rw [hU, hL, ih1, ih2]
    ring
  | neg_add_one n ih1 ih2 =>
    have hU := eval_U_eq y (-(n : ℤ) + 1)
    have hL := LinearRecurrence.lucasUZ_add_two (p := 2 * y) (one_ne_zero : (1 : K) ≠ 0)
      (-(n : ℤ))
    have i1 : -(n : ℤ) + 1 - 1 = -(n : ℤ) := by ring
    have i2 : -(n : ℤ) + 1 - 2 = -(n : ℤ) - 1 := by ring
    have i3 : -(n : ℤ) + 2 = -(n : ℤ) + 1 + 1 := by ring
    have i4 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
    rw [i1, i2] at hU
    rw [i3] at hL
    rw [ih1, ih2] at hU
    rw [i4]
    linear_combination hU - hL

/-- Over any field `K`, twice the two-sided Chebyshev polynomial `2 * T_k(y)` coincides with the
two-sided companion Lucas sequence `LinearRecurrence.lucasVZ (2 * y) 1 k` for all `k : ℤ`. -/
theorem two_mul_eval_T_eq_lucasVZ (y : K) (k : ℤ) :
    2 * (T K k).eval y = LinearRecurrence.lucasVZ (2 * y) 1 k := by
  rw [two_mul_eval_T_eq_sub, eval_U_eq_lucasUZ, eval_U_eq_lucasUZ,
    LinearRecurrence.lucasVZ_eq_sub (one_ne_zero : (1 : K) ≠ 0) k]
  have idx : k - 2 + 1 = k - 1 := by ring
  rw [idx, one_mul]

end Field

/-! ### Two-sided rational-power and oriented-sum Chebyshev identities over `ℂ` -/

section Complex

/-- First two-sided Chebyshev telescoping identity over `ℂ`: for all `x, y, r : ℂ` with `r ≠ 0`
and all `k : ℤ`,
`(x ^ k / r ^ k) * (r * T_k(y) + (x * y - r) * U_k(y)) =
  y * ((x ^ (k + 1) / r ^ k) * U_k(y) - (x ^ k / r ^ (k - 1)) * U_{k - 1}(y))`.
Note that at `x = 0, k = -1` the factor `(U ℂ (-1)).eval y = 0` vanishes, so no nonzero assumption
on `x` is needed. -/
theorem cheb_id1 (x y r : ℂ) (hr : r ≠ 0) (k : ℤ) :
    (x ^ k / r ^ k) * (r * (T ℂ k).eval y + (x * y - r) * (U ℂ k).eval y) =
      y * ((x ^ (k + 1) / r ^ k) * (U ℂ k).eval y -
        (x ^ k / r ^ (k - 1)) * (U ℂ (k - 1)).eval y) := by
  have hx_mul : x ^ (k + 1) * (U ℂ k).eval y = x ^ k * x * (U ℂ k).eval y := by
    by_cases hx : x = 0
    · subst hx
      by_cases hk1 : k = -1
      · subst hk1
        simp
      · by_cases hk0 : k = 0
        · subst hk0
          simp
        · have hk1' : k + 1 ≠ 0 := by omega
          rw [zero_zpow _ hk1', zero_zpow _ hk0]
          simp
    · rw [zpow_add_one₀ hx k]
  have hrk : r ^ k = r ^ (k - 1) * r := by
    rw [← zpow_add_one₀ hr (k - 1), sub_add_cancel]
  have hrpow : r ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) hr
  rw [chebyshev_step_first, hrk]
  have hsub :
      (x ^ (k + 1) / (r ^ (k - 1) * r)) * (U ℂ k).eval y =
        (x ^ k * x / (r ^ (k - 1) * r)) * (U ℂ k).eval y := by
    rw [div_mul_eq_mul_div, hx_mul, div_mul_eq_mul_div]
  rw [hsub]
  field_simp

/-- Second two-sided Chebyshev telescoping identity over `ℂ`: for all `x, y, r : ℂ` with `r ≠ 0`,
all `k : ℤ`, and `0 ≤ k ∨ x ≠ 0`,
`(x ^ k / r ^ k) * ((y ^ 2 - 1) * r * U_{k - 2}(y) + (x * y - r) * T_k(y)) =
  y * ((x ^ (k + 1) / r ^ k) * T_k(y) - (x ^ k / r ^ (k - 1)) * T_{k - 1}(y))`. -/
theorem cheb_id2 (x y r : ℂ) (hr : r ≠ 0) (k : ℤ) (hx : 0 ≤ k ∨ x ≠ 0) :
    (x ^ k / r ^ k) * ((y ^ 2 - 1) * r * (U ℂ (k - 2)).eval y + (x * y - r) * (T ℂ k).eval y) =
      y * ((x ^ (k + 1) / r ^ k) * (T ℂ k).eval y -
        (x ^ k / r ^ (k - 1)) * (T ℂ (k - 1)).eval y) := by
  have hxk : x ^ (k + 1) = x ^ k * x := by
    rcases hx with hk | hx0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      norm_cast
    · exact zpow_add_one₀ hx0 k
  have hrk : r ^ k = r ^ (k - 1) * r := by
    rw [← zpow_add_one₀ hr (k - 1), sub_add_cancel]
  have hrpow : r ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) hr
  rw [chebyshev_step_second, hxk, hrk]
  field_simp

private lemma zpow_nonneg_succ (r : ℂ) {m : ℤ} (hm : 0 ≤ m) :
    r ^ (m + 1) = r ^ m * r := by
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  norm_cast

/-- Closed-interval first Chebyshev summation identity over `ℂ` for `c - 1 ≤ n` (valid for all
`x, y, r : ℂ` without nonzero side conditions, since `U_{-1}(y) = 0`). -/
theorem sum_Icc_chebyshev_first (x y r : ℂ) {c n : ℤ} (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k * (r * (T ℂ k).eval y + (x * y - r) * (U ℂ k).eval y) =
      x ^ (n + 1) * y * (U ℂ n).eval y -
        r ^ (n - c + 1) * x ^ c * y * (U ℂ (c - 1)).eval y := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * (U ℂ (k - 1)).eval y
  have hcongr : ∀ k ∈ Finset.Icc c n,
      r ^ (n - k) * x ^ k * (r * (T ℂ k).eval y + (x * y - r) * (U ℂ k).eval y) =
        F (k + 1) - F k := by
    intro k hk
    have hkn : 0 ≤ n - k := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    have hrstep : r ^ (n - k + 1) = r ^ (n - k) * r := zpow_nonneg_succ r hkn
    have hx_mul : x ^ (k + 1) * (U ℂ k).eval y = x ^ k * x * (U ℂ k).eval y := by
      by_cases hx : x = 0
      · subst hx
        by_cases hk1 : k = -1
        · subst hk1; simp
        · by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [zero_zpow _ (by omega : k + 1 ≠ 0), zero_zpow _ hk0]; ring
      · rw [zpow_add_one₀ hx k]
    dsimp only [F]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [chebyshev_step_first, i1, add_sub_cancel_right, hrstep]
    linear_combination -r ^ (n - k) * y * hx_mul
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub hcn F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul, add_sub_cancel_right]

/-- Closed-interval second Chebyshev summation identity over `ℂ` for `c - 1 ≤ n` and
`0 ≤ c ∨ x ≠ 0`. -/
theorem sum_Icc_chebyshev_second (x y r : ℂ) {c n : ℤ} (hcn : c - 1 ≤ n) (hx : 0 ≤ c ∨ x ≠ 0) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          ((y ^ 2 - 1) * r * (U ℂ (k - 2)).eval y + (x * y - r) * (T ℂ k).eval y) =
      x ^ (n + 1) * y * (T ℂ n).eval y -
        r ^ (n - c + 1) * x ^ c * y * (T ℂ (c - 1)).eval y := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * (T ℂ (k - 1)).eval y
  have hcongr : ∀ k ∈ Finset.Icc c n,
      r ^ (n - k) * x ^ k *
          ((y ^ 2 - 1) * r * (U ℂ (k - 2)).eval y + (x * y - r) * (T ℂ k).eval y) =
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
    rw [chebyshev_step_second, i1, add_sub_cancel_right, hrstep, hxstep]
    ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_Icc_succ_sub hcn F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul, add_sub_cancel_right]

/-- Non-negative lower-endpoint specialization of `sum_Icc_chebyshev_second` over `ℂ`, requiring
neither `x ≠ 0` nor `r ≠ 0`. -/
theorem sum_Icc_chebyshev_second_of_nonneg (x y r : ℂ) {c n : ℤ} (hc : 0 ≤ c)
    (hcn : c - 1 ≤ n) :
    ∑ k ∈ Finset.Icc c n,
        r ^ (n - k) * x ^ k *
          ((y ^ 2 - 1) * r * (U ℂ (k - 2)).eval y + (x * y - r) * (T ℂ k).eval y) =
      x ^ (n + 1) * y * (T ℂ n).eval y -
        r ^ (n - c + 1) * x ^ c * y * (T ℂ (c - 1)).eval y :=
  sum_Icc_chebyshev_second x y r hcn (Or.inl hc)

/-- Two-sided oriented-sum first Chebyshev identity over `ℂ` for arbitrary integer endpoints
`c, n : ℤ` and nonzero `x, r : ℂ`. -/
theorem orientedSum_chebyshev_first (x y r : ℂ) (hx : x ≠ 0) (hr : r ≠ 0) (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦ r ^ (n - k) * x ^ k * (r * (T ℂ k).eval y + (x * y - r) * (U ℂ k).eval y)) =
      x ^ (n + 1) * y * (U ℂ n).eval y -
        r ^ (n - c + 1) * x ^ c * y * (U ℂ (c - 1)).eval y := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * (U ℂ (k - 1)).eval y
  have hterm : ∀ k ∈ Finset.Icc (min c (n + 1)) (max n (c - 1)),
      r ^ (n - k) * x ^ k * (r * (T ℂ k).eval y + (x * y - r) * (U ℂ k).eval y) =
        F (k + 1) - F k := by
    intro k _
    dsimp only [F]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [chebyshev_step_first, i1, add_sub_cancel_right, zpow_add_one₀ hr (n - k),
      zpow_add_one₀ hx k]
    ring
  rw [Int.orientedSum_congr hterm, Int.orientedSum_succ_sub c n F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul, add_sub_cancel_right]

/-- Two-sided oriented-sum second Chebyshev identity over `ℂ` for arbitrary integer endpoints
`c, n : ℤ` and nonzero `x, r : ℂ`. -/
theorem orientedSum_chebyshev_second (x y r : ℂ) (hx : x ≠ 0) (hr : r ≠ 0) (c n : ℤ) :
    Int.orientedSum c n
        (fun k ↦
          r ^ (n - k) * x ^ k *
            ((y ^ 2 - 1) * r * (U ℂ (k - 2)).eval y + (x * y - r) * (T ℂ k).eval y)) =
      x ^ (n + 1) * y * (T ℂ n).eval y -
        r ^ (n - c + 1) * x ^ c * y * (T ℂ (c - 1)).eval y := by
  let F : ℤ → ℂ := fun k ↦ r ^ (n - k + 1) * x ^ k * y * (T ℂ (k - 1)).eval y
  have hterm : ∀ k ∈ Finset.Icc (min c (n + 1)) (max n (c - 1)),
      r ^ (n - k) * x ^ k *
          ((y ^ 2 - 1) * r * (U ℂ (k - 2)).eval y + (x * y - r) * (T ℂ k).eval y) =
        F (k + 1) - F k := by
    intro k _
    dsimp only [F]
    have i1 : n - (k + 1) + 1 = n - k := by ring
    rw [chebyshev_step_second, i1, add_sub_cancel_right, zpow_add_one₀ hr (n - k),
      zpow_add_one₀ hx k]
    ring
  rw [Int.orientedSum_congr hterm, Int.orientedSum_succ_sub c n F]
  dsimp only [F]
  have i_top : n - (n + 1) + 1 = 0 := by ring
  rw [i_top, zpow_zero, one_mul, add_sub_cancel_right]

/-! ### Special cases at `r = 1, c = 0` -/

/-- Closed-interval specialization of the first Chebyshev summation identity at `r = 1, c = 0` over
`ℂ` for all `x, y : ℂ` and `-1 ≤ n`. -/
theorem sum_Icc_zero_chebyshev_first (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n, x ^ k * ((T ℂ k).eval y + (x * y - 1) * (U ℂ k).eval y) =
      x ^ (n + 1) * y * (U ℂ n).eval y := by
  have h := sum_Icc_chebyshev_first x y 1 (c := 0) (n := n) (by omega)
  simpa [U_neg_one] using h

/-- Closed-interval specialization of the second Chebyshev summation identity at `r = 1, c = 0` over
`ℂ` for all `x, y : ℂ` and `-1 ≤ n`. -/
theorem sum_Icc_zero_chebyshev_second (x y : ℂ) {n : ℤ} (hn : -1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 n,
        x ^ k * ((y ^ 2 - 1) * (U ℂ (k - 2)).eval y + (x * y - 1) * (T ℂ k).eval y) =
      x ^ (n + 1) * y * (T ℂ n).eval y - y ^ 2 := by
  have h := sum_Icc_chebyshev_second_of_nonneg x y 1 (c := 0) (n := n) le_rfl (by omega)
  have hTm1 : (T ℂ (-1)).eval y = y := by rw [T_neg_one, Polynomial.eval_X]
  simpa [hTm1, sq] using h

/-- Two-sided oriented-sum specialization of the first Chebyshev summation identity at
`r = 1, c = 0` over `ℂ` for `x ≠ 0` and arbitrary `n : ℤ`. -/
theorem orientedSum_zero_chebyshev_first (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n (fun k ↦ x ^ k * ((T ℂ k).eval y + (x * y - 1) * (U ℂ k).eval y)) =
      x ^ (n + 1) * y * (U ℂ n).eval y := by
  have h := orientedSum_chebyshev_first x y 1 hx one_ne_zero 0 n
  simpa [U_neg_one] using h

/-- Two-sided oriented-sum specialization of the second Chebyshev summation identity at
`r = 1, c = 0` over `ℂ` for `x ≠ 0` and arbitrary `n : ℤ`. -/
theorem orientedSum_zero_chebyshev_second (x y : ℂ) (hx : x ≠ 0) (n : ℤ) :
    Int.orientedSum 0 n
        (fun k ↦ x ^ k * ((y ^ 2 - 1) * (U ℂ (k - 2)).eval y + (x * y - 1) * (T ℂ k).eval y)) =
      x ^ (n + 1) * y * (T ℂ n).eval y - y ^ 2 := by
  have h := orientedSum_chebyshev_second x y 1 hx one_ne_zero 0 n
  have hTm1 : (T ℂ (-1)).eval y = y := by rw [T_neg_one, Polynomial.eval_X]
  simpa [hTm1, sq] using h

/-! ### Half-angle evaluation identities and alternating even-subscript corollary -/

private lemma eval_U_add_four (y : ℂ) (k : ℤ) :
    (U ℂ (k + 4)).eval y = (4 * y ^ 2 - 2) * (U ℂ (k + 2)).eval y - (U ℂ k).eval y := by
  have h4 := eval_U_eq y (k + 4)
  have h3 := eval_U_eq y (k + 3)
  have h2 := eval_U_eq y (k + 2)
  have i41 : k + 4 - 1 = k + 3 := by ring
  have i42 : k + 4 - 2 = k + 2 := by ring
  have i31 : k + 3 - 1 = k + 2 := by ring
  have i32 : k + 3 - 2 = k + 1 := by ring
  have i21 : k + 2 - 1 = k + 1 := by ring
  have i22 : k + 2 - 2 = k := by ring
  rw [i41, i42] at h4
  rw [i31, i32] at h3
  rw [i21, i22] at h2
  linear_combination h4 + 2 * y * h3 + h2

private lemma eval_T_add_four (y : ℂ) (k : ℤ) :
    (T ℂ (k + 4)).eval y = (4 * y ^ 2 - 2) * (T ℂ (k + 2)).eval y - (T ℂ k).eval y := by
  have h4 := eval_T_eq y (k + 4)
  have h3 := eval_T_eq y (k + 3)
  have h2 := eval_T_eq y (k + 2)
  have i41 : k + 4 - 1 = k + 3 := by ring
  have i42 : k + 4 - 2 = k + 2 := by ring
  have i31 : k + 3 - 1 = k + 2 := by ring
  have i32 : k + 3 - 2 = k + 1 := by ring
  have i21 : k + 2 - 1 = k + 1 := by ring
  have i22 : k + 2 - 2 = k := by ring
  rw [i41, i42] at h4
  rw [i31, i32] at h3
  rw [i21, i22] at h2
  linear_combination h4 + 2 * y * h3 + h2

/-- First complex evaluation identity: for all `x : ℂ` with `x ≠ 0` and
all `n : ℕ`, `U_n((x ^ 2 + 2) / 2) = (-1) ^ (n + 1) * (I / x) * U_{2n + 1}(I * x / 2)`. -/
theorem eval_U_sq_add_two_div_two (x : ℂ) (hx : x ≠ 0) (n : ℕ) :
    (U ℂ (n : ℤ)).eval ((x ^ 2 + 2) / 2) =
      (-1 : ℂ) ^ (n + 1) * (Complex.I / x) *
        (U ℂ (2 * (n : ℤ) + 1)).eval (Complex.I * x / 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [CharP.cast_eq_zero, U_zero, Polynomial.eval_one, zero_add, pow_one, mul_zero,
      U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have hrhs : -1 * (Complex.I / x) * (2 * (Complex.I * x / 2)) = -(Complex.I ^ 2) := by
      field_simp
    rw [hrhs, Complex.I_sq]
    norm_num
  | one =>
    have h3 : (U ℂ 3).eval (Complex.I * x / 2) =
        2 * (Complex.I * x / 2) * (4 * (Complex.I * x / 2) ^ 2 - 1) -
          2 * (Complex.I * x / 2) := by
      have hU3 := eval_U_eq (Complex.I * x / 2) 3
      have i1 : (3 : ℤ) - 1 = 2 := by ring
      have i2 : (3 : ℤ) - 2 = 1 := by ring
      rw [i1, i2, U_two, U_one] at hU3
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] using hU3
    have hpow : (Complex.I * x / 2) ^ 2 = -x ^ 2 / 4 := by
      linear_combination (x ^ 2 / 4) * Complex.I_sq
    have hrhs : (-1 : ℂ) ^ (1 + 1) * (Complex.I / x) *
        (2 * (Complex.I * x / 2) * (4 * (-x ^ 2 / 4) - 1) - 2 * (Complex.I * x / 2)) =
        -(Complex.I ^ 2) * (x ^ 2 + 2) := by
      field_simp
      ring
    rw [show (2 : ℤ) * ((1 : ℕ) : ℤ) + 1 = 3 by norm_num]
    simp only [Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [h3, hpow, hrhs, Complex.I_sq]
    ring
  | more n ih0 ih1 =>
    have hstep := eval_U_eq ((x ^ 2 + 2) / 2) ((n : ℤ) + 2)
    have h4 := eval_U_add_four (Complex.I * x / 2) (2 * (n : ℤ) + 1)
    have i1 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
    have i2 : (n : ℤ) + 2 - 2 = (n : ℤ) := by ring
    have i4 : 2 * ((n : ℤ) + 2) + 1 = (2 * (n : ℤ) + 1) + 4 := by ring
    have ilhs : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have ih1' := ih1
    rw [Nat.cast_add, Nat.cast_one,
      show 2 * ((n : ℤ) + 1) + 1 = (2 * (n : ℤ) + 1) + 2 by ring] at ih1'
    rw [i1, i2] at hstep
    rw [ilhs, hstep, ih1', ih0, i4, h4]
    have hcoeff : 4 * (Complex.I * x / 2) ^ 2 - 2 = -(x ^ 2 + 2) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hcoeff]
    have hpow2 : (-1 : ℂ) ^ (n + 1 + 1) = -(-1 : ℂ) ^ (n + 1) := by rw [pow_succ]; ring
    have hpow3 : (-1 : ℂ) ^ (n + 2 + 1) = (-1 : ℂ) ^ (n + 1) := by
      rw [pow_succ, pow_succ]; ring
    rw [hpow2, hpow3]
    ring

/-- Second complex evaluation identity: for all `x : ℂ` and `n : ℕ`,
`T_n((x ^ 2 + 2) / 2) = (-1) ^ n * T_{2n}(I * x / 2)`. -/
theorem eval_T_sq_add_two_div_two (x : ℂ) (n : ℕ) :
    (T ℂ (n : ℤ)).eval ((x ^ 2 + 2) / 2) =
      (-1 : ℂ) ^ n * (T ℂ (2 * (n : ℤ))).eval (Complex.I * x / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hpow : (Complex.I * x / 2) ^ 2 = -x ^ 2 / 4 := by
      linear_combination (x ^ 2 / 4) * Complex.I_sq
    simp only [Nat.cast_one, T_one, Polynomial.eval_X, pow_one,
      show (2 : ℤ) * 1 = 2 by ring, T_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_one]
    rw [hpow]
    ring
  | more n ih0 ih1 =>
    have hstep := eval_T_eq ((x ^ 2 + 2) / 2) ((n : ℤ) + 2)
    have h4 := eval_T_add_four (Complex.I * x / 2) (2 * (n : ℤ))
    have i1 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
    have i2 : (n : ℤ) + 2 - 2 = (n : ℤ) := by ring
    have i4 : 2 * ((n : ℤ) + 2) = 2 * (n : ℤ) + 4 := by ring
    have ilhs : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have ih1' := ih1
    rw [Nat.cast_add, Nat.cast_one, show 2 * ((n : ℤ) + 1) = 2 * (n : ℤ) + 2 by ring] at ih1'
    rw [i1, i2] at hstep
    rw [ilhs, hstep, ih1', ih0, i4, h4]
    have hcoeff : 4 * (Complex.I * x / 2) ^ 2 - 2 = -(x ^ 2 + 2) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hcoeff]
    have hpow1 : (-1 : ℂ) ^ (n + 1) = -(-1 : ℂ) ^ n := by rw [pow_succ]; ring
    have hpow2 : (-1 : ℂ) ^ (n + 2) = (-1 : ℂ) ^ n := by rw [pow_succ, pow_succ]; ring
    rw [hpow1, hpow2]
    ring

private lemma sum_Icc_nat_eq_int {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℤ → α) :
    ∑ k ∈ Finset.Icc 0 n, f (k : ℤ) = ∑ k ∈ Finset.Icc (0 : ℤ) (n : ℤ), f k := by
  refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro a _ b _ hab
    exact Int.ofNat.inj hab
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨j.natAbs, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
  · intro k _
    rfl

private lemma neg_one_pow_mul_neg_one_pow {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
  calc
    (-1 : ℂ) ^ n * (-1 : ℂ) ^ k
      = (-1 : ℂ) ^ ((n - k) + k) * (-1 : ℂ) ^ k := by rw [Nat.sub_add_cancel hkn]
    _ = (-1 : ℂ) ^ (n - k) * ((-1 : ℂ) * (-1 : ℂ)) ^ k := by rw [pow_add, mul_pow]; ring
    _ = (-1 : ℂ) ^ (n - k) := by norm_num

private lemma neg_one_pow_sub_mul_neg_one_pow {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ n := by
  rw [← pow_add, Nat.sub_add_cancel hkn]

private lemma eval_T_two_mul_nat_zero (k : ℕ) :
    (T ℂ (2 * (k : ℤ))).eval 0 = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := eval_T_eq (0 : ℂ) (2 * ((k + 1 : ℕ) : ℤ))
    have i1 : 2 * ((k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) + 1 := by push_cast; ring
    have i2 : 2 * ((k + 1 : ℕ) : ℤ) - 2 = 2 * (k : ℤ) := by push_cast; ring
    rw [i1, i2, ih] at h
    rw [h, pow_succ]
    ring

private lemma eval_T_one_sub_two_sq (y : ℂ) (m : ℕ) :
    (T ℂ (m : ℤ)).eval (1 - 2 * y ^ 2) = (-1 : ℂ) ^ m * (T ℂ (2 * (m : ℤ))).eval y := by
  have hw_arg : ((-2 * Complex.I * y) ^ 2 + 2) / 2 = 1 - 2 * y ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hw_half : Complex.I * (-2 * Complex.I * y) / 2 = y := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have h := eval_T_sq_add_two_div_two (-2 * Complex.I * y) m
  rwa [hw_arg, hw_half] at h

private lemma eval_U_one_sub_two_sq {y : ℂ} (hy : y ≠ 0) (m : ℕ) :
    (U ℂ (m : ℤ)).eval (1 - 2 * y ^ 2) =
      (-1 : ℂ) ^ m * (1 / (2 * y)) * (U ℂ (2 * (m : ℤ) + 1)).eval y := by
  have hw : -2 * Complex.I * y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) hy
  have hw_arg : ((-2 * Complex.I * y) ^ 2 + 2) / 2 = 1 - 2 * y ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hw_half : Complex.I * (-2 * Complex.I * y) / 2 = y := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hw_div : Complex.I / (-2 * Complex.I * y) = -(1 / (2 * y)) := by
    field_simp
  have h := eval_U_sq_add_two_div_two (-2 * Complex.I * y) hw m
  rw [hw_arg, hw_half, hw_div, pow_succ (-1 : ℂ) m] at h
  linear_combination h

/-- First alternating even-subscript Chebyshev summation identity (Section 4 Corollary), proved
over `Finset.Icc 0 n` for all `x, y : ℂ` and `n : ℕ`. -/
theorem sum_Icc_alt_chebyshev_even_first (x y : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ k *
          (2 * y * (T ℂ (2 * (k : ℤ))).eval y +
            (x * (1 - 2 * y ^ 2) - 1) * (U ℂ (2 * (k : ℤ) + 1)).eval y) =
      x ^ (n + 1) * (1 - 2 * y ^ 2) * (U ℂ (2 * (n : ℤ) + 1)).eval y := by
  by_cases hy : y = 0
  · subst hy
    simp
  · have hmain := sum_Icc_zero_chebyshev_first x (1 - 2 * y ^ 2) (n := (n : ℤ)) (by omega)
    rw [← sum_Icc_nat_eq_int n (fun k ↦
      x ^ k * ((T ℂ k).eval (1 - 2 * y ^ 2) +
        (x * (1 - 2 * y ^ 2) - 1) * (U ℂ k).eval (1 - 2 * y ^ 2)))] at hmain
    have hscaled := congrArg (fun z ↦ (-1 : ℂ) ^ n * (2 * y) * z) hmain
    rw [Finset.mul_sum] at hscaled
    have hcongr : ∀ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ n * (2 * y) *
            (x ^ (k : ℤ) * ((T ℂ (k : ℤ)).eval (1 - 2 * y ^ 2) +
              (x * (1 - 2 * y ^ 2) - 1) * (U ℂ (k : ℤ)).eval (1 - 2 * y ^ 2))) =
          (-1 : ℂ) ^ (n - k) * x ^ k *
            (2 * y * (T ℂ (2 * (k : ℤ))).eval y +
              (x * (1 - 2 * y ^ 2) - 1) * (U ℂ (2 * (k : ℤ) + 1)).eval y) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [zpow_natCast, eval_T_one_sub_two_sq y k, eval_U_one_sub_two_sq hy k]
      have hpow := neg_one_pow_mul_neg_one_pow hkn
      calc
        (-1 : ℂ) ^ n * (2 * y) *
            (x ^ k * ((-1 : ℂ) ^ k * (T ℂ (2 * (k : ℤ))).eval y +
              (x * (1 - 2 * y ^ 2) - 1) *
                ((-1 : ℂ) ^ k * (1 / (2 * y)) * (U ℂ (2 * (k : ℤ) + 1)).eval y)))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * x ^ k *
              (2 * y * (T ℂ (2 * (k : ℤ))).eval y +
                (x * (1 - 2 * y ^ 2) - 1) *
                  ((2 * y * (1 / (2 * y))) * (U ℂ (2 * (k : ℤ) + 1)).eval y)) := by ring
        _ = (-1 : ℂ) ^ (n - k) * x ^ k *
              (2 * y * (T ℂ (2 * (k : ℤ))).eval y +
                (x * (1 - 2 * y ^ 2) - 1) * (U ℂ (2 * (k : ℤ) + 1)).eval y) := by
            rw [hpow, mul_one_div_cancel (mul_ne_zero two_ne_zero hy), one_mul]
    rw [Finset.sum_congr rfl hcongr] at hscaled
    rw [hscaled, ← Nat.cast_succ, zpow_natCast, eval_U_one_sub_two_sq hy n]
    have hnn : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℂ) ^ n * (2 * y) *
          (x ^ (n + 1) * (1 - 2 * y ^ 2) *
            ((-1 : ℂ) ^ n * (1 / (2 * y)) * (U ℂ (2 * (n : ℤ) + 1)).eval y))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (2 * y * (1 / (2 * y))) *
            (x ^ (n + 1) * (1 - 2 * y ^ 2) * (U ℂ (2 * (n : ℤ) + 1)).eval y) := by ring
      _ = x ^ (n + 1) * (1 - 2 * y ^ 2) * (U ℂ (2 * (n : ℤ) + 1)).eval y := by
          rw [hnn, mul_one_div_cancel (mul_ne_zero two_ne_zero hy), one_mul, one_mul]

/-- Second alternating even-subscript Chebyshev summation identity (Section 4 Corollary), proved
over `Finset.Icc 0 n` for all `x, y : ℂ` and `n : ℕ`. -/
theorem sum_Icc_alt_chebyshev_even_second (x y : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ k *
          (2 * y * (y ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval y +
            (x * (1 - 2 * y ^ 2) - 1) * (T ℂ (2 * (k : ℤ))).eval y) =
      x ^ (n + 1) * (1 - 2 * y ^ 2) * (T ℂ (2 * (n : ℤ))).eval y -
        (-1 : ℂ) ^ n * (1 - 2 * y ^ 2) ^ 2 := by
  by_cases hy : y = 0
  · subst hy
    have hcongr : ∀ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (n - k) * x ^ k *
            (2 * 0 * ((0 : ℂ) ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval 0 +
              (x * (1 - 2 * (0 : ℂ) ^ 2) - 1) * (T ℂ (2 * (k : ℤ))).eval 0) =
          (-1 : ℂ) ^ n * (x ^ (k + 1) - x ^ k) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [eval_T_two_mul_nat_zero k]
      calc
        (-1 : ℂ) ^ (n - k) * x ^ k *
            (2 * 0 * ((0 : ℂ) ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval 0 +
              (x * (1 - 2 * (0 : ℂ) ^ 2) - 1) * (-1 : ℂ) ^ k)
          = ((-1 : ℂ) ^ (n - k) * (-1 : ℂ) ^ k) * (x ^ k * x - x ^ k) := by ring
        _ = (-1 : ℂ) ^ n * (x ^ (k + 1) - x ^ k) := by
            rw [neg_one_pow_sub_mul_neg_one_pow hkn, pow_succ]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
      sum_Icc_nat_succ_sub (Nat.zero_le (n + 1)) (fun k ↦ x ^ k), pow_zero,
      eval_T_two_mul_nat_zero n]
    ring
  · have hU_shift : ∀ k : ℕ,
        ((1 - 2 * y ^ 2) ^ 2 - 1) * (U ℂ ((k : ℤ) - 2)).eval (1 - 2 * y ^ 2) =
          (-1 : ℂ) ^ k * (2 * y * (y ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval y) := by
      intro k
      rcases k with _ | _ | m
      · rw [show ((0 : ℕ) : ℤ) - 2 = -2 by norm_num, U_neg_two,
          show 2 * ((0 : ℕ) : ℤ) - 3 = -3 by norm_num, eval_U_neg_three]
        simp only [Polynomial.eval_neg, Polynomial.eval_one, pow_zero, one_mul]
        ring
      · rw [show ((1 : ℕ) : ℤ) - 2 = -1 by norm_num, U_neg_one,
          show 2 * ((1 : ℕ) : ℤ) - 3 = -1 by norm_num, U_neg_one]
        simp only [Polynomial.eval_zero, mul_zero]
      · have i1 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by push_cast; ring
        have i2 : 2 * ((m + 2 : ℕ) : ℤ) - 3 = 2 * (m : ℤ) + 1 := by push_cast; ring
        have hpow : (-1 : ℂ) ^ (m + 2) = (-1 : ℂ) ^ m := by rw [pow_succ, pow_succ]; ring
        rw [i1, i2, eval_U_one_sub_two_sq hy m, hpow]
        field_simp
        ring
    have hmain := sum_Icc_zero_chebyshev_second x (1 - 2 * y ^ 2) (n := (n : ℤ)) (by omega)
    rw [← sum_Icc_nat_eq_int n (fun k ↦
      x ^ k * (((1 - 2 * y ^ 2) ^ 2 - 1) * (U ℂ (k - 2)).eval (1 - 2 * y ^ 2) +
        (x * (1 - 2 * y ^ 2) - 1) * (T ℂ k).eval (1 - 2 * y ^ 2)))] at hmain
    have hscaled := congrArg (fun z ↦ (-1 : ℂ) ^ n * z) hmain
    rw [Finset.mul_sum] at hscaled
    have hcongr : ∀ k ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ n *
            (x ^ (k : ℤ) * (((1 - 2 * y ^ 2) ^ 2 - 1) *
              (U ℂ ((k : ℤ) - 2)).eval (1 - 2 * y ^ 2) +
                (x * (1 - 2 * y ^ 2) - 1) * (T ℂ (k : ℤ)).eval (1 - 2 * y ^ 2))) =
          (-1 : ℂ) ^ (n - k) * x ^ k *
            (2 * y * (y ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval y +
              (x * (1 - 2 * y ^ 2) - 1) * (T ℂ (2 * (k : ℤ))).eval y) := by
      intro k hk
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [zpow_natCast, hU_shift k, eval_T_one_sub_two_sq y k]
      have hpow := neg_one_pow_mul_neg_one_pow hkn
      calc
        (-1 : ℂ) ^ n *
            (x ^ k * ((-1 : ℂ) ^ k * (2 * y * (y ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval y) +
              (x * (1 - 2 * y ^ 2) - 1) * ((-1 : ℂ) ^ k * (T ℂ (2 * (k : ℤ))).eval y)))
          = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * x ^ k *
              (2 * y * (y ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval y +
                (x * (1 - 2 * y ^ 2) - 1) * (T ℂ (2 * (k : ℤ))).eval y) := by ring
        _ = (-1 : ℂ) ^ (n - k) * x ^ k *
              (2 * y * (y ^ 2 - 1) * (U ℂ (2 * (k : ℤ) - 3)).eval y +
                (x * (1 - 2 * y ^ 2) - 1) * (T ℂ (2 * (k : ℤ))).eval y) := by rw [hpow]
    rw [Finset.sum_congr rfl hcongr] at hscaled
    rw [hscaled, ← Nat.cast_succ, zpow_natCast, eval_T_one_sub_two_sq y n]
    have hnn : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℂ) ^ n *
          (x ^ (n + 1) * (1 - 2 * y ^ 2) * ((-1 : ℂ) ^ n * (T ℂ (2 * (n : ℤ))).eval y) -
            (1 - 2 * y ^ 2) ^ 2)
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (x ^ (n + 1) * (1 - 2 * y ^ 2) * (T ℂ (2 * (n : ℤ))).eval y) -
            (-1 : ℂ) ^ n * (1 - 2 * y ^ 2) ^ 2 := by ring
      _ = x ^ (n + 1) * (1 - 2 * y ^ 2) * (T ℂ (2 * (n : ℤ))).eval y -
            (-1 : ℂ) ^ n * (1 - 2 * y ^ 2) ^ 2 := by rw [hnn, one_mul]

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

/-- Non-degenerate complex witness at `x = 2 + I`, `y = 3`, `r = 1 - I`, `c = -1`, `n = 2`
exercising `orientedSum_chebyshev_first` across negative, zero, and positive indices and verifying
its exact closed-form value `(1026 / 5) + (5787 / 5) * I` in `ℂ`. -/
theorem orientedSum_chebyshev_first_witness :
    Int.orientedSum (-1) 2
        (fun k ↦
          (1 - Complex.I) ^ (2 - k) * (2 + Complex.I) ^ k *
            ((1 - Complex.I) * (T ℂ k).eval 3 +
              ((2 + Complex.I) * 3 - (1 - Complex.I)) * (U ℂ k).eval 3)) =
      (1026 / 5 : ℂ) + (5787 / 5 : ℂ) * Complex.I := by
  rw [orientedSum_chebyshev_first (2 + Complex.I) 3 (1 - Complex.I)
    two_add_I_ne_zero one_sub_I_ne_zero (-1) 2]
  have hU2 : (U ℂ 2).eval (3 : ℂ) = 35 := by rw [U_two]; norm_num
  have hUm2 : (U ℂ (-1 - 1)).eval (3 : ℂ) = -1 := by
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, U_neg_two]; norm_num
  rw [hU2, hUm2, two_add_I_zpow_neg_one]
  apply Complex.ext <;> norm_num [zpow_ofNat, pow_succ, pow_two]

/-- Non-degenerate complex witness at `x = 2 + I`, `y = 3`, `r = 1 - I`, `c = -1`, `n = 2`
exercising `orientedSum_chebyshev_second` and verifying its exact closed-form value
`(918 / 5) + (2601 / 5) * I` in `ℂ`. -/
theorem orientedSum_chebyshev_second_witness :
    Int.orientedSum (-1) 2
        (fun k ↦
          (1 - Complex.I) ^ (2 - k) * (2 + Complex.I) ^ k *
            (((3 : ℂ) ^ 2 - 1) * (1 - Complex.I) * (U ℂ (k - 2)).eval 3 +
              ((2 + Complex.I) * 3 - (1 - Complex.I)) * (T ℂ k).eval 3)) =
      (918 / 5 : ℂ) + (2601 / 5 : ℂ) * Complex.I := by
  rw [orientedSum_chebyshev_second (2 + Complex.I) 3 (1 - Complex.I)
    two_add_I_ne_zero one_sub_I_ne_zero (-1) 2]
  have hT2 : (T ℂ 2).eval (3 : ℂ) = 17 := by rw [T_two]; norm_num
  have hTm2 : (T ℂ (-1 - 1)).eval (3 : ℂ) = 17 := by
    rw [show (-1 : ℤ) - 1 = -2 by norm_num, T_neg_two]; norm_num
  rw [hT2, hTm2, two_add_I_zpow_neg_one]
  apply Complex.ext <;> norm_num [zpow_ofNat, pow_succ, pow_two]

/-- Reversed-orientation (`n < c - 1`) witness at `x = 2 + I`, `y = 3`, `c = 0`, `n = -2`
exercising `orientedSum_zero_chebyshev_first` and `orientedSum_zero_chebyshev_second`. -/
theorem orientedSum_zero_chebyshev_reversed_witness :
    Int.orientedSum 0 (-2)
        (fun k ↦ (2 + Complex.I) ^ k *
          ((T ℂ k).eval 3 + ((2 + Complex.I) * 3 - 1) * (U ℂ k).eval 3)) =
      -(6 / 5 : ℂ) + (3 / 5 : ℂ) * Complex.I ∧
    Int.orientedSum 0 (-2)
        (fun k ↦ (2 + Complex.I) ^ k *
          (((3 : ℂ) ^ 2 - 1) * (U ℂ (k - 2)).eval 3 +
            ((2 + Complex.I) * 3 - 1) * (T ℂ k).eval 3)) =
      (57 / 5 : ℂ) - (51 / 5 : ℂ) * Complex.I := by
  rw [orientedSum_zero_chebyshev_first (2 + Complex.I) 3 two_add_I_ne_zero (-2),
    orientedSum_zero_chebyshev_second (2 + Complex.I) 3 two_add_I_ne_zero (-2)]
  have hUm2 : (U ℂ (-2)).eval (3 : ℂ) = -1 := by rw [U_neg_two]; norm_num
  have hTm2 : (T ℂ (-2)).eval (3 : ℂ) = 17 := by rw [T_neg_two]; norm_num
  have idx : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [idx, hUm2, hTm2, two_add_I_zpow_neg_one]
  constructor <;> (apply Complex.ext <;> norm_num [pow_two])

/-- Non-degenerate complex witness at `x = 2 + I`, `y = 1 - I`, `n = 1` exercising
`sum_Icc_alt_chebyshev_even_first`, `sum_Icc_alt_chebyshev_even_second`, and
`eval_U_sq_add_two_div_two`. -/
theorem sum_Icc_alt_chebyshev_even_witness :
    ∑ k ∈ Finset.Icc (0 : ℕ) 1,
        (-1 : ℂ) ^ (1 - k) * (2 + Complex.I) ^ k *
          (2 * (1 - Complex.I) * (T ℂ (2 * (k : ℤ))).eval (1 - Complex.I) +
            ((2 + Complex.I) * (1 - 2 * (1 - Complex.I) ^ 2) - 1) *
              (U ℂ (2 * (k : ℤ) + 1)).eval (1 - Complex.I)) =
      452 - 164 * Complex.I ∧
    ∑ k ∈ Finset.Icc (0 : ℕ) 1,
        (-1 : ℂ) ^ (1 - k) * (2 + Complex.I) ^ k *
          (2 * (1 - Complex.I) * ((1 - Complex.I) ^ 2 - 1) *
              (U ℂ (2 * (k : ℤ) - 3)).eval (1 - Complex.I) +
            ((2 + Complex.I) * (1 - 2 * (1 - Complex.I) ^ 2) - 1) *
              (T ℂ (2 * (k : ℤ))).eval (1 - Complex.I)) =
      62 + 44 * Complex.I ∧
    (U ℂ (1 : ℤ)).eval (((2 + Complex.I) ^ 2 + 2) / 2) = 5 + 4 * Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_Icc_alt_chebyshev_even_first (2 + Complex.I) (1 - Complex.I) 1]
    have hU3 :
        (U ℂ (2 * ((1 : ℕ) : ℤ) + 1)).eval (1 - Complex.I) = -20 - 12 * Complex.I := by
      have h := eval_U_eq (1 - Complex.I) 3
      rw [show (3 : ℤ) - 1 = 2 by ring, show (3 : ℤ) - 2 = 1 by ring, U_two, U_one] at h
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
      rw [show (2 : ℤ) * ((1 : ℕ) : ℤ) + 1 = 3 by norm_num, h]
      apply Complex.ext <;> norm_num [pow_two]
    rw [hU3]
    apply Complex.ext <;> norm_num [pow_two]
  · rw [sum_Icc_alt_chebyshev_even_second (2 + Complex.I) (1 - Complex.I) 1]
    have hT2 : (T ℂ (2 * ((1 : ℕ) : ℤ))).eval (1 - Complex.I) = -1 - 4 * Complex.I := by
      rw [show (2 : ℤ) * ((1 : ℕ) : ℤ) = 2 by norm_num, T_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      apply Complex.ext <;> norm_num [pow_two]
    rw [hT2]
    apply Complex.ext <;> norm_num [pow_two]
  · rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      eval_U_sq_add_two_div_two (2 + Complex.I) two_add_I_ne_zero 1]
    have hinv : Complex.I / (2 + Complex.I) = (1 + 2 * Complex.I) / 5 := by
      rw [div_eq_iff two_add_I_ne_zero]
      apply Complex.ext <;> norm_num
    have hU3 : (U ℂ (2 * ((1 : ℕ) : ℤ) + 1)).eval (Complex.I * (2 + Complex.I) / 2) =
        13 - 6 * Complex.I := by
      have h := eval_U_eq (Complex.I * (2 + Complex.I) / 2) 3
      rw [show (3 : ℤ) - 1 = 2 by ring, show (3 : ℤ) - 2 = 1 by ring, U_two, U_one] at h
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h
      rw [show (2 : ℤ) * ((1 : ℕ) : ℤ) + 1 = 3 by norm_num, h]
      apply Complex.ext <;> norm_num [pow_two]
    rw [hinv, hU3]
    apply Complex.ext <;> norm_num

end Complex

end Papers.arxiv_2212_06761
