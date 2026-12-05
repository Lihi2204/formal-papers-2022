module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Akula, Ghaith Hiary, "New Formulas
   for the Riemann Zeta Function", arXiv:2207.06552, https://arxiv.org/abs/2207.06552v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2207_06552.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singularity and Nonsingularity of the Akula--Hiary Matrix

This module formalizes the singularity and nonsingularity analysis of the `d(m) × d(m)` matrix
`A = akulaHiaryMatrix R m` from Akula--Hiary (`arXiv:2207.06552`, Section 2.4).

## Main declarations

* `Papers.arxiv_2207_06552.akulaHiaryMatrix_row_zero`,
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_row_one`,
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_row_two`,
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_row_three` (and their field division counterparts):
  closed-form power-sum formulas for rows `0, 1, 2, 3` of `akulaHiaryMatrix`.
* `Papers.arxiv_2207_06552.singularityLeftKernelVec`,
  `Papers.arxiv_2207_06552.singularityLeftKernelVec_vecMul_akulaHiaryMatrix`,
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_det_eq_zero_of_four_le`, and
  `Papers.arxiv_2207_06552.exists_ne_zero_akulaHiaryMatrix_mulVec_eq_zero`: the explicit
  left-kernel vector `(0, m^2, -3 * m, 2, 0, ...)` proving singularity of `akulaHiaryMatrix R m`
  whenever `4 ≤ d(m)`, together with existence of a nonzero right-kernel vector over integral
  domains.
* `Papers.arxiv_2207_06552.card_divisors_one`,
  `Papers.arxiv_2207_06552.card_divisors_prime`,
  `Papers.arxiv_2207_06552.card_divisors_prime_sq`,
  `Papers.arxiv_2207_06552.card_divisors_lt_four_iff`,
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_prime_det`,
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_prime_sq_det`, and
  `Papers.arxiv_2207_06552.akulaHiaryMatrix_det_eq_zero_iff`: complete classification of
  `d(m) < 4` (`m = 1`, `m = p`, `m = p^2`), explicit `2 × 2` and `3 × 3` matrices and determinants,
  and the characterization `(akulaHiaryMatrix K m).det = 0 ↔ 4 ≤ (Nat.divisors m).card` over any
  field `K` of characteristic zero.

## Source correspondence

* `\label{singularity}` (`arXiv:2207.06552`, Section 2.4): all closed-form row formulas, the
  left-kernel vector `c = [0, m^2, -3m, 2, 0, ..., 0]` and dot-product cancellation `c · A_j = 0`,
  the nonsingular `2 × 2` (`m = p`) and `3 × 3` (`m = p^2`) matrices and determinant formulas, and
  the `m = 1` base case completing the `d(m) < 4` nonsingularity proof.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_06552

open scoped BigOperators Matrix

/-! ### Elementary power sums over `Finset.Icc 1 N` -/

private lemma two_mul_sum_Icc (N : ℕ) :
    2 * ∑ n ∈ Finset.Icc 1 N, n = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), mul_add, ih]
    ring

private lemma six_mul_sum_Icc_sq (N : ℕ) :
    6 * ∑ n ∈ Finset.Icc 1 N, n ^ 2 = N * (N + 1) * (2 * N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), mul_add, ih]
    ring

private lemma four_mul_sum_Icc_cube (N : ℕ) :
    4 * ∑ n ∈ Finset.Icc 1 N, n ^ 3 = N ^ 2 * (N + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), mul_add, ih]
    ring

/-! ### Closed-form formulas for rows 0, 1, 2, 3 of `akulaHiaryMatrix` -/

/-- Closed-form entry formula for row `0` of `akulaHiaryMatrix` over any commutative ring:
`A_{0, j} = m / d_j`. -/
theorem akulaHiaryMatrix_row_zero {R : Type*} [CommRing R] {m : ℕ}
    (h0 : 0 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    akulaHiaryMatrix R m ⟨0, h0⟩ j = ((m / divisorAt m j : ℕ) : R) := by
  rw [akulaHiaryMatrix_apply]
  simp

/-- Closed-form entry formula for row `0` of `akulaHiaryMatrix` over a field of characteristic
zero: `A_{0, j} = m / d_j`. -/
theorem akulaHiaryMatrix_row_zero_div {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (h0 : 0 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    akulaHiaryMatrix K m ⟨0, h0⟩ j = (m : K) / (divisorAt m j : K) := by
  rw [akulaHiaryMatrix_row_zero h0 j]
  have hd_ne : (divisorAt m j : K) ≠ 0 := Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j)
  rw [eq_div_iff hd_ne, mul_comm]
  exact_mod_cast Nat.mul_div_cancel' (divisorAt_dvd m j)

/-- Closed-form integer-scaled entry identity for row `1` of `akulaHiaryMatrix` over any
commutative ring: `2 * d_j * A_{1, j} = m * (m + d_j)`. -/
theorem akulaHiaryMatrix_row_one {R : Type*} [CommRing R] {m : ℕ}
    (h1 : 1 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    2 * (divisorAt m j : R) * akulaHiaryMatrix R m ⟨1, h1⟩ j =
      (m : R) * ((m : R) + divisorAt m j) := by
  rw [akulaHiaryMatrix_apply]
  set d : ℕ := divisorAt m j
  set N : ℕ := m / d
  have hmul : d * N = m := Nat.mul_div_cancel' (divisorAt_dvd m j)
  have hsum : 2 * ∑ n ∈ Finset.Icc 1 N, (n : R) = (N : R) * ((N : R) + 1) := by
    simpa using congrArg (Nat.cast : ℕ → R) (two_mul_sum_Icc N)
  have hcast :
      ∑ n ∈ Finset.Icc 1 N, ((d * n : ℕ) : R) ^ 1 = (d : R) * ∑ n ∈ Finset.Icc 1 N, (n : R) := by
    simp [Nat.cast_mul, Finset.mul_sum]
  rw [hcast]
  have hm_cast : (m : R) = (d : R) * (N : R) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hmul.symm
  calc
    2 * (d : R) * ((d : R) * ∑ n ∈ Finset.Icc 1 N, (n : R))
        = (d : R) ^ 2 * (2 * ∑ n ∈ Finset.Icc 1 N, (n : R)) := by ring
    _ = (d : R) ^ 2 * ((N : R) * ((N : R) + 1)) := by rw [hsum]
    _ = ((d : R) * (N : R)) * ((d : R) * (N : R) + (d : R)) := by ring
    _ = (m : R) * ((m : R) + (d : R)) := by rw [← hm_cast]

/-- Closed-form entry formula for row `1` of `akulaHiaryMatrix` over a field of characteristic
zero: `A_{1, j} = m * (m + d_j) / (2 * d_j)`. -/
theorem akulaHiaryMatrix_row_one_div {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (h1 : 1 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    akulaHiaryMatrix K m ⟨1, h1⟩ j =
      (m : K) * ((m : K) + divisorAt m j) / (2 * (divisorAt m j : K)) := by
  have hden : 2 * (divisorAt m j : K) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j))
  rw [eq_div_iff hden, mul_comm _ (2 * (divisorAt m j : K))]
  exact akulaHiaryMatrix_row_one h1 j

/-- Closed-form integer-scaled entry identity for row `2` of `akulaHiaryMatrix` over any
commutative ring: `6 * d_j * A_{2, j} = m * (m + d_j) * (2 * m + d_j)`. -/
theorem akulaHiaryMatrix_row_two {R : Type*} [CommRing R] {m : ℕ}
    (h2 : 2 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    6 * (divisorAt m j : R) * akulaHiaryMatrix R m ⟨2, h2⟩ j =
      (m : R) * ((m : R) + divisorAt m j) * (2 * (m : R) + divisorAt m j) := by
  rw [akulaHiaryMatrix_apply]
  set d : ℕ := divisorAt m j
  set N : ℕ := m / d
  have hmul : d * N = m := Nat.mul_div_cancel' (divisorAt_dvd m j)
  have hsum :
      6 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 2 = (N : R) * ((N : R) + 1) * (2 * (N : R) + 1) := by
    simpa using congrArg (Nat.cast : ℕ → R) (six_mul_sum_Icc_sq N)
  have hcast :
      ∑ n ∈ Finset.Icc 1 N, ((d * n : ℕ) : R) ^ 2 =
        (d : R) ^ 2 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 2 := by
    simp [Nat.cast_mul, mul_pow, Finset.mul_sum]
  rw [hcast]
  have hm_cast : (m : R) = (d : R) * (N : R) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hmul.symm
  calc
    6 * (d : R) * ((d : R) ^ 2 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 2)
        = (d : R) ^ 3 * (6 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 2) := by ring
    _ = (d : R) ^ 3 * ((N : R) * ((N : R) + 1) * (2 * (N : R) + 1)) := by rw [hsum]
    _ = ((d : R) * (N : R)) * ((d : R) * (N : R) + (d : R)) *
          (2 * ((d : R) * (N : R)) + (d : R)) := by ring
    _ = (m : R) * ((m : R) + (d : R)) * (2 * (m : R) + (d : R)) := by rw [← hm_cast]

/-- Closed-form entry formula for row `2` of `akulaHiaryMatrix` over a field of characteristic
zero: `A_{2, j} = m * (m + d_j) * (2 * m + d_j) / (6 * d_j)`. -/
theorem akulaHiaryMatrix_row_two_div {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (h2 : 2 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    akulaHiaryMatrix K m ⟨2, h2⟩ j =
      (m : K) * ((m : K) + divisorAt m j) * (2 * (m : K) + divisorAt m j) /
        (6 * (divisorAt m j : K)) := by
  have hden : 6 * (divisorAt m j : K) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j))
  rw [eq_div_iff hden, mul_comm _ (6 * (divisorAt m j : K))]
  exact akulaHiaryMatrix_row_two h2 j

/-- Closed-form integer-scaled entry identity for row `3` of `akulaHiaryMatrix` over any
commutative ring: `4 * d_j * A_{3, j} = m^2 * (m + d_j)^2`. -/
theorem akulaHiaryMatrix_row_three {R : Type*} [CommRing R] {m : ℕ}
    (h3 : 3 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    4 * (divisorAt m j : R) * akulaHiaryMatrix R m ⟨3, h3⟩ j =
      (m : R) ^ 2 * ((m : R) + divisorAt m j) ^ 2 := by
  rw [akulaHiaryMatrix_apply]
  set d : ℕ := divisorAt m j
  set N : ℕ := m / d
  have hmul : d * N = m := Nat.mul_div_cancel' (divisorAt_dvd m j)
  have hsum : 4 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 3 = (N : R) ^ 2 * ((N : R) + 1) ^ 2 := by
    simpa using congrArg (Nat.cast : ℕ → R) (four_mul_sum_Icc_cube N)
  have hcast :
      ∑ n ∈ Finset.Icc 1 N, ((d * n : ℕ) : R) ^ 3 =
        (d : R) ^ 3 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 3 := by
    simp [Nat.cast_mul, mul_pow, Finset.mul_sum]
  rw [hcast]
  have hm_cast : (m : R) = (d : R) * (N : R) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hmul.symm
  calc
    4 * (d : R) * ((d : R) ^ 3 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 3)
        = (d : R) ^ 4 * (4 * ∑ n ∈ Finset.Icc 1 N, (n : R) ^ 3) := by ring
    _ = (d : R) ^ 4 * ((N : R) ^ 2 * ((N : R) + 1) ^ 2) := by rw [hsum]
    _ = ((d : R) * (N : R)) ^ 2 * ((d : R) * (N : R) + (d : R)) ^ 2 := by ring
    _ = (m : R) ^ 2 * ((m : R) + (d : R)) ^ 2 := by rw [← hm_cast]

/-- Closed-form entry formula for row `3` of `akulaHiaryMatrix` over a field of characteristic
zero: `A_{3, j} = m^2 * (m + d_j)^2 / (4 * d_j)`. -/
theorem akulaHiaryMatrix_row_three_div {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (h3 : 3 < (Nat.divisors m).card) (j : Fin (Nat.divisors m).card) :
    akulaHiaryMatrix K m ⟨3, h3⟩ j =
      (m : K) ^ 2 * ((m : K) + divisorAt m j) ^ 2 / (4 * (divisorAt m j : K)) := by
  have hden : 4 * (divisorAt m j : K) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (divisorAt_ne_zero m j))
  rw [eq_div_iff hden, mul_comm _ (4 * (divisorAt m j : K))]
  exact akulaHiaryMatrix_row_three h3 j

/-! ### Left-kernel vector and singularity when `4 ≤ d(m)` -/

/-- The explicit left-kernel vector `[0, m^2, -3 * m, 2, 0, ..., 0]` of length `d(m)` used to
prove singularity of `akulaHiaryMatrix R m` when `4 ≤ d(m)`. -/
def singularityLeftKernelVec (R : Type*) [Ring R] (m : ℕ) :
    Fin (Nat.divisors m).card → R :=
  fun i ↦
    if i.1 = 1 then (m : R) ^ 2
    else if i.1 = 2 then -3 * (m : R)
    else if i.1 = 3 then 2
    else 0

/-- Definitional unfolding of `singularityLeftKernelVec`. -/
theorem singularityLeftKernelVec_def (R : Type*) [Ring R] (m : ℕ) :
    singularityLeftKernelVec R m =
      fun i ↦
        if i.1 = 1 then (m : R) ^ 2
        else if i.1 = 2 then -3 * (m : R)
        else if i.1 = 3 then 2
        else 0 :=
  rfl

/-- Pointwise evaluation of `singularityLeftKernelVec`. -/
theorem singularityLeftKernelVec_apply (R : Type*) [Ring R] (m : ℕ)
    (i : Fin (Nat.divisors m).card) :
    singularityLeftKernelVec R m i =
      if i.1 = 1 then (m : R) ^ 2
      else if i.1 = 2 then -3 * (m : R)
      else if i.1 = 3 then 2
      else 0 :=
  rfl

/-- Entry `0` of `singularityLeftKernelVec` vanishes. -/
@[simp]
theorem singularityLeftKernelVec_zero (R : Type*) [Ring R] {m : ℕ}
    (h0 : 0 < (Nat.divisors m).card) :
    singularityLeftKernelVec R m ⟨0, h0⟩ = 0 := by
  simp [singularityLeftKernelVec_apply]

/-- Entry `1` of `singularityLeftKernelVec` equals `m^2`. -/
@[simp]
theorem singularityLeftKernelVec_one (R : Type*) [Ring R] {m : ℕ}
    (h1 : 1 < (Nat.divisors m).card) :
    singularityLeftKernelVec R m ⟨1, h1⟩ = (m : R) ^ 2 := by
  simp [singularityLeftKernelVec_apply]

/-- Entry `2` of `singularityLeftKernelVec` equals `-3 * m`. -/
@[simp]
theorem singularityLeftKernelVec_two (R : Type*) [Ring R] {m : ℕ}
    (h2 : 2 < (Nat.divisors m).card) :
    singularityLeftKernelVec R m ⟨2, h2⟩ = -3 * (m : R) := by
  simp [singularityLeftKernelVec_apply]

/-- Entry `3` of `singularityLeftKernelVec` equals `2`. -/
@[simp]
theorem singularityLeftKernelVec_three (R : Type*) [Ring R] {m : ℕ}
    (h3 : 3 < (Nat.divisors m).card) :
    singularityLeftKernelVec R m ⟨3, h3⟩ = 2 := by
  simp [singularityLeftKernelVec_apply]

/-- Entries of `singularityLeftKernelVec` at index `4 ≤ i.1` vanish. -/
@[simp]
theorem singularityLeftKernelVec_of_four_le (R : Type*) [Ring R] {m : ℕ}
    {i : Fin (Nat.divisors m).card} (hi : 4 ≤ i.1) :
    singularityLeftKernelVec R m i = 0 := by
  rw [singularityLeftKernelVec_apply]
  split_ifs <;> first | rfl | omega

/-- Functoriality of `singularityLeftKernelVec` under a ring homomorphism. -/
theorem singularityLeftKernelVec_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (m : ℕ) :
    f ∘ singularityLeftKernelVec R m = singularityLeftKernelVec S m := by
  ext i
  simp only [Function.comp_apply, singularityLeftKernelVec_apply]
  split_ifs <;> simp [map_ofNat]

/-- `singularityLeftKernelVec R m` is nonzero whenever `4 ≤ d(m)` and `(2 : R) ≠ 0`. -/
theorem singularityLeftKernelVec_ne_zero {R : Type*} [Ring R] {m : ℕ} (h2 : (2 : R) ≠ 0)
    (hd : 4 ≤ (Nat.divisors m).card) :
    singularityLeftKernelVec R m ≠ 0 := by
  intro hzero
  have h3 := congrFun hzero ⟨3, lt_of_lt_of_le (by decide) hd⟩
  rw [singularityLeftKernelVec_three, Pi.zero_apply] at h3
  exact h2 h3

/-- `singularityLeftKernelVec R m` is nonzero over any characteristic-zero ring when `4 ≤ d(m)`. -/
theorem singularityLeftKernelVec_ne_zero_of_charZero {R : Type*} [Ring R] [CharZero R]
    {m : ℕ} (hd : 4 ≤ (Nat.divisors m).card) :
    singularityLeftKernelVec R m ≠ 0 :=
  singularityLeftKernelVec_ne_zero (by norm_num) hd

private lemma singularityLeftKernelVec_vecMul_akulaHiaryMatrix_int {m : ℕ}
    (hd : 4 ≤ (Nat.divisors m).card) :
    singularityLeftKernelVec ℤ m ᵥ* akulaHiaryMatrix ℤ m = 0 := by
  ext j
  rw [Pi.zero_apply, Matrix.vecMul, dotProduct]
  have h1 : 1 < (Nat.divisors m).card := by omega
  have h2 : 2 < (Nat.divisors m).card := by omega
  have h3 : 3 < (Nat.divisors m).card := by omega
  let i1 : Fin (Nat.divisors m).card := ⟨1, h1⟩
  let i2 : Fin (Nat.divisors m).card := ⟨2, h2⟩
  let i3 : Fin (Nat.divisors m).card := ⟨3, h3⟩
  let S : Finset (Fin (Nat.divisors m).card) := {i1, i2, i3}
  have hsub :
      ∑ i : Fin (Nat.divisors m).card,
          singularityLeftKernelVec ℤ m i * akulaHiaryMatrix ℤ m i j =
        ∑ i ∈ S, singularityLeftKernelVec ℤ m i * akulaHiaryMatrix ℤ m i j := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_).symm
    have hi1 : i ≠ i1 := fun h ↦ hiS (by simp [S, h])
    have hi2 : i ≠ i2 := fun h ↦ hiS (by simp [S, h])
    have hi3 : i ≠ i3 := fun h ↦ hiS (by simp [S, h])
    have hval1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    have hval2 : i.1 ≠ 2 := fun h ↦ hi2 (Fin.ext h)
    have hval3 : i.1 ≠ 3 := fun h ↦ hi3 (Fin.ext h)
    rw [singularityLeftKernelVec_apply]
    split_ifs <;> simp_all
  have h12 : i1 ∉ ({i2, i3} : Finset (Fin (Nat.divisors m).card)) := by
    simp [i1, i2, i3, Fin.ext_iff]
  have h23 : i2 ∉ ({i3} : Finset (Fin (Nat.divisors m).card)) := by
    simp [i2, i3, Fin.ext_iff]
  rw [hsub, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
  simp only [i1, i2, i3, singularityLeftKernelVec_one, singularityLeftKernelVec_two,
    singularityLeftKernelVec_three, ← add_assoc]
  have hne : (12 * (divisorAt m j : ℤ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr (divisorAt_ne_zero m j))
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  have hr1 := akulaHiaryMatrix_row_one (R := ℤ) h1 j
  have hr2 := akulaHiaryMatrix_row_two (R := ℤ) h2 j
  have hr3 := akulaHiaryMatrix_row_three (R := ℤ) h3 j
  calc
    12 * (divisorAt m j : ℤ) *
        ((m : ℤ) ^ 2 * akulaHiaryMatrix ℤ m ⟨1, h1⟩ j +
          (-3 * (m : ℤ)) * akulaHiaryMatrix ℤ m ⟨2, h2⟩ j +
          2 * akulaHiaryMatrix ℤ m ⟨3, h3⟩ j)
        = 6 * (m : ℤ) ^ 2 * (2 * (divisorAt m j : ℤ) * akulaHiaryMatrix ℤ m ⟨1, h1⟩ j) -
            6 * (m : ℤ) * (6 * (divisorAt m j : ℤ) * akulaHiaryMatrix ℤ m ⟨2, h2⟩ j) +
            6 * (4 * (divisorAt m j : ℤ) * akulaHiaryMatrix ℤ m ⟨3, h3⟩ j) := by ring
    _ = 6 * (m : ℤ) ^ 2 * ((m : ℤ) * ((m : ℤ) + (divisorAt m j : ℤ))) -
          6 * (m : ℤ) *
            ((m : ℤ) * ((m : ℤ) + (divisorAt m j : ℤ)) *
              (2 * (m : ℤ) + (divisorAt m j : ℤ))) +
          6 * ((m : ℤ) ^ 2 * ((m : ℤ) + (divisorAt m j : ℤ)) ^ 2) := by
          rw [hr1, hr2, hr3]
    _ = 0 := by ring

/-- `singularityLeftKernelVec R m` lies in the left kernel of `akulaHiaryMatrix R m` for every
commutative ring `R` whenever `4 ≤ d(m)`. -/
theorem singularityLeftKernelVec_vecMul_akulaHiaryMatrix {R : Type*} [CommRing R] {m : ℕ}
    (hd : 4 ≤ (Nat.divisors m).card) :
    singularityLeftKernelVec R m ᵥ* akulaHiaryMatrix R m = 0 := by
  have hint := singularityLeftKernelVec_vecMul_akulaHiaryMatrix_int hd
  ext j
  have hj := congrArg (Int.castRingHom R) (congrFun hint j)
  rw [Pi.zero_apply, map_zero] at hj
  rw [Pi.zero_apply, ← hj, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  have h1 : (Int.castRingHom R) (singularityLeftKernelVec ℤ m i) =
      singularityLeftKernelVec R m i :=
    congrFun (singularityLeftKernelVec_map (Int.castRingHom R) m) i
  have h2 : (Int.castRingHom R) (akulaHiaryMatrix ℤ m i j) = akulaHiaryMatrix R m i j :=
    congrFun (congrFun (akulaHiaryMatrix_map (Int.castRingHom R) m) i) j
  rw [h1, h2]

/-- Whenever `4 ≤ d(m)`, the matrix `akulaHiaryMatrix R m` is singular over every commutative ring
`R`. -/
theorem akulaHiaryMatrix_det_eq_zero_of_four_le {R : Type*} [CommRing R] {m : ℕ}
    (hd : 4 ≤ (Nat.divisors m).card) :
    (akulaHiaryMatrix R m).det = 0 := by
  have hdetZ : (akulaHiaryMatrix ℤ m).det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    exact ⟨singularityLeftKernelVec ℤ m,
      singularityLeftKernelVec_ne_zero (by norm_num) hd,
      singularityLeftKernelVec_vecMul_akulaHiaryMatrix hd⟩
  rw [← akulaHiaryMatrix_map (Int.castRingHom R) m, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    hdetZ, map_zero]

/-- Whenever `4 ≤ d(m)` over an integral domain `R`, there exists a nonzero vector `a` in the
right kernel of `akulaHiaryMatrix R m`. -/
theorem exists_ne_zero_akulaHiaryMatrix_mulVec_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hd : 4 ≤ (Nat.divisors m).card) :
    ∃ a : Fin (Nat.divisors m).card → R, a ≠ 0 ∧ akulaHiaryMatrix R m *ᵥ a = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (akulaHiaryMatrix_det_eq_zero_of_four_le hd)

/-- Whenever `4 ≤ d(m)` over an integral domain `R`, there exists a nonzero vector `a` whose
induced periodic weights `divisorWeightsVec m a` satisfy `VanishesLowMoments m`. -/
theorem exists_ne_zero_vanishesLowMoments_of_four_le {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (hd : 4 ≤ (Nat.divisors m).card) :
    ∃ a : Fin (Nat.divisors m).card → R,
      a ≠ 0 ∧ VanishesLowMoments m (divisorWeightsVec m a) := by
  rcases exists_ne_zero_akulaHiaryMatrix_mulVec_eq_zero (R := R) hd with ⟨a, ha0, ha⟩
  exact ⟨a, ha0, vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero ha⟩

/-- Whenever `1 ≤ m` and `4 ≤ d(m)` over an integral domain `R`, there exists a nonzero vector `a`
such that both `a` and `divisorWeightsVec m a` are nonzero, `akulaHiaryMatrix R m *ᵥ a = 0`, and
`VanishesLowMoments m (divisorWeightsVec m a)`. -/
theorem exists_ne_zero_divisorWeightsVec_vanishesLowMoments_of_four_le
    {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (hm : 1 ≤ m) (hd : 4 ≤ (Nat.divisors m).card) :
    ∃ a : Fin (Nat.divisors m).card → R,
      a ≠ 0 ∧ divisorWeightsVec m a ≠ 0 ∧ akulaHiaryMatrix R m *ᵥ a = 0 ∧
        VanishesLowMoments m (divisorWeightsVec m a) := by
  rcases exists_ne_zero_akulaHiaryMatrix_mulVec_eq_zero (R := R) hd with ⟨a, ha0, ha⟩
  exact ⟨a, ha0, divisorWeightsVec_ne_zero hm ha0, ha,
    vanishesLowMoments_divisorWeightsVec_of_mulVec_eq_zero ha⟩

/-! ### Classification of `d(m) < 4` and nonsingularity for `m = 1`, `p`, `p^2` -/

/-- For `m = 1`, `(Nat.divisors 1).card = 1`. -/
theorem card_divisors_one : (Nat.divisors 1).card = 1 := by
  simp

/-- For `m = 1`, the unique divisor is `divisorAt 1 0 = 1`. -/
theorem divisorAt_one_zero (h0 : 0 < (Nat.divisors 1).card) :
    divisorAt 1 ⟨0, h0⟩ = 1 :=
  divisorAt_zero le_rfl h0

/-- For `m = 1`, the `1 × 1` matrix `akulaHiaryMatrix R 1` has determinant `1`. -/
theorem akulaHiaryMatrix_one_det (R : Type*) [CommRing R] :
    (akulaHiaryMatrix R 1).det = 1 := by
  let e : Fin 1 ≃ Fin (Nat.divisors 1).card := finCongr card_divisors_one.symm
  rw [← Matrix.det_submatrix_equiv_self e (akulaHiaryMatrix R 1), Matrix.det_fin_one]
  change akulaHiaryMatrix R 1 (e 0) (e 0) = 1
  have h0 : 0 < (Nat.divisors 1).card := by simp
  have he0 : e 0 = ⟨0, h0⟩ := Fin.ext rfl
  rw [he0, akulaHiaryMatrix_row_zero h0 ⟨0, h0⟩, divisorAt_one_zero h0]
  simp

/-- For `m = 1`, `akulaHiaryMatrix R 1` is nonsingular over any nontrivial commutative ring. -/
theorem akulaHiaryMatrix_one_det_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (akulaHiaryMatrix R 1).det ≠ 0 := by
  rw [akulaHiaryMatrix_one_det]
  exact one_ne_zero

/-- For a prime `p`, `(Nat.divisors p).card = 2`. -/
theorem card_divisors_prime {p : ℕ} (hp : Nat.Prime p) : (Nat.divisors p).card = 2 := by
  rw [hp.divisors, Finset.card_pair (Ne.symm hp.ne_one)]

/-- For a prime `p`, `divisorAt p 0 = 1`. -/
theorem divisorAt_prime_zero {p : ℕ} (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors p).card) :
    divisorAt p ⟨0, h0⟩ = 1 :=
  divisorAt_zero hp.one_le h0

/-- For a prime `p`, `divisorAt p 1 = p`. -/
theorem divisorAt_prime_one {p : ℕ} (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors p).card) :
    divisorAt p ⟨1, h1⟩ = p := by
  have hl : ([1, p] : List ℕ).Pairwise (· < ·) := by
    simp [hp.one_lt]
  have hset : ([1, p] : List ℕ).toFinset = Nat.divisors p := by
    rw [hp.divisors]
    ext x
    simp
  have hlen : (Nat.divisors p).card = ([1, p] : List ℕ).length := by
    simpa using card_divisors_prime hp
  simpa using divisorAt_eq_of_sorted_toFinset hl hset hlen ⟨1, h1⟩

private lemma akulaHiaryMatrix_prime_entry_one_one_ring (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors p).card) :
    akulaHiaryMatrix R p ⟨1, h1⟩ ⟨1, h1⟩ = (p : R) := by
  rw [akulaHiaryMatrix_apply, divisorAt_prime_one hp h1, Nat.div_self hp.pos]
  simp

/-- Entry `(0, 0)` of `akulaHiaryMatrix K p` equals `p`. -/
theorem akulaHiaryMatrix_prime_entry_zero_zero (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors p).card) :
    akulaHiaryMatrix K p ⟨0, h0⟩ ⟨0, h0⟩ = (p : K) := by
  rw [akulaHiaryMatrix_row_zero_div h0 ⟨0, h0⟩, divisorAt_prime_zero hp h0]
  simp

/-- Entry `(0, 1)` of `akulaHiaryMatrix K p` equals `1`. -/
theorem akulaHiaryMatrix_prime_entry_zero_one (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors p).card) (h1 : 1 < (Nat.divisors p).card) :
    akulaHiaryMatrix K p ⟨0, h0⟩ ⟨1, h1⟩ = 1 := by
  rw [akulaHiaryMatrix_row_zero_div h0 ⟨1, h1⟩, divisorAt_prime_one hp h1]
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact div_self hp0

/-- Entry `(1, 0)` of `akulaHiaryMatrix K p` equals `p * (p + 1) / 2`. -/
theorem akulaHiaryMatrix_prime_entry_one_zero (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors p).card) (h1 : 1 < (Nat.divisors p).card) :
    akulaHiaryMatrix K p ⟨1, h1⟩ ⟨0, h0⟩ = (p : K) * ((p : K) + 1) / 2 := by
  rw [akulaHiaryMatrix_row_one_div h1 ⟨0, h0⟩, divisorAt_prime_zero hp h0]
  simp

/-- Entry `(1, 1)` of `akulaHiaryMatrix K p` equals `p`. -/
theorem akulaHiaryMatrix_prime_entry_one_one (K : Type*) [Field K] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors p).card) :
    akulaHiaryMatrix K p ⟨1, h1⟩ ⟨1, h1⟩ = (p : K) :=
  akulaHiaryMatrix_prime_entry_one_one_ring K hp h1

/-- Explicit `2 × 2` matrix identification for `akulaHiaryMatrix K p` when `p` is prime. -/
theorem akulaHiaryMatrix_prime_submatrix_eq (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K p).submatrix (finCongr (card_divisors_prime hp).symm)
        (finCongr (card_divisors_prime hp).symm) =
      !![(p : K), 1; (p : K) * ((p : K) + 1) / 2, (p : K)] := by
  have hcard : (Nat.divisors p).card = 2 := card_divisors_prime hp
  have h0 : 0 < (Nat.divisors p).card := by omega
  have h1 : 1 < (Nat.divisors p).card := by omega
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.submatrix_apply, finCongr_apply]
  · exact akulaHiaryMatrix_prime_entry_zero_zero K hp h0
  · exact akulaHiaryMatrix_prime_entry_zero_one K hp h0 h1
  · exact akulaHiaryMatrix_prime_entry_one_zero K hp h0 h1
  · exact akulaHiaryMatrix_prime_entry_one_one K hp h1

/-- Scaled determinant identity `2 * det(A) = p * (p - 1)` for a prime `p` over any commutative
ring. -/
theorem two_mul_akulaHiaryMatrix_prime_det (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) :
    2 * (akulaHiaryMatrix R p).det = (p : R) * ((p : R) - 1) := by
  have hcard : (Nat.divisors p).card = 2 := card_divisors_prime hp
  have h0 : 0 < (Nat.divisors p).card := by omega
  have h1 : 1 < (Nat.divisors p).card := by omega
  let e : Fin 2 ≃ Fin (Nat.divisors p).card := finCongr hcard.symm
  rw [← Matrix.det_submatrix_equiv_self e (akulaHiaryMatrix R p), Matrix.det_fin_two]
  change 2 * (akulaHiaryMatrix R p (e 0) (e 0) * akulaHiaryMatrix R p (e 1) (e 1) -
    akulaHiaryMatrix R p (e 0) (e 1) * akulaHiaryMatrix R p (e 1) (e 0)) = (p : R) * ((p : R) - 1)
  have he0 : e 0 = ⟨0, h0⟩ := Fin.ext rfl
  have he1 : e 1 = ⟨1, h1⟩ := Fin.ext rfl
  rw [he0, he1]
  have h00 : akulaHiaryMatrix R p ⟨0, h0⟩ ⟨0, h0⟩ = (p : R) := by
    rw [akulaHiaryMatrix_row_zero h0 ⟨0, h0⟩, divisorAt_prime_zero hp h0]
    simp
  have h01 : akulaHiaryMatrix R p ⟨0, h0⟩ ⟨1, h1⟩ = 1 := by
    rw [akulaHiaryMatrix_row_zero h0 ⟨1, h1⟩, divisorAt_prime_one hp h1,
      Nat.div_self hp.pos]
    simp
  have h11 : akulaHiaryMatrix R p ⟨1, h1⟩ ⟨1, h1⟩ = (p : R) :=
    akulaHiaryMatrix_prime_entry_one_one_ring R hp h1
  have h10 : 2 * akulaHiaryMatrix R p ⟨1, h1⟩ ⟨0, h0⟩ = (p : R) * ((p : R) + 1) := by
    have hr := akulaHiaryMatrix_row_one (R := R) h1 ⟨0, h0⟩
    rw [divisorAt_prime_zero hp h0, Nat.cast_one, mul_one] at hr
    exact hr
  rw [h00, h01, h11]
  calc
    2 * ((p : R) * (p : R) - 1 * akulaHiaryMatrix R p ⟨1, h1⟩ ⟨0, h0⟩)
        = 2 * (p : R) ^ 2 - (2 * akulaHiaryMatrix R p ⟨1, h1⟩ ⟨0, h0⟩) := by ring
    _ = 2 * (p : R) ^ 2 - (p : R) * ((p : R) + 1) := by rw [h10]
    _ = (p : R) * ((p : R) - 1) := by ring

/-- Exact determinant formula `det(A) = p * (p - 1) / 2` for a prime `p` over a field of
characteristic zero. -/
theorem akulaHiaryMatrix_prime_det (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K p).det = (p : K) * ((p : K) - 1) / 2 := by
  rw [eq_div_iff two_ne_zero, mul_comm]
  exact two_mul_akulaHiaryMatrix_prime_det K hp

/-- For a prime `p`, `akulaHiaryMatrix K p` is nonsingular over any field of characteristic zero. -/
theorem akulaHiaryMatrix_prime_det_ne_zero (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K p).det ≠ 0 := by
  rw [akulaHiaryMatrix_prime_det K hp]
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : K) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  exact div_ne_zero (mul_ne_zero hp0 hp1) two_ne_zero

/-- For a prime `p`, `(Nat.divisors (p ^ 2)).card = 3`. -/
theorem card_divisors_prime_sq {p : ℕ} (hp : Nat.Prime p) :
    (Nat.divisors (p ^ 2)).card = 3 := by
  rw [Nat.divisors_prime_pow hp 2, Finset.card_map, Finset.card_range]

/-- For a prime `p`, `divisorAt (p ^ 2) 0 = 1`. -/
theorem divisorAt_prime_sq_zero {p : ℕ} (hp : Nat.Prime p)
    (h0 : 0 < (Nat.divisors (p ^ 2)).card) :
    divisorAt (p ^ 2) ⟨0, h0⟩ = 1 :=
  divisorAt_zero (Nat.one_le_pow 2 p hp.pos) h0

/-- For a prime `p`, `divisorAt (p ^ 2) 1 = p`. -/
theorem divisorAt_prime_sq_one {p : ℕ} (hp : Nat.Prime p)
    (h1 : 1 < (Nat.divisors (p ^ 2)).card) :
    divisorAt (p ^ 2) ⟨1, h1⟩ = p := by
  have hl : ([1, p, p ^ 2] : List ℕ).Pairwise (· < ·) := by
    have hp1 : 1 < p := hp.one_lt
    have hp2 : p < p ^ 2 := by nlinarith
    simp [hp1, hp2, hp1.trans hp2]
  have hset : ([1, p, p ^ 2] : List ℕ).toFinset = Nat.divisors (p ^ 2) := by
    rw [Nat.divisors_prime_pow hp 2, show Finset.range (2 + 1) = {0, 1, 2} by decide]
    ext x
    simp [or_left_comm]
  have hlen : (Nat.divisors (p ^ 2)).card = ([1, p, p ^ 2] : List ℕ).length := by
    simpa using card_divisors_prime_sq hp
  simpa using divisorAt_eq_of_sorted_toFinset hl hset hlen ⟨1, h1⟩

/-- For a prime `p`, `divisorAt (p ^ 2) 2 = p ^ 2`. -/
theorem divisorAt_prime_sq_two {p : ℕ} (hp : Nat.Prime p)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    divisorAt (p ^ 2) ⟨2, h2⟩ = p ^ 2 := by
  have hl : ([1, p, p ^ 2] : List ℕ).Pairwise (· < ·) := by
    have hp1 : 1 < p := hp.one_lt
    have hp2 : p < p ^ 2 := by nlinarith
    simp [hp1, hp2, hp1.trans hp2]
  have hset : ([1, p, p ^ 2] : List ℕ).toFinset = Nat.divisors (p ^ 2) := by
    rw [Nat.divisors_prime_pow hp 2, show Finset.range (2 + 1) = {0, 1, 2} by decide]
    ext x
    simp [or_left_comm]
  have hlen : (Nat.divisors (p ^ 2)).card = ([1, p, p ^ 2] : List ℕ).length := by
    simpa using card_divisors_prime_sq hp
  simpa using divisorAt_eq_of_sorted_toFinset hl hset hlen ⟨2, h2⟩

private lemma akulaHiaryMatrix_prime_sq_entry_zero_two_ring (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors (p ^ 2)).card)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix R (p ^ 2) ⟨0, h0⟩ ⟨2, h2⟩ = 1 := by
  rw [akulaHiaryMatrix_row_zero h0 ⟨2, h2⟩, divisorAt_prime_sq_two hp h2,
    Nat.div_self (pow_pos hp.pos 2)]
  simp

private lemma akulaHiaryMatrix_prime_sq_entry_one_two_ring (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors (p ^ 2)).card)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix R (p ^ 2) ⟨1, h1⟩ ⟨2, h2⟩ = (p : R) ^ 2 := by
  rw [akulaHiaryMatrix_apply, divisorAt_prime_sq_two hp h2, Nat.div_self (pow_pos hp.pos 2)]
  simp

private lemma akulaHiaryMatrix_prime_sq_entry_two_two_ring (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix R (p ^ 2) ⟨2, h2⟩ ⟨2, h2⟩ = (p : R) ^ 4 := by
  rw [akulaHiaryMatrix_apply, divisorAt_prime_sq_two hp h2, Nat.div_self (pow_pos hp.pos 2)]
  simp [Finset.Icc_self]
  ring

private lemma two_mul_akulaHiaryMatrix_prime_sq_entry_one_one_ring (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors (p ^ 2)).card) :
    2 * akulaHiaryMatrix R (p ^ 2) ⟨1, h1⟩ ⟨1, h1⟩ = (p : R) ^ 2 * ((p : R) + 1) := by
  rw [akulaHiaryMatrix_apply, divisorAt_prime_sq_one hp h1]
  have hdiv : p ^ 2 / p = p := by
    rw [sq]
    exact Nat.mul_div_cancel_left p hp.pos
  rw [hdiv]
  have hsum : 2 * ∑ n ∈ Finset.Icc 1 p, (n : R) = (p : R) * ((p : R) + 1) := by
    simpa using congrArg (Nat.cast : ℕ → R) (two_mul_sum_Icc p)
  have hcast :
      ∑ n ∈ Finset.Icc 1 p, ((p * n : ℕ) : R) ^ 1 = (p : R) * ∑ n ∈ Finset.Icc 1 p, (n : R) := by
    simp [Nat.cast_mul, Finset.mul_sum]
  rw [hcast]
  calc
    2 * ((p : R) * ∑ n ∈ Finset.Icc 1 p, (n : R))
        = (p : R) * (2 * ∑ n ∈ Finset.Icc 1 p, (n : R)) := by ring
    _ = (p : R) * ((p : R) * ((p : R) + 1)) := by rw [hsum]
    _ = (p : R) ^ 2 * ((p : R) + 1) := by ring

private lemma six_mul_akulaHiaryMatrix_prime_sq_entry_two_one_ring (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors (p ^ 2)).card)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    6 * akulaHiaryMatrix R (p ^ 2) ⟨2, h2⟩ ⟨1, h1⟩ =
      (p : R) ^ 3 * ((p : R) + 1) * (2 * (p : R) + 1) := by
  rw [akulaHiaryMatrix_apply, divisorAt_prime_sq_one hp h1]
  have hdiv : p ^ 2 / p = p := by
    rw [sq]
    exact Nat.mul_div_cancel_left p hp.pos
  rw [hdiv]
  have hsum :
      6 * ∑ n ∈ Finset.Icc 1 p, (n : R) ^ 2 = (p : R) * ((p : R) + 1) * (2 * (p : R) + 1) := by
    simpa using congrArg (Nat.cast : ℕ → R) (six_mul_sum_Icc_sq p)
  have hcast :
      ∑ n ∈ Finset.Icc 1 p, ((p * n : ℕ) : R) ^ 2 =
        (p : R) ^ 2 * ∑ n ∈ Finset.Icc 1 p, (n : R) ^ 2 := by
    simp [Nat.cast_mul, mul_pow, Finset.mul_sum]
  rw [hcast]
  calc
    6 * ((p : R) ^ 2 * ∑ n ∈ Finset.Icc 1 p, (n : R) ^ 2)
        = (p : R) ^ 2 * (6 * ∑ n ∈ Finset.Icc 1 p, (n : R) ^ 2) := by ring
    _ = (p : R) ^ 2 * ((p : R) * ((p : R) + 1) * (2 * (p : R) + 1)) := by rw [hsum]
    _ = (p : R) ^ 3 * ((p : R) + 1) * (2 * (p : R) + 1) := by ring

/-- Entry `(0, 0)` of `akulaHiaryMatrix K (p ^ 2)` equals `p ^ 2`. -/
theorem akulaHiaryMatrix_prime_sq_entry_zero_zero (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨0, h0⟩ ⟨0, h0⟩ = (p : K) ^ 2 := by
  rw [akulaHiaryMatrix_row_zero_div h0 ⟨0, h0⟩, divisorAt_prime_sq_zero hp h0]
  simp

/-- Entry `(0, 1)` of `akulaHiaryMatrix K (p ^ 2)` equals `p`. -/
theorem akulaHiaryMatrix_prime_sq_entry_zero_one (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors (p ^ 2)).card)
    (h1 : 1 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨0, h0⟩ ⟨1, h1⟩ = (p : K) := by
  rw [akulaHiaryMatrix_row_zero_div h0 ⟨1, h1⟩, divisorAt_prime_sq_one hp h1]
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  field_simp

/-- Entry `(0, 2)` of `akulaHiaryMatrix K (p ^ 2)` equals `1`. -/
theorem akulaHiaryMatrix_prime_sq_entry_zero_two (K : Type*) [Field K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors (p ^ 2)).card)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨0, h0⟩ ⟨2, h2⟩ = 1 :=
  akulaHiaryMatrix_prime_sq_entry_zero_two_ring K hp h0 h2

/-- Entry `(1, 0)` of `akulaHiaryMatrix K (p ^ 2)` equals `p ^ 2 * (p ^ 2 + 1) / 2`. -/
theorem akulaHiaryMatrix_prime_sq_entry_one_zero (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors (p ^ 2)).card)
    (h1 : 1 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨1, h1⟩ ⟨0, h0⟩ = (p : K) ^ 2 * ((p : K) ^ 2 + 1) / 2 := by
  rw [akulaHiaryMatrix_row_one_div h1 ⟨0, h0⟩, divisorAt_prime_sq_zero hp h0]
  push_cast
  ring

/-- Entry `(1, 1)` of `akulaHiaryMatrix K (p ^ 2)` equals `p * (p * (p + 1) / 2)`. -/
theorem akulaHiaryMatrix_prime_sq_entry_one_one (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨1, h1⟩ ⟨1, h1⟩ = (p : K) * ((p : K) * ((p : K) + 1) / 2) := by
  have h := two_mul_akulaHiaryMatrix_prime_sq_entry_one_one_ring K hp h1
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  rw [h]
  ring

/-- Entry `(1, 2)` of `akulaHiaryMatrix K (p ^ 2)` equals `p ^ 2`. -/
theorem akulaHiaryMatrix_prime_sq_entry_one_two (K : Type*) [Field K] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors (p ^ 2)).card)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨1, h1⟩ ⟨2, h2⟩ = (p : K) ^ 2 :=
  akulaHiaryMatrix_prime_sq_entry_one_two_ring K hp h1 h2

/-- Entry `(2, 0)` of `akulaHiaryMatrix K (p ^ 2)` equals
`p ^ 2 * (p ^ 2 + 1) * (2 * p ^ 2 + 1) / 6`. -/
theorem akulaHiaryMatrix_prime_sq_entry_two_zero (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h0 : 0 < (Nat.divisors (p ^ 2)).card)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨2, h2⟩ ⟨0, h0⟩ =
      (p : K) ^ 2 * ((p : K) ^ 2 + 1) * (2 * (p : K) ^ 2 + 1) / 6 := by
  rw [akulaHiaryMatrix_row_two_div h2 ⟨0, h0⟩, divisorAt_prime_sq_zero hp h0]
  push_cast
  ring

/-- Entry `(2, 1)` of `akulaHiaryMatrix K (p ^ 2)` equals
`p ^ 2 * (p * (p + 1) * (2 * p + 1) / 6)`. -/
theorem akulaHiaryMatrix_prime_sq_entry_two_one (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) (h1 : 1 < (Nat.divisors (p ^ 2)).card)
    (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨2, h2⟩ ⟨1, h1⟩ =
      (p : K) ^ 2 * ((p : K) * ((p : K) + 1) * (2 * (p : K) + 1) / 6) := by
  have h := six_mul_akulaHiaryMatrix_prime_sq_entry_two_one_ring K hp h1 h2
  apply mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0)
  rw [h]
  ring

/-- Entry `(2, 2)` of `akulaHiaryMatrix K (p ^ 2)` equals `p ^ 4`. -/
theorem akulaHiaryMatrix_prime_sq_entry_two_two (K : Type*) [Field K] {p : ℕ}
    (hp : Nat.Prime p) (h2 : 2 < (Nat.divisors (p ^ 2)).card) :
    akulaHiaryMatrix K (p ^ 2) ⟨2, h2⟩ ⟨2, h2⟩ = (p : K) ^ 4 :=
  akulaHiaryMatrix_prime_sq_entry_two_two_ring K hp h2

/-- Explicit `3 × 3` matrix identification for `akulaHiaryMatrix K (p ^ 2)` when `p` is prime. -/
theorem akulaHiaryMatrix_prime_sq_submatrix_eq (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K (p ^ 2)).submatrix (finCongr (card_divisors_prime_sq hp).symm)
        (finCongr (card_divisors_prime_sq hp).symm) =
      !![(p : K) ^ 2, (p : K), 1;
         (p : K) ^ 2 * ((p : K) ^ 2 + 1) / 2, (p : K) * ((p : K) * ((p : K) + 1) / 2), (p : K) ^ 2;
         (p : K) ^ 2 * ((p : K) ^ 2 + 1) * (2 * (p : K) ^ 2 + 1) / 6,
           (p : K) ^ 2 * ((p : K) * ((p : K) + 1) * (2 * (p : K) + 1) / 6), (p : K) ^ 4] := by
  have hcard : (Nat.divisors (p ^ 2)).card = 3 := card_divisors_prime_sq hp
  have h0 : 0 < (Nat.divisors (p ^ 2)).card := by omega
  have h1 : 1 < (Nat.divisors (p ^ 2)).card := by omega
  have h2 : 2 < (Nat.divisors (p ^ 2)).card := by omega
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.submatrix_apply, finCongr_apply]
  · exact akulaHiaryMatrix_prime_sq_entry_zero_zero K hp h0
  · exact akulaHiaryMatrix_prime_sq_entry_zero_one K hp h0 h1
  · exact akulaHiaryMatrix_prime_sq_entry_zero_two K hp h0 h2
  · exact akulaHiaryMatrix_prime_sq_entry_one_zero K hp h0 h1
  · exact akulaHiaryMatrix_prime_sq_entry_one_one K hp h1
  · exact akulaHiaryMatrix_prime_sq_entry_one_two K hp h1 h2
  · exact akulaHiaryMatrix_prime_sq_entry_two_zero K hp h0 h2
  · exact akulaHiaryMatrix_prime_sq_entry_two_one K hp h1 h2
  · exact akulaHiaryMatrix_prime_sq_entry_two_two K hp h2

/-- Scaled determinant identity `12 * det(A) = p^4 * (p^2 - 1) * (p^2 - 2 * p + 1)` for `p^2`
over any commutative ring. -/
theorem twelve_mul_akulaHiaryMatrix_prime_sq_det (R : Type*) [CommRing R] {p : ℕ}
    (hp : Nat.Prime p) :
    12 * (akulaHiaryMatrix R (p ^ 2)).det =
      (p : R) ^ 4 * ((p : R) ^ 2 - 1) * ((p : R) ^ 2 - 2 * (p : R) + 1) := by
  have hcard : (Nat.divisors (p ^ 2)).card = 3 := card_divisors_prime_sq hp
  have h0 : 0 < (Nat.divisors (p ^ 2)).card := by omega
  have h1 : 1 < (Nat.divisors (p ^ 2)).card := by omega
  have h2 : 2 < (Nat.divisors (p ^ 2)).card := by omega
  let e : Fin 3 ≃ Fin (Nat.divisors (p ^ 2)).card := finCongr hcard.symm
  rw [← Matrix.det_submatrix_equiv_self e (akulaHiaryMatrix R (p ^ 2)), Matrix.det_fin_three]
  have he0 : e 0 = ⟨0, h0⟩ := Fin.ext rfl
  have he1 : e 1 = ⟨1, h1⟩ := Fin.ext rfl
  have he2 : e 2 = ⟨2, h2⟩ := Fin.ext rfl
  simp only [Matrix.submatrix_apply, he0, he1, he2]
  have h00 : akulaHiaryMatrix R (p ^ 2) ⟨0, h0⟩ ⟨0, h0⟩ = (p : R) ^ 2 := by
    rw [akulaHiaryMatrix_row_zero h0 ⟨0, h0⟩, divisorAt_prime_sq_zero hp h0]
    simp
  have h01 : akulaHiaryMatrix R (p ^ 2) ⟨0, h0⟩ ⟨1, h1⟩ = (p : R) := by
    rw [akulaHiaryMatrix_row_zero h0 ⟨1, h1⟩, divisorAt_prime_sq_one hp h1]
    have hdiv : p ^ 2 / p = p := by
      rw [sq]
      exact Nat.mul_div_cancel_left p hp.pos
    rw [hdiv]
  have h02 : akulaHiaryMatrix R (p ^ 2) ⟨0, h0⟩ ⟨2, h2⟩ = 1 :=
    akulaHiaryMatrix_prime_sq_entry_zero_two_ring R hp h0 h2
  have h10 :
      2 * akulaHiaryMatrix R (p ^ 2) ⟨1, h1⟩ ⟨0, h0⟩ = (p : R) ^ 2 * ((p : R) ^ 2 + 1) := by
    have hr := akulaHiaryMatrix_row_one (R := R) h1 ⟨0, h0⟩
    rw [divisorAt_prime_sq_zero hp h0, Nat.cast_one, mul_one] at hr
    simpa [Nat.cast_pow] using hr
  have h11 :
      2 * akulaHiaryMatrix R (p ^ 2) ⟨1, h1⟩ ⟨1, h1⟩ = (p : R) ^ 2 * ((p : R) + 1) :=
    two_mul_akulaHiaryMatrix_prime_sq_entry_one_one_ring R hp h1
  have h12 : akulaHiaryMatrix R (p ^ 2) ⟨1, h1⟩ ⟨2, h2⟩ = (p : R) ^ 2 :=
    akulaHiaryMatrix_prime_sq_entry_one_two_ring R hp h1 h2
  have h20 :
      6 * akulaHiaryMatrix R (p ^ 2) ⟨2, h2⟩ ⟨0, h0⟩ =
        (p : R) ^ 2 * ((p : R) ^ 2 + 1) * (2 * (p : R) ^ 2 + 1) := by
    have hr := akulaHiaryMatrix_row_two (R := R) h2 ⟨0, h0⟩
    rw [divisorAt_prime_sq_zero hp h0, Nat.cast_one, mul_one] at hr
    simpa [Nat.cast_pow] using hr
  have h21 :
      6 * akulaHiaryMatrix R (p ^ 2) ⟨2, h2⟩ ⟨1, h1⟩ =
        (p : R) ^ 3 * ((p : R) + 1) * (2 * (p : R) + 1) :=
    six_mul_akulaHiaryMatrix_prime_sq_entry_two_one_ring R hp h1 h2
  have h22 : akulaHiaryMatrix R (p ^ 2) ⟨2, h2⟩ ⟨2, h2⟩ = (p : R) ^ 4 :=
    akulaHiaryMatrix_prime_sq_entry_two_two_ring R hp h2
  set a10 := akulaHiaryMatrix R (p ^ 2) ⟨1, h1⟩ ⟨0, h0⟩
  set a11 := akulaHiaryMatrix R (p ^ 2) ⟨1, h1⟩ ⟨1, h1⟩
  set a20 := akulaHiaryMatrix R (p ^ 2) ⟨2, h2⟩ ⟨0, h0⟩
  set a21 := akulaHiaryMatrix R (p ^ 2) ⟨2, h2⟩ ⟨1, h1⟩
  rw [h00, h01, h02, h12, h22]
  calc
    12 * ((p : R) ^ 2 * a11 * (p : R) ^ 4 - (p : R) ^ 2 * (p : R) ^ 2 * a21 -
        (p : R) * a10 * (p : R) ^ 4 + (p : R) * (p : R) ^ 2 * a20 +
        1 * a10 * a21 - 1 * a11 * a20)
        = 6 * (p : R) ^ 6 * (2 * a11) - 2 * (p : R) ^ 4 * (6 * a21) -
            6 * (p : R) ^ 5 * (2 * a10) + 2 * (p : R) ^ 3 * (6 * a20) +
            (2 * a10) * (6 * a21) - (2 * a11) * (6 * a20) := by ring
    _ = 6 * (p : R) ^ 6 * ((p : R) ^ 2 * ((p : R) + 1)) -
          2 * (p : R) ^ 4 * ((p : R) ^ 3 * ((p : R) + 1) * (2 * (p : R) + 1)) -
          6 * (p : R) ^ 5 * ((p : R) ^ 2 * ((p : R) ^ 2 + 1)) +
          2 * (p : R) ^ 3 * ((p : R) ^ 2 * ((p : R) ^ 2 + 1) * (2 * (p : R) ^ 2 + 1)) +
          ((p : R) ^ 2 * ((p : R) ^ 2 + 1)) * ((p : R) ^ 3 * ((p : R) + 1) * (2 * (p : R) + 1)) -
          ((p : R) ^ 2 * ((p : R) + 1)) *
            ((p : R) ^ 2 * ((p : R) ^ 2 + 1) * (2 * (p : R) ^ 2 + 1)) := by
          rw [h10, h11, h20, h21]
    _ = (p : R) ^ 4 * ((p : R) ^ 2 - 1) * ((p : R) ^ 2 - 2 * (p : R) + 1) := by ring

/-- Exact determinant formula `det(A) = (p^4 / 12) * (p^2 - 1) * (p^2 - 2 * p + 1)` for `p^2` over
a field of characteristic zero. -/
theorem akulaHiaryMatrix_prime_sq_det (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K (p ^ 2)).det =
      (p : K) ^ 4 / 12 * ((p : K) ^ 2 - 1) * ((p : K) ^ 2 - 2 * (p : K) + 1) := by
  apply mul_left_cancel₀ (by norm_num : (12 : K) ≠ 0)
  rw [twelve_mul_akulaHiaryMatrix_prime_sq_det K hp]
  ring

/-- Factored quartic determinant formula `det(A) = (p^4 / 12) * (p^4 - 2 * p^3 + 2 * p - 1)` for
`p^2` over a field of characteristic zero. -/
theorem akulaHiaryMatrix_prime_sq_det_factor (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K (p ^ 2)).det =
      (p : K) ^ 4 / 12 * ((p : K) ^ 4 - 2 * (p : K) ^ 3 + 2 * (p : K) - 1) := by
  rw [akulaHiaryMatrix_prime_sq_det K hp]
  ring

/-- Expanded polynomial determinant formula `det(A) = p^8 / 12 - p^7 / 6 + p^5 / 6 - p^4 / 12` for
`p^2` over a field of characteristic zero. -/
theorem akulaHiaryMatrix_prime_sq_det_poly (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K (p ^ 2)).det =
      (p : K) ^ 8 / 12 - (p : K) ^ 7 / 6 + (p : K) ^ 5 / 6 - (p : K) ^ 4 / 12 := by
  rw [akulaHiaryMatrix_prime_sq_det K hp]
  ring

/-- For a prime `p`, `akulaHiaryMatrix K (p ^ 2)` is nonsingular over any field of characteristic
zero. -/
theorem akulaHiaryMatrix_prime_sq_det_ne_zero (K : Type*) [Field K] [CharZero K] {p : ℕ}
    (hp : Nat.Prime p) :
    (akulaHiaryMatrix K (p ^ 2)).det ≠ 0 := by
  rw [akulaHiaryMatrix_prime_sq_det K hp]
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp1 : (p : K) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hpsq1 : (p : K) ^ 2 - 1 ≠ 0 := by
    have hnat : p ^ 2 ≠ 1 := by nlinarith [hp.two_le]
    exact sub_ne_zero.mpr (by exact_mod_cast hnat)
  have hquad : (p : K) ^ 2 - 2 * (p : K) + 1 ≠ 0 := by
    have hfac : (p : K) ^ 2 - 2 * (p : K) + 1 = ((p : K) - 1) ^ 2 := by ring
    rw [hfac]
    exact pow_ne_zero 2 hp1
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 4 hp0) (by norm_num)) hpsq1) hquad

/-- Classification of positive integers `m` with fewer than `4` positive divisors:
`d(m) < 4 ↔ m = 1 ∨ Nat.Prime m ∨ ∃ p, Nat.Prime p ∧ m = p^2`. -/
theorem card_divisors_lt_four_iff {m : ℕ} (hm : 1 ≤ m) :
    (Nat.divisors m).card < 4 ↔ m = 1 ∨ Nat.Prime m ∨ ∃ p : ℕ, Nat.Prime p ∧ m = p ^ 2 := by
  constructor
  · intro hd
    have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
    have hcard : (Nat.divisors m).card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
      Nat.card_divisors hm0
    by_cases hemp : m.primeFactors = ∅
    · left
      have hprod := Nat.prod_primeFactors_pow_factorization hm0
      rw [hemp, Finset.prod_empty] at hprod
      exact hprod
    · have hne : m.primeFactors.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      have hcard_le : m.primeFactors.card ≤ 1 := by
        by_contra hgt
        have htwo : 2 ≤ m.primeFactors.card := by omega
        have hge2 : ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p + 1 := by
          intro p hp
          have hpos : 0 < m.factorization p :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm0
              (Nat.dvd_of_mem_primeFactors hp)
          omega
        have hprod_ge : 4 ≤ (Nat.divisors m).card := by
          rw [hcard]
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) htwo
            _ = ∏ _p ∈ m.primeFactors, 2 := by simp
            _ ≤ ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
              Finset.prod_le_prod hge2
        omega
      have hcard_eq : m.primeFactors.card = 1 := Nat.le_antisymm hcard_le hne.card_pos
      rcases Finset.card_eq_one.mp hcard_eq with ⟨p, hp_set⟩
      have hp_mem : p ∈ m.primeFactors := by simp [hp_set]
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
      have hpos : 0 < m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp hm0 (Nat.dvd_of_mem_primeFactors hp_mem)
      have hdiv_eq : (Nat.divisors m).card = m.factorization p + 1 := by
        rw [hcard, hp_set, Finset.prod_singleton]
      have hfac_le : m.factorization p ≤ 2 := by omega
      have hself : m = p ^ m.factorization p := by
        have hprod := Nat.prod_primeFactors_pow_factorization hm0
        rwa [hp_set, Finset.prod_singleton] at hprod
      have hcases : m.factorization p = 1 ∨ m.factorization p = 2 := by omega
      rcases hcases with h1 | h2
      · right
        left
        rw [h1, pow_one] at hself
        rwa [hself]
      · right
        right
        refine ⟨p, hp, ?_⟩
        rw [h2] at hself
        exact hself
  · intro h
    rcases h with rfl | hp | ⟨p, hp, rfl⟩
    · rw [card_divisors_one]
      norm_num
    · rw [card_divisors_prime hp]
      norm_num
    · rw [card_divisors_prime_sq hp]
      norm_num

/-- Whenever `1 ≤ m` and `d(m) < 4`, `akulaHiaryMatrix K m` is nonsingular over any field of
characteristic zero. -/
theorem akulaHiaryMatrix_det_ne_zero_of_lt_four {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) (hd : (Nat.divisors m).card < 4) :
    (akulaHiaryMatrix K m).det ≠ 0 := by
  rcases (card_divisors_lt_four_iff hm).mp hd with rfl | hp | ⟨p, hp, rfl⟩
  · exact akulaHiaryMatrix_one_det_ne_zero K
  · exact akulaHiaryMatrix_prime_det_ne_zero K hp
  · exact akulaHiaryMatrix_prime_sq_det_ne_zero K hp

/-- Full singularity characterization: for `1 ≤ m` and any field `K` of characteristic zero,
`(akulaHiaryMatrix K m).det = 0 ↔ 4 ≤ (Nat.divisors m).card`. -/
theorem akulaHiaryMatrix_det_eq_zero_iff {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) :
    (akulaHiaryMatrix K m).det = 0 ↔ 4 ≤ (Nat.divisors m).card := by
  constructor
  · intro hdet
    by_contra hlt
    exact akulaHiaryMatrix_det_ne_zero_of_lt_four hm (Nat.lt_of_not_ge hlt) hdet
  · exact akulaHiaryMatrix_det_eq_zero_of_four_le

/-- Nonsingularity characterization: for `1 ≤ m` and any field `K` of characteristic zero,
`(akulaHiaryMatrix K m).det ≠ 0 ↔ (Nat.divisors m).card < 4`. -/
theorem akulaHiaryMatrix_det_ne_zero_iff {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) :
    (akulaHiaryMatrix K m).det ≠ 0 ↔ (Nat.divisors m).card < 4 := by
  rw [ne_eq, akulaHiaryMatrix_det_eq_zero_iff hm, not_le]

/-- Whenever `1 ≤ m` and `d(m) < 4` over a field `K` of characteristic zero, the right kernel of
`akulaHiaryMatrix K m` is trivial. -/
theorem eq_zero_of_akulaHiaryMatrix_mulVec_eq_zero_of_lt_four
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) (hd : (Nat.divisors m).card < 4)
    {a : Fin (Nat.divisors m).card → K} (ha : akulaHiaryMatrix K m *ᵥ a = 0) :
    a = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero (akulaHiaryMatrix_det_ne_zero_of_lt_four hm hd) ha

/-- Whenever `1 ≤ m` and `d(m) < 4` over a field `K` of characteristic zero, no nonzero divisor
coefficient vector `a` produces periodic weights `divisorWeightsVec m a` satisfying
`VanishesLowMoments m`. -/
theorem eq_zero_of_vanishesLowMoments_divisorWeightsVec_of_lt_four
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 1 ≤ m) (hd : (Nat.divisors m).card < 4)
    {a : Fin (Nat.divisors m).card → K} (ha : VanishesLowMoments m (divisorWeightsVec m a)) :
    a = 0 :=
  eq_zero_of_akulaHiaryMatrix_mulVec_eq_zero_of_lt_four hm hd
    (vanishesLowMoments_divisorWeightsVec_iff.mp ha)

end Papers.arxiv_2207_06552
