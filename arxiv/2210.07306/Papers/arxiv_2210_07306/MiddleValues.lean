module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov and Alexey Slizkov,
   "Feynman checkers: number-theoretic properties", arXiv:2210.07306 (main.tex),
   https://arxiv.org/abs/2210.07306v1 (Reviews in Mathematical Physics, 2023,
   DOI: https://doi.org/10.1142/S0129055X23500228). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/


public import Mathlib.Algebra.Polynomial.Coeff
public import Papers.arxiv_2210_07306.BoundaryValues

import Mathlib.Data.Nat.Choose.Basic

/-!
# Feynman Checkers: Middle-Line Polynomial Coefficients and Spatial Symmetry

This module formalizes Propositions 1 and 2 of `arXiv:2210.07306` (§2): the polynomial
coefficient representation of `ã_1(-t + 2k + 1, t)`, its explicit central-diagonal values for
`m = ε = 1`, and the spatial reflection symmetry `ã_1(x, t, m, ε) = ã_1(-x, t, m, ε)`.

## Main declarations

- `Papers.arxiv_2210_07306.tildeA1_eq_coeff`
- `Papers.arxiv_2210_07306.tildeA1_zero_four_mul_add_one`
- `Papers.arxiv_2210_07306.tildeA1_zero_four_mul_add_three`
- `Papers.arxiv_2210_07306.tildeA1_two_four_mul_add_one`
- `Papers.arxiv_2210_07306.tildeA1_two_four_mul_add_three`
- `Papers.arxiv_2210_07306.tildeA1_neg`

## Source correspondence

- §2, Proposition 1: `tildeA1_eq_coeff`,
  `tildeA1_zero_four_mul_add_one`, `tildeA1_zero_four_mul_add_three`,
  `tildeA1_two_four_mul_add_one`, `tildeA1_two_four_mul_add_three`.
- §2, Proposition 2: `tildeA1_neg`.

## Formalization Notes

- In Proposition 1, the formula for `ã_1(2, 4n + 1)`
  requires `1 ≤ n`: at `n = 0`, `ã_1(2, 1) = 0`, whereas the stated formula evaluates to `√2`.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Proposition 1: Polynomial coefficients and special middle values -/

private lemma coeff_C_one_sub_X_pow (k r : ℕ) :
    ((Polynomial.C (1 : ℝ) - Polynomial.X) ^ k).coeff r =
      (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) := by
  have hsub : (Polynomial.C (1 : ℝ) - Polynomial.X : Polynomial ℝ) =
      Polynomial.X * Polynomial.C (-1 : ℝ) + Polynomial.C 1 := by
    rw [map_neg, map_one]
    ring
  have hadd : (Polynomial.X * Polynomial.C (-1 : ℝ) + Polynomial.C (1 : ℝ)) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        (Polynomial.X * Polynomial.C (-1 : ℝ)) ^ j * Polynomial.C (1 : ℝ) ^ (k - j) *
          (Nat.choose k j : Polynomial ℝ) :=
    (Commute.all _ _).add_pow k
  rw [hsub, hadd, Polynomial.finsetSum_coeff]
  have hterm : ∀ j : ℕ,
      ((Polynomial.X * Polynomial.C (-1 : ℝ)) ^ j * Polynomial.C (1 : ℝ) ^ (k - j) *
        (Nat.choose k j : Polynomial ℝ)).coeff r =
        if j = r then (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) else 0 := by
    intro j
    rw [map_one, one_pow, mul_one, mul_pow, Polynomial.X_pow_mul, ← Polynomial.C_pow,
      ← Polynomial.C_eq_natCast, mul_right_comm,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h3
    · subst h1; ring
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma coeff_C_one_sub_X_sq_pow (m d : ℕ) :
    ((Polynomial.C (1 : ℝ) - Polynomial.X ^ 2) ^ m).coeff d =
      ∑ j ∈ Finset.range (m + 1),
        if 2 * j = d then (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) else 0 := by
  have hadd : (Polynomial.C (1 : ℝ) - Polynomial.X ^ 2) ^ m =
      ((-Polynomial.X ^ 2) + Polynomial.C (1 : ℝ)) ^ m := by
    ring_nf
  rw [hadd, (Commute.all _ _).add_pow m, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : (-Polynomial.X ^ 2 : Polynomial ℝ) ^ j =
      Polynomial.C ((-1 : ℝ) ^ j) * Polynomial.X ^ (2 * j) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, ← map_one Polynomial.C,
      ← Polynomial.C_neg, ← Polynomial.C_pow]
  rw [map_one, one_pow, mul_one, hneg, ← Polynomial.C_eq_natCast,
    mul_right_comm, ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h1 h2
  · ring
  · omega
  · omega
  · simp

/-- Polynomial coefficient representation of `ã_1(-t + 2k + 1, t, 1, 1)` for `k < t`
(Proposition 1). -/
theorem tildeA1_eq_coeff {k t : ℕ} (hk : k < t) :
    tildeA1 (-(t : ℤ) + 2 * k + 1 : ℤ) (t : ℝ) 1 1 =
      (2 : ℝ) ^ (-(t : ℝ) / 2) *
        ((Polynomial.C (1 : ℝ) + Polynomial.X) ^ (t - k - 1) *
          (Polynomial.C (1 : ℝ) - Polynomial.X) ^ k).coeff (t - k - 1) := by
  rw [tildeA1_eps1_eq_sum hk, show (1 + (1 : ℝ) ^ 2 : ℝ) = (2 : ℝ) by norm_num, mul_one]
  congr 1
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ j : ℕ, ((Polynomial.C (1 : ℝ) + Polynomial.X) ^ (t - k - 1)).coeff j =
      (Nat.choose (t - k - 1) j : ℝ) := by
    intro j
    rw [map_one, Polynomial.coeff_one_add_X_pow]
  have hcoeff : ∀ j ∈ Finset.range (t - k - 1 + 1),
      ((Polynomial.C (1 : ℝ) + Polynomial.X) ^ (t - k - 1)).coeff (t - k - 1 - j) *
        ((Polynomial.C (1 : ℝ) - Polynomial.X) ^ k).coeff j =
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (Nat.choose (t - k - 1) j : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [h1, coeff_C_one_sub_X_pow, Nat.choose_symm (by omega : j ≤ t - k - 1)]
    ring
  have hflip :
      ∑ x ∈ Finset.range (t - k - 1 + 1),
        ((Polynomial.C (1 : ℝ) + Polynomial.X) ^ (t - k - 1)).coeff x *
          ((Polynomial.C (1 : ℝ) - Polynomial.X) ^ k).coeff (t - k - 1 - x) =
        ∑ j ∈ Finset.range (t - k - 1 + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (Nat.choose (t - k - 1) j : ℝ) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : t - k - 1 + 1 - 1 - j = t - k - 1 - j := by omega
    have hsub2 : t - k - 1 - (t - k - 1 - j) = j := by omega
    rw [hsub, hsub2]
    exact hcoeff j (Finset.mem_range.mpr hj)
  have hanti : ∑ p ∈ Finset.range (t - k - 1 + 1),
      ((Polynomial.C (1 : ℝ) + Polynomial.X) ^ (t - k - 1)).coeff p *
        ((Polynomial.C (1 : ℝ) - Polynomial.X) ^ k).coeff (t - k - 1 - p) =
      ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) := by
    rw [hflip]
    have hs1 : ∑ j ∈ Finset.range (t - k - 1 + 1),
        (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (Nat.choose (t - k - 1) j : ℝ) =
        ∑ j ∈ Finset.range (max k (t - k - 1) + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (Nat.choose (t - k - 1) j : ℝ) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ by
        rw [Finset.mem_range, not_lt] at hr
        rw [Nat.choose_eq_zero_of_lt (by omega : t - k - 1 < r)]; simp
    have hs2 : ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) =
        ∑ r ∈ Finset.range (max k (t - k - 1) + 1),
          (-1 : ℝ) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ by
        rw [Finset.mem_range, not_lt] at hr
        rw [Nat.choose_eq_zero_of_lt (by omega : k < r)]; simp
    rw [hs1, hs2]
  simpa using hanti.symm

/-- Explicit value `ã_1(0, 4n + 1) = (-1)^n / 2^((4n + 1)/2) * C(2n, n)` (Proposition 1). -/
theorem tildeA1_zero_four_mul_add_one (n : ℕ) :
    tildeA1 0 (4 * n + 1 : ℕ) 1 1 =
      (-1 : ℝ) ^ n / (2 : ℝ) ^ ((4 * (n : ℝ) + 1) / 2) * (Nat.choose (2 * n) n : ℝ) := by
  have hx : (0 : ℝ) = ((-((4 * n + 1 : ℕ) : ℤ) + 2 * ((2 * n : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  nth_rw 1 [hx]
  rw [tildeA1_eq_coeff (k := 2 * n) (t := 4 * n + 1) (by omega)]
  have hsub : 4 * n + 1 - 2 * n - 1 = 2 * n := by omega
  rw [hsub, ← mul_pow]
  have hmul : (Polynomial.C (1 : ℝ) + Polynomial.X) * (Polynomial.C 1 - Polynomial.X) =
      Polynomial.C 1 - Polynomial.X ^ 2 := by
    rw [map_one]
    ring
  rw [hmul, coeff_C_one_sub_X_sq_pow]
  have hsum : ∑ j ∈ Finset.range (2 * n + 1),
      (if 2 * j = 2 * n then (-1 : ℝ) ^ j * (Nat.choose (2 * n) j : ℝ) else 0) =
      (-1 : ℝ) ^ n * (Nat.choose (2 * n) n : ℝ) := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hj
      simp [show 2 * j ≠ 2 * n by omega]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  rw [hsum, neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_inv_mul]
  push_cast
  ring

/-- Vanishing of `ã_1(0, 4n + 3)` for all `n : ℕ` (Proposition 1). -/
theorem tildeA1_zero_four_mul_add_three (n : ℕ) :
    tildeA1 0 (4 * n + 3 : ℕ) 1 1 = 0 := by
  have hx : (0 : ℝ) = ((-((4 * n + 3 : ℕ) : ℤ) + 2 * ((2 * n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  nth_rw 1 [hx]
  rw [tildeA1_eq_coeff (k := 2 * n + 1) (t := 4 * n + 3) (by omega)]
  have hsub : 4 * n + 3 - (2 * n + 1) - 1 = 2 * n + 1 := by omega
  rw [hsub, ← mul_pow]
  have hmul : (Polynomial.C (1 : ℝ) + Polynomial.X) * (Polynomial.C 1 - Polynomial.X) =
      Polynomial.C 1 - Polynomial.X ^ 2 := by
    rw [map_one]
    ring
  rw [hmul, coeff_C_one_sub_X_sq_pow]
  have hsum : ∑ j ∈ Finset.range (2 * n + 1 + 1),
      (if 2 * j = 2 * n + 1 then (-1 : ℝ) ^ j * (Nat.choose (2 * n + 1) j : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [show 2 * j ≠ 2 * n + 1 by omega]
  rw [hsum, mul_zero]

private lemma coeff_sub_sq_mul (p : Polynomial ℝ) (d : ℕ) :
    (p * (Polynomial.C 1 - Polynomial.X) ^ 2).coeff d =
      p.coeff d - 2 * (if 1 ≤ d then p.coeff (d - 1) else 0) +
        (if 2 ≤ d then p.coeff (d - 2) else 0) := by
  have hsq : (Polynomial.C (1 : ℝ) - Polynomial.X) ^ 2 =
      Polynomial.C 1 - Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [map_one, map_ofNat]
    ring
  rw [hsq, mul_add, mul_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
    map_one, mul_one, ← mul_assoc, mul_right_comm p (Polynomial.C 2), Polynomial.coeff_mul_C]
  have hX : (p * Polynomial.X).coeff d = if 1 ≤ d then p.coeff (d - 1) else 0 := by
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
      exact Polynomial.coeff_mul_X p d
  have hX2 : (p * Polynomial.X ^ 2).coeff d = if 2 ≤ d then p.coeff (d - 2) else 0 := by
    by_cases h2 : 2 ≤ d
    · rw [ite_eq_left h2]
      have heq : d = (d - 2) + 2 := by omega
      nth_rw 1 [heq]
      exact Polynomial.coeff_mul_X_pow p 2 (d - 2)
    · rw [ite_eq_right h2, Polynomial.coeff_mul_X_pow']
      simp [h2]
  rw [hX, hX2]
  ring

/-- Explicit value `ã_1(2, 4n + 1) = (-1)^n / 2^((4n - 1)/2) * C(2n - 1, n)` for `1 ≤ n`
(Proposition 1). -/
theorem tildeA1_two_four_mul_add_one {n : ℕ} (hn : 1 ≤ n) :
    tildeA1 2 (4 * n + 1 : ℕ) 1 1 =
      (-1 : ℝ) ^ n / (2 : ℝ) ^ ((4 * (n : ℝ) - 1) / 2) * (Nat.choose (2 * n - 1) n : ℝ) := by
  have hx : (2 : ℝ) = ((-((4 * n + 1 : ℕ) : ℤ) + 2 * ((2 * n + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  nth_rw 1 [hx]
  rw [tildeA1_eq_coeff (k := 2 * n + 1) (t := 4 * n + 1) (by omega)]
  have hsub : 4 * n + 1 - (2 * n + 1) - 1 = 2 * n - 1 := by omega
  rw [hsub]
  have hpow_split : 2 * n + 1 = (2 * n - 1) + 2 := by omega
  rw [hpow_split, pow_add, ← mul_assoc, ← mul_pow]
  have hmul : (Polynomial.C (1 : ℝ) + Polynomial.X) * (Polynomial.C 1 - Polynomial.X) =
      Polynomial.C 1 - Polynomial.X ^ 2 := by
    rw [map_one]
    ring
  rw [hmul, coeff_sub_sq_mul, coeff_C_one_sub_X_sq_pow]
  have h0 : ∑ j ∈ Finset.range (2 * n - 1 + 1),
      (if 2 * j = 2 * n - 1 then (-1 : ℝ) ^ j * (Nat.choose (2 * n - 1) j : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [show 2 * j ≠ 2 * n - 1 by omega]
  have h1 : (if 1 ≤ 2 * n - 1 then
      ((Polynomial.C (1 : ℝ) - Polynomial.X ^ 2) ^ (2 * n - 1)).coeff (2 * n - 1 - 1) else 0) =
      (-1 : ℝ) ^ (n - 1) * (Nat.choose (2 * n - 1) (n - 1) : ℝ) := by
    rw [ite_eq_left (by omega : 1 ≤ 2 * n - 1), coeff_C_one_sub_X_sq_pow,
      Finset.sum_eq_single (n - 1)]
    · simp [show 2 * (n - 1) = 2 * n - 1 - 1 by omega]
    · intro j _ hj
      simp [show 2 * j ≠ 2 * n - 1 - 1 by omega]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (by omega))).elim
  have h2 : (if 2 ≤ 2 * n - 1 then
      ((Polynomial.C (1 : ℝ) - Polynomial.X ^ 2) ^ (2 * n - 1)).coeff (2 * n - 1 - 2) else 0) =
      0 := by
    split_ifs with hge
    · rw [coeff_C_one_sub_X_sq_pow]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show 2 * j ≠ 2 * n - 1 - 2 by omega]
    · rfl
  rw [h0, h1, h2]
  have hsymm : Nat.choose (2 * n - 1) (n - 1) = Nat.choose (2 * n - 1) n := by
    rw [← Nat.choose_symm (by omega : n ≤ 2 * n - 1)]
    congr 1
    omega
  have hsign : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    have hn1 : n = (n - 1) + 1 := by omega
    nth_rw 1 [hn1]
    rw [pow_succ]
    ring
  have hexp : (2 : ℝ) ^ (-((4 * n + 1 : ℕ) : ℝ) / 2) * 2 =
      (2 : ℝ) ^ (-((4 * (n : ℝ) - 1) / 2)) := by
    have h4 : -((4 * n + 1 : ℕ) : ℝ) / 2 + 1 = -((4 * (n : ℝ) - 1) / 2) := by
      push_cast
      ring
    rw [← h4, Real.rpow_add zero_lt_two, Real.rpow_one]
  rw [hsymm]
  calc (2 : ℝ) ^ (-((4 * n + 1 : ℕ) : ℝ) / 2) *
        (0 - 2 * ((-1 : ℝ) ^ (n - 1) * (Nat.choose (2 * n - 1) n : ℝ)) + 0)
      = ((2 : ℝ) ^ (-((4 * n + 1 : ℕ) : ℝ) / 2) * 2) *
          (-((-1 : ℝ) ^ (n - 1)) * (Nat.choose (2 * n - 1) n : ℝ)) := by ring
    _ = (2 : ℝ) ^ (-((4 * (n : ℝ) - 1) / 2)) *
          ((-1 : ℝ) ^ n * (Nat.choose (2 * n - 1) n : ℝ)) := by rw [hexp, ← hsign]
    _ = (-1 : ℝ) ^ n / (2 : ℝ) ^ ((4 * (n : ℝ) - 1) / 2) *
          (Nat.choose (2 * n - 1) n : ℝ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
        ring

/-- Explicit value `ã_1(2, 4n + 3) = (-1)^n / 2^((4n + 3)/2) * (C(2n, n) - C(2n, n + 1))`
(Proposition 1). -/
theorem tildeA1_two_four_mul_add_three (n : ℕ) :
    tildeA1 2 (4 * n + 3 : ℕ) 1 1 =
      (-1 : ℝ) ^ n / (2 : ℝ) ^ ((4 * (n : ℝ) + 3) / 2) *
        ((Nat.choose (2 * n) n : ℝ) - (Nat.choose (2 * n) (n + 1) : ℝ)) := by
  have hx : (2 : ℝ) = ((-((4 * n + 3 : ℕ) : ℤ) + 2 * ((2 * n + 2 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  nth_rw 1 [hx]
  rw [tildeA1_eq_coeff (k := 2 * n + 2) (t := 4 * n + 3) (by omega)]
  have hsub : 4 * n + 3 - (2 * n + 2) - 1 = 2 * n := by omega
  rw [hsub, pow_add, ← mul_assoc, ← mul_pow]
  have hmul : (Polynomial.C (1 : ℝ) + Polynomial.X) * (Polynomial.C 1 - Polynomial.X) =
      Polynomial.C 1 - Polynomial.X ^ 2 := by
    rw [map_one]
    ring
  rw [hmul, coeff_sub_sq_mul, coeff_C_one_sub_X_sq_pow]
  have h0 : ∑ j ∈ Finset.range (2 * n + 1),
      (if 2 * j = 2 * n then (-1 : ℝ) ^ j * (Nat.choose (2 * n) j : ℝ) else 0) =
      (-1 : ℝ) ^ n * (Nat.choose (2 * n) n : ℝ) := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro j _ hj
      simp [show 2 * j ≠ 2 * n by omega]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr (by omega))).elim
  have h1 : (if 1 ≤ 2 * n then
      ((Polynomial.C (1 : ℝ) - Polynomial.X ^ 2) ^ (2 * n)).coeff (2 * n - 1) else 0) = 0 := by
    split_ifs with hge
    · rw [coeff_C_one_sub_X_sq_pow]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show 2 * j ≠ 2 * n - 1 by omega]
    · rfl
  have h2 : (if 2 ≤ 2 * n then
      ((Polynomial.C (1 : ℝ) - Polynomial.X ^ 2) ^ (2 * n)).coeff (2 * n - 2) else 0) =
      if 1 ≤ n then (-1 : ℝ) ^ (n - 1) * (Nat.choose (2 * n) (n - 1) : ℝ) else 0 := by
    split_ifs with hge hn1
    · rw [coeff_C_one_sub_X_sq_pow, Finset.sum_eq_single (n - 1)]
      · simp [show 2 * (n - 1) = 2 * n - 2 by omega]
      · intro j _ hj
        simp [show 2 * j ≠ 2 * n - 2 by omega]
      · intro hmem
        exact (hmem (Finset.mem_range.mpr (by omega))).elim
    · omega
    · omega
    · rfl
  rw [h0, h1, h2]
  have htail : (if 1 ≤ n then (-1 : ℝ) ^ (n - 1) * (Nat.choose (2 * n) (n - 1) : ℝ) else 0) =
      -((-1 : ℝ) ^ n * (Nat.choose (2 * n) (n + 1) : ℝ)) := by
    by_cases hn1 : 1 ≤ n
    · rw [ite_eq_left hn1]
      have hsymm : Nat.choose (2 * n) (n - 1) = Nat.choose (2 * n) (n + 1) := by
        rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n)]
        congr 1
        omega
      have hn_eq : n = (n - 1) + 1 := by omega
      have hpow : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
        conv_lhs => rw [hn_eq, pow_succ]
        ring
      rw [hsymm, hpow]
      ring
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
  rw [htail, neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_inv_mul]
  push_cast
  ring

/-! ### Proposition 2: Spatial reflection symmetry of `ã_1` -/

/-- Spatial reflection symmetry of `ã_1` (Proposition 2):
for `ε > 0`, `m : ℝ`, and `(nx, nt) ∈ ℤ²` with `0 ≤ nt`,
`ã_1(nx·ε, nt·ε, m, ε) = ã_1(-nx·ε, nt·ε, m, ε)`. -/
theorem tildeA1_neg {m ε : ℝ} (hε : 0 < ε) {nx nt : ℤ} (hnt : 0 ≤ nt) :
    tildeA1 (nx * ε) (nt * ε) m ε = tildeA1 (-(nx * ε)) (nt * ε) m ε := by
  rw [tildeA1_eps_scaling hε, tildeA1_eps_scaling hε]
  have hx1 : ((nx : ℝ) * ε) / ε = (nx : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  have hx2 : (-((nx : ℝ) * ε)) / ε = -(nx : ℝ) := by
    rw [neg_div, hx1]
  have ht : ((nt : ℝ) * ε) / ε = (nt : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  rw [hx1, hx2, ht]
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hnt
  simp only [Int.cast_natCast]
  by_cases hev : Even (nx + (t : ℤ))
  · have hev_neg : Even (-nx + (t : ℤ)) := by
      rcases hev with ⟨q, hq⟩
      exact ⟨q - nx, by omega⟩
    have hneg_cast : (-(nx : ℝ)) = ((-nx : ℤ) : ℝ) := by push_cast; ring
    have ht_z : ((t : ℤ) : ℝ) = (t : ℝ) := rfl
    rw [hneg_cast]
    exact (tildeA1_eps1_eq_zero_of_even_add hev).trans
      (tildeA1_eps1_eq_zero_of_even_add hev_neg).symm
  · have hodd : Odd (nx + (t : ℤ)) := Int.not_even_iff_odd.mp hev
    by_cases hbound : (t : ℤ) + 1 ≤ nx ∨ nx ≤ -((t : ℤ) + 1)
    · have hzero : ∀ (y : ℤ), (t : ℤ) + 1 ≤ y ∨ y ≤ -((t : ℤ) + 1) →
          tildeA1 y (t : ℝ) (m * ε) 1 = 0 := by
        intro y hy
        rw [tildeA1_def]
        have hy_real : (y : ℝ) = ((y : ℝ)) := rfl
        have ht1 : (t : ℝ) + 1 = (((t + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
        rcases hy with hge | hle
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · have hdiag := waveFunction_diag (m := m * ε) (ε := 1) zero_lt_one
              (nt := (t : ℤ) + 1) (by omega)
            simpa using congr_arg Complex.re hdiag
          · have hout := waveFunction_out_of_cone (x := (y : ℝ)) (t := (t : ℝ) + 1)
              (m := m * ε) (ε := 1) zero_lt_one
              (Or.inl (by exact_mod_cast hgt))
            rw [hout, Complex.zero_re]
        · have hout := waveFunction_out_of_cone (x := (y : ℝ)) (t := (t : ℝ) + 1)
            (m := m * ε) (ε := 1) zero_lt_one
            (Or.inr (by exact_mod_cast hle))
          rw [hout, Complex.zero_re]
      have hneg_cast : (-(nx : ℝ)) = ((-nx : ℤ) : ℝ) := by push_cast; ring
      have hbound_neg : (t : ℤ) + 1 ≤ -nx ∨ -nx ≤ -((t : ℤ) + 1) := by omega
      rw [hneg_cast, hzero nx hbound, hzero (-nx) hbound_neg]
    · have hrange : -((t : ℤ) + 1) < nx ∧ nx < (t : ℤ) + 1 := by omega
      obtain ⟨k, hkt, hnx⟩ : ∃ k : ℕ, k < t ∧ nx = -(t : ℤ) + 2 * k + 1 := by
        rcases hodd with ⟨q, hq⟩
        refine ⟨(nx + t - 1).toNat / 2, ?_, ?_⟩
        · omega
        · omega
      have hkt' : t - k - 1 < t := by omega
      have hneg_eq : -(nx : ℝ) = ((-(t : ℤ) + 2 * ((t - k - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
        rw [hnx]
        have hk_le : k + 1 ≤ t := hkt
        have hsub : ((t - k - 1 : ℕ) : ℝ) = (t : ℝ) - k - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        push_cast
        rw [hsub]
        ring
      have hnx_r : ((nx : ℤ) : ℝ) = ((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) := by rw [hnx]
      rw [hneg_eq, hnx_r, tildeA1_eps1_eq_sum hkt, tildeA1_eps1_eq_sum hkt']
      congr 1
      have hsum_symm :
          ∑ r ∈ Finset.range (k + 1),
            (-(m * ε) ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) =
          ∑ r ∈ Finset.range (t - k - 1 + 1),
            (-(m * ε) ^ 2) ^ r * (Nat.choose (t - k - 1) r : ℝ) *
              (Nat.choose (t - (t - k - 1) - 1) r : ℝ) := by
        have hk_eq : t - (t - k - 1) - 1 = k := by omega
        simp_rw [hk_eq]
        have hs1 : ∑ r ∈ Finset.range (k + 1),
            (-(m * ε) ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) =
            ∑ r ∈ Finset.range (max k (t - k - 1) + 1),
              (-(m * ε) ^ 2) ^ r * (Nat.choose k r : ℝ) * (Nat.choose (t - k - 1) r : ℝ) :=
          Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ by
            rw [Finset.mem_range, not_lt] at hr
            rw [Nat.choose_eq_zero_of_lt (by omega : k < r)]; simp
        have hs2 : ∑ r ∈ Finset.range (t - k - 1 + 1),
            (-(m * ε) ^ 2) ^ r * (Nat.choose (t - k - 1) r : ℝ) * (Nat.choose k r : ℝ) =
            ∑ r ∈ Finset.range (max k (t - k - 1) + 1),
              (-(m * ε) ^ 2) ^ r * (Nat.choose (t - k - 1) r : ℝ) * (Nat.choose k r : ℝ) :=
          Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ by
            rw [Finset.mem_range, not_lt] at hr
            rw [Nat.choose_eq_zero_of_lt (by omega : t - k - 1 < r)]; simp
        rw [hs1, hs2]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsum_symm]

end Papers.arxiv_2210_07306
