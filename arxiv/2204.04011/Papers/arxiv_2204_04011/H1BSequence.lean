module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Maciej Ulas, "Solutions
   of certain meta-Fibonacci recurrences", arXiv:2204.04011, https://arxiv.org/abs/2204.04011,
   DOI: https://doi.org/10.4064/aa220613-19-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.RegularSequence.Basic
public import PaperLib.NumberTheory.Additive.BinaryPartition.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2204_04011.Defs

import PaperLib.Computability.RegularSequence.Convolution
import PaperLib.Computability.RegularSequence.Growth
import PaperLib.NumberTheory.Additive.BinaryPartition.Growth
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Recurrences, Generating Series, and Binary Partition Identity for `h_{1,b}` (`b ≥ 2`)

This module formalizes Section 4 of Bartosz Sobolewski and Maciej Ulas, *Solutions of certain
meta-Fibonacci recurrences* (`arXiv:2204.04011`, DOI `10.4064/aa220613-19-1`, *Acta Arithmetica*,
2023), analyzing the meta-Fibonacci family `h_{1,b}` for `b ≥ 2` (with the transcendence step
 over `ℚ(x)` deduced downstream once Mahler transcendence is combined with the
functional and modulo-`2` equations proved here).

## Main declarations

- `Papers.arxiv_2204_04011.h1b_two_mul`, `Papers.arxiv_2204_04011.h1b_two_mul_sub_one_ge`,
  `Papers.arxiv_2204_04011.h1b_two_mul_add_one_rec`, and
  `Papers.arxiv_2204_04011.h1b_two_mul_add_one_eq_sum`: closed formula on even indices, linear
  lower bound on odd indices, unnested odd-index recurrence, and partial-sum identity for `h_{1,b}`
  when `b ≥ 2`.
- `Papers.arxiv_2204_04011.h1bSeries`,
  `Papers.arxiv_2204_04011.one_sub_X_sq_sq_mul_h1bSeries`,
  `Papers.arxiv_2204_04011.h1bSeries_laurent_eq`,
  `Papers.arxiv_2204_04011.h1bSeries_rat_laurent_eq`,
  `Papers.arxiv_2204_04011.expand_two_h1bSeries_laurent_eq`, and
  `Papers.arxiv_2204_04011.expand_two_h1bSeries_rat_laurent_eq`: ordinary generating series
  `H_b(X) = ∑_{n ≥ 0} h_{1,b}(n) X^n` and its Mahler-type functional equations in `R⟦X⟧` and
  `K⸨X⸩` / `ℚ⸨X⸩`.
- `Papers.arxiv_2204_04011.h1bMod2Series` and
  `Papers.arxiv_2204_04011.h1bMod2Series_algebraic_eq`: reduction `G_b(X) = H_b(X) mod 2` in
  `(ZMod 2)⟦X⟧` and its quadratic algebraic equation over `(ZMod 2)[X]`.
- `Papers.arxiv_2204_04011.h12_eq_h11_add_one`, `Papers.arxiv_2204_04011.h1bDiffSeries`,
  `Papers.arxiv_2204_04011.oddBinaryPartitionSeries`,
  `Papers.arxiv_2204_04011.h1bDiffSeries_eq_oddBinaryPartitionSeries`,
  `Papers.arxiv_2204_04011.h1b_succ_sub_odd`, and
  `Papers.arxiv_2204_04011.h1b_two_mul_add_one_eq_bin_add_h11`: shift identity
  `h_{1,2}(n) = h_{1,1}(n + 1)`, generating-series proof of `W(X) = U(X)`, and exact identity
  `h_{1,b}(2n + 1) = (b - 2) bin(n + 1) + h_{1,1}(2n + 2)`.
- `Papers.arxiv_2204_04011.not_isKRegular_h1b_odd` and
  `Papers.arxiv_2204_04011.not_isKRegular_h1b`: non-`k`-regularity of `(h_{1,b}(2n + 1))_{n ∈ ℕ}`
  and `(h_{1,b}(n))_{n ∈ ℕ}` for all `b ≥ 2` and `k ≥ 2`.

## Source correspondence

- Section 4,  (`main.tex:497-523`): `h1b_two_mul`, `h1b_two_mul_sub_one_ge`,
  `h1b_two_mul_add_one_ge`, `h1b_two_mul_add_one_rec`, `h1b_two_mul_add_three_rec`,
  `h1b_two_mul_add_one_eq_sum`, `h11_four_ne_three`.
- Section 4,  and  Mahler/mod-`2` setup (`main.tex:528-548`):
  `h1bSeries`, `one_sub_X_sq_sq_mul_h1bSeries`, `h1bSeries_laurent_eq`,
  `h1bSeries_rat_laurent_eq`, `expand_two_h1bSeries_laurent_eq`,
  `expand_two_h1bSeries_rat_laurent_eq`, `h1bMod2Series`, `h1bMod2Series_algebraic_eq`.
- Section 4,  (`main.tex:558-586`): `h12_eq_h11_add_one`,
  `h12_eq_h11_add_one_int`, `h1bDiffSeries`, `coeff_h1bDiffSeries_two_mul`,
  `oddBinaryPartitionSeries`, `one_sub_X_sq_mul_h1bDiffSeries`,
  `expand_two_binaryPartitionSeries_eq`, `one_sub_X_sq_mul_oddBinaryPartitionSeries`,
  `h1bDiffSeries_eq_oddBinaryPartitionSeries`, `h1b_succ_odd_eq_add_bin`, `h1b_succ_sub_odd`,
  `h1b_two_mul_add_one_eq_bin_add_h11`.
- Section 4 introductory non-regularity claim (`main.tex:495-496`):
  `binaryPartition_le_h1b_two_mul_add_one`, `not_isBigO_h1b_odd_pow`,
  `not_isKRegular_h1b_odd`, `not_isKRegular_h1b`.

## Formalization Notes

None in Section 4's theorem statements (in the proof of  at `main.tex:578`, the
prose writes `W(0) = U(0) = 1` whereas both series have constant term `0` and linear coefficient
`bin(1) = 1`; uniqueness of the solution to `(1 - X^2) S(X) = X S(X^2) + X` in `ℤ⟦X⟧` holds
directly without any extra initial condition).
-/

namespace Papers.arxiv_2204_04011.TauCeti
export PaperLib.Computability (IsKRegular)
end Papers.arxiv_2204_04011.TauCeti

public section

namespace Papers.arxiv_2204_04011

open PaperLib

open scoped Finset PowerSeries LaurentSeries

/-! ### Unnested recurrences and partial-sum formula for `h_{1,b}` (`b ≥ 2`) -/

section Recurrence

private lemma h1b_even_and_odd_bound {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    metaH 1 b (2 * n : ℤ) = n + 1 ∧ (1 ≤ n → 2 * n ≤ metaH 1 b (2 * n - 1 : ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ⟨by simp, fun h ↦ by omega⟩
    · have hodd : 2 * 1 ≤ metaH 1 b (2 * (1 : ℕ) - 1 : ℤ) := by
        rw [show (2 * (1 : ℕ) - 1 : ℤ) = 1 by omega, metaH_one]; omega
      have heven : metaH 1 b (2 * (1 : ℕ) : ℤ) = 1 + 1 := by
        rw [metaH_rec le_rfl (by omega) (by omega), show (2 * (1 : ℕ) : ℤ) - 1 = 1 by omega,
          show (2 * (1 : ℕ) : ℤ) - 2 = 0 by omega, metaH_one, metaH_zero,
          metaH_of_le_zero 1 b (by omega)]
      exact ⟨heven, fun _ ↦ hodd⟩
    · set k : ℕ := m + 1
      obtain ⟨ih_even_k, ih_odd_k⟩ := ih k (by omega)
      have hodd_rec : metaH 1 b (2 * (m + 2 : ℕ) - 1 : ℤ) =
          metaH 1 b (k : ℤ) + metaH 1 b (2 * k - 1 : ℤ) := by
        rw [metaH_rec le_rfl (by omega) (by omega),
          show (2 * (m + 2 : ℕ) - 1 : ℤ) - 1 = (2 * k : ℤ) by omega,
          show (2 * (m + 2 : ℕ) - 1 : ℤ) - 2 = (2 * k - 1 : ℤ) by omega, ih_even_k,
          show (2 * (m + 2 : ℕ) - 1 : ℤ) - ((k + 1 : ℕ) : ℤ) = (k : ℤ) by omega]
      have hk_ge_two : 2 ≤ metaH 1 b (k : ℤ) := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [show (k : ℤ) = (2 * r : ℤ) by omega, (ih r (by omega)).1]; omega
        · rw [show (k : ℤ) = (2 * (r + 1 : ℕ) - 1 : ℤ) by omega]
          have hge := (ih (r + 1) (by omega)).2 (by omega); omega
      have hodd : 2 * (m + 2) ≤ metaH 1 b (2 * (m + 2 : ℕ) - 1 : ℤ) := by
        have hprev_ge := ih_odd_k (by omega); omega
      have heven : metaH 1 b (2 * (m + 2 : ℕ) : ℤ) = m + 2 + 1 := by
        rw [metaH_rec le_rfl (by omega) (by omega),
          show (2 * (m + 2 : ℕ) : ℤ) - 1 = (2 * (m + 2 : ℕ) - 1 : ℤ) by omega,
          show (2 * (m + 2 : ℕ) : ℤ) - 2 = (2 * k : ℤ) by omega, ih_even_k,
          metaH_of_le_zero 1 b (by omega)]
        omega
      exact ⟨heven, fun _ ↦ hodd⟩

/-- For every `b ≥ 2` and `n : ℕ`, the even-indexed terms of `h_{1,b}` satisfy
`h_{1,b}(2n) = n + 1`. -/
theorem h1b_two_mul {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    metaH 1 b (2 * n : ℤ) = n + 1 :=
  (h1b_even_and_odd_bound hb n).1

/-- For every `b ≥ 2` and `n ≥ 1`, the odd-indexed term `h_{1,b}(2n - 1)` is at least `2n`. -/
theorem h1b_two_mul_sub_one_ge {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    2 * n ≤ metaH 1 b (2 * n - 1 : ℤ) :=
  (h1b_even_and_odd_bound hb n).2 hn

/-- Shifted odd-index lower bound: for `b ≥ 2` and `n : ℕ`, `2 * (n + 1) ≤ h_{1,b}(2n + 1)`. -/
theorem h1b_two_mul_add_one_ge {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    2 * (n + 1) ≤ metaH 1 b (2 * n + 1 : ℤ) := by
  have h := h1b_two_mul_sub_one_ge hb (n := n + 1) (by omega)
  rwa [show (2 * (n + 1 : ℕ) - 1 : ℤ) = (2 * n + 1 : ℤ) by omega] at h

/-- Unnested recurrence on odd indices: for `b ≥ 2` and `n ≥ 1`,
`h_{1,b}(2n + 1) = h_{1,b}(n) + h_{1,b}(2n - 1)`. -/
theorem h1b_two_mul_add_one_rec {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    metaH 1 b (2 * n + 1 : ℤ) = metaH 1 b (n : ℤ) + metaH 1 b (2 * n - 1 : ℤ) := by
  rw [metaH_rec le_rfl (by omega) (by omega), show (2 * n + 1 : ℤ) - 1 = (2 * n : ℤ) by omega,
    show (2 * n + 1 : ℤ) - 2 = (2 * n - 1 : ℤ) by omega, h1b_two_mul hb n,
    show (2 * n + 1 : ℤ) - ((n + 1 : ℕ) : ℤ) = (n : ℤ) by omega]

/-- Shifted odd-index recurrence valid for all `n : ℕ` when `b ≥ 2`:
`h_{1,b}(2n + 3) = h_{1,b}(n + 1) + h_{1,b}(2n + 1)`. -/
theorem h1b_two_mul_add_three_rec {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    metaH 1 b (2 * n + 3 : ℤ) = metaH 1 b (n + 1 : ℤ) + metaH 1 b (2 * n + 1 : ℤ) := by
  have h := h1b_two_mul_add_one_rec hb (n := n + 1) (by omega)
  rwa [show (2 * (n + 1 : ℕ) + 1 : ℤ) = (2 * n + 3 : ℤ) by omega,
    show (2 * (n + 1 : ℕ) - 1 : ℤ) = (2 * n + 1 : ℤ) by omega] at h

/-- Partial-sum identity on odd indices: for `b ≥ 2` and all `n : ℕ`,
`h_{1,b}(2n + 1) = b - 1 + ∑_{i = 0}^n h_{1,b}(i)`. -/
theorem h1b_two_mul_add_one_eq_sum {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    metaH 1 b (2 * n + 1 : ℤ) = b - 1 + ∑ i ∈ Finset.range (n + 1), metaH 1 b (i : ℤ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
      metaH_one, metaH_zero]
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n + 1),
      show (2 * (n + 1 : ℕ) + 1 : ℤ) = (2 * n + 3 : ℤ) by omega,
      h1b_two_mul_add_three_rec hb n, ih, Nat.cast_add, Nat.cast_one]
    omega

/-- Sharpness of `2 ≤ b` in `h1b_two_mul`: for `b = 1` and `n = 2`, `h_{1,1}(4) = 4 ≠ 2 + 1`. -/
theorem h11_four_ne_three : metaH 1 1 (2 * (2 : ℕ) : ℤ) ≠ 2 + 1 := by
  have h2 : metaH 1 1 2 = 2 := by
    rw [metaH_rec le_rfl le_rfl (by omega), show (2 : ℤ) - 1 = 1 by ring,
      show (2 : ℤ) - 2 = 0 by ring, metaH_one, metaH_zero, show (2 : ℤ) - (1 : ℕ) = 1 by ring,
      metaH_one]
  have h3 : metaH 1 1 3 = 2 := by
    rw [metaH_rec le_rfl le_rfl (by omega), show (3 : ℤ) - 1 = 2 by ring,
      show (3 : ℤ) - 2 = 1 by ring, h2, metaH_one, show (3 : ℤ) - (2 : ℕ) = 1 by ring, metaH_one]
  have h4 : metaH 1 1 (2 * (2 : ℕ) : ℤ) = 4 := by
    rw [show (2 * (2 : ℕ) : ℤ) = 4 by norm_num, metaH_rec le_rfl le_rfl (by omega),
      show (4 : ℤ) - 1 = 3 by ring, show (4 : ℤ) - 2 = 2 by ring, h3,
      show (4 : ℤ) - (2 : ℕ) = 2 by ring, h2]
  omega

end Recurrence

/-! ### Generating series `H_b(X)`, Mahler functional equation, and reduction modulo `2` -/

section GeneratingSeries

/-- Ordinary formal power series generating function
`H_b(X) = ∑_{n = 0}^∞ h_{1,b}(n) X^n ∈ R⟦X⟧` of the sequence `h_{1,b}`. -/
noncomputable def h1bSeries (R : Type*) [Semiring R] (b : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (metaH 1 b (n : ℤ) : R)

/-- Unfolding identity for `h1bSeries`. -/
theorem h1bSeries_def (R : Type*) [Semiring R] (b : ℕ) :
    h1bSeries R b = PowerSeries.mk fun n ↦ (metaH 1 b (n : ℤ) : R) := by
  rw [h1bSeries]

@[simp, grind =]
theorem coeff_h1bSeries (R : Type*) [Semiring R] (b n : ℕ) :
    (h1bSeries R b).coeff n = (metaH 1 b (n : ℤ) : R) := by
  rw [h1bSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_h1bSeries (R : Type*) [Semiring R] (b : ℕ) :
    (h1bSeries R b).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_h1bSeries, Int.ofNat_zero, metaH_zero,
    Nat.cast_one]

@[simp]
theorem map_h1bSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (b : ℕ) :
    PowerSeries.map f (h1bSeries R b) = h1bSeries S b := by
  ext n; simp

private lemma coeff_one_sub_X_sq_mul {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * f).coeff n =
      f.coeff n - if 2 ≤ n then f.coeff (n - 2) else 0 := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

private lemma one_sub_X_sq_mul_expand_two_mk_one (R : Type*) [CommRing R] :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 2) *
        PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1 : R⟦X⟧) = 1 := by
  ext n
  rw [coeff_one_sub_X_sq_mul, PowerSeries.coeff_one]
  rcases n with _ | _ | m
  · rw [show (0 : ℕ) = 2 * 0 by rfl, PowerSeries.coeff_expand_mul]; simp
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)]; simp
  · simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 ≠ 0 by omega]
    change (PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1 : R⟦X⟧)).coeff (m + 2) -
        (PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1 : R⟦X⟧)).coeff m = 0
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k + 2 = 2 * (k + 1) by ring, ← two_mul k,
        PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]; simp
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega),
        PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega), sub_self]

private lemma one_sub_X_sq_mul_h1bSeries_aux (R : Type*) [CommRing R] {b : ℕ} (hb : 2 ≤ b) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 2) * h1bSeries R b =
      PowerSeries.X * PowerSeries.expand 2 two_ne_zero (h1bSeries R b) +
        ((b - 1 : ℕ) : R) • (PowerSeries.X : R⟦X⟧) +
        PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1 : R⟦X⟧) := by
  ext n
  rw [coeff_one_sub_X_sq_mul, map_add, map_add, map_smul, coeff_h1bSeries]
  rcases n with _ | _ | m
  · rw [show (0 : ℕ) = 2 * 0 by rfl, PowerSeries.coeff_expand_mul]
    simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X]
  · simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, sub_zero]
    rw [Nat.cast_one, metaH_one, PowerSeries.coeff_succ_X_mul, show (0 : ℕ) = 2 * 0 by rfl,
      PowerSeries.coeff_expand_mul, coeff_h1bSeries, Int.ofNat_zero, metaH_zero,
      PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega), PowerSeries.coeff_one_X, smul_eq_mul,
      mul_one, add_zero, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  · simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, coeff_h1bSeries]
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X]
    simp only [show m + 2 ≠ 1 by omega, ↓reduceIte, smul_zero, add_zero]
    change (metaH 1 b ((m + 2 : ℕ) : ℤ) : R) - (metaH 1 b (m : ℤ) : R) =
      (PowerSeries.expand 2 two_ne_zero (h1bSeries R b)).coeff (m + 1) +
        (PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1 : R⟦X⟧)).coeff (m + 2)
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show ((k + k + 2 : ℕ) : ℤ) = (2 * (k + 1 : ℕ) : ℤ) by omega,
        show ((k + k : ℕ) : ℤ) = (2 * k : ℤ) by omega, h1b_two_mul hb (k + 1), h1b_two_mul hb k,
        PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega),
        show k + k + 2 = 2 * (k + 1) by ring, PowerSeries.coeff_expand_mul,
        PowerSeries.coeff_mk, Pi.one_apply, zero_add]
      push_cast; ring
    · rw [show ((2 * k + 1 + 2 : ℕ) : ℤ) = (2 * k + 3 : ℤ) by omega,
        show ((2 * k + 1 : ℕ) : ℤ) = (2 * k + 1 : ℤ) by omega, h1b_two_mul_add_three_rec hb k,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, PowerSeries.coeff_expand_mul, coeff_h1bSeries,
        PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
      push_cast; ring

/-- Cleared-denominator Mahler functional equation for `H_b(X)` in `R⟦X⟧` (`b ≥ 2`):
`(1 - X^2)^2 H_b(X) = X (1 - X^2) H_b(X^2) + (b - 1) X (1 - X^2) + 1`. -/
theorem one_sub_X_sq_sq_mul_h1bSeries (R : Type*) [CommRing R] {b : ℕ} (hb : 2 ≤ b) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ 2) ^ 2 * h1bSeries R b =
      PowerSeries.X * (1 - PowerSeries.X ^ 2) *
          PowerSeries.expand 2 two_ne_zero (h1bSeries R b) +
        ((b - 1 : ℕ) : R) • (PowerSeries.X * (1 - PowerSeries.X ^ 2)) + 1 := by
  calc
    (1 - (PowerSeries.X : R⟦X⟧) ^ 2) ^ 2 * h1bSeries R b
      = (1 - (PowerSeries.X : R⟦X⟧) ^ 2) *
          ((1 - (PowerSeries.X : R⟦X⟧) ^ 2) * h1bSeries R b) := by ring
    _ = (1 - (PowerSeries.X : R⟦X⟧) ^ 2) *
          (PowerSeries.X * PowerSeries.expand 2 two_ne_zero (h1bSeries R b) +
            ((b - 1 : ℕ) : R) • (PowerSeries.X : R⟦X⟧) +
            PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1 : R⟦X⟧)) := by
          rw [one_sub_X_sq_mul_h1bSeries_aux R hb]
    _ = PowerSeries.X * (1 - PowerSeries.X ^ 2) *
            PowerSeries.expand 2 two_ne_zero (h1bSeries R b) +
          ((b - 1 : ℕ) : R) • (PowerSeries.X * (1 - PowerSeries.X ^ 2)) +
          (1 - (PowerSeries.X : R⟦X⟧) ^ 2) *
            PowerSeries.expand 2 two_ne_zero (PowerSeries.mk 1 : R⟦X⟧) := by
          rw [Algebra.smul_def, Algebra.smul_def]; ring
    _ = PowerSeries.X * (1 - PowerSeries.X ^ 2) *
            PowerSeries.expand 2 two_ne_zero (h1bSeries R b) +
          ((b - 1 : ℕ) : R) • (PowerSeries.X * (1 - PowerSeries.X ^ 2)) + 1 := by
          rw [one_sub_X_sq_mul_expand_two_mk_one R]

private lemma coe_X_laurent_ne_zero (K : Type*) [Field K] :
    ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ≠ 0 := by
  intro h; have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 1) h; simp at hc

private lemma one_sub_coe_X_laurent_sq_ne_zero (K : Type*) [Field K] :
    (1 : K⸨X⸩) - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2 ≠ 0 := by
  intro h; have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) h; simp at hc

private lemma coe_one_sub_X_sq_sq_mul_h1bSeries_laurent (K : Type*) [Field K] {b : ℕ}
    (hb : 2 ≤ b) :
    (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) ^ 2 * (h1bSeries K b : K⸨X⸩) =
      ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) * (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) *
          (PowerSeries.expand 2 two_ne_zero (h1bSeries K b) : K⸨X⸩) +
        ((b : K⸨X⸩) - 1) * ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) *
          (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) + 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (one_sub_X_sq_sq_mul_h1bSeries K hb)
  rw [Algebra.smul_def] at h
  simp only [map_add, map_sub, map_mul, map_pow, map_one,
    Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one, map_natCast] at h
  change (1 - HahnSeries.ofPowerSeries ℤ K PowerSeries.X ^ 2) ^ 2 *
      HahnSeries.ofPowerSeries ℤ K (h1bSeries K b) = _
  linear_combination h

/-- Fractional Mahler functional equation for `H_b(X)` in the Laurent series field `K⸨X⸩` over any
field `K` when `b ≥ 2`:
`H_b(X) = (X / (1 - X^2)) H_b(X^2) + (b - 1) X / (1 - X^2) + 1 / (1 - X^2)^2`. -/
theorem h1bSeries_laurent_eq (K : Type*) [Field K] {b : ℕ} (hb : 2 ≤ b) :
    (h1bSeries K b : K⸨X⸩) =
      (((PowerSeries.X : K⟦X⟧) : K⸨X⸩) / (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2)) *
          (PowerSeries.expand 2 two_ne_zero (h1bSeries K b) : K⸨X⸩) +
        (((b : K⸨X⸩) - 1) * ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)) /
          (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) +
        1 / (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) ^ 2 := by
  have hne := one_sub_coe_X_laurent_sq_ne_zero K
  have hrel := coe_one_sub_X_sq_sq_mul_h1bSeries_laurent K hb
  field_simp [hne]
  linear_combination hrel

/-- Specialization of the fractional Mahler functional equation for `H_b(X)` to `ℚ⸨X⸩` (`b ≥ 2`). -/
theorem h1bSeries_rat_laurent_eq {b : ℕ} (hb : 2 ≤ b) :
    (h1bSeries ℚ b : ℚ⸨X⸩) =
      (((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) / (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2)) *
          (PowerSeries.expand 2 two_ne_zero (h1bSeries ℚ b) : ℚ⸨X⸩) +
        (((b : ℚ⸨X⸩) - 1) * ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)) /
          (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2) +
        1 / (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2) ^ 2 :=
  h1bSeries_laurent_eq ℚ hb

/-- Inverted Mahler-form functional equation `H_b(X^2) = φ_b(X, H_b(X))` in `K⸨X⸩` over any field
`K` when `b ≥ 2`:
`H_b(X^2) = ((1 - X^2) / X) H_b(X) + (1 - b) - 1 / (X (1 - X^2))`. -/
theorem expand_two_h1bSeries_laurent_eq (K : Type*) [Field K] {b : ℕ} (hb : 2 ≤ b) :
    (PowerSeries.expand 2 two_ne_zero (h1bSeries K b) : K⸨X⸩) =
      ((1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2) / ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)) *
          (h1bSeries K b : K⸨X⸩) +
        (1 - (b : K⸨X⸩)) -
        1 / (((PowerSeries.X : K⟦X⟧) : K⸨X⸩) * (1 - ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) ^ 2)) := by
  have hx := coe_X_laurent_ne_zero K
  have hne := one_sub_coe_X_laurent_sq_ne_zero K
  have hrel := coe_one_sub_X_sq_sq_mul_h1bSeries_laurent K hb
  field_simp [hx, hne]
  linear_combination -hrel

/-- Specialization of the inverted Mahler-form equation `H_b(X^2) = φ_b(X, H_b(X))` to `ℚ⸨X⸩`
(`b ≥ 2`). -/
theorem expand_two_h1bSeries_rat_laurent_eq {b : ℕ} (hb : 2 ≤ b) :
    (PowerSeries.expand 2 two_ne_zero (h1bSeries ℚ b) : ℚ⸨X⸩) =
      ((1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2) / ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩)) *
          (h1bSeries ℚ b : ℚ⸨X⸩) +
        (1 - (b : ℚ⸨X⸩)) -
        1 / (((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) * (1 - ((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩) ^ 2)) :=
  expand_two_h1bSeries_laurent_eq ℚ hb

/-- Mod-`2` reduction `G_b(X) = H_b(X) mod 2 ∈ (ZMod 2)⟦X⟧` of the generating series `H_b(X)`. -/
noncomputable def h1bMod2Series (b : ℕ) : (ZMod 2)⟦X⟧ :=
  (h1bSeries ℤ b).map (Int.castRingHom (ZMod 2))

/-- Unfolding identity for `h1bMod2Series`. -/
theorem h1bMod2Series_def (b : ℕ) :
    h1bMod2Series b = (h1bSeries ℤ b).map (Int.castRingHom (ZMod 2)) := by
  rw [h1bMod2Series]

/-- `h1bMod2Series b` coincides with `h1bSeries (ZMod 2) b`. -/
theorem h1bMod2Series_eq_h1bSeries (b : ℕ) :
    h1bMod2Series b = h1bSeries (ZMod 2) b := by
  rw [h1bMod2Series_def, map_h1bSeries]

@[simp, grind =]
theorem coeff_h1bMod2Series (b n : ℕ) :
    (h1bMod2Series b).coeff n = (metaH 1 b (n : ℤ) : ZMod 2) := by
  rw [h1bMod2Series_eq_h1bSeries, coeff_h1bSeries]

/-- Quadratic algebraic equation satisfied by `G_b(X) = H_b(X) mod 2` in `(ZMod 2)⟦X⟧` (`b ≥ 2`):
`X (1 - X^2) G_b(X)^2 - (1 - X^2)^2 G_b(X) + (b - 1) X (1 - X^2) + 1 = 0`. -/
theorem h1bMod2Series_algebraic_eq {b : ℕ} (hb : 2 ≤ b) :
    PowerSeries.X * (1 - PowerSeries.X ^ 2) * (h1bMod2Series b) ^ 2 -
        (1 - PowerSeries.X ^ 2) ^ 2 * h1bMod2Series b +
        ((b - 1 : ℕ) : ZMod 2) • (PowerSeries.X * (1 - PowerSeries.X ^ 2)) + 1 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hexp : PowerSeries.expand 2 two_ne_zero (h1bMod2Series b) = (h1bMod2Series b) ^ 2 := by
    simpa [ZMod.card 2] using FiniteField.PowerSeries.expand_card (h1bMod2Series b)
  have hfe := one_sub_X_sq_sq_mul_h1bSeries (ZMod 2) hb
  rw [← h1bMod2Series_eq_h1bSeries, hexp] at hfe
  linear_combination -hfe

end GeneratingSeries

/-! ### Link with `h_{1,1}`, binary partitions, and non-`k`-regularity -/

section BinaryPartitions

private lemma h11_of_le_one {m : ℤ} (hm : m ≤ 1) : metaH 1 1 m = 1 := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact metaH_one 1 1
  · exact metaH_of_le_zero 1 1 (by omega)

/-- Shift identity on natural indices: `h_{1,2}(n) = h_{1,1}(n + 1)` for every `n : ℕ`. -/
theorem h12_eq_h11_add_one (n : ℕ) :
    metaH 1 2 (n : ℤ) = metaH 1 1 (n + 1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · rw [Int.ofNat_zero, zero_add, metaH_zero, metaH_one]
    · rw [Nat.cast_one, metaH_one, show (1 : ℤ) + 1 = 2 by ring,
        metaH_rec le_rfl le_rfl (by omega), show (2 : ℤ) - 1 = 1 by ring,
        show (2 : ℤ) - 2 = 0 by ring, metaH_one, metaH_zero, show (2 : ℤ) - (1 : ℕ) = 1 by ring,
        metaH_one]
    · rw [metaH_rec le_rfl (by omega) (by omega), metaH_rec le_rfl le_rfl (by omega),
        show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
        show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
        show ((m + 2 : ℕ) : ℤ) + 1 - 1 = ((m + 2 : ℕ) : ℤ) by omega,
        show ((m + 2 : ℕ) : ℤ) + 1 - 2 = ((m + 1 : ℕ) : ℤ) by omega,
        ih (m + 1) (by omega), ih m (by omega),
        show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega,
        show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by omega]
      congr 1
      set d : ℤ := ((m + 2 : ℕ) : ℤ) - (metaH 1 1 ((m + 2 : ℕ) : ℤ) : ℤ)
      rw [show ((m + 2 : ℕ) : ℤ) + 1 - (metaH 1 1 ((m + 2 : ℕ) : ℤ) : ℤ) = d + 1 by omega]
      rcases le_or_gt d 0 with hd0 | hd0
      · rw [metaH_of_le_zero 1 2 hd0, h11_of_le_one (by omega)]
      · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hd0.le
        have hpos : 1 ≤ metaH 1 1 ((m + 2 : ℕ) : ℤ) := metaH_pos le_rfl le_rfl _
        rw [hr, ih r (by omega)]

/-- Shift identity across all integers: `h_{1,2}(n) = h_{1,1}(n + 1)` for every `n : ℤ`. -/
theorem h12_eq_h11_add_one_int (n : ℤ) :
    metaH 1 2 n = metaH 1 1 (n + 1) := by
  rcases le_or_gt n 0 with hn0 | hn0
  · rw [metaH_of_le_zero 1 2 hn0, h11_of_le_one (by omega)]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn0.le
    exact h12_eq_h11_add_one k

/-- Generating series `W_b(X) = H_{b+1}(X) - H_b(X) ∈ ℤ⟦X⟧` of first differences with respect to
the parameter `b`. -/
noncomputable def h1bDiffSeries (b : ℕ) : ℤ⟦X⟧ :=
  h1bSeries ℤ (b + 1) - h1bSeries ℤ b

/-- Unfolding identity for `h1bDiffSeries`. -/
theorem h1bDiffSeries_def (b : ℕ) :
    h1bDiffSeries b = h1bSeries ℤ (b + 1) - h1bSeries ℤ b := by
  rw [h1bDiffSeries]

@[simp, grind =]
theorem coeff_h1bDiffSeries (b n : ℕ) :
    (h1bDiffSeries b).coeff n = (metaH 1 (b + 1) (n : ℤ) : ℤ) - (metaH 1 b (n : ℤ) : ℤ) := by
  simp [h1bDiffSeries_def]

/-- Even-indexed coefficients of `W_b(X)` vanish for `b ≥ 2` (`W_b(X) = -W_b(-X)`). -/
theorem coeff_h1bDiffSeries_two_mul {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (h1bDiffSeries b).coeff (2 * n) = 0 := by
  rw [coeff_h1bDiffSeries, show ((2 * n : ℕ) : ℤ) = (2 * n : ℤ) by omega,
    h1b_two_mul (by omega) n, h1b_two_mul hb n, sub_self]

/-- Generating series `U(X) = ∑_{n = 0}^∞ bin(n + 1) X^{2n + 1} ∈ ℤ⟦X⟧` supported on odd powers of
`X` with binary partition coefficients. -/
noncomputable def oddBinaryPartitionSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun m ↦
    if Odd m then (Nat.binaryPartition (m / 2 + 1) : ℤ) else 0

/-- Unfolding identity for `oddBinaryPartitionSeries`. -/
theorem oddBinaryPartitionSeries_def :
    oddBinaryPartitionSeries =
      PowerSeries.mk fun m ↦
        if Odd m then (Nat.binaryPartition (m / 2 + 1) : ℤ) else 0 := by
  rw [oddBinaryPartitionSeries]

@[simp]
theorem coeff_oddBinaryPartitionSeries_two_mul (n : ℕ) :
    oddBinaryPartitionSeries.coeff (2 * n) = 0 := by
  rw [oddBinaryPartitionSeries_def, PowerSeries.coeff_mk]
  have hnot : ¬ Odd (2 * n) := by simp
  simp [hnot]

@[simp, grind =]
theorem coeff_oddBinaryPartitionSeries_two_mul_add_one (n : ℕ) :
    oddBinaryPartitionSeries.coeff (2 * n + 1) =
      (Nat.binaryPartition (n + 1) : ℤ) := by
  rw [oddBinaryPartitionSeries_def, PowerSeries.coeff_mk]
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  simp [hodd, show (2 * n + 1) / 2 = n by omega]

/-- Functional equation `(1 - X^2) W_b(X) = X W_b(X^2) + X` in `ℤ⟦X⟧` for `b ≥ 2`. -/
theorem one_sub_X_sq_mul_h1bDiffSeries {b : ℕ} (hb : 2 ≤ b) :
    (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * h1bDiffSeries b =
      PowerSeries.X * PowerSeries.expand 2 two_ne_zero (h1bDiffSeries b) + PowerSeries.X := by
  have h1 := one_sub_X_sq_mul_h1bSeries_aux ℤ (b := b + 1) (by omega)
  have h2 := one_sub_X_sq_mul_h1bSeries_aux ℤ hb
  rw [h1bDiffSeries_def, mul_sub, map_sub, h1, h2, Algebra.smul_def, Algebra.smul_def,
    map_natCast, map_natCast, show b + 1 - 1 = (b - 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
  ring

/-- Relation `B(X^2) = X U(X) + 1` in `ℤ⟦X⟧` between the binary partition generating series `B`
and the odd-index series `U`. -/
theorem expand_two_binaryPartitionSeries_eq :
    PowerSeries.expand 2 two_ne_zero (Nat.binaryPartitionSeries ℤ) =
      PowerSeries.X * oddBinaryPartitionSeries + 1 := by
  ext m
  rw [map_add, PowerSeries.coeff_one]
  rcases m with _ | k
  · rw [show (0 : ℕ) = 2 * 0 by rfl, PowerSeries.coeff_expand_mul]
    simp [PowerSeries.coeff_zero_X_mul]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, PowerSeries.coeff_succ_X_mul]
    rcases Nat.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega), ← two_mul,
        coeff_oddBinaryPartitionSeries_two_mul]
    · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, PowerSeries.coeff_expand_mul,
        Nat.coeff_binaryPartitionSeries, coeff_oddBinaryPartitionSeries_two_mul_add_one]

/-- Functional equation `(1 - X^2) U(X) = X U(X^2) + X` in `ℤ⟦X⟧` derived from Euler's functional
equation `(1 - X) B(X) = B(X^2)`. -/
theorem one_sub_X_sq_mul_oddBinaryPartitionSeries :
    (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * oddBinaryPartitionSeries =
      PowerSeries.X * PowerSeries.expand 2 two_ne_zero oddBinaryPartitionSeries +
        PowerSeries.X := by
  have hB := congrArg (PowerSeries.expand 2 two_ne_zero)
    (Nat.one_sub_X_mul_binaryPartitionSeries ℤ)
  rw [map_mul, map_sub, map_one, PowerSeries.expand_X, expand_two_binaryPartitionSeries_eq,
    map_add, map_mul, map_one, PowerSeries.expand_X] at hB
  have hX : (PowerSeries.X : ℤ⟦X⟧) * ((1 - PowerSeries.X ^ 2) * oddBinaryPartitionSeries) =
      PowerSeries.X * (PowerSeries.X * PowerSeries.expand 2 two_ne_zero oddBinaryPartitionSeries +
        PowerSeries.X) := by
    linear_combination hB
  ext n
  simpa only [PowerSeries.coeff_succ_X_mul] using congrArg (PowerSeries.coeff (n + 1)) hX

private lemma eq_zero_of_one_sub_X_sq_mul_eq_X_mul_expand_two {D : ℤ⟦X⟧}
    (hD : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * D =
      PowerSeries.X * PowerSeries.expand 2 two_ne_zero D) :
    D = 0 := by
  have hcoeff : ∀ m : ℕ, D.coeff m = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm := congrArg (PowerSeries.coeff m) hD
      rw [coeff_one_sub_X_sq_mul] at hm
      rcases m with _ | _ | k
      · simpa [PowerSeries.coeff_zero_X_mul] using hm
      · simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, sub_zero] at hm
        rw [PowerSeries.coeff_succ_X_mul, show (0 : ℕ) = 2 * 0 by rfl,
          PowerSeries.coeff_expand_mul, ih 0 (by omega)] at hm
        exact hm
      · simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, PowerSeries.coeff_succ_X_mul] at hm
        change D.coeff (k + 2) - D.coeff k =
            (PowerSeries.expand 2 two_ne_zero D).coeff (k + 1) at hm
        rw [ih k (by omega), sub_zero] at hm; rw [hm]
        rcases Nat.even_or_odd (k + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [hr, ← two_mul, PowerSeries.coeff_expand_mul]; exact ih r (by omega)
        · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)
  ext m; simpa using hcoeff m

/-- Generating-series identity `W_b(X) = U(X)` in `ℤ⟦X⟧` for every `b ≥ 2`. -/
theorem h1bDiffSeries_eq_oddBinaryPartitionSeries {b : ℕ} (hb : 2 ≤ b) :
    h1bDiffSeries b = oddBinaryPartitionSeries := by
  refine sub_eq_zero.mp (eq_zero_of_one_sub_X_sq_mul_eq_X_mul_expand_two ?_)
  rw [mul_sub, map_sub, one_sub_X_sq_mul_h1bDiffSeries hb,
    one_sub_X_sq_mul_oddBinaryPartitionSeries]
  ring

/-- Additive odd-index step in `b`: for `b ≥ 2` and `n : ℕ`,
`h_{1,b+1}(2n + 1) = h_{1,b}(2n + 1) + bin(n + 1)`. -/
theorem h1b_succ_odd_eq_add_bin {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    metaH 1 (b + 1) (2 * n + 1 : ℤ) =
      metaH 1 b (2 * n + 1 : ℤ) + Nat.binaryPartition (n + 1) := by
  have h := congrArg (PowerSeries.coeff (2 * n + 1))
    (h1bDiffSeries_eq_oddBinaryPartitionSeries hb)
  rw [coeff_h1bDiffSeries, coeff_oddBinaryPartitionSeries_two_mul_add_one,
    show ((2 * n + 1 : ℕ) : ℤ) = (2 * n + 1 : ℤ) by omega] at h
  omega

/-- Difference form of the odd-index step in `b`: for `b ≥ 2` and `n : ℕ`,
`h_{1,b+1}(2n + 1) - h_{1,b}(2n + 1) = bin(n + 1)`. -/
theorem h1b_succ_sub_odd {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    metaH 1 (b + 1) (2 * n + 1 : ℤ) - metaH 1 b (2 * n + 1 : ℤ) =
      Nat.binaryPartition (n + 1) := by
  rw [h1b_succ_odd_eq_add_bin hb n, Nat.add_sub_cancel_left]

/-- Exact formula expressing `h_{1,b}(2n + 1)` for `b ≥ 2` in terms of binary partitions and
`h_{1,1}(2n + 2)`: `h_{1,b}(2n + 1) = (b - 2) bin(n + 1) + h_{1,1}(2n + 2)`. -/
theorem h1b_two_mul_add_one_eq_bin_add_h11 {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    metaH 1 b (2 * n + 1 : ℤ) =
      (b - 2) * Nat.binaryPartition (n + 1) + metaH 1 1 (2 * n + 2 : ℤ) := by
  have htel :
      ∑ k ∈ Finset.Ico 2 b,
          ((metaH 1 (k + 1) (2 * n + 1 : ℤ) : ℤ) - (metaH 1 k (2 * n + 1 : ℤ) : ℤ)) =
        ((b - 2 : ℕ) : ℤ) * (Nat.binaryPartition (n + 1) : ℤ) := by
    have hcongr :
        ∑ k ∈ Finset.Ico 2 b,
            ((metaH 1 (k + 1) (2 * n + 1 : ℤ) : ℤ) - (metaH 1 k (2 * n + 1 : ℤ) : ℤ)) =
          ∑ _k ∈ Finset.Ico 2 b, (Nat.binaryPartition (n + 1) : ℤ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [h1b_succ_odd_eq_add_bin (Finset.mem_Ico.mp hk).1 n]; push_cast; ring
    rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Finset.sum_Ico_sub (fun k ↦ (metaH 1 k (2 * n + 1 : ℤ) : ℤ)) hb] at htel
  have hbase : metaH 1 2 (2 * n + 1 : ℤ) = metaH 1 1 (2 * n + 2 : ℤ) := by
    simpa [show ((2 * n + 1 : ℕ) : ℤ) = (2 * n + 1 : ℤ) by omega,
      show (2 * n + 1 : ℤ) + 1 = (2 * n + 2 : ℤ) by ring] using h12_eq_h11_add_one (2 * n + 1)
  rw [hbase] at htel
  omega

private lemma h11_two_mul_succ (m : ℕ) :
    metaH 1 1 (2 * (m + 1 : ℕ) : ℤ) =
      metaH 1 1 (m + 1 : ℤ) + metaH 1 1 (2 * m : ℤ) := by
  rcases m with _ | k
  · simpa [show (2 * (0 + 1 : ℕ) : ℤ) = (1 + 1 : ℤ) by omega, metaH_one, metaH_zero] using
      (h12_eq_h11_add_one 1).symm
  · have hrec := h1b_two_mul_add_three_rec (b := 2) le_rfl k
    have h1 := h12_eq_h11_add_one (2 * k + 3)
    have h2 := h12_eq_h11_add_one (k + 1)
    have h3 := h12_eq_h11_add_one (2 * k + 1)
    rw [show (((2 * k + 3 : ℕ) : ℤ) + 1) = (2 * (k + 1 + 1 : ℕ) : ℤ) by omega,
      show ((2 * k + 3 : ℕ) : ℤ) = (2 * (k : ℤ) + 3) by omega] at h1
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega] at h2
    rw [show (((2 * k + 1 : ℕ) : ℤ) + 1) = (2 * (k + 1 : ℕ) : ℤ) by omega,
      show ((2 * k + 1 : ℕ) : ℤ) = (2 * (k : ℤ) + 1) by omega] at h3
    rw [← h1, hrec, h2, h3, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]

private lemma binaryPartition_le_h11_two_mul (m : ℕ) :
    Nat.binaryPartition m ≤ metaH 1 1 (2 * m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | j
    · simp
    · rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, Nat.binaryPartition_two_mul_add_one,
          h11_two_mul_succ (2 * k)]
        have ihk := ih (2 * k) (by omega); omega
      · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
          Nat.binaryPartition_two_mul_succ]
        have hstep1 := h11_two_mul_succ (2 * k + 1)
        rw [show (2 * (2 * k + 1 + 1 : ℕ) : ℤ) = (2 * (2 * (k + 1) : ℕ) : ℤ) by omega,
          show ((2 * k + 1 : ℕ) + 1 : ℤ) = (2 * (k + 1 : ℕ) : ℤ) by omega,
          h11_two_mul_succ (2 * k)] at hstep1
        have ih1 := ih (2 * k) (by omega); have ih2 := ih (k + 1) (by omega); omega

/-- Uniform binary-partition lower bound on odd-indexed terms: for every `b ≥ 2` and `n : ℕ`,
`bin(n + 1) ≤ h_{1,b}(2n + 1)`. -/
theorem binaryPartition_le_h1b_two_mul_add_one {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Nat.binaryPartition (n + 1) ≤ metaH 1 b (2 * n + 1 : ℤ) := by
  rw [h1b_two_mul_add_one_eq_bin_add_h11 hb n]
  have hle := binaryPartition_le_h11_two_mul (n + 1)
  rw [show (2 * (n + 1 : ℕ) : ℤ) = (2 * n + 2 : ℤ) by omega] at hle
  omega

/-- Superpolynomial growth of `h_{1,b}(2n + 1)` for `b ≥ 2`: for every degree `C : ℕ`,
`n ↦ h_{1,b}(2n + 1)` is not `O(n^C)`. -/
theorem not_isBigO_h1b_odd_pow {b : ℕ} (hb : 2 ≤ b) (C : ℕ) :
    ¬ (fun n : ℕ ↦ (metaH 1 b (2 * n + 1 : ℤ) : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ C := by
  intro hO
  obtain ⟨B, hB⟩ := Asymptotics.isBigO_iff.mp hO
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
  let B' : ℝ := max B 0
  obtain ⟨m, hmN, _, hlt⟩ :=
    Nat.exists_le_mul_pow_lt_binaryPartition (N + 1) B' C
  set n : ℕ := m - 1
  have hnm : n + 1 = m := by omega
  have hle := hN n (by omega)
  simp only [Real.norm_eq_abs] at hle
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)] at hle
  have hpow : (n : ℝ) ^ C ≤ (m : ℝ) ^ C :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show n ≤ m by omega)) C
  have hbin : (Nat.binaryPartition m : ℝ) ≤ (metaH 1 b (2 * n + 1 : ℤ) : ℝ) := by
    rw [← hnm]; exact_mod_cast binaryPartition_le_h1b_two_mul_add_one hb n
  have h1 : B * (n : ℝ) ^ C ≤ B' * (n : ℝ) ^ C :=
    mul_le_mul_of_nonneg_right (le_max_left B 0) (pow_nonneg (Nat.cast_nonneg _) _)
  have h2 : B' * (n : ℝ) ^ C ≤ B' * (m : ℝ) ^ C :=
    mul_le_mul_of_nonneg_left hpow (le_max_right B 0)
  linarith

/-- For every `b ≥ 2` and `k ≥ 2`, the odd-indexed subsequence `n ↦ h_{1,b}(2n + 1)` is not
`k`-regular. -/
theorem not_isKRegular_h1b_odd {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    ¬ TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 b (2 * n + 1 : ℤ) : ℤ) := by
  intro hreg
  obtain ⟨B, C, hB0, hbound⟩ := Computability.isKRegular_exists_abs_le_mul_pow_int hk hreg
  obtain ⟨m, hm2, _, hlt⟩ := Nat.exists_le_mul_pow_lt_binaryPartition 2 B C
  set n : ℕ := m - 1
  have hnm : n + 1 = m := by omega
  have hle := hbound n (by omega)
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at hle
  have hpow : (n : ℝ) ^ C ≤ (m : ℝ) ^ C :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show n ≤ m by omega)) C
  have hbin : (Nat.binaryPartition m : ℝ) ≤ (metaH 1 b (2 * n + 1 : ℤ) : ℝ) := by
    rw [← hnm]; exact_mod_cast binaryPartition_le_h1b_two_mul_add_one hb n
  have hchain : (Nat.binaryPartition m : ℝ) ≤ B * (m : ℝ) ^ C :=
    hbin.trans (hle.trans (mul_le_mul_of_nonneg_left hpow hB0))
  linarith

/-- For every `b ≥ 2` and `k ≥ 2`, the full sequence `n ↦ h_{1,b}(n)` is not `k`-regular. -/
theorem not_isKRegular_h1b {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    ¬ TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 b (n : ℤ) : ℤ) := by
  intro hreg
  have hodd : TauCeti.IsKRegular ℤ k fun n : ℕ ↦ (metaH 1 b (2 * n + 1 : ℤ) : ℤ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using hreg.comp_mul_add 2 1
  exact not_isKRegular_h1b_odd hb hk hodd

end BinaryPartitions

end Papers.arxiv_2204_04011
