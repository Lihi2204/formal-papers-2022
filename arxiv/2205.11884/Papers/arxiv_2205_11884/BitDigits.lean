module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, and Shunsuke
Nakamura, "Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games",
arXiv:2205.11884 (v1), https://arxiv.org/abs/2205.11884. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Batteries.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# Binary Digits and Base-2 Nim-Sum Expansion

This module develops the binary-digit representation of natural numbers and the base-2 nim-sum
(bitwise XOR) expansion used in the analysis of three-dimensional chocolate-bar games:

- Extraction of the `i`-th base-2 digit `Papers.arxiv_2205_11884.bitAt x i = (x / 2 ^ i) % 2`,
  finite base-2 expansion `Papers.arxiv_2205_11884.sum_bitAt_mul_two_pow`, uniqueness of binary
  digits `Papers.arxiv_2205_11884.bitAt_of_sum_mul_two_pow`, digitwise XOR evaluation
  `Papers.arxiv_2205_11884.bitAt_xor`, and the base-2 nim-sum expansion
  `Papers.arxiv_2205_11884.xor_eq_sum_bitAt_mod_two`.
- Three-term bitwise XOR vanishing `Papers.arxiv_2205_11884.xor_three_eq_zero_iff_bitAt`,
  lexicographic comparison at the most significant differing bit
  `Papers.arxiv_2205_11884.lt_of_high_bitAt_eq_of_bitAt_lt` and its converse
  `Papers.arxiv_2205_11884.exists_high_bitAt_eq_and_bitAt_lt_of_lt`, and extraction of the
  highest non-zero XOR bit `Papers.arxiv_2205_11884.exists_highest_diff_bitAt`.

## Main declarations

- `Papers.arxiv_2205_11884.bitAt`
- `Papers.arxiv_2205_11884.sum_range_bitAt_mul_two_pow`,
  `Papers.arxiv_2205_11884.sum_bitAt_mul_two_pow`,
  `Papers.arxiv_2205_11884.sum_Icc_bitAt_mul_two_pow`
- `Papers.arxiv_2205_11884.bitAt_of_sum_mul_two_pow`
- `Papers.arxiv_2205_11884.bitAt_xor`, `Papers.arxiv_2205_11884.bitAt_xor_eq_xor`,
  `Papers.arxiv_2205_11884.xor_eq_sum_bitAt_mod_two`
- `Papers.arxiv_2205_11884.xor_three_eq_zero_iff_bitAt`
- `Papers.arxiv_2205_11884.lt_of_high_bitAt_eq_of_bitAt_lt`,
  `Papers.arxiv_2205_11884.exists_high_bitAt_eq_and_bitAt_lt_of_lt`,
  `Papers.arxiv_2205_11884.exists_highest_diff_bitAt`

## Source correspondence

Formalizes `mainthai.tex` (`arXiv:2205.11884v1`):
-  (Definition 1.2): `Papers.arxiv_2205_11884.bitAt`,
  `Papers.arxiv_2205_11884.sum_bitAt_mul_two_pow`, `Papers.arxiv_2205_11884.bitAt_xor`,
  `Papers.arxiv_2205_11884.xor_eq_sum_bitAt_mod_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11884

/-- The `i`-th binary digit `(x / 2 ^ i) % 2 ∈ {0, 1}` of a natural number `x`. -/
@[expose] def bitAt (x i : ℕ) : ℕ :=
  (x / 2 ^ i) % 2

/-- Definitional unfolding of `bitAt`. -/
theorem bitAt_def (x i : ℕ) : bitAt x i = (x / 2 ^ i) % 2 :=
  rfl

private lemma bitAt_eq_testBit_toNat (x i : ℕ) : bitAt x i = (x.testBit i).toNat := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [bitAt, h]

/-- Every binary digit of `0` is `0`. -/
@[simp, grind =]
theorem bitAt_zero (i : ℕ) : bitAt 0 i = 0 := by
  simp [bitAt]

/-- Every binary digit `bitAt x i` is strictly less than `2`. -/
theorem bitAt_lt_two (x i : ℕ) : bitAt x i < 2 :=
  Nat.mod_lt _ Nat.two_pos

/-- Every binary digit `bitAt x i` is at most `1`. -/
theorem bitAt_le_one (x i : ℕ) : bitAt x i ≤ 1 :=
  Nat.le_of_lt_succ (bitAt_lt_two x i)

/-- Reducing a binary digit `bitAt x i` modulo `2` leaves it unchanged. -/
@[simp, grind =]
theorem bitAt_mod_two (x i : ℕ) : bitAt x i % 2 = bitAt x i :=
  Nat.mod_eq_of_lt (bitAt_lt_two x i)

/-- Every binary digit `bitAt x i` equals `0` or `1`. -/
theorem bitAt_eq_zero_or_one (x i : ℕ) : bitAt x i = 0 ∨ bitAt x i = 1 :=
  Nat.mod_two_eq_zero_or_one _

/-- If `x < 2 ^ i`, then the `i`-th binary digit of `x` is `0`. -/
theorem bitAt_of_lt_two_pow {x i : ℕ} (h : x < 2 ^ i) : bitAt x i = 0 := by
  rw [bitAt, Nat.div_eq_of_lt h, Nat.zero_mod]

/-- Truncating the binary expansion of `x` below index `m` yields `x % 2 ^ m`. -/
theorem sum_range_bitAt_mul_two_pow (m x : ℕ) :
    ∑ i ∈ Finset.range m, bitAt x i * 2 ^ i = x % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, bitAt_def]
    have hdiv : 2 ^ m * (x / 2 ^ m) + x % 2 ^ m = x := Nat.div_add_mod x (2 ^ m)
    have hmod : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
    have hq : 2 * (x / 2 ^ m / 2) + (x / 2 ^ m) % 2 = x / 2 ^ m :=
      Nat.div_add_mod (x / 2 ^ m) 2
    have hrem_lt : x % 2 ^ m + (x / 2 ^ m) % 2 * 2 ^ m < 2 ^ (m + 1) := by
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h | h <;> rw [h, Nat.pow_succ] <;> omega
    have hx_decomp :
        x = (x % 2 ^ m + (x / 2 ^ m) % 2 * 2 ^ m) + 2 ^ (m + 1) * (x / 2 ^ m / 2) := by
      calc
        x = 2 ^ m * (2 * (x / 2 ^ m / 2) + (x / 2 ^ m) % 2) + x % 2 ^ m := by
          rw [hq, hdiv]
        _ = (x % 2 ^ m + (x / 2 ^ m) % 2 * 2 ^ m) + 2 ^ (m + 1) * (x / 2 ^ m / 2) := by
          rw [Nat.pow_succ]
          ring
    conv_rhs => rw [hx_decomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]

/-- Any natural number `x < 2 ^ (n + 1)` equals the base-2 sum of its digits `bitAt x i` for
`0 ≤ i ≤ n` over `Finset.range (n + 1)`. -/
theorem sum_bitAt_mul_two_pow {n x : ℕ} (hx : x < 2 ^ (n + 1)) :
    ∑ i ∈ Finset.range (n + 1), bitAt x i * 2 ^ i = x := by
  rw [sum_range_bitAt_mul_two_pow, Nat.mod_eq_of_lt hx]

/-- Any natural number `x < 2 ^ (n + 1)` equals the base-2 sum of its digits `bitAt x i` over
`Finset.Icc 0 n`. -/
theorem sum_Icc_bitAt_mul_two_pow {n x : ℕ} (hx : x < 2 ^ (n + 1)) :
    ∑ i ∈ Finset.Icc 0 n, bitAt x i * 2 ^ i = x := by
  rw [← Nat.range_succ_eq_Icc_zero]
  exact sum_bitAt_mul_two_pow hx

/-- Uniqueness of finite base-2 representations: if `x = ∑ i ∈ Finset.range (n + 1), d i * 2 ^ i`
with `d i < 2` for all `i ≤ n`, then `x < 2 ^ (n + 1)` and `bitAt x i = d i` for all `i ≤ n`. -/
theorem bitAt_of_sum_mul_two_pow {n x : ℕ} {d : ℕ → ℕ}
    (hd : ∀ i ≤ n, d i < 2) (hx : x = ∑ i ∈ Finset.range (n + 1), d i * 2 ^ i) :
    x < 2 ^ (n + 1) ∧ ∀ i ≤ n, bitAt x i = d i := by
  induction n generalizing x with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, mul_one] at hx
    have hd0 : d 0 < 2 := hd 0 le_rfl
    refine ⟨by omega, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [bitAt_def, pow_zero, Nat.div_one, hx, Nat.mod_eq_of_lt hd0]
  | succ n ih =>
    rw [Finset.sum_range_succ] at hx
    set s := ∑ i ∈ Finset.range (n + 1), d i * 2 ^ i
    obtain ⟨hs_lt, hs_bit⟩ := ih (fun i hi ↦ hd i (Nat.le_succ_of_le hi)) rfl
    have hdn : d (n + 1) < 2 := hd (n + 1) le_rfl
    have hx_lt : x < 2 ^ (n + 2) := by
      have hdn_le : d (n + 1) ≤ 1 := Nat.le_of_lt_succ hdn
      have hmul : d (n + 1) * 2 ^ (n + 1) ≤ 2 ^ (n + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ (n + 1)) hdn_le
      have hpow2 : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
        rw [Nat.pow_succ 2 (n + 1)]
        omega
      rw [hx, hpow2]
      omega
    refine ⟨hx_lt, fun i hi ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi_lt
    · rw [bitAt_def, hx, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (n + 1)),
        Nat.div_eq_of_lt hs_lt, zero_add, Nat.mod_eq_of_lt hdn]
    · have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi_lt
      have hpow : d (n + 1) * 2 ^ (n + 1) = (d (n + 1) * 2 ^ (n - i) * 2) * 2 ^ i := by
        have hexp : n + 1 = n - i + 1 + i := by omega
        rw [hexp, Nat.pow_add, Nat.pow_succ]
        ring
      rw [bitAt_def, hx, hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
        Nat.add_mul_mod_self_right, ← bitAt_def, hs_bit i hi_le]

/-- The `i`-th binary digit of `x ^^^ y` is `(bitAt x i + bitAt y i) % 2`. -/
@[simp, grind =]
theorem bitAt_xor (x y i : ℕ) : bitAt (x ^^^ y) i = (bitAt x i + bitAt y i) % 2 := by
  rw [bitAt_eq_testBit_toNat, bitAt_eq_testBit_toNat, bitAt_eq_testBit_toNat, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-- Bitwise XOR commutes with extracting the `i`-th binary digit. -/
theorem bitAt_xor_eq_xor (x y i : ℕ) : bitAt (x ^^^ y) i = bitAt x i ^^^ bitAt y i := by
  rw [bitAt_eq_testBit_toNat, bitAt_eq_testBit_toNat, bitAt_eq_testBit_toNat, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> rfl

/-- Base-2 nim-sum formula: for `x, y < 2 ^ (n + 1)`, the bitwise XOR `x ^^^ y` equals the base-2
sum with digits `(bitAt x i + bitAt y i) % 2`. -/
theorem xor_eq_sum_bitAt_mod_two {n x y : ℕ} (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) :
    x ^^^ y = ∑ i ∈ Finset.range (n + 1), ((bitAt x i + bitAt y i) % 2) * 2 ^ i := by
  have hxy : x ^^^ y < 2 ^ (n + 1) := Nat.xor_lt_two_pow hx hy
  rw [← sum_bitAt_mul_two_pow hxy]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bitAt_xor]

/-- For `x, y, z < 2 ^ (n + 1)`, the three-term nim-sum `x ^^^ y ^^^ z` vanishes if and only if
`bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0` for every bit index `i ≤ n`. -/
theorem xor_three_eq_zero_iff_bitAt {n x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1)) :
    x ^^^ y ^^^ z = 0 ↔ ∀ i ≤ n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0 := by
  constructor
  · intro h i _
    rw [← bitAt_xor_eq_xor, ← bitAt_xor_eq_xor, h, bitAt_zero]
  · intro h
    have hxyz : x ^^^ y ^^^ z < 2 ^ (n + 1) :=
      Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx hy) hz
    rw [← sum_bitAt_mul_two_pow hxyz]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [bitAt_xor_eq_xor, bitAt_xor_eq_xor, h i hi_le, zero_mul]

/-- If `u < 2 ^ (n + 1)` agrees with `x` on all bit indices `d < i ≤ n` and has a strictly smaller
bit at `d ≤ n`, then `u < x`. -/
theorem lt_of_high_bitAt_eq_of_bitAt_lt {n d u x : ℕ}
    (hu : u < 2 ^ (n + 1)) (hd : d ≤ n)
    (heq : ∀ i, d < i → i ≤ n → bitAt u i = bitAt x i)
    (hlt : bitAt u d < bitAt x d) : u < x := by
  have hd_succ : d + 1 ≤ n + 1 := Nat.succ_le_succ hd
  have hu_split :
      u = u % 2 ^ d + bitAt u d * 2 ^ d +
        ∑ i ∈ Finset.Ico (d + 1) (n + 1), bitAt u i * 2 ^ i := by
    calc
      u = ∑ i ∈ Finset.range (n + 1), bitAt u i * 2 ^ i := (sum_bitAt_mul_two_pow hu).symm
      _ = u % 2 ^ d + bitAt u d * 2 ^ d +
            ∑ i ∈ Finset.Ico (d + 1) (n + 1), bitAt u i * 2 ^ i := by
        rw [← Finset.sum_range_add_sum_Ico _ hd_succ, Finset.sum_range_succ,
          sum_range_bitAt_mul_two_pow]
  have hx_split :
      x % 2 ^ d + bitAt x d * 2 ^ d +
        ∑ i ∈ Finset.Ico (d + 1) (n + 1), bitAt x i * 2 ^ i ≤ x := by
    calc
      x % 2 ^ d + bitAt x d * 2 ^ d +
          ∑ i ∈ Finset.Ico (d + 1) (n + 1), bitAt x i * 2 ^ i
          = ∑ i ∈ Finset.range (n + 1), bitAt x i * 2 ^ i := by
        rw [← Finset.sum_range_add_sum_Ico _ hd_succ, Finset.sum_range_succ,
          sum_range_bitAt_mul_two_pow]
      _ = x % 2 ^ (n + 1) := sum_range_bitAt_mul_two_pow (n + 1) x
      _ ≤ x := Nat.mod_le x (2 ^ (n + 1))
  have hsum_eq :
      ∑ i ∈ Finset.Ico (d + 1) (n + 1), bitAt u i * 2 ^ i =
        ∑ i ∈ Finset.Ico (d + 1) (n + 1), bitAt x i * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [heq i hi.1 (Nat.lt_succ_iff.mp hi.2)]
  have hud0 : bitAt u d = 0 := by
    have hxd : bitAt x d ≤ 1 := bitAt_le_one x d
    omega
  have hxd1 : bitAt x d = 1 := by
    have hxd : bitAt x d ≤ 1 := bitAt_le_one x d
    omega
  have humod : u % 2 ^ d < 2 ^ d := Nat.mod_lt u (Nat.two_pow_pos d)
  rw [hu_split, hsum_eq, hud0]
  rw [hxd1] at hx_split
  omega

/-- Converse of `lt_of_high_bitAt_eq_of_bitAt_lt`: if `u < x < 2 ^ (n + 1)`, there exists a
most significant differing bit `d ≤ n` at which `bitAt u d = 0`, `bitAt x d = 1`, and `u` and `x`
have identical bits above `d`. -/
theorem exists_high_bitAt_eq_and_bitAt_lt_of_lt {n u x : ℕ}
    (hx : x < 2 ^ (n + 1)) (hlt : u < x) :
    ∃ d ≤ n, (∀ i, d < i → i ≤ n → bitAt u i = bitAt x i) ∧
      bitAt u d = 0 ∧ bitAt x d = 1 := by
  have hne : u ^^^ x ≠ 0 := by
    intro hzero
    exact Nat.ne_of_lt hlt (Nat.xor_eq_zero_iff.mp hzero)
  obtain ⟨d, hd_true, hd_high⟩ := Nat.exists_most_significant_bit hne
  have hux_lt : u ^^^ x < 2 ^ (n + 1) := Nat.xor_lt_two_pow (Nat.lt_trans hlt hx) hx
  have hd_le : d ≤ n := by
    by_contra hnot
    have hpow : 2 ^ (n + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hfalse := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hux_lt hpow)
    rw [hd_true] at hfalse
    exact Bool.noConfusion hfalse
  have heq : ∀ i, d < i → i ≤ n → bitAt u i = bitAt x i := by
    intro i hdi _
    have hti := hd_high i hdi
    rw [Nat.testBit_xor, bne_eq_false_iff_eq] at hti
    rw [bitAt_eq_testBit_toNat, bitAt_eq_testBit_toNat, hti]
  have hdiff : bitAt u d ≠ bitAt x d := by
    rw [Nat.testBit_xor, bne_iff_ne] at hd_true
    rw [bitAt_eq_testBit_toNat, bitAt_eq_testBit_toNat]
    rcases hx_tb : x.testBit d <;> rcases hu_tb : u.testBit d <;> simp_all
  rcases bitAt_eq_zero_or_one u d with hu0 | hu1 <;>
    rcases bitAt_eq_zero_or_one x d with hx0 | hx1
  · exact absurd (hu0.trans hx0.symm) hdiff
  · exact ⟨d, hd_le, heq, hu0, hx1⟩
  · exfalso
    have hgt : x < u :=
      lt_of_high_bitAt_eq_of_bitAt_lt hx hd_le (fun i hdi hin ↦ (heq i hdi hin).symm)
        (by omega)
    omega
  · exact absurd (hu1.trans hx1.symm) hdiff

/-- If `x, y, z < 2 ^ (n + 1)` satisfy `x ^^^ y ^^^ z ≠ 0`, there exists `t ≤ n` such that
`bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0` for all `n - t < i ≤ n` and
`bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 1`. -/
theorem exists_highest_diff_bitAt {n x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1))
    (hne : x ^^^ y ^^^ z ≠ 0) :
    ∃ t ≤ n,
      (∀ i, n - t < i → i ≤ n → bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0) ∧
      bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 1 := by
  obtain ⟨d, hd_true, hd_high⟩ := Nat.exists_most_significant_bit hne
  have hxyz_lt : x ^^^ y ^^^ z < 2 ^ (n + 1) :=
    Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx hy) hz
  have hd_le : d ≤ n := by
    by_contra hnot
    have hpow : 2 ^ (n + 1) ≤ 2 ^ d :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hfalse := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hxyz_lt hpow)
    rw [hd_true] at hfalse
    exact Bool.noConfusion hfalse
  refine ⟨n - d, Nat.sub_le n d, ?_, ?_⟩
  · intro i hi _
    have hdi : d < i := by omega
    rw [← bitAt_xor_eq_xor, ← bitAt_xor_eq_xor, bitAt_eq_testBit_toNat, hd_high i hdi]
    rfl
  · have hnd : n - (n - d) = d := Nat.sub_sub_self hd_le
    rw [hnd, ← bitAt_xor_eq_xor, ← bitAt_xor_eq_xor, bitAt_eq_testBit_toNat, hd_true]
    rfl

end Papers.arxiv_2205_11884
