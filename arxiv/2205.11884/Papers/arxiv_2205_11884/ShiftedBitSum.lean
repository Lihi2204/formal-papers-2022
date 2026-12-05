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
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2205_11884.BitDigits

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# Shifted Partial Sums for Odd-Slope Chocolate-Bar Games

Building on `Papers.arxiv_2205_11884.BitDigits`, this module develops the odd-divisor height
bound `f(x, z) = ⌊(x + z) / (4m + 3)⌋` and the shifted partial sums `S_t` governing
three-dimensional chocolate-bar games: order comparisons with `oddSlope`, even-multiple parity
factorization and dichotomy, downward sign/bound propagation, and one-step transition bounds from
`S_t` to `S_{t + 1}`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2205_11884`:
- `oddSlope`, `shiftedBitSum`, `shiftedBitSum_succ`, `shiftedBitSum_self`
- `eq_oddSlope_iff_shiftedBitSum`, `oddSlope_lt_iff_shiftedBitSum_lt_zero`,
  `lt_oddSlope_iff_le_shiftedBitSum`, `le_oddSlope_iff_shiftedBitSum_nonneg`
- `exists_even_mul_two_pow_shiftedBitSum_of_bitAt`, `exists_even_mul_two_pow_shiftedBitSum`,
  `shiftedBitSum_le_two_mul_or_two_mul_add_two_le`, `shiftedBitSum_dichotomy`
- `shiftedBitSum_lt_zero_of_lt`, `shiftedBitSum_nonneg_of_low_bits`,
  `shiftedBitSum_nonneg_of_high_bits`, `le_shiftedBitSum_of_lt`
- `shiftedBitSum_succ_of_le_two_mul`, `shiftedBitSum_succ_lt_zero_of_le_two_mul`,
  `shiftedBitSum_succ_bounds_of_le_two_mul`
- `shiftedBitSum_succ_of_two_mul_add_two_le`,
  `shiftedBitSum_succ_bounds_of_two_mul_add_two_le`,
  `le_shiftedBitSum_succ_of_two_mul_add_two_le`

## Source correspondence

Formalizes `mainthai.tex` (`arXiv:2205.11884v1`):
-  (Eq. (4)): `oddSlope`, `shiftedBitSum`, `shiftedBitSum_succ`,
  `shiftedBitSum_self`.
-  (Lemma 1): `eq_oddSlope_iff_shiftedBitSum`,
  `oddSlope_lt_iff_shiftedBitSum_lt_zero`, `lt_oddSlope_iff_le_shiftedBitSum`,
  `le_oddSlope_iff_shiftedBitSum_nonneg`.
-  (Lemma 2): `exists_even_mul_two_pow_shiftedBitSum_of_bitAt`,
  `exists_even_mul_two_pow_shiftedBitSum`.
-  (Lemma 3): `shiftedBitSum_lt_zero_of_lt_of_bitAt`, `shiftedBitSum_lt_zero_of_lt`.
-  (Lemma 4): `shiftedBitSum_nonneg_of_bitAt_xor_eq_zero`,
  `shiftedBitSum_nonneg_of_low_bits`, `shiftedBitSum_nonneg_of_high_bits`.
-  (Lemma 5): `le_shiftedBitSum_of_lt`.
-  (Lemma 6): `shiftedBitSum_succ_of_le_two_mul`,
  `shiftedBitSum_succ_lt_zero_of_le_two_mul`, `shiftedBitSum_succ_bounds_of_le_two_mul`.
-  (Lemma 7): `shiftedBitSum_succ_of_two_mul_add_two_le`,
  `shiftedBitSum_succ_bounds_of_two_mul_add_two_le`,
  `le_shiftedBitSum_succ_of_two_mul_add_two_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11884

/-! ### 1. Odd-divisor slope function and shifted partial sums -/

private lemma two_pow_int_pos (k : ℕ) : (0 : ℤ) < (2 : ℤ) ^ k :=
  pow_pos (by decide) k

private lemma two_pow_int_nonneg (k : ℕ) : (0 : ℤ) ≤ (2 : ℤ) ^ k :=
  le_of_lt (two_pow_int_pos k)

private lemma two_pow_sub_eq {n t : ℕ} (ht : t + 1 ≤ n) :
    (2 : ℤ) ^ (n - t) = 2 * (2 : ℤ) ^ (n - t - 1) := by
  set d := n - t - 1; rw [show n - t = d + 1 by omega, pow_succ]; ring

/-- The odd-divisor floor slope `f(x, z) = ⌊(x + z) / (4m + 3)⌋` bounding column heights in a
three-dimensional chocolate-bar game with parameter `k = 4m + 3`. -/
@[expose] def oddSlope (m x z : ℕ) : ℕ :=
  (x + z) / (4 * m + 3)

/-- Definitional unfolding of `oddSlope`. -/
theorem oddSlope_def (m x z : ℕ) : oddSlope m x z = (x + z) / (4 * m + 3) :=
  rfl

/-- `oddSlope` is symmetric in `x` and `z`. -/
@[grind =]
theorem oddSlope_comm (m x z : ℕ) : oddSlope m x z = oddSlope m z x := by
  simp only [oddSlope, add_comm]

/-- `oddSlope` is monotone in both spatial coordinates `x` and `z`. -/
theorem oddSlope_mono {m u w x z : ℕ} (hu : u ≤ x) (hw : w ≤ z) :
    oddSlope m u w ≤ oddSlope m x z :=
  Nat.div_le_div_right (Nat.add_le_add hu hw)

/-- The shifted binary partial sum
`S_t = ∑ i ∈ Finset.Icc (n - t) n, (x_i + z_i - k y_i) * 2 ^ i` over `ℤ`. -/
def shiftedBitSum (k n t x y z : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc (n - t) n,
    ((bitAt x i : ℤ) + (bitAt z i : ℤ) - (k : ℤ) * (bitAt y i : ℤ)) * (2 : ℤ) ^ i

/-- Definitional unfolding of `shiftedBitSum`. -/
theorem shiftedBitSum_def (k n t x y z : ℕ) :
    shiftedBitSum k n t x y z =
      ∑ i ∈ Finset.Icc (n - t) n,
        ((bitAt x i : ℤ) + (bitAt z i : ℤ) - (k : ℤ) * (bitAt y i : ℤ)) * (2 : ℤ) ^ i := by
  rfl

/-- At `t = 0`, `shiftedBitSum` consists solely of the top bit index `n`. -/
@[simp, grind =]
theorem shiftedBitSum_zero (k n x y z : ℕ) :
    shiftedBitSum k n 0 x y z =
      ((bitAt x n : ℤ) + (bitAt z n : ℤ) - (k : ℤ) * (bitAt y n : ℤ)) * (2 : ℤ) ^ n := by
  simp [shiftedBitSum]

/-- `shiftedBitSum` is invariant under swapping `x` and `z`. -/
theorem shiftedBitSum_swap_xz (k n t x y z : ℕ) :
    shiftedBitSum k n t x y z = shiftedBitSum k n t z y x := by
  simp only [shiftedBitSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `shiftedBitSum` depends only on the binary digits of `x`, `y`, `z` on
`Finset.Icc (n - t) n`. -/
theorem shiftedBitSum_congr_bits {k n t u v w x y z : ℕ}
    (hu : ∀ i ∈ Finset.Icc (n - t) n, bitAt u i = bitAt x i)
    (hv : ∀ i ∈ Finset.Icc (n - t) n, bitAt v i = bitAt y i)
    (hw : ∀ i ∈ Finset.Icc (n - t) n, bitAt w i = bitAt z i) :
    shiftedBitSum k n t u v w = shiftedBitSum k n t x y z := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hu i hi, hv i hi, hw i hi]

private lemma shiftedBitSum_split {k n t j x y z : ℕ} (htj : t ≤ j) :
    shiftedBitSum k n j x y z =
      (∑ i ∈ Finset.Ico (n - j) (n - t),
          ((bitAt x i : ℤ) + (bitAt z i : ℤ) - (k : ℤ) * (bitAt y i : ℤ)) * (2 : ℤ) ^ i) +
        shiftedBitSum k n t x y z := by
  simp only [shiftedBitSum]
  have hdisj : Disjoint (Finset.Ico (n - j) (n - t)) (Finset.Icc (n - t) n) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  have hunion :
      Finset.Ico (n - j) (n - t) ∪ Finset.Icc (n - t) n = Finset.Icc (n - j) n := by
    ext i; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma sum_Ico_two_pow_int {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (2 : ℤ) ^ i = (2 : ℤ) ^ b - (2 : ℤ) ^ a := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt), pow_succ]
      ring

/-- One-step downward recurrence for `shiftedBitSum` when `t + 1 ≤ n`. -/
theorem shiftedBitSum_succ {k n t x y z : ℕ} (ht : t + 1 ≤ n) :
    shiftedBitSum k n (t + 1) x y z =
      shiftedBitSum k n t x y z +
        ((bitAt x (n - t - 1) : ℤ) + (bitAt z (n - t - 1) : ℤ) -
          (k : ℤ) * (bitAt y (n - t - 1) : ℤ)) * (2 : ℤ) ^ (n - t - 1) := by
  rw [shiftedBitSum_split (Nat.le_succ t)]
  set d := n - t - 1
  rw [show n - (t + 1) = d from rfl, show n - t = d + 1 by omega,
    Nat.Ico_succ_singleton, Finset.sum_singleton, add_comm]

/-- Full-range evaluation: when `x, y, z < 2 ^ (n + 1)`, `shiftedBitSum k n n x y z` equals
`x + z - k * y` over `ℤ`. -/
theorem shiftedBitSum_self {k n x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1)) :
    shiftedBitSum k n n x y z = (x : ℤ) + (z : ℤ) - (k : ℤ) * (y : ℤ) := by
  have hcast {w : ℕ} (hw : w < 2 ^ (n + 1)) :
      ∑ i ∈ Finset.Icc 0 n, (bitAt w i : ℤ) * (2 : ℤ) ^ i = (w : ℤ) := by
    have hnat := congrArg (Nat.cast (R := ℤ)) (sum_Icc_bitAt_mul_two_pow hw)
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat
  calc
    shiftedBitSum k n n x y z
        = ∑ i ∈ Finset.Icc 0 n,
            ((bitAt x i : ℤ) * (2 : ℤ) ^ i + (bitAt z i : ℤ) * (2 : ℤ) ^ i -
              (k : ℤ) * ((bitAt y i : ℤ) * (2 : ℤ) ^ i)) := by
      rw [shiftedBitSum, Nat.sub_self]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i ∈ Finset.Icc 0 n, (bitAt x i : ℤ) * (2 : ℤ) ^ i) +
          (∑ i ∈ Finset.Icc 0 n, (bitAt z i : ℤ) * (2 : ℤ) ^ i) -
          (k : ℤ) * ∑ i ∈ Finset.Icc 0 n, (bitAt y i : ℤ) * (2 : ℤ) ^ i := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (x : ℤ) + (z : ℤ) - (k : ℤ) * (y : ℤ) := by rw [hcast hx, hcast hz, hcast hy]

/-! ### 2. Comparison, parity, propagation, and transition lemmas -/

/-- For `x, y, z < 2 ^ (n + 1)`, `y = oddSlope m x z` if and only if
`0 ≤ shiftedBitSum (4 * m + 3) n n x y z < 4 * m + 3`. -/
theorem eq_oddSlope_iff_shiftedBitSum {m n x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1)) :
    y = oddSlope m x z ↔
      0 ≤ shiftedBitSum (4 * m + 3) n n x y z ∧
        shiftedBitSum (4 * m + 3) n n x y z < (4 * m + 3 : ℤ) := by
  rw [shiftedBitSum_self hx hy hz, oddSlope_def]
  have hk : 0 < 4 * m + 3 := Nat.succ_pos (4 * m + 2)
  have heq : y = (x + z) / (4 * m + 3) ↔
      y * (4 * m + 3) ≤ x + z ∧ x + z < (y + 1) * (4 * m + 3) := by
    rw [← Nat.le_div_iff_mul_le hk, ← Nat.div_lt_iff_lt_mul hk]; omega
  have hc1 : ((y * (4 * m + 3) : ℕ) : ℤ) = ((4 * m + 3 : ℕ) : ℤ) * (y : ℤ) := by push_cast; ring
  have hc2 : (((y + 1) * (4 * m + 3) : ℕ) : ℤ) =
      ((4 * m + 3 : ℕ) : ℤ) * (y : ℤ) + (4 * m + 3 : ℤ) := by push_cast; ring
  rw [heq, ← Int.ofNat_le, ← Int.ofNat_lt, hc1, hc2, Nat.cast_add]; omega

/-- For `x, y, z < 2 ^ (n + 1)`, `oddSlope m x z < y` if and only if
`shiftedBitSum (4 * m + 3) n n x y z < 0`. -/
theorem oddSlope_lt_iff_shiftedBitSum_lt_zero {m n x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1)) :
    oddSlope m x z < y ↔ shiftedBitSum (4 * m + 3) n n x y z < 0 := by
  rw [shiftedBitSum_self hx hy hz, oddSlope_def, Nat.div_lt_iff_lt_mul (Nat.succ_pos (4 * m + 2)),
    ← Int.ofNat_lt, Nat.cast_add,
    show ((y * (4 * m + 3) : ℕ) : ℤ) = ((4 * m + 3 : ℕ) : ℤ) * (y : ℤ) by push_cast; ring]
  omega

/-- For `x, y, z < 2 ^ (n + 1)`, `y < oddSlope m x z` if and only if
`4 * m + 3 ≤ shiftedBitSum (4 * m + 3) n n x y z`. -/
theorem lt_oddSlope_iff_le_shiftedBitSum {m n x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1)) :
    y < oddSlope m x z ↔ (4 * m + 3 : ℤ) ≤ shiftedBitSum (4 * m + 3) n n x y z := by
  rw [shiftedBitSum_self hx hy hz, oddSlope_def,
    show y < (x + z) / (4 * m + 3) ↔ y + 1 ≤ (x + z) / (4 * m + 3) from Iff.rfl,
    Nat.le_div_iff_mul_le (Nat.succ_pos (4 * m + 2)), ← Int.ofNat_le, Nat.cast_add,
    show (((y + 1) * (4 * m + 3) : ℕ) : ℤ) =
      ((4 * m + 3 : ℕ) : ℤ) * (y : ℤ) + (4 * m + 3 : ℤ) by push_cast; ring]
  omega

/-- For `x, y, z < 2 ^ (n + 1)`, `y ≤ oddSlope m x z` if and only if
`0 ≤ shiftedBitSum (4 * m + 3) n n x y z`. -/
theorem le_oddSlope_iff_shiftedBitSum_nonneg {m n x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1)) :
    y ≤ oddSlope m x z ↔ 0 ≤ shiftedBitSum (4 * m + 3) n n x y z := by
  rw [← not_lt, oddSlope_lt_iff_shiftedBitSum_lt_zero hx hy hz, not_lt]

private lemma even_bit_coeff_of_bitAt_xor_eq_zero {m bx by_ bz : ℕ}
    (hbx : bx = 0 ∨ bx = 1) (hby : by_ = 0 ∨ by_ = 1) (hbz : bz = 0 ∨ bz = 1)
    (hxor : bx ^^^ by_ ^^^ bz = 0) :
    Even ((bx : ℤ) + (bz : ℤ) - (4 * m + 3 : ℤ) * (by_ : ℤ)) := by
  rcases hbx with rfl | rfl <;> rcases hby with rfl | rfl <;> rcases hbz with rfl | rfl <;>
    try exact absurd hxor (by decide)
  · exact ⟨0, by ring⟩
  · exact ⟨-(2 * (m : ℤ) + 1), by push_cast; ring⟩
  · exact ⟨1, by ring⟩
  · exact ⟨-(2 * (m : ℤ) + 1), by push_cast; ring⟩

/-- Single-bit parity factorization: if `bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t)`
vanishes, then `shiftedBitSum (4 * m + 3) n t x y z = a * 2 ^ (n - t)` for an even integer `a`. -/
theorem exists_even_mul_two_pow_shiftedBitSum_of_bitAt {m n t x y z : ℕ}
    (hbit : bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0) :
    ∃ a : ℤ, Even a ∧ shiftedBitSum (4 * m + 3) n t x y z = a * (2 : ℤ) ^ (n - t) := by
  obtain ⟨r₀, hr₀⟩ := even_bit_coeff_of_bitAt_xor_eq_zero (m := m)
    (bitAt_eq_zero_or_one x (n - t)) (bitAt_eq_zero_or_one y (n - t))
    (bitAt_eq_zero_or_one z (n - t)) hbit
  have hnotMem : n - t ∉ Finset.Ioc (n - t) n := by simp
  have hins : insert (n - t) (Finset.Ioc (n - t) n) = Finset.Icc (n - t) n := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Icc]; omega
  set rest : ℤ :=
    ∑ i ∈ Finset.Ioc (n - t) n,
      ((bitAt x i : ℤ) + (bitAt z i : ℤ) - (4 * m + 3 : ℤ) * (bitAt y i : ℤ)) *
        (2 : ℤ) ^ (i - (n - t) - 1)
  refine ⟨(r₀ + rest) + (r₀ + rest), ⟨r₀ + rest, rfl⟩, ?_⟩
  rw [shiftedBitSum_def, ← hins, Finset.sum_insert hnotMem]
  have hcast : ((4 * m + 3 : ℕ) : ℤ) = (4 * m + 3 : ℤ) := by push_cast; ring
  have hrest_eq :
      ∑ i ∈ Finset.Ioc (n - t) n,
          ((bitAt x i : ℤ) + (bitAt z i : ℤ) - ((4 * m + 3 : ℕ) : ℤ) * (bitAt y i : ℤ)) *
            (2 : ℤ) ^ i =
        (rest + rest) * (2 : ℤ) ^ (n - t) := by
    rw [show (rest + rest) * (2 : ℤ) ^ (n - t) = (2 * (2 : ℤ) ^ (n - t)) * rest by ring]
    dsimp only [rest]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ioc] at hi
    have hpow_i : (2 : ℤ) ^ i = 2 * (2 : ℤ) ^ (i - (n - t) - 1) * (2 : ℤ) ^ (n - t) := by
      set e := i - (n - t) - 1; rw [show i = e + 1 + (n - t) by omega, pow_add, pow_succ]; ring
    rw [hpow_i, hcast]; ring
  rw [hrest_eq, hcast, hr₀]; ring

/-- If `bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0` for all `i ∈ Finset.Icc (n - t) n`, then
`shiftedBitSum (4 * m + 3) n t x y z = a * 2 ^ (n - t)` for some even integer `a`. -/
theorem exists_even_mul_two_pow_shiftedBitSum {m n t x y z : ℕ}
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0) :
    ∃ a : ℤ, Even a ∧ shiftedBitSum (4 * m + 3) n t x y z = a * (2 : ℤ) ^ (n - t) :=
  exists_even_mul_two_pow_shiftedBitSum_of_bitAt
    (hxor (n - t) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n t⟩))

/-- Even-multiple dichotomy (single-bit form): when
`bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0`,
`shiftedBitSum (4 * m + 3) n t x y z` is either at most `2m · 2 ^ (n - t)` or at least
`(2m + 2) · 2 ^ (n - t)`. -/
theorem shiftedBitSum_le_two_mul_or_two_mul_add_two_le_of_bitAt {m n t x y z : ℕ}
    (hbit : bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0) :
    shiftedBitSum (4 * m + 3) n t x y z ≤ (2 * m : ℤ) * (2 : ℤ) ^ (n - t) ∨
      (2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z := by
  obtain ⟨a, ⟨r, rfl⟩, ha⟩ := exists_even_mul_two_pow_shiftedBitSum_of_bitAt (m := m) hbit
  rw [ha]
  have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ (n - t) := two_pow_int_nonneg (n - t)
  rcases le_or_gt r (m : ℤ) with hle | hgt
  · exact Or.inl (mul_le_mul_of_nonneg_right (by omega) hpow)
  · exact Or.inr (mul_le_mul_of_nonneg_right (by omega) hpow)

/-- Even-multiple dichotomy on `Finset.Icc (n - t) n`: if the bitwise XOR vanishes on
`Finset.Icc (n - t) n`, then `shiftedBitSum (4 * m + 3) n t x y z` is either at most
`2m · 2 ^ (n - t)` or at least `(2m + 2) · 2 ^ (n - t)`. -/
theorem shiftedBitSum_le_two_mul_or_two_mul_add_two_le {m n t x y z : ℕ}
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0) :
    shiftedBitSum (4 * m + 3) n t x y z ≤ (2 * m : ℤ) * (2 : ℤ) ^ (n - t) ∨
      (2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z :=
  shiftedBitSum_le_two_mul_or_two_mul_add_two_le_of_bitAt
    (hxor (n - t) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n t⟩))

/-- Bounded even-multiple dichotomy (single-bit form): if `0 ≤ S_t < (4m + 3) · 2 ^ (n - t)` and
`bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0`, then either
`0 ≤ S_t ≤ 2m · 2 ^ (n - t)` or `(2m + 2) · 2 ^ (n - t) ≤ S_t < (4m + 3) · 2 ^ (n - t)`. -/
theorem shiftedBitSum_dichotomy_of_bitAt {m n t x y z : ℕ}
    (hbit : bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0)
    (hlo : 0 ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t)) :
    (0 ≤ shiftedBitSum (4 * m + 3) n t x y z ∧
        shiftedBitSum (4 * m + 3) n t x y z ≤ (2 * m : ℤ) * (2 : ℤ) ^ (n - t)) ∨
      ((2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z ∧
        shiftedBitSum (4 * m + 3) n t x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t)) := by
  rcases shiftedBitSum_le_two_mul_or_two_mul_add_two_le_of_bitAt (m := m) hbit with h1 | h2
  · exact Or.inl ⟨hlo, h1⟩
  · exact Or.inr ⟨h2, hhi⟩

/-- Bounded even-multiple dichotomy on `Finset.Icc (n - t) n`: if
`0 ≤ S_t < (4m + 3) · 2 ^ (n - t)` and the bitwise XOR vanishes on `Finset.Icc (n - t) n`, then
either `0 ≤ S_t ≤ 2m · 2 ^ (n - t)` or
`(2m + 2) · 2 ^ (n - t) ≤ S_t < (4m + 3) · 2 ^ (n - t)`. -/
theorem shiftedBitSum_dichotomy {m n t x y z : ℕ}
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0)
    (hlo : 0 ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t)) :
    (0 ≤ shiftedBitSum (4 * m + 3) n t x y z ∧
        shiftedBitSum (4 * m + 3) n t x y z ≤ (2 * m : ℤ) * (2 : ℤ) ^ (n - t)) ∨
      ((2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z ∧
        shiftedBitSum (4 * m + 3) n t x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t)) :=
  shiftedBitSum_dichotomy_of_bitAt
    (hxor (n - t) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n t⟩)) hlo hhi

/-- Downward propagation of negativity (single-bit form): if `t < j`, the `(n - t)`-th XOR bit
vanishes, and `shiftedBitSum (4 * m + 3) n t x y z < 0`, then
`shiftedBitSum (4 * m + 3) n j x y z < 0`. -/
theorem shiftedBitSum_lt_zero_of_lt_of_bitAt {m n t j x y z : ℕ}
    (htj : t < j)
    (hbit : bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0)
    (hst : shiftedBitSum (4 * m + 3) n t x y z < 0) :
    shiftedBitSum (4 * m + 3) n j x y z < 0 := by
  obtain ⟨a, ⟨r, rfl⟩, ha_eq⟩ := exists_even_mul_two_pow_shiftedBitSum_of_bitAt (m := m) hbit
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (n - t) := two_pow_int_pos (n - t)
  have hr_neg : r ≤ -1 := by
    by_contra hnot
    have hnonneg : 0 ≤ (r + r) * (2 : ℤ) ^ (n - t) :=
      mul_nonneg (by omega) (le_of_lt hpow_pos)
    omega
  have hst_bound : shiftedBitSum (4 * m + 3) n t x y z ≤ (-2 : ℤ) * (2 : ℤ) ^ (n - t) :=
    ha_eq ▸ mul_le_mul_of_nonneg_right (by omega) (le_of_lt hpow_pos)
  have hsum_le :
      ∑ i ∈ Finset.Ico (n - j) (n - t),
          ((bitAt x i : ℤ) + (bitAt z i : ℤ) -
            (4 * m + 3 : ℕ) * (bitAt y i : ℤ)) * (2 : ℤ) ^ i ≤
        2 * ((2 : ℤ) ^ (n - t) - (2 : ℤ) ^ (n - j)) := by
    calc
      ∑ i ∈ Finset.Ico (n - j) (n - t),
          ((bitAt x i : ℤ) + (bitAt z i : ℤ) -
            (4 * m + 3 : ℕ) * (bitAt y i : ℤ)) * (2 : ℤ) ^ i
          ≤ ∑ i ∈ Finset.Ico (n - j) (n - t), 2 * (2 : ℤ) ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi : (bitAt x i : ℤ) ≤ 1 := Nat.cast_le.mpr (bitAt_le_one x i)
        have hzi : (bitAt z i : ℤ) ≤ 1 := Nat.cast_le.mpr (bitAt_le_one z i)
        have hyi : (0 : ℤ) ≤ (4 * m + 3 : ℕ) * (bitAt y i : ℤ) :=
          mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        exact mul_le_mul_of_nonneg_right (by omega) (two_pow_int_nonneg i)
      _ = 2 * ∑ i ∈ Finset.Ico (n - j) (n - t), (2 : ℤ) ^ i := (Finset.mul_sum _ _ _).symm
      _ = 2 * ((2 : ℤ) ^ (n - t) - (2 : ℤ) ^ (n - j)) := by
        rw [sum_Ico_two_pow_int (Nat.sub_le_sub_left (Nat.le_of_lt htj) n)]
  have hpow_j_pos : (0 : ℤ) < (2 : ℤ) ^ (n - j) := two_pow_int_pos (n - j)
  have hident : 2 * ((2 : ℤ) ^ (n - t) - (2 : ℤ) ^ (n - j)) + (-2 : ℤ) * (2 : ℤ) ^ (n - t) =
      (-2 : ℤ) * (2 : ℤ) ^ (n - j) := by ring
  rw [shiftedBitSum_split (Nat.le_of_lt htj)]; omega

/-- Downward propagation of negativity: if `t < j`, the bitwise XOR vanishes on
`Finset.Icc (n - t) n`, and `shiftedBitSum (4 * m + 3) n t x y z < 0`, then
`shiftedBitSum (4 * m + 3) n j x y z < 0`. -/
theorem shiftedBitSum_lt_zero_of_lt {m n t j x y z : ℕ}
    (htj : t < j)
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0)
    (hst : shiftedBitSum (4 * m + 3) n t x y z < 0) :
    shiftedBitSum (4 * m + 3) n j x y z < 0 :=
  shiftedBitSum_lt_zero_of_lt_of_bitAt htj
    (hxor (n - t) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n t⟩)) hst

/-- Non-negativity of `S_t` under vanishing `(n - t)`-th XOR bit and `y ≤ oddSlope m x z`. -/
theorem shiftedBitSum_nonneg_of_bitAt_xor_eq_zero {m n t x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1))
    (hbit : bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0)
    (hle : y ≤ oddSlope m x z) :
    0 ≤ shiftedBitSum (4 * m + 3) n t x y z := by
  have hsn : 0 ≤ shiftedBitSum (4 * m + 3) n n x y z :=
    (le_oddSlope_iff_shiftedBitSum_nonneg hx hy hz).mp hle
  by_cases htn : t < n
  · by_contra hnot
    have hlt := shiftedBitSum_lt_zero_of_lt_of_bitAt htn hbit (lt_of_not_ge hnot)
    omega
  · simpa only [shiftedBitSum, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt htn), Nat.sub_self] using hsn

/-- Non-negativity of `S_t` when `y ≤ oddSlope m x z` and
`bitAt x i ^^^ bitAt y i ^^^ bitAt z i` vanishes for all `i ≤ n - t`. -/
theorem shiftedBitSum_nonneg_of_low_bits {m n t x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1))
    (hxor : ∀ i ≤ n - t, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0)
    (hle : y ≤ oddSlope m x z) :
    0 ≤ shiftedBitSum (4 * m + 3) n t x y z :=
  shiftedBitSum_nonneg_of_bitAt_xor_eq_zero hx hy hz (hxor (n - t) le_rfl) hle

/-- Non-negativity of `S_t` when `y ≤ oddSlope m x z` and
`bitAt x i ^^^ bitAt y i ^^^ bitAt z i` vanishes for all `i ∈ Finset.Icc (n - t) n`. -/
theorem shiftedBitSum_nonneg_of_high_bits {m n t x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1))
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0)
    (hle : y ≤ oddSlope m x z) :
    0 ≤ shiftedBitSum (4 * m + 3) n t x y z :=
  shiftedBitSum_nonneg_of_bitAt_xor_eq_zero hx hy hz
    (hxor (n - t) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n t⟩)) hle

/-- Downward propagation of the upper-threshold bound: if `t < j` and
`(4m + 3) · 2 ^ (n - t) ≤ S_t`, then `(4m + 3) · 2 ^ (n - j) ≤ S_j`. -/
theorem le_shiftedBitSum_of_lt {m n t j x y z : ℕ} (htj : t < j)
    (hst : (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z) :
    (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - j) ≤ shiftedBitSum (4 * m + 3) n j x y z := by
  have hsum_ge :
      -(4 * m + 3 : ℤ) * ((2 : ℤ) ^ (n - t) - (2 : ℤ) ^ (n - j)) ≤
        ∑ i ∈ Finset.Ico (n - j) (n - t),
          ((bitAt x i : ℤ) + (bitAt z i : ℤ) - (4 * m + 3 : ℕ) * (bitAt y i : ℤ)) *
            (2 : ℤ) ^ i := by
    calc
      -(4 * m + 3 : ℤ) * ((2 : ℤ) ^ (n - t) - (2 : ℤ) ^ (n - j))
          = -(4 * m + 3 : ℤ) * ∑ i ∈ Finset.Ico (n - j) (n - t), (2 : ℤ) ^ i := by
        rw [sum_Ico_two_pow_int (Nat.sub_le_sub_left (Nat.le_of_lt htj) n)]
      _ = ∑ i ∈ Finset.Ico (n - j) (n - t), -(4 * m + 3 : ℤ) * (2 : ℤ) ^ i :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.Ico (n - j) (n - t),
            ((bitAt x i : ℤ) + (bitAt z i : ℤ) - (4 * m + 3 : ℕ) * (bitAt y i : ℤ)) *
              (2 : ℤ) ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hxi : (0 : ℤ) ≤ (bitAt x i : ℤ) := Int.natCast_nonneg _
        have hzi : (0 : ℤ) ≤ (bitAt z i : ℤ) := Int.natCast_nonneg _
        have hyi : (bitAt y i : ℤ) ≤ 1 := Nat.cast_le.mpr (bitAt_le_one y i)
        have hmul : ((4 * m + 3 : ℕ) : ℤ) * (bitAt y i : ℤ) ≤ (4 * m + 3 : ℤ) := by
          calc
            ((4 * m + 3 : ℕ) : ℤ) * (bitAt y i : ℤ) ≤ ((4 * m + 3 : ℕ) : ℤ) * 1 :=
              mul_le_mul_of_nonneg_left hyi (Int.natCast_nonneg _)
            _ = (4 * m + 3 : ℤ) := by push_cast; ring
        exact mul_le_mul_of_nonneg_right (by omega) (two_pow_int_nonneg i)
  have hident : -(4 * m + 3 : ℤ) * ((2 : ℤ) ^ (n - t) - (2 : ℤ) ^ (n - j)) +
      (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t) = (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - j) := by ring
  rw [shiftedBitSum_split (Nat.le_of_lt htj)]; omega

private lemma odd_y_bit_coeff_eq {m x y z d : ℕ}
    (hbits : (bitAt x d = 1 ∧ bitAt y d = 1 ∧ bitAt z d = 0) ∨
      (bitAt x d = 0 ∧ bitAt y d = 1 ∧ bitAt z d = 1)) :
    (bitAt x d : ℤ) + (bitAt z d : ℤ) - ((4 * m + 3 : ℕ) : ℤ) * (bitAt y d : ℤ) =
      -(4 * (m : ℤ) + 2) := by
  rcases hbits with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;> rw [hx, hy, hz] <;> push_cast <;> ring

/-- One-step transition from `S_t ≤ 2m · 2 ^ (n - t)` when the next bit triple `(x, y, z)` at
`n - t - 1` is `(1, 1, 0)` or `(0, 1, 1)`: the partial sum `S_{t + 1}` becomes strictly
negative. -/
theorem shiftedBitSum_succ_lt_zero_of_le_two_mul {m n t x y z : ℕ}
    (ht : t + 1 ≤ n)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z ≤ (2 * m : ℤ) * (2 : ℤ) ^ (n - t))
    (hbits :
      (bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 0) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 1)) :
    shiftedBitSum (4 * m + 3) n (t + 1) x y z < 0 := by
  rw [shiftedBitSum_succ ht, odd_y_bit_coeff_eq hbits]
  rw [two_pow_sub_eq ht] at hhi
  have hpow_pos := two_pow_int_pos (n - t - 1)
  have hsum : (2 * (m : ℤ)) * (2 * (2 : ℤ) ^ (n - t - 1)) +
      -(4 * (m : ℤ) + 2) * (2 : ℤ) ^ (n - t - 1) = (-2 : ℤ) * (2 : ℤ) ^ (n - t - 1) := by ring
  omega

/-- One-step transition from `0 ≤ S_t ≤ 2m · 2 ^ (n - t)` when the next bit triple `(x, y, z)` at
`n - t - 1` is `(1, 0, 1)` or `(0, 0, 0)`: `0 ≤ S_{t + 1} < (4m + 3) · 2 ^ (n - t - 1)`. -/
theorem shiftedBitSum_succ_bounds_of_le_two_mul {m n t x y z : ℕ}
    (ht : t + 1 ≤ n)
    (hlo : 0 ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z ≤ (2 * m : ℤ) * (2 : ℤ) ^ (n - t))
    (hbits :
      (bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 1) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 0)) :
    0 ≤ shiftedBitSum (4 * m + 3) n (t + 1) x y z ∧
      shiftedBitSum (4 * m + 3) n (t + 1) x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1) := by
  rw [shiftedBitSum_succ ht]; rw [two_pow_sub_eq ht] at hhi
  have hpow_pos := two_pow_int_pos (n - t - 1)
  rcases hbits with ⟨hx1, hy0, hz1⟩ | ⟨hx0, hy0, hz0⟩
  · rw [hx1, hy0, hz1]; push_cast
    have h1 : (2 * (m : ℤ)) * (2 * (2 : ℤ) ^ (n - t - 1)) +
        (1 + 1 - (4 * (m : ℤ) + 3) * 0) * (2 : ℤ) ^ (n - t - 1) =
        (4 * (m : ℤ) + 2) * (2 : ℤ) ^ (n - t - 1) := by ring
    have h2 := mul_lt_mul_of_pos_right (by omega : 4 * (m : ℤ) + 2 < 4 * (m : ℤ) + 3) hpow_pos
    omega
  · rw [hx0, hy0, hz0]; push_cast
    have h1 : (2 * (m : ℤ)) * (2 * (2 : ℤ) ^ (n - t - 1)) +
        (0 + 0 - (4 * (m : ℤ) + 3) * 0) * (2 : ℤ) ^ (n - t - 1) =
        (4 * (m : ℤ)) * (2 : ℤ) ^ (n - t - 1) := by ring
    have h2 := mul_lt_mul_of_pos_right (by omega : 4 * (m : ℤ) < 4 * (m : ℤ) + 3) hpow_pos
    omega

/-- Combined transition theorem for `0 ≤ S_t ≤ 2m · 2 ^ (n - t)` covering both bit-triple cases
`(1, 1, 0) / (0, 1, 1)` and `(1, 0, 1) / (0, 0, 0)` at index `n - t - 1`. -/
theorem shiftedBitSum_succ_of_le_two_mul {m n t x y z : ℕ}
    (ht : t + 1 ≤ n)
    (hlo : 0 ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z ≤ (2 * m : ℤ) * (2 : ℤ) ^ (n - t)) :
    (((bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 0) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 1)) →
      shiftedBitSum (4 * m + 3) n (t + 1) x y z < 0) ∧
    (((bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 1) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 0)) →
      0 ≤ shiftedBitSum (4 * m + 3) n (t + 1) x y z ∧
        shiftedBitSum (4 * m + 3) n (t + 1) x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1)) :=
  ⟨shiftedBitSum_succ_lt_zero_of_le_two_mul ht hhi,
    shiftedBitSum_succ_bounds_of_le_two_mul ht hlo hhi⟩

/-- One-step transition from `(2m + 2) · 2 ^ (n - t) ≤ S_t < (4m + 3) · 2 ^ (n - t)` under
vanishing `(n - t)`-th XOR bit when the bit triple at `n - t - 1` is `(1, 1, 0)` or `(0, 1, 1)`:
`0 ≤ S_{t + 1} < (4m + 3) · 2 ^ (n - t - 1)`. -/
theorem shiftedBitSum_succ_bounds_of_two_mul_add_two_le_of_bitAt {m n t x y z : ℕ}
    (ht : t + 1 ≤ n)
    (hlo : (2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t))
    (hbit : bitAt x (n - t) ^^^ bitAt y (n - t) ^^^ bitAt z (n - t) = 0)
    (hbits :
      (bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 0) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 1)) :
    0 ≤ shiftedBitSum (4 * m + 3) n (t + 1) x y z ∧
      shiftedBitSum (4 * m + 3) n (t + 1) x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1) := by
  obtain ⟨a, ⟨r, rfl⟩, ha_eq⟩ := exists_even_mul_two_pow_shiftedBitSum_of_bitAt (m := m) hbit
  have hpow_t_pos := two_pow_int_pos (n - t)
  have hr_le : r + r ≤ 4 * (m : ℤ) + 2 := by
    have hlt := lt_of_mul_lt_mul_right (ha_eq ▸ hhi) (le_of_lt hpow_t_pos)
    omega
  have hst_le : shiftedBitSum (4 * m + 3) n t x y z ≤ (4 * (m : ℤ) + 2) * (2 : ℤ) ^ (n - t) :=
    ha_eq ▸ mul_le_mul_of_nonneg_right hr_le (le_of_lt hpow_t_pos)
  rw [shiftedBitSum_succ ht, odd_y_bit_coeff_eq hbits]
  rw [two_pow_sub_eq ht] at hlo hst_le
  have hpow_pos := two_pow_int_pos (n - t - 1)
  have hlow_eq : (2 * (m : ℤ) + 2) * (2 * (2 : ℤ) ^ (n - t - 1)) +
      -(4 * (m : ℤ) + 2) * (2 : ℤ) ^ (n - t - 1) = 2 * (2 : ℤ) ^ (n - t - 1) := by ring
  have hhigh_eq : (4 * (m : ℤ) + 2) * (2 * (2 : ℤ) ^ (n - t - 1)) +
      -(4 * (m : ℤ) + 2) * (2 : ℤ) ^ (n - t - 1) = (4 * (m : ℤ) + 2) * (2 : ℤ) ^ (n - t - 1) := by
    ring
  have hstrict := mul_lt_mul_of_pos_right (by omega : 4 * (m : ℤ) + 2 < 4 * (m : ℤ) + 3) hpow_pos
  omega

/-- One-step transition from `(2m + 2) · 2 ^ (n - t) ≤ S_t < (4m + 3) · 2 ^ (n - t)` under
vanishing XOR bits on `Finset.Icc (n - t) n` when the bit triple at `n - t - 1` is `(1, 1, 0)` or
`(0, 1, 1)`: `0 ≤ S_{t + 1} < (4m + 3) · 2 ^ (n - t - 1)`. -/
theorem shiftedBitSum_succ_bounds_of_two_mul_add_two_le {m n t x y z : ℕ}
    (ht : t + 1 ≤ n)
    (hlo : (2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t))
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0)
    (hbits :
      (bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 0) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 1)) :
    0 ≤ shiftedBitSum (4 * m + 3) n (t + 1) x y z ∧
      shiftedBitSum (4 * m + 3) n (t + 1) x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1) :=
  shiftedBitSum_succ_bounds_of_two_mul_add_two_le_of_bitAt ht hlo hhi
    (hxor (n - t) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n t⟩)) hbits

/-- One-step transition from `(2m + 2) · 2 ^ (n - t) ≤ S_t` when the bit triple at `n - t - 1` is
`(1, 0, 1)` or `(0, 0, 0)`: `(4m + 3) · 2 ^ (n - t - 1) ≤ S_{t + 1}`. -/
theorem le_shiftedBitSum_succ_of_two_mul_add_two_le {m n t x y z : ℕ}
    (ht : t + 1 ≤ n)
    (hlo : (2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hbits :
      (bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 1) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 0)) :
    (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1) ≤ shiftedBitSum (4 * m + 3) n (t + 1) x y z := by
  rw [shiftedBitSum_succ ht]; rw [two_pow_sub_eq ht] at hlo
  have hpow_pos := two_pow_int_pos (n - t - 1)
  have h1 : (4 * (m : ℤ) + 3) * (2 : ℤ) ^ (n - t - 1) ≤
      (2 * (m : ℤ) + 2) * (2 * (2 : ℤ) ^ (n - t - 1)) := by
    rw [show (2 * (m : ℤ) + 2) * (2 * (2 : ℤ) ^ (n - t - 1)) =
      (4 * (m : ℤ) + 4) * (2 : ℤ) ^ (n - t - 1) by ring]
    exact mul_le_mul_of_nonneg_right (by omega) (le_of_lt hpow_pos)
  rcases hbits with ⟨hx1, hy0, hz1⟩ | ⟨hx0, hy0, hz0⟩
  · rw [hx1, hy0, hz1]; push_cast
    have hnonneg : (0 : ℤ) ≤ (1 + 1 - (4 * (m : ℤ) + 3) * 0) * (2 : ℤ) ^ (n - t - 1) :=
      mul_nonneg (by omega) (le_of_lt hpow_pos)
    omega
  · rw [hx0, hy0, hz0]; push_cast
    have hzero : (0 + 0 - (4 * (m : ℤ) + 3) * 0) * (2 : ℤ) ^ (n - t - 1) = 0 := by ring
    omega

/-- Combined transition theorem for `(2m + 2) · 2 ^ (n - t) ≤ S_t < (4m + 3) · 2 ^ (n - t)` with
vanishing XOR bits on `Finset.Icc (n - t) n`, covering both bit-triple cases `(1, 1, 0) / (0, 1, 1)`
and `(1, 0, 1) / (0, 0, 0)` at index `n - t - 1`. -/
theorem shiftedBitSum_succ_of_two_mul_add_two_le {m n t x y z : ℕ}
    (ht : t + 1 ≤ n)
    (hlo : (2 * m + 2 : ℤ) * (2 : ℤ) ^ (n - t) ≤ shiftedBitSum (4 * m + 3) n t x y z)
    (hhi : shiftedBitSum (4 * m + 3) n t x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t))
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0) :
    (((bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 0) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 1)) →
      0 ≤ shiftedBitSum (4 * m + 3) n (t + 1) x y z ∧
        shiftedBitSum (4 * m + 3) n (t + 1) x y z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1)) ∧
    (((bitAt x (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 1) ∨
        (bitAt x (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 0)) →
      (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1) ≤ shiftedBitSum (4 * m + 3) n (t + 1) x y z) :=
  ⟨shiftedBitSum_succ_bounds_of_two_mul_add_two_le ht hlo hhi hxor,
    le_shiftedBitSum_succ_of_two_mul_add_two_le ht hlo⟩

end Papers.arxiv_2205_11884
