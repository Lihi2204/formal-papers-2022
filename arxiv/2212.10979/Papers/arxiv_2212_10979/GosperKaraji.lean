module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On Gosper-Karaji
   algebraic Identities", arXiv:2212.10979, https://arxiv.org/abs/2212.10979. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10979.KarajiSumming

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Gosper-Karaji Algebraic Identities

This module formalizes Section 3 (*Gosper-Karaji Algebraic Identites*, lines 412–505) of Hossein
Teimoori Faal, *On Gosper-Karaji algebraic Identities* (`arXiv:2212.10979`,
`GosperKarajiDec2022.tex`), developing:

1. **Corrected antidifferences and creative telescoping**: backward- and forward-difference
   telescoping sums over `Finset.Icc 1 n` (`sum_Icc_sub_prev`, `sum_Icc_sub_prev_of_zero`,
   `sum_Icc_sub_prev_shifted`, `sum_Icc_sub_succ`).
2. **2D multiplication-table Gosper-Karaji identity (`m = 2`)**: the partial-sum sequence
   `partialSumSeq`, the 2D identity `karaji_mulTable_2d_sum` derived directly from
   `karaji_L_sum_2d` with `a i j = t i * t j`, and its difference-of-squares telescoping form.
3. **3D and general $m$-dimensional Gosper-Karaji identities and Erratum 6**: the polynomial
   remainder `gosperKarajiRemainder`, its power-difference identity
   `mul_gosperKarajiRemainder_eq_pow_sub_pow`, the general $m$-dimensional identity
   `sum_Icc_mul_gosperKarajiRemainder`, the 3D specialization `karaji_mulTable_3d_sum` derived
   from `karaji_L_sum_3d` with `a i j k = t i * t j * t k`, and counterexamples plus repairs
   for the printed formula discrepancies in Section 3.
4. **Example 3.1 (`f_k = 1`, `s_k = k`)**: telescoping of `1`, odd integers summing to `n ^ 2`,
   the $m = 3$ binomial identity `∑ k ∈ Icc 1 n, k.choose 2 = (n + 1).choose 3`, and the $m = 4$
   identity `∑ k ∈ Icc 1 n, (2 * k - 1) ^ 3 = (2 * ∑ k ∈ Icc 1 n, (2 * k - 1)).choose 2`.

## Main declarations

- **Creative telescoping**: `Papers.arxiv_2212_10979.sum_Icc_sub_prev`,
  `Papers.arxiv_2212_10979.sum_Icc_sub_prev_of_zero`,
  `Papers.arxiv_2212_10979.sum_Icc_sub_prev_shifted`,
  `Papers.arxiv_2212_10979.sum_Icc_sub_succ`
- **Partial sums and 2D multiplication-table identity**:
  `Papers.arxiv_2212_10979.partialSumSeq`,
  `Papers.arxiv_2212_10979.partialSumSeq_def`,
  `Papers.arxiv_2212_10979.partialSumSeq_zero`,
  `Papers.arxiv_2212_10979.partialSumSeq_succ`,
  `Papers.arxiv_2212_10979.partialSumSeq_sub_prev`,
  `Papers.arxiv_2212_10979.karaji_mulTable_2d_sum`,
  `Papers.arxiv_2212_10979.mul_two_mul_sub_self_eq_sq_sub_sq`,
  `Papers.arxiv_2212_10979.mul_two_mul_sub_eq_sq_sub_prev_sq`,
  `Papers.arxiv_2212_10979.sum_Icc_sq_sub_prev_sq`
- **3D and general $m$-dimensional identities**:
  `Papers.arxiv_2212_10979.gosperKarajiRemainder`,
  `Papers.arxiv_2212_10979.gosperKarajiRemainder_def`,
  `Papers.arxiv_2212_10979.gosperKarajiRemainder_zero`,
  `Papers.arxiv_2212_10979.gosperKarajiRemainder_one`,
  `Papers.arxiv_2212_10979.gosperKarajiRemainder_two`,
  `Papers.arxiv_2212_10979.gosperKarajiRemainder_three`,
  `Papers.arxiv_2212_10979.gosperKarajiRemainder_four`,
  `Papers.arxiv_2212_10979.mul_gosperKarajiRemainder_eq_pow_sub_pow`,
  `Papers.arxiv_2212_10979.sum_Icc_pow_sub_prev_pow`,
  `Papers.arxiv_2212_10979.sum_Icc_mul_gosperKarajiRemainder_of_antidiff`,
  `Papers.arxiv_2212_10979.sum_Icc_mul_gosperKarajiRemainder`,
  `Papers.arxiv_2212_10979.karaji_mulTable_3d_sum`,
  `Papers.arxiv_2212_10979.karaji_mulTable_3d_sum_eq_remainder`
- **Section 3 errata counterexamples**:
  `Papers.arxiv_2212_10979.erratum6_m3_counterexample`,
  `Papers.arxiv_2212_10979.erratum6_general_m_counterexample`
- **Example 3.1**: `Papers.arxiv_2212_10979.ex31_telescoping_ones`,
  `Papers.arxiv_2212_10979.ex31_m2_ring`, `Papers.arxiv_2212_10979.ex31_m2_nat`,
  `Papers.arxiv_2212_10979.ex31_m3_nat`, `Papers.arxiv_2212_10979.ex31_m4_closed_form`,
  `Papers.arxiv_2212_10979.ex31_m4_nat`

## Source correspondence

- `GosperKarajiDec2022.tex`, Section 3 (lines 412–505):
  - Lines 419–439: `sum_Icc_sub_prev`, `sum_Icc_sub_prev_of_zero`, `sum_Icc_sub_prev_shifted`,
    `sum_Icc_sub_succ`
  - Lines 447–463: `partialSumSeq`, `partialSumSeq_sub_prev`, `karaji_mulTable_2d_sum`,
    `mul_two_mul_sub_self_eq_sq_sub_sq`, `mul_two_mul_sub_eq_sq_sub_prev_sq`,
    `sum_Icc_sq_sub_prev_sq`
  - Lines 464–471: `karaji_mulTable_3d_sum`, `karaji_mulTable_3d_sum_eq_remainder`,
    `gosperKarajiRemainder_three`, `erratum6_m3_counterexample`
  - Lines 472–482: `gosperKarajiRemainder`, `mul_gosperKarajiRemainder_eq_pow_sub_pow`,
    `sum_Icc_pow_sub_prev_pow`, `sum_Icc_mul_gosperKarajiRemainder_of_antidiff`,
    `sum_Icc_mul_gosperKarajiRemainder`, `erratum6_general_m_counterexample`
  - Example 3.1 (lines 484–505): `ex31_telescoping_ones`, `ex31_m2_ring`, `ex31_m2_nat`,
    `ex31_m3_nat`, `ex31_m4_closed_form`, `ex31_m4_nat`

## Formalization Notes

- Lines 419–423: The prose defines $f_k = F_{k+1} - F_k$ (forward difference, summing to
  $F_{n+1} - F_1$ in `sum_Icc_sub_succ`) and then displays the backward-difference telescoping sum
  $\sum_{k=1}^n \{(F_k - F_0) - (F_{k-1} - F_0)\} = F_n$ (`sum_Icc_sub_prev_shifted` /
  `sum_Icc_sub_prev_of_zero`), which corresponds to $f_k = F_k - F_{k-1}$ (used throughout the
  rest of Section 3 as $t_k = s_k - s_{k-1}$).
- Erratum 6 (lines 467 and 475–479):
  1. Line 467 prints $t_k R_k = s_n^3$ (omitting $\sum_{k=1}^n$ on the LHS) and
     $t_k R_k = 3s_k^2 - 3s_k t_k + t_k^2$ (omitting the factor $t_k$ on the RHS, or writing
     $t_k R_k$ in place of $R_k$). Witnessed in `erratum6_m3_counterexample` and repaired in
     `gosperKarajiRemainder_three` and `karaji_mulTable_3d_sum`.
  2. Lines 475–478 similarly print $t_k R_k = s_n^m$ without $\sum_{k=1}^n$, and print
     $t_k R_k = \binom{m}{1} s_k^{m-1} - \binom{m}{2} s_k^{m-1} t_k + \cdots +
     (-1)^m \binom{m}{m} t_k^m$, mixing $R_k$ and $t_k R_k$, keeping exponent $m - 1$ instead of
     $m - j$ on $s_k$, and using sign $(-1)^m$ instead of $(-1)^{m-1}$ on the last term.
     Witnessed at $m = 3$ in `erratum6_general_m_counterexample` and repaired in
     `gosperKarajiRemainder`, `mul_gosperKarajiRemainder_eq_pow_sub_pow`, and
     `sum_Icc_mul_gosperKarajiRemainder`.
-/

public section

namespace Papers.arxiv_2212_10979

open Finset

private lemma sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Finset.sum_range_succ]

/-! ### Corrected Antidifference and Creative Telescoping -/

/-- Backward-difference creative telescoping over `{1, ..., n}` in any additive commutative
group: `∑_{k=1}^n (F k - F (k - 1)) = F n - F 0`. -/
theorem sum_Icc_sub_prev {G : Type*} [AddCommGroup G] (F : ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (F k - F (k - 1))) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.add_sub_cancel]
    abel

/-- Backward-difference creative telescoping when the initial value satisfies `F 0 = 0`. -/
theorem sum_Icc_sub_prev_of_zero {G : Type*} [AddCommGroup G] {F : ℕ → G} (hF0 : F 0 = 0)
    (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (F k - F (k - 1))) = F n := by
  rw [sum_Icc_sub_prev, hF0, sub_zero]

/-- Corrected-antidifference telescoping using `k ↦ F k - F 0`, whose value at `0` vanishes. -/
theorem sum_Icc_sub_prev_shifted {G : Type*} [AddCommGroup G] (F : ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ((F k - F 0) - (F (k - 1) - F 0))) = F n - F 0 :=
  sum_Icc_sub_prev_of_zero (F := fun k ↦ F k - F 0) (sub_self (F 0)) n

/-- Forward-difference telescoping over `{1, ..., n}` in any additive commutative group:
`∑_{k=1}^n (F (k + 1) - F k) = F (n + 1) - F 1`. -/
theorem sum_Icc_sub_succ {G : Type*} [AddCommGroup G] (F : ℕ → G) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (F (k + 1) - F k)) = F (n + 1) - F 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    abel

/-! ### 2D Multiplication-Table Gosper-Karaji Identity -/

/-- Partial-sum sequence `s_k = ∑_{i=1}^k t_i` in an additive commutative monoid, satisfying
`s_0 = 0` and `s_k - s_{k-1} = t_k` for `k ≥ 1`. -/
def partialSumSeq {M : Type*} [AddCommMonoid M] (t : ℕ → M) (k : ℕ) : M :=
  ∑ i ∈ Finset.Icc 1 k, t i

/-- Unfolding equation for `partialSumSeq`. -/
lemma partialSumSeq_def {M : Type*} [AddCommMonoid M] (t : ℕ → M) (k : ℕ) :
    partialSumSeq t k = ∑ i ∈ Finset.Icc 1 k, t i := by
  rfl

/-- At `k = 0`, `partialSumSeq t 0 = 0`. -/
@[simp, grind =]
lemma partialSumSeq_zero {M : Type*} [AddCommMonoid M] (t : ℕ → M) :
    partialSumSeq t 0 = 0 := by
  simp [partialSumSeq_def]

/-- Successor recurrence `partialSumSeq t (k + 1) = partialSumSeq t k + t (k + 1)`. -/
@[simp, grind =]
lemma partialSumSeq_succ {M : Type*} [AddCommMonoid M] (t : ℕ → M) (k : ℕ) :
    partialSumSeq t (k + 1) = partialSumSeq t k + t (k + 1) := by
  rw [partialSumSeq_def, Finset.sum_Icc_succ_top (Nat.succ_pos k), ← partialSumSeq_def]

/-- First-order backward difference `partialSumSeq t k - partialSumSeq t (k - 1) = t k`
for `1 ≤ k`. -/
theorem partialSumSeq_sub_prev {G : Type*} [AddCommGroup G] (t : ℕ → G) {k : ℕ} (hk : 1 ≤ k) :
    partialSumSeq t k - partialSumSeq t (k - 1) = t k := by
  rcases k with _ | m
  · omega
  · rw [Nat.succ_sub_one, partialSumSeq_succ, add_sub_cancel_left]

private lemma partialSumSeq_one_eq_natCast {R : Type*} [CommRing R] (k : ℕ) :
    partialSumSeq (fun _ : ℕ ↦ (1 : R)) k = (k : R) := by
  rw [partialSumSeq_def, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  simp

/-- Two-dimensional multiplication-table Gosper-Karaji identity over any commutative ring `R`,
derived directly from `karaji_L_sum_2d` with `a_{ij} = t_i t_j`:
`∑_{k=1}^n t_k (2 s_k - t_k) = s_n^2`. -/
theorem karaji_mulTable_2d_sum {R : Type*} [CommRing R] (t : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, t k * (2 * partialSumSeq t k - t k) = partialSumSeq t n ^ 2 := by
  have h := (karaji_L_sum_2d (fun i j ↦ t i * t j) n).symm
  have hlhs : (∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, t i * t k) + (∑ j ∈ Finset.Icc 1 k, t k * t j) - t k * t k)) =
      ∑ k ∈ Finset.Icc 1 n, t k * (2 * partialSumSeq t k - t k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← partialSumSeq_def]
    ring
  have hrhs : (∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, t k * t i) =
      partialSumSeq t n ^ 2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← partialSumSeq_def, sq]
  rw [hlhs, hrhs] at h
  exact h

/-- Algebraic difference-of-squares factorization `t * (2 * s - t) = s ^ 2 - (s - t) ^ 2`. -/
theorem mul_two_mul_sub_self_eq_sq_sub_sq {R : Type*} [CommRing R] (s t : R) :
    t * (2 * s - t) = s ^ 2 - (s - t) ^ 2 := by
  ring

/-- Difference-of-squares form along a sequence satisfying `s k - s (k - 1) = t k`. -/
theorem mul_two_mul_sub_eq_sq_sub_prev_sq {R : Type*} [CommRing R] {s t : ℕ → R} {k : ℕ}
    (hk : s k - s (k - 1) = t k) :
    t k * (2 * s k - t k) = s k ^ 2 - s (k - 1) ^ 2 := by
  rw [mul_two_mul_sub_self_eq_sq_sub_sq, ← hk, sub_sub_cancel]

/-- Telescoping sum of squared differences `∑_{k=1}^n (s_k^2 - s_{k-1}^2) = s_n^2`
when `s_0 = 0`. -/
theorem sum_Icc_sq_sub_prev_sq {R : Type*} [CommRing R] {s : ℕ → R} (hs0 : s 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (s k ^ 2 - s (k - 1) ^ 2) = s n ^ 2 := by
  simpa using sum_Icc_sub_prev_of_zero (F := fun k ↦ s k ^ 2) (by simp [hs0]) n

/-! ### 3D and General `m`-Dimensional Gosper-Karaji Identities and Erratum 6 -/

/-- The `m`-dimensional Gosper-Karaji remainder polynomial
`R_m(s, t) = ∑_{j=1}^m (-1)^{j-1} \binom{m}{j} s^{m-j} t^{j-1}`, satisfying
`t * R_m(s, t) = s^m - (s - t)^m` for `m ≥ 1`. -/
def gosperKarajiRemainder {R : Type*} [CommRing R] (m : ℕ) (s t : R) : R :=
  ∑ j ∈ Finset.Icc 1 m, (-1 : R) ^ (j - 1) * (m.choose j : R) * s ^ (m - j) * t ^ (j - 1)

/-- Unfolding equation for `gosperKarajiRemainder`. -/
lemma gosperKarajiRemainder_def {R : Type*} [CommRing R] (m : ℕ) (s t : R) :
    gosperKarajiRemainder m s t =
      ∑ j ∈ Finset.Icc 1 m, (-1 : R) ^ (j - 1) * (m.choose j : R) * s ^ (m - j) * t ^ (j - 1) := by
  rfl

/-- At `m = 0`, `gosperKarajiRemainder 0 s t = 0`. -/
@[simp, grind =]
lemma gosperKarajiRemainder_zero {R : Type*} [CommRing R] (s t : R) :
    gosperKarajiRemainder 0 s t = 0 := by
  simp [gosperKarajiRemainder_def]

/-- At `m = 1`, `gosperKarajiRemainder 1 s t = 1`. -/
@[simp, grind =]
lemma gosperKarajiRemainder_one {R : Type*} [CommRing R] (s t : R) :
    gosperKarajiRemainder 1 s t = 1 := by
  simp [gosperKarajiRemainder_def]

/-- At `m = 2`, `gosperKarajiRemainder 2 s t = 2 * s - t`. -/
@[simp, grind =]
lemma gosperKarajiRemainder_two {R : Type*} [CommRing R] (s t : R) :
    gosperKarajiRemainder 2 s t = 2 * s - t := by
  rw [gosperKarajiRemainder_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

/-- At `m = 3`, `gosperKarajiRemainder 3 s t = 3 * s ^ 2 - 3 * s * t + t ^ 2`. -/
@[simp, grind =]
lemma gosperKarajiRemainder_three {R : Type*} [CommRing R] (s t : R) :
    gosperKarajiRemainder 3 s t = 3 * s ^ 2 - 3 * s * t + t ^ 2 := by
  rw [gosperKarajiRemainder_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

/-- At `m = 4`, `gosperKarajiRemainder 4 s t = 4 * s ^ 3 - 6 * s ^ 2 * t + 4 * s * t ^ 2 - t ^ 3`.
-/
@[simp, grind =]
lemma gosperKarajiRemainder_four {R : Type*} [CommRing R] (s t : R) :
    gosperKarajiRemainder 4 s t = 4 * s ^ 3 - 6 * s ^ 2 * t + 4 * s * t ^ 2 - t ^ 3 := by
  rw [gosperKarajiRemainder_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ 4),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton]
  norm_num [Nat.choose]
  ring

/-- Fundamental algebraic identity `t * R_m(s, t) = s^m - (s - t)^m` for `m ≥ 1`, proved via the
binomial expansion `sub_pow`. -/
theorem mul_gosperKarajiRemainder_eq_pow_sub_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (s t : R) :
    t * gosperKarajiRemainder m s t = s ^ m - (s - t) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hsub : (s - t) ^ (k + 1) =
      s ^ (k + 1) - t * ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ i * ((k + 1).choose (i + 1) : R) * s ^ (k - i) * t ^ i := by
    rw [sub_pow, ← Finset.sum_range_reflect]
    have hrefl : (∑ j ∈ Finset.range (k + 1 + 1),
        (-1 : R) ^ (k + 1 + 1 - 1 - j + (k + 1)) * s ^ (k + 1 + 1 - 1 - j) *
          t ^ (k + 1 - (k + 1 + 1 - 1 - j)) * ((k + 1).choose (k + 1 + 1 - 1 - j) : R)) =
        ∑ j ∈ Finset.range (k + 2),
          (-1 : R) ^ j * ((k + 1).choose j : R) * s ^ (k + 1 - j) * t ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel]
      have hsign : (-1 : R) ^ (k + 1 - j + (k + 1)) = (-1 : R) ^ j := by
        have heven : k + 1 - j + (k + 1) = j + 2 * (k + 1 - j) := by omega
        rw [heven, pow_add, pow_mul]
        simp
      rw [hsign, Nat.sub_sub_self hjle, Nat.choose_symm hjle]
      ring
    rw [hrefl, Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, mul_one]
    have htail : (∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ (i + 1) * ((k + 1).choose (i + 1) : R) * s ^ (k + 1 - (i + 1)) *
          t ^ (i + 1)) =
        -(t * ∑ i ∈ Finset.range (k + 1),
          (-1 : R) ^ i * ((k + 1).choose (i + 1) : R) * s ^ (k - i) * t ^ i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ, pow_succ]
      ring
    rw [htail, add_comm, ← sub_eq_add_neg]
  have hrem : gosperKarajiRemainder (k + 1) s t =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ i * ((k + 1).choose (i + 1) : R) * s ^ (k - i) * t ^ i := by
    rw [gosperKarajiRemainder_def, sum_Icc_one_eq_sum_range_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show i + 1 - 1 = i by omega, show k + 1 - (i + 1) = k - i by omega]
  rw [hrem, hsub, sub_sub_cancel]

/-- Telescoping sum of `m`-th power differences `∑_{k=1}^n (s_k^m - s_{k-1}^m) = s_n^m`
for `m ≥ 1` and `s_0 = 0`. -/
theorem sum_Icc_pow_sub_prev_pow {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) {s : ℕ → R}
    (hs0 : s 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (s k ^ m - s (k - 1) ^ m) = s n ^ m := by
  refine sum_Icc_sub_prev_of_zero (F := fun k ↦ s k ^ m) ?_ n
  simp [hs0, zero_pow (by omega : m ≠ 0)]

/-- General `m`-dimensional Gosper-Karaji identity (`m ≥ 1`) for any antidifference pair `(s, t)`
with `s_0 = 0` and `s_k - s_{k-1} = t_k` for all `k ≥ 1`. -/
theorem sum_Icc_mul_gosperKarajiRemainder_of_antidiff {R : Type*} [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) {s t : ℕ → R} (hs0 : s 0 = 0) (hst : ∀ k : ℕ, 1 ≤ k → s k - s (k - 1) = t k)
    (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, t k * gosperKarajiRemainder m (s k) (t k) = s n ^ m := by
  have hcongr : (∑ k ∈ Finset.Icc 1 n, t k * gosperKarajiRemainder m (s k) (t k)) =
      ∑ k ∈ Finset.Icc 1 n, (s k ^ m - s (k - 1) ^ m) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mul_gosperKarajiRemainder_eq_pow_sub_pow hm, ← hst k (Finset.mem_Icc.mp hk).1,
      sub_sub_cancel]
  rw [hcongr, sum_Icc_pow_sub_prev_pow hm hs0]

/-- General `m`-dimensional multiplication-table Gosper-Karaji identity (`m ≥ 1`) for the partial
sum sequence `s_k = partialSumSeq t k`:
`∑_{k=1}^n t_k R_m(s_k, t_k) = s_n^m`. -/
theorem sum_Icc_mul_gosperKarajiRemainder {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, t k * gosperKarajiRemainder m (partialSumSeq t k) (t k) =
      partialSumSeq t n ^ m :=
  sum_Icc_mul_gosperKarajiRemainder_of_antidiff hm (partialSumSeq_zero t)
    (fun _ hk ↦ partialSumSeq_sub_prev t hk) n

private lemma sum_Icc_sq_mul_of_eq {R : Type*} [CommRing R] (t : ℕ → R) (m k : ℕ)
    (f : ℕ → ℕ → R) (hf : ∀ i j : ℕ, f i j = t k * (t i * t j)) :
    (∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, f i j) = t k * partialSumSeq t m ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hf i j]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← partialSumSeq_def]
  ring

private lemma sum_Icc_mul_sq_of_eq {R : Type*} [CommRing R] (t : ℕ → R) (k : ℕ)
    (f : ℕ → R) (hf : ∀ j : ℕ, f j = t k * (t j * t k)) :
    (∑ j ∈ Finset.Icc 1 k, f j) = t k * partialSumSeq t k * t k := by
  rw [Finset.sum_congr rfl fun j _ ↦ hf j]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← partialSumSeq_def]
  ring

/-- Three-dimensional multiplication-table Gosper-Karaji identity over any commutative ring `R`,
derived directly from `karaji_L_sum_3d` with `a_{ijk} = t_i t_j t_k`:
`∑_{k=1}^n t_k (3 s_k^2 - 3 s_k t_k + t_k^2) = s_n^3`. -/
theorem karaji_mulTable_3d_sum {R : Type*} [CommRing R] (t : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
        t k * (3 * partialSumSeq t k ^ 2 - 3 * partialSumSeq t k * t k + t k ^ 2) =
      partialSumSeq t n ^ 3 := by
  have h := (karaji_L_sum_3d (fun i j k ↦ t i * t j * t k) n).symm
  have hrhs : (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
      t i * t j * t k) = partialSumSeq t n ^ 3 := by
    have hstep : ∀ k : ℕ, (∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n, t i * t j * t k) =
        t k * partialSumSeq t n ^ 2 := fun k ↦
      sum_Icc_sq_mul_of_eq t n k (fun j i ↦ t i * t j * t k) (fun _ _ ↦ by ring)
    simp_rw [hstep, ← Finset.sum_mul, ← partialSumSeq_def]
    ring
  have hface : ∀ k : ℕ,
      (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, t k * t i * t j) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, t i * t k * t j) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, t i * t j * t k) =
      3 * t k * partialSumSeq t k ^ 2 := fun k ↦ by
    rw [sum_Icc_sq_mul_of_eq t k k (fun i j ↦ t k * t i * t j) (fun _ _ ↦ by ring),
      sum_Icc_sq_mul_of_eq t k k (fun i j ↦ t i * t k * t j) (fun _ _ ↦ by ring),
      sum_Icc_sq_mul_of_eq t k k (fun i j ↦ t i * t j * t k) (fun _ _ ↦ by ring)]
    ring
  have hedge : ∀ k : ℕ,
      (∑ j ∈ Finset.Icc 1 k, t k * t j * t k) +
        (∑ j ∈ Finset.Icc 1 k, t k * t k * t j) +
        (∑ i ∈ Finset.Icc 1 k, t i * t k * t k) =
      3 * t k * partialSumSeq t k * t k := fun k ↦ by
    rw [sum_Icc_mul_sq_of_eq t k (fun j ↦ t k * t j * t k) (fun _ ↦ by ring),
      sum_Icc_mul_sq_of_eq t k (fun j ↦ t k * t k * t j) (fun _ ↦ by ring),
      sum_Icc_mul_sq_of_eq t k (fun i ↦ t i * t k * t k) (fun _ ↦ by ring)]
    ring
  have h1 : (∑ k ∈ Finset.Icc 1 n,
      ((∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, t k * t i * t j) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, t i * t k * t j) +
        (∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, t i * t j * t k))) =
      ∑ k ∈ Finset.Icc 1 n, 3 * t k * partialSumSeq t k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ hface k
  have h2 : (∑ k ∈ Finset.Icc 1 n,
      ((∑ j ∈ Finset.Icc 1 k, t k * t j * t k) +
        (∑ j ∈ Finset.Icc 1 k, t k * t k * t j) +
        (∑ i ∈ Finset.Icc 1 k, t i * t k * t k))) =
      ∑ k ∈ Finset.Icc 1 n, 3 * t k * partialSumSeq t k * t k :=
    Finset.sum_congr rfl fun k _ ↦ hedge k
  rw [hrhs, h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] at h
  have hlhs : (∑ k ∈ Finset.Icc 1 n,
      (3 * t k * partialSumSeq t k ^ 2 - 3 * t k * partialSumSeq t k * t k + t k * t k * t k)) =
      ∑ k ∈ Finset.Icc 1 n,
        t k * (3 * partialSumSeq t k ^ 2 - 3 * partialSumSeq t k * t k + t k ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs] at h
  exact h

/-- Equivalence between `karaji_mulTable_3d_sum` and `sum_Icc_mul_gosperKarajiRemainder` at
`m = 3`. -/
theorem karaji_mulTable_3d_sum_eq_remainder {R : Type*} [CommRing R] (t : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
        t k * (3 * partialSumSeq t k ^ 2 - 3 * partialSumSeq t k * t k + t k ^ 2)) =
      ∑ k ∈ Finset.Icc 1 n, t k * gosperKarajiRemainder 3 (partialSumSeq t k) (t k) := by
  simp only [gosperKarajiRemainder_three]

/-- Counterexamples refuting both printed cubic formulas without the outer sum or factor `t_k`:
`t_k * R_3(s_k, t_k) = s_n^3` fails at `t ≡ 1`, `n = 2`, `k = 1` (`1 ≠ 8`), and
`t_k * R_3(s_k, t_k) = 3 s_k^2 - 3 s_k t_k + t_k^2` fails at `t ≡ 2`, `k = 1` (`8 ≠ 4`). -/
theorem erratum6_m3_counterexample :
    (∃ (t : ℕ → ℤ) (n k : ℕ), 1 ≤ k ∧ k ≤ n ∧
      t k * gosperKarajiRemainder 3 (partialSumSeq t k) (t k) ≠ partialSumSeq t n ^ 3) ∧
    (∃ (t : ℕ → ℤ) (k : ℕ), 1 ≤ k ∧
      t k * gosperKarajiRemainder 3 (partialSumSeq t k) (t k) ≠
        3 * partialSumSeq t k ^ 2 - 3 * partialSumSeq t k * t k + t k ^ 2) := by
  refine ⟨⟨fun _ ↦ 1, 2, 1, le_rfl, by decide, ?_⟩, ⟨fun _ ↦ 2, 1, le_rfl, ?_⟩⟩
  · rw [partialSumSeq_succ, partialSumSeq_succ, partialSumSeq_zero, gosperKarajiRemainder_three]
    norm_num
  · rw [partialSumSeq_succ, partialSumSeq_zero, gosperKarajiRemainder_three]
    norm_num

/-- Counterexamples refuting the unsummed `m`-dimensional identity `t_k * R_m(s_k, t_k) = s_n^m`
(at `m = 3`, `t ≡ 1`, `n = 2`, `k = 1`, where `1 ≠ 8`) and the printed `m = 3` expansion
`C(3,1) s_k^2 - C(3,2) s_k^2 t_k + (-1)^3 C(3,3) t_k^3` (at `t ≡ 1`, `k = 2`, where `7 ≠ -1`).
-/
theorem erratum6_general_m_counterexample :
    (∃ (t : ℕ → ℤ) (m n k : ℕ), 1 ≤ m ∧ 1 ≤ k ∧ k ≤ n ∧
      t k * gosperKarajiRemainder m (partialSumSeq t k) (t k) ≠ partialSumSeq t n ^ m) ∧
    (∃ (t : ℕ → ℤ) (k : ℕ), 1 ≤ k ∧
      t k * gosperKarajiRemainder 3 (partialSumSeq t k) (t k) ≠
        (Nat.choose 3 1 : ℤ) * partialSumSeq t k ^ (3 - 1) -
          (Nat.choose 3 2 : ℤ) * partialSumSeq t k ^ (3 - 1) * t k +
          (-1 : ℤ) ^ 3 * (Nat.choose 3 3 : ℤ) * t k ^ 3) := by
  refine ⟨⟨fun _ ↦ 1, 3, 2, 1, by decide, le_rfl, by decide, ?_⟩, ⟨fun _ ↦ 1, 2, by decide, ?_⟩⟩
  · rw [partialSumSeq_succ, partialSumSeq_succ, partialSumSeq_zero, gosperKarajiRemainder_three]
    norm_num
  · rw [partialSumSeq_succ, partialSumSeq_succ, partialSumSeq_zero, gosperKarajiRemainder_three]
    norm_num [Nat.choose]

/-! ### Example 3.1: `f_k = 1`, `s_k = k` -/

/-- Creative telescoping for `f_k = 1` (`s_k = k`): `∑_{k=1}^n (k - (k - 1)) = n`. -/
theorem ex31_telescoping_ones (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℤ) - ((k : ℤ) - 1)) = n := by
  have h := sum_Icc_sub_prev_of_zero (F := fun k : ℕ ↦ (k : ℤ)) rfl n
  have hcongr : (∑ k ∈ Finset.Icc 1 n, ((k : ℤ) - ((k - 1 : ℕ) : ℤ))) =
      ∑ k ∈ Finset.Icc 1 n, ((k : ℤ) - ((k : ℤ) - 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Int.ofNat_sub (Finset.mem_Icc.mp hk).1, Int.ofNat_one]
  rw [← hcongr]
  exact h

/-- `m = 2` Gosper-Karaji specialization for `t_k = 1` over any commutative ring `R`:
`∑_{k=1}^n (2 k - 1) = n^2`. -/
theorem ex31_m2_ring {R : Type*} [CommRing R] (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 * (k : R) - 1) = (n : R) ^ 2 := by
  have h := karaji_mulTable_2d_sum (fun _ : ℕ ↦ (1 : R)) n
  simpa [partialSumSeq_one_eq_natCast] using h

/-- `m = 2` Gosper-Karaji specialization for `t_k = 1` over `ℕ`:
`∑_{k=1}^n (2 k - 1) = n^2`. -/
theorem ex31_m2_nat (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 * k - 1) = n ^ 2 := by
  zify
  have hcast : (∑ k ∈ Finset.Icc 1 n, ((2 * k - 1 : ℕ) : ℤ)) =
      ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ) - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Int.ofNat_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    rfl
  rw [hcast, ex31_m2_ring]

private lemma two_mul_choose_two_int (k : ℕ) :
    2 * (Nat.choose k 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 2
  rw [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero] at h
  rcases k with _ | k
  · simp
  · have hnat : 2 * Nat.choose (k + 1) 2 = (k + 1) * k := by
      rw [Nat.add_sub_cancel, Nat.sub_zero, Nat.mul_one] at h
      linarith
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hz ⊢
    linarith

private lemma six_mul_choose_three_int (n : ℕ) :
    6 * (Nat.choose (n + 1) 3 : ℤ) = (n : ℤ) ^ 3 - (n : ℤ) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 3
  rw [show Nat.factorial 3 = 6 by decide, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero] at h
  rcases n with _ | n
  · simp [Nat.choose]
  · have hnat : 6 * Nat.choose (n + 1 + 1) 3 = (n + 1 + 1) * (n + 1) * n := by
      have h1 : n + 1 + 1 - 2 = n := by omega
      have h2 : n + 1 + 1 - 1 = n + 1 := by omega
      rw [h1, h2, Nat.sub_zero, Nat.mul_one] at h
      linarith
    have hz := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast at hz ⊢
    linarith

/-- `m = 3` Gosper-Karaji specialization for `t_k = 1` over `ℕ`:
`∑_{k=1}^n \binom{k}{2} = \binom{n+1}{3}`. -/
theorem ex31_m3_nat (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Nat.choose k 2 = Nat.choose (n + 1) 3 := by
  zify
  have hm3 := karaji_mulTable_3d_sum (fun _ : ℕ ↦ (1 : ℤ)) n
  simp only [partialSumSeq_one_eq_natCast, one_mul, mul_one, one_pow] at hm3
  have hterm : (∑ k ∈ Finset.Icc 1 n, (3 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + 1)) =
      6 * ∑ k ∈ Finset.Icc 1 n, (Nat.choose k 2 : ℤ) + (n : ℤ) := by
    have hstep : (∑ k ∈ Finset.Icc 1 n, (3 * (k : ℤ) ^ 2 - 3 * (k : ℤ) + 1)) =
        ∑ k ∈ Finset.Icc 1 n, (6 * (Nat.choose k 2 : ℤ) + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      linarith [two_mul_choose_two_int k]
    rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const, Nat.card_Icc]
  rw [hterm] at hm3
  linarith [six_mul_choose_three_int n]

/-- Closed-form `m = 4` sum of cubes of odd integers in `ℤ`, derived from the `m = 4` and
`m = 2` Gosper-Karaji identities: `∑_{k=1}^n (2 k - 1)^3 = n^2 (2 n^2 - 1)`. -/
theorem ex31_m4_closed_form (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ) - 1) ^ 3 = (n : ℤ) ^ 2 * (2 * (n : ℤ) ^ 2 - 1) := by
  have hm4 := sum_Icc_mul_gosperKarajiRemainder (m := 4) (by decide) (fun _ : ℕ ↦ (1 : ℤ)) n
  simp only [partialSumSeq_one_eq_natCast, gosperKarajiRemainder_four, one_mul, mul_one,
    one_pow] at hm4
  have hm2 := ex31_m2_ring (R := ℤ) n
  have hrel : (∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ) - 1) ^ 3) =
      2 * (∑ k ∈ Finset.Icc 1 n,
          (4 * (k : ℤ) ^ 3 - 6 * (k : ℤ) ^ 2 + 4 * (k : ℤ) - 1)) -
        ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ) - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hrel, hm4, hm2]
  ring

/-- `m = 4` Gosper-Karaji specialization for `t_k = 1` over `ℕ`:
`∑_{k=1}^n (2 k - 1)^3 = \binom{2 ∑_{k=1}^n (2 k - 1)}{2}`. -/
theorem ex31_m4_nat (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (2 * k - 1) ^ 3 =
      Nat.choose (2 * ∑ k ∈ Finset.Icc 1 n, (2 * k - 1)) 2 := by
  rw [ex31_m2_nat n]
  zify
  have hcast : (∑ k ∈ Finset.Icc 1 n, ((2 * k - 1 : ℕ) : ℤ) ^ 3) =
      ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℤ) - 1) ^ 3 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Int.ofNat_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    rfl
  rw [hcast, ex31_m4_closed_form n]
  have hch := two_mul_choose_two_int (2 * n ^ 2)
  push_cast at hch
  linarith

end Papers.arxiv_2212_10979

end
