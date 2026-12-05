module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ferrera, "An elementary example of
   Sard's Theorem sharpness", arXiv:2202.08000, https://arxiv.org/abs/2202.08000. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Ternary Cantor Set Decomposition and Arithmetic

This module formalizes the middle-third open interval decomposition of the ternary Cantor set
`cantorSet` on `[0, 1]`, the sumset identity `cantorSet + cantorSet = Set.Icc (0 : ℝ) 2`, and
the series representation `x = ∑_{\sup I_n^k \le x} \mathcal{L}(I_n^k)` for every
`x ∈ cantorSet`.

## Main declarations

* `ternaryWordVal`, `ternaryGapLeft`, `ternaryGapRight`, `ternaryGap`, `ternaryClosedCylinder`:
  base-3 endpoints, open middle-third removed intervals, and closed cylinders indexed by
  binary words `k : Fin (2 ^ n)`.
* `ternaryMiddleInterval`: 1-indexed open middle-third intervals `I_n^k` for `1 ≤ n` and
  `1 ≤ k ≤ 2 ^ (n - 1)`.
* `ternaryGapLevel`, `ternaryGapUnion`, `pairwise_disjoint_ternaryGap`,
  `cantorSet_eq_Icc_diff_ternaryGapUnion`, `Icc_diff_biUnion_ternaryGapLevel_eq_iUnion_cylinder`:
  level-wise and total middle-third decomposition of `[0, 1] \ cantorSet`.
* `exists_add_eq_of_mem_Icc_two`, `cantorSet_add_cantorSet`: ternary digit-splitting proof that
  `cantorSet + cantorSet = Set.Icc (0 : ℝ) 2`.
* `hasSum_ternaryGap_length_of_mem_cantorSet`, `tsum_ternaryGap_length_of_mem_cantorSet`,
  `tsum_volume_ternaryGap_of_mem_cantorSet`, `tsum_ternaryMiddleInterval_length_of_mem_cantorSet`:
  every point `x ∈ cantorSet` equals the sum of lengths of removed middle-third intervals lying
  to its left (`\sup I_n^k \le x`).

## Source correspondence

Formalizes Section 1 of Juan Ferrera, *"An elementary example of Sard's Theorem sharpness"*
(`arXiv:2202.08000`):
* Middle-third decomposition and cylinder midpoints: Section 1
  (`cantorSet_eq_Icc_diff_ternaryGapUnion`,
  `Icc_diff_biUnion_ternaryGapLevel_eq_iUnion_cylinder`,
  `ternaryGap_midpoint_eq_cylinder_midpoint`).
* Proposition 1: `exists_add_eq_of_mem_Icc_two`, `cantorSet_add_cantorSet`.
* Proposition 2: `hasSum_ternaryGap_length_of_mem_cantorSet`,
  `tsum_ternaryGap_length_of_mem_cantorSet`, `tsum_volume_ternaryGap_of_mem_cantorSet`,
  `tsum_ternaryMiddleInterval_length_of_mem_cantorSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_08000

open Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise

/-!
### Binary Word Values and Middle-Third Endpoints
-/

/-- Base-3 value of the `n`-bit binary word `k` with digits `0` and `2`, giving the left
endpoint `∑ i ∈ Finset.range n, d_i / 3 ^ (i + 1)` of the `k`-th level-`n` closed Cantor
cylinder. -/
noncomputable def ternaryWordVal (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  ∑ i ∈ Finset.range n,
    if Nat.testBit k.1 (n - 1 - i) then (2 : ℝ) / (3 : ℝ) ^ (i + 1) else 0

/-- Unfolding lemma for `ternaryWordVal`. -/
theorem ternaryWordVal_def (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryWordVal n k = ∑ i ∈ Finset.range n,
      if Nat.testBit k.1 (n - 1 - i) then (2 : ℝ) / (3 : ℝ) ^ (i + 1) else 0 :=
  rfl

/-- At level `0`, the unique binary word has value `0`. -/
@[simp, grind =]
theorem ternaryWordVal_zero (k : Fin (2 ^ 0)) : ternaryWordVal 0 k = 0 := by
  simp [ternaryWordVal_def]

private lemma testBit_eq_false_of_lt {n i : ℕ} (h : n < 2 ^ i) : n.testBit i = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private lemma testBit_two_pow_add_self (n k : ℕ) (hk : k < 2 ^ n) :
    (2 ^ n + k).testBit n = true := by
  have hpos : 0 < 2 ^ n := by positivity
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_left _ hpos, Nat.div_eq_of_lt hk]

private lemma testBit_two_pow_add_of_lt {n k m : ℕ} (hm : m < n) :
    (2 ^ n + k).testBit m = k.testBit m := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  rw [Nat.pow_add, Nat.mul_add_div (by positivity), pow_succ', Nat.mul_add_mod 2 (2 ^ d)]

private lemma testBit_two_mul_zero (k : ℕ) : (2 * k).testBit 0 = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_two_mul_succ (k m : ℕ) : (2 * k).testBit (m + 1) = k.testBit m := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]

private lemma testBit_two_mul_add_one_zero (k : ℕ) : (2 * k + 1).testBit 0 = true := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_two_mul_add_one_succ (k m : ℕ) :
    (2 * k + 1).testBit (m + 1) = k.testBit m := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
  rw [show (2 * k + 1) / 2 = k by omega]

private lemma ternaryWordVal_nonneg (n : ℕ) (k : Fin (2 ^ n)) : 0 ≤ ternaryWordVal n k := by
  rw [ternaryWordVal_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> positivity

private lemma ternaryWordVal_succ_left (n : ℕ) (k : Fin (2 ^ n)) (hk : k.1 < 2 ^ (n + 1)) :
    ternaryWordVal (n + 1) ⟨k.1, hk⟩ = ternaryWordVal n k / 3 := by
  rw [ternaryWordVal_def, Finset.sum_range_succ', ternaryWordVal_def, Finset.sum_div]
  have h0 : Nat.testBit k.1 (n + 1 - 1 - 0) = false :=
    testBit_eq_false_of_lt (by simp [k.2])
  simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]
  split_ifs <;> ring

private lemma ternaryWordVal_succ_right (n : ℕ) (k : Fin (2 ^ n))
    (hk : 2 ^ n + k.1 < 2 ^ (n + 1)) :
    ternaryWordVal (n + 1) ⟨2 ^ n + k.1, hk⟩ = (2 + ternaryWordVal n k) / 3 := by
  rw [ternaryWordVal_def, Finset.sum_range_succ', ternaryWordVal_def]
  have h0 : Nat.testBit (2 ^ n + k.1) (n + 1 - 1 - 0) = true :=
    testBit_two_pow_add_self n k.1 k.2
  simp only [h0, ↓reduceIte]
  have hsum : (∑ i ∈ Finset.range n,
      if Nat.testBit (2 ^ n + k.1) (n + 1 - 1 - (i + 1)) then
        (2 : ℝ) / (3 : ℝ) ^ (i + 1 + 1) else 0) =
      (∑ i ∈ Finset.range n,
        if Nat.testBit k.1 (n - 1 - i) then (2 : ℝ) / (3 : ℝ) ^ (i + 1) else 0) / 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega,
      testBit_two_pow_add_of_lt (by omega)]
    split_ifs <;> ring
  rw [hsum]
  ring

private lemma ternaryWordVal_even (n : ℕ) (k : Fin (2 ^ n)) (hk : 2 * k.1 < 2 ^ (n + 1)) :
    ternaryWordVal (n + 1) ⟨2 * k.1, hk⟩ = ternaryWordVal n k := by
  rw [ternaryWordVal_def, Finset.sum_range_succ, ternaryWordVal_def]
  have hn : Nat.testBit (2 * k.1) (n + 1 - 1 - n) = false := by
    rw [show n + 1 - 1 - n = 0 by omega, testBit_two_mul_zero]
  simp only [hn, Bool.false_eq_true, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, testBit_two_mul_succ]

private lemma ternaryWordVal_odd (n : ℕ) (k : Fin (2 ^ n)) (hk : 2 * k.1 + 1 < 2 ^ (n + 1)) :
    ternaryWordVal (n + 1) ⟨2 * k.1 + 1, hk⟩ = ternaryWordVal n k + 2 / (3 : ℝ) ^ (n + 1) := by
  rw [ternaryWordVal_def, Finset.sum_range_succ, ternaryWordVal_def]
  have hn : Nat.testBit (2 * k.1 + 1) (n + 1 - 1 - n) = true := by
    rw [show n + 1 - 1 - n = 0 by omega, testBit_two_mul_add_one_zero]
  simp only [hn, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, testBit_two_mul_add_one_succ]

private lemma ternaryWordVal_add_pow_le_one (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryWordVal n k + 1 / (3 : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases k with ⟨kv, hkv⟩
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hdiv : (1 : ℝ) / (3 : ℝ) ^ (n + 1) = (1 / (3 : ℝ) ^ n) / 3 := by
      rw [pow_succ']
      ring
    by_cases hk : kv < 2 ^ n
    · have hval : ternaryWordVal (n + 1) ⟨kv, hkv⟩ =
          ternaryWordVal n ⟨kv, hk⟩ / 3 :=
        ternaryWordVal_succ_left n ⟨kv, hk⟩ hkv
      rw [hval, hdiv]
      linarith [ih ⟨kv, hk⟩]
    · have hk_sub : kv - 2 ^ n < 2 ^ n := by omega
      have hkv_eq : kv = 2 ^ n + (kv - 2 ^ n) := by omega
      have hval : ternaryWordVal (n + 1) ⟨kv, hkv⟩ =
          (2 + ternaryWordVal n ⟨kv - 2 ^ n, hk_sub⟩) / 3 := by
        have hlt : 2 ^ n + (kv - 2 ^ n) < 2 ^ (n + 1) := by omega
        convert ternaryWordVal_succ_right n ⟨kv - 2 ^ n, hk_sub⟩ hlt using 2
        exact Fin.ext hkv_eq
      rw [hval, hdiv]
      linarith [ih ⟨kv - 2 ^ n, hk_sub⟩]

private lemma ternaryWordVal_add_pow_lt_of_lt {n : ℕ} {j k : Fin (2 ^ n)} (hjk : j < k) :
    ternaryWordVal n j + 1 / (3 : ℝ) ^ n < ternaryWordVal n k := by
  induction n with
  | zero =>
    exfalso
    have hj := j.2
    have hk := k.2
    have hlt : j.1 < k.1 := hjk
    omega
  | succ n ih =>
    rcases j with ⟨jv, hjv⟩
    rcases k with ⟨kv, hkv⟩
    have hlt_val : jv < kv := hjk
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hdiv : (1 : ℝ) / (3 : ℝ) ^ (n + 1) = (1 / (3 : ℝ) ^ n) / 3 := by
      rw [pow_succ']
      ring
    by_cases hj : jv < 2 ^ n <;> by_cases hk : kv < 2 ^ n
    · rw [ternaryWordVal_succ_left n ⟨jv, hj⟩ hjv,
        ternaryWordVal_succ_left n ⟨kv, hk⟩ hkv, hdiv]
      have hlt := ih (show (⟨jv, hj⟩ : Fin (2 ^ n)) < ⟨kv, hk⟩ from hlt_val)
      linarith
    · have hk_sub : kv - 2 ^ n < 2 ^ n := by omega
      have hkv_eq : kv = 2 ^ n + (kv - 2 ^ n) := by omega
      have hval_k : ternaryWordVal (n + 1) ⟨kv, hkv⟩ =
          (2 + ternaryWordVal n ⟨kv - 2 ^ n, hk_sub⟩) / 3 := by
        have hlt : 2 ^ n + (kv - 2 ^ n) < 2 ^ (n + 1) := by omega
        convert ternaryWordVal_succ_right n ⟨kv - 2 ^ n, hk_sub⟩ hlt using 2
        exact Fin.ext hkv_eq
      rw [ternaryWordVal_succ_left n ⟨jv, hj⟩ hjv, hval_k, hdiv]
      have hle := ternaryWordVal_add_pow_le_one n ⟨jv, hj⟩
      have hnn := ternaryWordVal_nonneg n ⟨kv - 2 ^ n, hk_sub⟩
      linarith
    · exfalso
      omega
    · have hj_sub : jv - 2 ^ n < 2 ^ n := by omega
      have hk_sub : kv - 2 ^ n < 2 ^ n := by omega
      have hjv_eq : jv = 2 ^ n + (jv - 2 ^ n) := by omega
      have hkv_eq : kv = 2 ^ n + (kv - 2 ^ n) := by omega
      have hval_j : ternaryWordVal (n + 1) ⟨jv, hjv⟩ =
          (2 + ternaryWordVal n ⟨jv - 2 ^ n, hj_sub⟩) / 3 := by
        have hlt : 2 ^ n + (jv - 2 ^ n) < 2 ^ (n + 1) := by omega
        convert ternaryWordVal_succ_right n ⟨jv - 2 ^ n, hj_sub⟩ hlt using 2
        exact Fin.ext hjv_eq
      have hval_k : ternaryWordVal (n + 1) ⟨kv, hkv⟩ =
          (2 + ternaryWordVal n ⟨kv - 2 ^ n, hk_sub⟩) / 3 := by
        have hlt : 2 ^ n + (kv - 2 ^ n) < 2 ^ (n + 1) := by omega
        convert ternaryWordVal_succ_right n ⟨kv - 2 ^ n, hk_sub⟩ hlt using 2
        exact Fin.ext hkv_eq
      rw [hval_j, hval_k, hdiv]
      have hlt' := ih (show (⟨jv - 2 ^ n, hj_sub⟩ : Fin (2 ^ n)) < ⟨kv - 2 ^ n, hk_sub⟩ by
        change jv - 2 ^ n < kv - 2 ^ n
        omega)
      linarith

/-- Left endpoint `ternaryWordVal n k + 1 / 3 ^ (n + 1)` of the `k`-th middle-third open
interval at level `n`. -/
noncomputable def ternaryGapLeft (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  ternaryWordVal n k + 1 / (3 : ℝ) ^ (n + 1)

/-- Unfolding lemma for `ternaryGapLeft`. -/
theorem ternaryGapLeft_def (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGapLeft n k = ternaryWordVal n k + 1 / (3 : ℝ) ^ (n + 1) :=
  rfl

/-- At level `0`, the left endpoint of the unique middle-third interval is `1 / 3`. -/
@[simp, grind =]
theorem ternaryGapLeft_zero (k : Fin (2 ^ 0)) : ternaryGapLeft 0 k = (3 : ℝ)⁻¹ := by
  simp [ternaryGapLeft_def]

/-- Right endpoint `ternaryGapLeft n k + 1 / 3 ^ (n + 1)` of the `k`-th middle-third open
interval at level `n`. -/
noncomputable def ternaryGapRight (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  ternaryGapLeft n k + 1 / (3 : ℝ) ^ (n + 1)

/-- Unfolding lemma for `ternaryGapRight`. -/
theorem ternaryGapRight_def (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGapRight n k = ternaryGapLeft n k + 1 / (3 : ℝ) ^ (n + 1) :=
  rfl

/-- At level `0`, the right endpoint of the unique middle-third interval is `2 / 3`. -/
@[simp, grind =]
theorem ternaryGapRight_zero (k : Fin (2 ^ 0)) : ternaryGapRight 0 k = 2 / 3 := by
  rw [ternaryGapRight_def, ternaryGapLeft_zero]
  ring

/-- Distance between the right and left endpoints of a level-`n` middle-third interval. -/
@[simp, grind =]
theorem ternaryGapRight_sub_ternaryGapLeft (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGapRight n k - ternaryGapLeft n k = ((3 : ℝ) ^ (n + 1))⁻¹ := by
  rw [ternaryGapRight_def]
  ring

/-- Left endpoints of middle-third intervals are non-negative. -/
theorem ternaryGapLeft_nonneg (n : ℕ) (k : Fin (2 ^ n)) : 0 ≤ ternaryGapLeft n k := by
  rw [ternaryGapLeft_def]
  have := ternaryWordVal_nonneg n k
  positivity

/-- Every middle-third interval has left endpoint strictly smaller than its right endpoint. -/
theorem ternaryGapLeft_lt_ternaryGapRight (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGapLeft n k < ternaryGapRight n k := by
  rw [ternaryGapRight_def]
  linarith [show (0 : ℝ) < 1 / (3 : ℝ) ^ (n + 1) by positivity]

/-- Right endpoints of middle-third intervals are at most `1`. -/
theorem ternaryGapRight_le_one (n : ℕ) (k : Fin (2 ^ n)) : ternaryGapRight n k ≤ 1 := by
  rw [ternaryGapRight_def, ternaryGapLeft_def]
  have hle := ternaryWordVal_add_pow_le_one n k
  have hsum : (1 : ℝ) / (3 : ℝ) ^ (n + 1) + 1 / (3 : ℝ) ^ (n + 1) =
      2 / (3 : ℝ) ^ (n + 1) := by ring
  have h3 : (2 : ℝ) / (3 : ℝ) ^ (n + 1) ≤ 1 / (3 : ℝ) ^ n := by
    rw [pow_succ']
    have hpos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    linarith [div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 3)
      (by positivity : 0 ≤ 3 * (3 : ℝ) ^ n),
      show (3 : ℝ) / (3 * (3 : ℝ) ^ n) = 1 / (3 : ℝ) ^ n by field_simp]
  rw [add_assoc, hsum]
  linarith

private lemma ternaryGapLeft_succ_left (n : ℕ) (k : Fin (2 ^ n)) (hk : k.1 < 2 ^ (n + 1)) :
    ternaryGapLeft (n + 1) ⟨k.1, hk⟩ = ternaryGapLeft n k / 3 := by
  rw [ternaryGapLeft_def, ternaryGapLeft_def, ternaryWordVal_succ_left, pow_succ']
  ring

private lemma ternaryGapLeft_succ_right (n : ℕ) (k : Fin (2 ^ n))
    (hk : 2 ^ n + k.1 < 2 ^ (n + 1)) :
    ternaryGapLeft (n + 1) ⟨2 ^ n + k.1, hk⟩ = (2 + ternaryGapLeft n k) / 3 := by
  rw [ternaryGapLeft_def, ternaryGapLeft_def, ternaryWordVal_succ_right, pow_succ']
  ring

private lemma ternaryGapRight_succ_left (n : ℕ) (k : Fin (2 ^ n)) (hk : k.1 < 2 ^ (n + 1)) :
    ternaryGapRight (n + 1) ⟨k.1, hk⟩ = ternaryGapRight n k / 3 := by
  rw [ternaryGapRight_def, ternaryGapRight_def, ternaryGapLeft_succ_left, pow_succ']
  ring

private lemma ternaryGapRight_succ_right (n : ℕ) (k : Fin (2 ^ n))
    (hk : 2 ^ n + k.1 < 2 ^ (n + 1)) :
    ternaryGapRight (n + 1) ⟨2 ^ n + k.1, hk⟩ = (2 + ternaryGapRight n k) / 3 := by
  rw [ternaryGapRight_def, ternaryGapRight_def, ternaryGapLeft_succ_right, pow_succ']
  ring

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  rw [← Real.ofDigits_const_last_eq_one' (b := 3) (by norm_num)]
  exact ofDigits_zero_two_sequence_mem_cantorSet fun _ ↦ by decide

/-- Every left endpoint `ternaryGapLeft n k` belongs to the ternary Cantor set. -/
theorem ternaryGapLeft_mem_cantorSet (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGapLeft n k ∈ cantorSet := by
  induction n with
  | zero =>
    rw [ternaryGapLeft_zero, cantorSet_eq_union_halves]
    exact Or.inl ⟨1, one_mem_cantorSet, by ring⟩
  | succ n ih =>
    rw [cantorSet_eq_union_halves]
    rcases k with ⟨kv, hkv⟩
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    by_cases hk : kv < 2 ^ n
    · rw [ternaryGapLeft_succ_left n ⟨kv, hk⟩ hkv]
      exact Or.inl ⟨ternaryGapLeft n ⟨kv, hk⟩, ih ⟨kv, hk⟩, rfl⟩
    · have hk_sub : kv - 2 ^ n < 2 ^ n := by omega
      have hkv_eq : kv = 2 ^ n + (kv - 2 ^ n) := by omega
      have hlt : 2 ^ n + (kv - 2 ^ n) < 2 ^ (n + 1) := by omega
      have hval : ternaryGapLeft (n + 1) ⟨kv, hkv⟩ =
          (2 + ternaryGapLeft n ⟨kv - 2 ^ n, hk_sub⟩) / 3 := by
        convert ternaryGapLeft_succ_right n ⟨kv - 2 ^ n, hk_sub⟩ hlt using 2
        exact Fin.ext hkv_eq
      rw [hval]
      exact Or.inr ⟨ternaryGapLeft n ⟨kv - 2 ^ n, hk_sub⟩, ih ⟨kv - 2 ^ n, hk_sub⟩, rfl⟩

/-- Every right endpoint `ternaryGapRight n k` belongs to the ternary Cantor set. -/
theorem ternaryGapRight_mem_cantorSet (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGapRight n k ∈ cantorSet := by
  induction n with
  | zero =>
    rw [ternaryGapRight_zero, cantorSet_eq_union_halves]
    exact Or.inr ⟨0, zero_mem_cantorSet, by ring⟩
  | succ n ih =>
    rw [cantorSet_eq_union_halves]
    rcases k with ⟨kv, hkv⟩
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    by_cases hk : kv < 2 ^ n
    · rw [ternaryGapRight_succ_left n ⟨kv, hk⟩ hkv]
      exact Or.inl ⟨ternaryGapRight n ⟨kv, hk⟩, ih ⟨kv, hk⟩, rfl⟩
    · have hk_sub : kv - 2 ^ n < 2 ^ n := by omega
      have hkv_eq : kv = 2 ^ n + (kv - 2 ^ n) := by omega
      have hlt : 2 ^ n + (kv - 2 ^ n) < 2 ^ (n + 1) := by omega
      have hval : ternaryGapRight (n + 1) ⟨kv, hkv⟩ =
          (2 + ternaryGapRight n ⟨kv - 2 ^ n, hk_sub⟩) / 3 := by
        convert ternaryGapRight_succ_right n ⟨kv - 2 ^ n, hk_sub⟩ hlt using 2
        exact Fin.ext hkv_eq
      rw [hval]
      exact Or.inr ⟨ternaryGapRight n ⟨kv - 2 ^ n, hk_sub⟩, ih ⟨kv - 2 ^ n, hk_sub⟩, rfl⟩

/-!
### Removed Open Middle-Third Intervals and Closed Cylinders
-/

/-- The `k`-th open middle-third interval removed at level `n` (`0`-indexed). -/
noncomputable def ternaryGap (n : ℕ) (k : Fin (2 ^ n)) : Set ℝ :=
  Set.Ioo (ternaryGapLeft n k) (ternaryGapRight n k)

/-- Unfolding lemma for `ternaryGap`. -/
theorem ternaryGap_def (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGap n k = Set.Ioo (ternaryGapLeft n k) (ternaryGapRight n k) :=
  rfl

/-- Membership characterization for `ternaryGap`. -/
@[simp, grind =]
theorem mem_ternaryGap_iff {n : ℕ} {k : Fin (2 ^ n)} {x : ℝ} :
    x ∈ ternaryGap n k ↔ ternaryGapLeft n k < x ∧ x < ternaryGapRight n k :=
  Iff.rfl

/-- At level `0`, the unique removed middle-third interval is `(1 / 3, 2 / 3)`. -/
@[simp, grind =]
theorem ternaryGap_zero (k : Fin (2 ^ 0)) : ternaryGap 0 k = Set.Ioo ((3 : ℝ)⁻¹) (2 / 3) := by
  simp [ternaryGap_def]

/-- Every removed middle-third interval is contained in `(0, 1)`. -/
theorem ternaryGap_subset_Ioo (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGap n k ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro x hx
  rw [mem_ternaryGap_iff] at hx
  exact ⟨lt_of_le_of_lt (ternaryGapLeft_nonneg n k) hx.1,
    lt_of_lt_of_le hx.2 (ternaryGapRight_le_one n k)⟩

/-- Every removed middle-third interval is contained in `[0, 1]`. -/
theorem ternaryGap_subset_Icc (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGap n k ⊆ Set.Icc (0 : ℝ) 1 :=
  (ternaryGap_subset_Ioo n k).trans Ioo_subset_Icc_self

/-- Every removed middle-third interval is Lebesgue measurable. -/
theorem measurableSet_ternaryGap (n : ℕ) (k : Fin (2 ^ n)) :
    MeasurableSet (ternaryGap n k) :=
  measurableSet_Ioo

/-- The supremum of `ternaryGap n k` is `ternaryGapRight n k`. -/
theorem sSup_ternaryGap (n : ℕ) (k : Fin (2 ^ n)) :
    sSup (ternaryGap n k) = ternaryGapRight n k :=
  csSup_Ioo (ternaryGapLeft_lt_ternaryGapRight n k)

/-- The infimum of `ternaryGap n k` is `ternaryGapLeft n k`. -/
theorem sInf_ternaryGap (n : ℕ) (k : Fin (2 ^ n)) :
    sInf (ternaryGap n k) = ternaryGapLeft n k :=
  csInf_Ioo (ternaryGapLeft_lt_ternaryGapRight n k)

/-- The topological frontier of `ternaryGap n k` consists of its two endpoints. -/
theorem frontier_ternaryGap (n : ℕ) (k : Fin (2 ^ n)) :
    frontier (ternaryGap n k) = {ternaryGapLeft n k, ternaryGapRight n k} :=
  frontier_Ioo (ternaryGapLeft_lt_ternaryGapRight n k)

/-- The Lebesgue measure of `ternaryGap n k` is `ENNReal.ofReal (1 / 3 ^ (n + 1))`. -/
theorem volume_ternaryGap (n : ℕ) (k : Fin (2 ^ n)) :
    volume (ternaryGap n k) = ENNReal.ofReal (1 / (3 : ℝ) ^ (n + 1)) := by
  rw [ternaryGap_def, Real.volume_Ioo, ternaryGapRight_sub_ternaryGapLeft, one_div]

/-- `1`-indexed open middle-third interval `I_n^k` for `1 ≤ n` and `1 ≤ k ≤ 2 ^ (n - 1)`,
and `∅` otherwise. -/
noncomputable def ternaryMiddleInterval (n k : ℕ) : Set ℝ :=
  if h : 1 ≤ n ∧ 1 ≤ k ∧ k ≤ 2 ^ (n - 1) then
    ternaryGap (n - 1) ⟨k - 1, by omega⟩
  else
    ∅

/-- Unfolding lemma for `ternaryMiddleInterval`. -/
theorem ternaryMiddleInterval_def (n k : ℕ) :
    ternaryMiddleInterval n k =
      if h : 1 ≤ n ∧ 1 ≤ k ∧ k ≤ 2 ^ (n - 1) then
        ternaryGap (n - 1) ⟨k - 1, by omega⟩
      else
        ∅ :=
  rfl

/-- At level `0`, `ternaryMiddleInterval 0 k` is empty. -/
@[simp, grind =]
theorem ternaryMiddleInterval_zero_left (k : ℕ) : ternaryMiddleInterval 0 k = ∅ := by
  simp [ternaryMiddleInterval_def]

/-- At index `0`, `ternaryMiddleInterval n 0` is empty. -/
@[simp, grind =]
theorem ternaryMiddleInterval_zero_right (n : ℕ) : ternaryMiddleInterval n 0 = ∅ := by
  simp [ternaryMiddleInterval_def]

/-- Membership characterization for `ternaryMiddleInterval`. -/
@[simp, grind =]
theorem mem_ternaryMiddleInterval_iff {n k : ℕ} {x : ℝ} :
    x ∈ ternaryMiddleInterval n k ↔
      1 ≤ n ∧ ∃ hk1 : 1 ≤ k, ∃ hk2 : k ≤ 2 ^ (n - 1),
        ternaryGapLeft (n - 1) ⟨k - 1, by omega⟩ < x ∧
          x < ternaryGapRight (n - 1) ⟨k - 1, by omega⟩ := by
  rw [ternaryMiddleInterval_def]
  split_ifs with h
  · simp only [mem_ternaryGap_iff]
    exact ⟨fun hx ↦ ⟨h.1, h.2.1, h.2.2, hx⟩, fun ⟨_, _, _, hx⟩ ↦ hx⟩
  · simp only [mem_empty_iff_false, false_iff, not_and, not_exists]
    intro hn hk1 hk2 _ _
    exact h ⟨hn, hk1, hk2⟩

/-- For valid `1`-based indices, `ternaryMiddleInterval n k` agrees with `ternaryGap`. -/
theorem ternaryMiddleInterval_eq_ternaryGap {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (n - 1)) :
    ternaryMiddleInterval n k = ternaryGap (n - 1) ⟨k - 1, by omega⟩ := by
  simp [ternaryMiddleInterval_def, hn, hk1, hk2]

/-- For valid `1`-based indices, `ternaryMiddleInterval n k` has Lebesgue measure
`ENNReal.ofReal (1 / 3 ^ n)`. -/
theorem volume_ternaryMiddleInterval {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (n - 1)) :
    volume (ternaryMiddleInterval n k) = ENNReal.ofReal (1 / (3 : ℝ) ^ n) := by
  rw [ternaryMiddleInterval_eq_ternaryGap hn hk1 hk2, volume_ternaryGap,
    show n - 1 + 1 = n by omega]

/-- For valid `1`-based indices, the supremum of `ternaryMiddleInterval n k` is
`ternaryGapRight (n - 1) ⟨k - 1, ...⟩`. -/
theorem sSup_ternaryMiddleInterval {n k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ (n - 1)) :
    sSup (ternaryMiddleInterval n k) =
      ternaryGapRight (n - 1) ⟨k - 1, by omega⟩ := by
  rw [ternaryMiddleInterval_eq_ternaryGap hn hk1 hk2, sSup_ternaryGap]

/-- Union of all `2 ^ n` middle-third intervals removed at level `n`. -/
noncomputable def ternaryGapLevel (n : ℕ) : Set ℝ :=
  ⋃ k : Fin (2 ^ n), ternaryGap n k

/-- Unfolding lemma for `ternaryGapLevel`. -/
theorem ternaryGapLevel_def (n : ℕ) :
    ternaryGapLevel n = ⋃ k : Fin (2 ^ n), ternaryGap n k :=
  rfl

/-- Membership characterization for `ternaryGapLevel`. -/
@[simp, grind =]
theorem mem_ternaryGapLevel_iff {n : ℕ} {x : ℝ} :
    x ∈ ternaryGapLevel n ↔
      ∃ k : Fin (2 ^ n), ternaryGapLeft n k < x ∧ x < ternaryGapRight n k := by
  simp [ternaryGapLevel_def]

/-- At level `0`, `ternaryGapLevel 0` is `(1 / 3, 2 / 3)`. -/
@[simp, grind =]
theorem ternaryGapLevel_zero : ternaryGapLevel 0 = Set.Ioo ((3 : ℝ)⁻¹) (2 / 3) := by
  ext x
  simp

/-- Union of all removed middle-third intervals across all levels `n : ℕ`. -/
noncomputable def ternaryGapUnion : Set ℝ :=
  ⋃ n : ℕ, ternaryGapLevel n

/-- Unfolding lemma for `ternaryGapUnion`. -/
theorem ternaryGapUnion_def :
    ternaryGapUnion = ⋃ n : ℕ, ternaryGapLevel n :=
  rfl

/-- Membership characterization for `ternaryGapUnion`. -/
@[simp, grind =]
theorem mem_ternaryGapUnion_iff {x : ℝ} :
    x ∈ ternaryGapUnion ↔
      ∃ n : ℕ, ∃ k : Fin (2 ^ n), ternaryGapLeft n k < x ∧ x < ternaryGapRight n k := by
  simp [ternaryGapUnion_def]

/-- Closed level-`n` Cantor cylinder `[ternaryWordVal n k, ternaryWordVal n k + 1 / 3 ^ n]`. -/
noncomputable def ternaryClosedCylinder (n : ℕ) (k : Fin (2 ^ n)) : Set ℝ :=
  Set.Icc (ternaryWordVal n k) (ternaryWordVal n k + 1 / (3 : ℝ) ^ n)

/-- Unfolding lemma for `ternaryClosedCylinder`. -/
theorem ternaryClosedCylinder_def (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryClosedCylinder n k =
      Set.Icc (ternaryWordVal n k) (ternaryWordVal n k + 1 / (3 : ℝ) ^ n) :=
  rfl

/-- Membership characterization for `ternaryClosedCylinder`. -/
@[simp, grind =]
theorem mem_ternaryClosedCylinder_iff {n : ℕ} {k : Fin (2 ^ n)} {x : ℝ} :
    x ∈ ternaryClosedCylinder n k ↔
      ternaryWordVal n k ≤ x ∧ x ≤ ternaryWordVal n k + ((3 : ℝ) ^ n)⁻¹ := by
  simp [ternaryClosedCylinder_def]

/-- At level `0`, the unique closed Cantor cylinder is `[0, 1]`. -/
@[simp, grind =]
theorem ternaryClosedCylinder_zero (k : Fin (2 ^ 0)) :
    ternaryClosedCylinder 0 k = Set.Icc 0 1 := by
  simp [ternaryClosedCylinder_def]

private lemma image_div_three_ternaryClosedCylinder (n : ℕ) (k : Fin (2 ^ n))
    (hk : k.1 < 2 ^ (n + 1)) :
    (· / 3) '' ternaryClosedCylinder n k = ternaryClosedCylinder (n + 1) ⟨k.1, hk⟩ := by
  have hinv : ((3 : ℝ) ^ (n + 1))⁻¹ = ((3 : ℝ) ^ n)⁻¹ / 3 := by
    rw [pow_succ']
    ring
  ext x
  simp only [mem_image, mem_ternaryClosedCylinder_iff, ternaryWordVal_succ_left, hinv]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hx1, hx2⟩
    exact ⟨3 * x, ⟨by linarith, by linarith⟩, by ring⟩

private lemma image_two_add_div_three_ternaryClosedCylinder (n : ℕ) (k : Fin (2 ^ n))
    (hk : 2 ^ n + k.1 < 2 ^ (n + 1)) :
    (fun x ↦ (2 + x) / 3) '' ternaryClosedCylinder n k =
      ternaryClosedCylinder (n + 1) ⟨2 ^ n + k.1, hk⟩ := by
  have hinv : ((3 : ℝ) ^ (n + 1))⁻¹ = ((3 : ℝ) ^ n)⁻¹ / 3 := by
    rw [pow_succ']
    ring
  ext x
  simp only [mem_image, mem_ternaryClosedCylinder_iff, ternaryWordVal_succ_right, hinv]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hx1, hx2⟩
    exact ⟨3 * x - 2, ⟨by linarith, by linarith⟩, by ring⟩

private lemma preCantorSet_eq_iUnion_cylinder (n : ℕ) :
    preCantorSet n = ⋃ k : Fin (2 ^ n), ternaryClosedCylinder n k := by
  induction n with
  | zero =>
    ext x
    simp
  | succ n ih =>
    rw [preCantorSet_succ, ih, image_iUnion, image_iUnion]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨k, hx⟩ | ⟨k, hx⟩)
      · have hk : k.1 < 2 ^ (n + 1) :=
          Nat.lt_of_lt_of_le k.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
        rw [image_div_three_ternaryClosedCylinder n k hk] at hx
        exact ⟨⟨k.1, hk⟩, hx⟩
      · have hk : 2 ^ n + k.1 < 2 ^ (n + 1) := by
          have := k.2
          rw [pow_succ']
          omega
        rw [image_two_add_div_three_ternaryClosedCylinder n k hk] at hx
        exact ⟨⟨2 ^ n + k.1, hk⟩, hx⟩
    · rintro ⟨⟨mv, hmv⟩, hm⟩
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      by_cases hlt : mv < 2 ^ n
      · refine Or.inl ⟨⟨mv, hlt⟩, ?_⟩
        rw [image_div_three_ternaryClosedCylinder n ⟨mv, hlt⟩ hmv]
        exact hm
      · have hk : mv - 2 ^ n < 2 ^ n := by omega
        have hmv_eq : mv = 2 ^ n + (mv - 2 ^ n) := by omega
        have hlt' : 2 ^ n + (mv - 2 ^ n) < 2 ^ (n + 1) := by omega
        refine Or.inr ⟨⟨mv - 2 ^ n, hk⟩, ?_⟩
        rw [image_two_add_div_three_ternaryClosedCylinder n ⟨mv - 2 ^ n, hk⟩ hlt']
        convert hm using 2
        exact Fin.ext hmv_eq.symm

private lemma pairwise_disjoint_ternaryClosedCylinder (n : ℕ) :
    Pairwise (Disjoint on ternaryClosedCylinder n) := by
  intro j k hjk
  change Disjoint (ternaryClosedCylinder n j) (ternaryClosedCylinder n k)
  rw [disjoint_left]
  intro x hxj hxk
  rw [mem_ternaryClosedCylinder_iff] at hxj hxk
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have hsep := ternaryWordVal_add_pow_lt_of_lt hlt
    rw [one_div] at hsep
    linarith
  · have hsep := ternaryWordVal_add_pow_lt_of_lt hlt
    rw [one_div] at hsep
    linarith

private lemma ternaryGap_subset_ternaryClosedCylinder (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryGap n k ⊆ ternaryClosedCylinder n k := by
  intro x hx
  rw [mem_ternaryGap_iff, ternaryGapLeft_def, ternaryGapRight_def, ternaryGapLeft_def,
    one_div] at hx
  rw [mem_ternaryClosedCylinder_iff]
  have h3 : ((3 : ℝ) ^ (n + 1))⁻¹ + ((3 : ℝ) ^ (n + 1))⁻¹ ≤ ((3 : ℝ) ^ n)⁻¹ := by
    rw [pow_succ', mul_inv]
    have hpos : (0 : ℝ) ≤ ((3 : ℝ) ^ n)⁻¹ := by positivity
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma ternaryClosedCylinder_diff_ternaryGap (n : ℕ) (k : Fin (2 ^ n)) :
    ternaryClosedCylinder n k \ ternaryGap n k =
      ternaryClosedCylinder (n + 1) ⟨2 * k.1, by rw [pow_succ']; omega⟩ ∪
        ternaryClosedCylinder (n + 1) ⟨2 * k.1 + 1, by rw [pow_succ']; omega⟩ := by
  ext x
  simp only [mem_sdiff, mem_ternaryClosedCylinder_iff, mem_ternaryGap_iff, mem_union,
    ternaryWordVal_even, ternaryWordVal_odd, ternaryGapLeft_def, ternaryGapRight_def, one_div]
  have hdiv : (2 : ℝ) / (3 : ℝ) ^ (n + 1) = 2 * ((3 : ℝ) ^ (n + 1))⁻¹ :=
    div_eq_mul_inv 2 ((3 : ℝ) ^ (n + 1))
  have hpow : ((3 : ℝ) ^ n)⁻¹ = 3 * ((3 : ℝ) ^ (n + 1))⁻¹ := by
    rw [pow_succ']
    field_simp
  rw [hdiv, hpow]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hnot⟩
    by_cases hle : x ≤ ternaryWordVal n k + ((3 : ℝ) ^ (n + 1))⁻¹
    · exact Or.inl ⟨hx1, hle⟩
    · have hlt : ternaryWordVal n k + ((3 : ℝ) ^ (n + 1))⁻¹ < x := lt_of_not_ge hle
      have hge : ¬ x < ternaryWordVal n k + ((3 : ℝ) ^ (n + 1))⁻¹ +
          ((3 : ℝ) ^ (n + 1))⁻¹ := fun h ↦ hnot ⟨hlt, h⟩
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · have hnn : (0 : ℝ) ≤ ((3 : ℝ) ^ (n + 1))⁻¹ := by positivity
      exact ⟨⟨hx1, by linarith⟩, fun ⟨h1, _⟩ ↦ by linarith⟩
    · have hnn : (0 : ℝ) ≤ ((3 : ℝ) ^ (n + 1))⁻¹ := by positivity
      exact ⟨⟨by linarith, by linarith⟩, fun ⟨_, h2⟩ ↦ by linarith⟩

private lemma preCantorSet_diff_ternaryGapLevel (n : ℕ) :
    preCantorSet n \ ternaryGapLevel n = preCantorSet (n + 1) := by
  rw [preCantorSet_eq_iUnion_cylinder n, preCantorSet_eq_iUnion_cylinder (n + 1)]
  ext x
  simp only [mem_sdiff, mem_iUnion, ternaryGapLevel_def, not_exists]
  constructor
  · rintro ⟨⟨k, hxk⟩, hnot⟩
    have hdiff : x ∈ ternaryClosedCylinder n k \ ternaryGap n k := ⟨hxk, hnot k⟩
    rw [ternaryClosedCylinder_diff_ternaryGap] at hdiff
    rcases hdiff with hL | hR
    · exact ⟨⟨2 * k.1, by rw [pow_succ']; omega⟩, hL⟩
    · exact ⟨⟨2 * k.1 + 1, by rw [pow_succ']; omega⟩, hR⟩
  · rintro ⟨⟨mv, hmv⟩, hxm⟩
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hq : mv / 2 < 2 ^ n := by omega
    have hmem : x ∈ ternaryClosedCylinder n ⟨mv / 2, hq⟩ \
        ternaryGap n ⟨mv / 2, hq⟩ := by
      rw [ternaryClosedCylinder_diff_ternaryGap]
      rcases Nat.even_or_odd' mv with ⟨q, rfl | rfl⟩
      · have hdiv : 2 * q / 2 = q := by omega
        refine Or.inl ?_
        convert hxm using 2
        exact Fin.ext (by simp [hdiv])
      · have hdiv : (2 * q + 1) / 2 = q := by omega
        refine Or.inr ?_
        convert hxm using 2
        exact Fin.ext (by simp [hdiv])
    refine ⟨⟨⟨mv / 2, hq⟩, hmem.1⟩, fun j hxj ↦ ?_⟩
    obtain rfl | hne := eq_or_ne j ⟨mv / 2, hq⟩
    · exact hmem.2 hxj
    · exact (pairwise_disjoint_ternaryClosedCylinder n hne).notMem_of_mem_left
        (ternaryGap_subset_ternaryClosedCylinder n j hxj) hmem.1

private lemma Icc_diff_biUnion_ternaryGapLevel_eq_preCantorSet (n : ℕ) :
    Set.Icc (0 : ℝ) 1 \ (⋃ m ∈ Finset.range n, ternaryGapLevel m) = preCantorSet n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    simp only [Finset.range_add_one, Finset.mem_insert, Set.iUnion_or,
      Set.iUnion_union_distrib, Set.iUnion_iUnion_eq_left]
    rw [Set.union_comm, ← Set.sdiff_sdiff, ih, preCantorSet_diff_ternaryGapLevel]

/-- Removing the first `n` levels of middle-third open intervals from `[0, 1]` yields the
union of the `2 ^ n` closed level-`n` Cantor cylinders. -/
theorem Icc_diff_biUnion_ternaryGapLevel_eq_iUnion_cylinder (n : ℕ) :
    Set.Icc (0 : ℝ) 1 \ (⋃ m ∈ Finset.range n, ternaryGapLevel m) =
      ⋃ k : Fin (2 ^ n), ternaryClosedCylinder n k :=
  (Icc_diff_biUnion_ternaryGapLevel_eq_preCantorSet n).trans (preCantorSet_eq_iUnion_cylinder n)

/-- Every removed middle-third interval `ternaryGap n k` is centered at the midpoint of
`ternaryClosedCylinder n k`. -/
theorem ternaryGap_midpoint_eq_cylinder_midpoint (n : ℕ) (k : Fin (2 ^ n)) :
    (ternaryGapLeft n k + ternaryGapRight n k) / 2 =
      (ternaryWordVal n k + (ternaryWordVal n k + 1 / (3 : ℝ) ^ n)) / 2 := by
  rw [ternaryGapRight_def, ternaryGapLeft_def, pow_succ']
  ring

/-- Distinct pairs `(n, k)` index pairwise disjoint open middle-third intervals. -/
theorem pairwise_disjoint_ternaryGap :
    Pairwise (Disjoint on fun p : Σ n : ℕ, Fin (2 ^ n) ↦ ternaryGap p.1 p.2) := by
  rintro ⟨n, j⟩ ⟨m, k⟩ hne
  obtain rfl | hnm := eq_or_ne n m
  · have hjk : j ≠ k := fun h ↦ hne (congrArg (Sigma.mk n) h)
    exact (pairwise_disjoint_ternaryClosedCylinder n hjk).mono
      (ternaryGap_subset_ternaryClosedCylinder n j)
      (ternaryGap_subset_ternaryClosedCylinder n k)
  · wlog hlt : n < m generalizing n m j k
    · exact (this m k n j hne.symm hnm.symm (by omega)).symm
    change Disjoint (ternaryGap n j) (ternaryGap m k)
    rw [disjoint_left]
    intro x hxj hxm
    have hsub1 : ternaryGap n j ⊆ ternaryGapLevel n := subset_iUnion (ternaryGap n) j
    have hsub2 : ternaryGap m k ⊆ preCantorSet m :=
      (ternaryGap_subset_ternaryClosedCylinder m k).trans
        (by rw [preCantorSet_eq_iUnion_cylinder]; exact subset_iUnion _ k)
    have hsub3 : preCantorSet m ⊆ preCantorSet (n + 1) := preCantorSet_antitone (by omega)
    have hmem : x ∈ preCantorSet (n + 1) := hsub3 (hsub2 hxm)
    rw [← preCantorSet_diff_ternaryGapLevel n] at hmem
    exact hmem.2 (hsub1 hxj)

/-- Two removed middle-third intervals with distinct `(n, k)` indices are disjoint. -/
theorem disjoint_ternaryGap_of_ne {p q : Σ n : ℕ, Fin (2 ^ n)} (hpq : p ≠ q) :
    Disjoint (ternaryGap p.1 p.2) (ternaryGap q.1 q.2) :=
  pairwise_disjoint_ternaryGap hpq

/-- The ternary Cantor set equals `[0, 1]` minus `ternaryGapUnion`. -/
theorem cantorSet_eq_Icc_diff_ternaryGapUnion :
    cantorSet = Set.Icc (0 : ℝ) 1 \ ternaryGapUnion := by
  have h1 : cantorSet = ⋂ n : ℕ,
      (Set.Icc (0 : ℝ) 1 \ ⋃ m ∈ Finset.range n, ternaryGapLevel m) := by
    simp_rw [Icc_diff_biUnion_ternaryGapLevel_eq_preCantorSet, cantorSet]
  rw [h1, ← Set.sdiff_iUnion]
  congr 1
  ext x
  simp only [mem_iUnion, Finset.mem_range, ternaryGapUnion_def]
  exact ⟨fun ⟨_, m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, m, Nat.lt_succ_self m, hm⟩⟩

/-- The ternary Cantor set equals `[0, 1]` minus the countable union of all `ternaryGap n k`. -/
theorem cantorSet_eq_Icc_diff_iUnion :
    cantorSet = Set.Icc (0 : ℝ) 1 \ ⋃ n : ℕ, ⋃ k : Fin (2 ^ n), ternaryGap n k := by
  rw [cantorSet_eq_Icc_diff_ternaryGapUnion, ternaryGapUnion_def]
  simp_rw [ternaryGapLevel_def]

/-!
### Sumset Identity `cantorSet + cantorSet = [0, 2]`
-/

/-- Every `u ∈ [0, 2]` is a sum `x + y` with `x ∈ cantorSet` and `y ∈ cantorSet`. -/
theorem exists_add_eq_of_mem_Icc_two :
    ∀ u ∈ Set.Icc (0 : ℝ) 2, ∃ x ∈ cantorSet, ∃ y ∈ cantorSet, x + y = u := by
  intro u hu
  have hu2 : u / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 3) (by norm_num) hu2
  let a : ℕ → Fin 3 := fun n ↦ if d n = 0 then 0 else 2
  let b : ℕ → Fin 3 := fun n ↦ if d n = 2 then 2 else 0
  have ha : ∀ n, a n ≠ 1 := fun n ↦ by
    dsimp [a]
    split_ifs <;> decide
  have hb : ∀ n, b n ≠ 1 := fun n ↦ by
    dsimp [b]
    split_ifs <;> decide
  refine ⟨Real.ofDigits a, ofDigits_zero_two_sequence_mem_cantorSet ha,
    Real.ofDigits b, ofDigits_zero_two_sequence_mem_cantorSet hb, ?_⟩
  have hterm : ∀ n, Real.ofDigitsTerm a n + Real.ofDigitsTerm b n =
      2 * Real.ofDigitsTerm d n := by
    intro n
    simp only [Real.ofDigitsTerm, a, b]
    rcases d n with ⟨v, hv⟩
    obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    · simp
    · simp
    · simp
      ring
  rw [Real.ofDigits, Real.ofDigits, ← Summable.tsum_add Real.summable_ofDigitsTerm
    Real.summable_ofDigitsTerm]
  simp_rw [hterm]
  rw [Summable.tsum_mul_left 2 Real.summable_ofDigitsTerm, ← Real.ofDigits, hd]
  ring

/-- The Minkowski sum `cantorSet + cantorSet` equals `[0, 2]`. -/
theorem cantorSet_add_cantorSet : cantorSet + cantorSet = Set.Icc (0 : ℝ) 2 := by
  ext u
  rw [Set.mem_add]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hx' := cantorSet_subset_unitInterval hx
    have hy' := cantorSet_subset_unitInterval hy
    exact ⟨by linarith [hx'.1, hy'.1], by linarith [hx'.2, hy'.2]⟩
  · exact exists_add_eq_of_mem_Icc_two u

/-!
### Series Representation for Points of the Cantor Set
-/

/-- For every `x ∈ cantorSet`, the Lebesgue measure of the union of removed middle-third
intervals `ternaryGap n k` with `sSup (ternaryGap n k) ≤ x` equals `ENNReal.ofReal x`. -/
theorem tsum_volume_ternaryGap_of_mem_cantorSet :
    ∀ {x : ℝ}, x ∈ cantorSet →
      (∑' p : {p : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap p.1 p.2) ≤ x},
        volume (ternaryGap p.1.1 p.1.2)) = ENNReal.ofReal x := by
  intro x hx
  have hx01 := cantorSet_subset_unitInterval hx
  have hx_not_gap : ∀ n (k : Fin (2 ^ n)), x ∉ ternaryGap n k := by
    intro n k hmem
    have hx' := hx
    rw [cantorSet_eq_Icc_diff_iUnion] at hx'
    exact hx'.2 (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, hmem⟩⟩)
  let S := {p : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap p.1 p.2) ≤ x}
  have hset : Set.Icc (0 : ℝ) x \ (cantorSet ∩ Set.Icc (0 : ℝ) x) =
      ⋃ p : S, ternaryGap p.1.1 p.1.2 := by
    ext t
    simp only [mem_sdiff, mem_Icc, mem_inter_iff, not_and]
    constructor
    · rintro ⟨⟨ht0, htx⟩, htnot⟩
      have htC : t ∉ cantorSet := fun ht ↦ htnot ht ht0 htx
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, htx.trans hx01.2⟩
      have ht_union : t ∈ ⋃ n : ℕ, ⋃ k : Fin (2 ^ n), ternaryGap n k := by
        by_contra hnot
        exact htC (cantorSet_eq_Icc_diff_iUnion ▸ ⟨ht01, hnot⟩)
      obtain ⟨n, k, htk⟩ := by
        simpa only [mem_iUnion] using ht_union
      have hsup : sSup (ternaryGap n k) ≤ x := by
        rw [sSup_ternaryGap]
        by_contra! hlt
        rw [mem_ternaryGap_iff] at htk
        exact hx_not_gap n k (mem_ternaryGap_iff.mpr ⟨htk.1.trans_le htx, hlt⟩)
      rw [mem_iUnion]
      exact ⟨⟨⟨n, k⟩, hsup⟩, htk⟩
    · intro h
      rw [mem_iUnion] at h
      rcases h with ⟨⟨⟨n, k⟩, hsup⟩, htk⟩
      have hsub := ternaryGap_subset_Icc n k htk
      rw [mem_ternaryGap_iff] at htk
      rw [sSup_ternaryGap] at hsup
      refine ⟨⟨hsub.1, htk.2.le.trans hsup⟩, fun htC _ _ ↦ ?_⟩
      rw [cantorSet_eq_Icc_diff_iUnion] at htC
      exact htC.2 (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, mem_ternaryGap_iff.mpr htk⟩⟩)
  have hvol_lhs : volume (Set.Icc (0 : ℝ) x \ (cantorSet ∩ Set.Icc (0 : ℝ) x)) =
      ENNReal.ofReal x := by
    have hnull : volume (cantorSet ∩ Set.Icc (0 : ℝ) x) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans TauCeti.volume_cantorSet.le)
        (by positivity)
    rw [measure_sdiff inter_subset_right
      (isClosed_cantorSet.measurableSet.inter measurableSet_Icc).nullMeasurableSet
      (by simp [hnull]), Real.volume_Icc, sub_zero, hnull, tsub_zero]
  have hdisj : Pairwise (Disjoint on fun p : S ↦ ternaryGap p.1.1 p.1.2) :=
    fun p q hpq ↦ pairwise_disjoint_ternaryGap (Subtype.coe_ne_coe.mpr hpq)
  have hvol_rhs : volume (⋃ p : S, ternaryGap p.1.1 p.1.2) =
      ∑' p : S, volume (ternaryGap p.1.1 p.1.2) :=
    measure_iUnion hdisj fun p ↦ measurableSet_ternaryGap p.1.1 p.1.2
  rw [← hvol_rhs, ← hset, hvol_lhs]

/-- For every `x ∈ cantorSet`, the family of lengths `1 / 3 ^ (n + 1)` over all
`(n, k)` with `ternaryGapRight n k ≤ x` has sum `x` (`HasSum`). -/
theorem hasSum_ternaryGap_length_of_mem_cantorSet :
    ∀ {x : ℝ}, x ∈ cantorSet →
      HasSum
        (fun p : {p : Σ n : ℕ, Fin (2 ^ n) // ternaryGapRight p.1 p.2 ≤ x} ↦
          (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1))
        x := by
  intro x hx
  have hx0 := (cantorSet_subset_unitInterval hx).1
  let e : {p : Σ n : ℕ, Fin (2 ^ n) // ternaryGapRight p.1 p.2 ≤ x} ≃
      {p : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap p.1 p.2) ≤ x} :=
    Equiv.subtypeEquivRight fun p ↦ by rw [sSup_ternaryGap]
  let f : {p : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap p.1 p.2) ≤ x} → ℝ :=
    fun p ↦ (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1)
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by positivity
  have h_enn : (∑' p, ENNReal.ofReal (f p)) = ENNReal.ofReal x := by
    simpa [f, volume_ternaryGap] using tsum_volume_ternaryGap_of_mem_cantorSet hx
  let g : {p : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap p.1 p.2) ≤ x} → ℝ≥0 :=
    fun p ↦ Real.toNNReal (f p)
  have hg_coe : ∀ p, (g p : ℝ≥0∞) = ENNReal.ofReal (f p) := fun _ ↦ rfl
  have h_ne_top : (∑' p, (g p : ℝ≥0∞)) ≠ ∞ := by
    simp_rw [hg_coe, h_enn]
    exact ENNReal.ofReal_ne_top
  have hsumm_nn : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp h_ne_top
  have hsumm : Summable f :=
    (NNReal.summable_coe.mpr hsumm_nn).congr fun p ↦ Real.coe_toNNReal (f p) (hf_nn p)
  have htsum_eq : ∑' p, f p = x :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf_nn) hx0).mp
      ((ENNReal.ofReal_tsum_of_nonneg hf_nn hsumm).trans h_enn)
  exact (e.hasSum_iff).mpr (htsum_eq ▸ hsumm.hasSum)

/-- For every `x ∈ cantorSet`, the `tsum` of lengths `1 / 3 ^ (n + 1)` over all
`(n, k)` with `sSup (ternaryGap n k) ≤ x` equals `x`. -/
theorem tsum_ternaryGap_length_of_mem_cantorSet :
    ∀ {x : ℝ}, x ∈ cantorSet →
      (∑' p : {p : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap p.1 p.2) ≤ x},
        (1 : ℝ) / (3 : ℝ) ^ (p.1.1 + 1)) = x := by
  intro x hx
  let e : {p : Σ n : ℕ, Fin (2 ^ n) // ternaryGapRight p.1 p.2 ≤ x} ≃
      {p : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap p.1 p.2) ≤ x} :=
    Equiv.subtypeEquivRight fun p ↦ by rw [sSup_ternaryGap]
  rw [← e.tsum_eq]
  exact (hasSum_ternaryGap_length_of_mem_cantorSet hx).tsum_eq

private lemma ternaryGap_congr {n m : ℕ} (hnm : n = m)
    {j : Fin (2 ^ n)} {k : Fin (2 ^ m)} (hjk : j.1 = k.1) :
    ternaryGap n j = ternaryGap m k := by
  subst hnm
  rw [Fin.ext hjk]

private lemma sSup_ternaryMiddleInterval_add_one (n : ℕ) (k : Fin (2 ^ n)) :
    sSup (ternaryMiddleInterval (n + 1) (k.1 + 1)) = sSup (ternaryGap n k) := by
  have hk1 : 1 ≤ k.1 + 1 := Nat.le_add_left 1 k.1
  have hk2 : k.1 + 1 ≤ 2 ^ ((n + 1) - 1) := by simp [k.2]
  rw [ternaryMiddleInterval_eq_ternaryGap (Nat.le_add_left 1 n) hk1 hk2]
  exact congrArg sSup (ternaryGap_congr (Nat.add_sub_cancel n 1) (Nat.add_sub_cancel k.1 1))

private def middleIntervalEquiv (x : ℝ) :
    {p : Sigma (fun _ ↦ ℕ) //
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 ^ (p.1 - 1) ∧ sSup (ternaryMiddleInterval p.1 p.2) ≤ x} ≃
      {q : Σ n : ℕ, Fin (2 ^ n) // sSup (ternaryGap q.1 q.2) ≤ x} where
  toFun p := ⟨⟨p.1.1 - 1, ⟨p.1.2 - 1,
    Nat.lt_of_lt_of_le (Nat.sub_lt p.2.2.1 Nat.zero_lt_one) p.2.2.2.1⟩⟩,
    by
      have h1 := p.2.2.2.2
      rwa [ternaryMiddleInterval_eq_ternaryGap p.2.1 p.2.2.1 p.2.2.2.1] at h1⟩
  invFun q := ⟨⟨q.1.1 + 1, q.1.2.1 + 1⟩, Nat.le_add_left 1 _, Nat.le_add_left 1 _,
    by simp,
    by
      rw [sSup_ternaryMiddleInterval_add_one]
      exact q.2⟩
  left_inv p := by
    ext
    · exact Nat.sub_add_cancel p.2.1
    · exact heq_of_eq (Nat.sub_add_cancel p.2.2.1)
  right_inv q := by
    rcases q with ⟨⟨qn, qk⟩, hq⟩
    ext
    · exact Nat.add_sub_cancel qn 1
    · exact (Fin.heq_ext_iff (congrArg (2 ^ ·) (Nat.add_sub_cancel qn 1))).mpr
        (Nat.add_sub_cancel qk.1 1)

/-- For every `x ∈ cantorSet`, the `tsum` of lengths `1 / 3 ^ n` over all `1`-indexed
middle-third intervals `I_n^k` with `sSup I_n^k ≤ x` equals `x`. -/
theorem tsum_ternaryMiddleInterval_length_of_mem_cantorSet :
    ∀ {x : ℝ}, x ∈ cantorSet →
      (∑' p : {p : Sigma (fun _ ↦ ℕ) //
          1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 ^ (p.1 - 1) ∧ sSup (ternaryMiddleInterval p.1 p.2) ≤ x},
        (1 : ℝ) / (3 : ℝ) ^ p.1.1) = x := by
  intro x hx
  have hcongr : (∑' p : {p : Sigma (fun _ ↦ ℕ) //
      1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2 ^ (p.1 - 1) ∧ sSup (ternaryMiddleInterval p.1 p.2) ≤ x},
      (1 : ℝ) / (3 : ℝ) ^ p.1.1) =
      ∑' p, (1 : ℝ) / (3 : ℝ) ^ ((middleIntervalEquiv x p).1.1 + 1) := by
    refine tsum_congr fun p ↦ ?_
    congr 2
    exact (Nat.sub_add_cancel p.2.1).symm
  rw [hcongr, Equiv.tsum_eq (middleIntervalEquiv x)
    (fun q ↦ (1 : ℝ) / (3 : ℝ) ^ (q.1.1 + 1))]
  exact tsum_ternaryGap_length_of_mem_cantorSet hx

end Papers.arxiv_2202_08000
