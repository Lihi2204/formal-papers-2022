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

public import Papers.arxiv_2205_11884.Basic
public import Papers.arxiv_2205_11884.ShiftedBitSum

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Move Existence for Odd-Slope Three-Dimensional Chocolate-Bar Games

This module formalizes Lemma 8 from Section 2 of Ryohei Miyadera, Hikaru
Manabe, and Shunsuke Nakamura, *"Previous Player's Positions of Impartial Three-Dimensional
Chocolate-Bar Games"* (`arXiv:2205.11884v1`): from any valid coordinate triple `(x, y, z)` with
`y ≤ Papers.arxiv_2205_11884.oddSlope m x z` and nonzero Nim-sum `x ^^^ y ^^^ z ≠ 0`, there
exists a legal move in `Digraph.chocolateBarDigraph (oddSlope m)` to a valid position with
Nim-sum `0`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2205_11884`:
- `oddSlope_exists_move_xor_eq_zero`: five-case coordinate reduction preserving or clamping the
  height ceiling `y ≤ oddSlope m u w`.
- `oddSlope_exists_xor_eq_zero_cases`: verbatim five-branch coordinate disjunction matching
  .
- `oddSlope_exists_adj_xor_eq_zero`: existence of an outgoing move in
  `Digraph.chocolateBarDigraph (oddSlope m)` to a Nim-sum-zero triple.

## Source correspondence

Formalizes `mainthai.tex` (`arXiv:2205.11884v1`):
-  (Lemma 8):
  `Papers.arxiv_2205_11884.oddSlope_exists_move_xor_eq_zero`,
  `Papers.arxiv_2205_11884.oddSlope_exists_xor_eq_zero_cases`,
  `Papers.arxiv_2205_11884.oddSlope_exists_adj_xor_eq_zero`.

## Formalization Notes

In `mainthai.tex`, clause `(1)` of  states
only `u < x` and `u ⊕ y ⊕ z = 0`, whereas realizing `(u, y, z)` in `move_f(x, y, z)` without
vertical clamping also requires `y ≤ f(u, z)` (which the source proof establishes via
`S_n(u, y, z) ≥ 0`). Both the strengthened move form
`Papers.arxiv_2205_11884.oddSlope_exists_move_xor_eq_zero` and the verbatim 5-clause form
`Papers.arxiv_2205_11884.oddSlope_exists_xor_eq_zero_cases` are provided.
-/

public section

namespace Papers.arxiv_2205_11884

open Digraph

/-! ### 1. Move existence from nonzero Nim-sum positions -/

section ExistsMove

private lemma lt_two_pow_succ_of_le {n x : ℕ} (hx : x ≤ n) : x < 2 ^ (n + 1) := by
  have hpow : ∀ k : ℕ, k < 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  exact lt_of_le_of_lt (Nat.le_succ_of_le hx) (hpow (n + 1))

private lemma xor_three_swap_xz (x y z : ℕ) : x ^^^ y ^^^ z = z ^^^ y ^^^ x := by
  rw [Nat.xor_comm (x ^^^ y) z, Nat.xor_comm x y, ← Nat.xor_assoc]

private lemma exists_update_bitAt {n d b : ℕ} (u : ℕ) (hd : d ≤ n) (hb : b < 2) :
    ∃ u' < 2 ^ (n + 1), bitAt u' d = b ∧ ∀ i ≤ n, i ≠ d → bitAt u' i = bitAt u i := by
  let f : ℕ → ℕ := fun i ↦ if i = d then b else bitAt u i
  have hf : ∀ i ≤ n, f i < 2 := by
    intro i _
    dsimp only [f]
    split_ifs
    · exact hb
    · exact bitAt_lt_two u i
  obtain ⟨hu', hbits⟩ :=
    bitAt_of_sum_mul_two_pow hf (x := ∑ i ∈ Finset.range (n + 1), f i * 2 ^ i) rfl
  refine ⟨_, hu', ?_, fun i hi hne ↦ ?_⟩
  · simpa only [f, ↓reduceIte] using hbits d hd
  · simpa only [f, ite_eq_right hne] using hbits i hi

private lemma exists_fill_low_bits_xor (n k u y z : ℕ) :
    ∃ u' < 2 ^ (n + 1),
      (∀ i ∈ Finset.Icc k n, bitAt u' i = bitAt u i) ∧
      ∀ i ≤ n, i < k → bitAt u' i = bitAt y i ^^^ bitAt z i := by
  let f : ℕ → ℕ := fun i ↦ if i < k then bitAt y i ^^^ bitAt z i else bitAt u i
  have hf : ∀ i ≤ n, f i < 2 := by
    intro i _
    dsimp only [f]
    split_ifs
    · rw [← bitAt_xor_eq_xor]
      exact bitAt_lt_two (y ^^^ z) i
    · exact bitAt_lt_two u i
  obtain ⟨hu', hbits⟩ :=
    bitAt_of_sum_mul_two_pow hf (x := ∑ i ∈ Finset.range (n + 1), f i * 2 ^ i) rfl
  refine ⟨_, hu', fun i hi ↦ ?_, fun i hi hik ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi
    simpa only [f, ite_eq_right (not_lt.mpr hi.1)] using hbits i hi.2
  · simpa only [f, ite_eq_left hik] using hbits i hi

private lemma step_update_uv {m n t u v z bu bv : ℕ}
    (ht : t + 1 ≤ n) (hbu : bu < 2) (hbv : bv < 2)
    (hbuv : bu ^^^ bv ^^^ bitAt z (n - t - 1) = 0)
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt u i ^^^ bitAt v i ^^^ bitAt z i = 0) :
    ∃ u₁ < 2 ^ (n + 1), ∃ v₁ < 2 ^ (n + 1),
      bitAt u₁ (n - t - 1) = bu ∧
      bitAt v₁ (n - t - 1) = bv ∧
      (∀ i ∈ Finset.Icc (n - t) n, bitAt u₁ i = bitAt u i) ∧
      (∀ i ∈ Finset.Icc (n - t) n, bitAt v₁ i = bitAt v i) ∧
      shiftedBitSum (4 * m + 3) n t u₁ v₁ z = shiftedBitSum (4 * m + 3) n t u v z ∧
      ∀ i ∈ Finset.Icc (n - (t + 1)) n, bitAt u₁ i ^^^ bitAt v₁ i ^^^ bitAt z i = 0 := by
  have hd : n - t - 1 ≤ n := by omega
  obtain ⟨u₁, hu₁, hu₁_d, hu₁_eq⟩ := exists_update_bitAt u hd hbu
  obtain ⟨v₁, hv₁, hv₁_d, hv₁_eq⟩ := exists_update_bitAt v hd hbv
  have hu_on : ∀ i ∈ Finset.Icc (n - t) n, bitAt u₁ i = bitAt u i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact hu₁_eq i hi.2 (by omega)
  have hv_on : ∀ i ∈ Finset.Icc (n - t) n, bitAt v₁ i = bitAt v i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact hv₁_eq i hi.2 (by omega)
  refine ⟨u₁, hu₁, v₁, hv₁, hu₁_d, hv₁_d, hu_on, hv_on,
    shiftedBitSum_congr_bits hu_on hv_on (fun _ _ ↦ rfl), fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  by_cases hid : i = n - t - 1
  · rw [hid, hu₁_d, hv₁_d]
    exact hbuv
  · have hi_mem : i ∈ Finset.Icc (n - t) n := Finset.mem_Icc.mpr ⟨by omega, hi.2⟩
    rw [hu_on i hi_mem, hv_on i hi_mem]
    exact hxor i hi_mem

private lemma step_update_u {m n t u y z bu : ℕ}
    (ht : t + 1 ≤ n) (hbu : bu < 2)
    (hbuy : bu ^^^ bitAt y (n - t - 1) ^^^ bitAt z (n - t - 1) = 0)
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt u i ^^^ bitAt y i ^^^ bitAt z i = 0) :
    ∃ u₁ < 2 ^ (n + 1),
      bitAt u₁ (n - t - 1) = bu ∧
      (∀ i ∈ Finset.Icc (n - t) n, bitAt u₁ i = bitAt u i) ∧
      shiftedBitSum (4 * m + 3) n t u₁ y z = shiftedBitSum (4 * m + 3) n t u y z ∧
      ∀ i ∈ Finset.Icc (n - (t + 1)) n, bitAt u₁ i ^^^ bitAt y i ^^^ bitAt z i = 0 := by
  have hd : n - t - 1 ≤ n := by omega
  obtain ⟨u₁, hu₁, hu₁_d, hu₁_eq⟩ := exists_update_bitAt u hd hbu
  have hu_on : ∀ i ∈ Finset.Icc (n - t) n, bitAt u₁ i = bitAt u i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact hu₁_eq i hi.2 (by omega)
  refine ⟨u₁, hu₁, hu₁_d, hu_on,
    shiftedBitSum_congr_bits hu_on (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi
  by_cases hid : i = n - t - 1
  · rw [hid, hu₁_d]
    exact hbuy
  · have hi_mem : i ∈ Finset.Icc (n - t) n := Finset.mem_Icc.mpr ⟨by omega, hi.2⟩
    rw [hu_on i hi_mem]
    exact hxor i hi_mem

private lemma exists_reduced_uv_extension {m n r t u v z : ℕ}
    (htr : t + r = n)
    (hu : u < 2 ^ (n + 1)) (hv : v < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1))
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt u i ^^^ bitAt v i ^^^ bitAt z i = 0)
    (hlo : 0 ≤ shiftedBitSum (4 * m + 3) n t u v z)
    (hhi : shiftedBitSum (4 * m + 3) n t u v z < (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t)) :
    ∃ u' < 2 ^ (n + 1), ∃ v' < 2 ^ (n + 1),
      (∀ i ∈ Finset.Icc (n - t) n, bitAt u' i = bitAt u i) ∧
      (∀ i ∈ Finset.Icc (n - t) n, bitAt v' i = bitAt v i) ∧
      v' = oddSlope m u' z ∧ u' ^^^ v' ^^^ z = 0 := by
  induction r generalizing t u v with
  | zero =>
    obtain rfl : t = n := by omega
    rw [Nat.sub_self, pow_zero, mul_one] at hhi
    refine ⟨u, hu, v, hv, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      (eq_oddSlope_iff_shiftedBitSum hu hv hz).mpr ⟨hlo, hhi⟩,
      (xor_three_eq_zero_iff_bitAt hu hv hz).mpr fun i hi ↦
        hxor i (Finset.mem_Icc.mpr ⟨by omega, hi⟩)⟩
  | succ r ih =>
    have ht : t + 1 ≤ n := by omega
    have hsub : Finset.Icc (n - t) n ⊆ Finset.Icc (n - (t + 1)) n :=
      Finset.Icc_subset_Icc_left (by omega)
    rcases shiftedBitSum_dichotomy hxor hlo hhi with ⟨_, hle2m⟩ | ⟨hge2m2, _⟩
    · have hzd := bitAt_lt_two z (n - t - 1)
      have hbuv : bitAt z (n - t - 1) ^^^ 0 ^^^ bitAt z (n - t - 1) = 0 := by
        rw [Nat.xor_zero, Nat.xor_self]
      obtain ⟨u₁, hu₁, v₁, hv₁, hu₁_d, hv₁_d, hu_on, hv_on, hsum, hxor₁⟩ :=
        step_update_uv (m := m) ht hzd Nat.zero_lt_two hbuv hxor
      have hbits :
          (bitAt u₁ (n - t - 1) = 1 ∧ bitAt v₁ (n - t - 1) = 0 ∧ bitAt z (n - t - 1) = 1) ∨
            (bitAt u₁ (n - t - 1) = 0 ∧ bitAt v₁ (n - t - 1) = 0 ∧
              bitAt z (n - t - 1) = 0) := by
        rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
        · exact .inr ⟨hu₁_d.trans hz0, hv₁_d, hz0⟩
        · exact .inl ⟨hu₁_d.trans hz1, hv₁_d, hz1⟩
      obtain ⟨hlo₁, hhi₁⟩ := shiftedBitSum_succ_bounds_of_le_two_mul ht
        (hsum.symm ▸ hlo) (hsum.symm ▸ hle2m) hbits
      obtain ⟨u', hu', v', hv', hu'_on, hv'_on, hveq, hxor'⟩ :=
        ih (by omega : (t + 1) + r = n) hu₁ hv₁ hxor₁ hlo₁ hhi₁
      exact ⟨u', hu', v', hv', fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi),
        fun i hi ↦ (hv'_on i (hsub hi)).trans (hv_on i hi), hveq, hxor'⟩
    · have hbu : 1 - bitAt z (n - t - 1) < 2 := by omega
      have hbuv : (1 - bitAt z (n - t - 1)) ^^^ 1 ^^^ bitAt z (n - t - 1) = 0 := by
        rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
        · rw [hz0]; decide
        · rw [hz1]; decide
      obtain ⟨u₁, hu₁, v₁, hv₁, hu₁_d, hv₁_d, hu_on, hv_on, hsum, hxor₁⟩ :=
        step_update_uv (m := m) ht hbu (by decide : 1 < 2) hbuv hxor
      have hbits :
          (bitAt u₁ (n - t - 1) = 1 ∧ bitAt v₁ (n - t - 1) = 1 ∧ bitAt z (n - t - 1) = 0) ∨
            (bitAt u₁ (n - t - 1) = 0 ∧ bitAt v₁ (n - t - 1) = 1 ∧
              bitAt z (n - t - 1) = 1) := by
        rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
        · exact .inl ⟨by omega, hv₁_d, hz0⟩
        · exact .inr ⟨by omega, hv₁_d, hz1⟩
      obtain ⟨hlo₁, hhi₁⟩ := shiftedBitSum_succ_bounds_of_two_mul_add_two_le ht
        (hsum.symm ▸ hge2m2) (hsum.symm ▸ hhi)
        (fun i hi ↦ by rw [hu_on i hi, hv_on i hi]; exact hxor i hi) hbits
      obtain ⟨u', hu', v', hv', hu'_on, hv'_on, hveq, hxor'⟩ :=
        ih (by omega : (t + 1) + r = n) hu₁ hv₁ hxor₁ hlo₁ hhi₁
      exact ⟨u', hu', v', hv', fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi),
        fun i hi ↦ (hv'_on i (hsub hi)).trans (hv_on i hi), hveq, hxor'⟩

private lemma exists_unreduced_u_extension {m n r t u y z : ℕ}
    (htr : t + r = n)
    (hu : u < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1))
    (hxor : ∀ i ∈ Finset.Icc (n - t) n, bitAt u i ^^^ bitAt y i ^^^ bitAt z i = 0)
    (hlo : 0 ≤ shiftedBitSum (4 * m + 3) n t u y z) :
    (∃ u' < 2 ^ (n + 1),
        (∀ i ∈ Finset.Icc (n - t) n, bitAt u' i = bitAt u i) ∧
        y ≤ oddSlope m u' z ∧ u' ^^^ y ^^^ z = 0) ∨
      (∃ u' < 2 ^ (n + 1), ∃ v' < y,
        (∀ i ∈ Finset.Icc (n - t) n, bitAt u' i = bitAt u i) ∧
        v' = oddSlope m u' z ∧ u' ^^^ v' ^^^ z = 0) := by
  induction r generalizing t u with
  | zero =>
    obtain rfl : t = n := by omega
    exact .inl ⟨u, hu, fun _ _ ↦ rfl,
      (le_oddSlope_iff_shiftedBitSum_nonneg hu hy hz).mpr hlo,
      (xor_three_eq_zero_iff_bitAt hu hy hz).mpr fun i hi ↦
        hxor i (Finset.mem_Icc.mpr ⟨by omega, hi⟩)⟩
  | succ r ih =>
    have ht : t + 1 ≤ n := by omega
    have hsub : Finset.Icc (n - t) n ⊆ Finset.Icc (n - (t + 1)) n :=
      Finset.Icc_subset_Icc_left (by omega)
    rcases le_or_gt ((4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t))
        (shiftedBitSum (4 * m + 3) n t u y z) with hbig | hhi
    · obtain ⟨u', hu', hu'_high, hu'_low⟩ := exists_fill_low_bits_xor n (n - t) u y z
      have hsum : shiftedBitSum (4 * m + 3) n t u' y z = shiftedBitSum (4 * m + 3) n t u y z :=
        shiftedBitSum_congr_bits hu'_high (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hsn := le_shiftedBitSum_of_lt (by omega : t < n) (hsum.symm ▸ hbig)
      rw [Nat.sub_self, pow_zero, mul_one] at hsn
      refine .inl ⟨u', hu', hu'_high,
        (le_oddSlope_iff_shiftedBitSum_nonneg hu' hy hz).mpr (by omega),
        (xor_three_eq_zero_iff_bitAt hu' hy hz).mpr fun i hi ↦ ?_⟩
      by_cases hik : i < n - t
      · rw [hu'_low i hi hik, Nat.xor_comm (bitAt y i) (bitAt z i),
          Nat.xor_xor_cancel_right, Nat.xor_self]
      · have hmem : i ∈ Finset.Icc (n - t) n := Finset.mem_Icc.mpr ⟨not_lt.mp hik, hi⟩
        rw [hu'_high i hmem]
        exact hxor i hmem
    · rcases shiftedBitSum_dichotomy hxor hlo hhi with ⟨_, hle2m⟩ | ⟨hge2m2, _⟩
      · rcases bitAt_eq_zero_or_one y (n - t - 1) with hy0 | hy1
        · have hbuy :
              bitAt z (n - t - 1) ^^^ bitAt y (n - t - 1) ^^^ bitAt z (n - t - 1) = 0 := by
            rw [hy0, Nat.xor_zero, Nat.xor_self]
          obtain ⟨u₁, hu₁, hu₁_d, hu_on, hsum, hxor₁⟩ :=
            step_update_u (m := m) ht (bitAt_lt_two z (n - t - 1)) hbuy hxor
          have hbits :
              (bitAt u₁ (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 0 ∧
                  bitAt z (n - t - 1) = 1) ∨
                (bitAt u₁ (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 0 ∧
                  bitAt z (n - t - 1) = 0) := by
            rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
            · exact .inr ⟨hu₁_d.trans hz0, hy0, hz0⟩
            · exact .inl ⟨hu₁_d.trans hz1, hy0, hz1⟩
          obtain ⟨hlo₁, _⟩ := shiftedBitSum_succ_bounds_of_le_two_mul ht
            (hsum.symm ▸ hlo) (hsum.symm ▸ hle2m) hbits
          rcases ih (by omega : (t + 1) + r = n) hu₁ hxor₁ hlo₁ with
            ⟨u', hu', hu'_on, hy_le, hxor'⟩ | ⟨u', hu', v', hv'_lt, hu'_on, hveq, hxor'⟩
          · exact .inl ⟨u', hu', fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi), hy_le, hxor'⟩
          · exact .inr ⟨u', hu', v', hv'_lt,
              fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi), hveq, hxor'⟩
        · have hbuv : bitAt z (n - t - 1) ^^^ 0 ^^^ bitAt z (n - t - 1) = 0 := by
            rw [Nat.xor_zero, Nat.xor_self]
          obtain ⟨u₁, hu₁, v₁, hv₁, hu₁_d, hv₁_d, hu_on, hv_on, hsum, hxor₁⟩ :=
            step_update_uv (m := m) ht (bitAt_lt_two z (n - t - 1))
              Nat.zero_lt_two hbuv hxor
          have hbits :
              (bitAt u₁ (n - t - 1) = 1 ∧ bitAt v₁ (n - t - 1) = 0 ∧
                  bitAt z (n - t - 1) = 1) ∨
                (bitAt u₁ (n - t - 1) = 0 ∧ bitAt v₁ (n - t - 1) = 0 ∧
                  bitAt z (n - t - 1) = 0) := by
            rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
            · exact .inr ⟨hu₁_d.trans hz0, hv₁_d, hz0⟩
            · exact .inl ⟨hu₁_d.trans hz1, hv₁_d, hz1⟩
          obtain ⟨hlo₁, hhi₁⟩ := shiftedBitSum_succ_bounds_of_le_two_mul ht
            (hsum.symm ▸ hlo) (hsum.symm ▸ hle2m) hbits
          obtain ⟨u', hu', v', hv', hu'_on, hv'_on, hveq, hxor'⟩ :=
            exists_reduced_uv_extension (by omega : (t + 1) + r = n) hu₁ hv₁ hz hxor₁ hlo₁ hhi₁
          have hv'_lt : v' < y := by
            refine lt_of_high_bitAt_eq_of_bitAt_lt (d := n - t - 1) hv' (by omega)
              (fun i hdi hin ↦ ?_) ?_
            · have hi_t : i ∈ Finset.Icc (n - t) n := Finset.mem_Icc.mpr ⟨by omega, hin⟩
              exact (hv'_on i (hsub hi_t)).trans (hv_on i hi_t)
            · have hd_mem : n - t - 1 ∈ Finset.Icc (n - (t + 1)) n :=
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [hv'_on (n - t - 1) hd_mem, hv₁_d, hy1]
              exact Nat.zero_lt_one
          exact .inr ⟨u', hu', v', hv'_lt,
            fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi), hveq, hxor'⟩
      · rcases bitAt_eq_zero_or_one y (n - t - 1) with hy0 | hy1
        · have hbuy :
              bitAt z (n - t - 1) ^^^ bitAt y (n - t - 1) ^^^ bitAt z (n - t - 1) = 0 := by
            rw [hy0, Nat.xor_zero, Nat.xor_self]
          obtain ⟨u₁, hu₁, hu₁_d, hu_on, hsum, hxor₁⟩ :=
            step_update_u (m := m) ht (bitAt_lt_two z (n - t - 1)) hbuy hxor
          have hbits :
              (bitAt u₁ (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 0 ∧
                  bitAt z (n - t - 1) = 1) ∨
                (bitAt u₁ (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 0 ∧
                  bitAt z (n - t - 1) = 0) := by
            rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
            · exact .inr ⟨hu₁_d.trans hz0, hy0, hz0⟩
            · exact .inl ⟨hu₁_d.trans hz1, hy0, hz1⟩
          have hge_k := le_shiftedBitSum_succ_of_two_mul_add_two_le ht (hsum.symm ▸ hge2m2) hbits
          have hpow_nonneg : (0 : ℤ) ≤ (4 * m + 3 : ℤ) * (2 : ℤ) ^ (n - t - 1) :=
            mul_nonneg (by omega) (pow_nonneg (by decide) _)
          rcases ih (by omega : (t + 1) + r = n) hu₁ hxor₁ (le_trans hpow_nonneg hge_k) with
            ⟨u', hu', hu'_on, hy_le, hxor'⟩ | ⟨u', hu', v', hv'_lt, hu'_on, hveq, hxor'⟩
          · exact .inl ⟨u', hu', fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi), hy_le, hxor'⟩
          · exact .inr ⟨u', hu', v', hv'_lt,
              fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi), hveq, hxor'⟩
        · have hbu : 1 - bitAt z (n - t - 1) < 2 := by omega
          have hbuy : (1 - bitAt z (n - t - 1)) ^^^ bitAt y (n - t - 1) ^^^
              bitAt z (n - t - 1) = 0 := by
            rw [hy1]
            rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
            · rw [hz0]; decide
            · rw [hz1]; decide
          obtain ⟨u₁, hu₁, hu₁_d, hu_on, hsum, hxor₁⟩ :=
            step_update_u (m := m) ht hbu hbuy hxor
          have hbits :
              (bitAt u₁ (n - t - 1) = 1 ∧ bitAt y (n - t - 1) = 1 ∧
                  bitAt z (n - t - 1) = 0) ∨
                (bitAt u₁ (n - t - 1) = 0 ∧ bitAt y (n - t - 1) = 1 ∧
                  bitAt z (n - t - 1) = 1) := by
            rcases bitAt_eq_zero_or_one z (n - t - 1) with hz0 | hz1
            · exact .inl ⟨by omega, hy1, hz0⟩
            · exact .inr ⟨by omega, hy1, hz1⟩
          obtain ⟨hlo₁, _⟩ := shiftedBitSum_succ_bounds_of_two_mul_add_two_le ht
            (hsum.symm ▸ hge2m2) (hsum.symm ▸ hhi)
            (fun i hi ↦ by rw [hu_on i hi]; exact hxor i hi) hbits
          rcases ih (by omega : (t + 1) + r = n) hu₁ hxor₁ hlo₁ with
            ⟨u', hu', hu'_on, hy_le, hxor'⟩ | ⟨u', hu', v', hv'_lt, hu'_on, hveq, hxor'⟩
          · exact .inl ⟨u', hu', fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi), hy_le, hxor'⟩
          · exact .inr ⟨u', hu', v', hv'_lt,
              fun i hi ↦ (hu'_on i (hsub hi)).trans (hu_on i hi), hveq, hxor'⟩

private lemma exists_move_of_x_bitAt_one {m n t₀ x y z : ℕ}
    (hx : x < 2 ^ (n + 1)) (hy : y < 2 ^ (n + 1)) (hz : z < 2 ^ (n + 1))
    (ht₀ : t₀ ≤ n)
    (hhigh : ∀ i, n - t₀ < i → i ≤ n → bitAt x i ^^^ bitAt y i ^^^ bitAt z i = 0)
    (hx1 : bitAt x (n - t₀) = 1) (hy0 : bitAt y (n - t₀) = 0) (hz0 : bitAt z (n - t₀) = 0)
    (hle : y ≤ oddSlope m x z) :
    (∃ u < x, y ≤ oddSlope m u z ∧ u ^^^ y ^^^ z = 0) ∨
      (∃ u < x, ∃ v < y, v = oddSlope m u z ∧ u ^^^ v ^^^ z = 0) := by
  obtain ⟨u₀, hu₀, hu₀_d, hu₀_eq⟩ :=
    exists_update_bitAt x (Nat.sub_le n t₀) Nat.zero_lt_two
  have hxor₀ : ∀ i ∈ Finset.Icc (n - t₀) n, bitAt u₀ i ^^^ bitAt y i ^^^ bitAt z i = 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    by_cases hid : i = n - t₀
    · rw [hid, hu₀_d, hy0, hz0]
      rfl
    · rw [hu₀_eq i hi.2 hid]
      exact hhigh i (by omega) hi.2
  have hlo₀ : 0 ≤ shiftedBitSum (4 * m + 3) n t₀ u₀ y z := by
    rcases t₀ with _ | s
    · rw [Nat.sub_zero] at hu₀_d hy0 hz0
      rw [shiftedBitSum_zero, hu₀_d, hy0, hz0]
      simp
    · have hs : s + 1 ≤ n := ht₀
      have hd_eq : n - s - 1 = n - (s + 1) := rfl
      rw [shiftedBitSum_succ hs, hd_eq, hu₀_d, hy0, hz0]
      have hzero : ((0 : ℕ) + (0 : ℕ) - (4 * m + 3 : ℕ) * (0 : ℕ) : ℤ) *
          (2 : ℤ) ^ (n - (s + 1)) = 0 := by simp
      rw [hzero, add_zero]
      have hcongr : shiftedBitSum (4 * m + 3) n s u₀ y z =
          shiftedBitSum (4 * m + 3) n s x y z := by
        refine shiftedBitSum_congr_bits (fun i hi ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        rw [Finset.mem_Icc] at hi
        exact hu₀_eq i hi.2 (by omega)
      rw [hcongr]
      refine shiftedBitSum_nonneg_of_high_bits hx hy hz (fun i hi ↦ ?_) hle
      rw [Finset.mem_Icc] at hi
      exact hhigh i (by omega) hi.2
  have hlt_of_on : ∀ {u' : ℕ}, u' < 2 ^ (n + 1) →
      (∀ i ∈ Finset.Icc (n - t₀) n, bitAt u' i = bitAt u₀ i) → u' < x := by
    intro u' hu' hu'_on
    refine lt_of_high_bitAt_eq_of_bitAt_lt hu' (Nat.sub_le n t₀) (fun i hdi hin ↦ ?_) ?_
    · exact (hu'_on i (Finset.mem_Icc.mpr ⟨le_of_lt hdi, hin⟩)).trans
        (hu₀_eq i hin (ne_of_gt hdi))
    · rw [hu'_on (n - t₀) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le n t₀⟩), hu₀_d, hx1]
      exact Nat.zero_lt_one
  rcases exists_unreduced_u_extension (Nat.add_sub_of_le ht₀) hu₀ hy hz hxor₀ hlo₀ with
    ⟨u', hu', hu'_on, hy_le, hxor'⟩ | ⟨u', hu', v', hv'_lt, hu'_on, hveq, hxor'⟩
  · exact .inl ⟨u', hlt_of_on hu' hu'_on, hy_le, hxor'⟩
  · exact .inr ⟨u', hlt_of_on hu' hu'_on, v', hv'_lt, hveq, hxor'⟩

/-- If `x ^^^ y ^^^ z ≠ 0` and `y ≤ oddSlope m x z`, there exists a coordinate reduction to a
valid triple of Nim-sum `0` via one of five move shapes: reducing `x` to `u < x` while preserving
`y ≤ oddSlope m u z`, reducing `x` to `u < x` and clamping `y` to `v = oddSlope m u z < y`,
reducing `y` to `v < y`, reducing `z` to `w < z` while preserving `y ≤ oddSlope m x w`, or
reducing `z` to `w < z` and clamping `y` to `v = oddSlope m x w < y`. -/
theorem oddSlope_exists_move_xor_eq_zero {m x y z : ℕ}
    (hne : x ^^^ y ^^^ z ≠ 0) (hle : y ≤ oddSlope m x z) :
    (∃ u < x, y ≤ oddSlope m u z ∧ u ^^^ y ^^^ z = 0) ∨
      (∃ u < x, ∃ v < y, v = oddSlope m u z ∧ u ^^^ v ^^^ z = 0) ∨
      (∃ v < y, x ^^^ v ^^^ z = 0) ∨
      (∃ w < z, y ≤ oddSlope m x w ∧ x ^^^ y ^^^ w = 0) ∨
      (∃ v < y, ∃ w < z, v = oddSlope m x w ∧ x ^^^ v ^^^ w = 0) := by
  let n := x + y + z
  have hx : x < 2 ^ (n + 1) := lt_two_pow_succ_of_le (by omega)
  have hy : y < 2 ^ (n + 1) := lt_two_pow_succ_of_le (by omega)
  have hz : z < 2 ^ (n + 1) := lt_two_pow_succ_of_le (by omega)
  obtain ⟨t₀, ht₀, hhigh, hdiff⟩ := exists_highest_diff_bitAt hx hy hz hne
  rcases bitAt_eq_zero_or_one y (n - t₀) with hy0 | hy1
  · have hxz_cases :
        (bitAt x (n - t₀) = 1 ∧ bitAt z (n - t₀) = 0) ∨
          (bitAt x (n - t₀) = 0 ∧ bitAt z (n - t₀) = 1) := by
      rcases bitAt_eq_zero_or_one x (n - t₀) with hx0 | hx1 <;>
        rcases bitAt_eq_zero_or_one z (n - t₀) with hz0 | hz1
      · rw [hx0, hy0, hz0] at hdiff; simp at hdiff
      · exact .inr ⟨hx0, hz1⟩
      · exact .inl ⟨hx1, hz0⟩
      · rw [hx1, hy0, hz1] at hdiff; simp at hdiff
    rcases hxz_cases with ⟨hx1, hz0⟩ | ⟨hx0, hz1⟩
    · rcases exists_move_of_x_bitAt_one hx hy hz ht₀ hhigh hx1 hy0 hz0 hle with h1 | h2
      · exact .inl h1
      · exact .inr (.inl h2)
    · have hhigh_swap : ∀ i, n - t₀ < i → i ≤ n →
          bitAt z i ^^^ bitAt y i ^^^ bitAt x i = 0 := by
        intro i hdi hin
        rw [← xor_three_swap_xz]
        exact hhigh i hdi hin
      have hle_swap : y ≤ oddSlope m z x := oddSlope_comm m x z ▸ hle
      rcases exists_move_of_x_bitAt_one hz hy hx ht₀ hhigh_swap hz1 hy0 hx0 hle_swap with
        ⟨w, hw, hyw, hxor⟩ | ⟨w, hw, v, hv, hveq, hxor⟩
      · exact .inr (.inr (.inr (.inl
          ⟨w, hw, oddSlope_comm m w x ▸ hyw, xor_three_swap_xz x y w ▸ hxor⟩)))
      · exact .inr (.inr (.inr (.inr
          ⟨v, hv, w, hw, (oddSlope_comm m x w).symm ▸ hveq, xor_three_swap_xz x v w ▸ hxor⟩)))
  · let v := x ^^^ z
    have hv_pow : v < 2 ^ (n + 1) := Nat.xor_lt_two_pow hx hz
    have hv_lt : v < y := by
      refine lt_of_high_bitAt_eq_of_bitAt_lt hv_pow (Nat.sub_le n t₀) (fun i hdi hin ↦ ?_) ?_
      · have hi0 := hhigh i hdi hin
        rw [bitAt_xor_eq_xor]
        rcases bitAt_eq_zero_or_one x i with hxi | hxi <;>
          rcases bitAt_eq_zero_or_one y i with hyi | hyi <;>
          rcases bitAt_eq_zero_or_one z i with hzi | hzi <;>
          simp_all
      · rw [bitAt_xor_eq_xor, hy1]
        rcases bitAt_eq_zero_or_one x (n - t₀) with hxd | hxd <;>
          rcases bitAt_eq_zero_or_one z (n - t₀) with hzd | hzd <;>
          simp_all
    refine .inr (.inr (.inl ⟨v, hv_lt, ?_⟩))
    dsimp only [v]
    rw [Nat.xor_xor_cancel_left, Nat.xor_self]

/-- Five-branch coordinate disjunction for `x ^^^ y ^^^ z ≠ 0` and `y ≤ oddSlope m x z`. -/
theorem oddSlope_exists_xor_eq_zero_cases {m x y z : ℕ}
    (hne : x ^^^ y ^^^ z ≠ 0) (hle : y ≤ oddSlope m x z) :
    (∃ u < x, u ^^^ y ^^^ z = 0) ∨
      (∃ u < x, ∃ v < y, v = oddSlope m u z ∧ u ^^^ v ^^^ z = 0) ∨
      (∃ v < y, x ^^^ v ^^^ z = 0) ∨
      (∃ w < z, y ≤ oddSlope m x w ∧ x ^^^ y ^^^ w = 0) ∨
      (∃ v < y, ∃ w < z, v = oddSlope m x w ∧ x ^^^ v ^^^ w = 0) := by
  rcases oddSlope_exists_move_xor_eq_zero hne hle with ⟨u, hu, _, hxor⟩ | h2 | h3 | h4 | h5
  · exact .inl ⟨u, hu, hxor⟩
  · exact .inr (.inl h2)
  · exact .inr (.inr (.inl h3))
  · exact .inr (.inr (.inr (.inl h4)))
  · exact .inr (.inr (.inr (.inr h5)))

/-- Every valid coordinate triple `(x, y, z)` with `y ≤ oddSlope m x z` and `x ^^^ y ^^^ z ≠ 0`
admits a legal move in `chocolateBarDigraph (oddSlope m)` to a position `q` with
`q.1 ^^^ q.2.1 ^^^ q.2.2 = 0`. -/
theorem oddSlope_exists_adj_xor_eq_zero {m x y z : ℕ}
    (hne : x ^^^ y ^^^ z ≠ 0) (hle : y ≤ oddSlope m x z) :
    ∃ q : ℕ × ℕ × ℕ,
      (chocolateBarDigraph (oddSlope m)).Adj (x, y, z) q ∧ q.1 ^^^ q.2.1 ^^^ q.2.2 = 0 := by
  rcases oddSlope_exists_move_xor_eq_zero hne hle with
    ⟨u, hu, hyu, hxor⟩ | ⟨u, hu, v, hv, hveq, hxor⟩ | ⟨v, hv, hxor⟩ |
      ⟨w, hw, hyw, hxor⟩ | ⟨v, hv, w, hw, hveq, hxor⟩
  · exact ⟨(u, y, z),
      chocolateBarDigraph_adj_iff.mpr (.inl ⟨u, hu, by rw [Nat.min_eq_right hyu]⟩), hxor⟩
  · exact ⟨(u, v, z),
      chocolateBarDigraph_adj_iff.mpr (.inl ⟨u, hu, by rw [← hveq, Nat.min_eq_left hv.le]⟩), hxor⟩
  · exact ⟨(x, v, z),
      chocolateBarDigraph_adj_iff.mpr (.inr (.inl ⟨v, hv, rfl⟩)), hxor⟩
  · exact ⟨(x, y, w),
      chocolateBarDigraph_adj_iff.mpr (.inr (.inr ⟨w, hw, by rw [Nat.min_eq_left hyw]⟩)), hxor⟩
  · exact ⟨(x, v, w),
      chocolateBarDigraph_adj_iff.mpr
        (.inr (.inr ⟨w, hw, by rw [← hveq, Nat.min_eq_right hv.le]⟩)), hxor⟩

end ExistsMove

end Papers.arxiv_2205_11884
