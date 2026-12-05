module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the general Smarandache's
   sigma product of digits", arXiv:2203.07227 (v1), https://arxiv.org/abs/2203.07227. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07227.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed Formula and Block Decomposition for the Even Sequence

This module establishes the zero-digit interval reductions, the power-of-ten block sum formula,
the cumulative repunit-block sum, the leading-digit block recursion, and the closed base-10
digit formula for the even Smarandache sigma-product-of-digits sequence `evenSigmaProd` ($a(n)$),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_07227.evenContribSum_zero_ten`,
  `Papers.arxiv_2203_07227.evenContribSum_pow_ten_sub_two_eq`,
  `Papers.arxiv_2203_07227.evenContribSum_pow_ten_eq`:
  zero-digit reductions on power-of-ten intervals.
- `Papers.arxiv_2203_07227.evenContribSum_repunit_block`,
  `Papers.arxiv_2203_07227.evenContribSum_pow_ten_block`,
  `Papers.arxiv_2203_07227.evenContribSum_table_values`:
  exact evaluation of the $k$-th even repunit block sum $4 \cdot 5^{k+1} \cdot 9^k$ and
  verification of the first four values.
- `Papers.arxiv_2203_07227.eleven_mul_evenSigmaProd_five_mul_pow_sub_one`,
  `Papers.arxiv_2203_07227.evenSigmaProd_five_mul_pow_sub_one_real`,
  `Papers.arxiv_2203_07227.evenContribSum_two_pow_ten_sub_two_real`:
  cumulative block sums $a(5 \cdot 10^m - 1) = \frac{5}{11}(45^{m+1} - 1)$.
- `Papers.arxiv_2203_07227.evenSigmaProd_mul_pow_ten_add`:
  leading-digit block recursion for `evenSigmaProd`.
- `Papers.arxiv_2203_07227.evenSigmaProd_closed_formula_of_sum`,
  `Papers.arxiv_2203_07227.evenSigmaProd_closed_formula`,
  `Papers.arxiv_2203_07227.evenSigmaProd_3567`:
  closed formula for `evenSigmaProd n` from the base-10 digits of $2n$, plus the worked example
  $a(3567) = 892466$.

## Source correspondence

Formalizes Sections 2.1 and 2.2 (Table 1, Theorem 1 , Equation ,
Theorem 2 , and the worked example $a(3567) = 892466$) of Luca Onnis,
*On the general Smarandache's sigma product of digits*, `arXiv:2203.07227v1`,
`main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_07227

open Finset

/-! ### Interval endpoint utilities and zero-digit reductions -/

private lemma evenContribSum_eq_zero_of_forall {b c : ℕ}
    (h : ∀ p ∈ Icc b c, Even p → digitProd p = 0) :
    evenContribSum b c = 0 := by
  rw [evenContribSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [mem_filter] at hp
  exact h p hp.1 hp.2

private lemma evenContribSum_of_gt {b c : ℕ} (h : c < b) : evenContribSum b c = 0 := by
  rw [evenContribSum_def, Icc_eq_empty (by omega), filter_empty, sum_empty]

private lemma evenContribSum_succ_of_odd {b c : ℕ} (hbc : b ≤ c) (hc : Odd (c + 1)) :
    evenContribSum b (c + 1) = evenContribSum b c := by
  rw [evenContribSum_split hbc (Nat.le_succ c)]
  have hzero : evenContribSum (c + 1) (c + 1) = 0 := by
    refine evenContribSum_eq_zero_of_forall fun p hp hev ↦ ?_
    simp only [mem_Icc] at hp
    rcases hev with ⟨m, hm⟩
    rcases hc with ⟨k, hk⟩
    omega
  rw [hzero, add_zero]

private lemma evenContribSum_pred_of_odd {b c : ℕ} (hbc : b ≤ c) (hb : Odd b) :
    evenContribSum b c = evenContribSum (b + 1) c := by
  rw [evenContribSum_split le_rfl hbc]
  have hzero : evenContribSum b b = 0 := by
    refine evenContribSum_eq_zero_of_forall fun p hp hev ↦ ?_
    simp only [mem_Icc] at hp
    rcases hev with ⟨m, hm⟩
    rcases hb with ⟨k, hk⟩
    omega
  rw [hzero, zero_add]

private lemma even_pow_ten {k : ℕ} (hk : 1 ≤ k) : Even (10 ^ k) := by
  cases k with
  | zero => omega
  | succ k => exact ⟨5 * 10 ^ k, by rw [pow_succ']; ring⟩

private lemma odd_pow_ten_sub_one {k : ℕ} (hk : 1 ≤ k) : Odd (10 ^ k - 1) := by
  rcases even_pow_ten hk with ⟨q, hq⟩
  have hpos : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  exact ⟨q - 1, by omega⟩

/-- Removing the zero-contributing endpoints `0` and `10` from `[0, 10]` leaves `[2, 8]`. -/
theorem evenContribSum_zero_ten : evenContribSum 0 10 = evenContribSum 2 8 := by
  rw [evenContribSum_eq_sub ⟨0, rfl⟩ ⟨5, rfl⟩ (by omega),
    evenContribSum_eq_sub ⟨1, rfl⟩ ⟨4, rfl⟩ (by omega)]
  norm_num
  exact evenSigmaProd_five_mul_eq (q := 1) (by omega)

/-- Every even integer in `[10 ^ k, 10 * Nat.repunit 10 k + 1]` contains a zero digit, so
restricting the lower endpoint from `10 ^ k` to `10 * Nat.repunit 10 k + 2` preserves
`evenContribSum`. -/
theorem evenContribSum_pow_ten_sub_two_eq (k : ℕ) :
    evenContribSum (10 ^ k) (10 ^ (k + 1) - 2) =
      evenContribSum (10 * Nat.repunit 10 k + 2) (10 ^ (k + 1) - 2) := by
  have h1 : 10 ^ k ≤ Nat.repunit 10 (k + 1) := by
    rw [Nat.repunit_succ]
    omega
  have h9 : 9 * Nat.repunit 10 (k + 1) = 10 ^ (k + 1) - 1 := by
    simpa using Nat.sub_one_mul_repunit 10 (k + 1)
  have hrep_pos : 1 ≤ Nat.repunit 10 (k + 1) := Nat.repunit_pos 10 (Nat.succ_pos k)
  have hpow : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow (k + 1) 10 (by norm_num)
  have h2 : Nat.repunit 10 (k + 1) ≤ 10 ^ (k + 1) - 2 := by omega
  rw [evenContribSum_split h1 h2]
  have hzero : evenContribSum (10 ^ k) (Nat.repunit 10 (k + 1)) = 0 := by
    refine evenContribSum_eq_zero_of_forall fun p hp hev ↦ ?_
    simp only [mem_Icc] at hp
    have hlt : p < Nat.repunit 10 (k + 1) := by
      rcases hev with ⟨m, hm⟩
      have hsucc := Nat.repunit_succ' 10 k
      omega
    exact digitProd_eq_zero_of_lt_repunit hp.1 hlt
  rw [hzero, zero_add, Nat.repunit_succ']
  congr 1
  omega

/-- Removing zero-contributing endpoints on `[10 ^ k, 10 ^ (k + 1)]` reduces the even
contribution sum to `[10 * Nat.repunit 10 k + 2, 10 ^ (k + 1) - 2]`. -/
theorem evenContribSum_pow_ten_eq (k : ℕ) :
    evenContribSum (10 ^ k) (10 ^ (k + 1)) =
      evenContribSum (10 * Nat.repunit 10 k + 2) (10 ^ (k + 1) - 2) := by
  have hpow : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have h1 : 10 ^ k ≤ 10 ^ (k + 1) - 2 := by rw [pow_succ']; omega
  have h2 : 10 ^ (k + 1) - 2 ≤ 10 ^ (k + 1) := Nat.sub_le _ _
  rw [evenContribSum_split h1 h2, evenContribSum_pow_ten_sub_two_eq]
  have hzero : evenContribSum (10 ^ (k + 1) - 2 + 1) (10 ^ (k + 1)) = 0 := by
    refine evenContribSum_eq_zero_of_forall fun p hp hev ↦ ?_
    simp only [mem_Icc] at hp
    have hp_eq : p = 10 ^ (k + 1) := by
      rcases hev with ⟨m, hm⟩
      rcases even_pow_ten (Nat.succ_pos k) with ⟨q, hq⟩
      omega
    rw [hp_eq, pow_succ', digitProd_ten_mul]
  rw [hzero, add_zero]

/-! ### Leading-digit block scaling and power-of-ten block sums -/

/-- Exact evaluation `a(n) = n * (n + 1)` for single-digit even numbers (`n ≤ 4`). -/
theorem evenSigmaProd_of_le_four {n : ℕ} (hn : n ≤ 4) :
    evenSigmaProd n = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [evenSigmaProd_succ, ih (by omega), digitProd_of_lt_ten (by omega)]
    ring

/-- Factoring the leading digit `d` out of `evenContribSum (d * 10 ^ m) (d * 10 ^ m + r)`. -/
theorem evenContribSum_mul_pow_ten_add {m d r : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd9 : d < 10)
    (hr : r < 10 ^ m) :
    evenContribSum (d * 10 ^ m) (d * 10 ^ m + r) = d * evenContribSum (10 ^ (m - 1)) r := by
  rw [evenContribSum_def, evenContribSum_def, Finset.mul_sum]
  have h10m : Even (d * 10 ^ m) := (even_pow_ten hm).mul_left d
  have hbij : ∑ p ∈ (Icc (d * 10 ^ m) (d * 10 ^ m + r)).filter Even, digitProd p =
      ∑ t ∈ (Icc 0 r).filter Even, digitProd (d * 10 ^ m + t) := by
    refine (Finset.sum_nbij (fun t ↦ d * 10 ^ m + t) ?_ ?_ ?_ ?_).symm
    · intro t ht
      simp only [mem_filter, mem_Icc] at ht ⊢
      exact ⟨⟨by omega, by omega⟩, h10m.add ht.2⟩
    · intro t₁ _ t₂ _ h
      dsimp only at h
      omega
    · intro p hp
      simp only [mem_coe, mem_filter, mem_Icc] at hp
      refine ⟨p - d * 10 ^ m, ?_, ?_⟩
      · simp only [mem_coe, mem_filter, mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rcases h10m with ⟨a, ha⟩
        rcases hp.2 with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      · dsimp only; omega
    · intro t _
      rfl
  rw [hbij]
  have hcongr : ∑ t ∈ (Icc 0 r).filter Even, digitProd (d * 10 ^ m + t) =
      ∑ t ∈ (Icc 0 r).filter Even, if t < 10 ^ (m - 1) then 0 else d * digitProd t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [mem_filter, mem_Icc] at ht
    have hlt : t < 10 ^ m := by omega
    rw [digitProd_mul_pow_ten_add hd1 hd9 hlt]
    simp [show m ≠ 0 by omega]
  rw [hcongr]
  have hsub : (Icc (10 ^ (m - 1)) r).filter Even ⊆ (Icc 0 r).filter Even := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht ⊢
    exact ⟨⟨Nat.zero_le t, ht.1.2⟩, ht.2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [mem_filter, mem_Icc] at ht
    have hge : ¬ t < 10 ^ (m - 1) := by omega
    simp [hge]
  · intro t ht hnot
    simp only [mem_filter, mem_Icc] at ht hnot
    have hlt : t < 10 ^ (m - 1) := by
      by_contra hge
      exact hnot ⟨⟨by omega, ht.1.2⟩, ht.2⟩
    simp [hlt]

/-- Single leading-digit block identity: for `1 ≤ d < 10`, the even contribution sum over the
`d`-block `[d * 10 ^ (k + 1), (d + 1) * 10 ^ (k + 1) - 2]` equals `d` times the `k`-th repunit
block sum. -/
theorem evenContribSum_digit_block {k d : ℕ} (hd1 : 1 ≤ d) (hd9 : d < 10) :
    evenContribSum (d * 10 ^ (k + 1)) ((d + 1) * 10 ^ (k + 1) - 2) =
      d * evenContribSum (10 * Nat.repunit 10 k + 2) (10 ^ (k + 1) - 2) := by
  have hpow : 2 ≤ 10 ^ (k + 1) := by
    have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    rw [pow_succ']
    omega
  have hhi : (d + 1) * 10 ^ (k + 1) - 2 = d * 10 ^ (k + 1) + (10 ^ (k + 1) - 2) := by
    rw [add_mul, one_mul]
    omega
  rw [hhi, evenContribSum_mul_pow_ten_add (by omega : 1 ≤ k + 1) hd1 hd9 (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [evenContribSum_pow_ten_sub_two_eq k]

private lemma evenContribSum_pow_ten_sub_one_eq {m : ℕ} (hm : 1 ≤ m) :
    evenContribSum (10 ^ (m - 1)) (10 ^ m - 1) = evenContribSum (10 ^ (m - 1)) (10 ^ m - 2) := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hpow : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    have hle : 10 ^ k ≤ 10 ^ (k + 1) - 2 := by rw [pow_succ']; omega
    have hsucc : 10 ^ (k + 1) - 1 = (10 ^ (k + 1) - 2) + 1 := by rw [pow_succ']; omega
    rw [hsucc]
    exact evenContribSum_succ_of_odd hle (by rw [← hsucc]; exact odd_pow_ten_sub_one (by omega))

private lemma evenContribSum_blocks_sum {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ 9) :
    evenContribSum (10 ^ m) ((t + 1) * 10 ^ m - 1) =
      (∑ d ∈ Icc 1 t, d) * evenContribSum (10 ^ (m - 1)) (10 ^ m - 2) := by
  have hpow : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
  induction t with
  | zero =>
    rw [zero_add, one_mul, evenContribSum_of_gt (by omega)]
    simp
  | succ t ih =>
    have hstep : evenContribSum ((t + 1) * 10 ^ m) ((t + 2) * 10 ^ m - 1) =
        (t + 1) * evenContribSum (10 ^ (m - 1)) (10 ^ m - 2) := by
      have hhi : (t + 2) * 10 ^ m - 1 = (t + 1) * 10 ^ m + (10 ^ m - 1) := by
        have hmul : (t + 2) * 10 ^ m = (t + 1) * 10 ^ m + 10 ^ m := by ring
        omega
      rw [hhi, evenContribSum_mul_pow_ten_add hm (by omega) (by omega) (by omega),
        evenContribSum_pow_ten_sub_one_eq hm]
    have hIcc : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [zero_add, one_mul] at hstep ⊢
      rw [hstep, hIcc, sum_insert (by simp)]
      simp
    · have h1 : 10 ^ m ≤ (t + 1) * 10 ^ m - 1 := by
        have hmul : 2 * 10 ^ m ≤ (t + 1) * 10 ^ m := Nat.mul_le_mul_right _ (by omega)
        omega
      have h2 : (t + 1) * 10 ^ m - 1 ≤ (t + 2) * 10 ^ m - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
      have hmid : (t + 1) * 10 ^ m - 1 + 1 = (t + 1) * 10 ^ m := by
        have : 1 ≤ (t + 1) * 10 ^ m := Nat.mul_pos (by omega) hpow
        omega
      rw [evenContribSum_split h1 h2, hmid, ih (by omega), hstep, hIcc, sum_insert (by simp)]
      ring

/-- For every `k : ℕ`, the sum of digit products of even integers from `10 * Nat.repunit 10 k + 2`
to `10 ^ (k + 1) - 2` equals `4 * 5 ^ (k + 1) * 9 ^ k`. -/
theorem evenContribSum_repunit_block (k : ℕ) :
    evenContribSum (10 * Nat.repunit 10 k + 2) (10 ^ (k + 1) - 2) = 4 * 5 ^ (k + 1) * 9 ^ k := by
  induction k with
  | zero =>
    have hbase : evenContribSum 2 8 = 20 := by
      have h8 : (8 : ℕ) = 2 * 4 := by norm_num
      rw [h8, evenContribSum_two_eq, evenSigmaProd_of_le_four le_rfl]
    simpa [Nat.repunit_zero] using hbase
  | succ k ih =>
    rw [← evenContribSum_pow_ten_sub_two_eq (k + 1)]
    have hpow : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow (k + 1) 10 (by norm_num)
    have h10 : 10 ^ (k + 2) = 10 * 10 ^ (k + 1) := pow_succ' 10 (k + 1)
    have hle : 10 ^ (k + 1) ≤ 10 ^ (k + 2) - 2 := by omega
    have hsucc : (9 + 1) * 10 ^ (k + 1) - 1 = (10 ^ (k + 2) - 2) + 1 := by omega
    have hodd : Odd ((10 ^ (k + 2) - 2) + 1) := by
      have heq : (10 ^ (k + 2) - 2) + 1 = 10 ^ (k + 2) - 1 := by omega
      rw [heq]
      exact odd_pow_ten_sub_one (by omega)
    rw [← evenContribSum_succ_of_odd hle hodd, ← hsucc,
      evenContribSum_blocks_sum (by omega : 1 ≤ k + 1) le_rfl]
    simp only [Nat.add_sub_cancel]
    rw [evenContribSum_pow_ten_sub_two_eq k, ih]
    have hsum : ∑ d ∈ Icc 1 9, d = 45 := by decide
    rw [hsum]
    ring

/-- Equivalent power-of-ten block sum on `[10 ^ k, 10 ^ (k + 1) - 2]`. -/
theorem evenContribSum_pow_ten_block (k : ℕ) :
    evenContribSum (10 ^ k) (10 ^ (k + 1) - 2) = 4 * 5 ^ (k + 1) * 9 ^ k := by
  rw [evenContribSum_pow_ten_sub_two_eq, evenContribSum_repunit_block]

/-- Explicit values of the first four even power-of-ten blocks (`k = 0, 1, 2, 3`). -/
theorem evenContribSum_table_values :
    evenContribSum 2 8 = 20 ∧
      evenContribSum 12 98 = 900 ∧
      evenContribSum 112 998 = 40500 ∧
      evenContribSum 1112 9998 = 1822500 := by
  have h0 := evenContribSum_repunit_block 0
  have h1 := evenContribSum_repunit_block 1
  have h2 := evenContribSum_repunit_block 2
  have h3 := evenContribSum_repunit_block 3
  norm_num [Nat.repunit_succ', Nat.repunit_zero] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-! ### Cumulative block sums -/

/-- Identification of `evenSigmaProd (5 * 10 ^ m - 1)` with the even contribution sum
`evenContribSum 2 (10 ^ (m + 1) - 2)`. -/
theorem evenSigmaProd_five_mul_pow_sub_one_eq_contrib (m : ℕ) :
    evenSigmaProd (5 * 10 ^ m - 1) = evenContribSum 2 (10 ^ (m + 1) - 2) := by
  have hpow : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
  have h2 : 2 * (5 * 10 ^ m - 1) = 10 ^ (m + 1) - 2 := by rw [pow_succ']; omega
  rw [← evenContribSum_two_eq, h2]

private lemma evenContribSum_two_pow_ten_sub_two_succ (m : ℕ) :
    evenContribSum 2 (10 ^ (m + 2) - 2) =
      evenContribSum 2 (10 ^ (m + 1) - 2) + 4 * 5 ^ (m + 2) * 9 ^ (m + 1) := by
  have hpow : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by norm_num)
  have h10 : 10 ≤ 10 ^ (m + 1) := by rw [pow_succ']; omega
  have h10' : 10 ^ (m + 2) = 10 * 10 ^ (m + 1) := pow_succ' 10 (m + 1)
  have h1 : 2 ≤ 10 ^ (m + 1) - 1 := by omega
  have h2 : 10 ^ (m + 1) - 1 ≤ 10 ^ (m + 2) - 2 := by omega
  have hmid : 10 ^ (m + 1) - 1 + 1 = 10 ^ (m + 1) := by omega
  rw [evenContribSum_split h1 h2, hmid, evenContribSum_pow_ten_block (m + 1)]
  have hsucc : 10 ^ (m + 1) - 1 = (10 ^ (m + 1) - 2) + 1 := by omega
  rw [hsucc, evenContribSum_succ_of_odd (by omega)
    (by rw [← hsucc]; exact odd_pow_ten_sub_one (Nat.succ_pos m))]

/-- Natural-number form of the cumulative block sum:
`11 * a(5 * 10 ^ m - 1) = 5 * (45 ^ (m + 1) - 1)`. -/
theorem eleven_mul_evenSigmaProd_five_mul_pow_sub_one (m : ℕ) :
    11 * evenSigmaProd (5 * 10 ^ m - 1) = 5 * (45 ^ (m + 1) - 1) := by
  rw [evenSigmaProd_five_mul_pow_sub_one_eq_contrib]
  induction m with
  | zero =>
    have h0 : evenContribSum 2 (10 ^ 1 - 2) = 20 := evenContribSum_table_values.1
    rw [h0]
    norm_num
  | succ m ih =>
    rw [evenContribSum_two_pow_ten_sub_two_succ, mul_add, ih]
    have h45a : 1 ≤ 45 ^ (m + 1) := Nat.one_le_pow (m + 1) 45 (by norm_num)
    have h45b : 1 ≤ 45 ^ (m + 2) := Nat.one_le_pow (m + 2) 45 (by norm_num)
    zify [h45a, h45b]
    rw [show (45 : ℤ) = 5 * 9 by norm_num, mul_pow, mul_pow]
    ring

/-- Real-valued cumulative block sum `a(5 * 10 ^ m - 1) = (5 / 11) * (45 ^ (m + 1) - 1)`. -/
theorem evenSigmaProd_five_mul_pow_sub_one_real (m : ℕ) :
    (evenSigmaProd (5 * 10 ^ m - 1) : ℝ) = (5 / 11 : ℝ) * ((45 : ℝ) ^ (m + 1) - 1) := by
  have h := eleven_mul_evenSigmaProd_five_mul_pow_sub_one m
  have h45 : 1 ≤ 45 ^ (m + 1) := Nat.one_le_pow (m + 1) 45 (by norm_num)
  have hR : (11 : ℝ) * (evenSigmaProd (5 * 10 ^ m - 1) : ℝ) =
      (5 : ℝ) * ((45 : ℝ) ^ (m + 1) - 1) := by
    have hcast : ((11 * evenSigmaProd (5 * 10 ^ m - 1) : ℕ) : ℝ) =
        ((5 * (45 ^ (m + 1) - 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h45] at hcast
    exact hcast
  linarith

/-- Real-valued cumulative block sum on `[2, 10 ^ m - 2]` for `m ≥ 1`. -/
theorem evenContribSum_two_pow_ten_sub_two_real (m : ℕ) (hm : 1 ≤ m) :
    (evenContribSum 2 (10 ^ m - 2) : ℝ) = (5 / 11 : ℝ) * ((45 : ℝ) ^ m - 1) := by
  cases m with
  | zero => omega
  | succ m =>
    rw [← evenSigmaProd_five_mul_pow_sub_one_eq_contrib m]
    exact evenSigmaProd_five_mul_pow_sub_one_real m

/-! ### Leading-digit block recursion -/

private lemma two_mul_sum_Icc_one (t : ℕ) : 2 * ∑ j ∈ Icc 1 t, j = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hIcc : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert (by simp), mul_add, ih]
    ring

/-- Leading-digit recursion for `evenSigmaProd`: splitting `2n = d * 10 ^ m + r` (with `m ≥ 1`,
`1 ≤ d < 10`, `r < 10 ^ m`, `r` even) decomposes `a(n)` into the `< 10 ^ m` cumulative sum, the
`d - 1` completed leading-digit blocks, and `d` times the `r`-remainder block. -/
theorem evenSigmaProd_mul_pow_ten_add {m d r : ℕ} (hm : 1 ≤ m) (hd1 : 1 ≤ d) (hd9 : d < 10)
    (hr : r < 10 ^ m) (hrev : Even r) :
    (evenSigmaProd ((d * 10 ^ m + r) / 2) : ℝ) =
      (5 / 11 : ℝ) * ((45 : ℝ) ^ m - 1) +
        (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (45 : ℝ) ^ m +
        (d : ℝ) *
          (if r < 10 ^ (m - 1) then 0
           else (evenSigmaProd (r / 2) : ℝ) - (5 / 11 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1)) := by
  have h10m : 10 ≤ 10 ^ m := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hm
  have hev : Even (d * 10 ^ m + r) := ((even_pow_ten hm).mul_left d).add hrev
  have h2div : 2 * ((d * 10 ^ m + r) / 2) = d * 10 ^ m + r := by
    rcases hev with ⟨k, hk⟩
    omega
  have hmain : evenSigmaProd ((d * 10 ^ m + r) / 2) = evenContribSum 2 (d * 10 ^ m + r) := by
    rw [← evenContribSum_two_eq, h2div]
  have hsplit1 : evenContribSum 2 (d * 10 ^ m + r) =
      evenContribSum 2 (10 ^ m - 1) + evenContribSum (10 ^ m) (d * 10 ^ m + r) := by
    have hle1 : 2 ≤ 10 ^ m - 1 := by omega
    have hle2 : 10 ^ m - 1 ≤ d * 10 ^ m + r := by
      have : 10 ^ m ≤ d * 10 ^ m := Nat.le_mul_of_pos_left _ hd1
      omega
    have hmid : 10 ^ m - 1 + 1 = 10 ^ m := by omega
    rw [evenContribSum_split hle1 hle2, hmid]
  have hsplit2 : evenContribSum (10 ^ m) (d * 10 ^ m + r) =
      evenContribSum (10 ^ m) (d * 10 ^ m - 1) +
        evenContribSum (d * 10 ^ m) (d * 10 ^ m + r) := by
    rcases eq_or_ne d 1 with rfl | hd2
    · have h0 : evenContribSum (10 ^ m) (10 ^ m - 1) = 0 := evenContribSum_of_gt (by omega)
      rw [one_mul, h0, zero_add]
    · have hle1 : 10 ^ m ≤ d * 10 ^ m - 1 := by
        have : 2 * 10 ^ m ≤ d * 10 ^ m := Nat.mul_le_mul_right _ (by omega)
        omega
      have hle2 : d * 10 ^ m - 1 ≤ d * 10 ^ m + r := by omega
      have hmid : d * 10 ^ m - 1 + 1 = d * 10 ^ m := by
        have : 1 ≤ d * 10 ^ m := Nat.mul_pos hd1 (by omega)
        omega
      rw [evenContribSum_split hle1 hle2, hmid]
  have hterm1 : (evenContribSum 2 (10 ^ m - 1) : ℝ) = (5 / 11 : ℝ) * ((45 : ℝ) ^ m - 1) := by
    have hsucc : 10 ^ m - 1 = (10 ^ m - 2) + 1 := by omega
    rw [hsucc, evenContribSum_succ_of_odd (by omega)
      (by rw [← hsucc]; exact odd_pow_ten_sub_one hm)]
    exact evenContribSum_two_pow_ten_sub_two_real m hm
  have hterm2 : (evenContribSum (10 ^ m) (d * 10 ^ m - 1) : ℝ) =
      (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) * (45 : ℝ) ^ m := by
    have hd_eq : d = (d - 1) + 1 := by omega
    have hblk := evenContribSum_blocks_sum hm (t := d - 1) (by omega)
    rw [← hd_eq] at hblk
    have hm_eq : m - 1 + 1 = m := by omega
    have hpow_blk : evenContribSum (10 ^ (m - 1)) (10 ^ m - 2) = 4 * 5 ^ m * 9 ^ (m - 1) := by
      simpa [hm_eq] using evenContribSum_pow_ten_block (m - 1)
    rw [hpow_blk] at hblk
    have hnat : evenContribSum (10 ^ m) (d * 10 ^ m - 1) =
        (d - 1) * d * (2 * 5 ^ m * 9 ^ (m - 1)) := by
      have h2s := two_mul_sum_Icc_one (d - 1)
      rw [← hd_eq] at h2s
      calc
        evenContribSum (10 ^ m) (d * 10 ^ m - 1)
            = (2 * ∑ j ∈ Icc 1 (d - 1), j) * (2 * 5 ^ m * 9 ^ (m - 1)) := by
              rw [hblk]; ring
        _ = (d - 1) * d * (2 * 5 ^ m * 9 ^ (m - 1)) := by rw [h2s]
    have h45m : (45 : ℝ) ^ m = (5 : ℝ) ^ m * ((9 : ℝ) ^ (m - 1) * 9) := by
      have h9m : (9 : ℝ) ^ m = (9 : ℝ) ^ (m - 1) * 9 := by
        conv_lhs => rw [← hm_eq, pow_succ]
      rw [show (45 : ℝ) = 5 * 9 by norm_num, mul_pow, h9m]
    rw [hnat]
    push_cast [Nat.cast_sub hd1]
    rw [h45m]
    ring
  have hterm3 : (evenContribSum (d * 10 ^ m) (d * 10 ^ m + r) : ℝ) =
      (d : ℝ) *
        (if r < 10 ^ (m - 1) then 0
         else (evenSigmaProd (r / 2) : ℝ) - (5 / 11 : ℝ) * ((45 : ℝ) ^ (m - 1) - 1)) := by
    rw [evenContribSum_mul_pow_ten_add hm hd1 hd9 hr]
    push_cast
    congr 1
    by_cases hlt : r < 10 ^ (m - 1)
    · simp only [hlt, ↓reduceIte]
      rw [evenContribSum_of_gt hlt]
      simp
    · simp only [hlt, ↓reduceIte]
      have h2r : 2 * (r / 2) = r := by
        rcases hrev with ⟨k, hk⟩
        omega
      have hle : 10 ^ (m - 1) ≤ r := by omega
      rcases eq_or_ne m 1 with rfl | hm2
      · simp only [Nat.sub_self, pow_zero] at hle
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, sub_zero]
        have h1r : evenContribSum 1 r = evenSigmaProd (r / 2) := by
          rw [evenContribSum_pred_of_odd hle ⟨0, rfl⟩, ← evenContribSum_two_eq, h2r]
        rw [h1r]
      · have hm1 : 1 ≤ m - 1 := by omega
        have h10m1 : 10 ≤ 10 ^ (m - 1) := by
          simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 10) hm1
        have hsplitr : evenSigmaProd (r / 2) =
            evenContribSum 2 (10 ^ (m - 1) - 1) + evenContribSum (10 ^ (m - 1)) r := by
          rw [← evenContribSum_two_eq, h2r]
          have hmid : 10 ^ (m - 1) - 1 + 1 = 10 ^ (m - 1) := by omega
          rw [evenContribSum_split (by omega : 2 ≤ 10 ^ (m - 1) - 1) (by omega), hmid]
        have hsucc : 10 ^ (m - 1) - 1 = (10 ^ (m - 1) - 2) + 1 := by omega
        rw [hsucc, evenContribSum_succ_of_odd (by omega)
          (by rw [← hsucc]; exact odd_pow_ten_sub_one hm1)] at hsplitr
        have hcast : (evenSigmaProd (r / 2) : ℝ) =
            (evenContribSum 2 (10 ^ (m - 1) - 2) : ℝ) +
              (evenContribSum (10 ^ (m - 1)) r : ℝ) := by
          exact_mod_cast hsplitr
        rw [evenContribSum_two_pow_ten_sub_two_real (m - 1) hm1] at hcast
        linarith
  have hcast : (evenSigmaProd ((d * 10 ^ m + r) / 2) : ℝ) =
      (evenContribSum 2 (10 ^ m - 1) : ℝ) +
        (evenContribSum (10 ^ m) (d * 10 ^ m - 1) : ℝ) +
        (evenContribSum (d * 10 ^ m) (d * 10 ^ m + r) : ℝ) := by
    have hnat : evenSigmaProd ((d * 10 ^ m + r) / 2) =
        evenContribSum 2 (10 ^ m - 1) + evenContribSum (10 ^ m) (d * 10 ^ m - 1) +
          evenContribSum (d * 10 ^ m) (d * 10 ^ m + r) := by
      rw [hmain, hsplit1, hsplit2, add_assoc]
    exact_mod_cast hnat
  rw [hcast, hterm1, hterm2, hterm3]

/-! ### Closed formula for the even sequence -/

/-- Single-digit closed formula `C(2 → a₀) = a₀ ^ 2 / 4 + a₀ / 2` for an even base-10 digit
`a₀`. -/
theorem evenContribSum_two_even_digit {a₀ : ℕ} (ha₀ : a₀ < 10) (hev : Even a₀) :
    (evenContribSum 2 a₀ : ℝ) = ((a₀ : ℝ) ^ 2) / 4 + (a₀ : ℝ) / 2 := by
  rcases hev with ⟨n, rfl⟩
  have h2n : n + n = 2 * n := by omega
  rw [h2n, evenContribSum_two_eq, evenSigmaProd_of_le_four (by omega)]
  push_cast
  ring

private lemma sum_digits_lt_pow_ten {a : ℕ → ℕ} {m : ℕ} (ha : ∀ k < m, a k < 10) :
    ∑ k ∈ range m, a k * 10 ^ k < 10 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h1 : ∑ k ∈ range m, a k * 10 ^ k < 10 ^ m := ih (fun k hk ↦ ha k (by omega))
    have h2 : a m ≤ 9 := by have := ha m (by omega); omega
    have h3 : a m * 10 ^ m ≤ 9 * 10 ^ m := Nat.mul_le_mul_right _ h2
    rw [pow_succ']
    omega

private lemma sum_digits_eq_ten_mul_add (a : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ range (m + 1), a k * 10 ^ k =
      10 * (∑ k ∈ range m, a (k + 1) * 10 ^ k) + a 0 := by
  rw [Finset.sum_range_succ' (fun k ↦ a k * 10 ^ k) m, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  ring

private lemma even_sum_digits_iff (a : ℕ → ℕ) (m : ℕ) :
    Even (∑ k ∈ range (m + 1), a k * 10 ^ k) ↔ Even (a 0) := by
  rw [sum_digits_eq_ten_mul_add]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q - 5 * ∑ k ∈ range m, a (k + 1) * 10 ^ k, by omega⟩
  · rintro ⟨q, hq⟩
    exact ⟨5 * (∑ k ∈ range m, a (k + 1) * 10 ^ k) + q, by omega⟩

/-- Closed formula for `evenSigmaProd n` from any valid base-10 digit expansion
`2 * n = ∑ k ∈ range (m + 1), a k * 10 ^ k` with nonzero leading digit `a m` and even `a 0`. -/
theorem evenSigmaProd_closed_formula_of_sum {n m : ℕ} {a : ℕ → ℕ}
    (hsum : 2 * n = ∑ k ∈ range (m + 1), a k * 10 ^ k)
    (hdig : ∀ k ≤ m, a k < 10) (hm_ne : a m ≠ 0) (ha0 : Even (a 0)) :
    (evenSigmaProd n : ℝ) =
      (5 / 11 : ℝ) * ((45 : ℝ) ^ m - 1) +
        ∑ k ∈ Icc 1 m,
          (∏ j ∈ Ioc k m, (a j : ℝ)) *
            (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) +
        (∏ i ∈ Icc 1 m, (a i : ℝ)) * (((a 0 : ℝ) ^ 2) / 4 + (a 0 : ℝ) / 2) := by
  induction m generalizing n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one] at hsum
    have hn4 : n ≤ 4 := by have := hdig 0 le_rfl; omega
    rw [evenSigmaProd_of_le_four hn4]
    simp only [pow_zero, sub_self, mul_zero, zero_add, Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      sum_empty, prod_empty, one_mul]
    have ha0_eq : (a 0 : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hsum.symm
    rw [ha0_eq]
    push_cast
    ring
  | succ m ih =>
    set r : ℕ := ∑ k ∈ range (m + 1), a k * 10 ^ k
    have hsplit : 2 * n = a (m + 1) * 10 ^ (m + 1) + r := by
      rw [hsum, sum_range_succ, add_comm]
    have hn_eq : n = (a (m + 1) * 10 ^ (m + 1) + r) / 2 := by omega
    have hd1 : 1 ≤ a (m + 1) := Nat.pos_of_ne_zero hm_ne
    have hd9 : a (m + 1) < 10 := hdig (m + 1) le_rfl
    have hr_lt : r < 10 ^ (m + 1) := sum_digits_lt_pow_ten (fun k hk ↦ hdig k (by omega))
    have hrev : Even r := (even_sum_digits_iff a m).mpr ha0
    rw [hn_eq, evenSigmaProd_mul_pow_ten_add (by omega : 1 ≤ m + 1) hd1 hd9 hr_lt hrev]
    simp only [Nat.add_sub_cancel]
    have hIcc_sum :
        ∑ k ∈ Icc 1 (m + 1),
          (∏ j ∈ Ioc k (m + 1), (a j : ℝ)) *
            (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) =
        (2 / 9 : ℝ) * (a (m + 1) : ℝ) * ((a (m + 1) : ℝ) - 1) * (45 : ℝ) ^ (m + 1) +
          (a (m + 1) : ℝ) *
            ∑ k ∈ Icc 1 m,
              (∏ j ∈ Ioc k m, (a j : ℝ)) *
                (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) := by
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, sum_insert (by simp)]
      have htop :
          (∏ j ∈ Ioc (m + 1) (m + 1), (a j : ℝ)) *
            (2 * (5 : ℝ) ^ (m + 1) * (9 : ℝ) ^ m * (a (m + 1) : ℝ) * ((a (m + 1) : ℝ) - 1)) =
          (2 / 9 : ℝ) * (a (m + 1) : ℝ) * ((a (m + 1) : ℝ) - 1) * (45 : ℝ) ^ (m + 1) := by
        rw [Ioc_self, prod_empty, one_mul, show (45 : ℝ) = 5 * 9 by norm_num, mul_pow, pow_succ]
        ring
      have hrest :
          ∑ k ∈ Icc 1 m,
            (∏ j ∈ Ioc k (m + 1), (a j : ℝ)) *
              (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) =
          (a (m + 1) : ℝ) *
            ∑ k ∈ Icc 1 m,
              (∏ j ∈ Ioc k m, (a j : ℝ)) *
                (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [mem_Icc] at hk
        have hIoc : Ioc k (m + 1) = insert (m + 1) (Ioc k m) := by
          ext j
          simp only [mem_Ioc, mem_insert]
          omega
        rw [hIoc, prod_insert (by simp), mul_assoc]
      simp only [Nat.add_sub_cancel]
      rw [htop, hrest]
    have hIcc_prod :
        ∏ i ∈ Icc 1 (m + 1), (a i : ℝ) = (a (m + 1) : ℝ) * ∏ i ∈ Icc 1 m, (a i : ℝ) := by
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, prod_insert (by simp)]
    rw [hIcc_sum, hIcc_prod]
    have hrem :
        (if r < 10 ^ m then (0 : ℝ)
         else (evenSigmaProd (r / 2) : ℝ) - (5 / 11 : ℝ) * ((45 : ℝ) ^ m - 1)) =
        ∑ k ∈ Icc 1 m,
          (∏ j ∈ Ioc k m, (a j : ℝ)) *
            (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) +
          (∏ i ∈ Icc 1 m, (a i : ℝ)) * (((a 0 : ℝ) ^ 2) / 4 + (a 0 : ℝ) / 2) := by
      rcases eq_or_ne (a m) 0 with ham0 | ham_ne
      · have hr_small : r < 10 ^ m := by
          have hr_eq : r = ∑ k ∈ range m, a k * 10 ^ k := by
            simp only [r, sum_range_succ, ham0, zero_mul, add_zero]
          rw [hr_eq]
          exact sum_digits_lt_pow_ten (fun k hk ↦ hdig k (by omega))
        simp only [hr_small, ↓reduceIte]
        have hsum0 :
            ∑ k ∈ Icc 1 m,
              (∏ j ∈ Ioc k m, (a j : ℝ)) *
                (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          simp only [mem_Icc] at hk
          rcases eq_or_lt_of_le hk.2 with rfl | hkm
          · simp [ham0]
          · have hmem : m ∈ Ioc k m := mem_Ioc.mpr ⟨hkm, le_rfl⟩
            rw [Finset.prod_eq_zero hmem (by simp [ham0]), zero_mul]
        have htail0 :
            (∏ i ∈ Icc 1 m, (a i : ℝ)) * (((a 0 : ℝ) ^ 2) / 4 + (a 0 : ℝ) / 2) = 0 := by
          cases m with
          | zero => simp [ham0]
          | succ m' =>
            have hmem : m' + 1 ∈ Icc 1 (m' + 1) := mem_Icc.mpr ⟨Nat.succ_pos m', le_rfl⟩
            rw [Finset.prod_eq_zero hmem (by simp [ham0]), zero_mul]
        rw [hsum0, htail0, add_zero]
      · have hr_ge : ¬ r < 10 ^ m := by
          have hterm : a m * 10 ^ m ≤ r := by
            simp only [r, sum_range_succ]
            omega
          have h1 : 10 ^ m ≤ a m * 10 ^ m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ham_ne)
          omega
        simp only [hr_ge, ↓reduceIte]
        have h2r : 2 * (r / 2) = ∑ k ∈ range (m + 1), a k * 10 ^ k := by
          rcases hrev with ⟨q, hq⟩
          omega
        have hih := ih h2r (fun k hk ↦ hdig k (by omega)) ham_ne
        linarith
    rw [hrem]
    ring

private lemma list_getD_eq_getElem {α : Type*} :
    ∀ (l : List α) (d : α) {k : ℕ} (hk : k < l.length), l.getD k d = l[k]'hk
  | [], _, _, hk => by simp at hk
  | _ :: _, _, 0, _ => rfl
  | _ :: t, d, k + 1, hk => list_getD_eq_getElem t d (Nat.lt_of_succ_lt_succ hk)

private lemma ofDigits_eq_sum_range (b : ℕ) (l : List ℕ) :
    Nat.ofDigits b l = ∑ k ∈ range l.length, l.getD k 0 * b ^ k := by
  induction l with
  | nil => simp
  | cons d t ih =>
    rw [Nat.ofDigits_cons, List.length_cons,
      Finset.sum_range_succ' (fun k ↦ (d :: t).getD k 0 * b ^ k) t.length]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    rw [ih, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Closed formula for `evenSigmaProd n` (`n ≥ 1`) in terms of the base-10 digits
`Nat.digits 10 (2 * n)`. -/
theorem evenSigmaProd_closed_formula {n : ℕ} (hn : 1 ≤ n) :
    let digits := Nat.digits 10 (2 * n)
    let m := digits.length - 1
    let a : ℕ → ℕ := fun k ↦ digits.getD k 0
    (evenSigmaProd n : ℝ) =
      (5 / 11 : ℝ) * ((45 : ℝ) ^ m - 1) +
        ∑ k ∈ Icc 1 m,
          (∏ j ∈ Ioc k m, (a j : ℝ)) *
            (2 * (5 : ℝ) ^ k * (9 : ℝ) ^ (k - 1) * (a k : ℝ) * ((a k : ℝ) - 1)) +
        (∏ i ∈ Icc 1 m, (a i : ℝ)) * (((a 0 : ℝ) ^ 2) / 4 + (a 0 : ℝ) / 2) := by
  intro digits m a
  have h2n : 2 * n ≠ 0 := by omega
  have hne : digits ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h2n
  have hlen : m + 1 = digits.length := by
    have hpos : 0 < digits.length := List.length_pos_iff.mpr hne
    omega
  have hsum : 2 * n = ∑ k ∈ range (m + 1), a k * 10 ^ k := by
    rw [hlen, ← ofDigits_eq_sum_range, Nat.ofDigits_digits]
  have hdig : ∀ k ≤ m, a k < 10 := by
    intro k hk
    have hk' : k < digits.length := by omega
    have hget : a k = digits[k] := list_getD_eq_getElem digits 0 hk'
    rw [hget]
    exact Nat.digits_lt_base (by norm_num) (List.getElem_mem hk')
  have hm_ne : a m ≠ 0 := by
    have hm' : m < digits.length := by omega
    have hget : a m = digits[m] := list_getD_eq_getElem digits 0 hm'
    rw [hget, ← List.getLast_eq_getElem hne]
    exact Nat.getLast_digit_ne_zero 10 h2n
  have ha0 : Even (a 0) := by
    rw [← even_sum_digits_iff a m, ← hsum]
    exact ⟨n, by omega⟩
  exact evenSigmaProd_closed_formula_of_sum hsum hdig hm_ne ha0

/-- Verification of the worked example `a(3567) = 892466` via the closed digit formula. -/
theorem evenSigmaProd_3567 : evenSigmaProd 3567 = 892466 := by
  have h := evenSigmaProd_closed_formula (n := 3567) (by omega)
  have hdig : Nat.digits 10 (2 * 3567) = [4, 3, 1, 7] := by decide
  simp only [hdig, List.length_cons, List.length_nil] at h
  have hR : (evenSigmaProd 3567 : ℝ) = (892466 : ℝ) := by
    rw [h]
    have hIcc13 : Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
    have hIoc13 : Ioc (1 : ℕ) 3 = {2, 3} := by decide
    have hIoc23 : Ioc (2 : ℕ) 3 = {3} := by decide
    have hIoc33 : Ioc (3 : ℕ) 3 = ∅ := by decide
    norm_num [hIcc13, hIoc13, hIoc23, hIoc33]
  exact_mod_cast hR

end Papers.arxiv_2203_07227

end
