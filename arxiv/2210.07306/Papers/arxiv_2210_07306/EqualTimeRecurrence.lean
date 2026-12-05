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


public import Papers.arxiv_2210_07306.BoundaryValues

import Mathlib.Data.Nat.Choose.Basic

/-!
# Feynman Checkers: Equal-Time Three-Term Recurrence Relations

This module formalizes Proposition 3 of `arXiv:2210.07306`
(§2),
establishing the equal-time three-term recurrence relations connecting `(x - 2ε, t)`, `(x, t)`,
and `(x + 2ε, t)` for both `ã_1(x, t, m, ε)` and `ã_2(x, t, m, ε)`.

## Main declarations

- `Papers.arxiv_2210_07306.tildeA1_recurrence`
- `Papers.arxiv_2210_07306.tildeA2_recurrence`

## Source correspondence

- §2, Proposition 3: `tildeA1_recurrence`,
  `tildeA2_recurrence`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_07306

/-! ### Proposition 3: Equal-time three-term recurrences -/

private lemma choose_succ_right_mul_real (n s : ℕ) :
    ((s : ℝ) + 1) * (Nat.choose n (s + 1) : ℝ) =
      ((n : ℝ) - s) * (Nat.choose n s : ℝ) := by
  by_cases h : s ≤ n
  · have hnat := Nat.choose_succ_right_eq n s
    have hcast : ((Nat.choose n (s + 1) * (s + 1) : ℕ) : ℝ) =
        ((Nat.choose n s * (n - s) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub h] at hcast
    linarith
  · have hlt : n < s := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : n < s + 1), Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma add_one_mul_choose_real (n s : ℕ) :
    ((s : ℝ) + 1) * (Nat.choose (n + 1) (s + 1) : ℝ) =
      ((n : ℝ) + 1) * (Nat.choose n s : ℝ) := by
  have hnat := Nat.add_one_mul_choose_eq n s
  have hcast : (((n + 1) * Nat.choose n s : ℕ) : ℝ) =
      ((Nat.choose (n + 1) (s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hcast
  linarith

private lemma mul_choose_pred_real {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (n : ℝ) * (Nat.choose (n - 1) s : ℝ) = ((n : ℝ) - s) * (Nat.choose n s : ℝ) := by
  by_cases h : s ≤ n
  · have hnat := Nat.choose_mul_succ_eq (n - 1) s
    rw [Nat.sub_add_cancel hn] at hnat
    have hcast : ((Nat.choose (n - 1) s * n : ℕ) : ℝ) =
        ((Nat.choose n s * (n - s) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub h] at hcast
    linarith
  · have hlt : n < s := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < s), Nat.choose_eq_zero_of_lt hlt]
    simp

private lemma mul_choose_pred_succ_real {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ((s : ℝ) + 1) * (n : ℝ) * (Nat.choose (n - 1) (s + 1) : ℝ) =
      ((n : ℝ) - s - 1) * ((n : ℝ) - s) * (Nat.choose n s : ℝ) := by
  calc ((s : ℝ) + 1) * (n : ℝ) * (Nat.choose (n - 1) (s + 1) : ℝ)
      = (n : ℝ) * (((s : ℝ) + 1) * (Nat.choose (n - 1) (s + 1) : ℝ)) := by ring
    _ = (n : ℝ) * ((((n - 1 : ℕ) : ℝ) - s) * (Nat.choose (n - 1) s : ℝ)) := by
        rw [choose_succ_right_mul_real]
    _ = ((n : ℝ) - 1 - s) * ((n : ℝ) * (Nat.choose (n - 1) s : ℝ)) := by
        rw [Nat.cast_sub hn]
        push_cast
        ring
    _ = ((n : ℝ) - s - 1) * ((n : ℝ) - s) * (Nat.choose n s : ℝ) := by
        rw [mul_choose_pred_real hn]
        ring

private def sumA1 (a b : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (a + 1), u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ)

private lemma sumA1_eq_sum_range {a b N : ℕ} (hN : a + 1 ≤ N) (u : ℝ) :
    sumA1 a b u = ∑ r ∈ Finset.range N, u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) := by
  refine Finset.sum_subset (Finset.range_mono hN) fun r _ hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr
  rw [Nat.choose_eq_zero_of_lt hr]
  simp

private lemma sumA1_recurrence {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℝ) :
    ((a : ℝ) - b + 1) * (((a : ℝ) - b - 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) *
        sumA1 (a - 1) (b + 1) (-m ^ 2) +
      ((a : ℝ) - b - 1) * (((a : ℝ) - b + 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) *
        sumA1 (a + 1) (b - 1) (-m ^ 2) =
      2 * ((a : ℝ) - b) *
        ((1 + 2 * m ^ 2) * (((a : ℝ) - b) ^ 2 - 1) - ((a : ℝ) + b + 1) ^ 2) *
        sumA1 a b (-m ^ 2) := by
  set u : ℝ := -m ^ 2
  set N : ℕ := a + b + 2
  have h1 : a - 1 + 1 ≤ N := by omega
  have h2 : a + 1 + 1 ≤ N := by omega
  have h3 : a + 1 ≤ N := by omega
  rw [sumA1_eq_sum_range h1, sumA1_eq_sum_range h2, sumA1_eq_sum_range h3]
  have hm : 1 + 2 * m ^ 2 = 1 - 2 * u := by simp [u]
  rw [hm]
  have hshift : u * ∑ r ∈ Finset.range N, u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) =
      ∑ r ∈ Finset.range N,
        if r = 0 then 0 else u ^ r * (Nat.choose a (r - 1) : ℝ) * (Nat.choose b (r - 1) : ℝ) := by
    rw [Finset.mul_sum]
    have hpad : ∑ r ∈ Finset.range N, u * (u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ)) =
        ∑ r ∈ Finset.range (N + 1),
          if r = 0 then 0 else
            u ^ r * (Nat.choose a (r - 1) : ℝ) * (Nat.choose b (r - 1) : ℝ) := by
      conv_rhs => rw [Finset.sum_range_succ', ite_eq_left (rfl : 0 = 0), add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel, pow_succ']
      ring
    rw [hpad, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : a < N - 1)]
    simp
  have h_rhs_split :
      2 * ((a : ℝ) - b) *
          ((1 - 2 * u) * (((a : ℝ) - b) ^ 2 - 1) - ((a : ℝ) + b + 1) ^ 2) *
          ∑ r ∈ Finset.range N, u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) =
        2 * ((a : ℝ) - b) * (((a : ℝ) - b) ^ 2 - 1 - ((a : ℝ) + b + 1) ^ 2) *
          (∑ r ∈ Finset.range N, u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ)) -
          4 * ((a : ℝ) - b) * (((a : ℝ) - b) ^ 2 - 1) *
            (u * ∑ r ∈ Finset.range N, u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ)) := by
    ring
  rw [h_rhs_split, hshift, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases r with
  | zero =>
    simp
    ring
  | succ s =>
    rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
    have hs0 : (s : ℝ) + 1 ≠ 0 := by positivity
    have hsq : ((s : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hs0
    apply mul_right_cancel₀ hsq
    have h_l1 : (((a : ℝ) - b - 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) =
        -4 * (a : ℝ) * ((b : ℝ) + 1) := by ring
    have h_l2 : (((a : ℝ) - b + 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) =
        -4 * ((a : ℝ) + 1) * (b : ℝ) := by ring
    have h_r1 : (((a : ℝ) - b) ^ 2 - 1 - ((a : ℝ) + b + 1) ^ 2) =
        -2 * (2 * (a : ℝ) * b + a + b + 1) := by ring
    calc ((((a : ℝ) - b + 1) * (((a : ℝ) - b - 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) *
            (u ^ (s + 1) * (Nat.choose (a - 1) (s + 1) : ℝ) *
              (Nat.choose (b + 1) (s + 1) : ℝ)) +
          ((a : ℝ) - b - 1) * (((a : ℝ) - b + 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) *
            (u ^ (s + 1) * (Nat.choose (a + 1) (s + 1) : ℝ) *
              (Nat.choose (b - 1) (s + 1) : ℝ))) * ((s : ℝ) + 1) ^ 2)
        = -4 * ((a : ℝ) - b + 1) * ((b : ℝ) + 1) * u ^ (s + 1) *
            (((s : ℝ) + 1) * (a : ℝ) * (Nat.choose (a - 1) (s + 1) : ℝ)) *
            (((s : ℝ) + 1) * (Nat.choose (b + 1) (s + 1) : ℝ)) +
          -4 * ((a : ℝ) - b - 1) * ((a : ℝ) + 1) * u ^ (s + 1) *
            (((s : ℝ) + 1) * (Nat.choose (a + 1) (s + 1) : ℝ)) *
            (((s : ℝ) + 1) * (b : ℝ) * (Nat.choose (b - 1) (s + 1) : ℝ)) := by
          rw [h_l1, h_l2]; ring
      _ = -4 * ((a : ℝ) - b + 1) * ((b : ℝ) + 1) * u ^ (s + 1) *
            (((a : ℝ) - s - 1) * ((a : ℝ) - s) * (Nat.choose a s : ℝ)) *
            (((b : ℝ) + 1) * (Nat.choose b s : ℝ)) +
          -4 * ((a : ℝ) - b - 1) * ((a : ℝ) + 1) * u ^ (s + 1) *
            (((a : ℝ) + 1) * (Nat.choose a s : ℝ)) *
            (((b : ℝ) - s - 1) * ((b : ℝ) - s) * (Nat.choose b s : ℝ)) := by
          rw [mul_choose_pred_succ_real ha, add_one_mul_choose_real b s,
            add_one_mul_choose_real a s, mul_choose_pred_succ_real hb]
      _ = 2 * ((a : ℝ) - b) * (((a : ℝ) - b) ^ 2 - 1 - ((a : ℝ) + b + 1) ^ 2) *
            u ^ (s + 1) * (((a : ℝ) - s) * (Nat.choose a s : ℝ)) *
            (((b : ℝ) - s) * (Nat.choose b s : ℝ)) -
          4 * ((a : ℝ) - b) * (((a : ℝ) - b) ^ 2 - 1) *
            (u ^ (s + 1) * (Nat.choose a s : ℝ) * (Nat.choose b s : ℝ)) *
            ((s : ℝ) + 1) ^ 2 := by
          rw [h_r1]; ring
      _ = (2 * ((a : ℝ) - b) * (((a : ℝ) - b) ^ 2 - 1 - ((a : ℝ) + b + 1) ^ 2) *
            (u ^ (s + 1) * (Nat.choose a (s + 1) : ℝ) * (Nat.choose b (s + 1) : ℝ)) -
          4 * ((a : ℝ) - b) * (((a : ℝ) - b) ^ 2 - 1) *
            (u ^ (s + 1) * (Nat.choose a s : ℝ) * (Nat.choose b s : ℝ))) *
          ((s : ℝ) + 1) ^ 2 := by
          rw [← choose_succ_right_mul_real a s, ← choose_succ_right_mul_real b s]; ring

private def sumA2 (a b : ℕ) (u : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (min a (b + 1)),
    u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ)

private lemma sumA2_eq_sum_range {a b N : ℕ} (hN : a + 1 ≤ N) (u : ℝ) :
    sumA2 a b u = ∑ r ∈ Finset.range N,
      if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ) := by
  have hsub : Finset.Icc 1 (min a (b + 1)) ⊆ Finset.range N := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  calc sumA2 a b u
      = ∑ r ∈ Finset.Icc 1 (min a (b + 1)),
          if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        rw [ite_eq_right (by omega)]
    _ = ∑ r ∈ Finset.range N,
          if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ) := by
        refine Finset.sum_subset hsub fun r _ hnot ↦ ?_
        rw [Finset.mem_Icc] at hnot
        by_cases hr0 : r = 0
        · simp [hr0]
        · rw [ite_eq_right hr0]
          have hlt : min a (b + 1) < r := by omega
          rcases min_lt_iff.mp hlt with h1 | h2
          · rw [Nat.choose_eq_zero_of_lt h1]; simp
          · rw [Nat.choose_eq_zero_of_lt (by omega : b < r - 1)]; simp

private lemma sumA2_recurrence {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (m : ℝ) :
    ((a : ℝ) - b) * (((a : ℝ) - b - 2) ^ 2 - ((a : ℝ) + b + 2) ^ 2) *
        sumA2 (a - 1) (b + 1) (-m ^ 2) +
      ((a : ℝ) - b - 2) * (((a : ℝ) - b) ^ 2 - ((a : ℝ) + b) ^ 2) *
        sumA2 (a + 1) (b - 1) (-m ^ 2) =
      2 * ((a : ℝ) - b - 1) *
        ((1 + 2 * m ^ 2) * (((a : ℝ) - b - 1) ^ 2 - 1) - ((a : ℝ) + b + 1) ^ 2 + 1) *
        sumA2 a b (-m ^ 2) := by
  set u : ℝ := -m ^ 2
  set N : ℕ := a + b + 2
  have h1 : a - 1 + 1 ≤ N := by omega
  have h2 : a + 1 + 1 ≤ N := by omega
  have h3 : a + 1 ≤ N := by omega
  rw [sumA2_eq_sum_range h1, sumA2_eq_sum_range h2, sumA2_eq_sum_range h3]
  have hm : 1 + 2 * m ^ 2 = 1 - 2 * u := by simp [u]
  rw [hm]
  have hshift : u * ∑ r ∈ Finset.range N,
      (if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ)) =
      ∑ r ∈ Finset.range N,
        if r ≤ 1 then 0 else
          u ^ r * (Nat.choose a (r - 1) : ℝ) * (Nat.choose b (r - 2) : ℝ) := by
    rw [Finset.mul_sum]
    have hpad : ∑ r ∈ Finset.range N,
        u * (if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ)) =
        ∑ r ∈ Finset.range (N + 1),
          if r ≤ 1 then 0 else
            u ^ r * (Nat.choose a (r - 1) : ℝ) * (Nat.choose b (r - 2) : ℝ) := by
      conv_rhs => rw [Finset.sum_range_succ', ite_eq_left (by omega : 0 ≤ 1), add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      cases r with
      | zero => simp
      | succ s =>
        rw [ite_eq_right (Nat.succ_ne_zero s), ite_eq_right (by omega : ¬ s + 2 ≤ 1),
          Nat.add_sub_cancel, show s + 1 + 1 - 1 = s + 1 by omega,
          show s + 1 + 1 - 2 = s by omega, pow_succ']
        ring
    rw [hpad, Finset.sum_range_succ, ite_eq_right (by omega : ¬ N ≤ 1),
      Nat.choose_eq_zero_of_lt (by omega : a < N - 1)]
    simp
  have h_rhs_split :
      2 * ((a : ℝ) - b - 1) *
          ((1 - 2 * u) * (((a : ℝ) - b - 1) ^ 2 - 1) - ((a : ℝ) + b + 1) ^ 2 + 1) *
          ∑ r ∈ Finset.range N,
            (if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ)) =
        2 * ((a : ℝ) - b - 1) * (((a : ℝ) - b - 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) *
          (∑ r ∈ Finset.range N,
            if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ)) -
          4 * ((a : ℝ) - b - 1) * (((a : ℝ) - b - 1) ^ 2 - 1) *
            (u * ∑ r ∈ Finset.range N,
              if r = 0 then 0 else u ^ r * (Nat.choose a r : ℝ) * (Nat.choose b (r - 1) : ℝ)) := by
    ring
  rw [h_rhs_split, hshift, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases r with _ | _ | s
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.sub_self,
      Nat.choose_zero_right, Nat.reduceLeDiff, mul_zero, sub_zero, zero_add,
      Nat.choose_one_right]
    rw [Nat.cast_sub ha]
    push_cast
    ring
  · have hne0 : s + 2 ≠ 0 := by omega
    have hgt1 : ¬ s + 2 ≤ 1 := by omega
    rw [ite_eq_right hne0, ite_eq_right hgt1]
    simp only [show s + 2 - 1 = s + 1 by omega]
    have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
    have hs2 : (s : ℝ) + 2 ≠ 0 := by positivity
    have hmul_ne : ((s : ℝ) + 2) ^ 2 * ((s : ℝ) + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hs2) (pow_ne_zero 2 hs1)
    apply mul_right_cancel₀ hmul_ne
    have h_l1 : (((a : ℝ) - b - 2) ^ 2 - ((a : ℝ) + b + 2) ^ 2) =
        -4 * (a : ℝ) * ((b : ℝ) + 2) := by ring
    have h_l2 : (((a : ℝ) - b) ^ 2 - ((a : ℝ) + b) ^ 2) = -4 * (a : ℝ) * (b : ℝ) := by ring
    have h_r1 : (((a : ℝ) - b - 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) =
        -4 * (a : ℝ) * ((b : ℝ) + 1) := by ring
    have ha_s2 : ((s : ℝ) + 2) * (a : ℝ) * (Nat.choose (a - 1) (s + 2) : ℝ) =
        ((a : ℝ) - (s + 1) - 1) * ((a : ℝ) - (s + 1)) * (Nat.choose a (s + 1) : ℝ) := by
      have h := mul_choose_pred_succ_real ha (s + 1)
      push_cast at h
      linear_combination h
    have ha_add : ((s : ℝ) + 2) * (Nat.choose (a + 1) (s + 2) : ℝ) =
        ((a : ℝ) + 1) * (Nat.choose a (s + 1) : ℝ) := by
      have h := add_one_mul_choose_real a (s + 1)
      push_cast at h
      linear_combination h
    have ha_self : ((s : ℝ) + 2) * (Nat.choose a (s + 2) : ℝ) =
        ((a : ℝ) - (s + 1)) * (Nat.choose a (s + 1) : ℝ) := by
      have h := choose_succ_right_mul_real a (s + 1)
      push_cast at h
      linear_combination h
    calc ((((a : ℝ) - b) * (((a : ℝ) - b - 2) ^ 2 - ((a : ℝ) + b + 2) ^ 2) *
            (u ^ (s + 2) * (Nat.choose (a - 1) (s + 2) : ℝ) *
              (Nat.choose (b + 1) (s + 1) : ℝ)) +
          ((a : ℝ) - b - 2) * (((a : ℝ) - b) ^ 2 - ((a : ℝ) + b) ^ 2) *
            (u ^ (s + 2) * (Nat.choose (a + 1) (s + 2) : ℝ) *
              (Nat.choose (b - 1) (s + 1) : ℝ))) *
          (((s : ℝ) + 2) ^ 2 * ((s : ℝ) + 1) ^ 2))
        = -4 * ((a : ℝ) - b) * ((b : ℝ) + 2) * u ^ (s + 2) * ((s : ℝ) + 2) *
            (((s : ℝ) + 2) * (a : ℝ) * (Nat.choose (a - 1) (s + 2) : ℝ)) *
            ((s : ℝ) + 1) * (((s : ℝ) + 1) * (Nat.choose (b + 1) (s + 1) : ℝ)) +
          -4 * ((a : ℝ) - b - 2) * (a : ℝ) * u ^ (s + 2) * ((s : ℝ) + 2) *
            (((s : ℝ) + 2) * (Nat.choose (a + 1) (s + 2) : ℝ)) *
            ((s : ℝ) + 1) * (((s : ℝ) + 1) * (b : ℝ) * (Nat.choose (b - 1) (s + 1) : ℝ)) := by
          rw [h_l1, h_l2]; ring
      _ = -4 * ((a : ℝ) - b) * ((b : ℝ) + 2) * u ^ (s + 2) * ((s : ℝ) + 2) *
            (((a : ℝ) - (s + 1) - 1) * ((a : ℝ) - (s + 1)) * (Nat.choose a (s + 1) : ℝ)) *
            ((s : ℝ) + 1) * (((b : ℝ) + 1) * (Nat.choose b s : ℝ)) +
          -4 * ((a : ℝ) - b - 2) * (a : ℝ) * u ^ (s + 2) * ((s : ℝ) + 2) *
            (((a : ℝ) + 1) * (Nat.choose a (s + 1) : ℝ)) *
            ((s : ℝ) + 1) * (((b : ℝ) - s - 1) * ((b : ℝ) - s) * (Nat.choose b s : ℝ)) := by
          rw [ha_s2, add_one_mul_choose_real b s, ha_add, mul_choose_pred_succ_real hb]
      _ = 2 * ((a : ℝ) - b - 1) * (((a : ℝ) - b - 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) *
            u ^ (s + 2) * ((s : ℝ) + 2) * (((a : ℝ) - (s + 1)) * (Nat.choose a (s + 1) : ℝ)) *
            ((s : ℝ) + 1) * (((b : ℝ) - s) * (Nat.choose b s : ℝ)) -
          4 * ((a : ℝ) - b - 1) * (((a : ℝ) - b - 1) ^ 2 - 1) *
            (u ^ (s + 2) * (Nat.choose a (s + 1) : ℝ) * (Nat.choose b s : ℝ)) *
            (((s : ℝ) + 2) ^ 2 * ((s : ℝ) + 1) ^ 2) := by
          rw [h_r1]; ring
      _ = (2 * ((a : ℝ) - b - 1) * (((a : ℝ) - b - 1) ^ 2 - ((a : ℝ) + b + 1) ^ 2) *
            (u ^ (s + 2) * (Nat.choose a (s + 2) : ℝ) * (Nat.choose b (s + 1) : ℝ)) -
          4 * ((a : ℝ) - b - 1) * (((a : ℝ) - b - 1) ^ 2 - 1) *
            (u ^ (s + 2) * (Nat.choose a (s + 1) : ℝ) * (Nat.choose b s : ℝ))) *
          (((s : ℝ) + 2) ^ 2 * ((s : ℝ) + 1) ^ 2) := by
          rw [← ha_self, ← choose_succ_right_mul_real b s]; ring

private lemma tildeA1_eps1_eq_sumA1 {k t : ℕ} {m : ℝ} (hk : k < t) :
    tildeA1 (-(t : ℤ) + 2 * k + 1 : ℤ) (t : ℝ) m 1 =
      (1 + m ^ 2) ^ (-(t : ℝ) / 2) * m * sumA1 k (t - k - 1) (-m ^ 2) := by
  rw [tildeA1_eps1_eq_sum hk, sumA1]

private lemma tildeA2_eps1_eq_sumA2 {k t : ℕ} {m : ℝ} (hk : k < t) :
    tildeA2 (-(t : ℤ) + 2 * k : ℤ) (t : ℝ) m 1 =
      (1 + m ^ 2) ^ (-(t : ℝ) / 2) * sumA2 k (t - k - 1) (-m ^ 2) := by
  rw [tildeA2_eps1_eq_sum hk, sumA2]
  congr 2
  ext r
  simp only [Finset.mem_Icc]
  omega

private lemma tildeA1_eps1_eq_zero_of_out {y : ℤ} {t : ℕ} (m : ℝ)
    (hy : (t : ℤ) + 1 ≤ y ∨ y ≤ -((t : ℤ) + 1)) :
    tildeA1 y (t : ℝ) m 1 = 0 := by
  rw [tildeA1_def]
  rcases hy with hge | hle
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · have hdiag := waveFunction_diag (m := m) (ε := 1) zero_lt_one (nt := (t : ℤ) + 1) (by omega)
      simp only [mul_one, Int.cast_add, Int.cast_natCast, Int.cast_one] at hdiag ⊢
      rw [hdiag]
      simp
    · have hout := waveFunction_out_of_cone (x := (y : ℝ)) (t := (t : ℝ) + 1) (m := m) (ε := 1)
        zero_lt_one (Or.inl (by exact_mod_cast hgt))
      rw [hout, Complex.zero_re]
  · have hout := waveFunction_out_of_cone (x := (y : ℝ)) (t := (t : ℝ) + 1) (m := m) (ε := 1)
      zero_lt_one (Or.inr (by exact_mod_cast hle))
    rw [hout, Complex.zero_re]

private lemma tildeA2_eps1_eq_zero_of_out {y : ℤ} {t : ℕ} (ht : 1 ≤ t) (m : ℝ)
    (hy : (t : ℤ) < y ∨ y ≤ -(t : ℤ)) :
    tildeA2 y (t : ℝ) m 1 = 0 := by
  rcases hy with hgt | hle
  · rw [tildeA2_def]
    have hout := waveFunction_out_of_cone (x := (y : ℝ) + 1) (t := (t : ℝ) + 1) (m := m) (ε := 1)
      zero_lt_one (Or.inl (by exact_mod_cast (by omega : (t : ℤ) + 1 < y + 1)))
    rw [hout, Complex.zero_im]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · simpa using tildeA2_eps1_neg_diag (m := m) ht
    · by_cases hodd : Odd (y + (t : ℤ))
      · exact tildeA2_eps1_eq_zero_of_odd_add hodd
      · have hle2 : y ≤ -(t : ℤ) - 2 := by
          have hev := Int.not_odd_iff_even.mp hodd
          rcases hev with ⟨q, hq⟩
          omega
        rw [tildeA2_def]
        have hout := waveFunction_out_of_cone (x := (y : ℝ) + 1) (t := (t : ℝ) + 1) (m := m)
          (ε := 1) zero_lt_one (Or.inr (by exact_mod_cast (by omega : y + 1 ≤ -((t : ℤ) + 1))))
        rw [hout, Complex.zero_im]

/-- Equal-time three-term recurrence for `ã_1` (Proposition 3):
for `ε > 0`, `m : ℝ`, and `(nx, nt) ∈ ℤ²` with `0 < nt`,
`(x + ε)((x - ε)² - t²) ã_1(x - 2ε, t, m, ε) + (x - ε)((x + ε)² - t²) ã_1(x + 2ε, t, m, ε)`
`= 2x((1 + 2m²ε²)(x² - ε²) - t²) ã_1(x, t, m, ε)` where `x = nx·ε` and `t = nt·ε`. -/
theorem tildeA1_recurrence {m ε : ℝ} (hε : 0 < ε) {nx nt : ℤ} (hnt : 0 < nt) :
    ((nx : ℝ) * ε + ε) * (((nx : ℝ) * ε - ε) ^ 2 - ((nt : ℝ) * ε) ^ 2) *
        tildeA1 ((nx : ℝ) * ε - 2 * ε) ((nt : ℝ) * ε) m ε +
      ((nx : ℝ) * ε - ε) * (((nx : ℝ) * ε + ε) ^ 2 - ((nt : ℝ) * ε) ^ 2) *
        tildeA1 ((nx : ℝ) * ε + 2 * ε) ((nt : ℝ) * ε) m ε =
      2 * ((nx : ℝ) * ε) *
        ((1 + 2 * m ^ 2 * ε ^ 2) * (((nx : ℝ) * ε) ^ 2 - ε ^ 2) - ((nt : ℝ) * ε) ^ 2) *
        tildeA1 ((nx : ℝ) * ε) ((nt : ℝ) * ε) m ε := by
  rw [tildeA1_eps_scaling hε, tildeA1_eps_scaling hε, tildeA1_eps_scaling hε]
  have hx0 : ((nx : ℝ) * ε) / ε = (nx : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  have hxm : ((nx : ℝ) * ε - 2 * ε) / ε = ((nx - 2 : ℤ) : ℝ) := by
    field_simp [hε.ne']
    push_cast
    ring
  have hxp : ((nx : ℝ) * ε + 2 * ε) / ε = ((nx + 2 : ℤ) : ℝ) := by
    field_simp [hε.ne']
    push_cast
    ring
  have ht0 : ((nt : ℝ) * ε) / ε = (nt : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  rw [hx0, hxm, hxp, ht0]
  have hscale :
      ((nx : ℝ) * ε + ε) * (((nx : ℝ) * ε - ε) ^ 2 - ((nt : ℝ) * ε) ^ 2) *
          tildeA1 ((nx - 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1 +
        ((nx : ℝ) * ε - ε) * (((nx : ℝ) * ε + ε) ^ 2 - ((nt : ℝ) * ε) ^ 2) *
          tildeA1 ((nx + 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1 =
      ε ^ 3 *
        (((nx : ℝ) + 1) * (((nx : ℝ) - 1) ^ 2 - (nt : ℝ) ^ 2) *
            tildeA1 ((nx - 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1 +
          ((nx : ℝ) - 1) * (((nx : ℝ) + 1) ^ 2 - (nt : ℝ) ^ 2) *
            tildeA1 ((nx + 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1) := by ring
  have hscale_r :
      2 * ((nx : ℝ) * ε) *
          ((1 + 2 * m ^ 2 * ε ^ 2) * (((nx : ℝ) * ε) ^ 2 - ε ^ 2) - ((nt : ℝ) * ε) ^ 2) *
          tildeA1 (nx : ℝ) (nt : ℝ) (m * ε) 1 =
      ε ^ 3 *
        (2 * (nx : ℝ) * ((1 + 2 * (m * ε) ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2) *
          tildeA1 (nx : ℝ) (nt : ℝ) (m * ε) 1) := by ring
  rw [hscale, hscale_r]
  congr 1
  obtain ⟨t, ht_eq⟩ := Int.eq_ofNat_of_zero_le hnt.le
  subst ht_eq
  simp only [Int.cast_natCast]
  have ht_pos : 1 ≤ t := by omega
  set M : ℝ := m * ε
  by_cases hev : Even (nx + (t : ℤ))
  · have hev_m : Even ((nx - 2) + (t : ℤ)) := by
      rcases hev with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    have hev_p : Even ((nx + 2) + (t : ℤ)) := by
      rcases hev with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
    rw [tildeA1_eps1_eq_zero_of_even_add hev, tildeA1_eps1_eq_zero_of_even_add hev_m,
      tildeA1_eps1_eq_zero_of_even_add hev_p]
    ring
  · have hodd : Odd (nx + (t : ℤ)) := Int.not_even_iff_odd.mp hev
    by_cases hhigh : (t : ℤ) + 1 ≤ nx
    · rcases eq_or_lt_of_le hhigh with rfl | hgt
      · have h0 : tildeA1 ((t : ℤ) + 1 : ℤ) (t : ℝ) M 1 = 0 :=
          tildeA1_eps1_eq_zero_of_out M (Or.inl (le_refl _))
        have hp : tildeA1 (((t : ℤ) + 1) + 2 : ℤ) (t : ℝ) M 1 = 0 :=
          tildeA1_eps1_eq_zero_of_out M (Or.inl (by omega))
        rw [h0, hp]
        push_cast
        ring
      · have hge3 : (t : ℤ) + 3 ≤ nx := by rcases hodd with ⟨q, hq⟩; omega
        have hm : tildeA1 ((nx - 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
          tildeA1_eps1_eq_zero_of_out M (Or.inl (by omega))
        have h0 : tildeA1 nx (t : ℝ) M 1 = 0 :=
          tildeA1_eps1_eq_zero_of_out M (Or.inl (by omega))
        have hp : tildeA1 ((nx + 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
          tildeA1_eps1_eq_zero_of_out M (Or.inl (by omega))
        rw [hm, h0, hp]
        ring
    · by_cases hlow : nx ≤ -((t : ℤ) + 1)
      · rcases eq_or_lt_of_le hlow with rfl | hlt
        · have h0 : tildeA1 (-((t : ℤ) + 1) : ℤ) (t : ℝ) M 1 = 0 :=
            tildeA1_eps1_eq_zero_of_out M (Or.inr (le_refl _))
          have hm : tildeA1 (-((t : ℤ) + 1) - 2 : ℤ) (t : ℝ) M 1 = 0 :=
            tildeA1_eps1_eq_zero_of_out M (Or.inr (by omega))
          rw [h0, hm]
          push_cast
          ring
        · have hle3 : nx ≤ -((t : ℤ) + 3) := by rcases hodd with ⟨q, hq⟩; omega
          have hm : tildeA1 ((nx - 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
            tildeA1_eps1_eq_zero_of_out M (Or.inr (by omega))
          have h0 : tildeA1 nx (t : ℝ) M 1 = 0 :=
            tildeA1_eps1_eq_zero_of_out M (Or.inr (by omega))
          have hp : tildeA1 ((nx + 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
            tildeA1_eps1_eq_zero_of_out M (Or.inr (by omega))
          rw [hm, h0, hp]
          ring
      · obtain ⟨k, hkt, hnx⟩ : ∃ k : ℕ, k < t ∧ nx = -(t : ℤ) + 2 * k + 1 := by
          rcases hodd with ⟨q, hq⟩
          refine ⟨(nx + t - 1).toNat / 2, ?_, ?_⟩ <;> omega
        subst hnx
        by_cases hk0 : k = 0
        · subst hk0
          by_cases ht1 : t = 1
          · subst ht1
            norm_num
          · have ht2 : 2 ≤ t := by omega
            have hkp : 1 < t := ht2
            have hp_eq : ((-(t : ℤ) + 2 * (0 : ℕ) + 1 + 2 : ℤ) : ℝ) =
                ((-(t : ℤ) + 2 * (1 : ℕ) + 1 : ℤ) : ℝ) := by
              push_cast; ring
            rw [hp_eq, tildeA1_eps1_eq_sumA1 hkp, tildeA1_eps1_eq_sumA1 hkt]
            have hsum0 : sumA1 0 (t - 0 - 1) (-M ^ 2) = 1 := by simp [sumA1]
            have hsum1 : sumA1 1 (t - 1 - 1) (-M ^ 2) = 1 - ((t : ℝ) - 2) * M ^ 2 := by
              simp only [sumA1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
                pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
                Nat.choose_self, Nat.choose_one_right]
              rw [Nat.cast_sub (by omega : 1 ≤ t - 1), Nat.cast_sub ht_pos]
              push_cast
              ring
            rw [hsum0, hsum1]
            have hcoeff0 : (((-(t : ℤ) + 2 * ((0 : ℕ) : ℤ) + 1 : ℤ) : ℝ) + 1) *
                ((((-(t : ℤ) + 2 * ((0 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1) ^ 2 - (t : ℝ) ^ 2) = 0 := by
              push_cast; ring
            calc _ = 0 + (-(t : ℝ) + 1 - 1) * ((-(t : ℝ) + 1 + 1) ^ 2 - (t : ℝ) ^ 2) *
                    ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * M * (1 - ((t : ℝ) - 2) * M ^ 2)) := by
                  congr 1
                  · rw [hcoeff0, zero_mul]
                  · push_cast; ring
              _ = _ := by push_cast; ring
        · by_cases hktop : k + 1 = t
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have ht2 : 2 ≤ t := by omega
            have hkm : k - 1 < t := by omega
            have hm_eq : ((-(t : ℤ) + 2 * (k : ℤ) + 1 - 2 : ℤ) : ℝ) =
                ((-(t : ℤ) + 2 * ((k - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
              rw [Nat.cast_sub hk1]; push_cast; ring
            have hsub_t : t = k + 1 := by omega
            rw [hm_eq, tildeA1_eps1_eq_sumA1 hkm, tildeA1_eps1_eq_sumA1 hkt]
            have hsumk : sumA1 k (t - k - 1) (-M ^ 2) = 1 := by
              have h0 : t - k - 1 = 0 := by omega
              rw [h0, sumA1, Finset.sum_eq_single 0]
              · simp
              · intro r _ hr0
                rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr0)]
                simp
              · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim
            have hsumkm : sumA1 (k - 1) (t - (k - 1) - 1) (-M ^ 2) =
                1 - ((k : ℝ) - 1) * M ^ 2 := by
              have h1 : t - (k - 1) - 1 = 1 := by omega
              rw [h1, sumA1]
              by_cases hk1_eq : k = 1
              · subst hk1_eq
                simp
              · have hk2 : 2 ≤ k := by omega
                rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 ≤ k - 1 + 1))]
                · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
                  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
                    Nat.choose_one_right, Nat.choose_self]
                  rw [Nat.cast_sub hk1]
                  push_cast
                  ring
                · intro r _ hr
                  rw [Finset.mem_range, not_lt] at hr
                  rw [Nat.choose_eq_zero_of_lt (by omega : 1 < r)]
                  simp
            rw [hsumk, hsumkm]
            have hcoeffp : (((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) - 1) *
                ((((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) = 0 := by
              rw [hsub_t]; push_cast; ring
            calc _ = (((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) + 1) *
                    ((((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) - 1) ^ 2 - (t : ℝ) ^ 2) *
                    ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * M * (1 - ((k : ℝ) - 1) * M ^ 2)) + 0 := by
                  congr 1
                  rw [hcoeffp, zero_mul]
              _ = _ := by rw [hsub_t]; push_cast; ring
          · have ha : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hb : 1 ≤ t - k - 1 := by omega
            have hkm : k - 1 < t := by omega
            have hkp : k + 1 < t := by omega
            have hm_eq : ((-(t : ℤ) + 2 * (k : ℤ) + 1 - 2 : ℤ) : ℝ) =
                ((-(t : ℤ) + 2 * ((k - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
              rw [Nat.cast_sub ha]; push_cast; ring
            have hp_eq : ((-(t : ℤ) + 2 * (k : ℤ) + 1 + 2 : ℤ) : ℝ) =
                ((-(t : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
              push_cast; ring
            rw [hm_eq, hp_eq, tildeA1_eps1_eq_sumA1 (m := M) hkm,
              tildeA1_eps1_eq_sumA1 (m := M) hkp, tildeA1_eps1_eq_sumA1 (m := M) hkt]
            set b := t - k - 1
            have ht_ab : (t : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by
              have : t = k + b + 1 := by omega
              exact_mod_cast this
            have hnx_ab : ((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) - (b : ℝ) := by
              push_cast; rw [ht_ab]; ring
            have hb1 : t - (k - 1) - 1 = b + 1 := by omega
            have hb2 : t - (k + 1) - 1 = b - 1 := by omega
            rw [hb1, hb2]
            have hrec := sumA1_recurrence ha hb M
            have h_lhs : (((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) + 1) *
                  ((((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) - 1) ^ 2 - (t : ℝ) ^ 2) *
                  ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * M * sumA1 (k - 1) (b + 1) (-M ^ 2)) +
                (((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) - 1) *
                  ((((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) *
                  ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * M * sumA1 (k + 1) (b - 1) (-M ^ 2)) =
                (1 + M ^ 2) ^ (-(t : ℝ) / 2) * M *
                  (((k : ℝ) - b + 1) * (((k : ℝ) - b - 1) ^ 2 - ((k : ℝ) + b + 1) ^ 2) *
                      sumA1 (k - 1) (b + 1) (-M ^ 2) +
                    ((k : ℝ) - b - 1) * (((k : ℝ) - b + 1) ^ 2 - ((k : ℝ) + b + 1) ^ 2) *
                      sumA1 (k + 1) (b - 1) (-M ^ 2)) := by
              rw [hnx_ab, ht_ab]
              ring
            have h_rhs : 2 * ((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) *
                  ((1 + 2 * M ^ 2) * (((-(t : ℤ) + 2 * (k : ℤ) + 1 : ℤ) : ℝ) ^ 2 - 1) -
                    (t : ℝ) ^ 2) *
                  ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * M * sumA1 k b (-M ^ 2)) =
                (1 + M ^ 2) ^ (-(t : ℝ) / 2) * M *
                  (2 * ((k : ℝ) - b) *
                    ((1 + 2 * M ^ 2) * (((k : ℝ) - b) ^ 2 - 1) - ((k : ℝ) + b + 1) ^ 2) *
                    sumA1 k b (-M ^ 2)) := by
              rw [hnx_ab, ht_ab]
              ring
            rw [h_lhs, h_rhs, hrec]

/-- Equal-time three-term recurrence for `ã_2` (Proposition 3):
for `ε > 0`, `m : ℝ`, and `(nx, nt) ∈ ℤ²` with `0 < nt`,
`(x + ε)((x - ε)² - (t + ε)²) ã_2(x - 2ε, t, m, ε)`
`+ (x - ε)((x + ε)² - (t - ε)²) ã_2(x + 2ε, t, m, ε)`
`= 2x((1 + 2m²ε²)(x² - ε²) - t² + ε²) ã_2(x, t, m, ε)` where `x = nx·ε` and `t = nt·ε`. -/
theorem tildeA2_recurrence {m ε : ℝ} (hε : 0 < ε) {nx nt : ℤ} (hnt : 0 < nt) :
    ((nx : ℝ) * ε + ε) * (((nx : ℝ) * ε - ε) ^ 2 - ((nt : ℝ) * ε + ε) ^ 2) *
        tildeA2 ((nx : ℝ) * ε - 2 * ε) ((nt : ℝ) * ε) m ε +
      ((nx : ℝ) * ε - ε) * (((nx : ℝ) * ε + ε) ^ 2 - ((nt : ℝ) * ε - ε) ^ 2) *
        tildeA2 ((nx : ℝ) * ε + 2 * ε) ((nt : ℝ) * ε) m ε =
      2 * ((nx : ℝ) * ε) *
        ((1 + 2 * m ^ 2 * ε ^ 2) * (((nx : ℝ) * ε) ^ 2 - ε ^ 2) - ((nt : ℝ) * ε) ^ 2 + ε ^ 2) *
        tildeA2 ((nx : ℝ) * ε) ((nt : ℝ) * ε) m ε := by
  rw [tildeA2_eps_scaling hε, tildeA2_eps_scaling hε, tildeA2_eps_scaling hε]
  have hx0 : ((nx : ℝ) * ε) / ε = (nx : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  have hxm : ((nx : ℝ) * ε - 2 * ε) / ε = ((nx - 2 : ℤ) : ℝ) := by
    field_simp [hε.ne']
    push_cast
    ring
  have hxp : ((nx : ℝ) * ε + 2 * ε) / ε = ((nx + 2 : ℤ) : ℝ) := by
    field_simp [hε.ne']
    push_cast
    ring
  have ht0 : ((nt : ℝ) * ε) / ε = (nt : ℝ) := mul_div_cancel_right₀ _ hε.ne'
  rw [hx0, hxm, hxp, ht0]
  have hscale :
      ((nx : ℝ) * ε + ε) * (((nx : ℝ) * ε - ε) ^ 2 - ((nt : ℝ) * ε + ε) ^ 2) *
          tildeA2 ((nx - 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1 +
        ((nx : ℝ) * ε - ε) * (((nx : ℝ) * ε + ε) ^ 2 - ((nt : ℝ) * ε - ε) ^ 2) *
          tildeA2 ((nx + 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1 =
      ε ^ 3 *
        (((nx : ℝ) + 1) * (((nx : ℝ) - 1) ^ 2 - ((nt : ℝ) + 1) ^ 2) *
            tildeA2 ((nx - 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1 +
          ((nx : ℝ) - 1) * (((nx : ℝ) + 1) ^ 2 - ((nt : ℝ) - 1) ^ 2) *
            tildeA2 ((nx + 2 : ℤ) : ℝ) (nt : ℝ) (m * ε) 1) := by ring
  have hscale_r :
      2 * ((nx : ℝ) * ε) *
          ((1 + 2 * m ^ 2 * ε ^ 2) * (((nx : ℝ) * ε) ^ 2 - ε ^ 2) - ((nt : ℝ) * ε) ^ 2 +
            ε ^ 2) *
          tildeA2 (nx : ℝ) (nt : ℝ) (m * ε) 1 =
      ε ^ 3 *
        (2 * (nx : ℝ) * ((1 + 2 * (m * ε) ^ 2) * ((nx : ℝ) ^ 2 - 1) - (nt : ℝ) ^ 2 + 1) *
          tildeA2 (nx : ℝ) (nt : ℝ) (m * ε) 1) := by ring
  rw [hscale, hscale_r]
  congr 1
  obtain ⟨t, ht_eq⟩ := Int.eq_ofNat_of_zero_le hnt.le
  subst ht_eq
  simp only [Int.cast_natCast]
  have ht_pos : 1 ≤ t := by omega
  set M : ℝ := m * ε
  by_cases hodd : Odd (nx + (t : ℤ))
  · have hodd_m : Odd ((nx - 2) + (t : ℤ)) := by
      rcases hodd with ⟨q, hq⟩; exact ⟨q - 1, by omega⟩
    have hodd_p : Odd ((nx + 2) + (t : ℤ)) := by
      rcases hodd with ⟨q, hq⟩; exact ⟨q + 1, by omega⟩
    rw [tildeA2_eps1_eq_zero_of_odd_add hodd, tildeA2_eps1_eq_zero_of_odd_add hodd_m,
      tildeA2_eps1_eq_zero_of_odd_add hodd_p]
    ring
  · have hev : Even (nx + (t : ℤ)) := Int.not_odd_iff_even.mp hodd
    by_cases hhigh : (t : ℤ) ≤ nx
    · rcases eq_or_lt_of_le hhigh with rfl | hgt
      · have hp : tildeA2 ((t : ℤ) + 2 : ℤ) (t : ℝ) M 1 = 0 :=
          tildeA2_eps1_eq_zero_of_out ht_pos M (Or.inl (by omega))
        rw [Int.cast_natCast, tildeA2_eps1_diag t M, hp]
        by_cases ht1 : t = 1
        · subst ht1
          have hm : tildeA2 ((1 : ℤ) - 2 : ℤ) ((1 : ℕ) : ℝ) M 1 = 0 :=
            tildeA2_eps1_eq_zero_of_out ht_pos M (Or.inr (by omega))
          simpa using hm
        · have ht2 : 2 ≤ t := by omega
          have hkm : t - 1 < t := by omega
          have hm_eq : (((t : ℤ) - 2 : ℤ) : ℝ) =
              ((-(t : ℤ) + 2 * ((t - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            rw [Nat.cast_sub ht_pos]; push_cast; ring
          rw [hm_eq, tildeA2_eps1_eq_sumA2 hkm]
          have hsum : sumA2 (t - 1) (t - (t - 1) - 1) (-M ^ 2) =
              -((t : ℝ) - 1) * M ^ 2 := by
            have h0 : t - (t - 1) - 1 = 0 := by omega
            rw [h0, sumA2]
            have hmin : min (t - 1) (0 + 1) = 1 := by omega
            rw [hmin, show Finset.Icc 1 1 = {1} by rfl, Finset.sum_singleton]
            simp only [pow_one, Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right,
              Nat.cast_one, mul_one]
            rw [Nat.cast_sub ht_pos]
            push_cast
            ring
          rw [hsum]
          ring
      · have hge2 : (t : ℤ) + 2 ≤ nx := by
          rcases hev with ⟨q, hq⟩
          have hq_ge : (t : ℤ) + 1 ≤ q := by linarith
          linarith
        have h0 : tildeA2 (nx : ℝ) (t : ℝ) M 1 = 0 :=
          tildeA2_eps1_eq_zero_of_out ht_pos M (Or.inl (by omega))
        have hp : tildeA2 ((nx + 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
          tildeA2_eps1_eq_zero_of_out (y := nx + 2) ht_pos M (Or.inl (by omega))
        rcases eq_or_lt_of_le hge2 with hteq | hgt2
        · rw [h0, hp, ← hteq]
          push_cast
          ring
        · have hm : tildeA2 ((nx - 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
            tildeA2_eps1_eq_zero_of_out (y := nx - 2) ht_pos M (Or.inl (by omega))
          rw [hm, h0, hp]
          ring
    · by_cases hlow : nx ≤ -(t : ℤ)
      · rcases eq_or_lt_of_le hlow with rfl | hlt
        · have hm : tildeA2 (-(t : ℤ) - 2 : ℤ) (t : ℝ) M 1 = 0 :=
            tildeA2_eps1_eq_zero_of_out ht_pos M (Or.inr (by omega))
          have h0 : tildeA2 (-(t : ℤ) : ℤ) (t : ℝ) M 1 = 0 :=
            tildeA2_eps1_eq_zero_of_out ht_pos M (Or.inr (le_refl _))
          rw [hm, h0]
          push_cast
          ring
        · have hle2 : nx ≤ -(t : ℤ) - 2 := by
            rcases hev with ⟨q, hq⟩
            have hne1 : nx ≠ -(t : ℤ) - 1 := by intro h; omega
            omega
          have hm : tildeA2 ((nx - 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
            tildeA2_eps1_eq_zero_of_out (y := nx - 2) ht_pos M (Or.inr (by omega))
          have h0 : tildeA2 (nx : ℝ) (t : ℝ) M 1 = 0 :=
            tildeA2_eps1_eq_zero_of_out ht_pos M (Or.inr (by omega))
          have hp : tildeA2 ((nx + 2 : ℤ) : ℝ) (t : ℝ) M 1 = 0 :=
            tildeA2_eps1_eq_zero_of_out (y := nx + 2) ht_pos M (Or.inr (by omega))
          rw [hm, h0, hp]
          ring
      · obtain ⟨k, hk1, hkt, hnx⟩ : ∃ k : ℕ, 1 ≤ k ∧ k < t ∧ nx = -(t : ℤ) + 2 * k := by
          rcases hev with ⟨q, hq⟩
          refine ⟨(nx + t).toNat / 2, ?_, ?_, ?_⟩ <;> omega
        subst hnx
        by_cases hktop : k + 1 = t
        · have hsub_t : t = k + 1 := by omega
          by_cases hk1_eq : k = 1
          · subst hk1_eq
            have ht2 : t = 2 := by omega
            subst ht2
            have hm : tildeA2 (-((2 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ) - 2 : ℤ) ((2 : ℕ) : ℝ) M 1 = 0 :=
              tildeA2_eps1_eq_zero_of_out ht_pos M (Or.inr (by omega))
            rw [hm]
            push_cast
            ring
          · have hk2 : 2 ≤ k := by omega
            have hkm : k - 1 < t := by omega
            have hm_eq : ((-(t : ℤ) + 2 * (k : ℤ) - 2 : ℤ) : ℝ) =
                ((-(t : ℤ) + 2 * ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
              rw [Nat.cast_sub hk1]; push_cast; ring
            rw [hm_eq, tildeA2_eps1_eq_sumA2 (m := M) hkm, tildeA2_eps1_eq_sumA2 (m := M) hkt]
            have hsumk : sumA2 k (t - k - 1) (-M ^ 2) = -(k : ℝ) * M ^ 2 := by
              have h0 : t - k - 1 = 0 := by omega
              rw [h0, sumA2, show min k (0 + 1) = 1 by omega, show Finset.Icc 1 1 = {1} by rfl,
                Finset.sum_singleton]
              simp; ring
            have hsumkm : sumA2 (k - 1) (t - (k - 1) - 1) (-M ^ 2) =
                -((k : ℝ) - 1) * M ^ 2 +
                  ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * M ^ 4 := by
              have h1 : t - (k - 1) - 1 = 1 := by omega
              rw [h1, sumA2]
              by_cases hk3 : 3 ≤ k
              · have hmin : min (k - 1) (1 + 1) = 2 := min_eq_right (by omega)
                rw [hmin]
                have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
                rw [hIcc, Finset.sum_pair (by decide)]
                simp only [pow_one, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right,
                  Nat.cast_one, mul_one, show (2 : ℕ) - 1 = 1 by rfl]
                have hch2 : ((Nat.choose (k - 1) 2 : ℕ) : ℝ) =
                    ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 := by
                  have h2mul := Nat.choose_succ_right_eq (k - 1) 1
                  have h1mul : Nat.choose (k - 1) 1 = k - 1 := Nat.choose_one_right (k - 1)
                  rw [h1mul] at h2mul
                  have hcast : ((Nat.choose (k - 1) 2 * 2 : ℕ) : ℝ) =
                      (((k - 1) * (k - 1 - 1) : ℕ) : ℝ) := by exact_mod_cast h2mul
                  have hsub1 : 1 ≤ k - 1 := Nat.le_sub_one_of_lt hk2
                  push_cast [Nat.cast_sub hsub1, Nat.cast_sub hk1] at hcast
                  linarith
                rw [hch2, Nat.cast_sub hk1]
                push_cast
                ring
              · have hk_eq2 : k = 2 := by omega
                subst hk_eq2
                simp [Finset.Icc_self]
                ring
            rw [hsumk, hsumkm]
            have hcoeffp : (((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) - 1) *
                ((((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) + 1) ^ 2 - ((t : ℝ) - 1) ^ 2) = 0 := by
              rw [hsub_t]; push_cast; ring
            calc _ = (((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) + 1) *
                    ((((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) - 1) ^ 2 - ((t : ℝ) + 1) ^ 2) *
                    ((1 + M ^ 2) ^ (-(t : ℝ) / 2) *
                      (-((k : ℝ) - 1) * M ^ 2 +
                        ((k : ℝ) - 1) * ((k : ℝ) - 2) / 2 * M ^ 4)) + 0 := by
                  congr 1
                  rw [hcoeffp, zero_mul]
              _ = _ := by rw [hsub_t]; push_cast; ring
        · have hb : 1 ≤ t - k - 1 := by omega
          have hkm : k - 1 < t := by omega
          have hkp : k + 1 < t := by omega
          have hm_eq : ((-(t : ℤ) + 2 * (k : ℤ) - 2 : ℤ) : ℝ) =
              ((-(t : ℤ) + 2 * ((k - 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            rw [Nat.cast_sub hk1]; push_cast; ring
          have hp_eq : ((-(t : ℤ) + 2 * (k : ℤ) + 2 : ℤ) : ℝ) =
              ((-(t : ℤ) + 2 * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
            push_cast; ring
          rw [hm_eq, hp_eq, tildeA2_eps1_eq_sumA2 (m := M) hkm,
            tildeA2_eps1_eq_sumA2 (m := M) hkp, tildeA2_eps1_eq_sumA2 (m := M) hkt]
          set b := t - k - 1
          have ht_ab : (t : ℝ) = (k : ℝ) + (b : ℝ) + 1 := by
            have : t = k + b + 1 := by omega
            exact_mod_cast this
          have hnx_ab : ((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) = (k : ℝ) - (b : ℝ) - 1 := by
            push_cast; rw [ht_ab]; ring
          have hb1 : t - (k - 1) - 1 = b + 1 := by omega
          have hb2 : t - (k + 1) - 1 = b - 1 := by omega
          rw [hb1, hb2]
          have hrec := sumA2_recurrence hk1 hb M
          have h_lhs : (((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) + 1) *
                ((((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) - 1) ^ 2 - ((t : ℝ) + 1) ^ 2) *
                ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * sumA2 (k - 1) (b + 1) (-M ^ 2)) +
              (((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) - 1) *
                ((((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) + 1) ^ 2 - ((t : ℝ) - 1) ^ 2) *
                ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * sumA2 (k + 1) (b - 1) (-M ^ 2)) =
              (1 + M ^ 2) ^ (-(t : ℝ) / 2) *
                (((k : ℝ) - b) * (((k : ℝ) - b - 2) ^ 2 - ((k : ℝ) + b + 2) ^ 2) *
                    sumA2 (k - 1) (b + 1) (-M ^ 2) +
                  ((k : ℝ) - b - 2) * (((k : ℝ) - b) ^ 2 - ((k : ℝ) + b) ^ 2) *
                    sumA2 (k + 1) (b - 1) (-M ^ 2)) := by
            rw [hnx_ab, ht_ab]
            ring
          have h_rhs : 2 * ((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) *
                ((1 + 2 * M ^ 2) * (((-(t : ℤ) + 2 * (k : ℤ) : ℤ) : ℝ) ^ 2 - 1) -
                  (t : ℝ) ^ 2 + 1) *
                ((1 + M ^ 2) ^ (-(t : ℝ) / 2) * sumA2 k b (-M ^ 2)) =
              (1 + M ^ 2) ^ (-(t : ℝ) / 2) *
                (2 * ((k : ℝ) - b - 1) *
                  ((1 + 2 * M ^ 2) * (((k : ℝ) - b - 1) ^ 2 - 1) -
                    ((k : ℝ) + b + 1) ^ 2 + 1) *
                  sumA2 k b (-M ^ 2)) := by
            rw [hnx_ab, ht_ab]
            ring
          rw [h_lhs, h_rhs, hrec]


end Papers.arxiv_2210_07306
