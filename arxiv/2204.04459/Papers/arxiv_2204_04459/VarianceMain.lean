module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2204_04459.CharTwoVariance
public import Papers.arxiv_2204_04459.FourierHankel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short-Interval Second Moment and Variance of Sums of Two Squares in `F[X]`

Complete formalization under standard Lean axioms of the main short-interval variance theorem
(Theorem 1) and all seven subcase second-moment evaluations (Cases 1.1–1.3 and 2.1–2.4) of
Yiasemides (`arXiv:2204.04459v1`) over any finite field `F` of odd characteristic
(`ringChar F ≠ 2`), together with explicit compiling `ZMod 3` counterexamples for the sign errors
in Case 1 (Subcases 1.2 and 1.3) and non-degenerate benchmarks across all regimes.

## Main declarations

* `Papers.arxiv_2204_04459.secondMoment_case1_subcase1`,
  `Papers.arxiv_2204_04459.secondMoment_case1_subcase2`,
  `Papers.arxiv_2204_04459.secondMoment_case1_subcase3`,
  `Papers.arxiv_2204_04459.secondMoment_case2_subcase1`,
  `Papers.arxiv_2204_04459.secondMoment_case2_subcase2`,
  `Papers.arxiv_2204_04459.secondMoment_case2_subcase3`,
  `Papers.arxiv_2204_04459.secondMoment_case2_subcase4`.
* `Papers.arxiv_2204_04459.intervalVariance_case1_lt`,
  `Papers.arxiv_2204_04459.intervalVariance_case1_eq`,
  `Papers.arxiv_2204_04459.intervalVariance_case2`,
  `Papers.arxiv_2204_04459.intervalVariance_case_m_zero`,
  `Papers.arxiv_2204_04459.intervalVariance_main_theorem`.
* `Papers.arxiv_2204_04459.intervalVariance_case1_subcase2_sign_counterexample`,
  `Papers.arxiv_2204_04459.intervalVariance_case1_subcase3_sign_counterexample`,
  `Papers.arxiv_2204_04459.intervalVariance_benchmarks_zmod_three`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 1, Theorem 1, lines 246–288 (`\label{main theorem, variance sums of squares}`):
    `intervalVariance_case1_lt`, `intervalVariance_case1_eq`, `intervalVariance_case2`,
    `intervalVariance_case_m_zero`, `intervalVariance_main_theorem`.
  * Section 4, lines 1337–1447 (Cases 1.1–1.3, 2.1–2.4, and Special Case `m = 0`):
    `secondMoment_case1_subcase1`–`secondMoment_case2_subcase4`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2204_04459

/-! ### 1. Weighted Geometric-Sum Helpers over `ℝ` -/

section RealSumHelpers

private theorem sum_Icc_real_sub_one_mul_pow {q : ℝ} {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a b, (q - 1) * q ^ k = q ^ (b + 1) - q ^ a := by
  induction b with
  | zero =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have ha1 : a = 1 := by omega
      subst ha1
      simp
  | succ b ih =>
    rcases le_or_gt a (b + 1) with hle | hgt
    · rw [Finset.sum_Icc_succ_top hle, ih hle]
      ring
    · have ha : a = b + 2 := by omega
      subst ha
      simp

private theorem sum_Icc_shifted_pow {q : ℝ} {a b c : ℕ} (hab : a ≤ b + 1) (hca : c ≤ a) :
    ∑ k ∈ Finset.Icc a b, (q - 1) * q ^ (k - c) = q ^ (b + 1 - c) - q ^ (a - c) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have he : Finset.Icc (b + 1) b = ∅ := by ext x; simp
    rw [he, Finset.sum_empty, sub_self]
  · have hbij : ∑ k ∈ Finset.Icc a b, (q - 1) * q ^ (k - c) =
        ∑ j ∈ Finset.Icc (a - c) (b - c), (q - 1) * q ^ j := by
      refine Finset.sum_nbij' (· - c) (· + c) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro k _; rfl
    rw [hbij, sum_Icc_real_sub_one_mul_pow (by omega)]
    congr 2
    omega

private theorem sum_Icc_add_sub_pow {q : ℝ} {a b u v : ℕ} (hab : a ≤ b + 1) (hv : v ≤ u + a) :
    ∑ k ∈ Finset.Icc a b, (q - 1) * q ^ (u + k - v) =
      q ^ (u + b + 1 - v) - q ^ (u + a - v) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have he : Finset.Icc (b + 1) b = ∅ := by ext x; simp
    have heq : u + (b + 1) - v = u + b + 1 - v := by omega
    rw [he, Finset.sum_empty, heq, sub_self]
  · have hbij : ∑ k ∈ Finset.Icc a b, (q - 1) * q ^ (u + k - v) =
        ∑ j ∈ Finset.Icc (u + a - v) (u + b - v), (q - 1) * q ^ j := by
      refine Finset.sum_nbij' (fun k ↦ u + k - v) (fun j ↦ j + v - u) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro k _; rfl
    rw [hbij, sum_Icc_real_sub_one_mul_pow (by omega)]
    congr 2
    omega

private theorem sum_range_double_pair_weighted {q : ℝ} (hq0 : q ≠ 0) {n m h a : ℕ}
    (ham : a ≤ m + 1) (h2m_le : 2 * m + 1 ≤ n + a) (hmn : m < n) (hh : h < m) :
    ∑ ρ₂ ∈ Finset.Icc a m, ∑ ρ₁ ∈ Finset.Icc (2 * m + 1 - ρ₂) n,
        (q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) / q ^ (ρ₁ + ρ₂) =
      q ^ (n + 1 - m) / q ^ h - q ^ (n + a - 2 * m) / q ^ h -
        ((m + 1 - a : ℕ) : ℝ) * (q - 1) / q ^ h := by
  have hinner : ∀ ρ₂ ∈ Finset.Icc a m,
      ∑ ρ₁ ∈ Finset.Icc (2 * m + 1 - ρ₂) n,
          (q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) / q ^ (ρ₁ + ρ₂) =
        (q - 1) * q ^ (n + ρ₂ - 2 * m) / q ^ h - (q - 1) / q ^ h := by
    intro ρ₂ hρ₂
    rw [Finset.mem_Icc] at hρ₂
    have hlow : 2 * m + 1 - ρ₂ ≤ n + 1 := by omega
    have hpt : ∀ ρ₁ ∈ Finset.Icc (2 * m + 1 - ρ₂) n,
        (q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) / q ^ (ρ₁ + ρ₂) =
          ((q - 1) / q ^ (h + 1)) * ((q - 1) * q ^ (ρ₁ - (2 * m - ρ₂))) := by
      intro ρ₁ hρ₁
      rw [Finset.mem_Icc] at hρ₁
      have hpow : q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) * q ^ (h + 1) =
          q ^ (ρ₁ + ρ₂) * q ^ (ρ₁ - (2 * m - ρ₂)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      field_simp [hq0]
      linear_combination (q - 1) ^ 2 * hpow
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, sum_Icc_shifted_pow hlow (by omega)]
    have hsub1 : n + 1 - (2 * m - ρ₂) = n + ρ₂ - 2 * m + 1 := by omega
    have hsub2 : 2 * m + 1 - ρ₂ - (2 * m - ρ₂) = 1 := by omega
    rw [hsub1, hsub2, pow_succ, pow_one, pow_succ]
    field_simp [hq0]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul]
  have houter : ∑ ρ₂ ∈ Finset.Icc a m, (q - 1) * q ^ (n + ρ₂ - 2 * m) / q ^ h =
      (q ^ (n + m + 1 - 2 * m) - q ^ (n + a - 2 * m)) / q ^ h := by
    rw [← Finset.sum_div, sum_Icc_add_sub_pow ham (by omega)]
  have hexp : n + m + 1 - 2 * m = n + 1 - m := by omega
  rw [houter, hexp, sub_div, mul_div_assoc]

private theorem sum_range_rho2_zero_weighted {q : ℝ} (hq0 : q ≠ 0) {n c : ℕ} (hcn : c ≤ n) :
    ∑ ρ₁ ∈ Finset.Icc (c + 1) n, (q - 1) * q ^ (2 * ρ₁ - c) / q ^ ρ₁ =
      q ^ (n + 1 - c) - q := by
  have hpt : ∀ ρ₁ ∈ Finset.Icc (c + 1) n,
      (q - 1) * q ^ (2 * ρ₁ - c) / q ^ ρ₁ = (q - 1) * q ^ (ρ₁ - c) := by
    intro ρ₁ hρ₁
    rw [Finset.mem_Icc] at hρ₁
    have hpow : q ^ (2 * ρ₁ - c) = q ^ (ρ₁ - c) * q ^ ρ₁ := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero ρ₁ hq0)]
  rw [Finset.sum_congr rfl hpt, sum_Icc_shifted_pow (by omega) (by omega)]
  have hsub : c + 1 - c = 1 := by omega
  rw [hsub, pow_one]

private theorem sum_range_diag_weighted {q : ℝ} (hq0 : q ≠ 0) {m h : ℕ} (hh : h ≤ m) :
    ∑ ρ₂ ∈ Finset.Icc (h + 1) m, (q - 1) * q ^ (2 * ρ₂ - h) / q ^ (2 * ρ₂) =
      ((m - h : ℕ) : ℝ) * (q - 1) / q ^ h := by
  have hpt : ∀ ρ₂ ∈ Finset.Icc (h + 1) m,
      (q - 1) * q ^ (2 * ρ₂ - h) / q ^ (2 * ρ₂) = (q - 1) / q ^ h := by
    intro ρ₂ hρ₂
    rw [Finset.mem_Icc] at hρ₂
    have hpow : q ^ (2 * ρ₂) = q ^ (2 * ρ₂ - h) * q ^ h := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [hq0]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_div_assoc]
  congr 2
  omega

/-- Rewrites the weighted `hankelPairCount` double sum over `range (m + 1) × range (n + 1)`
by isolating `(0, 0)` and the three remaining regions in `hankelPairCount_eq`. -/
private theorem sum_weighted_hankelPairCount_split {F : Type*} [Field F] [Fintype F] {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) :
    let q : ℝ := (Fintype.card F : ℝ)
    (∑ ρ₂ ∈ Finset.range (m + 1), ∑ ρ₁ ∈ Finset.range (n + 1),
        (hankelPairCount F n m h ρ₂ ρ₁ : ℝ) / q ^ (ρ₁ + ρ₂)) =
      q +
        (∑ ρ₁ ∈ Finset.Icc (max (h + 1) (2 * m + 1)) n,
          (q - 1) * q ^ (2 * ρ₁ - max h (2 * m)) / q ^ ρ₁) +
        (∑ ρ₂ ∈ Finset.Icc (h + 1) m, (q - 1) * q ^ (2 * ρ₂ - h) / q ^ (2 * ρ₂)) +
        (∑ ρ₂ ∈ Finset.Icc (max (h + 1) (2 * m + 1 - n)) m,
          ∑ ρ₁ ∈ Finset.Icc (2 * m + 1 - ρ₂) n,
            (q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) / q ^ (ρ₁ + ρ₂)) := by
  intro q
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq_cast : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by simp [q, Nat.cast_sub hq1]
  rw [Finset.sum_range_succ']
  have hzero : ∑ ρ₁ ∈ Finset.range (n + 1),
      (hankelPairCount F n m h 0 ρ₁ : ℝ) / q ^ (ρ₁ + 0) =
      q + ∑ ρ₁ ∈ Finset.Icc (max (h + 1) (2 * m + 1)) n,
        (q - 1) * q ^ (2 * ρ₁ - max h (2 * m)) / q ^ ρ₁ := by
    rw [Finset.sum_range_succ']
    have h00 : (hankelPairCount F n m h 0 0 : ℝ) / q ^ (0 + 0) = q := by
      rw [hankelPairCount_eq hmn hh 0 0]; simp [q]
    rw [h00, add_comm]
    congr 1
    have hsub : Finset.Icc (max (h + 1) (2 * m + 1)) n ⊆
        (Finset.range n).image Nat.succ := by
      intro ρ₁ hρ₁
      rw [Finset.mem_Icc] at hρ₁
      rw [Finset.mem_image]
      refine ⟨ρ₁ - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [← Finset.sum_image (g := Nat.succ) (f := fun ρ₁ ↦
        (hankelPairCount F n m h 0 ρ₁ : ℝ) / q ^ (ρ₁ + 0))
      (fun _ _ _ _ h ↦ Nat.succ.inj h)]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ρ₁ hρ₁ ↦ ?_
      rw [Finset.mem_Icc] at hρ₁
      rw [hankelPairCount_eq hmn hh 0 ρ₁, ite_eq_left rfl, ite_eq_right (by omega),
        ite_eq_left hρ₁]
      simp [q, hq_cast]
    · intro ρ₁ hρ₁ hnot
      rw [Finset.mem_image] at hρ₁
      obtain ⟨k, hk, rfl⟩ := hρ₁
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc] at hnot
      rw [hankelPairCount_eq hmn hh 0 (k + 1), ite_eq_left rfl,
        ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hnot]
      simp
  rw [hzero]
  have hpos_outer : ∑ k ∈ Finset.range m, ∑ ρ₁ ∈ Finset.range (n + 1),
      (hankelPairCount F n m h (k + 1) ρ₁ : ℝ) / q ^ (ρ₁ + (k + 1)) =
      (∑ ρ₂ ∈ Finset.Icc (h + 1) m, (q - 1) * q ^ (2 * ρ₂ - h) / q ^ (2 * ρ₂)) +
      (∑ ρ₂ ∈ Finset.Icc (max (h + 1) (2 * m + 1 - n)) m,
        ∑ ρ₁ ∈ Finset.Icc (2 * m + 1 - ρ₂) n,
          (q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) / q ^ (ρ₁ + ρ₂)) := by
    have hreindex : ∑ k ∈ Finset.range m, ∑ ρ₁ ∈ Finset.range (n + 1),
        (hankelPairCount F n m h (k + 1) ρ₁ : ℝ) / q ^ (ρ₁ + (k + 1)) =
        ∑ ρ₂ ∈ Finset.Icc 1 m, ∑ ρ₁ ∈ Finset.range (n + 1),
          (hankelPairCount F n m h ρ₂ ρ₁ : ℝ) / q ^ (ρ₁ + ρ₂) := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro ρ₂ hρ₂; simp only [Finset.mem_Icc, Finset.mem_range] at hρ₂ ⊢; omega
      · intro k _; omega
      · intro ρ₂ hρ₂; simp only [Finset.mem_Icc] at hρ₂; omega
      · intro k _; rfl
    rw [hreindex]
    have hinner_split : ∀ ρ₂ ∈ Finset.Icc 1 m,
        ∑ ρ₁ ∈ Finset.range (n + 1),
            (hankelPairCount F n m h ρ₂ ρ₁ : ℝ) / q ^ (ρ₁ + ρ₂) =
          (if h + 1 ≤ ρ₂ then (q - 1) * q ^ (2 * ρ₂ - h) / q ^ (2 * ρ₂) else 0) +
          (if h + 1 ≤ ρ₂ ∧ 2 * m + 1 - n ≤ ρ₂ then
            ∑ ρ₁ ∈ Finset.Icc (2 * m + 1 - ρ₂) n,
              (q - 1) ^ 2 * q ^ (2 * ρ₁ + 2 * ρ₂ - 2 * m - h - 1) / q ^ (ρ₁ + ρ₂)
          else 0) := by
      intro ρ₂ hρ₂
      rw [Finset.mem_Icc] at hρ₂
      have hρ₂_mem : ρ₂ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hρ₂_mem]
      congr 1
      · rw [hankelPairCount_eq hmn hh ρ₂ ρ₂, ite_eq_right (by omega), ite_eq_left rfl]
        by_cases hge : h + 1 ≤ ρ₂
        · rw [ite_eq_left ⟨hge, hρ₂.2⟩, ite_eq_left hge]
          simp [q, hq_cast, two_mul]
        · rw [ite_eq_right (fun hc ↦ hge hc.1), ite_eq_right hge]; simp
      · by_cases hcond : h + 1 ≤ ρ₂ ∧ 2 * m + 1 - n ≤ ρ₂
        · rw [ite_eq_left hcond]
          have hsub : Finset.Icc (2 * m + 1 - ρ₂) n ⊆ (Finset.range (n + 1)).erase ρ₂ := by
            intro ρ₁ hρ₁
            rw [Finset.mem_Icc] at hρ₁
            rw [Finset.mem_erase, Finset.mem_range]
            omega
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun ρ₁ hρ₁ ↦ ?_
            rw [Finset.mem_Icc] at hρ₁
            rw [hankelPairCount_eq hmn hh ρ₂ ρ₁, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left ⟨hcond.1, hρ₂.2, hρ₁.1, hρ₁.2⟩]
            simp [q, hq_cast]
          · intro ρ₁ hρ₁ hnot
            rw [Finset.mem_erase, Finset.mem_range] at hρ₁
            rw [Finset.mem_Icc] at hnot
            rw [hankelPairCount_eq hmn hh ρ₂ ρ₁, ite_eq_right (by omega), ite_eq_right hρ₁.1,
              ite_eq_right (fun hc ↦ hnot ⟨hc.2.2.1, hc.2.2.2⟩)]
            simp
        · rw [ite_eq_right hcond]
          refine Finset.sum_eq_zero fun ρ₁ hρ₁ ↦ ?_
          rw [Finset.mem_erase, Finset.mem_range] at hρ₁
          rw [hankelPairCount_eq hmn hh ρ₂ ρ₁, ite_eq_right (by omega), ite_eq_right hρ₁.1,
            ite_eq_right (by intro hc; apply hcond; omega)]
          simp
    rw [Finset.sum_congr rfl hinner_split, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ρ₂; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ρ₂; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hpos_outer]
  ring

end RealSumHelpers

/-! ### 2. Second-Moment Evaluations Across All Seven Subcases -/

section SecondMomentSubcases

/-- Case 1, Subcase 1.1 (`m + 1 ≤ n ≤ 2 * m` and `m ≤ h ≤ 2 * n`): in odd characteristic,
`∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2 = q ^ (2 * m + 2 * h)`. -/
theorem secondMoment_case1_subcase1 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hm1 : m + 1 ≤ n) (hn2m : n ≤ 2 * m) (hh1 : m ≤ h) (hh2 : h ≤ 2 * n) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (2 * m + 2 * h) := by
  rw [secondMoment_eq_sum_hankelPairCount hchar hγ (by omega) hh2]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_weighted_hankelPairCount_split (by omega) hh2]
  have he1 : Finset.Icc (max (h + 1) (2 * m + 1)) n = ∅ := by ext x; simp; omega
  have he2 : Finset.Icc (h + 1) m = ∅ := by ext x; simp; omega
  have he3 : Finset.Icc (max (h + 1) (2 * m + 1 - n)) m = ∅ := by ext x; simp; omega
  rw [he1, he2, he3, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
  change q ^ (2 * m + 2 * h) / q * (q + 0 + 0 + 0) = q ^ (2 * m + 2 * h)
  simp only [add_zero]
  exact div_mul_cancel₀ _ hq0

/-- Case 1, Subcase 1.2 (`m + 1 ≤ n ≤ 2 * m` and `2 * m - n ≤ h < m`): in odd characteristic,
`∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2 = q^(2m+2h) + q^(n+m+h) - q^(n+2h)`. -/
theorem secondMoment_case1_subcase2 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hm1 : m + 1 ≤ n) (hn2m : n ≤ 2 * m) (hh1 : 2 * m - n ≤ h) (hh2 : h < m) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (2 * m + 2 * h) +
        (Fintype.card F : ℝ) ^ (n + m + h) -
        (Fintype.card F : ℝ) ^ (n + 2 * h) := by
  rw [secondMoment_eq_sum_hankelPairCount hchar hγ (by omega) (by omega)]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_weighted_hankelPairCount_split (by omega) (by omega)]
  have he1 : Finset.Icc (max (h + 1) (2 * m + 1)) n = ∅ := by ext x; simp; omega
  have hmax : max (h + 1) (2 * m + 1 - n) = h + 1 := by omega
  rw [he1, Finset.sum_empty, sum_range_diag_weighted hq0 hh2.le, hmax,
    sum_range_double_pair_weighted hq0 (by omega) (by omega) (by omega) hh2]
  have hsub1 : m + 1 - (h + 1) = m - h := by omega
  rw [hsub1]
  have hcancel : q + 0 + ↑(m - h) * (q - 1) / q ^ h +
      (q ^ (n + 1 - m) / q ^ h - q ^ (n + (h + 1) - 2 * m) / q ^ h -
        ↑(m - h) * (q - 1) / q ^ h) =
      q + q ^ (n + 1 - m) / q ^ h - q ^ (n + (h + 1) - 2 * m) / q ^ h := by ring
  rw [hcancel, mul_sub, mul_add]
  have h1 : q ^ (2 * m + 2 * h) / q * q = q ^ (2 * m + 2 * h) := div_mul_cancel₀ _ hq0
  have h2 : q ^ (2 * m + 2 * h) / q * (q ^ (n + 1 - m) / q ^ h) = q ^ (n + m + h) := by
    field_simp [hq0]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
  have h3 : q ^ (2 * m + 2 * h) / q * (q ^ (n + (h + 1) - 2 * m) / q ^ h) =
      q ^ (n + 2 * h) := by
    field_simp [hq0]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
  rw [h1, h2, h3]

/-- Case 1, Subcase 1.3 (`m + 1 ≤ n < 2 * m` and `h < 2 * m - n`): in odd characteristic,
`∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2` equals
`q^(2m+2h) + (2m - n - h)(q - 1)q^(2m+h-1) + q^(n+m+h) - q^(2m+h)`. -/
theorem secondMoment_case1_subcase3 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hm1 : m + 1 ≤ n) (hn2m : n < 2 * m) (hh : h < 2 * m - n) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (2 * m + 2 * h) +
        ((2 * m - n - h : ℕ) : ℝ) * ((Fintype.card F : ℝ) - 1) *
          (Fintype.card F : ℝ) ^ (2 * m + h - 1) +
        (Fintype.card F : ℝ) ^ (n + m + h) -
        (Fintype.card F : ℝ) ^ (2 * m + h) := by
  rw [secondMoment_eq_sum_hankelPairCount hchar hγ (by omega) (by omega)]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_weighted_hankelPairCount_split (by omega) (by omega)]
  have he1 : Finset.Icc (max (h + 1) (2 * m + 1)) n = ∅ := by ext x; simp; omega
  have hmax : max (h + 1) (2 * m + 1 - n) = 2 * m + 1 - n := by omega
  rw [he1, Finset.sum_empty, sum_range_diag_weighted hq0 (by omega), hmax,
    sum_range_double_pair_weighted hq0 (by omega) (by omega) (by omega) (by omega)]
  have hsub1 : m + 1 - (2 * m + 1 - n) = n - m := by omega
  have hsub2 : n + (2 * m + 1 - n) - 2 * m = 1 := by omega
  have hdiff : ((m - h : ℕ) : ℝ) - ((n - m : ℕ) : ℝ) = ((2 * m - n - h : ℕ) : ℝ) := by
    have hnat : (2 * m - n - h) + (n - m) = m - h := by omega
    have hcast : ((2 * m - n - h : ℕ) : ℝ) + ((n - m : ℕ) : ℝ) = ((m - h : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [hsub1, hsub2, pow_one]
  have hcomb : q + 0 + ↑(m - h) * (q - 1) / q ^ h +
      (q ^ (n + 1 - m) / q ^ h - q / q ^ h - ↑(n - m) * (q - 1) / q ^ h) =
      q + ↑(2 * m - n - h) * (q - 1) / q ^ h + q ^ (n + 1 - m) / q ^ h - q / q ^ h := by
    rw [← hdiff]; ring
  rw [hcomb, mul_sub, mul_add, mul_add]
  have h1 : q ^ (2 * m + 2 * h) / q * q = q ^ (2 * m + 2 * h) := div_mul_cancel₀ _ hq0
  have h2 : q ^ (2 * m + 2 * h) / q * (↑(2 * m - n - h) * (q - 1) / q ^ h) =
      ↑(2 * m - n - h) * (q - 1) * q ^ (2 * m + h - 1) := by
    have hpow : q ^ (2 * m + 2 * h) = q ^ (2 * m + h - 1) * q * q ^ h := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [hpow]; field_simp [hq0]
  have h3 : q ^ (2 * m + 2 * h) / q * (q ^ (n + 1 - m) / q ^ h) = q ^ (n + m + h) := by
    field_simp [hq0]; rw [← pow_add, ← pow_succ', ← pow_add]; congr 1; omega
  have h4 : q ^ (2 * m + 2 * h) / q * (q / q ^ h) = q ^ (2 * m + h) := by
    have hpow : q ^ (2 * m + 2 * h) = q ^ (2 * m + h) * q ^ h := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [hq0]
  rw [h1, h2, h3, h4]

/-- Case 2, Subcase 2.1 (`2 * m + 1 ≤ n` and `n ≤ h ≤ 2 * n`): in odd characteristic,
`∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2 = q ^ (2 * m + 2 * h)`. -/
theorem secondMoment_case2_subcase1 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh1 : n ≤ h) (hh2 : h ≤ 2 * n) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (2 * m + 2 * h) := by
  rw [secondMoment_eq_sum_hankelPairCount hchar hγ (by omega) hh2]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_weighted_hankelPairCount_split (by omega) hh2]
  have he1 : Finset.Icc (max (h + 1) (2 * m + 1)) n = ∅ := by ext x; simp; omega
  have he2 : Finset.Icc (h + 1) m = ∅ := by ext x; simp; omega
  have he3 : Finset.Icc (max (h + 1) (2 * m + 1 - n)) m = ∅ := by ext x; simp; omega
  rw [he1, he2, he3, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty]
  change q ^ (2 * m + 2 * h) / q * (q + 0 + 0 + 0) = q ^ (2 * m + 2 * h)
  simp only [add_zero]
  exact div_mul_cancel₀ _ hq0

/-- Case 2, Subcase 2.2 (`2 * m + 1 ≤ n` and `2 * m ≤ h < n`): in odd characteristic,
`∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2 = q ^ (n + 2 * m + h)`. -/
theorem secondMoment_case2_subcase2 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh1 : 2 * m ≤ h) (hh2 : h < n) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (n + 2 * m + h) := by
  rw [secondMoment_eq_sum_hankelPairCount hchar hγ (by omega) (by omega)]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_weighted_hankelPairCount_split (by omega) (by omega)]
  have hmax1 : max (h + 1) (2 * m + 1) = h + 1 := by omega
  have hmax2 : max h (2 * m) = h := by omega
  have he2 : Finset.Icc (h + 1) m = ∅ := by ext x; simp; omega
  have he3 : Finset.Icc (max (h + 1) (2 * m + 1 - n)) m = ∅ := by ext x; simp; omega
  rw [hmax1, hmax2, he2, he3, Finset.sum_empty, Finset.sum_empty,
    sum_range_rho2_zero_weighted hq0 hh2.le]
  have hsimp : q + (q ^ (n + 1 - h) - q) + 0 + 0 = q ^ (n + 1 - h) := by ring
  rw [hsimp]
  field_simp [hq0]
  rw [← pow_add, ← pow_succ']
  congr 1; omega

/-- Case 2, Subcase 2.3 (`2 * m + 1 ≤ n` and `m ≤ h < 2 * m`): in odd characteristic,
`∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2 = q ^ (n + 2 * h)`. -/
theorem secondMoment_case2_subcase3 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh1 : m ≤ h) (hh2 : h < 2 * m) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (n + 2 * h) := by
  rw [secondMoment_eq_sum_hankelPairCount hchar hγ (by omega) (by omega)]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_weighted_hankelPairCount_split (by omega) (by omega)]
  have hmax1 : max (h + 1) (2 * m + 1) = 2 * m + 1 := by omega
  have hmax2 : max h (2 * m) = 2 * m := by omega
  have he2 : Finset.Icc (h + 1) m = ∅ := by ext x; simp; omega
  have he3 : Finset.Icc (max (h + 1) (2 * m + 1 - n)) m = ∅ := by ext x; simp; omega
  rw [hmax1, hmax2, he2, he3, Finset.sum_empty, Finset.sum_empty,
    sum_range_rho2_zero_weighted hq0 (by omega)]
  have hsimp : q + (q ^ (n + 1 - 2 * m) - q) + 0 + 0 = q ^ (n + 1 - 2 * m) := by ring
  rw [hsimp]
  field_simp [hq0]
  rw [← pow_add, ← pow_succ']
  congr 1; omega

/-- Case 2, Subcase 2.4 (`2 * m + 1 ≤ n` and `h < m`): in odd characteristic,
`∑_{A ∈ ℳ_{2n}} (∑_{B ∈ I(A; h)} S_{γ; m}(B))^2 = q ^ (n + m + h)`. -/
theorem secondMoment_case2_subcase4 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hn2m : 2 * m + 1 ≤ n) (hh : h < m) :
    (∑ A ∈ monicsDeg (F := F) (2 * n),
        (∑ B ∈ polyInterval A h, (sumTwoSqFixed γ n m B : ℝ)) ^ 2) =
      (Fintype.card F : ℝ) ^ (n + m + h) := by
  rw [secondMoment_eq_sum_hankelPairCount hchar hγ (by omega) (by omega)]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_weighted_hankelPairCount_split (by omega) (by omega)]
  have hmax1 : max (h + 1) (2 * m + 1) = 2 * m + 1 := by omega
  have hmax2 : max h (2 * m) = 2 * m := by omega
  have hmax3 : max (h + 1) (2 * m + 1 - n) = h + 1 := by omega
  rw [hmax1, hmax2, hmax3, sum_range_rho2_zero_weighted hq0 (by omega),
    sum_range_diag_weighted hq0 hh.le,
    sum_range_double_pair_weighted hq0 (by omega) (by omega) (by omega) hh]
  have hsub1 : m + 1 - (h + 1) = m - h := by omega
  have hdiv : q ^ (n + (h + 1) - 2 * m) / q ^ h = q ^ (n + 1 - 2 * m) := by
    have hpow : q ^ (n + (h + 1) - 2 * m) = q ^ (n + 1 - 2 * m) * q ^ h := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_div_cancel_right₀ _ (pow_ne_zero h hq0)]
  rw [hsub1, hdiv]
  have hsimp : q + (q ^ (n + 1 - 2 * m) - q) + ↑(m - h) * (q - 1) / q ^ h +
      (q ^ (n + 1 - m) / q ^ h - q ^ (n + 1 - 2 * m) - ↑(m - h) * (q - 1) / q ^ h) =
      q ^ (n + 1 - m) / q ^ h := by ring
  rw [hsimp]
  field_simp [hq0]
  rw [← pow_add, ← pow_succ', ← pow_add]
  congr 1; omega

end SecondMomentSubcases

/-! ### 3. Main Variance Theorem (Theorem 1) in Odd Characteristic -/

section MainVarianceTheorem

/-- Theorem 1, Regime 1 (`1 ≤ m`, `m + 1 ≤ n ≤ 2 * m - 1`, `h ≤ 2 * n`) over a finite field
`F` of odd characteristic (`ringChar F ≠ 2`), with the repaired minus signs in the two short
regimes (`2 * m - n ≤ h ≤ m - 1` and `0 ≤ h ≤ 2 * m - n - 1`). -/
theorem intervalVariance_case1_lt {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hm : 1 ≤ m) (hmn : m + 1 ≤ n) (hn2m : n ≤ 2 * m - 1) (hh : h ≤ 2 * n) :
    let q : ℝ := (Fintype.card F : ℝ)
    intervalVariance γ n m h =
      if m ≤ h then 0
      else if 2 * m - n ≤ h then
        q ^ h / q ^ n * (q ^ m - q ^ h)
      else
        q ^ (m + h) / q ^ (2 * n) *
          (q ^ n - q ^ m + ((2 * m - n - h : ℕ) : ℝ) * (q - 1) * q ^ (m - 1)) := by
  intro q
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [intervalVariance_eq_sub_div (by omega) hh]
  split_ifs with h1 h2
  · rw [secondMoment_case1_subcase1 hchar hγ hmn (by omega) h1 hh]
    have hexp : 2 * m + 2 * h = 2 * (m + h) := by omega
    rw [hexp, div_eq_mul_inv, mul_comm, sub_self]
  · rw [secondMoment_case1_subcase2 hchar hγ hmn (by omega) h2 (by omega)]
    have hpow2 : q ^ (2 * (m + h)) = q ^ (2 * m + 2 * h) := by congr 1; omega
    have h1' : q ^ (n + m + h) = q ^ n * (q ^ h * q ^ m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2' : q ^ (n + 2 * h) = q ^ n * (q ^ h * q ^ h) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3' : q ^ (2 * n) = q ^ n * q ^ n := by rw [← pow_add]; congr 1; omega
    change (q ^ (2 * n))⁻¹ * (q ^ (2 * m + 2 * h) + q ^ (n + m + h) - q ^ (n + 2 * h)) -
        q ^ (2 * (m + h)) / q ^ (2 * n) = _
    rw [hpow2, h1', h2', h3']
    field_simp [hq0]
    ring
  · rw [secondMoment_case1_subcase3 hchar hγ hmn (by omega) (by omega)]
    have hpow2 : q ^ (2 * (m + h)) = q ^ (2 * m + 2 * h) := by congr 1; omega
    have h1' : q ^ (n + m + h) = q ^ (m + h) * q ^ n := by rw [← pow_add]; congr 1; omega
    have h2' : q ^ (2 * m + h) = q ^ (m + h) * q ^ m := by rw [← pow_add]; congr 1; omega
    have h3' : q ^ (2 * m + h - 1) = q ^ (m + h) * q ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    change (q ^ (2 * n))⁻¹ *
        (q ^ (2 * m + 2 * h) + ↑(2 * m - n - h) * (q - 1) * q ^ (2 * m + h - 1) +
          q ^ (n + m + h) - q ^ (2 * m + h)) -
        q ^ (2 * (m + h)) / q ^ (2 * n) = _
    rw [hpow2, h1', h2', h3']
    field_simp [hq0]
    ring

/-- Theorem 1, Regime 2 (`1 ≤ m`, `n = 2 * m`, `h ≤ 2 * n`) over a finite field `F` of odd
characteristic (`ringChar F ≠ 2`), with the repaired minus sign for `0 ≤ h ≤ m - 1`. -/
theorem intervalVariance_case1_eq {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hm : 1 ≤ m) (hn : n = 2 * m) (hh : h ≤ 2 * n) :
    let q : ℝ := (Fintype.card F : ℝ)
    intervalVariance γ n m h =
      if m ≤ h then 0
      else q ^ h / q ^ n * (q ^ m - q ^ h) := by
  intro q
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [intervalVariance_eq_sub_div (by omega) hh]
  split_ifs with h1
  · rw [secondMoment_case1_subcase1 hchar hγ (by omega) (by omega) h1 hh]
    have hexp : 2 * m + 2 * h = 2 * (m + h) := by omega
    rw [hexp, div_eq_mul_inv, mul_comm, sub_self]
  · rw [secondMoment_case1_subcase2 hchar hγ (by omega) (by omega) (by omega) (by omega)]
    have hpow2 : q ^ (2 * (m + h)) = q ^ (2 * m + 2 * h) := by congr 1; omega
    have h1' : q ^ (n + m + h) = q ^ n * (q ^ h * q ^ m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2' : q ^ (n + 2 * h) = q ^ n * (q ^ h * q ^ h) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h3' : q ^ (2 * n) = q ^ n * q ^ n := by rw [← pow_add]; congr 1; omega
    change (q ^ (2 * n))⁻¹ * (q ^ (2 * m + 2 * h) + q ^ (n + m + h) - q ^ (n + 2 * h)) -
        q ^ (2 * (m + h)) / q ^ (2 * n) = _
    rw [hpow2, h1', h2', h3']
    field_simp [hq0]
    ring

/-- Theorem 1, Regime 3 (`1 ≤ m`, `2 * m + 1 ≤ n`, `h ≤ 2 * n`) over a finite field `F` of
odd characteristic (`ringChar F ≠ 2`). -/
theorem intervalVariance_case2 {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hm : 1 ≤ m) (hn2m : 2 * m + 1 ≤ n) (hh : h ≤ 2 * n) :
    let q : ℝ := (Fintype.card F : ℝ)
    intervalVariance γ n m h =
      if n ≤ h then 0
      else if 2 * m ≤ h then q ^ (2 * m + h) / q ^ (2 * n) * (q ^ n - q ^ h)
      else if m ≤ h then q ^ (2 * h) / q ^ (2 * n) * (q ^ n - q ^ (2 * m))
      else q ^ (m + h) / q ^ (2 * n) * (q ^ n - q ^ (m + h)) := by
  intro q
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [intervalVariance_eq_sub_div (by omega) hh]
  split_ifs with h1 h2 h3
  · rw [secondMoment_case2_subcase1 hchar hγ hn2m h1 hh]
    have hexp : 2 * m + 2 * h = 2 * (m + h) := by omega
    rw [hexp, div_eq_mul_inv, mul_comm, sub_self]
  · rw [secondMoment_case2_subcase2 hchar hγ hn2m h2 (by omega)]
    have h1' : q ^ (n + 2 * m + h) = q ^ (2 * m + h) * q ^ n := by rw [← pow_add]; congr 1; omega
    have h2' : q ^ (2 * (m + h)) = q ^ (2 * m + h) * q ^ h := by rw [← pow_add]; congr 1; omega
    change (q ^ (2 * n))⁻¹ * q ^ (n + 2 * m + h) - q ^ (2 * (m + h)) / q ^ (2 * n) = _
    rw [h1', h2']; field_simp [hq0]
  · rw [secondMoment_case2_subcase3 hchar hγ hn2m h3 (by omega)]
    have h1' : q ^ (n + 2 * h) = q ^ (2 * h) * q ^ n := by rw [← pow_add]; congr 1; omega
    have h2' : q ^ (2 * (m + h)) = q ^ (2 * h) * q ^ (2 * m) := by rw [← pow_add]; congr 1; omega
    change (q ^ (2 * n))⁻¹ * q ^ (n + 2 * h) - q ^ (2 * (m + h)) / q ^ (2 * n) = _
    rw [h1', h2']; field_simp [hq0]
  · rw [secondMoment_case2_subcase4 hchar hγ hn2m (by omega)]
    have h1' : q ^ (n + m + h) = q ^ (m + h) * q ^ n := by rw [← pow_add]; congr 1; omega
    have h2' : q ^ (2 * (m + h)) = q ^ (m + h) * q ^ (m + h) := by rw [← pow_add]; congr 1; omega
    change (q ^ (2 * n))⁻¹ * q ^ (n + m + h) - q ^ (2 * (m + h)) / q ^ (2 * n) = _
    rw [h1', h2']; field_simp [hq0]

/-- Theorem 1, Regime 4 (`m = 0`, `1 ≤ n`, `h ≤ 2 * n`) over a finite field `F` of odd
characteristic (`ringChar F ≠ 2`). -/
theorem intervalVariance_case_m_zero {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n h : ℕ}
    (hn : 1 ≤ n) (hh : h ≤ 2 * n) :
    let q : ℝ := (Fintype.card F : ℝ)
    intervalVariance γ n 0 h =
      if n ≤ h then 0
      else q ^ h / q ^ (2 * n) * (q ^ n - q ^ h) := by
  intro q
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [intervalVariance_eq_sub_div (by omega) hh]
  split_ifs with h1
  · rw [secondMoment_case2_subcase1 hchar hγ (by omega) h1 hh]
    have hexp : 2 * 0 + 2 * h = 2 * (0 + h) := by omega
    rw [hexp, div_eq_mul_inv, mul_comm, sub_self]
  · rw [secondMoment_case2_subcase2 hchar hγ (by omega) (by omega) (by omega)]
    have h1' : q ^ (n + 2 * 0 + h) = q ^ h * q ^ n := by rw [← pow_add]; congr 1; omega
    have h2' : q ^ (2 * (0 + h)) = q ^ h * q ^ h := by rw [← pow_add]; congr 1; omega
    change (q ^ (2 * n))⁻¹ * q ^ (n + 2 * 0 + h) - q ^ (2 * (0 + h)) / q ^ (2 * n) = _
    rw [h1', h2']; field_simp [hq0]

/-- **Main Theorem (Theorem 1 of Yiasemides, `arXiv:2204.04459v1`, repaired)**: complete
evaluation of the short-interval variance `intervalVariance γ n m h` for all `γ ≠ 0`, `m < n`,
and `h ≤ 2 * n` over any finite field `F` of odd characteristic (`ringChar F ≠ 2`), packaging all
four regimes (`m = 0`, `m + 1 ≤ n ≤ 2m - 1`, `n = 2m`, and `n ≥ 2m + 1`). -/
theorem intervalVariance_main_theorem {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {γ : F} (hγ : γ ≠ 0) {n m h : ℕ}
    (hmn : m < n) (hh : h ≤ 2 * n) :
    let q : ℝ := (Fintype.card F : ℝ)
    intervalVariance γ n m h =
      if m = 0 then
        if n ≤ h then 0 else q ^ h / q ^ (2 * n) * (q ^ n - q ^ h)
      else if n < 2 * m then
        if m ≤ h then 0
        else if 2 * m - n ≤ h then q ^ h / q ^ n * (q ^ m - q ^ h)
        else q ^ (m + h) / q ^ (2 * n) *
          (q ^ n - q ^ m + ((2 * m - n - h : ℕ) : ℝ) * (q - 1) * q ^ (m - 1))
      else if n = 2 * m then
        if m ≤ h then 0 else q ^ h / q ^ n * (q ^ m - q ^ h)
      else
        if n ≤ h then 0
        else if 2 * m ≤ h then q ^ (2 * m + h) / q ^ (2 * n) * (q ^ n - q ^ h)
        else if m ≤ h then q ^ (2 * h) / q ^ (2 * n) * (q ^ n - q ^ (2 * m))
        else q ^ (m + h) / q ^ (2 * n) * (q ^ n - q ^ (m + h)) := by
  intro q
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_eq_left rfl]
    exact intervalVariance_case_m_zero hchar hγ (by omega) hh
  · rw [ite_eq_right hm0]
    by_cases hlt : n < 2 * m
    · rw [ite_eq_left hlt]
      exact intervalVariance_case1_lt hchar hγ (by omega) (by omega) (by omega) hh
    · rw [ite_eq_right hlt]
      by_cases heq : n = 2 * m
      · rw [ite_eq_left heq]
        exact intervalVariance_case1_eq hchar hγ (by omega) heq hh
      · rw [ite_eq_right heq]
        exact intervalVariance_case2 hchar hγ (by omega) (by omega) hh

end MainVarianceTheorem

/-! ### 4. Compiling Sign-Error Counterexamples and Non-Degenerate Benchmarks over `ZMod 3` -/

section CounterexamplesAndBenchmarks

/-- Explicit `ZMod 3` counterexample to the printed `+q^h` sign in Theorem 1, Subcase 1.2
(`n = 2`, `m = 1`, `h = 0`, `γ = 1`): the exact variance is `2 / 9` (`= q^h / q^n * (q^m - q^h)`),
strictly different from the printed expression `q^h / q^n * (q^m + q^h) = 4 / 9`. -/
theorem intervalVariance_case1_subcase2_sign_counterexample :
    let q : ℝ := (Fintype.card (ZMod 3) : ℝ)
    intervalVariance (1 : ZMod 3) 2 1 0 = 2 / 9 ∧
      q ^ 0 / q ^ 2 * (q ^ 1 + q ^ 0) = 4 / 9 ∧
      intervalVariance (1 : ZMod 3) 2 1 0 ≠ q ^ 0 / q ^ 2 * (q ^ 1 + q ^ 0) := by
  intro q
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    have h3 : ringChar (ZMod 3) = 3 := ringChar.eq_iff.mpr (ZMod.charP 3)
    omega
  have hcard : q = 3 := by dsimp [q]; exact_mod_cast ZMod.card 3
  have hvar := intervalVariance_case1_eq (F := ZMod 3) hchar (γ := (1 : ZMod 3))
    one_ne_zero (n := 2) (m := 1) (h := 0) (by omega) rfl (by omega)
  dsimp only at hvar
  rw [ite_eq_right (by omega),
    show (Fintype.card (ZMod 3) : ℝ) = 3 by exact_mod_cast ZMod.card 3] at hvar
  rw [hvar, hcard]
  norm_num

/-- Explicit `ZMod 3` counterexample to the printed `+q^m` sign in Theorem 1, Subcase 1.3
(`n = 3`, `m = 2`, `h = 0`, `γ = 1`): the exact variance is `8 / 27`, strictly different from the
printed expression `q^(m+h)/q^(2n) * (q^n + q^m + (2m-n-h)(q-1)q^(m-1)) = 14 / 27`. -/
theorem intervalVariance_case1_subcase3_sign_counterexample :
    let q : ℝ := (Fintype.card (ZMod 3) : ℝ)
    intervalVariance (1 : ZMod 3) 3 2 0 = 8 / 27 ∧
      q ^ (2 + 0) / q ^ (2 * 3) * (q ^ 3 + q ^ 2 + (1 : ℝ) * (q - 1) * q ^ (2 - 1)) = 14 / 27 ∧
      intervalVariance (1 : ZMod 3) 3 2 0 ≠
        q ^ (2 + 0) / q ^ (2 * 3) * (q ^ 3 + q ^ 2 + (1 : ℝ) * (q - 1) * q ^ (2 - 1)) := by
  intro q
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    have h3 : ringChar (ZMod 3) = 3 := ringChar.eq_iff.mpr (ZMod.charP 3)
    omega
  have hcard : q = 3 := by dsimp [q]; exact_mod_cast ZMod.card 3
  have hvar := intervalVariance_case1_lt (F := ZMod 3) hchar (γ := (1 : ZMod 3))
    one_ne_zero (n := 3) (m := 2) (h := 0) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hvar
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show (Fintype.card (ZMod 3) : ℝ) = 3 by exact_mod_cast ZMod.card 3] at hvar
  rw [hvar, hcard]
  norm_num

/-- Non-degenerate joint-satisfiability benchmarks over `ZMod 3` covering all four regimes of
`intervalVariance_main_theorem` (`m = 0`, `m + 1 ≤ n ≤ 2m - 1`, `n = 2m`, and `n ≥ 2m + 1`) with
non-unit quadratic parameter `γ = 2` (`γ ≠ 0`). -/
theorem intervalVariance_benchmarks_zmod_three :
    intervalVariance (2 : ZMod 3) 1 0 0 = 2 / 9 ∧
      intervalVariance (2 : ZMod 3) 2 1 0 = 2 / 9 ∧
      intervalVariance (2 : ZMod 3) 3 2 1 = 2 / 3 ∧
      intervalVariance (2 : ZMod 3) 3 2 0 = 8 / 27 ∧
      intervalVariance (2 : ZMod 3) 3 1 2 = 2 ∧
      intervalVariance (2 : ZMod 3) 3 1 1 = 2 / 9 ∧
      intervalVariance (2 : ZMod 3) 3 1 0 = 8 / 81 ∧
      intervalVariance (2 : ZMod 3) 3 1 3 = 0 := by
  have hchar : ringChar (ZMod 3) ≠ 2 := by
    have h3 : ringChar (ZMod 3) = 3 := ringChar.eq_iff.mpr (ZMod.charP 3)
    omega
  have hγ : (2 : ZMod 3) ≠ 0 := by decide
  have hcard : (Fintype.card (ZMod 3) : ℝ) = 3 := by exact_mod_cast ZMod.card 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := intervalVariance_case_m_zero (F := ZMod 3) hchar hγ (n := 1) (h := 0)
      (by omega) (by omega)
    dsimp only at h; rw [ite_eq_right (by omega), hcard] at h; rw [h]; norm_num
  · have h := intervalVariance_case1_eq (F := ZMod 3) hchar hγ (n := 2) (m := 1) (h := 0)
      (by omega) rfl (by omega)
    dsimp only at h; rw [ite_eq_right (by omega), hcard] at h; rw [h]; norm_num
  · have h := intervalVariance_case1_lt (F := ZMod 3) hchar hγ (n := 3) (m := 2) (h := 1)
      (by omega) (by omega) (by omega) (by omega)
    dsimp only at h
    rw [ite_eq_right (by omega), ite_eq_left (by omega), hcard] at h; rw [h]; norm_num
  · have h := intervalVariance_case1_lt (F := ZMod 3) hchar hγ (n := 3) (m := 2) (h := 0)
      (by omega) (by omega) (by omega) (by omega)
    dsimp only at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hcard] at h; rw [h]; norm_num
  · have h := intervalVariance_case2 (F := ZMod 3) hchar hγ (n := 3) (m := 1) (h := 2)
      (by omega) (by omega) (by omega)
    dsimp only at h
    rw [ite_eq_right (by omega), ite_eq_left (by omega), hcard] at h; rw [h]; norm_num
  · have h := intervalVariance_case2 (F := ZMod 3) hchar hγ (n := 3) (m := 1) (h := 1)
      (by omega) (by omega) (by omega)
    dsimp only at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hcard] at h
    rw [h]; norm_num
  · have h := intervalVariance_case2 (F := ZMod 3) hchar hγ (n := 3) (m := 1) (h := 0)
      (by omega) (by omega) (by omega)
    dsimp only at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hcard] at h
    rw [h]; norm_num
  · have h := intervalVariance_case2 (F := ZMod 3) hchar hγ (n := 3) (m := 1) (h := 3)
      (by omega) (by omega) (by omega)
    dsimp only at h; rw [ite_eq_left (by omega)] at h; exact h

end CounterexamplesAndBenchmarks

end Papers.arxiv_2204_04459
