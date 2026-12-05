module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.RmmTheorem2
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naive RMM Data Movement Distance: Theorem 4

This module formalizes Section 5.3 (Theorem 4) of `arXiv:2203.02536`
(`main.tex` lines 638–742):

* **Theorem 4 (`rmm_traceDmd_isEquivalent`, `theorem4_rmm_dmd_upper_bound`,
  `theorem4_rmm_dmd_lower_bound_false`)**: exact asymptotic DMD of naive RMM (`rmmTrace k`),
  `traceDmd (rmmTrace k) ~ rmmDmdConst * (2^k)^(7/2)` with `8.27 < rmmDmdConst < 8.28`.
  This confirms Theorem 4's upper bound `< 13.46 * N^{3.5}` and publicly refutes Theorem 4's
  literal lower bound `12.82 * N^{3.5} < ~(D_{RMM}(N))` (`main.tex:738`), while also verifying the
  paper's symbolic constants (`12.82 < paperRmmLowConst` and `paperRmmUpConst < 13.46`).
-/

public section

namespace Papers.arxiv_2203_02536

open scoped Asymptotics

open Filter Asymptotics

/-! ### Part 1: Theorem 4 (Exact Asymptotic DMD of Naive RMM) -/

section Theorem4

/-- Exact asymptotic leading constant of `traceDmd (rmmTrace k) / (2^k)^(7/2)` (`≈ 8.272032`). -/
noncomputable def rmmDmdConst : ℝ :=
  (Real.sqrt 2 + 1) *
    ((Real.sqrt (7 / 2) + Real.sqrt (5 / 2) + Real.sqrt 3 + Real.sqrt 2 +
      Real.sqrt (3 / 2) + Real.sqrt (1 / 2) + 1) / 8 +
     (Real.sqrt (24 / 7) + Real.sqrt (48 / 7)) / 2)

/-- Paper's symbolic lower-bound constant (`main.tex:698-733`, `≈ 12.8278`). -/
noncomputable def paperRmmLowConst : ℝ :=
  (2 + Real.sqrt 5 + Real.sqrt 6 + Real.sqrt 7 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 +
    Real.sqrt 14 + Real.sqrt 10) / 4 +
  (3 + 2 * Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 6) / 4 +
  8 / (4 * Real.sqrt 2 - 1) + 8 * Real.sqrt 3 / (4 * Real.sqrt 2 - 1)

/-- Paper's symbolic upper-bound constant (`main.tex:698-733`, `≈ 13.4523`). -/
noncomputable def paperRmmUpConst : ℝ :=
  (2 + Real.sqrt 5 + Real.sqrt 6 + Real.sqrt 7 + 2 * Real.sqrt 2 + 2 * Real.sqrt 3 +
    Real.sqrt 14 + Real.sqrt 10) / 4 +
  (3 + 2 * Real.sqrt 2 + Real.sqrt 3 + Real.sqrt 6) / 4 +
  4 * Real.sqrt 6 / (4 * Real.sqrt 2 - 1) + 4 * Real.sqrt 14 / (4 * Real.sqrt 2 - 1)

/-- Numerical enclosure of the exact RMM DMD constant: `8.27 < rmmDmdConst < 8.28`. -/
theorem rmmDmdConst_bounds : (8.27 : ℝ) < rmmDmdConst ∧ rmmDmdConst < (8.28 : ℝ) := by
  unfold rmmDmdConst
  have hs2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs72_lo : (1.8708 : ℝ) < Real.sqrt (7 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs72_hi : Real.sqrt (7 / 2) < (1.8709 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs52_lo : (1.5811 : ℝ) < Real.sqrt (5 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs52_hi : Real.sqrt (5 / 2) < (1.5812 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs32_lo : (1.2247 : ℝ) < Real.sqrt (3 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs32_hi : Real.sqrt (3 / 2) < (1.2248 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs12_lo : (0.7071 : ℝ) < Real.sqrt (1 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs12_hi : Real.sqrt (1 / 2) < (0.7072 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs24_lo : (1.8516 : ℝ) < Real.sqrt (24 / 7) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs24_hi : Real.sqrt (24 / 7) < (1.8517 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs48_lo : (2.6186 : ℝ) < Real.sqrt (48 / 7) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs48_hi : Real.sqrt (48 / 7) < (2.6187 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · have hA : (3.4263 : ℝ) <
        (Real.sqrt (7 / 2) + Real.sqrt (5 / 2) + Real.sqrt 3 + Real.sqrt 2 +
          Real.sqrt (3 / 2) + Real.sqrt (1 / 2) + 1) / 8 +
        (Real.sqrt (24 / 7) + Real.sqrt (48 / 7)) / 2 := by linarith
    nlinarith
  · have hA : (Real.sqrt (7 / 2) + Real.sqrt (5 / 2) + Real.sqrt 3 + Real.sqrt 2 +
          Real.sqrt (3 / 2) + Real.sqrt (1 / 2) + 1) / 8 +
        (Real.sqrt (24 / 7) + Real.sqrt (48 / 7)) / 2 < (3.4266 : ℝ) := by linarith
    nlinarith

/-- Verification of the paper's lines 698–733 symbolic constants:
`12.82 < paperRmmLowConst` and `paperRmmUpConst < 13.46`. -/
theorem theorem4_paper_symbolic_bounds :
    (12.82 : ℝ) < paperRmmLowConst ∧ paperRmmUpConst < (13.46 : ℝ) := by
  unfold paperRmmLowConst paperRmmUpConst
  have hs2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs5_lo : (2.2360 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : Real.sqrt 5 < (2.2361 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs6_lo : (2.4494 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs6_hi : Real.sqrt 6 < (2.4495 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs7_lo : (2.6457 : ℝ) < Real.sqrt 7 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs7_hi : Real.sqrt 7 < (2.6458 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs10_lo : (3.1622 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs10_hi : Real.sqrt 10 < (3.1623 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs14_lo : (3.7416 : ℝ) < Real.sqrt 14 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs14_hi : Real.sqrt 14 < (3.7417 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hd_pos : 0 < 4 * Real.sqrt 2 - 1 := by linarith
  have h1 : (1.7178 : ℝ) < 8 / (4 * Real.sqrt 2 - 1) := by
    rw [lt_div_iff₀ hd_pos]; linarith
  have h2 : (2.9753 : ℝ) < 8 * Real.sqrt 3 / (4 * Real.sqrt 2 - 1) := by
    rw [lt_div_iff₀ hd_pos]; linarith
  have h3 : 4 * Real.sqrt 6 / (4 * Real.sqrt 2 - 1) < (2.1041 : ℝ) := by
    rw [div_lt_iff₀ hd_pos]; linarith
  have h4 : 4 * Real.sqrt 14 / (4 * Real.sqrt 2 - 1) < (3.2141 : ℝ) := by
    rw [div_lt_iff₀ hd_pos]; linarith
  exact ⟨by linarith, by linarith⟩

private theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / Real.sqrt y := by
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsum : 0 < Real.sqrt x + Real.sqrt y := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg x) hsy
  have hmul : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    have hx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    nlinarith
  have heq : Real.sqrt x - Real.sqrt y = (x - y) / (Real.sqrt x + Real.sqrt y) := by
    rw [eq_div_iff hsum.ne', hmul]
  rw [heq, abs_div, abs_of_pos hsum]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hsy (by linarith [Real.sqrt_nonneg x])

private theorem sum_tempCount_exact (m : ℕ) :
    21 * (∑ r ∈ Finset.range m, tempCount (2 ^ r)) + 7 * (2 ^ m) ^ 2 = 6 * (2 ^ m) ^ 3 + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hT : tempCount (2 ^ m) = (2 ^ m) ^ 2 * (2 * 2 ^ m - 1) := rfl
    rw [hT]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 * 2 ^ m := by omega
    zify [h2] at ih ⊢
    rw [pow_succ (2 : ℤ) m]
    linarith [show (21 : ℤ) * ((2 ^ m : ℤ) ^ 2 * (2 * (2 ^ m : ℤ) - 1)) +
        7 * ((2 ^ m : ℤ) * 2) ^ 2 - 7 * (2 ^ m : ℤ) ^ 2 =
        6 * ((2 ^ m : ℤ) * 2) ^ 3 - 6 * (2 ^ m : ℤ) ^ 3 by ring]

private theorem sum_pow_four_le (n : ℕ) :
    ∑ r ∈ Finset.range n, (4 : ℕ) ^ r ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem fABPrime_le (m i j : ℕ) : fABPrime m i j ≤ 4 * (2 ^ m) ^ 2 := by
  induction m generalizing i j with
  | zero => simp [fABPrime_zero]
  | succ m ih =>
    cases m with
    | zero =>
      rw [fABPrime_one]
      split_ifs <;> norm_num
    | succ r =>
      rw [fABPrime_add_two]
      have h2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by ring
      have hsq : (2 ^ (r + 2)) ^ 2 = 4 * (2 ^ (r + 1)) ^ 2 := by rw [h2]; ring
      rw [hsq]
      split_ifs <;>
        first
        | omega
        | (have := ih i j; omega)
        | (have := ih i (j - 2 ^ (r + 1)); omega)
        | (have := ih (i - 2 ^ (r + 1)) j; omega)
        | (have := ih (i - 2 ^ (r + 1)) (j - 2 ^ (r + 1)); omega)

private theorem gABPrime_le (m i j : ℕ) : gABPrime m i j ≤ 4 * (2 ^ m) ^ 2 := by
  induction m generalizing i j with
  | zero =>
    rw [gABPrime_zero]; split_ifs <;> norm_num
  | succ m ih =>
    rw [gABPrime_succ]
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hsq : (2 ^ (m + 1)) ^ 2 = 4 * (2 ^ m) ^ 2 := by rw [h2]; ring
    split_ifs
    all_goals first
      | (have := ih i j; omega)
      | (have := ih i (j - 2 ^ (m + 1)); omega)
      | (have := ih (i - 2 ^ (m + 1)) j; omega)
      | (have := ih (i - 2 ^ (m + 1)) (j - 2 ^ (m + 1)); omega)

private theorem rmmF_approx {m i j : ℕ} (hm : 1 ≤ m) :
    |(rmmF m i j : ℝ) - (24 / 7 : ℝ) * (2 ^ m : ℝ) ^ 3| ≤ 25 * (2 ^ m : ℝ) ^ 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set l := 2 ^ (r + 1)
  have hl2 : 2 ≤ l := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    change 2 ≤ 2 ^ (r + 1); rw [pow_succ]; omega
  have hl2_le : l ^ 2 ≤ 2 * l ^ 3 :=
    calc l ^ 2 = l ^ 2 * 1 := (mul_one _).symm
      _ ≤ l ^ 2 * (2 * l) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * l ^ 3 := by ring
  have h2l2_le : 2 * l ^ 2 ≤ 2 * l ^ 3 :=
    calc 2 * l ^ 2 = (2 * l ^ 2) * 1 := (mul_one _).symm
      _ ≤ (2 * l ^ 2) * l := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * l ^ 3 := by ring
  rw [rmmF_eq_add_fABPrime, fTemp_succ_eq]
  have hsum : 21 * (∑ s ∈ Finset.range (r + 1), tempCount (2 ^ s)) + 7 * l ^ 2 =
      6 * l ^ 3 + 1 := sum_tempCount_exact (r + 1)
  have hdiv : l / 2 = 2 ^ r := by
    change 2 ^ (r + 1) / 2 = 2 ^ r
    rw [pow_succ]; exact Nat.mul_div_left _ (by omega)
  have hT_l : tempCount l = 2 * l ^ 3 - l ^ 2 := tempCount_eq_sub (by omega)
  have hT_half : 8 * tempCount (l / 2) = 2 * l ^ 3 - 2 * l ^ 2 := by
    rw [hdiv, tempCount_eq_sub Nat.one_le_two_pow]
    have h2r : 2 * 2 ^ r = l := by change 2 * 2 ^ r = 2 ^ (r + 1); ring
    have h1 : (2 ^ r) ^ 2 ≤ 2 * (2 ^ r) ^ 3 :=
      calc (2 ^ r) ^ 2 = (2 ^ r) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (2 ^ r) ^ 2 * (2 * 2 ^ r) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (2 ^ r) ^ 3 := by ring
    zify [h1, h2l2_le]
    have h2rZ : (2 : ℤ) * (2 : ℤ) ^ r = (l : ℤ) := by exact_mod_cast h2r
    rw [← h2rZ]; ring
  have hjSum_le : (∑ s ∈ Finset.range (r + 1 + 1),
      if 2 ^ s ≤ (j % (2 * l)) % 2 ^ (s + 1) then 4 ^ s else 0) ≤ 4 * l ^ 2 := by
    calc _ ≤ ∑ s ∈ Finset.range (r + 1 + 1), (4 : ℕ) ^ s :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      _ ≤ 4 ^ (r + 1 + 1) := sum_pow_four_le _
      _ = 4 * l ^ 2 := by
          change 4 ^ (r + 1 + 1) = 4 * (2 ^ (r + 1)) ^ 2
          rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          norm_num; ring
  have hiSum_le : (∑ s ∈ Finset.range (r + 1),
      if 2 ^ s ≤ (i % l) % 2 ^ (s + 1) then 2 * 4 ^ s else 0) ≤ 2 * l ^ 2 := by
    calc _ ≤ ∑ s ∈ Finset.range (r + 1), 2 * (4 : ℕ) ^ s :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      _ = 2 * ∑ s ∈ Finset.range (r + 1), (4 : ℕ) ^ s := (Finset.mul_sum ..).symm
      _ ≤ 2 * 4 ^ (r + 1) := Nat.mul_le_mul_left 2 (sum_pow_four_le _)
      _ = 2 * l ^ 2 := by
          change 2 * 4 ^ (r + 1) = 2 * (2 ^ (r + 1)) ^ 2
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 (r + 1)]
  have hfAB_le : fABPrime (r + 1) i (j % l) ≤ 4 * l ^ 2 := fABPrime_le (r + 1) i (j % l)
  set S := ∑ s ∈ Finset.range (r + 1), tempCount (2 ^ s)
  have hS_eq : ∑ s ∈ Finset.range (r + 1), 2 * tempCount (2 ^ s) = 2 * S := by
    rw [← Finset.mul_sum]
  have hsub_sum : 2 * S ≤ tempCount l + 2 * l ^ 2 + 8 * tempCount (l / 2) := by
    have : 21 * (2 * S) ≤ 21 * (tempCount l + 2 * l ^ 2 + 8 * tempCount (l / 2)) := by
      rw [hT_l, hT_half]
      have h1 : (21 : ℤ) * (2 * (S : ℤ)) ≤
          21 * (2 * (l : ℤ) ^ 3 - (l : ℤ) ^ 2 + 2 * (l : ℤ) ^ 2 +
            (2 * (l : ℤ) ^ 3 - 2 * (l : ℤ) ^ 2)) := by
        have hsumZ : (21 : ℤ) * (S : ℤ) + 7 * (l : ℤ) ^ 2 = 6 * (l : ℤ) ^ 3 + 1 := by
          exact_mod_cast hsum
        have hl3Z : (2 : ℤ) * (l : ℤ) ^ 2 ≤ (l : ℤ) ^ 3 := by
          have : 2 * l ^ 2 ≤ l ^ 3 :=
            calc 2 * l ^ 2 = l ^ 2 * 2 := by ring
              _ ≤ l ^ 2 * l := Nat.mul_le_mul_left _ hl2
              _ = l ^ 3 := by ring
          exact_mod_cast this
        have hl2Z : (4 : ℤ) ≤ (l : ℤ) ^ 2 := by
          have : 4 ≤ l ^ 2 :=
            calc 4 = 2 * 2 := by norm_num
              _ ≤ l * l := Nat.mul_le_mul hl2 hl2
              _ = l ^ 2 := by ring
          exact_mod_cast this
        linarith only [hsumZ, hl3Z, hl2Z]
      zify [hl2_le, h2l2_le]; exact h1
    omega
  set jS := ∑ s ∈ Finset.range (r + 1 + 1),
    if 2 ^ s ≤ (j % (2 * l)) % 2 ^ (s + 1) then 4 ^ s else 0
  set iS := ∑ s ∈ Finset.range (r + 1),
    if 2 ^ s ≤ (i % l) % 2 ^ (s + 1) then 2 * 4 ^ s else 0
  have hS_R : (21 : ℝ) * (S : ℝ) = 6 * (l : ℝ) ^ 3 - 7 * (l : ℝ) ^ 2 + 1 := by
    have hZ : (21 : ℤ) * (S : ℤ) + 7 * (l : ℤ) ^ 2 = 6 * (l : ℤ) ^ 3 + 1 := by
      exact_mod_cast hsum
    have hR : (21 : ℝ) * (S : ℝ) + 7 * (l : ℝ) ^ 2 = 6 * (l : ℝ) ^ 3 + 1 := by exact_mod_cast hZ
    linarith only [hR]
  have hTl_R : (tempCount l : ℝ) = 2 * (l : ℝ) ^ 3 - (l : ℝ) ^ 2 := by
    have hZ : (tempCount l : ℤ) = 2 * (l : ℤ) ^ 3 - (l : ℤ) ^ 2 := by
      zify [hl2_le] at hT_l; exact hT_l
    exact_mod_cast hZ
  have hTh_R : (8 : ℝ) * (tempCount (l / 2) : ℝ) = 2 * (l : ℝ) ^ 3 - 2 * (l : ℝ) ^ 2 := by
    have hZ : (8 : ℤ) * (tempCount (l / 2) : ℤ) = 2 * (l : ℤ) ^ 3 - 2 * (l : ℤ) ^ 2 := by
      zify [h2l2_le] at hT_half; exact hT_half
    exact_mod_cast hZ
  have hcast : ((tempCount l + 2 * l ^ 2 + 8 * tempCount (l / 2) - 2 * S + jS + iS +
      (4 * l ^ 2 + fABPrime (r + 1) i (j % l)) : ℕ) : ℝ) =
      (tempCount l : ℝ) + 2 * (l : ℝ) ^ 2 + 8 * (tempCount (l / 2) : ℝ) - 2 * (S : ℝ) +
        (jS : ℝ) + (iS : ℝ) + 4 * (l : ℝ) ^ 2 + (fABPrime (r + 1) i (j % l) : ℝ) := by
    push_cast [Nat.cast_sub hsub_sum]
    ring
  rw [show (2 ^ (r + 1) : ℝ) = (l : ℝ) from by dsimp only [l]; push_cast; rfl]
  change |((tempCount l + 2 * l ^ 2 + 8 * tempCount (2 ^ r) -
      ∑ s ∈ Finset.range (r + 1), 2 * tempCount (2 ^ s) + jS + iS +
      (4 * l ^ 2 + fABPrime (r + 1) i (j % l)) : ℕ) : ℝ) - (24 / 7 : ℝ) * (l : ℝ) ^ 3| ≤
    25 * (l : ℝ) ^ 2
  rw [← hdiv, hS_eq, hcast, hTl_R, hTh_R]
  have hjR : (jS : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by exact_mod_cast hjSum_le
  have hiR : (iS : ℝ) ≤ 2 * (l : ℝ) ^ 2 := by exact_mod_cast hiSum_le
  have hfR : (fABPrime (r + 1) i (j % l) : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by exact_mod_cast hfAB_le
  have hl_sq : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by
    have : 1 ≤ l ^ 2 :=
      calc 1 ≤ 2 * 2 := by norm_num
        _ ≤ l * l := Nat.mul_le_mul hl2 hl2
        _ = l ^ 2 := by ring
    exact_mod_cast this
  have hj0 : (0 : ℝ) ≤ (jS : ℝ) := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ (iS : ℝ) := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ (fABPrime (r + 1) i (j % l) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith only [hS_R, hjR, hiR, hfR, hl_sq, hj0, hi0, hf0]

private theorem rmmG_approx {m i j : ℕ} (hm : 1 ≤ m) :
    |(rmmG m i j : ℝ) - (48 / 7 : ℝ) * (2 ^ m : ℝ) ^ 3| ≤ 25 * (2 ^ m : ℝ) ^ 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set l := 2 ^ (r + 1)
  have hl2 : 2 ≤ l := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    change 2 ≤ 2 ^ (r + 1); rw [pow_succ]; omega
  rw [rmmG_eq_add_gABPrime, gTemp_succ_eq]
  have hsum : 21 * (∑ s ∈ Finset.range (r + 1), tempCount (2 ^ s)) + 7 * l ^ 2 =
      6 * l ^ 3 + 1 := sum_tempCount_exact (r + 1)
  have hT_l : tempCount l = 2 * l ^ 3 - l ^ 2 := tempCount_eq_sub (by omega)
  have hiSum_le : (∑ s ∈ Finset.range (r + 1 + 1),
      if 2 ^ s ≤ i % 2 ^ (s + 1) then 4 ^ s else 0) ≤ 4 * l ^ 2 := by
    calc _ ≤ ∑ s ∈ Finset.range (r + 1 + 1), (4 : ℕ) ^ s :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      _ ≤ 4 ^ (r + 1 + 1) := sum_pow_four_le _
      _ = 4 * l ^ 2 := by
          change 4 ^ (r + 1 + 1) = 4 * (2 ^ (r + 1)) ^ 2
          rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          norm_num; ring
  have hjSum_le : (∑ s ∈ Finset.range (r + 1 + 1),
      if 2 ^ s ≤ (j % l) % 2 ^ (s + 1) then 4 ^ s else 0) ≤ 4 * l ^ 2 := by
    calc _ ≤ ∑ s ∈ Finset.range (r + 1 + 1), (4 : ℕ) ^ s :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
      _ ≤ 4 ^ (r + 1 + 1) := sum_pow_four_le _
      _ = 4 * l ^ 2 := by
          change 4 ^ (r + 1 + 1) = 4 * (2 ^ (r + 1)) ^ 2
          rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
          norm_num; ring
  have hgAB_le : gABPrime (r + 1) i j ≤ 4 * l ^ 2 := gABPrime_le (r + 1) i j
  set S := ∑ s ∈ Finset.range (r + 1), tempCount (2 ^ s)
  have hS_eq : ∑ s ∈ Finset.range (r + 1), 4 * tempCount (2 ^ s) = 4 * S := by
    rw [← Finset.mul_sum]
  have hsub' : 4 * S ≤ 4 * tempCount l + 2 * l ^ 2 := by
    have : 21 * (4 * S) ≤ 21 * (4 * tempCount l + 2 * l ^ 2) := by
      rw [hT_l]
      have h1 : l ^ 2 ≤ 2 * l ^ 3 := by nlinarith
      zify [h1] at hsum ⊢; nlinarith
    omega
  have hS_R : (21 : ℝ) * (S : ℝ) = 6 * (l : ℝ) ^ 3 - 7 * (l : ℝ) ^ 2 + 1 := by
    have hZ : (21 : ℤ) * (S : ℤ) + 7 * (l : ℤ) ^ 2 = 6 * (l : ℤ) ^ 3 + 1 := by
      exact_mod_cast hsum
    have hR : (21 : ℝ) * (S : ℝ) + 7 * (l : ℝ) ^ 2 = 6 * (l : ℝ) ^ 3 + 1 := by exact_mod_cast hZ
    linarith
  have hTl_R : (tempCount l : ℝ) = 2 * (l : ℝ) ^ 3 - (l : ℝ) ^ 2 := by
    have h1 : l ^ 2 ≤ 2 * l ^ 3 := by nlinarith
    have hZ : (tempCount l : ℤ) = 2 * (l : ℤ) ^ 3 - (l : ℤ) ^ 2 := by
      zify [h1] at hT_l; exact hT_l
    exact_mod_cast hZ
  set iS := ∑ s ∈ Finset.range (r + 1 + 1),
    if 2 ^ s ≤ i % 2 ^ (s + 1) then 4 ^ s else 0
  set jS := ∑ s ∈ Finset.range (r + 1 + 1),
    if 2 ^ s ≤ (j % l) % 2 ^ (s + 1) then 4 ^ s else 0
  have hcast : ((4 * tempCount l + 2 * l ^ 2 - 4 * S + iS + jS +
      (6 * l ^ 2 + gABPrime (r + 1) i j) : ℕ) : ℝ) =
      4 * (tempCount l : ℝ) + 2 * (l : ℝ) ^ 2 - 4 * (S : ℝ) + (iS : ℝ) + (jS : ℝ) +
        6 * (l : ℝ) ^ 2 + (gABPrime (r + 1) i j : ℝ) := by
    push_cast [Nat.cast_sub hsub']; ring
  rw [show (2 ^ (r + 1) : ℝ) = (l : ℝ) from by dsimp only [l]; push_cast; rfl]
  change |((4 * tempCount l + 2 * l ^ 2 - ∑ s ∈ Finset.range (r + 1), 4 * tempCount (2 ^ s) +
      iS + jS + (6 * l ^ 2 + gABPrime (r + 1) i j) : ℕ) : ℝ) - (48 / 7 : ℝ) * (l : ℝ) ^ 3| ≤
    25 * (l : ℝ) ^ 2
  rw [hS_eq, hcast, hTl_R]
  have hiR : (iS : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by exact_mod_cast hiSum_le
  have hjR : (jS : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by exact_mod_cast hjSum_le
  have hgR : (gABPrime (r + 1) i j : ℝ) ≤ 4 * (l : ℝ) ^ 2 := by exact_mod_cast hgAB_le
  have hl2R : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
  rw [abs_le]
  constructor <;> nlinarith [show (0 : ℝ) ≤ (iS : ℝ) by positivity,
    show (0 : ℝ) ≤ (jS : ℝ) by positivity,
    show (0 : ℝ) ≤ (gABPrime (r + 1) i j : ℝ) by positivity]

private theorem dt1_quad_approx {h i j : ℕ} (hh : 1 ≤ h) (hi : i < 2 * h) (hj : j < 2 * h) :
    let l := 2 * h
    |(dt1 l i j : ℝ) -
      (if i < h then (if j < h then (7 / 2 : ℝ) else 3)
       else (if j < h then (5 / 2 : ℝ) else 2)) * (l : ℝ) ^ 3| ≤ 5 * (l : ℝ) ^ 2 := by
  intro l
  rw [dt1_two_mul hh]
  dsimp only
  rw [dt1D1_two_mul hh, dt1D2_two_mul hh]
  have hl2 : (2 * h) ^ 2 / 2 = 2 * h ^ 2 := by
    have : (2 * h) ^ 2 = 2 * (2 * h ^ 2) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  have h2 : 2 ≤ 28 * h ^ 3 + 12 * h ^ 2 := by nlinarith
  have h3 : 2 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h := by nlinarith
  have hlR : (l : ℝ) = 2 * (h : ℝ) := by dsimp only [l]; push_cast; ring
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hiR : (i : ℝ) < 2 * (h : ℝ) := by exact_mod_cast hi
  have hjR : (j : ℝ) < 2 * (h : ℝ) := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  by_cases hih : i < h <;> by_cases hjh : j < h <;> simp only [hih, hjh, ↓reduceIte]
  · have h6 : j ≤ 28 * h ^ 3 + 12 * h ^ 2 - 2 := by zify [h2]; nlinarith
    have hcast : ((28 * h ^ 3 + 12 * h ^ 2 - 2 - j : ℕ) : ℝ) =
        28 * (h : ℝ) ^ 3 + 12 * (h : ℝ) ^ 2 - 2 - (j : ℝ) := by
      push_cast [Nat.cast_sub h6, Nat.cast_sub h2]; ring
    rw [hcast, hlR, abs_le]; constructor <;> nlinarith only [hhR, hjR, hj0]
  · have hjge : h ≤ j := by omega
    have hjgeR : (h : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjge
    have h6 : h ^ 2 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 + (i + 1) * h := by zify [h3]; nlinarith
    have h7 : j - h ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 + (i + 1) * h - h ^ 2 := by
      zify [h3, h6, hjge]; nlinarith
    have hcast : ((24 * h ^ 3 + 12 * h ^ 2 + h - 2 + (i + 1) * h - h ^ 2 - (j - h) : ℕ) : ℝ) =
        24 * (h : ℝ) ^ 3 + 12 * (h : ℝ) ^ 2 + (h : ℝ) - 2 + ((i : ℝ) + 1) * (h : ℝ) -
          (h : ℝ) ^ 2 - ((j : ℝ) - (h : ℝ)) := by
      push_cast [Nat.cast_sub h7, Nat.cast_sub h6, Nat.cast_sub h3, Nat.cast_sub hjge]; ring
    rw [hcast, hlR, abs_le]
    constructor <;> nlinarith only [hhR, hiR, hjR, hi0, hjgeR]
  · have h6 : 2 * h ^ 2 ≤ (2 * h) ^ 3 := by nlinarith
    have h7 : (2 * h) ^ 3 - 2 * h ^ 2 ≤ 28 * h ^ 3 + 12 * h ^ 2 - 2 := by zify [h2, h6]; nlinarith
    have h8 : j ≤ 28 * h ^ 3 + 12 * h ^ 2 - 2 - ((2 * h) ^ 3 - 2 * h ^ 2) := by
      zify [h2, h6, h7]; nlinarith
    rw [hl2]
    have hcast : ((28 * h ^ 3 + 12 * h ^ 2 - 2 - ((2 * h) ^ 3 - 2 * h ^ 2) - j : ℕ) : ℝ) =
        28 * (h : ℝ) ^ 3 + 12 * (h : ℝ) ^ 2 - 2 - ((2 * (h : ℝ)) ^ 3 - 2 * (h : ℝ) ^ 2) -
          (j : ℝ) := by
      push_cast [Nat.cast_sub h8, Nat.cast_sub h7, Nat.cast_sub h6, Nat.cast_sub h2]; ring
    rw [hcast, hlR, abs_le]; constructor <;> nlinarith only [hhR, hjR, hj0]
  · have hige : h ≤ i := by omega
    have hjge : h ≤ j := by omega
    have higeR : (h : ℝ) ≤ (i : ℝ) := by exact_mod_cast hige
    have hjgeR : (h : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjge
    have h6 : (2 * h) ^ 3 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 := by zify [h3]; nlinarith
    have h7 : h ^ 2 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h - 2 - (2 * h) ^ 3 + (i - h + 1) * h := by
      zify [h3, h6, hige]; nlinarith
    have h8 : j - h ≤
        24 * h ^ 3 + 12 * h ^ 2 + h - 2 - (2 * h) ^ 3 + (i - h + 1) * h - h ^ 2 := by
      zify [h3, h6, h7, hige, hjge]; nlinarith
    have hcast : ((24 * h ^ 3 + 12 * h ^ 2 + h - 2 - (2 * h) ^ 3 + (i - h + 1) * h - h ^ 2 -
          (j - h) : ℕ) : ℝ) =
        24 * (h : ℝ) ^ 3 + 12 * (h : ℝ) ^ 2 + (h : ℝ) - 2 - (2 * (h : ℝ)) ^ 3 +
          ((i : ℝ) - (h : ℝ) + 1) * (h : ℝ) - (h : ℝ) ^ 2 - ((j : ℝ) - (h : ℝ)) := by
      push_cast [Nat.cast_sub h8, Nat.cast_sub h7, Nat.cast_sub h6, Nat.cast_sub h3,
        Nat.cast_sub hige, Nat.cast_sub hjge]; ring
    rw [hcast, hlR, abs_le]
    constructor <;> nlinarith only [hhR, hiR, hjR, higeR, hjgeR]

private theorem dt2_quad_approx {h i j : ℕ} (hh : 1 ≤ h) (hi : i < 2 * h) (_hj : j < 2 * h) :
    let l := 2 * h
    |(dt2Exact l i j : ℝ) -
      (if i < h then (if j < h then (3 / 2 : ℝ) else 1)
       else (if j < h then (1 / 2 : ℝ) else 0)) * (l : ℝ) ^ 3| ≤ 5 * (l : ℝ) ^ 2 := by
  intro l
  rw [dt2Exact_two_mul hh]
  dsimp only
  rw [dt2D3_two_mul hh, dt2D4Exact_two_mul]
  have hl2 : (2 * h) ^ 2 / 2 = 2 * h ^ 2 := by
    have : (2 * h) ^ 2 = 2 * (2 * h ^ 2) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  have h2 : 1 ≤ 12 * h ^ 3 + 8 * h ^ 2 := by nlinarith
  have h3 : 1 ≤ 8 * h ^ 3 + 7 * h ^ 2 + 3 * h := by nlinarith
  have hlR : (l : ℝ) = 2 * (h : ℝ) := by dsimp only [l]; push_cast; ring
  have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hiR : (i : ℝ) < 2 * (h : ℝ) := by exact_mod_cast hi
  by_cases hih : i < h <;> by_cases hjh : j < h <;> simp only [hih, hjh, ↓reduceIte]
  · have hcast : ((12 * h ^ 3 + 8 * h ^ 2 - 1 + 2 * h * i : ℕ) : ℝ) =
        12 * (h : ℝ) ^ 3 + 8 * (h : ℝ) ^ 2 - 1 + 2 * (h : ℝ) * (i : ℝ) := by
      push_cast [Nat.cast_sub h2]; ring
    rw [hcast, hlR, abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity,
      show (i : ℝ) < (h : ℝ) by exact_mod_cast hih]
  · have hcast : ((8 * h ^ 3 + 7 * h ^ 2 + 3 * h - 1 + 3 * h * i : ℕ) : ℝ) =
        8 * (h : ℝ) ^ 3 + 7 * (h : ℝ) ^ 2 + 3 * (h : ℝ) - 1 + 3 * (h : ℝ) * (i : ℝ) := by
      push_cast [Nat.cast_sub h3]; ring
    rw [hcast, hlR, abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity,
      show (i : ℝ) < (h : ℝ) by exact_mod_cast hih]
  · have hige : h ≤ i := by omega
    have h6 : (2 * h) ^ 2 ≤ (2 * h) ^ 3 := by nlinarith
    have h7 : (2 * h) ^ 3 - (2 * h) ^ 2 ≤ 12 * h ^ 3 + 8 * h ^ 2 - 1 := by zify [h2, h6]; nlinarith
    have hcast : ((12 * h ^ 3 + 8 * h ^ 2 - 1 - ((2 * h) ^ 3 - (2 * h) ^ 2) +
          2 * h * (i - h) : ℕ) : ℝ) =
        12 * (h : ℝ) ^ 3 + 8 * (h : ℝ) ^ 2 - 1 - ((2 * (h : ℝ)) ^ 3 - (2 * (h : ℝ)) ^ 2) +
          2 * (h : ℝ) * ((i : ℝ) - (h : ℝ)) := by
      push_cast [Nat.cast_sub h7, Nat.cast_sub h6, Nat.cast_sub h2, Nat.cast_sub hige]; ring
    rw [hcast, hlR, abs_le]
    constructor <;> nlinarith [show (h : ℝ) ≤ (i : ℝ) by exact_mod_cast hige]
  · have hige : h ≤ i := by omega
    have h6 : 2 * h ^ 2 ≤ (2 * h) ^ 3 := by nlinarith
    have h7 : (2 * h) ^ 3 - 2 * h ^ 2 ≤ 8 * h ^ 3 + 7 * h ^ 2 + 3 * h - 1 := by
      zify [h3, h6]; nlinarith
    rw [hl2]
    have hcast : ((8 * h ^ 3 + 7 * h ^ 2 + 3 * h - 1 - ((2 * h) ^ 3 - 2 * h ^ 2) +
          3 * h * (i - h) : ℕ) : ℝ) =
        8 * (h : ℝ) ^ 3 + 7 * (h : ℝ) ^ 2 + 3 * (h : ℝ) - 1 -
          ((2 * (h : ℝ)) ^ 3 - 2 * (h : ℝ) ^ 2) + 3 * (h : ℝ) * ((i : ℝ) - (h : ℝ)) := by
      push_cast [Nat.cast_sub h7, Nat.cast_sub h6, Nat.cast_sub h3, Nat.cast_sub hige]; ring
    rw [hcast, hlR, abs_le]
    constructor <;> nlinarith [show (h : ℝ) ≤ (i : ℝ) by exact_mod_cast hige]

private theorem sum_four_quadrants (h : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ Finset.range (2 * h) ×ˢ Finset.range (2 * h), f p.1 p.2 =
      (∑ p ∈ Finset.range h ×ˢ Finset.range h, f p.1 p.2) +
      (∑ p ∈ Finset.range h ×ˢ Finset.range h, f p.1 (p.2 + h)) +
      (∑ p ∈ Finset.range h ×ˢ Finset.range h, f (p.1 + h) p.2) +
      (∑ p ∈ Finset.range h ×ˢ Finset.range h, f (p.1 + h) (p.2 + h)) := by
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product, Finset.sum_product,
    Finset.sum_product]
  have hrow : ∀ a, ∑ b ∈ Finset.range (2 * h), f a b =
      (∑ b ∈ Finset.range h, f a b) + (∑ b ∈ Finset.range h, f a (b + h)) := fun a ↦ by
    rw [show 2 * h = h + h by ring, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro b _; ring_nf
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [show 2 * h = h + h by ring, Finset.sum_range_add, Finset.sum_range_add]
  have hshift1 : (∑ x ∈ Finset.range h, ∑ b ∈ Finset.range h, f (h + x) b) =
      ∑ x ∈ Finset.range h, ∑ b ∈ Finset.range h, f (x + h) b :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hshift2 : (∑ x ∈ Finset.range h, ∑ b ∈ Finset.range h, f (h + x) (b + h)) =
      ∑ x ∈ Finset.range h, ∑ b ∈ Finset.range h, f (x + h) (b + h) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  rw [hshift1, hshift2]; ring

private theorem sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem sqrt_two_pow_cube (n : ℕ) :
    Real.sqrt (((2 : ℝ) ^ n) ^ 3) = (2 : ℝ) ^ n * (Real.sqrt 2) ^ n := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  rw [show ((2 : ℝ) ^ n) ^ 3 = ((2 : ℝ) ^ n) ^ 2 * (2 : ℝ) ^ n by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos, sqrt_two_pow]

private theorem sqrt_sum_approx {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (M a b L E : ℝ) (hM : 0 ≤ M) (ha : 0 < a) (hL : 0 < L)
    (hf : ∀ x ∈ s, |(f x : ℝ) - a * L ^ 3| ≤ b * L ^ 2)
    (hbound : M * ((s.card : ℝ) * (b * L ^ 2 / Real.sqrt (a * L ^ 3))) ≤ E) :
    |M * (∑ x ∈ s, Real.sqrt (f x : ℝ)) -
      M * ((s.card : ℝ) * Real.sqrt (a * L ^ 3))| ≤ E := by
  have hsum_c : (s.card : ℝ) * Real.sqrt (a * L ^ 3) = ∑ _x ∈ s, Real.sqrt (a * L ^ 3) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_c, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hM]
  calc M * |∑ x ∈ s, (Real.sqrt (f x : ℝ) - Real.sqrt (a * L ^ 3))|
      ≤ M * ∑ x ∈ s, |Real.sqrt (f x : ℝ) - Real.sqrt (a * L ^ 3)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hM
    _ ≤ M * ∑ _x ∈ s, (b * L ^ 2 / Real.sqrt (a * L ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ hM
        apply Finset.sum_le_sum; intro x hx
        exact (abs_sqrt_sub_sqrt_le (Nat.cast_nonneg _) (by positivity)).trans
          (div_le_div_of_nonneg_right (hf x hx) (Real.sqrt_nonneg _))
    _ = M * ((s.card : ℝ) * (b * L ^ 2 / Real.sqrt (a * L ^ 3))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ E := hbound

private theorem alg_F_main (C l s : ℝ) (hl : l ≠ 0) :
    C / (4 * l ^ 3) * (2 * l ^ 2 * (s * l)) = s / 2 * C := by field_simp [hl]; ring

private theorem alg_G_main (C l s : ℝ) (hl : l ≠ 0) :
    C / (8 * l ^ 3) * (4 * l ^ 2 * (s * l)) = s / 2 * C := by field_simp [hl]; ring

private theorem alg_Q_main (C l s : ℝ) (hl : l ≠ 0) :
    C / (2 * l ^ 3) * (l ^ 2 / 4 * (s * l)) = s / 8 * C := by field_simp [hl]; ring

private theorem alg_F_err (C l : ℝ) (hl : l ≠ 0) :
    C / (4 * l ^ 3) * (2 * l ^ 2 * (25 * l ^ 2 / ((3 / 2) * l))) = 25 / 3 * C := by
  field_simp [hl]; ring

private theorem alg_G_err (C l : ℝ) (hl : l ≠ 0) :
    C / (8 * l ^ 3) * (4 * l ^ 2 * (25 * l ^ 2 / (2 * l))) = 25 / 4 * C := by
  field_simp [hl]; ring

private theorem alg_Q_err (C l : ℝ) (hl : l ≠ 0) :
    C / (2 * l ^ 3) * (l ^ 2 / 4 * (5 * l ^ 2 / ((1 / 2) * l))) = 5 / 4 * C := by
  field_simp [hl]

private theorem one_le_sqrt_two_pow (n : ℕ) : (1 : ℝ) ≤ (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (Real.sqrt 2) ^ n * Real.sqrt 2 :=
        mul_le_mul ih h1 (by norm_num) (by positivity)

private theorem alg_Q3_err (C l : ℝ) (hl : l ≠ 0) :
    C / (2 * l ^ 3) * (l ^ 2 / 4 * (3 * l)) = 3 / 8 * C := by
  field_simp [hl]; ring

private theorem abs_sum10_le {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀
    a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₉ a₁₀ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ : ℝ}
    (h₁ : |x₁ - a₁| ≤ e₁) (h₂ : |x₂ - a₂| ≤ e₂) (h₃ : |x₃ - a₃| ≤ e₃)
    (h₄ : |x₄ - a₄| ≤ e₄) (h₅ : |x₅ - a₅| ≤ e₅) (h₆ : |x₆ - a₆| ≤ e₆)
    (h₇ : |x₇ - a₇| ≤ e₇) (h₈ : |x₈| ≤ e₈) (h₉ : |x₉ - a₉| ≤ e₉) (h₁₀ : |x₁₀ - a₁₀| ≤ e₁₀) :
    |(x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈ + x₉ + x₁₀) -
      (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₉ + a₁₀)| ≤
      e₁ + e₂ + e₃ + e₄ + e₅ + e₆ + e₇ + e₈ + e₉ + e₁₀ := by
  rw [abs_le] at *; constructor <;> linarith

private theorem rmm_err_bound_F (C l s : ℝ) (hC : 0 ≤ C) (hl : 0 < l) (hs : 1 ≤ s) :
    C / (4 * l ^ 3) * (2 * l ^ 2 * (25 * l ^ 2 / ((Real.sqrt (24 / 7) * s) * l))) ≤ 10 * C := by
  have hs24 : (3 / 2 : ℝ) ≤ Real.sqrt (24 / 7) := Real.le_sqrt_of_sq_le (by norm_num)
  have hd : (3 / 2 : ℝ) * l ≤ (Real.sqrt (24 / 7) * s) * l :=
    mul_le_mul_of_nonneg_right
      (by calc (3 / 2 : ℝ) = (3 / 2) * 1 := by ring
            _ ≤ Real.sqrt (24 / 7) * s := mul_le_mul hs24 hs (by norm_num) (Real.sqrt_nonneg _))
      hl.le
  have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 25 * l ^ 2 by positivity)
    (show (0 : ℝ) < (3 / 2 : ℝ) * l by positivity) hd
  calc _ ≤ C / (4 * l ^ 3) * (2 * l ^ 2 * (25 * l ^ 2 / ((3 / 2) * l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity)
    _ = 25 / 3 * C := alg_F_err C l hl.ne'
    _ ≤ 10 * C := by linarith only [hC]

private theorem rmm_err_bound_G (C l s : ℝ) (hC : 0 ≤ C) (hl : 0 < l) (hs : 1 ≤ s) :
    C / (8 * l ^ 3) * (4 * l ^ 2 * (25 * l ^ 2 / ((Real.sqrt (48 / 7) * s) * l))) ≤ 10 * C := by
  have hs48 : (2 : ℝ) ≤ Real.sqrt (48 / 7) := Real.le_sqrt_of_sq_le (by norm_num)
  have hd : (2 : ℝ) * l ≤ (Real.sqrt (48 / 7) * s) * l :=
    mul_le_mul_of_nonneg_right
      (by calc (2 : ℝ) = 2 * 1 := by ring
            _ ≤ Real.sqrt (48 / 7) * s := mul_le_mul hs48 hs (by norm_num) (Real.sqrt_nonneg _))
      hl.le
  have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 25 * l ^ 2 by positivity)
    (show (0 : ℝ) < (2 : ℝ) * l by positivity) hd
  calc _ ≤ C / (8 * l ^ 3) * (4 * l ^ 2 * (25 * l ^ 2 / (2 * l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity)
    _ = 25 / 4 * C := alg_G_err C l hl.ne'
    _ ≤ 10 * C := by linarith only [hC]

private theorem rmm_err_bound_Q (C a l s : ℝ) (hC : 0 ≤ C) (ha : (1 / 2 : ℝ) ≤ a)
    (hl : 0 < l) (hs : 1 ≤ s) :
    C / (2 * l ^ 3) * (l ^ 2 / 4 * (5 * l ^ 2 / ((Real.sqrt a * s) * l))) ≤ 5 * C := by
  have hsa : (1 / 2 : ℝ) ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by linarith only [ha])
  have hd : (1 / 2 : ℝ) * l ≤ (Real.sqrt a * s) * l :=
    mul_le_mul_of_nonneg_right
      (by calc (1 / 2 : ℝ) = (1 / 2) * 1 := by ring
            _ ≤ Real.sqrt a * s := mul_le_mul hsa hs (by norm_num) (Real.sqrt_nonneg _))
      hl.le
  have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 5 * l ^ 2 by positivity)
    (show (0 : ℝ) < (1 / 2 : ℝ) * l by positivity) hd
  calc _ ≤ C / (2 * l ^ 3) * (l ^ 2 / 4 * (5 * l ^ 2 / ((1 / 2) * l))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity)
    _ = 5 / 4 * C := alg_Q_err C l hl.ne'
    _ ≤ 5 * C := by linarith only [hC]

private theorem sqrt_mul_two_pow_cube (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a * ((2 : ℝ) ^ n) ^ 3) = (Real.sqrt a * (Real.sqrt 2) ^ n) * (2 : ℝ) ^ n := by
  rw [Real.sqrt_mul ha, sqrt_two_pow_cube, mul_comm ((2 : ℝ) ^ n), mul_assoc]

private theorem rmm_err_generic {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (M a b L target E : ℝ) (hM : 0 ≤ M) (ha : 0 < a) (hL : 0 < L)
    (hmain : M * ((S.card : ℝ) * Real.sqrt (a * L ^ 3)) = target)
    (hgap : ∀ p ∈ S, |(f p : ℝ) - a * L ^ 3| ≤ b * L ^ 2)
    (hbound : M * ((S.card : ℝ) * (b * L ^ 2 / Real.sqrt (a * L ^ 3))) ≤ E) :
    |M * (∑ p ∈ S, Real.sqrt (f p : ℝ)) - target| ≤ E := by
  rw [← hmain]
  exact sqrt_sum_approx S f M a b L E hM ha hL hgap hbound

private theorem rmm_errF (C : ℝ) (hC : 0 ≤ C) (r : ℕ) :
    |C / (4 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
        (∑ p ∈ Finset.range (2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1)),
          Real.sqrt (rmmF (r + 1) p.1 p.2 : ℝ)) -
        Real.sqrt (24 / 7) / 2 * C * (Real.sqrt 2) ^ (r + 1)| ≤ 10 * C := by
  have hl_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := pow_pos (by norm_num) (r + 1)
  have hM : 0 ≤ C / (4 * ((2 : ℝ) ^ (r + 1)) ^ 3) :=
    div_nonneg hC (mul_nonneg (by norm_num) (pow_nonneg hl_pos.le 3))
  have hcard : ((Finset.range (2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1))).card : ℝ) =
      2 * ((2 : ℝ) ^ (r + 1)) ^ 2 := by
    simp only [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    rw [sq, mul_left_comm]
  have hsq := sqrt_mul_two_pow_cube (24 / 7) (by norm_num) (r + 1)
  have hmain : C / (4 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
      (((Finset.range (2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1))).card : ℝ) *
        Real.sqrt ((24 / 7 : ℝ) * ((2 : ℝ) ^ (r + 1)) ^ 3)) =
      Real.sqrt (24 / 7) / 2 * C * (Real.sqrt 2) ^ (r + 1) := by
    rw [hcard, hsq, alg_F_main C _ _ hl_pos.ne', mul_div_right_comm, mul_right_comm]
  have hbound : C / (4 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
      (((Finset.range (2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1))).card : ℝ) *
        (25 * ((2 : ℝ) ^ (r + 1)) ^ 2 / Real.sqrt ((24 / 7 : ℝ) * ((2 : ℝ) ^ (r + 1)) ^ 3))) ≤
      10 * C := by
    rw [hcard, hsq]
    exact rmm_err_bound_F C ((2 : ℝ) ^ (r + 1)) ((Real.sqrt 2) ^ (r + 1)) hC hl_pos
      (one_le_sqrt_two_pow (r + 1))
  exact rmm_err_generic (Finset.range (2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1)))
    (fun p ↦ rmmF (r + 1) p.1 p.2) (C / (4 * ((2 : ℝ) ^ (r + 1)) ^ 3)) (24 / 7) 25
    ((2 : ℝ) ^ (r + 1)) (Real.sqrt (24 / 7) / 2 * C * (Real.sqrt 2) ^ (r + 1)) (10 * C)
    hM (by norm_num) hl_pos hmain (fun p _ ↦ rmmF_approx (m := r + 1) (by omega)) hbound

private theorem rmm_errG (C : ℝ) (hC : 0 ≤ C) (r : ℕ) :
    |C / (8 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
        (∑ p ∈ Finset.range (2 * 2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1)),
          Real.sqrt (rmmG (r + 1) p.1 p.2 : ℝ)) -
        Real.sqrt (48 / 7) / 2 * C * (Real.sqrt 2) ^ (r + 1)| ≤ 10 * C := by
  have hl_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := pow_pos (by norm_num) (r + 1)
  have hM : 0 ≤ C / (8 * ((2 : ℝ) ^ (r + 1)) ^ 3) :=
    div_nonneg hC (mul_nonneg (by norm_num) (pow_nonneg hl_pos.le 3))
  have hcard : ((Finset.range (2 * 2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1))).card : ℝ) =
      4 * ((2 : ℝ) ^ (r + 1)) ^ 2 := by
    simp only [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, sq, mul_mul_mul_comm]
  have hsq := sqrt_mul_two_pow_cube (48 / 7) (by norm_num) (r + 1)
  have hmain : C / (8 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
      (((Finset.range (2 * 2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1))).card : ℝ) *
        Real.sqrt ((48 / 7 : ℝ) * ((2 : ℝ) ^ (r + 1)) ^ 3)) =
      Real.sqrt (48 / 7) / 2 * C * (Real.sqrt 2) ^ (r + 1) := by
    rw [hcard, hsq, alg_G_main C _ _ hl_pos.ne', mul_div_right_comm, mul_right_comm]
  have hbound : C / (8 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
      (((Finset.range (2 * 2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1))).card : ℝ) *
        (25 * ((2 : ℝ) ^ (r + 1)) ^ 2 / Real.sqrt ((48 / 7 : ℝ) * ((2 : ℝ) ^ (r + 1)) ^ 3))) ≤
      10 * C := by
    rw [hcard, hsq]
    exact rmm_err_bound_G C ((2 : ℝ) ^ (r + 1)) ((Real.sqrt 2) ^ (r + 1)) hC hl_pos
      (one_le_sqrt_two_pow (r + 1))
  exact rmm_err_generic (Finset.range (2 * 2 ^ (r + 1)) ×ˢ Finset.range (2 * 2 ^ (r + 1)))
    (fun p ↦ rmmG (r + 1) p.1 p.2) (C / (8 * ((2 : ℝ) ^ (r + 1)) ^ 3)) (48 / 7) 25
    ((2 : ℝ) ^ (r + 1)) (Real.sqrt (48 / 7) / 2 * C * (Real.sqrt 2) ^ (r + 1)) (10 * C)
    hM (by norm_num) hl_pos hmain (fun p _ ↦ rmmG_approx (m := r + 1) (by omega)) hbound

private theorem rmm_quad_err (C : ℝ) (hC : 0 ≤ C) (r : ℕ) (g : ℕ → ℕ → ℕ)
    (a : ℝ) (ha : (1 / 2 : ℝ) ≤ a)
    (hgap : ∀ i j, i < 2 ^ r → j < 2 ^ r →
      |(g i j : ℝ) - a * ((2 : ℝ) ^ (r + 1)) ^ 3| ≤ 5 * ((2 : ℝ) ^ (r + 1)) ^ 2) :
    |C / (2 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
        (∑ p ∈ Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r), Real.sqrt (g p.1 p.2 : ℝ)) -
      Real.sqrt a / 8 * C * (Real.sqrt 2) ^ (r + 1)| ≤ 5 * C := by
  have hl_pos : (0 : ℝ) < (2 : ℝ) ^ (r + 1) := pow_pos (by norm_num) (r + 1)
  have ha_pos : 0 < a := by linarith only [ha]
  have hM : 0 ≤ C / (2 * ((2 : ℝ) ^ (r + 1)) ^ 3) :=
    div_nonneg hC (mul_nonneg (by norm_num) (pow_nonneg hl_pos.le 3))
  have hcard : ((Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).card : ℝ) =
      ((2 : ℝ) ^ (r + 1)) ^ 2 / 4 := by
    simp only [Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ (2 : ℝ) r, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      mul_div_cancel_right₀ _ (by norm_num), sq]
  have hsq := sqrt_mul_two_pow_cube a ha_pos.le (r + 1)
  have hmain : C / (2 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
      (((Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).card : ℝ) *
        Real.sqrt (a * ((2 : ℝ) ^ (r + 1)) ^ 3)) =
      Real.sqrt a / 8 * C * (Real.sqrt 2) ^ (r + 1) := by
    rw [hcard, hsq, alg_Q_main C _ _ hl_pos.ne', mul_div_right_comm, mul_right_comm]
  have hbound : C / (2 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
      (((Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).card : ℝ) *
        (5 * ((2 : ℝ) ^ (r + 1)) ^ 2 / Real.sqrt (a * ((2 : ℝ) ^ (r + 1)) ^ 3))) ≤ 5 * C := by
    rw [hcard, hsq]
    exact rmm_err_bound_Q C a ((2 : ℝ) ^ (r + 1)) ((Real.sqrt 2) ^ (r + 1)) hC ha hl_pos
      (one_le_sqrt_two_pow (r + 1))
  exact rmm_err_generic (Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r))
    (fun p ↦ g p.1 p.2) (C / (2 * ((2 : ℝ) ^ (r + 1)) ^ 3)) a 5 ((2 : ℝ) ^ (r + 1))
    (Real.sqrt a / 8 * C * (Real.sqrt 2) ^ (r + 1)) (5 * C) hM ha_pos hl_pos hmain
    (fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact hgap p.1 p.2 (Finset.mem_range.mp hp1) (Finset.mem_range.mp hp2)) hbound

private theorem rmm_dt2_quad3_err (C : ℝ) (hC : 0 ≤ C) (r : ℕ) :
    |C / (2 * ((2 : ℝ) ^ (r + 1)) ^ 3) *
        (∑ p ∈ Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r),
          Real.sqrt (dt2Exact (2 * 2 ^ r) (p.1 + 2 ^ r) (p.2 + 2 ^ r) : ℝ))| ≤ 5 * C := by
  set h := 2 ^ r
  set l : ℝ := (2 : ℝ) ^ (r + 1)
  have hh1 : 1 ≤ h := Nat.one_le_two_pow
  have hl_pos : 0 < l := by positivity
  have h2hR : (2 * (h : ℝ)) = l := by dsimp only [h, l]; push_cast; ring
  have hcard : ((Finset.range h ×ˢ Finset.range h).card : ℝ) = l ^ 2 / 4 := by
    simp only [Finset.card_product, Finset.card_range]; dsimp only [h, l]; push_cast; ring
  rw [abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))]
  calc C / (2 * l ^ 3) * ∑ p ∈ Finset.range h ×ˢ Finset.range h,
        Real.sqrt (dt2Exact (2 * h) (p.1 + h) (p.2 + h) : ℝ)
      ≤ C / (2 * l ^ 3) * ∑ _p ∈ Finset.range h ×ˢ Finset.range h, (3 * l) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2
        have hle := dt2_quad_approx hh1 (show p.1 + h < 2 * h by omega)
          (show p.2 + h < 2 * h by omega)
        simp only [show ¬ (p.1 + h < h) by omega, show ¬ (p.2 + h < h) by omega,
          ↓reduceIte, zero_mul, sub_zero] at hle
        rw [abs_of_nonneg (Nat.cast_nonneg _)] at hle
        rw [Real.sqrt_le_left (by positivity)]
        have hle' : (dt2Exact (2 * h) (p.1 + h) (p.2 + h) : ℝ) ≤ 5 * l ^ 2 := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hle
        have hsq5 : 5 * l ^ 2 ≤ (3 * l) ^ 2 := by
          have hl2 : 0 ≤ l ^ 2 := sq_nonneg l
          linarith only [hl2]
        linarith only [hle', hsq5]
    _ = 3 / 8 * C := by rw [Finset.sum_const, nsmul_eq_mul, hcard, alg_Q3_err C l hl_pos.ne']
    _ ≤ 5 * C := by linarith only [hC]

/-- Per-level asymptotic estimate for `dmd (rmmLevelMultiset k m)`. -/
private theorem dmd_rmmLevelMultiset_approx {k m : ℕ} (hmk : m < k) :
    let c := (Real.sqrt (7 / 2) + Real.sqrt (5 / 2) + Real.sqrt 3 + Real.sqrt 2 +
        Real.sqrt (3 / 2) + Real.sqrt (1 / 2) + 1) / 8 +
      (Real.sqrt (24 / 7) + Real.sqrt (48 / 7)) / 2
    |dmd (rmmLevelMultiset k m) - c * (2 ^ k : ℝ) ^ 3 * (Real.sqrt 2) ^ m| ≤
      60 * (2 ^ k : ℝ) ^ 3 := by
  intro c
  set N : ℝ := (2 ^ k : ℝ)
  set l : ℝ := (2 ^ m : ℝ)
  have hl_pos : 0 < l := by positivity
  have hmultT : ((nodeCount k m / 2 : ℕ) : ℝ) = N ^ 3 / (2 * l ^ 3) := by
    rw [nodeCount_div_two hmk]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
    have hsub : m + d + 1 - 1 - m = d := by omega
    rw [hsub]
    have hN : N = (2 ^ (m + d + 1) : ℝ) := rfl
    have hl : l = (2 ^ m : ℝ) := rfl
    rw [hN, hl, eq_div_iff (by positivity)]
    push_cast
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      ← pow_mul, ← pow_mul, ← pow_mul]
    rw [show (2 : ℝ) ^ 2 * 2 ^ (3 * d) * (2 * 2 ^ (m * 3)) =
        2 ^ (2 + 3 * d + (1 + m * 3)) by rw [pow_add, pow_add, pow_add, pow_one]]
    congr 1; omega
  have hmultA : ((2 ^ (3 * (k - m) - 2) : ℕ) : ℝ) = N ^ 3 / (4 * l ^ 3) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
    have hsub : 3 * (m + d + 1 - m) - 2 = 3 * d + 1 := by omega
    rw [hsub, eq_div_iff (by positivity)]
    dsimp only [N, l]; push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    rw [show (2 : ℝ) ^ (3 * d + 1) * (2 ^ 2 * 2 ^ (m * 3)) =
        2 ^ (3 * d + 1 + 2 + m * 3) by rw [pow_add, pow_add]; ring]
    congr 1; omega
  have hmultB : ((2 ^ (3 * (k - m) - 3) : ℕ) : ℝ) = N ^ 3 / (8 * l ^ 3) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
    have hsub : 3 * (m + d + 1 - m) - 3 = 3 * d := by omega
    rw [hsub, eq_div_iff (by positivity)]
    dsimp only [N, l]; push_cast
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]
    rw [show (2 : ℝ) ^ (3 * d) * (2 ^ 3 * 2 ^ (m * 3)) =
        2 ^ (3 * d + 3 + m * 3) by rw [pow_add, pow_add]; ring]
    congr 1; omega
  rw [dmd_rmmLevelMultiset, hmultT, hmultA, hmultB]
  cases m with
  | zero =>
    have hl1 : l = 1 := by dsimp only [l]; simp
    rw [hl1]
    simp only [pow_zero, mul_one]
    have hdt1_0 : ∑ p ∈ Finset.range 1 ×ˢ Finset.range 1, Real.sqrt (dt1 1 p.1 p.2 : ℝ) = 2 := by
      rw [Finset.sum_product]; simp only [Finset.range_one, Finset.sum_singleton]
      have : dt1 1 0 0 = 4 := rfl
      rw [this]; push_cast
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdt2_0 :
        ∑ p ∈ Finset.range 1 ×ˢ Finset.range 1, Real.sqrt (dt2Exact 1 p.1 p.2 : ℝ) = Real.sqrt 2 :=
      by
        rw [Finset.sum_product]; simp only [Finset.range_one, Finset.sum_singleton]
        have : dt2Exact 1 0 0 = 2 := rfl
        rw [this]; push_cast; rfl
    rw [hdt1_0, hdt2_0]
    have hc_bounds : (0 : ℝ) ≤ c ∧ c ≤ 5 := by
      dsimp only [c]
      have h1 : Real.sqrt (7 / 2) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h2 : Real.sqrt (5 / 2) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h4 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h5 : Real.sqrt (3 / 2) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h6 : Real.sqrt (1 / 2) ≤ 1 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h7 : Real.sqrt (24 / 7) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h8 : Real.sqrt (48 / 7) ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      constructor <;> [positivity; linarith]
    have hsum_F : ∑ p ∈ Finset.range 1 ×ˢ Finset.range 2, Real.sqrt (rmmF 0 p.1 p.2 : ℝ) ≤ 6 := by
      rw [Finset.sum_product]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, rmmF_zero]
      norm_num
      have h1 : Real.sqrt 7 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h2 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hsum_G : ∑ p ∈ Finset.range 2 ×ˢ Finset.range 2, Real.sqrt (rmmG 0 p.1 p.2 : ℝ) ≤ 16 := by
      rw [Finset.sum_product]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, rmmG_zero,
        gABPrime_zero]
      norm_num
      have h1 : Real.sqrt 13 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h2 : Real.sqrt 14 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h3 : Real.sqrt 15 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hsum_F0 : 0 ≤ ∑ p ∈ Finset.range 1 ×ˢ Finset.range 2, Real.sqrt (rmmF 0 p.1 p.2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hsum_G0 : 0 ≤ ∑ p ∈ Finset.range 2 ×ˢ Finset.range 2, Real.sqrt (rmmG 0 p.1 p.2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    have hs2 : Real.sqrt (2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hN3_nn : 0 ≤ N ^ 3 := by positivity
    rw [abs_le]
    constructor <;> nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  | succ r =>
    set h := 2 ^ r
    have hh1 : 1 ≤ h := Nat.one_le_two_pow
    have h2h : 2 ^ (r + 1) = 2 * h := by dsimp only [h]; ring
    have hl_eq : l = 2 * (h : ℝ) := by dsimp only [l, h]; push_cast; ring
    have hN3_nn : 0 ≤ N ^ 3 := by positivity
    have hErrF := rmm_errF (N ^ 3) hN3_nn r
    have hErrG := rmm_errG (N ^ 3) hN3_nn r
    have hDT1_split : ∑ p ∈ Finset.range (2 ^ (r + 1)) ×ˢ Finset.range (2 ^ (r + 1)),
        Real.sqrt (dt1 (2 ^ (r + 1)) p.1 p.2 : ℝ) =
        (∑ p ∈ Finset.range h ×ˢ Finset.range h, Real.sqrt (dt1 (2 * h) p.1 p.2 : ℝ)) +
        (∑ p ∈ Finset.range h ×ˢ Finset.range h, Real.sqrt (dt1 (2 * h) p.1 (p.2 + h) : ℝ)) +
        (∑ p ∈ Finset.range h ×ˢ Finset.range h, Real.sqrt (dt1 (2 * h) (p.1 + h) p.2 : ℝ)) +
        (∑ p ∈ Finset.range h ×ˢ Finset.range h,
          Real.sqrt (dt1 (2 * h) (p.1 + h) (p.2 + h) : ℝ)) := by
      rw [h2h]; exact sum_four_quadrants h (fun i j ↦ Real.sqrt (dt1 (2 * h) i j : ℝ))
    have hDT2_split : ∑ p ∈ Finset.range (2 ^ (r + 1)) ×ˢ Finset.range (2 ^ (r + 1)),
        Real.sqrt (dt2Exact (2 ^ (r + 1)) p.1 p.2 : ℝ) =
        (∑ p ∈ Finset.range h ×ˢ Finset.range h, Real.sqrt (dt2Exact (2 * h) p.1 p.2 : ℝ)) +
        (∑ p ∈ Finset.range h ×ˢ Finset.range h, Real.sqrt (dt2Exact (2 * h) p.1 (p.2 + h) : ℝ)) +
        (∑ p ∈ Finset.range h ×ˢ Finset.range h, Real.sqrt (dt2Exact (2 * h) (p.1 + h) p.2 : ℝ)) +
        (∑ p ∈ Finset.range h ×ˢ Finset.range h,
          Real.sqrt (dt2Exact (2 * h) (p.1 + h) (p.2 + h) : ℝ)) := by
      rw [h2h]; exact sum_four_quadrants h (fun i j ↦ Real.sqrt (dt2Exact (2 * h) i j : ℝ))
    have h2hR : (2 * (h : ℝ)) = (2 : ℝ) ^ (r + 1) := by dsimp only [h]; push_cast; ring
    have hdt1_0 := rmm_quad_err (N ^ 3) hN3_nn r (fun i j ↦ dt1 (2 * h) i j) (7 / 2) (by norm_num)
      (fun i j hi hj ↦ by
        have hi' : i < h := hi
        have hj' : j < h := hj
        have hq := dt1_quad_approx hh1 (show i < 2 * h by omega) (show j < 2 * h by omega)
        simp only [hi', hj', ↓reduceIte] at hq
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hq)
    have hdt1_1 := rmm_quad_err (N ^ 3) hN3_nn r (fun i j ↦ dt1 (2 * h) i (j + h)) 3 (by norm_num)
      (fun i j hi hj ↦ by
        have hi' : i < h := hi
        have hj' : ¬ (j + h < h) := by omega
        have hq := dt1_quad_approx hh1 (show i < 2 * h by omega) (show j + h < 2 * h by omega)
        simp only [hi', hj', ↓reduceIte] at hq
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hq)
    have hdt1_2 := rmm_quad_err (N ^ 3) hN3_nn r (fun i j ↦ dt1 (2 * h) (i + h) j) (5 / 2)
      (by norm_num) (fun i j hi hj ↦ by
        have hi' : ¬ (i + h < h) := by omega
        have hj' : j < h := hj
        have hq := dt1_quad_approx hh1 (show i + h < 2 * h by omega) (show j < 2 * h by omega)
        simp only [hi', hj', ↓reduceIte] at hq
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hq)
    have hdt1_3 := rmm_quad_err (N ^ 3) hN3_nn r (fun i j ↦ dt1 (2 * h) (i + h) (j + h)) 2
      (by norm_num) (fun i j hi hj ↦ by
        have hi' : ¬ (i + h < h) := by omega
        have hj' : ¬ (j + h < h) := by omega
        have hq := dt1_quad_approx hh1 (show i + h < 2 * h by omega) (show j + h < 2 * h by omega)
        simp only [hi', hj', ↓reduceIte] at hq
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hq)
    have hdt2_0 := rmm_quad_err (N ^ 3) hN3_nn r (fun i j ↦ dt2Exact (2 * h) i j) (3 / 2)
      (by norm_num) (fun i j hi hj ↦ by
        have hi' : i < h := hi
        have hj' : j < h := hj
        have hq := dt2_quad_approx hh1 (show i < 2 * h by omega) (show j < 2 * h by omega)
        simp only [hi', hj', ↓reduceIte] at hq
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hq)
    have hdt2_1 := rmm_quad_err (N ^ 3) hN3_nn r (fun i j ↦ dt2Exact (2 * h) i (j + h)) 1
      (by norm_num) (fun i j hi hj ↦ by
        have hi' : i < h := hi
        have hj' : ¬ (j + h < h) := by omega
        have hq := dt2_quad_approx hh1 (show i < 2 * h by omega) (show j + h < 2 * h by omega)
        simp only [hi', hj', ↓reduceIte] at hq
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hq)
    have hdt2_2 := rmm_quad_err (N ^ 3) hN3_nn r (fun i j ↦ dt2Exact (2 * h) (i + h) j) (1 / 2)
      (by norm_num) (fun i j hi hj ↦ by
        have hi' : ¬ (i + h < h) := by omega
        have hj' : j < h := hj
        have hq := dt2_quad_approx hh1 (show i + h < 2 * h by omega) (show j < 2 * h by omega)
        simp only [hi', hj', ↓reduceIte] at hq
        simpa only [Nat.cast_mul, Nat.cast_ofNat, h2hR] using hq)
    have hdt2_3 := rmm_dt2_quad3_err (N ^ 3) hN3_nn r
    rw [hDT1_split, hDT2_split]
    have h1 : Real.sqrt (1 : ℝ) = 1 := Real.sqrt_one
    rw [h1] at hdt2_1
    have hc_eq : c * N ^ 3 * (Real.sqrt 2) ^ (r + 1) =
        Real.sqrt (7 / 2) / 8 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        Real.sqrt 3 / 8 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        Real.sqrt (5 / 2) / 8 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        Real.sqrt 2 / 8 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        Real.sqrt (3 / 2) / 8 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        1 / 8 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        Real.sqrt (1 / 2) / 8 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        Real.sqrt (24 / 7) / 2 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) +
        Real.sqrt (48 / 7) / 2 * N ^ 3 * (Real.sqrt 2) ^ (r + 1) := by
      dsimp only [c]; ring
    have h60 : 5 * N ^ 3 + 5 * N ^ 3 + 5 * N ^ 3 + 5 * N ^ 3 + 5 * N ^ 3 + 5 * N ^ 3 +
        5 * N ^ 3 + 5 * N ^ 3 + 10 * N ^ 3 + 10 * N ^ 3 = 60 * N ^ 3 := by ring
    have hl_def : l = (2 : ℝ) ^ (r + 1) := rfl
    rw [hc_eq, ← h60, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
    simp only [← add_assoc]
    rw [hl_def]
    exact abs_sum10_le hdt1_0 hdt1_1 hdt1_2 hdt1_3 hdt2_0 hdt2_1 hdt2_2 hdt2_3 hErrF hErrG

private theorem rpow_seven_halves (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 3 * (Real.sqrt 2) ^ k := by
  have h1 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rw [h1, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (2 : ℝ) ^ ((k : ℝ) * (7 / 2)) =
    (2 : ℝ) ^ ((k : ℝ) * 3) * (2 : ℝ) ^ ((k : ℝ) * (1 / 2)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [h2]
  congr 1
  · rw [mul_comm (k : ℝ) 3, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast, Real.rpow_ofNat, ← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring

/-- Quantitative finite-`k` error bound for naive RMM DMD:
`|traceDmd (rmmTrace k) - rmmDmdConst * (2^k)^(7/2)| ≤ (60 * k + 10) * (2^k)^3`. -/
theorem rmm_traceDmd_approx (k : ℕ) :
    |traceDmd (rmmTrace k) - rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ)| ≤
      (60 * (k : ℝ) + 10) * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
  rw [traceDmd_eq_dmd_of_eq (rmm_reuseDistMultiset_eq k), dmd_rmmReuseDistMultiset]
  set c := (Real.sqrt (7 / 2) + Real.sqrt (5 / 2) + Real.sqrt 3 + Real.sqrt 2 +
      Real.sqrt (3 / 2) + Real.sqrt (1 / 2) + 1) / 8 +
    (Real.sqrt (24 / 7) + Real.sqrt (48 / 7)) / 2
  have hgeom : ∑ m ∈ Finset.range k, (Real.sqrt 2) ^ m =
      (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ k - 1) := by
    have hmul : (Real.sqrt 2 - 1) * (∑ m ∈ Finset.range k, (Real.sqrt 2) ^ m) =
        (Real.sqrt 2) ^ k - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hconj : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    calc ∑ m ∈ Finset.range k, (Real.sqrt 2) ^ m
        = ((Real.sqrt 2 + 1) * (Real.sqrt 2 - 1)) * ∑ m ∈ Finset.range k, (Real.sqrt 2) ^ m := by
          rw [hconj, one_mul]
      _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) * ∑ m ∈ Finset.range k, (Real.sqrt 2) ^ m) := by
          ring
      _ = (Real.sqrt 2 + 1) * ((Real.sqrt 2) ^ k - 1) := by rw [hmul]
  have hmain_sum : ∑ m ∈ Finset.range k, (c * (2 ^ k : ℝ) ^ 3 * (Real.sqrt 2) ^ m) =
      rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) - rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
    rw [← Finset.mul_sum, hgeom, rpow_seven_halves]
    unfold rmmDmdConst
    push_cast; ring
  have hdiff : (∑ m ∈ Finset.range k, dmd (rmmLevelMultiset k m)) -
      rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) =
      (∑ m ∈ Finset.range k,
        (dmd (rmmLevelMultiset k m) - c * (2 ^ k : ℝ) ^ 3 * (Real.sqrt 2) ^ m)) -
      rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
    rw [Finset.sum_sub_distrib, hmain_sum]; ring
  rw [hdiff]
  have h1 : |∑ m ∈ Finset.range k,
      (dmd (rmmLevelMultiset k m) - c * (2 ^ k : ℝ) ^ 3 * (Real.sqrt 2) ^ m)| ≤
      60 * (k : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
    calc |∑ m ∈ Finset.range k, _|
        ≤ ∑ m ∈ Finset.range k,
            |dmd (rmmLevelMultiset k m) - c * (2 ^ k : ℝ) ^ 3 * (Real.sqrt 2) ^ m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range k, (60 * (2 ^ k : ℝ) ^ 3) :=
          Finset.sum_le_sum fun m hm ↦ dmd_rmmLevelMultiset_approx (Finset.mem_range.mp hm)
      _ = 60 * (k : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h2 : |rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ 3| ≤ 10 * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
    have hb := rmmDmdConst_bounds
    have hcp : 0 ≤ rmmDmdConst := by linarith [hb.1]
    rw [abs_of_nonneg (by positivity)]
    have hnn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ 3 := by positivity
    nlinarith
  have htri := abs_sub
    (∑ m ∈ Finset.range k, (dmd (rmmLevelMultiset k m) - c * (2 ^ k : ℝ) ^ 3 * (Real.sqrt 2) ^ m))
    (rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ 3)
  linarith

private theorem nat_add_one_div_pow_tendsto_zero {r : ℝ} (hr : 1 < r) :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / r ^ k) atTop (nhds 0) := by
  have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) / r ^ k + 1 / r ^ k)) atTop (nhds (0 + 0)) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) * (r⁻¹) ^ k) atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
    have h2 : Tendsto (fun k : ℕ ↦ (r⁻¹) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
    refine Tendsto.add ?_ ?_
    · simpa [div_eq_mul_inv, inv_pow] using h1
    · simpa [one_div, inv_pow] using h2
  simpa [add_div] using hlin

/-- **Theorem 4 (Exact Asymptotic DMD of Naive RMM, repaired)**:
`traceDmd (rmmTrace k) ~ rmmDmdConst * (2^k)^(7/2)` as `k → ∞`, where
`8.27 < rmmDmdConst < 8.28`. -/
theorem rmm_traceDmd_isEquivalent :
    (fun k : ℕ ↦ traceDmd (rmmTrace k)) ~[atTop]
      (fun k : ℕ ↦ rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun k : ℕ ↦
        (traceDmd (rmmTrace k) - rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ)) /
          (rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ))) atTop (nhds 0) := by
      have hdom : Tendsto (fun k : ℕ ↦ (60 / rmmDmdConst) * (((k : ℝ) + 1) / (Real.sqrt 2) ^ k))
          atTop (nhds 0) := by
        simpa using (nat_add_one_div_pow_tendsto_zero (r := Real.sqrt 2)
          (by rw [Real.lt_sqrt (by norm_num)]; norm_num)).const_mul (60 / rmmDmdConst)
      refine squeeze_zero_norm ?_ hdom
      intro k
      rw [Real.norm_eq_abs, abs_div]
      have hcpos : 0 < rmmDmdConst := by linarith [rmmDmdConst_bounds.1]
      have hden_pos : 0 < rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by positivity
      rw [abs_of_pos hden_pos, rpow_seven_halves]
      calc |traceDmd (rmmTrace k) - rmmDmdConst * (((2 ^ k : ℕ) : ℝ) ^ 3 * (Real.sqrt 2) ^ k)| /
            (rmmDmdConst * (((2 ^ k : ℕ) : ℝ) ^ 3 * (Real.sqrt 2) ^ k))
          ≤ ((60 * (k : ℝ) + 10) * ((2 ^ k : ℕ) : ℝ) ^ 3) /
            (rmmDmdConst * (((2 ^ k : ℕ) : ℝ) ^ 3 * (Real.sqrt 2) ^ k)) := by
            gcongr
            rw [← rpow_seven_halves]
            exact rmm_traceDmd_approx k
        _ ≤ (60 * ((k : ℝ) + 1) * ((2 ^ k : ℕ) : ℝ) ^ 3) /
            (rmmDmdConst * (((2 ^ k : ℕ) : ℝ) ^ 3 * (Real.sqrt 2) ^ k)) := by
            gcongr; linarith
        _ = (60 / rmmDmdConst) * (((k : ℝ) + 1) / (Real.sqrt 2) ^ k) := by
            have hN3_ne : (((2 ^ k : ℕ) : ℝ) ^ 3) ≠ 0 := by positivity
            have hsr_ne : ((Real.sqrt 2) ^ k) ≠ 0 := by positivity
            field_simp [hcpos.ne', hN3_ne, hsr_ne]
    have h1 := hlim.add_const (1 : ℝ)
    simp only [zero_add] at h1
    refine h1.congr' (Eventually.of_forall fun k ↦ ?_)
    have hden_ne : rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) ≠ 0 := by
      have : 0 < rmmDmdConst := by linarith [rmmDmdConst_bounds.1]
      positivity
    simp only [Pi.div_apply]
    rw [sub_div, div_self hden_ne, sub_add_cancel]
  · refine Eventually.of_forall fun k ↦ ?_
    have : 0 < rmmDmdConst := by linarith [rmmDmdConst_bounds.1]
    positivity

/-- **Eventually strict upper bound below Theorem 4's `12.82` constant (`main.tex:738`)**:
on `rmmTrace k`, `traceDmd (rmmTrace k) < 12.82 * (2^k)^(7/2)` holds for all sufficiently large
`k` (in fact `traceDmd (rmmTrace k) / (2^k)^(7/2) → rmmDmdConst < 8.28 < 12.82`). -/
theorem theorem4_rmm_dmd_eventually_lt_12_82 :
    ∀ᶠ k : ℕ in atTop, traceDmd (rmmTrace k) < 12.82 * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by
  have hlim := nat_add_one_div_pow_tendsto_zero (r := Real.sqrt 2)
    (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hev : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1) / (Real.sqrt 2) ^ k < (4.54 / 60 : ℝ) :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with k hk
  have happ := rmm_traceDmd_approx k
  have hhi := rmmDmdConst_bounds.2
  have hle : traceDmd (rmmTrace k) ≤
      rmmDmdConst * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) +
        (60 * (k : ℝ) + 10) * ((2 ^ k : ℕ) : ℝ) ^ 3 := by
    linarith [(abs_le.mp happ).2]
  have hsr_pos : 0 < (Real.sqrt 2) ^ k := by positivity
  have hN3_pos : 0 < ((2 ^ k : ℕ) : ℝ) ^ 3 := by positivity
  have herr : (60 * (k : ℝ) + 10) < 4.54 * (Real.sqrt 2) ^ k := by
    have hk' : (k : ℝ) + 1 < (4.54 / 60 : ℝ) * (Real.sqrt 2) ^ k :=
      (div_lt_iff₀ hsr_pos).mp hk
    linarith
  have herrN : (60 * (k : ℝ) + 10) * ((2 ^ k : ℕ) : ℝ) ^ 3 <
      4.54 * (((2 ^ k : ℕ) : ℝ) ^ 3 * (Real.sqrt 2) ^ k) := by
    nlinarith
  rw [rpow_seven_halves] at hle ⊢
  nlinarith [mul_pos hN3_pos hsr_pos]

/-- **Public disproof of Theorem 4's literal lower bound (`main.tex:738`)**:
it is false that `12.82 * (2^k)^(7/2) < traceDmd (rmmTrace k)` holds eventually, because
`theorem4_rmm_dmd_eventually_lt_12_82` proves the reverse inequality. -/
theorem theorem4_rmm_dmd_lower_bound_false :
    ¬ (∀ᶠ k : ℕ in atTop, 12.82 * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) < traceDmd (rmmTrace k)) := by
  intro hgt
  rcases (hgt.and theorem4_rmm_dmd_eventually_lt_12_82).exists with ⟨k, h1, h2⟩
  linarith

/-- **Theorem 4 upper bound (`main.tex:738`)**:
`traceDmd (rmmTrace k) < 13.46 * (2^k)^(7/2)` holds eventually for `rmmTrace k`. -/
theorem theorem4_rmm_dmd_upper_bound :
    ∀ᶠ k : ℕ in atTop, traceDmd (rmmTrace k) < 13.46 * ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by
  filter_upwards [theorem4_rmm_dmd_eventually_lt_12_82] with k hk
  have hpos : 0 < ((2 ^ k : ℕ) : ℝ) ^ (7 / 2 : ℝ) := by positivity
  linarith

end Theorem4

end Papers.arxiv_2203_02536
