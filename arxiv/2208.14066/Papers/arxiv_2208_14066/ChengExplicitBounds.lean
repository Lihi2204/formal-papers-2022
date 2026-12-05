module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2208_14066.ChengBounds
public import Papers.arxiv_2208_14066.ExplicitBounds

import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Independence.InfinitePi

/-!
# Verbatim Theorem 2.13, Equation (15) Sharp & `k ≤ d` Bounds, and Full-Bound Comparisons

This module formalizes the remaining Section II results of Della Fiore, Dalai, and Vaccaro,
*Achievable Rates and Algorithms for Group Testing with Runlength Constraints*
(`arXiv:2208.14066v1`):

1. **Verbatim Theorem 2.13 (`\label{th:ChengExtension}`, `main.tex` lines 287–294)**: eliminating
   the `+ q` and `+ (q + d)` remainder terms via Cauchy–Schwarz on geometric sums and Stirling's
   slack lower bound (`exists_isRunlengthSuperimposedCode_chengExtension` and
   `exists_isRunlengthSuperimposedCode_chengExtension_of_le`).
2. **Equation (15) (`\label{eq:ChengExplicit}`, `main.tex` lines 297–300)**: exact rate
   `chengMaxRate_two_one_eq` (`2 / 5`), impossibility of `+ O(1)` slack relative to
   `chengMaxRate 2 1` (`not_chengMaxRate_le_chengExplicitBound_add_const`), the `+ 2 L` sharp bound
   (`exists_isRunlengthSuperimposedCode_chengExplicit_sharp`), and the zero-slack explicit bound
   for `2 ≤ k ≤ d` (`exists_isRunlengthSuperimposedCode_chengExplicit_of_le_d`).
3. **Full-bound comparisons (`main.tex` line 301)**: comparison between `corImpBound2MainTerm`
   and `chengExplicitBound` for `25 * k ≤ d`
   (`corImpBound2MainTerm_le_chengExplicitBound_of_le`), a counterexample at
   `(k, n, d) = (4, 11, 10)` to the unrestricted comparison with `olgicaThmMainTerm`
   (`olgicaThmMainTerm_lt_chengExplicitBound_four_eleven_ten`), and the repaired comparisons for
   `d ≤ 2 * k` (`chengExplicitBound_lt_olgicaThmMainTerm_of_le`) and `91 * k ≤ n`
   (`chengExplicitBound_lt_olgicaThmMainTerm_of_large_n`).
-/

public section

namespace Papers.arxiv_2208_14066

/-! ### Section 1: Verbatim Theorem 2.13 -/

private lemma one_sub_pow_eq_sum (r : ℝ) (m : ℕ) :
    1 - r ^ m = (1 - r) * ∑ j ∈ Finset.range m, r ^ j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ← ih]; ring

private lemma pow_sub_pow_eq_sum (a b : ℝ) (m : ℕ) :
    b ^ m - a ^ m = (b - a) * ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hcongr :
        (∑ j ∈ Finset.range m, a ^ (j + 1) * b ^ (m - (j + 1))) =
          a * ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show m - (j + 1) = m - 1 - j by omega, pow_succ']
      ring
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, hcongr]
    linear_combination a * ih

private lemma sum_mul_pow_sq_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j)) ^ 2 ≤
      (∑ j ∈ Finset.range m, b ^ j) * (∑ j ∈ Finset.range m, a ^ j) := by
  have hterm : ∀ j ∈ Finset.range m,
      a ^ j * b ^ (m - 1 - j) ≤ Real.sqrt (b ^ j) * Real.sqrt (a ^ j) := by
    intro j hj
    have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    have hsq : (a ^ j * b ^ (m - 1 - j)) ^ 2 ≤ b ^ j * a ^ j := by
      rcases le_or_gt (3 * j) (2 * (m - 1)) with hle | hgt
      · set s : ℕ := 2 * (m - 1) - 3 * j
        have hexp : 2 * (m - 1 - j) = j + s := by omega
        have hpow_eq : (a ^ j * b ^ (m - 1 - j)) ^ 2 = (b ^ j * a ^ j) * a ^ j * b ^ s := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m - 1 - j) 2, hexp, pow_add]; ring
        have ha1 : a ^ j ≤ 1 := pow_le_one₀ ha (hab.trans hb)
        have hb1 : b ^ s ≤ 1 := pow_le_one₀ (ha.trans hab) hb
        have hba0 : 0 ≤ b ^ j * a ^ j := mul_nonneg (pow_nonneg (ha.trans hab) j) (pow_nonneg ha j)
        have haj0 : 0 ≤ a ^ j := pow_nonneg ha j
        nlinarith [mul_nonneg hba0 haj0]
      · let r : ℕ := 3 * j - 2 * (m - 1)
        let s : ℕ := 2 * (m - 1 - j)
        have hrs : r + s = j := by dsimp [r, s]; omega
        have h2j : j + r + s = 2 * j := by dsimp [r, s]; omega
        have hpow_eq : (a ^ j * b ^ (m - 1 - j)) ^ 2 = a ^ j * a ^ s * (a ^ r * b ^ s) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, ← h2j, pow_add, pow_add]
          dsimp [s]
          ring
        have has1 : a ^ s ≤ 1 := pow_le_one₀ ha (hab.trans hb)
        have har : a ^ r ≤ b ^ r := pow_le_pow_left₀ ha hab r
        have h1 : a ^ r * b ^ s ≤ b ^ j := by
          rw [← hrs, pow_add]
          exact mul_le_mul_of_nonneg_right har (pow_nonneg (ha.trans hab) s)
        have haj0 : 0 ≤ a ^ j := pow_nonneg ha j
        have h2 : a ^ j * a ^ s ≤ a ^ j := by nlinarith
        have h3 := mul_le_mul h2 h1
          (mul_nonneg (pow_nonneg ha r) (pow_nonneg (ha.trans hab) s)) haj0
        nlinarith
    rw [← Real.sqrt_mul (pow_nonneg (ha.trans hab) j)]
    exact Real.le_sqrt_of_sq_le hsq
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg ha j) (pow_nonneg (ha.trans hab) _)
  have hsum_le :
      (∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j)) ^ 2 ≤
        (∑ j ∈ Finset.range m, Real.sqrt (b ^ j) * Real.sqrt (a ^ j)) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg (Finset.sum_le_sum hterm) 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
    (fun j ↦ Real.sqrt (b ^ j)) (fun j ↦ Real.sqrt (a ^ j))
  have hsb : (∑ j ∈ Finset.range m, Real.sqrt (b ^ j) ^ 2) = ∑ j ∈ Finset.range m, b ^ j :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg (ha.trans hab) j)
  have hsa : (∑ j ∈ Finset.range m, Real.sqrt (a ^ j) ^ 2) = ∑ j ∈ Finset.range m, a ^ j :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (pow_nonneg ha j)
  rw [hsb, hsa] at hcs
  exact hsum_le.trans hcs

private lemma log_one_add_le_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x / Real.sqrt (1 + x) := by
  set s : ℝ := Real.sqrt (1 + x)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
  have hs_pos : 0 < s := by linarith
  have hs2 : s ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  set y : ℝ := Real.log s
  have hy0 : 0 ≤ y := Real.log_nonneg hs1
  have hexp_y : Real.exp y = s := Real.exp_log hs_pos
  have hsum := Real.sum_le_exp_of_nonneg hy0 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
  have hsum' : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ s := by
    have hcast :
        1 + y / (1 * 1) + y ^ 2 / ((Nat.succ 1 : ℕ) * (1 * 1)) +
          y ^ 3 / ((Nat.succ 2 : ℕ) * ((Nat.succ 1 : ℕ) * (1 * 1))) =
          1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
      norm_num
    linarith [hsum.trans_eq hexp_y]
  have hpoly_pos : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  have hpoly_ge : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
    have hid : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) - 1 =
        y ^ 3 / 6 + y ^ 4 / 12 + y ^ 5 / 12 := by ring
    have hpos : 0 ≤ y ^ 3 / 6 + y ^ 4 / 12 + y ^ 5 / 12 := by positivity
    linarith
  have h1 : 1 ≤ (1 - y + y ^ 2 / 2) * s :=
    hpoly_ge.trans (mul_le_mul_of_nonneg_left hsum' hpoly_pos.le)
  have hsinv : s⁻¹ ≤ 1 - y + y ^ 2 / 2 := by
    rw [← one_div, div_le_iff₀ hs_pos]; linarith
  have h2y : 2 * y ≤ s - s⁻¹ := by
    have hy3 : 0 ≤ y ^ 3 / 6 := by positivity
    linarith
  have hlog_eq : Real.log (1 + x) = 2 * y := by
    rw [← hs2, Real.log_pow]; norm_num; rfl
  have hdiv_eq : s - s⁻¹ = x / Real.sqrt (1 + x) := by
    change s - s⁻¹ = x / s
    field_simp [hs_pos.ne']
    linarith
  linarith

private lemma q_mul_neg_logb_sub_neg_logb_le {k q : ℕ} (hk : 2 ≤ k) (hq : 3 ≤ q) :
    (q : ℝ) * (-Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) -
      (-Real.logb 2 (1 - (1 - 1 / ((q - 1 : ℕ) : ℝ)) ^ (k - 1)))) ≤
      Real.sqrt (3 / 2) / Real.log 2 := by
  have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq_sub_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  set m : ℕ := k - 1
  have hm : 1 ≤ m := by omega
  set a : ℝ := ((q : ℝ) - 2) / ((q : ℝ) - 1)
  set b : ℝ := ((q : ℝ) - 1) / (q : ℝ)
  have ha_eq : 1 - 1 / ((q - 1 : ℕ) : ℝ) = a := by
    rw [hq_sub_cast]; dsimp [a]; field_simp [hq1_pos.ne']; ring
  have hb_eq : 1 - 1 / (q : ℝ) = b := by
    dsimp [b]; field_simp [hq_pos.ne']
  have ha_pos : 0 < a := div_pos (by linarith) hq1_pos
  have hb_pos : 0 < b := div_pos hq1_pos hq_pos
  have hab : a < b := by
    dsimp [a, b]; rw [div_lt_div_iff₀ hq1_pos hq_pos]; nlinarith
  have hb1 : b < 1 := by dsimp [b]; rw [div_lt_one hq_pos]; linarith
  have hbm_pos : 0 < 1 - b ^ m := sub_pos.mpr (pow_lt_one₀ hb_pos.le hb1 (by omega))
  have ham_pos : 0 < 1 - a ^ m :=
    sub_pos.mpr (pow_lt_one₀ ha_pos.le (hab.trans hb1) (by omega))
  have hdiff_pos : 0 < b ^ m - a ^ m :=
    sub_pos.mpr (pow_lt_pow_left₀ hab ha_pos.le (by omega))
  set x : ℝ := (b ^ m - a ^ m) / (1 - b ^ m)
  have hx_pos : 0 < x := div_pos hdiff_pos hbm_pos
  have h1px_eq : 1 + x = (1 - a ^ m) / (1 - b ^ m) := by
    dsimp [x]; field_simp [hbm_pos.ne']; ring
  have hlogb_eq :
      -Real.logb 2 (1 - b ^ m) - (-Real.logb 2 (1 - a ^ m)) = Real.log (1 + x) / Real.log 2 := by
    rw [Real.logb, Real.logb, h1px_eq, Real.log_div ham_pos.ne' hbm_pos.ne']
    ring
  set Sb : ℝ := ∑ j ∈ Finset.range m, b ^ j
  set Sa : ℝ := ∑ j ∈ Finset.range m, a ^ j
  set Sab : ℝ := ∑ j ∈ Finset.range m, a ^ j * b ^ (m - 1 - j)
  have hSb_eq : 1 - b ^ m = (1 / (q : ℝ)) * Sb := by
    have h1b : 1 - b = 1 / (q : ℝ) := by dsimp [b]; field_simp [hq_pos.ne']; ring
    simpa [h1b] using one_sub_pow_eq_sum b m
  have hSa_eq : 1 - a ^ m = (1 / ((q : ℝ) - 1)) * Sa := by
    have h1a : 1 - a = 1 / ((q : ℝ) - 1) := by dsimp [a]; field_simp [hq1_pos.ne']; ring
    simpa [h1a] using one_sub_pow_eq_sum a m
  have hSab_eq : b ^ m - a ^ m = (1 / ((q : ℝ) * ((q : ℝ) - 1))) * Sab := by
    have hba : b - a = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
      dsimp [a, b]; field_simp [hq_pos.ne', hq1_pos.ne']; ring
    simpa [hba] using pow_sub_pow_eq_sum a b m
  have hSb_pos : 0 < Sb :=
    Finset.sum_pos (fun j _ ↦ pow_pos hb_pos j) ⟨0, Finset.mem_range.mpr hm⟩
  have hSa_pos : 0 < Sa :=
    Finset.sum_pos (fun j _ ↦ pow_pos ha_pos j) ⟨0, Finset.mem_range.mpr hm⟩
  have hcs : Sab ^ 2 ≤ Sb * Sa := sum_mul_pow_sq_le ha_pos.le hab.le hb1.le m
  have hsq_le : ((q : ℝ) * (x / Real.sqrt (1 + x))) ^ 2 ≤ 3 / 2 := by
    have h1px_pos : 0 < 1 + x := by linarith
    have hpow_eq :
        ((q : ℝ) * (x / Real.sqrt (1 + x))) ^ 2 = (q : ℝ) ^ 2 * x ^ 2 / (1 + x) := by
      rw [mul_pow, div_pow, Real.sq_sqrt h1px_pos.le]; ring
    have hx2_eq :
        (q : ℝ) ^ 2 * x ^ 2 / (1 + x) =
          ((q : ℝ) / ((q : ℝ) - 1)) * (Sab ^ 2 / (Sb * Sa)) := by
      rw [h1px_eq]
      dsimp [x]
      rw [hSab_eq, hSb_eq, hSa_eq]
      field_simp [hq_pos.ne', hq1_pos.ne', hSb_pos.ne', hSa_pos.ne']
    have hratio1 : Sab ^ 2 / (Sb * Sa) ≤ 1 := (div_le_one (mul_pos hSb_pos hSa_pos)).mpr hcs
    have hratio2 : (q : ℝ) / ((q : ℝ) - 1) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ hq1_pos zero_lt_two]; linarith
    rw [hpow_eq, hx2_eq]
    have hmul := mul_le_mul hratio2 hratio1
      (div_nonneg (sq_nonneg Sab) (mul_pos hSb_pos hSa_pos).le) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith
  have hq_sqrt : (q : ℝ) * (x / Real.sqrt (1 + x)) ≤ Real.sqrt (3 / 2) :=
    Real.le_sqrt_of_sq_le hsq_le
  have hlog_le : Real.log (1 + x) ≤ x / Real.sqrt (1 + x) := log_one_add_le_div_sqrt hx_pos.le
  rw [ha_eq, hb_eq, hlogb_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmul : (q : ℝ) * (Real.log (1 + x) / Real.log 2) =
      ((q : ℝ) * Real.log (1 + x)) / Real.log 2 := by ring
  rw [hmul]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hlog_le hq_pos.le).trans hq_sqrt) hlog2_pos.le

private lemma mul_chengMaxRate_le {k q d : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q)
    (hmax : chengRate k q d = chengMaxRate k d) :
    (q : ℝ) * chengMaxRate k d ≤ 2 / Real.log 2 - 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
  rw [← hmax]
  rcases eq_or_lt_of_le hq with rfl | hq3
  · have hrate_pos := chengRate_pos (d := d) hk le_rfl
    rw [chengRate_def] at hrate_pos ⊢
    have h12 : 1 - 1 / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have hpow_le : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k - 1)).trans_eq
        (pow_one _)
    have hlogb_le : -Real.logb 2 (1 - (1 - 1 / ((2 : ℕ) : ℝ)) ^ (k - 1)) ≤ 1 := by
      rw [h12]
      have h1 := Real.logb_le_logb_of_le one_lt_two (by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (k - 1) by linarith)
      have h2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
      linarith
    have hqd_pos : (0 : ℝ) < ((2 : ℕ) : ℝ) + (d : ℝ) := by positivity
    have hdiv_le : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + (d : ℝ)) ≤ 1 := by
      rw [div_le_one hqd_pos]; norm_num
    have hmul_eq :
        ((2 : ℕ) : ℝ) * (-Real.logb 2 (1 - (1 - 1 / ((2 : ℕ) : ℝ)) ^ (k - 1)) /
          (((2 : ℕ) : ℝ) + (d : ℝ))) =
          (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + (d : ℝ))) *
            (-Real.logb 2 (1 - (1 - 1 / ((2 : ℕ) : ℝ)) ^ (k - 1))) := by ring
    have hrate_nonneg : 0 ≤ -Real.logb 2 (1 - (1 - 1 / ((2 : ℕ) : ℝ)) ^ (k - 1)) :=
      ((div_pos_iff_of_pos_right hqd_pos).mp hrate_pos).le
    have hle1 :
        ((2 : ℕ) : ℝ) * (-Real.logb 2 (1 - (1 - 1 / ((2 : ℕ) : ℝ)) ^ (k - 1)) /
          (((2 : ℕ) : ℝ) + (d : ℝ))) ≤ 1 := by
      rw [hmul_eq]
      exact (mul_le_mul_of_nonneg_left hlogb_le (by positivity)).trans (by linarith)
    have h1_lt : (1 : ℝ) ≤ 2 / Real.log 2 - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hlog2_pos]; linarith
    exact hle1.trans h1_lt
  · have hprev : chengRate k (q - 1) d ≤ chengRate k q d := by
      rw [hmax]; exact chengRate_le_chengMaxRate hk (by omega)
    set Dq : ℝ := -Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1))
    set Dp : ℝ := -Real.logb 2 (1 - (1 - 1 / ((q - 1 : ℕ) : ℝ)) ^ (k - 1))
    have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
    have hpd_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) + (d : ℝ) := by
      have : (2 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ q - 1)
      linarith [Nat.cast_nonneg (α := ℝ) d]
    have hpd_eq : ((q - 1 : ℕ) : ℝ) + (d : ℝ) = (q : ℝ) + (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
    rw [chengRate_def, chengRate_def] at hprev
    change Dp / (((q - 1 : ℕ) : ℝ) + (d : ℝ)) ≤ Dq / ((q : ℝ) + (d : ℝ)) at hprev
    rw [hpd_eq, div_le_div_iff₀ (by linarith) hqd_pos] at hprev
    have hDq_le : Dq ≤ (Dq - Dp) * ((q : ℝ) + (d : ℝ)) := by nlinarith
    have hrate_le : chengRate k q d ≤ Dq - Dp := by
      rw [chengRate_def]
      exact (div_le_iff₀ hqd_pos).mpr hDq_le
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have h1 : (q : ℝ) * chengRate k q d ≤ Real.sqrt (3 / 2) / Real.log 2 :=
      (mul_le_mul_of_nonneg_left hrate_le hq_nonneg).trans (q_mul_neg_logb_sub_neg_logb_le hk hq3)
    have hsqrt_le : Real.sqrt (3 / 2) ≤ 5 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h2 : Real.sqrt (3 / 2) / Real.log 2 ≤ 2 / Real.log 2 - 1 := by
      have hnum : Real.sqrt (3 / 2) ≤ 2 - Real.log 2 := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum hlog2_pos.le
      rwa [sub_div, div_self hlog2_pos.ne'] at hdiv
    exact h1.trans h2

private lemma stirling_exp_sq_half_le :
    ∀ k : ℕ, 2 ≤ k → Real.exp 1 ^ 2 / 2 * ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ)
  | 0, hk => absurd hk (by decide)
  | 1, hk => absurd hk (by decide)
  | 2, _ => by
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hEq : Real.exp 1 ^ 2 / 2 * (((2 : ℕ) : ℝ) / Real.exp 1) ^ 2 = ((2 : ℕ).factorial : ℝ) := by
      rw [div_pow, Nat.cast_ofNat, Nat.factorial_two, Nat.cast_ofNat]
      field_simp [hexp_ne]
    exact hEq.le
  | k + 3, _ => by
    have hk2 : 2 ≤ k + 2 := by omega
    have ih := stirling_exp_sq_half_le (k + 2) hk2
    set m : ℕ := k + 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1m_le : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (m : ℝ))]
      have h2 := pow_le_pow_left₀ (by positivity) h1 m
      rwa [← Real.exp_nat_mul, mul_one_div_cancel hm_pos.ne'] at h2
    have hm1_eq : (1 + 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) + 1 := by
      field_simp [hm_pos.ne']
    have hpow_split :
        (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) =
          ((m : ℝ) / Real.exp 1) ^ m * (((m : ℝ) + 1) / Real.exp 1) * (1 + 1 / (m : ℝ)) ^ m := by
      rw [Nat.cast_add, Nat.cast_one, ← hm1_eq, mul_div_assoc, mul_pow, pow_succ, pow_succ]
      ring
    have hprod1 :
        Real.exp 1 ^ 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m * (((m : ℝ) + 1) / Real.exp 1) ≤
          (m.factorial : ℝ) * (((m : ℝ) + 1) / Real.exp 1) :=
      mul_le_mul_of_nonneg_right ih (by positivity)
    have hprod2 :
        (m.factorial : ℝ) * (((m : ℝ) + 1) / Real.exp 1) * (1 + 1 / (m : ℝ)) ^ m ≤
          (m.factorial : ℝ) * (((m : ℝ) + 1) / Real.exp 1) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h1m_le (by positivity)
    have hcancel :
        (m.factorial : ℝ) * (((m : ℝ) + 1) / Real.exp 1) * Real.exp 1 =
          ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ m, Nat.cast_mul]
      push_cast [m]
      field_simp [hexp_pos.ne']
    calc
      Real.exp 1 ^ 2 / 2 * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
          = (Real.exp 1 ^ 2 / 2 * ((m : ℝ) / Real.exp 1) ^ m * (((m : ℝ) + 1) / Real.exp 1)) *
              (1 + 1 / (m : ℝ)) ^ m := by rw [hpow_split]; ring
      _ ≤ (m.factorial : ℝ) * (((m : ℝ) + 1) / Real.exp 1) * (1 + 1 / (m : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right hprod1 (by positivity)
      _ ≤ ((m + 1).factorial : ℝ) := hprod2.trans_eq hcancel

private lemma stirling_slack_le {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    2 / Real.log 2 - 1 ≤
      ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) -
        Real.logb 2 ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdesc : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k)
  have hstir := stirling_exp_sq_half_le k hk
  have hchoose_le :
      (Real.exp 1 ^ 2 / 2) * ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) ≤
        ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) * Real.exp (k : ℝ)) := by
    rw [mul_choose_sub_one_eq_mul_choose n k (by omega)]
    have hmul_le :
        (Real.exp 1 ^ 2 / 2) * ((k : ℝ) / Real.exp 1) ^ k * (n.choose k : ℝ) ≤
          (k.factorial : ℝ) * (n.choose k : ℝ) :=
      mul_le_mul_of_nonneg_right hstir (Nat.cast_nonneg _)
    have h1 :
        (Real.exp 1 ^ 2 / 2) * ((k : ℝ) / Real.exp 1) ^ k * (n.choose k : ℝ) ≤ (n : ℝ) ^ k :=
      hmul_le.trans hdesc
    have h2 :
        (Real.exp 1 ^ 2 / 2) * ((k : ℝ) * (n.choose k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≤
          (k : ℝ) * (n : ℝ) ^ k := by
      nlinarith
    have hpow_pos : 0 < ((k : ℝ) / Real.exp 1) ^ k := by positivity
    have hdiv := (le_div_iff₀ hpow_pos).mpr h2
    have hrhs :
        (k : ℝ) * (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k =
          ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) * Real.exp (k : ℝ)) := by
      rw [div_pow, div_pow, ← Real.exp_nat_mul, mul_one]
      field_simp [hk_pos.ne', hexp_pos.ne']
    exact hdiv.trans_eq hrhs
  have hch_pos : 0 < (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
    have hch1 : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
    positivity
  have hlogb_le := Real.logb_le_logb_of_le one_lt_two (by positivity) hchoose_le
  rw [Real.logb_mul (by positivity) hch_pos.ne',
    Real.logb_mul (pow_pos (div_pos hn_pos hk_pos) k).ne' (by positivity),
    Real.logb_pow] at hlogb_le
  have hconst : Real.logb 2 (Real.exp 1 ^ 2 / 2) = 2 / Real.log 2 - 1 := by
    rw [Real.logb, Real.log_div (pow_pos hexp_pos 2).ne' two_ne_zero, Real.log_pow, Real.log_exp]
    push_cast
    field_simp [hlog2_pos.ne']
  linarith

/-- **Verbatim Theorem 2.13 (`\label{th:ChengExtension}`, `main.tex` lines 287–294)**: for all
integers `2 ≤ k ≤ n` and `d : ℕ`, there exists a `(k, n, d)`-superimposed code of length `t` with
`(t : ℝ) ≤ (k * log_2(n / k) + log_2(k * e ^ k)) / chengMaxRate k d` (eliminating the `+ q` and
`+ (q + d)` remainder terms). -/
theorem exists_isRunlengthSuperimposedCode_chengExtension {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ t : ℕ,
      (t : ℝ) ≤
        ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) / chengMaxRate k d ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  obtain ⟨q, hq, hq_max⟩ := exists_chengRate_eq_chengMaxRate (d := d) hk
  have hrate_pos : 0 < chengMaxRate k d := hq_max ▸ chengRate_pos hk hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  set N : ℝ := (n : ℝ) * ((n - 1).choose (k - 1) : ℝ)
  have hN_ge2 : 2 ≤ N := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hch1 : (1 : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    dsimp [N]; nlinarith
  have hN_pos : 0 < N := by linarith
  set Lexact : ℝ := Real.logb 2 N
  have hLexact_pos : 0 < Lexact := Real.logb_pos one_lt_two (by linarith)
  set D : ℝ := -Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1))
  have hD_pos : 0 < D := by
    have hr := chengRate_pos hk hq (d := d)
    rw [chengRate_def] at hr
    exact (div_pos_iff_of_pos_right hqd_pos).mp hr
  set m : ℕ := Nat.floor (Lexact / D) + 1
  have hm1 : 1 ≤ m := by omega
  have hdiv_eq : Lexact / chengMaxRate k d = (Lexact / D) * ((q : ℝ) + (d : ℝ)) := by
    rw [← hq_max, chengRate_def]; dsimp only [D]; field_simp [hD_pos.ne', hqd_pos.ne']
  have hunion :
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m < 1 := by
    have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
      have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith [one_div_le_one_div_of_le zero_lt_two hq_r]
    have hpbad_pos : 0 < 1 - (1 - 1 / (q : ℝ)) ^ (k - 1) :=
      sub_pos.mpr (pow_lt_one₀ h1q_pos.le (sub_lt_self 1 (by positivity)) (by omega))
    have hlt_m : Lexact < (m : ℝ) * D := by
      have hlt := Nat.lt_floor_add_one (Lexact / D)
      have hlt' : Lexact / D < (m : ℝ) := by simpa [m, Nat.cast_add, Nat.cast_one] using hlt
      exact (div_lt_iff₀ hD_pos).mp hlt'
    have hrhs_eq : (m : ℝ) * D = Real.logb 2 (((1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m)⁻¹) := by
      dsimp only [D]; rw [Real.logb_inv, Real.logb_pow]; ring
    rw [hrhs_eq] at hlt_m
    have h2log := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_m
    rw [Real.rpow_logb zero_lt_two (by norm_num) hN_pos,
      Real.rpow_logb zero_lt_two (by norm_num) (inv_pos.mpr (pow_pos hpbad_pos m))] at h2log
    have hmul := mul_lt_mul_of_pos_right h2log (pow_pos hpbad_pos m)
    rwa [inv_mul_cancel₀ (pow_pos hpbad_pos m).ne'] at hmul
  have ht_le_exact :
      (((m - 1) * (q + d) + q : ℕ) : ℝ) ≤ Lexact / chengMaxRate k d + (q : ℝ) := by
    have hsub_le : ((m - 1 : ℕ) : ℝ) ≤ Lexact / D := by
      simp only [m, Nat.add_sub_cancel]
      exact Nat.floor_le (div_nonneg hLexact_pos.le hD_pos.le)
    push_cast
    rw [hdiv_eq]
    nlinarith [mul_le_mul_of_nonneg_right hsub_le hqd_pos.le]
  have hslack : 2 / Real.log 2 - 1 ≤ L - Lexact := stirling_slack_le hk hkn
  have hq_le : (q : ℝ) ≤ (L - Lexact) / chengMaxRate k d := by
    rw [le_div_iff₀ hrate_pos]
    exact (mul_chengMaxRate_le hk hq hq_max).trans hslack
  have ht_le : (((m - 1) * (q + d) + q : ℕ) : ℝ) ≤ L / chengMaxRate k d := by
    have hadd : Lexact / chengMaxRate k d + (L - Lexact) / chengMaxRate k d =
        L / chengMaxRate k d := by ring
    linarith
  exact ⟨(m - 1) * (q + d) + q, ht_le,
    exists_isRunlengthSuperimposedCode_of_cheng_union_bound_trimmed hm1 (by omega) hunion⟩

/-- Any integer length `t` at least `(k * log_2(n / k) + log_2(k * e ^ k)) / chengMaxRate k d`
admits a `(k, n, d)`-superimposed code. -/
theorem exists_isRunlengthSuperimposedCode_chengExtension_of_le {k n d t : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n)
    (ht :
      ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) / chengMaxRate k d ≤ (t : ℝ)) :
    ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  obtain ⟨t₀, ht₀, M, hM⟩ := exists_isRunlengthSuperimposedCode_chengExtension (d := d) hk hkn
  exact hM.mono_rows (Nat.cast_le.mp (ht₀.trans ht))

/-! ### Section 2: Equation (15) -/

private lemma pow_five_le_two_pow {q : ℕ} (hq : 2 ≤ q) :
    q ^ 5 ≤ 2 ^ (2 * q + 2) := by
  rcases eq_or_lt_of_le hq with rfl | hq3; · decide
  rcases (by omega : q = 3 ∨ 4 ≤ q) with rfl | hq4; · decide
  have hrec : ∀ m : ℕ, 4 ≤ m → m ^ 5 ≤ 2 ^ (2 * m + 2) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hm2 : 4 * m ≤ m ^ 2 := by nlinarith
      have hm3 : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
      have hm4 : 4 * m ^ 3 ≤ m ^ 4 := by nlinarith
      have hm5 : 4 * m ^ 4 ≤ m ^ 5 := by nlinarith
      have hexp : (m + 1) ^ 5 = m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 := by
        ring
      calc
        (m + 1) ^ 5 ≤ 4 * m ^ 5 := by omega
        _ ≤ 4 * 2 ^ (2 * m + 2) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (m + 1) + 2) := by
          rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, pow_add]; ring
  exact hrec q hq4

/-- For `k = 2` and `d = 1`, the maximum Cheng rate `chengMaxRate 2 1` equals `2 / 5`
(attained at alphabet size `q = 4`). -/
theorem chengMaxRate_two_one_eq : chengMaxRate 2 1 = 2 / 5 := by
  have hfour : chengRate 2 4 1 = 2 / 5 := by
    rw [chengRate_def]
    have hlog : -Real.logb 2 ((4 : ℝ)⁻¹) = 2 := by
      rw [Real.logb_inv, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; ring
    rw [show 1 - (1 - 1 / ((4 : ℕ) : ℝ)) ^ (2 - 1) = (4 : ℝ)⁻¹ by norm_num, hlog]; norm_num
  have hle : ∀ q : ℕ, 2 ≤ q → chengRate 2 q 1 ≤ 2 / 5 := by
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : 1 - (1 - 1 / (q : ℝ)) ^ (2 - 1) = (q : ℝ)⁻¹ := by
      simp only [Nat.add_one_sub_one, pow_one, sub_sub_cancel, one_div]
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (by exact_mod_cast pow_five_le_two_pow hq : (q : ℝ) ^ 5 ≤ (2 : ℝ) ^ (2 * q + 2))
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
    rw [chengRate_def, hsub, Real.logb_inv, neg_neg, div_le_iff₀ (by positivity)]
    push_cast at hlog; linarith
  refine le_antisymm ?_ (hfour ▸ chengRate_le_chengMaxRate le_rfl (by decide : 2 ≤ 4))
  rw [chengMaxRate_def]
  exact ciSup_le fun ⟨q, hq⟩ ↦ hle q hq

/-- At `k = 2, d = 1`, `chengMaxRate 2 1 = 2 / 5`, so the leading `log_2(n / 2)` coefficient in
`L / chengMaxRate 2 1` is `5`, strictly exceeding `2 * (1 / ln 2 + 1)` in
`chengExplicitBound 2 n 1`. Hence `L / chengMaxRate 2 1` cannot be bounded above by
`chengExplicitBound 2 n 1 + C` for any constant `C : ℝ`. -/
theorem not_chengMaxRate_le_chengExplicitBound_add_const (C : ℝ) :
    ∃ n : ℕ, Real.exp 1 * 2 ≤ (n : ℝ) ∧
      chengExplicitBound 2 n 1 + C <
        ((2 : ℝ) * Real.logb 2 ((n : ℝ) / 2) + Real.logb 2 ((2 : ℝ) * Real.exp 2)) /
          chengMaxRate 2 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let β : ℝ := 3 - 2 / Real.log 2
  have hβ_pos : 0 < β := by dsimp [β]; rw [sub_pos, div_lt_iff₀ hlog2_pos]; linarith
  let L₀ : ℝ := Real.logb 2 ((2 : ℝ) * Real.exp 2)
  let K : ℝ := (1 / Real.log 2 + 1) * L₀ + C - (5 / 2) * L₀
  let m : ℕ := max 2 (Nat.ceil (K / β) + 1)
  have hm_gt : K / β < (m : ℝ) := by
    have h1 : K / β ≤ (Nat.ceil (K / β) : ℝ) := Nat.le_ceil (K / β)
    have h3 : ((Nat.ceil (K / β) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h3; linarith
  have hK_lt : K < β * (m : ℝ) := by have h1 := (div_lt_iff₀ hβ_pos).mp hm_gt; linarith
  let n : ℕ := 2 ^ (m + 1)
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hn_ge : Real.exp 1 * 2 ≤ (n : ℝ) := by
    have hpow_r : ((2 ^ 3 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ m + 1))
    dsimp [n]; norm_num at hpow_r ⊢; linarith
  have hlogb_eq : Real.logb 2 ((n : ℝ) / 2) = (m : ℝ) := by
    have hdiv : (n : ℝ) / 2 = (2 : ℝ) ^ m := by
      dsimp [n]; push_cast; rw [pow_succ, mul_div_cancel_right₀ _ two_ne_zero]
    rw [hdiv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  refine ⟨n, hn_ge, ?_⟩
  rw [chengMaxRate_two_one_eq, chengExplicitBound_def]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [hlogb_eq]
  have hdiff : ((2 : ℝ) * (m : ℝ) + L₀) / (2 / 5) - ((1 : ℝ) * (2 : ℝ) * (m : ℝ) +
      (1 / Real.log 2) * (2 : ℝ) * ((2 : ℝ) - 1) * (m : ℝ) +
      ((1 / Real.log 2) * ((2 : ℝ) - 1) + (1 : ℝ)) * L₀ + C) = β * (m : ℝ) - K := by
    dsimp [β, K, L₀]; ring
  linarith

/-- Sharp Equation (15) bound for all `2 ≤ k ≤ n` and `d : ℕ`: there exists a
`(k, n, d)`-superimposed code of length `t ≤ chengExplicitBound k n d + 2 * L`, where
`L = k * log_2(n / k) + log_2(k * e ^ k)`, eliminating the `+ (k - 1) / ln 2 + d + 2` remainder. -/
theorem exists_isRunlengthSuperimposedCode_chengExplicit_sharp {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ t : ℕ,
      (t : ℝ) ≤ chengExplicitBound k n d +
        2 * ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  set q₀ : ℕ := Nat.ceil (((k : ℝ) - 1) / Real.log 2) + 1
  obtain ⟨hq₀_ge2, hrate_ge⟩ := inv_chengRate_ceil_le (d := d) hk
  obtain ⟨t, ht_ext, M, hM⟩ := exists_isRunlengthSuperimposedCode_chengExtension (d := d) hk hkn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hqd_pos : (0 : ℝ) < (q₀ : ℝ) + (d : ℝ) := by positivity
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  have hL_nonneg : 0 ≤ L := add_nonneg
    (mul_nonneg (by linarith) (Real.logb_nonneg one_lt_two ((one_le_div (by linarith)).mpr hkn_r)))
    (Real.logb_nonneg one_lt_two (by nlinarith [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) k)]))
  have hrate_max : 1 / ((q₀ : ℝ) + (d : ℝ)) ≤ chengMaxRate k d :=
    hrate_ge.trans (chengRate_le_chengMaxRate hk hq₀_ge2)
  have hmax_pos : 0 < chengMaxRate k d := lt_of_lt_of_le (by positivity) hrate_max
  have hL_div_le : L / chengMaxRate k d ≤ L * ((q₀ : ℝ) + (d : ℝ)) := by
    rw [div_le_iff₀ hmax_pos]
    have h1 := mul_le_mul_of_nonneg_left hrate_max (mul_nonneg hL_nonneg hqd_pos.le)
    have h2 : L * ((q₀ : ℝ) + (d : ℝ)) * (1 / ((q₀ : ℝ) + (d : ℝ))) = L := by
      rw [mul_one_div, mul_div_cancel_right₀ _ hqd_pos.ne']
    linarith
  have hq₀_le : (q₀ : ℝ) ≤ ((k : ℝ) - 1) / Real.log 2 + 2 := by
    simp only [q₀, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (div_nonneg (show (0 : ℝ) ≤
      (k : ℝ) - 1 by linarith) hlog2_pos.le)]
  have hmul_le := mul_le_mul_of_nonneg_left (by linarith :
    (q₀ : ℝ) + (d : ℝ) ≤ ((k : ℝ) - 1) / Real.log 2 + (d : ℝ) + 2) hL_nonneg
  have hid : L * (((k : ℝ) - 1) / Real.log 2 + (d : ℝ) + 2) = chengExplicitBound k n d + 2 * L := by
    rw [chengExplicitBound_def]; dsimp only [L]; ring
  exact ⟨t, ht_ext.trans (hL_div_le.trans (hmul_le.trans_eq hid)), M, hM⟩

private noncomputable def chengTwoMulKDenom (k : ℕ) : ℝ :=
  -Real.logb 2 (1 - (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1))

private lemma neg_logb_ge_of_pow_le {r : ℝ} (hr : 0 < r) (p q : ℕ) (hq : 1 ≤ q)
    (hpow : (2 : ℝ) ^ p * r ^ q ≤ 1) : (p : ℝ) / (q : ℝ) ≤ -Real.logb 2 r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1 := Real.logb_le_logb_of_le one_lt_two (mul_pos (by positivity) (pow_pos hr q)) hpow
  rw [Real.logb_mul (by positivity) (pow_pos hr q).ne', Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow, Real.logb_one] at h1
  exact (div_le_iff₀ hq_pos).mpr (by linarith)

private lemma one_sub_inv_two_mul_antitone (k : ℕ) (hk : 2 ≤ k) :
    (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) ^ k ≤ (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : 0 < 1 - 1 / ((2 * (k + 1) : ℕ) : ℝ) := by
    push_cast; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h2 : 0 < 1 - 1 / ((2 * k : ℕ) : ℝ) := by
    push_cast; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hratio :
      (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) / (1 - 1 / ((2 * k : ℕ) : ℝ)) =
        1 + 1 / ((2 * (k : ℝ) - 1) * ((k : ℝ) + 1)) := by
    push_cast
    field_simp [(show (k : ℝ) ≠ 0 by linarith), (show 2 * (k : ℝ) - 1 ≠ 0 by linarith),
      (show (k : ℝ) + 1 ≠ 0 by linarith)]
    ring
  have hdiv_pow :
      ((1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) / (1 - 1 / ((2 * k : ℕ) : ℝ))) ^ (k - 1) ≤
        1 / (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) := by
    set u : ℝ := 1 / ((2 * (k : ℝ) - 1) * ((k : ℝ) + 1))
    have hden_pos : 0 < (2 * (k : ℝ) - 1) * ((k : ℝ) + 1) :=
      mul_pos (by linarith) (by linarith)
    have hu_le : u ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith)
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) (k - 1)
    have hle1 : 1 - 1 / ((2 * (k + 1) : ℕ) : ℝ) ≤ 1 + ((k - 1 : ℕ) : ℝ) * -u := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast [u]
      have hsub_le : ((k : ℝ) - 1) / ((2 * (k : ℝ) - 1) * ((k : ℝ) + 1)) ≤
        1 / (2 * ((k : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hden_pos (by linarith)]
        nlinarith
      linarith [show 1 + ((k : ℝ) - 1) * -(1 / ((2 * (k : ℝ) - 1) * ((k : ℝ) + 1))) =
        1 - ((k : ℝ) - 1) / ((2 * (k : ℝ) - 1) * ((k : ℝ) + 1)) by ring]
    have hinv_pow : 1 - 1 / ((2 * (k + 1) : ℕ) : ℝ) ≤ (1 - u) ^ (k - 1) := by
      rw [sub_eq_add_neg]; exact hle1.trans hbern
    have hsub_pos : 0 < 1 - u := by
      dsimp [u]; rw [sub_pos, div_lt_one hden_pos]; nlinarith
    have hmul_pow : (1 + u) ^ (k - 1) * (1 - u) ^ (k - 1) ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by dsimp [u]; positivity) hsub_pos.le)
        (by nlinarith [sq_nonneg u])
    rw [hratio, le_div_iff₀ h1]
    exact (mul_le_mul_of_nonneg_left hinv_pow (pow_nonneg (by dsimp [u]; positivity) _)).trans
      hmul_pow
  calc
    (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) ^ k
        = (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) ^ (k - 1) * (1 - 1 / ((2 * (k + 1) : ℕ) : ℝ)) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) := by
        rw [div_pow, div_le_div_iff₀ (pow_pos h2 (k - 1)) h1, one_mul] at hdiv_pow
        exact hdiv_pow

private lemma chengTwoMulKDenom_small_le (k : ℕ) (hk : 2 ≤ k) (hk8 : k ≤ 8) :
    (16 / 11 : ℝ) ≤ chengTwoMulKDenom k := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hstep : ∀ d : ℕ, d ≤ 6 →
      (1 - 1 / ((2 * 8 : ℕ) : ℝ)) ^ (8 - 1) ≤
        (1 - 1 / ((2 * (8 - d) : ℕ) : ℝ)) ^ (8 - d - 1) := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ih =>
      have hant := one_sub_inv_two_mul_antitone (8 - (d + 1)) (by omega)
      rw [show (8 - (d + 1)) + 1 = 8 - d by omega] at hant
      exact (ih (by omega)).trans hant
  have h16 : (1 - 1 / ((2 * 8 : ℕ) : ℝ)) ^ (8 - 1) ≤ (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) := by
    simpa [show 8 - (8 - k) = k by omega] using hstep (8 - k) (by omega)
  have hbase_pos : 0 < 1 - 1 / ((2 * k : ℕ) : ℝ) := by
    push_cast; rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hbase_lt1 : 1 - 1 / ((2 * k : ℕ) : ℝ) < 1 := by
    push_cast; exact sub_lt_self 1 (by positivity)
  have hr_pos : 0 < 1 - (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) :=
    sub_pos.mpr (pow_lt_one₀ hbase_pos.le hbase_lt1 (by omega))
  have hpow8 : (2 : ℝ) ^ 16 * (1 - (1 - 1 / ((2 * 8 : ℕ) : ℝ)) ^ (8 - 1)) ^ 11 ≤ 1 := by
    have hpow := pow_le_pow_left₀ (by norm_num) (by norm_num :
      (1 - (1 - 1 / ((2 * 8 : ℕ) : ℝ)) ^ (8 - 1)) ≤ 976 / 2684) 11
    nlinarith [show (2 : ℝ) ^ 16 * (976 / 2684 : ℝ) ^ 11 ≤ 1 by norm_num]
  have hpow := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le (by linarith) 11)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 16)).trans hpow8
  exact neg_logb_ge_of_pow_le hr_pos 16 11 (by norm_num) hpow

private lemma linear_env_le_chengRate_two_mul_k {k d : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d) :
    1 / (((k : ℝ) - 1) / Real.log 2 + (d : ℝ)) ≤ chengRate k (2 * k) d := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkd_r : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hden_pos : 0 < ((k : ℝ) - 1) / Real.log 2 + (d : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos (by linarith) hlog2_pos) (Nat.cast_nonneg d)
  have hqd_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) + (d : ℝ) := by positivity
  let D : ℝ := chengTwoMulKDenom k
  have h12k : 1 - 1 / ((2 * k : ℕ) : ℝ) = (2 * (k : ℝ) - 1) / (2 * (k : ℝ)) := by
    push_cast; field_simp [(show (k : ℝ) ≠ 0 by linarith)]
  have hbase_pos : 0 < 1 - 1 / ((2 * k : ℕ) : ℝ) := by
    rw [h12k]; exact div_pos (by linarith) (by linarith)
  have hbase_lt1 : 1 - 1 / ((2 * k : ℕ) : ℝ) < 1 := by
    rw [h12k, div_lt_one (by linarith)]; linarith
  have hsub_pos : 0 < 1 - (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) :=
    sub_pos.mpr (pow_lt_one₀ hbase_pos.le hbase_lt1 (by omega))
  have hD_ge1 : 1 ≤ D := by
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / ((2 * k : ℕ) : ℝ)) by
      push_cast; rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]; linarith) (k - 1)
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 + ((k - 1 : ℕ) : ℝ) * -(1 / ((2 * k : ℕ) : ℝ)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        push_cast
        rw [show 1 + ((k : ℝ) - 1) * -(1 / (2 * (k : ℝ))) = ((k : ℝ) + 1) / (2 * (k : ℝ)) by
          field_simp [(show (k : ℝ) ≠
            0 by linarith)]; ring, div_le_div_iff₀ zero_lt_two (by linarith)]
        linarith
      rw [sub_eq_add_neg]; exact hhalf.trans hbern
    have hlog := Real.logb_le_logb_of_le one_lt_two hsub_pos (show _ ≤ (1 / 2 : ℝ) by linarith)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.logb_inv,
      Real.logb_self_eq_one one_lt_two] at hlog
    dsimp [D, chengTwoMulKDenom]; linarith
  have h3k_le : 3 * (k : ℝ) ≤ D * (((k : ℝ) - 1) / Real.log 2 + (k : ℝ)) := by
    rcases le_or_gt 9 k with hk9 | hk9
    · have hk9_r : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
      have hexp_pow : Real.exp (-1 / 2) ≤ (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) := by
        have hden2k : 0 < 2 * (k : ℝ) - 1 := by linarith
        have hlog_inv : Real.log (1 - 1 / ((2 * k : ℕ) : ℝ)) =
            -Real.log ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1)) := by
          rw [h12k, Real.log_div hden2k.ne' (by linarith),
            Real.log_div (by linarith) hden2k.ne']; ring
        have hlog_ub : Real.log ((2 * (k : ℝ)) / (2 * (k : ℝ) - 1)) ≤ 1 / (2 * (k : ℝ) - 1) := by
          have hpos2k : 0 < (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) :=
            div_pos (by linarith) hden2k
          have h1 := Real.log_le_sub_one_of_pos hpos2k
          have h2 : (2 * (k : ℝ)) / (2 * (k : ℝ) - 1) - 1 = 1 / (2 * (k : ℝ) - 1) := by
            field_simp [hden2k.ne']; ring
          linarith
        have hmul_log : -1 / 2 ≤ ((k - 1 : ℕ) : ℝ) * Real.log (1 - 1 / ((2 * k : ℕ) : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left (show -(1 / (2 * (k : ℝ) - 1)) ≤
            Real.log (1 - 1 / ((2 * k : ℕ) : ℝ)) by rw [hlog_inv]; exact neg_le_neg hlog_ub)
            (Nat.cast_nonneg (k - 1))
          rw [Nat.cast_sub (by omega), Nat.cast_one] at hmul ⊢
          have hle : ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hden2k zero_lt_two]; linarith
          linarith [show ((k : ℝ) - 1) * -(1 / (2 * (k : ℝ) - 1)) =
            -(((k : ℝ) - 1) / (2 * (k : ℝ) - 1)) by ring]
        have hexp := Real.exp_le_exp.mpr hmul_log
        rwa [Real.exp_nat_mul, Real.exp_log hbase_pos] at hexp
      have hexp_half_le : Real.exp (1 / 2) ≤ 33 / 20 := by
        have hb := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n :=
          4) (by decide)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hb
        rw [show ((Nat.succ 2).factorial : ℝ) = 6 by norm_num,
          show ((Nat.succ 3).factorial : ℝ) = 24 by norm_num] at hb
        linarith
      have hexp_neg_ge : (20 / 33 : ℝ) ≤ Real.exp (-1 / 2) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
        exact (inv_anti₀ (Real.exp_pos _) hexp_half_le).trans_eq' (by norm_num)
      have hD_43 : (4 / 3 : ℝ) ≤ D := by
        have h1 := Real.logb_le_logb_of_le one_lt_two hsub_pos (by linarith :
          1 - (1 - 1 / ((2 * k : ℕ) : ℝ)) ^ (k - 1) ≤ 13 / 33)
        have h2 := neg_logb_ge_of_pow_le (r :=
          13 / 33) (by norm_num) 4 3 (by norm_num) (by norm_num)
        norm_num at h2
        dsimp [D, chengTwoMulKDenom]; linarith
      have hlog2_lt' : Real.log 2 < 6932 / 10000 := by linarith [Real.log_two_lt_d9]
      have hbr_ge : (35597 / 15597 : ℝ) * (k : ℝ) ≤ ((k : ℝ) - 1) / Real.log 2 + (k : ℝ) := by
        have h2a := div_le_div_of_nonneg_right
          (by linarith : (8 / 9 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1) (by norm_num : (0 : ℝ) ≤ 6932 / 10000)
        have h2b := div_le_div_of_nonneg_left
          (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1) hlog2_pos hlog2_lt'.le
        linarith [show (20000 / 15597 : ℝ) * (k : ℝ) =
          (8 / 9 : ℝ) * (k : ℝ) / (6932 / 10000) by ring]
      linarith [mul_le_mul hD_43 hbr_ge (by linarith) (by linarith : 0 ≤ D)]
    · rcases eq_or_lt_of_le hk with rfl | hk3
      · have hD : (2 : ℝ) ≤ D := by
          dsimp [D, chengTwoMulKDenom]
          have h := neg_logb_ge_of_pow_le (r := 1 - (1 - 1 / ((2 * 2 : ℕ) : ℝ)) ^ (2 - 1))
            (by norm_num) 2 1 le_rfl (by norm_num)
          norm_num at h ⊢; exact h
        have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (2 : ℝ) - 1)
          hlog2_pos hlog2_lt.le
        have hprod := mul_le_mul hD (by linarith : (24 / 7 : ℝ) ≤
          ((2 : ℝ) - 1) / Real.log 2 + (2 : ℝ))
          (by norm_num) (by linarith : 0 ≤ D)
        norm_num at hprod ⊢; linarith
      · rcases (by omega : k = 3 ∨ 4 ≤ k) with rfl | hk4
        · have hD : (8 / 5 : ℝ) ≤ D := by
            dsimp [D, chengTwoMulKDenom]
            have h := neg_logb_ge_of_pow_le (r := 1 - (1 - 1 / ((2 * 3 : ℕ) : ℝ)) ^ (3 - 1))
              (by norm_num) 8 5 (by norm_num) (by norm_num)
            norm_num at h ⊢; exact h
          have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (3 : ℝ) - 1)
            hlog2_pos hlog2_lt.le
          have hprod := mul_le_mul hD (by linarith :
            (41 / 7 : ℝ) ≤ ((3 : ℝ) - 1) / Real.log 2 + (3 : ℝ)) (by norm_num) (by linarith : 0 ≤ D)
          norm_num at hprod ⊢; linarith
        · have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
          have hD : (16 / 11 : ℝ) ≤ D := chengTwoMulKDenom_small_le k hk (by omega)
          have hdiv := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
            hlog2_pos hlog2_lt.le
          have hbr_ge : (29 / 14 : ℝ) * (k : ℝ) ≤ ((k : ℝ) - 1) / Real.log 2 + (k : ℝ) := by
            have hdiv2 := div_le_div_of_nonneg_right (by linarith : (3 / 4 : ℝ) * (k : ℝ) ≤
              (k : ℝ) - 1)
              (by norm_num : (0 : ℝ) ≤ (7 / 10 : ℝ))
            linarith [show (29 / 14 : ℝ) * (k : ℝ) =
              ((3 / 4 : ℝ) * (k : ℝ)) / (7 / 10) + (k : ℝ) by ring]
          linarith [mul_le_mul hD hbr_ge (by linarith) (by linarith : 0 ≤ D)]
  have hdk_le : (d : ℝ) - (k : ℝ) ≤ D * ((d : ℝ) - (k : ℝ)) := by nlinarith
  rw [chengRate_def]
  change 1 / (((k : ℝ) - 1) / Real.log 2 + (d : ℝ)) ≤ D / (((2 * k : ℕ) : ℝ) + (d : ℝ))
  rw [div_le_div_iff₀ hden_pos hqd_pos, one_mul]
  push_cast; linarith

/-- Zero-slack Equation (15) bound for `2 ≤ k ≤ d` and `k ≤ n`: there exists a
`(k, n, d)`-superimposed code of length `t ≤ chengExplicitBound k n d`. -/
theorem exists_isRunlengthSuperimposedCode_chengExplicit_of_le_d {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hkd : k ≤ d) :
    ∃ t : ℕ, (t : ℝ) ≤ chengExplicitBound k n d ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  obtain ⟨t, ht_ext, M, hM⟩ := exists_isRunlengthSuperimposedCode_chengExtension (d := d) hk hkn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  have hL_nonneg : 0 ≤ L := add_nonneg
    (mul_nonneg (by linarith) (Real.logb_nonneg one_lt_two ((one_le_div (by linarith)).mpr hkn_r)))
    (Real.logb_nonneg one_lt_two (by nlinarith [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) k)]))
  have hrate_max : 1 / (((k : ℝ) - 1) / Real.log 2 + (d : ℝ)) ≤ chengMaxRate k d :=
    (linear_env_le_chengRate_two_mul_k hk hkd).trans
      (chengRate_le_chengMaxRate hk (by omega : 2 ≤ 2 * k))
  have hden_pos : 0 < ((k : ℝ) - 1) / Real.log 2 + (d : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos (by linarith) hlog2_pos) (Nat.cast_nonneg d)
  have hmax_pos : 0 < chengMaxRate k d := lt_of_lt_of_le (by positivity) hrate_max
  have hL_div_le : L / chengMaxRate k d ≤ L * (((k : ℝ) - 1) / Real.log 2 + (d : ℝ)) := by
    rw [div_le_iff₀ hmax_pos]
    have h1 := mul_le_mul_of_nonneg_left hrate_max (mul_nonneg hL_nonneg hden_pos.le)
    have h2 : L * (((k : ℝ) - 1) / Real.log 2 + (d : ℝ)) *
        (1 / (((k : ℝ) - 1) / Real.log 2 + (d : ℝ))) = L := by
      rw [mul_one_div, mul_div_cancel_right₀ _ hden_pos.ne']
    linarith
  have hid : L * (((k : ℝ) - 1) / Real.log 2 + (d : ℝ)) = chengExplicitBound k n d := by
    rw [chengExplicitBound_def]; dsimp only [L]; ring
  exact ⟨t, ht_ext.trans (hL_div_le.trans_eq hid), M, hM⟩

/-! ### Section 3: Full-bound comparisons (`main.tex` line 301) -/

private lemma logb_two_mul_exp {k : ℕ} (hk : 2 ≤ k) :
    Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) = Real.logb 2 (k : ℝ) + (k : ℝ) / Real.log 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.logb_mul hk_pos.ne' (Real.exp_pos _).ne', Real.logb, Real.logb, Real.log_exp]

private lemma logb_two_div_ge_inv_log_two {k n : ℕ} (hk : 2 ≤ k)
    (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    1 / Real.log 2 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hk_pos).mpr hkn)
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hlog_ge1 (Real.log_pos one_lt_two).le

private lemma log_two_mul_exp_le {k : ℕ} (hk : 2 ≤ k) :
    Real.log ((k : ℝ) * Real.exp (k : ℝ)) ≤ (3 / 2 : ℝ) * (k : ℝ) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2 := Real.log_le_log (by positivity)
    (show (k : ℝ) / 2 ≤
      Real.exp ((k : ℝ) / 2 - 1) by linarith [Real.add_one_le_exp ((k : ℝ) / 2 - 1)])
  rw [Real.log_exp, Real.log_div hk_pos.ne' two_ne_zero] at h2
  rw [Real.log_mul hk_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith [Real.log_two_lt_d9]

private lemma chengExplicitBound_eq_log (k n d : ℕ) :
    chengExplicitBound k n d =
      (1 / Real.log 2) * (d : ℝ) * (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
        (1 / Real.log 2) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * Real.log ((n : ℝ) / (k : ℝ)) +
        ((1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) + (1 / Real.log 2) * (d : ℝ)) *
          Real.log ((k : ℝ) * Real.exp (k : ℝ)) := by
  rw [chengExplicitBound_def, Real.logb, Real.logb]; ring

private lemma exp_one_add_rpow_ge {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx_pos : 0 < x) (c : ℝ) :
    Real.exp (1 + c) * (1 - c) * (k : ℝ) * ((k : ℝ) - 1) * x +
      Real.exp (1 + c) * ((k : ℝ) - 1) * (Real.log (k : ℝ) + (k : ℝ)) ≤
    Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^ (1 / ((k : ℝ) * x)) *
      (k : ℝ) * ((k : ℝ) - 1) * x := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp_pos : 0 < Real.exp (k : ℝ) := Real.exp_pos _
  set L₀ : ℝ := Real.log (k : ℝ) + (k : ℝ)
  set t : ℝ := L₀ / ((k : ℝ) * x)
  have hrpow :
      Real.exp 1 * ((k : ℝ) * Real.exp (k : ℝ)) ^ (1 / ((k : ℝ) * x)) = Real.exp (1 + t) := by
    rw [Real.rpow_def_of_pos (mul_pos hk_pos hexp_pos),
      Real.log_mul hk_pos.ne' hexp_pos.ne', Real.log_exp, ← Real.exp_add]
    congr 1; dsimp [t, L₀]; ring
  have hexp_ge : Real.exp (1 + c) * (1 - c + t) ≤ Real.exp (1 + t) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - c)) (Real.exp_pos (1 + c)).le
    rw [← Real.exp_add, show (1 + c) + (t - c) = 1 + t by ring] at h2
    linarith
  have hmul := mul_le_mul_of_nonneg_right hexp_ge
    (mul_nonneg (mul_nonneg hk_pos.le (by linarith : 0 ≤ (k : ℝ) - 1)) hx_pos.le)
  have hid :
      Real.exp (1 + c) * (1 - c + t) * ((k : ℝ) * ((k : ℝ) - 1) * x) =
        Real.exp (1 + c) * (1 - c) * (k : ℝ) * ((k : ℝ) - 1) * x +
          Real.exp (1 + c) * ((k : ℝ) - 1) * L₀ := by
    dsimp [t]; field_simp [hk_pos.ne', hx_pos.ne']
  rw [hrpow]; linarith

private lemma affine_d_pos {d : ℕ} {M α β : ℝ} (hdM : (d : ℝ) ≤ M)
    (hα : 0 < α) (hM : 0 < α + M * β) : 0 < α + (d : ℝ) * β := by
  rcases le_or_gt 0 β with hβ | hβ
  · nlinarith [Nat.cast_nonneg (α := ℝ) d]
  · nlinarith

/-- Full-bound comparison between Corollary 2.10 and Equation (15): for `2 ≤ k`, `25 * k ≤ d`,
and `e * k ≤ n`, `corImpBound2MainTerm k n d ≤ chengExplicitBound k n d`. -/
theorem corImpBound2MainTerm_le_chengExplicitBound_of_le {k n d : ℕ}
    (hk : 2 ≤ k) (hkd : 25 * k ≤ d) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    corImpBound2MainTerm k n d ≤ chengExplicitBound k n d := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkd_r : 25 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hexp1_gt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp1_lt : Real.exp 1 < (11 / 4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hinv_gt : (10 / 7 : ℝ) < 1 / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr (by linarith)
  have hinv_lt : 1 / Real.log 2 < 2 := (div_lt_iff₀ hlog2_pos).mpr (by linarith)
  set y : ℝ := Real.logb 2 ((n : ℝ) / (k : ℝ))
  have hy_ge : (10 / 7 : ℝ) ≤ y := hinv_gt.le.trans (logb_two_div_ge_inv_log_two hk hkn)
  have hy_pos : 0 < y := by linarith
  have hL0_ge : (10 / 7 : ℝ) * (k : ℝ) ≤ Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) := by
    rw [logb_two_mul_exp hk]
    have hlogk_nonneg : 0 ≤ Real.logb 2 (k : ℝ) := Real.logb_nonneg one_lt_two (by linarith)
    have hdiv : (10 / 7 : ℝ) * (k : ℝ) ≤ (k : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
    linarith
  have hdiff_eq :
      chengExplicitBound k n d - corImpBound2MainTerm k n d =
        (d : ℝ) * ((1 - Real.log 2) * (k : ℝ) * y +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) + 1) +
        (1 / Real.log 2 - Real.exp 1 ^ 2) * (k : ℝ) ^ 2 * y +
        ((3 * Real.exp 1 ^ 2 - Real.log 2) / 2 - 1 / Real.log 2) * (k : ℝ) * y +
        (1 / Real.log 2) * ((k : ℝ) - 1) * Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) := by
    rw [chengExplicitBound_def, corImpBound2MainTerm_def]; dsimp [y]; ring
  have hd_term :
      (15 / 2 : ℝ) * (k : ℝ) ^ 2 * y + 35 * (k : ℝ) ^ 2 ≤
        (d : ℝ) * ((1 - Real.log 2) * (k : ℝ) * y +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) + 1) := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (3 / 10 : ℝ) ≤ 1 - Real.log 2)
      (by positivity : 0 ≤ (k : ℝ) * y)
    have hbr : (3 / 10 : ℝ) * (k : ℝ) * y + (7 / 5 : ℝ) * (k : ℝ) ≤
        (1 - Real.log 2) * (k : ℝ) * y + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) + 1 := by
      linarith
    have hpos_br : 0 ≤ (3 / 10 : ℝ) * (k : ℝ) * y + (7 / 5 : ℝ) * (k : ℝ) := by positivity
    have hmul1 := mul_le_mul_of_nonneg_left hbr (by positivity : (0 : ℝ) ≤ 25 * (k : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hkd_r (hpos_br.trans hbr)
    linarith
  have hk_quad : -(7 : ℝ) * (k : ℝ) ^ 2 * y ≤
    (1 / Real.log 2 - Real.exp 1 ^ 2) * (k : ℝ) ^ 2 * y := by
    have hcoeff : -(7 : ℝ) ≤ 1 / Real.log 2 - Real.exp 1 ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (k : ℝ) ^ 2 * y)]
  have hk_lin : 0 ≤ ((3 * Real.exp 1 ^ 2 - Real.log 2) / 2 - 1 / Real.log 2) * (k : ℝ) * y := by
    have hcoeff : 0 ≤ (3 * Real.exp 1 ^ 2 - Real.log 2) / 2 - 1 / Real.log 2 := by nlinarith
    exact mul_nonneg (mul_nonneg hcoeff (by linarith)) hy_pos.le
  have hrem_nonneg :
      0 ≤ (1 / Real.log 2) * ((k : ℝ) - 1) * Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) := by
    have hkm1 : 0 ≤ (k : ℝ) - 1 := by linarith
    have hL0_pos : 0 ≤ Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) := by linarith
    positivity
  nlinarith [sq_nonneg (k : ℝ)]

/-- Explicit counterexample at `(k, n, d) = (4, 11, 10)` to the unrestricted inequality
`chengExplicitBound k n d ≤ olgicaThmMainTerm k n d`: `e * 4 ≤ 11` holds, while
`olgicaThmMainTerm 4 11 10 < chengExplicitBound 4 11 10`. -/
theorem olgicaThmMainTerm_lt_chengExplicitBound_four_eleven_ten :
    Real.exp 1 * (4 : ℝ) ≤ 11 ∧ olgicaThmMainTerm 4 11 10 < chengExplicitBound 4 11 10 := by
  have hexp_lt : Real.exp 1 < (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hexp_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog2_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (693148 / 1000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  refine ⟨by linarith, ?_⟩
  set x : ℝ := Real.log ((11 : ℝ) / 4)
  have hx_ge1 : 1 ≤ x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log hexp_pos (by linarith)
  have hx_le : x ≤ (10117 / 10000 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((11 : ℝ) / 4) / Real.exp 1)
    have h2 : x = 1 + Real.log (((11 : ℝ) / 4) / Real.exp 1) := by
      rw [Real.log_div (by norm_num) hexp_pos.ne', Real.log_exp]; ring
    have h3 : ((11 : ℝ) / 4) / Real.exp 1 ≤ (10117 / 10000 : ℝ) :=
      (div_le_iff₀ hexp_pos).mpr (by linarith)
    linarith
  have hrpow_le : ((4 : ℝ) * Real.exp 4) ^ (1 / ((4 : ℝ) * x)) ≤ Real.exp 1 * Real.sqrt 2 := by
    have hbase_ge1 : (1 : ℝ) ≤ (4 : ℝ) * Real.exp 4 := by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
    have hexp_le : 1 / ((4 : ℝ) * x) ≤ (1 / 4 : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
    have h2 : ((4 : ℝ) * Real.exp 4) ^ (1 / 4 : ℝ) = Real.exp 1 * Real.sqrt 2 := by
      rw [Real.mul_rpow (by norm_num) (Real.exp_pos 4).le, ← Real.exp_mul]
      have h4_sqrt : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow]
        refine (Real.rpow_left_inj (by positivity) (by positivity)
          (by norm_num : (4 : ℝ) ≠ 0)).mp ?_
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul zero_le_two]
        norm_num
      rw [show Real.exp (4 * (1 / 4 : ℝ)) = Real.exp 1 by norm_num, h4_sqrt, mul_comm]
    exact h1.trans_eq h2
  have hsqrt2_lt : Real.sqrt 2 < (14143 / 10000 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have holgica_lt : olgicaThmMainTerm 4 11 10 < (192 : ℝ) := by
    have holg_eq : olgicaThmMainTerm 4 11 10 =
        84 * x - 20 + 12 * Real.exp 1 * ((4 : ℝ) * Real.exp 4) ^ (1 / ((4 : ℝ) * x)) * x := by
      rw [olgicaThmMainTerm_def]; push_cast; ring
    have hB := hrpow_le.trans
      (mul_le_mul hexp_lt.le hsqrt2_lt.le (Real.sqrt_nonneg 2) (by norm_num))
    have hAB : 12 * Real.exp 1 * ((4 : ℝ) * Real.exp 4) ^ (1 / ((4 : ℝ) * x)) ≤
        12 * (27183 / 10000 : ℝ) * ((27183 / 10000 : ℝ) * (14143 / 10000 : ℝ)) := by gcongr
    have hprod := mul_le_mul hAB hx_le (by linarith) (by norm_num)
    linarith
  have hcheng_gt : (194 : ℝ) < chengExplicitBound 4 11 10 := by
    have hlogb4e4 : Real.logb 2 ((4 : ℝ) * Real.exp 4) = 2 + 4 / Real.log 2 := by
      rw [Real.logb_mul (by norm_num) (Real.exp_pos 4).ne',
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, Real.logb, Real.log_exp]; ring
    have hcheng_eq : chengExplicitBound 4 11 10 =
        40 * (x / Real.log 2) + 12 * (1 / Real.log 2) * (x / Real.log 2) +
          (3 * (1 / Real.log 2) + 10) * (2 + 4 / Real.log 2) := by
      rw [chengExplicitBound_def]; push_cast; rw [show Real.logb 2 ((11 : ℝ) / 4) =
        x / Real.log 2 by rw [Real.logb], hlogb4e4]; ring
    have hx_ge : (10115 / 10000 : ℝ) ≤ x := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 / ((11 : ℝ) / 4))
      have h2 : x = 1 - Real.log (Real.exp 1 / ((11 : ℝ) / 4)) := by
        rw [Real.log_div hexp_pos.ne' (by norm_num), Real.log_exp]; ring
      linarith
    have hinv_gt : (144269 / 100000 : ℝ) < 1 / Real.log 2 :=
      (lt_div_iff₀ hlog2_pos).mpr (by linarith)
    have hx_div_gt : (14592 / 10000 : ℝ) < x / Real.log 2 :=
      (lt_div_iff₀ hlog2_pos).mpr (by linarith)
    have hfour_div_gt : (57707 / 10000 : ℝ) < 4 / Real.log 2 :=
      (lt_div_iff₀ hlog2_pos).mpr (by linarith)
    have hterm2 : (12 : ℝ) * (144269 / 100000 : ℝ) * (14592 / 10000 : ℝ) <
        12 * (1 / Real.log 2) * (x / Real.log 2) := by gcongr
    have hterm3 : (3 * (144269 / 100000 : ℝ) + 10) * (2 + (57707 / 10000 : ℝ)) <
        (3 * (1 / Real.log 2) + 10) * (2 + 4 / Real.log 2) := by gcongr
    linarith
  linarith

private lemma inv_log_two_bounds :
    (72 / 50 : ℝ) < 1 / Real.log 2 ∧ 1 / Real.log 2 < (14427 / 10000 : ℝ) ∧
      (20736 / 10000 : ℝ) < (1 / Real.log 2) ^ 2 ∧
      (1 / Real.log 2) ^ 2 < (20814 / 10000 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (694 / 1000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hgt : (72 / 50 : ℝ) < 1 / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr (by linarith)
  have hlt : 1 / Real.log 2 < (14427 / 10000 : ℝ) :=
    (div_lt_div_iff₀ hlog2_pos (by norm_num)).mpr (by linarith)
  exact ⟨hgt, hlt, by nlinarith, by nlinarith⟩

private lemma cheng_lt_olgica_small_x {k n d : ℕ} (hk : 4 ≤ k) (hdk : d ≤ 2 * k)
    {x : ℝ} (hx_pos : 0 < x) (hx18 : x ≤ 9 / 5)
    (hx_eq : x = Real.log ((n : ℝ) / (k : ℝ))) :
    chengExplicitBound k n d < olgicaThmMainTerm k n d := by
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdk_r : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hdk
  obtain ⟨hinv_gt, hinv_lt, hinv_sq_gt, hinv_sq_lt⟩ := inv_log_two_bounds
  have hexp1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog2_gt : (693147 / 1000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp2_gt : (7389 / 1000 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
  set L₀ : ℝ := Real.log (k : ℝ) + (k : ℝ)
  have hL0_eq : Real.log ((k : ℝ) * Real.exp (k : ℝ)) = L₀ := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hL0_ge : (k : ℝ) + (138 / 100 : ℝ) ≤ L₀ := by
    have h1 := Real.log_le_log (by norm_num) (by linarith : (4 : ℝ) ≤ (k : ℝ))
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h1
    norm_num at h1; linarith
  have hr := exp_one_add_rpow_ge (by omega : 2 ≤ k) hx_pos 1
  rw [show (1 + 1 : ℝ) = 2 by norm_num, sub_self, mul_zero, zero_mul, zero_mul, zero_mul,
    zero_add] at hr
  set α : ℝ := (k : ℝ) * x - (1 / Real.log 2) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * x +
    (Real.exp 2 - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) * L₀
  set β : ℝ := (2 - 1 / Real.log 2) * (k : ℝ) * x - 2 - (1 / Real.log 2) * L₀
  have hα_pos : 0 < α := by
    have h1a := mul_le_mul_of_nonneg_left
      (mul_le_mul hinv_sq_lt.le hx18 hx_pos.le (by norm_num))
      (by nlinarith : 0 ≤ (k : ℝ) * ((k : ℝ) - 1))
    have h1 : (1 / Real.log 2) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * x ≤
        (375 / 100 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) := by
      linarith [show (k : ℝ) * ((k : ℝ) - 1) * ((1 / Real.log 2) ^ 2 * x) =
        (1 / Real.log 2) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * x by ring,
        show (k : ℝ) * ((k : ℝ) - 1) * (20814 / 10000 * (9 / 5 : ℝ)) =
          (374652 / 100000 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) by ring,
        mul_le_mul_of_nonneg_right (by norm_num : (374652 / 100000 : ℝ) ≤ 375 / 100)
          (by nlinarith : 0 ≤ ((k : ℝ) - 1) * (k : ℝ))]
    have hsub : (530 / 100 : ℝ) ≤ Real.exp 2 - (1 / Real.log 2) ^ 2 := by linarith
    have hkm1 : 0 ≤ (k : ℝ) - 1 := by linarith
    have hkL : (k : ℝ) ≤ L₀ := by linarith
    have h2 : (530 / 100 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) ≤
        (Real.exp 2 - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) * L₀ := by gcongr
    have hkx_pos : 0 < (k : ℝ) * x := mul_pos (by linarith) hx_pos
    dsimp [α]
    linarith [show (530 / 100 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) -
        (375 / 100 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) =
      (155 / 100 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) by ring,
      show (0 : ℝ) ≤ (155 / 100 : ℝ) * ((k : ℝ) - 1) * (k : ℝ) by nlinarith]
  have hαβ_pos : 0 < α + 2 * (k : ℝ) * β := by
    have hL_term : (242 / 100 : ℝ) * (k : ℝ) ^ 2 - (198 / 100 : ℝ) * (k : ℝ) - (733 / 100 : ℝ) ≤
        ((Real.exp 2 - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) -
          2 * (1 / Real.log 2) * (k : ℝ)) * L₀ := by
      have hM_ge : (242 / 100 : ℝ) * (k : ℝ) - (531 / 100 : ℝ) ≤
          (Real.exp 2 - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) -
            2 * (1 / Real.log 2) * (k : ℝ) := by nlinarith
      have hM_nonneg : 0 ≤ (242 / 100 : ℝ) * (k : ℝ) - (531 / 100 : ℝ) := by linarith
      have h1 := mul_le_mul hM_ge hL0_ge (by linarith) (hM_nonneg.trans hM_ge)
      linarith [show ((242 / 100 : ℝ) * (k : ℝ) - (531 / 100 : ℝ)) * ((k : ℝ) + 138 / 100) =
        (242 / 100 : ℝ) * (k : ℝ) ^ 2 - (19704 / 10000 : ℝ) * (k : ℝ) -
          (73278 / 10000 : ℝ) by ring]
    have hx_term : -(9 / 5 : ℝ) * (k : ℝ) ^ 2 + (27 / 5 : ℝ) * (k : ℝ) ≤
        ((4 - 2 * (1 / Real.log 2)) * (k : ℝ) -
          (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) + 1) * ((k : ℝ) * x) := by
      set B : ℝ := -(k : ℝ) ^ 2 + 3 * (k : ℝ)
      have hB_le : B ≤ ((4 - 2 * (1 / Real.log 2)) * (k : ℝ) -
          (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) + 1) * (k : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right
          (by linarith : -(1 : ℝ) ≤ 4 - 2 * (1 / Real.log 2) - (1 / Real.log 2) ^ 2)
          (sq_nonneg (k : ℝ))
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith : (3 : ℝ) ≤ 1 + (1 / Real.log 2) ^ 2) (by linarith : (0 : ℝ) ≤ (k : ℝ))
        have hid : ((4 - 2 * (1 / Real.log 2)) * (k : ℝ) -
            (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) + 1) * (k : ℝ) =
            (4 - 2 * (1 / Real.log 2) - (1 / Real.log 2) ^ 2) * (k : ℝ) ^ 2 +
              (1 + (1 / Real.log 2) ^ 2) * (k : ℝ) := by ring
        dsimp [B]; linarith
      have hBx := mul_le_mul_of_nonneg_right hB_le hx_pos.le
      have hB18 := mul_le_mul_of_nonpos_left hx18 (by dsimp [B]; nlinarith : B ≤ 0)
      linarith [show B * (9 / 5 : ℝ) = -(9 / 5 : ℝ) * (k : ℝ) ^ 2 + (27 / 5 : ℝ) * (k : ℝ) by
        dsimp [B]; ring,
        show (((4 - 2 * (1 / Real.log 2)) * (k : ℝ) - (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) + 1) *
          (k : ℝ)) * x = ((4 - 2 * (1 / Real.log 2)) * (k : ℝ) -
            (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) + 1) * ((k : ℝ) * x) by ring]
    have hid : α + 2 * (k : ℝ) * β =
        ((4 - 2 * (1 / Real.log 2)) * (k : ℝ) - (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) + 1) *
          ((k : ℝ) * x) +
        ((Real.exp 2 - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) -
          2 * (1 / Real.log 2) * (k : ℝ)) * L₀ -
        4 * (k : ℝ) := by dsimp [α, β]; ring
    have hpoly : 0 < (62 / 100 : ℝ) * (k : ℝ) ^ 2 - (58 / 100 : ℝ) * (k : ℝ) - (733 / 100 : ℝ) := by
      have h1 : 0 < (62 / 100 : ℝ) * ((k : ℝ) - 4) ^ 2 + (438 / 100 : ℝ) * ((k : ℝ) - 4) +
          (27 / 100 : ℝ) := by positivity
      linarith [show (62 / 100 : ℝ) * ((k : ℝ) - 4) ^ 2 + (438 / 100 : ℝ) * ((k : ℝ) - 4) +
          (27 / 100 : ℝ) =
        (62 / 100 : ℝ) * (k : ℝ) ^ 2 - (58 / 100 : ℝ) * (k : ℝ) - (733 / 100 : ℝ) by ring]
    linarith
  have hpos := affine_d_pos hdk_r hα_pos hαβ_pos
  have hcheng := chengExplicitBound_eq_log k n d
  rw [← hx_eq, hL0_eq] at hcheng
  rw [olgicaThmMainTerm_def, ← hx_eq]; dsimp [α, β] at hpos; linarith

private lemma cheng_lt_olgica_mid_x {k n d : ℕ} (hk : 4 ≤ k) (hdk : d ≤ 2 * k)
    {x : ℝ} (hx18 : 9 / 5 < x) (hx_eq : x = Real.log ((n : ℝ) / (k : ℝ))) :
    chengExplicitBound k n d < olgicaThmMainTerm k n d := by
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hdk_r : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hdk
  have hx_pos : 0 < x := by linarith
  obtain ⟨hinv_gt, hinv_lt, _, hinv_sq_lt⟩ := inv_log_two_bounds
  have hexp1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp32_gt : (448 / 100 : ℝ) < Real.exp (3 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.exp_add]; nlinarith
  set L₀ : ℝ := Real.log (k : ℝ) + (k : ℝ)
  have hL0_eq : Real.log ((k : ℝ) * Real.exp (k : ℝ)) = L₀ := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hL0_le : L₀ ≤ (3 / 2 : ℝ) * (k : ℝ) := hL0_eq ▸ log_two_mul_exp_le (by omega)
  have hL0_nonneg : 0 ≤ L₀ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (k : ℝ)); dsimp [L₀]; linarith
  have hr := exp_one_add_rpow_ge (by omega : 2 ≤ k) hx_pos (1 / 2)
  rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by ring, show (1 - 1 / 2 : ℝ) = 1 / 2 by ring] at hr
  set α : ℝ := (k : ℝ) * x +
    (Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2) * (k : ℝ) * ((k : ℝ) - 1) * x +
    (Real.exp (3 / 2) - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) * L₀
  set β : ℝ := (2 - 1 / Real.log 2) * (k : ℝ) * x - 2 - (1 / Real.log 2) * L₀
  have hα_pos : 0 < α := by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg
      (by linarith : 0 ≤ Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2)
      (by linarith : 0 ≤ (k : ℝ))) (by linarith : 0 ≤ (k : ℝ) - 1)) hx_pos.le
    have h2 := mul_nonneg (mul_nonneg
      (by linarith : 0 ≤ Real.exp (3 / 2) - (1 / Real.log 2) ^ 2)
      (by linarith : 0 ≤ (k : ℝ) - 1)) hL0_nonneg
    have hkx_pos : 0 < (k : ℝ) * x := mul_pos (by linarith) hx_pos
    dsimp [α]; linarith
  have hαβ_pos : 0 < α + 2 * (k : ℝ) * β := by
    have hx_term : (4401 / 2000 : ℝ) * (k : ℝ) ^ 2 + (9 / 5 : ℝ) * (k : ℝ) ≤
        (k : ℝ) * x + ((Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2) * (k : ℝ) *
          ((k : ℝ) - 1) + 2 * (2 - 1 / Real.log 2) * (k : ℝ) ^ 2) * x := by
      have hmulk := mul_le_mul_of_nonneg_right (mul_le_mul
        (by linarith : (3 / 20 : ℝ) ≤ Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2)
        (by linarith : (3 / 4 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1)
        (by positivity : 0 ≤ (3 / 4 : ℝ) * (k : ℝ))
        (by linarith : 0 ≤ Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2))
        (by linarith : (0 : ℝ) ≤ (k : ℝ))
      have h1 : (9 / 80 : ℝ) * (k : ℝ) ^ 2 ≤
          (Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2) * (k : ℝ) * ((k : ℝ) - 1) := by
        linarith [show (3 / 20 : ℝ) * ((3 / 4 : ℝ) * (k : ℝ)) * (k : ℝ) =
          (9 / 80 : ℝ) * (k : ℝ) ^ 2 by ring,
          show (Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) * (k : ℝ) =
            (Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2) * (k : ℝ) * ((k : ℝ) - 1) by ring]
      have h2 := mul_le_mul_of_nonneg_right
        (by linarith : (111 / 100 : ℝ) ≤ 2 * (2 - 1 / Real.log 2)) (sq_nonneg (k : ℝ))
      have h4 := (mul_le_mul_of_nonneg_left hx18.le
        (by positivity : 0 ≤ (489 / 400 : ℝ) * (k : ℝ) ^ 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith : (489 / 400 : ℝ) * (k : ℝ) ^ 2 ≤
          (Real.exp (3 / 2) * (1 / 2) - (1 / Real.log 2) ^ 2) * (k : ℝ) * ((k : ℝ) - 1) +
            2 * (2 - 1 / Real.log 2) * (k : ℝ) ^ 2) hx_pos.le)
      have h5 := mul_le_mul_of_nonneg_left hx18.le (by linarith : (0 : ℝ) ≤ (k : ℝ))
      linarith
    set M₂ : ℝ := (Real.exp (3 / 2) - (1 / Real.log 2) ^ 2) * ((k : ℝ) - 1) -
      2 * (1 / Real.log 2) * (k : ℝ)
    have hL_term : -(3 / 4 : ℝ) * (k : ℝ) ^ 2 - (717 / 200 : ℝ) * (k : ℝ) ≤ M₂ * L₀ := by
      rcases le_or_gt 0 M₂ with hM₂ | hM₂
      · have h1 := mul_nonneg hM₂ hL0_nonneg
        have h2 : -(3 / 4 : ℝ) * (k : ℝ) ^ 2 - (717 / 200 : ℝ) * (k : ℝ) ≤ 0 := by nlinarith
        linarith
      · have h1 := mul_le_mul_of_nonpos_left hL0_le hM₂.le
        have hM₂_ge : -(1 / 2 : ℝ) * (k : ℝ) - (239 / 100 : ℝ) ≤ M₂ := by
          have ha : (239 / 100 : ℝ) ≤ Real.exp (3 / 2) - (1 / Real.log 2) ^ 2 := by linarith
          have hkm1 : 0 ≤ (k : ℝ) - 1 := by linarith
          nlinarith
        have h2 := mul_le_mul_of_nonneg_right hM₂_ge
          (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ))
        linarith
    have hid : α + 2 * (k : ℝ) * β = ((k : ℝ) * x + ((Real.exp (3 / 2) * (1 / 2) -
        (1 / Real.log 2) ^ 2) * (k : ℝ) * ((k : ℝ) - 1) +
        2 * (2 - 1 / Real.log 2) * (k : ℝ) ^ 2) * x) + M₂ * L₀ - 4 * (k : ℝ) := by
      dsimp [α, β, M₂]; ring
    have hpoly : 0 < (2901 / 2000 : ℝ) * (k : ℝ) ^ 2 - (1157 / 200 : ℝ) * (k : ℝ) := by
      have h1 : 0 < (2901 / 2000 : ℝ) * ((k : ℝ) - 4) ^ 2 + (11608 / 2000 : ℝ) * ((k : ℝ) - 4) +
          (1 / 100 : ℝ) := by positivity
      linarith
    linarith
  have hpos := affine_d_pos hdk_r hα_pos hαβ_pos
  have hcheng := chengExplicitBound_eq_log k n d
  rw [← hx_eq, hL0_eq] at hcheng
  rw [olgicaThmMainTerm_def, ← hx_eq]; dsimp [α, β] at hpos; linarith

/-- Full-bound comparison between Equation (15) and Theorem 2.11 for small `d`: for `4 ≤ k`,
`d ≤ 2 * k`, and `e * k ≤ n`, `chengExplicitBound k n d < olgicaThmMainTerm k n d`. -/
theorem chengExplicitBound_lt_olgicaThmMainTerm_of_le {k n d : ℕ}
    (hk : 4 ≤ k) (hdk : d ≤ 2 * k) (hkn : Real.exp 1 * (k : ℝ) ≤ (n : ℝ)) :
    chengExplicitBound k n d < olgicaThmMainTerm k n d := by
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set x : ℝ := Real.log ((n : ℝ) / (k : ℝ))
  have hx_pos : 0 < x := by
    have h1 : 1 ≤ x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((le_div_iff₀ (by linarith)).mpr hkn)
    linarith
  rcases le_or_gt x (9 / 5) with hx18 | hx18
  · exact cheng_lt_olgica_small_x hk hdk hx_pos hx18 rfl
  · exact cheng_lt_olgica_mid_x hk hdk hx18 rfl

/-- Full-bound comparison between Equation (15) and Theorem 2.11 for large `n / k`: for `4 ≤ k`,
`1 ≤ d`, and `91 * k ≤ n`, `chengExplicitBound k n d < olgicaThmMainTerm k n d`. -/
theorem chengExplicitBound_lt_olgicaThmMainTerm_of_large_n {k n d : ℕ}
    (hk : 4 ≤ k) (hd : 1 ≤ d) (hkn : 91 * k ≤ n) :
    chengExplicitBound k n d < olgicaThmMainTerm k n d := by
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hkn_r : 91 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp1_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp1_lt : Real.exp 1 < (27183 / 10000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  set x : ℝ := Real.log ((n : ℝ) / (k : ℝ))
  have hx_gt : (9 / 2 : ℝ) < x := by
    have hexp_half_lt : Real.exp (1 / 2) < (165 / 100 : ℝ) := by
      have hb := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hb
      rw [show ((Nat.succ 2).factorial : ℝ) = 6 by norm_num,
        show ((Nat.succ 3).factorial : ℝ) = 24 by norm_num] at hb
      linarith
    have hexp92_lt : Real.exp (9 / 2) < 91 := by
      rw [show (9 / 2 : ℝ) = 4 + 1 / 2 by ring, Real.exp_add,
        show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      have h1 : Real.exp 1 ^ 4 < (27183 / 10000 : ℝ) ^ 4 := by
        have hsq : Real.exp 1 ^ 2 < (27183 / 10000 : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.exp 1)]
      have h2 := mul_lt_mul'' h1 hexp_half_lt (by positivity) (Real.exp_pos _).le
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos (9 / 2))
      (hexp92_lt.trans_le ((le_div_iff₀ (by linarith)).mpr hkn_r))
    rwa [Real.log_exp] at hlog
  have hx_pos : 0 < x := by linarith
  have hlogk_le : Real.log (k : ℝ) ≤ (Real.log 2 / 2) * (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h2 := Real.log_le_log (by positivity)
      (show (k : ℝ) / 4 ≤
        Real.exp ((k : ℝ) / 4 - 1) by linarith [Real.add_one_le_exp ((k : ℝ) / 4 - 1)])
    rw [Real.log_exp, Real.log_div hk_pos.ne' (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h2
    push_cast at h2
    have hpos := mul_nonneg (by linarith : 0 ≤ Real.log 2 / 2 - 1 / 4) (by linarith : 0 ≤
      (k : ℝ) - 4)
    linarith [show (Real.log 2 / 2) * (k : ℝ) - ((1 / 4 : ℝ) * (k : ℝ) + (2 * Real.log 2 - 1)) =
      (Real.log 2 / 2 - 1 / 4) * ((k : ℝ) - 4) by ring]
  set L₀ : ℝ := Real.log (k : ℝ) + (k : ℝ)
  have hL0_eq : Real.log ((k : ℝ) * Real.exp (k : ℝ)) = L₀ := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hL0_le : L₀ ≤ (Real.log 2 / 2 + 1) * (k : ℝ) := by dsimp [L₀]; linarith
  have hinv_lt : 1 / Real.log 2 < (1443 / 1000 : ℝ) :=
    (div_lt_div_iff₀ hlog2_pos (by norm_num)).mpr (by linarith)
  have hquad_coeff : (1 / Real.log 2) ^ 2 ≤ Real.exp 1 := by
    have h1 := mul_le_mul hinv_lt.le hinv_lt.le (by positivity : (0 : ℝ) ≤ 1 / Real.log 2)
      (by norm_num : (0 : ℝ) ≤ 1443 / 1000)
    linarith [show (1 / Real.log 2) * (1 / Real.log 2) = (1 / Real.log 2) ^ 2 by ring]
  have hrpow := exp_one_add_rpow_ge (by omega : 2 ≤ k) hx_pos 0
  rw [add_zero, sub_zero, mul_one] at hrpow
  have hquad1 : (1 / Real.log 2) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * x ≤
      Real.exp 1 * (k : ℝ) * ((k : ℝ) - 1) * x := by
    have hpos : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * x :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx_pos.le
    have h1 := mul_le_mul_of_nonneg_right hquad_coeff hpos
    linarith [show (1 / Real.log 2) ^ 2 * ((k : ℝ) * ((k : ℝ) - 1) * x) =
      (1 / Real.log 2) ^ 2 * (k : ℝ) * ((k : ℝ) - 1) * x by ring,
      show Real.exp 1 * ((k : ℝ) * ((k : ℝ) - 1) * x) =
        Real.exp 1 * (k : ℝ) * ((k : ℝ) - 1) * x by ring]
  have hquad2 : (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) * L₀ ≤ Real.exp 1 * ((k : ℝ) - 1) * L₀ := by
    have hL0_pos : 0 ≤ L₀ := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (k : ℝ)); dsimp [L₀]; linarith
    have hpos : 0 ≤ ((k : ℝ) - 1) * L₀ := mul_nonneg (by linarith) hL0_pos
    have h1 := mul_le_mul_of_nonneg_right hquad_coeff hpos
    linarith [show (1 / Real.log 2) ^ 2 * (((k : ℝ) - 1) * L₀) =
      (1 / Real.log 2) ^ 2 * ((k : ℝ) - 1) * L₀ by ring,
      show Real.exp 1 * (((k : ℝ) - 1) * L₀) = Real.exp 1 * ((k : ℝ) - 1) * L₀ by ring]
  have hd_term : (1 / Real.log 2) * (d : ℝ) * (k : ℝ) * x + (1 / Real.log 2) * (d : ℝ) * L₀ ≤
      2 * (d : ℝ) * ((k : ℝ) * x - 1) := by
    have h1 : (1 / Real.log 2) * L₀ ≤ (1 / 2 + 1 / Real.log 2) * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hL0_le (by positivity : (0 : ℝ) ≤ 1 / Real.log 2)
      rw [show (1 / Real.log 2) * ((Real.log 2 / 2 + 1) * (k : ℝ)) =
        (1 / 2 + 1 / Real.log 2) * (k : ℝ) by field_simp [hlog2_pos.ne']] at hmul
      exact hmul
    have h2 : (1 + 1 / Real.log 2) * (k : ℝ) ≤ (2 - 1 / Real.log 2) * (k : ℝ) * x := by
      have hmul_x := mul_le_mul_of_nonneg_left hx_gt.le (by linarith : 0 ≤ 2 - 1 / Real.log 2)
      have h3 := mul_le_mul_of_nonneg_right
        ((by linarith : (1 + 1 / Real.log 2 : ℝ) ≤ (2 - 1 / Real.log 2) * (9 / 2 : ℝ)).trans hmul_x)
        (by linarith : (0 : ℝ) ≤ (k : ℝ))
      linarith
    have h4 := mul_le_mul_of_nonneg_left
      (by linarith : (1 / Real.log 2) * L₀ + 2 ≤ (2 - 1 / Real.log 2) * (k : ℝ) * x)
      (by linarith : 0 ≤ (d : ℝ))
    linarith
  have hcheng := chengExplicitBound_eq_log k n d
  rw [hL0_eq] at hcheng
  rw [olgicaThmMainTerm_def]
  have hkx_pos : 0 < (k : ℝ) * x := mul_pos (by linarith) hx_pos
  linarith

end Papers.arxiv_2208_14066

end

