module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Singal, Che Chiang, Eugene Hsu,
   Eunsang Kim, Hsi-Sheng Goan, Min-Hsiu Hsieh, "Counting stabiliser codes for arbitrary
   dimension", arXiv:2209.01449 (v1), https://arxiv.org/abs/2209.01449, DOI:
   https://doi.org/10.22331/q-2023-07-06-1048. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2209_01449.CodeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Scaling Bounds for $[[n, k]]_d$ Stabilizer Codes (`arXiv:2209.01449v1`)

This module formalizes Appendix D.2 (`app:sec:inequality`, Eqs. `eq:bound_prod`,
`eq:inequality1`, `eq:frac1`), Corollary `cor:nkd_count_order_intro` (`main.tex:201-216`),
Corollary `cor:nkd_count_order` (`main.tex:685-726`), and the proof-note discrepancy witnesses
for `arXiv:2209.01449v1` under standard Lean axioms:

- **Lower and upper bounds on `zetaFactor` (Appendix D.2)**:
  * `one_lt_zetaFactor_factor` (`eq:inequality1`), `zetaFactor_self`, `one_lt_zetaFactor`, and
    `one_le_zetaFactor`.
  * `zetaFactor_le_prod_one_add_inv_pow_two` (`eq:frac1`).
  * `weierstrass_prod_one_sub_inv_pow_two`, `zetaFactor_lt_512_div_147`, `zetaFactor_lt_four`, and
    `zetaFactor_lt_exp_157` (`eq:bound_prod`).
- **Proof-note discrepancy witnesses (`README.md#formalization-notes`)**:
  * `robin_138_counterexample` and `not_robin_138_bound`: at `d = 223092870` (primorial `#23`),
    `d.primeFactors.card = 9 > 1.38 * Real.log d / Real.log (Real.log d)`, refuting the rounded
    Robin 1983 constant `c_2 = 1.38` in Eq. `(720)` (`eq:r_upperbound`).
  * `exp_157_gt_two_rpow_217`: `(2 : ℝ) ^ (2.17 : ℝ) < Real.exp 1.57`, witnessing that the
    `d = 2` upper bound requires the sharper `zetaFactor 2 n k < 4` bound rather than `e^{1.57}`.
- **Main asymptotic scaling bounds (`cor:nkd_count_order_intro` and `cor:nkd_count_order`)**:
  * `nStab_prime_pow_order_bounds` (`eq:count_stab3`) and
    `nStab_lt_exp_primeFactors_mul_pow` (`eq:count_stab_4`).
  * `prod_zetaFactor_lt_rpow_217`, `nStab_order_bounds`, `nStabSpaces_order_bounds`, and
    `nStabStates_order_bounds` for all `2 ≤ d` and `k ≤ n` with `c = 2.17`.
-/

public section

namespace Papers.arxiv_2209_01449

/-! ### 1. Appendix D.2 Bounds on `zetaFactor` -/

/-- Each individual factor of `zetaFactor p n k` is strictly greater than `1` when `2 ≤ p` and
`j < n - k`. -/
theorem one_lt_zetaFactor_factor {p n k j : ℕ} (hp : 2 ≤ p) (hj : j < n - k) :
    1 < (1 - (p : ℝ)⁻¹ ^ (2 * (n - j))) / (1 - (p : ℝ)⁻¹ ^ (n - k - j)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hp1)
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hexp_pos : 0 < n - k - j := by omega
  have hexp_lt : n - k - j < 2 * (n - j) := by omega
  have hpow_den_lt : (p : ℝ)⁻¹ ^ (n - k - j) < 1 :=
    pow_lt_one₀ hinv_pos.le hinv_lt hexp_pos.ne'
  have hpow_lt : (p : ℝ)⁻¹ ^ (2 * (n - j)) < (p : ℝ)⁻¹ ^ (n - k - j) :=
    pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt hexp_lt
  have hden_pos : 0 < 1 - (p : ℝ)⁻¹ ^ (n - k - j) := sub_pos.mpr hpow_den_lt
  rw [one_lt_div hden_pos]
  linarith

/-- At `k = n`, the product defining `zetaFactor p n n` is empty and equals `1`. -/
theorem zetaFactor_self (p n : ℕ) : zetaFactor p n n = 1 := by
  simp

/-- Strict lower bound `1 < zetaFactor p n k` for `2 ≤ p` and `k < n`. -/
theorem one_lt_zetaFactor {p n k : ℕ} (hp : 2 ≤ p) (hk : k < n) :
    1 < zetaFactor p n k := by
  rw [zetaFactor_eq_prod]
  calc (1 : ℝ)
      = ∏ _j ∈ Finset.range (n - k), (1 : ℝ) := by simp
    _ < ∏ j ∈ Finset.range (n - k),
          (1 - (p : ℝ)⁻¹ ^ (2 * (n - j))) / (1 - (p : ℝ)⁻¹ ^ (n - k - j)) :=
        Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ zero_lt_one)
          (fun j hj ↦ one_lt_zetaFactor_factor hp (Finset.mem_range.mp hj))
          (Finset.nonempty_range_iff.mpr (by omega))

/-- Uniform lower bound `1 ≤ zetaFactor p n k` for `2 ≤ p` and `k ≤ n`. -/
theorem one_le_zetaFactor {p n k : ℕ} (hp : 2 ≤ p) (hk : k ≤ n) :
    1 ≤ zetaFactor p n k := by
  rcases eq_or_lt_of_le hk with rfl | hk'
  · rw [zetaFactor_self]
  · exact (one_lt_zetaFactor hp hk').le

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ x ∈ s, 0 ≤ a x) (ha1 : ∀ x ∈ s, a x ≤ 1) :
    1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 - a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ y ∈ s, a y :=
      Finset.sum_nonneg fun y hy ↦ ha0 y (Finset.mem_insert_of_mem hy)
    have hih : 1 - ∑ y ∈ s, a y ≤ ∏ y ∈ s, (1 - a y) :=
      ih (fun y hy ↦ ha0 y (Finset.mem_insert_of_mem hy))
        (fun y hy ↦ ha1 y (Finset.mem_insert_of_mem hy))
    nlinarith

private lemma sum_range_inv_pow_two (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 : ℝ)⁻¹ ^ j = 2 * (1 - (2 : ℝ)⁻¹ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Finite Weierstrass product lower bound: for every `r : ℕ`,
`(147 : ℝ) / 512 < ∏ t ∈ Finset.Icc 1 r, (1 - (2 : ℝ)⁻¹ ^ t)`. -/
theorem weierstrass_prod_one_sub_inv_pow_two (r : ℕ) :
    (147 : ℝ) / 512 < ∏ t ∈ Finset.Icc 1 r, (1 - (2 : ℝ)⁻¹ ^ t) := by
  rcases le_or_gt r 3 with hr | hr
  · interval_cases r
    · simp; norm_num
    · norm_num [Finset.prod_Icc_succ_top]
    · norm_num [Finset.prod_Icc_succ_top]
    · norm_num [Finset.prod_Icc_succ_top]
  · have hsplit : Finset.Icc 1 r = Finset.Icc 1 3 ∪ Finset.Icc 4 r := by
      ext t
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 r) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_Icc] at ht1 ht2
      omega
    have hhead : ∏ t ∈ Finset.Icc 1 3, (1 - (2 : ℝ)⁻¹ ^ t) = 21 / 64 := by
      norm_num [Finset.prod_Icc_succ_top]
    have htail_img : Finset.Icc 4 r = (Finset.range (r - 3)).image (fun j ↦ 4 + j) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨ht4, htr⟩
        exact ⟨t - 4, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega
    have hsum : ∑ t ∈ Finset.Icc 4 r, (2 : ℝ)⁻¹ ^ t = (1 - (2 : ℝ)⁻¹ ^ (r - 3)) / 8 := by
      rw [htail_img, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      have hpow :
          ∑ j ∈ Finset.range (r - 3), (2 : ℝ)⁻¹ ^ (4 + j) =
            (2 : ℝ)⁻¹ ^ 4 * ∑ j ∈ Finset.range (r - 3), (2 : ℝ)⁻¹ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
      rw [hpow, sum_range_inv_pow_two]
      ring
    have hsum_lt : ∑ t ∈ Finset.Icc 4 r, (2 : ℝ)⁻¹ ^ t < 1 / 8 := by
      rw [hsum]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (r - 3) := by positivity
      linarith
    have hweier :
        1 - ∑ t ∈ Finset.Icc 4 r, (2 : ℝ)⁻¹ ^ t ≤
          ∏ t ∈ Finset.Icc 4 r, (1 - (2 : ℝ)⁻¹ ^ t) := by
      refine one_sub_sum_le_prod_one_sub _ _ (fun t _ ↦ by positivity) fun t _ ↦ ?_
      exact pow_le_one₀ (by positivity) (by norm_num)
    have htail_gt : (7 : ℝ) / 8 < ∏ t ∈ Finset.Icc 4 r, (1 - (2 : ℝ)⁻¹ ^ t) := by
      linarith
    rw [hsplit, Finset.prod_union hdisj, hhead]
    linarith

private lemma icc_one_eq_image_range_succ (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
  ext t
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨ht1, htm⟩
    exact ⟨t - 1, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    omega

private lemma zetaFactor_le_prod_inv_one_sub_inv_pow_two {p n k : ℕ} (hp : 2 ≤ p) :
    zetaFactor p n k ≤ ∏ t ∈ Finset.Icc 1 (n - k), (1 - (2 : ℝ)⁻¹ ^ t)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv_le : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
  have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hstep1 :
      zetaFactor p n k ≤ ∏ j ∈ Finset.range (n - k), (1 - (2 : ℝ)⁻¹ ^ (n - k - j))⁻¹ := by
    rw [zetaFactor_eq_prod]
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hj' : j < n - k := Finset.mem_range.mp hj
      exact (zero_lt_one.trans (one_lt_zetaFactor_factor hp hj')).le
    · have hj' : j < n - k := Finset.mem_range.mp hj
      have hpow_num : 0 ≤ (p : ℝ)⁻¹ ^ (2 * (n - j)) := by positivity
      have hnum_le : 1 - (p : ℝ)⁻¹ ^ (2 * (n - j)) ≤ 1 := by linarith
      have hpow_le : (p : ℝ)⁻¹ ^ (n - k - j) ≤ (2 : ℝ)⁻¹ ^ (n - k - j) :=
        pow_le_pow_left₀ hinv_pos.le hinv_le _
      have hden2_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ (n - k - j) := by
        have hlt : (2 : ℝ)⁻¹ ^ (n - k - j) < 1 :=
          pow_lt_one₀ (by positivity) (by norm_num) (by omega)
        linarith
      have hden_ge : 1 - (2 : ℝ)⁻¹ ^ (n - k - j) ≤ 1 - (p : ℝ)⁻¹ ^ (n - k - j) := by linarith
      calc (1 - (p : ℝ)⁻¹ ^ (2 * (n - j))) / (1 - (p : ℝ)⁻¹ ^ (n - k - j))
          ≤ 1 / (1 - (p : ℝ)⁻¹ ^ (n - k - j)) :=
            div_le_div_of_nonneg_right hnum_le (hden2_pos.le.trans hden_ge)
        _ = (1 - (p : ℝ)⁻¹ ^ (n - k - j))⁻¹ := one_div _
        _ ≤ (1 - (2 : ℝ)⁻¹ ^ (n - k - j))⁻¹ := inv_anti₀ hden2_pos hden_ge
  have hrefl :
      ∏ j ∈ Finset.range (n - k), (1 - (2 : ℝ)⁻¹ ^ (n - k - j))⁻¹ =
        ∏ j ∈ Finset.range (n - k), (1 - (2 : ℝ)⁻¹ ^ (j + 1))⁻¹ := by
    rw [← Finset.prod_range_reflect (fun j ↦ (1 - (2 : ℝ)⁻¹ ^ (j + 1))⁻¹) (n - k)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < n - k := Finset.mem_range.mp hj
    rw [show n - k - 1 - j + 1 = n - k - j by omega]
  have hprod_eq :
      ∏ j ∈ Finset.range (n - k), (1 - (2 : ℝ)⁻¹ ^ (j + 1))⁻¹ =
        ∏ t ∈ Finset.Icc 1 (n - k), (1 - (2 : ℝ)⁻¹ ^ t)⁻¹ := by
    rw [icc_one_eq_image_range_succ, Finset.prod_image (fun a _ b _ hab ↦ by omega)]
  exact hstep1.trans_eq (hrefl.trans hprod_eq)

/-- Finite exponential-free upper bound on `zetaFactor` in terms of `∏ (1 + 2⁻¹ ^ j)`. -/
theorem zetaFactor_le_prod_one_add_inv_pow_two {p n k : ℕ} (hp : 2 ≤ p) :
    zetaFactor p n k ≤ ∏ j ∈ Finset.range (n - k), (1 + (2 : ℝ)⁻¹ ^ j) := by
  have hle := zetaFactor_le_prod_inv_one_sub_inv_pow_two (n := n) (k := k) hp
  rw [icc_one_eq_image_range_succ, Finset.prod_image (fun a _ b _ hab ↦ by omega)] at hle
  refine hle.trans (Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_)
  · have hlt : (2 : ℝ)⁻¹ ^ (j + 1) < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    exact inv_nonneg.mpr (by linarith)
  · have hpow_le : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ := by
      calc (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ := pow_succ _ j
        _ ≤ 1 * (2 : ℝ)⁻¹ := mul_le_mul_of_nonneg_right
            (pow_le_one₀ (by positivity) (by norm_num)) (by positivity)
        _ = (2 : ℝ)⁻¹ := one_mul _
    have hden_ge : (2 : ℝ)⁻¹ ≤ 1 - (2 : ℝ)⁻¹ ^ (j + 1) := by linarith
    have hden_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ (j + 1) := by linarith
    have hdiv_le : (2 : ℝ)⁻¹ ^ (j + 1) / (1 - (2 : ℝ)⁻¹ ^ (j + 1)) ≤ (2 : ℝ)⁻¹ ^ j := by
      rw [div_le_iff₀ hden_pos]
      calc (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ j * (2 : ℝ)⁻¹ := pow_succ _ j
        _ ≤ (2 : ℝ)⁻¹ ^ j * (1 - (2 : ℝ)⁻¹ ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hinv_eq :
        (1 - (2 : ℝ)⁻¹ ^ (j + 1))⁻¹ =
          1 + (2 : ℝ)⁻¹ ^ (j + 1) / (1 - (2 : ℝ)⁻¹ ^ (j + 1)) := by
      rw [one_add_div hden_pos.ne', sub_add_cancel, one_div]
    linarith

/-- Sharp rational upper bound `zetaFactor p n k < 512 / 147` for all `2 ≤ p` and `n, k : ℕ`. -/
theorem zetaFactor_lt_512_div_147 {p n k : ℕ} (hp : 2 ≤ p) :
    zetaFactor p n k < 512 / 147 := by
  have hle := zetaFactor_le_prod_inv_one_sub_inv_pow_two (n := n) (k := k) hp
  rw [Finset.prod_inv_distrib] at hle
  have hw := weierstrass_prod_one_sub_inv_pow_two (n - k)
  have hinv_lt :
      (∏ t ∈ Finset.Icc 1 (n - k), (1 - (2 : ℝ)⁻¹ ^ t))⁻¹ < ((147 : ℝ) / 512)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hw
  have hval : ((147 : ℝ) / 512)⁻¹ = 512 / 147 := by norm_num
  exact hle.trans_lt (hinv_lt.trans_eq hval)

/-- Strict integer upper bound `zetaFactor p n k < 4` for all `2 ≤ p` and `n, k : ℕ`. -/
theorem zetaFactor_lt_four {p n k : ℕ} (hp : 2 ≤ p) : zetaFactor p n k < 4 :=
  (zetaFactor_lt_512_div_147 hp).trans (by norm_num)

private lemma four_point_seven_lt_exp_157 : (4.7 : ℝ) < Real.exp (1.57 : ℝ) := by
  have hsum : ∑ i ∈ Finset.range 5, (1.57 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (1.57 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hnum : (4.7 : ℝ) < ∑ i ∈ Finset.range 5, (1.57 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hnum.trans_le hsum

/-- Uniform exponential upper bound `zetaFactor p n k < Real.exp 1.57` for all `2 ≤ p` and
`n, k : ℕ`. -/
theorem zetaFactor_lt_exp_157 {p n k : ℕ} (hp : 2 ≤ p) :
    zetaFactor p n k < Real.exp (1.57 : ℝ) :=
  (zetaFactor_lt_four hp).trans ((by norm_num : (4 : ℝ) < 4.7).trans four_point_seven_lt_exp_157)

/-! ### 2. Proof-Note Discrepancy Witnesses -/

private lemma primeFactors_223092870 :
    (223092870 : ℕ).primeFactors = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  have h17 : Nat.Prime 17 := by decide
  have h19 : Nat.Prime 19 := by decide
  have h23 : Nat.Prime 23 := by decide
  rw [show (223092870 : ℕ) = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23))))))) from rfl]
  rw [Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    h2.primeFactors, h3.primeFactors, h5.primeFactors, h7.primeFactors, h11.primeFactors,
    h13.primeFactors, h17.primeFactors, h19.primeFactors, h23.primeFactors]
  rfl

private lemma log_223092870_bounds :
    (19.22 : ℝ) < Real.log (223092870 : ℝ) ∧ Real.log (223092870 : ℝ) < 19.23 := by
  have hexp_lo : Real.exp (0.961 : ℝ) ≤ 2.6145 := by
    have hb := Real.exp_bound' (x := (0.961 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by decide)
    have hnum :
        (∑ m ∈ Finset.range 5, (0.961 : ℝ) ^ m / (m.factorial : ℝ)) +
            (0.961 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((5 : ℕ).factorial * (5 : ℕ)) ≤ 2.6145 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hb.trans hnum
  have hlo : (19.22 : ℝ) < Real.log (223092870 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp_mul : Real.exp (19.22 : ℝ) = (Real.exp (0.961 : ℝ)) ^ (20 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (Real.exp (0.961 : ℝ)) ^ (20 : ℕ) ≤ (2.6145 : ℝ) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_lo 20
    have hnum : (2.6145 : ℝ) ^ (20 : ℕ) < 223092870 := by norm_num
    rw [hexp_mul]
    exact hpow.trans_lt hnum
  have hexp_hi : (2.615 : ℝ) ≤ Real.exp (0.9615 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (0.9615 : ℝ)) (by norm_num) 7
    have hnum : (2.615 : ℝ) ≤ ∑ i ∈ Finset.range 7, (0.9615 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans hs
  have hhi : Real.log (223092870 : ℝ) < 19.23 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp_mul : Real.exp (19.23 : ℝ) = (Real.exp (0.9615 : ℝ)) ^ (20 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow : (2.615 : ℝ) ^ (20 : ℕ) ≤ (Real.exp (0.9615 : ℝ)) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hexp_hi 20
    have hnum : (223092870 : ℝ) < (2.615 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [hexp_mul]
    exact hnum.trans_le hpow
  exact ⟨hlo, hhi⟩

private lemma log_log_223092870_gt : (2.955 : ℝ) < Real.log (Real.log (223092870 : ℝ)) := by
  have hlog_pos : 0 < Real.log (223092870 : ℝ) := by linarith [log_223092870_bounds.1]
  rw [Real.lt_log_iff_exp_lt hlog_pos]
  have hexp_up : Real.exp (0.591 : ℝ) ≤ 1.806 := by
    have hb := Real.exp_bound' (x := (0.591 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by decide)
    have hnum :
        (∑ m ∈ Finset.range 5, (0.591 : ℝ) ^ m / (m.factorial : ℝ)) +
            (0.591 : ℝ) ^ 5 * ((5 : ℕ) + 1) / ((5 : ℕ).factorial * (5 : ℕ)) ≤ 1.806 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hb.trans hnum
  have hexp_mul : Real.exp (2.955 : ℝ) = (Real.exp (0.591 : ℝ)) ^ (5 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow : (Real.exp (0.591 : ℝ)) ^ (5 : ℕ) ≤ (1.806 : ℝ) ^ (5 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp_up 5
  have hnum : (1.806 : ℝ) ^ (5 : ℕ) < 19.22 := by norm_num
  rw [hexp_mul]
  exact hpow.trans_lt (hnum.trans log_223092870_bounds.1)

/-- Counterexample witness at the primorial
`d = 223092870 = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23` showing that the rounded Robin constant
`1.38` violates `r(d) ≤ 1.38 * log d / log (log d)`. -/
theorem robin_138_counterexample :
    (223092870 : ℕ).primeFactors.card = 9 ∧
      0 < Real.log (Real.log (223092870 : ℝ)) ∧
      (1.38 : ℝ) * Real.log (223092870 : ℝ) / Real.log (Real.log (223092870 : ℝ)) < 9 := by
  have hcard : (223092870 : ℕ).primeFactors.card = 9 := by
    rw [primeFactors_223092870]
    decide
  have hll : 2.955 < Real.log (Real.log (223092870 : ℝ)) := log_log_223092870_gt
  have hll_pos : 0 < Real.log (Real.log (223092870 : ℝ)) := by linarith
  have hineq :
      (1.38 : ℝ) * Real.log (223092870 : ℝ) / Real.log (Real.log (223092870 : ℝ)) < 9 := by
    rw [div_lt_iff₀ hll_pos]
    nlinarith [log_223092870_bounds.2, hll]
  exact ⟨hcard, hll_pos, hineq⟩

/-- Explicit negation of the rounded Robin bound with constant `1.38` at `d = 223092870`. -/
theorem not_robin_138_bound :
    ¬ ((223092870 : ℕ).primeFactors.card : ℝ) ≤
        (1.38 : ℝ) * Real.log (223092870 : ℝ) / Real.log (Real.log (223092870 : ℝ)) := by
  obtain ⟨hcard, _, hlt⟩ := robin_138_counterexample
  rw [hcard]
  norm_num at hlt ⊢
  linarith

/-- Witness showing `2 ^ 2.17 < Real.exp 1.57`, so the `d = 2` upper bound does not follow
directly from `e^{1.57} ≤ 2^{2.17}`. -/
theorem exp_157_gt_two_rpow_217 : (2 : ℝ) ^ (2.17 : ℝ) < Real.exp (1.57 : ℝ) := by
  have h46 : (4.6 : ℝ) < Real.exp (1.57 : ℝ) :=
    (by norm_num : (4.6 : ℝ) < 4.7).trans four_point_seven_lt_exp_157
  have h100_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2.17 : ℝ) := by positivity
  rw [← pow_lt_pow_iff_left₀ h100_pos (Real.exp_pos _).le (by decide : (100 : ℕ) ≠ 0)]
  have hlhs : ((2 : ℝ) ^ (2.17 : ℝ)) ^ (100 : ℕ) = (2 : ℝ) ^ (217 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_natCast]
  have h115 : (2 : ℝ) < (1.15 : ℝ) ^ (5 : ℕ) := by norm_num
  have hpow20 : (2 : ℝ) ^ (20 : ℕ) < (1.15 : ℝ) ^ (100 : ℕ) := by
    have h : ((2 : ℝ)) ^ (20 : ℕ) < ((1.15 : ℝ) ^ (5 : ℕ)) ^ (20 : ℕ) :=
      pow_lt_pow_left₀ h115 (by norm_num) (by decide)
    simpa [← pow_mul] using h
  have h217 : (2 : ℝ) ^ (217 : ℕ) < (4.6 : ℝ) ^ (100 : ℕ) := by
    calc (2 : ℝ) ^ (217 : ℕ)
        = (2 : ℝ) ^ (17 : ℕ) * (4 : ℝ) ^ (100 : ℕ) := by norm_num
      _ < (2 : ℝ) ^ (20 : ℕ) * (4 : ℝ) ^ (100 : ℕ) := by
          gcongr
          · norm_num
          · decide
      _ < (1.15 : ℝ) ^ (100 : ℕ) * (4 : ℝ) ^ (100 : ℕ) := by gcongr
      _ = (4.6 : ℝ) ^ (100 : ℕ) := by
          rw [← mul_pow]; norm_num
  have hrhs : (4.6 : ℝ) ^ (100 : ℕ) < (Real.exp (1.57 : ℝ)) ^ (100 : ℕ) :=
    pow_lt_pow_left₀ h46 (by norm_num) (by decide)
  exact hlhs.trans_lt (h217.trans hrhs)

/-! ### 3. Main Scaling Corollary (`cor:nkd_count_order_intro` and `cor:nkd_count_order`) -/

private lemma two_mul_three_pow_pred_card_le {d : ℕ} (hd : 2 ≤ d) :
    2 * 3 ^ (d.primeFactors.card - 1) ≤ d := by
  have hd0 : d ≠ 0 := by omega
  have hprod_dvd : ∏ p ∈ d.primeFactors, p ∣ d := Nat.prod_primeFactors_dvd d
  have hprod_le : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd (by omega) hprod_dvd
  by_cases h2 : 2 ∈ d.primeFactors
  · have hmul : 2 * ∏ p ∈ d.primeFactors.erase 2, p = ∏ p ∈ d.primeFactors, p :=
      Finset.mul_prod_erase d.primeFactors (fun p ↦ p) h2
    have hcard : (d.primeFactors.erase 2).card = d.primeFactors.card - 1 :=
      Finset.card_erase_of_mem h2
    have h3 : ∏ _p ∈ d.primeFactors.erase 2, 3 ≤ ∏ p ∈ d.primeFactors.erase 2, p := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hp_mem := Finset.mem_of_mem_erase hp
      have hp_ne : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp2 : 2 ≤ p := hp_prime.two_le
      omega
    rw [Finset.prod_const, hcard] at h3
    calc 2 * 3 ^ (d.primeFactors.card - 1)
        ≤ 2 * ∏ p ∈ d.primeFactors.erase 2, p := Nat.mul_le_mul_left 2 h3
      _ = ∏ p ∈ d.primeFactors, p := hmul
      _ ≤ d := hprod_le
  · have h3 : ∏ _p ∈ d.primeFactors, 3 ≤ ∏ p ∈ d.primeFactors, p := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_ne : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
      have hp2 : 2 ≤ p := hp_prime.two_le
      omega
    rw [Finset.prod_const] at h3
    have hle_pow : 3 ^ (d.primeFactors.card - 1) ≤ 3 ^ d.primeFactors.card :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)
    have hne : d.primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (by omega)
    have hcard1 : 1 ≤ d.primeFactors.card := Finset.Nonempty.card_pos hne
    have hpow_mul : 2 * 3 ^ (d.primeFactors.card - 1) ≤ 3 ^ d.primeFactors.card := by
      calc 2 * 3 ^ (d.primeFactors.card - 1)
          ≤ 3 * 3 ^ (d.primeFactors.card - 1) := Nat.mul_le_mul_right _ (by decide)
        _ = 3 ^ ((d.primeFactors.card - 1) + 1) := by rw [pow_succ']
        _ = 3 ^ d.primeFactors.card := by rw [Nat.sub_add_cancel hcard1]
    exact hpow_mul.trans (h3.trans hprod_le)

/-- Uniform upper bound on the Euler product over `d.primeFactors`: for every `d ≥ 2` and `n, k`,
`∏ p ∈ d.primeFactors, zetaFactor p n k < (d : ℝ) ^ (2.17 : ℝ)`. -/
theorem prod_zetaFactor_lt_rpow_217 (n k d : ℕ) (hd : 2 ≤ d) :
    ∏ p ∈ d.primeFactors, zetaFactor p n k < (d : ℝ) ^ (2.17 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcard_pos : 1 ≤ d.primeFactors.card := Finset.Nonempty.card_pos hne
  rcases eq_or_lt_of_le hcard_pos with hcard1 | hcard2
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1.symm
    have hp_mem : p ∈ d.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hprod_eq : ∏ q ∈ d.primeFactors, zetaFactor q n k = zetaFactor p n k := by
      rw [hp_eq, Finset.prod_singleton]
    have hlt4 : zetaFactor p n k < 4 := zetaFactor_lt_four hp_prime.two_le
    rw [hprod_eq]
    rcases eq_or_lt_of_le hd with rfl | hd3
    · have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have hrpow : (2 : ℝ) ^ (2 : ℝ) < (2 : ℝ) ^ (2.17 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      exact hlt4.trans (h4 ▸ hrpow)
    · have hd3' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 3 ≤ d)
      have h4 : (4 : ℝ) < (3 : ℝ) ^ (2 : ℝ) := by norm_num
      have h3 : (3 : ℝ) ^ (2 : ℝ) < (3 : ℝ) ^ (2.17 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have hle : (3 : ℝ) ^ (2.17 : ℝ) ≤ (d : ℝ) ^ (2.17 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hd3' (by norm_num)
      exact hlt4.trans (h4.trans (h3.trans_le hle))
  · set r : ℕ := d.primeFactors.card
    have hr2 : 2 ≤ r := hcard2
    have hnat_le : 2 * 3 ^ (r - 1) ≤ d := two_mul_three_pow_pred_card_le hd
    have hreal_le : (2 : ℝ) * (3 : ℝ) ^ (r - 1) ≤ (d : ℝ) := by exact_mod_cast hnat_le
    have hpos_lhs : (0 : ℝ) < (2 : ℝ) * (3 : ℝ) ^ (r - 1) := by positivity
    have hlog_le : Real.log ((2 : ℝ) * (3 : ℝ) ^ (r - 1)) ≤ Real.log (d : ℝ) :=
      Real.log_le_log hpos_lhs hreal_le
    have hlog_lhs :
        Real.log ((2 : ℝ) * (3 : ℝ) ^ (r - 1)) =
          Real.log 2 + ((r - 1 : ℕ) : ℝ) * Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlog_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlog2 : (0.69 : ℝ) < Real.log 2 :=
      (by norm_num : (0.69 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
    have hlog3 : (1.09 : ℝ) < Real.log 3 :=
      (by norm_num : (1.09 : ℝ) < 1.0986122885).trans Real.log_three_gt_d9
    have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hlog_d_gt : (0.69 : ℝ) + ((r : ℝ) - 1) * 1.09 < Real.log (d : ℝ) := by
      rw [hlog_lhs, hlog_cast] at hlog_le
      nlinarith
    have hexp_lt : (r : ℝ) * 1.57 < Real.log (d : ℝ) * 2.17 := by nlinarith
    have hprod_lt :
        ∏ p ∈ d.primeFactors, zetaFactor p n k <
          ∏ _p ∈ d.primeFactors, Real.exp (1.57 : ℝ) := by
      refine Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_) hne
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        rcases le_or_gt k n with hkn | hnk
        · exact zero_lt_one.trans_le (one_le_zetaFactor hp_prime.two_le hkn)
        · have h0 : n - k = 0 := Nat.sub_eq_zero_of_le hnk.le
          simp [h0]
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        exact zetaFactor_lt_exp_157 hp_prime.two_le
    rw [Finset.prod_const, ← Real.exp_nat_mul] at hprod_lt
    have hrpow : (d : ℝ) ^ (2.17 : ℝ) = Real.exp (Real.log (d : ℝ) * 2.17) :=
      Real.rpow_def_of_pos hd_pos (2.17 : ℝ)
    rw [hrpow]
    exact hprod_lt.trans (Real.exp_lt_exp.mpr hexp_lt)

private lemma cast_exp_nStab {n k : ℕ} (hk : k ≤ n) :
    (((n - k) * (n + 3 * k + 1) / 2 : ℕ) : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) + 3 * (k : ℝ) + 1) / 2 := by
  have hdvd : 2 ∣ (n - k) * (n + 3 * k + 1) :=
    even_iff_two_dvd.mp (even_sub_mul_add_three_mul n k)
  rw [Nat.cast_div hdvd (by norm_num)]
  push_cast [Nat.cast_sub hk]
  ring

private lemma even_sub_mul_add_three_mul_add_three (n k : ℕ) :
    Even ((n - k) * (n + 3 * k + 3)) := by
  rw [show n + 3 * k + 3 = (n + 3 * k + 1) + 2 by omega, mul_add, mul_comm (n - k) 2]
  exact (even_sub_mul_add_three_mul n k).add (even_two_mul _)

private lemma cast_exp_nStabSpaces {n k : ℕ} (hk : k ≤ n) :
    (((n - k) * (n + 3 * k + 3) / 2 : ℕ) : ℝ) =
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) + 3 * (k : ℝ) + 3) / 2 := by
  have hdvd : 2 ∣ (n - k) * (n + 3 * k + 3) :=
    even_iff_two_dvd.mp (even_sub_mul_add_three_mul_add_three n k)
  rw [Nat.cast_div hdvd (by norm_num)]
  push_cast [Nat.cast_sub hk]
  ring

/-- Prime-power scaling bounds for `nStab n k (p ^ m)`:
`(p ^ m) ^ ((n - k)(n + 3k + 1)/2) ≤ nStab n k (p ^ m)` and
`nStab n k (p ^ m) < exp 1.57 * (p ^ m) ^ ((n - k)(n + 3k + 1)/2)`. -/
theorem nStab_prime_pow_order_bounds (n k p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) (hk : k ≤ n) :
    ((p ^ m : ℕ) : ℝ) ^ ((n - k : ℝ) * (n + 3 * k + 1) / 2) ≤ (nStab n k (p ^ m) : ℝ) ∧
      (nStab n k (p ^ m) : ℝ) <
        Real.exp (1.57 : ℝ) * ((p ^ m : ℕ) : ℝ) ^ ((n - k : ℝ) * (n + 3 * k + 1) / 2) := by
  have hpm_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hp.pos (n := m)
  rw [nStab_prime_pow_real n k p m hp hm hk, ← Real.rpow_natCast, cast_exp_nStab hk]
  have hpow_pos : (0 : ℝ) < ((p ^ m : ℕ) : ℝ) ^ (((n : ℝ) - k) * (n + 3 * k + 1) / 2) :=
    Real.rpow_pos_of_pos hpm_pos _
  refine ⟨?_, ?_⟩
  · calc ((p ^ m : ℕ) : ℝ) ^ (((n : ℝ) - k) * (n + 3 * k + 1) / 2)
        = ((p ^ m : ℕ) : ℝ) ^ (((n : ℝ) - k) * (n + 3 * k + 1) / 2) * 1 := (mul_one _).symm
      _ ≤ ((p ^ m : ℕ) : ℝ) ^ (((n : ℝ) - k) * (n + 3 * k + 1) / 2) * zetaFactor p n k :=
          mul_le_mul_of_nonneg_left (one_le_zetaFactor hp.two_le hk) hpow_pos.le
  · rw [mul_comm (Real.exp (1.57 : ℝ))]
    exact mul_lt_mul_of_pos_left (zetaFactor_lt_exp_157 hp.two_le) hpow_pos

/-- General-$d$ intermediate upper bound in terms of `r(d) = d.primeFactors.card`:
`nStab n k d < exp (1.57 * r(d)) * d ^ ((n - k)(n + 3k + 1)/2)`. -/
theorem nStab_lt_exp_primeFactors_mul_pow (n k d : ℕ) (hd : 2 ≤ d) (hk : k ≤ n) :
    (nStab n k d : ℝ) <
      Real.exp ((1.57 : ℝ) * d.primeFactors.card) *
        (d : ℝ) ^ ((n - k : ℝ) * (n + 3 * k + 1) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  rw [nStab_real n k d hd hk, ← Real.rpow_natCast, cast_exp_nStab hk]
  have hpow_pos : (0 : ℝ) < (d : ℝ) ^ (((n : ℝ) - k) * (n + 3 * k + 1) / 2) :=
    Real.rpow_pos_of_pos hd_pos _
  have hprod_lt :
      ∏ p ∈ d.primeFactors, zetaFactor p n k <
        Real.exp ((1.57 : ℝ) * d.primeFactors.card) := by
    have hlt :
        ∏ p ∈ d.primeFactors, zetaFactor p n k <
          ∏ _p ∈ d.primeFactors, Real.exp (1.57 : ℝ) := by
      refine Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_) hne
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        exact zero_lt_one.trans_le (one_le_zetaFactor hp_prime.two_le hk)
      · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        exact zetaFactor_lt_exp_157 hp_prime.two_le
    rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm] at hlt
    exact hlt
  rw [mul_comm (Real.exp _)]
  exact mul_lt_mul_of_pos_left hprod_lt hpow_pos

private lemma one_le_prod_zetaFactor {n k d : ℕ} (hk : k ≤ n) :
    1 ≤ ∏ p ∈ d.primeFactors, zetaFactor p n k := by
  refine Finset.one_le_prod₀ fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  exact one_le_zetaFactor hp_prime.two_le hk

private lemma rpow_mul_prod_zetaFactor_bounds {n k d : ℕ} (hd : 2 ≤ d) (hk : k ≤ n) (E : ℝ) :
    (d : ℝ) ^ E ≤ (d : ℝ) ^ E * ∏ p ∈ d.primeFactors, zetaFactor p n k ∧
      (d : ℝ) ^ E * ∏ p ∈ d.primeFactors, zetaFactor p n k < (d : ℝ) ^ (E + 2.17) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpow_pos : (0 : ℝ) < (d : ℝ) ^ E := Real.rpow_pos_of_pos hd_pos E
  refine ⟨?_, ?_⟩
  · calc (d : ℝ) ^ E = (d : ℝ) ^ E * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) ^ E * ∏ p ∈ d.primeFactors, zetaFactor p n k :=
          mul_le_mul_of_nonneg_left (one_le_prod_zetaFactor hk) hpow_pos.le
  · calc (d : ℝ) ^ E * ∏ p ∈ d.primeFactors, zetaFactor p n k
        < (d : ℝ) ^ E * (d : ℝ) ^ (2.17 : ℝ) :=
          mul_lt_mul_of_pos_left (prod_zetaFactor_lt_rpow_217 n k d hd) hpow_pos
      _ = (d : ℝ) ^ (E + 2.17) := (Real.rpow_add hd_pos _ _).symm

/-- Asymptotic scaling bounds for `nStab n k d` with `c = 2.17`:
`d ^ ((n - k)(n + 3k + 1)/2) ≤ nStab n k d < d ^ ((n - k)(n + 3k + 1)/2 + 2.17)`. -/
theorem nStab_order_bounds (n k d : ℕ) (hd : 2 ≤ d) (hk : k ≤ n) :
    (d : ℝ) ^ ((n - k : ℝ) * (n + 3 * k + 1) / 2) ≤ (nStab n k d : ℝ) ∧
      (nStab n k d : ℝ) < (d : ℝ) ^ ((n - k : ℝ) * (n + 3 * k + 1) / 2 + 2.17) := by
  rw [nStab_real n k d hd hk, ← Real.rpow_natCast, cast_exp_nStab hk]
  exact rpow_mul_prod_zetaFactor_bounds hd hk _

/-- Asymptotic scaling bounds for `nStabSpaces n k d` with `c = 2.17`:
`d ^ ((n - k)(n + 3k + 3)/2) ≤ nStabSpaces n k d < d ^ ((n - k)(n + 3k + 3)/2 + 2.17)`. -/
theorem nStabSpaces_order_bounds (n k d : ℕ) (hd : 2 ≤ d) (hk : k ≤ n) :
    (d : ℝ) ^ ((n - k : ℝ) * (n + 3 * k + 3) / 2) ≤ (nStabSpaces n k d : ℝ) ∧
      (nStabSpaces n k d : ℝ) < (d : ℝ) ^ ((n - k : ℝ) * (n + 3 * k + 3) / 2 + 2.17) := by
  rw [nStabSpaces_real n k d hd hk, ← Real.rpow_natCast, cast_exp_nStabSpaces hk]
  exact rpow_mul_prod_zetaFactor_bounds hd hk _

/-- Asymptotic scaling bounds for `nStabStates n d` with `c = 2.17`:
`d ^ (n(n + 3)/2) ≤ nStabStates n d < d ^ (n(n + 3)/2 + 2.17)`. -/
theorem nStabStates_order_bounds (n d : ℕ) (hd : 2 ≤ d) :
    (d : ℝ) ^ ((n : ℝ) * (n + 3) / 2) ≤ (nStabStates n d : ℝ) ∧
      (nStabStates n d : ℝ) < (d : ℝ) ^ ((n : ℝ) * (n + 3) / 2 + 2.17) := by
  simpa [nStabStates_apply] using nStabSpaces_order_bounds n 0 d hd (Nat.zero_le n)

end Papers.arxiv_2209_01449
