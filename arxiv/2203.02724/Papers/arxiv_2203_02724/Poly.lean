module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuto Mitsunobu, Reiji Suda, Vorapong
   Suppakitpaisarn, "Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical
   Processors", arXiv:2203.02724, https://arxiv.org/abs/2203.02724. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characteristic Polynomials and LPT Ratios `ρ_m`

This module defines the characteristic polynomial
`P_m(x) = 2 x^m - x^{m-1} - ⋯ - x - 2` and its unique positive root `ρ_m` from
Mitsunobu–Suda–Suppakitpaisarn (`arXiv:2203.02724`, Section 2.1 and Section 4).

## Main definitions

* `Papers.arxiv_2203_02724.charPoly`: the polynomial function
  `P_m(x) = 2 x^m - ∑_{k=1}^{m-1} x^k - 2`.
* `Papers.arxiv_2203_02724.rho`: the unique positive root `ρ_m` of `charPoly m` for `m ≥ 1`.

## Main results

* `Papers.arxiv_2203_02724.existsUnique_pos_root_charPoly`: existence and uniqueness of the
  positive root of `P_m(x)` for `m ≥ 1`.
* `Papers.arxiv_2203_02724.rho_strictMono`: `ρ_m` is strictly increasing for `m ≥ 1`.
* `Papers.arxiv_2203_02724.rho_lt_three_halves`: `ρ_m < 3 / 2` for all `m ≥ 1`.
* Concrete lower bounds for `ρ_2, ρ_3, ρ_4, ρ_5` and positivity lemmas for sums of `P_i` used
  in Sections 3–5.
-/

public section

namespace Papers.arxiv_2203_02724

/-- The characteristic polynomial `P_m(x) = 2 x^m - x^{m-1} - ⋯ - x - 2` from Section 2.1 of
`arXiv:2203.02724`. -/
def charPoly (m : ℕ) (x : ℝ) : ℝ :=
  2 * x ^ m - (∑ k ∈ Finset.Ico 1 m, x ^ k) - 2

/-- Semantic formula for `charPoly m x`. -/
theorem charPoly_eq (m : ℕ) (x : ℝ) :
    charPoly m x = 2 * x ^ m - (∑ k ∈ Finset.Ico 1 m, x ^ k) - 2 := by rfl

@[simp]
theorem charPoly_one (x : ℝ) : charPoly 1 x = 2 * x - 2 := by
  simp [charPoly]

/-- Explicit formula for `P_2(x)`. -/
theorem charPoly_two (x : ℝ) : charPoly 2 x = 2 * x ^ 2 - x - 2 := by
  simp [charPoly]

/-- Explicit formula for `P_3(x)`. -/
theorem charPoly_three (x : ℝ) : charPoly 3 x = 2 * x ^ 3 - x ^ 2 - x - 2 := by
  unfold charPoly
  rw [show Finset.Ico 1 3 = {1, 2} by decide]
  simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), pow_one]
  ring

/-- Explicit formula for `P_4(x)`. -/
theorem charPoly_four (x : ℝ) : charPoly 4 x = 2 * x ^ 4 - x ^ 3 - x ^ 2 - x - 2 := by
  unfold charPoly
  rw [show Finset.Ico 1 4 = {1, 2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), pow_one]
  ring

/-- Explicit formula for `P_5(x)`. -/
theorem charPoly_five (x : ℝ) :
    charPoly 5 x = 2 * x ^ 5 - x ^ 4 - x ^ 3 - x ^ 2 - x - 2 := by
  unfold charPoly
  rw [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), pow_one]
  ring

/-- Recurrence `P_{m+1}(x) = x · P_m(x) + (x - 2)` for `m ≥ 1`. -/
theorem charPoly_succ {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    charPoly (m + 1) x = x * charPoly m x + (x - 2) := by
  unfold charPoly
  have hsum : ∑ k ∈ Finset.Ico 1 (m + 1), x ^ k =
      x * (∑ k ∈ Finset.Ico 1 m, x ^ k) + x := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      calc ∑ j ∈ Finset.Ico 1 (k + 1 + 1), x ^ j
          = (∑ j ∈ Finset.Ico 1 (k + 1), x ^ j) + x ^ (k + 1) :=
            Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1) (fun j ↦ x ^ j)
        _ = (x * (∑ j ∈ Finset.Ico 1 k, x ^ j) + x) + x ^ (k + 1) := by rw [ih]
        _ = x * ((∑ j ∈ Finset.Ico 1 k, x ^ j) + x ^ k) + x := by ring
        _ = x * (∑ j ∈ Finset.Ico 1 (k + 1), x ^ j) + x := by
            rw [← Finset.sum_Ico_succ_top hk]
  rw [hsum]
  ring

/-- `P_m(1) = 1 - m` for `m ≥ 1`. -/
theorem charPoly_at_one {m : ℕ} (hm : 1 ≤ m) : charPoly m 1 = 1 - (m : ℝ) := by
  unfold charPoly
  simp only [one_pow, mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hm, Nat.cast_one]
  ring

/-- `P_m(3/2) = 1` for every `m ≥ 1`. -/
theorem charPoly_three_halves {m : ℕ} (hm : 1 ≤ m) : charPoly m (3 / 2 : ℝ) = 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [charPoly_one]
  | succ k hk ih =>
    rw [charPoly_succ hk, ih]
    norm_num

/-- Continuity of `charPoly m`. -/
@[fun_prop]
theorem continuous_charPoly (m : ℕ) : Continuous (charPoly m) := by
  unfold charPoly
  fun_prop

/-- Dividing `charPoly m x` by `x^m` yields a strictly increasing function on `(0, ∞)`. -/
theorem charPoly_div_pow_strictMonoOn {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun x : ℝ ↦ charPoly m x / x ^ m) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := ha
  have hb_pos : 0 < b := hb
  have hexpr : ∀ x : ℝ, 0 < x →
      charPoly m x / x ^ m =
        2 - (∑ k ∈ Finset.Ico 1 m, (x ^ (m - k))⁻¹) - 2 * (x ^ m)⁻¹ := by
    intro x hx
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx.ne'
    unfold charPoly
    rw [sub_div, sub_div, mul_div_cancel_right₀ _ hxm, div_eq_mul_inv (2 : ℝ),
      Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := le_of_lt (Finset.mem_Ico.mp hk).2
    have hpow : x ^ m = x ^ k * x ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkm]
    rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero k hx.ne'), one_div]
  dsimp only
  rw [hexpr a ha_pos, hexpr b hb_pos]
  have hterm : 2 * (b ^ m)⁻¹ < 2 * (a ^ m)⁻¹ := by
    have hpow : a ^ m < b ^ m := pow_lt_pow_left₀ hab ha_pos.le (by omega)
    have hinv : (b ^ m)⁻¹ < (a ^ m)⁻¹ := inv_strictAnti₀ (pow_pos ha_pos m) hpow
    linarith
  have hsum : ∑ k ∈ Finset.Ico 1 m, (b ^ (m - k))⁻¹ ≤
      ∑ k ∈ Finset.Ico 1 m, (a ^ (m - k))⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : 0 < m - k := Nat.sub_pos_of_lt (Finset.mem_Ico.mp hk).2
    have hpow : a ^ (m - k) < b ^ (m - k) := pow_lt_pow_left₀ hab ha_pos.le hkm.ne'
    exact le_of_lt (inv_strictAnti₀ (pow_pos ha_pos (m - k)) hpow)
  linarith

/-- For every `m ≥ 1`, `charPoly m` has a unique positive real root. -/
theorem existsUnique_pos_root_charPoly {m : ℕ} (hm : 1 ≤ m) :
    ∃! x : ℝ, 0 < x ∧ charPoly m x = 0 := by
  have h1 : charPoly m 1 ≤ 0 := by
    rw [charPoly_at_one hm]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2 : (0 : ℝ) ≤ charPoly m (3 / 2) := by
    rw [charPoly_three_halves hm]
    norm_num
  have hivt := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (continuous_charPoly m).continuousOn
  obtain ⟨r, hrIcc, hr0⟩ := hivt ⟨h1, h2⟩
  have hr_pos : 0 < r := by linarith [hrIcc.1]
  refine ⟨r, ⟨hr_pos, hr0⟩, ?_⟩
  rintro y ⟨hy_pos, hy0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := charPoly_div_pow_strictMonoOn hm hy_pos hr_pos hlt
    dsimp only at hmono
    rw [hy0, hr0, zero_div, zero_div] at hmono
    exact lt_irrefl 0 hmono
  · have hmono := charPoly_div_pow_strictMonoOn hm hr_pos hy_pos hgt
    dsimp only at hmono
    rw [hy0, hr0, zero_div, zero_div] at hmono
    exact lt_irrefl 0 hmono

/-- The unique positive root `ρ_m` of `2 x^m - x^{m-1} - ⋯ - x - 2 = 0` for `m ≥ 1`
(and `1` for `m = 0`). -/
noncomputable def rho (m : ℕ) : ℝ :=
  if h : 1 ≤ m then (existsUnique_pos_root_charPoly h).exists.choose else 1

/-- Positivity of `ρ_m`. -/
theorem rho_pos (m : ℕ) : 0 < rho m := by
  unfold rho
  split_ifs with h
  · exact (existsUnique_pos_root_charPoly h).exists.choose_spec.1
  · norm_num

/-- `ρ_m` is a root of `charPoly m` for `m ≥ 1`. -/
theorem charPoly_rho {m : ℕ} (hm : 1 ≤ m) : charPoly m (rho m) = 0 := by
  unfold rho
  simp only [hm, ↓reduceDIte]
  exact (existsUnique_pos_root_charPoly hm).exists.choose_spec.2

/-- Uniqueness of the positive root `ρ_m`. -/
theorem eq_rho_of_pos_root {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x)
    (h0 : charPoly m x = 0) : x = rho m :=
  (existsUnique_pos_root_charPoly hm).unique ⟨hx, h0⟩ ⟨rho_pos m, charPoly_rho hm⟩

/-- Sign characterization: for `x > 0`, `P_m(x) ≤ 0 ↔ x ≤ ρ_m`. -/
theorem charPoly_le_zero_iff {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    charPoly m x ≤ 0 ↔ x ≤ rho m := by
  have hxm : 0 < x ^ m := pow_pos hx m
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hmono := charPoly_div_pow_strictMonoOn hm (rho_pos m) hx hgt
    dsimp only at hmono
    rw [charPoly_rho hm, zero_div] at hmono
    have hpos : 0 < charPoly m x := by
      have := mul_pos hmono hxm
      rwa [div_mul_cancel₀ _ hxm.ne'] at this
    linarith
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [charPoly_rho hm]
    · have hmono := charPoly_div_pow_strictMonoOn hm hx (rho_pos m) hlt
      dsimp only at hmono
      rw [charPoly_rho hm, zero_div] at hmono
      have hneg : charPoly m x < 0 := by
        have := mul_neg_of_neg_of_pos hmono hxm
        rwa [div_mul_cancel₀ _ hxm.ne'] at this
      linarith

/-- Strict sign characterization: for `x > 0`, `P_m(x) < 0 ↔ x < ρ_m`. -/
theorem charPoly_lt_zero_iff {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 < x) :
    charPoly m x < 0 ↔ x < rho m := by
  have hxm : 0 < x ^ m := pow_pos hx m
  constructor
  · intro hlt
    have hle := (charPoly_le_zero_iff hm hx).mp hlt.le
    rcases eq_or_lt_of_le hle with rfl | h
    · rw [charPoly_rho hm] at hlt
      exact absurd hlt (lt_irrefl 0)
    · exact h
  · intro hlt
    have hmono := charPoly_div_pow_strictMonoOn hm hx (rho_pos m) hlt
    dsimp only at hmono
    rw [charPoly_rho hm, zero_div] at hmono
    have := mul_neg_of_neg_of_pos hmono hxm
    rwa [div_mul_cancel₀ _ hxm.ne'] at this

/-- For `x > ρ_m`, `P_m(x) > 0`. -/
theorem charPoly_pos_of_rho_lt {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : rho m < x) :
    0 < charPoly m x := by
  have hx_pos : 0 < x := lt_trans (rho_pos m) hx
  by_contra hle
  push Not at hle
  exact absurd ((charPoly_le_zero_iff hm hx_pos).mp hle) (not_le.mpr hx)

/-- `ρ_1 = 1`. -/
@[simp]
theorem rho_one : rho 1 = 1 :=
  (eq_rho_of_pos_root le_rfl (by norm_num) (by norm_num [charPoly_one])).symm

/-- `1 ≤ ρ_m` for all `m ≥ 1`. -/
theorem one_le_rho {m : ℕ} (hm : 1 ≤ m) : 1 ≤ rho m := by
  rw [← charPoly_le_zero_iff hm (by norm_num : (0 : ℝ) < 1), charPoly_at_one hm]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- `1 < ρ_m` for all `m ≥ 2`. -/
theorem one_lt_rho {m : ℕ} (hm : 2 ≤ m) : 1 < rho m := by
  rw [← charPoly_lt_zero_iff (by omega) (by norm_num : (0 : ℝ) < 1),
    charPoly_at_one (by omega)]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- `ρ_m < 3/2` for all `m ≥ 1`. -/
theorem rho_lt_three_halves {m : ℕ} (hm : 1 ≤ m) : rho m < 3 / 2 := by
  by_contra hle
  push Not at hle
  have h1 : charPoly m (3 / 2) ≤ 0 :=
    (charPoly_le_zero_iff hm (by norm_num : (0 : ℝ) < 3 / 2)).mpr hle
  rw [charPoly_three_halves hm] at h1
  linarith

/-- `ρ_m < ρ_{m+1}` for all `m ≥ 1`. -/
theorem rho_lt_rho_succ {m : ℕ} (hm : 1 ≤ m) : rho m < rho (m + 1) := by
  rw [← charPoly_lt_zero_iff (by omega) (rho_pos m), charPoly_succ hm, charPoly_rho hm]
  have hlt := rho_lt_three_halves hm
  linarith

/-- `ρ_m` is strictly increasing on `{m | 1 ≤ m}` (Section 2.1 of `arXiv:2203.02724`). -/
theorem rho_strictMono {m' m : ℕ} (hm' : 1 ≤ m') (hlt : m' < m) : rho m' < rho m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
    · exact lt_trans (ih h) (rho_lt_rho_succ (by omega))
    · exact rho_lt_rho_succ hm'

/-- Monotonicity of `ρ_m` on `{m | 1 ≤ m}`. -/
theorem rho_mono {m' m : ℕ} (hm' : 1 ≤ m') (hle : m' ≤ m) : rho m' ≤ rho m := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (rho_strictMono hm' hlt).le

/-- Numerical lower bound `1.28 < ρ_2`. -/
theorem rho_two_gt : (32 : ℝ) / 25 < rho 2 := by
  rw [← charPoly_lt_zero_iff (by omega) (by norm_num), charPoly_two]
  norm_num

/-- Numerical lower bound `4/3 < ρ_3` (used in Lemma `sec42` and Theorem `thm2`). -/
theorem rho_three_gt_four_thirds : (4 : ℝ) / 3 < rho 3 := by
  rw [← charPoly_lt_zero_iff (by omega) (by norm_num), charPoly_three]
  norm_num

/-- Numerical lower bound `1.38 < ρ_3` (used in Lemma `lem13` and Theorem 3). -/
theorem rho_three_gt : (69 : ℝ) / 50 < rho 3 := by
  rw [← charPoly_lt_zero_iff (by omega) (by norm_num), charPoly_three]
  norm_num

/-- Numerical lower bound `1.43 < ρ_4` (used in Theorem 3). -/
theorem rho_four_gt : (143 : ℝ) / 100 < rho 4 := by
  rw [← charPoly_lt_zero_iff (by omega) (by norm_num), charPoly_four]
  norm_num

/-- Numerical lower bound `1.45 < ρ_5` (used in Theorem 3). -/
theorem rho_five_gt : (29 : ℝ) / 20 < rho 5 := by
  rw [← charPoly_lt_zero_iff (by omega) (by norm_num), charPoly_five]
  norm_num

/-- Any positive solution of `P_a(x) + P_b(x) ≤ 0` with `1 ≤ a, b ≤ m` satisfies `x ≤ ρ_m`
(Section 4, before Lemma `lem13`). -/
theorem le_rho_of_add_charPoly_le_zero {m a b : ℕ} {x : ℝ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (hle : charPoly a x + charPoly b x ≤ 0) : x ≤ rho m := by
  by_contra hgt
  push Not at hgt
  have ha : 0 < charPoly a x :=
    charPoly_pos_of_rho_lt ha1 (lt_of_le_of_lt (rho_mono ha1 ham) hgt)
  have hb : 0 < charPoly b x :=
    charPoly_pos_of_rho_lt hb1 (lt_of_le_of_lt (rho_mono hb1 hbm) hgt)
  linarith

/-- Any solution of `P_a(x) + P_b(x) + 3 - 2x ≤ 0` with `1 ≤ a, b ≤ m` and `x < 3/2`
satisfies `x ≤ ρ_m` (Section 4, before Lemma `lem13`). -/
theorem le_rho_of_add_charPoly_add_linear_le_zero {m a b : ℕ} {x : ℝ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (hx_lt : x < 3 / 2)
    (hle : charPoly a x + charPoly b x + (3 - 2 * x) ≤ 0) : x ≤ rho m := by
  by_contra hgt
  push Not at hgt
  have ha : 0 < charPoly a x :=
    charPoly_pos_of_rho_lt ha1 (lt_of_le_of_lt (rho_mono ha1 ham) hgt)
  have hb : 0 < charPoly b x :=
    charPoly_pos_of_rho_lt hb1 (lt_of_le_of_lt (rho_mono hb1 hbm) hgt)
  linarith

/-- Any solution of `P_a(x) + (3x - 4) / (2x - 2) ≤ 0` with `1 ≤ a ≤ m` and `4/3 < x`
satisfies `x ≤ ρ_m` (used in Theorem `thm2`, Case 3). -/
theorem le_rho_of_charPoly_add_frac_le_zero {m a : ℕ} {x : ℝ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hx : 4 / 3 < x)
    (hle : charPoly a x + (3 * x - 4) / (2 * x - 2) ≤ 0) : x ≤ rho m := by
  by_contra hgt
  push Not at hgt
  have ha : 0 < charPoly a x :=
    charPoly_pos_of_rho_lt ha1 (lt_of_le_of_lt (rho_mono ha1 ham) hgt)
  have hfrac : 0 < (3 * x - 4) / (2 * x - 2) := div_pos (by linarith) (by linarith)
  linarith

end Papers.arxiv_2203_02724
