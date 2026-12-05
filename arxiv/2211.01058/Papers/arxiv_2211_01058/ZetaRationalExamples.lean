module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Brier, David Naccache, Ofer
   Yifrach-Stav, "A Note on the Ramanujan Machine", arXiv:2211.01058,
   https://arxiv.org/abs/2211.01058. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_01058.Preamble
public import Papers.arxiv_2211_01058.SeriesEngine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational, Riemann Zeta, Logarithm, and Digamma Continued-Fraction Identities

This module formalizes all 23 pure rational, Riemann zeta, logarithm, and rational-shift digamma
continued-fraction identities from Section 3 of Brier, Naccache, and Yifrach-Stav, *A Note on the
Ramanujan Machine* (`arXiv:2211.01058v1`), together with the odd-denominator quartic example
`f(v) = v⁴`, `g(v) = 2v + 1` of Section 2 (`thm:pythagoras`) and its sign separation from the
header expression `ζ(4) + 4ζ(3) - 8`, under standard Lean axioms.

For each of the 23 generator pairs `(f, g)` and closed-form constants `L`, we establish:
1. the infinite-series evaluation `HasSum (ramanujanTerm f g) L`,
2. the strict sign of `L` (`0 < L` or `L < 0`),
3. the series limit identity `ramanujanLimit f g = L`,
4. convergence of the reciprocal convergents `(ramanujanRealGCF f g).dens n / nums n` to `L`, and
5. convergence of `(ramanujanRealGCF f g).convs` to `L⁻¹` (plus `ramanujanPreambleGCF` convergence
   for `(v⁴, 2v + 1)` where `g(0) = 1`).

## Main declarations

* **Quartic odd-denominator identity and sign separation**: `realZeta_three_le_five_fourths`,
  `hasSum_v4_two_v_add_one`, `cf_v4_two_v_add_one`, `tendsto_preambleGCF_v4_two_v_add_one`,
  `realZeta_four_add_four_mul_realZeta_three_sub_eight_lt_zero`,
  `realZeta_four_add_four_mul_realZeta_three_sub_eight_ne_v4_limit`.
* **Pure zeta and rational identities**: `hasSum_v3_v_add_one`, `cf_v3_v_add_one`,
  `hasSum_v7_v_add_one`, `cf_v7_v_add_one`, `hasSum_v4_div_v_add_two_v_add_three`,
  `cf_v4_div_v_add_two_v_add_three`, `hasSum_v5_mul_v_add_one_v_add_one`,
  `cf_v5_mul_v_add_one_v_add_one`, `hasSum_v6_div_v_add_two_rat`, `cf_v6_div_v_add_two_rat`,
  `hasSum_v4_mul_v_add_one_div_v_add_two_rat`, `cf_v4_mul_v_add_one_div_v_add_two_rat`,
  `hasSum_v2_v_add_one`, `cf_v2_v_add_one`.
* **Logarithm, radical, and rational-shift digamma identities**:
  `hasSum_v_mul_three_v2_add_v_v_add_one`, `cf_v_mul_three_v2_add_v_v_add_one`,
  `hasSum_v_mul_three_v2_add_two_v_v_add_one`, `cf_v_mul_three_v2_add_two_v_v_add_one`,
  `hasSum_v_mul_three_v2_add_four_v_v_add_one`, `cf_v_mul_three_v2_add_four_v_v_add_one`,
  `hasSum_v_mul_four_v2_add_three_v_v_add_one`, `cf_v_mul_four_v2_add_three_v_v_add_one`,
  `hasSum_v_mul_four_v2_add_three_v_v_add_two`, `cf_v_mul_four_v2_add_three_v_v_add_two`,
  `hasSum_v_mul_two_v_add_one_v_add_one`, `cf_v_mul_two_v_add_one_v_add_one`,
  `hasSum_v_mul_three_v_add_one_v_add_one`, `cf_v_mul_three_v_add_one_v_add_one`,
  `hasSum_v5_four_mul_v2_add_v_add_one`, `cf_v5_four_mul_v2_add_v_add_one`.
* **Tenth-power `(v + 2)¹⁰` landscape identities**:
  `hasSum_neg_three_v_sub_two_mul_v_pow10`, `cf_neg_three_v_sub_two_mul_v_pow10`,
  `hasSum_neg_two_v_sub_two_mul_v_pow10`, `cf_neg_two_v_sub_two_mul_v_pow10`,
  `hasSum_neg_v_sub_three_mul_v_pow10`, `cf_neg_v_sub_three_mul_v_pow10`,
  `hasSum_v_mul_three_v_sub_two_pow10`, `cf_v_mul_three_v_sub_two_pow10`,
  `hasSum_three_v2_pow10`, `cf_three_v2_pow10`,
  `hasSum_v_mul_three_v_add_one_pow10`, `cf_v_mul_three_v_add_one_pow10`,
  `hasSum_neg_two_v_pow10`, `cf_neg_two_v_pow10`.

## Source correspondence

* Section 2, Example 2.1 (`thm:pythagoras`, `main.tex` lines 241–249) and Section 3, identity 1
  (`main.tex` line 351): `hasSum_v4_two_v_add_one`, `cf_v4_two_v_add_one`,
  `tendsto_preambleGCF_v4_two_v_add_one`, `realZeta_three_le_five_fourths`,
  `realZeta_four_add_four_mul_realZeta_three_sub_eight_lt_zero`,
  `realZeta_four_add_four_mul_realZeta_three_sub_eight_ne_v4_limit`.
* Section 3, pure zeta and rational identities (`main.tex` lines 353–363 and 387):
  `hasSum_v3_v_add_one` (line 353), `hasSum_v7_v_add_one` (line 355),
  `hasSum_v4_div_v_add_two_v_add_three` (line 357), `hasSum_v5_mul_v_add_one_v_add_one` (line 359),
  `hasSum_v6_div_v_add_two_rat` (line 361), `hasSum_v4_mul_v_add_one_div_v_add_two_rat` (line 363),
  `hasSum_v2_v_add_one` (line 387), and corresponding `cf_*` theorems.
* Section 3, logarithm and rational-shift digamma identities (`main.tex` lines 375–383, 389–391,
  and 405): `hasSum_v_mul_three_v2_add_v_v_add_one` (line 375),
  `hasSum_v_mul_three_v2_add_two_v_v_add_one` (line 377),
  `hasSum_v_mul_three_v2_add_four_v_v_add_one` (line 379),
  `hasSum_v_mul_four_v2_add_three_v_v_add_one` (line 381),
  `hasSum_v_mul_four_v2_add_three_v_v_add_two` (line 383),
  `hasSum_v_mul_two_v_add_one_v_add_one` (line 389),
  `hasSum_v_mul_three_v_add_one_v_add_one` (line 391),
  `hasSum_v5_four_mul_v2_add_v_add_one` (line 405), and corresponding `cf_*` theorems.
* Section 3, landscape `(v + 2)¹⁰` identities (`main.tex` lines 439–458):
  `hasSum_neg_three_v_sub_two_mul_v_pow10` (line 439),
  `hasSum_neg_two_v_sub_two_mul_v_pow10` (line 441),
  `hasSum_neg_v_sub_three_mul_v_pow10` (line 443),
  `hasSum_v_mul_three_v_sub_two_pow10` (lines 446–450),
  `hasSum_three_v2_pow10` (line 452),
  `hasSum_v_mul_three_v_add_one_pow10` (lines 454–456),
  `hasSum_neg_two_v_pow10` (line 458), and corresponding `cf_*` theorems.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2211_01058

/-! ### Private Convergence, Logarithm, Digamma, and Partial-Fraction Helpers -/

private theorem bridge_of_hasSum_pos {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, 0 < f ((n : ℝ) + 1)) (hg : ∀ n : ℕ, 0 < g n)
    (hS : HasSum (ramanujanTerm f g) L) :
    ramanujanLimit f g = L ∧ 0 < ramanujanLimit f g ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have hterm_pos : ∀ n : ℕ, 0 < ramanujanTerm f g n := fun n ↦ by
    rw [ramanujanTerm_def]
    have hg0 : 0 < g 0 := by simpa using hg 0
    have hgn : 0 < g n := hg n
    have hgn1 : 0 < g ((n : ℝ) + 1) := by simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
    have hfn1 : 0 < f ((n : ℝ) + 1) := hf n
    positivity
  have hle : ∑ i ∈ Finset.range 1, ramanujanTerm f g i ≤ ∑' i : ℕ, ramanujanTerm f g i :=
    hS.summable.sum_le_tsum (Finset.range 1) fun i _ ↦ (hterm_pos i).le
  rw [Finset.sum_range_one, hS.tsum_eq] at hle
  have hLpos : 0 < L := lt_of_lt_of_le (hterm_pos 0) hle
  obtain ⟨hlim, htend, hconv⟩ :=
    hasSum_ramanujanTerm_bridge hf0 (fun n ↦ (hf n).ne') (fun n ↦ (hg n).ne') hS
  exact ⟨hlim, hlim.symm ▸ hLpos, htend, hconv hLpos.ne'⟩

private theorem bridge_of_hasSum_neg {f g : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 0)
    (hf : ∀ n : ℕ, f ((n : ℝ) + 1) < 0) (hg : ∀ n : ℕ, 0 < g n)
    (hS : HasSum (ramanujanTerm f g) L) :
    ramanujanLimit f g = L ∧ ramanujanLimit f g < 0 ∧
      Tendsto (fun n : ℕ ↦ (ramanujanRealGCF f g).dens n / (ramanujanRealGCF f g).nums n)
        atTop (nhds L) ∧
      Tendsto (ramanujanRealGCF f g).convs atTop (nhds L⁻¹) := by
  have hterm_pos : ∀ n : ℕ, 0 < -ramanujanTerm f g n := fun n ↦ by
    rw [ramanujanTerm_def]
    have hg0 : 0 < g 0 := by simpa using hg 0
    have hgn : 0 < g n := hg n
    have hgn1 : 0 < g ((n : ℝ) + 1) := by simpa [Nat.cast_add, Nat.cast_one] using hg (n + 1)
    have hden_neg : f ((n : ℝ) + 1) * g n * g ((n : ℝ) + 1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hf n) hgn) hgn1
    exact neg_pos.mpr (div_neg_of_pos_of_neg (sq_pos_of_pos hg0) hden_neg)
  have hSneg : HasSum (fun n : ℕ ↦ -ramanujanTerm f g n) (-L) := hS.neg
  have hle : ∑ i ∈ Finset.range 1, -ramanujanTerm f g i ≤ ∑' i : ℕ, -ramanujanTerm f g i :=
    hSneg.summable.sum_le_tsum (Finset.range 1) fun i _ ↦ (hterm_pos i).le
  rw [Finset.sum_range_one, hSneg.tsum_eq] at hle
  have hLneg : L < 0 := by linarith [hterm_pos 0]
  obtain ⟨hlim, htend, hconv⟩ :=
    hasSum_ramanujanTerm_bridge hf0 (fun n ↦ (hf n).ne) (fun n ↦ (hg n).ne') hS
  exact ⟨hlim, hlim.symm ▸ hLneg, htend, hconv hLneg.ne⟩

private lemma real_digamma_one : Real.digamma 1 = -Real.eulerMascheroniConstant := by
  simpa using real_digamma_nat_add_one 0

private lemma real_digamma_two : Real.digamma 2 = 1 - Real.eulerMascheroniConstant := by
  have h := real_digamma_nat_add_one 1
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, harmonic_succ, harmonic_zero] at h
  push_cast at h
  linarith

private lemma real_digamma_three : Real.digamma 3 = 3 / 2 - Real.eulerMascheroniConstant := by
  have h := real_digamma_nat_add_one 2
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, harmonic_succ, harmonic_succ, harmonic_zero] at h
  push_cast at h
  linarith

private lemma real_digamma_four : Real.digamma 4 = 11 / 6 - Real.eulerMascheroniConstant := by
  have h := real_digamma_nat_add_one 3
  rw [show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, harmonic_succ, harmonic_succ, harmonic_succ,
    harmonic_zero] at h
  push_cast at h
  linarith

private lemma pi_div_two_mul_sqrt_three :
    Real.pi / (2 * Real.sqrt 3) = Real.pi * Real.sqrt 3 / 6 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination -2 * Real.pi * hsq

private lemma log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring

private lemma log_six : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private lemma log_eight : Real.log 8 = 3 * Real.log 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring

private lemma log_243 : Real.log 243 = 5 * Real.log 3 := by
  rw [show (243 : ℝ) = 3 ^ (5 : ℕ) by norm_num, Real.log_pow]; ring

private lemma log_256 : Real.log 256 = 8 * Real.log 2 := by
  rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]; ring

private lemma log_inv_3486784401_rpow_three :
    Real.log (1 / (3486784401 * (3 : ℝ) ^ ((1 : ℝ) / 4))) = -81 / 4 * Real.log 3 := by
  have h3pow : (3486784401 : ℝ) = (3 : ℝ) ^ (20 : ℕ) := by norm_num
  have hrpos : 0 < (3 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hrpos.ne', h3pow, Real.log_pow,
    Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  ring

private lemma hasSum_two_linear_poles {c₁ a₁ b₁ c₂ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hc : c₁ / a₁ + c₂ / a₂ = 0) :
    HasSum (fun n : ℕ ↦ c₁ / (a₁ * (n : ℝ) + b₁) + c₂ / (a₂ * (n : ℝ) + b₂))
      (-(c₁ / a₁ * Real.digamma (b₁ / a₁) + c₂ / a₂ * Real.digamma (b₂ / a₂))) := by
  have hs1 : ∀ m : ℕ, b₁ / a₁ ≠ -(m : ℝ) := fun m ↦ by
    linarith [div_pos hb₁ ha₁, Nat.cast_nonneg (α := ℝ) m]
  have hs2 : ∀ m : ℕ, b₂ / a₂ ≠ -(m : ℝ) := fun m ↦ by
    linarith [div_pos hb₂ ha₂, Nat.cast_nonneg (α := ℝ) m]
  have ha1' : a₁ ≠ 0 := ha₁.ne'
  have ha2' : a₂ ≠ 0 := ha₂.ne'
  have hc2 : c₂ = -(c₁ / a₁) * a₂ := by
    have hneg : c₂ / a₂ = -(c₁ / a₁) := eq_neg_of_add_eq_zero_right hc
    calc c₂ = c₂ / a₂ * a₂ := (div_mul_cancel₀ c₂ ha2').symm
      _ = -(c₁ / a₁) * a₂ := by rw [hneg]
  convert (hasSum_inv_add_sub_inv_add hs1 hs2).mul_left (c₁ / a₁) using 1
  · ext n; rw [hc2]; field_simp [ha1', ha2']; ring
  · rw [hc2, mul_div_cancel_right₀ _ ha2']; ring

private lemma hasSum_three_linear_poles {c₁ a₁ b₁ c₂ a₂ b₂ c₃ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 < a₃) (hb₃ : 0 < b₃) (hc : c₁ / a₁ + c₂ / a₂ + c₃ / a₃ = 0) :
    HasSum (fun n : ℕ ↦ c₁ / (a₁ * (n : ℝ) + b₁) + c₂ / (a₂ * (n : ℝ) + b₂) +
        c₃ / (a₃ * (n : ℝ) + b₃))
      (-(c₁ / a₁ * Real.digamma (b₁ / a₁) + c₂ / a₂ * Real.digamma (b₂ / a₂) +
        c₃ / a₃ * Real.digamma (b₃ / a₃))) := by
  have h1 := hasSum_two_linear_poles ha₁ hb₁ zero_lt_one zero_lt_one
    (c₁ := c₁) (c₂ := -(c₁ / a₁)) (by ring)
  have h2 := hasSum_two_linear_poles ha₂ hb₂ zero_lt_one zero_lt_one
    (c₁ := c₂) (c₂ := -(c₂ / a₂)) (by ring)
  have h3 := hasSum_two_linear_poles ha₃ hb₃ zero_lt_one zero_lt_one
    (c₁ := c₃) (c₂ := -(c₃ / a₃)) (by ring)
  convert (h1.add h2).add h3 using 1
  · ext n; linear_combination (1 / (1 * (n : ℝ) + 1)) * hc
  · simp only [div_one]; linear_combination -Real.digamma 1 * hc

private lemma hasSum_four_linear_poles {c₁ a₁ b₁ c₂ a₂ b₂ c₃ a₃ b₃ c₄ a₄ b₄ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 < a₃) (hb₃ : 0 < b₃) (ha₄ : 0 < a₄) (hb₄ : 0 < b₄)
    (hc : c₁ / a₁ + c₂ / a₂ + c₃ / a₃ + c₄ / a₄ = 0) :
    HasSum (fun n : ℕ ↦ c₁ / (a₁ * (n : ℝ) + b₁) + c₂ / (a₂ * (n : ℝ) + b₂) +
        c₃ / (a₃ * (n : ℝ) + b₃) + c₄ / (a₄ * (n : ℝ) + b₄))
      (-(c₁ / a₁ * Real.digamma (b₁ / a₁) + c₂ / a₂ * Real.digamma (b₂ / a₂) +
        c₃ / a₃ * Real.digamma (b₃ / a₃) + c₄ / a₄ * Real.digamma (b₄ / a₄))) := by
  have h1 := hasSum_two_linear_poles ha₁ hb₁ zero_lt_one zero_lt_one
    (c₁ := c₁) (c₂ := -(c₁ / a₁)) (by ring)
  have h2 := hasSum_two_linear_poles ha₂ hb₂ zero_lt_one zero_lt_one
    (c₁ := c₂) (c₂ := -(c₂ / a₂)) (by ring)
  have h3 := hasSum_two_linear_poles ha₃ hb₃ zero_lt_one zero_lt_one
    (c₁ := c₃) (c₂ := -(c₃ / a₃)) (by ring)
  have h4 := hasSum_two_linear_poles ha₄ hb₄ zero_lt_one zero_lt_one
    (c₁ := c₄) (c₂ := -(c₄ / a₄)) (by ring)
  convert ((h1.add h2).add h3).add h4 using 1
  · ext n; linear_combination (1 / (1 * (n : ℝ) + 1)) * hc
  · simp only [div_one]; linear_combination -Real.digamma 1 * hc

private lemma hasSum_two_poles_zeta8
    {c₁ a₁ b₁ c₂ a₂ b₂ d₂ d₃ d₄ d₅ d₆ d₇ d₈ e₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hc : c₁ / a₁ + c₂ / a₂ = 0) :
    HasSum (fun n : ℕ ↦
        (c₁ / (a₁ * (n : ℝ) + b₁) + c₂ / (a₂ * (n : ℝ) + b₂)) +
        d₂ / ((n : ℝ) + 1) ^ 2 + d₃ / ((n : ℝ) + 1) ^ 3 + d₄ / ((n : ℝ) + 1) ^ 4 +
        d₅ / ((n : ℝ) + 1) ^ 5 + d₆ / ((n : ℝ) + 1) ^ 6 + d₇ / ((n : ℝ) + 1) ^ 7 +
        d₈ / ((n : ℝ) + 1) ^ 8 + e₂ / ((n : ℝ) + 2) ^ 2)
      (-(c₁ / a₁ * Real.digamma (b₁ / a₁) + c₂ / a₂ * Real.digamma (b₂ / a₂)) +
        d₂ * (Real.pi ^ 2 / 6) + d₃ * realZeta 3 + d₄ * (Real.pi ^ 4 / 90) +
        d₅ * realZeta 5 + d₆ * (Real.pi ^ 6 / 945) + d₇ * realZeta 7 +
        d₈ * (Real.pi ^ 8 / 9450) + e₂ * (Real.pi ^ 2 / 6 - 1)) := by
  have hp := hasSum_two_linear_poles ha₁ hb₁ ha₂ hb₂ hc
  have hz2 := (hasSum_realZeta (k := 2) (by decide)).mul_left d₂
  have hz3 := (hasSum_realZeta (k := 3) (by decide)).mul_left d₃
  have hz4 := (hasSum_realZeta (k := 4) (by decide)).mul_left d₄
  have hz5 := (hasSum_realZeta (k := 5) (by decide)).mul_left d₅
  have hz6 := (hasSum_realZeta (k := 6) (by decide)).mul_left d₆
  have hz7 := (hasSum_realZeta (k := 7) (by decide)).mul_left d₇
  have hz8 := (hasSum_realZeta (k := 8) (by decide)).mul_left d₈
  have he2 := (hasSum_inv_nat_add_two_pow (k := 2) (by decide)).mul_left e₂
  rw [realZeta_two] at hz2 he2
  rw [realZeta_four] at hz4
  rw [realZeta_six] at hz6
  rw [realZeta_eight] at hz8
  convert (((((((hp.add hz2).add hz3).add hz4).add hz5).add hz6).add hz7).add hz8).add he2 using 1
  ext n; ring

private lemma hasSum_three_poles_zeta3 {c₁ c₂ c₃ a b d₂ d₃ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : c₁ + c₂ + c₃ / a = 0) :
    HasSum (fun n : ℕ ↦
        (c₁ / ((n : ℝ) + 1) + c₂ / ((n : ℝ) + 2) + c₃ / (a * (n : ℝ) + b)) +
        d₂ / ((n : ℝ) + 1) ^ 2 + d₃ / ((n : ℝ) + 1) ^ 3)
      (-(c₁ * Real.digamma 1 + c₂ * Real.digamma 2 + c₃ / a * Real.digamma (b / a)) +
        d₂ * (Real.pi ^ 2 / 6) + d₃ * realZeta 3) := by
  have hp := hasSum_three_linear_poles (a₁ := 1) (b₁ := 1) (a₂ := 1) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hb (by simpa using hc)
  have hz2 := (hasSum_realZeta (k := 2) (by decide)).mul_left d₂
  have hz3 := (hasSum_realZeta (k := 3) (by decide)).mul_left d₃
  rw [realZeta_two] at hz2
  convert (hp.add hz2).add hz3 using 1
  · ext n; ring
  · simp only [div_one]

/-! #### Tenth-Power Partial-Fraction Engine for `(v + 2)¹⁰` Identities -/

private lemma inv_pow10_mul_pow10 {u : ℝ} (hu0 : u ≠ 0) (hu1 : u + 1 ≠ 0) :
    1 / (u ^ 10 * (u + 1) ^ 10) =
      -48620 / u + 24310 / u ^ 2 - 11440 / u ^ 3 + 5005 / u ^ 4 - 2002 / u ^ 5 +
        715 / u ^ 6 - 220 / u ^ 7 + 55 / u ^ 8 - 10 / u ^ 9 + 1 / u ^ 10 +
      48620 / (u + 1) + 24310 / (u + 1) ^ 2 + 11440 / (u + 1) ^ 3 + 5005 / (u + 1) ^ 4 +
        2002 / (u + 1) ^ 5 + 715 / (u + 1) ^ 6 + 220 / (u + 1) ^ 7 + 55 / (u + 1) ^ 8 +
        10 / (u + 1) ^ 9 + 1 / (u + 1) ^ 10 := by
  field_simp
  ring

private noncomputable def shiftTwoVal (a b : ℝ) : ℕ → ℝ
  | 0 => 1 / (b - 2 * a) * (Real.digamma (b / a) - Real.digamma 2)
  | k + 1 => (-a / (b - 2 * a)) * shiftTwoVal a b k + 1 / (b - 2 * a) * (realZeta (k + 2) - 1)

private noncomputable def shiftThreeVal (a b : ℝ) : ℕ → ℝ
  | 0 => 1 / (b - 3 * a) * (Real.digamma (b / a) - Real.digamma 3)
  | k + 1 =>
      (-a / (b - 3 * a)) * shiftThreeVal a b k +
        1 / (b - 3 * a) * (realZeta (k + 2) - 1 - 1 / (2 : ℝ) ^ (k + 2))

private lemma hasSum_lin_inv_nat_add_two_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : b - 2 * a ≠ 0) (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / ((a * (n : ℝ) + b) * ((n : ℝ) + 2) ^ (k + 1)))
      (shiftTwoVal a b k) := by
  induction k with
  | zero =>
    have hs1 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs2 : ∀ m : ℕ, b / a ≠ -(m : ℝ) := fun m ↦ by
      linarith [div_pos hb ha, Nat.cast_nonneg (α := ℝ) m]
    refine ((hasSum_inv_add_sub_inv_add hs1 hs2).mul_left (1 / (b - 2 * a))).congr_fun fun n ↦ ?_
    apply mul_left_cancel₀ hd
    have ha0 : a ≠ 0 := ha.ne'
    rw [← mul_assoc, mul_div_cancel₀ _ hd, one_mul, pow_one]
    field_simp [ha0]
    ring
  | succ k ih =>
    have hstep := (ih.mul_left (-a / (b - 2 * a))).add
      ((hasSum_inv_nat_add_two_pow (k := k + 2) (by omega)).mul_left (1 / (b - 2 * a)))
    refine hstep.congr_fun fun n ↦ ?_
    apply mul_left_cancel₀ hd
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd, one_mul,
      pow_succ ((n : ℝ) + 2) (k + 1)]
    field_simp
    ring

private lemma hasSum_lin_inv_nat_add_three_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : b - 3 * a ≠ 0) (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / ((a * (n : ℝ) + b) * ((n : ℝ) + 3) ^ (k + 1)))
      (shiftThreeVal a b k) := by
  induction k with
  | zero =>
    have hs1 : ∀ m : ℕ, (3 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs2 : ∀ m : ℕ, b / a ≠ -(m : ℝ) := fun m ↦ by
      linarith [div_pos hb ha, Nat.cast_nonneg (α := ℝ) m]
    refine ((hasSum_inv_add_sub_inv_add hs1 hs2).mul_left (1 / (b - 3 * a))).congr_fun fun n ↦ ?_
    apply mul_left_cancel₀ hd
    have ha0 : a ≠ 0 := ha.ne'
    rw [← mul_assoc, mul_div_cancel₀ _ hd, one_mul, pow_one]
    field_simp [ha0]
    ring
  | succ k ih =>
    have hstep := (ih.mul_left (-a / (b - 3 * a))).add
      ((hasSum_inv_nat_add_three_pow (k := k + 2) (by omega)).mul_left (1 / (b - 3 * a)))
    refine hstep.congr_fun fun n ↦ ?_
    apply mul_left_cancel₀ hd
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd, one_mul,
      pow_succ ((n : ℝ) + 3) (k + 1)]
    field_simp
    ring

private def pow10CoeffA : ℕ → ℝ
  | 0 => -48620 | 1 => 24310 | 2 => -11440 | 3 => 5005 | 4 => -2002
  | 5 => 715 | 6 => -220 | 7 => 55 | 8 => -10 | 9 => 1 | _ => 0

private def pow10CoeffB : ℕ → ℝ
  | 0 => 48620 | 1 => 24310 | 2 => 11440 | 3 => 5005 | 4 => 2002
  | 5 => 715 | 6 => 220 | 7 => 55 | 8 => 10 | 9 => 1 | _ => 0

private noncomputable def linPow10Val (a b : ℝ) : ℝ :=
  -48620 * shiftTwoVal a b 0 + 24310 * shiftTwoVal a b 1 - 11440 * shiftTwoVal a b 2 +
    5005 * shiftTwoVal a b 3 - 2002 * shiftTwoVal a b 4 + 715 * shiftTwoVal a b 5 -
    220 * shiftTwoVal a b 6 + 55 * shiftTwoVal a b 7 - 10 * shiftTwoVal a b 8 +
    shiftTwoVal a b 9 +
    48620 * shiftThreeVal a b 0 + 24310 * shiftThreeVal a b 1 + 11440 * shiftThreeVal a b 2 +
    5005 * shiftThreeVal a b 3 + 2002 * shiftThreeVal a b 4 + 715 * shiftThreeVal a b 5 +
    220 * shiftThreeVal a b 6 + 55 * shiftThreeVal a b 7 + 10 * shiftThreeVal a b 8 +
    shiftThreeVal a b 9

private lemma hasSum_lin_inv_pow10_pow10 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd2 : b - 2 * a ≠ 0) (hd3 : b - 3 * a ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / ((a * (n : ℝ) + b) * ((n : ℝ) + 2) ^ 10 * ((n : ℝ) + 3) ^ 10))
      (linPow10Val a b) := by
  have hu : HasSum (fun n : ℕ ↦ ∑ i ∈ Finset.range 10,
      pow10CoeffA i * (1 / ((a * (n : ℝ) + b) * ((n : ℝ) + 2) ^ (i + 1))))
      (∑ i ∈ Finset.range 10, pow10CoeffA i * shiftTwoVal a b i) :=
    hasSum_sum fun i _ ↦ (hasSum_lin_inv_nat_add_two_pow ha hb hd2 i).mul_left (pow10CoeffA i)
  have hv : HasSum (fun n : ℕ ↦ ∑ i ∈ Finset.range 10,
      pow10CoeffB i * (1 / ((a * (n : ℝ) + b) * ((n : ℝ) + 3) ^ (i + 1))))
      (∑ i ∈ Finset.range 10, pow10CoeffB i * shiftThreeVal a b i) :=
    hasSum_sum fun i _ ↦ (hasSum_lin_inv_nat_add_three_pow ha hb hd3 i).mul_left (pow10CoeffB i)
  convert hu.add hv using 1
  · ext n
    have hpf := inv_pow10_mul_pow10 (u := (n : ℝ) + 2) (by positivity) (by positivity)
    rw [show ((n : ℝ) + 2) + 1 = (n : ℝ) + 3 by ring] at hpf
    have hsplit : 1 / ((a * (n : ℝ) + b) * ((n : ℝ) + 2) ^ 10 * ((n : ℝ) + 3) ^ 10) =
        1 / (a * (n : ℝ) + b) * (1 / (((n : ℝ) + 2) ^ 10 * ((n : ℝ) + 3) ^ 10)) := by field_simp
    rw [hsplit, hpf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow10CoeffA, pow10CoeffB,
      div_eq_mul_inv, mul_inv]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow10CoeffA, pow10CoeffB,
      linPow10Val]
    ring

private noncomputable def pow11Pow10Val : ℝ :=
  -48620 * (realZeta 2 - 1) + 24310 * (realZeta 3 - 1) - 11440 * (realZeta 4 - 1) +
    5005 * (realZeta 5 - 1) - 2002 * (realZeta 6 - 1) + 715 * (realZeta 7 - 1) -
    220 * (realZeta 8 - 1) + 55 * (realZeta 9 - 1) - 10 * (realZeta 10 - 1) +
    (realZeta 11 - 1) +
    48620 * shiftThreeVal 1 2 0 + 24310 * shiftThreeVal 1 2 1 + 11440 * shiftThreeVal 1 2 2 +
    5005 * shiftThreeVal 1 2 3 + 2002 * shiftThreeVal 1 2 4 + 715 * shiftThreeVal 1 2 5 +
    220 * shiftThreeVal 1 2 6 + 55 * shiftThreeVal 1 2 7 + 10 * shiftThreeVal 1 2 8 +
    shiftThreeVal 1 2 9

private lemma hasSum_inv_pow11_pow10 :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 2) ^ 11 * ((n : ℝ) + 3) ^ 10)) pow11Pow10Val := by
  have hu : HasSum (fun n : ℕ ↦ ∑ i ∈ Finset.range 10,
      pow10CoeffA i * (1 / ((n : ℝ) + 2) ^ (i + 2)))
      (∑ i ∈ Finset.range 10, pow10CoeffA i * (realZeta (i + 2) - 1)) :=
    hasSum_sum fun i _ ↦
      (hasSum_inv_nat_add_two_pow (k := i + 2) (by omega)).mul_left (pow10CoeffA i)
  have hd3 : (2 : ℝ) - 3 * 1 ≠ 0 := by norm_num
  have hv : HasSum (fun n : ℕ ↦ ∑ i ∈ Finset.range 10,
      pow10CoeffB i * (1 / ((1 * (n : ℝ) + 2) * ((n : ℝ) + 3) ^ (i + 1))))
      (∑ i ∈ Finset.range 10, pow10CoeffB i * shiftThreeVal 1 2 i) :=
    hasSum_sum fun i _ ↦ (hasSum_lin_inv_nat_add_three_pow
      (by norm_num) (by norm_num) hd3 i).mul_left (pow10CoeffB i)
  convert hu.add hv using 1
  · ext n
    have hpf := inv_pow10_mul_pow10 (u := (n : ℝ) + 2) (by positivity) (by positivity)
    rw [show ((n : ℝ) + 2) + 1 = (n : ℝ) + 3 by ring] at hpf
    have hsplit : 1 / (((n : ℝ) + 2) ^ 11 * ((n : ℝ) + 3) ^ 10) =
        1 / ((n : ℝ) + 2) * (1 / (((n : ℝ) + 2) ^ 10 * ((n : ℝ) + 3) ^ 10)) := by field_simp
    rw [hsplit, hpf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow10CoeffA, pow10CoeffB,
      one_mul, div_eq_mul_inv, mul_inv, ← inv_pow]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow10CoeffA, pow10CoeffB,
      pow11Pow10Val]
    ring

private noncomputable def sqShiftTwoVal : ℕ → ℝ
  | 0 => realZeta 2 + (Real.digamma 1 - Real.digamma 2)
  | k + 1 => sqShiftTwoVal k - shiftTwoVal 1 1 (k + 1)

private noncomputable def sqShiftThreeVal : ℕ → ℝ
  | 0 => 1 / 2 * realZeta 2 + 1 / 4 * (Real.digamma 1 - Real.digamma 3)
  | k + 1 => 1 / 2 * sqShiftThreeVal k - 1 / 2 * shiftThreeVal 1 1 (k + 1)

private lemma hasSum_sq_inv_nat_add_two_pow (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ (k + 1)))
      (sqShiftTwoVal k) := by
  induction k with
  | zero =>
    have hs2 : ∀ m : ℕ, (2 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    refine ((hasSum_realZeta (k := 2) (by decide)).add
      (hasSum_inv_add_sub_inv_add hs2 hs1)).congr_fun fun n ↦ ?_
    field_simp; ring
  | succ k ih =>
    have hlin := hasSum_lin_inv_nat_add_two_pow (a := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (k + 1)
    refine (ih.sub hlin).congr_fun fun n ↦ ?_
    rw [pow_succ ((n : ℝ) + 2) (k + 1)]
    field_simp; ring

private lemma hasSum_sq_inv_nat_add_three_pow (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ (k + 1)))
      (sqShiftThreeVal k) := by
  induction k with
  | zero =>
    have hs3 : ∀ m : ℕ, (3 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hs1 : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    refine (((hasSum_realZeta (k := 2) (by decide)).mul_left (1 / 2)).add
      ((hasSum_inv_add_sub_inv_add hs3 hs1).mul_left (1 / 4))).congr_fun fun n ↦ ?_
    field_simp; ring
  | succ k ih =>
    have hlin := hasSum_lin_inv_nat_add_three_pow (a := 1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num) (k + 1)
    refine ((ih.mul_left (1 / 2)).sub (hlin.mul_left (1 / 2))).congr_fun fun n ↦ ?_
    rw [pow_succ ((n : ℝ) + 3) (k + 1)]
    field_simp; ring

private noncomputable def sqPow10Val : ℝ :=
  -48620 * sqShiftTwoVal 0 + 24310 * sqShiftTwoVal 1 - 11440 * sqShiftTwoVal 2 +
    5005 * sqShiftTwoVal 3 - 2002 * sqShiftTwoVal 4 + 715 * sqShiftTwoVal 5 -
    220 * sqShiftTwoVal 6 + 55 * sqShiftTwoVal 7 - 10 * sqShiftTwoVal 8 +
    sqShiftTwoVal 9 +
    48620 * sqShiftThreeVal 0 + 24310 * sqShiftThreeVal 1 + 11440 * sqShiftThreeVal 2 +
    5005 * sqShiftThreeVal 3 + 2002 * sqShiftThreeVal 4 + 715 * sqShiftThreeVal 5 +
    220 * sqShiftThreeVal 6 + 55 * sqShiftThreeVal 7 + 10 * sqShiftThreeVal 8 +
    sqShiftThreeVal 9

private lemma hasSum_sq_inv_pow10_pow10 :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 10 * ((n : ℝ) + 3) ^ 10))
      sqPow10Val := by
  have hu : HasSum (fun n : ℕ ↦ ∑ i ∈ Finset.range 10,
      pow10CoeffA i * (1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ (i + 1))))
      (∑ i ∈ Finset.range 10, pow10CoeffA i * sqShiftTwoVal i) :=
    hasSum_sum fun i _ ↦ (hasSum_sq_inv_nat_add_two_pow i).mul_left (pow10CoeffA i)
  have hv : HasSum (fun n : ℕ ↦ ∑ i ∈ Finset.range 10,
      pow10CoeffB i * (1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 3) ^ (i + 1))))
      (∑ i ∈ Finset.range 10, pow10CoeffB i * sqShiftThreeVal i) :=
    hasSum_sum fun i _ ↦ (hasSum_sq_inv_nat_add_three_pow i).mul_left (pow10CoeffB i)
  convert hu.add hv using 1
  · ext n
    have hpf := inv_pow10_mul_pow10 (u := (n : ℝ) + 2) (by positivity) (by positivity)
    rw [show ((n : ℝ) + 2) + 1 = (n : ℝ) + 3 by ring] at hpf
    have hsplit : 1 / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 10 * ((n : ℝ) + 3) ^ 10) =
        1 / ((n : ℝ) + 1) ^ 2 * (1 / (((n : ℝ) + 2) ^ 10 * ((n : ℝ) + 3) ^ 10)) := by field_simp
    rw [hsplit, hpf]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow10CoeffA, pow10CoeffB,
      div_eq_mul_inv, mul_inv]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow10CoeffA, pow10CoeffB,
      sqPow10Val]
    ring

/-! ### 1. Quartic Odd-Denominator Identity `(v⁴, 2v + 1)` and Sign Separation -/

/-- Upper bound `ζ(3) ≤ 5 / 4` obtained by comparing `(n + 3)⁻³` against the telescoping square
difference `((n + 2)⁻² - (n + 3)⁻²) / 2`. -/
theorem realZeta_three_le_five_fourths : realZeta 3 ≤ 5 / 4 := by
  have h3 := hasSum_inv_nat_add_three_pow (k := 3) (by decide)
  have h2 := ((hasSum_inv_nat_add_two_pow (k := 2) (by decide)).sub
    (hasSum_inv_nat_add_three_pow (k := 2) (by decide))).mul_left (1 / 2)
  have hle : (∑' n : ℕ, 1 / ((n : ℝ) + 3) ^ 3) ≤
      ∑' n : ℕ, 1 / 2 * (1 / ((n : ℝ) + 2) ^ 2 - 1 / ((n : ℝ) + 3) ^ 2) := by
    refine h3.summable.tsum_le_tsum (fun n ↦ ?_) h2.summable
    have hn2 : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
    have hn3 : (0 : ℝ) < ((n : ℝ) + 3) ^ 2 := by positivity
    rw [div_sub_div _ _ hn2.ne' hn3.ne', mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  rw [h3.tsum_eq, h2.tsum_eq] at hle
  linarith

/-- Series evaluation for `f(v) = v⁴` and `g(v) = 2v + 1`:
`∑_{n=0}^∞ g(0)² / (f(n + 1) g(n) g(n + 1)) = 8 - 2π²/3 - π⁴/90`. -/
theorem hasSum_v4_two_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v ^ 4) (fun v ↦ 2 * v + 1))
      (8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90) := by
  have h := hasSum_two_poles_zeta8
    (c₁ := 8) (a₁ := 2) (b₁ := 1) (c₂ := -8) (a₂ := 2) (b₂ := 3)
    (d₂ := -4) (d₃ := 0) (d₄ := -1) (d₅ := 0) (d₆ := 0) (d₇ := 0) (d₈ := 0) (e₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one_half, real_digamma_three_halves]; ring

/-- Positivity, series limit, reciprocal-convergent limit, and continued-fraction limit for
`f(v) = v⁴` and `g(v) = 2v + 1`. -/
theorem cf_v4_two_v_add_one :
    ramanujanLimit (fun v ↦ v ^ 4) (fun v ↦ 2 * v + 1) =
      8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90 ∧
      0 < ramanujanLimit (fun v ↦ v ^ 4) (fun v ↦ 2 * v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 4) (fun v ↦ 2 * v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 4) (fun v ↦ 2 * v + 1)).nums n)
        atTop (nhds (8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 4) (fun v ↦ 2 * v + 1)).convs
        atTop (nhds (8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v4_two_v_add_one

/-- Convergence of the unnormalized `g(0) = 1` continued fraction `ramanujanPreambleGCF` for
`f(z) = z⁴` and `g(z) = 2z + 1` to `(8 - 2π²/3 - π⁴/90)⁻¹`. -/
theorem tendsto_preambleGCF_v4_two_v_add_one :
    Tendsto (fun n : ℕ ↦
      (ramanujanPreambleGCF (fun z : ℤ ↦ (z : ℝ) ^ 4) (fun z : ℤ ↦ 2 * (z : ℝ) + 1)).dens n /
        (ramanujanPreambleGCF (fun z : ℤ ↦ (z : ℝ) ^ 4) (fun z : ℤ ↦ 2 * (z : ℝ) + 1)).nums n)
      atTop (nhds (8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90)) ∧
      Tendsto (ramanujanPreambleGCF (fun z : ℤ ↦ (z : ℝ) ^ 4) (fun z : ℤ ↦ 2 * (z : ℝ) + 1)).convs
        atTop (nhds (8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90)⁻¹) := by
  have hS : HasSum (fun n : ℕ ↦
      1 / (((n : ℝ) + 1) ^ 4 * (2 * (n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1)))
      (8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90) := by
    refine hasSum_v4_two_v_add_one.congr_fun fun n ↦ ?_
    rw [ramanujanTerm_def]; ring
  obtain ⟨htend, hconv⟩ := tendsto_convs_ramanujanPreambleGCF (f := fun v : ℝ ↦ v ^ 4)
    (g := fun v : ℝ ↦ 2 * v + 1) (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity) hS
  obtain ⟨hlim, hpos, _, _⟩ := cf_v4_two_v_add_one
  exact ⟨htend, hconv (by linarith)⟩

/-- Strict negativity `ζ(4) + 4ζ(3) - 8 < 0`. -/
theorem realZeta_four_add_four_mul_realZeta_three_sub_eight_lt_zero :
    realZeta 4 + 4 * realZeta 3 - 8 < 0 := by
  rw [realZeta_four]
  have hpi : Real.pi ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 4
  linarith [realZeta_three_le_five_fourths]

/-- Separation between the negative expression `ζ(4) + 4ζ(3) - 8` and the positive series limit
`8 - 2π²/3 - π⁴/90` associated to `f(v) = v⁴`, `g(v) = 2v + 1`. -/
theorem realZeta_four_add_four_mul_realZeta_three_sub_eight_ne_v4_limit :
    realZeta 4 + 4 * realZeta 3 - 8 ≠ 8 - 2 * Real.pi ^ 2 / 3 - Real.pi ^ 4 / 90 ∧
      realZeta 4 + 4 * realZeta 3 - 8 ≠
        ramanujanLimit (fun v ↦ v ^ 4) (fun v ↦ 2 * v + 1) := by
  have hneg := realZeta_four_add_four_mul_realZeta_three_sub_eight_lt_zero
  obtain ⟨hlim, hpos, _, _⟩ := cf_v4_two_v_add_one
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Pure Zeta and Rational Polynomial / Quotient Identities -/

/-- Series evaluation for `f(v) = v³` and `g(v) = v + 1`:
`L = -ζ(3) + π⁴/90 + π²/6 - 1`. -/
theorem hasSum_v3_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v ^ 3) (fun v ↦ v + 1))
      (-realZeta 3 + Real.pi ^ 4 / 90 + Real.pi ^ 2 / 6 - 1) := by
  have h := hasSum_two_poles_zeta8
    (c₁ := -1) (a₁ := 1) (b₁ := 1) (c₂ := 1) (a₂ := 1) (b₂ := 2)
    (d₂ := 1) (d₃ := -1) (d₄ := 1) (d₅ := 0) (d₆ := 0) (d₇ := 0) (d₈ := 0) (e₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      real_digamma_one, real_digamma_two]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v³`, `g(v) = v + 1`. -/
theorem cf_v3_v_add_one :
    ramanujanLimit (fun v ↦ v ^ 3) (fun v ↦ v + 1) =
      (-realZeta 3 + Real.pi ^ 4 / 90 + Real.pi ^ 2 / 6 - 1) ∧
      0 < ramanujanLimit (fun v ↦ v ^ 3) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 3) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 3) (fun v ↦ v + 1)).nums n)
        atTop (nhds (-realZeta 3 + Real.pi ^ 4 / 90 + Real.pi ^ 2 / 6 - 1)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 3) (fun v ↦ v + 1)).convs
        atTop (nhds (-realZeta 3 + Real.pi ^ 4 / 90 + Real.pi ^ 2 / 6 - 1)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v3_v_add_one

/-- Series evaluation for `f(v) = v⁷` and `g(v) = v + 1`:
`L = -ζ(3) - ζ(5) - ζ(7) + π⁸/9450 + π⁶/945 + π⁴/90 + π²/6 - 1`. -/
theorem hasSum_v7_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v ^ 7) (fun v ↦ v + 1))
      (-realZeta 3 - realZeta 5 - realZeta 7 + Real.pi ^ 8 / 9450 + Real.pi ^ 6 / 945 +
        Real.pi ^ 4 / 90 + Real.pi ^ 2 / 6 - 1) := by
  have h := hasSum_two_poles_zeta8
    (c₁ := -1) (a₁ := 1) (b₁ := 1) (c₂ := 1) (a₂ := 1) (b₂ := 2)
    (d₂ := 1) (d₃ := -1) (d₄ := 1) (d₅ := -1) (d₆ := 1) (d₇ := -1) (d₈ := 1) (e₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      real_digamma_one, real_digamma_two]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v⁷`, `g(v) = v + 1`. -/
theorem cf_v7_v_add_one :
    ramanujanLimit (fun v ↦ v ^ 7) (fun v ↦ v + 1) =
      (-realZeta 3 - realZeta 5 - realZeta 7 + Real.pi ^ 8 / 9450 + Real.pi ^ 6 / 945 + Real.pi
        ^ 4 / 90 + Real.pi ^ 2 / 6 - 1) ∧
      0 < ramanujanLimit (fun v ↦ v ^ 7) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 7) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 7) (fun v ↦ v + 1)).nums n)
        atTop (nhds
          (-realZeta 3 - realZeta 5 - realZeta 7 + Real.pi ^ 8 / 9450 + Real.pi ^ 6 / 945 +
            Real.pi ^ 4 / 90 + Real.pi ^ 2 / 6 - 1)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 7) (fun v ↦ v + 1)).convs
        atTop (nhds
          (-realZeta 3 - realZeta 5 - realZeta 7 + Real.pi ^ 8 / 9450 + Real.pi ^ 6 / 945 +
            Real.pi ^ 4 / 90 + Real.pi ^ 2 / 6 - 1)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v7_v_add_one

/-- Series evaluation for `f(v) = v⁴ / (v + 2)` and `g(v) = v + 3`:
`L = (-270 ζ(3) + 9 π⁴ + 15 π² - 55) / 270`. -/
theorem hasSum_v4_div_v_add_two_v_add_three :
    HasSum (ramanujanTerm (fun v ↦ v ^ 4 / (v + 2)) (fun v ↦ v + 3))
      ((-270 * realZeta 3 + 9 * Real.pi ^ 4 + 15 * Real.pi ^ 2 - 55) / 270) := by
  have h := hasSum_two_poles_zeta8
    (c₁ := -1 / 9) (a₁ := 1) (b₁ := 1) (c₂ := 1 / 9) (a₂ := 1) (b₂ := 4)
    (d₂ := 1 / 3) (d₃ := -1) (d₄ := 3) (d₅ := 0) (d₆ := 0) (d₇ := 0) (d₈ := 0) (e₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, show (4 : ℝ) / 1 = 4 by norm_num,
      real_digamma_one, real_digamma_four]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v⁴ / (v + 2)`, `g(v) = v + 3`. -/
theorem cf_v4_div_v_add_two_v_add_three :
    ramanujanLimit (fun v ↦ v ^ 4 / (v + 2)) (fun v ↦ v + 3) =
      ((-270 * realZeta 3 + 9 * Real.pi ^ 4 + 15 * Real.pi ^ 2 - 55) / 270) ∧
      0 < ramanujanLimit (fun v ↦ v ^ 4 / (v + 2)) (fun v ↦ v + 3) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 4 / (v + 2)) (fun v ↦ v + 3)).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 4 / (v + 2)) (fun v ↦ v + 3)).nums n)
        atTop (nhds ((-270 * realZeta 3 + 9 * Real.pi ^ 4 + 15 * Real.pi ^ 2 - 55) / 270)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 4 / (v + 2)) (fun v ↦ v + 3)).convs
        atTop (nhds ((-270 * realZeta 3 + 9 * Real.pi ^ 4 + 15 * Real.pi ^ 2 - 55) / 270)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v4_div_v_add_two_v_add_three

/-- Series evaluation for `f(v) = v⁵ (v + 1)` and `g(v) = v + 1`:
`L = -4 ζ(3) - 2 ζ(5) + π⁶/945 + π⁴/30 + π² - 7`. -/
theorem hasSum_v5_mul_v_add_one_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v ^ 5 * (v + 1)) (fun v ↦ v + 1))
      (-4 * realZeta 3 - 2 * realZeta 5 + Real.pi ^ 6 / 945 + Real.pi ^ 4 / 30 +
        Real.pi ^ 2 - 7) := by
  have h := hasSum_two_poles_zeta8
    (c₁ := -6) (a₁ := 1) (b₁ := 1) (c₂ := 6) (a₂ := 1) (b₂ := 2)
    (d₂ := 5) (d₃ := -4) (d₄ := 3) (d₅ := -2) (d₆ := 1) (d₇ := 0) (d₈ := 0) (e₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      real_digamma_one, real_digamma_two]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v⁵ (v + 1)`, `g(v) = v + 1`. -/
theorem cf_v5_mul_v_add_one_v_add_one :
    ramanujanLimit (fun v ↦ v ^ 5 * (v + 1)) (fun v ↦ v + 1) =
      (-4 * realZeta 3 - 2 * realZeta 5 + Real.pi ^ 6 / 945 + Real.pi ^ 4 / 30 + Real.pi ^ 2 -
        7) ∧
      0 < ramanujanLimit (fun v ↦ v ^ 5 * (v + 1)) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 5 * (v + 1)) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 5 * (v + 1)) (fun v ↦ v + 1)).nums n)
        atTop (nhds
          (-4 * realZeta 3 - 2 * realZeta 5 + Real.pi ^ 6 / 945 + Real.pi ^ 4 / 30 + Real.pi ^
            2 - 7)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 5 * (v + 1)) (fun v ↦ v + 1)).convs
        atTop (nhds
          (-4 * realZeta 3 - 2 * realZeta 5 + Real.pi ^ 6 / 945 + Real.pi ^ 4 / 30 + Real.pi ^
            2 - 7)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v5_mul_v_add_one_v_add_one

/-- Series evaluation for `f(v) = v⁶ / (v + 2)` and `g(v) = (v + 1) / (v² + 1)`:
`L = 11 ζ(3) + 10 ζ(5) + 4 ζ(7) - 5 π²/3 - 11 π⁴/90 - 2 π⁶/315 + 10`. -/
theorem hasSum_v6_div_v_add_two_rat :
    HasSum (ramanujanTerm (fun v ↦ v ^ 6 / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1)))
      (11 * realZeta 3 + 10 * realZeta 5 + 4 * realZeta 7 - 5 * Real.pi ^ 2 / 3 -
        11 * Real.pi ^ 4 / 90 - 2 * Real.pi ^ 6 / 315 + 10) := by
  have h := hasSum_two_poles_zeta8
    (c₁ := 10) (a₁ := 1) (b₁ := 1) (c₂ := -10) (a₂ := 1) (b₂ := 2)
    (d₂ := -10) (d₃ := 11) (d₄ := -11) (d₅ := 10) (d₆ := -6) (d₇ := 4) (d₈ := 0) (e₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      real_digamma_one, real_digamma_two]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v⁶ / (v + 2)` and
`g(v) = (v + 1) / (v² + 1)`. -/
theorem cf_v6_div_v_add_two_rat :
    ramanujanLimit (fun v ↦ v ^ 6 / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1)) =
      (11 * realZeta 3 + 10 * realZeta 5 + 4 * realZeta 7 - 5 * Real.pi ^ 2 / 3 - 11 * Real.pi
        ^ 4 / 90 - 2 * Real.pi ^ 6 / 315 + 10) ∧
      0 < ramanujanLimit (fun v ↦ v ^ 6 / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1)) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 6 / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1))).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 6 / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1))).nums n)
        atTop (nhds
          (11 * realZeta 3 + 10 * realZeta 5 + 4 * realZeta 7 - 5 * Real.pi ^ 2 / 3 - 11 *
            Real.pi ^ 4 / 90 - 2 * Real.pi ^ 6 / 315 + 10)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 6 / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1))).convs
        atTop (nhds
          (11 * realZeta 3 + 10 * realZeta 5 + 4 * realZeta 7 - 5 * Real.pi ^ 2 / 3 - 11 *
            Real.pi ^ 4 / 90 - 2 * Real.pi ^ 6 / 315 + 10)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v6_div_v_add_two_rat

/-- Series evaluation for `f(v) = v⁴ (v + 1) / (v + 2)` and `g(v) = (v + 1) / (v² + 1)`:
`L = 4 (5 ζ(3) + ζ(5) + 13) - 41 π²/6 - π⁴/9`. -/
theorem hasSum_v4_mul_v_add_one_div_v_add_two_rat :
    HasSum (ramanujanTerm (fun v ↦ v ^ 4 * (v + 1) / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1)))
      (4 * (5 * realZeta 3 + realZeta 5 + 13) - 41 * Real.pi ^ 2 / 6 - Real.pi ^ 4 / 9) := by
  have h := hasSum_two_poles_zeta8
    (c₁ := 42) (a₁ := 1) (b₁ := 1) (c₂ := -42) (a₂ := 1) (b₂ := 2)
    (d₂ := -31) (d₃ := 20) (d₄ := -10) (d₅ := 4) (d₆ := 0) (d₇ := 0) (d₈ := 0) (e₂ := -10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      real_digamma_one, real_digamma_two]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v⁴ (v + 1) / (v + 2)` and
`g(v) = (v + 1) / (v² + 1)`. -/
theorem cf_v4_mul_v_add_one_div_v_add_two_rat :
    ramanujanLimit (fun v ↦ v ^ 4 * (v + 1) / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1)) =
      (4 * (5 * realZeta 3 + realZeta 5 + 13) - 41 * Real.pi ^ 2 / 6 - Real.pi ^ 4 / 9) ∧
      0 < ramanujanLimit (fun v ↦ v ^ 4 * (v + 1) / (v + 2)) (fun v ↦ (v + 1) / (v ^ 2 + 1)) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 4 * (v + 1) / (v + 2))
          (fun v ↦ (v + 1) / (v ^ 2 + 1))).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 4 * (v + 1) / (v + 2))
            (fun v ↦ (v + 1) / (v ^ 2 + 1))).nums n)
        atTop (nhds
          (4 * (5 * realZeta 3 + realZeta 5 + 13) - 41 * Real.pi ^ 2 / 6 - Real.pi ^ 4 / 9)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 4 * (v + 1) / (v + 2))
        (fun v ↦ (v + 1) / (v ^ 2 + 1))).convs
        atTop (nhds
          (4 * (5 * realZeta 3 + realZeta 5 + 13) - 41 * Real.pi ^ 2 / 6 - Real.pi ^ 4 / 9)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v4_mul_v_add_one_div_v_add_two_rat

/-- Series evaluation for `f(v) = v²` and `g(v) = v + 1`:
`L = ζ(3) - π²/6 + 1`. -/
theorem hasSum_v2_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v ^ 2) (fun v ↦ v + 1))
      (realZeta 3 - Real.pi ^ 2 / 6 + 1) := by
  have h := hasSum_three_poles_zeta3
    (c₁ := 1) (c₂ := -1) (c₃ := 0) (a := 1) (b := 1) (d₂ := -1) (d₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one, real_digamma_two]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v²`, `g(v) = v + 1`. -/
theorem cf_v2_v_add_one :
    ramanujanLimit (fun v ↦ v ^ 2) (fun v ↦ v + 1) = realZeta 3 - Real.pi ^ 2 / 6 + 1 ∧
      0 < ramanujanLimit (fun v ↦ v ^ 2) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 2) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 2) (fun v ↦ v + 1)).nums n)
        atTop (nhds (realZeta 3 - Real.pi ^ 2 / 6 + 1)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 2) (fun v ↦ v + 1)).convs
        atTop (nhds (realZeta 3 - Real.pi ^ 2 / 6 + 1)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v2_v_add_one

/-! ### 3. Logarithm, Radical, and Rational-Shift Digamma Identities -/

/-- Series evaluation for `f(v) = v (3v² + v)` and `g(v) = v + 1`:
`L = ζ(3) - 2π²/3 - 9√3 π / 4 + 40 + log(1 / (3486784401 · 3^{1/4}))`. -/
theorem hasSum_v_mul_three_v2_add_v_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v * (3 * v ^ 2 + v)) (fun v ↦ v + 1))
      (realZeta 3 - 2 * Real.pi ^ 2 / 3 - 9 * Real.sqrt 3 * Real.pi / 4 + 40 +
        Real.log (1 / (3486784401 * (3 : ℝ) ^ ((1 : ℝ) / 4)))) := by
  have h := hasSum_three_poles_zeta3
    (c₁ := 13) (c₂ := 1 / 2) (c₃ := -81 / 2) (a := 3) (b := 4) (d₂ := -4) (d₃ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one, real_digamma_two, real_digamma_four_thirds, pi_div_two_mul_sqrt_three,
      log_inv_3486784401_rpow_three]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (3v² + v)`, `g(v) = v + 1`. -/
theorem cf_v_mul_three_v2_add_v_v_add_one :
    ramanujanLimit (fun v ↦ v * (3 * v ^ 2 + v)) (fun v ↦ v + 1) =
      (realZeta 3 - 2 * Real.pi ^ 2 / 3 - 9 * Real.sqrt 3 * Real.pi / 4 + 40 + Real.log (1 /
        (3486784401 * (3 : ℝ) ^ ((1 : ℝ) / 4)))) ∧
      0 < ramanujanLimit (fun v ↦ v * (3 * v ^ 2 + v)) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + v)) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + v)) (fun v ↦ v + 1)).nums n)
        atTop (nhds
          (realZeta 3 - 2 * Real.pi ^ 2 / 3 - 9 * Real.sqrt 3 * Real.pi / 4 + 40 + Real.log (1
            / (3486784401 * (3 : ℝ) ^ ((1 : ℝ) / 4))))) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + v)) (fun v ↦ v + 1)).convs
        atTop (nhds
          (realZeta 3 - 2 * Real.pi ^ 2 / 3 - 9 * Real.sqrt 3 * Real.pi / 4 + 40 + Real.log (1
            / (3486784401 * (3 : ℝ) ^ ((1 : ℝ) / 4))))⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_three_v2_add_v_v_add_one

/-- Series evaluation for `f(v) = v (3v² + 2v)` and `g(v) = v + 1`:
`L = (-3 (-8 ζ(3) - 65 + log 3 + 16 log 243) + 27 π √3 - 10 π²) / 48`. -/
theorem hasSum_v_mul_three_v2_add_two_v_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v * (3 * v ^ 2 + 2 * v)) (fun v ↦ v + 1))
      ((-3 * (-8 * realZeta 3 - 65 + Real.log 3 + 16 * Real.log 243) +
        27 * Real.pi * Real.sqrt 3 - 10 * Real.pi ^ 2) / 48) := by
  have h := hasSum_three_poles_zeta3
    (c₁ := 19 / 8) (c₂ := 1) (c₃ := -81 / 8) (a := 3) (b := 5) (d₂ := -5 / 4) (d₃ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one, real_digamma_two, real_digamma_five_thirds, pi_div_two_mul_sqrt_three,
      log_243]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (3v² + 2v)`, `g(v) = v + 1`. -/
theorem cf_v_mul_three_v2_add_two_v_v_add_one :
    ramanujanLimit (fun v ↦ v * (3 * v ^ 2 + 2 * v)) (fun v ↦ v + 1) =
      ((-3 * (-8 * realZeta 3 - 65 + Real.log 3 + 16 * Real.log 243) + 27 * Real.pi * Real.sqrt
        3 - 10 * Real.pi ^ 2) / 48) ∧
      0 < ramanujanLimit (fun v ↦ v * (3 * v ^ 2 + 2 * v)) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + 2 * v)) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + 2 * v)) (fun v ↦ v + 1)).nums n)
        atTop (nhds
          ((-3 * (-8 * realZeta 3 - 65 + Real.log 3 + 16 * Real.log 243) + 27 * Real.pi *
            Real.sqrt 3 - 10 * Real.pi ^ 2) / 48)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + 2 * v)) (fun v ↦ v + 1)).convs
        atTop (nhds
          ((-3 * (-8 * realZeta 3 - 65 + Real.log 3 + 16 * Real.log 243) + 27 * Real.pi *
            Real.sqrt 3 - 10 * Real.pi ^ 2) / 48)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_three_v2_add_two_v_v_add_one

/-- Series evaluation for `f(v) = v (3v² + 4v)` and `g(v) = v + 1`:
`L = (192 ζ(3) - 56 π² + 54 π √3 - 447 - 324 log 2 + 162 log 3 + 324 log 6) / 768`. -/
theorem hasSum_v_mul_three_v2_add_four_v_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v * (3 * v ^ 2 + 4 * v)) (fun v ↦ v + 1))
      ((192 * realZeta 3 - 56 * Real.pi ^ 2 + 54 * Real.pi * Real.sqrt 3 - 447 -
        324 * Real.log 2 + 162 * Real.log 3 + 324 * Real.log 6) / 768) := by
  have h := hasSum_three_poles_zeta3
    (c₁ := 37 / 64) (c₂ := -1) (c₃ := 81 / 64) (a := 3) (b := 7)
    (d₂ := -7 / 16) (d₃ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one, real_digamma_two, real_digamma_seven_thirds, pi_div_two_mul_sqrt_three,
      log_six]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (3v² + 4v)`, `g(v) = v + 1`. -/
theorem cf_v_mul_three_v2_add_four_v_v_add_one :
    ramanujanLimit (fun v ↦ v * (3 * v ^ 2 + 4 * v)) (fun v ↦ v + 1) =
      ((192 * realZeta 3 - 56 * Real.pi ^ 2 + 54 * Real.pi * Real.sqrt 3 - 447 - 324 * Real.log
        2 + 162 * Real.log 3 + 324 * Real.log 6) / 768) ∧
      0 < ramanujanLimit (fun v ↦ v * (3 * v ^ 2 + 4 * v)) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + 4 * v)) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + 4 * v)) (fun v ↦ v + 1)).nums n)
        atTop (nhds
          ((192 * realZeta 3 - 56 * Real.pi ^ 2 + 54 * Real.pi * Real.sqrt 3 - 447 - 324 *
            Real.log 2 + 162 * Real.log 3 + 324 * Real.log 6) / 768)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (3 * v ^ 2 + 4 * v)) (fun v ↦ v + 1)).convs
        atTop (nhds
          ((192 * realZeta 3 - 56 * Real.pi ^ 2 + 54 * Real.pi * Real.sqrt 3 - 447 - 324 *
            Real.log 2 + 162 * Real.log 3 + 324 * Real.log 6) / 768)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_three_v2_add_four_v_v_add_one

/-- Series evaluation for `f(v) = v (4v² + 3v)` and `g(v) = v + 1`:
`L = (54 ζ(3) - 21 π² + 192 π + 350 - 384 log 8) / 162`. -/
theorem hasSum_v_mul_four_v2_add_three_v_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 1))
      ((54 * realZeta 3 - 21 * Real.pi ^ 2 + 192 * Real.pi + 350 - 384 * Real.log 8) / 162) := by
  have h := hasSum_three_poles_zeta3
    (c₁ := 37 / 27) (c₂ := 1) (c₃ := -256 / 27) (a := 4) (b := 7)
    (d₂ := -7 / 9) (d₃ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one, real_digamma_two, real_digamma_seven_quarters, log_eight]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (4v² + 3v)`, `g(v) = v + 1`. -/
theorem cf_v_mul_four_v2_add_three_v_v_add_one :
    ramanujanLimit (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 1) =
      ((54 * realZeta 3 - 21 * Real.pi ^ 2 + 192 * Real.pi + 350 - 384 * Real.log 8) / 162) ∧
      0 < ramanujanLimit (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 1)).nums n)
        atTop (nhds
          ((54 * realZeta 3 - 21 * Real.pi ^ 2 + 192 * Real.pi + 350 - 384 * Real.log 8) / 162)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 1)).convs
        atTop (nhds
          ((54 * realZeta 3 - 21 * Real.pi ^ 2 + 192 * Real.pi + 350 -
            384 * Real.log 8) / 162)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_four_v2_add_three_v_v_add_one

/-- Series evaluation for `f(v) = v (4v² + 3v)` and `g(v) = v + 2`:
`L = (30 π² - 768 π - 1049 + 1536 log 8) / 270`. -/
theorem hasSum_v_mul_four_v2_add_three_v_v_add_two :
    HasSum (ramanujanTerm (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 2))
      ((30 * Real.pi ^ 2 - 768 * Real.pi - 1049 + 1536 * Real.log 8) / 270) := by
  have hp := hasSum_four_linear_poles
    (c₁ := -17 / 9) (a₁ := 1) (b₁ := 1) (c₂ := 1024 / 45) (a₂ := 4) (b₂ := 7)
    (c₃ := -4) (a₃ := 1) (b₃ := 2) (c₄ := 1 / 5) (a₄ := 1) (b₄ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz2 := (hasSum_realZeta (k := 2) (by decide)).mul_left (2 / 3)
  rw [realZeta_two] at hz2
  convert hp.add hz2 using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      show (3 : ℝ) / 1 = 3 by norm_num, real_digamma_one, real_digamma_two, real_digamma_three,
      real_digamma_seven_quarters, log_eight]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (4v² + 3v)`, `g(v) = v + 2`. -/
theorem cf_v_mul_four_v2_add_three_v_v_add_two :
    ramanujanLimit (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 2) =
      ((30 * Real.pi ^ 2 - 768 * Real.pi - 1049 + 1536 * Real.log 8) / 270) ∧
      0 < ramanujanLimit (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 2) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 2)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 2)).nums n)
        atTop (nhds ((30 * Real.pi ^ 2 - 768 * Real.pi - 1049 + 1536 * Real.log 8) / 270)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (4 * v ^ 2 + 3 * v)) (fun v ↦ v + 2)).convs
        atTop (nhds ((30 * Real.pi ^ 2 - 768 * Real.pi - 1049 + 1536 * Real.log 8) / 270)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_four_v2_add_three_v_v_add_two

/-- Series evaluation for `f(v) = v (2v + 1)` and `g(v) = v + 1`:
`L = π²/6 - 7 + log 256`. -/
theorem hasSum_v_mul_two_v_add_one_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v * (2 * v + 1)) (fun v ↦ v + 1))
      (Real.pi ^ 2 / 6 - 7 + Real.log 256) := by
  have h := hasSum_three_poles_zeta3
    (c₁ := -3) (c₂ := -1) (c₃ := 8) (a := 2) (b := 3) (d₂ := 1) (d₃ := 0)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one, real_digamma_two, real_digamma_three_halves, log_256]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (2v + 1)`, `g(v) = v + 1`. -/
theorem cf_v_mul_two_v_add_one_v_add_one :
    ramanujanLimit (fun v ↦ v * (2 * v + 1)) (fun v ↦ v + 1) = Real.pi ^ 2 / 6 - 7 + Real.log 256 ∧
      0 < ramanujanLimit (fun v ↦ v * (2 * v + 1)) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (2 * v + 1)) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (2 * v + 1)) (fun v ↦ v + 1)).nums n)
        atTop (nhds (Real.pi ^ 2 / 6 - 7 + Real.log 256)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (2 * v + 1)) (fun v ↦ v + 1)).convs
        atTop (nhds (Real.pi ^ 2 / 6 - 7 + Real.log 256)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_two_v_add_one_v_add_one

/-- Series evaluation for `f(v) = v (3v + 1)` and `g(v) = v + 1`:
`L = (2 π² + 9 π √3 - 156 + 81 log 3) / 12`. -/
theorem hasSum_v_mul_three_v_add_one_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v * (3 * v + 1)) (fun v ↦ v + 1))
      ((2 * Real.pi ^ 2 + 9 * Real.pi * Real.sqrt 3 - 156 + 81 * Real.log 3) / 12) := by
  have h := hasSum_three_poles_zeta3
    (c₁ := -4) (c₂ := -1 / 2) (c₃ := 27 / 2) (a := 3) (b := 4) (d₂ := 1) (d₃ := 0)
    (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  · ext n; rw [ramanujanTerm_def]; field_simp; ring
  · rw [real_digamma_one, real_digamma_two, real_digamma_four_thirds, pi_div_two_mul_sqrt_three]
    ring

/-- Positivity and continued-fraction convergence for `f(v) = v (3v + 1)`, `g(v) = v + 1`. -/
theorem cf_v_mul_three_v_add_one_v_add_one :
    ramanujanLimit (fun v ↦ v * (3 * v + 1)) (fun v ↦ v + 1) =
      ((2 * Real.pi ^ 2 + 9 * Real.pi * Real.sqrt 3 - 156 + 81 * Real.log 3) / 12) ∧
      0 < ramanujanLimit (fun v ↦ v * (3 * v + 1)) (fun v ↦ v + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (3 * v + 1)) (fun v ↦ v + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (3 * v + 1)) (fun v ↦ v + 1)).nums n)
        atTop (nhds ((2 * Real.pi ^ 2 + 9 * Real.pi * Real.sqrt 3 - 156 + 81 * Real.log 3) / 12)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (3 * v + 1)) (fun v ↦ v + 1)).convs
        atTop (nhds
          ((2 * Real.pi ^ 2 + 9 * Real.pi * Real.sqrt 3 - 156 + 81 * Real.log 3) / 12)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_three_v_add_one_v_add_one

/-- Series evaluation for `f(v) = v⁵` and `g(v) = 4 (v² + v) + 1`:
`L = 8 ζ(3) + ζ(5) + 56 - 48 log 4`. -/
theorem hasSum_v5_four_mul_v2_add_v_add_one :
    HasSum (ramanujanTerm (fun v ↦ v ^ 5) (fun v ↦ 4 * (v ^ 2 + v) + 1))
      (8 * realZeta 3 + realZeta 5 + 56 - 48 * Real.log 4) := by
  have hp := hasSum_three_linear_poles
    (c₁ := 48) (a₁ := 1) (b₁ := 1) (c₂ := -48) (a₂ := 2) (b₂ := 1)
    (c₃ := -48) (a₃ := 2) (b₃ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hz3 := (hasSum_realZeta (k := 3) (by decide)).mul_left 8
  have hz5 := hasSum_realZeta (k := 5) (by decide)
  have ho1 := (hasSum_inv_two_mul_add_one_pow (k := 2) (by decide)).mul_left 8
  have ho3 := (hasSum_inv_two_mul_add_three_pow (k := 2) (by decide)).mul_left (-8)
  convert (((hp.add hz3).add hz5).add ho1).add ho3 using 1
  · ext n
    rw [ramanujanTerm_def]
    have hg0 : 4 * ((n : ℝ) ^ 2 + (n : ℝ)) + 1 = (2 * (n : ℝ) + 1) ^ 2 := by ring
    have hg1 : 4 * (((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) + 1 = (2 * (n : ℝ) + 3) ^ 2 := by ring
    rw [hg0, hg1]; field_simp; ring
  · rw [show (1 : ℝ) / 1 = 1 by norm_num, real_digamma_one, real_digamma_one_half,
      real_digamma_three_halves, log_four]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v⁵`, `g(v) = 4 (v² + v) + 1`. -/
theorem cf_v5_four_mul_v2_add_v_add_one :
    ramanujanLimit (fun v ↦ v ^ 5) (fun v ↦ 4 * (v ^ 2 + v) + 1) =
      (8 * realZeta 3 + realZeta 5 + 56 - 48 * Real.log 4) ∧
      0 < ramanujanLimit (fun v ↦ v ^ 5) (fun v ↦ 4 * (v ^ 2 + v) + 1) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v ^ 5) (fun v ↦ 4 * (v ^ 2 + v) + 1)).dens n /
          (ramanujanRealGCF (fun v ↦ v ^ 5) (fun v ↦ 4 * (v ^ 2 + v) + 1)).nums n)
        atTop (nhds (8 * realZeta 3 + realZeta 5 + 56 - 48 * Real.log 4)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v ^ 5) (fun v ↦ 4 * (v ^ 2 + v) + 1)).convs
        atTop (nhds (8 * realZeta 3 + realZeta 5 + 56 - 48 * Real.log 4)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v5_four_mul_v2_add_v_add_one

/-! ### 4. Tenth-Power `(v + 2)¹⁰` Landscape Identities -/

/-- Series evaluation for `f(v) = (-3v - 2) v` and `g(v) = (v + 2)¹⁰`. -/
theorem hasSum_neg_three_v_sub_two_mul_v_pow10 :
    HasSum (ramanujanTerm (fun v ↦ (-3 * v - 2) * v) (fun v ↦ (v + 2) ^ 10))
      (3 / 4 * (654616480 * realZeta 3 + 342927872 * realZeta 5 + 73113600 * realZeta 7 +
          6422528 * realZeta 9 + 31737050334 - 2324522934 * Real.log 2 +
          1162261467 * Real.log 3 + 2324522934 * Real.log 6) -
        1 / 4 * 1162261467 * Real.pi * Real.sqrt 3 - 2279750473 * Real.pi ^ 2 -
        156065456 * Real.pi ^ 4 / 5 - 913408 * Real.pi ^ 8 / 225 -
        141308416 * Real.pi ^ 6 / 315 - 131072 * Real.pi ^ 10 / 10395) := by
  have hw1 := (hasSum_lin_inv_pow10_pow10 (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left (-524288)
  have hw2 := (hasSum_lin_inv_pow10_pow10 (a := 3) (b := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left 1572864
  convert hw1.add hw2 using 1
  · ext n
    rw [ramanujanTerm_def, show ((n : ℝ) + 1) + 2 = (n : ℝ) + 3 by ring,
      show -3 * ((n : ℝ) + 1) - 2 = -(3 * (n : ℝ) + 5) by ring]
    field_simp; ring
  · dsimp only [linPow10Val, shiftTwoVal, shiftThreeVal]
    rw [show (1 : ℝ) / 1 = 1 by norm_num, real_digamma_one, real_digamma_two, real_digamma_three,
      real_digamma_five_thirds, pi_div_two_mul_sqrt_three, log_six, realZeta_two, realZeta_four,
      realZeta_six, realZeta_eight, realZeta_ten]; ring

/-- Negativity and continued-fraction convergence for `f(v) = (-3v - 2) v`, `g(v) = (v + 2)¹⁰`. -/
theorem cf_neg_three_v_sub_two_mul_v_pow10 :
    ramanujanLimit (fun v ↦ (-3 * v - 2) * v) (fun v ↦ (v + 2) ^ 10) =
      (3 / 4 * (654616480 * realZeta 3 + 342927872 * realZeta 5 + 73113600 * realZeta 7 +
        6422528 * realZeta 9 + 31737050334 - 2324522934 * Real.log 2 + 1162261467 * Real.log 3
        + 2324522934 * Real.log 6) - 1 / 4 * 1162261467 * Real.pi * Real.sqrt 3 - 2279750473 *
        Real.pi ^ 2 - 156065456 * Real.pi ^ 4 / 5 - 913408 * Real.pi ^ 8 / 225 - 141308416 *
        Real.pi ^ 6 / 315 - 131072 * Real.pi ^ 10 / 10395) ∧
      ramanujanLimit (fun v ↦ (-3 * v - 2) * v) (fun v ↦ (v + 2) ^ 10) < 0 ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ (-3 * v - 2) * v) (fun v ↦ (v + 2) ^ 10)).dens n /
          (ramanujanRealGCF (fun v ↦ (-3 * v - 2) * v) (fun v ↦ (v + 2) ^ 10)).nums n)
        atTop (nhds
          (3 / 4 * (654616480 * realZeta 3 + 342927872 * realZeta 5 + 73113600 * realZeta 7 +
            6422528 * realZeta 9 + 31737050334 - 2324522934 * Real.log 2 + 1162261467 *
            Real.log 3 + 2324522934 * Real.log 6) - 1 / 4 * 1162261467 * Real.pi * Real.sqrt 3
            - 2279750473 * Real.pi ^ 2 - 156065456 * Real.pi ^ 4 / 5 - 913408 * Real.pi ^ 8 /
            225 - 141308416 * Real.pi ^ 6 / 315 - 131072 * Real.pi ^ 10 / 10395)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ (-3 * v - 2) * v) (fun v ↦ (v + 2) ^ 10)).convs
        atTop (nhds
          (3 / 4 * (654616480 * realZeta 3 + 342927872 * realZeta 5 + 73113600 * realZeta 7 +
            6422528 * realZeta 9 + 31737050334 - 2324522934 * Real.log 2 + 1162261467 *
            Real.log 3 + 2324522934 * Real.log 6) - 1 / 4 * 1162261467 * Real.pi * Real.sqrt 3
            - 2279750473 * Real.pi ^ 2 - 156065456 * Real.pi ^ 4 / 5 - 913408 * Real.pi ^ 8 /
            225 - 141308416 * Real.pi ^ 6 / 315 - 131072 * Real.pi ^ 10 / 10395)⁻¹) := by
  exact bridge_of_hasSum_neg (by norm_num)
    (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (fun n ↦ by positivity)
    hasSum_neg_three_v_sub_two_mul_v_pow10

/-- Series evaluation for `f(v) = (-2v - 2) v` and `g(v) = (v + 2)¹⁰`. -/
theorem hasSum_neg_two_v_sub_two_mul_v_pow10 :
    HasSum (ramanujanTerm (fun v ↦ (-2 * v - 2) * v) (fun v ↦ (v + 2) ^ 10))
      (-512 * (-467775 * (4341764 * realZeta 3 + 1794064 * realZeta 5 + 389184 * realZeta 7 +
            41216 * realZeta 9 + 1024 * realZeta 11 + 110374897) +
          48640 * Real.pi ^ 10 + 10638144 * Real.pi ^ 8 + 1035033120 * Real.pi ^ 6 +
          68103341460 * Real.pi ^ 4 + 4803747223275 * Real.pi ^ 2) / 467775) := by
  have hw1 := (hasSum_lin_inv_pow10_pow10 (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left (-524288)
  have hu11 := hasSum_inv_pow11_pow10.mul_left 524288
  convert hw1.add hu11 using 1
  · ext n
    rw [ramanujanTerm_def, show ((n : ℝ) + 1) + 2 = (n : ℝ) + 3 by ring,
      show -2 * ((n : ℝ) + 1) - 2 = -2 * ((n : ℝ) + 2) by ring,
      show ((n : ℝ) + 2) ^ 11 = ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ 10 by ring]
    field_simp; ring
  · dsimp only [linPow10Val, pow11Pow10Val, shiftTwoVal, shiftThreeVal]
    rw [show (1 : ℝ) / 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
      real_digamma_one, real_digamma_two, real_digamma_three, realZeta_two, realZeta_four,
      realZeta_six, realZeta_eight, realZeta_ten]; ring

/-- Negativity and continued-fraction convergence for `f(v) = (-2v - 2) v`, `g(v) = (v + 2)¹⁰`. -/
theorem cf_neg_two_v_sub_two_mul_v_pow10 :
    ramanujanLimit (fun v ↦ (-2 * v - 2) * v) (fun v ↦ (v + 2) ^ 10) =
      (-512 * (-467775 * (4341764 * realZeta 3 + 1794064 * realZeta 5 + 389184 * realZeta 7 +
        41216 * realZeta 9 + 1024 * realZeta 11 + 110374897) + 48640 * Real.pi ^ 10 + 10638144
        * Real.pi ^ 8 + 1035033120 * Real.pi ^ 6 + 68103341460 * Real.pi ^ 4 + 4803747223275 *
        Real.pi ^ 2) / 467775) ∧
      ramanujanLimit (fun v ↦ (-2 * v - 2) * v) (fun v ↦ (v + 2) ^ 10) < 0 ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ (-2 * v - 2) * v) (fun v ↦ (v + 2) ^ 10)).dens n /
          (ramanujanRealGCF (fun v ↦ (-2 * v - 2) * v) (fun v ↦ (v + 2) ^ 10)).nums n)
        atTop (nhds
          (-512 * (-467775 * (4341764 * realZeta 3 + 1794064 * realZeta 5 + 389184 * realZeta 7
            + 41216 * realZeta 9 + 1024 * realZeta 11 + 110374897) + 48640 * Real.pi ^ 10 +
            10638144 * Real.pi ^ 8 + 1035033120 * Real.pi ^ 6 + 68103341460 * Real.pi ^ 4 +
            4803747223275 * Real.pi ^ 2) / 467775)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ (-2 * v - 2) * v) (fun v ↦ (v + 2) ^ 10)).convs
        atTop (nhds
          (-512 * (-467775 * (4341764 * realZeta 3 + 1794064 * realZeta 5 + 389184 * realZeta 7
            + 41216 * realZeta 9 + 1024 * realZeta 11 + 110374897) + 48640 * Real.pi ^ 10 +
            10638144 * Real.pi ^ 8 + 1035033120 * Real.pi ^ 6 + 68103341460 * Real.pi ^ 4 +
            4803747223275 * Real.pi ^ 2) / 467775)⁻¹) := by
  exact bridge_of_hasSum_neg (by norm_num)
    (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (fun n ↦ by positivity)
    hasSum_neg_two_v_sub_two_mul_v_pow10

/-- Series evaluation for `f(v) = (-v - 3) v` and `g(v) = (v + 2)¹⁰` (with complete cancellation of
odd Riemann zeta values under reflection symmetry). -/
theorem hasSum_neg_v_sub_three_mul_v_pow10 :
    HasSum (ramanujanTerm (fun v ↦ (-v - 3) * v) (fun v ↦ (v + 2) ^ 10))
      (512 * (-39106972899225 + 3428161436700 * Real.pi ^ 2 + 47204776080 * Real.pi ^ 4 +
        649503360 * Real.pi ^ 6 + 5144832 * Real.pi ^ 8 + 10240 * Real.pi ^ 10) / 467775) := by
  have hw1 := (hasSum_lin_inv_pow10_pow10 (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left (-1048576 / 3)
  have hw2 := (hasSum_lin_inv_pow10_pow10 (a := 1) (b := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left (1048576 / 3)
  convert hw1.add hw2 using 1
  · ext n
    rw [ramanujanTerm_def, show ((n : ℝ) + 1) + 2 = (n : ℝ) + 3 by ring]
    have h4 : -((n : ℝ) + 1) - 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [h4]; ring
  · dsimp only [linPow10Val, shiftTwoVal, shiftThreeVal]
    rw [show (1 : ℝ) / 1 = 1 by norm_num, show (4 : ℝ) / 1 = 4 by norm_num,
      real_digamma_one, real_digamma_two, real_digamma_three, real_digamma_four, realZeta_two,
      realZeta_four, realZeta_six, realZeta_eight, realZeta_ten]; ring

/-- Negativity and continued-fraction convergence for `f(v) = (-v - 3) v`, `g(v) = (v + 2)¹⁰`. -/
theorem cf_neg_v_sub_three_mul_v_pow10 :
    ramanujanLimit (fun v ↦ (-v - 3) * v) (fun v ↦ (v + 2) ^ 10) =
      (512 * (-39106972899225 + 3428161436700 * Real.pi ^ 2 + 47204776080 * Real.pi ^ 4 +
        649503360 * Real.pi ^ 6 + 5144832 * Real.pi ^ 8 + 10240 * Real.pi ^ 10) / 467775) ∧
      ramanujanLimit (fun v ↦ (-v - 3) * v) (fun v ↦ (v + 2) ^ 10) < 0 ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ (-v - 3) * v) (fun v ↦ (v + 2) ^ 10)).dens n /
          (ramanujanRealGCF (fun v ↦ (-v - 3) * v) (fun v ↦ (v + 2) ^ 10)).nums n)
        atTop (nhds
          (512 * (-39106972899225 + 3428161436700 * Real.pi ^ 2 + 47204776080 * Real.pi ^ 4 +
            649503360 * Real.pi ^ 6 + 5144832 * Real.pi ^ 8 + 10240 * Real.pi ^ 10) / 467775)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ (-v - 3) * v) (fun v ↦ (v + 2) ^ 10)).convs
        atTop (nhds
          (512 * (-39106972899225 + 3428161436700 * Real.pi ^ 2 + 47204776080 * Real.pi ^ 4 +
            649503360 * Real.pi ^ 6 + 5144832 * Real.pi ^ 8 +
            10240 * Real.pi ^ 10) / 467775)⁻¹) := by
  exact bridge_of_hasSum_neg (by norm_num)
    (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (fun n ↦ by positivity)
    hasSum_neg_v_sub_three_mul_v_pow10

/-- Series evaluation for `f(v) = v (3v - 2)` and `g(v) = (v + 2)¹⁰`. -/
theorem hasSum_v_mul_three_v_sub_two_pow10 :
    HasSum (ramanujanTerm (fun v ↦ v * (3 * v - 2)) (fun v ↦ (v + 2) ^ 10))
      (-3 * (2240882559523414400 * realZeta 3 + 902645353815040000 * realZeta 5 +
          178178187264000000 * realZeta 7 + 13985382400000000 * realZeta 9 +
          126999855214834440651 + 2324522934 * Real.log 2 - 1162261467 * Real.log 3 -
          2324522934 * Real.log 6) / 40000000000 +
        1162261467 * Real.pi * Real.sqrt 3 / 40000000000 +
        65536 * Real.pi ^ 10 / 22275 + 88928768 * Real.pi ^ 8 / 65625 +
        (162966967472 * Real.pi ^ 6 / 984375 + 111360024325867 * Real.pi ^ 4 / 9375000 +
          859444691048496267 * Real.pi ^ 2 / 1000000000)) := by
  have hw1 := (hasSum_lin_inv_pow10_pow10 (a := 3) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left 1572864
  have hw2 := (hasSum_lin_inv_pow10_pow10 (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left (-524288)
  convert hw1.add hw2 using 1
  · ext n
    rw [ramanujanTerm_def, show ((n : ℝ) + 1) + 2 = (n : ℝ) + 3 by ring,
      show 3 * ((n : ℝ) + 1) - 2 = 3 * (n : ℝ) + 1 by ring]
    field_simp; ring
  · dsimp only [linPow10Val, shiftTwoVal, shiftThreeVal]
    rw [show (1 : ℝ) / 1 = 1 by norm_num, real_digamma_one, real_digamma_two, real_digamma_three,
      real_digamma_one_third, pi_div_two_mul_sqrt_three, log_six, realZeta_two, realZeta_four,
      realZeta_six, realZeta_eight, realZeta_ten]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (3v - 2)`, `g(v) = (v + 2)¹⁰`. -/
theorem cf_v_mul_three_v_sub_two_pow10 :
    ramanujanLimit (fun v ↦ v * (3 * v - 2)) (fun v ↦ (v + 2) ^ 10) =
      (-3 * (2240882559523414400 * realZeta 3 + 902645353815040000 * realZeta 5 +
        178178187264000000 * realZeta 7 + 13985382400000000 * realZeta 9 +
        126999855214834440651 + 2324522934 * Real.log 2 - 1162261467 * Real.log 3 - 2324522934
        * Real.log 6) / 40000000000 + 1162261467 * Real.pi * Real.sqrt 3 / 40000000000 + 65536
        * Real.pi ^ 10 / 22275 + 88928768 * Real.pi ^ 8 / 65625 + (162966967472 * Real.pi ^ 6 /
        984375 + 111360024325867 * Real.pi ^ 4 / 9375000 + 859444691048496267 * Real.pi ^ 2 /
        1000000000)) ∧
      0 < ramanujanLimit (fun v ↦ v * (3 * v - 2)) (fun v ↦ (v + 2) ^ 10) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (3 * v - 2)) (fun v ↦ (v + 2) ^ 10)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (3 * v - 2)) (fun v ↦ (v + 2) ^ 10)).nums n)
        atTop (nhds
          (-3 * (2240882559523414400 * realZeta 3 + 902645353815040000 * realZeta 5 +
            178178187264000000 * realZeta 7 + 13985382400000000 * realZeta 9 +
            126999855214834440651 + 2324522934 * Real.log 2 - 1162261467 * Real.log 3 -
            2324522934 * Real.log 6) / 40000000000 + 1162261467 * Real.pi * Real.sqrt 3 /
            40000000000 + 65536 * Real.pi ^ 10 / 22275 + 88928768 * Real.pi ^ 8 / 65625 +
            (162966967472 * Real.pi ^ 6 / 984375 + 111360024325867 * Real.pi ^ 4 / 9375000 +
            859444691048496267 * Real.pi ^ 2 / 1000000000))) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (3 * v - 2)) (fun v ↦ (v + 2) ^ 10)).convs
        atTop (nhds
          (-3 * (2240882559523414400 * realZeta 3 + 902645353815040000 * realZeta 5 +
            178178187264000000 * realZeta 7 + 13985382400000000 * realZeta 9 +
            126999855214834440651 + 2324522934 * Real.log 2 - 1162261467 * Real.log 3 -
            2324522934 * Real.log 6) / 40000000000 + 1162261467 * Real.pi * Real.sqrt 3 /
            40000000000 + 65536 * Real.pi ^ 10 / 22275 + 88928768 * Real.pi ^ 8 / 65625 +
            (162966967472 * Real.pi ^ 6 / 984375 + 111360024325867 * Real.pi ^ 4 / 9375000 +
            859444691048496267 * Real.pi ^ 2 / 1000000000))⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num)
    (fun n ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (fun n ↦ by positivity)
    hasSum_v_mul_three_v_sub_two_pow10

/-- Series evaluation for `f(v) = 3v²` and `g(v) = (v + 2)¹⁰`. -/
theorem hasSum_three_v2_pow10 :
    HasSum (ramanujanTerm (fun v ↦ 3 * v ^ 2) (fun v ↦ (v + 2) ^ 10))
      (256 * (-467775 * (3325728 * realZeta 3 + 1342656 * realZeta 5 + 267264 * realZeta 7 +
            21504 * realZeta 9 + 159629723) +
          25600 * Real.pi ^ 10 + 11037312 * Real.pi ^ 8 + 1318680000 * Real.pi ^ 6 +
          93801403080 * Real.pi ^ 4 + 6769898635500 * Real.pi ^ 2) / 1403325) := by
  have hsq := hasSum_sq_inv_pow10_pow10.mul_left (1048576 / 3)
  convert hsq using 1
  · ext n
    rw [ramanujanTerm_def, show ((n : ℝ) + 1) + 2 = (n : ℝ) + 3 by ring]
    field_simp; ring
  · dsimp only [sqPow10Val, sqShiftTwoVal, sqShiftThreeVal, shiftTwoVal, shiftThreeVal]
    rw [show (1 : ℝ) / 1 = 1 by norm_num, real_digamma_one, real_digamma_two, real_digamma_three,
      realZeta_two, realZeta_four, realZeta_six, realZeta_eight, realZeta_ten]; ring

/-- Positivity and continued-fraction convergence for `f(v) = 3v²`, `g(v) = (v + 2)¹⁰`. -/
theorem cf_three_v2_pow10 :
    ramanujanLimit (fun v ↦ 3 * v ^ 2) (fun v ↦ (v + 2) ^ 10) =
      (256 * (-467775 * (3325728 * realZeta 3 + 1342656 * realZeta 5 + 267264 * realZeta 7 +
        21504 * realZeta 9 + 159629723) + 25600 * Real.pi ^ 10 + 11037312 * Real.pi ^ 8 +
        1318680000 * Real.pi ^ 6 + 93801403080 * Real.pi ^ 4 + 6769898635500 * Real.pi ^ 2) /
        1403325) ∧
      0 < ramanujanLimit (fun v ↦ 3 * v ^ 2) (fun v ↦ (v + 2) ^ 10) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ 3 * v ^ 2) (fun v ↦ (v + 2) ^ 10)).dens n /
          (ramanujanRealGCF (fun v ↦ 3 * v ^ 2) (fun v ↦ (v + 2) ^ 10)).nums n)
        atTop (nhds
          (256 * (-467775 * (3325728 * realZeta 3 + 1342656 * realZeta 5 + 267264 * realZeta 7
            + 21504 * realZeta 9 + 159629723) + 25600 * Real.pi ^ 10 + 11037312 * Real.pi ^ 8 +
            1318680000 * Real.pi ^ 6 + 93801403080 * Real.pi ^ 4 + 6769898635500 * Real.pi ^ 2)
            / 1403325)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ 3 * v ^ 2) (fun v ↦ (v + 2) ^ 10)).convs
        atTop (nhds
          (256 * (-467775 * (3325728 * realZeta 3 + 1342656 * realZeta 5 + 267264 * realZeta 7
            + 21504 * realZeta 9 + 159629723) + 25600 * Real.pi ^ 10 + 11037312 * Real.pi ^ 8 +
            1318680000 * Real.pi ^ 6 + 93801403080 * Real.pi ^ 4 + 6769898635500 * Real.pi ^ 2)
            / 1403325)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_three_v2_pow10

/-- Series evaluation for `f(v) = v (3v + 1)` and `g(v) = (v + 2)¹⁰`. -/
theorem hasSum_v_mul_three_v_add_one_pow10 :
    HasSum (ramanujanTerm (fun v ↦ v * (3 * v + 1)) (fun v ↦ (v + 2) ^ 10))
      (-512 * (-18711 * (-2 * (1307738292800 * realZeta 3 + 529342480000 * realZeta 5 +
              106368000000 * realZeta 7 + 8800000000 * realZeta 9 + 55119052506237 +
              1162261467 * Real.log 6) +
            2324522934 * Real.log 2 - 1162261467 * Real.log 3) +
          7249024769679 * Real.pi * Real.sqrt 3 +
          (-800000000 * Real.pi ^ 10 - 317671200000 * Real.pi ^ 8 -
            37028146320000 * Real.pi ^ 6 - 2609348019339600 * Real.pi ^ 4 -
            187811501659121340 * Real.pi ^ 2)) / 60908203125) := by
  have hw1 := (hasSum_lin_inv_pow10_pow10 (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left 1048576
  have hw2 := (hasSum_lin_inv_pow10_pow10 (a := 3) (b := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left (-3145728)
  convert hw1.add hw2 using 1
  · ext n
    rw [ramanujanTerm_def, show ((n : ℝ) + 1) + 2 = (n : ℝ) + 3 by ring]
    field_simp; ring
  · dsimp only [linPow10Val, shiftTwoVal, shiftThreeVal]
    rw [show (1 : ℝ) / 1 = 1 by norm_num, real_digamma_one, real_digamma_two, real_digamma_three,
      real_digamma_four_thirds, pi_div_two_mul_sqrt_three, log_six, realZeta_two, realZeta_four,
      realZeta_six, realZeta_eight, realZeta_ten]; ring

/-- Positivity and continued-fraction convergence for `f(v) = v (3v + 1)`, `g(v) = (v + 2)¹⁰`. -/
theorem cf_v_mul_three_v_add_one_pow10 :
    ramanujanLimit (fun v ↦ v * (3 * v + 1)) (fun v ↦ (v + 2) ^ 10) =
      (-512 * (-18711 * (-2 * (1307738292800 * realZeta 3 + 529342480000 * realZeta 5 +
        106368000000 * realZeta 7 + 8800000000 * realZeta 9 + 55119052506237 + 1162261467 *
        Real.log 6) + 2324522934 * Real.log 2 - 1162261467 * Real.log 3) + 7249024769679 *
        Real.pi * Real.sqrt 3 + (-800000000 * Real.pi ^ 10 - 317671200000 * Real.pi ^ 8 -
        37028146320000 * Real.pi ^ 6 - 2609348019339600 * Real.pi ^ 4 - 187811501659121340 *
        Real.pi ^ 2)) / 60908203125) ∧
      0 < ramanujanLimit (fun v ↦ v * (3 * v + 1)) (fun v ↦ (v + 2) ^ 10) ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ v * (3 * v + 1)) (fun v ↦ (v + 2) ^ 10)).dens n /
          (ramanujanRealGCF (fun v ↦ v * (3 * v + 1)) (fun v ↦ (v + 2) ^ 10)).nums n)
        atTop (nhds
          (-512 * (-18711 * (-2 * (1307738292800 * realZeta 3 + 529342480000 * realZeta 5 +
            106368000000 * realZeta 7 + 8800000000 * realZeta 9 + 55119052506237 + 1162261467 *
            Real.log 6) + 2324522934 * Real.log 2 - 1162261467 * Real.log 3) + 7249024769679 *
            Real.pi * Real.sqrt 3 + (-800000000 * Real.pi ^ 10 - 317671200000 * Real.pi ^ 8 -
            37028146320000 * Real.pi ^ 6 - 2609348019339600 * Real.pi ^ 4 - 187811501659121340
            * Real.pi ^ 2)) / 60908203125)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ v * (3 * v + 1)) (fun v ↦ (v + 2) ^ 10)).convs
        atTop (nhds
          (-512 * (-18711 * (-2 * (1307738292800 * realZeta 3 + 529342480000 * realZeta 5 +
            106368000000 * realZeta 7 + 8800000000 * realZeta 9 + 55119052506237 + 1162261467 *
            Real.log 6) + 2324522934 * Real.log 2 - 1162261467 * Real.log 3) + 7249024769679 *
            Real.pi * Real.sqrt 3 + (-800000000 * Real.pi ^ 10 - 317671200000 * Real.pi ^ 8 -
            37028146320000 * Real.pi ^ 6 - 2609348019339600 * Real.pi ^ 4 - 187811501659121340
            * Real.pi ^ 2)) / 60908203125)⁻¹) := by
  exact bridge_of_hasSum_pos (by norm_num) (fun n ↦ by positivity) (fun n ↦ by positivity)
    hasSum_v_mul_three_v_add_one_pow10

/-- Series evaluation for `f(v) = -2v` and `g(v) = (v + 2)¹⁰`. -/
theorem hasSum_neg_two_v_pow10 :
    HasSum (ramanujanTerm (fun v ↦ -2 * v) (fun v ↦ (v + 2) ^ 10))
      (-3072 * (106154 * realZeta 3 + 42664 * realZeta 5 + 8352 * realZeta 7 +
          640 * realZeta 9 + 10269357) +
        262144 * Real.pi ^ 10 / 31185 + 950272 * Real.pi ^ 8 / 225 +
        18661376 * Real.pi ^ 6 / 35 + 581261312 * Real.pi ^ 4 / 15 +
        2814203392 * Real.pi ^ 2) := by
  have hw := (hasSum_lin_inv_pow10_pow10 (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mul_left (-524288)
  convert hw using 1
  · ext n
    rw [ramanujanTerm_def, show ((n : ℝ) + 1) + 2 = (n : ℝ) + 3 by ring]
    field_simp; ring
  · dsimp only [linPow10Val, shiftTwoVal, shiftThreeVal]
    rw [show (1 : ℝ) / 1 = 1 by norm_num, real_digamma_one, real_digamma_two, real_digamma_three,
      realZeta_two, realZeta_four, realZeta_six, realZeta_eight, realZeta_ten]; ring

/-- Negativity and continued-fraction convergence for `f(v) = -2v`, `g(v) = (v + 2)¹⁰`. -/
theorem cf_neg_two_v_pow10 :
    ramanujanLimit (fun v ↦ -2 * v) (fun v ↦ (v + 2) ^ 10) =
      (-3072 * (106154 * realZeta 3 + 42664 * realZeta 5 + 8352 * realZeta 7 + 640 * realZeta 9
        + 10269357) + 262144 * Real.pi ^ 10 / 31185 + 950272 * Real.pi ^ 8 / 225 + 18661376 *
        Real.pi ^ 6 / 35 + 581261312 * Real.pi ^ 4 / 15 + 2814203392 * Real.pi ^ 2) ∧
      ramanujanLimit (fun v ↦ -2 * v) (fun v ↦ (v + 2) ^ 10) < 0 ∧
      Tendsto (fun n : ℕ ↦
        (ramanujanRealGCF (fun v ↦ -2 * v) (fun v ↦ (v + 2) ^ 10)).dens n /
          (ramanujanRealGCF (fun v ↦ -2 * v) (fun v ↦ (v + 2) ^ 10)).nums n)
        atTop (nhds
          (-3072 * (106154 * realZeta 3 + 42664 * realZeta 5 + 8352 * realZeta 7 + 640 *
            realZeta 9 + 10269357) + 262144 * Real.pi ^ 10 / 31185 + 950272 * Real.pi ^ 8 / 225
            + 18661376 * Real.pi ^ 6 / 35 + 581261312 * Real.pi ^ 4 / 15 + 2814203392 * Real.pi
            ^ 2)) ∧
      Tendsto (ramanujanRealGCF (fun v ↦ -2 * v) (fun v ↦ (v + 2) ^ 10)).convs
        atTop (nhds
          (-3072 * (106154 * realZeta 3 + 42664 * realZeta 5 + 8352 * realZeta 7 + 640 *
            realZeta 9 + 10269357) + 262144 * Real.pi ^ 10 / 31185 + 950272 * Real.pi ^ 8 / 225
            + 18661376 * Real.pi ^ 6 / 35 + 581261312 * Real.pi ^ 4 / 15 + 2814203392 * Real.pi
            ^ 2)⁻¹) := by
  exact bridge_of_hasSum_neg (by norm_num)
    (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (fun n ↦ by positivity)
    hasSum_neg_two_v_pow10

end Papers.arxiv_2211_01058

