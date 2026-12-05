module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Suzuki, Anh T. Tran, "Genera and
   crossing numbers of $2$-bridge knots", arXiv:2204.09238 (v1),
   https://arxiv.org/abs/2204.09238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09238.EvenCrossings
public import Papers.arxiv_2204_09238.OddCrossings
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Counts, Total Genera, and Average Genus of $2$-Bridge Knots

This module assembles the main results of Masaaki Suzuki and Anh T. Tran, *Genera and crossing
numbers of $2$-bridge knots* (`arXiv:2204.09238v1`), combining the even and odd crossing number
evaluations into unified formulas and asymptotic limits, using only standard Lean axioms.

## Main results

* `theorem_2_1_ernst_sumners`: the Ernst–Sumners formula for the total count $TK(c)$ of
  $2$-bridge knots with crossing number $c \ge 3$ (Theorem 2.1).
* `TK_pos`, `TK_real_ne_zero`: positivity and nonvanishing of $TK(c)$ for all $c \ge 3$.
* `proposition_3_1_total_genus`: exact piecewise formula for the total genus $TG(c)$ for all
  $c \ge 3$ (Proposition 3.1).
* `theorem_1_avg_genus`: exact piecewise formula for the average genus $\overline{g}_c$ for all
  $c \ge 3$ (Theorem 1, Section 4).
* `theorem_1_oblique_asymptote`: convergence of $\overline{g}_c - (\frac{1}{4} c + \frac{1}{12})$
  to $0$ as $c \to \infty$ (Theorem 1).
* `theorem_1_asymptotic_ratio`: asymptotic equivalence
  $\overline{g}_c / (\frac{1}{4} c + \frac{1}{12}) \to 1$ as $c \to \infty$ (Theorem 1).
-/

namespace Papers.arxiv_2204_09238

public section

/-! ### Private arithmetic and growth helpers -/

private theorem nat_sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc
      (m + 1) ^ 2 ≤ 2 * m ^ 2 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private theorem real_sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
  exact_mod_cast nat_sq_le_two_pow hn

private theorem two_pow_sub_four_ge_sq {c : ℕ} (hc : 5 ≤ c) :
    (c : ℝ) ^ 2 ≤ (2 : ℝ) ^ c - 4 := by
  have h1 : 4 ≤ c - 1 := by omega
  have hsq : ((c - 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (c - 1) := real_sq_le_two_pow h1
  have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
  have hpow : (2 : ℝ) ^ c = 2 * (2 : ℝ) ^ (c - 1) := by
    have hsub : c = (c - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ']
  have hc_real : (5 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  rw [hcast] at hsq
  nlinarith

/-! ### Ernst–Sumners knot count formula -/

/-- The Ernst–Sumners piecewise formula for the number of $2$-bridge knots with crossing number
`c ≥ 3`. -/
theorem theorem_2_1_ernst_sumners {c : ℕ} (hc : 3 ≤ c) :
    (TK c : ℝ) =
      if c % 2 = 0 then ((2 : ℝ) ^ (c - 2) - 1) / 3
      else if c % 4 = 1 then ((2 : ℝ) ^ (c - 2) + (2 : ℝ) ^ ((c - 1) / 2)) / 3
      else ((2 : ℝ) ^ (c - 2) + (2 : ℝ) ^ ((c - 1) / 2) + 2) / 3 := by
  split_ifs with h0 h1
  · set k := c / 2
    have hc_eq : c = 2 * k := by omega
    have hk : 2 ≤ k := by omega
    rw [hc_eq]
    exact TK_even_real hk
  · set n := c / 4
    have hc_eq : c = 4 * n + 1 := by omega
    have hn : 1 ≤ n := by omega
    have hsub : 4 * n + 1 - 2 = 4 * n - 1 := by omega
    have hdiv : (4 * n + 1 - 1) / 2 = 2 * n := by omega
    rw [hc_eq, hsub, hdiv]
    exact TK_mod4_one_real hn
  · set n := c / 4
    have hc_eq : c = 4 * n + 3 := by omega
    have hsub : 4 * n + 3 - 2 = 4 * n + 1 := by omega
    have hdiv : (4 * n + 3 - 1) / 2 = 2 * n + 1 := by omega
    rw [hc_eq, hsub, hdiv]
    exact TK_mod4_three_real n

/-- Positivity of the $2$-bridge knot count `TK c` for all `c ≥ 3`. -/
theorem TK_pos {c : ℕ} (hc : 3 ≤ c) : 0 < TK c := by
  have hreal : (0 : ℝ) < (TK c : ℝ) := by
    rw [theorem_2_1_ernst_sumners hc]
    split_ifs with h0 h1
    · have h2 : 2 ≤ c - 2 := by omega
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (c - 2) := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (c - 2) := pow_le_pow_right₀ (by norm_num) h2
      linarith
    · positivity
    · positivity
  exact Nat.cast_pos.mp hreal

/-- Nonvanishing of `(TK c : ℝ)` for all `c ≥ 3`. -/
theorem TK_real_ne_zero {c : ℕ} (hc : 3 ≤ c) : (TK c : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (TK_pos hc))

/-! ### Total genus formula -/

/-- Exact piecewise formula for the sum of genera `TG c` of all $2$-bridge knots with crossing
number `c ≥ 3`. -/
theorem proposition_3_1_total_genus {c : ℕ} (hc : 3 ≤ c) :
    (TG c : ℝ) =
      if c % 2 = 0 then ((3 * (c : ℝ) + 1) * (2 : ℝ) ^ (c - 2) - 16) / 36
      else if c % 4 = 1 then
        ((3 * (c : ℝ) + 1) * (2 : ℝ) ^ (c - 2) +
          (3 * (c : ℝ) + 5) * (2 : ℝ) ^ ((c - 1) / 2) + 8) / 36
      else
        ((3 * (c : ℝ) + 1) * (2 : ℝ) ^ (c - 2) +
          (3 * (c : ℝ) + 5) * (2 : ℝ) ^ ((c - 1) / 2) + 24) / 36 := by
  split_ifs with h0 h1
  · set k := c / 2
    have hc_eq : c = 2 * k := by omega
    have hk : 2 ≤ k := by omega
    rw [hc_eq]
    exact TG_even_real hk
  · set n := c / 4
    have hc_eq : c = 4 * n + 1 := by omega
    have hn : 1 ≤ n := by omega
    have hsub : 4 * n + 1 - 2 = 4 * n - 1 := by omega
    have hdiv : (4 * n + 1 - 1) / 2 = 2 * n := by omega
    rw [hc_eq, hsub, hdiv]
    exact TG_mod4_one_real hn
  · set n := c / 4
    have hc_eq : c = 4 * n + 3 := by omega
    have hsub : 4 * n + 3 - 2 = 4 * n + 1 := by omega
    have hdiv : (4 * n + 3 - 1) / 2 = 2 * n + 1 := by omega
    rw [hc_eq, hsub, hdiv]
    exact TG_mod4_three_real n

/-! ### Average genus formula -/

/-- Exact piecewise closed form for the average genus `avgGenus c` of $2$-bridge knots with
crossing number `c ≥ 3`. -/
theorem theorem_1_avg_genus {c : ℕ} (hc : 3 ≤ c) :
    avgGenus c =
      if c % 2 = 0 then
        (1 / 4 : ℝ) * c + 1 / 12 + ((c : ℝ) - 5) / ((2 : ℝ) ^ c - 4)
      else if c % 4 = 1 then
        (1 / 4 : ℝ) * c + 1 / 12 + 1 / (3 * (2 : ℝ) ^ ((c - 3) / 2))
      else
        (1 / 4 : ℝ) * c + 1 / 12 +
          ((2 : ℝ) ^ ((c + 1) / 2) - 3 * (c : ℝ) + 11) /
            (12 * ((2 : ℝ) ^ (c - 3) + (2 : ℝ) ^ ((c - 3) / 2) + 1)) := by
  have havg : avgGenus c = (TG c : ℝ) / (TK c : ℝ) := congr_fun avgGenus_def c
  rw [havg, proposition_3_1_total_genus hc, theorem_2_1_ernst_sumners hc]
  split_ifs with h0 h1
  · set a : ℝ := (2 : ℝ) ^ (c - 2)
    have h2c : (2 : ℝ) ^ c = 4 * a := by
      have hexp : c = (c - 2) + 2 := by omega
      conv_lhs => rw [hexp, pow_add]
      ring
    have ha_ge : (4 : ℝ) ≤ a := by
      have h2 : 2 ≤ c - 2 := by omega
      calc
        (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (c - 2) := pow_le_pow_right₀ (by norm_num) h2
    have hden1 : a - 1 ≠ 0 := by linarith
    have hden2 : (2 : ℝ) ^ c - 4 ≠ 0 := by linarith
    rw [h2c]
    field_simp
    ring
  · set a : ℝ := (2 : ℝ) ^ ((c - 3) / 2)
    have ha_pos : 0 < a := by positivity
    have hpow1 : (2 : ℝ) ^ ((c - 1) / 2) = 2 * a := by
      have hexp : (c - 1) / 2 = (c - 3) / 2 + 1 := by omega
      rw [hexp, pow_succ']
    have hpow2 : (2 : ℝ) ^ (c - 2) = 2 * a ^ 2 := by
      have hexp : c - 2 = 2 * ((c - 3) / 2) + 1 := by omega
      rw [hexp, pow_succ', mul_comm 2 ((c - 3) / 2), pow_mul]
    rw [hpow1, hpow2]
    have hden : 2 * a ^ 2 + 2 * a ≠ 0 := by positivity
    field_simp
    ring
  · set b : ℝ := (2 : ℝ) ^ ((c - 3) / 2)
    have hb_pos : 0 < b := by positivity
    have hpow1 : (2 : ℝ) ^ ((c - 1) / 2) = 2 * b := by
      have hexp : (c - 1) / 2 = (c - 3) / 2 + 1 := by omega
      rw [hexp, pow_succ']
    have hpow2 : (2 : ℝ) ^ ((c + 1) / 2) = 4 * b := by
      have hexp : (c + 1) / 2 = (c - 3) / 2 + 2 := by omega
      rw [hexp, pow_add]
      ring
    have hpow3 : (2 : ℝ) ^ (c - 3) = b ^ 2 := by
      have hexp : c - 3 = 2 * ((c - 3) / 2) := by omega
      rw [hexp, mul_comm 2 ((c - 3) / 2), pow_mul]
    have hpow4 : (2 : ℝ) ^ (c - 2) = 2 * b ^ 2 := by
      have hexp : c - 2 = (c - 3) + 1 := by omega
      rw [hexp, pow_succ', hpow3]
    rw [hpow1, hpow2, hpow3, hpow4]
    have hden1 : 2 * b ^ 2 + 2 * b + 2 ≠ 0 := by positivity
    have hden2 : b ^ 2 + b + 1 ≠ 0 := by positivity
    field_simp
    ring

/-! ### Oblique asymptote and asymptotic equivalence -/

private theorem avgGenus_sub_line_bounds {c : ℕ} (hc : 16 ≤ c) :
    0 ≤ avgGenus c - ((1 / 4 : ℝ) * c + 1 / 12) ∧
      avgGenus c - ((1 / 4 : ℝ) * c + 1 / 12) ≤ 1 / (c : ℝ) := by
  have hc3 : 3 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hc_real : (16 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  rw [theorem_1_avg_genus hc3]
  split_ifs with h0 h1
  · rw [add_sub_cancel_left]
    have hden : (c : ℝ) ^ 2 ≤ (2 : ℝ) ^ c - 4 := two_pow_sub_four_ge_sq (by omega)
    have hden_pos : 0 < (2 : ℝ) ^ c - 4 := by nlinarith
    constructor
    · exact div_nonneg (by linarith) hden_pos.le
    · rw [div_le_div_iff₀ hden_pos hc_pos]
      nlinarith
  · rw [add_sub_cancel_left]
    set m := (c - 3) / 2
    have hm4 : 4 ≤ m := by omega
    have h4m : c ≤ 4 * m := by omega
    have hsq : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := real_sq_le_two_pow hm4
    have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have h4m_real : (c : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast h4m
    have hpow_ge : (c : ℝ) ≤ (2 : ℝ) ^ m := by nlinarith
    have hden_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ m := by positivity
    constructor
    · positivity
    · rw [div_le_div_iff₀ hden_pos hc_pos]
      linarith
  · rw [add_sub_cancel_left]
    set m := (c - 3) / 2
    set b : ℝ := (2 : ℝ) ^ m
    have hb_pos : 0 < b := by positivity
    have hm4 : 4 ≤ m := by omega
    have h4m : c ≤ 4 * m := by omega
    have hsq : (m : ℝ) ^ 2 ≤ b := real_sq_le_two_pow hm4
    have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have h4m_real : (c : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast h4m
    have hb_ge_c : (c : ℝ) ≤ b := by nlinarith
    have hpow2 : (2 : ℝ) ^ ((c + 1) / 2) = 4 * b := by
      have hexp : (c + 1) / 2 = m + 2 := by omega
      rw [hexp, pow_add]
      ring
    have hpow3 : (2 : ℝ) ^ (c - 3) = b ^ 2 := by
      have hexp : c - 3 = 2 * m := by omega
      rw [hexp, mul_comm 2 m, pow_mul]
    rw [hpow2, hpow3]
    have hden_pos : (0 : ℝ) < 12 * (b ^ 2 + b + 1) := by positivity
    constructor
    · exact div_nonneg (by linarith) hden_pos.le
    · rw [div_le_div_iff₀ hden_pos hc_pos]
      nlinarith

/-- Convergence of `avgGenus c - ((1 / 4) * c + 1 / 12)` to `0` as `c → ∞`. -/
theorem theorem_1_oblique_asymptote :
    Filter.Tendsto (fun c : ℕ ↦ avgGenus c - ((1 / 4 : ℝ) * c + 1 / 12))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
  · exact Filter.eventually_atTop.mpr ⟨16, fun c hc ↦ (avgGenus_sub_line_bounds hc).1⟩
  · exact Filter.eventually_atTop.mpr ⟨16, fun c hc ↦ (avgGenus_sub_line_bounds hc).2⟩

/-- Asymptotic equivalence `avgGenus c / ((1 / 4) * c + 1 / 12) → 1` as `c → ∞`. -/
theorem theorem_1_asymptotic_ratio :
    Filter.Tendsto (fun c : ℕ ↦ avgGenus c / ((1 / 4 : ℝ) * c + 1 / 12))
      Filter.atTop (nhds 1) := by
  have hupper : Filter.Tendsto (fun c : ℕ ↦ (1 : ℝ) + 1 / (c : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨16, fun c hc ↦ ?_⟩
    have hb := avgGenus_sub_line_bounds hc
    have hlin_pos : (0 : ℝ) < (1 / 4 : ℝ) * c + 1 / 12 := by positivity
    rw [le_div_iff₀ hlin_pos]
    linarith
  · refine Filter.eventually_atTop.mpr ⟨16, fun c hc ↦ ?_⟩
    have hb := avgGenus_sub_line_bounds hc
    have hc_real : (16 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hlin_pos : (0 : ℝ) < (1 / 4 : ℝ) * c + 1 / 12 := by positivity
    have hlin_ge_one : (1 : ℝ) ≤ (1 / 4 : ℝ) * c + 1 / 12 := by linarith
    have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
    rw [div_le_iff₀ hlin_pos]
    nlinarith

end

end Papers.arxiv_2204_09238
