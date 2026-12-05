module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Zhang, Jingyi Shi, "Asymptotic
   Normality for Plug-in Estimators of Generalized Shannon's Entropy", arXiv:2205.01022 (v1),
   https://arxiv.org/abs/2205.01022, DOI: https://doi.org/10.3390/e24050683. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01022.Empirical
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Elementary Analytic Bounds and Empirical L2 Concentration Helpers

This module provides elementary Taylor remainder bounds for `x ↦ x ^ m` and `x ↦ x ^ m * log x`
on `[0, 1]` together with empirical L2 concentration and convergence-in-probability helpers used
in the direct linearization and variance consistency proofs for plug-in Generalized Shannon's
Entropy (`arXiv:2205.01022v1`), proved unconditionally under standard Lean axioms.
-/

namespace Papers.arxiv_2205_01022

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

public section

/-! ### Elementary Analytic Bounds for Direct Linearization -/

/-- Second-order Taylor remainder bound for `x ↦ x ^ m` on `[0, 1]`. -/
lemma abs_pow_sub_linear_le {m : ℕ} (hm : 1 ≤ m) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |y ^ m - x ^ m - (m : ℝ) * x ^ (m - 1) * (y - x)| ≤ (m : ℝ) ^ 2 * (y - x) ^ 2 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [sq_nonneg]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hih := ih hk1
      have hid : y ^ (k + 1) - x ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x ^ k * (y - x) =
          y * (y ^ k - x ^ k - (k : ℝ) * x ^ (k - 1) * (y - x)) +
            (k : ℝ) * x ^ (k - 1) * (y - x) ^ 2 := by
        have hxpow : x ^ k = x * x ^ (k - 1) := by
          cases k with
          | zero => omega
          | succ j => simp [pow_succ']
        push_cast
        rw [pow_succ', pow_succ', hxpow]
        ring
      have hxk : x ^ (k - 1) ≤ 1 := pow_le_one₀ hx0 hx1
      simp only [Nat.add_sub_cancel]
      rw [hid]
      calc |y * (y ^ k - x ^ k - (k : ℝ) * x ^ (k - 1) * (y - x)) +
              (k : ℝ) * x ^ (k - 1) * (y - x) ^ 2|
          ≤ |y * (y ^ k - x ^ k - (k : ℝ) * x ^ (k - 1) * (y - x))| +
              |(k : ℝ) * x ^ (k - 1) * (y - x) ^ 2| := abs_add_le _ _
        _ = y * |y ^ k - x ^ k - (k : ℝ) * x ^ (k - 1) * (y - x)| +
              (k : ℝ) * x ^ (k - 1) * (y - x) ^ 2 := by
            rw [abs_mul, abs_of_nonneg hy0,
              abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx0 _))
                (sq_nonneg _))]
        _ ≤ 1 * ((k : ℝ) ^ 2 * (y - x) ^ 2) + (k : ℝ) * 1 * (y - x) ^ 2 := by
            gcongr
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (y - x) ^ 2 := by
            push_cast
            nlinarith [sq_nonneg (y - x), Nat.cast_nonneg (α := ℝ) k]

/-- Standard lower bound `1 - t⁻¹ ≤ log t` for `t > 0`. -/
lemma one_sub_inv_le_log {t : ℝ} (ht : 0 < t) : 1 - t⁻¹ ≤ Real.log t := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  linarith

/-- Purely algebraic Taylor remainder bound for `g_2(x) = x ^ 2 * log x` on `[0, 1]`. -/
private lemma abs_sq_log_sub_linear_le {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hM : 0 < max x y) :
    |y ^ 2 * Real.log y - x ^ 2 * Real.log x - (2 * x * Real.log x + x) * (y - x)| ≤
      (2 + |Real.log (max x y)|) * (y - x) ^ 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · have hypos : 0 < y := by simpa [max_eq_right hy0] using hM
    rw [max_eq_right hy0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, mul_zero, add_zero,
      abs_mul, abs_of_nonneg (sq_nonneg y)]
    nlinarith [sq_nonneg y, abs_nonneg (Real.log y)]
  · rcases eq_or_lt_of_le hy0 with rfl | hypos
    · rw [max_eq_left hx0]
      have hsimp : (0 : ℝ) ^ 2 * Real.log 0 - x ^ 2 * Real.log x -
          (2 * x * Real.log x + x) * (0 - x) = x ^ 2 * (Real.log x + 1) := by ring
      rw [hsimp, abs_mul, abs_of_nonneg (sq_nonneg x), zero_sub, neg_sq]
      have htri : |Real.log x + 1| ≤ 2 + |Real.log x| := by
        calc |Real.log x + 1| ≤ |Real.log x| + |1| := abs_add_le _ _
          _ ≤ 2 + |Real.log x| := by norm_num; linarith
      nlinarith [sq_nonneg x]
    · rcases le_total x y with hxy | hyx
      · rw [max_eq_right hxy]
        set t : ℝ := x / y
        have ht0 : 0 < t := div_pos hxpos hypos
        have ht1 : t ≤ 1 := (div_le_one hypos).mpr hxy
        have hx_eq : x = t * y := (div_mul_cancel₀ x hypos.ne').symm
        have hlogx : Real.log x = Real.log t + Real.log y := by
          rw [hx_eq, Real.log_mul ht0.ne' hypos.ne']
        have hid : y ^ 2 * Real.log y - x ^ 2 * Real.log x -
            (2 * x * Real.log x + x) * (y - x) =
            (y - x) ^ 2 * Real.log y + y ^ 2 * (-t * (2 - t) * Real.log t - t * (1 - t)) := by
          rw [hlogx, hx_eq]; ring
        have hlog_ub : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
        have hlog_lb : 1 - t⁻¹ ≤ Real.log t := one_sub_inv_le_log ht0
        have hA_nonneg : 0 ≤ -t * (2 - t) * Real.log t - t * (1 - t) := by
          have h1 : t * (2 - t) * Real.log t ≤ t * (2 - t) * (t - 1) :=
            mul_le_mul_of_nonneg_left hlog_ub (by nlinarith)
          nlinarith [sq_nonneg (1 - t)]
        have hA_le : -t * (2 - t) * Real.log t - t * (1 - t) ≤ 2 * (1 - t) ^ 2 := by
          have h1 : t * (2 - t) * (1 - t⁻¹) ≤ t * (2 - t) * Real.log t :=
            mul_le_mul_of_nonneg_left hlog_lb (by nlinarith)
          have h2 : t * (2 - t) * (1 - t⁻¹) = (2 - t) * (t - 1) := by
            field_simp [ht0.ne']
          rw [h2] at h1
          nlinarith
        have hyx_sq : y ^ 2 * (1 - t) ^ 2 = (y - x) ^ 2 := by rw [hx_eq]; ring
        rw [hid]
        calc |(y - x) ^ 2 * Real.log y + y ^ 2 * (-t * (2 - t) * Real.log t - t * (1 - t))|
            ≤ |(y - x) ^ 2 * Real.log y| +
                |y ^ 2 * (-t * (2 - t) * Real.log t - t * (1 - t))| := abs_add_le _ _
          _ = (y - x) ^ 2 * |Real.log y| +
                y ^ 2 * (-t * (2 - t) * Real.log t - t * (1 - t)) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (y - x)), abs_mul,
                abs_of_nonneg (sq_nonneg y), abs_of_nonneg hA_nonneg]
          _ ≤ (y - x) ^ 2 * |Real.log y| + y ^ 2 * (2 * (1 - t) ^ 2) := by
              gcongr
          _ = (2 + |Real.log y|) * (y - x) ^ 2 := by
              rw [← mul_assoc, mul_comm (y ^ 2) 2, mul_assoc, hyx_sq]; ring
      · rw [max_eq_left hyx]
        set u : ℝ := y / x
        have hu0 : 0 < u := div_pos hypos hxpos
        have hu1 : u ≤ 1 := (div_le_one hxpos).mpr hyx
        have hy_eq : y = u * x := (div_mul_cancel₀ y hxpos.ne').symm
        have hlogy : Real.log y = Real.log u + Real.log x := by
          rw [hy_eq, Real.log_mul hu0.ne' hxpos.ne']
        have hid : y ^ 2 * Real.log y - x ^ 2 * Real.log x -
            (2 * x * Real.log x + x) * (y - x) =
            (y - x) ^ 2 * Real.log x + x ^ 2 * (u ^ 2 * Real.log u + (1 - u)) := by
          rw [hlogy, hy_eq]; ring
        have hlog_ub : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
        have hlog_lb : 1 - u⁻¹ ≤ Real.log u := one_sub_inv_le_log hu0
        have hB_nonneg : 0 ≤ u ^ 2 * Real.log u + (1 - u) := by
          have h1 : u ^ 2 * (1 - u⁻¹) ≤ u ^ 2 * Real.log u :=
            mul_le_mul_of_nonneg_left hlog_lb (sq_nonneg u)
          have h2 : u ^ 2 * (1 - u⁻¹) = u ^ 2 - u := by field_simp [hu0.ne']
          rw [h2] at h1
          nlinarith [sq_nonneg (1 - u)]
        have hB_le : u ^ 2 * Real.log u + (1 - u) ≤ 2 * (1 - u) ^ 2 := by
          have h1 : u ^ 2 * Real.log u ≤ u ^ 2 * (u - 1) :=
            mul_le_mul_of_nonneg_left hlog_ub (sq_nonneg u)
          nlinarith [sq_nonneg (1 - u)]
        have hyx_sq : x ^ 2 * (1 - u) ^ 2 = (y - x) ^ 2 := by rw [hy_eq]; ring
        rw [hid]
        calc |(y - x) ^ 2 * Real.log x + x ^ 2 * (u ^ 2 * Real.log u + (1 - u))|
            ≤ |(y - x) ^ 2 * Real.log x| +
                |x ^ 2 * (u ^ 2 * Real.log u + (1 - u))| := abs_add_le _ _
          _ = (y - x) ^ 2 * |Real.log x| +
                x ^ 2 * (u ^ 2 * Real.log u + (1 - u)) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (y - x)), abs_mul,
                abs_of_nonneg (sq_nonneg x), abs_of_nonneg hB_nonneg]
          _ ≤ (y - x) ^ 2 * |Real.log x| + x ^ 2 * (2 * (1 - u) ^ 2) := by
              gcongr
          _ = (2 + |Real.log x|) * (y - x) ^ 2 := by
              rw [← mul_assoc, mul_comm (x ^ 2) 2, mul_assoc, hyx_sq]; ring

/-- Continuity of `t ↦ t ^ k * log t` on `ℝ` for `k ≥ 1`. -/
lemma continuous_pow_mul_log {k : ℕ} (hk : 1 ≤ k) :
    Continuous (fun t : ℝ ↦ t ^ k * Real.log t) := by
  have heq : (fun t : ℝ ↦ t ^ k * Real.log t) = fun t ↦ t ^ (k - 1) * (t * Real.log t) := by
    ext t
    cases k with
    | zero => omega
    | succ j => simp [pow_succ, mul_assoc]
  rw [heq]
  exact (continuous_pow (k - 1)).mul Real.continuous_mul_log

/-- Derivative of `s ↦ s ^ k * log s` at any nonzero `t` for `k ≥ 1`. -/
lemma hasDerivAt_pow_mul_log {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s ^ k * Real.log s)
      ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log s) t⁻¹ t := Real.hasDerivAt_log ht
  have hmul : HasDerivAt (fun s : ℝ ↦ s ^ k * Real.log s)
      ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ k * t⁻¹) t := h1.mul h2
  have hsimp : (k : ℝ) * t ^ (k - 1) * Real.log t + t ^ k * t⁻¹ =
      (k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      rw [mul_assoc (t ^ j), mul_inv_cancel₀ ht, mul_one]
  simpa only [hsimp] using hmul

/-- Second-order Taylor remainder bound for `g_m(x) = x ^ m * log x` with `m ≥ 3` on `[0, 1]`. -/
private lemma abs_pow_log_sub_linear_le_ge_three {m : ℕ} (hm : 3 ≤ m) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |y ^ m * Real.log y - x ^ m * Real.log x -
        ((m : ℝ) * x ^ (m - 1) * Real.log x + x ^ (m - 1)) * (y - x)| ≤
      2 * (m : ℝ) ^ 2 * (y - x) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ m * Real.log t
  let g' : ℝ → ℝ := fun t ↦ (m : ℝ) * t ^ (m - 1) * Real.log t + t ^ (m - 1)
  let g'' : ℝ → ℝ := fun t ↦
    (m : ℝ) * ((m - 1 : ℕ) : ℝ) * t ^ (m - 2) * Real.log t + (2 * (m : ℝ) - 1) * t ^ (m - 2)
  have hg_cont : Continuous g := continuous_pow_mul_log (by omega)
  have hg'_cont : Continuous g' := by
    have h1 : Continuous (fun t : ℝ ↦ (m : ℝ) * (t ^ (m - 1) * Real.log t)) :=
      continuous_const.mul (continuous_pow_mul_log (by omega))
    have h2 : Continuous (fun t : ℝ ↦ t ^ (m - 1)) := continuous_pow (m - 1)
    have hsum : Continuous (fun t : ℝ ↦ (m : ℝ) * (t ^ (m - 1) * Real.log t) + t ^ (m - 1)) :=
      h1.add h2
    exact hsum.congr fun t ↦ by simp [g', mul_assoc]
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
    hasDerivAt_pow_mul_log (by omega) ht.1.ne'
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1 := (hasDerivAt_pow_mul_log (k := m - 1) (by omega) ht.1.ne').const_mul (m : ℝ)
    have h2 := hasDerivAt_pow (m - 1) t
    have hsum := h1.add h2
    have hsub : m - 1 - 1 = m - 2 := by omega
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ m by omega)
    have hfn : ((fun y : ℝ ↦ (m : ℝ) * (y ^ (m - 1) * Real.log y)) +
        fun x : ℝ ↦ x ^ (m - 1)) = g' := by
      ext s; simp [g', mul_assoc]
    have hval : (m : ℝ) * (((m - 1 : ℕ) : ℝ) * t ^ (m - 1 - 1) * Real.log t + t ^ (m - 1 - 1)) +
        ((m - 1 : ℕ) : ℝ) * t ^ (m - 1 - 1) = g'' t := by
      simp only [g'', hsub, hm1_cast]; ring
    rw [hfn, hval] at hsum
    exact hsum
  have hg''_bound : ∀ d ∈ Set.Ioo (0 : ℝ) 1, |g'' d| ≤ 2 * (m : ℝ) ^ 2 := fun d hd ↦ by
    have hd0 : 0 < d := hd.1
    have hd1 : d ≤ 1 := hd.2.le
    have hpow1 : d ^ (m - 2) ≤ d := by
      calc d ^ (m - 2) ≤ d ^ 1 := pow_le_pow_of_le_one hd0.le hd1 (by omega)
        _ = d := pow_one d
    have hpow_le1 : d ^ (m - 2) ≤ 1 := hpow1.trans hd1
    have hlog_neg : Real.log d ≤ 0 := Real.log_nonpos hd0.le hd1
    have hdlog : d * (-Real.log d) ≤ 2 := by
      have h1 := negMulLog_le_two_mul_sqrt hd0.le hd1
      rw [Real.negMulLog, neg_mul] at h1
      linarith [Real.sqrt_le_one.mpr hd1]
    have h1 : d ^ (m - 2) * (-Real.log d) ≤ 2 :=
      (mul_le_mul_of_nonneg_right hpow1 (neg_nonneg.mpr hlog_neg)).trans hdlog
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ m by omega)
    have hm2_nonneg : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc |g'' d|
        ≤ |(m : ℝ) * ((m - 1 : ℕ) : ℝ) * d ^ (m - 2) * Real.log d| +
            |(2 * (m : ℝ) - 1) * d ^ (m - 2)| := abs_add_le _ _
      _ = (m : ℝ) * ((m - 1 : ℕ) : ℝ) * (d ^ (m - 2) * (-Real.log d)) +
            (2 * (m : ℝ) - 1) * d ^ (m - 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
            abs_of_nonneg (Nat.cast_nonneg (m - 1)), abs_of_nonneg (pow_nonneg hd0.le _),
            abs_of_nonpos hlog_neg, abs_mul, abs_of_nonneg hm2_nonneg,
            abs_of_nonneg (pow_nonneg hd0.le _), mul_assoc]
      _ ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) * 2 + (2 * (m : ℝ) - 1) * 1 := by gcongr
      _ ≤ 2 * (m : ℝ) ^ 2 := by rw [hm1_cast]; nlinarith
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
      ∀ (x0 : ℝ), (x0 = a ∨ x0 = b) →
      |g b - g a - g' x0 * (b - a)| ≤ 2 * (m : ℝ) ^ 2 * (b - a) ^ 2 := by
    intro a b ha hab hb x0 hx0_eq
    obtain ⟨c, hc, hcg⟩ := exists_hasDerivAt_eq_slope g g' hab hg_cont.continuousOn
      fun t ht ↦ hg_deriv t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
    have hdiff : g b - g a - g' x0 * (b - a) = (g' c - g' x0) * (b - a) := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
      have hgb : g b - g a = g' c * (b - a) := by
        rw [hcg, div_mul_cancel₀ _ hba]
      rw [hgb]; ring
    rw [hdiff, abs_mul]
    rcases hx0_eq with hx0_eq | hx0_eq
    · subst x0
      obtain ⟨d, hd, hdg⟩ := exists_hasDerivAt_eq_slope g' g'' hc.1 hg'_cont.continuousOn
        fun t ht ↦ hg'_deriv t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le (ht.2.trans hc.2) hb⟩
      have hca : c - a ≠ 0 := sub_ne_zero.mpr hc.1.ne'
      have hgc : g' c - g' a = g'' d * (c - a) := by rw [hdg, div_mul_cancel₀ _ hca]
      have hd_mem : d ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt ha hd.1, lt_of_lt_of_le (hd.2.trans hc.2) hb⟩
      rw [hgc, abs_mul, abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hab)]
      calc |g'' d| * (c - a) * (b - a)
          ≤ (2 * (m : ℝ) ^ 2) * (b - a) * (b - a) := by
            gcongr
            · linarith [hc.1]
            · exact hg''_bound d hd_mem
            · exact hc.2.le
        _ = 2 * (m : ℝ) ^ 2 * (b - a) ^ 2 := by ring
    · subst x0
      obtain ⟨d, hd, hdg⟩ := exists_hasDerivAt_eq_slope g' g'' hc.2 hg'_cont.continuousOn
        fun t ht ↦ hg'_deriv t ⟨lt_of_le_of_lt ha (hc.1.trans ht.1), lt_of_lt_of_le ht.2 hb⟩
      have hbc : b - c ≠ 0 := sub_ne_zero.mpr hc.2.ne'
      have hgc : g' c - g' b = -(g'' d * (b - c)) := by
        have h1 : g' b - g' c = g'' d * (b - c) := by rw [hdg, div_mul_cancel₀ _ hbc]
        linarith
      have hd_mem : d ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt ha (hc.1.trans hd.1), lt_of_lt_of_le hd.2 hb⟩
      rw [hgc, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hc.2), abs_of_pos (sub_pos.mpr hab)]
      calc |g'' d| * (b - c) * (b - a)
          ≤ (2 * (m : ℝ) ^ 2) * (b - a) * (b - a) := by
            gcongr
            · linarith [hc.2]
            · exact hg''_bound d hd_mem
            · exact hc.1.le
        _ = 2 * (m : ℝ) ^ 2 * (b - a) ^ 2 := by ring
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hstep hx0 hxy hy1 x (Or.inl rfl)
  · simp
  · have h := hstep hy0 hyx hx1 x (Or.inr rfl)
    have heq : |y ^ m * Real.log y - x ^ m * Real.log x -
        ((m : ℝ) * x ^ (m - 1) * Real.log x + x ^ (m - 1)) * (y - x)| =
        |g x - g y - g' x * (x - y)| := by
      rw [← abs_neg]; congr 1; dsimp [g, g']; ring
    rw [heq, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
    exact h

/-- Unified Taylor remainder bound for `g_m(x) = x ^ m * log x` (`m ≥ 2`) on `[0, 1]`. -/
private lemma abs_pow_log_sub_linear_le {m : ℕ} (hm : 2 ≤ m) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hM : 0 < max x y) :
    |y ^ m * Real.log y - x ^ m * Real.log x -
        ((m : ℝ) * x ^ (m - 1) * Real.log x + x ^ (m - 1)) * (y - x)| ≤
      (2 * (m : ℝ) ^ 2 + |Real.log (max x y)|) * (y - x) ^ 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have h := abs_sq_log_sub_linear_le hx0 hx1 hy0 hy1 hM
    have hsimp : ((2 : ℕ) : ℝ) * x ^ (2 - 1) * Real.log x + x ^ (2 - 1) =
        2 * x * Real.log x + x := by norm_num
    rw [hsimp]
    exact h.trans (by push_cast; nlinarith [sq_nonneg (y - x)])
  · exact (abs_pow_log_sub_linear_le_ge_three hm3 hx0 hx1 hy0 hy1).trans
      (by nlinarith [sq_nonneg (y - x), abs_nonneg (Real.log (max x y))])

/-- Small-mass bound: for `n ≥ 1` and `0 ≤ x ≤ 1 / n`, `x * (-Real.log x) ≤ (1 + Real.log n) / n`.
-/
private lemma mul_neg_log_le_of_le_inv {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx0 : 0 ≤ x) (hxn : x ≤ (n : ℝ)⁻¹) :
    x * (-Real.log x) ≤ (1 + Real.log (n : ℝ)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp only [Real.log_zero, neg_zero, mul_zero]; positivity
  · set u : ℝ := ((n : ℝ) * x)⁻¹
    have hnx_pos : 0 < (n : ℝ) * x := mul_pos hn_pos hxpos
    have hnx_le1 : (n : ℝ) * x ≤ 1 := by
      calc (n : ℝ) * x ≤ (n : ℝ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hxn hn_pos.le
        _ = 1 := mul_inv_cancel₀ hn_pos.ne'
    have hu1 : 1 ≤ u := one_le_inv₀ hnx_pos |>.mpr hnx_le1
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    have hlog_eq : -Real.log x = Real.log (n : ℝ) + Real.log u := by
      have hxinv : x⁻¹ = (n : ℝ) * u := by
        dsimp [u]; field_simp [hn_pos.ne', hxpos.ne']
      rw [← Real.log_inv, hxinv, Real.log_mul hn_pos.ne' hu_pos.ne']
    have hx_eq : x = ((n : ℝ) * u)⁻¹ := by
      dsimp [u]; field_simp [hn_pos.ne', hxpos.ne']
    have hlogu_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    have hterm1 : Real.log (n : ℝ) / ((n : ℝ) * u) ≤ Real.log (n : ℝ) / (n : ℝ) := by
      gcongr
      exact le_mul_of_one_le_right hn_pos.le hu1
    have hterm2 : Real.log u / ((n : ℝ) * u) ≤ 1 / (n : ℝ) := by
      calc Real.log u / ((n : ℝ) * u)
          ≤ u / ((n : ℝ) * u) := div_le_div_of_nonneg_right hlogu_le (by positivity)
        _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne', hu_pos.ne']
    rw [hlog_eq, hx_eq, inv_mul_eq_div, add_div, add_div]
    linarith

/-- Pointwise bound on the log-power Taylor remainder for every category `k` and sample size
`n ≥ 1`. -/
lemma abs_pow_log_rem_empProb_le {α Ω : Type*} [DecidableEq α]
    (p : PMF α) (Z : ℕ → Ω → α) {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) (ω : Ω) (k : α) :
    |(empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) - (prob p k) ^ m * Real.log (prob p k) -
        ((m : ℝ) * (prob p k) ^ (m - 1) * Real.log (prob p k) + (prob p k) ^ (m - 1)) *
          (empProb Z n ω k - prob p k)| ≤
      (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) * (empProb Z n ω k - prob p k) ^ 2 +
        (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hx0 : 0 ≤ prob p k := prob_nonneg p k
  have hx1 : prob p k ≤ 1 := prob_le_one p k
  have hy0 : 0 ≤ empProb Z n ω k := empProb_nonneg Z n ω k
  have hy1 : empProb Z n ω k ≤ 1 := empProb_le_one Z n ω k
  set M : ℝ := max (prob p k) (empProb Z n ω k)
  by_cases hM : (n : ℝ)⁻¹ ≤ M
  · have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr hn_pos) hM
    have hM_le1 : M ≤ 1 := max_le hx1 hy1
    have hlogM_abs : |Real.log M| ≤ Real.log (n : ℝ) := by
      rw [abs_of_nonpos (Real.log_nonpos hM_pos.le hM_le1)]
      have h1 := Real.log_le_log (inv_pos.mpr hn_pos) hM
      rw [Real.log_inv] at h1
      linarith
    have hbase := abs_pow_log_sub_linear_le hm hx0 hx1 hy0 hy1 hM_pos
    have hadd_nonneg : 0 ≤ (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := by
      positivity
    calc _ ≤ (2 * (m : ℝ) ^ 2 + |Real.log M|) * (empProb Z n ω k - prob p k) ^ 2 := hbase
      _ ≤ (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) * (empProb Z n ω k - prob p k) ^ 2 := by gcongr
      _ ≤ _ := le_add_of_nonneg_right hadd_nonneg
  · push Not at hM
    have hphat_lt : empProb Z n ω k < (n : ℝ)⁻¹ := lt_of_le_of_lt (le_max_right _ _) hM
    have hp_lt : prob p k < (n : ℝ)⁻¹ := lt_of_le_of_lt (le_max_left _ _) hM
    have hphat0 : empProb Z n ω k = 0 := by
      rw [empProb_def] at hphat_lt ⊢
      have hlt1 : (sampleCount Z n ω k : ℝ) < 1 := by
        rw [div_lt_iff₀ hn_pos, inv_mul_cancel₀ hn_pos.ne'] at hphat_lt
        exact hphat_lt
      have hnat : sampleCount Z n ω k = 0 := by
        have : sampleCount Z n ω k < 1 := by exact_mod_cast hlt1
        omega
      simp [hnat]
    have hpow_eq : (prob p k) ^ (m - 1) * prob p k = (prob p k) ^ m := by
      cases m with
      | zero => omega
      | succ j => simp [pow_succ]
    have hrem_eq : (empProb Z n ω k) ^ m * Real.log (empProb Z n ω k) -
        (prob p k) ^ m * Real.log (prob p k) -
        ((m : ℝ) * (prob p k) ^ (m - 1) * Real.log (prob p k) + (prob p k) ^ (m - 1)) *
          (empProb Z n ω k - prob p k) =
        ((m : ℝ) - 1) * ((prob p k) ^ m * Real.log (prob p k)) + (prob p k) ^ m := by
      rw [hphat0, zero_pow (by omega), zero_mul, zero_sub, zero_sub]
      calc -((prob p k) ^ m * Real.log (prob p k)) -
            ((m : ℝ) * (prob p k) ^ (m - 1) * Real.log (prob p k) + (prob p k) ^ (m - 1)) *
              -prob p k
          = -(prob p k) ^ m * Real.log (prob p k) +
              (m : ℝ) * ((prob p k) ^ (m - 1) * prob p k) * Real.log (prob p k) +
              (prob p k) ^ (m - 1) * prob p k := by ring
        _ = ((m : ℝ) - 1) * ((prob p k) ^ m * Real.log (prob p k)) + (prob p k) ^ m := by
            rw [hpow_eq]; ring
    rw [hrem_eq]
    have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlogp_neg : Real.log (prob p k) ≤ 0 := Real.log_nonpos hx0 hx1
    have hpow_le : (prob p k) ^ (m - 1) ≤ prob p k := by
      calc (prob p k) ^ (m - 1) ≤ (prob p k) ^ 1 := pow_le_pow_of_le_one hx0 hx1 (by omega)
        _ = prob p k := pow_one _
    have hterm1 : (prob p k) ^ m * (-Real.log (prob p k)) ≤
        ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := by
      rw [← hpow_eq, mul_comm ((prob p k) ^ (m - 1)), mul_assoc]
      calc prob p k * ((prob p k) ^ (m - 1) * (-Real.log (prob p k)))
          ≤ prob p k * (prob p k * (-Real.log (prob p k))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (neg_nonneg.mpr hlogp_neg)) hx0
        _ ≤ prob p k * ((1 + Real.log (n : ℝ)) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_neg_log_le_of_le_inv hn hx0 hp_lt.le) hx0
        _ = ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := mul_comm _ _
    have hterm2 : (prob p k) ^ m ≤ ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := by
      rw [← hpow_eq, mul_comm ((prob p k) ^ (m - 1))]
      have h1 : (prob p k) ^ (m - 1) ≤ (1 + Real.log (n : ℝ)) / (n : ℝ) := by
        calc (prob p k) ^ (m - 1) ≤ prob p k := hpow_le
          _ ≤ (n : ℝ)⁻¹ := hp_lt.le
          _ = 1 / (n : ℝ) := (one_div _).symm
          _ ≤ (1 + Real.log (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hn_pos.le
      calc prob p k * (prob p k) ^ (m - 1)
          ≤ prob p k * ((1 + Real.log (n : ℝ)) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hx0
        _ = ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := mul_comm _ _
    have hsq_nonneg : 0 ≤ (2 * (m : ℝ) ^ 2 + Real.log (n : ℝ)) *
        (empProb Z n ω k - prob p k) ^ 2 := by positivity
    calc |((m : ℝ) - 1) * ((prob p k) ^ m * Real.log (prob p k)) + (prob p k) ^ m|
        ≤ |((m : ℝ) - 1) * ((prob p k) ^ m * Real.log (prob p k))| + |(prob p k) ^ m| :=
          abs_add_le _ _
      _ = ((m : ℝ) - 1) * ((prob p k) ^ m * (-Real.log (prob p k))) + (prob p k) ^ m := by
          rw [abs_mul, abs_mul, abs_of_nonneg hm1_nonneg, abs_of_nonneg (pow_nonneg hx0 m),
            abs_of_nonpos hlogp_neg]
      _ ≤ ((m : ℝ) - 1) * (((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k) +
            ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := by gcongr
      _ = (m : ℝ) * ((1 + Real.log (n : ℝ)) / (n : ℝ)) * prob p k := by ring
      _ ≤ _ := le_add_of_nonneg_left hsq_nonneg

/-! ### Empirical L2 Concentration and Probability Helpers -/

/-- Summability of squared empirical-proportion deviations `(p̂_k - p_k)²`. -/
lemma summable_empProb_sub_sq {α Ω : Type*} [DecidableEq α]
    (p : PMF α) (Z : ℕ → Ω → α) {n : ℕ} (_hn : 0 < n) (ω : Ω) :
    Summable (fun k ↦ (empProb Z n ω k - prob p k) ^ 2) := by
  have hemp : Summable (fun k ↦ empProb Z n ω k) := by
    refine summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦ ?_
    exact empProb_eq_zero_of_notMem Z n ω hk
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hemp.add (summable_prob p))
  have h1 := empProb_nonneg Z n ω k
  have h2 := empProb_le_one Z n ω k
  have h3 := prob_nonneg p k
  have h4 := prob_le_one p k
  nlinarith

private lemma tsum_sq_empProb_sub_le_two {α Ω : Type*} [DecidableEq α]
    (p : PMF α) (Z : ℕ → Ω → α) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    ∑' k, (empProb Z n ω k - prob p k) ^ 2 ≤ 2 := by
  have hemp : Summable (fun k ↦ empProb Z n ω k) :=
    summable_of_ne_finset_zero (s := empSupport Z n ω) fun k hk ↦
      empProb_eq_zero_of_notMem Z n ω hk
  have hle : ∑' k, (empProb Z n ω k - prob p k) ^ 2 ≤
      ∑' k, (empProb Z n ω k + prob p k) :=
    (summable_empProb_sub_sq p Z hn ω).tsum_le_tsum (fun k ↦ by
      have h1 := empProb_nonneg Z n ω k
      have h2 := empProb_le_one Z n ω k
      have h3 := prob_nonneg p k
      have h4 := prob_le_one p k
      nlinarith) (hemp.add (summable_prob p))
  rw [hemp.tsum_add (summable_prob p), tsum_empProb Z hn ω, tsum_prob p] at hle
  linarith

/-- Integrability of the total squared empirical-proportion deviation `∑' k, (p̂_k - p_k)²`. -/
lemma integrable_tsum_sq_empProb_sub {α Ω : Type*} [DecidableEq α]
    [MeasurableSpace Ω] [MeasurableSpace α] [Countable α] [DiscreteMeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : PMF α) {Z : ℕ → Ω → α}
    (hZ : ∀ i, AEMeasurable (Z i) P) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦ ∑' k, (empProb Z n ω k - prob p k) ^ 2) P := by
  have hmeas : AEMeasurable (fun ω ↦ ∑' k, (empProb Z n ω k - prob p k) ^ 2) P :=
    aemeasurable_of_factors_through_tuple hZ n
      (F := fun x ↦ ∑' k : α,
        (((Finset.univ.filter fun i : Fin n ↦ x i = k).card : ℝ) / (n : ℝ) - prob p k) ^ 2)
      fun ω ↦ by
        congr 1; ext k; congr 2
        rw [empProb_def, sampleCount_def]
        congr 1; norm_cast
        exact Finset.card_bij
          (fun i hi ↦ ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ by simpa using congrArg Fin.val h)
          (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 2 (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
  exact tsum_sq_empProb_sub_le_two p Z hn ω

/-- Markov bound for variables dominated by `a n * ∑' k, (p̂_k - p_k)² + b n`. -/
lemma tendsto_inProb_of_le_tsum_sq {α Ω : Type*} [DecidableEq α]
    [MeasurableSpace Ω] [MeasurableSpace α] [Countable α] [DiscreteMeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : PMF α} {Z : ℕ → Ω → α}
    (hindep : iIndepFun Z P) (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P)
    {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 < n → 0 ≤ a n)
    (ha_lim : Tendsto (fun n ↦ a n / (n : ℝ)) atTop (𝓝 0))
    (hb_lim : Tendsto b atTop (𝓝 0))
    (hdom : ∀ n, 0 < n → ∀ ω, |X n ω| ≤ a n * (∑' k, (empProb Z n ω k - prob p k) ^ 2) + b n) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using ha_lim.const_mul (2 / ε))
  filter_upwards [eventually_gt_atTop 0, hb_lim.eventually (gt_mem_nhds (half_pos hε))] with n hn hb
  have hsub : {ω | ε ≤ |X n ω|} ⊆
      {ω | ε / 2 ≤ a n * (∑' k, (empProb Z n ω k - prob p k) ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith [hdom n hn ω]
  have hint : Integrable (fun ω ↦ a n * ∑' k, (empProb Z n ω k - prob p k) ^ 2) P :=
    (integrable_tsum_sq_empProb_sub p (fun i ↦ (hlaw i).aemeasurable) hn).const_mul (a n)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω ↦ mul_nonneg (ha_nonneg n hn) (tsum_nonneg fun _ ↦ sq_nonneg _))
    hint (ε / 2)
  rw [integral_const_mul] at hmarkov
  have hQ := integral_tsum_sq_empProb_sub_le hindep hlaw hn
  have hle1 : (ε / 2) * P.real {ω | ε ≤ |X n ω|} ≤ a n * (1 / (n : ℝ)) :=
    calc (ε / 2) * P.real {ω | ε ≤ |X n ω|}
        ≤ (ε / 2) * P.real {ω | ε / 2 ≤ a n * ∑' k, (empProb Z n ω k - prob p k) ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (half_pos hε).le
      _ ≤ a n * ∫ ω, ∑' k, (empProb Z n ω k - prob p k) ^ 2 ∂P := hmarkov
      _ ≤ a n * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hQ (ha_nonneg n hn)
  have hε2 : 0 < ε / 2 := half_pos hε
  calc P.real {ω | ε ≤ |X n ω|}
      ≤ (a n * (1 / (n : ℝ))) / (ε / 2) := (le_div_iff₀' hε2).mpr hle1
    _ = 2 / ε * (a n / (n : ℝ)) := by ring

/-- `Real.log n / √n → 0` as `n → ∞`. -/
lemma tendsto_log_div_sqrt :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / √(n : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have hcomp := h.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr fun n ↦ ?_
  simp only [Function.comp_def, Real.sqrt_eq_rpow]

/-- `c / √n → 0` as `n → ∞` for any constant `c : ℝ`. -/
lemma tendsto_const_div_sqrt (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / √(n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.div_atTop hsqrt

/-- Expresses a weighted sum against `empProb` as an empirical average over the sample. -/
lemma tsum_mul_empProb {α Ω : Type*} [DecidableEq α]
    (f : α → ℝ) (Z : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    ∑' k, f k * empProb Z n ω k = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (Z i ω) := by
  let S : Finset α := (Finset.range n).image fun i ↦ Z i ω
  have hzero : ∀ k ∉ S, empProb Z n ω k = 0 := fun k hk ↦ by
    rw [empProb_def, sampleCount_def]
    have hempty : (Finset.range n).filter (fun i ↦ Z i ω = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hEq
      exact hk (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
    simp [hempty]
  have htsum : ∑' k, f k * empProb Z n ω k = ∑ k ∈ S, f k * empProb Z n ω k :=
    tsum_eq_sum fun k hk ↦ by rw [hzero k hk, mul_zero]
  rw [htsum]
  simp_rw [empProb_eq_avg_indicator, ← mul_assoc, mul_comm (f _) (n : ℝ)⁻¹, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmem : Z i ω ∈ S := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  simp [hmem]

/-- Expectation of a bounded functional of a discrete random variable equals its `tsum` against
`prob p`. -/
lemma integral_comp_hasLaw_pmf {α Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω}
    {p : PMF α} {Y : Ω → α} (hY : HasLaw Y p.toMeasure P)
    {f : α → ℝ} {B : ℝ} (hf : ∀ k, |f k| ≤ B) :
    ∫ ω, f (Y ω) ∂P = ∑' k, prob p k * f k := by
  have hmeas : Measurable f := measurable_of_countable f
  have hmap := integral_map hY.aemeasurable hmeas.aestronglyMeasurable
  rw [hY.map_eq] at hmap
  rw [← hmap]
  have hint : Integrable f p.toMeasure :=
    Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun k ↦ by
      simpa [Real.norm_eq_abs] using hf k)
  rw [PMF.integral_eq_tsum p f hint]
  simp only [smul_eq_mul, prob_def]

private lemma integrable_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expected squared empirical average of a bounded centered functional is `≤ (2B)² / n`. -/
lemma integral_sq_avg_bounded {α Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : PMF α} {Z : ℕ → Ω → α} (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) p.toMeasure P) {f : α → ℝ} {B : ℝ}
    (hf : ∀ k, |f k| ≤ B) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (Z i ω) - ∑' k, prob p k * f k)) ^ 2 ∂P ≤
      (2 * B) ^ 2 / (n : ℝ) := by
  set μf : ℝ := ∑' k, prob p k * f k
  have hμf_le : |μf| ≤ B := by
    have hsum : Summable (fun k ↦ |prob p k * f k|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun k ↦ by rw [abs_mul, abs_of_nonneg (prob_nonneg p k)]; exact
          mul_le_mul_of_nonneg_left (hf k) (prob_nonneg p k))
        ((summable_prob p).mul_right B)
    have hsum_norm : Summable (fun k ↦ ‖prob p k * f k‖) := by
      simpa only [Real.norm_eq_abs] using hsum
    calc |μf| ≤ ∑' k, |prob p k * f k| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k, prob p k * B :=
          hsum.tsum_le_tsum (fun k ↦ by
            rw [abs_mul, abs_of_nonneg (prob_nonneg p k)]
            exact mul_le_mul_of_nonneg_left (hf k) (prob_nonneg p k))
            ((summable_prob p).mul_right B)
      _ = B := by rw [tsum_mul_right, tsum_prob p, one_mul]
  let g : α → ℝ := fun a ↦ f a - μf
  have hg_bdd : ∀ a, |g a| ≤ 2 * B := fun a ↦ by
    calc |f a - μf| ≤ |f a| + |μf| := abs_sub _ _
      _ ≤ B + B := add_le_add (hf a) hμf_le
      _ = 2 * B := by ring
  have hg_meas : Measurable g := measurable_of_countable g
  have hX_memLp : ∀ i, MemLp (fun ω ↦ g (Z i ω)) 2 P := fun i ↦
    MemLp.of_bound (hg_meas.comp_aemeasurable (hlaw i).aemeasurable).aestronglyMeasurable (2 * B)
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hg_bdd (Z i ω))
  have hX_mean : ∀ i, ∫ ω, g (Z i ω) ∂P = 0 := fun i ↦ by
    have h1 := integral_comp_hasLaw_pmf (hlaw i) hf
    have hint : Integrable (fun ω ↦ f (Z i ω)) P :=
      Integrable.of_bound ((measurable_of_countable f).comp_aemeasurable
        (hlaw i).aemeasurable).aestronglyMeasurable B
        (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hf (Z i ω))
    simp only [g]
    rw [integral_sub hint (integrable_const _), h1, integral_const, probReal_univ, one_smul,
      sub_self]
  have hX_indep : iIndepFun (fun i ω ↦ g (Z i ω)) P :=
    hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hvar_sum : ∫ ω, (∑ i ∈ Finset.range n, g (Z i ω)) ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ∫ ω, (g (Z i ω)) ^ 2 ∂P := by
    have h1 : Var[∑ i ∈ Finset.range n, (fun ω ↦ g (Z i ω)); P] =
        ∑ i ∈ Finset.range n, Var[fun ω ↦ g (Z i ω); P] :=
      IndepFun.variance_sum (fun i _ ↦ hX_memLp i) (fun i _ j _ hij ↦ hX_indep.indepFun hij)
    have hsum_mean : ∫ ω, (∑ i ∈ Finset.range n, g (Z i ω)) ∂P = 0 := by
      rw [integral_finset_sum_real _ fun i _ ↦ (hX_memLp i).integrable one_le_two]
      simp [hX_mean]
    have hfun_eq : (∑ i ∈ Finset.range n, fun ω ↦ g (Z i ω)) =
        fun ω ↦ ∑ i ∈ Finset.range n, g (Z i ω) := by ext ω; simp
    have hvar_lhs : Var[∑ i ∈ Finset.range n, (fun ω ↦ g (Z i ω)); P] =
        ∫ ω, (∑ i ∈ Finset.range n, g (Z i ω)) ^ 2 ∂P := by
      rw [hfun_eq, variance_eq_integral (Finset.aemeasurable_fun_sum _ fun i _ ↦
        (hX_memLp i).aestronglyMeasurable.aemeasurable), hsum_mean]
      simp
    have hvar_rhs : ∀ i, Var[fun ω ↦ g (Z i ω); P] = ∫ ω, (g (Z i ω)) ^ 2 ∂P := fun i ↦ by
      rw [variance_eq_integral (hX_memLp i).aestronglyMeasurable.aemeasurable, hX_mean i]
      simp
    simpa only [hvar_lhs, hvar_rhs] using h1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlhs : ∫ ω, ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (Z i ω) - μf)) ^ 2 ∂P =
      ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, (g (Z i ω)) ^ 2 ∂P := by
    have hpt : (fun ω ↦ ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (f (Z i ω) - μf)) ^ 2) =
        fun ω ↦ ((n : ℝ)⁻¹) ^ 2 * (∑ i ∈ Finset.range n, g (Z i ω)) ^ 2 := by
      ext ω; exact mul_pow _ _ 2
    rw [hpt, integral_const_mul, hvar_sum]
  rw [hlhs]
  have hterm_le : ∀ i, ∫ ω, (g (Z i ω)) ^ 2 ∂P ≤ (2 * B) ^ 2 := fun i ↦ by
    calc ∫ ω, (g (Z i ω)) ^ 2 ∂P
        ≤ ∫ _ω, (2 * B) ^ 2 ∂P :=
          integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) (integrable_const _)
            (ae_of_all P fun ω ↦ by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg_bdd (Z i ω)) 2)
      _ = (2 * B) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  calc ((n : ℝ)⁻¹) ^ 2 * ∑ i ∈ Finset.range n, ∫ ω, (g (Z i ω)) ^ 2 ∂P
      ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ _i ∈ Finset.range n, (2 * B) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (sq_nonneg _)
    _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (2 * B) ^ 2) := by simp
    _ = (2 * B) ^ 2 / (n : ℝ) := by field_simp [hn0]

/-- Sum of two sequences tending to `0` in probability tends to `0` in probability. -/
lemma tendsto_inProb_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω|}) atTop (𝓝 0))
    (hY : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |Y n ω|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω + Y n ω|}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ |X n ω + Y n ω|} ⊆
      {ω | ε / 2 ≤ |X n ω|} ∪ {ω | ε / 2 ≤ |Y n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra h
    push Not at h
    linarith [abs_add_le (X n ω) (Y n ω)]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Constant scalar multiple of a sequence tending to `0` in probability tends to `0`. -/
lemma tendsto_inProb_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (c : ℝ)
    (hX : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |c * X n ω|}) atTop (𝓝 0) := by
  intro ε hε
  rcases eq_or_ne c 0 with rfl | hc
  · have hempty : ∀ n, {ω : Ω | ε ≤ |(0 : ℝ) * X n ω|} = ∅ := fun n ↦ by
      ext ω; simp [not_le.mpr hε]
    simp_rw [hempty]
    simp
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    refine (hX (ε / |c|) (div_pos hε hc_pos)).congr fun n ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, abs_mul, div_le_iff₀' hc_pos]

/-- Product of two sequences tending to `0` in probability tends to `0` in probability. -/
lemma tendsto_inProb_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω|}) atTop (𝓝 0))
    (hY : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |Y n ω|}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω * Y n ω|}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using (hX ε hε).add (hY 1 zero_lt_one))
  have hsub : {ω | ε ≤ |X n ω * Y n ω|} ⊆ {ω | ε ≤ |X n ω|} ∪ {ω | 1 ≤ |Y n ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, abs_mul] at hω ⊢
    by_contra h
    push Not at h
    have : |X n ω| * |Y n ω| < ε * 1 := by
      rcases eq_or_lt_of_le (abs_nonneg (X n ω)) with h0 | hpos
      · rw [← h0, zero_mul, mul_one]; exact hε
      · calc |X n ω| * |Y n ω| ≤ |X n ω| * 1 :=
              mul_le_mul_of_nonneg_left h.2.le hpos.le
          _ < ε * 1 := by linarith
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- If `|X n ω| ≤ |Y n ω|` outside an event of vanishing probability, `Y → 0` implies `X → 0`. -/
lemma tendsto_inProb_of_le_on_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {E : ℕ → Set Ω}
    (hE : Tendsto (fun n ↦ P.real (E n)ᶜ) atTop (𝓝 0))
    (hY : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |Y n ω|}) atTop (𝓝 0))
    (hle : ∀ᶠ n in atTop, ∀ ω ∈ E n, |X n ω| ≤ |Y n ω|) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using (hY ε hε).add hE)
  filter_upwards [hle] with n hn
  have hsub : {ω | ε ≤ |X n ω|} ⊆ {ω | ε ≤ |Y n ω|} ∪ (E n)ᶜ := by
    intro ω hω
    by_cases hmem : ω ∈ E n
    · exact Or.inl (hω.trans (hn ω hmem))
    · exact Or.inr hmem
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end

end Papers.arxiv_2205_01022
