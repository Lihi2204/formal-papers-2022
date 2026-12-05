module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuijiang Tang, "Several improved adaptive
   mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law",
   arXiv:2209.13087, https://arxiv.org/abs/2209.13087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2209_13087.WenoJS
public import Papers.arxiv_2209_13087.WenoJSAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WENO-JS Critical-Point Order Reduction and Sharp Counterexample

Formalization of the critical-point accuracy loss of the fifth-order WENO-JS scheme from
Section 2.1 of Shuijiang Tang (`arXiv:2209.13087`): at a critical point where `f'(x) = 0` and
`f''(x) ≠ 0`, the WENO-JS weights converge to the ideal weights only at rate `O(h)`, and the
explicit witness `f(y) = y^2 + y^3` at `x = 0` shows `ω_0^{JS} - d_0 ≠ O(h^2)`.

## Main declarations

* `Papers.arxiv_2209_13087.wenoJSWeight_crit_isBigO`: `ω_k^{JS} - d_k = O(h)` when
  `f'(x) = 0`, `f''(x) ≠ 0`, and `ε(h) = O(h^5)`.
* `Papers.arxiv_2209_13087.wenoJSWeight_crit_not_isBigO_sq`: explicit witness `y^2 + y^3`
  showing `ω_0^{JS} - 1/10` is not `O(h^2)` at a nondegenerate critical point.

## Source correspondence

`template.tex`, Section 2.1 (`151–167`):
* Critical-point order reduction: `wenoJSWeight_crit_isBigO`,
  `wenoJSWeight_crit_not_isBigO_sq`.
-/

public section

open Filter Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

section CriticalPointLoss

/-- **WENO-JS Weight Convergence at Critical Points (`O(h)` order reduction)**: if `f` is `C^6`
at `x`, `f'(x) = 0`, `f''(x) ≠ 0`, and `ε(h) = O(h^5)`, then WENO-JS weights sum to `1` near
`0` (`h ≠ 0`) and satisfy `ω_k^{JS} - d_k = O(h)` (losing two orders of convergence compared to
regular points). -/
theorem wenoJSWeight_crit_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    (hcrit : deriv f x = 0) (hf'' : iteratedDeriv 2 f x ≠ 0)
    {ε : ℝ → ℝ} (hε : ε =O[𝓝[≠] (0 : ℝ)] (fun h ↦ h ^ 5)) :
    (∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∑ k : Fin 3, wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k = 1) ∧
    ∀ k : Fin 3,
      (fun h : ℝ ↦ wenoJSWeight (ε h) (NumericalAnalysis.weno5Stencil f x h) k -
        NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h) := by
  have hc : 0 < (13 / 12 : ℝ) * iteratedDeriv 2 f x ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hf'')
  have h := powerWeight_sub_linear_of_expansion (m := 4) (q := 1) hc le_rfl hε
    (fun k ↦ (weno5JSBeta_crit_isBigO hf hcrit k).mono nhdsWithin_le_nhds)
  simpa only [wenoJSWeight_def, pow_one] using h

private lemma wenoJSWeight_zero_sub_of_scale {s q0 q1 q2 : ℝ} (hs : s ≠ 0)
    (hq0 : q0 ≠ 0) (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0)
    {v : Fin 5 → ℝ}
    (hb0 : NumericalAnalysis.weno5JSBeta 0 v = s * q0)
    (hb1 : NumericalAnalysis.weno5JSBeta 1 v = s * q1)
    (hb2 : NumericalAnalysis.weno5JSBeta 2 v = s * q2) :
    wenoJSWeight 0 v 0 - NumericalAnalysis.weno5LinearWeight 0 =
      ((1 / 10 : ℝ) * ((3 / 5 : ℝ) * (q1 ^ 2 - q0 ^ 2) * q2 ^ 2 +
          (3 / 10 : ℝ) * (q2 ^ 2 - q0 ^ 2) * q1 ^ 2)) /
        ((1 / 10 : ℝ) * q1 ^ 2 * q2 ^ 2 + (3 / 5 : ℝ) * q0 ^ 2 * q2 ^ 2 +
          (3 / 10 : ℝ) * q0 ^ 2 * q1 ^ 2) := by
  rw [wenoJSWeight_def, NumericalAnalysis.weno5PowerWeight_def, Fin.sum_univ_three]
  simp only [NumericalAnalysis.weno5PowerAlpha_def, zero_add,
    NumericalAnalysis.weno5LinearWeight_zero, NumericalAnalysis.weno5LinearWeight_one,
    NumericalAnalysis.weno5LinearWeight_two, hb0, hb1, hb2]
  have h0 : (s * q0) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hs hq0)
  have h1 : (s * q1) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hs hq1)
  have h2 : (s * q2) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hs hq2)
  field_simp [h0, h1, h2]
  ring

/-- **Sharp Critical-Point Accuracy Loss Witness**: on `f(y) = y^2 + y^3` at the critical point
`x = 0` (`f'(0) = 0`, `f''(0) = 2 ≠ 0`, `f'''(0) = 6 ≠ 0`) with `ε = 0`, the WENO-JS weight
deviation `ω_0^{JS} - 1/10` is NOT `O(h^2)` along `𝓝[≠] 0`. -/
theorem wenoJSWeight_crit_not_isBigO_sq :
    let f : ℝ → ℝ := fun y ↦ y ^ 2 + y ^ 3
    ¬ ((fun h : ℝ ↦
          wenoJSWeight 0 (NumericalAnalysis.weno5Stencil f 0 h) 0 -
            NumericalAnalysis.weno5LinearWeight 0) =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) := by
  intro f hO
  have hbeta0 : ∀ h : ℝ, NumericalAnalysis.weno5JSBeta 0 (NumericalAnalysis.weno5Stencil f 0 h) =
      h ^ 4 * (13 / 3 - 26 * h + 43 * h ^ 2) := fun h ↦ by
    simp only [f, NumericalAnalysis.weno5JSBeta_zero, NumericalAnalysis.weno5Stencil_zero,
      NumericalAnalysis.weno5Stencil_one, NumericalAnalysis.weno5Stencil_two]; ring
  have hbeta1 : ∀ h : ℝ, NumericalAnalysis.weno5JSBeta 1 (NumericalAnalysis.weno5Stencil f 0 h) =
      h ^ 4 * (13 / 3 + h ^ 2) := fun h ↦ by
    simp only [f, NumericalAnalysis.weno5JSBeta_one, NumericalAnalysis.weno5Stencil_one,
      NumericalAnalysis.weno5Stencil_two, NumericalAnalysis.weno5Stencil_three]; ring
  have hbeta2 : ∀ h : ℝ, NumericalAnalysis.weno5JSBeta 2 (NumericalAnalysis.weno5Stencil f 0 h) =
      h ^ 4 * (13 / 3 + 26 * h + 43 * h ^ 2) := fun h ↦ by
    simp only [f, NumericalAnalysis.weno5JSBeta_two, NumericalAnalysis.weno5Stencil_two,
      NumericalAnalysis.weno5Stencil_three, NumericalAnalysis.weno5Stencil_four]; ring
  have hb0_pos : ∀ h : ℝ, 0 < 13 / 3 - 26 * h + 43 * h ^ 2 := fun h ↦ by
    nlinarith [sq_nonneg (h - 13 / 43 : ℝ)]
  have hb1_pos : ∀ h : ℝ, 0 < 13 / 3 + h ^ 2 := fun h ↦ by positivity
  have hb2_pos : ∀ h : ℝ, 0 < 13 / 3 + 26 * h + 43 * h ^ 2 := fun h ↦ by
    nlinarith [sq_nonneg (h + 13 / 43 : ℝ)]
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hC)
  let h : ℝ := min (δ / 2) (min (1 / 100) (1 / (10 * (|C| + 1))))
  have hh_pos : 0 < h := by positivity
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hh_small : h ≤ 1 / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hh_C : h ≤ 1 / (10 * (|C| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmem : h ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh_pos]
  have hbd := hball h hmem (Set.mem_compl_singleton_iff.mpr hh_pos.ne')
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos] at hbd
  set q0 := 13 / 3 - 26 * h + 43 * h ^ 2
  set q1 := 13 / 3 + h ^ 2
  set q2 := 13 / 3 + 26 * h + 43 * h ^ 2
  have hq0_pos : 0 < q0 := hb0_pos h
  have hq1_pos : 0 < q1 := hb1_pos h
  have hq2_pos : 0 < q2 := hb2_pos h
  have hq0_lo : 4 ≤ q0 := by simp only [q0]; nlinarith only [hh_pos, hh_small]
  have hq0_hi : q0 ≤ 5 := by simp only [q0]; nlinarith only [hh_pos, hh_small]
  have hq1_lo : 4 ≤ q1 := by simp only [q1]; nlinarith only [hh_pos]
  have hq1_hi : q1 ≤ 5 := by simp only [q1]; nlinarith only [hh_pos, hh_small]
  have hq2_lo : 4 ≤ q2 := by simp only [q2]; nlinarith only [hh_pos]
  have hq2_hi : q2 ≤ 5 := by simp only [q2]; nlinarith only [hh_pos, hh_small]
  have hq0_sq_hi : q0 ^ 2 ≤ 25 := by nlinarith only [hq0_lo, hq0_hi]
  have hq1_sq_hi : q1 ^ 2 ≤ 25 := by nlinarith only [hq1_lo, hq1_hi]
  have hq2_sq_hi : q2 ^ 2 ≤ 25 := by nlinarith only [hq2_lo, hq2_hi]
  have h12_hi : q1 ^ 2 * q2 ^ 2 ≤ 625 := by nlinarith only [hq1_sq_hi, hq2_sq_hi]
  have h02_hi : q0 ^ 2 * q2 ^ 2 ≤ 625 := by nlinarith only [hq0_sq_hi, hq2_sq_hi]
  have h01_hi : q0 ^ 2 * q1 ^ 2 ≤ 625 := by nlinarith only [hq0_sq_hi, hq1_sq_hi]
  have hden_hi : (1 / 10 : ℝ) * q1 ^ 2 * q2 ^ 2 + (3 / 5 : ℝ) * q0 ^ 2 * q2 ^ 2 +
      (3 / 10 : ℝ) * q0 ^ 2 * q1 ^ 2 ≤ 625 := by linarith only [h12_hi, h02_hi, h01_hi]
  have hden_pos : 0 < (1 / 10 : ℝ) * q1 ^ 2 * q2 ^ 2 + (3 / 5 : ℝ) * q0 ^ 2 * q2 ^ 2 +
      (3 / 10 : ℝ) * q0 ^ 2 * q1 ^ 2 := by positivity
  have hexact_h := wenoJSWeight_zero_sub_of_scale (pow_ne_zero 4 hh_pos.ne')
    hq0_pos.ne' hq1_pos.ne' hq2_pos.ne' (hbeta0 h) (hbeta1 h) (hbeta2 h)
  have h10_pos : 160 * h ≤ q1 ^ 2 - q0 ^ 2 := by
    have hd : q1 - q0 = 26 * h - 42 * h ^ 2 := by simp only [q1, q0]; ring
    have hd_ge : 20 * h ≤ q1 - q0 := by nlinarith only [hd, hh_pos, hh_small]
    have hs_ge : 8 ≤ q1 + q0 := by linarith only [hq1_lo, hq0_lo]
    have hfact : q1 ^ 2 - q0 ^ 2 = (q1 - q0) * (q1 + q0) := by ring
    nlinarith only [hfact, hd_ge, hs_ge, hh_pos]
  have h20_pos : 400 * h ≤ q2 ^ 2 - q0 ^ 2 := by
    have hd : q2 - q0 = 52 * h := by simp only [q2, q0]; ring
    have hs_ge : 8 ≤ q2 + q0 := by linarith only [hq2_lo, hq0_lo]
    have hfact : q2 ^ 2 - q0 ^ 2 = (q2 - q0) * (q2 + q0) := by ring
    nlinarith only [hfact, hd, hs_ge, hh_pos]
  have hq1_sq_lo : 16 ≤ q1 ^ 2 := by nlinarith only [hq1_lo]
  have hq2_sq_lo : 16 ≤ q2 ^ 2 := by nlinarith only [hq2_lo]
  have hterm1 : 2560 * h ≤ (q1 ^ 2 - q0 ^ 2) * q2 ^ 2 := by
    nlinarith only [h10_pos, hq2_sq_lo, hh_pos]
  have hterm2 : 6400 * h ≤ (q2 ^ 2 - q0 ^ 2) * q1 ^ 2 := by
    nlinarith only [h20_pos, hq1_sq_lo, hh_pos]
  have hnum_pos : 300 * h ≤ (1 / 10 : ℝ) * ((3 / 5 : ℝ) * (q1 ^ 2 - q0 ^ 2) * q2 ^ 2 +
      (3 / 10 : ℝ) * (q2 ^ 2 - q0 ^ 2) * q1 ^ 2) := by
    linarith only [hterm1, hterm2, hh_pos]
  have hratio_lb : (2 / 5 : ℝ) * h ≤ |wenoJSWeight 0 (NumericalAnalysis.weno5Stencil f 0 h) 0 -
      NumericalAnalysis.weno5LinearWeight 0| := by
    rw [hexact_h, abs_div, abs_of_pos hden_pos]
    have hnum_abs : 300 * h ≤ |(1 / 10 : ℝ) * ((3 / 5 : ℝ) * (q1 ^ 2 - q0 ^ 2) * q2 ^ 2 +
        (3 / 10 : ℝ) * (q2 ^ 2 - q0 ^ 2) * q1 ^ 2)| :=
      hnum_pos.trans (le_abs_self _)
    calc (2 / 5 : ℝ) * h ≤ (300 * h) / 625 := by linarith only [hh_pos]
      _ ≤ |(1 / 10 : ℝ) * ((3 / 5 : ℝ) * (q1 ^ 2 - q0 ^ 2) * q2 ^ 2 +
            (3 / 10 : ℝ) * (q2 ^ 2 - q0 ^ 2) * q1 ^ 2)| / 625 :=
          div_le_div_of_nonneg_right hnum_abs (by norm_num)
      _ ≤ |(1 / 10 : ℝ) * ((3 / 5 : ℝ) * (q1 ^ 2 - q0 ^ 2) * q2 ^ 2 +
            (3 / 10 : ℝ) * (q2 ^ 2 - q0 ^ 2) * q1 ^ 2)| /
          ((1 / 10 : ℝ) * q1 ^ 2 * q2 ^ 2 + (3 / 5 : ℝ) * q0 ^ 2 * q2 ^ 2 +
            (3 / 10 : ℝ) * q0 ^ 2 * q1 ^ 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_hi
  have hC_ub : C * h ^ 2 ≤ (|C| + 1) * h ^ 2 := by
    nlinarith only [le_abs_self C, sq_nonneg h]
  have hh_sq : (|C| + 1) * h ^ 2 ≤ h / 10 := by
    have h1 : (|C| + 1) * h ≤ 1 / 10 := by
      calc (|C| + 1) * h ≤ (|C| + 1) * (1 / (10 * (|C| + 1))) :=
            mul_le_mul_of_nonneg_left hh_C (by positivity)
        _ = 1 / 10 := by field_simp [(by positivity : |C| + 1 ≠ 0)]
    nlinarith only [h1, hh_pos]
  have hfinal : (2 / 5 : ℝ) * h ≤ h / 10 := hratio_lb.trans (hbd.trans (hC_ub.trans hh_sq))
  linarith only [hfinal, hh_pos]

end CriticalPointLoss

end Papers.arxiv_2209_13087
