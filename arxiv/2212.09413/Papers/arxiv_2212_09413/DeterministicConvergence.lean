/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Marten van Dijk, "Gradient
   Descent-Type Methods: Background and Simple Unified Convergence Analysis", arXiv:2212.09413,
   https://arxiv.org/abs/2212.09413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09413.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Convex.Jensen

/-!
# Deterministic Convergence Analysis and Oracle Complexity

Formalization of the unified deterministic recursive framework, convergence rates for subgradient,
nonconvex smooth gradient descent, smooth convex gradient descent, and Nesterov's accelerated
gradient method, and iteration/oracle complexity bounds from Tran-Dinh and van Dijk,
*Gradient Descent-Type Methods -- Background and Simple Unified Convergence Analysis*
(`arXiv:2212.09413`).

## Main declarations

- **Unified deterministic recursion**: `recursiveEst_one_telescope`, `recursiveEst_one_D_le`,
  `recursiveEst_one_antitone`, `recursiveEst_one_case1_last`, `recursiveEst_one_case2_avg`,
  `recursiveEst_contraction_linear`, `recursiveEst_contraction_bounded_err`.
- **Subgradient method**: `convexOn_of_isMuConvex_zero`, `subgradient_step_identity`,
  `subgradient_isRecursiveEst`, `weightedAvg_convex_sub_le`, `subgradient_avg_convergence_rate`,
  `subgradient_tendsto_zero`, `subgradient_avg_tendsto`.
- **Nonconvex smooth gradient descent**: `gd_nonconvex_descent`, `gd_nonconvex_isRecursiveEst`,
  `gd_nonconvex_avg_rate`, `gd_nonconvex_best_rate`.
- **Smooth convex gradient descent**: `gd_smooth_convex_isRecursiveEst`,
  `gd_smooth_convex_last_rate`, `gd_smooth_convex_sum_grad_sq_le`, `gd_smooth_convex_dist_le`.
- **Nesterov accelerated gradient & erratum**: `nesterov_momentum_threeSeq_equiv`,
  `nagThetaPrev`, `nagLyapunov`, `nesterov_isRecursiveEst`,
  `nag_D0_eq_half_norm_sq_counterexample`, `nag_last_rate_repaired_zero_init`, `nag_D1_le`,
  `nag_last_rate_of_theta0_one`, `nag_half_linear_theta_rate`.
- **Oracle complexity & witness**: `oracleComplexity_const_perIter`,
  `gd_smooth_convex_eps_complexity`, `nag_smooth_convex_eps_complexity`, `quadHalfSq_witness`.

## Source correspondence

Corresponds to Sections 2.7 and 2.8 of `main.tex`:
- Section 2.7(a) (`\eqref{eq:recursive_est}`): unified telescoping, Case 1, Case 2, linear rate.
- Section 2.7(b) (`\eqref{eq:proof1a}`, `\eqref{eq:proof1b}`): subgradient method.
- Section 2.7(c) (`\eqref{eq:proof1c}`): nonconvex smooth gradient descent.
- Section 2.7(d): smooth convex gradient descent (`η_t = 1/L`).
- Section 2.7(e) (`\eqref{eq:acc_gd_scheme}`, `\eqref{eq:proof3}`): Nesterov's accelerated method.
- Section 2.8 (`\eqref{eq:oracle_complexity}`): convergence rates and oracle complexity.

## Formalization Notes

In Section 2.7(e), lines 624--627 pick `\theta_{-1} = 1/2` while equating
`D_0` with `(L / 2) * ‖w^0 - w^*‖^2`. Whenever `F(w^0) > F(w^*)` and `u^0 = w^0`,
`D_0 = (1/4)(F(w^0) - F(w^*)) + (L/2)‖w^0 - w^*‖^2 > (L/2)‖w^0 - w^*‖^2`
(`nag_D0_eq_half_norm_sq_counterexample`). The bound is repaired both by taking `\theta_{-1} = 0`
(`nag_last_rate_repaired_zero_init`) and by noting `\theta_0 = 1` kills the `(F(w^0) - F(w^*))`
term at `t = 1` (`nag_D1_le`, `nag_last_rate_of_theta0_one`), yielding the `O(1 / (t + 1)^2)` rate
for all `t` (`nag_half_linear_theta_rate`).
-/

public section

noncomputable section

open BigOperators Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2212_09413

/-! ### 1. Unified deterministic recursive framework -/

section RecursiveFramework

/-- Telescoping sum bound for the deterministic recursive estimate with `ω_t = 1`:
`∑_{t ≤ T} Δ_t + D_{T+1} ≤ D_0 + ∑_{t ≤ T} E_t`. -/
theorem recursiveEst_one_telescope {D Δ E_err : ℕ → ℝ}
    (hrec : IsRecursiveEst D Δ (fun _ ↦ 1) E_err) (T : ℕ) :
    ∑ t ∈ range (T + 1), Δ t + D (T + 1) ≤ D 0 + ∑ t ∈ range (T + 1), E_err t := by
  induction T with
  | zero =>
    have h0 := isRecursiveEst_iff.mp hrec 0
    simp only [one_mul] at h0
    simpa [add_comm] using h0
  | succ T ih =>
    have hstep := isRecursiveEst_iff.mp hrec (T + 1)
    rw [one_mul] at hstep
    rw [sum_range_succ Δ (T + 1), sum_range_succ E_err (T + 1)]
    linarith

/-- General potential upper bound for `ω_t = 1` when `Δ_t ≥ 0`:
`D_T ≤ D_0 + ∑_{t < T} E_t`. -/
theorem recursiveEst_one_D_le {D Δ E_err : ℕ → ℝ}
    (hrec : IsRecursiveEst D Δ (fun _ ↦ 1) E_err)
    (hΔ : ∀ t : ℕ, 0 ≤ Δ t) (T : ℕ) :
    D T ≤ D 0 + ∑ t ∈ range T, E_err t := by
  cases T with
  | zero => simp
  | succ T =>
    have htele := recursiveEst_one_telescope hrec T
    have hsum : 0 ≤ ∑ t ∈ range (T + 1), Δ t := sum_nonneg fun t _ ↦ hΔ t
    linarith

/-- Nonincreasing potential property when `ω_t = 1`, `E_t = 0`, and `Δ_t ≥ 0`. -/
theorem recursiveEst_one_antitone {D Δ : ℕ → ℝ}
    (hrec : IsRecursiveEst D Δ (fun _ ↦ 1) (fun _ ↦ 0))
    (hΔ : ∀ t : ℕ, 0 ≤ Δ t) {m n : ℕ} (hmn : m ≤ n) :
    D n ≤ D m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := isRecursiveEst_iff.mp hrec (m + k)
    simp only [one_mul, add_zero] at hstep
    have hk := hΔ (m + k)
    have hih := ih (Nat.le_add_right m k)
    rw [← add_assoc]
    linarith

/-- Case 1 last-iterate bound: when `ω_t = 1`, `E_t = 0`, `Δ_t ≥ 0`, and `S_t * opt_t ≤ D_t`
with `0 < S_t`, we have `opt_t ≤ D_0 / S_t`. -/
theorem recursiveEst_one_case1_last {D Δ S opt : ℕ → ℝ}
    (hrec : IsRecursiveEst D Δ (fun _ ↦ 1) (fun _ ↦ 0))
    (hΔ : ∀ t : ℕ, 0 ≤ Δ t) {t : ℕ} (hS : 0 < S t) (hopt : S t * opt t ≤ D t) :
    opt t ≤ D 0 / S t := by
  have hD : D t ≤ D 0 := by
    have hle := recursiveEst_one_D_le hrec hΔ t
    simpa using hle
  rw [le_div_iff₀ hS]
  linarith

/-- Case 2 weighted-average bound: when `ω_t = 1`, `0 ≤ D_{T+1}`, `γ_t * meas_t ≤ Δ_t`, and
`S_T = ∑_{t ≤ T} γ_t > 0`, we have
`S_T⁻¹ * ∑_{t ≤ T} γ_t * meas_t ≤ S_T⁻¹ * (D_0 + ∑_{t ≤ T} E_t)`. -/
theorem recursiveEst_one_case2_avg {D Δ E_err γ meas : ℕ → ℝ}
    (hrec : IsRecursiveEst D Δ (fun _ ↦ 1) E_err) {T : ℕ}
    (hD : 0 ≤ D (T + 1)) (hΔ : ∀ t ≤ T, γ t * meas t ≤ Δ t)
    (hS : 0 < ∑ t ∈ range (T + 1), γ t) :
    (∑ t ∈ range (T + 1), γ t)⁻¹ * ∑ t ∈ range (T + 1), γ t * meas t ≤
      (∑ t ∈ range (T + 1), γ t)⁻¹ * (D 0 + ∑ t ∈ range (T + 1), E_err t) := by
  have htele := recursiveEst_one_telescope hrec T
  have hsum : ∑ t ∈ range (T + 1), γ t * meas t ≤ ∑ t ∈ range (T + 1), Δ t :=
    sum_le_sum fun t ht ↦ hΔ t (Nat.lt_succ_iff.mp (mem_range.mp ht))
  have hbound : ∑ t ∈ range (T + 1), γ t * meas t ≤ D 0 + ∑ t ∈ range (T + 1), E_err t := by
    linarith
  exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hS.le)

/-- Linear contraction bound for constant `ω ∈ (0, 1)` and `E_t = 0`: `D_t ≤ ω ^ t * D_0`. -/
theorem recursiveEst_contraction_linear {D Δ : ℕ → ℝ} {ω : ℝ}
    (hrec : IsRecursiveEst D Δ (fun _ ↦ ω) (fun _ ↦ 0))
    (hω0 : 0 < ω) (hΔ : ∀ t : ℕ, 0 ≤ Δ t) (t : ℕ) :
    D t ≤ ω ^ t * D 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := isRecursiveEst_iff.mp hrec t
    have hmul : ω * D t ≤ ω * (ω ^ t * D 0) := mul_le_mul_of_nonneg_left ih hω0.le
    have hpow : ω * (ω ^ t * D 0) = ω ^ (t + 1) * D 0 := by ring
    linarith [hΔ t]

/-- Linear contraction bound with bounded error `E_t ≤ E_bar` (`0 ≤ E_bar`) and `ω ∈ (0, 1)`:
`D_t ≤ ω ^ t * D_0 + E_bar / (1 - ω)`. -/
theorem recursiveEst_contraction_bounded_err {D Δ E_err : ℕ → ℝ} {ω E_bar : ℝ}
    (hrec : IsRecursiveEst D Δ (fun _ ↦ ω) E_err)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hEbar : 0 ≤ E_bar)
    (hΔ : ∀ t : ℕ, 0 ≤ Δ t) (hE : ∀ t : ℕ, E_err t ≤ E_bar) (t : ℕ) :
    D t ≤ ω ^ t * D 0 + E_bar / (1 - ω) := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω1
  induction t with
  | zero =>
    simp only [pow_zero, one_mul, le_add_iff_nonneg_right]
    exact div_nonneg hEbar h1ω.le
  | succ t ih =>
    have hstep := isRecursiveEst_iff.mp hrec t
    have hmul : ω * D t ≤ ω * (ω ^ t * D 0 + E_bar / (1 - ω)) :=
      mul_le_mul_of_nonneg_left ih hω0.le
    have halg : ω * (ω ^ t * D 0 + E_bar / (1 - ω)) + E_bar =
        ω ^ (t + 1) * D 0 + E_bar / (1 - ω) := by
      have hne : 1 - ω ≠ 0 := h1ω.ne'
      field_simp [hne]
      ring
    linarith [hΔ t, hE t]

end RecursiveFramework

/-! ### 2. Subgradient method -/

section SubgradientMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order supporting-hyperplane condition `IsMuConvex 0 F g` implies global convexity
`ConvexOn ℝ univ F`. -/
theorem convexOn_of_isMuConvex_zero {F : E → ℝ} {g : E → E} (hconv : IsMuConvex 0 F g) :
    ConvexOn ℝ univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hzx := isMuConvex_iff.mp hconv z x
  have hzy := isMuConvex_iff.mp hconv z y
  simp only [zero_div, zero_mul, add_zero] at hzx hzy
  have hx' := mul_le_mul_of_nonneg_left hzx ha
  have hy' := mul_le_mul_of_nonneg_left hzy hb
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    simp only [z, smul_sub]
    have h1 : a • x + b • y - (a • (a • x + b • y) + b • (a • x + b • y)) =
        (1 - (a + b)) • (a • x + b • y) := by
      rw [sub_smul, one_smul, add_smul]
    rw [show a • x - a • (a • x + b • y) + (b • y - b • (a • x + b • y)) =
        a • x + b • y - (a • (a • x + b • y) + b • (a • x + b • y)) by abel,
      h1, hab, sub_self, zero_smul]
  have hlin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hsum : a * F z + b * F z ≤ a * F x + b * F y := by linarith
  have hfz : a * F z + b * F z = F z := by
    rw [← add_mul, hab, one_mul]
  simpa [smul_eq_mul] using hfz ▸ hsum

/-- Exact Euclidean step identity for a gradient/subgradient step `w - η • g`:
`η * ⟪g, w - wRef⟫_ℝ = 1/2 * ‖w - wRef‖^2 - 1/2 * ‖(w - η • g) - wRef‖^2 + η^2 / 2 * ‖g‖^2`. -/
theorem subgradient_step_identity (w wRef g : E) (η : ℝ) :
    η * ⟪g, w - wRef⟫_ℝ =
      1 / 2 * ‖w - wRef‖ ^ 2 - 1 / 2 * ‖(w - η • g) - wRef‖ ^ 2 + η ^ 2 / 2 * ‖g‖ ^ 2 := by
  have hrew : (w - η • g) - wRef = (w - wRef) - η • g := by abel
  rw [hrew, norm_sub_sq_real (w - wRef) (η • g), real_inner_smul_right,
    real_inner_comm (w - wRef) g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Recursive estimate (`ω_t = 1`) for the convex subgradient method
`w = steepestDescentSeq g η w0`. -/
theorem subgradient_isRecursiveEst {F : E → ℝ} {g : E → E} {η : ℕ → ℝ} {w0 : E}
    (hconv : IsMuConvex 0 F g) (hη : ∀ t : ℕ, 0 ≤ η t) (wRef : E) :
    IsRecursiveEst
      (fun t ↦ 1 / 2 * ‖steepestDescentSeq g η w0 t - wRef‖ ^ 2)
      (fun t ↦ η t * (F (steepestDescentSeq g η w0 t) - F wRef))
      (fun _ ↦ 1)
      (fun t ↦ η t ^ 2 / 2 * ‖g (steepestDescentSeq g η w0 t)‖ ^ 2) := by
  rw [isRecursiveEst_iff]
  intro t
  set w := steepestDescentSeq g η w0
  have hid := subgradient_step_identity (w t) wRef (g (w t)) (η t)
  have hsub := isMuConvex_iff.mp hconv (w t) wRef
  simp only [zero_div, zero_mul, add_zero] at hsub
  have hconv_gap : F (w t) - F wRef ≤ ⟪g (w t), w t - wRef⟫_ℝ := by
    rw [show wRef - w t = -(w t - wRef) by abel, inner_neg_right] at hsub
    linarith
  have hmul := mul_le_mul_of_nonneg_left hconv_gap (hη t)
  have hw_succ : w (t + 1) = w t - η t • g (w t) := steepestDescentSeq_succ g η w0 t
  rw [hw_succ]
  linarith

/-- Jensen's inequality for the weighted iterate average `weightedAvg w γ T` of a convex
function `F`: `F (weightedAvg w γ T) - F wRef ≤ S_T⁻¹ * ∑_{t ≤ T} γ_t * (F (w t) - F wRef)`. -/
theorem weightedAvg_convex_sub_le {F : E → ℝ} (hconv : ConvexOn ℝ univ F)
    {w : ℕ → E} {γ : ℕ → ℝ} {T : ℕ} (hγ : ∀ t ≤ T, 0 ≤ γ t)
    (hS : 0 < ∑ t ∈ range (T + 1), γ t) (wRef : E) :
    F (weightedAvg w γ T) - F wRef ≤
      (∑ t ∈ range (T + 1), γ t)⁻¹ * ∑ t ∈ range (T + 1), γ t * (F (w t) - F wRef) := by
  set S : ℝ := ∑ t ∈ range (T + 1), γ t
  have hS0 : S ≠ 0 := hS.ne'
  let α : ℕ → ℝ := fun t ↦ S⁻¹ * γ t
  have hα_nonneg : ∀ t ∈ range (T + 1), 0 ≤ α t := fun t ht ↦
    mul_nonneg (inv_nonneg.mpr hS.le) (hγ t (Nat.lt_succ_iff.mp (mem_range.mp ht)))
  have hα_sum : ∑ t ∈ range (T + 1), α t = 1 := by
    simp only [α, ← mul_sum]
    exact inv_mul_cancel₀ hS0
  have hmem : ∀ t ∈ range (T + 1), w t ∈ (univ : Set E) := fun _ _ ↦ mem_univ _
  have hjensen := hconv.map_sum_le hα_nonneg hα_sum hmem
  have havg : weightedAvg w γ T = ∑ t ∈ range (T + 1), α t • w t := by
    rw [weightedAvg_def, smul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul]
  rw [← havg] at hjensen
  simp only [smul_eq_mul] at hjensen
  have hrhs : ∑ t ∈ range (T + 1), α t * F (w t) - F wRef =
      S⁻¹ * ∑ t ∈ range (T + 1), γ t * (F (w t) - F wRef) := by
    simp only [α, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum, ← sum_mul]
    have hSw : S⁻¹ * (S * F wRef) = F wRef := by
      rw [← mul_assoc, inv_mul_cancel₀ hS0, one_mul]
    linarith
  linarith

/-- Convergence rate of the weighted-average subgradient method with `‖g(w^t)‖ ≤ M`:
`F (weightedAvg w η T) - F wStar ≤ 1/(2 S_T) * ‖w0 - wStar‖^2 + M^2/(2 S_T) * ∑_{t ≤ T} η_t^2`. -/
theorem subgradient_avg_convergence_rate {F : E → ℝ} {g : E → E} {η : ℕ → ℝ} {w0 wStar : E}
    {M : ℝ} {T : ℕ} (hconv : IsMuConvex 0 F g) (hη : ∀ t : ℕ, 0 ≤ η t)
    (hS : 0 < ∑ t ∈ range (T + 1), η t)
    (hM : ∀ t ≤ T, ‖g (steepestDescentSeq g η w0 t)‖ ≤ M) :
    F (weightedAvg (steepestDescentSeq g η w0) η T) - F wStar ≤
      1 / (2 * ∑ t ∈ range (T + 1), η t) * ‖w0 - wStar‖ ^ 2 +
        M ^ 2 / (2 * ∑ t ∈ range (T + 1), η t) * ∑ t ∈ range (T + 1), η t ^ 2 := by
  set w := steepestDescentSeq g η w0
  set S : ℝ := ∑ t ∈ range (T + 1), η t
  have hjen := weightedAvg_convex_sub_le (convexOn_of_isMuConvex_zero hconv)
    (fun t _ ↦ hη t) hS wStar (w := w)
  have hrec := subgradient_isRecursiveEst hconv hη wStar (w0 := w0)
  have hD : 0 ≤ 1 / 2 * ‖w (T + 1) - wStar‖ ^ 2 := by positivity
  have hcase2 := recursiveEst_one_case2_avg hrec hD (fun t _ ↦ le_rfl) hS
  rw [steepestDescentSeq_zero] at hcase2
  have hsq : ∑ t ∈ range (T + 1), η t ^ 2 / 2 * ‖g (w t)‖ ^ 2 ≤
      M ^ 2 / 2 * ∑ t ∈ range (T + 1), η t ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun t ht ↦ ?_
    have hmt := hM t (Nat.lt_succ_iff.mp (mem_range.mp ht))
    have hgn : ‖g (w t)‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (g (w t))]
    have hhalf : 0 ≤ η t ^ 2 / 2 := by positivity
    calc η t ^ 2 / 2 * ‖g (w t)‖ ^ 2 ≤ η t ^ 2 / 2 * M ^ 2 :=
          mul_le_mul_of_nonneg_left hgn hhalf
      _ = M ^ 2 / 2 * η t ^ 2 := by ring
  have hdiv : S⁻¹ * (1 / 2 * ‖w0 - wStar‖ ^ 2 + ∑ t ∈ range (T + 1), η t ^ 2 / 2 * ‖g (w t)‖ ^ 2) ≤
      1 / (2 * S) * ‖w0 - wStar‖ ^ 2 + M ^ 2 / (2 * S) * ∑ t ∈ range (T + 1), η t ^ 2 := by
    have hbound : 1 / 2 * ‖w0 - wStar‖ ^ 2 + ∑ t ∈ range (T + 1), η t ^ 2 / 2 * ‖g (w t)‖ ^ 2 ≤
        1 / 2 * ‖w0 - wStar‖ ^ 2 + M ^ 2 / 2 * ∑ t ∈ range (T + 1), η t ^ 2 := by linarith
    calc S⁻¹ * (1 / 2 * ‖w0 - wStar‖ ^ 2 + ∑ t ∈ range (T + 1), η t ^ 2 / 2 * ‖g (w t)‖ ^ 2)
        ≤ S⁻¹ * (1 / 2 * ‖w0 - wStar‖ ^ 2 + M ^ 2 / 2 * ∑ t ∈ range (T + 1), η t ^ 2) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hS.le)
      _ = 1 / (2 * S) * ‖w0 - wStar‖ ^ 2 + M ^ 2 / (2 * S) * ∑ t ∈ range (T + 1), η t ^ 2 := by
          ring
  exact hjen.trans (hcase2.trans hdiv)

/-- Under square-summable and non-summable stepsizes (`∑ η_t^2 < ∞`, `∑_{t ≤ T} η_t → ∞`),
the subgradient upper bound tends to `0`. -/
theorem subgradient_tendsto_zero {η : ℕ → ℝ} (Rsq M : ℝ)
    (hsum : Summable fun t ↦ η t ^ 2)
    (htop : Tendsto (fun T ↦ ∑ t ∈ range (T + 1), η t) atTop atTop) :
    Tendsto (fun T ↦ 1 / (2 * ∑ t ∈ range (T + 1), η t) * Rsq +
        M ^ 2 / (2 * ∑ t ∈ range (T + 1), η t) * ∑ t ∈ range (T + 1), η t ^ 2)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun T ↦ (∑ t ∈ range (T + 1), η t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have ht1 : Tendsto (fun T ↦ 1 / (2 * ∑ t ∈ range (T + 1), η t) * Rsq) atTop (𝓝 0) := by
    have h := (hinv.const_mul (Rsq / 2))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hr2 : Tendsto (fun T ↦ ∑ t ∈ range (T + 1), η t ^ 2) atTop (𝓝 (∑' t, η t ^ 2)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto
      (fun T ↦ M ^ 2 / (2 * ∑ t ∈ range (T + 1), η t) * ∑ t ∈ range (T + 1), η t ^ 2)
      atTop (𝓝 0) := by
    have h := ((hinv.mul hr2).const_mul (M ^ 2 / 2))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  simpa using ht1.add ht2

/-- Under square-summable and non-summable stepsizes and bounded subgradients at a minimizer
`wStar`, the weighted average objective converges to `F wStar`. -/
theorem subgradient_avg_tendsto {F : E → ℝ} {g : E → E} {η : ℕ → ℝ} {w0 wStar : E} {M : ℝ}
    (hconv : IsMuConvex 0 F g) (hmin : IsMinOn F univ wStar)
    (hη : ∀ t : ℕ, 0 ≤ η t) (hη0 : 0 < η 0)
    (hM : ∀ t : ℕ, ‖g (steepestDescentSeq g η w0 t)‖ ≤ M)
    (hsum : Summable fun t ↦ η t ^ 2)
    (htop : Tendsto (fun T ↦ ∑ t ∈ range (T + 1), η t) atTop atTop) :
    Tendsto (fun T ↦ F (weightedAvg (steepestDescentSeq g η w0) η T) - F wStar)
      atTop (𝓝 0) := by
  have hS : ∀ T : ℕ, 0 < ∑ t ∈ range (T + 1), η t := fun T ↦ by
    have hge : η 0 ≤ ∑ t ∈ range (T + 1), η t :=
      single_le_sum (fun t _ ↦ hη t) (mem_range.mpr (Nat.succ_pos T))
    exact hη0.trans_le hge
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (subgradient_tendsto_zero (‖w0 - wStar‖ ^ 2) M hsum htop)
    (fun T ↦ sub_nonneg.mpr (hmin (mem_univ _)))
    (fun T ↦ subgradient_avg_convergence_rate hconv hη (hS T) (fun t _ ↦ hM t))

end SubgradientMethod

/-! ### 3. Nonconvex smooth gradient descent -/

section NonconvexSmoothGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One-step descent inequality for `L`-smooth gradient descent `wNext = w - η • g w`:
`F wNext ≤ F w - η * (1 - L * η / 2) * ‖g w‖ ^ 2`. -/
theorem gd_nonconvex_descent {L : ℝ} {F : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L F g) (w : E) (η : ℝ) :
    F (w - η • g w) ≤ F w - η * (1 - L * η / 2) * ‖g w‖ ^ 2 := by
  have hquad := hL.apply_le_add_inner_add_div_norm_sq w (w - η • g w)
  have hdiff : (w - η • g w) - w = -(η • g w) := by abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
  linarith

/-- Recursive estimate (`ω_t = 1`, `E_t = 0`) for nonconvex `L`-smooth gradient descent
with stepsizes `η`. -/
theorem gd_nonconvex_isRecursiveEst {L : ℝ} {F : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L F g) (η : ℕ → ℝ) (w0 : E) (FStar : ℝ) :
    IsRecursiveEst
      (fun t ↦ F (steepestDescentSeq g η w0 t) - FStar)
      (fun t ↦ η t * (1 - L * η t / 2) * ‖g (steepestDescentSeq g η w0 t)‖ ^ 2)
      (fun _ ↦ 1) (fun _ ↦ 0) := by
  rw [isRecursiveEst_iff]
  intro t
  rw [one_mul, add_zero, steepestDescentSeq_succ]
  linarith [gd_nonconvex_descent hL (steepestDescentSeq g η w0 t) (η t)]

/-- Weighted-average squared-gradient bound for nonconvex `L`-smooth gradient descent when
`0 < η_t` and `L * η_t < 2` and `FStar ≤ F x` globally. -/
theorem gd_nonconvex_avg_rate {L : ℝ} {F : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L F g) {η : ℕ → ℝ} {w0 : E} {FStar : ℝ} {T : ℕ}
    (hη_pos : ∀ t ≤ T, 0 < η t) (hη_upp : ∀ t ≤ T, L * η t < 2)
    (hFStar : ∀ x : E, FStar ≤ F x) :
    (∑ t ∈ range (T + 1), η t * (1 - L * η t / 2))⁻¹ *
        ∑ t ∈ range (T + 1), (η t * (1 - L * η t / 2)) *
          ‖g (steepestDescentSeq g η w0 t)‖ ^ 2 ≤
      (F w0 - FStar) / ∑ t ∈ range (T + 1), η t * (1 - L * η t / 2) := by
  set γ : ℕ → ℝ := fun t ↦ η t * (1 - L * η t / 2)
  have hγ_pos : ∀ t ∈ range (T + 1), 0 < γ t := fun t ht ↦ by
    have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
    exact mul_pos (hη_pos t htT) (by linarith [hη_upp t htT])
  have hS_pos : 0 < ∑ t ∈ range (T + 1), γ t :=
    sum_pos hγ_pos ⟨0, mem_range.mpr (Nat.succ_pos T)⟩
  have hrec := gd_nonconvex_isRecursiveEst hL η w0 FStar
  have hD : 0 ≤ F (steepestDescentSeq g η w0 (T + 1)) - FStar :=
    sub_nonneg.mpr (hFStar _)
  have hcase2 := recursiveEst_one_case2_avg hrec hD (fun t _ ↦ le_rfl) hS_pos
  simpa [γ, div_eq_inv_mul] using hcase2

/-- Best-iterate squared-gradient bound for nonconvex `L`-smooth gradient descent:
there exists `t0 ≤ T` attaining the minimum gradient norm squared over `0 ≤ t ≤ T`, bounded
by the weighted average and `(F w0 - FStar) / S_T`. -/
theorem gd_nonconvex_best_rate {L : ℝ} {F : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L F g) {η : ℕ → ℝ} {w0 : E} {FStar : ℝ} {T : ℕ}
    (hη_pos : ∀ t ≤ T, 0 < η t) (hη_upp : ∀ t ≤ T, L * η t < 2)
    (hFStar : ∀ x : E, FStar ≤ F x) :
    let w := steepestDescentSeq g η w0
    let γ : ℕ → ℝ := fun t ↦ η t * (1 - L * η t / 2)
    let S : ℝ := ∑ t ∈ range (T + 1), γ t
    ∃ t0 ≤ T,
      (∀ t ≤ T, ‖g (w t0)‖ ^ 2 ≤ ‖g (w t)‖ ^ 2) ∧
      ‖g (w t0)‖ ^ 2 ≤ S⁻¹ * ∑ t ∈ range (T + 1), γ t * ‖g (w t)‖ ^ 2 ∧
      S⁻¹ * ∑ t ∈ range (T + 1), γ t * ‖g (w t)‖ ^ 2 ≤ (F w0 - FStar) / S := by
  intro w γ S
  have hne : (range (T + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos T)⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ := exists_min_image (range (T + 1)) (fun t ↦ ‖g (w t)‖ ^ 2) hne
  have ht0_le : t0 ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht0_mem)
  have hγ_pos : ∀ t ∈ range (T + 1), 0 < γ t := fun t ht ↦ by
    have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
    exact mul_pos (hη_pos t htT) (by linarith [hη_upp t htT])
  have hS_pos : 0 < S := sum_pos hγ_pos hne
  have hmin_le : ‖g (w t0)‖ ^ 2 ≤ S⁻¹ * ∑ t ∈ range (T + 1), γ t * ‖g (w t)‖ ^ 2 := by
    have hsum : S * ‖g (w t0)‖ ^ 2 ≤ ∑ t ∈ range (T + 1), γ t * ‖g (w t)‖ ^ 2 := by
      calc S * ‖g (w t0)‖ ^ 2 = ∑ t ∈ range (T + 1), γ t * ‖g (w t0)‖ ^ 2 := by rw [sum_mul]
        _ ≤ ∑ t ∈ range (T + 1), γ t * ‖g (w t)‖ ^ 2 :=
            sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (ht0_min t ht) (hγ_pos t ht).le
    rw [← inv_mul_cancel_left₀ hS_pos.ne' (‖g (w t0)‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hS_pos.le)
  exact ⟨t0, ht0_le, fun t ht ↦ ht0_min t (mem_range.mpr (Nat.lt_succ_of_le ht)),
    hmin_le, gd_nonconvex_avg_rate hL hη_pos hη_upp hFStar⟩

end NonconvexSmoothGD

/-! ### 4. Smooth convex gradient descent (`η_t = 1 / L`) -/

section SmoothConvexGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Recursive estimate (`ω_t = 1`, `E_t = 0`) for smooth convex gradient descent with
stepsize `η_t = 1 / L`. -/
theorem gd_smooth_convex_isRecursiveEst {L : ℝ} {F : E → ℝ} {g : E → E}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 wStar : E) :
    let w := steepestDescentSeq g (fun _ ↦ 1 / L) w0
    IsRecursiveEst
      (fun t ↦ L / 2 * ‖w t - wStar‖ ^ 2 + (t : ℝ) * (F (w t) - F wStar))
      (fun t ↦ (t : ℝ) / (2 * L) * ‖g (w t)‖ ^ 2)
      (fun _ ↦ 1) (fun _ ↦ 0) := by
  intro w
  rw [isRecursiveEst_iff]
  intro t
  have hw_succ : w (t + 1) = w t - (1 / L) • g (w t) :=
    steepestDescentSeq_succ g (fun _ ↦ 1 / L) w0 t
  have hid := subgradient_step_identity (w t) wStar (g (w t)) (1 / L)
  have hidL : L / 2 * ‖w (t + 1) - wStar‖ ^ 2 + ⟪g (w t), w t - wStar⟫_ℝ =
      L / 2 * ‖w t - wStar‖ ^ 2 + 1 / (2 * L) * ‖g (w t)‖ ^ 2 := by
    have hmul := congr_arg (fun r ↦ L * r) hid
    rw [hw_succ]
    have h1 : L * (1 / L * ⟪g (w t), w t - wStar⟫_ℝ) = ⟪g (w t), w t - wStar⟫_ℝ := by
      field_simp [hLpos.ne']
    have h2 : L * (1 / 2 * ‖w t - wStar‖ ^ 2 -
        1 / 2 * ‖w t - (1 / L) • g (w t) - wStar‖ ^ 2 +
        (1 / L) ^ 2 / 2 * ‖g (w t)‖ ^ 2) =
        L / 2 * ‖w t - wStar‖ ^ 2 - L / 2 * ‖w t - (1 / L) • g (w t) - wStar‖ ^ 2 +
          1 / (2 * L) * ‖g (w t)‖ ^ 2 := by
      field_simp [hLpos.ne']
    linarith [hmul]
  have hdesc := gd_nonconvex_descent hL (w t) (1 / L)
  have hdesc1 : F (w (t + 1)) - F wStar + 1 / (2 * L) * ‖g (w t)‖ ^ 2 ≤ F (w t) - F wStar := by
    rw [hw_succ]
    have halg : 1 / L * (1 - L * (1 / L) / 2) * ‖g (w t)‖ ^ 2 = 1 / (2 * L) * ‖g (w t)‖ ^ 2 := by
      field_simp [hLpos.ne']
      ring
    linarith
  have hdesc_mul : ((t : ℝ) + 1) * (F (w (t + 1)) - F wStar) +
      ((t : ℝ) + 1) / (2 * L) * ‖g (w t)‖ ^ 2 ≤ ((t : ℝ) + 1) * (F (w t) - F wStar) := by
    have hmul := mul_le_mul_of_nonneg_left hdesc1 (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    have hrew : ((t : ℝ) + 1) * (F (w (t + 1)) - F wStar + 1 / (2 * L) * ‖g (w t)‖ ^ 2) =
        ((t : ℝ) + 1) * (F (w (t + 1)) - F wStar) +
          ((t : ℝ) + 1) / (2 * L) * ‖g (w t)‖ ^ 2 := by ring
    linarith
  have hsplit : ((t : ℝ) + 1) / (2 * L) * ‖g (w t)‖ ^ 2 =
      (t : ℝ) / (2 * L) * ‖g (w t)‖ ^ 2 + 1 / (2 * L) * ‖g (w t)‖ ^ 2 := by ring
  have hgap : F (w t) - F wStar ≤ ⟪g (w t), w t - wStar⟫_ℝ := by
    have hsub := isMuConvex_iff.mp hconv (w t) wStar
    simp only [zero_div, zero_mul, add_zero] at hsub
    rw [show wStar - w t = -(w t - wStar) by abel, inner_neg_right] at hsub
    linarith
  push_cast
  linarith

/-- Last-iterate `O(1 / (t + 1))` objective residual bound for smooth convex gradient descent
with stepsize `η_t = 1 / L`. -/
theorem gd_smooth_convex_last_rate {L : ℝ} {F : E → ℝ} {g : E → E}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 wStar : E) (t : ℕ) :
    let w := steepestDescentSeq g (fun _ ↦ 1 / L) w0
    F (w (t + 1)) - F wStar ≤ L * ‖w0 - wStar‖ ^ 2 / (2 * ((t : ℝ) + 1)) := by
  intro w
  have hrec := gd_smooth_convex_isRecursiveEst hLpos hconv hL w0 wStar
  have hΔ : ∀ k : ℕ, 0 ≤ (k : ℝ) / (2 * L) * ‖g (w k)‖ ^ 2 := fun k ↦ by positivity
  have hD := recursiveEst_one_D_le hrec hΔ (t + 1)
  simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero, steepestDescentSeq_zero,
    Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at hD
  have hnorm : 0 ≤ L / 2 * ‖w (t + 1) - wStar‖ ^ 2 := by positivity
  have hprod : ((t : ℝ) + 1) * (F (w (t + 1)) - F wStar) ≤ L / 2 * ‖w0 - wStar‖ ^ 2 := by
    linarith
  have htpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((t : ℝ) + 1))]
  nlinarith [mul_le_mul_of_nonneg_left hprod zero_le_two]

/-- Weighted squared-gradient sum bound `∑_{t ≤ T} t * ‖g(w^t)‖^2 ≤ L^2 * ‖w0 - wStar‖^2`
for smooth convex gradient descent with `η_t = 1 / L`. -/
theorem gd_smooth_convex_sum_grad_sq_le {L : ℝ} {F : E → ℝ} {g : E → E}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 : E) {wStar : E}
    (hmin : IsMinOn F univ wStar) (T : ℕ) :
    let w := steepestDescentSeq g (fun _ ↦ 1 / L) w0
    ∑ t ∈ range (T + 1), (t : ℝ) * ‖g (w t)‖ ^ 2 ≤ L ^ 2 * ‖w0 - wStar‖ ^ 2 := by
  intro w
  have hrec := gd_smooth_convex_isRecursiveEst hLpos hconv hL w0 wStar
  have htele := recursiveEst_one_telescope hrec T
  simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero, steepestDescentSeq_zero,
    Nat.cast_zero, zero_mul] at htele
  have hD_nonneg : 0 ≤ L / 2 * ‖w (T + 1) - wStar‖ ^ 2 +
      ((T + 1 : ℕ) : ℝ) * (F (w (T + 1)) - F wStar) := by
    have hgap : 0 ≤ F (w (T + 1)) - F wStar := sub_nonneg.mpr (hmin (mem_univ _))
    positivity
  have hsum_div : ∑ t ∈ range (T + 1), (t : ℝ) / (2 * L) * ‖g (w t)‖ ^ 2 ≤
      L / 2 * ‖w0 - wStar‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_div (by positivity : 0 ≤ 2 * L)
  rw [mul_sum] at hmul
  have hrew : ∑ t ∈ range (T + 1), 2 * L * ((t : ℝ) / (2 * L) * ‖g (w t)‖ ^ 2) =
      ∑ t ∈ range (T + 1), (t : ℝ) * ‖g (w t)‖ ^ 2 := by
    refine sum_congr rfl fun t _ ↦ ?_
    field_simp [hLpos.ne']
  have hrhs : 2 * L * (L / 2 * ‖w0 - wStar‖ ^ 2) = L ^ 2 * ‖w0 - wStar‖ ^ 2 := by ring
  linarith

/-- Fejér distance bound `‖w^t - wStar‖ ≤ ‖w0 - wStar‖` for smooth convex gradient descent
with `η_t = 1 / L`. -/
theorem gd_smooth_convex_dist_le {L : ℝ} {F : E → ℝ} {g : E → E}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 : E) {wStar : E}
    (hmin : IsMinOn F univ wStar) (t : ℕ) :
    ‖steepestDescentSeq g (fun _ ↦ 1 / L) w0 t - wStar‖ ≤ ‖w0 - wStar‖ := by
  set w := steepestDescentSeq g (fun _ ↦ 1 / L) w0
  have hrec := gd_smooth_convex_isRecursiveEst hLpos hconv hL w0 wStar
  have hΔ : ∀ k : ℕ, 0 ≤ (k : ℝ) / (2 * L) * ‖g (w k)‖ ^ 2 := fun k ↦ by positivity
  have hD := recursiveEst_one_D_le hrec hΔ t
  simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero, steepestDescentSeq_zero,
    Nat.cast_zero, zero_mul] at hD
  have hgap : 0 ≤ (t : ℝ) * (F (w t) - F wStar) :=
    mul_nonneg (Nat.cast_nonneg t) (sub_nonneg.mpr (hmin (mem_univ _)))
  have hsq : L / 2 * ‖w t - wStar‖ ^ 2 ≤ L / 2 * ‖w0 - wStar‖ ^ 2 := by linarith
  have hsq' : ‖w t - wStar‖ ^ 2 ≤ ‖w0 - wStar‖ ^ 2 := by
    nlinarith [div_pos hLpos zero_lt_two]
  by_contra! hlt
  nlinarith [norm_nonneg (w t - wStar), norm_nonneg (w0 - wStar)]

end SmoothConvexGD

/-! ### 5. Nesterov accelerated gradient method and Section 2.7(e) erratum -/

section NesterovAGM

/-- Predecessor parameter sequence `θ_{-1}, θ_0, θ_1, ...` for Nesterov's Lyapunov potential:
`nagThetaPrev θInit θ 0 = θInit` and `nagThetaPrev θInit θ (t + 1) = θ t`. -/
def nagThetaPrev (θInit : ℝ) (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => θInit
  | t + 1 => θ t

/-- Definitional unfolding of `nagThetaPrev`. -/
theorem nagThetaPrev_def (θInit : ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    nagThetaPrev θInit θ t = Nat.casesOn t θInit θ := by
  cases t <;> rfl

/-- Value of `nagThetaPrev` at `0`. -/
@[simp]
theorem nagThetaPrev_zero (θInit : ℝ) (θ : ℕ → ℝ) :
    nagThetaPrev θInit θ 0 = θInit := by
  rfl

/-- Value of `nagThetaPrev` at `t + 1`. -/
@[simp]
theorem nagThetaPrev_succ (θInit : ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    nagThetaPrev θInit θ (t + 1) = θ t := by
  rfl

section Equivalence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Equivalence between the momentum formulation `(nesterovMomentumW, nesterovMomentumZ)`
and the three-sequence Nesterov scheme `(nagW, nagZ)` when `u^0 = w^0`, `θ_0 = 1`, `θ_t ≠ 0`,
and `β_{t+1} = (θ_t - 1) / θ_{t+1}`. -/
theorem nesterov_momentum_threeSeq_equiv (g : E → E) (L : ℝ) (θ β : ℕ → ℝ) (w0 : E)
    (hθ0 : θ 0 = 1) (hθne : ∀ t : ℕ, θ t ≠ 0)
    (hβ : ∀ t : ℕ, β (t + 1) = (θ t - 1) / θ (t + 1)) (t : ℕ) :
    nesterovMomentumW g L β w0 t = nagW g L θ w0 w0 t ∧
      nesterovMomentumZ g L β w0 t = nagZ g L θ w0 w0 t := by
  induction t with
  | zero =>
    simp [nagZ_def, hθ0]
  | succ t ih =>
    rcases ih with ⟨ihW, ihZ⟩
    have hW_succ : nesterovMomentumW g L β w0 (t + 1) = nagW g L θ w0 w0 (t + 1) := by
      rw [nesterovMomentumW_succ, nagW_succ, ihZ]
    have hu_succ : nagU g L θ w0 w0 (t + 1) =
        θ t • nagW g L θ w0 w0 (t + 1) - (θ t - 1) • nagW g L θ w0 w0 t := by
      have hgrad : (1 / L) • g (nagZ g L θ w0 w0 t) =
          nagZ g L θ w0 w0 t - nagW g L θ w0 w0 (t + 1) := by
        rw [nagW_succ]
        abel
      have hu_eq : nagU g L θ w0 w0 t =
          θ t • nagZ g L θ w0 w0 t - (θ t - 1) • nagW g L θ w0 w0 t := by
        have hzt := congr_arg (fun v : E ↦ θ t • v) (nagZ_def g L θ w0 w0 t)
        simp only [smul_add, smul_smul] at hzt
        have hc1 : θ t * (1 - 1 / θ t) = θ t - 1 := by field_simp [hθne t]
        have hc2 : θ t * (1 / θ t) = 1 := by field_simp [hθne t]
        rw [hc1, hc2, one_smul] at hzt
        rw [hzt]
        abel
      rw [nagU_succ, show (θ t / L) • g (nagZ g L θ w0 w0 t) =
          θ t • ((1 / L) • g (nagZ g L θ w0 w0 t)) by rw [smul_smul]; ring_nf,
        hgrad, hu_eq, smul_sub]
      abel
    have hZ_succ : nesterovMomentumZ g L β w0 (t + 1) = nagZ g L θ w0 w0 (t + 1) := by
      rw [nesterovMomentumZ_succ, ihW, hW_succ, hβ t, nagZ_def, hu_succ]
      have hcW : 1 + (θ t - 1) / θ (t + 1) = 1 - 1 / θ (t + 1) + 1 / θ (t + 1) * θ t := by
        field_simp [hθne (t + 1)]; ring
      have hcW0 : (θ t - 1) / θ (t + 1) = 1 / θ (t + 1) * (θ t - 1) := by ring
      calc nagW g L θ w0 w0 (t + 1) +
            ((θ t - 1) / θ (t + 1)) • (nagW g L θ w0 w0 (t + 1) - nagW g L θ w0 w0 t)
          = (1 + (θ t - 1) / θ (t + 1)) • nagW g L θ w0 w0 (t + 1) -
              ((θ t - 1) / θ (t + 1)) • nagW g L θ w0 w0 t := by
              rw [smul_sub, add_smul, one_smul]; abel
        _ = (1 - 1 / θ (t + 1) + 1 / θ (t + 1) * θ t) • nagW g L θ w0 w0 (t + 1) -
              (1 / θ (t + 1) * (θ t - 1)) • nagW g L θ w0 w0 t := by
              rw [hcW, hcW0]
        _ = (1 - 1 / θ (t + 1)) • nagW g L θ w0 w0 (t + 1) +
              (1 / θ (t + 1)) • (θ t • nagW g L θ w0 w0 (t + 1) -
                (θ t - 1) • nagW g L θ w0 w0 t) := by
              rw [smul_sub, smul_smul, smul_smul, add_smul]; abel
    exact ⟨hW_succ, hZ_succ⟩

end Equivalence

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lyapunov potential `(nagThetaPrev θInit θ t)^2 * (F (w^t) - F wStar) + L/2 * ‖u^t - wStar‖^2`
for Nesterov's three-sequence accelerated gradient method. -/
def nagLyapunov (F : E → ℝ) (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (θInit : ℝ)
    (w0 u0 wStar : E) (t : ℕ) : ℝ :=
  (nagThetaPrev θInit θ t) ^ 2 * (F (nagW g L θ w0 u0 t) - F wStar) +
    L / 2 * ‖nagU g L θ w0 u0 t - wStar‖ ^ 2

/-- Definitional unfolding of `nagLyapunov`. -/
theorem nagLyapunov_def (F : E → ℝ) (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (θInit : ℝ)
    (w0 u0 wStar : E) (t : ℕ) :
    nagLyapunov F g L θ θInit w0 u0 wStar t =
      (nagThetaPrev θInit θ t) ^ 2 * (F (nagW g L θ w0 u0 t) - F wStar) +
        L / 2 * ‖nagU g L θ w0 u0 t - wStar‖ ^ 2 := by
  rfl

/-- Initial value `D_0` of `nagLyapunov`. -/
@[simp]
theorem nagLyapunov_zero (F : E → ℝ) (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (θInit : ℝ)
    (w0 u0 wStar : E) :
    nagLyapunov F g L θ θInit w0 u0 wStar 0 =
      θInit ^ 2 * (F w0 - F wStar) + L / 2 * ‖u0 - wStar‖ ^ 2 := by
  simp [nagLyapunov_def]

/-- Value `D_{t+1}` of `nagLyapunov`. -/
@[simp]
theorem nagLyapunov_succ (F : E → ℝ) (g : E → E) (L : ℝ) (θ : ℕ → ℝ) (θInit : ℝ)
    (w0 u0 wStar : E) (t : ℕ) :
    nagLyapunov F g L θ θInit w0 u0 wStar (t + 1) =
      (θ t) ^ 2 * (F (nagW g L θ w0 u0 (t + 1)) - F wStar) +
        L / 2 * ‖nagU g L θ w0 u0 (t + 1) - wStar‖ ^ 2 := by
  simp [nagLyapunov_def]

/-- Unified recursive estimate (`ω_t = 1`, `E_t = 0`) for Nesterov's accelerated gradient
method with `1 ≤ θ_t`. -/
theorem nesterov_isRecursiveEst {L : ℝ} {F : E → ℝ} {g : E → E} {θ : ℕ → ℝ}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (hθ : ∀ t : ℕ, 1 ≤ θ t)
    (θInit : ℝ) (w0 u0 wStar : E) :
    IsRecursiveEst
      (nagLyapunov F g L θ θInit w0 u0 wStar)
      (fun t ↦ ((nagThetaPrev θInit θ t) ^ 2 - θ t * (θ t - 1)) *
        (F (nagW g L θ w0 u0 t) - F wStar))
      (fun _ ↦ 1) (fun _ ↦ 0) := by
  rw [isRecursiveEst_iff]
  intro t
  set w := nagW g L θ w0 u0
  set u := nagU g L θ w0 u0
  set z := nagZ g L θ w0 u0
  have hθt_pos : 0 < θ t := lt_of_lt_of_le zero_lt_one (hθ t)
  have hθt_ne : θ t ≠ 0 := hθt_pos.ne'
  set a : ℝ := 1 - 1 / θ t
  set b : ℝ := 1 / θ t
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hθt_pos).mpr (hθ t))
  have hb : 0 ≤ b := div_nonneg zero_le_one hθt_pos.le
  have hab : a + b = 1 := by ring
  set v : E := a • w t + b • wStar
  have hzv : z t - v = b • (u t - wStar) := by
    simp only [z, v, nagZ_def, a, b, smul_sub]
    abel
  have hconv_zv : F (z t) - F v ≤ b * ⟪g (z t), u t - wStar⟫_ℝ := by
    have hsub := isMuConvex_iff.mp hconv (z t) v
    simp only [zero_div, zero_mul, add_zero] at hsub
    rw [show v - z t = -(z t - v) by abel, hzv, inner_neg_right, real_inner_smul_right] at hsub
    linarith
  have hconv_v : F v ≤ a * F (w t) + b * F wStar := by
    simpa [v, smul_eq_mul] using (convexOn_of_isMuConvex_zero hconv).2 (mem_univ _) (mem_univ _)
      ha hb hab
  have h1_base : F (z t) - F wStar ≤
      a * (F (w t) - F wStar) + b * ⟪g (z t), u t - wStar⟫_ℝ := by
    have : a * F (w t) + b * F wStar - F wStar = a * (F (w t) - F wStar) := by
      rw [show F wStar = (a + b) * F wStar by rw [hab, one_mul]]; ring
    linarith
  have h1 : (θ t) ^ 2 * (F (z t) - F wStar) ≤
      θ t * (θ t - 1) * (F (w t) - F wStar) + θ t * ⟪g (z t), u t - wStar⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left h1_base (sq_nonneg (θ t))
    have hc1 : (θ t) ^ 2 * a = θ t * (θ t - 1) := by dsimp [a]; field_simp [hθt_ne]
    have hc2 : (θ t) ^ 2 * b = θ t := by dsimp [b]; field_simp [hθt_ne]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hc1, hc2] at hmul
    exact hmul
  have hid := subgradient_step_identity (u t) wStar (g (z t)) (θ t / L)
  have h2 : L / 2 * ‖u (t + 1) - wStar‖ ^ 2 + θ t * ⟪g (z t), u t - wStar⟫_ℝ =
      L / 2 * ‖u t - wStar‖ ^ 2 + (θ t) ^ 2 / (2 * L) * ‖g (z t)‖ ^ 2 := by
    have hmul := congr_arg (fun r ↦ L * r) hid
    rw [show u (t + 1) = u t - (θ t / L) • g (z t) from nagU_succ g L θ w0 u0 t]
    have hl : L * (θ t / L * ⟪g (z t), u t - wStar⟫_ℝ) = θ t * ⟪g (z t), u t - wStar⟫_ℝ := by
      field_simp [hLpos.ne']
    have hr : L * (1 / 2 * ‖u t - wStar‖ ^ 2 -
        1 / 2 * ‖u t - (θ t / L) • g (z t) - wStar‖ ^ 2 +
        (θ t / L) ^ 2 / 2 * ‖g (z t)‖ ^ 2) =
        L / 2 * ‖u t - wStar‖ ^ 2 - L / 2 * ‖u t - (θ t / L) • g (z t) - wStar‖ ^ 2 +
          (θ t) ^ 2 / (2 * L) * ‖g (z t)‖ ^ 2 := by
      field_simp [hLpos.ne']
    linarith [hmul]
  have hdesc := gd_nonconvex_descent hL (z t) (1 / L)
  have hdesc' : F (w (t + 1)) - F wStar + 1 / (2 * L) * ‖g (z t)‖ ^ 2 ≤ F (z t) - F wStar := by
    rw [show w (t + 1) = z t - (1 / L) • g (z t) from nagW_succ g L θ w0 u0 t]
    have halg : 1 / L * (1 - L * (1 / L) / 2) * ‖g (z t)‖ ^ 2 =
        1 / (2 * L) * ‖g (z t)‖ ^ 2 := by
      field_simp [hLpos.ne']
      ring
    linarith
  have h3 : (θ t) ^ 2 * (F (w (t + 1)) - F wStar) + (θ t) ^ 2 / (2 * L) * ‖g (z t)‖ ^ 2 ≤
      (θ t) ^ 2 * (F (z t) - F wStar) := by
    have hmul := mul_le_mul_of_nonneg_left hdesc' (sq_nonneg (θ t))
    have heq : (θ t) ^ 2 * (F (w (t + 1)) - F wStar + 1 / (2 * L) * ‖g (z t)‖ ^ 2) =
        (θ t) ^ 2 * (F (w (t + 1)) - F wStar) + (θ t) ^ 2 / (2 * L) * ‖g (z t)‖ ^ 2 := by ring
    linarith
  rw [nagLyapunov_succ, one_mul, add_zero]
  change (θ t) ^ 2 * (F (w (t + 1)) - F wStar) + L / 2 * ‖u (t + 1) - wStar‖ ^ 2 +
      ((nagThetaPrev θInit θ t) ^ 2 - θ t * (θ t - 1)) * (F (w t) - F wStar) ≤
      (nagThetaPrev θInit θ t) ^ 2 * (F (w t) - F wStar) + L / 2 * ‖u t - wStar‖ ^ 2
  linarith

/-- Repaired last-iterate Nesterov bound when initialized with `θInit = 0`:
`D_0 = L/2 * ‖w0 - wStar‖^2` and `F (w (t + 1)) - F wStar ≤ L / (2 * (θ t)^2) * ‖w0 - wStar‖^2`. -/
theorem nag_last_rate_repaired_zero_init {L : ℝ} {F : E → ℝ} {g : E → E} {θ : ℕ → ℝ}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 : E) {wStar : E}
    (hmin : IsMinOn F univ wStar) (hθ : ∀ t : ℕ, 1 ≤ θ t) (hθ0 : θ 0 = 1)
    (hθrec : ∀ t : ℕ, θ (t + 1) * (θ (t + 1) - 1) ≤ (θ t) ^ 2) (t : ℕ) :
    nagLyapunov F g L θ 0 w0 w0 wStar 0 = L / 2 * ‖w0 - wStar‖ ^ 2 ∧
      F (nagW g L θ w0 w0 (t + 1)) - F wStar ≤ L / (2 * (θ t) ^ 2) * ‖w0 - wStar‖ ^ 2 := by
  have hrec := nesterov_isRecursiveEst hLpos hconv hL hθ 0 w0 w0 wStar
  have hΔ : ∀ k : ℕ,
      0 ≤ ((nagThetaPrev 0 θ k) ^ 2 - θ k * (θ k - 1)) * (F (nagW g L θ w0 w0 k) - F wStar) := by
    intro k
    refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr (hmin (mem_univ _)))
    cases k with
    | zero => simp [hθ0]
    | succ k => exact hθrec k
  have hD := recursiveEst_one_D_le hrec hΔ (t + 1)
  simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero, nagLyapunov_zero, nagLyapunov_succ,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_add] at hD
  have hnorm : 0 ≤ L / 2 * ‖nagU g L θ w0 w0 (t + 1) - wStar‖ ^ 2 := by positivity
  have hθt : 0 < (θ t) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hθ t))
  refine ⟨by simp, ?_⟩
  have hprod : (θ t) ^ 2 * (F (nagW g L θ w0 w0 (t + 1)) - F wStar) ≤ L / 2 * ‖w0 - wStar‖ ^ 2 :=
    by linarith
  rw [show L / (2 * (θ t) ^ 2) * ‖w0 - wStar‖ ^ 2 = (L / 2 * ‖w0 - wStar‖ ^ 2) / (θ t) ^ 2 by
      ring,
    le_div_iff₀ hθt, mul_comm]
  exact hprod

/-- Even for an arbitrary initial `θInit` (such as `θ_{-1} = 1/2`), `θ 0 = 1` cancels the initial
function-gap term at step `0`, giving `D_1 ≤ L / 2 * ‖u0 - wStar‖ ^ 2`. -/
theorem nag_D1_le {L : ℝ} {F : E → ℝ} {g : E → E} {θ : ℕ → ℝ}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (hθ : ∀ t : ℕ, 1 ≤ θ t) (hθ0 : θ 0 = 1)
    (θInit : ℝ) (w0 u0 wStar : E) :
    nagLyapunov F g L θ θInit w0 u0 wStar 1 ≤ L / 2 * ‖u0 - wStar‖ ^ 2 := by
  have hstep :=
    isRecursiveEst_iff.mp (nesterov_isRecursiveEst hLpos hconv hL hθ θInit w0 u0 wStar) 0
  simp only [one_mul, add_zero, nagThetaPrev_zero, hθ0, sub_self, mul_zero, nagW_zero,
    nagLyapunov_zero] at hstep
  linarith

/-- Last-iterate Nesterov bound valid for all `t ≥ 1` and any `θInit` (including `θ_{-1} = 1/2`)
when `θ 0 = 1`: `F (w t) - F wStar ≤ L / (2 * (θ (t - 1)) ^ 2) * ‖w0 - wStar‖ ^ 2`. -/
theorem nag_last_rate_of_theta0_one {L : ℝ} {F : E → ℝ} {g : E → E} {θ : ℕ → ℝ}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 : E) {wStar : E}
    (hmin : IsMinOn F univ wStar) (hθ : ∀ t : ℕ, 1 ≤ θ t) (hθ0 : θ 0 = 1)
    (hθrec : ∀ t : ℕ, θ (t + 1) * (θ (t + 1) - 1) ≤ (θ t) ^ 2)
    (θInit : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    F (nagW g L θ w0 w0 t) - F wStar ≤ L / (2 * (θ (t - 1)) ^ 2) * ‖w0 - wStar‖ ^ 2 := by
  have hD1 := nag_D1_le hLpos hconv hL hθ hθ0 θInit w0 w0 wStar
  have hrec := nesterov_isRecursiveEst hLpos hconv hL hθ θInit w0 w0 wStar
  have hΔ : ∀ k : ℕ,
      0 ≤ ((nagThetaPrev θInit θ k) ^ 2 - θ k * (θ k - 1)) *
        (F (nagW g L θ w0 w0 k) - F wStar) := by
    intro k
    refine mul_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr (hmin (mem_univ _)))
    cases k with
    | zero => simp [hθ0, sq_nonneg]
    | succ k => exact hθrec k
  have hDt := (recursiveEst_one_antitone hrec hΔ ht).trans hD1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 1 + k = k + 1 by omega] at hDt ⊢
  rw [nagLyapunov_succ] at hDt
  rw [Nat.add_sub_cancel]
  have hnorm : 0 ≤ L / 2 * ‖nagU g L θ w0 w0 (k + 1) - wStar‖ ^ 2 := by positivity
  have hθk : 0 < (θ k) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (hθ k))
  have hprod : (θ k) ^ 2 * (F (nagW g L θ w0 w0 (k + 1)) - F wStar) ≤
      L / 2 * ‖w0 - wStar‖ ^ 2 := by linarith
  rw [show L / (2 * (θ k) ^ 2) * ‖w0 - wStar‖ ^ 2 = (L / 2 * ‖w0 - wStar‖ ^ 2) / (θ k) ^ 2 by
      ring,
    le_div_iff₀ hθk, mul_comm]
  exact hprod

/-- Concrete `O(1 / (t + 1)^2)` last-iterate rate for `θ_t = (t + 2) / 2`, valid for every
`t : ℕ` (including `t = 0`). -/
theorem nag_half_linear_theta_rate {L : ℝ} {F : E → ℝ} {g : E → E}
    (hLpos : 0 < L) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 : E) {wStar : E}
    (hmin : IsMinOn F univ wStar) (t : ℕ) :
    let θ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / 2
    F (nagW g L θ w0 w0 t) - F wStar ≤ 2 * L * ‖w0 - wStar‖ ^ 2 / ((t : ℝ) + 1) ^ 2 := by
  intro θ
  cases t with
  | zero =>
    have hsub := hL.sub_le_half_mul_norm_sub_sq_of_isMin hmin w0
    rw [nagW_zero]
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    have hnn : 0 ≤ L * ‖w0 - wStar‖ ^ 2 := mul_nonneg hLpos.le (sq_nonneg _)
    linarith
  | succ k =>
    have hθ : ∀ j : ℕ, 1 ≤ θ j := fun j ↦ by dsimp [θ]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hθ0 : θ 0 = 1 := by norm_num [θ]
    have hθrec : ∀ j : ℕ, θ (j + 1) * (θ (j + 1) - 1) ≤ (θ j) ^ 2 := fun j ↦ by
      dsimp [θ]; push_cast; nlinarith
    have hrate := nag_last_rate_of_theta0_one hLpos hconv hL w0 hmin hθ hθ0 hθrec (1 / 2)
      (Nat.succ_pos k)
    rw [show k.succ - 1 = k by omega] at hrate
    have halg : L / (2 * (θ k) ^ 2) * ‖w0 - wStar‖ ^ 2 =
        2 * L * ‖w0 - wStar‖ ^ 2 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      dsimp [θ]
      push_cast
      have hne : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith

end Convergence

end NesterovAGM

/-! ### 6. Witness, Section 2.7(e) counterexample, and Section 2.8 oracle complexity -/

section WitnessAndComplexity

/-- Concrete nontrivial witness on `ℝ`: `F w = 1/2 * w^2` with gradient `id` satisfies `0 < 1`,
`1`-smoothness, `0`-convexity, and global minimization at `wStar = 0` with `w0 = 1 ≠ wStar`. -/
theorem quadHalfSq_witness :
    let F : ℝ → ℝ := fun w ↦ w ^ 2 / 2
    let g : ℝ → ℝ := id
    (0 : ℝ) < 1 ∧
      TauCeti.HasLipschitzGrad 1 F g ∧
      IsMuConvex 0 F g ∧
      IsMinOn F univ (0 : ℝ) ∧
      (1 : ℝ) ≠ 0 := by
  have hL : TauCeti.HasLipschitzGrad 1 (fun w : ℝ ↦ w ^ 2 / 2) id := by
    simpa only [Real.norm_eq_abs, sq_abs] using TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)
  refine ⟨one_pos, hL, ?_, ?_, one_ne_zero⟩
  · rw [isMuConvex_iff]
    intro w wHat
    simp only [id_eq, Real.inner_apply, Real.norm_eq_abs, sq_abs, zero_div]
    nlinarith [sq_nonneg (wHat - w)]
  · intro w _
    dsimp only [mem_ofPred_eq]
    rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]
    exact div_nonneg (sq_nonneg w) zero_le_two

/-- Counterexample refuting the literal equality `D_0 = (L / 2) * ‖w^0 - w^*‖^2` on line 627
when `θ_{-1} = 1/2`: for `F w = w^2 / 2`, `g = id`, `L = 1`, `w0 = u0 = 1`, `wStar = 0`,
and `θInit = 1/2`, all standing assumptions hold yet `D_0 = 5 / 8 ≠ 1 / 2`. -/
theorem nag_D0_eq_half_norm_sq_counterexample :
    let F : ℝ → ℝ := fun w ↦ w ^ 2 / 2
    let g : ℝ → ℝ := id
    let θ : ℕ → ℝ := fun t ↦ ((t : ℝ) + 2) / 2
    let θInit : ℝ := 1 / 2
    (0 : ℝ) < 1 ∧
      TauCeti.HasLipschitzGrad 1 F g ∧
      IsMuConvex 0 F g ∧
      IsMinOn F univ (0 : ℝ) ∧
      θ 0 = 1 ∧
      θ 0 * (θ 0 - 1) ≤ θInit ^ 2 ∧
      nagLyapunov F g 1 θ θInit 1 1 0 0 = 5 / 8 ∧
      (1 : ℝ) / 2 * ‖(1 : ℝ) - 0‖ ^ 2 = 1 / 2 ∧
      nagLyapunov F g 1 θ θInit 1 1 0 0 ≠ (1 : ℝ) / 2 * ‖(1 : ℝ) - 0‖ ^ 2 := by
  have hw := quadHalfSq_witness
  refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · simp only [nagLyapunov_zero]; norm_num
  · norm_num
  · simp only [nagLyapunov_zero]; norm_num

/-- Oracle complexity for constant per-iteration cost `c`: `(T + 1) * c`. -/
theorem oracleComplexity_const_perIter (c T : ℕ) :
    oracleComplexity (fun _ ↦ c) T = (T + 1) * c := by
  rw [oracleComplexity_def, sum_const, card_range, smul_eq_mul]

/-- Smooth convex gradient descent `O(1 / ε)` iteration and oracle complexity: for `0 < L`,
`0 < ε`, and `t ≥ ⌈L * ‖w0 - wStar‖^2 / (2 * ε)⌉`, we have `F (w t) - F wStar ≤ ε`, with
`t + 1` gradient evaluations. -/
theorem gd_smooth_convex_eps_complexity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L ε : ℝ} {F : E → ℝ} {g : E → E}
    (hLpos : 0 < L) (hε : 0 < ε) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 wStar : E)
    {t : ℕ} (ht : Nat.ceil (L * ‖w0 - wStar‖ ^ 2 / (2 * ε)) ≤ t) :
    F (steepestDescentSeq g (fun _ ↦ 1 / L) w0 t) - F wStar ≤ ε ∧
      oracleComplexity (fun _ ↦ 1) t = t + 1 := by
  refine ⟨?_, by simpa using oracleComplexity_const_perIter 1 t⟩
  cases t with
  | zero =>
    have hceil0 : Nat.ceil (L * ‖w0 - wStar‖ ^ 2 / (2 * ε)) ≤ 0 := ht
    have hle0 : L * ‖w0 - wStar‖ ^ 2 / (2 * ε) ≤ 0 := by
      simpa using Nat.ceil_le.mp hceil0
    have hnn : 0 ≤ L * ‖w0 - wStar‖ ^ 2 / (2 * ε) := by positivity
    have h0 : L * ‖w0 - wStar‖ ^ 2 / (2 * ε) = 0 := le_antisymm hle0 hnn
    have hw0 : w0 = wStar := by
      have hsq0 : ‖w0 - wStar‖ ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp h0 with hnum | hden
        · exact (mul_eq_zero.mp hnum).resolve_left hLpos.ne'
        · exact absurd hden (by positivity)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    rw [steepestDescentSeq_zero, hw0, sub_self]
    exact hε.le
  | succ k =>
    have hrate := gd_smooth_convex_last_rate hLpos hconv hL w0 wStar k
    have hceil : L * ‖w0 - wStar‖ ^ 2 / (2 * ε) ≤ ((k + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
    have hle_eps : L * ‖w0 - wStar‖ ^ 2 / (2 * ((k : ℝ) + 1)) ≤ ε := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)] at hceil
      push_cast at hceil
      nlinarith
    exact hrate.trans hle_eps

/-- Nesterov accelerated gradient `O(1 / √ε)` iteration and oracle complexity for
`θ_t = (t + 2) / 2`: when `t + 1 ≥ √(2 * L * ‖w0 - wStar‖^2 / ε)`, we have
`F (w t) - F wStar ≤ ε` and `oracleComplexity (fun _ ↦ 1) t = t + 1`. -/
theorem nag_smooth_convex_eps_complexity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L ε : ℝ} {F : E → ℝ} {g : E → E}
    (hLpos : 0 < L) (hε : 0 < ε) (hconv : IsMuConvex 0 F g)
    (hL : TauCeti.HasLipschitzGrad L F g) (w0 : E) {wStar : E}
    (hmin : IsMinOn F univ wStar)
    {t : ℕ} (ht : Real.sqrt (2 * L * ‖w0 - wStar‖ ^ 2 / ε) ≤ (t : ℝ) + 1) :
    let θ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) / 2
    F (nagW g L θ w0 w0 t) - F wStar ≤ ε ∧
      oracleComplexity (fun _ ↦ 1) t = t + 1 := by
  intro θ
  refine ⟨?_, by simpa using oracleComplexity_const_perIter 1 t⟩
  have hrate := nag_half_linear_theta_rate hLpos hconv hL w0 hmin t
  have hsq : 2 * L * ‖w0 - wStar‖ ^ 2 / ε ≤ ((t : ℝ) + 1) ^ 2 := by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) ht
    rw [Real.mul_self_sqrt (by positivity), ← sq] at hmul
    exact hmul
  have ht1 : (0 : ℝ) < ((t : ℝ) + 1) ^ 2 := by positivity
  have hle_eps : 2 * L * ‖w0 - wStar‖ ^ 2 / ((t : ℝ) + 1) ^ 2 ≤ ε := by
    rw [div_le_iff₀ ht1]
    rw [div_le_iff₀ hε] at hsq
    linarith
  exact hrate.trans hle_eps

end WitnessAndComplexity

end Papers.arxiv_2212_09413

end
