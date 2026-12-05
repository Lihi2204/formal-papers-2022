module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guang Lin, Christian Moya, and Zecheng Zhang, "Learning the Dynamical Response of Nonlinear
Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks" (arXiv title:
"On Learning the Dynamical Response of Nonlinear Control Systems with Deep Operator Networks"),
arXiv:2206.06536, https://arxiv.org/abs/2206.06536. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2206_06536.Basic
public import Papers.arxiv_2206_06536.Benchmarks
public import Papers.arxiv_2206_06536.DeepONetError

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Analysis for the Data-Driven Runge–Kutta DeepONet Scheme

This module develops the analytical error theory for the data-driven explicit RK-2 (improved
Euler) DeepONet prediction scheme of arXiv:2206.06536.

## Main declarations

- **Banach-space trapezoidal quadrature remainder**:
  `Papers.arxiv_2206_06536.norm_integral_sub_trapezoidal_le_of_hasDerivWithinAt`,
  `Papers.arxiv_2206_06536.norm_integral_sub_trapezoidal_le`,
  `Papers.arxiv_2206_06536.norm_localSolutionOp_sub_trapezoidal_le`,
  `Papers.arxiv_2206_06536.contDiffOn_trapezoidalIntegrand_localFlow`,
  `Papers.arxiv_2206_06536.contDiffOn_trapezoidalIntegrand_pendulum`.
- **RK-2 growth factor, error coefficient, and step-size threshold**:
  `Papers.arxiv_2206_06536.rkGrowthFactor`, `Papers.arxiv_2206_06536.hatC`,
  `Papers.arxiv_2206_06536.hatC_eq_mul_geomCoeff`, `Papers.arxiv_2206_06536.hatC_nonneg`,
  `Papers.arxiv_2206_06536.rkGrowthFactor_lt_iff`,
  `Papers.arxiv_2206_06536.hatC_lt_geomCoeff`, `Papers.arxiv_2206_06536.hatC_lt_checkC`,
  `Papers.arxiv_2206_06536.exp_lt_rkGrowthFactor_exp`.
- **Automatic-differentiation bridge for the data-driven RK-2 scheme**:
  `Papers.arxiv_2206_06536.rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField`,
  `Papers.arxiv_2206_06536.rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField_of_hasDerivAt`.
- **Unconditional, repaired conditional, and total RK-2 DeepONet error bounds**:
  `Papers.arxiv_2206_06536.norm_rk2_step_sub_localSolutionOp_le`,
  `Papers.arxiv_2206_06536.norm_rk2DeepONetRolloutFromField_sub_localRollout_unconditional_le`,
  `Papers.arxiv_2206_06536.norm_rk2DeepONetRolloutFromField_sub_localRollout_le`,
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le`,
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_rk2AutoDiffRollout_le`.
## Source correspondence

From `main.tex` (`arXiv:2206.06536`, ):

- , , ,
  , :
  `rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField`,
  `rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField_of_hasDerivAt`,
  `norm_exactSolutionOp_sub_rk2AutoDiffRollout_le`.
- , ,
  , , , :
  `rkGrowthFactor`, `hatC`, `norm_integral_sub_trapezoidal_le`,
  `norm_rk2_step_sub_localSolutionOp_le`,
  `norm_rk2DeepONetRolloutFromField_sub_localRollout_unconditional_le`,
  `norm_rk2DeepONetRolloutFromField_sub_localRollout_le`.
- Step-size comparison remark after :
  `rkGrowthFactor_lt_iff`, `hatC_lt_geomCoeff`, `hatC_lt_checkC`,
  `exp_lt_rkGrowthFactor_exp`.
- Main RK-2 total error theorem:
  `norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le`,
  `norm_exactSolutionOp_sub_rk2AutoDiffRollout_le`.

## Formalization Notes

- In  and –, canceling the
  local trapezoidal quadrature remainder against the `-C_1 C_4 h_n h^2 / 2` margin requires
  `C^2` regularity of the local integrand `s ↦ f (x̃ s) (recon (u_vec n) s)` and the curvature
  compatibility condition `M_3 ≤ 6 * C_1 * C_4` linking `C_4` to the second-derivative bound `M_3`
  (see `README.md#formalization-notes` and `Papers.arxiv_2206_06536.RungeKuttaWitnesses`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal

namespace Papers.arxiv_2206_06536

open ODE

/-! ### 1. Banach-Space Single-Panel Trapezoidal Quadrature Error -/

section TrapezoidalHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_le_of_hasDerivWithinAt_le_Icc {G G' : ℝ → E} {B B' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hGa : G a = 0) (hBa : B a = 0)
    (hG : ∀ u ∈ Icc a b, HasDerivWithinAt G (G' u) (Icc a b) u)
    (hB : ∀ u, HasDerivAt B (B' u) u)
    (hbound : ∀ u ∈ Ico a b, ‖G' u‖ ≤ B' u) : ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu ↦ (hG u hu).continuousWithinAt)
    (fun u hu ↦ (hG u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hu))
    (by simp [hGa, hBa]) hB hbound ⟨hab, le_rfl⟩

end TrapezoidalHelper

section TrapezoidalBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Sharp Banach-space single-panel trapezoidal quadrature remainder via explicit within-interval
first and second derivatives: if `g' = dg/ds` and `g'' = dg'/ds` within `[a, b]` (`a ≤ b`) and
`‖g'' s‖ ≤ M₃` for all `s ∈ [a, b)`, then
`‖(∫ s in a..b, g s) - ((b - a) / 2) • (g a + g b)‖ ≤ M₃ / 12 * (b - a) ^ 3`. -/
theorem norm_integral_sub_trapezoidal_le_of_hasDerivWithinAt {g g' g'' : ℝ → E} {a b M₃ : ℝ}
    (hab : a ≤ b)
    (hg : ∀ s ∈ Icc a b, HasDerivWithinAt g (g' s) (Icc a b) s)
    (hg' : ∀ s ∈ Icc a b, HasDerivWithinAt g' (g'' s) (Icc a b) s)
    (hM₃ : ∀ s ∈ Ico a b, ‖g'' s‖ ≤ M₃) :
    ‖(∫ s in a..b, g s) - ((b - a) / 2) • (g a + g b)‖ ≤ M₃ / 12 * (b - a) ^ 3 := by
  have hg_cont : ContinuousOn g (Icc a b) := fun s hs ↦ (hg s hs).continuousWithinAt
  let g_ext : ℝ → E := fun r ↦ g (projIcc a b hab r)
  have hg_ext_cont : Continuous g_ext :=
    hg_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun r ↦ (projIcc a b hab r).2
  have hint_eq : ∀ u ∈ Icc a b, (∫ s in a..u, g_ext s) = ∫ s in a..u, g s := by
    intro u hu
    refine integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ hu hs
    simp only [g_ext, projIcc_of_mem hab hs_mem]
  let Φ : ℝ → E := fun u ↦
    -(∫ s in a..u, g_ext s) + (u - (a + b) / 2) • g u +
      ((u - a) * (b - u) / 2) • g' u + ((b - a) / 2) • g a
  have hΦa : Φ a = 0 := by
    simp only [Φ, integral_same, neg_zero, zero_add, sub_self, zero_mul, zero_div, zero_smul,
      add_zero]
    rw [show a - (a + b) / 2 = -((b - a) / 2) by ring, neg_smul, neg_add_cancel]
  have hΦb : Φ b = ((b - a) / 2) • (g a + g b) - ∫ s in a..b, g s := by
    simp only [Φ, hint_eq b ⟨hab, le_rfl⟩, sub_self, mul_zero, zero_div, zero_smul, add_zero]
    rw [show b - (a + b) / 2 = (b - a) / 2 by ring, smul_add]
    abel
  have hΦ_deriv : ∀ u ∈ Icc a b,
      HasDerivWithinAt Φ (((u - a) * (b - u) / 2) • g'' u) (Icc a b) u := by
    intro u hu
    have hI : HasDerivWithinAt (fun t ↦ ∫ s in a..t, g_ext s) (g u) (Icc a b) u := by
      simpa only [g_ext, projIcc_of_mem hab hu] using
        (hg_ext_cont.integral_hasStrictDerivAt a u).hasDerivAt.hasDerivWithinAt
    have hc1 : HasDerivWithinAt (fun s : ℝ ↦ s - (a + b) / 2) 1 (Icc a b) u :=
      (hasDerivWithinAt_id u (Icc a b)).sub_const ((a + b) / 2)
    have hc2 : HasDerivWithinAt (fun s : ℝ ↦ (s - a) * (b - s) / 2)
        ((a + b) / 2 - u) (Icc a b) u := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ s - a) 1 (Icc a b) u :=
        (hasDerivWithinAt_id u (Icc a b)).sub_const a
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ b - s) (-1) (Icc a b) u := by
        simpa using
          (hasDerivWithinAt_const u (Icc a b) b).fun_sub (hasDerivWithinAt_id u (Icc a b))
      exact ((h1.fun_mul h2).div_const 2).congr_deriv (by ring)
    exact (((hI.neg.fun_add (hc1.fun_smul (hg u hu))).fun_add (hc2.fun_smul (hg' u hu))).add_const
      (((b - a) / 2) • g a)).congr_deriv (by module)
  let B : ℝ → ℝ := fun u ↦ M₃ * ((b - a) * (u - a) ^ 2 / 4 - (u - a) ^ 3 / 6)
  let B' : ℝ → ℝ := fun u ↦ M₃ * ((u - a) * (b - u) / 2)
  have hB : ∀ u, HasDerivAt B (B' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 u := (hasDerivAt_id u).sub_const a
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (u - a)) u :=
      (h1.fun_pow 2).congr_deriv (by ring)
    have hcb : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 3) (3 * (u - a) ^ 2) u :=
      (h1.fun_pow 3).congr_deriv (by ring)
    exact (((hsq.const_mul (b - a)).div_const 4).fun_sub (hcb.div_const 6)).const_mul M₃
      |>.congr_deriv (by dsimp only [B']; ring)
  have hbound : ∀ u ∈ Ico a b, ‖((u - a) * (b - u) / 2) • g'' u‖ ≤ B' u := by
    intro u hu
    have hq_nn : 0 ≤ (u - a) * (b - u) / 2 :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2.le)) zero_le_two
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq_nn]
    exact (mul_le_mul_of_nonneg_left (hM₃ u hu) hq_nn).trans_eq (by dsimp only [B']; ring)
  have hres := norm_le_of_hasDerivWithinAt_le_Icc hab hΦa (by simp [B]) hΦ_deriv hB hbound
  rw [← norm_neg, neg_sub, ← hΦb]
  exact hres.trans_eq (by dsimp only [B]; ring)

/-- Sharp Banach-space single-panel trapezoidal quadrature remainder for a `C^2` integrand on
`[a, b]` (`a ≤ b`): if `ContDiffOn ℝ 2 g (Icc a b)` and `‖iteratedDerivWithin 2 g (Icc a b) s‖ ≤ M₃`
for all `s ∈ [a, b]`, then
`‖(∫ s in a..b, g s) - ((b - a) / 2) • (g a + g b)‖ ≤ M₃ / 12 * (b - a) ^ 3`. -/
theorem norm_integral_sub_trapezoidal_le {g : ℝ → E} {a b M₃ : ℝ} (hab : a ≤ b)
    (hg : ContDiffOn ℝ 2 g (Icc a b))
    (hM₃ : ∀ s ∈ Icc a b, ‖iteratedDerivWithin 2 g (Icc a b) s‖ ≤ M₃) :
    ‖(∫ s in a..b, g s) - ((b - a) / 2) • (g a + g b)‖ ≤ M₃ / 12 * (b - a) ^ 3 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hlt
    have hd0 : ∀ s ∈ Icc a b,
        HasDerivWithinAt g (iteratedDerivWithin 1 g (Icc a b) s) (Icc a b) s := by
      intro s hs
      have h := (hg.differentiableOn_iteratedDerivWithin (m := 0) (by norm_num) huniq s hs)
        |>.hasDerivWithinAt
      simpa [iteratedDerivWithin_zero, iteratedDerivWithin_one] using h
    have hd1 : ∀ s ∈ Icc a b,
        HasDerivWithinAt (iteratedDerivWithin 1 g (Icc a b))
          (iteratedDerivWithin 2 g (Icc a b) s) (Icc a b) s := by
      intro s hs
      have h := (hg.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) huniq s hs)
        |>.hasDerivWithinAt
      simpa [iteratedDerivWithin_succ] using h
    exact norm_integral_sub_trapezoidal_le_of_hasDerivWithinAt hlt.le hd0 hd1
      (fun s hs ↦ hM₃ s (Ico_subset_Icc_self hs))

/-- Trapezoidal quadrature remainder along a local ODE flow `localFlow f recon y₀ u_vec h_step`
on `[0, h_step]` (`0 ≤ h_step`): if the integrand
`s ↦ f (localFlow f recon y₀ u_vec h_step s) (recon u_vec s)` is `C^2` on `[0, h_step]` with
second-derivative norm bounded by `M₃`, then the difference between `localSolutionOp` and the
trapezoidal approximation using the endpoint values is at most `M₃ / 12 * h_step ^ 3`. -/
theorem norm_localSolutionOp_sub_trapezoidal_le {U : Type*} [NormedAddCommGroup U] {n_s : ℕ}
    {f : E → U → E} {C₁ : ℝ} (hf : IsLipschitzControlField f C₁)
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin n_s → ℝ} {h_step M₃ : ℝ} (hh : 0 ≤ h_step)
    (hrecon : ContinuousOn (recon u_vec) (Icc 0 h_step)) (y₀ : E)
    (hreg : ContDiffOn ℝ 2
      (fun s ↦ f (localFlow f recon y₀ u_vec h_step s) (recon u_vec s)) (Icc 0 h_step))
    (hM₃ : ∀ s ∈ Icc 0 h_step,
      ‖iteratedDerivWithin 2
        (fun τ ↦ f (localFlow f recon y₀ u_vec h_step τ) (recon u_vec τ)) (Icc 0 h_step) s‖ ≤
        M₃) :
    ‖localSolutionOp f recon y₀ u_vec h_step -
      (y₀ + (h_step / 2) •
        (f y₀ (recon u_vec 0) +
          f (localSolutionOp f recon y₀ u_vec h_step) (recon u_vec h_step)))‖ ≤
      M₃ / 12 * h_step ^ 3 := by
  have hrecon' : ContinuousOn (recon u_vec) (Icc (min 0 h_step) (max 0 h_step)) := by
    simpa [min_eq_left hh, max_eq_right hh] using hrecon
  have hint := localSolutionOp_eq_integral hf hrecon' y₀
  have heq :
      localSolutionOp f recon y₀ u_vec h_step -
        (y₀ + (h_step / 2) •
          (f y₀ (recon u_vec 0) +
            f (localSolutionOp f recon y₀ u_vec h_step) (recon u_vec h_step))) =
      (∫ s in (0 : ℝ)..h_step,
        f (localFlow f recon y₀ u_vec h_step s) (recon u_vec s)) -
      ((h_step - 0) / 2) •
        (f (localFlow f recon y₀ u_vec h_step 0) (recon u_vec 0) +
          f (localFlow f recon y₀ u_vec h_step h_step) (recon u_vec h_step)) := by
    nth_rw 1 [hint]
    rw [localFlow_zero, ← localSolutionOp_def, sub_zero]
    abel
  rw [heq]
  simpa [sub_zero] using norm_integral_sub_trapezoidal_le hh hreg hM₃

/-- Smoothness bootstrap for frozen-input local flows: if `f` is a globally Lipschitz control field
and `x ↦ f x u_val` is `C^2` on `E`, then for any `0 < h_step`, the integrand
`s ↦ f (localFlow f (fun _ _ ↦ u_val) y₀ u_vec h_step s) u_val` is `C^2` on `[0, h_step]`. -/
theorem contDiffOn_trapezoidalIntegrand_localFlow {U : Type*} [NormedAddCommGroup U] {n_s : ℕ}
    {f : E → U → E} {C₁ : ℝ} (hf : IsLipschitzControlField f C₁)
    (u_val : U) (hf_smooth : ContDiff ℝ 2 (fun x ↦ f x u_val))
    (y₀ : E) (u_vec : Fin n_s → ℝ) {h_step : ℝ} (hh : 0 < h_step) :
    ContDiffOn ℝ 2
      (fun s ↦ f (localFlow f (fun _ _ ↦ u_val) y₀ u_vec h_step s) u_val) (Icc 0 h_step) := by
  let recon : (Fin n_s → ℝ) → ℝ → U := fun _ _ ↦ u_val
  let γ : ℝ → E := localFlow f recon y₀ u_vec h_step
  have hrecon : ContinuousOn (recon u_vec) (Icc 0 h_step) := continuousOn_const
  have hrecon' : ContinuousOn (recon u_vec) (Icc (min 0 h_step) (max 0 h_step)) :=
    continuousOn_const
  have huniq : UniqueDiffOn ℝ (Icc 0 h_step) := uniqueDiffOn_Icc hh
  have hγ_cont : ContinuousOn γ (Icc 0 h_step) := by
    simpa [γ, min_eq_left hh.le, max_eq_right hh.le] using continuousOn_localFlow hf hrecon' y₀
  have hγ_deriv : ∀ s ∈ Icc 0 h_step, HasDerivWithinAt γ (f (γ s) u_val) (Icc 0 h_step) s :=
    fun s hs ↦ hasDerivWithinAt_localFlow hf hh.le hrecon y₀ hs
  have hderiv_eq : EqOn (derivWithin γ (Icc 0 h_step)) (fun s ↦ f (γ s) u_val) (Icc 0 h_step) :=
    fun s hs ↦ (hγ_deriv s hs).derivWithin (huniq s hs)
  have hf1 : ContDiff ℝ 1 (fun x ↦ f x u_val) := hf_smooth.of_le (by norm_num)
  have hγ_c1 : ContDiffOn ℝ 1 γ (Icc 0 h_step) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin huniq]
    refine ⟨fun s hs ↦ (hγ_deriv s hs).differentiableWithinAt, by simp, ?_⟩
    change ContDiffOn ℝ 0 (derivWithin γ (Icc 0 h_step)) (Icc 0 h_step)
    rw [contDiffOn_zero]
    exact (hf_smooth.continuous.comp_continuousOn hγ_cont).congr hderiv_eq
  have hγ_c2 : ContDiffOn ℝ 2 γ (Icc 0 h_step) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin huniq]
    refine ⟨fun s hs ↦ (hγ_deriv s hs).differentiableWithinAt, by simp, ?_⟩
    change ContDiffOn ℝ 1 (derivWithin γ (Icc 0 h_step)) (Icc 0 h_step)
    exact (hf1.comp_contDiffOn hγ_c1).congr hderiv_eq
  exact hf_smooth.comp_contDiffOn hγ_c2

/-- Concrete benchmark specialization of `contDiffOn_trapezoidalIntegrand_localFlow`: for any
pendulum parameters with `pendulumInertia m l I > 0` and any frozen torque `u_val`, the local
pendulum flow integrand is `C^2` on `[0, h_step]` (`0 < h_step`). -/
theorem contDiffOn_trapezoidalIntegrand_pendulum {m l I g b : ℝ}
    (hJ : 0 < pendulumInertia m l I) {n_s : ℕ} (u_val : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin 2)) (u_vec : Fin n_s → ℝ) {h_step : ℝ} (hh : 0 < h_step) :
    ContDiffOn ℝ 2
      (fun s ↦ pendulumField m l I g b
        (localFlow (pendulumField m l I g b) (fun _ _ ↦ u_val) y₀ u_vec h_step s) u_val)
      (Icc 0 h_step) := by
  let C₁ : ℝ := max (pendulumStateLipschitzConst m l I g b) (pendulumInputLipschitzConst m l I)
  have hf : IsLipschitzControlField (pendulumField m l I g b) C₁ :=
    { pos := lt_of_lt_of_le (inv_pos.mpr hJ) (le_max_right _ _)
      lip_state := fun x₁ x₂ u ↦
        (norm_pendulumField_sub_state_le hJ x₁ x₂ u).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      lip_input := fun x u₁ u₂ ↦ by
        simpa [Real.norm_eq_abs] using
          (norm_pendulumField_sub_input_le hJ x u₁ u₂).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) }
  have hsmooth : ContDiff ℝ 2 (fun x ↦ pendulumField m l I g b x u_val) :=
    ((contDiff_pendulumField m l I g b).comp (contDiff_id.prodMk contDiff_const)).of_le
      (by norm_num)
  exact contDiffOn_trapezoidalIntegrand_localFlow hf u_val hsmooth y₀ u_vec hh

end TrapezoidalBanach

/-! ### 2. RK-2 Growth Factor, Error Coefficient, and Step-Size Threshold -/

section GrowthFactor

/-- Step-wise error amplification factor `C₃ = 1 + (1 + C₂) * (C₁ * h / 2)` for the data-driven
RK-2 DeepONet scheme. -/
@[expose] noncomputable def rkGrowthFactor (C₁ C₂ h : ℝ) : ℝ := 1 + (1 + C₂) * (C₁ * h / 2)

lemma rkGrowthFactor_def (C₁ C₂ h : ℝ) :
    rkGrowthFactor C₁ C₂ h = 1 + (1 + C₂) * (C₁ * h / 2) := rfl

/-- When `0 < C₁`, `0 ≤ C₂`, and `0 < h`, the RK-2 growth factor satisfies `1 < C₃`. -/
theorem one_lt_rkGrowthFactor {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hh : 0 < h) :
    1 < rkGrowthFactor C₁ C₂ h := by
  rw [rkGrowthFactor_def]
  have : 0 < (1 + C₂) * (C₁ * h / 2) := by positivity
  linarith

/-- When `0 ≤ C₁`, `0 ≤ C₂`, and `0 ≤ h`, the RK-2 growth factor satisfies `1 ≤ C₃`. -/
theorem one_le_rkGrowthFactor {C₁ C₂ h : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hh : 0 ≤ h) :
    1 ≤ rkGrowthFactor C₁ C₂ h := by
  rw [rkGrowthFactor_def]
  have : 0 ≤ (1 + C₂) * (C₁ * h / 2) := by positivity
  linarith

/-- Nonnegativity of `rkGrowthFactor C₁ C₂ h` when `0 ≤ C₁`, `0 ≤ C₂`, and `0 ≤ h`. -/
theorem rkGrowthFactor_nonneg {C₁ C₂ h : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hh : 0 ≤ h) :
    0 ≤ rkGrowthFactor C₁ C₂ h :=
  zero_le_one.trans (one_le_rkGrowthFactor hC₁ hC₂ hh)

/-- Monotonicity of `rkGrowthFactor C₁ C₂ h` with respect to the step size `h`. -/
theorem rkGrowthFactor_mono_step {C₁ C₂ h₁ h₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hh : h₁ ≤ h₂) : rkGrowthFactor C₁ C₂ h₁ ≤ rkGrowthFactor C₁ C₂ h₂ := by
  rw [rkGrowthFactor_def, rkGrowthFactor_def]
  have h1 : C₁ * h₁ / 2 ≤ C₁ * h₂ / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC₁) zero_le_two
  linarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + C₂)]

/-- Cumulative error coefficient `\hat{C} = (C₁ * h / 2) * ((1 - C₃ ^ n) / (1 - C₃))` appearing in
the RK-2 error bound. -/
@[expose] noncomputable def hatC (C₁ C₂ h : ℝ) (n : ℕ) : ℝ :=
  (C₁ * h / 2) * ((1 - (rkGrowthFactor C₁ C₂ h) ^ n) / (1 - rkGrowthFactor C₁ C₂ h))

lemma hatC_def (C₁ C₂ h : ℝ) (n : ℕ) :
    hatC C₁ C₂ h n =
      (C₁ * h / 2) * ((1 - (rkGrowthFactor C₁ C₂ h) ^ n) / (1 - rkGrowthFactor C₁ C₂ h)) := rfl

@[simp, grind =] lemma hatC_zero (C₁ C₂ h : ℝ) : hatC C₁ C₂ h 0 = 0 := by simp [hatC_def]

/-- At step `n = 1`, when `0 < C₁`, `0 ≤ C₂`, and `0 < h`, `hatC C₁ C₂ h 1 = C₁ * h / 2`
independently of `C₂`. -/
theorem hatC_one {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hh : 0 < h) :
    hatC C₁ C₂ h 1 = C₁ * h / 2 := by
  rw [hatC_def, pow_one, div_self (sub_ne_zero.mpr (one_lt_rkGrowthFactor hC₁ hC₂ hh).ne), mul_one]

/-- Geometric-sum representation `hatC C₁ C₂ h n = (C₁ * h / 2) * geomCoeff C₃ n` whenever
`0 < C₁`, `0 ≤ C₂`, and `0 < h`. -/
theorem hatC_eq_mul_geomCoeff {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hh : 0 < h) (n : ℕ) :
    hatC C₁ C₂ h n = (C₁ * h / 2) * geomCoeff (rkGrowthFactor C₁ C₂ h) n := by
  rw [hatC_def, geomCoeff_eq_one_sub_div (one_lt_rkGrowthFactor hC₁ hC₂ hh).ne']

/-- Nonnegativity of `hatC C₁ C₂ h n` whenever `0 < C₁`, `0 ≤ C₂`, and `0 < h`. -/
theorem hatC_nonneg {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hh : 0 < h) (n : ℕ) :
    0 ≤ hatC C₁ C₂ h n := by
  rw [hatC_eq_mul_geomCoeff hC₁ hC₂ hh n]
  exact mul_nonneg (by positivity)
    (geomCoeff_nonneg (rkGrowthFactor_nonneg hC₁.le hC₂ hh.le) n)

/-- Exact step-size threshold characterization: for `0 < C₁` and `0 ≤ C₂`,
`rkGrowthFactor C₁ C₂ h < C₂ ↔ h < (1 / C₁) * ((2 * C₂ - 2) / (C₂ + 1))`. -/
theorem rkGrowthFactor_lt_iff {C₁ C₂ h : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) :
    rkGrowthFactor C₁ C₂ h < C₂ ↔ h < (1 / C₁) * ((2 * C₂ - 2) / (C₂ + 1)) := by
  have hden : 0 < C₁ * (C₂ + 1) := mul_pos hC₁ (by linarith)
  have hrhs : (1 / C₁) * ((2 * C₂ - 2) / (C₂ + 1)) = (2 * C₂ - 2) / (C₁ * (C₂ + 1)) := by
    field_simp
  rw [rkGrowthFactor_def, hrhs, lt_div_iff₀ hden]
  constructor <;> intro hlt <;> linarith

/-- Strict improvement of the RK-2 cumulative error coefficient `\hat{C}` over `geomCoeff C₂ n`
whenever the step size satisfies `h < (1 / C₁) * ((2 * C₂ - 2) / (C₂ + 1))` and `1 ≤ n`. -/
theorem hatC_lt_geomCoeff {C₁ C₂ h : ℝ} {n : ℕ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hh : 0 < h)
    (hn : 1 ≤ n) (hthresh : h < (1 / C₁) * ((2 * C₂ - 2) / (C₂ + 1))) :
    hatC C₁ C₂ h n < geomCoeff C₂ n := by
  have hC3_lt : rkGrowthFactor C₁ C₂ h < C₂ := (rkGrowthFactor_lt_iff hC₁ hC₂).mpr hthresh
  have hgeom_le : geomCoeff (rkGrowthFactor C₁ C₂ h) n ≤ geomCoeff C₂ n :=
    geomCoeff_mono (rkGrowthFactor_nonneg hC₁.le hC₂ hh.le) hC3_lt.le n
  have hgeom_pos : 0 < geomCoeff C₂ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [geomCoeff_succ_eq_mul_add_one]
    have hnn : 0 ≤ C₂ * geomCoeff C₂ m := mul_nonneg hC₂ (geomCoeff_nonneg hC₂ m)
    linarith
  have hpref_lt : C₁ * h / 2 < 1 := by
    have hden : 0 < C₂ + 1 := by linarith
    have hmul : C₁ * h < (2 * C₂ - 2) / (C₂ + 1) := by
      have h1 := mul_lt_mul_of_pos_left hthresh hC₁
      rwa [← mul_assoc, mul_one_div_cancel hC₁.ne', one_mul] at h1
    have hlt2 : (2 * C₂ - 2) / (C₂ + 1) < 2 := (div_lt_iff₀ hden).mpr (by linarith)
    linarith
  rw [hatC_eq_mul_geomCoeff hC₁ hC₂ hh n]
  calc (C₁ * h / 2) * geomCoeff (rkGrowthFactor C₁ C₂ h) n
      ≤ (C₁ * h / 2) * geomCoeff C₂ n := mul_le_mul_of_nonneg_left hgeom_le (by positivity)
    _ < 1 * geomCoeff C₂ n := mul_lt_mul_of_pos_right hpref_lt hgeom_pos
    _ = geomCoeff C₂ n := one_mul _

/-- Strict improvement of the RK-2 cumulative error coefficient `\hat{C}` over `\check{C}` when
`C₂ ≠ 1`, `1 ≤ n`, and `h < (1 / C₁) * ((2 * C₂ - 2) / (C₂ + 1))`. -/
theorem hatC_lt_checkC {C₁ C₂ h : ℝ} {n : ℕ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hC₂_ne : C₂ ≠ 1)
    (hh : 0 < h) (hn : 1 ≤ n) (hthresh : h < (1 / C₁) * ((2 * C₂ - 2) / (C₂ + 1))) :
    hatC C₁ C₂ h n < checkC C₂ n := by
  rw [checkC_eq_geomCoeff hC₂_ne]
  exact hatC_lt_geomCoeff hC₁ hC₂ hh hn hthresh

/-- Sharpness remark for the single-step Grönwall constant `C₂ = exp (C₁ * h)`: whenever
`0 < C₁` and `0 < h`, the RK-2 growth factor `C₃ = 1 + (1 + exp (C₁ * h)) * (C₁ * h / 2)` is
strictly greater than `exp (C₁ * h)`. -/
theorem exp_lt_rkGrowthFactor_exp {C₁ h : ℝ} (hC₁ : 0 < C₁) (hh : 0 < h) :
    Real.exp (C₁ * h) < rkGrowthFactor C₁ (Real.exp (C₁ * h)) h := by
  set z : ℝ := C₁ * h
  have hz : 0 < z := mul_pos hC₁ hh
  let φ : ℝ → ℝ := fun t ↦ 1 + (1 + Real.exp t) * (t / 2) - Real.exp t
  let φ' : ℝ → ℝ := fun t ↦ (1 + (t - 1) * Real.exp t) / 2
  have hφ_deriv : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_exp t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    exact (((hasDerivAt_const t (1 : ℝ)).fun_add (h1.fun_mul h2)).fun_sub
      (Real.hasDerivAt_exp t)).congr_deriv (by dsimp only [φ']; ring)
  have hφ'_deriv : ∀ t, HasDerivAt φ' (t * Real.exp t / 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    exact (((hasDerivAt_const t (1 : ℝ)).fun_add
      (h1.fun_mul (Real.hasDerivAt_exp t))).div_const 2).congr_deriv (by ring)
  have hφ'_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < φ' t := by
    intro t ht
    have hmono : StrictMonoOn φ' (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun s _ ↦ (hφ'_deriv s).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          rw [(hφ'_deriv s).deriv]
          have hs' : 0 < s := by simpa [interior_Ici] using hs
          exact div_pos (mul_pos hs' (Real.exp_pos s)) zero_lt_two)
    have h0 : φ' 0 = 0 := by simp [φ']
    exact h0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt ht) ht
  have hφ_mono : StrictMonoOn φ (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [(hφ_deriv s).deriv]
        exact hφ'_pos s (by simpa [interior_Ici] using hs))
  have hφ_pos : 0 < φ z := by
    have h0 : φ 0 = 0 := by simp [φ]
    exact h0 ▸ hφ_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hz.le hz
  rw [rkGrowthFactor_def]
  dsimp only [φ, z] at hφ_pos
  linarith

end GrowthFactor

/-! ### 3. Automatic-Differentiation Bridge for the Data-Driven RK-2 Scheme -/

section AutoDiffBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Type*}

/-- Exact coincidence between the automatic-differentiation RK-2 rollout (`rk2AutoDiffRollout`)
and the field-slope RK-2 rollout (`rk2DeepONetRolloutFromField`) over a local input
reconstruction `recon` when the time derivatives of `F_net` at `0` and `h_k` match the vector
field evaluations at the rollout states and endpoint reconstructed inputs. -/
theorem rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField {M n_s : ℕ}
    (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E)
    (hk₁ : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      deriv (F_net x_k (u_vec k)) 0 = f x_k (recon (u_vec k) 0))
    (hk₂ : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      deriv (F_net x_k (u_vec k)) (P.stepSize k) =
        f (F_net x_k (u_vec k) (P.stepSize k)) (recon (u_vec k) (P.stepSize k))) :
    rk2AutoDiffRollout F_net P u_vec x₀ =
      rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ := by
  funext i
  refine Fin.induction ?_ ?_ i
  · simp
  · intro k ih
    rw [rk2AutoDiffRollout_succ, rk2DeepONetRolloutFromField_succ, ih, hk₁ k, hk₂ k]

/-- `HasDerivAt` version of `rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField`: if for each step
`k` and state `x`, `h ↦ F_net x (u_vec k) h` has exact time derivatives `f x (recon (u_vec k) 0)`
at `0` and `f (F_net x (u_vec k) h_k) (recon (u_vec k) h_k)` at `h_k`, then `rk2AutoDiffRollout`
equals `rk2DeepONetRolloutFromField`. -/
theorem rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField_of_hasDerivAt {M n_s : ℕ}
    (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E)
    (hk₁ : ∀ k : Fin M, ∀ x : E,
      HasDerivAt (F_net x (u_vec k)) (f x (recon (u_vec k) 0)) 0)
    (hk₂ : ∀ k : Fin M, ∀ x : E,
      HasDerivAt (F_net x (u_vec k))
        (f (F_net x (u_vec k) (P.stepSize k)) (recon (u_vec k) (P.stepSize k)))
        (P.stepSize k)) :
    rk2AutoDiffRollout F_net P u_vec x₀ =
      rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ :=
  rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField f recon F_net P u_vec x₀
    (fun k ↦ (hk₁ k _).deriv) (fun k ↦ (hk₂ k _).deriv)

end AutoDiffBridge

/-! ### 4. Stepwise, Unconditional, and Repaired Conditional RK-2 Error Bounds -/

section RK2ErrorBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [NormedAddCommGroup U]

/-- One-step error inequality for the data-driven RK-2 scheme against `localSolutionOp`:
combining the trapezoidal quadrature remainder bound `M₃ / 12 * h_step ^ 3`, the Lipschitz bound
`C₁` of `f`, the Lipschitz bound `C₂` of `localSolutionOp` in the initial state, and the network
approximation error `ε_net` at `x_hat` yields
`‖x_hat_next - x_tilde_next‖ ≤ C₃(h_step) * ‖x_hat - x_tilde‖ + (C₁ * h_step / 2) * ε_net +
M₃ / 12 * h_step ^ 3`. -/
theorem norm_rk2_step_sub_localSolutionOp_le {n_s : ℕ}
    {f : E → U → E} {C₁ C₂ h_step M₃ ε_net : ℝ}
    (hf : IsLipschitzControlField f C₁) (hh : 0 ≤ h_step)
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin n_s → ℝ}
    (hrecon_cont : ContinuousOn (recon u_vec) (Icc 0 h_step))
    {F_net : E → (Fin n_s → ℝ) → ℝ → E} {x_hat x_tilde : E}
    (hreg : ContDiffOn ℝ 2
      (fun s ↦ f (localFlow f recon x_tilde u_vec h_step s) (recon u_vec s)) (Icc 0 h_step))
    (hM₃ : ∀ s ∈ Icc 0 h_step,
      ‖iteratedDerivWithin 2
        (fun τ ↦ f (localFlow f recon x_tilde u_vec h_step τ) (recon u_vec τ)) (Icc 0 h_step) s‖ ≤
        M₃)
    (hΦ_lip :
      ‖localSolutionOp f recon x_tilde u_vec h_step -
        localSolutionOp f recon x_hat u_vec h_step‖ ≤ C₂ * ‖x_tilde - x_hat‖)
    (hnet :
      ‖localSolutionOp f recon x_hat u_vec h_step - F_net x_hat u_vec h_step‖ ≤ ε_net) :
    ‖(x_hat + (h_step / 2) •
        (f x_hat (recon u_vec 0) + f (F_net x_hat u_vec h_step) (recon u_vec h_step))) -
        localSolutionOp f recon x_tilde u_vec h_step‖ ≤
      rkGrowthFactor C₁ C₂ h_step * ‖x_hat - x_tilde‖ +
        (C₁ * h_step / 2) * ε_net + M₃ / 12 * h_step ^ 3 := by
  set xt1 : E := localSolutionOp f recon x_tilde u_vec h_step
  set xb1 : E := F_net x_hat u_vec h_step
  set u0 : U := recon u_vec 0
  set u1 : U := recon u_vec h_step
  set xh1 : E := x_hat + (h_step / 2) • (f x_hat u0 + f xb1 u1)
  set rem : E := xt1 - (x_tilde + (h_step / 2) • (f x_tilde u0 + f xt1 u1))
  have hrem : ‖rem‖ ≤ M₃ / 12 * h_step ^ 3 :=
    norm_localSolutionOp_sub_trapezoidal_le hf hh hrecon_cont x_tilde hreg hM₃
  have hdecomp : xt1 - xh1 =
      (x_tilde - x_hat) +
        (h_step / 2) • ((f x_tilde u0 - f x_hat u0) + (f xt1 u1 - f xb1 u1)) + rem := by
    simp only [rem, xh1, smul_add, smul_sub]
    abel
  have hh2_nn : 0 ≤ h_step / 2 := div_nonneg hh zero_le_two
  have hstep1 : ‖xt1 - xh1‖ ≤
      (1 + C₁ * h_step / 2) * ‖x_tilde - x_hat‖ +
        (C₁ * h_step / 2) * ‖xt1 - xb1‖ + M₃ / 12 * h_step ^ 3 := by
    have htri1 : ‖xt1 - xh1‖ ≤
        ‖x_tilde - x_hat‖ +
          ‖(h_step / 2) • ((f x_tilde u0 - f x_hat u0) + (f xt1 u1 - f xb1 u1))‖ +
          ‖rem‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsmul :
        ‖(h_step / 2) • ((f x_tilde u0 - f x_hat u0) + (f xt1 u1 - f xb1 u1))‖ ≤
          (C₁ * h_step / 2) * ‖x_tilde - x_hat‖ + (C₁ * h_step / 2) * ‖xt1 - xb1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh2_nn]
      have hf_sum : ‖(f x_tilde u0 - f x_hat u0) + (f xt1 u1 - f xb1 u1)‖ ≤
          C₁ * ‖x_tilde - x_hat‖ + C₁ * ‖xt1 - xb1‖ :=
        (norm_add_le _ _).trans
          (add_le_add (hf.lip_state x_tilde x_hat u0) (hf.lip_state xt1 xb1 u1))
      calc (h_step / 2) * ‖(f x_tilde u0 - f x_hat u0) + (f xt1 u1 - f xb1 u1)‖
          ≤ (h_step / 2) * (C₁ * ‖x_tilde - x_hat‖ + C₁ * ‖xt1 - xb1‖) :=
            mul_le_mul_of_nonneg_left hf_sum hh2_nn
        _ = (C₁ * h_step / 2) * ‖x_tilde - x_hat‖ + (C₁ * h_step / 2) * ‖xt1 - xb1‖ := by ring
    linarith
  have hbar : ‖xt1 - xb1‖ ≤ C₂ * ‖x_tilde - x_hat‖ + ε_net := by
    have htri : ‖xt1 - xb1‖ ≤
        ‖xt1 - localSolutionOp f recon x_hat u_vec h_step‖ +
          ‖localSolutionOp f recon x_hat u_vec h_step - xb1‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (xt1 - localSolutionOp f recon x_hat u_vec h_step)
          (localSolutionOp f recon x_hat u_vec h_step - xb1)
    exact htri.trans (add_le_add hΦ_lip hnet)
  have hmul : (C₁ * h_step / 2) * ‖xt1 - xb1‖ ≤
      (C₁ * h_step / 2) * (C₂ * ‖x_tilde - x_hat‖ + ε_net) :=
    mul_le_mul_of_nonneg_left hbar (div_nonneg (mul_nonneg hf.pos.le hh) zero_le_two)
  rw [norm_sub_rev xh1 xt1, norm_sub_rev x_hat x_tilde, rkGrowthFactor_def]
  linarith

/-- Unconditional RK-2 DeepONet error bound: for any time partition `P`, globally `C₁`-Lipschitz
control field `f`, `C₂`-Lipschitz local solution operator `localSolutionOp f recon`, `C^2` local
integrands with second-derivative bound `M₃ ≥ 0`, and network approximation error bound `ε_net ≥ 0`,
the RK-2 rollout error against `approxRollout` satisfies
`‖x_hat i - x_tilde i‖ ≤ geomCoeff C₃ i * ((C₁ * h / 2) * ε_net + M₃ / 12 * h ^ 3)`
for every partition index `i : Fin (M + 1)`, with no lower bound on `e_bar` or compatibility
restriction on `C₄`. -/
theorem norm_rk2DeepONetRolloutFromField_sub_localRollout_unconditional_le {M n_s : ℕ}
    {f : E → U → E} {C₁ C₂ M₃ ε_net : ℝ}
    (hf : IsLipschitzControlField f C₁) (hC₂ : 0 ≤ C₂) (hM₃_nn : 0 ≤ M₃) (hε_nn : 0 ≤ ε_net)
    (recon : (Fin n_s → ℝ) → ℝ → U) (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E)
    (hrecon_cont : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k)))
    (hreg : ∀ k : Fin M, ContDiffOn ℝ 2
      (fun s ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) s) (recon (u_vec k) s)) (Icc 0 (P.stepSize k)))
    (hM₃ : ∀ k : Fin M, ∀ s ∈ Icc 0 (P.stepSize k), ‖iteratedDerivWithin 2
      (fun τ ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) τ) (recon (u_vec k) τ)) (Icc 0 (P.stepSize k)) s‖ ≤ M₃)
    (hΦ_lip : ∀ k : Fin M, ∀ y₁ y₂ : E,
      ‖localSolutionOp f recon y₁ (u_vec k) (P.stepSize k) -
        localSolutionOp f recon y₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖y₁ - y₂‖)
    (hnet : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      ‖localSolutionOp f recon x_k (u_vec k) (P.stepSize k) -
        F_net x_k (u_vec k) (P.stepSize k)‖ ≤ ε_net)
    (i : Fin (M + 1)) :
    ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ i -
        approxRollout f recon P u_vec x₀ i‖ ≤
      geomCoeff (rkGrowthFactor C₁ C₂ P.maxStep) i.val *
        ((C₁ * P.maxStep / 2) * ε_net + M₃ / 12 * P.maxStep ^ 3) := by
  let e : Fin (M + 1) → ℝ := fun j ↦
    ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ j -
      approxRollout f recon P u_vec x₀ j‖
  have he0 : e 0 = 0 := by simp [e]
  have ha : 0 ≤ rkGrowthFactor C₁ C₂ P.maxStep :=
    rkGrowthFactor_nonneg hf.pos.le hC₂ P.maxStep_nonneg
  have hstep : ∀ k : Fin M,
      e k.succ ≤ rkGrowthFactor C₁ C₂ P.maxStep * e k.castSucc +
        ((C₁ * P.maxStep / 2) * ε_net + M₃ / 12 * P.maxStep ^ 3) := by
    intro k
    have h1 := norm_rk2_step_sub_localSolutionOp_le hf (P.stepSize_nonneg k)
      (hrecon_cont k) (hreg k) (hM₃ k) (hΦ_lip k _ _) (hnet k)
    have hhk_le : P.stepSize k ≤ P.maxStep := P.stepSize_le_maxStep k
    have hterm1 : rkGrowthFactor C₁ C₂ (P.stepSize k) * e k.castSucc ≤
        rkGrowthFactor C₁ C₂ P.maxStep * e k.castSucc :=
      mul_le_mul_of_nonneg_right (rkGrowthFactor_mono_step hf.pos.le hC₂ hhk_le) (norm_nonneg _)
    have hterm2 : (C₁ * P.stepSize k / 2) * ε_net ≤ (C₁ * P.maxStep / 2) * ε_net := by
      gcongr; exact hf.pos.le
    have hterm3 : M₃ / 12 * P.stepSize k ^ 3 ≤ M₃ / 12 * P.maxStep ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (P.stepSize_nonneg k) hhk_le 3)
        (div_nonneg hM₃_nn (by norm_num))
    change ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.succ -
      approxRollout f recon P u_vec x₀ k.succ‖ ≤ _
    rw [rk2DeepONetRolloutFromField_succ, approxRollout_succ]
    linarith
  exact linear_recurrence_le he0 ha hstep i

/-- Repaired conditional RK-2 DeepONet error bound against `approxRollout`: assuming `f` is
globally `C₁`-Lipschitz, `localSolutionOp f recon` is `C₂`-Lipschitz in the state (`0 ≤ C₂`), the
local ODE integrands are `C^2` with second-derivative norm bounded by `M₃`, the network satisfies
the sharpened approximation bound
`‖Φ(x_hat k, u_vec k, h_k) - F_net(x_hat k, u_vec k, h_k)‖ ≤ e_bar - C₄ * h ^ 2` with `0 ≤ C₄`,
and the quadrature-cancellation condition `M₃ ≤ 6 * C₁ * C₄` holds, then for every partition index
`i : Fin (M + 1)`, `‖x_hat i - x_tilde i‖ ≤ hatC C₁ C₂ P.maxStep i.val * e_bar`. -/
theorem norm_rk2DeepONetRolloutFromField_sub_localRollout_le {M n_s : ℕ}
    {f : E → U → E} {C₁ C₂ C₄ M₃ e_bar : ℝ}
    (hf : IsLipschitzControlField f C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄)
    (hM₃_le : M₃ ≤ 6 * C₁ * C₄)
    (recon : (Fin n_s → ℝ) → ℝ → U) (F_net : E → (Fin n_s → ℝ) → ℝ → E)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E)
    (hrecon_cont : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k)))
    (hreg : ∀ k : Fin M, ContDiffOn ℝ 2
      (fun s ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) s) (recon (u_vec k) s)) (Icc 0 (P.stepSize k)))
    (hM₃ : ∀ k : Fin M, ∀ s ∈ Icc 0 (P.stepSize k), ‖iteratedDerivWithin 2
      (fun τ ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) τ) (recon (u_vec k) τ)) (Icc 0 (P.stepSize k)) s‖ ≤ M₃)
    (hΦ_lip : ∀ k : Fin M, ∀ y₁ y₂ : E,
      ‖localSolutionOp f recon y₁ (u_vec k) (P.stepSize k) -
        localSolutionOp f recon y₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖y₁ - y₂‖)
    (hnet : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      ‖localSolutionOp f recon x_k (u_vec k) (P.stepSize k) -
        F_net x_k (u_vec k) (P.stepSize k)‖ ≤ e_bar - C₄ * P.maxStep ^ 2)
    (i : Fin (M + 1)) :
    ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ i -
        approxRollout f recon P u_vec x₀ i‖ ≤
      hatC C₁ C₂ P.maxStep i.val * e_bar := by
  by_cases hM : 0 < M
  · have hh_pos : 0 < P.maxStep := P.maxStep_pos hM
    have he_bar_nn : 0 ≤ e_bar := by
      have hk0 := hnet ⟨0, hM⟩
      have hnn : 0 ≤ e_bar - C₄ * P.maxStep ^ 2 := (norm_nonneg _).trans hk0
      have hsq : 0 ≤ C₄ * P.maxStep ^ 2 := mul_nonneg hC₄ (sq_nonneg _)
      linarith
    let e : Fin (M + 1) → ℝ := fun j ↦
      ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ j -
        approxRollout f recon P u_vec x₀ j‖
    have he0 : e 0 = 0 := by simp [e]
    have ha : 0 ≤ rkGrowthFactor C₁ C₂ P.maxStep :=
      rkGrowthFactor_nonneg hf.pos.le hC₂ hh_pos.le
    have hstep : ∀ k : Fin M,
        e k.succ ≤ rkGrowthFactor C₁ C₂ P.maxStep * e k.castSucc +
          (C₁ * P.maxStep / 2) * e_bar := by
      intro k
      have h1 := norm_rk2_step_sub_localSolutionOp_le hf (P.stepSize_nonneg k)
        (hrecon_cont k) (hreg k) (hM₃ k) (hΦ_lip k _ _) (hnet k)
      have hhk_nn : 0 ≤ P.stepSize k := P.stepSize_nonneg k
      have hhk_le : P.stepSize k ≤ P.maxStep := P.stepSize_le_maxStep k
      have hterm1 : rkGrowthFactor C₁ C₂ (P.stepSize k) * e k.castSucc ≤
          rkGrowthFactor C₁ C₂ P.maxStep * e k.castSucc :=
        mul_le_mul_of_nonneg_right (rkGrowthFactor_mono_step hf.pos.le hC₂ hhk_le) (norm_nonneg _)
      have hcancel : M₃ / 12 * P.stepSize k ^ 3 ≤
          (C₁ * P.stepSize k / 2) * (C₄ * P.maxStep ^ 2) := by
        have hsq_le : P.stepSize k ^ 2 ≤ P.maxStep ^ 2 := pow_le_pow_left₀ hhk_nn hhk_le 2
        calc M₃ / 12 * P.stepSize k ^ 3
            ≤ (6 * C₁ * C₄) / 12 * P.stepSize k ^ 3 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM₃_le (by norm_num))
                (pow_nonneg hhk_nn 3)
          _ = (C₁ * P.stepSize k / 2) * (C₄ * P.stepSize k ^ 2) := by ring
          _ ≤ (C₁ * P.stepSize k / 2) * (C₄ * P.maxStep ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hC₄)
                (div_nonneg (mul_nonneg hf.pos.le hhk_nn) zero_le_two)
      have hforcing : (C₁ * P.stepSize k / 2) * e_bar ≤ (C₁ * P.maxStep / 2) * e_bar :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhk_le hf.pos.le) zero_le_two)
          he_bar_nn
      change ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.succ -
        approxRollout f recon P u_vec x₀ k.succ‖ ≤ _
      rw [rk2DeepONetRolloutFromField_succ, approxRollout_succ]
      linarith
    have hrec := linear_recurrence_le he0 ha hstep i
    rw [hatC_eq_mul_geomCoeff hf.pos hC₂ hh_pos i.val]
    exact hrec.trans_eq (by ring)
  · obtain rfl : M = 0 := Nat.eq_zero_of_not_pos hM
    obtain rfl : i = 0 := Fin.eq_zero i
    simp

/-- Total cumulative error bound for the field-slope RK-2 DeepONet scheme: for every partition node
`t_i`, `‖x(t_i) - x_hat(t_i)‖ ≤ tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
hatC C₁ C₂ P.maxStep i.val * maxLocalInputError C₁ P κ`. -/
theorem norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le {M n_s : ℕ}
    {f : E → U → E} {C₁ C₂ C₄ M₃ : ℝ}
    (hf : IsLipschitzControlField f C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hM₃_le : M₃ ≤ 6 * C₁ * C₄)
    (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon_cont : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k)))
    {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k)
    (hreg : ∀ k : Fin M, ContDiffOn ℝ 2
      (fun s ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) s) (recon (u_vec k) s)) (Icc 0 (P.stepSize k)))
    (hM₃ : ∀ k : Fin M, ∀ s ∈ Icc 0 (P.stepSize k), ‖iteratedDerivWithin 2
      (fun τ ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) τ) (recon (u_vec k) τ)) (Icc 0 (P.stepSize k)) s‖ ≤ M₃)
    (hΦ_lip : ∀ k : Fin M, ∀ y₁ y₂ : E,
      ‖localSolutionOp f recon y₁ (u_vec k) (P.stepSize k) -
        localSolutionOp f recon y₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖y₁ - y₂‖)
    {F_net : E → (Fin n_s → ℝ) → ℝ → E}
    (hnet : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      ‖localSolutionOp f recon x_k (u_vec k) (P.stepSize k) -
        F_net x_k (u_vec k) (P.stepSize k)‖ ≤ maxLocalInputError C₁ P κ - C₄ * P.maxStep ^ 2)
    (i : Fin (M + 1)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) -
        rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ i‖ ≤
      tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
        hatC C₁ C₂ P.maxStep i.val * maxLocalInputError C₁ P κ := by
  have htilde := norm_exactSolutionOp_sub_approxRollout_le hf P x₀ hu hrecon_cont hκ i
  have hrk := norm_rk2DeepONetRolloutFromField_sub_localRollout_le hf hC₂ hC₄ hM₃_le
    recon F_net P u_vec x₀ hrecon_cont hreg hM₃ hΦ_lip hnet i
  have htri := norm_add_le
    (exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) -
      approxRollout f recon P u_vec x₀ i)
    (approxRollout f recon P u_vec x₀ i -
      rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ i)
  rw [sub_add_sub_cancel, norm_sub_rev (approxRollout f recon P u_vec x₀ i)] at htri
  exact htri.trans (add_le_add htilde hrk)

/-- Total cumulative error bound directly for the automatic-differentiation RK-2 rollout
(`rk2AutoDiffRollout`) when the time derivatives of `F_net` at `0` and `h_k` equal the control
vector field evaluations at the endpoint reconstructed inputs. -/
theorem norm_exactSolutionOp_sub_rk2AutoDiffRollout_le {M n_s : ℕ}
    {f : E → U → E} {C₁ C₂ C₄ M₃ : ℝ}
    (hf : IsLipschitzControlField f C₁) (hC₂ : 0 ≤ C₂) (hC₄ : 0 ≤ C₄) (hM₃_le : M₃ ≤ 6 * C₁ * C₄)
    (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon_cont : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k)))
    {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k)
    (hreg : ∀ k : Fin M, ContDiffOn ℝ 2
      (fun s ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) s) (recon (u_vec k) s)) (Icc 0 (P.stepSize k)))
    (hM₃ : ∀ k : Fin M, ∀ s ∈ Icc 0 (P.stepSize k), ‖iteratedDerivWithin 2
      (fun τ ↦ f (localFlow f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) τ) (recon (u_vec k) τ)) (Icc 0 (P.stepSize k)) s‖ ≤ M₃)
    (hΦ_lip : ∀ k : Fin M, ∀ y₁ y₂ : E,
      ‖localSolutionOp f recon y₁ (u_vec k) (P.stepSize k) -
        localSolutionOp f recon y₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖y₁ - y₂‖)
    {F_net : E → (Fin n_s → ℝ) → ℝ → E}
    (hk₁ : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      deriv (F_net x_k (u_vec k)) 0 = f x_k (recon (u_vec k) 0))
    (hk₂ : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      deriv (F_net x_k (u_vec k)) (P.stepSize k) =
        f (F_net x_k (u_vec k) (P.stepSize k)) (recon (u_vec k) (P.stepSize k)))
    (hnet : ∀ k : Fin M,
      let x_k := rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ k.castSucc
      ‖localSolutionOp f recon x_k (u_vec k) (P.stepSize k) -
        F_net x_k (u_vec k) (P.stepSize k)‖ ≤ maxLocalInputError C₁ P κ - C₄ * P.maxStep ^ 2)
    (i : Fin (M + 1)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) -
        rk2AutoDiffRollout F_net P u_vec x₀ i‖ ≤
      tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
        hatC C₁ C₂ P.maxStep i.val * maxLocalInputError C₁ P κ := by
  rw [rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ hk₁ hk₂]
  exact norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le hf hC₂ hC₄ hM₃_le P x₀ hu
    hrecon_cont hκ hreg hM₃ hΦ_lip hnet i

end RK2ErrorBounds

end Papers.arxiv_2206_06536
