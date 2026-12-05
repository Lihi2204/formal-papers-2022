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

public import Papers.arxiv_2206_06536.RungeKuttaError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples and Non-Vacuity Witnesses for the RK-2 DeepONet Error Bounds

This module provides concrete analytical counterexamples and multi-step intended-domain
non-vacuity witnesses for the data-driven explicit RK-2 DeepONet error bounds formalized in
`Papers.arxiv_2206_06536.RungeKuttaError`.

## Main declarations

- `Papers.arxiv_2206_06536.counterexample_rk_error_unconstrained_C4`: counterexample on the
  globally `1`-Lipschitz damped control system showing that the conditional RK-2 error bound
  fails when `C_4 > 0` is unconstrained by the local trapezoidal curvature `M_3`.
- `Papers.arxiv_2206_06536.counterexample_rk_error_twoLayerNet`: concrete `Real.tanh` two-layer
  neural network counterexample on a compact state-input domain satisfying the local network
  error condition while strictly violating the unguarded RK-2 error bound.
- `Papers.arxiv_2206_06536.witness_rk_error_pendulum`: multi-step intended-domain witness for
  `norm_rk2DeepONetRolloutFromField_sub_localRollout_le` on the nonlinear pendulum swing-up
  control system using a concrete `Real.tanh` two-layer network.
- `Papers.arxiv_2206_06536.witness_rk_theorem32_pendulum`: multi-step intended-domain joint
  non-vacuity witness for `norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le` on the
  nonlinear pendulum swing-up control system with oscillatory torque `pendulumOscInput`,
  piecewise-constant sensor reconstruction `constSensorRecon`, and a concrete `Real.tanh`
  two-layer network.

## Source correspondence

From `main.tex` (`arXiv:2206.06536`, ):
- , :
  `counterexample_rk_error_unconstrained_C4`, `counterexample_rk_error_twoLayerNet`,
  `witness_rk_error_pendulum`.
- Main RK-2 total error theorem + :
  `witness_rk_theorem32_pendulum`.

## Formalization Notes

- Verifies the counterexamples (`counterexample_rk_error_unconstrained_C4` and
  `counterexample_rk_error_twoLayerNet`) and intended-domain non-vacuity witnesses
  (`witness_rk_error_pendulum` and `witness_rk_theorem32_pendulum`) documented in
  `README.md#formalization-notes`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal

namespace Papers.arxiv_2206_06536

open ODE

/-! ### 1. Counterexamples Without Curvature Compatibility -/

section Counterexamples

private lemma abs_ofLp_le_norm_fin2 (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x.ofLp i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma norm_le_sum_abs_fin2' (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_left (by positivity) |>.mpr ?_
  have h0 : 0 ≤ |v.ofLp 0| := abs_nonneg _
  have h1 : 0 ≤ |v.ofLp 1| := abs_nonneg _
  simp only [Real.norm_eq_abs]
  nlinarith

private lemma norm_unit_e0 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

private lemma localFlow_damped_zero_input {h_step : ℝ} (hh : 0 ≤ h_step) {s : ℝ}
    (hs : s ∈ Icc 0 h_step) :
    localFlow dampedControlField (fun (_ : Fin 1 → ℝ) (_ : ℝ) ↦ (0 : ℝ))
      (WithLp.toLp 2 ![(1 : ℝ), 0]) (fun _ ↦ 0) h_step s =
      Real.exp (-s) • (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • e₀
  have hγ_cont : ContinuousOn γ (Icc 0 h_step) :=
    ((Real.continuous_exp.comp continuous_neg).smul continuous_const).continuousOn
  have hγ_init : γ 0 = e₀ := by simp [γ]
  have hγ_deriv : ∀ t ∈ Ioo 0 h_step, HasDerivAt γ (dampedControlField (γ t) 0) t := by
    intro t _
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id t).fun_neg.exp).congr_deriv (by dsimp only [id]; ring)
    refine (hexp.smul_const e₀).congr_deriv ?_
    rw [dampedControlField_zero_input, neg_smul]
  have hmin : min 0 h_step = 0 := min_eq_left hh
  have hmax : max 0 h_step = h_step := max_eq_right hh
  have heq := ODE.eq_nonautFlow_of_hasDerivAt
    (F := fun (_ : ℝ) x ↦ dampedControlField x 0)
    (a := min 0 h_step) (b := max 0 h_step) (K := 1) (t₀ := 0)
    ⟨min_le_left _ _, le_max_left _ _⟩
    (isLipschitzControlField_dampedControlField.continuousOn_comp continuousOn_const)
    (fun _ _ x y ↦ isLipschitzControlField_dampedControlField.lip_state x y 0)
    (by rwa [hmin, hmax]) hγ_init (by simpa [hmin, hmax] using hγ_deriv)
    (by rwa [hmin, hmax])
  rw [localFlow_def]
  exact heq.symm

/-- **Counterexample to unguarded conditional RK-2 error bound**: on the smooth globally
`1`-Lipschitz control system `dampedControlField` over `EuclideanSpace ℝ (Fin 2)` with uniform
partition `0 = t₀ < t₁ = 1` (`M = 1`, `h = 1`), initial state `x₀ = (1, 0)`, zero sensor
reconstruction `recon = 0`, input error parameter `e_bar = Real.exp 1 / 1000`, arbitrary constant
`C₄ = 1 / 10000 > 0` satisfying `e_bar - C₄ * h ^ 2 > 0`, and exact network `F_net = Φ` (zero
approximation error globally), the claimed upper bound `hatC 1 C₂ h 1 * e_bar` is strictly
violated at `n = 1` for every `C₂ ≥ 0`. This demonstrates that the compatibility hypothesis
`M₃ ≤ 6 * C₁ * C₄` linking `C₄` to the local trapezoidal curvature `M₃` is necessary. -/
theorem counterexample_rk_error_unconstrained_C4 :
    let f := dampedControlField
    let recon : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
    let Φ := localSolutionOp f recon
    let P : TimePartition 1 := TimePartition.uniformPartition (M := 1) 0 1 zero_lt_one
    let u_vec : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e_bar : ℝ := Real.exp 1 / 1000
    let C₄ : ℝ := 1 / 10000
    IsLipschitzControlField f 1 ∧
      0 < C₄ ∧
      0 < e_bar - C₄ * P.maxStep ^ 2 ∧
      (∀ k : Fin 1, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 2),
        ‖Φ y₁ (u_vec k) (P.stepSize k) - Φ y₂ (u_vec k) (P.stepSize k)‖ ≤
          Real.exp 1 * ‖y₁ - y₂‖) ∧
      (∀ y u h, ‖Φ y u h - Φ y u h‖ < e_bar - C₄ * P.maxStep ^ 2) ∧
      ∀ C₂ : ℝ, 0 ≤ C₂ →
        hatC 1 C₂ P.maxStep (1 : Fin 2).val * e_bar <
          ‖rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 -
            approxRollout f recon P u_vec x₀ 1‖ := by
  dsimp only
  set f := dampedControlField
  set recon : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
  set Φ := localSolutionOp f recon
  set P : TimePartition 1 := TimePartition.uniformPartition (M := 1) 0 1 zero_lt_one
  set u_vec : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set e_bar : ℝ := Real.exp 1 / 1000
  set C₄ : ℝ := 1 / 10000
  have hmax : P.maxStep = 1 := TimePartition.uniformPartition_maxStep zero_lt_one 0 1 zero_lt_one
  have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hexp_inv : (100 / 272 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, show (100 / 272 : ℝ) = (272 / 100)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp_lt
  have hpos_margin : 0 < e_bar - C₄ * P.maxStep ^ 2 := by
    rw [hmax]; dsimp only [e_bar, C₄]; linarith
  have hΦ_x₀ : Φ x₀ (u_vec 0) 1 = Real.exp (-1) • x₀ := by
    change localFlow dampedControlField (fun _ _ ↦ 0) x₀ (fun _ ↦ 0) 1 1 = _
    exact localFlow_damped_zero_input zero_le_one ⟨zero_le_one, le_rfl⟩
  have htilde1 : approxRollout f recon P u_vec x₀ 1 = Real.exp (-1) • x₀ := by
    change approxRollout f recon P u_vec x₀ (0 : Fin 1).succ = _
    rw [approxRollout_succ, Fin.castSucc_zero, approxRollout_zero,
      TimePartition.uniformPartition_stepSize]
    exact hΦ_x₀
  have hhat1 : rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 =
      ((1 - Real.exp (-1)) / 2) • x₀ := by
    change rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ (0 : Fin 1).succ = _
    rw [rk2DeepONetRolloutFromField_succ, Fin.castSucc_zero, rk2DeepONetRolloutFromField_zero,
      TimePartition.uniformPartition_stepSize, hΦ_x₀]
    dsimp only [f, recon]
    rw [dampedControlField_zero_input, dampedControlField_zero_input]
    module
  have hnorm_diff :
      ‖rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 - approxRollout f recon P u_vec x₀ 1‖ =
        (3 * Real.exp (-1) - 1) / 2 := by
    rw [hhat1, htilde1, ← sub_smul, norm_smul, norm_unit_e0, mul_one, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    ring
  refine ⟨isLipschitzControlField_dampedControlField, by norm_num [C₄], hpos_margin, ?_, ?_, ?_⟩
  · intro k y₁ y₂
    rw [TimePartition.uniformPartition_stepSize]
    simpa [one_mul] using norm_localSolutionOp_sub_le_of_nonneg
      isLipschitzControlField_dampedControlField zero_le_one continuousOn_const y₁ y₂
  · intro y u h
    simpa using hpos_margin
  · intro C₂ hC₂
    rw [hmax, hnorm_diff]
    have hhatC : hatC 1 C₂ 1 (1 : Fin 2).val = 1 / 2 := by
      simpa using hatC_one (C₁ := 1) (C₂ := C₂) (h := 1) zero_lt_one hC₂ zero_lt_one
    rw [hhatC]
    dsimp only [e_bar]
    linarith

/-- **Concrete `Real.tanh` two-layer network counterexample without curvature compatibility**:
on the same smooth globally `1`-Lipschitz system `dampedControlField` with `h = 1`,
`e_bar = Real.exp 1 / 1000`, and `C₄ = 1 / 10000`, there exists a smooth `Real.tanh`
`TwoLayerNet 2 1 K` whose prediction `F_net y v _ = net.eval Real.tanh y v` approximates
`localSolutionOp f recon y v 1` within `< e_bar - C₄ * h ^ 2` across the entire compact ball
`Metric.closedBall 0 2 ×ˢ Set.range u_vec`, yet the unguarded RK-2 error bound is still
strictly violated at `n = 1` for every `C₂ ≥ 0`. -/
theorem counterexample_rk_error_twoLayerNet :
    let f := dampedControlField
    let recon : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
    let Φ := localSolutionOp f recon
    let P : TimePartition 1 := TimePartition.uniformPartition (M := 1) 0 1 zero_lt_one
    let u_vec : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e_bar : ℝ := Real.exp 1 / 1000
    let C₄ : ℝ := 1 / 10000
    ∃ (K : ℕ) (net : TwoLayerNet 2 1 K),
      let F_net : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun y v _ ↦ net.eval Real.tanh y v
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, ∀ k : Fin 1,
        ‖Φ y (u_vec k) (P.stepSize k) - F_net y (u_vec k) (P.stepSize k)‖ <
          e_bar - C₄ * P.maxStep ^ 2) ∧
      ∀ C₂ : ℝ, 0 ≤ C₂ →
        hatC 1 C₂ P.maxStep (1 : Fin 2).val * e_bar <
          ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ 1 -
            approxRollout f recon P u_vec x₀ 1‖ := by
  dsimp only
  set f := dampedControlField
  set recon : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ 0
  set Φ := localSolutionOp f recon
  set P : TimePartition 1 := TimePartition.uniformPartition (M := 1) 0 1 zero_lt_one
  set u_vec : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set e_bar : ℝ := Real.exp 1 / 1000
  set C₄ : ℝ := 1 / 10000
  have hmax : P.maxStep = 1 := TimePartition.uniformPartition_maxStep zero_lt_one 0 1 zero_lt_one
  have hexp_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hexp_inv : (100 / 272 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, show (100 / 272 : ℝ) = (272 / 100)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp_lt
  have heps_lt : (1 / 100000 : ℝ) < e_bar - C₄ * P.maxStep ^ 2 := by
    rw [hmax]; dsimp only [e_bar, C₄]; linarith
  have hS_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ×ˢ range u_vec) :=
    (isCompact_closedBall 0 2).prod (finite_range u_vec).isCompact
  have hrecon_cont : Continuous (uncurry recon) := continuous_const
  obtain ⟨K, net, hnet_S⟩ := exists_twoLayerNet_tanh_localSolutionOp_lt
    isLipschitzControlField_dampedControlField hrecon_cont zero_le_one hS_comp
    (e_bar := 1 / 100000) (by norm_num)
  refine ⟨K, net, ?_, ?_⟩
  · intro y hy k
    rw [TimePartition.uniformPartition_stepSize]
    exact (hnet_S (y, u_vec k) ⟨hy, ⟨k, rfl⟩⟩).trans heps_lt
  · intro C₂ hC₂
    set F_net : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun y v _ ↦ net.eval Real.tanh y v
    have hx₀_ball : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [mem_closedBall, dist_zero_right, norm_unit_e0]; norm_num
    have hnet_x₀ : ‖Φ x₀ (u_vec 0) 1 - F_net x₀ (u_vec 0) 1‖ ≤ 1 / 100000 :=
      (hnet_S (x₀, u_vec 0) ⟨hx₀_ball, ⟨0, rfl⟩⟩).le
    have hΦ_x₀ : Φ x₀ (u_vec 0) 1 = Real.exp (-1) • x₀ := by
      change localFlow dampedControlField (fun _ _ ↦ 0) x₀ (fun _ ↦ 0) 1 1 = _
      exact localFlow_damped_zero_input zero_le_one ⟨zero_le_one, le_rfl⟩
    have htilde1 : approxRollout f recon P u_vec x₀ 1 = Real.exp (-1) • x₀ := by
      change approxRollout f recon P u_vec x₀ (0 : Fin 1).succ = _
      rw [approxRollout_succ, Fin.castSucc_zero, approxRollout_zero,
        TimePartition.uniformPartition_stepSize]
      exact hΦ_x₀
    have hrk_diff :
        rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 -
          rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ 1 =
        (1 / 2 : ℝ) • (F_net x₀ (u_vec 0) 1 - Φ x₀ (u_vec 0) 1) := by
      change rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ (0 : Fin 1).succ -
        rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ (0 : Fin 1).succ = _
      rw [rk2DeepONetRolloutFromField_succ, rk2DeepONetRolloutFromField_succ,
        Fin.castSucc_zero, rk2DeepONetRolloutFromField_zero, rk2DeepONetRolloutFromField_zero,
        TimePartition.uniformPartition_stepSize]
      dsimp only [f, recon]
      rw [dampedControlField_zero_input, dampedControlField_zero_input,
        dampedControlField_zero_input]
      module
    have hnorm_rk_diff :
        ‖rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 -
          rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ 1‖ ≤ 1 / 200000 := by
      rw [hrk_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        norm_sub_rev]
      linarith
    have hexact_diff :
        ‖rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 -
          approxRollout f recon P u_vec x₀ 1‖ = (3 * Real.exp (-1) - 1) / 2 := by
      have hhatΦ : rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 =
          ((1 - Real.exp (-1)) / 2) • x₀ := by
        change rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ (0 : Fin 1).succ = _
        rw [rk2DeepONetRolloutFromField_succ, Fin.castSucc_zero, rk2DeepONetRolloutFromField_zero,
          TimePartition.uniformPartition_stepSize, hΦ_x₀]
        dsimp only [f, recon]
        rw [dampedControlField_zero_input, dampedControlField_zero_input]
        module
      rw [hhatΦ, htilde1, ← sub_smul, norm_smul, norm_unit_e0, mul_one, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    have htri :
        ‖rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 -
            approxRollout f recon P u_vec x₀ 1‖ ≤
          ‖rk2DeepONetRolloutFromField f recon Φ P u_vec x₀ 1 -
              rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ 1‖ +
            ‖rk2DeepONetRolloutFromField f recon F_net P u_vec x₀ 1 -
              approxRollout f recon P u_vec x₀ 1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [hmax]
    have hhatC : hatC 1 C₂ 1 (1 : Fin 2).val = 1 / 2 := by
      simpa using hatC_one (C₁ := 1) (C₂ := C₂) (h := 1) zero_lt_one hC₂ zero_lt_one
    rw [hhatC]
    dsimp only [e_bar]
    linarith

end Counterexamples

/-! ### 2. Multi-Step Nonlinear Pendulum Non-Vacuity Witnesses for RK-2 -/

section PendulumRK2Witnesses

private noncomputable def paperPendulumField :
    EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  pendulumField 1 1 (1 / 12) (981 / 100) (1 / 100)

private noncomputable def paperPendulumLip : ℝ :=
  max (pendulumStateLipschitzConst 1 1 (1 / 12) (981 / 100) (1 / 100))
    (pendulumInputLipschitzConst 1 1 (1 / 12))

private lemma paperPendulumLip_eq : paperPendulumLip = 3149 / 200 := by
  dsimp only [paperPendulumLip]
  rw [pendulumStateLipschitzConst_def, pendulumInputLipschitzConst_def, pendulumInertia_paper]
  norm_num

private lemma isLipschitzControlField_paperPendulum :
    IsLipschitzControlField paperPendulumField paperPendulumLip :=
  isLipschitzControlField_pendulumField (by rw [pendulumInertia_paper]; norm_num)

private lemma paperPendulumField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (paperPendulumField x u).ofLp 0 = x.ofLp 1 := rfl

private lemma paperPendulumField_apply_one (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (paperPendulumField x u).ofLp 1 =
      3 * (u - x.ofLp 1 / 100 - (981 / 200) * Real.sin (x.ofLp 0)) := by
  dsimp only [paperPendulumField]
  rw [pendulumField_apply_one, pendulumInertia_paper]
  ring

private lemma norm_paperPendulumField_le {x : EuclideanSpace ℝ (Fin 2)} {u : ℝ} (hu : |u| ≤ 1) :
    ‖paperPendulumField x u‖ ≤ 16 * (‖x‖ + 1) := by
  have h0 : paperPendulumField x u - paperPendulumField 0 0 = paperPendulumField x u := by
    rw [show paperPendulumField 0 0 = 0 from pendulumField_zero 1 1 (1 / 12) (981 / 100) (1 / 100),
      sub_zero]
  have hlip := isLipschitzControlField_paperPendulum.norm_sub_le x 0 u 0
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, paperPendulumLip_eq] at hlip
  nlinarith [norm_nonneg x]

private lemma exp_paperPendulum_step_le : Real.exp (paperPendulumLip * (1 / 100)) ≤ 6 / 5 := by
  rw [paperPendulumLip_eq]
  have h1 : 0 ≤ (3149 / 200 : ℝ) * (1 / 100) := by norm_num
  have h2 : (3149 / 200 : ℝ) * (1 / 100) < 1 := by norm_num
  exact (Real.exp_bound_div_one_sub_of_interval h1 h2).trans (by norm_num)

private lemma norm_localFlow_paperPendulum_le
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : ‖y₀‖ ≤ 5) (u_vec : Fin 1 → ℝ) (hu : |u_vec 0| ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 100)) :
    ‖localFlow paperPendulumField constSensorRecon y₀ u_vec (1 / 100) s‖ ≤ 7 := by
  have hf := isLipschitzControlField_paperPendulum
  have hmin : min (0 : ℝ) (1 / 100) = 0 := min_eq_left (by norm_num)
  have hmax : max (0 : ℝ) (1 / 100) = 1 / 100 := max_eq_right (by norm_num)
  have hs_mm : s ∈ Icc (min (0 : ℝ) (1 / 100)) (max (0 : ℝ) (1 / 100)) := by
    rwa [hmin, hmax]
  have hflow0 :
      ODE.nonautFlow (fun (_ : ℝ) x ↦ paperPendulumField x 0)
        (min (0 : ℝ) (1 / 100)) (max (0 : ℝ) (1 / 100)) 0 0 s = 0 := by
    refine (ODE.eq_nonautFlow_of_hasDerivAt
      (F := fun (_ : ℝ) x ↦ paperPendulumField x 0)
      (a := min (0 : ℝ) (1 / 100)) (b := max (0 : ℝ) (1 / 100))
      (K := paperPendulumLip) (t₀ := 0)
      ⟨min_le_left _ _, le_max_left _ _⟩
      (hf.continuousOn_comp (u := fun _ ↦ (0 : ℝ)) continuousOn_const)
      (fun _ _ x y ↦ hf.lip_state x y 0)
      continuousOn_const rfl
      (fun t _ ↦ by
        rw [show paperPendulumField 0 0 = 0 from
          pendulumField_zero 1 1 (1 / 12) (981 / 100) (1 / 100)]
        exact hasDerivAt_const t 0)
      hs_mm).symm
  have hpert : ∀ τ ∈ Icc (min (0 : ℝ) (1 / 100)) (max (0 : ℝ) (1 / 100)),
      ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖paperPendulumField x (constSensorRecon u_vec τ) - paperPendulumField x 0‖ ≤
          paperPendulumLip := by
    intro τ _ x
    have hlip := hf.lip_input x (constSensorRecon u_vec τ) 0
    rw [sub_zero, constSensorRecon_def, Real.norm_eq_abs] at hlip
    exact hlip.trans (mul_le_of_le_one_right hf.pos.le hu)
  have hgr := ODE.dist_nonautFlow_le
    (F₁ := fun τ x ↦ paperPendulumField x (constSensorRecon u_vec τ))
    (F₂ := fun (_ : ℝ) x ↦ paperPendulumField x 0)
    (a := min (0 : ℝ) (1 / 100)) (b := max (0 : ℝ) (1 / 100))
    (K₁ := paperPendulumLip) (K₂ := paperPendulumLip) (ε := paperPendulumLip)
    (t₀ := 0) (t := s)
    ⟨min_le_left _ _, le_max_left _ _⟩ hs_mm
    (hf.continuousOn_comp (u := constSensorRecon u_vec) continuousOn_const)
    (fun τ _ x y ↦ hf.lip_state x y (constSensorRecon u_vec τ))
    (hf.continuousOn_comp (u := fun _ ↦ (0 : ℝ)) continuousOn_const)
    (fun _ _ x y ↦ hf.lip_state x y 0)
    hpert y₀ 0
  rw [← localFlow_def, hflow0, dist_zero_right, dist_zero_right, sub_zero,
    abs_of_nonneg hs.1, gronwallBound_of_K_ne_0 hf.pos.ne',
    div_self hf.pos.ne'] at hgr
  dsimp only at hgr
  have hexp_s : Real.exp (paperPendulumLip * s) ≤ 6 / 5 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hf.pos.le)).trans exp_paperPendulum_step_le
  nlinarith [Real.exp_pos (paperPendulumLip * s), norm_nonneg y₀]

private lemma norm_localSolutionOp_paperPendulum_step_le
    (y₀ : EuclideanSpace ℝ (Fin 2)) (u_vec : Fin 1 → ℝ) (hu : |u_vec 0| ≤ 1) :
    ‖localSolutionOp paperPendulumField constSensorRecon y₀ u_vec (1 / 100)‖ ≤
      (6 / 5) * ‖y₀‖ + 1 / 5 := by
  have hf := isLipschitzControlField_paperPendulum
  have hmin : min (0 : ℝ) (1 / 100) = 0 := min_eq_left (by norm_num)
  have hmax : max (0 : ℝ) (1 / 100) = 1 / 100 := max_eq_right (by norm_num)
  have hflow0 :
      ODE.nonautFlow (fun (_ : ℝ) x ↦ paperPendulumField x 0)
        (min (0 : ℝ) (1 / 100)) (max (0 : ℝ) (1 / 100)) 0 0 (1 / 100) = 0 := by
    refine (ODE.eq_nonautFlow_of_hasDerivAt
      (F := fun (_ : ℝ) x ↦ paperPendulumField x 0)
      (a := min (0 : ℝ) (1 / 100)) (b := max (0 : ℝ) (1 / 100))
      (K := paperPendulumLip) (t₀ := 0)
      ⟨min_le_left _ _, le_max_left _ _⟩
      (hf.continuousOn_comp (u := fun _ ↦ (0 : ℝ)) continuousOn_const)
      (fun _ _ x y ↦ hf.lip_state x y 0)
      continuousOn_const rfl
      (fun t _ ↦ by
        rw [show paperPendulumField 0 0 = 0 from
          pendulumField_zero 1 1 (1 / 12) (981 / 100) (1 / 100)]
        exact hasDerivAt_const t 0)
      ⟨min_le_right _ _, le_max_right _ _⟩).symm
  have hpert : ∀ τ ∈ Icc (min (0 : ℝ) (1 / 100)) (max (0 : ℝ) (1 / 100)),
      ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖paperPendulumField x (constSensorRecon u_vec τ) - paperPendulumField x 0‖ ≤
          paperPendulumLip := by
    intro τ _ x
    have hlip := hf.lip_input x (constSensorRecon u_vec τ) 0
    rw [sub_zero, constSensorRecon_def, Real.norm_eq_abs] at hlip
    exact hlip.trans (mul_le_of_le_one_right hf.pos.le hu)
  have hgr := ODE.dist_nonautFlow_le
    (F₁ := fun τ x ↦ paperPendulumField x (constSensorRecon u_vec τ))
    (F₂ := fun (_ : ℝ) x ↦ paperPendulumField x 0)
    (a := min (0 : ℝ) (1 / 100)) (b := max (0 : ℝ) (1 / 100))
    (K₁ := paperPendulumLip) (K₂ := paperPendulumLip) (ε := paperPendulumLip)
    (t₀ := 0) (t := 1 / 100)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    (hf.continuousOn_comp (u := constSensorRecon u_vec) continuousOn_const)
    (fun τ _ x y ↦ hf.lip_state x y (constSensorRecon u_vec τ))
    (hf.continuousOn_comp (u := fun _ ↦ (0 : ℝ)) continuousOn_const)
    (fun _ _ x y ↦ hf.lip_state x y 0)
    hpert y₀ 0
  rw [← localFlow_def, ← localSolutionOp_def, hflow0, dist_zero_right, dist_zero_right, sub_zero,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100), gronwallBound_of_K_ne_0 hf.pos.ne',
    div_self hf.pos.ne'] at hgr
  dsimp only at hgr
  have hexp := exp_paperPendulum_step_le
  nlinarith [norm_nonneg y₀]

private lemma paperPendulum_integrand_contDiffOn
    (y₀ : EuclideanSpace ℝ (Fin 2)) (u_vec : Fin 1 → ℝ) :
    ContDiffOn ℝ 2
      (fun s ↦ paperPendulumField
        (localFlow paperPendulumField constSensorRecon y₀ u_vec (1 / 100) s)
        (constSensorRecon u_vec s))
      (Icc 0 (1 / 100)) := by
  have hJ : 0 < pendulumInertia 1 1 (1 / 12) := by rw [pendulumInertia_paper]; norm_num
  exact contDiffOn_trapezoidalIntegrand_pendulum hJ (u_vec 0) y₀ u_vec (by norm_num)

private lemma paperPendulum_integrand_iteratedDerivWithin_le
    {y₀ : EuclideanSpace ℝ (Fin 2)} (hy₀ : ‖y₀‖ ≤ 5) (u_vec : Fin 1 → ℝ) (hu : |u_vec 0| ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 100)) :
    ‖iteratedDerivWithin 2
      (fun τ ↦ paperPendulumField
        (localFlow paperPendulumField constSensorRecon y₀ u_vec (1 / 100) τ)
        (constSensorRecon u_vec τ))
      (Icc 0 (1 / 100)) s‖ ≤ 1100 := by
  let I₀ : Set ℝ := Icc 0 (1 / 100)
  have huniq : UniqueDiffOn ℝ I₀ := uniqueDiffOn_Icc (by norm_num)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    localFlow paperPendulumField constSensorRecon y₀ u_vec (1 / 100)
  let θ : ℝ → ℝ := fun τ ↦ (γ τ).ofLp 0
  let ωv : ℝ → ℝ := fun τ ↦ (γ τ).ofLp 1
  let u₀ : ℝ := u_vec 0
  let α : ℝ → ℝ := fun τ ↦ 3 * (u₀ - ωv τ / 100 - (981 / 200) * Real.sin (θ τ))
  let β : ℝ → ℝ := fun τ ↦ 3 * (-(α τ / 100) - (981 / 200) * (Real.cos (θ τ) * ωv τ))
  let δ : ℝ → ℝ := fun τ ↦
    3 * (-(β τ / 100) - (981 / 200) * ((-Real.sin (θ τ) * ωv τ) * ωv τ + Real.cos (θ τ) * α τ))
  have hγ_deriv : ∀ τ ∈ I₀, HasDerivWithinAt γ (paperPendulumField (γ τ) u₀) I₀ τ :=
    fun τ hτ ↦ hasDerivWithinAt_localFlow isLipschitzControlField_paperPendulum
      (by norm_num) continuousOn_const y₀ hτ
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v.ofLp 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous }
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v.ofLp 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous }
  have hθ_deriv : ∀ τ ∈ I₀, HasDerivWithinAt θ (ωv τ) I₀ τ := fun τ hτ ↦
    proj0.hasFDerivAt.comp_hasDerivWithinAt τ (hγ_deriv τ hτ)
  have hω_deriv : ∀ τ ∈ I₀, HasDerivWithinAt ωv (α τ) I₀ τ := fun τ hτ ↦ by
    refine (proj1.hasFDerivAt.comp_hasDerivWithinAt τ (hγ_deriv τ hτ)).congr_deriv ?_
    exact paperPendulumField_apply_one (γ τ) u₀
  have hα_deriv : ∀ τ ∈ I₀, HasDerivWithinAt α (β τ) I₀ τ := fun τ hτ ↦ by
    have hsin : HasDerivWithinAt (fun r ↦ Real.sin (θ r)) (Real.cos (θ τ) * ωv τ) I₀ τ :=
      (Real.hasDerivAt_sin (θ τ)).comp_hasDerivWithinAt τ (hθ_deriv τ hτ)
    have hsub1 : HasDerivWithinAt (fun r ↦ u₀ - ωv r / 100) (0 - α τ / 100) I₀ τ :=
      (hasDerivWithinAt_const τ I₀ u₀).fun_sub ((hω_deriv τ hτ).div_const 100)
    exact ((hsub1.fun_sub (hsin.const_mul (981 / 200))).const_mul 3).congr_deriv (by
      dsimp only [β]; ring)
  have hβ_deriv : ∀ τ ∈ I₀, HasDerivWithinAt β (δ τ) I₀ τ := fun τ hτ ↦ by
    have hcos : HasDerivWithinAt (fun r ↦ Real.cos (θ r)) (-Real.sin (θ τ) * ωv τ) I₀ τ :=
      (Real.hasDerivAt_cos (θ τ)).comp_hasDerivWithinAt τ (hθ_deriv τ hτ)
    have hprod : HasDerivWithinAt (fun r ↦ Real.cos (θ r) * ωv r)
        ((-Real.sin (θ τ) * ωv τ) * ωv τ + Real.cos (θ τ) * α τ) I₀ τ :=
      hcos.fun_mul (hω_deriv τ hτ)
    have hneg : HasDerivWithinAt (fun r ↦ -(α r / 100)) (-(β τ / 100)) I₀ τ :=
      ((hα_deriv τ hτ).div_const 100).fun_neg
    exact ((hneg.fun_sub (hprod.const_mul (981 / 200))).const_mul 3).congr_deriv rfl
  let mkLp : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun a b ↦ WithLp.toLp 2 ![a, b]
  have hmk_deriv : ∀ (f₁ f₂ f₁' f₂' : ℝ → ℝ) (τ : ℝ),
      HasDerivWithinAt f₁ (f₁' τ) I₀ τ → HasDerivWithinAt f₂ (f₂' τ) I₀ τ →
      HasDerivWithinAt (fun r ↦ mkLp (f₁ r) (f₂ r)) (mkLp (f₁' τ) (f₂' τ)) I₀ τ := by
    intro f₁ f₂ f₁' f₂' τ hf₁ hf₂
    let L₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun a ↦ WithLp.toLp 2 ![a, 0]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp
        cont := by
          refine Continuous.comp ?_ (continuous_pi fun i ↦ ?_)
          · exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous
          · fin_cases i
            · exact continuous_id
            · exact continuous_const }
    let L₂ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun b ↦ WithLp.toLp 2 ![0, b]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c b ↦ by ext i; fin_cases i <;> simp
        cont := by
          refine Continuous.comp ?_ (continuous_pi fun i ↦ ?_)
          · exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous
          · fin_cases i
            · exact continuous_const
            · exact continuous_id }
    have hd := (L₁.hasFDerivAt.comp_hasDerivWithinAt τ hf₁).fun_add
      (L₂.hasFDerivAt.comp_hasDerivWithinAt τ hf₂)
    refine (hd.congr (fun r _ ↦ ?_) ?_).congr_deriv ?_
    · ext i; fin_cases i <;> simp [mkLp, L₁, L₂]
    · ext i; fin_cases i <;> simp [mkLp, L₁, L₂]
    · ext i; fin_cases i <;> simp [mkLp, L₁, L₂]
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ mkLp (ωv τ) (α τ)
  have hg_eq : ∀ τ ∈ I₀,
      paperPendulumField (γ τ) (constSensorRecon u_vec τ) = g τ := by
    intro τ _
    ext i
    fin_cases i
    · rfl
    · exact paperPendulumField_apply_one (γ τ) u₀
  have hd1 : ∀ τ ∈ I₀, HasDerivWithinAt g (mkLp (α τ) (β τ)) I₀ τ := fun τ hτ ↦
    hmk_deriv ωv α α β τ (hω_deriv τ hτ) (hα_deriv τ hτ)
  have hd2 : ∀ τ ∈ I₀, HasDerivWithinAt (fun r ↦ mkLp (α r) (β r)) (mkLp (β τ) (δ τ)) I₀ τ :=
    fun τ hτ ↦ hmk_deriv α β β δ τ (hα_deriv τ hτ) (hβ_deriv τ hτ)
  have hiter1 : EqOn (iteratedDerivWithin 1 g I₀) (fun τ ↦ mkLp (α τ) (β τ)) I₀ :=
    fun τ hτ ↦ by
      rw [iteratedDerivWithin_one]
      exact (hd1 τ hτ).derivWithin (huniq τ hτ)
  have hiter2 : iteratedDerivWithin 2 g I₀ s = mkLp (β s) (δ s) := by
    rw [iteratedDerivWithin_succ, derivWithin_congr hiter1 (hiter1 hs)]
    exact (hd2 s hs).derivWithin (huniq s hs)
  have hγ_norm : ‖γ s‖ ≤ 7 := norm_localFlow_paperPendulum_le hy₀ u_vec hu hs
  have hθ_bd : |θ s| ≤ 7 := (abs_ofLp_le_norm_fin2 (γ s) 0).trans hγ_norm
  have hω_bd : |ωv s| ≤ 7 := (abs_ofLp_le_norm_fin2 (γ s) 1).trans hγ_norm
  have hsin_bd : |Real.sin (θ s)| ≤ 1 := Real.abs_sin_le_one (θ s)
  have hcos_bd : |Real.cos (θ s)| ≤ 1 := Real.abs_cos_le_one (θ s)
  have hα_bd : |α s| ≤ 18 := by
    dsimp only [α]
    have h1 := abs_sub (u₀ - ωv s / 100) ((981 / 200) * Real.sin (θ s))
    have h2 := abs_sub u₀ (ωv s / 100)
    have h3 : |ωv s / 100| ≤ 7 / 100 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]; linarith
    have h4 : |(981 / 200) * Real.sin (θ s)| ≤ 981 / 200 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 981 / 200)]; nlinarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hβ_bd : |β s| ≤ 104 := by
    dsimp only [β]
    have h1 := abs_sub (-(α s / 100)) ((981 / 200) * (Real.cos (θ s) * ωv s))
    have h2 : |-(α s / 100)| ≤ 18 / 100 := by
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]; linarith
    have h3 : |(981 / 200) * (Real.cos (θ s) * ωv s)| ≤ (981 / 200) * 7 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 981 / 200)]
      nlinarith [abs_nonneg (Real.cos (θ s)), abs_nonneg (ωv s)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hδ_bd : |δ s| ≤ 990 := by
    dsimp only [δ]
    have h1 := abs_sub (-(β s / 100))
      ((981 / 200) * ((-Real.sin (θ s) * ωv s) * ωv s + Real.cos (θ s) * α s))
    have h2 : |-(β s / 100)| ≤ 104 / 100 := by
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]; linarith
    have h3 : |(-Real.sin (θ s) * ωv s) * ωv s| ≤ 49 := by
      rw [abs_mul, abs_mul, abs_neg]
      have hsq : |ωv s| * |ωv s| ≤ 49 := by nlinarith [abs_nonneg (ωv s)]
      nlinarith [abs_nonneg (Real.sin (θ s)), abs_nonneg (ωv s)]
    have h4 : |Real.cos (θ s) * α s| ≤ 18 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.cos (θ s)), abs_nonneg (α s)]
    have h5 := abs_add_le ((-Real.sin (θ s) * ωv s) * ωv s) (Real.cos (θ s) * α s)
    have h6 : |(981 / 200) * ((-Real.sin (θ s) * ωv s) * ωv s + Real.cos (θ s) * α s)| ≤
        (981 / 200) * 67 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 981 / 200)]; linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  rw [iteratedDerivWithin_congr hg_eq hs, hiter2]
  have hsum := norm_le_sum_abs_fin2' (mkLp (β s) (δ s))
  change ‖mkLp (β s) (δ s)‖ ≤ 1100
  have hc0 : |(mkLp (β s) (δ s)).ofLp 0| = |β s| := rfl
  have hc1 : |(mkLp (β s) (δ s)).ofLp 1| = |δ s| := rfl
  linarith

private lemma rk2_paperPendulum_step_norm_le
    (y₀ : EuclideanSpace ℝ (Fin 2)) (u_vec : Fin 1 → ℝ) (hu : |u_vec 0| ≤ 1)
    {F_step : EuclideanSpace ℝ (Fin 2)}
    (hF : ‖localSolutionOp paperPendulumField constSensorRecon y₀ u_vec (1 / 100) - F_step‖ ≤
      1 / 100) :
    ‖y₀ + ((1 / 100 : ℝ) / 2) •
        (paperPendulumField y₀ (constSensorRecon u_vec 0) +
          paperPendulumField F_step (constSensorRecon u_vec (1 / 100)))‖ ≤
      (7 / 5) * ‖y₀‖ + 2 / 5 := by
  set Φ₀ := localSolutionOp paperPendulumField constSensorRecon y₀ u_vec (1 / 100)
  have hΦ₀ : ‖Φ₀‖ ≤ (6 / 5) * ‖y₀‖ + 1 / 5 :=
    norm_localSolutionOp_paperPendulum_step_le y₀ u_vec hu
  have hF_norm : ‖F_step‖ ≤ (6 / 5) * ‖y₀‖ + 21 / 100 := by
    have htri : ‖F_step‖ ≤ ‖F_step - Φ₀‖ + ‖Φ₀‖ := norm_le_norm_sub_add F_step Φ₀
    rw [norm_sub_rev] at htri
    linarith
  have hf_y₀ : ‖paperPendulumField y₀ (constSensorRecon u_vec 0)‖ ≤ 16 * (‖y₀‖ + 1) :=
    norm_paperPendulumField_le hu
  have hf_F : ‖paperPendulumField F_step (constSensorRecon u_vec (1 / 100))‖ ≤
      16 * (‖F_step‖ + 1) :=
    norm_paperPendulumField_le hu
  have htri1 := norm_add_le y₀
    (((1 / 100 : ℝ) / 2) •
      (paperPendulumField y₀ (constSensorRecon u_vec 0) +
        paperPendulumField F_step (constSensorRecon u_vec (1 / 100))))
  have htri2 := norm_add_le
    (paperPendulumField y₀ (constSensorRecon u_vec 0))
    (paperPendulumField F_step (constSensorRecon u_vec (1 / 100)))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 100) / 2)] at htri1
  linarith [norm_nonneg y₀]

private lemma pow_seven_fifths_le_five {n : ℕ} (hn : n ≤ 4) :
    (7 / 5 : ℝ) ^ n * (1 / 2) + ((7 / 5 : ℝ) ^ n - 1) ≤ 5 := by
  have hmono : (7 / 5 : ℝ) ^ n ≤ (7 / 5 : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) hn
  linarith [show (7 / 5 : ℝ) ^ 4 * (1 / 2) + ((7 / 5 : ℝ) ^ 4 - 1) ≤ 5 by norm_num]

private lemma pow_six_fifths_le_five {n : ℕ} (hn : n ≤ 4) :
    (6 / 5 : ℝ) ^ n * (1 / 2) + ((6 / 5 : ℝ) ^ n - 1) ≤ 5 := by
  have hmono : (6 / 5 : ℝ) ^ n ≤ (6 / 5 : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) hn
  linarith [show (6 / 5 : ℝ) ^ 4 * (1 / 2) + ((6 / 5 : ℝ) ^ 4 - 1) ≤ 5 by norm_num]

private lemma rk2_rollout_norm_le_five_of_step {M : ℕ}
    {P : TimePartition M} (hP : ∀ k : Fin M, P.stepSize k = 1 / 100)
    {u_vec : Fin M → Fin 1 → ℝ} (hu : ∀ k : Fin M, |u_vec k 0| ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ 1 / 2)
    {F_net : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hnet : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5, ∀ k : Fin M,
      ‖localSolutionOp paperPendulumField constSensorRecon y (u_vec k) (1 / 100) -
        F_net y (u_vec k) (1 / 100)‖ ≤ 1 / 100)
    {i : Fin (M + 1)} (hi : i.val ≤ 4) :
    ‖rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀ i‖ ≤ 5 := by
  have hbound : ∀ (n : ℕ) (hn : n < M + 1), n ≤ 4 →
      ‖rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀
        ⟨n, hn⟩‖ ≤ (7 / 5) ^ n * (1 / 2) + ((7 / 5) ^ n - 1) := by
    intro n
    induction n with
    | zero =>
      intro hn _
      have h0 : (⟨0, hn⟩ : Fin (M + 1)) = 0 := rfl
      rw [h0, rk2DeepONetRolloutFromField_zero]
      simpa using hx₀
    | succ m ih =>
      intro hm hle
      have hm_lt : m < M := Nat.lt_of_succ_lt_succ hm
      let k : Fin M := ⟨m, hm_lt⟩
      have hk_cast : k.castSucc = ⟨m, Nat.lt_trans hm_lt (Nat.lt_succ_self M)⟩ := rfl
      have hk_succ : k.succ = ⟨m + 1, hm⟩ := rfl
      have hm_le : m ≤ 4 := Nat.le_of_succ_le hle
      have hprev := ih (Nat.lt_trans hm_lt (Nat.lt_succ_self M)) hm_le
      have hx_le5 :
          ‖rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀
            k.castSucc‖ ≤ 5 := by
        rw [hk_cast]
        exact hprev.trans (pow_seven_fifths_le_five hm_le)
      have hx_mem :
          rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀
            k.castSucc ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 := by
        simpa [mem_closedBall, dist_zero_right] using hx_le5
      have hstep :
          ‖rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀
            k.succ‖ ≤
            (7 / 5) *
              ‖rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀
                k.castSucc‖ + 2 / 5 := by
        rw [rk2DeepONetRolloutFromField_succ, hP k]
        exact rk2_paperPendulum_step_norm_le _ (u_vec k) (hu k) (hnet _ hx_mem k)
      rw [← hk_succ]
      rw [← hk_cast] at hprev
      calc ‖rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀ k.succ‖
          ≤ (7 / 5) *
              ‖rk2DeepONetRolloutFromField paperPendulumField constSensorRecon F_net P u_vec x₀
                k.castSucc‖ + 2 / 5 := hstep
        _ ≤ (7 / 5) * ((7 / 5 : ℝ) ^ m * (1 / 2) + ((7 / 5 : ℝ) ^ m - 1)) + 2 / 5 := by linarith
        _ = (7 / 5 : ℝ) ^ (m + 1) * (1 / 2) + ((7 / 5 : ℝ) ^ (m + 1) - 1) := by
              rw [pow_succ']; ring
  exact (hbound i.val i.isLt hi).trans (pow_seven_fifths_le_five hi)

private lemma approxRollout_norm_le_five_of_step {M : ℕ}
    {P : TimePartition M} (hP : ∀ k : Fin M, P.stepSize k = 1 / 100)
    {u_vec : Fin M → Fin 1 → ℝ} (hu : ∀ k : Fin M, |u_vec k 0| ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ 1 / 2)
    {i : Fin (M + 1)} (hi : i.val ≤ 4) :
    ‖approxRollout paperPendulumField constSensorRecon P u_vec x₀ i‖ ≤ 5 := by
  have hbound : ∀ (n : ℕ) (hn : n < M + 1), n ≤ 4 →
      ‖approxRollout paperPendulumField constSensorRecon P u_vec x₀ ⟨n, hn⟩‖ ≤
        (6 / 5) ^ n * (1 / 2) + ((6 / 5) ^ n - 1) := by
    intro n
    induction n with
    | zero =>
      intro hn _
      have h0 : (⟨0, hn⟩ : Fin (M + 1)) = 0 := rfl
      rw [h0, approxRollout_zero]
      simpa using hx₀
    | succ m ih =>
      intro hm hle
      have hm_lt : m < M := Nat.lt_of_succ_lt_succ hm
      let k : Fin M := ⟨m, hm_lt⟩
      have hk_cast : k.castSucc = ⟨m, Nat.lt_trans hm_lt (Nat.lt_succ_self M)⟩ := rfl
      have hk_succ : k.succ = ⟨m + 1, hm⟩ := rfl
      have hm_le : m ≤ 4 := Nat.le_of_succ_le hle
      have hprev := ih (Nat.lt_trans hm_lt (Nat.lt_succ_self M)) hm_le
      have hstep :
          ‖approxRollout paperPendulumField constSensorRecon P u_vec x₀ k.succ‖ ≤
            (6 / 5) * ‖approxRollout paperPendulumField constSensorRecon P u_vec x₀ k.castSucc‖ +
              1 / 5 := by
        rw [approxRollout_succ, hP k]
        exact norm_localSolutionOp_paperPendulum_step_le _ (u_vec k) (hu k)
      rw [← hk_succ]
      rw [← hk_cast] at hprev
      calc ‖approxRollout paperPendulumField constSensorRecon P u_vec x₀ k.succ‖
          ≤ (6 / 5) * ‖approxRollout paperPendulumField constSensorRecon P u_vec x₀ k.castSucc‖ +
              1 / 5 := hstep
        _ ≤ (6 / 5) * ((6 / 5 : ℝ) ^ m * (1 / 2) + ((6 / 5 : ℝ) ^ m - 1)) + 1 / 5 := by linarith
        _ = (6 / 5 : ℝ) ^ (m + 1) * (1 / 2) + ((6 / 5 : ℝ) ^ (m + 1) - 1) := by
              rw [pow_succ']; ring
  exact (hbound i.val i.isLt hi).trans (pow_six_fifths_le_five hi)

/-- **Multi-step intended-domain non-vacuity witness for the conditional RK-2 error bound**
(`norm_rk2DeepONetRolloutFromField_sub_localRollout_le`): on the nonlinear pendulum swing-up
control system (`m = 1`, `l = 1`, `I = 1/12`, `g = 981/100`, `b = 1/100`) over `M = 4` uniform
steps of size `h = 1 / 100` (`[0, 4 / 100]`) with initial state `x₀ = (1/2, 0)`, oscillatory
torque samples `u_vec k = sin (t_k / 2)`, piecewise-constant sensor reconstruction
`constSensorRecon`, `C₁ = 3149 / 200`, `C₂ = exp (C₁ / 100)`, `M₃ = 1100`, `C₄ = C₁`, and
`e_bar = 1 / 10`, there exists a concrete `Real.tanh` `TwoLayerNet 2 1 K` whose rollout stays
inside the compact approximation ball at every step and satisfies the repaired RK-2 error bound
at all `5` partition nodes. -/
theorem witness_rk_error_pendulum :
    let f := pendulumField 1 1 (1 / 12) (981 / 100) (1 / 100)
    let C₁ : ℝ := max (pendulumStateLipschitzConst 1 1 (1 / 12) (981 / 100) (1 / 100))
      (pendulumInputLipschitzConst 1 1 (1 / 12))
    let C₂ : ℝ := Real.exp (C₁ * (1 / 100))
    let P : TimePartition 4 := TimePartition.uniformPartition 0 (1 / 100) (by norm_num)
    let u_vec : Fin 4 → Fin 1 → ℝ := fun k _ ↦ pendulumOscInput (P.nodes k.castSucc)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    ∃ (K : ℕ) (net : TwoLayerNet 2 1 K),
      let F_net : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun y v _ ↦ net.eval Real.tanh y v
      (∀ k : Fin 4,
        let x_k := rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ k.castSucc
        ‖localSolutionOp f constSensorRecon x_k (u_vec k) (P.stepSize k) -
          F_net x_k (u_vec k) (P.stepSize k)‖ ≤ 1 / 10 - C₁ * P.maxStep ^ 2) ∧
      ∀ i : Fin 5,
        ‖rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ i -
            approxRollout f constSensorRecon P u_vec x₀ i‖ ≤
          hatC C₁ C₂ P.maxStep i.val * (1 / 10) := by
  dsimp only
  have hf_eq : pendulumField 1 1 (1 / 12) (981 / 100) (1 / 100) = paperPendulumField := rfl
  have hC₁_def : max (pendulumStateLipschitzConst 1 1 (1 / 12) (981 / 100) (1 / 100))
      (pendulumInputLipschitzConst 1 1 (1 / 12)) = paperPendulumLip := rfl
  rw [hf_eq, hC₁_def]
  set f := paperPendulumField
  set C₁ : ℝ := paperPendulumLip
  set C₂ : ℝ := Real.exp (C₁ * (1 / 100))
  set P : TimePartition 4 := TimePartition.uniformPartition 0 (1 / 100) (by norm_num)
  set u_vec : Fin 4 → Fin 1 → ℝ := fun k _ ↦ pendulumOscInput (P.nodes k.castSucc)
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hC₁_eq : C₁ = 3149 / 200 := paperPendulumLip_eq
  have hf : IsLipschitzControlField f C₁ := isLipschitzControlField_paperPendulum
  have hP_step : ∀ k : Fin 4, P.stepSize k = 1 / 100 :=
    TimePartition.uniformPartition_stepSize 0 (1 / 100) (by norm_num)
  have hmax : P.maxStep = 1 / 100 :=
    TimePartition.uniformPartition_maxStep (by omega) 0 (1 / 100) (by norm_num)
  have hu_bd : ∀ k : Fin 4, |u_vec k 0| ≤ 1 := fun k ↦
    Real.abs_sin_le_one (P.nodes k.castSucc / 2)
  have hmargin_gt : (1 / 100 : ℝ) < 1 / 10 - C₁ * P.maxStep ^ 2 := by
    rw [hmax, hC₁_eq]; norm_num
  have hS_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 ×ˢ range u_vec) :=
    (isCompact_closedBall 0 5).prod (finite_range u_vec).isCompact
  obtain ⟨K, net, hnet_S⟩ := exists_twoLayerNet_tanh_localSolutionOp_lt hf
    continuous_uncurry_constSensorRecon (by norm_num : (0 : ℝ) ≤ 1 / 100) hS_comp
    (e_bar := 1 / 100) (by norm_num)
  set F_net : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun y v _ ↦ net.eval Real.tanh y v
  have hx₀_le : ‖x₀‖ ≤ 1 / 2 := by
    have hsum := norm_le_sum_abs_fin2' x₀
    have hc0 : |x₀.ofLp 0| = 1 / 2 := by simp [x₀]
    have hc1 : |x₀.ofLp 1| = 0 := by simp [x₀]
    linarith
  have hnet_le : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5, ∀ k : Fin 4,
      ‖localSolutionOp f constSensorRecon y (u_vec k) (1 / 100) -
        F_net y (u_vec k) (1 / 100)‖ ≤ 1 / 100 :=
    fun y hy k ↦ (hnet_S (y, u_vec k) ⟨hy, ⟨k, rfl⟩⟩).le
  have hx_ball : ∀ i : Fin 5,
      rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ i ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 := fun i ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact rk2_rollout_norm_le_five_of_step hP_step hu_bd hx₀_le hnet_le (by omega)
  have htilde_ball : ∀ i : Fin 5,
      ‖approxRollout f constSensorRecon P u_vec x₀ i‖ ≤ 5 := fun i ↦
    approxRollout_norm_le_five_of_step hP_step hu_bd hx₀_le (by omega)
  have hnet_cond : ∀ k : Fin 4,
      let x_k := rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ k.castSucc
      ‖localSolutionOp f constSensorRecon x_k (u_vec k) (P.stepSize k) -
        F_net x_k (u_vec k) (P.stepSize k)‖ ≤ 1 / 10 - C₁ * P.maxStep ^ 2 := by
    intro k
    dsimp only
    rw [hP_step k]
    exact ((hnet_S (_, u_vec k) ⟨hx_ball k.castSucc, ⟨k, rfl⟩⟩).trans hmargin_gt).le
  refine ⟨K, net, hnet_cond, fun i ↦ ?_⟩
  have hM₃_le : (1100 : ℝ) ≤ 6 * C₁ * C₁ := by rw [hC₁_eq]; norm_num
  refine norm_rk2DeepONetRolloutFromField_sub_localRollout_le
    hf (Real.exp_pos _).le hf.pos.le hM₃_le constSensorRecon F_net P u_vec x₀
    (fun _ ↦ continuousOn_const) ?_ ?_ ?_ hnet_cond i
  · intro k
    rw [hP_step k]
    exact paperPendulum_integrand_contDiffOn _ (u_vec k)
  · intro k s hs
    rw [hP_step k] at hs ⊢
    exact paperPendulum_integrand_iteratedDerivWithin_le (htilde_ball k.castSucc)
      (u_vec k) (hu_bd k) hs
  · intro k y₁ y₂
    rw [hP_step k]
    exact norm_localSolutionOp_sub_le_of_nonneg hf (by norm_num) continuousOn_const y₁ y₂

/-- **Multi-step intended-domain joint non-vacuity witness for the total RK-2 error theorem**
(`norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le`): on the nonlinear pendulum swing-up
control system (`m = 1`, `l = 1`, `I = 1/12`, `g = 981/100`, `b = 1/100`) with oscillatory torque
`pendulumOscInput` (`sin (t / 2)`), `M = 4` uniform steps of size `h = 1 / 100` (`[0, 4 / 100]`),
piecewise-constant sensor reconstruction `constSensorRecon`, `C₁ = 3149 / 200`,
`C₂ = exp (C₁ / 100)`, `κ = 3 / 200`, `M₃ = 1100`, and `C₄ = C₁`, every hypothesis holds
simultaneously (`0 < ē - C₄ * h ^ 2` and `M₃ ≤ 6 * C₁ * C₄`) and there exists a concrete
`Real.tanh` `TwoLayerNet 2 1 K` satisfying the total trajectory error bound at every partition
node. -/
theorem witness_rk_theorem32_pendulum :
    let f := pendulumField 1 1 (1 / 12) (981 / 100) (1 / 100)
    let C₁ : ℝ := max (pendulumStateLipschitzConst 1 1 (1 / 12) (981 / 100) (1 / 100))
      (pendulumInputLipschitzConst 1 1 (1 / 12))
    let C₂ : ℝ := Real.exp (C₁ * (1 / 100))
    let P : TimePartition 4 := TimePartition.uniformPartition 0 (1 / 100) (by norm_num)
    let u_vec : Fin 4 → Fin 1 → ℝ := fun k _ ↦ pendulumOscInput (P.nodes k.castSucc)
    let κ : Fin 4 → ℝ := fun _ ↦ 3 / 200
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    (0 < maxLocalInputError C₁ P κ - C₁ * P.maxStep ^ 2) ∧
    ∃ (K : ℕ) (net : TwoLayerNet 2 1 K),
      let F_net : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun y v _ ↦ net.eval Real.tanh y v
      (∀ k : Fin 4,
        let x_k := rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ k.castSucc
        ‖localSolutionOp f constSensorRecon x_k (u_vec k) (P.stepSize k) -
          F_net x_k (u_vec k) (P.stepSize k)‖ ≤
            maxLocalInputError C₁ P κ - C₁ * P.maxStep ^ 2) ∧
      ∀ i : Fin 5,
        ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ pendulumOscInput (P.nodes i) -
            rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ i‖ ≤
          tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
            hatC C₁ C₂ P.maxStep i.val * maxLocalInputError C₁ P κ := by
  dsimp only
  have hf_eq : pendulumField 1 1 (1 / 12) (981 / 100) (1 / 100) = paperPendulumField := rfl
  have hC₁_def : max (pendulumStateLipschitzConst 1 1 (1 / 12) (981 / 100) (1 / 100))
      (pendulumInputLipschitzConst 1 1 (1 / 12)) = paperPendulumLip := rfl
  rw [hf_eq, hC₁_def]
  set f := paperPendulumField
  set C₁ : ℝ := paperPendulumLip
  set C₂ : ℝ := Real.exp (C₁ * (1 / 100))
  set P : TimePartition 4 := TimePartition.uniformPartition 0 (1 / 100) (by norm_num)
  set u_vec : Fin 4 → Fin 1 → ℝ := fun k _ ↦ pendulumOscInput (P.nodes k.castSucc)
  set κ : Fin 4 → ℝ := fun _ ↦ 3 / 200
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hC₁_eq : C₁ = 3149 / 200 := paperPendulumLip_eq
  have hf : IsLipschitzControlField f C₁ := isLipschitzControlField_paperPendulum
  have hP_step : ∀ k : Fin 4, P.stepSize k = 1 / 100 :=
    TimePartition.uniformPartition_stepSize 0 (1 / 100) (by norm_num)
  have hmax : P.maxStep = 1 / 100 :=
    TimePartition.uniformPartition_maxStep (by omega) 0 (1 / 100) (by norm_num)
  have he_gt : (3 / 20000 : ℝ) * C₁ < maxLocalInputError C₁ P κ := by
    have hk0 : localInputErrorTerm C₁ (P.stepSize 0) (κ 0) ≤ maxLocalInputError C₁ P κ :=
      localInputErrorTerm_le_maxLocalInputError C₁ P κ 0
    rw [localInputErrorTerm_def, hP_step 0] at hk0
    have hexp : (1 : ℝ) < Real.exp (C₁ * (1 / 100)) :=
      Real.one_lt_exp_iff.mpr (mul_pos hf.pos (by norm_num))
    calc (3 / 20000 : ℝ) * C₁ = C₁ * (1 / 100) * (3 / 200) * 1 := by ring
      _ < C₁ * (1 / 100) * (3 / 200) * Real.exp (C₁ * (1 / 100)) :=
          mul_lt_mul_of_pos_left hexp (mul_pos (mul_pos hf.pos (by norm_num)) (by norm_num))
      _ ≤ maxLocalInputError C₁ P κ := hk0
  have hmargin : 0 < maxLocalInputError C₁ P κ - C₁ * P.maxStep ^ 2 := by
    rw [hmax]
    linarith [hC₁_eq]
  have hmargin_gt : C₁ / 20000 < maxLocalInputError C₁ P κ - C₁ * P.maxStep ^ 2 := by
    rw [hmax]
    linarith [hC₁_eq]
  have hε_pos : (0 : ℝ) < min (1 / 100) (C₁ / 20000) := by
    rw [hC₁_eq]; norm_num
  have hu_bd : ∀ k : Fin 4, |u_vec k 0| ≤ 1 := fun k ↦
    Real.abs_sin_le_one (P.nodes k.castSucc / 2)
  have hS_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 ×ˢ range u_vec) :=
    (isCompact_closedBall 0 5).prod (finite_range u_vec).isCompact
  obtain ⟨K, net, hnet_S⟩ := exists_twoLayerNet_tanh_localSolutionOp_lt hf
    continuous_uncurry_constSensorRecon (by norm_num : (0 : ℝ) ≤ 1 / 100) hS_comp
    (e_bar := min (1 / 100) (C₁ / 20000)) hε_pos
  set F_net : EuclideanSpace ℝ (Fin 2) → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun y v _ ↦ net.eval Real.tanh y v
  have hx₀_le : ‖x₀‖ ≤ 1 / 2 := by
    have hsum := norm_le_sum_abs_fin2' x₀
    have hc0 : |x₀.ofLp 0| = 1 / 2 := by simp [x₀]
    have hc1 : |x₀.ofLp 1| = 0 := by simp [x₀]
    linarith
  have hnet_le : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5, ∀ k : Fin 4,
      ‖localSolutionOp f constSensorRecon y (u_vec k) (1 / 100) -
        F_net y (u_vec k) (1 / 100)‖ ≤ 1 / 100 :=
    fun y hy k ↦ ((hnet_S (y, u_vec k) ⟨hy, ⟨k, rfl⟩⟩).trans_le (min_le_left _ _)).le
  have hx_ball : ∀ i : Fin 5,
      rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ i ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 5 := fun i ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact rk2_rollout_norm_le_five_of_step hP_step hu_bd hx₀_le hnet_le (by omega)
  have htilde_ball : ∀ i : Fin 5,
      ‖approxRollout f constSensorRecon P u_vec x₀ i‖ ≤ 5 := fun i ↦
    approxRollout_norm_le_five_of_step hP_step hu_bd hx₀_le (by omega)
  have hnet_cond : ∀ k : Fin 4,
      let x_k := rk2DeepONetRolloutFromField f constSensorRecon F_net P u_vec x₀ k.castSucc
      ‖localSolutionOp f constSensorRecon x_k (u_vec k) (P.stepSize k) -
        F_net x_k (u_vec k) (P.stepSize k)‖ ≤
          maxLocalInputError C₁ P κ - C₁ * P.maxStep ^ 2 := by
    intro k
    dsimp only
    rw [hP_step k]
    exact (((hnet_S (_, u_vec k) ⟨hx_ball k.castSucc, ⟨k, rfl⟩⟩).trans_le
      (min_le_right _ _)).trans hmargin_gt).le
  refine ⟨hmargin, K, net, hnet_cond, fun i ↦ ?_⟩
  have hM₃_le : (1100 : ℝ) ≤ 6 * C₁ * C₁ := by rw [hC₁_eq]; norm_num
  have hκ : ∀ k : Fin 4, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖pendulumOscInput s - constSensorRecon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k := by
    intro k s hs
    rw [Real.norm_eq_abs]
    have hstep : P.nodes k.succ - P.nodes k.castSucc = 1 / 100 := by
      rw [← P.stepSize_def]; exact hP_step k
    have hsin : |pendulumOscInput s - constSensorRecon (u_vec k) (s - P.nodes k.castSucc)| ≤
        |s / 2 - P.nodes k.castSucc / 2| := Real.abs_sin_sub_sin_le _ _
    have hlin : |s / 2 - P.nodes k.castSucc / 2| ≤ 3 / 200 := by
      rw [show s / 2 - P.nodes k.castSucc / 2 = (s - P.nodes k.castSucc) / 2 by ring,
        abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, hstep]
    exact hsin.trans hlin
  refine norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le
    hf (Real.exp_pos _).le hf.pos.le hM₃_le P x₀
    contDiff_pendulumOscInput.continuous.continuousOn
    (fun _ ↦ continuousOn_const) hκ ?_ ?_ ?_ hnet_cond i
  · intro k
    rw [hP_step k]
    exact paperPendulum_integrand_contDiffOn _ (u_vec k)
  · intro k s hs
    rw [hP_step k] at hs ⊢
    exact paperPendulum_integrand_iteratedDerivWithin_le (htilde_ball k.castSucc)
      (u_vec k) (hu_bd k) hs
  · intro k y₁ y₂
    rw [hP_step k]
    exact norm_localSolutionOp_sub_le_of_nonneg hf (by norm_num) continuousOn_const y₁ y₂

end PendulumRK2Witnesses

end Papers.arxiv_2206_06536
