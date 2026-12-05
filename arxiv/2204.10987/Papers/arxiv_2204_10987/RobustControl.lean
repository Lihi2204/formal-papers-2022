module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Krolicki, Sarang Sutavani, and Umesh Vaidya, "Koopman-based Policy Iteration for Robust
Optimal Control", arXiv:2204.10987 (v1), https://arxiv.org/abs/2204.10987v1. Original paper
copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2204_10987.KoopmanHJI

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Saddle-Point Verification, $H_\infty$ Attenuation, HJBE Limit, and KPI Recovery

Completion-of-squares verification, finite- and infinite-horizon $H_\infty$ disturbance
attenuation, saddle-point sufficiency, feedback Nash equilibrium and minimax/maximin game-value
equality, the Hamilton–Jacobi–Bellman equation (HJBE) as the $\gamma \to +\infty$ limit of the
HJIE, Galerkin recovery of the HJIE from Koopman Policy Iteration (KPI) stationary points and
EDMD data, and concrete differential-game witnesses in Krolicki, Sutavani, and Vaidya,
*Koopman-based Policy Iteration for Robust Optimal Control* (`arXiv:2204.10987v1`).

## Main declarations

- `Papers.arxiv_2204_10987.finiteHorizon_cost_eq_completion_of_squares`,
  `Papers.arxiv_2204_10987.hInfty_dissipation_bound`,
  `Papers.arxiv_2204_10987.hInfty_l2_gain_bound_zero`,
  `Papers.arxiv_2204_10987.hInfty_l2_gain_bound_Ioi_zero`: finite-horizon completion-of-squares
  identity, $H_\infty$ dissipation inequality, and finite- and infinite-horizon $L^2$-gain bounds.
- `Papers.arxiv_2204_10987.gamePerformanceIndex_saddlePoint_of_isKoopmanHJISol`,
  `Papers.arxiv_2204_10987.isSaddlePointOn_and_isNashEquilibriumOn_feedback_of_isKoopmanHJISol`,
  `Papers.arxiv_2204_10987.maximinValue_and_minimaxValue_feedback_of_isKoopmanHJISol`:
  infinite-horizon saddle-point verification, feedback Nash equilibrium, and minimax/maximin
  equality `maximinValue = minimaxValue = V x₀`.
- `Papers.arxiv_2204_10987.classicalHJBResidual`,
  `Papers.arxiv_2204_10987.IsClassicalHJBSol`, `Papers.arxiv_2204_10987.IsKoopmanHJBSol`,
  `Papers.arxiv_2204_10987.isKoopmanHJBSol_and_zero_iff_isClassicalHJBSol`,
  `Papers.arxiv_2204_10987.optimalControl_verification_of_isKoopmanHJBSol`,
  `Papers.arxiv_2204_10987.tendsto_classicalHJIResidual_atTop`,
  `Papers.arxiv_2204_10987.tendsto_optimalAdversaryLaw_atTop`: classical and Koopman HJBE,
  optimal control verification, and the $\gamma \to +\infty$ infinite-attenuation limit.
- `Papers.arxiv_2204_10987.IsKPIStationaryPoint`,
  `Papers.arxiv_2204_10987.isKoopmanPolicyEvalSol_basisApprox_of_kpiLinearStep`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_basisApprox_of_isKPIStationaryPoint`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_basisApprox_of_isKPIStationaryPoint`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_basisApprox_of_edmd_kpi`: exact Galerkin recovery
  of the Koopman and classical HJIE from KPI stationary points and EDMD snapshots.
- `Papers.arxiv_2204_10987.quadratic_game_witness`,
  `Papers.arxiv_2204_10987.not_uniformContinuousOn_closedLoop_of_feedback_saddle`: concrete
  Hurwitz-stable quadratic differential-game witness and sharpness counterexample for closed-loop
  trajectory uniform continuity.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2204.10987v1`):
- Section III, `\eqref{perf_cost}`, `\eqref{HJI_orig}`, Theorem 1, and the
  $H_\infty$ / Nash saddle-point discussion (lines 193, 202--229, 246--276):
  `Papers.arxiv_2204_10987.finiteHorizon_cost_eq_completion_of_squares`,
  `Papers.arxiv_2204_10987.hInfty_dissipation_bound`,
  `Papers.arxiv_2204_10987.hInfty_l2_gain_bound_zero`,
  `Papers.arxiv_2204_10987.hInfty_l2_gain_bound_Ioi_zero`,
  `Papers.arxiv_2204_10987.gamePerformanceIndex_saddlePoint_of_isKoopmanHJISol`,
  `Papers.arxiv_2204_10987.isSaddlePointOn_and_isNashEquilibriumOn_feedback_of_isKoopmanHJISol`,
  `Papers.arxiv_2204_10987.maximinValue_and_minimaxValue_feedback_of_isKoopmanHJISol`.
- Section III, HJBE and $\gamma \to \infty$ remark (line 279):
  `Papers.arxiv_2204_10987.classicalHJBResidual`,
  `Papers.arxiv_2204_10987.IsClassicalHJBSol`, `Papers.arxiv_2204_10987.IsKoopmanHJBSol`,
  `Papers.arxiv_2204_10987.isKoopmanHJBSol_iff_isKoopmanHJISol_zero`,
  `Papers.arxiv_2204_10987.isKoopmanHJBSol_iff_forall_classicalHJBResidual_eq_zero`,
  `Papers.arxiv_2204_10987.isKoopmanHJBSol_and_zero_iff_isClassicalHJBSol`,
  `Papers.arxiv_2204_10987.optimalControl_verification_of_isKoopmanHJBSol`,
  `Papers.arxiv_2204_10987.tendsto_classicalHJIResidual_atTop`,
  `Papers.arxiv_2204_10987.tendsto_optimalAdversaryLaw_atTop`.
- Section IV.A, `\eqref{ls_cost}`, `\eqref{ls_cost_sol}`, `\eqref{aa1}`, and the KPI policy
  updates (lines 284--319): `Papers.arxiv_2204_10987.IsKPIStationaryPoint`,
  `Papers.arxiv_2204_10987.isKoopmanPolicyEvalSol_basisApprox_of_kpiLinearStep`,
  `Papers.arxiv_2204_10987.isKoopmanHJISol_basisApprox_of_isKPIStationaryPoint`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_basisApprox_of_isKPIStationaryPoint`,
  `Papers.arxiv_2204_10987.isClassicalHJISol_basisApprox_of_edmd_kpi`.

## Formalization Notes

In Section III (`arXiv:2204.10987v1`, line 269), the Barbalat lemma proof step asserts that
forward closed-loop trajectories are uniformly continuous in time on $[0, \infty)$ under the
standing $C^1$ equilibrium dynamics assumption alone;
`Papers.arxiv_2204_10987.not_uniformContinuousOn_closedLoop_of_feedback_saddle` exhibits an
explicit $C^\infty$ equilibrium differential game satisfying every standing hypothesis and global
saddle-point inequality whose closed-loop orbit $t \mapsto e^t$ fails uniform continuity on
$[0, \infty)$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2204_10987

/-! ### 1. Completion of squares, $H_\infty$ dissipation, and saddle-point verification -/

section VerificationAndAttenuation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Finite-horizon completion-of-squares identity.** Along any control-affine trajectory `(x, u,
w)` on `[0, T]` (`T ≥ 0`) where a Koopman HJIE solution `V` (`r ≠ 0`, `γ ≠ 0`) is differentiable and
both `gameStageCost` and `t ↦ d/dt V(x(t))` are interval-integrable,
`∫₀ᵀ gameStageCost = V(x₀) - V(x(T)) + ∫₀ᵀ (r (u - k*)^2 - γ^2 (w - l*)^2) dt`. -/
theorem finiteHorizon_cost_eq_completion_of_squares
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} {x₀ : E} {u w : ℝ → ℝ} {x : ℝ → E} {T : ℝ}
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hT : 0 ≤ T) (hsol : IsKoopmanHJISol f g h q r γ V)
    (hx : IsControlAffineTrajectory f g h x₀ u w x)
    (hV_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ V (x t))
    (hint_cost : IntervalIntegrable (fun t ↦ gameStageCost q r γ (x t) (u t) (w t)) volume 0 T)
    (hint_gen : IntervalIntegrable
      (fun t ↦ koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t)) volume 0 T) :
    ∫ t in (0 : ℝ)..T, gameStageCost q r γ (x t) (u t) (w t) =
      V x₀ - V (x T) + ∫ t in (0 : ℝ)..T,
        (r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
          γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) := by
  have hres0 := (isKoopmanHJISol_iff_forall_classicalHJIResidual_eq_zero hr hγ).mp hsol
  have hV_cont : ContinuousOn (fun t ↦ V (x t)) (Icc (0 : ℝ) T) := fun t ht ↦
    (hV_diff t ht).continuousAt.comp_continuousWithinAt
      ((hx.continuousOn.mono Icc_subset_Ici_self) t ht)
  have hV_rderiv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivWithinAt (fun τ ↦ V (x τ))
      (koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t)) (Ioi t) t :=
    fun t ht ↦ (hasDerivWithinAt_comp_of_hasDerivWithinAt
      (f := fun y ↦ controlAffineField f g h y (u t) (w t))
      (hx.hasDerivWithinAt ht.1.le) (hV_diff t ⟨ht.1.le, ht.2.le⟩)).mono Ioi_subset_Ici_self
  have hftc : ∫ t in (0 : ℝ)..T,
      koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t) = V (x T) - V x₀ := by
    rw [← hx.init]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hV_cont hV_rderiv hint_gen
  have hpt : ∀ t : ℝ, r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
      γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2 = gameStageCost q r γ (x t) (u t) (w t) +
      koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t) := fun t ↦ by
    have hcomp := isaacsHamiltonian_eq_completion_of_squares hr hγ f g h q V (x t) (u t) (w t)
    rw [hres0 (x t), zero_add, isaacsHamiltonian_apply] at hcomp; exact hcomp.symm
  have hint_sum : ∫ t in (0 : ℝ)..T, (r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
      γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) =
      (∫ t in (0 : ℝ)..T, gameStageCost q r γ (x t) (u t) (w t)) +
        ∫ t in (0 : ℝ)..T, koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t) := by
    simp_rw [hpt]; exact intervalIntegral.integral_add hint_cost hint_gen
  linarith [hftc, hint_sum]

/-- **$H_\infty$ finite-horizon dissipation inequality.** Under
`u t = optimalControlLaw r g V (x t)` and `V ≥ 0` (`0 < r`, `0 < γ`),
`∫₀ᵀ (q(x(t)) + r u(t)^2) dt ≤ V(x₀) + γ^2 ∫₀ᵀ w(t)^2 dt` for all `T ≥ 0`. -/
theorem hInfty_dissipation_bound
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} {x₀ : E} {u w : ℝ → ℝ} {x : ℝ → E} {T : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hsol : IsKoopmanHJISol f g h q r γ V) (hV_nonneg : ∀ y : E, 0 ≤ V y)
    (hx : IsControlAffineTrajectory f g h x₀ u w x)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = optimalControlLaw r g V (x t))
    (hV_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ V (x t))
    (hint_qu : IntervalIntegrable (fun t ↦ q (x t) + r * (u t) ^ 2) volume 0 T)
    (hint_w : IntervalIntegrable (fun t ↦ (w t) ^ 2) volume 0 T)
    (hint_gen : IntervalIntegrable
      (fun t ↦ koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t)) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (q (x t) + r * (u t) ^ 2) ≤
      V x₀ + γ ^ 2 * ∫ t in (0 : ℝ)..T, (w t) ^ 2 := by
  have hint_cost :
      IntervalIntegrable (fun t ↦ gameStageCost q r γ (x t) (u t) (w t)) volume 0 T := by
    simpa only [gameStageCost_apply] using hint_qu.sub (hint_w.const_mul (γ ^ 2))
  have hfin := finiteHorizon_cost_eq_completion_of_squares hr.ne' hγ.ne' hT hsol hx hV_diff
    hint_cost hint_gen
  have hsplit_lhs : ∫ t in (0 : ℝ)..T, gameStageCost q r γ (x t) (u t) (w t) =
      (∫ t in (0 : ℝ)..T, (q (x t) + r * (u t) ^ 2)) - γ ^ 2 * ∫ t in (0 : ℝ)..T, (w t) ^ 2 := by
    rw [funext fun t ↦ gameStageCost_apply q r γ (x t) (u t) (w t),
      intervalIntegral.integral_sub hint_qu (hint_w.const_mul (γ ^ 2)),
      intervalIntegral.integral_const_mul]
  have hnonpos_rhs : ∫ t in (0 : ℝ)..T, (r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
      γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
    rw [hu t ⟨ht.1.le, ht.2⟩, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub,
      neg_nonpos]
    exact mul_nonneg (sq_nonneg γ) (sq_nonneg _)
  linarith [hfin, hsplit_lhs, hnonpos_rhs, hV_nonneg (x T)]

/-- **Finite-horizon zero-initial-state $H_\infty$ $L^2$-gain bound.** For `V ≥ 0` solving
`IsClassicalHJISol` and `x₀ = 0`, `∫₀ᵀ (q(x(t)) + r u(t)^2) dt ≤ γ^2 ∫₀ᵀ w(t)^2 dt` for all
`T ≥ 0`. -/
theorem hInfty_l2_gain_bound_zero
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} {u w : ℝ → ℝ} {x : ℝ → E} {T : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hT : 0 ≤ T)
    (hsol : IsClassicalHJISol f g h q r γ V) (hV_nonneg : ∀ y : E, 0 ≤ V y)
    (hx : IsControlAffineTrajectory f g h 0 u w x)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = optimalControlLaw r g V (x t))
    (hV_diff : ∀ t ∈ Icc (0 : ℝ) T, DifferentiableAt ℝ V (x t))
    (hint_qu : IntervalIntegrable (fun t ↦ q (x t) + r * (u t) ^ 2) volume 0 T)
    (hint_w : IntervalIntegrable (fun t ↦ (w t) ^ 2) volume 0 T)
    (hint_gen : IntervalIntegrable
      (fun t ↦ koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t)) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (q (x t) + r * (u t) ^ 2) ≤ γ ^ 2 * ∫ t in (0 : ℝ)..T, (w t) ^ 2 := by
  have hk_sol := ((isKoopmanHJISol_and_zero_iff_isClassicalHJISol hr.ne' hγ.ne').mpr hsol).1
  have hb := hInfty_dissipation_bound hr hγ hT hk_sol hV_nonneg hx hu hV_diff hint_qu hint_w
    hint_gen
  rwa [(isClassicalHJISol_iff.mp hsol).1, zero_add] at hb

/-- **Infinite-horizon zero-initial-state $H_\infty$ $L^2$-gain bound.** For `V ≥ 0` solving
`IsClassicalHJISol` (`0 < r`, `0 < γ`) and `x₀ = 0`, if `q(x(t)) + r u(t)^2` and `w(t)^2` are
integrable on `(0, ∞)` and `t ↦ d/dt V(x(t))` is interval-integrable on every `[0, T]` (`T ≥ 0`),
then `∫_{(0, ∞)} (q(x(t)) + r u(t)^2) dt ≤ γ^2 ∫_{(0, ∞)} w(t)^2 dt`. -/
theorem hInfty_l2_gain_bound_Ioi_zero
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} {u w : ℝ → ℝ} {x : ℝ → E}
    (hr : 0 < r) (hγ : 0 < γ)
    (hsol : IsClassicalHJISol f g h q r γ V) (hV_nonneg : ∀ y : E, 0 ≤ V y)
    (hx : IsControlAffineTrajectory f g h 0 u w x)
    (hu : ∀ t ≥ (0 : ℝ), u t = optimalControlLaw r g V (x t))
    (hV_diff : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ V (x t))
    (hint_qu : IntegrableOn (fun t ↦ q (x t) + r * (u t) ^ 2) (Ioi (0 : ℝ)) volume)
    (hint_w : IntegrableOn (fun t ↦ (w t) ^ 2) (Ioi (0 : ℝ)) volume)
    (hint_gen : ∀ T ≥ (0 : ℝ), IntervalIntegrable
      (fun t ↦ koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t)) volume 0 T) :
    ∫ t in Ioi (0 : ℝ), (q (x t) + r * (u t) ^ 2) ≤
      γ ^ 2 * ∫ t in Ioi (0 : ℝ), (w t) ^ 2 := by
  have hlim_lhs := intervalIntegral_tendsto_integral_Ioi 0 hint_qu tendsto_id
  have hlim_rhs := (intervalIntegral_tendsto_integral_Ioi 0 hint_w tendsto_id).const_mul (γ ^ 2)
  have hev : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (q (x t) + r * (u t) ^ 2)) ≤ᶠ[atTop]
      fun T : ℝ ↦ γ ^ 2 * ∫ t in (0 : ℝ)..T, (w t) ^ 2 := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
    exact hInfty_l2_gain_bound_zero hr hγ hT hsol hV_nonneg hx
      (fun t ht ↦ hu t ht.1) (fun t ht ↦ hV_diff t ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hint_qu.mono_set Ioc_subset_Ioi_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hint_w.mono_set Ioc_subset_Ioi_self))
      (hint_gen T hT)
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev

private lemma infiniteHorizon_cost_eq_completion_of_squares
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} {x₀ : E} {u w : ℝ → ℝ} {x : ℝ → E}
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hsol : IsKoopmanHJISol f g h q r γ V)
    (hx : IsControlAffineTrajectory f g h x₀ u w x)
    (hV_diff : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ V (x t))
    (hint_cost : IntegrableOn (fun t ↦ gameStageCost q r γ (x t) (u t) (w t)) (Ioi (0 : ℝ)) volume)
    (hint_sq : IntegrableOn
      (fun t ↦ r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
        γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) (Ioi (0 : ℝ)) volume)
    (hlim : Tendsto (fun T ↦ V (x T)) atTop (𝓝 0)) :
    gamePerformanceIndex q r γ x u w = V x₀ + ∫ t in Ioi (0 : ℝ),
      (r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
        γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) := by
  have hres0 := (isKoopmanHJISol_iff_forall_classicalHJIResidual_eq_zero hr hγ).mp hsol
  have hgen_eq : ∀ t : ℝ, koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t) =
      (r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
        γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) -
        gameStageCost q r γ (x t) (u t) (w t) := fun t ↦ by
    have hcomp := isaacsHamiltonian_eq_completion_of_squares hr hγ f g h q V (x t) (u t) (w t)
    rw [hres0 (x t), zero_add, isaacsHamiltonian_apply] at hcomp; linarith
  have hint_gen_Ioi : IntegrableOn
      (fun t ↦ koopmanGen (fun y ↦ controlAffineField f g h y (u t) (w t)) V (x t))
      (Ioi (0 : ℝ)) volume := by rw [funext hgen_eq]; exact hint_sq.sub hint_cost
  have hlim_lhs := intervalIntegral_tendsto_integral_Ioi 0 hint_cost tendsto_id
  have hlim_rhs := (tendsto_const_nhds (x := V x₀) |>.sub hlim).add
    (intervalIntegral_tendsto_integral_Ioi 0 hint_sq tendsto_id)
  have hev : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, gameStageCost q r γ (x t) (u t) (w t)) =ᶠ[atTop]
      fun T : ℝ ↦ (V x₀ - V (x T)) + ∫ t in (0 : ℝ)..T,
        (r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
          γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with T hT
    exact finiteHorizon_cost_eq_completion_of_squares hr hγ hT hsol hx (fun t ht ↦ hV_diff t ht.1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hint_cost.mono_set Ioc_subset_Ioi_self))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hint_gen_Ioi.mono_set Ioc_subset_Ioi_self))
  simpa only [sub_zero, gamePerformanceIndex_def] using
    tendsto_nhds_unique_of_eventuallyEq hlim_lhs hlim_rhs hev

/-- **Infinite-horizon saddle-point verification theorem (Sufficiency).** If `V` solves
`IsKoopmanHJISol f g h q r γ V` (`0 < r`, `0 < γ`) and is globally differentiable, then
`(optimalControlLaw r g V, optimalAdversaryLaw γ h V)` achieves `gamePerformanceIndex = V x₀` and
satisfies the two-sided saddle-point inequalities over all trajectories with `V(x(T)) → 0`. -/
theorem gamePerformanceIndex_saddlePoint_of_isKoopmanHJISol
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hsol : IsKoopmanHJISol f g h q r γ V) (hV : Differentiable ℝ V) (x₀ : E) :
    (∀ x : ℝ → E,
      IsControlAffineTrajectory f g h x₀
        (fun t ↦ optimalControlLaw r g V (x t)) (fun t ↦ optimalAdversaryLaw γ h V (x t)) x →
      IntegrableOn (fun t ↦ gameStageCost q r γ (x t)
        (optimalControlLaw r g V (x t)) (optimalAdversaryLaw γ h V (x t))) (Ioi (0 : ℝ)) volume →
      Tendsto (fun T ↦ V (x T)) atTop (𝓝 0) →
      gamePerformanceIndex q r γ x
        (fun t ↦ optimalControlLaw r g V (x t)) (fun t ↦ optimalAdversaryLaw γ h V (x t)) = V x₀) ∧
    (∀ (x : ℝ → E) (u : ℝ → ℝ),
      IsControlAffineTrajectory f g h x₀ u (fun t ↦ optimalAdversaryLaw γ h V (x t)) x →
      IntegrableOn (fun t ↦ gameStageCost q r γ (x t) (u t) (optimalAdversaryLaw γ h V (x t)))
        (Ioi (0 : ℝ)) volume →
      IntegrableOn (fun t ↦ (u t - optimalControlLaw r g V (x t)) ^ 2) (Ioi (0 : ℝ)) volume →
      Tendsto (fun T ↦ V (x T)) atTop (𝓝 0) →
      V x₀ ≤ gamePerformanceIndex q r γ x u (fun t ↦ optimalAdversaryLaw γ h V (x t))) ∧
    (∀ (x : ℝ → E) (w : ℝ → ℝ),
      IsControlAffineTrajectory f g h x₀ (fun t ↦ optimalControlLaw r g V (x t)) w x →
      IntegrableOn (fun t ↦ gameStageCost q r γ (x t) (optimalControlLaw r g V (x t)) (w t))
        (Ioi (0 : ℝ)) volume →
      IntegrableOn (fun t ↦ (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) (Ioi (0 : ℝ)) volume →
      Tendsto (fun T ↦ V (x T)) atTop (𝓝 0) →
      gamePerformanceIndex q r γ x (fun t ↦ optimalControlLaw r g V (x t)) w ≤ V x₀) := by
  refine ⟨fun x hx hint_cost hlim ↦ ?_, fun x u hx hint_cost hint_u hlim ↦ ?_,
    fun x w hx hint_cost hint_w hlim ↦ ?_⟩
  · have hsq0 : (fun t : ℝ ↦
        r * (optimalControlLaw r g V (x t) - optimalControlLaw r g V (x t)) ^ 2 -
          γ ^ 2 * (optimalAdversaryLaw γ h V (x t) - optimalAdversaryLaw γ h V (x t)) ^ 2) = 0 := by
      ext t; simp
    have heq := infiniteHorizon_cost_eq_completion_of_squares hr.ne' hγ.ne' hsol hx
      (fun t _ ↦ hV (x t)) hint_cost (by rw [hsq0]; exact integrableOn_zero) hlim
    rw [hsq0] at heq; simpa using heq
  · have hsq_eq : (fun t : ℝ ↦ r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
        γ ^ 2 * (optimalAdversaryLaw γ h V (x t) - optimalAdversaryLaw γ h V (x t)) ^ 2) =
        fun t ↦ r * (u t - optimalControlLaw r g V (x t)) ^ 2 := by ext t; simp
    have heq := infiniteHorizon_cost_eq_completion_of_squares hr.ne' hγ.ne' hsol hx
      (fun t _ ↦ hV (x t)) hint_cost (by rw [hsq_eq]; exact hint_u.const_mul r) hlim
    have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), (r * (u t - optimalControlLaw r g V (x t)) ^ 2 -
        γ ^ 2 * (optimalAdversaryLaw γ h V (x t) - optimalAdversaryLaw γ h V (x t)) ^ 2) := by
      rw [hsq_eq]
      exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ mul_nonneg hr.le (sq_nonneg _)
    linarith [heq, hnn]
  · have hsq_eq : (fun t : ℝ ↦
        r * (optimalControlLaw r g V (x t) - optimalControlLaw r g V (x t)) ^ 2 -
          γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) =
        fun t ↦ -(γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) := by ext t; simp
    have heq := infiniteHorizon_cost_eq_completion_of_squares hr.ne' hγ.ne' hsol hx
      (fun t _ ↦ hV (x t)) hint_cost (by rw [hsq_eq]; exact (hint_w.const_mul (γ ^ 2)).neg) hlim
    have hnp : ∫ t in Ioi (0 : ℝ),
        (r * (optimalControlLaw r g V (x t) - optimalControlLaw r g V (x t)) ^ 2 -
          γ ^ 2 * (w t - optimalAdversaryLaw γ h V (x t)) ^ 2) ≤ 0 := by
      rw [hsq_eq]
      exact setIntegral_nonpos measurableSet_Ioi fun _ _ ↦
        neg_nonpos.mpr (mul_nonneg (sq_nonneg γ) (sq_nonneg _))
    linarith [heq, hnp]

/-- **Feedback Nash equilibrium and `IsSaddlePointOn` bridge.** Over admissible feedback families
`K, L ⊆ E → ℝ` containing `(optimalControlLaw r g V, optimalAdversaryLaw γ h V)` whose closed-loop
flows `flowOf k l` have integrable stage costs/policy deviations and `V(s_T(x₀)) → 0`,
`(optimalControlLaw r g V, optimalAdversaryLaw γ h V)` is a saddle point and zero-sum Nash
equilibrium with value `V x₀`. -/
theorem isSaddlePointOn_and_isNashEquilibriumOn_feedback_of_isKoopmanHJISol
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ}
    {K L : Set (E → ℝ)} {flowOf : (E → ℝ) → (E → ℝ) → ℝ → E → E}
    (hr : 0 < r) (hγ : 0 < γ) (hsol : IsKoopmanHJISol f g h q r γ V) (hV : Differentiable ℝ V)
    (hk_mem : optimalControlLaw r g V ∈ K) (hl_mem : optimalAdversaryLaw γ h V ∈ L)
    (hflow : ∀ k ∈ K, ∀ l ∈ L, IsAutonomousFlow (closedLoopField f g h k l) (flowOf k l))
    (hint_cost : ∀ k ∈ K, ∀ l ∈ L, ∀ x : E, IntegrableOn
      (fun t ↦ Dynamics.Semigroup.koopmanOp (flowOf k l) t (feedbackStageCost q r γ k l) x)
      (Ioi (0 : ℝ)) volume)
    (hint_u : ∀ k ∈ K, ∀ x : E, IntegrableOn
      (fun t ↦ (k (flowOf k (optimalAdversaryLaw γ h V) t x) -
        optimalControlLaw r g V (flowOf k (optimalAdversaryLaw γ h V) t x)) ^ 2)
      (Ioi (0 : ℝ)) volume)
    (hint_w : ∀ l ∈ L, ∀ x : E, IntegrableOn
      (fun t ↦ (l (flowOf (optimalControlLaw r g V) l t x) -
        optimalAdversaryLaw γ h V (flowOf (optimalControlLaw r g V) l t x)) ^ 2)
      (Ioi (0 : ℝ)) volume)
    (hlim : ∀ k ∈ K, ∀ l ∈ L, ∀ x : E, Tendsto (fun T ↦ V (flowOf k l T x)) atTop (𝓝 0))
    (x₀ : E) :
    let Jfb : (E → ℝ) → (E → ℝ) → ℝ :=
      fun k l ↦ feedbackValueIntegral (flowOf k l) q r γ k l x₀
    Jfb (optimalControlLaw r g V) (optimalAdversaryLaw γ h V) = V x₀ ∧
      IsSaddlePointOn K L Jfb (optimalControlLaw r g V) (optimalAdversaryLaw γ h V) ∧
      GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet K L) (GameTheory.zeroSumPayoff Jfb)
        (GameTheory.twoPlayerProfile (optimalControlLaw r g V) (optimalAdversaryLaw γ h V)) := by
  let kStar := optimalControlLaw r g V; let lStar := optimalAdversaryLaw γ h V
  let Jfb : (E → ℝ) → (E → ℝ) → ℝ := fun k l ↦ feedbackValueIntegral (flowOf k l) q r γ k l x₀
  obtain ⟨hval, hmin, hmax⟩ := gamePerformanceIndex_saddlePoint_of_isKoopmanHJISol hr hγ hsol hV x₀
  have hint_cost' : ∀ k ∈ K, ∀ l ∈ L, IntegrableOn
      (fun t ↦ gameStageCost q r γ (flowOf k l t x₀) (k (flowOf k l t x₀)) (l (flowOf k l t x₀)))
      (Ioi (0 : ℝ)) volume := fun k hk l hl ↦ by
    simpa only [Dynamics.Semigroup.koopmanOp_apply, feedbackStageCost_apply, gameStageCost_apply]
      using hint_cost k hk l hl x₀
  have hJ_eq : Jfb kStar lStar = V x₀ := by
    change feedbackValueIntegral (flowOf kStar lStar) q r γ kStar lStar x₀ = V x₀
    rw [feedbackValueIntegral_eq_gamePerformanceIndex]
    exact hval _ ((hflow kStar hk_mem lStar hl_mem).isControlAffineTrajectory x₀)
      (hint_cost' kStar hk_mem lStar hl_mem) (hlim kStar hk_mem lStar hl_mem x₀)
  have hsaddle : IsSaddlePointOn K L Jfb kStar lStar := fun k hk l hl ↦ by
    have hlow : Jfb kStar l ≤ V x₀ := by
      change feedbackValueIntegral (flowOf kStar l) q r γ kStar l x₀ ≤ V x₀
      rw [feedbackValueIntegral_eq_gamePerformanceIndex]
      exact hmax _ _ ((hflow kStar hk_mem l hl).isControlAffineTrajectory x₀)
        (hint_cost' kStar hk_mem l hl) (hint_w l hl x₀) (hlim kStar hk_mem l hl x₀)
    have hhigh : V x₀ ≤ Jfb k lStar := by
      change V x₀ ≤ feedbackValueIntegral (flowOf k lStar) q r γ k lStar x₀
      rw [feedbackValueIntegral_eq_gamePerformanceIndex]
      exact hmin _ _ ((hflow k hk lStar hl_mem).isControlAffineTrajectory x₀)
        (hint_cost' k hk lStar hl_mem) (hint_u k hk x₀) (hlim k hk lStar hl_mem x₀)
    exact hlow.trans hhigh
  exact ⟨hJ_eq, hsaddle,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn.mpr ⟨hk_mem, hl_mem, hsaddle⟩⟩

/-- **Strong minimax and maximin game-value equality (`maximinValue = minimaxValue = V x₀`).** -/
theorem maximinValue_and_minimaxValue_feedback_of_isKoopmanHJISol
    {f g h : E → E} {q : E → ℝ} {r γ : ℝ} {V : E → ℝ}
    {K L : Set (E → ℝ)} {flowOf : (E → ℝ) → (E → ℝ) → ℝ → E → E}
    (hr : 0 < r) (hγ : 0 < γ) (hsol : IsKoopmanHJISol f g h q r γ V) (hV : Differentiable ℝ V)
    (hk_mem : optimalControlLaw r g V ∈ K) (hl_mem : optimalAdversaryLaw γ h V ∈ L)
    (hflow : ∀ k ∈ K, ∀ l ∈ L, IsAutonomousFlow (closedLoopField f g h k l) (flowOf k l))
    (hint_cost : ∀ k ∈ K, ∀ l ∈ L, ∀ x : E, IntegrableOn
      (fun t ↦ Dynamics.Semigroup.koopmanOp (flowOf k l) t (feedbackStageCost q r γ k l) x)
      (Ioi (0 : ℝ)) volume)
    (hint_u : ∀ k ∈ K, ∀ x : E, IntegrableOn
      (fun t ↦ (k (flowOf k (optimalAdversaryLaw γ h V) t x) -
        optimalControlLaw r g V (flowOf k (optimalAdversaryLaw γ h V) t x)) ^ 2)
      (Ioi (0 : ℝ)) volume)
    (hint_w : ∀ l ∈ L, ∀ x : E, IntegrableOn
      (fun t ↦ (l (flowOf (optimalControlLaw r g V) l t x) -
        optimalAdversaryLaw γ h V (flowOf (optimalControlLaw r g V) l t x)) ^ 2)
      (Ioi (0 : ℝ)) volume)
    (hlim : ∀ k ∈ K, ∀ l ∈ L, ∀ x : E, Tendsto (fun T ↦ V (flowOf k l T x)) atTop (𝓝 0)) {x₀ : E}
    (hbdd_below : ∀ l ∈ L,
      BddBelow ((fun k ↦ feedbackValueIntegral (flowOf k l) q r γ k l x₀) '' K))
    (hbdd_above : ∀ k ∈ K,
      BddAbove ((fun l ↦ feedbackValueIntegral (flowOf k l) q r γ k l x₀) '' L)) :
    let Jfb : (E → ℝ) → (E → ℝ) → ℝ :=
      fun k l ↦ feedbackValueIntegral (flowOf k l) q r γ k l x₀
    GameTheory.maximinValue K L Jfb = V x₀ ∧ GameTheory.minimaxValue K L Jfb = V x₀ := by
  obtain ⟨hval, hsaddle, _⟩ := isSaddlePointOn_and_isNashEquilibriumOn_feedback_of_isKoopmanHJISol
    hr hγ hsol hV hk_mem hl_mem hflow hint_cost hint_u hint_w hlim x₀
  exact ⟨(GameTheory.maximinValue_eq_of_isSaddlePointOn hk_mem hl_mem hsaddle hbdd_below).trans
      hval,
    (GameTheory.minimaxValue_eq_of_isSaddlePointOn hk_mem hl_mem hsaddle hbdd_above).trans hval⟩
end VerificationAndAttenuation

/-! ### 2. Hamilton–Jacobi–Bellman equation (HJBE) and $\gamma \to +\infty$ limit -/

section HJBEAndInfiniteAttenuation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Classical Hamilton–Jacobi–Bellman PDE residual:
`q(x) + (K_f V)(x) - (r⁻¹ / 4) * ((K_g V)(x)) ^ 2`. -/
noncomputable def classicalHJBResidual (f g : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ) (x : E) : ℝ :=
  q x + koopmanGen f V x - (r⁻¹ / 4) * (koopmanGen g V x) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2204_10987.classicalHJBResidual`. -/
theorem classicalHJBResidual_def (f g : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ) (x : E) :
    classicalHJBResidual f g q r V x =
      q x + koopmanGen f V x - (r⁻¹ / 4) * (koopmanGen g V x) ^ 2 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2204_10987.classicalHJBResidual`. -/
@[simp, grind =]
theorem classicalHJBResidual_apply (f g : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ) (x : E) :
    classicalHJBResidual f g q r V x =
      q x + koopmanGen f V x - (r⁻¹ / 4) * (koopmanGen g V x) ^ 2 := by rfl

/-- Classical HJBE solution predicate: `V 0 = 0` and `classicalHJBResidual = 0` everywhere. -/
def IsClassicalHJBSol (f g : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ) : Prop :=
  V 0 = 0 ∧ ∀ x : E, classicalHJBResidual f g q r V x = 0

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsClassicalHJBSol`. -/
theorem isClassicalHJBSol_def (f g : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ) :
    IsClassicalHJBSol f g q r V = (V 0 = 0 ∧ ∀ x : E, classicalHJBResidual f g q r V x = 0) := by
  rfl

/-- Characterization of `Papers.arxiv_2204_10987.IsClassicalHJBSol`. -/
@[simp, grind =]
theorem isClassicalHJBSol_iff {f g : E → E} {q : E → ℝ} {r : ℝ} {V : E → ℝ} :
    IsClassicalHJBSol f g q r V ↔ V 0 = 0 ∧ ∀ x : E, classicalHJBResidual f g q r V x = 0 := by
  rfl

/-- Koopman HJBE predicate: `(K_{f + k* g} V)(x) = -q(x) - r * (k*(x)) ^ 2`. -/
def IsKoopmanHJBSol (f g : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ) : Prop :=
  ∀ x : E, koopmanGen (fun y ↦ f y + optimalControlLaw r g V y • g y) V x =
    -q x - r * (optimalControlLaw r g V x) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsKoopmanHJBSol`. -/
theorem isKoopmanHJBSol_def (f g : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ) :
    IsKoopmanHJBSol f g q r V =
      ∀ x : E, koopmanGen (fun y ↦ f y + optimalControlLaw r g V y • g y) V x =
        -q x - r * (optimalControlLaw r g V x) ^ 2 := by rfl

/-- Pointwise characterization of `Papers.arxiv_2204_10987.IsKoopmanHJBSol`. -/
@[simp, grind =]
theorem isKoopmanHJBSol_iff {f g : E → E} {q : E → ℝ} {r : ℝ} {V : E → ℝ} :
    IsKoopmanHJBSol f g q r V ↔
      ∀ x : E, koopmanGen (fun y ↦ f y + optimalControlLaw r g V y • g y) V x =
        -q x - r * (optimalControlLaw r g V x) ^ 2 := by rfl

/-- `IsKoopmanHJBSol f g q r V` coincides with `IsKoopmanHJISol f g 0 q r γ V` for any `γ : ℝ`. -/
theorem isKoopmanHJBSol_iff_isKoopmanHJISol_zero {f g : E → E} {q : E → ℝ} {r : ℝ} (γ : ℝ)
    {V : E → ℝ} : IsKoopmanHJBSol f g q r V ↔ IsKoopmanHJISol f g 0 q r γ V := by
  rw [isKoopmanHJBSol_iff, isKoopmanHJISol_iff, isKoopmanPolicyEvalSol_iff]
  refine forall_congr' fun x ↦ ?_
  have hcl : closedLoopField f g 0 (optimalControlLaw r g V) (optimalAdversaryLaw γ 0 V) =
      fun y ↦ f y + optimalControlLaw r g V y • g y := by ext y; simp
  have hadv : optimalAdversaryLaw γ (0 : E → E) V x = 0 := by simp [optimalAdversaryLaw_apply]
  rw [hcl, hadv, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]

/-- For `r ≠ 0`, `IsKoopmanHJBSol` holds iff `classicalHJBResidual = 0` everywhere. -/
theorem isKoopmanHJBSol_iff_forall_classicalHJBResidual_eq_zero {f g : E → E} {q : E → ℝ}
    {r : ℝ} (hr : r ≠ 0) {V : E → ℝ} :
    IsKoopmanHJBSol f g q r V ↔ ∀ x : E, classicalHJBResidual f g q r V x = 0 := by
  rw [isKoopmanHJBSol_iff_isKoopmanHJISol_zero (1 : ℝ),
    isKoopmanHJISol_iff_forall_classicalHJIResidual_eq_zero hr one_ne_zero]
  exact forall_congr' fun x ↦ by simp [classicalHJIResidual_apply, classicalHJBResidual_apply]

/-- **Exact equivalence between the Koopman HJBE (`V 0 = 0`) and the classical HJBE.** -/
theorem isKoopmanHJBSol_and_zero_iff_isClassicalHJBSol {f g : E → E} {q : E → ℝ} {r : ℝ}
    (hr : r ≠ 0) {V : E → ℝ} :
    (IsKoopmanHJBSol f g q r V ∧ V 0 = 0) ↔ IsClassicalHJBSol f g q r V := by
  rw [isKoopmanHJBSol_iff_forall_classicalHJBResidual_eq_zero hr, isClassicalHJBSol_iff, and_comm]

/-- **Infinite-horizon optimal control verification for the Koopman HJBE.** If `V` solves
`IsKoopmanHJBSol f g q r V` (`0 < r`) and is globally differentiable, then `V x₀` lower-bounds
`∫_{(0, ∞)} (q(x(t)) + r u(t)^2) dt` over all zero-disturbance trajectories with `V(x(T)) → 0`,
with equality under `u t = optimalControlLaw r g V (x t)`. -/
theorem optimalControl_verification_of_isKoopmanHJBSol
    {f g : E → E} {q : E → ℝ} {r : ℝ} {V : E → ℝ} (hr : 0 < r)
    (hsol : IsKoopmanHJBSol f g q r V) (hV : Differentiable ℝ V) (x₀ : E) :
    (∀ x : ℝ → E,
      IsControlAffineTrajectory f g 0 x₀ (fun t ↦ optimalControlLaw r g V (x t)) 0 x →
      IntegrableOn (fun t ↦ q (x t) + r * (optimalControlLaw r g V (x t)) ^ 2)
        (Ioi (0 : ℝ)) volume →
      Tendsto (fun T ↦ V (x T)) atTop (𝓝 0) →
      (∫ t in Ioi (0 : ℝ), (q (x t) + r * (optimalControlLaw r g V (x t)) ^ 2)) = V x₀) ∧
    (∀ (x : ℝ → E) (u : ℝ → ℝ),
      IsControlAffineTrajectory f g 0 x₀ u 0 x →
      IntegrableOn (fun t ↦ q (x t) + r * (u t) ^ 2) (Ioi (0 : ℝ)) volume →
      IntegrableOn (fun t ↦ (u t - optimalControlLaw r g V (x t)) ^ 2) (Ioi (0 : ℝ)) volume →
      Tendsto (fun T ↦ V (x T)) atTop (𝓝 0) →
      V x₀ ≤ ∫ t in Ioi (0 : ℝ), (q (x t) + r * (u t) ^ 2)) := by
  obtain ⟨hval, hmin, _⟩ := gamePerformanceIndex_saddlePoint_of_isKoopmanHJISol hr zero_lt_one
    ((isKoopmanHJBSol_iff_isKoopmanHJISol_zero (1 : ℝ)).mp hsol) hV x₀
  refine ⟨fun x hx hint hlim ↦ ?_, fun x u hx hint hint_u hlim ↦ ?_⟩
  · have hadv_x : (fun t : ℝ ↦ optimalAdversaryLaw 1 (0 : E → E) V (x t)) = 0 := by
      ext t; simp [optimalAdversaryLaw_apply]
    have hcost_eq : (fun t : ℝ ↦ gameStageCost q r 1 (x t)
        (optimalControlLaw r g V (x t)) (optimalAdversaryLaw 1 (0 : E → E) V (x t))) =
        fun t ↦ q (x t) + r * (optimalControlLaw r g V (x t)) ^ 2 := by
      ext t; simp [optimalAdversaryLaw_apply]
    have hv := hval x (by rwa [hadv_x]) (by rwa [hcost_eq]) hlim
    rwa [gamePerformanceIndex_def, hcost_eq] at hv
  · have hadv_x : (fun t : ℝ ↦ optimalAdversaryLaw 1 (0 : E → E) V (x t)) = 0 := by
      ext t; simp [optimalAdversaryLaw_apply]
    have hcost_eq : (fun t : ℝ ↦ gameStageCost q r 1 (x t) (u t)
        (optimalAdversaryLaw 1 (0 : E → E) V (x t))) =
        fun t ↦ q (x t) + r * (u t) ^ 2 := by ext t; simp [optimalAdversaryLaw_apply]
    have hm := hmin x u (by rwa [hadv_x]) (by rwa [hcost_eq]) hint_u hlim
    rwa [gamePerformanceIndex_def, hcost_eq] at hm

/-- **Infinite-attenuation limit of the HJIE residual (`γ → +∞`).** -/
theorem tendsto_classicalHJIResidual_atTop (f g h : E → E) (q : E → ℝ) (r : ℝ) (V : E → ℝ)
    (x : E) : Tendsto (fun γ : ℝ ↦ classicalHJIResidual f g h q r γ V x) atTop
      (𝓝 (classicalHJBResidual f g q r V x)) := by
  have hpow : Tendsto (fun γ : ℝ ↦ 4 * γ ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hinv : Tendsto (fun γ : ℝ ↦ 1 / (4 * γ ^ 2)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hpow).congr fun _ ↦ (one_div _).symm
  have hterm : Tendsto (fun γ : ℝ ↦ (1 / (4 * γ ^ 2)) * (koopmanGen h V x) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv.mul_const ((koopmanGen h V x) ^ 2)
  have hsum := tendsto_const_nhds (x := classicalHJBResidual f g q r V x) |>.add hterm
  simpa only [add_zero, classicalHJBResidual_apply, classicalHJIResidual_apply] using hsum

/-- **Infinite-attenuation limit of the optimal adversary policy (`γ → +∞`).** -/
theorem tendsto_optimalAdversaryLaw_atTop (h : E → E) (V : E → ℝ) (x : E) :
    Tendsto (fun γ : ℝ ↦ optimalAdversaryLaw γ h V x) atTop (𝓝 0) := by
  have hpow : Tendsto (fun γ : ℝ ↦ 2 * γ ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hinv : Tendsto (fun γ : ℝ ↦ 1 / (2 * γ ^ 2)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hpow).congr fun _ ↦ (one_div _).symm
  simpa only [zero_mul, optimalAdversaryLaw_apply] using hinv.mul_const (koopmanGen h V x)
end HJBEAndInfiniteAttenuation

/-! ### 3. KPI stationary-point Galerkin recovery and differential-game witnesses -/

section KPIStationaryPoint
variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype N]

/-- Finite-dimensional Koopman Policy Iteration (KPI) stationary point `(k, l, v)`. -/
def IsKPIStationaryPoint (r γ : ℝ) (g h : E → E) (Ψ : E → N → ℝ) (L : Matrix N N ℝ) (b : N → ℝ)
    (k l : E → ℝ) (v : N → ℝ) : Prop :=
  IsKPILinearStep L b v ∧ k = kpiControlUpdate r g Ψ v ∧ l = kpiAdversaryUpdate γ h Ψ v

/-- Definitional unfolding of `Papers.arxiv_2204_10987.IsKPIStationaryPoint`. -/
theorem isKPIStationaryPoint_def (r γ : ℝ) (g h : E → E) (Ψ : E → N → ℝ) (L : Matrix N N ℝ)
    (b : N → ℝ) (k l : E → ℝ) (v : N → ℝ) :
    IsKPIStationaryPoint r γ g h Ψ L b k l v =
      (IsKPILinearStep L b v ∧ k = kpiControlUpdate r g Ψ v ∧ l = kpiAdversaryUpdate γ h Ψ v) := by
  rfl

/-- Characterization of `Papers.arxiv_2204_10987.IsKPIStationaryPoint`. -/
@[simp, grind =]
theorem isKPIStationaryPoint_iff {r γ : ℝ} {g h : E → E} {Ψ : E → N → ℝ} {L : Matrix N N ℝ}
    {b : N → ℝ} {k l : E → ℝ} {v : N → ℝ} :
    IsKPIStationaryPoint r γ g h Ψ L b k l v ↔
      IsKPILinearStep L b v ∧ k = kpiControlUpdate r g Ψ v ∧ l = kpiAdversaryUpdate γ h Ψ v := by
  rfl

/-- Exact Galerkin policy-evaluation PDE recovery for `basisApprox Ψ v`. -/
theorem isKoopmanPolicyEvalSol_basisApprox_of_kpiLinearStep
    {f g h : E → E} {q k l : E → ℝ} {r γ : ℝ} {Ψ : E → N → ℝ} {L : Matrix N N ℝ} {b v : N → ℝ}
    (hgen : ∀ x : E,
      koopmanGen (closedLoopField f g h k l) (basisApprox Ψ v) x = (L *ᵥ v) ⬝ᵥ Ψ x)
    (hstep : IsKPILinearStep L b v)
    (hcost : ∀ x : E, b ⬝ᵥ Ψ x = -feedbackStageCost q r γ k l x) :
    IsKoopmanPolicyEvalSol f g h q r γ k l (basisApprox Ψ v) := by
  rw [isKoopmanPolicyEvalSol_iff]
  intro x
  rw [koopmanGen_apply]
  exact kpi_exact_galerkin_recovery (fun y ↦ (koopmanGen_apply _ _ y).symm.trans (hgen y)) hstep
    (fun y ↦ by rw [hcost y, feedbackStageCost_apply]; ring) x

/-- **KPI stationary-point Koopman HJIE recovery.** -/
theorem isKoopmanHJISol_basisApprox_of_isKPIStationaryPoint
    {f g h : E → E} {q k l : E → ℝ} {r γ : ℝ} {Ψ : E → N → ℝ} {L : Matrix N N ℝ} {b v : N → ℝ}
    (hstat : IsKPIStationaryPoint r γ g h Ψ L b k l v)
    (hgen : ∀ x : E,
      koopmanGen (closedLoopField f g h k l) (basisApprox Ψ v) x = (L *ᵥ v) ⬝ᵥ Ψ x)
    (hcost : ∀ x : E, b ⬝ᵥ Ψ x = -feedbackStageCost q r γ k l x) :
    k = optimalControlLaw r g (basisApprox Ψ v) ∧
      l = optimalAdversaryLaw γ h (basisApprox Ψ v) ∧
      IsKoopmanHJISol f g h q r γ (basisApprox Ψ v) := by
  rcases hstat with ⟨hstep, rfl, rfl⟩
  have hk_eq := funext (kpiControlUpdate_eq_optimalControlLaw r g Ψ v)
  have hl_eq := funext (kpiAdversaryUpdate_eq_optimalAdversaryLaw γ h Ψ v)
  have hpe := isKoopmanPolicyEvalSol_basisApprox_of_kpiLinearStep hgen hstep hcost
  rw [hk_eq, hl_eq] at hpe
  refine ⟨hk_eq, hl_eq, ?_⟩
  rw [isKoopmanHJISol_iff]
  exact hpe

/-- **KPI stationary-point classical HJIE recovery** (`r ≠ 0`, `γ ≠ 0`, `Ψ 0 = 0`). -/
theorem isClassicalHJISol_basisApprox_of_isKPIStationaryPoint
    {f g h : E → E} {q k l : E → ℝ} {r γ : ℝ} {Ψ : E → N → ℝ} {L : Matrix N N ℝ} {b v : N → ℝ}
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hΨ0 : Ψ 0 = 0)
    (hstat : IsKPIStationaryPoint r γ g h Ψ L b k l v)
    (hgen : ∀ x : E,
      koopmanGen (closedLoopField f g h k l) (basisApprox Ψ v) x = (L *ᵥ v) ⬝ᵥ Ψ x)
    (hcost : ∀ x : E, b ⬝ᵥ Ψ x = -feedbackStageCost q r γ k l x) :
    IsClassicalHJISol f g h q r γ (basisApprox Ψ v) := by
  obtain ⟨_, _, hk_hji⟩ := isKoopmanHJISol_basisApprox_of_isKPIStationaryPoint hstat hgen hcost
  have h0 : basisApprox Ψ v 0 = 0 := by simp [basisApprox_apply, hΨ0]
  exact (isKoopmanHJISol_and_zero_iff_isClassicalHJISol hr hγ).mp ⟨hk_hji, h0⟩

/-- **End-to-end data-driven EDMD-KPI classical HJIE recovery.** When EDMD snapshots `(xs, ys)`
have full column rank and evolve on a first-order Koopman-invariant subspace with exact stage-cost
regression and `Ψ 0 = 0`, any KPI stationary point recovers an exact `IsClassicalHJISol`. -/
theorem isClassicalHJISol_basisApprox_of_edmd_kpi
    {M : Type*} [Fintype M] [DecidableEq N]
    {f g h : E → E} {q k l : E → ℝ} {r γ Δt : ℝ}
    {Ψ : E → N → ℝ} {xs ys : M → E} {L : Matrix N N ℝ} {b_true v : N → ℝ}
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hΔt : Δt ≠ 0) (hΨ0 : Ψ 0 = 0)
    (hM : 0 < Fintype.card M) (hinj : Function.Injective (liftedMatrix Ψ xs).mulVec)
    (hinv : ∀ m : M, Ψ (ys m) = (1 + Δt • L)ᵀ *ᵥ Ψ (xs m))
    (hspan : ∀ x : E, -feedbackStageCost q r γ k l x = b_true ⬝ᵥ Ψ x)
    (hgen : ∀ x : E,
      koopmanGen (closedLoopField f g h k l) (basisApprox Ψ v) x = (L *ᵥ v) ⬝ᵥ Ψ x)
    (hstat : IsKPIStationaryPoint r γ g h Ψ
      (edmdGenerator (edmdMatrix Ψ xs ys) Δt) (kpiCostCoeff Ψ q k l r γ xs).ofLp k l v) :
    IsClassicalHJISol f g h q r γ (basisApprox Ψ v) := by
  have hL_eq : edmdGenerator (edmdMatrix Ψ xs ys) Δt = L :=
    edmdGenerator_exact_of_invariant_subspace hinv
      (posDef_edmdG_of_mulVec_injective hM hinj).isUnit rfl hΔt
  have hb_eq : (kpiCostCoeff Ψ q k l r γ xs).ofLp = b_true := by
    refine kpiCostCoeff_exact_of_in_span (fun m ↦ ?_) hinj
    have hm := hspan (xs m); rw [feedbackStageCost_apply, dotProduct] at hm; linarith
  rw [hL_eq, hb_eq] at hstat
  exact isClassicalHJISol_basisApprox_of_isKPIStationaryPoint hr hγ hΨ0 hstat hgen
    fun x ↦ (hspan x).symm
end KPIStationaryPoint

section DifferentialGameWitnesses

/-- **Concrete Hurwitz-stable quadratic differential-game witness.** For `ẋ = -x + u + w` with
`q x = (11 / 4) x^2`, `r = 1`, `γ = 2`, the value function `V x = x^2` solves both `IsKoopmanHJISol`
and `IsClassicalHJISol`, induces `k*(x) = -x` and `l*(x) = x / 4`, and equals its closed-loop
Koopman value integral along `s t x = exp((-7 / 4) t) * x`. -/
theorem quadratic_game_witness :
    let f : ℝ → ℝ := fun x ↦ -x
    let g : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun x ↦ (11 / 4 : ℝ) * x ^ 2
    let V : ℝ → ℝ := fun x ↦ x ^ 2
    let kStar : ℝ → ℝ := fun x ↦ -x
    let lStar : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * x
    let sStar : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-(7 / 4 : ℝ) * t) * x
    IsSmoothEquilibriumDynamics f g h ∧ (∀ x : ℝ, 0 ≤ V x) ∧
      optimalControlLaw 1 g V = kStar ∧ optimalAdversaryLaw 2 h V = lStar ∧
      IsKoopmanHJISol f g h q 1 2 V ∧ IsClassicalHJISol f g h q 1 2 V ∧
      IsAutonomousFlow (closedLoopField f g h kStar lStar) sStar ∧
      feedbackValueIntegral sStar q 1 2 kStar lStar = V := by
  intro f g h q V kStar lStar sStar
  have hdyn : IsSmoothEquilibriumDynamics f g h :=
    isSmoothEquilibriumDynamics_iff.mpr
      ⟨contDiff_neg.comp contDiff_id, contDiff_const, contDiff_const, by simp [f]⟩
  have hgradV : ∀ x : ℝ, gradient V x = 2 * x := fun x ↦
    ((hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)).hasGradientAt'.gradient
  have hKg : ∀ x : ℝ, koopmanGen g V x = 2 * x := fun x ↦ by simp [koopmanGen_apply, g, hgradV x]
  have hKh : ∀ x : ℝ, koopmanGen h V x = 2 * x := fun x ↦ by simp [koopmanGen_apply, h, hgradV x]
  have hKf : ∀ x : ℝ, koopmanGen f V x = -2 * x ^ 2 := fun x ↦ by
    rw [koopmanGen_apply, hgradV x]; change (2 * x) * (-x) = -2 * x ^ 2; ring
  have hk_eq : optimalControlLaw 1 g V = kStar := by
    ext x; rw [optimalControlLaw_apply, hKg x]; dsimp only [kStar]; ring
  have hl_eq : optimalAdversaryLaw 2 h V = lStar := by
    ext x; rw [optimalAdversaryLaw_apply, hKh x]; dsimp only [lStar]; ring
  have hclass : IsClassicalHJISol f g h q 1 2 V := by
    rw [isClassicalHJISol_iff]; refine ⟨by simp [V], fun x ↦ ?_⟩
    rw [classicalHJIResidual_apply, hKf x, hKg x]; dsimp only [q]; ring
  have hkoop : IsKoopmanHJISol f g h q 1 2 V :=
    ((isKoopmanHJISol_and_zero_iff_isClassicalHJISol one_ne_zero two_ne_zero).mpr hclass).1
  have hcl_eq : closedLoopField f g h kStar lStar = fun x : ℝ ↦ -(7 / 4 : ℝ) * x := by
    ext x; simp only [closedLoopField_apply, f, g, h, kStar, lStar, smul_eq_mul]; ring
  have hflow : IsAutonomousFlow (closedLoopField f g h kStar lStar) sStar := by
    rw [hcl_eq]; exact isAutonomousFlow_exp_scalar (-(7 / 4 : ℝ))
  have hval : feedbackValueIntegral sStar q 1 2 kStar lStar = V := by
    ext x
    have hV_diff : ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ V (sStar t x) := fun t _ ↦
      differentiableAt_pow 2 (x := sStar t x)
    have hgen_orb : ∀ t : ℝ,
        Dynamics.Semigroup.koopmanOp sStar t
          (koopmanGen (closedLoopField f g h kStar lStar) V) x =
          -Dynamics.Semigroup.koopmanOp sStar t (feedbackStageCost q 1 2 kStar lStar) x := by
      intro t
      have hpe : IsKoopmanPolicyEvalSol f g h q 1 2 kStar lStar V := by
        rw [← hk_eq, ← hl_eq]; exact isKoopmanHJISol_iff.mp hkoop
      have h1 := isKoopmanPolicyEvalSol_iff.mp hpe (sStar t x)
      simp only [Dynamics.Semigroup.koopmanOp_apply, feedbackStageCost_apply]; linarith
    have hexp_sq : ∀ t : ℝ, (Real.exp (-(7 / 4 : ℝ) * t)) ^ 2 = Real.exp (-(7 / 2 : ℝ) * t) :=
      fun t ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
    have hstage_eq : (fun t : ℝ ↦
        Dynamics.Semigroup.koopmanOp sStar t (feedbackStageCost q 1 2 kStar lStar) x) =
        fun t ↦ ((7 / 2 : ℝ) * x ^ 2) * Real.exp (-(7 / 2 : ℝ) * t) := by
      ext t
      simp only [Dynamics.Semigroup.koopmanOp_apply, feedbackStageCost_apply, q, kStar, lStar,
        sStar]
      calc 11 / 4 * (Real.exp (-(7 / 4) * t) * x) ^ 2 + 1 * (-(Real.exp (-(7 / 4) * t) * x)) ^ 2 -
              2 ^ 2 * (1 / 4 * (Real.exp (-(7 / 4) * t) * x)) ^ 2
          = (7 / 2 * x ^ 2) * (Real.exp (-(7 / 4) * t)) ^ 2 := by ring
        _ = (7 / 2 * x ^ 2) * Real.exp (-(7 / 2) * t) := by rw [hexp_sq t]
    have hint_stage : IntegrableOn
        (fun t : ℝ ↦ Dynamics.Semigroup.koopmanOp sStar t (feedbackStageCost q 1 2 kStar lStar) x)
        (Ioi (0 : ℝ)) volume := by
      rw [hstage_eq]
      exact (integrableOn_exp_mul_Ioi (by norm_num : -(7 / 2 : ℝ) < 0) 0).const_mul _
    have hint_gen : IntegrableOn
        (fun t : ℝ ↦ Dynamics.Semigroup.koopmanOp sStar t
          (koopmanGen (closedLoopField f g h kStar lStar) V) x) (Ioi (0 : ℝ)) volume := by
      rw [funext hgen_orb]; exact hint_stage.neg
    have hlim_V : Tendsto (fun t : ℝ ↦ Dynamics.Semigroup.koopmanOp sStar t V x) atTop (𝓝 0) := by
      have heq_V : (fun t : ℝ ↦ Dynamics.Semigroup.koopmanOp sStar t V x) =
          fun t ↦ x ^ 2 * Real.exp (-(7 / 2 : ℝ) * t) := by
        ext t; simp only [Dynamics.Semigroup.koopmanOp_apply, V, sStar]
        calc (Real.exp (-(7 / 4) * t) * x) ^ 2 = x ^ 2 * (Real.exp (-(7 / 4) * t)) ^ 2 := by ring
          _ = x ^ 2 * Real.exp (-(7 / 2) * t) := by rw [hexp_sq t]
      rw [heq_V]
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(7 / 2 : ℝ) * t)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(7 / 2 : ℝ) < 0))).congr fun _ ↦ rfl
      simpa only [mul_zero] using hexp0.const_mul (x ^ 2)
    have himp := hflow.integral_hasDerivWithinAt_koopmanOp_eq hV_diff hint_gen hlim_V
    simp only [funext hgen_orb, integral_neg] at himp; rw [feedbackValueIntegral_def]; linarith
  exact ⟨hdyn, fun x ↦ sq_nonneg x, hk_eq, hl_eq, hkoop, hclass, hflow, hval⟩

/-- **Sharpness counterexample for closed-loop trajectory uniform continuity.** On `E = ℝ`,
`f = id`, `g = 0`, `h = 0`, `q = 0`, `r = 1`, `γ = 1`, `kStar = 0`, `lStar = 0`, `VStar = 0`, and
`s t x = exp t * x` satisfy all standing smoothness, equilibrium, Koopman HJIE, classical HJIE,
value-integral, and global saddle-point conditions, yet `t ↦ s t 1` is not uniformly continuous on
`[0, ∞)`. -/
theorem not_uniformContinuousOn_closedLoop_of_feedback_saddle :
    let f : ℝ → ℝ := id
    let g : ℝ → ℝ := 0
    let h : ℝ → ℝ := 0
    let q : ℝ → ℝ := 0
    let kStar : ℝ → ℝ := 0
    let lStar : ℝ → ℝ := 0
    let VStar : ℝ → ℝ := 0
    let s : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * x
    IsSmoothEquilibriumDynamics f g h ∧
      ContDiff ℝ 1 q ∧ (∀ x : ℝ, 0 ≤ q x) ∧ ContDiff ℝ 1 kStar ∧ ContDiff ℝ 1 lStar ∧
      IsAutonomousFlow (closedLoopField f g h kStar lStar) s ∧
      feedbackValueIntegral s q 1 1 kStar lStar = VStar ∧
      IsKoopmanHJISol f g h q 1 1 VStar ∧ IsClassicalHJISol f g h q 1 1 VStar ∧
      (∀ (x : ℝ → ℝ) (u w : ℝ → ℝ),
        gamePerformanceIndex q 1 1 x kStar w ≤ 0 ∧ 0 ≤ gamePerformanceIndex q 1 1 x u lStar) ∧
      ¬ UniformContinuousOn (fun t : ℝ ↦ s t (1 : ℝ)) (Ici (0 : ℝ)) := by
  intro f g h q kStar lStar VStar s
  obtain ⟨hf_cd, hf0, hs_id, hnot_uc⟩ := not_uniformContinuousOn_exp_flow
  have hdyn : IsSmoothEquilibriumDynamics f g h :=
    isSmoothEquilibriumDynamics_iff.mpr ⟨hf_cd, contDiff_const, contDiff_const, hf0⟩
  have hcl : closedLoopField f g h kStar lStar = id := by
    ext x; simp [closedLoopField_apply, f, g, h, kStar, lStar]
  have hs_flow : IsAutonomousFlow (closedLoopField f g h kStar lStar) s := by rwa [hcl]
  have hval : feedbackValueIntegral s q 1 1 kStar lStar = VStar := by
    ext x; simp [feedbackValueIntegral_def, feedbackStageCost_apply, q, kStar, lStar, VStar]
  have hclass : IsClassicalHJISol f g h q 1 1 VStar := by
    rw [isClassicalHJISol_iff]; refine ⟨rfl, fun x ↦ ?_⟩
    have hV_const : VStar = fun _ : ℝ ↦ (0 : ℝ) := rfl
    rw [classicalHJIResidual_apply, hV_const, koopmanGen_const f 0 x, koopmanGen_const g 0 x]
    simp [q]
  have hkoop : IsKoopmanHJISol f g h q 1 1 VStar :=
    ((isKoopmanHJISol_and_zero_iff_isClassicalHJISol one_ne_zero one_ne_zero).mpr hclass).1
  refine ⟨hdyn, contDiff_const, fun _ ↦ le_rfl, contDiff_const, contDiff_const, hs_flow, hval,
    hkoop, hclass, fun x u w ↦ ⟨?_, ?_⟩, hnot_uc⟩
  · rw [gamePerformanceIndex_def]; refine setIntegral_nonpos measurableSet_Ioi fun t _ ↦ ?_
    simp only [gameStageCost_apply, q, kStar, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero, zero_sub, one_pow, one_mul, neg_nonpos]; exact sq_nonneg (w t)
  · rw [gamePerformanceIndex_def]; refine setIntegral_nonneg measurableSet_Ioi fun t _ ↦ ?_
    simp only [gameStageCost_apply, q, lStar, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, zero_add, one_mul]; exact sq_nonneg (u t)
end DifferentialGameWitnesses

end Papers.arxiv_2204_10987
