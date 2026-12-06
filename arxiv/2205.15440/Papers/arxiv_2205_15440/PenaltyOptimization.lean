module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Azoulay, Nico Carballal, "Lithium-Ion
   Battery Charging Schedule Optimization to Balance Battery Usage and Degradation",
   arXiv:2205.15440 (v1), https://arxiv.org/abs/2205.15440. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2205_15440.BatteryDegradation

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Quadratic Penalty Method, Non-Differentiability Cusps, and Nesterov Gradient Descent

Formalization of the optimization methodology from Azoulay and Carballal (*Lithium-Ion Battery
Charging Schedule Optimization to Balance Battery Usage and Degradation*, `arXiv:2205.15440`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Non-differentiability cusps**: `not_differentiableAt_psiScaling_zero`,
  `not_differentiableAt_psiScaling_one`, `not_differentiableAt_stepDeg1C_zero`,
  `not_differentiableAt_stepDegradation_at_nominalPower`,
  `not_differentiableAt_totalDegradation_sonyUS18650V3_interior`.
- **Quadratic constraint penalty and Courant penalty theory**: `stepQuadPenalty`,
  `quadPenalty`, `quadPenalty12`, `penalizedObjective`, `stepQuadPenalty_nonneg`,
  `quadPenalty_nonneg`, `quadPenalty_eq_zero_iff`, `convexOn_quadPenalty`,
  `continuous_quadPenalty`, `abs_sub_pMax_le_sqrt_quadPenalty`,
  `isCompact_sublevel_quadPenalty`, `penalizedObjective_eq_of_mem_feasibleScheduleSet`,
  `courant_penalty_quadPenalty_antitone`, `courant_penalty_obj_monotone`,
  `courant_penalty_optimal_le`, `courant_penalty_clusterPt_isMinOn`,
  `exists_clusterPt_courant_penalty_isMinOn`.
- **Central-difference numerical gradients**: `centralDiffCoord`, `centralDiffGrad`,
  `centralDiffCoord_quad_exact`, `tendsto_centralDiffCoord_of_hasDerivAt`,
  `abs_centralDiffCoord_sub_deriv_le`, `centralDiffCoord_abs_zero`, `centralDiffGrad_quadForm`.
- **Nesterov momentum gradient descent**: `nesterovStep`, `nesterovVelStep`,
  `nesterovTrajectory_eq_velTrajectory`, `centralDiffNesterovStep`,
  `centralDiffNesterovTrajectory`, `centralDiffNesterovTrajectory_beta_zero`,
  `centralDiffNesterovStep_fixedPoint_iff`, `centralDiffNesterovTrajectory_isotropic_quad_eq`,
  `tendsto_centralDiffNesterovTrajectory_isotropic_quad`,
  `tendsto_centralDiffNesterovTrajectory_isotropic_quad_of_momentum`.

## Source correspondence

- Non-differentiability cusps (Section Approach / Optimization Methods):
  `not_differentiableAt_psiScaling_zero`, `not_differentiableAt_psiScaling_one`,
  `not_differentiableAt_stepDeg1C_zero`, `not_differentiableAt_stepDegradation_at_nominalPower`,
  `not_differentiableAt_totalDegradation_sonyUS18650V3_interior`.
- Quadratic penalty `p_q(P)` and penalized objective `f(P) + ρ * p_q(P)`:
  `stepQuadPenalty`, `quadPenalty`, `quadPenalty12`, `penalizedObjective`,
  `quadPenalty_eq_zero_iff`, `courant_penalty_clusterPt_isMinOn`.
- Central-difference numerical gradient and Nesterov momentum gradient descent:
  `centralDiffCoord`, `centralDiffGrad`, `abs_centralDiffCoord_sub_deriv_le`,
  `nesterovStep`, `nesterovVelStep`, `centralDiffNesterovStep`, `centralDiffNesterovTrajectory`.

## Formalization Notes

- `Write_Up.tex` describes central-difference Nesterov momentum gradient descent without stating
  an analytical convergence theorem; `PenaltyOptimization.lean` proves exact one-step
  convergence (`α = 1 / μ`, arbitrary `β`) and asymptotic convergence (`Filter.Tendsto`,
  `0 ≤ β < 1`, `0 < α < 2 * (1 + β) / (μ * (1 + 2 * β))`, including `β = 0` for
  `0 < α < 2 / μ`) on strongly convex isotropic quadratics.
-/

namespace Papers.arxiv_2205_15440

public section

open Filter Set Topology
open scoped BigOperators Matrix

/-! ### 1. Non-Differentiability Cusps of the Degradation Model -/

section NonDifferentiability

/-- `psiScaling` is not differentiable at `i = 0` (left derivative `0` vs. right derivative
`1`). -/
theorem not_differentiableAt_psiScaling_zero : ¬ DifferentiableAt ℝ psiScaling 0 := by
  intro h
  have h1 : deriv psiScaling (0 : ℝ) = 1 := by
    refine (uniqueDiffOn_Icc (zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _
      h.hasDerivAt.hasDerivWithinAt ?_
    refine (hasDerivWithinAt_id (0 : ℝ) (Set.Icc 0 1)).congr_of_mem ?_ ⟨le_rfl, zero_le_one⟩
    intro x hx
    exact psiScaling_eq_of_mem_Icc hx.1 hx.2
  have h2 : deriv psiScaling (0 : ℝ) = 0 := by
    refine (uniqueDiffOn_Iic (0 : ℝ) 0 Set.self_mem_Iic).eq_deriv _
      h.hasDerivAt.hasDerivWithinAt ?_
    refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr_of_mem ?_
      Set.self_mem_Iic
    intro x hx
    exact psiScaling_eq_zero_of_nonpos hx
  linarith

/-- `psiScaling` is not differentiable at `i = 1` (left derivative `1` vs. right derivative
`2956 / 10000`). -/
theorem not_differentiableAt_psiScaling_one : ¬ DifferentiableAt ℝ psiScaling 1 := by
  intro h
  have h1 : deriv psiScaling (1 : ℝ) = 1 := by
    refine (uniqueDiffOn_Icc (zero_lt_one) 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _
      h.hasDerivAt.hasDerivWithinAt ?_
    refine (hasDerivWithinAt_id (1 : ℝ) (Set.Icc 0 1)).congr_of_mem ?_ ⟨zero_le_one, le_rfl⟩
    intro x hx
    exact psiScaling_eq_of_mem_Icc hx.1 hx.2
  have h2 : deriv psiScaling (1 : ℝ) = (2956 / 10000 : ℝ) := by
    refine (uniqueDiffOn_Ici (1 : ℝ) 1 Set.self_mem_Ici).eq_deriv _
      h.hasDerivAt.hasDerivWithinAt ?_
    have hd : HasDerivWithinAt (fun x : ℝ => 1 + (2956 / 10000 : ℝ) * (x - 1))
        (2956 / 10000 : ℝ) (Set.Ici 1) 1 := by
      have hid : HasDerivWithinAt (fun x : ℝ => x - 1) 1 (Set.Ici 1) 1 :=
        (hasDerivWithinAt_id (1 : ℝ) (Set.Ici 1)).sub_const 1
      simpa using ((hid.const_mul (2956 / 10000 : ℝ)).const_add 1)
    refine hd.congr_of_mem ?_ Set.self_mem_Ici
    intro x hx
    exact psiScaling_eq_of_one_le hx
  norm_num at h1 h2
  linarith

private lemma socTrajectory_singleton_zero (bp : BatteryParams) (soc0 p : ℝ) :
    socTrajectory bp soc0 ![p] (0 : Fin 1).castSucc = soc0 := by
  have h : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
  rw [h, socTrajectory_zero]

private lemma socTrajectory_singleton_succ (bp : BatteryParams) (soc0 p : ℝ) :
    socTrajectory bp soc0 ![p] (0 : Fin 1).succ = socStep bp soc0 p := by
  rw [socTrajectory_succ, socTrajectory_singleton_zero]
  simp

private lemma hasDerivAt_socStep (bp : BatteryParams) (soc0 p : ℝ) :
    HasDerivAt (fun x => socStep bp soc0 x) (bp.deltaT / bp.nominalPower) p := by
  have hfun : (fun x : ℝ => socStep bp soc0 x) =
      fun x => soc0 + (bp.deltaT / bp.nominalPower) * x := by
    ext x
    rw [socStep_def, BatteryParams.nominalPower_def]
    ring
  rw [hfun]
  simpa using ((hasDerivAt_id p).const_mul (bp.deltaT / bp.nominalPower)).const_add soc0

/-- Under physical battery parameters, whenever `δ1C` is differentiable at `soc0` with nonzero
derivative `c ≠ 0`, `stepDeg1C` has an absolute-value cusp at `p = 0` and is not differentiable
there. -/
theorem not_differentiableAt_stepDeg1C_zero {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) {δ1C : ℝ → ℝ} {soc0 c : ℝ}
    (hδ : HasDerivAt δ1C c soc0) (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun p : ℝ => stepDeg1C bp δ1C soc0 ![p] 0) 0 := by
  have hfun : (fun p : ℝ => stepDeg1C bp δ1C soc0 ![p] 0) =
      fun p : ℝ => |δ1C (socStep bp soc0 p) - δ1C soc0| := by
    ext p
    rw [stepDeg1C_def, socTrajectory_singleton_succ, socTrajectory_singleton_zero]
  rw [hfun]
  let g : ℝ → ℝ := fun p => δ1C (socStep bp soc0 p) - δ1C soc0
  let α : ℝ := c * (bp.deltaT / bp.nominalPower)
  have hg0 : g 0 = 0 := by simp [g]
  have hα : α ≠ 0 :=
    mul_ne_zero hc (div_ne_zero hbp.deltaT_pos.ne' hbp.nominalPower_ne_zero)
  have hg_deriv : HasDerivAt g α 0 := by
    have hs0 : socStep bp soc0 0 = soc0 := socStep_zero bp soc0
    have hcomp : HasDerivAt (fun p => δ1C (socStep bp soc0 p)) α 0 := by
      have hδ0 : HasDerivAt δ1C c (socStep bp soc0 0) := by simpa [hs0] using hδ
      exact hδ0.comp 0 (hasDerivAt_socStep bp soc0 0)
    simpa [g] using hcomp.sub_const (δ1C soc0)
  intro hdiff
  have h0_mem : g 0 = 0 := hg0
  have hpos_tend :
      Tendsto (fun t : ℝ => t⁻¹ * |g t|) (𝓝[>] 0) (𝓝 |α|) := by
    have h_eq : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * |g t| = |t⁻¹ * (g (0 + t) - g 0)| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [zero_add, hg0, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    exact continuous_abs.continuousAt.tendsto.comp
      (hg_deriv.tendsto_slope_zero_right.congr fun t => by simp [smul_eq_mul])
  have hneg_tend :
      Tendsto (fun t : ℝ => t⁻¹ * |g t|) (𝓝[<] 0) (𝓝 (-|α|)) := by
    have h_eq : ∀ᶠ t : ℝ in 𝓝[<] 0, t⁻¹ * |g t| = -|t⁻¹ * (g (0 + t) - g 0)| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t < 0 := ht
      have hinv : t⁻¹ < 0 := inv_lt_zero.mpr ht0
      rw [zero_add, hg0, sub_zero, abs_mul, abs_of_neg hinv, neg_mul, neg_neg]
    refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
    exact continuous_neg.continuousAt.tendsto.comp
      (continuous_abs.continuousAt.tendsto.comp
        (hg_deriv.tendsto_slope_zero_left.congr fun t => by simp [smul_eq_mul]))
  have hdiff_deriv : HasDerivAt (fun p : ℝ => |g p|) (deriv (fun p : ℝ => |g p|) 0) 0 :=
    hdiff.hasDerivAt
  have hR : Tendsto (fun t : ℝ => t⁻¹ * |g t|) (𝓝[>] 0) (𝓝 (deriv (fun p : ℝ => |g p|) 0)) :=
    hdiff_deriv.tendsto_slope_zero_right.congr fun t => by
      simp [g, smul_eq_mul]
  have hL : Tendsto (fun t : ℝ => t⁻¹ * |g t|) (𝓝[<] 0) (𝓝 (deriv (fun p : ℝ => |g p|) 0)) :=
    hdiff_deriv.tendsto_slope_zero_left.congr fun t => by
      simp [g, smul_eq_mul]
  have hEqR : deriv (fun p : ℝ => |g p|) 0 = |α| :=
    tendsto_nhds_unique hR hpos_tend
  have hEqL : deriv (fun p : ℝ => |g p|) 0 = -|α| :=
    tendsto_nhds_unique hL hneg_tend
  have hα0 : |α| = 0 := by linarith
  exact hα (abs_eq_zero.mp hα0)

/-- Even for linear `δ1C = id`, `stepDegradation` is not differentiable at the 1C nominal power
`p = bp.nominalPower` because `psiScaling` has a kink at C-rate `1`. -/
theorem not_differentiableAt_stepDegradation_at_nominalPower {bp : BatteryParams}
    (hbp : IsPhysicalBatteryParams bp) (soc0 : ℝ) :
    ¬ DifferentiableAt ℝ (fun p : ℝ => stepDegradation bp id soc0 ![p] 0) bp.nominalPower := by
  intro hdiff
  let p0 : ℝ := bp.nominalPower
  have hp0_pos : 0 < p0 := hbp.nominalPower_pos
  let c : ℝ := bp.deltaT / p0
  have hc_pos : 0 < c := div_pos hbp.deltaT_pos hp0_pos
  have hstep_eq : ∀ p : ℝ, 0 ≤ p →
      stepDegradation bp id soc0 ![p] 0 = (c * p) * psiScaling (p / p0) := by
    intro p hp
    rw [stepDegradation_eq_mul, stepDeg1C_def, socTrajectory_singleton_succ,
      socTrajectory_singleton_zero, socStep_def, currentRate_def]
    simp only [Matrix.cons_val_zero, id_eq]
    have hsub : soc0 + p * bp.deltaT / (bp.vNom * bp.iOneC) - soc0 = c * p := by
      simp only [c, p0, BatteryParams.nominalPower_def]
      ring
    rw [hsub, abs_of_nonneg (mul_nonneg hc_pos.le hp), abs_of_nonneg hp]
    simp [p0, BatteryParams.nominalPower_def]
  have hp0_ne : c * p0 ≠ 0 := (mul_pos hc_pos hp0_pos).ne'
  have hmul_div : HasDerivAt (fun p : ℝ => c * p) c p0 := by
    simpa using (hasDerivAt_id p0).const_mul c
  have hpsi_comp : DifferentiableAt ℝ (fun p : ℝ => psiScaling (p / p0)) p0 := by
    have hq : (fun p : ℝ => psiScaling (p / p0)) =ᶠ[𝓝 p0]
        fun p : ℝ => stepDegradation bp id soc0 ![p] 0 / (c * p) := by
      filter_upwards [eventually_gt_nhds hp0_pos] with p hp
      rw [hstep_eq p hp.le]
      have hcp : c * p ≠ 0 := (mul_pos hc_pos hp).ne'
      field_simp [hcp]
    exact hq.differentiableAt_iff.mpr (hdiff.hasDerivAt.fun_div hmul_div hp0_ne).differentiableAt
  have hpsi_at_one : DifferentiableAt ℝ psiScaling 1 := by
    have heq : (fun q : ℝ => psiScaling ((p0 * q) / p0)) = psiScaling := by
      ext q
      have hp0_ne' : p0 ≠ 0 := hp0_pos.ne'
      field_simp [hp0_ne']
    have hpsi_comp' : DifferentiableAt ℝ (fun p : ℝ => psiScaling (p / p0)) (p0 * 1) := by
      simpa using hpsi_comp
    have hdiff1 := hpsi_comp'.comp (1 : ℝ) ((differentiableAt_id).const_mul p0)
    change DifferentiableAt ℝ (fun q : ℝ => psiScaling (p0 * q / p0)) 1 at hdiff1
    rwa [heq] at hdiff1
  exact not_differentiableAt_psiScaling_one hpsi_at_one

/-- Concrete interior non-differentiability cusp inside the feasible Sony US18650V3 power box
`[-5, 5]`: starting at `soc0 = 49.8` with piecewise-linear 1C cumulative degradation
`δ1C s = s + max (s - 50) 0`, applying power `p = 1.591` (`|p| < 5`) drives `SOC_1` exactly onto
the kink `50`, rendering `totalDegradation` non-differentiable at `1.591`. -/
theorem not_differentiableAt_totalDegradation_sonyUS18650V3_interior :
    |(1591 / 1000 : ℝ)| < sonyUS18650V3Params.pMax ∧
      ¬ DifferentiableAt ℝ
        (fun p : ℝ => totalDegradation sonyUS18650V3Params (fun s => s + max (s - 50) 0)
          (249 / 5) ![p])
        (1591 / 1000) := by
  refine ⟨by norm_num, ?_⟩
  let δ : ℝ → ℝ := fun s => s + max (s - 50) 0
  let p0 : ℝ := 1591 / 1000
  have htot : (fun p : ℝ => totalDegradation sonyUS18650V3Params δ (249 / 5) ![p]) =
      fun p : ℝ => stepDegradation sonyUS18650V3Params δ (249 / 5) ![p] 0 := by
    ext p
    rw [totalDegradation_def]
    simp
  rw [htot]
  intro hdiff
  have h_eq_near : ∀ᶠ p in 𝓝 p0,
      stepDegradation sonyUS18650V3Params δ (249 / 5) ![p] 0 =
        (δ (249 / 5 + (200 / 1591 : ℝ) * p) - δ (249 / 5)) * ((200 / 1591 : ℝ) * p) := by
    filter_upwards [Ioo_mem_nhds (by norm_num [p0] : (1 : ℝ) < p0)
      (by norm_num [p0] : p0 < 5)] with p hp
    have hpos : 0 < p := by linarith [hp.1]
    have hrate_nonneg : 0 ≤ currentRate sonyUS18650V3Params p := by
      rw [currentRate_def, sonyUS18650V3Params_vNom, sonyUS18650V3Params_iOneC]
      positivity
    have hrate_lt : currentRate sonyUS18650V3Params p < 1 := by
      refine currentRate_lt_one_of_sonyUS18650V3 ?_
      rw [sonyUS18650V3Params_pMax, abs_of_pos hpos]
      exact hp.2.le
    have hpsi : psiScaling (currentRate sonyUS18650V3Params p) = (200 / 1591 : ℝ) * p := by
      rw [psiScaling_eq_of_mem_Icc hrate_nonneg hrate_lt.le, currentRate_def,
        sonyUS18650V3Params_vNom, sonyUS18650V3Params_iOneC, abs_of_pos hpos]
      ring
    have hsoc : socTrajectory sonyUS18650V3Params (249 / 5) ![p] (0 : Fin 1).succ =
        249 / 5 + (200 / 1591 : ℝ) * p := by
      rw [socTrajectory_singleton_succ, socStep_def, sonyUS18650V3Params_deltaT,
        sonyUS18650V3Params_vNom, sonyUS18650V3Params_iOneC]
      ring
    have hδ_pos : 0 ≤ δ (249 / 5 + (200 / 1591 : ℝ) * p) - δ (249 / 5) := by
      have hs : 249 / 5 ≤ 249 / 5 + (200 / 1591 : ℝ) * p := by linarith
      dsimp only [δ]
      have hmax : max (249 / 5 - 50) (0 : ℝ) ≤
          max ((249 / 5 + (200 / 1591 : ℝ) * p) - 50) 0 := by
        gcongr
      linarith
    rw [stepDegradation_eq_mul, stepDeg1C_def, socTrajectory_singleton_zero, hsoc]
    simp only [Matrix.cons_val_zero]
    rw [hpsi, abs_of_nonneg hδ_pos]
  have hδ_near :
      (fun p : ℝ => δ (249 / 5 + (200 / 1591 : ℝ) * p)) =ᶠ[𝓝 p0]
        fun p : ℝ =>
          stepDegradation sonyUS18650V3Params δ (249 / 5) ![p] 0 / ((200 / 1591 : ℝ) * p) +
            δ (249 / 5) := by
    filter_upwards [h_eq_near, eventually_gt_nhds (by norm_num [p0] : (0 : ℝ) < p0)] with p hp hpos
    rw [hp]
    have hden : (200 / 1591 : ℝ) * p ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hcomp_diff : DifferentiableAt ℝ (fun p : ℝ => δ (249 / 5 + (200 / 1591 : ℝ) * p)) p0 := by
    refine hδ_near.differentiableAt_iff.mpr ?_
    have hlin : HasDerivAt (fun p : ℝ => (200 / 1591 : ℝ) * p) (200 / 1591 : ℝ) p0 := by
      simpa using (hasDerivAt_id p0).const_mul (200 / 1591 : ℝ)
    exact (hdiff.hasDerivAt.fun_div hlin (by norm_num [p0])).differentiableAt.add_const _
  have hδ_diff50 : DifferentiableAt ℝ δ 50 := by
    have hlin : DifferentiableAt ℝ (fun s : ℝ => (s - 249 / 5) * (1591 / 200 : ℝ)) 50 :=
      ((differentiableAt_id).sub_const _).mul_const _
    have hval : (50 - 249 / 5) * (1591 / 200 : ℝ) = p0 := by norm_num [p0]
    have hcomp' : DifferentiableAt ℝ (fun p : ℝ => δ (249 / 5 + (200 / 1591 : ℝ) * p))
        ((50 - 249 / 5) * (1591 / 200 : ℝ)) := by
      rwa [hval]
    have hinv := hcomp'.comp (50 : ℝ) hlin
    have heq : (fun s : ℝ => δ (249 / 5 + (200 / 1591 : ℝ) * ((s - 249 / 5) * (1591 / 200 : ℝ)))) =
        δ := by
      ext s
      ring_nf
    change DifferentiableAt ℝ (fun s : ℝ =>
      δ (249 / 5 + (200 / 1591 : ℝ) * ((s - 249 / 5) * (1591 / 200 : ℝ)))) 50 at hinv
    rwa [heq] at hinv
  have hmax_diff0 : DifferentiableAt ℝ (fun x : ℝ => max x (0 : ℝ)) 0 := by
    have hlin : DifferentiableAt ℝ (fun x : ℝ => x + 50) 0 := (differentiableAt_id).add_const 50
    have hδ50' : DifferentiableAt ℝ δ (0 + 50) := by simpa using hδ_diff50
    have hshift := hδ50'.comp (0 : ℝ) hlin
    have hsub := hshift.sub hlin
    have heq : (fun x : ℝ => δ (x + 50) - (x + 50)) = fun x : ℝ => max x (0 : ℝ) := by
      ext x
      simp [δ]
    change DifferentiableAt ℝ (fun x : ℝ => δ (x + 50) - (x + 50)) 0 at hsub
    rwa [heq] at hsub
  have habs_diff0 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have heq : (fun x : ℝ => 2 * max x (0 : ℝ) - x) = (abs : ℝ → ℝ) := by
      ext x
      rcases le_total x 0 with hx | hx
      · simp [max_eq_right hx, abs_of_nonpos hx]
      · simp [max_eq_left hx, abs_of_nonneg hx]
        ring
    rw [← heq]
    exact (hmax_diff0.const_mul 2).sub differentiableAt_id
  exact not_differentiableAt_abs_zero habs_diff0

end NonDifferentiability

/-! ### 2. Quadratic Constraint Penalty and Courant Convergence -/

section QuadraticPenalty

/-- Per-step quadratic constraint violation penalty at step `t`:
`max(SOC_t - 100, 0)^2 + min(SOC_t, 0)^2 + max(|P_t^b| - P^{b,\max}, 0)^2`. -/
noncomputable def stepQuadPenalty (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) : ℝ :=
  max (socTrajectory bp soc0 P t.succ - 100) 0 ^ 2 +
    min (socTrajectory bp soc0 P t.succ) 0 ^ 2 +
    max (|P t| - bp.pMax) 0 ^ 2

lemma stepQuadPenalty_def (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) :
    stepQuadPenalty bp soc0 P t =
      max (socTrajectory bp soc0 P t.succ - 100) 0 ^ 2 +
        min (socTrajectory bp soc0 P t.succ) 0 ^ 2 +
        max (|P t| - bp.pMax) 0 ^ 2 := by rfl

/-- Total quadratic constraint penalty `p_q(P)` summed across all steps `t : Fin T`. -/
noncomputable def quadPenalty (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, stepQuadPenalty bp soc0 P t

lemma quadPenalty_def (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (P : Fin T → ℝ) :
    quadPenalty bp soc0 P = ∑ t : Fin T, stepQuadPenalty bp soc0 P t := by rfl

/-- Twelve-interval (`T = 12`) quadratic constraint penalty specialization. -/
noncomputable def quadPenalty12 (bp : BatteryParams) (soc0 : ℝ) (P : Fin 12 → ℝ) : ℝ :=
  quadPenalty bp soc0 P

lemma quadPenalty12_def (bp : BatteryParams) (soc0 : ℝ) (P : Fin 12 → ℝ) :
    quadPenalty12 bp soc0 P = quadPenalty bp soc0 P := by rfl

/-- Unconstrained penalized objective `f(P) + ρ * p_q(P)`. -/
noncomputable def penalizedObjective {T : ℕ} (f : (Fin T → ℝ) → ℝ) (bp : BatteryParams)
    (soc0 ρ : ℝ) (P : Fin T → ℝ) : ℝ :=
  f P + ρ * quadPenalty bp soc0 P

@[grind =]
lemma penalizedObjective_def {T : ℕ} (f : (Fin T → ℝ) → ℝ) (bp : BatteryParams)
    (soc0 ρ : ℝ) (P : Fin T → ℝ) :
    penalizedObjective f bp soc0 ρ P = f P + ρ * quadPenalty bp soc0 P := by rfl

/-- Each per-step quadratic penalty term is nonnegative. -/
theorem stepQuadPenalty_nonneg (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) : 0 ≤ stepQuadPenalty bp soc0 P t := by
  rw [stepQuadPenalty_def bp]
  positivity

/-- The total quadratic constraint penalty `p_q(P)` is unconditionally nonnegative. -/
@[simp]
theorem quadPenalty_nonneg (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) : 0 ≤ quadPenalty bp soc0 P := by
  rw [quadPenalty_def]
  exact Finset.sum_nonneg fun t _ => stepQuadPenalty_nonneg bp soc0 P t

/-- A per-step quadratic penalty vanishes if and only if step `t` satisfies both power and SOC
bounds. -/
theorem stepQuadPenalty_eq_zero_iff (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) :
    stepQuadPenalty bp soc0 P t = 0 ↔
      |P t| ≤ bp.pMax ∧
        (0 ≤ socTrajectory bp soc0 P t.succ ∧ socTrajectory bp soc0 P t.succ ≤ 100) := by
  rw [stepQuadPenalty_def]
  have h1 : 0 ≤ max (socTrajectory bp soc0 P t.succ - 100) 0 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ min (socTrajectory bp soc0 P t.succ) 0 ^ 2 := sq_nonneg _
  have h3 : 0 ≤ max (|P t| - bp.pMax) 0 ^ 2 := sq_nonneg _
  constructor
  · intro h
    have hz1 : max (socTrajectory bp soc0 P t.succ - 100) 0 ^ 2 = 0 := by linarith
    have hz2 : min (socTrajectory bp soc0 P t.succ) 0 ^ 2 = 0 := by linarith
    have hz3 : max (|P t| - bp.pMax) 0 ^ 2 = 0 := by linarith
    have hm1 : max (socTrajectory bp soc0 P t.succ - 100) 0 ≤ 0 :=
      (sq_eq_zero_iff.mp hz1).le
    have hm2 : 0 ≤ min (socTrajectory bp soc0 P t.succ) 0 :=
      (sq_eq_zero_iff.mp hz2).ge
    have hm3 : max (|P t| - bp.pMax) 0 ≤ 0 :=
      (sq_eq_zero_iff.mp hz3).le
    refine ⟨?_, ?_, ?_⟩
    · linarith [le_max_left (|P t| - bp.pMax) 0]
    · exact hm2.trans (min_le_left _ _)
    · linarith [le_max_left (socTrajectory bp soc0 P t.succ - 100) 0]
  · rintro ⟨hp, hs0, hs100⟩
    have hm1 : max (socTrajectory bp soc0 P t.succ - 100) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hs100)
    have hm2 : min (socTrajectory bp soc0 P t.succ) 0 = 0 :=
      min_eq_right hs0
    have hm3 : max (|P t| - bp.pMax) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hp)
    rw [hm1, hm2, hm3]
    norm_num

/-- Exact feasibility characterization: `p_q(P) = 0` if and only if `P` is a feasible battery
schedule. -/
theorem quadPenalty_eq_zero_iff (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) : quadPenalty bp soc0 P = 0 ↔ IsScheduleFeasible bp soc0 P := by
  rw [quadPenalty_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun t _ => stepQuadPenalty_nonneg bp soc0 P t),
    isScheduleFeasible_iff, isPowerFeasible_iff, isSocFeasible_iff]
  simp only [Finset.mem_univ, forall_true_left, stepQuadPenalty_eq_zero_iff]
  constructor
  · intro h
    exact ⟨fun t => (h t).1, fun t => (h t).2⟩
  · rintro ⟨hp, hs⟩ t
    exact ⟨hp t, hs t⟩

private lemma convexOn_max_zero_sq : ConvexOn ℝ Set.univ (fun u : ℝ => max u 0 ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hmax : max (a • x + b • y) 0 ≤ a * max x 0 + b * max y 0 := by
    simp only [smul_eq_mul]
    refine max_le ?_ ?_
    · have hx : x ≤ max x 0 := le_max_left _ _
      have hy : y ≤ max y 0 := le_max_left _ _
      nlinarith
    · have hx0 : 0 ≤ max x 0 := le_max_right _ _
      have hy0 : 0 ≤ max y 0 := le_max_right _ _
      nlinarith
  have hpos_lhs : 0 ≤ max (a • x + b • y) 0 := le_max_right _ _
  have hsq : max (a • x + b • y) 0 ^ 2 ≤ (a * max x 0 + b * max y 0) ^ 2 := by
    nlinarith
  have hsq_conv : (a * max x 0 + b * max y 0) ^ 2 ≤ a * max x 0 ^ 2 + b * max y 0 ^ 2 := by
    have h := (Even.convexOn_pow (n := 2) (by decide : Even 2)).2 (Set.mem_univ (max x 0))
      (Set.mem_univ (max y 0)) ha hb hab
    simpa [smul_eq_mul] using h
  exact hsq.trans hsq_conv

private lemma convexOn_max_zero_sq_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x => max (g x) 0 ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hgxy : g (a • x + b • y) ≤ a * g x + b * g y := by
    simpa [smul_eq_mul] using hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hmono : max (g (a • x + b • y)) 0 ^ 2 ≤ max (a * g x + b * g y) 0 ^ 2 := by
    have hle : max (g (a • x + b • y)) 0 ≤ max (a * g x + b * g y) 0 := max_le_max_right 0 hgxy
    have h0 : 0 ≤ max (g (a • x + b • y)) 0 := le_max_right _ _
    nlinarith
  have hconv := convexOn_max_zero_sq.2 (Set.mem_univ (g x)) (Set.mem_univ (g y)) ha hb hab
  simp only [smul_eq_mul] at hconv
  exact hmono.trans hconv

private lemma convexOn_finsetSum {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
      have hsub : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i) :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ha_conv := hf a (Finset.mem_insert_self a s)
      have ih_conv := ih hsub
      have hadd := ha_conv.add ih_conv
      have heq : (fun x => ∑ i ∈ insert a s, f i x) =
          (fun x => f a x) + (fun x => ∑ i ∈ s, f i x) := by
        ext x
        simp [Finset.sum_insert ha]
      rwa [heq]

/-- Each per-step quadratic penalty is convex on the schedule space `Fin T → ℝ`. -/
theorem convexOn_stepQuadPenalty (bp : BatteryParams) (soc0 : ℝ) {T : ℕ} (t : Fin T) :
    ConvexOn ℝ Set.univ (fun P : Fin T → ℝ => stepQuadPenalty bp soc0 P t) := by
  have h_soc_aff : ∀ c : ℝ, ConvexOn ℝ Set.univ
      (fun P : Fin T → ℝ => socTrajectory bp soc0 P t.succ - c) := by
    intro c
    refine ⟨convex_univ, fun P _ Q _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul, socTrajectory_convexComb bp soc0 a b hab P Q t.succ]
    have heq : a * socTrajectory bp soc0 P t.succ + b * socTrajectory bp soc0 Q t.succ - c =
        a * (socTrajectory bp soc0 P t.succ - c) + b * (socTrajectory bp soc0 Q t.succ - c) := by
      linear_combination c * hab
    exact heq.le
  have h_neg_soc : ConvexOn ℝ Set.univ (fun P : Fin T → ℝ => -socTrajectory bp soc0 P t.succ) := by
    refine ⟨convex_univ, fun P _ Q _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul, socTrajectory_convexComb bp soc0 a b hab P Q t.succ]
    linarith
  have h_abs : ConvexOn ℝ Set.univ (fun P : Fin T → ℝ => |P t| - bp.pMax) := by
    refine ⟨convex_univ, fun P _ Q _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have habs : |a * P t + b * Q t| ≤ a * |P t| + b * |Q t| := by
      calc |a * P t + b * Q t|
        _ ≤ |a * P t| + |b * Q t| := abs_add_le _ _
        _ = a * |P t| + b * |Q t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linear_combination habs + bp.pMax * hab
  have h1 := convexOn_max_zero_sq_comp (h_soc_aff 100)
  have h2 := convexOn_max_zero_sq_comp h_neg_soc
  have h3 := convexOn_max_zero_sq_comp h_abs
  have hsum := (h1.add h2).add h3
  have hfun : (fun P : Fin T → ℝ => stepQuadPenalty bp soc0 P t) =
      ((fun P : Fin T → ℝ => max (socTrajectory bp soc0 P t.succ - 100) 0 ^ 2) +
        (fun P : Fin T → ℝ => max (-socTrajectory bp soc0 P t.succ) 0 ^ 2)) +
        (fun P : Fin T → ℝ => max (|P t| - bp.pMax) 0 ^ 2) := by
    ext P
    rw [stepQuadPenalty_def]
    simp only [Pi.add_apply]
    have hmin : min (socTrajectory bp soc0 P t.succ) 0 ^ 2 =
        max (-socTrajectory bp soc0 P t.succ) 0 ^ 2 := by
      rcases le_total (socTrajectory bp soc0 P t.succ) 0 with h | h
      · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr h), neg_sq]
      · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr h)]
    rw [hmin]
  rwa [hfun]

/-- The total quadratic constraint penalty `quadPenalty` is globally convex on `Fin T → ℝ`. -/
theorem convexOn_quadPenalty (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) :
    ConvexOn ℝ Set.univ (quadPenalty bp soc0 (T := T)) := by
  have heq : (quadPenalty bp soc0 (T := T)) =
      fun P : Fin T → ℝ => ∑ t : Fin T, stepQuadPenalty bp soc0 P t := by
    ext P
    rw [quadPenalty_def]
  rw [heq]
  exact convexOn_finsetSum Finset.univ fun t _ => convexOn_stepQuadPenalty bp soc0 t

/-- Continuity of `quadPenalty` on `Fin T → ℝ`. -/
theorem continuous_quadPenalty (bp : BatteryParams) (soc0 : ℝ) (T : ℕ) :
    Continuous (quadPenalty bp soc0 (T := T)) := by
  have heq : (quadPenalty bp soc0 (T := T)) =
      fun P : Fin T → ℝ => ∑ t : Fin T, stepQuadPenalty bp soc0 P t := by
    ext P
    rw [quadPenalty_def]
  rw [heq]
  refine continuous_finsetSum _ fun t _ => ?_
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · exact ((continuous_socTrajectory bp soc0 t.succ).sub continuous_const |>.max
      continuous_const).pow 2
  · exact ((continuous_socTrajectory bp soc0 t.succ).min continuous_const).pow 2
  · exact (((continuous_abs.comp (continuous_apply t)).sub continuous_const).max
      continuous_const).pow 2

/-- Coordinatewise coercivity bound: `|P t| - P^{b,\max} ≤ √(quadPenalty bp soc0 P)` for every
step `t : Fin T`. -/
theorem abs_sub_pMax_le_sqrt_quadPenalty (bp : BatteryParams) (soc0 : ℝ) {T : ℕ}
    (P : Fin T → ℝ) (t : Fin T) :
    |P t| - bp.pMax ≤ Real.sqrt (quadPenalty bp soc0 P) := by
  have hsingle : max (|P t| - bp.pMax) 0 ^ 2 ≤ quadPenalty bp soc0 P := by
    have hstep : max (|P t| - bp.pMax) 0 ^ 2 ≤ stepQuadPenalty bp soc0 P t := by
      rw [stepQuadPenalty_def]
      have h1 : 0 ≤ max (socTrajectory bp soc0 P t.succ - 100) 0 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ min (socTrajectory bp soc0 P t.succ) 0 ^ 2 := sq_nonneg _
      linarith
    have hsum : stepQuadPenalty bp soc0 P t ≤ quadPenalty bp soc0 P := by
      rw [quadPenalty_def]
      exact Finset.single_le_sum (fun s _ => stepQuadPenalty_nonneg bp soc0 P s) (Finset.mem_univ t)
    exact hstep.trans hsum
  have hsqrt : max (|P t| - bp.pMax) 0 ≤ Real.sqrt (quadPenalty bp soc0 P) := by
    calc max (|P t| - bp.pMax) 0
      _ = Real.sqrt (max (|P t| - bp.pMax) 0 ^ 2) := (Real.sqrt_sq (le_max_right _ _)).symm
      _ ≤ Real.sqrt (quadPenalty bp soc0 P) := Real.sqrt_le_sqrt hsingle
  exact (le_max_left _ _).trans hsqrt

/-- Every sublevel set `{P | quadPenalty bp soc0 P ≤ M}` is compact in `Fin T → ℝ`. -/
theorem isCompact_sublevel_quadPenalty (bp : BatteryParams) (soc0 M : ℝ) (T : ℕ) :
    IsCompact {P : Fin T → ℝ | quadPenalty bp soc0 P ≤ M} := by
  let R : ℝ := max (bp.pMax + Real.sqrt (max M 0)) 0
  have hbox : IsCompact (Set.univ.pi fun _ : Fin T => Set.Icc (-R) R) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed {P : Fin T → ℝ | quadPenalty bp soc0 P ≤ M} :=
    isClosed_le (continuous_quadPenalty bp soc0 T) continuous_const
  refine hbox.of_isClosed_subset hclosed ?_
  intro P hP t _
  have hp_le := abs_sub_pMax_le_sqrt_quadPenalty bp soc0 P t
  have hsqrt_le : Real.sqrt (quadPenalty bp soc0 P) ≤ Real.sqrt (max M 0) :=
    Real.sqrt_le_sqrt (hP.trans (le_max_left M 0))
  have habs : |P t| ≤ R := by
    calc |P t|
      _ ≤ bp.pMax + Real.sqrt (quadPenalty bp soc0 P) := by linarith
      _ ≤ bp.pMax + Real.sqrt (max M 0) := by linarith
      _ ≤ R := le_max_left _ _
  exact abs_le.mp habs

/-- On the feasible schedule set, the penalized objective agrees identically with `f`. -/
theorem penalizedObjective_eq_of_mem_feasibleScheduleSet {T : ℕ} (f : (Fin T → ℝ) → ℝ)
    (bp : BatteryParams) (soc0 ρ : ℝ) {P : Fin T → ℝ}
    (hP : P ∈ feasibleScheduleSet bp soc0 T) :
    penalizedObjective f bp soc0 ρ P = f P := by
  rw [penalizedObjective_def,
    (quadPenalty_eq_zero_iff bp soc0 P).mpr ((mem_feasibleScheduleSet_iff bp soc0 T P).mp hP),
    mul_zero, add_zero]

/-- Courant penalty monotonicity of constraint violation: if `P₁` minimizes `f + ρ₁ p_q` and `P₂`
minimizes `f + ρ₂ p_q` on `U` with `ρ₁ < ρ₂`, then `p_q(P₂) ≤ p_q(P₁)`. -/
theorem courant_penalty_quadPenalty_antitone {T : ℕ} {f : (Fin T → ℝ) → ℝ}
    {bp : BatteryParams} {soc0 ρ₁ ρ₂ : ℝ} {U : Set (Fin T → ℝ)} {P₁ P₂ : Fin T → ℝ}
    (h1U : P₁ ∈ U) (h2U : P₂ ∈ U)
    (hmin1 : IsMinOn (penalizedObjective f bp soc0 ρ₁) U P₁)
    (hmin2 : IsMinOn (penalizedObjective f bp soc0 ρ₂) U P₂) (hρ : ρ₁ < ρ₂) :
    quadPenalty bp soc0 P₂ ≤ quadPenalty bp soc0 P₁ := by
  have hle1 : f P₁ + ρ₁ * quadPenalty bp soc0 P₁ ≤ f P₂ + ρ₁ * quadPenalty bp soc0 P₂ := by
    simpa [penalizedObjective_def] using hmin1 h2U
  have hle2 : f P₂ + ρ₂ * quadPenalty bp soc0 P₂ ≤ f P₁ + ρ₂ * quadPenalty bp soc0 P₁ := by
    simpa [penalizedObjective_def] using hmin2 h1U
  have hdiff : (ρ₂ - ρ₁) * quadPenalty bp soc0 P₂ ≤ (ρ₂ - ρ₁) * quadPenalty bp soc0 P₁ := by
    linarith
  have hpos : 0 < ρ₂ - ρ₁ := sub_pos.mpr hρ
  exact le_of_mul_le_mul_left hdiff hpos

/-- Courant penalty monotonicity of the base objective: under `0 ≤ ρ₁ < ρ₂`, the unpenalized
objective satisfies `f(P₁) ≤ f(P₂)`. -/
theorem courant_penalty_obj_monotone {T : ℕ} {f : (Fin T → ℝ) → ℝ}
    {bp : BatteryParams} {soc0 ρ₁ ρ₂ : ℝ} {U : Set (Fin T → ℝ)} {P₁ P₂ : Fin T → ℝ}
    (h1U : P₁ ∈ U) (h2U : P₂ ∈ U)
    (hmin1 : IsMinOn (penalizedObjective f bp soc0 ρ₁) U P₁)
    (hmin2 : IsMinOn (penalizedObjective f bp soc0 ρ₂) U P₂) (hρ1 : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂) :
    f P₁ ≤ f P₂ := by
  have hq : quadPenalty bp soc0 P₂ ≤ quadPenalty bp soc0 P₁ :=
    courant_penalty_quadPenalty_antitone h1U h2U hmin1 hmin2 hρ
  have hle1 : f P₁ + ρ₁ * quadPenalty bp soc0 P₁ ≤ f P₂ + ρ₁ * quadPenalty bp soc0 P₂ := by
    simpa [penalizedObjective_def] using hmin1 h2U
  have hmul : ρ₁ * quadPenalty bp soc0 P₂ ≤ ρ₁ * quadPenalty bp soc0 P₁ :=
    mul_le_mul_of_nonneg_left hq hρ1
  linarith

/-- If `P*` is feasible in `U` and `Pρ` minimizes `f + ρ p_q` on `U`, then
`f(Pρ) ≤ penalizedObjective f ρ Pρ ≤ f(P*)` whenever `0 ≤ ρ`. -/
theorem courant_penalty_optimal_le {T : ℕ} {f : (Fin T → ℝ) → ℝ}
    {bp : BatteryParams} {soc0 ρ : ℝ} {U : Set (Fin T → ℝ)} {Pρ Pstar : Fin T → ℝ}
    (hPstar_U : Pstar ∈ U) (hPstar_feas : Pstar ∈ feasibleScheduleSet bp soc0 T)
    (hmin : IsMinOn (penalizedObjective f bp soc0 ρ) U Pρ) (hρ : 0 ≤ ρ) :
    f Pρ ≤ penalizedObjective f bp soc0 ρ Pρ ∧
      penalizedObjective f bp soc0 ρ Pρ ≤ f Pstar := by
  have hq_nonneg : 0 ≤ ρ * quadPenalty bp soc0 Pρ :=
    mul_nonneg hρ (quadPenalty_nonneg bp soc0 Pρ)
  have h1 : f Pρ ≤ penalizedObjective f bp soc0 ρ Pρ := by
    rw [penalizedObjective_def]
    linarith
  have h2 : penalizedObjective f bp soc0 ρ Pρ ≤ f Pstar := by
    calc penalizedObjective f bp soc0 ρ Pρ
      _ ≤ penalizedObjective f bp soc0 ρ Pstar := hmin hPstar_U
      _ = f Pstar := penalizedObjective_eq_of_mem_feasibleScheduleSet f bp soc0 ρ hPstar_feas
  exact ⟨h1, h2⟩

/-- Courant quadratic penalty convergence theorem: if `ρ k → +∞`, each `P_seq k` minimizes
`f + (ρ k) * p_q` on a closed set `U` containing a feasible schedule, and `P*` is a cluster point
of `P_seq`, then `P*` is feasible and globally minimizes `f` on `feasibleScheduleSet bp soc0 T ∩ U`,
with `quadPenalty bp soc0 (P_seq k) → 0` and `penalizedObjective f (ρ k) (P_seq k) → f P*`. -/
theorem courant_penalty_clusterPt_isMinOn {T : ℕ} {f : (Fin T → ℝ) → ℝ}
    (hf : Continuous f) {bp : BatteryParams} {soc0 : ℝ} {U : Set (Fin T → ℝ)}
    (hU_closed : IsClosed U) (hU_feas : (feasibleScheduleSet bp soc0 T ∩ U).Nonempty)
    {ρ : ℕ → ℝ} (hρ_top : Tendsto ρ atTop atTop) {P_seq : ℕ → Fin T → ℝ}
    (hP_mem : ∀ k, P_seq k ∈ U)
    (hP_min : ∀ k, IsMinOn (penalizedObjective f bp soc0 (ρ k)) U (P_seq k))
    {Pstar : Fin T → ℝ} (hclust : MapClusterPt Pstar atTop P_seq) :
    Pstar ∈ feasibleScheduleSet bp soc0 T ∩ U ∧
      IsMinOn f (feasibleScheduleSet bp soc0 T ∩ U) Pstar ∧
      Tendsto (fun k => quadPenalty bp soc0 (P_seq k)) atTop (𝓝 0) ∧
      Tendsto (fun k => penalizedObjective f bp soc0 (ρ k) (P_seq k)) atTop (𝓝 (f Pstar)) := by
  obtain ⟨φ, hφ_mono, hφ_tend⟩ := hclust.tendsto_subseq
  have hPstar_U : Pstar ∈ U :=
    hU_closed.mem_of_tendsto hφ_tend (Eventually.of_forall fun n => hP_mem (φ n))
  obtain ⟨P0, hP0_feas, hP0_U⟩ := hU_feas
  have h_eventually_nonneg : ∀ᶠ k in atTop, 0 ≤ ρ k :=
    hρ_top.eventually_ge_atTop 0
  have h_sub_nonneg : ∀ᶠ n in atTop, 0 ≤ ρ (φ n) :=
    (hρ_top.comp hφ_mono.tendsto_atTop).eventually_ge_atTop 0
  have h_bound_sub : ∀ᶠ n in atTop,
      f (P_seq (φ n)) + ρ (φ n) * quadPenalty bp soc0 (P_seq (φ n)) ≤ f P0 := by
    filter_upwards [h_sub_nonneg] with n hn
    exact (courant_penalty_optimal_le hP0_U hP0_feas (hP_min (φ n)) hn).2
  have h_f_sub_tend : Tendsto (fun n => f (P_seq (φ n))) atTop (𝓝 (f Pstar)) :=
    hf.continuousAt.tendsto.comp hφ_tend
  have h_q_sub_zero : Tendsto (fun n => quadPenalty bp soc0 (P_seq (φ n))) atTop (𝓝 0) := by
    have hq_nonneg : ∀ n, 0 ≤ quadPenalty bp soc0 (P_seq (φ n)) :=
      fun n => quadPenalty_nonneg bp soc0 (P_seq (φ n))
    have h_upper : ∀ᶠ n in atTop,
        0 ≤ quadPenalty bp soc0 (P_seq (φ n)) ∧
          quadPenalty bp soc0 (P_seq (φ n)) ≤ (f P0 - f (P_seq (φ n)) + 1) / ρ (φ n) := by
      have hρ1 : ∀ᶠ n in atTop, 1 ≤ ρ (φ n) :=
        (hρ_top.comp hφ_mono.tendsto_atTop).eventually_ge_atTop 1
      filter_upwards [h_bound_sub, hρ1] with n hn hρn
      refine ⟨hq_nonneg n, ?_⟩
      have hρ_pos : 0 < ρ (φ n) := by linarith
      rw [le_div_iff₀ hρ_pos]
      linarith
    have h_div_tend : Tendsto (fun n => (f P0 - f (P_seq (φ n)) + 1) / ρ (φ n)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n => f P0 - f (P_seq (φ n)) + 1) atTop (𝓝 (f P0 - f Pstar + 1)) :=
        ((tendsto_const_nhds.sub h_f_sub_tend).add tendsto_const_nhds)
      exact hnum.div_atTop (hρ_top.comp hφ_mono.tendsto_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_div_tend
      (Eventually.of_forall fun n => hq_nonneg n)
      (h_upper.mono fun n hn => hn.2)
  have h_q_sub_lim : Tendsto (fun n => quadPenalty bp soc0 (P_seq (φ n))) atTop
      (𝓝 (quadPenalty bp soc0 Pstar)) :=
    (continuous_quadPenalty bp soc0 T).continuousAt.tendsto.comp hφ_tend
  have hq_Pstar_zero : quadPenalty bp soc0 Pstar = 0 :=
    tendsto_nhds_unique h_q_sub_lim h_q_sub_zero
  have hPstar_feas : Pstar ∈ feasibleScheduleSet bp soc0 T :=
    (mem_feasibleScheduleSet_iff bp soc0 T Pstar).mpr
      ((quadPenalty_eq_zero_iff bp soc0 Pstar).mp hq_Pstar_zero)
  have hPstar_min : IsMinOn f (feasibleScheduleSet bp soc0 T ∩ U) Pstar := by
    rintro Q ⟨hQ_feas, hQ_U⟩
    have hle_sub : ∀ᶠ n in atTop, f (P_seq (φ n)) ≤ f Q := by
      filter_upwards [h_sub_nonneg] with n hn
      have hopt := courant_penalty_optimal_le hQ_U hQ_feas (hP_min (φ n)) hn
      exact hopt.1.trans hopt.2
    exact le_of_tendsto_of_tendsto h_f_sub_tend tendsto_const_nhds hle_sub
  have h_q_all_zero : Tendsto (fun k => quadPenalty bp soc0 (P_seq k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_q_sub_zero) ε hε
    have hρ_gt : ∀ᶠ k in atTop, ρ (φ N) < ρ k :=
      hρ_top.eventually_gt_atTop (ρ (φ N))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hρ_gt
    refine ⟨max K (φ N), fun k hk => ?_⟩
    have hle_N : quadPenalty bp soc0 (P_seq (φ N)) < ε := by
      have := hN N le_rfl
      simpa [Real.dist_eq, abs_of_nonneg (quadPenalty_nonneg bp soc0 (P_seq (φ N)))] using this
    rcases eq_or_lt_of_le (le_trans (le_max_right K (φ N)) hk) with h_eq | _
    · rw [← h_eq]
      simpa [Real.dist_eq, abs_of_nonneg (quadPenalty_nonneg bp soc0 (P_seq (φ N)))] using hle_N
    · have hρk : ρ (φ N) < ρ k := hK k (le_trans (le_max_left K (φ N)) hk)
      have hq_le := courant_penalty_quadPenalty_antitone (hP_mem (φ N)) (hP_mem k)
        (hP_min (φ N)) (hP_min k) hρk
      have hq_nonneg_k := quadPenalty_nonneg bp soc0 (P_seq k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_nonneg_k]
      exact hq_le.trans_lt hle_N
  have h_pen_tend : Tendsto (fun k => penalizedObjective f bp soc0 (ρ k) (P_seq k)) atTop
      (𝓝 (f Pstar)) := by
    have h_sub_pen_tend :
        Tendsto (fun n => penalizedObjective f bp soc0 (ρ (φ n)) (P_seq (φ n))) atTop
          (𝓝 (f Pstar)) := by
      have h_le : ∀ᶠ n in atTop,
          f (P_seq (φ n)) ≤ penalizedObjective f bp soc0 (ρ (φ n)) (P_seq (φ n)) ∧
            penalizedObjective f bp soc0 (ρ (φ n)) (P_seq (φ n)) ≤ f Pstar := by
        filter_upwards [h_sub_nonneg] with n hn
        exact courant_penalty_optimal_le hPstar_U hPstar_feas (hP_min (φ n)) hn
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_f_sub_tend tendsto_const_nhds
        (h_le.mono fun _ h => h.1) (h_le.mono fun _ h => h.2)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h_sub_pen_tend) ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hρ_top.eventually_ge_atTop (max 0 (ρ (φ N))))
    refine ⟨max K (φ N), fun k hk => ?_⟩
    have hρk0 : 0 ≤ ρ k := le_trans (le_max_left 0 _) (hK k (le_trans (le_max_left K (φ N)) hk))
    have hρNk : ρ (φ N) ≤ ρ k :=
      le_trans (le_max_right 0 _) (hK k (le_trans (le_max_left K (φ N)) hk))
    have hlow : penalizedObjective f bp soc0 (ρ (φ N)) (P_seq (φ N)) ≤
        penalizedObjective f bp soc0 (ρ k) (P_seq k) := by
      have h1 : penalizedObjective f bp soc0 (ρ (φ N)) (P_seq (φ N)) ≤
          penalizedObjective f bp soc0 (ρ (φ N)) (P_seq k) := hP_min (φ N) (hP_mem k)
      have h2 : penalizedObjective f bp soc0 (ρ (φ N)) (P_seq k) ≤
          penalizedObjective f bp soc0 (ρ k) (P_seq k) := by
        rw [penalizedObjective_def, penalizedObjective_def]
        have hq := quadPenalty_nonneg bp soc0 (P_seq k)
        nlinarith
      exact h1.trans h2
    have hhigh : penalizedObjective f bp soc0 (ρ k) (P_seq k) ≤ f Pstar :=
      (courant_penalty_optimal_le hPstar_U hPstar_feas (hP_min k) hρk0).2
    have hN_dist := hN N le_rfl
    have hN_low : f Pstar - ε < penalizedObjective f bp soc0 (ρ (φ N)) (P_seq (φ N)) := by
      rw [Real.dist_eq, abs_sub_lt_iff] at hN_dist
      linarith
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  exact ⟨⟨hPstar_feas, hPstar_U⟩, hPstar_min, h_q_all_zero, h_pen_tend⟩

/-- Automatic existence of a global minimizer on `feasibleScheduleSet bp soc0 T` as a cluster point
of penalized unconstrained minimizers whenever `f` is continuous and bounded below on `ℝ^T` (and
`feasibleScheduleSet` is nonempty). -/
theorem exists_clusterPt_courant_penalty_isMinOn {T : ℕ} {f : (Fin T → ℝ) → ℝ}
    (hf : Continuous f) (hbdd : BddBelow (Set.range f)) {bp : BatteryParams} {soc0 : ℝ}
    (hfeas : (feasibleScheduleSet bp soc0 T).Nonempty) {ρ : ℕ → ℝ}
    (hρ_pos : ∀ k, 0 < ρ k) (hρ_top : Tendsto ρ atTop atTop)
    {P_seq : ℕ → Fin T → ℝ}
    (hP_min : ∀ k, IsMinOn (penalizedObjective f bp soc0 (ρ k)) Set.univ (P_seq k)) :
    ∃ Pstar ∈ feasibleScheduleSet bp soc0 T,
      MapClusterPt Pstar atTop P_seq ∧
      IsMinOn f (feasibleScheduleSet bp soc0 T) Pstar ∧
      Tendsto (fun k => quadPenalty bp soc0 (P_seq k)) atTop (𝓝 0) ∧
      Tendsto (fun k => penalizedObjective f bp soc0 (ρ k) (P_seq k)) atTop (𝓝 (f Pstar)) := by
  obtain ⟨P0, hP0_feas⟩ := hfeas
  obtain ⟨m, hm⟩ := hbdd
  have hm_all : ∀ P, m ≤ f P := fun P => hm ⟨P, rfl⟩
  have hrho0 : ∃ r0 > 0, ∀ k, r0 ≤ ρ k := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hρ_top.eventually_ge_atTop (ρ 0))
    let S : Finset ℕ := Finset.range (N + 1)
    have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    refine ⟨S.inf' hS ρ, ?_, ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff hS]
      intro j _
      exact hρ_pos j
    · intro k
      rcases le_or_gt k N with hk | hk
      · exact Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      · exact (Finset.inf'_le ρ (Finset.mem_range.mpr (Nat.succ_pos N))).trans (hN k hk.le)
  obtain ⟨r0, hr0_pos, hr0⟩ := hrho0
  let M : ℝ := (f P0 - m) / r0
  have h_in_sublevel : ∀ k, P_seq k ∈ {P : Fin T → ℝ | quadPenalty bp soc0 P ≤ M} := by
    intro k
    have hopt := courant_penalty_optimal_le (Set.mem_univ P0) hP0_feas (hP_min k) (hρ_pos k).le
    have h1 : f (P_seq k) + ρ k * quadPenalty bp soc0 (P_seq k) ≤ f P0 := by
      simpa [penalizedObjective_def] using hopt.2
    have h2 : r0 * quadPenalty bp soc0 (P_seq k) ≤ ρ k * quadPenalty bp soc0 (P_seq k) :=
      mul_le_mul_of_nonneg_right (hr0 k) (quadPenalty_nonneg bp soc0 (P_seq k))
    have h3 : r0 * quadPenalty bp soc0 (P_seq k) ≤ f P0 - m := by
      linarith [hm_all (P_seq k)]
    change quadPenalty bp soc0 (P_seq k) ≤ M
    exact (le_div_iff₀ hr0_pos).mpr (by linarith)
  have hcomp : IsCompact {P : Fin T → ℝ | quadPenalty bp soc0 P ≤ M} :=
    isCompact_sublevel_quadPenalty bp soc0 M T
  obtain ⟨Pstar, -, hclust⟩ := hcomp.exists_mapClusterPt_of_frequently
    (l := (atTop : Filter ℕ)) (Frequently.of_forall h_in_sublevel)
  have hres := courant_penalty_clusterPt_isMinOn hf isClosed_univ (by simpa using ⟨P0, hP0_feas⟩)
    hρ_top (fun _ => Set.mem_univ _) hP_min hclust
  refine ⟨Pstar, hres.1.1, hclust, ?_, hres.2.2.1, hres.2.2.2⟩
  intro Q hQ
  exact hres.2.1 ⟨hQ, Set.mem_univ Q⟩

end QuadraticPenalty

/-! ### 3. Central-Difference Numerical Gradients -/

section CentralDifference

/-- Coordinatewise central-difference directional derivative estimate at step `h`:
`(g(P + h e_t) - g(P - h e_t)) / (2 * h)`. -/
noncomputable def centralDiffCoord {T : ℕ} (g : (Fin T → ℝ) → ℝ) (h : ℝ)
    (P : Fin T → ℝ) (t : Fin T) : ℝ :=
  (g (P + h • Pi.single t 1) - g (P - h • Pi.single t 1)) / (2 * h)

lemma centralDiffCoord_def {T : ℕ} (g : (Fin T → ℝ) → ℝ) (h : ℝ) (P : Fin T → ℝ) (t : Fin T) :
    centralDiffCoord g h P t =
      (g (P + h • Pi.single t 1) - g (P - h • Pi.single t 1)) / (2 * h) := by rfl

/-- Full central-difference numerical gradient vector `∇_h g(P)`. -/
noncomputable def centralDiffGrad {T : ℕ} (g : (Fin T → ℝ) → ℝ) (h : ℝ)
    (P : Fin T → ℝ) : Fin T → ℝ :=
  fun t => centralDiffCoord g h P t

@[simp, grind =]
lemma centralDiffGrad_apply {T : ℕ} (g : (Fin T → ℝ) → ℝ) (h : ℝ) (P : Fin T → ℝ) (t : Fin T) :
    centralDiffGrad g h P t = centralDiffCoord g h P t := by rfl

/-- Exactness on quadratics: if `g` behaves quadratically (`a s^2 + b s + c`) along coordinate `t`,
the central difference equals `b` identically for every `h ≠ 0`. -/
theorem centralDiffCoord_quad_exact {T : ℕ} {g : (Fin T → ℝ) → ℝ} {P : Fin T → ℝ}
    {t : Fin T} {a b c h : ℝ} (hh : h ≠ 0)
    (hg : ∀ s : ℝ, g (P + s • Pi.single t 1) = a * s ^ 2 + b * s + c) :
    centralDiffCoord g h P t = b := by
  rw [centralDiffCoord_def]
  have hp := hg h
  have hm : g (P - h • Pi.single t 1) = a * (-h) ^ 2 + b * (-h) + c := by
    have hsub : P - h • Pi.single t 1 = P + (-h) • Pi.single t 1 := by
      rw [neg_smul, sub_eq_add_neg]
    rw [hsub, hg (-h)]
  rw [hp, hm]
  field_simp [hh]
  ring

/-- Consistency as `h → 0`: if `s ↦ g (P + s • Pi.single t 1)` has derivative `d` at `0`, then
`centralDiffCoord g h P t → d` as `h → 0` (`h ≠ 0`). -/
theorem tendsto_centralDiffCoord_of_hasDerivAt {T : ℕ} {g : (Fin T → ℝ) → ℝ}
    {P : Fin T → ℝ} {t : Fin T} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ => g (P + s • Pi.single t 1)) d 0) :
    Tendsto (fun h => centralDiffCoord g h P t) (𝓝[≠] 0) (𝓝 d) := by
  let φ : ℝ → ℝ := fun s => g (P + s • Pi.single t 1)
  have h1 : Tendsto (fun h : ℝ => h⁻¹ * (φ h - φ 0)) (𝓝[≠] 0) (𝓝 d) := by
    simpa [φ, slope_def_module, smul_eq_mul] using hd.tendsto_slope_zero
  have h2 : Tendsto (fun h : ℝ => (-h)⁻¹ * (φ (-h) - φ 0)) (𝓝[≠] 0) (𝓝 d) := by
    have hneg : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : ℝ => -x) 0 := continuous_neg.continuousAt
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simpa using hh
    exact h1.comp hneg
  have hcomb :
      Tendsto (fun h : ℝ => (h⁻¹ * (φ h - φ 0) + (-h)⁻¹ * (φ (-h) - φ 0)) / 2)
        (𝓝[≠] 0) (𝓝 ((d + d) / 2)) :=
    (h1.add h2).div_const 2
  have hdd : (d + d) / 2 = d := by ring
  rw [hdd] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  have hm : P - h • Pi.single t 1 = P + (-h) • Pi.single t 1 := by
    rw [neg_smul, sub_eq_add_neg]
  simp only [centralDiffCoord_def, φ, hm]
  field_simp [hh0]
  ring

/-- Second-order `O(h^2)` error bound for the central difference on `C^3` coordinate slices:
if `‖iteratedDeriv 3 φ s‖ ≤ M` on `[-h, h]` with `0 < h`, then
`|centralDiffCoord g h P t - deriv φ 0| ≤ M / 6 * h ^ 2`. -/
theorem abs_centralDiffCoord_sub_deriv_le {T : ℕ} {g : (Fin T → ℝ) → ℝ}
    {P : Fin T → ℝ} {t : Fin T} {h M : ℝ} (hh : 0 < h)
    (hcont : ContDiffOn ℝ 3 (fun s : ℝ => g (P + s • Pi.single t 1)) (Set.Icc (-h) h))
    (hbound : ∀ s ∈ Set.Icc (-h) h,
      ‖iteratedDeriv 3 (fun u : ℝ => g (P + u • Pi.single t 1)) s‖ ≤ M) :
    |centralDiffCoord g h P t - deriv (fun s : ℝ => g (P + s • Pi.single t 1)) 0| ≤
      M / 6 * h ^ 2 := by
  let φ : ℝ → ℝ := fun s => g (P + s • Pi.single t 1)
  have huIcc_pos : Set.uIcc (0 : ℝ) h = Set.Icc 0 h := Set.uIcc_of_le hh.le
  have huIcc_neg : Set.uIcc (0 : ℝ) (-h) = Set.Icc (-h) 0 := Set.uIcc_of_ge (by linarith)
  have hIcc_pos : Set.Icc (0 : ℝ) h ⊆ Set.Icc (-h) h := Set.Icc_subset_Icc_left (by linarith)
  have hIcc_neg : Set.Icc (-h) 0 ⊆ Set.Icc (-h) h := Set.Icc_subset_Icc_right hh.le
  have hcont_pos : ContDiffOn ℝ 3 φ (Set.uIcc 0 h) := by
    rw [huIcc_pos]
    exact hcont.mono hIcc_pos
  have hcont_neg : ContDiffOn ℝ 3 φ (Set.uIcc 0 (-h)) := by
    rw [huIcc_neg]
    exact hcont.mono hIcc_neg
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (x₀ := 0) (x := h) hh.ne hcont_pos
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (x₀ := 0) (x := -h) (by linarith) hcont_neg
  have hξ₁_Icc : ξ₁ ∈ Set.Icc (-h) h := by
    have : ξ₁ ∈ Set.Ioo 0 h := by simpa [Set.uIoo_of_lt hh] using hξ₁_mem
    exact hIcc_pos (Set.Ioo_subset_Icc_self this)
  have hξ₂_Icc : ξ₂ ∈ Set.Icc (-h) h := by
    have : ξ₂ ∈ Set.Ioo (-h) 0 := by
      have hmin : min (0 : ℝ) (-h) = -h := min_eq_right (by linarith)
      have hmax : max (0 : ℝ) (-h) = 0 := max_eq_left (by linarith)
      simpa [Set.uIoo, hmin, hmax] using hξ₂_mem
    exact hIcc_neg (Set.Ioo_subset_Icc_self this)
  have h0_nhds : Set.Icc (-h) h ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hh
  have hcont0 : ContDiffAt ℝ 3 φ 0 := hcont.contDiffAt h0_nhds
  have htw_pos : taylorWithinEval φ 2 (Set.uIcc 0 h) 0 h =
      φ 0 + deriv φ 0 * h + iteratedDeriv 2 φ 0 / 2 * h ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h1 : iteratedDerivWithin 1 φ (Set.uIcc 0 h) 0 = deriv φ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hh.ne) (hcont0.of_le (by decide))
        (by rw [huIcc_pos]; exact ⟨le_rfl, hh.le⟩), iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 φ (Set.uIcc 0 h) 0 = iteratedDeriv 2 φ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hh.ne) (hcont0.of_le (by decide))
        (by rw [huIcc_pos]; exact ⟨le_rfl, hh.le⟩)]
    simp [iteratedDerivWithin_zero, h1, h2, Nat.factorial]
    ring
  have htw_neg : taylorWithinEval φ 2 (Set.uIcc 0 (-h)) 0 (-h) =
      φ 0 - deriv φ 0 * h + iteratedDeriv 2 φ 0 / 2 * h ^ 2 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have h1 : iteratedDerivWithin 1 φ (Set.uIcc 0 (-h)) 0 = deriv φ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by linarith))
        (hcont0.of_le (by decide)) (by rw [huIcc_neg]; exact ⟨by linarith, le_rfl⟩),
        iteratedDeriv_one]
    have h2 : iteratedDerivWithin 2 φ (Set.uIcc 0 (-h)) 0 = iteratedDeriv 2 φ 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by linarith))
        (hcont0.of_le (by decide)) (by rw [huIcc_neg]; exact ⟨by linarith, le_rfl⟩)]
    simp [iteratedDerivWithin_zero, h1, h2, Nat.factorial]
    ring
  have hfact3 : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [htw_pos, hfact3] at hξ₁
  rw [htw_neg, hfact3] at hξ₂
  have hm : P - h • Pi.single t 1 = P + (-h) • Pi.single t 1 := by
    rw [neg_smul, sub_eq_add_neg]
  have hdiff_eq : centralDiffCoord g h P t - deriv φ 0 =
      (iteratedDeriv 3 φ ξ₁ - (-1) * iteratedDeriv 3 φ ξ₂) / 12 * h ^ 2 := by
    rw [centralDiffCoord_def, hm]
    change (φ h - φ (-h)) / (2 * h) - deriv φ 0 = _
    have hφ1 : φ h = φ 0 + deriv φ 0 * h + iteratedDeriv 2 φ 0 / 2 * h ^ 2 +
        iteratedDeriv 3 φ ξ₁ * h ^ 3 / 6 := by linarith
    have hφ2 : φ (-h) = φ 0 - deriv φ 0 * h + iteratedDeriv 2 φ 0 / 2 * h ^ 2 +
        iteratedDeriv 3 φ ξ₂ * (-h) ^ 3 / 6 := by linarith
    rw [hφ1, hφ2]
    field_simp [hh.ne']
    ring
  rw [hdiff_eq]
  have hb1 : |iteratedDeriv 3 φ ξ₁| ≤ M := by simpa [Real.norm_eq_abs] using hbound ξ₁ hξ₁_Icc
  have hb2 : |iteratedDeriv 3 φ ξ₂| ≤ M := by simpa [Real.norm_eq_abs] using hbound ξ₂ hξ₂_Icc
  have hM : 0 ≤ M := (abs_nonneg _).trans hb1
  calc |(iteratedDeriv 3 φ ξ₁ - (-1) * iteratedDeriv 3 φ ξ₂) / 12 * h ^ 2|
    _ = |iteratedDeriv 3 φ ξ₁ + iteratedDeriv 3 φ ξ₂| / 12 * h ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12),
        abs_of_nonneg (sq_nonneg h)]
      ring_nf
    _ ≤ (|iteratedDeriv 3 φ ξ₁| + |iteratedDeriv 3 φ ξ₂|) / 12 * h ^ 2 := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (M + M) / 12 * h ^ 2 := by gcongr
    _ = M / 6 * h ^ 2 := by ring

/-- Symmetric cancellation at an absolute-value cusp: `centralDiffCoord (fun Q => |Q t|) h 0 t = 0`
for all `h : ℝ`. -/
theorem centralDiffCoord_abs_zero {T : ℕ} (h : ℝ) (t : Fin T) :
    centralDiffCoord (fun Q : Fin T → ℝ => |Q t|) h 0 t = 0 := by
  rw [centralDiffCoord_def]
  simp [abs_neg]

/-- Exact central-difference gradient of any symmetric quadratic form
`g(P) = (1/2) P ⬝ᵥ (A *ᵥ P) - b ⬝ᵥ P + c`: for every `h ≠ 0`,
`centralDiffGrad g h P = A *ᵥ P - b`. -/
theorem centralDiffGrad_quadForm {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) (hA : A.IsSymm)
    (b : Fin T → ℝ) (c h : ℝ) (hh : h ≠ 0) (P : Fin T → ℝ) :
    centralDiffGrad (fun Q : Fin T → ℝ => (1 / 2 : ℝ) * (Q ⬝ᵥ (A *ᵥ Q)) - b ⬝ᵥ Q + c) h P =
      A *ᵥ P - b := by
  ext t
  rw [centralDiffGrad_apply]
  let e : Fin T → ℝ := Pi.single t 1
  have hquad_coord : ∀ s : ℝ,
      ((1 / 2 : ℝ) * ((P + s • e) ⬝ᵥ (A *ᵥ (P + s • e))) - b ⬝ᵥ (P + s • e) + c) =
        ((1 / 2 : ℝ) * (e ⬝ᵥ (A *ᵥ e))) * s ^ 2 + ((A *ᵥ P - b) t) * s +
          ((1 / 2 : ℝ) * (P ⬝ᵥ (A *ᵥ P)) - b ⬝ᵥ P + c) := by
    intro s
    have hsym : P ⬝ᵥ (A *ᵥ e) = e ⬝ᵥ (A *ᵥ P) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
    have heP : e ⬝ᵥ (A *ᵥ P) = (A *ᵥ P) t := by
      simp [e, single_dotProduct]
    have heb : b ⬝ᵥ e = b t := by
      simp [e, dotProduct_single]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_smul, dotProduct_add,
      dotProduct_smul, hsym, heP, heb]
    simp only [smul_eq_mul, Pi.sub_apply]
    ring
  exact centralDiffCoord_quad_exact hh hquad_coord

end CentralDifference

/-! ### 4. Central-Difference Nesterov Momentum Gradient Descent -/

section NesterovMomentum

/-- Two-point Nesterov accelerated gradient step `(x_k, x_{k-1}) ↦ (x_{k+1}, x_k)` with lookahead
point `y_k = x_k + β (x_k - x_{k-1})` and update `x_{k+1} = y_k - α ∇ g(y_k)`. -/
noncomputable def nesterovStep {T : ℕ} (gradOracle : (Fin T → ℝ) → (Fin T → ℝ)) (α β : ℝ)
    (state : (Fin T → ℝ) × (Fin T → ℝ)) : (Fin T → ℝ) × (Fin T → ℝ) :=
  let y := state.1 + β • (state.1 - state.2)
  (y - α • gradOracle y, state.1)

lemma nesterovStep_def {T : ℕ} (gradOracle : (Fin T → ℝ) → (Fin T → ℝ)) (α β : ℝ)
    (state : (Fin T → ℝ) × (Fin T → ℝ)) :
    nesterovStep gradOracle α β state =
      let y := state.1 + β • (state.1 - state.2)
      (y - α • gradOracle y, state.1) := by rfl

/-- Standard position-velocity form of Nesterov accelerated gradient descent:
`v_{k+1} = β v_k - α ∇ g(x_k + β v_k)`, `x_{k+1} = x_k + v_{k+1}`. -/
noncomputable def nesterovVelStep {T : ℕ} (gradOracle : (Fin T → ℝ) → (Fin T → ℝ)) (α β : ℝ)
    (state : (Fin T → ℝ) × (Fin T → ℝ)) : (Fin T → ℝ) × (Fin T → ℝ) :=
  let vNext := β • state.2 - α • gradOracle (state.1 + β • state.2)
  (state.1 + vNext, vNext)

lemma nesterovVelStep_def {T : ℕ} (gradOracle : (Fin T → ℝ) → (Fin T → ℝ)) (α β : ℝ)
    (state : (Fin T → ℝ) × (Fin T → ℝ)) :
    nesterovVelStep gradOracle α β state =
      let vNext := β • state.2 - α • gradOracle (state.1 + β • state.2)
      (state.1 + vNext, vNext) := by rfl

private lemma nesterovStep_vel_invariant {T : ℕ} (gradOracle : (Fin T → ℝ) → (Fin T → ℝ))
    (α β : ℝ) (P0 : Fin T → ℝ) (k : ℕ) :
    let s2 := (nesterovStep gradOracle α β)^[k] (P0, P0)
    let sv := (nesterovVelStep gradOracle α β)^[k] (P0, 0)
    s2.1 = sv.1 ∧ s2.1 - s2.2 = sv.2 := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases ih with ⟨ih1, ih2⟩
      rw [nesterovStep_def, nesterovVelStep_def]
      dsimp only
      rw [← ih1, ← ih2]
      refine ⟨?_, ?_⟩ <;> abel

/-- Exact trajectory equivalence between the two-point extrapolation form `nesterovStep` and the
position-velocity form `nesterovVelStep` initialized at `(P0, 0)`. -/
theorem nesterovTrajectory_eq_velTrajectory {T : ℕ} (gradOracle : (Fin T → ℝ) → (Fin T → ℝ))
    (α β : ℝ) (P0 : Fin T → ℝ) (k : ℕ) :
    ((nesterovStep gradOracle α β)^[k] (P0, P0)).1 =
      ((nesterovVelStep gradOracle α β)^[k] (P0, 0)).1 :=
  (nesterovStep_vel_invariant gradOracle α β P0 k).1

/-- Single central-difference Nesterov momentum gradient descent step on `g`. -/
noncomputable def centralDiffNesterovStep {T : ℕ} (g : (Fin T → ℝ) → ℝ) (h α β : ℝ) :
    (Fin T → ℝ) × (Fin T → ℝ) → (Fin T → ℝ) × (Fin T → ℝ) :=
  nesterovStep (centralDiffGrad g h) α β

lemma centralDiffNesterovStep_def {T : ℕ} (g : (Fin T → ℝ) → ℝ) (h α β : ℝ)
    (state : (Fin T → ℝ) × (Fin T → ℝ)) :
    centralDiffNesterovStep g h α β state = nesterovStep (centralDiffGrad g h) α β state := by rfl

/-- Trajectory `k ↦ P_k` generated by `k` steps of central-difference Nesterov momentum gradient
descent starting from `(P0, P0)`. -/
noncomputable def centralDiffNesterovTrajectory {T : ℕ} (g : (Fin T → ℝ) → ℝ)
    (h α β : ℝ) (P0 : Fin T → ℝ) (k : ℕ) : Fin T → ℝ :=
  ((centralDiffNesterovStep g h α β)^[k] (P0, P0)).1

lemma centralDiffNesterovTrajectory_def {T : ℕ} (g : (Fin T → ℝ) → ℝ)
    (h α β : ℝ) (P0 : Fin T → ℝ) (k : ℕ) :
    centralDiffNesterovTrajectory g h α β P0 k =
      ((centralDiffNesterovStep g h α β)^[k] (P0, P0)).1 := by rfl

/-- When `β = 0`, central-difference Nesterov momentum gradient descent reduces identically to
vanilla central-difference gradient descent `P_{k+1} = P_k - α ∇_h g(P_k)`. -/
theorem centralDiffNesterovTrajectory_beta_zero {T : ℕ} (g : (Fin T → ℝ) → ℝ)
    (h α : ℝ) (P0 : Fin T → ℝ) (k : ℕ) :
    centralDiffNesterovTrajectory g h α 0 P0 k =
      (fun P => P - α • centralDiffGrad g h P)^[k] P0 := by
  have hpair : ∀ n : ℕ,
      ((centralDiffNesterovStep g h α 0)^[n] (P0, P0)).1 =
        (fun P => P - α • centralDiffGrad g h P)^[n] P0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [centralDiffNesterovStep_def, nesterovStep_def]
        dsimp only
        rw [zero_smul, add_zero, ih]
  exact hpair k

/-- Fixed-point stationarity: `(P*, P*)` is a fixed point of `centralDiffNesterovStep g h α β` (for
`α ≠ 0`) if and only if `centralDiffGrad g h P* = 0`. -/
theorem centralDiffNesterovStep_fixedPoint_iff {T : ℕ} (g : (Fin T → ℝ) → ℝ)
    {h α β : ℝ} (hα : α ≠ 0) (Pstar : Fin T → ℝ) :
    centralDiffNesterovStep g h α β (Pstar, Pstar) = (Pstar, Pstar) ↔
      centralDiffGrad g h Pstar = 0 := by
  rw [centralDiffNesterovStep_def, nesterovStep_def]
  simp only [sub_self, smul_zero, add_zero, Prod.mk.injEq, and_true, sub_eq_self]
  constructor
  · intro hs
    exact (smul_eq_zero.mp hs).resolve_left hα
  · intro hz
    rw [hz, smul_zero]

private lemma centralDiffGrad_isotropic_quad {T : ℕ} {μ c h : ℝ} (hh : h ≠ 0)
    (Pstar Q : Fin T → ℝ) :
    centralDiffGrad (fun R : Fin T → ℝ => (μ / 2) * (∑ t : Fin T, (R t - Pstar t) ^ 2) + c)
      h Q = μ • (Q - Pstar) := by
  let g : (Fin T → ℝ) → ℝ := fun R => (μ / 2) * (∑ t : Fin T, (R t - Pstar t) ^ 2) + c
  ext t
  rw [centralDiffGrad_apply]
  have hcoord : ∀ s : ℝ, g (Q + s • Pi.single t 1) =
      (μ / 2) * s ^ 2 + (μ * (Q t - Pstar t)) * s + g Q := by
    intro s
    have hsum : ∑ j : Fin T, (((Q + s • Pi.single t 1) : Fin T → ℝ) j - Pstar j) ^ 2 =
        (∑ j : Fin T, (Q j - Pstar j) ^ 2) + 2 * (Q t - Pstar t) * s + s ^ 2 := by
      have hterm : ∀ j : Fin T, (((Q + s • Pi.single t 1) : Fin T → ℝ) j - Pstar j) ^ 2 =
          (Q j - Pstar j) ^ 2 +
            (if j = t then 2 * (Q t - Pstar t) * s + s ^ 2 else 0) := by
        intro j
        by_cases hj : j = t
        · subst hj
          simp [Pi.single_eq_same]
          ring
        · simp [hj]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [ite_true]
      ring
    dsimp only [g]
    rw [hsum]
    ring
  simpa [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] using centralDiffCoord_quad_exact hh hcoord

/-- Explicit closed-form trajectory of central-difference Nesterov gradient descent on an isotropic
quadratic `g(P) = (μ / 2) ∑ t, (P t - P* t)^2 + c` with step size `α = 1 / μ` (exact one-step
convergence for every `h ≠ 0` and any momentum `β`): `P_1 = P*` and `P_k = P*` for all `k ≥ 1`. -/
theorem centralDiffNesterovTrajectory_isotropic_quad_eq {T : ℕ} {μ c h β : ℝ}
    (hμ : μ ≠ 0) (hh : h ≠ 0) (P0 Pstar : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    centralDiffNesterovTrajectory
      (fun Q : Fin T → ℝ => (μ / 2) * (∑ t : Fin T, (Q t - Pstar t) ^ 2) + c)
      h (1 / μ) β P0 k = Pstar := by
  let g : (Fin T → ℝ) → ℝ := fun Q => (μ / 2) * (∑ t : Fin T, (Q t - Pstar t) ^ 2) + c
  have hgrad : ∀ Q : Fin T → ℝ, centralDiffGrad g h Q = μ • (Q - Pstar) :=
    centralDiffGrad_isotropic_quad hh Pstar
  have hstate : ∀ n : ℕ, 1 ≤ n →
      (centralDiffNesterovStep g h (1 / μ) β)^[n] (P0, P0) =
        (Pstar, if n = 1 then P0 else Pstar) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
        · have hn0 : n = 0 := h0.symm
          subst hn0
          rw [Function.iterate_zero, id_eq, centralDiffNesterovStep_def, nesterovStep_def]
          dsimp only
          rw [sub_self, smul_zero, add_zero, hgrad P0, smul_smul, one_div, inv_mul_cancel₀ hμ,
            one_smul]
          ext <;> simp
        · have h1n : 1 ≤ n := hpos
          rw [ih h1n, centralDiffNesterovStep_def, nesterovStep_def]
          dsimp only
          have heq : ∀ y : Fin T → ℝ, y - (1 / μ) • centralDiffGrad g h y = Pstar := by
            intro y
            rw [hgrad y, smul_smul, one_div, inv_mul_cancel₀ hμ, one_smul]
            abel
          rw [heq]
          have hne : n ≠ 0 := by omega
          simp [hne]
  rw [centralDiffNesterovTrajectory_def, hstate k hk]

/-- Asymptotic convergence (`Filter.Tendsto`) of central-difference Nesterov gradient descent
(with `β = 0` and step size `0 < α < 2 / μ`, valid for every finite-difference step `h ≠ 0`) on
any strongly convex isotropic quadratic `g(P) = (μ / 2) ∑ t, (P t - P* t)^2 + c`. -/
theorem tendsto_centralDiffNesterovTrajectory_isotropic_quad {T : ℕ} {μ c h α : ℝ}
    (hμ : 0 < μ) (hh : h ≠ 0) (hα_pos : 0 < α) (hα_lt : α < 2 / μ)
    (P0 Pstar : Fin T → ℝ) :
    Tendsto (fun k => centralDiffNesterovTrajectory
      (fun Q : Fin T → ℝ => (μ / 2) * (∑ t : Fin T, (Q t - Pstar t) ^ 2) + c)
      h α 0 P0 k) atTop (𝓝 Pstar) := by
  let g : (Fin T → ℝ) → ℝ := fun Q => (μ / 2) * (∑ t : Fin T, (Q t - Pstar t) ^ 2) + c
  have hgrad : ∀ Q : Fin T → ℝ, centralDiffGrad g h Q = μ • (Q - Pstar) :=
    centralDiffGrad_isotropic_quad hh Pstar
  have hformula : ∀ k : ℕ,
      centralDiffNesterovTrajectory g h α 0 P0 k =
        Pstar + (1 - α * μ) ^ k • (P0 - Pstar) := by
    intro k
    rw [centralDiffNesterovTrajectory_beta_zero]
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hgrad]
        ext t
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
        ring
  have hformula_fun : (fun k : ℕ => centralDiffNesterovTrajectory g h α 0 P0 k) =
      fun k : ℕ => Pstar + (1 - α * μ) ^ k • (P0 - Pstar) := funext hformula
  change Tendsto (fun k => centralDiffNesterovTrajectory g h α 0 P0 k) atTop (𝓝 Pstar)
  rw [hformula_fun]
  have hrho_abs : |1 - α * μ| < 1 := by
    rw [abs_lt]
    have hlt : α * μ < 2 := (lt_div_iff₀ hμ).mp hα_lt
    have hpos : 0 < α * μ := mul_pos hα_pos hμ
    constructor <;> linarith
  have hpow : Tendsto (fun k : ℕ => (1 - α * μ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrho_abs
  have hsmul : Tendsto (fun k : ℕ => (1 - α * μ) ^ k • (P0 - Pstar)) atTop (𝓝 0) := by
    simpa using hpow.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => P0 - Pstar) atTop (𝓝 _))
  simpa using (tendsto_const_nhds (x := Pstar)).add hsmul

private lemma tendsto_nat_mul_pow_sub_one_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Tendsto (fun k : ℕ => (k : ℝ) * θ ^ (k - 1)) atTop (𝓝 0) := by
  obtain ⟨N0, hN0⟩ := exists_nat_ge (2 / (1 - θ))
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right N0 1
  have hN_ge : 2 / (1 - θ) ≤ (N : ℝ) := hN0.trans (Nat.cast_le.mpr (le_max_left N0 1))
  let ρ : ℝ := (1 + θ) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hstep : ∀ k : ℕ, N ≤ k →
      ((k + 1 : ℕ) : ℝ) * θ ^ k ≤ ρ * ((k : ℝ) * θ ^ (k - 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := hN1.trans hk
    have hmul : 2 ≤ (k : ℝ) * (1 - θ) :=
      (div_le_iff₀ (sub_pos.mpr hθ1)).mp (hN_ge.trans (Nat.cast_le.mpr hk))
    have hlin : ((k + 1 : ℕ) : ℝ) * θ ≤ ρ * (k : ℝ) := by push_cast; dsimp [ρ]; nlinarith
    have hpow : θ ^ k = θ * θ ^ (k - 1) := by
      conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * θ ^ k = (((k + 1 : ℕ) : ℝ) * θ) * θ ^ (k - 1) := by rw [hpow]; ring
      _ ≤ (ρ * (k : ℝ)) * θ ^ (k - 1) := mul_le_mul_of_nonneg_right hlin (pow_nonneg hθ0 _)
      _ = ρ * ((k : ℝ) * θ ^ (k - 1)) := by ring
  have hbound : ∀ m : ℕ,
      ((N + m : ℕ) : ℝ) * θ ^ (N + m - 1) ≤ ρ ^ m * ((N : ℝ) * θ ^ (N - 1)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        have h1 := hstep (N + m) (Nat.le_add_right N m)
        rw [show N + (m + 1) - 1 = N + m by omega, show N + (m + 1) = (N + m) + 1 by omega]
        calc ((N + m + 1 : ℕ) : ℝ) * θ ^ (N + m)
            ≤ ρ * ((N + m : ℕ) : ℝ) * θ ^ (N + m - 1) := by simpa [mul_assoc] using h1
          _ ≤ ρ * (ρ ^ m * ((N : ℝ) * θ ^ (N - 1))) := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (m + 1) * ((N : ℝ) * θ ^ (N - 1)) := by rw [pow_succ']; ring
  rw [← tendsto_add_atTop_iff_nat N]
  refine squeeze_zero (fun m => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0 _))
    (fun m => by simpa [Nat.add_comm] using hbound m) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ((N : ℝ) * θ ^ (N - 1))

private lemma tendsto_zero_of_twoStep_rec {s q : ℝ} (hq : |q| < 1) (hs : |s| < 1 + q)
    {e : ℕ → ℝ} (hrec : ∀ k : ℕ, e (k + 2) = s * e (k + 1) - q * e k) :
    Tendsto e atTop (𝓝 0) := by
  by_cases hΔ : 0 ≤ s ^ 2 - 4 * q
  · let d : ℝ := Real.sqrt (s ^ 2 - 4 * q)
    let z₁ : ℝ := (s + d) / 2; let z₂ : ℝ := (s - d) / 2; let θ : ℝ := (|s| + d) / 2
    have hd0 : 0 ≤ d := Real.sqrt_nonneg _
    have hdsq : d ^ 2 = s ^ 2 - 4 * q := Real.sq_sqrt hΔ
    have hz_sum : z₁ + z₂ = s := by dsimp [z₁, z₂]; ring
    have hz_prod : z₁ * z₂ = q := by
      dsimp [z₁, z₂]; linarith [show ((s + d) / 2) * ((s - d) / 2) = (s ^ 2 - d ^ 2) / 4 by ring]
    have hz1_le : |z₁| ≤ θ := by
      dsimp [z₁, θ]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr; exact (abs_add_le s d).trans_eq (by rw [abs_of_nonneg hd0])
    have hz2_le : |z₂| ≤ θ := by
      dsimp [z₂, θ]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr; exact (abs_sub_le s 0 d).trans_eq (by simp [abs_of_nonneg hd0])
    have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
    have hθ1 : θ < 1 := by
      have hq_lt : q < 1 := (abs_lt.mp hq).2
      have hs2_lt : |s| < 2 := by linarith
      have hd_lt : d < 2 - |s| := by
        have hsq_lt : d ^ 2 < (2 - |s|) ^ 2 := by rw [hdsq]; nlinarith [sq_abs s]
        nlinarith
      dsimp [θ]; linarith
    let w : ℕ → ℝ := fun k => e (k + 1) - z₁ * e k
    have hw_rec : ∀ k : ℕ, w (k + 1) = z₂ * w k := fun k => by
      dsimp [w]; rw [hrec k, ← hz_sum, ← hz_prod]; ring
    have hw_eq : ∀ k : ℕ, w k = z₂ ^ k * w 0 := fun k => by
      induction k with | zero => simp | succ k ih => rw [hw_rec k, ih, pow_succ']; ring
    have he_bound : ∀ k : ℕ, |e k| ≤ θ ^ k * |e 0| + (k : ℝ) * θ ^ (k - 1) * |w 0| := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          have htri : |e (k + 1)| ≤ θ * |e k| + θ ^ k * |w 0| := by
            calc |e (k + 1)| = |z₁ * e k + w k| := by dsimp [w]; ring_nf
              _ ≤ |z₁ * e k| + |w k| := abs_add_le _ _
              _ = |z₁| * |e k| + |z₂| ^ k * |w 0| := by rw [abs_mul, hw_eq k, abs_mul, abs_pow]
              _ ≤ θ * |e k| + θ ^ k * |w 0| := by gcongr
          cases k with
          | zero => simpa using htri
          | succ m =>
              rw [Nat.add_sub_cancel] at ih
              have hpow_m : θ * θ ^ m = θ ^ (m + 1) := by rw [pow_succ']
              have halg : θ * (θ ^ (m + 1) * |e 0| + ((m + 1 : ℕ) : ℝ) * θ ^ m * |w 0|) +
                  θ ^ (m + 1) * |w 0| =
                  θ ^ (m + 2) * |e 0| + ((m + 2 : ℕ) : ℝ) * θ ^ (m + 1) * |w 0| := by
                push_cast; rw [pow_succ' θ (m + 1), ← hpow_m]; ring
              rw [Nat.add_sub_cancel]
              calc |e (m + 2)|
                  ≤ θ * |e (m + 1)| + θ ^ (m + 1) * |w 0| := htri
                _ ≤ θ * (θ ^ (m + 1) * |e 0| + ((m + 1 : ℕ) : ℝ) * θ ^ m * |w 0|) +
                      θ ^ (m + 1) * |w 0| := by gcongr
                _ = θ ^ (m + 2) * |e 0| + ((m + 2 : ℕ) : ℝ) * θ ^ (m + 1) * |w 0| := halg
    have hlim_abs : Tendsto (fun k : ℕ => ‖e k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun k => by simpa [Real.norm_eq_abs] using he_bound k) ?_
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const |e 0|
      have h2 := (tendsto_nat_mul_pow_sub_one_zero hθ0 hθ1).mul_const |w 0|
      simpa using h1.add h2
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim_abs
  · have hΔ_neg : s ^ 2 - 4 * q < 0 := lt_of_not_ge hΔ
    have hq_pos : 0 < q := by nlinarith [sq_nonneg s]
    have hq_lt : q < 1 := (abs_lt.mp hq).2
    let V : ℝ → ℝ → ℝ := fun u v => u ^ 2 - s * u * v + q * v ^ 2
    have hV_step : ∀ u v : ℝ, V (s * u - q * v) u = q * V u v := fun u v => by dsimp [V]; ring
    have hV_lb : ∀ u v : ℝ, ((4 * q - s ^ 2) / 4) * v ^ 2 ≤ V u v := fun u v => by
      dsimp [V]; linarith [sq_nonneg (u - (s / 2) * v)]
    have hV_eq : ∀ k : ℕ, V (e (k + 1)) (e k) = q ^ k * V (e 1) (e 0) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [show k + 1 + 1 = k + 2 from rfl, hrec k, hV_step, ih, pow_succ']; ring
    have hc_pos : 0 < (4 * q - s ^ 2) / 4 := by linarith
    have he_sq_bound : ∀ k : ℕ,
        (e k) ^ 2 ≤ (q ^ k * V (e 1) (e 0)) / ((4 * q - s ^ 2) / 4) := fun k => by
      rw [le_div_iff₀ hc_pos, mul_comm, ← hV_eq k]; exact hV_lb (e (k + 1)) (e k)
    have hlim_sq : Tendsto (fun k : ℕ => (e k) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) he_sq_bound ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).mul_const
        (V (e 1) (e 0))).div_const ((4 * q - s ^ 2) / 4)
    have hlim_norm : Tendsto (fun k : ℕ => ‖e k‖) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm

/-- Asymptotic convergence (`Filter.Tendsto`) of central-difference Nesterov momentum gradient
descent (for any momentum `0 ≤ β < 1` and step size `0 < α < 2 * (1 + β) / (μ * (1 + 2 * β))`,
valid for every finite-difference step `h ≠ 0`) on any strongly convex isotropic quadratic
`g(P) = (μ / 2) ∑ t, (P t - P* t)^2 + c`. -/
theorem tendsto_centralDiffNesterovTrajectory_isotropic_quad_of_momentum {T : ℕ}
    {μ c h α β : ℝ} (hμ : 0 < μ) (hh : h ≠ 0) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα_pos : 0 < α) (hα_lt : α < 2 * (1 + β) / (μ * (1 + 2 * β)))
    (P0 Pstar : Fin T → ℝ) :
    Tendsto (fun k => centralDiffNesterovTrajectory
      (fun Q : Fin T → ℝ => (μ / 2) * (∑ t : Fin T, (Q t - Pstar t) ^ 2) + c)
      h α β P0 k) atTop (𝓝 Pstar) := by
  let g : (Fin T → ℝ) → ℝ := fun Q => (μ / 2) * (∑ t : Fin T, (Q t - Pstar t) ^ 2) + c
  have hgrad : ∀ Q : Fin T → ℝ, centralDiffGrad g h Q = μ • (Q - Pstar) :=
    centralDiffGrad_isotropic_quad hh Pstar
  let r : ℝ := 1 - α * μ; let s : ℝ := r * (1 + β); let q : ℝ := r * β
  have hr_lt : r < 1 := by dsimp [r]; nlinarith
  have hαμ : α * μ * (1 + 2 * β) < 2 * (1 + β) := by
    linarith [(lt_div_iff₀ (mul_pos hμ (by linarith))).mp hα_lt]
  have hr_lb : -1 < r * (1 + 2 * β) := by dsimp [r]; linarith
  have hr_gt : -1 < r := by
    by_contra hle; push Not at hle; linarith [show r * (1 + 2 * β) ≤ -1 * 1 by nlinarith]
  have hq_abs : |q| < 1 := by
    dsimp [q]; rw [abs_mul, abs_of_nonneg hβ0]
    nlinarith [abs_lt.mpr ⟨hr_gt, hr_lt⟩, abs_nonneg r]
  have hs_lt : |s| < 1 + q := by
    dsimp [s, q]; rcases le_or_gt 0 r with hr0 | hr0
    · rw [abs_of_nonneg (mul_nonneg hr0 (by linarith))]; linarith
    · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr0.le (by linarith))]; linarith
  have hprev : ∀ k : ℕ, ((centralDiffNesterovStep g h α β)^[k + 1] (P0, P0)).2 =
      ((centralDiffNesterovStep g h α β)^[k] (P0, P0)).1 := fun k => by
    rw [Function.iterate_succ_apply']; rfl
  have hstep_rec : ∀ k : ℕ, centralDiffNesterovTrajectory g h α β P0 (k + 2) - Pstar =
      s • (centralDiffNesterovTrajectory g h α β P0 (k + 1) - Pstar) -
        q • (centralDiffNesterovTrajectory g h α β P0 k - Pstar) := fun k => by
    rw [centralDiffNesterovTrajectory_def, centralDiffNesterovTrajectory_def,
      centralDiffNesterovTrajectory_def]
    have hsucc : ((centralDiffNesterovStep g h α β)^[k + 2] (P0, P0)).1 =
        let st := (centralDiffNesterovStep g h α β)^[k + 1] (P0, P0)
        let y := st.1 + β • (st.1 - st.2)
        y - α • centralDiffGrad g h y := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Function.iterate_succ_apply']; rfl
    rw [hsucc]; dsimp only; rw [hprev k, hgrad]; ext t
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp [s, q, r]; ring
  rw [tendsto_pi_nhds]; intro t
  let e : ℕ → ℝ := fun k => centralDiffNesterovTrajectory g h α β P0 k t - Pstar t
  have he_rec : ∀ k : ℕ, e (k + 2) = s * e (k + 1) - q * e k := fun k => by
    simpa [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hstep_rec k) t
  simpa [e, sub_add_cancel] using
    (tendsto_zero_of_twoStep_rec hq_abs hs_lt he_rec).add (tendsto_const_nhds (x := Pstar t))

end NesterovMomentum

end

end Papers.arxiv_2205_15440
