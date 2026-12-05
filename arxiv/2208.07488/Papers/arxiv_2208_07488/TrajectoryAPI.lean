/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niles Armstrong, Jory Denny, Jeremy
   LeCrone, "Kinodynamic Control Systems and Discontinuities in Clearance", arXiv:2208.07488v1,
   https://arxiv.org/abs/2208.07488, DOI: https://doi.org/10.1137/22m1516221. Original paper
   Copyright © 2023 Niles Armstrong, Jory Denny, Jeremy LeCrone, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07488.Defs

import PaperLib.Analysis.ODE.TonelliSemicontinuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trajectory Algebra, Gronwall Bounds, and Quasi-Metric API for `arXiv:2208.07488`

Formalizes basic trajectory operations, running-cost properties, Gronwall state/time bounds,
and quasi-metric properties of `costDist` from Section 2 (`sec:DefAss`) of
*Kinodynamic Control Systems and Discontinuities in Clearance* (`arXiv:2208.07488`):

- Projection/constructor API for non-`@[expose]` predicates defined in `Defs`.
- `isAdmissibleTraj_refl`, `IsAdmissibleTraj.mono_right`, `IsAdmissibleTraj.shift`,
  `IsAdmissibleTraj.concat`, continuity and monotonicity of `trajCost`, and forward/backward
  Gronwall bounds (`IsUnconstrainedTraj.time_le_of_cost_le`,
  `IsUnconstrainedTraj.norm_le_gronwall_of_linearGrowth`,
  `IsUnconstrainedTraj.rev_norm_le_gronwall_of_linearGrowth`).
- Quasi-metric properties of `costDist` (`costDist_self_eq_zero`, `costDist_pos_of_ne`,
  `costDist_eq_zero_iff`, `costDist_triangle`, `costDistUnconstrained_le_costDist`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

/-! ## 1. Projection API for Non-`@[expose]` `Defs` Predicates -/

section DefsProjections

theorem HasPosRunningCost.continuous {E : Type*} [TopologicalSpace E] {ψ : E × E → ℝ}
    (h : HasPosRunningCost ψ) : Continuous ψ := (hasPosRunningCost_iff.mp h).1

theorem HasPosRunningCost.pos {E : Type*} [TopologicalSpace E] {ψ : E × E → ℝ}
    (h : HasPosRunningCost ψ) (p : E × E) : 0 < ψ p := (hasPosRunningCost_iff.mp h).2 p

theorem HasUnifPosRunningCost.continuous {E : Type*} [TopologicalSpace E] {ψ : E × E → ℝ}
    (h : HasUnifPosRunningCost ψ) : Continuous ψ := (hasUnifPosRunningCost_iff.mp h).1

theorem HasUnifPosRunningCost.exists_pos_le {E : Type*} [TopologicalSpace E] {ψ : E × E → ℝ}
    (h : HasUnifPosRunningCost ψ) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p : E × E, c₀ ≤ ψ p :=
  (hasUnifPosRunningCost_iff.mp h).2

theorem HasConvexVelRunningCost.unifPos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E × E → ℝ} (h : HasConvexVelRunningCost ψ) : HasUnifPosRunningCost ψ :=
  (hasConvexVelRunningCost_iff.mp h).1

theorem HasConvexVelRunningCost.convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E × E → ℝ} (h : HasConvexVelRunningCost ψ) (x : E) :
    ConvexOn ℝ Set.univ (fun v ↦ ψ (x, v)) := (hasConvexVelRunningCost_iff.mp h).2 x

theorem IsStateOnlyRunningCost.unifPos {E : Type*} [TopologicalSpace E] {ψ : E × E → ℝ}
    (h : IsStateOnlyRunningCost ψ) : HasUnifPosRunningCost ψ :=
  (isStateOnlyRunningCost_iff.mp h).1

theorem IsStateOnlyRunningCost.stateOnly {E : Type*} [TopologicalSpace E] {ψ : E × E → ℝ}
    (h : IsStateOnlyRunningCost ψ) (x v₁ v₂ : E) : ψ (x, v₁) = ψ (x, v₂) :=
  (isStateOnlyRunningCost_iff.mp h).2 x v₁ v₂

theorem IsUnconstrainedTraj.nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T : ℝ} {π : ℝ → E} (h : IsUnconstrainedTraj F x y T π) :
    0 ≤ T := (isUnconstrainedTraj_iff.mp h).1

theorem IsUnconstrainedTraj.start_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T : ℝ} {π : ℝ → E} (h : IsUnconstrainedTraj F x y T π) :
    π 0 = x := (isUnconstrainedTraj_iff.mp h).2.1

theorem IsUnconstrainedTraj.end_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T : ℝ} {π : ℝ → E} (h : IsUnconstrainedTraj F x y T π) :
    π T = y := (isUnconstrainedTraj_iff.mp h).2.2.1

theorem IsUnconstrainedTraj.sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T : ℝ} {π : ℝ → E} (h : IsUnconstrainedTraj F x y T π) :
    ODE.IsNonautDiffInclusionSolOn (fun _ z ↦ F z) 0 T π :=
  (isUnconstrainedTraj_iff.mp h).2.2.2

theorem IsUnconstrainedTraj.mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T : ℝ} {π : ℝ → E} (hT : 0 ≤ T) (h0 : π 0 = x) (hend : π T = y)
    (hsol : ODE.IsNonautDiffInclusionSolOn (fun _ z ↦ F z) 0 T π) :
    IsUnconstrainedTraj F x y T π := isUnconstrainedTraj_iff.mpr ⟨hT, h0, hend, hsol⟩

theorem IsAdmissibleTraj.unconstrained {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (h : IsAdmissibleTraj F Xobst x y T π) : IsUnconstrainedTraj F x y T π :=
  (isAdmissibleTraj_iff.mp h).1

theorem IsAdmissibleTraj.mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (h : IsAdmissibleTraj F Xobst x y T π) :
    ∀ t ∈ Set.Icc 0 T, π t ∈ closure (freeSpace Xobst) :=
  (isAdmissibleTraj_iff.mp h).2

theorem IsAdmissibleTraj.mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (hu : IsUnconstrainedTraj F x y T π)
    (hmem : ∀ t ∈ Set.Icc 0 T, π t ∈ closure (freeSpace Xobst)) :
    IsAdmissibleTraj F Xobst x y T π := isAdmissibleTraj_iff.mpr ⟨hu, hmem⟩

end DefsProjections

/-! ## 2. Basic Trajectory Algebra, Continuity, and Gronwall Bounds -/

section TrajectoryAlgebra

/-- Constant trajectory on `[0, 0]` at `x` is unconstrained. -/
theorem isUnconstrainedTraj_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Set E) (x : E) : IsUnconstrainedTraj F x x 0 (fun _ ↦ x) := by
  refine IsUnconstrainedTraj.mk le_rfl rfl rfl ⟨fun _ ↦ 0, intervalIntegrable_const, ?_, ?_⟩
  · intro t _; simp
  · simp [Set.Icc_self]

/-- Constant trajectory on `[0, 0]` at `x ∈ closure (freeSpace Xobst)` is admissible. -/
theorem isAdmissibleTraj_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Set E) (Xobst : Set E) {x : E} (hx : x ∈ closure (freeSpace Xobst)) :
    IsAdmissibleTraj F Xobst x x 0 (fun _ ↦ x) :=
  IsAdmissibleTraj.mk (isUnconstrainedTraj_refl F x) fun _ _ ↦ hx

/-- Every unconstrained trajectory is continuous on `[0, T]`. -/
theorem IsUnconstrainedTraj.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) : ContinuousOn π (Set.Icc 0 T) := by
  obtain ⟨v, hv, hrep, _⟩ := hπ.sol
  exact ODE.IsAbsolutelyContinuousOn.continuousOn hπ.nonneg ⟨v, hv, hrep⟩

/-- Every admissible trajectory is continuous on `[0, T]`. -/
theorem IsAdmissibleTraj.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) : ContinuousOn π (Set.Icc 0 T) :=
  hπ.unconstrained.continuousOn

/-- Initial point of an admissible trajectory belongs to `closure (freeSpace Xobst)`. -/
theorem IsAdmissibleTraj.mem_closure_freeSpace_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {Xobst : Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) : x ∈ closure (freeSpace Xobst) := by
  rw [← hπ.unconstrained.start_eq]
  exact hπ.mem_closure 0 ⟨le_rfl, hπ.unconstrained.nonneg⟩

/-- Terminal point of an admissible trajectory belongs to `closure (freeSpace Xobst)`. -/
theorem IsAdmissibleTraj.mem_closure_freeSpace_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {Xobst : Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) : y ∈ closure (freeSpace Xobst) := by
  rw [← hπ.unconstrained.end_eq]
  exact hπ.mem_closure T ⟨hπ.unconstrained.nonneg, le_rfl⟩

/-- Restricting an unconstrained trajectory on `[0, T]` to `[0, t]` for `t ∈ [0, T]`. -/
theorem IsUnconstrainedTraj.mono_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T t : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (ht0 : 0 ≤ t) (htT : t ≤ T) : IsUnconstrainedTraj F x (π t) t π :=
  IsUnconstrainedTraj.mk ht0 hπ.start_eq rfl (hπ.sol.mono le_rfl ht0 htT)

/-- Restricting an admissible trajectory on `[0, T]` to `[0, t]` for `t ∈ [0, T]`. -/
theorem IsAdmissibleTraj.mono_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {x y : E} {T t : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IsAdmissibleTraj F Xobst x (π t) t π :=
  IsAdmissibleTraj.mk (hπ.unconstrained.mono_right ht0 htT)
    fun s hs ↦ hπ.mem_closure s ⟨hs.1, hs.2.trans htT⟩

/-- Time-shifting the suffix of an unconstrained trajectory on `[t, T]` to `[0, T - t]`. -/
theorem IsUnconstrainedTraj.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T t : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IsUnconstrainedTraj F (π t) y (T - t) (fun s ↦ π (t + s)) := by
  have hsub : ODE.IsNonautDiffInclusionSolOn (fun _ z ↦ F z) (0 + t) ((T - t) + t) π := by
    simpa only [zero_add, sub_add_cancel] using hπ.sol.mono ht0 (by linarith) le_rfl
  have hsh := hsub.shift
  have hfun : (fun s ↦ π (s + t)) = fun s ↦ π (t + s) := funext fun s ↦ by rw [add_comm]
  rw [hfun] at hsh
  exact IsUnconstrainedTraj.mk (sub_nonneg.mpr htT) (by simp)
    (by simp [add_sub_cancel, hπ.end_eq]) hsh

/-- Time-shifting the suffix of an admissible trajectory on `[t, T]` to `[0, T - t]`. -/
theorem IsAdmissibleTraj.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {x y : E} {T t : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IsAdmissibleTraj F Xobst (π t) y (T - t) (fun s ↦ π (t + s)) :=
  IsAdmissibleTraj.mk (hπ.unconstrained.shift ht0 htT)
    fun s hs ↦ hπ.mem_closure (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Concatenating two unconstrained trajectories `π₁` on `[0, T₁]` and `π₂` on `[0, T₂]`. -/
theorem IsUnconstrainedTraj.concat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x z y : E} {T₁ T₂ : ℝ} {π₁ π₂ : ℝ → E}
    (h₁ : IsUnconstrainedTraj F x z T₁ π₁) (h₂ : IsUnconstrainedTraj F z y T₂ π₂) :
    IsUnconstrainedTraj F x y (T₁ + T₂) (fun t ↦ if t ≤ T₁ then π₁ t else π₂ (t - T₁)) := by
  let π₂s : ℝ → E := fun t ↦ π₂ (t - T₁)
  have h₂' : ODE.IsNonautDiffInclusionSolOn (fun _ w ↦ F w) T₁ (T₁ + T₂) π₂s := by
    obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := h₂.sol
    refine ⟨fun u ↦ v₂ (u - T₁), ?_, fun t ht ↦ ?_, ?_⟩
    · have hc := hv₂.comp_sub_right T₁
      simpa only [zero_add, add_comm T₁ T₂] using hc
    · dsimp only [π₂s]
      rw [sub_self, hrep₂ (t - T₁) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩,
        intervalIntegral.integral_comp_sub_right v₂ T₁, sub_self]
    · rw [ae_restrict_iff' measurableSet_Icc] at hae₂ ⊢
      have hmp := (measurePreserving_sub_right (volume : Measure ℝ) T₁).quasiMeasurePreserving.ae
        hae₂
      filter_upwards [hmp] with t ht htmem
      exact ht ⟨sub_nonneg.mpr htmem.1, by linarith [htmem.2]⟩
  have hcat := h₁.sol.concat h₁.nonneg (by linarith [h₂.nonneg]) h₂'
    (by simp [π₂s, h₁.end_eq, h₂.start_eq])
  refine IsUnconstrainedTraj.mk (by linarith [h₁.nonneg, h₂.nonneg])
    (by simp [h₁.nonneg, h₁.start_eq]) ?_ hcat
  rcases eq_or_lt_of_le h₂.nonneg with hT₂0 | hT₂pos
  · simp [← hT₂0, h₁.end_eq, ← h₂.end_eq, h₂.start_eq]
  · rw [ite_eq_right (not_le_of_gt (by linarith : T₁ < T₁ + T₂))]
    simp [h₂.end_eq]

/-- Concatenating two admissible trajectories `π₁ ∈ Π(x, z)` and `π₂ ∈ Π(z, y)`. -/
theorem IsAdmissibleTraj.concat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {x z y : E} {T₁ T₂ : ℝ} {π₁ π₂ : ℝ → E}
    (h₁ : IsAdmissibleTraj F Xobst x z T₁ π₁) (h₂ : IsAdmissibleTraj F Xobst z y T₂ π₂) :
    IsAdmissibleTraj F Xobst x y (T₁ + T₂)
      (fun t ↦ if t ≤ T₁ then π₁ t else π₂ (t - T₁)) := by
  refine IsAdmissibleTraj.mk (h₁.unconstrained.concat h₂.unconstrained) fun t ht ↦ ?_
  by_cases hle : t ≤ T₁
  · rw [ite_eq_left hle]; exact h₁.mem_closure t ⟨ht.1, hle⟩
  · rw [ite_eq_right hle]
    exact h₂.mem_closure (t - T₁) ⟨sub_nonneg.mpr (lt_of_not_ge hle).le, by linarith [ht.2]⟩

/-- A.e. velocity bound for any unconstrained trajectory inside its compact image. -/
theorem IsUnconstrainedTraj.ae_norm_vel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {x y : E} {T : ℝ} {π v : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π)
    (hv_int : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, π t = π 0 + ∫ s in (0 : ℝ)..t, v s)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ F (π t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖v t‖ ≤ M := by
  have hcont : ContinuousOn π (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hπ.nonneg ⟨v, hv_int, hrep⟩
  have hKc : IsCompact (π '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hcont
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact hKc
  refine ⟨M, hM0, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  exact hM (π t) ⟨t, htmem, rfl⟩ (v t) ht

/-- Integrability of `s ↦ ψ (π s, v s)` along an unconstrained trajectory. -/
theorem IsUnconstrainedTraj.intervalIntegrable_cost {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) {x y : E} {T : ℝ} {π v : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π)
    (hv_int : IntervalIntegrable v volume 0 T)
    (hrep : ∀ t ∈ Set.Icc 0 T, π t = π 0 + ∫ s in (0 : ℝ)..t, v s)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), v t ∈ F (π t)) :
    IntervalIntegrable (fun t ↦ ψ (π t, v t)) volume 0 T := by
  have hcont : ContinuousOn π (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hπ.nonneg ⟨v, hv_int, hrep⟩
  obtain ⟨vM, _, hvM⟩ := hπ.ae_norm_vel_le hF hv_int hrep hae
  have hv_aesm : AEStronglyMeasurable v (volume.restrict (Set.Icc 0 T)) :=
    hv_int.1.aestronglyMeasurable.mono_measure (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm.le
  have hπ_aesm : AEStronglyMeasurable π (volume.restrict (Set.Icc 0 T)) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  have hψ_aesm : AEStronglyMeasurable (fun t ↦ ψ (π t, v t)) (volume.restrict (Set.Icc 0 T)) :=
    hψ_cont.comp_aestronglyMeasurable (hπ_aesm.prodMk hv_aesm)
  have h_prod_cp : IsCompact ((π '' Set.Icc 0 T) ×ˢ Metric.closedBall (0 : E) vM) :=
    (isCompact_Icc.image_of_continuousOn hcont).prod (isCompact_closedBall 0 vM)
  obtain ⟨B, hB⟩ := h_prod_cp.exists_bound_of_continuousOn hψ_cont.continuousOn
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hπ.nonneg).mpr ?_
  refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' hψ_aesm ?_
  filter_upwards [hvM, ae_restrict_mem measurableSet_Icc] with t hvt htmem
  exact hB (π t, v t)
    ⟨⟨t, htmem, rfl⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hvt⟩

/-- Evaluating `trajCost` on a subinterval `[0, t]` via any velocity representative on `[0, T]`.
-/
theorem trajCost_eq_integral_vel_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → Set E} {ψ : E × E → ℝ} {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    {π v : ℝ → E} (hv : IntervalIntegrable v volume 0 T)
    (hrep : ∀ s ∈ Set.Icc 0 T, π s = π 0 + ∫ u in (0 : ℝ)..s, v u)
    (hF : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), v s ∈ F (π s)) :
    trajCost ψ t π = ∫ s in (0 : ℝ)..t, ψ (π s, v s) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right htT
  have hv' : IntervalIntegrable v volume 0 t :=
    hv.mono_set (by rw [uIcc_of_le ht0, uIcc_of_le (ht0.trans htT)]; exact hsub)
  exact trajCost_eq_integral_vel ht0 hv' (fun s hs ↦ hrep s (hsub hs))
    (ae_restrict_of_ae_restrict_of_subset hsub hF)

/-- Continuity of `t ↦ trajCost ψ t π` on `[0, T]`. -/
theorem continuousOn_trajCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) : ContinuousOn (fun t ↦ trajCost ψ t π) (Set.Icc 0 T) := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := hπ.intervalIntegrable_cost hF hψ_cont hv hrep hae
  have hint_on : IntegrableOn (fun s ↦ ψ (π s, v s)) (Set.uIcc 0 T) := by
    rw [uIcc_of_le hπ.nonneg]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hπ.nonneg).mp hint
  have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, ψ (π s, v s)) (Set.Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval hint_on).mono
      (by rw [uIcc_of_le hπ.nonneg])
  refine hprim.congr fun t ht ↦ ?_
  exact trajCost_eq_integral_vel_of_le ht.1 ht.2 hv hrep hae

/-- Monotonicity of `trajCost ψ t π` in `t ∈ [0, T]` when `ψ ≥ 0`. -/
theorem trajCost_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_nn : ∀ p, 0 ≤ ψ p) {x y : E} {T t₁ t₂ : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    trajCost ψ t₁ π ≤ trajCost ψ t₂ π := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := hπ.intervalIntegrable_cost hF hψ_cont hv hrep hae
  rw [trajCost_eq_integral_vel_of_le ht₁ (ht₁₂.trans ht₂) hv hrep hae,
    trajCost_eq_integral_vel_of_le (ht₁.trans ht₁₂) ht₂ hv hrep hae]
  have hsub1 : Set.uIcc 0 t₁ ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le ht₁, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_right (ht₁₂.trans ht₂)
  have hsub2 : Set.uIcc t₁ t₂ ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le ht₁₂, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc ht₁ ht₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1)
    (hint.mono_set hsub2)]
  have hnn : 0 ≤ ∫ s in t₁..t₂, ψ (π s, v s) :=
    intervalIntegral.integral_nonneg ht₁₂ fun s _ ↦ hψ_nn _
  linarith

/-- Strict monotonicity of `trajCost ψ t π` on `[0, T]` under `HasPosRunningCost ψ`. -/
theorem trajCost_lt_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {x y : E} {T t₁ t₂ : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ T) :
    trajCost ψ t₁ π < trajCost ψ t₂ π := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := hπ.intervalIntegrable_cost hF hψ.continuous hv hrep hae
  have hcont := hπ.continuousOn
  obtain ⟨vM, hvM0, hvM⟩ := hπ.ae_norm_vel_le hF hv hrep hae
  let Kprod : Set (E × E) := (π '' Set.Icc 0 T) ×ˢ Metric.closedBall (0 : E) vM
  have hKc : IsCompact Kprod :=
    (isCompact_Icc.image_of_continuousOn hcont).prod (isCompact_closedBall 0 vM)
  have hKne : Kprod.Nonempty :=
    ⟨(π t₁, 0), ⟨t₁, ⟨ht₁, ht₁₂.le.trans ht₂⟩, rfl⟩, Metric.mem_closedBall_self hvM0⟩
  obtain ⟨p₀, _, hp₀_min⟩ := hKc.exists_isMinOn hKne hψ.continuous.continuousOn
  have hc₀ : 0 < ψ p₀ := hψ.pos p₀
  rw [trajCost_eq_integral_vel_of_le ht₁ (ht₁₂.le.trans ht₂) hv hrep hae,
    trajCost_eq_integral_vel_of_le (ht₁.trans ht₁₂.le) ht₂ hv hrep hae]
  have hsub1 : Set.uIcc 0 t₁ ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le ht₁, uIcc_of_le hπ.nonneg]
    exact Set.Icc_subset_Icc_right (ht₁₂.le.trans ht₂)
  have hsub2 : Set.uIcc t₁ t₂ ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le ht₁₂.le, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc ht₁ ht₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1)
    (hint.mono_set hsub2)]
  have h_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc t₁ t₂)), ψ p₀ ≤ ψ (π s, v s) := by
    have hvM' := ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ht₁ ht₂) hvM
    filter_upwards [hvM', ae_restrict_mem measurableSet_Icc] with s hs_v hs_I
    exact hp₀_min ⟨⟨s, Set.Icc_subset_Icc ht₁ ht₂ hs_I, rfl⟩,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hs_v⟩
  have hle := intervalIntegral.integral_mono_ae_restrict ht₁₂.le intervalIntegrable_const
    (hint.mono_set hsub2) h_ae
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  nlinarith

/-- Additivity of `trajCost` when splitting an unconstrained trajectory at `t ∈ [0, T]`. -/
theorem trajCost_eq_add_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ_cont : Continuous ψ)
    {x y : E} {T t : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    trajCost ψ T π = trajCost ψ t π + trajCost ψ (T - t) (fun s ↦ π (t + s)) := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := hπ.intervalIntegrable_cost hF hψ_cont hv hrep hae
  have hv_sh : IntervalIntegrable (fun s ↦ v (t + s)) volume 0 (T - t) := by
    have hfun : (fun s ↦ v (t + s)) = fun s ↦ v (s + t) := funext fun s ↦ by rw [add_comm]
    rw [hfun]
    have hsub : Set.uIcc t T ⊆ Set.uIcc 0 T := by
      rw [uIcc_of_le htT, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_left ht0
    simpa only [sub_self] using (hv.mono_set hsub).comp_add_right t
  have hrep_sh : ∀ s ∈ Set.Icc 0 (T - t), π (t + s) = π (t + 0) + ∫ u in (0 : ℝ)..s, v (t + u) := by
    intro s hs
    rw [add_zero]
    have hsub : Set.uIcc t (t + s) ⊆ Set.uIcc 0 T := by
      rw [uIcc_of_le (by linarith [hs.1]), uIcc_of_le hπ.nonneg]
      exact Set.Icc_subset_Icc ht0 (by linarith [hs.2])
    have hfun : (fun u ↦ v (t + u)) = fun u ↦ v (u + t) := funext fun u ↦ by rw [add_comm]
    rw [hfun, intervalIntegral.integral_comp_add_right v t, zero_add, add_comm s t,
      hrep (t + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      hrep t ⟨ht0, htT⟩, add_assoc]
    congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hv.mono_set (by
        rw [uIcc_of_le ht0, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_right htT))
      (hv.mono_set hsub)).symm
  have hae_sh : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (T - t))), v (t + s) ∈ F (π (t + s)) := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    have hmp := (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae hae
    filter_upwards [hmp] with s hs hsmem
    exact hs ⟨by linarith [hsmem.1], by linarith [hsmem.2]⟩
  rw [trajCost_eq_integral_vel hπ.nonneg hv hrep hae,
    trajCost_eq_integral_vel_of_le ht0 htT hv hrep hae,
    trajCost_eq_integral_vel (sub_nonneg.mpr htT) hv_sh hrep_sh hae_sh]
  have hsub1 : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le ht0, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_right htT
  have hsub2 : Set.uIcc t T ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le htT, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_left ht0
  have hcomp : ∫ s in (0 : ℝ)..(T - t), ψ (π (t + s), v (t + s)) =
      ∫ s in t..T, ψ (π s, v s) := by
    have hfun : (fun s ↦ ψ (π (t + s), v (t + s))) = fun s ↦ ψ (π (s + t), v (s + t)) :=
      funext fun s ↦ by rw [add_comm]
    rw [hfun, intervalIntegral.integral_comp_add_right (fun s ↦ ψ (π s, v s)) t, zero_add,
      sub_add_cancel]
  rw [hcomp, intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub1)
    (hint.mono_set hsub2)]

/-- Additivity of `trajCost` under concatenation of unconstrained trajectories. -/
theorem trajCost_concat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ_cont : Continuous ψ)
    {x z y : E} {T₁ T₂ : ℝ} {π₁ π₂ : ℝ → E}
    (h₁ : IsUnconstrainedTraj F x z T₁ π₁) (h₂ : IsUnconstrainedTraj F z y T₂ π₂) :
    trajCost ψ (T₁ + T₂) (fun t ↦ if t ≤ T₁ then π₁ t else π₂ (t - T₁)) =
      trajCost ψ T₁ π₁ + trajCost ψ T₂ π₂ := by
  let π := fun t ↦ if t ≤ T₁ then π₁ t else π₂ (t - T₁)
  have hcat := h₁.concat h₂
  have h1 := trajCost_eq_add_shift hF hψ_cont hcat h₁.nonneg (by linarith [h₂.nonneg])
  have hpre : trajCost ψ T₁ π = trajCost ψ T₁ π₁ := by
    obtain ⟨v₁, hv₁, hrep₁, hae₁⟩ := h₁.sol
    have hrep_cat : ∀ t ∈ Set.Icc 0 T₁, π t = π 0 + ∫ s in (0 : ℝ)..t, v₁ s := fun t ht ↦ by
      simp only [π, ite_eq_left h₁.nonneg, ite_eq_left ht.2]
      exact hrep₁ t ht
    have hae_cat : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T₁)), v₁ t ∈ F (π t) := by
      filter_upwards [hae₁, ae_restrict_mem measurableSet_Icc] with t ht htmem
      simpa only [π, ite_eq_left htmem.2] using ht
    rw [trajCost_eq_integral_vel h₁.nonneg hv₁ hrep_cat hae_cat,
      trajCost_eq_integral_vel h₁.nonneg hv₁ hrep₁ hae₁]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [uIoc_of_le h₁.nonneg] at ht
    simp only [π, ite_eq_left ht.2]
  have hsuf : trajCost ψ (T₁ + T₂ - T₁) (fun s ↦ π (T₁ + s)) = trajCost ψ T₂ π₂ := by
    rw [add_sub_cancel_left]
    obtain ⟨v₂, hv₂, hrep₂, hae₂⟩ := h₂.sol
    have hπs : ∀ s ≥ 0, π (T₁ + s) = π₂ s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs with rfl | hpos
      · simp [π, h₁.end_eq, h₂.start_eq]
      · simp [π, ite_eq_right (not_le_of_gt (by linarith : T₁ < T₁ + s))]
    have hrep_s : ∀ s ∈ Set.Icc 0 T₂, π (T₁ + s) = π (T₁ + 0) + ∫ u in (0 : ℝ)..s, v₂ u :=
      fun s hs ↦ by
        rw [hπs s hs.1, hπs 0 le_rfl]
        exact hrep₂ s hs
    have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T₂)), v₂ s ∈ F (π (T₁ + s)) := by
      filter_upwards [hae₂, ae_restrict_mem measurableSet_Icc] with s hs hsmem
      rwa [hπs s hsmem.1]
    rw [trajCost_eq_integral_vel h₂.nonneg hv₂ hrep_s hae_s,
      trajCost_eq_integral_vel h₂.nonneg hv₂ hrep₂ hae₂]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hs
    rw [uIoc_of_le h₂.nonneg] at hs
    rw [hπs s hs.1.le]
  rw [h1, hpre, hsuf]

/-- Upper bound `T ≤ trajCost / c₀` under uniformly positive running cost. -/
theorem IsUnconstrainedTraj.time_le_of_cost_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hψ_ge : ∀ p, c₀ ≤ ψ p)
    {x y : E} {T B : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (hcost : trajCost ψ T π ≤ B) : T ≤ B / c₀ := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := hπ.intervalIntegrable_cost hF hψ_cont hv hrep hae
  have hlow : c₀ * T ≤ trajCost ψ T π := by
    rw [trajCost_eq_integral_vel hπ.nonneg hv hrep hae]
    have h1 := intervalIntegral.integral_mono_on hπ.nonneg intervalIntegrable_const hint
      fun t _ ↦ hψ_ge (π t, v t)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
  exact (le_div_iff₀ hc₀).mpr (by nlinarith)

/-- Explicit-constant forward Gronwall bound for unconstrained trajectories. -/
theorem IsUnconstrainedTraj.norm_le_gronwall_of_linearGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hlin : ∀ z : E, ∀ v ∈ F z, ‖v‖ ≤ γ * ‖z‖ + c) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) :
    ∀ t ∈ Set.Icc 0 T, ‖π t‖ ≤ (‖x‖ + c / γ) * Real.exp (γ * T) := by
  intro t ht
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  let V : ℝ → ℝ := fun s ↦ (‖x‖ + c / γ) + ∫ u in (0 : ℝ)..s, ‖v u‖
  have hV_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), deriv V s ≤ -(-γ) * V s := by
    have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hπ.nonneg hv.norm
      (γ := V) (fun s _ ↦ by simp [V])
    filter_upwards [hae_d, hae, ae_restrict_mem measurableSet_Icc] with s hds hvs hsI
    have hnorm_π : ‖π s‖ ≤ V s - c / γ := by
      have h1 := hrep s hsI
      rw [hπ.start_eq] at h1
      have htri : ‖π s‖ ≤ ‖x‖ + ‖∫ u in (0 : ℝ)..s, v u‖ := by
        rw [h1]; exact norm_add_le x _
      have hint_norm : ‖∫ u in (0 : ℝ)..s, v u‖ ≤ ∫ u in (0 : ℝ)..s, ‖v u‖ :=
        intervalIntegral.norm_integral_le_integral_norm hsI.1
      dsimp only [V]
      linarith
    have hvel := hlin (π s) (v s) hvs
    have hcancel : γ * (V s - c / γ) + c = γ * V s := by
      field_simp [hγ.ne']
      ring
    rw [hds.deriv, neg_neg]
    nlinarith [mul_le_mul_of_nonneg_left hnorm_π hγ.le]
  have hV_sub : ODE.IsAbsolutelyContinuousOn V 0 t :=
    ⟨fun s ↦ ‖v s‖, hv.norm.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_right ht.2),
      fun s _ ↦ by simp [V]⟩
  have hV_decay := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht.1 hV_sub
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hV_ae)
  have hπ_le_V : ‖π t‖ ≤ V t := by
    have h1 := hrep t ht
    rw [hπ.start_eq] at h1
    have htri : ‖π t‖ ≤ ‖x‖ + ‖∫ u in (0 : ℝ)..t, v u‖ := by
      rw [h1]; exact norm_add_le x _
    have hint_norm : ‖∫ u in (0 : ℝ)..t, v u‖ ≤ ∫ u in (0 : ℝ)..t, ‖v u‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have hcg : 0 ≤ c / γ := div_nonneg hc.le hγ.le
    dsimp only [V]
    linarith
  have hV0 : V 0 = ‖x‖ + c / γ := by simp [V]
  rw [hV0, sub_zero, neg_neg] at hV_decay
  have hexp_le : Real.exp (γ * t) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ.le)
  have hpos : 0 ≤ ‖x‖ + c / γ := add_nonneg (norm_nonneg _) (div_nonneg hc.le hγ.le)
  calc ‖π t‖ ≤ V t := hπ_le_V
    _ ≤ (‖x‖ + c / γ) * Real.exp (γ * t) := hV_decay
    _ ≤ (‖x‖ + c / γ) * Real.exp (γ * T) := mul_le_mul_of_nonneg_left hexp_le hpos

/-- Explicit-constant backward Gronwall bound in terms of the terminal point `y = π T`. -/
theorem IsUnconstrainedTraj.rev_norm_le_gronwall_of_linearGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c)
    (hlin : ∀ z : E, ∀ v ∈ F z, ‖v‖ ≤ γ * ‖z‖ + c) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) :
    ∀ t ∈ Set.Icc 0 T, ‖π t‖ ≤ (‖y‖ + c / γ) * Real.exp (γ * T) := by
  have hrev := (ODE.isNonautDiffInclusionSolOn_timeReverse hπ.nonneg).mp hπ.sol
  have hπ_rev : IsUnconstrainedTraj (fun z ↦ -F z) y x T (fun s ↦ π (T - s)) :=
    IsUnconstrainedTraj.mk hπ.nonneg (by simp [hπ.end_eq]) (by simp [hπ.start_eq]) hrev
  have hlin_neg : ∀ z : E, ∀ v ∈ -F z, ‖v‖ ≤ γ * ‖z‖ + c := fun z v hv ↦ by
    rw [← norm_neg]; exact hlin z (-v) (Set.mem_neg.mp hv)
  have hbd := hπ_rev.norm_le_gronwall_of_linearGrowth hγ hc hlin_neg
  intro t ht
  simpa [sub_sub_cancel] using hbd (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩

end TrajectoryAlgebra

/-! ## 3. Quasi-Metric Properties of `costDist` -/

section QuasiMetric

/-- Upper bound on `costDist` from any admissible trajectory. -/
theorem costDist_le_of_isAdmissibleTraj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {ψ : E × E → ℝ} {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) :
    costDist F Xobst ψ x y ≤ ENNReal.ofReal (trajCost ψ T π) := by
  rw [costDist_def]
  exact sInf_le ⟨T, π, hπ, rfl⟩

/-- Extracting an admissible trajectory from a strict upper bound on `costDist`. -/
theorem exists_isAdmissibleTraj_of_costDist_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {Xobst : Set E} {ψ : E × E → ℝ} {x y : E} {r : ℝ≥0∞}
    (h : costDist F Xobst ψ x y < r) :
    ∃ T π, IsAdmissibleTraj F Xobst x y T π ∧ ENNReal.ofReal (trajCost ψ T π) < r := by
  rw [costDist_def] at h
  obtain ⟨s, ⟨T, π, hπ, rfl⟩, hs⟩ := sInf_lt_iff.mp h
  exact ⟨T, π, hπ, hs⟩

/-- Zero self-distance for states in `closure (freeSpace Xobst)`. -/
@[simp]
theorem costDist_self_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Set E) (Xobst : Set E) (ψ : E × E → ℝ) {x : E}
    (hx : x ∈ closure (freeSpace Xobst)) :
    costDist F Xobst ψ x x = 0 := by
  refine le_antisymm ?_ bot_le
  have hle := costDist_le_of_isAdmissibleTraj (ψ := ψ) (isAdmissibleTraj_refl F Xobst hx)
  simpa using hle

/-- Strict positivity of `costDist F Xobst ψ x y` for distinct points `x ≠ y`. -/
theorem costDist_pos_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} {ψ : E × E → ℝ}
    (hψ : HasPosRunningCost ψ) {x y : E} (hne : x ≠ y) :
    0 < costDist F Xobst ψ x y := by
  let r : ℝ := min 1 (‖x - y‖ / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  let K : Set E := Metric.closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact hK
  let Kprod : Set (E × E) := K ×ˢ Metric.closedBall (0 : E) M
  have hKc : IsCompact Kprod := hK.prod (isCompact_closedBall 0 M)
  have hKne : Kprod.Nonempty := ⟨(x, 0), Metric.mem_closedBall_self hr.le,
    Metric.mem_closedBall_self hM0⟩
  obtain ⟨p₀, _, hp₀_min⟩ := hKc.exists_isMinOn hKne hψ.continuous.continuousOn
  have hc₀ : 0 < ψ p₀ := hψ.pos p₀
  let δ : ℝ := ψ p₀ * r / (M + 1)
  have hδ : 0 < δ := by positivity
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) ?_
  rw [costDist_def]
  refine le_sInf ?_
  rintro _ ⟨T, π, hπ, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨v, hv, hrep, hae⟩ := hπ.unconstrained.sol
  have hcont := hπ.continuousOn
  by_cases hall : ∀ t ∈ Set.Icc 0 T, π t ∈ K
  · have hnorm_yx : 2 * r ≤ ‖y - x‖ := by
      have : r ≤ ‖x - y‖ / 2 := min_le_right _ _
      rw [norm_sub_rev]
      linarith
    have hnorm_diff : ‖y - x‖ ≤ M * T := by
      have h1 := hrep T ⟨hπ.unconstrained.nonneg, le_rfl⟩
      rw [hπ.unconstrained.start_eq, hπ.unconstrained.end_eq] at h1
      have h2 : y - x = ∫ s in (0 : ℝ)..T, v s := by rw [h1]; abel
      rw [h2]
      have hbd : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ‖v s‖ ≤ M := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
        exact hM (π s) (hall s hsI) (v s) hs
      have hle : ‖∫ s in (0 : ℝ)..T, v s‖ ≤ ∫ s in (0 : ℝ)..T, ‖v s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hπ.unconstrained.nonneg
      have hle2 := intervalIntegral.integral_mono_ae_restrict hπ.unconstrained.nonneg hv.norm
        intervalIntegrable_const hbd
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle.trans hle2
    have hT_ge : r / (M + 1) ≤ T := by
      have hM1 : 0 < M + 1 := by positivity
      rw [div_le_iff₀ hM1]
      nlinarith
    have hcost_ge : ψ p₀ * T ≤ trajCost ψ T π := by
      rw [trajCost_eq_integral_vel hπ.unconstrained.nonneg hv hrep hae]
      have hbd : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ψ p₀ ≤ ψ (π s, v s) := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
        have hv_norm : ‖v s‖ ≤ M := hM (π s) (hall s hsI) (v s) hs
        exact hp₀_min ⟨hall s hsI,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm⟩
      have h1 := intervalIntegral.integral_mono_ae_restrict hπ.unconstrained.nonneg
        intervalIntegrable_const (hπ.unconstrained.intervalIntegrable_cost hF hψ.continuous
          hv hrep hae) hbd
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have h1 : ψ p₀ * (r / (M + 1)) ≤ ψ p₀ * T := mul_le_mul_of_nonneg_left hT_ge hc₀.le
    nlinarith [show δ = ψ p₀ * (r / (M + 1)) by dsimp [δ]; ring]
  · push Not at hall
    obtain ⟨t₁, ht₁, ht₁_out⟩ := hall
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at ht₁_out
    let S : Set ℝ := {s ∈ Set.Icc 0 T | r ≤ ‖π s - x‖}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, ht₁_out.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    have hcont_n : ContinuousOn (fun s ↦ ‖π s - x‖) (Set.Icc 0 T) :=
      (hcont.sub continuousOn_const).norm
    have hS_cl : IsClosed S :=
      hcont_n.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hs₀_gt : 0 < s₀ := by
      refine lt_of_le_of_ne hs₀_mem.1.1 (fun h0 ↦ ?_)
      have h_eq := hs₀_mem.2
      rw [← h0, hπ.unconstrained.start_eq, sub_self, norm_zero] at h_eq
      linarith
    have hs₀_le : ‖π s₀ - x‖ ≤ r := by
      by_contra hgt
      push Not at hgt
      have hnhd := (hcont_n s₀ hs₀_mem.1).preimage_mem_nhdsWithin (Ioi_mem_nhds hgt)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhd
      let s' : ℝ := s₀ - min (s₀ / 2) (δ / 2)
      have hs'_lt : s' < s₀ := by
        have hmin_pos : 0 < min (s₀ / 2) (δ / 2) := lt_min (half_pos hs₀_gt) (half_pos hδ_pos)
        linarith
      have hs'_mem : s' ∈ Set.Icc 0 T := by
        have h1 : min (s₀ / 2) (δ / 2) ≤ s₀ / 2 := min_le_left _ _
        exact ⟨by linarith, hs'_lt.le.trans hs₀_mem.1.2⟩
      have hs'_dist : s' ∈ Metric.ball s₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs'_lt)]
        have h1 : min (s₀ / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
        linarith
      have hs'_S : s' ∈ S := ⟨hs'_mem, (hδ_ball ⟨hs'_dist, hs'_mem⟩).le⟩
      exact absurd (csInf_le hS_bdd hs'_S) (not_le.mpr hs'_lt)
    have hs₀_ball : ∀ s ∈ Set.Icc 0 s₀, π s ∈ K := fun s hs ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · exact hs₀_le
      · by_contra hgt
        push Not at hgt
        exact (not_lt.mpr (csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans hs₀_mem.1.2⟩, hgt.le⟩)) hs_lt
    have hs₀_ge : r / (M + 1) ≤ s₀ := by
      have h1 := hrep s₀ hs₀_mem.1
      rw [hπ.unconstrained.start_eq] at h1
      have h2 : π s₀ - x = ∫ u in (0 : ℝ)..s₀, v u := by rw [h1]; abel
      have hsub : Set.uIcc 0 s₀ ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le hs₀_gt.le, uIcc_of_le hπ.unconstrained.nonneg]
        exact Set.Icc_subset_Icc_right hs₀_mem.1.2
      have hbd : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 s₀)), ‖v u‖ ≤ M := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.Icc_subset_Icc_right hs₀_mem.1.2) hae, ae_restrict_mem measurableSet_Icc]
          with u hu huI
        exact hM (π u) (hs₀_ball u huI) (v u) hu
      have hint_bd := intervalIntegral.integral_mono_ae_restrict hs₀_gt.le
        (hv.mono_set hsub).norm intervalIntegrable_const hbd
      have hnorm_s₀ : r ≤ M * s₀ := by
        calc r ≤ ‖π s₀ - x‖ := hs₀_mem.2
          _ = ‖∫ u in (0 : ℝ)..s₀, v u‖ := by rw [h2]
          _ ≤ ∫ u in (0 : ℝ)..s₀, ‖v u‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs₀_gt.le
          _ ≤ M * s₀ := by
              simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hint_bd
      have hM1 : 0 < M + 1 := by positivity
      rw [div_le_iff₀ hM1]
      nlinarith
    have hcost_s₀ : δ ≤ trajCost ψ s₀ π := by
      have hsub : Set.uIcc 0 s₀ ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le hs₀_gt.le, uIcc_of_le hπ.unconstrained.nonneg]
        exact Set.Icc_subset_Icc_right hs₀_mem.1.2
      have hbd : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 s₀)), ψ p₀ ≤ ψ (π u, v u) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (Set.Icc_subset_Icc_right hs₀_mem.1.2) hae, ae_restrict_mem measurableSet_Icc]
          with u hu huI
        have hv_norm : ‖v u‖ ≤ M := hM (π u) (hs₀_ball u huI) (v u) hu
        exact hp₀_min ⟨hs₀_ball u huI,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm⟩
      have h1 := intervalIntegral.integral_mono_ae_restrict hs₀_gt.le intervalIntegrable_const
        ((hπ.unconstrained.intervalIntegrable_cost hF hψ.continuous hv hrep hae).mono_set hsub)
        hbd
      rw [trajCost_eq_integral_vel_of_le hs₀_gt.le hs₀_mem.1.2 hv hrep hae]
      have h2 : ψ p₀ * s₀ ≤ ∫ u in (0 : ℝ)..s₀, ψ (π u, v u) := by
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
      have h3 : ψ p₀ * (r / (M + 1)) ≤ ψ p₀ * s₀ := mul_le_mul_of_nonneg_left hs₀_ge hc₀.le
      nlinarith [show δ = ψ p₀ * (r / (M + 1)) by dsimp [δ]; ring]
    exact hcost_s₀.trans (trajCost_mono hF hψ.continuous (fun p ↦ (hψ.pos p).le)
      hπ.unconstrained hs₀_gt.le hs₀_mem.1.2 le_rfl)

/-- Definiteness `d_c(x, y) = 0 ↔ x = y` on `closure (freeSpace Xobst)`. -/
theorem costDist_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} {ψ : E × E → ℝ}
    (hψ : HasPosRunningCost ψ) {x y : E} (hx : x ∈ closure (freeSpace Xobst)) :
    costDist F Xobst ψ x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hne
    exact absurd h (costDist_pos_of_ne hF hψ hne).ne'
  · rintro rfl; exact costDist_self_eq_zero F Xobst ψ hx

/-- Triangle inequality `d_c(x, y) ≤ d_c(x, z) + d_c(z, y)` (`sec:DefAss`). -/
theorem costDist_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p) (x z y : E) :
    costDist F Xobst ψ x y ≤ costDist F Xobst ψ x z + costDist F Xobst ψ z y := by
  by_cases hxz : costDist F Xobst ψ x z = ⊤
  · simp [hxz]
  by_cases hzy : costDist F Xobst ψ z y = ⊤
  · simp [hzy]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have h1 : costDist F Xobst ψ x z < costDist F Xobst ψ x z + ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.lt_add_right hxz (ENNReal.ofReal_pos.mpr (half_pos hεr)).ne'
  have h2 : costDist F Xobst ψ z y < costDist F Xobst ψ z y + ENNReal.ofReal ((ε : ℝ) / 2) :=
    ENNReal.lt_add_right hzy (ENNReal.ofReal_pos.mpr (half_pos hεr)).ne'
  obtain ⟨T₁, π₁, hπ₁, hc₁⟩ := exists_isAdmissibleTraj_of_costDist_lt h1
  obtain ⟨T₂, π₂, hπ₂, hc₂⟩ := exists_isAdmissibleTraj_of_costDist_lt h2
  have hcat := hπ₁.concat hπ₂
  have hc_le := costDist_le_of_isAdmissibleTraj (ψ := ψ) hcat
  rw [trajCost_concat hF hψ_cont hπ₁.unconstrained hπ₂.unconstrained] at hc_le
  have hc₁_nn := trajCost_nonneg hψ_nn hπ₁.unconstrained.nonneg π₁
  have hc₂_nn := trajCost_nonneg hψ_nn hπ₂.unconstrained.nonneg π₂
  rw [ENNReal.ofReal_add hc₁_nn hc₂_nn] at hc_le
  have hε_eq : (ENNReal.ofReal ((ε : ℝ) / 2) : ℝ≥0∞) + ENNReal.ofReal ((ε : ℝ) / 2) =
      (ε : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add (half_pos hεr).le (half_pos hεr).le, add_halves,
      ENNReal.ofReal_coe_nnreal]
  have hsum : ENNReal.ofReal (trajCost ψ T₁ π₁) + ENNReal.ofReal (trajCost ψ T₂ π₂) ≤
      costDist F Xobst ψ x z + costDist F Xobst ψ z y + (ε : ℝ≥0∞) := by
    calc ENNReal.ofReal (trajCost ψ T₁ π₁) + ENNReal.ofReal (trajCost ψ T₂ π₂)
        ≤ (costDist F Xobst ψ x z + ENNReal.ofReal ((ε : ℝ) / 2)) +
            (costDist F Xobst ψ z y + ENNReal.ofReal ((ε : ℝ) / 2)) :=
          add_le_add hc₁.le hc₂.le
      _ = costDist F Xobst ψ x z + costDist F Xobst ψ z y +
            (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := by ring
      _ = costDist F Xobst ψ x z + costDist F Xobst ψ z y + (ε : ℝ≥0∞) := by rw [hε_eq]
  exact hc_le.trans hsum

/-- Unconstrained cost-distance never exceeds constrained cost-distance. -/
theorem costDistUnconstrained_le_costDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Set E) (Xobst : Set E) (ψ : E × E → ℝ) (x y : E) :
    costDistUnconstrained F ψ x y ≤ costDist F Xobst ψ x y := by
  rw [costDistUnconstrained_def, costDist_def, costDist_def]
  refine sInf_le_sInf ?_
  rintro r ⟨T, π, hπ, rfl⟩
  exact ⟨T, π, IsAdmissibleTraj.mk hπ.unconstrained fun _ _ ↦ by simp [freeSpace_def], rfl⟩

end QuasiMetric

end Papers.arxiv_2208_07488
