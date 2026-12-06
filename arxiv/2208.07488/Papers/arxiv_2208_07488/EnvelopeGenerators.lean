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
public import Papers.arxiv_2208_07488.TrajectoryAPI
public import Papers.arxiv_2208_07488.CostCompactness
public import Papers.arxiv_2208_07488.PositiveHamiltonian
public import Papers.arxiv_2208_07488.WaveEnvelope

import TauCeti.Topology.Frontier

/-!
# Boundary Discontinuities and Envelope Generators for `arXiv:2208.07488`

Formalizes Sections 5.2–5.3 (`sec:CLRDisc`, L1101–1495) of `arXiv:2208.07488` v1:
- `clearance_eq_zero_of_mem_frontier`, `prop:CliffInteriorDisc` (`rhoMin_ge_of_shelf_nhd`,
  `liminf_clearance_ge_of_shelf_nhd`, `not_continuousAt_clearance_of_shelf_nhd`,
  `not_isEnvelopeGenerator_of_shelf_nhd`), and `prop:CliffForwardDisc`
  (`not_continuousAt_clearance_of_forwardReach_shelf`).
- `lem:NoWitnessesInStarBall` (`not_mem_witnessSet_of_mem_shelfSet`,
  `witnessSet_inter_ball_eq_empty_of_subset_shelfSet`,
  `witnessSet_inter_starBall_eq_empty_of_envGenH1At`, guarded by `clearance F Xobst ψ x < ⊤` since
  when `clearance = ⊤` every `y ∈ frontier Xobst` belongs to `witnessSet`).
- `prop:H1Disc` (`not_continuousAt_clearance_of_envGenH1`), `thm:EnvGenThm` (`envGen_claim1`,
  `envGen_claim2` locating the wave-frontier witness in `ball y₀ r_tilde ∩ freeSpace Xobst` via
  `(H2)`, `isEnvelopeGenerator_of_envGenH1_envGenH2`), and the post-theorem target-ball remark
  (`forwardReach_nonempty_of_starBall_subset_freeSpace`,
  `not_continuousAt_clearance_of_starBall_subset_freeSpace`,
  `isEnvelopeGenerator_of_starBall_subset_freeSpace`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

/-! ## 1. Exit-Cost, Ball Containment, and First-Hit Helpers -/

section Helpers

private lemma exists_vel_cost_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ : HasPosRunningCost ψ) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ψMin ψMax : ℝ, 0 ≤ M ∧ 0 < ψMin ∧ 0 < ψMax ∧
      (∀ z ∈ Metric.closedBall x₀ R, ∀ v ∈ F z, ‖v‖ ≤ M) ∧
      ∀ q ∈ Metric.closedBall x₀ R ×ˢ Metric.closedBall (0 : E) M,
        ψMin ≤ ψ q ∧ ψ q ≤ ψMax := by
  obtain ⟨M, hM0, hM⟩ :=
    hF.marchaud.isLocallyBounded.exists_bound_on_isCompact (isCompact_closedBall x₀ R)
  have hKc := (isCompact_closedBall x₀ R).prod (isCompact_closedBall (0 : E) M)
  have hKne : (Metric.closedBall x₀ R ×ˢ Metric.closedBall (0 : E) M).Nonempty :=
    ⟨(x₀, 0), Metric.mem_closedBall_self hR, Metric.mem_closedBall_self hM0⟩
  obtain ⟨pMin, _, hpMin⟩ := hKc.exists_isMinOn hKne hψ.continuous.continuousOn
  obtain ⟨pMax, _, hpMax⟩ := hKc.exists_isMaxOn hKne hψ.continuous.continuousOn
  exact ⟨M, ψ pMin, ψ pMax, hM0, hψ.pos pMin, hψ.pos pMax, hM, fun q hq ↦ ⟨hpMin hq, hpMax hq⟩⟩

private lemma norm_sub_le_mul_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {K : Set E} {M : ℝ} (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M)
    {x y : E} {T : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ K) : ‖y - x‖ ≤ M * T := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have h1 := hrep T ⟨hπ.nonneg, le_rfl⟩; rw [hπ.start_eq, hπ.end_eq] at h1
  rw [show y - x = ∫ u in (0 : ℝ)..T, v u by rw [h1]; abel]
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    (intervalIntegral.norm_integral_le_integral_norm hπ.nonneg).trans
      (intervalIntegral.integral_mono_ae_restrict hπ.nonneg hv.norm intervalIntegrable_const
        (hae.mp ((ae_restrict_mem measurableSet_Icc).mono fun u huI hu ↦ hM _ (hmem u huI) _ hu)))

private lemma trajCost_le_mul_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {K : Set E} {M ψMax : ℝ} (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M)
    (hψ_le : ∀ q ∈ K ×ˢ Metric.closedBall (0 : E) M, ψ q ≤ ψMax) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) (hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ K) :
    trajCost ψ T π ≤ ψMax * T := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := intervalIntegral.integral_mono_ae_restrict hπ.nonneg
    (hπ.intervalIntegrable_cost hF hψ_cont hv hrep hae) intervalIntegrable_const
    (hae.mp ((ae_restrict_mem measurableSet_Icc).mono fun s hsI hs ↦ hψ_le _ ⟨hmem s hsI,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hM _ (hmem s hsI) _ hs⟩))
  simpa [← trajCost_eq_integral_vel hπ.nonneg hv hrep hae, smul_eq_mul, mul_comm] using hint

private lemma cost_ge_of_mem_closedBall_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ : HasPosRunningCost ψ) {K : Set E} {M ψMin : ℝ} (hM0 : 0 ≤ M) (hψMin : 0 < ψMin)
    (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M) (hψ_ge : ∀ q ∈ K ×ˢ Metric.closedBall (0 : E) M, ψMin ≤ ψ q)
    {x₁ y₁ : E} {T r : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x₁ y₁ T π)
    (hr : r ≤ ‖y₁ - x₁‖) (hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ K) :
    ψMin * (r / (M + 1)) ≤ trajCost ψ T π := by
  have hT_ge : r / (M + 1) ≤ T := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [hr.trans (norm_sub_le_mul_of_mem hM hπ hmem), hπ.nonneg])
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := intervalIntegral.integral_mono_ae_restrict hπ.nonneg intervalIntegrable_const
    (hπ.intervalIntegrable_cost hF hψ.continuous hv hrep hae)
    (hae.mp ((ae_restrict_mem measurableSet_Icc).mono fun u huI hu ↦ hψ_ge _ ⟨hmem u huI,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hM _ (hmem u huI) _ hu⟩))
  rw [← trajCost_eq_integral_vel hπ.nonneg hv hrep hae, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hint
  nlinarith [mul_le_mul_of_nonneg_left hT_ge hψMin.le]

private lemma exists_first_exit_norm_eq {E : Type*} [NormedAddCommGroup E] {π : ℝ → E}
    {x₀ : E} {T r : ℝ} (hπ0 : ‖π 0 - x₀‖ < r) (hcont : ContinuousOn π (Set.Icc 0 T))
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₁_ge : r ≤ ‖π t₁ - x₀‖) :
    ∃ s₀ ∈ Set.Ioc 0 T, ‖π s₀ - x₀‖ = r ∧ ∀ s ∈ Set.Icc 0 s₀, π s ∈ Metric.closedBall x₀ r := by
  have hcf : ContinuousOn (fun s ↦ ‖π s - x₀‖) (Set.Icc 0 t₁) :=
    ((hcont.mono (Set.Icc_subset_Icc_right ht₁.2)).sub continuousOn_const).norm
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc ht₁.1 hcf ⟨hπ0.le, ht₁_ge⟩
  let S := {s ∈ Set.Icc 0 t₁ | ‖π s - x₀‖ = r}; have hSb : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  have hs₀ : sInf S ∈ S := (hcf.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨s₁, hs₁, hs₁_eq⟩ hSb
  refine ⟨sInf S, ⟨lt_of_le_of_ne hs₀.1.1 fun h0 ↦ by linarith [h0 ▸ hs₀.2],
    hs₀.1.2.trans ht₁.2⟩, hs₀.2, fun s hs ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt
  obtain ⟨s', hs', hs'_eq⟩ := intermediate_value_Icc hs.1
    (hcf.mono (Set.Icc_subset_Icc_right (hs.2.trans hs₀.1.2))) ⟨hπ0.le, hgt.le⟩
  exact (not_lt.mpr (csInf_le hSb ⟨⟨hs'.1, hs'.2.trans (hs.2.trans hs₀.1.2)⟩, hs'_eq⟩))
    (hs'.2.trans_lt (lt_of_le_of_ne hs.2 fun heq ↦ by linarith [heq ▸ hs₀.2]))

private lemma exists_traj_mem_ball_of_start_mem_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) (y₀ : E) {r₁ R : ℝ}
    (hR_pos : 0 ≤ R) (hR : r₁ < R) :
    ∃ ρ_exit > (0 : ℝ), ∀ {x y : E} {T : ℝ} {π : ℝ → E}, x ∈ Metric.ball y₀ r₁ →
      IsUnconstrainedTraj F x y T π → trajCost ψ T π < ρ_exit →
      ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball y₀ R := by
  obtain ⟨M, ψMin, _, hM0, hψMin, _, hM, hψ_bd⟩ := exists_vel_cost_bounds hF hψ y₀ hR_pos
  refine ⟨ψMin * ((R - r₁) / (M + 1)), mul_pos hψMin (div_pos (sub_pos.mpr hR) (by positivity)),
    fun {x y T π} hx hπ hc t ht ↦ by_contra fun hnot ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
  obtain ⟨s₀, hs₀, hnorm, hball⟩ := exists_first_exit_norm_eq
    (by rw [hπ.start_eq, ← dist_eq_norm]; exact (Metric.mem_ball.mp hx).trans hR)
    hπ.continuousOn ht hnot
  have hdiff : R - r₁ ≤ ‖π s₀ - x‖ := by
    have htri := norm_sub_norm_le (π s₀ - y₀) (x - y₀); rw [sub_sub_sub_cancel_right, hnorm] at htri
    linarith [show ‖x - y₀‖ < r₁ by simpa [Metric.mem_ball, dist_eq_norm] using hx]
  exact absurd ((cost_ge_of_mem_closedBall_end hF hψ hM0 hψMin hM (fun q hq ↦ (hψ_bd q hq).1)
    (hπ.mono_right hs₀.1.le hs₀.2) hdiff hball).trans (trajCost_mono hF hψ.continuous
    (fun p ↦ (hψ.pos p).le) hπ hs₀.1.le hs₀.2 le_rfl)) (not_le.mpr hc)

private lemma exists_first_hit_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {x w : E}
    (hx : x ∈ freeSpace Xobst) (hw : w ∈ Xobst) {T : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x w T π) :
    ∃ τ ∈ Set.Ioc 0 T, π τ ∈ frontier Xobst ∧ (∀ t ∈ Set.Ico 0 τ, π t ∈ freeSpace Xobst) ∧
      IsAdmissibleTraj F Xobst x (π τ) τ π ∧ trajCost ψ τ π ≤ trajCost ψ T π := by
  let S : Set ℝ := {t ∈ Set.Icc 0 T | π t ∈ Xobst}
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩; let τ : ℝ := sInf S
  have hτ_mem : τ ∈ S := (hπ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hX).csInf_mem
    ⟨T, ⟨hπ.unconstrained.nonneg, le_rfl⟩, show π T ∈ Xobst from hπ.unconstrained.end_eq ▸ hw⟩
    hS_bdd
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦
    (mem_freeSpace_iff.mp hx) (by simpa [← h0, hπ.unconstrained.start_eq] using hτ_mem.2)
  have hfree : ∀ t ∈ Set.Ico 0 τ, π t ∈ freeSpace Xobst := fun t ht ↦
    mem_freeSpace_iff.mpr fun ht_obst ↦
      not_lt.mpr (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hτ_mem.1.2⟩, ht_obst⟩) ht.2
  have hcl_free : π τ ∈ closure (freeSpace Xobst) := mem_closure_of_tendsto
    ((hπ.continuousOn τ hτ_mem.1).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hτ_pos)
        fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans hτ_mem.1.2⟩)))
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ_pos) fun s hs ↦ hfree s ⟨hs.1.le, hs.2⟩)
  refine ⟨τ, ⟨hτ_pos, hτ_mem.1.2⟩, ?_, hfree, hπ.mono_right hτ_pos.le hτ_mem.1.2, trajCost_mono hF
    hψ.continuous (fun p ↦ (hψ.pos p).le) hπ.unconstrained hτ_pos.le hτ_mem.1.2 le_rfl⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hτ_mem.2, by simpa [freeSpace_def] using hcl_free⟩

private lemma exists_Ioo_trajCost_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {x y : E} {τ ρ : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y τ π) (hτ : 0 < τ) (hρ : 0 < ρ) :
    ∃ s ∈ Set.Ioo 0 τ, trajCost ψ τ π - trajCost ψ s π < ρ := by
  have htend : Tendsto (fun t ↦ trajCost ψ t π) (𝓝[<] τ) (𝓝 (trajCost ψ τ π)) :=
    (continuousOn_trajCost hF hψ_cont hπ τ ⟨hτ.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hτ) fun _ hs ↦ ⟨hs.1.le, hs.2.le⟩))
  obtain ⟨s, hs_Ioo, hs_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hτ)
    (htend.eventually (Ioi_mem_nhds (sub_lt_self _ hρ)))).exists
  exact ⟨s, hs_Ioo, by linarith⟩

private lemma not_continuousAt_clearance_of_forwardReach_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ : E} (hy₀ : clearance F Xobst ψ y₀ = 0)
    (hfwd : ∀ μ > (0 : ℝ), (forwardReach F Xobst ψ y₀ μ ∩ freeSpace Xobst).Nonempty)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hge : ∀ μ ∈ Set.Ioc (0 : ℝ) ρ₁, ∀ x ∈ forwardReach F Xobst ψ y₀ μ ∩ freeSpace Xobst,
      ENNReal.ofReal ρ₁ ≤ clearance F Xobst ψ x) :
    ¬ ContinuousAt (clearance F Xobst ψ) y₀ := by
  intro hcont
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.mp
    (hcont.tendsto (Iio_mem_nhds (by rw [hy₀]; exact ENNReal.ofReal_pos.mpr hρ₁)))
  obtain ⟨μ, hμ, hcb⟩ := costBall_subset_ball_of_lt hF Xobst hψ y₀ hδ
  obtain ⟨x, hx_fwd, hx_free⟩ := hfwd (min ρ₁ μ) (lt_min hρ₁ hμ)
  have hx_ball : x ∈ Metric.ball y₀ δ := hcb (mem_costBall_iff.mpr (Or.inl
    ((mem_forwardReach_iff.mp hx_fwd).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))))
  exact ((hge (min ρ₁ μ) ⟨lt_min hρ₁ hμ, min_le_left _ _⟩ x
    ⟨hx_fwd, hx_free⟩).trans_lt (hball_δ hx_ball)).false

end Helpers

/-! ## 2. Boundary Shelf Discontinuities (`prop:CliffInteriorDisc`, `prop:CliffForwardDisc`) -/

section ShelfDiscontinuities

/-- Every boundary point `y ∈ frontier Xobst` of a closed obstacle has zero clearance. -/
theorem clearance_eq_zero_of_mem_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} (hX : IsClosed Xobst) (ψ : E × E → ℝ) {y : E}
    (hy : y ∈ frontier Xobst) : clearance F Xobst ψ y = 0 := by
  rw [frontier_eq_closure_inter_closure, hX.closure_eq] at hy
  refine le_antisymm ?_ bot_le; rw [clearance_def]
  exact (iInf_le (fun w : Xobst ↦ costDist F Xobst ψ y w) ⟨y, hy.1⟩).trans
    (costDist_self_eq_zero F Xobst ψ (by simpa [freeSpace_def] using hy.2)).le

/-- `prop:CliffInteriorDisc` (uniform clearance and arrival-radius lower bound). -/
theorem rhoMin_ge_of_shelf_nhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {y₀ : E}
    (hshelf : ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ y ∈ Metric.ball y₀ r ∩ frontier Xobst,
      reverseReach F Xobst ψ y ρ ∩ freeSpace Xobst = ∅) :
    ∃ r₁ > (0 : ℝ), ∃ ρ₁ > (0 : ℝ),
      (∀ x ∈ Metric.ball y₀ r₁ ∩ freeSpace Xobst, ENNReal.ofReal ρ₁ ≤ clearance F Xobst ψ x) ∧
      (∀ x ∈ Metric.ball y₀ r₁, ENNReal.ofReal ρ₁ ≤ rhoMin F Xobst ψ x) := by
  obtain ⟨r, hr, ρ, hρ, hsub⟩ := hshelf
  obtain ⟨ρ_exit, hρ_exit, hexit⟩ :=
    exists_traj_mem_ball_of_start_mem_ball hF hψ y₀ hr.le (half_lt_self hr)
  let ρ₁ : ℝ := min ρ ρ_exit; have hρ₁ : 0 < ρ₁ := lt_min hρ hρ_exit
  have hclr_ge : ∀ x ∈ Metric.ball y₀ (r / 2) ∩ freeSpace Xobst,
      ENNReal.ofReal ρ₁ ≤ clearance F Xobst ψ x := fun x ⟨hx_ball, hx_free⟩ ↦ by
    by_contra hlt; rw [not_le, clearance_def, iInf_lt_iff] at hlt
    obtain ⟨⟨w, hw⟩, hw_dist⟩ := hlt
    obtain ⟨T, π, hπ, hcost⟩ := exists_isAdmissibleTraj_of_costDist_lt hw_dist
    have hcost_lt : trajCost ψ T π < ρ₁ := (ENNReal.ofReal_lt_ofReal_iff hρ₁).mp hcost
    obtain ⟨τ, hτ, hy_fr, _, hπ_pre, hcost_τ⟩ := exists_first_hit_frontier hF hX hψ hx_free hw hπ
    have hy_ball : π τ ∈ Metric.ball y₀ r := hexit hx_ball hπ.unconstrained
      (hcost_lt.trans_le (min_le_right _ _)) τ ⟨hτ.1.le, hτ.2⟩
    have hcost_xy : costDist F Xobst ψ x (π τ) < ENNReal.ofReal ρ :=
      (costDist_le_of_isAdmissibleTraj hπ_pre).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr
        ((hcost_τ.trans_lt hcost_lt).trans_le (min_le_left _ _)))
    have hmem : x ∈ reverseReach F Xobst ψ (π τ) ρ ∩ freeSpace Xobst :=
      ⟨mem_reverseReach_iff.mpr hcost_xy, hx_free⟩
    rw [hsub (π τ) ⟨hy_ball, hy_fr⟩] at hmem; exact hmem
  refine ⟨r / 2, half_pos hr, ρ₁, hρ₁, hclr_ge, fun x hx_ball ↦ ?_⟩
  by_cases htop : clearance F Xobst ψ x = ⊤
  · rw [rhoMin_of_clearance_eq_top htop]; exact le_top
  · rw [rhoMin_def, ite_eq_right htop]; refine le_sInf ?_
    rintro _ ⟨μ, _, rfl, hx_fr⟩; by_contra hlt; rw [not_le] at hlt
    obtain ⟨z, hz_ball, hz_wave⟩ :=
      mem_closure_iff_nhds.mp (frontier_subset_closure hx_fr) _ (isOpen_ball.mem_nhds hx_ball)
    exact ((hclr_ge z ⟨hz_ball, (mem_waveSet_iff.mp hz_wave).1⟩).trans_lt
      (mem_waveSet_iff.mp hz_wave).2).not_ge
      (ENNReal.ofReal_le_ofReal ((ENNReal.ofReal_lt_ofReal_iff hρ₁).mp hlt).le)

/-- `prop:CliffInteriorDisc` (`liminf` form): any sequence in `freeSpace Xobst` converging to a
shelf-neighborhood point `y₀` satisfies `ENNReal.ofReal ρ₁ ≤ liminf clr(x_n)`. -/
theorem liminf_clearance_ge_of_shelf_nhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {y₀ : E}
    (hshelf : ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ y ∈ Metric.ball y₀ r ∩ frontier Xobst,
      reverseReach F Xobst ψ y ρ ∩ freeSpace Xobst = ∅) :
    ∃ ρ₁ > (0 : ℝ), ∀ x_seq : ℕ → E, (∀ n, x_seq n ∈ freeSpace Xobst) →
      Tendsto x_seq atTop (𝓝 y₀) →
      ENNReal.ofReal ρ₁ ≤ Filter.liminf (fun n ↦ clearance F Xobst ψ (x_seq n)) atTop := by
  obtain ⟨r₁, hr₁, ρ₁, hρ₁, hclr_ge, _⟩ := rhoMin_ge_of_shelf_nhd hF hX hψ hshelf
  refine ⟨ρ₁, hρ₁, fun x_seq hx_free hx_lim ↦ Filter.le_liminf_of_le (by isBoundedDefault) ?_⟩
  exact (hx_lim.eventually (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))).mono
    fun n hn ↦ hclr_ge (x_seq n) ⟨hn, hx_free n⟩

/-- `prop:CliffInteriorDisc`: `clearance` is discontinuous at `y₀ ∈ frontier Xobst` when
boundary points near `y₀` are uniformly unreachable from `freeSpace Xobst`. -/
theorem not_continuousAt_clearance_of_shelf_nhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ : E} (hy₀ : y₀ ∈ frontier Xobst)
    (hshelf : ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ y ∈ Metric.ball y₀ r ∩ frontier Xobst,
      reverseReach F Xobst ψ y ρ ∩ freeSpace Xobst = ∅) :
    ¬ ContinuousAt (clearance F Xobst ψ) y₀ := by
  obtain ⟨r₁, hr₁, ρ₁, hρ₁, hclr_ge, _⟩ := rhoMin_ge_of_shelf_nhd hF hX hψ hshelf
  intro hcont
  have hnhd_lt : {z : E | clearance F Xobst ψ z < ENNReal.ofReal ρ₁} ∈ 𝓝 y₀ := hcont.tendsto
    (Iio_mem_nhds (by rw [clearance_eq_zero_of_mem_frontier hX ψ hy₀]
                      exact ENNReal.ofReal_pos.mpr hρ₁))
  have hy₀_cl : y₀ ∈ closure (freeSpace Xobst) := by
    rw [frontier_eq_closure_inter_closure] at hy₀; simpa [freeSpace_def] using hy₀.2
  obtain ⟨x, hx_inter, hx_free⟩ := mem_closure_iff_nhds.mp hy₀_cl _
    (Filter.inter_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)) hnhd_lt)
  exact ((hclr_ge x ⟨hx_inter.1, hx_free⟩).trans_lt hx_inter.2).false

/-- Corollary of `prop:CliffInteriorDisc`: a shelf-neighborhood boundary point is not an envelope
generator. -/
theorem not_isEnvelopeGenerator_of_shelf_nhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ : E} (hshelf : ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ y ∈ Metric.ball y₀ r ∩ frontier Xobst,
      reverseReach F Xobst ψ y ρ ∩ freeSpace Xobst = ∅) :
    ¬ IsEnvelopeGenerator F Xobst ψ y₀ := by
  obtain ⟨r₁, hr₁, ρ₁, hρ₁, _, hrho_ge⟩ := rhoMin_ge_of_shelf_nhd hF hX hψ hshelf
  intro hgen; obtain ⟨_, x_seq, _, hx_lim, hrho_lim⟩ := isEnvelopeGenerator_iff.mp hgen
  obtain ⟨n, hn_ball, hn_lt⟩ := ((hx_lim.eventually (isOpen_ball.mem_nhds
    (Metric.mem_ball_self hr₁))).and
    (hrho_lim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hρ₁)))).exists
  exact ((hrho_ge (x_seq n) hn_ball).trans_lt hn_lt).false

/-- `prop:CliffForwardDisc`: `clearance` is discontinuous at `y₀ ∈ frontier Xobst` when
`freeSpace Xobst` is reachable at arbitrarily small cost from `y₀` while boundary points in
`forwardReach F Xobst ψ y₀ ρ₀` are uniformly unreachable from `freeSpace Xobst`. -/
theorem not_continuousAt_clearance_of_forwardReach_shelf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ : E} (hy₀ : y₀ ∈ frontier Xobst)
    (hfwd : ∀ μ > (0 : ℝ), (forwardReach F Xobst ψ y₀ μ ∩ freeSpace Xobst).Nonempty)
    (hshelf : ∃ ρ > (0 : ℝ), ∃ ρ₀ > (0 : ℝ),
      ∀ y ∈ forwardReach F Xobst ψ y₀ ρ₀ ∩ frontier Xobst,
        reverseReach F Xobst ψ y ρ ∩ freeSpace Xobst = ∅) :
    ¬ ContinuousAt (clearance F Xobst ψ) y₀ := by
  obtain ⟨ρ, hρ, ρ₀, hρ₀, hsub⟩ := hshelf
  let ρ₁ : ℝ := min (ρ₀ / 2) ρ; have hρ₁ : 0 < ρ₁ := lt_min (half_pos hρ₀) hρ
  refine not_continuousAt_clearance_of_forwardReach_ge hF hψ
    (clearance_eq_zero_of_mem_frontier hX ψ hy₀) hfwd hρ₁ fun μ hμ x ⟨hx_fwd, hx_free⟩ ↦ ?_
  by_contra hlt; rw [not_le, clearance_def, iInf_lt_iff] at hlt
  obtain ⟨⟨w, hw⟩, hw_dist⟩ := hlt
  obtain ⟨T, π, hπ, hc_lt⟩ := exists_isAdmissibleTraj_of_costDist_lt hw_dist
  obtain ⟨τ, _, hy_fr, _, hπ_pre, hcost_τ⟩ := exists_first_hit_frontier hF hX hψ hx_free hw hπ
  have hcost_xy : costDist F Xobst ψ x (π τ) < ENNReal.ofReal ρ₁ :=
    (costDist_le_of_isAdmissibleTraj hπ_pre).trans_lt
      ((ENNReal.ofReal_le_ofReal hcost_τ).trans_lt hc_lt)
  have hy_fwd : π τ ∈ forwardReach F Xobst ψ y₀ ρ₀ := by
    rw [mem_forwardReach_iff]
    have htri :=
      costDist_triangle hF (Xobst := Xobst) hψ.continuous (fun p ↦ (hψ.pos p).le) y₀ x (π τ)
    have hsum_lt := ENNReal.add_lt_add ((mem_forwardReach_iff.mp hx_fwd).trans_le
      (ENNReal.ofReal_le_ofReal (hμ.2.trans (min_le_left _ _))))
      (hcost_xy.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    rw [← ENNReal.ofReal_add (half_pos hρ₀).le (half_pos hρ₀).le, add_halves] at hsum_lt
    exact htri.trans_lt hsum_lt
  have hmem : x ∈ reverseReach F Xobst ψ (π τ) ρ ∩ freeSpace Xobst :=
    ⟨mem_reverseReach_iff.mpr (hcost_xy.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _))),
      hx_free⟩
  rw [hsub (π τ) ⟨hy_fwd, hy_fr⟩] at hmem; exact hmem

end ShelfDiscontinuities

/-! ## 3. Witness Exclusion and `(H1)` Discontinuity (`lem:NoWitnessesInStarBall`, `prop:H1Disc`) -/

section NoWitnessesAndH1

/-- Any shelf point `y ∈ shelfSet F Xobst ψ` cannot witness finite clearance of
`x ∈ freeSpace Xobst` (`lem:NoWitnessesInStarBall`). -/
theorem not_mem_witnessSet_of_mem_shelfSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {x y : E}
    (hy_shelf : y ∈ shelfSet F Xobst ψ) (hx : x ∈ freeSpace Xobst)
    (hclr : clearance F Xobst ψ x < ⊤) : y ∉ witnessSet F Xobst ψ x := by
  intro hy_wit; obtain ⟨hy_fr, ρ, hρ, hρ_empty⟩ := mem_shelfSet_iff.mp hy_shelf
  have hlt_add : costDist F Xobst ψ x y < clearance F Xobst ψ x + ENNReal.ofReal (ρ / 2) := by
    rw [(mem_witnessSet_iff.mp hy_wit).2]
    exact ENNReal.lt_add_right hclr.ne (ENNReal.ofReal_pos.mpr (half_pos hρ)).ne'
  obtain ⟨T, π, hπ, hcost_lt⟩ := exists_isAdmissibleTraj_of_costDist_lt hlt_add
  obtain ⟨τ, hτ, hy_τ_fr, hfree, hπ_pre, _⟩ :=
    exists_first_hit_frontier hF hX hψ hx (hX.frontier_subset hy_fr) hπ
  let c : ℝ := (clearance F Xobst ψ x).toReal
  have hc_eq : ENNReal.ofReal c = clearance F Xobst ψ x := ENNReal.ofReal_toReal hclr.ne
  have hc_le_τ : c ≤ trajCost ψ τ π := by
    have hle : clearance F Xobst ψ x ≤ ENNReal.ofReal (trajCost ψ τ π) := by
      rw [clearance_def]
      exact (iInf_le (fun w : Xobst ↦ costDist F Xobst ψ x w)
        ⟨π τ, hπ_pre.unconstrained.end_eq ▸ hX.frontier_subset hy_τ_fr⟩).trans
        (costDist_le_of_isAdmissibleTraj hπ_pre)
    rw [← hc_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (trajCost_nonneg (fun p ↦ (hψ.pos p).le) hτ.1.le π)).mp hle
  have hcost_T_lt : trajCost ψ T π < c + ρ / 2 := by
    rw [← hc_eq, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (half_pos hρ).le] at hcost_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hcost_lt
  obtain ⟨t, ht_Ioo, ht_cost⟩ := exists_Ioo_trajCost_sub_lt hF hψ.continuous
    hπ_pre.unconstrained hτ.1 (half_pos hρ)
  have hadd_t := trajCost_eq_add_shift hF hψ.continuous hπ.unconstrained
    ht_Ioo.1.le (ht_Ioo.2.le.trans hτ.2)
  have hmem : π t ∈ reverseReach F Xobst ψ y ρ ∩ freeSpace Xobst :=
    ⟨mem_reverseReach_iff.mpr ((costDist_le_of_isAdmissibleTraj
      (hπ.shift ht_Ioo.1.le (ht_Ioo.2.le.trans hτ.2))).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith))), hfree t ⟨ht_Ioo.1.le, ht_Ioo.2⟩⟩
  rw [hρ_empty] at hmem; exact hmem

/-- `lem:NoWitnessesInStarBall`: if all boundary points in `Metric.ball yStar rStar` lie in
`shelfSet F Xobst ψ`, then no finite-clearance free-space state `x` has a witness there. -/
theorem witnessSet_inter_ball_eq_empty_of_subset_shelfSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {yStar : E} {rStar : ℝ}
    (hsub : Metric.ball yStar rStar ∩ frontier Xobst ⊆ shelfSet F Xobst ψ)
    {x : E} (hx : x ∈ freeSpace Xobst) (hclr : clearance F Xobst ψ x < ⊤) :
    witnessSet F Xobst ψ x ∩ Metric.ball yStar rStar = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hy_wit, hy_ball⟩ ↦
    not_mem_witnessSet_of_mem_shelfSet hF hX hψ (hsub ⟨hy_ball, (mem_witnessSet_iff.mp hy_wit).1⟩)
      hx hclr hy_wit

/-- `lem:NoWitnessesInStarBall` under `EnvGenH1At`. -/
theorem witnessSet_inter_starBall_eq_empty_of_envGenH1At {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ ξ : E} {rStar : ℝ} (hH1 : EnvGenH1At F Xobst ψ y₀ ξ rStar)
    {x : E} (hx : x ∈ freeSpace Xobst) (hclr : clearance F Xobst ψ x < ⊤) :
    witnessSet F Xobst ψ x ∩ Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar = ∅ :=
  witnessSet_inter_ball_eq_empty_of_subset_shelfSet hF hX hψ (envGenH1At_iff.mp hH1).2.2.2 hx hclr

private lemma concat_end_mem_starBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → Set E} {y₀ yStar : E} {rStar t₀ R_pen r_pen : ℝ} (hrStar : 0 < rStar)
    (hr_pen : r_pen ∈ Set.Ioo 0 (R_pen / 3)) (htStar_lt : ℝ → ℝ) (hpen_t₀ : htStar_lt r_pen < t₀)
    (hpen₀ : ∀ t ∈ Set.Ioc 0 t₀, ∃ ηStar ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {T : ℝ} {y : E} {π : ℝ → E}, IsUnconstrainedTraj F y₀ y T π → t ≤ T →
        π t ∈ Metric.ball yStar (ηStar * rStar))
    (hpen_ball : ∀ r ∈ Set.Ioo (0 : ℝ) (R_pen / 3), ∀ z ∈ Metric.ball y₀ r,
      ∀ {T : ℝ} {w : E} {π : ℝ → E}, IsUnconstrainedTraj F z w T π →
        ∀ t ∈ Set.Ioc (htStar_lt r) T, (∀ s ∈ Set.Icc 0 t, π s ∈ Metric.ball y₀ R_pen) →
          π t ∈ Metric.ball yStar rStar)
    {y : E} {T : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F y₀ y T π) (hT : 0 < T)
    (hball : ∀ s ∈ Set.Icc 0 T, π s ∈ Metric.ball y₀ R_pen) : y ∈ Metric.ball yStar rStar := by
  rcases le_or_gt T t₀ with hle | hgt
  · obtain ⟨ηStar, hη, hmem_eta⟩ := hpen₀ T ⟨hT, hle⟩
    exact Metric.ball_subset_ball (by nlinarith [hη.2, hrStar]) (hπ.end_eq ▸ hmem_eta hπ le_rfl)
  · exact hπ.end_eq ▸ hpen_ball r_pen hr_pen y₀ (Metric.mem_ball_self hr_pen.1) hπ T
      ⟨hpen_t₀.trans hgt, le_rfl⟩ hball

/-- `prop:H1Disc`: under `(H1)` at `y₀`, if `freeSpace Xobst` is forward reachable from `y₀` at
arbitrarily small cost, then `clearance` is discontinuous at `y₀`. -/
theorem not_continuousAt_clearance_of_envGenH1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ : E} (hH1 : EnvGenH1 F Xobst ψ y₀)
    (hfwd : ∀ ρ > (0 : ℝ), (forwardReach F Xobst ψ y₀ ρ ∩ freeSpace Xobst).Nonempty) :
    ¬ ContinuousAt (clearance F Xobst ψ) y₀ := by
  obtain ⟨ξ, rStar, hH1At⟩ := envGenH1_iff.mp hH1
  obtain ⟨hy₀_fr, hrStar, hpos, hsub_shelf⟩ := envGenH1At_iff.mp hH1At
  obtain ⟨t₀, _, hpen₀⟩ := uniformPenetration hF hpos hrStar
  obtain ⟨R_pen, hR_pen, tStar, _, htStar_lim, hpen_ball⟩ := uniformPenetration_ball hF hpos hrStar
  obtain ⟨r_pen, hr_pen, htStar_lt⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (div_pos hR_pen.1 (by norm_num : (0 : ℝ) < 3)))
    (htStar_lim.eventually (gt_mem_nhds (by positivity : 0 < t₀)))).exists
  obtain ⟨ρ_exit, hρ_exit, hexit⟩ := exists_traj_mem_ball_of_start_mem_ball hF hψ y₀
    hR_pen.1.le (half_lt_self hR_pen.1)
  refine not_continuousAt_clearance_of_forwardReach_ge hF hψ
    (clearance_eq_zero_of_mem_frontier hX ψ hy₀_fr) hfwd (half_pos hρ_exit)
    fun μ hμ x ⟨hx_fwd, hx_free⟩ ↦ ?_
  by_contra hclr_lt; rw [not_le, clearance_def, iInf_lt_iff] at hclr_lt
  obtain ⟨⟨w, hw⟩, hw_dist⟩ := hclr_lt
  obtain ⟨T₀, π₀, hπ₀, hc₀⟩ :=
    exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hx_fwd)
  obtain ⟨T₁, π₁, hπ₁, hc₁⟩ := exists_isAdmissibleTraj_of_costDist_lt hw_dist
  obtain ⟨τ, hτ, hy_fr, hfree₁, hπ₁_pre, _⟩ := exists_first_hit_frontier hF hX hψ hx_free hw hπ₁
  have hcat := hπ₀.concat hπ₁_pre
  have hcost_cat : trajCost ψ (T₀ + τ) (fun t ↦ if t ≤ T₀ then π₀ t else π₁ (t - T₀)) < ρ_exit := by
    rw [trajCost_concat hF hψ.continuous hπ₀.unconstrained hπ₁_pre.unconstrained]
    have h0 : trajCost ψ T₀ π₀ < ρ_exit / 2 :=
      ((ENNReal.ofReal_lt_ofReal_iff hμ.1).mp hc₀).trans_le hμ.2
    have h1 : trajCost ψ T₁ π₁ < ρ_exit / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hρ_exit)).mp hc₁
    linarith
  have hy_star : π₁ τ ∈ Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar :=
    concat_end_mem_starBall hrStar hr_pen tStar htStar_lt hpen₀ hpen_ball hcat.unconstrained
      (add_pos_of_nonneg_of_pos hπ₀.unconstrained.nonneg hτ.1)
      (hexit (Metric.mem_ball_self (half_pos hR_pen.1)) hcat.unconstrained hcost_cat)
  obtain ⟨ρ_s, hρ_s, hρ_empty⟩ := (mem_shelfSet_iff.mp (hsub_shelf ⟨hy_star, hy_fr⟩)).2
  obtain ⟨s, hs_Ioo, hs_cost⟩ :=
    exists_Ioo_trajCost_sub_lt hF hψ.continuous hπ₁_pre.unconstrained hτ.1 hρ_s
  have hadd_s :=
    trajCost_eq_add_shift hF hψ.continuous hπ₁_pre.unconstrained hs_Ioo.1.le hs_Ioo.2.le
  have hmem : π₁ s ∈ reverseReach F Xobst ψ (π₁ τ) ρ_s ∩ freeSpace Xobst :=
    ⟨mem_reverseReach_iff.mpr ((costDist_le_of_isAdmissibleTraj
      (hπ₁_pre.shift hs_Ioo.1.le hs_Ioo.2.le)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hρ_s).mpr (by linarith))), hfree₁ s ⟨hs_Ioo.1.le, hs_Ioo.2⟩⟩
  rw [hρ_empty] at hmem; exact hmem

end NoWitnessesAndH1

/-! ## 4. Sufficient Conditions for Envelope Generators (`thm:EnvGenThm`) -/

section EnvelopeGeneratorTheorem

private lemma envGen_setup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {y₀ ξ : E}
    {rStar : ℝ} (hH1 : EnvGenH1At F Xobst ψ y₀ ξ rStar) {r ρ r₀ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hr₀ : 0 < r₀) :
    ∃ r_tilde ∈ Set.Ioo (0 : ℝ) (min r r₀), ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < ρ ∧
      (∀ x ∈ Metric.ball y₀ r_tilde ∩ freeSpace Xobst,
        clearance F Xobst ψ x < ENNReal.ofReal ρ₂ ∨ ENNReal.ofReal ρ₁ ≤ clearance F Xobst ψ x) ∧
      (∀ x ∈ forwardReach F Xobst ψ y₀ ρ₂ ∩ freeSpace Xobst,
        ¬ clearance F Xobst ψ x < ENNReal.ofReal ρ₂) := by
  have hψ_pos := hψ.unifPos.hasPosRunningCost
  obtain ⟨hy₀_fr, hrStar, hpos, _⟩ := envGenH1At_iff.mp hH1
  let yStar : E := y₀ + (rStar / ‖ξ‖) • ξ
  obtain ⟨t₀, ht₀, hpen₀⟩ := uniformPenetration hF hpos hrStar
  obtain ⟨R_pen, hR_pen, tStar, _, htStar_lim, hpen_ball⟩ := uniformPenetration_ball hF hpos hrStar
  let R : ℝ := min R_pen (min r r₀); have hR_pos : 0 < R := lt_min hR_pen.1 (lt_min hr hr₀)
  obtain ⟨M, _, ψMax, _, _, hψMax, hM, hψ_bd⟩ := exists_vel_cost_bounds hF hψ_pos y₀ hR_pos.le
  obtain ⟨ρ_exit, hρ_exit, hexit⟩ := exists_traj_mem_ball_of_start_mem_ball hF hψ_pos y₀
    hR_pos.le (show R / 3 < R by linarith)
  let ρ₁ : ℝ := min (ρ / 2) ρ_exit; let ρ₂ : ℝ := ρ₁ / 2
  have hρ₁ : 0 < ρ₁ := lt_min (half_pos hρ) hρ_exit; have hρ₂ : 0 < ρ₂ := half_pos hρ₁
  obtain ⟨r_tilde, hr_tilde_Ioo, htStar_bd⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsGT (div_pos hR_pos (by norm_num : (0 : ℝ) < 3)))
    (htStar_lim.eventually (gt_mem_nhds (lt_min (div_pos hρ₂ hψMax) ht₀)))).exists
  have hr_tilde_pen : r_tilde ∈ Set.Ioo 0 (R_pen / 3) :=
    ⟨hr_tilde_Ioo.1, hr_tilde_Ioo.2.trans_le (by linarith [min_le_left R_pen (min r r₀)])⟩
  have hr_tilde_min : r_tilde ∈ Set.Ioo 0 (min r r₀) :=
    ⟨hr_tilde_Ioo.1, by linarith [hr_tilde_Ioo.2, min_le_right R_pen (min r r₀)]⟩
  have htStar_cost : tStar r_tilde * ψMax < ρ₂ :=
    (mul_lt_mul_of_pos_right (htStar_bd.trans_le (min_le_left _ _)) hψMax).trans_eq
      (div_mul_cancel₀ _ hψMax.ne')
  have htStar_t₀ : tStar r_tilde < t₀ := htStar_bd.trans_le (min_le_right _ _)
  refine ⟨r_tilde, hr_tilde_min, ρ₁, ρ₂, hρ₂, half_lt_self hρ₁,
    (min_le_left _ _).trans_lt (half_lt_self hρ), fun x ⟨hx_ball, hx_free⟩ ↦ ?_,
    fun x ⟨hx_fwd, hx_free⟩ hclr_lt ↦ ?_⟩
  · by_contra hnot; rw [not_or, not_lt, not_le] at hnot
    have hclr_top : clearance F Xobst ψ x < ⊤ := hnot.2.trans ENNReal.ofReal_lt_top
    obtain ⟨y, hy_wit⟩ := witnessSet_nonempty_of_clearance_lt_top hF hX hψ hclr_top
    obtain ⟨T, π, hπ, hopt⟩ :=
      exists_optimal_isAdmissibleTraj_of_mem_witnessSet hF hψ hclr_top hy_wit
    have hc_ge : ρ₂ ≤ trajCost ψ T π := (ENNReal.ofReal_le_ofReal_iff
      (trajCost_nonneg (fun p ↦ (hψ_pos.pos p).le) hπ.unconstrained.nonneg π)).mp (hopt ▸ hnot.1)
    have hc_lt : trajCost ψ T π < ρ₁ := (ENNReal.ofReal_lt_ofReal_iff hρ₁).mp (hopt.symm ▸ hnot.2)
    have hball_R := hexit (Metric.ball_subset_ball (by linarith [hr_tilde_Ioo.2]) hx_ball)
      hπ.unconstrained (hc_lt.trans_le (min_le_right _ _))
    have hc_le_ψ : trajCost ψ T π ≤ ψMax * T := trajCost_le_mul_of_mem hF hψ_pos.continuous hM
      (fun q hq ↦ (hψ_bd q hq).2) hπ.unconstrained
      fun s hs ↦ Metric.ball_subset_closedBall (hball_R s hs)
    have hy_star : y ∈ Metric.ball yStar rStar := by
      have h1 := hpen_ball r_tilde hr_tilde_pen x hx_ball hπ.unconstrained T
        ⟨by nlinarith, le_rfl⟩ fun s hs ↦ Metric.ball_subset_ball (min_le_left _ _) (hball_R s hs)
      rwa [hπ.unconstrained.end_eq] at h1
    exact Set.eq_empty_iff_forall_notMem.mp
      (witnessSet_inter_starBall_eq_empty_of_envGenH1At hF hX hψ_pos hH1 hx_free hclr_top)
      y ⟨hy_wit, hy_star⟩
  · have hclr_top : clearance F Xobst ψ x < ⊤ := hclr_lt.trans ENNReal.ofReal_lt_top
    obtain ⟨y, hy_wit⟩ := witnessSet_nonempty_of_clearance_lt_top hF hX hψ hclr_top
    obtain ⟨T₁, π₁, hπ₁, hopt₁⟩ :=
      exists_optimal_isAdmissibleTraj_of_mem_witnessSet hF hψ hclr_top hy_wit
    obtain ⟨T₀, π₀, hπ₀, hc₀⟩ :=
      exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hx_fwd)
    have hne : y₀ ≠ x := fun heq ↦ (mem_freeSpace_iff.mp hx_free) (heq ▸ hX.frontier_subset hy₀_fr)
    have hT₀_pos : 0 < T₀ := hπ₀.unconstrained.nonneg.lt_of_ne' fun h0 ↦
      hne (by rw [← hπ₀.unconstrained.start_eq, ← hπ₀.unconstrained.end_eq, h0])
    have hcat := hπ₀.concat hπ₁
    have hcost_cat : trajCost ψ (T₀ + T₁)
        (fun t ↦ if t ≤ T₀ then π₀ t else π₁ (t - T₀)) < ρ_exit := by
      rw [trajCost_concat hF hψ_pos.continuous hπ₀.unconstrained hπ₁.unconstrained]
      have h0 : trajCost ψ T₀ π₀ < ρ₂ := (ENNReal.ofReal_lt_ofReal_iff hρ₂).mp hc₀
      have h1 : trajCost ψ T₁ π₁ < ρ₂ :=
        (ENNReal.ofReal_lt_ofReal_iff hρ₂).mp (hopt₁.symm ▸ hclr_lt)
      have hsum : ρ₂ + ρ₂ = ρ₁ := add_halves ρ₁
      linarith [min_le_right (ρ / 2) ρ_exit]
    have hball_cat := hexit (Metric.mem_ball_self (div_pos hR_pos (by norm_num : (0 : ℝ) < 3)))
      hcat.unconstrained hcost_cat
    have hy_star : y ∈ Metric.ball yStar rStar := concat_end_mem_starBall hrStar hr_tilde_pen
      tStar htStar_t₀ hpen₀ hpen_ball hcat.unconstrained
      (add_pos_of_pos_of_nonneg hT₀_pos hπ₁.unconstrained.nonneg)
      fun s hs ↦ Metric.ball_subset_ball (min_le_left _ _) (hball_cat s hs)
    exact Set.eq_empty_iff_forall_notMem.mp
      (witnessSet_inter_starBall_eq_empty_of_envGenH1At hF hX hψ_pos hH1 hx_free hclr_top)
      y ⟨hy_wit, hy_star⟩

/-- `thm:EnvGenThm` (**Claim 1**, L1412): near an `(H1)` boundary point `y₀`, there exist
`r_tilde ∈ (0, r)` and `0 < ρ₂ < ρ₁ < ρ` such that every `x ∈ ball y₀ r_tilde ∩ freeSpace Xobst`
satisfies either `clr(x) < ρ₂` or `ρ₁ ≤ clr(x)`. -/
theorem envGen_claim1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {y₀ : E}
    (hH1 : EnvGenH1 F Xobst ψ y₀) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ r_tilde ∈ Set.Ioo (0 : ℝ) r, ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < ρ ∧
      ∀ x ∈ Metric.ball y₀ r_tilde ∩ freeSpace Xobst,
        clearance F Xobst ψ x < ENNReal.ofReal ρ₂ ∨ ENNReal.ofReal ρ₁ ≤ clearance F Xobst ψ x := by
  obtain ⟨ξ, rStar, hH1At⟩ := envGenH1_iff.mp hH1
  obtain ⟨r_tilde, hr_tilde, ρ₁, ρ₂, hρ₂, hρ₂₁, hρ₁ρ, hgap, _⟩ :=
    envGen_setup hF hX hψ hH1At hr hρ hr
  exact ⟨r_tilde, ⟨hr_tilde.1, hr_tilde.2.trans_le (min_le_left _ _)⟩,
    ρ₁, ρ₂, hρ₂, hρ₂₁, hρ₁ρ, hgap⟩

/-- `thm:EnvGenThm` (**Claim 2**, L1450): under `(H1)`, `(H2)`, and small-cost forward and reverse
accessibility of `freeSpace Xobst` from `y₀`, `frontier (waveSet F Xobst ψ ρ₁)` intersects
`Metric.ball y₀ r_tilde ∩ freeSpace Xobst` while preserving the **Claim 1** clearance gap. -/
theorem envGen_claim2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {y₀ : E}
    (hH1 : EnvGenH1 F Xobst ψ y₀) (hH2 : EnvGenH2 Xobst y₀)
    (hfwd : ∀ μ > (0 : ℝ), (forwardReach F Xobst ψ y₀ μ ∩ freeSpace Xobst).Nonempty)
    (hrev : ∀ μ > (0 : ℝ), (reverseReach F Xobst ψ y₀ μ ∩ freeSpace Xobst).Nonempty)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ r_tilde ∈ Set.Ioo (0 : ℝ) r, ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < ρ ∧
      (∀ x ∈ Metric.ball y₀ r_tilde ∩ freeSpace Xobst,
        clearance F Xobst ψ x < ENNReal.ofReal ρ₂ ∨ ENNReal.ofReal ρ₁ ≤ clearance F Xobst ψ x) ∧
      (Metric.ball y₀ r_tilde ∩ freeSpace Xobst ∩ frontier (waveSet F Xobst ψ ρ₁)).Nonempty := by
  obtain ⟨ξ, rStar, hH1At⟩ := envGenH1_iff.mp hH1
  obtain ⟨r₀, hr₀, hconn⟩ := envGenH2_iff.mp hH2
  obtain ⟨r_tilde, hr_tilde, ρ₁, ρ₂, hρ₂, hρ₂₁, hρ₁ρ, hgap, hno_lt⟩ :=
    envGen_setup hF hX hψ hH1At hr hρ hr₀
  have hS_pre := (hconn r_tilde ⟨hr_tilde.1, hr_tilde.2.trans_le (min_le_right _ _)⟩).isPreconnected
  obtain ⟨μ_in, hμ_in, hcb⟩ :=
    costBall_subset_ball_of_lt hF Xobst hψ.unifPos.hasPosRunningCost y₀ hr_tilde.1
  obtain ⟨w, hw_rev, hw_free⟩ := hrev (min μ_in ρ₁) (lt_min hμ_in (hρ₂.trans hρ₂₁))
  have hw_ball : w ∈ Metric.ball y₀ r_tilde := hcb (mem_costBall_iff.mpr (Or.inr
    ((mem_reverseReach_iff.mp hw_rev).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))))
  have hw_wave : w ∈ waveSet F Xobst ψ ρ₁ := by
    refine mem_waveSet_iff.mpr ⟨hw_free, ?_⟩; rw [clearance_def]
    exact (iInf_le (fun z : Xobst ↦ costDist F Xobst ψ w z)
      ⟨y₀, hX.frontier_subset (envGenH1At_iff.mp hH1At).1⟩).trans_lt
      ((mem_reverseReach_iff.mp hw_rev).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  obtain ⟨x, hx_fwd, hx_free⟩ := hfwd (min μ_in ρ₂) (lt_min hμ_in hρ₂)
  have hx_ball : x ∈ Metric.ball y₀ r_tilde := hcb (mem_costBall_iff.mpr (Or.inl
    ((mem_forwardReach_iff.mp hx_fwd).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))))
  have hx_not_wave : x ∉ waveSet F Xobst ψ ρ₁ := fun hx_wave ↦ by
    have hx_fwd₂ : x ∈ forwardReach F Xobst ψ y₀ ρ₂ := mem_forwardReach_iff.mpr
      ((mem_forwardReach_iff.mp hx_fwd).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    exact ((hgap x ⟨hx_ball, hx_free⟩).resolve_left (hno_lt x ⟨hx_fwd₂, hx_free⟩)).trans_lt
      (mem_waveSet_iff.mp hx_wave).2 |>.false
  exact ⟨r_tilde, ⟨hr_tilde.1, hr_tilde.2.trans_le (min_le_left _ _)⟩, ρ₁, ρ₂, hρ₂, hρ₂₁, hρ₁ρ,
    hgap, hS_pre.inter_frontier_nonempty ⟨w, ⟨hw_ball, hw_free⟩, hw_wave⟩
      ⟨x, ⟨hx_ball, hx_free⟩, hx_not_wave⟩⟩

/-- `thm:EnvGenThm`: hypotheses `(H1)` and `(H2)`, together with arbitrarily small-cost forward
and reverse accessibility of `freeSpace Xobst` from `y₀`, imply `IsEnvelopeGenerator F Xobst ψ y₀`.
-/
theorem isEnvelopeGenerator_of_envGenH1_envGenH2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {y₀ : E}
    (hH1 : EnvGenH1 F Xobst ψ y₀) (hH2 : EnvGenH2 Xobst y₀)
    (hfwd : ∀ ρ > (0 : ℝ), (forwardReach F Xobst ψ y₀ ρ ∩ freeSpace Xobst).Nonempty)
    (hrev : ∀ ρ > (0 : ℝ), (reverseReach F Xobst ψ y₀ ρ ∩ freeSpace Xobst).Nonempty) :
    IsEnvelopeGenerator F Xobst ψ y₀ := by
  have hstep : ∀ n : ℕ, ∃ p ∈ waveEnvelope F Xobst ψ,
      p ∈ Metric.ball y₀ (1 / ((n : ℝ) + 1)) ∧
      rhoMin F Xobst ψ p < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r_tilde, hr_tilde, ρ₁, ρ₂, hρ₂, hρ₂₁, hρ₁_lt, hgap, ⟨p, ⟨hp_ball, hp_free⟩, hp_fr⟩⟩ :=
      envGen_claim2 hF hX hψ hH1 hH2 hfwd hrev hn_pos hn_pos
    rw [frontier_eq_closure_inter_closure] at hp_fr
    have hp_clr_le : clearance F Xobst ψ p ≤ ENNReal.ofReal ρ₂ := by
      by_contra hlt; rw [not_le] at hlt
      obtain ⟨u, hu_inter, hu_wave⟩ := mem_closure_iff_nhds.mp hp_fr.1 _
        (Filter.inter_mem (isOpen_ball.mem_nhds hp_ball)
          (lowerSemicontinuous_clearance hF hX hψ p (ENNReal.ofReal ρ₂) hlt))
      rcases hgap u ⟨hu_inter.1, (mem_waveSet_iff.mp hu_wave).1⟩ with h1 | h2
      · exact (hu_inter.2.trans h1).false
      · exact (h2.trans_lt (mem_waveSet_iff.mp hu_wave).2).false
    have hp_not_cont : ¬ ContinuousAt (clearance F Xobst ψ) p := fun hcont ↦ by
      have hlt₁ : clearance F Xobst ψ p < ENNReal.ofReal ρ₁ :=
        hp_clr_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hρ₂.trans hρ₂₁)).mpr hρ₂₁)
      obtain ⟨w, hw_inter, hw_compl⟩ := mem_closure_iff_nhds.mp hp_fr.2 _ (Filter.inter_mem
        ((isOpen_freeSpace hX).mem_nhds hp_free) (hcont.tendsto (Iio_mem_nhds hlt₁)))
      exact hw_compl (mem_waveSet_iff.mpr hw_inter)
    have hp_rho : rhoMin F Xobst ψ p < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [rhoMin_eq_clearance hF hX hψ hp_free]
      exact hp_clr_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hn_pos).mpr (hρ₂₁.trans hρ₁_lt))
    exact ⟨p, (not_continuousAt_clearance_iff_mem_waveEnvelope hF hX hψ hp_free).mp hp_not_cont,
      Metric.ball_subset_ball hr_tilde.2.le hp_ball, hp_rho⟩
  choose x_seq hx_env hx_ball hx_rho using hstep
  obtain ⟨ξ, rStar, hH1At⟩ := envGenH1_iff.mp hH1
  have hx_lim : Tendsto x_seq atTop (𝓝 y₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hx_ball n).trans_le ?_⟩
    have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact (one_div_le_one_div_of_le (by positivity) h1).trans hN.le
  have hrho_lim : Tendsto (fun n ↦ rhoMin F Xobst ψ (x_seq n)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hup : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ bot_le) fun n ↦ (hx_rho n).le
  exact isEnvelopeGenerator_iff.mpr ⟨(envGenH1At_iff.mp hH1At).1, x_seq, hx_env, hx_lim, hrho_lim⟩

/-- Post-theorem Remark (L1488–1494): if `EnvGenH1At F Xobst ψ y₀ ξ rStar` holds and the target
ball `Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar` lies inside `freeSpace Xobst`, then
`freeSpace Xobst` is forward reachable from `y₀` at arbitrarily small cost. -/
theorem forwardReach_nonempty_of_starBall_subset_freeSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ ξ : E} {rStar : ℝ} (hH1 : EnvGenH1At F Xobst ψ y₀ ξ rStar)
    (hball : Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar ⊆ freeSpace Xobst) :
    ∀ ρ > (0 : ℝ), (forwardReach F Xobst ψ y₀ ρ ∩ freeSpace Xobst).Nonempty := by
  intro ρ hρ
  obtain ⟨hy₀_fr, hrStar, hpos, _⟩ := envGenH1At_iff.mp hH1
  obtain ⟨t₀, ht₀, hpen₀⟩ := uniformPenetration hF hpos hrStar
  obtain ⟨M, _, ψMax, hM0, _, hψMax, hM, hψ_bd⟩ := exists_vel_cost_bounds hF hψ y₀ zero_le_one
  let T : ℝ := min t₀ (min (1 / (2 * (M + 1))) (ρ / (2 * ψMax)))
  have hT_pos : 0 < T :=
    lt_min ht₀ (lt_min (div_pos one_pos (by positivity)) (div_pos hρ (by positivity)))
  obtain ⟨w, π, hπ⟩ := exists_unconstrainedTraj_of_nonneg hF y₀ hT_pos.le
  have hMT : M * T < 1 := by
    have h1 : M * (1 / (2 * (M + 1))) < 1 / 2 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hM0).trans_lt
      (h1.trans (by norm_num))
  have hmem_ball : ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.closedBall y₀ 1 := fun t ht ↦
    by_contra fun hnot ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
      obtain ⟨s₀, hs₀, hnorm, hball₁⟩ :=
        exists_first_exit_norm_eq (by simp [hπ.start_eq]) hπ.continuousOn ht hnot.le
      have hbd := norm_sub_le_mul_of_mem hM (hπ.mono_right hs₀.1.le hs₀.2) hball₁
      rw [hnorm] at hbd; nlinarith [mul_le_mul_of_nonneg_left hs₀.2 hM0]
  have hcost_lt : trajCost ψ T π < ρ := by
    have hc_le := trajCost_le_mul_of_mem hF hψ.continuous hM
      (fun q hq ↦ (hψ_bd q hq).2) hπ hmem_ball
    have hT_le : T ≤ ρ / (2 * ψMax) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ψMax * (ρ / (2 * ψMax)) = ρ / 2 := by field_simp [hψMax.ne']
    linarith [mul_le_mul_of_nonneg_left hT_le hψMax.le]
  have hfree_pos : ∀ t ∈ Set.Ioc 0 T, π t ∈ freeSpace Xobst := fun t ht ↦ by
    obtain ⟨ηStar, hη, hmem_eta⟩ := hpen₀ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    exact hball (Metric.ball_subset_ball (by nlinarith [hη.2, hrStar]) (hmem_eta hπ ht.2))
  have hadm : IsAdmissibleTraj F Xobst y₀ w T π := IsAdmissibleTraj.mk hπ fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [frontier_eq_closure_inter_closure] at hy₀_fr
      rw [hπ.start_eq]; simpa [freeSpace_def] using hy₀_fr.2
    · exact subset_closure (hfree_pos t ⟨ht_pos, ht.2⟩)
  exact ⟨w, mem_forwardReach_iff.mpr ((costDist_le_of_isAdmissibleTraj hadm).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hcost_lt)),
    hπ.end_eq ▸ hfree_pos T ⟨hT_pos, le_rfl⟩⟩

/-- Unconditional `prop:H1Disc` when `ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar ⊆ freeSpace Xobst`. -/
theorem not_continuousAt_clearance_of_starBall_subset_freeSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {y₀ ξ : E} {rStar : ℝ}
    (hH1 : EnvGenH1At F Xobst ψ y₀ ξ rStar)
    (hball : Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar ⊆ freeSpace Xobst) :
    ¬ ContinuousAt (clearance F Xobst ψ) y₀ :=
  not_continuousAt_clearance_of_envGenH1 hF hX hψ (envGenH1_iff.mpr ⟨ξ, rStar, hH1⟩)
    (forwardReach_nonempty_of_starBall_subset_freeSpace hF hψ hH1 hball)

/-- Unconditional `thm:EnvGenThm` when `ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar ⊆ freeSpace Xobst`. -/
theorem isEnvelopeGenerator_of_starBall_subset_freeSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {y₀ ξ : E} {rStar : ℝ}
    (hH1 : EnvGenH1At F Xobst ψ y₀ ξ rStar) (hH2 : EnvGenH2 Xobst y₀)
    (hball : Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar ⊆ freeSpace Xobst)
    (hrev : ∀ ρ > (0 : ℝ), (reverseReach F Xobst ψ y₀ ρ ∩ freeSpace Xobst).Nonempty) :
    IsEnvelopeGenerator F Xobst ψ y₀ :=
  isEnvelopeGenerator_of_envGenH1_envGenH2 hF hX hψ (envGenH1_iff.mpr ⟨ξ, rStar, hH1⟩) hH2
    (forwardReach_nonempty_of_starBall_subset_freeSpace hF hψ.unifPos.hasPosRunningCost hH1 hball)
    hrev

end EnvelopeGeneratorTheorem

end Papers.arxiv_2208_07488
