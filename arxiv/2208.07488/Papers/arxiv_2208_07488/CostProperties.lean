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
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.ODE.FilippovPerturbation
import PaperLib.Analysis.ODE.TonelliSemicontinuity

/-!
# Continuity and Local Lipschitz Regularity of Reachable Sets for `arXiv:2208.07488`

Formalizes `prop:CostProperties(a)`, the unconstrained repair of `prop:CostProperties(d)` via
`ODE.exists_isNonautDiffInclusionSolOn_dist_le`, and `exists_isAdmissibleTraj_perturb_cost_lt`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

/-! ## 1. Compactness Tubes, Cost-Splitting, and Hausdorff Helpers -/

private lemma exists_time_trajCost_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) (α : ℝ) (hα0 : 0 ≤ α) (hαT : α ≤ trajCost ψ T π) :
    ∃ t ∈ Icc 0 T, trajCost ψ t π = α :=
  intermediate_value_Icc hπ.nonneg (continuousOn_trajCost hF hψ_cont hπ)
    (by rw [trajCost_zero]; exact ⟨hα0, hαT⟩)

private lemma norm_sub_le_of_mem_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {K : Set E} {M : ℝ} (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M)
    {x y : E} {T t₁ t₂ : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (hmem : ∀ t ∈ Icc 0 T, π t ∈ K) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ‖π t₂ - π t₁‖ ≤ M * (t₂ - t₁) := by
  obtain ⟨v, hv, hrep, hae⟩ := ((hπ.mono_right (ht₁.trans ht₁₂) ht₂).shift ht₁ ht₁₂).sol
  have h1 := hrep (t₂ - t₁) ⟨sub_nonneg.mpr ht₁₂, le_rfl⟩
  dsimp only at h1; rw [add_zero, add_sub_cancel] at h1
  have hbd : ∀ᵐ s ∂(volume.restrict (Icc 0 (t₂ - t₁))), ‖v s‖ ≤ M :=
    (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun s ⟨hs, hsI⟩ ↦
      hM _ (hmem _ ⟨by linarith [hsI.1], by linarith [hsI.2]⟩) _ hs
  rw [sub_eq_of_eq_add' h1]
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    (intervalIntegral.norm_integral_le_integral_norm (sub_nonneg.mpr ht₁₂)).trans
      (intervalIntegral.integral_mono_ae_restrict (sub_nonneg.mpr ht₁₂) hv.norm
        intervalIntegrable_const hbd)

private lemma cost_sub_ge_of_unifPos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {c₀ : ℝ} (hc₀ : 0 < c₀) (hψ_ge : ∀ p, c₀ ≤ ψ p)
    {x y : E} {T t₁ t₂ : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    c₀ * (t₂ - t₁) ≤ trajCost ψ t₂ π - trajCost ψ t₁ π := by
  have hsub := (hπ.mono_right (ht₁.trans ht₁₂) ht₂).shift ht₁ ht₁₂
  have hadd := trajCost_eq_add_shift hF hψ_cont (hπ.mono_right (ht₁.trans ht₁₂) ht₂) ht₁ ht₁₂
  linarith [(le_div_iff₀ hc₀).mp (hsub.time_le_of_cost_le hF hψ_cont hc₀ hψ_ge le_rfl)]

private lemma integral_infDist_eq_zero {E : Type*} [PseudoMetricSpace E]
    {F : E → Set E} {T t : ℝ} {π v : ℝ → E} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hae : ∀ᵐ s ∂(volume.restrict (Icc 0 T)), v s ∈ F (π s)) :
    ∫ s in (0 : ℝ)..t, infDist (v s) (F (π s)) = 0 := by
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp ?_),
    intervalIntegral.integral_zero]
  rw [uIoc_of_le ht0]
  exact (ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)) hae).mono
    fun _ ↦ infDist_zero_of_mem

private lemma infEDist_le_of_approx {E : Type*} [PseudoMetricSpace E] {y : E} {S : Set E}
    {M c₀ a b μ : ℝ} (hM0 : 0 ≤ M) (hc₀ : 0 < c₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : 0 < μ)
    (happrox : ∀ δ : ℝ, 0 < δ → δ < μ → ∃ z ∈ S, dist y z ≤ a + (M / c₀) * (b + δ)) :
    infEDist y S ≤ ENNReal.ofReal (a + (M / c₀) * b) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  obtain ⟨z, hz, hdist⟩ := happrox (min (μ / 2) ((ε : ℝ) * c₀ / (M + 1)))
    (lt_min (half_pos hμ) (by positivity)) ((min_le_left _ _).trans_lt (half_lt_self hμ))
  have hM1 : 0 < M + 1 := by positivity
  have hMδ : (M / c₀) * min (μ / 2) ((ε : ℝ) * c₀ / (M + 1)) ≤ (ε : ℝ) :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (div_nonneg hM0 hc₀.le)).trans <|
      (by field_simp [hc₀.ne', hM1.ne'] : (M / c₀) * ((ε : ℝ) * c₀ / (M + 1)) =
        (M / (M + 1)) * (ε : ℝ)).trans_le
        (mul_le_of_le_one_left hεr.le ((div_le_one hM1).mpr (by linarith)))
  refine (infEDist_le_edist_of_mem hz).trans ?_
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (add_nonneg ha (mul_nonneg (div_nonneg hM0 hc₀.le) hb)) hεr.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma dist_y_trim_le {E : Type*} [NormedAddCommGroup E]
    {y pT pt : E} {M c₀ a b η dt : ℝ} (hM0 : 0 ≤ M) (hc₀ : 0 < c₀)
    (hy : ‖pT - y‖ ≤ a) (hpt : ‖pT - pt‖ ≤ M * dt) (hdt : c₀ * dt ≤ b + η) :
    dist y pt ≤ a + (M / c₀) * (b + η) := by
  have htri : dist y pt ≤ ‖pT - y‖ + ‖pT - pt‖ := by
    simpa only [dist_comm y pT, dist_eq_norm] using dist_triangle y pT pt
  linarith [hpt.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hc₀).mpr (by linarith) :
      dt ≤ (b + η) / c₀) hM0),
    show M * ((b + η) / c₀) = (M / c₀) * (b + η) by ring]

private lemma forward_traj_ball_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ : HasUnifPosRunningCost ψ) (x₀ : E) (R₀ B : ℝ) :
    ∃ c₀ R_traj M : ℝ, 0 < c₀ ∧ 0 ≤ R_traj ∧ 0 ≤ M ∧ (∀ p, c₀ ≤ ψ p) ∧
      (∀ z ∈ closedBall (0 : E) (R_traj + 1), ∀ v ∈ F z, ‖v‖ ≤ M) ∧
      ∀ x ∈ closedBall x₀ R₀, ∀ y T π, IsUnconstrainedTraj F x y T π →
        trajCost ψ T π ≤ B → T ≤ B / c₀ ∧ ∀ t ∈ Icc 0 T, π t ∈ closedBall (0 : E) R_traj := by
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.exists_pos_le; obtain ⟨γ, c_g, hγ, hc_g, hlin⟩ := hF.linearGrowth
  let R_traj : ℝ := max 0 ((‖x₀‖ + max R₀ 0 + c_g / γ) * Real.exp (γ * (B / c₀)))
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall (0 : E) (R_traj + 1))
  refine ⟨c₀, R_traj, M, hc₀, le_max_left _ _, hM0, hψ_ge, hM, fun x hx y T π hπ hcost ↦ ?_⟩
  have hT_le : T ≤ B / c₀ := hπ.time_le_of_cost_le hF hψ.continuous hc₀ hψ_ge hcost
  refine ⟨hT_le, fun t ht ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right]; rw [mem_closedBall, dist_eq_norm] at hx
  have hna : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa only [sub_add_cancel] using norm_add_le (x - x₀) x₀
  exact (hπ.norm_le_gronwall_of_linearGrowth hγ hc_g hlin t ht).trans <| (mul_le_mul
    (by linarith [hx.trans (le_max_left R₀ 0)]) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hT_le hγ.le)) (Real.exp_pos _).le (by positivity)).trans
    (le_max_right _ _)

private lemma reverse_traj_ball_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ : HasUnifPosRunningCost ψ) (y₀ : E) (B : ℝ) :
    ∃ c₀ R_rev M : ℝ, 0 < c₀ ∧ 0 ≤ R_rev ∧ 0 ≤ M ∧ (∀ p, c₀ ≤ ψ p) ∧
      (∀ z ∈ closedBall (0 : E) R_rev, ∀ v ∈ F z, ‖v‖ ≤ M) ∧
      ∀ x T π, IsUnconstrainedTraj F x y₀ T π → trajCost ψ T π ≤ B →
        T ≤ B / c₀ ∧ ∀ t ∈ Icc 0 T, π t ∈ closedBall (0 : E) R_rev := by
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.exists_pos_le; obtain ⟨γ, c_g, hγ, hc_g, hlin⟩ := hF.linearGrowth
  let R_rev : ℝ := (‖y₀‖ + c_g / γ) * Real.exp (γ * (B / c₀))
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall (0 : E) R_rev)
  refine ⟨c₀, R_rev, M, hc₀, by positivity, hM0, hψ_ge, hM, fun x T π hπ hcost ↦ ?_⟩
  have hT_le : T ≤ B / c₀ := hπ.time_le_of_cost_le hF hψ.continuous hc₀ hψ_ge hcost
  refine ⟨hT_le, fun t ht ↦ ?_⟩; rw [mem_closedBall, dist_zero_right]
  exact (hπ.rev_norm_le_gronwall_of_linearGrowth hγ hc_g hlin t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT_le hγ.le)) (by positivity))

private lemma hausdorffEDist_Icc_reach {E : Type*} [PseudoMetricSpace E]
    (S : ℝ → Set E) {M c₀ ρ₀ : ℝ} (hM0 : 0 ≤ M) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀)
    (hmono : ∀ {μ ν : ℝ}, 0 < μ → μ ≤ ν → ∀ y ∈ S μ, y ∈ S ν)
    (htrim : ∀ {μ ν : ℝ}, 0 < μ → μ ≤ ν → ν ≤ ρ₀ + 1 → ∀ y ∈ S ν, y ∈ S μ ∨
      ∀ δ : ℝ, 0 < δ → δ < μ → ∃ z ∈ S μ, dist y z ≤ (M / c₀) * ((ν - μ) + δ)) :
    ∃ K ≥ (0 : ℝ), ∀ μ ∈ Icc (ρ₀ / 2) (ρ₀ + 1), ∀ ν ∈ Icc (ρ₀ / 2) (ρ₀ + 1),
      hausdorffEDist (S μ) (S ν) ≤ ENNReal.ofReal (K * |μ - ν|) := by
  refine ⟨M / c₀, div_nonneg hM0 hc₀.le, fun μ hμ ν hν ↦ ?_⟩
  wlog hμν : μ ≤ ν generalizing μ ν
  · rw [hausdorffEDist_comm, abs_sub_comm]; exact this ν hν μ hμ (not_le.mp hμν).le
  have hμ0 : 0 < μ := (half_pos hρ₀).trans_le hμ.1
  rw [abs_of_nonpos (sub_nonpos.mpr hμν), neg_sub]
  refine hausdorffEDist_le_of_infEDist
    (fun y hy ↦ by rw [infEDist_zero_of_mem (hmono hμ0 hμν y hy)]; exact bot_le)
    fun y hy ↦ (htrim hμ0 hμν hν.2 y hy).elim
      (fun h ↦ by rw [infEDist_zero_of_mem h]; exact bot_le) fun happrox ↦ by
        simpa only [zero_add] using infEDist_le_of_approx (a := 0) (b := ν - μ) hM0 hc₀ le_rfl
          (sub_nonneg.mpr hμν) hμ0 fun δ hδ0 hδμ ↦ by simpa only [zero_add] using happrox δ hδ0 hδμ

private lemma tendsto_hausdorffEDist_and_dist_of_lip {E : Type*} [PseudoMetricSpace E]
    {S : ℝ → Set E} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hlip : ∃ K ≥ (0 : ℝ), ∀ μ ∈ Icc (ρ₀ / 2) (ρ₀ + 1), ∀ ν ∈ Icc (ρ₀ / 2) (ρ₀ + 1),
      hausdorffEDist (S μ) (S ν) ≤ ENNReal.ofReal (K * |μ - ν|)) :
    Tendsto (fun μ ↦ hausdorffEDist (S μ) (S ρ₀)) (𝓝 ρ₀) (𝓝 0) ∧
      Tendsto (fun μ ↦ hausdorffDist (S μ) (S ρ₀)) (𝓝 ρ₀) (𝓝 0) := by
  obtain ⟨K, hK0, hle⟩ := hlip
  have hIcc : Icc (ρ₀ / 2) (ρ₀ + 1) ∈ 𝓝 ρ₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hρ₀_m : ρ₀ ∈ Icc (ρ₀ / 2) (ρ₀ + 1) := ⟨by linarith, by linarith⟩
  have hc : Continuous (fun μ : ℝ ↦ K * |μ - ρ₀|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  have hr : Tendsto (fun μ : ℝ ↦ K * |μ - ρ₀|) (𝓝 ρ₀) (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using hc.tendsto ρ₀
  have he : Tendsto (fun μ : ℝ ↦ ENNReal.ofReal (K * |μ - ρ₀|)) (𝓝 ρ₀) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.mono hIcc fun μ hμ ↦ hle μ hμ ρ₀ hρ₀_m),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ ↦ hausdorffDist_nonneg) (Eventually.mono hIcc fun μ hμ ↦
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK0 (abs_nonneg _)) (hle μ hμ ρ₀ hρ₀_m))⟩

private lemma hausdorffPair_ball_of_edist {E : Type*} [PseudoMetricSpace E] (S : E → Set E)
    {x₀ : E} (h : ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ x₁ ∈ ball x₀ δ, ∀ x₂ ∈ ball x₀ δ,
      hausdorffEDist (S x₁) (S x₂) ≤ ENNReal.ofReal (K * dist x₁ x₂)) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ x₁ ∈ ball x₀ δ, ∀ x₂ ∈ ball x₀ δ,
      hausdorffEDist (S x₁) (S x₂) ≤ ENNReal.ofReal (K * dist x₁ x₂) ∧
      hausdorffDist (S x₁) (S x₂) ≤ K * dist x₁ x₂ :=
  let ⟨δ, hδ, K, hK, hle⟩ := h; ⟨δ, hδ, K, hK, fun x₁ hx₁ x₂ hx₂ ↦ ⟨hle x₁ hx₁ x₂ hx₂,
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK dist_nonneg) (hle x₁ hx₁ x₂ hx₂)⟩⟩

/-! ## 2. Boundedness and Continuity in Radius (`prop:CostProperties(a)`) -/

/-- Forward reachable set `F_ρ(x)` is nonempty when `x ∈ closure (freeSpace Xobst)` and `0 < ρ`. -/
theorem forwardReach_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Set E) (Xobst : Set E) (ψ : E × E → ℝ) {x : E}
    (hx : x ∈ closure (freeSpace Xobst)) {ρ : ℝ} (hρ : 0 < ρ) :
    (forwardReach F Xobst ψ x ρ).Nonempty :=
  ⟨x, mem_forwardReach_iff.mpr <| by
    rw [costDist_self_eq_zero F Xobst ψ hx]; exact ENNReal.ofReal_pos.mpr hρ⟩

/-- Reverse reachable set `R_ρ(x)` is nonempty when `x ∈ closure (freeSpace Xobst)` and `0 < ρ`. -/
theorem reverseReach_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Set E) (Xobst : Set E) (ψ : E × E → ℝ) {x : E}
    (hx : x ∈ closure (freeSpace Xobst)) {ρ : ℝ} (hρ : 0 < ρ) :
    (reverseReach F Xobst ψ x ρ).Nonempty :=
  ⟨x, mem_reverseReach_iff.mpr <| by
    rw [costDist_self_eq_zero F Xobst ψ hx]; exact ENNReal.ofReal_pos.mpr hρ⟩

/-- Forward reachable sets `F_ρ(x)` are bounded under `StandingHypotheses`. -/
theorem forwardReach_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E) {ψ : E × E → ℝ}
    (hψ : HasUnifPosRunningCost ψ) (x : E) (ρ : ℝ) :
    Bornology.IsBounded (forwardReach F Xobst ψ x ρ) := by
  by_cases hρ : 0 < ρ
  · obtain ⟨_, R_traj, _, _, _, _, _, _, hball⟩ := forward_traj_ball_data hF hψ x 0 ρ
    refine (isBounded_iff_subset_closedBall (0 : E)).mpr ⟨R_traj, fun y hy ↦ ?_⟩
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hy)
    exact hπ.unconstrained.end_eq ▸ (hball x (mem_closedBall_self le_rfl) y T π hπ.unconstrained
      ((ENNReal.ofReal_lt_ofReal_iff hρ).mp hc).le).2 T ⟨hπ.unconstrained.nonneg, le_rfl⟩
  · have hemp : forwardReach F Xobst ψ x ρ = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      simp [ENNReal.ofReal_of_nonpos (not_lt.mp hρ)] at hy
    exact hemp ▸ Bornology.isBounded_empty

/-- Reverse reachable sets `R_ρ(x)` are bounded under `StandingHypotheses`. -/
theorem reverseReach_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E) {ψ : E × E → ℝ}
    (hψ : HasUnifPosRunningCost ψ) (x : E) (ρ : ℝ) :
    Bornology.IsBounded (reverseReach F Xobst ψ x ρ) := by
  by_cases hρ : 0 < ρ
  · obtain ⟨_, R_rev, _, _, _, _, _, _, hball⟩ := reverse_traj_ball_data hF hψ x ρ
    refine (isBounded_iff_subset_closedBall (0 : E)).mpr ⟨R_rev, fun y hy ↦ ?_⟩
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_reverseReach_iff.mp hy)
    exact hπ.unconstrained.start_eq ▸ (hball y T π hπ.unconstrained
      ((ENNReal.ofReal_lt_ofReal_iff hρ).mp hc).le).2 0 ⟨le_rfl, hπ.unconstrained.nonneg⟩
  · have hemp : reverseReach F Xobst ψ x ρ = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      simp [ENNReal.ofReal_of_nonpos (not_lt.mp hρ)] at hy
    exact hemp ▸ Bornology.isBounded_empty

/-- `prop:CostProperties(a)` (forward edistance): local Lipschitzness of `μ ↦ F_μ(x)`. -/
theorem hausdorffEDist_forwardReach_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ K ≥ (0 : ℝ), ∀ μ ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1), ∀ ν ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1),
      Metric.hausdorffEDist (forwardReach F Xobst ψ x μ) (forwardReach F Xobst ψ x ν) ≤
        ENNReal.ofReal (K * |μ - ν|) := by
  obtain ⟨c₀, R_traj, M, hc₀, _, hM0, hψ_ge, hM_full, hball⟩ :=
    forward_traj_ball_data hF hψ x 0 (ρ₀ + 1)
  have hM : ∀ z ∈ closedBall (0 : E) R_traj, ∀ v ∈ F z, ‖v‖ ≤ M := fun z hz ↦
    hM_full z (closedBall_subset_closedBall (by linarith) hz)
  refine hausdorffEDist_Icc_reach _ hM0 hc₀ hρ₀ (fun _ hμν y hy ↦ mem_forwardReach_iff.mpr <|
    (mem_forwardReach_iff.mp hy).trans_le (ENNReal.ofReal_le_ofReal hμν))
    fun {μ ν} hμ hμν hνB y hy ↦ ?_
  obtain ⟨T, π, hπ, hc_lt⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hy)
  have hc_ltR : trajCost ψ T π < ν := (ENNReal.ofReal_lt_ofReal_iff (hμ.trans_le hμν)).mp hc_lt
  by_cases hlt_μ : trajCost ψ T π < μ
  · exact Or.inl <| mem_forwardReach_iff.mpr <|
      (costDist_le_of_isAdmissibleTraj hπ).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hμ).mpr hlt_μ)
  · refine Or.inr fun δ hδ0 hδμ ↦ ?_
    obtain ⟨t, ht, _⟩ := exists_time_trajCost_eq hF hψ.continuous hπ.unconstrained
      (μ - δ) (by linarith) (by linarith [not_lt.mp hlt_μ])
    have h1 := cost_sub_ge_of_unifPos hF hψ.continuous hc₀ hψ_ge hπ.unconstrained ht.1 ht.2 le_rfl
    have hTt : T - t ≤ (ν - μ + δ) / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
    refine ⟨π t, mem_forwardReach_iff.mpr <|
        (costDist_le_of_isAdmissibleTraj (ψ := ψ) (hπ.mono_right ht.1 ht.2)).trans_lt
          ((ENNReal.ofReal_lt_ofReal_iff hμ).mpr (by linarith)), ?_⟩
    rw [dist_eq_norm, ← hπ.unconstrained.end_eq]
    exact (norm_sub_le_of_mem_compact hM hπ.unconstrained (hball x (mem_closedBall_self le_rfl) y
      T π hπ.unconstrained (hc_ltR.le.trans hνB)).2 ht.1 ht.2 le_rfl).trans
      ((mul_le_mul_of_nonneg_left hTt hM0).trans_eq (by ring))

/-- `prop:CostProperties(a)` (forward metric distance): local Lipschitzness of `μ ↦ F_μ(x)`. -/
theorem hausdorffDist_forwardReach_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ K ≥ (0 : ℝ), ∀ μ ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1), ∀ ν ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1),
      Metric.hausdorffDist (forwardReach F Xobst ψ x μ) (forwardReach F Xobst ψ x ν) ≤
        K * |μ - ν| :=
  let ⟨K, hK0, hle⟩ := hausdorffEDist_forwardReach_le hF Xobst hψ x hρ₀
  ⟨K, hK0, fun μ hμ ν hν ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hle μ hμ ν hν)⟩

/-- `prop:CostProperties(a)` (forward edistance continuity): `F_μ(x) → F_{ρ₀}(x)` as `μ → ρ₀`. -/
theorem tendsto_hausdorffEDist_forwardReach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    Tendsto (fun μ ↦ Metric.hausdorffEDist (forwardReach F Xobst ψ x μ)
      (forwardReach F Xobst ψ x ρ₀)) (𝓝 ρ₀) (𝓝 0) :=
  (tendsto_hausdorffEDist_and_dist_of_lip hρ₀ (hausdorffEDist_forwardReach_le hF Xobst hψ x hρ₀)).1

/-- `prop:CostProperties(a)` (forward distance continuity): `F_μ(x) → F_{ρ₀}(x)` as `μ → ρ₀`. -/
theorem tendsto_hausdorffDist_forwardReach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    Tendsto (fun μ ↦ Metric.hausdorffDist (forwardReach F Xobst ψ x μ)
      (forwardReach F Xobst ψ x ρ₀)) (𝓝 ρ₀) (𝓝 0) :=
  (tendsto_hausdorffEDist_and_dist_of_lip hρ₀ (hausdorffEDist_forwardReach_le hF Xobst hψ x hρ₀)).2

/-- `prop:CostProperties(a)` (reverse edistance): local Lipschitzness of `μ ↦ R_μ(x)`. -/
theorem hausdorffEDist_reverseReach_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ K ≥ (0 : ℝ), ∀ μ ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1), ∀ ν ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1),
      Metric.hausdorffEDist (reverseReach F Xobst ψ x μ) (reverseReach F Xobst ψ x ν) ≤
        ENNReal.ofReal (K * |μ - ν|) := by
  obtain ⟨c₀, _, M, hc₀, _, hM0, hψ_ge, hM, hball⟩ := reverse_traj_ball_data hF hψ x (ρ₀ + 1)
  refine hausdorffEDist_Icc_reach _ hM0 hc₀ hρ₀ (fun _ hμν y hy ↦ mem_reverseReach_iff.mpr <|
    (mem_reverseReach_iff.mp hy).trans_le (ENNReal.ofReal_le_ofReal hμν))
    fun {μ ν} hμ hμν hνB y hy ↦ ?_
  obtain ⟨T, π, hπ, hc_lt⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_reverseReach_iff.mp hy)
  have hc_ltR : trajCost ψ T π < ν := (ENNReal.ofReal_lt_ofReal_iff (hμ.trans_le hμν)).mp hc_lt
  by_cases hlt_μ : trajCost ψ T π < μ
  · exact Or.inl <| mem_reverseReach_iff.mpr <|
      (costDist_le_of_isAdmissibleTraj hπ).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hμ).mpr hlt_μ)
  · refine Or.inr fun δ hδ0 hδμ ↦ ?_
    obtain ⟨t, ht, _⟩ := exists_time_trajCost_eq hF hψ.continuous hπ.unconstrained
      (trajCost ψ T π - (μ - δ)) (by linarith [not_lt.mp hlt_μ]) (by linarith)
    have hadd := trajCost_eq_add_shift hF hψ.continuous hπ.unconstrained ht.1 ht.2
    have h1 := cost_sub_ge_of_unifPos hF hψ.continuous hc₀ hψ_ge hπ.unconstrained le_rfl ht.1 ht.2
    have ht_le : t ≤ (ν - μ + δ) / c₀ := (le_div_iff₀ hc₀).mpr
      (by linarith [trajCost_zero (ψ := ψ) (π := π)])
    have hny : dist y (π t) ≤ M * t := by
      rw [dist_comm, dist_eq_norm, ← hπ.unconstrained.start_eq]
      simpa only [sub_zero] using norm_sub_le_of_mem_compact hM hπ.unconstrained
        (hball y T π hπ.unconstrained (hc_ltR.le.trans hνB)).2 le_rfl ht.1 ht.2
    exact ⟨π t, mem_reverseReach_iff.mpr <|
        (costDist_le_of_isAdmissibleTraj (ψ := ψ) (hπ.shift ht.1 ht.2)).trans_lt (by
          rw [show trajCost ψ (T - t) (fun s ↦ π (t + s)) = μ - δ by linarith]
          exact (ENNReal.ofReal_lt_ofReal_iff hμ).mpr (by linarith)),
      hny.trans ((mul_le_mul_of_nonneg_left ht_le hM0).trans_eq (by ring))⟩

/-- `prop:CostProperties(a)` (reverse metric distance): local Lipschitzness of `μ ↦ R_μ(x)`. -/
theorem hausdorffDist_reverseReach_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ K ≥ (0 : ℝ), ∀ μ ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1), ∀ ν ∈ Set.Icc (ρ₀ / 2) (ρ₀ + 1),
      Metric.hausdorffDist (reverseReach F Xobst ψ x μ) (reverseReach F Xobst ψ x ν) ≤
        K * |μ - ν| :=
  let ⟨K, hK0, hle⟩ := hausdorffEDist_reverseReach_le hF Xobst hψ x hρ₀
  ⟨K, hK0, fun μ hμ ν hν ↦ ENNReal.toReal_le_of_le_ofReal (by positivity) (hle μ hμ ν hν)⟩

/-- `prop:CostProperties(a)` (reverse edistance continuity): `R_μ(x) → R_{ρ₀}(x)` as `μ → ρ₀`. -/
theorem tendsto_hausdorffEDist_reverseReach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    Tendsto (fun μ ↦ Metric.hausdorffEDist (reverseReach F Xobst ψ x μ)
      (reverseReach F Xobst ψ x ρ₀)) (𝓝 ρ₀) (𝓝 0) :=
  (tendsto_hausdorffEDist_and_dist_of_lip hρ₀ (hausdorffEDist_reverseReach_le hF Xobst hψ x hρ₀)).1

/-- `prop:CostProperties(a)` (reverse distance continuity): `R_μ(x) → R_{ρ₀}(x)` as `μ → ρ₀`. -/
theorem tendsto_hausdorffDist_reverseReach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ) (x : E) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    Tendsto (fun μ ↦ Metric.hausdorffDist (reverseReach F Xobst ψ x μ)
      (reverseReach F Xobst ψ x ρ₀)) (𝓝 ρ₀) (𝓝 0) :=
  (tendsto_hausdorffEDist_and_dist_of_lip hρ₀ (hausdorffEDist_reverseReach_le hF Xobst hψ x hρ₀)).2

/-! ## 3. Unconstrained Perturbation and `prop:CostProperties(d)` -/

private lemma exists_unconstrainedTraj_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) (x₀ : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ y π, IsUnconstrainedTraj F x₀ y T π := by
  rcases hT.eq_or_lt with rfl | hTpos
  · exact ⟨x₀, fun _ ↦ x₀, isUnconstrainedTraj_refl F x₀⟩
  · obtain ⟨γ, c_g, hγ, hc_g, hlin⟩ := hF.linearGrowth
    let R_ext : ℝ := max 1 ((‖x₀‖ + c_g / γ) * Real.exp (γ * T))
    have hR_pos : 0 < R_ext := zero_lt_one.trans_le (le_max_left _ _)
    let ret : E → E := fun z ↦ (R_ext / max R_ext ‖z‖) • z
    have hret_bd : ∀ z : E, ‖ret z‖ ≤ R_ext ∧ ‖ret z‖ ≤ ‖z‖ := fun z ↦ by
      have hd : 0 < max R_ext ‖z‖ := hR_pos.trans_le (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hd.le)]
      exact ⟨(div_mul_eq_mul_div R_ext (max R_ext ‖z‖) ‖z‖).symm ▸ (div_le_iff₀ hd).mpr
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hR_pos.le),
        mul_le_of_le_one_left (norm_nonneg z) ((div_le_one hd).mpr (le_max_left _ _))⟩
    obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
      (isCompact_closedBall (0 : E) R_ext)
    have hF_ret_bd : ∀ z : E, ∀ w ∈ F (ret z), ‖w‖ ≤ M := fun z w hw ↦
      hM (ret z) (mem_closedBall_zero_iff.mpr (hret_bd z).1) w hw
    have hF_ret : ODE.IsMarchaudMap (fun z ↦ F (ret z)) :=
      ⟨fun z ↦ hF.marchaud.nonempty (ret z), fun z ↦ hF.marchaud.convex (ret z),
        ODE.hasClosedGraphSetValued_iff.mpr <| hF.marchaud.hasClosedGraph.preimage
          (((continuous_const.div (continuous_const.max continuous_norm) fun z ↦
            (hR_pos.trans_le (le_max_left _ _)).ne').smul continuous_id).comp
              continuous_fst |>.prodMk continuous_snd),
        ODE.isLocallyBoundedSetValued_iff.mpr fun _ ↦ ⟨univ, univ_mem, M, fun z _ ↦ hF_ret_bd z⟩⟩
    obtain ⟨π, hπ0, hsol_aff⟩ := ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud
      (0 : E →L[ℝ] E) hF_ret hM0 hF_ret_bd hTpos (g := fun _ ↦ (0 : E))
      aestronglyMeasurable_const le_rfl (Eventually.of_forall fun _ ↦ by simp) x₀
    have hsol_ret : ODE.IsNonautDiffInclusionSolOn (fun _ z ↦ F (ret z)) 0 T π :=
      hsol_aff.mono_field fun _ _ _ _ ⟨w, hw, hyw⟩ ↦ by
        simp only [zero_apply, zero_add] at hyw; exact hyw ▸ hw
    have hbd := (IsUnconstrainedTraj.mk hTpos.le hπ0 rfl hsol_ret).norm_le_gronwall_of_linearGrowth
      hγ hc_g fun z w hw ↦ (hlin (ret z) w hw).trans
        (by linarith [mul_le_mul_of_nonneg_left (hret_bd z).2 hγ.le])
    obtain ⟨v, hv, hrep, hae⟩ := hsol_ret
    refine ⟨π T, π, IsUnconstrainedTraj.mk hTpos.le hπ0 rfl ⟨v, hv, hrep, ?_⟩⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htI
    have hz : ‖π t‖ ≤ R_ext := (hbd t htI).trans (le_max_right _ _)
    simpa [ret, max_eq_left hz, div_self hR_pos.ne'] using ht

private lemma isAdmissible_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) : IsAdmissibleTraj F ∅ x y T π :=
  IsAdmissibleTraj.mk hπ fun _ _ ↦ subset_closure (mem_freeSpace_iff.mpr (notMem_empty _))

private lemma track_on_tube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {K_tube : Set E} (hK_tube : IsCompact K_tube) {L_F M R_tube B_ψ : ℝ}
    (hL_F : 0 < L_F)
    (hLip_F : ∀ x ∈ K_tube, ∀ y ∈ K_tube, ∀ v ∈ F x, ∃ w ∈ F y, ‖v - w‖ ≤ L_F * ‖x - y‖)
    (hM : ∀ z ∈ K_tube, ∀ v ∈ F z, ‖v‖ ≤ M) (hR_tube_pos : 0 < R_tube)
    {x₁ y z : E} {T : ℝ} {π : ℝ → E} (hTpos : 0 < T) (hπ : IsUnconstrainedTraj F x₁ y T π)
    (hR_tube_K : ∀ t ∈ Icc 0 T, closedBall (π t) R_tube ⊆ K_tube)
    (hδ_bd : Real.exp (L_F * T) * ‖z - x₁‖ < R_tube)
    (hψ_bd : ∀ p ∈ K_tube ×ˢ closedBall (0 : E) M, ∀ q ∈ K_tube ×ˢ closedBall (0 : E) M,
      dist p q ≤ max 1 L_F * (Real.exp (L_F * T) * ‖z - x₁‖) → |ψ p - ψ q| ≤ B_ψ) :
    ∃ π', IsUnconstrainedTraj F z (π' T) T π' ∧ (∀ t ∈ Icc 0 T, π' t ∈ K_tube) ∧
      (∀ t ∈ Icc 0 T, ‖π' t - π t‖ ≤ Real.exp (L_F * T) * ‖z - x₁‖) ∧
      |trajCost ψ T π' - trajCost ψ T π| ≤ T * B_ψ := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  obtain ⟨π', v', hπ'0, hv'int, hπ'rep, hπ'mem, hae', hdist_t, hvel_t⟩ :=
    ODE.exists_isNonautDiffInclusionSolOn_dist_le hF.marchaud hK_tube hL_F.le hLip_F hTpos
      hR_tube_pos hv hrep hR_tube_K (by
        rw [hπ.start_eq, integral_infDist_eq_zero hTpos.le le_rfl hae, add_zero]; exact hδ_bd)
  have hπ'_traj := IsUnconstrainedTraj.mk hTpos.le hπ'0 rfl ⟨v', hv'int, hπ'rep, hae'⟩
  have hdist_all : ∀ t ∈ Icc 0 T, ‖π' t - π t‖ ≤ Real.exp (L_F * T) * ‖z - x₁‖ := fun t ht ↦ by
    have h1 := hdist_t t ht
    rw [hπ.start_eq, integral_infDist_eq_zero ht.1 ht.2 hae, add_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL_F.le)) (norm_nonneg _))
  have hint_c := hπ.intervalIntegrable_cost hF hψ_cont hv hrep hae
  have hint_c' := hπ'_traj.intervalIntegrable_cost hF hψ_cont hv'int hπ'rep hae'
  have hae_diff : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ‖ψ (π' t, v' t) - ψ (π t, v t)‖ ≤ B_ψ := by
    filter_upwards [hae, hae', hvel_t, ae_restrict_mem measurableSet_Icc] with t hvt hv't hdv htI
    have hπt_K : π t ∈ K_tube := hR_tube_K t htI (mem_closedBall_self hR_tube_pos.le)
    rw [infDist_zero_of_mem hvt, add_zero] at hdv; rw [Real.norm_eq_abs]
    refine hψ_bd _ ⟨hπ'mem t htI, mem_closedBall_zero_iff.mpr (hM _ (hπ'mem t htI) _ hv't)⟩
      _ ⟨hπt_K, mem_closedBall_zero_iff.mpr (hM _ hπt_K _ hvt)⟩ ?_
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact (max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 L_F))
      (hdv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 L_F) (norm_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left (hdist_all t htI) (zero_le_one.trans (le_max_left 1 L_F)))
  refine ⟨π', hπ'_traj, hπ'mem, hdist_all, ?_⟩
  rw [trajCost_eq_integral_vel hTpos.le hv'int hπ'rep hae',
    trajCost_eq_integral_vel hTpos.le hv hrep hae, ← Real.norm_eq_abs,
    ← intervalIntegral.integral_sub hint_c' hint_c]
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    (intervalIntegral.norm_integral_le_integral_norm hTpos.le).trans
      (intervalIntegral.integral_mono_ae_restrict hTpos.le (hint_c'.sub hint_c).norm
        intervalIntegrable_const hae_diff)

private lemma unconstrained_track_of_cost_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ)
    (hψ_lip : ∀ K : Set (E × E), IsCompact K → ∃ Lψ : ℝ≥0, LipschitzOnWith Lψ ψ K)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ₀ c₀ R_traj M C_traj C_cost : ℝ,
      0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < c₀ ∧ 0 ≤ M ∧ 1 ≤ C_traj ∧ 0 ≤ C_cost ∧
      (∀ p, c₀ ≤ ψ p) ∧ (∀ z ∈ closedBall (0 : E) (R_traj + 1), ∀ v ∈ F z, ‖v‖ ≤ M) ∧
      (∀ x ∈ closedBall x₀ 1, ∀ y T π, IsUnconstrainedTraj F x y T π →
        trajCost ψ T π ≤ ρ → ∀ t ∈ Icc 0 T, π t ∈ closedBall (0 : E) R_traj) ∧
      ∀ x₁ ∈ closedBall x₀ δ₀, ∀ x₂ ∈ closedBall x₀ δ₀, ∀ y T π, 0 < T →
        IsUnconstrainedTraj F x₁ y T π → trajCost ψ T π ≤ ρ →
          ∃ π', IsUnconstrainedTraj F x₂ (π' T) T π' ∧
            (∀ t ∈ Icc 0 T, π' t ∈ closedBall (0 : E) (R_traj + 1)) ∧
            ‖π' T - y‖ ≤ C_traj * dist x₁ x₂ ∧
            |trajCost ψ T π' - trajCost ψ T π| ≤ C_cost * dist x₁ x₂ := by
  obtain ⟨c₀, R_traj, M, hc₀, _, hM0, hψ_ge, hM, hball⟩ := forward_traj_ball_data hF hψ x₀ 1 ρ
  let K_tube : Set E := closedBall (0 : E) (R_traj + 1)
  have hK_tube : IsCompact K_tube := isCompact_closedBall 0 (R_traj + 1)
  obtain ⟨L_F, hL_F, hLip_F⟩ := hF.exists_lip_bound hK_tube
  obtain ⟨L_ψ, hLip_ψ⟩ := hψ_lip (K_tube ×ˢ closedBall (0 : E) M)
    (hK_tube.prod (isCompact_closedBall 0 M))
  let C_traj : ℝ := Real.exp (L_F * (ρ / c₀))
  let δ₀ : ℝ := min 1 (1 / (4 * C_traj))
  let C_cost : ℝ := (ρ / c₀) * ((L_ψ : ℝ) * max 1 L_F * C_traj)
  refine ⟨δ₀, c₀, R_traj, M, C_traj, C_cost, lt_min zero_lt_one (by positivity), min_le_left _ _,
    hc₀, hM0, Real.one_le_exp (mul_nonneg hL_F.le (div_pos hρ hc₀).le), by positivity, hψ_ge, hM,
    fun x hx y T π hπ hc ↦ (hball x hx y T π hπ hc).2, fun x₁ hx₁ x₂ hx₂ y T π hTpos hπ hc ↦ ?_⟩
  obtain ⟨hT_le, hπ_ball⟩ :=
    hball x₁ (closedBall_subset_closedBall (min_le_left _ _) hx₁) y T π hπ hc
  have hR_tube : ∀ t ∈ Icc 0 T, closedBall (π t) 1 ⊆ K_tube := fun t ht ↦
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp (hπ_ball t ht)])
  have hexp_T : Real.exp (L_F * T) ≤ C_traj :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT_le hL_F.le)
  have hdx : Real.exp (L_F * T) * ‖x₂ - x₁‖ ≤ C_traj * dist x₁ x₂ :=
    (mul_le_mul_of_nonneg_right hexp_T (norm_nonneg _)).trans_eq
      (by rw [norm_sub_rev, ← dist_eq_norm])
  have hdx_lt : Real.exp (L_F * T) * ‖x₂ - x₁‖ < 1 := by
    have h12 : dist x₁ x₂ ≤ 2 * δ₀ := by
      linarith [dist_triangle_right x₁ x₂ x₀, mem_closedBall.mp hx₁, mem_closedBall.mp hx₂]
    have hC_ne : C_traj ≠ 0 := Real.exp_ne_zero _
    have h3 : C_traj * (2 * δ₀) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) (by positivity)).trans_eq
      (by field_simp [hC_ne]; ring)
    linarith [hdx.trans (mul_le_mul_of_nonneg_left h12 (by positivity))]
  obtain ⟨π', hπ'_traj, hπ'mem, hdist_all, hcost_bd⟩ := track_on_tube hF hψ.continuous hK_tube
    hL_F hLip_F hM zero_lt_one hTpos hπ hR_tube hdx_lt
    (B_ψ := (L_ψ : ℝ) * max 1 L_F * C_traj * dist x₁ x₂) fun p hp q hq hdp ↦ by
      rw [← Real.dist_eq]; exact ((lipschitzOnWith_iff_dist_le_mul.mp hLip_ψ) p hp q hq).trans
        ((mul_le_mul_of_nonneg_left (hdp.trans (mul_le_mul_of_nonneg_left hdx
          (zero_le_one.trans (le_max_left 1 L_F)))) L_ψ.coe_nonneg).trans_eq (by ring))
  refine ⟨π', hπ'_traj, hπ'mem, ?_, hcost_bd.trans ((mul_le_mul_of_nonneg_right hT_le
    (by positivity)).trans_eq (by dsimp [C_cost]; ring))⟩
  rw [← hπ.end_eq]; exact (hdist_all T ⟨hTpos.le, le_rfl⟩).trans hdx

private lemma trim_traj_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {c₀ M R_bd C_traj : ℝ} (ρ C_cost η : ℝ) (hc₀ : 0 < c₀)
    (hM0 : 0 ≤ M) (hψ_ge : ∀ p, c₀ ≤ ψ p)
    (hM : ∀ z ∈ closedBall (0 : E) R_bd, ∀ v ∈ F z, ‖v‖ ≤ M)
    {b y : E} {T d_ab : ℝ} {π' : ℝ → E} (hπ' : IsUnconstrainedTraj F b (π' T) T π')
    (hπ'_mem : ∀ t ∈ Icc 0 T, π' t ∈ closedBall (0 : E) R_bd)
    (hπ'_end : ‖π' T - y‖ ≤ C_traj * d_ab) (hcost_ub : trajCost ψ T π' ≤ ρ + C_cost * d_ab)
    (hη0 : 0 ≤ ρ - η) (hη_le : ρ - η ≤ trajCost ψ T π') :
    ∃ t ∈ Icc 0 T, trajCost ψ t π' = ρ - η ∧
      dist y (π' t) ≤ C_traj * d_ab + (M / c₀) * (C_cost * d_ab + η) := by
  obtain ⟨t, ht, hct⟩ := exists_time_trajCost_eq hF hψ_cont hπ' (ρ - η) hη0 hη_le
  have h1 := cost_sub_ge_of_unifPos hF hψ_cont hc₀ hψ_ge hπ' ht.1 ht.2 le_rfl
  exact ⟨t, ht, hct, dist_y_trim_le hM0 hc₀ hπ'_end
    (norm_sub_le_of_mem_compact hM hπ' hπ'_mem ht.1 ht.2 le_rfl) (by linarith)⟩

private lemma hausdorffEDist_ball_of_one_side {E : Type*} [PseudoMetricSpace E]
    (S : E → Set E) (x₀ : E) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hone : ∀ a ∈ closedBall x₀ δ, ∀ b ∈ closedBall x₀ δ,
      ∀ y ∈ S a, infEDist y (S b) ≤ ENNReal.ofReal (K * dist a b)) :
    ∃ δ' > (0 : ℝ), ∃ K' ≥ (0 : ℝ), ∀ x₁ ∈ ball x₀ δ', ∀ x₂ ∈ ball x₀ δ',
      hausdorffEDist (S x₁) (S x₂) ≤ ENNReal.ofReal (K' * dist x₁ x₂) :=
  ⟨δ, hδ, K, hK, fun x₁ hx₁ x₂ hx₂ ↦ hausdorffEDist_le_of_infEDist
    (hone x₁ (ball_subset_closedBall hx₁) x₂ (ball_subset_closedBall hx₂)) fun y hy ↦
      dist_comm x₁ x₂ ▸ hone x₂ (ball_subset_closedBall hx₂) x₁ (ball_subset_closedBall hx₁) y hy⟩

private lemma mem_forwardReachUnconstrained_of_traj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {ψ : E × E → ℝ} {x y : E} {T ρ : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) (hρ : 0 < ρ) (hc : trajCost ψ T π < ρ) :
    y ∈ forwardReachUnconstrained F ψ x ρ := by
  rw [mem_forwardReachUnconstrained_iff, costDistUnconstrained_def]
  exact (costDist_le_of_isAdmissibleTraj (isAdmissible_empty hπ)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hc)

/-- `prop:CostProperties(d)` (`F_ρ^u`, edistance): local Lipschitzness in `x`. -/
theorem hausdorffEDist_forwardReachUnconstrained_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ)
    (hψ_lip : ∀ K : Set (E × E), IsCompact K → ∃ Lψ : ℝ≥0, LipschitzOnWith Lψ ψ K)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ x₁ ∈ Metric.ball x₀ δ, ∀ x₂ ∈ Metric.ball x₀ δ,
        Metric.hausdorffEDist (forwardReachUnconstrained F ψ x₁ ρ)
          (forwardReachUnconstrained F ψ x₂ ρ) ≤ ENNReal.ofReal (K * dist x₁ x₂) := by
  obtain ⟨δ₀, c₀, _, M, C_traj, C_cost, hδ₀, _, hc₀, hM0, hC_traj, hC_cost, hψ_ge, hM, _,
    htrack⟩ := unconstrained_track_of_cost_le hF hψ hψ_lip x₀ hρ
  let K_lip : ℝ := C_traj + M * C_cost / c₀
  have hK_nn : 0 ≤ M * C_cost / c₀ := by positivity
  refine hausdorffEDist_ball_of_one_side (fun x ↦ forwardReachUnconstrained F ψ x ρ) x₀ δ₀ K_lip
    hδ₀ (by positivity) fun a ha b hb y hy ↦ ?_
  rw [mem_forwardReachUnconstrained_iff, costDistUnconstrained_def] at hy
  obtain ⟨T, π, hπ, hc_lt⟩ := exists_isAdmissibleTraj_of_costDist_lt hy
  have hc_ltR : trajCost ψ T π < ρ := (ENNReal.ofReal_lt_ofReal_iff hρ).mp hc_lt
  rcases hπ.unconstrained.nonneg.eq_or_lt with hT0 | hTpos
  · refine (infEDist_le_edist_of_mem (mem_forwardReachUnconstrained_of_traj
      (isUnconstrainedTraj_refl F b) hρ (by rw [trajCost_zero]; exact hρ))).trans ?_
    rw [show y = a by rw [← hπ.unconstrained.end_eq, ← hT0, hπ.unconstrained.start_eq], edist_dist]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left dist_nonneg (by dsimp [K_lip]; linarith))
  · obtain ⟨π', hπ', hπ'_mem, hπ'_end, hcost_diff⟩ :=
      htrack a ha b hb y T π hTpos hπ.unconstrained hc_ltR.le
    by_cases hlt' : trajCost ψ T π' < ρ
    · refine (infEDist_le_edist_of_mem (mem_forwardReachUnconstrained_of_traj hπ' hρ hlt')).trans ?_
      rw [edist_dist, dist_comm, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal
        (hπ'_end.trans (mul_le_mul_of_nonneg_right (by dsimp [K_lip]; linarith) dist_nonneg))
    · refine (infEDist_le_of_approx (S := forwardReachUnconstrained F ψ b ρ) (y := y)
        (a := C_traj * dist a b) (b := C_cost * dist a b) hM0 hc₀
        (mul_nonneg (by positivity) dist_nonneg) (mul_nonneg hC_cost dist_nonneg) hρ
        fun η hη0 hηρ ↦ ?_).trans_eq (by congr 1; dsimp [K_lip]; ring)
      obtain ⟨t, ht, _, hdist_pt⟩ := trim_traj_dist_le hF hψ.continuous ρ C_cost η hc₀ hM0 hψ_ge
        hM hπ' hπ'_mem hπ'_end (by linarith [(le_abs_self _).trans hcost_diff])
        (sub_pos.mpr hηρ).le (by linarith [not_lt.mp hlt'])
      exact ⟨π' t, mem_forwardReachUnconstrained_of_traj
        (hπ'.mono_right ht.1 ht.2) hρ (by linarith), hdist_pt⟩

/-- `prop:CostProperties(d)` (`F_ρ^u`, metric distance): local Lipschitzness in `x`. -/
theorem hausdorffDist_forwardReachUnconstrained_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ)
    (hψ_lip : ∀ K : Set (E × E), IsCompact K → ∃ Lψ : ℝ≥0, LipschitzOnWith Lψ ψ K)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ x₁ ∈ Metric.ball x₀ δ, ∀ x₂ ∈ Metric.ball x₀ δ,
        Metric.hausdorffDist (forwardReachUnconstrained F ψ x₁ ρ)
          (forwardReachUnconstrained F ψ x₂ ρ) ≤ K * dist x₁ x₂ :=
  let ⟨δ, hδ, K, hK, hle⟩ := hausdorffEDist_forwardReachUnconstrained_le hF hψ hψ_lip x₀ hρ
  ⟨δ, hδ, K, hK, fun x₁ hx₁ x₂ hx₂ ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hle x₁ hx₁ x₂ hx₂)⟩

/-- `prop:CostProperties(d)` (`A_ρ^u`, edistance): local Lipschitzness in `x`. -/
theorem hausdorffEDist_forwardAttainableUnconstrained_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ)
    (hψ_lip : ∀ K : Set (E × E), IsCompact K → ∃ Lψ : ℝ≥0, LipschitzOnWith Lψ ψ K)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ x₁ ∈ Metric.ball x₀ δ, ∀ x₂ ∈ Metric.ball x₀ δ,
        Metric.hausdorffEDist (forwardAttainableUnconstrained F ψ x₁ ρ)
          (forwardAttainableUnconstrained F ψ x₂ ρ) ≤ ENNReal.ofReal (K * dist x₁ x₂) := by
  obtain ⟨δ₀, c₀, R_traj, M, C_traj, C_cost, hδ₀, hδ₀_le, hc₀, hM0, _, _, hψ_ge, hM,
    hball_global, htrack⟩ := unconstrained_track_of_cost_le hF hψ hψ_lip x₀ hρ
  let K_lip : ℝ := C_traj + M * C_cost / c₀
  refine hausdorffEDist_ball_of_one_side (fun x ↦ forwardAttainableUnconstrained F ψ x ρ) x₀ δ₀
    K_lip hδ₀ (by positivity) fun a ha b hb y hy ↦ ?_
  obtain ⟨T, π, hπ, hc_eq⟩ := mem_forwardAttainableUnconstrained_iff.mp hy
  have hTpos : 0 < T := hπ.unconstrained.nonneg.lt_of_ne' fun hT0 ↦ by
    rw [hT0, trajCost_zero] at hc_eq; linarith
  obtain ⟨π', hπ', hπ'_mem, hπ'_end, hcost_diff⟩ :=
    htrack a ha b hb y T π hTpos hπ.unconstrained hc_eq.le
  by_cases hle_ρ : ρ ≤ trajCost ψ T π'
  · obtain ⟨t, ht, _, hdist_pt⟩ := trim_traj_dist_le hF hψ.continuous ρ C_cost 0 hc₀ hM0 hψ_ge
      hM hπ' hπ'_mem hπ'_end (by linarith [(le_abs_self _).trans hcost_diff])
      (sub_nonneg.mpr hρ.le) (by linarith)
    refine (infEDist_le_edist_of_mem (mem_forwardAttainableUnconstrained_iff.mpr
      ⟨t, π', isAdmissible_empty (hπ'.mono_right ht.1 ht.2), by linarith⟩)).trans ?_
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist_pt.trans_eq (by dsimp [K_lip]; ring))
  · let T_ext : ℝ := (ρ - trajCost ψ T π') / c₀
    have hT_ext : 0 ≤ T_ext := (div_pos (sub_pos.mpr (not_le.mp hle_ρ)) hc₀).le
    obtain ⟨_, σ, hσ⟩ := exists_unconstrainedTraj_on hF (π' T) hT_ext
    have h1 := cost_sub_ge_of_unifPos hF hψ.continuous hc₀ hψ_ge hσ le_rfl hT_ext le_rfl
    rw [trajCost_zero, sub_zero, mul_div_cancel₀ _ hc₀.ne'] at h1
    obtain ⟨s, hs, hcs⟩ := exists_time_trajCost_eq hF hψ.continuous hσ (ρ - trajCost ψ T π')
      (sub_nonneg.mpr (not_le.mp hle_ρ).le) (by linarith)
    have hσs := hσ.mono_right hs.1 hs.2
    let π_cat : ℝ → E := fun t ↦ if t ≤ T then π' t else σ (t - T)
    have hcat : IsUnconstrainedTraj F b (σ s) (T + s) π_cat := by
      simpa [π_cat, hσs.end_eq] using hπ'.concat hσs
    have hcat_cost : trajCost ψ (T + s) π_cat = ρ := by
      dsimp only [π_cat]; rw [trajCost_concat hF hψ.continuous hπ' hσs, hcs, add_sub_cancel]
    have hσ_mem : ∀ u ∈ Icc 0 s, σ u ∈ closedBall (0 : E) (R_traj + 1) := fun u hu ↦ by
      rcases hu.1.eq_or_lt with rfl | hu_pos
      · rw [hσ.start_eq]; exact hπ'_mem T ⟨hTpos.le, le_rfl⟩
      · have h2 : π_cat (T + u) = σ u := by
          dsimp [π_cat]; rw [ite_eq_right (not_le_of_gt (by linarith))]; simp
        exact closedBall_subset_closedBall (by linarith) (h2 ▸ hball_global b
          (closedBall_subset_closedBall hδ₀_le hb) (σ s) (T + s) π_cat hcat hcat_cost.le
          (T + u) ⟨by linarith, by linarith [hu.2]⟩)
    have hnorm_sub : ‖π' T - σ s‖ ≤ M * s := by
      rw [norm_sub_rev, ← hσ.start_eq]
      simpa only [sub_zero] using norm_sub_le_of_mem_compact hM hσs hσ_mem le_rfl hs.1 le_rfl
    have hcost_sub : c₀ * s ≤ C_cost * dist a b + 0 := by
      have h2 := cost_sub_ge_of_unifPos hF hψ.continuous hc₀ hψ_ge hσs le_rfl hs.1 le_rfl
      rw [trajCost_zero, sub_zero] at h2; linarith [(abs_le.mp hcost_diff).1]
    refine (infEDist_le_edist_of_mem (mem_forwardAttainableUnconstrained_iff.mpr
      ⟨T + s, π_cat, isAdmissible_empty hcat, hcat_cost⟩)).trans ?_
    rw [edist_dist]; exact ENNReal.ofReal_le_ofReal
      ((dist_y_trim_le hM0 hc₀ hπ'_end hnorm_sub hcost_sub).trans_eq (by dsimp [K_lip]; ring))

/-- `prop:CostProperties(d)` (`A_ρ^u`, metric distance): local Lipschitzness in `x`. -/
theorem hausdorffDist_forwardAttainableUnconstrained_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ)
    (hψ_lip : ∀ K : Set (E × E), IsCompact K → ∃ Lψ : ℝ≥0, LipschitzOnWith Lψ ψ K)
    (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ x₁ ∈ Metric.ball x₀ δ, ∀ x₂ ∈ Metric.ball x₀ δ,
        Metric.hausdorffDist (forwardAttainableUnconstrained F ψ x₁ ρ)
          (forwardAttainableUnconstrained F ψ x₂ ρ) ≤ K * dist x₁ x₂ :=
  let ⟨δ, hδ, K, hK, hle⟩ :=
    hausdorffEDist_forwardAttainableUnconstrained_le hF hψ hψ_lip x₀ hρ
  ⟨δ, hδ, K, hK, fun x₁ hx₁ x₂ hx₂ ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hle x₁ hx₁ x₂ hx₂)⟩

private lemma unitCost_props {E : Type*} [PseudoMetricSpace E] :
    HasUnifPosRunningCost (fun _ : E × E ↦ (1 : ℝ)) ∧
      ∀ K : Set (E × E), IsCompact K →
        ∃ Lψ : ℝ≥0, LipschitzOnWith Lψ (fun _ : E × E ↦ (1 : ℝ)) K :=
  ⟨hasUnifPosRunningCost_iff.mpr ⟨continuous_const, 1, zero_lt_one, fun _ ↦ le_rfl⟩,
    fun _ _ ↦ ⟨0, lipschitzOnWith_iff_dist_le_mul.mpr fun _ _ _ _ ↦ by simp⟩⟩

/-- Unit-cost specialization of `prop:CostProperties(d)` for `forwardReachUnconstrained`. -/
theorem forwardReachUnconstrained_lipschitz_unitCost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ x₁ ∈ Metric.ball x₀ δ, ∀ x₂ ∈ Metric.ball x₀ δ,
        Metric.hausdorffEDist (forwardReachUnconstrained F (fun _ ↦ 1) x₁ ρ)
          (forwardReachUnconstrained F (fun _ ↦ 1) x₂ ρ) ≤ ENNReal.ofReal (K * dist x₁ x₂) ∧
        Metric.hausdorffDist (forwardReachUnconstrained F (fun _ ↦ 1) x₁ ρ)
          (forwardReachUnconstrained F (fun _ ↦ 1) x₂ ρ) ≤ K * dist x₁ x₂ :=
  let ⟨hψ, hψ_lip⟩ := unitCost_props (E := E)
  hausdorffPair_ball_of_edist (fun x ↦ forwardReachUnconstrained F (fun _ ↦ 1) x ρ)
    (hausdorffEDist_forwardReachUnconstrained_le hF hψ hψ_lip x₀ hρ)

/-- Unit-cost specialization of `prop:CostProperties(d)` for `forwardAttainableUnconstrained`. -/
theorem forwardAttainableUnconstrained_lipschitz_unitCost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ x₁ ∈ Metric.ball x₀ δ, ∀ x₂ ∈ Metric.ball x₀ δ,
        Metric.hausdorffEDist (forwardAttainableUnconstrained F (fun _ ↦ 1) x₁ ρ)
          (forwardAttainableUnconstrained F (fun _ ↦ 1) x₂ ρ) ≤ ENNReal.ofReal (K * dist x₁ x₂) ∧
        Metric.hausdorffDist (forwardAttainableUnconstrained F (fun _ ↦ 1) x₁ ρ)
          (forwardAttainableUnconstrained F (fun _ ↦ 1) x₂ ρ) ≤ K * dist x₁ x₂ :=
  let ⟨hψ, hψ_lip⟩ := unitCost_props (E := E)
  hausdorffPair_ball_of_edist (fun x ↦ forwardAttainableUnconstrained F (fun _ ↦ 1) x ρ)
    (hausdorffEDist_forwardAttainableUnconstrained_le hF hψ hψ_lip x₀ hρ)

/-! ## 4. Free-Space Interior Perturbation for `thm:EAlongTrajectories` -/

/-- Free-space interior local-Lipschitz perturbation lemma: any admissible trajectory
`π ∈ Π(x₀, y)` whose image `π([0, T])` lies strictly in `freeSpace Xobst` can be tracked by
admissible free-space trajectories starting from any `z` sufficiently close to `x₀`, landing in
`Metric.ball y r` with cost strictly below `trajCost ψ T π + ε`. -/
theorem exists_isAdmissibleTraj_perturb_cost_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasUnifPosRunningCost ψ)
    {x₀ y : E} {T : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x₀ y T π)
    (hfree : ∀ t ∈ Set.Icc 0 T, π t ∈ freeSpace Xobst) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ z ∈ Metric.ball x₀ δ,
      ∃ T' π', IsAdmissibleTraj F Xobst z (π' T') T' π' ∧
        (∀ t ∈ Set.Icc 0 T', π' t ∈ freeSpace Xobst) ∧
        π' T' ∈ Metric.ball y r ∧
        trajCost ψ T' π' < trajCost ψ T π + ε := by
  rcases hπ.unconstrained.nonneg.eq_or_lt with hT0 | hTpos
  · have hx₀_free : x₀ ∈ freeSpace Xobst := hπ.unconstrained.start_eq ▸ hfree 0 ⟨le_rfl, hT0.le⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := isOpen_iff.mp (isOpen_freeSpace hX) x₀ hx₀_free
    refine ⟨min r r₁, lt_min hr hr₁, fun z hz ↦ ?_⟩
    have hz_free := hball₁ (ball_subset_ball (min_le_right _ _) hz)
    refine ⟨0, fun _ ↦ z, isAdmissibleTraj_refl F Xobst (subset_closure hz_free),
      fun _ _ ↦ hz_free, ?_, by rw [← hT0, trajCost_zero, trajCost_zero]; linarith⟩
    rw [← hπ.unconstrained.end_eq, ← hT0, hπ.unconstrained.start_eq]
    exact ball_subset_ball (min_le_left _ _) hz
  · let C : Set E := π '' Icc 0 T
    have hC : IsCompact C := isCompact_Icc.image_of_continuousOn hπ.continuousOn
    obtain ⟨r₁, hr₁, hed_gt⟩ := exists_pos_forall_lt_edist hC hX
      (disjoint_left.mpr fun _ ⟨t, ht, hwt⟩ hw ↦ (mem_freeSpace_iff.mp (hfree t ht)) (hwt ▸ hw))
    let R_tube : ℝ := min 1 (r₁ : ℝ)
    have hR_tube_pos : 0 < R_tube := lt_min zero_lt_one hr₁
    have htube_free : ∀ t ∈ Icc 0 T, closedBall (π t) R_tube ⊆ freeSpace Xobst := fun t ht w hw ↦
      mem_freeSpace_iff.mpr fun hw_obst ↦ (hed_gt (π t) ⟨t, ht, rfl⟩ w hw_obst).not_ge <| by
        rw [edist_dist, dist_comm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ((mem_closedBall.mp hw).trans (min_le_right _ _))
    obtain ⟨R_max, hC_ball⟩ := hC.isBounded.subset_closedBall (0 : E)
    let K_tube : Set E := closedBall (0 : E) (max R_max 0 + R_tube)
    have hK_tube : IsCompact K_tube := isCompact_closedBall 0 (max R_max 0 + R_tube)
    have hR_tube_K : ∀ t ∈ Icc 0 T, closedBall (π t) R_tube ⊆ K_tube := fun t ht ↦
      closedBall_subset_closedBall'
        (by linarith [mem_closedBall.mp (hC_ball ⟨t, ht, rfl⟩), le_max_left R_max 0])
    obtain ⟨M, _, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact hK_tube
    obtain ⟨L_F, hL_F, hLip_F⟩ := hF.exists_lip_bound hK_tube
    obtain ⟨η, hη, hη_uc⟩ := uniformContinuousOn_iff.mp
      ((hK_tube.prod (isCompact_closedBall (0 : E) M)).uniformContinuousOn_of_continuous
        hψ.continuous.continuousOn) (ε / (2 * T)) (by positivity)
    let E_T : ℝ := Real.exp (L_F * T)
    let δ : ℝ := min (R_tube / (2 * E_T)) (min (r / (2 * E_T)) (η / (2 * (max 1 L_F * E_T))))
    have hET_pos : 0 < E_T := Real.exp_pos _
    have hpos_m : 0 < max 1 L_F := zero_lt_one.trans_le (le_max_left 1 L_F)
    refine ⟨δ, lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun z hz ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hz
    have hmul : ∀ {u v : ℝ}, 0 < v → ‖z - x₀‖ < u / (2 * v) → v * ‖z - x₀‖ < u / 2 :=
      fun hv h ↦ (mul_lt_mul_of_pos_left h hv).trans_eq (by field_simp [hv.ne'])
    have hET_R := hmul hET_pos (hz.trans_le (min_le_left _ _))
    have hET_r := hmul hET_pos (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hET_η : max 1 L_F * (E_T * ‖z - x₀‖) < η / 2 := by
      rw [← mul_assoc]
      exact hmul (mul_pos hpos_m hET_pos)
        (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨π', hπ'_traj, _, hdist_all, hcost_bd⟩ := track_on_tube hF hψ.continuous hK_tube
      hL_F hLip_F hM hR_tube_pos hTpos hπ.unconstrained hR_tube_K (by linarith)
      (B_ψ := ε / (2 * T)) fun p hp q hq hdp ↦
        (Real.dist_eq _ _ ▸ hη_uc p hp q hq (hdp.trans_lt (hET_η.trans (half_lt_self hη)))).le
    have hfree' : ∀ t ∈ Icc 0 T, π' t ∈ freeSpace Xobst := fun t ht ↦ htube_free t ht
      (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hdist_all t ht).trans (by linarith)))
    refine ⟨T, π', IsAdmissibleTraj.mk hπ'_traj fun t ht ↦ subset_closure (hfree' t ht), hfree',
      by rw [mem_ball, dist_eq_norm, ← hπ.unconstrained.end_eq]
         exact (hdist_all T ⟨hTpos.le, le_rfl⟩).trans_lt (hET_r.trans (half_lt_self hr)),
      by have h1 : trajCost ψ T π' - trajCost ψ T π ≤ ε / 2 :=
           (le_abs_self _).trans (hcost_bd.trans_eq (by field_simp [hTpos.ne'])); linarith⟩

end Papers.arxiv_2208_07488
