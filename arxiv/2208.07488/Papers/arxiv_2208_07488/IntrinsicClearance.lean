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
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Intrinsic Properties of Clearance and the Galaga Examples for `arXiv:2208.07488`

Formalizes Section 3 (`sec:CLRProps`, L724–942) of *Kinodynamic Control Systems and Discontinuities
in Clearance* (`arXiv:2208.07488` v1): `prop:ClearanceDistanceBound`, `rem:NotLips`,
`thm:ClrIncreaseAlongTrajectories`, `lem:ClrToWitness`, `mem_freeSpace_of_optimal_lt`, and
`ex:GalagaIntro` (Corner Passage and Slanted Wall with repaired point `z' = (1/2, 2)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

/-! ## 1. Distance Bound, Positivity in Free Space, and Increment Inequality -/

section DistanceBound
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- `prop:ClearanceDistanceBound`: `clr(x) ≤ clr(z) + d_c(x, z)` for all `x, z : E`. -/
theorem clearance_le_clearance_add_costDist {F : E → Set E} (hF : StandingHypotheses F)
    (Xobst : Set E) {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    (x z : E) : clearance F Xobst ψ x ≤ clearance F Xobst ψ z + costDist F Xobst ψ x z := by
  rw [clearance_def, clearance_def, ENNReal.iInf_add]
  exact le_iInf fun y ↦ (iInf_le (fun w : Xobst ↦ costDist F Xobst ψ x w) y).trans
    ((costDist_triangle hF hψ_cont hψ_nn x z y).trans_eq (add_comm _ _))

private lemma exists_pos_cost_le_of_exit {F : E → Set E} (hF : StandingHypotheses F)
    {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ (Xobst : Set E) (y : E) (T : ℝ) (π : ℝ → E),
      y ∉ Metric.closedBall x r → IsAdmissibleTraj F Xobst x y T π → δ ≤ trajCost ψ T π := by
  obtain ⟨M, hM0, hM⟩ :=
    hF.marchaud.isLocallyBounded.exists_bound_on_isCompact (isCompact_closedBall x r)
  obtain ⟨p₀, _, hp₀⟩ := ((isCompact_closedBall x r).prod
    (isCompact_closedBall (0 : E) M)).exists_isMinOn ⟨(x, 0),
      Metric.mem_closedBall_self hr.le, Metric.mem_closedBall_self hM0⟩ hψ.continuous.continuousOn
  refine ⟨ψ p₀ * r / (M + 1), div_pos (mul_pos (hψ.pos p₀) hr) (by positivity),
    fun _ y T π hy hπ ↦ ?_⟩
  obtain ⟨v, hv, hrep, hae⟩ := hπ.unconstrained.sol
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
  let S : Set ℝ := {s ∈ Set.Icc 0 T | r ≤ ‖π s - x‖}
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let s₀ := sInf S
  have hs₀ : s₀ ∈ S :=
    (((hπ.continuousOn.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem ⟨T, ⟨hπ.unconstrained.nonneg, le_rfl⟩,
        by simpa [hπ.unconstrained.end_eq] using hy.le⟩ hS_bdd
  have hs₀_gt : 0 < s₀ := lt_of_le_of_ne hs₀.1.1 fun h0 ↦ by
    have h := hs₀.2; rw [← h0, hπ.unconstrained.start_eq, sub_self, norm_zero] at h; linarith
  have hsubU : Set.uIcc 0 s₀ ⊆ Set.uIcc 0 T := uIcc_of_le hs₀_gt.le ▸
    uIcc_of_le hπ.unconstrained.nonneg ▸ Set.Icc_subset_Icc_right hs₀.1.2
  have hball_ae : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 s₀)),
      v u ∈ F (π u) ∧ π u ∈ Metric.closedBall x r := by
    refine (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hs₀.1.2) hae).and ?_
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact (ae_restrict_mem measurableSet_Ico).mono fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt (not_le.mp fun hge ↦
        not_lt.mpr (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs₀.1.2⟩, hge⟩) hu.2)
  have hnorm : r ≤ M * s₀ := hs₀.2.trans (((by
    rw [hrep s₀ hs₀.1, hπ.unconstrained.start_eq, add_sub_cancel_left] :
      π s₀ - x = ∫ u in (0 : ℝ)..s₀, v u) ▸
    intervalIntegral.norm_integral_le_integral_norm hs₀_gt.le).trans (by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
        intervalIntegral.integral_mono_ae_restrict hs₀_gt.le (hv.mono_set hsubU).norm
          intervalIntegrable_const (hball_ae.mono fun u ⟨hu, hK⟩ ↦ hM (π u) hK (v u) hu)))
  have h1 := intervalIntegral.integral_mono_ae_restrict hs₀_gt.le intervalIntegrable_const
    ((hπ.unconstrained.intervalIntegrable_cost hF hψ.continuous hv hrep hae).mono_set hsubU)
    (hball_ae.mono fun u ⟨hu, hK⟩ ↦ hp₀ ⟨hK,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hM (π u) hK (v u) hu⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm,
    ← trajCost_eq_integral_vel_of_le hs₀_gt.le hs₀.1.2 hv hrep hae] at h1
  have hs₀_ge : r / (M + 1) ≤ s₀ := (div_le_iff₀ (by positivity : 0 < M + 1)).mpr (by nlinarith)
  exact ((by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hs₀_ge (hψ.pos p₀).le :
    ψ p₀ * r / (M + 1) ≤ ψ p₀ * s₀).trans h1).trans (trajCost_mono hF hψ.continuous
      (fun p ↦ (hψ.pos p).le) hπ.unconstrained hs₀_gt.le hs₀.1.2 le_rfl)

/-- Every `x ∈ freeSpace Xobst` has `0 < clr(x)` (`Xobst` closed, `HasPosRunningCost ψ`). -/
theorem clearance_pos_of_mem_freeSpace {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {x : E}
    (hx : x ∈ freeSpace Xobst) : 0 < clearance F Xobst ψ x := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_freeSpace hX) x hx
  obtain ⟨δ, hδ, hcost⟩ := exists_pos_cost_le_of_exit hF hψ x (half_pos hr₀)
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ) ?_; rw [clearance_def]
  exact le_iInf fun ⟨y, hy⟩ ↦ by rw [costDist_def]; exact le_sInf fun _ ⟨T, π, hπ, heq⟩ ↦
    heq ▸ ENNReal.ofReal_le_ofReal (hcost Xobst y T π (fun hc ↦
      (mem_freeSpace_iff.mp (hball (Metric.closedBall_subset_ball (half_lt_self hr₀) hc))) hy) hπ)

/-- `rem:NotLips` in `ℝ≥0∞`: `clr(x) - clr(z) ≤ d_c(x, z)`. -/
theorem clearance_sub_le_costDist {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p) (x z : E) :
    clearance F Xobst ψ x - clearance F Xobst ψ z ≤ costDist F Xobst ψ x z :=
  tsub_le_iff_right.mpr
    ((clearance_le_clearance_add_costDist hF Xobst hψ_cont hψ_nn x z).trans_eq (add_comm _ _))

/-- `rem:NotLips` in `ℝ`: `clr(x).toReal - clr(z).toReal ≤ d_c(x, z).toReal` when `< ⊤`. -/
theorem clearance_toReal_sub_le_costDist_toReal {F : E → Set E} (hF : StandingHypotheses F)
    (Xobst : Set E) {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    {x z : E} (hz : clearance F Xobst ψ z < ⊤) (hxz : costDist F Xobst ψ x z < ⊤) :
    (clearance F Xobst ψ x).toReal - (clearance F Xobst ψ z).toReal ≤
      (costDist F Xobst ψ x z).toReal := by
  have hle := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hz, hxz⟩).ne
    (clearance_le_clearance_add_costDist hF Xobst hψ_cont hψ_nn x z)
  rw [ENNReal.toReal_add hz.ne hxz.ne] at hle; linarith

end DistanceBound

/-! ## 2. One-Sided Limits Along Trajectories and Principle of Optimality -/

section AlongTrajectories

private lemma tendsto_ofReal_trajCost_sub {g : ℝ → ℝ} {τ : ℝ} (hg : ContinuousAt g τ) (s : Set ℝ) :
    Tendsto (fun t ↦ ENNReal.ofReal (g τ - g t)) (𝓝[s] τ) (𝓝 0) ∧
      Tendsto (fun t ↦ ENNReal.ofReal (g t - g τ)) (𝓝[s] τ) (𝓝 0) :=
  let hg' := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := s))
  let hc := ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.tendsto (0 : ℝ)
  ⟨hc.comp (by simpa only [sub_self] using (tendsto_const_nhds (x := g τ)).sub hg'),
    hc.comp (by simpa only [sub_self] using hg'.sub (tendsto_const_nhds (x := g τ)))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private lemma costDist_along_traj_le {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) {x y : E} {T t₁ t₂ : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    costDist F Xobst ψ (π t₁) (π t₂) ≤ ENNReal.ofReal (trajCost ψ t₂ π - trajCost ψ t₁ π) :=
  have hsub := hπ.mono_right (ht₁.trans ht₁₂) ht₂
  (sub_eq_of_eq_add' (trajCost_eq_add_shift hF hψ_cont hsub.unconstrained ht₁ ht₁₂)).symm ▸
    costDist_le_of_isAdmissibleTraj (hsub.shift ht₁ ht₁₂)

/-- If `clr(π t₂) < ⊤` along admissible `π`, then `clr(π t₁) < ⊤` (`0 ≤ t₁ ≤ t₂ ≤ T`). -/
theorem clearance_lt_top_of_le_of_isAdmissibleTraj {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    {x y : E} {T t₁ t₂ : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y T π)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) (hclr : clearance F Xobst ψ (π t₂) < ⊤) :
    clearance F Xobst ψ (π t₁) < ⊤ :=
  ((clearance_le_clearance_add_costDist hF Xobst hψ_cont hψ_nn (π t₁) (π t₂)).trans
    (add_le_add le_rfl (costDist_along_traj_le hF hψ_cont hπ ht₁ ht₁₂ ht₂))).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hclr, ENNReal.ofReal_lt_top⟩)

/-- `thm:ClrIncreaseAlongTrajectories`: along admissible `π` (`τ ∈ (0, T)`, `clr(π τ) < ⊤`),
one-sided limits exist at `τ` with `lim_{t → τ⁻} clr(π t) ≤ clr(π τ) ≤ lim_{t → τ⁺} clr(π t)`. -/
theorem tendsto_clearance_nhdsLT_and_nhdsGT_along_traj {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    {x y : E} {T τ : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y T π)
    (hτ : τ ∈ Set.Ioo 0 T) (hclr : clearance F Xobst ψ (π τ) < ⊤) : ∃ l₁ l₂ : ℝ≥0∞,
      Tendsto (fun t ↦ clearance F Xobst ψ (π t)) (𝓝[<] τ) (𝓝 l₁) ∧
      Tendsto (fun t ↦ clearance F Xobst ψ (π t)) (𝓝[>] τ) (𝓝 l₂) ∧
      l₁ ≤ clearance F Xobst ψ (π τ) ∧ clearance F Xobst ψ (π τ) ≤ l₂ := by
  let u : ℝ → ℝ≥0∞ := fun t ↦ clearance F Xobst ψ (π t); let g : ℝ → ℝ := fun t ↦ trajCost ψ t π
  have hg_at : ContinuousAt g τ := (continuousOn_trajCost hF hψ_cont hπ.unconstrained τ
    ⟨hτ.1.le, hτ.2.le⟩).continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  have hstep : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      u t₁ ≤ u t₂ + ENNReal.ofReal (g t₂ - g t₁) := fun t₁ t₂ ht₁ ht₁₂ ht₂ ↦
    (clearance_le_clearance_add_costDist hF Xobst hψ_cont hψ_nn (π t₁) (π t₂)).trans
      (add_le_add le_rfl (costDist_along_traj_le hF hψ_cont hπ ht₁ ht₁₂ ht₂))
  have hsup_L : Filter.limsup u (𝓝[<] τ) ≤ Filter.liminf u (𝓝[<] τ) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ0, hδ⟩ :=
      Metric.continuousAt_iff.mp hg_at ((ε : ℝ) / 2) (half_pos (NNReal.coe_pos.mpr hε))
    let a := max 0 (τ - δ); have haτ : a < τ := max_lt hτ.1 (sub_lt_self τ hδ0)
    have hgL : ∀ s ∈ Set.Ioo a τ, g τ - g s < (ε : ℝ) / 2 := fun s hs ↦ by
      have hd := hδ (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith [le_max_right 0 (τ - δ), hs.1])
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    let M : ℝ≥0∞ := ⨆ t ∈ Set.Ioo a τ, u t
    have hM_top : M < ⊤ := (iSup₂_le fun t ht ↦ (hstep ((le_max_left 0 _).trans ht.1.le)
      ht.2.le hτ.2.le).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (hgL t ht).le))).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hclr, ENNReal.ofReal_lt_top⟩)
    obtain ⟨tstar, htstar, htstar_ge⟩ :
        ∃ tstar ∈ Set.Ioo a τ, M ≤ u tstar + ENNReal.ofReal ((ε : ℝ) / 2) := by
      rcases eq_or_ne M 0 with hM0 | hM0
      · exact ⟨(a + τ) / 2, ⟨by linarith, by linarith⟩, by simp [hM0]⟩
      · obtain ⟨tstar, htstar, hlt'⟩ := lt_biSup_iff.mp (ENNReal.sub_lt_self hM_top.ne hM0
          (ENNReal.ofReal_pos.mpr (half_pos (NNReal.coe_pos.mpr hε))).ne')
        exact ⟨tstar, htstar, tsub_le_iff_right.mp hlt'.le⟩
    refine (Filter.limsup_le_of_le (by isBoundedDefault) (Filter.eventually_of_mem
      (Ioo_mem_nhdsLT haτ) fun _ ht ↦ le_biSup u ht)).trans (tsub_le_iff_right.mp
      (Filter.le_liminf_of_le (by isBoundedDefault) (Filter.eventually_of_mem
        (Ioo_mem_nhdsLT htstar.2) fun t ht ↦ tsub_le_iff_right.mpr (htstar_ge.trans ?_))))
    refine (add_le_add ((hstep ((le_max_left 0 _).trans htstar.1.le) ht.1.le
      (ht.2.le.trans hτ.2.le)).trans (add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal (q := (ε : ℝ) / 2) ?_))) le_rfl).trans_eq ?_
    · linarith [trajCost_mono hF hψ_cont hψ_nn hπ.unconstrained
        (((le_max_left 0 _).trans htstar.1.le).trans ht.1.le) ht.2.le hτ.2.le, hgL tstar htstar]
    · rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
        add_halves, ENNReal.ofReal_coe_nnreal]
  have hsup_R : Filter.limsup u (𝓝[>] τ) ≤ Filter.liminf u (𝓝[>] τ) := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hg_at (ε : ℝ) (NNReal.coe_pos.mpr hε)
    refine tsub_le_iff_right.mp (Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hτ.2 (lt_add_of_pos_right τ hδ0)))
        fun t₂ ht₂ ↦ tsub_le_iff_right.mpr (Filter.limsup_le_of_le (by isBoundedDefault)
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₂.1) fun t₁ ht₁ ↦ ?_))))
    have hd := hδ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂.1)]; linarith [ht₂.2, min_le_right T (τ + δ)])
    rw [Real.dist_eq] at hd
    refine (hstep (hτ.1.le.trans ht₁.1.le) ht₁.2.le (ht₂.2.le.trans (min_le_left _ _))).trans
      (add_le_add le_rfl ((ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal))
    linarith [trajCost_mono hF hψ_cont hψ_nn hπ.unconstrained hτ.1.le ht₁.1.le
      ((ht₁.2.le.trans ht₂.2.le).trans (min_le_left _ _)), (abs_lt.mp hd).2]
  have hl₁ := tendsto_of_le_liminf_of_limsup_le (f := 𝓝[<] τ) le_rfl hsup_L
  have hl₂ := tendsto_of_le_liminf_of_limsup_le (f := 𝓝[>] τ) le_rfl hsup_R
  have htL : Tendsto (fun t ↦ u τ + ENNReal.ofReal (g τ - g t)) (𝓝[<] τ) (𝓝 (u τ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := u τ)).add (tendsto_ofReal_trajCost_sub hg_at (Set.Iio τ)).1
  have htR : Tendsto (fun t ↦ u t + ENNReal.ofReal (g t - g τ)) (𝓝[>] τ)
      (𝓝 (Filter.liminf u (𝓝[>] τ))) := by
    simpa only [add_zero] using hl₂.add (tendsto_ofReal_trajCost_sub hg_at (Set.Ioi τ)).2
  exact ⟨_, _, hl₁, hl₂, le_of_tendsto_of_tendsto hl₁ htL
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ.1) fun _ ht ↦ hstep ht.1.le ht.2.le hτ.2.le),
    le_of_tendsto_of_tendsto tendsto_const_nhds htR
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hτ.2) fun _ ht ↦ hstep hτ.1.le ht.1.le ht.2.le)⟩

/-- `limUnder` form of `thm:ClrIncreaseAlongTrajectories`. -/
theorem limUnder_clearance_nhdsLT_le_and_le_nhdsGT {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    {x y : E} {T τ : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y T π)
    (hτ : τ ∈ Set.Ioo 0 T) (hclr : clearance F Xobst ψ (π τ) < ⊤) :
    Tendsto (fun t ↦ clearance F Xobst ψ (π t)) (𝓝[<] τ)
        (𝓝 (limUnder (𝓝[<] τ) (fun t ↦ clearance F Xobst ψ (π t)))) ∧
      Tendsto (fun t ↦ clearance F Xobst ψ (π t)) (𝓝[>] τ)
        (𝓝 (limUnder (𝓝[>] τ) (fun t ↦ clearance F Xobst ψ (π t)))) ∧
      limUnder (𝓝[<] τ) (fun t ↦ clearance F Xobst ψ (π t)) ≤ clearance F Xobst ψ (π τ) ∧
      clearance F Xobst ψ (π τ) ≤ limUnder (𝓝[>] τ) (fun t ↦ clearance F Xobst ψ (π t)) := by
  obtain ⟨_, _, h1, h2, hle1, hle2⟩ :=
    tendsto_clearance_nhdsLT_and_nhdsGT_along_traj hF hψ_cont hψ_nn hπ hτ hclr
  rw [h1.limUnder_eq, h2.limUnder_eq]; exact ⟨h1, h2, hle1, hle2⟩

/-- Real-valued left-limit corollary of `thm:ClrIncreaseAlongTrajectories`. -/
theorem tendsto_clearance_toReal_nhdsLT_along_traj {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    {x y : E} {T τ : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y T π)
    (hτ : τ ∈ Set.Ioo 0 T) (hclr : clearance F Xobst ψ (π τ) < ⊤) :
    ∃ l₁ : ℝ, Tendsto (fun t ↦ (clearance F Xobst ψ (π t)).toReal) (𝓝[<] τ) (𝓝 l₁) ∧
      l₁ ≤ (clearance F Xobst ψ (π τ)).toReal := by
  obtain ⟨l₁, _, h1, _, hle1, _⟩ :=
    tendsto_clearance_nhdsLT_and_nhdsGT_along_traj hF hψ_cont hψ_nn hπ hτ hclr
  exact ⟨l₁.toReal, (ENNReal.tendsto_toReal (hle1.trans_lt hclr).ne).comp h1,
    ENNReal.toReal_mono hclr.ne hle1⟩

/-- Real-valued right-limit corollary of `thm:ClrIncreaseAlongTrajectories`. -/
theorem tendsto_clearance_toReal_nhdsGT_along_traj {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ_cont : Continuous ψ) (hψ_nn : ∀ p, 0 ≤ ψ p)
    {x y : E} {T τ : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y T π)
    (hτ : τ ∈ Set.Ioo 0 T) (hclr : clearance F Xobst ψ (π τ) < ⊤)
    (hl₂_top : limUnder (𝓝[>] τ) (fun t ↦ clearance F Xobst ψ (π t)) < ⊤) :
    ∃ l₂ : ℝ, Tendsto (fun t ↦ (clearance F Xobst ψ (π t)).toReal) (𝓝[>] τ) (𝓝 l₂) ∧
      (clearance F Xobst ψ (π τ)).toReal ≤ l₂ := by
  obtain ⟨_, l₂, _, h2, _, hle2⟩ :=
    tendsto_clearance_nhdsLT_and_nhdsGT_along_traj hF hψ_cont hψ_nn hπ hτ hclr
  rw [h2.limUnder_eq] at hl₂_top
  exact ⟨l₂.toReal, (ENNReal.tendsto_toReal hl₂_top.ne).comp h2,
    ENNReal.toReal_mono hl₂_top.ne hle2⟩

/-- `lem:ClrToWitness` (Principle of Optimality): along optimal `π` to `y ∈ wit(x)`,
`clr(x) - clr(π t) = d_c(x, π t) = c_{π(0,t)}` and `clr(π t) < ⊤` for all `t ∈ [0, T]`. -/
theorem principle_of_optimality_clearance {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ_cont : Continuous ψ)
    (hψ_nn : ∀ p, 0 ≤ ψ p) {x y : E} (hclr : clearance F Xobst ψ x < ⊤)
    (hy : y ∈ witnessSet F Xobst ψ x) {T : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y T π)
    (hopt : ENNReal.ofReal (trajCost ψ T π) = clearance F Xobst ψ x) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : clearance F Xobst ψ (π t) < ⊤ ∧
      costDist F Xobst ψ x (π t) = ENNReal.ofReal (trajCost ψ t π) ∧
      clearance F Xobst ψ x - clearance F Xobst ψ (π t) = costDist F Xobst ψ x (π t) ∧
      clearance F Xobst ψ (π t) + costDist F Xobst ψ x (π t) = clearance F Xobst ψ x := by
  have hd_pre := costDist_le_of_isAdmissibleTraj (ψ := ψ) (hπ.mono_right ht.1 ht.2)
  have hclr_suf : clearance F Xobst ψ (π t) ≤
      ENNReal.ofReal (trajCost ψ (T - t) (fun s ↦ π (t + s))) := by
    rw [clearance_def]; exact (iInf_le _ ⟨y, hX.frontier_subset (mem_witnessSet_iff.mp hy).1⟩).trans
      (costDist_le_of_isAdmissibleTraj (hπ.shift ht.1 ht.2))
  have hsum : ENNReal.ofReal (trajCost ψ (T - t) (fun s ↦ π (t + s))) +
      ENNReal.ofReal (trajCost ψ t π) = clearance F Xobst ψ x := by
    rw [add_comm, ← ENNReal.ofReal_add (trajCost_nonneg hψ_nn ht.1 π)
      (trajCost_nonneg hψ_nn (sub_nonneg.mpr ht.2) _),
      ← trajCost_eq_add_shift hF hψ_cont hπ.unconstrained ht.1 ht.2, hopt]
  have htri := clearance_le_clearance_add_costDist hF Xobst hψ_cont hψ_nn x (π t)
  have hclr_eq := le_antisymm hclr_suf ((ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
    (hsum.le.trans (htri.trans (add_le_add le_rfl hd_pre))))
  have hd_eq := le_antisymm hd_pre ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
    (hsum.le.trans (htri.trans (hclr_eq ▸ le_rfl))))
  have hadd := hclr_eq ▸ hd_eq ▸ hsum
  have hlt := (hadd ▸ le_self_add).trans_lt hclr
  exact ⟨hlt, hd_eq, by rw [← hadd, ENNReal.add_sub_cancel_left hlt.ne], hadd⟩

/-- Along optimal `π` achieving `clr(x)`, every `π t` (`t ∈ [0, T)`) stays in `freeSpace Xobst`. -/
theorem mem_freeSpace_of_optimal_lt {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π)
    (hopt : ENNReal.ofReal (trajCost ψ T π) = clearance F Xobst ψ x) {t : ℝ}
    (ht : t ∈ Set.Ico 0 T) : π t ∈ freeSpace Xobst := by
  by_contra hnot; rw [mem_freeSpace_iff, not_not] at hnot
  have hclr_le : clearance F Xobst ψ x ≤ ENNReal.ofReal (trajCost ψ t π) := by
    rw [clearance_def]; exact (iInf_le (fun w : Xobst ↦ costDist F Xobst ψ x w) ⟨π t, hnot⟩).trans
      (costDist_le_of_isAdmissibleTraj (hπ.mono_right ht.1 ht.2.le))
  have hlt := trajCost_lt_of_lt hF hψ hπ.unconstrained ht.1 ht.2 le_rfl
  exact lt_irrefl _ (hopt ▸ hclr_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    ((trajCost_nonneg (fun p ↦ (hψ.pos p).le) ht.1 π).trans_lt hlt)).mpr hlt))

end AlongTrajectories

/-! ## 3. The Galaga Control System (`ex:GalagaIntro`) -/

private noncomputable abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev p2 (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

section GalagaSystem

/-- Parameterized vector field for the Galaga system (`Eqn:GalagaSystem`): `(x₁, x₂) ↦ (u, 1)`. -/
def galagaControl (_ : EuclideanSpace ℝ (Fin 2)) (u : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[u, 1]
theorem galagaControl_def (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    galagaControl x u = !₂[u, 1] := (rfl)
@[simp] theorem galagaControl_apply (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    galagaControl x u = !₂[u, 1] := by rfl

/-- Velocity multifunction `F(x) = { !₂[u, 1] | u ∈ [-1, 1] }` of the Galaga system. -/
def galagaF : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  paramVelocitySet galagaControl (Set.Icc (-1) 1)
theorem galagaF_def : galagaF = paramVelocitySet galagaControl (Set.Icc (-1) 1) := (rfl)
@[simp] theorem mem_galagaF_iff {x v : EuclideanSpace ℝ (Fin 2)} :
    v ∈ galagaF x ↔ v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 = 1 := by
  rw [galagaF_def, mem_paramVelocitySet_iff]
  exact ⟨fun ⟨_, hu, heq⟩ ↦ heq ▸ ⟨hu, by simp⟩,
    fun ⟨hv0, hv1⟩ ↦ ⟨v 0, hv0, by ext i; fin_cases i <;> simp [hv1]⟩⟩

/-- Unit running cost `ψ ≡ 1` used in `ex:GalagaIntro`. -/
def galagaPsi : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
theorem galagaPsi_def : galagaPsi = fun _ ↦ (1 : ℝ) := (rfl)
@[simp] theorem galagaPsi_apply (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    galagaPsi p = 1 := by rfl
@[simp] theorem trajCost_galagaPsi (T : ℝ) (π : ℝ → EuclideanSpace ℝ (Fin 2)) :
    trajCost galagaPsi T π = T := by rw [trajCost_def]; simp [galagaPsi_def]

private lemma galagaF_norm_le {x v : E2} (hv : v ∈ galagaF x) : ‖v‖ ≤ 2 := by
  rw [mem_galagaF_iff] at hv
  nlinarith [norm_nonneg v, show ‖v‖ ^ 2 ≤ (2 : ℝ) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [hv.1.1, hv.1.2, show ‖v 1‖ ^ 2 = 1 by simp [hv.2]]]

/-- Standing hypotheses **(SH1)**–**(SH3)** hold for `galagaF`. -/
theorem galaga_standingHypotheses : StandingHypotheses galagaF := by
  refine ⟨⟨fun _ ↦ ⟨!₂[0, 1], by simp⟩, fun _ v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_, ?_,
    fun _ ↦ ⟨Set.univ, Filter.univ_mem, 2, fun _ _ _ ↦ galagaF_norm_le⟩⟩,
    ⟨1, 2, zero_lt_one, two_pos, fun x _ hv ↦ by linarith [galagaF_norm_le hv, norm_nonneg x]⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ v hv ↦ Set.mem_add.mpr ⟨v, by simpa using hv,
      0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩, add_zero v⟩⟩⟩
  · rw [mem_galagaF_iff] at hv₁ hv₂ ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨⟨by nlinarith [hv₁.1.1, hv₂.1.1], by nlinarith [hv₁.1.2, hv₂.1.2]⟩,
      by rw [hv₁.2, hv₂.2, mul_one, mul_one, hab]⟩
  · rw [ODE.hasClosedGraphSetValued_iff, show {p : E2 × E2 | p.2 ∈ galagaF p.1} =
      ((fun p : E2 × E2 ↦ p.2 0) ⁻¹' Set.Icc (-1) 1) ∩
      ((fun p : E2 × E2 ↦ p.2 1) ⁻¹' {1}) from by ext ⟨_, _⟩; simp]
    exact (isClosed_Icc.preimage ((p2 0).continuous.comp continuous_snd)).inter
      (isClosed_singleton.preimage ((p2 1).continuous.comp continuous_snd))

/-- `galagaPsi` is a state-only uniformly positive running cost. -/
theorem galagaPsi_isStateOnly : IsStateOnlyRunningCost galagaPsi :=
  isStateOnlyRunningCost_iff.mpr ⟨hasUnifPosRunningCost_iff.mpr
    ⟨continuous_const, 1, zero_lt_one, fun _ ↦ by simp⟩, fun _ _ _ ↦ rfl⟩

/-- Coordinate characterization of unconstrained Galaga trajectories (`π t 1 = x 1 + t` and
`|π t 0 - x 0| ≤ t`). -/
theorem galaga_unconstrained_eq_coord {x y : EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin 2)} (hπ : IsUnconstrainedTraj galagaF x y T π) :
    ∀ t ∈ Set.Icc 0 T, π t 1 = x 1 + t ∧ |π t 0 - x 0| ≤ t := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol; intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hv_t := hv.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hπ.nonneg]; exact hsub)
  have hp_i (i : Fin 2) : π t i - x i = ∫ s in (0 : ℝ)..t, v s i :=
    (congrArg (p2 i) (by rw [hrep t ht, hπ.start_eq, add_sub_cancel_left] :
      π t - x = ∫ s in (0 : ℝ)..t, v s)).trans ((p2 i).intervalIntegral_comp_comm hv_t).symm
  have hae_t := (ae_restrict_of_ae_restrict_of_subset hsub hae).mono fun _ ↦ mem_galagaF_iff.mp
  have hcon : ∫ s in (0 : ℝ)..t, v s 1 = t := by
    rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      integral_congr_ae (hae_t.mono fun _ hs ↦ hs.2), ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le ht.1]; simp
  have hv0 : IntervalIntegrable (fun s ↦ v s 0) volume 0 t :=
    ⟨(p2 0).integrable_comp hv_t.1, (p2 0).integrable_comp hv_t.2⟩
  refine ⟨by linarith [hp_i 1, hcon], hp_i 0 ▸ abs_le.mpr ⟨?_, ?_⟩⟩
  · simpa using intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const hv0
      (hae_t.mono fun _ hs ↦ hs.1.1)
  · simpa using intervalIntegral.integral_mono_ae_restrict ht.1 hv0 intervalIntegrable_const
      (hae_t.mono fun _ hs ↦ hs.1.2)

/-- Lower bound `ENNReal.ofReal (y 1 - x 1) ≤ costDist galagaF Xobst galagaPsi x y`. -/
theorem galaga_costDist_ge (Xobst : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ENNReal.ofReal (y 1 - x 1) ≤ costDist galagaF Xobst galagaPsi x y := by
  rw [costDist_def]; refine le_sInf ?_; rintro _ ⟨T, π, hπ, rfl⟩
  have hc := galaga_unconstrained_eq_coord hπ.unconstrained T ⟨hπ.unconstrained.nonneg, le_rfl⟩
  rw [hπ.unconstrained.end_eq] at hc; rw [trajCost_galagaPsi, show T = y 1 - x 1 by linarith [hc.1]]

/-- Outside the Galaga forward cone, no admissible trajectory exists, so `costDist = ⊤`. -/
theorem galaga_costDist_eq_top_of_not_cone (Xobst : Set (EuclideanSpace ℝ (Fin 2)))
    {x y : EuclideanSpace ℝ (Fin 2)} (hnot : ¬ (x 1 ≤ y 1 ∧ |y 0 - x 0| ≤ y 1 - x 1)) :
    costDist galagaF Xobst galagaPsi x y = ⊤ := by
  rw [costDist_def, sInf_eq_top]; rintro _ ⟨T, π, hπ, rfl⟩
  have hc := galaga_unconstrained_eq_coord hπ.unconstrained T ⟨hπ.unconstrained.nonneg, le_rfl⟩
  rw [hπ.unconstrained.end_eq] at hc
  exact absurd ⟨by linarith [hπ.unconstrained.nonneg, hc.1], by linarith [hc.1, hc.2]⟩ hnot

/-- Straight-line constant-control Galaga trajectory `t ↦ x + t • !₂[u₀, 1]`. -/
theorem galaga_isUnconstrainedTraj_affine (x : EuclideanSpace ℝ (Fin 2)) {u₀ T : ℝ}
    (hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1) (hT : 0 ≤ T) :
    IsUnconstrainedTraj galagaF x (x + T • !₂[u₀, 1]) T (fun t ↦ x + t • !₂[u₀, 1]) :=
  IsUnconstrainedTraj.mk hT (by simp) rfl ⟨fun _ ↦ !₂[u₀, 1], intervalIntegrable_const,
    fun _ _ ↦ by simp, Eventually.of_forall fun _ ↦ mem_galagaF_iff.mpr ⟨hu₀, by simp⟩⟩

private lemma add_smul_vec2_0 (p : E2) (t a b : ℝ) : (p + t • !₂[a, b]) 0 = p 0 + t * a := by simp
private lemma add_smul_vec2_1 (p : E2) (t a b : ℝ) : (p + t • !₂[a, b]) 1 = p 1 + t * b := by simp

private lemma galaga_costDist_affine_eq (Xobst : Set E2) (x y : E2) {u₀ T : ℝ}
    (hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1) (hT : 0 ≤ T) (hy : x + T • !₂[u₀, 1] = y)
    (hadm : ∀ t ∈ Set.Icc 0 T, x + t • !₂[u₀, 1] ∈ closure (freeSpace Xobst)) :
    costDist galagaF Xobst galagaPsi x y = ENNReal.ofReal T := by
  refine le_antisymm ?_ ?_
  · simpa only [trajCost_galagaPsi] using costDist_le_of_isAdmissibleTraj (ψ := galagaPsi)
      (IsAdmissibleTraj.mk (hy ▸ galaga_isUnconstrainedTraj_affine x hu₀ hT) hadm)
  · have h1 := congrArg (fun p : E2 ↦ p 1) hy; rw [add_smul_vec2_1, mul_one] at h1
    simpa [show y 1 - x 1 = T by linarith] using galaga_costDist_ge Xobst x y

end GalagaSystem

/-! ## 4. Galaga Corner Passage and Slanted Wall (`ex:GalagaIntro`) -/

section GalagaExamples

private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by simp
private lemma ofReal_five_halves : ENNReal.ofReal (5 / 2 : ℝ) = 5 / 2 := by
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
private lemma affine2_eq {a b u T c d : ℝ} (h0 : a + T * u = c) (h1 : b + T = d) :
    (!₂[a, b] : E2) + T • !₂[u, 1] = !₂[c, d] := by ext i; fin_cases i <;> simp [h0, h1]
private lemma vec2_0 (a b : ℝ) : (!₂[a, b] : E2) 0 = a := by simp
private lemma vec2_1 (a b : ℝ) : (!₂[a, b] : E2) 1 = b := by simp
private lemma eq_vec2 {y : E2} {a b : ℝ} (h0 : y 0 = a) (h1 : y 1 = b) : y = !₂[a, b] := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma galaga_costDist_seg (Xobst : Set E2) (a b c d u₀ T : ℝ)
    (hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1) (hT : 0 ≤ T) (h0 : a + T * u₀ = c) (h1 : b + T = d)
    (hadm : ∀ t ∈ Set.Icc 0 T, !₂[a + t * u₀, b + t] ∈ closure (freeSpace Xobst)) :
    costDist galagaF Xobst galagaPsi (!₂[a, b]) (!₂[c, d]) = ENNReal.ofReal T :=
  galaga_costDist_affine_eq Xobst _ _ hu₀ hT (affine2_eq h0 h1) fun t ht ↦
    (affine2_eq rfl rfl).symm ▸ hadm t ht

private lemma galaga_costDist_ge_of {Xobst : Set E2} {x y : E2} {c : ℝ}
    (h : x 1 ≤ y 1 → |y 0 - x 0| ≤ y 1 - x 1 → c ≤ y 1 - x 1) :
    ENNReal.ofReal c ≤ costDist galagaF Xobst galagaPsi x y :=
  if hc : x 1 ≤ y 1 ∧ |y 0 - x 0| ≤ y 1 - x 1 then
    (ENNReal.ofReal_le_ofReal (h hc.1 hc.2)).trans (galaga_costDist_ge Xobst x y)
  else (galaga_costDist_eq_top_of_not_cone Xobst hc).symm ▸ le_top

private lemma galaga_cone_le_of_costDist_eq {Xobst : Set E2} {x y : E2} {c : ℝ} (hc : 0 ≤ c)
    (h : costDist galagaF Xobst galagaPsi x y = ENNReal.ofReal c) :
    x 1 ≤ y 1 ∧ |y 0 - x 0| ≤ y 1 - x 1 ∧ y 1 - x 1 ≤ c :=
  let hcone : x 1 ≤ y 1 ∧ |y 0 - x 0| ≤ y 1 - x 1 := not_not.mp fun hn ↦ by
    rw [galaga_costDist_eq_top_of_not_cone Xobst hn] at h; simp at h
  ⟨hcone.1, hcone.2,
    (ENNReal.ofReal_le_ofReal_iff hc).mp ((galaga_costDist_ge Xobst x y).trans_eq h)⟩

private lemma tendsto_add_smul {p v : E2} {t₀ : ℝ} {s : Set ℝ} :
    Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[s] t₀) (𝓝 (p + t₀ • v)) :=
  (Continuous.tendsto (continuous_const.add (continuous_id.smul continuous_const)) t₀).mono_left
    nhdsWithin_le_nhds

/-- Free space for Corner Passage (`ex:GalagaIntro`): `(-1, 2) × (-∞, 0] ∪ (-5, 2) × (0, ∞)`. -/
def galagaPassageFree : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (p 0 ∈ Set.Ioo (-1 : ℝ) 2 ∧ p 1 ≤ 0) ∨ (p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1)}
theorem galagaPassageFree_def : galagaPassageFree = {p : EuclideanSpace ℝ (Fin 2) |
    (p 0 ∈ Set.Ioo (-1 : ℝ) 2 ∧ p 1 ≤ 0) ∨ (p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1)} := (rfl)
@[simp] theorem mem_galagaPassageFree_iff {p : EuclideanSpace ℝ (Fin 2)} : p ∈ galagaPassageFree ↔
    (p 0 ∈ Set.Ioo (-1 : ℝ) 2 ∧ p 1 ≤ 0) ∨ (p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1) := Iff.rfl

/-- Obstacle set for the Corner Passage configuration (`ex:GalagaIntro`). -/
def galagaPassageObst : Set (EuclideanSpace ℝ (Fin 2)) := galagaPassageFreeᶜ
theorem galagaPassageObst_def : galagaPassageObst = galagaPassageFreeᶜ := (rfl)
@[simp] theorem mem_galagaPassageObst_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ galagaPassageObst ↔ ¬ p ∈ galagaPassageFree := Iff.rfl
@[simp] theorem freeSpace_galagaPassageObst : freeSpace galagaPassageObst = galagaPassageFree :=
  freeSpace_def _ ▸ galagaPassageObst_def ▸ compl_compl _

/-- `galagaPassageObst` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem galagaPassageObst_isClosed : IsClosed galagaPassageObst := by
  rw [galagaPassageObst_def, isClosed_compl_iff, show galagaPassageFree =
    {p | p 0 ∈ Set.Ioo (-1 : ℝ) 2} ∪ {p | p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1} from Set.ext fun p ↦
      ⟨(·.elim (fun h ↦ Or.inl h.1) Or.inr), (·.elim (fun h ↦ (le_or_gt (p 1) 0).elim
        (Or.inl ⟨h, ·⟩) (Or.inr ⟨⟨by linarith [h.1], h.2⟩, ·⟩)) Or.inr)⟩]
  exact (isOpen_Ioo.preimage (p2 0).continuous).union
    ((isOpen_Ioo.preimage (p2 0).continuous).inter (isOpen_Ioi.preimage (p2 1).continuous))

private lemma galagaPassage_cone_obst {y : E2} (hy : y ∈ galagaPassageObst) :
    (y 1 ≤ 0 ∧ (y 0 ≤ -1 ∨ 2 ≤ y 0)) ∨ (0 < y 1 ∧ (y 0 ≤ -5 ∨ 2 ≤ y 0)) :=
  (le_or_gt (y 1) 0).elim
    (fun h1 ↦ Or.inl ⟨h1, by by_contra h; push Not at h; exact hy (Or.inl ⟨h, h1⟩)⟩)
    fun h1 ↦ Or.inr ⟨h1, by by_contra h; push Not at h; exact hy (Or.inr ⟨h, h1⟩)⟩

private lemma mem_closure_galagaPassageFree {p : E2}
    (hp : (p 0 ∈ Set.Icc (-1 : ℝ) 2 ∧ p 1 ≤ 0) ∨ (p 0 ∈ Set.Icc (-5 : ℝ) 2 ∧ 0 ≤ p 1)) :
    p ∈ closure galagaPassageFree := by
  let v0 : ℝ := if p 0 ≤ 0 then 1 else -1
  have htnd (v : E2) : Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[>] 0) (𝓝 p) := by
    simpa using tendsto_add_smul (p := p) (v := v) (t₀ := 0) (s := Set.Ioi 0)
  rcases hp with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> [refine mem_closure_of_tendsto (htnd !₂[v0, 0])
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ Or.inl ⟨?_,
      by rw [add_smul_vec2_1]; linarith⟩); refine mem_closure_of_tendsto (htnd !₂[v0, 1])
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ Or.inr ⟨?_,
      by rw [add_smul_vec2_1]; linarith [ht.1]⟩)] <;>
    · rw [add_smul_vec2_0]; dsimp [v0]; split_ifs <;> constructor <;> nlinarith [ht.1, ht.2]

private lemma galagaPassage_seg_lo (a b c d u₀ T : ℝ) (hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hT : 0 ≤ T) (h0 : a + T * u₀ = c) (h1 : b + T = d)
    (ha : a ∈ Set.Icc (-1 : ℝ) 2) (hc : c ∈ Set.Icc (-1 : ℝ) 2) (hd : d ≤ 0) :
    costDist galagaF galagaPassageObst galagaPsi (!₂[a, b]) (!₂[c, d]) = ENNReal.ofReal T :=
  galaga_costDist_seg galagaPassageObst a b c d u₀ T hu₀ hT h0 h1 fun t ht ↦
    freeSpace_galagaPassageObst ▸ mem_closure_galagaPassageFree (Or.inl ⟨⟨
      by rw [vec2_0]; rcases le_total u₀ 0 with _ | _ <;> nlinarith [ht.1, ht.2, ha.1, hc.1, h0],
      by rw [vec2_0]; rcases le_total u₀ 0 with _ | _ <;> nlinarith [ht.1, ht.2, ha.2, hc.2, h0]⟩,
      by rw [vec2_1]; linarith [ht.2, h1, hd]⟩)

private lemma galagaPassage_clr_and_wit {x w : E2} {c : ℝ≥0∞}
    (hw_obst : w ∈ galagaPassageObst) (hw_free : w ∈ closure galagaPassageFree)
    (hd : costDist galagaF galagaPassageObst galagaPsi x w = c)
    (hlow : ∀ y ∈ galagaPassageObst, c ≤ costDist galagaF galagaPassageObst galagaPsi x y ∧
      (costDist galagaF galagaPassageObst galagaPsi x y = c → y = w)) :
    clearance galagaF galagaPassageObst galagaPsi x = c ∧
      witnessSet galagaF galagaPassageObst galagaPsi x = {w} := by
  have hclr : clearance galagaF galagaPassageObst galagaPsi x = c := by
    rw [clearance_def]; exact le_antisymm ((iInf_le _ ⟨w, hw_obst⟩).trans hd.le)
      (le_iInf fun ⟨y, hy⟩ ↦ (hlow y hy).1)
  refine ⟨hclr, Set.ext fun y ↦ ?_⟩; rw [mem_witnessSet_iff, Set.mem_singleton_iff, hclr]
  exact ⟨fun ⟨hfr, heq⟩ ↦ (hlow y (galagaPassageObst_isClosed.frontier_subset hfr)).2 heq,
    fun heq ↦ heq ▸ ⟨(frontier_eq_closure_inter_closure (s := galagaPassageObst)).symm ▸
      freeSpace_def galagaPassageObst ▸ freeSpace_galagaPassageObst.symm ▸
      ⟨subset_closure hw_obst, hw_free⟩, hd⟩⟩

/-- In the Corner Passage configuration, `d_c((-1/2, -1), (-1/2, 0)) = 1`. -/
theorem galagaPassage_costDist_xz : costDist galagaF galagaPassageObst
    galagaPsi (!₂[-1 / 2, -1]) (!₂[-1 / 2, 0]) = 1 := by
  simpa using galagaPassage_seg_lo (-1 / 2) (-1) (-1 / 2) 0 0 1 (by norm_num) zero_le_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl

private lemma galagaPassage_x_clr_wit :
    clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1]) = 1 / 2 ∧
      witnessSet galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1]) = {!₂[-1, -1 / 2]} := by
  refine galagaPassage_clr_and_wit (by simp) (mem_closure_galagaPassageFree (Or.inl
    ⟨⟨by rw [vec2_0], by rw [vec2_0]; norm_num⟩, by rw [vec2_1]; norm_num⟩))
    (ofReal_half ▸ galagaPassage_seg_lo (-1 / 2) (-1) (-1) (-1 / 2) (-1) (1 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      fun y hy ↦ ⟨?_, ?_⟩
  · rw [← ofReal_half]; refine galaga_costDist_ge_of fun _ habs ↦ by
      rw [vec2_0, vec2_1, abs_le] at habs; rw [vec2_1]
      rcases galagaPassage_cone_obst hy with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith
  · intro heq; obtain ⟨_, habs, hle⟩ :=
      galaga_cone_le_of_costDist_eq (by norm_num) (heq.trans ofReal_half.symm)
    rw [vec2_0, vec2_1, abs_le] at habs; rw [vec2_1] at hle
    rcases galagaPassage_cone_obst hy with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;>
      first | linarith | exact eq_vec2 (by linarith) (by linarith)

/-- In the Corner Passage configuration, `clr((-1/2, -1)) = 1/2`. -/
theorem galagaPassage_clearance_x : clearance galagaF galagaPassageObst
    galagaPsi (!₂[-1 / 2, -1]) = 1 / 2 := galagaPassage_x_clr_wit.1

/-- In the Corner Passage configuration, `wit((-1/2, -1)) = {(-1, -1/2)}`. -/
theorem galagaPassage_witnessSet_x : witnessSet galagaF galagaPassageObst
    galagaPsi (!₂[-1 / 2, -1]) = {!₂[-1, -1 / 2]} := galagaPassage_x_clr_wit.2

private lemma galagaPassage_Ioc_lower {b : ℝ} (hb : b ∈ Set.Ioc (-1 / 2 : ℝ) 0) (y : E2)
    (hy : y ∈ galagaPassageObst) :
    (5 / 2 : ℝ≥0∞) ≤ costDist galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, b]) y ∧
      (b = 0 → costDist galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, b]) y = 5 / 2 →
        y = !₂[2, 5 / 2]) := ⟨by
  rw [← ofReal_five_halves]; refine galaga_costDist_ge_of fun _ habs ↦ by
    rw [vec2_0, vec2_1, abs_le] at habs; rw [vec2_1]
    rcases galagaPassage_cone_obst hy with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith [hb.1],
  fun hb0 heq ↦ by
    subst hb0; obtain ⟨_, habs, hle⟩ :=
      galaga_cone_le_of_costDist_eq (by norm_num) (heq.trans ofReal_five_halves.symm)
    rw [vec2_0, vec2_1, abs_le] at habs; rw [vec2_1] at hle
    rcases galagaPassage_cone_obst hy with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;>
      first | linarith | exact eq_vec2 (by linarith) (by linarith)⟩

private lemma galagaPassage_z_clr_wit :
    clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, 0]) = 5 / 2 ∧
      witnessSet galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, 0]) = {!₂[2, 5 / 2]} :=
  galagaPassage_clr_and_wit (by simp) (mem_closure_galagaPassageFree (Or.inr
    ⟨⟨by rw [vec2_0]; norm_num, by rw [vec2_0]⟩, by rw [vec2_1]; norm_num⟩))
    (ofReal_five_halves ▸ galaga_costDist_seg galagaPassageObst (-1 / 2) 0 2 (5 / 2) 1 (5 / 2)
      ⟨by norm_num, le_rfl⟩ (by norm_num) (by norm_num) (by norm_num) fun t ht ↦
        freeSpace_galagaPassageObst ▸ mem_closure_galagaPassageFree (Or.inr
          ⟨⟨by rw [vec2_0]; linarith [ht.1], by rw [vec2_0]; linarith [ht.2]⟩,
            by rw [vec2_1]; linarith [ht.1]⟩))
    fun y hy ↦ let h := galagaPassage_Ioc_lower ⟨by norm_num, le_rfl⟩ y hy; ⟨h.1, h.2 rfl⟩

/-- In the Corner Passage configuration, `clr((-1/2, 0)) = 5/2`. -/
theorem galagaPassage_clearance_z : clearance galagaF galagaPassageObst
    galagaPsi (!₂[-1 / 2, 0]) = 5 / 2 := galagaPassage_z_clr_wit.1

/-- In the Corner Passage configuration, `wit((-1/2, 0)) = {(2, 5/2)}`. -/
theorem galagaPassage_witnessSet_z : witnessSet galagaF galagaPassageObst
    galagaPsi (!₂[-1 / 2, 0]) = {!₂[2, 5 / 2]} := galagaPassage_z_clr_wit.2

/-- `eqn:NotLipschitz` in Corner Passage: `d_c(x, z) < clr(z) - clr(x)`. -/
theorem galagaPassage_notLipschitz : costDist galagaF galagaPassageObst galagaPsi
    (!₂[-1 / 2, -1]) (!₂[-1 / 2, 0]) < clearance galagaF galagaPassageObst galagaPsi
      (!₂[-1 / 2, 0]) - clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1]) := by
  rw [galagaPassage_costDist_xz, galagaPassage_clearance_z, galagaPassage_clearance_x,
    ← ofReal_five_halves, ← ofReal_half, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num

/-- Jump discontinuity of `t ↦ clr(!₂[-1/2, -1 + t])` at `t = 1/2` in Corner Passage. -/
theorem galagaPassage_notContinuousAt_half : ¬ ContinuousAt
    (fun t : ℝ ↦ clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1 + t])) (1 / 2) := by
  have hval : clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1 + 1 / 2]) ≤ 1 / 2 := by
    rw [clearance_def]; exact (iInf_le _ ⟨!₂[-1, 0], by simp⟩).trans
      ((galagaPassage_seg_lo (-1 / 2) (-1 + 1 / 2) (-1) 0 (-1) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).trans ofReal_half).le
  intro hcont
  have hev1 : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ),
      clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1 + t]) < 5 / 2 :=
    mem_nhdsWithin_of_mem_nhds (hcont.tendsto (Iio_mem_nhds
      (hval.trans_lt (by rw [← ofReal_half, ← ofReal_five_halves]; norm_num))))
  have hev2 : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ),
      (5 / 2 : ℝ≥0∞) ≤ clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1 + t]) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)) fun t ht ↦ by
      rw [clearance_def]; exact le_iInf fun ⟨y, hy⟩ ↦
        (galagaPassage_Ioc_lower ⟨by linarith [ht.1], by linarith [ht.2]⟩ y hy).1
  obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists; exact (not_le.mpr ht1) ht2

/-- Free space for Slanted Wall (`ex:GalagaIntro`):
`(-1, ∞) × (-∞, 0] ∪ {(x₁, x₂) | x₂ > -2x₁ - 2 ∧ x₂ > 0}`. -/
def galagaSlopedFree : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (-1 < p 0 ∧ p 1 ≤ 0) ∨ (-2 * p 0 - 2 < p 1 ∧ 0 < p 1)}
theorem galagaSlopedFree_def : galagaSlopedFree = {p : EuclideanSpace ℝ (Fin 2) |
    (-1 < p 0 ∧ p 1 ≤ 0) ∨ (-2 * p 0 - 2 < p 1 ∧ 0 < p 1)} := (rfl)
@[simp] theorem mem_galagaSlopedFree_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ galagaSlopedFree ↔ (-1 < p 0 ∧ p 1 ≤ 0) ∨ (-2 * p 0 - 2 < p 1 ∧ 0 < p 1) := Iff.rfl

/-- Obstacle set for the Slanted Wall configuration (`ex:GalagaIntro`). -/
def galagaSlopedObst : Set (EuclideanSpace ℝ (Fin 2)) := galagaSlopedFreeᶜ
theorem galagaSlopedObst_def : galagaSlopedObst = galagaSlopedFreeᶜ := (rfl)
@[simp] theorem mem_galagaSlopedObst_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ galagaSlopedObst ↔ ¬ p ∈ galagaSlopedFree := Iff.rfl
@[simp] theorem freeSpace_galagaSlopedObst : freeSpace galagaSlopedObst = galagaSlopedFree :=
  freeSpace_def _ ▸ galagaSlopedObst_def ▸ compl_compl _

/-- `galagaSlopedObst` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem galagaSlopedObst_isClosed : IsClosed galagaSlopedObst := by
  rw [galagaSlopedObst_def, isClosed_compl_iff, show galagaSlopedFree =
    {p | -1 < p 0} ∪ {p | -2 * p 0 - 2 < p 1 ∧ 0 < p 1} from by
      ext p; simp only [mem_galagaSlopedFree_iff, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨(·.elim (fun h ↦ Or.inl h.1) Or.inr), (·.elim (fun h ↦ (le_or_gt (p 1) 0).elim
        (Or.inl ⟨h, ·⟩) (Or.inr ⟨by linarith, ·⟩)) Or.inr)⟩]
  exact (isOpen_lt continuous_const (p2 0).continuous).union
    ((isOpen_lt ((continuous_const.mul (p2 0).continuous).sub continuous_const)
      (p2 1).continuous).inter (isOpen_lt continuous_const (p2 1).continuous))

/-- Exact closed-form clearance on `galagaSlopedFree`:
`clr(y) = ENNReal.ofReal (max (y 0 + 1) (2 * y 0 + y 1 + 2))`. -/
theorem galagaSloped_clearance_eq {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ galagaSlopedFree) :
    clearance galagaF galagaSlopedObst galagaPsi y =
      ENNReal.ofReal (max (y 0 + 1) (2 * y 0 + y 1 + 2)) := by
  let T := max (y 0 + 1) (2 * y 0 + y 1 + 2)
  have hT_pos : 0 < T := by rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
    [exact lt_max_of_lt_left (by linarith); exact lt_max_of_lt_right (by linarith)]
  refine le_antisymm ?_ ?_
  · let π : ℝ → E2 := fun t ↦ y + t • !₂[-1, 1]
    have hco (t : ℝ) : π t 0 = y 0 - t ∧ π t 1 = y 1 + t := ⟨by dsimp [π]; ring, by dsimp [π]; ring⟩
    have hπ_free : ∀ t ∈ Set.Ico 0 T, π t ∈ galagaSlopedFree := fun t ht ↦ by
      rw [mem_galagaSlopedFree_iff, (hco t).1, (hco t).2]
      rcases le_or_gt (y 1 + t) 0 with h | h <;> rcases lt_max_iff.mp ht.2 with _ | _ <;>
        first | exact Or.inl ⟨by linarith, h⟩ | exact Or.inr ⟨by linarith, h⟩
    have hw_obst : π T ∈ galagaSlopedObst := fun h ↦ by
      rw [mem_galagaSlopedFree_iff, (hco T).1, (hco T).2] at h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [le_max_left (y 0 + 1) (2 * y 0 + y 1 + 2),
          le_max_right (y 0 + 1) (2 * y 0 + y 1 + 2)]
    have hadm : ∀ t ∈ Set.Icc 0 T, π t ∈ closure (freeSpace galagaSlopedObst) := fun t ht ↦
      freeSpace_galagaSlopedObst ▸ (eq_or_lt_of_le ht.2).elim (fun h ↦ h ▸
        mem_closure_of_tendsto tendsto_add_smul (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT_pos)
          fun s hs ↦ hπ_free s ⟨hs.1.le, hs.2⟩))
        fun ht_lt ↦ subset_closure (hπ_free t ⟨ht.1, ht_lt⟩)
    rw [clearance_def]; exact (iInf_le _ ⟨_, hw_obst⟩).trans (galaga_costDist_affine_eq
      galagaSlopedObst y (π T) (u₀ := -1) (T := T) ⟨le_rfl, by norm_num⟩ hT_pos.le rfl hadm).le
  · rw [clearance_def]; refine le_iInf fun ⟨w, hw⟩ ↦ galaga_costDist_ge_of fun _ habs ↦ ?_
    have hw0 : w 0 ≤ -1 := not_lt.mp fun h ↦ (le_or_gt (w 1) 0).elim
      (fun h1 ↦ hw (Or.inl ⟨h, h1⟩)) (fun h1 ↦ hw (Or.inr ⟨by linarith, h1⟩))
    have hw1 : w 1 ≤ -2 * w 0 - 2 := (le_or_gt (w 1) 0).elim (fun _ ↦ by linarith) fun h1 ↦
      not_lt.mp fun h ↦ hw (Or.inr ⟨h, h1⟩)
    exact max_le (by linarith [neg_le_abs (w 0 - y 0)]) (by linarith [neg_le_abs (w 0 - y 0)])

/-- Continuity of `clr` on all of `galagaSlopedFree` in the Slanted Wall configuration. -/
theorem galagaSloped_continuousOn_clearance :
    ContinuousOn (clearance galagaF galagaSlopedObst galagaPsi) galagaSlopedFree :=
  (ENNReal.continuous_ofReal.comp (((p2 0).continuous.add continuous_const).max
    (((continuous_const.mul (p2 0).continuous).add (p2 1).continuous).add
      continuous_const))).continuousOn.congr fun _ hy ↦ galagaSloped_clearance_eq hy

/-- In the Slanted Wall configuration, `d_c((-1/2, -1), (1/2, 2)) = 3`. -/
theorem galagaSloped_costDist_xz' : costDist galagaF galagaSlopedObst
    galagaPsi (!₂[-1 / 2, -1]) (!₂[1 / 2, 2]) = 3 := by
  simpa using galaga_costDist_seg galagaSlopedObst (-1 / 2) (-1) (1 / 2) 2 (1 / 3) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun t ht ↦
      freeSpace_galagaSlopedObst ▸ subset_closure ((le_or_gt (-1 + t) 0).elim
        (fun hle ↦ Or.inl ⟨by rw [vec2_0]; linarith [ht.1], by rw [vec2_1]; exact hle⟩)
        fun hgt ↦ Or.inr ⟨by rw [vec2_0, vec2_1]; linarith [ht.1], by rw [vec2_1]; exact hgt⟩)

/-- In the Slanted Wall configuration, `clr((-1/2, -1)) = 1/2`. -/
theorem galagaSloped_clearance_x : clearance galagaF galagaSlopedObst
    galagaPsi (!₂[-1 / 2, -1]) = 1 / 2 := by
  rw [galagaSloped_clearance_eq (by rw [mem_galagaSlopedFree_iff, vec2_0, vec2_1]; norm_num),
    vec2_0, vec2_1]; norm_num [ofReal_half]

/-- In the Slanted Wall configuration at `z' = (1/2, 2)`, `clr((1/2, 2)) = 5`. -/
theorem galagaSloped_clearance_z' : clearance galagaF galagaSlopedObst
    galagaPsi (!₂[1 / 2, 2]) = 5 := by
  rw [galagaSloped_clearance_eq (by rw [mem_galagaSlopedFree_iff, vec2_0, vec2_1]; norm_num),
    vec2_0, vec2_1]; norm_num

/-- `eqn:NotLipschitz` in Slanted Wall at `x = (-1/2, -1)` and `z' = (1/2, 2)`. -/
theorem galagaSloped_notLipschitz : costDist galagaF galagaSlopedObst galagaPsi
    (!₂[-1 / 2, -1]) (!₂[1 / 2, 2]) < clearance galagaF galagaSlopedObst galagaPsi (!₂[1 / 2, 2]) -
      clearance galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, -1]) := by
  rw [galagaSloped_costDist_xz', galagaSloped_clearance_z', galagaSloped_clearance_x,
    ← ENNReal.ofReal_ofNat (n := 5), ← ofReal_half, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_ofNat (n := 3), ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num

end GalagaExamples

end Papers.arxiv_2208_07488
