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

import PaperLib.Analysis.ODE.TonelliSemicontinuity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Topology.Frontier

/-!
# Consequences of Positive Minimal Hamiltonian for `arXiv:2208.07488`

Formalizes Section 3 (`sec:PosHam`, L440–719) and `uniformPenetration_ball` (`thm:EnvGenThm`),
with Erratum 4 (`prop:DirectPropagation`: sharp `-c * h_F / r★` for `c ∈ (0, 1)`, in particular
`-h_F / (2 * r★)`) and Erratum 5 (`thm:PersistentBddry`).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

/-! ## 1. Positive Hamiltonian Neighborhood (`prop:HPosNhood`) -/

private lemma target_sub_norm_and_ham_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → Set E} (hF : StandingHypotheses F) {x ξ : E}
    (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ‖xStar - x‖ = rStar ∧ 0 < minimalHamiltonian F x (xStar - x) := by
  intro xStar; have hξ := norm_pos_iff.mpr (ne_zero_of_minimalHamiltonian_pos hF.marchaud hpos)
  rw [show xStar - x = (rStar / ‖ξ‖) • ξ by simp [xStar], norm_smul, Real.norm_of_nonneg
    (div_pos hr hξ).le, div_mul_cancel₀ _ hξ.ne', minimalHamiltonian_smul_right hF.marchaud
    (div_pos hr hξ)]
  exact ⟨rfl, mul_pos (div_pos hr hξ) hpos⟩

/-- Generalization of `prop:HPosNhood`: for every `c ∈ Set.Ioo 0 1`,
`c * minimalHamiltonian F x (xStar - x) < minimalHamiltonian F y (xStar - y)` on
`Metric.closedBall x R` for some `R ∈ Set.Ioo 0 rStar`. -/
theorem minimalHamiltonian_pos_nhd_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {x ξ : E}
    (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ∃ R ∈ Set.Ioo (0 : ℝ) rStar, ∀ y ∈ Metric.closedBall x R,
      c * minimalHamiltonian F x (xStar - x) < minimalHamiltonian F y (xStar - y) := by
  intro xStar; obtain ⟨hxStar_norm, hham_pos⟩ := target_sub_norm_and_ham_pos hF hpos hr
  have hxK : x ∈ closedBall x (2 * rStar) := mem_closedBall_self (by positivity)
  have hKc := isCompact_closedBall x (2 * rStar)
  obtain ⟨M, _, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact hKc
  obtain ⟨k, hk, hLip⟩ := hF.exists_lip_bound hKc
  let denom := M + 3 * rStar * k; have hdenom : 0 < denom := by positivity
  let h₀ := minimalHamiltonian F x (xStar - x)
  have h1c : 0 < 1 - c := sub_pos.mpr hc.2
  let R := min (rStar / 2) ((1 - c) * h₀ / (2 * denom))
  refine ⟨R, ⟨lt_min (half_pos hr) (div_pos (mul_pos h1c hham_pos) (by positivity)),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩, fun y hy ↦ ?_⟩
  have hyx_le : ‖x - y‖ ≤ R := by simpa [mem_closedBall, dist_comm, dist_eq_norm] using hy
  have hy_star_le : ‖xStar - y‖ ≤ 3 * rStar := by
    have := norm_add_le (xStar - x) (x - y)
    rw [sub_add_sub_cancel, hxStar_norm] at this; linarith [show R ≤ rStar / 2 from min_le_left _ _]
  have hc_gt : c * h₀ < h₀ - R * denom := by
    have hR_le : R ≤ (1 - c) * h₀ / (2 * denom) := min_le_right _ _
    have hRd : R * denom ≤ (1 - c) * h₀ / 2 :=
      (mul_le_mul_of_nonneg_right hR_le hdenom.le).trans_eq (by field_simp [hdenom.ne'])
    linarith [mul_pos h1c hham_pos]
  refine lt_of_lt_of_le hc_gt ((le_minimalHamiltonian_iff hF.marchaud).mpr fun w hw ↦ ?_)
  obtain ⟨v, hv, hvw⟩ := hLip y (closedBall_subset_closedBall
    (by linarith [show R ≤ rStar / 2 from min_le_left _ _]) hy) x hxK w hw
  have h1 : ⟪w, xStar - y⟫_ℝ = ⟪v, xStar - x⟫_ℝ + ⟪v, x - y⟫_ℝ + ⟪w - v, xStar - y⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel, ← inner_add_left, add_sub_cancel]
  rw [norm_sub_rev y x] at hvw; dsimp only [denom, h₀] at *
  nlinarith [(abs_le.mp (abs_real_inner_le_norm v (x - y))).1, hM x hxK v hv, hvw, hy_star_le,
    (abs_le.mp (abs_real_inner_le_norm (w - v) (xStar - y))).1,
    minimalHamiltonian_le_inner hF.marchaud (xStar - x) hv, norm_nonneg (x - y),
    norm_nonneg (xStar - y), norm_nonneg (w - v)]

/-- `prop:HPosNhood`: `minimalHamiltonian F y (xStar - y)` stays above
`(1 / 2) * minimalHamiltonian F x (xStar - x)` on `Metric.closedBall x R` for some
`R ∈ Set.Ioo 0 rStar`. -/
theorem minimalHamiltonian_pos_nhd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {x ξ : E}
    (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ∃ R ∈ Set.Ioo (0 : ℝ) rStar, ∀ y ∈ Metric.closedBall x R,
      (1 / 2 : ℝ) * minimalHamiltonian F x (xStar - x) < minimalHamiltonian F y (xStar - y) :=
  minimalHamiltonian_pos_nhd_of_lt_one hF hpos hr ⟨by norm_num, by norm_num⟩

/-! ## 2. Direct Propagation and Unconstrained Trajectory Existence (`prop:DirectPropagation`) -/

private lemma exists_first_exit_norm_eq {E : Type*} [NormedAddCommGroup E]
    {π : ℝ → E} {x : E} {T r : ℝ} (hr : 0 < r) (hπ0 : π 0 = x)
    (hcont : ContinuousOn π (Set.Icc 0 T)) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T)
    (ht₁_ge : r ≤ ‖π t₁ - x‖) :
    ∃ s₀ ∈ Set.Ioc 0 T, ‖π s₀ - x‖ = r ∧ ∀ s ∈ Set.Icc 0 s₀, π s ∈ Metric.closedBall x r := by
  have hcf : ContinuousOn (fun s ↦ ‖π s - x‖) (Icc 0 t₁) :=
    ((hcont.mono (Icc_subset_Icc_right ht₁.2)).sub continuousOn_const).norm
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc ht₁.1 hcf ⟨by simp [hπ0, hr.le], ht₁_ge⟩
  let S := {s ∈ Icc 0 t₁ | ‖π s - x‖ = r}; have hSb : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  have hs₀ : sInf S ∈ S := (hcf.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨s₁, hs₁, hs₁_eq⟩ hSb
  refine ⟨sInf S, ⟨lt_of_le_of_ne hs₀.1.1 fun h0 ↦ by
    have := hs₀.2; simp [← h0, hπ0] at this; linarith, hs₀.1.2.trans ht₁.2⟩, hs₀.2, fun s hs ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt
  obtain ⟨s', hs', hs'_eq⟩ := intermediate_value_Icc hs.1
    (hcf.mono (Icc_subset_Icc_right (hs.2.trans hs₀.1.2))) ⟨by simp [hπ0, hr.le], hgt.le⟩
  exact (not_lt.mpr (csInf_le hSb ⟨⟨hs'.1, hs'.2.trans (hs.2.trans hs₀.1.2)⟩, hs'_eq⟩))
    (hs'.2.trans_lt (lt_of_le_of_ne hs.2 fun heq ↦ by linarith [heq ▸ hs₀.2]))

private lemma norm_sub_le_mul_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {K : Set E} {M : ℝ} (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M)
    {x y : E} {T : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ K) : ‖y - x‖ ≤ M * T := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol; have h1 := hrep T ⟨hπ.nonneg, le_rfl⟩
  rw [hπ.start_eq, hπ.end_eq] at h1; rw [show y - x = ∫ u in (0 : ℝ)..T, v u by rw [h1]; abel]
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    (intervalIntegral.norm_integral_le_integral_norm hπ.nonneg).trans
      (intervalIntegral.integral_mono_ae_restrict hπ.nonneg hv.norm intervalIntegrable_const
        (hae.mp (ae_restrict_mem measurableSet_Icc |>.mono fun u huI hu ↦ hM _ (hmem u huI) _ hu)))

private lemma traj_mem_ball_of_le_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {x y : E} {R₀ M T : ℝ} (hR₀ : 0 < R₀) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Metric.closedBall x R₀, ∀ v ∈ F z, ‖v‖ ≤ M)
    {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π) {t₀ : ℝ} (ht₀ : M * t₀ < R₀ / 2) :
    ∀ t ∈ Set.Icc 0 (min T t₀), π t ∈ Metric.ball x (R₀ / 2) := fun t ht ↦ by_contra fun hnot ↦ by
  rw [mem_ball, dist_eq_norm, not_lt] at hnot
  obtain ⟨s₀, hs₀, _, hball⟩ := exists_first_exit_norm_eq (half_pos hR₀) hπ.start_eq
    (hπ.continuousOn.mono (Icc_subset_Icc_right (min_le_left _ _))) ht hnot
  have := norm_sub_le_mul_of_mem hM (hπ.mono_right hs₀.1.le (hs₀.2.trans (min_le_left _ _)))
    fun u hu ↦ closedBall_subset_closedBall (by linarith) (hball u hu)
  nlinarith [mul_le_mul_of_nonneg_left (hs₀.2.trans (min_le_right _ _)) hM0]

private lemma sq_norm_sub_deriv_and_integral_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {xStar : E} {S : Set E} {h₀ : ℝ}
    (hnhd : ∀ z ∈ S, h₀ ≤ minimalHamiltonian F z (xStar - z))
    {x y : E} {T t₁ : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π)
    (ht₁0 : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hmem : ∀ s ∈ Set.Icc 0 t₁, π s ∈ S) :
    ‖xStar - π t₁‖ ^ 2 - ‖xStar - x‖ ^ 2 ≤ -2 * h₀ * t₁ ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t₁)),
        HasDerivAt (fun u ↦ ‖xStar - π u‖ ^ 2) (deriv (fun u ↦ ‖xStar - π u‖ ^ 2) s) s ∧
        deriv (fun u ↦ ‖xStar - π u‖ ^ 2) s ≤ -2 * h₀ := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁T
  have hsub_u : uIcc 0 t₁ ⊆ uIcc 0 T := by rwa [uIcc_of_le ht₁0, uIcc_of_le hπ.nonneg]
  obtain ⟨⟨w, hw_int, hrep_sq⟩, _⟩ := ODE.norm_sq_sub_eq_intervalIntegral ht₁0
    (hv.mono_set hsub_u).neg (γ := fun s ↦ xStar - π s) fun s hs ↦ by
      have h1 := hrep s (hsub hs); change xStar - π s = xStar - π 0 + ∫ u in (0 : ℝ)..s, -v u
      rw [intervalIntegral.integral_neg, h1]; abel
  have hae_d : ∀ᵐ s ∂(volume.restrict (Icc 0 t₁)),
      HasDerivAt (fun u ↦ ‖xStar - π u‖ ^ 2) (2 * ⟪xStar - π s, -v s⟫_ℝ) s ∧
      2 * ⟪xStar - π s, -v s⟫_ℝ ≤ -2 * h₀ := by
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₁0 (hv.mono_set hsub_u)
      (γ := π) fun s hs ↦ hrep s (hsub hs), ae_restrict_of_ae_restrict_of_subset hsub hae,
      ae_restrict_mem measurableSet_Icc] with s hds hvs hsI
    have := (hnhd (π s) (hmem s hsI)).trans (minimalHamiltonian_le_inner hF.marchaud _ hvs)
    rw [real_inner_comm] at this
    exact ⟨by simpa using ((hasDerivAt_const s xStar).sub hds).norm_sq,
      by rw [inner_neg_right]; linarith⟩
  have hrep2 : ∀ s ∈ Icc 0 t₁, ‖xStar - π s‖ ^ 2 = ‖xStar - π 0‖ ^ 2 + ∫ u in (0 : ℝ)..s, 2 * w u :=
    fun s hs ↦ by have := hrep_sq s hs; rw [intervalIntegral.integral_const_mul] at *; linarith
  have hmono := intervalIntegral.integral_mono_ae_restrict ht₁0 (hw_int.const_mul 2)
    (intervalIntegrable_const (c := -2 * h₀)) (by
      filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht₁0 (hw_int.const_mul 2) hrep2,
        hae_d] with s hdw2 ⟨hd2, _⟩; rwa [hdw2.unique hd2])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have := hrep2 t₁ ⟨ht₁0, le_rfl⟩; rw [hπ.start_eq] at this
  exact ⟨by linarith, hae_d.mono fun s hs ↦ ⟨hs.1.deriv ▸ hs.1, hs.1.deriv ▸ hs.2⟩⟩

private lemma directPropagation_ball_setup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {x ξ : E} (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ∃ R ∈ Set.Ioo (0 : ℝ) rStar, ∃ tStar > (0 : ℝ),
      (∀ y ∈ Metric.closedBall x R,
        (1 / 2 : ℝ) * minimalHamiltonian F x (xStar - x) ≤ minimalHamiltonian F y (xStar - y)) ∧
      ∀ {T : ℝ} {y : E} {π : ℝ → E}, IsUnconstrainedTraj F x y T π →
        ∀ t ∈ Set.Icc 0 (min T tStar), π t ∈ Metric.ball x R := by
  intro xStar; obtain ⟨R, hR, hnhd⟩ := minimalHamiltonian_pos_nhd hF hpos hr
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall x R)
  have hMt : M * (R / (2 * (M + 1))) < R / 2 := (mul_lt_mul_of_pos_right (lt_add_one M)
    (div_pos hR.1 (by positivity))).trans_eq (by field_simp [(by positivity : (0 : ℝ) < M + 1).ne'])
  exact ⟨R, hR, R / (2 * (M + 1)), div_pos hR.1 (by positivity), fun y hy ↦ (hnhd y hy).le,
    fun {T y π} hπ t ht ↦ ball_subset_ball (by linarith [hR.1])
      (traj_mem_ball_of_le_time hR.1 hM0 hM hπ hMt t ht)⟩

/-- `prop:DirectPropagation` (squared-norm form, `eqn:PenetrationRate`). -/
theorem directPropagation_deriv_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {x ξ : E}
    (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ∃ R ∈ Set.Ioo (0 : ℝ) rStar, ∃ tStar > (0 : ℝ),
      ∀ {T : ℝ} {y : E} {π : ℝ → E}, IsUnconstrainedTraj F x y T π →
        (∀ t ∈ Set.Icc 0 (min T tStar), π t ∈ Metric.ball x R) ∧
        ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (min T tStar))),
          HasDerivAt (fun u ↦ ‖xStar - π u‖ ^ 2) (deriv (fun u ↦ ‖xStar - π u‖ ^ 2) s) s ∧
          deriv (fun u ↦ ‖xStar - π u‖ ^ 2) s ≤ -minimalHamiltonian F x (xStar - x) := by
  intro xStar; obtain ⟨R, hR, tStar, htStar, hnhd, hball⟩ := directPropagation_ball_setup hF hpos hr
  refine ⟨R, hR, tStar, htStar, fun {T y π} hπ ↦ ⟨hball hπ, ?_⟩⟩
  obtain ⟨_, hae⟩ := sq_norm_sub_deriv_and_integral_of_mem hF hnhd hπ (le_min hπ.nonneg htStar.le)
    (min_le_left _ _) fun s hs ↦ ball_subset_closedBall (hball hπ s hs)
  convert hae using 4; ring

/-- Generalization of `prop:DirectPropagation` (norm form): for every `c ∈ Set.Ioo 0 1`,
there exist `R ∈ Set.Ioo 0 rStar` and `tStar > 0` so that along every unconstrained trajectory
from `x`, `deriv (‖xStar - π ·‖) s ≤ -c * minimalHamiltonian F x (xStar - x) / rStar` a.e. on
`[0, min T tStar]`. -/
theorem directPropagation_deriv_norm_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {x ξ : E} (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) {c : ℝ}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ∃ R ∈ Set.Ioo (0 : ℝ) rStar, ∃ tStar > (0 : ℝ), ∀ {T y π},
      IsUnconstrainedTraj F x y T π → (∀ t ∈ Set.Icc 0 (min T tStar), π t ∈ Metric.ball x R) ∧
        ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (min T tStar))),
          HasDerivAt (fun u ↦ ‖xStar - π u‖) (deriv (fun u ↦ ‖xStar - π u‖) s) s ∧
          deriv (fun u ↦ ‖xStar - π u‖) s ≤
            -c * minimalHamiltonian F x (xStar - x) / rStar := by
  intro xStar; obtain ⟨hxStar_norm, hham_pos⟩ := target_sub_norm_and_ham_pos hF hpos hr
  have hc1 : (1 + c) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨R₁, hR₁, hnhd₁⟩ := minimalHamiltonian_pos_nhd_of_lt_one hF hpos hr hc1
  let R := min R₁ (((1 - c) / 2) * rStar)
  have hRpos : 0 < R := lt_min hR₁.1 (mul_pos (div_pos (sub_pos.mpr hc.2) two_pos) hr)
  have hRlt : R < rStar := (min_le_left _ _).trans_lt hR₁.2
  have hRle : R ≤ ((1 - c) / 2) * rStar := min_le_right _ _
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall x R)
  let tStar := R / (2 * (M + 1)); have htStar : 0 < tStar := div_pos hRpos (by positivity)
  have hMt : M * tStar < R / 2 := (mul_lt_mul_of_pos_right (lt_add_one M)
    (div_pos hRpos (by positivity))).trans_eq
    (by field_simp [(by positivity : (0 : ℝ) < M + 1).ne'])
  refine ⟨R, ⟨hRpos, hRlt⟩, tStar, htStar, fun {T y π} hπ ↦ ?_⟩
  have hball : ∀ t ∈ Set.Icc 0 (min T tStar), π t ∈ Metric.ball x R := fun t ht ↦
    ball_subset_ball (by linarith) (traj_mem_ball_of_le_time hRpos hM0 hM hπ hMt t ht)
  refine ⟨hball, ?_⟩
  obtain ⟨_, hae⟩ := sq_norm_sub_deriv_and_integral_of_mem hF
    (fun z hz ↦ (hnhd₁ z (closedBall_subset_closedBall (min_le_left _ _) hz)).le)
    hπ (le_min hπ.nonneg htStar.le) (min_le_left _ _) fun s hs ↦ ball_subset_closedBall (hball s hs)
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s ⟨hds, hle⟩ hsI
  have hs_ball : ‖π s - x‖ < R := by simpa [mem_ball, dist_eq_norm] using hball s hsI
  have h1 := norm_add_le (xStar - π s) (π s - x); have h2 := norm_add_le (xStar - x) (x - π s)
  rw [sub_add_sub_cancel, hxStar_norm] at h1 h2; rw [norm_sub_rev x (π s)] at h2
  have hnorm_pos : 0 < ‖xStar - π s‖ := by linarith [hRlt]
  have hnorm_le : ‖xStar - π s‖ ≤ ((3 - c) / 2) * rStar := by linarith
  have hsqrt := hds.sqrt (pow_ne_zero 2 hnorm_pos.ne')
  rw [show (fun u ↦ Real.sqrt (‖xStar - π u‖ ^ 2)) = fun u ↦ ‖xStar - π u‖ from
      funext fun u ↦ Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnorm_pos.le] at hsqrt
  refine ⟨hsqrt.deriv ▸ hsqrt, ?_⟩; rw [hsqrt.deriv]
  have h1c_pos : 0 ≤ (1 + c) / 2 * minimalHamiltonian F x (xStar - x) := by
    have : 0 < (1 + c) / 2 := by linarith [hc.1]
    positivity
  have hstep1 : deriv (fun u ↦ ‖xStar - π u‖ ^ 2) s / (2 * ‖xStar - π s‖) ≤
      -((1 + c) / 2 * minimalHamiltonian F x (xStar - x)) / ‖xStar - π s‖ := by
    have hdiv := div_le_div_of_nonneg_right hle (by positivity : 0 ≤ 2 * ‖xStar - π s‖)
    have heq : (-2 * ((1 + c) / 2 * minimalHamiltonian F x (xStar - x))) / (2 * ‖xStar - π s‖) =
        -((1 + c) / 2 * minimalHamiltonian F x (xStar - x)) / ‖xStar - π s‖ := by
      field_simp [hnorm_pos.ne']
    exact hdiv.trans_eq heq
  have h3c : 0 < (3 - c) / 2 := by linarith [hc.2]
  have hstep2 : -((1 + c) / 2 * minimalHamiltonian F x (xStar - x)) / ‖xStar - π s‖ ≤
      -((1 + c) / 2 * minimalHamiltonian F x (xStar - x)) / (((3 - c) / 2) * rStar) := by
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left h1c_pos hnorm_pos hnorm_le)
  have hstep3 : -((1 + c) / 2 * minimalHamiltonian F x (xStar - x)) / (((3 - c) / 2) * rStar) ≤
      -c * minimalHamiltonian F x (xStar - x) / rStar := by
    rw [neg_div, neg_mul, neg_div, neg_le_neg_iff, div_le_div_iff₀ hr (by positivity)]
    have hsq : c * ((3 - c) / 2) ≤ (1 + c) / 2 := by nlinarith [sq_nonneg (1 - c)]
    have hpos_hr : 0 ≤ minimalHamiltonian F x (xStar - x) * rStar := (mul_pos hham_pos hr).le
    simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hsq hpos_hr
  exact hstep1.trans (hstep2.trans hstep3)

/-- `prop:DirectPropagation` (norm form, Erratum 4 repair `-minimalHamiltonian / (2 * rStar)`). -/
theorem directPropagation_deriv_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {x ξ : E}
    (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ∃ R ∈ Set.Ioo (0 : ℝ) rStar, ∃ tStar > (0 : ℝ),
      ∀ {T : ℝ} {y : E} {π : ℝ → E}, IsUnconstrainedTraj F x y T π →
        (∀ t ∈ Set.Icc 0 (min T tStar), π t ∈ Metric.ball x R) ∧
        ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (min T tStar))),
          HasDerivAt (fun u ↦ ‖xStar - π u‖) (deriv (fun u ↦ ‖xStar - π u‖) s) s ∧
          deriv (fun u ↦ ‖xStar - π u‖) s ≤
            -minimalHamiltonian F x (xStar - x) / (2 * rStar) := by
  have h := directPropagation_deriv_norm_of_lt_one hF hpos hr (c := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

/-- Standing hypotheses `(SH1)`–`(SH3)` are preserved under velocity negation `z ↦ -F z`. -/
theorem StandingHypotheses.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) : StandingHypotheses (fun z ↦ -F z) :=
  ⟨ODE.isMarchaudMap_neg hF.marchaud, let ⟨γ, c, hγ, hc, hlin⟩ := hF.linearGrowth
    ⟨γ, c, hγ, hc, fun z v hv ↦ by rw [← norm_neg]; exact hlin z (-v) (mem_neg.mp hv)⟩,
    fun K hK ↦ let ⟨k, hk, hsub⟩ := hF.locLipschitz K hK; ⟨k, hk, fun x hx y hy v hv ↦ by
      obtain ⟨w, hw, _, ⟨u, hu, rfl⟩, hadd⟩ := mem_add.mp (hsub x hx y hy (mem_neg.mp hv))
      exact mem_add.mpr ⟨-w, mem_neg.mpr (by simpa using hw), (k * ‖x - y‖) • (-u),
        smul_mem_smul_set (by simpa [mem_closedBall, dist_zero_right] using hu),
        by rw [show v = -(w + (k * ‖x - y‖) • u) by rw [hadd, neg_neg], smul_neg]; abel⟩⟩⟩

/-- Existence of an unconstrained trajectory starting at `x` on `[0, T]` (`T ≥ 0`). -/
theorem exists_unconstrainedTraj_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Set E} (hF : StandingHypotheses F) (x : E) {T : ℝ}
    (hT : 0 ≤ T) : ∃ y π, IsUnconstrainedTraj F x y T π := by
  rcases hT.eq_or_lt with rfl | hT_pos; · exact ⟨x, fun _ ↦ x, isUnconstrainedTraj_refl F x⟩
  obtain ⟨γ, c, hγ, hc, hlin⟩ := hF.linearGrowth
  let Rmax := (‖x‖ + c / γ) * Real.exp (γ * T) + 1; have hRmax : 0 < Rmax := by positivity
  let proj : E → E := fun z ↦ (Rmax / max ‖z‖ Rmax) • z
  have hden : ∀ z : E, 0 < max ‖z‖ Rmax := fun z ↦ lt_of_lt_of_le hRmax (le_max_right _ _)
  have hproj_norm : ∀ z : E, ‖proj z‖ ≤ Rmax ∧ ‖proj z‖ ≤ ‖z‖ := fun z ↦ by
    dsimp only [proj]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hRmax.le (hden z).le)]
    exact ⟨(div_mul_eq_mul_div Rmax (max ‖z‖ Rmax) ‖z‖ ▸ div_le_iff₀ (hden z)).mpr
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hRmax.le),
      mul_le_of_le_one_left (norm_nonneg z) (div_le_one_of_le₀ (le_max_right _ _) (hden z).le)⟩
  have hbd : ∀ z w, w ∈ F (proj z) → ‖w‖ ≤ γ * Rmax + c := fun z w hw ↦
    (hlin (proj z) w hw).trans (by nlinarith [(hproj_norm z).1])
  have hK_march : ODE.IsMarchaudMap (fun z ↦ F (proj z)) := ⟨fun z ↦ hF.marchaud.nonempty _,
    fun z ↦ hF.marchaud.convex _, ODE.hasClosedGraphSetValued_iff.mpr
      (hF.marchaud.hasClosedGraph.preimage ((((continuous_const.div (continuous_norm.max
        continuous_const) fun z ↦ (hden z).ne').smul continuous_id).comp
        continuous_fst).prodMk continuous_snd)),
    fun _ ↦ ⟨univ, univ_mem, γ * Rmax + c, fun z _ ↦ hbd z⟩⟩
  obtain ⟨π, hπ0, hsol⟩ := ODE.exists_isNonautDiffInclusionSolOn_affine_marchaud (0 : E →L[ℝ] E)
    hK_march (by positivity) hbd hT_pos (aestronglyMeasurable_const (b := (0 : E))) le_rfl
    (Eventually.of_forall fun _ ↦ by simp) x
  have hsol_K : ODE.IsNonautDiffInclusionSolOn (fun _ z ↦ F (proj z)) 0 T π :=
    hsol.mono_field fun _ _ z _ ⟨w, hw, hy⟩ ↦ by simpa [hy] using hw
  have hgr := (IsUnconstrainedTraj.mk hT_pos.le hπ0 rfl hsol_K).norm_le_gronwall_of_linearGrowth
    hγ hc fun z v hv ↦ (hlin (proj z) v hv).trans (by nlinarith [(hproj_norm z).2])
  obtain ⟨v, hv, hrep, hae⟩ := hsol_K
  refine ⟨π T, π, IsUnconstrainedTraj.mk hT_pos.le hπ0 rfl ⟨v, hv, hrep, ?_⟩⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htI
  have hz : ‖π t‖ ≤ Rmax := (hgr t htI).trans (by dsimp only [Rmax]; linarith)
  simpa [proj, max_eq_right hz, div_self hRmax.ne'] using ht

/-- Existence of an unconstrained trajectory ending at `x` on `[0, T]` (`T ≥ 0`). -/
theorem exists_unconstrainedTraj_to_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Set E} (hF : StandingHypotheses F) (x : E) {T : ℝ}
    (hT : 0 ≤ T) : ∃ y π, IsUnconstrainedTraj F y x T π :=
  let ⟨y, σ, hσ⟩ := exists_unconstrainedTraj_of_nonneg hF.neg x hT
  ⟨y, fun t ↦ σ (T - t), IsUnconstrainedTraj.mk hT (by simp [hσ.end_eq]) (by simp [hσ.start_eq])
    ((ODE.isNonautDiffInclusionSolOn_timeReverse hT).mpr (by simpa [sub_sub_cancel] using hσ.sol))⟩

/-- Extending an existing unconstrained trajectory from `[0, T₀]` to any larger `[0, T]`. -/
theorem exists_unconstrainedTraj_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → Set E} (hF : StandingHypotheses F) {x y₀ : E}
    {T₀ T : ℝ} {π₀ : ℝ → E} (hπ₀ : IsUnconstrainedTraj F x y₀ T₀ π₀) (hT : T₀ ≤ T) :
    ∃ y π, IsUnconstrainedTraj F x y T π ∧ ∀ t ∈ Set.Icc 0 T₀, π t = π₀ t := by
  obtain ⟨y, π₁, hπ₁⟩ := exists_unconstrainedTraj_of_nonneg hF y₀ (sub_nonneg.mpr hT)
  have hcat := hπ₀.concat hπ₁; rw [add_sub_cancel] at hcat
  exact ⟨y, _, hcat, fun _ ht ↦ ite_eq_left ht.2⟩

/-! ## 3. Uniform Penetration (`lem:UnifPenetration`) -/

/-- `lem:UnifPenetration`: for every `t ∈ Set.Ioc 0 tStar` there exists `ηStar ∈ Set.Ioo 0 1`
(independent of `π`) such that `π t ∈ Metric.ball xStar (ηStar * rStar)`. -/
theorem uniformPenetration {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {x ξ : E}
    (hpos : 0 < minimalHamiltonian F x ξ) {rStar : ℝ} (hr : 0 < rStar) :
    let xStar : E := x + (rStar / ‖ξ‖) • ξ
    ∃ tStar > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tStar, ∃ ηStar ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {T : ℝ} {y : E} {π : ℝ → E}, IsUnconstrainedTraj F x y T π → t ≤ T →
        π t ∈ Metric.ball xStar (ηStar * rStar) := by
  intro xStar; obtain ⟨hxStar_norm, hham_pos⟩ := target_sub_norm_and_ham_pos hF hpos hr
  obtain ⟨R, _, tStar, htStar, hnhd, hball⟩ := directPropagation_ball_setup hF hpos hr
  refine ⟨tStar, htStar, fun t ht ↦ ?_⟩
  let u := max 0 (1 - t * minimalHamiltonian F x (xStar - x) / rStar ^ 2)
  have hu0 : 0 ≤ u := le_max_left _ _; have hr2 : 0 < rStar ^ 2 := sq_pos_of_pos hr
  have hsqrt_lt : Real.sqrt u < 1 := (Real.sqrt_lt_sqrt hu0 (max_lt zero_lt_one (by
    linarith [div_pos (mul_pos ht.1 hham_pos) hr2]))).trans_eq Real.sqrt_one
  let ηStar := (Real.sqrt u + 1) / 2
  have hη_mem : ηStar ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp [ηStar]; linarith⟩
  refine ⟨ηStar, hη_mem, fun {T y π} hπ htT ↦ ?_⟩
  obtain ⟨hint, _⟩ := sq_norm_sub_deriv_and_integral_of_mem hF hnhd hπ ht.1.le htT
    fun s hs ↦ ball_subset_closedBall (hball hπ s ⟨hs.1, hs.2.trans (le_min htT ht.2)⟩)
  have hu_lt_sq : u < ηStar ^ 2 := (Real.sq_sqrt hu0).symm ▸
    sq_lt_sq' (by dsimp [ηStar]; linarith [Real.sqrt_nonneg u]) (by dsimp [ηStar]; linarith)
  have hle_u := mul_le_mul_of_nonneg_left (le_max_right 0
    (1 - t * minimalHamiltonian F x (xStar - x) / rStar ^ 2)) hr2.le
  rw [hxStar_norm] at hint; rw [mul_sub, mul_one, mul_div_cancel₀ _ hr2.ne'] at hle_u
  rw [mem_ball, dist_comm, dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2
    (mul_pos hη_mem.1 hr).le (by have := mul_lt_mul_of_pos_left hu_lt_sq hr2; linarith)

/-- Explicit-neighborhood version of `uniformPenetration`. -/
theorem uniformPenetration_of_nhd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → Set E} (hF : StandingHypotheses F) {y₀ ξ : E}
    (hpos : 0 < minimalHamiltonian F y₀ ξ) {rStar R : ℝ} (hr : 0 < rStar)
    (hnhd : ∀ x ∈ Metric.closedBall y₀ R,
      (1 / 2 : ℝ) * minimalHamiltonian F y₀ ((y₀ + (rStar / ‖ξ‖) • ξ) - y₀) <
        minimalHamiltonian F x ((y₀ + (rStar / ‖ξ‖) • ξ) - x)) :
    let yStar : E := y₀ + (rStar / ‖ξ‖) • ξ
    ∃ tStar : ℝ → ℝ, (∀ r > (0 : ℝ), 0 < tStar r) ∧ Tendsto tStar (𝓝[>] 0) (𝓝 0) ∧
      ∀ {r : ℝ}, 0 < r → ∀ {z : E}, z ∈ Metric.ball y₀ r →
        ∀ {T : ℝ} {w : E} {π : ℝ → E}, IsUnconstrainedTraj F z w T π →
          ∀ t ∈ Set.Ioc (tStar r) T, (∀ s ∈ Set.Icc 0 t, π s ∈ Metric.closedBall y₀ R) →
            π t ∈ Metric.ball yStar rStar := by
  intro yStar; obtain ⟨hyStar_norm, hham_pos⟩ := target_sub_norm_and_ham_pos hF hpos hr
  let tStar : ℝ → ℝ := fun r ↦ ((r + rStar) ^ 2 - rStar ^ 2) / minimalHamiltonian F y₀ (yStar - y₀)
  refine ⟨tStar, fun r hr_pos ↦ div_pos (by nlinarith) hham_pos,
    ((((continuous_id.add continuous_const).pow 2).sub continuous_const).div_const
      _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp),
    fun {r} hr_pos {z} hz {T w π} hπ t ⟨ht_gt, htT⟩ hball ↦ ?_⟩
  have hzr : ‖z - y₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
  have hdist_z : ‖yStar - z‖ < r + rStar := by
    have := norm_add_le (yStar - y₀) (y₀ - z)
    rw [sub_add_sub_cancel, hyStar_norm, norm_sub_rev y₀ z] at this; linarith
  obtain ⟨hint, _⟩ := sq_norm_sub_deriv_and_integral_of_mem hF (fun x hx ↦ (hnhd x hx).le) hπ
    ((div_pos (by nlinarith) hham_pos).le.trans ht_gt.le) htT hball
  have := sq_lt_sq' (by linarith [norm_nonneg (yStar - z)]) hdist_z
  have h1 := mul_lt_mul_of_pos_left ht_gt hham_pos
  have h2 : minimalHamiltonian F y₀ (yStar - y₀) * tStar r = (r + rStar) ^ 2 - rStar ^ 2 :=
    mul_div_cancel₀ _ hham_pos.ne'
  rw [mem_ball, dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hr.le (by dsimp only [yStar] at h1 h2; linarith)

/-- Neighborhood version of `lem:UnifPenetration` (`thm:EnvGenThm`). -/
theorem uniformPenetration_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {y₀ ξ : E}
    (hpos : 0 < minimalHamiltonian F y₀ ξ) {rStar : ℝ} (hr : 0 < rStar) :
    let yStar : E := y₀ + (rStar / ‖ξ‖) • ξ
    ∃ R ∈ Set.Ioo (0 : ℝ) rStar, ∃ tStar : ℝ → ℝ,
      (∀ r ∈ Set.Ioo (0 : ℝ) (R / 3), 0 < tStar r) ∧ Tendsto tStar (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) (R / 3), ∀ z ∈ Metric.ball y₀ r,
        ∀ {T : ℝ} {w : E} {π : ℝ → E}, IsUnconstrainedTraj F z w T π →
          ∀ t ∈ Set.Ioc (tStar r) T, (∀ s ∈ Set.Icc 0 t, π s ∈ Metric.ball y₀ R) →
            π t ∈ Metric.ball yStar rStar := by
  intro yStar; obtain ⟨R, hR, hnhd⟩ := minimalHamiltonian_pos_nhd hF hpos hr
  obtain ⟨tStar, htPos, htLim, hpen⟩ := uniformPenetration_of_nhd hF hpos hr hnhd
  exact ⟨R, hR, tStar, fun r hr_mem ↦ htPos r hr_mem.1, htLim,
    fun r hr_mem z hz T w π hπ t ht hball ↦
      hpen hr_mem.1 hz hπ t ht fun s hs ↦ ball_subset_closedBall (hball s hs)⟩

/-! ## 4. Small-Time Local Non-Returnability (`lem:STLNR`) -/

private lemma exists_vel_cost_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ : HasPosRunningCost ψ) (x : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ M ψMax : ℝ, 0 ≤ M ∧ 0 < ψMax ∧ (∀ z ∈ Metric.closedBall x R, ∀ v ∈ F z, ‖v‖ ≤ M) ∧
      ∀ q ∈ Metric.closedBall x R ×ˢ Metric.closedBall (0 : E) M, ψ q ≤ ψMax := by
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall x R)
  obtain ⟨pMax, _, hpMax⟩ := ((isCompact_closedBall x R).prod (isCompact_closedBall 0
    M)).exists_isMaxOn ⟨(x, 0), mem_closedBall_self hR, mem_closedBall_self hM0⟩
    hψ.continuous.continuousOn
  exact ⟨M, ψ pMax, hM0, hψ.pos pMax, hM, fun _ hq ↦ hpMax hq⟩

private lemma trajCost_le_of_mem_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ_cont : Continuous ψ) {K : Set E} {M ψMax : ℝ} (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M)
    (hψ_le : ∀ q ∈ K ×ˢ Metric.closedBall (0 : E) M, ψ q ≤ ψMax) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) (hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ K) :
    trajCost ψ T π ≤ ψMax * T := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := intervalIntegral.integral_mono_ae_restrict hπ.nonneg
    (hπ.intervalIntegrable_cost hF hψ_cont hv hrep hae) intervalIntegrable_const
    (hae.mp (ae_restrict_mem measurableSet_Icc |>.mono fun s hsI hs ↦ hψ_le _ ⟨hmem s hsI,
      by simpa [mem_closedBall, dist_zero_right] using hM _ (hmem s hsI) _ hs⟩))
  simpa [← trajCost_eq_integral_vel hπ.nonneg hv hrep hae, smul_eq_mul, mul_comm] using hint

private lemma cost_ge_of_mem_closedBall_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ : HasPosRunningCost ψ) {K : Set E} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M) {p₀ : E × E}
    (hp₀ : ∀ q ∈ K ×ˢ Metric.closedBall (0 : E) M, ψ p₀ ≤ ψ q) {x₁ y₁ : E} {T r : ℝ}
    {π : ℝ → E} (hπ : IsUnconstrainedTraj F x₁ y₁ T π) (hr : r ≤ ‖y₁ - x₁‖)
    (hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ K) : ψ p₀ * (r / (M + 1)) ≤ trajCost ψ T π := by
  have hT_ge : r / (M + 1) ≤ T := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [hr.trans (norm_sub_le_mul_of_mem hM hπ hmem), hπ.nonneg])
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint := intervalIntegral.integral_mono_ae_restrict hπ.nonneg intervalIntegrable_const
    (hπ.intervalIntegrable_cost hF hψ.continuous hv hrep hae)
    (hae.mp (ae_restrict_mem measurableSet_Icc |>.mono fun u huI hu ↦ hp₀ _ ⟨hmem u huI,
      by simpa [mem_closedBall, dist_zero_right] using hM _ (hmem u huI) _ hu⟩))
  rw [← trajCost_eq_integral_vel hπ.nonneg hv hrep hae, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul] at hint; nlinarith [mul_le_mul_of_nonneg_left hT_ge (hψ.pos p₀).le]

private lemma exists_traj_mem_ball_of_cost_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ ρ₀ > (0 : ℝ), costBall F Xobst ψ x ρ₀ ⊆ Metric.ball x R ∧
      (∀ {y : E} {T : ℝ} {π : ℝ → E}, IsUnconstrainedTraj F x y T π → trajCost ψ T π < ρ₀ →
        ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball x R) ∧
      (∀ {y : E} {T : ℝ} {π : ℝ → E}, IsUnconstrainedTraj F y x T π → trajCost ψ T π < ρ₀ →
        ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball x R) := by
  let r := R / 2; have hr := half_pos hR
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall x r)
  obtain ⟨p₀, _, hp₀⟩ := ((isCompact_closedBall x r).prod (isCompact_closedBall 0 M)).exists_isMinOn
    ⟨(x, 0), mem_closedBall_self hr.le, mem_closedBall_self hM0⟩ hψ.continuous.continuousOn
  let ρ₀ := ψ p₀ * (r / (M + 1)); have := hψ.pos p₀; have hρ₀ : 0 < ρ₀ := by positivity
  have hfwd : ∀ {y : E} {T : ℝ} {π : ℝ → E}, IsUnconstrainedTraj F x y T π → trajCost ψ T π < ρ₀ →
      ∀ t ∈ Icc 0 T, π t ∈ ball x R := fun {y T π} hπ hc t ht ↦ closedBall_subset_ball
    (half_lt_self hR) (by_contra fun hnot ↦ by
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      obtain ⟨s₀, hs₀, hnorm, hball⟩ := exists_first_exit_norm_eq hr hπ.start_eq hπ.continuousOn ht
        hnot.le
      exact absurd ((cost_ge_of_mem_closedBall_end hF hψ hM0 hM (fun _ hq ↦ hp₀ hq) (r := r)
        (hπ.mono_right hs₀.1.le hs₀.2) hnorm.ge hball).trans (trajCost_mono hF hψ.continuous
        (fun p ↦ (hψ.pos p).le) hπ hs₀.1.le hs₀.2 le_rfl)) (not_le.mpr hc))
  have hrev : ∀ {y : E} {T : ℝ} {π : ℝ → E}, IsUnconstrainedTraj F y x T π → trajCost ψ T π < ρ₀ →
      ∀ t ∈ Icc 0 T, π t ∈ ball x R := fun {y T π} hπ hc t ht ↦ closedBall_subset_ball
    (half_lt_self hR) (by_contra fun hnot ↦ by
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      obtain ⟨u₀, hu₀, hnorm, hball⟩ := exists_first_exit_norm_eq (π := fun s ↦ π (T - s)) hr
        (by rw [sub_zero, hπ.end_eq]) (hπ.continuousOn.comp (continuous_const.sub
        continuous_id).continuousOn fun _ h ↦ ⟨sub_nonneg.mpr h.2, sub_le_self T h.1⟩)
        ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩ (by simpa using hnot.le)
      have hu1 := sub_nonneg.mpr hu₀.2; have hu2 := sub_le_self T hu₀.1.le
      have := cost_ge_of_mem_closedBall_end hF hψ hM0 hM (fun _ hq ↦ hp₀ hq) (r := r)
        (hπ.shift hu1 hu2) (norm_sub_rev (π (T - u₀)) x ▸ hnorm.ge) fun s hs ↦ by
          convert hball (u₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ using 2; ring
      have := trajCost_eq_add_shift hF hψ.continuous hπ hu1 hu2
      have := trajCost_nonneg (fun p ↦ (hψ.pos p).le) hu1 π; linarith)
  refine ⟨ρ₀, hρ₀, fun y hy ↦ (mem_costBall_iff.mp hy).elim
    (fun h ↦ let ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt h
      hπ.unconstrained.end_eq ▸ hfwd hπ.unconstrained ((ENNReal.ofReal_lt_ofReal_iff hρ₀).mp hc)
        T ⟨hπ.unconstrained.nonneg, le_rfl⟩)
    (fun h ↦ let ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt h
      hπ.unconstrained.start_eq ▸ hrev hπ.unconstrained ((ENNReal.ofReal_lt_ofReal_iff hρ₀).mp hc)
        0 ⟨le_rfl, hπ.unconstrained.nonneg⟩), hfwd, hrev⟩

/-- Small cost balls are contained in any prescribed metric ball around `x`. -/
theorem costBall_subset_ball_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) (x : E) {R : ℝ} (hR : 0 < R) :
    ∃ ρStar > (0 : ℝ), costBall F Xobst ψ x ρStar ⊆ Metric.ball x R :=
  let ⟨ρ₀, hρ₀, hsub, _, _⟩ := exists_traj_mem_ball_of_cost_lt hF Xobst hψ x hR; ⟨ρ₀, hρ₀, hsub⟩

/-- Small cost balls around `x ∈ freeSpace Xobst` are contained in `freeSpace Xobst`. -/
theorem costBall_subset_freeSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {x : E}
    (hx : x ∈ freeSpace Xobst) :
    ∃ ρStar > (0 : ℝ), costBall F Xobst ψ x ρStar ⊆ freeSpace Xobst :=
  let ⟨_, hR, hsub⟩ := Metric.isOpen_iff.mp (isOpen_freeSpace hX) x hx
  let ⟨ρStar, hρStar, hcb⟩ := costBall_subset_ball_of_lt hF Xobst hψ x hR
  ⟨ρStar, hρStar, hcb.trans hsub⟩

private lemma stlnr_of_nhd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {x ξ : E}
    (hpos : 0 < minimalHamiltonian F x ξ) {rStar R : ℝ} (hr : 0 < rStar)
    (hR : R ∈ Set.Ioo 0 rStar)
    (hnhd : ∀ y ∈ Metric.closedBall x R,
      (1 / 2 : ℝ) * minimalHamiltonian F x ((x + (rStar / ‖ξ‖) • ξ) - x) <
        minimalHamiltonian F y ((x + (rStar / ‖ξ‖) • ξ) - y)) :
    ∃ ρStar > (0 : ℝ), costBall F Xobst ψ x ρStar ⊆ Metric.ball x R ∧
      (∀ {y : E} {T : ℝ} {π : ℝ → E}, IsUnconstrainedTraj F x y T π → trajCost ψ T π < ρStar →
        ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball x R) ∧
      (∀ {y : E} {T : ℝ} {π : ℝ → E}, IsUnconstrainedTraj F y x T π → trajCost ψ T π < ρStar →
        ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball x R) ∧
      (∀ ρ ∈ Set.Ioo (0 : ℝ) ρStar, ∃ r > (0 : ℝ),
        costBall F Xobst ψ x ρStar \ costBall F Xobst ψ x ρ ⊆ (Metric.ball x r)ᶜ) := by
  let xStar := x + (rStar / ‖ξ‖) • ξ
  obtain ⟨hxStar_norm, hham_pos⟩ := target_sub_norm_and_ham_pos hF hpos hr
  obtain ⟨M, ψStar, _, hψStar, hM, hpMax⟩ := exists_vel_cost_max hF hψ x hR.1.le
  obtain ⟨ρStar, hρStar, hcb_sub, hfwd_mem, hrev_mem⟩ :=
    exists_traj_mem_ball_of_cost_lt hF Xobst hψ x hR.1
  obtain ⟨tStar, htStar, hpen⟩ := uniformPenetration hF hpos hr
  refine ⟨ρStar, hρStar, hcb_sub, hfwd_mem, hrev_mem, fun ρ hρ ↦ ?_⟩
  let t₀ := min tStar (ρ / ψStar)
  have ht₀_mem : t₀ ∈ Ioc 0 tStar := ⟨lt_min htStar (div_pos hρ.1 hψStar), min_le_left _ _⟩
  obtain ⟨ηStar, hη_mem, hη_pen⟩ := hpen t₀ ht₀_mem
  let h₀ := minimalHamiltonian F x (xStar - x); let r_fwd := (1 - ηStar) * rStar
  let r_rev := Real.sqrt (rStar ^ 2 + (ρ / ψStar) * h₀) - rStar
  have hr_rev : 0 < r_rev := sub_pos.mpr ((Real.sqrt_sq hr.le).symm.trans_lt (Real.sqrt_lt_sqrt
    (sq_nonneg rStar) (lt_add_of_pos_right _ (mul_pos (div_pos hρ.1 hψStar) hham_pos))))
  have hwit {a b : E} (hge : ENNReal.ofReal ρ ≤ costDist F Xobst ψ a b)
      (hlt : costDist F Xobst ψ a b < ENNReal.ofReal ρStar)
      (hmem : ∀ {T : ℝ} {π : ℝ → E}, IsUnconstrainedTraj F a b T π → trajCost ψ T π < ρStar →
        ∀ s ∈ Icc 0 T, π s ∈ ball x R) :
      ∃ T π, IsUnconstrainedTraj F a b T π ∧ ρ / ψStar ≤ T ∧ ∀ s ∈ Icc 0 T, π s ∈ ball x R := by
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt hlt
    have hball := hmem hπ.unconstrained ((ENNReal.ofReal_lt_ofReal_iff hρStar).mp hc)
    refine ⟨T, π, hπ.unconstrained, (div_le_iff₀ hψStar).mpr ?_, hball⟩
    linarith [(ENNReal.ofReal_le_ofReal_iff (trajCost_nonneg (fun p ↦ (hψ.pos p).le)
      hπ.unconstrained.nonneg _)).mp (hge.trans (costDist_le_of_isAdmissibleTraj hπ)),
      trajCost_le_of_mem_compact hF hψ.continuous hM hpMax hπ.unconstrained
        fun s hs ↦ ball_subset_closedBall (hball s hs)]
  refine ⟨min r_fwd r_rev, lt_min (mul_pos (sub_pos.mpr hη_mem.2) hr) hr_rev, ?_⟩
  rintro y ⟨hy_in, hy_out⟩; rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm]
  rcases mem_costBall_iff.mp hy_in with hfy | hry
  · obtain ⟨T, π, hπ, hT_ge, hball⟩ := hwit (not_lt.mp fun h ↦ hy_out (mem_costBall_iff.mpr
      (Or.inl h))) hfy fun {T π} ↦ hfwd_mem (y := y)
    have ht₀T : t₀ ≤ T := (min_le_right _ _).trans hT_ge
    have hpen_t₀ := hη_pen hπ ht₀T; rw [mem_ball, dist_comm, dist_eq_norm] at hpen_t₀
    obtain ⟨hint_sh, _⟩ := sq_norm_sub_deriv_and_integral_of_mem hF (fun z hz ↦ (hnhd z hz).le)
      (hπ.shift ht₀_mem.1.le ht₀T) (sub_nonneg.mpr ht₀T) le_rfl fun s hs ↦
      ball_subset_closedBall (hball (t₀ + s) ⟨add_nonneg ht₀_mem.1.le hs.1, by linarith [hs.2]⟩)
    rw [add_sub_cancel, hπ.end_eq] at hint_sh
    have hle_fwd : ‖xStar - y‖ ≤ ηStar * rStar := le_of_pow_le_pow_left₀ two_ne_zero
      (mul_pos hη_mem.1 hr).le (by
        have := pow_le_pow_left₀ (norm_nonneg _) hpen_t₀.le 2
        have := mul_nonneg hham_pos.le (sub_nonneg.mpr ht₀T); dsimp [xStar] at *; linarith)
    have := norm_add_le (xStar - y) (y - x); rw [sub_add_sub_cancel, hxStar_norm] at this
    dsimp [r_fwd] at *; linarith [min_le_left r_fwd r_rev]
  · obtain ⟨T, π, hπ, hT_ge, hball⟩ := hwit (not_lt.mp fun h ↦ hy_out (mem_costBall_iff.mpr
      (Or.inr h))) hry fun {T π} ↦ hrev_mem (y := y)
    obtain ⟨hint, _⟩ := sq_norm_sub_deriv_and_integral_of_mem hF (fun z hz ↦ (hnhd z hz).le)
      hπ hπ.nonneg le_rfl fun s hs ↦ ball_subset_closedBall (hball s hs)
    rw [hπ.end_eq, hxStar_norm] at hint; have := mul_le_mul_of_nonneg_right hT_ge hham_pos.le
    have hsq : (rStar + r_rev) ^ 2 = rStar ^ 2 + (ρ / ψStar) * h₀ := by
      dsimp [r_rev]; rw [add_sub_cancel]
      exact Real.sq_sqrt (by linarith [sq_nonneg rStar, mul_pos (div_pos hρ.1 hψStar) hham_pos])
    have hle_rev : rStar + r_rev ≤ ‖xStar - y‖ := le_of_pow_le_pow_left₀ two_ne_zero
      (norm_nonneg _) (by dsimp [xStar, h₀] at *; linarith)
    have := norm_add_le (xStar - x) (x - y)
    rw [sub_add_sub_cancel, hxStar_norm, norm_sub_rev x y] at this
    linarith [min_le_right r_fwd r_rev]

/-- `lem:STLNR`: small-time local non-returnability at `x ∈ freeSpace Xobst`. -/
theorem smallTimeLocalNonReturnability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ)
    {x ξ : E} (hx : x ∈ freeSpace Xobst) (hpos : 0 < minimalHamiltonian F x ξ) :
    ∃ ρStar > (0 : ℝ), costBall F Xobst ψ x ρStar ⊆ freeSpace Xobst ∧
      ∀ ρ ∈ Set.Ioo (0 : ℝ) ρStar, ∃ r > (0 : ℝ),
        costBall F Xobst ψ x ρStar \ costBall F Xobst ψ x ρ ⊆ (Metric.ball x r)ᶜ ∧
        ∀ y : E, ENNReal.ofReal ρ ≤ min (costDist F Xobst ψ x y) (costDist F Xobst ψ y x) →
          min (costDist F Xobst ψ x y) (costDist F Xobst ψ y x) < ENNReal.ofReal ρStar →
          r ≤ ‖x - y‖ := by
  obtain ⟨rStar, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_freeSpace hX) x hx
  obtain ⟨R, hR, hnhd⟩ := minimalHamiltonian_pos_nhd hF hpos hr
  obtain ⟨ρStar, hρStar, hcb_sub, _, _, hstlnr⟩ := stlnr_of_nhd hF Xobst hψ hpos hr hR hnhd
  refine ⟨ρStar, hρStar, hcb_sub.trans ((ball_subset_ball hR.2.le).trans hsub), fun ρ hρ ↦ ?_⟩
  let ⟨r, hr_pos, hcompl⟩ := hstlnr ρ hρ
  exact ⟨r, hr_pos, hcompl, fun y hge hlt ↦ by
    have := hcompl ⟨mem_costBall_iff.mpr (min_lt_iff.mp hlt), fun hy ↦ (mem_costBall_iff.mp hy).elim
      (fun h ↦ not_le.mpr h (le_min_iff.mp hge).1) (fun h ↦ not_le.mpr h (le_min_iff.mp hge).2)⟩
    rwa [mem_compl_iff, mem_ball, dist_comm, dist_eq_norm, not_lt] at this⟩

/-! ## 5. Persistent Boundary Points (`thm:PersistentBddry`) -/

private lemma sq_norm_sub_lt_of_traj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → Set E} (hF : StandingHypotheses F) {x xStar y₁ y₂ : E} {R h₀ T : ℝ}
    (hh : 0 < h₀) (hT : 0 < T)
    (hnhd : ∀ z ∈ Metric.closedBall x R, h₀ ≤ minimalHamiltonian F z (xStar - z))
    {π : ℝ → E} (hπ : IsUnconstrainedTraj F y₁ y₂ T π)
    (hball : ∀ s ∈ Set.Icc 0 T, π s ∈ Metric.ball x R) : ‖xStar - y₂‖ ^ 2 < ‖xStar - y₁‖ ^ 2 := by
  obtain ⟨hint, _⟩ := sq_norm_sub_deriv_and_integral_of_mem hF hnhd hπ hT.le le_rfl
    fun s hs ↦ ball_subset_closedBall (hball s hs)
  rw [hπ.end_eq] at hint; linarith [mul_pos hh hT]

/-- `thm:PersistentBddry` (Erratum 5 repair `2 ≤ Module.finrank ℝ E`): persistence of boundary
points for both `reverseReach` and `forwardReach` near `x ∈ freeSpace Xobst`. -/
theorem persistentBoundary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x ξ : E}
    (hx : x ∈ freeSpace Xobst) (hpos : 0 < minimalHamiltonian F x ξ) :
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ μ ∈ Set.Ioo (0 : ℝ) ρ,
      ((frontier (reverseReach F Xobst ψ x ρ) ∩ frontier (reverseReach F Xobst ψ x μ) ∩
          Metric.ball x r) \ {x}).Nonempty ∧
      ((frontier (forwardReach F Xobst ψ x ρ) ∩ frontier (forwardReach F Xobst ψ x μ) ∩
          Metric.ball x r) \ {x}).Nonempty := by
  intro r hr_pos
  obtain ⟨rStar, hrStar, hsub_free⟩ := Metric.isOpen_iff.mp (isOpen_freeSpace hX) x hx
  let xStar := x + (rStar / ‖ξ‖) • ξ; have hψ_pos := hψ.unifPos.hasPosRunningCost
  obtain ⟨R, hR, hnhd⟩ := minimalHamiltonian_pos_nhd hF hpos hrStar
  obtain ⟨ρStar, hρStar, _, hfwd_mem, hrev_mem, hstlnr⟩ :=
    stlnr_of_nhd hF Xobst hψ_pos hpos hrStar hR hnhd
  let h_half := (1 / 2 : ℝ) * minimalHamiltonian F x (xStar - x)
  have hh_pos : 0 < h_half := mul_pos one_half_pos (target_sub_norm_and_ham_pos hF hpos hrStar).2
  have hnhd_le : ∀ z ∈ closedBall x R, h_half ≤ minimalHamiltonian F z (xStar - z) :=
    fun z hz ↦ (hnhd z hz).le
  have hdisj_star : Disjoint (reverseReach F Xobst ψ x ρStar)
      (forwardReach F Xobst ψ x ρStar \ {x}) := disjoint_left.mpr fun y hyR ⟨hyF, hne⟩ ↦ by
    obtain ⟨_, _, hπf, hcf⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hyF)
    obtain ⟨_, _, hπr, hcr⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_reverseReach_iff.mp hyR)
    have hlt {a b T} {π : ℝ → E} (hπ : IsUnconstrainedTraj F a b T π) (h' : a ≠ b)
        (hb : ∀ s ∈ Icc 0 T, π s ∈ ball x R) := sq_norm_sub_lt_of_traj hF hh_pos
      (hπ.nonneg.lt_of_ne' fun h0 ↦ h' (by rw [← hπ.start_eq, ← hπ.end_eq, h0])) hnhd_le hπ hb
    linarith [hlt hπf.unconstrained (Ne.symm hne) (hfwd_mem hπf.unconstrained
      ((ENNReal.ofReal_lt_ofReal_iff hρStar).mp hcf)), hlt hπr.unconstrained hne
      (hrev_mem hπr.unconstrained ((ENNReal.ofReal_lt_ofReal_iff hρStar).mp hcr))]
  let ρ := ρStar / 2; have hρ_pos := half_pos hρStar; have hρ_lt := half_lt_self hρStar
  refine ⟨ρ, hρ_pos, fun μ hμ ↦ ?_⟩
  obtain ⟨r_μ, hr_μ, hstlnr_μ⟩ := hstlnr μ ⟨hμ.1, hμ.2.trans hρ_lt⟩
  let r_tilde := min r r_μ; have hr_tilde := lt_min hr_pos hr_μ
  let N := ball x r_tilde \ {x}; let R₀ := min r_tilde R; have hR₀ := lt_min hr_tilde hR.1
  obtain ⟨M, ψMax, hM0, hψMax, hM, hpMax⟩ := exists_vel_cost_max hF hψ_pos x hR₀.le
  let T := min (R₀ / (4 * (M + 1))) (ρ / (2 * ψMax))
  have hT_pos : 0 < T := lt_min (div_pos hR₀ (by positivity)) (div_pos hρ_pos (by positivity))
  have hMT : M * T < R₀ / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0).trans_lt
    (by rw [mul_div_assoc']; exact (div_lt_div_iff₀ (by positivity) two_pos).mpr (by nlinarith))
  have hψT : ψMax * T < ρ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hψMax.le).trans_lt
    ((by rw [mul_div_assoc', mul_comm ψMax, mul_div_mul_right _ _ hψMax.ne'] :
      ψMax * (ρ / (2 * ψMax)) = ρ / 2) ▸ half_lt_self hρ_pos)
  have hadm_cost {a b : E} {π : ℝ → E} (hπ : IsUnconstrainedTraj F a b T π)
      (hm : ∀ s ∈ Icc 0 T, π s ∈ ball x R₀) : costDist F Xobst ψ a b < ENNReal.ofReal ρ ∧ a ≠ b :=
    ⟨(costDist_le_of_isAdmissibleTraj (IsAdmissibleTraj.mk hπ fun s hs ↦ subset_closure (hsub_free
      (ball_subset_ball ((min_le_right _ _).trans hR.2.le) (hm s hs))))).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr ((trajCost_le_of_mem_compact hF hψ_pos.continuous
        hM hpMax hπ fun s hs ↦ ball_subset_closedBall (hm s hs)).trans_lt hψT)),
      fun heq ↦ absurd (sq_norm_sub_lt_of_traj hF hh_pos hT_pos hnhd_le hπ fun s hs ↦
        ball_subset_ball (min_le_right _ _) (hm s hs)) (by rw [heq]; exact lt_irrefl _)⟩
  obtain ⟨y_fwd, π_fwd, hπ_fwd⟩ := exists_unconstrainedTraj_of_nonneg hF x hT_pos.le
  have hfwd_R₀ : ∀ s ∈ Icc 0 T, π_fwd s ∈ ball x R₀ := fun s hs ↦ ball_subset_ball (by linarith)
    (traj_mem_ball_of_le_time hR₀ hM0 hM hπ_fwd hMT s (by simpa using hs))
  obtain ⟨hc_fwd, hne_fwd⟩ := hadm_cost hπ_fwd hfwd_R₀
  have hy_fwd_N : y_fwd ∈ N := ⟨ball_subset_ball (min_le_left _ _)
    (hπ_fwd.end_eq ▸ hfwd_R₀ T ⟨hT_pos.le, le_rfl⟩), hne_fwd.symm⟩
  obtain ⟨y_rev, σ, hσ⟩ := exists_unconstrainedTraj_of_nonneg hF.neg x hT_pos.le
  have hπ_rev : IsUnconstrainedTraj F y_rev x T (fun t ↦ σ (T - t)) := IsUnconstrainedTraj.mk
    hT_pos.le (by simp [hσ.end_eq]) (by simp [hσ.start_eq])
    ((ODE.isNonautDiffInclusionSolOn_timeReverse hT_pos.le).mpr (by simpa using hσ.sol))
  have hrev_R₀ : ∀ s ∈ Icc 0 T, σ (T - s) ∈ ball x R₀ := fun s hs ↦ ball_subset_ball (by linarith)
    (traj_mem_ball_of_le_time hR₀ hM0 (fun z hz v hv ↦ norm_neg v ▸ hM z hz (-v) (mem_neg.mp hv))
      hσ hMT (T - s) (by rw [min_self]; exact ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩))
  obtain ⟨hc_rev, hne_rev⟩ := hadm_cost hπ_rev hrev_R₀
  have hy_rev_N : y_rev ∈ N := ⟨ball_subset_ball (min_le_left _ _)
    (hπ_rev.start_eq ▸ hrev_R₀ 0 ⟨le_rfl, hT_pos.le⟩), hne_rev⟩
  have hR_mono {a b : ℝ} (hab : a ≤ b) : reverseReach F Xobst ψ x a ⊆ reverseReach F Xobst ψ x b :=
    fun _ hy ↦ mem_reverseReach_iff.mpr ((mem_reverseReach_iff.mp hy).trans_le
      (ENNReal.ofReal_le_ofReal hab))
  have hF_mono {a b : ℝ} (hab : a ≤ b) : forwardReach F Xobst ψ x a ⊆ forwardReach F Xobst ψ x b :=
    fun _ hy ↦ mem_forwardReach_iff.mpr ((mem_forwardReach_iff.mp hy).trans_le
      (ENNReal.ofReal_le_ofReal hab))
  have hrank : (1 : Cardinal) < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank']; exact (Nat.one_lt_cast (α := Cardinal)).mpr (by omega)
  have hN_pre := (TauCeti.isConnected_ball_sdiff_singleton (E := E) hrank x hr_tilde).isPreconnected
  have hμ_le : μ ≤ ρStar := (hμ.2.trans hρ_lt).le
  have hdisj {a b z} (ha : a ≤ ρStar) (hb : b ≤ ρStar) (hne : z ≠ x)
      (hr : z ∈ reverseReach F Xobst ψ x a) (hf : z ∈ forwardReach F Xobst ψ x b) : False :=
    hdisj_star.le_bot ⟨hR_mono ha hr, hF_mono hb hf, hne⟩
  have hcb_μ {z} (hzN : z ∈ N) (hz : z ∈ forwardReach F Xobst ψ x ρStar ∪
      reverseReach F Xobst ψ x ρStar) :
      z ∈ forwardReach F Xobst ψ x μ ∨ z ∈ reverseReach F Xobst ψ x μ := by
    rw [← costBall_def] at hz; rw [← mem_union, ← costBall_def]
    exact by_contra fun hn ↦ hstlnr_μ ⟨hz, hn⟩ (ball_subset_ball (min_le_right _ _) hzN.1)
  have hper {S : ℝ → Set E} (hSm : ∀ {a b}, a ≤ b → S a ⊆ S b)
      (hcl : ∀ s ∈ closure (S ρ), s ∈ S ρStar) (hst : ∀ {s}, s ∈ N → s ∈ S ρStar → s ∈ S μ)
      (ha : ∃ a ∈ N, a ∈ S ρ) (hb : ∃ b ∈ N, b ∉ S ρ) :
      ((frontier (S ρ) ∩ frontier (S μ) ∩ ball x r) \ {x}).Nonempty :=
    let ⟨p, hpN, hp_fr⟩ := hN_pre.inter_frontier_nonempty ha hb
    ⟨p, ⟨⟨hp_fr, subset_closure (hst hpN (hcl p hp_fr.1)), fun hi ↦ hp_fr.2 (interior_mono
      (hSm hμ.2.le) hi)⟩, ball_subset_ball (min_le_left _ _) hpN.1⟩, hpN.2⟩
  refine ⟨hper hR_mono (closure_reverseReach_subset hF Xobst hψ x hρ_lt hρStar) (fun {z} hzN hz ↦
      (hcb_μ hzN (Or.inr hz)).resolve_left fun hf ↦ hdisj le_rfl hμ_le hzN.2 hz hf)
      ⟨y_rev, hy_rev_N, mem_reverseReach_iff.mpr hc_rev⟩ ⟨y_fwd, hy_fwd_N, fun hy ↦
        hdisj hρ_lt.le hρ_lt.le hy_fwd_N.2 hy (mem_forwardReach_iff.mpr hc_fwd)⟩,
    hper hF_mono (closure_forwardReach_subset hF Xobst hψ x hρ_lt hρStar) (fun {w} hwN hw ↦
      (hcb_μ hwN (Or.inl hw)).resolve_right fun hr ↦ hdisj hμ_le le_rfl hwN.2 hr hw)
      ⟨y_fwd, hy_fwd_N, mem_forwardReach_iff.mpr hc_fwd⟩ ⟨y_rev, hy_rev_N, fun hy ↦
        hdisj hρ_lt.le hρ_lt.le hy_rev_N.2 (mem_reverseReach_iff.mpr hc_rev) hy⟩⟩

/-- `thm:PersistentBddry` (reverse-reachable part, Erratum 5 repair `2 ≤ Module.finrank ℝ E`). -/
theorem exists_persistent_boundary_reverseReach {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x ξ : E}
    (hx : x ∈ freeSpace Xobst) (hpos : 0 < minimalHamiltonian F x ξ) :
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ μ ∈ Set.Ioo (0 : ℝ) ρ, ((frontier (reverseReach F Xobst ψ
      x ρ) ∩ frontier (reverseReach F Xobst ψ x μ) ∩ Metric.ball x r) \ {x}).Nonempty :=
  fun r hr ↦ let ⟨ρ, hρ, h⟩ := persistentBoundary hdim hF hX hψ hx hpos r hr
  ⟨ρ, hρ, fun μ hμ ↦ (h μ hμ).1⟩

/-- `thm:PersistentBddry` (forward-reachable part, Erratum 5 repair `2 ≤ Module.finrank ℝ E`). -/
theorem exists_persistent_boundary_forwardReach {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x ξ : E}
    (hx : x ∈ freeSpace Xobst) (hpos : 0 < minimalHamiltonian F x ξ) :
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ μ ∈ Set.Ioo (0 : ℝ) ρ, ((frontier (forwardReach F Xobst ψ
      x ρ) ∩ frontier (forwardReach F Xobst ψ x μ) ∩ Metric.ball x r) \ {x}).Nonempty :=
  fun r hr ↦ let ⟨ρ, hρ, h⟩ := persistentBoundary hdim hF hX hψ hx hpos r hr
  ⟨ρ, hρ, fun μ hμ ↦ (h μ hμ).2⟩

end Papers.arxiv_2208_07488
