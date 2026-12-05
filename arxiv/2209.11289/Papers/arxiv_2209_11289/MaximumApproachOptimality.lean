module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac E. Weintraub, Alexander Von Moll,
   Eloy Garcia, David W. Casbeer, Meir Pachter, "Surveillance of a Faster Fixed-Course Target",
   arXiv:2209.11289, https://arxiv.org/abs/2209.11289. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_11289.MaximumApproach

/-!
# Phase-I Maximum-Observation Optimality in Region `ℬ₃` (Boundary & Two-Stage Maneuvers)

This module formalizes the optimality theorems of Section IV-B Case 3 of `arXiv:2209.11289v1`:

- **Boundary constant-heading optimality and converse uniqueness**: at the two endpoint headings
  `ψ₁ ∈ {case3HeadingLo α R x₀, case3HeadingHi α R x₀}`, a single unswitched Phase-I constant
  heading reaches contact at `t₂ = case3ApproachTime α R x₀ ψ₁` with zero relative bearing
  `targetObserverBearing (x t₂) = 0` and achieves `maxObservationTime α R`; conversely, for
  `0 < x₀ 0`, no strictly interior heading in `(case3HeadingLo, case3HeadingHi)` places the bottom
  of the observation disk on the target at `case3ApproachTime`.
- **Full-interval two-stage intercept-then-align optimality**: for every heading
  `ψ₁ ∈ [case3HeadingLo α R x₀, case3HeadingHi α R x₀]` (`0 < x₀ 0`), flying constant heading `ψ₁`
  until the observer crosses the target's `y`-axis at `case3AxisTime α x₀ ψ₁` and then aligning due
  north (`ψ = π / 2`) initiates zero-bearing contact at `case3AlignContactTime α R x₀ ψ₁` and
  attains the maximum observation duration `maxObservationTime α R = optimalObservationTime α R x₀`.

## Main declarations

- `Papers.arxiv_2209_11289.constant_heading_optimal_of_mem_regionB3_endpoints`,
  `Papers.arxiv_2209_11289.eq_case3Heading_endpoints_of_rollout_zero`: single constant-heading
  Phase-I optimality at `{case3HeadingLo, case3HeadingHi}` and converse characterization on
  `[case3HeadingLo, case3HeadingHi]`.
- `Papers.arxiv_2209_11289.cos_neg_of_mem_case3_Icc`,
  `Papers.arxiv_2209_11289.twoStage_heading_optimal_of_mem_regionB3_Icc`: full-interval
  optimality across `[case3HeadingLo, case3HeadingHi]` under the intercept-then-align maneuver.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{lma:heading_phase1_case3}`, `\label{eq:heading_phase1_case3}`:
  `constant_heading_optimal_of_mem_regionB3_endpoints`,
  `eq_case3Heading_endpoints_of_rollout_zero`, `cos_neg_of_mem_case3_Icc`,
  `twoStage_heading_optimal_of_mem_regionB3_Icc`.
- `\label{lma:approachTime3}`, `\label{eq:approachTime3}`:
  `constant_heading_optimal_of_mem_regionB3_endpoints`,
  `twoStage_heading_optimal_of_mem_regionB3_Icc`.

## Formalization Notes

In `arXiv:2209.11289v1`, Section IV-B Case 3 (`\label{lma:heading_phase1_case3}` and
`\label{lma:approachTime3}`) states that for `x₀ ∈ ℬ₃`, any single constant Phase-I heading
`ψ_{O,1} ∈ [case3HeadingLo, case3HeadingHi]` is optimal and reaches contact at
`t_apr = (y_O - R) / (1 - α sin ψ_{O,1})`. Both statements hold without modification at the two
boundary headings `{case3HeadingLo, case3HeadingHi}`
(`constant_heading_optimal_of_mem_regionB3_endpoints`), and every interior heading
`ψ_{O,1} ∈ [case3HeadingLo, case3HeadingHi]` achieves the full maximum observation duration
`2R / (1 - α)` once the observer switches to the target's course `ψ = π / 2` at `x_O = 0`
(`twoStage_heading_optimal_of_mem_regionB3_Icc`), leaving the Phase-I-to-II junction continuous
because Phase II also uses heading `π / 2`. See `Papers/arxiv_2209_11289/Scenarios.lean`
(`scenarioC_constant_heading_counterexample`) and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2209_11289

open MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Boundary constant-heading optimality and converse characterization -/

private lemma case3_horiz_residual_state {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hdy : 0 < x₀ 1 - x₀ 2 - R)
    (hcone : Real.sqrt (1 - α ^ 2) * x₀ 0 ≤ α * (x₀ 1 - x₀ 2 - R)) (ψ₁ : ℝ) :
    x₀ 0 * (1 - α * Real.sin ψ₁) + α * (x₀ 1 - x₀ 2 - R) * Real.cos ψ₁ =
      Real.sqrt (x₀ 0 ^ 2 + (x₀ 1 - x₀ 2 - R) ^ 2) *
        (Real.sin (case3AngleXi R x₀) - α * Real.sin (ψ₁ - Real.pi / 2 + case3AngleXi R x₀)) := by
  obtain ⟨hr_pos, _, hsin_xi, hcos_xi, _⟩ :=
    case3_geom_props hα₀ hα₁ hx₀_nonneg hdy hcone
  set r := Real.sqrt (x₀ 0 ^ 2 + (x₀ 1 - x₀ 2 - R) ^ 2)
  set xi := case3AngleXi R x₀
  set θ := ψ₁ - Real.pi / 2 + xi
  have hdx_eq : x₀ 0 = r * Real.sin xi := by linarith [(eq_div_iff hr_pos.ne').mp hsin_xi]
  have hdy_eq : x₀ 1 - x₀ 2 - R = r * Real.cos xi := by
    linarith [(eq_div_iff hr_pos.ne').mp hcos_xi]
  have hψ_θ : ψ₁ = (θ - xi) + Real.pi / 2 := by dsimp [θ]; ring
  have h1 : Real.sin ψ₁ = Real.cos (θ - xi) := by rw [hψ_θ, Real.sin_add_pi_div_two]
  have h2 : Real.cos ψ₁ = -Real.sin (θ - xi) := by rw [hψ_θ, Real.cos_add_pi_div_two]
  have hadd : Real.sin θ = Real.sin xi * Real.cos (θ - xi) +
      Real.cos xi * Real.sin (θ - xi) := by
    have : θ = xi + (θ - xi) := by ring
    conv_lhs => rw [this, Real.sin_add]
  rw [hdx_eq, hdy_eq, h1, h2, hadd]
  ring

private lemma case3_horiz_residual_eq_zero_of_endpoints {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hdy : 0 < x₀ 1 - x₀ 2 - R)
    (hcone : Real.sqrt (1 - α ^ 2) * x₀ 0 ≤ α * (x₀ 1 - x₀ 2 - R))
    {ψ₁ : ℝ} (hψ₁ : ψ₁ ∈ ({case3HeadingLo α R x₀, case3HeadingHi α R x₀} : Set ℝ)) :
    x₀ 0 * (1 - α * Real.sin ψ₁) + α * (x₀ 1 - x₀ 2 - R) * Real.cos ψ₁ = 0 := by
  obtain ⟨hr_pos, _, hsin_xi, _, hsin_le⟩ :=
    case3_geom_props hα₀ hα₁ hx₀_nonneg hdy hcone
  rw [case3_horiz_residual_state hα₀ hα₁ hx₀_nonneg hdy hcone ψ₁]
  have hdiv_nonneg : 0 ≤ Real.sin (case3AngleXi R x₀) / α := by
    rw [hsin_xi]
    exact div_nonneg (div_nonneg hx₀_nonneg hr_pos.le) hα₀.le
  have hsin_γ : Real.sin (Real.arcsin (Real.sin (case3AngleXi R x₀) / α)) =
      Real.sin (case3AngleXi R x₀) / α :=
    Real.sin_arcsin (by linarith) ((div_le_one hα₀).mpr hsin_le)
  rcases mem_insert_iff.mp hψ₁ with rfl | hhi
  · have hθ : case3HeadingLo α R x₀ - Real.pi / 2 + case3AngleXi R x₀ =
        Real.arcsin (Real.sin (case3AngleXi R x₀) / α) := by
      rw [case3HeadingLo_def]; ring
    rw [hθ, hsin_γ, mul_div_cancel₀ _ hα₀.ne', sub_self, mul_zero]
  · rw [mem_singleton_iff.mp hhi]
    have hθ : case3HeadingHi α R x₀ - Real.pi / 2 + case3AngleXi R x₀ =
        Real.pi - Real.arcsin (Real.sin (case3AngleXi R x₀) / α) := by
      rw [case3HeadingHi_def]; ring
    rw [hθ, Real.sin_pi_sub, hsin_γ, mul_div_cancel₀ _ hα₀.ne', sub_self, mul_zero]

/-- **Case 3 Boundary Constant-Heading Optimality**: for any initial state `x₀ ∈ regionB3 α R`
outside the observation disk with `0 ≤ x₀ 0`, either boundary heading
`ψ₁ ∈ {case3HeadingLo α R x₀, case3HeadingHi α R x₀}` achieves first contact at
`t₂ = case3ApproachTime α R x₀ ψ₁ > 0` with zero relative bearing `targetObserverBearing (x t₂) = 0`
and maintains observation throughout `[t₂, t₂ + maxObservationTime α R]`, attaining
`optimalObservationTime α R x₀ = maxObservationTime α R`. -/
theorem constant_heading_optimal_of_mem_regionB3_endpoints {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R)
    {ψ₁ : ℝ} (hψ₁ : ψ₁ ∈ ({case3HeadingLo α R x₀, case3HeadingHi α R x₀} : Set ℝ)) :
    let t₂ := case3ApproachTime α R x₀ ψ₁
    let t_f := t₂ + maxObservationTime α R
    let x := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ (Real.pi / 2)
    0 < t₂ ∧
      (∀ t ∈ Ico 0 t₂, x t ∈ surveillanceEscapeSet R) ∧
      surveillanceRollout α x₀ 0 ψ₁ t₂ 0 = 0 ∧
      surveillanceRollout α x₀ 0 ψ₁ t₂ 1 - surveillanceRollout α x₀ 0 ψ₁ t₂ 2 = R ∧
      targetObserverBearing (x t₂) = 0 ∧
      IsSurveillanceTrajectoryOn α x (fun t ↦ if t ≤ t₂ then ψ₁ else Real.pi / 2) 0 t_f ∧
      (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) ∧
      t_f - t₂ = maxObservationTime α R ∧
      t_f - t₂ = optimalObservationTime α R x₀ := by
  dsimp only
  obtain ⟨hcone, hdy⟩ := bottom_cone_of_mem_regionB3 hα₀ hα₁ hR hx₀_nonneg hesc hB3
  have hden_pos : 0 < 1 - α * Real.sin ψ₁ := pos_one_sub_alpha_mul_sin hα₀.le hα₁ ψ₁
  set t₂ := case3ApproachTime α R x₀ ψ₁
  have ht₂_pos : 0 < t₂ := by
    dsimp [t₂]
    rw [case3ApproachTime_def]
    exact div_pos hdy hden_pos
  have hkey_x := case3_horiz_residual_eq_zero_of_endpoints hα₀ hα₁ hx₀_nonneg hdy hcone hψ₁
  have hroll0 : surveillanceRollout α x₀ 0 ψ₁ t₂ 0 = 0 := by
    rw [surveillanceRollout_apply_zero, sub_zero]
    dsimp [t₂]
    rw [case3ApproachTime_def]
    have : x₀ 0 + (x₀ 1 - x₀ 2 - R) / (1 - α * Real.sin ψ₁) * (α * Real.cos ψ₁) =
        (x₀ 0 * (1 - α * Real.sin ψ₁) + α * (x₀ 1 - x₀ 2 - R) * Real.cos ψ₁) /
          (1 - α * Real.sin ψ₁) := by
      field_simp [hden_pos.ne']
    rw [this, hkey_x, zero_div]
  have hroll12 :
      surveillanceRollout α x₀ 0 ψ₁ t₂ 1 - surveillanceRollout α x₀ 0 ψ₁ t₂ 2 = R := by
    rw [surveillanceRollout_apply_one, surveillanceRollout_apply_two, sub_zero]
    dsimp [t₂]
    rw [case3ApproachTime_def]
    field_simp [hden_pos.ne']
    ring
  set x := surveillanceTwoStageRollout α x₀ 0 t₂ ψ₁ (Real.pi / 2)
  have hxt₂ : x t₂ = surveillanceRollout α x₀ 0 ψ₁ t₂ :=
    surveillanceTwoStageRollout_of_le α x₀ 0 t₂ ψ₁ (Real.pi / 2) le_rfl
  have hbear0 : targetObserverBearing (x t₂) = 0 := by
    rw [targetObserverBearing_def, hxt₂, hroll0, hroll12, planarBearing_zero_pos hR]
  have hbdy_t₂ : dist (observerPos (x t₂)) (targetPos (x t₂)) = R := by
    have hsq : dist (observerPos (x t₂)) (targetPos (x t₂)) ^ 2 = R ^ 2 := by
      rw [dist_observerPos_targetPos_sq, hxt₂, hroll0, hroll12]
      ring
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
  have hesc_before : ∀ t ∈ Ico 0 t₂, x t ∈ surveillanceEscapeSet R := by
    intro t ht
    rw [mem_surveillanceEscapeSet_iff]
    have hxt : x t = surveillanceRollout α x₀ 0 ψ₁ t :=
      surveillanceTwoStageRollout_of_le α x₀ 0 t₂ ψ₁ (Real.pi / 2) ht.2.le
    have hy_diff : (x t) 1 - (x t) 2 = R + (t₂ - t) * (1 - α * Real.sin ψ₁) := by
      rw [hxt, surveillanceRollout_apply_one, surveillanceRollout_apply_two, sub_zero]
      have ht₂_eq : (x₀ 1 - x₀ 2 - R) = t₂ * (1 - α * Real.sin ψ₁) := by
        dsimp [t₂]; rw [case3ApproachTime_def, div_mul_cancel₀ _ hden_pos.ne']
      linarith
    have hy_gt_R : R < (x t) 1 - (x t) 2 := by
      have hpos : 0 < (t₂ - t) * (1 - α * Real.sin ψ₁) :=
        mul_pos (sub_pos.mpr ht.2) hden_pos
      linarith
    rw [← sq_lt_sq₀ hR.le dist_nonneg, dist_observerPos_targetPos_sq]
    nlinarith [sq_nonneg ((x t) 0)]
  set t_f := t₂ + maxObservationTime α R
  have ht₂_le_tf : t₂ ≤ t_f := le_add_of_nonneg_right (maxObservationTime_pos hα₁ hR).le
  have htraj : IsSurveillanceTrajectoryOn α x
      (fun t ↦ if t ≤ t₂ then ψ₁ else Real.pi / 2) 0 t_f :=
    isSurveillanceTrajectoryOn_surveillanceTwoStageRollout α x₀ ψ₁ (Real.pi / 2) ht₂_pos.le
      ht₂_le_tf
  have hobs_phase2 : ∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R := by
    intro t ht
    have hstage2 : x t = surveillanceRollout α (x t₂) t₂
        (optimalHeadingPhase2 α (targetObserverBearing (x t₂))) t := by
      rw [hbear0, optimalHeadingPhase2_zero, hxt₂]
      exact surveillanceTwoStageRollout_of_ge α x₀ 0 t₂ ψ₁ (Real.pi / 2) ht.1
    rw [hstage2]
    refine surveillanceRollout_optimalHeadingPhase2_mem_observationSet hα₀ hα₁ hR hbdy_t₂ t₂ t ?_
    rwa [hbear0, phase2ObservationTime_zero hα₀.le hα₁ hR.le]
  have hsub : t_f - t₂ = maxObservationTime α R := add_sub_cancel_left _ _
  refine ⟨ht₂_pos, hesc_before, hroll0, hroll12, hbear0, htraj, hobs_phase2, hsub, ?_⟩
  rw [hsub, (mem_regionB3_iff.mp hB3).symm]

private lemma case3_sin_theta_props {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_pos : 0 < x₀ 0)
    (hdy : 0 < x₀ 1 - x₀ 2 - R)
    (hcone : Real.sqrt (1 - α ^ 2) * x₀ 0 ≤ α * (x₀ 1 - x₀ 2 - R))
    {ψ₁ : ℝ} (hψ₁ : ψ₁ ∈ Icc (case3HeadingLo α R x₀) (case3HeadingHi α R x₀)) :
    x₀ 0 * (1 - α * Real.sin ψ₁) + α * (x₀ 1 - x₀ 2 - R) * Real.cos ψ₁ ≤ 0 ∧
      (x₀ 0 * (1 - α * Real.sin ψ₁) + α * (x₀ 1 - x₀ 2 - R) * Real.cos ψ₁ = 0 →
        ψ₁ = case3HeadingLo α R x₀ ∨ ψ₁ = case3HeadingHi α R x₀) := by
  obtain ⟨hr_pos, _, hsin_xi, _, hsin_le⟩ :=
    case3_geom_props hα₀ hα₁ hx₀_pos.le hdy hcone
  set xi := case3AngleXi R x₀
  set γ := Real.arcsin (Real.sin xi / α)
  set θ := ψ₁ - Real.pi / 2 + xi
  have hdiv_nonneg : 0 ≤ Real.sin xi / α :=
    div_nonneg (by rw [hsin_xi]; exact (div_pos hx₀_pos hr_pos).le) hα₀.le
  have hsin_γ : Real.sin γ = Real.sin xi / α :=
    Real.sin_arcsin (by linarith) ((div_le_one hα₀).mpr hsin_le)
  have hγ_nonneg : 0 ≤ γ := Real.arcsin_nonneg.mpr hdiv_nonneg
  have hγ_le_pi2 : γ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hθ_lo : γ ≤ θ := by dsimp [θ, γ]; linarith [hψ₁.1, case3HeadingLo_def α R x₀]
  have hθ_hi : θ ≤ Real.pi - γ := by dsimp [θ, γ]; linarith [hψ₁.2, case3HeadingHi_def α R x₀]
  have hsin_θ_ge : Real.sin xi / α ≤ Real.sin θ := by
    rw [← hsin_γ]
    rcases le_total θ (Real.pi / 2) with hle | hge
    · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hγ_le_pi2⟩ ⟨by linarith, hle⟩ hθ_lo
    · rw [← Real.sin_pi_sub θ]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, hγ_le_pi2⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  rw [case3_horiz_residual_state hα₀ hα₁ hx₀_pos.le hdy hcone ψ₁]
  refine ⟨?_, ?_⟩
  · have hneg : Real.sin xi - α * Real.sin θ ≤ 0 := by
      have := (div_le_iff₀ hα₀).mp hsin_θ_ge
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hr_pos.le hneg
  · intro hmul0
    have h4 := (mul_eq_zero.mp hmul0).resolve_left hr_pos.ne'
    have hsin_θ : Real.sin θ = Real.sin xi / α := by
      rw [eq_div_iff hα₀.ne']; linarith
    rcases le_total θ (Real.pi / 2) with hθ_le | hθ_ge
    · have hθ_eq_γ : θ = γ := Real.strictMonoOn_sin.injOn
        ⟨by linarith, hθ_le⟩ ⟨by linarith, hγ_le_pi2⟩ (hsin_θ.trans hsin_γ.symm)
      left; rw [case3HeadingLo_def]; dsimp [θ, xi, γ] at hθ_eq_γ ⊢; linarith
    · have hθ_eq : Real.pi - θ = γ := Real.strictMonoOn_sin.injOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, hγ_le_pi2⟩
        (by rw [Real.sin_pi_sub, hsin_θ, hsin_γ])
      right; rw [case3HeadingHi_def]; dsimp [θ, xi, γ] at hθ_eq ⊢; linarith

/-- **Converse Endpoint Characterization**: when `0 < x₀ 0` and `x₀ ∈ regionB3 α R` lies outside
the observation disk, a constant Phase-I heading in `[case3HeadingLo α R x₀, case3HeadingHi α R x₀]`
brings the observer onto the target's `y`-axis at `case3ApproachTime α R x₀ ψ₁` if and only if `ψ₁`
is one of the two endpoints `case3HeadingLo α R x₀` or `case3HeadingHi α R x₀`. -/
theorem eq_case3Heading_endpoints_of_rollout_zero {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_pos : 0 < x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R)
    {ψ₁ : ℝ} (hψ₁ : ψ₁ ∈ Icc (case3HeadingLo α R x₀) (case3HeadingHi α R x₀))
    (hx_zero : surveillanceRollout α x₀ 0 ψ₁ (case3ApproachTime α R x₀ ψ₁) 0 = 0) :
    ψ₁ = case3HeadingLo α R x₀ ∨ ψ₁ = case3HeadingHi α R x₀ := by
  obtain ⟨hcone, hdy⟩ := bottom_cone_of_mem_regionB3 hα₀ hα₁ hR hx₀_pos.le hesc hB3
  have hden_pos : 0 < 1 - α * Real.sin ψ₁ := pos_one_sub_alpha_mul_sin hα₀.le hα₁ ψ₁
  rw [surveillanceRollout_apply_zero, sub_zero, case3ApproachTime_def] at hx_zero
  have hlin : x₀ 0 * (1 - α * Real.sin ψ₁) + α * (x₀ 1 - x₀ 2 - R) * Real.cos ψ₁ = 0 := by
    have : (x₀ 0 * (1 - α * Real.sin ψ₁) + α * (x₀ 1 - x₀ 2 - R) * Real.cos ψ₁) /
        (1 - α * Real.sin ψ₁) = 0 := by
      rw [← hx_zero]; field_simp [hden_pos.ne']
    exact (div_eq_zero_iff.mp this).resolve_right hden_pos.ne'
  exact (case3_sin_theta_props hα₀ hα₁ hx₀_pos hdy hcone hψ₁).2 hlin

/-! ### Full-interval two-stage intercept-then-align optimality -/

/-- For `0 < x₀ 0` and `x₀ ∈ regionB3 α R` outside the observation disk, every heading
`ψ₁ ∈ [case3HeadingLo α R x₀, case3HeadingHi α R x₀]` lies strictly in `(π / 2, 3π / 2)`, hence has
`cos ψ₁ < 0` (the observer moves strictly leftward toward the target's `y`-axis). -/
theorem cos_neg_of_mem_case3_Icc {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_pos : 0 < x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R)
    {ψ₁ : ℝ} (hψ₁ : ψ₁ ∈ Icc (case3HeadingLo α R x₀) (case3HeadingHi α R x₀)) :
    Real.cos ψ₁ < 0 := by
  obtain ⟨hcone, hdy⟩ := bottom_cone_of_mem_regionB3 hα₀ hα₁ hR hx₀_pos.le hesc hB3
  obtain ⟨hr_pos, hxi_mem, hsin_xi, -, hsin_le⟩ :=
    case3_geom_props hα₀ hα₁ hx₀_pos.le hdy hcone
  set xi := case3AngleXi R x₀
  set γ := Real.arcsin (Real.sin xi / α)
  have hsin_xi_pos : 0 < Real.sin xi := by rw [hsin_xi]; exact div_pos hx₀_pos hr_pos
  have hxi_pos : 0 < xi := hxi_mem.1.lt_of_ne' fun h0 ↦ by
    rw [h0, Real.sin_zero] at hsin_xi_pos; exact lt_irrefl 0 hsin_xi_pos
  have hsin_lt : Real.sin xi < Real.sin xi / α := by rw [lt_div_iff₀ hα₀]; nlinarith
  have hdiv_nonneg : 0 ≤ Real.sin xi / α := div_nonneg hsin_xi_pos.le hα₀.le
  have hsin_γ : Real.sin γ = Real.sin xi / α :=
    Real.sin_arcsin (by linarith) ((div_le_one hα₀).mpr hsin_le)
  have hxi_lt_γ : xi < γ := by
    by_contra! hge
    have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      ⟨by linarith [Real.pi_pos], hxi_mem.2.le⟩ hge
    linarith [hsin_γ]
  have hlo_gt : Real.pi / 2 < case3HeadingLo α R x₀ := by
    rw [case3HeadingLo_def]; dsimp [xi, γ] at hxi_lt_γ; linarith
  have hhi_lt : case3HeadingHi α R x₀ < 3 * Real.pi / 2 := by
    rw [case3HeadingHi_def]; have hγ_pos : 0 < γ := hxi_pos.trans hxi_lt_γ
    dsimp [xi, γ] at hxi_pos hγ_pos; linarith
  have hcos_pos : 0 < Real.cos (ψ₁ - Real.pi) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hψ₁.1], by linarith [hψ₁.2]⟩
  rw [Real.cos_sub_pi] at hcos_pos
  linarith

/-- **Full-Interval Two-Stage Intercept-Then-Align Optimality**: for any initial state
`x₀ ∈ regionB3 α R` outside the observation disk with `0 < x₀ 0` (`0 < α < 1`, `0 < R`) and any
heading `ψ₁ ∈ [case3HeadingLo α R x₀, case3HeadingHi α R x₀]`, flying constant heading `ψ₁` up to
axis-interception time `t_axis = case3AxisTime α x₀ ψ₁ > 0` and then switching to due north
`ψ = π / 2` initiates zero-bearing contact at `t₂ = case3AlignContactTime α R x₀ ψ₁ ≥ t_axis` and
maintains observation throughout `[t₂, t₂ + maxObservationTime α R]`, attaining the maximum
possible observation duration `maxObservationTime α R = optimalObservationTime α R x₀`. -/
theorem twoStage_heading_optimal_of_mem_regionB3_Icc {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_pos : 0 < x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R)
    {ψ₁ : ℝ} (hψ₁ : ψ₁ ∈ Icc (case3HeadingLo α R x₀) (case3HeadingHi α R x₀)) :
    let t_axis := case3AxisTime α x₀ ψ₁
    let t₂ := case3AlignContactTime α R x₀ ψ₁
    let t_f := t₂ + maxObservationTime α R
    let x := surveillanceTwoStageRollout α x₀ 0 t_axis ψ₁ (Real.pi / 2)
    0 < t_axis ∧
      t_axis ≤ t₂ ∧
      x t_axis 0 = 0 ∧
      x t₂ 0 = 0 ∧
      x t₂ 1 - x t₂ 2 = R ∧
      targetObserverBearing (x t₂) = 0 ∧
      IsSurveillanceTrajectoryOn α x (fun t ↦ if t ≤ t_axis then ψ₁ else Real.pi / 2) 0 t_f ∧
      (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) ∧
      t_f - t₂ = maxObservationTime α R ∧
      t_f - t₂ = optimalObservationTime α R x₀ := by
  dsimp only
  obtain ⟨hcone, hdy⟩ := bottom_cone_of_mem_regionB3 hα₀ hα₁ hR hx₀_pos.le hesc hB3
  have hcos_neg : Real.cos ψ₁ < 0 :=
    cos_neg_of_mem_case3_Icc hα₀ hα₁ hR hx₀_pos hesc hB3 hψ₁
  set t_axis := case3AxisTime α x₀ ψ₁
  have ht_axis_pos : 0 < t_axis := by
    dsimp [t_axis]; rw [case3AxisTime_def]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos hx₀_pos) (mul_neg_of_pos_of_neg hα₀ hcos_neg)
  have ht_axis_mul : t_axis * (α * Real.cos ψ₁) = -x₀ 0 := by
    dsimp [t_axis]; rw [case3AxisTime_def]
    exact div_mul_cancel₀ (-x₀ 0) (mul_ne_zero hα₀.ne' hcos_neg.ne)
  set dx := x₀ 0
  set dy := x₀ 1 - x₀ 2 - R
  have hkey_ineq : dx * (1 - α * Real.sin ψ₁) + α * dy * Real.cos ψ₁ ≤ 0 :=
    (case3_sin_theta_props hα₀ hα₁ hx₀_pos hdy hcone hψ₁).1
  set t₂ := case3AlignContactTime α R x₀ ψ₁
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have ht_axis_le_t₂ : t_axis ≤ t₂ := by
    have hdiff : t₂ - t_axis =
        (dx * (1 - α * Real.sin ψ₁) + α * dy * Real.cos ψ₁) /
          (α * Real.cos ψ₁ * (1 - α)) := by
      dsimp [t₂, t_axis, dx, dy]
      rw [case3AlignContactTime_def, case3AxisTime_def]
      field_simp [hα₀.ne', hcos_neg.ne, h1α_pos.ne']
      ring
    have hden_neg : α * Real.cos ψ₁ * (1 - α) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα₀ hcos_neg) h1α_pos
    have hnonneg : 0 ≤ t₂ - t_axis := by
      rw [hdiff]
      exact div_nonneg_of_nonpos hkey_ineq hden_neg.le
    linarith
  set x := surveillanceTwoStageRollout α x₀ 0 t_axis ψ₁ (Real.pi / 2)
  have hx_axis : x t_axis = surveillanceRollout α x₀ 0 ψ₁ t_axis :=
    surveillanceTwoStageRollout_of_le α x₀ 0 t_axis ψ₁ (Real.pi / 2) le_rfl
  have hx_axis_0 : x t_axis 0 = 0 := by
    rw [hx_axis, surveillanceRollout_apply_zero, sub_zero, ht_axis_mul, add_neg_cancel]
  have hx_t₂ : x t₂ = surveillanceRollout α (surveillanceRollout α x₀ 0 ψ₁ t_axis) t_axis
      (Real.pi / 2) t₂ :=
    surveillanceTwoStageRollout_of_ge α x₀ 0 t_axis ψ₁ (Real.pi / 2) ht_axis_le_t₂
  have hx_t₂_0 : x t₂ 0 = 0 := by
    rw [hx_t₂, surveillanceRollout_apply_zero, Real.cos_pi_div_two, mul_zero, mul_zero, add_zero,
      ← hx_axis, hx_axis_0]
  have hx_t₂_12 : x t₂ 1 - x t₂ 2 = R := by
    rw [hx_t₂, surveillanceRollout_apply_one, surveillanceRollout_apply_two, Real.sin_pi_div_two,
      mul_one, surveillanceRollout_apply_one, surveillanceRollout_apply_two, sub_zero]
    have ht₂_eq : (t₂ - t_axis) * (1 - α) =
        dy + t_axis * (α * Real.sin ψ₁ - 1) := by
      dsimp [t₂, dy]
      rw [case3AlignContactTime_def]
      field_simp [h1α_pos.ne']
      ring
    dsimp [dy] at ht₂_eq
    linarith
  have hbear0 : targetObserverBearing (x t₂) = 0 := by
    rw [targetObserverBearing_def, hx_t₂_0, hx_t₂_12, planarBearing_zero_pos hR]
  have hbdy_t₂ : dist (observerPos (x t₂)) (targetPos (x t₂)) = R := by
    have hsq : dist (observerPos (x t₂)) (targetPos (x t₂)) ^ 2 = R ^ 2 := by
      rw [dist_observerPos_targetPos_sq, hx_t₂_0, hx_t₂_12]
      ring
    exact (sq_eq_sq₀ dist_nonneg hR.le).mp hsq
  set t_f := t₂ + maxObservationTime α R
  have ht₂_le_tf : t₂ ≤ t_f := le_add_of_nonneg_right (maxObservationTime_pos hα₁ hR).le
  have htraj : IsSurveillanceTrajectoryOn α x
      (fun t ↦ if t ≤ t_axis then ψ₁ else Real.pi / 2) 0 t_f :=
    isSurveillanceTrajectoryOn_surveillanceTwoStageRollout α x₀ ψ₁ (Real.pi / 2) ht_axis_pos.le
      (ht_axis_le_t₂.trans ht₂_le_tf)
  have hobs_phase2 : ∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R := by
    intro t ht
    have hxt_eq : x t = surveillanceRollout α (x t₂) t₂
        (optimalHeadingPhase2 α (targetObserverBearing (x t₂))) t := by
      rw [hbear0, optimalHeadingPhase2_zero, hx_t₂]
      dsimp only [x]
      rw [surveillanceTwoStageRollout_of_ge α x₀ 0 t_axis ψ₁ (Real.pi / 2)
        (ht_axis_le_t₂.trans ht.1)]
      simp only [surveillanceRollout_def]
      have hdt : t - t_axis = (t₂ - t_axis) + (t - t₂) := by ring
      rw [hdt, add_smul]
      abel
    rw [hxt_eq]
    refine surveillanceRollout_optimalHeadingPhase2_mem_observationSet hα₀ hα₁ hR hbdy_t₂ t₂ t ?_
    rwa [hbear0, phase2ObservationTime_zero hα₀.le hα₁ hR.le]
  have hsub : t_f - t₂ = maxObservationTime α R := add_sub_cancel_left _ _
  refine ⟨ht_axis_pos, ht_axis_le_t₂, hx_axis_0, hx_t₂_0, hx_t₂_12, hbear0, htraj, hobs_phase2,
    hsub, ?_⟩
  rw [hsub, (mem_regionB3_iff.mp hB3).symm]

end Papers.arxiv_2209_11289
end
