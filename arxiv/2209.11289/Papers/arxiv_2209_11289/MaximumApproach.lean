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

public import Papers.arxiv_2209_11289.ObservationOptimality

import Mathlib.Topology.Order.IntermediateValue

/-!
# Phase-I Maximum-Observation Region (Case 3): Angles, Timing, and Decision-Cone Bounds

This module formalizes the angular and timing definitions and decision-cone domain bounds of
Section IV-B Case 3 of
`arXiv:2209.11289v1` on the maximum-observation region `ℬ₃` (`regionB3 α R`).

## Main declarations

- `Papers.arxiv_2209_11289.case3AngleXi`, `Papers.arxiv_2209_11289.case3HeadingLo`,
  `Papers.arxiv_2209_11289.case3HeadingHi`, `Papers.arxiv_2209_11289.case3ApproachTime`,
  `Papers.arxiv_2209_11289.case3AxisTime`, `Papers.arxiv_2209_11289.case3AlignContactTime`:
  bottom-point elevation angle `ξ`, bounding Phase-I headings `ψ_lo` and `ψ_hi`, single-heading
  boundary approach time, and interior-heading axis-interception and alignment-contact times.
- `Papers.arxiv_2209_11289.bottom_cone_of_mem_regionB3`,
  `Papers.arxiv_2209_11289.case3AngleXi_mem_Ico`,
  `Papers.arxiv_2209_11289.sin_case3AngleXi_le_alpha`,
  `Papers.arxiv_2209_11289.case3HeadingLo_le_case3HeadingHi`,
  `Papers.arxiv_2209_11289.pos_one_sub_alpha_mul_sin`,
  `Papers.arxiv_2209_11289.case3ApproachTime_pos`: decision-cone extraction from `regionB3 α R`
  and non-saturation, interval nonemptiness, and strict approach-time positivity.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{lma:heading_phase1_case3}`, `\label{eq:xi}`:
  `case3AngleXi`, `case3HeadingLo`, `case3HeadingHi`, `bottom_cone_of_mem_regionB3`,
  `case3AngleXi_mem_Ico`, `sin_case3AngleXi_le_alpha`, `case3HeadingLo_le_case3HeadingHi`.
- `\label{lma:approachTime3}`, `\label{eq:approachTime3}`: `case3ApproachTime`,
  `pos_one_sub_alpha_mul_sin`, `case3ApproachTime_pos`, `case3AxisTime`,
  `case3AlignContactTime`.

## Formalization Notes

None in this module; see `Papers/arxiv_2209_11289/MaximumApproachOptimality.lean` and
`README.md#formalization-notes` regarding single constant headings versus two-stage
intercept-then-align maneuvers on interior headings in `(case3HeadingLo, case3HeadingHi)`.
-/

public section

namespace Papers.arxiv_2209_11289

open MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Case 3 angles, heading interval bounds, and approach-time formulas -/

/-- Elevation angle `ξ = arcsin(x_O / √(x_O² + (y_O - y_T - R)²))` of the observation-disk bottom
point `(x_O, y_O - R)` relative to the target `(0, y_T)` measured from the `+y`-axis. -/
noncomputable def case3AngleXi (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin (x₀ 0 / Real.sqrt (x₀ 0 ^ 2 + (x₀ 1 - x₀ 2 - R) ^ 2))

/-- Definitional formula for `case3AngleXi`. -/
lemma case3AngleXi_def (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case3AngleXi R x₀ = Real.arcsin (x₀ 0 / Real.sqrt (x₀ 0 ^ 2 + (x₀ 1 - x₀ 2 - R) ^ 2)) := by
  rfl

@[simp, grind =]
lemma case3AngleXi_target_zero (R : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₂ : x₀ 2 = 0) :
    case3AngleXi R x₀ = Real.arcsin (x₀ 0 / Real.sqrt (x₀ 0 ^ 2 + (x₀ 1 - R) ^ 2)) := by
  simp [case3AngleXi_def, hx₂]

/-- Lower endpoint `π / 2 - ξ + arcsin(sin ξ / α)` of the Case 3 optimal heading interval. -/
noncomputable def case3HeadingLo (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.pi / 2 - case3AngleXi R x₀ + Real.arcsin (Real.sin (case3AngleXi R x₀) / α)

/-- Definitional formula for `case3HeadingLo`. -/
lemma case3HeadingLo_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case3HeadingLo α R x₀ =
      Real.pi / 2 - case3AngleXi R x₀ + Real.arcsin (Real.sin (case3AngleXi R x₀) / α) := by
  rfl

/-- Upper endpoint `3π / 2 - ξ - arcsin(sin ξ / α)` of the Case 3 optimal heading interval. -/
noncomputable def case3HeadingHi (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  3 * Real.pi / 2 - case3AngleXi R x₀ - Real.arcsin (Real.sin (case3AngleXi R x₀) / α)

/-- Definitional formula for `case3HeadingHi`. -/
lemma case3HeadingHi_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case3HeadingHi α R x₀ =
      3 * Real.pi / 2 - case3AngleXi R x₀ - Real.arcsin (Real.sin (case3AngleXi R x₀) / α) := by
  rfl

/-- Case 3 boundary Phase-I approach time `(y_O - y_T - R) / (1 - α sin ψ)`. -/
noncomputable def case3ApproachTime (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) : ℝ :=
  (x₀ 1 - x₀ 2 - R) / (1 - α * Real.sin ψ)

/-- Definitional formula for `case3ApproachTime`. -/
lemma case3ApproachTime_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    case3ApproachTime α R x₀ ψ = (x₀ 1 - x₀ 2 - R) / (1 - α * Real.sin ψ) := by
  rfl

/-- Specialization of `case3ApproachTime` to initial target coordinate `y_T(0) = 0`. -/
lemma case3ApproachTime_target_zero (α R : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₂ : x₀ 2 = 0) (ψ : ℝ) :
    case3ApproachTime α R x₀ ψ = (x₀ 1 - R) / (1 - α * Real.sin ψ) := by
  simp [case3ApproachTime_def, hx₂]

/-- Time `t_axis = -x_O / (α cos ψ₁)` at which an observer flying constant heading `ψ₁` reaches the
target's `y`-axis `x = 0`. -/
noncomputable def case3AxisTime (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (ψ₁ : ℝ) : ℝ :=
  -x₀ 0 / (α * Real.cos ψ₁)

/-- Definitional formula for `case3AxisTime`. -/
lemma case3AxisTime_def (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (ψ₁ : ℝ) :
    case3AxisTime α x₀ ψ₁ = -x₀ 0 / (α * Real.cos ψ₁) := by
  rfl

/-- Contact time `t₂ = ((y_O - y_T - R) + α t_axis (sin ψ₁ - 1)) / (1 - α)` at which the target
catches up with the bottom of the observation disk when the observer aligns to `ψ = π / 2` after
reaching the `y`-axis at `case3AxisTime α x₀ ψ₁`. -/
noncomputable def case3AlignContactTime (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (ψ₁ : ℝ) : ℝ :=
  ((x₀ 1 - x₀ 2 - R) + α * case3AxisTime α x₀ ψ₁ * (Real.sin ψ₁ - 1)) / (1 - α)

/-- Definitional formula for `case3AlignContactTime`. -/
lemma case3AlignContactTime_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (ψ₁ : ℝ) :
    case3AlignContactTime α R x₀ ψ₁ =
      ((x₀ 1 - x₀ 2 - R) + α * case3AxisTime α x₀ ψ₁ * (Real.sin ψ₁ - 1)) / (1 - α) := by
  rfl

/-! ### Decision-cone extraction and well-posedness on `regionB3` -/

private lemma continuous_observer_target_dist :
    Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ dist (observerPos y) (targetPos y)) := by
  have hsq : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (y 0) ^ 2 + (y 1 - y 2) ^ 2) := by
    have c0 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous
    have c1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    have c2 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact (c0.pow 2).add ((c1.sub c2).pow 2)
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ dist (observerPos y) (targetPos y)) =
      fun y ↦ Real.sqrt ((y 0) ^ 2 + (y 1 - y 2) ^ 2) := by
    ext y
    rw [← dist_observerPos_targetPos_sq, Real.sqrt_sq dist_nonneg]
  rw [heq]
  exact Real.continuous_sqrt.comp hsq

private lemma cone_of_ray_intercept {α t zx zy : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (ht : 0 < t)
    (hineq : zx ^ 2 + (t - zy) ^ 2 ≤ (α * t) ^ 2) :
    0 ≤ zy ∧ Real.sqrt (1 - α ^ 2) * |zx| ≤ α * zy := by
  have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
  have hexpand : (1 - α ^ 2) * t ^ 2 + zx ^ 2 + zy ^ 2 ≤ 2 * t * zy := by
    linarith [hineq, show (t - zy) ^ 2 = t ^ 2 - 2 * t * zy + zy ^ 2 by ring,
      show (α * t) ^ 2 = α ^ 2 * t ^ 2 by ring]
  have hzy : 0 ≤ zy := by
    have hpos : 0 < (1 - α ^ 2) * t ^ 2 + zx ^ 2 + zy ^ 2 :=
      add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos h1α2 (sq_pos_of_pos ht)) (sq_nonneg _))
        (sq_nonneg _)
    have h2t : 0 < 2 * t * zy := hpos.trans_le hexpand
    exact le_of_lt (pos_of_mul_pos_right h2t (by positivity))
  refine ⟨hzy, ?_⟩
  have hcomp : (1 - α ^ 2) * zx ^ 2 + ((1 - α ^ 2) * t - zy) ^ 2 - α ^ 2 * zy ^ 2 =
      (1 - α ^ 2) * (zx ^ 2 + (t - zy) ^ 2 - (α * t) ^ 2) := by ring
  have hle0 : (1 - α ^ 2) * zx ^ 2 + ((1 - α ^ 2) * t - zy) ^ 2 - α ^ 2 * zy ^ 2 ≤ 0 := by
    rw [hcomp]
    exact mul_nonpos_of_nonneg_of_nonpos h1α2.le (sub_nonpos.mpr hineq)
  have hsq_le : (Real.sqrt (1 - α ^ 2) * |zx|) ^ 2 ≤ (α * zy) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1α2.le, sq_abs, mul_pow]
    linarith [sq_nonneg ((1 - α ^ 2) * t - zy)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le

private lemma radius_slack_lower_bound {α R gap u0 u1 : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hgap : 0 < gap)
    (hu_sq : u0 ^ 2 + u1 ^ 2 = R ^ 2)
    (hgap_le : gap ≤ α * (R - u1) + Real.sqrt (1 - α ^ 2) * |u0|) :
    min R ((gap / 2) ^ 2 / (2 * R + 1)) ≤ R - u1 := by
  set δ := min R ((gap / 2) ^ 2 / (2 * R + 1))
  set w := R - u1
  have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
  have hu1_abs : |u1| ≤ R := by
    rw [← sq_le_sq₀ (abs_nonneg _) hR.le, sq_abs]
    linarith [sq_nonneg u0]
  have hw_nonneg : 0 ≤ w := by linarith [(abs_le.mp hu1_abs).2]
  have hu0_sq : u0 ^ 2 ≤ 2 * R * w := by
    have h1 : u0 ^ 2 = (R + u1) * w := by dsimp [w]; linarith [hu_sq]
    have h2 : R + u1 ≤ 2 * R := by linarith [(abs_le.mp hu1_abs).2]
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 hw_nonneg
  by_contra! hw_lt
  have hw_lt_frac : w < (gap / 2) ^ 2 / (2 * R + 1) := hw_lt.trans_le (min_le_right _ _)
  have hw_prod : w * (2 * R + 1) < (gap / 2) ^ 2 :=
    (lt_div_iff₀ (by positivity : 0 < 2 * R + 1)).mp hw_lt_frac
  have hαw_lt : α * w < gap / 2 := by
    have hw_lt_R : w < R := hw_lt.trans_le (min_le_left _ _)
    have hw_sq : w ^ 2 < (gap / 2) ^ 2 := by
      have hle : w ^ 2 ≤ w * (2 * R + 1) := by
        have h1 : w ≤ 2 * R + 1 := by linarith
        rw [sq]
        exact mul_le_mul_of_nonneg_left h1 hw_nonneg
      exact hle.trans_lt hw_prod
    have hw_lt_gap2 : w < gap / 2 := (sq_lt_sq₀ hw_nonneg (by linarith)).mp hw_sq
    have hαw_le_w : α * w ≤ w := by
      have : α * w ≤ 1 * w := mul_le_mul_of_nonneg_right hα₁.le hw_nonneg
      linarith
    exact hαw_le_w.trans_lt hw_lt_gap2
  have hu0_lt : Real.sqrt (1 - α ^ 2) * |u0| < gap / 2 := by
    have hsq : (Real.sqrt (1 - α ^ 2) * |u0|) ^ 2 < (gap / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1α2.le, sq_abs]
      have h1 : (1 - α ^ 2) * u0 ^ 2 ≤ u0 ^ 2 := by
        have : 1 - α ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (sq_nonneg _) this
      have h2 : 2 * R * w ≤ w * (2 * R + 1) := by linarith
      exact (h1.trans (hu0_sq.trans h2)).trans_lt hw_prod
    exact (sq_lt_sq₀ (by positivity) (by linarith)).mp hsq
  linarith

private lemma achievable_duration_le_of_cone_gap {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hlt : α * (x₀ 1 - x₀ 2 - R) < Real.sqrt (1 - α ^ 2) * x₀ 0)
    {d : ℝ} (hd : d ∈ achievableObservationDurations α R x₀) :
    let gap := Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2 - R)
    let δ := min R ((gap / 2) ^ 2 / (2 * R + 1))
    d ≤ maxObservationTime α R - 2 * δ / (1 - α ^ 2) := by
  dsimp only
  set dx := x₀ 0
  set dy := x₀ 1 - x₀ 2 - R
  set gap := Real.sqrt (1 - α ^ 2) * dx - α * dy
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  set δ := min R ((gap / 2) ^ 2 / (2 * R + 1))
  have hδ_le_R : δ ≤ R := min_le_left _ _
  have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
  set B := maxObservationTime α R - 2 * δ / (1 - α ^ 2)
  have hB_nonneg : 0 ≤ B := by
    rw [show B = 2 * ((R - δ) + α * R) / (1 - α ^ 2) by
      dsimp [B]; rw [maxObservationTime_def]
      field_simp [sub_ne_zero.mpr hα₁.ne', h1α2.ne']; ring]
    exact div_nonneg (by linarith [mul_nonneg hα₀.le hR.le]) h1α2.le
  obtain ⟨t₂, t_f, x, ψ, ht₂, ht₂f, rfl, hx_init, htraj, hobs⟩ :=
    mem_achievableObservationDurations_iff.mp hd
  have hcont_dist : ContinuousOn (fun t ↦ dist (observerPos (x t)) (targetPos (x t))) (Icc 0 t₂) :=
    continuous_observer_target_dist.comp_continuousOn
      (htraj.continuousOn.mono (Icc_subset_Icc_right ht₂f))
  have hd0 : R < dist (observerPos (x 0)) (targetPos (x 0)) := by rwa [hx_init]
  have hd2 : dist (observerPos (x t₂)) (targetPos (x t₂)) ≤ R :=
    mem_surveillanceObservationSet_iff.mp (hobs t₂ ⟨le_rfl, ht₂f⟩)
  obtain ⟨t_e, hte_Icc, hte_dist⟩ := intermediate_value_Icc' ht₂ hcont_dist ⟨hd2, hd0.le⟩
  dsimp only at hte_dist
  have hte_pos : 0 < t_e := hte_Icc.1.lt_of_ne' fun h0 ↦ by subst h0; linarith
  set u0 := x t_e 0
  set u1 := x t_e 1 - x t_e 2
  have hu_sq : u0 ^ 2 + u1 ^ 2 = R ^ 2 := by rw [← dist_observerPos_targetPos_sq, hte_dist]
  have hxte2 : x t_e 2 = x₀ 2 + t_e := by
    have h := htraj.target_coord_eq ⟨hte_Icc.1, hte_Icc.2.trans ht₂f⟩
    rw [hx_init] at h; linarith
  have hz_ineq : (dx - u0) ^ 2 + (t_e - (x₀ 1 - x₀ 2 - u1)) ^ 2 ≤ (α * t_e) ^ 2 := by
    have hd_le := htraj.dist_observerPos_le_of_mem hα₀.le
      ⟨le_rfl, ht₂.trans ht₂f⟩ ⟨hte_Icc.1, hte_Icc.2.trans ht₂f⟩ hte_Icc.1
    rw [hx_init, sub_zero] at hd_le
    have hsq := (sq_le_sq₀ dist_nonneg (by positivity)).mpr hd_le
    rw [observerPos_def, observerPos_def, dist_planarPoint_sq] at hsq
    have h1 : (x t_e 0 - dx) ^ 2 = (dx - u0) ^ 2 := by dsimp [u0]; ring
    have h2 : x t_e 1 - x₀ 1 = t_e - (x₀ 1 - x₀ 2 - u1) := by dsimp [u1]; linarith [hxte2]
    rwa [h1, h2] at hsq
  obtain ⟨_, hdisc⟩ := cone_of_ray_intercept hα₀ hα₁ hte_pos hz_ineq
  have hzx_lb : dx - |u0| ≤ |dx - u0| := by
    simpa [abs_of_nonneg hx₀_nonneg] using abs_sub_abs_le_abs_sub dx u0
  have hgap_le : gap ≤ α * (R - u1) + Real.sqrt (1 - α ^ 2) * |u0| := by
    have hmul := mul_le_mul_of_nonneg_left hzx_lb (Real.sqrt_nonneg (1 - α ^ 2))
    have hzy_eq : x₀ 1 - x₀ 2 - u1 = dy + (R - u1) := by dsimp [dy]; ring
    dsimp [gap]; linarith
  have hw_ge_δ : δ ≤ R - u1 := radius_slack_lower_bound hα₀ hα₁ hR hgap_pos hu_sq hgap_le
  have hphase2 := (observationDuration_le_phase2ObservationTime hα₀ hα₁ hR
    (hte_Icc.2.trans ht₂f) hte_dist (htraj.mono hte_Icc.1 (hte_Icc.2.trans ht₂f) le_rfl) rfl
    (hobs t_f ⟨ht₂f, le_rfl⟩)).1
  have hform_le_B : phase2ObservationFormula α R (targetObserverBearing (x t_e)) ≤ B := by
    rw [phase2ObservationFormula_def, cos_targetObserverBearing hte_dist hR]
    dsimp [B]; rw [maxObservationTime_def]
    have hnum : 2 * R * (α + u1 / R) ≤ 2 * R * (α + 1) - 2 * δ := by
      have : 2 * R * (u1 / R) = 2 * u1 := by field_simp [hR.ne']
      linarith
    have hmax_eq : 2 * R / (1 - α) - 2 * δ / (1 - α ^ 2) =
        (2 * R * (α + 1) - 2 * δ) / (1 - α ^ 2) := by
      field_simp [sub_ne_zero.mpr hα₁.ne', h1α2.ne']; ring
    rw [hmax_eq]
    exact div_le_div_of_nonneg_right hnum h1α2.le
  rw [phase2ObservationTime_def] at hphase2
  linarith [hte_Icc.2, max_le hB_nonneg hform_le_B]

/-- Decision-cone inequalities extracted from `x₀ ∈ regionB3 α R` (`0 < α < 1`, `0 < R`,
`0 ≤ x₀ 0`, `R < dist (observerPos x₀) (targetPos x₀)`):
`√(1 - α²) x_O ≤ α (y_O - y_T - R)` and `0 < y_O - y_T - R`. -/
theorem bottom_cone_of_mem_regionB3 {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R) :
    Real.sqrt (1 - α ^ 2) * x₀ 0 ≤ α * (x₀ 1 - x₀ 2 - R) ∧ 0 < x₀ 1 - x₀ 2 - R := by
  set dx := x₀ 0
  set dy := x₀ 1 - x₀ 2 - R
  have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
  have hcone : Real.sqrt (1 - α ^ 2) * dx ≤ α * dy := by
    by_contra! hlt
    set gap := Real.sqrt (1 - α ^ 2) * dx - α * dy
    have hgap_pos : 0 < gap := sub_pos.mpr hlt
    set δ := min R ((gap / 2) ^ 2 / (2 * R + 1))
    have hδ_pos : 0 < δ := lt_min hR (div_pos (sq_pos_of_pos (by linarith)) (by positivity))
    have hδ_le_R : δ ≤ R := min_le_left _ _
    set B := maxObservationTime α R - 2 * δ / (1 - α ^ 2)
    have hB_lt : B < maxObservationTime α R := by
      linarith [div_pos (by linarith : 0 < 2 * δ) h1α2]
    have hB_nonneg : 0 ≤ B := by
      rw [show B = 2 * ((R - δ) + α * R) / (1 - α ^ 2) by
        dsimp [B]; rw [maxObservationTime_def]
        field_simp [sub_ne_zero.mpr hα₁.ne', h1α2.ne']; ring]
      exact div_nonneg (by linarith [mul_nonneg hα₀.le hR.le]) h1α2.le
    have hopt_le_B : optimalObservationTime α R x₀ ≤ B :=
      (optimalObservationTime_le_iff hα₀.le hα₁ hR.le hB_nonneg).mpr fun d hd ↦
        achievable_duration_le_of_cone_gap hα₀ hα₁ hR hx₀_nonneg hesc hlt hd
    rw [mem_regionB3_iff.mp hB3] at hopt_le_B
    linarith
  refine ⟨hcone, ?_⟩
  rcases hx₀_nonneg.eq_or_lt with hdx0 | hdx_pos
  · have hdy_nonneg : 0 ≤ dy := by
      have h0 : (0 : ℝ) = Real.sqrt (1 - α ^ 2) * dx := by rw [← hdx0, mul_zero]
      exact nonneg_of_mul_nonneg_right (by linarith [hcone]) hα₀
    have hsq_gt : R ^ 2 < dx ^ 2 + (dy + R) ^ 2 := by
      have hsq := (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
      rw [dist_observerPos_targetPos_sq, show x₀ 1 - x₀ 2 = dy + R by dsimp [dy]; ring] at hsq
      exact hsq
    rw [← hdx0] at hsq_gt
    nlinarith
  · exact pos_of_mul_pos_right
      ((mul_pos (Real.sqrt_pos.mpr h1α2) hdx_pos).trans_le hcone) hα₀.le

/-- Trigonometric and non-saturation properties of `case3AngleXi R x₀` whenever
`0 < y_O - y_T - R` and `√(1 - α²) x_O ≤ α (y_O - y_T - R)`. -/
theorem case3_geom_props {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀_nonneg : 0 ≤ x₀ 0)
    (hdy_pos : 0 < x₀ 1 - x₀ 2 - R)
    (hcone : Real.sqrt (1 - α ^ 2) * x₀ 0 ≤ α * (x₀ 1 - x₀ 2 - R)) :
    let r := Real.sqrt (x₀ 0 ^ 2 + (x₀ 1 - x₀ 2 - R) ^ 2)
    let xi := case3AngleXi R x₀
    0 < r ∧
      xi ∈ Ico 0 (Real.pi / 2) ∧
      Real.sin xi = x₀ 0 / r ∧
      Real.cos xi = (x₀ 1 - x₀ 2 - R) / r ∧
      Real.sin xi ≤ α := by
  dsimp only
  set dx := x₀ 0
  set dy := x₀ 1 - x₀ 2 - R
  set r := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hr_sq_pos : 0 < dx ^ 2 + dy ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hdy_pos)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
  have hr_sq : r ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt hr_sq_pos.le
  have hdx_lt_r : dx < r := by
    rw [← sq_lt_sq₀ hx₀_nonneg hr_pos.le, hr_sq]
    linarith [sq_pos_of_pos hdy_pos]
  have harg_nonneg : 0 ≤ dx / r := div_nonneg hx₀_nonneg hr_pos.le
  have harg_lt_one : dx / r < 1 := (div_lt_one hr_pos).mpr hdx_lt_r
  have hxi_nonneg : 0 ≤ case3AngleXi R x₀ := Real.arcsin_nonneg.mpr harg_nonneg
  have hxi_lt : case3AngleXi R x₀ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr harg_lt_one
  have hsin_xi : Real.sin (case3AngleXi R x₀) = dx / r :=
    Real.sin_arcsin (by linarith) harg_lt_one.le
  have hcos_xi : Real.cos (case3AngleXi R x₀) = dy / r := by
    rw [case3AngleXi_def, Real.cos_arcsin]
    have hrad : 1 - (dx / r) ^ 2 = (dy / r) ^ 2 := by
      rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hr_pos.ne'), hr_sq]
      ring
    rw [hrad, Real.sqrt_sq (div_pos hdy_pos hr_pos).le]
  have hsin_le : Real.sin (case3AngleXi R x₀) ≤ α := by
    rw [hsin_xi, div_le_iff₀ hr_pos]
    have hsq_cone : (1 - α ^ 2) * dx ^ 2 ≤ α ^ 2 * dy ^ 2 := by
      have h := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hcone
      rwa [mul_pow, Real.sq_sqrt (by nlinarith), mul_pow] at h
    have hdx_sq : dx ^ 2 ≤ (α * r) ^ 2 := by
      rw [mul_pow, hr_sq]
      linarith
    exact (sq_le_sq₀ hx₀_nonneg (by positivity)).mp hdx_sq
  exact ⟨hr_pos, ⟨hxi_nonneg, hxi_lt⟩, hsin_xi, hcos_xi, hsin_le⟩

/-- For any initial state `x₀ ∈ regionB3 α R` outside the observation disk with `0 ≤ x₀ 0`,
`case3AngleXi R x₀` lies in `[0, π / 2)`. -/
theorem case3AngleXi_mem_Ico {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R) :
    case3AngleXi R x₀ ∈ Ico 0 (Real.pi / 2) := by
  obtain ⟨hcone, hdy⟩ := bottom_cone_of_mem_regionB3 hα₀ hα₁ hR hx₀_nonneg hesc hB3
  exact (case3_geom_props hα₀ hα₁ hx₀_nonneg hdy hcone).2.1

/-- For any initial state `x₀ ∈ regionB3 α R` outside the observation disk with `0 ≤ x₀ 0`,
`sin (case3AngleXi R x₀) ≤ α`, guaranteeing that `arcsin (sin ξ / α)` is non-saturated. -/
theorem sin_case3AngleXi_le_alpha {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R) :
    Real.sin (case3AngleXi R x₀) ≤ α := by
  obtain ⟨hcone, hdy⟩ := bottom_cone_of_mem_regionB3 hα₀ hα₁ hR hx₀_nonneg hesc hB3
  exact (case3_geom_props hα₀ hα₁ hx₀_nonneg hdy hcone).2.2.2.2

/-- Nonemptiness (`case3HeadingLo α R x₀ ≤ case3HeadingHi α R x₀`) of the Case 3 interval. -/
theorem case3HeadingLo_le_case3HeadingHi (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case3HeadingLo α R x₀ ≤ case3HeadingHi α R x₀ := by
  have hγ_le : Real.arcsin (Real.sin (case3AngleXi R x₀) / α) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  rw [case3HeadingLo_def, case3HeadingHi_def]
  linarith

/-- Strict positivity `0 < 1 - α sin ψ` of the relative vertical closing rate for `0 ≤ α < 1`. -/
lemma pos_one_sub_alpha_mul_sin {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (ψ : ℝ) :
    0 < 1 - α * Real.sin ψ := by
  have hsin : Real.sin ψ ≤ 1 := Real.sin_le_one ψ
  nlinarith [Real.neg_one_le_sin ψ]

/-- Strict positivity of `case3ApproachTime α R x₀ ψ` on `regionB3 α R`. -/
theorem case3ApproachTime_pos {α R : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀_nonneg : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hB3 : x₀ ∈ regionB3 α R) (ψ : ℝ) :
    0 < case3ApproachTime α R x₀ ψ := by
  obtain ⟨_, hdy⟩ := bottom_cone_of_mem_regionB3 hα₀ hα₁ hR hx₀_nonneg hesc hB3
  exact div_pos hdy (pos_one_sub_alpha_mul_sin hα₀.le hα₁ ψ)

end Papers.arxiv_2209_11289
end
