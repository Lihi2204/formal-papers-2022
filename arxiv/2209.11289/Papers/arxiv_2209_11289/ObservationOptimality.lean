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

public import Papers.arxiv_2209_11289.ObservationPhase

/-!
# Phase II: Global Variational Optimality, Strict Disk Invariance, and Extremal Properties

This module formalizes Lemmas 1–5 of Section III (`Phase - II: Observation Phase`) of
`arXiv:2209.11289v1`, establishing the global Phase-II upper bound over all piecewise-`C¹`
surveillance trajectories, strict interior disk invariance of the optimal constant-heading rollout,
terminal boundary exit and post-horizon escape, monotonicity on `[-π, 0]` and `[0, π]`, exact
zero-observation bearing locus, and attainment of `maxObservationTime α R = 2R / (1 - α)`.

## Main declarations

- `Papers.arxiv_2209_11289.observationDuration_le_phase2ObservationTime`,
  `Papers.arxiv_2209_11289.surveillanceRollout_optimalHeadingPhase2_mem_observationSet`,
  `Papers.arxiv_2209_11289.surveillanceRollout_optimalHeadingPhase2_strict_invariance`,
  `Papers.arxiv_2209_11289.surveillanceRollout_optimalHeadingPhase2_terminal_boundary`,
  `Papers.arxiv_2209_11289.surveillanceRollout_optimalHeadingPhase2_escape_after`,
  `Papers.arxiv_2209_11289.phase2_optimal_heading_maximizes_observation`: global Phase-II upper
  bound, strict interior range invariance `dist(O(t), T(t)) < R` on `(t₂, t_f)`, terminal boundary
  exit, post-horizon escape, and global variational optimality of constant-heading rollout under
  `optimalHeadingPhase2`.
- `Papers.arxiv_2209_11289.strictMonoOn_phase2ObservationFormula_Icc_neg_pi_zero`,
  `Papers.arxiv_2209_11289.strictAntiOn_phase2ObservationFormula_Icc_zero_pi`,
  `Papers.arxiv_2209_11289.monotoneOn_phase2ObservationTime_Icc_neg_pi_zero`,
  `Papers.arxiv_2209_11289.antitoneOn_phase2ObservationTime_Icc_zero_pi`,
  `Papers.arxiv_2209_11289.phase2ObservationTime_lt_zero_of_ne_zero`,
  `Papers.arxiv_2209_11289.isMaxOn_phase2ObservationTime_zero`: monotonicity over `[-π, 0]` and
  `[0, π]` and strict global maximization at `λ = 0`.
- `Papers.arxiv_2209_11289.phase2ObservationTime_eq_zero_iff`,
  `Papers.arxiv_2209_11289.forall_observationDuration_eq_zero_iff_bearing_mem`,
  `Papers.arxiv_2209_11289.phase2ObservationFormula_zero`,
  `Papers.arxiv_2209_11289.phase2ObservationTime_zero`,
  `Papers.arxiv_2209_11289.phase2ObservationTime_le_maxObservationTime`,
  `Papers.arxiv_2209_11289.sSup_image_phase2ObservationTime`: exact zero-observation bearing
  locus `[arccos(-α), π] ∪ [-π, -arccos(-α)]` and attainment of `maxObservationTime α R`.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{lma:OptimalHeadingII}`: `observationDuration_le_phase2ObservationTime`,
  `phase2_optimal_heading_maximizes_observation`.
- `\label{lma:Invariance}`: `surveillanceRollout_optimalHeadingPhase2_mem_observationSet`,
  `surveillanceRollout_optimalHeadingPhase2_strict_invariance`,
  `surveillanceRollout_optimalHeadingPhase2_terminal_boundary`,
  `surveillanceRollout_optimalHeadingPhase2_escape_after`.
- `\label{lma:Observation}`: `strictMonoOn_phase2ObservationFormula_Icc_neg_pi_zero`,
  `strictAntiOn_phase2ObservationFormula_Icc_zero_pi`,
  `monotoneOn_phase2ObservationTime_Icc_neg_pi_zero`,
  `antitoneOn_phase2ObservationTime_Icc_zero_pi`, `isMaxOn_phase2ObservationTime_zero`,
  `phase2ObservationTime_lt_zero_of_ne_zero`.
- `\label{lma:ZeroTime}`: `phase2ObservationTime_eq_zero_iff`,
  `forall_observationDuration_eq_zero_iff_bearing_mem`.
- `\label{lma:maxPossible}`, `\label{eq:maxObservation}`: `phase2ObservationFormula_zero`,
  `phase2ObservationTime_zero`, `phase2ObservationTime_le_maxObservationTime`,
  `sSup_image_phase2ObservationTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Global Phase-II upper bound, strict disk invariance, and variational optimality -/

/-- **Global Phase-II Upper Bound**: along any piecewise-`C¹` surveillance trajectory `x` on
`[t₂, t_f]` starting on the contact circle `dist (observerPos x₂) (targetPos x₂) = R` (`0 < R`,
`0 < α < 1`) and ending inside the observation disk `x t_f ∈ surveillanceObservationSet R`:
1. `t_f - t₂ ≤ phase2ObservationTime α R (targetObserverBearing x₂)`, and
2. if `α + cos (targetObserverBearing x₂) ≤ 0`, then `t_f = t₂`. -/
theorem observationDuration_le_phase2ObservationTime {α R t₂ t_f : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (ht : t₂ ≤ t_f)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ}
    (htraj : IsSurveillanceTrajectoryOn α x ψ t₂ t_f)
    (hx₂ : x t₂ = x₂)
    (hobs_f : x t_f ∈ surveillanceObservationSet R) :
    t_f - t₂ ≤ phase2ObservationTime α R (targetObserverBearing x₂) ∧
      (α + Real.cos (targetObserverBearing x₂) ≤ 0 → t_f = t₂) := by
  set τ := t_f - t₂
  set lam := targetObserverBearing x₂
  have hτ_nonneg : 0 ≤ τ := sub_nonneg.mpr ht
  have hx0 : x₂ 0 = R * Real.sin lam := by
    have hs := sin_targetObserverBearing hbdy hR
    linarith [(eq_div_iff hR.ne').mp hs]
  have hxy : x₂ 1 - x₂ 2 = R * Real.cos lam := by
    have hc := cos_targetObserverBearing hbdy hR
    linarith [(eq_div_iff hR.ne').mp hc]
  have hxt_f_2 : x t_f 2 = x₂ 2 + τ := by
    have hsub := htraj.target_coord_sub
    rw [hx₂] at hsub
    linarith
  let M := observerPos x₂
  let Q := observerPos (x t_f)
  let S := targetPos (x t_f)
  have hMS_sq : dist M S ^ 2 = τ ^ 2 + R ^ 2 - 2 * R * τ * Real.cos lam := by
    dsimp only [M, S]
    rw [observerPos_def, targetPos_def, dist_planarPoint_sq, hxt_f_2, sub_zero]
    have hdiff : x₂ 1 - (x₂ 2 + τ) = R * Real.cos lam - τ := by linarith
    rw [hx0, hdiff]
    calc
      (R * Real.sin lam) ^ 2 + (R * Real.cos lam - τ) ^ 2 =
          R ^ 2 * (Real.sin lam ^ 2 + Real.cos lam ^ 2) + τ ^ 2 - 2 * R * τ * Real.cos lam := by
        ring
      _ = τ ^ 2 + R ^ 2 - 2 * R * τ * Real.cos lam := by rw [Real.sin_sq_add_cos_sq]; ring
  have hMQ : dist M Q ≤ α * τ := by
    rw [dist_comm]
    simpa [M, Q, hx₂, τ] using htraj.dist_observerPos_le hα₀.le
  have hQS : dist Q S ≤ R := mem_surveillanceObservationSet_iff.mp hobs_f
  have hMS_le : dist M S ≤ α * τ + R :=
    (dist_triangle M Q S).trans (add_le_add hMQ hQS)
  have hquad : (1 - α ^ 2) * τ ^ 2 ≤ 2 * R * τ * (α + Real.cos lam) := by
    have hsq := sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ α * τ + R) |>.mpr hMS_le
    rw [hMS_sq] at hsq
    nlinarith
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · rcases hτ_nonneg.eq_or_lt with hτ0 | hτ_pos
    · rw [← hτ0]
      exact phase2ObservationTime_nonneg α R lam
    · have hlin : (1 - α ^ 2) * τ ≤ 2 * R * (α + Real.cos lam) := by
        nlinarith
      have hdiv : τ ≤ phase2ObservationFormula α R lam := by
        rw [phase2ObservationFormula_def, le_div_iff₀ h1α]
        linarith
      rw [phase2ObservationTime_def]
      exact hdiv.trans (le_max_right 0 _)
  · intro hnonpos
    by_contra hne
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nonneg (sub_ne_zero.mpr hne).symm
    have hpos_lhs : 0 < (1 - α ^ 2) * τ ^ 2 := mul_pos h1α (sq_pos_of_pos hτ_pos)
    have hnonpos_rhs : 2 * R * τ * (α + Real.cos lam) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
    linarith

/-- Explicit algebraic distance-squared identity along the constant-heading Phase-II optimal
rollout when `0 ≤ α + cos λ`. -/
private lemma dist_sq_surveillanceRollout_optimalHeadingPhase2_sub_sq
    {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R)
    (hlam : 0 ≤ α + Real.cos (targetObserverBearing x₂)) (t₂ s : ℝ) :
    dist (observerPos (surveillanceRollout α x₂ t₂
        (optimalHeadingPhase2 α (targetObserverBearing x₂)) (t₂ + s)))
      (targetPos (surveillanceRollout α x₂ t₂
        (optimalHeadingPhase2 α (targetObserverBearing x₂)) (t₂ + s))) ^ 2 - R ^ 2 =
      s * ((1 - α ^ 2) * s - 2 * R * (α + Real.cos (targetObserverBearing x₂))) *
        ((1 - α ^ 2) / (α ^ 2 + 2 * α * Real.cos (targetObserverBearing x₂) + 1)) := by
  set lam := targetObserverBearing x₂
  set ψ₂ := optimalHeadingPhase2 α lam
  set D := α ^ 2 + 2 * α * Real.cos lam + 1
  have hD_pos : 0 < D := phase2Denom_pos hα₀.le hα₁ lam
  have hx0 : x₂ 0 = R * Real.sin lam := by
    have hs := sin_targetObserverBearing hbdy hR
    linarith [(eq_div_iff hR.ne').mp hs]
  have hxy : x₂ 1 - x₂ 2 = R * Real.cos lam := by
    have hc := cos_targetObserverBearing hbdy hR
    linarith [(eq_div_iff hR.ne').mp hc]
  have hcos : Real.cos ψ₂ = ((α ^ 2 - 1) * Real.sin lam) / D :=
    cos_optimalHeadingPhase2 hα₀.le hα₁ lam
  have hsin : Real.sin ψ₂ = (2 * α + (1 + α ^ 2) * Real.cos lam) / D :=
    (sin_optimalHeadingPhase2_of_nonneg hα₀ hα₁ hlam).2
  rw [dist_observerPos_targetPos_sq]
  simp only [surveillanceRollout_apply_zero, surveillanceRollout_apply_one,
    surveillanceRollout_apply_two, add_sub_cancel_left]
  have hcoord1 : x₂ 1 + s * (α * Real.sin ψ₂) - (x₂ 2 + s) =
      (x₂ 1 - x₂ 2) + s * (α * Real.sin ψ₂ - 1) := by ring
  rw [hcoord1, hx0, hxy, hcos, hsin]
  have hsc : Real.sin lam ^ 2 = 1 - Real.cos lam ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq lam]
  field_simp [hD_pos.ne']
  dsimp only [D]
  rw [hsc]
  ring

/-- Under the optimal Phase-II constant heading `optimalHeadingPhase2 α (targetObserverBearing x₂)`,
the rollout starting from contact state `x₂` at time `t₂` stays in `surveillanceObservationSet R`
throughout `[t₂, t₂ + phase2ObservationTime α R (targetObserverBearing x₂)]`. -/
theorem surveillanceRollout_optimalHeadingPhase2_mem_observationSet
    {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R)
    (t₂ : ℝ) :
    ∀ t ∈ Icc t₂ (t₂ + phase2ObservationTime α R (targetObserverBearing x₂)),
      surveillanceRollout α x₂ t₂
        (optimalHeadingPhase2 α (targetObserverBearing x₂)) t ∈
        surveillanceObservationSet R := by
  set lam := targetObserverBearing x₂
  rcases le_or_gt (α + Real.cos lam) 0 with hnonpos | hpos
  · rw [phase2ObservationTime_of_nonpos hα₀.le hα₁ hR.le hnonpos, add_zero, Icc_self]
    intro t ht
    rw [mem_singleton_iff.mp ht, surveillanceRollout_same, mem_surveillanceObservationSet_iff, hbdy]
  · rw [phase2ObservationTime_of_nonneg hα₀.le hα₁ hR.le hpos.le]
    intro t ht
    rw [mem_surveillanceObservationSet_iff_sq hR.le, ← dist_observerPos_targetPos_sq,
      ← sub_nonpos]
    have hs_eq : t = t₂ + (t - t₂) := by ring
    rw [hs_eq, dist_sq_surveillanceRollout_optimalHeadingPhase2_sub_sq hα₀ hα₁ hR hbdy hpos.le
      t₂ (t - t₂)]
    have hs0 : 0 ≤ t - t₂ := sub_nonneg.mpr ht.1
    have hs1 : (1 - α ^ 2) * (t - t₂) - 2 * R * (α + Real.cos lam) ≤ 0 := by
      have hle : t - t₂ ≤ 2 * R * (α + Real.cos lam) / (1 - α ^ 2) := by
        linarith [ht.2, phase2ObservationFormula_def α R lam]
      have h1α : 0 < 1 - α ^ 2 := by nlinarith
      linarith [(le_div_iff₀ h1α).mp hle]
    have hfac : 0 ≤ (1 - α ^ 2) / (α ^ 2 + 2 * α * Real.cos lam + 1) :=
      div_nonneg (by nlinarith) (phase2Denom_pos hα₀.le hα₁ lam).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs0 hs1) hfac

/-- **Observation Disk Strict Invariance**: when `0 < α + cos (targetObserverBearing x₂)`, the
constant-heading optimal rollout lies strictly in the interior of the observation disk
(`dist (observerPos (x t)) (targetPos (x t)) < R`) at every interior time `t ∈ (t₂, t_f)`. -/
theorem surveillanceRollout_optimalHeadingPhase2_strict_invariance
    {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R)
    (hlam : 0 < α + Real.cos (targetObserverBearing x₂)) (t₂ : ℝ) :
    ∀ t ∈ Ioo t₂ (t₂ + phase2ObservationTime α R (targetObserverBearing x₂)),
      dist (observerPos (surveillanceRollout α x₂ t₂
          (optimalHeadingPhase2 α (targetObserverBearing x₂)) t))
        (targetPos (surveillanceRollout α x₂ t₂
          (optimalHeadingPhase2 α (targetObserverBearing x₂)) t)) < R := by
  set lam := targetObserverBearing x₂
  rw [phase2ObservationTime_of_nonneg hα₀.le hα₁ hR.le hlam.le]
  intro t ht
  rw [← sq_lt_sq₀ dist_nonneg hR.le, ← sub_neg]
  have hs_eq : t = t₂ + (t - t₂) := by ring
  rw [hs_eq, dist_sq_surveillanceRollout_optimalHeadingPhase2_sub_sq hα₀ hα₁ hR hbdy hlam.le
    t₂ (t - t₂)]
  have hs0 : 0 < t - t₂ := sub_pos.mpr ht.1
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have hs1 : (1 - α ^ 2) * (t - t₂) - 2 * R * (α + Real.cos lam) < 0 := by
    have hlt : t - t₂ < 2 * R * (α + Real.cos lam) / (1 - α ^ 2) := by
      linarith [ht.2, phase2ObservationFormula_def α R lam]
    linarith [(lt_div_iff₀ h1α).mp hlt]
  have hfac : 0 < (1 - α ^ 2) / (α ^ 2 + 2 * α * Real.cos lam + 1) :=
    div_pos h1α (phase2Denom_pos hα₀.le hα₁ lam)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs0 hs1) hfac

/-- At the final time `t_f = t₂ + phase2ObservationTime α R (targetObserverBearing x₂)`, the
optimal Phase-II rollout lies exactly on the terminal range boundary `dist(O(t_f), T(t_f)) = R`. -/
theorem surveillanceRollout_optimalHeadingPhase2_terminal_boundary
    {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R)
    (hlam : 0 ≤ α + Real.cos (targetObserverBearing x₂)) (t₂ : ℝ) :
    dist (observerPos (surveillanceRollout α x₂ t₂
        (optimalHeadingPhase2 α (targetObserverBearing x₂))
        (t₂ + phase2ObservationTime α R (targetObserverBearing x₂))))
      (targetPos (surveillanceRollout α x₂ t₂
        (optimalHeadingPhase2 α (targetObserverBearing x₂))
        (t₂ + phase2ObservationTime α R (targetObserverBearing x₂)))) = R := by
  set lam := targetObserverBearing x₂
  rw [phase2ObservationTime_of_nonneg hα₀.le hα₁ hR.le hlam, ← sq_eq_sq₀ dist_nonneg hR.le,
    ← sub_eq_zero, dist_sq_surveillanceRollout_optimalHeadingPhase2_sub_sq hα₀ hα₁ hR hbdy hlam]
  have h1α : 1 - α ^ 2 ≠ 0 := by nlinarith
  rw [phase2ObservationFormula_def, mul_div_cancel₀ _ h1α, sub_self, mul_zero, zero_mul]

/-- Strictly after `t_f = t₂ + phase2ObservationTime α R (targetObserverBearing x₂)` (for
`0 ≤ α + cos λ`), the constant-heading Phase-II rollout enters `surveillanceEscapeSet R`. -/
theorem surveillanceRollout_optimalHeadingPhase2_escape_after
    {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R)
    (hlam : 0 ≤ α + Real.cos (targetObserverBearing x₂)) (t₂ : ℝ) :
    ∀ t, t₂ + phase2ObservationTime α R (targetObserverBearing x₂) < t →
      surveillanceRollout α x₂ t₂
        (optimalHeadingPhase2 α (targetObserverBearing x₂)) t ∈
        surveillanceEscapeSet R := by
  set lam := targetObserverBearing x₂
  rw [phase2ObservationTime_of_nonneg hα₀.le hα₁ hR.le hlam]
  intro t ht
  rw [mem_surveillanceEscapeSet_iff, ← sq_lt_sq₀ hR.le dist_nonneg, ← sub_pos]
  have hs_eq : t = t₂ + (t - t₂) := by ring
  rw [hs_eq, dist_sq_surveillanceRollout_optimalHeadingPhase2_sub_sq hα₀ hα₁ hR hbdy hlam
    t₂ (t - t₂)]
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have hform_nonneg : 0 ≤ phase2ObservationFormula α R lam := by
    rw [phase2ObservationFormula_def]
    exact div_nonneg (mul_nonneg (by linarith) hlam) h1α.le
  have hs_gt : phase2ObservationFormula α R lam < t - t₂ := by linarith
  have hs_pos : 0 < t - t₂ := hform_nonneg.trans_lt hs_gt
  have hs1 : 0 < (1 - α ^ 2) * (t - t₂) - 2 * R * (α + Real.cos lam) := by
    rw [phase2ObservationFormula_def, div_lt_iff₀ h1α] at hs_gt
    linarith
  have hfac : 0 < (1 - α ^ 2) / (α ^ 2 + 2 * α * Real.cos lam + 1) :=
    div_pos h1α (phase2Denom_pos hα₀.le hα₁ lam)
  exact mul_pos (mul_pos hs_pos hs1) hfac

/-- **Phase-II Optimal Heading Theorem**: from any contact state `x₂` on the range boundary
`dist (observerPos x₂) (targetPos x₂) = R` (`0 < α < 1`, `0 < R`), the constant-heading rollout
with heading `ψ₂ = optimalHeadingPhase2 α (targetObserverBearing x₂)` over
`[t₂, t₂ + phase2ObservationTime α R (targetObserverBearing x₂)]` is an admissible surveillance
trajectory that keeps the target inside `surveillanceObservationSet R` and globally maximizes the
observation duration `t'_f - t₂` among piecewise-`C¹` surveillance trajectories from `x₂`. -/
theorem phase2_optimal_heading_maximizes_observation
    {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R) (t₂ : ℝ) :
    let lam := targetObserverBearing x₂
    let ψ₂ := optimalHeadingPhase2 α lam
    let t_f := t₂ + phase2ObservationTime α R lam
    let x := surveillanceRollout α x₂ t₂ ψ₂
    IsSurveillanceTrajectoryOn α x (fun _ ↦ ψ₂) t₂ t_f ∧
      (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) ∧
      t_f - t₂ = phase2ObservationTime α R lam ∧
      ∀ (t'_f : ℝ) (x' : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ' : ℝ → ℝ),
        IsSurveillanceTrajectoryOn α x' ψ' t₂ t'_f →
        x' t₂ = x₂ →
        (∀ t ∈ Icc t₂ t'_f, x' t ∈ surveillanceObservationSet R) →
        t'_f - t₂ ≤ t_f - t₂ := by
  dsimp only
  have hle : t₂ ≤ t₂ + phase2ObservationTime α R (targetObserverBearing x₂) :=
    le_add_of_nonneg_right (phase2ObservationTime_nonneg α R _)
  refine ⟨isSurveillanceTrajectoryOn_surveillanceRollout α x₂ t₂ _ hle,
    surveillanceRollout_optimalHeadingPhase2_mem_observationSet hα₀ hα₁ hR hbdy t₂,
    add_sub_cancel_left t₂ _, ?_⟩
  intro t'_f x' ψ' htraj hx' hobs'
  rw [add_sub_cancel_left]
  have ht' : t₂ ≤ t'_f := htraj.le
  exact (observationDuration_le_phase2ObservationTime hα₀ hα₁ hR ht' hbdy htraj hx'
    (hobs' t'_f ⟨ht', le_rfl⟩)).1

/-! ### Extremal properties of Phase-II observation time: monotonicity, zero locus, and maximum -/

private lemma strictMonoOn_cos_Icc_neg_pi_zero : StrictMonoOn Real.cos (Icc (-Real.pi) 0) := by
  intro a ha b hb hab
  have ha' : -a ∈ Icc 0 Real.pi := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : -b ∈ Icc 0 Real.pi := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hlt : -b < -a := neg_lt_neg hab
  have hcos := Real.strictAntiOn_cos hb' ha' hlt
  simpa [Real.cos_neg] using hcos

/-- Strict monotonicity of `phase2ObservationFormula α R` on `[-π, 0]` (`0 ≤ α < 1`, `0 < R`). -/
theorem strictMonoOn_phase2ObservationFormula_Icc_neg_pi_zero
    {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 < R) :
    StrictMonoOn (phase2ObservationFormula α R) (Icc (-Real.pi) 0) := by
  intro a ha b hb hab
  have hcos : Real.cos a < Real.cos b := strictMonoOn_cos_Icc_neg_pi_zero ha hb hab
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  rw [phase2ObservationFormula_def, phase2ObservationFormula_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) (by linarith)) h1α

/-- Strict antitonicity of `phase2ObservationFormula α R` on `[0, π]` (`0 ≤ α < 1`, `0 < R`). -/
theorem strictAntiOn_phase2ObservationFormula_Icc_zero_pi
    {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 < R) :
    StrictAntiOn (phase2ObservationFormula α R) (Icc 0 Real.pi) := by
  intro a ha b hb hab
  have hcos : Real.cos b < Real.cos a := Real.strictAntiOn_cos ha hb hab
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  rw [phase2ObservationFormula_def, phase2ObservationFormula_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) (by linarith)) h1α

/-- Monotonicity of `phase2ObservationTime α R` over `[-π, 0]` (`0 ≤ α < 1`, `0 ≤ R`). -/
theorem monotoneOn_phase2ObservationTime_Icc_neg_pi_zero
    {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) :
    MonotoneOn (phase2ObservationTime α R) (Icc (-Real.pi) 0) := by
  intro a ha b hb hab
  rw [phase2ObservationTime_def, phase2ObservationTime_def]
  refine max_le_max_left 0 ?_
  have hcos : Real.cos a ≤ Real.cos b := strictMonoOn_cos_Icc_neg_pi_zero.monotoneOn ha hb hab
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  rw [phase2ObservationFormula_def, phase2ObservationFormula_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h1α.le

/-- Antitonicity of `phase2ObservationTime α R` over `[0, π]` (`0 ≤ α < 1`, `0 ≤ R`). -/
theorem antitoneOn_phase2ObservationTime_Icc_zero_pi
    {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) :
    AntitoneOn (phase2ObservationTime α R) (Icc 0 Real.pi) := by
  intro a ha b hb hab
  rw [phase2ObservationTime_def, phase2ObservationTime_def]
  refine max_le_max_left 0 ?_
  have hcos : Real.cos b ≤ Real.cos a := Real.strictAntiOn_cos.antitoneOn ha hb hab
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  rw [phase2ObservationFormula_def, phase2ObservationFormula_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h1α.le

/-- At zero bearing `λ = 0`, `phase2ObservationFormula α R 0` equals `maxObservationTime α R`
whenever `α ≠ -1`. -/
@[simp, grind =]
lemma phase2ObservationFormula_zero {α : ℝ} (hα : α ≠ -1) (R : ℝ) :
    phase2ObservationFormula α R 0 = maxObservationTime α R := by
  have h1 : 1 + α ≠ 0 := fun h ↦ hα (by linarith)
  rw [phase2ObservationFormula_def, maxObservationTime_def, Real.cos_zero]
  have hfac : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
  rw [hfac, show 2 * R * (α + 1) = 2 * R * (1 + α) by ring,
    mul_div_mul_right (2 * R) (1 - α) h1]

/-- At zero bearing `λ = 0`, `phase2ObservationTime α R 0 = maxObservationTime α R` for
`0 ≤ α < 1` and `0 ≤ R`. -/
@[simp, grind =]
lemma phase2ObservationTime_zero {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) :
    phase2ObservationTime α R 0 = maxObservationTime α R := by
  have hne : α ≠ -1 := by linarith
  rw [phase2ObservationTime_def, phase2ObservationFormula_zero hne, max_eq_right_iff,
    maxObservationTime_def]
  exact div_nonneg (by linarith) (by linarith)

/-- Strict uniqueness of the Phase-II observation-time maximum at `λ = 0` over `[-π, π]`
(`0 < α < 1`, `0 < R`). -/
theorem phase2ObservationTime_lt_zero_of_ne_zero {α R lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hlam : lam ∈ Icc (-Real.pi) Real.pi) (hne : lam ≠ 0) :
    phase2ObservationTime α R lam < phase2ObservationTime α R 0 := by
  have h0_pos : 0 < phase2ObservationTime α R 0 := by
    rw [phase2ObservationTime_zero hα₀.le hα₁ hR.le]
    exact maxObservationTime_pos hα₁ hR
  have hform_lt : phase2ObservationFormula α R lam < phase2ObservationFormula α R 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact strictMonoOn_phase2ObservationFormula_Icc_neg_pi_zero hα₀.le hα₁ hR
        ⟨hlam.1, hlt.le⟩ ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ hlt
    · exact strictAntiOn_phase2ObservationFormula_Icc_zero_pi hα₀.le hα₁ hR
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨hgt.le, hlam.2⟩ hgt
  rw [phase2ObservationTime_def]
  refine max_lt h0_pos ?_
  have h0_nonneg : 0 ≤ α + Real.cos 0 := by
    rw [Real.cos_zero]
    linarith
  rwa [phase2ObservationTime_of_nonneg hα₀.le hα₁ hR.le h0_nonneg]

/-- `λ = 0` is a global maximizer of `phase2ObservationTime α R` over `[-π, π]`. -/
theorem isMaxOn_phase2ObservationTime_zero {α R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) :
    IsMaxOn (phase2ObservationTime α R) (Icc (-Real.pi) Real.pi) 0 := by
  intro lam hlam
  rcases le_total lam 0 with hle | hge
  · exact monotoneOn_phase2ObservationTime_Icc_neg_pi_zero hα₀ hα₁ hR
      ⟨hlam.1, hle⟩ ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩ hle
  · exact antitoneOn_phase2ObservationTime_Icc_zero_pi hα₀ hα₁ hR
      ⟨le_rfl, Real.pi_pos.le⟩ ⟨hge, hlam.2⟩ hge

/-- **Zero-Observation Bearing Locus**: for `0 < α < 1`, `0 < R`, and `λ ∈ [-π, π]`, the Phase-II
observation duration vanishes if and only if `λ ∈ [arccos(-α), π] ∪ [-π, -arccos(-α)]`. -/
theorem phase2ObservationTime_eq_zero_iff {α R lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hlam : lam ∈ Icc (-Real.pi) Real.pi) :
    phase2ObservationTime α R lam = 0 ↔
      lam ∈ Icc (Real.arccos (-α)) Real.pi ∪ Icc (-Real.pi) (-Real.arccos (-α)) := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have hzero_iff_cos : phase2ObservationTime α R lam = 0 ↔ Real.cos lam ≤ -α := by
    rw [phase2ObservationTime_def, max_eq_left_iff, phase2ObservationFormula_def,
      div_nonpos_iff]
    constructor
    · rintro (⟨_, h0⟩ | ⟨hnum, _⟩)
      · linarith
      · nlinarith
    · intro hcos
      exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith), h1α.le⟩
  rw [hzero_iff_cos]
  have hcos_arccos : Real.cos (Real.arccos (-α)) = -α :=
    Real.cos_arccos (by linarith) (by linarith)
  have harc_mem : Real.arccos (-α) ∈ Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rcases le_total 0 lam with hnonneg | hnonpos
  · have hnot_neg : lam ∉ Icc (-Real.pi) (-Real.arccos (-α)) := by
      have harc_pos : 0 < Real.arccos (-α) := Real.arccos_pos.mpr (by linarith)
      intro hm
      linarith [hm.2]
    simp only [mem_union, hnot_neg, or_false, mem_Icc, and_iff_left hlam.2]
    calc
      Real.cos lam ≤ -α ↔ Real.cos lam ≤ Real.cos (Real.arccos (-α)) := by rw [hcos_arccos]
      _ ↔ Real.arccos (-α) ≤ lam :=
        Real.strictAntiOn_cos.le_iff_ge ⟨hnonneg, hlam.2⟩ harc_mem
  · have hnot_pos : lam ∉ Icc (Real.arccos (-α)) Real.pi := by
      have harc_pos : 0 < Real.arccos (-α) := Real.arccos_pos.mpr (by linarith)
      intro hm
      linarith [hm.1]
    simp only [mem_union, hnot_pos, false_or, mem_Icc, and_iff_right hlam.1]
    have hneg_lam : -lam ∈ Icc 0 Real.pi := ⟨by linarith, by linarith [hlam.1]⟩
    calc
      Real.cos lam ≤ -α ↔ Real.cos (-lam) ≤ Real.cos (Real.arccos (-α)) := by
        rw [Real.cos_neg, hcos_arccos]
      _ ↔ Real.arccos (-α) ≤ -lam :=
        Real.strictAntiOn_cos.le_iff_ge hneg_lam harc_mem
      _ ↔ lam ≤ -Real.arccos (-α) := le_neg

/-- Dynamic characterization of the zero-observation locus: from a contact state `x₂` with
`dist (observerPos x₂) (targetPos x₂) = R` (`0 < α < 1`, `0 < R`), no admissible surveillance
trajectory maintains observation over a nondegenerate horizon `t_f > t₂` if and only if
`targetObserverBearing x₂ ∈ [arccos(-α), π] ∪ [-π, -arccos(-α)]`. -/
theorem forall_observationDuration_eq_zero_iff_bearing_mem
    {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    {x₂ : EuclideanSpace ℝ (Fin 3)} (hbdy : dist (observerPos x₂) (targetPos x₂) = R)
    (t₂ : ℝ) :
    (∀ (t_f : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ),
      IsSurveillanceTrajectoryOn α x ψ t₂ t_f →
      x t₂ = x₂ →
      (∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R) →
      t_f = t₂) ↔
      targetObserverBearing x₂ ∈
        Icc (Real.arccos (-α)) Real.pi ∪ Icc (-Real.pi) (-Real.arccos (-α)) := by
  rw [← phase2ObservationTime_eq_zero_iff hα₀ hα₁ hR (targetObserverBearing_mem_Icc x₂)]
  constructor
  · intro hall
    let ψ₂ := optimalHeadingPhase2 α (targetObserverBearing x₂)
    let t_f := t₂ + phase2ObservationTime α R (targetObserverBearing x₂)
    have hle : t₂ ≤ t_f := le_add_of_nonneg_right (phase2ObservationTime_nonneg α R _)
    have heq := hall t_f (surveillanceRollout α x₂ t₂ ψ₂) (fun _ ↦ ψ₂)
      (isSurveillanceTrajectoryOn_surveillanceRollout α x₂ t₂ ψ₂ hle)
      (surveillanceRollout_same α x₂ t₂ ψ₂)
      (surveillanceRollout_optimalHeadingPhase2_mem_observationSet hα₀ hα₁ hR hbdy t₂)
    dsimp [t_f] at heq
    linarith
  · intro hzero t_f x ψ htraj hx₂ hobs
    have ht : t₂ ≤ t_f := htraj.le
    have hle := (observationDuration_le_phase2ObservationTime hα₀ hα₁ hR ht hbdy htraj hx₂
      (hobs t_f ⟨ht, le_rfl⟩)).1
    rw [hzero] at hle
    linarith

/-- Global upper bound `phase2ObservationTime α R lam ≤ maxObservationTime α R` for all `lam : ℝ`
when `0 ≤ α < 1` and `0 ≤ R`. -/
theorem phase2ObservationTime_le_maxObservationTime
    {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) (lam : ℝ) :
    phase2ObservationTime α R lam ≤ maxObservationTime α R := by
  have hmax_nonneg : 0 ≤ maxObservationTime α R := by
    rw [maxObservationTime_def]
    exact div_nonneg (by linarith) (by linarith)
  rw [phase2ObservationTime_def]
  refine max_le hmax_nonneg ?_
  rw [← phase2ObservationFormula_zero (by linarith : α ≠ -1) R,
    phase2ObservationFormula_def, phase2ObservationFormula_def]
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have hcos : Real.cos lam ≤ Real.cos 0 := by rw [Real.cos_zero]; exact Real.cos_le_one lam
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h1α.le

/-- **Maximum Possible Phase-II Observation Time**: the supremum of `phase2ObservationTime α R`
over `λ ∈ [-π, π]` equals `maxObservationTime α R = 2R / (1 - α)` (`0 ≤ α < 1`, `0 ≤ R`). -/
theorem sSup_image_phase2ObservationTime
    {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) :
    sSup (phase2ObservationTime α R '' Icc (-Real.pi) Real.pi) = maxObservationTime α R := by
  have h0_mem : (0 : ℝ) ∈ Icc (-Real.pi) Real.pi :=
    ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hne : (phase2ObservationTime α R '' Icc (-Real.pi) Real.pi).Nonempty :=
    ⟨phase2ObservationTime α R 0, mem_image_of_mem _ h0_mem⟩
  have hbdd : BddAbove (phase2ObservationTime α R '' Icc (-Real.pi) Real.pi) :=
    ⟨maxObservationTime α R, by
      rintro _ ⟨lam, -, rfl⟩
      exact phase2ObservationTime_le_maxObservationTime hα₀ hα₁ hR lam⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨lam, -, rfl⟩
    exact phase2ObservationTime_le_maxObservationTime hα₀ hα₁ hR lam
  · rw [← phase2ObservationTime_zero hα₀ hα₁ hR]
    exact le_csSup hbdd (mem_image_of_mem _ h0_mem)

end Papers.arxiv_2209_11289
end
