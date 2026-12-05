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

public import Papers.arxiv_2209_11289.ReachableConeBridge

/-!
# Phase-I Approach Geometry in Regions `ℬ₁` and `ℬ₂` (Case 1 and Case 2)

This module formalizes Subsection IV-B Case 1 (`ℬ₁`) and the Case 2 (`ℬ₂`) contact-point
definitions and chord-intersection geometry of `arXiv:2209.11289v1`, establishing zero
achievable observation duration and strict escape invariance in `ℬ₁`, the leftmost decision-line/
observation-circle intersection `I = (x_I, y_I)` in `ℬ₂`, the Phase-I heading
`case2Heading α = arccos α + π / 2`, and the approach duration `case2ApproachTime`.

## Main declarations

- `Papers.arxiv_2209_11289.observationDuration_eq_zero_of_mem_regionB1`,
  `Papers.arxiv_2209_11289.forall_mem_escapeSet_of_strictly_below_decisionLine`: vanishing of all
  achievable observation durations in `regionB1` and all-time confinement to
  `surveillanceEscapeSet R` whenever `R < decisionLineSignedDist α x₀` or
  `α x_O + √(1 - α²)(y_O - y_T) ≤ 0`.
- `Papers.arxiv_2209_11289.case2Sigma`, `Papers.arxiv_2209_11289.case2ContactX`,
  `Papers.arxiv_2209_11289.case2ContactY`, `Papers.arxiv_2209_11289.case2ContactPoint`,
  `Papers.arxiv_2209_11289.case2Heading`, `Papers.arxiv_2209_11289.case2ApproachTime`: Case 2
  quadratic constant `σ`, leftmost decision-line chord endpoint `I = (x_I, y_I)`, optimal Phase-I
  heading `arccos α + π / 2`, and approach duration `dist(I, T) / √(1 - α²)`.
- `Papers.arxiv_2209_11289.case2_signedDist_bounds_and_along_gt`,
  `Papers.arxiv_2209_11289.case2_discriminant_eq`,
  `Papers.arxiv_2209_11289.case2_discriminant_pos`,
  `Papers.arxiv_2209_11289.case2ContactX_eq`,
  `Papers.arxiv_2209_11289.case2ContactX_pos`,
  `Papers.arxiv_2209_11289.case2ContactX_lt_observer`,
  `Papers.arxiv_2209_11289.case2ContactPoint_mem_decisionLine_inter_sphere`,
  `Papers.arxiv_2209_11289.case2ApproachTime_eq`,
  `Papers.arxiv_2209_11289.case2ApproachTime_pos`: orthonormal `(v, u)` formulas, strict
  discriminant positivity, `0 < x_I < x_O`, leftmost chord-intersection minimality, and closed-form
  approach-time identities on `regionB2`.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{sec:ApproachPhase}`, Subsection IV-B Case 1:
  `observationDuration_eq_zero_of_mem_regionB1`,
  `forall_mem_escapeSet_of_strictly_below_decisionLine`.
- `\label{lma:observation_phase1_case2}`,
  `\label{eq:observationCircleE}`: `case2Sigma`, `case2Sigma_target_zero`, `case2ContactX`,
  `case2ContactX_target_zero`, `case2ContactY`, `case2ContactY_target_zero`, `case2ContactPoint`,
  `case2_signedDist_bounds_and_along_gt`, `case2_discriminant_eq`, `case2_discriminant_pos`,
  `case2ContactX_eq`, `case2ContactX_pos`, `case2ContactX_lt_observer`,
  `case2ContactPoint_mem_decisionLine_inter_sphere`.
- `\label{lma:heading_phase1_case2}`,
  `\label{eq:distanceApproach}`: `case2Heading`, `cos_case2Heading`, `sin_case2Heading`,
  `case2ApproachTime`, `case2ApproachTime_target_zero`, `case2ApproachTime_eq`,
  `case2ApproachTime_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open EuclideanGeometry MeasureTheory Set
open scoped Real EuclideanSpace RealInnerProductSpace

/-! ### Internal planar and orthonormal-rotation helpers -/

private lemma apr_planar_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma apr_orth_rot_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (a b : ℝ) :
    (Real.sqrt (1 - α ^ 2) * a - α * b) ^ 2 +
      (α * a + Real.sqrt (1 - α ^ 2) * b) ^ 2 = a ^ 2 + b ^ 2 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  calc
    (Real.sqrt (1 - α ^ 2) * a - α * b) ^ 2 +
        (α * a + Real.sqrt (1 - α ^ 2) * b) ^ 2 =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (a ^ 2 + b ^ 2) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [hsq]; ring

private noncomputable def aprAlong (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)

private lemma apr_along_sq_add_signedDist_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    aprAlong α x₀ ^ 2 + decisionLineSignedDist α x₀ ^ 2 =
      x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2 := by
  rw [aprAlong, decisionLineSignedDist_apply, add_comm]
  exact apr_orth_rot_sq hα₀ hα₁ (x₀ 0) (x₀ 1 - x₀ 2)

private lemma apr_x0_eq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    α * aprAlong α x₀ + Real.sqrt (1 - α ^ 2) * decisionLineSignedDist α x₀ = x₀ 0 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [aprAlong, decisionLineSignedDist_apply]
  calc
    α * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) +
        Real.sqrt (1 - α ^ 2) * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * x₀ 0 := by ring
    _ = x₀ 0 := by rw [hsq]; ring

private lemma apr_dy0_eq {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt (1 - α ^ 2) * aprAlong α x₀ -
      α * decisionLineSignedDist α x₀ = x₀ 1 - x₀ 2 := by
  have hsq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [aprAlong, decisionLineSignedDist_apply]
  calc
    Real.sqrt (1 - α ^ 2) * (α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) -
        α * (Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)) =
      (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (x₀ 1 - x₀ 2) := by ring
    _ = x₀ 1 - x₀ 2 := by rw [hsq]; ring

private lemma apr_sphere_iff_sq {R : ℝ} (hR : 0 < R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (x₀ 0 - z 0) ^ 2 + (x₀ 1 - z 1) ^ 2 = R ^ 2 := by
  rw [Sphere.mem_coe, mem_sphere, Sphere.mk_center, Sphere.mk_radius,
    ← sq_eq_sq₀ dist_nonneg hR.le, apr_planar_dist_sq, observerPos_apply_zero,
    observerPos_apply_one]
  constructor <;> intro h <;> linarith

/-! ### Case 1 (`ℬ₁`): Zero achievable observation duration and strict escape invariance -/

/-- In region `ℬ₁` (`optimalObservationTime α R x₀ = 0`), every achievable observation duration
from `x₀` vanishes (`0 ≤ α < 1`, `0 ≤ R`). -/
theorem observationDuration_eq_zero_of_mem_regionB1 {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R)
    (hx₀ : x₀ ∈ regionB1 α R) (hd : d ∈ achievableObservationDurations α R x₀) :
    d = 0 := by
  have h0 : 0 ≤ d := achievableObservationDurations_nonneg hd
  have hle : d ≤ optimalObservationTime α R x₀ := le_optimalObservationTime_of_mem hα₀ hα₁ hR hd
  rw [mem_regionB1_iff.mp hx₀] at hle
  linarith

/-- In the strict non-contact interior of `ℬ₁` (`R < decisionLineSignedDist α x₀` or
`α x_O + √(1 - α²)(y_O - y_T) ≤ 0`), every admissible surveillance trajectory from `x₀` remains
strictly inside `surveillanceEscapeSet R` at all times `t ∈ [0, t_f]`. -/
theorem forall_mem_escapeSet_of_strictly_below_decisionLine {α R t_f : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hstrict : R < decisionLineSignedDist α x₀ ∨
      α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2) ≤ 0)
    (htraj : IsSurveillanceTrajectoryOn α x ψ 0 t_f) (hx0 : x 0 = x₀) :
    ∀ t ∈ Icc 0 t_f, x t ∈ surveillanceEscapeSet R := by
  intro t ht
  rw [mem_surveillanceEscapeSet_iff]
  by_contra hle
  push Not at hle
  have hach0 : (0 : ℝ) ∈ achievableObservationDurations α R x₀ := by
    rw [mem_achievableObservationDurations_iff]
    refine ⟨t, t, x, ψ, ht.1, le_rfl, (sub_self t).symm, hx0, htraj.mono le_rfl ht.1 ht.2, ?_⟩
    intro s hs
    rw [Icc_self, mem_singleton_iff] at hs
    rwa [hs, mem_surveillanceObservationSet_iff]
  obtain ⟨z, hz_sph, hz_cone, -⟩ :=
    achievableObservationDurations_upper_bound_via_sphere hα₀ hα₁ hR hesc hach0
  have hsq_R := (apr_sphere_iff_sq hR).mp hz_sph
  have hcone_sl := (mem_reachableCone_iff_slope hα₀ hα₁).mp hz_cone
  rw [decisionLineSlope_def, div_mul_eq_mul_div, div_le_iff₀ hα₀] at hcone_sl
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
  rcases hstrict with hu_gt | hv_le
  · have hdiff_gt : R < β * (x₀ 0 - z 0) - α * (x₀ 1 - z 1) := by
      have hz_le_abs : β * z 0 ≤ β * |z 0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hβ_pos.le
      have h1 : β * |z 0| ≤ (z 1 - x₀ 2) * α := hcone_sl
      rw [decisionLineSignedDist_apply] at hu_gt
      dsimp [β] at hz_le_abs h1 ⊢
      linarith
    have hsq_gt : R ^ 2 < (β * (x₀ 0 - z 0) - α * (x₀ 1 - z 1)) ^ 2 :=
      (sq_lt_sq₀ hR.le (hR.trans hdiff_gt).le).mpr hdiff_gt
    have horth : (β * (x₀ 0 - z 0) - α * (x₀ 1 - z 1)) ^ 2 +
        (α * (x₀ 0 - z 0) + β * (x₀ 1 - z 1)) ^ 2 = R ^ 2 := by
      dsimp [β]; rw [apr_orth_rot_sq hα₀.le hα₁.le, hsq_R]
    nlinarith [sq_nonneg (α * (x₀ 0 - z 0) + β * (x₀ 1 - z 1))]
  · let u : ℝ := decisionLineSignedDist α x₀
    let v : ℝ := aprAlong α x₀
    have hv_nonpos : v ≤ 0 := hv_le
    have hvu_gt : R ^ 2 < v ^ 2 + u ^ 2 := by
      rw [apr_along_sq_add_signedDist_sq hα₀.le hα₁.le x₀, ← dist_observerPos_targetPos_sq]
      exact (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
    have hx0_vu : α * v + β * u = x₀ 0 := apr_x0_eq hα₀.le hα₁.le x₀
    have hdy_vu : β * v - α * u = x₀ 1 - x₀ 2 := apr_dy0_eq hα₀.le hα₁.le x₀
    have hu_nonneg : 0 ≤ u :=
      nonneg_of_mul_nonneg_right
        (by linarith [mul_nonpos_of_nonneg_of_nonpos hα₀.le hv_nonpos]) hβ_pos
    have hdy0_nonpos : x₀ 1 - x₀ 2 ≤ 0 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hβ_pos.le hv_nonpos, mul_nonneg hα₀.le hu_nonneg]
    have hz1_nonneg : 0 ≤ z 1 - x₀ 2 :=
      nonneg_of_mul_nonneg_left ((mul_nonneg hβ_pos.le (abs_nonneg _)).trans hcone_sl) hα₀
    rcases lt_or_ge (z 0) 0 with hz0_neg | hz0_nonneg
    · have hdx_sq : x₀ 0 ^ 2 ≤ (x₀ 0 - z 0) ^ 2 :=
        (sq_le_sq₀ hx₀ (by linarith)).mpr (by linarith)
      have hdy_sq : (x₀ 1 - x₀ 2) ^ 2 ≤ (x₀ 1 - z 1) ^ 2 := by
        have hsq := (sq_le_sq₀ (by linarith : 0 ≤ -(x₀ 1 - x₀ 2))
          (by linarith : 0 ≤ -(x₀ 1 - z 1))).mpr (by linarith)
        linarith [neg_sq (x₀ 1 - x₀ 2), neg_sq (x₀ 1 - z 1)]
      have hR_gt : R ^ 2 < x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2 := by
        rw [← dist_observerPos_targetPos_sq]
        exact (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
      linarith
    · let vz : ℝ := α * z 0 + β * (z 1 - x₀ 2)
      let uz : ℝ := β * z 0 - α * (z 1 - x₀ 2)
      have hvz_nonneg : 0 ≤ vz :=
        add_nonneg (mul_nonneg hα₀.le hz0_nonneg) (mul_nonneg hβ_pos.le hz1_nonneg)
      have huz_nonpos : uz ≤ 0 := by
        rw [abs_of_nonneg hz0_nonneg] at hcone_sl
        have h1 : β * z 0 ≤ (z 1 - x₀ 2) * α := hcone_sl
        dsimp [uz]; linarith
      have hisom : (uz - u) ^ 2 + (vz - v) ^ 2 = R ^ 2 := by
        have hu_sub : uz - u = -(β * (x₀ 0 - z 0) - α * (x₀ 1 - z 1)) := by
          dsimp only [uz, β, u]
          rw [decisionLineSignedDist_apply]; dsimp [β]; ring
        have hv_sub : vz - v = -(α * (x₀ 0 - z 0) + β * (x₀ 1 - z 1)) := by
          dsimp [vz, v, aprAlong, β]; ring
        rw [hu_sub, hv_sub, neg_sq, neg_sq, apr_orth_rot_sq hα₀.le hα₁.le, hsq_R]
      have hv_sq : v ^ 2 ≤ (vz - v) ^ 2 := by
        have hsq := (sq_le_sq₀ (by linarith : 0 ≤ -v) (by linarith : 0 ≤ vz - v)).mpr (by linarith)
        linarith [neg_sq v]
      have hu_sq : u ^ 2 ≤ (uz - u) ^ 2 := by
        have hsq := (sq_le_sq₀ hu_nonneg (by linarith : 0 ≤ u - uz)).mpr (by linarith)
        have heq_sub : (u - uz) ^ 2 = (uz - u) ^ 2 := by ring
        linarith
      linarith

/-! ### Case 2 (`ℬ₂`) definitions and leftmost chord-intersection geometry -/

/-- Case 2 quadratic constant `σ = x_O² + (y_O - y_T)² - R²`. -/
def case2Sigma (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2 - R ^ 2

/-- Definitional formula for `case2Sigma`. -/
lemma case2Sigma_def (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2Sigma R x₀ = x₀ 0 ^ 2 + (x₀ 1 - x₀ 2) ^ 2 - R ^ 2 := by
  rfl

/-- Specialization of `case2Sigma` when the initial target `y`-coordinate is `0`. -/
@[simp, grind =]
lemma case2Sigma_target_zero (R : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₂ : x₀ 2 = 0) :
    case2Sigma R x₀ = x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2 := by
  simp [case2Sigma_def, hx₂]

/-- `x`-coordinate `x_I` of the leftmost intersection point `I` of `decisionLine α (x₀ 2)` with the
observation circle `Sphere.mk (observerPos x₀) R`. -/
noncomputable def case2ContactX (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  α ^ 2 * (x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α -
    Real.sqrt ((x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α) ^ 2 - case2Sigma R x₀ / α ^ 2))

/-- Definitional formula for `case2ContactX`. -/
lemma case2ContactX_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2ContactX α R x₀ =
      α ^ 2 * (x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α -
        Real.sqrt ((x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α) ^ 2 -
          case2Sigma R x₀ / α ^ 2)) := by
  rfl

/-- Specialization of `case2ContactX` when `x₀ 2 = 0`. -/
theorem case2ContactX_target_zero (α R : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₂ : x₀ 2 = 0) :
    case2ContactX α R x₀ =
      α ^ 2 * (x₀ 0 + x₀ 1 * decisionLineSlope α -
        Real.sqrt ((x₀ 0 + x₀ 1 * decisionLineSlope α) ^ 2 -
          (x₀ 0 ^ 2 + x₀ 1 ^ 2 - R ^ 2) / α ^ 2)) := by
  rw [case2ContactX_def, case2Sigma_target_zero R hx₂, hx₂, sub_zero]

/-- `y`-coordinate `y_I = y_T + m_DL x_I` of the leftmost intersection point `I` on
`decisionLine α (x₀ 2)`. -/
noncomputable def case2ContactY (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x₀ 2 + decisionLineSlope α * case2ContactX α R x₀

/-- Definitional formula for `case2ContactY`. -/
lemma case2ContactY_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2ContactY α R x₀ = x₀ 2 + decisionLineSlope α * case2ContactX α R x₀ := by
  rfl

/-- Specialization of `case2ContactY` when `x₀ 2 = 0`. -/
@[simp, grind =]
lemma case2ContactY_target_zero (α R : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₂ : x₀ 2 = 0) :
    case2ContactY α R x₀ = decisionLineSlope α * case2ContactX α R x₀ := by
  simp [case2ContactY_def, hx₂]

/-- Planar point `I = (x_I, y_I)` representing the leftmost intersection of `decisionLine α (x₀ 2)`
with `Sphere.mk (observerPos x₀) R`. -/
noncomputable def case2ContactPoint (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (case2ContactX α R x₀) (case2ContactY α R x₀)

/-- Definitional formula for `case2ContactPoint`. -/
lemma case2ContactPoint_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2ContactPoint α R x₀ = planarPoint (case2ContactX α R x₀) (case2ContactY α R x₀) := by
  rfl

@[simp, grind =]
lemma case2ContactPoint_apply_zero (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2ContactPoint α R x₀ 0 = case2ContactX α R x₀ := by
  rw [case2ContactPoint_def, planarPoint_apply_zero]

@[simp, grind =]
lemma case2ContactPoint_apply_one (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2ContactPoint α R x₀ 1 = case2ContactY α R x₀ := by
  rw [case2ContactPoint_def, planarPoint_apply_one]

/-- Optimal Phase-I observer heading `ψ*_{O,1} = arccos α + π / 2` in region `ℬ₂`. -/
noncomputable def case2Heading (α : ℝ) : ℝ :=
  Real.arccos α + Real.pi / 2

/-- Definitional formula for `case2Heading`. -/
lemma case2Heading_def (α : ℝ) : case2Heading α = Real.arccos α + Real.pi / 2 := by
  rfl

/-- Cosine of `case2Heading α`: `cos(arccos α + π / 2) = -√(1 - α²)`. -/
theorem cos_case2Heading (α : ℝ) :
    Real.cos (case2Heading α) = -Real.sqrt (1 - α ^ 2) := by
  rw [case2Heading_def, Real.cos_add_pi_div_two, Real.sin_arccos]

/-- Sine of `case2Heading α` for `α ∈ [-1, 1]`: `sin(arccos α + π / 2) = α`. -/
theorem sin_case2Heading {α : ℝ} (hα₀ : -1 ≤ α) (hα₁ : α ≤ 1) :
    Real.sin (case2Heading α) = α := by
  rw [case2Heading_def, Real.sin_add_pi_div_two, Real.cos_arccos hα₀ hα₁]

/-- Phase-I approach duration `t_apr = dist(I, T) / √(1 - α²)` in region `ℬ₂`. -/
noncomputable def case2ApproachTime (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dist (case2ContactPoint α R x₀) (targetPos x₀) / Real.sqrt (1 - α ^ 2)

/-- Definitional formula for `case2ApproachTime`. -/
lemma case2ApproachTime_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    case2ApproachTime α R x₀ =
      dist (case2ContactPoint α R x₀) (targetPos x₀) / Real.sqrt (1 - α ^ 2) := by
  rfl

/-- Specialization of `case2ApproachTime` when `x₀ 2 = 0`:
`case2ApproachTime α R x₀ = √(x_I² + y_I²) / √(1 - α²)`. -/
theorem case2ApproachTime_target_zero (α R : ℝ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₂ : x₀ 2 = 0) :
    case2ApproachTime α R x₀ =
      Real.sqrt (case2ContactX α R x₀ ^ 2 + case2ContactY α R x₀ ^ 2) /
        Real.sqrt (1 - α ^ 2) := by
  rw [case2ApproachTime_def]
  congr 1
  rw [← Real.sqrt_sq dist_nonneg, apr_planar_dist_sq]
  simp [hx₂]

/-- Orthonormal coordinate bounds for `x₀ ∈ regionB2 α R` (`0 < α < 1`, `0 < R`, `0 ≤ x₀ 0`,
`R < dist (observerPos x₀) (targetPos x₀)`): `-α R < u < R` and `√(R² - u²) < v`. -/
theorem case2_signedDist_bounds_and_along_gt {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    let u : ℝ := decisionLineSignedDist α x₀
    let v : ℝ := α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)
    (-α * R < u) ∧ u < R ∧ Real.sqrt (R ^ 2 - u ^ 2) < v := by
  obtain ⟨hu_lt, hv_pos, hsl_gt⟩ := (mem_regionB2_iff_geom hα₀ hα₁ hR hx₀ hesc).mp hxB2
  have hu_gt : -α * R < decisionLineSignedDist α x₀ := by
    rw [decisionLineSlope_def, div_mul_eq_mul_div, lt_div_iff₀ hα₀] at hsl_gt
    rw [decisionLineSignedDist_apply]
    linarith
  have hu_sq_lt : decisionLineSignedDist α x₀ ^ 2 < R ^ 2 := by
    have habs : |decisionLineSignedDist α x₀| < R := abs_lt.mpr ⟨by nlinarith, hu_lt⟩
    simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hR.le).mpr habs
  have hvu_sq : R ^ 2 < aprAlong α x₀ ^ 2 + decisionLineSignedDist α x₀ ^ 2 := by
    rw [apr_along_sq_add_signedDist_sq hα₀.le hα₁.le x₀, ← dist_observerPos_targetPos_sq]
    exact (sq_lt_sq₀ hR.le dist_nonneg).mpr hesc
  have hw_lt_v : Real.sqrt (R ^ 2 - decisionLineSignedDist α x₀ ^ 2) < aprAlong α x₀ := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by rw [aprAlong]; linarith)).mp ?_
    rw [Real.sq_sqrt (sub_nonneg.mpr hu_sq_lt.le)]
    linarith
  exact ⟨hu_gt, hu_lt, hw_lt_v⟩

private lemma case2_u_sq_lt {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    decisionLineSignedDist α x₀ ^ 2 < R ^ 2 := by
  obtain ⟨hu_gt, hu_lt, -⟩ := case2_signedDist_bounds_and_along_gt hα₀ hα₁ hR hx₀ hesc hxB2
  have habs : |decisionLineSignedDist α x₀| < R := abs_lt.mpr ⟨by nlinarith, hu_lt⟩
  simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) hR.le).mpr habs

/-- Exact orthonormal reduction of the Case 2 quadratic discriminant:
`(x_O + (y_O - y_T) m_DL)² - σ / α² = (R² - u²) / α²` for `0 < α ≤ 1`. -/
theorem case2_discriminant_eq {α R : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    (x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α) ^ 2 - case2Sigma R x₀ / α ^ 2 =
      (R ^ 2 - decisionLineSignedDist α x₀ ^ 2) / α ^ 2 := by
  have hsum : x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α = aprAlong α x₀ / α := by
    rw [decisionLineSlope_def, aprAlong]
    field_simp [hα₀.ne']
  rw [hsum, case2Sigma_def, ← apr_along_sq_add_signedDist_sq hα₀.le hα₁ x₀]
  field_simp [hα₀.ne']
  ring

/-- Strict positivity of the Case 2 quadratic discriminant on `regionB2 α R`. -/
theorem case2_discriminant_pos {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    0 < (x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α) ^ 2 - case2Sigma R x₀ / α ^ 2 := by
  rw [case2_discriminant_eq hα₀ hα₁.le x₀]
  exact div_pos (sub_pos.mpr (case2_u_sq_lt hα₀ hα₁ hR hx₀ hesc hxB2)) (sq_pos_of_pos hα₀)

/-- Closed-form orthonormal expression `case2ContactX α R x₀ = α (v - √(R² - u²))` on
`regionB2 α R`. -/
theorem case2ContactX_eq {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    case2ContactX α R x₀ =
      α * ((α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)) -
        Real.sqrt (R ^ 2 - decisionLineSignedDist α x₀ ^ 2)) := by
  have hu_sq_le := (case2_u_sq_lt hα₀ hα₁ hR hx₀ hesc hxB2).le
  have hsum : x₀ 0 + (x₀ 1 - x₀ 2) * decisionLineSlope α = aprAlong α x₀ / α := by
    rw [decisionLineSlope_def, aprAlong]
    field_simp [hα₀.ne']
  rw [case2ContactX_def, case2_discriminant_eq hα₀ hα₁.le x₀, hsum,
    Real.sqrt_div (sub_nonneg.mpr hu_sq_le), Real.sqrt_sq hα₀.le]
  change α ^ 2 * (aprAlong α x₀ / α - Real.sqrt (R ^ 2 - decisionLineSignedDist α x₀ ^ 2) / α) =
    α * (aprAlong α x₀ - Real.sqrt (R ^ 2 - decisionLineSignedDist α x₀ ^ 2))
  field_simp [hα₀.ne']

private lemma case2ContactY_sub_target {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    case2ContactY α R x₀ - x₀ 2 =
      Real.sqrt (1 - α ^ 2) *
        (aprAlong α x₀ - Real.sqrt (R ^ 2 - decisionLineSignedDist α x₀ ^ 2)) := by
  rw [case2ContactY_def, case2ContactX_eq hα₀ hα₁ hR hx₀ hesc hxB2, decisionLineSlope_def, aprAlong]
  field_simp [hα₀.ne']
  ring

/-- Strict positivity `0 < case2ContactX α R x₀` for `x₀ ∈ regionB2 α R`. -/
theorem case2ContactX_pos {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    0 < case2ContactX α R x₀ := by
  obtain ⟨-, -, hw_lt_v⟩ := case2_signedDist_bounds_and_along_gt hα₀ hα₁ hR hx₀ hesc hxB2
  rw [case2ContactX_eq hα₀ hα₁ hR hx₀ hesc hxB2]
  exact mul_pos hα₀ (sub_pos.mpr hw_lt_v)

/-- In region `ℬ₂`, the leftmost chord contact `x`-coordinate satisfies
`case2ContactX α R x₀ < x₀ 0`. -/
theorem case2ContactX_lt_observer {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    case2ContactX α R x₀ < x₀ 0 := by
  obtain ⟨hu_gt, -, -⟩ := case2_signedDist_bounds_and_along_gt hα₀ hα₁ hR hx₀ hesc hxB2
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by nlinarith)
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  let u : ℝ := decisionLineSignedDist α x₀
  have hu_sq_lt := case2_u_sq_lt hα₀ hα₁ hR hx₀ hesc hxB2
  let w : ℝ := Real.sqrt (R ^ 2 - u ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (sub_pos.mpr hu_sq_lt)
  have hw_sq : w ^ 2 = R ^ 2 - u ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hu_sq_lt.le)
  have hdiff_eq : x₀ 0 - case2ContactX α R x₀ = α * w + β * u := by
    have hxI : case2ContactX α R x₀ = α * (aprAlong α x₀ - w) :=
      case2ContactX_eq hα₀ hα₁ hR hx₀ hesc hxB2
    rw [hxI, ← apr_x0_eq hα₀.le hα₁.le x₀]
    dsimp only [u, β]; ring
  suffices hpos : 0 < α * w + β * u by linarith
  rcases le_or_gt 0 u with hu0 | hu_neg
  · exact add_pos_of_pos_of_nonneg (mul_pos hα₀ hw_pos) (mul_nonneg hβ_pos.le hu0)
  · have hu_sq_lt_aR : u ^ 2 < (α * R) ^ 2 := by
      have hsq := (sq_lt_sq₀ (by linarith) (by positivity)).mpr (by linarith : -u < α * R)
      rwa [neg_sq] at hsq
    have hsq_cmp : (β * (-u)) ^ 2 < (α * w) ^ 2 := by
      calc
        (β * (-u)) ^ 2 = (1 - α ^ 2) * u ^ 2 := by rw [mul_pow, hβ_sq, neg_sq]
        _ < α ^ 2 * (R ^ 2 - u ^ 2) := by nlinarith
        _ = (α * w) ^ 2 := by rw [mul_pow, hw_sq]
    have hlt :=
      (sq_lt_sq₀ (mul_nonneg hβ_pos.le (by linarith)) (mul_pos hα₀ hw_pos).le).mp hsq_cmp
    linarith

/-- `case2ContactPoint α R x₀` belongs to `decisionLine α (x₀ 2) ∩ Sphere.mk (observerPos x₀) R`
and minimizes the `x`-coordinate among all points in that intersection. -/
theorem case2ContactPoint_mem_decisionLine_inter_sphere {α R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R)
    (hx₀ : 0 ≤ x₀ 0) (hesc : R < dist (observerPos x₀) (targetPos x₀))
    (hxB2 : x₀ ∈ regionB2 α R) :
    case2ContactPoint α R x₀ ∈
        decisionLine α (x₀ 2) ∩
          (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ p ∈ decisionLine α (x₀ 2) ∩
          (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))),
        case2ContactX α R x₀ ≤ p 0 := by
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  let u : ℝ := decisionLineSignedDist α x₀
  let v : ℝ := aprAlong α x₀
  have hu_sq_lt := case2_u_sq_lt hα₀ hα₁ hR hx₀ hesc hxB2
  let w : ℝ := Real.sqrt (R ^ 2 - u ^ 2)
  have hw_sq : w ^ 2 = R ^ 2 - u ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hu_sq_lt.le)
  have hxI : case2ContactX α R x₀ = α * (v - w) := case2ContactX_eq hα₀ hα₁ hR hx₀ hesc hxB2
  have hyI : case2ContactY α R x₀ - x₀ 2 = β * (v - w) :=
    case2ContactY_sub_target hα₀ hα₁ hR hx₀ hesc hxB2
  have hmem_dl : case2ContactPoint α R x₀ ∈ decisionLine α (x₀ 2) := by
    rw [mem_decisionLine_iff_slope hα₀ hα₁, case2ContactPoint_apply_zero,
      case2ContactPoint_apply_one, case2ContactY_def]
    exact ⟨(case2ContactX_pos hα₀ hα₁ hR hx₀ hesc hxB2).le, by ring⟩
  have hmem_sph : case2ContactPoint α R x₀ ∈
      (Sphere.mk (observerPos x₀) R : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [apr_sphere_iff_sq hR, case2ContactPoint_apply_zero, case2ContactPoint_apply_one]
    have hdx : x₀ 0 - case2ContactX α R x₀ = β * u - α * (-w) := by
      rw [hxI, ← apr_x0_eq hα₀.le hα₁.le x₀]; dsimp [v, u, β]; ring
    have hdy : x₀ 1 - case2ContactY α R x₀ = -(α * u + β * (-w)) := by
      have h1 : x₀ 1 - case2ContactY α R x₀ =
        (x₀ 1 - x₀ 2) - (case2ContactY α R x₀ - x₀ 2) := by ring
      rw [h1, hyI, ← apr_dy0_eq hα₀.le hα₁.le x₀]; dsimp [v, u, β]; ring
    rw [hdx, hdy, neg_sq, apr_orth_rot_sq hα₀.le hα₁.le u (-w), neg_sq, hw_sq]; ring
  refine ⟨⟨hmem_dl, hmem_sph⟩, ?_⟩
  rintro p ⟨hp_dl, hp_sph⟩
  obtain ⟨-, hp_sl⟩ := (mem_decisionLine_iff_slope hα₀ hα₁).mp hp_dl
  let vp : ℝ := p 0 / α
  have hpx : p 0 = α * vp := by dsimp [vp]; field_simp [hα₀.ne']
  have hpy : p 1 - x₀ 2 = β * vp := by
    rw [hp_sl, decisionLineSlope_def, hpx]; dsimp [β]; field_simp [hα₀.ne']
  have hs := (apr_sphere_iff_sq hR).mp hp_sph
  have hchord : (vp - v) ^ 2 = w ^ 2 := by
    have h1 : (vp - v) ^ 2 + u ^ 2 = R ^ 2 := by
      have hu_eq : -u = β * (p 0 - x₀ 0) - α * (p 1 - x₀ 1) := by
        have hsub : p 1 - x₀ 1 = (p 1 - x₀ 2) - (x₀ 1 - x₀ 2) := by ring
        rw [hsub, hpx, hpy]
        change -decisionLineSignedDist α x₀ = _
        rw [decisionLineSignedDist_apply]; dsimp only [β]; ring
      have hv_eq : vp - v = α * (p 0 - x₀ 0) + β * (p 1 - x₀ 1) := by
        have hsub : p 1 - x₀ 1 = (p 1 - x₀ 2) - (x₀ 1 - x₀ 2) := by ring
        rw [hsub, hpx, hpy, ← apr_x0_eq hα₀.le hα₁.le x₀, ← apr_dy0_eq hα₀.le hα₁.le x₀]
        dsimp only [v, β]
        calc
          vp - aprAlong α x₀ = (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (vp - aprAlong α x₀) := by
              rw [hβ_sq]; ring
          _ = α * (α * vp -
                (α * aprAlong α x₀ + Real.sqrt (1 - α ^ 2) * decisionLineSignedDist α x₀)) +
              Real.sqrt (1 - α ^ 2) *
                (Real.sqrt (1 - α ^ 2) * vp -
                  (Real.sqrt (1 - α ^ 2) * aprAlong α x₀ - α * decisionLineSignedDist α x₀)) := by
              ring
      have heq_u : u ^ 2 = (-u) ^ 2 := by ring
      rw [heq_u, hu_eq, hv_eq, add_comm]
      dsimp only [β]; rw [apr_orth_rot_sq hα₀.le hα₁.le]; linarith
    linarith [hw_sq]
  have habs_vp : |vp - v| = w :=
    (sq_eq_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [sq_abs])
  rw [hxI, hpx]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp habs_vp.le).1]) hα₀.le

/-- Closed-form orthonormal identities for `case2ApproachTime α R x₀` on `regionB2 α R`:
`case2ApproachTime α R x₀ = (v - √(R² - u²)) / √(1 - α²) = case2ContactX α R x₀ / (α √(1 - α²))`. -/
theorem case2ApproachTime_eq {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    let u : ℝ := decisionLineSignedDist α x₀
    let v : ℝ := α * x₀ 0 + Real.sqrt (1 - α ^ 2) * (x₀ 1 - x₀ 2)
    case2ApproachTime α R x₀ = (v - Real.sqrt (R ^ 2 - u ^ 2)) / Real.sqrt (1 - α ^ 2) ∧
      case2ApproachTime α R x₀ =
        case2ContactX α R x₀ / (α * Real.sqrt (1 - α ^ 2)) := by
  obtain ⟨-, -, hw_lt_v⟩ := case2_signedDist_bounds_and_along_gt hα₀ hα₁ hR hx₀ hesc hxB2
  have hβ_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hβ_sq : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by nlinarith)
  let w : ℝ := Real.sqrt (R ^ 2 - decisionLineSignedDist α x₀ ^ 2)
  have hxI : case2ContactX α R x₀ = α * (aprAlong α x₀ - w) :=
    case2ContactX_eq hα₀ hα₁ hR hx₀ hesc hxB2
  have hyI : case2ContactY α R x₀ - x₀ 2 = Real.sqrt (1 - α ^ 2) * (aprAlong α x₀ - w) :=
    case2ContactY_sub_target hα₀ hα₁ hR hx₀ hesc hxB2
  have hdist : dist (case2ContactPoint α R x₀) (targetPos x₀) = aprAlong α x₀ - w := by
    refine (sq_eq_sq₀ dist_nonneg (sub_pos.mpr hw_lt_v).le).mp ?_
    rw [apr_planar_dist_sq, case2ContactPoint_apply_zero, case2ContactPoint_apply_one,
      targetPos_apply_zero, targetPos_apply_one, sub_zero, hxI, hyI]
    calc
      (α * (aprAlong α x₀ - w)) ^ 2 + (Real.sqrt (1 - α ^ 2) * (aprAlong α x₀ - w)) ^ 2 =
          (α ^ 2 + Real.sqrt (1 - α ^ 2) ^ 2) * (aprAlong α x₀ - w) ^ 2 := by ring
      _ = (aprAlong α x₀ - w) ^ 2 := by rw [hβ_sq]; ring
  have heq₁ : case2ApproachTime α R x₀ = (aprAlong α x₀ - w) / Real.sqrt (1 - α ^ 2) := by
    rw [case2ApproachTime_def, hdist]
  refine ⟨heq₁, ?_⟩
  rw [heq₁, hxI]; field_simp [hα₀.ne', hβ_pos.ne']

/-- Strict positivity `0 < case2ApproachTime α R x₀` for `x₀ ∈ regionB2 α R`. -/
theorem case2ApproachTime_pos {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) (hx₀ : 0 ≤ x₀ 0)
    (hesc : R < dist (observerPos x₀) (targetPos x₀)) (hxB2 : x₀ ∈ regionB2 α R) :
    0 < case2ApproachTime α R x₀ := by
  obtain ⟨-, -, hw_lt_v⟩ := case2_signedDist_bounds_and_along_gt hα₀ hα₁ hR hx₀ hesc hxB2
  rw [(case2ApproachTime_eq hα₀ hα₁ hR hx₀ hesc hxB2).1]
  exact div_pos (sub_pos.mpr hw_lt_v) (Real.sqrt_pos.mpr (by nlinarith))

end Papers.arxiv_2209_11289
end
