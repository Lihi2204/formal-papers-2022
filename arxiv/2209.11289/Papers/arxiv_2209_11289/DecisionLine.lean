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

public import PaperLib.Geometry.Euclidean.ApolloniusCircle
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2209_11289.ObservationPhase

/-!
# Phase-I Objective Reductions and Decision Line Geometry

This module formalizes the opening of Section IV (`Phase - I: Approach Phase`) and Subsection IV-A
(`Decision Line`) of `arXiv:2209.11289v1`, establishing the
Phase-I Pontryagin Hamiltonian, order-isomorphism reductions of the contact bearing objective, the
Apollonius forward-ray tangency locus `decisionLine`, the reachable interception cone
`reachableCone`, the inclination angle `arccos α`, the lowest observation-circle point `W`, and the
signed perpendicular distance `decisionLineSignedDist`.

## Main declarations

- `Papers.arxiv_2209_11289.phase1Hamiltonian`,
  `Papers.arxiv_2209_11289.phase1Hamiltonian_eq_pontryaginHamiltonian`,
  `Papers.arxiv_2209_11289.phase2ObservationFormula_le_iff_cos_le`,
  `Papers.arxiv_2209_11289.cos_le_cos_iff_abs_ge_on_Icc`,
  `Papers.arxiv_2209_11289.abs_arctan_le_iff_abs_le`: Phase-I kinematic Pontryagin Hamiltonian
  and order-equivalence reductions of maximizing Phase-II observation duration to maximizing
  `cos λ`, minimizing `|λ|` on `[-π, π]`, and minimizing the tangent-ratio magnitude `|r|`.
- `Papers.arxiv_2209_11289.decisionLineSlope`, `Papers.arxiv_2209_11289.unitNorth`,
  `Papers.arxiv_2209_11289.decisionLine`, `Papers.arxiv_2209_11289.reachableCone`,
  `Papers.arxiv_2209_11289.diskBottomPoint`,
  `Papers.arxiv_2209_11289.decisionLineSignedDist`: decision-line slope `√(1 - α²) / α`, upward
  unit target velocity, Apollonius ray-tangency locus `decisionLine`, forward-ray interception cone
  `reachableCone`, lowest observation-circle point `W = (x_O, y_O - R)`, and signed perpendicular
  distance beneath the decision line.
- `Papers.arxiv_2209_11289.mem_decisionLine_iff_slope`,
  `Papers.arxiv_2209_11289.mem_decisionLine_zero_iff`,
  `Papers.arxiv_2209_11289.mem_reachableCone_iff`,
  `Papers.arxiv_2209_11289.mem_reachableCone_iff_slope`,
  `Papers.arxiv_2209_11289.angle_decisionLine_eq_arccos`,
  `Papers.arxiv_2209_11289.diskBottomPoint_mem_sphere`: linear equation of the decision line,
  slope-cone characterization of `reachableCone`, inclination angle `arccos α` with respect to the
  positive `x`-axis, and membership of `W` on the observation circle.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{sec:ApproachPhase}`, `\label{eq:anglePhase4}`:
  `phase1Hamiltonian`, `phase1Hamiltonian_eq_pontryaginHamiltonian`,
  `phase2ObservationFormula_le_iff_cos_le`, `cos_le_cos_iff_abs_ge_on_Icc`,
  `abs_arctan_le_iff_abs_le`.
- `\label{def:DL}`, `\label{eq:decisionLineY}`:
  `decisionLineSlope`, `one_add_decisionLineSlope_sq`, `unitNorth`, `decisionLine`,
  `mem_decisionLine_iff_slope`, `mem_decisionLine_zero_iff`, `reachableCone`,
  `mem_reachableCone_iff`, `mem_reachableCone_iff_slope`, `angle_decisionLine_eq_arccos`,
  `diskBottomPoint`, `diskBottomPoint_mem_sphere`, `decisionLineSignedDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open EuclideanGeometry MeasureTheory Set
open scoped Real EuclideanSpace RealInnerProductSpace

/-! ### Internal planar coordinate helpers -/

private lemma planar_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma planar_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma planar_inner (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ### Phase-I Pontryagin Hamiltonian and contact-bearing objective reductions -/

/-- Phase-I kinematic Pontryagin Hamiltonian
`ℋ_I(p, ψ) = p_{x_O} α cos ψ + p_{y_O} α sin ψ + p_{y_T}`. -/
noncomputable def phase1Hamiltonian (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) : ℝ :=
  p 0 * α * Real.cos ψ + p 1 * α * Real.sin ψ + p 2

/-- Definitional formula for `phase1Hamiltonian`. -/
lemma phase1Hamiltonian_def (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    phase1Hamiltonian α p ψ = p 0 * α * Real.cos ψ + p 1 * α * Real.sin ψ + p 2 := by
  rfl

@[simp, grind =]
lemma phase1Hamiltonian_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ψ : ℝ) :
    phase1Hamiltonian α p ψ = p 0 * α * Real.cos ψ + p 1 * α * Real.sin ψ + p 2 := by
  rfl

/-- Identification of `phase1Hamiltonian` with the normal `pontryaginHamiltonian` for
`surveillanceDynamics α` and zero running cost during Phase I. -/
theorem phase1Hamiltonian_eq_pontryaginHamiltonian (α : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (ψ : ℝ) :
    phase1Hamiltonian α p ψ =
      Dynamics.pontryaginHamiltonian (fun _ _ u ↦ surveillanceDynamics α u) 0 0 0 p ψ := by
  rw [Dynamics.pontryaginHamiltonian_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, zero_add,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, surveillanceDynamics_apply_zero,
    surveillanceDynamics_apply_one, surveillanceDynamics_apply_two, phase1Hamiltonian_apply]
  ring

/-- For `0 < α < 1` and `0 < R`, `phase2ObservationFormula α R` is order-isomorphic to `Real.cos`
on contact bearings. -/
theorem phase2ObservationFormula_le_iff_cos_le {α R lam₁ lam₂ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hR : 0 < R) :
    phase2ObservationFormula α R lam₁ ≤ phase2ObservationFormula α R lam₂ ↔
      Real.cos lam₁ ≤ Real.cos lam₂ := by
  have h1α : 0 < 1 - α ^ 2 := by nlinarith
  have h2R : 0 < 2 * R := by linarith
  rw [phase2ObservationFormula_def, phase2ObservationFormula_def, div_le_div_iff_of_pos_right h1α,
    mul_le_mul_iff_right₀ h2R, add_le_add_iff_left]

/-- On `[-π, π]`, maximizing `cos λ` is order-equivalent to minimizing `|λ|`. -/
theorem cos_le_cos_iff_abs_ge_on_Icc {lam₁ lam₂ : ℝ}
    (h₁ : lam₁ ∈ Icc (-Real.pi) Real.pi) (h₂ : lam₂ ∈ Icc (-Real.pi) Real.pi) :
    Real.cos lam₁ ≤ Real.cos lam₂ ↔ |lam₂| ≤ |lam₁| := by
  have ha₁ : |lam₁| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, abs_le.mpr h₁⟩
  have ha₂ : |lam₂| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, abs_le.mpr h₂⟩
  rw [← Real.cos_abs lam₁, ← Real.cos_abs lam₂]
  exact Real.strictAntiOn_cos.le_iff_ge ha₁ ha₂

/-- Since `arctan` is odd and strictly increasing on `ℝ`, `|arctan r₁| ≤ |arctan r₂|` holds if and
only if `|r₁| ≤ |r₂|`. -/
theorem abs_arctan_le_iff_abs_le {r₁ r₂ : ℝ} :
    |Real.arctan r₁| ≤ |Real.arctan r₂| ↔ |r₁| ≤ |r₂| := by
  have habs_arctan : ∀ r : ℝ, |Real.arctan r| = Real.arctan |r| := by
    intro r
    rcases le_or_gt 0 r with hr | hr
    · have h0 : 0 ≤ Real.arctan r := by
        rw [← Real.arctan_zero]
        exact Real.arctan_mono hr
      rw [abs_of_nonneg hr, abs_of_nonneg h0]
    · have hneg : Real.arctan r < 0 := Real.arctan_lt_zero.mpr hr
      rw [abs_of_neg hr, abs_of_neg hneg, Real.arctan_neg]
  rw [habs_arctan r₁, habs_arctan r₂]
  exact Real.arctan_le_arctan_iff

/-! ### Decision line, reachable interception cone, bottom disk point, and inclination angle -/

/-- Slope `m_DL = √(1 - α²) / α` of the decision line in the right half-plane. -/
noncomputable def decisionLineSlope (α : ℝ) : ℝ :=
  Real.sqrt (1 - α ^ 2) / α

/-- Definitional formula for `decisionLineSlope`. -/
lemma decisionLineSlope_def (α : ℝ) :
    decisionLineSlope α = Real.sqrt (1 - α ^ 2) / α := by
  rfl

/-- Strict positivity of `decisionLineSlope α` for `0 < α < 1`. -/
theorem decisionLineSlope_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < decisionLineSlope α := by
  rw [decisionLineSlope_def]
  exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) hα₀

/-- Secant-squared identity `1 + decisionLineSlope α ^ 2 = 1 / α ^ 2` for `α ∈ [-1, 1] \ {0}`. -/
theorem one_add_decisionLineSlope_sq {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≤ 1) (hα₂ : -1 ≤ α) :
    1 + decisionLineSlope α ^ 2 = 1 / α ^ 2 := by
  have h1 : 0 ≤ 1 - α ^ 2 := by nlinarith
  rw [decisionLineSlope_def, div_pow, Real.sq_sqrt h1]
  field_simp [hα₀]
  ring

/-- Unit upward velocity vector `(0, 1)` of the fixed-course target along the `+y`-axis. -/
noncomputable def unitNorth : EuclideanSpace ℝ (Fin 2) :=
  planarPoint 0 1

/-- Definitional formula for `unitNorth`. -/
lemma unitNorth_def : unitNorth = planarPoint 0 1 := by
  rfl

@[simp, grind =]
lemma unitNorth_apply_zero : unitNorth 0 = 0 := by
  rw [unitNorth_def, planarPoint_apply_zero]

@[simp, grind =]
lemma unitNorth_apply_one : unitNorth 1 = 1 := by
  rw [unitNorth_def, planarPoint_apply_one]

/-- Euclidean norm of `unitNorth` equals `1`. -/
@[simp, grind =]
theorem norm_unitNorth : ‖unitNorth‖ = 1 := by
  have hsq : ‖unitNorth‖ ^ 2 = 1 ^ 2 := by
    rw [unitNorth_def, norm_planarPoint_sq]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The **decision line** `DL(α, y_T)` in the right half-plane `0 ≤ z 0`: the locus of points `z`
whose closed Apollonius interception ball with respect to the target position `(0, y_T)` and speed
ratio `α` meets the target's forward ray `s ↦ (s • unitNorth) +ᵥ planarPoint 0 yT` (`s ≥ 0`) at a
unique nonnegative instant `s`. -/
def decisionLine (α yT : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ ∃! s : ℝ, 0 ≤ s ∧
    (s • unitNorth) +ᵥ planarPoint 0 yT ∈
      Metric.closedBall (Sphere.apolloniusCenter z (planarPoint 0 yT) α)
        (Sphere.apolloniusRadius z (planarPoint 0 yT) α)}

/-- Definitional formula for `decisionLine`. -/
lemma decisionLine_def (α yT : ℝ) :
    decisionLine α yT =
      {z | 0 ≤ z 0 ∧ ∃! s : ℝ, 0 ≤ s ∧
        (s • unitNorth) +ᵥ planarPoint 0 yT ∈
          Metric.closedBall (Sphere.apolloniusCenter z (planarPoint 0 yT) α)
            (Sphere.apolloniusRadius z (planarPoint 0 yT) α)} := by
  rfl

@[simp, grind =]
lemma mem_decisionLine_iff {α yT : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ decisionLine α yT ↔
      0 ≤ z 0 ∧ ∃! s : ℝ, 0 ≤ s ∧
        (s • unitNorth) +ᵥ planarPoint 0 yT ∈
          Metric.closedBall (Sphere.apolloniusCenter z (planarPoint 0 yT) α)
            (Sphere.apolloniusRadius z (planarPoint 0 yT) α) := by
  rfl

/-- Linear equation characterization of the decision line: for `0 < α < 1`, a planar point `z` lies
on `decisionLine α yT` if and only if `0 ≤ z 0` and `z 1 - yT = decisionLineSlope α * z 0`. -/
theorem mem_decisionLine_iff_slope {α yT : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    z ∈ decisionLine α yT ↔ 0 ≤ z 0 ∧ z 1 - yT = decisionLineSlope α * z 0 := by
  have hc : 0 < 1 - α ^ 2 := by nlinarith
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hc.le
  rw [mem_decisionLine_iff,
    Sphere.existsUnique_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ norm_unitNorth]
  have hinner : ⟪z -ᵥ planarPoint 0 yT, unitNorth⟫ = z 1 - yT := by
    rw [vsub_eq_sub, planar_inner]
    simp
  have hdist_sq : dist z (planarPoint 0 yT) ^ 2 = z 0 ^ 2 + (z 1 - yT) ^ 2 := by
    rw [planar_dist_sq]
    simp
  rw [hinner]
  refine and_congr_right fun hz0 ↦ ?_
  constructor
  · intro htan
    have hdy_nonneg : 0 ≤ z 1 - yT := by
      rw [htan]
      exact mul_nonneg hβ_pos.le dist_nonneg
    have hsq : (α * (z 1 - yT)) ^ 2 = (β * z 0) ^ 2 := by
      have h1 : (z 1 - yT) ^ 2 = β ^ 2 * dist z (planarPoint 0 yT) ^ 2 := by
        rw [htan, mul_pow]
      rw [hdist_sq, hβ_sq] at h1
      calc
        (α * (z 1 - yT)) ^ 2 = (1 - α ^ 2) * z 0 ^ 2 := by linarith
        _ = (β * z 0) ^ 2 := by rw [mul_pow, hβ_sq]
    have hlin : α * (z 1 - yT) = β * z 0 :=
      (sq_eq_sq₀ (mul_nonneg hα₀.le hdy_nonneg) (mul_nonneg hβ_pos.le hz0)).mp hsq
    rw [decisionLineSlope_def, div_mul_eq_mul_div, eq_div_iff hα₀.ne']
    linarith
  · intro hsl
    rw [decisionLineSlope_def] at hsl
    have hdy_nonneg : 0 ≤ z 1 - yT := by
      rw [hsl]
      exact mul_nonneg (div_nonneg hβ_pos.le hα₀.le) hz0
    have hsq : (z 1 - yT) ^ 2 = (β * dist z (planarPoint 0 yT)) ^ 2 := by
      rw [mul_pow, hdist_sq, hβ_sq, hsl]
      have hβ_eq : Real.sqrt (1 - α ^ 2) = β := rfl
      rw [hβ_eq]
      field_simp [hα₀.ne']
      rw [hβ_sq]
      ring
    exact (sq_eq_sq₀ hdy_nonneg (mul_nonneg hβ_pos.le dist_nonneg)).mp hsq

/-- Specialization of `mem_decisionLine_iff_slope` when the target is at the origin `yT = 0`. -/
theorem mem_decisionLine_zero_iff {α : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    z ∈ decisionLine α 0 ↔ 0 ≤ z 0 ∧ z 1 = decisionLineSlope α * z 0 := by
  simpa only [sub_zero] using mem_decisionLine_iff_slope (yT := 0) (z := z) hα₀ hα₁

/-- The **reachable interception cone** `reachableCone α yT`: the set of planar points `z` from
which an agent of speed `α` can intercept the target moving north from `(0, y_T)` at unit speed at
some nonnegative instant `s ≥ 0`. -/
def reachableCone (α yT : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ s : ℝ, 0 ≤ s ∧
    (s • unitNorth) +ᵥ planarPoint 0 yT ∈
      Metric.closedBall (Sphere.apolloniusCenter z (planarPoint 0 yT) α)
        (Sphere.apolloniusRadius z (planarPoint 0 yT) α)}

/-- Definitional formula for `reachableCone`. -/
lemma reachableCone_def (α yT : ℝ) :
    reachableCone α yT =
      {z | ∃ s : ℝ, 0 ≤ s ∧
        (s • unitNorth) +ᵥ planarPoint 0 yT ∈
          Metric.closedBall (Sphere.apolloniusCenter z (planarPoint 0 yT) α)
            (Sphere.apolloniusRadius z (planarPoint 0 yT) α)} := by
  rfl

/-- Inner-product/distance cone characterization of `reachableCone α yT` for `0 < α < 1`. -/
theorem mem_reachableCone_iff {α yT : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    z ∈ reachableCone α yT ↔
      Real.sqrt (1 - α ^ 2) * dist z (planarPoint 0 yT) ≤ z 1 - yT := by
  rw [reachableCone_def, Set.mem_ofPred_eq,
    Sphere.exists_nonneg_ray_mem_closedBall_apollonius_iff hα₀ hα₁ norm_unitNorth, vsub_eq_sub,
    planar_inner]
  simp

/-- Cartesian slope characterization of `reachableCone α yT` for `0 < α < 1`: a point `z` lies in
`reachableCone α yT` if and only if `decisionLineSlope α * |z 0| ≤ z 1 - yT`. -/
theorem mem_reachableCone_iff_slope {α yT : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    z ∈ reachableCone α yT ↔ decisionLineSlope α * |z 0| ≤ z 1 - yT := by
  have hc : 0 < 1 - α ^ 2 := by nlinarith
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hc
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt hc.le
  have hdist_sq : dist z (planarPoint 0 yT) ^ 2 = z 0 ^ 2 + (z 1 - yT) ^ 2 := by
    rw [planar_dist_sq]
    simp
  rw [mem_reachableCone_iff hα₀ hα₁, decisionLineSlope_def]
  constructor
  · intro hle
    have hdy_nonneg : 0 ≤ z 1 - yT := le_trans (mul_nonneg hβ_pos.le dist_nonneg) hle
    have hsq := (sq_le_sq₀ (mul_nonneg hβ_pos.le dist_nonneg) hdy_nonneg).mpr hle
    rw [mul_pow, hβ_sq, hdist_sq] at hsq
    have hsq2 : (β * |z 0|) ^ 2 ≤ (α * (z 1 - yT)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs, hβ_sq]
      linarith
    have hlin : β * |z 0| ≤ α * (z 1 - yT) :=
      (sq_le_sq₀ (mul_nonneg hβ_pos.le (abs_nonneg _)) (mul_nonneg hα₀.le hdy_nonneg)).mp hsq2
    rw [div_mul_eq_mul_div, div_le_iff₀ hα₀]
    linarith
  · intro hsl
    have hdy_nonneg : 0 ≤ z 1 - yT :=
      le_trans (mul_nonneg (div_nonneg hβ_pos.le hα₀.le) (abs_nonneg _)) hsl
    have hlin : β * |z 0| ≤ α * (z 1 - yT) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hα₀] at hsl
      linarith
    have hsq2 := (sq_le_sq₀ (mul_nonneg hβ_pos.le (abs_nonneg _))
      (mul_nonneg hα₀.le hdy_nonneg)).mpr hlin
    rw [mul_pow, mul_pow, sq_abs, hβ_sq] at hsq2
    refine (sq_le_sq₀ (mul_nonneg hβ_pos.le dist_nonneg) hdy_nonneg).mp ?_
    rw [mul_pow, hβ_sq, hdist_sq]
    linarith

/-- Every point on `decisionLine α yT` belongs to `reachableCone α yT`. -/
theorem decisionLine_subset_reachableCone (α yT : ℝ) :
    decisionLine α yT ⊆ reachableCone α yT := by
  rintro z ⟨-, s, hs, _⟩
  exact ⟨s, hs⟩

/-- Inclination angle of the decision line: for `0 < α < 1`, any point `z ∈ decisionLine α yT`
distinct from the target `(0, y_T)` subtends angle `arccos α` with the positive `x`-axis
`planarPoint 1 0`. -/
theorem angle_decisionLine_eq_arccos {α yT : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hz : z ∈ decisionLine α yT) (hne : z ≠ planarPoint 0 yT) :
    InnerProductGeometry.angle (z -ᵥ planarPoint 0 yT) (planarPoint 1 0) = Real.arccos α := by
  obtain ⟨hz0, hsl⟩ := (mem_decisionLine_iff_slope hα₀ hα₁).mp hz
  have hz0_pos : 0 < z 0 := by
    refine hz0.lt_of_ne' fun h0 ↦ hne ?_
    apply planar_ext
    · simpa using h0
    · simp only [planarPoint_apply_one]
      linarith [hsl, show decisionLineSlope α * z 0 = 0 by rw [h0, mul_zero]]
  let u : EuclideanSpace ℝ (Fin 2) := z -ᵥ planarPoint 0 yT
  let e₁ : EuclideanSpace ℝ (Fin 2) := planarPoint 1 0
  have hinner : ⟪u, e₁⟫ = z 0 := by
    change ⟪z - planarPoint 0 yT, planarPoint 1 0⟫ = z 0
    rw [planar_inner]
    simp
  have hnorm_e₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 ^ 2 := by
      change ‖planarPoint 1 0‖ ^ 2 = 1 ^ 2
      rw [norm_planarPoint_sq]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnorm_u : ‖u‖ = z 0 / α := by
    have hsq : ‖u‖ ^ 2 = (z 0 / α) ^ 2 := by
      change ‖z - planarPoint 0 yT‖ ^ 2 = (z 0 / α) ^ 2
      rw [← dist_eq_norm, planar_dist_sq]
      simp only [planarPoint_apply_zero, sub_zero, planarPoint_apply_one, hsl]
      calc
        z 0 ^ 2 + (decisionLineSlope α * z 0) ^ 2 =
            z 0 ^ 2 * (1 + decisionLineSlope α ^ 2) := by ring
        _ = z 0 ^ 2 * (1 / α ^ 2) := by
            rw [one_add_decisionLineSlope_sq hα₀.ne' hα₁.le (by linarith)]
        _ = (z 0 / α) ^ 2 := by ring
    exact (sq_eq_sq₀ (norm_nonneg _) (div_pos hz0_pos hα₀).le).mp hsq
  rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg u e₁)
    (InnerProductGeometry.angle_le_pi u e₁), InnerProductGeometry.cos_angle, hinner, hnorm_u,
    hnorm_e₁, mul_one, div_div_cancel₀ hz0_pos.ne']

/-- Bottom point `W = (x_O, y_O - R)` of the circular observation disk centered at `observerPos x`
with radius `R`. -/
noncomputable def diskBottomPoint (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (x 0) (x 1 - R)

/-- Definitional formula for `diskBottomPoint`. -/
lemma diskBottomPoint_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diskBottomPoint R x = planarPoint (x 0) (x 1 - R) := by
  rfl

@[simp, grind =]
lemma diskBottomPoint_apply_zero (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diskBottomPoint R x 0 = x 0 := by
  rw [diskBottomPoint_def, planarPoint_apply_zero]

@[simp, grind =]
lemma diskBottomPoint_apply_one (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    diskBottomPoint R x 1 = x 1 - R := by
  rw [diskBottomPoint_def, planarPoint_apply_one]

/-- For `0 ≤ R`, `diskBottomPoint R x` lies on the observation circle
`Sphere.mk (observerPos x) R`. -/
theorem diskBottomPoint_mem_sphere {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin 3)) :
    diskBottomPoint R x ∈ Sphere.mk (observerPos x) R := by
  rw [mem_sphere, Sphere.mk_center, Sphere.mk_radius, ← sq_eq_sq₀ dist_nonneg hR,
    diskBottomPoint_def, observerPos_def, dist_planarPoint_sq]
  ring

/-- Signed perpendicular distance `√(1 - α²) x_O - α (y_O - y_T)` of the observer `(x_O, y_O)`
beneath the decision line emanating from `(0, y_T)`. -/
noncomputable def decisionLineSignedDist (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2)

/-- Definitional formula for `decisionLineSignedDist`. -/
lemma decisionLineSignedDist_def (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    decisionLineSignedDist α x₀ = Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2) := by
  rfl

@[simp, grind =]
lemma decisionLineSignedDist_apply (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    decisionLineSignedDist α x₀ = Real.sqrt (1 - α ^ 2) * x₀ 0 - α * (x₀ 1 - x₀ 2) := by
  rfl

end Papers.arxiv_2209_11289
end
