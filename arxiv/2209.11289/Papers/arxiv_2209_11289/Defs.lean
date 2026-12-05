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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Surveillance Kinematics, Observation Sets, and Piecewise-`C¹` Trajectories

This module formalizes the state space, observation disk, escape set, terminal range manifold,
normalized observer-target dynamics, piecewise-`C¹` admissible trajectories, and single- and
two-stage constant-heading rollouts for fixed-course target surveillance (`arXiv:2209.11289v1`).

## Main declarations

- `Papers.arxiv_2209_11289.planarPoint`, `Papers.arxiv_2209_11289.spaceState`,
  `Papers.arxiv_2209_11289.observerPos`, `Papers.arxiv_2209_11289.targetPos`:
  planar Cartesian points and combined observer-target states in `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2209_11289.surveillanceObservationSet`,
  `Papers.arxiv_2209_11289.surveillanceEscapeSet`,
  `Papers.arxiv_2209_11289.surveillanceTerminalManifold`: closed observation disk `𝒪`, strict
  exterior escape region `𝒞`, and terminal range-boundary function `x_O² + (y_O - y_T)² - R²`.
- `Papers.arxiv_2209_11289.surveillanceDynamics`,
  `Papers.arxiv_2209_11289.IsSurveillanceTrajectoryOn`,
  `Papers.arxiv_2209_11289.surveillanceRollout`,
  `Papers.arxiv_2209_11289.surveillanceTwoStageRollout`: normalized kinematics
  `[α cos ψ, α sin ψ, 1]ᵀ`, piecewise-`C¹` admissible trajectories with integral and
  displacement bounds, and constant-heading rollouts.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{sec:OptimalControl}`, `\label{eq:Escape}`:
  `planarPoint`, `spaceState`, `observerPos`, `targetPos`, `dist_observerPos_targetPos_sq`,
  `surveillanceObservationSet`, `surveillanceEscapeSet`, `surveillanceTerminalManifold`.
- `\label{eq:dynamics}`: `surveillanceDynamics`, `IsSurveillanceTrajectoryOn`,
  `surveillanceRollout`, `surveillanceTwoStageRollout`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Planar and three-dimensional state-space coordinates -/

/-- Planar Cartesian point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional formula for `planarPoint`. -/
lemma planarPoint_def (x y : ℝ) : planarPoint x y = WithLp.toLp 2 ![x, y] := by
  rfl

@[simp, grind =]
lemma planarPoint_apply_zero (x y : ℝ) : planarPoint x y 0 = x := by
  rfl

@[simp, grind =]
lemma planarPoint_apply_one (x y : ℝ) : planarPoint x y 1 = y := by
  rfl

/-- Squared Euclidean norm of `planarPoint x y`. -/
lemma norm_planarPoint_sq (x y : ℝ) : ‖planarPoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, planarPoint_apply_zero,
    planarPoint_apply_one]

/-- Squared Euclidean distance between `planarPoint x₁ y₁` and `planarPoint x₂ y₂`. -/
lemma dist_planarPoint_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPoint x₁ y₁) (planarPoint x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, planarPoint_apply_zero,
    planarPoint_apply_zero, planarPoint_apply_one, planarPoint_apply_one, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- Combined observer-target state `[xO, yO, yT]ᵀ` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spaceState (xO yO yT : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xO, yO, yT]

/-- Definitional formula for `spaceState`. -/
lemma spaceState_def (xO yO yT : ℝ) : spaceState xO yO yT = WithLp.toLp 2 ![xO, yO, yT] := by
  rfl

@[simp, grind =]
lemma spaceState_apply_zero (xO yO yT : ℝ) : spaceState xO yO yT 0 = xO := by
  rfl

@[simp, grind =]
lemma spaceState_apply_one (xO yO yT : ℝ) : spaceState xO yO yT 1 = yO := by
  rfl

@[simp, grind =]
lemma spaceState_apply_two (xO yO yT : ℝ) : spaceState xO yO yT 2 = yT := by
  rfl

/-- Planar Cartesian position `(x 0, x 1)` of the observer in state `x`. -/
noncomputable def observerPos (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (x 0) (x 1)

/-- Definitional formula for `observerPos`. -/
lemma observerPos_def (x : EuclideanSpace ℝ (Fin 3)) :
    observerPos x = planarPoint (x 0) (x 1) := by
  rfl

@[simp, grind =]
lemma observerPos_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : observerPos x 0 = x 0 := by
  rfl

@[simp, grind =]
lemma observerPos_apply_one (x : EuclideanSpace ℝ (Fin 3)) : observerPos x 1 = x 1 := by
  rfl

/-- Planar Cartesian position `(0, x 2)` of the fixed-course target moving along the `y`-axis. -/
noncomputable def targetPos (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint 0 (x 2)

/-- Definitional formula for `targetPos`. -/
lemma targetPos_def (x : EuclideanSpace ℝ (Fin 3)) :
    targetPos x = planarPoint 0 (x 2) := by
  rfl

@[simp, grind =]
lemma targetPos_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : targetPos x 0 = 0 := by
  rfl

@[simp, grind =]
lemma targetPos_apply_one (x : EuclideanSpace ℝ (Fin 3)) : targetPos x 1 = x 2 := by
  rfl

/-- Squared Euclidean distance between observer and target in state `x`. -/
lemma dist_observerPos_targetPos_sq (x : EuclideanSpace ℝ (Fin 3)) :
    dist (observerPos x) (targetPos x) ^ 2 = x 0 ^ 2 + (x 1 - x 2) ^ 2 := by
  rw [observerPos_def, targetPos_def, dist_planarPoint_sq, sub_zero]

/-! ### Observation disk, escape set, and terminal manifold -/

/-- Closed circular observation set `𝒪 = {x | dist (observerPos x) (targetPos x) ≤ R}` in which
the target lies within sensor range `R` of the observer. -/
def surveillanceObservationSet (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | dist (observerPos x) (targetPos x) ≤ R}

/-- Definitional formula for `surveillanceObservationSet`. -/
lemma surveillanceObservationSet_def (R : ℝ) :
    surveillanceObservationSet R = {x | dist (observerPos x) (targetPos x) ≤ R} := by
  rfl

@[simp, grind =]
lemma mem_surveillanceObservationSet_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ surveillanceObservationSet R ↔ dist (observerPos x) (targetPos x) ≤ R := by
  rfl

/-- Algebraic characterization `x₀² + (y_O - y_T)² ≤ R²` of membership in the observation set
when `0 ≤ R`. -/
lemma mem_surveillanceObservationSet_iff_sq {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ surveillanceObservationSet R ↔ x 0 ^ 2 + (x 1 - x 2) ^ 2 ≤ R ^ 2 := by
  rw [mem_surveillanceObservationSet_iff, ← sq_le_sq₀ dist_nonneg hR,
    dist_observerPos_targetPos_sq]

/-- Membership in `surveillanceObservationSet R` is equivalent to the observer lying in the closed
disk of radius `R` centered at the target. -/
lemma mem_surveillanceObservationSet_iff_observerPos_mem_closedBall {R : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ surveillanceObservationSet R ↔ observerPos x ∈ Metric.closedBall (targetPos x) R := by
  rw [mem_surveillanceObservationSet_iff, Metric.mem_closedBall]

/-- Membership in `surveillanceObservationSet R` is equivalent to the target lying in the closed
disk of radius `R` centered at the observer. -/
lemma mem_surveillanceObservationSet_iff_targetPos_mem_closedBall {R : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ surveillanceObservationSet R ↔ targetPos x ∈ Metric.closedBall (observerPos x) R := by
  rw [mem_surveillanceObservationSet_iff, Metric.mem_closedBall, dist_comm]

/-- Open exterior escape region `𝒞 = {x | R < dist (observerPos x) (targetPos x)}` where the
target lies strictly outside the observation range `R`. -/
def surveillanceEscapeSet (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | R < dist (observerPos x) (targetPos x)}

/-- Definitional formula for `surveillanceEscapeSet`. -/
lemma surveillanceEscapeSet_def (R : ℝ) :
    surveillanceEscapeSet R = {x | R < dist (observerPos x) (targetPos x)} := by
  rfl

@[simp, grind =]
lemma mem_surveillanceEscapeSet_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ surveillanceEscapeSet R ↔ R < dist (observerPos x) (targetPos x) := by
  rfl

/-- The escape set is the set-theoretic complement of the closed observation set. -/
lemma surveillanceEscapeSet_eq_compl (R : ℝ) :
    surveillanceEscapeSet R = (surveillanceObservationSet R)ᶜ := by
  ext x
  simp [not_le]

/-- Scalar range-boundary function `m(x) = x_O² + (y_O - y_T)² - R²` defining the terminal
observation boundary `m(x) = 0`. -/
def surveillanceTerminalManifold (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ 2 + (x 1 - x 2) ^ 2 - R ^ 2

/-- Definitional formula for `surveillanceTerminalManifold`. -/
lemma surveillanceTerminalManifold_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    surveillanceTerminalManifold R x = x 0 ^ 2 + (x 1 - x 2) ^ 2 - R ^ 2 := by
  rfl

@[simp, grind =]
lemma surveillanceTerminalManifold_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    surveillanceTerminalManifold R x = x 0 ^ 2 + (x 1 - x 2) ^ 2 - R ^ 2 := by
  rfl

/-- For `0 ≤ R`, the terminal manifold function vanishes if and only if the observer-target
distance equals `R`. -/
lemma surveillanceTerminalManifold_eq_zero_iff {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin 3)} :
    surveillanceTerminalManifold R x = 0 ↔ dist (observerPos x) (targetPos x) = R := by
  rw [surveillanceTerminalManifold_apply, sub_eq_zero, ← dist_observerPos_targetPos_sq,
    sq_eq_sq₀ dist_nonneg hR]

/-! ### Controlled surveillance dynamics, trajectories, and constant-heading rollouts -/

/-- Instantaneous velocity vector `[α cos ψ, α sin ψ, 1]ᵀ` of the normalized observer-target
kinematics under observer speed ratio `α` and heading angle `ψ`. -/
noncomputable def surveillanceDynamics (α ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spaceState (α * Real.cos ψ) (α * Real.sin ψ) 1

/-- Definitional formula for `surveillanceDynamics`. -/
lemma surveillanceDynamics_def (α ψ : ℝ) :
    surveillanceDynamics α ψ = spaceState (α * Real.cos ψ) (α * Real.sin ψ) 1 := by
  rfl

@[simp, grind =]
lemma surveillanceDynamics_apply_zero (α ψ : ℝ) :
    surveillanceDynamics α ψ 0 = α * Real.cos ψ := by
  rfl

@[simp, grind =]
lemma surveillanceDynamics_apply_one (α ψ : ℝ) :
    surveillanceDynamics α ψ 1 = α * Real.sin ψ := by
  rfl

@[simp, grind =]
lemma surveillanceDynamics_apply_two (α ψ : ℝ) :
    surveillanceDynamics α ψ 2 = 1 := by
  rfl

/-- For `0 ≤ α`, the planar speed of the observer component of `surveillanceDynamics α ψ` is `α`. -/
lemma norm_observerPos_surveillanceDynamics {α : ℝ} (hα : 0 ≤ α) (ψ : ℝ) :
    ‖observerPos (surveillanceDynamics α ψ)‖ = α := by
  have hsq : ‖observerPos (surveillanceDynamics α ψ)‖ ^ 2 = α ^ 2 := by
    rw [observerPos_def, norm_planarPoint_sq, surveillanceDynamics_apply_zero,
      surveillanceDynamics_apply_one]
    calc
      (α * Real.cos ψ) ^ 2 + (α * Real.sin ψ) ^ 2 =
          α ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
      _ = α ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) hα).mp hsq

/-- A state curve `x : ℝ → EuclideanSpace ℝ (Fin 3)` driven by heading control `ψ : ℝ → ℝ` is a
**piecewise-`C¹` surveillance trajectory** on `[a, b]` if `a ≤ b`, `x` is continuous on `[a, b]`,
`t ↦ surveillanceDynamics α (ψ t)` is Bochner interval-integrable on `a..b`, and `x` has derivative
`surveillanceDynamics α (ψ t)` outside a finite set of switching instants in `(a, b)`. -/
def IsSurveillanceTrajectoryOn (α : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ)
    (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn x (Icc a b) ∧
    IntervalIntegrable (fun t ↦ surveillanceDynamics α (ψ t)) volume a b ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt x (surveillanceDynamics α (ψ t)) t

/-- Definitional formula for `IsSurveillanceTrajectoryOn`. -/
lemma isSurveillanceTrajectoryOn_def (α : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ)
    (a b : ℝ) :
    IsSurveillanceTrajectoryOn α x ψ a b =
      (a ≤ b ∧ ContinuousOn x (Icc a b) ∧
        IntervalIntegrable (fun t ↦ surveillanceDynamics α (ψ t)) volume a b ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ),
          HasDerivAt x (surveillanceDynamics α (ψ t)) t) := by
  rfl

@[simp, grind =]
lemma isSurveillanceTrajectoryOn_iff {α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ}
    {a b : ℝ} :
    IsSurveillanceTrajectoryOn α x ψ a b ↔
      a ≤ b ∧ ContinuousOn x (Icc a b) ∧
        IntervalIntegrable (fun t ↦ surveillanceDynamics α (ψ t)) volume a b ∧
        ∃ F : Finset ℝ, ∀ t ∈ Ioo a b \ (F : Set ℝ),
          HasDerivAt x (surveillanceDynamics α (ψ t)) t := by
  rfl

/-- Lower-endpoint order `a ≤ b` extracted from `IsSurveillanceTrajectoryOn α x ψ a b`. -/
lemma IsSurveillanceTrajectoryOn.le {α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ}
    {a b : ℝ} (htraj : IsSurveillanceTrajectoryOn α x ψ a b) : a ≤ b :=
  (isSurveillanceTrajectoryOn_iff.mp htraj).1

/-- Continuity of `x` on `Icc a b` extracted from `IsSurveillanceTrajectoryOn α x ψ a b`. -/
lemma IsSurveillanceTrajectoryOn.continuousOn {α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ψ : ℝ → ℝ} {a b : ℝ} (htraj : IsSurveillanceTrajectoryOn α x ψ a b) :
    ContinuousOn x (Icc a b) :=
  (isSurveillanceTrajectoryOn_iff.mp htraj).2.1

/-- Any curve is a surveillance trajectory on a degenerate zero-length horizon `[a, a]`. -/
theorem IsSurveillanceTrajectoryOn.refl (α : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ)
    (a : ℝ) : IsSurveillanceTrajectoryOn α x ψ a a := by
  refine ⟨le_rfl, ?_, IntervalIntegrable.refl, ∅, ?_⟩
  · rw [Icc_self]
    exact continuousOn_singleton x a
  · intro t ht
    simp at ht

/-- Restriction of a surveillance trajectory from `[a, b]` to any subinterval `[c, d] ⊆ [a, b]`
with `c ≤ d`. -/
theorem IsSurveillanceTrajectoryOn.mono {α : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ}
    {a b c d : ℝ} (htraj : IsSurveillanceTrajectoryOn α x ψ a b)
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IsSurveillanceTrajectoryOn α x ψ c d := by
  obtain ⟨hab, hcont, hint, F, hderiv⟩ := htraj
  have hsub_Icc : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hsub_uIcc : uIcc c d ⊆ uIcc a b := by
    rwa [uIcc_of_le hcd, uIcc_of_le hab]
  refine ⟨hcd, hcont.mono hsub_Icc, hint.mono_set hsub_uIcc, F, fun t ht ↦ ?_⟩
  exact hderiv t ⟨Ioo_subset_Ioo hac hdb ht.1, ht.2⟩

/-- Concatenation of two piecewise-`C¹` surveillance trajectories on `[a, b]` and `[b, c]` whose
states match at the junction time `b`. -/
theorem IsSurveillanceTrajectoryOn.trans {α : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ₁ ψ₂ : ℝ → ℝ} {a b c : ℝ}
    (h₁ : IsSurveillanceTrajectoryOn α x₁ ψ₁ a b)
    (h₂ : IsSurveillanceTrajectoryOn α x₂ ψ₂ b c)
    (hjoin : x₁ b = x₂ b) :
    IsSurveillanceTrajectoryOn α
      (fun t ↦ if t ≤ b then x₁ t else x₂ t)
      (fun t ↦ if t ≤ b then ψ₁ t else ψ₂ t) a c := by
  classical
  obtain ⟨hab, hcont₁, hint₁, F₁, hderiv₁⟩ := h₁
  obtain ⟨hbc, hcont₂, hint₂, F₂, hderiv₂⟩ := h₂
  have hac : a ≤ c := hab.trans hbc
  have hcont : ContinuousOn (fun t ↦ if t ≤ b then x₁ t else x₂ t) (Icc a c) := by
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine hcont₁.congr fun t ht ↦ ?_
      simp [ht.2]
    · refine hcont₂.congr fun t ht ↦ ?_
      rcases ht.1.eq_or_lt with rfl | hlt
      · simp [hjoin]
      · simp [not_le.mpr hlt]
  have hint_left :
      IntervalIntegrable (fun t ↦ surveillanceDynamics α (if t ≤ b then ψ₁ t else ψ₂ t))
        volume a b := by
    refine hint₁.congr ?_
    intro t ht
    rw [uIoc_of_le hab] at ht
    simp [ht.2]
  have hint_right :
      IntervalIntegrable (fun t ↦ surveillanceDynamics α (if t ≤ b then ψ₁ t else ψ₂ t))
        volume b c := by
    refine hint₂.congr ?_
    intro t ht
    rw [uIoc_of_le hbc] at ht
    simp [not_le.mpr ht.1]
  refine ⟨hac, hcont, hint_left.trans hint_right, F₁ ∪ F₂ ∪ {b}, fun t ht ↦ ?_⟩
  have htb_ne : t ≠ b := by
    intro h_eq
    exact ht.2 (by simp [h_eq])
  rcases lt_or_gt_of_ne htb_ne with hlt | hgt
  · have ht_F₁ : t ∉ (F₁ : Set ℝ) := fun h ↦ ht.2 (by simp [h])
    have hd := hderiv₁ t ⟨⟨ht.1.1, hlt⟩, ht_F₁⟩
    simp only [hlt.le, ↓reduceIte]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs
    simp [hs.le]
  · have ht_F₂ : t ∉ (F₂ : Set ℝ) := fun h ↦ ht.2 (by simp [h])
    have hd := hderiv₂ t ⟨⟨hgt, ht.1.2⟩, ht_F₂⟩
    simp only [not_le.mpr hgt, ↓reduceIte]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with s hs
    simp [not_le.mpr hs]

/-- Integral representation `x b = x a + ∫ t in a..b, surveillanceDynamics α (ψ t)` along a
piecewise-`C¹` surveillance trajectory. -/
theorem IsSurveillanceTrajectoryOn.eq_add_integral {α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ} {a b : ℝ}
    (htraj : IsSurveillanceTrajectoryOn α x ψ a b) :
    x b = x a + ∫ t in a..b, surveillanceDynamics α (ψ t) := by
  obtain ⟨hab, hcont, hint, F, hderiv⟩ := htraj
  have hftc : ∫ t in a..b, surveillanceDynamics α (ψ t) = x b - x a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
      ((uIcc_of_le hab).symm ▸ hcont) ?_ hint
    rw [min_eq_left hab, max_eq_right hab]
    exact hderiv
  rw [hftc, add_sub_cancel]

/-- Along any surveillance trajectory on `[a, b]`, the target `y`-coordinate advances by `b - a`. -/
theorem IsSurveillanceTrajectoryOn.target_coord_sub {α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ} {a b : ℝ}
    (htraj : IsSurveillanceTrajectoryOn α x ψ a b) :
    x b 2 - x a 2 = b - a := by
  obtain ⟨hab, hcont, _, F, hderiv⟩ := htraj
  let proj₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hcont₂ : ContinuousOn (fun t ↦ x t 2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact proj₂.continuous.comp_continuousOn hcont
  have hderiv₂ : ∀ t ∈ Ioo (min a b) (max a b) \ (F : Set ℝ),
      HasDerivAt (fun s ↦ x s 2) 1 t := by
    rw [min_eq_left hab, max_eq_right hab]
    intro t ht
    simpa [proj₂, Function.comp_def] using proj₂.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    hcont₂ hderiv₂ intervalIntegrable_const
  simpa using hftc.symm

/-- At every instant `t ∈ [a, b]` along a surveillance trajectory, `x t 2 = x a 2 + (t - a)`. -/
theorem IsSurveillanceTrajectoryOn.target_coord_eq {α : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ} {a b t : ℝ}
    (htraj : IsSurveillanceTrajectoryOn α x ψ a b) (ht : t ∈ Icc a b) :
    x t 2 = x a 2 + (t - a) := by
  have hsub := (htraj.mono le_rfl ht.1 ht.2).target_coord_sub
  linarith

private noncomputable def observerPosCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (planarPoint 1 0) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (planarPoint 0 1)

private lemma observerPosCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    observerPosCLM x = observerPos x := by
  ext i
  fin_cases i <;> simp [observerPosCLM]

/-- For `0 ≤ α`, the observer's planar displacement over `[a, b]` is at most `α * (b - a)`. -/
theorem IsSurveillanceTrajectoryOn.dist_observerPos_le {α : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ} {a b : ℝ}
    (htraj : IsSurveillanceTrajectoryOn α x ψ a b) :
    dist (observerPos (x b)) (observerPos (x a)) ≤ α * (b - a) := by
  obtain ⟨hab, hcont, hint, F, hderiv⟩ := htraj
  have hcont_obs : ContinuousOn (fun t ↦ observerPos (x t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    simpa [Function.comp_def, observerPosCLM_apply] using
      observerPosCLM.continuous.comp_continuousOn hcont
  have hderiv_obs : ∀ t ∈ Ioo (min a b) (max a b) \ (F : Set ℝ),
      HasDerivAt (fun s ↦ observerPos (x s)) (observerPos (surveillanceDynamics α (ψ t))) t := by
    rw [min_eq_left hab, max_eq_right hab]
    intro t ht
    simpa [Function.comp_def, observerPosCLM_apply] using
      observerPosCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
  have hint_obs :
      IntervalIntegrable (fun t ↦ observerPos (surveillanceDynamics α (ψ t))) volume a b := by
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn]
      simpa only [observerPosCLM_apply] using observerPosCLM.integrable_comp hint.1
    · rw [IntegrableOn]
      simpa only [observerPosCLM_apply] using observerPosCLM.integrable_comp hint.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F)
    hcont_obs hderiv_obs hint_obs
  rw [dist_eq_norm, ← hftc]
  calc
    ‖∫ t in a..b, observerPos (surveillanceDynamics α (ψ t))‖ ≤
        ∫ t in a..b, ‖observerPos (surveillanceDynamics α (ψ t))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ _ in a..b, α := by
      simp_rw [norm_observerPos_surveillanceDynamics hα]
    _ = α * (b - a) := by
      simp [mul_comm]

/-- For `0 ≤ α` and `s, t ∈ [a, b]` with `s ≤ t`, the observer's planar displacement between `s`
and `t` is bounded by `α * (t - s)`. -/
theorem IsSurveillanceTrajectoryOn.dist_observerPos_le_of_mem {α : ℝ} (hα : 0 ≤ α)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {ψ : ℝ → ℝ} {a b s t : ℝ}
    (htraj : IsSurveillanceTrajectoryOn α x ψ a b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    dist (observerPos (x t)) (observerPos (x s)) ≤ α * (t - s) :=
  (htraj.mono hs.1 hst ht.2).dist_observerPos_le hα

/-- Constant-heading straight-line state rollout `x₀ + (t - t₀) • surveillanceDynamics α ψ`
starting from state `x₀` at time `t₀`. -/
noncomputable def surveillanceRollout (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t₀ ψ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x₀ + (t - t₀) • surveillanceDynamics α ψ

/-- Definitional formula for `surveillanceRollout`. -/
lemma surveillanceRollout_def (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ ψ t : ℝ) :
    surveillanceRollout α x₀ t₀ ψ t = x₀ + (t - t₀) • surveillanceDynamics α ψ := by
  rfl

@[simp, grind =]
lemma surveillanceRollout_same (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ ψ : ℝ) :
    surveillanceRollout α x₀ t₀ ψ t₀ = x₀ := by
  simp [surveillanceRollout]

@[simp, grind =]
lemma surveillanceRollout_apply_zero (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ ψ t : ℝ) :
    surveillanceRollout α x₀ t₀ ψ t 0 = x₀ 0 + (t - t₀) * (α * Real.cos ψ) := by
  simp [surveillanceRollout]

@[simp, grind =]
lemma surveillanceRollout_apply_one (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ ψ t : ℝ) :
    surveillanceRollout α x₀ t₀ ψ t 1 = x₀ 1 + (t - t₀) * (α * Real.sin ψ) := by
  simp [surveillanceRollout]

@[simp, grind =]
lemma surveillanceRollout_apply_two (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ ψ t : ℝ) :
    surveillanceRollout α x₀ t₀ ψ t 2 = x₀ 2 + (t - t₀) := by
  simp [surveillanceRollout]

/-- Time derivative of a constant-heading rollout `surveillanceRollout`. -/
theorem hasDerivAt_surveillanceRollout (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (t₀ ψ t : ℝ) :
    HasDerivAt (surveillanceRollout α x₀ t₀ ψ) (surveillanceDynamics α ψ) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have hd : HasDerivAt (fun s : ℝ ↦ (s - t₀) • surveillanceDynamics α ψ)
      ((1 : ℝ) • surveillanceDynamics α ψ) t :=
    hsub.smul_const (surveillanceDynamics α ψ)
  rw [one_smul] at hd
  exact hd.const_add x₀

/-- A constant-heading rollout is a valid surveillance trajectory on any interval `[a, b]` with
`a ≤ b`. -/
theorem isSurveillanceTrajectoryOn_surveillanceRollout (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t₀ ψ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    IsSurveillanceTrajectoryOn α (surveillanceRollout α x₀ t₀ ψ) (fun _ ↦ ψ) a b := by
  refine ⟨hab, ?_, intervalIntegrable_const, ∅, fun t _ ↦
    hasDerivAt_surveillanceRollout α x₀ t₀ ψ t⟩
  exact fun t _ ↦ (hasDerivAt_surveillanceRollout α x₀ t₀ ψ t).continuousAt.continuousWithinAt

/-- Two-stage constant-heading rollout applying heading `ψ₁` up to switching instant `t₁` and
heading `ψ₂` thereafter from the intermediate state reached at `t₁`. -/
noncomputable def surveillanceTwoStageRollout (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t₀ t₁ ψ₁ ψ₂ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if t ≤ t₁ then surveillanceRollout α x₀ t₀ ψ₁ t
  else surveillanceRollout α (surveillanceRollout α x₀ t₀ ψ₁ t₁) t₁ ψ₂ t

/-- Definitional formula for `surveillanceTwoStageRollout`. -/
lemma surveillanceTwoStageRollout_def (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t₀ t₁ ψ₁ ψ₂ t : ℝ) :
    surveillanceTwoStageRollout α x₀ t₀ t₁ ψ₁ ψ₂ t =
      if t ≤ t₁ then surveillanceRollout α x₀ t₀ ψ₁ t
      else surveillanceRollout α (surveillanceRollout α x₀ t₀ ψ₁ t₁) t₁ ψ₂ t := by
  rfl

/-- Evaluation of `surveillanceTwoStageRollout` during the first stage `t ≤ t₁`. -/
lemma surveillanceTwoStageRollout_of_le (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t₀ t₁ ψ₁ ψ₂ : ℝ) {t : ℝ} (ht : t ≤ t₁) :
    surveillanceTwoStageRollout α x₀ t₀ t₁ ψ₁ ψ₂ t = surveillanceRollout α x₀ t₀ ψ₁ t := by
  simp [surveillanceTwoStageRollout, ht]

/-- Evaluation of `surveillanceTwoStageRollout` during the second stage `t₁ ≤ t`. -/
lemma surveillanceTwoStageRollout_of_ge (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (t₀ t₁ ψ₁ ψ₂ : ℝ) {t : ℝ} (ht : t₁ ≤ t) :
    surveillanceTwoStageRollout α x₀ t₀ t₁ ψ₁ ψ₂ t =
      surveillanceRollout α (surveillanceRollout α x₀ t₀ ψ₁ t₁) t₁ ψ₂ t := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [surveillanceTwoStageRollout]
  · simp [surveillanceTwoStageRollout, not_le.mpr hlt]

/-- A two-stage constant-heading rollout is a valid piecewise-`C¹` surveillance trajectory on
`[t₀, t₂]` whenever `t₀ ≤ t₁ ≤ t₂`. -/
theorem isSurveillanceTrajectoryOn_surveillanceTwoStageRollout (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t₀ t₁ t₂ : ℝ} (ψ₁ ψ₂ : ℝ)
    (h₀₁ : t₀ ≤ t₁) (h₁₂ : t₁ ≤ t₂) :
    IsSurveillanceTrajectoryOn α (surveillanceTwoStageRollout α x₀ t₀ t₁ ψ₁ ψ₂)
      (fun t ↦ if t ≤ t₁ then ψ₁ else ψ₂) t₀ t₂ :=
  (isSurveillanceTrajectoryOn_surveillanceRollout α x₀ t₀ ψ₁ h₀₁).trans
    (isSurveillanceTrajectoryOn_surveillanceRollout α
      (surveillanceRollout α x₀ t₀ ψ₁ t₁) t₁ ψ₂ h₁₂)
    (surveillanceRollout_same α _ t₁ ψ₂).symm

end Papers.arxiv_2209_11289
end
