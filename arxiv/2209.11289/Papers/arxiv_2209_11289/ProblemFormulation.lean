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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2209_11289.Defs

/-!
# Surveillance Objective, Relative Bearing, and State-Space Partition

This module formalizes the objective functional, two-argument target-to-observer bearing, maximum
possible observation time, variational supremum `optimalObservationTime`, universal kinematic upper
bound, and the disjoint three-region partition `ℬ₁ ⊔ ℬ₂ ⊔ ℬ₃` (`arXiv:2209.11289v1`).

## Main declarations

- `Papers.arxiv_2209_11289.surveillanceObjective`, `Papers.arxiv_2209_11289.approachTime`,
  `Papers.arxiv_2209_11289.observationDuration`: Lagrange objective `∫_{t₂}^{t_f} (-1) dt` and
  Phase-I / Phase-II durations.
- `Papers.arxiv_2209_11289.planarBearing`, `Papers.arxiv_2209_11289.targetObserverBearing`,
  `Papers.arxiv_2209_11289.maxObservationTime`: quadrant-preserving relative bearing from the
  `+y`-axis toward the `+x`-axis and maximum observation time `2R / (1 - α)`.
- `Papers.arxiv_2209_11289.achievableObservationDurations`,
  `Papers.arxiv_2209_11289.optimalObservationTime`,
  `Papers.arxiv_2209_11289.achievableObservationDurations_le_maxObservationTime`,
  `Papers.arxiv_2209_11289.optimalObservationTime_le_maxObservationTime`: variational set of
  achievable durations, its supremum, and the universal kinematic upper bound.
- `Papers.arxiv_2209_11289.regionB1`, `Papers.arxiv_2209_11289.regionB2`,
  `Papers.arxiv_2209_11289.regionB3`,
  `Papers.arxiv_2209_11289.regionB1_union_regionB2_union_regionB3_eq_univ`,
  `Papers.arxiv_2209_11289.regionB2_eq_compl_regionB1_union_regionB3`: variational three-region
  partition of `EuclideanSpace ℝ (Fin 3)` and its disjointness and exhaustion properties.

## Source correspondence

Compiled TeX in `main.tex` (`arXiv:2209.11289v1`):
- `\label{eq:ObjectiveCost}`, `\label{eq:maxObservation}`:
  `surveillanceObjective`, `approachTime`, `observationDuration`, `planarBearing`,
  `targetObserverBearing`, `maxObservationTime`, `achievableObservationDurations`,
  `optimalObservationTime`.
- `\label{def:B1}`, `\label{def:B3}`: `regionB1`, `regionB2`, `regionB3`,
  `regionB1_union_regionB2_union_regionB3_eq_univ`, `regionB2_eq_compl_regionB1_union_regionB3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_11289

open MeasureTheory Set
open scoped Real EuclideanSpace

/-! ### Objective functional, relative bearing, and variational optimal observation time -/

/-- Phase-II Lagrange cost functional `J = ∫_{t₂}^{t_f} (-1) dt` minimized by the observer. -/
noncomputable def surveillanceObjective (t₂ t_f : ℝ) : ℝ :=
  ∫ _ in t₂..t_f, (-1 : ℝ)

/-- Definitional formula for `surveillanceObjective`. -/
lemma surveillanceObjective_def (t₂ t_f : ℝ) :
    surveillanceObjective t₂ t_f = ∫ _ in t₂..t_f, (-1 : ℝ) := by
  rfl

@[simp, grind =]
lemma surveillanceObjective_eq (t₂ t_f : ℝ) :
    surveillanceObjective t₂ t_f = t₂ - t_f := by
  rw [surveillanceObjective_def, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Duration `t_apr = t₂ - t₁` of the Phase-I approach maneuver. -/
def approachTime (t₁ t₂ : ℝ) : ℝ :=
  t₂ - t₁

/-- Definitional formula for `approachTime`. -/
lemma approachTime_def (t₁ t₂ : ℝ) : approachTime t₁ t₂ = t₂ - t₁ := by
  rfl

@[simp, grind =]
lemma approachTime_apply (t₁ t₂ : ℝ) : approachTime t₁ t₂ = t₂ - t₁ := by
  rfl

/-- Duration `t_obs = t_f - t₂` of the Phase-II observation maneuver. -/
def observationDuration (t₂ t_f : ℝ) : ℝ :=
  t_f - t₂

/-- Definitional formula for `observationDuration`. -/
lemma observationDuration_def (t₂ t_f : ℝ) : observationDuration t₂ t_f = t_f - t₂ := by
  rfl

@[simp, grind =]
lemma observationDuration_apply (t₂ t_f : ℝ) : observationDuration t₂ t_f = t_f - t₂ := by
  rfl

/-- The Phase-II cost functional equals the negated observation duration `-t_obs`. -/
lemma surveillanceObjective_eq_neg_observationDuration (t₂ t_f : ℝ) :
    surveillanceObjective t₂ t_f = -observationDuration t₂ t_f := by
  simp [surveillanceObjective_eq, observationDuration_apply]

/-- Decomposition `t_apr + t_obs = t_f` of total engagement horizon initiated at `t₁ = 0`. -/
lemma add_observationDuration_eq (t₂ t_f : ℝ) :
    approachTime 0 t₂ + observationDuration t₂ t_f = t_f := by
  simp [approachTime_apply, observationDuration_apply]

/-- Two-argument planar bearing `atan2(dx, dy) = arg(dy + i dx) ∈ (-π, π]` measured clockwise from
the positive `y`-axis toward the positive `x`-axis. -/
noncomputable def planarBearing (dx dy : ℝ) : ℝ :=
  Complex.arg ⟨dy, dx⟩

/-- Definitional formula for `planarBearing`. -/
lemma planarBearing_def (dx dy : ℝ) : planarBearing dx dy = Complex.arg ⟨dy, dx⟩ := by
  rfl

@[simp]
lemma planarBearing_zero_pos {dy : ℝ} (hdy : 0 < dy) : planarBearing 0 dy = 0 := by
  rw [planarBearing_def, Complex.arg_eq_zero_iff]
  exact ⟨hdy.le, rfl⟩

/-- Every planar bearing lies in the closed interval `[-π, π]`. -/
lemma planarBearing_mem_Icc (dx dy : ℝ) : planarBearing dx dy ∈ Icc (-Real.pi) Real.pi :=
  Ioc_subset_Icc_self (Complex.arg_mem_Ioc ⟨dy, dx⟩)

private lemma norm_mk_dy_dx (dx dy : ℝ) : ‖(⟨dy, dx⟩ : ℂ)‖ = Real.sqrt (dx ^ 2 + dy ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]
  congr 1
  ring

private lemma mk_dy_dx_ne_zero {dx dy : ℝ} (h : dx ≠ 0 ∨ dy ≠ 0) : (⟨dy, dx⟩ : ℂ) ≠ 0 := by
  intro hz
  rcases h with hdx | hdy
  · exact hdx (congr_arg Complex.im hz)
  · exact hdy (congr_arg Complex.re hz)

/-- Cosine of `planarBearing dx dy` for a nonzero displacement `(dx, dy)`. -/
lemma cos_planarBearing {dx dy : ℝ} (h : dx ≠ 0 ∨ dy ≠ 0) :
    Real.cos (planarBearing dx dy) = dy / Real.sqrt (dx ^ 2 + dy ^ 2) := by
  rw [planarBearing_def, Complex.cos_arg (mk_dy_dx_ne_zero h), norm_mk_dy_dx]

/-- Sine of `planarBearing dx dy` in terms of `dx` and the Euclidean norm `√(dx² + dy²)`. -/
lemma sin_planarBearing (dx dy : ℝ) :
    Real.sin (planarBearing dx dy) = dx / Real.sqrt (dx ^ 2 + dy ^ 2) := by
  rw [planarBearing_def, Complex.sin_arg, norm_mk_dy_dx]

/-- In the open upper half-plane `0 < dy`, `planarBearing dx dy` agrees with the principal
arctangent `arctan (dx / dy)`. -/
lemma planarBearing_eq_arctan {dx dy : ℝ} (hdy : 0 < dy) :
    planarBearing dx dy = Real.arctan (dx / dy) := by
  rw [planarBearing_def]
  symm
  refine Real.arctan_eq_of_tan_eq (Complex.tan_arg ⟨dy, dx⟩) ?_
  have habs : |Complex.arg ⟨dy, dx⟩| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hdy)
  exact abs_lt.mp habs

/-- Relative bearing `λ_{TO} ∈ [-π, π]` from the target `(0, y_T)` to the observer `(x_O, y_O)` in
state `x`. -/
noncomputable def targetObserverBearing (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  planarBearing (x 0) (x 1 - x 2)

/-- Definitional formula for `targetObserverBearing`. -/
lemma targetObserverBearing_def (x : EuclideanSpace ℝ (Fin 3)) :
    targetObserverBearing x = planarBearing (x 0) (x 1 - x 2) := by
  rfl

/-- The target-to-observer relative bearing lies in `[-π, π]`. -/
lemma targetObserverBearing_mem_Icc (x : EuclideanSpace ℝ (Fin 3)) :
    targetObserverBearing x ∈ Icc (-Real.pi) Real.pi :=
  planarBearing_mem_Icc (x 0) (x 1 - x 2)

/-- On the observation boundary `dist (observerPos x) (targetPos x) = R` with `0 < R`,
`sin (targetObserverBearing x) = x 0 / R`. -/
lemma sin_targetObserverBearing {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hdist : dist (observerPos x) (targetPos x) = R) (hR : 0 < R) :
    Real.sin (targetObserverBearing x) = x 0 / R := by
  have hsq : x 0 ^ 2 + (x 1 - x 2) ^ 2 = R ^ 2 := by
    rw [← dist_observerPos_targetPos_sq, hdist]
  rw [targetObserverBearing_def, sin_planarBearing, hsq, Real.sqrt_sq hR.le]

/-- On the observation boundary `dist (observerPos x) (targetPos x) = R` with `0 < R`,
`cos (targetObserverBearing x) = (x 1 - x 2) / R`. -/
lemma cos_targetObserverBearing {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hdist : dist (observerPos x) (targetPos x) = R) (hR : 0 < R) :
    Real.cos (targetObserverBearing x) = (x 1 - x 2) / R := by
  have hsq : x 0 ^ 2 + (x 1 - x 2) ^ 2 = R ^ 2 := by
    rw [← dist_observerPos_targetPos_sq, hdist]
  have hne : x 0 ≠ 0 ∨ x 1 - x 2 ≠ 0 := by
    by_contra! h0
    rw [h0.1, h0.2] at hsq
    nlinarith
  rw [targetObserverBearing_def, cos_planarBearing hne, hsq, Real.sqrt_sq hR.le]

/-- Maximum possible Phase-II observation duration `t̄_obs = 2R / (1 - α)`. -/
noncomputable def maxObservationTime (α R : ℝ) : ℝ :=
  2 * R / (1 - α)

/-- Definitional formula for `maxObservationTime`. -/
lemma maxObservationTime_def (α R : ℝ) : maxObservationTime α R = 2 * R / (1 - α) := by
  rfl

/-- Strict positivity of `maxObservationTime α R` when `α < 1` and `0 < R`. -/
lemma maxObservationTime_pos {α R : ℝ} (hα : α < 1) (hR : 0 < R) :
    0 < maxObservationTime α R :=
  div_pos (by linarith) (sub_pos.mpr hα)

/-- Set of observation durations `d = t_f - t₂` achievable from initial state `x₀` along a
piecewise-`C¹` surveillance trajectory `x` on `[0, t_f]` that keeps `x t ∈ 𝒪` throughout the
observation interval `[t₂, t_f]`. -/
def achievableObservationDurations (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : Set ℝ :=
  {d | ∃ (t₂ t_f : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ),
    0 ≤ t₂ ∧ t₂ ≤ t_f ∧ d = t_f - t₂ ∧ x 0 = x₀ ∧
    IsSurveillanceTrajectoryOn α x ψ 0 t_f ∧
    ∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R}

/-- Definitional formula for `achievableObservationDurations`. -/
lemma achievableObservationDurations_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    achievableObservationDurations α R x₀ =
      {d | ∃ (t₂ t_f : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ),
        0 ≤ t₂ ∧ t₂ ≤ t_f ∧ d = t_f - t₂ ∧ x 0 = x₀ ∧
        IsSurveillanceTrajectoryOn α x ψ 0 t_f ∧
        ∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R} := by
  rfl

@[simp, grind =]
lemma mem_achievableObservationDurations_iff {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {d : ℝ} :
    d ∈ achievableObservationDurations α R x₀ ↔
      ∃ (t₂ t_f : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (ψ : ℝ → ℝ),
        0 ≤ t₂ ∧ t₂ ≤ t_f ∧ d = t_f - t₂ ∧ x 0 = x₀ ∧
        IsSurveillanceTrajectoryOn α x ψ 0 t_f ∧
        ∀ t ∈ Icc t₂ t_f, x t ∈ surveillanceObservationSet R := by
  rfl

/-- Variational **optimal observation time** `t_obs(x₀)` defined as the supremum of `0` and all
achievable Phase-II observation durations from initial state `x₀`. -/
noncomputable def optimalObservationTime (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sSup (insert 0 (achievableObservationDurations α R x₀))

/-- Definitional formula for `optimalObservationTime`. -/
lemma optimalObservationTime_def (α R : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    optimalObservationTime α R x₀ = sSup (insert 0 (achievableObservationDurations α R x₀)) := by
  rfl

/-- Nonemptiness of `insert 0 (achievableObservationDurations α R x₀)`. -/
lemma nonempty_insert_achievableObservationDurations (α R : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    (insert 0 (achievableObservationDurations α R x₀)).Nonempty :=
  insert_nonempty 0 _

/-- Every achievable observation duration is nonnegative. -/
lemma achievableObservationDurations_nonneg {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    (hd : d ∈ achievableObservationDurations α R x₀) : 0 ≤ d := by
  obtain ⟨t₂, t_f, _, _, _, ht₂f, rfl, -⟩ := mem_achievableObservationDurations_iff.mp hd
  exact sub_nonneg.mpr ht₂f

/-- **Universal Kinematic Upper Bound**: for `0 ≤ α < 1`, no piecewise-`C¹` surveillance trajectory
can keep the target inside the observation disk `𝒪` for longer than
`maxObservationTime α R = 2R / (1 - α)`. -/
theorem achievableObservationDurations_le_maxObservationTime {α R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) {x₀ : EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    (hd : d ∈ achievableObservationDurations α R x₀) :
    d ≤ maxObservationTime α R := by
  obtain ⟨t₂, t_f, x, ψ, ht₂, ht₂f, rfl, -, htraj, hobs⟩ :=
    mem_achievableObservationDurations_iff.mp hd
  have hmem₂ : t₂ ∈ Icc 0 t_f := ⟨ht₂, ht₂f⟩
  have hmem_f : t_f ∈ Icc 0 t_f := ⟨ht₂.trans ht₂f, le_rfl⟩
  have hobs₂ : dist (observerPos (x t₂)) (targetPos (x t₂)) ≤ R :=
    mem_surveillanceObservationSet_iff.mp (hobs t₂ ⟨le_rfl, ht₂f⟩)
  have hobs_f : dist (observerPos (x t_f)) (targetPos (x t_f)) ≤ R :=
    mem_surveillanceObservationSet_iff.mp (hobs t_f ⟨ht₂f, le_rfl⟩)
  have hdisp_obs : dist (observerPos (x t_f)) (observerPos (x t₂)) ≤ α * (t_f - t₂) :=
    htraj.dist_observerPos_le_of_mem hα₀ hmem₂ hmem_f ht₂f
  have hdisp_tgt : dist (targetPos (x t_f)) (targetPos (x t₂)) = t_f - t₂ := by
    have hsub : x t_f 2 - x t₂ 2 = t_f - t₂ :=
      (htraj.mono ht₂ ht₂f le_rfl).target_coord_sub
    have hsq : dist (targetPos (x t_f)) (targetPos (x t₂)) ^ 2 = (t_f - t₂) ^ 2 := by
      rw [targetPos_def, targetPos_def, dist_planarPoint_sq, sub_self, hsub]
      ring
    exact (sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr ht₂f)).mp hsq
  have htri : t_f - t₂ ≤ 2 * R + α * (t_f - t₂) := by
    calc
      t_f - t₂ = dist (targetPos (x t_f)) (targetPos (x t₂)) := hdisp_tgt.symm
      _ ≤ dist (targetPos (x t_f)) (observerPos (x t_f)) +
          dist (observerPos (x t_f)) (targetPos (x t₂)) := dist_triangle _ _ _
      _ ≤ dist (targetPos (x t_f)) (observerPos (x t_f)) +
          (dist (observerPos (x t_f)) (observerPos (x t₂)) +
            dist (observerPos (x t₂)) (targetPos (x t₂))) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ = dist (observerPos (x t_f)) (targetPos (x t_f)) +
          dist (observerPos (x t_f)) (observerPos (x t₂)) +
          dist (observerPos (x t₂)) (targetPos (x t₂)) := by
        rw [dist_comm (targetPos (x t_f)), add_assoc]
      _ ≤ R + α * (t_f - t₂) + R := add_le_add (add_le_add hobs_f hdisp_obs) hobs₂
      _ = 2 * R + α * (t_f - t₂) := by ring
  rw [maxObservationTime_def, le_div_iff₀ (sub_pos.mpr hα₁)]
  linarith

/-- Boundedness above of `insert 0 (achievableObservationDurations α R x₀)` for `0 ≤ α < 1` and
`0 ≤ R`. -/
lemma bddAbove_insert_achievableObservationDurations {α R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    BddAbove (insert 0 (achievableObservationDurations α R x₀)) := by
  refine ⟨maxObservationTime α R, fun d hd ↦ ?_⟩
  rcases mem_insert_iff.mp hd with rfl | hd'
  · rw [maxObservationTime_def]
    exact div_nonneg (by linarith) (sub_nonneg.mpr hα₁.le)
  · exact achievableObservationDurations_le_maxObservationTime hα₀ hα₁ hd'

/-- Nonnegativity of `optimalObservationTime α R x₀` for `0 ≤ α < 1` and `0 ≤ R`. -/
lemma optimalObservationTime_nonneg {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R)
    (x₀ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ optimalObservationTime α R x₀ := by
  rw [optimalObservationTime_def]
  exact le_csSup (bddAbove_insert_achievableObservationDurations hα₀ hα₁ hR x₀) (mem_insert 0 _)

/-- Global upper bound `optimalObservationTime α R x₀ ≤ maxObservationTime α R` for `0 ≤ α < 1`
and `0 ≤ R`. -/
theorem optimalObservationTime_le_maxObservationTime {α R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    optimalObservationTime α R x₀ ≤ maxObservationTime α R := by
  rw [optimalObservationTime_def]
  refine csSup_le (nonempty_insert_achievableObservationDurations α R x₀) fun d hd ↦ ?_
  rcases mem_insert_iff.mp hd with rfl | hd'
  · rw [maxObservationTime_def]
    exact div_nonneg (by linarith) (sub_nonneg.mpr hα₁.le)
  · exact achievableObservationDurations_le_maxObservationTime hα₀ hα₁ hd'

/-- Every achievable observation duration is bounded above by `optimalObservationTime α R x₀`. -/
lemma le_optimalObservationTime_of_mem {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {d : ℝ}
    (hd : d ∈ achievableObservationDurations α R x₀) :
    d ≤ optimalObservationTime α R x₀ := by
  rw [optimalObservationTime_def]
  exact le_csSup (bddAbove_insert_achievableObservationDurations hα₀ hα₁ hR x₀)
    (mem_insert_of_mem 0 hd)

/-- Least-upper-bound universal property of `optimalObservationTime α R x₀` against any
nonnegative bound `B`. -/
theorem optimalObservationTime_le_iff {α R : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 ≤ R)
    {x₀ : EuclideanSpace ℝ (Fin 3)} {B : ℝ} (hB : 0 ≤ B) :
    optimalObservationTime α R x₀ ≤ B ↔
      ∀ d ∈ achievableObservationDurations α R x₀, d ≤ B := by
  rw [optimalObservationTime_def, csSup_le_iff
    (bddAbove_insert_achievableObservationDurations hα₀ hα₁ hR x₀)
    (nonempty_insert_achievableObservationDurations α R x₀), forall_mem_insert]
  exact and_iff_right hB

/-! ### Three-region state-space partition (`ℬ₁`, `ℬ₂`, `ℬ₃`) -/

/-- State-space region `ℬ₁ = {x₀ | optimalObservationTime α R x₀ = 0}` where no positive-duration
observation of the target is possible. -/
def regionB1 (α R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x₀ | optimalObservationTime α R x₀ = 0}

/-- Definitional formula for `regionB1`. -/
lemma regionB1_def (α R : ℝ) :
    regionB1 α R = {x₀ | optimalObservationTime α R x₀ = 0} := by
  rfl

@[simp, grind =]
lemma mem_regionB1_iff {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} :
    x₀ ∈ regionB1 α R ↔ optimalObservationTime α R x₀ = 0 := by
  rfl

/-- State-space region `ℬ₃ = {x₀ | optimalObservationTime α R x₀ = maxObservationTime α R}` where
the observer can achieve the maximum possible observation duration `2R / (1 - α)`. -/
def regionB3 (α R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x₀ | optimalObservationTime α R x₀ = maxObservationTime α R}

/-- Definitional formula for `regionB3`. -/
lemma regionB3_def (α R : ℝ) :
    regionB3 α R = {x₀ | optimalObservationTime α R x₀ = maxObservationTime α R} := by
  rfl

@[simp, grind =]
lemma mem_regionB3_iff {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} :
    x₀ ∈ regionB3 α R ↔ optimalObservationTime α R x₀ = maxObservationTime α R := by
  rfl

/-- State-space region `ℬ₂ = {x₀ | 0 < optimalObservationTime α R x₀ < maxObservationTime α R}`
where strictly positive, strictly sub-maximal observation duration is achievable. -/
def regionB2 (α R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x₀ | 0 < optimalObservationTime α R x₀ ∧ optimalObservationTime α R x₀ < maxObservationTime α R}

/-- Definitional formula for `regionB2`. -/
lemma regionB2_def (α R : ℝ) :
    regionB2 α R =
      {x₀ | 0 < optimalObservationTime α R x₀ ∧
        optimalObservationTime α R x₀ < maxObservationTime α R} := by
  rfl

@[simp, grind =]
lemma mem_regionB2_iff {α R : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} :
    x₀ ∈ regionB2 α R ↔
      0 < optimalObservationTime α R x₀ ∧
        optimalObservationTime α R x₀ < maxObservationTime α R := by
  rfl

/-- Disjointness of `regionB1 α R` and `regionB2 α R`. -/
lemma disjoint_regionB1_regionB2 (α R : ℝ) :
    Disjoint (regionB1 α R) (regionB2 α R) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_regionB1_iff] at hx₁
  rw [mem_regionB2_iff] at hx₂
  exact hx₂.1.ne' hx₁

/-- Disjointness of `regionB2 α R` and `regionB3 α R`. -/
lemma disjoint_regionB2_regionB3 (α R : ℝ) :
    Disjoint (regionB2 α R) (regionB3 α R) := by
  rw [Set.disjoint_left]
  intro x hx₂ hx₃
  rw [mem_regionB2_iff] at hx₂
  rw [mem_regionB3_iff] at hx₃
  exact hx₂.2.ne hx₃

/-- Disjointness of `regionB1 α R` and `regionB3 α R` when `α < 1` and `0 < R`. -/
lemma disjoint_regionB1_regionB3 {α R : ℝ} (hα₁ : α < 1) (hR : 0 < R) :
    Disjoint (regionB1 α R) (regionB3 α R) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₃
  have hpos : 0 < maxObservationTime α R := maxObservationTime_pos hα₁ hR
  linarith [mem_regionB1_iff.mp hx₁, mem_regionB3_iff.mp hx₃]

/-- For `0 ≤ α < 1` and `0 < R`, the three regions `ℬ₁`, `ℬ₂`, and `ℬ₃` exhaust the entire
observer-target state space `EuclideanSpace ℝ (Fin 3)`. -/
theorem regionB1_union_regionB2_union_regionB3_eq_univ {α R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 < R) :
    regionB1 α R ∪ regionB2 α R ∪ regionB3 α R = univ := by
  ext x₀
  simp only [mem_union, mem_regionB1_iff, mem_regionB2_iff, mem_regionB3_iff, mem_univ, iff_true]
  rcases (optimalObservationTime_nonneg hα₀ hα₁ hR.le x₀).eq_or_lt with h0 | hpos
  · exact Or.inl (Or.inl h0.symm)
  · rcases (optimalObservationTime_le_maxObservationTime hα₀ hα₁ hR.le x₀).lt_or_eq with hlt | heq
    · exact Or.inl (Or.inr ⟨hpos, hlt⟩)
    · exact Or.inr heq

/-- Complement identity `ℬ₂ = (ℬ₁ ∪ ℬ₃)ᶜ` for `0 ≤ α < 1` and `0 < R`. -/
theorem regionB2_eq_compl_regionB1_union_regionB3 {α R : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hR : 0 < R) :
    regionB2 α R = (regionB1 α R ∪ regionB3 α R)ᶜ := by
  ext x₀
  simp only [mem_regionB2_iff, mem_compl_iff, mem_union, mem_regionB1_iff, mem_regionB3_iff,
    not_or]
  have h0 : 0 ≤ optimalObservationTime α R x₀ :=
    optimalObservationTime_nonneg hα₀ hα₁ hR.le x₀
  have hmax : optimalObservationTime α R x₀ ≤ maxObservationTime α R :=
    optimalObservationTime_le_maxObservationTime hα₀ hα₁ hR.le x₀
  exact ⟨fun ⟨hpos, hlt⟩ ↦ ⟨hpos.ne', hlt.ne⟩,
    fun ⟨hne0, hnemax⟩ ↦ ⟨h0.lt_of_ne' hne0, hmax.lt_of_ne hnemax⟩⟩

end Papers.arxiv_2209_11289
end
