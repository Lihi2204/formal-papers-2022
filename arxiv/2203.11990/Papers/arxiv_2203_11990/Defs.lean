module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando H. C. Dias, David Rey, "Aircraft
   Conflict Resolution with Trajectory Recovery Using Mixed-Integer Programming",
   arXiv:2203.11990v1, https://arxiv.org/abs/2203.11990. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Euclidean.ConflictEntryTime
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Aircraft Kinematics, Velocity Boxes, and Recovery Trajectories (`arXiv:2203.11990v1`)

Core domain structures and kinematic definitions shared across the two-stage conflict avoidance
and trajectory recovery formalization of Fernando H. C. Dias and David Rey, *Aircraft Conflict
Resolution with Trajectory Recovery Using Mixed-Integer Programming* (`arXiv:2203.11990v1`,
Sections 2.1–2.3):
* planar aircraft state and waypoint specification `Aircraft`, continuous speed-rate and
  heading-deviation control `AvoidanceControl`, control box bounds `AvoidanceBounds`, and
  axis-aligned relative velocity boxes `VelocityBox` (`pairVelocityBox`);
* uniform linear avoidance kinematics (`Aircraft.avoidanceVelocity`, `Aircraft.nominalVelocity`,
  `Aircraft.avoidancePosition`, `relInitialPos`, `relAvoidanceVelocity`, `relAvoidancePosition`);
* trajectory recovery distances (`avoidanceDistance`, `recoveryDistance`), law-of-sines angle
  functional (`recoveryAngleFormula`), target-directed nominal-speed recovery velocity
  (`recoveryVelocity`), piecewise linear avoidance-recovery trajectory (`fullTrajectory`), and
  discrete recovery time grid (`gridTime`, `assignedRecoveryTime`).

## Main declarations

* `Papers.arxiv_2203_11990.Aircraft`, `Papers.arxiv_2203_11990.AvoidanceControl`,
  `Papers.arxiv_2203_11990.AvoidanceBounds`, `Papers.arxiv_2203_11990.VelocityBox`:
  canonical domain structures for aircraft, controls, admissible bounds, and velocity boxes.
* `Papers.arxiv_2203_11990.Aircraft.avoidanceVelocity`,
  `Papers.arxiv_2203_11990.Aircraft.nominalVelocity`,
  `Papers.arxiv_2203_11990.Aircraft.avoidancePosition`,
  `Papers.arxiv_2203_11990.relInitialPos`,
  `Papers.arxiv_2203_11990.relAvoidanceVelocity`,
  `Papers.arxiv_2203_11990.relAvoidancePosition`,
  `Papers.arxiv_2203_11990.pairVelocityBox`: uniform linear avoidance kinematics and canonical
  relative velocity box.
* `Papers.arxiv_2203_11990.avoidanceDistance`,
  `Papers.arxiv_2203_11990.recoveryDistance`,
  `Papers.arxiv_2203_11990.recoveryAngleFormula`,
  `Papers.arxiv_2203_11990.recoveryVelocity`,
  `Papers.arxiv_2203_11990.fullTrajectory`,
  `Papers.arxiv_2203_11990.gridTime`,
  `Papers.arxiv_2203_11990.assignedRecoveryTime`: two-phase trajectory recovery kinematics and
  discrete recovery time grid.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2203.11990v1`, Sections 2.2
and 2.3):
* Section 2.2, Eqs. `\eqref{randommotion}`, `\eqref{eq:v}`, `\eqref{eq:qbound}`,
  `\eqref{eq:tbound}`, Definition : `Aircraft`, `AvoidanceControl`,
  `AvoidanceBounds`, `VelocityBox`, `Aircraft.avoidanceVelocity`, `Aircraft.avoidancePosition`,
  `relInitialPos`, `relAvoidanceVelocity`, `relAvoidancePosition`, `pairVelocityBox`.
* Section 2.3, Eqs. `\eqref{da}`, `\eqref{dr}`, recovery angle and discrete time grid:
  `avoidanceDistance`, `recoveryDistance`, `recoveryAngleFormula`, `recoveryVelocity`,
  `fullTrajectory`, `gridTime`, `assignedRecoveryTime`.

## Formalization Notes

Uses the consistent `(cos, sin)` velocity convention of line 318, `\eqref{eq:v}`, and
`\eqref{eq:v2}`, Euclidean relative displacement `(x_i - x_j, y_i - y_j)`, and target-directed
switched recovery motion `fullTrajectory`; see `README.md#formalization-notes` for details
and counterexamples.
-/

public section

namespace Papers.arxiv_2203_11990

open EuclideanGeometry

/-! ### Aircraft parameters, controls, bounds, and velocity boxes -/

/-- Nominal planar aircraft specification: initial position, destination waypoint, nominal speed,
and nominal heading angle. -/
@[ext]
structure Aircraft where
  /-- Initial planar position `(x̂_i, ŷ_i) ∈ ℝ²`. -/
  initPos : EuclideanSpace ℝ (Fin 2)
  /-- Target destination waypoint `(x̌_i, y̌_i) ∈ ℝ²`. -/
  targetPos : EuclideanSpace ℝ (Fin 2)
  /-- Nominal ground speed `v̂_i`. -/
  initSpeed : ℝ
  /-- Nominal heading angle `θ̂_i`. -/
  initHeading : ℝ

/-- Continuous avoidance control decision for a single aircraft: speed-rate multiplier and
heading deviation angle. -/
@[ext]
structure AvoidanceControl where
  /-- Speed-rate multiplier `q_i` (`1` means nominal speed). -/
  speedRate : ℝ
  /-- Heading deviation angle `θ_i` (`0` means nominal heading). -/
  headingDev : ℝ

/-- Nominal control `(1, 0)` corresponding to zero speed and heading deviation. -/
def AvoidanceControl.nominal : AvoidanceControl where
  speedRate := 1
  headingDev := 0

@[simp, grind =]
theorem AvoidanceControl.nominal_speedRate : AvoidanceControl.nominal.speedRate = 1 := by rfl

@[simp, grind =]
theorem AvoidanceControl.nominal_headingDev : AvoidanceControl.nominal.headingDev = 0 := by rfl

/-- Lower and upper box bounds on speed rate `[q̲_i, q̄_i]` and heading deviation `[θ̲_i, θ̄_i]`. -/
@[ext]
structure AvoidanceBounds where
  /-- Lower bound `q̲_i` on speed rate. -/
  minSpeedRate : ℝ
  /-- Upper bound `q̄_i` on speed rate. -/
  maxSpeedRate : ℝ
  /-- Lower bound `θ̲_i` on heading deviation. -/
  minHeadingDev : ℝ
  /-- Upper bound `θ̄_i` on heading deviation. -/
  maxHeadingDev : ℝ

/-- Nonempty interval condition `q̲_i ≤ q̄_i ∧ θ̲_i ≤ θ̄_i` on avoidance control bounds. -/
def AvoidanceBounds.WellFormed (b : AvoidanceBounds) : Prop :=
  b.minSpeedRate ≤ b.maxSpeedRate ∧ b.minHeadingDev ≤ b.maxHeadingDev

/-- Definitional unfolding of `AvoidanceBounds.WellFormed`. -/
theorem AvoidanceBounds.wellFormed_def (b : AvoidanceBounds) :
    b.WellFormed = (b.minSpeedRate ≤ b.maxSpeedRate ∧ b.minHeadingDev ≤ b.maxHeadingDev) := by rfl

@[simp, grind =]
theorem AvoidanceBounds.wellFormed_iff (b : AvoidanceBounds) :
    b.WellFormed ↔ b.minSpeedRate ≤ b.maxSpeedRate ∧ b.minHeadingDev ≤ b.maxHeadingDev := by rfl

/-- Set of avoidance controls satisfying the speed-rate and heading-deviation bounds `b`. -/
def AvoidanceBounds.admissibleSet (b : AvoidanceBounds) : Set AvoidanceControl :=
  {u | b.minSpeedRate ≤ u.speedRate ∧ u.speedRate ≤ b.maxSpeedRate ∧
    b.minHeadingDev ≤ u.headingDev ∧ u.headingDev ≤ b.maxHeadingDev}

/-- Definitional unfolding of `AvoidanceBounds.admissibleSet`. -/
theorem AvoidanceBounds.admissibleSet_def (b : AvoidanceBounds) :
    b.admissibleSet =
      {u | b.minSpeedRate ≤ u.speedRate ∧ u.speedRate ≤ b.maxSpeedRate ∧
        b.minHeadingDev ≤ u.headingDev ∧ u.headingDev ≤ b.maxHeadingDev} := by rfl

@[simp, grind =]
theorem AvoidanceBounds.mem_admissibleSet_iff (b : AvoidanceBounds) (u : AvoidanceControl) :
    u ∈ b.admissibleSet ↔
      b.minSpeedRate ≤ u.speedRate ∧ u.speedRate ≤ b.maxSpeedRate ∧
        b.minHeadingDev ≤ u.headingDev ∧ u.headingDev ≤ b.maxHeadingDev := by rfl

/-- Axis-aligned rectangle in `ℝ²` bounding relative velocity components `(v_x, v_y)`. -/
@[ext]
structure VelocityBox where
  /-- Lower bound on relative x-velocity. -/
  minVx : ℝ
  /-- Upper bound on relative x-velocity. -/
  maxVx : ℝ
  /-- Lower bound on relative y-velocity. -/
  minVy : ℝ
  /-- Upper bound on relative y-velocity. -/
  maxVy : ℝ

/-- Set of planar velocity vectors belonging to the axis-aligned box `B`. -/
def VelocityBox.toSet (B : VelocityBox) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | B.minVx ≤ v 0 ∧ v 0 ≤ B.maxVx ∧ B.minVy ≤ v 1 ∧ v 1 ≤ B.maxVy}

/-- Definitional unfolding of `VelocityBox.toSet`. -/
theorem VelocityBox.toSet_def (B : VelocityBox) :
    B.toSet = {v | B.minVx ≤ v 0 ∧ v 0 ≤ B.maxVx ∧ B.minVy ≤ v 1 ∧ v 1 ≤ B.maxVy} := by rfl

@[simp, grind =]
theorem VelocityBox.mem_toSet_iff (B : VelocityBox) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ B.toSet ↔ B.minVx ≤ v 0 ∧ v 0 ≤ B.maxVx ∧ B.minVy ≤ v 1 ∧ v 1 ≤ B.maxVy := by rfl

/-! ### Uniform linear avoidance kinematics and canonical velocity box -/

/-- Avoidance velocity vector `q_i v̂_i (cos(θ̂_i + θ_i), sin(θ̂_i + θ_i))`. -/
noncomputable def Aircraft.avoidanceVelocity (a : Aircraft) (u : AvoidanceControl) :
    EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (u.speedRate * a.initSpeed * Real.cos (a.initHeading + u.headingDev))
    (u.speedRate * a.initSpeed * Real.sin (a.initHeading + u.headingDev))

/-- Definitional unfolding of `Aircraft.avoidanceVelocity`. -/
theorem Aircraft.avoidanceVelocity_def (a : Aircraft) (u : AvoidanceControl) :
    a.avoidanceVelocity u =
      mkVec2 (u.speedRate * a.initSpeed * Real.cos (a.initHeading + u.headingDev))
        (u.speedRate * a.initSpeed * Real.sin (a.initHeading + u.headingDev)) := by rfl

@[simp, grind =]
theorem Aircraft.avoidanceVelocity_x (a : Aircraft) (u : AvoidanceControl) :
    a.avoidanceVelocity u 0 =
      u.speedRate * a.initSpeed * Real.cos (a.initHeading + u.headingDev) := by
  simp [avoidanceVelocity_def]

@[simp, grind =]
theorem Aircraft.avoidanceVelocity_y (a : Aircraft) (u : AvoidanceControl) :
    a.avoidanceVelocity u 1 =
      u.speedRate * a.initSpeed * Real.sin (a.initHeading + u.headingDev) := by
  simp [avoidanceVelocity_def]

/-- Euclidean speed of `a.avoidanceVelocity u` equals `|q_i v̂_i|`. -/
theorem Aircraft.norm_avoidanceVelocity (a : Aircraft) (u : AvoidanceControl) :
    ‖a.avoidanceVelocity u‖ = |u.speedRate * a.initSpeed| := by
  have hsq : ‖a.avoidanceVelocity u‖ ^ 2 = |u.speedRate * a.initSpeed| ^ 2 := by
    rw [avoidanceVelocity_def, norm_sq_mkVec2, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq (a.initHeading + u.headingDev)
    linear_combination (u.speedRate * a.initSpeed) ^ 2 * hcs
  nlinarith [norm_nonneg (a.avoidanceVelocity u), abs_nonneg (u.speedRate * a.initSpeed)]

/-- Nominal velocity vector `v̂_i (cos θ̂_i, sin θ̂_i)` under `AvoidanceControl.nominal`. -/
noncomputable def Aircraft.nominalVelocity (a : Aircraft) : EuclideanSpace ℝ (Fin 2) :=
  a.avoidanceVelocity AvoidanceControl.nominal

/-- Definitional unfolding of `Aircraft.nominalVelocity`. -/
theorem Aircraft.nominalVelocity_def (a : Aircraft) :
    a.nominalVelocity = a.avoidanceVelocity AvoidanceControl.nominal := by rfl

@[simp, grind =]
theorem Aircraft.nominalVelocity_x (a : Aircraft) :
    a.nominalVelocity 0 = a.initSpeed * Real.cos a.initHeading := by
  simp [nominalVelocity_def]

@[simp, grind =]
theorem Aircraft.nominalVelocity_y (a : Aircraft) :
    a.nominalVelocity 1 = a.initSpeed * Real.sin a.initHeading := by
  simp [nominalVelocity_def]

/-- Uniform linear avoidance position `p_i(t) = p̂_i + t • v_i`. -/
noncomputable def Aircraft.avoidancePosition (a : Aircraft) (u : AvoidanceControl) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  a.initPos + t • a.avoidanceVelocity u

/-- Definitional unfolding of `Aircraft.avoidancePosition`. -/
theorem Aircraft.avoidancePosition_def (a : Aircraft) (u : AvoidanceControl) (t : ℝ) :
    a.avoidancePosition u t = a.initPos + t • a.avoidanceVelocity u := by rfl

@[simp, grind =]
theorem Aircraft.avoidancePosition_zero (a : Aircraft) (u : AvoidanceControl) :
    a.avoidancePosition u 0 = a.initPos := by
  simp [avoidancePosition_def]

@[simp, grind =]
theorem Aircraft.avoidancePosition_apply (a : Aircraft) (u : AvoidanceControl) (t : ℝ)
    (k : Fin 2) :
    a.avoidancePosition u t k = a.initPos k + t * a.avoidanceVelocity u k := by
  simp [avoidancePosition_def]

/-- Initial relative position `p̂_{ij} = p̂_i - p̂_j`. -/
def relInitialPos (ai aj : Aircraft) : EuclideanSpace ℝ (Fin 2) :=
  ai.initPos - aj.initPos

/-- Definitional unfolding of `relInitialPos`. -/
theorem relInitialPos_def (ai aj : Aircraft) :
    relInitialPos ai aj = ai.initPos - aj.initPos := by rfl

@[simp, grind =]
theorem relInitialPos_apply (ai aj : Aircraft) (k : Fin 2) :
    relInitialPos ai aj k = ai.initPos k - aj.initPos k := by
  simp [relInitialPos_def]

/-- Relative avoidance velocity `v_{ij} = v_i - v_j`. -/
noncomputable def relAvoidanceVelocity (ai aj : Aircraft) (ui uj : AvoidanceControl) :
    EuclideanSpace ℝ (Fin 2) :=
  ai.avoidanceVelocity ui - aj.avoidanceVelocity uj

/-- Definitional unfolding of `relAvoidanceVelocity`. -/
theorem relAvoidanceVelocity_def (ai aj : Aircraft) (ui uj : AvoidanceControl) :
    relAvoidanceVelocity ai aj ui uj = ai.avoidanceVelocity ui - aj.avoidanceVelocity uj := by rfl

@[simp, grind =]
theorem relAvoidanceVelocity_apply (ai aj : Aircraft) (ui uj : AvoidanceControl) (k : Fin 2) :
    relAvoidanceVelocity ai aj ui uj k = ai.avoidanceVelocity ui k - aj.avoidanceVelocity uj k := by
  simp [relAvoidanceVelocity_def]

/-- Relative avoidance position `p_{ij}(t) = p_i(t) - p_j(t)`. -/
noncomputable def relAvoidancePosition (ai aj : Aircraft) (ui uj : AvoidanceControl) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ai.avoidancePosition ui t - aj.avoidancePosition uj t

/-- Definitional unfolding of `relAvoidancePosition`. -/
theorem relAvoidancePosition_def (ai aj : Aircraft) (ui uj : AvoidanceControl) (t : ℝ) :
    relAvoidancePosition ai aj ui uj t =
      ai.avoidancePosition ui t - aj.avoidancePosition uj t := by rfl

/-- Relative avoidance position evolves linearly as `p̂_{ij} + t • v_{ij}`. -/
theorem relAvoidancePosition_eq (ai aj : Aircraft) (ui uj : AvoidanceControl) (t : ℝ) :
    relAvoidancePosition ai aj ui uj t =
      relInitialPos ai aj + t • relAvoidanceVelocity ai aj ui uj := by
  rw [relAvoidancePosition_def, Aircraft.avoidancePosition_def, Aircraft.avoidancePosition_def,
    relInitialPos_def, relAvoidanceVelocity_def, smul_sub]
  abel

/-- Canonical relative velocity box `B_{ij}` whose coordinate bounds are the exact infima and
suprema of `(v_{ij}^x, v_{ij}^y)` over admissible control pairs in `bi × bj`. -/
noncomputable def pairVelocityBox (ai aj : Aircraft) (bi bj : AvoidanceBounds) : VelocityBox where
  minVx := sInf ((fun p : AvoidanceControl × AvoidanceControl ↦
    relAvoidanceVelocity ai aj p.1 p.2 0) '' (bi.admissibleSet ×ˢ bj.admissibleSet))
  maxVx := sSup ((fun p : AvoidanceControl × AvoidanceControl ↦
    relAvoidanceVelocity ai aj p.1 p.2 0) '' (bi.admissibleSet ×ˢ bj.admissibleSet))
  minVy := sInf ((fun p : AvoidanceControl × AvoidanceControl ↦
    relAvoidanceVelocity ai aj p.1 p.2 1) '' (bi.admissibleSet ×ˢ bj.admissibleSet))
  maxVy := sSup ((fun p : AvoidanceControl × AvoidanceControl ↦
    relAvoidanceVelocity ai aj p.1 p.2 1) '' (bi.admissibleSet ×ˢ bj.admissibleSet))

/-- Definitional unfolding of `pairVelocityBox`. -/
theorem pairVelocityBox_def (ai aj : Aircraft) (bi bj : AvoidanceBounds) :
    pairVelocityBox ai aj bi bj =
      { minVx := sInf ((fun p : AvoidanceControl × AvoidanceControl ↦
          relAvoidanceVelocity ai aj p.1 p.2 0) '' (bi.admissibleSet ×ˢ bj.admissibleSet))
        maxVx := sSup ((fun p : AvoidanceControl × AvoidanceControl ↦
          relAvoidanceVelocity ai aj p.1 p.2 0) '' (bi.admissibleSet ×ˢ bj.admissibleSet))
        minVy := sInf ((fun p : AvoidanceControl × AvoidanceControl ↦
          relAvoidanceVelocity ai aj p.1 p.2 1) '' (bi.admissibleSet ×ˢ bj.admissibleSet))
        maxVy := sSup ((fun p : AvoidanceControl × AvoidanceControl ↦
          relAvoidanceVelocity ai aj p.1 p.2 1) '' (bi.admissibleSet ×ˢ bj.admissibleSet)) } := by
  rfl

/-! ### Recovery distances, angle formula, piecewise trajectory, and discrete time grid -/

/-- Distance flown during the avoidance stage up to recovery time `t_i`:
`d_i^a(t_i) = ‖p̂_i - p_i^A(t_i)‖`. -/
noncomputable def avoidanceDistance (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) : ℝ :=
  ‖a.initPos - a.avoidancePosition u tRec‖

/-- Distance remaining from the recovery turn point `p_i^A(t_i)` to the target waypoint `p̌_i`:
`d_i^r(t_i) = ‖p_i^A(t_i) - p̌_i‖`. -/
noncomputable def recoveryDistance (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) : ℝ :=
  ‖a.avoidancePosition u tRec - a.targetPos‖

/-- Definitional unfolding of `avoidanceDistance`. -/
theorem avoidanceDistance_def (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) :
    avoidanceDistance a u tRec = ‖a.initPos - a.avoidancePosition u tRec‖ := by rfl

/-- Definitional unfolding of `recoveryDistance`. -/
theorem recoveryDistance_def (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) :
    recoveryDistance a u tRec = ‖a.avoidancePosition u tRec - a.targetPos‖ := by rfl

/-- When `t_i, q_i, v̂_i ≥ 0`, the avoidance distance simplifies to `t_i q_i v̂_i`. -/
theorem avoidanceDistance_eq (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ)
    (ht : 0 ≤ tRec) (hq : 0 ≤ u.speedRate) (hv : 0 ≤ a.initSpeed) :
    avoidanceDistance a u tRec = tRec * u.speedRate * a.initSpeed := by
  have hsub : a.initPos - a.avoidancePosition u tRec = -(tRec • a.avoidanceVelocity u) := by
    rw [Aircraft.avoidancePosition_def]; abel
  rw [avoidanceDistance_def, hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
    a.norm_avoidanceVelocity u, abs_of_nonneg (mul_nonneg hq hv)]
  ring

/-- Recovery heading deviation angle `θ_i^r(t_i) = arcsin(d_i^a(t_i) sin(θ_i) / d_i^r(t_i))`. -/
noncomputable def recoveryAngleFormula (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) : ℝ :=
  Real.arcsin (avoidanceDistance a u tRec * Real.sin u.headingDev / recoveryDistance a u tRec)

/-- Definitional unfolding of `recoveryAngleFormula`. -/
theorem recoveryAngleFormula_def (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) :
    recoveryAngleFormula a u tRec =
      Real.arcsin (avoidanceDistance a u tRec * Real.sin u.headingDev /
        recoveryDistance a u tRec) := by rfl

/-- Recovery velocity vector at nominal speed `v̂_i` directed from `p_i^A(t_i)` toward `p̌_i`. -/
noncomputable def recoveryVelocity (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (a.initSpeed / recoveryDistance a u tRec) • (a.targetPos - a.avoidancePosition u tRec)

/-- Definitional unfolding of `recoveryVelocity`. -/
theorem recoveryVelocity_def (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) :
    recoveryVelocity a u tRec =
      (a.initSpeed / recoveryDistance a u tRec) •
        (a.targetPos - a.avoidancePosition u tRec) := by rfl

/-- Piecewise linear avoidance-and-recovery trajectory switching from `A_i` on `(-∞, t_i]` to
`R_i` on `[t_i, ∞)`. -/
noncomputable def fullTrajectory (a : Aircraft) (u : AvoidanceControl) (tRec t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if t ≤ tRec then
    a.avoidancePosition u t
  else
    a.avoidancePosition u tRec + (t - tRec) • recoveryVelocity a u tRec

/-- Definitional unfolding of `fullTrajectory`. -/
theorem fullTrajectory_def (a : Aircraft) (u : AvoidanceControl) (tRec t : ℝ) :
    fullTrajectory a u tRec t =
      if t ≤ tRec then
        a.avoidancePosition u t
      else
        a.avoidancePosition u tRec + (t - tRec) • recoveryVelocity a u tRec := by rfl

/-- Both branches of `fullTrajectory` agree at the switching time `t = t_i`. -/
@[simp, grind =]
theorem fullTrajectory_at_recovery (a : Aircraft) (u : AvoidanceControl) (tRec : ℝ) :
    fullTrajectory a u tRec tRec = a.avoidancePosition u tRec := by
  simp [fullTrajectory_def]

/-- On `[t_i, ∞)`, `fullTrajectory` follows the recovery ray `p_i^A(t_i) + (t - t_i) • v_i^R`. -/
theorem fullTrajectory_of_ge (a : Aircraft) (u : AvoidanceControl) {tRec t : ℝ} (ht : tRec ≤ t) :
    fullTrajectory a u tRec t =
      a.avoidancePosition u tRec + (t - tRec) • recoveryVelocity a u tRec := by
  by_cases hle : t ≤ tRec
  · obtain rfl : t = tRec := le_antisymm hle ht
    simp
  · simp [fullTrajectory_def, hle]

/-- On `(-∞, t_i]`, `fullTrajectory` follows the avoidance ray `p_i^A(t)`. -/
theorem fullTrajectory_of_le (a : Aircraft) (u : AvoidanceControl) {tRec t : ℝ} (ht : t ≤ tRec) :
    fullTrajectory a u tRec t = a.avoidancePosition u t := by
  simp [fullTrajectory_def, ht]

/-- Discrete recovery time `t_m = m ε` for period index `m : ℕ` and time step `ε`. -/
def gridTime (eps : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * eps

/-- Definitional unfolding of `gridTime`. -/
theorem gridTime_def (eps : ℝ) (m : ℕ) : gridTime eps m = (m : ℝ) * eps := by rfl

@[simp, grind =]
theorem gridTime_zero (eps : ℝ) : gridTime eps 0 = 0 := by simp [gridTime_def]

@[simp, grind =]
theorem gridTime_one (eps : ℝ) : gridTime eps 1 = eps := by simp [gridTime_def]

/-- Monotonicity of `gridTime` for `ε ≥ 0`. -/
theorem gridTime_mono {eps : ℝ} (heps : 0 ≤ eps) {m n : ℕ} (hmn : m ≤ n) :
    gridTime eps m ≤ gridTime eps n := by
  rw [gridTime_def, gridTime_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) heps

/-- Strict monotonicity of `gridTime` for `ε > 0`. -/
theorem gridTime_strictMono {eps : ℝ} (heps : 0 < eps) {m n : ℕ} (hmn : m < n) :
    gridTime eps m < gridTime eps n := by
  rw [gridTime_def, gridTime_def]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) heps

/-- Recovery time `t_i = ∑_{m ∈ T} ρ_{im} t_m` determined directly by a binary period-assignment
row `r : Fin K → Bool`. -/
def assignedRecoveryTime {K : ℕ} (eps : ℝ) (r : Fin K → Bool) : ℝ :=
  ∑ m : Fin K, (if r m then 1 else 0) * gridTime eps m

/-- Definitional unfolding of `assignedRecoveryTime`. -/
theorem assignedRecoveryTime_def {K : ℕ} (eps : ℝ) (r : Fin K → Bool) :
    assignedRecoveryTime eps r = ∑ m : Fin K, (if r m then 1 else 0) * gridTime eps m := by rfl

/-- Nonnegativity of `assignedRecoveryTime` when `ε ≥ 0`. -/
theorem assignedRecoveryTime_nonneg {K : ℕ} {eps : ℝ} (heps : 0 ≤ eps) (r : Fin K → Bool) :
    0 ≤ assignedRecoveryTime eps r := by
  rw [assignedRecoveryTime_def]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ ?_
  · cases r m <;> norm_num
  · rw [gridTime_def]; exact mul_nonneg (Nat.cast_nonneg m) heps

end Papers.arxiv_2203_11990
