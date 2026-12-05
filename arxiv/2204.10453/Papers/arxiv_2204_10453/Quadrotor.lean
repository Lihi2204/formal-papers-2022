module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2204_10453.RobustAdaptation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Numerical Case Study II: 12D 6-DOF Quadrotor in Unknown Wind Fields

This module formalizes under standard Lean axioms the 12-state 6-DOF rigid-body quadrotor
dynamical model, ZYX rotation matrix in $SO(3)$, aerodynamic drag regressor and singular-value
bounds, altitude and attitude control barrier functions, compensating CBF-QP controller,
wind-gust disturbance decomposition, and intended-domain joint instantiation of `Theorem 3` from
Section 5.2 of Black, Arabi, and Panagou, *Fixed-Time Parameter Adaptation for Safe Control
Synthesis* (`arXiv:2204.10453v2`). See `Papers/arxiv_2204_10453/README.md` for detailed
formalization notes.

## Main declarations

- **Parameters and 12D state packing**: `QuadrotorInertia`, `exampleQuadrotorInertia`,
  `mkQuadState`, `norm_mkQuadState_vel`, `inner_mkQuadState_vel`, and accessors (`quadPos`,
  `quadBodyVel`, `quadEuler`, `quadBodyRates`, `quadAlt`, `quadRoll`, `quadPitch`, `quadYaw`).
- **Kinematics, dynamics, and wind drag regressor**: `quadPosKinematicsMat`,
  `quadPosKinematicsMat_mem_orthogonalGroup`, `zyxInertialToBodyRot`,
  `zyxInertialToBodyRot_mem_specialOrthogonalGroup`, `quadEulerRatesMat`, `quadDrift`,
  `quadDrift_hover`, `quadControlMat`, `quadRelWind`, `quadDragRegressor3`,
  `quadRegressorFromRelWind`, `quadRegressor`, `nullSpace_quadRegressorFromRelWind_eq_bot_iff`,
  `minNonzeroSingularValue_and_maxSingularValue_quadRegressorFromRelWind`, `paperConstWind`,
  `paperQuadRegressor_singularValue_bounds_hover`, and `paperQuadRegressor_singularValue_bounds`.
- **Altitude/attitude CBFs, QP controller, wind gusts, and Theorem 3 instantiation**:
  `quadAltitudeCBF`, `quadAttitudeCBF`, `quadCompensatingQPCost`, `IsQuadCompensatingQPFeasible`,
  `quadCompensatingQPMat`, `quadCompensatingQPRhs`, `exists_feasible_quadCompensatingQP_hover`,
  `quadWindGustDisturbance3`, `quadWindGustDisturbance`, `quadWindGustDisturbance_eq_sub`,
  `uncertainField_quadrotor_windGust_eq`, and `quadrotor_hover_windGust_robust_fxt_adaptation`.

## Source correspondence

- Source file: `root_colorless.tex` (`arXiv:2204.10453v2`), Section 5.2 (*Quadrotor with unknown
  drag coefficients*, Eqs. (35a)–(35d), citing Beard 2008 for the 6-DOF rigid-body dynamics
  explicitly written in `v1`): `QuadrotorInertia`, `quadPosKinematicsMat`, `zyxInertialToBodyRot`,
  `quadEulerRatesMat`, `quadDrift`, `quadControlMat`, `quadRelWind`, `quadDragRegressor3`,
  `quadRegressor`, `quadAltitudeCBF`, `quadAttitudeCBF`, `quadCompensatingQPCost`,
  `IsQuadCompensatingQPFeasible`, `quadCompensatingQPMat`, `quadCompensatingQPRhs`,
  `exists_feasible_quadCompensatingQP_hover`, `quadWindGustDisturbance`,
  `quadrotor_hover_windGust_robust_fxt_adaptation`.
-/

@[expose] public section

open Filter Function Matrix Metric Set Topology
open scoped NNReal
namespace Papers.arxiv_2204_10453

private lemma ofLp_proj_contDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ⊤ (fun z : Euc d ↦ z.ofLp i) :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff

private lemma ofLp_proj_hasFDerivAt {d : ℕ} (i : Fin d) (z : Euc d) :
    HasFDerivAt (fun x : Euc d ↦ x.ofLp i) (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) z :=
  (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).hasFDerivAt

/-! ## 1. Physical Parameters and 12D State Vector API -/

section QuadrotorStateAndKinematics

/-- Physical parameters `(m, g, Ixx, Iyy, Izz)` of the 6-DOF quadrotor in Section 5.2
(Beard 2008). -/
@[ext]
structure QuadrotorInertia where
  /-- Quadrotor total mass $M$ (in $\mathrm{kg}$). -/
  mass : ℝ
  /-- Gravitational acceleration $g$ (in $\mathrm{m/s^2}$). -/
  gravity : ℝ
  /-- Roll principal moment of inertia $J_x$ (in $\mathrm{kg \cdot m^2}$). -/
  ixx : ℝ
  /-- Pitch principal moment of inertia $J_y$ (in $\mathrm{kg \cdot m^2}$). -/
  iyy : ℝ
  /-- Yaw principal moment of inertia $J_z$ (in $\mathrm{kg \cdot m^2}$). -/
  izz : ℝ

/-- Concrete benchmark parameters from Section 5.2 (`m = 1 kg`, `g = 9.81 m/s^2`,
`Ixx = Iyy = 0.01`, `Izz = 0.02`). -/
def exampleQuadrotorInertia : QuadrotorInertia where
  mass := 1
  gravity := 9.81
  ixx := 0.01
  iyy := 0.01
  izz := 0.02

/-- Definitional equality for `exampleQuadrotorInertia`. -/
theorem exampleQuadrotorInertia_def :
    exampleQuadrotorInertia = ⟨1, 9.81, 0.01, 0.01, 0.02⟩ := rfl

@[simp, grind =] theorem exampleQuadrotorInertia_mass : exampleQuadrotorInertia.mass = 1 := rfl
@[simp, grind =]
theorem exampleQuadrotorInertia_gravity : exampleQuadrotorInertia.gravity = 9.81 := rfl
@[simp, grind =] theorem exampleQuadrotorInertia_ixx : exampleQuadrotorInertia.ixx = 0.01 := rfl
@[simp, grind =] theorem exampleQuadrotorInertia_iyy : exampleQuadrotorInertia.iyy = 0.01 := rfl
@[simp, grind =] theorem exampleQuadrotorInertia_izz : exampleQuadrotorInertia.izz = 0.02 := rfl

theorem exampleQuadrotorInertia_pos :
    0 < exampleQuadrotorInertia.mass ∧ 0 < exampleQuadrotorInertia.gravity ∧
    0 < exampleQuadrotorInertia.ixx ∧ 0 < exampleQuadrotorInertia.iyy ∧
    0 < exampleQuadrotorInertia.izz := by
  simp; norm_num

/-- Pack 3D position, body velocity, Euler angles `(φ, θ, ψ)`, and body angular rates
`(p, q, r)` into a 12D state vector `Euc 12`. -/
def mkQuadState (pos vel eul rates : Euc 3) : Euc 12 :=
  WithLp.toLp 2 ![pos.ofLp 0, pos.ofLp 1, pos.ofLp 2,
    vel.ofLp 0, vel.ofLp 1, vel.ofLp 2,
    eul.ofLp 0, eul.ofLp 1, eul.ofLp 2,
    rates.ofLp 0, rates.ofLp 1, rates.ofLp 2]

/-- Definitional equality for `mkQuadState`. -/
theorem mkQuadState_def (pos vel eul rates : Euc 3) :
    mkQuadState pos vel eul rates =
      WithLp.toLp 2 ![pos.ofLp 0, pos.ofLp 1, pos.ofLp 2,
        vel.ofLp 0, vel.ofLp 1, vel.ofLp 2,
        eul.ofLp 0, eul.ofLp 1, eul.ofLp 2,
        rates.ofLp 0, rates.ofLp 1, rates.ofLp 2] := rfl

@[simp, grind =]
theorem mkQuadState_ofLp (pos vel eul rates : Euc 3) (i : Fin 12) :
    (mkQuadState pos vel eul rates).ofLp i =
      (![pos.ofLp 0, pos.ofLp 1, pos.ofLp 2,
        vel.ofLp 0, vel.ofLp 1, vel.ofLp 2,
        eul.ofLp 0, eul.ofLp 1, eul.ofLp 2,
        rates.ofLp 0, rates.ofLp 1, rates.ofLp 2] : Fin 12 → ℝ) i := rfl

@[simp, grind =]
theorem mkQuadState_zero : mkQuadState 0 0 0 0 = 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

theorem mkQuadState_add (p₁ v₁ e₁ r₁ p₂ v₂ e₂ r₂ : Euc 3) :
    mkQuadState p₁ v₁ e₁ r₁ + mkQuadState p₂ v₂ e₂ r₂ =
      mkQuadState (p₁ + p₂) (v₁ + v₂) (e₁ + e₂) (r₁ + r₂) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

theorem mkQuadState_smul (c : ℝ) (pos vel eul rates : Euc 3) :
    c • mkQuadState pos vel eul rates =
      mkQuadState (c • pos) (c • vel) (c • eul) (c • rates) := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- Euclidean norm of a velocity-only 12D state `mkQuadState 0 u 0 0`. -/
theorem norm_mkQuadState_vel (u : Euc 3) : ‖mkQuadState 0 u 0 0‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, mkQuadState_ofLp, Matrix.cons_val_zero,
    Matrix.cons_val_succ, WithLp.ofLp_zero, Pi.zero_apply, norm_zero, sq, mul_zero, zero_add,
    add_zero]
  ring

/-- Inner product of two velocity-only 12D states `mkQuadState 0 a 0 0` and
`mkQuadState 0 b 0 0`. -/
theorem inner_mkQuadState_vel (a b : Euc 3) :
    inner ℝ (mkQuadState 0 a 0 0) (mkQuadState 0 b 0 0) = inner ℝ a b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, mkQuadState_ofLp,
    Matrix.cons_val_zero, Matrix.cons_val_succ, WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
    zero_add, add_zero]
  rfl

/-- Inertial position `(X, Y, Z)` of a 12D quadrotor state. -/
def quadPos (x : Euc 12) : Euc 3 := !₂[x.ofLp 0, x.ofLp 1, x.ofLp 2]
/-- Body-frame linear velocity `(u, v, w)` of a 12D quadrotor state. -/
def quadBodyVel (x : Euc 12) : Euc 3 := !₂[x.ofLp 3, x.ofLp 4, x.ofLp 5]
/-- Euler angles `(φ, θ, ψ)` of a 12D quadrotor state. -/
def quadEuler (x : Euc 12) : Euc 3 := !₂[x.ofLp 6, x.ofLp 7, x.ofLp 8]
/-- Body-frame angular rates `(p, q, r)` of a 12D quadrotor state. -/
def quadBodyRates (x : Euc 12) : Euc 3 := !₂[x.ofLp 9, x.ofLp 10, x.ofLp 11]
/-- Inertial altitude `Z` (`x_2`). -/
def quadAlt (x : Euc 12) : ℝ := x.ofLp 2
/-- Roll angle `φ` (`x_6`). -/
def quadRoll (x : Euc 12) : ℝ := x.ofLp 6
/-- Pitch angle `θ` (`x_7`). -/
def quadPitch (x : Euc 12) : ℝ := x.ofLp 7
/-- Yaw angle `ψ` (`x_8`). -/
def quadYaw (x : Euc 12) : ℝ := x.ofLp 8

theorem quadPos_def (x : Euc 12) : quadPos x = !₂[x.ofLp 0, x.ofLp 1, x.ofLp 2] := rfl
theorem quadBodyVel_def (x : Euc 12) : quadBodyVel x = !₂[x.ofLp 3, x.ofLp 4, x.ofLp 5] := rfl
theorem quadEuler_def (x : Euc 12) : quadEuler x = !₂[x.ofLp 6, x.ofLp 7, x.ofLp 8] := rfl
theorem quadBodyRates_def (x : Euc 12) : quadBodyRates x = !₂[x.ofLp 9, x.ofLp 10, x.ofLp 11] :=
  rfl
theorem quadAlt_def (x : Euc 12) : quadAlt x = x.ofLp 2 := rfl
theorem quadRoll_def (x : Euc 12) : quadRoll x = x.ofLp 6 := rfl
theorem quadPitch_def (x : Euc 12) : quadPitch x = x.ofLp 7 := rfl
theorem quadYaw_def (x : Euc 12) : quadYaw x = x.ofLp 8 := rfl

@[simp, grind =] theorem quadPos_zero : quadPos 0 = 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadPos]
@[simp, grind =] theorem quadBodyVel_zero : quadBodyVel 0 = 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadBodyVel]
@[simp, grind =] theorem quadEuler_zero : quadEuler 0 = 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadEuler]
@[simp, grind =] theorem quadBodyRates_zero : quadBodyRates 0 = 0 := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadBodyRates]
@[simp, grind =] theorem quadAlt_zero : quadAlt 0 = 0 := rfl
@[simp, grind =] theorem quadRoll_zero : quadRoll 0 = 0 := rfl
@[simp, grind =] theorem quadPitch_zero : quadPitch 0 = 0 := rfl
@[simp, grind =] theorem quadYaw_zero : quadYaw 0 = 0 := rfl

@[simp, grind =] theorem quadPos_mkQuadState (pos vel eul rates : Euc 3) :
    quadPos (mkQuadState pos vel eul rates) = pos := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadPos, mkQuadState]

@[simp, grind =] theorem quadBodyVel_mkQuadState (pos vel eul rates : Euc 3) :
    quadBodyVel (mkQuadState pos vel eul rates) = vel := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadBodyVel, mkQuadState]

@[simp, grind =] theorem quadEuler_mkQuadState (pos vel eul rates : Euc 3) :
    quadEuler (mkQuadState pos vel eul rates) = eul := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadEuler, mkQuadState]

@[simp, grind =] theorem quadBodyRates_mkQuadState (pos vel eul rates : Euc 3) :
    quadBodyRates (mkQuadState pos vel eul rates) = rates := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [quadBodyRates, mkQuadState]

@[simp, grind =] theorem quadAlt_mkQuadState (pos vel eul rates : Euc 3) :
    quadAlt (mkQuadState pos vel eul rates) = pos.ofLp 2 := rfl
@[simp, grind =] theorem quadRoll_mkQuadState (pos vel eul rates : Euc 3) :
    quadRoll (mkQuadState pos vel eul rates) = eul.ofLp 0 := rfl
@[simp, grind =] theorem quadPitch_mkQuadState (pos vel eul rates : Euc 3) :
    quadPitch (mkQuadState pos vel eul rates) = eul.ofLp 1 := rfl
@[simp, grind =] theorem quadYaw_mkQuadState (pos vel eul rates : Euc 3) :
    quadYaw (mkQuadState pos vel eul rates) = eul.ofLp 2 := rfl

/-- Body-to-inertial position kinematics matrix (Section 5.2, Beard 2008) in terms of Euler
angles `(φ, θ, ψ)`. -/
noncomputable def quadPosKinematicsMat (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos θ * Real.cos ψ,
        Real.sin φ * Real.sin θ * Real.cos ψ - Real.cos φ * Real.sin ψ,
        Real.cos φ * Real.sin θ * Real.cos ψ + Real.sin φ * Real.sin ψ],
      ![Real.cos θ * Real.sin ψ,
        Real.sin φ * Real.sin θ * Real.sin ψ + Real.cos φ * Real.cos ψ,
        Real.cos φ * Real.sin θ * Real.sin ψ - Real.sin φ * Real.cos ψ],
      ![Real.sin θ,
        -Real.sin φ * Real.cos θ,
        -Real.cos φ * Real.cos θ]]

/-- Definitional equality for `quadPosKinematicsMat`. -/
theorem quadPosKinematicsMat_def (φ θ ψ : ℝ) : quadPosKinematicsMat φ θ ψ =
    Matrix.of
      ![![Real.cos θ * Real.cos ψ,
          Real.sin φ * Real.sin θ * Real.cos ψ - Real.cos φ * Real.sin ψ,
          Real.cos φ * Real.sin θ * Real.cos ψ + Real.sin φ * Real.sin ψ],
        ![Real.cos θ * Real.sin ψ,
          Real.sin φ * Real.sin θ * Real.sin ψ + Real.cos φ * Real.cos ψ,
          Real.cos φ * Real.sin θ * Real.sin ψ - Real.sin φ * Real.cos ψ],
        ![Real.sin θ,
          -Real.sin φ * Real.cos θ,
          -Real.cos φ * Real.cos θ]] := rfl

/-- Proper ZYX inertial-to-body rotation matrix $R(\phi,\theta,\psi) \in SO(3)$ matching the
upper $2\times 3$ block of `quadPosKinematicsMatᵀ` and the standard right-handed $z$-$y$-$x$
Euler convention (Section 5.2, Beard 2008). -/
noncomputable def zyxInertialToBodyRot (φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos θ * Real.cos ψ,
        Real.cos θ * Real.sin ψ,
        -Real.sin θ],
      ![Real.sin φ * Real.sin θ * Real.cos ψ - Real.cos φ * Real.sin ψ,
        Real.sin φ * Real.sin θ * Real.sin ψ + Real.cos φ * Real.cos ψ,
        Real.sin φ * Real.cos θ],
      ![Real.cos φ * Real.sin θ * Real.cos ψ + Real.sin φ * Real.sin ψ,
        Real.cos φ * Real.sin θ * Real.sin ψ - Real.sin φ * Real.cos ψ,
        Real.cos φ * Real.cos θ]]

/-- Definitional equality for `zyxInertialToBodyRot`. -/
theorem zyxInertialToBodyRot_def (φ θ ψ : ℝ) :
    zyxInertialToBodyRot φ θ ψ =
      Matrix.of
        ![![Real.cos θ * Real.cos ψ,
            Real.cos θ * Real.sin ψ,
            -Real.sin θ],
          ![Real.sin φ * Real.sin θ * Real.cos ψ - Real.cos φ * Real.sin ψ,
            Real.sin φ * Real.sin θ * Real.sin ψ + Real.cos φ * Real.cos ψ,
            Real.sin φ * Real.cos θ],
          ![Real.cos φ * Real.sin θ * Real.cos ψ + Real.sin φ * Real.sin ψ,
            Real.cos φ * Real.sin θ * Real.sin ψ - Real.sin φ * Real.cos ψ,
            Real.cos φ * Real.cos θ]] := rfl

@[simp, grind =]
theorem zyxInertialToBodyRot_zero : zyxInertialToBodyRot 0 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zyxInertialToBodyRot]

private lemma quadPosKinematicsMat_apply (φ θ ψ : ℝ) (i j : Fin 3) :
    quadPosKinematicsMat φ θ ψ i j =
      match i, j with
      | 0, 0 => Real.cos θ * Real.cos ψ
      | 0, 1 => Real.sin φ * Real.sin θ * Real.cos ψ - Real.cos φ * Real.sin ψ
      | 0, 2 => Real.cos φ * Real.sin θ * Real.cos ψ + Real.sin φ * Real.sin ψ
      | 1, 0 => Real.cos θ * Real.sin ψ
      | 1, 1 => Real.sin φ * Real.sin θ * Real.sin ψ + Real.cos φ * Real.cos ψ
      | 1, 2 => Real.cos φ * Real.sin θ * Real.sin ψ - Real.sin φ * Real.cos ψ
      | 2, 0 => Real.sin θ
      | 2, 1 => -Real.sin φ * Real.cos θ
      | 2, 2 => -Real.cos φ * Real.cos θ := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma zyxInertialToBodyRot_apply (φ θ ψ : ℝ) (i j : Fin 3) :
    zyxInertialToBodyRot φ θ ψ i j =
      match i, j with
      | 0, 0 => Real.cos θ * Real.cos ψ
      | 0, 1 => Real.cos θ * Real.sin ψ
      | 0, 2 => -Real.sin θ
      | 1, 0 => Real.sin φ * Real.sin θ * Real.cos ψ - Real.cos φ * Real.sin ψ
      | 1, 1 => Real.sin φ * Real.sin θ * Real.sin ψ + Real.cos φ * Real.cos ψ
      | 1, 2 => Real.sin φ * Real.cos θ
      | 2, 0 => Real.cos φ * Real.sin θ * Real.cos ψ + Real.sin φ * Real.sin ψ
      | 2, 1 => Real.cos φ * Real.sin θ * Real.sin ψ - Real.sin φ * Real.cos ψ
      | 2, 2 => Real.cos φ * Real.cos θ := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma trig_sq_sub_one (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 - 1 = 0 :=
  sub_eq_zero.mpr (Real.sin_sq_add_cos_sq x)

/-- `quadPosKinematicsMat` is orthogonal (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`). -/
theorem quadPosKinematicsMat_mem_orthogonalGroup (φ θ ψ : ℝ) :
    quadPosKinematicsMat φ θ ψ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have hcφ := trig_sq_sub_one φ; have hcθ := trig_sq_sub_one θ; have hcψ := trig_sq_sub_one ψ
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, quadPosKinematicsMat_apply, Matrix.one_apply, ite_true] <;>
    try rw [ite_eq_right_iff.mpr (by decide)]
  · linear_combination Real.cos θ ^ 2 * hcψ + hcθ
  · linear_combination Real.sin θ * Real.cos θ * Real.sin φ * hcψ
  · linear_combination Real.sin θ * Real.cos θ * Real.cos φ * hcψ
  · linear_combination Real.sin θ * Real.cos θ * Real.sin φ * hcψ
  · linear_combination (Real.sin φ ^ 2 * Real.sin θ ^ 2 + Real.cos φ ^ 2) * hcψ +
      Real.sin φ ^ 2 * hcθ + hcφ
  · linear_combination (Real.sin φ * Real.cos φ * (Real.sin θ ^ 2 - 1)) * hcψ +
      (Real.sin φ * Real.cos φ) * hcθ
  · linear_combination Real.sin θ * Real.cos θ * Real.cos φ * hcψ
  · linear_combination (Real.sin φ * Real.cos φ * (Real.sin θ ^ 2 - 1)) * hcψ +
      (Real.sin φ * Real.cos φ) * hcθ
  · linear_combination (Real.cos φ ^ 2 * Real.sin θ ^ 2 + Real.sin φ ^ 2) * hcψ +
      Real.cos φ ^ 2 * hcθ + hcφ

/-- `zyxInertialToBodyRot` lies in $SO(3)$ (`R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`). -/
theorem zyxInertialToBodyRot_mem_specialOrthogonalGroup (φ θ ψ : ℝ) :
    zyxInertialToBodyRot φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  have hcφ := trig_sq_sub_one φ; have hcθ := trig_sq_sub_one θ; have hcψ := trig_sq_sub_one ψ
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, zyxInertialToBodyRot_apply, Matrix.one_apply, ite_true] <;>
      try rw [ite_eq_right_iff.mpr (by decide)]
    · linear_combination Real.cos θ ^ 2 * hcψ + hcθ
    · linear_combination Real.sin θ * Real.cos θ * Real.sin φ * hcψ
    · linear_combination Real.sin θ * Real.cos θ * Real.cos φ * hcψ
    · linear_combination Real.sin θ * Real.cos θ * Real.sin φ * hcψ
    · linear_combination (Real.sin φ ^ 2 * Real.sin θ ^ 2 + Real.cos φ ^ 2) * hcψ +
        Real.sin φ ^ 2 * hcθ + hcφ
    · linear_combination (Real.sin φ * Real.cos φ * (Real.sin θ ^ 2 - 1)) * hcψ +
        (Real.sin φ * Real.cos φ) * hcθ
    · linear_combination Real.sin θ * Real.cos θ * Real.cos φ * hcψ
    · linear_combination (Real.sin φ * Real.cos φ * (Real.sin θ ^ 2 - 1)) * hcψ +
        (Real.sin φ * Real.cos φ) * hcθ
    · linear_combination (Real.cos φ ^ 2 * Real.sin θ ^ 2 + Real.sin φ ^ 2) * hcψ +
        Real.cos φ ^ 2 * hcθ + hcφ
  · rw [Matrix.det_fin_three]; simp only [zyxInertialToBodyRot_apply]
    linear_combination (Real.cos θ ^ 2) * hcψ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
      (Real.sin θ ^ 2) * hcψ * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hcφ + hcθ

/-- Euler-angle kinematic transformation matrix from the quadrotor model
(defined on the pitch domain $\cos \theta \ne 0$). -/
noncomputable def quadEulerRatesMat (φ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1, Real.sin φ * Real.tan θ, Real.cos φ * Real.tan θ],
      ![0, Real.cos φ, -Real.sin φ],
      ![0, Real.sin φ / Real.cos θ, Real.cos φ / Real.cos θ]]

/-- Definitional equality for `quadEulerRatesMat`. -/
theorem quadEulerRatesMat_def (φ θ : ℝ) :
    quadEulerRatesMat φ θ =
      Matrix.of
        ![![1, Real.sin φ * Real.tan θ, Real.cos φ * Real.tan θ],
          ![0, Real.cos φ, -Real.sin φ],
          ![0, Real.sin φ / Real.cos θ, Real.cos φ / Real.cos θ]] := rfl

end QuadrotorStateAndKinematics

/-! ## 2. Quadrotor Dynamics, Wind Drag Regressor, and Singular-Value Bounds -/

section QuadrotorDynamicsAndRegressor

/-- 12D drift vector field $f(\chi)$ from the 6-DOF quadrotor dynamics (Section 5.2, Beard 2008),
using the skew-symmetric rigid-body Coriolis cross-product entry $q u - p v$ of
$-(\boldsymbol{\omega} \times \boldsymbol{v}_q)$. -/
noncomputable def quadDrift (prm : QuadrotorInertia) (x : Euc 12) : Euc 12 :=
  let vel := quadBodyVel x
  let rates := quadBodyRates x
  let u := vel.ofLp 0
  let v := vel.ofLp 1
  let w := vel.ofLp 2
  let φ := quadRoll x
  let θ := quadPitch x
  let ψ := quadYaw x
  let p := rates.ofLp 0
  let q := rates.ofLp 1
  let r := rates.ofLp 2
  let posDot := (quadPosKinematicsMat φ θ ψ).toEuclideanLin vel
  let velDot : Euc 3 :=
    !₂[r * v - q * w - prm.gravity * Real.sin θ,
       p * w - r * u + prm.gravity * Real.cos θ * Real.sin φ,
       q * u - p * v + prm.gravity * Real.cos θ * Real.cos φ]
  let eulDot := (quadEulerRatesMat φ θ).toEuclideanLin rates
  let ratesDot : Euc 3 :=
    !₂[(prm.iyy - prm.izz) / prm.ixx * q * r,
       (prm.izz - prm.ixx) / prm.iyy * p * r,
       (prm.ixx - prm.iyy) / prm.izz * p * q]
  mkQuadState posDot velDot eulDot ratesDot

/-- Definitional equality for `quadDrift`. -/
theorem quadDrift_def (prm : QuadrotorInertia) (x : Euc 12) :
    quadDrift prm x =
      let vel := quadBodyVel x
      let rates := quadBodyRates x
      let posDot :=
        (quadPosKinematicsMat (quadRoll x) (quadPitch x) (quadYaw x)).toEuclideanLin vel
      let velDot : Euc 3 :=
        !₂[rates.ofLp 2 * vel.ofLp 1 - rates.ofLp 1 * vel.ofLp 2 -
             prm.gravity * Real.sin (quadPitch x),
           rates.ofLp 0 * vel.ofLp 2 - rates.ofLp 2 * vel.ofLp 0 +
             prm.gravity * Real.cos (quadPitch x) * Real.sin (quadRoll x),
           rates.ofLp 1 * vel.ofLp 0 - rates.ofLp 0 * vel.ofLp 1 +
             prm.gravity * Real.cos (quadPitch x) * Real.cos (quadRoll x)]
      let eulDot := (quadEulerRatesMat (quadRoll x) (quadPitch x)).toEuclideanLin rates
      let ratesDot : Euc 3 :=
        !₂[(prm.iyy - prm.izz) / prm.ixx * rates.ofLp 1 * rates.ofLp 2,
           (prm.izz - prm.ixx) / prm.iyy * rates.ofLp 0 * rates.ofLp 2,
           (prm.ixx - prm.iyy) / prm.izz * rates.ofLp 0 * rates.ofLp 1]
      mkQuadState posDot velDot eulDot ratesDot := rfl

@[simp, grind =]
theorem quadDrift_hover (prm : QuadrotorInertia) (pos : Euc 3) :
    quadDrift prm (mkQuadState pos 0 0 0) = mkQuadState 0 !₂[0, 0, prm.gravity] 0 0 := by
  rw [quadDrift_def]
  simp only [quadRoll_mkQuadState, Fin.isValue, PiLp.zero_apply, quadPitch_mkQuadState,
    quadYaw_mkQuadState, quadBodyVel_mkQuadState, map_zero, quadBodyRates_mkQuadState, mul_zero,
    sub_self, Real.sin_zero, Real.cos_zero, mul_one, add_zero, zero_add]
  congr 1; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp

/-- 12×4 control input matrix $g(\chi)$ acting on thrust $F$ (with $-F/M$ on $\dot{w}$) and
body torques $(\tau_\phi, \tau_\theta, \tau_\psi)$. -/
noncomputable def quadControlMat (prm : QuadrotorInertia) (_x : Euc 12) :
    Matrix (Fin 12) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 5 ∧ j = 0 then -(1 / prm.mass)
    else if i = 9 ∧ j = 1 then 1 / prm.ixx
    else if i = 10 ∧ j = 2 then 1 / prm.iyy
    else if i = 11 ∧ j = 3 then 1 / prm.izz
    else 0

/-- Definitional equality for `quadControlMat`. -/
theorem quadControlMat_def (prm : QuadrotorInertia) (x : Euc 12) :
    quadControlMat prm x =
      Matrix.of fun i j ↦
        if i = 5 ∧ j = 0 then -(1 / prm.mass)
        else if i = 9 ∧ j = 1 then 1 / prm.ixx
        else if i = 10 ∧ j = 2 then 1 / prm.iyy
        else if i = 11 ∧ j = 3 then 1 / prm.izz
        else 0 := rfl

theorem quadControlMat_apply (prm : QuadrotorInertia) (x : Euc 12) (u : Euc 4) :
    (quadControlMat prm x).toEuclideanLin u =
      mkQuadState 0 !₂[0, 0, -(u.ofLp 0 / prm.mass)] 0
        !₂[u.ofLp 1 / prm.ixx, u.ofLp 2 / prm.iyy, u.ofLp 3 / prm.izz] := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [quadControlMat, mkQuadState, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      div_eq_mul_inv, mul_comm]

/-- Body-frame relative wind velocity $v_r(\chi) = R(\phi,\theta,\psi) v_w - [u, v, w]^T$. -/
noncomputable def quadRelWind (wInertial : Euc 3) (x : Euc 12) : Euc 3 :=
  (zyxInertialToBodyRot (quadRoll x) (quadPitch x) (quadYaw x)).toEuclideanLin wInertial -
    quadBodyVel x

/-- Definitional equality for `quadRelWind`. -/
theorem quadRelWind_def (wInertial : Euc 3) (x : Euc 12) :
    quadRelWind wInertial x =
      (zyxInertialToBodyRot (quadRoll x) (quadPitch x) (quadYaw x)).toEuclideanLin wInertial -
        quadBodyVel x := rfl

/-- Relative wind at any zero-velocity level-hover state `mkQuadState pos 0 0 0` equals
`wInertial`. -/
@[simp, grind =]
theorem quadRelWind_hover (wInertial pos : Euc 3) :
    quadRelWind wInertial (mkQuadState pos 0 0 0) = wInertial := by
  rw [quadRelWind_def]
  simp

/-- Relative wind at the zero state equals `wInertial`. -/
@[simp, grind =]
theorem quadRelWind_zero (wInertial : Euc 3) : quadRelWind wInertial 0 = wInertial := by
  rw [← mkQuadState_zero, quadRelWind_hover]

/-- 3×3 aerodynamic drag regressor block
$\Delta_a(\chi) = K_\Delta \frac{\|v_r\|}{M}\,\mathrm{diag}(v_{r,1}, v_{r,2}, v_{r,3})$
(the core factor $\|v_r\|\,\mathrm{diag}(v_{r,1}, v_{r,2}, v_{r,3})$ prior to $K_\Delta / M$). -/
noncomputable def quadDragRegressor3 (vRel : Euc 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun i ↦ ‖vRel‖ * vRel.ofLp i

/-- Definitional equality for `quadDragRegressor3`. -/
theorem quadDragRegressor3_def (vRel : Euc 3) :
    quadDragRegressor3 vRel = Matrix.diagonal fun i ↦ ‖vRel‖ * vRel.ofLp i := rfl

@[simp, grind =]
theorem quadDragRegressor3_toEuclideanLin_ofLp (vRel c : Euc 3) (i : Fin 3) :
    ((quadDragRegressor3 vRel).toEuclideanLin c).ofLp i = (‖vRel‖ * vRel.ofLp i) * c.ofLp i := by
  simp [quadDragRegressor3, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Full 12×3 aerodynamic drag regressor
$\Delta(\chi) = [0_{3\times 3}; \Delta_a(\chi); 0_{6\times 3}]$
formed from relative wind $v_r$ and drag scaling $K_\Delta > 0$. -/
noncomputable def quadRegressorFromRelWind (prm : QuadrotorInertia) (kΔ : ℝ) (vRel : Euc 3) :
    Matrix (Fin 12) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 3 ∧ j = 0 then kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp 0
    else if i = 4 ∧ j = 1 then kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp 1
    else if i = 5 ∧ j = 2 then kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp 2
    else 0

/-- Definitional equality for `quadRegressorFromRelWind`. -/
theorem quadRegressorFromRelWind_def (prm : QuadrotorInertia) (kΔ : ℝ) (vRel : Euc 3) :
    quadRegressorFromRelWind prm kΔ vRel =
      Matrix.of fun i j ↦
        if i = 3 ∧ j = 0 then kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp 0
        else if i = 4 ∧ j = 1 then kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp 1
        else if i = 5 ∧ j = 2 then kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp 2
        else 0 := rfl

/-- 12×3 aerodynamic drag regressor $\Delta(\chi)$ for inertial wind velocity $v_w$. -/
noncomputable def quadRegressor (prm : QuadrotorInertia) (kΔ : ℝ) (wInertial : Euc 3)
    (x : Euc 12) : Matrix (Fin 12) (Fin 3) ℝ :=
  quadRegressorFromRelWind prm kΔ (quadRelWind wInertial x)

/-- Definitional equality for `quadRegressor`. -/
theorem quadRegressor_def (prm : QuadrotorInertia) (kΔ : ℝ) (wInertial : Euc 3) (x : Euc 12) :
    quadRegressor prm kΔ wInertial x =
      quadRegressorFromRelWind prm kΔ (quadRelWind wInertial x) := rfl

theorem quadRegressorFromRelWind_apply (prm : QuadrotorInertia) (kΔ : ℝ) (vRel c : Euc 3) :
    (quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin c =
      mkQuadState 0 ((kΔ / prm.mass) • (quadDragRegressor3 vRel).toEuclideanLin c) 0 0 := by
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [quadRegressorFromRelWind, quadDragRegressor3, mkQuadState, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_inv_mul, mul_comm, mul_assoc,
      mul_left_comm]

theorem norm_quadRegressorFromRelWind_apply (prm : QuadrotorInertia) (kΔ : ℝ) (vRel c : Euc 3) :
    ‖(quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin c‖ ^ 2 =
      ∑ j : Fin 3, ((kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) * c.ofLp j) ^ 2 := by
  rw [quadRegressorFromRelWind_apply, EuclideanSpace.norm_sq_eq]
  have hterm (j : Fin 3) :
      ((kΔ / prm.mass) * ((‖vRel‖ * vRel.ofLp j) * c.ofLp j)) ^ 2 =
        ((kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) * c.ofLp j) ^ 2 := by ring
  rw [Fin.sum_univ_three, ← hterm 0, ← hterm 1, ← hterm 2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, mkQuadState_ofLp,
    quadDragRegressor3_toEuclideanLin_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_succ, WithLp.ofLp_zero, Pi.zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.norm_eq_abs, sq_abs, zero_add,
    add_zero]
  ring

/-- Exact rank characterization: for $M > 0$ and $K_\Delta \ne 0$,
$\mathcal{N}(\Delta(v_r)) = \{0\}$ iff every component of $v_r$ is nonzero. -/
theorem nullSpace_quadRegressorFromRelWind_eq_bot_iff {prm : QuadrotorInertia} (hm : 0 < prm.mass)
    {kΔ : ℝ} (hk : kΔ ≠ 0) (vRel : Euc 3) :
    nullSpace (quadRegressorFromRelWind prm kΔ vRel) = ⊥ ↔ ∀ j : Fin 3, vRel.ofLp j ≠ 0 := by
  rw [Submodule.eq_bot_iff]; constructor
  · intro hbot j hj
    have hej :
        EuclideanSpace.single j (1 : ℝ) ∈ nullSpace (quadRegressorFromRelWind prm kΔ vRel) := by
      rw [mem_nullSpace_iff, quadRegressorFromRelWind_apply]
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [mkQuadState, quadDragRegressor3, Matrix.toLpLin_apply, hj]
    have h0 := hbot _ hej
    have hcoord := congrFun (congrArg WithLp.ofLp h0) j
    simp at hcoord
  · intro hne c hc
    rw [mem_nullSpace_iff] at hc
    have hnorm0 : ‖(quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin c‖ ^ 2 = 0 := by
      rw [hc, norm_zero, sq, mul_zero]
    rw [norm_quadRegressorFromRelWind_apply] at hnorm0
    have hsum0 := Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sq_nonneg ((kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) * c.ofLp j)) |>.mp hnorm0
    have hvnorm : ‖vRel‖ ≠ 0 := norm_ne_zero_iff.mpr fun hv0 ↦ hne 0 (by simp [hv0])
    apply WithLp.ofLp_injective 2; ext j
    have hj0 : (kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) * c.ofLp j = 0 :=
      sq_eq_zero_iff.mp (hsum0 j (Finset.mem_univ j))
    have hcoeff : kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j ≠ 0 :=
      mul_ne_zero (mul_ne_zero hk (div_ne_zero hvnorm hm.ne')) (hne j)
    simpa using (mul_eq_zero.mp hj0).resolve_left hcoeff

/-- Uniform singular-value bounds for `quadRegressorFromRelWind` whenever each relative-wind
component satisfies `l ≤ |vRel_j| ≤ u`:
$\frac{K_\Delta \sqrt{3}\,l^2}{M} \le \underline{\sigma}(\Delta) \le \sigma_{\max}(\Delta) \le
\frac{K_\Delta \sqrt{3}\,u^2}{M}$. -/
theorem minNonzeroSingularValue_and_maxSingularValue_quadRegressorFromRelWind
    {prm : QuadrotorInertia} (hm : 0 < prm.mass) {kΔ l u : ℝ} (hk : 0 < kΔ) (hl : 0 < l)
    {vRel : Euc 3} (hbound : ∀ j : Fin 3, l ≤ |vRel.ofLp j| ∧ |vRel.ofLp j| ≤ u) :
    (kΔ * (Real.sqrt 3 * l ^ 2) / prm.mass) ≤
      minNonzeroSingularValue (quadRegressorFromRelWind prm kΔ vRel) ∧
    maxSingularValue (quadRegressorFromRelWind prm kΔ vRel) ≤
      (kΔ * (Real.sqrt 3 * u ^ 2) / prm.mass) := by
  have hne_comp : ∀ j : Fin 3, vRel.ofLp j ≠ 0 := fun j hj ↦ by
    have h0 := (hbound j).1; rw [hj, abs_zero] at h0; linarith
  have hu_pos : 0 ≤ u := le_trans hl.le (le_trans (hbound 0).1 (hbound 0).2)
  have hnorm_vRel : Real.sqrt 3 * l ≤ ‖vRel‖ ∧ ‖vRel‖ ≤ Real.sqrt 3 * u := by
    have hsq_low : (Real.sqrt 3 * l) ^ 2 ≤ ‖vRel‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
      calc (3 : ℝ) * l ^ 2 = ∑ _ : Fin 3, l ^ 2 := by simp
        _ ≤ ∑ j : Fin 3, ‖vRel.ofLp j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ hl.le (hbound j).1 2
    have hsq_up : ‖vRel‖ ^ 2 ≤ (Real.sqrt 3 * u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin 3, ‖vRel.ofLp j‖ ^ 2
            ≤ ∑ _ : Fin 3, u ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound j).2 2
        _ = (3 : ℝ) * u ^ 2 := by simp
    exact ⟨(pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq_low,
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_up⟩
  have happly_bounds : ∀ c : Euc 3,
      (kΔ * (Real.sqrt 3 * l ^ 2) / prm.mass) * ‖c‖ ≤
        ‖(quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin c‖ ∧
      ‖(quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin c‖ ≤
        (kΔ * (Real.sqrt 3 * u ^ 2) / prm.mass) * ‖c‖ := by
    intro c
    have hlow_sq : (kΔ * (Real.sqrt 3 * l ^ 2) / prm.mass * ‖c‖) ^ 2 ≤
        ‖(quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin c‖ ^ 2 := by
      rw [norm_quadRegressorFromRelWind_apply, mul_pow, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hfactor : kΔ * (Real.sqrt 3 * l ^ 2) / prm.mass ≤
          kΔ * (‖vRel‖ / prm.mass) * |vRel.ofLp j| := by
        rw [show kΔ * (‖vRel‖ / prm.mass) * |vRel.ofLp j| =
            kΔ * (‖vRel‖ * |vRel.ofLp j|) / prm.mass by ring]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hk.le) hm.le
        rw [show Real.sqrt 3 * l ^ 2 = (Real.sqrt 3 * l) * l by ring]
        exact mul_le_mul hnorm_vRel.1 (hbound j).1 hl.le (norm_nonneg _)
      have hsq_le : (kΔ * (Real.sqrt 3 * l ^ 2) / prm.mass) ^ 2 ≤
          (kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) ^ 2 := by
        have habs : (kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) ^ 2 =
            (kΔ * (‖vRel‖ / prm.mass) * |vRel.ofLp j|) ^ 2 := by
          rw [mul_pow, show (vRel.ofLp j) ^ 2 = |vRel.ofLp j| ^ 2 from (sq_abs _).symm,
            ← mul_pow]
        rw [habs]
        exact pow_le_pow_left₀ (by positivity) hfactor 2
      have hci : ‖c.ofLp j‖ ^ 2 = c.ofLp j ^ 2 := by simp [Real.norm_eq_abs]
      rw [hci, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hup_sq : ‖(quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin c‖ ^ 2 ≤
        (kΔ * (Real.sqrt 3 * u ^ 2) / prm.mass * ‖c‖) ^ 2 := by
      rw [norm_quadRegressorFromRelWind_apply, mul_pow, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hfactor : kΔ * (‖vRel‖ / prm.mass) * |vRel.ofLp j| ≤
          kΔ * (Real.sqrt 3 * u ^ 2) / prm.mass := by
        rw [show kΔ * (‖vRel‖ / prm.mass) * |vRel.ofLp j| =
            kΔ * (‖vRel‖ * |vRel.ofLp j|) / prm.mass by ring]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hk.le) hm.le
        rw [show Real.sqrt 3 * u ^ 2 = (Real.sqrt 3 * u) * u by ring]
        exact mul_le_mul hnorm_vRel.2 (hbound j).2 (abs_nonneg _) (by positivity)
      have hsq_le : (kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) ^ 2 ≤
          (kΔ * (Real.sqrt 3 * u ^ 2) / prm.mass) ^ 2 := by
        have habs : (kΔ * (‖vRel‖ / prm.mass) * vRel.ofLp j) ^ 2 =
            (kΔ * (‖vRel‖ / prm.mass) * |vRel.ofLp j|) ^ 2 := by
          rw [mul_pow, show (vRel.ofLp j) ^ 2 = |vRel.ofLp j| ^ 2 from (sq_abs _).symm,
            ← mul_pow]
        rw [habs]
        exact pow_le_pow_left₀ (by positivity) hfactor 2
      have hci : ‖c.ofLp j‖ ^ 2 = c.ofLp j ^ 2 := by simp [Real.norm_eq_abs]
      rw [hci, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    exact ⟨(pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hlow_sq,
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hup_sq⟩
  have hne : quadRegressorFromRelWind prm kΔ vRel ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 3) 0
    simp only [quadRegressorFromRelWind, Matrix.of_apply, and_self, ↓reduceIte,
      mul_eq_zero, div_eq_zero_iff, norm_eq_zero, Matrix.zero_apply] at h00
    rcases h00 with ((hk0 | hvnorm0 | hm0) | hv0)
    · exact hk.ne' hk0
    · exact hne_comp 0 (by simp [hvnorm0])
    · exact hm.ne' hm0
    · exact hne_comp 0 hv0
  refine ⟨?_, ?_⟩
  · rw [minNonzeroSingularValue_def]; split_ifs with h0
    · exact absurd h0 hne
    · set A := (quadRegressorFromRelWind prm kΔ vRel).toEuclideanLin
      set r := Module.finrank ℝ (LinearMap.range A)
      have hlin : A ≠ 0 :=
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 12) (n := Fin 3)).map_ne_zero_iff.mpr hne
      have hr_pos : 0 < r := Nat.pos_of_ne_zero <| by
        rwa [ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      have hfin3 : Module.finrank ℝ (Euc 3) = 3 := by simp
      have hr_le : r ≤ 3 := hfin3 ▸ A.finrank_range_le
      set i0 : Fin (Module.finrank ℝ (Euc 3)) := ⟨r - 1, by omega⟩
      have hnorm : ‖A.rightSingularBasis i0‖ = 1 := A.rightSingularBasis.norm_eq_one i0
      have hlow := (happly_bounds (A.rightSingularBasis i0)).1
      rw [hnorm, mul_one, A.norm_apply_rightSingularBasis i0] at hlow
      exact hlow
  · rw [maxSingularValue_def]
    exact LinearMap.singularValues_le_of_norm_apply_le (by positivity)
      (fun c ↦ (happly_bounds c).2) 0

/-- Paper benchmark constant wind vector $v_w = [10, -8, -5]^T$ at hover (`v_q = 0`,
`φ = θ = ψ = 0`). -/
def paperConstWind : Euc 3 := !₂[10, -8, -5]

/-- Definitional equality for `paperConstWind`. -/
theorem paperConstWind_def : paperConstWind = !₂[10, -8, -5] := rfl

@[simp, grind =]
theorem paperConstWind_ofLp (i : Fin 3) :
    paperConstWind.ofLp i = (![10, -8, -5] : Fin 3 → ℝ) i := rfl

theorem paperConstWind_bounds (j : Fin 3) :
    5 ≤ |paperConstWind.ofLp j| ∧ |paperConstWind.ofLp j| ≤ 10 := by
  fin_cases j <;> simp [paperConstWind] <;> norm_num

/-- Instantiation on `exampleQuadrotorInertia` (`M = 1`, `K_Δ = 1`) and any level-hover state
`mkQuadState pos 0 0 0`: `nullSpace Δ = ⊥` and `25 * √3 ≤ ̲σ(Δ) ≤ σ_max(Δ) ≤ 100 * √3`. -/
theorem paperQuadRegressor_singularValue_bounds_hover (pos : Euc 3) :
    nullSpace (quadRegressor exampleQuadrotorInertia 1 paperConstWind (mkQuadState pos 0 0 0)) = ⊥ ∧
    25 * Real.sqrt 3 ≤ minNonzeroSingularValue
      (quadRegressor exampleQuadrotorInertia 1 paperConstWind (mkQuadState pos 0 0 0)) ∧
    maxSingularValue
      (quadRegressor exampleQuadrotorInertia 1 paperConstWind (mkQuadState pos 0 0 0)) ≤
      100 * Real.sqrt 3 := by
  rw [quadRegressor_def, quadRelWind_hover]
  have hnull := (nullSpace_quadRegressorFromRelWind_eq_bot_iff
    exampleQuadrotorInertia_pos.1 one_ne_zero paperConstWind).mpr fun j ↦ by
      fin_cases j <;> simp
  have h := minNonzeroSingularValue_and_maxSingularValue_quadRegressorFromRelWind
    (prm := exampleQuadrotorInertia) exampleQuadrotorInertia_pos.1
    zero_lt_one (by norm_num : (0 : ℝ) < 5) paperConstWind_bounds
  rw [exampleQuadrotorInertia_mass] at h
  norm_num at h
  exact ⟨hnull, by linarith [h.1], by linarith [h.2]⟩

/-- Instantiation on the actual paper benchmark `exampleQuadrotorInertia` (`M = 1`, `K_Δ = 1`) and
origin hover state `0`: `nullSpace Δ = ⊥` and `25 * √3 ≤ ̲σ(Δ) ≤ σ_max(Δ) ≤ 100 * √3`. -/
theorem paperQuadRegressor_singularValue_bounds :
    nullSpace (quadRegressor exampleQuadrotorInertia 1 paperConstWind 0) = ⊥ ∧
    25 * Real.sqrt 3 ≤
      minNonzeroSingularValue (quadRegressor exampleQuadrotorInertia 1 paperConstWind 0) ∧
    maxSingularValue (quadRegressor exampleQuadrotorInertia 1 paperConstWind 0) ≤
      100 * Real.sqrt 3 := by
  simpa only [mkQuadState_zero] using paperQuadRegressor_singularValue_bounds_hover 0

end QuadrotorDynamicsAndRegressor

/-! ## 3. Altitude and Attitude CBFs, Compensating QP, and Wind-Gust Disturbance -/

section QuadrotorCBFsAndGusts

/-- Altitude safety CBF $h_1(\chi) = 1 - \left(\frac{z - c_z}{p_z}\right)^2$ (`n_z = 2`,
encoding the safe altitude band $[c_z - p_z, c_z + p_z]$; paper sets $c_z = p_z = 2.5$ for
$z \in [0, 5]\,\mathrm{m}$). -/
noncomputable def quadAltitudeCBF (cz pz : ℝ) (x : Euc 12) : ℝ :=
  1 - ((quadAlt x - cz) / pz) ^ 2

/-- Definitional equality for `quadAltitudeCBF`. -/
theorem quadAltitudeCBF_def (cz pz : ℝ) (x : Euc 12) :
    quadAltitudeCBF cz pz x = 1 - ((quadAlt x - cz) / pz) ^ 2 := rfl

theorem contDiff_quadAltitudeCBF (cz pz : ℝ) : ContDiff ℝ ⊤ (quadAltitudeCBF cz pz) := by
  change ContDiff ℝ ⊤ (fun x : Euc 12 ↦ 1 - ((x.ofLp 2 - cz) / pz) ^ 2)
  exact contDiff_const.sub ((((ofLp_proj_contDiff 2).sub contDiff_const).div_const pz).pow 2)

theorem differentiable_quadAltitudeCBF (cz pz : ℝ) : Differentiable ℝ (quadAltitudeCBF cz pz) :=
  (contDiff_quadAltitudeCBF cz pz).differentiable (by simp)

theorem hasFDerivAt_quadAltitudeCBF (cz pz : ℝ) (x : Euc 12) :
    HasFDerivAt (quadAltitudeCBF cz pz)
      ((-2 * (x.ofLp 2 - cz) / pz ^ 2) • (EuclideanSpace.proj 2 : Euc 12 →L[ℝ] ℝ)) x := by
  have h0 := ((((ofLp_proj_hasFDerivAt 2 x).sub_const cz).const_mul pz⁻¹).pow 2)
  have h1 := (hasFDerivAt_const (1 : ℝ) x).sub h0
  have h1' : HasFDerivAt (quadAltitudeCBF cz pz) _ x :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [quadAltitudeCBF, quadAlt, div_eq_inv_mul])
  refine h1'.congr_fderiv ?_
  ext v; simp [EuclideanSpace.proj, PiLp.proj_apply, nsmul_eq_mul]; ring

@[simp, grind =]
theorem lieDeriv_quadAltitudeCBF_hover (prm : QuadrotorInertia) (cz pz : ℝ) (pos : Euc 3) :
    lieDeriv (quadAltitudeCBF cz pz) (quadDrift prm) (mkQuadState pos 0 0 0) = 0 := by
  rw [lieDeriv_def, quadDrift_hover, (hasFDerivAt_quadAltitudeCBF cz pz _).fderiv]
  simp

@[simp, grind =]
theorem lieDerivMat_quadAltitudeCBF (prm : QuadrotorInertia) (cz pz : ℝ) (x : Euc 12) (u : Euc 4) :
    lieDerivMat (quadAltitudeCBF cz pz) (quadControlMat prm) x u = 0 := by
  rw [lieDerivMat_def, quadControlMat_apply, (hasFDerivAt_quadAltitudeCBF cz pz x).fderiv]
  simp [mkQuadState]

@[simp, grind =]
theorem lieDerivCol_quadAltitudeCBF (prm : QuadrotorInertia) (cz pz kΔ : ℝ) (wInertial : Euc 3)
    (x : Euc 12) (j : Fin 3) :
    lieDerivCol (quadAltitudeCBF cz pz) (quadRegressor prm kΔ wInertial) x j = 0 := by
  rw [lieDerivCol_def, (hasFDerivAt_quadAltitudeCBF cz pz x).fderiv, quadRegressor_def,
    quadRegressorFromRelWind_apply]
  simp

/-- Safe altitude band characterization: for $p_z > 0$, `x ∈ safeSet (quadAltitudeCBF cz pz)` iff
`|z - cz| ≤ pz`. -/
theorem mem_safeSet_quadAltitudeCBF_iff {cz pz : ℝ} (hpz : 0 < pz) {x : Euc 12} :
    x ∈ safeSet (quadAltitudeCBF cz pz) ↔ |quadAlt x - cz| ≤ pz := by
  rw [mem_safeSet_iff, quadAltitudeCBF_def, sub_nonneg, sq_le_one_iff_abs_le_one,
    abs_div, abs_of_pos hpz, div_le_one hpz]

/-- Attitude safety CBF $h_2(\chi) = \cos(\phi)\cos(\theta) - \cos(\alpha)$ limiting the thrust
vectoring tilt angle to at most $\alpha$ rad from vertical (paper sets $\alpha = \pi / 2$). -/
noncomputable def quadAttitudeCBF (α : ℝ) (x : Euc 12) : ℝ :=
  Real.cos (quadRoll x) * Real.cos (quadPitch x) - Real.cos α

/-- Definitional equality for `quadAttitudeCBF`. -/
theorem quadAttitudeCBF_def (α : ℝ) (x : Euc 12) :
    quadAttitudeCBF α x = Real.cos (quadRoll x) * Real.cos (quadPitch x) - Real.cos α := rfl

theorem contDiff_quadAttitudeCBF (α : ℝ) : ContDiff ℝ ⊤ (quadAttitudeCBF α) := by
  change ContDiff ℝ ⊤ (fun x : Euc 12 ↦
    Real.cos (x.ofLp 6) * Real.cos (x.ofLp 7) - Real.cos α)
  exact (((ofLp_proj_contDiff 6).cos).mul ((ofLp_proj_contDiff 7).cos)).sub contDiff_const

theorem differentiable_quadAttitudeCBF (α : ℝ) : Differentiable ℝ (quadAttitudeCBF α) :=
  (contDiff_quadAttitudeCBF α).differentiable (by simp)

theorem hasFDerivAt_quadAttitudeCBF (α : ℝ) (x : Euc 12) :
    HasFDerivAt (quadAttitudeCBF α)
      ((-(Real.sin (x.ofLp 6) * Real.cos (x.ofLp 7))) •
          (EuclideanSpace.proj 6 : Euc 12 →L[ℝ] ℝ) +
        (-(Real.cos (x.ofLp 6) * Real.sin (x.ofLp 7))) •
          (EuclideanSpace.proj 7 : Euc 12 →L[ℝ] ℝ)) x := by
  have h6 := (ofLp_proj_hasFDerivAt 6 x).cos
  have h7 := (ofLp_proj_hasFDerivAt 7 x).cos
  have hmul := (h6.mul h7).sub_const (Real.cos α)
  refine hmul.congr_fderiv ?_
  ext v; simp [EuclideanSpace.proj, PiLp.proj_apply]; ring

@[simp, grind =]
theorem lieDeriv_quadAttitudeCBF_hover (prm : QuadrotorInertia) (α : ℝ) (pos : Euc 3) :
    lieDeriv (quadAttitudeCBF α) (quadDrift prm) (mkQuadState pos 0 0 0) = 0 := by
  rw [lieDeriv_def, quadDrift_hover, (hasFDerivAt_quadAttitudeCBF α _).fderiv]
  simp

@[simp, grind =]
theorem lieDerivMat_quadAttitudeCBF (prm : QuadrotorInertia) (α : ℝ) (x : Euc 12) (u : Euc 4) :
    lieDerivMat (quadAttitudeCBF α) (quadControlMat prm) x u = 0 := by
  rw [lieDerivMat_def, quadControlMat_apply, (hasFDerivAt_quadAttitudeCBF α x).fderiv]
  simp [mkQuadState]

@[simp, grind =]
theorem lieDerivCol_quadAttitudeCBF (prm : QuadrotorInertia) (α kΔ : ℝ) (wInertial : Euc 3)
    (x : Euc 12) (j : Fin 3) :
    lieDerivCol (quadAttitudeCBF α) (quadRegressor prm kΔ wInertial) x j = 0 := by
  rw [lieDerivCol_def, (hasFDerivAt_quadAttitudeCBF α x).fderiv, quadRegressor_def,
    quadRegressorFromRelWind_apply]
  simp

/-- When $\alpha = \pi / 2$ and $|\phi|, |\theta| \le \pi / 2$,
`x ∈ safeSet (quadAttitudeCBF (π / 2))` holds everywhere on that attitude domain. -/
theorem mem_safeSet_quadAttitudeCBF_pi_div_two {x : Euc 12}
    (hφ : |quadRoll x| ≤ Real.pi / 2) (hθ : |quadPitch x| ≤ Real.pi / 2) :
    x ∈ safeSet (quadAttitudeCBF (Real.pi / 2)) := by
  rw [mem_safeSet_iff, quadAttitudeCBF_def, Real.cos_pi_div_two, sub_zero]
  rw [abs_le] at hφ hθ
  exact mul_nonneg (Real.cos_nonneg_of_mem_Icc hφ) (Real.cos_nonneg_of_mem_Icc hθ)

/-- Compensating tracking CBF-QP objective:
$\frac{1}{2}\|u - u_{\mathrm{nom}}\|^2 + p_1 \delta_1^2 + p_2 \delta_2^2$. -/
noncomputable def quadCompensatingQPCost (p₁ p₂ : ℝ) (uNom u : Euc 4) (δ₁ δ₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖u - uNom‖ ^ 2 + p₁ * δ₁ ^ 2 + p₂ * δ₂ ^ 2

/-- Definitional equality for `quadCompensatingQPCost`. -/
theorem quadCompensatingQPCost_def (p₁ p₂ : ℝ) (uNom u : Euc 4) (δ₁ δ₂ : ℝ) :
    quadCompensatingQPCost p₁ p₂ uNom u δ₁ δ₂ =
      (1 / 2 : ℝ) * ‖u - uNom‖ ^ 2 + p₁ * δ₁ ^ 2 + p₂ * δ₂ ^ 2 := rfl

/-- Compensating CBF-QP constraints Eqs. (35a)–(35d) for dynamics `(f, g)` and barrier pair
`(h₁, h₂)` at state `χ`: linear input/slack
inequality $A v \le b$ on $v = [u; \delta_1; \delta_2] \in \mathbb{R}^6$, slack lower bounds
$\delta_1, \delta_2 \ge \underline{\delta}$, and the two barrier conditions
$L_f h_i(\chi) + L_g h_i(\chi) u \ge -\delta_i h_i(\chi) - r_i$. -/
def IsQuadCompensatingQPFeasible {n k : ℕ}
    (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin 4) ℝ)
    (h₁ h₂ : Euc n → ℝ) (A : Matrix (Fin k) (Fin 6) ℝ) (b : Fin k → ℝ) (δMin : ℝ)
    (r₁ r₂ : ℝ) (χ : Euc n) (u : Euc 4) (δ₁ δ₂ : ℝ) : Prop :=
  let v : Euc 6 := !₂[u.ofLp 0, u.ofLp 1, u.ofLp 2, u.ofLp 3, δ₁, δ₂]
  (∀ row : Fin k, (A.toEuclideanLin v).ofLp row ≤ b row) ∧
  δMin ≤ δ₁ ∧ δMin ≤ δ₂ ∧
  -(δ₁ * h₁ χ) - r₁ ≤ lieDeriv h₁ f χ + lieDerivMat h₁ g χ u ∧
  -(δ₂ * h₂ χ) - r₂ ≤ lieDeriv h₂ f χ + lieDerivMat h₂ g χ u

/-- Definitional equality for `IsQuadCompensatingQPFeasible`. -/
theorem isQuadCompensatingQPFeasible_def {n k : ℕ}
    (f : Euc n → Euc n) (g : Euc n → Matrix (Fin n) (Fin 4) ℝ)
    (h₁ h₂ : Euc n → ℝ) (A : Matrix (Fin k) (Fin 6) ℝ) (b : Fin k → ℝ) (δMin : ℝ)
    (r₁ r₂ : ℝ) (χ : Euc n) (u : Euc 4) (δ₁ δ₂ : ℝ) :
    IsQuadCompensatingQPFeasible f g h₁ h₂ A b δMin r₁ r₂ χ u δ₁ δ₂ =
      (let v : Euc 6 := !₂[u.ofLp 0, u.ofLp 1, u.ofLp 2, u.ofLp 3, δ₁, δ₂]
      (∀ row : Fin k, (A.toEuclideanLin v).ofLp row ≤ b row) ∧
      δMin ≤ δ₁ ∧ δMin ≤ δ₂ ∧
      -(δ₁ * h₁ χ) - r₁ ≤ lieDeriv h₁ f χ + lieDerivMat h₁ g χ u ∧
      -(δ₂ * h₂ χ) - r₂ ≤ lieDeriv h₂ f χ + lieDerivMat h₂ g χ u) := rfl

/-- Canonical $10 \times 6$ linear constraint matrix $A$ for Eq. (35b), encoding box bounds
$\pm u_j \le \bar{u}_j$ ($j = 0, \dots, 3$) and
slack lower bounds $-\delta_1 \le -\underline{\delta}$, $-\delta_2 \le -\underline{\delta}$. -/
def quadCompensatingQPMat : Matrix (Fin 10) (Fin 6) ℝ :=
  Matrix.of fun row col ↦
    if row.val < 4 then (if col.val = row.val then 1 else 0)
    else if row.val < 8 then (if col.val + 4 = row.val then -1 else 0)
    else if row.val = 8 then (if col.val = 4 then -1 else 0)
    else (if col.val = 5 then -1 else 0)

/-- Right-hand side vector $b \in \mathbb{R}^{10}$ paired with `quadCompensatingQPMat` for symmetric
input box bounds `uBar` and slack lower bound `δMin`. -/
def quadCompensatingQPRhs (uBar : Fin 4 → ℝ) (δMin : ℝ) : Fin 10 → ℝ := fun row ↦
  if h1 : row.val < 4 then uBar ⟨row.val, h1⟩
  else if h2 : row.val < 8 then uBar ⟨row.val - 4, by omega⟩
  else -δMin

/-- At any level-hover state $\chi = \mathrm{mkQuadState}\;[x_0, y_0, z_0]^\top\;0\;0\;0$ strictly
inside the safe altitude band ($p_z > 0$, $|z_0 - c_z| < p_z$, $\alpha = \pi / 2$, so
$h_1(\chi) > 0$ and $h_2(\chi) = 1$), the quadrotor compensating CBF-QP
`IsQuadCompensatingQPFeasible` is feasible for any nonnegative input bounds `uBar`, slack threshold
`δMin`, and robustness margins `r₁, r₂`. -/
theorem exists_feasible_quadCompensatingQP_hover (prm : QuadrotorInertia)
    {uBar : Fin 4 → ℝ} (huBar : ∀ j, 0 ≤ uBar j) {cz pz z₀ : ℝ} (hpz : 0 < pz)
    (hz₀ : |z₀ - cz| < pz) (δMin r₁ r₂ x₀ y₀ : ℝ) :
    let χ := mkQuadState !₂[x₀, y₀, z₀] 0 0 0
    ∃ u : Euc 4, ∃ δ₁ δ₂ : ℝ,
      IsQuadCompensatingQPFeasible (quadDrift prm) (quadControlMat prm)
        (quadAltitudeCBF cz pz) (quadAttitudeCBF (Real.pi / 2))
        quadCompensatingQPMat (quadCompensatingQPRhs uBar δMin)
        δMin r₁ r₂ χ u δ₁ δ₂ := by
  intro χ
  have hh1_pos : 0 < quadAltitudeCBF cz pz χ := by
    rw [quadAltitudeCBF_def, quadAlt_mkQuadState]
    have hlt : |(z₀ - cz) / pz| < 1 := by
      simpa [abs_div, abs_of_pos hpz] using (div_lt_one hpz).mpr hz₀
    have hsq : ((z₀ - cz) / pz) ^ 2 < 1 := by simpa [sq_lt_one_iff_abs_lt_one] using hlt
    simpa using sub_pos.mpr hsq
  set δ₁ := max δMin (-r₁ / quadAltitudeCBF cz pz χ)
  set δ₂ := max δMin (-r₂)
  refine ⟨0, δ₁, δ₂, ?_, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro row
    fin_cases row <;>
      simp only [quadCompensatingQPMat, quadCompensatingQPRhs, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.of_apply,
        WithLp.ofLp_zero, Pi.zero_apply]
    · simpa using huBar 0
    · simpa using huBar 1
    · simpa using huBar 2
    · simpa using huBar 3
    · simpa using huBar 0
    · simpa using huBar 1
    · simpa using huBar 2
    · simpa using huBar 3
    · dsimp; linarith [le_max_left δMin (-r₁ / quadAltitudeCBF cz pz χ)]
    · dsimp; linarith [le_max_left δMin (-r₂)]
  · rw [lieDeriv_quadAltitudeCBF_hover, lieDerivMat_quadAltitudeCBF]
    have hmul : -r₁ ≤ δ₁ * quadAltitudeCBF cz pz χ := by
      have hge : -r₁ / quadAltitudeCBF cz pz χ ≤ δ₁ := le_max_right _ _
      exact (div_le_iff₀ hh1_pos).mp hge
    linarith
  · have hh2 : quadAttitudeCBF (Real.pi / 2) χ = 1 := by simp [χ, quadAttitudeCBF_def]
    rw [hh2, lieDeriv_quadAttitudeCBF_hover, lieDerivMat_quadAttitudeCBF]
    linarith [le_max_right δMin (-r₂)]

/-- Unknown wind-gust additive perturbation $d_a(t, \chi)$ on body-velocity coordinates:
$(K_\Delta \frac{\|v_r^*\|}{M}\mathrm{diag}(v_{r,1}^*, v_{r,2}^*, v_{r,3}^*) -
\Delta_a(\chi)) C_d$, where $v_r^* = R(\phi,\theta,\psi)(v_w + v_G) - v_q$. -/
noncomputable def quadWindGustDisturbance3 (prm : QuadrotorInertia) (kΔ : ℝ)
    (wInertial vGust : Euc 3) (cd : Euc 3) (x : Euc 12) : Euc 3 :=
  let vRelStar := quadRelWind (wInertial + vGust) x
  let vRelNom := quadRelWind wInertial x
  ((kΔ / prm.mass) •
    ((quadDragRegressor3 vRelStar - quadDragRegressor3 vRelNom).toEuclideanLin cd))

/-- Definitional equality for `quadWindGustDisturbance3`. -/
theorem quadWindGustDisturbance3_def (prm : QuadrotorInertia) (kΔ : ℝ)
    (wInertial vGust cd : Euc 3) (x : Euc 12) :
    quadWindGustDisturbance3 prm kΔ wInertial vGust cd x =
      (kΔ / prm.mass) •
        ((quadDragRegressor3 (quadRelWind (wInertial + vGust) x) -
          quadDragRegressor3 (quadRelWind wInertial x)).toEuclideanLin cd) := rfl

/-- Full 12D wind-gust disturbance vector `d(t, χ) = [0_{3}; d_a(t, χ); 0_{6}]` matching
`quadRegressor prm kΔ (wInertial + vGust) x * cd - quadRegressor prm kΔ wInertial x * cd`. -/
noncomputable def quadWindGustDisturbance (prm : QuadrotorInertia) (kΔ : ℝ)
    (wInertial vGust : Euc 3) (cd : Euc 3) (x : Euc 12) : Euc 12 :=
  mkQuadState 0 (quadWindGustDisturbance3 prm kΔ wInertial vGust cd x) 0 0

/-- Definitional equality for `quadWindGustDisturbance`. -/
theorem quadWindGustDisturbance_def (prm : QuadrotorInertia) (kΔ : ℝ)
    (wInertial vGust cd : Euc 3) (x : Euc 12) :
    quadWindGustDisturbance prm kΔ wInertial vGust cd x =
      mkQuadState 0 (quadWindGustDisturbance3 prm kΔ wInertial vGust cd x) 0 0 := rfl

/-- Decomposition of `quadWindGustDisturbance` as the difference of true and nominal drag forces. -/
theorem quadWindGustDisturbance_eq_sub (prm : QuadrotorInertia) (kΔ : ℝ)
    (wInertial vGust cd : Euc 3) (x : Euc 12) :
    quadWindGustDisturbance prm kΔ wInertial vGust cd x =
      (quadRegressor prm kΔ (wInertial + vGust) x).toEuclideanLin cd -
        (quadRegressor prm kΔ wInertial x).toEuclideanLin cd := by
  rw [quadRegressor_def, quadRegressor_def, quadRegressorFromRelWind_apply,
    quadRegressorFromRelWind_apply]
  apply WithLp.ofLp_injective 2; ext i
  fin_cases i <;>
    simp [quadWindGustDisturbance, quadWindGustDisturbance3, Matrix.toLpLin_apply,
      quadDragRegressor3, Matrix.mulVec_diagonal] <;> ring

/-- Exact identity relating the perturbed quadrotor wind-gust dynamics to the true drag under
`wInertial + vGust`:
`quadDrift prm x + (quadControlMat prm x) u + (quadRegressor prm kΔ wInertial x) cd + d(t, x)`
`= quadDrift prm x + (quadControlMat prm x) u + (quadRegressor prm kΔ (wInertial + vGust) x) cd`. -/
theorem uncertainField_quadrotor_windGust_eq (prm : QuadrotorInertia) (kΔ : ℝ)
    (wInertial vGust cd : Euc 3) (u : Euc 4) (x : Euc 12) :
    uncertainField (quadDrift prm) (quadControlMat prm) (quadRegressor prm kΔ wInertial) u cd x +
        quadWindGustDisturbance prm kΔ wInertial vGust cd x =
      uncertainField (quadDrift prm) (quadControlMat prm)
        (quadRegressor prm kΔ (wInertial + vGust)) u cd x := by
  rw [uncertainField_def, uncertainField_def, quadWindGustDisturbance_eq_sub]
  abel

private lemma diag_two3_eq : Matrix.diagonal (![2, 2, 2] : Fin 3 → ℝ) = (2 : ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma lambdaMin_and_lambdaMax_diag_two3
    (hd : ∀ i : Fin 3, 0 < (![2, 2, 2] : Fin 3 → ℝ) i) :
    lambdaMin ((Matrix.posDef_diagonal_iff).mpr hd).isHermitian = 2 ∧
    lambdaMax ((Matrix.posDef_diagonal_iff).mpr hd).isHermitian = 2 := by
  rw [lambdaMin_diagonal, lambdaMax_diagonal]
  exact ⟨le_antisymm (Finset.inf'_le (![2, 2, 2] : Fin 3 → ℝ) (Finset.mem_univ 0))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num),
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      (Finset.le_sup' (![2, 2, 2] : Fin 3 → ℝ) (Finset.mem_univ 0))⟩

/-- **Section 5.2 Gusty-Wind Quadrotor Joint Instantiation of Theorem 3**:
On the 12-state 6-DOF quadrotor (`exampleQuadrotorInertia`) hovering at the safe origin
($\chi(t) \equiv 0 \in \mathrm{safeSet}\;h_1 \cap \mathrm{safeSet}\;h_2$) in the benchmark wind
field $v_w = [10, -8, -5]^\top$ perturbed by a nonzero wind gust $v_G = [1/10, 0, 0]^\top \ne 0$
with disturbance bound $\Upsilon = 69 / 100$, the non-stationary 3D drag adaptation trajectory
$\hat{C}_d(t)$ starts strictly outside the residual energy ball ($V(0) > 1$), satisfies
`IsPerturbedRegression` and `fxtUpdateLaw` globally, and converges in fixed time $T$ into
$\{V \le 1\}$ under both `Theorem 3` (`robust_fxt_parameter_adaptation_lt`) and its unconditional
global improvement (`robust_fxt_parameter_adaptation_unconditional_global`). -/
theorem quadrotor_hover_windGust_robust_fxt_adaptation :
    let prm := exampleQuadrotorInertia
    let dGain : Fin 3 → ℝ := ![2, 2, 2]
    let hd : ∀ i, 0 < dGain i := fun i ↦ by fin_cases i <;> simp [dGain]
    let hΓ := (Matrix.posDef_diagonal_iff).mpr hd
    let Δ := quadRegressor prm 1 paperConstWind
    let cdStar : Euc 3 := !₂[0, 0, 1]
    let vGust : Euc 3 := !₂[1 / 10, 0, 0]
    let dist : Euc 12 → ℝ → Euc 12 :=
      fun z _ ↦ quadWindGustDisturbance prm 1 paperConstWind vGust cdStar z
    let x : ℝ → Euc 12 := fun _ ↦ 0
    let u : ℝ → Euc 4 := fun _ ↦ !₂[9.81 - 5 * √(19101 / 100), 0, 0, 0]
    let σ₃ : ℝ := 5 * √189
    let δ₀ : ℝ := 5 * (√(19101 / 100) - √189)
    let e₃ : Euc 3 := !₂[0, 0, 1]
    let ψ := tanSqSol (1 * 2 * σ₃ ^ 2 * √σ₃) (400 * 2 * σ₃ ^ 2 / √σ₃) 10
    let cdHat : ℝ → Euc 3 := fun t ↦ (cdStar + (δ₀ / σ₃) • e₃) - ψ t • e₃
    let v : ℝ → Euc 12 :=
      rateMeasurementVec (quadDrift prm) (quadControlMat prm) Δ x (fun _ ↦ 0) u cdHat
    let V : ℝ → ℝ := fun t ↦
      subspaceEnergy hΓ (rowSpace (Δ (x 0))) (rowProj (Δ (x 0)) (paramError cdStar (cdHat t)))
    let kV := fxtKV hΓ 32; let kVbar := robustKVUpper hΓ 200
    let α₁ := robustAlpha1 1 4 kV; let α₂ := robustAlpha2 400 4 kV
    let α₃ := robustAlpha3 1 400 4 (69 / 100) kVbar
    let T := 4 / (α₁ * robustFxtsK1 α₁ α₂ α₃) *
      (Real.pi / 2 - Real.arctan (robustFxtsK2 α₁ α₂ α₃))
    x 0 ∈ safeSet (quadAltitudeCBF 2.5 2.5) ∧
    x 0 ∈ safeSet (quadAttitudeCBF (Real.pi / 2)) ∧
    dist (x 0) 0 ≠ 0 ∧
    (∀ t ≥ 0, HasDerivWithinAt x
      (perturbedUncertainField (quadDrift prm) (quadControlMat prm) Δ (u t) cdStar dist (x t) t)
      (Ici t) t) ∧
    IsPerturbedRegression Δ x (fun t ↦ Δ (x t)) v (fun t ↦ dist (x t) t) cdStar cdHat (69 / 100) ∧
    1 < V 0 ∧
    (∀ t ≥ 0, V t ≤ max (V 0) 1) ∧
    (∀ t ≥ T, V t ≤ 1 ∧ ‖paramError cdStar (cdHat t)‖ ≤ 2) := by
  intro prm dGain hd hΓ Δ cdStar vGust dist x u σ₃ δ₀ e₃ ψ cdHat v V kV kVbar α₁ α₂ α₃ T
  let _ := Matrix.normedAddCommGroup (m := Fin 12) (n := Fin 3) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin 12) (n := Fin 3) (α := ℝ)
  obtain ⟨hlmin, hlmax⟩ := lambdaMin_and_lambdaMax_diag_two3 hd
  have hs189_gt13 : (13 : ℝ) < √189 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs191_gt189 : √189 < √(19101 / 100 : ℝ) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσ₃_pos : 0 < σ₃ := by dsimp only [σ₃]; positivity
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hδ₀_lt : δ₀ < 69 / 100 := by
    have hdiff : (√(19101 / 100 : ℝ) - √189) * (√(19101 / 100 : ℝ) + √189) = 201 / 100 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 19101 / 100),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 189)]
    have hsum_gt : 26 < √(19101 / 100 : ℝ) + √189 := by linarith
    dsimp only [δ₀]; nlinarith
  have hnorm_w : ‖paperConstWind‖ = √189 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, paperConstWind_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    norm_num
  have hnorm_wg : ‖paperConstWind + vGust‖ = √(19101 / 100) := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, WithLp.ofLp_add, Pi.add_apply, paperConstWind_ofLp, vGust,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    norm_num
  let u₃ : Euc 12 := mkQuadState 0 !₂[0, 0, -1] 0 0
  have hu₃_norm : ‖u₃‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u₃, Fin.sum_univ_succ]
  have hΔ_e₃ : (Δ 0).toEuclideanLin e₃ = σ₃ • u₃ := by
    dsimp only [Δ, prm]
    rw [quadRegressor_def, quadRelWind_zero, quadRegressorFromRelWind_apply,
      quadDragRegressor3_def, hnorm_w]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [exampleQuadrotorInertia, Matrix.mulVec_diagonal, e₃, u₃, σ₃]; ring
  have hΔg_e₃ : (quadRegressor prm 1 (paperConstWind + vGust) 0).toEuclideanLin e₃ =
      (5 * √(19101 / 100)) • u₃ := by
    dsimp only [prm]
    rw [quadRegressor_def, quadRelWind_zero, quadRegressorFromRelWind_apply,
      quadDragRegressor3_def, hnorm_wg]
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [exampleQuadrotorInertia, Matrix.mulVec_diagonal, vGust, e₃, u₃]; ring
  have hdist_eq : ∀ t : ℝ, dist (x t) t = δ₀ • u₃ := fun _ ↦ by
    dsimp only [dist, x]
    rw [quadWindGustDisturbance_eq_sub, show cdStar = e₃ from rfl, hΔg_e₃, hΔ_e₃, ← sub_smul]
    congr 1; dsimp only [δ₀, σ₃]; ring
  have hdist_ne : dist (x 0) 0 ≠ 0 := by
    rw [hdist_eq 0]; intro h0
    have hn := congrArg (‖·‖) h0
    rw [norm_smul, hu₃_norm, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at hn
    exact hδ₀_pos.ne' hn
  have hdist_le : ∀ t ≥ 0, ‖dist (x t) t‖ ≤ 69 / 100 := fun t _ ↦ by
    rw [hdist_eq t, norm_smul, hu₃_norm, mul_one, Real.norm_of_nonneg hδ₀_pos.le]
    exact hδ₀_lt.le
  have hode : ∀ t ≥ 0, (0 : Euc 12) =
      perturbedUncertainField (quadDrift prm) (quadControlMat prm) Δ (u t) cdStar dist (x t) t :=
    fun t _ ↦ by
      rw [perturbedUncertainField_def]
      dsimp only [dist, x]
      rw [uncertainField_quadrotor_windGust_eq, uncertainField_def, ← mkQuadState_zero,
        quadDrift_hover, mkQuadState_zero, quadControlMat_apply, show cdStar = e₃ from rfl, hΔg_e₃]
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [prm, exampleQuadrotorInertia, u, u₃]
  have hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x
      (perturbedUncertainField (quadDrift prm) (quadControlMat prm) Δ (u t) cdStar dist (x t) t)
      (Ici t) t := fun t ht ↦ by
    rw [← hode t ht]; exact hasDerivWithinAt_const t (Ici t) _
  have hv_pert : ∀ t ≥ 0, v t =
      (Δ (x t)).toEuclideanLin (paramError cdStar (cdHat t)) + dist (x t) t := fun t ht ↦
    rateMeasurementVec_perturbed_eq (xDot := fun _ ↦ 0) (hode t ht)
  have herr_cd : ∀ t : ℝ, paramError cdStar (cdHat t) = (ψ t - δ₀ / σ₃) • e₃ := fun t ↦ by
    dsimp only [cdHat]
    rw [paramError_def]; ext j; fin_cases j <;> simp [e₃]; ring
  have hv_mode : ∀ t ≥ 0, v t = (σ₃ * ψ t) • u₃ := fun t ht ↦ by
    rw [hv_pert t ht, herr_cd t, hdist_eq t]; dsimp only [x]
    rw [map_smul, hΔ_e₃, smul_smul, ← add_smul]
    congr 1; field_simp [hσ₃_pos.ne']; ring
  obtain ⟨hψ0, hψ_nn, hψ_le, hψ_cont, _⟩ := tanSqSol_props
    (c₁ := 1 * 2 * σ₃ ^ 2 * √σ₃) (c₂ := 400 * 2 * σ₃ ^ 2 / √σ₃)
    (by positivity) (by positivity) (by norm_num : (0 : ℝ) ≤ 10)
  have hv_bdd : Bornology.IsBounded (v '' Ici 0) := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨σ₃ * 10, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff, hv_mode t ht, norm_smul, hu₃_norm, mul_one,
      Real.norm_of_nonneg (mul_nonneg hσ₃_pos.le (hψ_nn t))]
    exact mul_le_mul_of_nonneg_left (hψ_le t ht) hσ₃_pos.le
  have hass : IsPerturbedRegression Δ x (fun t ↦ Δ (x t)) v (fun t ↦ dist (x t) t)
      cdStar cdHat (69 / 100) :=
    ⟨fun t ht ↦ by rw [hv_pert t ht, add_sub_cancel_right],
      ⟨by norm_num, hdist_le⟩,
      fun _ ↦ ⟨hv_bdd, (Set.finite_singleton (Δ 0)).isBounded.subset
        (by rintro _ ⟨_, _, rfl⟩; rfl)⟩,
      fun _ _ ↦ rfl⟩
  have hcd_cont : ContinuousOn cdHat (Ici 0) :=
    continuousOn_const.sub (hψ_cont.smul continuousOn_const)
  have hcd_deriv : ∀ t ≥ 0, HasDerivWithinAt cdHat
      (fxtUpdateLaw (Matrix.diagonal dGain) 1 400 4 (Δ (x t)) (v t)) (Ici t) t := fun t ht ↦ by
    have hMT : (Δ 0)ᵀ.toEuclideanLin u₃ = σ₃ • e₃ := by
      dsimp only [Δ, prm]
      rw [quadRegressor_def, quadRelWind_zero]
      apply WithLp.ofLp_injective 2; ext j
      fin_cases j <;>
        simp [quadRegressorFromRelWind_def, hnorm_w, exampleQuadrotorInertia, u₃, e₃, σ₃,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
    have hΓe : (Matrix.diagonal dGain).toEuclideanLin e₃ = (2 : ℝ) • e₃ := by
      dsimp only [dGain]; rw [diag_two3_eq]; simp
    exact hasDerivWithinAt_fxtUpdateLaw_tanSqSol zero_lt_one (by norm_num) zero_lt_two hσ₃_pos
      (by norm_num) ht hu₃_norm (hv_mode t ht) hMT hΓe
  obtain ⟨hnull0, hsing_low, hsing_hi⟩ := paperQuadRegressor_singularValue_bounds
  have hs3_bounds : (32 : ℝ) ≤ 25 * √3 ∧ 100 * √3 ≤ 200 := by
    have h1 : √(1024 / 625 : ℝ) ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
    have h2 : √3 ≤ √(4 : ℝ) := Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_div (by norm_num), show √(1024 : ℝ) = 32 by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show √(625 : ℝ) = 25 by
      rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
    exact ⟨by linarith, by linarith⟩
  have hsing_min : ∀ t ≥ 0, rowProj (Δ (x 0)) (paramError cdStar (cdHat t)) ≠ 0 →
      32 ≤ minNonzeroSingularValue (Δ (x t)) := fun _ _ _ ↦ hs3_bounds.1.trans hsing_low
  have hsing_max : ∀ t ≥ 0, maxSingularValue (Δ (x t)) ≤ 200 := fun _ _ ↦
    hsing_hi.trans hs3_bounds.2
  have hgain : 2 * ((69 / 100 : ℝ) / 32) ^ 2 ≤ lambdaMin hΓ.isHermitian := by
    rw [hlmin]; norm_num
  have hkV_eq : kV = 64 := by
    dsimp only [kV]; rw [fxtKV_def, hlmin, show (2 * 2 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]; norm_num
  have hkVbar_eq : kVbar = 400 := by
    dsimp only [kVbar]; rw [robustKVUpper_def, hlmax, show (2 * 2 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]; norm_num
  have hΥ_lt : (69 / 100 : ℝ) < robustThresholdY 1 400 4 kV kVbar := by
    rw [hkV_eq, hkVbar_eq, robustThresholdY_def, robustAlpha1_def, robustAlpha2_def]
    have hk64_52 : (64 : ℝ) ^ (2 + 2 / (4 : ℝ)) = 32768 := by
      rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * (2 + 2 / 4) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hk64_32 : (64 : ℝ) ^ (2 - 2 / (4 : ℝ)) = 512 := by
      rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * (2 - 2 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hk400_32 : (400 : ℝ) ^ (1 + 2 / (4 : ℝ)) = 8000 := by
      rw [show (400 : ℝ) = 20 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * (1 + 2 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hk400_12 : (400 : ℝ) ^ (1 - 2 / (4 : ℝ)) = 20 := by
      rw [show (400 : ℝ) = 20 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (2 : ℝ) * (1 - 2 / 4) = 1 by norm_num, Real.rpow_one]
    have h2_12 : (2 : ℝ) ^ (2 / (4 : ℝ)) ≤ 2 := by
      rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpow_prod : (2 : ℝ) ^ (-(2 / (4 : ℝ))) * (2 / 3 : ℝ) ^ (2 / (4 : ℝ)) = 1 / √3 := by
      rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, Real.rpow_neg zero_le_two,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]
      have hs2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hs2]
    rw [hk64_52, hk64_32, hk400_32, hk400_12]
    have hprod_eq : (2 : ℝ) ^ (-(2 / (4 : ℝ))) * 1 * 32768 *
        ((2 / 3 : ℝ) ^ (2 / (4 : ℝ)) * 400 * 512) = (1 / √3) * (400 * 32768 * 512) := by
      linear_combination (400 * 32768 * 512) * hpow_prod
    have hs3_le2 : √3 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
    have hs3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hinv3 : (1 / 2 : ℝ) ≤ 1 / √3 := (div_le_div_iff₀ zero_lt_two hs3_pos).mpr (by linarith)
    have hnum_ge : (50000 : ℝ) ≤
        √((2 : ℝ) ^ (-(2 / (4 : ℝ))) * 1 * 32768 *
          ((2 / 3 : ℝ) ^ (2 / (4 : ℝ)) * 400 * 512)) := by
      rw [hprod_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 50000)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hden_pos : 0 < 1 * (8000 : ℝ) + (2 : ℝ) ^ (2 / (4 : ℝ)) * 400 * 20 := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hthm4 := robust_fxt_parameter_adaptation_lt hΓ zero_lt_one (by norm_num) (by norm_num)
    (by norm_num) hass (fun _ _ ↦ rfl) hsing_min hsing_max hgain hΥ_lt hcd_cont hcd_deriv
  have hrow_id : ∀ w : Euc 3, rowProj (Δ 0) w = w := fun w ↦ by
    have htop : rowSpace (Δ 0) = ⊤ := by rw [rowSpace_def, hnull0, Submodule.bot_orthogonal_eq_top]
    change (rowSpace (Δ 0)).starProjection w = w
    rw [htop, Submodule.starProjection_top]; rfl
  have hV0_gt1 : 1 < V 0 := by
    have hlow := norm_sq_div_two_lambdaMax_le_subspaceEnergy hΓ (rowSpace (Δ (x 0)))
      (rowProj_mem (Δ (x 0)) (paramError cdStar (cdHat 0)))
    rw [hlmax] at hlow
    have hnorm0 : 9 ≤ ‖rowProj (Δ (x 0)) (paramError cdStar (cdHat 0))‖ := by
      dsimp only [x]; rw [hrow_id, herr_cd 0]; dsimp only [ψ]; rw [hψ0, norm_smul]
      have he3_n : ‖e₃‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₃, Fin.sum_univ_three]
      have hdiv_lt1 : δ₀ / σ₃ ≤ 1 := (div_le_one hσ₃_pos).mpr (by dsimp only [σ₃]; linarith)
      rw [he3_n, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
    have hsq : (9 : ℝ) ^ 2 ≤ ‖rowProj (Δ (x 0)) (paramError cdStar (cdHat 0))‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hnorm0 2
    dsimp only [V]; linarith
  have halt0 : x 0 ∈ safeSet (quadAltitudeCBF 2.5 2.5) := by
    rw [mem_safeSet_quadAltitudeCBF_iff (by norm_num)]; simp [x]; norm_num
  have hatt0 : x 0 ∈ safeSet (quadAttitudeCBF (Real.pi / 2)) := by
    rw [mem_safeSet_iff, quadAttitudeCBF_def]; simp [x]
  refine ⟨halt0, hatt0, hdist_ne, hx_deriv, hass, hV0_gt1, hthm4.1, fun t ht ↦ ?_⟩
  obtain ⟨hVt, hnorm_t⟩ := hthm4.2 t ht
  refine ⟨hVt, ?_⟩
  dsimp only [x] at hnorm_t
  rw [hrow_id, hlmax, show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at hnorm_t
  exact hnorm_t

end QuadrotorCBFsAndGusts

end Papers.arxiv_2204_10453
