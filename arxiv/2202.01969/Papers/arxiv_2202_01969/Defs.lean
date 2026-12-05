module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Amir Tafrishi, Ankit A. Ravankar,
   Jose Salazar, Yasuhisa Hirata, "A Novel Assistive Controller Based on Differential Geometry
   for Users of the Differential-Drive Wheeled Mobile Robots", arXiv:2202.01969 (v1),
   https://arxiv.org/abs/2202.01969. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for the Darboux-Frame Assistive Geometric Controller

This module defines the kinematic, geometric, and shared-control structures for a
differential-drive wheeled mobile robot equipped with a virtual wheel on a planar Darboux frame.

All planar control vectors $\mathbf{u} = (u_v, u_\omega)$ inhabit the canonical Euclidean plane
`EuclideanSpace ℝ (Fin 2)` so that `‖u‖ ^ 2` is the standard squared Euclidean norm, while planar
configurations $(x, y, \psi)$ and ambient Darboux-frame vectors inhabit
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.arxiv_2202_01969.vehicleKinematicsRHS`,
  `Papers.arxiv_2202_01969.IsVehicleTrajectory`,
  `Papers.arxiv_2202_01969.wheelToBodyMatrix`,
  `Papers.arxiv_2202_01969.bodyToWheelMatrix`: planar differential-drive kinematics and
  wheel-velocity linear transformations.
* `Papers.arxiv_2202_01969.darbouxE1`, `Papers.arxiv_2202_01969.darbouxE2`,
  `Papers.arxiv_2202_01969.darbouxE3`, `Papers.arxiv_2202_01969.darbouxGeneralAngularVel`,
  `Papers.arxiv_2202_01969.literalCurvatureAngularVel`,
  `Papers.arxiv_2202_01969.virtualWheelAngularVel`,
  `Papers.arxiv_2202_01969.virtualWheelLinearVel`: moving Darboux frame and rolling virtual-wheel
  angular and linear velocities via the Euclidean cross product `⨯₃`.
* `Papers.arxiv_2202_01969.sharedControl`,
  `Papers.arxiv_2202_01969.LinearVelocitySafety`,
  `Papers.arxiv_2202_01969.OrientationSafety`: shared human-controller blending law and
  velocity/orientation safety constraints.
* `Papers.arxiv_2202_01969.geometricController`,
  `Papers.arxiv_2202_01969.curvatureRadiusRi`,
  `Papers.arxiv_2202_01969.literalRadiusRi`,
  `Papers.arxiv_2202_01969.normalCurvatureInput`,
  `Papers.arxiv_2202_01969.sphericalCapArea`,
  `Papers.arxiv_2202_01969.sphericalCapHeight`,
  `Papers.arxiv_2202_01969.sphericalCapBaseDiam`,
  `Papers.arxiv_2202_01969.projectionAngleZeta`,
  `Papers.arxiv_2202_01969.geodesicCurvatureInput`,
  `Papers.arxiv_2202_01969.criticalVelocity`,
  `Papers.arxiv_2202_01969.arcLengthStep`,
  `Papers.arxiv_2202_01969.rollingRate`,
  `Papers.arxiv_2202_01969.assistiveController`: virtual-surface geometric controller and its
  incircle, spherical-cap, and velocity-damping component functions.

## Source correspondence

* `Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), Section II,
  , ,
  , ,
  .
* Section III,  and safety
  conditions (iii)–(iv).
* Section IV, ,
  .

## Formalization Notes

* In  vs. , literal
  substitution of $k_n = k_n^w - k_n^s - \gamma_s$ gives $(1 / R_v) - \gamma_s$, whereas
   and all subsequent results use $(1 / R_v) + \gamma_s$; both
  `literalCurvatureAngularVel` and `virtualWheelAngularVel` are recorded for comparison.
* In , writing $l_i = 2 R_v \tan u'_{\psi,u}$ without absolute value makes
  the triangle base negative and unbounded on $(-\pi/2, 0)$; `curvatureRadiusRi` uses the
  symmetric geometric base length $2 R_v \tan |u'_{\psi,u}|$, while `literalRadiusRi` records the
  literal expression.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_01969

open scoped Matrix

/-! ### Planar Differential-Drive Vehicle Kinematics -/

/-- Right-hand side $(u_v \cos\psi, u_v \sin\psi, u_\omega)$ of the planar differential-drive
vehicle kinematic differential equation at heading angle `ψ` and input `u = (u_v, u_ω)`. -/
def vehicleKinematicsRHS (ψ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos ψ * u 0, Real.sin ψ * u 0, u 1]

theorem vehicleKinematicsRHS_def (ψ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vehicleKinematicsRHS ψ u = WithLp.toLp 2 ![Real.cos ψ * u 0, Real.sin ψ * u 0, u 1] := by
  rfl

@[simp]
theorem vehicleKinematicsRHS_apply_zero (ψ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vehicleKinematicsRHS ψ u 0 = Real.cos ψ * u 0 := by
  rfl

@[simp]
theorem vehicleKinematicsRHS_apply_one (ψ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vehicleKinematicsRHS ψ u 1 = Real.sin ψ * u 0 := by
  rfl

@[simp]
theorem vehicleKinematicsRHS_apply_two (ψ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vehicleKinematicsRHS ψ u 2 = u 1 := by
  rfl

/-- Ambient planar velocity vector $(u_v \cos\psi, u_v \sin\psi, 0)$ of the vehicle center in
$\mathbb{R}^3$. -/
def planarVelocityVec (ψ u_v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos ψ * u_v, Real.sin ψ * u_v, 0]

theorem planarVelocityVec_def (ψ u_v : ℝ) :
    planarVelocityVec ψ u_v = WithLp.toLp 2 ![Real.cos ψ * u_v, Real.sin ψ * u_v, 0] := by
  rfl

@[simp]
theorem planarVelocityVec_apply_zero (ψ u_v : ℝ) :
    planarVelocityVec ψ u_v 0 = Real.cos ψ * u_v := by
  rfl

@[simp]
theorem planarVelocityVec_apply_one (ψ u_v : ℝ) :
    planarVelocityVec ψ u_v 1 = Real.sin ψ * u_v := by
  rfl

@[simp]
theorem planarVelocityVec_apply_two (ψ u_v : ℝ) :
    planarVelocityVec ψ u_v 2 = 0 := by
  rfl

/-- Predicate stating that a state curve `q : ℝ → EuclideanSpace ℝ (Fin 3)` with coordinates
$(x(t), y(t), \psi(t))$ satisfies the differential-drive kinematic ODE driven by `u`. -/
def IsVehicleTrajectory (q : ℝ → EuclideanSpace ℝ (Fin 3))
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ, HasDerivAt q (vehicleKinematicsRHS (q t 2) (u t)) t

@[simp]
theorem isVehicleTrajectory_iff (q : ℝ → EuclideanSpace ℝ (Fin 3))
    (u : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsVehicleTrajectory q u ↔
      ∀ t : ℝ, HasDerivAt q (vehicleKinematicsRHS (q t 2) (u t)) t := by
  rfl

/-- Two-by-two kinematic matrix mapping wheel velocities $(u_r, u_l)$ to body linear and angular
velocities $(u_v, u_\omega)$ for wheel separation `l`. -/
def wheelToBodyMatrix (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 2
    | 1, 0 => 1 / l
    | 1, 1 => -(1 / l)

theorem wheelToBodyMatrix_def (l : ℝ) :
    wheelToBodyMatrix l =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 / 2
        | 0, 1 => 1 / 2
        | 1, 0 => 1 / l
        | 1, 1 => -(1 / l) := by
  rfl

@[simp]
theorem wheelToBodyMatrix_zero_zero (l : ℝ) : wheelToBodyMatrix l 0 0 = 1 / 2 := by rfl

@[simp]
theorem wheelToBodyMatrix_zero_one (l : ℝ) : wheelToBodyMatrix l 0 1 = 1 / 2 := by rfl

@[simp]
theorem wheelToBodyMatrix_one_zero (l : ℝ) : wheelToBodyMatrix l 1 0 = 1 / l := by rfl

@[simp]
theorem wheelToBodyMatrix_one_one (l : ℝ) : wheelToBodyMatrix l 1 1 = -(1 / l) := by rfl

/-- Inverse two-by-two kinematic matrix mapping body velocities $(u_v, u_\omega)$ back to wheel
velocities $(u_r, u_l)$ for wheel separation `l`. -/
def bodyToWheelMatrix (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => l / 2
    | 1, 0 => 1
    | 1, 1 => -(l / 2)

theorem bodyToWheelMatrix_def (l : ℝ) :
    bodyToWheelMatrix l =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => l / 2
        | 1, 0 => 1
        | 1, 1 => -(l / 2) := by
  rfl

@[simp]
theorem bodyToWheelMatrix_zero_zero (l : ℝ) : bodyToWheelMatrix l 0 0 = 1 := by rfl

@[simp]
theorem bodyToWheelMatrix_zero_one (l : ℝ) : bodyToWheelMatrix l 0 1 = l / 2 := by rfl

@[simp]
theorem bodyToWheelMatrix_one_zero (l : ℝ) : bodyToWheelMatrix l 1 0 = 1 := by rfl

@[simp]
theorem bodyToWheelMatrix_one_one (l : ℝ) : bodyToWheelMatrix l 1 1 = -(l / 2) := by rfl

/-! ### Planar Darboux Frame and Rolling Virtual-Wheel Kinematics -/

/-- Forward unit tangent vector $\mathbf{e}_1(\psi) = (\cos\psi, \sin\psi, 0)$ of the planar
Darboux frame. -/
def darbouxE1 (ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ, 0]

theorem darbouxE1_def (ψ : ℝ) :
    darbouxE1 ψ = WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ, 0] := by
  rfl

@[simp]
theorem darbouxE1_apply_zero (ψ : ℝ) : darbouxE1 ψ 0 = Real.cos ψ := by rfl

@[simp]
theorem darbouxE1_apply_one (ψ : ℝ) : darbouxE1 ψ 1 = Real.sin ψ := by rfl

@[simp]
theorem darbouxE1_apply_two (ψ : ℝ) : darbouxE1 ψ 2 = 0 := by rfl

/-- Lateral unit tangent-normal vector $\mathbf{e}_2(\psi) = (-\sin\psi, \cos\psi, 0)$ of the
planar Darboux frame. -/
def darbouxE2 (ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ, 0]

theorem darbouxE2_def (ψ : ℝ) :
    darbouxE2 ψ = WithLp.toLp 2 ![-Real.sin ψ, Real.cos ψ, 0] := by
  rfl

@[simp]
theorem darbouxE2_apply_zero (ψ : ℝ) : darbouxE2 ψ 0 = -Real.sin ψ := by rfl

@[simp]
theorem darbouxE2_apply_one (ψ : ℝ) : darbouxE2 ψ 1 = Real.cos ψ := by rfl

@[simp]
theorem darbouxE2_apply_two (ψ : ℝ) : darbouxE2 ψ 2 = 0 := by rfl

/-- Vertical unit surface-normal vector $\mathbf{e}_3 = (0, 0, 1)$ of the planar Darboux frame. -/
def darbouxE3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

theorem darbouxE3_def : darbouxE3 = WithLp.toLp 2 ![0, 0, 1] := by rfl

@[simp]
theorem darbouxE3_apply_zero : darbouxE3 0 = 0 := by rfl

@[simp]
theorem darbouxE3_apply_one : darbouxE3 1 = 0 := by rfl

@[simp]
theorem darbouxE3_apply_two : darbouxE3 2 = 1 := by rfl

/-- General Darboux-frame angular velocity vector
$\boldsymbol{\omega}_p = \delta (-\tau_g \mathbf{e}_1 + k_n \mathbf{e}_2 - k_g \mathbf{e}_3)$
parameterized by rolling rate `δ`, relative geodesic torsion `τ_g`, relative normal curvature
`k_n`, and relative geodesic curvature `k_g`. -/
def darbouxGeneralAngularVel (δ τ_g k_n k_g ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  δ • ((-τ_g) • darbouxE1 ψ + k_n • darbouxE2 ψ - k_g • darbouxE3)

theorem darbouxGeneralAngularVel_def (δ τ_g k_n k_g ψ : ℝ) :
    darbouxGeneralAngularVel δ τ_g k_n k_g ψ =
      δ • ((-τ_g) • darbouxE1 ψ + k_n • darbouxE2 ψ - k_g • darbouxE3) := by
  rfl

/-- Angular velocity obtained by literal substitution of $k_n = (1 / R_v) - \gamma_s$,
$k_g = -\alpha_s$, and $\tau_g = 0$ into `darbouxGeneralAngularVel`. -/
def literalCurvatureAngularVel (R_v δ γ_s α_s ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  darbouxGeneralAngularVel δ 0 (1 / R_v - γ_s) (-α_s) ψ

theorem literalCurvatureAngularVel_def (R_v δ γ_s α_s ψ : ℝ) :
    literalCurvatureAngularVel R_v δ γ_s α_s ψ =
      darbouxGeneralAngularVel δ 0 (1 / R_v - γ_s) (-α_s) ψ := by
  rfl

/-- Virtual-wheel contact radius vector $\mathbf{r}_w = R_v \mathbf{e}_3$ in $\mathbb{R}^3$. -/
def virtualWheelRadiusVec (R_v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  R_v • darbouxE3

theorem virtualWheelRadiusVec_def (R_v : ℝ) :
    virtualWheelRadiusVec R_v = R_v • darbouxE3 := by
  rfl

/-- Angular velocity $\boldsymbol{\omega}_p = \delta[((1 / R_v) + \gamma_s)\mathbf{e}_2 +
\alpha_s \mathbf{e}_3]$ of the rolling virtual wheel with virtual-surface inputs `(α_s, γ_s)` and
rolling rate `δ`. -/
def virtualWheelAngularVel (R_v δ γ_s α_s ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  δ • ((1 / R_v + γ_s) • darbouxE2 ψ + α_s • darbouxE3)

theorem virtualWheelAngularVel_def (R_v δ γ_s α_s ψ : ℝ) :
    virtualWheelAngularVel R_v δ γ_s α_s ψ =
      δ • ((1 / R_v + γ_s) • darbouxE2 ψ + α_s • darbouxE3) := by
  rfl

/-- Linear contact velocity $\mathbf{v}_p = \boldsymbol{\omega}_p \times \mathbf{r}_w$ of the
rolling virtual wheel in $\mathbb{R}^3$, defined via the Euclidean cross product `⨯₃`. -/
def virtualWheelLinearVel (R_v δ γ_s α_s ψ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    (WithLp.ofLp (virtualWheelAngularVel R_v δ γ_s α_s ψ) ⨯₃
      WithLp.ofLp (virtualWheelRadiusVec R_v))

theorem virtualWheelLinearVel_def (R_v δ γ_s α_s ψ : ℝ) :
    virtualWheelLinearVel R_v δ γ_s α_s ψ =
      WithLp.toLp 2
        (WithLp.ofLp (virtualWheelAngularVel R_v δ γ_s α_s ψ) ⨯₃
          WithLp.ofLp (virtualWheelRadiusVec R_v)) := by
  rfl

/-! ### Shared Control Law and Safety Constraints -/

/-- Shared control blending law $\mathbf{u} = \frac{1}{n}[\mathbf{u}_u + (n - 1)\mathbf{u}_c]$
combining raw user command `u_u` and assistive controller command `u_c` at reliance level `n`. -/
def sharedControl (n : ℝ) (u_u u_c : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / n) • (u_u + (n - 1) • u_c)

theorem sharedControl_def (n : ℝ) (u_u u_c : EuclideanSpace ℝ (Fin 2)) :
    sharedControl n u_u u_c = (1 / n) • (u_u + (n - 1) • u_c) := by
  rfl

@[simp]
theorem sharedControl_apply (n : ℝ) (u_u u_c : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    sharedControl n u_u u_c i = (1 / n) * (u_u i + (n - 1) * u_c i) := by
  simp [sharedControl]
  ring

/-- Linear-velocity safety condition $|(1 / n)[u_{v,u} + (n - 1) u_{v,c}]| \leq |v_v|$ bounding
the blended forward velocity command by the vehicle linear speed magnitude `|v_v|`. -/
def LinearVelocitySafety (n : ℝ) (u_u u_c : EuclideanSpace ℝ (Fin 2)) (v_v : ℝ) : Prop :=
  |sharedControl n u_u u_c 0| ≤ |v_v|

@[simp]
theorem linearVelocitySafety_iff (n : ℝ) (u_u u_c : EuclideanSpace ℝ (Fin 2)) (v_v : ℝ) :
    LinearVelocitySafety n u_u u_c v_v ↔
      |(1 / n) * (u_u 0 + (n - 1) * u_c 0)| ≤ |v_v| := by
  simp [LinearVelocitySafety]

/-- Orientation integral safety condition
$\left|\int_0^t (1 / n)[u_{\omega,u}(\tau) + (n - 1) u_{\omega,c}(\tau)]\,d\tau\right| \leq
|\psi(t)|$ on the cumulative blended yaw rate over $[0, t]$. -/
def OrientationSafety (n : ℝ) (u_u u_c : ℝ → EuclideanSpace ℝ (Fin 2)) (ψ : ℝ → ℝ)
    (t : ℝ) : Prop :=
  |∫ τ in (0 : ℝ)..t, sharedControl n (u_u τ) (u_c τ) 1| ≤ |ψ t|

@[simp]
theorem orientationSafety_iff (n : ℝ) (u_u u_c : ℝ → EuclideanSpace ℝ (Fin 2)) (ψ : ℝ → ℝ)
    (t : ℝ) :
    OrientationSafety n u_u u_c ψ t ↔
      |∫ τ in (0 : ℝ)..t, (1 / n) * (u_u τ 1 + (n - 1) * u_c τ 1)| ≤ |ψ t| := by
  simp [OrientationSafety]

/-! ### Assistive Geometric Controller Functions -/

/-- Darboux virtual-surface controller vector
$\mathbf{u}_c = (\delta(1 + R_v \gamma_s), \delta \alpha_s)$ in `EuclideanSpace ℝ (Fin 2)`. -/
def geometricController (R_v δ γ_s α_s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![δ * (1 + R_v * γ_s), δ * α_s]

theorem geometricController_def (R_v δ γ_s α_s : ℝ) :
    geometricController R_v δ γ_s α_s = WithLp.toLp 2 ![δ * (1 + R_v * γ_s), δ * α_s] := by
  rfl

@[simp]
theorem geometricController_apply_zero (R_v δ γ_s α_s : ℝ) :
    geometricController R_v δ γ_s α_s 0 = δ * (1 + R_v * γ_s) := by
  rfl

@[simp]
theorem geometricController_apply_one (R_v δ γ_s α_s : ℝ) :
    geometricController R_v δ γ_s α_s 1 = δ * α_s := by
  rfl

/-- Semiperimeter $S_i = (2 r_i + l_i) / 2$ of the symmetric tangent isosceles triangle with
equal slant sides $r_i = R_v / \cos |u'_{\psi,u}|$ and base $l_i = 2 R_v \tan |u'_{\psi,u}|$. -/
def incircleSemiperimeter (R_v φ : ℝ) : ℝ :=
  (2 * (R_v / Real.cos |φ|) + 2 * R_v * Real.tan |φ|) / 2

theorem incircleSemiperimeter_def (R_v φ : ℝ) :
    incircleSemiperimeter R_v φ =
      (2 * (R_v / Real.cos |φ|) + 2 * R_v * Real.tan |φ|) / 2 := by
  rfl

/-- Curvature radius $R_i(u'_{\psi,u}) = R_v / \mu_r + \sqrt{(S_i - r_i)^2 (S_i - l_i) / S_i}$
constructed from the incircle of the symmetric tangent isosceles triangle for $|u'_{\psi,u}| <
\pi / 2$. -/
def curvatureRadiusRi (R_v μ_r φ : ℝ) : ℝ :=
  let r_i := R_v / Real.cos |φ|
  let l_i := 2 * R_v * Real.tan |φ|
  let s_i := incircleSemiperimeter R_v φ
  R_v / μ_r + Real.sqrt ((s_i - r_i) ^ 2 * (s_i - l_i) / s_i)

theorem curvatureRadiusRi_def (R_v μ_r φ : ℝ) :
    curvatureRadiusRi R_v μ_r φ =
      R_v / μ_r +
        Real.sqrt
          ((incircleSemiperimeter R_v φ - R_v / Real.cos |φ|) ^ 2 *
            (incircleSemiperimeter R_v φ - 2 * R_v * Real.tan |φ|) /
              incircleSemiperimeter R_v φ) := by
  rfl

/-- Literal signed expression for $R_i(u'_{\psi,u})$ obtained when $l_i = 2 R_v \tan u'_{\psi,u}$
is evaluated without taking the absolute value of negative steering angles. -/
def literalRadiusRi (R_v μ_r φ : ℝ) : ℝ :=
  let r_i := R_v / Real.cos φ
  let l_i := 2 * R_v * Real.tan φ
  let s_i := (2 * r_i + l_i) / 2
  R_v / μ_r + Real.sqrt ((s_i - r_i) ^ 2 * (s_i - l_i) / s_i)

theorem literalRadiusRi_def (R_v μ_r φ : ℝ) :
    literalRadiusRi R_v μ_r φ =
      let r_i := R_v / Real.cos φ
      let l_i := 2 * R_v * Real.tan φ
      let s_i := (2 * r_i + l_i) / 2
      R_v / μ_r + Real.sqrt ((s_i - r_i) ^ 2 * (s_i - l_i) / s_i) := by
  rfl

/-- Arc-length normal-curvature controller input $\gamma_s(u'_{\psi,u}) = 1 / R_i(u'_{\psi,u})$. -/
def normalCurvatureInput (R_v μ_r φ : ℝ) : ℝ :=
  1 / curvatureRadiusRi R_v μ_r φ

theorem normalCurvatureInput_def (R_v μ_r φ : ℝ) :
    normalCurvatureInput R_v μ_r φ = 1 / curvatureRadiusRi R_v μ_r φ := by
  rfl

/-- Spherical-cap surface area $S_c = R_v^2 |u'_{\psi,u} - \psi|$ induced by the angular steering
difference on the imaginary sphere of radius `R_v`. -/
def sphericalCapArea (R_v φ ψ : ℝ) : ℝ :=
  R_v ^ 2 * |φ - ψ|

theorem sphericalCapArea_def (R_v φ ψ : ℝ) :
    sphericalCapArea R_v φ ψ = R_v ^ 2 * |φ - ψ| := by
  rfl

/-- Spherical-cap height $h_c = S_c / (2 \pi R_v)$ on the sphere of radius `R_v`. -/
def sphericalCapHeight (R_v φ ψ : ℝ) : ℝ :=
  sphericalCapArea R_v φ ψ / (2 * Real.pi * R_v)

theorem sphericalCapHeight_def (R_v φ ψ : ℝ) :
    sphericalCapHeight R_v φ ψ = sphericalCapArea R_v φ ψ / (2 * Real.pi * R_v) := by
  rfl

/-- Base diameter $a_c = 2 \sqrt{(S_c / \pi) - h_c^2}$ of the spherical cap of area `S_c` and
height `h_c`. -/
def sphericalCapBaseDiam (R_v φ ψ : ℝ) : ℝ :=
  2 * Real.sqrt (sphericalCapArea R_v φ ψ / Real.pi - sphericalCapHeight R_v φ ψ ^ 2)

theorem sphericalCapBaseDiam_def (R_v φ ψ : ℝ) :
    sphericalCapBaseDiam R_v φ ψ =
      2 * Real.sqrt (sphericalCapArea R_v φ ψ / Real.pi - sphericalCapHeight R_v φ ψ ^ 2) := by
  rfl

/-- Projection angle $\zeta = 2 \arctan(a_c / (2 R_v))$ of the spherical-cap base diameter on the
virtual sphere of radius `R_v`. -/
def projectionAngleZeta (R_v φ ψ : ℝ) : ℝ :=
  2 * Real.arctan (sphericalCapBaseDiam R_v φ ψ / (2 * R_v))

theorem projectionAngleZeta_def (R_v φ ψ : ℝ) :
    projectionAngleZeta R_v φ ψ =
      2 * Real.arctan (sphericalCapBaseDiam R_v φ ψ / (2 * R_v)) := by
  rfl

/-- Arc-length geodesic-curvature controller input
$\alpha_s(u'_{\psi,u}, \psi) = \tan(\zeta(u'_{\psi,u}, \psi)) / R_i(u'_{\psi,u})$. -/
def geodesicCurvatureInput (R_v μ_r φ ψ : ℝ) : ℝ :=
  Real.tan (projectionAngleZeta R_v φ ψ) / curvatureRadiusRi R_v μ_r φ

theorem geodesicCurvatureInput_def (R_v μ_r φ ψ : ℝ) :
    geodesicCurvatureInput R_v μ_r φ ψ =
      Real.tan (projectionAngleZeta R_v φ ψ) / curvatureRadiusRi R_v μ_r φ := by
  rfl

/-- Critical linear speed threshold $v_c = v_m (1 - \sigma)$ above which exponential rolling-rate
damping engages. -/
def criticalVelocity (v_m σ : ℝ) : ℝ :=
  v_m * (1 - σ)

theorem criticalVelocity_def (v_m σ : ℝ) :
    criticalVelocity v_m σ = v_m * (1 - σ) := by
  rfl

/-- Velocity-dependent arc-length step $\lambda_s(u_{v,u}, v_v)$, equal to `u_vu` for
`v_v ≤ v_c` and exponentially damped by $\exp(-(v_v - v_c) / T)$ for `v_v > v_c`. -/
def arcLengthStep (v_c T u_vu v_v : ℝ) : ℝ :=
  if v_v ≤ v_c then u_vu else u_vu * Real.exp (-(v_v - v_c) / T)

theorem arcLengthStep_def (v_c T u_vu v_v : ℝ) :
    arcLengthStep v_c T u_vu v_v =
      if v_v ≤ v_c then u_vu else u_vu * Real.exp (-(v_v - v_c) / T) := by
  rfl

@[simp]
theorem arcLengthStep_of_le {v_c v_v : ℝ} (h : v_v ≤ v_c) (T u_vu : ℝ) :
    arcLengthStep v_c T u_vu v_v = u_vu := by
  simp [arcLengthStep, h]

@[simp]
theorem arcLengthStep_of_gt {v_c v_v : ℝ} (h : v_c < v_v) (T u_vu : ℝ) :
    arcLengthStep v_c T u_vu v_v = u_vu * Real.exp (-(v_v - v_c) / T) := by
  simp [arcLengthStep, not_le.mpr h]

/-- Rolling rate $\delta = \lambda_s(u_{v,u}, v_v) / \lambda_t$ scaling the virtual-surface
controller channels in time, with time-step parameter `lamT`. -/
def rollingRate (v_c T lamT u_vu v_v : ℝ) : ℝ :=
  arcLengthStep v_c T u_vu v_v / lamT

theorem rollingRate_def (v_c T lamT u_vu v_v : ℝ) :
    rollingRate v_c T lamT u_vu v_v = arcLengthStep v_c T u_vu v_v / lamT := by
  rfl

/-- Complete assistive geometric controller $\mathbf{u}_c \in \mathbb{R}^2$ assembling
`rollingRate`, `normalCurvatureInput`, and `geodesicCurvatureInput` into `geometricController`. -/
def assistiveController (R_v μ_r v_c T lamT u_vu φ v_v ψ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  geometricController R_v (rollingRate v_c T lamT u_vu v_v)
    (normalCurvatureInput R_v μ_r φ) (geodesicCurvatureInput R_v μ_r φ ψ)

theorem assistiveController_def (R_v μ_r v_c T lamT u_vu φ v_v ψ : ℝ) :
    assistiveController R_v μ_r v_c T lamT u_vu φ v_v ψ =
      geometricController R_v (rollingRate v_c T lamT u_vu v_v)
        (normalCurvatureInput R_v μ_r φ) (geodesicCurvatureInput R_v μ_r φ ψ) := by
  rfl

@[simp]
theorem assistiveController_apply_zero (R_v μ_r v_c T lamT u_vu φ v_v ψ : ℝ) :
    assistiveController R_v μ_r v_c T lamT u_vu φ v_v ψ 0 =
      rollingRate v_c T lamT u_vu v_v * (1 + R_v * normalCurvatureInput R_v μ_r φ) := by
  rfl

@[simp]
theorem assistiveController_apply_one (R_v μ_r v_c T lamT u_vu φ v_v ψ : ℝ) :
    assistiveController R_v μ_r v_c T lamT u_vu φ v_v ψ 1 =
      rollingRate v_c T lamT u_vu v_v * geodesicCurvatureInput R_v μ_r φ ψ := by
  rfl

/-- Exponentially convergent safe-velocity squared norm envelope
$a_\rho^2 \|\mathbf{u}_u\|^2 (1 - \exp(-b_\rho \tau))^2$ used as the reference bound in the
shared-control boundedness criterion. -/
def referenceVelocityEnvelopeSq (a_ρ b_ρ τ : ℝ) (u_u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a_ρ ^ 2 * ‖u_u‖ ^ 2 * (1 - Real.exp (-b_ρ * τ)) ^ 2

theorem referenceVelocityEnvelopeSq_def (a_ρ b_ρ τ : ℝ) (u_u : EuclideanSpace ℝ (Fin 2)) :
    referenceVelocityEnvelopeSq a_ρ b_ρ τ u_u =
      a_ρ ^ 2 * ‖u_u‖ ^ 2 * (1 - Real.exp (-b_ρ * τ)) ^ 2 := by
  rfl

end Papers.arxiv_2202_01969

end
