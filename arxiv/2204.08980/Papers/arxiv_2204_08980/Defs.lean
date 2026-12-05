module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Optimal Control
   for Kinematic Bicycle Model with Continuous-time Safety Guarantees: A Sequential Second-order
   Cone Programming Approach", arXiv:2204.08980 (v1), https://arxiv.org/abs/2204.08980, DOI:
   https://doi.org/10.1109/LRA.2022.3204903. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSplineCurve
public import PaperLib.NumericalAnalysis.Approximation.BSplineSmoothness
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Continuous-Time Safe Kinematic Bicycle Optimal Control (`arXiv:2204.08980v1`)

This module defines all mathematical objects, safety sets, B-spline parameterizations, and
optimization problems (`OPT`, `FLAT-OPT`, `PATH-SOCP`, `TIME-SOCP`, and `SPEED-SOCP`) from
Sections II–IV of Freire and Xu, `arXiv:2204.08980v1`, on canonical Euclidean, Lorentz
second-order cone (`ProperCone.secondOrderCone`), and clamped uniform B-spline
(`BSpline.clampedUniformCurve`, `BSpline.vcp`) carriers.

## Main declarations

* Carriers & coordinates: `Pos`, `State`, `Input`, `statePos`, `stateV`, `statePsi`, `unitDir`,
  `cross2D`.
* Kinematic bicycle model & flat maps: `bicycleDrift`, `bicycleControlMap`, `bicycleRhs`,
  `IsBicycleTrajectory`, `steeringAngle`, `pathSteeringAngle`, `rawFlatState`, `rawFlatInput`,
  `rotatedHeading`, `paramFlatState`, `paramFlatInput`.
* Safety sets: `steeringSafetySet`, `drivableSafetySet`, `speedSafetySet`, `accelSafetySet`.
* Second-order cone predicates: `memSOC`, `socSet`.
* Problem formulations: `ProblemData`, `lagrangeCost`, `optObjective`, `IsOptFeasible`,
  `IsPath`, `IsSpeedProfile`, `IsFlatOptFeasible`, `bsplinePath`, `bsplineSpeed`,
  `PathSteeringCvxCond`, `PathObstacleCvxCond`, `IsPathSocpFeasible`, `IsTimeSocpFeasible`,
  `SpeedBoundCvxCond`, `AccelBoundCvxCond`, `IsSpeedSocpFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2204_08980

/-! ### 1. Euclidean State, Position, and Input Spaces -/

/-- Planar rear-wheel position space $\mathbb{R}^2$ equipped with the Euclidean $\ell_2$ norm. -/
abbrev Pos := EuclideanSpace ℝ (Fin 2)

/-- Kinematic bicycle state space $\mathbb{R}^4$ with coordinates $(x, y, v, \psi)^T$. -/
abbrev State := EuclideanSpace ℝ (Fin 4)

/-- Kinematic bicycle control input space $\mathbb{R}^2$ with coordinates
$(\dot{v}, \dot{\psi})^T$. -/
abbrev Input := EuclideanSpace ℝ (Fin 2)

/-- First coordinate $x$ of a state vector $\mathbf{x} = (x, y, v, \psi)^T$. -/
def stateX (x : State) : ℝ := x 0

/-- Second coordinate $y$ of a state vector $\mathbf{x} = (x, y, v, \psi)^T$. -/
def stateY (x : State) : ℝ := x 1

/-- Longitudinal velocity component $v$ of a state vector $\mathbf{x} = (x, y, v, \psi)^T$. -/
def stateV (x : State) : ℝ := x 2

/-- Heading angle component $\psi$ of a state vector $\mathbf{x} = (x, y, v, \psi)^T$. -/
def statePsi (x : State) : ℝ := x 3

/-- Rear-wheel position vector $\mathbf{r} = (x, y)^T$ extracted from a state vector. -/
def statePos (x : State) : Pos := !₂[x 0, x 1]

/-- Longitudinal acceleration input $\dot{v}$ extracted from
$\mathbf{u} = (\dot{v}, \dot{\psi})^T$. -/
def inputVdot (u : Input) : ℝ := u 0

/-- Heading rate input $\dot{\psi}$ extracted from $\mathbf{u} = (\dot{v}, \dot{\psi})^T$. -/
def inputPsidot (u : Input) : ℝ := u 1

/-- Constructor for a state vector $\mathbf{x} = (x, y, v, \psi)^T$. -/
def mkState (x y v ψ : ℝ) : State := !₂[x, y, v, ψ]

/-- Constructor for a planar position vector $(x, y)^T$. -/
def mkPos (x y : ℝ) : Pos := !₂[x, y]

/-- Constructor for a control input vector $(\dot{v}, \dot{\psi})^T$. -/
def mkInput (vdot psidot : ℝ) : Input := !₂[vdot, psidot]

/-- Planar unit direction vector $(\cos \psi, \sin \psi)^T$. -/
noncomputable def unitDir (ψ : ℝ) : Pos := !₂[Real.cos ψ, Real.sin ψ]

/-- Scalar signed $2$D cross product $a_0 b_1 - a_1 b_0$ (the $z$-component of $a \times b$). -/
def cross2D (a b : Pos) : ℝ := a 0 * b 1 - a 1 * b 0

@[simp] theorem stateX_mkState (x y v ψ : ℝ) : stateX (mkState x y v ψ) = x := by
  rfl

@[simp] theorem stateY_mkState (x y v ψ : ℝ) : stateY (mkState x y v ψ) = y := by
  rfl

@[simp] theorem stateV_mkState (x y v ψ : ℝ) : stateV (mkState x y v ψ) = v := by
  rfl

@[simp] theorem statePsi_mkState (x y v ψ : ℝ) : statePsi (mkState x y v ψ) = ψ := by
  rfl

@[simp] theorem statePos_mkState (x y v ψ : ℝ) : statePos (mkState x y v ψ) = mkPos x y := by
  ext i; fin_cases i <;> rfl

@[simp] theorem inputVdot_mkInput (a b : ℝ) : inputVdot (mkInput a b) = a := by
  rfl

@[simp] theorem inputPsidot_mkInput (a b : ℝ) : inputPsidot (mkInput a b) = b := by
  rfl

@[simp] theorem unitDir_zero_coord (ψ : ℝ) : unitDir ψ 0 = Real.cos ψ := by
  rfl

@[simp] theorem unitDir_one_coord (ψ : ℝ) : unitDir ψ 1 = Real.sin ψ := by
  rfl

/-- Every `unitDir ψ` has Euclidean norm `1`. -/
@[simp] theorem norm_unitDir (ψ : ℝ) : ‖unitDir ψ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, unitDir, Real.cos_sq_add_sin_sq]

/-- `cross2D` is alternating (`cross2D a a = 0`). -/
@[simp] theorem cross2D_self (a : Pos) : cross2D a a = 0 := by
  simp only [cross2D]; ring

/-- Bilinear scaling of `cross2D` in the first argument. -/
theorem cross2D_smul_left (c : ℝ) (a b : Pos) : cross2D (c • a) b = c * cross2D a b := by
  simp only [cross2D, PiLp.smul_apply, smul_eq_mul]; ring

/-- Bilinear scaling of `cross2D` in the second argument. -/
theorem cross2D_smul_right (c : ℝ) (a b : Pos) : cross2D a (c • b) = c * cross2D a b := by
  simp only [cross2D, PiLp.smul_apply, smul_eq_mul]; ring

/-- Additivity of `cross2D` in the second argument. -/
theorem cross2D_add_right (a b c : Pos) : cross2D a (b + c) = cross2D a b + cross2D a c := by
  simp only [cross2D, PiLp.add_apply]; ring

/-- Lagrange's identity in $\mathbb{R}^2$:
`(inner ℝ a b) ^ 2 + (cross2D a b) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2`. -/
theorem inner_sq_add_cross2D_sq (a b : Pos) :
    (inner ℝ a b) ^ 2 + (cross2D a b) ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, cross2D]
  ring

/-- Cross-product norm bound `|cross2D a b| ≤ ‖a‖ * ‖b‖`. -/
theorem abs_cross2D_le (a b : Pos) : |cross2D a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : (cross2D a b) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    nlinarith [inner_sq_add_cross2D_sq a b, sq_nonneg (inner ℝ a b)]
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [sq_abs (cross2D a b), abs_nonneg (cross2D a b)]

/-! ### 2. Kinematic Bicycle Model and Differential Flatness Maps (§II-A & §III) -/

/-- Drift vector field $f(\mathbf{x}) = (v \cos \psi, v \sin \psi, 0, 0)^T$ of the kinematic
bicycle model (`\eqref{dyn_model}`). -/
noncomputable def bicycleDrift (x : State) : State :=
  mkState (stateV x * Real.cos (statePsi x)) (stateV x * Real.sin (statePsi x)) 0 0

/-- Control-input matrix $g(\mathbf{x}) = [0_{2 \times 2}; I_2]^T$ (`\eqref{dyn_model}`). -/
def bicycleControlMat : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![0, 0], ![0, 0], ![1, 0], ![0, 1]]

/-- Control action $g(\mathbf{x}) \mathbf{u} = (0, 0, \dot{v}, \dot{\psi})^T$
(`\eqref{dyn_model}`). -/
def bicycleControlMap (u : Input) : State :=
  mkState 0 0 (inputVdot u) (inputPsidot u)

/-- Right-hand side $f(\mathbf{x}) + g(\mathbf{x}) \mathbf{u}$ of the kinematic bicycle ODE
(`\eqref{dyn_model}`). -/
noncomputable def bicycleRhs (x : State) (u : Input) : State :=
  bicycleDrift x + bicycleControlMap u

/-- Matrix-vector representation `bicycleControlMap u` equals `bicycleControlMat *ᵥ u`. -/
theorem bicycleControlMap_eq_mulVec (u : Input) (i : Fin 4) :
    bicycleControlMap u i = bicycleControlMat.mulVec u i := by
  fin_cases i <;> simp [bicycleControlMap, mkState, inputVdot, inputPsidot, bicycleControlMat,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Continuous-time ODE satisfaction
`\dot{\mathbf{x}}(t) = f(\mathbf{x}(t)) + g(\mathbf{x}(t)) \mathbf{u}(t)`
on `[0, t_f]` (`\eqref{dyn_model}`, `\eqref{OPT-CTRL1}`). -/
def IsBicycleTrajectory (t_f : ℝ) (x : ℝ → State) (u : ℝ → Input) : Prop :=
  ∀ t ∈ Set.Icc 0 t_f, HasDerivWithinAt x (bicycleRhs (x t) (u t)) (Set.Icc 0 t_f) t

/-- Front-wheel steering angle $\gamma = \arctan(L \dot{\psi} / v)$ (§II-A). -/
noncomputable def steeringAngle (L : ℝ) (x : State) (u : Input) : ℝ :=
  Real.arctan (L * inputPsidot u / stateV x)

/-- Singularity-free curvature steering angle
$\gamma_{\mathrm{path}} = \arctan(L (x' y'' - y' x'') / \|\boldsymbol{\theta}'\|_2^3)$
along a regular path (proof of Lemma 1, `\label{ncvx_gamma}`). -/
noncomputable def pathSteeringAngle (L : ℝ) (θ' θ'' : Pos) : ℝ :=
  Real.arctan (L * cross2D θ' θ'' / ‖θ'‖ ^ 3)

/-- Literal flat state map $\Phi(\mathbf{y}, \dot{\mathbf{y}})$ from `\eqref{flat_map}` using the
principal branch $\psi = \arctan(\dot{y}/\dot{x}) \in (-\pi/2, \pi/2)$. -/
noncomputable def rawFlatState (y yDot : Pos) : State :=
  mkState (y 0) (y 1) ‖yDot‖ (Real.arctan (yDot 1 / yDot 0))

/-- Literal flat input map $\Psi(\mathbf{y}, \dot{\mathbf{y}}, \ddot{\mathbf{y}})$ from
`\eqref{flat_map}`. -/
noncomputable def rawFlatInput (yDot yDDot : Pos) : Input :=
  mkInput (inner ℝ yDot yDDot / ‖yDot‖) (cross2D yDot yDDot / ‖yDot‖ ^ 2)

/-- Smooth rotated heading lift centered at reference direction $\varphi \in \mathbb{R}$:
$\psi_\varphi(\mathbf{w}) = \varphi + \arctan((-\sin\varphi\, w_0 + \cos\varphi\, w_1) /
(\cos\varphi\, w_0 + \sin\varphi\, w_1))$.
Smooth on the open half-plane $\langle (\cos\varphi, \sin\varphi), \mathbf{w} \rangle > 0$ and
reduces identically to $\arctan(w_1 / w_0)$ at $\varphi = 0$. -/
noncomputable def rotatedHeading (φ : ℝ) (w : Pos) : ℝ :=
  φ + Real.arctan
    ((-Real.sin φ * w 0 + Real.cos φ * w 1) / (Real.cos φ * w 0 + Real.sin φ * w 1))

/-- At $\varphi = 0$, `rotatedHeading` reduces verbatim to $\arctan(w_1 / w_0)$. -/
@[simp] theorem rotatedHeading_zero (w : Pos) :
    rotatedHeading 0 w = Real.arctan (w 1 / w 0) := by
  simp [rotatedHeading]

/-- First derivative $\boldsymbol{\theta}'(s)$ of a path within `[0, 1]`. -/
noncomputable def pathDeriv (θ : ℝ → Pos) : ℝ → Pos :=
  derivWithin θ (Set.Icc 0 1)

/-- Second derivative $\boldsymbol{\theta}''(s)$ of a path within `[0, 1]`. -/
noncomputable def pathDeriv2 (θ : ℝ → Pos) : ℝ → Pos :=
  iteratedDerivWithin 2 θ (Set.Icc 0 1)

/-- First derivative $\dot{s}(t)$ of a speed profile within `[0, t_f]`. -/
noncomputable def speedDeriv (t_f : ℝ) (s : ℝ → ℝ) : ℝ → ℝ :=
  derivWithin s (Set.Icc 0 t_f)

/-- Second derivative $\ddot{s}(t)$ of a speed profile within `[0, t_f]`. -/
noncomputable def speedDeriv2 (t_f : ℝ) (s : ℝ → ℝ) : ℝ → ℝ :=
  iteratedDerivWithin 2 s (Set.Icc 0 t_f)

/-- Parameterized flat output $\mathbf{y}(t) = \boldsymbol{\theta}(s(t))$
(`\eqref{flat_parameterization}`). -/
def paramFlatOutput (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) : Pos :=
  θ (s t)

/-- First time derivative $\dot{\mathbf{y}}(t) = \dot{s}(t) \boldsymbol{\theta}'(s(t))$
(`\eqref{flat_parameterization_dot}`). -/
noncomputable def paramFlatOutputDot (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) : Pos :=
  speedDeriv t_f s t • pathDeriv θ (s t)

/-- Second time derivative
$\ddot{\mathbf{y}}(t) = \ddot{s}(t)\boldsymbol{\theta}'(s(t)) +
\dot{s}(t)^2 \boldsymbol{\theta}''(s(t))$
(`\eqref{flat_parameterization_ddot}`). -/
noncomputable def paramFlatOutputDDot (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) : Pos :=
  speedDeriv2 t_f s t • pathDeriv θ (s t) + (speedDeriv t_f s t) ^ 2 • pathDeriv2 θ (s t)

/-- Tangential acceleration component $a_t(t) = \ddot{s}(t) \|\boldsymbol{\theta}'(s(t))\|_2$
(Lemma 4, `\eqref{ncvx_v_dot_cst}`). -/
noncomputable def tangentialAccel (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  speedDeriv2 t_f s t * ‖pathDeriv θ (s t)‖

/-- Normal acceleration component
$a_n(t) = \dot{s}(t)^2 (\boldsymbol{\theta}'(s(t)) \cdot \boldsymbol{\theta}''(s(t))) /
\|\boldsymbol{\theta}'(s(t))\|_2$
(Lemma 4, `\eqref{ncvx_v_dot_cst}`). -/
noncomputable def normalAccel (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  (speedDeriv t_f s t) ^ 2 * inner ℝ (pathDeriv θ (s t)) (pathDeriv2 θ (s t)) /
    ‖pathDeriv θ (s t)‖

/-- Singularity-free parameterized flat state trajectory $\Phi(t)$ with reference heading angle
$\varphi$ (`\eqref{flat_map}`–`\eqref{flat_parameterization}`, Remark 1).
Matches `rawFlatState` identically whenever $\varphi = 0$, $\dot{s}(t) > 0$, and
$\boldsymbol{\theta}'(s(t)) \ne 0$, while remaining smooth across zero-speed instants
$\dot{s}(t) = 0$. -/
noncomputable def paramFlatState (φ t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) : State :=
  mkState
    (θ (s t) 0)
    (θ (s t) 1)
    (speedDeriv t_f s t * ‖pathDeriv θ (s t)‖)
    (rotatedHeading φ (pathDeriv θ (s t)))

/-- Singularity-free parameterized flat input trajectory $\Psi(t)$
(`\eqref{flat_map}`–`\eqref{flat_parameterization}`, Remark 1).
Matches `rawFlatInput` identically whenever $\dot{s}(t) > 0$ and $\boldsymbol{\theta}'(s(t)) \ne 0$,
while remaining smooth across zero-speed instants $\dot{s}(t) = 0$. -/
noncomputable def paramFlatInput (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) : Input :=
  mkInput
    (tangentialAccel t_f θ s t + normalAccel t_f θ s t)
    (speedDeriv t_f s t * cross2D (pathDeriv θ (s t)) (pathDeriv2 θ (s t)) /
      ‖pathDeriv θ (s t)‖ ^ 2)

/-! ### 3. Safety Sets (§III-A & §III-B) and Second-Order Cone Predicates (§II-C) -/

/-- Steering angle safety set
$\mathcal{S}_\gamma = \{(\mathbf{x}, \mathbf{u}) : |\gamma| \le \overline{\gamma} < \pi/2\}$
(`\eqref{safe_set_gamma}`). -/
def steeringSafetySet (L γBar : ℝ) : Set (State × Input) :=
  {p | |steeringAngle L p.1 p.2| ≤ γBar ∧ γBar < Real.pi / 2}

/-- Drivable safety set
$\mathcal{S}_D = \{\mathbf{x} \in \mathbb{R}^4 : \mathbf{r} = (x, y)^T \in \mathcal{D}\}$
(`\eqref{safe_set_obs}`). -/
def drivableSafetySet (D : Set Pos) : Set State :=
  {x | statePos x ∈ D}

/-- Forward speed safety set
$\mathcal{S}_v = \{\mathbf{x} \in \mathbb{R}^4 : 0 \le v \le \overline{v}\}$
(`\eqref{safe_set_v}`). -/
def speedSafetySet (vBar : ℝ) : Set State :=
  {x | 0 ≤ stateV x ∧ stateV x ≤ vBar}

/-- Linear acceleration safety set
$\mathcal{S}_{\dot{v}} = \{\mathbf{u} \in \mathbb{R}^2 : |\dot{v}| \le \overline{a}\}$
(`\eqref{safe_set_v_dot}`). -/
def accelSafetySet (aBar : ℝ) : Set Input :=
  {u | |inputVdot u| ≤ aBar}

/-- Membership `(t, v) ∈ ProperCone.secondOrderCone E`, encoding the canonical Lorentz
second-order cone constraint `‖v‖ ≤ t` (`\eqref{SOCP_form2}`). -/
def memSOC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (t : ℝ) : Prop :=
  WithLp.toLp 2 (t, v) ∈ ProperCone.secondOrderCone E

/-- Characterization of `memSOC` as `‖v‖ ≤ t`. -/
@[simp] theorem memSOC_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (t : ℝ) : memSOC v t ↔ ‖v‖ ≤ t := by
  simp [memSOC, ProperCone.mem_secondOrderCone_iff]

/-- A planar second-order cone constraint set
$\{\mathbf{r} \in \mathbb{R}^2 : \|A \mathbf{r} + \mathbf{b}\|_2 \le \mathbf{c}^T \mathbf{r} + d\}$
(`\eqref{SOCP_form2}`, Proposition 3). -/
def socSet {n : ℕ} (A : Pos →L[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
    (c : Pos) (d : ℝ) : Set Pos :=
  {r | memSOC (A r + b) (inner ℝ c r + d)}

/-! ### 4. Problem Data, `OPT`, `FLAT-OPT`, and B-Spline Parameterizations (§II-D, §III-C, §IV) -/

/-- Problem specification for the kinematic bicycle optimal control problem `\eqref{OPT-CTRL}`. -/
structure ProblemData where
  /-- Initial state $\mathbf{x}_0 = (x_0, y_0, v_0, \psi_0)^T$. -/
  x0 : State
  /-- Final state $\mathbf{x}_f = (x_f, y_f, v_f, \psi_f)^T$. -/
  xf : State
  /-- Wheelbase length $L > 0$. -/
  L : ℝ
  /-- Speed upper bound $\overline{v} > 0$. -/
  vBar : ℝ
  /-- Maximum longitudinal acceleration and braking $\overline{a} > 0$. -/
  aBar : ℝ
  /-- Maximum front-wheel steering angle $0 < \overline{\gamma} < \pi / 2$. -/
  γBar : ℝ
  /-- Obstacle-free planar region $\mathcal{D} \subseteq \mathbb{R}^2$. -/
  D : Set Pos
  /-- Duration tradeoff penalty $\nu > 0$. -/
  ν : ℝ
  /-- Positivity of wheelbase length. -/
  hL : 0 < L
  /-- Positivity of speed limit. -/
  hvBar : 0 < vBar
  /-- Positivity of acceleration limit. -/
  haBar : 0 < aBar
  /-- Positivity of steering angle limit. -/
  hγBar_pos : 0 < γBar
  /-- Strict upper bound $\overline{\gamma} < \pi / 2$. -/
  hγBar_lt : γBar < Real.pi / 2
  /-- Positivity of duration penalty. -/
  hν : 0 < ν

/-- Acceleration-norm Lagrange cost $L(\mathbf{x}, \mathbf{u}) = \dot{v}^2 + v^2 \dot{\psi}^2$
(§IV-B). -/
def lagrangeCost (x : State) (u : Input) : ℝ :=
  (inputVdot u) ^ 2 + (stateV x) ^ 2 * (inputPsidot u) ^ 2

/-- Objective functional $\nu t_f + \int_0^{t_f} L(\mathbf{x}(t), \mathbf{u}(t)) \, \mathrm{d}t$
of `\eqref{OPT-CTRL}` and `\eqref{FLAT-OPT}`. -/
noncomputable def optObjective (ν t_f : ℝ) (Lcost : State → Input → ℝ)
    (x : ℝ → State) (u : ℝ → Input) : ℝ :=
  ν * t_f + ∫ t in (0 : ℝ)..t_f, Lcost (x t) (u t)

/-- Feasibility in the original continuous-time optimal control problem `\eqref{OPT-CTRL}`. -/
def IsOptFeasible (P : ProblemData) (t_f : ℝ) (x : ℝ → State) (u : ℝ → Input) : Prop :=
  0 < t_f ∧
  IsBicycleTrajectory t_f x u ∧
  x 0 = P.x0 ∧ x t_f = P.xf ∧
  (∀ t ∈ Set.Icc 0 t_f, x t ∈ speedSafetySet P.vBar) ∧
  (∀ t ∈ Set.Icc 0 t_f, u t ∈ accelSafetySet P.aBar) ∧
  (∀ t ∈ Set.Icc 0 t_f, (x t, u t) ∈ steeringSafetySet P.L P.γBar) ∧
  (∀ t ∈ Set.Icc 0 t_f, x t ∈ drivableSafetySet P.D)

/-- A *path* is a $C^2$ planar curve $\boldsymbol{\theta} : [0, 1] \to \mathbb{R}^2$ (§III). -/
def IsPath (θ : ℝ → Pos) : Prop :=
  ContDiffOn ℝ 2 θ (Set.Icc 0 1)

/-- A *speed profile* is a $C^2$ map $s : [0, t_f] \to [0, 1]$ (§III). -/
def IsSpeedProfile (t_f : ℝ) (s : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 s (Set.Icc 0 t_f) ∧ Set.MapsTo s (Set.Icc 0 t_f) (Set.Icc 0 1)

/-- Feasibility in the flattened optimal control problem `\eqref{FLAT-OPT}` with reference
direction $\varphi$, including regularity
$\langle (\cos\varphi, \sin\varphi), \boldsymbol{\theta}'(s) \rangle > 0$
and the corrected speed bound $\dot{s}(t)\|\boldsymbol{\theta}'(s(t))\|_2 \le \overline{v}$. -/
def IsFlatOptFeasible (P : ProblemData) (φ t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) : Prop :=
  0 < t_f ∧
  IsPath θ ∧
  IsSpeedProfile t_f s ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < inner ℝ (unitDir φ) (pathDeriv θ u)) ∧
  paramFlatState φ t_f θ s 0 = P.x0 ∧
  paramFlatState φ t_f θ s t_f = P.xf ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1,
    |cross2D (pathDeriv θ u) (pathDeriv2 θ u)| / ‖pathDeriv θ u‖ ^ 3 ≤
      Real.tan P.γBar / P.L) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1, θ u ∈ P.D) ∧
  (∀ t ∈ Set.Icc 0 t_f,
    0 ≤ speedDeriv t_f s t ∧ speedDeriv t_f s t * ‖pathDeriv θ (s t)‖ ≤ P.vBar) ∧
  (∀ t ∈ Set.Icc 0 t_f, |tangentialAccel t_f θ s t + normalAccel t_f θ s t| ≤ P.aBar)

/-- **B-spline path** (Definition 2, `\label{B-spline Path}`): degree-$d$ clamped uniform B-spline
curve in $\mathbb{R}^2$ on `[0, 1]` with control points `Θ : Fin (N + 1) → Pos`. -/
noncomputable def bsplinePath (d N : ℕ) (Θ : Fin (N + 1) → Pos) : ℝ → Pos :=
  BSpline.clampedUniformCurve d N 0 1 Θ

/-- $r$-th order virtual control points $\boldsymbol{\Theta}_j^{(r)}$ of a B-spline path
(Definition 1, `\label{virtual_control_points}`). -/
noncomputable def bsplinePathVcp (d N : ℕ) (Θ : Fin (N + 1) → Pos) (r : ℕ) :
    Fin (N + r + 1) → Pos :=
  BSpline.vcp (BSpline.clampedUniformKnot N d 0 1) d N Θ r

/-- **B-spline speed profile** (Definition 3, `\label{B-spline Speed Profile}`): degree-$d$ clamped
uniform B-spline curve in $\mathbb{R}$ on `[0, t_f]` with control points `p : Fin (N + 1) → ℝ`. -/
noncomputable def bsplineSpeed (d N : ℕ) (t_f : ℝ) (p : Fin (N + 1) → ℝ) : ℝ → ℝ :=
  BSpline.clampedUniformCurve d N 0 t_f p

/-- $r$-th order virtual control points $p_j^{(r)}$ of a B-spline speed profile
(Definition 1, `\label{virtual_control_points}`). -/
noncomputable def bsplineSpeedVcp (d N : ℕ) (t_f : ℝ) (p : Fin (N + 1) → ℝ) (r : ℕ) :
    Fin (N + r + 1) → ℝ :=
  BSpline.vcp (BSpline.clampedUniformKnot N d 0 t_f) d N p r

/-! ### 5. The Three Sequential SOCPs (`PATH-SOCP`, `TIME-SOCP`, `SPEED-SOCP`, §IV) -/

/-- Sufficient convex steering-angle conditions `\eqref{cvx_gamma_cst}` of Proposition 2
(`\label{cvx_gamma}`). -/
def PathSteeringCvxCond (L γBar α : ℝ) (rHat : Pos) (d N : ℕ)
    (Θ : Fin (N + 1) → Pos) (vUnder aBarTheta β : ℝ) : Prop :=
  0 < α ∧
  ‖rHat‖ = 1 ∧
  0 ≤ β ∧
  0 ≤ vUnder ∧
  (∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N →
    vUnder ≤ inner ℝ rHat (bsplinePathVcp d N Θ 1 j)) ∧
  (∀ j : Fin (N + 3), 2 ≤ j.val → j.val ≤ N →
    ‖bsplinePathVcp d N Θ 2 j‖ ≤ aBarTheta) ∧
  memSOC !₂[2 * α, 4 * Real.tan γBar / L * β - 1] (4 * β * Real.tan γBar / L + 1) ∧
  aBarTheta ≤ α * vUnder - β

/-- Sufficient convex obstacle-avoidance condition `\eqref{cvx_obs_cst}` of Proposition 3
(`\label{cvx_obs}`). -/
def PathObstacleCvxCond (D : Set Pos) (N : ℕ) (Θ : Fin (N + 1) → Pos) : Prop :=
  ∀ j : Fin (N + 1), Θ j ∈ D

/-- Objective functional of `\eqref{A-SOCP}` (`PATH-SOCP`). -/
noncomputable def pathSocpObjective (d N : ℕ) (Θ : Fin (N + 1) → Pos)
    (vOver vUnder aBarTheta : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, ‖iteratedDerivWithin 3 (bsplinePath d N Θ) (Set.Icc 0 1) s‖ ^ 2) +
    vOver - vUnder + aBarTheta

/-- Feasibility in `\eqref{A-SOCP}` (`PATH-SOCP`, §IV-A). -/
def IsPathSocpFeasible (P : ProblemData) (α : ℝ) (rHat : Pos) (d N : ℕ)
    (Θ : Fin (N + 1) → Pos) (vOver vUnder aBarTheta β : ℝ) : Prop :=
  3 ≤ d ∧ d ≤ N ∧
  Θ ⟨0, by omega⟩ = statePos P.x0 ∧
  Θ ⟨N, by omega⟩ = statePos P.xf ∧
  bsplinePathVcp d N Θ 1 ⟨1, by omega⟩ = vOver • unitDir (statePsi P.x0) ∧
  bsplinePathVcp d N Θ 1 ⟨N, by omega⟩ = vOver • unitDir (statePsi P.xf) ∧
  (∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N → ‖bsplinePathVcp d N Θ 1 j‖ ≤ vOver) ∧
  PathSteeringCvxCond P.L P.γBar α rHat d N Θ vUnder aBarTheta β ∧
  PathObstacleCvxCond P.D N Θ

/-- Uniform spatial grid point $s_i = i / N_t$ for `\eqref{B-SOCP}` (`TIME-SOCP`). -/
noncomputable def timeGridPoint (N_t : ℕ) (i : Fin (N_t + 1)) : ℝ :=
  (i.val : ℝ) / (N_t : ℝ)

/-- Discretized Lagrange cost
$L(s_i, a_i, b_i) = \|a_i \boldsymbol{\theta}'(s_i) + b_i \boldsymbol{\theta}''(s_i)\|_2^2$
(§IV-B). -/
noncomputable def timeSocpLagrange (θ : ℝ → Pos) (s a b : ℝ) : ℝ :=
  ‖a • pathDeriv θ s + b • pathDeriv2 θ s‖ ^ 2

/-- Objective functional of `\eqref{B-SOCP}` (`TIME-SOCP`). -/
noncomputable def timeSocpObjective (ν : ℝ) (θ : ℝ → Pos) (N_t : ℕ)
    (a b d : Fin (N_t + 1) → ℝ) : ℝ :=
  (∑ i : Fin N_t, 2 * ν * (1 / (N_t : ℝ)) * d i.castSucc) +
    ∑ i : Fin (N_t + 1), timeSocpLagrange θ (timeGridPoint N_t i) (a i) (b i)

/-- Exact constant-acceleration segment duration
$\Delta t_i = \frac{2 \Delta s}{\sqrt{b_i} + \sqrt{b_{i-1}}}$ for `TIME-SOCP` (§IV-B). -/
noncomputable def timeSocpSegmentDuration (Δs bPrev bCurr : ℝ) : ℝ :=
  2 * Δs / (Real.sqrt bCurr + Real.sqrt bPrev)

/-- Total recovered trajectory duration $t_f = \sum_{i=1}^{N_t} \Delta t_i$ for `TIME-SOCP`. -/
noncomputable def timeSocpTotalDuration (N_t : ℕ) (b : Fin (N_t + 1) → ℝ) : ℝ :=
  ∑ i : Fin N_t, timeSocpSegmentDuration (1 / (N_t : ℝ)) (b i.castSucc) (b i.succ)

/-- Feasibility in `\eqref{B-SOCP}` (`TIME-SOCP`, §IV-B) with corrected normal-acceleration
denominator $\|\boldsymbol{\theta}'(s_i)\|_2$. -/
def IsTimeSocpFeasible (P : ProblemData) (θ : ℝ → Pos) (N_t : ℕ)
    (a b c d : Fin (N_t + 1) → ℝ) : Prop :=
  1 ≤ N_t ∧
  (∀ i : Fin (N_t + 1), memSOC !₂[2 * c i, b i - 1] (b i + 1)) ∧
  (∀ i : Fin N_t,
    memSOC !₂[(2 : ℝ), (c i.succ + c i.castSucc) - d i.castSucc]
      ((c i.succ + c i.castSucc) + d i.castSucc)) ∧
  (∀ i : Fin N_t, 2 * (1 / (N_t : ℝ)) * a i.succ = b i.succ - b i.castSucc) ∧
  b 0 * ‖pathDeriv θ 0‖ ^ 2 = (stateV P.x0) ^ 2 ∧
  b (Fin.last N_t) * ‖pathDeriv θ 1‖ ^ 2 = (stateV P.xf) ^ 2 ∧
  (∀ i : Fin (N_t + 1), b i * ‖pathDeriv θ (timeGridPoint N_t i)‖ ^ 2 ≤ P.vBar ^ 2) ∧
  (∀ i : Fin (N_t + 1),
    |a i * ‖pathDeriv θ (timeGridPoint N_t i)‖ +
      b i * (inner ℝ (pathDeriv θ (timeGridPoint N_t i)) (pathDeriv2 θ (timeGridPoint N_t i)) /
        ‖pathDeriv θ (timeGridPoint N_t i)‖)| ≤ P.aBar)

/-- Sufficient convex speed-bound condition `\eqref{cvx_v_cst}` of Proposition 4
(`\label{cvx_v}`). -/
def SpeedBoundCvxCond (vBar vOver : ℝ) (d N : ℕ) (t_f : ℝ) (p : Fin (N + 1) → ℝ) : Prop :=
  ∀ j : Fin (N + 2), 1 ≤ j.val → j.val ≤ N →
    0 ≤ vOver * bsplineSpeedVcp d N t_f p 1 j ∧ vOver * bsplineSpeedVcp d N t_f p 1 j ≤ vBar

/-- Sufficient convex acceleration-bound conditions `\eqref{cvx_v_dot_cst}` of Proposition 5
(`\label{cvx_v_dot}`). -/
def AccelBoundCvxCond (aBar vOver aBarTheta : ℝ) (d N : ℕ) (t_f : ℝ)
    (p : Fin (N + 1) → ℝ) (κBar εBar : Fin (N - d + 1) → ℝ) : Prop :=
  (∀ k : Fin (N - d + 1), 0 ≤ κBar k ∧ 0 ≤ εBar k) ∧
  (∀ k : Fin (N - d + 1), ∀ j : Fin (N + 2), k.val + 1 ≤ j.val → j.val ≤ k.val + d →
    0 ≤ bsplineSpeedVcp d N t_f p 1 j ∧ bsplineSpeedVcp d N t_f p 1 j ≤ κBar k) ∧
  (∀ k : Fin (N - d + 1), ∀ j : Fin (N + 3), k.val + 2 ≤ j.val → j.val ≤ k.val + d →
    -εBar k ≤ bsplineSpeedVcp d N t_f p 2 j ∧ bsplineSpeedVcp d N t_f p 2 j ≤ εBar k) ∧
  (∀ k : Fin (N - d + 1),
    memSOC
      !₂[Real.sqrt (2 * aBarTheta) * κBar k,
        -(vOver / Real.sqrt 2) * εBar k + (aBar - 1) / Real.sqrt 2]
      (-(vOver / Real.sqrt 2) * εBar k + (aBar + 1) / Real.sqrt 2))

/-- Objective functional $\int_0^{t_f} \dddot{s}^2(t) \, \mathrm{d}t$ of `\eqref{C-SOCP}`
(`SPEED-SOCP`). -/
noncomputable def speedSocpObjective (d N : ℕ) (t_f : ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..t_f, (iteratedDerivWithin 3 (bsplineSpeed d N t_f p) (Set.Icc 0 t_f) t) ^ 2

/-- Feasibility in `\eqref{C-SOCP}` (`SPEED-SOCP`, §IV-C). -/
def IsSpeedSocpFeasible (P : ProblemData) (vOver aBarTheta t_f : ℝ) (d N : ℕ)
    (p : Fin (N + 1) → ℝ) (κBar εBar : Fin (N - d + 1) → ℝ) : Prop :=
  0 < t_f ∧ 3 ≤ d ∧ d ≤ N ∧
  p ⟨0, by omega⟩ = 0 ∧
  p ⟨N, by omega⟩ = 1 ∧
  vOver * bsplineSpeedVcp d N t_f p 1 ⟨1, by omega⟩ = stateV P.x0 ∧
  vOver * bsplineSpeedVcp d N t_f p 1 ⟨N, by omega⟩ = stateV P.xf ∧
  SpeedBoundCvxCond P.vBar vOver d N t_f p ∧
  AccelBoundCvxCond P.aBar vOver aBarTheta d N t_f p κBar εBar

/-! ### 6. Definitional API Lemmas -/

theorem unitDir_def (ψ : ℝ) : unitDir ψ = !₂[Real.cos ψ, Real.sin ψ] := by rfl

theorem cross2D_def (a b : Pos) : cross2D a b = a 0 * b 1 - a 1 * b 0 := by rfl

theorem steeringAngle_def (L : ℝ) (x : State) (u : Input) :
    steeringAngle L x u = Real.arctan (L * inputPsidot u / stateV x) := by rfl

theorem pathSteeringAngle_def (L : ℝ) (θ' θ'' : Pos) :
    pathSteeringAngle L θ' θ'' = Real.arctan (L * cross2D θ' θ'' / ‖θ'‖ ^ 3) := by rfl

theorem rawFlatState_def (y yDot : Pos) :
    rawFlatState y yDot = mkState (y 0) (y 1) ‖yDot‖ (Real.arctan (yDot 1 / yDot 0)) := by rfl

theorem rawFlatInput_def (yDot yDDot : Pos) :
    rawFlatInput yDot yDDot =
      mkInput (inner ℝ yDot yDDot / ‖yDot‖) (cross2D yDot yDDot / ‖yDot‖ ^ 2) := by rfl

theorem rotatedHeading_def (φ : ℝ) (w : Pos) :
    rotatedHeading φ w = φ + Real.arctan
      ((-Real.sin φ * w 0 + Real.cos φ * w 1) / (Real.cos φ * w 0 + Real.sin φ * w 1)) := by rfl

theorem pathDeriv_def (θ : ℝ → Pos) : pathDeriv θ = derivWithin θ (Set.Icc 0 1) := by rfl

theorem pathDeriv2_def (θ : ℝ → Pos) :
    pathDeriv2 θ = iteratedDerivWithin 2 θ (Set.Icc 0 1) := by rfl

theorem speedDeriv_def (t_f : ℝ) (s : ℝ → ℝ) :
    speedDeriv t_f s = derivWithin s (Set.Icc 0 t_f) := by rfl

theorem speedDeriv2_def (t_f : ℝ) (s : ℝ → ℝ) :
    speedDeriv2 t_f s = iteratedDerivWithin 2 s (Set.Icc 0 t_f) := by rfl

theorem paramFlatOutput_def (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) :
    paramFlatOutput θ s t = θ (s t) := by rfl

theorem paramFlatOutputDot_def (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) :
    paramFlatOutputDot t_f θ s t = speedDeriv t_f s t • pathDeriv θ (s t) := by rfl

theorem paramFlatOutputDDot_def (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) :
    paramFlatOutputDDot t_f θ s t =
      speedDeriv2 t_f s t • pathDeriv θ (s t) + (speedDeriv t_f s t) ^ 2 • pathDeriv2 θ (s t) := by
  rfl

theorem tangentialAccel_def (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) :
    tangentialAccel t_f θ s t = speedDeriv2 t_f s t * ‖pathDeriv θ (s t)‖ := by rfl

theorem normalAccel_def (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) :
    normalAccel t_f θ s t =
      (speedDeriv t_f s t) ^ 2 * inner ℝ (pathDeriv θ (s t)) (pathDeriv2 θ (s t)) /
        ‖pathDeriv θ (s t)‖ := by rfl

theorem paramFlatState_def (φ t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) :
    paramFlatState φ t_f θ s t =
      mkState (θ (s t) 0) (θ (s t) 1) (speedDeriv t_f s t * ‖pathDeriv θ (s t)‖)
        (rotatedHeading φ (pathDeriv θ (s t))) := by rfl

theorem paramFlatInput_def (t_f : ℝ) (θ : ℝ → Pos) (s : ℝ → ℝ) (t : ℝ) :
    paramFlatInput t_f θ s t =
      mkInput (tangentialAccel t_f θ s t + normalAccel t_f θ s t)
        (speedDeriv t_f s t * cross2D (pathDeriv θ (s t)) (pathDeriv2 θ (s t)) /
          ‖pathDeriv θ (s t)‖ ^ 2) := by rfl

theorem lagrangeCost_def (x : State) (u : Input) :
    lagrangeCost x u = (inputVdot u) ^ 2 + (stateV x) ^ 2 * (inputPsidot u) ^ 2 := by rfl

theorem mem_socSet_iff {n : ℕ} (A : Pos →L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (c : Pos) (d : ℝ) (r : Pos) :
    r ∈ socSet A b c d ↔ memSOC (A r + b) (inner ℝ c r + d) := by rfl

theorem mem_steeringSafetySet_iff (L γBar : ℝ) (p : State × Input) :
    p ∈ steeringSafetySet L γBar ↔ |steeringAngle L p.1 p.2| ≤ γBar ∧ γBar < Real.pi / 2 := by rfl

theorem mem_drivableSafetySet_iff (D : Set Pos) (x : State) :
    x ∈ drivableSafetySet D ↔ statePos x ∈ D := by rfl

theorem mem_speedSafetySet_iff (vBar : ℝ) (x : State) :
    x ∈ speedSafetySet vBar ↔ 0 ≤ stateV x ∧ stateV x ≤ vBar := by rfl

theorem mem_accelSafetySet_iff (aBar : ℝ) (u : Input) :
    u ∈ accelSafetySet aBar ↔ |inputVdot u| ≤ aBar := by rfl

theorem bsplinePath_def (d N : ℕ) (Θ : Fin (N + 1) → Pos) :
    bsplinePath d N Θ = BSpline.clampedUniformCurve d N 0 1 Θ := by rfl

theorem bsplinePathVcp_def (d N : ℕ) (Θ : Fin (N + 1) → Pos) (r : ℕ) :
    bsplinePathVcp d N Θ r = BSpline.vcp (BSpline.clampedUniformKnot N d 0 1) d N Θ r := by rfl

theorem bsplineSpeed_def (d N : ℕ) (t_f : ℝ) (p : Fin (N + 1) → ℝ) :
    bsplineSpeed d N t_f p = BSpline.clampedUniformCurve d N 0 t_f p := by rfl

theorem bsplineSpeedVcp_def (d N : ℕ) (t_f : ℝ) (p : Fin (N + 1) → ℝ) (r : ℕ) :
    bsplineSpeedVcp d N t_f p r =
      BSpline.vcp (BSpline.clampedUniformKnot N d 0 t_f) d N p r := by rfl

theorem timeGridPoint_def (N_t : ℕ) (i : Fin (N_t + 1)) :
    timeGridPoint N_t i = (i.val : ℝ) / (N_t : ℝ) := by rfl

theorem timeSocpSegmentDuration_def (Δs bPrev bCurr : ℝ) :
    timeSocpSegmentDuration Δs bPrev bCurr = 2 * Δs / (Real.sqrt bCurr + Real.sqrt bPrev) := by rfl

theorem timeSocpTotalDuration_def (N_t : ℕ) (b : Fin (N_t + 1) → ℝ) :
    timeSocpTotalDuration N_t b =
      ∑ i : Fin N_t, timeSocpSegmentDuration (1 / (N_t : ℝ)) (b i.castSucc) (b i.succ) := by rfl

theorem mkPos_def (x y : ℝ) : mkPos x y = !₂[x, y] := by rfl

theorem mkState_def (x y v ψ : ℝ) : mkState x y v ψ = !₂[x, y, v, ψ] := by rfl

theorem stateV_def (x : State) : stateV x = x 2 := by rfl

theorem statePsi_def (x : State) : statePsi x = x 3 := by rfl

theorem statePos_def (x : State) : statePos x = !₂[x 0, x 1] := by rfl

theorem optObjective_def (ν t_f : ℝ) (Lcost : State → Input → ℝ) (x : ℝ → State)
    (u : ℝ → Input) :
    optObjective ν t_f Lcost x u = ν * t_f + ∫ t in (0 : ℝ)..t_f, Lcost (x t) (u t) := by rfl

theorem timeSocpLagrange_def (θ : ℝ → Pos) (s a b : ℝ) :
    timeSocpLagrange θ s a b = ‖a • pathDeriv θ s + b • pathDeriv2 θ s‖ ^ 2 := by rfl

end Papers.arxiv_2204_08980
