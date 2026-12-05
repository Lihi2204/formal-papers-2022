module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Andrea Iannelli, Roy S.
   Smith, "An explicit dual control approach for constrained reference tracking of uncertain
   linear systems", arXiv:2202.02351 (v1), https://arxiv.org/abs/2202.02351. Original paper
   copyright (c) 2022 Anilkumar Parsi, Andrea Iannelli, Roy S. Smith, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact

/-!
# Foundations for Explicit Dual Adaptive Reference Tracking MPC

This module formalizes under standard Lean axioms the uncertain linear system model, finite
horizon optimal control problem (FHOCP), set-membership parameter identification, regularized
Chebyshev center estimation, full-rank setpoint existence, affine feedback parameterization, and
homothetic base-polytope geometry from Sections I.A and II.A–II.C of Parsi, Iannelli, and Smith
(`arXiv:2202.02351v1`).

## Main declarations

- **System & FHOCP**: `UncertainLinearSystem`, `UncertainLinearSystem.stateMat`,
  `UncertainLinearSystem.inputMat`, `UncertainLinearSystem.step`, `UncertainLinearSystem.output`,
  `UncertainLinearSystem.paramSetOf`, `UncertainLinearSystem.paramSet`,
  `UncertainLinearSystem.disturbanceSet`, `UncertainLinearSystem.constraintSet`,
  `UncertainLinearSystem.IsWellPosedDomains`,
  `UncertainLinearSystem.ker_mulVecLin_H_θ_eq_bot_of_isCompact`,
  `UncertainLinearSystem.exists_left_mul_H_θ_of_isCompact`, `fhocpStageCost`,
  `UncertainLinearSystem.closedLoopTraj`, `UncertainLinearSystem.IsSetpointTrajectory`,
  `UncertainLinearSystem.fhocpHorizonCost`, `UncertainLinearSystem.IsFhocpFeasiblePolicy`,
  `UncertainLinearSystem.IsRobustFhocpFeasiblePolicy`.
- **Identification & Chebyshev QP**: `UncertainLinearSystem.regressorMat`,
  `UncertainLinearSystem.nominalResidual`, `UncertainLinearSystem.literalNominalResidual`,
  `UncertainLinearSystem.nonFalsifiedSet`, `UncertainLinearSystem.literalNonFalsifiedSet`,
  `UncertainLinearSystem.mem_nonFalsifiedSet_iff`, `UncertainLinearSystem.updateParamBound`,
  `chebyshevObjective`, `UncertainLinearSystem.IsChebyshevFeasible`,
  `UncertainLinearSystem.isChebyshevFeasible_iff_ball_subset`,
  `UncertainLinearSystem.exists_chebyshev_maximizer`,
  `UncertainLinearSystem.chebyshev_maximizer_unique`,
  `UncertainLinearSystem.exists_unique_chebyshev_maximizer`.
- **Setpoints, feedback & base polytope**: `UncertainLinearSystem.IsStageSetpoint`,
  `UncertainLinearSystem.IsTerminalSetpoint`, `UncertainLinearSystem.stackedSetpointMat`,
  `UncertainLinearSystem.terminalSetpointMat`, `UncertainLinearSystem.SatisfiesFullRankSetpoint`,
  `UncertainLinearSystem.exists_setpoint_sequence_of_satisfiesFullRankSetpoint`,
  `affineControlLaw`, `UncertainLinearSystem.closedLoopMat`,
  `UncertainLinearSystem.IsRobustlyStabilizing`, `TubePolytope`, `TubePolytope.halfspaceSet`,
  `TubePolytope.vertexHull`, `TubePolytope.IsValidPolytope`, `TubePolytope.homotheticSet`,
  `supportFBar`, `supportWBar`, `maxSupportFBar`, `maxSupportFBar_pos`.

## Source correspondence

- Section I.A (`eq:Dynamics`–`eq:FHOCP_minmax`, lines 105–165): `UncertainLinearSystem`,
  `stateMat`, `inputMat`, `step`, `output`, `paramSet`, `disturbanceSet`, `constraintSet`,
  `fhocpStageCost` (with output weight $Q \in \mathbb{R}^{n_y \times n_y}$ matching
  $y_t, r_t \in \mathbb{R}^{n_y}$ and Section V.B), `closedLoopTraj`, `IsSetpointTrajectory`,
  `fhocpHorizonCost`, `IsFhocpFeasiblePolicy`, `IsRobustFhocpFeasiblePolicy`.
- Section II.A (`eq:Theta_k_def`–`eq:ChebyshevMax`, lines 210–270): `paramSetOf`, `regressorMat`,
  `nominalResidual`, `nonFalsifiedSet`, `updateParamBound`, `chebyshevObjective`,
  `IsChebyshevFeasible`, and their attainment, inclusion, and uniqueness theorems.
- Section II.B (`eq:SetpointSubspace`–`As:Feedback`, lines 271–340): `IsStageSetpoint`,
  `IsTerminalSetpoint`, `stackedStateMat`, `stackedInputMat`, `stackedOutputMat`,
  `stackedSetpointMat`, `terminalSetpointMat`, `SatisfiesFullRankSetpoint`,
  `exists_setpoint_sequence_of_satisfiesFullRankSetpoint`, `affineControlLaw`, `closedLoopMat`,
  `IsRobustlyStabilizing`.
- Section II.C (`eq:StateTubeParameterization`–`eq:f_bar`, lines 348–371, and line 473):
  `TubePolytope`, `halfspaceSet`, `vertexHull`, `IsValidPolytope`, `homotheticSet`, `supportFBar`,
  `supportWBar`, `maxSupportFBar`, `maxSupportFBar_pos`.

## Formalization Notes

- In Section II.A (`eq:Dtdt`, `main.tex` line 229 of `arXiv:2202.02351v1`), the nominal residual
  for historical indices $i \in \mathbb{N}_{t-\tau}^{t-1}$ is written with current-step subscripts
  $d_{i+1} := A_0 x_t + B_0 u_t - x_{i+1}$ instead of $A_0 x_i + B_0 u_i - x_{i+1}$; both
  `nominalResidual` (`nonFalsifiedSet`) and `literalNominalResidual` (`literalNonFalsifiedSet`) are
  formalized, with a counterexample on `twoStateSystem` in `SimulationModels.lean`.
-/

@[expose] public section

open PaperLib
open scoped Matrix Kronecker

namespace Papers.arxiv_2202_02351

/-! ### 1. Uncertain linear system, polyhedral domains, and FHOCP (Section I.A) -/

/-- Discrete-time linear state-space system with affine structured parameter uncertainty in
$\mathbb{R}^p$, polyhedral parameter and disturbance bounds, and polyhedral state-input
constraints. -/
@[ext]
structure UncertainLinearSystem (n m p n_y n_θ n_w n_c : ℕ) where
  /-- Nominal state transition matrix $A_0 \in \mathbb{R}^{n \times n}$. -/
  A0 : Matrix (Fin n) (Fin n) ℝ
  /-- Parametric state basis matrices $A_1, \dots, A_p \in \mathbb{R}^{n \times n}$. -/
  A_param : Fin p → Matrix (Fin n) (Fin n) ℝ
  /-- Nominal input matrix $B_0 \in \mathbb{R}^{n \times m}$. -/
  B0 : Matrix (Fin n) (Fin m) ℝ
  /-- Parametric input basis matrices $B_1, \dots, B_p \in \mathbb{R}^{n \times m}$. -/
  B_param : Fin p → Matrix (Fin n) (Fin m) ℝ
  /-- Output readout matrix $C \in \mathbb{R}^{n_y \times n}$. -/
  C : Matrix (Fin n_y) (Fin n) ℝ
  /-- Parameter polyhedron normal matrix $H_\theta \in \mathbb{R}^{n_\theta \times p}$. -/
  H_θ : Matrix (Fin n_θ) (Fin p) ℝ
  /-- Initial parameter polyhedron right-hand side $h_\theta \in \mathbb{R}^{n_\theta}$. -/
  h_θ : Fin n_θ → ℝ
  /-- Disturbance polyhedron normal matrix $H_w \in \mathbb{R}^{n_w \times n}$. -/
  H_w : Matrix (Fin n_w) (Fin n) ℝ
  /-- Disturbance polyhedron right-hand side $h_w \in \mathbb{R}^{n_w}$. -/
  h_w : Fin n_w → ℝ
  /-- State constraint matrix $F \in \mathbb{R}^{n_c \times n}$. -/
  F : Matrix (Fin n_c) (Fin n) ℝ
  /-- Input constraint matrix $G \in \mathbb{R}^{n_c \times m}$. -/
  G : Matrix (Fin n_c) (Fin m) ℝ

section StandaloneFunctions
variable {n m p n_y : ℕ}

/-- Stage tracking cost $\|Q(y - r)\|_\infty + \|R(u - u^*)\|_\infty$ under the $\ell_\infty$
supremum norm on `Fin d → ℝ`. -/
def fhocpStageCost (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y r : Fin n_y → ℝ) (u u_star : Fin m → ℝ) : ℝ := ‖Q *ᵥ (y - r)‖ + ‖R *ᵥ (u - u_star)‖
lemma fhocpStageCost_def (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y r : Fin n_y → ℝ) (u u_star : Fin m → ℝ) :
    fhocpStageCost Q R y r u u_star = ‖Q *ᵥ (y - r)‖ + ‖R *ᵥ (u - u_star)‖ := rfl
@[simp, grind =] lemma fhocpStageCost_apply (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (y r : Fin n_y → ℝ) (u u_star : Fin m → ℝ) :
    fhocpStageCost Q R y r u u_star = ‖Q *ᵥ (y - r)‖ + ‖R *ᵥ (u - u_star)‖ := rfl

/-- `fhocpStageCost` is always nonnegative. -/
lemma fhocpStageCost_nonneg (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (y r : Fin n_y → ℝ) (u u_star : Fin m → ℝ) : 0 ≤ fhocpStageCost Q R y r u u_star :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Regularized Chebyshev center objective $r_c - \mu \|\theta_c - \theta_{\mathrm{prev}}\|_2^2$. -/
noncomputable def chebyshevObjective (μ : ℝ) (θ_prev : Fin p → ℝ) (r_c : ℝ) (θ_c : Fin p → ℝ) : ℝ :=
  r_c - μ * ‖WithLp.toLp 2 (θ_c - θ_prev)‖ ^ 2
lemma chebyshevObjective_def (μ : ℝ) (θ_prev : Fin p → ℝ) (r_c : ℝ) (θ_c : Fin p → ℝ) :
    chebyshevObjective μ θ_prev r_c θ_c = r_c - μ * ‖WithLp.toLp 2 (θ_c - θ_prev)‖ ^ 2 := rfl
@[simp, grind =] lemma chebyshevObjective_apply (μ : ℝ) (θ_prev : Fin p → ℝ) (r_c : ℝ)
    (θ_c : Fin p → ℝ) :
    chebyshevObjective μ θ_prev r_c θ_c = r_c - μ * ‖WithLp.toLp 2 (θ_c - θ_prev)‖ ^ 2 := rfl

/-- Affine tracking state-feedback control law $u(x) = K(x - \bar{x}) + v$. -/
def affineControlLaw (K : Matrix (Fin m) (Fin n) ℝ) (x_bar : Fin n → ℝ) (v : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ := K *ᵥ (x - x_bar) + v
lemma affineControlLaw_def (K : Matrix (Fin m) (Fin n) ℝ) (x_bar : Fin n → ℝ) (v : Fin m → ℝ) :
    affineControlLaw K x_bar v = fun x ↦ K *ᵥ (x - x_bar) + v := rfl
@[simp, grind =] lemma affineControlLaw_apply (K : Matrix (Fin m) (Fin n) ℝ) (x_bar : Fin n → ℝ)
    (v : Fin m → ℝ) (x : Fin n → ℝ) : affineControlLaw K x_bar v x = K *ᵥ (x - x_bar) + v := rfl

end StandaloneFunctions

namespace UncertainLinearSystem

variable {n m p n_y n_θ n_w n_c : ℕ} (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)

/-- Parameter-dependent state matrix $A(\theta) = A_0 + \sum_{i=1}^p \theta_i A_i$. -/
def stateMat (θ : Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ := sys.A0 + ∑ i : Fin p, θ i • sys.A_param i
lemma stateMat_def (θ : Fin p → ℝ) : sys.stateMat θ = sys.A0 + ∑ i : Fin p, θ i • sys.A_param i :=
  rfl
@[simp, grind =] lemma stateMat_apply (θ : Fin p → ℝ) (r c : Fin n) :
    sys.stateMat θ r c = sys.A0 r c + ∑ i : Fin p, θ i * sys.A_param i r c := by
  simp [stateMat, Matrix.sum_apply]
@[simp] lemma stateMat_zero : sys.stateMat 0 = sys.A0 := by simp [stateMat]

/-- Parameter-dependent input matrix $B(\theta) = B_0 + \sum_{i=1}^p \theta_i B_i$. -/
def inputMat (θ : Fin p → ℝ) : Matrix (Fin n) (Fin m) ℝ := sys.B0 + ∑ i : Fin p, θ i • sys.B_param i
lemma inputMat_def (θ : Fin p → ℝ) : sys.inputMat θ = sys.B0 + ∑ i : Fin p, θ i • sys.B_param i :=
  rfl
@[simp, grind =] lemma inputMat_apply (θ : Fin p → ℝ) (r : Fin n) (c : Fin m) :
    sys.inputMat θ r c = sys.B0 r c + ∑ i : Fin p, θ i * sys.B_param i r c := by
  simp [inputMat, Matrix.sum_apply]
@[simp] lemma inputMat_zero : sys.inputMat 0 = sys.B0 := by simp [inputMat]

/-- One-step uncertain linear state transition $A(\theta)x + B(\theta)u + w$. -/
def step (θ : Fin p → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  sys.stateMat θ *ᵥ x + sys.inputMat θ *ᵥ u + w
lemma step_def (θ : Fin p → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin n → ℝ) :
    sys.step θ x u w = sys.stateMat θ *ᵥ x + sys.inputMat θ *ᵥ u + w := rfl
@[simp, grind =] lemma step_apply (θ : Fin p → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin n → ℝ)
    (i : Fin n) : sys.step θ x u w i = (sys.stateMat θ *ᵥ x) i + (sys.inputMat θ *ᵥ u) i + w i :=
  rfl

/-- Output readout $y = C x$. -/
def output (x : Fin n → ℝ) : Fin n_y → ℝ := sys.C *ᵥ x
lemma output_def (x : Fin n → ℝ) : sys.output x = sys.C *ᵥ x := rfl
@[simp, grind =] lemma output_apply (x : Fin n → ℝ) (i : Fin n_y) :
    sys.output x i = (sys.C *ᵥ x) i := rfl

/-- Parameter polyhedron $\{\theta \in \mathbb{R}^p \mid H_\theta \theta \le h\}$ for bound $h$. -/
def paramSetOf (h : Fin n_θ → ℝ) : Set (Fin p → ℝ) := Matrix.matrixPolyhedron sys.H_θ h
lemma paramSetOf_def (h : Fin n_θ → ℝ) : sys.paramSetOf h = Matrix.matrixPolyhedron sys.H_θ h := rfl
@[simp, grind =] lemma mem_paramSetOf_iff {h : Fin n_θ → ℝ} {θ : Fin p → ℝ} :
    θ ∈ sys.paramSetOf h ↔ sys.H_θ *ᵥ θ ≤ h := Iff.rfl

/-- Initial parameter polyhedron $\Theta = \{\theta \mid H_\theta \theta \le h_\theta\}$. -/
def paramSet : Set (Fin p → ℝ) := sys.paramSetOf sys.h_θ
lemma paramSet_def : sys.paramSet = sys.paramSetOf sys.h_θ := rfl
@[simp, grind =] lemma mem_paramSet_iff {θ : Fin p → ℝ} :
    θ ∈ sys.paramSet ↔ sys.H_θ *ᵥ θ ≤ sys.h_θ := Iff.rfl

/-- Disturbance polyhedron $\mathbb{W} = \{w \in \mathbb{R}^n \mid H_w w \le h_w\}$. -/
def disturbanceSet : Set (Fin n → ℝ) := Matrix.matrixPolyhedron sys.H_w sys.h_w
lemma disturbanceSet_def : sys.disturbanceSet = Matrix.matrixPolyhedron sys.H_w sys.h_w := rfl
@[simp, grind =] lemma mem_disturbanceSet_iff {w : Fin n → ℝ} :
    w ∈ sys.disturbanceSet ↔ sys.H_w *ᵥ w ≤ sys.h_w := Iff.rfl

/-- Joint state-input polyhedral constraint set $\mathbb{Z} = \{(x, u) \mid F x + G u \le 1\}$. -/
def constraintSet : Set ((Fin n → ℝ) × (Fin m → ℝ)) := {xu | sys.F *ᵥ xu.1 + sys.G *ᵥ xu.2 ≤ 1}
lemma constraintSet_def : sys.constraintSet = {xu | sys.F *ᵥ xu.1 + sys.G *ᵥ xu.2 ≤ 1} := rfl
@[simp, grind =] lemma mem_constraintSet_iff {xu : (Fin n → ℝ) × (Fin m → ℝ)} :
    xu ∈ sys.constraintSet ↔ sys.F *ᵥ xu.1 + sys.G *ᵥ xu.2 ≤ 1 := Iff.rfl

/-- Standing domain well-posedness conditions: $\Theta$ is nonempty and compact, $\mathbb{W}$
contains $0$ and is compact, and $\mathbb{Z}$ is compact. -/
def IsWellPosedDomains : Prop :=
  sys.paramSet.Nonempty ∧ IsCompact sys.paramSet ∧
    (0 : Fin n → ℝ) ∈ sys.disturbanceSet ∧ IsCompact sys.disturbanceSet ∧
    IsCompact sys.constraintSet
lemma isWellPosedDomains_def :
    sys.IsWellPosedDomains = (sys.paramSet.Nonempty ∧ IsCompact sys.paramSet ∧
      (0 : Fin n → ℝ) ∈ sys.disturbanceSet ∧ IsCompact sys.disturbanceSet ∧
      IsCompact sys.constraintSet) := rfl
@[simp, grind =] lemma isWellPosedDomains_iff :
    sys.IsWellPosedDomains ↔ sys.paramSet.Nonempty ∧ IsCompact sys.paramSet ∧
      (0 : Fin n → ℝ) ∈ sys.disturbanceSet ∧ IsCompact sys.disturbanceSet ∧
      IsCompact sys.constraintSet := Iff.rfl

/-- The origin pair `(0, 0)` belongs unconditionally to `sys.constraintSet`. -/
theorem zero_mem_constraintSet : ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) ∈ sys.constraintSet :=
  fun _ ↦ by simp

/-- `sys.constraintSet` is always nonempty. -/
theorem constraintSet_nonempty : sys.constraintSet.Nonempty := ⟨(0, 0), sys.zero_mem_constraintSet⟩

/-- Every parameter polyhedron `sys.paramSetOf h` is closed. -/
theorem isClosed_paramSetOf (h : Fin n_θ → ℝ) : IsClosed (sys.paramSetOf h) :=
  Matrix.isClosed_matrixPolyhedron sys.H_θ h

/-- Every parameter polyhedron `sys.paramSetOf h` is convex. -/
theorem convex_paramSetOf (h : Fin n_θ → ℝ) : Convex ℝ (sys.paramSetOf h) :=
  Matrix.convex_matrixPolyhedron sys.H_θ h

/-- `sys.paramSet` is closed. -/
theorem isClosed_paramSet : IsClosed sys.paramSet := sys.isClosed_paramSetOf sys.h_θ

/-- `sys.paramSet` is convex. -/
theorem convex_paramSet : Convex ℝ sys.paramSet := sys.convex_paramSetOf sys.h_θ

/-- `sys.disturbanceSet` is closed. -/
theorem isClosed_disturbanceSet : IsClosed sys.disturbanceSet :=
  Matrix.isClosed_matrixPolyhedron sys.H_w sys.h_w

/-- `sys.disturbanceSet` is convex. -/
theorem convex_disturbanceSet : Convex ℝ sys.disturbanceSet :=
  Matrix.convex_matrixPolyhedron sys.H_w sys.h_w

/-- `sys.constraintSet` is closed. -/
theorem isClosed_constraintSet : IsClosed sys.constraintSet := by
  have heq : sys.constraintSet =
      ⋂ i : Fin n_c, {xu : (Fin n → ℝ) × (Fin m → ℝ) | (sys.F *ᵥ xu.1 + sys.G *ᵥ xu.2) i ≤ 1} := by
    ext xu; simp [Pi.le_def]
  rw [heq]; refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  change Continuous fun xu : (Fin n → ℝ) × (Fin m → ℝ) ↦
    (∑ j : Fin n, sys.F i j * xu.1 j) + ∑ k : Fin m, sys.G i k * xu.2 k
  fun_prop

/-- `sys.constraintSet` is convex. -/
theorem convex_constraintSet : Convex ℝ sys.constraintSet := by
  intro xu₁ h₁ xu₂ h₂ a b ha hb hab i
  have hi₁ : (sys.F *ᵥ xu₁.1 + sys.G *ᵥ xu₁.2) i ≤ 1 := h₁ i
  have hi₂ : (sys.F *ᵥ xu₂.1 + sys.G *ᵥ xu₂.2) i ≤ 1 := h₂ i
  have hlin : (sys.F *ᵥ (a • xu₁.1 + b • xu₂.1) + sys.G *ᵥ (a • xu₁.2 + b • xu₂.2)) i =
      a * (sys.F *ᵥ xu₁.1 + sys.G *ᵥ xu₁.2) i + b * (sys.F *ᵥ xu₂.1 + sys.G *ᵥ xu₂.2) i := by
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
  change (sys.F *ᵥ (a • xu₁.1 + b • xu₂.1) + sys.G *ᵥ (a • xu₁.2 + b • xu₂.2)) i ≤ 1
  rw [hlin]; nlinarith

/-- Monotonicity of `sys.paramSetOf` in the right-hand side bound. -/
theorem paramSetOf_mono {h₁ h₂ : Fin n_θ → ℝ} (hle : h₁ ≤ h₂) :
    sys.paramSetOf h₁ ⊆ sys.paramSetOf h₂ := fun _ hθ ↦ le_trans hθ hle

/-- Any parameter polyhedron `sys.paramSetOf h` with `h ≤ sys.h_θ` is compact whenever
`sys.paramSet` is compact. -/
theorem isCompact_paramSetOf_of_le {h : Fin n_θ → ℝ} (hle : h ≤ sys.h_θ)
    (hcomp : IsCompact sys.paramSet) : IsCompact (sys.paramSetOf h) :=
  hcomp.of_isClosed_subset (sys.isClosed_paramSetOf h) (sys.paramSetOf_mono hle)

/-- If `sys.paramSetOf h` is nonempty and compact, then `sys.H_θ` has trivial kernel. -/
theorem ker_mulVecLin_H_θ_eq_bot_of_paramSetOf_isCompact {h : Fin n_θ → ℝ}
    (hne : (sys.paramSetOf h).Nonempty) (hcomp : IsCompact (sys.paramSetOf h)) :
    LinearMap.ker sys.H_θ.mulVecLin = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  have hv0 : sys.H_θ *ᵥ v = 0 := hv
  obtain ⟨θ₀, hθ₀⟩ := hne
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  have hmem : ∀ t : ℝ, θ₀ + t • v ∈ sys.paramSetOf h := fun t ↦ by
    rw [mem_paramSetOf_iff, Matrix.mulVec_add, Matrix.mulVec_smul, hv0, smul_zero, add_zero]
    exact hθ₀
  ext j; simp only [Pi.zero_apply]; by_contra hvj
  let t : ℝ := (|C| + |θ₀ j| + 1) / v j
  have hcoord : (θ₀ + t • v) j ≤ C :=
    (le_abs_self _).trans ((norm_le_pi_norm (θ₀ + t • v) j).trans (hC _ (hmem t)))
  have htv : (θ₀ + t • v) j = θ₀ j + (|C| + |θ₀ j| + 1) := by simp [t, div_mul_cancel₀ _ hvj]
  linarith [le_abs_self C, neg_abs_le (θ₀ j)]

/-- If `sys.paramSet` is nonempty and compact, then `LinearMap.ker sys.H_θ.mulVecLin = ⊥`. -/
theorem ker_mulVecLin_H_θ_eq_bot_of_isCompact (hne : sys.paramSet.Nonempty)
    (hcomp : IsCompact sys.paramSet) : LinearMap.ker sys.H_θ.mulVecLin = ⊥ :=
  sys.ker_mulVecLin_H_θ_eq_bot_of_paramSetOf_isCompact hne hcomp

/-- When `LinearMap.ker sys.H_θ.mulVecLin = ⊥`, every matrix `M : Matrix (Fin r) (Fin p) ℝ`
factors through `sys.H_θ` as `Λ * sys.H_θ = M`. -/
theorem exists_left_mul_H_θ_of_ker_eq_bot (hker : LinearMap.ker sys.H_θ.mulVecLin = ⊥)
    (r : ℕ) (M : Matrix (Fin r) (Fin p) ℝ) : ∃ Λ : Matrix (Fin r) (Fin n_θ) ℝ, Λ * sys.H_θ = M := by
  have hnull := LinearMap.finrank_range_add_finrank_ker sys.H_θ.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hnull
  have hrankT : Module.finrank ℝ (LinearMap.range sys.H_θᵀ.mulVecLin) =
      Module.finrank ℝ (Fin p → ℝ) := by
    change sys.H_θᵀ.rank = Module.finrank ℝ (Fin p → ℝ)
    rw [Matrix.rank_transpose, Matrix.rank, hnull, Module.finrank_pi, Fintype.card_fin]
  have htop : LinearMap.range sys.H_θᵀ.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hrankT
  have hrow : ∀ i : Fin r, ∃ v : Fin n_θ → ℝ, sys.H_θᵀ *ᵥ v = M i := fun _ ↦
    LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
  choose Λ_row hΛ_row using hrow
  refine ⟨Matrix.of Λ_row, ?_⟩; ext i j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using
    congrFun (hΛ_row i) j

/-- If `sys.paramSet` is nonempty and compact, every `M : Matrix (Fin r) (Fin p) ℝ` admits a left
multiplier `Λ : Matrix (Fin r) (Fin n_θ) ℝ` satisfying `Λ * sys.H_θ = M`. -/
theorem exists_left_mul_H_θ_of_isCompact (hne : sys.paramSet.Nonempty)
    (hcomp : IsCompact sys.paramSet) (r : ℕ) (M : Matrix (Fin r) (Fin p) ℝ) :
    ∃ Λ : Matrix (Fin r) (Fin n_θ) ℝ, Λ * sys.H_θ = M :=
  sys.exists_left_mul_H_θ_of_ker_eq_bot (sys.ker_mulVecLin_H_θ_eq_bot_of_isCompact hne hcomp) r M

/-- Closed-loop state trajectory rolled out from `x₀` under parameter `θ`, policy `π`, and
disturbance sequence `w`. -/
def closedLoopTraj (θ : Fin p → ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (w : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ :=
  Dynamics.stateRollout (fun t x wt ↦ sys.step θ x (π t x) wt) x₀ w
lemma closedLoopTraj_def (θ : Fin p → ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (w : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) : sys.closedLoopTraj θ π w x₀ =
      Dynamics.stateRollout (fun t x wt ↦ sys.step θ x (π t x) wt) x₀ w := rfl
@[simp, grind =] lemma closedLoopTraj_zero (θ : Fin p → ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (w : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) : sys.closedLoopTraj θ π w x₀ 0 = x₀ := rfl
@[simp, grind =] lemma closedLoopTraj_succ (θ : Fin p → ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ))
    (w : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) (t : ℕ) :
    sys.closedLoopTraj θ π w x₀ (t + 1) =
      sys.step θ (sys.closedLoopTraj θ π w x₀ t)
        (π t (sys.closedLoopTraj θ π w x₀ t)) (w t) := rfl

/-- Strict causality of `closedLoopTraj` in the feedback policy and disturbance sequences. -/
theorem closedLoopTraj_congr {θ : Fin p → ℝ}
    {π₁ π₂ : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} {w₁ w₂ : ℕ → Fin n → ℝ} {x₀ : Fin n → ℝ} {k : ℕ}
    (hπ : ∀ t < k, π₁ t = π₂ t) (hw : ∀ t < k, w₁ t = w₂ t) :
    sys.closedLoopTraj θ π₁ w₁ x₀ k = sys.closedLoopTraj θ π₂ w₂ x₀ k :=
  Dynamics.stateRollout_congr (fun t ht ↦ funext₂ fun x wt ↦ by rw [hπ t ht]) hw

/-- Disturbance-free state-input setpoint trajectory `(x_star, u_star)` tracking reference `r`
from `x₀` over `0 ≤ t ≤ T` at parameter `θ`. -/
def IsSetpointTrajectory (θ : Fin p → ℝ) (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n_y → ℝ)
    (x_star : ℕ → Fin n → ℝ) (u_star : ℕ → Fin m → ℝ) : Prop :=
  x_star 0 = x₀ ∧ ∀ t ≤ T,
    sys.stateMat θ *ᵥ x_star t + sys.inputMat θ *ᵥ u_star t = x_star (t + 1) ∧
      sys.output (x_star t) = r t
lemma isSetpointTrajectory_def (θ : Fin p → ℝ) (T : ℕ) (x₀ : Fin n → ℝ) (r : ℕ → Fin n_y → ℝ)
    (x_star : ℕ → Fin n → ℝ) (u_star : ℕ → Fin m → ℝ) :
    sys.IsSetpointTrajectory θ T x₀ r x_star u_star = (x_star 0 = x₀ ∧ ∀ t ≤ T,
      sys.stateMat θ *ᵥ x_star t + sys.inputMat θ *ᵥ u_star t = x_star (t + 1) ∧
        sys.output (x_star t) = r t) := rfl
@[simp, grind =] lemma isSetpointTrajectory_iff {θ : Fin p → ℝ} {T : ℕ} {x₀ : Fin n → ℝ}
    {r : ℕ → Fin n_y → ℝ} {x_star : ℕ → Fin n → ℝ} {u_star : ℕ → Fin m → ℝ} :
    sys.IsSetpointTrajectory θ T x₀ r x_star u_star ↔ x_star 0 = x₀ ∧ ∀ t ≤ T,
      sys.stateMat θ *ᵥ x_star t + sys.inputMat θ *ᵥ u_star t = x_star (t + 1) ∧
        sys.output (x_star t) = r t := Iff.rfl

/-- Finite-horizon cumulative tracking cost over `t = 0, ..., T` along `closedLoopTraj`. -/
def fhocpHorizonCost (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (θ : Fin p → ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (w : ℕ → Fin n → ℝ)
    (x₀ : Fin n → ℝ) (r : ℕ → Fin n_y → ℝ) (u_star : ℕ → Fin m → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1),
    fhocpStageCost Q R (sys.output (sys.closedLoopTraj θ π w x₀ t)) (r t)
      (π t (sys.closedLoopTraj θ π w x₀ t)) (u_star t)
lemma fhocpHorizonCost_def (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (θ : Fin p → ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (w : ℕ → Fin n → ℝ)
    (x₀ : Fin n → ℝ) (r : ℕ → Fin n_y → ℝ) (u_star : ℕ → Fin m → ℝ) :
    sys.fhocpHorizonCost Q R T θ π w x₀ r u_star = ∑ t ∈ Finset.range (T + 1),
      fhocpStageCost Q R (sys.output (sys.closedLoopTraj θ π w x₀ t)) (r t)
        (π t (sys.closedLoopTraj θ π w x₀ t)) (u_star t) := rfl
@[simp, grind =] lemma fhocpHorizonCost_apply (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (T : ℕ) (θ : Fin p → ℝ)
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (w : ℕ → Fin n → ℝ)
    (x₀ : Fin n → ℝ) (r : ℕ → Fin n_y → ℝ) (u_star : ℕ → Fin m → ℝ) :
    sys.fhocpHorizonCost Q R T θ π w x₀ r u_star = ∑ t ∈ Finset.range (T + 1),
      fhocpStageCost Q R (sys.output (sys.closedLoopTraj θ π w x₀ t)) (r t)
        (π t (sys.closedLoopTraj θ π w x₀ t)) (u_star t) := rfl

/-- `fhocpHorizonCost` is always nonnegative. -/
lemma fhocpHorizonCost_nonneg (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (T : ℕ) (θ : Fin p → ℝ) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (w : ℕ → Fin n → ℝ)
    (x₀ : Fin n → ℝ) (r : ℕ → Fin n_y → ℝ) (u_star : ℕ → Fin m → ℝ) :
    0 ≤ sys.fhocpHorizonCost Q R T θ π w x₀ r u_star :=
  Finset.sum_nonneg fun _ _ ↦ fhocpStageCost_nonneg Q R _ _ _ _

/-- Feasibility of a control policy `π` for the FHOCP at parameter `θ_star` over horizon `T`. -/
def IsFhocpFeasiblePolicy (θ_star : Fin p → ℝ) (T : ℕ) (x₀ : Fin n → ℝ)
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ sys.disturbanceSet) →
    ∀ t ≤ T, (sys.closedLoopTraj θ_star π w x₀ t,
      π t (sys.closedLoopTraj θ_star π w x₀ t)) ∈ sys.constraintSet
lemma isFhocpFeasiblePolicy_def (θ_star : Fin p → ℝ) (T : ℕ) (x₀ : Fin n → ℝ)
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) :
    sys.IsFhocpFeasiblePolicy θ_star T x₀ π =
      (∀ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ sys.disturbanceSet) →
        ∀ t ≤ T, (sys.closedLoopTraj θ_star π w x₀ t,
          π t (sys.closedLoopTraj θ_star π w x₀ t)) ∈ sys.constraintSet) := rfl
@[simp, grind =] lemma isFhocpFeasiblePolicy_iff {θ_star : Fin p → ℝ} {T : ℕ} {x₀ : Fin n → ℝ}
    {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} :
    sys.IsFhocpFeasiblePolicy θ_star T x₀ π ↔
      ∀ w : ℕ → Fin n → ℝ, (∀ t ≤ T, w t ∈ sys.disturbanceSet) →
        ∀ t ≤ T, (sys.closedLoopTraj θ_star π w x₀ t,
          π t (sys.closedLoopTraj θ_star π w x₀ t)) ∈ sys.constraintSet := Iff.rfl

/-- Robust FHOCP feasibility of `π` across all `θ ∈ sys.paramSet` and `w_t ∈ sys.disturbanceSet`. -/
def IsRobustFhocpFeasiblePolicy (T : ℕ) (x₀ : Fin n → ℝ)
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ θ ∈ sys.paramSet, sys.IsFhocpFeasiblePolicy θ T x₀ π
lemma isRobustFhocpFeasiblePolicy_def (T : ℕ) (x₀ : Fin n → ℝ)
    (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) : sys.IsRobustFhocpFeasiblePolicy T x₀ π =
      ∀ θ ∈ sys.paramSet, sys.IsFhocpFeasiblePolicy θ T x₀ π := rfl
@[simp, grind =] lemma isRobustFhocpFeasiblePolicy_iff {T : ℕ} {x₀ : Fin n → ℝ}
    {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} : sys.IsRobustFhocpFeasiblePolicy T x₀ π ↔
      ∀ θ ∈ sys.paramSet, sys.IsFhocpFeasiblePolicy θ T x₀ π := Iff.rfl

/-- Robust FHOCP feasibility over `sys.paramSet` implies FHOCP feasibility at any
`θ_star ∈ sys.paramSet`. -/
theorem IsRobustFhocpFeasiblePolicy.isFhocpFeasiblePolicy {sys :
    UncertainLinearSystem n m p n_y n_θ n_w n_c} {T : ℕ} {x₀ : Fin n → ℝ}
    {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} (hrob : sys.IsRobustFhocpFeasiblePolicy T x₀ π)
    {θ_star : Fin p → ℝ} (hθ : θ_star ∈ sys.paramSet) :
    sys.IsFhocpFeasiblePolicy θ_star T x₀ π := hrob θ_star hθ

/-- Any worst-case FHOCP cost bound over `θ ∈ sys.paramSet` and `w_t ∈ sys.disturbanceSet`
upper-bounds the realized horizon cost at `θ_star ∈ sys.paramSet`. -/
theorem fhocpHorizonCost_le_of_robust_bound {Q : Matrix (Fin n_y) (Fin n_y) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {r : ℕ → Fin n_y → ℝ} {u_star : ℕ → Fin m → ℝ} {J : ℝ}
    (hJ : ∀ θ ∈ sys.paramSet, ∀ w' : ℕ → Fin n → ℝ, (∀ t ≤ T, w' t ∈ sys.disturbanceSet) →
      sys.fhocpHorizonCost Q R T θ π w' x₀ r u_star ≤ J)
    {θ_star : Fin p → ℝ} (hθ : θ_star ∈ sys.paramSet)
    {w : ℕ → Fin n → ℝ} (hw : ∀ t ≤ T, w t ∈ sys.disturbanceSet) :
    sys.fhocpHorizonCost Q R T θ_star π w x₀ r u_star ≤ J := hJ θ_star hθ w hw

/-- Triangle-inequality bound relating the realized horizon cost with respect to `u_star` to a
robust worst-case cost bound computed with nominal input setpoints `u_bar`. -/
theorem fhocpHorizonCost_le_of_nominal_setpoint_bound {Q : Matrix (Fin n_y) (Fin n_y) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {T : ℕ} {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
    {x₀ : Fin n → ℝ} {r : ℕ → Fin n_y → ℝ} {u_bar u_star : ℕ → Fin m → ℝ} {J : ℝ}
    (hJ : ∀ θ ∈ sys.paramSet, ∀ w' : ℕ → Fin n → ℝ, (∀ t ≤ T, w' t ∈ sys.disturbanceSet) →
      sys.fhocpHorizonCost Q R T θ π w' x₀ r u_bar ≤ J)
    {θ_star : Fin p → ℝ} (hθ : θ_star ∈ sys.paramSet)
    {w : ℕ → Fin n → ℝ} (hw : ∀ t ≤ T, w t ∈ sys.disturbanceSet) :
    sys.fhocpHorizonCost Q R T θ_star π w x₀ r u_star ≤
      J + ∑ t ∈ Finset.range (T + 1), ‖R *ᵥ (u_bar t - u_star t)‖ := by
  have hbase := sys.fhocpHorizonCost_le_of_robust_bound hJ hθ hw
  have hdiff : sys.fhocpHorizonCost Q R T θ_star π w x₀ r u_star ≤
      sys.fhocpHorizonCost Q R T θ_star π w x₀ r u_bar +
        ∑ t ∈ Finset.range (T + 1), ‖R *ᵥ (u_bar t - u_star t)‖ := by
    rw [fhocpHorizonCost_def, fhocpHorizonCost_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_; simp only [fhocpStageCost_apply]
    have hsplit : R *ᵥ (π t (sys.closedLoopTraj θ_star π w x₀ t) - u_star t) =
        R *ᵥ (π t (sys.closedLoopTraj θ_star π w x₀ t) - u_bar t) +
          R *ᵥ (u_bar t - u_star t) := by rw [← Matrix.mulVec_add]; congr 1; abel
    have hnorm := norm_add_le
      (R *ᵥ (π t (sys.closedLoopTraj θ_star π w x₀ t) - u_bar t)) (R *ᵥ (u_bar t - u_star t))
    rw [← hsplit] at hnorm; linarith
  linarith

/-! ### 2. Set-membership parameter identification and Chebyshev center QP (Section II.A) -/

/-- Parametric regressor matrix $D(x, u) = [A_1 x + B_1 u, \dots, A_p x + B_p u]$. -/
def regressorMat (x : Fin n → ℝ) (u : Fin m → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun row i ↦ (sys.A_param i *ᵥ x + sys.B_param i *ᵥ u) row
lemma regressorMat_def (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.regressorMat x u = Matrix.of fun row i ↦ (sys.A_param i *ᵥ x + sys.B_param i *ᵥ u) row :=
  rfl
@[simp, grind =] lemma regressorMat_apply (x : Fin n → ℝ) (u : Fin m → ℝ) (row : Fin n)
    (i : Fin p) : sys.regressorMat x u row i =
      (sys.A_param i *ᵥ x) row + (sys.B_param i *ᵥ u) row := rfl

private lemma param_sum_mulVec_apply {d : ℕ} (M₀ : Matrix (Fin n) (Fin d) ℝ)
    (M_p : Fin p → Matrix (Fin n) (Fin d) ℝ) (θ : Fin p → ℝ) (v : Fin d → ℝ) (row : Fin n) :
    ((M₀ + ∑ i : Fin p, θ i • M_p i) *ᵥ v) row =
      (M₀ *ᵥ v) row + ∑ i : Fin p, θ i * (M_p i *ᵥ v) row := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Bilinear decomposition identity $A_0 x + B_0 u + D(x, u)\theta = A(\theta)x + B(\theta)u$. -/
theorem nominal_add_regressorMat_mulVec (x : Fin n → ℝ) (u : Fin m → ℝ) (θ : Fin p → ℝ) :
    sys.A0 *ᵥ x + sys.B0 *ᵥ u + sys.regressorMat x u *ᵥ θ =
      sys.stateMat θ *ᵥ x + sys.inputMat θ *ᵥ u := by
  ext row
  have hD : (sys.regressorMat x u *ᵥ θ) row =
      ∑ i : Fin p, θ i * (sys.A_param i *ᵥ x) row +
        ∑ i : Fin p, θ i * (sys.B_param i *ᵥ u) row := by
    change ∑ i : Fin p, ((sys.A_param i *ᵥ x) row + (sys.B_param i *ᵥ u) row) * θ i = _
    simp_rw [add_mul, Finset.sum_add_distrib, mul_comm]
  simp only [Pi.add_apply, stateMat_def, inputMat_def, param_sum_mulVec_apply, hD]; ring

/-- Difference form $D(x, u)\theta = A(\theta)x + B(\theta)u - (A_0 x + B_0 u)$. -/
theorem regressorMat_mulVec_eq_sub (x : Fin n → ℝ) (u : Fin m → ℝ) (θ : Fin p → ℝ) :
    sys.regressorMat x u *ᵥ θ =
      sys.stateMat θ *ᵥ x + sys.inputMat θ *ᵥ u - (sys.A0 *ᵥ x + sys.B0 *ᵥ u) := by
  rw [← sys.nominal_add_regressorMat_mulVec x u θ, add_sub_cancel_left]

/-- Nominal transition residual $d_{i+1} = A_0 x_i + B_0 u_i - x_{i+1}$. -/
def nominalResidual (x_prev : Fin n → ℝ) (u_prev : Fin m → ℝ) (x_next : Fin n → ℝ) :
    Fin n → ℝ := sys.A0 *ᵥ x_prev + sys.B0 *ᵥ u_prev - x_next
lemma nominalResidual_def (x_prev : Fin n → ℝ) (u_prev : Fin m → ℝ) (x_next : Fin n → ℝ) :
    sys.nominalResidual x_prev u_prev x_next = sys.A0 *ᵥ x_prev + sys.B0 *ᵥ u_prev - x_next := rfl
@[simp, grind =] lemma nominalResidual_apply (x_prev : Fin n → ℝ) (u_prev : Fin m → ℝ)
    (x_next : Fin n → ℝ) (row : Fin n) :
    sys.nominalResidual x_prev u_prev x_next row =
      (sys.A0 *ᵥ x_prev) row + (sys.B0 *ᵥ u_prev) row - x_next row := rfl

/-- Literal current-time residual $A_0 x_t + B_0 u_t - x_{i+1}$ evaluating at `t` instead of `i`. -/
def literalNominalResidual (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (t i : ℕ) :
    Fin n → ℝ := sys.A0 *ᵥ x_hist t + sys.B0 *ᵥ u_hist t - x_hist (i + 1)
lemma literalNominalResidual_def (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (t i : ℕ) :
    sys.literalNominalResidual x_hist u_hist t i =
      sys.A0 *ᵥ x_hist t + sys.B0 *ᵥ u_hist t - x_hist (i + 1) := rfl
@[simp, grind =] lemma literalNominalResidual_apply (x_hist : ℕ → Fin n → ℝ)
    (u_hist : ℕ → Fin m → ℝ) (t i : ℕ) (row : Fin n) :
    sys.literalNominalResidual x_hist u_hist t i row =
      (sys.A0 *ᵥ x_hist t) row + (sys.B0 *ᵥ u_hist t) row - x_hist (i + 1) row := rfl

/-- Non-falsified parameter polyhedron $\Delta_t$ over historical window `Finset.Ico (t - τ) t`. -/
def nonFalsifiedSet (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (τ t : ℕ) :
    Set (Fin p → ℝ) :=
  {θ | ∀ i ∈ Finset.Ico (t - τ) t,
    -(sys.H_w * sys.regressorMat (x_hist i) (u_hist i)) *ᵥ θ ≤
      sys.h_w + sys.H_w *ᵥ sys.nominalResidual (x_hist i) (u_hist i) (x_hist (i + 1))}
lemma nonFalsifiedSet_def (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (τ t : ℕ) :
    sys.nonFalsifiedSet x_hist u_hist τ t = {θ | ∀ i ∈ Finset.Ico (t - τ) t,
      -(sys.H_w * sys.regressorMat (x_hist i) (u_hist i)) *ᵥ θ ≤
        sys.h_w + sys.H_w *ᵥ sys.nominalResidual (x_hist i) (u_hist i) (x_hist (i + 1))} := rfl

/-- Literal unindexed-residual counterpart of `nonFalsifiedSet` using `literalNominalResidual`. -/
def literalNonFalsifiedSet (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (τ t : ℕ) :
    Set (Fin p → ℝ) :=
  {θ | ∀ i ∈ Finset.Ico (t - τ) t,
    -(sys.H_w * sys.regressorMat (x_hist i) (u_hist i)) *ᵥ θ ≤
      sys.h_w + sys.H_w *ᵥ sys.literalNominalResidual x_hist u_hist t i}
lemma literalNonFalsifiedSet_def (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (τ t : ℕ) :
    sys.literalNonFalsifiedSet x_hist u_hist τ t = {θ | ∀ i ∈ Finset.Ico (t - τ) t,
      -(sys.H_w * sys.regressorMat (x_hist i) (u_hist i)) *ᵥ θ ≤
        sys.h_w + sys.H_w *ᵥ sys.literalNominalResidual x_hist u_hist t i} := rfl
@[simp, grind =] lemma mem_literalNonFalsifiedSet_iff {x_hist : ℕ → Fin n → ℝ}
    {u_hist : ℕ → Fin m → ℝ} {τ t : ℕ} {θ : Fin p → ℝ} :
    θ ∈ sys.literalNonFalsifiedSet x_hist u_hist τ t ↔ ∀ i ∈ Finset.Ico (t - τ) t,
      -(sys.H_w * sys.regressorMat (x_hist i) (u_hist i)) *ᵥ θ ≤
        sys.h_w + sys.H_w *ᵥ sys.literalNominalResidual x_hist u_hist t i := Iff.rfl

/-- Disturbance-consistency characterization of `nonFalsifiedSet`. -/
@[simp, grind =] theorem mem_nonFalsifiedSet_iff {x_hist : ℕ → Fin n → ℝ} {u_hist : ℕ → Fin m → ℝ}
    {τ t : ℕ} {θ : Fin p → ℝ} :
    θ ∈ sys.nonFalsifiedSet x_hist u_hist τ t ↔ ∀ i ∈ Finset.Ico (t - τ) t,
      x_hist (i + 1) - sys.stateMat θ *ᵥ x_hist i - sys.inputMat θ *ᵥ u_hist i ∈
        sys.disturbanceSet := by
  rw [nonFalsifiedSet_def, Set.mem_ofPred_eq]; refine forall₂_congr fun i _ ↦ ?_
  have hw_eq : x_hist (i + 1) - sys.stateMat θ *ᵥ x_hist i - sys.inputMat θ *ᵥ u_hist i =
      -(sys.nominalResidual (x_hist i) (u_hist i) (x_hist (i + 1)) +
        sys.regressorMat (x_hist i) (u_hist i) *ᵥ θ) := by
    rw [nominalResidual_def, regressorMat_mulVec_eq_sub]; abel
  rw [mem_disturbanceSet_iff, hw_eq, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  simp only [Pi.le_def, Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **True-parameter non-falsification**: if `(x_hist, u_hist)` is generated by `θ_star` with
disturbances `w_hist i ∈ sys.disturbanceSet` over `i ∈ [t - τ, t)`, then
`θ_star ∈ sys.nonFalsifiedSet x_hist u_hist τ t`. -/
theorem mem_nonFalsifiedSet_of_trajectory {x_hist : ℕ → Fin n → ℝ} {u_hist : ℕ → Fin m → ℝ}
    {w_hist : ℕ → Fin n → ℝ} {θ_star : Fin p → ℝ} {τ t : ℕ}
    (htraj : ∀ i ∈ Finset.Ico (t - τ) t,
      x_hist (i + 1) = sys.step θ_star (x_hist i) (u_hist i) (w_hist i))
    (hw : ∀ i ∈ Finset.Ico (t - τ) t, w_hist i ∈ sys.disturbanceSet) :
    θ_star ∈ sys.nonFalsifiedSet x_hist u_hist τ t := by
  rw [mem_nonFalsifiedSet_iff]; intro i hi
  have heq : x_hist (i + 1) - sys.stateMat θ_star *ᵥ x_hist i - sys.inputMat θ_star *ᵥ u_hist i =
      w_hist i := by rw [htraj i hi, step_def]; abel
  exact heq ▸ hw i hi

/-- `sys.nonFalsifiedSet x_hist u_hist τ t` is closed. -/
theorem isClosed_nonFalsifiedSet (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (τ t : ℕ) :
    IsClosed (sys.nonFalsifiedSet x_hist u_hist τ t) := by
  have heq : sys.nonFalsifiedSet x_hist u_hist τ t = ⋂ i ∈ Finset.Ico (t - τ) t,
      Matrix.matrixPolyhedron (-(sys.H_w * sys.regressorMat (x_hist i) (u_hist i)))
        (sys.h_w + sys.H_w *ᵥ sys.nominalResidual (x_hist i) (u_hist i) (x_hist (i + 1))) := by
    ext θ; simp [nonFalsifiedSet_def]
  exact heq ▸ isClosed_biInter fun _ _ ↦ Matrix.isClosed_matrixPolyhedron _ _

/-- `sys.nonFalsifiedSet x_hist u_hist τ t` is convex. -/
theorem convex_nonFalsifiedSet (x_hist : ℕ → Fin n → ℝ) (u_hist : ℕ → Fin m → ℝ) (τ t : ℕ) :
    Convex ℝ (sys.nonFalsifiedSet x_hist u_hist τ t) := by
  have heq : sys.nonFalsifiedSet x_hist u_hist τ t = ⋂ i ∈ Finset.Ico (t - τ) t,
      Matrix.matrixPolyhedron (-(sys.H_w * sys.regressorMat (x_hist i) (u_hist i)))
        (sys.h_w + sys.H_w *ᵥ sys.nominalResidual (x_hist i) (u_hist i) (x_hist (i + 1))) := by
    ext θ; simp [nonFalsifiedSet_def]
  exact heq ▸ convex_iInter₂ fun _ _ ↦ Matrix.convex_matrixPolyhedron _ _

/-- Coordinatewise LP support update $h_{\theta_t, i} = \sup_{\theta \in \Theta_{t-1} \cap \Delta}
[H_\theta]_i \theta$. -/
noncomputable def updateParamBound (h_prev : Fin n_θ → ℝ) (Δ : Set (Fin p → ℝ)) : Fin n_θ → ℝ :=
  fun i ↦ sSup ((fun θ ↦ sys.H_θ i ⬝ᵥ θ) '' (sys.paramSetOf h_prev ∩ Δ))
lemma updateParamBound_def (h_prev : Fin n_θ → ℝ) (Δ : Set (Fin p → ℝ)) :
    sys.updateParamBound h_prev Δ =
      fun i ↦ sSup ((fun θ ↦ sys.H_θ i ⬝ᵥ θ) '' (sys.paramSetOf h_prev ∩ Δ)) := rfl
@[simp, grind =] lemma updateParamBound_apply (h_prev : Fin n_θ → ℝ) (Δ : Set (Fin p → ℝ))
    (i : Fin n_θ) : sys.updateParamBound h_prev Δ i =
      sSup ((fun θ ↦ sys.H_θ i ⬝ᵥ θ) '' (sys.paramSetOf h_prev ∩ Δ)) := rfl

private lemma bddAbove_image_row_paramSetOf_inter (h_prev : Fin n_θ → ℝ) (Δ : Set (Fin p → ℝ))
    (i : Fin n_θ) : BddAbove ((fun θ ↦ sys.H_θ i ⬝ᵥ θ) '' (sys.paramSetOf h_prev ∩ Δ)) :=
  ⟨h_prev i, by rintro _ ⟨θ, ⟨hθ, _⟩, rfl⟩; exact hθ i⟩

/-- **LP attainment for parameter-bound updates** on compact `sys.paramSetOf h_prev` and closed
`Δ` with nonempty intersection. -/
theorem exists_mem_achieving_updateParamBound {h_prev : Fin n_θ → ℝ} {Δ : Set (Fin p → ℝ)}
    (hcomp : IsCompact (sys.paramSetOf h_prev)) (hclosed : IsClosed Δ)
    (hne : (sys.paramSetOf h_prev ∩ Δ).Nonempty) (i : Fin n_θ) :
    ∃ θ_opt ∈ sys.paramSetOf h_prev ∩ Δ,
      sys.H_θ i ⬝ᵥ θ_opt = sys.updateParamBound h_prev Δ i := by
  have hcont : Continuous (fun θ : Fin p → ℝ ↦ sys.H_θ i ⬝ᵥ θ) := by
    change Continuous fun θ : Fin p → ℝ ↦ ∑ j : Fin p, sys.H_θ i j * θ j; fun_prop
  obtain ⟨θ_opt, hθ_opt, hmax⟩ :=
    (hcomp.inter_right hclosed).exists_isMaxOn hne hcont.continuousOn
  refine ⟨θ_opt, hθ_opt, le_antisymm
    (le_csSup (sys.bddAbove_image_row_paramSetOf_inter h_prev Δ i) ⟨θ_opt, hθ_opt, rfl⟩) ?_⟩
  refine csSup_le (hne.image _) ?_; rintro _ ⟨θ, hθ, rfl⟩; exact hmax hθ

/-- Entrywise non-increase `sys.updateParamBound h_prev Δ ≤ h_prev` when the intersection is
nonempty. -/
theorem updateParamBound_le_self {h_prev : Fin n_θ → ℝ} {Δ : Set (Fin p → ℝ)}
    (hne : (sys.paramSetOf h_prev ∩ Δ).Nonempty) : sys.updateParamBound h_prev Δ ≤ h_prev := by
  intro i; rw [updateParamBound_apply]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨θ, ⟨hθ, _⟩, rfl⟩; exact hθ i

/-- Set-inclusion monotonicity $\Theta_t \subseteq \Theta_{t-1}$ when $\Theta_{t-1} \cap \Delta_t$
is nonempty. -/
theorem paramSetOf_updateParamBound_subset {h_prev : Fin n_θ → ℝ} {Δ : Set (Fin p → ℝ)}
    (hne : (sys.paramSetOf h_prev ∩ Δ).Nonempty) :
    sys.paramSetOf (sys.updateParamBound h_prev Δ) ⊆ sys.paramSetOf h_prev :=
  sys.paramSetOf_mono (sys.updateParamBound_le_self hne)

/-- Outer-bounding consistency $\Theta_{t-1} \cap \Delta_t \subseteq \Theta_t$. -/
theorem inter_subset_paramSetOf_updateParamBound (h_prev : Fin n_θ → ℝ) (Δ : Set (Fin p → ℝ)) :
    sys.paramSetOf h_prev ∩ Δ ⊆ sys.paramSetOf (sys.updateParamBound h_prev Δ) :=
  fun θ hθ i ↦ le_csSup (sys.bddAbove_image_row_paramSetOf_inter h_prev Δ i) ⟨θ, hθ, rfl⟩

/-- Compactness preservation under `updateParamBound` when `sys.paramSetOf h_prev ∩ Δ` is
nonempty. -/
theorem isCompact_paramSetOf_updateParamBound {h_prev : Fin n_θ → ℝ} {Δ : Set (Fin p → ℝ)}
    (hcomp : IsCompact (sys.paramSetOf h_prev)) (hne : (sys.paramSetOf h_prev ∩ Δ).Nonempty) :
    IsCompact (sys.paramSetOf (sys.updateParamBound h_prev Δ)) :=
  hcomp.of_isClosed_subset (sys.isClosed_paramSetOf _) (sys.paramSetOf_updateParamBound_subset hne)

/-- Feasibility predicate for the Chebyshev-center QP: $r_c \ge 0$ and
$[H_\theta]_i \theta_c + r_c \|[H_\theta]_i\|_2 \le [h_k]_i$ for all $i$. -/
def IsChebyshevFeasible (h_k : Fin n_θ → ℝ) (r_c : ℝ) (θ_c : Fin p → ℝ) : Prop :=
  0 ≤ r_c ∧ ∀ i : Fin n_θ, sys.H_θ i ⬝ᵥ θ_c + r_c * ‖WithLp.toLp 2 (sys.H_θ i)‖ ≤ h_k i
lemma isChebyshevFeasible_def (h_k : Fin n_θ → ℝ) (r_c : ℝ) (θ_c : Fin p → ℝ) :
    sys.IsChebyshevFeasible h_k r_c θ_c =
      (0 ≤ r_c ∧ ∀ i : Fin n_θ, sys.H_θ i ⬝ᵥ θ_c + r_c * ‖WithLp.toLp 2 (sys.H_θ i)‖ ≤ h_k i) :=
  rfl
@[simp, grind =] lemma isChebyshevFeasible_iff {h_k : Fin n_θ → ℝ} {r_c : ℝ} {θ_c : Fin p → ℝ} :
    sys.IsChebyshevFeasible h_k r_c θ_c ↔
      0 ≤ r_c ∧ ∀ i : Fin n_θ, sys.H_θ i ⬝ᵥ θ_c + r_c * ‖WithLp.toLp 2 (sys.H_θ i)‖ ≤ h_k i :=
  Iff.rfl

/-- Every Chebyshev-feasible center `θ_c` lies inside `sys.paramSetOf h_k`. -/
theorem mem_paramSetOf_of_isChebyshevFeasible {h_k : Fin n_θ → ℝ} {r_c : ℝ} {θ_c : Fin p → ℝ}
    (hfeas : sys.IsChebyshevFeasible h_k r_c θ_c) : θ_c ∈ sys.paramSetOf h_k := fun i ↦ by
  have hnonneg : 0 ≤ r_c * ‖WithLp.toLp 2 (sys.H_θ i)‖ := mul_nonneg hfeas.1 (norm_nonneg _)
  have hi := hfeas.2 i; change sys.H_θ i ⬝ᵥ θ_c ≤ h_k i; linarith

/-- Any `θ_c ∈ sys.paramSetOf h_k` is Chebyshev-feasible with radius `r_c = 0`. -/
theorem isChebyshevFeasible_zero_of_mem_paramSetOf {h_k : Fin n_θ → ℝ} {θ_c : Fin p → ℝ}
    (hθ : θ_c ∈ sys.paramSetOf h_k) : sys.IsChebyshevFeasible h_k 0 θ_c :=
  ⟨le_rfl, fun i ↦ by have hi : sys.H_θ i ⬝ᵥ θ_c ≤ h_k i := hθ i; linarith⟩

/-- **Euclidean closed-ball inscription characterization** of `IsChebyshevFeasible`. -/
theorem isChebyshevFeasible_iff_ball_subset (h_k : Fin n_θ → ℝ) (r_c : ℝ) (θ_c : Fin p → ℝ) :
    sys.IsChebyshevFeasible h_k r_c θ_c ↔
      0 ≤ r_c ∧ {θ : Fin p → ℝ | ‖WithLp.toLp 2 (θ - θ_c)‖ ≤ r_c} ⊆ sys.paramSetOf h_k := by
  constructor
  · rintro ⟨hr, hrows⟩; refine ⟨hr, fun θ hball i ↦ ?_⟩
    have hinner : sys.H_θ i ⬝ᵥ (θ - θ_c) = @inner ℝ (EuclideanSpace ℝ (Fin p)) _
        (WithLp.toLp 2 (sys.H_θ i)) (WithLp.toLp 2 (θ - θ_c)) := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have hcs := hinner ▸ real_inner_le_norm (WithLp.toLp 2 (sys.H_θ i)) (WithLp.toLp 2 (θ - θ_c))
    have hrad : ‖WithLp.toLp 2 (sys.H_θ i)‖ * ‖WithLp.toLp 2 (θ - θ_c)‖ ≤
        r_c * ‖WithLp.toLp 2 (sys.H_θ i)‖ := by
      rw [mul_comm r_c]; exact mul_le_mul_of_nonneg_left hball (norm_nonneg _)
    have hsplit : sys.H_θ i ⬝ᵥ θ = sys.H_θ i ⬝ᵥ θ_c + sys.H_θ i ⬝ᵥ (θ - θ_c) := by
      rw [← dotProduct_add, add_sub_cancel]
    have hi := hrows i; change sys.H_θ i ⬝ᵥ θ ≤ h_k i; linarith
  · rintro ⟨hr, hsub⟩; refine ⟨hr, fun i ↦ ?_⟩
    let a : Fin p → ℝ := sys.H_θ i
    let na : ℝ := ‖WithLp.toLp 2 a‖
    by_cases hna : na = 0
    · have hθc : θ_c ∈ sys.paramSetOf h_k := hsub (by simpa using hr)
      have hi : a ⬝ᵥ θ_c ≤ h_k i := hθc i; simpa [a, na, hna] using hi
    · have hna_pos : 0 < na := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hna)
      let θ : Fin p → ℝ := θ_c + (r_c / na) • a
      have hθ_ball : ‖WithLp.toLp 2 (θ - θ_c)‖ ≤ r_c := by
        rw [add_sub_cancel_left, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hr hna_pos.le)]
        change (r_c / na) * na ≤ r_c; rw [div_mul_cancel₀ _ (ne_of_gt hna_pos)]
      have hθ_mem : a ⬝ᵥ θ ≤ h_k i := hsub hθ_ball i
      have haa : a ⬝ᵥ a = na ^ 2 := by
        simpa [na, dotProduct, sq] using
          (PiLp.norm_sq_eq_of_L2 (fun _ : Fin p ↦ ℝ) (WithLp.toLp 2 a)).symm
      have hdot : a ⬝ᵥ θ = a ⬝ᵥ θ_c + r_c * na := by
        dsimp [θ]; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, haa]
        field_simp [ne_of_gt hna_pos]
      change a ⬝ᵥ θ_c + r_c * na ≤ h_k i; linarith

/-- **Existence of an optimal regularized Chebyshev center** when `0 < p` and
`sys.paramSetOf h_k` is nonempty and compact. -/
theorem exists_chebyshev_maximizer {h_k : Fin n_θ → ℝ} (hp : 0 < p) (μ : ℝ)
    (θ_prev : Fin p → ℝ) (hne : (sys.paramSetOf h_k).Nonempty)
    (hcomp : IsCompact (sys.paramSetOf h_k)) :
    ∃ r_opt : ℝ, ∃ θ_opt : Fin p → ℝ,
      sys.IsChebyshevFeasible h_k r_opt θ_opt ∧
      ∀ (r_c : ℝ) (θ_c : Fin p → ℝ), sys.IsChebyshevFeasible h_k r_c θ_c →
        chebyshevObjective μ θ_prev r_c θ_c ≤ chebyshevObjective μ θ_prev r_opt θ_opt := by
  have hker := sys.ker_mulVecLin_H_θ_eq_bot_of_paramSetOf_isCompact hne hcomp
  let v : Fin p → ℝ := fun _ ↦ 1
  have hv_ne : v ≠ 0 := fun hv0 ↦ by have h0 := congrFun hv0 ⟨0, hp⟩; simp [v] at h0
  have hHv_ne : sys.H_θ *ᵥ v ≠ 0 := fun h0 ↦ by
    have hmem : v ∈ LinearMap.ker sys.H_θ.mulVecLin := h0
    rw [hker, Submodule.mem_bot] at hmem; exact hv_ne hmem
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n_θ, (sys.H_θ *ᵥ v) i₀ ≠ 0 := by
    by_contra! hall; exact hHv_ne (funext hall)
  have hrow_ne : sys.H_θ i₀ ≠ 0 := fun hr0 ↦ hi₀ (by change sys.H_θ i₀ ⬝ᵥ v = 0; simp [hr0])
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (sys.H_θ i₀)‖ := by
    rw [norm_pos_iff]; intro hlp0; apply hrow_ne; ext j
    exact congrFun (congrArg (WithLp.ofLp (p := 2)) hlp0) j
  have hcont_lin : Continuous (fun θ : Fin p → ℝ ↦ -(sys.H_θ i₀ ⬝ᵥ θ)) := by
    change Continuous fun θ : Fin p → ℝ ↦ -∑ j : Fin p, sys.H_θ i₀ j * θ j; fun_prop
  obtain ⟨M, hM⟩ := (hcomp.image hcont_lin).bddAbove
  let R_max : ℝ := (h_k i₀ + M) / ‖WithLp.toLp 2 (sys.H_θ i₀)‖
  let Feas : Set (ℝ × (Fin p → ℝ)) := {p_rc | sys.IsChebyshevFeasible h_k p_rc.1 p_rc.2}
  have hFeas_sub : Feas ⊆ Set.Icc 0 R_max ×ˢ sys.paramSetOf h_k := by
    intro ⟨r_c, θ_c⟩ hfeas
    have hθ_mem := sys.mem_paramSetOf_of_isChebyshevFeasible hfeas
    have hr_mul : r_c * ‖WithLp.toLp 2 (sys.H_θ i₀)‖ ≤ h_k i₀ + M := by
      linarith [hM ⟨θ_c, hθ_mem, rfl⟩, hfeas.2 i₀]
    exact ⟨⟨hfeas.1, (le_div_iff₀ hnorm_pos).mpr hr_mul⟩, hθ_mem⟩
  have hFeas_closed : IsClosed Feas := by
    have heq : Feas = {p_rc : ℝ × (Fin p → ℝ) | 0 ≤ p_rc.1} ∩ ⋂ i : Fin n_θ,
        {p_rc : ℝ × (Fin p → ℝ) | sys.H_θ i ⬝ᵥ p_rc.2 + p_rc.1 * ‖WithLp.toLp 2 (sys.H_θ i)‖ ≤
          h_k i} := by ext p_rc; simp [Feas, IsChebyshevFeasible]
    rw [heq]
    refine (isClosed_le continuous_const continuous_fst).inter (isClosed_iInter fun i ↦ ?_)
    refine isClosed_le ?_ continuous_const
    change Continuous fun p_rc : ℝ × (Fin p → ℝ) ↦
      (∑ j : Fin p, sys.H_θ i j * p_rc.2 j) + p_rc.1 * ‖WithLp.toLp 2 (sys.H_θ i)‖; fun_prop
  have hFeas_comp : IsCompact Feas :=
    (isCompact_Icc.prod hcomp).of_isClosed_subset hFeas_closed hFeas_sub
  obtain ⟨θ₀, hθ₀⟩ := hne
  have hcont_obj : Continuous (fun p_rc : ℝ × (Fin p → ℝ) ↦
      chebyshevObjective μ θ_prev p_rc.1 p_rc.2) := by
    have hsq : (fun p_rc : ℝ × (Fin p → ℝ) ↦ chebyshevObjective μ θ_prev p_rc.1 p_rc.2) =
        fun p_rc ↦ p_rc.1 - μ * ∑ j : Fin p, (p_rc.2 j - θ_prev j) ^ 2 := by
      ext p_rc; rw [chebyshevObjective_apply, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]; fun_prop
  obtain ⟨⟨r_opt, θ_opt⟩, hopt_feas, hopt_max⟩ := hFeas_comp.exists_isMaxOn
    ⟨(0, θ₀), sys.isChebyshevFeasible_zero_of_mem_paramSetOf hθ₀⟩ hcont_obj.continuousOn
  exact ⟨r_opt, θ_opt, hopt_feas, fun r_c θ_c hrc ↦ isMaxOn_iff.mp hopt_max (r_c, θ_c) hrc⟩

/-- **Uniqueness of the optimal regularized Chebyshev center** for any `0 < μ`. -/
theorem chebyshev_maximizer_unique {h_k : Fin n_θ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (θ_prev : Fin p → ℝ) {r₁ r₂ : ℝ} {θ₁ θ₂ : Fin p → ℝ}
    (hf₁ : sys.IsChebyshevFeasible h_k r₁ θ₁)
    (hmax₁ : ∀ (r_c : ℝ) (θ_c : Fin p → ℝ), sys.IsChebyshevFeasible h_k r_c θ_c →
      chebyshevObjective μ θ_prev r_c θ_c ≤ chebyshevObjective μ θ_prev r₁ θ₁)
    (hf₂ : sys.IsChebyshevFeasible h_k r₂ θ₂)
    (hmax₂ : ∀ (r_c : ℝ) (θ_c : Fin p → ℝ), sys.IsChebyshevFeasible h_k r_c θ_c →
      chebyshevObjective μ θ_prev r_c θ_c ≤ chebyshevObjective μ θ_prev r₂ θ₂) :
    θ₁ = θ₂ ∧ r₁ = r₂ := by
  let r_m : ℝ := (r₁ + r₂) / 2
  let θ_m : Fin p → ℝ := (1 / 2 : ℝ) • (θ₁ + θ₂)
  have hf_m : sys.IsChebyshevFeasible h_k r_m θ_m := by
    refine ⟨by dsimp [r_m]; linarith [hf₁.1, hf₂.1], fun i ↦ ?_⟩
    have hdot : sys.H_θ i ⬝ᵥ θ_m = (sys.H_θ i ⬝ᵥ θ₁ + sys.H_θ i ⬝ᵥ θ₂) / 2 := by
      dsimp [θ_m]; rw [dotProduct_smul, dotProduct_add, smul_eq_mul]; ring
    dsimp [r_m]; rw [hdot]; linarith [hf₁.2 i, hf₂.2 i]
  have hJ_eq : chebyshevObjective μ θ_prev r₁ θ₁ = chebyshevObjective μ θ_prev r₂ θ₂ :=
    le_antisymm (hmax₂ r₁ θ₁ hf₁) (hmax₁ r₂ θ₂ hf₂)
  have hJ_mid_le : chebyshevObjective μ θ_prev r_m θ_m ≤
      (chebyshevObjective μ θ_prev r₁ θ₁ + chebyshevObjective μ θ_prev r₂ θ₂) / 2 := by
    linarith [hmax₁ r_m θ_m hf_m]
  have hnorm_id : ‖WithLp.toLp 2 (θ_m - θ_prev)‖ ^ 2 =
      (‖WithLp.toLp 2 (θ₁ - θ_prev)‖ ^ 2 + ‖WithLp.toLp 2 (θ₂ - θ_prev)‖ ^ 2) / 2 -
        (1 / 4 : ℝ) * ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsum : ∀ j : Fin p, (θ_m j - θ_prev j) ^ 2 =
        ((θ₁ j - θ_prev j) ^ 2 + (θ₂ j - θ_prev j) ^ 2) / 2 -
          (1 / 4 : ℝ) * (θ₁ j - θ₂ j) ^ 2 := fun j ↦ by dsimp [θ_m]; ring
    simp_rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hquad_nonpos : (μ / 4) * ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ^ 2 ≤ 0 := by
    rw [chebyshevObjective_def, chebyshevObjective_def, chebyshevObjective_def, hnorm_id]
      at hJ_mid_le
    dsimp [r_m] at hJ_mid_le; rw [WithLp.toLp_sub]; linarith
  have hsq_nonpos : ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ^ 2 ≤ 0 := by
    by_contra hpos; push Not at hpos
    have : 0 < (μ / 4) * ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ^ 2 := by positivity
    linarith
  have hlp_zero : WithLp.toLp 2 (θ₁ - θ₂) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _)))
  have hθ_eq : θ₁ = θ₂ := by
    ext j; have hj : (θ₁ - θ₂) j = 0 := congrFun (congrArg (WithLp.ofLp (p := 2)) hlp_zero) j
    simp only [Pi.sub_apply] at hj; linarith
  refine ⟨hθ_eq, ?_⟩; rw [hθ_eq, chebyshevObjective_def, chebyshevObjective_def] at hJ_eq; linarith

/-- **Existence and uniqueness of the optimal regularized Chebyshev center** when `0 < p`,
`0 < μ`, and `sys.paramSetOf h_k` is nonempty and compact. -/
theorem exists_unique_chebyshev_maximizer {h_k : Fin n_θ → ℝ} (hp : 0 < p) {μ : ℝ} (hμ : 0 < μ)
    (θ_prev : Fin p → ℝ) (hne : (sys.paramSetOf h_k).Nonempty)
    (hcomp : IsCompact (sys.paramSetOf h_k)) :
    ∃! p_opt : ℝ × (Fin p → ℝ),
      sys.IsChebyshevFeasible h_k p_opt.1 p_opt.2 ∧
      ∀ (r_c : ℝ) (θ_c : Fin p → ℝ), sys.IsChebyshevFeasible h_k r_c θ_c →
        chebyshevObjective μ θ_prev r_c θ_c ≤ chebyshevObjective μ θ_prev p_opt.1 p_opt.2 := by
  obtain ⟨r_opt, θ_opt, hfeas, hmax⟩ := sys.exists_chebyshev_maximizer hp μ θ_prev hne hcomp
  refine ⟨(r_opt, θ_opt), ⟨hfeas, hmax⟩, ?_⟩; rintro ⟨r', θ'⟩ ⟨hfeas', hmax'⟩
  obtain ⟨hθ, hr⟩ := sys.chebyshev_maximizer_unique hμ θ_prev hfeas' hmax' hfeas hmax
  exact Prod.ext hr hθ

/-! ### 3. Setpoint estimation, full-rank condition, and affine feedback (Section II.B) -/

/-- Stage setpoint relation $A(\theta)x_{\mathrm{cur}} + B(\theta)u_{\mathrm{cur}} =
x_{\mathrm{next}}$ and $C x_{\mathrm{cur}} = r_{\mathrm{cur}}$. -/
def IsStageSetpoint (θ : Fin p → ℝ) (x_cur x_next : Fin n → ℝ) (u_cur : Fin m → ℝ)
    (r_cur : Fin n_y → ℝ) : Prop :=
  sys.stateMat θ *ᵥ x_cur + sys.inputMat θ *ᵥ u_cur = x_next ∧ sys.C *ᵥ x_cur = r_cur
lemma isStageSetpoint_def (θ : Fin p → ℝ) (x_cur x_next : Fin n → ℝ) (u_cur : Fin m → ℝ)
    (r_cur : Fin n_y → ℝ) : sys.IsStageSetpoint θ x_cur x_next u_cur r_cur =
      (sys.stateMat θ *ᵥ x_cur + sys.inputMat θ *ᵥ u_cur = x_next ∧ sys.C *ᵥ x_cur = r_cur) := rfl
@[simp, grind =] lemma isStageSetpoint_iff {θ : Fin p → ℝ} {x_cur x_next : Fin n → ℝ}
    {u_cur : Fin m → ℝ} {r_cur : Fin n_y → ℝ} : sys.IsStageSetpoint θ x_cur x_next u_cur r_cur ↔
      sys.stateMat θ *ᵥ x_cur + sys.inputMat θ *ᵥ u_cur = x_next ∧ sys.C *ᵥ x_cur = r_cur :=
  Iff.rfl

/-- Block-matrix characterization of `IsStageSetpoint`. -/
theorem isStageSetpoint_iff_fromBlocks {θ : Fin p → ℝ} {x_cur x_next : Fin n → ℝ}
    {u_cur : Fin m → ℝ} {r_cur : Fin n_y → ℝ} :
    sys.IsStageSetpoint θ x_cur x_next u_cur r_cur ↔
      Matrix.fromBlocks (sys.stateMat θ) (sys.inputMat θ) sys.C 0 *ᵥ Sum.elim x_cur u_cur =
        Sum.elim x_next r_cur := by
  simp [Matrix.fromBlocks_mulVec, Sum.elim_eq_iff, isStageSetpoint_iff]

/-- Terminal equilibrium setpoint relation $(A(\theta) - I_n)x_{\mathrm{term}} +
B(\theta)u_{\mathrm{term}} = 0$ and $C x_{\mathrm{term}} = r_{\mathrm{term}}$. -/
def IsTerminalSetpoint (θ : Fin p → ℝ) (x_term : Fin n → ℝ) (u_term : Fin m → ℝ)
    (r_term : Fin n_y → ℝ) : Prop :=
  (sys.stateMat θ - 1) *ᵥ x_term + sys.inputMat θ *ᵥ u_term = 0 ∧ sys.C *ᵥ x_term = r_term
lemma isTerminalSetpoint_def (θ : Fin p → ℝ) (x_term : Fin n → ℝ) (u_term : Fin m → ℝ)
    (r_term : Fin n_y → ℝ) : sys.IsTerminalSetpoint θ x_term u_term r_term =
      ((sys.stateMat θ - 1) *ᵥ x_term + sys.inputMat θ *ᵥ u_term = 0 ∧
        sys.C *ᵥ x_term = r_term) := rfl
@[simp, grind =] lemma isTerminalSetpoint_iff {θ : Fin p → ℝ} {x_term : Fin n → ℝ}
    {u_term : Fin m → ℝ} {r_term : Fin n_y → ℝ} : sys.IsTerminalSetpoint θ x_term u_term r_term ↔
      (sys.stateMat θ - 1) *ᵥ x_term + sys.inputMat θ *ᵥ u_term = 0 ∧
        sys.C *ᵥ x_term = r_term := Iff.rfl

/-- Terminal setpoint equilibrium condition in transition form
$A(\theta)x_{\mathrm{term}} + B(\theta)u_{\mathrm{term}} = x_{\mathrm{term}}$. -/
theorem IsTerminalSetpoint.state_eq {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    {θ : Fin p → ℝ} {x_term : Fin n → ℝ} {u_term : Fin m → ℝ} {r_term : Fin n_y → ℝ}
    (hterm : sys.IsTerminalSetpoint θ x_term u_term r_term) :
    sys.stateMat θ *ᵥ x_term + sys.inputMat θ *ᵥ u_term = x_term := by
  have h1 := hterm.1; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1; ext i
  have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢; linarith

/-- Stacked bidiagonal state matrix $A_{\mathrm{st}}(\theta) \in \mathbb{R}^{Nn \times Nn}$. -/
def stackedStateMat (N : ℕ) (θ : Fin p → ℝ) : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun ⟨l, i⟩ ⟨l', j⟩ ↦
    if l'.val = l.val then sys.stateMat θ i j
    else if l'.val = l.val + 1 then -(1 : Matrix (Fin n) (Fin n) ℝ) i j else 0
lemma stackedStateMat_def (N : ℕ) (θ : Fin p → ℝ) :
    sys.stackedStateMat N θ = Matrix.of fun ⟨l, i⟩ ⟨l', j⟩ ↦
      if l'.val = l.val then sys.stateMat θ i j
      else if l'.val = l.val + 1 then -(1 : Matrix (Fin n) (Fin n) ℝ) i j else 0 := rfl
@[simp, grind =] lemma stackedStateMat_apply (N : ℕ) (θ : Fin p → ℝ) (p₁ p₂ : Fin N × Fin n) :
    sys.stackedStateMat N θ p₁ p₂ =
      if p₂.1.val = p₁.1.val then sys.stateMat θ p₁.2 p₂.2
      else if p₂.1.val = p₁.1.val + 1 then -(1 : Matrix (Fin n) (Fin n) ℝ) p₁.2 p₂.2 else 0 := rfl

/-- Stacked Kronecker input matrix $B_{\mathrm{st}}(\theta) = I_N \otimes B(\theta)$. -/
def stackedInputMat (N : ℕ) (θ : Fin p → ℝ) : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ sys.inputMat θ
lemma stackedInputMat_def (N : ℕ) (θ : Fin p → ℝ) :
    sys.stackedInputMat N θ = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ sys.inputMat θ := rfl
@[simp, grind =] lemma stackedInputMat_apply (N : ℕ) (θ : Fin p → ℝ) (p₁ : Fin N × Fin n)
    (p₂ : Fin N × Fin m) : sys.stackedInputMat N θ p₁ p₂ =
      (1 : Matrix (Fin N) (Fin N) ℝ) p₁.1 p₂.1 * sys.inputMat θ p₁.2 p₂.2 := rfl

/-- Stacked Kronecker output matrix $C_{\mathrm{st}} = I_N \otimes C$. -/
def stackedOutputMat (N : ℕ) : Matrix (Fin N × Fin n_y) (Fin N × Fin n) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ sys.C
lemma stackedOutputMat_def (N : ℕ) :
    sys.stackedOutputMat N = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ sys.C := rfl
@[simp, grind =] lemma stackedOutputMat_apply (N : ℕ) (p₁ : Fin N × Fin n_y) (p₂ : Fin N × Fin n) :
    sys.stackedOutputMat N p₁ p₂ = (1 : Matrix (Fin N) (Fin N) ℝ) p₁.1 p₂.1 * sys.C p₁.2 p₂.2 := rfl

/-- Stacked prediction-horizon setpoint matrix $\begin{bmatrix} A_{\mathrm{st}}(\theta) &
B_{\mathrm{st}}(\theta) \\ C_{\mathrm{st}} & 0 \end{bmatrix}$. -/
def stackedSetpointMat (N : ℕ) (θ : Fin p → ℝ) :
    Matrix ((Fin N × Fin n) ⊕ (Fin N × Fin n_y)) ((Fin N × Fin n) ⊕ (Fin N × Fin m)) ℝ :=
  Matrix.fromBlocks (sys.stackedStateMat N θ) (sys.stackedInputMat N θ) (sys.stackedOutputMat N) 0
lemma stackedSetpointMat_def (N : ℕ) (θ : Fin p → ℝ) :
    sys.stackedSetpointMat N θ = Matrix.fromBlocks (sys.stackedStateMat N θ)
      (sys.stackedInputMat N θ) (sys.stackedOutputMat N) 0 := rfl

/-- Terminal equilibrium setpoint matrix
$\begin{bmatrix} A(\theta) - I_n & B(\theta) \\ C & 0 \end{bmatrix}$. -/
def terminalSetpointMat (θ : Fin p → ℝ) : Matrix (Fin n ⊕ Fin n_y) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (sys.stateMat θ - 1) (sys.inputMat θ) sys.C 0
lemma terminalSetpointMat_def (θ : Fin p → ℝ) :
    sys.terminalSetpointMat θ = Matrix.fromBlocks (sys.stateMat θ - 1) (sys.inputMat θ) sys.C 0 :=
  rfl

/-- Block-matrix characterization of `IsTerminalSetpoint` via `terminalSetpointMat`. -/
theorem isTerminalSetpoint_iff_terminalSetpointMat {θ : Fin p → ℝ} {x_term : Fin n → ℝ}
    {u_term : Fin m → ℝ} {r_term : Fin n_y → ℝ} :
    sys.IsTerminalSetpoint θ x_term u_term r_term ↔
      sys.terminalSetpointMat θ *ᵥ Sum.elim x_term u_term = Sum.elim (0 : Fin n → ℝ) r_term := by
  simp [terminalSetpointMat_def, Matrix.fromBlocks_mulVec, Sum.elim_eq_iff, isTerminalSetpoint_iff]

/-- Full-rank setpoint solvability condition across all `θ ∈ sys.paramSet`. -/
def SatisfiesFullRankSetpoint (N : ℕ) : Prop :=
  n_y ≤ m ∧ ∀ θ ∈ sys.paramSet,
    (sys.stackedSetpointMat N θ).rank = N * (n + n_y) ∧ (sys.terminalSetpointMat θ).rank = n + n_y
lemma satisfiesFullRankSetpoint_def (N : ℕ) :
    sys.SatisfiesFullRankSetpoint N = (n_y ≤ m ∧ ∀ θ ∈ sys.paramSet,
      (sys.stackedSetpointMat N θ).rank = N * (n + n_y) ∧
        (sys.terminalSetpointMat θ).rank = n + n_y) := rfl
@[simp, grind =] lemma satisfiesFullRankSetpoint_iff {N : ℕ} :
    sys.SatisfiesFullRankSetpoint N ↔ n_y ≤ m ∧ ∀ θ ∈ sys.paramSet,
      (sys.stackedSetpointMat N θ).rank = N * (n + n_y) ∧
        (sys.terminalSetpointMat θ).rank = n + n_y := Iff.rfl

private lemma exists_mulVec_eq_of_rank_eq_card {R_idx C_idx : Type*} [Fintype R_idx]
    [Fintype C_idx] {M : Matrix R_idx C_idx ℝ}
    (hrank : M.rank = Fintype.card R_idx) (b : R_idx → ℝ) : ∃ z : C_idx → ℝ, M *ᵥ z = b := by
  have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Module.finrank ℝ (R_idx → ℝ) := by
    rw [Module.finrank_pi]; exact hrank
  exact LinearMap.mem_range.mp ((Submodule.eq_top_of_finrank_eq hfin) ▸ Submodule.mem_top)

private lemma one_kronecker_eq_blockDiagRepeat {N d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M = Matrix.blockDiagRepeat (κ := Fin N) M := by
  ext ⟨l, i⟩ ⟨l', j⟩; simp [Matrix.one_apply, Matrix.blockDiagRepeat_apply]

/-- **Setpoint sequence existence under full row rank**: if `sys.SatisfiesFullRankSetpoint N` and
`θ ∈ sys.paramSet`, every reference trajectory `r` admits stage and terminal setpoints at step `k`.
-/
theorem exists_setpoint_sequence_of_satisfiesFullRankSetpoint {N : ℕ}
    (hrank : sys.SatisfiesFullRankSetpoint N) {θ : Fin p → ℝ} (hθ : θ ∈ sys.paramSet)
    (r : ℕ → Fin n_y → ℝ) (k : ℕ) :
    ∃ (x_bar : Fin (N + 1) → Fin n → ℝ) (u_bar : Fin (N + 1) → Fin m → ℝ),
      (∀ l : Fin N, sys.IsStageSetpoint θ (x_bar l.castSucc) (x_bar l.succ) (u_bar l.castSucc)
        (r (k + l.val))) ∧
        sys.IsTerminalSetpoint θ (x_bar (Fin.last N)) (u_bar (Fin.last N)) (r (k + N)) := by
  obtain ⟨hrank_st, hrank_term⟩ := hrank.2 θ hθ
  have hcard_term : Fintype.card (Fin n ⊕ Fin n_y) = n + n_y := by simp
  obtain ⟨z_term, hz_term⟩ := exists_mulVec_eq_of_rank_eq_card
    (hrank_term.trans hcard_term.symm) (Sum.elim (0 : Fin n → ℝ) (r (k + N)))
  let x_term : Fin n → ℝ := z_term ∘ Sum.inl
  let u_term : Fin m → ℝ := z_term ∘ Sum.inr
  have hz_term_elim : Sum.elim x_term u_term = z_term := by ext idx; cases idx <;> rfl
  have hterm : sys.IsTerminalSetpoint θ x_term u_term (r (k + N)) :=
    (sys.isTerminalSetpoint_iff_terminalSetpointMat).mpr (hz_term_elim.symm ▸ hz_term)
  let b_state : Fin N × Fin n → ℝ := fun ⟨l, i⟩ ↦ if l.val + 1 = N then x_term i else 0
  let b_out : Fin N × Fin n_y → ℝ := fun ⟨l, i⟩ ↦ r (k + l.val) i
  have hcard_st : Fintype.card ((Fin N × Fin n) ⊕ (Fin N × Fin n_y)) = N * (n + n_y) := by
    simp [Nat.mul_add]
  obtain ⟨z_st, hz_st⟩ := exists_mulVec_eq_of_rank_eq_card
    (hrank_st.trans hcard_st.symm) (Sum.elim b_state b_out)
  let X : Fin N → Fin n → ℝ := fun l i ↦ z_st (Sum.inl (l, i))
  let U : Fin N → Fin m → ℝ := fun l j ↦ z_st (Sum.inr (l, j))
  have hz_st_elim : Sum.elim (Matrix.stackVec X) (Matrix.stackVec U) = z_st := by
    ext idx; rcases idx with ⟨l, i⟩ | ⟨l, j⟩ <;> rfl
  rw [← hz_st_elim, stackedSetpointMat_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    add_zero, Sum.elim_eq_iff] at hz_st
  obtain ⟨hst_top, hst_bot⟩ := hz_st
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hst_top hst_bot
  rw [stackedInputMat_def, one_kronecker_eq_blockDiagRepeat,
    Matrix.blockDiagRepeat_mulVec_stackVec] at hst_top
  rw [stackedOutputMat_def, one_kronecker_eq_blockDiagRepeat,
    Matrix.blockDiagRepeat_mulVec_stackVec] at hst_bot
  let x_bar : Fin (N + 1) → Fin n → ℝ := Fin.snoc X x_term
  let u_bar : Fin (N + 1) → Fin m → ℝ := Fin.snoc U u_term
  refine ⟨x_bar, u_bar, fun l ↦ ?_, ?_⟩
  · rw [isStageSetpoint_iff]; dsimp [x_bar, u_bar]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    refine ⟨?_, funext fun i ↦ by
      simpa [Matrix.stackVec_apply, b_out] using congrFun hst_bot (l, i)⟩
    ext i
    have htop_li := congrFun hst_top (l, i)
    simp only [Pi.add_apply, Matrix.stackVec_apply] at htop_li
    by_cases hlt : l.val + 1 < N
    · let l_next : Fin N := ⟨l.val + 1, hlt⟩
      have hsucc_eq : l.succ = l_next.castSucc := by ext; simp [l_next]
      rw [hsucc_eq, Fin.snoc_castSucc]
      have hb_li : b_state (l, i) = 0 := by simp [b_state, ne_of_lt hlt]
      have hst_li : (sys.stackedStateMat N θ *ᵥ Matrix.stackVec X) (l, i) =
          (sys.stateMat θ *ᵥ X l) i - X l_next i := by
        change ∑ p : Fin N × Fin n,
          sys.stackedStateMat N θ (l, i) p * Matrix.stackVec X p = _
        rw [Fintype.sum_prod_type]
        have hne_ll : l ≠ l_next := fun heq ↦ by
          have hval := congrArg Fin.val heq; dsimp [l_next] at hval; omega
        rw [Finset.sum_eq_add l l_next hne_ll]
        · have hdiag : ∑ x : Fin n,
              sys.stackedStateMat N θ (l, i) (l, x) * Matrix.stackVec X (l, x) =
                (sys.stateMat θ *ᵥ X l) i := by simp [Matrix.mulVec, dotProduct]
          have hsup : ∑ x : Fin n,
              sys.stackedStateMat N θ (l, i) (l_next, x) * Matrix.stackVec X (l_next, x) =
                -X l_next i := by
            have h2 : l_next.val = l.val + 1 := rfl; simp [h2, Matrix.one_apply]
          rw [hdiag, hsup, sub_eq_add_neg]
        · rintro l' _ ⟨hl'1, hl'2⟩
          simp [show l'.val ≠ l.val from fun hv ↦ hl'1 (Fin.ext hv),
            show l'.val ≠ l.val + 1 from fun hv ↦ hl'2 (Fin.ext hv)]
        · exact fun hl ↦ False.elim (hl (Finset.mem_univ l))
        · exact fun hl ↦ False.elim (hl (Finset.mem_univ l_next))
      rw [hst_li, hb_li] at htop_li; simp only [Pi.add_apply]; linarith
    · have heqN : l.val + 1 = N := by omega
      have hsucc_last : l.succ = Fin.last N := by ext; simpa using heqN
      rw [hsucc_last, Fin.snoc_last]
      have hb_li : b_state (l, i) = x_term i := by simp [b_state, heqN]
      have hst_li : (sys.stackedStateMat N θ *ᵥ Matrix.stackVec X) (l, i) =
          (sys.stateMat θ *ᵥ X l) i := by
        change ∑ p : Fin N × Fin n,
          sys.stackedStateMat N θ (l, i) p * Matrix.stackVec X p = _
        rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
        · simp [Matrix.mulVec, dotProduct]
        · intro l' _ hl'
          simp [show l'.val ≠ l.val from fun hv ↦ hl' (Fin.ext hv),
            show l'.val ≠ l.val + 1 by omega]
        · exact fun hl ↦ False.elim (hl (Finset.mem_univ l))
      rw [hst_li, hb_li] at htop_li; simpa only [Pi.add_apply] using htop_li
  · dsimp [x_bar, u_bar]; rw [Fin.snoc_last, Fin.snoc_last]; exact hterm

/-- Closed-loop state matrix $A_{\mathrm{cl}}(\theta) = A(\theta) + B(\theta)K$. -/
def closedLoopMat (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  sys.stateMat θ + sys.inputMat θ * K
lemma closedLoopMat_def (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ) :
    sys.closedLoopMat K θ = sys.stateMat θ + sys.inputMat θ * K := rfl
@[simp, grind =] lemma closedLoopMat_apply (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ)
    (i j : Fin n) : sys.closedLoopMat K θ i j = sys.stateMat θ i j + (sys.inputMat θ * K) i j := rfl

/-- Action of `closedLoopMat K θ` on a vector `x`. -/
theorem closedLoopMat_mulVec (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ) (x : Fin n → ℝ) :
    sys.closedLoopMat K θ *ᵥ x = sys.stateMat θ *ᵥ x + sys.inputMat θ *ᵥ (K *ᵥ x) := by
  rw [closedLoopMat_def, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Transition identity under `affineControlLaw K x_bar v`. -/
theorem step_affineControlLaw (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ)
    (x_bar x : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin n → ℝ) :
    sys.step θ x (affineControlLaw K x_bar v x) w =
      sys.closedLoopMat K θ *ᵥ (x - x_bar) + sys.stateMat θ *ᵥ x_bar + sys.inputMat θ *ᵥ v + w := by
  ext i
  simp only [step_def, affineControlLaw_apply, closedLoopMat_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
  ring

/-- Robust Schur-stabilization property of a feedback gain `K` across all `θ ∈ sys.paramSet`. -/
def IsRobustlyStabilizing (K : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ θ ∈ sys.paramSet, (sys.closedLoopMat K θ).IsSchurStable
lemma isRobustlyStabilizing_def (K : Matrix (Fin m) (Fin n) ℝ) :
    sys.IsRobustlyStabilizing K = ∀ θ ∈ sys.paramSet, (sys.closedLoopMat K θ).IsSchurStable := rfl
@[simp, grind =] lemma isRobustlyStabilizing_iff {K : Matrix (Fin m) (Fin n) ℝ} :
    sys.IsRobustlyStabilizing K ↔ ∀ θ ∈ sys.paramSet, (sys.closedLoopMat K θ).IsSchurStable :=
  Iff.rfl

end UncertainLinearSystem

export UncertainLinearSystem
  (stateMat inputMat step output paramSetOf paramSet disturbanceSet constraintSet
   IsWellPosedDomains closedLoopTraj IsSetpointTrajectory fhocpHorizonCost
   IsFhocpFeasiblePolicy IsRobustFhocpFeasiblePolicy regressorMat nominalResidual
   literalNominalResidual nonFalsifiedSet literalNonFalsifiedSet updateParamBound
   IsChebyshevFeasible IsStageSetpoint IsTerminalSetpoint stackedStateMat stackedInputMat
   stackedOutputMat stackedSetpointMat terminalSetpointMat SatisfiesFullRankSetpoint
   exists_setpoint_sequence_of_satisfiesFullRankSetpoint closedLoopMat IsRobustlyStabilizing)

/-! ### 4. Base tube polytope, homothetic sets, and support maxima (Section II.C) -/

/-- Dual half-space and vertex representation data for the offline base state-tube polytope
$\mathbb{X}_0 \subseteq \mathbb{R}^n$. -/
@[ext]
structure TubePolytope (n n_x q : ℕ) where
  /-- Half-space normal matrix $H_x \in \mathbb{R}^{n_x \times n}$. -/
  H_x : Matrix (Fin n_x) (Fin n) ℝ
  /-- Vertex family $x^1, \dots, x^q \in \mathbb{R}^n$ whose convex hull equals $\mathbb{X}_0$. -/
  vertices : Fin q → Fin n → ℝ

namespace TubePolytope

variable {n n_x q : ℕ} (X0 : TubePolytope n n_x q)

/-- Half-space representation $\mathbb{X}_0 = \{x \in \mathbb{R}^n \mid H_x x \le \mathbf{1}\}$. -/
def halfspaceSet : Set (Fin n → ℝ) := Matrix.matrixPolyhedron X0.H_x 1
lemma halfspaceSet_def : X0.halfspaceSet = Matrix.matrixPolyhedron X0.H_x 1 := rfl
@[simp, grind =] lemma mem_halfspaceSet_iff {x : Fin n → ℝ} :
    x ∈ X0.halfspaceSet ↔ X0.H_x *ᵥ x ≤ 1 := Iff.rfl

/-- Convex-hull vertex representation $\mathrm{conv}\{x^1, \dots, x^q\}$. -/
def vertexHull : Set (Fin n → ℝ) := convexHull ℝ (Set.range X0.vertices)
lemma vertexHull_def : X0.vertexHull = convexHull ℝ (Set.range X0.vertices) := rfl
@[simp, grind =] lemma mem_vertexHull_iff {x : Fin n → ℝ} :
    x ∈ X0.vertexHull ↔ x ∈ convexHull ℝ (Set.range X0.vertices) := Iff.rfl

/-- Consistency predicate certifying `0 < q` and `X0.halfspaceSet = X0.vertexHull`. -/
def IsValidPolytope : Prop := 0 < q ∧ X0.halfspaceSet = X0.vertexHull
lemma isValidPolytope_def : X0.IsValidPolytope = (0 < q ∧ X0.halfspaceSet = X0.vertexHull) := rfl
@[simp, grind =] lemma isValidPolytope_iff :
    X0.IsValidPolytope ↔ 0 < q ∧ X0.halfspaceSet = X0.vertexHull := Iff.rfl

/-- The origin `0` belongs unconditionally to `X0.halfspaceSet`. -/
theorem zero_mem_halfspaceSet : (0 : Fin n → ℝ) ∈ X0.halfspaceSet := fun _ ↦ by simp

/-- `X0.halfspaceSet` is always nonempty. -/
theorem halfspaceSet_nonempty : X0.halfspaceSet.Nonempty := ⟨0, X0.zero_mem_halfspaceSet⟩

/-- `X0.halfspaceSet` is convex. -/
theorem convex_halfspaceSet : Convex ℝ X0.halfspaceSet := Matrix.convex_matrixPolyhedron X0.H_x 1

/-- `X0.halfspaceSet` is closed. -/
theorem isClosed_halfspaceSet : IsClosed X0.halfspaceSet :=
  Matrix.isClosed_matrixPolyhedron X0.H_x 1

/-- Every direction `v : Fin n → ℝ` admits a strictly positive scaling `ε > 0` in
`X0.halfspaceSet`. -/
theorem exists_pos_smul_mem_halfspaceSet (v : Fin n → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε • v ∈ X0.halfspaceSet := by
  let u : Fin n_x → ℝ := X0.H_x *ᵥ v
  have hden : 0 < 1 + ‖u‖ := by positivity
  refine ⟨(1 + ‖u‖)⁻¹, inv_pos.mpr hden, fun j ↦ ?_⟩
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  have huj : u j ≤ ‖u‖ := (le_abs_self (u j)).trans (norm_le_pi_norm u j)
  have hmul : (1 + ‖u‖)⁻¹ * u j ≤ (1 + ‖u‖)⁻¹ * (1 + ‖u‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hden.le)
  rwa [inv_mul_cancel₀ (ne_of_gt hden)] at hmul

/-- Every vertex `X0.vertices j` belongs to `X0.halfspaceSet` when `X0.IsValidPolytope`. -/
theorem vertices_mem_halfspaceSet (hX0 : X0.IsValidPolytope) (j : Fin q) :
    X0.vertices j ∈ X0.halfspaceSet := by
  rw [hX0.2, vertexHull_def]; exact subset_convexHull ℝ (Set.range X0.vertices) ⟨j, rfl⟩

/-- Under `X0.IsValidPolytope`, `X0.halfspaceSet` is compact. -/
theorem isCompact_halfspaceSet (hX0 : X0.IsValidPolytope) : IsCompact X0.halfspaceSet := by
  rw [hX0.2, vertexHull_def]; exact (Set.finite_range X0.vertices).isCompact_convexHull ℝ

/-- Under `X0.IsValidPolytope`, `X0.halfspaceSet` is bounded. -/
theorem isBounded_halfspaceSet (hX0 : X0.IsValidPolytope) :
    Bornology.IsBounded X0.halfspaceSet := (X0.isCompact_halfspaceSet hX0).isBounded

/-- **Recession-cone triviality**: under `X0.IsValidPolytope`, `X0.H_x *ᵥ d ≤ 0 → d = 0`. -/
theorem eq_zero_of_mulVec_nonpos (hX0 : X0.IsValidPolytope) {d : Fin n → ℝ}
    (hd : X0.H_x *ᵥ d ≤ 0) : d = 0 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (X0.isBounded_halfspaceSet hX0)
  have hray : ∀ t : ℝ, 0 ≤ t → t • d ∈ X0.halfspaceSet := fun t ht j ↦ by
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (hd j)]
  ext i; simp only [Pi.zero_apply]; by_contra hdi
  have habs_pos : 0 < |d i| := abs_pos.mpr hdi
  let t : ℝ := (max 0 C + 1) / |d i|
  have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
  have hnorm := (norm_le_pi_norm (t • d) i).trans (hC (t • d) (hray t ht_nonneg))
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht_nonneg,
    div_mul_cancel₀ _ (ne_of_gt habs_pos)] at hnorm
  linarith [le_max_right 0 C]

/-- Homothetic tube cross-section $\{z\} \oplus \alpha \mathbb{X}_0$. -/
def homotheticSet (z : Fin n → ℝ) (α : ℝ) : Set (Fin n → ℝ) :=
  (fun x ↦ z + α • x) '' X0.halfspaceSet
lemma homotheticSet_def (z : Fin n → ℝ) (α : ℝ) :
    X0.homotheticSet z α = (fun x ↦ z + α • x) '' X0.halfspaceSet := rfl
@[simp, grind =] lemma mem_homotheticSet_iff {z : Fin n → ℝ} {α : ℝ} {x : Fin n → ℝ} :
    x ∈ X0.homotheticSet z α ↔ ∃ y ∈ X0.halfspaceSet, z + α • y = x := Iff.rfl

/-- The center `z` always belongs to `X0.homotheticSet z α`. -/
theorem center_mem_homotheticSet (z : Fin n → ℝ) (α : ℝ) : z ∈ X0.homotheticSet z α :=
  ⟨0, X0.zero_mem_halfspaceSet, by simp⟩

/-- At scaling `α = 0`, `X0.homotheticSet z 0` is the singleton `{z}`. -/
@[simp] theorem homotheticSet_zero (z : Fin n → ℝ) : X0.homotheticSet z 0 = {z} := by
  ext x; simp only [mem_homotheticSet_iff, zero_smul, add_zero, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hzx⟩ ↦ hzx.symm, fun hxz ↦ ⟨0, X0.zero_mem_halfspaceSet, hxz.symm⟩⟩

/-- `X0.homotheticSet z α` is always convex. -/
theorem convex_homotheticSet (z : Fin n → ℝ) (α : ℝ) : Convex ℝ (X0.homotheticSet z α) := by
  let f : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.const ℝ (Fin n → ℝ) z + α • AffineMap.id ℝ (Fin n → ℝ)
  have hf : (fun x : Fin n → ℝ ↦ z + α • x) = f := by ext x i; simp [f]
  rw [homotheticSet_def, hf]; exact X0.convex_halfspaceSet.affine_image f

/-- **Half-space membership characterization of homothetic sets** for all `0 ≤ α` (including `0`).
-/
theorem mem_homotheticSet_iff_halfspace (hX0 : X0.IsValidPolytope) {z : Fin n → ℝ} {α : ℝ}
    (hα : 0 ≤ α) {x : Fin n → ℝ} :
    x ∈ X0.homotheticSet z α ↔ X0.H_x *ᵥ (x - z) ≤ α • 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ j; dsimp only
    rw [add_sub_cancel_left, Matrix.mulVec_smul]; exact mul_le_mul_of_nonneg_left (hy j) hα
  · intro hx
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · rw [zero_smul] at hx
      exact (sub_eq_zero.mp (X0.eq_zero_of_mulVec_nonpos hX0 hx)) ▸ X0.center_mem_homotheticSet x 0
    · refine ⟨α⁻¹ • (x - z), fun j ↦ ?_, ?_⟩
      · rw [Matrix.mulVec_smul]; simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        have hxj : (X0.H_x *ᵥ (x - z)) j ≤ α := by simpa using hx j
        have hmul := mul_le_mul_of_nonneg_left hxj (inv_nonneg.mpr hα_pos.le)
        rwa [inv_mul_cancel₀ (ne_of_gt hα_pos)] at hmul
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hα_pos), one_smul, add_sub_cancel]

/-- **Set-level half-space identity for homothetic sets** for all `0 ≤ α`. -/
theorem homotheticSet_eq_halfspace (hX0 : X0.IsValidPolytope) (z : Fin n → ℝ) {α : ℝ}
    (hα : 0 ≤ α) : X0.homotheticSet z α = {x | X0.H_x *ᵥ (x - z) ≤ α • 1} :=
  Set.ext fun _ ↦ X0.mem_homotheticSet_iff_halfspace hX0 hα

/-- **Vertex convex-hull characterization of homothetic sets** under `X0.IsValidPolytope`. -/
theorem homotheticSet_eq_convexHull_vertices (hX0 : X0.IsValidPolytope) (z : Fin n → ℝ) (α : ℝ) :
    X0.homotheticSet z α = convexHull ℝ (Set.range fun j : Fin q ↦ z + α • X0.vertices j) := by
  let f : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) :=
    AffineMap.const ℝ (Fin n → ℝ) z + α • AffineMap.id ℝ (Fin n → ℝ)
  have hf : (fun x : Fin n → ℝ ↦ z + α • x) = f := by ext x i; simp [f]
  rw [homotheticSet_def, hX0.2, vertexHull_def, hf, f.image_convexHull, ← Set.range_comp]; rfl

/-- Every translated scaled vertex `z + α • X0.vertices j` belongs to `X0.homotheticSet z α`. -/
theorem translated_vertex_mem_homotheticSet (hX0 : X0.IsValidPolytope) (z : Fin n → ℝ) (α : ℝ)
    (j : Fin q) : z + α • X0.vertices j ∈ X0.homotheticSet z α :=
  ⟨X0.vertices j, X0.vertices_mem_halfspaceSet hX0 j, rfl⟩

/-- **Scaling monotonicity of homothetic sets** around a fixed center `z` for `0 ≤ α₁ ≤ α₂`. -/
theorem homotheticSet_mono (z : Fin n → ℝ) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂) :
    X0.homotheticSet z α₁ ⊆ X0.homotheticSet z α₂ := by
  rintro x ⟨y, hy, rfl⟩; dsimp only
  rcases eq_or_lt_of_le (hα₁.trans hα₁₂) with hα₂0 | hα₂_pos
  · have hα₁0 : α₁ = 0 := le_antisymm (hα₁₂.trans hα₂0.symm.le) hα₁
    subst hα₁0; rw [← hα₂0, zero_smul, add_zero]; exact X0.center_mem_homotheticSet z 0
  · refine ⟨(α₁ / α₂) • y, fun j ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_smul]; simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      exact (mul_le_mul_of_nonneg_left (hy j) (div_nonneg hα₁ hα₂_pos.le)).trans
        (by simpa using (div_le_one hα₂_pos).mpr hα₁₂)
    · dsimp only; rw [smul_smul, mul_div_cancel₀ _ (ne_of_gt hα₂_pos)]

end TubePolytope

export TubePolytope (halfspaceSet vertexHull IsValidPolytope homotheticSet)

section SupportMaxima
variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- Support-function vector $\bar{f} \in \mathbb{R}^{n_c}$ of `X0.halfspaceSet` in directions
$(F + G K)_i$. -/
noncomputable def supportFBar (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) : Fin n_c → ℝ :=
  fun i ↦ sSup ((fun x ↦ ((sys.F + sys.G * K) *ᵥ x) i) '' X0.halfspaceSet)
lemma supportFBar_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) :
    supportFBar sys X0 K =
      fun i ↦ sSup ((fun x ↦ ((sys.F + sys.G * K) *ᵥ x) i) '' X0.halfspaceSet) := rfl
@[simp, grind =] lemma supportFBar_apply (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin n_c) :
    supportFBar sys X0 K i =
      sSup ((fun x ↦ ((sys.F + sys.G * K) *ᵥ x) i) '' X0.halfspaceSet) := rfl

/-- Disturbance support-function vector $\bar{w} \in \mathbb{R}^{n_x}$ of `sys.disturbanceSet` in
directions $(H_x)_j$. -/
noncomputable def supportWBar (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) : Fin n_x → ℝ :=
  fun j ↦ sSup ((fun w ↦ (X0.H_x *ᵥ w) j) '' sys.disturbanceSet)
lemma supportWBar_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) :
    supportWBar sys X0 = fun j ↦ sSup ((fun w ↦ (X0.H_x *ᵥ w) j) '' sys.disturbanceSet) := rfl
@[simp, grind =] lemma supportWBar_apply (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (j : Fin n_x) :
    supportWBar sys X0 j = sSup ((fun w ↦ (X0.H_x *ᵥ w) j) '' sys.disturbanceSet) := rfl

/-- Peak constraint support constant $\bar{\bar{f}} = \sup_{i} [\bar{f}]_i$. -/
noncomputable def maxSupportFBar (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup (Set.range (supportFBar sys X0 K))
lemma maxSupportFBar_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) :
    maxSupportFBar sys X0 K = sSup (Set.range (supportFBar sys X0 K)) := rfl

private lemma bddAbove_supportFBar_image (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    {X0 : TubePolytope n n_x q} (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n_c) : BddAbove ((fun x ↦ ((sys.F + sys.G * K) *ᵥ x) i) '' X0.halfspaceSet) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ ((sys.F + sys.G * K) *ᵥ x) i) := by
    change Continuous fun x : Fin n → ℝ ↦ ∑ j : Fin n, (sys.F + sys.G * K) i j * x j; fun_prop
  exact ((X0.isCompact_halfspaceSet hX0).image hcont).bddAbove

private lemma bddAbove_supportWBar_image {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    (hw_comp : IsCompact sys.disturbanceSet) (X0 : TubePolytope n n_x q) (j : Fin n_x) :
    BddAbove ((fun w ↦ (X0.H_x *ᵥ w) j) '' sys.disturbanceSet) := by
  have hcont : Continuous (fun w : Fin n → ℝ ↦ (X0.H_x *ᵥ w) j) := by
    change Continuous fun w : Fin n → ℝ ↦ ∑ k : Fin n, X0.H_x j k * w k; fun_prop
  exact (hw_comp.image hcont).bddAbove

/-- Pointwise upper bound by `supportFBar` over `X0.halfspaceSet`. -/
theorem le_supportFBar (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    {X0 : TubePolytope n n_x q} (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ X0.halfspaceSet) (i : Fin n_c) :
    ((sys.F + sys.G * K) *ᵥ x) i ≤ supportFBar sys X0 K i :=
  le_csSup (bddAbove_supportFBar_image sys hX0 K i) ⟨x, hx, rfl⟩

/-- Vector upper bound `(sys.F + sys.G * K) *ᵥ x ≤ supportFBar sys X0 K` on `X0.halfspaceSet`. -/
theorem mulVec_le_supportFBar (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    {X0 : TubePolytope n n_x q} (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ X0.halfspaceSet) :
    (sys.F + sys.G * K) *ᵥ x ≤ supportFBar sys X0 K :=
  fun i ↦ le_supportFBar sys hX0 K hx i

/-- Attainment of `supportFBar sys X0 K i` on `X0.halfspaceSet`. -/
theorem exists_mem_achieving_supportFBar (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    {X0 : TubePolytope n n_x q} (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n_c) :
    ∃ x ∈ X0.halfspaceSet, ((sys.F + sys.G * K) *ᵥ x) i = supportFBar sys X0 K i := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ ((sys.F + sys.G * K) *ᵥ x) i) := by
    change Continuous fun x : Fin n → ℝ ↦ ∑ j : Fin n, (sys.F + sys.G * K) i j * x j; fun_prop
  obtain ⟨x_opt, hx_opt, hmax⟩ :=
    (X0.isCompact_halfspaceSet hX0).exists_isMaxOn X0.halfspaceSet_nonempty hcont.continuousOn
  refine ⟨x_opt, hx_opt, le_antisymm (le_supportFBar sys hX0 K hx_opt i) ?_⟩
  refine csSup_le (X0.halfspaceSet_nonempty.image _) ?_; rintro _ ⟨x, hx, rfl⟩; exact hmax hx

/-- Supremum characterization of `supportFBar sys X0 K i`. -/
theorem forall_mem_halfspaceSet_le_iff_supportFBar_le
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin n_c) (c : ℝ) :
    (∀ x ∈ X0.halfspaceSet, ((sys.F + sys.G * K) *ᵥ x) i ≤ c) ↔ supportFBar sys X0 K i ≤ c := by
  refine ⟨fun h ↦ csSup_le (X0.halfspaceSet_nonempty.image _) ?_,
    fun hc x hx ↦ (le_supportFBar sys hX0 K hx i).trans hc⟩
  rintro _ ⟨x, hx, rfl⟩; exact h x hx

/-- Nonnegativity of `supportFBar sys X0 K i` under `X0.IsValidPolytope`. -/
theorem supportFBar_nonneg (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    {X0 : TubePolytope n n_x q} (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin n_c) : 0 ≤ supportFBar sys X0 K i := by
  simpa using le_supportFBar sys hX0 K X0.zero_mem_halfspaceSet i

/-- Pointwise upper bound by `supportWBar` over compact `sys.disturbanceSet`. -/
theorem le_supportWBar {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    (hw_comp : IsCompact sys.disturbanceSet) (X0 : TubePolytope n n_x q)
    {w : Fin n → ℝ} (hw : w ∈ sys.disturbanceSet) (j : Fin n_x) :
    (X0.H_x *ᵥ w) j ≤ supportWBar sys X0 j :=
  le_csSup (bddAbove_supportWBar_image hw_comp X0 j) ⟨w, hw, rfl⟩

/-- Vector upper bound `X0.H_x *ᵥ w ≤ supportWBar sys X0` on compact `sys.disturbanceSet`. -/
theorem mulVec_le_supportWBar {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    (hw_comp : IsCompact sys.disturbanceSet) (X0 : TubePolytope n n_x q)
    {w : Fin n → ℝ} (hw : w ∈ sys.disturbanceSet) : X0.H_x *ᵥ w ≤ supportWBar sys X0 :=
  fun j ↦ le_supportWBar hw_comp X0 hw j

/-- Attainment of `supportWBar sys X0 j` on nonempty compact `sys.disturbanceSet`. -/
theorem exists_mem_achieving_supportWBar {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (X0 : TubePolytope n n_x q) (j : Fin n_x) :
    ∃ w ∈ sys.disturbanceSet, (X0.H_x *ᵥ w) j = supportWBar sys X0 j := by
  have hcont : Continuous (fun w : Fin n → ℝ ↦ (X0.H_x *ᵥ w) j) := by
    change Continuous fun w : Fin n → ℝ ↦ ∑ k : Fin n, X0.H_x j k * w k; fun_prop
  obtain ⟨w_opt, hw_opt, hmax⟩ := hw_comp.exists_isMaxOn hw_ne hcont.continuousOn
  refine ⟨w_opt, hw_opt, le_antisymm (le_supportWBar hw_comp X0 hw_opt j) ?_⟩
  refine csSup_le (hw_ne.image _) ?_; rintro _ ⟨w, hw, rfl⟩; exact hmax hw

/-- Supremum characterization of `supportWBar sys X0 j` on nonempty compact `sys.disturbanceSet`. -/
theorem forall_mem_disturbanceSet_le_iff_supportWBar_le
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} (hw_ne : sys.disturbanceSet.Nonempty)
    (hw_comp : IsCompact sys.disturbanceSet) (X0 : TubePolytope n n_x q) (j : Fin n_x) (c : ℝ) :
    (∀ w ∈ sys.disturbanceSet, (X0.H_x *ᵥ w) j ≤ c) ↔ supportWBar sys X0 j ≤ c := by
  refine ⟨fun h ↦ csSup_le (hw_ne.image _) ?_,
    fun hc w hw ↦ (le_supportWBar hw_comp X0 hw j).trans hc⟩
  rintro _ ⟨w, hw, rfl⟩; exact h w hw

/-- Nonnegativity of `supportWBar sys X0 j` when `0 ∈ sys.disturbanceSet` and compact. -/
theorem supportWBar_nonneg {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    (hw0 : (0 : Fin n → ℝ) ∈ sys.disturbanceSet) (hw_comp : IsCompact sys.disturbanceSet)
    (X0 : TubePolytope n n_x q) (j : Fin n_x) : 0 ≤ supportWBar sys X0 j := by
  simpa using le_supportWBar hw_comp X0 hw0 j

/-- Upper bound `supportFBar sys X0 K i ≤ maxSupportFBar sys X0 K` for all `i : Fin n_c`. -/
theorem supportFBar_le_maxSupportFBar (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin n_c) :
    supportFBar sys X0 K i ≤ maxSupportFBar sys X0 K :=
  le_csSup (Set.finite_range (supportFBar sys X0 K)).bddAbove (Set.mem_range_self i)

/-- **Strict positivity of `maxSupportFBar`**: if `0 < n`, `X0.IsValidPolytope`, and
`sys.constraintSet` is compact, then `0 < maxSupportFBar sys X0 K`. -/
theorem maxSupportFBar_pos {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    {X0 : TubePolytope n n_x q} (hn : 0 < n) (hX0 : X0.IsValidPolytope)
    (hZ : IsCompact sys.constraintSet) (K : Matrix (Fin m) (Fin n) ℝ) :
    0 < maxSupportFBar sys X0 K := by
  let v : Fin n → ℝ := fun _ ↦ 1
  have hnot_nonpos : ¬ ((sys.F + sys.G * K) *ᵥ v ≤ 0) := by
    intro hle0
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hZ.isBounded
    let t : ℝ := max 0 C + 1
    have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
    have hmem : (t • v, t • (K *ᵥ v)) ∈ sys.constraintSet := fun i ↦ by
      have hlin : (sys.F *ᵥ (t • v) + sys.G *ᵥ (t • (K *ᵥ v))) i =
          t * ((sys.F + sys.G * K) *ᵥ v) i := by
        simp [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.mulVec_mulVec, mul_add]
      change (sys.F *ᵥ (t • v) + sys.G *ᵥ (t • (K *ᵥ v))) i ≤ 1
      rw [hlin]; linarith [mul_nonpos_of_nonneg_of_nonpos ht_nonneg (hle0 i)]
    have hnorm_v : ‖t • v‖ ≤ C := (le_max_left _ _).trans (hC _ hmem)
    have hcoord : |(t • v) ⟨0, hn⟩| ≤ ‖t • v‖ := norm_le_pi_norm (t • v) ⟨0, hn⟩
    simp only [Pi.smul_apply, smul_eq_mul, v, mul_one, abs_of_nonneg ht_nonneg] at hcoord
    dsimp [t] at hcoord; linarith [le_max_right 0 C]
  have hex_pos : ∃ i₀ : Fin n_c, 0 < ((sys.F + sys.G * K) *ᵥ v) i₀ := by
    rw [Pi.le_def] at hnot_nonpos; push Not at hnot_nonpos; exact hnot_nonpos
  obtain ⟨i₀, hi₀⟩ := hex_pos
  obtain ⟨ε, hε_pos, hε_mem⟩ := X0.exists_pos_smul_mem_halfspaceSet v
  have hpos_eps : 0 < ((sys.F + sys.G * K) *ᵥ (ε • v)) i₀ := by
    rw [Matrix.mulVec_smul]; exact mul_pos hε_pos hi₀
  exact hpos_eps.trans_le
    ((le_supportFBar sys hX0 K hε_mem i₀).trans (supportFBar_le_maxSupportFBar sys X0 K i₀))

end SupportMaxima

end Papers.arxiv_2202_02351
