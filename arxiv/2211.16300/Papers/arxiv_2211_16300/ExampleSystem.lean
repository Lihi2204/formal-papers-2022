module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2211_16300.HomotheticTube
public import Papers.arxiv_2211_16300.FlexibleTube
public import Papers.arxiv_2211_16300.PredictedIdentification
public import Papers.arxiv_2211_16300.StageCost
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6: Concrete 2D System, Assumptions 1–2, Multipliers, and Equation (8) Counterexample

This module formalizes the concrete two-dimensional uncertain linear system from Section 6
(Equation (47), `eq:ExampleSystem`, lines 586–617) of Anilkumar Parsi, Diyou Liu, Andrea
Iannelli, and Roy S. Smith, *"Dual adaptive MPC using an exact set-membership reformulation"*
(`arXiv:2211.16300v1`), using `Matrix.halfspacePolyhedron` and the dimension-parametric coordinate
hyperbox API (`hyperboxMatrix 2`, `hyperboxVertices 2`). It verifies positive definiteness of the
cost weights (`Q.PosDef`, `R.PosDef`), compactness/boundedness of the uncertainty and constraint
sets, Assumption 1 (`As:Feedback`, both `IsAsymptoticallyStabilizingGain` and
`Matrix.IsSchurStable`), Assumption 2 (`As:Hx`, contractive factor $\lambda_c = 141/200 < 1$),
right-invertibility of $B(\theta)$ across $\Theta_0$ (for the setpoint subspace condition,
Equation (12)), symbolic box LP dual multipliers and offline flexible-tube multipliers (with
asymmetric hyperbox vertex reconstruction `exampleVertexMap`), and a compiling counterexample on
the same 2D system demonstrating the subscript-$k$ discrepancy in Equation (8).

## Main declarations

* `Papers.arxiv_2211_16300.boxMatrix2`, `Papers.arxiv_2211_16300.unitBoxVertices2`,
  `Papers.arxiv_2211_16300.mem_boxHalfspacePolyhedron_iff_vecInfNorm_le`,
  `Papers.arxiv_2211_16300.isHTBasePolytope_boxMatrix2`: 2D $\ell_\infty$ box hyperplane matrix
  $H = [I_2; -I_2] = \mathrm{hyperboxMatrix}\ 2$, its unit corners
  $\mathrm{hyperboxVertices}\ 2\ \mathbf{1}_4$, and `IsHTBasePolytope`.
* `Papers.arxiv_2211_16300.exampleSystem`, `Papers.arxiv_2211_16300.exampleTheta0`,
  `Papers.arxiv_2211_16300.exampleW`, `Papers.arxiv_2211_16300.exampleConstraints`,
  `Papers.arxiv_2211_16300.exampleQ`, `Papers.arxiv_2211_16300.exampleR`,
  `Papers.arxiv_2211_16300.isValidCostWeights_exampleQR`,
  `Papers.arxiv_2211_16300.exampleThetaBar0`, `Papers.arxiv_2211_16300.exampleThetaStar`:
  concrete 2D uncertain linear system (Equation (47), `eq:ExampleSystem`), uncertainty sets
  $\Theta, \mathbb{W}$, constraint set $\mathbb{Z}$, valid cost matrices $Q, R$, compactness and
  boundedness results, initial estimate $\bar{\theta}_0$, and true parameter $\theta^*$.
* `Papers.arxiv_2211_16300.exampleFeedbackK`,
  `Papers.arxiv_2211_16300.isContractiveTubeMatrix_exampleSystem`,
  `Papers.arxiv_2211_16300.isAsymptoticallyStabilizingGain_exampleSystem`,
  `Papers.arxiv_2211_16300.isSchurStable_exampleSystem_closedLoopA`,
  `Papers.arxiv_2211_16300.exampleBRight`,
  `Papers.arxiv_2211_16300.exampleSystem_systemB_mul_rightInverse`: verification of
  Assumptions 1 and 2 and uniform right-invertibility of $B(\theta)$ on $\Theta_0$.
* `Papers.arxiv_2211_16300.boxDualMultiplier`, `Papers.arxiv_2211_16300.exampleHTLambdaN`,
  `Papers.arxiv_2211_16300.satisfiesHTTerminalConstraints_exampleSystem`,
  `Papers.arxiv_2211_16300.exampleFTLambda1`,
  `Papers.arxiv_2211_16300.boxFTPropagationMultiplier`,
  `Papers.arxiv_2211_16300.exampleVertexMap`,
  `Papers.arxiv_2211_16300.exampleTheta_eq_convexHull`,
  `Papers.arxiv_2211_16300.exampleFTLambda2`,
  `Papers.arxiv_2211_16300.satisfiesFTTerminalConstraints_exampleSystem`: symbolic box dual
  multipliers, asymmetric hyperbox vertex map `hyperboxVertices 2`, and offline HT/FT terminal and
  multiplier verifications.
* `Papers.arxiv_2211_16300.example_eq8_literalResidualVec_counterexample`: compiling
  counterexample on `exampleSystem` showing that the literal subscript-$k$ formula in Equation (8)
  excludes $\theta^*$, whereas `residualVec` satisfies Equation (7).

## Source correspondence

* Section 6, `eq:ExampleSystem` (Equation (47)) and lines 586–617:
  `boxMatrix2`, `unitBoxVertices2`, `isHTBasePolytope_boxMatrix2`, `exampleSystem`,
  `exampleTheta0`, `exampleW`, `exampleConstraints`, `exampleQ`, `exampleR`,
  `isValidCostWeights_exampleQR`, `exampleThetaBar0`, `exampleThetaStar`.
* Section 3.2 Assumption 1 (`As:Feedback`), Equation (12) (`eq:SetpointSubspace`), and
  Section 3.4 Assumption 2 (`As:Hx`): `exampleFeedbackK`, `isContractiveTubeMatrix_exampleSystem`,
  `isAsymptoticallyStabilizingGain_exampleSystem`, `isSchurStable_exampleSystem_closedLoopA`,
  `exampleBRight`, `exampleSystem_systemB_mul_rightInverse`,
  `exists_setpointSubspace_exampleSystem`.
* Section 3.3–3.4 HT & FT multipliers and vertex reconstruction: `boxDualMultiplier`,
  `exampleHTLambdaN`, `satisfiesHTTerminalConstraints_exampleSystem`, `exampleFTLambda1`,
  `isFeasibleFTConstraintMultiplier_exampleSystem`, `boxFTPropagationMultiplier`,
  `exampleVertexMap`, `exampleTheta_eq_convexHull`, `exampleFTLambda2`,
  `isFeasibleFTPropagationMultiplier_exampleSystem`, `satisfiesFTTerminalConstraints_exampleSystem`.
* Section 3.1, Equations (7)–(8) discrepancy witness:
  `exampleEq8InputSeq`, `exampleEq8StateSeq`, `example_eq8_literalResidualVec_counterexample`.

## Formalization notes

* `example_eq8_literalResidualVec_counterexample` provides a concrete compiling counterexample on
  the Section 6 system `exampleSystem` demonstrating that the literal subscript-$k$ residual formula
  $d_{i+1} := A_0 x_k + B_0 u_k - x_{i+1}$ in Equation (8) violates the polyhedral set equality in
  Equation (7) for $\tau = 2$, whereas the index-$i$ residual
  $d_{i+1} := A_0 x_i + B_0 u_i - x_{i+1}$ (`UncertainLinearSystem.residualVec`) satisfies it.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### 2D $\ell_\infty$ Box Polytope Infrastructure -/

/-- The $4 \times 2$ hyperplane matrix $H = \begin{bmatrix} I_2 \\ -I_2 \end{bmatrix}$ representing
2D $\ell_\infty$ boxes $\{x \in \mathbb{R}^2 \mid \|x\|_\infty \le c\}$, instantiated via
`hyperboxMatrix 2`. -/
def boxMatrix2 : Matrix (Fin 4) (Fin 2) ℝ :=
  hyperboxMatrix 2

theorem boxMatrix2_def : boxMatrix2 = hyperboxMatrix 2 := by rfl

@[simp, grind =]
theorem boxMatrix2_apply (r : Fin 4) (c : Fin 2) :
    boxMatrix2 r c = hyperboxMatrix 2 r c := by
  rfl

@[simp]
theorem boxMatrix2_mulVec_zero (x : Fin 2 → ℝ) :
    (boxMatrix2 *ᵥ x) 0 = x 0 :=
  hyperboxMatrix_mulVec_top 2 x 0

@[simp]
theorem boxMatrix2_mulVec_one (x : Fin 2 → ℝ) :
    (boxMatrix2 *ᵥ x) 1 = x 1 :=
  hyperboxMatrix_mulVec_top 2 x 1

@[simp]
theorem boxMatrix2_mulVec_two (x : Fin 2 → ℝ) :
    (boxMatrix2 *ᵥ x) 2 = -x 0 :=
  hyperboxMatrix_mulVec_bot 2 x 0

@[simp]
theorem boxMatrix2_mulVec_three (x : Fin 2 → ℝ) :
    (boxMatrix2 *ᵥ x) 3 = -x 1 :=
  hyperboxMatrix_mulVec_bot 2 x 1

/-- For any $x \in \mathbb{R}^2$ and bound $c \in \mathbb{R}$,
`boxMatrix2 *ᵥ x ≤ c • onesVec 4` holds if and only if $|x_0| \le c$ and $|x_1| \le c$. -/
theorem boxMatrix2_mulVec_le_iff (x : Fin 2 → ℝ) (c : ℝ) :
    boxMatrix2 *ᵥ x ≤ c • onesVec 4 ↔ |x 0| ≤ c ∧ |x 1| ≤ c := by
  rw [← Matrix.mem_halfspacePolyhedron_iff, boxMatrix2_def,
    mem_hyperboxMatrix_halfspacePolyhedron_iff, Fin.forall_fin_two]
  simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, ← abs_le]

/-- For any $x \in \mathbb{R}^2$ and $c \in \mathbb{R}$, $|x_0| \le c \wedge |x_1| \le c$ is
equivalent to `vecInfNorm x ≤ c`. -/
theorem vecInfNorm_fin2_le_iff (x : Fin 2 → ℝ) (c : ℝ) :
    vecInfNorm x ≤ c ↔ |x 0| ≤ c ∧ |x 1| ≤ c := by
  constructor
  · intro h
    exact ⟨le_trans (abs_apply_le_vecInfNorm x 0) h,
      le_trans (abs_apply_le_vecInfNorm x 1) h⟩
  · rintro ⟨h0, h1⟩
    have hc : 0 ≤ c := le_trans (abs_nonneg (x 0)) h0
    rw [vecInfNorm_le_iff hc, Fin.forall_fin_two]
    exact ⟨h0, h1⟩

/-- Membership in the box halfspace polyhedron `boxMatrix2.halfspacePolyhedron (c • onesVec 4)` is
equivalent to $\|x\|_\infty \le c$. -/
theorem mem_boxHalfspacePolyhedron_iff_vecInfNorm_le (x : Fin 2 → ℝ) (c : ℝ) :
    x ∈ boxMatrix2.halfspacePolyhedron (c • onesVec 4) ↔ vecInfNorm x ≤ c := by
  rw [Matrix.mem_halfspacePolyhedron_iff, boxMatrix2_mulVec_le_iff, vecInfNorm_fin2_le_iff]

/-- The four vertices of the 2D unit $\ell_\infty$ box $\{x \in \mathbb{R}^2 \mid \|x\|_\infty
\le 1\}$, instantiated via `hyperboxVertices 2 (onesVec 4)`. -/
def unitBoxVertices2 : Fin 4 → Fin 2 → ℝ :=
  hyperboxVertices 2 (onesVec 4)

theorem unitBoxVertices2_def : unitBoxVertices2 = hyperboxVertices 2 (onesVec 4) := by rfl

@[simp, grind =]
theorem unitBoxVertices2_apply (j : Fin 4) (i : Fin 2) :
    unitBoxVertices2 j i = hyperboxVertices 2 (onesVec 4) j i := by
  rfl

@[simp]
theorem unitBoxVertices2_zero : unitBoxVertices2 0 = ![1, 1] := by
  ext i
  fin_cases i <;> simp [unitBoxVertices2_apply, hyperboxVertices_apply]

@[simp]
theorem unitBoxVertices2_one : unitBoxVertices2 1 = ![-1, 1] := by
  ext i
  fin_cases i
  · change unitBoxVertices2 1 0 = -1
    rw [unitBoxVertices2_apply, hyperboxVertices_apply]
    have h0 : Nat.testBit (1 : Fin 4).val (0 : Fin 2).val = true := by decide
    simp only [h0, ↓reduceIte, onesVec_apply]
  · change unitBoxVertices2 1 1 = 1
    rw [unitBoxVertices2_apply, hyperboxVertices_apply]
    have h1 : Nat.testBit (1 : Fin 4).val (1 : Fin 2).val = false := by decide
    simp only [h1, Bool.false_eq_true, ↓reduceIte, onesVec_apply]

@[simp]
theorem unitBoxVertices2_two : unitBoxVertices2 2 = ![1, -1] := by
  ext i
  fin_cases i
  · change unitBoxVertices2 2 0 = 1
    rw [unitBoxVertices2_apply, hyperboxVertices_apply]
    have h0 : Nat.testBit (2 : Fin 4).val (0 : Fin 2).val = false := by decide
    simp only [h0, Bool.false_eq_true, ↓reduceIte, onesVec_apply]
  · change unitBoxVertices2 2 1 = -1
    rw [unitBoxVertices2_apply, hyperboxVertices_apply]
    have h1 : Nat.testBit (2 : Fin 4).val (1 : Fin 2).val = true := by decide
    simp only [h1, ↓reduceIte, onesVec_apply]

@[simp]
theorem unitBoxVertices2_three : unitBoxVertices2 3 = ![-1, -1] := by
  ext i
  fin_cases i
  · change unitBoxVertices2 3 0 = -1
    rw [unitBoxVertices2_apply, hyperboxVertices_apply]
    have h0 : Nat.testBit (3 : Fin 4).val (0 : Fin 2).val = true := by decide
    simp only [h0, ↓reduceIte, onesVec_apply]
  · change unitBoxVertices2 3 1 = -1
    rw [unitBoxVertices2_apply, hyperboxVertices_apply]
    have h1 : Nat.testBit (3 : Fin 4).val (1 : Fin 2).val = true := by decide
    simp only [h1, ↓reduceIte, onesVec_apply]

/-- The 2D $\ell_\infty$ box matrix `boxMatrix2` and its four corners `unitBoxVertices2` satisfy
`IsHTBasePolytope` (Equation (15)). -/
theorem isHTBasePolytope_boxMatrix2 : IsHTBasePolytope boxMatrix2 unitBoxVertices2 := by
  rw [isHTBasePolytope_def, boxMatrix2_def, unitBoxVertices2_def]
  simpa only [one_smul] using hyperboxMatrix_two_smul_onesVec_eq_convexHull zero_le_one

/-! ### Section 6 Concrete 2D Uncertain Linear System (Equation (47), `eq:ExampleSystem`) -/

/-- Nominal state matrix $A_0 = \begin{bmatrix} 0.9 & 0.5 \\ 0.2 & 0.8 \end{bmatrix}$ of the
Section 6 numerical example (Equation (47), `eq:ExampleSystem`). -/
noncomputable def exampleA0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 9 / 10 else 1 / 2)
    else (if j.val = 0 then 1 / 5 else 4 / 5)

@[simp, grind =]
theorem exampleA0_apply (i j : Fin 2) :
    exampleA0 i j =
      if i.val = 0 then (if j.val = 0 then 9 / 10 else 1 / 2)
      else (if j.val = 0 then 1 / 5 else 4 / 5) := by
  rfl

/-- First uncertainty basis state matrix $A_1 = \begin{bmatrix} 0.1 & 0 \\ 0 & 0.2 \end{bmatrix}$
of Equation (47) (`eq:ExampleSystem`). -/
noncomputable def exampleA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 / 10 else 0)
    else (if j.val = 0 then 0 else 1 / 5)

@[simp, grind =]
theorem exampleA1_apply (i j : Fin 2) :
    exampleA1 i j =
      if i.val = 0 then (if j.val = 0 then 1 / 10 else 0)
      else (if j.val = 0 then 0 else 1 / 5) := by
  rfl

/-- Second uncertainty basis state matrix $A_2 = 0_{2 \times 2}$ of Equation (47)
(`eq:ExampleSystem`). -/
def exampleA2 : Matrix (Fin 2) (Fin 2) ℝ := 0

@[simp]
theorem exampleA2_def : exampleA2 = 0 := by rfl

/-- Nominal input matrix $B_0 = \begin{bmatrix} 1 & 0.5 \\ 0.2 & 0.775 \end{bmatrix}$ of
Equation (47) (`eq:ExampleSystem`). -/
noncomputable def exampleB0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 1 / 2)
    else (if j.val = 0 then 1 / 5 else 31 / 40)

@[simp, grind =]
theorem exampleB0_apply (i j : Fin 2) :
    exampleB0 i j =
      if i.val = 0 then (if j.val = 0 then 1 else 1 / 2)
      else (if j.val = 0 then 1 / 5 else 31 / 40) := by
  rfl

/-- First uncertainty basis input matrix $B_1 = 0_{2 \times 2}$ of Equation (47)
(`eq:ExampleSystem`). -/
def exampleB1 : Matrix (Fin 2) (Fin 2) ℝ := 0

@[simp]
theorem exampleB1_def : exampleB1 = 0 := by rfl

/-- Second uncertainty basis input matrix
$B_2 = \begin{bmatrix} 0 & 0.2 \\ 0 & 0.35 \end{bmatrix}$ of Equation (47)
(`eq:ExampleSystem`). -/
noncomputable def exampleB2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 0 else 1 / 5)
    else (if j.val = 0 then 0 else 7 / 20)

@[simp, grind =]
theorem exampleB2_apply (i j : Fin 2) :
    exampleB2 i j =
      if i.val = 0 then (if j.val = 0 then 0 else 1 / 5)
      else (if j.val = 0 then 0 else 7 / 20) := by
  rfl

/-- The 2D uncertain linear system of Section 6 (Equation (47), `eq:ExampleSystem`) with $n = 2$
states, $m = 2$ inputs, and $p = 2$ uncertain parameters. -/
noncomputable def exampleSystem : UncertainLinearSystem 2 2 2 where
  A₀ := exampleA0
  A := fun i ↦ if i.val = 0 then exampleA1 else exampleA2
  B₀ := exampleB0
  B := fun i ↦ if i.val = 0 then exampleB1 else exampleB2

@[simp]
theorem exampleSystem_A₀ : exampleSystem.A₀ = exampleA0 := by rfl

@[simp]
theorem exampleSystem_B₀ : exampleSystem.B₀ = exampleB0 := by rfl

@[simp]
theorem exampleSystem_A (i : Fin 2) :
    exampleSystem.A i = if i.val = 0 then exampleA1 else exampleA2 := by
  rfl

@[simp]
theorem exampleSystem_B (i : Fin 2) :
    exampleSystem.B i = if i.val = 0 then exampleB1 else exampleB2 := by
  rfl

/-- Hyperplane matrix $H_\theta = H_{\mathrm{box},2}$ for the parameter uncertainty set $\Theta$
of Section 6. -/
def exampleHTheta : Matrix (Fin 4) (Fin 2) ℝ := boxMatrix2

theorem exampleHTheta_def : exampleHTheta = boxMatrix2 := by rfl

/-- Initial parameter bound vector $h_{\theta_0} = 1.2 \cdot \mathbf{1}_4$ of Section 6
(line 592). -/
noncomputable def examplehTheta0 : Fin 4 → ℝ := (6 / 5 : ℝ) • onesVec 4

theorem examplehTheta0_def : examplehTheta0 = (6 / 5 : ℝ) • onesVec 4 := by rfl

/-- The initial parameter uncertainty set
$\Theta = \{\theta \in \mathbb{R}^2 \mid \|\theta\|_\infty \le 1.2\}$ of Section 6 (line 592). -/
noncomputable def exampleTheta0 : Set (Fin 2 → ℝ) :=
  exampleHTheta.halfspacePolyhedron examplehTheta0

theorem exampleTheta0_def :
    exampleTheta0 = exampleHTheta.halfspacePolyhedron examplehTheta0 := by
  rfl

/-- Membership in `exampleTheta0` is equivalent to $\|\theta\|_\infty \le 1.2$. -/
theorem mem_exampleTheta0_iff (θ : Fin 2 → ℝ) :
    θ ∈ exampleTheta0 ↔ vecInfNorm θ ≤ 6 / 5 :=
  mem_boxHalfspacePolyhedron_iff_vecInfNorm_le θ (6 / 5)

/-- Hyperplane matrix $H_w = H_{\mathrm{box},2}$ for the disturbance set $\mathbb{W}$ of
Section 6. -/
def exampleHW : Matrix (Fin 4) (Fin 2) ℝ := boxMatrix2

theorem exampleHW_def : exampleHW = boxMatrix2 := by rfl

/-- Disturbance bound vector $h_w = 0.1 \cdot \mathbf{1}_4$ of Section 6 (line 599). -/
noncomputable def examplehW : Fin 4 → ℝ := (1 / 10 : ℝ) • onesVec 4

theorem examplehW_def : examplehW = (1 / 10 : ℝ) • onesVec 4 := by rfl

/-- The disturbance set $\mathbb{W} = \{w \in \mathbb{R}^2 \mid \|w\|_\infty \le 0.1\}$ of
Section 6 (line 599). -/
noncomputable def exampleW : Set (Fin 2 → ℝ) :=
  exampleHW.halfspacePolyhedron examplehW

theorem exampleW_def : exampleW = exampleHW.halfspacePolyhedron examplehW := by rfl

/-- Membership in `exampleW` is equivalent to $\|w\|_\infty \le 0.1$. -/
theorem mem_exampleW_iff (w : Fin 2 → ℝ) :
    w ∈ exampleW ↔ vecInfNorm w ≤ 1 / 10 :=
  mem_boxHalfspacePolyhedron_iff_vecInfNorm_le w (1 / 10)

/-- The disturbance support bound $\bar{w} = 0.1 \cdot \mathbf{1}_4$ satisfies `IsSupportBoundW`
for `exampleW` and `exampleHW`. -/
theorem isSupportBoundW_exampleW :
    IsSupportBoundW exampleW exampleHW examplehW := by
  rw [isSupportBoundW_def]
  intro w hw
  exact (Matrix.mem_halfspacePolyhedron_iff.mp hw)

/-- The joint state-input constraint set
$\mathbb{Z} = \{(x, u) \in \mathbb{R}^{2 \times 2} \mid \|x\|_\infty \le 3,\ \|u\|_\infty \le 2\}$
of Section 6 (lines 593–598), encoded in the canonical form $F x + G u \le \mathbf{1}_8$ of
Equation (6). -/
noncomputable def exampleConstraints : StateInputConstraints 2 2 8 where
  F := Matrix.of fun i j ↦
    if h : i.val < 4 then (1 / 3 : ℝ) * boxMatrix2 ⟨i.val, h⟩ j else 0
  G := Matrix.of fun i j ↦
    if h : i.val < 4 then 0 else (1 / 2 : ℝ) * boxMatrix2 ⟨i.val - 4, by omega⟩ j

@[simp]
theorem exampleConstraints_F_apply (i : Fin 8) (j : Fin 2) :
    exampleConstraints.F i j =
      if h : i.val < 4 then (1 / 3 : ℝ) * boxMatrix2 ⟨i.val, h⟩ j else 0 := by
  rfl

@[simp]
theorem exampleConstraints_G_apply (i : Fin 8) (j : Fin 2) :
    exampleConstraints.G i j =
      if h : i.val < 4 then 0 else (1 / 2 : ℝ) * boxMatrix2 ⟨i.val - 4, by omega⟩ j := by
  rfl

/-- Membership in `exampleConstraints.carrier` is equivalent to $\|x\|_\infty \le 3$ and
$\|u\|_\infty \le 2$ (Section 6, lines 593–598). -/
theorem mem_exampleConstraints_iff (x u : Fin 2 → ℝ) :
    (x, u) ∈ exampleConstraints.carrier ↔ vecInfNorm x ≤ 3 ∧ vecInfNorm u ≤ 2 := by
  rw [mem_stateInputConstraints_iff, vecInfNorm_fin2_le_iff, vecInfNorm_fin2_le_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    simp only [exampleConstraints_F_apply, exampleConstraints_G_apply, boxMatrix2_apply,
      hyperboxMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      onesVec_apply] at h0 h1 h2 h3 h4 h5 h6 h7
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
      ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hu0, hu1⟩⟩ i
    rw [abs_le] at hx0 hx1 hu0 hu1
    fin_cases i <;>
      simp only [exampleConstraints_F_apply, exampleConstraints_G_apply, boxMatrix2_apply,
        hyperboxMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
        onesVec_apply] <;>
      norm_num <;>
      linarith

/-- State cost weight matrix $Q = 4 I_2$ of Section 6 (line 599). -/
def exampleQ : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem exampleQ_def : exampleQ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Input cost weight matrix $R = I_2$ of Section 6 (line 599). -/
def exampleR : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem exampleR_def : exampleR = 1 := by rfl

/-- The tracking cost weight matrices $Q = 4 I_2$ and $R = I_2$ are positive definite,
satisfying `IsValidCostWeights` (Section 2, Equation (5), and Section 6, line 599). -/
theorem isValidCostWeights_exampleQR : IsValidCostWeights exampleQ exampleR := by
  rw [isValidCostWeights_def, exampleQ_def, exampleR_def]
  exact ⟨Matrix.PosDef.smul Matrix.PosDef.one (by norm_num), Matrix.PosDef.one⟩

/-- The Section 6 disturbance box `exampleW` is metrically bounded. -/
theorem isBounded_exampleW : Bornology.IsBounded exampleW := by
  rw [exampleW_def, exampleHW_def, boxMatrix2_def]
  exact isBounded_hyperboxMatrix_halfspacePolyhedron 2 examplehW

/-- The Section 6 disturbance box `exampleW` is compact. -/
theorem isCompact_exampleW : IsCompact exampleW := by
  rw [exampleW_def, exampleHW_def, boxMatrix2_def]
  exact isCompact_hyperboxMatrix_halfspacePolyhedron 2 examplehW

/-- The Section 6 joint state-input constraint set `exampleConstraints.carrier` is metrically
bounded. -/
theorem isBounded_exampleConstraints : Bornology.IsBounded exampleConstraints.carrier := by
  refine (Metric.isBounded_iff_subset_closedBall (c := (0 : (Fin 2 → ℝ) × (Fin 2 → ℝ)))).mpr
    ⟨3, fun xu hxu ↦ ?_⟩
  rcases (mem_exampleConstraints_iff xu.1 xu.2).mp hxu with ⟨hx, hu⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  rw [vecInfNorm_def] at hx hu
  exact ⟨hx, le_trans hu (by norm_num)⟩

/-- The Section 6 joint state-input constraint set `exampleConstraints.carrier` is compact
(Equation (6) and Section 6, lines 593–598). -/
theorem isCompact_exampleConstraints : IsCompact exampleConstraints.carrier :=
  (isCompact_stateInputConstraints_iff_isBounded exampleConstraints).mpr
    isBounded_exampleConstraints

/-- The Section 6 initial parameter uncertainty box `exampleTheta0` is metrically bounded. -/
theorem isBounded_exampleTheta0 : Bornology.IsBounded exampleTheta0 := by
  rw [exampleTheta0_def, exampleHTheta_def, boxMatrix2_def]
  exact isBounded_hyperboxMatrix_halfspacePolyhedron 2 examplehTheta0

/-- The Section 6 initial parameter uncertainty box `exampleTheta0` is compact. -/
theorem isCompact_exampleTheta0 : IsCompact exampleTheta0 := by
  rw [exampleTheta0_def, exampleHTheta_def, boxMatrix2_def]
  exact isCompact_hyperboxMatrix_halfspacePolyhedron 2 examplehTheta0

/-- Initial point parameter estimate $\bar{\theta}_0 = [0.1, 0.1]^\top$ of Section 6 (line 601). -/
noncomputable def exampleThetaBar0 : Fin 2 → ℝ := ![1 / 10, 1 / 10]

theorem exampleThetaBar0_def : exampleThetaBar0 = ![1 / 10, 1 / 10] := by rfl

/-- True parameter realization $\theta^* = [-1.16, 0.96]^\top$ shown in Figure 2 of Section 6
(line 617). -/
noncomputable def exampleThetaStar : Fin 2 → ℝ := ![-29 / 25, 24 / 25]

theorem exampleThetaStar_def : exampleThetaStar = ![-29 / 25, 24 / 25] := by rfl

/-- The initial parameter estimate $\bar{\theta}_0 = [0.1, 0.1]^\top$ belongs to $\Theta$. -/
theorem exampleThetaBar0_mem_exampleTheta0 : exampleThetaBar0 ∈ exampleTheta0 := by
  rw [mem_exampleTheta0_iff, vecInfNorm_fin2_le_iff, exampleThetaBar0_def]
  norm_num

/-- The true parameter $\theta^* = [-1.16, 0.96]^\top$ belongs to $\Theta$. -/
theorem exampleThetaStar_mem_exampleTheta0 : exampleThetaStar ∈ exampleTheta0 := by
  rw [mem_exampleTheta0_iff, vecInfNorm_fin2_le_iff, exampleThetaStar_def]
  norm_num

/-! ### Verification of Assumptions 1 and 2 and Input Right-Invertibility -/

/-- Stabilizing linear state-feedback gain $K = \begin{bmatrix} -0.9 & 0 \\ 0 & -1 \end{bmatrix}$
for the 2D Section 6 system `exampleSystem`. -/
noncomputable def exampleFeedbackK : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then -9 / 10 else 0)
    else (if j.val = 0 then 0 else -1)

@[simp, grind =]
theorem exampleFeedbackK_apply (i j : Fin 2) :
    exampleFeedbackK i j =
      if i.val = 0 then (if j.val = 0 then -9 / 10 else 0)
      else (if j.val = 0 then 0 else -1) := by
  rfl

/-- Closed-form entries of the closed-loop state matrix
$A_{\mathrm{cl}}(\theta) = A(\theta) + B(\theta) K$ on `exampleSystem` under
`exampleFeedbackK`. -/
theorem exampleSystem_closedLoopA_apply (θ : Fin 2 → ℝ) :
    exampleSystem.closedLoopA exampleFeedbackK θ 0 0 = (1 / 10 : ℝ) * θ 0 ∧
    exampleSystem.closedLoopA exampleFeedbackK θ 0 1 = -(1 / 5 : ℝ) * θ 1 ∧
    exampleSystem.closedLoopA exampleFeedbackK θ 1 0 = 1 / 50 ∧
    exampleSystem.closedLoopA exampleFeedbackK θ 1 1 =
      1 / 40 + (1 / 5 : ℝ) * θ 0 - (7 / 20 : ℝ) * θ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [UncertainLinearSystem.closedLoopA_def, UncertainLinearSystem.systemA_def,
      UncertainLinearSystem.systemB_def, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- **Verification of Assumption 2 (`As:Hx`, Equation (26)) on Section 6**:
On the 2D uncertain linear system `exampleSystem` with parameter uncertainty box
$\Theta = \{\theta \in \mathbb{R}^2 \mid \|\theta\|_\infty \le 1.2\}$, feedback gain
`exampleFeedbackK`, and tube matrix `boxMatrix2`, the closed-loop system is contractive with factor
$\lambda_c = \frac{141}{200} = 0.705 \in [0, 1)$. -/
theorem isContractiveTubeMatrix_exampleSystem :
    IsContractiveTubeMatrix exampleSystem exampleTheta0 exampleFeedbackK boxMatrix2
      (141 / 200) := by
  rw [isContractiveTubeMatrix_def]
  refine ⟨by norm_num, by norm_num, fun θ hθ x hx ↦ ?_⟩
  rw [exampleTheta0_def, exampleHTheta_def, examplehTheta0_def,
    Matrix.mem_halfspacePolyhedron_iff, boxMatrix2_mulVec_le_iff] at hθ
  have hx1 : boxMatrix2 *ᵥ x ≤ (1 : ℝ) • onesVec 4 := by simpa using hx
  rw [boxMatrix2_mulVec_le_iff] at hx1 ⊢
  rw [← exampleSystem.closedLoopA_mulVec exampleFeedbackK θ x]
  rcases hθ with ⟨hθ0, hθ1⟩
  rcases hx1 with ⟨hx0, hx1⟩
  rcases exampleSystem_closedLoopA_apply θ with ⟨ha00, ha01, ha10, ha11⟩
  have hrow0 : (exampleSystem.closedLoopA exampleFeedbackK θ *ᵥ x) 0 =
      (1 / 10 : ℝ) * θ 0 * x 0 + (-(1 / 5 : ℝ) * θ 1) * x 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha00, ha01]
  have hrow1 : (exampleSystem.closedLoopA exampleFeedbackK θ *ᵥ x) 1 =
      (1 / 50 : ℝ) * x 0 + (1 / 40 + (1 / 5 : ℝ) * θ 0 - (7 / 20 : ℝ) * θ 1) * x 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha10, ha11]
  rw [hrow0, hrow1]
  rw [abs_le] at hθ0 hθ1 hx0 hx1
  constructor
  · have h_tri :
        |(1 / 10 : ℝ) * θ 0 * x 0 + -(1 / 5 : ℝ) * θ 1 * x 1| ≤
          |(1 / 10 : ℝ) * θ 0| * |x 0| + |-(1 / 5 : ℝ) * θ 1| * |x 1| := by
      simpa [abs_mul] using
        abs_add_le ((1 / 10 : ℝ) * θ 0 * x 0) (-(1 / 5 : ℝ) * θ 1 * x 1)
    have h_t0 : |(1 / 10 : ℝ) * θ 0| ≤ 3 / 25 := by
      rw [abs_le]; constructor <;> linarith
    have h_t1 : |-(1 / 5 : ℝ) * θ 1| ≤ 6 / 25 := by
      rw [abs_le]; constructor <;> linarith
    have hx0_abs : |x 0| ≤ 1 := abs_le.mpr hx0
    have hx1_abs : |x 1| ≤ 1 := abs_le.mpr hx1
    have h_p0 : |(1 / 10 : ℝ) * θ 0| * |x 0| ≤ (3 / 25) * 1 :=
      mul_le_mul h_t0 hx0_abs (abs_nonneg _) (by norm_num)
    have h_p1 : |-(1 / 5 : ℝ) * θ 1| * |x 1| ≤ (6 / 25) * 1 :=
      mul_le_mul h_t1 hx1_abs (abs_nonneg _) (by norm_num)
    linarith
  · have h_tri :
        |(1 / 50 : ℝ) * x 0 + (1 / 40 + (1 / 5 : ℝ) * θ 0 - (7 / 20 : ℝ) * θ 1) * x 1| ≤
          |(1 / 50 : ℝ) * x 0| +
            |1 / 40 + (1 / 5 : ℝ) * θ 0 - (7 / 20 : ℝ) * θ 1| * |x 1| := by
      simpa [abs_mul] using
        abs_add_le ((1 / 50 : ℝ) * x 0)
          ((1 / 40 + (1 / 5 : ℝ) * θ 0 - (7 / 20 : ℝ) * θ 1) * x 1)
    have h_c0 : |(1 / 50 : ℝ) * x 0| ≤ 1 / 50 := by
      rw [abs_le]; constructor <;> linarith
    have h_c1 : |1 / 40 + (1 / 5 : ℝ) * θ 0 - (7 / 20 : ℝ) * θ 1| ≤ 137 / 200 := by
      rw [abs_le]; constructor <;> linarith
    have hx1_abs : |x 1| ≤ 1 := abs_le.mpr hx1
    have h_p1 :
        |1 / 40 + (1 / 5 : ℝ) * θ 0 - (7 / 20 : ℝ) * θ 1| * |x 1| ≤ (137 / 200) * 1 :=
      mul_le_mul h_c1 hx1_abs (abs_nonneg _) (by norm_num)
    linarith

/-- **Verification of Assumption 1 (`As:Feedback`) on Section 6**:
The feedback gain `exampleFeedbackK` asymptotically stabilizes `exampleSystem` across the entire
parameter uncertainty box $\Theta = \{\theta \in \mathbb{R}^2 \mid \|\theta\|_\infty \le 1.2\}$. -/
theorem isAsymptoticallyStabilizingGain_exampleSystem :
    IsAsymptoticallyStabilizingGain exampleSystem exampleTheta0 exampleFeedbackK := by
  rw [isAsymptoticallyStabilizingGain_def]
  intro θ hθ x₀
  rw [tendsto_pi_nhds]
  intro i
  let M : ℝ := max (|x₀ 0|) (|x₀ 1|)
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (x₀ 0)) (le_max_left _ _)
  have h_bound : ∀ k : ℕ,
      ‖((exampleSystem.closedLoopA exampleFeedbackK θ ^ k) *ᵥ x₀) i‖ ≤
        (141 / 200 : ℝ) ^ k * M := by
    intro k
    by_cases hM0 : M = 0
    · have hx0 : x₀ = 0 := by
        ext j
        fin_cases j
        · have h0 : |x₀ 0| ≤ 0 := by linarith [le_max_left (|x₀ 0|) (|x₀ 1|)]
          exact abs_nonpos_iff.mp h0
        · have h1 : |x₀ 1| ≤ 0 := by linarith [le_max_right (|x₀ 0|) (|x₀ 1|)]
          exact abs_nonpos_iff.mp h1
      simp [hx0, hM0]
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      let y : Fin 2 → ℝ := M⁻¹ • x₀
      have hy1 : boxMatrix2 *ᵥ y ≤ (1 : ℝ) • onesVec 4 := by
        rw [boxMatrix2_mulVec_le_iff]
        constructor
        · dsimp [y]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_le_iff₀ hM_pos, mul_one]
          exact le_max_left _ _
        · dsimp [y]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_le_iff₀ hM_pos, mul_one]
          exact le_max_right _ _
      have h_pow :=
        contractive_closedLoopA_pow_mulVec isContractiveTubeMatrix_exampleSystem
          hθ zero_le_one hy1 k
      rw [mul_one, boxMatrix2_mulVec_le_iff] at h_pow
      have h_scale :
          (exampleSystem.closedLoopA exampleFeedbackK θ ^ k) *ᵥ x₀ =
            M • ((exampleSystem.closedLoopA exampleFeedbackK θ ^ k) *ᵥ y) := by
        dsimp [y]
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hM_ne, one_smul]
      rw [h_scale, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hM_pos, mul_comm M]
      fin_cases i
      · exact mul_le_mul_of_nonneg_right h_pow.1 (le_of_lt hM_pos)
      · exact mul_le_mul_of_nonneg_right h_pow.2 (le_of_lt hM_pos)
  have h_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ (141 / 200 : ℝ) ^ k * M) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 141 / 200)
        (by norm_num : (141 / 200 : ℝ) < 1)).mul_const M
  exact squeeze_zero_norm h_bound h_tendsto

/-- Schur stability (`Matrix.IsSchurStable`) of $A_{\mathrm{cl}}(\theta)$ for every
$\theta \in \Theta_0$, deduced from `isAsymptoticallyStabilizingGain_exampleSystem`. -/
theorem isSchurStable_exampleSystem_closedLoopA :
    ∀ θ ∈ exampleTheta0, (exampleSystem.closedLoopA exampleFeedbackK θ).IsSchurStable :=
  (isAsymptoticallyStabilizingGain_iff_forall_isSchurStable
    exampleSystem exampleTheta0 exampleFeedbackK).mp
    isAsymptoticallyStabilizingGain_exampleSystem

/-- Explicit right inverse of `exampleSystem.systemB θ` using its adjugate divided by the
determinant $\det B(\theta) = 0.675 + 0.31 \theta_2$. -/
noncomputable def exampleBRight (θ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let det : ℝ := 27 / 40 + (31 / 100 : ℝ) * θ 1
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then (31 / 40 + (7 / 20 : ℝ) * θ 1) / det
      else -(1 / 2 + (1 / 5 : ℝ) * θ 1) / det
    else
      if j.val = 0 then -(1 / 5 : ℝ) / det
      else 1 / det

@[simp, grind =]
theorem exampleBRight_apply (θ : Fin 2 → ℝ) (i j : Fin 2) :
    exampleBRight θ i j =
      if i.val = 0 then
        if j.val = 0 then (31 / 40 + (7 / 20 : ℝ) * θ 1) / (27 / 40 + (31 / 100 : ℝ) * θ 1)
        else -(1 / 2 + (1 / 5 : ℝ) * θ 1) / (27 / 40 + (31 / 100 : ℝ) * θ 1)
      else
        if j.val = 0 then -(1 / 5 : ℝ) / (27 / 40 + (31 / 100 : ℝ) * θ 1)
        else 1 / (27 / 40 + (31 / 100 : ℝ) * θ 1) := by
  rfl

/-- For every $\theta \in \Theta_0 = \{\theta \mid \|\theta\|_\infty \le 1.2\}$, the determinant
$\det B(\theta) = \frac{27}{40} + \frac{31}{100} \theta_2 \ge \frac{303}{1000} > 0$. -/
theorem exampleSystem_systemB_det_pos {θ : Fin 2 → ℝ} (hθ : θ ∈ exampleTheta0) :
    0 < 27 / 40 + (31 / 100 : ℝ) * θ 1 := by
  rw [mem_exampleTheta0_iff, vecInfNorm_fin2_le_iff] at hθ
  linarith [(abs_le.mp hθ.2).1]

/-- For every $\theta \in \Theta_0$, `exampleBRight θ` is an exact right inverse of
`exampleSystem.systemB θ` ($B(\theta) B_{\mathrm{right}}(\theta) = I_2$). -/
theorem exampleSystem_systemB_mul_rightInverse {θ : Fin 2 → ℝ} (hθ : θ ∈ exampleTheta0) :
    exampleSystem.systemB θ * exampleBRight θ = 1 := by
  have hdet_ne : 27 / 40 + (31 / 100 : ℝ) * θ 1 ≠ 0 :=
    ne_of_gt (exampleSystem_systemB_det_pos hθ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [UncertainLinearSystem.systemB_def, exampleSystem_B₀, exampleSystem_B,
        exampleB0_apply, exampleB1_def, exampleB2_apply, exampleBRight_apply,
        Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        Fin.mk.injEq, Nat.one_ne_zero, Nat.zero_ne_one, ↓reduceIte,
        mul_zero, add_zero, zero_add]
      field_simp [hdet_ne]
      rw [div_eq_iff (by linarith [exampleSystem_systemB_det_pos hθ])]
      ring

/-- Verification of the setpoint subspace rank condition (Equation (12), `eq:SetpointSubspace`)
on `exampleSystem` for every $\bar{\theta} \in \Theta_0$ via
`exists_setpointSubspace_of_rightInverse`. -/
theorem exists_setpointSubspace_exampleSystem {θ_bar : Fin 2 → ℝ} (hθ : θ_bar ∈ exampleTheta0)
    (N k : ℕ) (r : ℕ → Fin 2 → ℝ) :
    ∃ u_bar : Fin (N + 1) → Fin 2 → ℝ,
      SatisfiesSetpointSubspace exampleSystem θ_bar N k r u_bar :=
  exists_setpointSubspace_of_rightInverse exampleSystem θ_bar N k r
    (exampleSystem_systemB_mul_rightInverse hθ)

/-! ### Symbolic Box LP Dual Multipliers and Offline FT Multipliers -/

/-- The state-input constraint support bound $\bar{f} = \frac{1}{2} \mathbf{1}_8$ satisfies
`IsSupportBoundF` for `exampleConstraints`, `exampleFeedbackK`, and `boxMatrix2`. -/
theorem isSupportBoundF_exampleSystem :
    IsSupportBoundF exampleConstraints exampleFeedbackK boxMatrix2 ((1 / 2 : ℝ) • onesVec 8) := by
  rw [isSupportBoundF_def]
  intro x hx
  have hx1 : boxMatrix2 *ᵥ x ≤ (1 : ℝ) • onesVec 4 := by simpa using hx
  rw [boxMatrix2_mulVec_le_iff] at hx1
  rcases hx1 with ⟨hx0, hx1⟩
  rw [abs_le] at hx0 hx1
  intro i
  fin_cases i <;>
    simp only [exampleConstraints_F_apply, exampleConstraints_G_apply, exampleFeedbackK_apply,
      boxMatrix2_apply, hyperboxMatrix_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] <;>
    norm_num <;>
    linarith

/-- Canonical nonnegative dual multiplier $\Lambda(M) \in \mathbb{R}^{r \times 4}$ factoring any
$r \times 2$ matrix $M$ through `boxMatrix2` ($H = [I_2; -I_2]$) by splitting each column into its
positive part $\max(M_{i,s}, 0)$ and negative part $\max(-M_{i,s}, 0)$. -/
noncomputable def boxDualMultiplier {r : ℕ} (M : Matrix (Fin r) (Fin 2) ℝ) :
    Matrix (Fin r) (Fin 4) ℝ :=
  Matrix.of fun i c ↦
    if c.val = 0 then max (M i 0) 0
    else if c.val = 1 then max (M i 1) 0
    else if c.val = 2 then max (-M i 0) 0
    else max (-M i 1) 0

@[simp, grind =]
theorem boxDualMultiplier_apply {r : ℕ} (M : Matrix (Fin r) (Fin 2) ℝ)
    (i : Fin r) (c : Fin 4) :
    boxDualMultiplier M i c =
      if c.val = 0 then max (M i 0) 0
      else if c.val = 1 then max (M i 1) 0
      else if c.val = 2 then max (-M i 0) 0
      else max (-M i 1) 0 := by
  rfl

theorem boxDualMultiplier_nonneg {r : ℕ} (M : Matrix (Fin r) (Fin 2) ℝ)
    (i : Fin r) (c : Fin 4) :
    0 ≤ boxDualMultiplier M i c := by
  rw [boxDualMultiplier_apply]
  split_ifs <;> exact le_max_right _ 0

private theorem max_sub_max_neg (y : ℝ) : max y 0 - max (-y) 0 = y := by
  rcases le_total y 0 with hy | hy
  · have hny : 0 ≤ -y := by linarith
    rw [max_eq_right hy, max_eq_left hny]
    ring
  · have hny : -y ≤ 0 := by linarith
    rw [max_eq_left hy, max_eq_right hny]
    ring

private theorem max_add_max_neg (y : ℝ) : max y 0 + max (-y) 0 = |y| := by
  rcases le_total y 0 with hy | hy
  · have hny : 0 ≤ -y := by linarith
    rw [max_eq_right hy, max_eq_left hny, abs_of_nonpos hy]
    ring
  · have hny : -y ≤ 0 := by linarith
    rw [max_eq_left hy, max_eq_right hny, abs_of_nonneg hy]
    ring

@[simp]
theorem boxDualMultiplier_mul_boxMatrix2 {r : ℕ} (M : Matrix (Fin r) (Fin 2) ℝ) :
    boxDualMultiplier M * boxMatrix2 = M := by
  ext i s
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases s
  · simp only [Fin.zero_eta, boxDualMultiplier_apply, boxMatrix2_apply, hyperboxMatrix_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    exact max_sub_max_neg (M i 0)
  · simp only [Fin.mk_one, boxDualMultiplier_apply, boxMatrix2_apply, hyperboxMatrix_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    exact max_sub_max_neg (M i 1)

@[simp]
theorem boxDualMultiplier_mulVec_smul_onesVec {r : ℕ} (M : Matrix (Fin r) (Fin 2) ℝ)
    (c : ℝ) (i : Fin r) :
    (boxDualMultiplier M *ᵥ (c • onesVec 4)) i = c * (|M i 0| + |M i 1|) := by
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, boxDualMultiplier_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte,
    Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  calc
    max (M i 0) 0 * c + max (M i 1) 0 * c + max (-M i 0) 0 * c + max (-M i 1) 0 * c =
        c * ((max (M i 0) 0 + max (-M i 0) 0) + (max (M i 1) 0 + max (-M i 1) 0)) := by ring
    _ = c * (|M i 0| + |M i 1|) := by rw [max_add_max_neg, max_add_max_neg]

/-- Terminal dual multiplier $\Lambda_N^{H,j}$ for `exampleSystem` at center $z_N = 0$, scaling
$\alpha_N = 1/2$, and feedforward $v_N = 0$. -/
noncomputable def exampleHTLambdaN (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  boxDualMultiplier
    (boxMatrix2 * htVertexD exampleSystem exampleFeedbackK unitBoxVertices2 0 (1 / 2) 0 0 j)

theorem exampleHTLambdaN_def (j : Fin 4) :
    exampleHTLambdaN j =
      boxDualMultiplier
        (boxMatrix2 * htVertexD exampleSystem exampleFeedbackK unitBoxVertices2 0 (1 / 2) 0 0 j)
          := by
  rfl

/-- Verification of the Homothetic Tube terminal constraints (`SatisfiesHTTerminalConstraints`,
Equation (24)) on the 2D Section 6 system `exampleSystem` at $z_N = 0$, $\alpha_N = 1/2$,
$v_N = 0$. -/
theorem satisfiesHTTerminalConstraints_exampleSystem :
    SatisfiesHTTerminalConstraints exampleSystem exampleConstraints exampleFeedbackK
      boxMatrix2 unitBoxVertices2 ((1 / 2 : ℝ) • onesVec 8) examplehW
      exampleHTheta examplehTheta0 0 (1 / 2) 0 exampleHTLambdaN := by
  rw [satisfiesHTTerminalConstraints_def]
  refine ⟨by norm_num, fun j i s ↦ boxDualMultiplier_nonneg _ i s, ?_, ?_, fun j ↦ ?_⟩
  · intro s
    simp [onesVec_apply]
    norm_num
  · intro j i
    have hb11 : Nat.testBit 1 1 = false := by decide
    have hb21 : Nat.testBit 2 1 = true := by decide
    have hb31 : Nat.testBit 3 1 = true := by decide
    simp only [exampleHTLambdaN_def, examplehTheta0_def, examplehW_def, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, boxDualMultiplier_mulVec_smul_onesVec, Pi.smul_apply,
      smul_eq_mul, onesVec_apply, mul_one]
    fin_cases j <;> fin_cases i <;>
      simp [htVertexD_apply, htVertexResidual_apply, htVertexState_apply, htVertexInput_apply,
        hb11, hb21, hb31, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · simp [exampleHTLambdaN_def, exampleHTheta_def]

/-- Offline Flexible Tube constraint multiplier $\Lambda_1^F$ (Equation (20)) for
`exampleConstraints`, `exampleFeedbackK`, and `boxMatrix2`. -/
noncomputable def exampleFTLambda1 : Matrix (Fin 8) (Fin 4) ℝ :=
  boxDualMultiplier (exampleConstraints.F + exampleConstraints.G * exampleFeedbackK)

theorem exampleFTLambda1_def :
    exampleFTLambda1 =
      boxDualMultiplier (exampleConstraints.F + exampleConstraints.G * exampleFeedbackK) := by
  rfl

/-- `exampleFTLambda1` satisfies `IsFeasibleFTConstraintMultiplier` (Equation (20)). -/
theorem isFeasibleFTConstraintMultiplier_exampleSystem :
    IsFeasibleFTConstraintMultiplier exampleConstraints exampleFeedbackK boxMatrix2
      exampleFTLambda1 := by
  rw [isFeasibleFTConstraintMultiplier_def, exampleFTLambda1_def]
  exact ⟨fun i j ↦ boxDualMultiplier_nonneg _ i j,
    boxDualMultiplier_mul_boxMatrix2 _⟩

/-- Symbolic Flexible Tube propagation multiplier $\Lambda_2(S) \in \mathbb{R}^{3 \times 4}$
factoring any $3 \times 2$ closed-loop stack matrix $S$ through `boxMatrix2` while guaranteeing
$\begin{bmatrix} 1 & \theta^\top \end{bmatrix} \Lambda_2(S) \ge 0$ for all
$\theta \in [-6/5, 6/5]^2$. -/
noncomputable def boxFTPropagationMultiplier (S : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun r c ↦
    let B0 : ℝ := (6 / 5 : ℝ) * (|S 1 0| + |S 2 0|)
    let B1 : ℝ := (6 / 5 : ℝ) * (|S 1 1| + |S 2 1|)
    if r.val = 0 then
      if c.val = 0 then max (S 0 0) 0 + B0 / 2
      else if c.val = 1 then max (S 0 1) 0 + B1 / 2
      else if c.val = 2 then max (-S 0 0) 0 + B0 / 2
      else max (-S 0 1) 0 + B1 / 2
    else
      if c.val = 0 then S r 0 / 2
      else if c.val = 1 then S r 1 / 2
      else if c.val = 2 then -S r 0 / 2
      else -S r 1 / 2

@[simp, grind =]
theorem boxFTPropagationMultiplier_apply (S : Matrix (Fin 3) (Fin 2) ℝ)
    (r : Fin 3) (c : Fin 4) :
    boxFTPropagationMultiplier S r c =
      let B0 : ℝ := (6 / 5 : ℝ) * (|S 1 0| + |S 2 0|)
      let B1 : ℝ := (6 / 5 : ℝ) * (|S 1 1| + |S 2 1|)
      if r.val = 0 then
        if c.val = 0 then max (S 0 0) 0 + B0 / 2
        else if c.val = 1 then max (S 0 1) 0 + B1 / 2
        else if c.val = 2 then max (-S 0 0) 0 + B0 / 2
        else max (-S 0 1) 0 + B1 / 2
      else
        if c.val = 0 then S r 0 / 2
        else if c.val = 1 then S r 1 / 2
        else if c.val = 2 then -S r 0 / 2
        else -S r 1 / 2 := by
  rfl

@[simp]
theorem boxFTPropagationMultiplier_mul_boxMatrix2 (S : Matrix (Fin 3) (Fin 2) ℝ) :
    boxFTPropagationMultiplier S * boxMatrix2 = S := by
  ext r s
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases r <;> fin_cases s
  · simp only [Fin.zero_eta, boxFTPropagationMultiplier_apply, boxMatrix2_apply,
      hyperboxMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    linarith [max_sub_max_neg (S 0 0)]
  · simp only [Fin.zero_eta, Fin.mk_one, boxFTPropagationMultiplier_apply, boxMatrix2_apply,
      hyperboxMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    linarith [max_sub_max_neg (S 0 1)]
  · simp only [Fin.mk_one, Fin.zero_eta, boxFTPropagationMultiplier_apply, boxMatrix2_apply,
      hyperboxMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    ring
  · simp only [Fin.mk_one, boxFTPropagationMultiplier_apply, boxMatrix2_apply,
      hyperboxMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, boxFTPropagationMultiplier_apply, boxMatrix2_apply,
      hyperboxMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, boxFTPropagationMultiplier_apply, boxMatrix2_apply,
      hyperboxMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte]
    norm_num
    ring

theorem vecMul_boxFTPropagationMultiplier_nonneg (S : Matrix (Fin 3) (Fin 2) ℝ)
    {θ : Fin 2 → ℝ} (hθ0 : |θ 0| ≤ 6 / 5) (hθ1 : |θ 1| ≤ 6 / 5) (c : Fin 4) :
    0 ≤ Matrix.vecMul (extParamVec θ) (boxFTPropagationMultiplier S) c := by
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h_prod0 : |θ 0 * S 1 0| ≤ (6 / 5 : ℝ) * |S 1 0| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hθ0 (abs_nonneg _)
  have h_prod1 : |θ 1 * S 2 0| ≤ (6 / 5 : ℝ) * |S 2 0| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
  have h_prod2 : |θ 0 * S 1 1| ≤ (6 / 5 : ℝ) * |S 1 1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hθ0 (abs_nonneg _)
  have h_prod3 : |θ 1 * S 2 1| ≤ (6 / 5 : ℝ) * |S 2 1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)
  rw [abs_le] at h_prod0 h_prod1 h_prod2 h_prod3
  have hm00 : 0 ≤ max (S 0 0) 0 := le_max_right _ 0
  have hm01 : 0 ≤ max (S 0 1) 0 := le_max_right _ 0
  have hmn00 : 0 ≤ max (-S 0 0) 0 := le_max_right _ 0
  have hmn01 : 0 ≤ max (-S 0 1) 0 := le_max_right _ 0
  have he1 : extParamVec θ 1 = θ 0 := extParamVec_succ θ 0
  have he2 : extParamVec θ 2 = θ 1 := extParamVec_succ θ 1
  fin_cases c <;>
  · simp only [boxFTPropagationMultiplier_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      ↓reduceIte, extParamVec_zero, he1, he2]
    norm_num
    linarith

theorem dotProduct_vecMul_boxFTPropagationMultiplier_smul_onesVec
    (S : Matrix (Fin 3) (Fin 2) ℝ) (θ : Fin 2 → ℝ) (α : ℝ) :
    dotProduct (Matrix.vecMul (extParamVec θ) (boxFTPropagationMultiplier S))
        (α • onesVec 4) =
      α * ((|S 0 0| + (6 / 5 : ℝ) * (|S 1 0| + |S 2 0|)) +
        (|S 0 1| + (6 / 5 : ℝ) * (|S 1 1| + |S 2 1|))) := by
  have h3 : (3 : Fin 4).val = 3 := rfl
  have hvec (c : Fin 4) :
      Matrix.vecMul (extParamVec θ) (boxFTPropagationMultiplier S) c =
        boxFTPropagationMultiplier S 0 c +
          (θ 0 * boxFTPropagationMultiplier S 1 c +
            θ 1 * boxFTPropagationMultiplier S 2 c) := by
    have he1 : extParamVec θ 1 = θ 0 := extParamVec_succ θ 0
    have he2 : extParamVec θ 2 = θ 1 := extParamVec_succ θ 1
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three, extParamVec_zero, he1, he2]
    ring
  rw [dotProduct, Fin.sum_univ_four, hvec 0, hvec 1, hvec 2, hvec 3]
  simp only [boxFTPropagationMultiplier_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
    ↓reduceIte, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  norm_num
  calc
    (max (S 0 0) 0 + 6 / 5 * (|S 1 0| + |S 2 0|) / 2 +
          (θ 0 * (S 1 0 / 2) + θ 1 * (S 2 0 / 2))) * α +
        (max (S 0 1) 0 + 6 / 5 * (|S 1 1| + |S 2 1|) / 2 +
          (θ 0 * (S 1 1 / 2) + θ 1 * (S 2 1 / 2))) * α +
        (max (-S 0 0) 0 + 6 / 5 * (|S 1 0| + |S 2 0|) / 2 +
          (θ 0 * (-S 1 0 / 2) + θ 1 * (-S 2 0 / 2))) * α +
        (max (-S 0 1) 0 + 6 / 5 * (|S 1 1| + |S 2 1|) / 2 +
          (θ 0 * (-S 1 1 / 2) + θ 1 * (-S 2 1 / 2))) * α =
      α * (((max (S 0 0) 0 + max (-S 0 0) 0) + (6 / 5 : ℝ) * (|S 1 0| + |S 2 0|)) +
        ((max (S 0 1) 0 + max (-S 0 1) 0) + (6 / 5 : ℝ) * (|S 1 1| + |S 2 1|))) := by ring
    _ = α * ((|S 0 0| + (6 / 5 : ℝ) * (|S 1 0| + |S 2 0|)) +
        (|S 0 1| + (6 / 5 : ℝ) * (|S 1 1| + |S 2 1|))) := by
      rw [max_add_max_neg, max_add_max_neg]

/-- Exact asymmetric hyperbox vertex reconstruction map `exampleVertexMap := hyperboxVertices 2`
mapping any box right-hand side `h_θ : Fin 4 → ℝ` to the four corners of
`boxMatrix2.halfspacePolyhedron h_θ` (Section 3.1, line 161, and Section 4.2.2, line 434). -/
def exampleVertexMap : (Fin 4 → ℝ) → Fin 4 → Fin 2 → ℝ :=
  hyperboxVertices 2

theorem exampleVertexMap_def : exampleVertexMap = hyperboxVertices 2 := by rfl

@[simp, grind =]
theorem exampleVertexMap_apply (h_θ : Fin 4 → ℝ) (j : Fin 4) (i : Fin 2) :
    exampleVertexMap h_θ j i = hyperboxVertices 2 h_θ j i := by
  rfl

/-- On symmetric box bounds `c • onesVec 4`, `exampleVertexMap` agrees with the scaled unit box
vertices `htVertexState unitBoxVertices2 0 c`. -/
theorem exampleVertexMap_smul_onesVec (c : ℝ) :
    exampleVertexMap (c • onesVec 4) = htVertexState unitBoxVertices2 0 c := by
  ext j i
  rw [exampleVertexMap_apply, htVertexState_apply, unitBoxVertices2_apply]
  simp only [hyperboxVertices_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
    Pi.zero_apply, zero_add]
  split_ifs <;> ring

/-- For **every** right-hand side `h_θ : Fin 4 → ℝ` cutting out a nonempty box (including
asymmetric boxes after set-membership LP updates), `boxMatrix2.halfspacePolyhedron h_θ` equals
the convex hull of the four vertices `exampleVertexMap h_θ`. -/
theorem exampleTheta_eq_convexHull {h_θ : Fin 4 → ℝ}
    (hne : (boxMatrix2.halfspacePolyhedron h_θ).Nonempty) :
    boxMatrix2.halfspacePolyhedron h_θ = convexHull ℝ (Set.range (exampleVertexMap h_θ)) := by
  rw [boxMatrix2_def, exampleVertexMap_def]
  exact hyperboxMatrix_halfspacePolyhedron_eq_convexHull
    (hyperboxMatrix_halfspacePolyhedron_nonempty_iff.mp hne)

/-- Offline Flexible Tube propagation multipliers $\Lambda_2^{F,i}$ (Equation (21)) for the
Section 6 system `exampleSystem`. -/
noncomputable def exampleFTLambda2 (i : Fin 4) : Matrix (Fin 3) (Fin 4) ℝ :=
  boxFTPropagationMultiplier (ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i)

theorem exampleFTLambda2_def (i : Fin 4) :
    exampleFTLambda2 i =
      boxFTPropagationMultiplier
        (ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i) := by
  rfl

/-- `exampleFTLambda2` satisfies `IsFeasibleFTPropagationMultiplier` (Equation (21)) on the
Section 6 system `exampleSystem` with initial parameter box $\Theta$. -/
theorem isFeasibleFTPropagationMultiplier_exampleSystem (i : Fin 4) :
    IsFeasibleFTPropagationMultiplier exampleSystem exampleFeedbackK boxMatrix2
      (exampleVertexMap examplehTheta0) i (exampleFTLambda2 i) := by
  rw [isFeasibleFTPropagationMultiplier_def, exampleFTLambda2_def]
  refine ⟨fun j c ↦ ?_, boxFTPropagationMultiplier_mul_boxMatrix2 _⟩
  have hh : ∀ s : Fin 2,
      -examplehTheta0 ⟨2 + s.val, by omega⟩ ≤ examplehTheta0 ⟨s.val, by omega⟩ := fun s ↦ by
    rw [examplehTheta0_def]
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    norm_num
  have hj_mem : exampleVertexMap examplehTheta0 j ∈ exampleTheta0 := by
    rw [exampleTheta0_def, exampleHTheta_def, boxMatrix2_def, exampleVertexMap_def]
    exact hyperboxVertices_mem_halfspacePolyhedron hh j
  have hnorm := (vecInfNorm_fin2_le_iff _ _).mp ((mem_exampleTheta0_iff _).mp hj_mem)
  exact vecMul_boxFTPropagationMultiplier_nonneg _ hnorm.1 hnorm.2 c

@[simp]
private theorem ftClosedLoopStack_example_zero (i : Fin 4) (c : Fin 2) :
    ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i 0 c =
      (boxMatrix2 * (exampleA0 + exampleB0 * exampleFeedbackK)) i c := by
  rw [ftClosedLoopStack_def, Matrix.of_apply, Fin.cons_zero]
  simp [exampleSystem_A₀, exampleSystem_B₀]

@[simp]
private theorem ftClosedLoopStack_example_one (i : Fin 4) (c : Fin 2) :
    ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i 1 c =
      (boxMatrix2 * exampleA1) i c := by
  rw [show (1 : Fin 3) = Fin.succ 0 from rfl, ftClosedLoopStack_def, Matrix.of_apply,
    Fin.cons_succ]
  simp [exampleSystem_A, exampleSystem_B, exampleB1_def]

@[simp]
private theorem ftClosedLoopStack_example_two (i : Fin 4) (c : Fin 2) :
    ftClosedLoopStack exampleSystem exampleFeedbackK boxMatrix2 i 2 c =
      (boxMatrix2 * (exampleB2 * exampleFeedbackK)) i c := by
  rw [show (2 : Fin 3) = Fin.succ 1 from rfl, ftClosedLoopStack_def, Matrix.of_apply,
    Fin.cons_succ]
  simp [exampleSystem_A, exampleSystem_B, exampleA2_def]

/-- Verification of the Flexible Tube terminal constraints (`SatisfiesFTTerminalConstraints`,
Equation (25)) on the 2D Section 6 system `exampleSystem` at $r_N = 0$,
$h_{x_N} = \frac{1}{2} \mathbf{1}_4$, and $v_N = 0$. -/
theorem satisfiesFTTerminalConstraints_exampleSystem :
    SatisfiesFTTerminalConstraints exampleSystem exampleConstraints exampleFeedbackK boxMatrix2
      examplehW (exampleVertexMap examplehTheta0)
      exampleFTLambda1 exampleFTLambda2 0 ((1 / 2 : ℝ) • onesVec 4) 0 := by
  rw [satisfiesFTTerminalConstraints_def]
  refine ⟨?_, fun i j ↦ ?_⟩
  · intro s
    simp only [exampleFTLambda1_def, Matrix.mulVec_zero, add_zero, sub_zero,
      Pi.add_apply, boxDualMultiplier_mulVec_smul_onesVec, onesVec_apply]
    fin_cases s <;>
      simp [exampleConstraints_F_apply, exampleConstraints_G_apply, exampleFeedbackK_apply,
        boxMatrix2_apply, hyperboxMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;>
      norm_num
  · simp only [exampleFTLambda2_def, examplehW_def, Matrix.mulVec_zero, add_zero, sub_zero,
      dotProduct_vecMul_boxFTPropagationMultiplier_smul_onesVec,
      Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    fin_cases i <;>
      simp [exampleA0_apply, exampleA1_apply, exampleB0_apply, exampleB2_apply,
        exampleFeedbackK_apply, boxMatrix2_apply, hyperboxMatrix_apply, Matrix.add_apply,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num

/-! ### Compiling Counterexample for the Equation (8) Subscript-$k$ Discrepancy -/

/-- Two-step control input sequence $u_0 = [0, 0]^\top$, $u_1 = [1, 0]^\top$, $u_k = [0, 0]^\top$
($k \ge 2$) on the 2D Section 6 system `exampleSystem`, satisfying $\|u_k\|_\infty \le 2$ for all
$k \in \mathbb{N}$. -/
def exampleEq8InputSeq (k : ℕ) : Fin 2 → ℝ :=
  if k = 1 then ![1, 0] else 0

theorem exampleEq8InputSeq_def (k : ℕ) :
    exampleEq8InputSeq k = if k = 1 then ![1, 0] else 0 := by
  rfl

/-- Noiseless state trajectory $x_0 = [0, 0]^\top$, $x_1 = [0, 0]^\top$,
$x_2 = [1, 1/5]^\top, \dots$ of `exampleSystem` generated from initial state $x_0 = 0$ under true
parameter `exampleThetaStar`, inputs `exampleEq8InputSeq`, and zero disturbances $w_k = 0$. -/
noncomputable def exampleEq8StateSeq : ℕ → Fin 2 → ℝ :=
  exampleSystem.trajectory exampleThetaStar 0 exampleEq8InputSeq (fun _ ↦ 0)

theorem exampleEq8StateSeq_def :
    exampleEq8StateSeq =
      exampleSystem.trajectory exampleThetaStar 0 exampleEq8InputSeq (fun _ ↦ 0) := by
  rfl

@[simp]
theorem exampleEq8StateSeq_zero : exampleEq8StateSeq 0 = 0 := by
  rw [exampleEq8StateSeq_def, UncertainLinearSystem.trajectory_zero]

@[simp]
theorem exampleEq8StateSeq_one : exampleEq8StateSeq 1 = 0 := by
  ext j
  rw [exampleEq8StateSeq_def, UncertainLinearSystem.trajectory_succ,
    UncertainLinearSystem.trajectory_zero, UncertainLinearSystem.step_apply]
  simp [exampleEq8InputSeq]

@[simp]
theorem exampleEq8StateSeq_two : exampleEq8StateSeq 2 = ![1, 1 / 5] := by
  have h2 : exampleEq8StateSeq 2 =
      exampleSystem.step exampleThetaStar (exampleEq8StateSeq 1) (exampleEq8InputSeq 1) 0 := by
    rw [exampleEq8StateSeq_def, UncertainLinearSystem.trajectory_succ]
  rw [h2, exampleEq8StateSeq_one]
  ext j
  fin_cases j <;>
    simp [UncertainLinearSystem.step_apply, UncertainLinearSystem.systemA_def,
      UncertainLinearSystem.systemB_def, exampleThetaStar, exampleEq8InputSeq,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Compiling Counterexample to the Literal Subscript-$k$ Formula in Equation (8)**
(Section 3.1, Equations (7)–(8), line 153):
On the concrete 2D Section 6 system `exampleSystem` (Equation (47)) with parameter uncertainty box
$\Theta = \{\theta \in \mathbb{R}^2 \mid \|\theta\|_\infty \le 1.2\}$, disturbance box
$\mathbb{W} = \{w \in \mathbb{R}^2 \mid \|w\|_\infty \le 0.1\}$, constraint set
$\mathbb{Z} = \{(x, u) \in \mathbb{R}^{2 \times 2} \mid \|x\|_\infty \le 3,\ \|u\|_\infty \le 2\}$,
and true parameter $\theta^* = [-1.16, 0.96]^\top \in \Theta$:
1. the trajectory `exampleEq8StateSeq` evolves according to the exact system dynamics
   $x_{t+1} = A(\theta^*) x_t + B(\theta^*) u_t + w_t$ with $w_t = 0 \in \mathbb{W}$ and satisfies
   $(x_t, u_t) \in \mathbb{Z}$ for $t \in \{0, 1, 2\}$;
2. at time $k = 2$ with window length $\tau = 2$, the true parameter $\theta^*$ lies in the
   non-falsified set $\Delta_2$ and in its polyhedral reformulation `nonFalsifiedPolyhedralSet`
   using the index-$i$ residual $d_{i+1} = A_0 x_i + B_0 u_i - x_{i+1}$ (`residualVec`);
3. however, at step index $i = 0 \in \{k - \tau, \dots, k - 1\} = \{0, 1\}$, replacing $d_1$ by the
   literal subscript-$k$ formula in Equation (8),
   $d_1^{\mathrm{lit}} = A_0 x_2 + B_0 u_2 - x_1$ (`literalResidualVec` at $k = 2, i = 0$), yields
   a half-space constraint $-H_w D_0 \theta \le h_w + H_w d_1^{\mathrm{lit}}$ that is **violated**
   by $\theta^*$ (and thus the literal polyhedron in Equation (7) excludes $\theta^*$ and does not
   equal $\Delta_2$). -/
theorem example_eq8_literalResidualVec_counterexample :
    exampleThetaStar ∈ exampleTheta0 ∧
    (0 : Fin 2 → ℝ) ∈ exampleW ∧
    (∀ t ≤ 2,
      (exampleEq8StateSeq t, exampleEq8InputSeq t) ∈ exampleConstraints.carrier) ∧
    exampleThetaStar ∈
      nonFalsifiedSet exampleSystem exampleW
        (fun t : ℤ ↦ exampleEq8StateSeq t.toNat)
        (fun t : ℤ ↦ exampleEq8InputSeq t.toNat) 2 2 ∧
    exampleThetaStar ∈
      nonFalsifiedPolyhedralSet exampleSystem exampleHW examplehW
        (fun t : ℤ ↦ exampleEq8StateSeq t.toNat)
        (fun t : ℤ ↦ exampleEq8InputSeq t.toNat) 2 2 ∧
    exampleThetaStar ∉
      (-exampleHW *
        exampleSystem.regressorD (exampleEq8StateSeq 0) (exampleEq8InputSeq 0)).halfspacePolyhedron
        (examplehW +
          exampleHW *ᵥ
            exampleSystem.literalResidualVec
              (exampleEq8StateSeq 2) (exampleEq8InputSeq 2)
              (exampleEq8StateSeq 1)) := by
  have hW0 : (0 : Fin 2 → ℝ) ∈ exampleW := by
    rw [mem_exampleW_iff, vecInfNorm_zero]
    norm_num
  have hZ : ∀ t ≤ 2,
      (exampleEq8StateSeq t, exampleEq8InputSeq t) ∈ exampleConstraints.carrier := by
    intro t ht
    rw [mem_exampleConstraints_iff, vecInfNorm_fin2_le_iff, vecInfNorm_fin2_le_iff]
    interval_cases t
    · simp [exampleEq8InputSeq]
    · simp [exampleEq8InputSeq]
    · simp [exampleEq8InputSeq]; norm_num
  have hDelta :
      exampleThetaStar ∈
        nonFalsifiedSet exampleSystem exampleW
          (fun t : ℤ ↦ exampleEq8StateSeq t.toNat)
          (fun t : ℤ ↦ exampleEq8InputSeq t.toNat) 2 2 := by
    have h_ext :=
      nonFalsifiedSet_natExtend_eq exampleSystem exampleW
        exampleEq8StateSeq exampleEq8InputSeq (by decide : 2 ≤ 2)
    change exampleThetaStar ∈
      nonFalsifiedSet exampleSystem exampleW
        (fun t : ℤ ↦ exampleEq8StateSeq t.toNat)
        (fun t : ℤ ↦ exampleEq8InputSeq t.toNat) 2 ((2 : ℕ) : ℤ)
    rw [h_ext, nonFalsifiedSetNat_def]
    intro i hi
    simp only [Finset.mem_Ico, Nat.sub_self] at hi
    rcases hi with ⟨_, hi_lt⟩
    interval_cases i
    · simpa [exampleEq8InputSeq] using hW0
    · have h_step :
          exampleEq8StateSeq 2 -
            exampleSystem.systemA exampleThetaStar *ᵥ exampleEq8StateSeq 1 -
            exampleSystem.systemB exampleThetaStar *ᵥ exampleEq8InputSeq 1 = 0 := by
        have h2 : exampleEq8StateSeq 2 =
            exampleSystem.step exampleThetaStar (exampleEq8StateSeq 1)
              (exampleEq8InputSeq 1) 0 := by
          rw [exampleEq8StateSeq_def, UncertainLinearSystem.trajectory_succ]
        rw [h2, UncertainLinearSystem.step_def]
        ext row
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        ring
      rwa [h_step]
  have hPoly :
      exampleThetaStar ∈
        nonFalsifiedPolyhedralSet exampleSystem exampleHW examplehW
          (fun t : ℤ ↦ exampleEq8StateSeq t.toNat)
          (fun t : ℤ ↦ exampleEq8InputSeq t.toNat) 2 2 := by
    rw [exampleW_def] at hDelta
    rwa [← nonFalsifiedSet_eq_nonFalsifiedPolyhedralSet]
  have hNotLit :
      exampleThetaStar ∉
        (-exampleHW *
          exampleSystem.regressorD (exampleEq8StateSeq 0)
            (exampleEq8InputSeq 0)).halfspacePolyhedron
          (examplehW +
            exampleHW *ᵥ
              exampleSystem.literalResidualVec
                (exampleEq8StateSeq 2) (exampleEq8InputSeq 2)
                (exampleEq8StateSeq 1)) := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro hle
    have h2 := hle 2
    simp only [exampleHW_def, examplehW_def, UncertainLinearSystem.literalResidualVec_def,
      UncertainLinearSystem.regressorD_apply, exampleEq8StateSeq_zero, exampleEq8StateSeq_one,
      exampleEq8StateSeq_two, exampleEq8InputSeq_def, sub_zero, ↓reduceIte,
      boxMatrix2_apply, hyperboxMatrix_apply, exampleSystem_A₀, exampleSystem_B₀,
      exampleA0_apply, exampleB0_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one, add_zero] at h2
    norm_num at h2
  exact ⟨exampleThetaStar_mem_exampleTheta0, hW0, hZ, hDelta, hPoly, hNotLit⟩

end Papers.arxiv_2211_16300
