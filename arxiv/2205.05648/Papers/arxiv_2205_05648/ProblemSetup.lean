module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Leung, Frank Permenter, Ilya
   Kolmanovsky, "A Computationally Governed Log-domain Interior-point Method for Model
   Predictive Control", arXiv:2205.05648, https://arxiv.org/abs/2205.05648. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Linear Time-Invariant Tracking MPC Problem Formulation and Condensed QP

Formalization of Section II of Jordan Leung, Frank Permenter, and
Ilya V. Kolmanovsky, *A Computationally Governed Log-domain Interior-point Method for Model
Predictive Control* (`arXiv:2205.05648`):

- Discrete-time LTI system dynamics on canonical `Matrix` carriers,
  polyhedral output constraint set $\mathcal{Y} = \{ y \mid Y y \le h \}$, and Assumption 1.
- Equilibrium parameterization $(\bar{x}_v, \bar{u}_v, \bar{z}_v) = G v$,
  Assumption 2, admissible reference set $\mathcal{V}$, and
  Assumption 4.
- Assumption 3, discrete-time algebraic Riccati equation (DARE), LQR gain $K$, maximal
  constraint admissible set $\mathcal{O}_\infty$, positive
  invariance under LQR feedback, and interior inclusion when $v \in \mathrm{Int}\,\mathcal{V}$.
- Parametric tracking MPC optimal control problem $\mathcal{P}_N(x, v)$,
  feasible parameter set $\Gamma_N$, optimal value function $V_N(x, v)$, optimal MPC feedback law
  $u^*(x, v)$, and explicit condensed QP formulation with positive-definite Hessian $H \succ 0$.

## Main declarations

- `Papers.arxiv_2205_05648.constraintSet`, `Papers.arxiv_2205_05648.IsAssumption1`,
  `Papers.arxiv_2205_05648.IsEquilibriumBasis`, `Papers.arxiv_2205_05648.IsAssumption2`,
  `Papers.arxiv_2205_05648.eqState`, `Papers.arxiv_2205_05648.eqControl`,
  `Papers.arxiv_2205_05648.eqTracking`, `Papers.arxiv_2205_05648.admissibleRefSet`.
- `Papers.arxiv_2205_05648.lqrTrackingFeedback`, `Papers.arxiv_2205_05648.lqrTraj`,
  `Papers.arxiv_2205_05648.maxAdmissibleSet`, `Papers.arxiv_2205_05648.maxAdmissibleSetSlice`,
  `Papers.arxiv_2205_05648.mem_maxAdmissibleSet_step`,
  `Papers.arxiv_2205_05648.eqState_mem_interior_maxAdmissibleSetSlice`.
- `Papers.arxiv_2205_05648.mpcStateSeq`, `Papers.arxiv_2205_05648.mpcCost`,
  `Papers.arxiv_2205_05648.IsMPCFeasible`, `Papers.arxiv_2205_05648.feasibleParamSet`,
  `Papers.arxiv_2205_05648.feasibleParamSetSlice`, `Papers.arxiv_2205_05648.mpcOptimalValue`,
  `Papers.arxiv_2205_05648.mpcOptimalControl`, `Papers.arxiv_2205_05648.mpcFeedbackLaw`,
  `Papers.arxiv_2205_05648.condensedHessian`, `Papers.arxiv_2205_05648.posDef_condensedHessian`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2205.05648`):
- `\label{eq:LTI_System}`, `\label{ass:AB-Stab}` (lines 118–134).
- `\label{eq:Z}`, `\label{ass:GZ-Nonsingular}` (lines 136–146).
- `\label{eq:LMPC_OCP}`, `\label{eq:LQRGain}` (lines 154–182).
- `\label{eq:Condensed_LMPC_OCP}`, `\label{ass:referenceInV}`
  (lines 184–216).

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2205_05648

/-! ### 1. LTI System, Polyhedral Output Constraints, and Equilibrium Parameterization -/

section SystemAndEquilibria

variable {ιx ιu ιy ιz ιv ιc : Type*}

/-- Constrained output $y = C x + D u$. -/
def constrainedOutput [Fintype ιx] [Fintype ιu]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ) (x : ιx → ℝ) (u : ιu → ℝ) : ιy → ℝ :=
  C *ᵥ x + D *ᵥ u

/-- Definitional formula for `constrainedOutput`. -/
theorem constrainedOutput_def [Fintype ιx] [Fintype ιu]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ) (x : ιx → ℝ) (u : ιu → ℝ) :
    constrainedOutput C D x u = C *ᵥ x + D *ᵥ u := rfl

/-- Tracking output $z = E x + F u$. -/
def trackingOutput [Fintype ιx] [Fintype ιu]
    (E : Matrix ιz ιx ℝ) (F : Matrix ιz ιu ℝ) (x : ιx → ℝ) (u : ιu → ℝ) : ιz → ℝ :=
  E *ᵥ x + F *ᵥ u

/-- Polyhedral output constraint set
$\mathcal{Y} = \{ y \in \mathbb{R}^{\iota_y} \mid Y y \le h \}$. -/
def constraintSet [Fintype ιy] (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) : Set (ιy → ℝ) :=
  { y : ιy → ℝ | ∀ i : ιc, (Y *ᵥ y) i ≤ h i }

/-- Membership characterization for `constraintSet`. -/
@[simp, grind =]
lemma mem_constraintSet_iff [Fintype ιy] {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {y : ιy → ℝ} :
    y ∈ constraintSet Y h ↔ ∀ i : ιc, (Y *ᵥ y) i ≤ h i :=
  Iff.rfl

/-- Convexity of the polyhedral output constraint set $\mathcal{Y}$. -/
theorem convex_constraintSet [Fintype ιy] (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) :
    Convex ℝ (constraintSet Y h) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc
    a * (Y *ᵥ y₁) i + b * (Y *ᵥ y₂) i ≤ a * h i + b * h i :=
      add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) ha) (mul_le_mul_of_nonneg_left (hy₂ i) hb)
    _ = (a + b) * h i := by ring
    _ = h i := by rw [hab, one_mul]

/-- Closedness of the polyhedral output constraint set $\mathcal{Y}$. -/
theorem isClosed_constraintSet [Fintype ιy] (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) :
    IsClosed (constraintSet Y h) := by
  have hEq : constraintSet Y h = ⋂ i : ιc, { y : ιy → ℝ | (Y *ᵥ y) i ≤ h i } := by
    ext y; simp [constraintSet]
  rw [hEq]
  refine isClosed_iInter fun i ↦ ?_
  have hCont : Continuous fun y : ιy → ℝ ↦ (Y *ᵥ y) i := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact isClosed_le hCont continuous_const

/-- **Assumption 1**: $(A, B)$ is stabilizable and
$\mathcal{Y} = \{ y \mid Y y \le h \}$ is compact with $0 \in \mathrm{Int}\,\mathcal{Y}$. -/
def IsAssumption1 [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) : Prop :=
  Matrix.IsStabilizable A B ∧ IsCompact (constraintSet Y h) ∧
    (0 : ιy → ℝ) ∈ interior (constraintSet Y h)

/-- Equilibrium parameterization condition $Z G = 0$, where
$Z = \begin{bmatrix} A - I & B & 0 \\ E & F & -I \end{bmatrix}$ and
$G = [G_x^\top \ G_u^\top \ G_z^\top]^\top$. -/
def IsEquilibriumBasis [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (E : Matrix ιz ιx ℝ) (F : Matrix ιz ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (Gz : Matrix ιz ιv ℝ) : Prop :=
  (A - 1) * Gx + B * Gu = 0 ∧ E * Gx + F * Gu = Gz

/-- **Assumption 2**: $G_z$ is square and nonsingular. -/
def IsAssumption2 [Fintype ιv] [DecidableEq ιv] (Gz : Matrix ιv ιv ℝ) : Prop :=
  IsUnit Gz

/-- Steady-state equilibrium state $\bar{x}_v = G_x v$. -/
def eqState [Fintype ιv] (Gx : Matrix ιx ιv ℝ) (v : ιv → ℝ) : ιx → ℝ :=
  Gx *ᵥ v

/-- Definitional formula for `eqState`. -/
theorem eqState_def [Fintype ιv] (Gx : Matrix ιx ιv ℝ) (v : ιv → ℝ) :
    eqState Gx v = Gx *ᵥ v := rfl

/-- Steady-state equilibrium control $\bar{u}_v = G_u v$. -/
def eqControl [Fintype ιv] (Gu : Matrix ιu ιv ℝ) (v : ιv → ℝ) : ιu → ℝ :=
  Gu *ᵥ v

/-- Definitional formula for `eqControl`. -/
theorem eqControl_def [Fintype ιv] (Gu : Matrix ιu ιv ℝ) (v : ιv → ℝ) :
    eqControl Gu v = Gu *ᵥ v := rfl

/-- Steady-state equilibrium tracking output $\bar{z}_v = G_z v$. -/
def eqTracking [Fintype ιv] (Gz : Matrix ιz ιv ℝ) (v : ιv → ℝ) : ιz → ℝ :=
  Gz *ᵥ v

/-- Steady-state equilibrium constrained output $\bar{y}_v = G_y v = (C G_x + D G_u) v$. -/
def eqOutput [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (v : ιv → ℝ) : ιy → ℝ :=
  (C * Gx + D * Gu) *ᵥ v

/-- Definitional formula for `eqOutput`. -/
theorem eqOutput_def [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (v : ιv → ℝ) :
    eqOutput C D Gx Gu v = (C * Gx + D * Gu) *ᵥ v := rfl

/-- Equilibrium invariance identities for $(\bar{x}_v, \bar{u}_v, \bar{z}_v, \bar{y}_v)$. -/
theorem eqState_fixed [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (v : ιv → ℝ) :
    A *ᵥ eqState Gx v + B *ᵥ eqControl Gu v = eqState Gx v ∧
      trackingOutput E F (eqState Gx v) (eqControl Gu v) = eqTracking Gz v ∧
      constrainedOutput C D (eqState Gx v) (eqControl Gu v) = eqOutput C D Gx Gu v := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg (fun M ↦ M *ᵥ v) hEq.1
    have hA : ((A - 1) * Gx) *ᵥ v = (A - 1) *ᵥ (Gx *ᵥ v) :=
      (Matrix.mulVec_mulVec v (A - 1) Gx).symm
    have hB : (B * Gu) *ᵥ v = B *ᵥ (Gu *ᵥ v) := (Matrix.mulVec_mulVec v B Gu).symm
    rw [Matrix.add_mulVec, hA, hB, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec] at h1
    ext i
    have h1i := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, eqState, eqControl] at h1i ⊢
    linarith
  · have h2 := congrArg (fun M ↦ M *ᵥ v) hEq.2
    have hE : (E * Gx) *ᵥ v = E *ᵥ (Gx *ᵥ v) := (Matrix.mulVec_mulVec v E Gx).symm
    have hF : (F * Gu) *ᵥ v = F *ᵥ (Gu *ᵥ v) := (Matrix.mulVec_mulVec v F Gu).symm
    rw [Matrix.add_mulVec, hE, hF] at h2
    exact h2
  · have hC : (C * Gx) *ᵥ v = C *ᵥ (Gx *ᵥ v) := (Matrix.mulVec_mulVec v C Gx).symm
    have hD : (D * Gu) *ᵥ v = D *ᵥ (Gu *ᵥ v) := (Matrix.mulVec_mulVec v D Gu).symm
    simp only [constrainedOutput, eqOutput, eqState, eqControl, Matrix.add_mulVec, hC, hD]

/-- Set of constraint-admissible steady-state reference commands
$\mathcal{V} = \{ v \in \mathbb{R}^{\iota_v} \mid G_y v \in \mathcal{Y} \}$. -/
def admissibleRefSet [Fintype ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) : Set (ιv → ℝ) :=
  { v : ιv → ℝ | eqOutput C D Gx Gu v ∈ constraintSet Y h }

/-- Membership characterization for `admissibleRefSet`. -/
@[simp, grind =]
lemma mem_admissibleRefSet_iff [Fintype ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {v : ιv → ℝ} :
    v ∈ admissibleRefSet C D Gx Gu Y h ↔ eqOutput C D Gx Gu v ∈ constraintSet Y h :=
  Iff.rfl

/-- Convexity of `admissibleRefSet`. -/
theorem convex_admissibleRefSet [Fintype ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) :
    Convex ℝ (admissibleRefSet C D Gx Gu Y h) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rw [mem_admissibleRefSet_iff] at hv₁ hv₂ ⊢
  have hLin : eqOutput C D Gx Gu (a • v₁ + b • v₂) =
      a • eqOutput C D Gx Gu v₁ + b • eqOutput C D Gx Gu v₂ := by
    simp only [eqOutput, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hLin]
  exact convex_constraintSet Y h hv₁ hv₂ ha hb hab

end SystemAndEquilibria

/-! ### 2. LQR Feedback and Maximal Constraint Admissible Set $\mathcal{O}_\infty$ -/

section MaximalAdmissibleSet

variable {ιx ιu ιy ιz ιv ιc : Type*}

/-- **Assumption 3**: Cost matrices $Q \succ 0$ and $R \succ 0$. -/
def IsAssumption3 (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) : Prop :=
  Q.PosDef ∧ R.PosDef

/-- Tracking LQR feedback control law $u_{\mathrm{LQR}}(x, v) = \bar{u}_v - K(x - \bar{x}_v)$. -/
def lqrTrackingFeedback [Fintype ιx] [Fintype ιv]
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) : ιu → ℝ :=
  eqControl Gu v - K *ᵥ (x - eqState Gx v)

/-- Definitional formula for `lqrTrackingFeedback`. -/
theorem lqrTrackingFeedback_def [Fintype ιx] [Fintype ιv]
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) :
    lqrTrackingFeedback Gx Gu K x v = eqControl Gu v - K *ᵥ (x - eqState Gx v) := rfl

/-- Closed-loop LQR state trajectory starting from $x_0$ with constant reference command $v$:
$x_k^{\mathrm{LQR}} = \bar{x}_v + (A - B K)^k (x_0 - \bar{x}_v)$. -/
def lqrTraj [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x₀ : ιx → ℝ) (v : ιv → ℝ) (k : ℕ) : ιx → ℝ :=
  eqState Gx v + ((A - B * K) ^ k) *ᵥ (x₀ - eqState Gx v)

/-- Definitional formula for `lqrTraj`. -/
theorem lqrTraj_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x₀ : ιx → ℝ) (v : ιv → ℝ) (k : ℕ) :
    lqrTraj A B Gx K x₀ v k =
      eqState Gx v + ((A - B * K) ^ k) *ᵥ (x₀ - eqState Gx v) := rfl

/-- At $k = 0$, `lqrTraj` equals $x_0$. -/
@[simp, grind =]
lemma lqrTraj_zero [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x₀ : ιx → ℝ) (v : ιv → ℝ) :
    lqrTraj A B Gx K x₀ v 0 = x₀ := by
  simp [lqrTraj, Matrix.one_mulVec]

/-- One-step recursion for `lqrTraj` under equilibrium basis `IsEquilibriumBasis`. -/
theorem lqrTraj_succ [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    (x₀ : ιx → ℝ) (v : ιv → ℝ) (k : ℕ) :
    lqrTraj A B Gx K x₀ v (k + 1) =
      A *ᵥ lqrTraj A B Gx K x₀ v k +
        B *ᵥ lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x₀ v k) v := by
  have hFixed : A *ᵥ eqState Gx v + B *ᵥ eqControl Gu v = eqState Gx v :=
    (eqState_fixed (C := (0 : Matrix PUnit.{1} ιx ℝ)) (D := 0) hEq v).1
  set e := ((A - B * K) ^ k) *ᵥ (x₀ - eqState Gx v)
  have hState : lqrTraj A B Gx K x₀ v k = eqState Gx v + e := rfl
  have hFeedback : lqrTrackingFeedback Gx Gu K (eqState Gx v + e) v =
      eqControl Gu v - K *ᵥ e := by
    simp [lqrTrackingFeedback]
  have hBK : (B * K) *ᵥ e = B *ᵥ (K *ᵥ e) := (Matrix.mulVec_mulVec e B K).symm
  rw [hState, hFeedback, Matrix.mulVec_add, Matrix.mulVec_sub, ← hBK]
  have hStep : lqrTraj A B Gx K x₀ v (k + 1) = eqState Gx v + (A - B * K) *ᵥ e := by
    have hPow : ((A - B * K) * (A - B * K) ^ k) *ᵥ (x₀ - eqState Gx v) =
        (A - B * K) *ᵥ e :=
      (Matrix.mulVec_mulVec (x₀ - eqState Gx v) (A - B * K) ((A - B * K) ^ k)).symm
    simp only [lqrTraj, e, pow_succ', hPow]
  rw [hStep, Matrix.sub_mulVec]
  ext i
  have hFi := congrFun hFixed i
  simp only [Pi.add_apply, Pi.sub_apply] at hFi ⊢
  linarith

/-- Time-shift invariance of `lqrTraj`: advancing initial condition by one LQR step shifts
the trajectory index by `1`. -/
theorem lqrTraj_one_step_shift [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    (x₀ : ιx → ℝ) (v : ιv → ℝ) (k : ℕ) :
    lqrTraj A B Gx K (A *ᵥ x₀ + B *ᵥ lqrTrackingFeedback Gx Gu K x₀ v) v k =
      lqrTraj A B Gx K x₀ v (k + 1) := by
  have h1 : A *ᵥ x₀ + B *ᵥ lqrTrackingFeedback Gx Gu K x₀ v = lqrTraj A B Gx K x₀ v 1 := by
    rw [lqrTraj_succ hEq, lqrTraj_zero]
  rw [h1]
  simp only [lqrTraj, add_sub_cancel_left]
  have hPow : ((A - B * K) ^ k * (A - B * K) ^ 1) *ᵥ (x₀ - eqState Gx v) =
      ((A - B * K) ^ k) *ᵥ (((A - B * K) ^ 1) *ᵥ (x₀ - eqState Gx v)) :=
    (Matrix.mulVec_mulVec (x₀ - eqState Gx v) ((A - B * K) ^ k) ((A - B * K) ^ 1)).symm
  rw [← hPow, ← pow_add, Nat.add_comm k 1]

/-- **Maximal constraint admissible set** $\mathcal{O}_\infty \subseteq \mathbb{R}^{\iota_x} \times
\mathbb{R}^{\iota_v}$ under LQR tracking feedback: all pairs $(x, v)$ whose closed-loop LQR
output trajectory satisfies $y_k \in \mathcal{Y}$ for every $k \in \mathbb{N}$. -/
def maxAdmissibleSet [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) : Set ((ιx → ℝ) × (ιv → ℝ)) :=
  { p | ∀ k : ℕ,
      constrainedOutput C D (lqrTraj A B Gx K p.1 p.2 k)
        (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K p.1 p.2 k) p.2) ∈ constraintSet Y h }

/-- Membership characterization for `maxAdmissibleSet`. -/
theorem mem_maxAdmissibleSet_iff [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {p : (ιx → ℝ) × (ιv → ℝ)} :
    p ∈ maxAdmissibleSet A B C D Gx Gu K Y h ↔
      ∀ k : ℕ,
        constrainedOutput C D (lqrTraj A B Gx K p.1 p.2 k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K p.1 p.2 k) p.2) ∈
          constraintSet Y h :=
  Iff.rfl

/-- Constant-$v$ slice $\mathcal{O}_\infty(v) = \{ x \in \mathbb{R}^{\iota_x} \mid
(x, v) \in \mathcal{O}_\infty \}$. -/
def maxAdmissibleSetSlice [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (v : ιv → ℝ) : Set (ιx → ℝ) :=
  { x : ιx → ℝ | (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h }

/-- If $(x, v) \in \mathcal{O}_\infty$, the current LQR output satisfies
$C x + D u_{\mathrm{LQR}}(x, v) \in \mathcal{Y}$. -/
theorem mem_maxAdmissibleSet_zero_output [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {x : ιx → ℝ} {v : ιv → ℝ}
    (hx : (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h) :
    constrainedOutput C D x (lqrTrackingFeedback Gx Gu K x v) ∈ constraintSet Y h := by
  simpa using hx 0

/-- **Positive invariance of $\mathcal{O}_\infty$ under LQR tracking feedback**: if
$(x, v) \in \mathcal{O}_\infty$, then
$(A x + B u_{\mathrm{LQR}}(x, v), v) \in \mathcal{O}_\infty$. -/
theorem mem_maxAdmissibleSet_step [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {x : ιx → ℝ} {v : ιv → ℝ}
    (hx : (x, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h) :
    (A *ᵥ x + B *ᵥ lqrTrackingFeedback Gx Gu K x v, v) ∈
      maxAdmissibleSet A B C D Gx Gu K Y h := by
  intro k
  rw [lqrTraj_one_step_shift hEq]
  exact hx (k + 1)

/-- Any admissible reference $v \in \mathcal{V}$ satisfies
$(\bar{x}_v, v) \in \mathcal{O}_\infty$. -/
theorem eqState_mem_maxAdmissibleSet_of_mem_admissibleRefSet [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} (K : Matrix ιu ιx ℝ)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {v : ιv → ℝ}
    (hv : v ∈ admissibleRefSet C D Gx Gu Y h) :
    (eqState Gx v, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h := by
  intro k
  have hTraj : lqrTraj A B Gx K (eqState Gx v) v k = eqState Gx v := by
    simp [lqrTraj]
  have hFb : lqrTrackingFeedback Gx Gu K (eqState Gx v) v = eqControl Gu v := by
    simp [lqrTrackingFeedback]
  rw [hTraj, hFb]
  have hC : (C * Gx) *ᵥ v = C *ᵥ (Gx *ᵥ v) := (Matrix.mulVec_mulVec v C Gx).symm
  have hD : (D * Gu) *ᵥ v = D *ᵥ (Gu *ᵥ v) := (Matrix.mulVec_mulVec v D Gu).symm
  have hv' : (C * Gx) *ᵥ v + (D * Gu) *ᵥ v ∈ constraintSet Y h := by
    simpa only [admissibleRefSet, Set.mem_ofPred_eq, eqOutput, Matrix.add_mulVec] using hv
  simpa only [constrainedOutput, eqState, eqControl, hC, hD] using hv'

/-- Helper: when $0 \in \mathrm{Int}\,\mathcal{Y}$ and $v \in \mathrm{Int}\,\mathcal{V}$, every
constraint row $i$ either vanishes identically or has strictly positive slack
$(Y \bar{y}_v)_i < h_i$. -/
private lemma slack_pos_of_mem_interior_admissibleRefSet [Fintype ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hZero : (0 : ιy → ℝ) ∈ interior (constraintSet Y h))
    {v : ιv → ℝ} (hv : v ∈ interior (admissibleRefSet C D Gx Gu Y h)) (i : ιc) :
    (Y.row i = 0 ∧ 0 ≤ h i) ∨ (Y *ᵥ eqOutput C D Gx Gu v) i < h i := by
  have hvMem : v ∈ admissibleRefSet C D Gx Gu Y h := interior_subset hv
  have hLe : (Y *ᵥ eqOutput C D Gx Gu v) i ≤ h i := hvMem i
  by_cases hRow : Y.row i = 0
  · refine Or.inl ⟨hRow, ?_⟩
    have hZeroMem : (0 : ιy → ℝ) ∈ constraintSet Y h := interior_subset hZero
    simpa using hZeroMem i
  · refine Or.inr (lt_of_le_of_ne hLe ?_)
    intro hEq
    set R_row : ιv → ℝ := (Y * (C * Gx + D * Gu)).row i
    by_cases hR : R_row = 0
    · have hValZero : (Y *ᵥ eqOutput C D Gx Gu v) i = 0 := by
        simp only [eqOutput, Matrix.mulVec_mulVec]
        have hEntry : ((Y * (C * Gx + D * Gu)) *ᵥ v) i = R_row ⬝ᵥ v := rfl
        rw [hEntry, hR, zero_dotProduct]
      have hhZero : h i = 0 := by linarith
      rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_ball.mem_iff] at hZero
      obtain ⟨r, hr, hBall⟩ := hZero
      have hRowNormPos : 0 < ‖Y.row i‖ := norm_pos_iff.mpr hRow
      set y₀ : ιy → ℝ := (r / (2 * ‖Y.row i‖)) • Y.row i
      have hy₀Mem : y₀ ∈ Metric.ball (0 : ιy → ℝ) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖Y.row i‖) * ‖Y.row i‖ = r / 2 := by
          field_simp [hRowNormPos.ne']
        linarith
      have hy₀In := hBall hy₀Mem i
      have hDotPos : (Y *ᵥ y₀) i = (r / (2 * ‖Y.row i‖)) * (Y.row i ⬝ᵥ Y.row i) := by
        simp only [Matrix.mulVec, y₀, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.row_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hSelfPos : 0 < Y.row i ⬝ᵥ Y.row i := by
        have hNe : Y.row i ≠ 0 := hRow
        exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
          (Ne.symm (dotProduct_self_eq_zero.not.mpr hNe))
      have hGt : 0 < (Y *ᵥ y₀) i := by
        rw [hDotPos]
        exact mul_pos (by positivity) hSelfPos
      linarith
    · rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_ball.mem_iff] at hv
      obtain ⟨r, hr, hBallV⟩ := hv
      have hRNormPos : 0 < ‖R_row‖ := norm_pos_iff.mpr hR
      set v' : ιv → ℝ := v + (r / (2 * ‖R_row‖)) • R_row
      have hv'Mem : v' ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖R_row‖) * ‖R_row‖ = r / 2 := by
          field_simp [hRNormPos.ne']
        linarith
      have hv'In := hBallV hv'Mem i
      have hExpand : (Y *ᵥ eqOutput C D Gx Gu v') i =
          (Y *ᵥ eqOutput C D Gx Gu v) i + (r / (2 * ‖R_row‖)) * (R_row ⬝ᵥ R_row) := by
        simp only [eqOutput, Matrix.mulVec_mulVec, v', Matrix.mulVec_add, Matrix.mulVec_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 2
      have hSelfPos : 0 < R_row ⬝ᵥ R_row :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
          (Ne.symm (dotProduct_self_eq_zero.not.mpr hR))
      have hGt : h i < (Y *ᵥ eqOutput C D Gx Gu v') i := by
        rw [hExpand, hEq]
        linarith [mul_pos (by positivity : 0 < r / (2 * ‖R_row‖)) hSelfPos]
      linarith

/-- **Interior neighborhood inclusion**: if $A - B K$ is Schur stable,
$0 \in \mathrm{Int}\,\mathcal{Y}$, and $v \in \mathrm{Int}\,\mathcal{V}$, then
$\bar{x}_v \in \mathrm{Int}\,\mathcal{O}_\infty(v)$. -/
theorem eqState_mem_interior_maxAdmissibleSetSlice [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [Fintype ιy] [Fintype ιv] [Finite ιc]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    (hSchur : (A - B * K).IsSchurStable)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hZero : (0 : ιy → ℝ) ∈ interior (constraintSet Y h))
    {v : ιv → ℝ} (hv : v ∈ interior (admissibleRefSet C D Gx Gu Y h)) :
    eqState Gx v ∈ interior (maxAdmissibleSetSlice A B C D Gx Gu K Y h v) := by
  have := Fintype.ofFinite ιc
  rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_ball.mem_iff]
  have hTendsto : Tendsto (fun k : ℕ ↦ (A - B * K) ^ k) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hSchur
  have hEntryBound : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ k : ℕ, ∀ i j : ιx, |((A - B * K) ^ k) i j| ≤ M₀ := by
    have hEv : ∀ᶠ k : ℕ in atTop, ∀ i j : ιx, |((A - B * K) ^ k) i j| ≤ 1 := by
      have hPi : ∀ i : ιx, ∀ j : ιx, ∀ᶠ k : ℕ in atTop, |((A - B * K) ^ k) i j| ≤ 1 := by
        intro i j
        have hComp : Tendsto (fun k : ℕ ↦ ((A - B * K) ^ k) i j) atTop (𝓝 0) :=
          (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hTendsto) i)) j
        have hBall := Metric.tendsto_nhds.mp hComp 1 zero_lt_one
        refine hBall.mono fun k hk ↦ ?_
        rw [Real.dist_eq, sub_zero] at hk
        exact le_of_lt hk
      exact Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hPi i j
    rw [Filter.eventually_atTop] at hEv
    obtain ⟨K₀, hK₀⟩ := hEv
    have hSum0 : 0 ≤ ∑ m ∈ Finset.range K₀, ∑ i' : ιx, ∑ j' : ιx,
        |((A - B * K) ^ m) i' j'| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨1 + ∑ m ∈ Finset.range K₀, ∑ i : ιx, ∑ j : ιx, |((A - B * K) ^ m) i j|,
      by linarith, fun k i j ↦ ?_⟩
    by_cases hk : K₀ ≤ k
    · have hLe1 := hK₀ k hk i j
      linarith
    · push Not at hk
      have hMem : k ∈ Finset.range K₀ := Finset.mem_range.mpr hk
      have hLeInner : |((A - B * K) ^ k) i j| ≤ ∑ j' : ιx, |((A - B * K) ^ k) i j'| :=
        Finset.single_le_sum (f := fun j' : ιx ↦ |((A - B * K) ^ k) i j'|)
          (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hLeMid : (∑ j' : ιx, |((A - B * K) ^ k) i j'|) ≤
          ∑ i' : ιx, ∑ j' : ιx, |((A - B * K) ^ k) i' j'| :=
        Finset.single_le_sum (f := fun i' : ιx ↦ ∑ j' : ιx, |((A - B * K) ^ k) i' j'|)
          (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have hLeOuter : (∑ i' : ιx, ∑ j' : ιx, |((A - B * K) ^ k) i' j'|) ≤
          ∑ m ∈ Finset.range K₀, ∑ i' : ιx, ∑ j' : ιx, |((A - B * K) ^ m) i' j'| :=
        Finset.single_le_sum
          (f := fun m : ℕ ↦ ∑ i' : ιx, ∑ j' : ιx, |((A - B * K) ^ m) i' j'|)
          (fun m _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hMem
      linarith
  obtain ⟨M₀, hM₀Pos, hEntryLe⟩ := hEntryBound
  have hRowBound : ∀ i : ιc, ∃ δi : ℝ, 0 < δi ∧
      ∀ k : ℕ, ∀ x : ιx → ℝ, ‖x - eqState Gx v‖ < δi →
        (Y *ᵥ (constrainedOutput C D (lqrTraj A B Gx K x v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v))) i ≤ h i := by
    intro i
    rcases slack_pos_of_mem_interior_admissibleRefSet hZero hv i with ⟨hRow, hh⟩ | hSlack
    · refine ⟨1, zero_lt_one, fun k x _ ↦ ?_⟩
      have hZeroRow : (Y *ᵥ (constrainedOutput C D (lqrTraj A B Gx K x v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v))) i = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun j _ ↦ by
          have hj := congrFun hRow j
          simp only [Matrix.row_apply, Pi.zero_apply] at hj
          simp [hj]
      rw [hZeroRow]; exact hh
    · set slack : ℝ := h i - (Y *ᵥ eqOutput C D Gx Gu v) i
      have hSlackPos : 0 < slack := sub_pos.mpr hSlack
      set W : Matrix ιc ιx ℝ := Y * (C - D * K)
      set C_row : ℝ := (∑ j : ιx, |W i j|) * ((Fintype.card ιx : ℝ) * M₀) + 1
      have hCRowPos : 0 < C_row := by
        have hSumNonneg : 0 ≤ ∑ j : ιx, |W i j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
        positivity
      refine ⟨slack / C_row, div_pos hSlackPos hCRowPos, fun k x hx ↦ ?_⟩
      set e_k : ιx → ℝ := ((A - B * K) ^ k) *ᵥ (x - eqState Gx v)
      have hOutEq : constrainedOutput C D (lqrTraj A B Gx K x v k)
          (lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v k) v) =
          eqOutput C D Gx Gu v + (C - D * K) *ᵥ e_k := by
        have hCG : (C * Gx) *ᵥ v = C *ᵥ (Gx *ᵥ v) := (Matrix.mulVec_mulVec v C Gx).symm
        have hDG : (D * Gu) *ᵥ v = D *ᵥ (Gu *ᵥ v) := (Matrix.mulVec_mulVec v D Gu).symm
        have hDK : (D * K) *ᵥ e_k = D *ᵥ (K *ᵥ e_k) := (Matrix.mulVec_mulVec e_k D K).symm
        dsimp only [e_k, eqState] at hDK
        simp only [constrainedOutput, lqrTraj, lqrTrackingFeedback, eqOutput, eqState, eqControl,
          add_sub_cancel_left]
        rw [Matrix.mulVec_add, Matrix.mulVec_sub (A := D), Matrix.sub_mulVec,
          Matrix.add_mulVec, hCG, hDG, ← hDK]
        ext j
        simp only [Pi.add_apply, Pi.sub_apply]
        dsimp only [e_k, eqState]
        ring
      have hAssoc : (Y * (C - D * K)) *ᵥ e_k = Y *ᵥ ((C - D * K) *ᵥ e_k) :=
        (Matrix.mulVec_mulVec e_k Y (C - D * K)).symm
      rw [hOutEq, Matrix.mulVec_add, Pi.add_apply, ← hAssoc]
      have hPowNorm : ‖e_k‖ ≤ ((Fintype.card ιx : ℝ) * M₀) * ‖x - eqState Gx v‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro a
        simp only [e_k, Matrix.mulVec, dotProduct, Real.norm_eq_abs]
        calc
          |∑ b : ιx, ((A - B * K) ^ k) a b * (x - eqState Gx v) b|
              ≤ ∑ b : ιx, |((A - B * K) ^ k) a b * (x - eqState Gx v) b| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : ιx, |((A - B * K) ^ k) a b| * |(x - eqState Gx v) b| := by
                refine Finset.sum_congr rfl fun b _ ↦ abs_mul _ _
          _ ≤ ∑ _b : ιx, M₀ * ‖x - eqState Gx v‖ := by
                refine Finset.sum_le_sum fun b _ ↦
                  mul_le_mul (hEntryLe k a b) (norm_le_pi_norm (x - eqState Gx v) b)
                    (abs_nonneg _) (le_of_lt hM₀Pos)
          _ = ((Fintype.card ιx : ℝ) * M₀) * ‖x - eqState Gx v‖ := by
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                ring
      have hDotBound : |(W *ᵥ e_k) i| ≤ (∑ j : ιx, |W i j|) * ‖e_k‖ := by
        simp only [Matrix.mulVec, dotProduct]
        calc
          |∑ j : ιx, W i j * e_k j| ≤ ∑ j : ιx, |W i j * e_k j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : ιx, |W i j| * |e_k j| := by
              refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ ∑ j : ιx, |W i j| * ‖e_k‖ := by
              refine Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (norm_le_pi_norm e_k j) (abs_nonneg _)
          _ = (∑ j : ιx, |W i j|) * ‖e_k‖ := (Finset.sum_mul _ _ _).symm
      have hTermLt : (W *ᵥ e_k) i < slack := by
        have hLe1 : (W *ᵥ e_k) i ≤ |(W *ᵥ e_k) i| := le_abs_self _
        have hSumNonneg : 0 ≤ ∑ j : ιx, |W i j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
        have hLe2 : (∑ j : ιx, |W i j|) * ‖e_k‖ ≤ C_row * ‖x - eqState Gx v‖ := by
          have : (∑ j : ιx, |W i j|) * (((Fintype.card ιx : ℝ) * M₀) * ‖x - eqState Gx v‖) ≤
              C_row * ‖x - eqState Gx v‖ := by
            dsimp only [C_row]
            nlinarith [norm_nonneg (x - eqState Gx v)]
          exact (mul_le_mul_of_nonneg_left hPowNorm hSumNonneg).trans this
        have hLt3 : C_row * ‖x - eqState Gx v‖ < slack := by
          have := mul_lt_mul_of_pos_left hx hCRowPos
          rwa [mul_div_cancel₀ _ hCRowPos.ne'] at this
        linarith
      dsimp only [slack] at hTermLt
      linarith
  choose δ hδPos hδBound using hRowBound
  by_cases hEmpty : IsEmpty ιc
  · refine ⟨1, zero_lt_one, fun x _ k i ↦ hEmpty.elim i⟩
  · have : Nonempty ιc := not_isEmpty_iff.mp hEmpty
    set δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδMinPos : 0 < δ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδPos i
    refine ⟨δ_min, hδMinPos, fun x hx k i ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact hδBound i k x (lt_of_lt_of_le hx (Finset.inf'_le _ (Finset.mem_univ i)))

end MaximalAdmissibleSet

/-! ### 3. Parametric Tracking MPC Optimal Control Problem $\mathcal{P}_N(x, v)$ -/

section ParametricMPC

variable {ιx ιu ιy ιz ιv ιc : Type*}

/-- Predicted state sequence $\xi = (\xi_0, \dots, \xi_N)$ generated by initial state $x$
and control sequence $\mu = (\mu_0, \dots, \mu_{N-1})$. -/
def mpcStateSeq [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (x : ιx → ℝ) {N : ℕ} (μ : Fin N → (ιu → ℝ)) (k : ℕ) : ιx → ℝ :=
  Matrix.controlTrajectory A B x (fun t ↦ if ht : t < N then μ ⟨t, ht⟩ else 0) k

/-- At $k = 0$, `mpcStateSeq` equals $x$. -/
@[simp, grind =]
lemma mpcStateSeq_zero [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (x : ιx → ℝ) {N : ℕ} (μ : Fin N → (ιu → ℝ)) :
    mpcStateSeq A B x μ 0 = x := rfl

/-- Step recursion for `mpcStateSeq` at $i : \mathrm{Fin}\,N$. -/
@[simp, grind =]
lemma mpcStateSeq_succ_fin [Fintype ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (x : ιx → ℝ) {N : ℕ} (μ : Fin N → (ιu → ℝ))
    (i : Fin N) :
    mpcStateSeq A B x μ (i.val + 1) = A *ᵥ mpcStateSeq A B x μ i.val + B *ᵥ μ i := by
  simp [mpcStateSeq, Matrix.controlTrajectory_succ, i.isLt]

/-- Tracking MPC finite-horizon cost functional:
$J_N(x, v, \mu) = \lVert \xi_N - \bar{x}_v \rVert_P^2 + \sum_{i=0}^{N-1}
(\lVert \xi_i - \bar{x}_v \rVert_Q^2 + \lVert \mu_i - \bar{u}_v \rVert_R^2)$. -/
def mpcCost [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) {N : ℕ} (μ : Fin N → (ιu → ℝ)) : ℝ :=
  let xBar := eqState Gx v
  let uBar := eqControl Gu v
  let ξ := mpcStateSeq A B x μ
  ((ξ N - xBar) ⬝ᵥ (P *ᵥ (ξ N - xBar))) +
    ∑ i : Fin N, (((ξ i.val - xBar) ⬝ᵥ (Q *ᵥ (ξ i.val - xBar))) +
      ((μ i - uBar) ⬝ᵥ (R *ᵥ (μ i - uBar))))

/-- Definitional formula for `mpcCost`. -/
theorem mpcCost_def [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) {N : ℕ} (μ : Fin N → (ιu → ℝ)) :
    mpcCost A B Q R P Gx Gu x v μ =
      ((mpcStateSeq A B x μ N - eqState Gx v) ⬝ᵥ
          (P *ᵥ (mpcStateSeq A B x μ N - eqState Gx v))) +
        ∑ i : Fin N,
          (((mpcStateSeq A B x μ i.val - eqState Gx v) ⬝ᵥ
              (Q *ᵥ (mpcStateSeq A B x μ i.val - eqState Gx v))) +
            ((μ i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i - eqControl Gu v)))) :=
  rfl

/-- Feasibility of control sequence $\mu$ for $\mathcal{P}_N(x, v)$. -/
def IsMPCFeasible [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ) (μ : Fin N → (ιu → ℝ)) : Prop :=
  (∀ i : Fin N, constrainedOutput C D (mpcStateSeq A B x μ i.val) (μ i) ∈ constraintSet Y h) ∧
    (mpcStateSeq A B x μ N, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h

/-- Characterization of `IsMPCFeasible`. -/
theorem isMPCFeasible_iff [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {K : Matrix ιu ιx ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ} {μ : Fin N → (ιu → ℝ)} :
    IsMPCFeasible A B C D Gx Gu K Y h N x v μ ↔
      (∀ i : Fin N, constrainedOutput C D (mpcStateSeq A B x μ i.val) (μ i) ∈ constraintSet Y h) ∧
        (mpcStateSeq A B x μ N, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h :=
  Iff.rfl

/-- Feasible parameter set $\Gamma_N \subseteq \mathbb{R}^{\iota_x} \times \mathbb{R}^{\iota_v}$
for $\mathcal{P}_N(x, v)$. -/
def feasibleParamSet [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (N : ℕ) : Set ((ιx → ℝ) × (ιv → ℝ)) :=
  { p | ∃ μ : Fin N → (ιu → ℝ), IsMPCFeasible A B C D Gx Gu K Y h N p.1 p.2 μ }

/-- Constant-$v$ slice $\Gamma_N(v) = \{ x \in \mathbb{R}^{\iota_x} \mid
(x, v) \in \Gamma_N \}$. -/
def feasibleParamSetSlice [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ) (N : ℕ) (v : ιv → ℝ) : Set (ιx → ℝ) :=
  { x : ιx → ℝ | (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N }

/-- Optimal value function $V_N(x, v) = \inf \{ J_N(x, v, \mu) \mid \mu \text{ feasible} \}$
of $\mathcal{P}_N(x, v)$. -/
noncomputable def mpcOptimalValue [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ) : ℝ :=
  sInf { val : ℝ | ∃ μ : Fin N → (ιu → ℝ),
    IsMPCFeasible A B C D Gx Gu K Y h N x v μ ∧ val = mpcCost A B Q R P Gx Gu x v μ }

/-- Nonnegativity of `mpcCost` when $Q \succeq 0$, $R \succeq 0$, and $P \succeq 0$. -/
theorem mpcCost_nonneg [Fintype ιx] [Fintype ιu] [Fintype ιv]
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) {N : ℕ} (μ : Fin N → (ιu → ℝ)) :
    0 ≤ mpcCost A B Q R P Gx Gu x v μ := by
  dsimp only [mpcCost]
  have h1 : 0 ≤ (mpcStateSeq A B x μ N - eqState Gx v) ⬝ᵥ
      (P *ᵥ (mpcStateSeq A B x μ N - eqState Gx v)) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _
  have h2 : 0 ≤ ∑ i : Fin N,
      (((mpcStateSeq A B x μ i.val - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (mpcStateSeq A B x μ i.val - eqState Gx v))) +
        ((μ i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i - eqControl Gu v)))) := by
    refine Finset.sum_nonneg fun i _ ↦ add_nonneg ?_ ?_
    · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _
    · simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg _
  exact add_nonneg h1 h2

/-- Stage-$0$ lower bound $\lVert x - \bar{x}_v \rVert_Q^2 \le J_N(x, v, \mu)$ for $N \ge 1$. -/
theorem stageZero_le_mpcCost [Fintype ιx] [Fintype ιu] [Fintype ιv]
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) {N : ℕ} (hN : 1 ≤ N) (μ : Fin N → (ιu → ℝ)) :
    ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) ≤ mpcCost A B Q R P Gx Gu x v μ := by
  dsimp only [mpcCost]
  have hTermP : 0 ≤ (mpcStateSeq A B x μ N - eqState Gx v) ⬝ᵥ
      (P *ᵥ (mpcStateSeq A B x μ N - eqState Gx v)) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _
  let i₀ : Fin N := ⟨0, hN⟩
  have hSingle : ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) ≤
      ((mpcStateSeq A B x μ i₀.val - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (mpcStateSeq A B x μ i₀.val - eqState Gx v))) +
        ((μ i₀ - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i₀ - eqControl Gu v))) := by
    have hR0 : 0 ≤ (μ i₀ - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i₀ - eqControl Gu v)) := by
      simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg _
    have hi₀ : mpcStateSeq A B x μ i₀.val = x := rfl
    rw [hi₀]
    linarith
  have hSumLe : ((mpcStateSeq A B x μ i₀.val - eqState Gx v) ⬝ᵥ
      (Q *ᵥ (mpcStateSeq A B x μ i₀.val - eqState Gx v))) +
      ((μ i₀ - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i₀ - eqControl Gu v))) ≤
      ∑ i : Fin N, (((mpcStateSeq A B x μ i.val - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (mpcStateSeq A B x μ i.val - eqState Gx v))) +
        ((μ i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i - eqControl Gu v)))) := by
    exact Finset.single_le_sum
      (f := fun i : Fin N ↦
        ((mpcStateSeq A B x μ i.val - eqState Gx v) ⬝ᵥ
            (Q *ᵥ (mpcStateSeq A B x μ i.val - eqState Gx v))) +
          ((μ i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ i - eqControl Gu v))))
      (fun i _ ↦ add_nonneg
        (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _)
        (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg _))
      (Finset.mem_univ i₀)
  linarith

/-- Lower bound $0 \le V_N(x, v)$ on `mpcOptimalValue` whenever $(x, v) \in \Gamma_N$. -/
theorem mpcOptimalValue_nonneg [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ}
    (hx : (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N) :
    0 ≤ mpcOptimalValue A B C D Q R P Gx Gu K Y h N x v := by
  obtain ⟨μ₀, hFeas₀⟩ := hx
  refine Real.sInf_nonneg ?_
  rintro val ⟨μ, _, rfl⟩
  exact mpcCost_nonneg hQ hR hP A B Gx Gu x v μ

/-- Any feasible control sequence $\mu$ satisfies $V_N(x, v) \le J_N(x, v, \mu)$. -/
theorem mpcOptimalValue_le_mpcCost [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    {N : ℕ} {x : ιx → ℝ} {v : ιv → ℝ} {μ : Fin N → (ιu → ℝ)}
    (hFeas : IsMPCFeasible A B C D Gx Gu K Y h N x v μ) :
    mpcOptimalValue A B C D Q R P Gx Gu K Y h N x v ≤ mpcCost A B Q R P Gx Gu x v μ := by
  refine csInf_le ⟨0, ?_⟩ ⟨μ, hFeas, rfl⟩
  rintro val ⟨μ', _, rfl⟩
  exact mpcCost_nonneg hQ hR hP A B Gx Gu x v μ'

/-- Stage-$0$ lower bound $\lVert x - \bar{x}_v \rVert_Q^2 \le V_N(x, v)$ for $N \ge 1$ and
$(x, v) \in \Gamma_N$. -/
theorem stageZero_le_mpcOptimalValue [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    {N : ℕ} (hN : 1 ≤ N) {x : ιx → ℝ} {v : ιv → ℝ}
    (hx : (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N) :
    ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) ≤
      mpcOptimalValue A B C D Q R P Gx Gu K Y h N x v := by
  obtain ⟨μ₀, hFeas₀⟩ := hx
  refine le_csInf ⟨mpcCost A B Q R P Gx Gu x v μ₀, μ₀, hFeas₀, rfl⟩ ?_
  rintro val ⟨μ, _, rfl⟩
  exact stageZero_le_mpcCost hQ hR hP A B Gx Gu x v hN μ

/-- **LQR rollout candidate** on $\mathcal{O}_\infty$: when $(x, v) \in \mathcal{O}_\infty$, the
horizon-$N$ LQR tracking sequence $\mu_i^{\mathrm{LQR}} = u_{\mathrm{LQR}}(x_i^{\mathrm{LQR}}, v)$
is feasible for $\mathcal{P}_N(x, v)$ and achieves cost $\lVert x - \bar{x}_v \rVert_P^2$
under the DARE. -/
def lqrRolloutControlSeq [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) (N : ℕ) : Fin N → (ιu → ℝ) :=
  fun i ↦ lqrTrackingFeedback Gx Gu K (lqrTraj A B Gx K x v i.val) v

/-- State sequence generated by `lqrRolloutControlSeq` agrees with `lqrTraj` for all $k \le N$. -/
theorem mpcStateSeq_lqrRolloutControlSeq [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ} {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    mpcStateSeq A B x (lqrRolloutControlSeq A B Gx Gu K x v N) k = lqrTraj A B Gx K x v k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkLt : k < N := Nat.lt_of_succ_le hk
    have hStep : mpcStateSeq A B x (lqrRolloutControlSeq A B Gx Gu K x v N) (k + 1) =
        A *ᵥ mpcStateSeq A B x (lqrRolloutControlSeq A B Gx Gu K x v N) k +
          B *ᵥ lqrRolloutControlSeq A B Gx Gu K x v N ⟨k, hkLt⟩ :=
      mpcStateSeq_succ_fin A B x _ ⟨k, hkLt⟩
    rw [hStep, ih (Nat.le_of_succ_le hk), lqrRolloutControlSeq, lqrTraj_succ hEq]

/-- Feasibility and DARE value bound $V_N(x, v) \le \lVert x - \bar{x}_v \rVert_P^2$ on
$\mathcal{O}_\infty$. -/
theorem mpcOptimalValue_le_quad_P_of_mem_maxAdmissibleSet [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} (N : ℕ) {x : ιx → ℝ} {v : ιv → ℝ}
    (hx : (x, v) ∈ maxAdmissibleSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h) :
    IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v
      (lqrRolloutControlSeq A B Gx Gu (Matrix.lqrGain A B R P) x v N) ∧
    mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v ≤
      (x - eqState Gx v) ⬝ᵥ (P *ᵥ (x - eqState Gx v)) := by
  set K := Matrix.lqrGain A B R P
  set μ_lqr := lqrRolloutControlSeq A B Gx Gu K x v N
  have hFeas : IsMPCFeasible A B C D Gx Gu K Y h N x v μ_lqr := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [mpcStateSeq_lqrRolloutControlSeq hEq K x v N (Nat.le_of_lt i.isLt)]
      exact hx i.val
    · rw [mpcStateSeq_lqrRolloutControlSeq hEq K x v N le_rfl]
      intro k
      simp only [lqrTraj, add_sub_cancel_left]
      have hPow : ((A - B * K) ^ k * (A - B * K) ^ N) *ᵥ (x - eqState Gx v) =
          ((A - B * K) ^ k) *ᵥ (((A - B * K) ^ N) *ᵥ (x - eqState Gx v)) :=
        (Matrix.mulVec_mulVec (x - eqState Gx v) ((A - B * K) ^ k) ((A - B * K) ^ N)).symm
      rw [← hPow, ← pow_add, Nat.add_comm k N]
      exact hx (N + k)
  refine ⟨hFeas, ?_⟩
  have hCostEq : mpcCost A B Q R P Gx Gu x v μ_lqr =
      (x - eqState Gx v) ⬝ᵥ (P *ᵥ (x - eqState Gx v)) := by
    dsimp only [mpcCost]
    have hErrorTraj : ∀ k ≤ N, mpcStateSeq A B x μ_lqr k - eqState Gx v =
        Matrix.controlTrajectory A B (x - eqState Gx v)
          (fun t ↦ if ht : t < N then μ_lqr ⟨t, ht⟩ - eqControl Gu v else 0) k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkLt : k < N := Nat.lt_of_succ_le hk
        rw [mpcStateSeq_succ_fin A B x μ_lqr ⟨k, hkLt⟩, Matrix.controlTrajectory_succ]
        simp only [hkLt, dite_true]
        have hFixed := (eqState_fixed (C := (0 : Matrix PUnit.{1} ιx ℝ)) (D := 0) hEq v).1
        rw [← ih (Nat.le_of_succ_le hk), Matrix.mulVec_sub (A := A), Matrix.mulVec_sub (A := B)]
        ext j
        have hFj := congrFun hFixed j
        simp only [Pi.add_apply, Pi.sub_apply] at hFj ⊢
        linarith
    have hTele := Matrix.sum_stageCost_eq_of_dare (Q := Q) hR hP hdare N (x - eqState Gx v)
      (fun t ↦ if ht : t < N then μ_lqr ⟨t, ht⟩ - eqControl Gu v else 0)
    have hZeroGain : ∀ k ∈ Finset.range N,
        ((if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0) +
          K *ᵥ Matrix.controlTrajectory A B (x - eqState Gx v)
            (fun t ↦ if ht : t < N then μ_lqr ⟨t, ht⟩ - eqControl Gu v else 0) k) = 0 := by
      intro k hk
      have hkLt : k < N := Finset.mem_range.mp hk
      rw [← hErrorTraj k (Nat.le_of_lt hkLt),
        mpcStateSeq_lqrRolloutControlSeq hEq K x v N (Nat.le_of_lt hkLt)]
      simp [hkLt, μ_lqr, lqrRolloutControlSeq, lqrTrackingFeedback]
    have hGainSumZero : (∑ k ∈ Finset.range N,
        ((if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0) +
          K *ᵥ Matrix.controlTrajectory A B (x - eqState Gx v)
            (fun t ↦ if ht : t < N then μ_lqr ⟨t, ht⟩ - eqControl Gu v else 0) k) ⬝ᵥ
          (Matrix.lqrControlHessian B R P *ᵥ
            ((if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0) +
              K *ᵥ Matrix.controlTrajectory A B (x - eqState Gx v)
                (fun t ↦ if ht : t < N then μ_lqr ⟨t, ht⟩ - eqControl Gu v else 0) k))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hZeroGain k hk]
      simp
    have hTele' : (∑ k ∈ Finset.range N,
        (((mpcStateSeq A B x μ_lqr k - eqState Gx v) ⬝ᵥ
            (Q *ᵥ (mpcStateSeq A B x μ_lqr k - eqState Gx v))) +
          ((if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0) ⬝ᵥ
            (R *ᵥ (if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0))))) =
        (x - eqState Gx v) ⬝ᵥ (P *ᵥ (x - eqState Gx v)) -
          (mpcStateSeq A B x μ_lqr N - eqState Gx v) ⬝ᵥ
            (P *ᵥ (mpcStateSeq A B x μ_lqr N - eqState Gx v)) := by
      have hT := hTele
      rw [← hErrorTraj N le_rfl] at hT
      have hLeft : (∑ k ∈ Finset.range N,
          (Matrix.controlTrajectory A B (x - eqState Gx v)
              (fun t ↦ if ht : t < N then μ_lqr ⟨t, ht⟩ - eqControl Gu v else 0) k ⬝ᵥ
            (Q *ᵥ Matrix.controlTrajectory A B (x - eqState Gx v)
              (fun t ↦ if ht : t < N then μ_lqr ⟨t, ht⟩ - eqControl Gu v else 0) k) +
            (if ht : k < N then μ_lqr ⟨k, ht⟩ - eqControl Gu v else 0) ⬝ᵥ
              (R *ᵥ (if ht : k < N then μ_lqr ⟨k, ht⟩ - eqControl Gu v else 0)))) =
          ∑ k ∈ Finset.range N,
            (((mpcStateSeq A B x μ_lqr k - eqState Gx v) ⬝ᵥ
              (Q *ᵥ (mpcStateSeq A B x μ_lqr k - eqState Gx v))) +
            ((if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0) ⬝ᵥ
              (R *ᵥ (if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0)))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← hErrorTraj k (Nat.le_of_lt (Finset.mem_range.mp hk))]
      rw [hLeft, hGainSumZero, add_zero] at hT
      exact hT
    have hDiffTerm : ∀ k ∈ Finset.range N,
        ((if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0) ⬝ᵥ
          (R *ᵥ (if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0))) =
        ((if hk : k < N then μ_lqr ⟨k, hk⟩ else 0) - eqControl Gu v) ⬝ᵥ
          (R *ᵥ ((if hk : k < N then μ_lqr ⟨k, hk⟩ else 0) - eqControl Gu v)) := by
      intro k hk
      have hkLt : k < N := Finset.mem_range.mp hk
      simp [hkLt]
    have hTele'' : (∑ k ∈ Finset.range N,
        (((mpcStateSeq A B x μ_lqr k - eqState Gx v) ⬝ᵥ
            (Q *ᵥ (mpcStateSeq A B x μ_lqr k - eqState Gx v))) +
          ((if hk : k < N then μ_lqr ⟨k, hk⟩ else 0) - eqControl Gu v) ⬝ᵥ
            (R *ᵥ ((if hk : k < N then μ_lqr ⟨k, hk⟩ else 0) - eqControl Gu v)))) =
        (x - eqState Gx v) ⬝ᵥ (P *ᵥ (x - eqState Gx v)) -
          (mpcStateSeq A B x μ_lqr N - eqState Gx v) ⬝ᵥ
            (P *ᵥ (mpcStateSeq A B x μ_lqr N - eqState Gx v)) := by
      calc
        _ = (∑ k ∈ Finset.range N,
            (((mpcStateSeq A B x μ_lqr k - eqState Gx v) ⬝ᵥ
                (Q *ᵥ (mpcStateSeq A B x μ_lqr k - eqState Gx v))) +
              ((if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0) ⬝ᵥ
                (R *ᵥ (if hk : k < N then μ_lqr ⟨k, hk⟩ - eqControl Gu v else 0))))) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hDiffTerm k hk]
        _ = _ := hTele'
    have hFinSum : (∑ i : Fin N,
        (((mpcStateSeq A B x μ_lqr i.val - eqState Gx v) ⬝ᵥ
            (Q *ᵥ (mpcStateSeq A B x μ_lqr i.val - eqState Gx v))) +
          ((μ_lqr i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ_lqr i - eqControl Gu v))))) =
        (x - eqState Gx v) ⬝ᵥ (P *ᵥ (x - eqState Gx v)) -
          (mpcStateSeq A B x μ_lqr N - eqState Gx v) ⬝ᵥ
            (P *ᵥ (mpcStateSeq A B x μ_lqr N - eqState Gx v)) := by
      have hFinEq : (∑ i : Fin N,
          (((mpcStateSeq A B x μ_lqr i.val - eqState Gx v) ⬝ᵥ
              (Q *ᵥ (mpcStateSeq A B x μ_lqr i.val - eqState Gx v))) +
            ((μ_lqr i - eqControl Gu v) ⬝ᵥ (R *ᵥ (μ_lqr i - eqControl Gu v))))) =
          ∑ k ∈ Finset.range N,
            (((mpcStateSeq A B x μ_lqr k - eqState Gx v) ⬝ᵥ
                (Q *ᵥ (mpcStateSeq A B x μ_lqr k - eqState Gx v))) +
              (((if hk : k < N then μ_lqr ⟨k, hk⟩ else 0) - eqControl Gu v) ⬝ᵥ
                (R *ᵥ ((if hk : k < N then μ_lqr ⟨k, hk⟩ else 0) - eqControl Gu v)))) := by
        refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
          (fun i₁ _ i₂ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ ?_)
        simp [i.isLt]
      rw [hFinEq, hTele'']
    linarith
  rw [← hCostEq]
  exact mpcOptimalValue_le_mpcCost hQ hR.posSemidef hP Gx Gu K Y h hFeas

/-- Optimal control sequence $\mu^*(x, v)$ attaining `mpcOptimalValue` on $\Gamma_N$, together
with the MPC feedback policy $u^*(x, v) = \Xi \mu^*(x, v) = \mu_0^*(x, v)$. -/
def IsMPCOptimal [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ) (μ : Fin N → (ιu → ℝ)) : Prop :=
  IsMPCFeasible A B C D Gx Gu K Y h N x v μ ∧
    mpcCost A B Q R P Gx Gu x v μ = mpcOptimalValue A B C D Q R P Gx Gu K Y h N x v

/-- Selector matrix $\Xi = [I_{\iota_u} \ 0 \ \dots \ 0]$ extracting the first control move
$\mu_0$ from $\mu = (\mu_0, \dots, \mu_{N-1})$. -/
def firstControlSelector [DecidableEq ιu] (N : ℕ) [NeZero N] :
    Matrix ιu (Fin N × ιu) ℝ :=
  Matrix.of fun i p ↦ if p.1 = 0 ∧ p.2 = i then 1 else 0

/-- Action of `firstControlSelector` on a flattened control sequence equals $\mu_0$. -/
theorem firstControlSelector_mulVec [Fintype ιu] [DecidableEq ιu] (N : ℕ) [NeZero N]
    (μ : Fin N → (ιu → ℝ)) :
    firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) = μ 0 := by
  ext i
  simp only [firstControlSelector, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (0, i)]
  · simp
  · intro p _ hp
    have hCond : ¬(p.1 = 0 ∧ p.2 = i) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
    simp [hCond]
  · intro hMem
    exact absurd (Finset.mem_univ _) hMem

/-- **Prediction rollout matrix**
$S \in M_{(\mathrm{Fin}\,(N+1) \times \iota_x), (\mathrm{Fin}\,N \times \iota_u)}(\mathbb{R})$
mapping a flattened control sequence $\mu$ to the zero-initial-state trajectory
$(\xi_0, \dots, \xi_N)$. -/
def predictionMatrix [Fintype ιx] [DecidableEq ιx]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × ιx) (Fin N × ιu) ℝ :=
  Matrix.of fun k p ↦ if p.1.val < k.1.val then (A ^ (k.1.val - 1 - p.1.val) * B) k.2 p.2 else 0

/-- Action of `predictionMatrix` on a flattened control sequence recovers `mpcStateSeq A B 0 μ`. -/
theorem predictionMatrix_mulVec [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ) (N : ℕ) (μ : Fin N → (ιu → ℝ))
    (k : Fin (N + 1)) (i : ιx) :
    (predictionMatrix A B N *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2)) (k, i) =
      mpcStateSeq A B 0 μ k.val i := by
  simp only [predictionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, mpcStateSeq,
    Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  have hRange : (∑ x : Fin N, ∑ y : ιu,
      (if x.val < k.val then (A ^ (k.val - 1 - x.val) * B) i y else 0) * μ x y) =
      ∑ j ∈ Finset.range N, ∑ y : ιu,
        (if j < k.val then (A ^ (k.val - 1 - j) * B) i y else 0) *
          (if hj : j < N then μ ⟨j, hj⟩ else 0) y := by
    refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.isLt)
      (fun x₁ _ x₂ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ ↦ ?_)
    simp [x.isLt]
  rw [hRange]
  have hSplit : ∀ j ∈ Finset.range N,
      (∑ y : ιu,
        (if j < k.val then (A ^ (k.val - 1 - j) * B) i y else 0) *
          (if hj : j < N then μ ⟨j, hj⟩ else 0) y) =
      if j < k.val then
        ((A ^ (k.val - 1 - j) * B) *ᵥ (if hj : j < N then μ ⟨j, hj⟩ else 0)) i
      else 0 := by
    intro j _
    by_cases hjk : j < k.val
    · simp [hjk, Matrix.mulVec, dotProduct]
    · simp [hjk]
  rw [Finset.sum_congr rfl hSplit, ← Finset.sum_filter]
  have hFilter : (Finset.range N).filter (fun j ↦ j < k.val) = Finset.range k.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (Nat.lt_succ_iff.mp k.isLt), h⟩⟩
  rw [hFilter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Block-diagonal state-weight matrix $\bar{Q} = \mathrm{diag}(2Q, \dots, 2Q, 2P)$ on
$\mathrm{Fin}\,(N + 1) \times \iota_x$. -/
def blockStateWeight
    (Q P : Matrix ιx ιx ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × ιx) (Fin (N + 1) × ιx) ℝ :=
  Matrix.of fun k₁ k₂ ↦
    if k₁.1 = k₂.1 then (if k₁.1.val = N then 2 * P k₁.2 k₂.2 else 2 * Q k₁.2 k₂.2) else 0

/-- Block-diagonal control-weight matrix $\bar{R} = \mathrm{diag}(2R, \dots, 2R)$ on
$\mathrm{Fin}\,N \times \iota_u$. -/
def blockControlWeight (R : Matrix ιu ιu ℝ) (N : ℕ) :
    Matrix (Fin N × ιu) (Fin N × ιu) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then 2 * R p.2 q.2 else 0

/-- Quadratic form of `blockControlWeight` equals $2 \sum_{i=0}^{N-1} \mu_i^\top R \mu_i$. -/
theorem dotProduct_blockControlWeight_mulVec [Fintype ιu]
    (R : Matrix ιu ιu ℝ) (N : ℕ) (μ : Fin N → (ιu → ℝ)) :
    let uFlat : Fin N × ιu → ℝ := fun p ↦ μ p.1 p.2
    uFlat ⬝ᵥ (blockControlWeight R N *ᵥ uFlat) =
      2 * ∑ i : Fin N, μ i ⬝ᵥ (R *ᵥ μ i) := by
  intro uFlat
  simp only [blockControlWeight, dotProduct, Matrix.mulVec, Matrix.of_apply, uFlat]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hMem; exact absurd (Finset.mem_univ _) hMem

/-- Quadratic form of `blockStateWeight` on a state trajectory $(\xi_0, \dots, \xi_N)$ equals
$2 (\xi_N^\top P \xi_N + \sum_{i=0}^{N-1} \xi_i^\top Q \xi_i)$. -/
theorem dotProduct_blockStateWeight_mulVec [Fintype ιx]
    (Q P : Matrix ιx ιx ℝ) (N : ℕ) (ξ : Fin (N + 1) → (ιx → ℝ)) :
    let xFlat : Fin (N + 1) × ιx → ℝ := fun p ↦ ξ p.1 p.2
    xFlat ⬝ᵥ (blockStateWeight Q P N *ᵥ xFlat) =
      2 * ((ξ (Fin.last N) ⬝ᵥ (P *ᵥ ξ (Fin.last N))) +
        ∑ i : Fin N, ξ i.castSucc ⬝ᵥ (Q *ᵥ ξ i.castSucc)) := by
  intro xFlat
  simp only [blockStateWeight, dotProduct, Matrix.mulVec, Matrix.of_apply, xFlat]
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hLast : (∑ a : ιx, ξ (Fin.last N) a * ∑ q : Fin (N + 1) × ιx,
      (if Fin.last N = q.1 then (if (Fin.last N).val = N then 2 * P a q.2 else 2 * Q a q.2)
        else 0) * ξ q.1 q.2) =
      2 * (ξ (Fin.last N) ⬝ᵥ (P *ᵥ ξ (Fin.last N))) := by
    simp only [Fin.val_last, ↓reduceIte, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last N)]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hMem; exact absurd (Finset.mem_univ _) hMem
  have hInit : (∑ i : Fin N, ∑ a : ιx, ξ i.castSucc a * ∑ q : Fin (N + 1) × ιx,
      (if i.castSucc = q.1 then (if i.castSucc.val = N then 2 * P a q.2 else 2 * Q a q.2)
        else 0) * ξ q.1 q.2) =
      2 * ∑ i : Fin N, ξ i.castSucc ⬝ᵥ (Q *ᵥ ξ i.castSucc) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiNe : i.castSucc.val ≠ N := Nat.ne_of_lt i.isLt
    simp only [hiNe, ↓reduceIte, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i.castSucc]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hMem; exact absurd (Finset.mem_univ _) hMem
  simp only [dotProduct, Matrix.mulVec] at hLast hInit ⊢
  rw [hLast, hInit]
  ring

/-- Positive definiteness of `blockControlWeight R N` when $R \succ 0$. -/
theorem posDef_blockControlWeight [Finite ιu]
    {R : Matrix ιu ιu ℝ} (hR : R.PosDef) (N : ℕ) :
    (blockControlWeight R N).PosDef := by
  have := Fintype.ofFinite ιu
  have hSymm : (blockControlWeight R N).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, blockControlWeight, Matrix.of_apply]
    by_cases hpq : p.1 = q.1
    · simp only [hpq, ↓reduceIte]
      exact congrArg (2 * ·) (hR.isHermitian.isSymm.apply q.2 p.2).symm
    · simp [hpq, Ne.symm hpq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
  intro uFlat hu
  simp only [star_trivial]
  have hEq := dotProduct_blockControlWeight_mulVec R N (fun i a ↦ uFlat (i, a))
  dsimp only at hEq
  rw [hEq]
  have hExists : ∃ p : Fin N × ιu, uFlat p ≠ 0 := Function.ne_iff.mp hu
  obtain ⟨⟨i₀, a₀⟩, hNe⟩ := hExists
  have hNonneg : ∀ i : Fin N, 0 ≤ (fun a ↦ uFlat (i, a)) ⬝ᵥ (R *ᵥ fun a ↦ uFlat (i, a)) :=
    fun i ↦ by simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
  have hPos0 : 0 < (fun a ↦ uFlat (i₀, a)) ⬝ᵥ (R *ᵥ fun a ↦ uFlat (i₀, a)) := by
    have hVecNe : (fun a ↦ uFlat (i₀, a)) ≠ 0 := fun hZero ↦ hNe (congrFun hZero a₀)
    simpa only [star_trivial] using hR.dotProduct_mulVec_pos hVecNe
  have hSumPos : 0 < ∑ i : Fin N, (fun a ↦ uFlat (i, a)) ⬝ᵥ (R *ᵥ fun a ↦ uFlat (i, a)) :=
    lt_of_lt_of_le hPos0 (Finset.single_le_sum (fun i _ ↦ hNonneg i) (Finset.mem_univ i₀))
  linarith

/-- Positive semidefiniteness of `blockStateWeight Q P N` when $Q \succeq 0$ and $P \succeq 0$. -/
theorem posSemidef_blockStateWeight [Finite ιx]
    {Q P : Matrix ιx ιx ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef) (N : ℕ) :
    (blockStateWeight Q P N).PosSemidef := by
  have := Fintype.ofFinite ιx
  have hSymm : (blockStateWeight Q P N).IsSymm := by
    ext p q
    simp only [Matrix.transpose_apply, blockStateWeight, Matrix.of_apply]
    by_cases hpq : p.1 = q.1
    · rw [hpq]
      simp only [↓reduceIte]
      split_ifs
      · exact congrArg (2 * ·) (hP.isHermitian.isSymm.apply q.2 p.2).symm
      · exact congrArg (2 * ·) (hQ.isHermitian.isSymm.apply q.2 p.2).symm
    · simp [hpq, Ne.symm hpq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
  intro xFlat
  simp only [star_trivial]
  have hEq := dotProduct_blockStateWeight_mulVec Q P N (fun k i ↦ xFlat (k, i))
  dsimp only at hEq
  rw [hEq]
  have hPNonneg : 0 ≤ (fun i ↦ xFlat (Fin.last N, i)) ⬝ᵥ
      (P *ᵥ fun i ↦ xFlat (Fin.last N, i)) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _
  have hQNonneg : 0 ≤ ∑ i : Fin N, (fun a ↦ xFlat (i.castSucc, a)) ⬝ᵥ
      (Q *ᵥ fun a ↦ xFlat (i.castSucc, a)) :=
    Finset.sum_nonneg fun i _ ↦ by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _
  linarith

/-- **Condensed QP Hessian** $H = \bar{R} + S^\top \bar{Q} S \in
M_{\mathrm{Fin}\,N \times \iota_u}(\mathbb{R})$. -/
def condensedHessian [Fintype ιx] [DecidableEq ιx]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (N : ℕ) : Matrix (Fin N × ιu) (Fin N × ιu) ℝ :=
  blockControlWeight R N +
    (predictionMatrix A B N)ᵀ * blockStateWeight Q P N * predictionMatrix A B N

/-- **Positive definiteness of the condensed QP Hessian** $H \succ 0$ whenever $Q \succeq 0$, $R
\succ 0$, and $P \succeq 0$. -/
theorem posDef_condensedHessian [Fintype ιx] [DecidableEq ιx] [Finite ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) (N : ℕ) :
    (condensedHessian A B Q R P N).PosDef := by
  rw [condensedHessian]
  refine (posDef_blockControlWeight hR N).add_posSemidef ?_
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_blockStateWeight hQ hP N).conjTranspose_mul_mul_same _

/-- Initial-state rollout matrix
$S_x \in M_{(\mathrm{Fin}\,(N+1) \times \iota_x), \iota_x}(\mathbb{R})$
mapping $x_0$ to $(x_0, A x_0, \dots, A^N x_0)$. -/
def initStateMatrix [Fintype ιx] [DecidableEq ιx]
    (A : Matrix ιx ιx ℝ) (N : ℕ) : Matrix (Fin (N + 1) × ιx) ιx ℝ :=
  Matrix.of fun k j ↦ (A ^ k.1.val) k.2 j

/-- Reference-equilibrium state matrix
$E_x \in M_{(\mathrm{Fin}\,(N+1) \times \iota_x), \iota_v}(\mathbb{R})$
mapping $v$ to $(\bar{x}_v, \dots, \bar{x}_v)$. -/
def refStateMatrix (Gx : Matrix ιx ιv ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × ιx) ιv ℝ :=
  Matrix.of fun k j ↦ Gx k.2 j

/-- Reference-equilibrium control matrix
$E_u \in M_{(\mathrm{Fin}\,N \times \iota_u), \iota_v}(\mathbb{R})$
mapping $v$ to $(\bar{u}_v, \dots, \bar{u}_v)$. -/
def refControlMatrix (Gu : Matrix ιu ιv ℝ) (N : ℕ) :
    Matrix (Fin N × ιu) ιv ℝ :=
  Matrix.of fun p j ↦ Gu p.2 j

/-- **Condensed QP cross-term matrix** $W = [W_x \ W_v] \in
M_{(\mathrm{Fin}\,N \times \iota_u), (\iota_x \oplus \iota_v)}(\mathbb{R})$. -/
def condensedCrossMatrix [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ) :
    Matrix (Fin N × ιu) (ιx ⊕ ιv) ℝ :=
  Matrix.of fun p q ↦
    match q with
    | Sum.inl j =>
        ((predictionMatrix A B N)ᵀ * blockStateWeight Q P N * initStateMatrix A N) p j
    | Sum.inr j =>
        (-(blockControlWeight R N * refControlMatrix Gu N) -
          (predictionMatrix A B N)ᵀ * blockStateWeight Q P N * refStateMatrix Gx N) p j

/-- **Exact equivalence between uncondensed tracking MPC cost and condensed QP quadratic objective**
(`\label{eq:LMPC_OCP}` and `\label{eq:Condensed_LMPC_OCP}`):
$J_N(x, v, \mu) = \frac{1}{2} \mu^\top H \mu + \mu^\top W \theta + c_0(x, v)$ where
$\theta = (x, v)$ and $c_0(x, v)$ depends only on $(x, v)$. -/
theorem mpcCost_eq_condensed_quad [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ) (μ : Fin N → (ιu → ℝ)) :
    let uFlat : Fin N × ιu → ℝ := fun p ↦ μ p.1 p.2
    let θ : ιx ⊕ ιv → ℝ := Sum.elim x v
    let c₀ : ℝ :=
      (1 / 2 : ℝ) * (((initStateMatrix A N *ᵥ x - refStateMatrix Gx N *ᵥ v) ⬝ᵥ
          (blockStateWeight Q P N *ᵥ (initStateMatrix A N *ᵥ x - refStateMatrix Gx N *ᵥ v))) +
        ((refControlMatrix Gu N *ᵥ v) ⬝ᵥ (blockControlWeight R N *ᵥ (refControlMatrix Gu N *ᵥ v))))
    mpcCost A B Q R P Gx Gu x v μ =
      (1 / 2 : ℝ) * (uFlat ⬝ᵥ (condensedHessian A B Q R P N *ᵥ uFlat)) +
        uFlat ⬝ᵥ (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ θ) + c₀ := by
  intro uFlat θ c₀
  set S := predictionMatrix A B N
  set Sx := initStateMatrix A N
  set Ex := refStateMatrix Gx N
  set Eu := refControlMatrix Gu N
  set Qb := blockStateWeight Q P N
  set Rb := blockControlWeight R N
  have hQbSymm : Qb.IsSymm := (posSemidef_blockStateWeight hQ hP N).isHermitian.isSymm
  have hRbSymm : Rb.IsSymm := (posDef_blockControlWeight hR N).posSemidef.isHermitian.isSymm
  have hCost2 : 2 * mpcCost A B Q R P Gx Gu x v μ =
      (uFlat - Eu *ᵥ v) ⬝ᵥ (Rb *ᵥ (uFlat - Eu *ᵥ v)) +
        (S *ᵥ uFlat + (Sx *ᵥ x - Ex *ᵥ v)) ⬝ᵥ (Qb *ᵥ (S *ᵥ uFlat + (Sx *ᵥ x - Ex *ᵥ v))) := by
    have hRPart := dotProduct_blockControlWeight_mulVec R N (fun i ↦ μ i - eqControl Gu v)
    have hXPart := dotProduct_blockStateWeight_mulVec Q P N
      (fun k : Fin (N + 1) ↦ mpcStateSeq A B x μ k.val - eqState Gx v)
    have hUFlat : (fun p : Fin N × ιu ↦ (μ p.1 - eqControl Gu v) p.2) = uFlat - Eu *ᵥ v := by
      ext ⟨i, a⟩
      simp [uFlat, Eu, refControlMatrix, eqControl, Matrix.mulVec, dotProduct]
    have hXFlat : (fun p : Fin (N + 1) × ιx ↦ (mpcStateSeq A B x μ p.1.val - eqState Gx v) p.2) =
        S *ᵥ uFlat + (Sx *ᵥ x - Ex *ᵥ v) := by
      ext ⟨k, i⟩
      have hPred := predictionMatrix_mulVec A B N μ k i
      simp only [Pi.add_apply, Pi.sub_apply]
      rw [hPred]
      have hDecomp : mpcStateSeq A B x μ k.val i =
          ((A ^ k.val) *ᵥ x) i + mpcStateSeq A B 0 μ k.val i := by
        simp only [mpcStateSeq, Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero,
          Pi.add_apply, Pi.zero_apply]
        ring
      have hSx : (Sx *ᵥ x) (k, i) = ((A ^ k.val) *ᵥ x) i := rfl
      have hEx : (Ex *ᵥ v) (k, i) = eqState Gx v i := rfl
      rw [hDecomp, hSx, hEx]
      ring
    rw [hUFlat] at hRPart
    rw [hXFlat] at hXPart
    dsimp only at hRPart hXPart
    rw [hRPart, hXPart]
    simp only [mpcCost, Fin.val_last, Fin.val_castSucc, Finset.sum_add_distrib]
    ring
  have hExpandR : (uFlat - Eu *ᵥ v) ⬝ᵥ (Rb *ᵥ (uFlat - Eu *ᵥ v)) =
      uFlat ⬝ᵥ (Rb *ᵥ uFlat) - 2 * (uFlat ⬝ᵥ (Rb *ᵥ (Eu *ᵥ v))) +
        (Eu *ᵥ v) ⬝ᵥ (Rb *ᵥ (Eu *ᵥ v)) := by
    have hComm : (Eu *ᵥ v) ⬝ᵥ (Rb *ᵥ uFlat) = uFlat ⬝ᵥ (Rb *ᵥ (Eu *ᵥ v)) :=
      hRbSymm.dotProduct_mulVec_comm
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    linarith
  have hExpandQ : (S *ᵥ uFlat + (Sx *ᵥ x - Ex *ᵥ v)) ⬝ᵥ
      (Qb *ᵥ (S *ᵥ uFlat + (Sx *ᵥ x - Ex *ᵥ v))) =
      uFlat ⬝ᵥ ((Sᵀ * Qb * S) *ᵥ uFlat) +
        2 * (uFlat ⬝ᵥ ((Sᵀ * Qb * Sx) *ᵥ x - (Sᵀ * Qb * Ex) *ᵥ v)) +
        (Sx *ᵥ x - Ex *ᵥ v) ⬝ᵥ (Qb *ᵥ (Sx *ᵥ x - Ex *ᵥ v)) := by
    set d := Sx *ᵥ x - Ex *ᵥ v
    have hComm : d ⬝ᵥ (Qb *ᵥ (S *ᵥ uFlat)) = (S *ᵥ uFlat) ⬝ᵥ (Qb *ᵥ d) :=
      hQbSymm.dotProduct_mulVec_comm
    have hAdj : ∀ w : Fin (N + 1) × ιx → ℝ,
        (S *ᵥ uFlat) ⬝ᵥ (Qb *ᵥ w) = uFlat ⬝ᵥ ((Sᵀ * Qb) *ᵥ w) := by
      intro w
      rw [dotProduct_comm (S *ᵥ uFlat) (Qb *ᵥ w), ← Matrix.vecMul_transpose S uFlat,
        dotProduct_comm (Qb *ᵥ w) (uFlat ᵥ* Sᵀ),
        ← Matrix.dotProduct_mulVec (v := uFlat) (A := Sᵀ) (w := Qb *ᵥ w),
        Matrix.mulVec_mulVec]
    have h1 : (S *ᵥ uFlat) ⬝ᵥ (Qb *ᵥ (S *ᵥ uFlat)) = uFlat ⬝ᵥ ((Sᵀ * Qb * S) *ᵥ uFlat) := by
      rw [hAdj, Matrix.mulVec_mulVec]
    have h2 : (S *ᵥ uFlat) ⬝ᵥ (Qb *ᵥ d) =
        uFlat ⬝ᵥ ((Sᵀ * Qb * Sx) *ᵥ x - (Sᵀ * Qb * Ex) *ᵥ v) := by
      rw [hAdj]
      congr 1
      simp only [d, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2]
    linarith
  have hCross : uFlat ⬝ᵥ (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ θ) =
      uFlat ⬝ᵥ ((Sᵀ * Qb * Sx) *ᵥ x - (Sᵀ * Qb * Ex) *ᵥ v) -
        uFlat ⬝ᵥ (Rb *ᵥ (Eu *ᵥ v)) := by
    have hFromCols : condensedCrossMatrix A B Q R P Gx Gu N *ᵥ θ =
        ((Sᵀ * Qb * Sx) *ᵥ x - (Sᵀ * Qb * Ex) *ᵥ v) - Rb *ᵥ (Eu *ᵥ v) := by
      ext p
      simp only [condensedCrossMatrix, θ, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
        Matrix.sub_apply, Matrix.neg_apply, Matrix.mulVec_mulVec, S, Sx, Ex, Eu, Qb, Rb,
        sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      ring
    rw [hFromCols, dotProduct_sub]
  have hHess : uFlat ⬝ᵥ (condensedHessian A B Q R P N *ᵥ uFlat) =
      uFlat ⬝ᵥ (Rb *ᵥ uFlat) + uFlat ⬝ᵥ ((Sᵀ * Qb * S) *ᵥ uFlat) := by
    simp only [condensedHessian, Matrix.add_mulVec, dotProduct_add, S, Qb, Rb]
  dsimp only [c₀] at *
  linarith

end ParametricMPC

end Papers.arxiv_2205_05648
