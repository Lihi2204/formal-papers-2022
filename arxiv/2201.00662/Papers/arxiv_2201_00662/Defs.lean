/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Das, Srinivasan Krishnaswamy,
   Somanath Majhi, "H$_2$ Optimal Model Order Reduction over a Finite Time Interval",
   arXiv:2201.00662 (v1), https://arxiv.org/abs/2201.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.LowRankTangent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Normed

/-!
# Core Definitions for Finite-Time $H_{2,\tau}$ Model Order Reduction

This module defines the continuous-time strictly proper Linear Time-Invariant (LTI) state-space
realization `(A, B, C)`, block error realizations, state-space similarity transformations, impulse
responses, state/output trajectories, finite-horizon $H_{2,\tau}$, $L_2^\tau$, and $L_\infty^\tau$
norms, time-limited controllability/observability Gramians and cross-Gramians, the finite-horizon
model reduction objective $J$, complex time-limited transfer functions $H_\tau(s)$ and their
derivatives, and the relative error improvement metric $\Delta \mathrm{Err}(\%)$.

## Main declarations

- `Papers.arxiv_2201_00662.LtiRealization`: strictly proper LTI triple `(A, B, C)` with
  `LtiRealization.dual`, `LtiRealization.transform`, and `LtiRealization.errorRealization`.
- `Papers.arxiv_2201_00662.impulseResponse`, `Papers.arxiv_2201_00662.stateTrajectory`,
  `Papers.arxiv_2201_00662.outputTrajectory`.
- `Papers.arxiv_2201_00662.fnH2TauNormSq`, `Papers.arxiv_2201_00662.fnH2TauNorm`,
  `Papers.arxiv_2201_00662.h2TauNormSq`, `Papers.arxiv_2201_00662.h2TauNorm`,
  `Papers.arxiv_2201_00662.l2TauNorm`, `Papers.arxiv_2201_00662.lInftyTauNorm`.
- `Papers.arxiv_2201_00662.controllabilityGramianTau`,
  `Papers.arxiv_2201_00662.observabilityGramianTau`,
  `Papers.arxiv_2201_00662.crossControllabilityGramianTau`,
  `Papers.arxiv_2201_00662.crossObservabilityGramianTau`.
- `Papers.arxiv_2201_00662.costJ`, `Papers.arxiv_2201_00662.IsH2TauOptimal`.
- `Papers.arxiv_2201_00662.ofRealMat`, `Papers.arxiv_2201_00662.timeLimitedTransferFun`,
  `Papers.arxiv_2201_00662.timeLimitedTransferFunDeriv`,
  `Papers.arxiv_2201_00662.relErrImprovement`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2201_00662

/-! ### 1. LTI State-Space Realizations and Block Operations -/

/-- A strictly proper continuous-time Linear Time-Invariant (LTI) state-space realization
`(A, B, C)` with state dimension `n`, input dimension `m`, and output dimension `p`, representing
`\dot{x}(t) = A x(t) + B u(t)`, `y(t) = C x(t)`. -/
@[ext]
structure LtiRealization (n m p : Type*) where
  /-- State transition matrix `A ∈ ℝ^{n × n}`. -/
  A : Matrix n n ℝ
  /-- Input matrix `B ∈ ℝ^{n × m}`. -/
  B : Matrix n m ℝ
  /-- Output matrix `C ∈ ℝ^{p × n}`. -/
  C : Matrix p n ℝ

/-- The dual (transposed) LTI realization `(Aᵀ, Cᵀ, Bᵀ)`. -/
def LtiRealization.dual {n m p : Type*} (sys : LtiRealization n m p) : LtiRealization n p m :=
  ⟨sys.Aᵀ, sys.Cᵀ, sys.Bᵀ⟩

/-- Definitional expansion of `LtiRealization.dual`. -/
theorem LtiRealization.dual_def {n m p : Type*} (sys : LtiRealization n m p) :
    sys.dual = ⟨sys.Aᵀ, sys.Cᵀ, sys.Bᵀ⟩ := rfl

@[simp, grind =]
theorem LtiRealization.dual_A {n m p : Type*} (sys : LtiRealization n m p) :
    sys.dual.A = sys.Aᵀ := rfl

@[simp, grind =]
theorem LtiRealization.dual_B {n m p : Type*} (sys : LtiRealization n m p) :
    sys.dual.B = sys.Cᵀ := rfl

@[simp, grind =]
theorem LtiRealization.dual_C {n m p : Type*} (sys : LtiRealization n m p) :
    sys.dual.C = sys.Bᵀ := rfl

/-- State-space similarity transformation `(T A T⁻¹, T B, C T⁻¹)` by an invertible matrix
`T ∈ GL_n(ℝ)`. -/
def LtiRealization.transform {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (T : (Matrix n n ℝ)ˣ) : LtiRealization n m p :=
  ⟨(T : Matrix n n ℝ) * sys.A * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ),
    (T : Matrix n n ℝ) * sys.B,
    sys.C * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)⟩

/-- Definitional expansion of `LtiRealization.transform`. -/
theorem LtiRealization.transform_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (T : (Matrix n n ℝ)ˣ) :
    sys.transform T =
      ⟨(T : Matrix n n ℝ) * sys.A * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ),
        (T : Matrix n n ℝ) * sys.B,
        sys.C * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ)⟩ := rfl

@[simp, grind =]
theorem LtiRealization.transform_A {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (T : (Matrix n n ℝ)ˣ) :
    (sys.transform T).A =
      (T : Matrix n n ℝ) * sys.A * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := rfl

@[simp, grind =]
theorem LtiRealization.transform_B {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (T : (Matrix n n ℝ)ˣ) :
    (sys.transform T).B = (T : Matrix n n ℝ) * sys.B := rfl

@[simp, grind =]
theorem LtiRealization.transform_C {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (T : (Matrix n n ℝ)ˣ) :
    (sys.transform T).C = sys.C * ((T⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) := rfl

/-- Vertical concatenation of two matrices sharing the column index type `m`. -/
def colBlock {n r m R : Type*} (B₁ : Matrix n m R) (B₂ : Matrix r m R) : Matrix (n ⊕ r) m R :=
  Matrix.of (Sum.elim B₁ B₂)

/-- Definitional expansion of `colBlock`. -/
theorem colBlock_def {n r m R : Type*} (B₁ : Matrix n m R) (B₂ : Matrix r m R) :
    colBlock B₁ B₂ = Matrix.of (Sum.elim B₁ B₂) := rfl

@[simp, grind =]
theorem colBlock_inl {n r m R : Type*} (B₁ : Matrix n m R) (B₂ : Matrix r m R) (i : n) (j : m) :
    colBlock B₁ B₂ (Sum.inl i) j = B₁ i j := rfl

@[simp, grind =]
theorem colBlock_inr {n r m R : Type*} (B₁ : Matrix n m R) (B₂ : Matrix r m R) (i : r) (j : m) :
    colBlock B₁ B₂ (Sum.inr i) j = B₂ i j := rfl

/-- Horizontal concatenation of two matrices sharing the row index type `p`. -/
def rowBlock {p n r R : Type*} (C₁ : Matrix p n R) (C₂ : Matrix p r R) : Matrix p (n ⊕ r) R :=
  Matrix.of fun i ↦ Sum.elim (C₁ i) (C₂ i)

/-- Definitional expansion of `rowBlock`. -/
theorem rowBlock_def {p n r R : Type*} (C₁ : Matrix p n R) (C₂ : Matrix p r R) :
    rowBlock C₁ C₂ = Matrix.of fun i ↦ Sum.elim (C₁ i) (C₂ i) := rfl

@[simp, grind =]
theorem rowBlock_inl {p n r R : Type*} (C₁ : Matrix p n R) (C₂ : Matrix p r R) (i : p) (j : n) :
    rowBlock C₁ C₂ i (Sum.inl j) = C₁ i j := rfl

@[simp, grind =]
theorem rowBlock_inr {p n r R : Type*} (C₁ : Matrix p n R) (C₂ : Matrix p r R) (i : p) (j : r) :
    rowBlock C₁ C₂ i (Sum.inr j) = C₂ i j := rfl

/-- Block state-space realization `(A_e, B_e, C_e)` of the error system `G - G_r`, where
`A_e = diag(A, A_r)`, `B_e = [B; B_r]`, and `C_e = [C, -C_r]`. -/
def LtiRealization.errorRealization {n r m p : Type*}
    (full : LtiRealization n m p) (red : LtiRealization r m p) : LtiRealization (n ⊕ r) m p where
  A := Matrix.fromBlocks full.A 0 0 red.A
  B := colBlock full.B red.B
  C := rowBlock full.C (-red.C)

/-- Definitional expansion of `LtiRealization.errorRealization`. -/
theorem LtiRealization.errorRealization_def {n r m p : Type*}
    (full : LtiRealization n m p) (red : LtiRealization r m p) :
    full.errorRealization red =
      ⟨Matrix.fromBlocks full.A 0 0 red.A, colBlock full.B red.B, rowBlock full.C (-red.C)⟩ :=
  rfl

@[simp, grind =]
theorem LtiRealization.errorRealization_A {n r m p : Type*}
    (full : LtiRealization n m p) (red : LtiRealization r m p) :
    (full.errorRealization red).A = Matrix.fromBlocks full.A 0 0 red.A := rfl

@[simp, grind =]
theorem LtiRealization.errorRealization_B {n r m p : Type*}
    (full : LtiRealization n m p) (red : LtiRealization r m p) :
    (full.errorRealization red).B = colBlock full.B red.B := rfl

@[simp, grind =]
theorem LtiRealization.errorRealization_C {n r m p : Type*}
    (full : LtiRealization n m p) (red : LtiRealization r m p) :
    (full.errorRealization red).C = rowBlock full.C (-red.C) := rfl

/-! ### 2. Impulse Response, Trajectories, and Time-Limited Norms -/

/-- Impulse response matrix `h(t) = C * exp (t • A) * B` of an LTI realization `(A, B, C)`. -/
def impulseResponse {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (t : ℝ) : Matrix p m ℝ :=
  sys.C * NormedSpace.exp (t • sys.A) * sys.B

/-- Definitional expansion of `impulseResponse`. -/
theorem impulseResponse_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (t : ℝ) :
    impulseResponse sys t = sys.C * NormedSpace.exp (t • sys.A) * sys.B := rfl

/-- Zero-initial-state trajectory `x(t) = ∫ s in 0..t, exp ((t - s) • A) *ᵥ (B *ᵥ u(s))`
for `\dot{x}(t) = A x(t) + B u(t)`, `x(0) = 0`. -/
def stateTrajectory {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (u : ℝ → EuclideanSpace ℝ m) (t : ℝ) : EuclideanSpace ℝ n :=
  (EuclideanSpace.equiv n ℝ).symm
    (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp))

/-- Definitional expansion of `stateTrajectory`. -/
theorem stateTrajectory_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (u : ℝ → EuclideanSpace ℝ m) (t : ℝ) :
    stateTrajectory sys u t = (EuclideanSpace.equiv n ℝ).symm
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • sys.A) *ᵥ (sys.B *ᵥ (u s).ofLp)) := rfl

@[simp, grind =]
theorem stateTrajectory_zero {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (u : ℝ → EuclideanSpace ℝ m) :
    stateTrajectory sys u 0 = 0 := by
  rw [stateTrajectory_def, intervalIntegral.integral_same]
  rfl

/-- Forced output trajectory `y(t) = C *ᵥ x(t)` with zero initial state. -/
def outputTrajectory {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (u : ℝ → EuclideanSpace ℝ m) (t : ℝ) : EuclideanSpace ℝ p :=
  (EuclideanSpace.equiv p ℝ).symm (sys.C *ᵥ (stateTrajectory sys u t).ofLp)

/-- Definitional expansion of `outputTrajectory`. -/
theorem outputTrajectory_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (u : ℝ → EuclideanSpace ℝ m) (t : ℝ) :
    outputTrajectory sys u t =
      (EuclideanSpace.equiv p ℝ).symm (sys.C *ᵥ (stateTrajectory sys u t).ofLp) := rfl

@[simp, grind =]
theorem outputTrajectory_zero {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (u : ℝ → EuclideanSpace ℝ m) :
    outputTrajectory sys u 0 = 0 := by
  rw [outputTrajectory_def, stateTrajectory_zero]
  simp

/-- Squared time-limited `H_{2,τ}` integral `∫ t in 0..τ, ‖f(t)‖_F^2` for a matrix-valued
function `f : ℝ → Matrix p m ℝ`. -/
def fnH2TauNormSq {p m : Type*} [Fintype p] [Fintype m]
    (f : ℝ → Matrix p m ℝ) (τ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..τ, Matrix.matrixFrobNorm (f t) ^ 2

/-- Definitional expansion of `fnH2TauNormSq`. -/
theorem fnH2TauNormSq_def {p m : Type*} [Fintype p] [Fintype m]
    (f : ℝ → Matrix p m ℝ) (τ : ℝ) :
    fnH2TauNormSq f τ = ∫ t in (0 : ℝ)..τ, Matrix.matrixFrobNorm (f t) ^ 2 := rfl

/-- Time-limited `H_{2,τ}` norm `√(∫ t in 0..τ, ‖f(t)‖_F^2)` of `f : ℝ → Matrix p m ℝ`. -/
def fnH2TauNorm {p m : Type*} [Fintype p] [Fintype m]
    (f : ℝ → Matrix p m ℝ) (τ : ℝ) : ℝ :=
  Real.sqrt (fnH2TauNormSq f τ)

/-- Definitional expansion of `fnH2TauNorm`. -/
theorem fnH2TauNorm_def {p m : Type*} [Fintype p] [Fintype m]
    (f : ℝ → Matrix p m ℝ) (τ : ℝ) :
    fnH2TauNorm f τ = Real.sqrt (fnH2TauNormSq f τ) := rfl

/-- Squared time-limited `H_{2,τ}` norm of a strictly proper LTI realization `(A, B, C)`. -/
def h2TauNormSq {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m]
    (sys : LtiRealization n m p) (τ : ℝ) : ℝ :=
  fnH2TauNormSq (impulseResponse sys) τ

/-- Definitional expansion of `h2TauNormSq`. -/
theorem h2TauNormSq_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m]
    (sys : LtiRealization n m p) (τ : ℝ) :
    h2TauNormSq sys τ = fnH2TauNormSq (impulseResponse sys) τ := rfl

/-- Time-limited `H_{2,τ}` norm `‖G‖_{H_{2,τ}}` of a strictly proper LTI realization `(A, B, C)`. -/
def h2TauNorm {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m]
    (sys : LtiRealization n m p) (τ : ℝ) : ℝ :=
  fnH2TauNorm (impulseResponse sys) τ

/-- Definitional expansion of `h2TauNorm`. -/
theorem h2TauNorm_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype m]
    (sys : LtiRealization n m p) (τ : ℝ) :
    h2TauNorm sys τ = fnH2TauNorm (impulseResponse sys) τ := rfl

/-- Time-limited `L_2^τ` norm `√(∫ t in 0..τ, ‖f(t)‖^2)` on `[0, τ]`. -/
def l2TauNorm {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) (τ : ℝ) : ℝ :=
  Real.sqrt (∫ t in (0 : ℝ)..τ, ‖f t‖ ^ 2)

/-- Definitional expansion of `l2TauNorm`. -/
theorem l2TauNorm_def {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) (τ : ℝ) :
    l2TauNorm f τ = Real.sqrt (∫ t in (0 : ℝ)..τ, ‖f t‖ ^ 2) := rfl

/-- Time-limited `L_∞^τ` norm `sup_{t ∈ [0, τ]} ‖f(t)‖` on `[0, τ]`. -/
def lInftyTauNorm {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) (τ : ℝ) : ℝ :=
  sSup ((fun t ↦ ‖f t‖) '' Set.Icc (0 : ℝ) τ)

/-- Definitional expansion of `lInftyTauNorm`. -/
theorem lInftyTauNorm_def {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) (τ : ℝ) :
    lInftyTauNorm f τ = sSup ((fun t ↦ ‖f t‖) '' Set.Icc (0 : ℝ) τ) := rfl

/-! ### 3. Time-Limited Gramians and Cross-Gramians -/

/-- Time-limited controllability Gramian `P_τ = ∫ t in 0..τ, exp (t • A) * (B * Bᵀ) * exp (t • Aᵀ)`
of an LTI realization `(A, B, C)`. -/
def controllabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (τ : ℝ) : Matrix n n ℝ :=
  Matrix.continuousControllabilityGramian sys.A sys.B τ

/-- Definitional expansion of `controllabilityGramianTau`. -/
theorem controllabilityGramianTau_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) (τ : ℝ) :
    controllabilityGramianTau sys τ = Matrix.continuousControllabilityGramian sys.A sys.B τ := rfl

@[simp, grind =]
theorem controllabilityGramianTau_zero {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (sys : LtiRealization n m p) :
    controllabilityGramianTau sys 0 = 0 :=
  Matrix.continuousControllabilityGramian_zero sys.A sys.B

/-- Time-limited observability Gramian `Q_τ = ∫ t in 0..τ, exp (t • Aᵀ) * (Cᵀ * C) * exp (t • A)`
of an LTI realization `(A, B, C)`. -/
def observabilityGramianTau {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : LtiRealization n m p) (τ : ℝ) : Matrix n n ℝ :=
  Matrix.continuousControllabilityGramian sys.Aᵀ sys.Cᵀ τ

/-- Definitional expansion of `observabilityGramianTau`. -/
theorem observabilityGramianTau_def {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : LtiRealization n m p) (τ : ℝ) :
    observabilityGramianTau sys τ = Matrix.continuousControllabilityGramian sys.Aᵀ sys.Cᵀ τ := rfl

@[simp, grind =]
theorem observabilityGramianTau_zero {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : LtiRealization n m p) :
    observabilityGramianTau sys 0 = 0 :=
  Matrix.continuousControllabilityGramian_zero sys.Aᵀ sys.Cᵀ

/-- Time-limited controllability cross-Gramian
`X_τ = ∫ t in 0..τ, exp (t • A) * (B * B_rᵀ) * exp (t • A_rᵀ)` between `(A, B, C)` and
`(A_r, B_r, C_r)`. -/
def crossControllabilityGramianTau {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) : Matrix n r ℝ :=
  ∫ t in (0 : ℝ)..τ, NormedSpace.exp (t • full.A) * (full.B * red.Bᵀ) *
    NormedSpace.exp (t • red.Aᵀ)

/-- Definitional expansion of `crossControllabilityGramianTau`. -/
theorem crossControllabilityGramianTau_def {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    crossControllabilityGramianTau full red τ =
      ∫ t in (0 : ℝ)..τ, NormedSpace.exp (t • full.A) * (full.B * red.Bᵀ) *
        NormedSpace.exp (t • red.Aᵀ) := rfl

@[simp, grind =]
theorem crossControllabilityGramianTau_zero {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) :
    crossControllabilityGramianTau full red 0 = 0 := by
  simp [crossControllabilityGramianTau_def]

/-- Time-limited observability cross-Gramian
`Y_τ = - ∫ t in 0..τ, exp (t • Aᵀ) * (Cᵀ * C_r) * exp (t • A_r)` between `(A, B, C)` and
`(A_r, B_r, C_r)`. -/
def crossObservabilityGramianTau {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) : Matrix n r ℝ :=
  -∫ t in (0 : ℝ)..τ, NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * red.C) *
    NormedSpace.exp (t • red.A)

/-- Definitional expansion of `crossObservabilityGramianTau`. -/
theorem crossObservabilityGramianTau_def {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    crossObservabilityGramianTau full red τ =
      -∫ t in (0 : ℝ)..τ, NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * red.C) *
        NormedSpace.exp (t • red.A) := rfl

@[simp, grind =]
theorem crossObservabilityGramianTau_zero {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) :
    crossObservabilityGramianTau full red 0 = 0 := by
  simp [crossObservabilityGramianTau_def]

/-! ### 4. Optimization Objective, Transfer Functions, and Improvement Metric -/

/-- Squared finite-horizon `H_{2,τ}` error cost `J(A_r, B_r, C_r) = ‖G - G_r‖_{H_{2,τ}}^2`. -/
def costJ {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype m] (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) : ℝ :=
  h2TauNormSq (full.errorRealization ⟨Ar, Br, Cr⟩) τ

/-- Definitional expansion of `costJ`. -/
theorem costJ_def {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype m] (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) :
    costJ full τ Ar Br Cr = h2TauNormSq (full.errorRealization ⟨Ar, Br, Cr⟩) τ := rfl

/-- Global `H_{2,τ}` optimality of a reduced-order realization `red` of order `r` for `full`
over `[0, τ]`. -/
def IsH2TauOptimal {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype m] (full : LtiRealization n m p) (τ : ℝ)
    (red : LtiRealization r m p) : Prop :=
  ∀ cand : LtiRealization r m p,
    h2TauNorm (full.errorRealization red) τ ≤ h2TauNorm (full.errorRealization cand) τ

/-- Definitional expansion of `IsH2TauOptimal`. -/
theorem IsH2TauOptimal_def {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype p] [Fintype m] (full : LtiRealization n m p) (τ : ℝ)
    (red : LtiRealization r m p) :
    IsH2TauOptimal full τ red =
      (∀ cand : LtiRealization r m p,
        h2TauNorm (full.errorRealization red) τ ≤ h2TauNorm (full.errorRealization cand) τ) :=
  rfl

/-- Complexification of a real matrix via `Complex.ofRealHom`. -/
def ofRealMat {a b : Type*} (M : Matrix a b ℝ) : Matrix a b ℂ :=
  M.map Complex.ofRealHom

/-- Definitional expansion of `ofRealMat`. -/
theorem ofRealMat_def {a b : Type*} (M : Matrix a b ℝ) :
    ofRealMat M = M.map Complex.ofRealHom := rfl

@[simp, grind =]
theorem ofRealMat_apply {a b : Type*} (M : Matrix a b ℝ) (i : a) (j : b) :
    ofRealMat M i j = (M i j : ℂ) := rfl

/-- Time-limited transfer function
`H_τ(s) = C * (s I_n - A)⁻¹ * (I_n - exp (-s τ) exp (τ A)) * B` over `[0, τ]`. -/
def timeLimitedTransferFun {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (τ : ℝ) (s : ℂ) : Matrix p m ℂ :=
  ofRealMat sys.C * (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ *
    ((1 : Matrix n n ℂ) -
      Complex.exp (-s * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) *
    ofRealMat sys.B

/-- Definitional expansion of `timeLimitedTransferFun`. -/
theorem timeLimitedTransferFun_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (τ : ℝ) (s : ℂ) :
    timeLimitedTransferFun sys τ s =
      ofRealMat sys.C * (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ *
        ((1 : Matrix n n ℂ) -
          Complex.exp (-s * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) *
        ofRealMat sys.B :=
  rfl

/-- Complex derivative `d/ds H_τ(s)` of the time-limited transfer function:
`-C (s I_n - A)⁻² (I_n - e^{-s τ} e^{τ A}) B + τ e^{-s τ} C (s I_n - A)⁻¹ e^{τ A} B`. -/
def timeLimitedTransferFunDeriv {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (τ : ℝ) (s : ℂ) : Matrix p m ℂ :=
  -ofRealMat sys.C * ((s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ ^ 2) *
      ((1 : Matrix n n ℂ) -
        Complex.exp (-s * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) *
      ofRealMat sys.B +
    ((τ : ℂ) * Complex.exp (-s * (τ : ℂ))) •
      (ofRealMat sys.C * (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ *
        NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A) * ofRealMat sys.B)

/-- Definitional expansion of `timeLimitedTransferFunDeriv`. -/
theorem timeLimitedTransferFunDeriv_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (τ : ℝ) (s : ℂ) :
    timeLimitedTransferFunDeriv sys τ s =
      -ofRealMat sys.C * ((s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ ^ 2) *
          ((1 : Matrix n n ℂ) -
            Complex.exp (-s * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) *
          ofRealMat sys.B +
        ((τ : ℂ) * Complex.exp (-s * (τ : ℂ))) •
          (ofRealMat sys.C * (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ *
            NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A) * ofRealMat sys.B) :=
  rfl

/-- Percentage improvement in finite-horizon error
`ΔErr(%) = ((Err_Alg - Err_Opt) / Err_Alg) * 100`. -/
def relErrImprovement (errAlg errOpt : ℝ) : ℝ :=
  (errAlg - errOpt) / errAlg * 100

/-- Definitional expansion of `relErrImprovement`. -/
theorem relErrImprovement_def (errAlg errOpt : ℝ) :
    relErrImprovement errAlg errOpt = (errAlg - errOpt) / errAlg * 100 := rfl

end Papers.arxiv_2201_00662
