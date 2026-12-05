module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Plant Dynamics, Local Kalman Filter, and Remote Covariance Bounds

Formalization of Sections II.A, II.D, and III.B of *DRL-based Resource Allocation in Remote
State Estimation* (`arXiv:2205.12267v1`), proving all results under standard Lean axioms:

* **LTI plant and local Kalman filter** (`ltiStateStep`, `ltiMeasStep`, `localKfPriorCov`,
  `localKfPosteriorCov`, `IsSteadyStateKfCov`): discrete-time plant dynamics, steady-state
  local Kalman filter error covariance recursion, and identification with
  `ProbabilityTheory.kalmanTimeUpdateCov`, `ProbabilityTheory.kalmanMeasUpdateCov`, and
  `ProbabilityTheory.kalmanCovarianceStep`.
* **Remote error covariance iteration and MSE cost** (`covStep`, `covIterate`, `plantCost`):
  AoI-indexed covariance evolution $f_n^\tau(\bar{\mathbf{P}}_n)$ and trace cost
  $J_n(\tau) = \mathrm{Tr}(f_n^\tau(\bar{\mathbf{P}}_n))$, closed-form expansion
  `covIterate_eq_sum`, positive semidefiniteness, and nonnegativity.
* **Spectral-radius exponential growth bounds** (`plantSpectralRadius`,
  `exists_plantCost_le_mul_pow`, `exists_plantCost_le_const_of_perronRoot_lt_one`,
  `perronRoot_pow_two_mul_le_trace_mul_transpose`,
  `exists_pos_mul_pow_le_plantCost_of_posDef`): upper and lower exponential trace bounds in
  terms of `Matrix.perronRoot A`, backing the stability sufficiency and necessity proofs.
-/

public section

namespace Papers.arxiv_2205_12267

open Matrix

/-! ### 1. LTI plant and local Kalman filter connection -/

section LocalKalmanFilter

/-- One-step discrete-time LTI state transition $\mathbf{x}(t+1) = \mathbf{A}\mathbf{x}(t) +
\mathbf{w}(t)$. -/
def ltiStateStep {lx : Type*} [Fintype lx] (A : Matrix lx lx ℝ) (x w : lx → ℝ) : lx → ℝ :=
  A *ᵥ x + w

/-- Definitional unfolding of `ltiStateStep`. -/
theorem ltiStateStep_def {lx : Type*} [Fintype lx] (A : Matrix lx lx ℝ) (x w : lx → ℝ) :
    ltiStateStep A x w = A *ᵥ x + w := by rfl

/-- Coordinatewise evaluation of `ltiStateStep`. -/
@[simp]
theorem ltiStateStep_apply {lx : Type*} [Fintype lx] (A : Matrix lx lx ℝ) (x w : lx → ℝ)
    (i : lx) : ltiStateStep A x w i = (A *ᵥ x) i + w i := by rfl

/-- Connection between `ltiStateStep` and `ProbabilityTheory.stateTrajectory` for a
time-invariant plant without control input. -/
theorem stateTrajectory_succ_eq_ltiStateStep {lx Ω : Type*} [Fintype lx] [DecidableEq lx]
    (A : Matrix lx lx ℝ) (x₀ : Ω → lx → ℝ) (w : ℕ → Ω → lx → ℝ) (k : ℕ) (ω : Ω) :
    ProbabilityTheory.stateTrajectory (fun _ ↦ A) (fun _ ↦ (0 : Matrix lx Unit ℝ))
        (fun _ ↦ 0) (fun _ ↦ (1 : Matrix lx lx ℝ)) x₀ w (k + 1) ω =
      ltiStateStep A
        (ProbabilityTheory.stateTrajectory (fun _ ↦ A) (fun _ ↦ (0 : Matrix lx Unit ℝ))
          (fun _ ↦ 0) (fun _ ↦ (1 : Matrix lx lx ℝ)) x₀ w k ω)
        (w k ω) := by
  rw [ProbabilityTheory.stateTrajectory_succ, Matrix.mulVec_zero, add_zero, Matrix.one_mulVec,
    ltiStateStep_def]

/-- Discrete-time LTI measurement equation $\mathbf{y}(t) = \mathbf{C}\mathbf{x}(t) +
\mathbf{v}(t)$. -/
def ltiMeasStep {lx lr : Type*} [Fintype lx] (C : Matrix lr lx ℝ) (x : lx → ℝ) (v : lr → ℝ) :
    lr → ℝ :=
  C *ᵥ x + v

/-- Definitional unfolding of `ltiMeasStep`. -/
theorem ltiMeasStep_def {lx lr : Type*} [Fintype lx] (C : Matrix lr lx ℝ) (x : lx → ℝ)
    (v : lr → ℝ) : ltiMeasStep C x v = C *ᵥ x + v := by rfl

/-- Coordinatewise evaluation of `ltiMeasStep`. -/
@[simp]
theorem ltiMeasStep_apply {lx lr : Type*} [Fintype lx] (C : Matrix lr lx ℝ) (x : lx → ℝ)
    (v : lr → ℝ) (i : lr) : ltiMeasStep C x v i = (C *ᵥ x) i + v i := by rfl

/-- Local Kalman filter prior prediction error covariance
$\mathbf{P}^s(t \mid t-1) = \mathbf{A}\mathbf{P}^s(t-1)\mathbf{A}^{\mathrm{T}} + \mathbf{W}$. -/
def localKfPriorCov {lx : Type*} [Fintype lx] [DecidableEq lx] (A W P : Matrix lx lx ℝ) :
    Matrix lx lx ℝ :=
  ProbabilityTheory.kalmanTimeUpdateCov A (1 : Matrix lx lx ℝ) W P

/-- Definitional unfolding of `localKfPriorCov`. -/
theorem localKfPriorCov_def {lx : Type*} [Fintype lx] [DecidableEq lx] (A W P : Matrix lx lx ℝ) :
    localKfPriorCov A W P = ProbabilityTheory.kalmanTimeUpdateCov A (1 : Matrix lx lx ℝ) W P := by
  rfl

/-- Explicit matrix formula `localKfPriorCov A W P = A * P * Aᵀ + W`. -/
theorem localKfPriorCov_eq {lx : Type*} [Fintype lx] [DecidableEq lx] (A W P : Matrix lx lx ℝ) :
    localKfPriorCov A W P = A * P * Aᵀ + W := by
  rw [localKfPriorCov_def, ProbabilityTheory.kalmanTimeUpdateCov_def, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one]

/-- Entrywise evaluation of `localKfPriorCov`. -/
@[simp]
theorem localKfPriorCov_apply {lx : Type*} [Fintype lx] [DecidableEq lx] (A W P : Matrix lx lx ℝ)
    (i j : lx) : localKfPriorCov A W P i j = (A * P * Aᵀ) i j + W i j := by
  rw [localKfPriorCov_eq, Matrix.add_apply]

/-- Positive semidefiniteness of `localKfPriorCov` when $P, W \succeq 0$. -/
theorem posSemidef_localKfPriorCov {lx : Type*} [Fintype lx] [DecidableEq lx]
    (A : Matrix lx lx ℝ) {W P : Matrix lx lx ℝ} (hP : P.PosSemidef) (hW : W.PosSemidef) :
    (localKfPriorCov A W P).PosSemidef :=
  ProbabilityTheory.posSemidef_kalmanTimeUpdateCov A (1 : Matrix lx lx ℝ) hP hW

/-- Local Kalman filter posterior error covariance
$\mathbf{P}^s(t) = (\mathbf{I} - \mathbf{K}(t)\mathbf{C})\mathbf{P}^s(t \mid t-1)$. -/
noncomputable def localKfPosteriorCov {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (C : Matrix lr lx ℝ) (V : Matrix lr lr ℝ)
    (Pprior : Matrix lx lx ℝ) : Matrix lx lx ℝ :=
  ProbabilityTheory.kalmanMeasUpdateCov C V Pprior

/-- Definitional unfolding of `localKfPosteriorCov`. -/
theorem localKfPosteriorCov_def {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (C : Matrix lr lx ℝ) (V : Matrix lr lr ℝ)
    (Pprior : Matrix lx lx ℝ) :
    localKfPosteriorCov C V Pprior = ProbabilityTheory.kalmanMeasUpdateCov C V Pprior := by rfl

/-- Entrywise evaluation of `localKfPosteriorCov`. -/
@[simp]
theorem localKfPosteriorCov_apply {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (C : Matrix lr lx ℝ) (V : Matrix lr lr ℝ)
    (Pprior : Matrix lx lx ℝ) (i j : lx) :
    localKfPosteriorCov C V Pprior i j =
      (((1 : Matrix lx lx ℝ) - ProbabilityTheory.kalmanFilterGain C V Pprior * C) * Pprior) i j :=
  by rw [localKfPosteriorCov_def, ProbabilityTheory.kalmanMeasUpdateCov_apply]

/-- Expanded subtraction form of `localKfPosteriorCov`. -/
theorem localKfPosteriorCov_eq_sub {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (C : Matrix lr lx ℝ) (V : Matrix lr lr ℝ)
    (Pprior : Matrix lx lx ℝ) :
    localKfPosteriorCov C V Pprior =
      Pprior - ProbabilityTheory.kalmanFilterGain C V Pprior * C * Pprior := by
  rw [localKfPosteriorCov_def, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub]

/-- Positive semidefiniteness of `localKfPosteriorCov` when $P_{\mathrm{prior}} \succeq 0$
and $V \succ 0$. -/
theorem posSemidef_localKfPosteriorCov {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (C : Matrix lr lx ℝ) {V : Matrix lr lr ℝ}
    {Pprior : Matrix lx lx ℝ} (hP : Pprior.PosSemidef) (hV : V.PosDef) :
    (localKfPosteriorCov C V Pprior).PosSemidef := by
  rw [localKfPosteriorCov_def]
  exact ProbabilityTheory.posSemidef_kalmanMeasUpdateCov C hP hV

/-- Positive definiteness of `localKfPosteriorCov` when $P_{\mathrm{prior}}, V \succ 0$. -/
theorem posDef_localKfPosteriorCov {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (C : Matrix lr lx ℝ) {V : Matrix lr lr ℝ}
    {Pprior : Matrix lx lx ℝ} (hP : Pprior.PosDef) (hV : V.PosDef) :
    (localKfPosteriorCov C V Pprior).PosDef := by
  rw [localKfPosteriorCov_def]
  exact ProbabilityTheory.posDef_kalmanMeasUpdateCov_of_posDef C hP hV

/-- Steady-state local Kalman filter posterior error covariance condition:
$\mathbf{P}^s(t) = \bar{\mathbf{P}}$ is a fixed point of one predict-update cycle. -/
def IsSteadyStateKfCov {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (A : Matrix lx lx ℝ) (C : Matrix lr lx ℝ)
    (W : Matrix lx lx ℝ) (V : Matrix lr lr ℝ) (Pbar : Matrix lx lx ℝ) : Prop :=
  localKfPosteriorCov C V (localKfPriorCov A W Pbar) = Pbar

/-- Definitional unfolding of `IsSteadyStateKfCov`. -/
theorem isSteadyStateKfCov_def {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (A : Matrix lx lx ℝ) (C : Matrix lr lx ℝ)
    (W : Matrix lx lx ℝ) (V : Matrix lr lr ℝ) (Pbar : Matrix lx lx ℝ) :
    IsSteadyStateKfCov A C W V Pbar ↔
      localKfPosteriorCov C V (localKfPriorCov A W Pbar) = Pbar := by exact Iff.rfl

/-- Characterization of `IsSteadyStateKfCov` in terms of `kalmanTimeUpdateCov` and
`kalmanMeasUpdateCov`. -/
theorem isSteadyStateKfCov_iff {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (A : Matrix lx lx ℝ) (C : Matrix lr lx ℝ)
    (W : Matrix lx lx ℝ) (V : Matrix lr lr ℝ) (Pbar : Matrix lx lx ℝ) :
    IsSteadyStateKfCov A C W V Pbar ↔
      ProbabilityTheory.kalmanMeasUpdateCov C V
        (ProbabilityTheory.kalmanTimeUpdateCov A (1 : Matrix lx lx ℝ) W Pbar) = Pbar := by
  rw [isSteadyStateKfCov_def, localKfPosteriorCov_def, localKfPriorCov_def]

/-- Composition of local measurement update followed by time prediction equals the canonical
forward Riccati operator `ProbabilityTheory.kalmanCovarianceStep`. -/
theorem localKfPriorCov_localKfPosteriorCov_eq {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] (A : Matrix lx lx ℝ) (C : Matrix lr lx ℝ)
    (W : Matrix lx lx ℝ) (V : Matrix lr lr ℝ) (Pprior : Matrix lx lx ℝ) :
    localKfPriorCov A W (localKfPosteriorCov C V Pprior) =
      ProbabilityTheory.kalmanCovarianceStep A C W V Pprior := by
  rw [localKfPriorCov_eq, localKfPosteriorCov_def,
    ProbabilityTheory.kalmanCovarianceStep_eq_mul_measUpdateCov]

/-- At a steady-state posterior covariance `Pbar`, its prior covariance `localKfPriorCov A W Pbar`
is a fixed point of `ProbabilityTheory.kalmanCovarianceStep`. -/
theorem kalmanCovarianceStep_prior_of_isSteadyStateKfCov {lx lr : Type*} [Fintype lx] [Fintype lr]
    [DecidableEq lx] [DecidableEq lr] {A : Matrix lx lx ℝ} {C : Matrix lr lx ℝ}
    {W : Matrix lx lx ℝ} {V : Matrix lr lr ℝ} {Pbar : Matrix lx lx ℝ}
    (hss : IsSteadyStateKfCov A C W V Pbar) :
    ProbabilityTheory.kalmanCovarianceStep A C W V (localKfPriorCov A W Pbar) =
      localKfPriorCov A W Pbar := by
  rw [← localKfPriorCov_localKfPosteriorCov_eq, (isSteadyStateKfCov_def A C W V Pbar).mp hss]

end LocalKalmanFilter

/-! ### 2. Remote error covariance iteration and MSE cost -/

section RemoteCovarianceIteration

variable {lx : Type*} [Fintype lx] [DecidableEq lx]

/-- Single-step open-loop remote covariance map
$f_n^1(\mathbf{X}) = \mathbf{A}\mathbf{X}\mathbf{A}^{\mathrm{T}} + \mathbf{W}$. -/
def covStep (A W X : Matrix lx lx ℝ) : Matrix lx lx ℝ :=
  localKfPriorCov A W X

/-- Definitional unfolding of `covStep`. -/
theorem covStep_def (A W X : Matrix lx lx ℝ) : covStep A W X = localKfPriorCov A W X := by rfl

/-- Explicit matrix formula `covStep A W X = A * X * Aᵀ + W`. -/
theorem covStep_eq (A W X : Matrix lx lx ℝ) : covStep A W X = A * X * Aᵀ + W := by
  rw [covStep_def, localKfPriorCov_eq]

/-- Entrywise evaluation of `covStep`. -/
@[simp]
theorem covStep_apply (A W X : Matrix lx lx ℝ) (i j : lx) :
    covStep A W X i j = (A * X * Aᵀ) i j + W i j := by
  rw [covStep_def, localKfPriorCov_apply]

/-- Positive semidefiniteness is preserved by `covStep` when $W \succeq 0$. -/
theorem posSemidef_covStep (A : Matrix lx lx ℝ) {W X : Matrix lx lx ℝ}
    (hX : X.PosSemidef) (hW : W.PosSemidef) : (covStep A W X).PosSemidef := by
  rw [covStep_def]
  exact posSemidef_localKfPriorCov A hX hW

/-- Multi-step open-loop remote covariance recursion $f_n^\tau(\mathbf{X})$, indexed by
$\tau \in \mathbb{N}$ via $f_n^0(\mathbf{X}) = \mathbf{X}$ and
$f_n^{\tau+1}(\mathbf{X}) = f_n^1(f_n^\tau(\mathbf{X}))$. -/
def covIterate (A W : Matrix lx lx ℝ) : ℕ → Matrix lx lx ℝ → Matrix lx lx ℝ
  | 0, X => X
  | k + 1, X => covStep A W (covIterate A W k X)

/-- Definitional unfolding of `covIterate` in terms of `Nat.rec`. -/
theorem covIterate_def (A W : Matrix lx lx ℝ) (k : ℕ) (X : Matrix lx lx ℝ) :
    covIterate A W k X = Nat.rec X (fun _ acc ↦ covStep A W acc) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [covIterate, ih]

/-- Base case `covIterate A W 0 X = X`. -/
@[simp]
theorem covIterate_zero (A W X : Matrix lx lx ℝ) : covIterate A W 0 X = X := by rfl

/-- Recursive step `covIterate A W (k + 1) X = covStep A W (covIterate A W k X)`. -/
@[simp]
theorem covIterate_succ (A W X : Matrix lx lx ℝ) (k : ℕ) :
    covIterate A W (k + 1) X = covStep A W (covIterate A W k X) := by rfl

/-- One-step covariance iteration $f_n^1(\mathbf{X}) = \mathbf{A}\mathbf{X}\mathbf{A}^{\mathrm{T}}
+ \mathbf{W}$. -/
theorem covIterate_one (A W X : Matrix lx lx ℝ) :
    covIterate A W 1 X = A * X * Aᵀ + W := by
  rw [covIterate_succ, covIterate_zero, covStep_eq]

/-- Composition law `covIterate A W (m + n) X = covIterate A W m (covIterate A W n X)`. -/
theorem covIterate_add (A W X : Matrix lx lx ℝ) (m n : ℕ) :
    covIterate A W (m + n) X = covIterate A W m (covIterate A W n X) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, covIterate_succ, covIterate_succ, ih]

/-- Closed-form Lyapunov sum expansion of `covIterate`:
$f_n^k(\mathbf{X}) = \mathbf{A}^k \mathbf{X} (\mathbf{A}^k)^{\mathrm{T}} +
\sum_{j=0}^{k-1} \mathbf{A}^j \mathbf{W} (\mathbf{A}^j)^{\mathrm{T}}$. -/
theorem covIterate_eq_sum (A W X : Matrix lx lx ℝ) (k : ℕ) :
    covIterate A W k X =
      A ^ k * X * (A ^ k)ᵀ + ∑ j ∈ Finset.range k, A ^ j * W * (A ^ j)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [covIterate_succ, covStep_eq, ih, Matrix.mul_add, Matrix.add_mul]
    have hpow : A * (A ^ k * X * (A ^ k)ᵀ) * Aᵀ = A ^ (k + 1) * X * (A ^ (k + 1))ᵀ := by
      rw [pow_succ' A k, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hsum :
        A * (∑ j ∈ Finset.range k, A ^ j * W * (A ^ j)ᵀ) * Aᵀ + W =
          ∑ j ∈ Finset.range (k + 1), A ^ j * W * (A ^ j)ᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_range_succ']
      have hterm :
          ∑ j ∈ Finset.range k, A * (A ^ j * W * (A ^ j)ᵀ) * Aᵀ =
            ∑ j ∈ Finset.range k, A ^ (j + 1) * W * (A ^ (j + 1))ᵀ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ' A j, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hterm, pow_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [add_assoc, hpow, hsum]

/-- Positive semidefiniteness of `covIterate` for $X, W \succeq 0$. -/
theorem posSemidef_covIterate (A : Matrix lx lx ℝ) {W X : Matrix lx lx ℝ}
    (hX : X.PosSemidef) (hW : W.PosSemidef) (k : ℕ) : (covIterate A W k X).PosSemidef := by
  induction k with
  | zero => exact hX
  | succ k ih => exact posSemidef_covStep A ih hW

/-- Nonnegativity of the trace of `covIterate` for $X, W \succeq 0$. -/
theorem trace_covIterate_nonneg (A : Matrix lx lx ℝ) {W X : Matrix lx lx ℝ}
    (hX : X.PosSemidef) (hW : W.PosSemidef) (k : ℕ) : 0 ≤ (covIterate A W k X).trace :=
  (posSemidef_covIterate A hX hW k).trace_nonneg

/-- Remote MSE estimation cost at positive AoI $\tau \in \mathbb{N}_+$:
$J_n(\tau) = \mathrm{Tr}(f_n^\tau(\bar{\mathbf{P}}_n))$. -/
def plantCost (A W Pbar : Matrix lx lx ℝ) (τ : ℕ+) : ℝ :=
  (covIterate A W τ.val Pbar).trace

/-- Definitional unfolding of `plantCost`. -/
theorem plantCost_def (A W Pbar : Matrix lx lx ℝ) (τ : ℕ+) :
    plantCost A W Pbar τ = (covIterate A W τ.val Pbar).trace := by rfl

/-- Evaluation of `plantCost` at AoI $\tau = 1$. -/
theorem plantCost_one (A W Pbar : Matrix lx lx ℝ) :
    plantCost A W Pbar 1 = (A * Pbar * Aᵀ + W).trace := by
  rw [plantCost_def, PNat.val_ofNat, covIterate_one]

/-- Nonnegativity of `plantCost` when $\bar{\mathbf{P}}, \mathbf{W} \succeq 0$. -/
theorem plantCost_nonneg (A : Matrix lx lx ℝ) {W Pbar : Matrix lx lx ℝ}
    (hP : Pbar.PosSemidef) (hW : W.PosSemidef) (τ : ℕ+) : 0 ≤ plantCost A W Pbar τ := by
  rw [plantCost_def]
  exact trace_covIterate_nonneg A hP hW τ.val

/-- Trace sum expansion of `plantCost` from `covIterate_eq_sum`. -/
theorem plantCost_eq_sum (A W Pbar : Matrix lx lx ℝ) (τ : ℕ+) :
    plantCost A W Pbar τ =
      (A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace +
        ∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace := by
  rw [plantCost_def, covIterate_eq_sum, Matrix.trace_add, Matrix.trace_sum]

end RemoteCovarianceIteration

/-! ### 3. Spectral-radius exponential growth bounds -/

section SpectralBounds

/-- Spectral radius $\rho(\mathbf{A}_n)$ of a real plant transition matrix $\mathbf{A}_n$. -/
noncomputable def plantSpectralRadius {lx : Type*} [Fintype lx] (A : Matrix lx lx ℝ) : ℝ :=
  Matrix.perronRoot A

/-- Definitional unfolding of `plantSpectralRadius`. -/
theorem plantSpectralRadius_def {lx : Type*} [Fintype lx] (A : Matrix lx lx ℝ) :
    plantSpectralRadius A = Matrix.perronRoot A := by rfl

/-- Nonnegativity of `plantSpectralRadius`. -/
theorem plantSpectralRadius_nonneg {lx : Type*} [Fintype lx] (A : Matrix lx lx ℝ) :
    0 ≤ plantSpectralRadius A := by
  rw [plantSpectralRadius_def]
  exact Matrix.perronRoot_nonneg A

private theorem abs_trace_mul_mul_transpose_le {lx : Type*} [Fintype lx] [DecidableEq lx]
    {A : Matrix lx lx ℝ} {C₀ ρ : ℝ} (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ)
    (hbound : ∀ (k : ℕ) (i j : lx), |(A ^ k) i j| ≤ C₀ * ρ ^ k)
    (M : Matrix lx lx ℝ) (k : ℕ) :
    |(A ^ k * M * (A ^ k)ᵀ).trace| ≤
      (C₀ ^ 2 * (Fintype.card lx : ℝ) * ∑ a : lx, ∑ b : lx, |M b a|) * (ρ ^ 2) ^ k := by
  have htrace : (A ^ k * M * (A ^ k)ᵀ).trace =
      ∑ i : lx, ∑ a : lx, ∑ b : lx, (A ^ k) i b * M b a * (A ^ k) i a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
  rw [htrace]
  have hterm : ∀ i a b : lx,
      |(A ^ k) i b * M b a * (A ^ k) i a| ≤ C₀ ^ 2 * |M b a| * (ρ ^ 2) ^ k := by
    intro i a b
    rw [abs_mul, abs_mul]
    have h1 := hbound k i b
    have h2 := hbound k i a
    have hle : |(A ^ k) i b| * |M b a| * |(A ^ k) i a| ≤
        (C₀ * ρ ^ k) * |M b a| * (C₀ * ρ ^ k) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2 (abs_nonneg _)
        (mul_nonneg (mul_nonneg hC₀ (pow_nonneg hρ k)) (abs_nonneg _))
    have hrhs : (C₀ * ρ ^ k) * |M b a| * (C₀ * ρ ^ k) = C₀ ^ 2 * |M b a| * (ρ ^ 2) ^ k := by
      have hpow : ρ ^ k * ρ ^ k = (ρ ^ 2) ^ k := by
        rw [← sq, ← pow_mul, mul_comm k 2, pow_mul]
      calc (C₀ * ρ ^ k) * |M b a| * (C₀ * ρ ^ k)
          = C₀ ^ 2 * |M b a| * (ρ ^ k * ρ ^ k) := by ring
        _ = C₀ ^ 2 * |M b a| * (ρ ^ 2) ^ k := by rw [hpow]
    exact hle.trans_eq hrhs
  calc |∑ i : lx, ∑ a : lx, ∑ b : lx, (A ^ k) i b * M b a * (A ^ k) i a|
      ≤ ∑ i : lx, |∑ a : lx, ∑ b : lx, (A ^ k) i b * M b a * (A ^ k) i a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : lx, ∑ a : lx, |∑ b : lx, (A ^ k) i b * M b a * (A ^ k) i a| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : lx, ∑ a : lx, ∑ b : lx, |(A ^ k) i b * M b a * (A ^ k) i a| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : lx, ∑ a : lx, ∑ b : lx, C₀ ^ 2 * |M b a| * (ρ ^ 2) ^ k :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum fun b _ ↦ hterm i a b
    _ = (C₀ ^ 2 * (Fintype.card lx : ℝ) * ∑ a : lx, ∑ b : lx, |M b a|) * (ρ ^ 2) ^ k := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        ring

/-- **Exponential upper bound on remote MSE cost**: for any matrices `A W Pbar` and any
`r > max (Matrix.perronRoot A) 1`, there exists `C > 0` such that
`|plantCost A W Pbar τ| ≤ C * r ^ (2 * τ.val)` (and in particular
`plantCost A W Pbar τ ≤ C * r ^ (2 * τ.val)`) for all `τ : ℕ+`. -/
theorem exists_abs_plantCost_le_mul_pow {lx : Type*} [Fintype lx] [DecidableEq lx]
    (A W Pbar : Matrix lx lx ℝ) {r : ℝ} (hr : max (Matrix.perronRoot A) 1 < r) :
    ∃ C > 0, ∀ τ : ℕ+, |plantCost A W Pbar τ| ≤ C * r ^ (2 * τ.val) := by
  have hr_perron : Matrix.perronRoot A < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hr_one : 1 < r := lt_of_le_of_lt (le_max_right _ _) hr
  have hr_pos : 0 < r := zero_lt_one.trans hr_one
  obtain ⟨C₀, hC₀, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ :=
    Matrix.exists_norm_pow_le_of_perronRoot_lt hr_perron
  set KP : ℝ := C₀ ^ 2 * (Fintype.card lx : ℝ) * ∑ a : lx, ∑ b : lx, |Pbar b a|
  set KW : ℝ := C₀ ^ 2 * (Fintype.card lx : ℝ) * ∑ a : lx, ∑ b : lx, |W b a|
  have hKP : 0 ≤ KP := by positivity
  have hKW : 0 ≤ KW := by positivity
  have hr2_sub_pos : 0 < r ^ 2 - 1 := sub_pos.mpr (by nlinarith)
  refine ⟨KP + KW / (r ^ 2 - 1) + 1, by positivity, fun τ ↦ ?_⟩
  have hρ2_le : ρ ^ 2 ≤ r ^ 2 := by nlinarith
  have hpow_le : ∀ j : ℕ, (ρ ^ 2) ^ j ≤ (r ^ 2) ^ j := fun j ↦
    pow_le_pow_left₀ (sq_nonneg ρ) hρ2_le j
  have hgeom : ∑ j ∈ Finset.range τ.val, (r ^ 2) ^ j ≤ (r ^ 2) ^ τ.val / (r ^ 2 - 1) := by
    rw [le_div_iff₀ hr2_sub_pos, geom_sum_mul]
    linarith
  have hsum_le : ∑ j ∈ Finset.range τ.val, (ρ ^ 2) ^ j ≤ (r ^ 2) ^ τ.val / (r ^ 2 - 1) :=
    (Finset.sum_le_sum fun j _ ↦ hpow_le j).trans hgeom
  have hP_term := abs_trace_mul_mul_transpose_le hC₀.le hρ_pos.le hbound Pbar τ.val
  have hW_term : ∀ j : ℕ, |(A ^ j * W * (A ^ j)ᵀ).trace| ≤ KW * (ρ ^ 2) ^ j := fun j ↦
    abs_trace_mul_mul_transpose_le hC₀.le hρ_pos.le hbound W j
  have hsum_abs :
      |∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace| ≤
        ∑ j ∈ Finset.range τ.val, |(A ^ j * W * (A ^ j)ᵀ).trace| :=
    Finset.abs_sum_le_sum_abs _ _
  have hpowr : (r ^ 2) ^ τ.val = r ^ (2 * τ.val) := (pow_mul r 2 τ.val).symm
  rw [plantCost_eq_sum]
  calc |((A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace +
          ∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace)|
      ≤ |(A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace| +
          |∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace| := abs_add_le _ _
    _ ≤ |(A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace| +
          ∑ j ∈ Finset.range τ.val, |(A ^ j * W * (A ^ j)ᵀ).trace| :=
        add_le_add le_rfl hsum_abs
    _ ≤ KP * (ρ ^ 2) ^ τ.val + ∑ j ∈ Finset.range τ.val, KW * (ρ ^ 2) ^ j :=
        add_le_add hP_term (Finset.sum_le_sum fun j _ ↦ hW_term j)
    _ = KP * (ρ ^ 2) ^ τ.val + KW * ∑ j ∈ Finset.range τ.val, (ρ ^ 2) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ KP * (r ^ 2) ^ τ.val + KW * ((r ^ 2) ^ τ.val / (r ^ 2 - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hpow_le τ.val) hKP)
          (mul_le_mul_of_nonneg_left hsum_le hKW)
    _ = (KP + KW / (r ^ 2 - 1)) * r ^ (2 * τ.val) := by rw [hpowr]; ring
    _ ≤ (KP + KW / (r ^ 2 - 1) + 1) * r ^ (2 * τ.val) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le _)

/-- Exponential upper bound `plantCost A W Pbar τ ≤ C * r ^ (2 * τ.val)` for any
`r > max (Matrix.perronRoot A) 1`. -/
theorem exists_plantCost_le_mul_pow {lx : Type*} [Fintype lx] [DecidableEq lx]
    (A W Pbar : Matrix lx lx ℝ) {r : ℝ} (hr : max (Matrix.perronRoot A) 1 < r) :
    ∃ C > 0, ∀ τ : ℕ+, plantCost A W Pbar τ ≤ C * r ^ (2 * τ.val) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_plantCost_le_mul_pow A W Pbar hr
  exact ⟨C, hC, fun τ ↦ (le_abs_self _).trans (hbound τ)⟩

/-- Uniform constant upper bound on `plantCost` when `Matrix.perronRoot A < 1` (Schur-stable
plant). -/
theorem exists_plantCost_le_const_of_perronRoot_lt_one {lx : Type*} [Fintype lx]
    [DecidableEq lx] (A W Pbar : Matrix lx lx ℝ) (hA : Matrix.perronRoot A < 1) :
    ∃ C > 0, ∀ τ : ℕ+, plantCost A W Pbar τ ≤ C := by
  obtain ⟨C₀, hC₀, ρ, ⟨hρ_pos, hρ_lt⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hA
  set KP : ℝ := C₀ ^ 2 * (Fintype.card lx : ℝ) * ∑ a : lx, ∑ b : lx, |Pbar b a|
  set KW : ℝ := C₀ ^ 2 * (Fintype.card lx : ℝ) * ∑ a : lx, ∑ b : lx, |W b a|
  have hKP : 0 ≤ KP := by positivity
  have hKW : 0 ≤ KW := by positivity
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hsub_pos : 0 < 1 - ρ ^ 2 := sub_pos.mpr hρ2_lt
  refine ⟨KP + KW / (1 - ρ ^ 2) + 1, by positivity, fun τ ↦ ?_⟩
  have hpow_le : (ρ ^ 2) ^ τ.val ≤ 1 := pow_le_one₀ (sq_nonneg ρ) hρ2_lt.le
  have hgeom : ∑ j ∈ Finset.range τ.val, (ρ ^ 2) ^ j ≤ 1 / (1 - ρ ^ 2) := by
    rw [le_div_iff₀ hsub_pos, geom_sum_mul_neg]
    linarith [pow_nonneg (sq_nonneg ρ) τ.val]
  have hP_term := abs_trace_mul_mul_transpose_le hC₀.le hρ_pos.le hbound Pbar τ.val
  have hW_term : ∀ j : ℕ, |(A ^ j * W * (A ^ j)ᵀ).trace| ≤ KW * (ρ ^ 2) ^ j := fun j ↦
    abs_trace_mul_mul_transpose_le hC₀.le hρ_pos.le hbound W j
  have hsum_abs :
      |∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace| ≤
        ∑ j ∈ Finset.range τ.val, |(A ^ j * W * (A ^ j)ᵀ).trace| :=
    Finset.abs_sum_le_sum_abs _ _
  refine (le_abs_self _).trans ?_
  rw [plantCost_eq_sum]
  calc |((A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace +
          ∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace)|
      ≤ |(A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace| +
          |∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace| := abs_add_le _ _
    _ ≤ |(A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace| +
          ∑ j ∈ Finset.range τ.val, |(A ^ j * W * (A ^ j)ᵀ).trace| :=
        add_le_add le_rfl hsum_abs
    _ ≤ KP * (ρ ^ 2) ^ τ.val + ∑ j ∈ Finset.range τ.val, KW * (ρ ^ 2) ^ j :=
        add_le_add hP_term (Finset.sum_le_sum fun j _ ↦ hW_term j)
    _ = KP * (ρ ^ 2) ^ τ.val + KW * ∑ j ∈ Finset.range τ.val, (ρ ^ 2) ^ j := by
        rw [← Finset.mul_sum]
    _ ≤ KP * 1 + KW * (1 / (1 - ρ ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_le hKP) (mul_le_mul_of_nonneg_left hgeom hKW)
    _ = KP + KW / (1 - ρ ^ 2) := by rw [mul_one, mul_one_div]
    _ ≤ KP + KW / (1 - ρ ^ 2) + 1 := by linarith

private theorem map_ofReal_pow {lx : Type*} [Fintype lx] [DecidableEq lx]
    (A : Matrix lx lx ℝ) (k : ℕ) : (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private theorem mulVec_pow_of_eigenvector {lx : Type*} [Fintype lx] [DecidableEq lx]
    {M : Matrix lx lx ℂ} {μ : ℂ} {v : lx → ℂ} (hMv : M *ᵥ v = μ • v) (k : ℕ) :
    (M ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, ← pow_succ]

/-- Frobenius trace lower bound for powers of any real square matrix on a nonempty index type:
`(Matrix.perronRoot A) ^ (2 * k) ≤ (A ^ k * (A ^ k)ᵀ).trace` for all `k : ℕ`. -/
theorem perronRoot_pow_two_mul_le_trace_mul_transpose {lx : Type*} [Fintype lx]
    [DecidableEq lx] [Nonempty lx] (A : Matrix lx lx ℝ) (k : ℕ) :
    Matrix.perronRoot A ^ (2 * k) ≤ (A ^ k * (A ^ k)ᵀ).trace := by
  let _ : NormedRing (Matrix lx lx ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix lx lx ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨μ, hμ_mem, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius (A.map Complex.ofReal)
  have hμ_norm : ‖μ‖ = Matrix.perronRoot A := by
    have heq : ENNReal.ofReal ‖μ‖ = ENNReal.ofReal (Matrix.perronRoot A) := by
      rw [← coe_nnNorm μ, ENNReal.ofReal_coe_nnreal, hμ_rad,
        Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg μ) (Matrix.perronRoot_nonneg A)).mp heq
  obtain ⟨v, hv_ne, hv_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ_mem
  set S : ℝ := ∑ j : lx, ‖v j‖ ^ 2
  have hS_pos : 0 < S := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
    have hpos : 0 < ‖v j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ j₀))
  have hpow_eig : ((A ^ k).map Complex.ofReal) *ᵥ v = μ ^ k • v := by
    rw [← map_ofReal_pow, mulVec_pow_of_eigenvector hv_eig k]
  have hLHS : ∑ i : lx, ‖(((A ^ k).map Complex.ofReal) *ᵥ v) i‖ ^ 2 = ‖μ‖ ^ (2 * k) * S := by
    rw [hpow_eig]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← Finset.mul_sum]
    rw [← pow_mul, mul_comm k 2]
  have hCS : ∀ i : lx, ‖(((A ^ k).map Complex.ofReal) *ᵥ v) i‖ ^ 2 ≤
      (∑ j : lx, (A ^ k) i j ^ 2) * S := by
    intro i
    have h1 : ‖(((A ^ k).map Complex.ofReal) *ᵥ v) i‖ ≤
        ∑ j : lx, |(A ^ k) i j| * ‖v j‖ := by
      rw [Matrix.mulVec, dotProduct]
      calc ‖∑ j : lx, ((A ^ k).map Complex.ofReal) i j * v j‖
          ≤ ∑ j : lx, ‖((A ^ k).map Complex.ofReal) i j * v j‖ := norm_sum_le _ _
        _ = ∑ j : lx, |(A ^ k) i j| * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.map_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(((A ^ k).map Complex.ofReal) *ᵥ v) i‖ ^ 2 ≤
        (∑ j : lx, |(A ^ k) i j| * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ j : lx, |(A ^ k) i j| * ‖v j‖) ^ 2 ≤
        (∑ j : lx, |(A ^ k) i j| ^ 2) * S :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |(A ^ k) i j|) (fun j ↦ ‖v j‖)
    simpa only [sq_abs] using h2.trans h3
  have hsum_CS : ‖μ‖ ^ (2 * k) * S ≤ (A ^ k * (A ^ k)ᵀ).trace * S := by
    calc ‖μ‖ ^ (2 * k) * S
        = ∑ i : lx, ‖(((A ^ k).map Complex.ofReal) *ᵥ v) i‖ ^ 2 := hLHS.symm
      _ ≤ ∑ i : lx, (∑ j : lx, (A ^ k) i j ^ 2) * S :=
          Finset.sum_le_sum fun i _ ↦ hCS i
      _ = (∑ i : lx, ∑ j : lx, (A ^ k) i j ^ 2) * S := by rw [← Finset.sum_mul]
      _ = (A ^ k * (A ^ k)ᵀ).trace * S := by
          congr 1
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [← hμ_norm]
  exact le_of_mul_le_mul_right hsum_CS hS_pos

private theorem exists_pos_mul_trace_mul_transpose_le_of_posDef {lx : Type*} [Fintype lx]
    [Nonempty lx] {M : Matrix lx lx ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ B : Matrix lx lx ℝ, c * (B * Bᵀ).trace ≤ (B * M * Bᵀ).trace := by
  classical
  let evals := hM.isHermitian.eigenvalues
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty evals
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
  have hc_le : ∀ i, c ≤ evals i := fun i ↦ Finset.inf'_le evals (Finset.mem_univ i)
  have hDiff_psd : (M - c • (1 : Matrix lx lx ℝ)).PosSemidef := by
    let U := hM.isHermitian.eigenvectorUnitary
    have hdiag_psd : (Matrix.diagonal fun i ↦ evals i - c).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hc_le i)
    have hM_eq : M = (U : Matrix lx lx ℝ) * Matrix.diagonal evals * star (U : Matrix lx lx ℝ) := by
      simpa [Unitary.conjStarAlgAut_apply] using hM.isHermitian.spectral_theorem
    have hc_eq : c • (1 : Matrix lx lx ℝ) =
        (U : Matrix lx lx ℝ) * Matrix.diagonal (fun _ ↦ c) * star (U : Matrix lx lx ℝ) := by
      have hdiag_c : Matrix.diagonal (fun _ : lx ↦ c) = c • (1 : Matrix lx lx ℝ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag_c, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star,
        Unitary.coe_mul_star_self]
    have hsub_eq : M - c • (1 : Matrix lx lx ℝ) =
        (U : Matrix lx lx ℝ) * Matrix.diagonal (fun i ↦ evals i - c) *
          (U : Matrix lx lx ℝ)ᴴ := by
      rw [hM_eq, hc_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.star_eq_conjTranspose]
      congr 1; congr 1
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hsub_eq]
    exact hdiag_psd.mul_mul_conjTranspose_same (U : Matrix lx lx ℝ)
  refine ⟨c, hc_pos, fun B ↦ ?_⟩
  have hB_psd : (B * (M - c • (1 : Matrix lx lx ℝ)) * Bᵀ).PosSemidef := by
    simpa using hDiff_psd.mul_mul_conjTranspose_same B
  have htr : 0 ≤ (B * M * Bᵀ - c • (B * Bᵀ)).trace := by
    have hmat : B * (M - c • (1 : Matrix lx lx ℝ)) * Bᵀ = B * M * Bᵀ - c • (B * Bᵀ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [← hmat]
    exact hB_psd.trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at htr
  exact htr

/-- Exponential lower bound on `plantCost` when the process noise covariance `W` is positive
definite. -/
theorem exists_pos_mul_pow_le_plantCost_of_posDef_noise {lx : Type*} [Fintype lx] [DecidableEq lx]
    [Nonempty lx] (A : Matrix lx lx ℝ) {W Pbar : Matrix lx lx ℝ}
    (hP : Pbar.PosSemidef) (hW : W.PosDef) :
    ∃ c > 0, ∀ τ : ℕ+, c * Matrix.perronRoot A ^ (2 * (τ.val - 1)) ≤ plantCost A W Pbar τ := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_trace_mul_transpose_le_of_posDef hW
  refine ⟨c, hc_pos, fun τ ↦ ?_⟩
  have hmem : τ.val - 1 ∈ Finset.range τ.val := Finset.mem_range.mpr (Nat.sub_lt τ.pos zero_lt_one)
  have hP_nn : 0 ≤ (A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace :=
    (hP.mul_mul_conjTranspose_same (A ^ τ.val)).trace_nonneg
  have hW_nn : ∀ j ∈ Finset.range τ.val, 0 ≤ (A ^ j * W * (A ^ j)ᵀ).trace := fun j _ ↦
    (hW.posSemidef.mul_mul_conjTranspose_same (A ^ j)).trace_nonneg
  have hsingle : (A ^ (τ.val - 1) * W * (A ^ (τ.val - 1))ᵀ).trace ≤ plantCost A W Pbar τ := by
    rw [plantCost_eq_sum]
    exact le_add_of_nonneg_of_le hP_nn (Finset.single_le_sum hW_nn hmem)
  calc c * Matrix.perronRoot A ^ (2 * (τ.val - 1))
      ≤ c * (A ^ (τ.val - 1) * (A ^ (τ.val - 1))ᵀ).trace :=
        mul_le_mul_of_nonneg_left (perronRoot_pow_two_mul_le_trace_mul_transpose A _) hc_pos.le
    _ ≤ (A ^ (τ.val - 1) * W * (A ^ (τ.val - 1))ᵀ).trace := hc_bound (A ^ (τ.val - 1))
    _ ≤ plantCost A W Pbar τ := hsingle

/-- Exponential lower bound on `plantCost` when the steady-state initial covariance `Pbar` is
positive definite, yielding exponent `2 * τ.val`. -/
theorem exists_pos_mul_pow_le_plantCost_of_posDef_init {lx : Type*} [Fintype lx] [DecidableEq lx]
    [Nonempty lx] (A : Matrix lx lx ℝ) {W Pbar : Matrix lx lx ℝ}
    (hP : Pbar.PosDef) (hW : W.PosSemidef) :
    ∃ c > 0, ∀ τ : ℕ+, c * Matrix.perronRoot A ^ (2 * τ.val) ≤ plantCost A W Pbar τ := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_trace_mul_transpose_le_of_posDef hP
  refine ⟨c, hc_pos, fun τ ↦ ?_⟩
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range τ.val, (A ^ j * W * (A ^ j)ᵀ).trace :=
    Finset.sum_nonneg fun j _ ↦ (hW.mul_mul_conjTranspose_same (A ^ j)).trace_nonneg
  have hP_le : (A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace ≤ plantCost A W Pbar τ := by
    rw [plantCost_eq_sum]
    exact le_add_of_nonneg_right hsum_nn
  calc c * Matrix.perronRoot A ^ (2 * τ.val)
      ≤ c * (A ^ τ.val * (A ^ τ.val)ᵀ).trace :=
        mul_le_mul_of_nonneg_left (perronRoot_pow_two_mul_le_trace_mul_transpose A _) hc_pos.le
    _ ≤ (A ^ τ.val * Pbar * (A ^ τ.val)ᵀ).trace := hc_bound (A ^ τ.val)
    _ ≤ plantCost A W Pbar τ := hP_le

/-- Unified exponential lower bound on `plantCost` with exponent `2 * (τ.val - 1)`: holds
whenever `W.PosDef`, or `Pbar.PosDef` and `0 < Matrix.perronRoot A`. -/
theorem exists_pos_mul_pow_le_plantCost_of_posDef {lx : Type*} [Fintype lx] [DecidableEq lx]
    [Nonempty lx] (A : Matrix lx lx ℝ) {W Pbar : Matrix lx lx ℝ}
    (hP : Pbar.PosSemidef) (hW : W.PosSemidef)
    (hPos : W.PosDef ∨ (Pbar.PosDef ∧ 0 < Matrix.perronRoot A)) :
    ∃ c > 0, ∀ τ : ℕ+, c * Matrix.perronRoot A ^ (2 * (τ.val - 1)) ≤ plantCost A W Pbar τ := by
  rcases hPos with hW_pd | ⟨hP_pd, hρ_pos⟩
  · exact exists_pos_mul_pow_le_plantCost_of_posDef_noise A hP hW_pd
  · obtain ⟨c₀, hc₀, hbound⟩ := exists_pos_mul_pow_le_plantCost_of_posDef_init A hP_pd hW
    refine ⟨c₀ * Matrix.perronRoot A ^ 2, mul_pos hc₀ (sq_pos_of_pos hρ_pos), fun τ ↦ ?_⟩
    have hpow : Matrix.perronRoot A ^ (2 * τ.val) =
        Matrix.perronRoot A ^ 2 * Matrix.perronRoot A ^ (2 * (τ.val - 1)) := by
      have hdecomp : 2 * τ.val = 2 + 2 * (τ.val - 1) := by
        have := τ.pos
        omega
      rw [hdecomp, pow_add]
    calc c₀ * Matrix.perronRoot A ^ 2 * Matrix.perronRoot A ^ (2 * (τ.val - 1))
        = c₀ * Matrix.perronRoot A ^ (2 * τ.val) := by rw [mul_assoc, ← hpow]
      _ ≤ plantCost A W Pbar τ := hbound τ

end SpectralBounds

end Papers.arxiv_2205_12267
