/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2205_01633.Applications

/-!
# Proximal ADMM (`pADMM`) Subproblems, Proximal Metric, and Full Iteration

Off-diagonal operator extraction `Off(Q)`, memory-reduced proximal metric
`R_x = σ_hat • I_n - Off(Q)`, strictly convex normal-equation characterization of the proximal
`x`-subproblem, and full four-block primal-dual iteration `(w_{t+1}, x_{t+1}, y_{1,t+1}, y_{2,t+1})`
of Algorithm `pADMM` for discretized PDE-constrained quadratic programming in Spyridon Pougkakiotis
and Dionysios S. Kalogerias, *A Zeroth-order Proximal Stochastic Gradient Method for Weakly Convex
Stochastic Optimization* (`arXiv:2205.01633`, Subsection 4.2.1).

## Main declarations

* **Diagonal / off-diagonal extraction and proximal metric `R_x`**:
  `Optimization.diagCLM`, `Papers.«arxiv-2205.01633».offDiagOp`,
  `Papers.«arxiv-2205.01633».offDiagOp_entry_diag`,
  `Papers.«arxiv-2205.01633».offDiagOp_entry_offDiag`,
  `Papers.«arxiv-2205.01633».pADMMProxMetric`,
  `Papers.«arxiv-2205.01633».pADMMProxMetric_symm`,
  `Papers.«arxiv-2205.01633».pADMMProxMetric_posDef_of_norm_lt`,
  `Papers.«arxiv-2205.01633».add_pADMMProxMetric_coord`.
* **Proximal `x`-subproblem and normal-equation solver**:
  `Papers.«arxiv-2205.01633».pADMM_x_subproblem`,
  `Papers.«arxiv-2205.01633».pADMM_x_operator`,
  `Papers.«arxiv-2205.01633».pADMM_x_operator_pADMMProxMetric_apply`,
  `Papers.«arxiv-2205.01633».pADMM_x_rhs`,
  `Papers.«arxiv-2205.01633».pADMM_x_update`,
  `Papers.«arxiv-2205.01633».pADMM_x_operator_bijective`,
  `Papers.«arxiv-2205.01633».pADMM_x_subproblem_eq_update`.
* **Full Algorithm `pADMM` state, step, trajectory, subproblem optimality, and witness**:
  `Papers.«arxiv-2205.01633».pADMMState`, `Papers.«arxiv-2205.01633».pADMMStep`,
  `Papers.«arxiv-2205.01633».pADMMIterate`, `Papers.«arxiv-2205.01633».pADMMStep_optimality`,
  `Papers.«arxiv-2205.01633».pADMMStep_optimality_pADMMProxMetric`,
  `Papers.«arxiv-2205.01633».exists_nontrivial_pADMM_witness`.

## Source correspondence

Anchored to `arXiv:2205.01633` (`arXiv:2205.01633`, Subsection 4.2.1,
lines 487–505):
* `\label{proximal ADMM algorithm}` (lines 489–501): `pADMM_x_subproblem`, `pADMM_x_operator`,
  `pADMM_x_rhs`, `pADMM_x_update`, `pADMM_x_operator_bijective`, `pADMM_x_subproblem_eq_update`,
  `pADMMState`, `pADMMStep`, `pADMMIterate`, `pADMMStep_optimality`,
  `pADMMStep_optimality_pADMMProxMetric`, `exists_nontrivial_pADMM_witness`.
* Off-diagonal proximal metric `R_x = σ_hat I_n - Off(Q)` and step-size choice (lines 502–505):
  `Optimization.diagCLM`, `offDiagOp`, `offDiagOp_entry_diag`, `offDiagOp_entry_offDiag`,
  `pADMMProxMetric`, `pADMMProxMetric_symm`, `pADMMProxMetric_posDef_of_norm_lt`,
  `add_pADMMProxMetric_coord`, `pADMM_x_operator_pADMMProxMetric_apply`.
-/

public section
noncomputable section

open InnerProductSpace NonsmoothOptimization Real Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 1. Off-Diagonal Extraction and Proximal Metric `R_x` -/

section ProximalMetric

/-- Off-diagonal extraction `Off(B) = B - Diag(B)` on `EuclideanSpace ℝ (Fin n)`, having zero
diagonal entries and off-diagonal entries equal to those of `B`. -/
def offDiagOp {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  B - Optimization.diagCLM (fun i : Fin n ↦ B (EuclideanSpace.single i (1 : ℝ)) i)

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».offDiagOp`. -/
theorem offDiagOp_def {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    offDiagOp B =
      B - Optimization.diagCLM (fun i : Fin n ↦ B (EuclideanSpace.single i (1 : ℝ)) i) := by rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».offDiagOp`. -/
@[simp, grind =] theorem offDiagOp_apply {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    offDiagOp B x =
      B x - Optimization.diagCLM (fun i : Fin n ↦ B (EuclideanSpace.single i (1 : ℝ)) i) x := by
  rfl

/-- Diagonal matrix entries of `offDiagOp B` vanish (`⟪e_i, Off(B) e_i⟫ = 0`). -/
theorem offDiagOp_entry_diag {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), offDiagOp B (EuclideanSpace.single i (1 : ℝ))⟫ = 0 := by
  rw [PiLp.inner_apply]
  simp [Optimization.diagCLM_apply, EuclideanSpace.single, PiLp.single_apply]

/-- Off-diagonal matrix entries of `offDiagOp B` coincide with those of `B` (`i ≠ j`). -/
theorem offDiagOp_entry_offDiag {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), offDiagOp B (EuclideanSpace.single j (1 : ℝ))⟫ =
      ⟪EuclideanSpace.single i (1 : ℝ), B (EuclideanSpace.single j (1 : ℝ))⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp [Optimization.diagCLM_apply, EuclideanSpace.single, hij]
  · simp [EuclideanSpace.single, PiLp.single_apply, hki]

/-- Memory-reduced proximal metric operator `R_x = σ_hat • I_n - Off(Q)` on
`EuclideanSpace ℝ (Fin n)`. -/
def pADMMProxMetric {n : ℕ} (σ_hat : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  σ_hat • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - offDiagOp Q

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».pADMMProxMetric`. -/
theorem pADMMProxMetric_def {n : ℕ} (σ_hat : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pADMMProxMetric σ_hat Q =
      σ_hat • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - offDiagOp Q := by rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».pADMMProxMetric`. -/
@[simp, grind =] theorem pADMMProxMetric_apply {n : ℕ} (σ_hat : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    pADMMProxMetric σ_hat Q x = σ_hat • x - offDiagOp Q x := by rfl

/-- Symmetry preservation: if `Q` is symmetric wrt the Euclidean inner product, so is
`pADMMProxMetric σ_hat Q`. -/
theorem pADMMProxMetric_symm {n : ℕ} (σ_hat : ℝ)
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hQ_symm : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, Q y⟫ = ⟪Q x, y⟫)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, pADMMProxMetric σ_hat Q y⟫ = ⟪pADMMProxMetric σ_hat Q x, y⟫ := by
  have hdiag :
      ⟪x, Optimization.diagCLM (fun i : Fin n ↦ Q (EuclideanSpace.single i (1 : ℝ)) i) y⟫ =
      ⟪Optimization.diagCLM (fun i : Fin n ↦ Q (EuclideanSpace.single i (1 : ℝ)) i) x, y⟫ :=
    (Optimization.diagCLM_symm
      (fun i : Fin n ↦ Q (EuclideanSpace.single i (1 : ℝ)) i) x y).symm
  simp only [pADMMProxMetric_apply, offDiagOp_apply, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, hQ_symm x y, hdiag]

/-- Whenever `‖offDiagOp Q‖ < σ_hat`, the memory-reduced proximal metric `pADMMProxMetric σ_hat Q`
is strictly positive definite (`u ≠ 0 → 0 < ⟪u, pADMMProxMetric σ_hat Q u⟫`). -/
theorem pADMMProxMetric_posDef_of_norm_lt {n : ℕ} {σ_hat : ℝ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hσ_hat : ‖offDiagOp Q‖ < σ_hat) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    0 < ⟪u, pADMMProxMetric σ_hat Q u⟫ := by
  rw [pADMMProxMetric_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
  have hle : ⟪u, offDiagOp Q u⟫ ≤ ‖offDiagOp Q‖ * ‖u‖ ^ 2 := by
    calc ⟪u, offDiagOp Q u⟫ ≤ ‖u‖ * ‖offDiagOp Q u‖ := real_inner_le_norm u (offDiagOp Q u)
      _ ≤ ‖u‖ * (‖offDiagOp Q‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((offDiagOp Q).le_opNorm u) (norm_nonneg u)
      _ = ‖offDiagOp Q‖ * ‖u‖ ^ 2 := by ring
  nlinarith

/-- Cancellation of off-diagonal entries: `Q + pADMMProxMetric σ_hat Q` is purely diagonal, acting
coordinatewise as `(σ_hat + (Q e_i)_i) * x_i`. -/
theorem add_pADMMProxMetric_coord {n : ℕ} (σ_hat : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((Q + pADMMProxMetric σ_hat Q) x) i =
      (σ_hat + Q (EuclideanSpace.single i (1 : ℝ)) i) * x i := by
  simp only [add_apply, pADMMProxMetric_apply, offDiagOp_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Optimization.diagCLM_apply]
  ring

end ProximalMetric

/-! ### 2. Proximal `x`-Subproblem and Full Algorithm `pADMM` -/

section ProximalADMMIteration

/-- Objective of the proximal `x`-subproblem in Algorithm `pADMM`:
`x ↦ L_σ(x, w, y₁, y₂) + (1 / 2) * ⟪x - x_prev, R_x (x - x_prev)⟫`. -/
def pADMM_x_subproblem {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ x : EuclideanSpace ℝ (Fin n)) : EReal :=
  admmAugLagrangian c Q d K A b σ x w y₁ y₂ +
    (((1 / 2 : ℝ) * ⟪x - x_prev, R_x (x - x_prev)⟫ : ℝ) : EReal)

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».pADMM_x_subproblem`. -/
theorem pADMM_x_subproblem_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ x : EuclideanSpace ℝ (Fin n)) :
    pADMM_x_subproblem c Q R_x d K A b σ x_prev w y₁ y₂ x =
      admmAugLagrangian c Q d K A b σ x w y₁ y₂ +
        (((1 / 2 : ℝ) * ⟪x - x_prev, R_x (x - x_prev)⟫ : ℝ) : EReal) := by rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».pADMM_x_subproblem`. -/
@[simp, grind =] theorem pADMM_x_subproblem_apply {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ x : EuclideanSpace ℝ (Fin n)) :
    pADMM_x_subproblem c Q R_x d K A b σ x_prev w y₁ y₂ x =
      ((⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ + diagL1Norm d w - ⟪y₁, A x - b⟫ - ⟪y₂, w - x⟫ +
        (σ / 2) * ‖A x - b‖ ^ 2 + (σ / 2) * ‖w - x‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator K w +
        (((1 / 2 : ℝ) * ⟪x - x_prev, R_x (x - x_prev)⟫ : ℝ) : EReal) := by
  rw [pADMM_x_subproblem_def, admmAugLagrangian_apply]

/-- Normal-equation linear operator `Q + R_x + σ • (A† ∘L A + I_n)` for the `pADMM`
`x`-subproblem. -/
def pADMM_x_operator {n m : ℕ}
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Q + R_x + σ • (A.adjoint.comp A + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».pADMM_x_operator`. -/
theorem pADMM_x_operator_def {n m : ℕ}
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (σ : ℝ) :
    pADMM_x_operator Q R_x A σ =
      Q + R_x + σ • (A.adjoint.comp A + ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».pADMM_x_operator`. -/
@[simp, grind =] theorem pADMM_x_operator_apply {n m : ℕ}
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pADMM_x_operator Q R_x A σ x = Q x + R_x x + σ • (A.adjoint (A x) + x) := by rfl

/-- Coordinatewise off-diagonal cancellation in the `pADMM` `x`-subproblem operator when
`R_x = pADMMProxMetric σ_hat Q`: the off-diagonal entries of `Q` and `R_x` cancel, leaving only
the diagonal action `(σ_hat + (Q e_i)_i + σ) * x_i` plus the penalty coupling
`σ * (A† (A x))_i`. -/
theorem pADMM_x_operator_pADMMProxMetric_apply {n m : ℕ} (σ_hat : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (pADMM_x_operator Q (pADMMProxMetric σ_hat Q) A σ x) i =
      (σ_hat + Q (EuclideanSpace.single i (1 : ℝ)) i + σ) * x i +
        σ * (A.adjoint (A x)) i := by
  have h := add_pADMMProxMetric_coord σ_hat Q x i
  simp only [add_apply, PiLp.add_apply] at h
  simp only [pADMM_x_operator_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- Right-hand side `R_x x_prev - c + A† (y₁ + σ • b) - y₂ + σ • w` of the normal equation for the
`pADMM` `x`-subproblem. -/
def pADMM_x_rhs {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  R_x x_prev - c + A.adjoint (y₁ + σ • b) - y₂ + σ • w

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».pADMM_x_rhs`. -/
theorem pADMM_x_rhs_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    pADMM_x_rhs c R_x A b σ x_prev w y₁ y₂ =
      R_x x_prev - c + A.adjoint (y₁ + σ • b) - y₂ + σ • w := by rfl

/-- Closed-form primal `x`-update of Algorithm `pADMM`, solving
`pADMM_x_operator Q R_x A σ x_{t+1} = pADMM_x_rhs c R_x A b σ x_t w_{t+1} y_{1,t} y_{2,t}` when
`pADMM_x_operator Q R_x A σ` is injective (defaulting to `x_prev` otherwise). -/
def pADMM_x_update {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : Function.Injective (pADMM_x_operator Q R_x A σ) then
    (LinearEquiv.ofInjectiveEndo (pADMM_x_operator Q R_x A σ).toLinearMap h).symm
      (pADMM_x_rhs c R_x A b σ x_prev w y₁ y₂)
  else x_prev

/-- Evaluation of `Papers.«arxiv-2205.01633».pADMM_x_update` when `pADMM_x_operator Q R_x A σ` is
injective. -/
theorem pADMM_x_update_of_injective {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n))
    (h : Function.Injective (pADMM_x_operator Q R_x A σ)) :
    pADMM_x_update c Q R_x A b σ x_prev w y₁ y₂ =
      (LinearEquiv.ofInjectiveEndo (pADMM_x_operator Q R_x A σ).toLinearMap h).symm
        (pADMM_x_rhs c R_x A b σ x_prev w y₁ y₂) := by
  unfold pADMM_x_update
  exact dite_eq_left_of_eq_true (eq_true h)

/-- Fallback evaluation of `Papers.«arxiv-2205.01633».pADMM_x_update` when
`pADMM_x_operator Q R_x A σ` is not injective. -/
theorem pADMM_x_update_of_not_injective {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ)
    (x_prev w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n))
    (h : ¬ Function.Injective (pADMM_x_operator Q R_x A σ)) :
    pADMM_x_update c Q R_x A b σ x_prev w y₁ y₂ = x_prev := by
  unfold pADMM_x_update
  exact dite_eq_right_of_eq_false (eq_false h)

private lemma pADMM_x_quad_expansion_aux {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (c x_prev w : E) (Q R_x : E →L[ℝ] E) (A : E →L[ℝ] F) (b y₁ : F) (y₂ : E) (g_w σ : ℝ)
    (hQ_symm : ∀ u v : E, ⟪u, Q v⟫ = ⟪Q u, v⟫)
    (hR_symm : ∀ u v : E, ⟪u, R_x v⟫ = ⟪R_x u, v⟫) (x₀ x : E) :
    let Φ : E → ℝ := fun z ↦
      ⟪c, z⟫ + (1 / 2 : ℝ) * ⟪z, Q z⟫ + g_w - ⟪y₁, A z - b⟫ - ⟪y₂, w - z⟫ +
        (σ / 2) * ‖A z - b‖ ^ 2 + (σ / 2) * ‖w - z‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪z - x_prev, R_x (z - x_prev)⟫
    let H : E →L[ℝ] E := Q + R_x + σ • (A.adjoint.comp A + ContinuousLinearMap.id ℝ E)
    let rhs : E := R_x x_prev - c + A.adjoint (y₁ + σ • b) - y₂ + σ • w
    Φ x = Φ x₀ + ⟪H x₀ - rhs, x - x₀⟫ + (1 / 2 : ℝ) * ⟪x - x₀, H (x - x₀)⟫ := by
  dsimp only
  set δ : E := x - x₀
  have hx : x = x₀ + δ := (add_sub_cancel x₀ x).symm
  have h1 : ⟪c, x₀ + δ⟫ = ⟪c, x₀⟫ + ⟪c, δ⟫ := inner_add_right c x₀ δ
  have h2 : ⟪x₀ + δ, Q (x₀ + δ)⟫ = ⟪x₀, Q x₀⟫ + 2 * ⟪Q x₀, δ⟫ + ⟪δ, Q δ⟫ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hQ_symm x₀ δ,
      real_inner_comm δ (Q x₀)]
    ring
  have h3 : ⟪y₁, A (x₀ + δ) - b⟫ = ⟪y₁, A x₀ - b⟫ + ⟪A.adjoint y₁, δ⟫ := by
    rw [map_add, add_sub_right_comm, inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  have h4 : ⟪y₂, w - (x₀ + δ)⟫ = ⟪y₂, w - x₀⟫ - ⟪y₂, δ⟫ := by
    rw [sub_add_eq_sub_sub, inner_sub_right]
  have hadj1 : ⟪A x₀ - b, A δ⟫ = ⟪A.adjoint (A x₀), δ⟫ - ⟪A.adjoint b, δ⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_left]
  have hadj2 : ‖A δ‖ ^ 2 = ⟪δ, A.adjoint (A δ)⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
  have h5 : ‖A (x₀ + δ) - b‖ ^ 2 =
      ‖A x₀ - b‖ ^ 2 + 2 * (⟪A.adjoint (A x₀), δ⟫ - ⟪A.adjoint b, δ⟫) + ⟪δ, A.adjoint (A δ)⟫ := by
    rw [map_add, add_sub_right_comm, norm_add_sq_real, hadj1, hadj2]
  have h6 : ‖w - (x₀ + δ)‖ ^ 2 =
      ‖w - x₀‖ ^ 2 - 2 * (⟪w, δ⟫ - ⟪x₀, δ⟫) + ⟪δ, δ⟫ := by
    rw [sub_add_eq_sub_sub, norm_sub_sq_real, inner_sub_left, ← real_inner_self_eq_norm_sq δ]
  have h7 : ⟪(x₀ + δ) - x_prev, R_x ((x₀ + δ) - x_prev)⟫ =
      ⟪x₀ - x_prev, R_x (x₀ - x_prev)⟫ + 2 * (⟪R_x x₀, δ⟫ - ⟪R_x x_prev, δ⟫) + ⟪δ, R_x δ⟫ := by
    have hR_lin : ⟪R_x (x₀ - x_prev), δ⟫ = ⟪R_x x₀, δ⟫ - ⟪R_x x_prev, δ⟫ := by
      rw [map_sub, inner_sub_left]
    rw [add_sub_right_comm, map_add, inner_add_left, inner_add_right, inner_add_right,
      hR_symm (x₀ - x_prev) δ, real_inner_comm (R_x (x₀ - x_prev)) δ, hR_lin]
    ring
  have hlin : ⟪(Q + R_x + σ • (A.adjoint.comp A + ContinuousLinearMap.id ℝ E)) x₀ -
      (R_x x_prev - c + A.adjoint (y₁ + σ • b) - y₂ + σ • w), δ⟫ =
      ⟪Q x₀, δ⟫ + ⟪R_x x₀, δ⟫ + σ * (⟪A.adjoint (A x₀), δ⟫ + ⟪x₀, δ⟫) -
        (⟪R_x x_prev, δ⟫ - ⟪c, δ⟫ + (⟪A.adjoint y₁, δ⟫ + σ * ⟪A.adjoint b, δ⟫) -
          ⟪y₂, δ⟫ + σ * ⟪w, δ⟫) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, inner_sub_left, inner_add_left,
      real_inner_smul_left]
  have hquad : ⟪δ, (Q + R_x + σ • (A.adjoint.comp A + ContinuousLinearMap.id ℝ E)) δ⟫ =
      ⟪δ, Q δ⟫ + ⟪δ, R_x δ⟫ + σ * (⟪δ, A.adjoint (A δ)⟫ + ⟪δ, δ⟫) := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right]
  rw [hx, h1, h2, h3, h4, h5, h6, h7, hlin, hquad]
  ring

private lemma pADMM_x_operator_pd_aux {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Q R_x : E →L[ℝ] E} {A : E →L[ℝ] F} {σ : ℝ}
    (hQ_psd : ∀ u : E, 0 ≤ ⟪u, Q u⟫) (hR_pd : ∀ u : E, u ≠ 0 → 0 < ⟪u, R_x u⟫)
    (hσ : 0 ≤ σ) {u : E} (hu : u ≠ 0) :
    0 < ⟪u, (Q + R_x + σ • (A.adjoint.comp A + ContinuousLinearMap.id ℝ E)) u⟫ := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    inner_add_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  have hQ := hQ_psd u
  have hR := hR_pd u hu
  have hpen : 0 ≤ σ * (‖A u‖ ^ 2 + ‖u‖ ^ 2) := by positivity
  linarith

/-- **Strict positive-definiteness and bijectivity of `pADMM_x_operator`**: whenever `Q` is
positive semidefinite, `R_x` is positive definite, and `0 ≤ σ`, `pADMM_x_operator Q R_x A σ` is
strictly positive definite (`u ≠ 0 → 0 < ⟪u, H u⟫`) and bijective on
`EuclideanSpace ℝ (Fin n)`. -/
theorem pADMM_x_operator_bijective {n m : ℕ}
    {Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) {σ : ℝ}
    (hQ_psd : ∀ u : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪u, Q u⟫)
    (hR_pd : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪u, R_x u⟫) (hσ : 0 ≤ σ) :
    (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪u, pADMM_x_operator Q R_x A σ u⟫) ∧
      Function.Bijective (pADMM_x_operator Q R_x A σ) := by
  have hpd : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪u, pADMM_x_operator Q R_x A σ u⟫ := by
    intro u hu; rw [pADMM_x_operator_def]; exact pADMM_x_operator_pd_aux hQ_psd hR_pd hσ hu
  have hinj : Function.Injective (pADMM_x_operator Q R_x A σ).toLinearMap := fun u v huv ↦ by
    by_contra hne
    have hsub : (pADMM_x_operator Q R_x A σ) (u - v) = 0 := by
      rw [map_sub, sub_eq_zero]; exact huv
    have hpos := hpd (u - v) (sub_ne_zero.2 hne)
    rw [hsub, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hpd, hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **Unique global minimizer and normal-equation characterization of the `pADMM` `x`-subproblem**:
when `Q` is symmetric positive semidefinite, `R_x` is symmetric positive definite, `0 ≤ σ`, and
`w ∈ K`, `xStar = pADMM_x_update c Q R_x A b σ x_prev w y₁ y₂` is both the unique global minimizer
of `pADMM_x_subproblem c Q R_x d K A b σ x_prev w y₁ y₂` and the unique solution of the normal
equation `pADMM_x_operator Q R_x A σ x = pADMM_x_rhs c R_x A b σ x_prev w y₁ y₂`. -/
theorem pADMM_x_subproblem_eq_update {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n))
    {Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (d : Fin n → ℝ) {K : Set (EuclideanSpace ℝ (Fin n))}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ}
    (hQ_symm : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, Q v⟫ = ⟪Q u, v⟫)
    (hQ_psd : ∀ u : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪u, Q u⟫)
    (hR_symm : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, R_x v⟫ = ⟪R_x u, v⟫)
    (hR_pd : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪u, R_x u⟫)
    (hσ : 0 ≤ σ) (x_prev : EuclideanSpace ℝ (Fin n)) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ K)
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    let xStar := pADMM_x_update c Q R_x A b σ x_prev w y₁ y₂
    (∀ x : EuclideanSpace ℝ (Fin n),
        IsMinOn (pADMM_x_subproblem c Q R_x d K A b σ x_prev w y₁ y₂) Set.univ x ↔ x = xStar) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        pADMM_x_operator Q R_x A σ x = pADMM_x_rhs c R_x A b σ x_prev w y₁ y₂ ↔ x = xStar) := by
  dsimp only
  obtain ⟨hpd, hbij⟩ := pADMM_x_operator_bijective A hQ_psd hR_pd hσ
  have hinj : Function.Injective (pADMM_x_operator Q R_x A σ) := hbij.1
  set xStar : EuclideanSpace ℝ (Fin n) := pADMM_x_update c Q R_x A b σ x_prev w y₁ y₂
  set rhs : EuclideanSpace ℝ (Fin n) := pADMM_x_rhs c R_x A b σ x_prev w y₁ y₂
  have hxStar_eq : xStar =
      (LinearEquiv.ofInjectiveEndo (pADMM_x_operator Q R_x A σ).toLinearMap hinj).symm rhs :=
    pADMM_x_update_of_injective c A b σ x_prev w y₁ y₂ hinj
  have hnormal_star : pADMM_x_operator Q R_x A σ xStar = rhs := by
    rw [hxStar_eq]
    exact LinearEquiv.apply_symm_apply
      (LinearEquiv.ofInjectiveEndo (pADMM_x_operator Q R_x A σ).toLinearMap hinj) rhs
  have hnormal_iff : ∀ x : EuclideanSpace ℝ (Fin n),
      pADMM_x_operator Q R_x A σ x = rhs ↔ x = xStar :=
    fun x ↦ ⟨fun hx ↦ hinj (hx.trans hnormal_star.symm), fun hx ↦ hx ▸ hnormal_star⟩
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
    ⟪c, z⟫ + (1 / 2 : ℝ) * ⟪z, Q z⟫ + diagL1Norm d w - ⟪y₁, A z - b⟫ - ⟪y₂, w - z⟫ +
      (σ / 2) * ‖A z - b‖ ^ 2 + (σ / 2) * ‖w - z‖ ^ 2 +
      (1 / 2 : ℝ) * ⟪z - x_prev, R_x (z - x_prev)⟫
  have hobj_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      pADMM_x_subproblem c Q R_x d K A b σ x_prev w y₁ y₂ z = (Φ z : EReal) := fun z ↦ by
    rw [pADMM_x_subproblem_apply, VariationalAnalysis.charIndicator_of_mem hw, add_zero,
      ← EReal.coe_add]
  have hexp_star : ∀ z : EuclideanSpace ℝ (Fin n),
      Φ z = Φ xStar + (1 / 2 : ℝ) * ⟪z - xStar, pADMM_x_operator Q R_x A σ (z - xStar)⟫ :=
    fun z ↦ by
      have hq := pADMM_x_quad_expansion_aux c x_prev w Q R_x A b y₁ y₂ (diagL1Norm d w) σ
        hQ_symm hR_symm xStar z
      dsimp only at hq
      rw [← pADMM_x_operator_def, ← pADMM_x_rhs_def,
        show pADMM_x_rhs c R_x A b σ x_prev w y₁ y₂ = rhs from rfl,
        hnormal_star, sub_self, inner_zero_left, add_zero] at hq
      exact hq
  refine ⟨fun x ↦ ?_, hnormal_iff⟩
  rw [isMinOn_univ_iff]
  simp_rw [hobj_eq, EReal.coe_le_coe_iff]
  constructor
  · intro hmin
    by_contra hne
    have hle := hmin xStar
    rw [hexp_star x] at hle
    have hpos := hpd (x - xStar) (sub_ne_zero.2 hne)
    linarith
  · rintro rfl z
    rw [hexp_star z]
    by_cases hz : z = xStar
    · subst hz; simp
    · linarith [hpd (z - xStar) (sub_ne_zero.2 hz)]

/-- Primal-dual iterate state `(x_t, w_t, y_{1,t}, y_{2,t}) ∈ ℝ^{3n + m}` of Algorithm `pADMM`. -/
@[ext]
structure pADMMState (n m : ℕ) where
  /-- Primary discretized primal state `x_t ∈ ℝ^n`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Split auxiliary primal state `w_t ∈ ℝ^n`. -/
  w : EuclideanSpace ℝ (Fin n)
  /-- Equality-constraint multiplier `y_{1,t} ∈ ℝ^m` for `A x = b`. -/
  y₁ : EuclideanSpace ℝ (Fin m)
  /-- Splitting-constraint multiplier `y_{2,t} ∈ ℝ^n` for `w - x = 0`. -/
  y₂ : EuclideanSpace ℝ (Fin n)

/-- One-step update map of Algorithm `pADMM`, sequentially updating `w_{t+1}`, `x_{t+1}`,
`y_{1,t+1} = y_{1,t} - γ σ (A x_{t+1} - b)`, and `y_{2,t+1} = y_{2,t} - γ σ (w_{t+1} - x_{t+1})`. -/
def pADMMStep {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ γ : ℝ) (s : pADMMState n m) : pADMMState n m :=
  let w_next := Optimization.projBox lo hi
    (TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal)) (Real.toNNReal σ⁻¹)
      (s.x + σ⁻¹ • s.y₂))
  let x_next := pADMM_x_update c Q R_x A b σ s.x w_next s.y₁ s.y₂
  { x := x_next
    w := w_next
    y₁ := s.y₁ - (γ * σ) • (A x_next - b)
    y₂ := s.y₂ - (γ * σ) • (w_next - x_next) }

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».pADMMStep`. -/
theorem pADMMStep_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ γ : ℝ) (s : pADMMState n m) :
    pADMMStep c Q R_x d lo hi A b σ γ s =
      let w_next := Optimization.projBox lo hi
        (TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal)) (Real.toNNReal σ⁻¹)
          (s.x + σ⁻¹ • s.y₂))
      let x_next := pADMM_x_update c Q R_x A b σ s.x w_next s.y₁ s.y₂
      { x := x_next
        w := w_next
        y₁ := s.y₁ - (γ * σ) • (A x_next - b)
        y₂ := s.y₂ - (γ * σ) • (w_next - x_next) } := by rfl

/-- Trajectory `(x_t, w_t, y_{1,t}, y_{2,t})` generated by iterating `pADMMStep` from `s₀`. -/
def pADMMIterate {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ γ : ℝ) (s₀ : pADMMState n m) : ℕ → pADMMState n m
  | 0 => s₀
  | t + 1 => pADMMStep c Q R_x d lo hi A b σ γ (pADMMIterate c Q R_x d lo hi A b σ γ s₀ t)

/-- Initial state identity for `Papers.«arxiv-2205.01633».pADMMIterate`. -/
@[simp, grind =] theorem pADMMIterate_zero {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ γ : ℝ) (s₀ : pADMMState n m) :
    pADMMIterate c Q R_x d lo hi A b σ γ s₀ 0 = s₀ := by rfl

/-- One-step recursion identity for `Papers.«arxiv-2205.01633».pADMMIterate`. -/
@[simp, grind =] theorem pADMMIterate_succ {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d lo hi : Fin n → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ γ : ℝ) (s₀ : pADMMState n m) (t : ℕ) :
    pADMMIterate c Q R_x d lo hi A b σ γ s₀ (t + 1) =
      pADMMStep c Q R_x d lo hi A b σ γ (pADMMIterate c Q R_x d lo hi A b σ γ s₀ t) := by rfl

/-- **Full subproblem optimality of `pADMMStep`**: under box feasibility `∀ i, lo i ≤ hi i`,
penalty `0 < σ`, symmetric positive-semidefinite `Q`, and symmetric positive-definite `R_x`, a step
`s' = pADMMStep c Q R_x d lo hi A b σ γ s` simultaneously satisfies:
1. `s'.w` is the unique global minimizer of `w ↦ admmAugLagrangian c Q d K A b σ s.x w s.y₁ s.y₂`;
2. `s'.x` is the unique global minimizer of
   `pADMM_x_subproblem c Q R_x d K A b σ s.x s'.w s.y₁ s.y₂` and solves
   `pADMM_x_operator Q R_x A σ s'.x = pADMM_x_rhs c R_x A b σ s.x s'.w s.y₁ s.y₂`;
3. `s'.y₁ = s.y₁ - (γ * σ) • (A s'.x - b)` and `s'.y₂ = s.y₂ - (γ * σ) • (s'.w - s'.x)`. -/
theorem pADMMStep_optimality {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {Q R_x : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (d lo hi : Fin n → ℝ) (hlohi : ∀ i : Fin n, lo i ≤ hi i)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    (hQ_symm : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, Q v⟫ = ⟪Q u, v⟫)
    (hQ_psd : ∀ u : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪u, Q u⟫)
    (hR_symm : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, R_x v⟫ = ⟪R_x u, v⟫)
    (hR_pd : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪u, R_x u⟫)
    (s : pADMMState n m) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i : Fin n, lo i ≤ w i ∧ w i ≤ hi i}
    let s' := pADMMStep c Q R_x d lo hi A b σ γ s
    (∀ w : EuclideanSpace ℝ (Fin n),
        IsMinOn (fun w' ↦ admmAugLagrangian c Q d K A b σ s.x w' s.y₁ s.y₂) Set.univ w ↔
          w = s'.w) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        IsMinOn (pADMM_x_subproblem c Q R_x d K A b σ s.x s'.w s.y₁ s.y₂) Set.univ x ↔
          x = s'.x) ∧
      pADMM_x_operator Q R_x A σ s'.x = pADMM_x_rhs c R_x A b σ s.x s'.w s.y₁ s.y₂ ∧
      s'.y₁ = s.y₁ - (γ * σ) • (A s'.x - b) ∧
      s'.y₂ = s.y₂ - (γ * σ) • (s'.w - s'.x) := by
  dsimp only
  set K : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i : Fin n, lo i ≤ w i ∧ w i ≤ hi i}
  set s' := pADMMStep c Q R_x d lo hi A b σ γ s
  have hτ_eq : Real.toNNReal σ⁻¹ = ⟨σ⁻¹, inv_nonneg.2 hσ.le⟩ := by
    ext; exact Real.coe_toNNReal σ⁻¹ (inv_nonneg.2 hσ.le)
  obtain ⟨hw_min, hw_proj⟩ :=
    pADMM_w_subproblem_eq_proj_proximalMap c Q d lo hi hlohi A b hσ s.x s.y₁ s.y₂
  have hs'w : s'.w = Optimization.projBox lo hi
      (TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal))
        ⟨σ⁻¹, inv_nonneg.2 hσ.le⟩ (s.x + σ⁻¹ • s.y₂)) := by
    rw [show s' = pADMMStep c Q R_x d lo hi A b σ γ s from rfl, pADMMStep_def, hτ_eq]
  have hs'w_mem : s'.w ∈ K := by
    rw [hs'w, hw_proj]
    exact fun i ↦ ⟨le_max_left _ _, max_le (hlohi i) (min_le_left _ _)⟩
  obtain ⟨hx_min, hx_norm⟩ := pADMM_x_subproblem_eq_update c d A b hQ_symm hQ_psd hR_symm hR_pd
    hσ.le s.x hs'w_mem s.y₁ s.y₂
  have hs'x : s'.x = pADMM_x_update c Q R_x A b σ s.x s'.w s.y₁ s.y₂ := by
    rw [show s' = pADMMStep c Q R_x d lo hi A b σ γ s from rfl, pADMMStep_def]
  have hs'y1 : s'.y₁ = s.y₁ - (γ * σ) • (A s'.x - b) := by
    rw [show s' = pADMMStep c Q R_x d lo hi A b σ γ s from rfl, pADMMStep_def]
  have hs'y2 : s'.y₂ = s.y₂ - (γ * σ) • (s'.w - s'.x) := by
    rw [show s' = pADMMStep c Q R_x d lo hi A b σ γ s from rfl, pADMMStep_def]
  refine ⟨fun w ↦ ?_, fun x ↦ ?_, (hx_norm s'.x).2 hs'x, hs'y1, hs'y2⟩
  · rw [hs'w, hw_proj]; exact hw_min w
  · rw [hs'x]; exact hx_min x

/-- **Subproblem optimality of `pADMMStep` with memory-reduced proximal metric `R_x = σ_hat I_n -
Off(Q)`**: whenever `Q` is symmetric positive semidefinite, `‖offDiagOp Q‖ < σ_hat`, `0 < σ`, and
`∀ i, lo i ≤ hi i`, the metric `pADMMProxMetric σ_hat Q` is strictly positive definite and one step
of `pADMMStep` simultaneously solves the `w`-subproblem, the `x`-subproblem (and its normal
equations), and both dual multiplier updates. -/
theorem pADMMStep_optimality_pADMMProxMetric {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {σ_hat : ℝ} (hσ_hat : ‖offDiagOp Q‖ < σ_hat)
    (d lo hi : Fin n → ℝ) (hlohi : ∀ i : Fin n, lo i ≤ hi i)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ) (γ : ℝ)
    (hQ_symm : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, Q v⟫ = ⟪Q u, v⟫)
    (hQ_psd : ∀ u : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪u, Q u⟫)
    (s : pADMMState n m) :
    let R_x := pADMMProxMetric σ_hat Q
    let K : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i : Fin n, lo i ≤ w i ∧ w i ≤ hi i}
    let s' := pADMMStep c Q R_x d lo hi A b σ γ s
    (∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪u, R_x u⟫) ∧
      (∀ w : EuclideanSpace ℝ (Fin n),
        IsMinOn (fun w' ↦ admmAugLagrangian c Q d K A b σ s.x w' s.y₁ s.y₂) Set.univ w ↔
          w = s'.w) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        IsMinOn (pADMM_x_subproblem c Q R_x d K A b σ s.x s'.w s.y₁ s.y₂) Set.univ x ↔
          x = s'.x) ∧
      pADMM_x_operator Q R_x A σ s'.x = pADMM_x_rhs c R_x A b σ s.x s'.w s.y₁ s.y₂ ∧
      s'.y₁ = s.y₁ - (γ * σ) • (A s'.x - b) ∧
      s'.y₂ = s.y₂ - (γ * σ) • (s'.w - s'.x) := by
  dsimp only
  refine ⟨fun _ hu ↦ pADMMProxMetric_posDef_of_norm_lt hσ_hat hu, ?_⟩
  exact pADMMStep_optimality c d lo hi hlohi A b hσ γ hQ_symm hQ_psd
    (pADMMProxMetric_symm σ_hat hQ_symm)
    (fun _ hu ↦ pADMMProxMetric_posDef_of_norm_lt hσ_hat hu) s

/-- **Non-degenerate joint-hypothesis witness for `pADMMStep_optimality_pADMMProxMetric`**:
on `EuclideanSpace ℝ (Fin 2)` (`n = 2`, `m = 1`), the non-diagonal symmetric positive-definite
operator `Q = [[2, 1], [1, 2]]` (`offDiagOp Q ≠ 0`, `‖offDiagOp Q‖ ≤ 1`), proximal parameter
`σ_hat = 2`, penalty `σ = 1`, step-size `γ = 1.618 ∈ (0, (1 + √5) / 2)`, non-degenerate box
`lo i = -2 < 1.5 = hi i`, nonzero constraint operator `A ≠ 0`, and zero initial state jointly
satisfy every hypothesis and optimality conclusion of `pADMMStep_optimality_pADMMProxMetric`. -/
theorem exists_nontrivial_pADMM_witness :
    ∃ (c : EuclideanSpace ℝ (Fin 2))
      (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (σ_hat : ℝ) (d lo hi : Fin 2 → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1)) (σ γ : ℝ) (s : pADMMState 2 1),
      σ = 1 ∧
      γ = 1.618 ∧
      0 < σ ∧
      γ ∈ Set.Ioo (0 : ℝ) ((1 + Real.sqrt 5) / 2) ∧
      (∀ i : Fin 2, lo i < hi i) ∧
      A ≠ 0 ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, Q v⟫ = ⟪Q u, v⟫) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪u, Q u⟫) ∧
      offDiagOp Q ≠ 0 ∧
      ‖offDiagOp Q‖ < σ_hat ∧
      let R_x := pADMMProxMetric σ_hat Q
      let K : Set (EuclideanSpace ℝ (Fin 2)) := {w | ∀ i : Fin 2, lo i ≤ w i ∧ w i ≤ hi i}
      let s' := pADMMStep c Q R_x d lo hi A b σ γ s
      (∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → 0 < ⟪u, R_x u⟫) ∧
        (∀ w : EuclideanSpace ℝ (Fin 2),
          IsMinOn (fun w' ↦ admmAugLagrangian c Q d K A b σ s.x w' s.y₁ s.y₂) Set.univ w ↔
            w = s'.w) ∧
        (∀ x : EuclideanSpace ℝ (Fin 2),
          IsMinOn (pADMM_x_subproblem c Q R_x d K A b σ s.x s'.w s.y₁ s.y₂) Set.univ x ↔
            x = s'.x) ∧
        pADMM_x_operator Q R_x A σ s'.x = pADMM_x_rhs c R_x A b σ s.x s'.w s.y₁ s.y₂ ∧
        s'.y₁ = s.y₁ - (γ * σ) • (A s'.x - b) ∧
        s'.y₂ = s.y₂ - (γ * σ) • (s'.w - s'.x) := by
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1]
        map_add' := fun x y ↦ by
          ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
        map_smul' := fun r x ↦ by
          ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring }
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0 + x 1
        map_add' := fun x y ↦ by ext i; simp; ring
        map_smul' := fun r x ↦ by ext i; simp; ring }
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let d : Fin 2 → ℝ := fun _ ↦ 1
  let lo : Fin 2 → ℝ := fun _ ↦ -2
  let hi : Fin 2 → ℝ := fun _ ↦ 1.5
  let s : pADMMState 2 1 := { x := 0, w := 0, y₁ := 0, y₂ := 0 }
  have hQ0 : ∀ x : EuclideanSpace ℝ (Fin 2), Q x 0 = 2 * x 0 + x 1 := fun _ ↦ rfl
  have hQ1 : ∀ x : EuclideanSpace ℝ (Fin 2), Q x 1 = x 0 + 2 * x 1 := fun _ ↦ rfl
  have hQ_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, Q v⟫ = ⟪Q u, v⟫ := by
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hQ0, hQ1]
    ring
  have hQ_psd : ∀ u : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪u, Q u⟫ := by
    intro u
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hQ0, hQ1]
    nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0), sq_nonneg (u 1)]
  have hoff0 : ∀ x : EuclideanSpace ℝ (Fin 2), offDiagOp Q x 0 = x 1 := by
    intro x
    simp [offDiagOp_apply, PiLp.sub_apply, Optimization.diagCLM_apply, hQ0, EuclideanSpace.single]
  have hoff1 : ∀ x : EuclideanSpace ℝ (Fin 2), offDiagOp Q x 1 = x 0 := by
    intro x
    simp [offDiagOp_apply, PiLp.sub_apply, Optimization.diagCLM_apply, hQ1, EuclideanSpace.single]
  have hoff_ne : offDiagOp Q ≠ 0 := by
    intro h0
    have hval := congrArg (fun T ↦ T (EuclideanSpace.single 0 (1 : ℝ)) 1) h0
    rw [hoff1] at hval
    simp [EuclideanSpace.single] at hval
  have hoff_norm : ‖offDiagOp Q‖ < (2 : ℝ) := by
    have hle : ‖offDiagOp Q‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hoff0, hoff1]
      linarith
    linarith
  have hA_ne : A ≠ 0 := by
    intro h0
    have hval := congrArg (fun T ↦ T (EuclideanSpace.single 0 (1 : ℝ)) 0) h0
    simp [A, EuclideanSpace.single] at hval
  have hγ_mem : (1.618 : ℝ) ∈ Set.Ioo (0 : ℝ) ((1 + Real.sqrt 5) / 2) := by
    refine ⟨by norm_num, ?_⟩
    have hsq : (2.236 : ℝ) < Real.sqrt 5 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hlohi_lt : ∀ i : Fin 2, lo i < hi i := fun _ ↦ by norm_num [lo, hi]
  refine ⟨c, Q, 2, d, lo, hi, A, b, 1, 1.618, s,
    rfl, rfl, zero_lt_one, hγ_mem, hlohi_lt, hA_ne, hQ_symm, hQ_psd, hoff_ne, hoff_norm, ?_⟩
  exact pADMMStep_optimality_pADMMProxMetric c hoff_norm d lo hi
    (fun i ↦ (hlohi_lt i).le) A b zero_lt_one 1.618 hQ_symm hQ_psd s

end ProximalADMMIteration

end Papers.arxiv_2205_01633
