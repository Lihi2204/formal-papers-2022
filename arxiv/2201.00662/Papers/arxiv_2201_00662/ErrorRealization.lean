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

public import Papers.arxiv_2201_00662.Preliminaries

import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Data.Matrix.Block

/-!
# Error Realization Partition, Coupled Sylvester Equations, and Cost Expansions

This module formalizes the block state-space realization `(A_e, B_e, C_e)` of the error system
`G - G_r` over `[0, τ]`:

1. **Exponential and Gramian partitions**:
   `exp (τ A_e) = diag(exp (τ A), exp (τ A_r))`,
   `P_{e,τ} = [[P_τ, X_τ], [X_τᵀ, P_{r,τ}]]`, and
   `Q_{e,τ} = [[Q_τ, Y_τ], [Y_τᵀ, Q_{r,τ}]]`.
2. **Coupled time-limited Lyapunov and Sylvester equations**: the global error differential
   Lyapunov equations and all six block Lyapunov and Sylvester equations governing
   `P_τ, X_τ, P_{r,τ}, Q_τ, Y_τ, Q_{r,τ}`.
3. **Trace expansions of the objective function**:
   `J = Tr(C P_τ Cᵀ - 2 C X_τ C_rᵀ + C_r P_{r,τ} C_rᵀ)` and
   `J = Tr(Bᵀ Q_τ B + 2 Bᵀ Y_τ B_r + B_rᵀ Q_{r,τ} B_r)`,
   and equivalence between `IsH2TauOptimal` and minimization of `costJ`.

## Main declarations

- `Papers.arxiv_2201_00662.impulseResponse_errorRealization`,
  `Papers.arxiv_2201_00662.exp_smul_errorRealization_A`.
- `Papers.arxiv_2201_00662.controllabilityGramianTau_errorRealization`,
  `Papers.arxiv_2201_00662.observabilityGramianTau_errorRealization`.
- `Papers.arxiv_2201_00662.error_controllability_lyapunov`,
  `Papers.arxiv_2201_00662.error_observability_lyapunov`,
  `Papers.arxiv_2201_00662.full_controllability_lyapunov`,
  `Papers.arxiv_2201_00662.cross_controllability_sylvester`,
  `Papers.arxiv_2201_00662.reduced_controllability_lyapunov`,
  `Papers.arxiv_2201_00662.full_observability_lyapunov`,
  `Papers.arxiv_2201_00662.cross_observability_sylvester`,
  `Papers.arxiv_2201_00662.reduced_observability_lyapunov`.
- `Papers.arxiv_2201_00662.costJ_eq_trace_controllability`,
  `Papers.arxiv_2201_00662.costJ_eq_trace_observability`,
  `Papers.arxiv_2201_00662.h2TauNorm_sq_errorRealization`,
  `Papers.arxiv_2201_00662.isH2TauOptimal_iff_forall_costJ_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2201_00662

/-! ### 1. Block Matrix Multiplication, Trace, and Integral Helpers -/

section BlockHelpers

private lemma fromBlocks_mul_colBlock {n r m : Type*} [Fintype n] [Fintype r]
    (A₁ : Matrix n n ℝ) (A₂ : Matrix r r ℝ) (B₁ : Matrix n m ℝ) (B₂ : Matrix r m ℝ) :
    Matrix.fromBlocks A₁ 0 0 A₂ * colBlock B₁ B₂ = colBlock (A₁ * B₁) (A₂ * B₂) := by
  ext (i | i) j
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma rowBlock_mul_fromBlocks {p n r : Type*} [Fintype n] [Fintype r]
    (C₁ : Matrix p n ℝ) (C₂ : Matrix p r ℝ) (A₁ : Matrix n n ℝ) (A₂ : Matrix r r ℝ) :
    rowBlock C₁ C₂ * Matrix.fromBlocks A₁ 0 0 A₂ = rowBlock (C₁ * A₁) (C₂ * A₂) := by
  ext i (j | j)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma colBlock_mul_transpose_colBlock {n r m : Type*} [Fintype m]
    (B₁ B₁' : Matrix n m ℝ) (B₂ B₂' : Matrix r m ℝ) :
    colBlock B₁ B₂ * (colBlock B₁' B₂')ᵀ =
      Matrix.fromBlocks (B₁ * B₁'ᵀ) (B₁ * B₂'ᵀ) (B₂ * B₁'ᵀ) (B₂ * B₂'ᵀ) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma transpose_rowBlock_mul_rowBlock {p n r : Type*} [Fintype p]
    (C₁ C₁' : Matrix p n ℝ) (C₂ C₂' : Matrix p r ℝ) :
    (rowBlock C₁ C₂)ᵀ * rowBlock C₁' C₂' =
      Matrix.fromBlocks (C₁ᵀ * C₁') (C₁ᵀ * C₂') (C₂ᵀ * C₁') (C₂ᵀ * C₂') := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma rowBlock_mul_colBlock {p n r m : Type*} [Fintype n] [Fintype r]
    (C₁ : Matrix p n ℝ) (C₂ : Matrix p r ℝ) (B₁ : Matrix n m ℝ) (B₂ : Matrix r m ℝ) :
    rowBlock C₁ C₂ * colBlock B₁ B₂ = C₁ * B₁ + C₂ * B₂ := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma transpose_fromBlocks_diag {n r : Type*}
    (A : Matrix n n ℝ) (D : Matrix r r ℝ) :
    (Matrix.fromBlocks A (0 : Matrix n r ℝ) (0 : Matrix r n ℝ) D)ᵀ =
      Matrix.fromBlocks Aᵀ (0 : Matrix n r ℝ) (0 : Matrix r n ℝ) Dᵀ := by
  ext (i | i) (j | j) <;> rfl

private def entryMatCLM (a b : Type*) [Fintype a] [Fintype b] (i : a) (j : b) :
    Matrix a b ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_exp_mul_exp {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (M₁ : Matrix n n ℝ) (K : Matrix n r ℝ) (M₂ : Matrix r r ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M₁) * K * NormedSpace.exp (t • M₂) :=
  ((continuous_exp_smul M₁).matrix_mul continuous_const).matrix_mul (continuous_exp_smul M₂)

private lemma exp_transpose_smul {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (A : Matrix n n ℝ) :
    NormedSpace.exp (t • Aᵀ) = (NormedSpace.exp (t • A))ᵀ := by
  rw [← Matrix.transpose_smul, Matrix.exp_transpose]

private lemma transpose_rowBlock {p n r R : Type*} (C₁ : Matrix p n R) (C₂ : Matrix p r R) :
    (rowBlock C₁ C₂)ᵀ = colBlock C₁ᵀ C₂ᵀ := by
  ext (i | i) j <;> rfl

private lemma transpose_colBlock {n r m R : Type*} (B₁ : Matrix n m R) (B₂ : Matrix r m R) :
    (colBlock B₁ B₂)ᵀ = rowBlock B₁ᵀ B₂ᵀ := by
  ext i (j | j) <;> rfl

private lemma rowBlock_mul_fromBlocks_gen {p n r : Type*} [Fintype n] [Fintype r]
    (C₁ : Matrix p n ℝ) (C₂ : Matrix p r ℝ)
    (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n r ℝ) (P₂₁ : Matrix r n ℝ) (P₂₂ : Matrix r r ℝ) :
    rowBlock C₁ C₂ * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ =
      rowBlock (C₁ * P₁₁ + C₂ * P₂₁) (C₁ * P₁₂ + C₂ * P₂₂) := by
  ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma fromBlocks_mul_colBlock_gen {n r m : Type*} [Fintype n] [Fintype r]
    (Q₁₁ : Matrix n n ℝ) (Q₁₂ : Matrix n r ℝ) (Q₂₁ : Matrix r n ℝ) (Q₂₂ : Matrix r r ℝ)
    (B₁ : Matrix n m ℝ) (B₂ : Matrix r m ℝ) :
    Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * colBlock B₁ B₂ =
      colBlock (Q₁₁ * B₁ + Q₁₂ * B₂) (Q₂₁ * B₁ + Q₂₂ * B₂) := by
  ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma rowBlock_mul_fromBlocks_mul_transpose {p n r : Type*} [Fintype n] [Fintype r]
    (C₁ : Matrix p n ℝ) (C₂ : Matrix p r ℝ)
    (P₁₁ : Matrix n n ℝ) (P₁₂ : Matrix n r ℝ) (P₂₁ : Matrix r n ℝ) (P₂₂ : Matrix r r ℝ) :
    rowBlock C₁ C₂ * Matrix.fromBlocks P₁₁ P₁₂ P₂₁ P₂₂ * (rowBlock C₁ C₂)ᵀ =
      C₁ * P₁₁ * C₁ᵀ + C₂ * P₂₁ * C₁ᵀ + (C₁ * P₁₂ * C₂ᵀ + C₂ * P₂₂ * C₂ᵀ) := by
  rw [rowBlock_mul_fromBlocks_gen, transpose_rowBlock, rowBlock_mul_colBlock,
    Matrix.add_mul, Matrix.add_mul]

private lemma transpose_colBlock_mul_fromBlocks_mul_colBlock {n r m : Type*}
    [Fintype n] [Fintype r]
    (B₁ : Matrix n m ℝ) (B₂ : Matrix r m ℝ)
    (Q₁₁ : Matrix n n ℝ) (Q₁₂ : Matrix n r ℝ) (Q₂₁ : Matrix r n ℝ) (Q₂₂ : Matrix r r ℝ) :
    (colBlock B₁ B₂)ᵀ * Matrix.fromBlocks Q₁₁ Q₁₂ Q₂₁ Q₂₂ * colBlock B₁ B₂ =
      B₁ᵀ * Q₁₁ * B₁ + B₁ᵀ * Q₁₂ * B₂ + (B₂ᵀ * Q₂₁ * B₁ + B₂ᵀ * Q₂₂ * B₂) := by
  rw [Matrix.mul_assoc, fromBlocks_mul_colBlock_gen, transpose_colBlock, rowBlock_mul_colBlock,
    Matrix.mul_add, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

end BlockHelpers

/-! ### 2. Error Impulse Response, Exponential Partition, and Gramian Partitions -/

section Partitions

/-- Block partition of the error state transition matrix:
`exp (τ A_e) = diag(exp (τ A), exp (τ A_r))`. -/
theorem exp_smul_errorRealization_A {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    NormedSpace.exp (τ • (full.errorRealization red).A) =
      Matrix.fromBlocks (NormedSpace.exp (τ • full.A)) 0 0 (NormedSpace.exp (τ • red.A)) := by
  rw [LtiRealization.errorRealization_A]
  have hsmul : τ • Matrix.fromBlocks full.A (0 : Matrix n r ℝ) (0 : Matrix r n ℝ) red.A =
      Matrix.fromBlocks (τ • full.A) 0 0 (τ • red.A) := by
    rw [Matrix.fromBlocks_smul, smul_zero, smul_zero]
  rw [hsmul, Matrix.exp_fromBlocks_diagonal]

/-- The impulse response of `full.errorRealization red` equals `h(t) - h_r(t)`. -/
theorem impulseResponse_errorRealization {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (t : ℝ) :
    impulseResponse (full.errorRealization red) t =
      impulseResponse full t - impulseResponse red t := by
  rw [impulseResponse_def, impulseResponse_def, impulseResponse_def,
    exp_smul_errorRealization_A, LtiRealization.errorRealization_B,
    LtiRealization.errorRealization_C, rowBlock_mul_fromBlocks, rowBlock_mul_colBlock]
  simp only [Matrix.neg_mul, ← sub_eq_add_neg]

private lemma error_controllability_integrand_eq {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (t : ℝ) :
    NormedSpace.exp (t • (full.errorRealization red).A) *
        ((full.errorRealization red).B * (full.errorRealization red).Bᵀ) *
        NormedSpace.exp (t • (full.errorRealization red).Aᵀ) =
      Matrix.fromBlocks
        (NormedSpace.exp (t • full.A) * (full.B * full.Bᵀ) * NormedSpace.exp (t • full.Aᵀ))
        (NormedSpace.exp (t • full.A) * (full.B * red.Bᵀ) * NormedSpace.exp (t • red.Aᵀ))
        (NormedSpace.exp (t • red.A) * (red.B * full.Bᵀ) * NormedSpace.exp (t • full.Aᵀ))
        (NormedSpace.exp (t • red.A) * (red.B * red.Bᵀ) * NormedSpace.exp (t • red.Aᵀ)) := by
  rw [exp_smul_errorRealization_A, exp_transpose_smul, exp_smul_errorRealization_A,
    transpose_fromBlocks_diag, ← exp_transpose_smul, ← exp_transpose_smul,
    LtiRealization.errorRealization_B, colBlock_mul_transpose_colBlock]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma error_observability_integrand_eq {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (t : ℝ) :
    NormedSpace.exp (t • (full.errorRealization red).Aᵀ) *
        ((full.errorRealization red).Cᵀ * (full.errorRealization red).C) *
        NormedSpace.exp (t • (full.errorRealization red).A) =
      Matrix.fromBlocks
        (NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * full.C) * NormedSpace.exp (t • full.A))
        (-(NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * red.C) * NormedSpace.exp (t • red.A)))
        (-(NormedSpace.exp (t • red.Aᵀ) * (red.Cᵀ * full.C) * NormedSpace.exp (t • full.A)))
        (NormedSpace.exp (t • red.Aᵀ) * (red.Cᵀ * red.C) * NormedSpace.exp (t • red.A)) := by
  nth_rw 1 [exp_transpose_smul]
  rw [exp_smul_errorRealization_A, transpose_fromBlocks_diag,
    ← exp_transpose_smul, ← exp_transpose_smul, LtiRealization.errorRealization_C,
    transpose_rowBlock_mul_rowBlock]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, neg_zero, neg_neg]

private lemma crossControllabilityGramianTau_apply {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) (i : n) (j : r) :
    crossControllabilityGramianTau full red τ i j =
      ∫ t in (0 : ℝ)..τ,
        (NormedSpace.exp (t • full.A) * (full.B * red.Bᵀ) * NormedSpace.exp (t • red.Aᵀ)) i j := by
  let _ : ENormedAddMonoid (Matrix n r ℝ) := NormedAddGroup.toENormedAddMonoid
  have hint : IntervalIntegrable
      (fun t ↦ NormedSpace.exp (t • full.A) * (full.B * red.Bᵀ) * NormedSpace.exp (t • red.Aᵀ))
      volume 0 τ :=
    (continuous_exp_mul_exp full.A (full.B * red.Bᵀ) red.Aᵀ).intervalIntegrable 0 τ
  rw [crossControllabilityGramianTau_def]
  exact ((entryMatCLM n r i j).intervalIntegral_comp_comm hint).symm

private lemma crossObservabilityGramianTau_apply {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) (i : n) (j : r) :
    crossObservabilityGramianTau full red τ i j =
      -∫ t in (0 : ℝ)..τ,
        (NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * red.C) * NormedSpace.exp (t • red.A)) i j := by
  let _ : ENormedAddMonoid (Matrix n r ℝ) := NormedAddGroup.toENormedAddMonoid
  have hint : IntervalIntegrable
      (fun t ↦ NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * red.C) * NormedSpace.exp (t • red.A))
      volume 0 τ :=
    (continuous_exp_mul_exp full.Aᵀ (full.Cᵀ * red.C) red.A).intervalIntegrable 0 τ
  rw [crossObservabilityGramianTau_def, Matrix.neg_apply]
  exact congrArg Neg.neg ((entryMatCLM n r i j).intervalIntegral_comp_comm hint).symm

/-- Block partition of the error time-limited controllability Gramian:
`P_{e,τ} = [[P_τ, X_τ], [X_τᵀ, P_{r,τ}]]`. -/
theorem controllabilityGramianTau_errorRealization {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    controllabilityGramianTau (full.errorRealization red) τ =
      Matrix.fromBlocks (controllabilityGramianTau full τ)
        (crossControllabilityGramianTau full red τ)
        (crossControllabilityGramianTau full red τ)ᵀ
        (controllabilityGramianTau red τ) := by
  ext (i | i) (j | j)
  · rw [controllabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₁₁, controllabilityGramianTau_def,
      Matrix.continuousControllabilityGramian_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_controllability_integrand_eq, Matrix.fromBlocks_apply₁₁]
  · rw [controllabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₁₂, crossControllabilityGramianTau_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_controllability_integrand_eq, Matrix.fromBlocks_apply₁₂]
  · rw [controllabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, crossControllabilityGramianTau_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_controllability_integrand_eq, Matrix.fromBlocks_apply₂₁]
    have htr : (NormedSpace.exp (t • full.A) * (full.B * red.Bᵀ) *
        NormedSpace.exp (t • red.Aᵀ))ᵀ =
        NormedSpace.exp (t • red.A) * (red.B * full.Bᵀ) * NormedSpace.exp (t • full.Aᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
        ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
    rw [← htr, Matrix.transpose_apply]
  · rw [controllabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₂₂, controllabilityGramianTau_def,
      Matrix.continuousControllabilityGramian_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_controllability_integrand_eq, Matrix.fromBlocks_apply₂₂]

/-- Block partition of the error time-limited observability Gramian:
`Q_{e,τ} = [[Q_τ, Y_τ], [Y_τᵀ, Q_{r,τ}]]`. -/
theorem observabilityGramianTau_errorRealization {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    observabilityGramianTau (full.errorRealization red) τ =
      Matrix.fromBlocks (observabilityGramianTau full τ)
        (crossObservabilityGramianTau full red τ)
        (crossObservabilityGramianTau full red τ)ᵀ
        (observabilityGramianTau red τ) := by
  ext (i | i) (j | j)
  · rw [observabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₁₁, observabilityGramianTau_def,
      Matrix.continuousControllabilityGramian_apply]
    simp only [Matrix.transpose_transpose]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_observability_integrand_eq, Matrix.fromBlocks_apply₁₁]
  · rw [observabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₁₂, crossObservabilityGramianTau_apply,
      ← intervalIntegral.integral_neg]
    simp only [Matrix.transpose_transpose]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_observability_integrand_eq, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
  · rw [observabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, crossObservabilityGramianTau_apply,
      ← intervalIntegral.integral_neg]
    simp only [Matrix.transpose_transpose]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_observability_integrand_eq, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    have htr : (NormedSpace.exp (t • full.Aᵀ) * (full.Cᵀ * red.C) *
        NormedSpace.exp (t • red.A))ᵀ =
        NormedSpace.exp (t • red.Aᵀ) * (red.Cᵀ * full.C) * NormedSpace.exp (t • full.A) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
        ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
    rw [← htr, Matrix.transpose_apply]
  · rw [observabilityGramianTau_def, Matrix.continuousControllabilityGramian_apply,
      Matrix.fromBlocks_apply₂₂, observabilityGramianTau_def,
      Matrix.continuousControllabilityGramian_apply]
    simp only [Matrix.transpose_transpose]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [error_observability_integrand_eq, Matrix.fromBlocks_apply₂₂]

end Partitions

/-! ### 3. Coupled Time-Limited Lyapunov and Sylvester Equations -/

section CoupledEquations

/-- Error differential controllability Lyapunov equation:
`A_e P_{e,τ} + P_{e,τ} A_eᵀ + B_e B_eᵀ - exp (τ A_e) B_e B_eᵀ exp (τ A_eᵀ) = 0`. -/
theorem error_controllability_lyapunov {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    (full.errorRealization red).A * controllabilityGramianTau (full.errorRealization red) τ +
      controllabilityGramianTau (full.errorRealization red) τ * (full.errorRealization red).Aᵀ +
      (full.errorRealization red).B * (full.errorRealization red).Bᵀ -
      NormedSpace.exp (τ • (full.errorRealization red).A) *
        ((full.errorRealization red).B * (full.errorRealization red).Bᵀ) *
        NormedSpace.exp (τ • (full.errorRealization red).Aᵀ) = 0 :=
  lyapunov_eq_controllabilityGramianTau (full.errorRealization red) τ

/-- Error differential observability Lyapunov equation:
`A_eᵀ Q_{e,τ} + Q_{e,τ} A_e + C_eᵀ C_e - exp (τ A_eᵀ) C_eᵀ C_e exp (τ A_e) = 0`. -/
theorem error_observability_lyapunov {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    (full.errorRealization red).Aᵀ * observabilityGramianTau (full.errorRealization red) τ +
      observabilityGramianTau (full.errorRealization red) τ * (full.errorRealization red).A +
      (full.errorRealization red).Cᵀ * (full.errorRealization red).C -
      NormedSpace.exp (τ • (full.errorRealization red).Aᵀ) *
        ((full.errorRealization red).Cᵀ * (full.errorRealization red).C) *
        NormedSpace.exp (τ • (full.errorRealization red).A) = 0 :=
  lyapunov_eq_observabilityGramianTau (full.errorRealization red) τ

/-- Full-order controllability Lyapunov equation `(7a)`. -/
theorem full_controllability_lyapunov {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ) :
    full.A * controllabilityGramianTau full τ + controllabilityGramianTau full τ * full.Aᵀ +
      full.B * full.Bᵀ -
      NormedSpace.exp (τ • full.A) * (full.B * full.Bᵀ) * NormedSpace.exp (τ • full.Aᵀ) = 0 :=
  lyapunov_eq_controllabilityGramianTau full τ

/-- Reduced-order controllability Lyapunov equation `(7c)`. -/
theorem reduced_controllability_lyapunov {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype m]
    (red : LtiRealization r m p) (τ : ℝ) :
    red.A * controllabilityGramianTau red τ + controllabilityGramianTau red τ * red.Aᵀ +
      red.B * red.Bᵀ -
      NormedSpace.exp (τ • red.A) * (red.B * red.Bᵀ) * NormedSpace.exp (τ • red.Aᵀ) = 0 :=
  lyapunov_eq_controllabilityGramianTau red τ

/-- Full-order observability Lyapunov equation `(7d)`. -/
theorem full_observability_lyapunov {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (full : LtiRealization n m p) (τ : ℝ) :
    full.Aᵀ * observabilityGramianTau full τ + observabilityGramianTau full τ * full.A +
      full.Cᵀ * full.C -
      NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * full.C) * NormedSpace.exp (τ • full.A) = 0 :=
  lyapunov_eq_observabilityGramianTau full τ

/-- Reduced-order observability Lyapunov equation `(7f)`. -/
theorem reduced_observability_lyapunov {r m p : Type*} [Fintype r] [DecidableEq r] [Fintype p]
    (red : LtiRealization r m p) (τ : ℝ) :
    red.Aᵀ * observabilityGramianTau red τ + observabilityGramianTau red τ * red.A +
      red.Cᵀ * red.C -
      NormedSpace.exp (τ • red.Aᵀ) * (red.Cᵀ * red.C) * NormedSpace.exp (τ • red.A) = 0 :=
  lyapunov_eq_observabilityGramianTau red τ

/-- Time-limited controllability Sylvester equation `(7b)`:
`A X_τ + X_τ A_rᵀ + B B_rᵀ - exp (τ A) B B_rᵀ exp (τ A_rᵀ) = 0`. -/
theorem cross_controllability_sylvester {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    full.A * crossControllabilityGramianTau full red τ +
      crossControllabilityGramianTau full red τ * red.Aᵀ + full.B * red.Bᵀ -
      NormedSpace.exp (τ • full.A) * (full.B * red.Bᵀ) * NormedSpace.exp (τ • red.Aᵀ) = 0 := by
  have h := error_controllability_lyapunov full red τ
  rw [controllabilityGramianTau_errorRealization, exp_transpose_smul, exp_smul_errorRealization_A,
    LtiRealization.errorRealization_A, transpose_fromBlocks_diag, transpose_fromBlocks_diag,
    ← exp_transpose_smul, ← exp_transpose_smul, LtiRealization.errorRealization_B,
    colBlock_mul_transpose_colBlock] at h
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at h
  ext i j
  have h12 := congrArg (fun M : Matrix (n ⊕ r) (n ⊕ r) ℝ ↦ M (Sum.inl i) (Sum.inr j)) h
  simpa using h12

/-- Time-limited observability Sylvester equation `(7e)`:
`Aᵀ Y_τ + Y_τ A_r - Cᵀ C_r + exp (τ Aᵀ) Cᵀ C_r exp (τ A_r) = 0`. -/
theorem cross_observability_sylvester {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ) :
    full.Aᵀ * crossObservabilityGramianTau full red τ +
      crossObservabilityGramianTau full red τ * red.A - full.Cᵀ * red.C +
      NormedSpace.exp (τ • full.Aᵀ) * (full.Cᵀ * red.C) * NormedSpace.exp (τ • red.A) = 0 := by
  have h := error_observability_lyapunov full red τ
  rw [observabilityGramianTau_errorRealization, exp_transpose_smul, exp_smul_errorRealization_A,
    LtiRealization.errorRealization_A, transpose_fromBlocks_diag, transpose_fromBlocks_diag,
    ← exp_transpose_smul, ← exp_transpose_smul, LtiRealization.errorRealization_C,
    transpose_rowBlock_mul_rowBlock] at h
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, neg_neg] at h
  ext i j
  have h12 := congrArg (fun M : Matrix (n ⊕ r) (n ⊕ r) ℝ ↦ M (Sum.inl i) (Sum.inr j)) h
  simpa [sub_eq_add_neg, add_assoc] using h12

end CoupledEquations

/-! ### 4. Trace Expansions of the Error Cost Function -/

section CostExpansions

/-- Controllability Gramian expansion of the finite-horizon error cost `J`:
`J(A_r, B_r, C_r) = Tr(C P_τ Cᵀ - 2 C X_τ C_rᵀ + C_r P_{r,τ} C_rᵀ)`. -/
theorem costJ_eq_trace_controllability {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) :
    costJ full τ Ar Br Cr =
      (full.C * controllabilityGramianTau full τ * full.Cᵀ -
        (2 : ℝ) • (full.C * crossControllabilityGramianTau full ⟨Ar, Br, Cr⟩ τ * Crᵀ) +
        Cr * controllabilityGramianTau ⟨Ar, Br, Cr⟩ τ * Crᵀ).trace := by
  let red : LtiRealization r m p := ⟨Ar, Br, Cr⟩
  rw [costJ_def, h2TauNormSq_eq_trace_controllability,
    controllabilityGramianTau_errorRealization]
  change (rowBlock full.C (-Cr) *
      Matrix.fromBlocks (controllabilityGramianTau full τ)
        (crossControllabilityGramianTau full red τ)
        (crossControllabilityGramianTau full red τ)ᵀ
        (controllabilityGramianTau red τ) *
      (rowBlock full.C (-Cr))ᵀ).trace = _
  rw [rowBlock_mul_fromBlocks_mul_transpose]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, Matrix.trace_neg, neg_neg]
  have hsymm : (Cr * (crossControllabilityGramianTau full red τ)ᵀ * full.Cᵀ).trace =
      (full.C * crossControllabilityGramianTau full red τ * Crᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hsymm]
  ring

/-- Observability Gramian expansion of the finite-horizon error cost `J`:
`J(A_r, B_r, C_r) = Tr(Bᵀ Q_τ B + 2 Bᵀ Y_τ B_r + B_rᵀ Q_{r,τ} B_r)`. -/
theorem costJ_eq_trace_observability {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (τ : ℝ)
    (Ar : Matrix r r ℝ) (Br : Matrix r m ℝ) (Cr : Matrix p r ℝ) :
    costJ full τ Ar Br Cr =
      (full.Bᵀ * observabilityGramianTau full τ * full.B +
        (2 : ℝ) • (full.Bᵀ * crossObservabilityGramianTau full ⟨Ar, Br, Cr⟩ τ * Br) +
        Brᵀ * observabilityGramianTau ⟨Ar, Br, Cr⟩ τ * Br).trace := by
  let red : LtiRealization r m p := ⟨Ar, Br, Cr⟩
  rw [costJ_def, h2TauNormSq_eq_trace_observability,
    observabilityGramianTau_errorRealization]
  change ((colBlock full.B Br)ᵀ *
      Matrix.fromBlocks (observabilityGramianTau full τ)
        (crossObservabilityGramianTau full red τ)
        (crossObservabilityGramianTau full red τ)ᵀ
        (observabilityGramianTau red τ) *
      colBlock full.B Br).trace = _
  rw [transpose_colBlock_mul_fromBlocks_mul_colBlock]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hsymm : (Brᵀ * (crossObservabilityGramianTau full red τ)ᵀ * full.B).trace =
      (full.Bᵀ * crossObservabilityGramianTau full red τ * Br).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hsymm]
  ring

/-- For `0 ≤ τ`, `‖G - G_r‖_{H_{2,τ}}^2 = costJ full τ red.A red.B red.C`. -/
theorem h2TauNorm_sq_errorRealization {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) {τ : ℝ} (hτ : 0 ≤ τ) :
    h2TauNorm (full.errorRealization red) τ ^ 2 = costJ full τ red.A red.B red.C := by
  rw [costJ_def, h2TauNorm_sq_eq_trace_controllability (full.errorRealization red) hτ,
    h2TauNormSq_eq_trace_controllability]

/-- Global `H_{2,τ}` optimality on `[0, τ]` (`0 ≤ τ`) is equivalent to minimizing `costJ`. -/
theorem isH2TauOptimal_iff_forall_costJ_le {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsH2TauOptimal full τ red ↔
      ∀ Ar : Matrix r r ℝ, ∀ Br : Matrix r m ℝ, ∀ Cr : Matrix p r ℝ,
        costJ full τ red.A red.B red.C ≤ costJ full τ Ar Br Cr := by
  rw [IsH2TauOptimal_def]
  constructor
  · intro hopt Ar Br Cr
    let cand : LtiRealization r m p := ⟨Ar, Br, Cr⟩
    rw [← h2TauNorm_sq_errorRealization full red hτ,
      ← h2TauNorm_sq_errorRealization full cand hτ]
    have hnn : 0 ≤ h2TauNorm (full.errorRealization red) τ := by
      rw [h2TauNorm_def, fnH2TauNorm_def]
      exact Real.sqrt_nonneg _
    exact pow_le_pow_left₀ hnn (hopt cand) 2
  · intro hle cand
    have h1 := hle cand.A cand.B cand.C
    rw [← h2TauNorm_sq_errorRealization full red hτ,
      ← h2TauNorm_sq_errorRealization full cand hτ] at h1
    exact le_of_sq_le_sq h1 (by rw [h2TauNorm_def, fnH2TauNorm_def]; exact Real.sqrt_nonneg _)

end CostExpansions

end Papers.arxiv_2201_00662
