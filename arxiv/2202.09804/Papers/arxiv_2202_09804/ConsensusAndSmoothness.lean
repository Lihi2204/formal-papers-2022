/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwang Li, Housheng Su, "Gradient
   Tracking: A Unified Approach to Smooth Distributed Optimization", arXiv:2202.09804v1,
   https://arxiv.org/abs/2202.09804v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09804.Defs

import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Consensus Geometry, Average Dynamics, and Smoothness Bounds for UGT

This module establishes the supporting lemmas for the convergence analysis of Combine-Then-Adapt
and Adapt-Then-Combine Unified Gradient Tracking (CTA-UGT and ATC-UGT):

* Average-preservation identities for doubly stochastic Kronecker actions and the CTA-UGT /
  ATC-UGT trajectories (`agentAvg_consensusVec`, `agentAvg_kroneckerAction_of_mem_doublyStochastic`,
  `ctaUGTSeq_agentAvg_fst`, `ctaUGTSeq_agentAvg_snd`, `atcUGTSeq_agentAvg_fst`,
  `atcUGTSeq_agentAvg_snd`).
* Orthogonal decomposition and norm bounds for consensus projections (`norm_consensusVec_eq`,
  `inner_sub_consensusVec_agentAvg_consensusVec`, `norm_sq_eq_norm_sub_consensusVec_sq_add`,
  `norm_sub_consensusVec_agentAvg_le`).
* Spectral-norm contraction estimates for doubly stochastic Kronecker actions
  (`norm_kroneckerAction_le_opNorm_mul`, `kroneckerAction_sub_avgMat_eq`,
  `norm_kroneckerAction_sub_consensusVec_le`, `norm_kroneckerAction_le_of_mem_doublyStochastic`,
  `opNorm_le_one_of_mem_doublyStochastic`).
* Smoothness bounds for the global gradient, network gradient tracking error, and centralized
  gradient descent contraction (`lipschitzWith_globalGrad`, `norm_avgNetworkGrad_sub_globalGrad_le`,
  `norm_grad_step_sub_minimizer_le`).

## Main declarations

* `Papers.arxiv_2202_09804.agentAvg_consensusVec`,
  `Papers.arxiv_2202_09804.agentAvg_kroneckerAction_of_mem_doublyStochastic`,
  `Papers.arxiv_2202_09804.ctaUGTStep_agentAvg_fst`,
  `Papers.arxiv_2202_09804.ctaUGTStep_agentAvg_snd`,
  `Papers.arxiv_2202_09804.ctaUGTSeq_agentAvg_fst`,
  `Papers.arxiv_2202_09804.ctaUGTSeq_agentAvg_snd`,
  `Papers.arxiv_2202_09804.atcUGTStep_agentAvg_fst`,
  `Papers.arxiv_2202_09804.atcUGTStep_agentAvg_snd`,
  `Papers.arxiv_2202_09804.atcUGTSeq_agentAvg_fst`,
  `Papers.arxiv_2202_09804.atcUGTSeq_agentAvg_snd`.
* `Papers.arxiv_2202_09804.norm_consensusVec_eq`,
  `Papers.arxiv_2202_09804.inner_sub_consensusVec_agentAvg_consensusVec`,
  `Papers.arxiv_2202_09804.norm_sq_eq_norm_sub_consensusVec_sq_add`,
  `Papers.arxiv_2202_09804.norm_sub_consensusVec_agentAvg_le`.
* `Papers.arxiv_2202_09804.norm_kroneckerAction_le_opNorm_mul`,
  `Papers.arxiv_2202_09804.kroneckerAction_sub_avgMat_eq`,
  `Papers.arxiv_2202_09804.norm_kroneckerAction_sub_consensusVec_le`,
  `Papers.arxiv_2202_09804.norm_kroneckerAction_le_of_mem_doublyStochastic`,
  `Papers.arxiv_2202_09804.opNorm_le_one_of_mem_doublyStochastic`.
* `Papers.arxiv_2202_09804.lipschitzWith_globalGrad_avg`,
  `Papers.arxiv_2202_09804.lipschitzWith_globalGrad`,
  `Papers.arxiv_2202_09804.norm_avgNetworkGrad_sub_globalGrad_le`,
  `Papers.arxiv_2202_09804.norm_grad_step_sub_minimizer_le`.

## Source correspondence

* `work8.tex` (`arXiv:2202.09804`):
  - Appendix (`\label{gav}`): `agentAvg_consensusVec`,
    `agentAvg_kroneckerAction_of_mem_doublyStochastic`, `ctaUGTStep_agentAvg_fst`,
    `ctaUGTStep_agentAvg_snd`, `ctaUGTSeq_agentAvg_fst`, `ctaUGTSeq_agentAvg_snd`,
    `atcUGTStep_agentAvg_fst`, `atcUGTStep_agentAvg_snd`, `atcUGTSeq_agentAvg_fst`,
    `atcUGTSeq_agentAvg_snd`.
  - Appendix (`\label{sig}`): `norm_kroneckerAction_le_opNorm_mul`,
    `kroneckerAction_sub_avgMat_eq`, `norm_kroneckerAction_sub_consensusVec_le`,
    `norm_kroneckerAction_le_of_mem_doublyStochastic`, `opNorm_le_one_of_mem_doublyStochastic`.
  - Appendix (`\label{ave}`): `norm_consensusVec_eq`,
    `inner_sub_consensusVec_agentAvg_consensusVec`, `norm_sq_eq_norm_sub_consensusVec_sq_add`,
    `norm_sub_consensusVec_agentAvg_le`.
  - Appendix (`\label{gra}` and proof of Theorem 1): `lipschitzWith_globalGrad_avg`,
    `lipschitzWith_globalGrad`, `norm_avgNetworkGrad_sub_globalGrad_le`,
    `norm_grad_step_sub_minimizer_le`.
  - Note: Both `norm_avgNetworkGrad_sub_globalGrad_le` and `norm_grad_step_sub_minimizer_le` use
    `maxSmoothConst` and `gdContractFactor`; see `Papers/arxiv_2202_09804/README.md`
    (`## Formalization Notes`).
-/

namespace Papers.arxiv_2202_09804

open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

public section

noncomputable section

section AverageDynamics

/-- Linearity of `agentAvg` under addition. -/
theorem agentAvg_add {n m : ℕ} (x y : AgentState n m) :
    agentAvg (x + y) = agentAvg x + agentAvg y := by
  simp only [agentAvg_def, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

/-- Linearity of `agentAvg` under subtraction. -/
theorem agentAvg_sub {n m : ℕ} (x y : AgentState n m) :
    agentAvg (x - y) = agentAvg x - agentAvg y := by
  simp only [agentAvg_def, PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

/-- Scalar homogeneity of `agentAvg`. -/
theorem agentAvg_smul {n m : ℕ} (c : ℝ) (x : AgentState n m) :
    agentAvg (c • x) = c • agentAvg x := by
  simp only [agentAvg_def, PiLp.smul_apply, ← Finset.smul_sum, smul_comm ((n : ℝ)⁻¹) c]

/-- Averaging a consensus vector recovers the underlying vector when `n ≠ 0`. -/
theorem agentAvg_consensusVec {n m : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin m)) :
    agentAvg (consensusVec n x) = x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [agentAvg_def, consensusVec_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Left-multiplying by a doubly stochastic Kronecker matrix preserves the agent average. -/
theorem agentAvg_kroneckerAction_of_mem_doublyStochastic {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : AgentState n m) :
    agentAvg (kroneckerAction W x) = agentAvg x := by
  simp only [agentAvg_def, kroneckerAction_apply]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]

/-- Additivity of `kroneckerAction` in the matrix argument. -/
theorem kroneckerAction_sub {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : AgentState n m) :
    kroneckerAction (A - B) x = kroneckerAction A x - kroneckerAction B x :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change ∑ j : Fin n, (A i j - B i j) • x j =
      (∑ j : Fin n, A i j • x j) - ∑ j : Fin n, B i j • x j
    simp only [sub_smul, Finset.sum_sub_distrib]

/-- Compatibility of `kroneckerAction` with matrix multiplication. -/
theorem kroneckerAction_mul {n m : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : AgentState n m) :
    kroneckerAction (A * B) x = kroneckerAction A (kroneckerAction B x) :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change ∑ j : Fin n, (∑ k : Fin n, A i k * B k j) • x j =
      ∑ k : Fin n, A i k • ∑ j : Fin n, B k j • x j
    simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm

/-- Action of the identity matrix under `kroneckerAction`. -/
theorem kroneckerAction_one {n m : ℕ} (x : AgentState n m) :
    kroneckerAction 1 x = x :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j • x j = x i
    simp [Matrix.one_apply]

/-- Additivity of `kroneckerAction` in the vector argument. -/
theorem kroneckerAction_map_add {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x y : AgentState n m) :
    kroneckerAction W (x + y) = kroneckerAction W x + kroneckerAction W y :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change ∑ j : Fin n, W i j • (x j + y j) =
      (∑ j : Fin n, W i j • x j) + ∑ j : Fin n, W i j • y j
    simp only [smul_add, Finset.sum_add_distrib]

/-- Subtraction compatibility of `kroneckerAction` in the vector argument. -/
theorem kroneckerAction_map_sub {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x y : AgentState n m) :
    kroneckerAction W (x - y) = kroneckerAction W x - kroneckerAction W y :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change ∑ j : Fin n, W i j • (x j - y j) =
      (∑ j : Fin n, W i j • x j) - ∑ j : Fin n, W i j • y j
    simp only [smul_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `kroneckerAction` in the vector argument. -/
theorem kroneckerAction_smul {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : AgentState n m) :
    kroneckerAction W (c • x) = c • kroneckerAction W x :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change ∑ j : Fin n, W i j • (c • x j) = c • ∑ j : Fin n, W i j • x j
    simp only [smul_comm _ c, ← Finset.smul_sum]

/-- A doubly stochastic Kronecker matrix fixes every consensus vector. -/
theorem kroneckerAction_consensusVec_of_mem_doublyStochastic {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) :
    kroneckerAction W (consensusVec n x) = consensusVec n x :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change ∑ j : Fin n, W i j • x = x
    rw [← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW i, one_smul]

/-- The Kronecker action of `avgMat n` projects onto `consensusVec n (agentAvg x)`. -/
theorem kroneckerAction_avgMat {n m : ℕ} (x : AgentState n m) :
    kroneckerAction (avgMat n) x = consensusVec n (agentAvg x) :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ by
    change ∑ j : Fin n, ((n : ℝ)⁻¹) • x j = ((n : ℝ)⁻¹) • ∑ j : Fin n, x j
    rw [← Finset.smul_sum]

/-- Evolution of the state average in one step of CTA-UGT. -/
theorem ctaUGTStep_agentAvg_fst {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    agentAvg (ctaUGTStep W₁ W₂ grad α β st).1 = agentAvg st.1 - agentAvg st.2 := by
  rw [ctaUGTStep_def, agentAvg_sub, agentAvg_kroneckerAction_of_mem_doublyStochastic hW₁]

/-- Evolution of the tracker average in one step of CTA-UGT. -/
theorem ctaUGTStep_agentAvg_snd {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    agentAvg (ctaUGTStep W₁ W₂ grad α β st).2 =
      agentAvg st.2 +
        α • (avgNetworkGrad grad (ctaUGTStep W₁ W₂ grad α β st).1 - avgNetworkGrad grad st.1) := by
  rw [ctaUGTStep_def, agentAvg_add, agentAvg_add,
    agentAvg_kroneckerAction_of_mem_doublyStochastic hW₂, agentAvg_smul,
    kroneckerAction_mul, kroneckerAction_sub, kroneckerAction_one, agentAvg_sub,
    agentAvg_kroneckerAction_of_mem_doublyStochastic hW₂, sub_self, smul_zero, add_zero,
    agentAvg_smul, agentAvg_sub]
  rfl

/-- State average recurrence along the CTA-UGT trajectory. -/
theorem ctaUGTSeq_agentAvg_fst {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1)).1 =
      agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ k).1 -
        agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ k).2 := by
  rw [ctaUGTSeq_succ, ctaUGTStep_agentAvg_fst hW₁]

/-- Tracker average invariant along the CTA-UGT trajectory. -/
theorem ctaUGTSeq_agentAvg_snd {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    agentAvg (ctaUGTSeq W₁ W₂ grad α β x₀ k).2 =
      α • avgNetworkGrad grad (ctaUGTSeq W₁ W₂ grad α β x₀ k).1 := by
  induction k with
  | zero =>
    rw [ctaUGTSeq_zero, agentAvg_smul]
    rfl
  | succ k ih =>
    rw [ctaUGTSeq_succ, ctaUGTStep_agentAvg_snd hW₂, ih, smul_sub, add_sub_cancel]

/-- Evolution of the state average in one step of ATC-UGT. -/
theorem atcUGTStep_agentAvg_fst {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    agentAvg (atcUGTStep W₁ W₂ grad α β st).1 = agentAvg st.1 - agentAvg st.2 := by
  rw [atcUGTStep_def, agentAvg_kroneckerAction_of_mem_doublyStochastic hW₁, agentAvg_sub]

/-- Evolution of the tracker average in one step of ATC-UGT. -/
theorem atcUGTStep_agentAvg_snd {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    agentAvg (atcUGTStep W₁ W₂ grad α β st).2 =
      agentAvg st.2 +
        α • (avgNetworkGrad grad (atcUGTStep W₁ W₂ grad α β st).1 - avgNetworkGrad grad st.1) := by
  rw [atcUGTStep_def, agentAvg_add, agentAvg_add,
    agentAvg_kroneckerAction_of_mem_doublyStochastic hW₂, agentAvg_smul,
    kroneckerAction_sub, kroneckerAction_one, agentAvg_sub,
    agentAvg_kroneckerAction_of_mem_doublyStochastic hW₂, sub_self, smul_zero, add_zero,
    agentAvg_smul, agentAvg_sub]
  rfl

/-- State average recurrence along the ATC-UGT trajectory. -/
theorem atcUGTSeq_agentAvg_fst {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ (k + 1)).1 =
      agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ k).1 -
        agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ k).2 := by
  rw [atcUGTSeq_succ, atcUGTStep_agentAvg_fst hW₁]

/-- Tracker average invariant along the ATC-UGT trajectory. -/
theorem atcUGTSeq_agentAvg_snd {n m : ℕ} {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (hW₂ : W₂ ∈ doublyStochastic ℝ (Fin n))
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    agentAvg (atcUGTSeq W₁ W₂ grad α β x₀ k).2 =
      α • avgNetworkGrad grad (atcUGTSeq W₁ W₂ grad α β x₀ k).1 := by
  induction k with
  | zero =>
    rw [atcUGTSeq_zero, agentAvg_smul]
    rfl
  | succ k ih =>
    rw [atcUGTSeq_succ, atcUGTStep_agentAvg_snd hW₂, ih, smul_sub, add_sub_cancel]

end AverageDynamics

section ConsensusOrthogonality

/-- Euclidean norm of a consensus vector $\mathbf{1}_n \otimes x$. -/
theorem norm_consensusVec_eq (n m : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖consensusVec n x‖ = Real.sqrt n * ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [consensusVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The consensus error $\mathbf{x} - \mathbf{1}_n \otimes \bar{\mathbf{x}}$ is orthogonal to
every consensus vector $\mathbf{1}_n \otimes y$. -/
theorem inner_sub_consensusVec_agentAvg_consensusVec {n m : ℕ} [NeZero n] (x : AgentState n m)
    (y : EuclideanSpace ℝ (Fin m)) :
    ⟪x - consensusVec n (agentAvg x), consensusVec n y⟫_ℝ = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply, consensusVec_apply, inner_sub_left, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    agentAvg_def, inner_smul_left, RCLike.conj_to_real]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, ← sum_inner, sub_self]

/-- Pythagorean decomposition of $\|\mathbf{x}\|^2$ into consensus error and average energy. -/
theorem norm_sq_eq_norm_sub_consensusVec_sq_add {n m : ℕ} [NeZero n] (x : AgentState n m) :
    ‖x‖ ^ 2 = ‖x - consensusVec n (agentAvg x)‖ ^ 2 + ‖consensusVec n (agentAvg x)‖ ^ 2 := by
  have hsplit : x = (x - consensusVec n (agentAvg x)) + consensusVec n (agentAvg x) :=
    (sub_add_cancel x _).symm
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, inner_sub_consensusVec_agentAvg_consensusVec]
  ring

/-- The consensus projection is nonexpansive: $\|\mathbf{x} - \mathbf{1}_n\bar{\mathbf{x}}\| \le
\|\mathbf{x}\|$. -/
theorem norm_sub_consensusVec_agentAvg_le {n m : ℕ} [NeZero n] (x : AgentState n m) :
    ‖x - consensusVec n (agentAvg x)‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith [norm_sq_eq_norm_sub_consensusVec_sq_add x,
    sq_nonneg ‖consensusVec n (agentAvg x)‖]

end ConsensusOrthogonality

section KroneckerContraction

private def coordSlice {n m : ℕ} (r : Fin m) (z : AgentState n m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ z i r

private lemma norm_sq_eq_sum_coordSlice {n m : ℕ} (z : AgentState n m) :
    ‖z‖ ^ 2 = ∑ r : Fin m, ‖coordSlice r z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  rfl

private lemma coordSlice_kroneckerAction {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : AgentState n m) (r : Fin m) :
    coordSlice r (kroneckerAction W x) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec W (coordSlice r x)) :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    change (WithLp.ofLp (∑ j : Fin n, W i j • x j)) r = ∑ j : Fin n, W i j * x j r
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul]

/-- Spectral norm bound for the Kronecker product action $W \otimes I_m$. -/
theorem norm_kroneckerAction_le_opNorm_mul {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : AgentState n m) :
    ‖kroneckerAction W x‖ ≤ ‖W‖ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [norm_sq_eq_sum_coordSlice, mul_pow, norm_sq_eq_sum_coordSlice, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [coordSlice_kroneckerAction, ← mul_pow]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ?_
  exact Matrix.l2_opNorm_mulVec W (coordSlice r x)

/-- Algebraic centering identity $(W \otimes I_m)\mathbf{x} - \mathbf{1}_n\bar{\mathbf{x}} =
((W - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top) \otimes I_m)(\mathbf{x} -
\mathbf{1}_n\bar{\mathbf{x}})$ for doubly stochastic $W$. -/
theorem kroneckerAction_sub_avgMat_eq {n m : ℕ} [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : AgentState n m) :
    kroneckerAction W x - consensusVec n (agentAvg x) =
      kroneckerAction (W - avgMat n) (x - consensusVec n (agentAvg x)) := by
  rw [kroneckerAction_sub, kroneckerAction_map_sub, kroneckerAction_map_sub,
    kroneckerAction_consensusVec_of_mem_doublyStochastic hW, kroneckerAction_avgMat,
    kroneckerAction_avgMat, agentAvg_consensusVec, sub_self, sub_zero]

/-- Consensus contraction bound for a doubly stochastic matrix $W$. -/
theorem norm_kroneckerAction_sub_consensusVec_le {n m : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : AgentState n m) :
    ‖kroneckerAction W x - consensusVec n (agentAvg x)‖ ≤
      ‖W - avgMat n‖ * ‖x - consensusVec n (agentAvg x)‖ := by
  rw [kroneckerAction_sub_avgMat_eq hW x]
  exact norm_kroneckerAction_le_opNorm_mul (W - avgMat n) (x - consensusVec n (agentAvg x))

private lemma norm_sum_smul_sq_le_of_nonneg_of_sum_eq_one {n m : ℕ} (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin n, w j = 1) (x : AgentState n m) :
    ‖∑ j : Fin n, w j • x j‖ ^ 2 ≤ ∑ j : Fin n, w j * ‖x j‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖x j - x k‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hw0 j) (hw0 k)) (sq_nonneg _)
  have hexpand : ∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖x j - x k‖ ^ 2 =
      2 * (∑ j : Fin n, w j * ‖x j‖ ^ 2) - 2 * ‖∑ j : Fin n, w j • x j‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖x j‖ ^ 2) =
        ∑ j : Fin n, w j * ‖x j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul]
    have h2 : (∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖x k‖ ^ 2) =
        ∑ k : Fin n, w k * ‖x k‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← Finset.sum_mul, hw1, one_mul]
    have h3 : (∑ j : Fin n, ∑ k : Fin n, w j * w k * (2 * ⟪x j, x k⟫_ℝ)) =
        2 * ‖∑ j : Fin n, w j • x j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, h3]
    ring
  linarith

/-- Any doubly stochastic Kronecker action is nonexpansive in Euclidean norm. -/
theorem norm_kroneckerAction_le_of_mem_doublyStochastic {n m : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (x : AgentState n m) :
    ‖kroneckerAction W x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hrow : ∀ i : Fin n, ‖kroneckerAction W x i‖ ^ 2 ≤ ∑ j : Fin n, W i j * ‖x j‖ ^ 2 :=
    fun i ↦ norm_sum_smul_sq_le_of_nonneg_of_sum_eq_one (W i)
      (fun j ↦ nonneg_of_mem_doublyStochastic hW) (sum_row_of_mem_doublyStochastic hW i) x
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]

/-- The spectral norm of any doubly stochastic matrix is at most `1`. -/
theorem opNorm_le_one_of_mem_doublyStochastic {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) :
    ‖W‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  let x : AgentState n 1 := WithLp.toLp 2 fun i : Fin n ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ v i
  have hxv : ‖x‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [x, PiLp.norm_sq_eq_of_L2]
  have hWx : ‖kroneckerAction W x‖ =
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap) W v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [x, PiLp.norm_sq_eq_of_L2, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [← hWx, ← hxv]
  exact norm_kroneckerAction_le_of_mem_doublyStochastic hW x

end KroneckerContraction

section SmoothnessAndGradientStep

/-- Nonnegativity of `maxSmoothConst`. -/
theorem maxSmoothConst_nonneg {n : ℕ} (l : Fin n → ℝ≥0) : 0 ≤ maxSmoothConst l :=
  (Finset.univ.sup l).2

/-- Nonnegativity of `avgSmoothConst`. -/
theorem avgSmoothConst_nonneg {n : ℕ} (l : Fin n → ℝ≥0) : 0 ≤ avgSmoothConst l := by
  rw [avgSmoothConst_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (l i).2)

/-- Each local smoothness constant is bounded above by `maxSmoothConst l`. -/
theorem le_maxSmoothConst {n : ℕ} (l : Fin n → ℝ≥0) (i : Fin n) :
    (l i : ℝ) ≤ maxSmoothConst l :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))

/-- The average smoothness constant is bounded above by `maxSmoothConst l` when `n ≠ 0`. -/
theorem avgSmoothConst_le_maxSmoothConst {n : ℕ} [NeZero n] (l : Fin n → ℝ≥0) :
    avgSmoothConst l ≤ maxSmoothConst l := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [avgSmoothConst_def]
  calc
    ((n : ℝ)⁻¹) * ∑ i : Fin n, (l i : ℝ)
        ≤ ((n : ℝ)⁻¹) * ∑ _ : Fin n, maxSmoothConst l := by
          gcongr with i _
          exact le_maxSmoothConst l i
    _ = maxSmoothConst l := by
          simp [inv_mul_cancel_left₀ hn]

/-- The global gradient $\nabla F$ is `avgSmoothConst l`-Lipschitz. -/
theorem lipschitzWith_globalGrad_avg {n m : ℕ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : Fin n → ℝ≥0} (hl : ∀ i, LipschitzWith (l i) (grad i)) :
    LipschitzWith ⟨avgSmoothConst l, avgSmoothConst_nonneg l⟩ (globalGrad grad) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, globalGrad_def, globalGrad_def, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    ((n : ℝ)⁻¹) * ‖∑ i : Fin n, (grad i x - grad i y)‖
        ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖grad i x - grad i y‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, (l i : ℝ) * ‖x - y‖ := by
          gcongr with i _
          simpa [dist_eq_norm] using (hl i).dist_le_mul x y
    _ = avgSmoothConst l * ‖x - y‖ := by
          rw [← Finset.sum_mul, ← mul_assoc, avgSmoothConst_def]

/-- The global gradient $\nabla F$ is `maxSmoothConst l`-Lipschitz. -/
theorem lipschitzWith_globalGrad {n m : ℕ} [NeZero n]
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : Fin n → ℝ≥0} (hl : ∀ i, LipschitzWith (l i) (grad i)) :
    LipschitzWith ⟨maxSmoothConst l, maxSmoothConst_nonneg l⟩ (globalGrad grad) :=
  (lipschitzWith_globalGrad_avg hl).weaken
    (NNReal.coe_le_coe.mp (avgSmoothConst_le_maxSmoothConst l))

/-- Gradient tracking discrepancy bound
$\|\bar{\nabla} f(\mathbf{x}) - \nabla F(\bar{\mathbf{x}})\| \le
\frac{l}{\sqrt{n}} \|\mathbf{x} - \mathbf{1}_n \bar{\mathbf{x}}\|$. -/
theorem norm_avgNetworkGrad_sub_globalGrad_le {n m : ℕ} [NeZero n]
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : Fin n → ℝ≥0} (hl : ∀ i, LipschitzWith (l i) (grad i)) (x : AgentState n m) :
    ‖avgNetworkGrad grad x - globalGrad grad (agentAvg x)‖ ≤
      (maxSmoothConst l / Real.sqrt n) * ‖x - consensusVec n (agentAvg x)‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hdiff : avgNetworkGrad grad x - globalGrad grad (agentAvg x) =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, (grad i (x i) - grad i (agentAvg x)) := by
    rw [avgNetworkGrad_def, agentAvg_def, globalGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
    rfl
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum_lip : ∑ i : Fin n, ‖grad i (x i) - grad i (agentAvg x)‖ ≤
      maxSmoothConst l * ∑ i : Fin n, ‖(x - consensusVec n (agentAvg x)) i‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖grad i (x i) - grad i (agentAvg x)‖ ≤ (l i : ℝ) * ‖x i - agentAvg x‖ := by
      simpa [dist_eq_norm] using (hl i).dist_le_mul (x i) (agentAvg x)
    exact hi.trans (mul_le_mul_of_nonneg_right (le_maxSmoothConst l i) (norm_nonneg _))
  have hcs : ∑ i : Fin n, ‖(x - consensusVec n (agentAvg x)) i‖ ≤
      Real.sqrt n * ‖x - consensusVec n (agentAvg x)‖ := by
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ ‖(x - consensusVec n (agentAvg x)) i‖
    have huv : ∑ i : Fin n, ‖(x - consensusVec n (agentAvg x)) i‖ = ⟪u, v⟫_ℝ := by
      simp [u, v, PiLp.inner_apply]
    have hu_norm : ‖u‖ = Real.sqrt n := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt hn_pos.le]
      simp [u]
    have hv_norm : ‖v‖ = ‖x - consensusVec n (agentAvg x)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      simp [v, PiLp.norm_sq_eq_of_L2]
    rw [huv, ← hu_norm, ← hv_norm]
    exact real_inner_le_norm u v
  calc
    ((n : ℝ)⁻¹) * ‖∑ i : Fin n, (grad i (x i) - grad i (agentAvg x))‖
        ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, ‖grad i (x i) - grad i (agentAvg x)‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ ((n : ℝ)⁻¹) * (maxSmoothConst l * (Real.sqrt n * ‖x - consensusVec n (agentAvg x)‖)) := by
          gcongr
          exact hsum_lip.trans (mul_le_mul_of_nonneg_left hcs (maxSmoothConst_nonneg l))
    _ = (maxSmoothConst l / Real.sqrt n) * ‖x - consensusVec n (agentAvg x)‖ := by
          field_simp [hsqrt_pos.ne', hn_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
          ring

/-- Centralized gradient descent contraction for a $\mu$-strongly convex objective with
$L$-Lipschitz gradient: $\|x - \alpha \nabla F(x) - x^*\| \le \max\{|1 - \alpha \mu|,
|1 - \alpha L|\} \|x - x^*\|$ for all $\alpha \ge 0$. -/
theorem norm_grad_step_sub_minimizer_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {F : H → ℝ} {g : H → H} {μ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hF : StrongConvexOn Set.univ μ F) (hg : ∀ x, HasGradientAt F (g x) x)
    (hL : LipschitzWith L g) (hμL : μ ≤ (L : ℝ)) {xstar : H} (hxstar : IsMinOn F Set.univ xstar)
    {α : ℝ} (hα : 0 ≤ α) (x : H) :
    ‖(x - α • g x) - xstar‖ ≤ gdContractFactor α μ L * ‖x - xstar‖ := by
  have hF_conv : ConvexOn ℝ Set.univ F := hF.convexOn (fun r ↦ by positivity)
  have hg_star : g xstar = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hF_conv hg xstar).mp hxstar
  let d : H := x - xstar
  let w : H := g x - μ • d
  have hmono : μ * ‖d‖ ^ 2 ≤ ⟪g x, d⟫_ℝ := by
    have hm := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hg z)).mp hF xstar (Set.mem_univ _) x (Set.mem_univ _)
    simpa [hg_star, d] using hm
  have hbh : ‖g x‖ ^ 2 ≤ (L : ℝ) * ⟪g x, d⟫_ℝ := by
    simpa [hg_star, d] using baillon_haddad_of_hasGradientAt hF_conv hg hL xstar x
  have hinner : ⟪w, d⟫_ℝ = ⟪g x, d⟫_ℝ - μ * ‖d‖ ^ 2 := by
    simp [w, inner_sub_left, inner_smul_left]
  have hwd_nonneg : 0 ≤ ⟪w, d⟫_ℝ := by linarith
  have hw_coco : ‖w‖ ^ 2 ≤ ((L : ℝ) - μ) * ⟪w, d⟫_ℝ := by
    rcases eq_or_lt_of_le hμL with hμL_eq | hμL_lt
    · have hw_sq : ‖w‖ ^ 2 = ‖g x‖ ^ 2 - 2 * μ * ⟪g x, d⟫_ℝ + μ ^ 2 * ‖d‖ ^ 2 := by
        simp only [w]
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, inner_smul_right]
        ring
      rw [← hμL_eq, sub_self, zero_mul, hw_sq]
      rw [← hμL_eq] at hbh
      nlinarith [hbh, hmono, hμ.le]
    · let M : ℝ := (L : ℝ) - μ
      have hM : 0 < M := sub_pos.mpr hμL_lt
      let φ : H → ℝ := fun z ↦ F z - μ * ((1 / 2 : ℝ) * ‖z‖ ^ 2)
      let g' : H → H := fun z ↦ g z - μ • z
      have hφ_fderiv : ∀ z : H, HasFDerivAt φ (innerSL ℝ (g' z)) z := fun z ↦ by
        have h1 : HasFDerivAt F (innerSL ℝ (g z)) z :=
          hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z)
        have h2 : HasFDerivAt (fun w : H ↦ μ * ((1 / 2 : ℝ) * ‖w‖ ^ 2)) (μ • innerSL ℝ z) z :=
          (hasFDerivAt_half_norm_sq z).const_smul μ
        convert h1.sub h2 using 1
        ext v
        simp [g']
      have hφ_conv : ConvexOn ℝ Set.univ φ := by
        convert strongConvexOn_iff_convex.mp hF using 2 with z
        ring
      have hbreg_nonneg : ∀ u v : H, 0 ≤ bregmanDivergence φ u v :=
        (convexOn_univ_iff_bregmanDivergence_nonneg
          (fun z ↦ (hφ_fderiv z).differentiableAt)).mp hφ_conv
      have hF_lip : ∀ u ∈ (Set.univ : Set H), ∀ v ∈ (Set.univ : Set H),
          ‖innerSL ℝ (g u) - innerSL ℝ (g v)‖ ≤ (L : ℝ) * ‖u - v‖ := fun u _ v _ ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg L.2 (norm_nonneg _)) fun v' ↦ ?_
        have hsub : (innerSL ℝ (g u) - innerSL ℝ (g v)) v' = ⟪g u - g v, v'⟫_ℝ := by
          simp [inner_sub_left]
        rw [hsub, Real.norm_eq_abs]
        have hdist : ‖g u - g v‖ ≤ (L : ℝ) * ‖u - v‖ := by
          simpa [dist_eq_norm] using hL.dist_le_mul u v
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
      have hbreg_upper : ∀ u v : H, bregmanDivergence φ u v ≤ M / 2 * ‖u - v‖ ^ 2 := by
        intro u v
        have hF_desc := le_add_fderiv_add_div_two convex_univ
          (fun z _ ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z)).hasFDerivWithinAt)
          hF_lip (Set.mem_univ u) (Set.mem_univ v)
        have hq_diff : DifferentiableAt ℝ (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) v :=
          (hasFDerivAt_half_norm_sq v).differentiableAt
        have hlin := bregmanDivergence_linear_comb
          (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg v)).differentiableAt hq_diff 1 (-μ) u
        have hφ_eq : φ = fun z : H ↦ 1 * F z + (-μ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
          ext z; simp [φ]; ring
        rw [hφ_eq, hlin, (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg v)).bregmanDivergence_eq,
          bregmanDivergence_half_norm_sq]
        simp only [innerSL_apply_apply] at hF_desc ⊢
        dsimp only [M]
        nlinarith [hμ.le]
      have hhalf : ∀ u v : H, (1 / (2 * M)) * ‖g' u - g' v‖ ^ 2 ≤ bregmanDivergence φ u v := by
        intro u v
        set zPlus : H := u - (1 / M) • (g' u - g' v)
        have h3 := (hφ_fderiv u).bregmanDivergence_three_point (hφ_fderiv v) zPlus
        have h0 : 0 ≤ bregmanDivergence φ zPlus v := hbreg_nonneg zPlus v
        have hup : bregmanDivergence φ zPlus u ≤ M / 2 * ‖zPlus - u‖ ^ 2 := hbreg_upper zPlus u
        have hz_diff : zPlus - u = -((1 / M) • (g' u - g' v)) := by simp [zPlus]
        have hinter : (innerSL ℝ (g' u) - innerSL ℝ (g' v)) (zPlus - u) =
            -(1 / M) * ‖g' u - g' v‖ ^ 2 := by
          rw [hz_diff, map_neg, map_smul, sub_apply, innerSL_apply_apply, innerSL_apply_apply,
            ← inner_sub_left, smul_eq_mul, real_inner_self_eq_norm_sq]
          ring
        have hznorm : ‖zPlus - u‖ ^ 2 = (1 / M) ^ 2 * ‖g' u - g' v‖ ^ 2 := by
          rw [hz_diff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        rw [hinter] at h3
        rw [hznorm] at hup
        have hM0 : M ≠ 0 := hM.ne'
        have hcoef : -(1 / M) * ‖g' u - g' v‖ ^ 2 + M / 2 * ((1 / M) ^ 2 * ‖g' u - g' v‖ ^ 2) =
            -(1 / (2 * M)) * ‖g' u - g' v‖ ^ 2 := by field_simp; ring
        linarith
      have h1 := hhalf x xstar
      have h2 := hhalf xstar x
      rw [norm_sub_rev (g' xstar) (g' x)] at h2
      have hsymm := (hφ_fderiv x).bregmanDivergence_add_symm (hφ_fderiv xstar)
      have hgw : g' x - g' xstar = w := by
        simp only [g', w, d, hg_star]
        module
      rw [hgw] at h1 h2
      have hclm : (innerSL ℝ (g' x) - innerSL ℝ (g' xstar)) (x - xstar) = ⟪w, d⟫_ℝ := by
        have hsub : innerSL ℝ (g' x) - innerSL ℝ (g' xstar) = innerSL ℝ (g' x - g' xstar) := by
          ext v; simp
        rw [hsub, hgw, innerSL_apply_apply]
      have hM0 : M ≠ 0 := hM.ne'
      have hsum_le : (1 / M) * ‖w‖ ^ 2 ≤ ⟪w, d⟫_ℝ := by
        have htwo : (1 / (2 * M)) * ‖w‖ ^ 2 + (1 / (2 * M)) * ‖w‖ ^ 2 = (1 / M) * ‖w‖ ^ 2 := by
          field_simp; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le hM.le
      rwa [← mul_assoc, mul_one_div_cancel hM0, one_mul] at hmul
  have hwd_upper : ⟪w, d⟫_ℝ ≤ ((L : ℝ) - μ) * ‖d‖ ^ 2 := by
    have hLμ : 0 ≤ (L : ℝ) - μ := sub_nonneg.mpr hμL
    by_cases hw0 : ‖w‖ = 0
    · have hwz : w = 0 := norm_eq_zero.mp hw0
      simp only [hwz, inner_zero_left]
      exact mul_nonneg hLμ (sq_nonneg _)
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hsq_le : ‖w‖ ^ 2 ≤ (((L : ℝ) - μ) * ‖d‖) * ‖w‖ := by
        calc
          ‖w‖ ^ 2 ≤ ((L : ℝ) - μ) * ⟪w, d⟫_ℝ := hw_coco
          _ ≤ ((L : ℝ) - μ) * (‖w‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm w d) hLμ
          _ = (((L : ℝ) - μ) * ‖d‖) * ‖w‖ := by ring
      have hw_le : ‖w‖ ≤ ((L : ℝ) - μ) * ‖d‖ :=
        le_of_mul_le_mul_right (by linarith [sq ‖w‖]) hw_pos
      calc
        ⟪w, d⟫_ℝ ≤ ‖w‖ * ‖d‖ := real_inner_le_norm w d
        _ ≤ (((L : ℝ) - μ) * ‖d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
        _ = ((L : ℝ) - μ) * ‖d‖ ^ 2 := by ring
  have hstep : (x - α • g x) - xstar = (1 - α * μ) • d - α • w := by
    simp only [d, w]
    module
  have hη_nonneg : 0 ≤ gdContractFactor α μ L := (abs_nonneg _).trans (le_max_left _ _)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hη_nonneg (norm_nonneg _))).mp ?_
  rw [hstep, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg hα, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm w d, mul_pow, mul_pow, sq_abs]
  have hquad : (1 - α * μ) ^ 2 * ‖d‖ ^ 2 - 2 * ((1 - α * μ) * (α * ⟪w, d⟫_ℝ)) +
      α ^ 2 * ‖w‖ ^ 2 ≤
      (1 - α * μ) ^ 2 * ‖d‖ ^ 2 - α * (2 - α * ((L : ℝ) + μ)) * ⟪w, d⟫_ℝ := by
    have hα_sq : α ^ 2 * ‖w‖ ^ 2 ≤ α ^ 2 * (((L : ℝ) - μ) * ⟪w, d⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hw_coco (sq_nonneg α)
    linarith
  have hμ_bound : (1 - α * μ) ^ 2 * ‖d‖ ^ 2 ≤ (gdContractFactor α μ L * ‖d‖) ^ 2 := by
    rw [mul_pow, ← sq_abs (1 - α * μ)]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq₀ (abs_nonneg _) hη_nonneg |>.mpr (le_max_left _ _)) (sq_nonneg _)
  have hL_bound : (1 - α * (L : ℝ)) ^ 2 * ‖d‖ ^ 2 ≤ (gdContractFactor α μ L * ‖d‖) ^ 2 := by
    rw [mul_pow, ← sq_abs (1 - α * (L : ℝ))]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq₀ (abs_nonneg _) hη_nonneg |>.mpr (le_max_right _ _)) (sq_nonneg _)
  rcases le_or_gt (α * ((L : ℝ) + μ)) 2 with hsmall | hlarge
  · have hterm : 0 ≤ α * (2 - α * ((L : ℝ) + μ)) * ⟪w, d⟫_ℝ :=
      mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hsmall)) hwd_nonneg
    linarith
  · have hcoef : 0 ≤ α * (α * ((L : ℝ) + μ) - 2) :=
      mul_nonneg hα (sub_nonneg.mpr hlarge.le)
    have hterm : α * (α * ((L : ℝ) + μ) - 2) * ⟪w, d⟫_ℝ ≤
        α * (α * ((L : ℝ) + μ) - 2) * (((L : ℝ) - μ) * ‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hwd_upper hcoef
    have hid : (1 - α * μ) ^ 2 * ‖d‖ ^ 2 +
        α * (α * ((L : ℝ) + μ) - 2) * (((L : ℝ) - μ) * ‖d‖ ^ 2) =
        (1 - α * (L : ℝ)) ^ 2 * ‖d‖ ^ 2 := by ring
    linarith

end SmoothnessAndGradientStep

end

end

end Papers.arxiv_2202_09804
