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

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Tactic.Linter.Style

/-!
# Core Definitions for Unified Gradient Tracking (UGT)

This module defines the multi-agent state space, Kronecker weight-matrix action, agent averages,
CTA-UGT and ATC-UGT iterations, $3 \times 3$ comparison matrices $G_1(\alpha, \beta)$ and
$G_2(\alpha, \beta)$, and step-size bounds for distributed smooth optimization over digraphs.

## Main declarations

* `Papers.arxiv_2202_09804.AgentState`, `Papers.arxiv_2202_09804.consensusVec`,
  `Papers.arxiv_2202_09804.agentAvg`, `Papers.arxiv_2202_09804.kroneckerAction`,
  `Papers.arxiv_2202_09804.avgMat`.
* `Papers.arxiv_2202_09804.globalObj`, `Papers.arxiv_2202_09804.globalGrad`,
  `Papers.arxiv_2202_09804.avgNetworkGrad`.
* `Papers.arxiv_2202_09804.ctaUGTStep`, `Papers.arxiv_2202_09804.ctaUGTSeq`,
  `Papers.arxiv_2202_09804.atcUGTStep`, `Papers.arxiv_2202_09804.atcUGTSeq`.
* `Papers.arxiv_2202_09804.maxSmoothConst`, `Papers.arxiv_2202_09804.avgSmoothConst`,
  `Papers.arxiv_2202_09804.gdContractFactor`, `Papers.arxiv_2202_09804.matrixG1`,
  `Papers.arxiv_2202_09804.matrixG2`, `Papers.arxiv_2202_09804.errorVec`.
* `Papers.arxiv_2202_09804.betaUpperBound`, `Papers.arxiv_2202_09804.ctaAlphaUpperBound`,
  `Papers.arxiv_2202_09804.atcAlphaUpperBound`.

## Source correspondence

* `work8.tex` (`arXiv:2202.09804`):
  - Problems (P1) and (P2): `AgentState`, `consensusVec`, `globalObj`, `globalGrad`.
  - Section II, CTA-UGT update: `ctaUGTStep`, `ctaUGTSeq`.
  - Section II, ATC-UGT update: `atcUGTStep`, `atcUGTSeq`.
  - Section III, Assumptions 1–2: `avgMat`, `maxSmoothConst`, `avgSmoothConst`, `gdContractFactor`,
    `matrixG1`, `matrixG2`, `betaUpperBound`, `ctaAlphaUpperBound`, `atcAlphaUpperBound`.
  - Appendix, Lemma 1: `agentAvg`, `avgNetworkGrad`.
  - Note: `maxSmoothConst` and `gdContractFactor` formalize the mathematically required maximums
    ($\max_{i \in \mathcal{V}} l_i$ and $\max\{|1 - \alpha\mu|, |1 - \alpha\bar{l}|\}$); see
    `Papers/arxiv_2202_09804/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2202_09804

open scoped NNReal

public section

noncomputable section

/-- The joint Euclidean state space $\mathbb{R}^{mn}$ of $n$ agents holding vectors in
$\mathbb{R}^m$, modeled as an $\ell^2$-product of Euclidean spaces. -/
@[nolint defsWithUnderscore]
abbrev AgentState (n m : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin m))

/-- Broadcast a single vector $x \in \mathbb{R}^m$ across all $n$ agents
($\mathbf{1}_n \otimes x$). -/
@[expose, nolint defsWithUnderscore]
def consensusVec (n : ℕ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : AgentState n m :=
  WithLp.toLp 2 fun _ : Fin n ↦ x

theorem consensusVec_def (n : ℕ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    consensusVec n x = WithLp.toLp 2 fun _ : Fin n ↦ x := rfl

@[simp]
theorem consensusVec_apply (n : ℕ) {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    consensusVec n x i = x := rfl

/-- Average of local vectors $\bar{\mathbf{x}} = \frac{1}{n} \sum_{i=1}^n x_i$. -/
@[expose, nolint defsWithUnderscore]
def agentAvg {n m : ℕ} (x : AgentState n m) : EuclideanSpace ℝ (Fin m) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, x i

theorem agentAvg_def {n m : ℕ} (x : AgentState n m) :
    agentAvg x = ((n : ℝ)⁻¹) • ∑ i : Fin n, x i := rfl

/-- Action of the Kronecker product matrix $W \otimes I_m$ on an agent state vector. -/
@[expose, nolint defsWithUnderscore]
def kroneckerAction {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : AgentState n m) :
    AgentState n m :=
  WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin n, W i j • x j

theorem kroneckerAction_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : AgentState n m) :
    kroneckerAction W x = WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin n, W i j • x j := rfl

@[simp]
theorem kroneckerAction_apply {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : AgentState n m)
    (i : Fin n) :
    kroneckerAction W x i = ∑ j : Fin n, W i j • x j := rfl

/-- The $n \times n$ averaging matrix $\frac{1}{n} \mathbf{1}_n \mathbf{1}_n^\top$. -/
@[expose, nolint defsWithUnderscore]
def avgMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ (n : ℝ)⁻¹

theorem avgMat_def (n : ℕ) :
    avgMat n = Matrix.of fun _ _ ↦ (n : ℝ)⁻¹ := rfl

@[simp]
theorem avgMat_apply (n : ℕ) (i j : Fin n) :
    avgMat n i j = (n : ℝ)⁻¹ := rfl

/-- Global distributed objective $F(x) = \frac{1}{n} \sum_{i=1}^n f_i(x)$. -/
@[expose, nolint defsWithUnderscore]
def globalObj {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x

theorem globalObj_def {n m : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    globalObj f x = ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x := rfl

/-- Global gradient $\nabla F(x) = \frac{1}{n} \sum_{i=1}^n \nabla f_i(x)$. -/
@[expose, nolint defsWithUnderscore]
def globalGrad {n m : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, grad i x

theorem globalGrad_def {n m : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    globalGrad grad x = ((n : ℝ)⁻¹) • ∑ i : Fin n, grad i x := rfl

namespace Optimization

/-- Stacked network gradient $(\nabla f_1(x_1), \dots, \nabla f_n(x_n))$. -/
@[expose, nolint defsWithUnderscore]
def networkGrad {n m : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : AgentState n m) : AgentState n m :=
  WithLp.toLp 2 fun i : Fin n ↦ grad i (x i)

@[simp]
theorem networkGrad_apply {n m : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : AgentState n m) (i : Fin n) :
    networkGrad grad x i = grad i (x i) := rfl

/-- Aggregate network cost $\sum_{i=1}^n f_i(x_i)$. -/
@[expose, nolint defsWithUnderscore]
def networkCost {n m : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : AgentState n m) : ℝ :=
  ∑ i : Fin n, f i (x i)

/-- If each local gradient is $l_i$-Lipschitz with $l_i \le L$, then `networkGrad` is
$L$-Lipschitz. -/
theorem lipschitzWith_networkGrad {n m : ℕ}
    {grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {l : Fin n → ℝ≥0} {L : ℝ≥0}
    (hl : ∀ i, LipschitzWith (l i) (grad i)) (hL : ∀ i, l i ≤ L) :
    LipschitzWith L (networkGrad grad) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, networkGrad_apply, networkGrad_apply, ← mul_pow]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mpr ?_
  have hi : ‖grad i (x i) - grad i (y i)‖ ≤ (l i : ℝ) * ‖x i - y i‖ := by
    simpa [dist_eq_norm] using (hl i).dist_le_mul (x i) (y i)
  exact hi.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hL i)) (norm_nonneg _))

end Optimization

/-- Average of local gradients at agent states:
$\bar{\nabla} f(\mathbf{x}) = \frac{1}{n} \sum_{i=1}^n \nabla f_i(x_i)$. -/
@[expose, nolint defsWithUnderscore]
def avgNetworkGrad {n m : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : AgentState n m) : EuclideanSpace ℝ (Fin m) :=
  agentAvg (Optimization.networkGrad grad x)

theorem avgNetworkGrad_def {n m : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : AgentState n m) :
    avgNetworkGrad grad x = agentAvg (Optimization.networkGrad grad x) := rfl

/-- One iteration of Combine-Then-Adapt Unified Gradient Tracking (CTA-UGT). -/
@[expose, nolint defsWithUnderscore]
def ctaUGTStep {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  let xNext := kroneckerAction W₁ st.1 - st.2
  let gNext := kroneckerAction W₂ st.2 +
    β • kroneckerAction ((1 - W₂) * W₁) st.1 +
    α • (Optimization.networkGrad grad xNext - Optimization.networkGrad grad st.1)
  (xNext, gNext)

theorem ctaUGTStep_def {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    ctaUGTStep W₁ W₂ grad α β st =
      (kroneckerAction W₁ st.1 - st.2,
       kroneckerAction W₂ st.2 + β • kroneckerAction ((1 - W₂) * W₁) st.1 +
         α • (Optimization.networkGrad grad (kroneckerAction W₁ st.1 - st.2) -
           Optimization.networkGrad grad st.1)) := rfl

/-- Trajectory $(\mathbf{x}^k, \mathbf{g}^k)$ generated by CTA-UGT from $\mathbf{x}^0$ with
$\mathbf{g}^0 = \alpha \nabla f(\mathbf{x}^0)$. -/
@[expose, nolint defsWithUnderscore]
def ctaUGTSeq {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) : ℕ → AgentState n m × AgentState n m
  | 0 => (x₀, α • Optimization.networkGrad grad x₀)
  | k + 1 => ctaUGTStep W₁ W₂ grad α β (ctaUGTSeq W₁ W₂ grad α β x₀ k)

theorem ctaUGTSeq_zero {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) :
    ctaUGTSeq W₁ W₂ grad α β x₀ 0 = (x₀, α • Optimization.networkGrad grad x₀) := rfl

theorem ctaUGTSeq_succ {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    ctaUGTSeq W₁ W₂ grad α β x₀ (k + 1) =
      ctaUGTStep W₁ W₂ grad α β (ctaUGTSeq W₁ W₂ grad α β x₀ k) := rfl

/-- One iteration of Adapt-Then-Combine Unified Gradient Tracking (ATC-UGT). -/
@[expose, nolint defsWithUnderscore]
def atcUGTStep {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    AgentState n m × AgentState n m :=
  let xNext := kroneckerAction W₁ (st.1 - st.2)
  let gNext := kroneckerAction W₂ st.2 +
    β • kroneckerAction (1 - W₂) st.1 +
    α • (Optimization.networkGrad grad xNext - Optimization.networkGrad grad st.1)
  (xNext, gNext)

theorem atcUGTStep_def {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (st : AgentState n m × AgentState n m) :
    atcUGTStep W₁ W₂ grad α β st =
      (kroneckerAction W₁ (st.1 - st.2),
       kroneckerAction W₂ st.2 + β • kroneckerAction (1 - W₂) st.1 +
         α • (Optimization.networkGrad grad (kroneckerAction W₁ (st.1 - st.2)) -
           Optimization.networkGrad grad st.1)) := rfl

/-- Trajectory $(\mathbf{x}^k, \mathbf{g}^k)$ generated by ATC-UGT from $\mathbf{x}^0$ with
$\mathbf{g}^0 = \alpha \nabla f(\mathbf{x}^0)$. -/
@[expose, nolint defsWithUnderscore]
def atcUGTSeq {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) : ℕ → AgentState n m × AgentState n m
  | 0 => (x₀, α • Optimization.networkGrad grad x₀)
  | k + 1 => atcUGTStep W₁ W₂ grad α β (atcUGTSeq W₁ W₂ grad α β x₀ k)

theorem atcUGTSeq_zero {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) :
    atcUGTSeq W₁ W₂ grad α β x₀ 0 = (x₀, α • Optimization.networkGrad grad x₀) := rfl

theorem atcUGTSeq_succ {n m : ℕ} (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (α β : ℝ) (x₀ : AgentState n m) (k : ℕ) :
    atcUGTSeq W₁ W₂ grad α β x₀ (k + 1) =
      atcUGTStep W₁ W₂ grad α β (atcUGTSeq W₁ W₂ grad α β x₀ k) := rfl

/-- Maximum local smoothness constant $l = \max_{i \in \mathcal{V}} l_i$. -/
@[expose, nolint defsWithUnderscore]
def maxSmoothConst {n : ℕ} (l : Fin n → ℝ≥0) : ℝ :=
  ((Finset.univ.sup l : ℝ≥0) : ℝ)

theorem maxSmoothConst_def {n : ℕ} (l : Fin n → ℝ≥0) :
    maxSmoothConst l = ((Finset.univ.sup l : ℝ≥0) : ℝ) := rfl

/-- Average smoothness constant $\bar{l} = \frac{1}{n} \sum_{i=1}^n l_i$. -/
@[expose, nolint defsWithUnderscore]
def avgSmoothConst {n : ℕ} (l : Fin n → ℝ≥0) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, (l i : ℝ)

theorem avgSmoothConst_def {n : ℕ} (l : Fin n → ℝ≥0) :
    avgSmoothConst l = ((n : ℝ)⁻¹) * ∑ i : Fin n, (l i : ℝ) := rfl

/-- Gradient descent contraction factor $\eta = \max\{|1 - \alpha \mu|, |1 - \alpha \bar{l}|\}$. -/
@[expose, nolint defsWithUnderscore]
def gdContractFactor (α μ lBar : ℝ) : ℝ :=
  max |1 - α * μ| |1 - α * lBar|

theorem gdContractFactor_def (α μ lBar : ℝ) :
    gdContractFactor α μ lBar = max |1 - α * μ| |1 - α * lBar| := rfl

/-- Comparison matrix $G_1(\alpha, \beta)$ governing CTA-UGT error dynamics. -/
@[expose, nolint defsWithUnderscore]
def matrixG1 (σ₁ σ₂ l lBar μ α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => σ₁
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => β * σ₁ * (1 + σ₂) + α * l * (1 + σ₁ + α * l)
    | 1, 1 => σ₂ + α * l
    | 1, 2 => (α * l) ^ 2
    | 2, 0 => α * l
    | 2, 1 => 0
    | 2, 2 => gdContractFactor α μ lBar

theorem matrixG1_def (σ₁ σ₂ l lBar μ α β : ℝ) :
    matrixG1 σ₁ σ₂ l lBar μ α β =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => σ₁
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => β * σ₁ * (1 + σ₂) + α * l * (1 + σ₁ + α * l)
        | 1, 1 => σ₂ + α * l
        | 1, 2 => (α * l) ^ 2
        | 2, 0 => α * l
        | 2, 1 => 0
        | 2, 2 => gdContractFactor α μ lBar := rfl

/-- Comparison matrix $G_2(\alpha, \beta)$ governing ATC-UGT error dynamics. -/
@[expose, nolint defsWithUnderscore]
def matrixG2 (σ₁ σ₂ l lBar μ α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => σ₁
    | 0, 1 => σ₁
    | 0, 2 => 0
    | 1, 0 => β * (1 + σ₂) + α * l * (1 + σ₁ + α * l)
    | 1, 1 => σ₂ + α * l
    | 1, 2 => (α * l) ^ 2
    | 2, 0 => α * l
    | 2, 1 => 0
    | 2, 2 => gdContractFactor α μ lBar

theorem matrixG2_def (σ₁ σ₂ l lBar μ α β : ℝ) :
    matrixG2 σ₁ σ₂ l lBar μ α β =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => σ₁
        | 0, 1 => σ₁
        | 0, 2 => 0
        | 1, 0 => β * (1 + σ₂) + α * l * (1 + σ₁ + α * l)
        | 1, 1 => σ₂ + α * l
        | 1, 2 => (α * l) ^ 2
        | 2, 0 => α * l
        | 2, 1 => 0
        | 2, 2 => gdContractFactor α μ lBar := rfl

/-- Three-component error vector
$\mathbf{e} = (\|\mathbf{x} - \mathbf{1}\bar{\mathbf{x}}\|,
\|\mathbf{g} - \mathbf{1}\bar{\mathbf{g}}\|, \sqrt{n}\|\bar{\mathbf{x}} - x^*\|)^\top$. -/
@[expose, nolint defsWithUnderscore]
def errorVec {n m : ℕ} (xstar : EuclideanSpace ℝ (Fin m))
    (st : AgentState n m × AgentState n m) : Fin 3 → ℝ
  | 0 => ‖st.1 - consensusVec n (agentAvg st.1)‖
  | 1 => ‖st.2 - consensusVec n (agentAvg st.2)‖
  | 2 => Real.sqrt n * ‖agentAvg st.1 - xstar‖

theorem errorVec_zero_apply {n m : ℕ} (xstar : EuclideanSpace ℝ (Fin m))
    (st : AgentState n m × AgentState n m) :
    errorVec xstar st 0 = ‖st.1 - consensusVec n (agentAvg st.1)‖ := rfl

theorem errorVec_one_apply {n m : ℕ} (xstar : EuclideanSpace ℝ (Fin m))
    (st : AgentState n m × AgentState n m) :
    errorVec xstar st 1 = ‖st.2 - consensusVec n (agentAvg st.2)‖ := rfl

theorem errorVec_two_apply {n m : ℕ} (xstar : EuclideanSpace ℝ (Fin m))
    (st : AgentState n m × AgentState n m) :
    errorVec xstar st 2 = Real.sqrt n * ‖agentAvg st.1 - xstar‖ := rfl

/-- Upper bound $\frac{(1 - \sigma_1)(1 - \sigma_2)}{\sigma_1(1 + \sigma_2)}$ on $\beta$. -/
@[expose, nolint defsWithUnderscore]
def betaUpperBound (σ₁ σ₂ : ℝ) : ℝ :=
  ((1 - σ₁) * (1 - σ₂)) / (σ₁ * (1 + σ₂))

theorem betaUpperBound_def (σ₁ σ₂ : ℝ) :
    betaUpperBound σ₁ σ₂ = ((1 - σ₁) * (1 - σ₂)) / (σ₁ * (1 + σ₂)) := rfl

/-- Explicit step-size upper bound for CTA-UGT. -/
@[expose, nolint defsWithUnderscore]
def ctaAlphaUpperBound (σ₁ σ₂ l μ β : ℝ) : ℝ :=
  let a := l ^ 3 + μ * l ^ 2
  let b := 2 * μ * l
  let c := μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂))
  min ((1 - σ₂) / l) ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))

theorem ctaAlphaUpperBound_def (σ₁ σ₂ l μ β : ℝ) :
    ctaAlphaUpperBound σ₁ σ₂ l μ β =
      let a := l ^ 3 + μ * l ^ 2
      let b := 2 * μ * l
      let c := μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂))
      min ((1 - σ₂) / l) ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := rfl

/-- Explicit step-size upper bound for ATC-UGT. -/
@[expose, nolint defsWithUnderscore]
def atcAlphaUpperBound (σ₁ σ₂ l μ β : ℝ) : ℝ :=
  let a := σ₁ * (l ^ 3 + μ * l ^ 2)
  let b := (1 + σ₁ ^ 2) * μ * l
  let c := μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂))
  min ((1 - σ₂) / l) ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a))

theorem atcAlphaUpperBound_def (σ₁ σ₂ l μ β : ℝ) :
    atcAlphaUpperBound σ₁ σ₂ l μ β =
      let a := σ₁ * (l ^ 3 + μ * l ^ 2)
      let b := (1 + σ₁ ^ 2) * μ * l
      let c := μ * (β * σ₁ * (1 + σ₂) - (1 - σ₁) * (1 - σ₂))
      min ((1 - σ₂) / l) ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)) := rfl

end

end

end Papers.arxiv_2202_09804
