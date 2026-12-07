module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Rangarajan, Pan He, Jaemoon Lee,
   Tania Banerjee, Sanjay Ranka, "Expressing linear equality constraints in feedforward neural
   networks", arXiv:2211.04395 (v2), https://arxiv.org/abs/2211.04395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04395.ConstraintOptimality

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Multi-Class Logistic Regression Saddle-Point Lagrangian

This module formalizes Section 3.1 of `arXiv:2211.04395v2` (Multi-Class Logistic Regression,
MC-LR), together with its saddle-point optimality, constrained KL Bregman projection, and strong
duality characterizations:

1. **MC-LR negative log-likelihood and saddle-point Lagrangian**:
   The negative log-likelihood `mcLrNll`, the one-of-$K$ constrained saddle-point Lagrangian
   `mcLrLagrangian` (and multi-instance `mcLrTotalLagrangian`) with negative entropy
   $\psi(z) = z \log z - z$, and its specialization from `gensigLagrangian` for
   $\sigma = \phi = \exp$ (`mcLrLagrangian_eq_gensigLagrangian`).
2. **Primal maximization, dual convexity, and Lemma 1**:
   Primal maximization at $\boldsymbol{z}^* = \exp(W^T \boldsymbol{x} + \lambda \boldsymbol{e})$
   (`mcLrLagrangian_isMaxOn`, `mcLrLagrangian_isMaxOn_iff`) yielding the strictly convex dual
   `mcLrDualSingle` (`mcLrLagrangian_at_opt_z`, `strictConvexOn_mcLrDualSingle_lam`), and Lemma 1
   (`lemma1_mclr_elim_and_min`, `lemma1_mclr_total_elim_and_min`): minimizing over
   $\lambda \in \mathbb{R}$ uniquely achieves
   $\lambda^* = -\log \sum_k \exp((W^T \boldsymbol{x})_k)$ (`mcLrOptimalLam`), recovers the
   softmax predictor `softmaxPredictor W x` on the probability simplex, and yields
   `mcLrNll W x y + 1`.
3. **Saddle-point optimality and strong duality**:
   `(softmaxPredictor W x, mcLrOptimalLam W x)` forms a saddle point of `mcLrLagrangian W x y` on
   `sigRangeVec Real.exp K × ℝ` (`mcLrLagrangian_saddlePoint`), and under $\sum_k y_k = 1$
   minimizes the KL Bregman divergence over the positive simplex while achieving zero duality gap
   at `mcLrNll W x y + 1` (`mcLrLagrangian_strong_duality`).

All proofs rely exclusively on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_04395.mcLrNll`,
  `Papers.arxiv_2211_04395.mcLrLagrangian`,
  `Papers.arxiv_2211_04395.mcLrTotalLagrangian`,
  `Papers.arxiv_2211_04395.mcLrDualSingle`,
  `Papers.arxiv_2211_04395.mcLrTotalDual`,
  `Papers.arxiv_2211_04395.mcLrOptimalLam`,
  `Papers.arxiv_2211_04395.softmaxPredictor`.
- `Papers.arxiv_2211_04395.mcLrLagrangian_eq_gensigLagrangian`,
  `Papers.arxiv_2211_04395.mcLrLagrangian_isMaxOn`,
  `Papers.arxiv_2211_04395.mcLrLagrangian_isMaxOn_iff`,
  `Papers.arxiv_2211_04395.mcLrLagrangian_at_opt_z`,
  `Papers.arxiv_2211_04395.mcLrDualSingle_eq_singleLayerLoss_of_sum_eq_one`,
  `Papers.arxiv_2211_04395.mcLrTotalDual_eq_gensigTotalDual_of_sum_eq_one`,
  `Papers.arxiv_2211_04395.strictConvexOn_mcLrDualSingle_lam`,
  `Papers.arxiv_2211_04395.lemma1_mclr_elim_and_min`,
  `Papers.arxiv_2211_04395.mcLrTotalLagrangian_at_opt_z`,
  `Papers.arxiv_2211_04395.lemma1_mclr_total_elim_and_min`,
  `Papers.arxiv_2211_04395.mcLrLagrangian_saddlePoint`,
  `Papers.arxiv_2211_04395.mcLrLagrangian_strong_duality`.

## Source correspondence

- `arXiv:2211.04395v2`, Section 3.1:
  - Eq. : `mcLrNll`.
  - Eq. , :
    `mcLrTotalLagrangian`, `mcLrLagrangian`, `mcLrLagrangian_eq_gensigLagrangian`.
  - Eq. , : `mcLrDualSingle`,
    `mcLrTotalDual`, `mcLrLagrangian_at_opt_z`,
    `mcLrTotalDual_eq_gensigTotalDual_of_sum_eq_one`.
  - Lemma 1 : `mcLrLagrangian_isMaxOn`,
    `mcLrLagrangian_isMaxOn_iff`, `strictConvexOn_mcLrDualSingle_lam`, `mcLrOptimalLam`,
    `softmaxPredictor`, `lemma1_mclr_elim_and_min`, `mcLrTotalLagrangian_at_opt_z`,
    `lemma1_mclr_total_elim_and_min`.
  - Saddle-point and Bregman strong duality specialization: `mcLrLagrangian_saddlePoint`,
    `mcLrLagrangian_strong_duality`.
-/

public section

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2211_04395

section InnerDotHelpers

private lemma inner_eq_dot_left {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_toLp_left {m : ℕ} (v : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪WithLp.toLp 2 v, y⟫_ℝ = v ⬝ᵥ y.ofLp :=
  inner_eq_dot_left (WithLp.toLp 2 v) y

end InnerDotHelpers

/-! ### Section 3.1: Multi-Class Logistic Regression (MC-LR) Lagrangian -/

section MultiClassLogisticRegression

private lemma isGeneralizedSigmoid_exp : IsGeneralizedSigmoid Real.exp := by
  rw [isGeneralizedSigmoid_def]
  refine ⟨Real.differentiable_exp, fun u ↦ ?_⟩
  rw [(Real.hasDerivAt_exp u).deriv]
  exact Real.exp_pos u

private lemma isSigmoidIntegral_exp : IsSigmoidIntegral Real.exp Real.exp := by
  rw [isSigmoidIntegral_def]
  exact fun u ↦ Real.hasDerivAt_exp u

/-- Range characterization for `Real.exp`: `Set.range Real.exp = Set.Ioi 0`. -/
theorem range_exp_eq_Ioi : Set.range Real.exp = Set.Ioi (0 : ℝ) := by
  ext z
  simp only [Set.mem_range, Set.mem_Ioi]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Real.exp_pos u, fun hz ↦ ⟨Real.log z, Real.exp_log hz⟩⟩

/-- Vector range characterization for `Real.exp`: `sigRangeVec Real.exp K` is the positive
orthant `{z | ∀ k, 0 < z k}`. -/
theorem sigRangeVec_exp_eq (K : ℕ) :
    sigRangeVec Real.exp K = {z : EuclideanSpace ℝ (Fin K) | ∀ k : Fin K, 0 < z k} := by
  ext z
  simp only [mem_sigRangeVec_iff, range_exp_eq_Ioi, Set.mem_Ioi, Set.mem_ofPred_eq]

/-- For $z > 0$, `invSigmoid Real.exp z = Real.log z`. -/
theorem invSigmoid_exp_of_pos {z : ℝ} (hz : 0 < z) :
    invSigmoid Real.exp z = Real.log z := by
  have hmem : z ∈ Set.range Real.exp := by
    rw [range_exp_eq_Ioi]
    exact hz
  exact (invSigmoid_eq_iff_of_mem isGeneralizedSigmoid_exp hmem (Real.log z)).mpr (Real.exp_log hz)

/-- For $z > 0$, `genNegEntropy Real.exp Real.exp z = z * Real.log z - z`. -/
theorem genNegEntropy_exp_of_pos {z : ℝ} (hz : 0 < z) :
    genNegEntropy Real.exp Real.exp z = z * Real.log z - z := by
  rw [genNegEntropy_def, invSigmoid_exp_of_pos hz, Real.exp_log hz]

/-- Multi-class logistic regression negative log-likelihood:
$-\log \Pr(\boldsymbol{Y} = \boldsymbol{y} \mid W, \boldsymbol{x}) =
-\sum_{k=1}^K y_k (W^T \boldsymbol{x})_k + \log \sum_{k=1}^K \exp((W^T \boldsymbol{x})_k)$. -/
@[expose] noncomputable def mcLrNll {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ + Real.log (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k))

theorem mcLrNll_def {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) :
    mcLrNll W x y =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ + Real.log (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) :=
  rfl

/-- Single-instance multi-class logistic regression saddle-point Lagrangian:
$\mathcal{L}_{\mathrm{MC-LR}}(W, \boldsymbol{z}, \lambda) =
(\boldsymbol{z} - \boldsymbol{y})^T W^T \boldsymbol{x} -
\boldsymbol{e}^T \boldsymbol{\psi}(\boldsymbol{z}) +
\lambda(\boldsymbol{e}^T \boldsymbol{z} - 1)$. -/
@[expose] noncomputable def mcLrLagrangian {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y z : EuclideanSpace ℝ (Fin K)) (lam : ℝ) : ℝ :=
  (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec Real.exp Real.exp z +
    lam * ((∑ k : Fin K, z k) - 1)

theorem mcLrLagrangian_def {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y z : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    mcLrLagrangian W x y z lam =
      (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec Real.exp Real.exp z +
        lam * ((∑ k : Fin K, z k) - 1) :=
  rfl

/-- Multi-instance MC-LR saddle-point Lagrangian. -/
@[expose] noncomputable def mcLrTotalLagrangian {N J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y z : Fin N → EuclideanSpace ℝ (Fin K))
    (lam : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, mcLrLagrangian W (x n) (y n) (z n) (lam n)

theorem mcLrTotalLagrangian_def {N J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y z : Fin N → EuclideanSpace ℝ (Fin K))
    (lam : Fin N → ℝ) :
    mcLrTotalLagrangian W x y z lam =
      ∑ n : Fin N, mcLrLagrangian W (x n) (y n) (z n) (lam n) :=
  rfl

/-- Single-instance MC-LR dual objective after eliminating $\boldsymbol{z}$:
$R_{\mathrm{MC-LR}}(W, \lambda) = -\boldsymbol{y}^T W^T \boldsymbol{x} - \lambda +
\sum_{k=1}^K \exp((W^T \boldsymbol{x})_k + \lambda)$. -/
@[expose] noncomputable def mcLrDualSingle {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) (lam : ℝ) : ℝ :=
  -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - lam + ∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k + lam)

theorem mcLrDualSingle_def {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    mcLrDualSingle W x y lam =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - lam + ∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k + lam) :=
  rfl

/-- Multi-instance MC-LR dual objective. -/
@[expose] noncomputable def mcLrTotalDual {N J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (lam : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, mcLrDualSingle W (x n) (y n) (lam n)

theorem mcLrTotalDual_def {N J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (lam : Fin N → ℝ) :
    mcLrTotalDual W x y lam =
      ∑ n : Fin N, mcLrDualSingle W (x n) (y n) (lam n) :=
  rfl

/-- Optimal Lagrange multiplier $\lambda^*(W) = -\log \sum_{k=1}^K \exp((W^T \boldsymbol{x})_k)$
for MC-LR. -/
@[expose] noncomputable def mcLrOptimalLam {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) : ℝ :=
  -Real.log (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k))

theorem mcLrOptimalLam_def {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) :
    mcLrOptimalLam W x = -Real.log (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) :=
  rfl

/-- Softmax probability predictor
$\boldsymbol{z}^* = \mathrm{softmax}(W^T \boldsymbol{x}) \in \mathbb{R}^K$. -/
@[expose] noncomputable def softmaxPredictor {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ Real.exp ((Wᵀ *ᵥ x.ofLp) k) / ∑ j : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) j)

theorem softmaxPredictor_def {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) :
    softmaxPredictor W x =
      WithLp.toLp 2 fun k ↦
        Real.exp ((Wᵀ *ᵥ x.ofLp) k) / ∑ j : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) j) :=
  rfl

@[simp, grind =]
theorem softmaxPredictor_apply {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (k : Fin K) :
    softmaxPredictor W x k =
      Real.exp ((Wᵀ *ᵥ x.ofLp) k) / ∑ j : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) j) :=
  rfl

/-- Identification of `mcLrLagrangian` as the special case of `gensigLagrangian` with
$\sigma = \phi = \exp$, constraint matrix $A = \boldsymbol{e}^T \in \mathbb{R}^{1 \times K}$, and
right-hand side $\boldsymbol{b} = [1] \in \mathbb{R}^1$. -/
theorem mcLrLagrangian_eq_gensigLagrangian {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y z : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    mcLrLagrangian W x y z lam =
      gensigLagrangian Real.exp Real.exp W
        (Matrix.of fun (_ : Fin 1) (_ : Fin K) ↦ (1 : ℝ)) x y
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) z (WithLp.toLp 2 fun _ : Fin 1 ↦ lam) := by
  rw [mcLrLagrangian_def, gensigLagrangian_def]
  congr 1
  simp [dotProduct, mulVec]

/-- **Primal maximization in MC-LR**: for fixed $(W, \lambda)$,
$\boldsymbol{z}^* = \exp(W^T \boldsymbol{x} + \lambda \boldsymbol{e})$ globally maximizes
$\boldsymbol{z} \mapsto \mathcal{L}_{\mathrm{MC-LR}}(W, \boldsymbol{z}, \lambda)$ over the
positive orthant `sigRangeVec Real.exp K = {z | ∀ k, 0 < z k}`. -/
theorem mcLrLagrangian_isMaxOn {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    IsMaxOn (fun z ↦ mcLrLagrangian W x y z lam) (sigRangeVec Real.exp K)
      (sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ lam))) := by
  let A₁ : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let lam₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ lam
  have hfun : (fun z ↦ mcLrLagrangian W x y z lam) =
      fun z ↦ gensigLagrangian Real.exp Real.exp W A₁ x y b₁ z lam₁ := by
    ext z
    exact mcLrLagrangian_eq_gensigLagrangian W x y z lam
  have hlin : linearPredictor W A₁ x lam₁ =
      WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ lam) := by
    ext k
    simp [linearPredictor_apply, A₁, lam₁, mulVec, dotProduct]
  rw [hfun, ← hlin]
  exact gensigLagrangian_isMaxOn_sigVec isGeneralizedSigmoid_exp isSigmoidIntegral_exp
    W A₁ x y b₁ lam₁

/-- Uniqueness of the primal maximizer $\boldsymbol{z}^* = \exp(W^T \boldsymbol{x} + \lambda
\boldsymbol{e})$ for `mcLrLagrangian` on `sigRangeVec Real.exp K`. -/
theorem mcLrLagrangian_isMaxOn_iff {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) (lam : ℝ)
    {z : EuclideanSpace ℝ (Fin K)} (hz : z ∈ sigRangeVec Real.exp K) :
    IsMaxOn (fun w ↦ mcLrLagrangian W x y w lam) (sigRangeVec Real.exp K) z ↔
      z = sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ lam)) := by
  let A₁ : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let lam₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ lam
  have hfun : (fun w ↦ mcLrLagrangian W x y w lam) =
      fun w ↦ gensigLagrangian Real.exp Real.exp W A₁ x y b₁ w lam₁ := by
    ext w
    exact mcLrLagrangian_eq_gensigLagrangian W x y w lam
  have hlin : linearPredictor W A₁ x lam₁ =
      WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ lam) := by
    ext k
    simp [linearPredictor_apply, A₁, lam₁, mulVec, dotProduct]
  rw [hfun, ← hlin]
  exact gensigLagrangian_isMaxOn_iff isGeneralizedSigmoid_exp isSigmoidIntegral_exp
    W A₁ x y b₁ lam₁ hz

/-- **Elimination of $\boldsymbol{z}$ in MC-LR**: evaluating `mcLrLagrangian` at
$\boldsymbol{z}^* = \exp(W^T \boldsymbol{x} + \lambda \boldsymbol{e})$ yields
`mcLrDualSingle W x y lam`. -/
theorem mcLrLagrangian_at_opt_z {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    mcLrLagrangian W x y
        (sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ lam))) lam =
      mcLrDualSingle W x y lam := by
  let A₁ : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let lam₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ lam
  have hlin : linearPredictor W A₁ x lam₁ =
      WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ lam) := by
    ext k
    simp [linearPredictor_apply, A₁, lam₁, mulVec, dotProduct]
  rw [mcLrLagrangian_eq_gensigLagrangian, ← hlin,
    gensigLagrangian_at_sigVec isGeneralizedSigmoid_exp, mcLrDualSingle_def]
  have hb : ⟪b₁, lam₁⟫_ℝ = lam := by
    rw [inner_toLp_left]
    simp [lam₁, dotProduct]
  have hsum : ∑ k : Fin K, Real.exp (linearPredictor W A₁ x lam₁ k) =
      ∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k + lam) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hlin]
    rfl
  rw [hb, hsum]

/-- When $\sum_{k=1}^K y_k = 1$, `mcLrDualSingle` coincides with `singleLayerLoss Real.exp`. -/
theorem mcLrDualSingle_eq_singleLayerLoss_of_sum_eq_one {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (hy : ∑ k : Fin K, y k = 1) (lam : ℝ) :
    mcLrDualSingle W x y lam =
      singleLayerLoss Real.exp W (Matrix.of fun (_ : Fin 1) (_ : Fin K) ↦ (1 : ℝ)) x y
        (WithLp.toLp 2 fun _ : Fin 1 ↦ lam) := by
  let A₁ : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let lam₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ lam
  have hyb : A₁ *ᵥ y.ofLp = b₁.ofLp := by
    ext i
    fin_cases i
    simp [A₁, b₁, mulVec, dotProduct, hy]
  rw [singleLayerLoss_eq_split Real.exp W A₁ x y b₁ hyb lam₁, mcLrDualSingle_def]
  have hb : ⟪b₁, lam₁⟫_ℝ = lam := by
    rw [inner_toLp_left]
    simp [lam₁, dotProduct]
  have hsum : ∑ k : Fin K, Real.exp (linearPredictor W A₁ x lam₁ k) =
      ∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k + lam) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [linearPredictor_apply, A₁, lam₁, mulVec, dotProduct]
  rw [hb, hsum]

/-- Multi-instance equivalence: when $\sum_{k=1}^K y_{nk} = 1$ for all $n$,
`mcLrTotalDual` coincides with `gensigTotalDual Real.exp`. -/
theorem mcLrTotalDual_eq_gensigTotalDual_of_sum_eq_one {N J K : ℕ}
    (W : Matrix (Fin J) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (hy : ∀ n : Fin N, ∑ k : Fin K, y n k = 1)
    (lam : Fin N → ℝ) :
    mcLrTotalDual W x y lam =
      gensigTotalDual Real.exp W (Matrix.of fun (_ : Fin 1) (_ : Fin K) ↦ (1 : ℝ)) x y
        (fun n ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ lam n) := by
  rw [mcLrTotalDual_def, gensigTotalDual_def]
  exact Finset.sum_congr rfl fun n _ ↦
    mcLrDualSingle_eq_singleLayerLoss_of_sum_eq_one W (x n) (y n) (hy n) (lam n)

private lemma mcLrDualSingle_eq_factor {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    mcLrDualSingle W x y lam =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - lam +
        (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) * Real.exp lam := by
  rw [mcLrDualSingle_def, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Real.exp_add _ _

private lemma sum_exp_transpose_mulVec_pos {J K : ℕ} [NeZero K]
    (W : Matrix (Fin J) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J)) :
    0 < ∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma strictConvexOn_real_exp : StrictConvexOn ℝ univ Real.exp := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have hsc := (isSigmoidIntegral_exp.strictConvexOn_univ isGeneralizedSigmoid_exp).2
    (mem_univ x) (mem_univ y) hne ha hb hab
  simpa only [smul_eq_mul] using hsc

/-- **Strict convexity of the MC-LR dual objective in $\lambda$**: for $K \ge 1$,
$\lambda \mapsto R_{\mathrm{MC-LR}}(W, \lambda)$ is strictly convex on $\mathbb{R}$. -/
theorem strictConvexOn_mcLrDualSingle_lam {J K : ℕ} [NeZero K]
    (W : Matrix (Fin J) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) :
    StrictConvexOn ℝ univ (fun lam ↦ mcLrDualSingle W x y lam) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ hne a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [mcLrDualSingle_eq_factor, mcLrDualSingle_eq_factor, mcLrDualSingle_eq_factor]
  simp only [smul_eq_mul]
  have hS : 0 < ∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k) := sum_exp_transpose_mulVec_pos W x
  have hexp := strictConvexOn_real_exp.2 (mem_univ lam₁) (mem_univ lam₂) hne ha hb hab
  simp only [smul_eq_mul] at hexp
  have hmul : (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) * Real.exp (a * lam₁ + b * lam₂) <
      (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) * (a * Real.exp lam₁ + b * Real.exp lam₂) :=
    mul_lt_mul_of_pos_left hexp hS
  have hc : (a + b) * (-⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ) =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ := by
    rw [hab, one_mul]
  linarith

private lemma hasDerivAt_mcLrDualSingle_lam {J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    HasDerivAt (fun l ↦ mcLrDualSingle W x y l)
      (-1 + (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) * Real.exp lam) lam := by
  have hfun : (fun l ↦ mcLrDualSingle W x y l) =
      fun l ↦ (-⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - l) +
        (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) * Real.exp l := by
    ext l
    exact mcLrDualSingle_eq_factor W x y l
  rw [hfun]
  have h1 : HasDerivAt (fun l : ℝ ↦ -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - l) (-1) lam := by
    simpa using
      (hasDerivAt_const lam (-⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ)).fun_sub (hasDerivAt_id lam)
  have h2 : HasDerivAt (fun l : ℝ ↦ (∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) * Real.exp l)
      ((∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)) * Real.exp lam) lam :=
    (Real.hasDerivAt_exp lam).const_mul _
  exact h1.add h2

/-- **Elimination and dual minimization for MC-LR**: for $K \ge 1$, eliminating $\boldsymbol{z}$
via primal maximization and solving for $\lambda$ via dual minimization yields:
1. `mcLrOptimalLam W x` is the unique global minimizer of $\lambda \mapsto R_{\mathrm{MC-LR}}(W,
   \lambda)$ on $\mathbb{R}$;
2. at $\lambda^* = \mathrm{mcLrOptimalLam}\,W\,\boldsymbol{x}$, the primal maximizer
   $\boldsymbol{z}^* = \exp(W^T \boldsymbol{x} + \lambda^* \boldsymbol{e})$ equals
   `softmaxPredictor W x`, has strictly positive entries, and satisfies $\sum_{k=1}^K z^*_k = 1$;
3. $R_{\mathrm{MC-LR}}(W, \lambda^*) = \mathrm{mcLrNll}\,W\,\boldsymbol{x}\,\boldsymbol{y} + 1$.
-/
theorem lemma1_mclr_elim_and_min {J K : ℕ} [NeZero K]
    (W : Matrix (Fin J) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) :
    (IsMinOn (fun lam ↦ mcLrDualSingle W x y lam) univ (mcLrOptimalLam W x) ∧
      ∀ lam : ℝ, IsMinOn (fun l ↦ mcLrDualSingle W x y l) univ lam →
        lam = mcLrOptimalLam W x) ∧
    (sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ mcLrOptimalLam W x)) =
        softmaxPredictor W x ∧
      (∀ k : Fin K, 0 < softmaxPredictor W x k) ∧
      ∑ k : Fin K, softmaxPredictor W x k = 1) ∧
    mcLrDualSingle W x y (mcLrOptimalLam W x) = mcLrNll W x y + 1 := by
  let S : ℝ := ∑ k : Fin K, Real.exp ((Wᵀ *ᵥ x.ofLp) k)
  have hS : 0 < S := sum_exp_transpose_mulVec_pos W x
  have hexp_lam : Real.exp (mcLrOptimalLam W x) = S⁻¹ := by
    rw [mcLrOptimalLam_def, Real.exp_neg, Real.exp_log hS]
  have hmin : IsMinOn (fun lam ↦ mcLrDualSingle W x y lam) univ (mcLrOptimalLam W x) := by
    intro lam _
    change mcLrDualSingle W x y (mcLrOptimalLam W x) ≤ mcLrDualSingle W x y lam
    have hconv : ConvexOn ℝ univ (fun l ↦ mcLrDualSingle W x y l) :=
      (strictConvexOn_mcLrDualSingle_lam W x y).convexOn
    have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
      (fun l _ ↦ (hasDerivAt_mcLrDualSingle_lam W x y l).hasFDerivAt.hasFDerivWithinAt)).mp
      hconv lam (mem_univ lam) (mcLrOptimalLam W x) (mem_univ (mcLrOptimalLam W x))
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at htan
    change mcLrDualSingle W x y (mcLrOptimalLam W x) +
        (lam - mcLrOptimalLam W x) * (-1 + S * Real.exp (mcLrOptimalLam W x)) ≤
      mcLrDualSingle W x y lam at htan
    rw [hexp_lam, mul_inv_cancel₀ hS.ne'] at htan
    linarith
  have huniq : ∀ lam : ℝ, IsMinOn (fun l ↦ mcLrDualSingle W x y l) univ lam →
      lam = mcLrOptimalLam W x := by
    intro lam hlam
    by_contra hne
    have hsc := (strictConvexOn_mcLrDualSingle_lam W x y).2
      (mem_univ lam) (mem_univ (mcLrOptimalLam W x)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hle1 : mcLrDualSingle W x y lam ≤
        mcLrDualSingle W x y ((1 / 2 : ℝ) • lam + (1 / 2 : ℝ) • mcLrOptimalLam W x) :=
      hlam (mem_univ _)
    have heq : mcLrDualSingle W x y lam = mcLrDualSingle W x y (mcLrOptimalLam W x) :=
      le_antisymm (hlam (mem_univ _)) (hmin (mem_univ _))
    simp only [smul_eq_mul] at hsc hle1
    linarith
  have hz_eq :
      sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ mcLrOptimalLam W x)) =
        softmaxPredictor W x := by
    ext k
    simp only [sigVec_apply, Pi.add_apply, softmaxPredictor_apply, Real.exp_add, hexp_lam,
      div_eq_mul_inv, S]
  have hz_pos : ∀ k : Fin K, 0 < softmaxPredictor W x k := fun k ↦ by
    rw [softmaxPredictor_apply]
    exact div_pos (Real.exp_pos _) hS
  have hz_sum : ∑ k : Fin K, softmaxPredictor W x k = 1 := by
    simp only [softmaxPredictor_apply, ← Finset.sum_div]
    exact div_self hS.ne'
  have hval : mcLrDualSingle W x y (mcLrOptimalLam W x) = mcLrNll W x y + 1 := by
    rw [mcLrDualSingle_eq_factor, mcLrNll_def, hexp_lam, mul_inv_cancel₀ hS.ne',
      mcLrOptimalLam_def]
    ring
  exact ⟨⟨hmin, huniq⟩, ⟨hz_eq, hz_pos, hz_sum⟩, hval⟩

/-- Multi-instance elimination of $\boldsymbol{z}_n$ in MC-LR: evaluating `mcLrTotalLagrangian`
at $\boldsymbol{z}_n^* = \exp(W^T \boldsymbol{x}_n + \lambda_n \boldsymbol{e})$ yields
`mcLrTotalDual W x y lam`. -/
theorem mcLrTotalLagrangian_at_opt_z {N J K : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (lam : Fin N → ℝ) :
    mcLrTotalLagrangian W x y
        (fun n ↦ sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ (x n).ofLp + fun _ : Fin K ↦ lam n)))
        lam =
      mcLrTotalDual W x y lam := by
  rw [mcLrTotalLagrangian_def, mcLrTotalDual_def]
  exact Finset.sum_congr rfl fun n _ ↦ mcLrLagrangian_at_opt_z W (x n) (y n) (lam n)

/-- **Multi-instance elimination and dual minimization for MC-LR**: for $K \ge 1$, the multiplier
family $\lambda_n^*(W) = \mathrm{mcLrOptimalLam}\,W\,\boldsymbol{x}_n$ is the unique global
minimizer of `mcLrTotalDual W x y` on $\mathbb{R}^N$, and its minimum value equals
$\sum_{n=1}^N \mathrm{mcLrNll}\,W\,\boldsymbol{x}_n\,\boldsymbol{y}_n + N$. -/
theorem lemma1_mclr_total_elim_and_min {N J K : ℕ} [NeZero K]
    (W : Matrix (Fin J) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) :
    (IsMinOn (fun lam ↦ mcLrTotalDual W x y lam) univ (fun n ↦ mcLrOptimalLam W (x n)) ∧
      ∀ lam : Fin N → ℝ, IsMinOn (fun l ↦ mcLrTotalDual W x y l) univ lam →
        lam = fun n ↦ mcLrOptimalLam W (x n)) ∧
    mcLrTotalDual W x y (fun n ↦ mcLrOptimalLam W (x n)) =
      (∑ n : Fin N, mcLrNll W (x n) (y n)) + (N : ℝ) := by
  classical
  let lamStar : Fin N → ℝ := fun n ↦ mcLrOptimalLam W (x n)
  have hmin : IsMinOn (fun lam ↦ mcLrTotalDual W x y lam) univ lamStar := by
    intro lam _
    change mcLrTotalDual W x y lamStar ≤ mcLrTotalDual W x y lam
    rw [mcLrTotalDual_def, mcLrTotalDual_def]
    exact Finset.sum_le_sum fun n _ ↦
      (lemma1_mclr_elim_and_min W (x n) (y n)).1.1 (mem_univ (lam n))
  have huniq : ∀ lam : Fin N → ℝ, IsMinOn (fun l ↦ mcLrTotalDual W x y l) univ lam →
      lam = lamStar := by
    intro lam hlam
    ext n
    have hmin_n : IsMinOn (fun l ↦ mcLrDualSingle W (x n) (y n) l) univ (lam n) := by
      intro l _
      change mcLrDualSingle W (x n) (y n) (lam n) ≤ mcLrDualSingle W (x n) (y n) l
      have hle := hlam (mem_univ (Function.update lam n l))
      change mcLrTotalDual W x y lam ≤ mcLrTotalDual W x y (Function.update lam n l) at hle
      simp only [mcLrTotalDual_def] at hle
      have h1 : ∑ m : Fin N, mcLrDualSingle W (x m) (y m) (lam m) =
          mcLrDualSingle W (x n) (y n) (lam n) +
          ∑ m ∈ Finset.univ.erase n, mcLrDualSingle W (x m) (y m) (lam m) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)).symm
      have h2 : ∑ m : Fin N, mcLrDualSingle W (x m) (y m) (Function.update lam n l m) =
          mcLrDualSingle W (x n) (y n) l +
          ∑ m ∈ Finset.univ.erase n, mcLrDualSingle W (x m) (y m) (lam m) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      linarith
    exact (lemma1_mclr_elim_and_min W (x n) (y n)).1.2 (lam n) hmin_n
  have hval : mcLrTotalDual W x y lamStar = (∑ n : Fin N, mcLrNll W (x n) (y n)) + (N : ℝ) := by
    rw [mcLrTotalDual_def]
    have hterm : ∑ n : Fin N, mcLrDualSingle W (x n) (y n) (lamStar n) =
        ∑ n : Fin N, (mcLrNll W (x n) (y n) + 1) :=
      Finset.sum_congr rfl fun n _ ↦ (lemma1_mclr_elim_and_min W (x n) (y n)).2.2
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  exact ⟨⟨hmin, huniq⟩, hval⟩

/-- **Saddle-point optimality for `mcLrLagrangian`**: for $K \ge 1$, the pair
`(softmaxPredictor W x, mcLrOptimalLam W x)` lies on the positive simplex
`sigRangeVec Real.exp K` with $\sum_{k=1}^K z^*_k = 1$ and forms a saddle point of
`mcLrLagrangian W x y` on `sigRangeVec Real.exp K × ℝ`. -/
theorem mcLrLagrangian_saddlePoint {J K : ℕ} [NeZero K]
    (W : Matrix (Fin J) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) :
    softmaxPredictor W x ∈ sigRangeVec Real.exp K ∧
      ∑ k : Fin K, softmaxPredictor W x k = 1 ∧
      (∀ z ∈ sigRangeVec Real.exp K,
        mcLrLagrangian W x y z (mcLrOptimalLam W x) ≤
          mcLrLagrangian W x y (softmaxPredictor W x) (mcLrOptimalLam W x)) ∧
      (∀ lam : ℝ,
        mcLrLagrangian W x y (softmaxPredictor W x) (mcLrOptimalLam W x) ≤
          mcLrLagrangian W x y (softmaxPredictor W x) lam) := by
  obtain ⟨_, ⟨hz_eq, hz_pos, hz_sum⟩, _⟩ := lemma1_mclr_elim_and_min W x y
  have hz_mem : softmaxPredictor W x ∈ sigRangeVec Real.exp K := by
    rw [sigRangeVec_exp_eq]
    exact hz_pos
  refine ⟨hz_mem, hz_sum, fun z hz ↦ ?_, fun lam ↦ ?_⟩
  · have hmax := mcLrLagrangian_isMaxOn W x y (mcLrOptimalLam W x) hz
    rw [hz_eq] at hmax
    exact hmax
  · simp only [mcLrLagrangian_def, hz_sum, sub_self, mul_zero, add_zero, le_rfl]

/-- **Constrained KL Bregman projection and strong duality for MC-LR**: when $K \ge 1$ and
$\sum_{k=1}^K y_k = 1$, `softmaxPredictor W x` lies in the positive simplex
$S = \{ \boldsymbol{z} \in (\mathrm{range}\,\exp)^K \mid \sum_{k=1}^K z_k = 1 \}$, minimizes
the KL Bregman divergence
$B_{\mathrm{KL}}(\boldsymbol{z} \| \exp(W^T \boldsymbol{x}))$ over $S$, maximizes the reduced
primal objective over $S$, and achieves strong duality with `mcLrNll W x y + 1`. -/
theorem mcLrLagrangian_strong_duality {J K : ℕ} [NeZero K]
    (W : Matrix (Fin J) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (hy : ∑ k : Fin K, y k = 1) :
    let S : Set (EuclideanSpace ℝ (Fin K)) :=
      {z | z ∈ sigRangeVec Real.exp K ∧ ∑ k : Fin K, z k = 1}
    softmaxPredictor W x ∈ S ∧
      IsMinOn (fun z ↦ bregmanDivergence (genNegEntropyVec Real.exp Real.exp) z
        (sigVec Real.exp (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)))) S (softmaxPredictor W x) ∧
      IsMaxOn (fun z ↦ (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) -
        genNegEntropyVec Real.exp Real.exp z) S (softmaxPredictor W x) ∧
      (((softmaxPredictor W x).ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) -
        genNegEntropyVec Real.exp Real.exp (softmaxPredictor W x) = mcLrNll W x y + 1) ∧
      IsGreatest
        ((fun z : EuclideanSpace ℝ (Fin K) ↦
          (z.ofLp - y.ofLp) ⬝ᵥ (Wᵀ *ᵥ x.ofLp) - genNegEntropyVec Real.exp Real.exp z) '' S)
        (mcLrNll W x y + 1) ∧
      IsLeast (Set.range (fun l ↦ mcLrDualSingle W x y l)) (mcLrNll W x y + 1) := by
  intro S
  let A₁ : Matrix (Fin 1) (Fin K) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let lam₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ mcLrOptimalLam W x
  have hyb : A₁ *ᵥ y.ofLp = b₁.ofLp := by
    ext i
    fin_cases i
    simp [A₁, b₁, mulVec, dotProduct, hy]
  have hS_eq : {z : EuclideanSpace ℝ (Fin K) |
      z ∈ sigRangeVec Real.exp K ∧ A₁ *ᵥ z.ofLp = b₁.ofLp} = S := by
    ext z
    simp only [Set.mem_ofPred_eq, S]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro hAz
      have h0 := congrFun hAz 0
      simpa [A₁, b₁, mulVec, dotProduct] using h0
    · intro hsum
      ext i
      fin_cases i
      simpa [A₁, b₁, mulVec, dotProduct] using hsum
  obtain ⟨⟨hmin_lam, _⟩, ⟨hz_eq, _, _⟩, hval⟩ := lemma1_mclr_elim_and_min W x y
  have hlin : linearPredictor W A₁ x lam₁ =
      WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp + fun _ : Fin K ↦ mcLrOptimalLam W x) := by
    ext k
    simp [linearPredictor_apply, A₁, lam₁, mulVec, dotProduct]
  have hzStar_eq : sigVec Real.exp (linearPredictor W A₁ x lam₁) = softmaxPredictor W x := by
    rw [hlin, hz_eq]
  have hmin₁ : IsMinOn (fun l ↦ singleLayerLoss Real.exp W A₁ x y l) univ lam₁ := by
    intro l _
    change singleLayerLoss Real.exp W A₁ x y lam₁ ≤ singleLayerLoss Real.exp W A₁ x y l
    have hl_eq : l = WithLp.toLp 2 fun _ : Fin 1 ↦ l 0 := by
      ext i
      fin_cases i
      rfl
    rw [hl_eq, ← mcLrDualSingle_eq_singleLayerLoss_of_sum_eq_one W x y hy (mcLrOptimalLam W x),
      ← mcLrDualSingle_eq_singleLayerLoss_of_sum_eq_one W x y hy (l 0)]
    exact hmin_lam (mem_univ (l 0))
  have hloss_val : singleLayerLoss Real.exp W A₁ x y lam₁ = mcLrNll W x y + 1 := by
    rw [← mcLrDualSingle_eq_singleLayerLoss_of_sum_eq_one W x y hy (mcLrOptimalLam W x), hval]
  obtain ⟨hzStar_S, hminBreg, hmaxP⟩ :=
    bregmanDivVec_isMinOn_constraint isGeneralizedSigmoid_exp isSigmoidIntegral_exp
      W A₁ x y b₁ hyb hmin₁
  obtain ⟨hprimal_eq, hgreatest, _⟩ :=
    gensigLagrangian_strong_duality isGeneralizedSigmoid_exp isSigmoidIntegral_exp
      W A₁ x y b₁ hyb hmin₁
  rw [hS_eq, hzStar_eq] at hzStar_S hminBreg hmaxP
  rw [hzStar_eq, hloss_val] at hprimal_eq
  rw [hS_eq, hloss_val] at hgreatest
  refine ⟨hzStar_S, hminBreg, hmaxP, hprimal_eq, hgreatest, ⟨⟨mcLrOptimalLam W x, hval⟩, ?_⟩⟩
  rintro _ ⟨l, rfl⟩
  rw [← hval]
  exact hmin_lam (mem_univ l)

end MultiClassLogisticRegression

end Papers.arxiv_2211_04395
