module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Rangarajan, Pan He, Jaemoon Lee,
   Tania Banerjee, Sanjay Ranka, "Expressing linear equality constraints in feedforward neural
   networks", arXiv:2211.04395 (v1), https://arxiv.org/abs/2211.04395. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04395.ConstraintOptimality

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Difference of Squared $\ell_2$ Norms Saddle-Point Lagrangian

This module formalizes Section 3.2 of `arXiv:2211.04395v1`:

- Single- and multi-instance quadratic saddle-point Lagrangians (`l2Lagrangian`,
  `l2TotalLagrangian`), specialization from `gensigLagrangian` for $\sigma = \mathrm{id}$,
  $\phi(u) = u^2 / 2$, and primal maximization (`l2Lagrangian_isMaxOn_iff`).
- Primal elimination yielding `l2DualSingle` and `l2TotalDual`, quadratic/data-fitting forms,
  closed-form optimal multiplier `l2OptimalLam` and predictor `l2OptimalPredictor` via
  `l2RightInvMat` ($Q = A^T (A A^T)^{-1}$) and `l2ProjMat` ($P = I - A^T (A A^T)^{-1} A$),
  global dual optimality (`l2DualSingle_isMinOn_iff`, `l2TotalDual_isMinOn_iff`), saddle-point
  optimality (`l2Lagrangian_saddlePoint`), and strong duality (`l2Lagrangian_strong_duality`).
- Reduced weight objective (`l2DualSingle_at_optimal_lam`), single- and multi-instance Fréchet
  weight gradients (`l2ReducedWeightGrad`, `l2TotalReducedWeightGrad`), envelope derivatives, and
  Lemma 2 nullspace identities (`lemma2_l2_nullspace_weight_grad`,
  `lemma2_l2_total_nullspace_weight_grad`).

## Source correspondence

- `arXiv:2211.04395v1`, Section 3.2:
  - Eq. : `l2Lagrangian`, `l2TotalLagrangian`,
    `l2Lagrangian_eq_gensigLagrangian`, `l2Lagrangian_isMaxOn_iff`.
  - Eq. , , :
    `l2Lagrangian_elim_z`, `l2DualSingle`, `l2DualSingle_eq_norm_sq`,
    `l2DualSingle_eq_fit_of_constraint`, `l2TotalDual`, `l2TotalDual_eq_fit_of_constraint`.
  - Eq. , : `l2RightInvMat`, `l2ProjMat`,
    `l2OptimalLam`, `l2OptimalPredictor`, `l2DualSingle_isMinOn_iff`, `l2TotalDual_isMinOn_iff`,
    `l2OptimalPredictor_satisfies_constraint`, `l2DualSingle_at_optimal_lam`,
    `l2DualSingle_at_optimal_lam_eq_half_norm_sq`, `l2DualSingle_at_optimal_lam_nonneg`,
    `l2Lagrangian_saddlePoint`, `l2Lagrangian_strong_duality`.
  - Lemma 2: `l2ReducedWeightGrad`, `l2TotalReducedWeightGrad`,
    `hasFDerivAt_l2DualSingle_reduced_weights`, `hasFDerivAt_l2TotalDual_reduced_weights`,
    `hasFDerivAt_l2Lagrangian_at_optimal`, `hasFDerivAt_l2Lagrangian_weights_at_optimal`,
    `lemma2_l2_nullspace_weight_grad`, `lemma2_l2_total_nullspace_weight_grad`.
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
    ⟪WithLp.toLp 2 v, y⟫_ℝ = v ⬝ᵥ y.ofLp := inner_eq_dot_left (WithLp.toLp 2 v) y

private lemma inner_toLp_dot {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (v : Fin m → ℝ) :
    ⟪y, WithLp.toLp 2 v⟫_ℝ = y.ofLp ⬝ᵥ v := inner_eq_dot_left y (WithLp.toLp 2 v)

private lemma dot_transpose_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) : u ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

end InnerDotHelpers

/-! ### Difference of Squared $\ell_2$ Norms Lagrangian -/

section SquaredL2Lagrangian

/-- Single-instance difference of squared $\ell_2$ norms saddle-point Lagrangian:
$\mathcal{L}_{\ell_2}(W, \boldsymbol{z}, \boldsymbol{\lambda}) =
\frac{1}{2}\|\boldsymbol{y} - W^T \boldsymbol{x}\|_2^2 -
\frac{1}{2}\|\boldsymbol{z} - W^T \boldsymbol{x}\|_2^2 +
\boldsymbol{\lambda}^T (A\boldsymbol{z} - \boldsymbol{b})$. -/
@[expose] noncomputable def l2Lagrangian {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (z : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 -
    (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 +
    lam.ofLp ⬝ᵥ (A *ᵥ z.ofLp - b.ofLp)

theorem l2Lagrangian_def {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (z : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    l2Lagrangian W A x y b z lam =
      (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 +
        lam.ofLp ⬝ᵥ (A *ᵥ z.ofLp - b.ofLp) := rfl

/-- Multi-instance difference of squared $\ell_2$ norms saddle-point Lagrangian:
$\sum_{n=1}^N \mathcal{L}_{\ell_2}(W, \boldsymbol{z}_n, \boldsymbol{\lambda}_n)$. -/
@[expose] noncomputable def l2TotalLagrangian {N J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (z : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) : ℝ :=
  ∑ n : Fin N, l2Lagrangian W A (x n) (y n) (b n) (z n) (lam n)

theorem l2TotalLagrangian_def {N J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (z : Fin N → EuclideanSpace ℝ (Fin K)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    l2TotalLagrangian W A x y b z lam =
      ∑ n : Fin N, l2Lagrangian W A (x n) (y n) (b n) (z n) (lam n) := rfl

/-- Exact relation between `l2Lagrangian` and `gensigLagrangian` for $\sigma(u) = u$ and
$\phi(u) = u^2 / 2$:
$\mathcal{L}_{\ell_2}(W, \boldsymbol{z}, \boldsymbol{\lambda}) =
\mathcal{L}_{\mathrm{gensig}}(W, \boldsymbol{z}, \boldsymbol{\lambda}) +
\frac{1}{2}\|\boldsymbol{y}\|_2^2$. -/
theorem l2Lagrangian_eq_gensigLagrangian {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (z : EuclideanSpace ℝ (Fin K)) (lam : EuclideanSpace ℝ (Fin I)) :
    l2Lagrangian W A x y b z lam =
      gensigLagrangian id (fun u : ℝ ↦ u ^ 2 / 2) W A x y b z lam +
        genNegEntropyVec id (fun u : ℝ ↦ u ^ 2 / 2) y := by
  have hsig : sigVec (id : ℝ → ℝ) (WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)) =
      WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp) := by ext k; rfl
  have hdiff := bregmanDivVec_sub_at_sigVec_transpose_mulVec
    isGeneralizedSigmoid_id isSigmoidIntegral_half_sq W x y z
  rw [hsig, bregmanDivVec_l2_sub_eq] at hdiff
  rw [l2Lagrangian_def, gensigLagrangian_def, hdiff]; ring

/-- Primal maximization in $\mathcal{L}_{\ell_2}$: for fixed $(W, \boldsymbol{\lambda})$,
$\boldsymbol{z}^* = W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}$ is the unique global
maximizer of $\boldsymbol{z} \mapsto \mathcal{L}_{\ell_2}(W, \boldsymbol{z},
\boldsymbol{\lambda})$ on $\mathbb{R}^K$. -/
theorem l2Lagrangian_isMaxOn_iff {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (lam : EuclideanSpace ℝ (Fin I)) (z : EuclideanSpace ℝ (Fin K)) :
    IsMaxOn (fun w ↦ l2Lagrangian W A x y b w lam) Set.univ z ↔
      z = linearPredictor W A x lam := by
  have hrange : sigRangeVec (id : ℝ → ℝ) K = Set.univ := by ext w; simp [sigRangeVec_def]
  have hz_mem : z ∈ sigRangeVec (id : ℝ → ℝ) K := fun k ↦ ⟨z k, rfl⟩
  have hsig : sigVec (id : ℝ → ℝ) (linearPredictor W A x lam) = linearPredictor W A x lam := by
    ext k; rfl
  have hiff := gensigLagrangian_isMaxOn_iff isGeneralizedSigmoid_id isSigmoidIntegral_half_sq
    W A x y b lam hz_mem
  rw [hrange, hsig] at hiff
  refine Iff.trans ?_ hiff
  constructor
  · intro hmax w hw
    have hle := hmax hw
    change l2Lagrangian W A x y b w lam ≤ l2Lagrangian W A x y b z lam at hle
    rw [l2Lagrangian_eq_gensigLagrangian, l2Lagrangian_eq_gensigLagrangian] at hle
    exact le_of_add_le_add_right hle
  · intro hmax w hw
    have hle := hmax hw
    change gensigLagrangian id (fun u : ℝ ↦ u ^ 2 / 2) W A x y b w lam ≤
      gensigLagrangian id (fun u : ℝ ↦ u ^ 2 / 2) W A x y b z lam at hle
    change l2Lagrangian W A x y b w lam ≤ l2Lagrangian W A x y b z lam
    rw [l2Lagrangian_eq_gensigLagrangian, l2Lagrangian_eq_gensigLagrangian]
    exact add_le_add_left hle (genNegEntropyVec id (fun u : ℝ ↦ u ^ 2 / 2) y)

/-- Single-instance $\ell_2$ dual objective after eliminating $\boldsymbol{z}$:
$R_{\ell_2}(W, \boldsymbol{\lambda}) =
\frac{1}{2}\|\boldsymbol{y} - W^T \boldsymbol{x}\|_2^2 +
\frac{1}{2}\boldsymbol{\lambda}^T A A^T \boldsymbol{\lambda} +
\boldsymbol{\lambda}^T A W^T \boldsymbol{x} - \boldsymbol{\lambda}^T \boldsymbol{b}$. -/
@[expose] noncomputable def l2DualSingle {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (lam : EuclideanSpace ℝ (Fin I)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 +
    (1 / 2 : ℝ) * (lam.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ lam.ofLp)) +
    lam.ofLp ⬝ᵥ (A *ᵥ (Wᵀ *ᵥ x.ofLp)) - lam.ofLp ⬝ᵥ b.ofLp

theorem l2DualSingle_def {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (lam : EuclideanSpace ℝ (Fin I)) :
    l2DualSingle W A x y b lam =
      (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 +
        (1 / 2 : ℝ) * (lam.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ lam.ofLp)) +
        lam.ofLp ⬝ᵥ (A *ᵥ (Wᵀ *ᵥ x.ofLp)) - lam.ofLp ⬝ᵥ b.ofLp := rfl

/-- Multi-instance $\ell_2$ dual objective:
$E_{\ell_2}^{(\mathrm{total})}(W, \{\boldsymbol{\lambda}_n\}) =
\sum_{n=1}^N R_{\ell_2}(W, \boldsymbol{\lambda}_n)$. -/
@[expose] noncomputable def l2TotalDual {N J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (lam : Fin N → EuclideanSpace ℝ (Fin I)) : ℝ :=
  ∑ n : Fin N, l2DualSingle W A (x n) (y n) (b n) (lam n)

theorem l2TotalDual_def {N J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    l2TotalDual W A x y b lam =
      ∑ n : Fin N, l2DualSingle W A (x n) (y n) (b n) (lam n) := rfl

/-- Right-inverse matrix $Q = A^T (A A^T)^{-1} \in \mathbb{R}^{K \times I}$ for full-row-rank
constraints $A \in \mathbb{R}^{I \times K}$. -/
@[expose] noncomputable def l2RightInvMat {I K : ℕ} (A : Matrix (Fin I) (Fin K) ℝ) :
    Matrix (Fin K) (Fin I) ℝ := Aᵀ * (A * Aᵀ)⁻¹

theorem l2RightInvMat_def {I K : ℕ} (A : Matrix (Fin I) (Fin K) ℝ) :
    l2RightInvMat A = Aᵀ * (A * Aᵀ)⁻¹ := rfl

@[simp, grind =]
theorem l2RightInvMat_apply {I K : ℕ} (A : Matrix (Fin I) (Fin K) ℝ) (k : Fin K) (i : Fin I) :
    l2RightInvMat A k i = (Aᵀ * (A * Aᵀ)⁻¹) k i := rfl

/-- Orthogonal projector $P = I - A^T (A A^T)^{-1} A \in \mathbb{R}^{K \times K}$ onto
$\ker A$. -/
@[expose] noncomputable def l2ProjMat {I K : ℕ} (A : Matrix (Fin I) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ := 1 - Aᵀ * (A * Aᵀ)⁻¹ * A

theorem l2ProjMat_def {I K : ℕ} (A : Matrix (Fin I) (Fin K) ℝ) :
    l2ProjMat A = 1 - Aᵀ * (A * Aᵀ)⁻¹ * A := rfl

@[simp, grind =]
theorem l2ProjMat_apply {I K : ℕ} (A : Matrix (Fin I) (Fin K) ℝ) (k₁ k₂ : Fin K) :
    l2ProjMat A k₁ k₂ = (1 : Matrix (Fin K) (Fin K) ℝ) k₁ k₂ - (Aᵀ * (A * Aᵀ)⁻¹ * A) k₁ k₂ := rfl

/-- Closed-form optimal Lagrange multiplier
$\boldsymbol{\lambda}^*(W) = (AA^T)^{-1}(\boldsymbol{b} - A W^T \boldsymbol{x})$. -/
@[expose] noncomputable def l2OptimalLam {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (b : EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) : EuclideanSpace ℝ (Fin I) :=
  WithLp.toLp 2 ((A * Aᵀ)⁻¹ *ᵥ (b.ofLp - A *ᵥ (Wᵀ *ᵥ x.ofLp)))

theorem l2OptimalLam_def {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (b : EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) :
    l2OptimalLam A x b W = WithLp.toLp 2 ((A * Aᵀ)⁻¹ *ᵥ (b.ofLp - A *ᵥ (Wᵀ *ᵥ x.ofLp))) := rfl

@[simp, grind =]
theorem l2OptimalLam_apply {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (b : EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) (i : Fin I) :
    l2OptimalLam A x b W i = ((A * Aᵀ)⁻¹ *ᵥ (b.ofLp - A *ᵥ (Wᵀ *ᵥ x.ofLp))) i := rfl

/-- Closed-form constraint-satisfying predictor
$\boldsymbol{z}^*(W) = P W^T \boldsymbol{x} + Q \boldsymbol{b}$. -/
@[expose] noncomputable def l2OptimalPredictor {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (b : EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp) + l2RightInvMat A *ᵥ b.ofLp)

theorem l2OptimalPredictor_def {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (b : EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) :
    l2OptimalPredictor A x b W =
      WithLp.toLp 2 (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp) + l2RightInvMat A *ᵥ b.ofLp) := rfl

@[simp, grind =]
theorem l2OptimalPredictor_apply {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (b : EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) (k : Fin K) :
    l2OptimalPredictor A x b W k =
      (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k + (l2RightInvMat A *ᵥ b.ofLp) k := rfl

/-- Weight gradient matrix $\nabla_W R_{\ell_2}(W, \boldsymbol{\lambda}(W)) \in
\mathbb{R}^{J \times K}$ with entries
$x_j (-y_k + (Q\boldsymbol{b})_k + (P W^T \boldsymbol{x})_k)$, so that
$(\nabla_W R_{\ell_2})^T = [-\boldsymbol{y} + Q\boldsymbol{b} + P W^T \boldsymbol{x}]
\boldsymbol{x}^T$. -/
@[expose] noncomputable def l2ReducedWeightGrad {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (W : Matrix (Fin J) (Fin K) ℝ) :
    Matrix (Fin J) (Fin K) ℝ :=
  Matrix.of fun j k ↦
    x j * (-y k + (l2RightInvMat A *ᵥ b.ofLp) k + (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k)

theorem l2ReducedWeightGrad_def {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (W : Matrix (Fin J) (Fin K) ℝ) :
    l2ReducedWeightGrad A x y b W =
      Matrix.of fun j k ↦
        x j * (-y k + (l2RightInvMat A *ᵥ b.ofLp) k + (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k) := rfl

@[simp, grind =]
theorem l2ReducedWeightGrad_apply {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (W : Matrix (Fin J) (Fin K) ℝ)
    (j : Fin J) (k : Fin K) :
    l2ReducedWeightGrad A x y b W j k =
      x j * (-y k + (l2RightInvMat A *ᵥ b.ofLp) k + (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k) := rfl

/-- Multi-instance reduced weight gradient matrix
$\nabla_W E_{\ell_2}^{(\mathrm{total})}(W, \{\boldsymbol{\lambda}_n^*(W)\}) =
\sum_{n=1}^N \nabla_W R_{\ell_2}(W, \boldsymbol{\lambda}_n^*(W)) \in
\mathbb{R}^{J \times K}$. -/
@[expose] noncomputable def l2TotalReducedWeightGrad {N J K I : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) : Matrix (Fin J) (Fin K) ℝ :=
  ∑ n : Fin N, l2ReducedWeightGrad A (x n) (y n) (b n) W

theorem l2TotalReducedWeightGrad_def {N J K I : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) :
    l2TotalReducedWeightGrad A x y b W =
      ∑ n : Fin N, l2ReducedWeightGrad A (x n) (y n) (b n) W := rfl

@[simp, grind =]
theorem l2TotalReducedWeightGrad_apply {N J K I : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) (j : Fin J) (k : Fin K) :
    l2TotalReducedWeightGrad A x y b W j k =
      ∑ n : Fin N, l2ReducedWeightGrad A (x n) (y n) (b n) W j k := by
  rw [l2TotalReducedWeightGrad_def, Matrix.sum_apply]

/-- Right-inverse identity $A Q = I$. -/
theorem l2RightInvMat_mul_left {I K : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) : A * l2RightInvMat A = 1 := by
  rw [l2RightInvMat_def, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (A * Aᵀ) (((A * Aᵀ).isUnit_iff_isUnit_det).mp hA)

/-- Annihilation identity $A P = O$. -/
theorem mul_l2ProjMat_eq_zero {I K : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) : A * l2ProjMat A = 0 := by
  rw [l2ProjMat_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← l2RightInvMat_def,
    l2RightInvMat_mul_left hA, Matrix.one_mul, sub_self]

/-- Orthogonality $P Q = O$. -/
theorem l2ProjMat_mul_rightInv {I K : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) : l2ProjMat A * l2RightInvMat A = 0 := by
  rw [l2ProjMat_def, Matrix.sub_mul, Matrix.one_mul, ← l2RightInvMat_def,
    Matrix.mul_assoc, l2RightInvMat_mul_left hA, Matrix.mul_one, sub_self]

/-- Idempotence $P^2 = P$. -/
theorem l2ProjMat_idempotent {I K : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) : l2ProjMat A * l2ProjMat A = l2ProjMat A := by
  conv_lhs => arg 2; rw [l2ProjMat_def]
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← l2RightInvMat_def,
    l2ProjMat_mul_rightInv hA, Matrix.zero_mul, sub_zero]

/-- Symmetry $P^T = P$. -/
theorem l2ProjMat_transpose {I K : ℕ} (A : Matrix (Fin I) (Fin K) ℝ) :
    (l2ProjMat A)ᵀ = l2ProjMat A := by
  have hsymm : (A * Aᵀ)ᵀ = A * Aᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [l2ProjMat_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hsymm, Matrix.mul_assoc]

/-- Elimination of $\boldsymbol{z}$ in $\mathcal{L}_{\ell_2}$: evaluating `l2Lagrangian` at
$\boldsymbol{z} = W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}$ (`linearPredictor W A x lam`)
yields `l2DualSingle W A x y b lam`. -/
theorem l2Lagrangian_elim_z {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (lam : EuclideanSpace ℝ (Fin I)) :
    l2Lagrangian W A x y b (linearPredictor W A x lam) lam = l2DualSingle W A x y b lam := by
  rw [l2Lagrangian_def, l2DualSingle_def]
  have hdiff : linearPredictor W A x lam - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp) =
      WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp) := by
    ext k; simp [linearPredictor_apply, mulVec, dotProduct]
  have hnorm : ‖linearPredictor W A x lam - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 =
      lam.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ lam.ofLp) := by
    rw [hdiff, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [sq]
    change (Aᵀ *ᵥ lam.ofLp) ⬝ᵥ (Aᵀ *ᵥ lam.ofLp) = lam.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ lam.ofLp)
    rw [dot_transpose_mulVec, Matrix.mulVec_mulVec lam.ofLp A Aᵀ]
  have hcon : lam.ofLp ⬝ᵥ (A *ᵥ (linearPredictor W A x lam).ofLp - b.ofLp) =
      lam.ofLp ⬝ᵥ (A *ᵥ (Wᵀ *ᵥ x.ofLp)) + lam.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ lam.ofLp) -
        lam.ofLp ⬝ᵥ b.ofLp := by
    have hlin : A *ᵥ (linearPredictor W A x lam).ofLp =
        A *ᵥ (Wᵀ *ᵥ x.ofLp) + (A * Aᵀ) *ᵥ lam.ofLp := by
      rw [linearPredictor_def, mulVec_add, Matrix.mulVec_mulVec lam.ofLp A Aᵀ]
    rw [hlin, dotProduct_sub, dotProduct_add]
  rw [hnorm, hcon]; ring

/-- Quadratic-norm form of `l2DualSingle`:
$R_{\ell_2}(W, \boldsymbol{\lambda}) = -\boldsymbol{y}^T W^T \boldsymbol{x} -
\boldsymbol{b}^T \boldsymbol{\lambda} +
\frac{1}{2}\|W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}\|_2^2 +
\frac{1}{2}\|\boldsymbol{y}\|_2^2$. -/
theorem l2DualSingle_eq_norm_sq {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (lam : EuclideanSpace ℝ (Fin I)) :
    l2DualSingle W A x y b lam =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ - ⟪b, lam⟫_ℝ +
        (1 / 2 : ℝ) * ‖linearPredictor W A x lam‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [l2DualSingle_def, linearPredictor_eq_add, norm_sub_sq_real, norm_add_sq_real,
    inner_eq_dot_left b lam, dotProduct_comm b.ofLp lam.ofLp]
  have hcross : ⟪WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp), WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)⟫_ℝ =
      lam.ofLp ⬝ᵥ (A *ᵥ (Wᵀ *ᵥ x.ofLp)) := by
    rw [inner_eq_dot_left, dot_transpose_mulVec]
  have hquad : ‖WithLp.toLp 2 (Aᵀ *ᵥ lam.ofLp)‖ ^ 2 = lam.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ lam.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [sq]
    change (Aᵀ *ᵥ lam.ofLp) ⬝ᵥ (Aᵀ *ᵥ lam.ofLp) = lam.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ lam.ofLp)
    rw [dot_transpose_mulVec, Matrix.mulVec_mulVec lam.ofLp A Aᵀ]
  rw [hcross, hquad]; ring

/-- Data-fitting form of `l2DualSingle` under the target constraint $A\boldsymbol{y} =
\boldsymbol{b}$:
$R_{\ell_2}(W, \boldsymbol{\lambda}) = -\boldsymbol{y}^T \boldsymbol{z} +
\frac{1}{2}\|\boldsymbol{z}\|_2^2 + \frac{1}{2}\|\boldsymbol{y}\|_2^2$
where $\boldsymbol{z} = W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}$. -/
theorem l2DualSingle_eq_fit_of_constraint {J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : EuclideanSpace ℝ (Fin J))
    (y : EuclideanSpace ℝ (Fin K)) (b : EuclideanSpace ℝ (Fin I))
    (hyb : A *ᵥ y.ofLp = b.ofLp) (lam : EuclideanSpace ℝ (Fin I)) :
    l2DualSingle W A x y b lam =
      -⟪y, linearPredictor W A x lam⟫_ℝ +
        (1 / 2 : ℝ) * ‖linearPredictor W A x lam‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  rw [l2DualSingle_eq_norm_sq]
  have hinner : ⟪y, linearPredictor W A x lam⟫_ℝ =
      ⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ + ⟪b, lam⟫_ℝ := by
    rw [linearPredictor_eq_add, inner_add_right]
    congr 1
    rw [inner_toLp_dot, inner_eq_dot_left, dot_transpose_mulVec, hyb, dotProduct_comm]
  linarith

/-- Multi-instance data-fitting form of `l2TotalDual`: when $A\boldsymbol{y}_n = \boldsymbol{b}_n$
for all $n$,
$E_{\ell_2}^{(\mathrm{total})}(W, \{\boldsymbol{\lambda}_n\}) =
\sum_{n=1}^N \left(-\boldsymbol{y}_n^T \boldsymbol{z}_n +
\frac{1}{2}\|\boldsymbol{z}_n\|_2^2 + \frac{1}{2}\|\boldsymbol{y}_n\|_2^2\right)$. -/
theorem l2TotalDual_eq_fit_of_constraint {N J K I : ℕ} (W : Matrix (Fin J) (Fin K) ℝ)
    (A : Matrix (Fin I) (Fin K) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin J))
    (y : Fin N → EuclideanSpace ℝ (Fin K)) (b : Fin N → EuclideanSpace ℝ (Fin I))
    (hyb : ∀ n : Fin N, A *ᵥ (y n).ofLp = (b n).ofLp)
    (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    l2TotalDual W A x y b lam =
      ∑ n : Fin N,
        (-⟪y n, linearPredictor W A (x n) (lam n)⟫_ℝ +
          (1 / 2 : ℝ) * ‖linearPredictor W A (x n) (lam n)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖y n‖ ^ 2) := by
  rw [l2TotalDual_def]
  exact Finset.sum_congr rfl fun n _ ↦
    l2DualSingle_eq_fit_of_constraint W A (x n) (y n) (b n) (hyb n) (lam n)

/-- Relation between `linearPredictor` at `l2OptimalLam` and `l2OptimalPredictor`:
$W^T \boldsymbol{x} + A^T \boldsymbol{\lambda}^*(W) = P W^T \boldsymbol{x} + Q \boldsymbol{b}$. -/
theorem linearPredictor_l2OptimalLam {J K I : ℕ} (A : Matrix (Fin I) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (b : EuclideanSpace ℝ (Fin I))
    (W : Matrix (Fin J) (Fin K) ℝ) :
    linearPredictor W A x (l2OptimalLam A x b W) = l2OptimalPredictor A x b W := by
  ext k
  have hvec : Wᵀ *ᵥ x.ofLp + Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ (b.ofLp - A *ᵥ (Wᵀ *ᵥ x.ofLp))) =
      l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp) + l2RightInvMat A *ᵥ b.ofLp := by
    rw [Matrix.mulVec_mulVec, ← l2RightInvMat_def, mulVec_sub, Matrix.mulVec_mulVec,
      l2ProjMat_def, ← l2RightInvMat_def, sub_mulVec, one_mulVec]
    abel
  have hk := congrFun hvec k
  simpa [linearPredictor_def, l2OptimalLam_def, l2OptimalPredictor_def] using hk

/-- Constraint satisfaction for `l2OptimalPredictor`:
$A \boldsymbol{z}^*(W) = \boldsymbol{b}$ whenever $A A^T$ is invertible. -/
theorem l2OptimalPredictor_satisfies_constraint {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (x : EuclideanSpace ℝ (Fin J))
    (b : EuclideanSpace ℝ (Fin I)) (W : Matrix (Fin J) (Fin K) ℝ) :
    A *ᵥ (l2OptimalPredictor A x b W).ofLp = b.ofLp := by
  rw [l2OptimalPredictor_def, mulVec_add,
    Matrix.mulVec_mulVec (Wᵀ *ᵥ x.ofLp) A (l2ProjMat A),
    Matrix.mulVec_mulVec b.ofLp A (l2RightInvMat A),
    mul_l2ProjMat_eq_zero hA, l2RightInvMat_mul_left hA, zero_mulVec, one_mulVec, zero_add]

private lemma l2DualSingle_eq_optimal_add_sq {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (l : EuclideanSpace ℝ (Fin I)) :
    l2DualSingle W A x y b l =
      l2DualSingle W A x y b (l2OptimalLam A x b W) +
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (Aᵀ *ᵥ (l - l2OptimalLam A x b W).ofLp)‖ ^ 2 := by
  set lamStar := l2OptimalLam A x b W
  set zStar := l2OptimalPredictor A x b W
  set d := l - lamStar
  have hpred : linearPredictor W A x l = zStar + WithLp.toLp 2 (Aᵀ *ᵥ d.ofLp) := by
    dsimp only [zStar, d, lamStar]
    rw [← linearPredictor_l2OptimalLam A x b W]
    ext k
    simp only [linearPredictor_apply, PiLp.add_apply, PiLp.sub_apply, mulVec, dotProduct,
      Matrix.transpose_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hcross : ⟪zStar, WithLp.toLp 2 (Aᵀ *ᵥ d.ofLp)⟫_ℝ = ⟪b, d⟫_ℝ := by
    rw [inner_toLp_dot, inner_eq_dot_left, dot_transpose_mulVec,
      l2OptimalPredictor_satisfies_constraint hA x b W, dotProduct_comm]
  have hnorm : ‖linearPredictor W A x l‖ ^ 2 =
      ‖zStar‖ ^ 2 + 2 * (⟪b, l⟫_ℝ - ⟪b, lamStar⟫_ℝ) +
        ‖WithLp.toLp 2 (Aᵀ *ᵥ d.ofLp)‖ ^ 2 := by
    rw [hpred, norm_add_sq_real, hcross, inner_sub_right]
  rw [l2DualSingle_eq_norm_sq W A x y b l, l2DualSingle_eq_norm_sq W A x y b lamStar,
    linearPredictor_l2OptimalLam, hnorm]
  ring

/-- Global dual optimality in $\mathcal{L}_{\ell_2}$: when $A A^T$ is invertible,
$\boldsymbol{\lambda}^*(W) = (AA^T)^{-1}(\boldsymbol{b} - A W^T \boldsymbol{x})$ is the unique
global minimizer of $\boldsymbol{\lambda} \mapsto R_{\ell_2}(W, \boldsymbol{\lambda})$ on
$\mathbb{R}^I$. -/
theorem l2DualSingle_isMinOn_iff {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (lam : EuclideanSpace ℝ (Fin I)) :
    IsMinOn (fun l ↦ l2DualSingle W A x y b l) Set.univ lam ↔
      lam = l2OptimalLam A x b W := by
  constructor
  · intro hmin
    have hle := hmin (mem_univ (l2OptimalLam A x b W))
    change l2DualSingle W A x y b lam ≤ l2DualSingle W A x y b (l2OptimalLam A x b W) at hle
    rw [l2DualSingle_eq_optimal_add_sq hA W x y b lam] at hle
    have hnonneg : 0 ≤ (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 (Aᵀ *ᵥ (lam - l2OptimalLam A x b W).ofLp)‖ ^ 2 := by
      positivity
    have hsq0 : ‖WithLp.toLp 2 (Aᵀ *ᵥ (lam - l2OptimalLam A x b W).ofLp)‖ ^ 2 = 0 := by
      linarith
    have hAt0 : Aᵀ *ᵥ (lam - l2OptimalLam A x b W).ofLp = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hAAt0 : (A * Aᵀ) *ᵥ (lam - l2OptimalLam A x b W).ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hAt0, mulVec_zero]
    have hd0 : (lam - l2OptimalLam A x b W).ofLp = 0 := by
      calc
        (lam - l2OptimalLam A x b W).ofLp
          = (1 : Matrix (Fin I) (Fin I) ℝ) *ᵥ (lam - l2OptimalLam A x b W).ofLp :=
            (one_mulVec _).symm
        _ = ((A * Aᵀ)⁻¹ * (A * Aᵀ)) *ᵥ (lam - l2OptimalLam A x b W).ofLp := by
            rw [Matrix.nonsing_inv_mul (A * Aᵀ) (((A * Aᵀ).isUnit_iff_isUnit_det).mp hA)]
        _ = (A * Aᵀ)⁻¹ *ᵥ ((A * Aᵀ) *ᵥ (lam - l2OptimalLam A x b W).ofLp) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hAAt0, mulVec_zero]
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hd0)
  · rintro rfl l _
    change l2DualSingle W A x y b (l2OptimalLam A x b W) ≤ l2DualSingle W A x y b l
    rw [l2DualSingle_eq_optimal_add_sq hA W x y b l]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) *
        ‖WithLp.toLp 2 (Aᵀ *ᵥ (l - l2OptimalLam A x b W).ofLp)‖ ^ 2 := by
      positivity
    linarith

/-- Multi-instance global dual optimality for `l2TotalDual`: when $A A^T$ is invertible,
`fun n ↦ l2OptimalLam A (x n) (b n) W` is the unique global minimizer of
`fun l ↦ l2TotalDual W A x y b l` on `Set.univ`. -/
theorem l2TotalDual_isMinOn_iff {N J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I)) (lam : Fin N → EuclideanSpace ℝ (Fin I)) :
    IsMinOn (fun l ↦ l2TotalDual W A x y b l) univ lam ↔
      lam = fun n ↦ l2OptimalLam A (x n) (b n) W := by
  classical
  constructor
  · intro hmin
    funext n
    refine (l2DualSingle_isMinOn_iff hA W (x n) (y n) (b n) (lam n)).mp fun l _ ↦ ?_
    have hle : l2TotalDual W A x y b lam ≤ l2TotalDual W A x y b (Function.update lam n l) :=
      hmin (mem_univ (Function.update lam n l))
    rw [l2TotalDual_def, l2TotalDual_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ n),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ n),
      Function.update_self] at hle
    have hrest :
        ∑ m ∈ Finset.univ.erase n, l2DualSingle W A (x m) (y m) (b m) (Function.update lam n l m) =
          ∑ m ∈ Finset.univ.erase n, l2DualSingle W A (x m) (y m) (b m) (lam m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [hrest] at hle
    exact le_of_add_le_add_right hle
  · rintro rfl l _
    change l2TotalDual W A x y b (fun n ↦ l2OptimalLam A (x n) (b n) W) ≤ l2TotalDual W A x y b l
    rw [l2TotalDual_def, l2TotalDual_def]
    exact Finset.sum_le_sum fun n _ ↦
      (l2DualSingle_isMinOn_iff hA W (x n) (y n) (b n) (l2OptimalLam A (x n) (b n) W)).mpr rfl
        (mem_univ (l n))

/-- Reduced $\ell_2$ dual objective: eliminating $\boldsymbol{\lambda} =
\boldsymbol{\lambda}^*(W)$ from `l2DualSingle` yields
$R_{\ell_2}(W, \boldsymbol{\lambda}^*(W)) = -\boldsymbol{y}^T W^T \boldsymbol{x} +
(W^T \boldsymbol{x})^T Q \boldsymbol{b} +
\frac{1}{2}(W^T \boldsymbol{x})^T P (W^T \boldsymbol{x}) +
\frac{1}{2}\|\boldsymbol{y}\|_2^2 - \frac{1}{2}\boldsymbol{b}^T (AA^T)^{-1} \boldsymbol{b}$. -/
theorem l2DualSingle_at_optimal_lam {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) :
    l2DualSingle W A x y b (l2OptimalLam A x b W) =
      -⟪y, WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)⟫_ℝ +
        (Wᵀ *ᵥ x.ofLp) ⬝ᵥ (l2RightInvMat A *ᵥ b.ofLp) +
        (1 / 2 : ℝ) * ((Wᵀ *ᵥ x.ofLp) ⬝ᵥ (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp))) +
        (1 / 2 : ℝ) * ‖y‖ ^ 2 -
        (1 / 2 : ℝ) * (b.ofLp ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ b.ofLp)) := by
  rw [l2DualSingle_eq_norm_sq, linearPredictor_l2OptimalLam]
  have hsymm_inv : ((A * Aᵀ)⁻¹)ᵀ = (A * Aᵀ)⁻¹ := by
    have hsymm : (A * Aᵀ)ᵀ = A * Aᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.transpose_nonsing_inv, hsymm]
  have hb_term : ⟪b, l2OptimalLam A x b W⟫_ℝ =
      b.ofLp ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ b.ofLp) - (Wᵀ *ᵥ x.ofLp) ⬝ᵥ (l2RightInvMat A *ᵥ b.ofLp) := by
    rw [inner_eq_dot_left, l2OptimalLam_def, mulVec_sub, dotProduct_sub]
    have hcross : b.ofLp ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ (A *ᵥ (Wᵀ *ᵥ x.ofLp))) =
        (Wᵀ *ᵥ x.ofLp) ⬝ᵥ (l2RightInvMat A *ᵥ b.ofLp) := by
      rw [Matrix.mulVec_mulVec (Wᵀ *ᵥ x.ofLp) (A * Aᵀ)⁻¹ A,
        ← dot_transpose_mulVec ((A * Aᵀ)⁻¹ * A), Matrix.transpose_mul, hsymm_inv,
        ← l2RightInvMat_def]
    rw [hcross]
  have hz_norm : ‖l2OptimalPredictor A x b W‖ ^ 2 =
      (Wᵀ *ᵥ x.ofLp) ⬝ᵥ (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) +
        b.ofLp ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ b.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hdot : (∑ k : Fin K, (l2OptimalPredictor A x b W k) ^ 2) =
        (l2OptimalPredictor A x b W).ofLp ⬝ᵥ (l2OptimalPredictor A x b W).ofLp := by
      simp only [dotProduct, sq]
    rw [hdot, l2OptimalPredictor_def, add_dotProduct, dotProduct_add, dotProduct_add]
    have hPP : (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) ⬝ᵥ (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) =
        (Wᵀ *ᵥ x.ofLp) ⬝ᵥ (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) := by
      rw [← dot_transpose_mulVec (l2ProjMat A), l2ProjMat_transpose, Matrix.mulVec_mulVec,
        l2ProjMat_idempotent hA]
    have hPQ1 : (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) ⬝ᵥ (l2RightInvMat A *ᵥ b.ofLp) = 0 := by
      rw [dotProduct_comm, ← dot_transpose_mulVec (l2ProjMat A), l2ProjMat_transpose,
        Matrix.mulVec_mulVec, l2ProjMat_mul_rightInv hA, zero_mulVec, dotProduct_zero]
    have hPQ2 : (l2RightInvMat A *ᵥ b.ofLp) ⬝ᵥ (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) = 0 := by
      rw [dotProduct_comm, hPQ1]
    have hQQ : (l2RightInvMat A *ᵥ b.ofLp) ⬝ᵥ (l2RightInvMat A *ᵥ b.ofLp) =
        b.ofLp ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ b.ofLp) := by
      rw [← dot_transpose_mulVec (l2RightInvMat A), l2RightInvMat_def, Matrix.transpose_mul,
        Matrix.transpose_transpose, hsymm_inv, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        ← Matrix.mul_assoc A,
        Matrix.mul_nonsing_inv (A * Aᵀ) (((A * Aᵀ).isUnit_iff_isUnit_det).mp hA),
        Matrix.mul_one]
    rw [hPP, hPQ1, hPQ2, hQQ]
    ring
  rw [hb_term, hz_norm]
  ring

/-- Fréchet derivative of the reduced $\ell_2$ objective with respect to $W$:
$\nabla_W R_{\ell_2}(W, \boldsymbol{\lambda}^*(W))$ is represented by
`l2ReducedWeightGrad A x y b W`. -/
theorem hasFDerivAt_l2DualSingle_reduced_weights {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) :
    HasFDerivAt (fun W' ↦ l2DualSingle W' A x y b (l2OptimalLam A x b W'))
      (frobPairingCLM (l2ReducedWeightGrad A x y b W)) W := by
  let _ : TopologicalSpace (Matrix (Fin J) (Fin K) ℝ) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let _ : TopologicalSpace (EuclideanSpace ℝ (Fin K)) :=
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let U : Matrix (Fin J) (Fin K) ℝ →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W' ↦ WithLp.toLp 2 (W'ᵀ *ᵥ x.ofLp)
        map_add' := fun W₁ W₂ ↦ by ext k; simp [Matrix.transpose_add, add_mulVec]
        map_smul' := fun c W' ↦ by ext k; simp [Matrix.transpose_smul, smul_mulVec, smul_eq_mul] }
  let Pclm : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 (l2ProjMat A *ᵥ u.ofLp)
        map_add' := fun u₁ u₂ ↦ by ext k; simp [mulVec_add]
        map_smul' := fun c u ↦ by ext k; simp [mulVec_smul, smul_eq_mul] }
  let cVec : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (l2RightInvMat A *ᵥ b.ofLp) - y
  have hU_apply : ∀ W' : Matrix (Fin J) (Fin K) ℝ, U W' = WithLp.toLp 2 (W'ᵀ *ᵥ x.ofLp) :=
    fun _ ↦ rfl
  have hP_apply : ∀ u : EuclideanSpace ℝ (Fin K), Pclm u = WithLp.toLp 2 (l2ProjMat A *ᵥ u.ofLp) :=
    fun _ ↦ rfl
  have hfun : (fun W' ↦ l2DualSingle W' A x y b (l2OptimalLam A x b W')) =
      fun W' ↦ ⟪cVec, U W'⟫_ℝ + (1 / 2 : ℝ) * ⟪U W', Pclm (U W')⟫_ℝ +
        ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * (b.ofLp ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ b.ofLp))) := by
    ext W'
    rw [l2DualSingle_at_optimal_lam hA]
    have h1 : ⟪cVec, U W'⟫_ℝ =
        -⟪y, WithLp.toLp 2 (W'ᵀ *ᵥ x.ofLp)⟫_ℝ +
          (W'ᵀ *ᵥ x.ofLp) ⬝ᵥ (l2RightInvMat A *ᵥ b.ofLp) := by
      rw [hU_apply]; dsimp only [cVec]; rw [inner_sub_left, inner_toLp_left, dotProduct_comm]; ring
    have h2 : ⟪U W', Pclm (U W')⟫_ℝ =
        (W'ᵀ *ᵥ x.ofLp) ⬝ᵥ (l2ProjMat A *ᵥ (W'ᵀ *ᵥ x.ofLp)) := by
      rw [hU_apply, hP_apply]; exact inner_eq_dot_left _ _
    rw [h1, h2]; ring
  have hd1 : HasFDerivAt (fun W' ↦ ⟪cVec, U W'⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) cVec).comp U) W :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) cVec).comp U).hasFDerivAt
  have hd2 : HasFDerivAt (fun W' ↦ (1 / 2 : ℝ) * ⟪U W', Pclm (U W')⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) (Pclm (U W))).comp U) W := by
    have hinner := HasFDerivAt.inner (𝕜 := ℝ) (U.hasFDerivAt (x := W))
      ((Pclm.comp U).hasFDerivAt (x := W))
    refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext dW
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    have hsymm : ⟪U W, Pclm (U dW)⟫_ℝ = ⟪Pclm (U W), U dW⟫_ℝ := by
      rw [hU_apply, hU_apply, hP_apply, hP_apply, inner_eq_dot_left, inner_eq_dot_left,
        ← dot_transpose_mulVec, l2ProjMat_transpose, dotProduct_comm]
    rw [hsymm, real_inner_comm (U dW) (Pclm (U W))]; ring
  have htot := (hd1.fun_add hd2).add_const
    ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * (b.ofLp ⬝ᵥ ((A * Aᵀ)⁻¹ *ᵥ b.ofLp)))
  have hclm_eq :
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) cVec).comp U +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin K)) (Pclm (U W))).comp U =
      frobPairingCLM (l2ReducedWeightGrad A x y b W) := by
    ext dW
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply]
    refine Eq.trans ?_ (rfl :
      (∑ j : Fin J, ∑ k : Fin K,
        (x j * (-y k + (l2RightInvMat A *ᵥ b.ofLp) k +
          (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k)) * dW j k) =
      (frobPairingCLM (l2ReducedWeightGrad A x y b W)) dW)
    rw [hU_apply, hU_apply, hP_apply, inner_eq_dot_left, inner_eq_dot_left]
    dsimp only [cVec]
    simp only [PiLp.sub_apply, dotProduct, mulVec]
    calc
      ∑ k : Fin K, ((l2RightInvMat A *ᵥ b.ofLp) k - y k) * ∑ j : Fin J, dW j k * x j +
          ∑ k : Fin K, (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k * ∑ j : Fin J, dW j k * x j
        = ∑ k : Fin K, (-y k + (l2RightInvMat A *ᵥ b.ofLp) k +
            (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k) * ∑ j : Fin J, dW j k * x j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin K, ∑ j : Fin J,
            (x j * (-y k + (l2RightInvMat A *ᵥ b.ofLp) k +
              (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k)) * dW j k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin J, ∑ k : Fin K,
            (x j * (-y k + (l2RightInvMat A *ᵥ b.ofLp) k +
              (l2ProjMat A *ᵥ (Wᵀ *ᵥ x.ofLp)) k)) * dW j k :=
          Finset.sum_comm
  rw [hfun]
  exact htot.congr_fderiv hclm_eq

/-- Fréchet derivative of the reduced multi-instance $\ell_2$ objective
$W' \mapsto E_{\ell_2}^{(\mathrm{total})}(W', \{\boldsymbol{\lambda}_n^*(W')\})$ with respect
to $W$, represented by `l2TotalReducedWeightGrad A x y b W`. -/
theorem hasFDerivAt_l2TotalDual_reduced_weights {N J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I)) :
    HasFDerivAt (fun W' ↦ l2TotalDual W' A x y b (fun n ↦ l2OptimalLam A (x n) (b n) W'))
      (frobPairingCLM (l2TotalReducedWeightGrad A x y b W)) W := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun n _ ↦
    hasFDerivAt_l2DualSingle_reduced_weights hA W (x n) (y n) (b n)
  have hfun :
      (fun W' ↦ ∑ n ∈ Finset.univ,
          l2DualSingle W' A (x n) (y n) (b n) (l2OptimalLam A (x n) (b n) W')) =
        fun W' ↦ l2TotalDual W' A x y b (fun n ↦ l2OptimalLam A (x n) (b n) W') := by
    ext W'
    exact (l2TotalDual_def W' A x y b (fun n ↦ l2OptimalLam A (x n) (b n) W')).symm
  have hclm :
      (∑ n ∈ Finset.univ, frobPairingCLM (l2ReducedWeightGrad A (x n) (y n) (b n) W)) =
        frobPairingCLM (l2TotalReducedWeightGrad A x y b W) := by
    rw [l2TotalReducedWeightGrad_def]
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty =>
      ext dW
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, frobPairingCLM_add]
  rw [hfun] at hsum
  exact hsum.congr_fderiv hclm

/-- Nullspace weight gradient for the squared $\ell_2$ Lagrangian: if the target satisfies
$A\boldsymbol{y} = \boldsymbol{b}$ and $A A^T$ is invertible, then
$A (\nabla_W R_{\ell_2}(W, \boldsymbol{\lambda}^*(W)))^T = O$ and every row of
$\nabla_W R_{\ell_2}(W, \boldsymbol{\lambda}^*(W))$ lies in $\ker A$. -/
theorem lemma2_l2_nullspace_weight_grad {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp) :
    A * (l2ReducedWeightGrad A x y b W)ᵀ = 0 ∧
      ∀ j : Fin J, A *ᵥ (l2ReducedWeightGrad A x y b W j) = 0 := by
  have hgrad_eq : l2ReducedWeightGrad A x y b W =
      weightGrad id W A x y (l2OptimalLam A x b W) := by
    ext j k
    rw [l2ReducedWeightGrad_apply, weightGrad_apply, sigVec_apply, id_eq,
      linearPredictor_l2OptimalLam, l2OptimalPredictor_apply]
    ring
  have hsig_eq : sigVec id (linearPredictor W A x (l2OptimalLam A x b W)) =
      l2OptimalPredictor A x b W := by
    rw [linearPredictor_l2OptimalLam]
    ext k
    rfl
  rw [hgrad_eq]
  refine mul_transpose_weightGrad_eq_zero id W A x y b hyb (l2OptimalLam A x b W) ?_
  rw [hsig_eq]
  exact l2OptimalPredictor_satisfies_constraint hA x b W

/-- Multi-instance nullspace weight gradient for the squared $\ell_2$ Lagrangian: if
$A\boldsymbol{y}_n = \boldsymbol{b}_n$ for all $n$ and $A A^T$ is invertible, then
$A (\nabla_W E_{\ell_2}^{(\mathrm{total})})^T = O$ and every row of
`l2TotalReducedWeightGrad A x y b W` lies in $\ker A$. -/
theorem lemma2_l2_total_nullspace_weight_grad {N J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin J)) (y : Fin N → EuclideanSpace ℝ (Fin K))
    (b : Fin N → EuclideanSpace ℝ (Fin I))
    (hyb : ∀ n : Fin N, A *ᵥ (y n).ofLp = (b n).ofLp) :
    A * (l2TotalReducedWeightGrad A x y b W)ᵀ = 0 ∧
      ∀ j : Fin J, A *ᵥ (l2TotalReducedWeightGrad A x y b W j) = 0 := by
  have hterm : ∀ n : Fin N,
      A * (l2ReducedWeightGrad A (x n) (y n) (b n) W)ᵀ = 0 ∧
        ∀ j : Fin J, A *ᵥ (l2ReducedWeightGrad A (x n) (y n) (b n) W j) = 0 := fun n ↦
    lemma2_l2_nullspace_weight_grad hA W (x n) (y n) (b n) (hyb n)
  rw [l2TotalReducedWeightGrad_def, Matrix.transpose_sum, Matrix.mul_sum]
  refine ⟨Finset.sum_eq_zero fun n _ ↦ (hterm n).1, fun j ↦ ?_⟩
  have hrow : (∑ n : Fin N, l2ReducedWeightGrad A (x n) (y n) (b n) W) j =
      ∑ n : Fin N, l2ReducedWeightGrad A (x n) (y n) (b n) W j :=
    Finset.sum_apply j Finset.univ _
  rw [hrow, mulVec_sum]
  exact Finset.sum_eq_zero fun n _ ↦ (hterm n).2 j

/-- Equivalence between invertibility of the Gram matrix $A A^T$ and full row rank of $A$
(`Function.Injective Aᵀ.mulVec`). -/
theorem isUnit_mul_transpose_self_iff_injective_transpose_mulVec {I K : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) :
    IsUnit (A * Aᵀ) ↔ Function.Injective Aᵀ.mulVec := by
  let L : (Fin I → ℝ) →ₗ[ℝ] (Fin I → ℝ) := (A * Aᵀ).mulVecLin
  have hunit_inj : IsUnit (A * Aᵀ) ↔ Function.Injective (A * Aᵀ).mulVec := by
    constructor
    · intro hA u v huv
      have hdet : IsUnit (A * Aᵀ).det := ((A * Aᵀ).isUnit_iff_isUnit_det).mp hA
      have hsub : (A * Aᵀ) *ᵥ (u - v) = 0 := by
        rw [mulVec_sub, huv, sub_self]
      have hd0 : u - v = 0 := by
        calc
          u - v = (1 : Matrix (Fin I) (Fin I) ℝ) *ᵥ (u - v) := (one_mulVec _).symm
          _ = ((A * Aᵀ)⁻¹ * (A * Aᵀ)) *ᵥ (u - v) := by
              rw [Matrix.nonsing_inv_mul (A * Aᵀ) hdet]
          _ = (A * Aᵀ)⁻¹ *ᵥ ((A * Aᵀ) *ᵥ (u - v)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hsub, mulVec_zero]
      exact sub_eq_zero.mp hd0
    · intro hinj
      have hsurj : Function.Surjective L :=
        (LinearMap.injective_iff_surjective (f := L)).mp hinj
      choose col hcol using fun j : Fin I ↦ hsurj (fun i ↦ if i = j then (1 : ℝ) else 0)
      let B : Matrix (Fin I) (Fin I) ℝ := Matrix.of fun i j ↦ col j i
      have hmul : (A * Aᵀ) * B = 1 := by
        ext i j
        have hij := congrFun (hcol j) i
        change (∑ k : Fin I, (A * Aᵀ) i k * B k j) = (1 : Matrix (Fin I) (Fin I) ℝ) i j
        have hmulvec : ((A * Aᵀ) *ᵥ col j) i = (if i = j then (1 : ℝ) else 0) := hij
        simpa [mulVec, dotProduct, B, Matrix.one_apply] using hmulvec
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (A * Aᵀ).det * B.det = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact ⟨⟨(A * Aᵀ).det, B.det, hdet, (mul_comm _ _).trans hdet⟩, rfl⟩
  rw [hunit_inj]
  constructor
  · intro hinj u v huv
    apply hinj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  · intro hinj u v huv
    apply hinj
    have hsub : (A * Aᵀ) *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    have hdot : (Aᵀ *ᵥ (u - v)) ⬝ᵥ (Aᵀ *ᵥ (u - v)) = 0 := by
      rw [dot_transpose_mulVec, Matrix.mulVec_mulVec, hsub, dotProduct_zero]
    have hnorm : ‖WithLp.toLp 2 (Aᵀ *ᵥ (u - v))‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simpa only [dotProduct, sq] using hdot
    have hAt0 : Aᵀ *ᵥ u - Aᵀ *ᵥ v = 0 := by
      rw [← mulVec_sub]
      exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    exact sub_eq_zero.mp hAt0

/-- Data-fitting form of the reduced $\ell_2$ dual objective when $A\boldsymbol{y} =
\boldsymbol{b}$:
$R_{\ell_2}(W, \boldsymbol{\lambda}^*(W)) =
\frac{1}{2}\|\boldsymbol{z}^*(W) - \boldsymbol{y}\|_2^2$. -/
theorem l2DualSingle_at_optimal_lam_eq_half_norm_sq {J K I : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp) :
    l2DualSingle W A x y b (l2OptimalLam A x b W) =
      (1 / 2 : ℝ) * ‖l2OptimalPredictor A x b W - y‖ ^ 2 := by
  rw [l2DualSingle_eq_fit_of_constraint W A x y b hyb (l2OptimalLam A x b W),
    linearPredictor_l2OptimalLam, norm_sub_sq_real, real_inner_comm y (l2OptimalPredictor A x b W)]
  ring

/-- Boundedness below of the reduced $\ell_2$ dual objective: when $A\boldsymbol{y} =
\boldsymbol{b}$, $R_{\ell_2}(W, \boldsymbol{\lambda}^*(W)) \ge 0$ for all $W$. -/
theorem l2DualSingle_at_optimal_lam_nonneg {J K I : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) (hyb : A *ᵥ y.ofLp = b.ofLp) :
    0 ≤ l2DualSingle W A x y b (l2OptimalLam A x b W) := by
  rw [l2DualSingle_at_optimal_lam_eq_half_norm_sq A W x y b hyb]
  positivity

/-- Fréchet derivative of $W' \mapsto \mathcal{L}_{\ell_2}(W', \boldsymbol{z}^*(W'),
\boldsymbol{\lambda}^*(W'))$ with respect to $W$, represented by
`l2ReducedWeightGrad A x y b W`. -/
theorem hasFDerivAt_l2Lagrangian_at_optimal {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) :
    HasFDerivAt
      (fun W' ↦ l2Lagrangian W' A x y b (l2OptimalPredictor A x b W') (l2OptimalLam A x b W'))
      (frobPairingCLM (l2ReducedWeightGrad A x y b W)) W := by
  have hfun :
      (fun W' ↦ l2Lagrangian W' A x y b (l2OptimalPredictor A x b W') (l2OptimalLam A x b W')) =
        fun W' ↦ l2DualSingle W' A x y b (l2OptimalLam A x b W') := by
    ext W'
    rw [← linearPredictor_l2OptimalLam A x b W', l2Lagrangian_elim_z]
  rw [hfun]
  exact hasFDerivAt_l2DualSingle_reduced_weights hA W x y b

/-- Partial Fréchet derivative of $W' \mapsto \mathcal{L}_{\ell_2}(W', \boldsymbol{z},
\boldsymbol{\lambda})$ with respect to $W'$ evaluated at
$(\boldsymbol{z}, \boldsymbol{\lambda}) = (\boldsymbol{z}^*(W), \boldsymbol{\lambda}^*(W))$
(envelope identity for the squared $\ell_2$ Lagrangian). -/
theorem hasFDerivAt_l2Lagrangian_weights_at_optimal {J K I : ℕ}
    (A : Matrix (Fin I) (Fin K) ℝ) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) :
    HasFDerivAt
      (fun W' ↦ l2Lagrangian W' A x y b (l2OptimalPredictor A x b W) (l2OptimalLam A x b W))
      (frobPairingCLM (l2ReducedWeightGrad A x y b W)) W := by
  have hfun :
      (fun W' ↦ l2Lagrangian W' A x y b (l2OptimalPredictor A x b W) (l2OptimalLam A x b W)) =
        fun W' ↦ gensigLagrangian id (fun u : ℝ ↦ u ^ 2 / 2) W' A x y b
          (l2OptimalPredictor A x b W) (l2OptimalLam A x b W) +
          genNegEntropyVec id (fun u : ℝ ↦ u ^ 2 / 2) y := by
    ext W'
    exact l2Lagrangian_eq_gensigLagrangian W' A x y b
      (l2OptimalPredictor A x b W) (l2OptimalLam A x b W)
  have hgen :
      HasFDerivAt
        (fun W' ↦ gensigLagrangian id (fun u : ℝ ↦ u ^ 2 / 2) W' A x y b
          (l2OptimalPredictor A x b W) (l2OptimalLam A x b W))
        (frobPairingCLM (l2ReducedWeightGrad A x y b W)) W := by
    let zStar := l2OptimalPredictor A x b W
    let lamStar := l2OptimalLam A x b W
    let G : Matrix (Fin J) (Fin K) ℝ :=
      Matrix.of fun j k ↦ x j * (zStar k - y k)
    have hG : G = l2ReducedWeightGrad A x y b W := by
      ext j k
      simp only [G, Matrix.of_apply, l2ReducedWeightGrad_apply, zStar, l2OptimalPredictor_apply]
      ring
    have hgensig_fun :
        (fun W' ↦ gensigLagrangian id (fun u : ℝ ↦ u ^ 2 / 2) W' A x y b zStar lamStar) =
          fun W' ↦ frobPairingCLM G W' +
            (-genNegEntropyVec id (fun u : ℝ ↦ u ^ 2 / 2) zStar +
              lamStar.ofLp ⬝ᵥ (A *ᵥ zStar.ofLp - b.ofLp)) := by
      ext W'
      rw [gensigLagrangian_def]
      have hdot : (zStar.ofLp - y.ofLp) ⬝ᵥ (W'ᵀ *ᵥ x.ofLp) = frobPairingCLM G W' := by
        rw [frobPairingCLM_apply]
        simp only [dotProduct, mulVec, Matrix.transpose_apply, Pi.sub_apply, G, Matrix.of_apply]
        calc
          ∑ k : Fin K, (zStar k - y k) * ∑ j : Fin J, W' j k * x j
            = ∑ k : Fin K, ∑ j : Fin J, (x j * (zStar k - y k)) * W' j k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin J, ∑ k : Fin K, (x j * (zStar k - y k)) * W' j k := Finset.sum_comm
      rw [hdot]
      ring
    rw [hgensig_fun, ← hG]
    exact (frobPairingCLM G).hasFDerivAt.add_const _
  rw [hfun]
  exact hgen.add_const _

/-- Saddle-point optimality for `l2Lagrangian`: when $A A^T$ is invertible, the closed-form pair
`(l2OptimalPredictor A x b W, l2OptimalLam A x b W)` satisfies $A \boldsymbol{z}^* =
\boldsymbol{b}$ and is a global saddle point of `l2Lagrangian W A x y b` on
$\mathbb{R}^K \times \mathbb{R}^I$. -/
theorem l2Lagrangian_saddlePoint {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) :
    let zStar := l2OptimalPredictor A x b W
    let lamStar := l2OptimalLam A x b W
    A *ᵥ zStar.ofLp = b.ofLp ∧
      (∀ z : EuclideanSpace ℝ (Fin K),
        l2Lagrangian W A x y b z lamStar ≤ l2Lagrangian W A x y b zStar lamStar) ∧
      (∀ lam : EuclideanSpace ℝ (Fin I),
        l2Lagrangian W A x y b zStar lamStar ≤ l2Lagrangian W A x y b zStar lam) := by
  intro zStar lamStar
  have hAzStar : A *ᵥ zStar.ofLp = b.ofLp := l2OptimalPredictor_satisfies_constraint hA x b W
  have hmax : IsMaxOn (fun w ↦ l2Lagrangian W A x y b w lamStar) Set.univ zStar :=
    (l2Lagrangian_isMaxOn_iff W A x y b lamStar zStar).mpr
      (linearPredictor_l2OptimalLam A x b W).symm
  refine ⟨hAzStar, fun z ↦ hmax (mem_univ z), fun lam ↦ ?_⟩
  simp only [l2Lagrangian_def, hAzStar, sub_self, dotProduct_zero, add_zero, le_rfl]

/-- Strong duality and constrained Euclidean projection optimality for `l2Lagrangian`: when
$A A^T$ is invertible, `l2OptimalPredictor A x b W` is feasible for $S = \{\boldsymbol{z} \mid
A\boldsymbol{z} = \boldsymbol{b}\}$, minimizes $\frac{1}{2}\|\boldsymbol{z} -
W^T \boldsymbol{x}\|_2^2$ over $S$, and achieves zero duality gap between the constrained primal
objective and `l2DualSingle W A x y b (l2OptimalLam A x b W)`. -/
theorem l2Lagrangian_strong_duality {J K I : ℕ} {A : Matrix (Fin I) (Fin K) ℝ}
    (hA : IsUnit (A * Aᵀ)) (W : Matrix (Fin J) (Fin K) ℝ)
    (x : EuclideanSpace ℝ (Fin J)) (y : EuclideanSpace ℝ (Fin K))
    (b : EuclideanSpace ℝ (Fin I)) :
    let S : Set (EuclideanSpace ℝ (Fin K)) := {z | A *ᵥ z.ofLp = b.ofLp}
    let zStar := l2OptimalPredictor A x b W
    let lamStar := l2OptimalLam A x b W
    let primalObj : EuclideanSpace ℝ (Fin K) → ℝ := fun z ↦
      (1 / 2 : ℝ) * ‖y - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2
    zStar ∈ S ∧
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2) S zStar ∧
      IsMaxOn primalObj S zStar ∧
      primalObj zStar = l2DualSingle W A x y b lamStar ∧
      IsGreatest (primalObj '' S) (l2DualSingle W A x y b lamStar) ∧
      IsLeast (Set.range (fun l ↦ l2DualSingle W A x y b l))
        (l2DualSingle W A x y b lamStar) := by
  intro S zStar lamStar primalObj
  obtain ⟨hAzStar, hmaxL, _⟩ := l2Lagrangian_saddlePoint hA W x y b
  have hzStar_S : zStar ∈ S := hAzStar
  have hmaxP : IsMaxOn primalObj S zStar := fun z hzS ↦ by
    have hle := hmaxL z
    rw [l2Lagrangian_def, l2Lagrangian_def, hzS, hAzStar, sub_self, dotProduct_zero,
      add_zero, add_zero] at hle
    exact hle
  have hminProj :
      IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2) S zStar :=
    fun z hzS ↦ by
      have hle : primalObj z ≤ primalObj zStar := hmaxP hzS
      dsimp only [primalObj] at hle
      change (1 / 2 : ℝ) * ‖zStar - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 (Wᵀ *ᵥ x.ofLp)‖ ^ 2
      linarith
  have heq : primalObj zStar = l2DualSingle W A x y b lamStar := by
    have helim := l2Lagrangian_elim_z W A x y b lamStar
    rw [linearPredictor_l2OptimalLam, l2Lagrangian_def, hAzStar, sub_self, dotProduct_zero,
      add_zero] at helim
    exact helim
  have hminD : IsMinOn (fun l ↦ l2DualSingle W A x y b l) Set.univ lamStar :=
    (l2DualSingle_isMinOn_iff hA W x y b lamStar).mpr rfl
  refine ⟨hzStar_S, hminProj, hmaxP, heq, ⟨⟨zStar, hzStar_S, heq⟩, ?_⟩, ⟨⟨lamStar, rfl⟩, ?_⟩⟩
  · rintro _ ⟨z, hzS, rfl⟩
    exact (hmaxP hzS).trans_eq heq
  · rintro _ ⟨l, rfl⟩
    exact hminD (mem_univ l)

end SquaredL2Lagrangian

end Papers.arxiv_2211_04395
