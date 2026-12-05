module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, "Augmented Newton
   Method for Optimization: Global Linear Rate and Momentum Interpretation", arXiv:2205.11033
   (v1), https://arxiv.org/abs/2205.11033. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_11033.Preliminaries
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Generalized Linear Models with L2 Regularization

This module formalizes under standard Lean axioms the $L_2$-regularized Generalized Linear Model
(GLM) objective, its gradient and Hessian representations, its standing regularity and convexity
properties, its relative smoothness and relative convexity bounds, and a concrete two-dimensional
nonlinear GLM benchmark from Section 2.3 of Md Sarowar Morshed, *Augmented Newton Method for
Optimization: Global Linear Rate and Momentum Interpretation* (`arXiv:2205.11033v1`).

All GLM constructions are parameterized over `EuclideanSpace ℝ (Fin n)` with arbitrary feature
dimension `n : ℕ` and sample count `m : ℕ`, data matrix `A : Matrix (Fin n) (Fin m) ℝ` whose
columns $a_i \in \mathbb{R}^n$ are `WithLp.toLp 2 (A.col i)`, component loss functions
`φ : Fin m → ℝ → ℝ`, and regularization parameter `α : ℝ`. Matrix operator norms `‖A‖` use the
Euclidean operator norm (`Matrix.Norms.L2Operator`), matching $\sigma_{\max}(A)$.

## Main declarations

- `Papers.arxiv_2205_11033.glmObjective`: the $L_2$-regularized GLM objective
  $f(x) = \frac{1}{m} \sum_{i=1}^m \phi_i(a_i^\top x) + \frac{\alpha}{2} \|x\|^2$, together with
  column/transpose inner-product identities (`glm_inner_col_eq_dotProduct`,
  `glm_inner_col_eq_toEuclideanLin_transpose`) and the operator-norm bound
  `glm_norm_sq_toEuclideanLin_transpose_le`.
- `Papers.arxiv_2205_11033.glmSmoothConst`, `Papers.arxiv_2205_11033.glmConvexConst`: the
  relative smoothness constant $L = (\ell \sigma_{\max}^2(A) + m\alpha) /
  (u \sigma_{\max}^2(A) + m\alpha)$ and relative convexity constant $\mu = 1 / L$, with positivity,
  reciprocity, and ordering lemmas.
- `Papers.arxiv_2205_11033.differentiable_glmObjective`,
  `Papers.arxiv_2205_11033.gradient_glmObjective`,
  `Papers.arxiv_2205_11033.differentiable_gradient_glmObjective`,
  `Papers.arxiv_2205_11033.hessianMatrix_glmObjective`,
  `Papers.arxiv_2205_11033.hessianMatrix_glmObjective_eq_mul_diagonal`: Fréchet differentiability
  and explicit sum-of-columns and matrix-product formulas for the GLM gradient and Hessian.
- `Papers.arxiv_2205_11033.quadNormSq_hessianMatrix_glmObjective`,
  `Papers.arxiv_2205_11033.posDef_hessianMatrix_glmObjective`,
  `Papers.arxiv_2205_11033.isGradInHessianRange_glmObjective`,
  `Papers.arxiv_2205_11033.isAnmStepRegular_glmObjective`,
  `Papers.arxiv_2205_11033.convexOn_glmObjective`,
  `Papers.arxiv_2205_11033.bddBelow_glmObjective`,
  `Papers.arxiv_2205_11033.exists_isMinOn_glmObjective`,
  `Papers.arxiv_2205_11033.eq_of_isMinOn_glmObjective`: positive definiteness of the Hessian,
  gradient range inclusion, step regularity, convexity, coercivity, and existence and uniqueness of
  the global minimizer.
- `Papers.arxiv_2205_11033.isRelSmoothConvexOn_glmObjective`,
  `Papers.arxiv_2205_11033.isRelSmoothConvexOn_glmObjective_levelSet`: global and sublevel-set
  relative smoothness and relative convexity of $L_2$-regularized GLMs with bounded second
  derivatives $0 \le u \le \phi_i''(t) \le \ell$.
- `Papers.arxiv_2205_11033.smoothedHyperbolicLoss`,
  `Papers.arxiv_2205_11033.smoothedHyperbolicGLM2D`,
  `Papers.arxiv_2205_11033.smoothedHyperbolicGLM2D_assumptions`: the smoothed hyperbolic loss
  $\phi(t) = \sqrt{1 + t^2}$ and a concrete two-dimensional non-quadratic GLM satisfying all
  standing assumptions and regularity hypotheses.

## Source correspondence

- Section 2.3, Equation (11):
  `glmObjective`, `convexOn_glmObjective`, `bddBelow_glmObjective`, `exists_isMinOn_glmObjective`.
- Section 2.3, Equation (12) and Assumption 2:
  `hessianMatrix_glmObjective`, `hessianMatrix_glmObjective_eq_mul_diagonal`,
  `posDef_hessianMatrix_glmObjective`, `isGradInHessianRange_glmObjective`,
  `isAnmStepRegular_glmObjective`.
- Section 2.3, Lemma 3 and Equation (13):
  `glmSmoothConst`, `glmConvexConst`, `isRelSmoothConvexOn_glmObjective`,
  `isRelSmoothConvexOn_glmObjective_levelSet`. Note that line 309 of `ex_article.tex` writes
  `assumption \ref{als:an:a:2}` by a LaTeX cross-reference slip for `assumption \ref{als:an:a:1}`
  (as announced on line 294, Assumption 1 carries the constants $L$ and $\mu$ of Equation (13),
  while Assumption 2 is already verified on line 305).
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. GLM objective, column/transpose inner products, and curvature constants -/

/-- The $L_2$-regularized Generalized Linear Model (GLM) objective
$f(x) = \frac{1}{m} \sum_{i=1}^m \phi_i(a_i^\top x) + \frac{\alpha}{2} \|x\|^2$ on
`EuclideanSpace ℝ (Fin n)`, where `A : Matrix (Fin n) (Fin m) ℝ` has columns
$a_i = \mathrm{col}_i(A) \in \mathbb{R}^n$. -/
noncomputable def glmObjective {n m : ℕ} (φ : Fin m → ℝ → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (m : ℝ)) * (∑ i : Fin m, φ i ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ) + (α / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `glmObjective`. -/
theorem glmObjective_def {n m : ℕ} (φ : Fin m → ℝ → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    glmObjective φ A α x =
      (1 / (m : ℝ)) * (∑ i : Fin m, φ i ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ) +
        (α / 2) * ‖x‖ ^ 2 := rfl

/-- Evaluating `glmObjective` at the origin yields the average loss at `0`. -/
@[simp, grind =]
theorem glmObjective_zero {n m : ℕ} (φ : Fin m → ℝ → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    glmObjective φ A α 0 = (1 / (m : ℝ)) * ∑ i : Fin m, φ i 0 := by
  simp [glmObjective]

/-- The Euclidean inner product with the `i`-th column of `A` equals `A.col i ⬝ᵥ x.ofLp`. -/
theorem glm_inner_col_eq_dotProduct {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ = A.col i ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The Euclidean inner product with the `i`-th column of `A` equals the `i`-th coordinate of
`Aᵀ *ᵥ x.ofLp`. -/
theorem glm_inner_col_eq_mulVec_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ = (Aᵀ *ᵥ x.ofLp) i := by
  rw [glm_inner_col_eq_dotProduct]
  rfl

/-- The Euclidean inner product with the `i`-th column of `A` equals the `i`-th coordinate of
`Aᵀ.toEuclideanLin x`. -/
@[simp, grind =]
theorem glm_inner_col_eq_toEuclideanLin_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ = (Aᵀ.toEuclideanLin x) i := by
  rw [glm_inner_col_eq_mulVec_transpose]
  rfl

/-- Reformulation of `glmObjective` in terms of the linear map `Aᵀ.toEuclideanLin`. -/
theorem glmObjective_eq_toEuclideanLin_transpose {n m : ℕ} (φ : Fin m → ℝ → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    glmObjective φ A α x =
      (1 / (m : ℝ)) * (∑ i : Fin m, φ i ((Aᵀ.toEuclideanLin x) i)) + (α / 2) * ‖x‖ ^ 2 := by
  simp [glmObjective]

/-- The sum of squared column inner products `∑ i, ⟪a_i, v⟫^2` equals `‖Aᵀ.toEuclideanLin v‖ ^ 2`.
-/
theorem glm_sum_sq_inner_col_eq_norm_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin m, ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) = ‖Aᵀ.toEuclideanLin v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [glm_inner_col_eq_toEuclideanLin_transpose]
  simp [sq]

/-- Operator-norm bound `‖Aᵀ.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖` with respect to the Euclidean operator
norm `‖A‖ = σ_max(A)`. -/
theorem glm_norm_toEuclideanLin_transpose_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Aᵀ.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have hmul : ‖Aᵀ.toEuclideanLin v‖ ≤ ‖Aᵀ‖ * ‖v‖ := Aᵀ.l2_opNorm_mulVec v
  have hnorm : ‖Aᵀ‖ = ‖A‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  rwa [hnorm] at hmul

/-- Squared operator-norm bound `‖Aᵀ.toEuclideanLin v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem glm_norm_sq_toEuclideanLin_transpose_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖Aᵀ.toEuclideanLin v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := glm_norm_toEuclideanLin_transpose_le A v
  calc ‖Aᵀ.toEuclideanLin v‖ ^ 2
      ≤ (‖A‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖A‖ ^ 2 * ‖v‖ ^ 2 := mul_pow ‖A‖ ‖v‖ 2

/-- Sum-of-squares column bound `∑ i, ⟪a_i, v⟫^2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem glm_sum_sq_inner_col_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin m, ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [glm_sum_sq_inner_col_eq_norm_sq]
  exact glm_norm_sq_toEuclideanLin_transpose_le A v

/-- Relative smoothness constant
$L = \frac{\ell \|A\|^2 + m \alpha}{u \|A\|^2 + m \alpha}$ for an $L_2$-regularized GLM with
component second-derivative bounds $u \le \phi_i''(t) \le \ell$. -/
noncomputable def glmSmoothConst {n m : ℕ} (u ℓ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) : ℝ :=
  (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) / (u * ‖A‖ ^ 2 + (m : ℝ) * α)

/-- Definitional unfolding of `glmSmoothConst`. -/
theorem glmSmoothConst_def {n m : ℕ} (u ℓ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    glmSmoothConst u ℓ A α = (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) / (u * ‖A‖ ^ 2 + (m : ℝ) * α) := rfl

/-- Relative convexity constant
$\mu = \frac{u \|A\|^2 + m \alpha}{\ell \|A\|^2 + m \alpha}$ for an $L_2$-regularized GLM with
component second-derivative bounds $u \le \phi_i''(t) \le \ell$. -/
noncomputable def glmConvexConst {n m : ℕ} (u ℓ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) : ℝ :=
  (u * ‖A‖ ^ 2 + (m : ℝ) * α) / (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α)

/-- Definitional unfolding of `glmConvexConst`. -/
theorem glmConvexConst_def {n m : ℕ} (u ℓ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    glmConvexConst u ℓ A α = (u * ‖A‖ ^ 2 + (m : ℝ) * α) / (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) := rfl

private lemma glm_denom_lo_pos {n m : ℕ} [NeZero m] {u α : ℝ} (hu : 0 ≤ u) (hα : 0 < α)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    0 < u * ‖A‖ ^ 2 + (m : ℝ) * α := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  positivity

private lemma glm_denom_le_denom {n m : ℕ} {u ℓ α : ℝ} (huℓ : u ≤ ℓ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    u * ‖A‖ ^ 2 + (m : ℝ) * α ≤ ℓ * ‖A‖ ^ 2 + (m : ℝ) * α := by
  nlinarith [sq_nonneg ‖A‖]

private lemma glm_denom_hi_pos {n m : ℕ} [NeZero m] {u ℓ α : ℝ} (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    (hα : 0 < α) (A : Matrix (Fin n) (Fin m) ℝ) :
    0 < ℓ * ‖A‖ ^ 2 + (m : ℝ) * α :=
  (glm_denom_lo_pos hu hα A).trans_le (glm_denom_le_denom huℓ A)

/-- Strict positivity `0 < glmConvexConst u ℓ A α` for `[NeZero m]`, `0 < α`, and `0 ≤ u ≤ ℓ`. -/
theorem glmConvexConst_pos {n m : ℕ} [NeZero m] {u ℓ α : ℝ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ) :
    0 < glmConvexConst u ℓ A α :=
  div_pos (glm_denom_lo_pos hu hα A) (glm_denom_hi_pos hu huℓ hα A)

/-- Upper bound `glmConvexConst u ℓ A α ≤ 1` for `[NeZero m]`, `0 < α`, and `0 ≤ u ≤ ℓ`. -/
theorem glmConvexConst_le_one {n m : ℕ} [NeZero m] {u ℓ α : ℝ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ) :
    glmConvexConst u ℓ A α ≤ 1 :=
  (div_le_one (glm_denom_hi_pos hu huℓ hα A)).mpr (glm_denom_le_denom huℓ A)

/-- Lower bound `1 ≤ glmSmoothConst u ℓ A α` for `[NeZero m]`, `0 < α`, and `0 ≤ u ≤ ℓ`. -/
theorem one_le_glmSmoothConst {n m : ℕ} [NeZero m] {u ℓ α : ℝ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ) :
    1 ≤ glmSmoothConst u ℓ A α :=
  (one_le_div (glm_denom_lo_pos hu hα A)).mpr (glm_denom_le_denom huℓ A)

/-- Strict positivity `0 < glmSmoothConst u ℓ A α` for `[NeZero m]`, `0 < α`, and `0 ≤ u ≤ ℓ`. -/
theorem glmSmoothConst_pos {n m : ℕ} [NeZero m] {u ℓ α : ℝ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ) :
    0 < glmSmoothConst u ℓ A α :=
  zero_lt_one.trans_le (one_le_glmSmoothConst A hα hu huℓ)

/-- Ordering `glmConvexConst u ℓ A α ≤ glmSmoothConst u ℓ A α` for `[NeZero m]`, `0 < α`, and
`0 ≤ u ≤ ℓ`. -/
theorem glmConvexConst_le_glmSmoothConst {n m : ℕ} [NeZero m] {u ℓ α : ℝ}
    (A : Matrix (Fin n) (Fin m) ℝ) (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ) :
    glmConvexConst u ℓ A α ≤ glmSmoothConst u ℓ A α :=
  (glmConvexConst_le_one A hα hu huℓ).trans (one_le_glmSmoothConst A hα hu huℓ)

/-- Reciprocity `glmConvexConst u ℓ A α * glmSmoothConst u ℓ A α = 1` for `[NeZero m]`, `0 < α`,
and `0 ≤ u ≤ ℓ`. -/
theorem glmConvexConst_mul_glmSmoothConst {n m : ℕ} [NeZero m] {u ℓ α : ℝ}
    (A : Matrix (Fin n) (Fin m) ℝ) (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ) :
    glmConvexConst u ℓ A α * glmSmoothConst u ℓ A α = 1 := by
  have hlo : u * ‖A‖ ^ 2 + (m : ℝ) * α ≠ 0 := (glm_denom_lo_pos hu hα A).ne'
  have hhi : ℓ * ‖A‖ ^ 2 + (m : ℝ) * α ≠ 0 := (glm_denom_hi_pos hu huℓ hα A).ne'
  rw [glmConvexConst, glmSmoothConst, mul_comm, div_mul_div_cancel₀ hlo, div_self hhi]

/-- Algebraic inverse relation `(glmSmoothConst u ℓ A α)⁻¹ = glmConvexConst u ℓ A α`. -/
@[simp, grind =]
theorem inv_glmSmoothConst {n m : ℕ} (u ℓ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    (glmSmoothConst u ℓ A α)⁻¹ = glmConvexConst u ℓ A α :=
  inv_div _ _

/-- Algebraic inverse relation `(glmConvexConst u ℓ A α)⁻¹ = glmSmoothConst u ℓ A α`. -/
@[simp, grind =]
theorem inv_glmConvexConst {n m : ℕ} (u ℓ : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    (glmConvexConst u ℓ A α)⁻¹ = glmSmoothConst u ℓ A α :=
  inv_div _ _

/-- When `u < ℓ` and `A ≠ 0` (with `[NeZero m]`, `0 < α`, `0 ≤ u`), the relative convexity constant
is strictly smaller than `1` and the relative smoothness constant is strictly greater than `1`. -/
theorem glmConvexConst_lt_one_and_one_lt_glmSmoothConst {n m : ℕ} [NeZero m] {u ℓ α : ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u < ℓ) (hA : A ≠ 0) :
    glmConvexConst u ℓ A α < 1 ∧ 1 < glmSmoothConst u ℓ A α := by
  have hAnorm : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hAsq : 0 < ‖A‖ ^ 2 := sq_pos_of_pos hAnorm
  have hlt : u * ‖A‖ ^ 2 + (m : ℝ) * α < ℓ * ‖A‖ ^ 2 + (m : ℝ) * α := by nlinarith
  exact ⟨(div_lt_one (glm_denom_hi_pos hu huℓ.le hα A)).mpr hlt,
    (one_lt_div (glm_denom_lo_pos hu hα A)).mpr hlt⟩

/-! ### 2. Calculus, gradient, Hessian formulas, and standing assumptions -/

private lemma hasGradientAt_inner_left {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫_ℝ) a x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) a = innerSL ℝ a := by
    ext v
    simp
  rw [hlin]
  exact (innerSL ℝ a).hasFDerivAt

private lemma hasGradientAt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} {g' : ι → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ i ∈ s, HasGradientAt (g i) (g' i) x) :
    HasGradientAt (fun z ↦ ∑ i ∈ s, g i z) (∑ i ∈ s, g' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  refine (HasFDerivAt.sum fun i hi ↦
    hasGradientAt_iff_hasFDerivAt.mp (hg i hi)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun z ↦ (Finset.sum_apply z s g).symm

private lemma hasGradientAt_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (glmObjective φ A α)
      ((1 / (m : ℝ)) • (∑ i : Fin m, deriv (φ i) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
          WithLp.toLp 2 (A.col i)) + α • x) x := by
  have hsum : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin m, φ i ⟪WithLp.toLp 2 (A.col i), z⟫_ℝ)
      (∑ i : Fin m, deriv (φ i) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ • WithLp.toLp 2 (A.col i)) x := by
    refine hasGradientAt_finset_sum Finset.univ fun i _ ↦ ?_
    exact HasDerivAt.comp_hasGradientAt
      (g := fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪WithLp.toLp 2 (A.col i), z⟫_ℝ)
      (hφ₁ i ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ).hasDerivAt
      (hasGradientAt_inner_left (WithLp.toLp 2 (A.col i)) x)
  have hscaled : HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 / (m : ℝ)) * ∑ i : Fin m, φ i ⟪WithLp.toLp 2 (A.col i), z⟫_ℝ)
      ((1 / (m : ℝ)) •
        ∑ i : Fin m, deriv (φ i) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ • WithLp.toLp 2 (A.col i)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp hsum).const_mul (1 / (m : ℝ))
  have hreg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (α / 2) * ‖z‖ ^ 2) (α • x) x :=
    (TauCeti.hasGradientAt_mul_norm_sq_add α 0 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (add_zero _).symm)
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hscaled).add (hasGradientAt_iff_hasFDerivAt.mp hreg)

/-- If every component loss `φ i` is differentiable on `ℝ`, then `glmObjective φ A α` is
Fréchet differentiable on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    Differentiable ℝ (glmObjective φ A α) :=
  fun x ↦ (hasGradientAt_glmObjective hφ₁ A α x).differentiableAt

/-- Continuity of `glmObjective φ A α` when each `φ i` is differentiable. -/
theorem continuous_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    Continuous (glmObjective φ A α) :=
  (differentiable_glmObjective hφ₁ A α).continuous

/-- Explicit column-sum formula for the gradient of `glmObjective φ A α`:
$\nabla f(x) = \frac{1}{m} \sum_{i=1}^m \phi_i'(a_i^\top x) a_i + \alpha x$. -/
theorem gradient_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (glmObjective φ A α) x =
      (1 / (m : ℝ)) • (∑ i : Fin m, deriv (φ i) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
        WithLp.toLp 2 (A.col i)) + α • x :=
  (hasGradientAt_glmObjective hφ₁ A α x).gradient

/-- Matrix-vector representation of `gradient (glmObjective φ A α) x` via `A.toEuclideanLin`. -/
theorem gradient_glmObjective_eq_toEuclideanLin {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (glmObjective φ A α) x =
      (1 / (m : ℝ)) • A.toEuclideanLin
        (WithLp.toLp 2 fun i : Fin m ↦ deriv (φ i) ((Aᵀ.toEuclideanLin x) i)) + α • x := by
  rw [gradient_glmObjective hφ₁]
  congr 2
  apply WithLp.ofLp_injective 2
  ext k
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    glm_inner_col_eq_toEuclideanLin_transpose, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma hasFDerivAt_gradient_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (gradient (glmObjective φ A α))
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((1 / (m : ℝ)) • (∑ i : Fin m,
          deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
            Matrix.vecMulVec (A.col i) (A.col i)) + α • 1)) x := by
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        deriv (φ i) ⟪WithLp.toLp 2 (A.col i), z⟫_ℝ • WithLp.toLp 2 (A.col i))
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
          Matrix.vecMulVec (A.col i) (A.col i))) x := by
    intro i
    let a := WithLp.toLp 2 (A.col i)
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪a, z⟫_ℝ) (innerSL ℝ a) x :=
      (innerSL ℝ a).hasFDerivAt
    have h2 : HasDerivAt (deriv (φ i)) (deriv (deriv (φ i)) ⟪a, x⟫_ℝ) ⟪a, x⟫_ℝ :=
      (hφ₂ i ⟪a, x⟫_ℝ).hasDerivAt
    refine ((h2.comp_hasFDerivAt x h1).smul_const a).congr_fderiv ?_
    ext v k
    have hLHS : (((deriv (deriv (φ i)) ⟪a, x⟫_ℝ • innerSL ℝ a).smulRight a) v) k =
        (deriv (deriv (φ i)) ⟪a, x⟫_ℝ * ⟪a, v⟫_ℝ) * A.col i k := by
      simp [ContinuousLinearMap.smulRight_apply, a]
    have hRHS : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (deriv (deriv (φ i)) ⟪a, x⟫_ℝ • Matrix.vecMulVec (A.col i) (A.col i)) v) k =
        ∑ j : Fin n, deriv (deriv (φ i)) ⟪a, x⟫_ℝ * (A.col i k * A.col i j) * v j := by
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp [Matrix.vecMulVec_apply]
    rw [hLHS, hRHS]
    have hin : ⟪a, v⟫_ℝ = ∑ j : Fin n, A.col i j * v j := by
      rw [glm_inner_col_eq_dotProduct]
      rfl
    rw [hin, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin m, deriv (φ i) ⟪WithLp.toLp 2 (A.col i), z⟫_ℝ • WithLp.toLp 2 (A.col i))
      (∑ i : Fin m, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        (deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
          Matrix.vecMulVec (A.col i) (A.col i))) x := by
    refine (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun z ↦
      (Finset.sum_apply z Finset.univ fun i : Fin m ↦ fun z : EuclideanSpace ℝ (Fin n) ↦
        deriv (φ i) ⟪WithLp.toLp 2 (A.col i), z⟫_ℝ • WithLp.toLp 2 (A.col i)).symm
  have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ α • z)
      (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).const_smul α
  have hcomb := ((hsum.const_smul (1 / (m : ℝ))).add hlin).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ gradient_glmObjective hφ₁ A α z)
  refine hcomb.congr_fderiv ?_
  rw [map_add, map_smul, map_sum, map_smul, map_one]
  rfl

/-- If each `φ i` and `deriv (φ i)` are differentiable on `ℝ`, then
`gradient (glmObjective φ A α)` is Fréchet differentiable on `EuclideanSpace ℝ (Fin n)`. -/
theorem differentiable_gradient_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) :
    Differentiable ℝ (gradient (glmObjective φ A α)) :=
  fun x ↦ (hasFDerivAt_gradient_glmObjective hφ₁ hφ₂ A α x).differentiableAt

/-- Outer-product sum formula for the Hessian matrix of `glmObjective φ A α`:
$\nabla^2 f(x) = \frac{1}{m} \sum_{i=1}^m \phi_i''(a_i^\top x) a_i a_i^\top + \alpha I$. -/
theorem hessianMatrix_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (glmObjective φ A α) x =
      (1 / (m : ℝ)) • (∑ i : Fin m,
        deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
          Matrix.vecMulVec (A.col i) (A.col i)) + α • 1 := by
  rw [hessianMatrix_def, (hasFDerivAt_gradient_glmObjective hφ₁ hφ₂ A α x).fderiv,
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm_apply_apply]

private lemma glm_sum_vecMulVec_eq_mul_diagonal {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (d : Fin m → ℝ) :
    (∑ i : Fin m, d i • Matrix.vecMulVec (A.col i) (A.col i)) =
      A * Matrix.diagonal d * Aᵀ := by
  ext r s
  rw [Matrix.mul_assoc]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix-product formula for the Hessian matrix of `glmObjective φ A α`:
$\nabla^2 f(x) = \frac{1}{m} A \,\mathrm{diag}(\phi_i''(a_i^\top x))\, A^\top + \alpha I$. -/
theorem hessianMatrix_glmObjective_eq_mul_diagonal {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (glmObjective φ A α) x =
      (1 / (m : ℝ)) •
        (A * Matrix.diagonal (fun i : Fin m ↦
          deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ) * Aᵀ) + α • 1 := by
  rw [hessianMatrix_glmObjective hφ₁ hφ₂, glm_sum_vecMulVec_eq_mul_diagonal]

/-- Explicit formula for the quadratic form of `hessianMatrix (glmObjective φ A α) x` at `v`:
$\|v\|_{\mathbf{H}(x)}^2 = \frac{1}{m} \sum_{i=1}^m \phi_i''(a_i^\top x) \langle a_i, v\rangle^2 +
\alpha \|v\|^2$. -/
theorem quadNormSq_hessianMatrix_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (hessianMatrix (glmObjective φ A α) x) v =
      (1 / (m : ℝ)) * (∑ i : Fin m,
        deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ *
          ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) + α * ‖v‖ ^ 2 := by
  have hvec : ∀ w : Fin n → ℝ,
      quadNormSq (Matrix.vecMulVec w w) v = ⟪WithLp.toLp 2 w, v⟫_ℝ ^ 2 := by
    intro w
    rw [quadNormSq_eq_dotProduct_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
      Finset.sum_mul, sq]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_quad : ∀ s : Finset (Fin m),
      quadNormSq (∑ i ∈ s,
        deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
          Matrix.vecMulVec (A.col i) (A.col i)) v =
      ∑ i ∈ s, deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ *
        ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, quadNormSq_add_left,
          quadNormSq_smul_left, hvec, ih]
  rw [hessianMatrix_glmObjective hφ₁ hφ₂, quadNormSq_add_left, quadNormSq_smul_left,
    quadNormSq_smul_left, quadNormSq_one, hsum_quad]

/-- Symmetry (`IsHermitian`) of `hessianMatrix (glmObjective φ A α) x`. -/
theorem isHermitian_hessianMatrix_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix (glmObjective φ A α) x).IsHermitian :=
  isHermitian_hessianMatrix (differentiable_glmObjective hφ₁ A α)
    (differentiable_gradient_glmObjective hφ₁ hφ₂ A α x)

/-- Under `0 < α`, `0 ≤ u`, and `∀ i t, u ≤ deriv (deriv (φ i)) t`, the Hessian matrix
`hessianMatrix (glmObjective φ A α) x` is positive definite at every `x`. -/
theorem posDef_hessianMatrix_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix (glmObjective φ A α) x).PosDef := by
  rw [hessianMatrix_glmObjective_eq_mul_diagonal hφ₁ hφ₂, add_comm]
  let d : Fin m → ℝ := fun i ↦ deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ
  have hd : (Matrix.diagonal d).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hu.trans (hlo i _)
  have hAt : A * Matrix.diagonal d * Aᵀ = A * Matrix.diagonal d * Aᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hpsd : ((1 / (m : ℝ)) • (A * Matrix.diagonal d * Aᵀ)).PosSemidef := by
    rw [hAt]
    exact (hd.mul_mul_conjTranspose_same A).smul (by positivity)
  exact (Matrix.PosDef.one.smul hα).add_posSemidef hpsd

/-- Positive semidefiniteness of `hessianMatrix (glmObjective φ A α) x` when `0 ≤ α`, `0 ≤ u`, and
`∀ i t, u ≤ deriv (deriv (φ i)) t`. -/
theorem posSemidef_hessianMatrix_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (x : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix (glmObjective φ A α) x).PosSemidef := by
  rw [hessianMatrix_glmObjective_eq_mul_diagonal hφ₁ hφ₂]
  let d : Fin m → ℝ := fun i ↦ deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ
  have hd : (Matrix.diagonal d).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ hu.trans (hlo i _)
  have hAt : A * Matrix.diagonal d * Aᵀ = A * Matrix.diagonal d * Aᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hpsd₁ : ((1 / (m : ℝ)) • (A * Matrix.diagonal d * Aᵀ)).PosSemidef := by
    rw [hAt]
    exact (hd.mul_mul_conjTranspose_same A).smul (by positivity)
  have hpsd₂ : (α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul hα
  exact hpsd₁.add hpsd₂

/-- Gradient range inclusion (`IsGradInHessianRange`) holds unconditionally for every
$L_2$-regularized GLM with `0 < α` and `0 ≤ u ≤ φ_i''`. -/
theorem isGradInHessianRange_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) :
    IsGradInHessianRange (glmObjective φ A α) :=
  isGradInHessianRange_of_posDef (posDef_hessianMatrix_glmObjective hα hu hφ₁ hφ₂ hlo)

/-- Augmented Newton step regularity (`IsAnmStepRegular`) holds for every weighting matrix `G` and
every iterate sequence `xSeq` on an $L_2$-regularized GLM with `0 < α` and `0 ≤ u ≤ φ_i''`. -/
theorem isAnmStepRegular_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (G : Matrix (Fin n) (Fin n) ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsAnmStepRegular (glmObjective φ A α) G xSeq :=
  isAnmStepRegular_of_posDef (posDef_hessianMatrix_glmObjective hα hu hφ₁ hφ₂ hlo)

/-- Global convexity of `glmObjective φ A α` on `Set.univ` when `0 < α` and `0 ≤ u ≤ φ_i''`. -/
theorem convexOn_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) :
    ConvexOn ℝ Set.univ (glmObjective φ A α) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ differentiable_glmObjective hφ₁ A α x)
    (fun x _ ↦ hasFDerivAt_gradient_glmObjective hφ₁ hφ₂ A α x)
    (fun x _ v ↦ ?_)
  have hH := (posDef_hessianMatrix_glmObjective (A := A) hα hu hφ₁ hφ₂ hlo x).posSemidef
  have heq : ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      ((1 / (m : ℝ)) • (∑ i : Fin m,
        deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ •
          Matrix.vecMulVec (A.col i) (A.col i)) + α • 1) v, v⟫_ℝ =
      quadNormSq (hessianMatrix (glmObjective φ A α) x) v := by
    rw [← hessianMatrix_glmObjective hφ₁ hφ₂ A α x, Matrix.toEuclideanCLM_apply, real_inner_comm,
      quadNormSq_def]
  rw [heq]
  exact quadNormSq_nonneg_of_posSemidef hH v

/-- When every component loss `φ i` is nonnegative (`φ_i : ℝ → ℝ_+`), the regularization term
`(α / 2) * ‖x‖ ^ 2` bounds `glmObjective φ A α x` from below. -/
theorem half_mul_norm_sq_le_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (hφ_nonneg : ∀ i t, 0 ≤ φ i t)
    (x : EuclideanSpace ℝ (Fin n)) :
    (α / 2) * ‖x‖ ^ 2 ≤ glmObjective φ A α x := by
  rw [glmObjective]
  have hsum : 0 ≤ ∑ i : Fin m, φ i ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ :=
    Finset.sum_nonneg fun i _ ↦ hφ_nonneg i _
  have hterm : 0 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, φ i ⟪WithLp.toLp 2 (A.col i), x⟫_ℝ :=
    mul_nonneg (by positivity) hsum
  linarith

/-- When `0 < α` and every component loss `φ i` is nonnegative, `Set.range (glmObjective φ A α)` is
bounded from below (by `0`). -/
theorem bddBelow_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (A : Matrix (Fin n) (Fin m) ℝ) {α : ℝ} (hα : 0 < α) (hφ_nonneg : ∀ i t, 0 ≤ φ i t) :
    BddBelow (Set.range (glmObjective φ A α)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hreg : 0 ≤ (α / 2) * ‖x‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg ‖x‖)
  exact hreg.trans (half_mul_norm_sq_le_glmObjective A α hφ_nonneg x)

/-- Coercive existence of a global minimizer: when `0 < α`, each `φ i` is differentiable, and each
`φ i` is nonnegative, `glmObjective φ A α` attains its global minimum on `Set.univ`. -/
theorem exists_isMinOn_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (A : Matrix (Fin n) (Fin m) ℝ) {α : ℝ} (hα : 0 < α)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ_nonneg : ∀ i t, 0 ≤ φ i t) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), IsMinOn (glmObjective φ A α) Set.univ xStar := by
  let f := glmObjective φ A α
  let R : ℝ := Real.sqrt ((2 / α) * (|f 0| + 1))
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := Metric.mem_closedBall_self hR_nonneg
  have hK_compact : IsCompact K := isCompact_closedBall 0 R
  have hf_cont : Continuous f := continuous_glmObjective hφ₁ A α
  obtain ⟨xStar, _, hxMinK⟩ := hK_compact.exists_isMinOn ⟨0, h0K⟩ hf_cont.continuousOn
  refine ⟨xStar, fun x _ ↦ ?_⟩
  by_cases hxK : x ∈ K
  · exact hxMinK hxK
  · have hlt_norm : R < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hxK
      exact not_le.mp hxK
    have hRsq : R ^ 2 < ‖x‖ ^ 2 := by nlinarith
    have hRsq_eq : R ^ 2 = (2 / α) * (|f 0| + 1) := Real.sq_sqrt (by positivity)
    have hcoerc : |f 0| + 1 < (α / 2) * ‖x‖ ^ 2 := by
      have hmul : (α / 2) * R ^ 2 < (α / 2) * ‖x‖ ^ 2 :=
        mul_lt_mul_of_pos_left hRsq (by positivity)
      rw [hRsq_eq] at hmul
      have hcancel : (α / 2) * ((2 / α) * (|f 0| + 1)) = |f 0| + 1 := by
        field_simp [hα.ne']
      linarith
    have hfx : |f 0| + 1 < f x :=
      hcoerc.trans_le (half_mul_norm_sq_le_glmObjective A α hφ_nonneg x)
    have hxStar0 : f xStar ≤ f 0 := hxMinK h0K
    have hf0_abs : f 0 ≤ |f 0| := le_abs_self (f 0)
    change f xStar ≤ f x
    linarith

/-! ### 3. Second-order Taylor remainder and relative smoothness / convexity -/

private lemma exists_taylor_second_order_mvt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ (gradient f))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      f x = f y + ⟪gradient f y, x - y⟫_ℝ +
        (1 / 2) * quadNormSq (hessianMatrix f (y + t • (x - y))) (x - y) := by
  let v := x - y
  let ψ : ℝ → ℝ := fun t ↦ f (y + t • v) - f y - t * ⟪gradient f y, v⟫_ℝ
  let ψ' : ℝ → ℝ := fun t ↦ ⟪gradient f (y + t • v) - gradient f y, v⟫_ℝ
  let ψ'' : ℝ → ℝ := fun t ↦ quadNormSq (hessianMatrix f (y + t • v)) v
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ y + s • v) v t := fun t ↦
    (((hasDerivAt_id' t).smul_const v).const_add y).congr_deriv (one_smul ℝ v)
  have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have hf_comp : HasDerivAt (fun s : ℝ ↦ f (y + s • v)) ⟪gradient f (y + t • v), v⟫_ℝ t := by
      have hfd := (hf (y + t • v)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hline t)
      exact hfd.congr_deriv InnerProductSpace.toDual_apply_apply
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f y, v⟫_ℝ) ⟪gradient f y, v⟫_ℝ t :=
      ((hasDerivAt_id' t).mul_const ⟪gradient f y, v⟫_ℝ).congr_deriv (one_mul _)
    exact ((hf_comp.sub_const (f y)).sub hlin).congr_deriv (inner_sub_left _ _ _).symm
  have hψ' : ∀ t : ℝ, HasDerivAt ψ' (ψ'' t) t := fun t ↦ by
    have hg_comp : HasDerivAt (fun s : ℝ ↦ ⟪v, gradient f (y + s • v)⟫_ℝ) (ψ'' t) t := by
      have hgd := HasFDerivAt.comp_hasDerivAt t (innerSL ℝ v).hasFDerivAt
        ((hg (y + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t))
      refine hgd.congr_deriv ?_
      change innerSL ℝ v (fderiv ℝ (gradient f) (y + t • v) v) =
        quadNormSq (hessianMatrix f (y + t • v)) v
      rw [innerSL_apply_apply, ← toEuclideanLin_hessianMatrix_apply, quadNormSq_def]
    have hg_comm : HasDerivAt (fun s : ℝ ↦ ⟪gradient f (y + s • v), v⟫_ℝ) (ψ'' t) t :=
      hg_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ real_inner_comm _ _)
    have hsub := hg_comm.sub_const ⟪gradient f y, v⟫_ℝ
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ inner_sub_left _ _ _)
  have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ t).differentiableAt
  have hψ'_diff : Differentiable ℝ ψ' := fun t ↦ (hψ' t).differentiableAt
  have hg2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦
    (hasDerivAt_pow 2 t).congr_deriv (by ring)
  have hg2_cont : Continuous (fun s : ℝ ↦ s ^ 2) := continuous_pow 2
  obtain ⟨t₁, ht₁, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ ψ' zero_lt_one
    hψ_diff.continuous.continuousOn (fun t _ ↦ hψ t) (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
    hg2_cont.continuousOn (fun t _ ↦ hg2 t)
  obtain ⟨t₂, ht₂, hlagrange⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' ht₁.1
    hψ'_diff.continuous.continuousOn (fun t _ ↦ hψ' t)
  refine ⟨t₂, ⟨ht₂.1, ht₂.2.trans ht₁.2⟩, ?_⟩
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = f x - f y - ⟪gradient f y, v⟫_ℝ := by simp [ψ, v]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ']
  have ht₁_ne : t₁ ≠ 0 := ht₁.1.ne'
  rw [hψ'0, sub_zero, sub_zero, eq_div_iff ht₁_ne] at hlagrange
  rw [hψ0, hψ1, sub_zero] at hcauchy
  have h1 : ψ' t₁ = (f x - f y - ⟪gradient f y, v⟫_ℝ) * (2 * t₁) := by linarith
  have h2 : ψ' t₁ = ψ'' t₂ * t₁ := hlagrange.symm
  have h3 : (f x - f y - ⟪gradient f y, v⟫_ℝ) * 2 = ψ'' t₂ :=
    mul_right_cancel₀ ht₁_ne (by linarith)
  dsimp only [ψ'', v] at h3 ⊢
  linarith

/-- Second-order exact Taylor remainder for `glmObjective φ A α` along the segment between `y` and
`x`. -/
theorem exists_glmObjective_taylor_second_order {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (A : Matrix (Fin n) (Fin m) ℝ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      glmObjective φ A α x =
        glmObjective φ A α y + ⟪gradient (glmObjective φ A α) y, x - y⟫_ℝ +
          (1 / 2) * quadNormSq (hessianMatrix (glmObjective φ A α) (y + t • (x - y))) (x - y) :=
  exists_taylor_second_order_mvt (differentiable_glmObjective hφ₁ A α)
    (differentiable_gradient_glmObjective hφ₁ hφ₂ A α) x y

/-- Uniqueness of the global minimizer for any $L_2$-regularized GLM with `0 < α` and
`0 ≤ u ≤ φ_i''`: any two global minimizers on `Set.univ` are equal. -/
theorem eq_of_isMinOn_glmObjective {n m : ℕ} {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : IsMinOn (glmObjective φ A α) Set.univ x₁)
    (hx₂ : IsMinOn (glmObjective φ A α) Set.univ x₂) :
    x₁ = x₂ := by
  have hg₁ : gradient (glmObjective φ A α) x₁ = 0 :=
    gradient_eq_zero_of_isMinOn hx₁ (differentiable_glmObjective hφ₁ A α x₁)
  have hval : glmObjective φ A α x₂ = glmObjective φ A α x₁ :=
    le_antisymm (hx₂ (Set.mem_univ x₁)) (hx₁ (Set.mem_univ x₂))
  obtain ⟨t, _, htaylor⟩ := exists_glmObjective_taylor_second_order hφ₁ hφ₂ A α x₂ x₁
  rw [hval, hg₁, inner_zero_left, add_zero] at htaylor
  have hq0 : quadNormSq (hessianMatrix (glmObjective φ A α) (x₁ + t • (x₂ - x₁))) (x₂ - x₁) = 0 :=
    by linarith
  have hsub0 : x₂ - x₁ = 0 :=
    (quadNormSq_eq_zero_iff_of_posDef
      (posDef_hessianMatrix_glmObjective hα hu hφ₁ hφ₂ hlo _)).mp hq0
  exact (sub_eq_zero.mp hsub0).symm

/-- Two-sided quadratic-form bounds on `hessianMatrix (glmObjective φ A α) w` under
`∀ i t, u ≤ deriv (deriv (φ i)) t ≤ ℓ`. -/
theorem quadNormSq_hessianMatrix_glmObjective_bounds {n m : ℕ} [NeZero m]
    {φ : Fin m → ℝ → ℝ} {A : Matrix (Fin n) (Fin m) ℝ} {α u ℓ : ℝ}
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (hhi : ∀ i t, deriv (deriv (φ i)) t ≤ ℓ)
    (w v : EuclideanSpace ℝ (Fin n)) :
    u * (∑ i : Fin m, ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) + (m : ℝ) * α * ‖v‖ ^ 2 ≤
        (m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) w) v ∧
      (m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) w) v ≤
        ℓ * (∑ i : Fin m, ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) + (m : ℝ) * α * ‖v‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hq := quadNormSq_hessianMatrix_glmObjective hφ₁ hφ₂ A α w v
  have hm_eq : (m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) w) v =
      (∑ i : Fin m, deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), w⟫_ℝ *
        ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) + (m : ℝ) * α * ‖v‖ ^ 2 := by
    rw [hq]
    field_simp [hm_ne]
  rw [hm_eq]
  have hsum_lo : u * (∑ i : Fin m, ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) ≤
      ∑ i : Fin m, deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), w⟫_ℝ *
        ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hlo i _) (sq_nonneg _)
  have hsum_hi : (∑ i : Fin m, deriv (deriv (φ i)) ⟪WithLp.toLp 2 (A.col i), w⟫_ℝ *
        ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) ≤
      ℓ * (∑ i : Fin m, ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hhi i _) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Global relative smoothness and relative convexity of an $L_2$-regularized GLM: when
`[NeZero m]`, `0 < α`, `0 ≤ u ≤ ℓ`, each `φ i` is twice differentiable, and
`u ≤ deriv (deriv (φ i)) t ≤ ℓ`, `glmObjective φ A α` satisfies `IsRelSmoothConvexOn` on `Set.univ`
with constants `glmConvexConst u ℓ A α` and `glmSmoothConst u ℓ A α`. -/
theorem isRelSmoothConvexOn_glmObjective {n m : ℕ} [NeZero m] {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u ℓ : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (hhi : ∀ i t, deriv (deriv (φ i)) t ≤ ℓ) :
    IsRelSmoothConvexOn (glmObjective φ A α) Set.univ
      (glmConvexConst u ℓ A α) (glmSmoothConst u ℓ A α) := by
  refine ⟨glmConvexConst_pos A hα hu huℓ, glmConvexConst_le_glmSmoothConst A hα hu huℓ,
    fun x _ y _ ↦ ?_⟩
  obtain ⟨t, _, htaylor⟩ := exists_glmObjective_taylor_second_order hφ₁ hφ₂ A α x y
  let v := x - y
  let z := y + t • v
  let S : ℝ := ∑ i : Fin m, ⟪WithLp.toLp 2 (A.col i), v⟫_ℝ ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hD_lo : 0 < u * ‖A‖ ^ 2 + (m : ℝ) * α := glm_denom_lo_pos hu hα A
  have hD_hi : 0 < ℓ * ‖A‖ ^ 2 + (m : ℝ) * α := glm_denom_hi_pos hu huℓ hα A
  have hS_le : S ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := glm_sum_sq_inner_col_le A v
  obtain ⟨hz_lo, hz_hi⟩ :=
    quadNormSq_hessianMatrix_glmObjective_bounds (α := α) hφ₁ hφ₂ hlo hhi z v
  obtain ⟨hy_lo, hy_hi⟩ :=
    quadNormSq_hessianMatrix_glmObjective_bounds (α := α) hφ₁ hφ₂ hlo hhi y v
  change u * S + (m : ℝ) * α * ‖v‖ ^ 2 ≤ _ at hz_lo hy_lo
  change _ ≤ ℓ * S + (m : ℝ) * α * ‖v‖ ^ 2 at hz_hi hy_hi
  have hcross : (u * ‖A‖ ^ 2 + (m : ℝ) * α) * (ℓ * S + (m : ℝ) * α * ‖v‖ ^ 2) ≤
      (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) * (u * S + (m : ℝ) * α * ‖v‖ ^ 2) := by
    have hdiff : (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) * (u * S + (m : ℝ) * α * ‖v‖ ^ 2) -
        (u * ‖A‖ ^ 2 + (m : ℝ) * α) * (ℓ * S + (m : ℝ) * α * ‖v‖ ^ 2) =
        (ℓ - u) * ((m : ℝ) * α) * (‖A‖ ^ 2 * ‖v‖ ^ 2 - S) := by ring
    have hnonneg : 0 ≤ (ℓ - u) * ((m : ℝ) * α) * (‖A‖ ^ 2 * ‖v‖ ^ 2 - S) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr huℓ) (by positivity)) (sub_nonneg.mpr hS_le)
    linarith
  have hupper_hess :
      quadNormSq (hessianMatrix (glmObjective φ A α) z) v ≤
        glmSmoothConst u ℓ A α * quadNormSq (hessianMatrix (glmObjective φ A α) y) v := by
    rw [glmSmoothConst, div_mul_eq_mul_div, le_div_iff₀ hD_lo]
    have hmul₁ : (m : ℝ) * (quadNormSq (hessianMatrix (glmObjective φ A α) z) v *
        (u * ‖A‖ ^ 2 + (m : ℝ) * α)) =
        (u * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) z) v) := by ring
    have hmul₂ : (m : ℝ) * ((ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) *
        quadNormSq (hessianMatrix (glmObjective φ A α) y) v) =
        (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) y) v) := by ring
    have hineq : (u * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) z) v) ≤
        (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) y) v) :=
      calc (u * ‖A‖ ^ 2 + (m : ℝ) * α) *
              ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) z) v)
          ≤ (u * ‖A‖ ^ 2 + (m : ℝ) * α) * (ℓ * S + (m : ℝ) * α * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hz_hi hD_lo.le
        _ ≤ (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) * (u * S + (m : ℝ) * α * ‖v‖ ^ 2) := hcross
        _ ≤ (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) *
              ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) y) v) :=
            mul_le_mul_of_nonneg_left hy_lo hD_hi.le
    exact le_of_mul_le_mul_left (by linarith) hm_pos
  have hlower_hess :
      glmConvexConst u ℓ A α * quadNormSq (hessianMatrix (glmObjective φ A α) y) v ≤
        quadNormSq (hessianMatrix (glmObjective φ A α) z) v := by
    rw [glmConvexConst, div_mul_eq_mul_div, div_le_iff₀ hD_hi]
    have hmul₁ : (m : ℝ) * ((u * ‖A‖ ^ 2 + (m : ℝ) * α) *
        quadNormSq (hessianMatrix (glmObjective φ A α) y) v) =
        (u * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) y) v) := by ring
    have hmul₂ : (m : ℝ) * (quadNormSq (hessianMatrix (glmObjective φ A α) z) v *
        (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α)) =
        (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) z) v) := by ring
    have hineq : (u * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) y) v) ≤
        (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) *
          ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) z) v) :=
      calc (u * ‖A‖ ^ 2 + (m : ℝ) * α) *
              ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) y) v)
          ≤ (u * ‖A‖ ^ 2 + (m : ℝ) * α) * (ℓ * S + (m : ℝ) * α * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hy_hi hD_lo.le
        _ ≤ (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) * (u * S + (m : ℝ) * α * ‖v‖ ^ 2) := hcross
        _ ≤ (ℓ * ‖A‖ ^ 2 + (m : ℝ) * α) *
              ((m : ℝ) * quadNormSq (hessianMatrix (glmObjective φ A α) z) v) :=
            mul_le_mul_of_nonneg_left hz_lo hD_hi.le
    exact le_of_mul_le_mul_left (by linarith) hm_pos
  change _ ≤ _ ∧ _ ≤ _
  rw [htaylor]
  dsimp only [z, v] at hupper_hess hlower_hess
  exact ⟨by linarith, by linarith⟩

/-- Sublevel-set relative smoothness and relative convexity of `glmObjective φ A α` on
`levelSet (glmObjective φ A α) G (glmSmoothConst u ℓ A α) ρ x₀ y₀`. -/
theorem isRelSmoothConvexOn_glmObjective_levelSet {n m : ℕ} [NeZero m] {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u ℓ : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (hhi : ∀ i t, deriv (deriv (φ i)) t ≤ ℓ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    IsRelSmoothConvexOn (glmObjective φ A α)
      (levelSet (glmObjective φ A α) G (glmSmoothConst u ℓ A α) ρ x₀ y₀)
      (glmConvexConst u ℓ A α) (glmSmoothConst u ℓ A α) :=
  (isRelSmoothConvexOn_glmObjective hα hu huℓ hφ₁ hφ₂ hlo hhi).mono (Set.subset_univ _)

/-- Global suboptimality bound for an $L_2$-regularized GLM: because `IsRelSmoothConvexOn` holds on
all of `Set.univ`, the dual-Hessian suboptimality bound holds at every point `x`. -/
theorem sub_optVal_glmObjective_le {n m : ℕ} [NeZero m] {φ : Fin m → ℝ → ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {α u ℓ : ℝ} (hα : 0 < α) (hu : 0 ≤ u) (huℓ : u ≤ ℓ)
    (hφ₁ : ∀ i, Differentiable ℝ (φ i)) (hφ₂ : ∀ i, Differentiable ℝ (deriv (φ i)))
    (hφ_nonneg : ∀ i t, 0 ≤ φ i t)
    (hlo : ∀ i t, u ≤ deriv (deriv (φ i)) t) (hhi : ∀ i t, deriv (deriv (φ i)) t ≤ ℓ)
    (x : EuclideanSpace ℝ (Fin n)) :
    glmObjective φ A α x - optVal (glmObjective φ A α) ≤
      (1 / (2 * glmConvexConst u ℓ A α)) *
        quadNormSq (hessianMatrix (glmObjective φ A α) x).pinv
          (gradient (glmObjective φ A α) x) :=
  sub_optVal_le_half_inv_quadNormSq_pinv_of_mem_levelSet
    (G := 1) (L := glmSmoothConst u ℓ A α) (ρ := 1) (x₀ := x) (y₀ := x)
    (convexOn_glmObjective hα hu hφ₁ hφ₂ hlo)
    (differentiable_glmObjective hφ₁ A α)
    (differentiable_gradient_glmObjective hφ₁ hφ₂ A α)
    (exists_isMinOn_glmObjective A hα hφ₁ hφ_nonneg)
    (isRelSmoothConvexOn_glmObjective_levelSet hα hu huℓ hφ₁ hφ₂ hlo hhi 1 1 x x)
    (isGradInHessianRange_glmObjective hα hu hφ₁ hφ₂ hlo)
    (self_mem_levelSet _ 1 _ 1 x x)

/-! ### 4. Concrete nonlinear 2D GLM benchmark (`smoothedHyperbolicLoss`, `smoothedHyperbolicGLM2D`)
-/

/-- The smoothed hyperbolic (pseudo-Huber) scalar loss $\phi(t) = \sqrt{1 + t^2}$. -/
noncomputable def smoothedHyperbolicLoss (t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2)

/-- Definitional unfolding of `smoothedHyperbolicLoss`. -/
theorem smoothedHyperbolicLoss_def (t : ℝ) :
    smoothedHyperbolicLoss t = Real.sqrt (1 + t ^ 2) := rfl

/-- Evaluating `smoothedHyperbolicLoss` at `0` gives `1`. -/
@[simp, grind =]
theorem smoothedHyperbolicLoss_zero : smoothedHyperbolicLoss 0 = 1 := by
  simp [smoothedHyperbolicLoss]

/-- Evenness of `smoothedHyperbolicLoss`. -/
@[simp, grind =]
theorem smoothedHyperbolicLoss_neg (t : ℝ) :
    smoothedHyperbolicLoss (-t) = smoothedHyperbolicLoss t := by
  simp [smoothedHyperbolicLoss]

/-- Sharp lower bound `1 ≤ smoothedHyperbolicLoss t` for all `t : ℝ`. -/
theorem one_le_smoothedHyperbolicLoss (t : ℝ) : 1 ≤ smoothedHyperbolicLoss t := by
  rw [smoothedHyperbolicLoss, Real.one_le_sqrt]
  nlinarith [sq_nonneg t]

/-- Strict lower bound `1 < smoothedHyperbolicLoss t` for `t ≠ 0`. -/
theorem one_lt_smoothedHyperbolicLoss {t : ℝ} (ht : t ≠ 0) : 1 < smoothedHyperbolicLoss t := by
  rw [smoothedHyperbolicLoss]
  have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + t ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by linarith)

/-- Strict positivity `0 < smoothedHyperbolicLoss t` for all `t : ℝ`. -/
theorem smoothedHyperbolicLoss_pos (t : ℝ) : 0 < smoothedHyperbolicLoss t :=
  zero_lt_one.trans_le (one_le_smoothedHyperbolicLoss t)

/-- Nonnegativity `0 ≤ smoothedHyperbolicLoss t` for all `t : ℝ`. -/
theorem smoothedHyperbolicLoss_nonneg (t : ℝ) : 0 ≤ smoothedHyperbolicLoss t :=
  (smoothedHyperbolicLoss_pos t).le

private lemma hasDerivAt_smoothedHyperbolicLoss (t : ℝ) :
    HasDerivAt smoothedHyperbolicLoss (t / Real.sqrt (1 + t ^ 2)) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  refine (hpoly.sqrt hpos).congr_deriv ?_
  exact mul_div_mul_left t (Real.sqrt (1 + t ^ 2)) two_ne_zero

/-- Smooth differentiability of `smoothedHyperbolicLoss` on `ℝ`. -/
theorem differentiable_smoothedHyperbolicLoss : Differentiable ℝ smoothedHyperbolicLoss :=
  fun t ↦ (hasDerivAt_smoothedHyperbolicLoss t).differentiableAt

/-- First derivative formula `deriv smoothedHyperbolicLoss t = t / Real.sqrt (1 + t ^ 2)`. -/
theorem deriv_smoothedHyperbolicLoss (t : ℝ) :
    deriv smoothedHyperbolicLoss t = t / Real.sqrt (1 + t ^ 2) :=
  (hasDerivAt_smoothedHyperbolicLoss t).deriv

/-- The derivative of `smoothedHyperbolicLoss` at `0` vanishes. -/
@[simp, grind =]
theorem deriv_smoothedHyperbolicLoss_zero : deriv smoothedHyperbolicLoss 0 = 0 := by
  simp [deriv_smoothedHyperbolicLoss]

private lemma hasDerivAt_deriv_smoothedHyperbolicLoss (t : ℝ) :
    HasDerivAt (deriv smoothedHyperbolicLoss) ((1 / Real.sqrt (1 + t ^ 2)) ^ 3) t := by
  let s := Real.sqrt (1 + t ^ 2)
  have hs_pos : 0 < s := smoothedHyperbolicLoss_pos t
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hdiv : HasDerivAt (fun r : ℝ ↦ r / Real.sqrt (1 + r ^ 2))
      ((1 * s - t * (t / s)) / s ^ 2) t :=
    (hasDerivAt_id' t).div (hasDerivAt_smoothedHyperbolicLoss t) hs_ne
  have hcongr := hdiv.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r ↦ deriv_smoothedHyperbolicLoss r)
  refine hcongr.congr_deriv ?_
  change (1 * s - t * (t / s)) / s ^ 2 = (1 / s) ^ 3
  field_simp [hs_ne]
  nlinarith [hs_sq]

/-- Differentiability of `deriv smoothedHyperbolicLoss` on `ℝ`. -/
theorem differentiable_deriv_smoothedHyperbolicLoss :
    Differentiable ℝ (deriv smoothedHyperbolicLoss) :=
  fun t ↦ (hasDerivAt_deriv_smoothedHyperbolicLoss t).differentiableAt

/-- Second derivative formula
`deriv (deriv smoothedHyperbolicLoss) t = (1 / Real.sqrt (1 + t ^ 2)) ^ 3`. -/
theorem deriv_deriv_smoothedHyperbolicLoss (t : ℝ) :
    deriv (deriv smoothedHyperbolicLoss) t = (1 / Real.sqrt (1 + t ^ 2)) ^ 3 :=
  (hasDerivAt_deriv_smoothedHyperbolicLoss t).deriv

/-- At `t = 0`, the second derivative of `smoothedHyperbolicLoss` equals `1`. -/
@[simp, grind =]
theorem deriv_deriv_smoothedHyperbolicLoss_zero :
    deriv (deriv smoothedHyperbolicLoss) 0 = 1 := by
  simp [deriv_deriv_smoothedHyperbolicLoss]

/-- Strict positivity `0 < deriv (deriv smoothedHyperbolicLoss) t` for all `t : ℝ`. -/
theorem deriv_deriv_smoothedHyperbolicLoss_pos (t : ℝ) :
    0 < deriv (deriv smoothedHyperbolicLoss) t := by
  rw [deriv_deriv_smoothedHyperbolicLoss]
  have hs : 0 < Real.sqrt (1 + t ^ 2) := smoothedHyperbolicLoss_pos t
  positivity

/-- Nonnegativity `0 ≤ deriv (deriv smoothedHyperbolicLoss) t` for all `t : ℝ`. -/
theorem deriv_deriv_smoothedHyperbolicLoss_nonneg (t : ℝ) :
    0 ≤ deriv (deriv smoothedHyperbolicLoss) t :=
  (deriv_deriv_smoothedHyperbolicLoss_pos t).le

/-- Upper curvature bound `deriv (deriv smoothedHyperbolicLoss) t ≤ 1` for all `t : ℝ`. -/
theorem deriv_deriv_smoothedHyperbolicLoss_le_one (t : ℝ) :
    deriv (deriv smoothedHyperbolicLoss) t ≤ 1 := by
  rw [deriv_deriv_smoothedHyperbolicLoss]
  have h1 : 1 ≤ Real.sqrt (1 + t ^ 2) := one_le_smoothedHyperbolicLoss t
  have hdiv : 1 / Real.sqrt (1 + t ^ 2) ≤ 1 := (div_le_one (zero_lt_one.trans_le h1)).mpr h1
  have hnn : 0 ≤ 1 / Real.sqrt (1 + t ^ 2) := by positivity
  calc (1 / Real.sqrt (1 + t ^ 2)) ^ 3
      ≤ 1 ^ 3 := pow_le_pow_left₀ hnn hdiv 3
    _ = 1 := one_pow 3

/-- Combined curvature bounds `0 ≤ deriv (deriv smoothedHyperbolicLoss) t ≤ 1` for all `t : ℝ`. -/
theorem deriv_deriv_smoothedHyperbolicLoss_bounds (t : ℝ) :
    0 ≤ deriv (deriv smoothedHyperbolicLoss) t ∧
      deriv (deriv smoothedHyperbolicLoss) t ≤ 1 :=
  ⟨deriv_deriv_smoothedHyperbolicLoss_nonneg t, deriv_deriv_smoothedHyperbolicLoss_le_one t⟩

/-- For `t ≠ 0`, `deriv (deriv smoothedHyperbolicLoss) t < 1` strictly. -/
theorem deriv_deriv_smoothedHyperbolicLoss_lt_one {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv smoothedHyperbolicLoss) t < 1 := by
  rw [deriv_deriv_smoothedHyperbolicLoss]
  have h1 : 1 < Real.sqrt (1 + t ^ 2) := one_lt_smoothedHyperbolicLoss ht
  have hdiv : 1 / Real.sqrt (1 + t ^ 2) < 1 := (div_lt_one (zero_lt_one.trans h1)).mpr h1
  have hnn : 0 ≤ 1 / Real.sqrt (1 + t ^ 2) := by positivity
  calc (1 / Real.sqrt (1 + t ^ 2)) ^ 3
      < 1 ^ 3 := pow_lt_pow_left₀ hdiv hnn (by decide)
    _ = 1 := one_pow 3

/-- Concrete two-dimensional (`n = 2, m = 2`) non-quadratic $L_2$-regularized GLM objective built
from `smoothedHyperbolicLoss`, data matrix `![![1, 1], ![1, -2]]`, and regularization `α = 1`. -/
noncomputable def smoothedHyperbolicGLM2D : EuclideanSpace ℝ (Fin 2) → ℝ :=
  glmObjective (fun _ ↦ smoothedHyperbolicLoss) (Matrix.of ![![1, 1], ![1, -2]]) 1

/-- Definitional unfolding of `smoothedHyperbolicGLM2D`. -/
theorem smoothedHyperbolicGLM2D_def :
    smoothedHyperbolicGLM2D =
      glmObjective (fun _ ↦ smoothedHyperbolicLoss) (Matrix.of ![![1, 1], ![1, -2]]) 1 := rfl

/-- Evaluating `smoothedHyperbolicGLM2D` at `0` gives `1`. -/
@[simp, grind =]
theorem smoothedHyperbolicGLM2D_zero : smoothedHyperbolicGLM2D 0 = 1 := by
  simp [smoothedHyperbolicGLM2D]

/-- Convexity of `smoothedHyperbolicGLM2D` on `Set.univ`. -/
theorem convexOn_smoothedHyperbolicGLM2D : ConvexOn ℝ Set.univ smoothedHyperbolicGLM2D :=
  convexOn_glmObjective (u := 0) zero_lt_one le_rfl
    (fun _ ↦ differentiable_smoothedHyperbolicLoss)
    (fun _ ↦ differentiable_deriv_smoothedHyperbolicLoss)
    (fun _ t ↦ deriv_deriv_smoothedHyperbolicLoss_nonneg t)

/-- Differentiability of `smoothedHyperbolicGLM2D`. -/
theorem differentiable_smoothedHyperbolicGLM2D : Differentiable ℝ smoothedHyperbolicGLM2D :=
  differentiable_glmObjective (fun _ ↦ differentiable_smoothedHyperbolicLoss) _ 1

/-- Differentiability of `gradient smoothedHyperbolicGLM2D`. -/
theorem differentiable_gradient_smoothedHyperbolicGLM2D :
    Differentiable ℝ (gradient smoothedHyperbolicGLM2D) :=
  differentiable_gradient_glmObjective
    (fun _ ↦ differentiable_smoothedHyperbolicLoss)
    (fun _ ↦ differentiable_deriv_smoothedHyperbolicLoss) _ 1

/-- Lower boundedness of `Set.range smoothedHyperbolicGLM2D`. -/
theorem bddBelow_smoothedHyperbolicGLM2D : BddBelow (Set.range smoothedHyperbolicGLM2D) :=
  bddBelow_glmObjective _ zero_lt_one (fun _ t ↦ smoothedHyperbolicLoss_nonneg t)

/-- The origin `0` is a global minimizer of `smoothedHyperbolicGLM2D` on `Set.univ`. -/
theorem isMinOn_smoothedHyperbolicGLM2D_zero : IsMinOn smoothedHyperbolicGLM2D Set.univ 0 := by
  intro x _
  change smoothedHyperbolicGLM2D 0 ≤ smoothedHyperbolicGLM2D x
  rw [smoothedHyperbolicGLM2D_zero, smoothedHyperbolicGLM2D_def, glmObjective_def, Fin.sum_univ_two]
  have h0 : 1 ≤ smoothedHyperbolicLoss
      ⟪WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ), 1], ![1, -2]]).col 0), x⟫_ℝ :=
    one_le_smoothedHyperbolicLoss _
  have h1 : 1 ≤ smoothedHyperbolicLoss
      ⟪WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ), 1], ![1, -2]]).col 1), x⟫_ℝ :=
    one_le_smoothedHyperbolicLoss _
  have hnorm : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have hm : (1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [hm]
  linarith

/-- For every nonzero vector `x ≠ 0`, `smoothedHyperbolicGLM2D 0 < smoothedHyperbolicGLM2D x`. -/
theorem lt_smoothedHyperbolicGLM2D_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    smoothedHyperbolicGLM2D 0 < smoothedHyperbolicGLM2D x := by
  rw [smoothedHyperbolicGLM2D_zero, smoothedHyperbolicGLM2D_def, glmObjective_def, Fin.sum_univ_two]
  have h0 : 1 ≤ smoothedHyperbolicLoss
      ⟪WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ), 1], ![1, -2]]).col 0), x⟫_ℝ :=
    one_le_smoothedHyperbolicLoss _
  have h1 : 1 ≤ smoothedHyperbolicLoss
      ⟪WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ), 1], ![1, -2]]).col 1), x⟫_ℝ :=
    one_le_smoothedHyperbolicLoss _
  have hnorm : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hm : (1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [hm]
  linarith

/-- Characterization of the unique global minimizer of `smoothedHyperbolicGLM2D`: `xStar` minimizes
`smoothedHyperbolicGLM2D` on `Set.univ` if and only if `xStar = 0`. -/
@[simp, grind =]
theorem isMinOn_smoothedHyperbolicGLM2D_iff {xStar : EuclideanSpace ℝ (Fin 2)} :
    IsMinOn smoothedHyperbolicGLM2D Set.univ xStar ↔ xStar = 0 := by
  refine ⟨fun hmin ↦ ?_, fun h0 ↦ h0 ▸ isMinOn_smoothedHyperbolicGLM2D_zero⟩
  by_contra hx
  exact (lt_smoothedHyperbolicGLM2D_of_ne_zero hx).not_ge (hmin (Set.mem_univ 0))

/-- Optimal value `optVal smoothedHyperbolicGLM2D = 1`. -/
@[simp, grind =]
theorem optVal_smoothedHyperbolicGLM2D : optVal smoothedHyperbolicGLM2D = 1 := by
  rw [optVal_eq_of_isMinOn isMinOn_smoothedHyperbolicGLM2D_zero, smoothedHyperbolicGLM2D_zero]

/-- Positive definiteness of `hessianMatrix smoothedHyperbolicGLM2D x` at every `x`. -/
theorem posDef_hessianMatrix_smoothedHyperbolicGLM2D (x : EuclideanSpace ℝ (Fin 2)) :
    (hessianMatrix smoothedHyperbolicGLM2D x).PosDef :=
  posDef_hessianMatrix_glmObjective (u := 0) zero_lt_one le_rfl
    (fun _ ↦ differentiable_smoothedHyperbolicLoss)
    (fun _ ↦ differentiable_deriv_smoothedHyperbolicLoss)
    (fun _ t ↦ deriv_deriv_smoothedHyperbolicLoss_nonneg t) x

/-- Global relative smoothness and relative convexity of `smoothedHyperbolicGLM2D` with curvature
bounds `u = 0` and `ℓ = 1`. -/
theorem isRelSmoothConvexOn_smoothedHyperbolicGLM2D :
    IsRelSmoothConvexOn smoothedHyperbolicGLM2D Set.univ
      (glmConvexConst 0 1 (Matrix.of ![![1, 1], ![1, -2]]) 1)
      (glmSmoothConst 0 1 (Matrix.of ![![1, 1], ![1, -2]]) 1) :=
  isRelSmoothConvexOn_glmObjective zero_lt_one le_rfl zero_le_one
    (fun _ ↦ differentiable_smoothedHyperbolicLoss)
    (fun _ ↦ differentiable_deriv_smoothedHyperbolicLoss)
    (fun _ t ↦ deriv_deriv_smoothedHyperbolicLoss_nonneg t)
    (fun _ t ↦ deriv_deriv_smoothedHyperbolicLoss_le_one t)

/-- Strict gap between `glmConvexConst` and `glmSmoothConst` for `smoothedHyperbolicGLM2D`. -/
theorem glmConvexConst_lt_glmSmoothConst_smoothedHyperbolicGLM2D :
    glmConvexConst 0 1 (Matrix.of ![![(1 : ℝ), 1], ![1, -2]]) 1 <
      glmSmoothConst 0 1 (Matrix.of ![![(1 : ℝ), 1], ![1, -2]]) 1 := by
  have hA : (Matrix.of ![![(1 : ℝ), 1], ![1, -2]] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h0
    have : (Matrix.of ![![(1 : ℝ), 1], ![1, -2]] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
      rw [h0]; rfl
    norm_num at this
  obtain ⟨h1, h2⟩ :=
    glmConvexConst_lt_one_and_one_lt_glmSmoothConst (α := 1) zero_lt_one le_rfl zero_lt_one hA
  exact h1.trans h2

/-- Gradient range inclusion (`IsGradInHessianRange`) for `smoothedHyperbolicGLM2D`. -/
theorem isGradInHessianRange_smoothedHyperbolicGLM2D :
    IsGradInHessianRange smoothedHyperbolicGLM2D :=
  isGradInHessianRange_of_posDef posDef_hessianMatrix_smoothedHyperbolicGLM2D

/-- Augmented Newton step regularity (`IsAnmStepRegular`) for `smoothedHyperbolicGLM2D`. -/
theorem isAnmStepRegular_smoothedHyperbolicGLM2D (G : Matrix (Fin 2) (Fin 2) ℝ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) :
    IsAnmStepRegular smoothedHyperbolicGLM2D G xSeq :=
  isAnmStepRegular_of_posDef posDef_hessianMatrix_smoothedHyperbolicGLM2D

/-- For every nonzero iterate `x ≠ 0`, `gradient smoothedHyperbolicGLM2D x ≠ 0`. -/
theorem gradient_smoothedHyperbolicGLM2D_ne_zero_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    gradient smoothedHyperbolicGLM2D x ≠ 0 := by
  intro hg0
  have hlow := isRelSmoothConvexOn_smoothedHyperbolicGLM2D.lower_bound
    (Set.mem_univ 0) (Set.mem_univ x)
  rw [hg0, inner_zero_left, add_zero] at hlow
  have hnn : 0 ≤ (glmConvexConst 0 1 (Matrix.of ![![1, 1], ![1, -2]]) 1 / 2) *
      quadNormSq (hessianMatrix smoothedHyperbolicGLM2D x) (0 - x) :=
    mul_nonneg
      (div_nonneg isRelSmoothConvexOn_smoothedHyperbolicGLM2D.mu_pos.le zero_le_two)
      (quadNormSq_nonneg_of_posSemidef
        (posDef_hessianMatrix_smoothedHyperbolicGLM2D x).posSemidef (0 - x))
  have hlt := lt_smoothedHyperbolicGLM2D_of_ne_zero hx
  linarith

private lemma smoothedHyperbolicGLM2D_init_ne_zero :
    (WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have hcoord : (WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)).ofLp 0 =
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h0
  norm_num at hcoord

/-- At the initial benchmark point `x₀ = WithLp.toLp 2 ![1, 1]`, the gradient of
`smoothedHyperbolicGLM2D` is nonzero. -/
theorem gradient_smoothedHyperbolicGLM2D_init_ne_zero :
    gradient smoothedHyperbolicGLM2D (WithLp.toLp 2 ![(1 : ℝ), 1]) ≠ 0 :=
  gradient_smoothedHyperbolicGLM2D_ne_zero_of_ne_zero smoothedHyperbolicGLM2D_init_ne_zero

/-- Non-constancy of the Hessian of `smoothedHyperbolicGLM2D`, witnessing that
`smoothedHyperbolicGLM2D` is genuinely non-quadratic. -/
theorem hessianMatrix_smoothedHyperbolicGLM2D_nonconstant :
    hessianMatrix smoothedHyperbolicGLM2D (WithLp.toLp 2 ![(1 : ℝ), 1]) ≠
      hessianMatrix smoothedHyperbolicGLM2D 0 := by
  intro heq
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  dsimp only [smoothedHyperbolicGLM2D] at hentry
  rw [hessianMatrix_glmObjective (fun _ ↦ differentiable_smoothedHyperbolicLoss)
        (fun _ ↦ differentiable_deriv_smoothedHyperbolicLoss),
      hessianMatrix_glmObjective (fun _ ↦ differentiable_smoothedHyperbolicLoss)
        (fun _ ↦ differentiable_deriv_smoothedHyperbolicLoss)] at hentry
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.col_apply, Matrix.one_apply_eq, smul_eq_mul, inner_zero_right,
    deriv_deriv_smoothedHyperbolicLoss_zero] at hentry
  have hin0 : ⟪WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ), 1], ![1, -2]]).col 0),
      WithLp.toLp 2 ![(1 : ℝ), 1]⟫_ℝ = 2 := by
    rw [glm_inner_col_eq_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hin1 : ⟪WithLp.toLp 2 ((Matrix.of ![![(1 : ℝ), 1], ![1, -2]]).col 1),
      WithLp.toLp 2 ![(1 : ℝ), 1]⟫_ℝ = -1 := by
    rw [glm_inner_col_eq_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  rw [hin0, hin1] at hentry
  have hlt0 : deriv (deriv smoothedHyperbolicLoss) 2 < 1 :=
    deriv_deriv_smoothedHyperbolicLoss_lt_one (by norm_num)
  have hlt1 : deriv (deriv smoothedHyperbolicLoss) (-1) < 1 :=
    deriv_deriv_smoothedHyperbolicLoss_lt_one (by norm_num)
  norm_num at hentry
  linarith

/-- Bundled non-vacuity verification that the concrete two-dimensional nonlinear GLM
`smoothedHyperbolicGLM2D` simultaneously satisfies convexity, twice differentiability, lower
boundedness, unique global minimization at `0`, nonvanishing initial gradient at `![1, 1]`,
everywhere positive-definite and non-constant Hessian, global and sublevel-set relative
smoothness/convexity with `u = 0, ℓ = 1` (with strict gap `μ < L`), gradient range inclusion, and
step regularity. -/
theorem smoothedHyperbolicGLM2D_assumptions (G : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin 2)) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -2]]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ConvexOn ℝ Set.univ smoothedHyperbolicGLM2D ∧
    Differentiable ℝ smoothedHyperbolicGLM2D ∧
    Differentiable ℝ (gradient smoothedHyperbolicGLM2D) ∧
    BddBelow (Set.range smoothedHyperbolicGLM2D) ∧
    (∃ xStar, IsMinOn smoothedHyperbolicGLM2D Set.univ xStar) ∧
    (∀ xStar, IsMinOn smoothedHyperbolicGLM2D Set.univ xStar ↔ xStar = 0) ∧
    x₀ ≠ 0 ∧
    gradient smoothedHyperbolicGLM2D x₀ ≠ 0 ∧
    (∀ x, (hessianMatrix smoothedHyperbolicGLM2D x).PosDef) ∧
    hessianMatrix smoothedHyperbolicGLM2D x₀ ≠ hessianMatrix smoothedHyperbolicGLM2D 0 ∧
    glmConvexConst 0 1 A 1 < glmSmoothConst 0 1 A 1 ∧
    IsRelSmoothConvexOn smoothedHyperbolicGLM2D Set.univ
      (glmConvexConst 0 1 A 1) (glmSmoothConst 0 1 A 1) ∧
    IsRelSmoothConvexOn smoothedHyperbolicGLM2D
      (levelSet smoothedHyperbolicGLM2D G (glmSmoothConst 0 1 A 1) ρ x₀ y₀)
      (glmConvexConst 0 1 A 1) (glmSmoothConst 0 1 A 1) ∧
    IsGradInHessianRange smoothedHyperbolicGLM2D ∧
    (∀ xSeq, IsAnmStepRegular smoothedHyperbolicGLM2D G xSeq) := by
  dsimp only
  exact ⟨convexOn_smoothedHyperbolicGLM2D, differentiable_smoothedHyperbolicGLM2D,
    differentiable_gradient_smoothedHyperbolicGLM2D, bddBelow_smoothedHyperbolicGLM2D,
    ⟨0, isMinOn_smoothedHyperbolicGLM2D_zero⟩, fun _ ↦ isMinOn_smoothedHyperbolicGLM2D_iff,
    smoothedHyperbolicGLM2D_init_ne_zero, gradient_smoothedHyperbolicGLM2D_init_ne_zero,
    posDef_hessianMatrix_smoothedHyperbolicGLM2D,
    hessianMatrix_smoothedHyperbolicGLM2D_nonconstant,
    glmConvexConst_lt_glmSmoothConst_smoothedHyperbolicGLM2D,
    isRelSmoothConvexOn_smoothedHyperbolicGLM2D,
    isRelSmoothConvexOn_smoothedHyperbolicGLM2D.mono (Set.subset_univ _),
    isGradInHessianRange_smoothedHyperbolicGLM2D,
    isAnmStepRegular_smoothedHyperbolicGLM2D G⟩

end Papers.arxiv_2205_11033
