module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Tadej Kanduc, Maria Lucia
   Sampoli, Alessandra Sestini, "IgA-BEM for 3D Helmholtz problems on multi-patch domains using
   B-spline tailored numerical integration", arXiv:2204.03940 (v2),
   https://arxiv.org/abs/2204.03940. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03940.SingularKernels
public import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Derivative-Free B-Spline Quasi-Interpolation

This module formalizes Section 4.2 of `arXiv:2204.03940v2` under standard Lean axioms:

1. **Derivative-free bivariate B-spline quasi-interpolation (`qiMatrix`, `qiCoeffVec`,
   `qiSpline`)**: exact Kronecker-product definition of $\hat{C}^{(p)}$, transpose and direct
   Kronecker factorizations `(qiMatrix ...)ᵀ = (A₂ᵀ - B₂ᵀ * D₂) ⊗ₖ (A₁ᵀ - B₁ᵀ * D₁)` and
   `qiMatrix ... = (A₂ - D₂ᵀ * B₂) ⊗ₖ (A₁ - D₁ᵀ * B₁)`, iterated univariate slice representation
   `qiSpline_eq_iterated_univQISpline`, and tensor-product separability `qiSpline_separable`.
2. **Mixed partial derivatives, supremum norm, and quasi-interpolation error analysis**:
   coordinate-directional mixed partial derivatives `mixedPartial`, supremum norm `supNormOn`,
   the bivariate quasi-interpolation error bound formula `qiErrorBoundFormula`, unconditional
   pointwise proof `clampedLinearQI_errorboundQI` on `paramRect` for the genuine clamped
   bi-linear B-spline quasi-interpolant `clampedLinearQISpline`, and asymptotic convergence order
   bounds `qiErrorBoundFormula_le_max_H` and `qiErrorBoundFormula_le_max_nu`.

## Main declarations

* `Papers.arxiv_2204_03940.qiMatrix`, `Papers.arxiv_2204_03940.qiCoeffVec`,
  `Papers.arxiv_2204_03940.qiSpline`, `Papers.arxiv_2204_03940.univQISpline`
* `Papers.arxiv_2204_03940.qiMatrix_transpose_eq_kronecker`,
  `Papers.arxiv_2204_03940.qiMatrix_eq_kronecker`,
  `Papers.arxiv_2204_03940.qiSpline_eq_iterated_univQISpline`,
  `Papers.arxiv_2204_03940.qiSpline_separable`
* `Papers.arxiv_2204_03940.mixedPartial`, `Papers.arxiv_2204_03940.supNormOn`,
  `Papers.arxiv_2204_03940.isCompact_paramRect`,
  `Papers.arxiv_2204_03940.qiErrorBoundFormula`,
  `Papers.arxiv_2204_03940.uniformBreakpoint`,
  `Papers.arxiv_2204_03940.clampedLinearQISpline`,
  `Papers.arxiv_2204_03940.clampedLinearQI_errorboundQI`,
  `Papers.arxiv_2204_03940.qiErrorBoundFormula_le_max_H`,
  `Papers.arxiv_2204_03940.qiErrorBoundFormula_le_max_nu`

## Source correspondence

`Main_rev_all.tex` (`arXiv:2204.03940v2`):
* Section 4.2 (lines 512–534): , , , and the
  convergence order statement on line 533.

## Formalization notes

None in this module (see `Papers/arxiv_2204_03940/README.md#formalization-notes` for Section 4.3
notes).
-/

public section

namespace Papers.arxiv_2204_03940

open Filter InnerProductSpace MeasureTheory Metric Set WithLp
open scoped ContDiff Kronecker Matrix RealInnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

noncomputable section

/-! ### 1. Derivative-Free B-Spline Quasi-Interpolation Matrices and Tensor-Product Splines -/

/-- Derivative-free bivariate quasi-interpolation matrix
$\hat{C}^{(p)} = \bigl((\hat{A}_2^\top \otimes \hat{A}_1^\top) -
(\hat{A}_2^\top \otimes (\hat{B}_1^\top D_{t_1})) -
((\hat{B}_2^\top D_{t_2}) \otimes \hat{A}_1^\top) +
((\hat{B}_2^\top D_{t_2}) \otimes (\hat{B}_1^\top D_{t_1}))\bigr)^\top$ built from directional
Hermite matrices $\hat{A}_i, \hat{B}_i$ and finite-difference matrices $D_{t_i}$. -/
def qiMatrix {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ) :
    Matrix (N₂ × N₁) (J₂ × J₁) ℝ :=
  ((A₂ᵀ ⊗ₖ A₁ᵀ) - (A₂ᵀ ⊗ₖ (B₁ᵀ * D₁)) - ((B₂ᵀ * D₂) ⊗ₖ A₁ᵀ) +
    ((B₂ᵀ * D₂) ⊗ₖ (B₁ᵀ * D₁)))ᵀ

theorem qiMatrix_def {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ) :
    qiMatrix A₁ B₁ D₁ A₂ B₂ D₂ =
      ((A₂ᵀ ⊗ₖ A₁ᵀ) - (A₂ᵀ ⊗ₖ (B₁ᵀ * D₁)) - ((B₂ᵀ * D₂) ⊗ₖ A₁ᵀ) +
        ((B₂ᵀ * D₂) ⊗ₖ (B₁ᵀ * D₁)))ᵀ := by rfl

/-- Vector of bivariate quasi-interpolation B-spline coefficients
$\boldsymbol{\lambda} = (\hat{C}^{(p)})^\top \mathbf{f}$ indexed in lexicographical order. -/
def qiCoeffVec {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (f_vec : N₂ × N₁ → ℝ) : J₂ × J₁ → ℝ :=
  (qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec f_vec

theorem qiCoeffVec_def {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ) :
    qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ =
      fun f_vec ↦ (qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec f_vec := by rfl

@[simp]
theorem qiCoeffVec_apply {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (f_vec : N₂ × N₁ → ℝ) (ij : J₂ × J₁) :
    qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ f_vec ij =
      (qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ.mulVec f_vec ij := by rfl

/-- Tensor-product bivariate quasi-interpolant
$\sigma_f(\mathbf{t}) = \sum_{\mathbf{i}} \lambda_{\mathbf{i}} \hat{B}_{1, i_1}(t_1)
\hat{B}_{2, i_2}(t_2)$ evaluated at $\mathbf{t} \in \mathbb{R}^2$. -/
def qiSpline {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂] [Fintype J₁] [Fintype J₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (B₁_hat : J₁ → ℝ → ℝ) (B₂_hat : J₂ → ℝ → ℝ)
    (f_vec : N₂ × N₁ → ℝ) (t : ℝ²) : ℝ :=
  ∑ ij : J₂ × J₁,
    qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ f_vec ij * (B₁_hat ij.2 (t 0) * B₂_hat ij.1 (t 1))

theorem qiSpline_def {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂] [Fintype J₁] [Fintype J₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (B₁_hat : J₁ → ℝ → ℝ) (B₂_hat : J₂ → ℝ → ℝ) (f_vec : N₂ × N₁ → ℝ) :
    qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat f_vec = fun t ↦
      ∑ ij : J₂ × J₁,
        qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ f_vec ij * (B₁_hat ij.2 (t 0) * B₂_hat ij.1 (t 1)) := by
  rfl

@[simp]
theorem qiSpline_apply {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂] [Fintype J₁] [Fintype J₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (B₁_hat : J₁ → ℝ → ℝ) (B₂_hat : J₂ → ℝ → ℝ) (f_vec : N₂ × N₁ → ℝ) (t : ℝ²) :
    qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat f_vec t =
      ∑ ij : J₂ × J₁,
        qiCoeffVec A₁ B₁ D₁ A₂ B₂ D₂ f_vec ij * (B₁_hat ij.2 (t 0) * B₂_hat ij.1 (t 1)) := by
  rfl

/-- Univariate derivative-free quasi-interpolant
$\sigma_g(s) = \sum_j ((A^\top - B^\top D) \mathbf{g})_j \hat{B}_j(s)$. -/
def univQISpline {N J : Type*} [Fintype N] [Fintype J]
    (A B : Matrix N J ℝ) (D : Matrix N N ℝ) (B_hat : J → ℝ → ℝ) (g_vec : N → ℝ) (s : ℝ) : ℝ :=
  ∑ j : J, ((Aᵀ - Bᵀ * D).mulVec g_vec j) * B_hat j s

theorem univQISpline_def {N J : Type*} [Fintype N] [Fintype J]
    (A B : Matrix N J ℝ) (D : Matrix N N ℝ) (B_hat : J → ℝ → ℝ) (g_vec : N → ℝ) :
    univQISpline A B D B_hat g_vec =
      fun s ↦ ∑ j : J, ((Aᵀ - Bᵀ * D).mulVec g_vec j) * B_hat j s := by rfl

@[simp]
theorem univQISpline_apply {N J : Type*} [Fintype N] [Fintype J]
    (A B : Matrix N J ℝ) (D : Matrix N N ℝ) (B_hat : J → ℝ → ℝ) (g_vec : N → ℝ) (s : ℝ) :
    univQISpline A B D B_hat g_vec s =
      ∑ j : J, ((Aᵀ - Bᵀ * D).mulVec g_vec j) * B_hat j s := by rfl

/-- Exact Kronecker factorization of the transposed bivariate quasi-interpolation matrix:
$(\hat{C}^{(p)})^\top = (\hat{A}_2^\top - \hat{B}_2^\top D_{t_2}) \otimes
(\hat{A}_1^\top - \hat{B}_1^\top D_{t_1})$. -/
theorem qiMatrix_transpose_eq_kronecker {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ) :
    (qiMatrix A₁ B₁ D₁ A₂ B₂ D₂)ᵀ = (A₂ᵀ - B₂ᵀ * D₂) ⊗ₖ (A₁ᵀ - B₁ᵀ * D₁) := by
  ext ⟨j₂, j₁⟩ ⟨n₂, n₁⟩
  rw [qiMatrix_def, Matrix.transpose_transpose]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply]; ring

/-- Exact Kronecker factorization of the bivariate quasi-interpolation matrix:
$\hat{C}^{(p)} = (\hat{A}_2 - D_{t_2}^\top \hat{B}_2) \otimes
(\hat{A}_1 - D_{t_1}^\top \hat{B}_1)$. -/
theorem qiMatrix_eq_kronecker {N₁ N₂ J₁ J₂ : Type*} [Fintype N₁] [Fintype N₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ) :
    qiMatrix A₁ B₁ D₁ A₂ B₂ D₂ = (A₂ - D₂ᵀ * B₂) ⊗ₖ (A₁ - D₁ᵀ * B₁) := by
  rw [← Matrix.transpose_transpose (qiMatrix A₁ B₁ D₁ A₂ B₂ D₂), qiMatrix_transpose_eq_kronecker]
  ext ⟨n₂, n₁⟩ ⟨j₂, j₁⟩
  simp only [Matrix.transpose_apply, Matrix.kronecker_apply, Matrix.sub_apply, Matrix.mul_apply]
  simp_rw [mul_comm (B₁ _ j₁), mul_comm (B₂ _ j₂)]

/-- Iterated univariate slice evaluation of `qiSpline`: applying `qiSpline` to `f_vec` at
`t = (t₀, t₁)` coincides with applying `univQISpline` in the first direction to the vector of
second-direction `univQISpline` values at `t₁`. -/
theorem qiSpline_eq_iterated_univQISpline {N₁ N₂ J₁ J₂ : Type*}
    [Fintype N₁] [Fintype N₂] [Fintype J₁] [Fintype J₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (B₁_hat : J₁ → ℝ → ℝ) (B₂_hat : J₂ → ℝ → ℝ) (f_vec : N₂ × N₁ → ℝ) (t : ℝ²) :
    qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat f_vec t =
      univQISpline A₁ B₁ D₁ B₁_hat
        (fun n₁ ↦ univQISpline A₂ B₂ D₂ B₂_hat (fun n₂ ↦ f_vec (n₂, n₁)) (t 1)) (t 0) := by
  let M₁ : J₁ → N₁ → ℝ := fun j₁ n₁ ↦ (A₁ᵀ - B₁ᵀ * D₁) j₁ n₁
  let M₂ : J₂ → N₂ → ℝ := fun j₂ n₂ ↦ (A₂ᵀ - B₂ᵀ * D₂) j₂ n₂
  rw [qiSpline_apply, univQISpline_apply]
  simp only [qiCoeffVec_apply, qiMatrix_transpose_eq_kronecker, univQISpline_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
  change (∑ j₂ : J₂, ∑ j₁ : J₁,
      (∑ n₂ : N₂, ∑ n₁ : N₁, M₂ j₂ n₂ * M₁ j₁ n₁ * f_vec (n₂, n₁)) *
        (B₁_hat j₁ (t 0) * B₂_hat j₂ (t 1))) =
    ∑ j₁ : J₁,
      (∑ n₁ : N₁, M₁ j₁ n₁ * ∑ j₂ : J₂, (∑ n₂ : N₂, M₂ j₂ n₂ * f_vec (n₂, n₁)) * B₂_hat j₂ (t 1)) *
        B₁_hat j₁ (t 0)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ by ring

/-- Tensor-product separability of `qiSpline`: when breakpoint values factor as
`f_vec (n₂, n₁) = f₁ n₁ * f₂ n₂`, the bivariate quasi-interpolant factors into the product of the
two directional univariate quasi-interpolants. -/
theorem qiSpline_separable {N₁ N₂ J₁ J₂ : Type*}
    [Fintype N₁] [Fintype N₂] [Fintype J₁] [Fintype J₂]
    (A₁ B₁ : Matrix N₁ J₁ ℝ) (D₁ : Matrix N₁ N₁ ℝ)
    (A₂ B₂ : Matrix N₂ J₂ ℝ) (D₂ : Matrix N₂ N₂ ℝ)
    (B₁_hat : J₁ → ℝ → ℝ) (B₂_hat : J₂ → ℝ → ℝ)
    {f_vec : N₂ × N₁ → ℝ} {f₁ : N₁ → ℝ} {f₂ : N₂ → ℝ}
    (hf : ∀ p : N₂ × N₁, f_vec p = f₁ p.2 * f₂ p.1) (t : ℝ²) :
    qiSpline A₁ B₁ D₁ A₂ B₂ D₂ B₁_hat B₂_hat f_vec t =
      univQISpline A₁ B₁ D₁ B₁_hat f₁ (t 0) * univQISpline A₂ B₂ D₂ B₂_hat f₂ (t 1) := by
  rw [qiSpline_eq_iterated_univQISpline]
  let U₂ := univQISpline A₂ B₂ D₂ B₂_hat f₂ (t 1)
  have h₂ : ∀ n₁ : N₁, univQISpline A₂ B₂ D₂ B₂_hat (fun n₂ ↦ f_vec (n₂, n₁)) (t 1) =
      f₁ n₁ * U₂ := fun n₁ ↦ by
    simp only [U₂, univQISpline_apply, Matrix.mulVec, dotProduct, hf]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ by ring
  simp_rw [h₂]
  change univQISpline A₁ B₁ D₁ B₁_hat (fun n₁ ↦ f₁ n₁ * U₂) (t 0) =
    univQISpline A₁ B₁ D₁ B₁_hat f₁ (t 0) * U₂
  simp only [univQISpline_apply, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ by ring

/-! ### 2. Mixed Partial Derivatives, Supremum Norm, and Clamped Bi-Linear QI Error Bound -/

/-- Directional mixed partial derivative $\partial^{i_1, i_2} f(\mathbf{t}) =
\partial^{i_1 + i_2} f / (\partial t_1^{i_1} \partial t_2^{i_2})(\mathbf{t})$ on
`ℝ² = EuclideanSpace ℝ (Fin 2)`. -/
def mixedPartial (i₁ i₂ : ℕ) (f : ℝ² → ℝ) (t : ℝ²) : ℝ :=
  ((fun (g : ℝ² → ℝ) (p : ℝ²) ↦ fderiv ℝ g p (EuclideanSpace.single 0 1))^[i₁]
    ((fun (g : ℝ² → ℝ) (p : ℝ²) ↦ fderiv ℝ g p (EuclideanSpace.single 1 1))^[i₂] f)) t

theorem mixedPartial_def (i₁ i₂ : ℕ) (f : ℝ² → ℝ) :
    mixedPartial i₁ i₂ f =
      (fun (g : ℝ² → ℝ) (p : ℝ²) ↦ fderiv ℝ g p (EuclideanSpace.single 0 1))^[i₁]
        ((fun (g : ℝ² → ℝ) (p : ℝ²) ↦ fderiv ℝ g p (EuclideanSpace.single 1 1))^[i₂] f) := by
  rfl

@[simp]
theorem mixedPartial_zero_zero (f : ℝ² → ℝ) (t : ℝ²) : mixedPartial 0 0 f t = f t := by rfl

@[simp]
theorem mixedPartial_succ_left (i₁ i₂ : ℕ) (f : ℝ² → ℝ) (t : ℝ²) :
    mixedPartial (i₁ + 1) i₂ f t =
      fderiv ℝ (mixedPartial i₁ i₂ f) t (EuclideanSpace.single 0 1) := by
  simp only [mixedPartial_def, Function.iterate_succ_apply']

@[simp]
theorem mixedPartial_zero_succ (i₂ : ℕ) (f : ℝ² → ℝ) (t : ℝ²) :
    mixedPartial 0 (i₂ + 1) f t =
      fderiv ℝ (mixedPartial 0 i₂ f) t (EuclideanSpace.single 1 1) := by
  simp only [mixedPartial_def, Function.iterate_zero_apply, Function.iterate_succ_apply']

private lemma contDiff_dirDeriv {m k : ℕ} {g : ℝ² → ℝ} (v : ℝ²)
    (hg : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g) (hkm : k ≤ m) :
    ContDiff ℝ ((k : ℕ) : ℕ∞) (fun p : ℝ² ↦ fderiv ℝ g p v) := by
  have hf : ContDiff ℝ ((m : ℕ) : ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (m := ((m : ℕ) : ℕ∞)) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hf).of_le (by norm_cast)

/-- If `f : ℝ² → ℝ` is $C^m$ with `i₁ + i₂ ≤ m`, then `mixedPartial i₁ i₂ f` is $C^{m - (i₁ + i₂)}$
(and in particular continuous on `ℝ²`). -/
theorem contDiff_mixedPartial {i₁ i₂ m : ℕ} {f : ℝ² → ℝ}
    (hf : ContDiff ℝ ((m : ℕ) : ℕ∞) f) (hm : i₁ + i₂ ≤ m) :
    ContDiff ℝ ((m - (i₁ + i₂) : ℕ) : ℕ∞) (mixedPartial i₁ i₂ f) := by
  have h₂ : ∀ j₂ (hm₂ : j₂ ≤ m),
      ContDiff ℝ ((m - j₂ : ℕ) : ℕ∞) (mixedPartial 0 j₂ f) := by
    intro j₂
    induction j₂ with
    | zero => intro _; simpa [mixedPartial_def] using hf
    | succ j₂ ih =>
      intro hm₂
      have hprev := ih (Nat.le_of_succ_le hm₂)
      have heq : ((m - j₂ : ℕ) : ℕ∞) = (((m - (j₂ + 1)) + 1 : ℕ) : ℕ∞) := by congr 1; omega
      rw [heq] at hprev
      have hstep := contDiff_dirDeriv (EuclideanSpace.single 1 1) hprev le_rfl
      simpa [funext (mixedPartial_zero_succ j₂ f)] using hstep
  induction i₁ with
  | zero => simpa using h₂ i₂ (by omega)
  | succ i₁ ih =>
    have hprev := ih (by omega)
    have heq : ((m - (i₁ + i₂) : ℕ) : ℕ∞) = (((m - (i₁ + 1 + i₂)) + 1 : ℕ) : ℕ∞) := by
      congr 1; omega
    rw [heq] at hprev
    have hstep := contDiff_dirDeriv (EuclideanSpace.single 0 1) hprev le_rfl
    simpa [funext (mixedPartial_succ_left i₁ i₂ f)] using hstep

/-- Supremum norm $\|f\|_{\infty, R} = \sup_{\mathbf{t} \in R} |f(\mathbf{t})|$ on a subset
$R \subseteq \mathbb{R}^2$. -/
def supNormOn (f : ℝ² → ℝ) (R : Set ℝ²) : ℝ :=
  sSup ((fun t : ℝ² ↦ |f t|) '' R)

theorem supNormOn_def (f : ℝ² → ℝ) :
    supNormOn f = fun R ↦ sSup ((fun t : ℝ² ↦ |f t|) '' R) := by rfl

@[simp]
theorem supNormOn_apply (f : ℝ² → ℝ) (R : Set ℝ²) :
    supNormOn f R = sSup ((fun t : ℝ² ↦ |f t|) '' R) := by rfl

/-- `supNormOn f R` is always nonnegative. -/
theorem supNormOn_nonneg (f : ℝ² → ℝ) (R : Set ℝ²) : 0 ≤ supNormOn f R := by
  rw [supNormOn_apply]
  exact Real.sSup_nonneg fun y hy ↦ by rcases hy with ⟨t, _, rfl⟩; exact abs_nonneg _

/-- On a compact set `R`, any function `f` continuous on `R` satisfies `|f t| ≤ supNormOn f R` at
every `t ∈ R`. -/
theorem le_supNormOn {f : ℝ² → ℝ} {R : Set ℝ²} (hR : IsCompact R) (hf : ContinuousOn f R)
    {t : ℝ²} (ht : t ∈ R) : |f t| ≤ supNormOn f R :=
  le_csSup (hR.image_of_continuousOn hf.abs).bddAbove ⟨t, ht, rfl⟩

/-- Monotonicity of `supNormOn` with respect to domain inclusion inside a compact set `R₀` on which
`f` is continuous. -/
theorem supNormOn_mono {f : ℝ² → ℝ} {R R₀ : Set ℝ²} (hR₀ : IsCompact R₀)
    (hf : ContinuousOn f R₀) (hsub : R ⊆ R₀) :
    supNormOn f R ≤ supNormOn f R₀ := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · rw [supNormOn_apply, image_empty, Real.sSup_empty]
    exact supNormOn_nonneg f R₀
  · rw [supNormOn_apply]
    exact csSup_le (hne.image _) fun y hy ↦ by
      rcases hy with ⟨t, ht, rfl⟩
      exact le_supNormOn hR₀ hf (hsub ht)

/-- Every axis-aligned parametric rectangle `paramRect a₁ a₂ H₁ H₂` is compact in `ℝ²`. -/
theorem isCompact_paramRect (a₁ a₂ H₁ H₂ : ℝ) : IsCompact (paramRect a₁ a₂ H₁ H₂) := by
  let φ : ℝ × ℝ → ℝ² := fun z ↦ z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1
  have hφ : Continuous φ :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have himg : φ '' (Icc a₁ (a₁ + H₁) ×ˢ Icc a₂ (a₂ + H₂)) = paramRect a₁ a₂ H₁ H₂ := by
    ext p; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      rw [mem_paramRect_iff]
      simp [φ, hx, hy]
    · intro hp
      rw [mem_paramRect_iff] at hp
      refine ⟨(p 0, p 1), ⟨hp.1, hp.2⟩, ?_⟩
      ext i; fin_cases i <;> simp [φ]
  rw [← himg]
  exact (isCompact_Icc.prod isCompact_Icc).image hφ

/-- Uniform-breakpoint bivariate quasi-interpolation error bound formula on $R$:
$\|\partial^{p_1+1, 0} f\|_{\infty, R} (H_1 / (\nu_1 - 1))^{p_1+1} +
\|\partial^{0, p_2+1} f\|_{\infty, R} (H_2 / (\nu_2 - 1))^{p_2+1} +
\|\partial^{p_1+1, p_2+1} f\|_{\infty, R} (H_1 / (\nu_1 - 1))^{p_1+1}
(H_2 / (\nu_2 - 1))^{p_2+1}$. -/
def qiErrorBoundFormula (p₁ p₂ ν₁ ν₂ : ℕ) (H₁ H₂ : ℝ) (f : ℝ² → ℝ) (R : Set ℝ²) : ℝ :=
  supNormOn (mixedPartial (p₁ + 1) 0 f) R * (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) +
    supNormOn (mixedPartial 0 (p₂ + 1) f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) +
    supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R *
      (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1)

theorem qiErrorBoundFormula_def (p₁ p₂ ν₁ ν₂ : ℕ) (H₁ H₂ : ℝ) (f : ℝ² → ℝ) :
    qiErrorBoundFormula p₁ p₂ ν₁ ν₂ H₁ H₂ f = fun R ↦
      supNormOn (mixedPartial (p₁ + 1) 0 f) R * (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) +
        supNormOn (mixedPartial 0 (p₂ + 1) f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) +
        supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R *
          (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) := by rfl

@[simp]
theorem qiErrorBoundFormula_apply (p₁ p₂ ν₁ ν₂ : ℕ) (H₁ H₂ : ℝ) (f : ℝ² → ℝ) (R : Set ℝ²) :
    qiErrorBoundFormula p₁ p₂ ν₁ ν₂ H₁ H₂ f R =
      supNormOn (mixedPartial (p₁ + 1) 0 f) R * (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) +
        supNormOn (mixedPartial 0 (p₂ + 1) f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) +
        supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R *
          (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) := by rfl

/-- Uniform breakpoint $x_i = a + i \cdot H / (\nu - 1)$ on $[a, a + H]$ for $i \in \{0, \dots,
\nu - 1\}$. -/
def uniformBreakpoint (a H : ℝ) (ν : ℕ) (i : Fin ν) : ℝ :=
  a + (i.val : ℝ) * (H / ((ν : ℝ) - 1))

theorem uniformBreakpoint_def (a H : ℝ) (ν : ℕ) :
    uniformBreakpoint a H ν = fun i ↦ a + (i.val : ℝ) * (H / ((ν : ℝ) - 1)) := by rfl

@[simp]
theorem uniformBreakpoint_apply (a H : ℝ) (ν : ℕ) (i : Fin ν) :
    uniformBreakpoint a H ν i = a + (i.val : ℝ) * (H / ((ν : ℝ) - 1)) := by rfl

/-- Clamped bi-linear ($p_1 = p_2 = 1$) B-spline quasi-interpolant on `paramRect a₁ a₂ H₁ H₂`
instantiating `qiSpline` with `Aᵢ = 1`, `Bᵢ = 0`, `Dᵢ = 0` on clamped uniform knot vectors of
$\nu_1 \times \nu_2$ uniform breakpoints. -/
def clampedLinearQISpline (a₁ a₂ H₁ H₂ : ℝ) (ν₁ ν₂ : ℕ) (f : ℝ² → ℝ) (t : ℝ²) : ℝ :=
  qiSpline (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 (1 : Matrix (Fin ν₂) (Fin ν₂) ℝ) 0 0
    (fun j₁ s₁ ↦
      BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)) 1 (ν₁ - 1)
        j₁.val s₁)
    (fun j₂ s₂ ↦
      BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₂ - 1) 1 a₂ (a₂ + H₂)) 1 (ν₂ - 1)
        j₂.val s₂)
    (fun idx : Fin ν₂ × Fin ν₁ ↦
      f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ idx.2, uniformBreakpoint a₂ H₂ ν₂ idx.1]))
    t

theorem clampedLinearQISpline_def (a₁ a₂ H₁ H₂ : ℝ) (ν₁ ν₂ : ℕ) (f : ℝ² → ℝ) :
    clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f = fun t ↦
      qiSpline (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 (1 : Matrix (Fin ν₂) (Fin ν₂) ℝ) 0 0
        (fun j₁ s₁ ↦
          BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)) 1 (ν₁ - 1)
            j₁.val s₁)
        (fun j₂ s₂ ↦
          BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₂ - 1) 1 a₂ (a₂ + H₂)) 1 (ν₂ - 1)
            j₂.val s₂)
        (fun idx : Fin ν₂ × Fin ν₁ ↦
          f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ idx.2, uniformBreakpoint a₂ H₂ ν₂ idx.1]))
        t := by rfl

@[simp]
theorem clampedLinearQISpline_apply (a₁ a₂ H₁ H₂ : ℝ) (ν₁ ν₂ : ℕ) (f : ℝ² → ℝ) (t : ℝ²) :
    clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t =
      qiSpline (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 (1 : Matrix (Fin ν₂) (Fin ν₂) ℝ) 0 0
        (fun j₁ s₁ ↦
          BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)) 1 (ν₁ - 1)
            j₁.val s₁)
        (fun j₂ s₂ ↦
          BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₂ - 1) 1 a₂ (a₂ + H₂)) 1 (ν₂ - 1)
            j₂.val s₂)
        (fun idx : Fin ν₂ × Fin ν₁ ↦
          f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ idx.2, uniformBreakpoint a₂ H₂ ν₂ idx.1]))
        t := by rfl

private lemma abs_sub_linear_taylor_le {g : ℝ → ℝ} {a b M₂ : ℝ}
    (hg : ContDiff ℝ (2 : ℕ∞) g) (hM₂_nonneg : 0 ≤ M₂)
    (hM₂ : ∀ s ∈ Icc a b, |deriv (deriv g) s| ≤ M₂)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |g y - g x - deriv g x * (y - x)| ≤ M₂ * (y - x) ^ 2 := by
  let S : Set ℝ := Icc (min x y) (max x y)
  have hS_conv : Convex ℝ S := convex_Icc _ _
  have hxS : x ∈ S := ⟨min_le_left x y, le_max_left x y⟩
  have hyS : y ∈ S := ⟨min_le_right x y, le_max_right x y⟩
  have hS_sub : S ⊆ Icc a b := fun z hz ↦
    ⟨le_trans (le_min hx.1 hy.1) hz.1, le_trans hz.2 (max_le hx.2 hy.2)⟩
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hg2 : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hg).2.2.differentiable (by decide)
  have hd_bound : ∀ z ∈ S, ‖deriv g z - deriv g x‖ ≤ M₂ * ‖y - x‖ := fun z hz ↦ by
    have hstep := hS_conv.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hg2 w)
      (fun w hw ↦ by simpa [Real.norm_eq_abs] using hM₂ w (hS_sub hw)) hxS hz
    have hzx : ‖z - x‖ ≤ ‖y - x‖ := by
      change z ∈ Icc (min x y) (max x y) at hz
      simp only [Real.norm_eq_abs]
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
        linarith [hz.2]
      · rw [min_eq_right hyx, max_eq_left hyx] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hyx)]
        linarith [hz.1]
    exact hstep.trans (mul_le_mul_of_nonneg_left hzx hM₂_nonneg)
  let φ : ℝ → ℝ := fun z ↦ g z - g x - deriv g x * (z - x)
  have hφ_deriv : ∀ z : ℝ, HasDerivAt φ (deriv g z - deriv g x) z := fun z ↦ by
    have h1 : HasDerivAt (fun w ↦ g w - g x) (deriv g z) z := (hg1 z).hasDerivAt.sub_const (g x)
    have h2 : HasDerivAt (fun w ↦ deriv g x * (w - x)) (deriv g x) z := by
      simpa using ((hasDerivAt_id z).sub_const x).const_mul (deriv g x)
    exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hφ_step := hS_conv.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hφ_deriv z).differentiableAt)
    (fun z hz ↦ by rw [(hφ_deriv z).deriv]; exact hd_bound z hz) hxS hyS
  have hφx : φ x = 0 := by simp [φ]
  rw [hφx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hφ_step
  calc |g y - g x - deriv g x * (y - x)| = |φ y| := rfl
    _ ≤ M₂ * |y - x| * |y - x| := hφ_step
    _ = M₂ * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Relation between the `(i.val + 1)`-th clamped linear uniform knot and `uniformBreakpoint`. -/
theorem clampedUniformKnot_one_succ {ν : ℕ} (hν : 2 ≤ ν) (a H : ℝ) (i : Fin ν) :
    BSpline.clampedUniformKnot (ν - 1) 1 a (a + H) (i.val + 1) = uniformBreakpoint a H ν i := by
  have hν_real : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hden : ((ν - 1 - 1 + 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by
    have : ν - 1 - 1 + 1 = ν - 1 := by omega
    rw [this, hν_real]
  rw [BSpline.clampedUniformKnot_def, uniformBreakpoint_apply]
  split_ifs with hle hge
  · have hi0 : i.val = 0 := by omega
    simp [hi0]
  · have hi_last : i.val = ν - 1 := by omega
    have hpos : (ν : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
      linarith
    rw [hi_last, hν_real]; field_simp [hpos]
  · have hsub : i.val + 1 - 1 = i.val := by omega
    rw [hsub, hden, add_sub_cancel_left]; ring

private lemma uniformBreakpoint_mem_Icc {ν : ℕ} (hν : 2 ≤ ν) (a : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (i : Fin ν) : uniformBreakpoint a H ν i ∈ Icc a (a + H) := by
  rw [← clampedUniformKnot_one_succ hν a H i]
  exact BSpline.clampedUniformKnot_mem_Icc (ν - 1) 1 (by linarith) (i.val + 1)

private lemma univLinearQI_error_le {ν : ℕ} (hν : 2 ≤ ν) {a H M₂ : ℝ} (hH : 0 < H)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (2 : ℕ∞) g) (hM₂_nonneg : 0 ≤ M₂)
    (hM₂ : ∀ s ∈ Icc a (a + H), |deriv (deriv g) s| ≤ M₂)
    {x : ℝ} (hx : x ∈ Icc a (a + H)) :
    |g x - univQISpline (1 : Matrix (Fin ν) (Fin ν) ℝ) 0 0
      (fun j s ↦ BSpline.clampedBasis (BSpline.clampedUniformKnot (ν - 1) 1 a (a + H)) 1 (ν - 1)
        j.val s) (fun i ↦ g (uniformBreakpoint a H ν i)) x| ≤
      M₂ * (H / ((ν : ℝ) - 1)) ^ 2 := by
  let k := BSpline.clampedUniformKnot (ν - 1) 1 a (a + H)
  let h := H / ((ν : ℝ) - 1)
  have hν_pos : (0 : ℝ) < (ν : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
    linarith
  have hh_nonneg : 0 ≤ h := div_nonneg hH.le hν_pos.le
  have hk_mono : Monotone k := BSpline.monotone_clampedUniformKnot (ν - 1) 1 (by linarith)
  have hpn : 1 ≤ ν - 1 := by omega
  have hk1 : k 1 = a := BSpline.clampedUniformKnot_of_le (ν - 1) 1 a (a + H) le_rfl
  have hkn1 : k (ν - 1 + 1) = a + H :=
    BSpline.clampedUniformKnot_of_ge hpn a (a + H) le_rfl
  have hk_lt : k 1 < k (ν - 1 + 1) := by rw [hk1, hkn1]; linarith
  have hx_k : x ∈ Icc (k 1) (k (ν - 1 + 1)) := by rwa [hk1, hkn1]
  have hlen : ν - 1 + 1 = ν := by omega
  have hpart : ∑ i : Fin ν, BSpline.clampedBasis k 1 (ν - 1) i.val x = 1 := by
    have h1 := BSpline.sum_clampedBasis_clampedUniformKnot_eq_one hpn (by linarith : a < a + H) hx
    change ∑ i : Fin ν, BSpline.clampedBasis
      (BSpline.clampedUniformKnot (ν - 1) 1 a (a + H)) 1 (ν - 1) i.val x = 1
    rcases ν with _ | m
    · omega
    · exact h1
  have hmars : ∑ i : Fin ν, (uniformBreakpoint a H ν i - x) *
      BSpline.clampedBasis k 1 (ν - 1) i.val x = 0 := by
    have hm := BSpline.sum_marsdenPoly_mul_clampedBasis hk_mono hpn hk_lt
      (fun r hr ↦ by
        have hr1 : r = 1 := by rw [Finset.mem_Icc] at hr; omega
        subst hr1; rfl) hx_k x
    rw [hlen, ← Fin.sum_univ_eq_sum_range] at hm
    simp only [sub_self, pow_one, BSpline.marsdenPoly_eval, Finset.Icc_self,
      Finset.prod_singleton] at hm
    have hcongr : ∑ i : Fin ν, (uniformBreakpoint a H ν i - x) *
        BSpline.clampedBasis k 1 (ν - 1) i.val x =
        ∑ i : Fin ν, (k (i.val + 1) - x) * BSpline.clampedBasis k 1 (ν - 1) i.val x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← clampedUniformKnot_one_succ hν a H i]
    rw [hcongr]; exact hm
  have hstep_k : ∀ q : ℕ, k (q + 1) - k q ≤ h := fun q ↦ by
    have hs := BSpline.clampedUniformKnot_step_le hpn (by linarith : a ≤ a + H) q
    have hden : ((ν - 1 - 1 + 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by
      have : ν - 1 - 1 + 1 = ν - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    simpa [k, h, hden] using hs
  have hsupp : ∀ i : Fin ν, BSpline.clampedBasis k 1 (ν - 1) i.val x ≠ 0 →
      |uniformBreakpoint a H ν i - x| ≤ h := by
    intro i hne
    rw [← clampedUniformKnot_one_succ hν a H i]
    by_cases hx_end : x = k (ν - 1 + 1)
    · subst hx_end
      rw [BSpline.clampedBasis_right hk_lt] at hne
      split_ifs at hne with hi_eq
      · rw [hi_eq, sub_self, abs_zero]; exact hh_nonneg
      · exact absurd rfl hne
    · rw [BSpline.clampedBasis_eq_basis_of_ne _ _ _ _ hx_end] at hne
      have hmem := BSpline.mem_Ico_of_basis_ne_zero hk_mono hne
      have hl := hstep_k i.val
      have hr := hstep_k (i.val + 1)
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]
  have hQ_eq : univQISpline (1 : Matrix (Fin ν) (Fin ν) ℝ) 0 0
      (fun j s ↦ BSpline.clampedBasis k 1 (ν - 1) j.val s)
      (fun i ↦ g (uniformBreakpoint a H ν i)) x =
      ∑ i : Fin ν, g (uniformBreakpoint a H ν i) *
        BSpline.clampedBasis k 1 (ν - 1) i.val x := by
    simp [univQISpline_apply]
  rw [hQ_eq]
  have hdiff : g x - ∑ i : Fin ν, g (uniformBreakpoint a H ν i) *
      BSpline.clampedBasis k 1 (ν - 1) i.val x =
      -(∑ i : Fin ν, (g (uniformBreakpoint a H ν i) - g x -
        deriv g x * (uniformBreakpoint a H ν i - x)) *
          BSpline.clampedBasis k 1 (ν - 1) i.val x) := by
    have hgx : ∑ i : Fin ν, g x * BSpline.clampedBasis k 1 (ν - 1) i.val x = g x := by
      rw [← Finset.mul_sum, hpart, mul_one]
    have hlin : ∑ i : Fin ν, deriv g x * (uniformBreakpoint a H ν i - x) *
        BSpline.clampedBasis k 1 (ν - 1) i.val x = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hmars, mul_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hgx, hlin, sub_zero]; ring
  rw [hdiff, abs_neg]
  calc |∑ i : Fin ν, (g (uniformBreakpoint a H ν i) - g x -
        deriv g x * (uniformBreakpoint a H ν i - x)) *
          BSpline.clampedBasis k 1 (ν - 1) i.val x|
      ≤ ∑ i : Fin ν, |(g (uniformBreakpoint a H ν i) - g x -
          deriv g x * (uniformBreakpoint a H ν i - x)) *
            BSpline.clampedBasis k 1 (ν - 1) i.val x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin ν, (M₂ * h ^ 2) * BSpline.clampedBasis k 1 (ν - 1) i.val x := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hw_nonneg := BSpline.clampedBasis_nonneg hk_mono 1 (ν - 1) i.val x
        by_cases hw0 : BSpline.clampedBasis k 1 (ν - 1) i.val x = 0
        · simp [hw0]
        · rw [abs_mul, abs_of_nonneg hw_nonneg]
          have htay := abs_sub_linear_taylor_le hg hM₂_nonneg hM₂ hx
            (uniformBreakpoint_mem_Icc hν a hH.le i)
          have hsq : (uniformBreakpoint a H ν i - x) ^ 2 ≤ h ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hsupp i hw0) 2
          exact mul_le_mul_of_nonneg_right
            (htay.trans (mul_le_mul_of_nonneg_left hsq hM₂_nonneg)) hw_nonneg
    _ = M₂ * h ^ 2 := by rw [← Finset.mul_sum, hpart, mul_one]

private lemma toLp_pair_eq_smul (x y : ℝ) :
    (toLp 2 ![x, y] : ℝ²) =
      x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_toLp_left (y x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (toLp 2 ![s, y] : ℝ²)) (EuclideanSpace.single 0 1) x := by
  have h := ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  simpa [← toLp_pair_eq_smul] using h

private lemma hasDerivAt_toLp_right (x y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (toLp 2 ![x, s] : ℝ²)) (EuclideanSpace.single 1 1) y := by
  have h := ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  simpa [← toLp_pair_eq_smul] using h

private lemma contDiff_slice_left {m : ℕ} {f : ℝ² → ℝ} (hf : ContDiff ℝ ((m : ℕ) : ℕ∞) f)
    (y : ℝ) : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ f (toLp 2 ![s, y])) := by
  have hlin : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ (toLp 2 ![s, y] : ℝ²)) := by
    simp_rw [toLp_pair_eq_smul]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  exact hf.comp hlin

private lemma contDiff_slice_right {m : ℕ} {f : ℝ² → ℝ} (hf : ContDiff ℝ ((m : ℕ) : ℕ∞) f)
    (x : ℝ) : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ f (toLp 2 ![x, s])) := by
  have hlin : ContDiff ℝ ((m : ℕ) : ℕ∞) (fun s : ℝ ↦ (toLp 2 ![x, s] : ℝ²)) := by
    simp_rw [toLp_pair_eq_smul]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact hf.comp hlin

private lemma deriv_deriv_slice_left {f : ℝ² → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) (y x : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (toLp 2 ![s, y]))) x = mixedPartial 2 0 f (toLp 2 ![x, y]) := by
  have hd1 : ∀ s : ℝ, deriv (fun w : ℝ ↦ f (toLp 2 ![w, y])) s =
      mixedPartial 1 0 f (toLp 2 ![s, y]) := fun s ↦ by
    have hfd := (hf.differentiable (by decide) (toLp 2 ![s, y])).hasFDerivAt
    rw [mixedPartial_succ_left]
    exact (hfd.comp_hasDerivAt s (hasDerivAt_toLp_left y s)).deriv
  rw [funext hd1]
  have hf1 : ContDiff ℝ (1 : ℕ∞) (mixedPartial 1 0 f) :=
    contDiff_mixedPartial (i₁ := 1) (i₂ := 0) (m := 2) hf (by omega)
  have hfd2 := (hf1.differentiable (by decide) (toLp 2 ![x, y])).hasFDerivAt
  rw [mixedPartial_succ_left]
  exact (hfd2.comp_hasDerivAt x (hasDerivAt_toLp_left y x)).deriv

private lemma deriv_deriv_slice_right {f : ℝ² → ℝ} (hf : ContDiff ℝ (2 : ℕ∞) f) (x y : ℝ) :
    deriv (deriv (fun s : ℝ ↦ f (toLp 2 ![x, s]))) y = mixedPartial 0 2 f (toLp 2 ![x, y]) := by
  have hd1 : ∀ s : ℝ, deriv (fun w : ℝ ↦ f (toLp 2 ![x, w])) s =
      mixedPartial 0 1 f (toLp 2 ![x, s]) := fun s ↦ by
    have hfd := (hf.differentiable (by decide) (toLp 2 ![x, s])).hasFDerivAt
    rw [mixedPartial_zero_succ]
    exact (hfd.comp_hasDerivAt s (hasDerivAt_toLp_right x s)).deriv
  rw [funext hd1]
  have hf1 : ContDiff ℝ (1 : ℕ∞) (mixedPartial 0 1 f) :=
    contDiff_mixedPartial (i₁ := 0) (i₂ := 1) (m := 2) hf (by omega)
  have hfd2 := (hf1.differentiable (by decide) (toLp 2 ![x, y])).hasFDerivAt
  rw [mixedPartial_zero_succ]
  exact (hfd2.comp_hasDerivAt y (hasDerivAt_toLp_right x y)).deriv

/-- **Unconditional quasi-interpolation error bound for `clampedLinearQISpline`**: on any
nondegenerate rectangle `R = paramRect a₁ a₂ H₁ H₂` (`0 < H₁`, `0 < H₂`) with `2 ≤ ν₁` and
`2 ≤ ν₂` uniform breakpoints per direction, every $C^4$ function `f : ℝ² → ℝ` satisfies
`|f t - clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t| ≤ qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ f R`
at every `t ∈ R`, with all three mixed-derivative supremum norms finite and well-defined on `R`. -/
theorem clampedLinearQI_errorboundQI {a₁ a₂ H₁ H₂ : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂) {f : ℝ² → ℝ} (hf : ContDiff ℝ (4 : ℕ∞) f)
    {t : ℝ²} (ht : t ∈ paramRect a₁ a₂ H₁ H₂) :
    |f t - clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t| ≤
      qiErrorBoundFormula 1 1 ν₁ ν₂ H₁ H₂ f (paramRect a₁ a₂ H₁ H₂) := by
  let R := paramRect a₁ a₂ H₁ H₂
  have hR_comp : IsCompact R := isCompact_paramRect a₁ a₂ H₁ H₂
  have ht_mem := (mem_paramRect_iff a₁ a₂ H₁ H₂ t).mp ht
  have hf2 : ContDiff ℝ (2 : ℕ∞) f := hf.of_le (by decide)
  have hcont20 : ContinuousOn (mixedPartial 2 0 f) R :=
    (contDiff_mixedPartial (i₁ := 2) (i₂ := 0) (m := 4) hf (by omega)).continuous.continuousOn
  have hcont02 : ContinuousOn (mixedPartial 0 2 f) R :=
    (contDiff_mixedPartial (i₁ := 0) (i₂ := 2) (m := 4) hf (by omega)).continuous.continuousOn
  let B₁ := fun (j₁ : Fin ν₁) (s₁ : ℝ) ↦
    BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)) 1 (ν₁ - 1)
      j₁.val s₁
  let B₂ := fun (j₂ : Fin ν₂) (s₂ : ℝ) ↦
    BSpline.clampedBasis (BSpline.clampedUniformKnot (ν₂ - 1) 1 a₂ (a₂ + H₂)) 1 (ν₂ - 1)
      j₂.val s₂
  have ht_pair : toLp 2 ![t 0, t 1] = t := by ext i; fin_cases i <;> rfl
  have herr1 : |f t - univQISpline (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 B₁
      (fun i₁ ↦ f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁, t 1])) (t 0)| ≤
      supNormOn (mixedPartial 2 0 f) R * (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 := by
    have hslice := univLinearQI_error_le hν₁ hH₁ (contDiff_slice_left (m := 2) hf2 (t 1))
      (supNormOn_nonneg _ R) (fun s₁ hs₁ ↦ by
        rw [deriv_deriv_slice_left hf2 (t 1) s₁]
        exact le_supNormOn hR_comp hcont20 ((mem_paramRect_iff _ _ _ _ _).mpr ⟨hs₁, ht_mem.2⟩))
      ht_mem.1
    simpa [ht_pair, B₁] using hslice
  have herr2_at : ∀ i₁ : Fin ν₁,
      |f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁, t 1]) -
        univQISpline (1 : Matrix (Fin ν₂) (Fin ν₂) ℝ) 0 0 B₂
          (fun i₂ ↦ f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁,
            uniformBreakpoint a₂ H₂ ν₂ i₂])) (t 1)| ≤
      supNormOn (mixedPartial 0 2 f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 := fun i₁ ↦ by
    have hx₁ := uniformBreakpoint_mem_Icc hν₁ a₁ hH₁.le i₁
    exact univLinearQI_error_le hν₂ hH₂
      (contDiff_slice_right (m := 2) hf2 (uniformBreakpoint a₁ H₁ ν₁ i₁))
      (supNormOn_nonneg _ R) (fun s₂ hs₂ ↦ by
        rw [deriv_deriv_slice_right hf2 _ s₂]
        exact le_supNormOn hR_comp hcont02 ((mem_paramRect_iff _ _ _ _ _).mpr ⟨hx₁, hs₂⟩))
      ht_mem.2
  have hB₁_nonneg : ∀ i₁ : Fin ν₁, 0 ≤ B₁ i₁ (t 0) := fun i₁ ↦
    BSpline.clampedBasis_nonneg
      (BSpline.monotone_clampedUniformKnot (ν₁ - 1) 1 (by linarith)) 1 (ν₁ - 1) i₁.val (t 0)
  have hB₁_sum : ∑ i₁ : Fin ν₁, B₁ i₁ (t 0) = 1 := by
    have h1 := BSpline.sum_clampedBasis_clampedUniformKnot_eq_one (n := ν₁ - 1) (p := 1) (by omega)
      (by linarith : a₁ < a₁ + H₁) ht_mem.1
    change ∑ i₁ : Fin ν₁, BSpline.clampedBasis
      (BSpline.clampedUniformKnot (ν₁ - 1) 1 a₁ (a₁ + H₁)) 1 (ν₁ - 1) i₁.val (t 0) = 1
    rcases ν₁ with _ | m₁
    · omega
    · exact h1
  have herr_iter : |univQISpline (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 B₁
        (fun i₁ ↦ f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁, t 1])) (t 0) -
      clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t| ≤
      supNormOn (mixedPartial 0 2 f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 := by
    rw [clampedLinearQISpline_apply, qiSpline_eq_iterated_univQISpline]
    simp only [univQISpline_apply, Matrix.transpose_one, Matrix.transpose_zero, zero_mul,
      sub_zero, Matrix.one_mulVec]
    rw [← Finset.sum_sub_distrib]
    calc |∑ i₁ : Fin ν₁, (f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁, t 1]) * B₁ i₁ (t 0) -
          (∑ j₂ : Fin ν₂, f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁,
            uniformBreakpoint a₂ H₂ ν₂ j₂]) * B₂ j₂ (t 1)) * B₁ i₁ (t 0))|
        ≤ ∑ i₁ : Fin ν₁, |(f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁, t 1]) -
            ∑ j₂ : Fin ν₂, f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁,
              uniformBreakpoint a₂ H₂ ν₂ j₂]) * B₂ j₂ (t 1)) * B₁ i₁ (t 0)| := by
          simp_rw [← sub_mul]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i₁ : Fin ν₁, (supNormOn (mixedPartial 0 2 f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2) *
            B₁ i₁ (t 0) := by
          refine Finset.sum_le_sum fun i₁ _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hB₁_nonneg i₁)]
          refine mul_le_mul_of_nonneg_right ?_ (hB₁_nonneg i₁)
          simpa [univQISpline_apply, B₂] using herr2_at i₁
      _ = supNormOn (mixedPartial 0 2 f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 := by
          rw [← Finset.mul_sum, hB₁_sum, mul_one]
  have h3_nonneg : 0 ≤ supNormOn (mixedPartial 2 2 f) R *
      (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 :=
    mul_nonneg (mul_nonneg (supNormOn_nonneg _ R) (sq_nonneg _)) (sq_nonneg _)
  rw [qiErrorBoundFormula_apply]
  calc |f t - clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t|
      ≤ |f t - univQISpline (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 B₁
          (fun i₁ ↦ f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁, t 1])) (t 0)| +
        |univQISpline (1 : Matrix (Fin ν₁) (Fin ν₁) ℝ) 0 0 B₁
          (fun i₁ ↦ f (toLp 2 ![uniformBreakpoint a₁ H₁ ν₁ i₁, t 1])) (t 0) -
          clampedLinearQISpline a₁ a₂ H₁ H₂ ν₁ ν₂ f t| := abs_sub_le _ _ _
    _ ≤ supNormOn (mixedPartial 2 0 f) R * (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 +
          supNormOn (mixedPartial 0 2 f) R * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 +
          supNormOn (mixedPartial 2 2 f) R *
            (H₁ / ((ν₁ : ℝ) - 1)) ^ 2 * (H₂ / ((ν₂ : ℝ) - 1)) ^ 2 := by
        linarith [herr1, herr_iter, h3_nonneg]

/-- Convergence order $\min\{p_1, p_2\} + 1$ of `qiErrorBoundFormula` with respect to
$\max\{H_1, H_2\} \le 1$. -/
theorem qiErrorBoundFormula_le_max_H (p₁ p₂ : ℕ) {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂)
    {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₁_le : H₁ ≤ 1) (hH₂ : 0 ≤ H₂) (hH₂_le : H₂ ≤ 1)
    (f : ℝ² → ℝ) (R : Set ℝ²) :
    qiErrorBoundFormula p₁ p₂ ν₁ ν₂ H₁ H₂ f R ≤
      (supNormOn (mixedPartial (p₁ + 1) 0 f) R + supNormOn (mixedPartial 0 (p₂ + 1) f) R +
        supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R) *
        (max H₁ H₂) ^ (min p₁ p₂ + 1) := by
  let H := max H₁ H₂
  have hH_nonneg : 0 ≤ H := le_trans hH₁ (le_max_left H₁ H₂)
  have hH_le1 : H ≤ 1 := max_le hH₁_le hH₂_le
  have hν₁_ge1 : (1 : ℝ) ≤ (ν₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₁ : ℝ) := by exact_mod_cast hν₁
    linarith
  have hν₂_ge1 : (1 : ℝ) ≤ (ν₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₂ : ℝ) := by exact_mod_cast hν₂
    linarith
  have hq₁ : H₁ / ((ν₁ : ℝ) - 1) ≤ H :=
    (div_le_self hH₁ hν₁_ge1).trans (le_max_left H₁ H₂)
  have hq₂ : H₂ / ((ν₂ : ℝ) - 1) ≤ H :=
    (div_le_self hH₂ hν₂_ge1).trans (le_max_right H₁ H₂)
  have hp₁ : (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) ≤ H ^ (min p₁ p₂ + 1) :=
    (pow_le_pow_left₀ (div_nonneg hH₁ (by linarith)) hq₁ _).trans
      (pow_le_pow_of_le_one hH_nonneg hH_le1 (by omega))
  have hp₂ : (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) ≤ H ^ (min p₁ p₂ + 1) :=
    (pow_le_pow_left₀ (div_nonneg hH₂ (by linarith)) hq₂ _).trans
      (pow_le_pow_of_le_one hH_nonneg hH_le1 (by omega))
  have hp₁₂ : (H₁ / ((ν₁ : ℝ) - 1)) ^ (p₁ + 1) * (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) ≤
      H ^ (min p₁ p₂ + 1) := by
    have h2_le1 : (H₂ / ((ν₂ : ℝ) - 1)) ^ (p₂ + 1) ≤ 1 :=
      pow_le_one₀ (div_nonneg hH₂ (by linarith)) (hq₂.trans hH_le1)
    exact (mul_le_of_le_one_right (pow_nonneg (div_nonneg hH₁ (by linarith)) _) h2_le1).trans hp₁
  rw [qiErrorBoundFormula_apply, add_mul, add_mul, mul_assoc]
  gcongr
  · exact supNormOn_nonneg _ R
  · exact supNormOn_nonneg _ R
  · exact supNormOn_nonneg _ R

/-- Convergence order $\min\{p_1, p_2\} + 1$ of `qiErrorBoundFormula` with respect to
$\max\{(\nu_1 - 1)^{-1}, (\nu_2 - 1)^{-1}\}$. -/
theorem qiErrorBoundFormula_le_max_nu (p₁ p₂ : ℕ) {ν₁ ν₂ : ℕ} (hν₁ : 2 ≤ ν₁) (hν₂ : 2 ≤ ν₂)
    {H₁ H₂ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (f : ℝ² → ℝ) (R : Set ℝ²) :
    qiErrorBoundFormula p₁ p₂ ν₁ ν₂ H₁ H₂ f R ≤
      (supNormOn (mixedPartial (p₁ + 1) 0 f) R * H₁ ^ (p₁ + 1) +
        supNormOn (mixedPartial 0 (p₂ + 1) f) R * H₂ ^ (p₂ + 1) +
        supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R * H₁ ^ (p₁ + 1) * H₂ ^ (p₂ + 1)) *
        (max (((ν₁ : ℝ) - 1)⁻¹) (((ν₂ : ℝ) - 1)⁻¹)) ^ (min p₁ p₂ + 1) := by
  let δ := max (((ν₁ : ℝ) - 1)⁻¹) (((ν₂ : ℝ) - 1)⁻¹)
  have hν₁_ge1 : (1 : ℝ) ≤ (ν₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₁ : ℝ) := by exact_mod_cast hν₁
    linarith
  have hν₂_ge1 : (1 : ℝ) ≤ (ν₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ν₂ : ℝ) := by exact_mod_cast hν₂
    linarith
  have hδ_nonneg : 0 ≤ δ := le_trans (inv_nonneg.mpr (by linarith)) (le_max_left _ _)
  have hδ_le1 : δ ≤ 1 := max_le (inv_le_one_of_one_le₀ hν₁_ge1) (inv_le_one_of_one_le₀ hν₂_ge1)
  have h1 : (((ν₁ : ℝ) - 1)⁻¹) ^ (p₁ + 1) ≤ δ ^ (min p₁ p₂ + 1) :=
    (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
      (pow_le_pow_of_le_one hδ_nonneg hδ_le1 (by omega))
  have h2 : (((ν₂ : ℝ) - 1)⁻¹) ^ (p₂ + 1) ≤ δ ^ (min p₁ p₂ + 1) :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
      (pow_le_pow_of_le_one hδ_nonneg hδ_le1 (by omega))
  have h12 : (((ν₁ : ℝ) - 1)⁻¹) ^ (p₁ + 1) * (((ν₂ : ℝ) - 1)⁻¹) ^ (p₂ + 1) ≤
      δ ^ (min p₁ p₂ + 1) :=
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) ((le_max_right _ _).trans hδ_le1))).trans h1
  rw [qiErrorBoundFormula_apply]
  simp_rw [div_eq_mul_inv, mul_pow]
  have ht1 : supNormOn (mixedPartial (p₁ + 1) 0 f) R *
        (H₁ ^ (p₁ + 1) * (((ν₁ : ℝ) - 1)⁻¹) ^ (p₁ + 1)) ≤
      (supNormOn (mixedPartial (p₁ + 1) 0 f) R * H₁ ^ (p₁ + 1)) * δ ^ (min p₁ p₂ + 1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (supNormOn_nonneg _ R) (pow_nonneg hH₁ _))
  have ht2 : supNormOn (mixedPartial 0 (p₂ + 1) f) R *
        (H₂ ^ (p₂ + 1) * (((ν₂ : ℝ) - 1)⁻¹) ^ (p₂ + 1)) ≤
      (supNormOn (mixedPartial 0 (p₂ + 1) f) R * H₂ ^ (p₂ + 1)) * δ ^ (min p₁ p₂ + 1) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (supNormOn_nonneg _ R) (pow_nonneg hH₂ _))
  have ht3 : supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R *
        (H₁ ^ (p₁ + 1) * (((ν₁ : ℝ) - 1)⁻¹) ^ (p₁ + 1)) *
        (H₂ ^ (p₂ + 1) * (((ν₂ : ℝ) - 1)⁻¹) ^ (p₂ + 1)) ≤
      (supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R * H₁ ^ (p₁ + 1) * H₂ ^ (p₂ + 1)) *
        δ ^ (min p₁ p₂ + 1) := by
    have hrew : supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R *
          (H₁ ^ (p₁ + 1) * (((ν₁ : ℝ) - 1)⁻¹) ^ (p₁ + 1)) *
          (H₂ ^ (p₂ + 1) * (((ν₂ : ℝ) - 1)⁻¹) ^ (p₂ + 1)) =
        (supNormOn (mixedPartial (p₁ + 1) (p₂ + 1) f) R * H₁ ^ (p₁ + 1) * H₂ ^ (p₂ + 1)) *
          ((((ν₁ : ℝ) - 1)⁻¹) ^ (p₁ + 1) * (((ν₂ : ℝ) - 1)⁻¹) ^ (p₂ + 1)) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h12
      (mul_nonneg (mul_nonneg (supNormOn_nonneg _ R) (pow_nonneg hH₁ _)) (pow_nonneg hH₂ _))
  linarith

end

end Papers.arxiv_2204_03940
