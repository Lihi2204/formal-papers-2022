module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tu Anh-Nguyen, César A. Uribe, "On
   Distributed Exact Sparse Linear Regression over Networks", arXiv:2204.00529 (v1),
   https://arxiv.org/abs/2204.00529. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2204_00529.ProblemFormulation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local Quadratic Integer Programming Transformation and Outer Approximation

Formalizes the local quadratic integer programming (QIP) objective reformulation, the Woodbury
push-through matrix identity, convexity, continuity, and Fréchet differentiability of the
fixed-support value function $c(s)$, and finite termination and global optimality of the
cutting-plane outer approximation solver from Section 3 of Tu Anh-Nguyen and César A. Uribe,
*On Distributed Exact Sparse Linear Regression over Networks* (`arXiv:2204.00529v1`).

## Main declarations

* `Papers.arxiv_2204_00529.localInnerObj`,
  `Papers.arxiv_2204_00529.transformedInnerObj`,
  `Papers.arxiv_2204_00529.localInnerObj_eq_transformedInnerObj`: equivalence between the local
  inner QIP objective `\eqref{eq: inner problem}` and the transformed objective
  `\eqref{eq: new inner prob}` up to the additive constant $\frac{1}{2}(Y^T Y - \bar{Y}^T \bar{Y})$.
* `Papers.arxiv_2204_00529.woodbury_pushThrough`: the Woodbury push-through matrix identity
  $I - A (\gamma^{-1} I + A^T A)^{-1} A^T = (I + \gamma A A^T)^{-1}$ for $\gamma > 0$.
* `Papers.arxiv_2204_00529.maskedMatrix`, `Papers.arxiv_2204_00529.outerApproxVal`,
  `Papers.arxiv_2204_00529.fixedSupportVal`, `Papers.arxiv_2204_00529.prop_apply_woodbury`:
  closed-form evaluation of the fixed-support subproblem `\eqref{eq: fixed s}` for sufficiently
  large big-$M$ bounds.
* `Papers.arxiv_2204_00529.convSparsityPatternSet`,
  `Papers.arxiv_2204_00529.matrix_inv_quad_convex`,
  `Papers.arxiv_2204_00529.outerApproxVal_convexOn`,
  `Papers.arxiv_2204_00529.outerApproxVal_continuousOn`,
  `Papers.arxiv_2204_00529.hasFDerivAt_outerApproxVal`,
  `Papers.arxiv_2204_00529.partial_deriv_outerApproxVal`: convexity, continuity, and exact
  Fréchet and partial derivatives of $c(s)$ on $\mathrm{conv}(S^p_k)$.
* `Papers.arxiv_2204_00529.IsOuterApproxStep`, `Papers.arxiv_2204_00529.OuterApproxTraj`,
  `Papers.arxiv_2204_00529.outerApprox_optimal_of_stop`,
  `Papers.arxiv_2204_00529.outerApprox_finite_termination`: global optimality upon stopping and
  finite termination of the outer approximation algorithm.

## Source correspondence

* `root.tex`, Equations `\eqref{eq: inner problem}` and
  `\eqref{eq: new inner prob}` (lines 374–412): `localInnerObj`, `transformedInnerObj`,
  `localInnerObj_eq_transformedInnerObj`.
* `root.tex`, Equation `\eqref{eq: fixed s}` and Proposition
  `\ref{prop: apply woodbury}` (lines 415–454): `maskedMatrix`, `outerApproxVal`,
  `fixedSupportVal`, `woodbury_pushThrough`, `maskedMatrix_mul_transpose_eq_sum`,
  `prop_apply_woodbury`.
* `root.tex`, Proposition `\ref{prop: derivative of cs}`
  (lines 464–471): `convSparsityPatternSet`, `matrix_inv_quad_convex`, `outerApproxVal_convexOn`,
  `outerApproxVal_continuousOn`, `hasFDerivAt_outerApproxVal`, `partial_deriv_outerApproxVal`.
* `root.tex`, Algorithm `\ref{algo: local}` (lines 476–497) and
  Section 5 remarks (lines 578–580): `IsOuterApproxStep`, `OuterApproxTraj`,
  `outerApprox_optimal_of_stop`, `outerApprox_finite_termination`.

## Formalization Notes

In Proposition `\ref{prop: derivative of cs}` (`root.tex:469`, `arXiv:2204.00529v1`), the partial
derivative $\nabla_{s_i} c(s)$ is stated as $-\frac{1}{2} \alpha(s)^T K_i \alpha(s)$, omitting the
factor $\gamma$ arising from differentiating $I + \gamma \sum_{r=1}^p s_r K_r$ with respect to
$s_i$. The exact partial derivative is $-\frac{\gamma}{2} \alpha(s)^T K_i \alpha(s)$
(`outerApproxGrad`, `hasFDerivAt_outerApproxVal`, `partial_deriv_outerApproxVal`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Topology

namespace Papers.arxiv_2204_00529

/-! ### Local Inner Objective Transformation -/

section ObjectiveTransformation

/-- Local agent quadratic objective
$\frac{1}{2}\|Y - Xw\|_2^2 + \frac{1}{\gamma}\|w\|_2^2 + \langle D, w\rangle$
from `\eqref{eq: inner problem}`. -/
def localInnerObj {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (Y : Fin m → ℝ)
    (γ : ℝ) (D w : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin m, (Y r - (X *ᵥ w) r) ^ 2 +
    (1 / γ) * ∑ j : Fin p, w j ^ 2 + dotProduct D w

lemma localInnerObj_def {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (Y : Fin m → ℝ)
    (γ : ℝ) (D w : Fin p → ℝ) :
    localInnerObj X Y γ D w =
      (1 / 2 : ℝ) * ∑ r : Fin m, (Y r - (X *ᵥ w) r) ^ 2 +
        (1 / γ) * ∑ j : Fin p, w j ^ 2 + dotProduct D w :=
  rfl

/-- Transformed local quadratic objective
$\frac{1}{2}\bigl(\|\bar{Y} - \bar{X}w\|_2^2 + \frac{1}{\gamma}\|w\|_2^2\bigr) +
d^T \bar{X} w$ from `\eqref{eq: new inner prob}`. -/
def transformedInnerObj {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d w : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ r : Fin p, (Ybar r - (Xbar *ᵥ w) r) ^ 2 +
    (1 / γ) * ∑ j : Fin p, w j ^ 2) + dotProduct d (Xbar *ᵥ w)

lemma transformedInnerObj_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d w : Fin p → ℝ) :
    transformedInnerObj Xbar Ybar γ d w =
      (1 / 2 : ℝ) * (∑ r : Fin p, (Ybar r - (Xbar *ᵥ w) r) ^ 2 +
        (1 / γ) * ∑ j : Fin p, w j ^ 2) + dotProduct d (Xbar *ᵥ w) :=
  rfl

private lemma sum_sq_sub_mulVec {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (w : Fin p → ℝ) :
    ∑ r : Fin m, (b r - (A *ᵥ w) r) ^ 2 =
      dotProduct b b - 2 * dotProduct (Aᵀ *ᵥ b) w + dotProduct w ((Aᵀ * A) *ᵥ w) := by
  have h1 : ∑ r : Fin m, (b r - (A *ᵥ w) r) ^ 2 =
      dotProduct b b - 2 * dotProduct b (A *ᵥ w) + dotProduct (A *ᵥ w) (A *ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : dotProduct b (A *ᵥ w) = dotProduct (Aᵀ *ᵥ b) w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 : dotProduct (A *ᵥ w) (A *ᵥ w) = dotProduct w ((Aᵀ * A) *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [h1, h2, h3]

/-- Exact algebraic equivalence between `\eqref{eq: inner problem}` and `\eqref{eq: new inner prob}`
up to the additive constant $\frac{1}{2}(Y^T Y - \bar{Y}^T \bar{Y})$. -/
theorem localInnerObj_eq_transformedInnerObj {m p : ℕ}
    (X : Matrix (Fin m) (Fin p) ℝ) (Y : Fin m → ℝ)
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (D d w : Fin p → ℝ)
    (hX : Xbarᵀ * Xbar = (1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Xᵀ * X)
    (hY : Xbarᵀ *ᵥ Ybar = Xᵀ *ᵥ Y)
    (hd : Xbarᵀ *ᵥ d = D) :
    localInnerObj X Y γ D w =
      transformedInnerObj Xbar Ybar γ d w +
        (1 / 2 : ℝ) * (dotProduct Y Y - dotProduct Ybar Ybar) := by
  rw [localInnerObj_def, transformedInnerObj_def, sum_sq_sub_mulVec X Y w,
    sum_sq_sub_mulVec Xbar Ybar w]
  have hquad : dotProduct w ((Xbarᵀ * Xbar) *ᵥ w) =
      (1 / γ) * ∑ j : Fin p, w j ^ 2 + dotProduct w ((Xᵀ * X) *ᵥ w) := by
    rw [hX, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, sq]
  have hlin : dotProduct d (Xbar *ᵥ w) = dotProduct D w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hd]
  rw [hY, hquad, hlin]
  ring

end ObjectiveTransformation

/-! ### Positive Definiteness, Woodbury Push-Through, and Fixed-Support Value -/

section Woodbury

/-- Column-masked matrix $\bar{X}_s = \bar{X} \mathrm{diag}(s)$. -/
def maskedMatrix {m p : ℕ} (Xbar : Matrix (Fin m) (Fin p) ℝ)
    (s : Fin p → ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  Xbar * Matrix.diagonal s

lemma maskedMatrix_def {m p : ℕ} (Xbar : Matrix (Fin m) (Fin p) ℝ) (s : Fin p → ℝ) :
    maskedMatrix Xbar s = Xbar * Matrix.diagonal s :=
  rfl

@[simp]
lemma maskedMatrix_apply {m p : ℕ} (Xbar : Matrix (Fin m) (Fin p) ℝ)
    (s : Fin p → ℝ) (i : Fin m) (j : Fin p) :
    maskedMatrix Xbar s i j = Xbar i j * s j := by
  simp [maskedMatrix, Matrix.mul_diagonal]

/-- For $\gamma > 0$, the matrix $I_m + \gamma A A^T$ is symmetric positive definite. -/
theorem posDef_one_add_gamma_mul_self_transpose {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) + γ • (A * Aᵀ)).PosDef := by
  have hpsd : (A * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  exact Matrix.PosDef.one.add_posSemidef (hpsd.smul hγ.le)

/-- For $\gamma > 0$, the matrix $\gamma^{-1} I_p + A^T A$ is symmetric positive definite. -/
theorem posDef_inv_gamma_add_transpose_mul_self {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ((1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Aᵀ * A).PosDef := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact (Matrix.PosDef.one.smul (one_div_pos.mpr hγ)).add_posSemidef hpsd

/-- Exact Woodbury push-through matrix identity
$I_m - A (\gamma^{-1} I_p + A^T A)^{-1} A^T = (I_m + \gamma A A^T)^{-1}$ for $\gamma > 0$. -/
theorem woodbury_pushThrough {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) -
        A * ((1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Aᵀ * A)⁻¹ * Aᵀ =
      ((1 : Matrix (Fin m) (Fin m) ℝ) + γ • (A * Aᵀ))⁻¹ := by
  set M : Matrix (Fin m) (Fin m) ℝ := 1 + γ • (A * Aᵀ)
  set Q : Matrix (Fin p) (Fin p) ℝ := (1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Aᵀ * A
  have hQ_unit : IsUnit Q := (posDef_inv_gamma_add_transpose_mul_self A hγ).isUnit
  have hMQ : M * A = γ • (A * Q) := by
    have hγ0 : γ ≠ 0 := hγ.ne'
    calc
      M * A = A + γ • (A * Aᵀ * A) := by
        simp [M, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = γ • ((1 / γ) • A + A * (Aᵀ * A)) := by
        rw [smul_add, smul_smul, mul_one_div_cancel hγ0, one_smul, Matrix.mul_assoc]
      _ = γ • (A * Q) := by
        simp [Q, Matrix.mul_add, Matrix.mul_smul]
  have hprod : M * (1 - A * Q⁻¹ * Aᵀ) = 1 := by
    calc
      M * (1 - A * Q⁻¹ * Aᵀ) = M - (M * A) * Q⁻¹ * Aᵀ := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = M - γ • (A * (Q * Q⁻¹) * Aᵀ) := by
        rw [hMQ, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A Q Q⁻¹]
      _ = M - γ • (A * Aᵀ) := by
        rw [Matrix.mul_nonsing_inv _ (Q.isUnit_iff_isUnit_det.mp hQ_unit), Matrix.mul_one]
      _ = 1 := by
        simp [M]
  exact (Matrix.inv_eq_right_inv hprod).symm

/-- Outer-product expansion $\bar{X}_s \bar{X}_s^T = \sum_{i=1}^p s_i \bar{X}_i \bar{X}_i^T$
for binary vectors $s \in \{0, 1\}^p$. -/
theorem maskedMatrix_mul_transpose_eq_sum {m p : ℕ}
    (Xbar : Matrix (Fin m) (Fin p) ℝ) {s : Fin p → ℝ}
    (hs : ∀ i : Fin p, s i = 0 ∨ s i = 1) :
    maskedMatrix Xbar s * (maskedMatrix Xbar s)ᵀ =
      ∑ i : Fin p, s i • Matrix.vecMulVec (Xbar.col i) (Xbar.col i) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, maskedMatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hs i with h0 | h1 <;> simp [*]

/-- The matrix $I_p + \gamma \sum_{i=1}^p s_i \bar{X}_i \bar{X}_i^T$ appearing in $c(s)$. -/
def outerApproxMat {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ)
    (γ : ℝ) (s : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 : Matrix (Fin p) (Fin p) ℝ) +
    γ • ∑ i : Fin p, s i • Matrix.vecMulVec (Xbar.col i) (Xbar.col i)

lemma outerApproxMat_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) (s : Fin p → ℝ) :
    outerApproxMat Xbar γ s =
      (1 : Matrix (Fin p) (Fin p) ℝ) +
        γ • ∑ i : Fin p, s i • Matrix.vecMulVec (Xbar.col i) (Xbar.col i) :=
  rfl

/-- For $\gamma > 0$ and $s \ge 0$, $I_p + \gamma \sum_{i=1}^p s_i \bar{X}_i \bar{X}_i^T$
is symmetric positive definite. -/
theorem posDef_outerApproxMat {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {s : Fin p → ℝ} (hs : ∀ i : Fin p, 0 ≤ s i) :
    (outerApproxMat Xbar γ s).PosDef := by
  have hsum :
      (∑ i : Fin p, s i • Matrix.vecMulVec (Xbar.col i) (Xbar.col i)).PosSemidef := by
    refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
    have hk : (Matrix.vecMulVec (Xbar.col i) (Xbar.col i)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (Xbar.col i)
    exact hk.smul (hs i)
  exact Matrix.PosDef.one.add_posSemidef (hsum.smul hγ.le)

/-- Closed-form outer-approximation objective
$c(s) = \frac{1}{2}(\bar{Y} - d)^T
  \bigl(I + \gamma \sum_{i=1}^p s_i \bar{X}_i \bar{X}_i^T\bigr)^{-1} (\bar{Y} - d)
  - \frac{1}{2} d^T d + \bar{Y}^T d$
from Proposition `\ref{prop: apply woodbury}`. -/
def outerApproxVal {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (Ybar - d) ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d)) -
    (1 / 2 : ℝ) * dotProduct d d + dotProduct Ybar d

lemma outerApproxVal_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) :
    outerApproxVal Xbar Ybar γ d s =
      (1 / 2 : ℝ) * dotProduct (Ybar - d) ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d)) -
        (1 / 2 : ℝ) * dotProduct d d + dotProduct Ybar d :=
  rfl

/-- Fixed-support quadratic objective in `\eqref{eq: fixed s}`:
$\frac{1}{2}\|\bar{Y} - \bar{X}_s w\|_2^2 + \frac{1}{2\gamma}\|w\|_2^2 + d^T \bar{X}_s w$. -/
def fixedSupportObj {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s w : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin p, (Ybar r - (maskedMatrix Xbar s *ᵥ w) r) ^ 2 +
    (1 / (2 * γ)) * ∑ j : Fin p, w j ^ 2 + dotProduct d (maskedMatrix Xbar s *ᵥ w)

lemma fixedSupportObj_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s w : Fin p → ℝ) :
    fixedSupportObj Xbar Ybar γ d s w =
      (1 / 2 : ℝ) * ∑ r : Fin p, (Ybar r - (maskedMatrix Xbar s *ᵥ w) r) ^ 2 +
        (1 / (2 * γ)) * ∑ j : Fin p, w j ^ 2 + dotProduct d (maskedMatrix Xbar s *ᵥ w) :=
  rfl

/-- Fixed-support optimal value $c(s)$ from `\eqref{eq: fixed s}` over the box
$-M s \le w \le M s$. -/
def fixedSupportVal {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d : Fin p → ℝ) (M : ℝ) (s : Fin p → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ w : Fin p → ℝ,
    (∀ j : Fin p, -M * s j ≤ w j ∧ w j ≤ M * s j) ∧
    fixedSupportObj Xbar Ybar γ d s w = v}

lemma fixedSupportVal_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d : Fin p → ℝ) (M : ℝ) (s : Fin p → ℝ) :
    fixedSupportVal Xbar Ybar γ d M s =
      sInf {v : ℝ | ∃ w : Fin p → ℝ,
        (∀ j : Fin p, -M * s j ≤ w j ∧ w j ≤ M * s j) ∧
        fixedSupportObj Xbar Ybar γ d s w = v} :=
  rfl

/-- Unconstrained quadratic minimizer
$w^*(s) = (\gamma^{-1} I_p + \bar{X}_s^T \bar{X}_s)^{-1} \bar{X}_s^T (\bar{Y} - d)$
of the fixed-support subproblem `\eqref{eq: fixed s}`. -/
def fixedSupportMinimizer {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) : Fin p → ℝ :=
  ((1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + (maskedMatrix Xbar s)ᵀ * maskedMatrix Xbar s)⁻¹ *ᵥ
    ((maskedMatrix Xbar s)ᵀ *ᵥ (Ybar - d))

lemma fixedSupportMinimizer_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) :
    fixedSupportMinimizer Xbar Ybar γ d s =
      ((1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + (maskedMatrix Xbar s)ᵀ * maskedMatrix Xbar s)⁻¹ *ᵥ
        ((maskedMatrix Xbar s)ᵀ *ᵥ (Ybar - d)) :=
  rfl

private lemma fixedSupportMinimizer_zero_of_eq_zero {p : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d s : Fin p → ℝ) {j : Fin p} (hsj : s j = 0) :
    fixedSupportMinimizer Xbar Ybar γ d s j = 0 := by
  set Xs : Matrix (Fin p) (Fin p) ℝ := maskedMatrix Xbar s
  set Q : Matrix (Fin p) (Fin p) ℝ := (1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Xsᵀ * Xs
  set b : Fin p → ℝ := Xsᵀ *ᵥ (Ybar - d)
  set ws : Fin p → ℝ := fixedSupportMinimizer Xbar Ybar γ d s
  have hQ_pd : Q.PosDef := posDef_inv_gamma_add_transpose_mul_self Xs hγ
  have hQws : Q *ᵥ ws = b := by
    simp only [ws, fixedSupportMinimizer_def, Q, Xs, b]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Q.isUnit_iff_isUnit_det.mp hQ_pd.isUnit),
      Matrix.one_mulVec]
  have hcol0 : ∀ r : Fin p, Xs r j = 0 := fun r ↦ by simp [Xs, hsj]
  have hbj : b j = 0 := by
    simp [b, Matrix.mulVec, dotProduct, hcol0]
  have hQwsj : (Q *ᵥ ws) j = (1 / γ) * ws j := by
    simp [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, hcol0, Matrix.one_apply]
  have hmul0 : (1 / γ) * ws j = 0 := by
    rw [← hQwsj, hQws, hbj]
  exact (mul_eq_zero.mp hmul0).resolve_left (one_div_ne_zero hγ.ne')

private lemma fixedSupportObj_complete_square {p : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) {s : Fin p → ℝ}
    (hs : ∀ i : Fin p, s i = 0 ∨ s i = 1) (w : Fin p → ℝ) :
    fixedSupportObj Xbar Ybar γ d s w =
      (1 / 2 : ℝ) * dotProduct (w - fixedSupportMinimizer Xbar Ybar γ d s)
        (((1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) +
          (maskedMatrix Xbar s)ᵀ * maskedMatrix Xbar s) *ᵥ
          (w - fixedSupportMinimizer Xbar Ybar γ d s)) +
      outerApproxVal Xbar Ybar γ d s := by
  set Xs : Matrix (Fin p) (Fin p) ℝ := maskedMatrix Xbar s
  set Q : Matrix (Fin p) (Fin p) ℝ := (1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + Xsᵀ * Xs
  set b : Fin p → ℝ := Xsᵀ *ᵥ (Ybar - d)
  set ws : Fin p → ℝ := fixedSupportMinimizer Xbar Ybar γ d s
  have hQ_pd : Q.PosDef := posDef_inv_gamma_add_transpose_mul_self Xs hγ
  have hQ_symm : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ_pd.isHermitian
  have hQws : Q *ᵥ ws = b := by
    simp only [ws, fixedSupportMinimizer_def, Q, Xs, b]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Q.isUnit_iff_isUnit_det.mp hQ_pd.isUnit),
      Matrix.one_mulVec]
  have hobj_expand : fixedSupportObj Xbar Ybar γ d s w =
      (1 / 2 : ℝ) * dotProduct w (Q *ᵥ w) - dotProduct b w +
        (1 / 2 : ℝ) * dotProduct Ybar Ybar := by
    rw [fixedSupportObj_def, sum_sq_sub_mulVec Xs Ybar w]
    have hQw : dotProduct w (Q *ᵥ w) =
        (1 / γ) * ∑ j : Fin p, w j ^ 2 + dotProduct w ((Xsᵀ * Xs) *ᵥ w) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, sq]
    have hbw : dotProduct b w = dotProduct (Xsᵀ *ᵥ Ybar) w - dotProduct d (Xs *ᵥ w) := by
      simp only [b, Matrix.mulVec_sub, sub_dotProduct]
      rw [Matrix.dotProduct_mulVec d Xs w, ← Matrix.mulVec_transpose]
    rw [hQw, hbw]
    ring
  have hquad_id : (1 / 2 : ℝ) * dotProduct w (Q *ᵥ w) - dotProduct b w =
      (1 / 2 : ℝ) * dotProduct (w - ws) (Q *ᵥ (w - ws)) -
        (1 / 2 : ℝ) * dotProduct ws (Q *ᵥ ws) := by
    have hsym1 : dotProduct ws (Q *ᵥ w) = dotProduct w (Q *ᵥ ws) := by
      rw [dotProduct_comm ws (Q *ᵥ w), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hQ_symm]
    have hbilin : dotProduct (w - ws) (Q *ᵥ (w - ws)) =
        dotProduct w (Q *ᵥ w) - 2 * dotProduct w (Q *ᵥ ws) + dotProduct ws (Q *ᵥ ws) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym1]
      ring
    rw [← hQws, dotProduct_comm (Q *ᵥ ws) w, hbilin]
    ring
  have hws_val : dotProduct ws (Q *ᵥ ws) =
      dotProduct (Ybar - d) ((Xs * Q⁻¹ * Xsᵀ) *ᵥ (Ybar - d)) := by
    rw [hQws, dotProduct_comm ws b]
    dsimp [b, ws, fixedSupportMinimizer_def, Xs, Q]
    conv_rhs =>
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec (Ybar - d) (maskedMatrix Xbar s), ← Matrix.mulVec_transpose]
  have hwood : Xs * Q⁻¹ * Xsᵀ =
      (1 : Matrix (Fin p) (Fin p) ℝ) - (outerApproxMat Xbar γ s)⁻¹ := by
    have hw := woodbury_pushThrough Xs hγ
    have hmat : (1 : Matrix (Fin p) (Fin p) ℝ) + γ • (Xs * Xsᵀ) = outerApproxMat Xbar γ s := by
      rw [outerApproxMat_def, maskedMatrix_mul_transpose_eq_sum Xbar hs]
    rw [hmat] at hw
    calc
      Xs * Q⁻¹ * Xsᵀ =
          (1 : Matrix (Fin p) (Fin p) ℝ) - ((1 : Matrix (Fin p) (Fin p) ℝ) - Xs * Q⁻¹ * Xsᵀ) := by
        simp
      _ = (1 : Matrix (Fin p) (Fin p) ℝ) - (outerApproxMat Xbar γ s)⁻¹ := by
        rw [hw]
  have hquad_wood : dotProduct (Ybar - d) ((Xs * Q⁻¹ * Xsᵀ) *ᵥ (Ybar - d)) =
      dotProduct (Ybar - d) (Ybar - d) -
        dotProduct (Ybar - d) ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d)) := by
    rw [hwood, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hYd : -(1 / 2 : ℝ) * dotProduct (Ybar - d) (Ybar - d) + (1 / 2 : ℝ) * dotProduct Ybar Ybar =
      -(1 / 2 : ℝ) * dotProduct d d + dotProduct Ybar d := by
    have hsum : ∑ i : Fin p, (-(1 / 2 : ℝ) * ((Ybar i - d i) * (Ybar i - d i)) +
        (1 / 2 : ℝ) * (Ybar i * Ybar i)) =
        ∑ i : Fin p, (-(1 / 2 : ℝ) * (d i * d i) + Ybar i * d i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    simpa only [dotProduct, Pi.sub_apply, Finset.mul_sum, Finset.sum_add_distrib] using hsum
  rw [hobj_expand, hquad_id, hws_val, hquad_wood, outerApproxVal_def]
  linarith

/-- Proposition `\ref{prop: apply woodbury}` (`root.tex:432-454`): for $\gamma > 0$,
$s \in S^p_k$, and sufficiently large $M$ bounding the unconstrained minimizer $w^*(s)$,
the fixed-support QIP subproblem `\eqref{eq: fixed s}` equals $c(s)$. -/
theorem prop_apply_woodbury {p k : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) {M : ℝ} {s : Fin p → ℝ}
    (hs : s ∈ sparsityPatternSet p k)
    (hM : ∀ j : Fin p, |fixedSupportMinimizer Xbar Ybar γ d s j| ≤ M) :
    fixedSupportVal Xbar Ybar γ d M s = outerApproxVal Xbar Ybar γ d s := by
  have hs01 : ∀ i : Fin p, s i = 0 ∨ s i = 1 := (mem_sparsityPatternSet_iff.mp hs).1
  set ws : Fin p → ℝ := fixedSupportMinimizer Xbar Ybar γ d s
  set Q : Matrix (Fin p) (Fin p) ℝ :=
    (1 / γ) • (1 : Matrix (Fin p) (Fin p) ℝ) + (maskedMatrix Xbar s)ᵀ * maskedMatrix Xbar s
  have hQ_pd : Q.PosDef := posDef_inv_gamma_add_transpose_mul_self (maskedMatrix Xbar s) hγ
  have hws_box : ∀ j : Fin p, -M * s j ≤ ws j ∧ ws j ≤ M * s j := by
    intro j
    rcases hs01 j with hs0 | hs1
    · have hws0 : ws j = 0 := fixedSupportMinimizer_zero_of_eq_zero Xbar Ybar hγ d s hs0
      simp [hs0, hws0]
    · have hbj := abs_le.mp (hM j)
      simpa [hs1] using hbj
  have hws_val : fixedSupportObj Xbar Ybar γ d s ws = outerApproxVal Xbar Ybar γ d s := by
    rw [fixedSupportObj_complete_square Xbar Ybar hγ d hs01 ws]
    simp [ws]
  have hle : ∀ w : Fin p → ℝ,
      outerApproxVal Xbar Ybar γ d s ≤ fixedSupportObj Xbar Ybar γ d s w := by
    intro w
    rw [fixedSupportObj_complete_square Xbar Ybar hγ d hs01 w]
    have hnonneg : 0 ≤ dotProduct (w - ws) (Q *ᵥ (w - ws)) := by
      simpa using hQ_pd.posSemidef.dotProduct_mulVec_nonneg (w - ws)
    linarith
  rw [fixedSupportVal_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨outerApproxVal Xbar Ybar γ d s, by rintro _ ⟨w, _, rfl⟩; exact hle w⟩
      ⟨ws, hws_box, hws_val⟩
  · refine le_csInf ⟨outerApproxVal Xbar Ybar γ d s, ws, hws_box, hws_val⟩ ?_
    rintro _ ⟨w, _, rfl⟩
    exact hle w

end Woodbury

/-! ### Convexity, Continuity, and Fréchet Derivative of $c(s)$ -/

section DerivativeAndConvexity

/-- The convex hull $\mathrm{conv}(S^p_k)$ of the binary sparsity pattern set $S^p_k$. -/
def convSparsityPatternSet (p k : ℕ) : Set (Fin p → ℝ) :=
  convexHull ℝ (sparsityPatternSet p k)

lemma convSparsityPatternSet_def (p k : ℕ) :
    convSparsityPatternSet p k = convexHull ℝ (sparsityPatternSet p k) :=
  rfl

/-- Every point $s \in \mathrm{conv}(S^p_k)$ has nonnegative coordinates $s_i \ge 0$. -/
theorem convSparsityPatternSet_subset_nonneg (p k : ℕ) :
    convSparsityPatternSet p k ⊆ {s : Fin p → ℝ | ∀ i : Fin p, 0 ≤ s i} := by
  refine convexHull_min (fun s hs i ↦ ?_) ?_
  · rcases (mem_sparsityPatternSet_iff.mp hs).1 i with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro s₁ hs₁ s₂ hs₂ a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hs₁ i)) (mul_nonneg hb (hs₂ i))

/-- Matrix inverse quadratic form convexity: for symmetric positive definite matrices $A, B$,
$t \in [0, 1]$, and $z \in \mathbb{R}^p$,
$z^T ((1 - t) A + t B)^{-1} z \le (1 - t) z^T A^{-1} z + t z^T B^{-1} z$. -/
theorem matrix_inv_quad_convex {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : Fin p → ℝ) :
    dotProduct z (((1 - t) • A + t • B)⁻¹ *ᵥ z) ≤
      (1 - t) * dotProduct z (A⁻¹ *ᵥ z) + t * dotProduct z (B⁻¹ *ᵥ z) := by
  set Mt : Matrix (Fin p) (Fin p) ℝ := (1 - t) • A + t • B
  set P : Matrix (Fin p) (Fin p) ℝ := t • A⁻¹ + (1 - t) • B⁻¹
  have hMt_pd : Mt.PosDef := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [Mt] using hA
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simpa [Mt] using hB
      · exact (hA.smul (sub_pos.mpr ht1)).add (hB.smul ht0)
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hA'A : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hBB : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp hB.isUnit)
  have hB'B : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul _ (B.isUnit_iff_isUnit_det.mp hB.isUnit)
  have hMM : Mt * Mt⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Mt.isUnit_iff_isUnit_det.mp hMt_pd.isUnit)
  have hM'M : Mt⁻¹ * Mt = 1 :=
    Matrix.nonsing_inv_mul _ (Mt.isUnit_iff_isUnit_det.mp hMt_pd.isUnit)
  have hMt_A : Mt = A + t • (B - A) := by
    ext i j; simp [Mt]; ring
  have hMt_B : Mt = B - (1 - t) • (B - A) := by
    ext i j; simp [Mt]; ring
  have hA_conj : Mt * A⁻¹ * Mt =
      A + (2 * t) • (B - A) + (t * t) • ((B - A) * A⁻¹ * (B - A)) := by
    have h1 : (A + t • (B - A)) * A⁻¹ = 1 + t • ((B - A) * A⁻¹) := by
      rw [Matrix.add_mul, hAA, Matrix.smul_mul]
    have h2 : (1 + t • ((B - A) * A⁻¹)) * (A + t • (B - A)) =
        A + t • (B - A) +
          (t • ((B - A) * A⁻¹ * A) + (t * t) • ((B - A) * A⁻¹ * (B - A))) := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul]
    rw [hMt_A, h1, h2, Matrix.mul_assoc (B - A) A⁻¹ A, hA'A, Matrix.mul_one, two_mul, add_smul]
    abel
  have hB_conj : Mt * B⁻¹ * Mt =
      B - (2 * (1 - t)) • (B - A) + ((1 - t) * (1 - t)) • ((B - A) * B⁻¹ * (B - A)) := by
    have h1 : (B - (1 - t) • (B - A)) * B⁻¹ = 1 - (1 - t) • ((B - A) * B⁻¹) := by
      rw [Matrix.sub_mul, hBB, Matrix.smul_mul]
    have h2 : (1 - (1 - t) • ((B - A) * B⁻¹)) * (B - (1 - t) • (B - A)) =
        B - (1 - t) • (B - A) -
          ((1 - t) • ((B - A) * B⁻¹ * B) -
            ((1 - t) * (1 - t)) • ((B - A) * B⁻¹ * (B - A))) := by
      conv_lhs =>
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hMt_B, h1, h2, Matrix.mul_assoc (B - A) B⁻¹ B, hB'B, Matrix.mul_one, two_mul, add_smul]
    abel
  have hmid : Mt * ((1 - t) • A⁻¹ + t • B⁻¹) * Mt =
      Mt + (t * (1 - t)) • ((B - A) * P * (B - A)) := by
    have hlin : Mt * ((1 - t) • A⁻¹ + t • B⁻¹) * Mt =
        (1 - t) • (Mt * A⁻¹ * Mt) + t • (Mt * B⁻¹ * Mt) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hquad_lin :
        (1 - t) • ((t * t) • ((B - A) * A⁻¹ * (B - A))) +
          t • (((1 - t) * (1 - t)) • ((B - A) * B⁻¹ * (B - A))) =
        (t * (1 - t)) • ((B - A) * P * (B - A)) := by
      have hP_expand : (B - A) * P * (B - A) =
          t • ((B - A) * A⁻¹ * (B - A)) + (1 - t) • ((B - A) * B⁻¹ * (B - A)) := by
        simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hP_expand, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hcancel :
        (1 - t) • ((2 * t) • (B - A)) - t • ((2 * (1 - t)) • (B - A)) = 0 := by
      rw [smul_smul, smul_smul, ← sub_smul]
      have hcoeff : (1 - t) * (2 * t) - t * (2 * (1 - t)) = 0 := by ring
      rw [hcoeff, zero_smul]
    calc
      Mt * ((1 - t) • A⁻¹ + t • B⁻¹) * Mt
          = (1 - t) • (Mt * A⁻¹ * Mt) + t • (Mt * B⁻¹ * Mt) := hlin
      _ = ((1 - t) • A + t • B) +
            ((1 - t) • ((2 * t) • (B - A)) - t • ((2 * (1 - t)) • (B - A))) +
            ((1 - t) • ((t * t) • ((B - A) * A⁻¹ * (B - A))) +
              t • (((1 - t) * (1 - t)) • ((B - A) * B⁻¹ * (B - A)))) := by
            rw [hA_conj, hB_conj]
            simp only [smul_add, smul_sub]
            abel
      _ = Mt + (t * (1 - t)) • ((B - A) * P * (B - A)) := by
            rw [hcancel, add_zero, hquad_lin]
  have hid : (1 - t) • A⁻¹ + t • B⁻¹ - Mt⁻¹ =
      (t * (1 - t)) • (Mt⁻¹ * (B - A) * P * (B - A) * Mt⁻¹) := by
    calc
      (1 - t) • A⁻¹ + t • B⁻¹ - Mt⁻¹
          = (Mt⁻¹ * Mt) * ((1 - t) • A⁻¹ + t • B⁻¹) * (Mt * Mt⁻¹) - Mt⁻¹ * Mt * Mt⁻¹ := by
            rw [hM'M, hMM, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      _ = Mt⁻¹ * (Mt * ((1 - t) • A⁻¹ + t • B⁻¹) * Mt) * Mt⁻¹ - Mt⁻¹ * Mt * Mt⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Mt⁻¹ * (Mt + (t * (1 - t)) • ((B - A) * P * (B - A))) * Mt⁻¹ - Mt⁻¹ * Mt * Mt⁻¹ := by
            rw [hmid]
      _ = (t * (1 - t)) • (Mt⁻¹ * (B - A) * P * (B - A) * Mt⁻¹) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc, add_sub_cancel_left]
  have hP_psd : P.PosSemidef :=
    (hA.inv.posSemidef.smul ht.1).add (hB.inv.posSemidef.smul (sub_nonneg.mpr ht.2))
  have hMt_symm : Mtᵀ = Mt := by simpa [Matrix.IsHermitian] using hMt_pd.isHermitian
  have hBA_symm : (B - A)ᵀ = B - A := by
    have hA_symm : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
    have hB_symm : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB.isHermitian
    rw [Matrix.transpose_sub, hB_symm, hA_symm]
  have hMt_inv_symm : (Mt⁻¹)ᵀ = Mt⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMt_symm]
  have hrem_nonneg : 0 ≤ dotProduct z ((Mt⁻¹ * (B - A) * P * (B - A) * Mt⁻¹) *ᵥ z) := by
    set u : Fin p → ℝ := ((B - A) * Mt⁻¹) *ᵥ z
    have htrans : (Mt⁻¹ * (B - A))ᵀ = (B - A) * Mt⁻¹ := by
      rw [Matrix.transpose_mul, hBA_symm, hMt_inv_symm]
    have hrew : dotProduct z ((Mt⁻¹ * (B - A) * P * (B - A) * Mt⁻¹) *ᵥ z) =
        dotProduct u (P *ᵥ u) := by
      calc
        dotProduct z ((Mt⁻¹ * (B - A) * P * (B - A) * Mt⁻¹) *ᵥ z)
            = dotProduct z ((Mt⁻¹ * (B - A)) *ᵥ (P *ᵥ u)) := by
              simp only [u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = (z ᵥ* (Mt⁻¹ * (B - A))) ⬝ᵥ (P *ᵥ u) := by
              rw [Matrix.dotProduct_mulVec]
        _ = (((Mt⁻¹ * (B - A))ᵀ) *ᵥ z) ⬝ᵥ (P *ᵥ u) := by
              rw [Matrix.mulVec_transpose]
        _ = dotProduct u (P *ᵥ u) := by
              rw [htrans]
    rw [hrew]
    simpa using hP_psd.dotProduct_mulVec_nonneg u
  have hdiff_nonneg : 0 ≤ dotProduct z (((1 - t) • A⁻¹ + t • B⁻¹ - Mt⁻¹) *ᵥ z) := by
    rw [hid, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hrem_nonneg
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at hdiff_nonneg
  linarith

private lemma outerApproxMat_affine {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ)
    (γ : ℝ) {a b : ℝ} (hab : a + b = 1) (s₁ s₂ : Fin p → ℝ) :
    outerApproxMat Xbar γ (a • s₁ + b • s₂) =
      a • outerApproxMat Xbar γ s₁ + b • outerApproxMat Xbar γ s₂ := by
  ext r c
  simp only [outerApproxMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hsum : ∑ i : Fin p, (a * s₁ i + b * s₂ i) * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r c =
      a * ∑ i : Fin p, s₁ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r c +
        b * ∑ i : Fin p, s₂ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r c := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    calc
      1 + γ * (a * ∑ i : Fin p, s₁ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r r +
            b * ∑ i : Fin p, s₂ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r r)
          = (a + b) * (a + b) +
              γ * (a * ∑ i : Fin p, s₁ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r r +
                b * ∑ i : Fin p, s₂ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r r) := by
            rw [hab, mul_one]
      _ = a * (1 + γ * ∑ i : Fin p, s₁ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r r) +
            b * (1 + γ * ∑ i : Fin p, s₂ i * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r r) := by
            rw [← hab]
            ring
  · simp [hrc]
    ring

/-- Convexity of $c(s)$ on the nonnegative orthant $\{s \in \mathbb{R}^p \mid s \ge 0\}$. -/
theorem outerApproxVal_convexOn_nonneg {p : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) :
    ConvexOn ℝ {s : Fin p → ℝ | ∀ i : Fin p, 0 ≤ s i} (outerApproxVal Xbar Ybar γ d) := by
  refine ⟨fun s₁ hs₁ s₂ hs₂ a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hs₁ i)) (mul_nonneg hb (hs₂ i)), ?_⟩
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have haff : outerApproxMat Xbar γ (a • s₁ + b • s₂) =
      (1 - b) • outerApproxMat Xbar γ s₁ + b • outerApproxMat Xbar γ s₂ := by
    rw [outerApproxMat_affine Xbar γ hab s₁ s₂, ha_eq]
  have hquad := matrix_inv_quad_convex
    (posDef_outerApproxMat Xbar hγ hs₁) (posDef_outerApproxMat Xbar hγ hs₂) hb_mem (Ybar - d)
  rw [outerApproxVal_def, outerApproxVal_def, outerApproxVal_def, haff, ha_eq, smul_eq_mul,
    smul_eq_mul]
  linarith

/-- Proposition `\ref{prop: derivative of cs}` (convexity on $\mathrm{conv}(S^p_k)$):
$c(s)$ is convex on $\mathrm{conv}(S^p_k)$. -/
theorem outerApproxVal_convexOn {p k : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) :
    ConvexOn ℝ (convSparsityPatternSet p k) (outerApproxVal Xbar Ybar γ d) :=
  (outerApproxVal_convexOn_nonneg Xbar Ybar hγ d).subset
    (convSparsityPatternSet_subset_nonneg p k) (convex_convexHull ℝ _)

/-- Vector $\alpha(s) = \bigl(I + \gamma \sum_{i=1}^p s_i \bar{X}_i \bar{X}_i^T\bigr)^{-1}
(\bar{Y} - d)$ from Proposition `\ref{prop: derivative of cs}`. -/
def outerApproxAlpha {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) : Fin p → ℝ :=
  (outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d)

lemma outerApproxAlpha_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) :
    outerApproxAlpha Xbar Ybar γ d s = (outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d) :=
  rfl

/-- Exact gradient vector $\nabla_s c(s)$ with $i$-th component
$-\frac{\gamma}{2} \alpha(s)^T \bar{X}_i \bar{X}_i^T \alpha(s)$
(repairing the missing factor $\gamma$ in `root.tex:469`). -/
def outerApproxGrad {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ -(γ / 2) * dotProduct (outerApproxAlpha Xbar Ybar γ d s)
    (Matrix.vecMulVec (Xbar.col i) (Xbar.col i) *ᵥ outerApproxAlpha Xbar Ybar γ d s)

lemma outerApproxGrad_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) :
    outerApproxGrad Xbar Ybar γ d s =
      fun i ↦ -(γ / 2) * dotProduct (outerApproxAlpha Xbar Ybar γ d s)
        (Matrix.vecMulVec (Xbar.col i) (Xbar.col i) *ᵥ outerApproxAlpha Xbar Ybar γ d s) :=
  rfl

/-- Continuous linear map $h \mapsto \sum_{i=1}^p (\nabla_s c(s))_i h_i$ representing the
Fréchet derivative of $c(s)$. -/
def outerApproxFDeriv {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin p, (outerApproxGrad Xbar Ybar γ d s i) • ContinuousLinearMap.proj i

@[simp]
lemma outerApproxFDeriv_apply {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s h : Fin p → ℝ) :
    outerApproxFDeriv Xbar Ybar γ d s h =
      ∑ i : Fin p, outerApproxGrad Xbar Ybar γ d s i * h i := by
  simp [outerApproxFDeriv]

section FrobeniusFDeriv

open scoped Matrix.Norms.Frobenius

/-- Proposition `\ref{prop: derivative of cs}` (exact Fréchet derivative): at every $s \ge 0$
with $\gamma > 0$, $c$ is Fréchet differentiable at $s$ with derivative
$h \mapsto \sum_{i=1}^p \bigl(-\frac{\gamma}{2}\alpha(s)^T K_i \alpha(s)\bigr) h_i$. -/
theorem hasFDerivAt_outerApproxVal {p : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) {s : Fin p → ℝ}
    (hs : ∀ i : Fin p, 0 ≤ s i) :
    HasFDerivAt (outerApproxVal Xbar Ybar γ d) (outerApproxFDeriv Xbar Ybar γ d s) s := by
  let L : (Fin p → ℝ) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
    ∑ i : Fin p, (ContinuousLinearMap.proj i).smulRight
      (γ • Matrix.vecMulVec (Xbar.col i) (Xbar.col i))
  have hL_apply : ∀ (x : Fin p → ℝ) (r c : Fin p),
      L x r c = ∑ i : Fin p, x i * (γ * Matrix.vecMulVec (Xbar.col i) (Xbar.col i) r c) := by
    intro x r c
    simp [L, Matrix.sum_apply]
  have hM_eq : outerApproxMat Xbar γ = fun x ↦ (1 : Matrix (Fin p) (Fin p) ℝ) + L x := by
    ext x r c
    simp only [outerApproxMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, Finset.mul_sum, hL_apply]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hM_deriv : HasFDerivAt (outerApproxMat Xbar γ) L s := by
    rw [hM_eq]
    exact L.hasFDerivAt.const_add (1 : Matrix (Fin p) (Fin p) ℝ)
  set u : (Matrix (Fin p) (Fin p) ℝ)ˣ := (posDef_outerApproxMat Xbar hγ hs).isUnit.unit
  have hu_val : (u : Matrix (Fin p) (Fin p) ℝ) = outerApproxMat Xbar γ s :=
    (posDef_outerApproxMat Xbar hγ hs).isUnit.unit_spec
  have hinv_eq : (fun x ↦ (outerApproxMat Xbar γ x)⁻¹) =
      Ring.inverse ∘ outerApproxMat Xbar γ :=
    funext fun x ↦ Matrix.nonsing_inv_eq_ringInverse (outerApproxMat Xbar γ x)
  have hinv_deriv : HasFDerivAt (fun x ↦ (outerApproxMat Xbar γ x)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ)
        (outerApproxMat Xbar γ s)⁻¹ (outerApproxMat Xbar γ s)⁻¹).comp L) s := by
    rw [hinv_eq]
    have hri := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    have hu_inv : ((u⁻¹ : (Matrix (Fin p) (Fin p) ℝ)ˣ) : Matrix (Fin p) (Fin p) ℝ) =
        (outerApproxMat Xbar γ s)⁻¹ := by
      rw [← Ring.inverse_unit, hu_val, ← Matrix.nonsing_inv_eq_ringInverse]
    rw [hu_val, hu_inv] at hri
    exact hri.comp s hM_deriv
  let φ : Matrix (Fin p) (Fin p) ℝ → ℝ :=
    fun A ↦ (1 / 2 : ℝ) * dotProduct (Ybar - d) (A *ᵥ (Ybar - d))
  have hφ_blm : IsBoundedLinearMap ℝ φ := by
    refine
      { map_add := fun A B ↦ by simp only [φ, Matrix.add_mulVec, dotProduct_add, mul_add]
        map_smul := fun r A ↦ by
          simp only [φ, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul]
          ring
        bound := ?_ }
    refine ⟨1 + ∑ r : Fin p, ∑ c : Fin p, |(1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)|,
      by positivity, fun A ↦ ?_⟩
    have hentry : ∀ r c : Fin p, |A r c| ≤ ‖A‖ := fun r c ↦ by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm A r c
    have hφ_sum : φ A = ∑ r : Fin p, ∑ c : Fin p,
        ((1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)) * A r c := by
      simp only [φ, dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [Real.norm_eq_abs, hφ_sum]
    calc
      |∑ r : Fin p, ∑ c : Fin p, ((1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)) * A r c|
          ≤ ∑ r : Fin p, |∑ c : Fin p,
              ((1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)) * A r c| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin p, ∑ c : Fin p,
            |((1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)) * A r c| :=
          Finset.sum_le_sum fun r _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin p, ∑ c : Fin p,
            |(1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)| * ‖A‖ := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hentry r c) (abs_nonneg _)
      _ = (∑ r : Fin p, ∑ c : Fin p,
            |(1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)|) * ‖A‖ := by
          simp only [← Finset.sum_mul]
      _ ≤ (1 + ∑ r : Fin p, ∑ c : Fin p,
            |(1 / 2 : ℝ) * (Ybar r - d r) * (Ybar c - d c)|) * ‖A‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)
  have hval_eq : outerApproxVal Xbar Ybar γ d =
      fun x ↦ φ ((outerApproxMat Xbar γ x)⁻¹) +
        (-(1 / 2 : ℝ) * dotProduct d d + dotProduct Ybar d) := by
    ext x
    rw [outerApproxVal_def]
    dsimp [φ]
    ring
  have hcomp := (hφ_blm.hasFDerivAt.comp s hinv_deriv).add_const
    (-(1 / 2 : ℝ) * dotProduct d d + dotProduct Ybar d)
  have hcomp' : HasFDerivAt (outerApproxVal Xbar Ybar γ d)
      (hφ_blm.toContinuousLinearMap.comp
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ)
          (outerApproxMat Xbar γ s)⁻¹ (outerApproxMat Xbar γ s)⁻¹).comp L)) s := by
    rw [hval_eq]
    exact hcomp
  convert hcomp' using 1
  refine ContinuousLinearMap.ext fun h ↦ ?_
  set Ms_inv : Matrix (Fin p) (Fin p) ℝ := (outerApproxMat Xbar γ s)⁻¹
  have hrhs :
      (hφ_blm.toContinuousLinearMap.comp
        ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin p) (Fin p) ℝ)
          (outerApproxMat Xbar γ s)⁻¹ (outerApproxMat Xbar γ s)⁻¹).comp L)) h =
      (1 / 2 : ℝ) * dotProduct (Ybar - d) ((-(Ms_inv * L h * Ms_inv)) *ᵥ (Ybar - d)) := rfl
  rw [outerApproxFDeriv_apply, hrhs]
  have hMs_symm : Ms_invᵀ = Ms_inv := by
    have hsym : (outerApproxMat Xbar γ s)ᵀ = outerApproxMat Xbar γ s := by
      simpa [Matrix.IsHermitian] using (posDef_outerApproxMat Xbar hγ hs).isHermitian
    rw [Matrix.transpose_nonsing_inv, hsym]
  have hLh : L h = γ • ∑ i : Fin p, h i • Matrix.vecMulVec (Xbar.col i) (Xbar.col i) := by
    ext r c
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, hL_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hbilin : dotProduct (Ybar - d) ((-(Ms_inv * L h * Ms_inv)) *ᵥ (Ybar - d)) =
      -dotProduct (outerApproxAlpha Xbar Ybar γ d s)
        (L h *ᵥ outerApproxAlpha Xbar Ybar γ d s) := by
    have hmul : (-(Ms_inv * L h * Ms_inv)) *ᵥ (Ybar - d) =
        -(Ms_inv *ᵥ (L h *ᵥ outerApproxAlpha Xbar Ybar γ d s)) := by
      simp only [outerApproxAlpha_def, Ms_inv, Matrix.neg_mulVec,
        Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hmul, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hMs_symm]
    rfl
  rw [hbilin, hLh, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, outerApproxAlpha_def]
  have hvec_sum :
      (∑ i : Fin p, h i • Matrix.vecMulVec (Xbar.col i) (Xbar.col i)) *ᵥ
        ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d)) =
      ∑ i : Fin p, h i •
        (Matrix.vecMulVec (Xbar.col i) (Xbar.col i) *ᵥ
          ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d))) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  have hsum : dotProduct ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d))
      ((∑ i : Fin p, h i • Matrix.vecMulVec (Xbar.col i) (Xbar.col i)) *ᵥ
        ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d))) =
      ∑ i : Fin p, h i * dotProduct ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d))
        (Matrix.vecMulVec (Xbar.col i) (Xbar.col i) *ᵥ
          ((outerApproxMat Xbar γ s)⁻¹ *ᵥ (Ybar - d))) := by
    rw [hvec_sum]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp only [hsum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [outerApproxGrad_def, outerApproxAlpha_def]
  ring

end FrobeniusFDeriv

/-- Proposition `\ref{prop: derivative of cs}` (exact partial derivative): for every coordinate
$i \in \llbracket p \rrbracket$, $\frac{\partial c(s)}{\partial s_i} =
-\frac{\gamma}{2}\alpha(s)^T \bar{X}_i \bar{X}_i^T \alpha(s)$. -/
theorem partial_deriv_outerApproxVal {p : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) {s : Fin p → ℝ}
    (hs : ∀ i : Fin p, 0 ≤ s i) (i : Fin p) :
    HasDerivAt (fun t : ℝ ↦ outerApproxVal Xbar Ybar γ d (Function.update s i t))
      (outerApproxGrad Xbar Ybar γ d s i) (s i) := by
  have hline : HasDerivAt (fun t : ℝ ↦ s + (t - s i) • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) (s i) := by
    simpa using (((hasDerivAt_id (s i)).sub_const (s i)).smul_const
      (Pi.single i (1 : ℝ))).const_add s
  have hs0 : s + (s i - s i) • Pi.single i (1 : ℝ) = s := by simp
  have heq : (fun t : ℝ ↦ outerApproxVal Xbar Ybar γ d (Function.update s i t)) =
      outerApproxVal Xbar Ybar γ d ∘ (fun t : ℝ ↦ s + (t - s i) • Pi.single i (1 : ℝ)) := by
    ext t
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hcomp := (hs0 ▸ hasFDerivAt_outerApproxVal Xbar Ybar hγ d hs).comp_hasDerivAt (s i) hline
  rw [heq]
  convert hcomp using 1
  simp [outerApproxFDeriv_apply, Pi.single_apply]

/-- Continuity of $c(s)$ on the nonnegative orthant $\{s \in \mathbb{R}^p \mid s \ge 0\}$. -/
theorem outerApproxVal_continuousOn_nonneg {p : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) :
    ContinuousOn (outerApproxVal Xbar Ybar γ d) {s : Fin p → ℝ | ∀ i : Fin p, 0 ≤ s i} :=
  fun _ hs ↦ (hasFDerivAt_outerApproxVal Xbar Ybar hγ d hs).continuousAt.continuousWithinAt

/-- Proposition `\ref{prop: derivative of cs}` (continuity on $\mathrm{conv}(S^p_k)$):
$c(s)$ is continuous on $\mathrm{conv}(S^p_k)$. -/
theorem outerApproxVal_continuousOn {p k : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) :
    ContinuousOn (outerApproxVal Xbar Ybar γ d) (convSparsityPatternSet p k) :=
  (outerApproxVal_continuousOn_nonneg Xbar Ybar hγ d).mono
    (convSparsityPatternSet_subset_nonneg p k)

/-- First-order convexity lower bound (supporting tangent inequality) for $c(s)$ on
$\{s \in \mathbb{R}^p \mid s \ge 0\}$:
$c(s_0) + \langle \nabla c(s_0), s - s_0 \rangle \le c(s)$. -/
theorem outerApproxVal_subgradient_le {p : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (d : Fin p → ℝ) {s₀ s : Fin p → ℝ}
    (hs₀ : ∀ i : Fin p, 0 ≤ s₀ i) (hs : ∀ i : Fin p, 0 ≤ s i) :
    outerApproxVal Xbar Ybar γ d s₀ +
        ∑ i : Fin p, outerApproxGrad Xbar Ybar γ d s₀ i * (s i - s₀ i) ≤
      outerApproxVal Xbar Ybar γ d s := by
  let g : ℝ → ℝ := fun t ↦ outerApproxVal Xbar Ybar γ d (s₀ + t • (s - s₀))
  have hg_deriv : HasDerivAt g
      (∑ i : Fin p, outerApproxGrad Xbar Ybar γ d s₀ i * (s i - s₀ i)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ s₀ + t • (s - s₀)) (s - s₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (s - s₀)).const_add s₀
    have hs0 : s₀ + (0 : ℝ) • (s - s₀) = s₀ := by simp
    have hc := (hs0 ▸ hasFDerivAt_outerApproxVal Xbar Ybar hγ d hs₀).comp_hasDerivAt 0 hline
    change HasDerivAt g _ 0 at hc
    convert hc using 1
    simp [outerApproxFDeriv_apply]
  have hg_slope : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : Fin p, outerApproxGrad Xbar Ybar γ d s₀ i * (s i - s₀ i))) := by
    have hslope := hg_deriv.tendsto_slope_zero
    simpa [div_eq_inv_mul] using
      hslope.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (g t - g 0) / t ≤ outerApproxVal Xbar Ybar γ d s - outerApproxVal Xbar Ybar γ d s₀ := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    have hconv := (outerApproxVal_convexOn_nonneg Xbar Ybar hγ d).2 hs₀ hs
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hcomb : (1 - t) • s₀ + t • s = s₀ + t • (s - s₀) := by
      ext i; simp; ring
    have hgt : g t ≤ (1 - t) * g 0 + t * outerApproxVal Xbar Ybar γ d s := by
      simpa [g, hcomb] using hconv
    have hg0 : g 0 = outerApproxVal Xbar Ybar γ d s₀ := by simp [g]
    rw [hg0] at hgt
    rw [div_le_iff₀ ht.1]
    linarith
  have hlim := le_of_tendsto hg_slope hbound
  linarith

end DerivativeAndConvexity

/-! ### Cutting-Plane Outer Approximation Algorithm (`algo: local`) -/

section OuterApproxAlgorithm

/-- Linear outer-approximation cut $\eta \ge c(s_{\mathrm{prev}}) +
\langle \nabla c(s_{\mathrm{prev}}), s - s_{\mathrm{prev}} \rangle$ from Algorithm
`\ref{algo: local}` (`root.tex:487`). -/
def IsOuterApproxCut {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s_prev s : Fin p → ℝ) (η : ℝ) : Prop :=
  outerApproxVal Xbar Ybar γ d s_prev +
    ∑ j : Fin p, outerApproxGrad Xbar Ybar γ d s_prev j * (s j - s_prev j) ≤ η

lemma isOuterApproxCut_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d s_prev s : Fin p → ℝ) (η : ℝ) :
    IsOuterApproxCut Xbar Ybar γ d s_prev s η =
      (outerApproxVal Xbar Ybar γ d s_prev +
        ∑ j : Fin p, outerApproxGrad Xbar Ybar γ d s_prev j * (s j - s_prev j) ≤ η) :=
  rfl

@[simp]
lemma isOuterApproxCut_iff {p : ℕ} {Xbar : Matrix (Fin p) (Fin p) ℝ} {Ybar : Fin p → ℝ}
    {γ : ℝ} {d s_prev s : Fin p → ℝ} {η : ℝ} :
    IsOuterApproxCut Xbar Ybar γ d s_prev s η ↔
      outerApproxVal Xbar Ybar γ d s_prev +
        ∑ j : Fin p, outerApproxGrad Xbar Ybar γ d s_prev j * (s j - s_prev j) ≤ η :=
  Iff.rfl

/-- Master-problem step condition for $(s_{t+1}, \eta_{t+1})$ in Algorithm `\ref{algo: local}`
(`root.tex:487`): $(s_{t+1}, \eta_{t+1})$ minimizes $\eta$ subject to $s \in S^p_k$ and all
accumulated cuts for $i \le t$. -/
def IsOuterApproxStep {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d : Fin p → ℝ) (k t : ℕ)
    (s : ℕ → Fin p → ℝ) (η : ℕ → ℝ) : Prop :=
  s (t + 1) ∈ sparsityPatternSet p k ∧
    (∀ i ≤ t, IsOuterApproxCut Xbar Ybar γ d (s i) (s (t + 1)) (η (t + 1))) ∧
    ∀ (s' : Fin p → ℝ) (η' : ℝ),
      s' ∈ sparsityPatternSet p k →
      (∀ i ≤ t, IsOuterApproxCut Xbar Ybar γ d (s i) s' η') →
      η (t + 1) ≤ η'

lemma isOuterApproxStep_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d : Fin p → ℝ) (k t : ℕ)
    (s : ℕ → Fin p → ℝ) (η : ℕ → ℝ) :
    IsOuterApproxStep Xbar Ybar γ d k t s η =
      (s (t + 1) ∈ sparsityPatternSet p k ∧
        (∀ i ≤ t, IsOuterApproxCut Xbar Ybar γ d (s i) (s (t + 1)) (η (t + 1))) ∧
        ∀ (s' : Fin p → ℝ) (η' : ℝ),
          s' ∈ sparsityPatternSet p k →
          (∀ i ≤ t, IsOuterApproxCut Xbar Ybar γ d (s i) s' η') →
          η (t + 1) ≤ η') :=
  rfl

/-- Trajectory $(s_t, \eta_t)_{t \in \mathbb{N}}$ generated by the outer approximation
cutting-plane master problem in Algorithm `\ref{algo: local}` starting from $s_0 \in S^p_k$. -/
def OuterApproxTraj {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d : Fin p → ℝ) (k : ℕ)
    (s : ℕ → Fin p → ℝ) (η : ℕ → ℝ) : Prop :=
  s 0 ∈ sparsityPatternSet p k ∧ ∀ t : ℕ, IsOuterApproxStep Xbar Ybar γ d k t s η

lemma outerApproxTraj_def {p : ℕ} (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ)
    (γ : ℝ) (d : Fin p → ℝ) (k : ℕ)
    (s : ℕ → Fin p → ℝ) (η : ℕ → ℝ) :
    OuterApproxTraj Xbar Ybar γ d k s η =
      (s 0 ∈ sparsityPatternSet p k ∧ ∀ t : ℕ, IsOuterApproxStep Xbar Ybar γ d k t s η) :=
  rfl

theorem outerApproxTraj_mem_sparsityPatternSet {p k : ℕ}
    {Xbar : Matrix (Fin p) (Fin p) ℝ} {Ybar : Fin p → ℝ} {γ : ℝ} {d : Fin p → ℝ}
    {s : ℕ → Fin p → ℝ} {η : ℕ → ℝ}
    (htraj : OuterApproxTraj Xbar Ybar γ d k s η) (t : ℕ) :
    s t ∈ sparsityPatternSet p k := by
  cases t with
  | zero => exact htraj.1
  | succ t => exact (htraj.2 t).1

private lemma nonneg_of_mem_sparsityPatternSet {p k : ℕ} {s : Fin p → ℝ}
    (hs : s ∈ sparsityPatternSet p k) (i : Fin p) :
    0 ≤ s i := by
  rcases (mem_sparsityPatternSet_iff.mp hs).1 i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Existence of an outer-approximation cutting-plane trajectory from any warm start
$s_0 \in S^p_k$ and initial lower bound $\eta_0 \in \mathbb{R}$. -/
theorem exists_outerApproxTraj {p k : ℕ}
    (Xbar : Matrix (Fin p) (Fin p) ℝ) (Ybar : Fin p → ℝ) (γ : ℝ) (d : Fin p → ℝ)
    {s₀ : Fin p → ℝ} (hs₀ : s₀ ∈ sparsityPatternSet p k) (η₀ : ℝ) :
    ∃ (s : ℕ → Fin p → ℝ) (η : ℕ → ℝ),
      s 0 = s₀ ∧ η 0 = η₀ ∧ OuterApproxTraj Xbar Ybar γ d k s η := by
  classical
  let Sfin : Finset (Fin p → ℝ) := (finite_sparsityPatternSet p k).toFinset
  have hSfin_ne : Sfin.Nonempty := by
    obtain ⟨w, hw⟩ := nonempty_sparsityPatternSet p k
    exact ⟨w, (finite_sparsityPatternSet p k).mem_toFinset.mpr hw⟩
  let cutVal : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun sp sc ↦
    outerApproxVal Xbar Ybar γ d sp +
      ∑ j : Fin p, outerApproxGrad Xbar Ybar γ d sp j * (sc j - sp j)
  let nextStep : ℕ → (ℕ → (Fin p → ℝ) × ℝ) → (Fin p → ℝ) × ℝ := fun t f ↦
    let obj : (Fin p → ℝ) → ℝ := fun sc ↦
      ((Finset.range (t + 1)).image fun i ↦ cutVal (f i).1 sc).max'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩)
    let hmin := Sfin.exists_min_image obj hSfin_ne
    (Classical.choose hmin, obj (Classical.choose hmin))
  let seq : ℕ → ℕ → (Fin p → ℝ) × ℝ :=
    Nat.rec (fun _ ↦ (s₀, η₀)) fun t f ↦ Function.update f (t + 1) (nextStep t f)
  have hseq_stable : ∀ (t i : ℕ), i ≤ t → seq t i = seq i i := by
    intro t
    induction t with
    | zero =>
      intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      rfl
    | succ t ih =>
      intro i hi
      rcases Nat.of_le_succ hi with hit | rfl
      · have hne : i ≠ t + 1 := by omega
        simp only [seq, Function.update_of_ne hne]
        exact ih i hit
      · rfl
  let s : ℕ → Fin p → ℝ := fun t ↦ (seq t t).1
  let η : ℕ → ℝ := fun t ↦ (seq t t).2
  refine ⟨s, η, rfl, rfl, hs₀, fun t ↦ ?_⟩
  let obj : (Fin p → ℝ) → ℝ := fun sc ↦
    ((Finset.range (t + 1)).image fun i ↦ cutVal (seq t i).1 sc).max'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩)
  have hmin := Sfin.exists_min_image obj hSfin_ne
  have hst1 : (s (t + 1), η (t + 1)) = (Classical.choose hmin, obj (Classical.choose hmin)) := by
    simp only [s, η, seq, Function.update_self, nextStep, obj]
  have hs_next : s (t + 1) = Classical.choose hmin := congrArg Prod.fst hst1
  have hη_next : η (t + 1) = obj (Classical.choose hmin) := congrArg Prod.snd hst1
  refine ⟨?_, fun i hi ↦ ?_, ?_⟩
  · rw [hs_next]
    exact (finite_sparsityPatternSet p k).mem_toFinset.mp (Classical.choose_spec hmin).1
  · rw [isOuterApproxCut_iff, hs_next, hη_next]
    have hstab : (seq t i).1 = s i := congrArg Prod.fst (hseq_stable t i hi)
    have hmem_img : cutVal (s i) (Classical.choose hmin) ∈
        (Finset.range (t + 1)).image fun m ↦ cutVal (seq t m).1 (Classical.choose hmin) := by
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
      rw [hstab]
    exact Finset.le_max' _ _ hmem_img
  · intro s' η' hs' hcuts
    rw [hη_next]
    refine le_trans ((Classical.choose_spec hmin).2 s'
      ((finite_sparsityPatternSet p k).mem_toFinset.mpr hs')) ?_
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨i, hi_rng, rfl⟩ := Finset.mem_image.mp hy
    have hi : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
    have hstab : (seq t i).1 = s i := congrArg Prod.fst (hseq_stable t i hi)
    rw [hstab]
    exact hcuts i hi

/-- Every master-problem lower bound $\eta_{t+1}$ satisfies $\eta_{t+1} \le c(s')$ for all
$s' \in S^p_k$. -/
theorem outerApprox_eta_succ_le {p k : ℕ}
    {Xbar : Matrix (Fin p) (Fin p) ℝ} {Ybar : Fin p → ℝ} {γ : ℝ} (hγ : 0 < γ) {d : Fin p → ℝ}
    {s : ℕ → Fin p → ℝ} {η : ℕ → ℝ}
    (htraj : OuterApproxTraj Xbar Ybar γ d k s η) (t : ℕ)
    {s' : Fin p → ℝ} (hs' : s' ∈ sparsityPatternSet p k) :
    η (t + 1) ≤ outerApproxVal Xbar Ybar γ d s' := by
  refine (htraj.2 t).2.2 s' (outerApproxVal Xbar Ybar γ d s') hs' fun i _ ↦ ?_
  rw [isOuterApproxCut_iff]
  exact outerApproxVal_subgradient_le Xbar Ybar hγ d
    (nonneg_of_mem_sparsityPatternSet (outerApproxTraj_mem_sparsityPatternSet htraj i))
    (nonneg_of_mem_sparsityPatternSet hs')

/-- Monotonicity of the master-problem lower bounds $\eta_{t+1} \le \eta_{t+2}$ along any
trajectory of Algorithm `\ref{algo: local}` (`root.tex:578`). -/
theorem outerApprox_eta_mono {p k : ℕ}
    {Xbar : Matrix (Fin p) (Fin p) ℝ} {Ybar : Fin p → ℝ} {γ : ℝ} {d : Fin p → ℝ}
    {s : ℕ → Fin p → ℝ} {η : ℕ → ℝ}
    (htraj : OuterApproxTraj Xbar Ybar γ d k s η) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    η (t₁ + 1) ≤ η (t₂ + 1) := by
  refine (htraj.2 t₁).2.2 (s (t₂ + 1)) (η (t₂ + 1)) (htraj.2 t₂).1 fun i hi ↦ ?_
  exact (htraj.2 t₂).2.1 i (le_trans hi ht)

/-- Global optimality upon stopping (`root.tex:484, 578`): once the master-problem lower bound
$\eta_{t+1}$ reaches $c(s_{t+1})$, the iterate $s_{t+1}$ is a global minimizer of $c(s)$ over
$S^p_k$. -/
theorem outerApprox_optimal_of_stop {p k : ℕ}
    {Xbar : Matrix (Fin p) (Fin p) ℝ} {Ybar : Fin p → ℝ} {γ : ℝ} (hγ : 0 < γ) {d : Fin p → ℝ}
    {s : ℕ → Fin p → ℝ} {η : ℕ → ℝ}
    (htraj : OuterApproxTraj Xbar Ybar γ d k s η) (t : ℕ)
    (hstop : outerApproxVal Xbar Ybar γ d (s (t + 1)) ≤ η (t + 1))
    {s' : Fin p → ℝ} (hs' : s' ∈ sparsityPatternSet p k) :
    outerApproxVal Xbar Ybar γ d (s (t + 1)) ≤ outerApproxVal Xbar Ybar γ d s' :=
  le_trans hstop (outerApprox_eta_succ_le hγ htraj t hs')

/-- Before the stopping condition $c(s_t) \le \eta_t$ triggers, all visited iterates
$s_0, \dots, s_T$ are pairwise distinct elements of $S^p_k$. -/
theorem outerApprox_injOn_before_stop {p k : ℕ}
    {Xbar : Matrix (Fin p) (Fin p) ℝ} {Ybar : Fin p → ℝ} {γ : ℝ} {d : Fin p → ℝ}
    {s : ℕ → Fin p → ℝ} {η : ℕ → ℝ}
    (htraj : OuterApproxTraj Xbar Ybar γ d k s η) {T : ℕ}
    (hnot : ∀ t ≤ T, η t < outerApproxVal Xbar Ybar γ d (s t)) :
    Set.InjOn s (Finset.range (T + 1)) := by
  suffices hlt : ∀ {i j : ℕ}, i < j → j ≤ T → s i ≠ s j by
    intro i hi j hj hsij
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hi hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hlt hij hj hsij).elim
    · rfl
    · exact (hlt hji hi hsij.symm).elim
  intro i j hij hjT hsij
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hle_m : i ≤ i + m := Nat.le_add_right i m
  have hcut := (htraj.2 (i + m)).2.1 i hle_m
  rw [isOuterApproxCut_iff] at hcut
  have hsub : ∀ r : Fin p, s (i + m + 1) r - s i r = 0 := fun r ↦ by
    rw [hsij, sub_self]
  simp only [hsub, mul_zero, Finset.sum_const_zero, add_zero] at hcut
  have hstop_j : outerApproxVal Xbar Ybar γ d (s (i + m + 1)) ≤ η (i + m + 1) := by
    rw [← hsij]
    exact hcut
  exact not_lt_of_ge hstop_j (hnot (i + m + 1) hjT)

/-- Finite termination of Algorithm `\ref{algo: local}` (`root.tex:497`): because $S^p_k$ is
finite and no support pattern can repeat prior to termination, the stopping condition
$c(s_t) \le \eta_t$ holds within at most $|S^p_k| + 1$ iterations. -/
theorem outerApprox_finite_termination {p k : ℕ}
    {Xbar : Matrix (Fin p) (Fin p) ℝ} {Ybar : Fin p → ℝ} {γ : ℝ} {d : Fin p → ℝ}
    {s : ℕ → Fin p → ℝ} {η : ℕ → ℝ}
    (htraj : OuterApproxTraj Xbar Ybar γ d k s η) :
    ∃ t ≤ (finite_sparsityPatternSet p k).toFinset.card + 1,
      outerApproxVal Xbar Ybar γ d (s t) ≤ η t := by
  by_contra hno
  push Not at hno
  set Ncard : ℕ := (finite_sparsityPatternSet p k).toFinset.card
  have hinj : Set.InjOn s (Finset.range (Ncard + 1)) :=
    outerApprox_injOn_before_stop htraj fun t ht ↦ hno t (Nat.le_succ_of_le ht)
  have hsub : (Finset.range (Ncard + 1)).image s ⊆ (finite_sparsityPatternSet p k).toFinset := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact (finite_sparsityPatternSet p k).mem_toFinset.mpr
      (outerApproxTraj_mem_sparsityPatternSet htraj t)
  have hcard_le : ((Finset.range (Ncard + 1)).image s).card ≤ Ncard :=
    Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard_le
  exact Nat.not_succ_le_self Ncard hcard_le

end OuterApproxAlgorithm

end Papers.arxiv_2204_00529
