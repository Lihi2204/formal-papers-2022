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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Hessian

/-!
# Notations, Assumptions, and Preliminary Matrix Results

This module formalizes under standard Lean axioms the foundational definitions, standing
regularity and structural assumptions, and preliminary matrix-analytic lemmas from Sections 1.1,
2.1–2.3, and 4 of Md Sarowar Morshed, *Augmented Newton Method for Optimization: Global Linear Rate
and Momentum Interpretation* (`arXiv:2205.11033v1`).

All vector-space constructions live on `EuclideanSpace ℝ (Fin n)` for arbitrary dimension `n : ℕ`
(including `n = 0`), and all matrix operators live in `Matrix (Fin n) (Fin n) ℝ` (or rectangular
`Matrix (Fin m) (Fin n) ℝ` for Woodbury and kernel/range identities).

## Main declarations

- `Papers.arxiv_2205_11033.quadNormSq`: the matrix-weighted quadratic form
  `⟪x, B.toEuclideanLin x⟫_ℝ` ($\|x\|_B^2 = x^\top B x$), together with bilinearity, polarization,
  congruence, positive-semidefinite kernel characterization, and positive-definite definiteness.
- `Papers.arxiv_2205_11033.hessianMatrix`: the Hessian matrix $\nabla^2 f(x) = \mathbf{H}(x)$ of
  $f : \mathbb{R}^n \to \mathbb{R}$, with symmetry (`isHermitian_hessianMatrix`) and positive
  semidefiniteness for convex objectives (`posSemidef_hessianMatrix`).
- `Papers.arxiv_2205_11033.pinv_eq_covariancePseudoInverse_of_posSemidef`: identification of the
  Moore–Penrose pseudoinverse `H.pinv` with `H.covariancePseudoInverse` for positive-semidefinite
  matrices, yielding `CFC.sqrt H.pinv = (CFC.sqrt H).pinv`, orthogonal range projections, and
  square-root action on `LinearMap.range H.toEuclideanLin`.
- `Papers.arxiv_2205_11033.optVal`, `Papers.arxiv_2205_11033.newtonStep`,
  `Papers.arxiv_2205_11033.dampedNewtonStep`, `Papers.arxiv_2205_11033.newtonDecrement`:
  optimal objective value $f^*$ and classical/damped Newton steps and Newton decrement.
- `Papers.arxiv_2205_11033.regInvMatrix`, `Papers.arxiv_2205_11033.dualCurvMatrix`,
  `Papers.arxiv_2205_11033.levelPairSet`, `Papers.arxiv_2205_11033.levelSet`: the regularized
  inverse matrix $\mathbf{K}(x)$, dual curvature matrix $\mathbf{L}(x)$, and sublevel sets
  $\mathcal{Q}_\rho$.
- `Papers.arxiv_2205_11033.IsRelSmoothConvexOn`, `Papers.arxiv_2205_11033.IsGradInHessianRange`,
  `Papers.arxiv_2205_11033.IsAnmStepRegular`: relative smoothness/convexity, gradient range
  inclusion, and Augmented Newton step regularity predicates.
- `Papers.arxiv_2205_11033.isLeast_inner_add_half_quadNormSq`,
  `Papers.arxiv_2205_11033.iInf_inner_add_half_quadNormSq_eq`: exact minimization of quadratic
  models over `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2205_11033.sub_optVal_le_half_inv_quadNormSq_pinv` and
  `Papers.arxiv_2205_11033.exists_not_sub_optVal_le_outside_levelSet`: suboptimality bound in
  terms of the squared dual Hessian norm on `levelSet`, together with a polynomial counterexample
  outside `levelSet`.
- `Papers.arxiv_2205_11033.woodbury_matrix_inv`,
  `Papers.arxiv_2205_11033.hessianMatrix_mul_regInvMatrix`,
  `Papers.arxiv_2205_11033.mul_regInvMatrix_mul_eq`,
  `Papers.arxiv_2205_11033.ker_toEuclideanLin_transpose_mul_posSemidef_mul`,
  `Papers.arxiv_2205_11033.range_toEuclideanLin_transpose_eq_transpose_mul_posSemidef_mul`:
  Woodbury inversion, regularized Hessian/dual curvature identities, and nullspace/range invariance
  under positive-semidefinite congruence.

## Source correspondence

- Section 1.1, Equations (1)–(3): `optVal`, `newtonStep`, `dampedNewtonStep`,
  `newtonDecrement`.
- Section 2.1, Equation (4) and Equation (6):
  `quadNormSq`, `hessianMatrix`, `regInvMatrix`, `dualCurvMatrix`, `levelPairSet`, `levelSet`.
- Section 2.2, Assumption 1 (`\label{als:an:a:1}`, Equations (7)–(8)
  `\label{als:an:7}`) and Assumption 2:
  `IsRelSmoothConvexOn`, `IsGradInHessianRange`, `isGradInHessianRange_of_posDef`.
- Section 4, Assumption 3 (`\label{als:an:a:3}`, Equation (49)
  `\label{als:an:49}`): `IsAnmStepRegular`, `isAnmStepRegular_of_posDef`.
- Section 2.3, Lemma 1 (`\label{als:an:lem:1}`, Equation (9)
  `\label{als:an:9}`): `isLeast_inner_add_half_quadNormSq`, `iInf_inner_add_half_quadNormSq_eq`.
- Section 2.3, Lemma 2 (`\label{als:an:lem:2}`, Equation (10) `\label{als:an:10}`):
  `sub_optVal_le_half_inv_quadNormSq_pinv`, `exists_not_sub_optVal_le_outside_levelSet`.
- Section 2.3, Lemma 4 (`\label{als:an:lem:4}`, Equation (14) `\label{als:an:14}`):
  `woodbury_matrix_inv`.
- Section 2.3, Lemma 5 (`\label{als:an:lem:5}`, Equations (15)–(16) `\label{als:an:15}`):
  `hessianMatrix_mul_regInvMatrix`, `regInvMatrix_mul_hessianMatrix`,
  `mul_regInvMatrix_mul_eq`.
- Section 2.3, Lemma 6:
  `ker_toEuclideanLin_transpose_mul_posSemidef_mul`,
  `range_toEuclideanLin_transpose_eq_transpose_mul_posSemidef_mul`.

## Formalization Notes

- In `arXiv:2205.11033v1`, Lemma 2 (`\label{als:an:lem:2}`, Equation (10)) states
  $f(x_k) - f^* \le \frac{1}{2\mu} \|\nabla f(x_k)\|_{\mathbf{H}^\dagger(x_k)}^2$ under
  Assumptions 1 and 2 without explicitly listing $x_k \in \mathcal{Q}_\rho$ in the lemma statement,
  whereas its proof substitutes $y = x_k$ and $x = x^*$ into Equation (8) of Assumption 1 (which is
  assumed only for $x, y \in \mathcal{Q}_\rho$). For points $x \notin \mathcal{Q}_\rho$, Equation
  (10) need not hold even when $f$ is smooth, strongly convex, bounded from below with a unique
  global minimizer, $G \succ 0$, $\rho > 0$, $x_0 \neq x^*$, and Assumptions 1 and 2 hold; see
  `exists_not_sub_optVal_le_outside_levelSet`. Including $x_k \in \mathcal{Q}_\rho$ (along with the
  standing convexity, differentiability, and minimizer-existence assumptions) yields the sharp
  statement `sub_optVal_le_half_inv_quadNormSq_pinv`.
-/

@[expose] public section

namespace Papers.arxiv_2205_11033

open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Matrix-weighted quadratic form (`quadNormSq`) -/

/-- The matrix-weighted quadratic form $\langle x, B x \rangle = x^\top B x$ on
`EuclideanSpace ℝ (Fin n)`. For positive-definite `B`, this is the squared $B$-norm $\|x\|_B^2$. -/
noncomputable def quadNormSq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, B.toEuclideanLin x⟫_ℝ

/-- Definitional unfolding of `quadNormSq`. -/
theorem quadNormSq_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B x = ⟪x, B.toEuclideanLin x⟫_ℝ := rfl

/-- Coordinate dot-product representation of `quadNormSq`. -/
theorem quadNormSq_eq_dotProduct_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B x = star x.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := by
  rw [quadNormSq, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]

/-- Evaluating `quadNormSq` at the zero vector gives `0`. -/
@[simp, grind =]
theorem quadNormSq_zero_right {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : quadNormSq B 0 = 0 := by
  simp [quadNormSq]

/-- Evaluating `quadNormSq` for the zero matrix gives `0`. -/
@[simp, grind =]
theorem quadNormSq_zero_left {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  simp [quadNormSq]

/-- Negating the vector argument leaves `quadNormSq` unchanged. -/
@[simp, grind =]
theorem quadNormSq_neg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B (-x) = quadNormSq B x := by
  simp [quadNormSq]

/-- Negating the matrix negates `quadNormSq`. -/
@[simp, grind =]
theorem quadNormSq_neg_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (-B) x = -quadNormSq B x := by
  simp [quadNormSq]

/-- Symmetry of `quadNormSq` on vector differences. -/
theorem quadNormSq_sub_comm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B (x - y) = quadNormSq B (y - x) := by
  rw [← neg_sub y x, quadNormSq_neg]

/-- Scaling the vector argument by `c` scales `quadNormSq` by `c ^ 2`. -/
@[simp, grind =]
theorem quadNormSq_smul_right {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B (c • x) = c ^ 2 * quadNormSq B x := by
  simp only [quadNormSq, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Scaling the matrix argument by `c` scales `quadNormSq` by `c`. -/
@[simp, grind =]
theorem quadNormSq_smul_left {n : ℕ} (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (c • B) x = c * quadNormSq B x := by
  simp [quadNormSq, real_inner_smul_right]

/-- The quadratic form of the identity matrix is the squared Euclidean norm `‖x‖ ^ 2`. -/
@[simp, grind =]
theorem quadNormSq_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  simp [quadNormSq]

/-- Additivity of `quadNormSq` in the matrix argument. -/
theorem quadNormSq_add_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (A + B) x = quadNormSq A x + quadNormSq B x := by
  simp [quadNormSq, inner_add_right]

/-- Subtractivity of `quadNormSq` in the matrix argument. -/
theorem quadNormSq_sub_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (A - B) x = quadNormSq A x - quadNormSq B x := by
  simp [quadNormSq, inner_sub_right]

/-- Symmetry of the bilinear form `⟪x, B.toEuclideanLin y⟫_ℝ` for a real symmetric (`IsHermitian`)
matrix `B`. -/
theorem inner_toEuclideanLin_comm_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, B.toEuclideanLin y⟫_ℝ = ⟪y, B.toEuclideanLin x⟫_ℝ := by
  have hsymm : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  rw [← hsymm x y, real_inner_comm]

/-- Polarization of `quadNormSq B (x + y)` for a symmetric (`IsHermitian`) matrix `B`. -/
theorem quadNormSq_add_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B (x + y) = quadNormSq B x + 2 * ⟪x, B.toEuclideanLin y⟫_ℝ + quadNormSq B y := by
  simp only [quadNormSq, map_add, inner_add_left, inner_add_right,
    inner_toEuclideanLin_comm_of_isHermitian hB y x]
  ring

/-- Polarization of `quadNormSq B (x - y)` for a symmetric (`IsHermitian`) matrix `B`. -/
theorem quadNormSq_sub_of_isHermitian {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B (x - y) = quadNormSq B x - 2 * ⟪x, B.toEuclideanLin y⟫_ℝ + quadNormSq B y := by
  simp only [quadNormSq, map_sub, inner_sub_left, inner_sub_right,
    inner_toEuclideanLin_comm_of_isHermitian hB y x]
  ring

/-- Pulling `quadNormSq B` back along `A.toEuclideanLin` yields `quadNormSq (Aᵀ * B * A)`. -/
theorem quadNormSq_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq B (A.toEuclideanLin x) = quadNormSq (Aᵀ * B * A) x := by
  simpa only [quadNormSq, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.inner_toEuclideanLin_toEuclideanLin A B x

/-- Sandwiching `B` by `CFC.sqrt S` pulls `quadNormSq B` back along `(CFC.sqrt S).toEuclideanLin`.
-/
theorem quadNormSq_sqrt_mul_mul_sqrt {n : ℕ} (S B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadNormSq (CFC.sqrt S * B * CFC.sqrt S) x =
      quadNormSq B ((CFC.sqrt S).toEuclideanLin x) := by
  simpa only [quadNormSq, Matrix.toEuclideanCLM_apply] using
    (Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S B x).symm

/-- For a positive-semidefinite matrix `H`, the squared Euclidean norm of
`(CFC.sqrt H).toEuclideanLin x` equals `quadNormSq H x`. -/
theorem norm_sq_sqrt_toEuclideanLin {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(CFC.sqrt H).toEuclideanLin x‖ ^ 2 = quadNormSq H x := by
  rw [← quadNormSq_one, ← quadNormSq_sqrt_mul_mul_sqrt, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self H hH.nonneg]

/-- For a positive-semidefinite matrix `B`, `quadNormSq B x` is nonnegative. -/
theorem quadNormSq_nonneg_of_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadNormSq B x := by
  rw [quadNormSq_eq_dotProduct_mulVec]
  exact hB.dotProduct_mulVec_nonneg x.ofLp

/-- For a positive-semidefinite matrix `B`, `quadNormSq B x = 0` if and only if
`B.toEuclideanLin x = 0`. -/
theorem quadNormSq_eq_zero_iff_of_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) {x : EuclideanSpace ℝ (Fin n)} :
    quadNormSq B x = 0 ↔ B.toEuclideanLin x = 0 := by
  rw [quadNormSq_eq_dotProduct_mulVec, hB.dotProduct_mulVec_zero_iff]
  exact ⟨fun h ↦ (WithLp.ofLp_injective 2) (by simpa [Matrix.toLpLin_apply] using h),
    fun h ↦ by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h⟩

/-- For a positive-definite matrix `B` and nonzero vector `x`, `quadNormSq B x` is strictly
positive. -/
theorem quadNormSq_pos_of_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadNormSq B x := by
  rw [quadNormSq_eq_dotProduct_mulVec]
  exact hB.dotProduct_mulVec_pos fun h0 ↦ hx ((WithLp.ofLp_injective 2) h0)

/-- For a positive-definite matrix `B`, `quadNormSq B x = 0` if and only if `x = 0`. -/
theorem quadNormSq_eq_zero_iff_of_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {x : EuclideanSpace ℝ (Fin n)} :
    quadNormSq B x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact (quadNormSq_pos_of_posDef hB hx).ne' h

/-! ### 2. Hessian matrix (`hessianMatrix`) and Moore–Penrose PSD bridge -/

/-- The Hessian matrix $\nabla^2 f(x) = \mathbf{H}(x)$ of $f : \mathbb{R}^n \to \mathbb{R}$ at `x`,
defined as the matrix of `fderiv ℝ (gradient f) x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ (gradient f) x)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix f x =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ (gradient f) x) := rfl

/-- The continuous linear map induced by `hessianMatrix f x` is `fderiv ℝ (gradient f) x`. -/
@[simp, grind =]
theorem toEuclideanCLM_hessianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (hessianMatrix f x) = fderiv ℝ (gradient f) x :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ (gradient f) x)

/-- Evaluating `(hessianMatrix f x).toEuclideanLin` at `v` applies `fderiv ℝ (gradient f) x` to `v`.
-/
@[simp, grind =]
theorem toEuclideanLin_hessianMatrix_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    (hessianMatrix f x).toEuclideanLin v = fderiv ℝ (gradient f) x v := by
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_hessianMatrix]

/-- If `f` is differentiable and `gradient f` is differentiable at `x`, then `hessianMatrix f x` is
symmetric (`IsHermitian`). -/
theorem isHermitian_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f)
    (hg : DifferentiableAt ℝ (gradient f) x) :
    (hessianMatrix f x).IsHermitian := by
  have hsymm : ((fderiv ℝ (gradient f) x :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient (Filter.Eventually.of_forall fun y ↦ hf y)
      hg.hasFDerivAt
  have heq : (hessianMatrix f x).toEuclideanLin =
      (fderiv ℝ (gradient f) x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ext (toEuclideanLin_hessianMatrix_apply f x)
  exact Matrix.isSymmetric_toEuclideanLin_iff.mp (heq ▸ hsymm)

/-- If `f` is convex on `Set.univ`, differentiable, and `gradient f` is differentiable at `x`, then
`hessianMatrix f x` is positive semidefinite. -/
theorem posSemidef_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f)
    (hg : DifferentiableAt ℝ (gradient f) x) :
    (hessianMatrix f x).PosSemidef := by
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦ hf y) hg.hasFDerivAt
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_hessianMatrix hf hg) fun v ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hu : 0 ≤ ⟪fderiv ℝ (gradient f) x u, u⟫_ℝ := by simpa using hpos.2 u
  have heq : star v ⬝ᵥ (hessianMatrix f x *ᵥ v) = quadNormSq (hessianMatrix f x) u :=
    (quadNormSq_eq_dotProduct_mulVec (hessianMatrix f x) u).symm
  rw [heq, quadNormSq, toEuclideanLin_hessianMatrix_apply, real_inner_comm]
  exact hu

/-- For a real positive-semidefinite matrix `H`, the canonical Moore–Penrose pseudoinverse `H.pinv`
coincides with the functional-calculus pseudoinverse `H.covariancePseudoInverse`. -/
theorem pinv_eq_covariancePseudoInverse_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : H.pinv = H.covariancePseudoInverse := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Matrix.isMoorePenroseInverse_pinv H
  exact Matrix.eq_covariancePseudoInverse_of_penrose hH h₁ h₂ h₃ h₄

/-- The Moore–Penrose pseudoinverse of a real positive-semidefinite matrix is positive semidefinite.
-/
theorem posSemidef_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : H.pinv.PosSemidef := by
  rw [pinv_eq_covariancePseudoInverse_of_posSemidef hH]
  exact Matrix.posSemidef_covariancePseudoInverse H

/-- The Moore–Penrose pseudoinverse of a real positive-semidefinite matrix is symmetric
(`IsHermitian`). -/
theorem isHermitian_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : H.pinv.IsHermitian :=
  (posSemidef_pinv_of_posSemidef hH).isHermitian

/-- A real positive-semidefinite matrix commutes with its Moore–Penrose pseudoinverse. -/
theorem commute_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : Commute H H.pinv := by
  rw [pinv_eq_covariancePseudoInverse_of_posSemidef hH]
  exact Matrix.commute_covariancePseudoInverse H

/-- First Penrose identity `H * H.pinv * H = H` for a positive-semidefinite matrix `H`. -/
theorem mul_pinv_mul_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : H * H.pinv * H = H := by
  rw [pinv_eq_covariancePseudoInverse_of_posSemidef hH]
  exact Matrix.mul_covariancePseudoInverse_mul hH

/-- Second Penrose identity `H.pinv * H * H.pinv = H.pinv` for a positive-semidefinite matrix `H`.
-/
theorem pinv_mul_mul_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : H.pinv * H * H.pinv = H.pinv := by
  rw [pinv_eq_covariancePseudoInverse_of_posSemidef hH]
  exact Matrix.covariancePseudoInverse_mul_self_mul H

/-- Commuted Penrose absorption `H * H * H.pinv = H` for a positive-semidefinite matrix `H`. -/
theorem mul_self_mul_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : H * H * H.pinv = H := by
  rw [Matrix.mul_assoc, (commute_pinv_of_posSemidef hH).eq, ← Matrix.mul_assoc,
    Matrix.mul_pinv_mul_self]

/-- Commuted Penrose absorption `H.pinv * H.pinv * H = H.pinv` for positive-semidefinite `H`. -/
theorem pinv_mul_pinv_mul_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : H.pinv * H.pinv * H = H.pinv := by
  rw [Matrix.mul_assoc, ← (commute_pinv_of_posSemidef hH).eq, ← Matrix.mul_assoc,
    Matrix.pinv_mul_self_mul_pinv]

/-- For positive-semidefinite `H`, `(H * H.pinv).toEuclideanLin` is the orthogonal projection onto
`LinearMap.range H.toEuclideanLin`. -/
theorem toEuclideanLin_mul_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) :
    (H * H.pinv).toEuclideanLin = H.toEuclideanLin.range.starProjection := by
  rw [pinv_eq_covariancePseudoInverse_of_posSemidef hH]
  exact Matrix.toEuclideanLin_mul_covariancePseudoInverse hH

/-- For positive-semidefinite `H`, `(H.pinv * H).toEuclideanLin` is the orthogonal projection onto
`LinearMap.range H.toEuclideanLin`. -/
theorem toEuclideanLin_pinv_mul_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) :
    (H.pinv * H).toEuclideanLin = H.toEuclideanLin.range.starProjection := by
  rw [pinv_eq_covariancePseudoInverse_of_posSemidef hH]
  exact Matrix.toEuclideanLin_covariancePseudoInverse_mul hH

/-- For positive-semidefinite `H` and `w ∈ LinearMap.range H.toEuclideanLin`, `(H * H.pinv)` acts as
the identity on `w`. -/
theorem toEuclideanLin_mul_pinv_apply_of_mem_range {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ LinearMap.range H.toEuclideanLin) :
    (H * H.pinv).toEuclideanLin w = w := by
  rw [toEuclideanLin_mul_pinv_of_posSemidef hH]
  exact Submodule.starProjection_eq_self_iff.mpr hw

/-- For positive-semidefinite `H` and `w ∈ LinearMap.range H.toEuclideanLin`,
`H.toEuclideanLin (H.pinv.toEuclideanLin w) = w`. -/
theorem toEuclideanLin_apply_pinv_of_mem_range {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ LinearMap.range H.toEuclideanLin) :
    H.toEuclideanLin (H.pinv.toEuclideanLin w) = w := by
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
    toEuclideanLin_mul_pinv_apply_of_mem_range hH hw

/-- For positive-semidefinite `H` and `w ∈ LinearMap.range H.toEuclideanLin`,
`H.pinv.toEuclideanLin (H.toEuclideanLin w) = w`. -/
theorem toEuclideanLin_pinv_apply_of_mem_range {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ LinearMap.range H.toEuclideanLin) :
    H.pinv.toEuclideanLin (H.toEuclideanLin w) = w := by
  have heq : (H.pinv * H).toEuclideanLin w = w := by
    rw [toEuclideanLin_pinv_mul_of_posSemidef hH]
    exact Submodule.starProjection_eq_self_iff.mpr hw
  simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using heq

/-- For a positive-semidefinite matrix `H`, the square of `(CFC.sqrt H).pinv` equals `H.pinv`. -/
theorem pinv_sqrt_mul_pinv_sqrt_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : (CFC.sqrt H).pinv * (CFC.sqrt H).pinv = H.pinv := by
  let S := CFC.sqrt H
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hcomm : S * S.pinv = S.pinv * S := commute_pinv_of_posSemidef hS
  have hHS : H * (S.pinv * S.pinv) = S * S.pinv := by
    calc H * (S.pinv * S.pinv)
        = S * (S * S.pinv) * S.pinv := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = S * (S.pinv * S) * S.pinv := by rw [hcomm]
      _ = (S * S.pinv * S) * S.pinv := by simp only [Matrix.mul_assoc]
      _ = S * S.pinv := by rw [Matrix.mul_pinv_mul_self]
  have hSH : (S.pinv * S.pinv) * H = S.pinv * S := by
    calc (S.pinv * S.pinv) * H
        = S.pinv * (S.pinv * S) * S := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = S.pinv * (S * S.pinv) * S := by rw [← hcomm]
      _ = (S.pinv * S * S.pinv) * S := by simp only [Matrix.mul_assoc]
      _ = S.pinv * S := by rw [Matrix.pinv_mul_self_mul_pinv]
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩
  · calc H * (S.pinv * S.pinv) * H = (S * S.pinv * S) * S := by
          rw [hHS, ← hSS]; simp only [Matrix.mul_assoc]
      _ = H := by rw [Matrix.mul_pinv_mul_self, hSS]
  · calc (S.pinv * S.pinv) * H * (S.pinv * S.pinv) = (S.pinv * S * S.pinv) * S.pinv := by
          rw [hSH]; simp only [Matrix.mul_assoc]
      _ = S.pinv * S.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · exact hHS ▸ Matrix.isHermitian_mul_pinv S
  · exact hSH ▸ Matrix.isHermitian_pinv_mul S

/-- For a positive-semidefinite matrix `H`, `CFC.sqrt H.pinv = (CFC.sqrt H).pinv`. -/
theorem sqrt_pinv_eq_pinv_sqrt_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : CFC.sqrt H.pinv = (CFC.sqrt H).pinv := by
  have hS : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  exact CFC.sqrt_unique (pinv_sqrt_mul_pinv_sqrt_of_posSemidef hH)
    (posSemidef_pinv_of_posSemidef hS).nonneg

/-- For a positive-semidefinite matrix `H`, `CFC.sqrt H * CFC.sqrt H.pinv = H * H.pinv`. -/
theorem sqrt_mul_sqrt_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) : CFC.sqrt H * CFC.sqrt H.pinv = H * H.pinv := by
  let S := CFC.sqrt H
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hcomm : S * S.pinv = S.pinv * S := commute_pinv_of_posSemidef hS
  rw [sqrt_pinv_eq_pinv_sqrt_of_posSemidef hH, ← pinv_sqrt_mul_pinv_sqrt_of_posSemidef hH]
  calc S * S.pinv = (S * S.pinv * S) * S.pinv := by rw [Matrix.mul_pinv_mul_self]
    _ = S * (S.pinv * S) * S.pinv := by simp only [Matrix.mul_assoc]
    _ = S * (S * S.pinv) * S.pinv := by rw [← hcomm]
    _ = (S * S) * (S.pinv * S.pinv) := by simp only [Matrix.mul_assoc]
    _ = H * (S.pinv * S.pinv) := by rw [hSS]

/-- For positive-semidefinite `H` and `w ∈ LinearMap.range H.toEuclideanLin`,
`(CFC.sqrt H * CFC.sqrt H.pinv).toEuclideanLin w = w`. -/
theorem toEuclideanLin_sqrt_mul_sqrt_pinv_of_mem_range {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ LinearMap.range H.toEuclideanLin) :
    (CFC.sqrt H * CFC.sqrt H.pinv).toEuclideanLin w = w := by
  rw [sqrt_mul_sqrt_pinv_of_posSemidef hH]
  exact toEuclideanLin_mul_pinv_apply_of_mem_range hH hw

/-- For positive-semidefinite `H`, `H.pinv.toEuclideanLin` has the same range as
`H.toEuclideanLin`. -/
theorem range_toEuclideanLin_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) :
    LinearMap.range H.pinv.toEuclideanLin = LinearMap.range H.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    refine ⟨(H.pinv * H.pinv).toEuclideanLin v, ?_⟩
    have hmul : H * (H.pinv * H.pinv) = H.pinv := by
      rw [← Matrix.mul_assoc, (commute_pinv_of_posSemidef hH).eq, Matrix.pinv_mul_self_mul_pinv]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v) hmul
  · rintro _ ⟨v, rfl⟩
    refine ⟨(H * H).toEuclideanLin v, ?_⟩
    have hmul : H.pinv * (H * H) = H := by
      rw [← Matrix.mul_assoc, ← (commute_pinv_of_posSemidef hH).eq, Matrix.mul_pinv_mul_self]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin v) hmul

/-- For positive-semidefinite `H`, `(CFC.sqrt H.pinv).toEuclideanLin` has the same range as
`H.toEuclideanLin`. -/
theorem range_toEuclideanLin_sqrt_pinv_of_posSemidef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) :
    LinearMap.range (CFC.sqrt H.pinv).toEuclideanLin = LinearMap.range H.toEuclideanLin := by
  rw [(posSemidef_pinv_of_posSemidef hH).range_toEuclideanLin_sqrt,
    range_toEuclideanLin_pinv_of_posSemidef hH]

/-! ### 3. Optimal value, Newton updates, regularized matrices, and sublevel sets -/

/-- Optimal objective value $f^* = \inf_{x \in \mathbb{R}^n} f(x)$ of an unconstrained minimization
problem on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def optVal {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Definitional unfolding of `optVal`. -/
theorem optVal_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : optVal f = sInf (Set.range f) := rfl

/-- Any global minimizer `xStar` of `f` witnesses that `Set.range f` is bounded from below. -/
theorem bddBelow_range_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f Set.univ xStar) :
    BddBelow (Set.range f) :=
  ⟨f xStar, by rintro _ ⟨x, rfl⟩; exact hxStar (Set.mem_univ x)⟩

/-- If `xStar` minimizes `f` on `Set.univ`, then `optVal f = f xStar`. -/
theorem optVal_eq_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f Set.univ xStar) :
    optVal f = f xStar :=
  le_antisymm (csInf_le (bddBelow_range_of_isMinOn hxStar) ⟨xStar, rfl⟩)
    (le_csInf ⟨f xStar, xStar, rfl⟩ (by rintro _ ⟨x, rfl⟩; exact hxStar (Set.mem_univ x)))

/-- If `Set.range f` is bounded from below, `optVal f ≤ f x` for all `x`. -/
theorem optVal_le_of_bddBelow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : BddBelow (Set.range f)) (x : EuclideanSpace ℝ (Fin n)) :
    optVal f ≤ f x :=
  csInf_le hbdd ⟨x, rfl⟩

/-- If `f` admits a global minimizer on `Set.univ`, `optVal f ≤ f x` for all `x`. -/
theorem optVal_le_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f Set.univ xStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    optVal f ≤ f x :=
  optVal_le_of_bddBelow (bddBelow_range_of_isMinOn hxStar) x

/-- First-order optimality: at a global minimizer `xStar` where `f` is differentiable,
`gradient f xStar = 0`. -/
theorem gradient_eq_zero_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f Set.univ xStar)
    (hdf : DifferentiableAt ℝ f xStar) :
    gradient f xStar = 0 := by
  rw [TauCeti.gradient_eq_zero_iff]
  exact (hxStar.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hdf.hasFDerivAt

/-- Undamped Newton update $x - (\nabla^2 f(x))^\dagger \nabla f(x)$. -/
noncomputable def newtonStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (hessianMatrix f x).pinv.toEuclideanLin (gradient f x)

/-- Definitional unfolding of `newtonStep`. -/
theorem newtonStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep f x = x - (hessianMatrix f x).pinv.toEuclideanLin (gradient f x) := rfl

/-- Damped Newton update $x - t (\nabla^2 f(x))^\dagger \nabla f(x)$ with step size `t : ℝ`. -/
noncomputable def dampedNewtonStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - t • (hessianMatrix f x).pinv.toEuclideanLin (gradient f x)

/-- Definitional unfolding of `dampedNewtonStep`. -/
theorem dampedNewtonStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dampedNewtonStep f t x = x - t • (hessianMatrix f x).pinv.toEuclideanLin (gradient f x) := rfl

/-- At unit step size `t = 1`, `dampedNewtonStep` coincides with `newtonStep`. -/
@[simp, grind =]
theorem dampedNewtonStep_one {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dampedNewtonStep f 1 x = newtonStep f x := by
  simp [dampedNewtonStep, newtonStep]

/-- At zero step size `t = 0`, `dampedNewtonStep` leaves `x` fixed. -/
@[simp, grind =]
theorem dampedNewtonStep_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    dampedNewtonStep f 0 x = x := by
  simp [dampedNewtonStep]

/-- The Newton decrement $\bigl(\nabla f(x)^\top (\nabla^2 f(x))^\dagger \nabla f(x)\bigr)^{1/2}$.
-/
noncomputable def newtonDecrement {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (quadNormSq (hessianMatrix f x).pinv (gradient f x))

/-- Definitional unfolding of `newtonDecrement`. -/
theorem newtonDecrement_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    newtonDecrement f x = Real.sqrt (quadNormSq (hessianMatrix f x).pinv (gradient f x)) := rfl

/-- The Newton decrement is always nonnegative. -/
theorem newtonDecrement_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ newtonDecrement f x :=
  Real.sqrt_nonneg _

/-- When `hessianMatrix f x` is positive semidefinite, the squared Newton decrement recovers
`quadNormSq (hessianMatrix f x).pinv (gradient f x)`. -/
theorem sq_newtonDecrement_of_posSemidef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f x).PosSemidef) :
    newtonDecrement f x ^ 2 = quadNormSq (hessianMatrix f x).pinv (gradient f x) :=
  Real.sq_sqrt
    (quadNormSq_nonneg_of_posSemidef (posSemidef_pinv_of_posSemidef hH) (gradient f x))

/-- Regularized inverse Hessian matrix $\mathbf{K}(x) = (\rho^{-1} G + \mathbf{H}(x))^{-1}$. -/
noncomputable def regInvMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (ρ⁻¹ • G + hessianMatrix f x)⁻¹

/-- Definitional unfolding of `regInvMatrix`. -/
theorem regInvMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    regInvMatrix f G ρ x = (ρ⁻¹ • G + hessianMatrix f x)⁻¹ := rfl

/-- Dual curvature matrix
$\mathbf{L}(x) = \mathbf{H}(x)^{1/2} (\rho^{-1} I + \mathbf{H}(x)^{1/2} G^{-1}
\mathbf{H}(x)^{1/2})^{-1} \mathbf{H}(x)^{1/2}$. -/
noncomputable def dualCurvMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt (hessianMatrix f x) *
    (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
      CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x))⁻¹ *
    CFC.sqrt (hessianMatrix f x)

/-- Definitional unfolding of `dualCurvMatrix`. -/
theorem dualCurvMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    dualCurvMatrix f G ρ x =
      CFC.sqrt (hessianMatrix f x) *
        (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
          CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x))⁻¹ *
        CFC.sqrt (hessianMatrix f x) := rfl

/-- For `G.PosDef`, `0 < ρ`, and `(hessianMatrix f x).PosSemidef`, the regularized Hessian
`ρ⁻¹ • G + hessianMatrix f x` is positive definite. -/
theorem posDef_inv_smul_add_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) (hH : (hessianMatrix f x).PosSemidef) :
    (ρ⁻¹ • G + hessianMatrix f x).PosDef :=
  (hG.smul (inv_pos.mpr hρ)).add_posSemidef hH

/-- For `G.PosDef`, `0 < ρ`, and `(hessianMatrix f x).PosSemidef`, `ρ⁻¹ • G + hessianMatrix f x` is
invertible (`IsUnit`). -/
theorem isUnit_inv_smul_add_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) (hH : (hessianMatrix f x).PosSemidef) :
    IsUnit (ρ⁻¹ • G + hessianMatrix f x) :=
  (posDef_inv_smul_add_hessianMatrix hG hρ hH).isUnit

/-- For `G.PosDef`, `0 < ρ`, and `(hessianMatrix f x).PosSemidef`, `regInvMatrix f G ρ x` is
positive definite. -/
theorem posDef_regInvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) (hH : (hessianMatrix f x).PosSemidef) :
    (regInvMatrix f G ρ x).PosDef :=
  (posDef_inv_smul_add_hessianMatrix hG hρ hH).inv

/-- For `G.PosDef`, `0 < ρ`, and `(hessianMatrix f x).PosSemidef`, `regInvMatrix f G ρ x` is
positive semidefinite. -/
theorem posSemidef_regInvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) (hH : (hessianMatrix f x).PosSemidef) :
    (regInvMatrix f G ρ x).PosSemidef :=
  (posDef_regInvMatrix hG hρ hH).posSemidef

/-- For `G.PosDef`, `0 < ρ`, and `(hessianMatrix f x).PosSemidef`, `regInvMatrix f G ρ x` is
symmetric (`IsHermitian`). -/
theorem isHermitian_regInvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) (hH : (hessianMatrix f x).PosSemidef) :
    (regInvMatrix f G ρ x).IsHermitian :=
  (posDef_regInvMatrix hG hρ hH).isHermitian

/-- For `G.PosDef`, `0 < ρ`, and `(hessianMatrix f x).PosSemidef`, `regInvMatrix f G ρ x` is
invertible (`IsUnit`). -/
theorem isUnit_regInvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) (hH : (hessianMatrix f x).PosSemidef) :
    IsUnit (regInvMatrix f G ρ x) :=
  (posDef_regInvMatrix hG hρ hH).isUnit

/-- For `G.PosDef` and `0 < ρ`, the inner capacitance matrix
`ρ⁻¹ • 1 + CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)` is positive definite.
-/
theorem posDef_inv_smul_one_add_sqrt_hessian_mul_inv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) :
    (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) +
      CFC.sqrt (hessianMatrix f x) * G⁻¹ * CFC.sqrt (hessianMatrix f x)).PosDef := by
  let S := CFC.sqrt (hessianMatrix f x)
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hpsd : (S * G⁻¹ * S).PosSemidef := by
    have heq : S * G⁻¹ * S = S * G⁻¹ * Sᴴ := by rw [hS]
    rw [heq]
    exact hG.inv.posSemidef.mul_mul_conjTranspose_same S
  exact (Matrix.PosDef.one.smul (inv_pos.mpr hρ)).add_posSemidef hpsd

/-- For `G.PosDef` and `0 < ρ`, `dualCurvMatrix f G ρ x` is positive semidefinite. -/
theorem posSemidef_dualCurvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) :
    (dualCurvMatrix f G ρ x).PosSemidef := by
  let S := CFC.sqrt (hessianMatrix f x)
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hinner := (posDef_inv_smul_one_add_sqrt_hessian_mul_inv (f := f) (x := x) hG hρ).inv
  have heq : dualCurvMatrix f G ρ x = S * (ρ⁻¹ • 1 + S * G⁻¹ * S)⁻¹ * Sᴴ := by
    rw [hS, dualCurvMatrix]
  rw [heq]
  exact hinner.posSemidef.mul_mul_conjTranspose_same S

/-- For `G.PosDef` and `0 < ρ`, `dualCurvMatrix f G ρ x` is symmetric (`IsHermitian`). -/
theorem isHermitian_dualCurvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hρ : 0 < ρ) :
    (dualCurvMatrix f G ρ x).IsHermitian :=
  (posSemidef_dualCurvMatrix hG hρ).isHermitian

/-- Joint sublevel pair set
$\{(x, y) \in \mathbb{R}^n \times \mathbb{R}^n : f(x) + \frac{L}{2\rho} \|x - y\|_G^2 \le
f(x_0) + \frac{L}{2\rho} \|x_0 - y_0\|_G^2\}$. -/
noncomputable def levelPairSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | f p.1 + (L / (2 * ρ)) * quadNormSq G (p.1 - p.2) ≤
    f x₀ + (L / (2 * ρ)) * quadNormSq G (x₀ - y₀)}

/-- Definitional unfolding of `levelPairSet`. -/
theorem levelPairSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    levelPairSet f G L ρ x₀ y₀ =
      {p | f p.1 + (L / (2 * ρ)) * quadNormSq G (p.1 - p.2) ≤
        f x₀ + (L / (2 * ρ)) * quadNormSq G (x₀ - y₀)} := rfl

/-- Membership characterization for `levelPairSet`. -/
@[simp, grind =]
theorem mem_levelPairSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ levelPairSet f G L ρ x₀ y₀ ↔
      f p.1 + (L / (2 * ρ)) * quadNormSq G (p.1 - p.2) ≤
        f x₀ + (L / (2 * ρ)) * quadNormSq G (x₀ - y₀) := Iff.rfl

/-- Projected sublevel set $\mathcal{Q}_\rho = \{x \in \mathbb{R}^n : \exists y,\;
(x, y) \in \mathrm{levelPairSet}\}$. -/
noncomputable def levelSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ y, (x, y) ∈ levelPairSet f G L ρ x₀ y₀}

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    levelSet f G L ρ x₀ y₀ = {x | ∃ y, (x, y) ∈ levelPairSet f G L ρ x₀ y₀} := rfl

/-- If `(x, y)` belongs to `levelPairSet f G L ρ x₀ y₀`, then `x` belongs to
`levelSet f G L ρ x₀ y₀`. -/
theorem fst_mem_levelSet_of_mem_levelPairSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ x y : EuclideanSpace ℝ (Fin n)}
    (h : (x, y) ∈ levelPairSet f G L ρ x₀ y₀) :
    x ∈ levelSet f G L ρ x₀ y₀ :=
  ⟨y, h⟩

/-- For `G.PosDef`, `0 ≤ L`, and `0 < ρ`, `x ∈ levelSet f G L ρ x₀ y₀` if and only if
`f x ≤ f x₀ + (L / (2 * ρ)) * quadNormSq G (x₀ - y₀)`. -/
@[simp]
theorem mem_levelSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ x : EuclideanSpace ℝ (Fin n)}
    (hG : G.PosDef) (hL : 0 ≤ L) (hρ : 0 < ρ) :
    x ∈ levelSet f G L ρ x₀ y₀ ↔
      f x ≤ f x₀ + (L / (2 * ρ)) * quadNormSq G (x₀ - y₀) := by
  refine ⟨?_, fun hx ↦ ⟨x, by simpa [levelPairSet] using hx⟩⟩
  rintro ⟨y, hy⟩
  rw [mem_levelPairSet_iff] at hy
  have hnonneg : 0 ≤ (L / (2 * ρ)) * quadNormSq G (x - y) :=
    mul_nonneg (div_nonneg hL (by positivity))
      (quadNormSq_nonneg_of_posSemidef hG.posSemidef (x - y))
  linarith

/-- The initial iterate `x₀` always belongs to `levelSet f G L ρ x₀ y₀`. -/
theorem self_mem_levelSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (L ρ : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ levelSet f G L ρ x₀ y₀ :=
  ⟨y₀, by rw [mem_levelPairSet_iff]⟩

/-- Any global minimizer `xStar` of `f` on `Set.univ` belongs to `levelSet f G L ρ x₀ y₀`. -/
theorem min_mem_levelSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {L ρ : ℝ} {x₀ y₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsMinOn f Set.univ xStar) :
    xStar ∈ levelSet f G L ρ x₀ y₀ := by
  refine ⟨xStar - (x₀ - y₀), ?_⟩
  rw [mem_levelPairSet_iff]
  dsimp only
  rw [sub_sub_cancel]
  have hle : f xStar ≤ f x₀ := hxStar (Set.mem_univ x₀)
  linarith

/-! ### 4. Relative smoothness/convexity, gradient range, and ANM step regularity -/

/-- Relative $L$-smoothness and $\mu$-convexity of `f` on a set `s`: `0 < μ ≤ L` and for all
`x, y ∈ s`, the second-order Taylor approximations with Hessian `hessianMatrix f y` bound `f x`
above with constant `L` and below with constant `μ`. -/
def IsRelSmoothConvexOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (μ L : ℝ) : Prop :=
  0 < μ ∧ μ ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s,
    f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * quadNormSq (hessianMatrix f y) (x - y) ∧
    f y + ⟪gradient f y, x - y⟫_ℝ + (μ / 2) * quadNormSq (hessianMatrix f y) (x - y) ≤ f x

/-- Definitional unfolding of `IsRelSmoothConvexOn`. -/
theorem isRelSmoothConvexOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (μ L : ℝ) :
    IsRelSmoothConvexOn f s μ L ↔
      0 < μ ∧ μ ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s,
        f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * quadNormSq (hessianMatrix f y) (x - y) ∧
        f y + ⟪gradient f y, x - y⟫_ℝ + (μ / 2) * quadNormSq (hessianMatrix f y) (x - y) ≤ f x :=
  Iff.rfl

/-- Logical characterization of `IsRelSmoothConvexOn`. -/
@[simp, grind =]
theorem isRelSmoothConvexOn_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ} :
    IsRelSmoothConvexOn f s μ L ↔
      0 < μ ∧ μ ≤ L ∧ ∀ x ∈ s, ∀ y ∈ s,
        f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * quadNormSq (hessianMatrix f y) (x - y) ∧
        f y + ⟪gradient f y, x - y⟫_ℝ + (μ / 2) * quadNormSq (hessianMatrix f y) (x - y) ≤ f x :=
  Iff.rfl

/-- Extracts `0 < μ` from `IsRelSmoothConvexOn f s μ L`. -/
theorem IsRelSmoothConvexOn.mu_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ} (h : IsRelSmoothConvexOn f s μ L) :
    0 < μ := h.1

/-- Extracts `μ ≤ L` from `IsRelSmoothConvexOn f s μ L`. -/
theorem IsRelSmoothConvexOn.mu_le_L {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ} (h : IsRelSmoothConvexOn f s μ L) :
    μ ≤ L := h.2.1

/-- Deduces `0 < L` from `IsRelSmoothConvexOn f s μ L`. -/
theorem IsRelSmoothConvexOn.L_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ} (h : IsRelSmoothConvexOn f s μ L) :
    0 < L := h.1.trans_le h.2.1

/-- Relative $L$-smoothness upper bound for `x, y ∈ s`. -/
theorem IsRelSmoothConvexOn.upper_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ} (h : IsRelSmoothConvexOn f s μ L)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hy : y ∈ s) :
    f x ≤ f y + ⟪gradient f y, x - y⟫_ℝ + (L / 2) * quadNormSq (hessianMatrix f y) (x - y) :=
  (h.2.2 x hx y hy).1

/-- Relative $\mu$-convexity lower bound for `x, y ∈ s`. -/
theorem IsRelSmoothConvexOn.lower_bound {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ} (h : IsRelSmoothConvexOn f s μ L)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) (hy : y ∈ s) :
    f y + ⟪gradient f y, x - y⟫_ℝ + (μ / 2) * quadNormSq (hessianMatrix f y) (x - y) ≤ f x :=
  (h.2.2 x hx y hy).2

/-- Monotonicity of `IsRelSmoothConvexOn` under subset inclusion. -/
theorem IsRelSmoothConvexOn.mono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s₁ s₂ : Set (EuclideanSpace ℝ (Fin n))} {μ L : ℝ}
    (hs : s₁ ⊆ s₂) (h : IsRelSmoothConvexOn f s₂ μ L) :
    IsRelSmoothConvexOn f s₁ μ L :=
  ⟨h.1, h.2.1, fun x hx y hy ↦ h.2.2 x (hs hx) y (hs hy)⟩

/-- Gradient range inclusion condition: for every `x`, `gradient f x` lies in the range of
`(hessianMatrix f x).toEuclideanLin`. -/
def IsGradInHessianRange {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x, gradient f x ∈ LinearMap.range (hessianMatrix f x).toEuclideanLin

/-- Definitional unfolding of `IsGradInHessianRange`. -/
theorem isGradInHessianRange_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGradInHessianRange f ↔
      ∀ x, gradient f x ∈ LinearMap.range (hessianMatrix f x).toEuclideanLin := Iff.rfl

/-- Logical characterization of `IsGradInHessianRange`. -/
@[simp, grind =]
theorem isGradInHessianRange_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGradInHessianRange f ↔
      ∀ x, gradient f x ∈ LinearMap.range (hessianMatrix f x).toEuclideanLin := Iff.rfl

/-- If `hessianMatrix f x` is positive definite at every `x`, then `IsGradInHessianRange f` holds.
-/
theorem isGradInHessianRange_of_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ∀ x, (hessianMatrix f x).PosDef) :
    IsGradInHessianRange f := by
  intro x
  have hdet : (hessianMatrix f x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hH x).isUnit)
  refine ⟨(hessianMatrix f x)⁻¹.toEuclideanLin (gradient f x), ?_⟩
  simpa only [Matrix.toEuclideanCLM_apply] using
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet (gradient f x)

/-- Step regularity condition for an Augmented Newton iterate sequence `x : ℕ → ℝ^n`: for all
`k ≥ 1`, either `hessianMatrix f (x k)` is positive definite or `G (x_k - x_{k-1})` lies in the
range of `(hessianMatrix f (x k)).toEuclideanLin`. -/
def IsAnmStepRegular {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k, 1 ≤ k → (hessianMatrix f (x k)).PosDef ∨
    G.toEuclideanLin (x k - x (k - 1)) ∈ LinearMap.range (hessianMatrix f (x k)).toEuclideanLin

/-- Definitional unfolding of `IsAnmStepRegular`. -/
theorem isAnmStepRegular_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsAnmStepRegular f G x ↔
      ∀ k, 1 ≤ k → (hessianMatrix f (x k)).PosDef ∨
        G.toEuclideanLin (x k - x (k - 1)) ∈
          LinearMap.range (hessianMatrix f (x k)).toEuclideanLin := Iff.rfl

/-- Logical characterization of `IsAnmStepRegular`. -/
@[simp, grind =]
theorem isAnmStepRegular_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsAnmStepRegular f G x ↔
      ∀ k, 1 ≤ k → (hessianMatrix f (x k)).PosDef ∨
        G.toEuclideanLin (x k - x (k - 1)) ∈
          LinearMap.range (hessianMatrix f (x k)).toEuclideanLin := Iff.rfl

/-- If `hessianMatrix f z` is positive definite everywhere, then `IsAnmStepRegular f G x` holds for
every sequence `x`. -/
theorem isAnmStepRegular_of_posDef {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hH : ∀ z, (hessianMatrix f z).PosDef) :
    IsAnmStepRegular f G x :=
  fun k _ ↦ Or.inl (hH (x k))

/-! ### 5. Exact quadratic model minimization and suboptimality bound -/

/-- Completing-the-square identity for `⟪w, x - y⟫_ℝ + (κ / 2) * quadNormSq H (x - y)` when `0 < κ`,
`H` is positive semidefinite, and `w ∈ LinearMap.range H.toEuclideanLin`. -/
theorem inner_add_half_quadNormSq_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    {y w : EuclideanSpace ℝ (Fin n)} {κ : ℝ} (hκ : 0 < κ) (hH : H.PosSemidef)
    (hw : w ∈ LinearMap.range H.toEuclideanLin) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪w, x - y⟫_ℝ + (κ / 2) * quadNormSq H (x - y) =
      (κ / 2) * quadNormSq H (x - y + κ⁻¹ • H.pinv.toEuclideanLin w) -
        (1 / (2 * κ)) * quadNormSq H.pinv w := by
  let r := x - y + κ⁻¹ • H.pinv.toEuclideanLin w
  change ⟪w, x - y⟫_ℝ + (κ / 2) * quadNormSq H (x - y) =
    (κ / 2) * quadNormSq H r - (1 / (2 * κ)) * quadNormSq H.pinv w
  have hx_sub : x - y = r - κ⁻¹ • H.pinv.toEuclideanLin w := by simp [r]
  have hHHw : H.toEuclideanLin (H.pinv.toEuclideanLin w) = w :=
    toEuclideanLin_apply_pinv_of_mem_range hH hw
  have hquad_pinv : quadNormSq H (H.pinv.toEuclideanLin w) = quadNormSq H.pinv w := by
    rw [quadNormSq, hHHw, real_inner_comm, ← quadNormSq]
  have hpol := quadNormSq_sub_of_isHermitian hH.isHermitian r (κ⁻¹ • H.pinv.toEuclideanLin w)
  simp only [map_smul, hHHw, real_inner_smul_right, quadNormSq_smul_right, hquad_pinv] at hpol
  have hin : ⟪w, r - κ⁻¹ • H.pinv.toEuclideanLin w⟫_ℝ = ⟪w, r⟫_ℝ - κ⁻¹ * quadNormSq H.pinv w := by
    rw [inner_sub_right, real_inner_smul_right, quadNormSq]
  rw [hx_sub, hin, hpol, real_inner_comm r w]
  have hκ0 : κ ≠ 0 := hκ.ne'
  field_simp [hκ0]
  ring

/-- For `0 < κ`, positive-semidefinite `H`, and `w ∈ LinearMap.range H.toEuclideanLin`, the minimum
value of `x ↦ ⟪w, x - y⟫_ℝ + (κ / 2) * quadNormSq H (x - y)` over `EuclideanSpace ℝ (Fin n)` is
`-(1 / (2 * κ)) * quadNormSq H.pinv w`, attained at `y - κ⁻¹ • H.pinv.toEuclideanLin w`. -/
theorem isLeast_inner_add_half_quadNormSq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {κ : ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hκ : 0 < κ) (hH : H.PosSemidef) (hw : w ∈ LinearMap.range H.toEuclideanLin) :
    IsLeast
      (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪w, x - y⟫_ℝ + (κ / 2) * quadNormSq H (x - y))
      (-(1 / (2 * κ)) * quadNormSq H.pinv w) := by
  refine ⟨⟨y - κ⁻¹ • H.pinv.toEuclideanLin w, ?_⟩, ?_⟩
  · dsimp only
    rw [inner_add_half_quadNormSq_eq hκ hH hw]
    simp
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [inner_add_half_quadNormSq_eq hκ hH hw]
    have hnn : 0 ≤ (κ / 2) * quadNormSq H (x - y + κ⁻¹ • H.pinv.toEuclideanLin w) :=
      mul_nonneg (by positivity) (quadNormSq_nonneg_of_posSemidef hH _)
    linarith

/-- Infimum formulation of the exact minimization of `⟪w, x - y⟫_ℝ + (κ / 2) * quadNormSq H (x - y)`
over `EuclideanSpace ℝ (Fin n)`. -/
theorem iInf_inner_add_half_quadNormSq_eq {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {κ : ℝ}
    {H : Matrix (Fin n) (Fin n) ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hκ : 0 < κ) (hH : H.PosSemidef) (hw : w ∈ LinearMap.range H.toEuclideanLin) :
    (⨅ x : EuclideanSpace ℝ (Fin n), (⟪w, x - y⟫_ℝ + (κ / 2) * quadNormSq H (x - y))) =
      -(1 / (2 * κ)) * quadNormSq H.pinv w :=
  (isLeast_inner_add_half_quadNormSq y hκ hH hw).csInf_eq

/-- Under convexity, twice differentiability, minimizer existence, relative smoothness/convexity on
`levelSet f G L ρ x₀ y₀`, gradient range inclusion, and `x_k ∈ levelSet f G L ρ x₀ y₀`, the
suboptimality gap satisfies
`f x_k - optVal f ≤ (1 / (2 * μ)) * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k)`. -/
theorem sub_optVal_le_half_inv_quadNormSq_pinv_of_mem_levelSet {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ}
    {x₀ y₀ x_k : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ y₀) μ L)
    (hrange : IsGradInHessianRange f) (hx : x_k ∈ levelSet f G L ρ x₀ y₀) :
    f x_k - optVal f ≤
      (1 / (2 * μ)) * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) := by
  obtain ⟨xStar, hxMin⟩ := hxStar
  have hxStar_mem : xStar ∈ levelSet f G L ρ x₀ y₀ := min_mem_levelSet hxMin
  have hlow := hrel.lower_bound hxStar_mem hx
  have hH : (hessianMatrix f x_k).PosSemidef := posSemidef_hessianMatrix hconv hdf (hdg x_k)
  have hleast := isLeast_inner_add_half_quadNormSq x_k hrel.mu_pos hH (hrange x_k)
  have hge : -(1 / (2 * μ)) * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) ≤
      ⟪gradient f x_k, xStar - x_k⟫_ℝ + (μ / 2) * quadNormSq (hessianMatrix f x_k) (xStar - x_k) :=
    hleast.2 ⟨xStar, rfl⟩
  rw [optVal_eq_of_isMinOn hxMin]
  linarith

/-- Under the standing convexity, twice-differentiability, minimizer-existence, `G.PosDef`, and
`0 < ρ` assumptions, together with `IsRelSmoothConvexOn f (levelSet f G L ρ x₀ y₀) μ L`,
`IsGradInHessianRange f`, and `x_k ∈ levelSet f G L ρ x₀ y₀`, the suboptimality gap satisfies
`f x_k - optVal f ≤ (1 / (2 * μ)) * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k)`. -/
theorem sub_optVal_le_half_inv_quadNormSq_pinv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {μ L ρ : ℝ} {x₀ y₀ x_k : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f)
    (hdg : Differentiable ℝ (gradient f)) (hxStar : ∃ xStar, IsMinOn f Set.univ xStar)
    (hG : G.PosDef) (hρ : 0 < ρ)
    (hrel : IsRelSmoothConvexOn f (levelSet f G L ρ x₀ y₀) μ L)
    (hrange : IsGradInHessianRange f) (hx : x_k ∈ levelSet f G L ρ x₀ y₀) :
    f x_k - optVal f ≤
      (1 / (2 * μ)) * quadNormSq (hessianMatrix f x_k).pinv (gradient f x_k) := by
  have hx_le : f x_k ≤ f x₀ + (L / (2 * ρ)) * quadNormSq G (x₀ - y₀) :=
    (mem_levelSet_iff hG hrel.L_pos.le hρ).mp hx
  exact sub_optVal_le_half_inv_quadNormSq_pinv_of_mem_levelSet hconv hdf hdg hxStar hrel hrange
    ((mem_levelSet_iff hG hrel.L_pos.le hρ).mpr hx_le)

/-! ### 6. Non-degenerate polynomial counterexample outside `levelSet` -/

private noncomputable def quarticObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 12 : ℝ) * (x 0) ^ 4 + (1 / 2 : ℝ) * (x 0) ^ 2

private lemma hasGradientAt_coord_zero (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    ext v
    simp [PiLp.inner_apply, EuclideanSpace.single]
  rw [hlin]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

private lemma hasGradientAt_quarticObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt quarticObj
      (((1 / 3 : ℝ) * (x 0) ^ 3 + x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x := by
  have h1d : HasDerivAt (fun t : ℝ ↦ (1 / 12 : ℝ) * t ^ 4 + (1 / 2 : ℝ) * t ^ 2)
      ((1 / 3 : ℝ) * (x 0) ^ 3 + x 0) (x 0) := by
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * (x 0) ^ 3) (x 0) := by
      simpa using hasDerivAt_pow 4 (x 0)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (x 0) ^ 1) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    refine ((h4.const_mul (1 / 12 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))).congr_deriv ?_
    ring
  exact HasDerivAt.comp_hasGradientAt (g := fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
    h1d (hasGradientAt_coord_zero x)

private lemma gradient_quarticObj (x : EuclideanSpace ℝ (Fin 1)) :
    gradient quarticObj x =
      ((1 / 3 : ℝ) * (x 0) ^ 3 + x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  (hasGradientAt_quarticObj x).gradient

private lemma hasFDerivAt_gradient_quarticObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (gradient quarticObj)
      (((x 0) ^ 2 + 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
  have h1d : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * t ^ 3 + t) ((x 0) ^ 2 + 1) (x 0) := by
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (x 0) ^ 2) (x 0) := by
      simpa using hasDerivAt_pow 3 (x 0)
    refine ((h3.const_mul (1 / 3 : ℝ)).add (hasDerivAt_id (x 0))).congr_deriv ?_
    ring
  have hcomp : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ((1 / 3 : ℝ) * (z 0) ^ 3 + z 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (((x 0) ^ 2 + 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    have hsc := (h1d.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    refine hsc.congr_fderiv ?_
    ext v i
    fin_cases i
    simp [EuclideanSpace.single, mul_comm]
  exact hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ gradient_quarticObj z)

private lemma hessianMatrix_quarticObj (x : EuclideanSpace ℝ (Fin 1)) :
    hessianMatrix quarticObj x = ((x 0) ^ 2 + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hessianMatrix, (hasFDerivAt_gradient_quarticObj x).fderiv, map_smul]
  change ((x 0) ^ 2 + 1) • (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).symm 1 = _
  rw [map_one]

/-- Concrete non-degenerate `Fin 1` polynomial witness showing that the suboptimality bound
`f x - optVal f ≤ (1 / (2 * μ)) * quadNormSq (hessianMatrix f x).pinv (gradient f x)` can fail for
`x ∉ levelSet f G L ρ x₀ y₀`, even when `f` is convex, smooth, bounded below with a unique global
minimizer `xStar`, `G` is positive definite, `0 < ρ`, `x₀ ≠ xStar`, the Hessian is everywhere
positive definite (`IsGradInHessianRange f`), and `IsRelSmoothConvexOn f (levelSet f G L ρ x₀ y₀)
μ L` holds. -/
theorem exists_not_sub_optVal_le_outside_levelSet :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (G : Matrix (Fin 1) (Fin 1) ℝ) (μ L ρ : ℝ)
      (x₀ y₀ xStar x : EuclideanSpace ℝ (Fin 1)),
      ConvexOn ℝ Set.univ f ∧
      Differentiable ℝ f ∧
      Differentiable ℝ (gradient f) ∧
      BddBelow (Set.range f) ∧
      IsMinOn f Set.univ xStar ∧
      x₀ ≠ xStar ∧
      G.PosDef ∧
      0 < ρ ∧
      (∀ z, (hessianMatrix f z).PosDef) ∧
      IsRelSmoothConvexOn f (levelSet f G L ρ x₀ y₀) μ L ∧
      IsGradInHessianRange f ∧
      x ∉ levelSet f G L ρ x₀ y₀ ∧
      ¬ (f x - optVal f ≤
          (1 / (2 * μ)) * quadNormSq (hessianMatrix f x).pinv (gradient f x)) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
  let xOut : EuclideanSpace ℝ (Fin 1) := (6 : ℝ) • e₀
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have hx₀_0 : x₀ 0 = 1 / 2 := by simp [x₀, he₀_0]
  have hxOut_0 : xOut 0 = 6 := by simp [xOut, he₀_0]
  have hdf : Differentiable ℝ quarticObj := fun z ↦
    (hasGradientAt_quarticObj z).differentiableAt
  have hdg : Differentiable ℝ (gradient quarticObj) := fun z ↦
    (hasFDerivAt_gradient_quarticObj z).differentiableAt
  have hHpos : ∀ z, (hessianMatrix quarticObj z).PosDef := fun z ↦ by
    rw [hessianMatrix_quarticObj]
    exact Matrix.PosDef.one.smul (by positivity)
  have hconv : ConvexOn ℝ Set.univ quarticObj := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
      (fun z _ ↦ hdf z) (fun z _ ↦ hasFDerivAt_gradient_quarticObj z) (fun z _ v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  have hmin : IsMinOn quarticObj Set.univ 0 := fun z _ ↦ by
    simp only [quarticObj, PiLp.zero_apply]
    norm_num
    positivity
  have hG : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hrel : IsRelSmoothConvexOn quarticObj
      (levelSet quarticObj 1 2 1 x₀ x₀) (4 / 5) 2 := by
    refine ⟨by norm_num, by norm_num, fun u hu v hv ↦ ?_⟩
    rw [mem_levelSet_iff hG (by norm_num) (by norm_num)] at hu hv
    simp only [sub_self, quadNormSq_zero_right, mul_zero, add_zero, quarticObj, hx₀_0] at hu hv
    have hu2 : (u 0) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg ((u 0) ^ 2)]
    have hv2 : (v 0) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg ((v 0) ^ 2)]
    have hgrad_inner : ⟪gradient quarticObj v, u - v⟫_ℝ =
        ((1 / 3 : ℝ) * (v 0) ^ 3 + v 0) * (u 0 - v 0) := by
      rw [gradient_quarticObj, real_inner_smul_left]
      simp [PiLp.inner_apply, EuclideanSpace.single]
    have hquad_hess : quadNormSq (hessianMatrix quarticObj v) (u - v) =
        ((v 0) ^ 2 + 1) * (u 0 - v 0) ^ 2 := by
      rw [hessianMatrix_quarticObj, quadNormSq_smul_left, quadNormSq_one]
      have hnorm : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [sq]
      rw [hnorm]
    rw [hgrad_inner, hquad_hess]
    simp only [quarticObj]
    have hbreg :
        ((1 / 12 : ℝ) * (u 0) ^ 4 + (1 / 2 : ℝ) * (u 0) ^ 2) -
          ((1 / 12 : ℝ) * (v 0) ^ 4 + (1 / 2 : ℝ) * (v 0) ^ 2) -
          ((1 / 3 : ℝ) * (v 0) ^ 3 + v 0) * (u 0 - v 0) =
        (1 / 2 : ℝ) * (u 0 - v 0) ^ 2 * (1 + ((u 0 + v 0) ^ 2 + 2 * (v 0) ^ 2) / 6) := by
      ring
    have hsum_sq : (u 0 + v 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u 0 - v 0)]
    constructor
    · nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (v 0)]
    · nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 0 + v 0), sq_nonneg (v 0)]
  have hxOut_notMem : xOut ∉ levelSet quarticObj 1 2 1 x₀ x₀ := by
    rw [mem_levelSet_iff hG (by norm_num) (by norm_num)]
    simp only [sub_self, quadNormSq_zero_right, mul_zero, add_zero, quarticObj, hx₀_0, hxOut_0]
    norm_num
  have hfail : ¬ (quarticObj xOut - optVal quarticObj ≤
      (1 / (2 * (4 / 5 : ℝ))) *
        quadNormSq (hessianMatrix quarticObj xOut).pinv (gradient quarticObj xOut)) := by
    rw [optVal_eq_of_isMinOn hmin]
    have hpinv : (hessianMatrix quarticObj xOut).pinv =
        (37 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have hH6 : hessianMatrix quarticObj xOut = (37 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [hessianMatrix_quarticObj, hxOut_0]
        norm_num
      have hinv : ((37 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
          (37 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        ext i j
        fin_cases i; fin_cases j
        norm_num
      rw [Matrix.IsUnit.pinv_eq_inv (hHpos xOut).isUnit, hH6, hinv]
    have hgrad6 : gradient quarticObj xOut = (78 : ℝ) • e₀ := by
      rw [gradient_quarticObj, hxOut_0]
      congr 1
      norm_num
    have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [he₀_0]
    rw [hpinv, hgrad6, quadNormSq_smul_left, quadNormSq_smul_right, quadNormSq_one, hnorm_e₀]
    simp only [quarticObj, hxOut_0, PiLp.zero_apply]
    norm_num
  refine ⟨quarticObj, 1, 4 / 5, 2, 1, x₀, x₀, 0, xOut, hconv, hdf, hdg,
    bddBelow_range_of_isMinOn hmin, hmin, ?_, hG, by norm_num, hHpos, hrel,
    isGradInHessianRange_of_posDef hHpos, hxOut_notMem, hfail⟩
  intro h0
  have : x₀ 0 = 0 := by simp [h0]
  linarith [hx₀_0]

/-! ### 7. Woodbury matrix inversion and regularized Hessian / dual curvature identities -/

/-- **Woodbury matrix identity.** For invertible matrices `A : Matrix (Fin q) (Fin q) ℝ` and
`C : Matrix (Fin r) (Fin r) ℝ`, and matrices `U : Matrix (Fin q) (Fin r) ℝ`,
`V : Matrix (Fin r) (Fin q) ℝ` such that `A + U * C * V` and `C⁻¹ + V * A⁻¹ * U` are nonsingular,
`(A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹`. -/
theorem woodbury_matrix_inv {q r : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {C : Matrix (Fin r) (Fin r) ℝ} {U : Matrix (Fin q) (Fin r) ℝ}
    {V : Matrix (Fin r) (Fin q) ℝ} (hA : IsUnit A) (hC : IsUnit C)
    (hAUCV : IsUnit (A + U * C * V)) (hCap : IsUnit (C⁻¹ + V * A⁻¹ * U)) :
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hMdet : IsUnit (A + U * C * V).det := (Matrix.isUnit_iff_isUnit_det _).mp hAUCV
  have hCapdet : IsUnit (C⁻¹ + V * A⁻¹ * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hCap
  have hR := Matrix.add_mul_mul_mul_woodbury_eq_one U V
    (A.mul_nonsing_inv hAdet) (C.mul_nonsing_inv hCdet)
    ((C⁻¹ + V * A⁻¹ * U).mul_nonsing_inv hCapdet)
  calc (A + U * C * V)⁻¹
      = (A + U * C * V)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (A + U * C * V)⁻¹ *
          ((A + U * C * V) * (A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹)) := by rw [hR]
    _ = ((A + U * C * V)⁻¹ * (A + U * C * V)) *
          (A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹) := (Matrix.mul_assoc _ _ _).symm
    _ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
          rw [(A + U * C * V).nonsing_inv_mul hMdet, Matrix.one_mul]

/-- Right resolvent identity for the regularized Hessian:
`hessianMatrix f x * regInvMatrix f G ρ x = 1 - ρ⁻¹ • (G * regInvMatrix f G ρ x)`. -/
theorem hessianMatrix_mul_regInvMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    hessianMatrix f x * regInvMatrix f G ρ x = 1 - ρ⁻¹ • (G * regInvMatrix f G ρ x) := by
  have hdet : IsUnit (ρ⁻¹ • G + hessianMatrix f x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_smul_add_hessianMatrix hG hρ hH)
  calc hessianMatrix f x * regInvMatrix f G ρ x
      = ((ρ⁻¹ • G + hessianMatrix f x) - ρ⁻¹ • G) * regInvMatrix f G ρ x := by
          rw [add_sub_cancel_left]
    _ = (ρ⁻¹ • G + hessianMatrix f x) * (ρ⁻¹ • G + hessianMatrix f x)⁻¹ -
          (ρ⁻¹ • G) * regInvMatrix f G ρ x := by rw [Matrix.sub_mul, regInvMatrix]
    _ = 1 - ρ⁻¹ • (G * regInvMatrix f G ρ x) := by
          rw [(ρ⁻¹ • G + hessianMatrix f x).mul_nonsing_inv hdet, Matrix.smul_mul]

/-- Left resolvent identity for the regularized Hessian:
`regInvMatrix f G ρ x * hessianMatrix f x = 1 - ρ⁻¹ • (regInvMatrix f G ρ x * G)`. -/
theorem regInvMatrix_mul_hessianMatrix {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    regInvMatrix f G ρ x * hessianMatrix f x = 1 - ρ⁻¹ • (regInvMatrix f G ρ x * G) := by
  have hdet : IsUnit (ρ⁻¹ • G + hessianMatrix f x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_smul_add_hessianMatrix hG hρ hH)
  calc regInvMatrix f G ρ x * hessianMatrix f x
      = regInvMatrix f G ρ x * ((ρ⁻¹ • G + hessianMatrix f x) - ρ⁻¹ • G) := by
          rw [add_sub_cancel_left]
    _ = (ρ⁻¹ • G + hessianMatrix f x)⁻¹ * (ρ⁻¹ • G + hessianMatrix f x) -
          regInvMatrix f G ρ x * (ρ⁻¹ • G) := by rw [Matrix.mul_sub, regInvMatrix]
    _ = 1 - ρ⁻¹ • (regInvMatrix f G ρ x * G) := by
          rw [(ρ⁻¹ • G + hessianMatrix f x).nonsing_inv_mul hdet, Matrix.mul_smul]

/-- Sandwiched resolvent identity
`regInvMatrix * hessianMatrix * regInvMatrix = regInvMatrix - ρ⁻¹ • (regInvMatrix * G *
regInvMatrix)`. -/
theorem regInvMatrix_mul_hessianMatrix_mul_regInvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    regInvMatrix f G ρ x * hessianMatrix f x * regInvMatrix f G ρ x =
      regInvMatrix f G ρ x - ρ⁻¹ • (regInvMatrix f G ρ x * G * regInvMatrix f G ρ x) := by
  rw [Matrix.mul_assoc, hessianMatrix_mul_regInvMatrix hH hG hρ, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, ← Matrix.mul_assoc]

/-- Relation between `regInvMatrix` and `dualCurvMatrix`:
`G * regInvMatrix f G ρ x * G = ρ • G - ρ • dualCurvMatrix f G ρ x`. -/
theorem mul_regInvMatrix_mul_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    G * regInvMatrix f G ρ x * G = ρ • G - ρ • dualCurvMatrix f G ρ x := by
  let S := CFC.sqrt (hessianMatrix f x)
  have hS : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hSS : S * S = hessianMatrix f x := CFC.sqrt_mul_sqrt_self _ hH.nonneg
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hQ : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hρ
  have hQinv : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul, inv_mul_cancel₀ hρ0]
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hwood := Matrix.PosDef.woodbury_inv_eq_sub' hG hQ S
  have hLHS : G + S * (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Sᴴ =
      ρ • (ρ⁻¹ • G + hessianMatrix f x) := by
    rw [hS, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hSS, smul_add, smul_smul,
      mul_inv_cancel₀ hρ0, one_smul]
  have hKscale : (ρ • (ρ⁻¹ • G + hessianMatrix f x))⁻¹ = ρ⁻¹ • regInvMatrix f G ρ x := by
    have hMdet : IsUnit (ρ⁻¹ • G + hessianMatrix f x).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_inv_smul_add_hessianMatrix hG hρ hH)
    refine Matrix.inv_eq_right_inv ?_
    rw [regInvMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ0, one_smul,
      (ρ⁻¹ • G + hessianMatrix f x).mul_nonsing_inv hMdet]
  rw [hLHS, hKscale, hQinv, hS] at hwood
  have hmul : G * (ρ⁻¹ • regInvMatrix f G ρ x) * G = G - dualCurvMatrix f G ρ x := by
    rw [hwood, Matrix.mul_sub, Matrix.sub_mul]
    have hGG : G * G⁻¹ * G = G := by rw [G.mul_nonsing_inv hGdet, Matrix.one_mul]
    have hL :
        G * (G⁻¹ * S * (ρ⁻¹ • 1 + S * G⁻¹ * S)⁻¹ * S * G⁻¹) * G = dualCurvMatrix f G ρ x := by
      calc G * (G⁻¹ * S * (ρ⁻¹ • 1 + S * G⁻¹ * S)⁻¹ * S * G⁻¹) * G
          = (G * G⁻¹) * S * (ρ⁻¹ • 1 + S * G⁻¹ * S)⁻¹ * S * (G⁻¹ * G) := by
              simp only [Matrix.mul_assoc]
        _ = dualCurvMatrix f G ρ x := by
              rw [G.mul_nonsing_inv hGdet, G.nonsing_inv_mul hGdet, Matrix.one_mul,
                Matrix.mul_one, dualCurvMatrix]
    rw [hGG, hL]
  calc G * regInvMatrix f G ρ x * G
      = ρ • (G * (ρ⁻¹ • regInvMatrix f G ρ x) * G) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hρ0, one_smul]
    _ = ρ • G - ρ • dualCurvMatrix f G ρ x := by rw [hmul, smul_sub]

/-- Quadratic-form version of `mul_regInvMatrix_mul_eq`:
`quadNormSq (regInvMatrix f G ρ x) (G.toEuclideanLin v) =
ρ * quadNormSq G v - ρ * quadNormSq (dualCurvMatrix f G ρ x) v`. -/
theorem quadNormSq_regInvMatrix_toEuclideanLin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    quadNormSq (regInvMatrix f G ρ x) (G.toEuclideanLin v) =
      ρ * quadNormSq G v - ρ * quadNormSq (dualCurvMatrix f G ρ x) v := by
  have hGt : Gᵀ = G := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hG.isHermitian.eq]
  rw [quadNormSq_toEuclideanLin, hGt, mul_regInvMatrix_mul_eq hH hG hρ, quadNormSq_sub_left,
    quadNormSq_smul_left, quadNormSq_smul_left]

/-- Square-root congruence normalization of `regInvMatrix`:
`CFC.sqrt (regInvMatrix f G ρ x) * (ρ⁻¹ • G + hessianMatrix f x) *
CFC.sqrt (regInvMatrix f G ρ x) = 1`. -/
theorem sqrt_regInvMatrix_mul_add_mul_sqrt_regInvMatrix {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    CFC.sqrt (regInvMatrix f G ρ x) * (ρ⁻¹ • G + hessianMatrix f x) *
        CFC.sqrt (regInvMatrix f G ρ x) = 1 := by
  let M := ρ⁻¹ • G + hessianMatrix f x
  let K := regInvMatrix f G ρ x
  let R := CFC.sqrt K
  have hMdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_inv_smul_add_hessianMatrix hG hρ hH)
  have hK : K.PosDef := posDef_regInvMatrix hG hρ hH
  have hRR : R * R = M⁻¹ := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hRdet : IsUnit R.det := by
    have hRRdet : IsUnit (R * R).det := (Matrix.isUnit_iff_isUnit_det _).mp (hRR ▸ hK.isUnit)
    rw [Matrix.det_mul, IsUnit.mul_iff] at hRRdet
    exact hRRdet.1
  calc R * M * R
      = R * M * R * (R * R⁻¹) := by rw [R.mul_nonsing_inv hRdet, Matrix.mul_one]
    _ = R * (M * (R * R)) * R⁻¹ := by simp only [Matrix.mul_assoc]
    _ = R * (M * M⁻¹) * R⁻¹ := by rw [hRR]
    _ = R * R⁻¹ := by rw [M.mul_nonsing_inv hMdet, Matrix.mul_one]
    _ = 1 := R.mul_nonsing_inv hRdet

/-- Expanded pencil identity
`ρ⁻¹ • (CFC.sqrt K * G * CFC.sqrt K) + CFC.sqrt K * H * CFC.sqrt K = 1` for
`K = regInvMatrix f G ρ x` and `H = hessianMatrix f x`. -/
theorem inv_smul_sqrt_regInvMatrix_mul_add_hessian {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {G : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosSemidef) (hG : G.PosDef) (hρ : 0 < ρ) :
    ρ⁻¹ • (CFC.sqrt (regInvMatrix f G ρ x) * G * CFC.sqrt (regInvMatrix f G ρ x)) +
        CFC.sqrt (regInvMatrix f G ρ x) * hessianMatrix f x * CFC.sqrt (regInvMatrix f G ρ x) =
      1 := by
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using
    sqrt_regInvMatrix_mul_add_mul_sqrt_regInvMatrix hH hG hρ

/-! ### 8. Nullspace and range invariance under positive-semidefinite congruence -/

/-- For a positive-semidefinite matrix `N : Matrix (Fin m) (Fin m) ℝ` and rectangular matrix
`M : Matrix (Fin m) (Fin n) ℝ` satisfying `ker N.toEuclideanLin ≤ ker Mᵀ.toEuclideanLin`, one has
`ker M.toEuclideanLin = ker (Mᵀ * N * M).toEuclideanLin`. -/
theorem ker_toEuclideanLin_transpose_mul_posSemidef_mul {m n : ℕ}
    {N : Matrix (Fin m) (Fin m) ℝ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hN : N.PosSemidef) (hker : LinearMap.ker N.toEuclideanLin ≤ LinearMap.ker Mᵀ.toEuclideanLin) :
    LinearMap.ker M.toEuclideanLin = LinearMap.ker (Mᵀ * N * M).toEuclideanLin := by
  ext v
  simp only [LinearMap.mem_ker]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] at hv ⊢
    rw [hv, map_zero, map_zero]
  · have hquad : quadNormSq N (M.toEuclideanLin v) = 0 := by
      rw [quadNormSq_toEuclideanLin, quadNormSq, hv, inner_zero_right]
    have hNMv : M.toEuclideanLin v ∈ LinearMap.ker N.toEuclideanLin :=
      (quadNormSq_eq_zero_iff_of_posSemidef hN).mp hquad
    have hMtMv : Mᵀ.toEuclideanLin (M.toEuclideanLin v) = 0 := hker hNMv
    have hnorm : ⟪M.toEuclideanLin v, M.toEuclideanLin v⟫_ℝ = 0 := by
      have hadj : Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rw [← LinearMap.adjoint_inner_right, ← hadj, hMtMv, inner_zero_right]
    exact inner_self_eq_zero.mp hnorm

/-- For a positive-semidefinite matrix `N : Matrix (Fin m) (Fin m) ℝ` and rectangular matrix
`M : Matrix (Fin m) (Fin n) ℝ` satisfying `ker N.toEuclideanLin ≤ ker Mᵀ.toEuclideanLin`, one has
`range Mᵀ.toEuclideanLin = range (Mᵀ * N * M).toEuclideanLin`. -/
theorem range_toEuclideanLin_transpose_eq_transpose_mul_posSemidef_mul {m n : ℕ}
    {N : Matrix (Fin m) (Fin m) ℝ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hN : N.PosSemidef) (hker : LinearMap.ker N.toEuclideanLin ≤ LinearMap.ker Mᵀ.toEuclideanLin) :
    LinearMap.range Mᵀ.toEuclideanLin = LinearMap.range (Mᵀ * N * M).toEuclideanLin := by
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · rw [Matrix.mul_assoc]
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using
      LinearMap.range_comp_le_range (N * M).toEuclideanLin Mᵀ.toEuclideanLin
  · have hker_eq := ker_toEuclideanLin_transpose_mul_posSemidef_mul hN hker
    have hrn₁ := M.toEuclideanLin.finrank_range_add_finrank_ker
    have hrn₂ := (Mᵀ * N * M).toEuclideanLin.finrank_range_add_finrank_ker
    rw [hker_eq] at hrn₁
    have hrank : Module.finrank ℝ (LinearMap.range Mᵀ.toEuclideanLin) =
        Module.finrank ℝ (LinearMap.range M.toEuclideanLin) := by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_transpose]
    rw [hrank]
    omega

end Papers.arxiv_2205_11033
