module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2201_11926.BarrierSystem
public import Papers.arxiv_2201_11926.BoxSecondOrder
public import Papers.arxiv_2201_11926.DeflationWeights

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Deflating the Primal-Dual Barrier KKT System and Jacobian Non-Symmetry

Formalization of Section 3.2 (`arxiv_version.tex`, lines 223–233)
and Appendix A.2 (,
`appendix.tex`, lines 149–185) of Mohamed Tarek and Yijiang Huang,
*"Simplifying deflation for non-convex optimization with applications in Bayesian inference and
topology optimization"* (`arXiv:2201.11926v1`), analyzing direct deflation of the reduced
primal-dual interior-point barrier residual $F(x, \lambda) = 0$ and the resulting loss of top-block
Jacobian symmetry.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **Stacked primal-dual barrier residual**:
  `Papers.arxiv_2201_11926.toLp_jacobianTranspose_mulVec`,
  `Papers.arxiv_2201_11926.barrierResidual`,
  `Papers.arxiv_2201_11926.barrierResidual_inl_eq_gradient_barrierObj`,
  `Papers.arxiv_2201_11926.neg_barrierResidual_eq_reduced_rhs`,
  `Papers.arxiv_2201_11926.barrierResidual_eq_zero_iff_isBarrierKKTPoint`,
  `Papers.arxiv_2201_11926.barrierResidual_eq_zero_iff_gradient_barrierObj`.
- **Deflated barrier residual, outer products, and Jacobian product rule**:
  `Papers.arxiv_2201_11926.deflatedBarrierResidual`,
  `Papers.arxiv_2201_11926.deflatedBarrierResidual_eq_smul_one_mulVec`,
  `Papers.arxiv_2201_11926.deflatedBarrierResidual_eq_zero_iff_of_ne_zero`,
  `Papers.arxiv_2201_11926.deflatedBarrierResidual_powerDeflation_eq_zero_iff`,
  `Papers.arxiv_2201_11926.rectOuterProduct`,
  `Papers.arxiv_2201_11926.outerProduct`,
  `Papers.arxiv_2201_11926.diagonal_mulVec_ones`,
  `Papers.arxiv_2201_11926.rectOuterProduct_eq_diagonal_mul_ones_mul`,
  `Papers.arxiv_2201_11926.outerProduct_eq_diagonal_mul_ones_mul`,
  `Papers.arxiv_2201_11926.xJacobianMatrix`,
  `Papers.arxiv_2201_11926.jacobianMatrix`,
  `Papers.arxiv_2201_11926.jacobianMatrix_eq_xJacobianMatrix`,
  `Papers.arxiv_2201_11926.xJacobianMatrix_smul`,
  `Papers.arxiv_2201_11926.xJacobianMatrix_deflatedBarrierResidual`,
  `Papers.arxiv_2201_11926.jacobianMatrix_smul`.
- **Block structure, undeflated symmetry, and 2D non-symmetry witnesses**:
  `Papers.arxiv_2201_11926.lagrangianHessianMatrix_boxNLP_eq`,
  `Papers.arxiv_2201_11926.jacobianMatrix_gradient_eq_hessianMatrix`,
  `Papers.arxiv_2201_11926.xJacobianMatrix_barrierResidual`,
  `Papers.arxiv_2201_11926.toRows₁_xJacobianMatrix_barrierResidual`,
  `Papers.arxiv_2201_11926.toRows₂_xJacobianMatrix_barrierResidual`,
  `Papers.arxiv_2201_11926.isSymm_topBlock_xJacobianMatrix_barrierResidual`,
  `Papers.arxiv_2201_11926.primalDualJacobianMatrix`,
  `Papers.arxiv_2201_11926.primalDualJacobianMatrix_barrierResidual_eq_reducedKKTMatrix`,
  `Papers.arxiv_2201_11926.isSymm_primalDualJacobianMatrix_barrierResidual`,
  `Papers.arxiv_2201_11926.toRows₁_xJacobianMatrix_smul`,
  `Papers.arxiv_2201_11926.isSymm_outerProduct_iff`,
  `Papers.arxiv_2201_11926.isSymm_jacobianMatrix_smul_iff`,
  `Papers.arxiv_2201_11926.isSymm_toRows₁_xJacobianMatrix_smul_iff`,
  `Papers.arxiv_2201_11926.exists_deflatedBarrierGrad_jacobian_not_isSymm`,
  `Papers.arxiv_2201_11926.exists_deflatedBarrierResidual_topBlock_not_isSymm`.

## Source correspondence

Anchored to `arxiv_version.tex` (Section 3.2, lines 223–233) and
`appendix.tex` (Appendix A.2, ,
lines 149–185):

- Reduced barrier KKT residual $F(x, \lambda) = 0$ (`appendix.tex`, lines 153–163;
  `arxiv_version.tex`, lines 225–227): `toLp_jacobianTranspose_mulVec`, `barrierResidual`,
  `barrierResidual_inl_eq_gradient_barrierObj`, `neg_barrierResidual_eq_reduced_rhs`,
  `barrierResidual_eq_zero_iff_isBarrierKKTPoint`,
  `barrierResidual_eq_zero_iff_gradient_barrierObj`.
- Deflated residual $G(x, \lambda) = M(x; x_1) F(x, \lambda)$ and Jacobian product rule
  $\nabla_x G(x, \lambda) = m(x; x_1)\nabla_x F(x, \lambda) +
  \mathrm{diag}(F(x, \lambda))\mathbf{1}(\nabla_x m(x; x_1))^T$ (`appendix.tex`, lines 164–173;
  `arxiv_version.tex`, lines 226–229): `deflatedBarrierResidual`,
  `deflatedBarrierResidual_eq_smul_one_mulVec`,
  `deflatedBarrierResidual_powerDeflation_eq_zero_iff`, `rectOuterProduct`, `outerProduct`,
  `diagonal_mulVec_ones`, `rectOuterProduct_eq_diagonal_mul_ones_mul`, `xJacobianMatrix`,
  `jacobianMatrix`, `xJacobianMatrix_smul`, `xJacobianMatrix_deflatedBarrierResidual`.
- Block structure $\nabla_x F(x, \lambda) = \begin{bmatrix} W + \Sigma \\ A^T \end{bmatrix}$,
  symmetry of the undeflated top block $W + \Sigma$ and full reduced KKT matrix, non-symmetry of
  $A$ in general, and loss of top-block symmetry after deflation (`appendix.tex`, lines 79–84 and
  174–184; `arxiv_version.tex`, lines 228–232): `lagrangianHessianMatrix_boxNLP_eq`,
  `xJacobianMatrix_barrierResidual`, `toRows₁_xJacobianMatrix_barrierResidual`,
  `toRows₂_xJacobianMatrix_barrierResidual`, `isSymm_topBlock_xJacobianMatrix_barrierResidual`,
  `primalDualJacobianMatrix_barrierResidual_eq_reducedKKTMatrix`,
  `isSymm_primalDualJacobianMatrix_barrierResidual`,
  `exists_deflatedBarrierGrad_jacobian_not_isSymm`,
  `exists_deflatedBarrierResidual_topBlock_not_isSymm`.

## Formalization Notes

- **Inherited upper-bound sign and equality-Jacobian transpose in $F(x, \lambda)$ (`appendix.tex`
  in `arXiv:2201.11926v1`, line 157)**:
  Line 153 defines $F(x, \lambda)$ from the right-hand side of
  (line 136), inheriting $-\mu_j X_u^{-1}\mathbf{1}$ (instead of $+\mu_j X_u^{-1}\mathbf{1}$) and
  $A^T \lambda$ (instead of $A \lambda = \sum_j \lambda_j \nabla c_j(x)$ for
  $A := \nabla c(x)^T \in \mathbb{R}^{n \times m}$); see
  `exists_gradient_logBarrier_ne_paper_sign` and `exists_constraintJacobian_transpose_mulVec_ne` in
  `Papers.arxiv_2201_11926.BarrierSystem`. Using the repaired top block
  $\nabla f(x) + A \lambda - \mu X_l^{-1}\mathbf{1} + \mu X_u^{-1}\mathbf{1}$ in `barrierResidual`
  makes $F(x, \lambda) = 0$ equivalent to `IsBarrierKKTPoint`
  (`barrierResidual_eq_zero_iff_isBarrierKKTPoint`) and yields the exact Jacobian
  $\begin{bmatrix} W + \Sigma \\ A^T \end{bmatrix}$ stated on lines 176–179
  (`xJacobianMatrix_barrierResidual`).
-/

public section

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2201_11926

/-! ### 1. Stacked Primal-Dual Barrier KKT Residual -/

section BarrierResidual

private lemma ofLp_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j ∈ s, u j) i = ∑ j ∈ s, u j i :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) u s

/-- Multiplying the column-gradient matrix `jacobianTranspose c x` by `lam` produces the linear
combination of equality-constraint gradients `∑ j, lam j • ∇ (fun y ↦ c y j) x`. -/
theorem toLp_jacobianTranspose_mulVec {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    WithLp.toLp 2 (jacobianTranspose c x *ᵥ lam) = ∑ j, lam j • ∇ (fun y ↦ c y j) x := by
  ext i
  change (jacobianTranspose c x *ᵥ lam) i = (∑ j, lam j • ∇ (fun y ↦ c y j) x) i
  rw [ofLp_sum_apply]
  simp only [Matrix.mulVec, dotProduct, jacobianTranspose_apply, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Stacked primal-dual residual $F(x, \lambda) \in \mathbb{R}^n \times \mathbb{R}^m$ of the
reduced interior-point barrier KKT system, combining primal barrier stationarity on `Sum.inl` with
equality-constraint feasibility `c x` on `Sum.inr`. -/
noncomputable def barrierResidual {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim
    (fun i ↦ (∇ f x + ∑ j, lam j • ∇ (fun y ↦ c y j) x) i - μ / (x i - l i) + μ / (u i - x i))
    (fun j ↦ c x j)

/-- Definitional unfolding of `barrierResidual`. -/
theorem barrierResidual_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    barrierResidual f c μ l u x lam =
      Sum.elim
        (fun i ↦ (∇ f x + ∑ j, lam j • ∇ (fun y ↦ c y j) x) i - μ / (x i - l i) + μ / (u i - x i))
        (fun j ↦ c x j) := by rfl

/-- Top primal-stationarity coordinate of `barrierResidual`. -/
@[simp, grind =] theorem barrierResidual_inl {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (i : Fin n) :
    barrierResidual f c μ l u x lam (Sum.inl i) =
      (∇ f x + ∑ j, lam j • ∇ (fun y ↦ c y j) x) i - μ / (x i - l i) + μ / (u i - x i) := by rfl

/-- Bottom equality-constraint coordinate of `barrierResidual`. -/
@[simp, grind =] theorem barrierResidual_inr {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (j : Fin m) :
    barrierResidual f c μ l u x lam (Sum.inr j) = c x j := by rfl

/-- On the strict box interior where `f` is differentiable, the primal block of `barrierResidual`
equals `∇ (barrierObj f μ l u) x + ∑ j, lam j • ∇ (fun y ↦ c y j) x`. -/
theorem barrierResidual_inl_eq_gradient_barrierObj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : DifferentiableAt ℝ f x) (hx : ∀ i, l i < x i ∧ x i < u i) (i : Fin n) :
    barrierResidual f c μ l u x lam (Sum.inl i) =
      (∇ (barrierObj f μ l u) x + ∑ j, lam j • ∇ (fun y ↦ c y j) x) i := by
  rw [barrierResidual_inl, gradient_barrierObj f μ l u hf hx]
  simp only [PiLp.add_apply]
  ring

/-- Exact identification of `-barrierResidual f c μ l u x lam` with the right-hand side of the
Schur-complement reduced Newton system in `isBarrierNewtonStep_iff_reduced`. -/
theorem neg_barrierResidual_eq_reduced_rhs {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    -barrierResidual f c μ l u x lam =
      -Sum.elim ((∇ f x).ofLp + jacobianTranspose c x *ᵥ lam -
        (fun i ↦ μ / (x i - l i)) + (fun i ↦ μ / (u i - x i))) (c x) := by
  congr 1
  ext (i | j)
  · rw [barrierResidual_inl, Sum.elim_inl]
    have hm := congr_fun (congr_arg WithLp.ofLp (toLp_jacobianTranspose_mulVec c x lam)) i
    simp only [Pi.add_apply, Pi.sub_apply, PiLp.add_apply] at hm ⊢
    rw [hm]
  · rfl

/-- For `0 < μ` at a strict box-interior point `∀ i, l i < x i ∧ x i < u i`, vanishing of the
stacked residual `barrierResidual f c μ l u x lam = 0` is equivalent to `IsBarrierKKTPoint` with
central-path multipliers `zl i = μ / (x i - l i)` and `zu i = μ / (u i - x i)`. -/
theorem barrierResidual_eq_zero_iff_isBarrierKKTPoint {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    barrierResidual f c μ l u x lam = 0 ↔
      IsBarrierKKTPoint f c μ l u x lam
        (fun i ↦ μ / (x i - l i)) (fun i ↦ μ / (u i - x i)) := by
  rw [isBarrierKKTPoint_iff]
  constructor
  · intro hzero
    refine ⟨?_, fun j ↦ ?_, fun i ↦ mul_div_cancel₀ μ (sub_pos.mpr (hx i).1).ne',
      fun i ↦ mul_div_cancel₀ μ (sub_pos.mpr (hx i).2).ne', hx,
      fun i ↦ ⟨div_pos hμ (sub_pos.mpr (hx i).1), div_pos hμ (sub_pos.mpr (hx i).2)⟩⟩
    · ext i
      have hi := congr_fun hzero (Sum.inl i)
      rw [barrierResidual_inl, Pi.zero_apply] at hi
      simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, PiLp.zero_apply] using hi
    · simpa only [barrierResidual_inr, Pi.zero_apply] using congr_fun hzero (Sum.inr j)
  · rintro ⟨hstat, heq, _, _, _, _⟩
    ext (i | j)
    · rw [barrierResidual_inl, Pi.zero_apply]
      have hi := congr_fun (congr_arg WithLp.ofLp hstat) i
      simpa only [PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply, PiLp.zero_apply] using hi
    · rw [barrierResidual_inr, Pi.zero_apply, heq j]

/-- For `0 < μ`, `f` differentiable at `x`, and strict box interiority `∀ i, l i < x i ∧ x i < u i`,
`barrierResidual f c μ l u x lam = 0` holds if and only if the barrier-augmented Lagrangian
gradient vanishes and `c x = 0`. -/
theorem barrierResidual_eq_zero_iff_gradient_barrierObj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : DifferentiableAt ℝ f x) (hx : ∀ i, l i < x i ∧ x i < u i) :
    barrierResidual f c μ l u x lam = 0 ↔
      (∇ (barrierObj f μ l u) x + ∑ j, lam j • ∇ (fun y ↦ c y j) x = 0) ∧ ∀ j, c x j = 0 := by
  rw [barrierResidual_eq_zero_iff_isBarrierKKTPoint f c hμ l u lam hx,
    isBarrierKKTPoint_iff_gradient_barrierObj f c hμ l u lam _ _ hf]
  exact ⟨fun ⟨h1, h2, _, _, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hx, rfl, rfl⟩⟩

end BarrierResidual

/-! ### 2. Deflated Primal-Dual Residual, Outer Products, and Jacobian Product Rule -/

section DeflatedResidualAndJacobian

/-- Deflated primal-dual barrier residual $G(x, \lambda) = m(x) F(x, \lambda)$ obtained by scaling
`barrierResidual f c μ l u x lam` by a scalar deflation weight `mFun x`. -/
noncomputable def deflatedBarrierResidual {n m : ℕ} (mFun : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    Fin n ⊕ Fin m → ℝ :=
  mFun x • barrierResidual f c μ l u x lam

/-- Definitional unfolding of `deflatedBarrierResidual`. -/
theorem deflatedBarrierResidual_def {n m : ℕ} (mFun : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    deflatedBarrierResidual mFun f c μ l u x lam =
      mFun x • barrierResidual f c μ l u x lam := by rfl

/-- Coordinatewise evaluation of `deflatedBarrierResidual`. -/
@[simp, grind =] theorem deflatedBarrierResidual_apply {n m : ℕ}
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (k : Fin n ⊕ Fin m) :
    deflatedBarrierResidual mFun f c μ l u x lam k =
      mFun x * barrierResidual f c μ l u x lam k := by rfl

/-- Matrix-operator representation $M(x) F(x, \lambda) = (m(x) I_{n+m}) F(x, \lambda)$ of
`deflatedBarrierResidual`. -/
theorem deflatedBarrierResidual_eq_smul_one_mulVec {n m : ℕ}
    (mFun : EuclideanSpace ℝ (Fin n) → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    (mFun x • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)) *ᵥ
      barrierResidual f c μ l u x lam = deflatedBarrierResidual mFun f c μ l u x lam := by
  rw [deflatedBarrierResidual_def, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Whenever `mFun x ≠ 0`, `deflatedBarrierResidual` vanishes if and only if `barrierResidual`
vanishes. -/
theorem deflatedBarrierResidual_eq_zero_iff_of_ne_zero {n m : ℕ}
    {mFun : EuclideanSpace ℝ (Fin n) → ℝ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (hm : mFun x ≠ 0) :
    deflatedBarrierResidual mFun f c μ l u x lam = 0 ↔ barrierResidual f c μ l u x lam = 0 := by
  rw [deflatedBarrierResidual_def, smul_eq_zero]
  exact or_iff_right hm

/-- Away from `x₁` and with nonnegative shift `0 ≤ σ`, the power-deflated barrier residual
`deflatedBarrierResidual (powerDeflation p σ x₁) f c μ l u x lam` vanishes if and only if
`barrierResidual f c μ l u x lam = 0`. -/
theorem deflatedBarrierResidual_powerDeflation_eq_zero_iff {n m : ℕ} {p σ : ℝ} (hσ : 0 ≤ σ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x₁ x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ x₁)
    (lam : Fin m → ℝ) :
    deflatedBarrierResidual (powerDeflation p σ x₁) f c μ l u x lam = 0 ↔
      barrierResidual f c μ l u x lam = 0 :=
  deflatedBarrierResidual_eq_zero_iff_of_ne_zero f c μ l u lam (powerDeflation_pos hσ hx).ne'

/-- Rectangular rank-1 outer product matrix `(rectOuterProduct u v) i j = u i * v j` of size
`ι × Fin n`. -/
def rectOuterProduct {ι : Type*} {n : ℕ} (u : ι → ℝ) (v : Fin n → ℝ) : Matrix ι (Fin n) ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Definitional unfolding of `rectOuterProduct`. -/
theorem rectOuterProduct_def {ι : Type*} {n : ℕ} (u : ι → ℝ) (v : Fin n → ℝ) :
    rectOuterProduct u v = Matrix.of fun i j ↦ u i * v j := by rfl

/-- Entrywise evaluation of `rectOuterProduct`. -/
@[simp, grind =] theorem rectOuterProduct_apply {ι : Type*} {n : ℕ} (u : ι → ℝ) (v : Fin n → ℝ)
    (i : ι) (j : Fin n) :
    rectOuterProduct u v i j = u i * v j := by rfl

/-- Square rank-1 outer product matrix `(outerProduct u v) i j = u i * v j` on `Fin n`. -/
def outerProduct {n : ℕ} (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  rectOuterProduct u v

/-- Definitional unfolding of `outerProduct`. -/
theorem outerProduct_def {n : ℕ} (u v : Fin n → ℝ) :
    outerProduct u v = Matrix.of fun i j ↦ u i * v j := by rfl

/-- Entrywise evaluation of `outerProduct`. -/
@[simp, grind =] theorem outerProduct_apply {n : ℕ} (u v : Fin n → ℝ) (i j : Fin n) :
    outerProduct u v i j = u i * v j := by rfl

/-- Multiplying `Matrix.diagonal u` by the all-ones vector `1` recovers `u`. -/
theorem diagonal_mulVec_ones {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) :
    Matrix.diagonal u *ᵥ (1 : ι → ℝ) = u := by
  ext i
  rw [Matrix.mulVec_diagonal, Pi.one_apply, mul_one]

/-- Matrix identity $\mathrm{rectOuterProduct}(u, v) = \mathrm{diag}(u)\,\mathbf{1}\,v^T$ expressing
the rectangular rank-1 outer product via `Matrix.diagonal u` and column vectors. -/
theorem rectOuterProduct_eq_diagonal_mul_ones_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (u : ι → ℝ) (v : Fin n → ℝ) :
    rectOuterProduct u v =
      Matrix.diagonal u * Matrix.replicateCol (Fin 1) (1 : ι → ℝ) *
        (Matrix.replicateCol (Fin 1) v)ᵀ := by
  ext i j
  simp only [rectOuterProduct_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.replicateCol_apply, Matrix.transpose_apply, Pi.one_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    mul_one]

/-- Square specialization $\mathrm{outerProduct}(u, v) = \mathrm{diag}(u)\,\mathbf{1}\,v^T$. -/
theorem outerProduct_eq_diagonal_mul_ones_mul {n : ℕ} (u v : Fin n → ℝ) :
    outerProduct u v =
      Matrix.diagonal u * Matrix.replicateCol (Fin 1) (1 : Fin n → ℝ) *
        (Matrix.replicateCol (Fin 1) v)ᵀ :=
  rectOuterProduct_eq_diagonal_mul_ones_mul u v

/-- Coordinate Jacobian matrix $\nabla_x F(x) \in \mathbb{R}^{\iota \times n}$ of a vector-valued
map `F : EuclideanSpace ℝ (Fin n) → ι → ℝ` with respect to `x`, whose `(i, j)` entry is the
directional derivative of `y ↦ F y i` along the `j`-th standard basis vector. -/
noncomputable def xJacobianMatrix {ι : Type*} {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix ι (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `xJacobianMatrix`. -/
theorem xJacobianMatrix_def {ι : Type*} {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    xJacobianMatrix F x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Entrywise evaluation of `xJacobianMatrix`. -/
@[simp, grind =] theorem xJacobianMatrix_apply {ι : Type*} {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : ι) (j : Fin n) :
    xJacobianMatrix F x i j = fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single j (1 : ℝ)) := by
  rfl

/-- Square coordinate Jacobian matrix of `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`
at `x`, whose `(i, j)` entry is `(fderiv ℝ F x (EuclideanSpace.single j 1)) i`. -/
noncomputable def jacobianMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))) i

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix F x =
      Matrix.of fun i j ↦ (fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))) i := by rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =] theorem jacobianMatrix_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix F x i j = (fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))) i := by rfl

/-- When `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is differentiable at `x`,
`jacobianMatrix F x` coincides with `xJacobianMatrix (fun y ↦ (F y).ofLp) x`. -/
theorem jacobianMatrix_eq_xJacobianMatrix {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    jacobianMatrix F x = xJacobianMatrix (fun y ↦ (F y).ofLp) x := by
  ext i j
  rw [jacobianMatrix_apply, xJacobianMatrix_apply]
  have hi : HasFDerivAt (fun y ↦ (F y).ofLp i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
  rw [hi.fderiv]
  rfl

private lemma fderiv_apply_single_eq_gradient {n : ℕ} {mFun : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hm : DifferentiableAt ℝ mFun x) (j : Fin n) :
    fderiv ℝ mFun x (EuclideanSpace.single j (1 : ℝ)) = (∇ mFun x) j := by
  have hg : fderiv ℝ mFun x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ mFun x) :=
    (hasGradientAt_iff_hasFDerivAt.mp hm.hasGradientAt).fderiv
  rw [hg, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]

/-- **Jacobian product rule for scalar-deflated residuals**:
for `mFun : EuclideanSpace ℝ (Fin n) → ℝ` differentiable at `x` and `F` coordinatewise
differentiable at `x`,
$\nabla_x (m \cdot F)(x) = m(x)\,\nabla_x F(x) + F(x)\,(\nabla_x m(x))^T$. -/
theorem xJacobianMatrix_smul {ι : Type*} {n : ℕ}
    {mFun : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → ι → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hm : DifferentiableAt ℝ mFun x)
    (hF : ∀ i, DifferentiableAt ℝ (fun y ↦ F y i) x) :
    xJacobianMatrix (fun y ↦ mFun y • F y) x =
      mFun x • xJacobianMatrix F x + rectOuterProduct (F x) (∇ mFun x).ofLp := by
  ext i j
  have hprod : fderiv ℝ (fun y ↦ mFun y * F y i) x =
      mFun x • fderiv ℝ (fun y ↦ F y i) x + F x i • fderiv ℝ mFun x := by
    simpa only [add_comm] using (hm.hasFDerivAt.fun_mul (hF i).hasFDerivAt).fderiv
  simp only [xJacobianMatrix_apply, Pi.smul_apply, smul_eq_mul, hprod, add_apply,
    smul_apply, Matrix.add_apply, Matrix.smul_apply, rectOuterProduct_apply,
    fderiv_apply_single_eq_gradient hm j]

/-- Diagonal-ones-gradient form of the Jacobian of `deflatedBarrierResidual`:
$\nabla_x G(x, \lambda) = m(x)\,\nabla_x F(x, \lambda) +
\mathrm{diag}(F(x, \lambda))\,\mathbf{1}\,(\nabla_x m(x))^T$. -/
theorem xJacobianMatrix_deflatedBarrierResidual {n m : ℕ}
    {mFun : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {μ : ℝ} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (hm : DifferentiableAt ℝ mFun x)
    (hF : ∀ k, DifferentiableAt ℝ (fun y ↦ barrierResidual f c μ l u y lam k) x) :
    xJacobianMatrix (fun y ↦ deflatedBarrierResidual mFun f c μ l u y lam) x =
      mFun x • xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x +
        Matrix.diagonal (barrierResidual f c μ l u x lam) *
          Matrix.replicateCol (Fin 1) (1 : Fin n ⊕ Fin m → ℝ) *
          (Matrix.replicateCol (Fin 1) (∇ mFun x).ofLp)ᵀ := by
  rw [show (fun y ↦ deflatedBarrierResidual mFun f c μ l u y lam) =
      fun y ↦ mFun y • barrierResidual f c μ l u y lam from rfl,
    xJacobianMatrix_smul hm hF, ← rectOuterProduct_eq_diagonal_mul_ones_mul]

/-- Square Jacobian product rule on `EuclideanSpace ℝ (Fin n)`:
for `mFun` and `F` differentiable at `x`,
`jacobianMatrix (fun y ↦ mFun y • F y) x =`
`mFun x • jacobianMatrix F x + outerProduct (F x).ofLp (∇ mFun x).ofLp`. -/
theorem jacobianMatrix_smul {n : ℕ}
    {mFun : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hm : DifferentiableAt ℝ mFun x) (hF : DifferentiableAt ℝ F x) :
    jacobianMatrix (fun y ↦ mFun y • F y) x =
      mFun x • jacobianMatrix F x + outerProduct (F x).ofLp (∇ mFun x).ofLp := by
  rw [jacobianMatrix_eq_xJacobianMatrix (hm.fun_smul hF), jacobianMatrix_eq_xJacobianMatrix hF]
  exact xJacobianMatrix_smul hm fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt).differentiableAt

end DeflatedResidualAndJacobian

/-! ### 3. Block Structure, Undeflated Symmetry, and 2D Deflated Non-Symmetry -/

section BlockStructureAndSymmetry

private lemma hessianMatrix_boxNLP_ineqCon {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (k : Fin n ⊕ Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.hessianMatrix ((boxNLP f c l u).ineqCon k) x = 0 := by
  ext i j
  rw [Optimization.hessianMatrix_apply, Matrix.zero_apply]
  rcases k with k | k
  · have hconst : fderiv ℝ ((boxNLP f c l u).ineqCon (Sum.inl k)) =
        fun _ ↦ -(EuclideanSpace.proj (𝕜 := ℝ) k) :=
      funext (fderiv_boxNLP_ineqCon_inl f c l u k)
    rw [hconst, fderiv_const_apply]
    rfl
  · have hconst : fderiv ℝ ((boxNLP f c l u).ineqCon (Sum.inr k)) =
        fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) k :=
      funext (fderiv_boxNLP_ineqCon_inr f c l u k)
    rw [hconst, fderiv_const_apply]
    rfl

/-- Because the box inequality constraints are affine, their Hessians vanish and
`(boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus)` equals
`hessianMatrix f x + ∑ j, lam j • hessianMatrix (fun y ↦ c y j) x` independently of
`(zPlus, zMinus)`. -/
theorem lagrangianHessianMatrix_boxNLP_eq {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (zPlus zMinus : Fin n → ℝ) (hf : ContDiffAt ℝ 2 f x)
    (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x) :
    (boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus) =
      Optimization.hessianMatrix f x +
        ∑ j, lam j • Optimization.hessianMatrix (fun y ↦ c y j) x := by
  have hf' : ContDiffAt ℝ 2 (boxNLP f c l u).obj x := by rwa [boxNLP_obj]
  have hc' : ∀ j, ContDiffAt ℝ 2 ((boxNLP f c l u).eqCon j) x := fun j ↦ by
    rw [show (boxNLP f c l u).eqCon j = fun y ↦ c y j from funext (boxNLP_eqCon f c l u j)]
    exact hc j
  rw [(boxNLP f c l u).lagrangianHessianMatrix_eq_sub (-lam) (Sum.elim zPlus zMinus) hf' hc'
    (fun k ↦ contDiffAt_boxNLP_ineqCon f c l u k x), boxNLP_obj]
  have hineq : (∑ k : Fin n ⊕ Fin n,
      Sum.elim zPlus zMinus k • Optimization.hessianMatrix ((boxNLP f c l u).ineqCon k) x) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hessianMatrix_boxNLP_ineqCon, smul_zero]
  have heq : -(∑ j : Fin m,
      (-lam) j • Optimization.hessianMatrix ((boxNLP f c l u).eqCon j) x) =
      ∑ j : Fin m, lam j • Optimization.hessianMatrix (fun y ↦ c y j) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (boxNLP f c l u).eqCon j = fun y ↦ c y j from funext (boxNLP_eqCon f c l u j),
      Pi.neg_apply, neg_smul, neg_neg]
  rw [hineq, sub_zero, sub_eq_add_neg, heq]

private lemma hasFDerivAt_gradient_coord {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (i : Fin n) :
    HasFDerivAt (fun y ↦ (∇ φ y) i)
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ φ) x)) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap).hasFDerivAt.comp x hdiff.hasFDerivAt

private lemma fderiv_gradient_coord_single {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (i k : Fin n) :
    fderiv ℝ (fun y ↦ (∇ φ y) i) x (EuclideanSpace.single k (1 : ℝ)) =
      Optimization.hessianMatrix φ x i k := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_grad : HasFDerivAt (∇ φ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.hasFDerivAt.comp x hdiff.hasFDerivAt
  rw [(hasFDerivAt_gradient_coord hφ i).fderiv]
  change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ φ) x) (EuclideanSpace.single k (1 : ℝ))).ofLp i = _
  rw [← hd_grad.fderiv, ← Optimization.hessianMatrix_eq_fderiv_gradient hdiff k i]
  exact ((Optimization.hessianMatrix_isSymm hφ).apply k i).symm

/-- When `φ : EuclideanSpace ℝ (Fin n) → ℝ` is $C^2$ at `x`, `jacobianMatrix (∇ φ) x` equals
`Optimization.hessianMatrix φ x`. -/
theorem jacobianMatrix_gradient_eq_hessianMatrix {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) :
    jacobianMatrix (∇ φ) x = Optimization.hessianMatrix φ x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext i j
  rw [jacobianMatrix_apply, ← Optimization.hessianMatrix_eq_fderiv_gradient hdiff j i]
  exact ((Optimization.hessianMatrix_isSymm hφ).apply j i).symm

private lemma isOpen_strictBox {n : ℕ} (l u : Fin n → ℝ) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i, l i < y i ∧ y i < u i} := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | ∀ i, l i < y i ∧ y i < u i} =
      ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | l i < y i ∧ y i < u i} := by ext y; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)

private lemma barrierResidual_inl_eq_of_strictBox {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {y : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hy : ∀ r, l r < y r ∧ y r < u r) (i : Fin n) :
    barrierResidual f c μ l u y lam (Sum.inl i) =
      (∇ f y) i + (∑ j, lam j * (∇ (fun z ↦ c z j) y) i) + (∇ (logBarrier μ l u) y) i := by
  rw [barrierResidual_inl, gradient_logBarrier_apply μ l u hy i, PiLp.add_apply, ofLp_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma differentiableAt_barrierResidual_coord {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x)
    (hx : ∀ i, l i < x i ∧ x i < u i) (r : Fin n ⊕ Fin m) :
    DifferentiableAt ℝ (fun y ↦ barrierResidual f c μ l u y lam r) x := by
  rcases r with i | j
  · have hev : (fun y ↦ barrierResidual f c μ l u y lam (Sum.inl i)) =ᶠ[𝓝 x]
        fun y ↦ (∇ f y) i + (∑ j, lam j * (∇ (fun z ↦ c z j) y) i) +
          (∇ (logBarrier μ l u) y) i := by
      filter_upwards [(isOpen_strictBox l u).mem_nhds hx] with y hy
      exact barrierResidual_inl_eq_of_strictBox f c μ l u lam hy i
    have hd : DifferentiableAt ℝ
        (fun y ↦ (∇ f y) i + (∑ j, lam j * (∇ (fun z ↦ c z j) y) i) +
          (∇ (logBarrier μ l u) y) i) x :=
      ((hasFDerivAt_gradient_coord hf i).differentiableAt.add
        (DifferentiableAt.fun_sum fun j _ ↦
          (hasFDerivAt_gradient_coord (hc j) i).differentiableAt.const_mul (lam j))).add
        (hasFDerivAt_gradient_coord ((contDiffAt_logBarrier μ l u hx).of_le le_top)
          i).differentiableAt
    exact hd.congr_of_eventuallyEq hev
  · exact (hc j).differentiableAt (by norm_num)

/-- **Block structure of $\nabla_x F(x, \lambda)$**:
at any strict box-interior point `hx : ∀ i, l i < x i ∧ x i < u i` where `f` and each `c · j`
are $C^2$, `xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x` decomposes via
`Matrix.fromRows` into the top block `W + Σ` and the bottom block `(jacobianTranspose c x)ᵀ`. -/
theorem xJacobianMatrix_barrierResidual {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x =
      Matrix.fromRows
        ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim 0 0) +
          barrierSigma (fun i ↦ x i - l i) (fun i ↦ u i - x i)
            (fun i ↦ μ / (x i - l i)) (fun i ↦ μ / (u i - x i)))
        (jacobianTranspose c x)ᵀ := by
  ext (i | j) k
  · rw [xJacobianMatrix_apply, Matrix.fromRows_apply_inl,
      lagrangianHessianMatrix_boxNLP_eq f c l u lam 0 0 hf hc,
      ← hessianMatrix_logBarrier_eq_barrierSigma μ l u hx]
    have hev : (fun y ↦ barrierResidual f c μ l u y lam (Sum.inl i)) =ᶠ[𝓝 x]
        fun y ↦ (∇ f y) i + (∑ j, lam j * (∇ (fun z ↦ c z j) y) i) +
          (∇ (logBarrier μ l u) y) i := by
      filter_upwards [(isOpen_strictBox l u).mem_nhds hx] with y hy
      exact barrierResidual_inl_eq_of_strictBox f c μ l u lam hy i
    have hb_cd : ContDiffAt ℝ 2 (logBarrier μ l u) x :=
      (contDiffAt_logBarrier μ l u hx).of_le le_top
    have hd_sum : HasFDerivAt
        (fun y ↦ (∇ f y) i + (∑ j, lam j * (∇ (fun z ↦ c z j) y) i) +
          (∇ (logBarrier μ l u) y) i)
        (fderiv ℝ (fun y ↦ (∇ f y) i) x +
          (∑ j, lam j • fderiv ℝ (fun y ↦ (∇ (fun z ↦ c z j) y) i) x) +
          fderiv ℝ (fun y ↦ (∇ (logBarrier μ l u) y) i) x) x :=
      (((hasFDerivAt_gradient_coord hf i).differentiableAt.hasFDerivAt.add
        (HasFDerivAt.fun_sum fun j _ ↦
          (hasFDerivAt_gradient_coord (hc j) i).differentiableAt.hasFDerivAt.const_mul
            (lam j))).add
        (hasFDerivAt_gradient_coord hb_cd i).differentiableAt.hasFDerivAt)
    rw [hev.fderiv_eq, hd_sum.fderiv]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, fderiv_gradient_coord_single hf i k,
      fderiv_gradient_coord_single hb_cd i k, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_gradient_coord_single (hc j) i k]
  · rw [xJacobianMatrix_apply, Matrix.fromRows_apply_inr, Matrix.transpose_apply,
      jacobianTranspose_apply]
    exact fderiv_apply_single_eq_gradient ((hc j).differentiableAt (by norm_num)) k

/-- Top `Fin n × Fin n` block of `xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x`,
equal to both `W + Σ` and `hessianMatrix (barrierObj f μ l u) x + ∑ j, lam j • hessianMatrix c_j x`.
-/
theorem toRows₁_xJacobianMatrix_barrierResidual {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    (xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x).toRows₁ =
      (boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim 0 0) +
        barrierSigma (fun i ↦ x i - l i) (fun i ↦ u i - x i)
          (fun i ↦ μ / (x i - l i)) (fun i ↦ μ / (u i - x i)) ∧
    (xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x).toRows₁ =
      Optimization.hessianMatrix (barrierObj f μ l u) x +
        ∑ j, lam j • Optimization.hessianMatrix (fun y ↦ c y j) x := by
  rw [xJacobianMatrix_barrierResidual f c μ l u lam hf hc hx, Matrix.toRows₁_fromRows]
  refine ⟨rfl, ?_⟩
  rw [lagrangianHessianMatrix_boxNLP_eq f c l u lam 0 0 hf hc,
    ← hessianMatrix_logBarrier_eq_barrierSigma μ l u hx, hessianMatrix_barrierObj f μ l u hf hx]
  abel

/-- Bottom `Fin m × Fin n` block of `xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x`,
equal to `(jacobianTranspose c x)ᵀ`. -/
theorem toRows₂_xJacobianMatrix_barrierResidual {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    (xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x).toRows₂ =
      (jacobianTranspose c x)ᵀ := by
  rw [xJacobianMatrix_barrierResidual f c μ l u lam hf hc hx, Matrix.toRows₂_fromRows]

/-- The undeflated top `Fin n × Fin n` block of
`xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x` is symmetric. -/
theorem isSymm_topBlock_xJacobianMatrix_barrierResidual {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    ((xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x).toRows₁).IsSymm := by
  rw [(toRows₁_xJacobianMatrix_barrierResidual f c μ l u lam hf hc hx).1]
  have hf' : ContDiffAt ℝ 2 (boxNLP f c l u).obj x := by rwa [boxNLP_obj]
  have hc' : ∀ j, ContDiffAt ℝ 2 ((boxNLP f c l u).eqCon j) x := fun j ↦ by
    rw [show (boxNLP f c l u).eqCon j = fun y ↦ c y j from funext (boxNLP_eqCon f c l u j)]
    exact hc j
  exact ((boxNLP f c l u).lagrangianHessianMatrix_isSymm (-lam) (Sum.elim 0 0) hf' hc'
    (fun k ↦ contDiffAt_boxNLP_ineqCon f c l u k x)).add (barrierSigma_isSymm _ _ _ _)

private noncomputable def primalProj {n m : ℕ} :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n,
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i : Fin n ⊕ Fin m)).smulRight
      (EuclideanSpace.single i (1 : ℝ))

private lemma primalProj_apply {n m : ℕ} (w : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    primalProj w = WithLp.toLp 2 fun i ↦ w (Sum.inl i) := by
  ext k
  simp [primalProj, Pi.single_apply]

/-- Full joint `(x, λ)`-Jacobian matrix on `EuclideanSpace ℝ (Fin n ⊕ Fin m)` of a primal-dual
map `Φ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ)` at `(x, lam)`. -/
noncomputable def primalDualJacobianMatrix {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.of fun r s ↦
    fderiv ℝ
      (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
        Φ (WithLp.toLp 2 fun i ↦ w (Sum.inl i)) (fun j ↦ w (Sum.inr j)) r)
      (WithLp.toLp 2 (Sum.elim x.ofLp lam))
      (EuclideanSpace.single s (1 : ℝ))

/-- Definitional unfolding of `primalDualJacobianMatrix`. -/
theorem primalDualJacobianMatrix_def {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    primalDualJacobianMatrix Φ x lam =
      Matrix.of fun r s ↦
        fderiv ℝ
          (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
            Φ (WithLp.toLp 2 fun i ↦ w (Sum.inl i)) (fun j ↦ w (Sum.inr j)) r)
          (WithLp.toLp 2 (Sum.elim x.ofLp lam))
          (EuclideanSpace.single s (1 : ℝ)) := by rfl

/-- Entrywise evaluation of `primalDualJacobianMatrix`. -/
@[simp, grind =] theorem primalDualJacobianMatrix_apply {n m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (r s : Fin n ⊕ Fin m) :
    primalDualJacobianMatrix Φ x lam r s =
      fderiv ℝ
        (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
          Φ (WithLp.toLp 2 fun i ↦ w (Sum.inl i)) (fun j ↦ w (Sum.inr j)) r)
        (WithLp.toLp 2 (Sum.elim x.ofLp lam))
        (EuclideanSpace.single s (1 : ℝ)) := by rfl

private lemma hasFDerivAt_comp_primalProj {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {g' : StrongDual ℝ (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ g (primalProj w))
      (g'.comp primalProj) (WithLp.toLp 2 (Sum.elim x.ofLp lam)) := by
  have hw₀_x : primalProj (WithLp.toLp 2 (Sum.elim x.ofLp lam)) = x := by
    ext i; simp [primalProj_apply]
  exact (hw₀_x.symm ▸ hg).comp _ primalProj.hasFDerivAt

/-- The full joint `(x, λ)`-Jacobian of `barrierResidual` equals the symmetric $2 \times 2$ block
matrix `reducedKKTMatrix W Σ A` (whose left column block is `xJacobianMatrix`). -/
theorem primalDualJacobianMatrix_barrierResidual_eq_reducedKKTMatrix {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    primalDualJacobianMatrix (barrierResidual f c μ l u) x lam =
      reducedKKTMatrix
        ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim 0 0))
        (barrierSigma (fun i ↦ x i - l i) (fun i ↦ u i - x i)
          (fun i ↦ μ / (x i - l i)) (fun i ↦ μ / (u i - x i)))
        (jacobianTranspose c x) := by
  let w₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m) := WithLp.toLp 2 (Sum.elim x.ofLp lam)
  have hw₀_x : primalProj w₀ = x := by ext i; simp [primalProj_apply, w₀]
  have hp_inl : ∀ k : Fin n,
      primalProj (EuclideanSpace.single (Sum.inl k : Fin n ⊕ Fin m) (1 : ℝ)) =
        EuclideanSpace.single k (1 : ℝ) := fun k ↦ by ext i; simp [primalProj_apply]
  have hp_inr : ∀ j : Fin m,
      primalProj (EuclideanSpace.single (Sum.inr j : Fin n ⊕ Fin m) (1 : ℝ)) = 0 := fun j ↦ by
    ext i; simp [primalProj_apply]
  ext (i | j) s
  · have hev_w :
        (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
          barrierResidual f c μ l u (WithLp.toLp 2 fun i ↦ w (Sum.inl i))
            (fun j ↦ w (Sum.inr j)) (Sum.inl i)) =ᶠ[𝓝 w₀]
        fun w ↦ (∇ f (primalProj w)) i +
          (∑ j : Fin m, w (Sum.inr j) * (∇ (fun z ↦ c z j) (primalProj w)) i) +
          (∇ (logBarrier μ l u) (primalProj w)) i := by
      have hnhds : primalProj ⁻¹' {y | ∀ r, l r < y r ∧ y r < u r} ∈ 𝓝 w₀ :=
        primalProj.continuous.continuousAt.preimage_mem_nhds
          (hw₀_x.symm ▸ (isOpen_strictBox l u).mem_nhds hx)
      filter_upwards [hnhds] with w hw
      rw [← primalProj_apply w]
      exact barrierResidual_inl_eq_of_strictBox f c μ l u _ hw i
    have hb_cd : ContDiffAt ℝ 2 (logBarrier μ l u) x :=
      (contDiffAt_logBarrier μ l u hx).of_le le_top
    have hdf := hasFDerivAt_comp_primalProj lam
      (hasFDerivAt_gradient_coord hf i).differentiableAt.hasFDerivAt
    have hdb := hasFDerivAt_comp_primalProj lam
      (hasFDerivAt_gradient_coord hb_cd i).differentiableAt.hasFDerivAt
    have hdc : ∀ j : Fin m, HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
          w (Sum.inr j) * (∇ (fun z ↦ c z j) (primalProj w)) i)
        (lam j • ((fderiv ℝ (fun y ↦ (∇ (fun z ↦ c z j) y) i) x).comp primalProj) +
          ((∇ (fun z ↦ c z j) x) i) •
            EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : Fin n ⊕ Fin m)) w₀ := fun j ↦ by
      have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦ w (Sum.inr j))
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : Fin n ⊕ Fin m)) w₀ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : Fin n ⊕ Fin m)).hasFDerivAt
      have h2 := hasFDerivAt_comp_primalProj lam
        (hasFDerivAt_gradient_coord (hc j) i).differentiableAt.hasFDerivAt
      simpa only [w₀, hw₀_x, Sum.elim_inr] using h1.fun_mul h2
    have htot :=
      (hdf.fun_add (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hdc j)).fun_add hdb
    rw [primalDualJacobianMatrix_apply]
    change fderiv ℝ _ w₀ (EuclideanSpace.single s (1 : ℝ)) = _
    rw [hev_w.fderiv_eq, htot.fderiv]
    rcases s with k | j'
    · rw [reducedKKTMatrix_apply₁₁, lagrangianHessianMatrix_boxNLP_eq f c l u lam 0 0 hf hc,
        ← hessianMatrix_logBarrier_eq_barrierSigma μ l u hx]
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.comp_apply, hp_inl k,
        fderiv_gradient_coord_single hf i k, fderiv_gradient_coord_single hb_cd i k,
        PiLp.proj_apply, PiLp.single_apply, reduceCtorEq, ↓reduceIte, smul_eq_mul,
        mul_zero, add_zero, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_gradient_coord_single (hc j) i k]
    · rw [reducedKKTMatrix_apply₁₂, jacobianTranspose_apply]
      simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, ContinuousLinearMap.comp_apply, hp_inr j', map_zero,
        zero_add, add_zero, PiLp.proj_apply, PiLp.single_apply, Sum.inr.injEq,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · have hc_comp : HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
          barrierResidual f c μ l u (WithLp.toLp 2 fun i ↦ w (Sum.inl i))
            (fun j ↦ w (Sum.inr j)) (Sum.inr j))
        ((fderiv ℝ (fun y ↦ c y j) x).comp primalProj) w₀ := by
      have hfn : (fun w : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
          barrierResidual f c μ l u (WithLp.toLp 2 fun i ↦ w (Sum.inl i))
            (fun j ↦ w (Sum.inr j)) (Sum.inr j)) = fun w ↦ c (primalProj w) j := by
        ext w; rw [← primalProj_apply w, barrierResidual_inr]
      rw [hfn]
      exact hasFDerivAt_comp_primalProj lam ((hc j).differentiableAt (by norm_num)).hasFDerivAt
    rw [primalDualJacobianMatrix_apply]
    change fderiv ℝ _ w₀ (EuclideanSpace.single s (1 : ℝ)) = _
    rw [hc_comp.fderiv]
    rcases s with k | j'
    · rw [reducedKKTMatrix_apply₂₁, Matrix.transpose_apply, jacobianTranspose_apply,
        ContinuousLinearMap.comp_apply, hp_inl k]
      exact fderiv_apply_single_eq_gradient ((hc j).differentiableAt (by norm_num)) k
    · rw [reducedKKTMatrix_apply₂₂, ContinuousLinearMap.comp_apply, hp_inr j', map_zero]

/-- Symmetry of the undeflated joint `(x, λ)`-Jacobian `primalDualJacobianMatrix` of
`barrierResidual`. -/
theorem isSymm_primalDualJacobianMatrix_barrierResidual {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (μ : ℝ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ j, ContDiffAt ℝ 2 (fun y ↦ c y j) x)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    (primalDualJacobianMatrix (barrierResidual f c μ l u) x lam).IsSymm := by
  rw [primalDualJacobianMatrix_barrierResidual_eq_reducedKKTMatrix f c μ l u lam hf hc hx]
  have hf' : ContDiffAt ℝ 2 (boxNLP f c l u).obj x := by rwa [boxNLP_obj]
  have hc' : ∀ j, ContDiffAt ℝ 2 ((boxNLP f c l u).eqCon j) x := fun j ↦ by
    rw [show (boxNLP f c l u).eqCon j = fun y ↦ c y j from funext (boxNLP_eqCon f c l u j)]
    exact hc j
  exact reducedKKTMatrix_isSymm
    ((boxNLP f c l u).lagrangianHessianMatrix_isSymm (-lam) (Sum.elim 0 0) hf' hc'
      (fun k ↦ contDiffAt_boxNLP_ineqCon f c l u k x))
    _ _ _ _ _

/-- Top `Fin n × Fin n` block formula for `xJacobianMatrix (fun y ↦ mFun y • F y) x`. -/
theorem toRows₁_xJacobianMatrix_smul {m' n : ℕ}
    {mFun : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → Fin n ⊕ Fin m' → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hm : DifferentiableAt ℝ mFun x)
    (hF : ∀ r, DifferentiableAt ℝ (fun y ↦ F y r) x) :
    (xJacobianMatrix (fun y ↦ mFun y • F y) x).toRows₁ =
      mFun x • (xJacobianMatrix F x).toRows₁ +
        outerProduct (fun i ↦ F x (Sum.inl i)) (∇ mFun x).ofLp := by
  rw [xJacobianMatrix_smul hm hF]
  ext i j
  rfl

/-- Symmetry criterion for `outerProduct u v`. -/
theorem isSymm_outerProduct_iff {n : ℕ} (u v : Fin n → ℝ) :
    (outerProduct u v).IsSymm ↔ ∀ i j, u i * v j = u j * v i := by
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h.eq j) i
    simpa [outerProduct_apply, Matrix.transpose_apply] using hij
  · intro h
    ext i j
    exact h j i

/-- When `jacobianMatrix F x` is symmetric, `jacobianMatrix (fun y ↦ mFun y • F y) x` is symmetric
if and only if `outerProduct (F x).ofLp (∇ mFun x).ofLp` is symmetric. -/
theorem isSymm_jacobianMatrix_smul_iff {n : ℕ}
    {mFun : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hm : DifferentiableAt ℝ mFun x) (hF : DifferentiableAt ℝ F x)
    (hF_symm : (jacobianMatrix F x).IsSymm) :
    (jacobianMatrix (fun y ↦ mFun y • F y) x).IsSymm ↔
      (outerProduct (F x).ofLp (∇ mFun x).ofLp).IsSymm := by
  rw [jacobianMatrix_smul hm hF, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    hF_symm.eq]
  exact ⟨fun h ↦ add_left_cancel (a := mFun x • jacobianMatrix F x)
    (by simpa [Matrix.IsSymm] using h), fun h ↦ by rw [h.eq]⟩

/-- When the undeflated top `Fin n × Fin n` block `(xJacobianMatrix F x).toRows₁` is symmetric,
the deflated top block `(xJacobianMatrix (fun y ↦ mFun y • F y) x).toRows₁` is symmetric if and
only if `outerProduct (fun i ↦ F x (Sum.inl i)) (∇ mFun x).ofLp` is symmetric. -/
theorem isSymm_toRows₁_xJacobianMatrix_smul_iff {m' n : ℕ}
    {mFun : EuclideanSpace ℝ (Fin n) → ℝ} {F : EuclideanSpace ℝ (Fin n) → Fin n ⊕ Fin m' → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hm : DifferentiableAt ℝ mFun x)
    (hF : ∀ r, DifferentiableAt ℝ (fun y ↦ F y r) x)
    (hTop_symm : ((xJacobianMatrix F x).toRows₁).IsSymm) :
    ((xJacobianMatrix (fun y ↦ mFun y • F y) x).toRows₁).IsSymm ↔
      (outerProduct (fun i ↦ F x (Sum.inl i)) (∇ mFun x).ofLp).IsSymm := by
  rw [toRows₁_xJacobianMatrix_smul hm hF, Matrix.IsSymm, Matrix.transpose_add,
    Matrix.transpose_smul, hTop_symm.eq]
  exact ⟨fun h ↦ add_left_cancel (a := mFun x • (xJacobianMatrix F x).toRows₁)
    (by simpa [Matrix.IsSymm] using h), fun h ↦ by rw [h.eq]⟩

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma hasFDerivAt_coord2_sq (j : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y j) ^ 2) ((2 * x j) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  simpa [pow_one, mul_comm] using (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.pow 2

private lemma hasGradientAt_witnessObj (x : R2) :
    HasGradientAt (fun y : R2 ↦ (y 0) ^ 2 + 2 * (y 1) ^ 2)
      ((2 * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (4 * x 1) • EuclideanSpace.single 1 (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  convert (hasFDerivAt_coord2_sq 0 x).fun_add ((hasFDerivAt_coord2_sq 1 x).const_mul 2) using 1
  ext v; simp [EuclideanSpace.inner_single_left]; ring

private lemma gradient_powerDeflation_one_one :
    ∇ (powerDeflation 2 1 (0 : R2)) (WithLp.toLp 2 ![1, 1]) =
      WithLp.toLp 2 ![-1 / 2, -1 / 2] := by
  let x : R2 := WithLp.toLp 2 ![1, 1]
  have hne : x ≠ 0 := fun heq ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have hm_grad : HasGradientAt (powerDeflation 2 1 (0 : R2))
      ((-2 * ‖x - 0‖ ^ (-(2 : ℝ) - 2)) • (x - 0)) x :=
    hasGradientAt_powerDeflation 2 1 hne
  have hnorm_sq : ‖x - (0 : R2)‖ ^ 2 = 2 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (1 : ℝ) ^ 2 + 1 ^ 2 = 2; norm_num
  have hrpow : ‖x - (0 : R2)‖ ^ (-(2 : ℝ) - 2) = 1 / 4 := by
    rw [show (-(2 : ℝ) - 2) = (-2 : ℝ) * 2 by norm_num, mul_comm, Real.rpow_mul (norm_nonneg _),
      Real.rpow_two, hnorm_sq]; norm_num
  rw [hm_grad.gradient, hrpow, sub_zero]
  ext i; fin_cases i <;>
    [change (-2 * (1 / 4)) * (1 : ℝ) = -1 / 2; change (-2 * (1 / 4)) * (1 : ℝ) = -1 / 2] <;>
    norm_num

/-- **Concrete 2D unconstrained barrier-gradient non-symmetry witness**:
for $f(y) = y_0^2 + 2 y_1^2$, $l = (-2, -2)$, $u = (2, 2)$, $\mu = 1$, deflated barrier root
$x_1 = (0, 0)$ (where $\nabla (f + \mathcal{B}_1)(x_1) = 0$), and $x = (1, 1)$, the undeflated
barrier-gradient Jacobian `jacobianMatrix F x` is symmetric, whereas the power-deflated Jacobian
`jacobianMatrix (fun y ↦ powerDeflation 2 1 x₁ y • F y) x` is not symmetric. -/
theorem exists_deflatedBarrierGrad_jacobian_not_isSymm :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (l u : Fin 2 → ℝ) (μ : ℝ)
      (x₁ x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 f ∧ 0 < μ ∧ (∀ i, l i < x₁ i ∧ x₁ i < u i) ∧
      (∀ i, l i < x i ∧ x i < u i) ∧ x ≠ x₁ ∧
      (let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun y ↦ ∇ (barrierObj f μ l u) y
      let mFun : EuclideanSpace ℝ (Fin 2) → ℝ := powerDeflation 2 1 x₁
      F x₁ = 0 ∧ (jacobianMatrix F x).IsSymm ∧
        ¬ (jacobianMatrix (fun y ↦ mFun y • F y) x).IsSymm) := by
  let f : R2 → ℝ := fun y ↦ (y 0) ^ 2 + 2 * (y 1) ^ 2
  let l : Fin 2 → ℝ := fun _ ↦ -2
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let x : R2 := WithLp.toLp 2 ![1, 1]
  have hbox0 : ∀ i : Fin 2, l i < (0 : R2) i ∧ (0 : R2) i < u i := fun i ↦ by
    fin_cases i <;> norm_num [l, u]
  have hbox : ∀ i : Fin 2, l i < x i ∧ x i < u i := fun i ↦ by
    fin_cases i <;> [change (-2 : ℝ) < 1 ∧ (1 : ℝ) < 2; change (-2 : ℝ) < 1 ∧ (1 : ℝ) < 2] <;>
      norm_num
  have hne : x ≠ 0 := fun heq ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    change (1 : ℝ) = 0 at h0; norm_num at h0
  have hf_cd : ContDiff ℝ 2 f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hb_cd : ContDiffAt ℝ 2 (barrierObj f 1 l u) x := by
    rw [barrierObj_def]
    exact hf_cd.contDiffAt.add ((contDiffAt_logBarrier 1 l u hbox).of_le le_top)
  let F : R2 → R2 := fun y ↦ ∇ (barrierObj f 1 l u) y
  let mFun : R2 → ℝ := powerDeflation 2 1 0
  have hFx₁ : F 0 = 0 := by
    change ∇ (barrierObj f 1 l u) 0 = 0
    rw [gradient_barrierObj f 1 l u (hasGradientAt_witnessObj 0).differentiableAt hbox0,
      (hasGradientAt_witnessObj 0).gradient]
    ext i; fin_cases i <;> simp [l, u]
  have hF_symm : (jacobianMatrix F x).IsSymm := by
    rw [show F = ∇ (barrierObj f 1 l u) from rfl,
      jacobianMatrix_gradient_eq_hessianMatrix hb_cd]
    exact Optimization.hessianMatrix_isSymm hb_cd
  have hF_diff : DifferentiableAt ℝ F x := by
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (barrierObj f 1 l u)) x :=
      (hb_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (InnerProductSpace.toDual ℝ R2).symm.toContinuousLinearMap.differentiableAt.comp x hd2
  have hFx : F x = WithLp.toLp 2 ![8 / 3, 14 / 3] := by
    change ∇ (barrierObj f 1 l u) x = _
    rw [gradient_barrierObj f 1 l u (hasGradientAt_witnessObj x).differentiableAt hbox,
      (hasGradientAt_witnessObj x).gradient]
    ext i; fin_cases i
    · change (2 * (1 : ℝ)) * 1 + (4 * 1) * 0 + (-(1 / (1 - (-2))) + 1 / (2 - 1)) = 8 / 3; norm_num
    · change (2 * (1 : ℝ)) * 0 + (4 * 1) * 1 + (-(1 / (1 - (-2))) + 1 / (2 - 1)) = 14 / 3; norm_num
  have hnot_symm : ¬ (jacobianMatrix (fun y ↦ mFun y • F y) x).IsSymm := by
    rw [isSymm_jacobianMatrix_smul_iff (hasGradientAt_powerDeflation 2 1 hne).differentiableAt
      hF_diff hF_symm, isSymm_outerProduct_iff]
    intro hsym
    have h01 := hsym 0 1
    rw [hFx, show ∇ mFun x = WithLp.toLp 2 ![-1 / 2, -1 / 2] from gradient_powerDeflation_one_one]
      at h01
    change (8 / 3 : ℝ) * (-1 / 2) = (14 / 3 : ℝ) * (-1 / 2) at h01; norm_num at h01
  exact ⟨f, l, u, 1, 0, x, hf_cd, one_pos, hbox0, hbox, hne, hFx₁, hF_symm, hnot_symm⟩

/-- **Concrete 2D constrained box-NLP top-block non-symmetry witness**:
for $n = 2$, $m = 1$, $f(y) = y_0^2 + 2 y_1^2$, $c(y)_0 = y_0 - y_1$, $l = (-2, -2)$,
$u = (2, 2)$, and $\mu = 1$:
1. $x_1 = (0, 0)$ with $\lambda = 0$ is an exact barrier KKT root
   (`barrierResidual f c μ l u x₁ lam = 0`) satisfying `(boxNLP f c l u).HasLICQ x₁`;
2. $x = (1, 1) \ne x_1$ lies strictly inside the box, satisfies `c x = 0` and
   `(boxNLP f c l u).HasLICQ x`;
3. at $(x, \lambda)$, both the undeflated top $2 \times 2$ block and the full joint
   `(x, λ)`-Jacobian of `barrierResidual` are symmetric;
4. yet deflating by `powerDeflation 2 1 x₁` makes the top $2 \times 2$ block of
   `xJacobianMatrix (fun y ↦ deflatedBarrierResidual (powerDeflation 2 1 x₁) f c μ l u y lam) x`
   non-symmetric. -/
theorem exists_deflatedBarrierResidual_topBlock_not_isSymm :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (l u : Fin 2 → ℝ) (μ : ℝ) (x₁ x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ),
      ContDiff ℝ 2 f ∧ (∀ j, ContDiff ℝ 2 (fun y ↦ c y j)) ∧ 0 < μ ∧
      (∀ i, l i < x₁ i ∧ x₁ i < u i) ∧ (∀ i, l i < x i ∧ x i < u i) ∧
      (∀ j, c x j = 0) ∧ x ≠ x₁ ∧
      (boxNLP f c l u).HasLICQ x₁ ∧ (boxNLP f c l u).HasLICQ x ∧
      barrierResidual f c μ l u x₁ lam = 0 ∧
      ((xJacobianMatrix (fun y ↦ barrierResidual f c μ l u y lam) x).toRows₁).IsSymm ∧
      (primalDualJacobianMatrix (barrierResidual f c μ l u) x lam).IsSymm ∧
      ¬ ((xJacobianMatrix
        (fun y ↦ deflatedBarrierResidual (powerDeflation 2 1 x₁) f c μ l u y lam)
        x).toRows₁).IsSymm := by
  let f : R2 → ℝ := fun y ↦ (y 0) ^ 2 + 2 * (y 1) ^ 2
  let c : R2 → Fin 1 → ℝ := fun y _ ↦ y 0 - y 1
  let l : Fin 2 → ℝ := fun _ ↦ -2
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let x : R2 := WithLp.toLp 2 ![1, 1]
  let lam : Fin 1 → ℝ := 0
  have hf_cd : ContDiff ℝ 2 f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  have hc_cd : ∀ j : Fin 1, ContDiff ℝ 2 (fun y ↦ c y j) := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hbox0 : ∀ i : Fin 2, l i < (0 : R2) i ∧ (0 : R2) i < u i := fun i ↦ by
    fin_cases i <;> norm_num [l, u]
  have hbox : ∀ i : Fin 2, l i < x i ∧ x i < u i := fun i ↦ by
    fin_cases i <;> [change (-2 : ℝ) < 1 ∧ (1 : ℝ) < 2; change (-2 : ℝ) < 1 ∧ (1 : ℝ) < 2] <;>
      norm_num
  have hcx : ∀ j : Fin 1, c x j = 0 := fun _ ↦ by change (1 : ℝ) - 1 = 0; norm_num
  have hne : x ≠ 0 := fun heq ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    change (1 : ℝ) = 0 at h0; norm_num at h0
  let P := boxNLP f c l u
  have hlicq_int : ∀ {y : R2}, (∀ i, l i < y i ∧ y i < u i) → P.HasLICQ y := fun {y} hy ↦ by
    rw [P.hasLICQ_iff_forall_sum_eq_zero y]
    intro μEq z hzero hsum
    have hz : z = 0 := funext fun k ↦ hzero k fun hk ↦ by
      rcases k with k | k <;> rw [P.mem_activeSet_iff] at hk <;>
        [rw [boxNLP_ineqCon_inl] at hk; rw [boxNLP_ineqCon_inr] at hk] <;>
        linarith [(hy k).1, (hy k).2]
    have hdc : fderiv ℝ (P.eqCon 0) y =
        EuclideanSpace.proj (𝕜 := ℝ) 0 - EuclideanSpace.proj (𝕜 := ℝ) 1 := by
      rw [funext (boxNLP_eqCon f c l u 0)]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).fderiv
    simp only [hz, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdc] at hsum
    have hμ0 : μEq 0 = 0 := by
      simpa [Pi.single_apply] using congr_arg (fun L ↦ L (EuclideanSpace.single 0 (1 : ℝ))) hsum
    exact ⟨funext fun j ↦ by fin_cases j; exact hμ0, hz⟩
  have hres0 : barrierResidual f c 1 l u 0 lam = 0 := by
    rw [barrierResidual_eq_zero_iff_gradient_barrierObj f c one_pos l u lam
      (hasGradientAt_witnessObj 0).differentiableAt hbox0]
    refine ⟨?_, fun _ ↦ sub_self 0⟩
    rw [gradient_barrierObj f 1 l u (hasGradientAt_witnessObj 0).differentiableAt hbox0,
      (hasGradientAt_witnessObj 0).gradient]
    ext i; fin_cases i <;> simp [lam, l, u]
  have hTop_symm : ((xJacobianMatrix (fun y ↦ barrierResidual f c 1 l u y lam) x).toRows₁).IsSymm :=
    isSymm_topBlock_xJacobianMatrix_barrierResidual f c 1 l u lam hf_cd.contDiffAt
      (fun j ↦ (hc_cd j).contDiffAt) hbox
  have hFull_symm : (primalDualJacobianMatrix (barrierResidual f c 1 l u) x lam).IsSymm :=
    isSymm_primalDualJacobianMatrix_barrierResidual f c 1 l u lam hf_cd.contDiffAt
      (fun j ↦ (hc_cd j).contDiffAt) hbox
  have hnot_symm :
      ¬ ((xJacobianMatrix
        (fun y ↦ deflatedBarrierResidual (powerDeflation 2 1 (0 : R2)) f c 1 l u y lam)
        x).toRows₁).IsSymm := by
    rw [show (fun y ↦ deflatedBarrierResidual (powerDeflation 2 1 (0 : R2)) f c 1 l u y lam) =
        fun y ↦ powerDeflation 2 1 (0 : R2) y • barrierResidual f c 1 l u y lam from rfl,
      isSymm_toRows₁_xJacobianMatrix_smul_iff
        (hasGradientAt_powerDeflation 2 1 hne).differentiableAt
        (differentiableAt_barrierResidual_coord 1 l u lam hf_cd.contDiffAt
          (fun j ↦ (hc_cd j).contDiffAt) hbox) hTop_symm,
      isSymm_outerProduct_iff]
    intro hsym
    have h01 := hsym 0 1
    have hu0 : barrierResidual f c 1 l u x lam (Sum.inl 0) = 8 / 3 := by
      rw [barrierResidual_inl, (hasGradientAt_witnessObj x).gradient]
      simp only [lam, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      change (2 * (1 : ℝ)) * 1 + (4 * 1) * 0 - 1 / (1 - (-2)) + 1 / (2 - 1) = 8 / 3; norm_num
    have hu1 : barrierResidual f c 1 l u x lam (Sum.inl 1) = 14 / 3 := by
      rw [barrierResidual_inl, (hasGradientAt_witnessObj x).gradient]
      simp only [lam, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      change (2 * (1 : ℝ)) * 0 + (4 * 1) * 1 - 1 / (1 - (-2)) + 1 / (2 - 1) = 14 / 3; norm_num
    rw [hu0, hu1, gradient_powerDeflation_one_one] at h01
    change (8 / 3 : ℝ) * (-1 / 2) = (14 / 3 : ℝ) * (-1 / 2) at h01; norm_num at h01
  exact ⟨f, c, l, u, 1, 0, x, lam, hf_cd, hc_cd, one_pos, hbox0, hbox, hcx, hne,
    hlicq_int hbox0, hlicq_int hbox, hres0, hTop_symm, hFull_symm, hnot_symm⟩

end BlockStructureAndSymmetry

end Papers.arxiv_2201_11926
