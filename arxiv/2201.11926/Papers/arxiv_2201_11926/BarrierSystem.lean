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

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_11926.BoxOptimality

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Barrier KKT System and Schur-Complement Reduction

Formalization of Appendix A.1 (,
`appendix.tex`, lines 1–148) of Mohamed Tarek and Yijiang Huang,
*"Simplifying deflation for non-convex optimization with applications in Bayesian inference and
topology optimization"* (`arXiv:2201.11926v1`), covering the interior-point logarithmic barrier
subproblem, its first-order primal-dual KKT system, and the Schur-complement elimination to the
symmetric reduced $2 \times 2$ block KKT linear system.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **Log-barrier & barrier objective**:
  `Papers.arxiv_2201_11926.logBarrier`, `Papers.arxiv_2201_11926.barrierObj`,
  `Papers.arxiv_2201_11926.contDiffAt_logBarrier`,
  `Papers.arxiv_2201_11926.hasFDerivAt_logBarrier`,
  `Papers.arxiv_2201_11926.hasGradientAt_logBarrier`,
  `Papers.arxiv_2201_11926.gradient_logBarrier`,
  `Papers.arxiv_2201_11926.gradient_logBarrier_apply`,
  `Papers.arxiv_2201_11926.hasGradientAt_barrierObj`,
  `Papers.arxiv_2201_11926.gradient_barrierObj`,
  `Papers.arxiv_2201_11926.exists_gradient_logBarrier_ne_paper_sign`,
  `Papers.arxiv_2201_11926.hessianMatrix_logBarrier`,
  `Papers.arxiv_2201_11926.hessianMatrix_logBarrier_isSymm`,
  `Papers.arxiv_2201_11926.hessianMatrix_logBarrier_posDef`,
  `Papers.arxiv_2201_11926.hessianMatrix_barrierObj`,
  `Papers.arxiv_2201_11926.tendsto_logBarrier_atTop_left`,
  `Papers.arxiv_2201_11926.tendsto_logBarrier_atTop_right`.
- **Barrier KKT system & Schur-complement elimination**:
  `Papers.arxiv_2201_11926.diagonal_mul_diagonal_mulVec_ones_sub_smul_eq_zero_iff`,
  `Papers.arxiv_2201_11926.IsBarrierKKTPoint`,
  `Papers.arxiv_2201_11926.isBarrierKKTPoint_of_le`,
  `Papers.arxiv_2201_11926.isBarrierKKTPoint_iff_gradient_barrierObj`,
  `Papers.arxiv_2201_11926.exists_constraintJacobian_transpose_mulVec_ne`,
  `Papers.arxiv_2201_11926.barrierSigma`, `Papers.arxiv_2201_11926.barrierSigma_isSymm`,
  `Papers.arxiv_2201_11926.barrierSigma_posDef`,
  `Papers.arxiv_2201_11926.hessianMatrix_logBarrier_eq_barrierSigma`,
  `Papers.arxiv_2201_11926.reducedKKTMatrix`,
  `Papers.arxiv_2201_11926.reducedKKTMatrix_isSymm`,
  `Papers.arxiv_2201_11926.IsBarrierNewtonStep`,
  `Papers.arxiv_2201_11926.IsRescaledBarrierNewtonStep`,
  `Papers.arxiv_2201_11926.IsEliminatedBarrierNewtonStep`,
  `Papers.arxiv_2201_11926.isBarrierNewtonStep_iff_rescaled`,
  `Papers.arxiv_2201_11926.isRescaledBarrierNewtonStep_iff_eliminated`,
  `Papers.arxiv_2201_11926.isEliminatedBarrierNewtonStep_iff_reduced`,
  `Papers.arxiv_2201_11926.isBarrierNewtonStep_iff_reduced`.

## Source correspondence

Anchored to `appendix.tex` (`arXiv:2201.11926v1`), Section A.1
(, lines 1–148):

- Log-barrier and barrier subproblem (`appendix.tex`, lines 7–22): `logBarrier`, `barrierObj`,
  `contDiffAt_logBarrier`, `hasFDerivAt_logBarrier`, `hasGradientAt_logBarrier`,
  `gradient_logBarrier`, `gradient_barrierObj`, `hessianMatrix_logBarrier`,
  `hessianMatrix_logBarrier_isSymm`, `hessianMatrix_logBarrier_posDef`,
  `hessianMatrix_barrierObj`, `tendsto_logBarrier_atTop_left`, `tendsto_logBarrier_atTop_right`.
- Primal-dual barrier KKT system and matrix reciprocal equations (,
  , `appendix.tex`, lines 23–55):
  `diagonal_mul_diagonal_mulVec_ones_sub_smul_eq_zero_iff`, `IsBarrierKKTPoint`,
  `isBarrierKKTPoint_of_le`, `isBarrierKKTPoint_iff_gradient_barrierObj`,
  `exists_gradient_logBarrier_ne_paper_sign`.
- Linearized 4-block Newton KKT system, diagonal rescaling, row elimination, and Schur-complement
  reduction (, `appendix.tex`, lines 57–148):
  `exists_constraintJacobian_transpose_mulVec_ne`, `barrierSigma`, `barrierSigma_isSymm`,
  `barrierSigma_posDef`, `hessianMatrix_logBarrier_eq_barrierSigma`, `reducedKKTMatrix`,
  `reducedKKTMatrix_isSymm`, `IsBarrierNewtonStep`, `IsRescaledBarrierNewtonStep`,
  `IsEliminatedBarrierNewtonStep`, `isBarrierNewtonStep_iff_rescaled`,
  `isRescaledBarrierNewtonStep_iff_eliminated`, `isEliminatedBarrierNewtonStep_iff_reduced`,
  `isBarrierNewtonStep_iff_reduced`.

## Formalization Notes

- **Upper-bound dual sign (`-z_u` vs `+z_u`, `appendix.tex` in `arXiv:2201.11926v1`, lines 25, 44,
  61, 64, 72, 89, 92, 100, 120, 136, 145)**:
  With $z_{l_i} = \mu / (x_i - l_i)$ and $z_{u_i} = \mu / (u_i - x_i)$, differentiating
  $-\mu \log(u_i - x_i)$ with respect to $x_i$ yields $+\mu / (u_i - x_i) = +z_{u_i}$ (whereas
  differentiating $-\mu \log(x_i - l_i)$ yields $-z_{l_i}$), so the gradient of
  $\phi_\mu(x) = f(x) + \mathcal{B}_\mu(x, l, u)$ contributes $-z_l + z_u$ rather than
  $-z_l - z_u$. At $n = 1$, $\mu = 1$, $l = (0)$, $u = (2)$, $x = (1)$, we have
  $z_{l,0} = z_{u,0} = 1$ and $\nabla \mathcal{B}_1(1) = 0$, whereas $-z_l - z_u = -2 \ne 0$
  (`exists_gradient_logBarrier_ne_paper_sign`). Correspondingly, in the 4-block Newton system
  (lines 61, 64, 89, 92, 145), the $(1, 4)$ block is $+I$, the $(4, 1)$ block from differentiating
  $(u_i - x_i) z_{u_i} = \mu$ is $-Z_u$, and the upper-bound step recovery is
  $d_k^{z_u} = -z_{u,k} + \mu_j X_u^{-1}\mathbf{1} + X_u^{-1} Z_{u,k} d_k^x$, which eliminates to
  the same positive-definite barrier Hessian $\Sigma_k = X_l^{-1} Z_{l,k} + X_u^{-1} Z_{u,k}$ and
  right-hand side $\nabla f(x_k) + A_k \lambda_k - \mu_j X_l^{-1}\mathbf{1} + \mu_j
  X_u^{-1}\mathbf{1}$ (`isBarrierNewtonStep_iff_reduced`).
- **Equality-constraint Jacobian transpose (`A_k^T λ_k` vs `A_k λ_k`, `appendix.tex` in
  `arXiv:2201.11926v1`, lines 72, 79, 100, 120, 136)**:
  Line 79 defines $A_k := \nabla c(x_k)^T \in \mathbb{R}^{n \times m}$ with columns
  $\nabla c_j(x_k)$, matching the $(1, 2)$ block $A_k$ and $(2, 1)$ block $A_k^T$ in lines 61–62
  and 129–130. In the primal stationarity residual (lines 72, 100, 120, 136), the equality
  multiplier term is therefore $A_k \lambda_k = \sum_j \lambda_{k,j} \nabla c_j(x_k) \in
  \mathbb{R}^n$ rather than $A_k^T \lambda_k$ (`exists_constraintJacobian_transpose_mulVec_ne`).
-/

public section

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2201_11926

/-! ### 1. Log-Barrier Function, Gradient, Hessian, and Boundary Blow-Up -/

section LogBarrier

/-- The interior-point logarithmic barrier function
$\mathcal{B}_\mu(x, l, u) = -\mu \bigl(\sum_i \log(x_i - l_i) + \sum_i \log(u_i - x_i)\bigr)$. -/
noncomputable def logBarrier {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -μ * ((∑ i, Real.log (x i - l i)) + ∑ i, Real.log (u i - x i))

/-- Definitional unfolding of `logBarrier`. -/
theorem logBarrier_def {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ) :
    logBarrier μ l u = fun x ↦ -μ * ((∑ i, Real.log (x i - l i)) + ∑ i, Real.log (u i - x i)) := by
  rfl

@[simp, grind =] theorem logBarrier_apply {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logBarrier μ l u x = -μ * ((∑ i, Real.log (x i - l i)) + ∑ i, Real.log (u i - x i)) := by rfl

/-- The barrier-augmented objective $\phi_\mu(x) = f(x) + \mathcal{B}_\mu(x, l, u)$. -/
noncomputable def barrierObj {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + logBarrier μ l u x

/-- Definitional unfolding of `barrierObj`. -/
theorem barrierObj_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) (l u : Fin n → ℝ) :
    barrierObj f μ l u = fun x ↦ f x + logBarrier μ l u x := by rfl

@[simp, grind =] theorem barrierObj_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    barrierObj f μ l u x = f x + logBarrier μ l u x := by rfl

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma contDiffAt_coord {n : ℕ} {k : WithTop ℕ∞} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiffAt ℝ k (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt

private lemma isOpen_boxInterior {n : ℕ} (l u : Fin n → ℝ) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i, l i < y i ∧ y i < u i} := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | ∀ i, l i < y i ∧ y i < u i} =
      ⋂ i : Fin n, {y : EuclideanSpace ℝ (Fin n) | l i < y i ∧ y i < u i} := by ext y; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `logBarrier μ l u` at every strict box-interior point
`∀ i, l i < x i ∧ x i < u i`. -/
theorem contDiffAt_logBarrier {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    ContDiffAt ℝ ⊤ (logBarrier μ l u) x := by
  have h1 : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i, Real.log (y i - l i)) x :=
    ContDiffAt.sum fun i _ ↦
      ((contDiffAt_coord i x).sub contDiffAt_const).log (sub_pos.mpr (hx i).1).ne'
  have h2 : ContDiffAt ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i, Real.log (u i - y i)) x :=
    ContDiffAt.sum fun i _ ↦
      (contDiffAt_const.sub (contDiffAt_coord i x)).log (sub_pos.mpr (hx i).2).ne'
  exact contDiffAt_const.mul (h1.add h2)

/-- Exact Fréchet derivative of `logBarrier μ l u` at a strict box-interior point. -/
theorem hasFDerivAt_logBarrier {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    HasFDerivAt (logBarrier μ l u)
      (∑ i : Fin n, (-(μ / (x i - l i)) + μ / (u i - x i)) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have hL : ∀ i : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (y i - l i))
      ((x i - l i)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦
    ((hasFDerivAt_coord i x).sub_const (l i)).log (sub_pos.mpr (hx i).1).ne'
  have hU : ∀ i : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (u i - y i))
      ((-(u i - x i)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i ↦ by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ u i - y i)
        (-(EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
      simpa only [zero_sub] using (hasFDerivAt_const (u i) x).fun_sub (hasFDerivAt_coord i x)
    convert hsub.log (sub_pos.mpr (hx i).2).ne' using 1
    ext v; simp [smul_neg, neg_smul]
  have hsumL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i, Real.log (y i - l i))
      (∑ i : Fin n, (x i - l i)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hL i
  have hsumU : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i, Real.log (u i - y i))
      (∑ i : Fin n, (-(u i - x i)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hU i
  have hsum : HasFDerivAt (logBarrier μ l u)
      ((-μ) • (∑ i : Fin n, (x i - l i)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i +
        ∑ i : Fin n, (-(u i - x i)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
    rw [logBarrier_def]; exact (hsumL.fun_add hsumU).const_mul (-μ)
  convert hsum using 1
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  change (∑ i : Fin n, (-(μ / (x i - l i)) + μ / (u i - x i)) * v i) =
    -μ * ((∑ i : Fin n, (x i - l i)⁻¹ * v i) + ∑ i : Fin n, -(u i - x i)⁻¹ * v i)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact Euclidean gradient witness (`HasGradientAt`) for `logBarrier μ l u` at any strict
box-interior point. -/
theorem hasGradientAt_logBarrier {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    HasGradientAt (logBarrier μ l u)
      (WithLp.toLp 2 fun i ↦ -(μ / (x i - l i)) + μ / (u i - x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_logBarrier μ l u hx using 1
  ext v
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    FunLike.coe_sum, Finset.sum_apply]
  simp [dotProduct, mul_comm]

/-- Exact Euclidean gradient formula for `logBarrier μ l u` at a strict box-interior point. -/
theorem gradient_logBarrier {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    ∇ (logBarrier μ l u) x = WithLp.toLp 2 fun i ↦ -(μ / (x i - l i)) + μ / (u i - x i) :=
  (hasGradientAt_logBarrier μ l u hx).gradient

/-- Coordinatewise gradient formula
`(∇ (logBarrier μ l u) x) i = -(μ / (x i - l i)) + μ / (u i - x i)`. -/
theorem gradient_logBarrier_apply {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) (i : Fin n) :
    (∇ (logBarrier μ l u) x) i = -(μ / (x i - l i)) + μ / (u i - x i) := by
  rw [gradient_logBarrier μ l u hx]

/-- Exact Euclidean gradient witness (`HasGradientAt`) for `barrierObj f μ l u`. -/
theorem hasGradientAt_barrierObj {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    {l u : Fin n → ℝ} {x f' : EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt f f' x) (hx : ∀ i, l i < x i ∧ x i < u i) :
    HasGradientAt (barrierObj f μ l u)
      (f' + WithLp.toLp 2 fun i ↦ -(μ / (x i - l i)) + μ / (u i - x i)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).fun_add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_logBarrier μ l u hx))

/-- Exact Euclidean gradient formula for `barrierObj f μ l u`. -/
theorem gradient_barrierObj {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (hx : ∀ i, l i < x i ∧ x i < u i) :
    ∇ (barrierObj f μ l u) x =
      ∇ f x + WithLp.toLp 2 fun i ↦ -(μ / (x i - l i)) + μ / (u i - x i) :=
  (hasGradientAt_barrierObj hf.hasGradientAt hx).gradient

/-- Concrete regular 1D strict box-interior witness ($n = 1$, $m = 0$, $\mu = 1$, $l = (0)$,
$u = (2)$, $x = (1)$) satisfying `(boxNLP 0 0 l u).HasLICQ x`, $z_{l,0} = z_{u,0} = 1$, and
$\nabla \mathcal{B}_1(1) = 0$, whereas $-z_l - z_u$ evaluates to $-2 \ne 0$. -/
theorem exists_gradient_logBarrier_ne_paper_sign :
    ∃ (μ : ℝ) (l u : Fin 1 → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      0 < μ ∧ (∀ i, l i < x i ∧ x i < u i) ∧
      (boxNLP (0 : EuclideanSpace ℝ (Fin 1) → ℝ)
        (0 : EuclideanSpace ℝ (Fin 1) → Fin 0 → ℝ) l u).HasLICQ x ∧
      (fun i ↦ μ / (x i - l i)) 0 = 1 ∧ (fun i ↦ μ / (u i - x i)) 0 = 1 ∧
      ∇ (logBarrier μ l u) x = 0 ∧
      WithLp.toLp 2 (fun i ↦ -(μ / (x i - l i)) - μ / (u i - x i)) ≠ ∇ (logBarrier μ l u) x := by
  let l : Fin 1 → ℝ := ![0]
  let u : Fin 1 → ℝ := ![2]
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hx : ∀ i : Fin 1, l i < x i ∧ x i < u i := fun i ↦ by
    fin_cases i; change (0 : ℝ) < 1 ∧ (1 : ℝ) < 2; norm_num
  let P := boxNLP (0 : EuclideanSpace ℝ (Fin 1) → ℝ) (0 : EuclideanSpace ℝ (Fin 1) → Fin 0 → ℝ) l u
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]
    refine fun _ z hzero _ ↦ ⟨funext fun i ↦ Fin.elim0 i, funext fun j ↦ hzero j fun hj ↦ ?_⟩
    rcases j with j | j <;> rw [P.mem_activeSet_iff] at hj <;>
      [rw [boxNLP_ineqCon_inl] at hj; rw [boxNLP_ineqCon_inr] at hj] <;>
      linarith [(hx j).1, (hx j).2]
  have hgrad : ∇ (logBarrier 1 l u) x = 0 := by
    rw [gradient_logBarrier 1 l u hx]; ext i; fin_cases i
    change -(1 / ((1 : ℝ) - 0)) + 1 / (2 - 1) = 0; norm_num
  refine ⟨1, l, u, x, one_pos, hx, hlicq, by norm_num [l, x], by norm_num [u, x], hgrad,
    fun heq ↦ ?_⟩
  have h0 := congr_fun (congr_arg WithLp.ofLp (heq.trans hgrad)) 0
  change -(1 / ((1 : ℝ) - 0)) - 1 / (2 - 1) = 0 at h0; norm_num at h0

/-- Exact diagonal Hessian matrix of `logBarrier μ l u` at any strict box-interior point:
$\nabla_{xx}^2 \mathcal{B}_\mu(x, l, u) = \mathrm{diag}\bigl(\frac{\mu}{(x_i - l_i)^2} +
\frac{\mu}{(u_i - x_i)^2}\bigr)$. -/
theorem hessianMatrix_logBarrier {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    hessianMatrix (logBarrier μ l u) x =
      Matrix.diagonal fun i ↦ μ / (x i - l i) ^ 2 + μ / (u i - x i) ^ 2 := by
  have hev : fderiv ℝ (logBarrier μ l u) =ᶠ[𝓝 x]
      fun y ↦ ∑ i : Fin n, (-(μ / (y i - l i)) + μ / (u i - y i)) •
        EuclideanSpace.proj (𝕜 := ℝ) i := by
    filter_upwards [(isOpen_boxInterior l u).mem_nhds hx] with y hy
    exact (hasFDerivAt_logBarrier μ l u hy).fderiv
  have hd_term : ∀ i : Fin n, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (-(μ / (y i - l i)) + μ / (u i - y i)) • EuclideanSpace.proj (𝕜 := ℝ) i)
      (((μ / (x i - l i) ^ 2 + μ / (u i - x i) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) i)) x := fun i ↦ by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i - l i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x := (hasFDerivAt_coord i x).sub_const (l i)
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ u i - y i)
        (-(EuclideanSpace.proj (𝕜 := ℝ) i)) x := by
      simpa only [zero_sub] using (hasFDerivAt_const (u i) x).fun_sub (hasFDerivAt_coord i x)
    have hinv_fun : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ)
        (g' : StrongDual ℝ (EuclideanSpace ℝ (Fin n))),
        HasFDerivAt g g' x → g x ≠ 0 → HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
      fun _ _ hg hgx ↦ (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
    have hinv1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -(μ / (y i - l i)))
        ((μ / (x i - l i) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      convert (hinv_fun _ _ h1 (sub_pos.mpr (hx i).1).ne').const_mul (-μ) using 1
      · ext y; simp [div_eq_mul_inv]
      · ext v; simp [div_eq_mul_inv]; ring
    have hinv2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ μ / (u i - y i))
        ((μ / (u i - x i) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
      convert (hinv_fun _ _ h2 (sub_pos.mpr (hx i).2).ne').const_mul μ using 1
      · ext y; simp [div_eq_mul_inv]
      · ext v; simp [div_eq_mul_inv]; ring
    convert (hinv1.fun_add hinv2).smul_const (EuclideanSpace.proj (𝕜 := ℝ) i) using 1
    ext v w; simp [add_mul]
  have hf2 : fderiv ℝ (fderiv ℝ (logBarrier μ l u)) x =
      ∑ i : Fin n, ((μ / (x i - l i) ^ 2 + μ / (u i - x i) ^ 2) •
        EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i) := by
    rw [hev.fderiv_eq]; exact (HasFDerivAt.fun_sum fun i _ ↦ hd_term i).fderiv
  ext j k
  rw [hessianMatrix_apply, hf2]
  simp only [Matrix.diagonal_apply, FunLike.coe_sum, Finset.sum_apply]
  change (∑ i : Fin n, (μ / (x i - l i) ^ 2 + μ / (u i - x i) ^ 2) *
      (EuclideanSpace.single j (1 : ℝ)) i * (EuclideanSpace.single k (1 : ℝ)) i) =
    if j = k then μ / (x j - l j) ^ 2 + μ / (u j - x j) ^ 2 else 0
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hij : i = j
      · subst hij; simp [Ne.symm hjk]
      · simp [hij]

/-- The Hessian matrix of `logBarrier μ l u` is symmetric at every strict box-interior point. -/
theorem hessianMatrix_logBarrier_isSymm {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    (hessianMatrix (logBarrier μ l u) x).IsSymm := by
  rw [hessianMatrix_logBarrier μ l u hx]; exact Matrix.isSymm_diagonal _

/-- For `0 < μ`, the Hessian matrix of `logBarrier μ l u` is positive definite at every strict
box-interior point. -/
theorem hessianMatrix_logBarrier_posDef {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    (hessianMatrix (logBarrier μ l u) x).PosDef := by
  rw [hessianMatrix_logBarrier μ l u hx, Matrix.posDef_diagonal_iff]
  intro i
  have h1 : 0 < (x i - l i) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hx i).1)
  have h2 : 0 < (u i - x i) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hx i).2)
  positivity

/-- Additive Hessian decomposition for `barrierObj f μ l u` at a strict box-interior point where
`f` is $C^2$. -/
theorem hessianMatrix_barrierObj {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hx : ∀ i, l i < x i ∧ x i < u i) :
    hessianMatrix (barrierObj f μ l u) x =
      hessianMatrix f x + hessianMatrix (logBarrier μ l u) x := by
  have hf_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hb_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (logBarrier μ l u) y := by
    filter_upwards [(isOpen_boxInterior l u).mem_nhds hx] with y hy
    exact (contDiffAt_logBarrier μ l u hy).differentiableAt (by simp)
  have hev : fderiv ℝ (barrierObj f μ l u) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y + fderiv ℝ (logBarrier μ l u) y := by
    filter_upwards [hf_diff, hb_diff] with y hyf hyb
    exact (hyf.hasFDerivAt.add hyb.hasFDerivAt).fderiv
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hb2 : DifferentiableAt ℝ (fderiv ℝ (logBarrier μ l u)) x :=
    ((contDiffAt_logBarrier μ l u hx).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero
  have hsum2 : fderiv ℝ (fderiv ℝ (barrierObj f μ l u)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ (logBarrier μ l u)) x := by
    rw [hev.fderiv_eq]; exact (hf2.hasFDerivAt.add hb2.hasFDerivAt).fderiv
  ext j k; simp only [hessianMatrix_apply, hsum2, add_apply, Matrix.add_apply]

private lemma logBarrier_update_eq {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fun t : ℝ ↦ logBarrier μ l u (WithLp.toLp 2 (Function.update x.ofLp i t))) =
      fun t : ℝ ↦ (-μ) * ((Real.log (t - l i) + Real.log (u i - t)) +
        ((∑ j ∈ Finset.univ.erase i, Real.log (x j - l j)) +
          ∑ j ∈ Finset.univ.erase i, Real.log (u j - x j))) := by
  ext t; rw [logBarrier_apply]
  have hsum1 : (∑ j : Fin n, Real.log ((WithLp.toLp 2 (Function.update x.ofLp i t)) j - l j)) =
      Real.log (t - l i) + ∑ j ∈ Finset.univ.erase i, Real.log (x j - l j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · change Real.log (Function.update x.ofLp i t i - l i) = Real.log (t - l i)
      rw [Function.update_self]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      change Real.log (Function.update x.ofLp i t j - l j) = Real.log (x j - l j)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsum2 : (∑ j : Fin n, Real.log (u j - (WithLp.toLp 2 (Function.update x.ofLp i t)) j)) =
      Real.log (u i - t) + ∑ j ∈ Finset.univ.erase i, Real.log (u j - x j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · change Real.log (u i - Function.update x.ofLp i t i) = Real.log (u i - t)
      rw [Function.update_self]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      change Real.log (u j - Function.update x.ofLp i t j) = Real.log (u j - x j)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum1, hsum2]; ring

/-- Single-coordinate blow-up of `logBarrier μ l u` as coordinate `i` approaches `l i`
from above. -/
theorem tendsto_logBarrier_atTop_left {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (hi : l i < u i) :
    Tendsto (fun t ↦ logBarrier μ l u (WithLp.toLp 2 (Function.update x.ofLp i t)))
      (𝓝[>] (l i)) atTop := by
  have ht_sub : Tendsto (fun t : ℝ ↦ t - l i) (𝓝[>] (l i)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht⟩
    have hcont : Continuous (fun t : ℝ ↦ t - l i) := continuous_id.sub continuous_const
    simpa using (hcont.tendsto (l i)).mono_left nhdsWithin_le_nhds
  have hlog_l : Tendsto (fun t : ℝ ↦ Real.log (t - l i)) (𝓝[>] (l i)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ht_sub
  have hlog_u : Tendsto (fun t : ℝ ↦ Real.log (u i - t)) (𝓝[>] (l i))
      (𝓝 (Real.log (u i - l i))) :=
    ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).log
      (sub_pos.mpr hi).ne'
  rw [logBarrier_update_eq]
  exact (tendsto_const_nhds (x := -μ)).neg_mul_atBot (neg_lt_zero.mpr hμ)
    ((hlog_l.atBot_add hlog_u).atBot_add tendsto_const_nhds)

/-- Single-coordinate blow-up of `logBarrier μ l u` as coordinate `i` approaches `u i`
from below. -/
theorem tendsto_logBarrier_atTop_right {n : ℕ} {μ : ℝ} (hμ : 0 < μ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (hi : l i < u i) :
    Tendsto (fun t ↦ logBarrier μ l u (WithLp.toLp 2 (Function.update x.ofLp i t)))
      (𝓝[<] (u i)) atTop := by
  have ht_sub : Tendsto (fun t : ℝ ↦ u i - t) (𝓝[<] (u i)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht⟩
    have hcont : Continuous (fun t : ℝ ↦ u i - t) := continuous_const.sub continuous_id
    simpa using (hcont.tendsto (u i)).mono_left nhdsWithin_le_nhds
  have hlog_u : Tendsto (fun t : ℝ ↦ Real.log (u i - t)) (𝓝[<] (u i)) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ht_sub
  have hlog_l : Tendsto (fun t : ℝ ↦ Real.log (t - l i)) (𝓝[<] (u i))
      (𝓝 (Real.log (u i - l i))) :=
    ((continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).log
      (sub_pos.mpr hi).ne'
  rw [logBarrier_update_eq]
  exact (tendsto_const_nhds (x := -μ)).neg_mul_atBot (neg_lt_zero.mpr hμ)
    ((hlog_l.add_atBot hlog_u).atBot_add tendsto_const_nhds)

end LogBarrier

/-! ### 2. Primal-Dual Barrier KKT System and Schur-Complement Reduction -/

section BarrierKKT

/-- Matrix form of the perturbed complementarity identity:
`(diag xl * diag zl) *ᵥ 1 - μ • 1 = 0` holds if and only if `∀ i, xl i * zl i = μ`. -/
theorem diagonal_mul_diagonal_mulVec_ones_sub_smul_eq_zero_iff {n : ℕ}
    (xl zl : Fin n → ℝ) (μ : ℝ) :
    (Matrix.diagonal xl * Matrix.diagonal zl) *ᵥ (1 : Fin n → ℝ) - μ • (1 : Fin n → ℝ) = 0 ↔
      ∀ i, xl i * zl i = μ := by
  rw [Matrix.diagonal_mul_diagonal, sub_eq_zero, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, Pi.one_apply, mul_one, smul_eq_mul, mul_one]

/-- First-order primal-dual KKT conditions of the log-barrier subproblem: stationarity
`∇ f x + ∑ j, lam j • ∇ (y ↦ c y j) x - WithLp.toLp 2 zl + WithLp.toLp 2 zu = 0`, equality
feasibility `c x = 0`, perturbed complementarity `(x i - l i) * zl i = μ` and
`(u i - x i) * zu i = μ`, strict box interiority `l i < x i < u i`, and positive duals
`0 < zl i`, `0 < zu i`. -/
def IsBarrierKKTPoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zl zu : Fin n → ℝ) : Prop :=
  (∇ f x + (∑ j, lam j • ∇ (fun y ↦ c y j) x) - WithLp.toLp 2 zl + WithLp.toLp 2 zu = 0) ∧
  (∀ j, c x j = 0) ∧ (∀ i, (x i - l i) * zl i = μ) ∧ (∀ i, (u i - x i) * zu i = μ) ∧
  (∀ i, l i < x i ∧ x i < u i) ∧ (∀ i, 0 < zl i ∧ 0 < zu i)

/-- Definitional unfolding of `IsBarrierKKTPoint`. -/
theorem isBarrierKKTPoint_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zl zu : Fin n → ℝ) :
    IsBarrierKKTPoint f c μ l u x lam zl zu =
      ((∇ f x + (∑ j, lam j • ∇ (fun y ↦ c y j) x) - WithLp.toLp 2 zl + WithLp.toLp 2 zu = 0) ∧
      (∀ j, c x j = 0) ∧ (∀ i, (x i - l i) * zl i = μ) ∧ (∀ i, (u i - x i) * zu i = μ) ∧
      (∀ i, l i < x i ∧ x i < u i) ∧ (∀ i, 0 < zl i ∧ 0 < zu i)) := by rfl

@[simp, grind =] theorem isBarrierKKTPoint_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (μ : ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zl zu : Fin n → ℝ) :
    IsBarrierKKTPoint f c μ l u x lam zl zu ↔
      (∇ f x + (∑ j, lam j • ∇ (fun y ↦ c y j) x) - WithLp.toLp 2 zl + WithLp.toLp 2 zu = 0) ∧
      (∀ j, c x j = 0) ∧ (∀ i, (x i - l i) * zl i = μ) ∧ (∀ i, (u i - x i) * zu i = μ) ∧
      (∀ i, l i < x i ∧ x i < u i) ∧ (∀ i, 0 < zl i ∧ 0 < zu i) := by exact Iff.rfl

/-- For `0 < μ`, the weak inequality bounds `l ≤ x ≤ u`, `0 ≤ zl`, `0 ≤ zu` together with perturbed
complementarity `(x i - l i) * zl i = μ` and `(u i - x i) * zu i = μ` automatically force strict
box interiority and strict dual positivity. -/
theorem isBarrierKKTPoint_of_le {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {μ : ℝ} (hμ : 0 < μ) {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {zl zu : Fin n → ℝ}
    (hstat : ∇ f x + (∑ j, lam j • ∇ (fun y ↦ c y j) x) -
      WithLp.toLp 2 zl + WithLp.toLp 2 zu = 0)
    (heq : ∀ j, c x j = 0) (hcl : ∀ i, (x i - l i) * zl i = μ)
    (hcu : ∀ i, (u i - x i) * zu i = μ) (hbox : ∀ i, l i ≤ x i ∧ x i ≤ u i)
    (hdual : ∀ i, 0 ≤ zl i ∧ 0 ≤ zu i) :
    IsBarrierKKTPoint f c μ l u x lam zl zu := by
  rw [isBarrierKKTPoint_iff]
  refine ⟨hstat, heq, hcl, hcu, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_ne (hbox i).1 fun he ↦ hμ.ne (by rw [← hcl i, sub_eq_zero.mpr he.symm]; ring)
  · exact lt_of_le_of_ne (hbox i).2 fun he ↦ hμ.ne (by rw [← hcu i, sub_eq_zero.mpr he.symm]; ring)
  · exact lt_of_le_of_ne (hdual i).1 fun he ↦ hμ.ne (by rw [← hcl i, ← he, mul_zero])
  · exact lt_of_le_of_ne (hdual i).2 fun he ↦ hμ.ne (by rw [← hcu i, ← he, mul_zero])

/-- For `0 < μ` and `f` differentiable at `x`, `IsBarrierKKTPoint` is equivalent to stationarity
of `barrierObj f μ l u` plus equality feasibility, strict box interiority, and the central-path
multiplier formulas `zl i = μ / (x i - l i)` and `zu i = μ / (u i - x i)`. -/
theorem isBarrierKKTPoint_iff_gradient_barrierObj {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (lam : Fin m → ℝ) (zl zu : Fin n → ℝ) (hf : DifferentiableAt ℝ f x) :
    IsBarrierKKTPoint f c μ l u x lam zl zu ↔
      (∇ (barrierObj f μ l u) x + ∑ j, lam j • ∇ (fun y ↦ c y j) x = 0) ∧
      (∀ j, c x j = 0) ∧ (∀ i, l i < x i ∧ x i < u i) ∧
      zl = (fun i ↦ μ / (x i - l i)) ∧ zu = (fun i ↦ μ / (u i - x i)) := by
  constructor
  · intro hkkt
    obtain ⟨hstat, heq, hcl, hcu, hbox, _⟩ := (isBarrierKKTPoint_iff ..).mp hkkt
    have hzl : zl = fun i ↦ μ / (x i - l i) := funext fun i ↦
      eq_div_of_mul_eq (sub_pos.mpr (hbox i).1).ne' (by linarith [hcl i])
    have hzu : zu = fun i ↦ μ / (u i - x i) := funext fun i ↦
      eq_div_of_mul_eq (sub_pos.mpr (hbox i).2).ne' (by linarith [hcu i])
    refine ⟨?_, heq, hbox, hzl, hzu⟩
    rw [gradient_barrierObj f μ l u hf hbox]
    have hdual_eq : (WithLp.toLp 2 fun i ↦ -(μ / (x i - l i)) + μ / (u i - x i)) =
        -WithLp.toLp 2 zl + WithLp.toLp 2 zu := by ext i; simp [hzl, hzu]
    rw [hdual_eq]; ext i
    have hsi := congr_fun (congr_arg WithLp.ofLp hstat) i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hsi ⊢; linarith
  · rintro ⟨hstat, heq, hbox, rfl, rfl⟩
    rw [isBarrierKKTPoint_iff]; rw [gradient_barrierObj f μ l u hf hbox] at hstat
    refine ⟨?_, heq, fun i ↦ mul_div_cancel₀ μ (sub_pos.mpr (hbox i).1).ne',
      fun i ↦ mul_div_cancel₀ μ (sub_pos.mpr (hbox i).2).ne', hbox,
      fun i ↦ ⟨div_pos hμ (sub_pos.mpr (hbox i).1), div_pos hμ (sub_pos.mpr (hbox i).2)⟩⟩
    have hdual_eq : (WithLp.toLp 2 fun i ↦ -(μ / (x i - l i)) + μ / (u i - x i)) =
        -(WithLp.toLp 2 fun i ↦ μ / (x i - l i)) + WithLp.toLp 2 fun i ↦ μ / (u i - x i) := by
      ext i; simp
    rw [hdual_eq] at hstat; ext i
    have hsi := congr_fun (congr_arg WithLp.ofLp hstat) i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.zero_apply] at hsi ⊢; linarith

/-- Concrete regular 2D box-NLP witness ($n = m = 2$, $f(y) = 0$, $c(y) = (y_1, 2 y_0)$,
$l = (-1, -1)$, $u = (1, 1)$ at $x = 0$ with $\lambda = (1, 0)$) for the column-gradient matrix
$A_{i,j} = (\nabla c_j(x))_i$, satisfying $C^2$ smoothness, strict box interiority, equality
feasibility, and `(boxNLP f c l u).HasLICQ x`, while `¬ A.IsSymm`,
`WithLp.toLp 2 (A *ᵥ lam) = ∑ j, lam j • ∇ (fun y ↦ c y j) x`, and `Aᵀ *ᵥ lam ≠ A *ᵥ lam`. -/
theorem exists_constraintJacobian_transpose_mulVec_ne :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (l u : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 2 → ℝ),
      ContDiff ℝ 2 f ∧ (∀ j, ContDiff ℝ 2 (fun y ↦ c y j)) ∧
      (∀ i, l i < x i ∧ x i < u i) ∧ (∀ j, c x j = 0) ∧
      (boxNLP f c l u).HasLICQ x ∧
      (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (∇ (fun y ↦ c y j) x) i
      ¬ A.IsSymm ∧ WithLp.toLp 2 (A *ᵥ lam) = (∑ j, lam j • ∇ (fun y ↦ c y j) x) ∧
        Aᵀ *ᵥ lam ≠ A *ᵥ lam) := by
  let c : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun y j ↦ if j = 0 then y 1 else 2 * y 0
  let lam : Fin 2 → ℝ := ![1, 0]
  have hc_cd : ∀ j, ContDiff ℝ 2 (fun y ↦ c y j) := fun j ↦ by
    fin_cases j <;> [exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff;
      exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff]
  have hx : ∀ i : Fin 2, (-1 : ℝ) < (0 : EuclideanSpace ℝ (Fin 2)) i ∧
      (0 : EuclideanSpace ℝ (Fin 2)) i < 1 := fun i ↦ by fin_cases i <;> norm_num
  have hcx : ∀ j : Fin 2, c 0 j = 0 := fun j ↦ by fin_cases j <;> simp [c]
  have hd0 : HasFDerivAt (fun y ↦ c y 0) (EuclideanSpace.proj (𝕜 := ℝ) 1) 0 := hasFDerivAt_coord 1 0
  have hd1 : HasFDerivAt (fun y ↦ c y 1) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) 0 :=
    (hasFDerivAt_coord 0 0).const_mul 2
  have hg0 : HasGradientAt (fun y ↦ c y 0) (EuclideanSpace.single 1 (1 : ℝ)) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hd0 using 1
    ext v; simp [EuclideanSpace.inner_single_left]
  have hg1 : HasGradientAt (fun y ↦ c y 1) ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]; convert hd1 using 1
    ext v; simp [EuclideanSpace.inner_single_left]
  let P := boxNLP (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) c (fun _ ↦ -1) (fun _ ↦ 1)
  have hlicq : P.HasLICQ 0 := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero 0]
    intro μ z hzero hsum
    have hz : z = 0 := funext fun j ↦ hzero j fun hj ↦ by
      rcases j with j | j <;> rw [P.mem_activeSet_iff] at hj <;>
        [rw [boxNLP_ineqCon_inl] at hj; rw [boxNLP_ineqCon_inr] at hj] <;>
        linarith [(hx j).1, (hx j).2]
    simp only [hz, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hsum
    rw [Fin.sum_univ_two, funext (boxNLP_eqCon _ c _ _ 0),
      funext (boxNLP_eqCon _ c _ _ 1), hd0.fderiv, hd1.fderiv] at hsum
    have hμ0 : μ 0 = 0 := by
      simpa using congr_arg (fun L ↦ L (EuclideanSpace.single 1 (1 : ℝ))) hsum
    have hμ1 : μ 1 = 0 := by
      have h := congr_arg (fun L ↦ L (EuclideanSpace.single 0 (1 : ℝ))) hsum; simp at h; linarith
    exact ⟨funext fun j ↦ by fin_cases j <;> [exact hμ0; exact hμ1], hz⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (∇ (fun y ↦ c y j) 0) i
  have hnot_symm : ¬ A.IsSymm := fun hs ↦ by
    have h01 := congr_fun (congr_fun hs.eq 0) 1
    simp [Matrix.transpose_apply, A, hg0.gradient, hg1.gradient] at h01
  have hmul : WithLp.toLp 2 (A *ᵥ lam) = ∑ j, lam j • ∇ (fun y ↦ c y j) 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hne : Aᵀ *ᵥ lam ≠ A *ᵥ lam := fun heq ↦ by
    have h1 := congr_fun heq 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, hg0.gradient, hg1.gradient, lam] at h1
  exact ⟨fun _ ↦ 0, c, fun _ ↦ -1, fun _ ↦ 1, 0, lam, contDiff_const, hc_cd, hx, hcx, hlicq,
    hnot_symm, hmul, hne⟩

/-- The diagonal barrier Hessian matrix $\Sigma = X_l^{-1} Z_l + X_u^{-1} Z_u$. -/
noncomputable def barrierSigma {n : ℕ} (xl xu zl zu : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ zl i / xl i + zu i / xu i

/-- Definitional unfolding of `barrierSigma`. -/
theorem barrierSigma_def {n : ℕ} (xl xu zl zu : Fin n → ℝ) :
    barrierSigma xl xu zl zu = Matrix.diagonal fun i ↦ zl i / xl i + zu i / xu i := by rfl

@[simp, grind =] theorem barrierSigma_apply {n : ℕ} (xl xu zl zu : Fin n → ℝ) (i j : Fin n) :
    barrierSigma xl xu zl zu i j = if i = j then zl i / xl i + zu i / xu i else 0 := by
  rw [barrierSigma_def, Matrix.diagonal_apply]

/-- `barrierSigma xl xu zl zu` is symmetric. -/
theorem barrierSigma_isSymm {n : ℕ} (xl xu zl zu : Fin n → ℝ) :
    (barrierSigma xl xu zl zu).IsSymm := by rw [barrierSigma_def]; exact Matrix.isSymm_diagonal _

/-- On the strict primal-dual interior (`0 < xl i`, `0 < xu i`, `0 < zl i`, `0 < zu i`),
`barrierSigma xl xu zl zu` is positive definite. -/
theorem barrierSigma_posDef {n : ℕ} {xl xu zl zu : Fin n → ℝ}
    (hpos : ∀ i, 0 < xl i ∧ 0 < xu i ∧ 0 < zl i ∧ 0 < zu i) :
    (barrierSigma xl xu zl zu).PosDef := by
  rw [barrierSigma_def, Matrix.posDef_diagonal_iff]
  intro i; obtain ⟨hxl, hxu, hzl, hzu⟩ := hpos i; positivity

/-- On the central path `zl i = μ / (x i - l i)`, `zu i = μ / (u i - x i)`, `barrierSigma` agrees
exactly with `hessianMatrix (logBarrier μ l u) x`. -/
theorem hessianMatrix_logBarrier_eq_barrierSigma {n : ℕ} (μ : ℝ) (l u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, l i < x i ∧ x i < u i) :
    hessianMatrix (logBarrier μ l u) x =
      barrierSigma (fun i ↦ x i - l i) (fun i ↦ u i - x i)
        (fun i ↦ μ / (x i - l i)) (fun i ↦ μ / (u i - x i)) := by
  rw [hessianMatrix_logBarrier μ l u hx, barrierSigma_def]
  congr 1; funext i; rw [div_div, div_div, sq, sq]

/-- The reduced symmetric $2 \times 2$ block KKT matrix
$\begin{bmatrix} W + \Sigma & A \\ A^T & 0 \end{bmatrix}$. -/
def reducedKKTMatrix {n m : ℕ} (W Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (W + Sigma) A Aᵀ 0

/-- Definitional unfolding of `reducedKKTMatrix`. -/
theorem reducedKKTMatrix_def {n m : ℕ} (W Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    reducedKKTMatrix W Sigma A = Matrix.fromBlocks (W + Sigma) A Aᵀ 0 := by rfl

@[simp, grind =] theorem reducedKKTMatrix_apply₁₁ {n m : ℕ} (W Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    reducedKKTMatrix W Sigma A (Sum.inl i) (Sum.inl j) = (W + Sigma) i j := by rfl

@[simp, grind =] theorem reducedKKTMatrix_apply₁₂ {n m : ℕ} (W Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    reducedKKTMatrix W Sigma A (Sum.inl i) (Sum.inr j) = A i j := by rfl

@[simp, grind =] theorem reducedKKTMatrix_apply₂₁ {n m : ℕ} (W Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    reducedKKTMatrix W Sigma A (Sum.inr i) (Sum.inl j) = Aᵀ i j := by rfl

@[simp, grind =] theorem reducedKKTMatrix_apply₂₂ {n m : ℕ} (W Sigma : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    reducedKKTMatrix W Sigma A (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- If `W` is symmetric, then `reducedKKTMatrix W (barrierSigma xl xu zl zu) A` is symmetric. -/
theorem reducedKKTMatrix_isSymm {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (xl xu zl zu : Fin n → ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    (reducedKKTMatrix W (barrierSigma xl xu zl zu) A).IsSymm := by
  rw [reducedKKTMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    (hW.add (barrierSigma_isSymm xl xu zl zu)).eq, Matrix.transpose_transpose,
    Matrix.transpose_zero]

/-- The 4-block primal-dual Newton linear system for the log-barrier subproblem:
1. `W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)`
2. `Aᵀ *ᵥ dx = -cval`
3. `zl * dx + xl * dzl = -(xl * zl - fun _ ↦ μ)`
4. `-zu * dx + xu * dzu = -(xu * zu - fun _ ↦ μ)` -/
def IsBarrierNewtonStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) : Prop :=
  (W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)) ∧ (Aᵀ *ᵥ dx = -cval) ∧
  (∀ i, zl i * dx i + xl i * dzl i = -(xl i * zl i - μ)) ∧
  (∀ i, -zu i * dx i + xu i * dzu i = -(xu i * zu i - μ))

/-- Definitional unfolding of `IsBarrierNewtonStep`. -/
theorem isBarrierNewtonStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu =
      ((W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)) ∧ (Aᵀ *ᵥ dx = -cval) ∧
      (∀ i, zl i * dx i + xl i * dzl i = -(xl i * zl i - μ)) ∧
      (∀ i, -zu i * dx i + xu i * dzu i = -(xu i * zu i - μ))) := by rfl

@[simp, grind =] theorem isBarrierNewtonStep_iff {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu ↔
      (W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)) ∧ (Aᵀ *ᵥ dx = -cval) ∧
      (∀ i, zl i * dx i + xl i * dzl i = -(xl i * zl i - μ)) ∧
      (∀ i, -zu i * dx i + xu i * dzu i = -(xu i * zu i - μ)) := by exact Iff.rfl

/-- Diagonal-rescaled 4-block primal-dual Newton system obtained by multiplying the third and
fourth rows of `IsBarrierNewtonStep` by $X_l^{-1}$ and $X_u^{-1}$ (`appendix.tex`, lines 88–104):
1. `W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)`
2. `Aᵀ *ᵥ dx = -cval`
3. `(zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)`
4. `-(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i)` -/
def IsRescaledBarrierNewtonStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) : Prop :=
  (W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)) ∧ (Aᵀ *ᵥ dx = -cval) ∧
  (∀ i, (zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)) ∧
  (∀ i, -(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i))

/-- Definitional unfolding of `IsRescaledBarrierNewtonStep`. -/
theorem isRescaledBarrierNewtonStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsRescaledBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu =
      ((W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)) ∧ (Aᵀ *ᵥ dx = -cval) ∧
      (∀ i, (zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)) ∧
      (∀ i, -(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i))) := by rfl

@[simp, grind =] theorem isRescaledBarrierNewtonStep_iff {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsRescaledBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu ↔
      (W *ᵥ dx + A *ᵥ dlam - dzl + dzu = -(g + A *ᵥ lam - zl + zu)) ∧ (Aᵀ *ᵥ dx = -cval) ∧
      (∀ i, (zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)) ∧
      (∀ i, -(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i)) := by exact Iff.rfl

/-- Row-eliminated 4-block primal-dual Newton system obtained from `IsRescaledBarrierNewtonStep`
by eliminating `-dzl + dzu` from the first block row (`appendix.tex`, lines 108–126):
1. `(W + barrierSigma xl xu zl zu) *ᵥ dx + A *ᵥ dlam = -(g + A *ᵥ lam - μ / xl + μ / xu)`
2. `Aᵀ *ᵥ dx = -cval`
3. `(zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)`
4. `-(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i)` -/
def IsEliminatedBarrierNewtonStep {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) : Prop :=
  ((W + barrierSigma xl xu zl zu) *ᵥ dx + A *ᵥ dlam =
    -(g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i))) ∧ (Aᵀ *ᵥ dx = -cval) ∧
  (∀ i, (zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)) ∧
  (∀ i, -(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i))

/-- Definitional unfolding of `IsEliminatedBarrierNewtonStep`. -/
theorem isEliminatedBarrierNewtonStep_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsEliminatedBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu =
      (((W + barrierSigma xl xu zl zu) *ᵥ dx + A *ᵥ dlam =
        -(g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i))) ∧ (Aᵀ *ᵥ dx = -cval) ∧
      (∀ i, (zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)) ∧
      (∀ i, -(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i))) := by rfl

@[simp, grind =] theorem isEliminatedBarrierNewtonStep_iff {n m : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsEliminatedBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu ↔
      ((W + barrierSigma xl xu zl zu) *ᵥ dx + A *ᵥ dlam =
        -(g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i))) ∧ (Aᵀ *ᵥ dx = -cval) ∧
      (∀ i, (zl i / xl i) * dx i + dzl i = -(zl i - μ / xl i)) ∧
      (∀ i, -(zu i / xu i) * dx i + dzu i = -(zu i - μ / xu i)) := by exact Iff.rfl

/-- Whenever `∀ i, xl i ≠ 0 ∧ xu i ≠ 0`, `IsBarrierNewtonStep` is equivalent to the
diagonal-rescaled 4-block system `IsRescaledBarrierNewtonStep`. -/
theorem isBarrierNewtonStep_iff_rescaled {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) {xl xu : Fin n → ℝ} (hxlu : ∀ i, xl i ≠ 0 ∧ xu i ≠ 0)
    (zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu ↔
      IsRescaledBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu := by
  rw [isBarrierNewtonStep_iff, isRescaledBarrierNewtonStep_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
  · have hx : xl i ≠ 0 := (hxlu i).1
    exact ⟨fun h ↦ by field_simp [hx]; linarith, fun h ↦ by field_simp [hx] at h; linarith⟩
  · have hx : xu i ≠ 0 := (hxlu i).2
    exact ⟨fun h ↦ by field_simp [hx]; linarith, fun h ↦ by field_simp [hx] at h; linarith⟩

/-- Row elimination of `-dzl + dzu` from the first block row establishes an unconditional
equivalence between `IsRescaledBarrierNewtonStep` and `IsEliminatedBarrierNewtonStep`. -/
theorem isRescaledBarrierNewtonStep_iff_eliminated {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsRescaledBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu ↔
      IsEliminatedBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu := by
  rw [isRescaledBarrierNewtonStep_iff, isEliminatedBarrierNewtonStep_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, h4⟩
    ext i; have h1i := congr_fun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.add_mulVec,
      barrierSigma_def, Matrix.mulVec_diagonal] at h1i ⊢
    linarith [h3 i, h4 i]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, h3, h4⟩
    ext i; have h1i := congr_fun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Matrix.add_mulVec,
      barrierSigma_def, Matrix.mulVec_diagonal] at h1i ⊢
    linarith [h3 i, h4 i]

/-- `IsEliminatedBarrierNewtonStep` is equivalent to the reduced symmetric $2 \times 2$ block KKT
system together with the explicit `(dzl, dzu)` recovery formulas. -/
theorem isEliminatedBarrierNewtonStep_iff_reduced {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (xl xu zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsEliminatedBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu ↔
      (reducedKKTMatrix W (barrierSigma xl xu zl zu) A *ᵥ Sum.elim dx dlam =
        -Sum.elim (g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i)) cval) ∧
      (∀ i, dzl i = -zl i + μ / xl i - (zl i / xl i) * dx i) ∧
      (∀ i, dzu i = -zu i + μ / xu i + (zu i / xu i) * dx i) := by
  have hblock : (reducedKKTMatrix W (barrierSigma xl xu zl zu) A *ᵥ Sum.elim dx dlam =
        -Sum.elim (g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i)) cval) ↔
      ((W + barrierSigma xl xu zl zu) *ᵥ dx + A *ᵥ dlam =
        -(g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i))) ∧ (Aᵀ *ᵥ dx = -cval) := by
    rw [reducedKKTMatrix_def, Matrix.fromBlocks_mulVec]
    have hinl : Sum.elim dx dlam ∘ Sum.inl = dx := rfl
    have hinr : Sum.elim dx dlam ∘ Sum.inr = dlam := rfl
    rw [hinl, hinr, Matrix.zero_mulVec, add_zero]
    have hneg : -Sum.elim (g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i)) cval =
        Sum.elim (-(g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i))) (-cval) := by
      ext (i | j) <;> rfl
    rw [hneg]
    exact ⟨fun heq ↦ ⟨funext fun i ↦ congr_fun heq (Sum.inl i),
      funext fun j ↦ congr_fun heq (Sum.inr j)⟩,
      fun ⟨h1, h2⟩ ↦ by ext (i | j) <;> [exact congr_fun h1 i; exact congr_fun h2 j]⟩
  rw [isEliminatedBarrierNewtonStep_iff, ← and_assoc, ← hblock]
  exact and_congr_right fun _ ↦ and_congr
    (forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    (forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- **Schur-complement elimination**: whenever `∀ i, xl i ≠ 0 ∧ xu i ≠ 0`, a direction
`(dx, dlam, dzl, dzu)` solves the 4-block primal-dual Newton system `IsBarrierNewtonStep` if and
only if `(dx, dlam)` solves the reduced symmetric $2 \times 2$ block system with
`reducedKKTMatrix W (barrierSigma xl xu zl zu) A` and `(dzl, dzu)` are given by the explicit
recovery formulas. -/
theorem isBarrierNewtonStep_iff_reduced {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) {xl xu : Fin n → ℝ} (hxlu : ∀ i, xl i ≠ 0 ∧ xu i ≠ 0)
    (zl zu g : Fin n → ℝ) (lam cval : Fin m → ℝ) (μ : ℝ)
    (dx : Fin n → ℝ) (dlam : Fin m → ℝ) (dzl dzu : Fin n → ℝ) :
    IsBarrierNewtonStep W A xl xu zl zu g lam cval μ dx dlam dzl dzu ↔
      (reducedKKTMatrix W (barrierSigma xl xu zl zu) A *ᵥ Sum.elim dx dlam =
        -Sum.elim (g + A *ᵥ lam - (fun i ↦ μ / xl i) + (fun i ↦ μ / xu i)) cval) ∧
      (∀ i, dzl i = -zl i + μ / xl i - (zl i / xl i) * dx i) ∧
      (∀ i, dzu i = -zu i + μ / xu i + (zu i / xu i) * dx i) :=
  (isBarrierNewtonStep_iff_rescaled W A hxlu zl zu g lam cval μ dx dlam dzl dzu).trans
    ((isRescaledBarrierNewtonStep_iff_eliminated W A xl xu zl zu g lam cval μ dx dlam dzl
      dzu).trans (isEliminatedBarrierNewtonStep_iff_reduced W A xl xu zl zu g lam cval μ dx dlam
      dzl dzu))

end BarrierKKT

end Papers.arxiv_2201_11926
