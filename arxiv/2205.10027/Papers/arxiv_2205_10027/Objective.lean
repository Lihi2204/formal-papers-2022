module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Analysis.Matrix.SparsityNorm
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Optimization.FirstOrder.SubspaceProximal
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Graphical Lasso Objective, Derivatives, Kronecker Hessian, and Sublevel Compactness

Formalizes the variational problem and foundational properties of the Graphical Lasso
(Sections 3, 4.2, 5.3, and 6 of Shalom, Treister, and Yavneh, `arXiv:2205.10027v2`):

1. **Empirical covariance, realizability, and Gaussian MLE** (Eqs. `\ref{eq:MLE_objective}`–
   `\ref{eq:log_MLE}`): sample mean `empiricalMean`, sample covariance `empiricalCov`, positive
   semidefiniteness `posSemidef_empiricalCov`, PSD sample realizability
   `exists_empiricalCov_eq_of_posSemidef` / `exists_fin_empiricalCov_eq_of_posSemidef`, joint
   Gaussian likelihood `gaussianSampleLikelihood` and its log-likelihood decomposition
   `log_gaussianSampleLikelihood_eq`, exact optimality `(empiricalMean y, empiricalCov y)` for
   the Gaussian MLE (`isMaxOn_gaussianSampleLikelihood_iff`), and exact optimality of `S⁻¹` for
   `glassoSmooth S` when `S.PosDef`.
2. **Graphical Lasso objective and GISTA initialization** (Eq. `\ref{eq:sparse_obj}` and
   Section 6): composite objective `glassoObj S α A = -Real.log A.det + (S * A).trace +
   α * A.entryL1Norm`, diagonal initialization `gistaInit S α`, and positive definiteness
   `posDef_gistaInit`.
3. **Gradient and Kronecker Hessian** (Eqs. `\ref{eq:grad_hessian}` and `\ref{eq:D_hess}`):
   Frobenius gradient `glassoGrad S A = S - A⁻¹`, Fréchet derivative of `A ↦ A⁻¹` on positive
   definite matrices, Kronecker product `A⁻¹ ⊗ₖ A⁻¹`, its exact inverse `(A⁻¹ ⊗ₖ A⁻¹)⁻¹ = A ⊗ₖ A`
   (`kronecker_inv_inv`), and column-stacking vectorization identities
   (`eq_mul_mul_of_vec_eq_kronecker_inv_mulVec`, `vec_fderiv_glassoGrad`) for `Matrix.vec`.
4. **Strict convexity, sublevel compactness, and unique global minimizer** (Lemma 2 of Hsieh
   et al. / Section 5.3): `strictConvexOn_glassoObj_posDef`, explicit spectral bounds
   `0 < sublevelLowerBound ≤ sublevelUpperBound` confining `{A | A.PosDef ∧ F(A) ≤ F(A₀)}` inside
   the compact convex Loewner box `loewnerBox β γ = {X | β • 1 ≤ X ∧ X ≤ γ • 1}`, and existence
   and uniqueness of the global Graphical Lasso minimizer `glassoMinimizer S α`.

## Main declarations

- `Papers.arxiv_2205_10027.empiricalMean`, `Papers.arxiv_2205_10027.empiricalCov`,
  `Papers.arxiv_2205_10027.posSemidef_empiricalCov`,
  `Papers.arxiv_2205_10027.exists_empiricalCov_eq_of_posSemidef`,
  `Papers.arxiv_2205_10027.exists_fin_empiricalCov_eq_of_posSemidef`.
- `Papers.arxiv_2205_10027.gaussianSampleLikelihood`,
  `Papers.arxiv_2205_10027.gaussianSampleLikelihood_pos`,
  `Papers.arxiv_2205_10027.sum_sub_dotProduct_inv_mulVec`,
  `Papers.arxiv_2205_10027.log_gaussianSampleLikelihood_eq`,
  `Papers.arxiv_2205_10027.isMaxOn_gaussianSampleLikelihood_empirical`,
  `Papers.arxiv_2205_10027.eq_empirical_of_isMaxOn_gaussianSampleLikelihood`,
  `Papers.arxiv_2205_10027.isMaxOn_gaussianSampleLikelihood_iff`.
- `Papers.arxiv_2205_10027.glassoSmooth`, `Papers.arxiv_2205_10027.glassoObj`,
  `Papers.arxiv_2205_10027.isMinOn_glassoSmooth_inv`, `Papers.arxiv_2205_10027.gistaInit`,
  `Papers.arxiv_2205_10027.posDef_gistaInit`.
- `Papers.arxiv_2205_10027.glassoGrad`, `Papers.arxiv_2205_10027.hasGradientAt_glassoSmooth`,
  `Papers.arxiv_2205_10027.gradient_glassoSmooth`,
  `Papers.arxiv_2205_10027.hasFDerivAt_glassoSmooth`,
  `Papers.arxiv_2205_10027.hasFDerivAt_matrix_inv_of_posDef`,
  `Papers.arxiv_2205_10027.hasFDerivAt_glassoGrad`,
  `Papers.arxiv_2205_10027.mulVec_kronecker_self_vec`,
  `Papers.arxiv_2205_10027.dotProduct_vec_kronecker_inv_vec`,
  `Papers.arxiv_2205_10027.kronecker_inv_mul_kronecker`,
  `Papers.arxiv_2205_10027.kronecker_mul_kronecker_inv`,
  `Papers.arxiv_2205_10027.kronecker_inv_inv`,
  `Papers.arxiv_2205_10027.eq_mul_mul_of_vec_eq_kronecker_inv_mulVec`,
  `Papers.arxiv_2205_10027.vec_fderiv_glassoGrad`.
- `Papers.arxiv_2205_10027.strictConvexOn_glassoSmooth_posDef`,
  `Papers.arxiv_2205_10027.strictConvexOn_glassoObj_posDef`,
  `Papers.arxiv_2205_10027.eq_of_isMinOn_glassoObj_posDef`.
- `Papers.arxiv_2205_10027.loewnerBox`, `Papers.arxiv_2205_10027.isCompact_loewnerBox`,
  `Papers.arxiv_2205_10027.convex_loewnerBox`,
  `Papers.arxiv_2205_10027.glassoSublevel_subset_loewnerBox`,
  `Papers.arxiv_2205_10027.existsUnique_glassoMinimizer`,
  `Papers.arxiv_2205_10027.glassoMinimizer`.

## Source correspondence

- `ex_article.tex`:
  - Eq. `\ref{eq:MLE_objective}` & `\ref{eq:empirical_cov}`: `empiricalMean`, `empiricalCov`,
    `posSemidef_empiricalCov`, `gaussianSampleLikelihood`, `log_gaussianSampleLikelihood_eq`,
    `isMaxOn_gaussianSampleLikelihood_iff`.
  - Eq. `\ref{eq:log_MLE}`: `glassoSmooth`, `isMinOn_glassoSmooth_inv`.
  - Eq. `\ref{eq:sparse_obj}`: `glassoObj`, `strictConvexOn_glassoObj_posDef`.
  - Eq. `\ref{eq:grad_hessian}` & `\ref{eq:D_hess}`: `glassoGrad`,
    `hasGradientAt_glassoSmooth`, `hasFDerivAt_glassoSmooth`, `hasFDerivAt_glassoGrad`,
    `mulVec_kronecker_self_vec`, `dotProduct_vec_kronecker_inv_vec`, `kronecker_inv_inv`,
    `eq_mul_mul_of_vec_eq_kronecker_inv_mulVec`, `vec_fderiv_glassoGrad`.
  - Section 5.3 Lemma (corresponds to Lemma 2 in Hsieh et al.):
    `glassoSublevel_subset_loewnerBox`, `isCompact_loewnerBox`, `existsUnique_glassoMinimizer`.
  - Section 6 initialization equation: `gistaInit`, `posDef_gistaInit`.

## Source notes

None in this module. (Lemma 2 of Hsieh et al. in Section 5.3 requires positive
semidefiniteness of `S`, which holds for empirical covariance matrices `empiricalCov` from
Section 3 and is made explicit as `hS : S.PosSemidef`.)
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace Kronecker MatrixOrder NNReal

namespace Papers.arxiv_2205_10027

/-! ### 1. Empirical Mean, Empirical Covariance, and Graphical Lasso Objectives -/

section EmpiricalStats

variable {m n : Type*} [Fintype m]

/-- Empirical mean vector $\hat{\mu} = \frac{1}{m} \sum_{i=1}^m y_i$ of $m$ samples in
$\mathbb{R}^n$. -/
def empiricalMean (y : m → n → ℝ) : n → ℝ :=
  ((Fintype.card m : ℝ)⁻¹) • ∑ i : m, y i

/-- Unfolded definition of `empiricalMean`. -/
theorem empiricalMean_def (y : m → n → ℝ) :
    empiricalMean y = ((Fintype.card m : ℝ)⁻¹) • ∑ i : m, y i := by rfl

/-- Empirical covariance matrix
$S = \frac{1}{m} \sum_{i=1}^m (y_i - \hat{\mu})(y_i - \hat{\mu})^\top$. -/
def empiricalCov (y : m → n → ℝ) : Matrix n n ℝ :=
  let μ := empiricalMean y
  ((Fintype.card m : ℝ)⁻¹) • ∑ i : m, Matrix.vecMulVec (y i - μ) (y i - μ)

/-- Unfolded definition of `empiricalCov`. -/
theorem empiricalCov_def (y : m → n → ℝ) :
    empiricalCov y =
      ((Fintype.card m : ℝ)⁻¹) •
        ∑ i : m, Matrix.vecMulVec (y i - empiricalMean y) (y i - empiricalMean y) := by rfl

/-- The empirical covariance matrix is real symmetric. -/
theorem isSymm_empiricalCov (y : m → n → ℝ) : (empiricalCov y).IsSymm := by
  rw [empiricalCov_def, IsSymm, transpose_smul, transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_vecMulVec]

/-- The empirical covariance matrix is positive semidefinite for any sample family. -/
theorem posSemidef_empiricalCov (y : m → n → ℝ) : (empiricalCov y).PosSemidef := by
  rw [empiricalCov_def]
  refine PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine posSemidef_sum Finset.univ fun i _ ↦ ?_
  set u : n → ℝ := y i - empiricalMean y
  refine ⟨by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    transpose_vecMulVec u u, fun x ↦ ?_⟩
  have hsq : (x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * (u a * u b) * xb) =
      (x.sum fun a xa ↦ xa * u a) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simpa only [vecMulVec_apply, hsq] using sq_nonneg (x.sum fun a xa ↦ xa * u a)

end EmpiricalStats

section EmpiricalRealizability

private lemma empiricalMean_comp_equiv {m m' n : Type*} [Fintype m] [Fintype m']
    (e : m' ≃ m) (y : m → n → ℝ) :
    empiricalMean (y ∘ e) = empiricalMean y := by
  rw [empiricalMean_def, empiricalMean_def, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e y

private lemma empiricalCov_comp_equiv {m m' n : Type*} [Fintype m] [Fintype m']
    (e : m' ≃ m) (y : m → n → ℝ) :
    empiricalCov (y ∘ e) = empiricalCov y := by
  rw [empiricalCov_def, empiricalCov_def, empiricalMean_comp_equiv e y, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e fun i ↦ Matrix.vecMulVec (y i - empiricalMean y) (y i - empiricalMean y)

/-- Every real positive-semidefinite matrix is the empirical covariance of a zero-mean sample
family indexed by `Bool × n`. -/
theorem exists_empiricalCov_eq_of_posSemidef {n : Type*} [Fintype n] [Nonempty n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    ∃ y : (Bool × n) → n → ℝ, empiricalMean y = 0 ∧ empiricalCov y = S := by
  obtain ⟨B, hB⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hS
  rw [conjTranspose_eq_transpose_of_trivial] at hB
  let c : ℝ := Real.sqrt (Fintype.card n : ℝ)
  let y : (Bool × n) → n → ℝ := fun p ↦ if p.1 then c • B p.2 else -(c • B p.2)
  have hc_sq : c * c = (Fintype.card n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmean : empiricalMean y = 0 := by
    rw [empiricalMean_def, Fintype.sum_prod_type]
    have hsum : (∑ b : Bool, ∑ k : n, y (b, k)) = 0 := by
      rw [Fintype.sum_bool]
      simp [y]
    rw [hsum, smul_zero]
  refine ⟨y, hmean, ?_⟩
  rw [empiricalCov_def, hmean]
  simp only [sub_zero]
  have hcard_prod : (Fintype.card (Bool × n) : ℝ) = 2 * (Fintype.card n : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul]
  have hsum_cov :
      ∑ p : Bool × n, Matrix.vecMulVec (y p) (y p) =
        (2 * (Fintype.card n : ℝ)) • ∑ k : n, Matrix.vecMulVec (B k) (B k) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∀ k : n, Matrix.vecMulVec (y (true, k)) (y (true, k)) =
        (Fintype.card n : ℝ) • Matrix.vecMulVec (B k) (B k) := fun k ↦ by
      ext i j
      simp only [y, ↓reduceIte, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
      calc (c * B k i) * (c * B k j) = (c * c) * (B k i * B k j) := by ring
        _ = (Fintype.card n : ℝ) * (B k i * B k j) := by rw [hc_sq]
    have hfalse : ∀ k : n, Matrix.vecMulVec (y (false, k)) (y (false, k)) =
        (Fintype.card n : ℝ) • Matrix.vecMulVec (B k) (B k) := fun k ↦ by
      ext i j
      simp only [y, Bool.false_eq_true, ↓reduceIte, vecMulVec_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
      calc (-(c * B k i)) * (-(c * B k j)) = (c * c) * (B k i * B k j) := by ring
        _ = (Fintype.card n : ℝ) * (B k i * B k j) := by rw [hc_sq]
    simp_rw [htrue, hfalse, ← Finset.smul_sum]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcard_prod, hsum_cov, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  ext i j
  rw [hB, Matrix.mul_apply]
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vecMulVec_apply, transpose_apply]

/-- Every real positive-semidefinite matrix is the empirical covariance of a zero-mean sample
family of size `2 * Fintype.card n` indexed by `Fin (2 * Fintype.card n)`. -/
theorem exists_fin_empiricalCov_eq_of_posSemidef {n : Type*} [Fintype n] [Nonempty n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    ∃ y : Fin (2 * Fintype.card n) → n → ℝ, empiricalMean y = 0 ∧ empiricalCov y = S := by
  obtain ⟨y, hy_mean, hy_cov⟩ := exists_empiricalCov_eq_of_posSemidef hS
  let e : Fin (2 * Fintype.card n) ≃ Bool × n :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, Fintype.card_bool])
  refine ⟨y ∘ e, ?_, ?_⟩
  · rwa [empiricalMean_comp_equiv e y]
  · rwa [empiricalCov_comp_equiv e y]

end EmpiricalRealizability

section GistaInit

variable {n : Type*} [DecidableEq n]

/-- GISTA diagonal initialization $A^{(0)}_{i,j} = (S_{i,i} + \alpha)^{-1}$ for $i = j$ and
$0$ for $i \neq j$. -/
def gistaInit (S : Matrix n n ℝ) (α : ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ (S i i + α)⁻¹

/-- Unfolded definition of `gistaInit`. -/
theorem gistaInit_def (S : Matrix n n ℝ) (α : ℝ) :
    gistaInit S α = Matrix.diagonal fun i ↦ (S i i + α)⁻¹ := by rfl

/-- Entry evaluation of `gistaInit`. -/
@[simp, grind =]
theorem gistaInit_apply (S : Matrix n n ℝ) (α : ℝ) (i j : n) :
    gistaInit S α i j = if i = j then (S i i + α)⁻¹ else 0 := by
  simp [gistaInit_def, Matrix.diagonal_apply]

/-- When `S` is positive semidefinite and `0 < α`, `gistaInit S α` is symmetric positive
definite. -/
theorem posDef_gistaInit {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (gistaInit S α).PosDef := by
  rw [gistaInit_def, posDef_diagonal_iff]
  intro i
  have hSii : 0 ≤ S i i := hS.diag_nonneg
  exact inv_pos.mpr (by linarith)

end GistaInit

section Objectives

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Smooth negative Gaussian log-likelihood objective
$f(A) = -\log \det(A) + \mathrm{Tr}(S A)$. -/
def glassoSmooth (S A : Matrix n n ℝ) : ℝ :=
  -Real.log A.det + (S * A).trace

/-- Unfolded definition of `glassoSmooth`. -/
theorem glassoSmooth_def (S A : Matrix n n ℝ) :
    glassoSmooth S A = -Real.log A.det + (S * A).trace := by rfl

/-- Composite $\ell_1$-regularized Graphical Lasso objective
$F(A) = f(A) + \alpha \|A\|_1 = -\log \det(A) + \mathrm{Tr}(S A) + \alpha \sum_{i,j} |A_{i,j}|$. -/
def glassoObj (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) : ℝ :=
  glassoSmooth S A + α * A.entryL1Norm

/-- Unfolded definition of `glassoObj`. -/
theorem glassoObj_def (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) :
    glassoObj S α A = glassoSmooth S A + α * A.entryL1Norm := by rfl

/-- When `S` is positive definite, `S⁻¹` is the unique global minimizer of `glassoSmooth S` over
positive definite matrices. -/
theorem isMinOn_glassoSmooth_inv {S : Matrix n n ℝ} (hS : S.PosDef) :
    IsMinOn (glassoSmooth S) {A : Matrix n n ℝ | A.PosDef} S⁻¹ := by
  intro A hA
  have hA_mem : A.PosDef := hA
  have hSinv : S⁻¹.PosDef := hS.inv
  have hinv_inv : (S⁻¹)⁻¹ = S :=
    nonsing_inv_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
  have htan := log_det_le_add_trace_mul_sub hSinv hA_mem
  rw [hinv_inv, mul_sub, mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit),
    trace_sub, trace_one] at htan
  have htr : (S * S⁻¹).trace = (Fintype.card n : ℝ) := by
    rw [mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit), trace_one]
  change glassoSmooth S S⁻¹ ≤ glassoSmooth S A
  rw [glassoSmooth_def, glassoSmooth_def, htr]
  linarith

end Objectives

section GaussianMLE

/-- Joint multivariate Gaussian likelihood $\prod_{i=1}^m p(y_i \mid \mu, \Sigma)$ of samples
`y : m → n → ℝ` with mean `μ` and covariance `SigmaMat`. -/
def gaussianSampleLikelihood {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (y : m → n → ℝ) (μ : n → ℝ) (SigmaMat : Matrix n n ℝ) : ℝ :=
  ∏ i : m, TauCeti.Probability.multivariateGaussianPDFReal
    (WithLp.toLp 2 μ) SigmaMat (WithLp.toLp 2 (y i))

/-- Unfolded definition of `gaussianSampleLikelihood`. -/
theorem gaussianSampleLikelihood_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (y : m → n → ℝ) (μ : n → ℝ) (SigmaMat : Matrix n n ℝ) :
    gaussianSampleLikelihood y μ SigmaMat =
      ∏ i : m, TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 μ) SigmaMat (WithLp.toLp 2 (y i)) := by rfl

/-- When `SigmaMat` is positive definite, `gaussianSampleLikelihood y μ SigmaMat` is strictly
positive. -/
theorem gaussianSampleLikelihood_pos {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (y : m → n → ℝ) (μ : n → ℝ) {SigmaMat : Matrix n n ℝ} (hSigma : SigmaMat.PosDef) :
    0 < gaussianSampleLikelihood y μ SigmaMat := by
  rw [gaussianSampleLikelihood_def]
  exact Finset.prod_pos fun i _ ↦
    TauCeti.Probability.multivariateGaussianPDFReal_pos hSigma.det_pos _ _

private lemma inner_toLp_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (u v : n → ℝ) :
    ⟪WithLp.toLp 2 u - WithLp.toLp 2 v,
      M.toEuclideanLin (WithLp.toLp 2 u - WithLp.toLp 2 v)⟫_ℝ =
      (u - v) ⬝ᵥ (M *ᵥ (u - v)) := by
  rw [← WithLp.toLp_sub 2 u v, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm]

/-- Centered Mahalanobis sum-of-squares decomposition:
$\sum_{i=1}^m (y_i - \mu)^\top \Sigma^{-1} (y_i - \mu) =
m \bigl(\mathrm{Tr}(S \Sigma^{-1}) + (\hat{\mu} - \mu)^\top \Sigma^{-1} (\hat{\mu} - \mu)\bigr)$.
-/
theorem sum_sub_dotProduct_inv_mulVec {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] (y : m → n → ℝ) (μ : n → ℝ) {SigmaMat : Matrix n n ℝ}
    (hSigma : SigmaMat.PosDef) :
    ∑ i : m, (y i - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (y i - μ)) =
      (Fintype.card m : ℝ) * ((empiricalCov y * SigmaMat⁻¹).trace +
        (empiricalMean y - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (empiricalMean y - μ))) := by
  have hSinv_symm : SigmaMat⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hSigma.isHermitian).eq]
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set μh : n → ℝ := empiricalMean y
  set d : n → ℝ := μh - μ
  have hsum_center : ∑ i : m, (y i - μh) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, μh, empiricalMean_def,
      Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hm]
    ring
  have hsymm_dot : ∀ u v : n → ℝ, u ⬝ᵥ (SigmaMat⁻¹ *ᵥ v) = v ⬝ᵥ (SigmaMat⁻¹ *ᵥ u) := fun u v ↦ by
    calc u ⬝ᵥ (SigmaMat⁻¹ *ᵥ v) = (u ᵥ* SigmaMat⁻¹) ⬝ᵥ v := Matrix.dotProduct_mulVec u SigmaMat⁻¹ v
      _ = (SigmaMat⁻¹ᵀ *ᵥ u) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = (SigmaMat⁻¹ *ᵥ u) ⬝ᵥ v := by rw [hSinv_symm.eq]
      _ = v ⬝ᵥ (SigmaMat⁻¹ *ᵥ u) := dotProduct_comm _ _
  have hsplit : ∀ i : m, (y i - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (y i - μ)) =
      (y i - μh) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (y i - μh)) +
        2 * ((y i - μh) ⬝ᵥ (SigmaMat⁻¹ *ᵥ d)) + d ⬝ᵥ (SigmaMat⁻¹ *ᵥ d) := fun i ↦ by
    have hsub : y i - μ = (y i - μh) + d := by simp only [d, sub_add_sub_cancel]
    rw [hsub, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsymm_dot d (y i - μh)]
    ring
  have hcross : ∑ i : m, 2 * ((y i - μh) ⬝ᵥ (SigmaMat⁻¹ *ᵥ d)) = 0 := by
    have hsum_dot : ∑ i : m, (y i - μh) ⬝ᵥ (SigmaMat⁻¹ *ᵥ d) =
        (∑ i : m, (y i - μh)) ⬝ᵥ (SigmaMat⁻¹ *ᵥ d) := by
      simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [← Finset.mul_sum, hsum_dot, hsum_center, zero_dotProduct, mul_zero]
  have hconst : ∑ _i : m, d ⬝ᵥ (SigmaMat⁻¹ *ᵥ d) =
      (Fintype.card m : ℝ) * (d ⬝ᵥ (SigmaMat⁻¹ *ᵥ d)) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htrace : (Fintype.card m : ℝ) * (empiricalCov y * SigmaMat⁻¹).trace =
      ∑ i : m, (y i - μh) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (y i - μh)) := by
    have htr_term : ∀ i : m,
        (Matrix.vecMulVec (y i - μh) (y i - μh) * SigmaMat⁻¹).trace =
          (y i - μh) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (y i - μh)) := fun i ↦ by
      rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, ← Matrix.mulVec_transpose, hSinv_symm.eq]
    rw [empiricalCov_def, smul_mul_assoc, trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ htr_term i]
    rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]
  simp_rw [hsplit, Finset.sum_add_distrib, hcross, add_zero, hconst, ← htrace]
  ring

/-- Exact identity relating `Real.log (gaussianSampleLikelihood y μ SigmaMat)` to
`glassoSmooth (empiricalCov y) SigmaMat⁻¹` and the Mahalanobis mean discrepancy. -/
theorem log_gaussianSampleLikelihood_eq {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] (y : m → n → ℝ) (μ : n → ℝ) {SigmaMat : Matrix n n ℝ}
    (hSigma : SigmaMat.PosDef) :
    Real.log (gaussianSampleLikelihood y μ SigmaMat) =
      -((Fintype.card m : ℝ) / 2) * ((Fintype.card n : ℝ) * Real.log (2 * Real.pi) +
        glassoSmooth (empiricalCov y) SigmaMat⁻¹ +
        (empiricalMean y - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (empiricalMean y - μ))) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet_pos : 0 < SigmaMat.det := hSigma.det_pos
  have hlog_inv : Real.log SigmaMat.det = -Real.log SigmaMat⁻¹.det := by
    have hmul : SigmaMat.det * SigmaMat⁻¹.det = 1 := by
      rw [← Matrix.det_mul,
        Matrix.mul_nonsing_inv SigmaMat ((Matrix.isUnit_iff_isUnit_det SigmaMat).mp hSigma.isUnit),
        Matrix.det_one]
    have hsum : Real.log SigmaMat.det + Real.log SigmaMat⁻¹.det = 0 := by
      rw [← Real.log_mul hdet_pos.ne' hSigma.inv.det_pos.ne', hmul, Real.log_one]
    linarith
  rw [gaussianSampleLikelihood_def, Real.log_prod fun i _ ↦
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hdet_pos _ _).ne']
  have hterm : ∀ i : m,
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 μ) SigmaMat (WithLp.toLp 2 (y i))) =
        -((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi) +
          (1 / 2) * Real.log SigmaMat⁻¹.det -
          (1 / 2) * ((y i - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (y i - μ))) := fun i ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have ha : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) :=
      Real.rpow_pos_of_pos h2pi _
    have hb : (0 : ℝ) < SigmaMat.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet_pos _
    have hc : (0 : ℝ) < Real.exp (-⟪WithLp.toLp 2 (y i) - WithLp.toLp 2 μ,
        SigmaMat⁻¹.toEuclideanLin (WithLp.toLp 2 (y i) - WithLp.toLp 2 μ)⟫_ℝ / 2) :=
      Real.exp_pos _
    rw [Real.log_mul (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne',
      Real.log_rpow h2pi, Real.log_rpow hdet_pos, Real.log_exp, inner_toLp_toEuclideanLin,
      hlog_inv]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, sum_sub_dotProduct_inv_mulVec y μ hSigma,
    glassoSmooth_def]
  ring

/-- When `empiricalCov y` is positive definite, `(empiricalMean y, empiricalCov y)` maximizes
`gaussianSampleLikelihood y` over all `(μ, SigmaMat)` with `SigmaMat.PosDef`. -/
theorem isMaxOn_gaussianSampleLikelihood_empirical {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] (y : m → n → ℝ) (hS : (empiricalCov y).PosDef) :
    IsMaxOn (fun p : (n → ℝ) × Matrix n n ℝ ↦ gaussianSampleLikelihood y p.1 p.2)
      {p : (n → ℝ) × Matrix n n ℝ | p.2.PosDef} (empiricalMean y, empiricalCov y) := by
  rintro ⟨μ, SigmaMat⟩ hSigma
  change gaussianSampleLikelihood y μ SigmaMat ≤
    gaussianSampleLikelihood y (empiricalMean y) (empiricalCov y)
  have hS_pd : SigmaMat.PosDef := hSigma
  have hpos₁ : 0 < gaussianSampleLikelihood y μ SigmaMat :=
    gaussianSampleLikelihood_pos y μ hS_pd
  have hpos₂ : 0 < gaussianSampleLikelihood y (empiricalMean y) (empiricalCov y) :=
    gaussianSampleLikelihood_pos y (empiricalMean y) hS
  rw [← Real.log_le_log_iff hpos₁ hpos₂, log_gaussianSampleLikelihood_eq y μ hS_pd,
    log_gaussianSampleLikelihood_eq y (empiricalMean y) hS]
  have hm_pos : 0 < (Fintype.card m : ℝ) / 2 := by
    have : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hs_le : glassoSmooth (empiricalCov y) (empiricalCov y)⁻¹ ≤
      glassoSmooth (empiricalCov y) SigmaMat⁻¹ :=
    isMinOn_glassoSmooth_inv hS hS_pd.inv
  have hq_nonneg : 0 ≤ (empiricalMean y - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (empiricalMean y - μ)) := by
    simpa only [star_trivial] using hS_pd.inv.posSemidef.dotProduct_mulVec_nonneg _
  simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero]
  nlinarith

/-- Uniqueness of the Gaussian MLE: when `empiricalCov y` is positive definite, any
positive-definite maximizer `(μ, SigmaMat)` of `gaussianSampleLikelihood y` equals
`(empiricalMean y, empiricalCov y)`. -/
theorem eq_empirical_of_isMaxOn_gaussianSampleLikelihood {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {y : m → n → ℝ} (hS : (empiricalCov y).PosDef)
    {μ : n → ℝ} {SigmaMat : Matrix n n ℝ} (hSigma : SigmaMat.PosDef)
    (hmax : IsMaxOn (fun p : (n → ℝ) × Matrix n n ℝ ↦ gaussianSampleLikelihood y p.1 p.2)
      {p : (n → ℝ) × Matrix n n ℝ | p.2.PosDef} (μ, SigmaMat)) :
    μ = empiricalMean y ∧ SigmaMat = empiricalCov y := by
  have hmem : ((empiricalMean y, empiricalCov y) : (n → ℝ) × Matrix n n ℝ) ∈
      {p : (n → ℝ) × Matrix n n ℝ | p.2.PosDef} := hS
  have hle : gaussianSampleLikelihood y (empiricalMean y) (empiricalCov y) ≤
      gaussianSampleLikelihood y μ SigmaMat := hmax hmem
  have hpos₁ : 0 < gaussianSampleLikelihood y (empiricalMean y) (empiricalCov y) :=
    gaussianSampleLikelihood_pos y (empiricalMean y) hS
  have hpos₂ : 0 < gaussianSampleLikelihood y μ SigmaMat :=
    gaussianSampleLikelihood_pos y μ hSigma
  have hlog : Real.log (gaussianSampleLikelihood y (empiricalMean y) (empiricalCov y)) ≤
      Real.log (gaussianSampleLikelihood y μ SigmaMat) :=
    (Real.log_le_log_iff hpos₁ hpos₂).mpr hle
  rw [log_gaussianSampleLikelihood_eq y (empiricalMean y) hS,
    log_gaussianSampleLikelihood_eq y μ hSigma] at hlog
  simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero] at hlog
  have hm_pos : 0 < (Fintype.card m : ℝ) / 2 := by
    have : (0 : ℝ) < (Fintype.card m : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hsum_le : glassoSmooth (empiricalCov y) SigmaMat⁻¹ +
      (empiricalMean y - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (empiricalMean y - μ)) ≤
      glassoSmooth (empiricalCov y) (empiricalCov y)⁻¹ := by nlinarith
  have hs_le : glassoSmooth (empiricalCov y) (empiricalCov y)⁻¹ ≤
      glassoSmooth (empiricalCov y) SigmaMat⁻¹ :=
    isMinOn_glassoSmooth_inv hS hSigma.inv
  have hq_nonneg : 0 ≤ (empiricalMean y - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (empiricalMean y - μ)) := by
    simpa only [star_trivial] using hSigma.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hq_zero : (empiricalMean y - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (empiricalMean y - μ)) = 0 := by linarith
  have hs_eq : glassoSmooth (empiricalCov y) SigmaMat⁻¹ =
      glassoSmooth (empiricalCov y) (empiricalCov y)⁻¹ := by linarith
  have hμ : μ = empiricalMean y := by
    by_contra hne
    have hdiff_ne : empiricalMean y - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hpos_q : 0 < (empiricalMean y - μ) ⬝ᵥ (SigmaMat⁻¹ *ᵥ (empiricalMean y - μ)) := by
      simpa only [star_trivial] using hSigma.inv.dotProduct_mulVec_pos hdiff_ne
    linarith
  have hSinv_eq : (empiricalCov y)⁻¹ = SigmaMat⁻¹ := by
    have hSunit : IsUnit (empiricalCov y).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
    have hinv_inv : ((empiricalCov y)⁻¹)⁻¹ = empiricalCov y :=
      nonsing_inv_nonsing_inv (empiricalCov y) hSunit
    have htr1 : (empiricalCov y * (empiricalCov y)⁻¹).trace = (Fintype.card n : ℝ) := by
      rw [mul_nonsing_inv _ hSunit, trace_one]
    have htan : Real.log SigmaMat⁻¹.det =
        Real.log (empiricalCov y)⁻¹.det +
          (((empiricalCov y)⁻¹)⁻¹ * (SigmaMat⁻¹ - (empiricalCov y)⁻¹)).trace := by
      rw [hinv_inv, mul_sub, mul_nonsing_inv _ hSunit, trace_sub, trace_one]
      rw [glassoSmooth_def, glassoSmooth_def, htr1] at hs_eq
      linarith
    exact (Matrix.log_det_eq_add_trace_mul_sub_iff hS.inv hSigma.inv).mp htan
  have hS_eq : SigmaMat = empiricalCov y := by
    have hSunit : IsUnit (empiricalCov y).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
    exact (Matrix.inv_inj hSinv_eq hSunit).symm
  exact ⟨hμ, hS_eq⟩

/-- Full Gaussian MLE characterization: when `empiricalCov y` is positive definite,
`(μ, SigmaMat)` with `SigmaMat.PosDef` maximizes `gaussianSampleLikelihood y` iff
`μ = empiricalMean y ∧ SigmaMat = empiricalCov y`. -/
theorem isMaxOn_gaussianSampleLikelihood_iff {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {y : m → n → ℝ} (hS : (empiricalCov y).PosDef)
    {μ : n → ℝ} {SigmaMat : Matrix n n ℝ} (hSigma : SigmaMat.PosDef) :
    IsMaxOn (fun p : (n → ℝ) × Matrix n n ℝ ↦ gaussianSampleLikelihood y p.1 p.2)
      {p : (n → ℝ) × Matrix n n ℝ | p.2.PosDef} (μ, SigmaMat) ↔
      μ = empiricalMean y ∧ SigmaMat = empiricalCov y :=
  ⟨eq_empirical_of_isMaxOn_gaussianSampleLikelihood hS hSigma, by
    rintro ⟨rfl, rfl⟩
    exact isMaxOn_gaussianSampleLikelihood_empirical y hS⟩

end GaussianMLE

/-! ### 2. Frobenius Gradient and Kronecker Hessian of `glassoSmooth` -/

section LogDetOpHelper

open scoped Matrix.Norms.Operator

private lemma log_det_bound_op {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix n n ℝ,
      (((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖(M - A) i j‖₊ : ℝ≥0) : ℝ) < δ →
      |Real.log M.det - Real.log A.det - (A⁻¹ * (M - A)).trace| ≤
        ε * (((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖(M - A) i j‖₊ : ℝ≥0) : ℝ) := by
  have hlog := (hasFDerivAt_log_det_of_posDef hA).isLittleO
  obtain ⟨δ, hδ, hM⟩ := Metric.eventually_nhds_iff.mp (hlog.bound hε)
  refine ⟨δ, hδ, fun M hlt ↦ ?_⟩
  have hdist : dist M A < δ := by
    rw [dist_eq_norm, Matrix.linfty_opNorm_def]
    exact hlt
  have hbd := hM hdist
  rw [Matrix.linfty_opNorm_def, Real.norm_eq_abs] at hbd
  change |Real.log M.det - Real.log A.det - (A⁻¹ * (M - A)).trace| ≤ _ at hbd
  exact hbd

end LogDetOpHelper

section CalculusAndHessian

open scoped Matrix.Norms.Frobenius

section GradBasic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Frobenius gradient $\nabla f(A) = S - A^{-1}$ of `glassoSmooth S`. -/
def glassoGrad (S A : Matrix n n ℝ) : Matrix n n ℝ :=
  S - A⁻¹

/-- Unfolded definition of `glassoGrad`. -/
theorem glassoGrad_def (S A : Matrix n n ℝ) : glassoGrad S A = S - A⁻¹ := by rfl

/-- If `S` and `A` are symmetric, then `glassoGrad S A` is symmetric. -/
theorem isSymm_glassoGrad {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.IsSymm) :
    (glassoGrad S A).IsSymm := by
  rw [glassoGrad_def, IsSymm, transpose_sub, transpose_nonsing_inv, hS.eq, hA.eq]

omit [DecidableEq n] in
private lemma trace_mul_eq_frobenius_inner {M : Matrix n n ℝ} (hM : M.IsSymm) (H : Matrix n n ℝ) :
    (M * H).trace = ⟪M, H⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, hM.eq]

private lemma sup_row_l1_le_card_mul_frobenius (X : Matrix n n ℝ) :
    (((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖X i j‖₊ : ℝ≥0) : ℝ) ≤
      (Fintype.card n : ℝ) * ‖X‖ := by
  rw [← NNReal.coe_natCast, ← coe_nnNorm, ← NNReal.coe_mul, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  calc ∑ j : n, ‖X i j‖₊
      ≤ ∑ _j : n, ‖X‖₊ := Finset.sum_le_sum fun j _ ↦ nnNorm_apply_le_frobenius_nnNorm X i j
    _ = (Fintype.card n : ℝ≥0) * ‖X‖₊ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma neg_log_det_isLittleO {A : Matrix n n ℝ} (hA : A.PosDef) :
    (fun M : Matrix n n ℝ ↦ -Real.log M.det - (-Real.log A.det) - ⟪-A⁻¹, M - A⟫_ℝ) =o[𝓝 A]
      fun M ↦ M - A := by
  have hAinv_symm : A⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hA.isHermitian).eq]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := max 1 (Fintype.card n : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcard_le : (Fintype.card n : ℝ) ≤ C := le_max_right _ _
  obtain ⟨δ, hδ_pos, hlog⟩ := log_det_bound_op hA (div_pos hc hC_pos)
  refine (Metric.eventually_nhds_iff (α := Matrix n n ℝ)).mpr
    ⟨δ / C, div_pos hδ_pos hC_pos, fun M hMA ↦ ?_⟩
  have hMA' : ‖M - A‖ < δ / C := by simpa only [dist_eq_norm] using hMA
  have hop_le :
      (((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖(M - A) i j‖₊ : ℝ≥0) : ℝ) ≤
        C * ‖M - A‖ :=
    (sup_row_l1_le_card_mul_frobenius (M - A)).trans
      (mul_le_mul_of_nonneg_right hcard_le (norm_nonneg _))
  have hop_lt :
      (((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖(M - A) i j‖₊ : ℝ≥0) : ℝ) < δ :=
    hop_le.trans_lt (by rwa [← lt_div_iff₀' hC_pos])
  have hbd := hlog M hop_lt
  have hinner : ⟪-A⁻¹, M - A⟫_ℝ = -(A⁻¹ * (M - A)).trace := by
    rw [inner_neg_left, trace_mul_eq_frobenius_inner hAinv_symm (M - A)]
  have hdiff :
      ‖-Real.log M.det - -Real.log A.det - ⟪-A⁻¹, M - A⟫_ℝ‖ =
        |Real.log M.det - Real.log A.det - (A⁻¹ * (M - A)).trace| := by
    rw [hinner, Real.norm_eq_abs, ← abs_neg]
    congr 1
    ring
  rw [hdiff]
  calc |Real.log M.det - Real.log A.det - (A⁻¹ * (M - A)).trace|
      ≤ (c / C) *
          (((Finset.univ : Finset n).sup fun i : n ↦ ∑ j : n, ‖(M - A) i j‖₊ : ℝ≥0) : ℝ) := hbd
    _ ≤ (c / C) * (C * ‖M - A‖) := mul_le_mul_of_nonneg_left hop_le (div_pos hc hC_pos).le
    _ = c * ‖M - A‖ := by field_simp [hC_pos.ne']

private lemma glassoSmooth_isLittleO {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef) :
    (fun M : Matrix n n ℝ ↦ glassoSmooth S M - glassoSmooth S A - ⟪glassoGrad S A, M - A⟫_ℝ)
      =o[𝓝 A] fun M ↦ M - A := by
  refine (neg_log_det_isLittleO hA).congr_left fun M ↦ ?_
  have htr_sub : (S * M).trace - (S * A).trace = ⟪S, M - A⟫_ℝ := by
    rw [← Matrix.trace_sub, ← Matrix.mul_sub, trace_mul_eq_frobenius_inner hS]
  rw [glassoSmooth_def, glassoSmooth_def, glassoGrad_def, sub_eq_add_neg S A⁻¹,
    inner_add_left, inner_neg_left]
  linarith

/-- Frobenius gradient of `glassoSmooth S` at `A.PosDef` when `S.IsSymm`. -/
theorem hasGradientAt_glassoSmooth {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef) :
    HasGradientAt (glassoSmooth S) (glassoGrad S A) A := by
  have hlo :
      (fun M : Matrix n n ℝ ↦ glassoSmooth S M - glassoSmooth S A -
        (InnerProductSpace.toDual ℝ (Matrix n n ℝ) (glassoGrad S A)) (M - A)) =o[𝓝 A]
          fun M ↦ M - A := by
    simpa only [InnerProductSpace.toDual_apply_apply] using glassoSmooth_isLittleO hS hA
  exact hasGradientAt_iff_hasFDerivAt.mpr
    ((@hasFDerivAt_iff_isLittleO ℝ _ (Matrix n n ℝ) _
      frobeniusInnerProductSpace.toNormedSpace ℝ _ _ _ _ A).mpr hlo)

/-- Exact gradient evaluation `gradient (glassoSmooth S) A = S - A⁻¹`. -/
theorem gradient_glassoSmooth {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef) :
    gradient (glassoSmooth S) A = glassoGrad S A :=
  (hasGradientAt_glassoSmooth hS hA).gradient

/-- Fréchet derivative of `glassoSmooth S` at a positive-definite matrix `A` in the Frobenius
norm (`H ↦ ((S - A⁻¹) * H).trace`). -/
theorem hasFDerivAt_glassoSmooth {S A : Matrix n n ℝ} (hS : S.IsSymm) (hA : A.PosDef) :
    HasFDerivAt (glassoSmooth S)
      ((⟨traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix n n ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (glassoGrad S A))) A := by
  have hsymm : (glassoGrad S A).IsSymm :=
    isSymm_glassoGrad hS (isHermitian_iff_isSymm.mp hA.isHermitian)
  rw [hasFDerivAt_iff_isLittleO]
  refine (glassoSmooth_isLittleO hS hA).congr_left fun M ↦ ?_
  change glassoSmooth S M - glassoSmooth S A - ⟪glassoGrad S A, M - A⟫_ℝ =
    glassoSmooth S M - glassoSmooth S A - (glassoGrad S A * (M - A)).trace
  rw [trace_mul_eq_frobenius_inner hsymm]

/-- Fréchet derivative of matrix inversion `M ↦ M⁻¹` at a positive-definite matrix `A`
(in the Frobenius norm): `H ↦ -A⁻¹ * H * A⁻¹`. -/
theorem hasFDerivAt_matrix_inv_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    HasFDerivAt (fun M : Matrix n n ℝ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) A⁻¹ A⁻¹) A := by
  obtain ⟨u, hu⟩ := hA.isUnit
  have hfun : (fun M : Matrix n n ℝ ↦ M⁻¹) = Ring.inverse :=
    funext fun M ↦ nonsing_inv_eq_ringInverse M
  rw [hfun]
  have hd := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hu_inv : (↑u⁻¹ : Matrix n n ℝ) = A⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  rwa [hu, hu_inv] at hd

/-- Fréchet derivative of `glassoGrad S` at a positive-definite matrix `A`:
`D(glassoGrad S)(A)[H] = A⁻¹ * H * A⁻¹`. -/
theorem hasFDerivAt_glassoGrad (S : Matrix n n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) :
    HasFDerivAt (glassoGrad S)
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) A⁻¹ A⁻¹) A := by
  have hfun : glassoGrad S = fun M : Matrix n n ℝ ↦ S - M⁻¹ :=
    funext fun M ↦ glassoGrad_def S M
  rw [hfun]
  have hneg : HasFDerivAt (fun M : Matrix n n ℝ ↦ -M⁻¹)
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) A⁻¹ A⁻¹) A := by
    have h := (hasFDerivAt_matrix_inv_of_posDef hA).neg
    rw [neg_neg] at h
    exact h
  have hadd := hneg.const_add S
  have heq : (fun M : Matrix n n ℝ ↦ S + -M⁻¹) = fun M ↦ S - M⁻¹ :=
    funext fun M ↦ (sub_eq_add_neg S M⁻¹).symm
  rwa [heq] at hadd

end GradBasic

section Vectorization

variable {n : Type*}

/-- Symmetric congruence specialization $(A \otimes A)\,\mathrm{vec}(\Delta) =
\mathrm{vec}(A \Delta A)$ for symmetric `A`. -/
theorem mulVec_kronecker_self_vec [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    (Δ : Matrix n n ℝ) :
    (A ⊗ₖ A) *ᵥ Matrix.vec Δ = Matrix.vec (A * Δ * A) := by
  simpa only [hA.eq] using Matrix.kronecker_mulVec_vec A Δ A

/-- Kronecker Hessian quadratic form identity
$\langle D, A^{-1} D A^{-1} \rangle_F = \mathrm{vec}(D)^\top (A^{-1} \otimes A^{-1})
\mathrm{vec}(D)$. -/
theorem dotProduct_vec_kronecker_inv_vec [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosDef) (D : Matrix n n ℝ) :
    Matrix.vec D ⬝ᵥ ((A⁻¹ ⊗ₖ A⁻¹) *ᵥ Matrix.vec D) = ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ := by
  have hAinv_symm : A⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hA.isHermitian).eq]
  rw [mulVec_kronecker_self_vec hAinv_symm D, dotProduct, Fintype.sum_prod_type,
    Finset.sum_comm, frobenius_real_inner_eq_sum_mul]
  rfl

/-- Left-inverse Kronecker Hessian identity: $(A^{-1} \otimes A^{-1})(A \otimes A) = I$. -/
theorem kronecker_inv_mul_kronecker [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) :
    (A⁻¹ ⊗ₖ A⁻¹) * (A ⊗ₖ A) = 1 := by
  rw [← Matrix.mul_kronecker_mul,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_kronecker_one]

/-- Right-inverse Kronecker Hessian identity: $(A \otimes A)(A^{-1} \otimes A^{-1}) = I$. -/
theorem kronecker_mul_kronecker_inv [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : IsUnit A) :
    (A ⊗ₖ A) * (A⁻¹ ⊗ₖ A⁻¹) = 1 := by
  rw [← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_kronecker_one]

/-- Exact inverse of the Kronecker Hessian: $(A^{-1} \otimes A^{-1})^{-1} = A \otimes A$. -/
theorem kronecker_inv_inv [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    (A⁻¹ ⊗ₖ A⁻¹)⁻¹ = A ⊗ₖ A :=
  Matrix.inv_eq_right_inv (kronecker_inv_mul_kronecker hA)

/-- Vectorized Newton preconditioning equivalence (`\ref{eq:D_hess}`):
$\mathrm{vec}(D) = (A^{-1} \otimes A^{-1})^{-1}\mathrm{vec}(\Delta) \iff D = A \Delta A$. -/
theorem eq_mul_mul_of_vec_eq_kronecker_inv_mulVec [Fintype n] [DecidableEq n]
    {A D Δ : Matrix n n ℝ} (hA : A.PosDef) :
    Matrix.vec D = (A⁻¹ ⊗ₖ A⁻¹)⁻¹ *ᵥ Matrix.vec Δ ↔ D = A * Δ * A := by
  rw [kronecker_inv_inv hA.isUnit,
    mulVec_kronecker_self_vec (isHermitian_iff_isSymm.mp hA.isHermitian) Δ, Matrix.vec_inj]

/-- Vectorized Fréchet derivative of `glassoGrad S` (`\ref{eq:grad_hessian}`):
$\mathrm{vec}(D(\nabla f)(A)[H]) = (A^{-1} \otimes A^{-1})\mathrm{vec}(H)$. -/
theorem vec_fderiv_glassoGrad [Fintype n] [DecidableEq n] (S : Matrix n n ℝ)
    {A : Matrix n n ℝ} (hA : A.PosDef) (H : Matrix n n ℝ) :
    Matrix.vec (fderiv ℝ (glassoGrad S) A H) = (A⁻¹ ⊗ₖ A⁻¹) *ᵥ Matrix.vec H := by
  have hAinv_symm : A⁻¹.IsSymm := by
    rw [IsSymm, transpose_nonsing_inv, (isHermitian_iff_isSymm.mp hA.isHermitian).eq]
  have hf : fderiv ℝ (glassoGrad S) A H = A⁻¹ * H * A⁻¹ :=
    DFunLike.congr_fun (hasFDerivAt_glassoGrad S hA).fderiv H
  rw [hf, mulVec_kronecker_self_vec hAinv_symm H]

end Vectorization

end CalculusAndHessian

/-! ### 3. Strict Convexity, Sublevel Compactness, and Global Minimizer Existence -/

section ConvexityAndCompactness

open scoped Matrix.Norms.Frobenius

section StrictConvex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `glassoSmooth S` is strictly convex on the positive-definite cone `{A | A.PosDef}`. -/
theorem strictConvexOn_glassoSmooth_posDef (S : Matrix n n ℝ) :
    StrictConvexOn ℝ {A : Matrix n n ℝ | A.PosDef} (glassoSmooth S) := by
  have hneg := strictConvexOn_neg_log_det_posDef (ι := n)
  have hlin : ConvexOn ℝ {A : Matrix n n ℝ | A.PosDef} (fun A : Matrix n n ℝ ↦ (S * A).trace) := by
    refine ⟨hneg.1, fun A _ B _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul, mul_add, mul_smul_comm, trace_add, trace_smul]
    exact le_rfl
  have heq : glassoSmooth S = (fun A ↦ -Real.log A.det) + fun A ↦ (S * A).trace :=
    funext fun A ↦ glassoSmooth_def S A
  rw [heq]
  exact hneg.add_convexOn hlin

/-- For `0 ≤ α`, `glassoObj S α` is strictly convex on `{A | A.PosDef}`. -/
theorem strictConvexOn_glassoObj_posDef (S : Matrix n n ℝ) {α : ℝ} (hα : 0 ≤ α) :
    StrictConvexOn ℝ {A : Matrix n n ℝ | A.PosDef} (glassoObj S α) := by
  have hsm := strictConvexOn_glassoSmooth_posDef S
  have hl1 : ConvexOn ℝ {A : Matrix n n ℝ | A.PosDef} (fun A : Matrix n n ℝ ↦ α * A.entryL1Norm) :=
    (convexOn_mul_entryL1Norm hα).subset (Set.subset_univ _) hsm.1
  have heq : glassoObj S α = glassoSmooth S + fun A ↦ α * A.entryL1Norm :=
    funext fun A ↦ glassoObj_def S α A
  rw [heq]
  exact hsm.add_convexOn hl1

/-- Uniqueness of positive-definite minimizers of `glassoObj S α` for `0 ≤ α`. -/
theorem eq_of_isMinOn_glassoObj_posDef (S : Matrix n n ℝ) {α : ℝ} (hα : 0 ≤ α)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hmin₁ : IsMinOn (glassoObj S α) {A : Matrix n n ℝ | A.PosDef} A₁)
    (hmin₂ : IsMinOn (glassoObj S α) {A : Matrix n n ℝ | A.PosDef} A₂) :
    A₁ = A₂ := by
  by_contra hne
  have hsc := strictConvexOn_glassoObj_posDef S hα
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  set M := (1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂
  have hM : M.PosDef := (hA₁.smul hh).add (hA₂.smul hh)
  have hlt : glassoObj S α M < 1 / 2 * glassoObj S α A₁ + 1 / 2 * glassoObj S α A₂ := by
    simpa only [smul_eq_mul] using hsc.2 hA₁ hA₂ hne hh hh hs
  have h1 : glassoObj S α A₁ ≤ glassoObj S α M := hmin₁ hM
  have h12 : glassoObj S α A₁ = glassoObj S α A₂ := le_antisymm (hmin₁ hA₂) (hmin₂ hA₁)
  linarith

end StrictConvex

section LoewnerBox

variable {n : Type*} [DecidableEq n]

/-- Closed Loewner box $B_{\beta, \gamma} = \{X \in \mathrm{Matrix}\, n\, n\, \mathbb{R} \mid
\beta I \preceq X \preceq \gamma I\}$. -/
def loewnerBox (β γ : ℝ) : Set (Matrix n n ℝ) :=
  {X : Matrix n n ℝ | β • (1 : Matrix n n ℝ) ≤ X ∧ X ≤ γ • (1 : Matrix n n ℝ)}

/-- Unfolded definition of `loewnerBox`. -/
theorem loewnerBox_def (β γ : ℝ) :
    (loewnerBox β γ : Set (Matrix n n ℝ)) =
      {X : Matrix n n ℝ | β • (1 : Matrix n n ℝ) ≤ X ∧ X ≤ γ • (1 : Matrix n n ℝ)} := by rfl

/-- Membership characterization for `loewnerBox`. -/
@[grind =]
theorem mem_loewnerBox_iff {β γ : ℝ} {X : Matrix n n ℝ} :
    X ∈ loewnerBox β γ ↔ β • (1 : Matrix n n ℝ) ≤ X ∧ X ≤ γ • (1 : Matrix n n ℝ) := by rfl

/-- Every matrix in `loewnerBox β γ` is real symmetric. -/
theorem isSymm_of_mem_loewnerBox {β γ : ℝ} {X : Matrix n n ℝ} (hX : X ∈ loewnerBox β γ) :
    X.IsSymm := by
  have hsub : (X - β • (1 : Matrix n n ℝ)).IsSymm :=
    isHermitian_iff_isSymm.mp (Matrix.le_iff.mp hX.1).isHermitian
  have h1 : (β • (1 : Matrix n n ℝ)).IsSymm := by
    rw [IsSymm, transpose_smul, transpose_one]
  simpa using hsub.add h1

/-- For `0 < β`, every matrix in `loewnerBox β γ` is positive definite. -/
theorem posDef_of_mem_loewnerBox {β γ : ℝ} (hβ : 0 < β) {X : Matrix n n ℝ}
    (hX : X ∈ loewnerBox β γ) : X.PosDef := by
  simpa only [add_sub_cancel] using (PosDef.one.smul hβ).add_posSemidef (Matrix.le_iff.mp hX.1)

/-- `loewnerBox β γ` is convex. -/
theorem convex_loewnerBox (β γ : ℝ) : Convex ℝ (loewnerBox β γ : Set (Matrix n n ℝ)) := by
  intro A hA B hB a b ha hb hab
  rw [mem_loewnerBox_iff] at hA hB ⊢
  have hsmul : ∀ {c : ℝ}, 0 ≤ c → ∀ {U V : Matrix n n ℝ}, U ≤ V → c • U ≤ c • V := by
    intro c hc U V hUV
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hUV).smul hc
  refine ⟨?_, ?_⟩
  · calc β • (1 : Matrix n n ℝ) = a • (β • 1) + b • (β • 1) := by
          rw [← add_smul, hab, one_smul]
      _ ≤ a • A + b • B := add_le_add (hsmul ha hA.1) (hsmul hb hB.1)
  · calc a • A + b • B ≤ a • (γ • 1) + b • (γ • 1) :=
          add_le_add (hsmul ha hA.2) (hsmul hb hB.2)
      _ = γ • (1 : Matrix n n ℝ) := by rw [← add_smul, hab, one_smul]

/-- `loewnerBox β γ` is closed. -/
theorem isClosed_loewnerBox (β γ : ℝ) : IsClosed (loewnerBox β γ : Set (Matrix n n ℝ)) := by
  have heq : (loewnerBox β γ : Set (Matrix n n ℝ)) =
      Set.Icc (β • (1 : Matrix n n ℝ)) (γ • (1 : Matrix n n ℝ)) := rfl
  rw [heq]
  exact isClosed_Icc

omit [DecidableEq n] in
private lemma posSemidef_quad_pair {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) (a b : ℝ) :
    0 ≤ a * a * M i i + a * b * M i j + b * a * M j i + b * b * M j j := by
  classical
  let x : n →₀ ℝ := Finsupp.single i a + Finsupp.single j b
  have h := hM.2 x
  have hsum : ∀ f : n → ℝ → ℝ, (∀ r, f r 0 = 0) →
      (∀ r u v, f r (u + v) = f r u + f r v) → x.sum f = f i a + f j b := fun f h0 hadd ↦ by
    dsimp [x]
    rw [Finsupp.sum_add_index' h0 hadd, Finsupp.sum_single_index (h0 i),
      Finsupp.sum_single_index (h0 j)]
  have hinner : ∀ r xr, (x.sum fun s xs ↦ star xr * M r s * xs) =
      xr * M r i * a + xr * M r j * b := fun r xr ↦ by
    rw [hsum _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])]
    simp only [star_trivial]
  have heval : (x.sum fun r xr ↦ x.sum fun s xs ↦ star xr * M r s * xs) =
      a * a * M i i + a * b * M i j + b * a * M j i + b * b * M j j := by
    have h0 : ∀ r : n, (x.sum fun s xs ↦ star (0 : ℝ) * M r s * xs) = 0 := fun r ↦ by
      simp [star_trivial]
    have hadd : ∀ (r : n) (u v : ℝ),
        (x.sum fun s xs ↦ star (u + v) * M r s * xs) =
          (x.sum fun s xs ↦ star u * M r s * xs) + (x.sum fun s xs ↦ star v * M r s * xs) :=
      fun r u v ↦ by simp_rw [hinner]; ring
    rw [hsum _ h0 hadd, hinner i a, hinner j b]
    ring
  linarith

omit [DecidableEq n] in
private lemma posSemidef_quad_add {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) :
    0 ≤ M i i + M i j + M j i + M j j := by
  simpa using posSemidef_quad_pair hM i j 1 1

omit [DecidableEq n] in
private lemma posSemidef_quad_sub {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) :
    0 ≤ M i i - M i j - M j i + M j j := by
  simpa [sub_eq_add_neg] using posSemidef_quad_pair hM i j 1 (-1)

/-- Entrywise bound for any matrix inside `loewnerBox β γ`. -/
theorem abs_apply_le_of_mem_loewnerBox {β γ : ℝ} {X : Matrix n n ℝ} (hX : X ∈ loewnerBox β γ)
    (i j : n) : |X i j| ≤ max |β| |γ| + (γ - β) := by
  have hlow := Matrix.le_iff.mp hX.1
  have hup := Matrix.le_iff.mp hX.2
  have hXsymm : X.IsSymm := isSymm_of_mem_loewnerBox hX
  have hdiag : ∀ k : n, β ≤ X k k ∧ X k k ≤ γ := fun k ↦ by
    have h1 : 0 ≤ X k k - β := by
      have h := hlow.diag_nonneg (i := k)
      rwa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    have h2 : 0 ≤ γ - X k k := by
      have h := hup.diag_nonneg (i := k)
      rwa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact ⟨by linarith, by linarith⟩
  have hβγ : β ≤ γ := (hdiag i).1.trans (hdiag i).2
  by_cases hij : i = j
  · subst hij
    have habs : |X i i| ≤ max |β| |γ| := abs_le.mpr
      ⟨by linarith [(hdiag i).1, neg_abs_le β, le_max_left |β| |γ|],
       by linarith [(hdiag i).2, le_abs_self γ, le_max_right |β| |γ|]⟩
    linarith
  · have hadd1 := posSemidef_quad_add hlow i j
    have hadd2 := posSemidef_quad_add hup i j
    have hsub1 := posSemidef_quad_sub hlow i j
    have hsub2 := posSemidef_quad_sub hup i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne hij,
      Matrix.one_apply_ne (Ne.symm hij), smul_eq_mul, mul_one, mul_zero] at hadd1 hadd2 hsub1 hsub2
    have hsym_ij : X j i = X i j := by
      simpa [transpose_apply] using (congrFun (congrFun hXsymm.eq j) i).symm
    rw [hsym_ij] at hadd1 hadd2 hsub1 hsub2
    have habs : |X i j| ≤ (γ - β) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnn : 0 ≤ max |β| |γ| := le_max_of_le_left (abs_nonneg β)
    linarith

/-- `loewnerBox β γ` is compact in `Matrix n n ℝ`. -/
theorem isCompact_loewnerBox (β γ : ℝ) :
    IsCompact (loewnerBox β γ : Set (Matrix n n ℝ)) := by
  let M : ℝ := max |β| |γ| + (γ - β)
  have hsub : (loewnerBox β γ : Set (Matrix n n ℝ)) ⊆ (Set.Icc (-M) M).matrix := fun X hX ↦ by
    rw [Set.mem_matrix]
    intro i j
    exact abs_le.mp (abs_apply_le_of_mem_loewnerBox hX i j)
  have heq : (loewnerBox β γ : Set (Matrix n n ℝ)) =
      (Set.Icc (-M) M).matrix ∩ loewnerBox β γ :=
    (Set.inter_eq_right.mpr hsub).symm
  rw [heq]
  exact isCompact_Icc.matrix.inter_right (isClosed_loewnerBox β γ)

end LoewnerBox

section SublevelAndMinimizer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Sublevel set $U = \{A \in \mathrm{Matrix}\, n\, n\, \mathbb{R} \mid A \succ 0 \wedge
F(A) \le F(A_0)\}$. -/
def glassoSublevel (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  {A : Matrix n n ℝ | A.PosDef ∧ glassoObj S α A ≤ glassoObj S α A₀}

/-- Unfolded definition of `glassoSublevel`. -/
theorem glassoSublevel_def (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) :
    glassoSublevel S α A₀ = {A : Matrix n n ℝ | A.PosDef ∧ glassoObj S α A ≤ glassoObj S α A₀} :=
  by rfl

/-- Membership characterization for `glassoSublevel`. -/
@[grind =]
theorem mem_glassoSublevel_iff {S : Matrix n n ℝ} {α : ℝ} {A₀ A : Matrix n n ℝ} :
    A ∈ glassoSublevel S α A₀ ↔ A.PosDef ∧ glassoObj S α A ≤ glassoObj S α A₀ := by rfl

/-- Lower spectral bound $\beta > 0$ for the Graphical Lasso sublevel set
`glassoSublevel S α A₀`. -/
def sublevelLowerBound (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) : ℝ :=
  Real.exp (-(glassoObj S α A₀ - ((Fintype.card n : ℝ) - 1) * (1 + Real.log α)))

/-- Unfolded definition of `sublevelLowerBound`. -/
theorem sublevelLowerBound_def (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) :
    sublevelLowerBound S α A₀ =
      Real.exp (-(glassoObj S α A₀ - ((Fintype.card n : ℝ) - 1) * (1 + Real.log α))) := by rfl

/-- Upper spectral bound $\gamma \ge \beta > 0$ for the Graphical Lasso sublevel set
`glassoSublevel S α A₀`. -/
def sublevelUpperBound (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) : ℝ :=
  let M₀ := glassoObj S α A₀ - ((Fintype.card n : ℝ) - 1) * (1 + Real.log α)
  max (sublevelLowerBound S α A₀) ((2 / α) * (M₀ - 1 - Real.log (α / 2)))

/-- Unfolded definition of `sublevelUpperBound`. -/
theorem sublevelUpperBound_def (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) :
    sublevelUpperBound S α A₀ =
      let M₀ := glassoObj S α A₀ - ((Fintype.card n : ℝ) - 1) * (1 + Real.log α)
      max (sublevelLowerBound S α A₀) ((2 / α) * (M₀ - 1 - Real.log (α / 2))) := by rfl

/-- Strict positivity of `sublevelLowerBound`. -/
theorem sublevelLowerBound_pos (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) :
    0 < sublevelLowerBound S α A₀ := by
  rw [sublevelLowerBound_def]
  exact Real.exp_pos _

/-- Ordering `sublevelLowerBound S α A₀ ≤ sublevelUpperBound S α A₀`. -/
theorem sublevelLowerBound_le_upperBound (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) :
    sublevelLowerBound S α A₀ ≤ sublevelUpperBound S α A₀ := by
  change sublevelLowerBound S α A₀ ≤ max (sublevelLowerBound S α A₀) _
  exact le_max_left _ _

/-- Strict positivity of `sublevelUpperBound`. -/
theorem sublevelUpperBound_pos (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) :
    0 < sublevelUpperBound S α A₀ :=
  (sublevelLowerBound_pos S α A₀).trans_le (sublevelLowerBound_le_upperBound S α A₀)

omit [DecidableEq n] in
private lemma trace_mul_nonneg_of_posSemidef {S A : Matrix n n ℝ}
    (hS : S.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (S * A).trace := by
  obtain ⟨B, rfl⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hA
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hSsymm : Sᵀ = S := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hrow : (B * (S * Bᵀ)) i i = (B.row i) ⬝ᵥ (S *ᵥ B.row i) := by
    simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply, row_apply]
  rw [hrow]
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (B.row i)

omit [DecidableEq n] in
private lemma trace_le_entryL1Norm (A : Matrix n n ℝ) : A.trace ≤ A.entryL1Norm := by
  rw [Matrix.trace, entryL1Norm_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc A i i ≤ |A i i| := le_abs_self _
    _ ≤ ∑ j : n, |A i j| := Finset.single_le_sum (fun j _ ↦ abs_nonneg (A i j)) (Finset.mem_univ i)

private lemma loewner_bounds_of_eigenvalues [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosDef)
    {β γ : ℝ}
    (heig : ∀ i : n, β ≤ hA.isHermitian.eigenvalues i ∧ hA.isHermitian.eigenvalues i ≤ γ) :
    A ∈ loewnerBox β γ := by
  have hAh : A.IsHermitian := hA.isHermitian
  rw [mem_loewnerBox_iff]
  refine ⟨?_, ?_⟩
  · rw [← le_minEig_iff_smul_one_le hAh]
    obtain ⟨i₀, hi₀⟩ := (Matrix.IsHermitian.isLeast_range_eigenvalues_minEigenvalue hAh).1
    have hmin_eq : minEig A = Matrix.IsHermitian.minEigenvalue hAh := by
      rw [minEig_def]
      apply le_antisymm
      · refine csInf_le ⟨Matrix.IsHermitian.minEigenvalue hAh, ?_⟩ ⟨hAh.eigenvectorBasis i₀,
          hAh.eigenvectorBasis.norm_eq_one i₀, ?_⟩
        · rintro r ⟨v, hv, hr⟩
          simpa [RCLike.re_to_real, hv, hr] using
            Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hAh v
        · rw [← hi₀, ← Matrix.toEuclideanCLM_apply, inner_toEuclideanCLM]
          simpa [RCLike.re_to_real, star_trivial, toEuclideanCLM_apply] using
            hAh.eigenvalues_eq i₀
      · refine le_csInf ?_ ?_
        · obtain ⟨k₀⟩ := ‹Nonempty n›
          exact ⟨_, EuclideanSpace.single k₀ (1 : ℝ), by simp [PiLp.norm_single], rfl⟩
        · rintro r ⟨v, hv, rfl⟩
          simpa [RCLike.re_to_real, hv] using
            Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hAh v
    rw [hmin_eq, ← hi₀]
    exact (heig i₀).1
  · have hγ_herm : (γ • (1 : Matrix n n ℝ)).IsHermitian := by
      rw [isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_one]
    rw [le_iff_forall_inner_toEuclideanLin_le hAh hγ_herm]
    intro x
    have hup := Matrix.IsHermitian.re_inner_le_maxEigenvalue_mul_norm_sq hAh x
    simp only [RCLike.re_to_real] at hup
    obtain ⟨i₁, hi₁⟩ := (Matrix.IsHermitian.isGreatest_range_eigenvalues_maxEigenvalue hAh).1
    have hmax_le : Matrix.IsHermitian.maxEigenvalue hAh ≤ γ := by
      rw [← hi₁]; exact (heig i₁).2
    have hγx : ⟪x, (γ • (1 : Matrix n n ℝ)).toEuclideanLin x⟫_ℝ = γ * ‖x‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right,
        show (1 : Matrix n n ℝ).toEuclideanLin x = x by simp [toEuclideanLin, toLpLin_one],
        real_inner_self_eq_norm_sq]
    rw [hγx]
    exact hup.trans (mul_le_mul_of_nonneg_right hmax_le (sq_nonneg _))

/-- Sublevel Loewner enclosure: when `S` is positive semidefinite and `0 < α`, the sublevel set
`glassoSublevel S α A₀` is contained in
`loewnerBox (sublevelLowerBound S α A₀) (sublevelUpperBound S α A₀)`. -/
theorem glassoSublevel_subset_loewnerBox {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ}
    (hα : 0 < α) (A₀ : Matrix n n ℝ) :
    glassoSublevel S α A₀ ⊆
      loewnerBox (sublevelLowerBound S α A₀) (sublevelUpperBound S α A₀) := by
  intro A ⟨hA, hFA⟩
  by_cases hn : Nonempty n
  · set lam : n → ℝ := hA.isHermitian.eigenvalues
    have hlam_pos : ∀ i : n, 0 < lam i := fun i ↦ hA.eigenvalues_pos i
    have hdet : Real.log A.det = ∑ i : n, Real.log (lam i) := by
      have hd : A.det = ∏ i : n, lam i := by
        simpa [lam] using hA.isHermitian.det_eq_prod_eigenvalues
      rw [hd, Real.log_prod fun i _ ↦ (hlam_pos i).ne']
    have htr_A : A.trace = ∑ i : n, lam i := by
      simpa [lam] using hA.isHermitian.trace_eq_sum_eigenvalues
    have htr_SA : 0 ≤ (S * A).trace := trace_mul_nonneg_of_posSemidef hS hA.posSemidef
    have htr_l1 : A.trace ≤ A.entryL1Norm := trace_le_entryL1Norm A
    have hsum_le : ∑ i : n, (α * lam i - Real.log (lam i)) ≤ glassoObj S α A₀ := by
      have heq : ∑ i : n, (α * lam i - Real.log (lam i)) =
          -Real.log A.det + α * A.trace := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← htr_A, ← hdet]
        ring
      rw [heq]
      have hα_tr : α * A.trace ≤ α * A.entryL1Norm := mul_le_mul_of_nonneg_left htr_l1 hα.le
      rw [glassoObj_def, glassoSmooth_def] at hFA
      linarith
    have hterm_lb : ∀ i : n, 1 + Real.log α ≤ α * lam i - Real.log (lam i) := fun i ↦ by
      have hlog := Real.log_le_sub_one_of_pos (mul_pos hα (hlam_pos i))
      rw [Real.log_mul hα.ne' (hlam_pos i).ne'] at hlog
      linarith
    set M₀ : ℝ := glassoObj S α A₀ - ((Fintype.card n : ℝ) - 1) * (1 + Real.log α)
    have hcard_pos : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
    refine loewner_bounds_of_eigenvalues hA fun j ↦ ?_
    have hj_le : α * lam j - Real.log (lam j) ≤ M₀ := by
      have herase := Finset.add_sum_erase Finset.univ (fun i ↦ α * lam i - Real.log (lam i))
        (Finset.mem_univ j)
      have hrest : ((Fintype.card n : ℝ) - 1) * (1 + Real.log α) ≤
          ∑ i ∈ Finset.univ.erase j, (α * lam i - Real.log (lam i)) := by
        calc ((Fintype.card n : ℝ) - 1) * (1 + Real.log α)
            = ∑ _i ∈ Finset.univ.erase j, (1 + Real.log α) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
                nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
          _ ≤ ∑ i ∈ Finset.univ.erase j, (α * lam i - Real.log (lam i)) :=
              Finset.sum_le_sum fun i _ ↦ hterm_lb i
      dsimp only [M₀]
      linarith
    refine ⟨?_, ?_⟩
    · have hneglog : -Real.log (lam j) ≤ M₀ := by linarith [mul_pos hα (hlam_pos j)]
      rw [sublevelLowerBound_def]
      dsimp only [M₀] at hneglog
      simpa only [Real.exp_log (hlam_pos j)] using
        Real.exp_le_exp.mpr (by linarith : -M₀ ≤ Real.log (lam j))
    · have hα2 : 0 < α / 2 := half_pos hα
      have hlog2 := Real.log_le_sub_one_of_pos (mul_pos hα2 (hlam_pos j))
      rw [Real.log_mul hα2.ne' (hlam_pos j).ne'] at hlog2
      have hhalf : (α / 2) * lam j ≤ M₀ - 1 - Real.log (α / 2) := by linarith
      have hup : lam j ≤ (2 / α) * (M₀ - 1 - Real.log (α / 2)) := by
        have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 / α)
        have hcancel : (2 / α) * ((α / 2) * lam j) = lam j := by field_simp [hα.ne']
        linarith
      change lam j ≤ max (sublevelLowerBound S α A₀) ((2 / α) * (M₀ - 1 - Real.log (α / 2)))
      exact hup.trans (le_max_right _ _)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [mem_loewnerBox_iff, Matrix.le_iff, Matrix.le_iff]
    refine ⟨?_, ?_⟩ <;> rw [Subsingleton.elim (_ - _) 0] <;> exact PosSemidef.zero

/-- **Existence and uniqueness of the Graphical Lasso global minimizer**: for positive
semidefinite `S` and `0 < α`, `glassoObj S α` admits a unique minimizer `AStar` over all
positive-definite matrices `{A | A.PosDef}`. -/
theorem existsUnique_glassoMinimizer {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    ∃! AStar : Matrix n n ℝ,
      AStar.PosDef ∧ IsMinOn (glassoObj S α) {A : Matrix n n ℝ | A.PosDef} AStar := by
  let A₀ : Matrix n n ℝ := gistaInit S α
  have hA₀ : A₀.PosDef := posDef_gistaInit hS hα
  let β : ℝ := sublevelLowerBound S α A₀
  let γ : ℝ := sublevelUpperBound S α A₀
  have hβ_pos : 0 < β := sublevelLowerBound_pos S α A₀
  let K : Set (Matrix n n ℝ) := loewnerBox β γ
  have hA₀_sub : A₀ ∈ glassoSublevel S α A₀ := ⟨hA₀, le_rfl⟩
  have hA₀_K : A₀ ∈ K := glassoSublevel_subset_loewnerBox hS hα A₀ hA₀_sub
  have hcont : ContinuousOn (glassoObj S α) K := by
    have hlog : ContinuousOn (fun A : Matrix n n ℝ ↦ -Real.log A.det) K := by
      refine ContinuousOn.neg (Real.continuousOn_log.comp continuous_id.matrix_det.continuousOn ?_)
      intro A hA
      exact (posDef_of_mem_loewnerBox hβ_pos hA).det_pos.ne'
    have htr : Continuous (fun A : Matrix n n ℝ ↦ (S * A).trace) :=
      (continuous_const.matrix_mul continuous_id).matrix_trace
    have hl1 : Continuous (fun A : Matrix n n ℝ ↦ α * A.entryL1Norm) :=
      continuous_const.mul continuous_entryL1Norm
    have heq : glassoObj S α = fun A ↦ (-Real.log A.det + (S * A).trace) + α * A.entryL1Norm :=
      funext fun A ↦ by rw [glassoObj_def, glassoSmooth_def]
    rw [heq]
    exact (hlog.add htr.continuousOn).add hl1.continuousOn
  obtain ⟨AStar, hAStar_K, hmin_K⟩ := (isCompact_loewnerBox β γ).exists_isMinOn ⟨A₀, hA₀_K⟩ hcont
  have hAStar_pd : AStar.PosDef := posDef_of_mem_loewnerBox hβ_pos hAStar_K
  have hmin_all : IsMinOn (glassoObj S α) {A : Matrix n n ℝ | A.PosDef} AStar := by
    intro A hA
    by_cases hle : glassoObj S α A ≤ glassoObj S α A₀
    · exact hmin_K (glassoSublevel_subset_loewnerBox hS hα A₀ ⟨hA, hle⟩)
    · push Not at hle
      exact (hmin_K hA₀_K).trans hle.le
  exact ⟨AStar, ⟨hAStar_pd, hmin_all⟩, fun B ⟨hB_pd, hB_min⟩ ↦
    eq_of_isMinOn_glassoObj_posDef S hα.le hB_pd hAStar_pd hB_min hmin_all⟩

/-- The unique positive-definite global minimizer
$\hat{\Sigma}^{-1} = \mathrm{arg\,min}_{A \succ 0} F(A)$ of the Graphical Lasso objective. -/
def glassoMinimizer {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    Matrix n n ℝ :=
  (existsUnique_glassoMinimizer hS hα).choose

/-- Specification of `glassoMinimizer`: it is positive definite and minimizes `glassoObj S α`
over `{A | A.PosDef}`. -/
theorem glassoMinimizer_spec {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (glassoMinimizer hS hα).PosDef ∧
      IsMinOn (glassoObj S α) {A : Matrix n n ℝ | A.PosDef} (glassoMinimizer hS hα) := by
  exact (existsUnique_glassoMinimizer hS hα).choose_spec.1

/-- Uniqueness characterization of `glassoMinimizer`. -/
theorem eq_glassoMinimizer_of_isMinOn {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α)
    {A : Matrix n n ℝ} (hA : A.PosDef)
    (hmin : IsMinOn (glassoObj S α) {X : Matrix n n ℝ | X.PosDef} A) :
    A = glassoMinimizer hS hα :=
  (existsUnique_glassoMinimizer hS hα).unique ⟨hA, hmin⟩ (glassoMinimizer_spec hS hα)

end SublevelAndMinimizer

end ConvexityAndCompactness

end Papers.arxiv_2205_10027
