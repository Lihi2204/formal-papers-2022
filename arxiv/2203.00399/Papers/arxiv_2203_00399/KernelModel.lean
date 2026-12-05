module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Liu, Ling-Wei Huang, Yuan-Hai Shao,
   Wei-Jie Chen, Chun-Na Li, "Nonlinear Kernel Support Vector Machine with 0-1 Soft Margin
   Loss", arXiv:2203.00399 (v1), https://arxiv.org/abs/2203.00399. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00399.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Filter.Extr
public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.ReproducingKernel.ProductKernel

/-!
# Kernel Functions, Nonparametric Representer Theorem, and $L_{0/1}$-KSVM Modeling

This module formalizes Sections 2.2 and 3.1 together with Appendix A.1 of `arXiv:2203.00399v1`
under standard Lean axioms:

1. **Kernel functions and standard examples**: equivalence of feature-map kernels
   (`IsKernelFunction`) with positive-semidefinite matrices (`Matrix.PosSemidef`), scalar
   positive-semidefinite kernels (`RKHS.IsPsdKernel`), and scalar reproducing kernel Hilbert
   spaces (`RKHS`); symmetry and diagonal nonnegativity; concrete linear, polynomial, and
   Gaussian kernels (`linearKernel`, `polyKernel`, `paperGaussianKernel`); strict positive
   definiteness and determinant invertibility of $\mathbf{K}$ and $\widetilde{\mathbf{K}}$ on
   distinct training inputs; and non-positive-semidefiniteness of the hyperbolic-tangent sigmoid
   function (`sigmoidFunction`) whenever $\theta < 0$.
2. **Nonparametric representer theorem in RKHS**: norm expansion of finite and countable kernel
   combinations, the extended-real regularized risk functional `erealRegRisk`, the unweighted
   representer theorem, the label-weighted representer theorem with its real-valued and
   `RKHS.OfKernel` specializations, and genuine-carrier counterexamples showing that both
   nonzero labels ($y_i \ne 0$) and finiteness of the empirical cost at the minimizer
   ($c(\dots) \ne +\infty$) are indispensable.
3. **Reduction of RKHS 0-1 regularization to $L_{0/1}$-KSVM**: exact objective, decision
   surface, and global-minimizer equivalence between the infinite-dimensional RKHS 0-1 soft-margin
   problem (`rkhsKSVMObjective`) on augmented points $\widetilde{\mathbf{x}}_i$ and the
   finite-dimensional $L_{0/1}$-KSVM problem (`ksvmObjective` on `ksvmFeasibleSet`).
4. **Degeneracy under the linear kernel**: exact matrix factorization
   $\widetilde{\mathbf{K}} = \widetilde{A}\widetilde{A}^\top$, algebraic equivalence of the
   quadratic regularizer, objective, feasible set, and decision function with the bias-regularized
   linear $L_{0/1}$-SVM (`biasRegLinearSVMObjective`), and full equivalence of constrained global
   minimizers via orthogonal projection onto $\mathrm{range}(\widetilde{A}^\top)$.

## Main declarations

* `Papers.arxiv_2203_00399.isKernelFunction_iff_posSemidef`,
  `Papers.arxiv_2203_00399.isKernelFunction_iff_isPsdKernel`
* `Papers.arxiv_2203_00399.linearKernel`, `Papers.arxiv_2203_00399.polyKernel`,
  `Papers.arxiv_2203_00399.paperGaussianKernel`, `Papers.arxiv_2203_00399.sigmoidFunction`,
  `Papers.arxiv_2203_00399.not_isKernelFunction_sigmoidFunction`
* `Papers.arxiv_2203_00399.posDef_ksvmGramMatrix`,
  `Papers.arxiv_2203_00399.posDef_ksvmTildeK`,
  `Papers.arxiv_2203_00399.isUnit_det_ksvmTildeK`
* `Papers.arxiv_2203_00399.rkhs_norm_sq_sum_kerFun`,
  `Papers.arxiv_2203_00399.erealRegRisk`,
  `Papers.arxiv_2203_00399.unweighted_representer_theorem`,
  `Papers.arxiv_2203_00399.nonparametric_representer_theorem`,
  `Papers.arxiv_2203_00399.not_nonparametric_representer_of_zero_label`,
  `Papers.arxiv_2203_00399.not_nonparametric_representer_of_top_cost`
* `Papers.arxiv_2203_00399.rkhsKSVMObjective`,
  `Papers.arxiv_2203_00399.rkhsDecisionVec`,
  `Papers.arxiv_2203_00399.rkhsKSVMObjective_rkhsDecisionVec_eq_ksvmObjective`,
  `Papers.arxiv_2203_00399.exists_ksvm_globalMin_of_rkhs_globalMin`,
  `Papers.arxiv_2203_00399.rkhs_globalMin_of_ksvm_globalMin`
* `Papers.arxiv_2203_00399.linearWeightOfAlpha`,
  `Papers.arxiv_2203_00399.linearBiasOfAlpha`,
  `Papers.arxiv_2203_00399.ksvmTildeK_linearKernel`,
  `Papers.arxiv_2203_00399.ksvm_linearKernel_globalMin_iff`,
  `Papers.arxiv_2203_00399.exists_alpha_of_biasRegLinearSVM_globalMin`

## Source correspondence

* `L01-KSVM.tex` (`arXiv:2203.00399v1`):
  - Definition 2 (`\label{kernel f1}`, `L295-301`): feature-map kernels and standard polynomial,
    Gaussian, and sigmoid examples.
  - Theorem 2 (`\label{NPtheorem}`, `\label{rrkhs}`, `\label{rrkhs1}`, `L310-334`): RKHS norm
    identity and nonparametric representation theorem.
  - Section 3.1 (`\label{gksvmnew}`, `\label{triformulate1new}`, `L341-372`): derivation of
    $L_{0/1}$-KSVM from RKHS regularized risk minimization on augmented inputs.
  - Proposition 1 (`\label{Dtheorem}`, `L374-378`) and Appendix A.1 (`\label{proof222}`,
    `L1059-1062`): degeneracy of $L_{0/1}$-KSVM under the linear kernel to bias-regularized
    $L_{0/1}$-SVM.
  - See `README.md#formalization-notes` for notes on the sigmoid kernel example (`L301`) and
    nonzero-label / finite-cost hypotheses in Theorem 2.
-/

public noncomputable section

namespace Papers.arxiv_2203_00399

open Matrix Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

universe u

/-! ### 1. Feature-map kernels, RKHS equivalences, and standard kernel families -/

/-- A binary scalar function `k : X → X → ℝ` admits a real pre-inner-product feature map if and
only if it is positive semidefinite as an `X × X` real kernel matrix. -/
theorem isKernelFunction_iff_posSemidef {X : Type u} {k : X → X → ℝ} :
    IsKernelFunction k ↔ Matrix.PosSemidef k := by
  have htfae :
      (∃ (H : Type u) (_ : SeminormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (Φ : X → H),
          ∀ x₁ x₂ : X, ⟪Φ x₁, Φ x₂⟫_ℝ = k x₁ x₂) ↔ Matrix.PosSemidef k :=
    (TauCeti.posSemidef_feature_rkhs_tfae (𝕜 := ℝ) k).out 3 1
  refine Iff.trans ?_ htfae
  rw [isKernelFunction_def]
  constructor
  · rintro ⟨H, h1, h2, Φ, hΦ⟩
    exact ⟨H, h1, h2, Φ, fun x₁ x₂ ↦ (hΦ x₁ x₂).symm⟩
  · rintro ⟨H, h1, h2, Φ, hΦ⟩
    exact ⟨H, h1, h2, Φ, fun x₁ x₂ ↦ (hΦ x₁ x₂).symm⟩

/-- A binary scalar function `k : X → X → ℝ` is a feature-map kernel if and only if it is the
reproducing kernel of a complete real scalar reproducing kernel Hilbert space on `X`. -/
theorem isKernelFunction_iff_exists_rkhs {X : Type u} {k : X → X → ℝ} :
    IsKernelFunction k ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ),
        ∀ x₁ x₂ : X, RKHS.kernel H x₁ x₂ 1 = k x₁ x₂ :=
  isKernelFunction_iff_posSemidef.trans
    ((TauCeti.posSemidef_feature_rkhs_tfae (𝕜 := ℝ) k).out 1 4)

/-- A binary scalar function `k : X → X → ℝ` is a feature-map kernel if and only if it is
symmetric and every finite `Fin T`-indexed Gram matrix is positive semidefinite. -/
theorem isKernelFunction_iff_isPsdKernel {X : Type u} {k : X → X → ℝ} :
    IsKernelFunction k ↔ RKHS.IsPsdKernel k := by
  constructor
  · intro hk
    have hpsd : (Matrix.of k).PosSemidef := isKernelFunction_iff_posSemidef.mp hk
    rw [isKernelFunction_def] at hk
    rcases hk with ⟨H, _, _, Φ, hΦ⟩
    rw [RKHS.isPsdKernel_iff]
    refine ⟨fun z₁ z₂ ↦ ?_, fun T z ↦ ?_⟩
    · rw [hΦ, hΦ, real_inner_comm]
    · have hsub : RKHS.gramMatrix k z = (Matrix.of k).submatrix z z := by
        ext i j
        simp [RKHS.gramMatrix_apply]
      rw [hsub]
      exact hpsd.submatrix z
  · intro hk
    let _ : Fact (RKHS.toOpKernel k).PosSemidef := ⟨hk.posSemidef_toOpKernel⟩
    rw [isKernelFunction_iff_posSemidef]
    refine TauCeti.posSemidef_of_inner_eq
      (Φ₀ := fun x ↦ RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) x 1) fun x y ↦ ?_
    rw [RKHS.inner_kerFun_one_kerFun_one, hk.symm y x]

/-- Every feature-map kernel is symmetric in its two arguments. -/
theorem IsKernelFunction.symm {X : Type u} {k : X → X → ℝ} (hk : IsKernelFunction k)
    (x₁ x₂ : X) : k x₁ x₂ = k x₂ x₁ :=
  (isKernelFunction_iff_isPsdKernel.mp hk).symm x₁ x₂

/-- Every feature-map kernel has nonnegative diagonal values `0 ≤ k x x`. -/
theorem IsKernelFunction.diag_nonneg {X : Type u} {k : X → X → ℝ} (hk : IsKernelFunction k)
    (x : X) : 0 ≤ k x x :=
  (isKernelFunction_iff_isPsdKernel.mp hk).diag_nonneg x

/-- Pointwise (Hadamard) product of two feature-map kernels on the same space is a feature-map
kernel. -/
theorem IsKernelFunction.mul {X : Type u} {k₁ k₂ : X → X → ℝ}
    (hk₁ : IsKernelFunction k₁) (hk₂ : IsKernelFunction k₂) :
    IsKernelFunction (fun x₁ x₂ ↦ k₁ x₁ x₂ * k₂ x₁ x₂) := by
  rw [isKernelFunction_iff_isPsdKernel] at hk₁ hk₂ ⊢
  have hprod := hk₁.prod hk₂
  rw [RKHS.isPsdKernel_iff]
  refine ⟨fun z₁ z₂ ↦ by simp [hk₁.symm z₁ z₂, hk₂.symm z₁ z₂], fun T z ↦ ?_⟩
  have hgram : RKHS.gramMatrix (fun x₁ x₂ ↦ k₁ x₁ x₂ * k₂ x₁ x₂) z =
      RKHS.gramMatrix (RKHS.prodKernel k₁ k₂) (fun i ↦ (z i, z i)) := by
    ext i j
    simp [RKHS.gramMatrix_apply, RKHS.prodKernel_apply]
  rw [hgram]
  exact hprod.posSemidef_gramMatrix (fun i ↦ (z i, z i))

/-- Standard linear kernel $k(x, x') = \langle x, x' \rangle_{\mathbb{R}}$ on a real inner product
space. -/
def linearKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x x' : E) : ℝ :=
  ⟪x, x'⟫_ℝ

theorem linearKernel_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    linearKernel (E := E) = fun x x' ↦ ⟪x, x'⟫_ℝ := by rfl

@[simp]
theorem linearKernel_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x x' : E) : linearKernel x x' = ⟪x, x'⟫_ℝ := by rfl

/-- The linear kernel is a valid feature-map kernel via the identity feature map. -/
theorem isKernelFunction_linearKernel {E : Type u} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsKernelFunction (linearKernel (E := E)) := by
  rw [isKernelFunction_def]
  exact ⟨E, inferInstance, inferInstance, id, fun _ _ ↦ rfl⟩

/-- Homogeneous polynomial kernel $k(x, x') = \langle x, x' \rangle_{\mathbb{R}}^d$ of degree
`d : ℕ` on a real inner product space. -/
def polyKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (x x' : E) : ℝ :=
  ⟪x, x'⟫_ℝ ^ d

theorem polyKernel_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) :
    polyKernel (E := E) d = fun x x' ↦ ⟪x, x'⟫_ℝ ^ d := by rfl

@[simp]
theorem polyKernel_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) (x x' : E) : polyKernel d x x' = ⟪x, x'⟫_ℝ ^ d := by rfl

/-- Degree-`1` polynomial kernel coincides with `linearKernel`. -/
theorem polyKernel_one {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    polyKernel (E := E) 1 = linearKernel := by
  ext x x'
  simp

/-- Identification of `polyKernel d` on a normed real inner product space with the canonical
polynomial kernel `RKHS.polyKernel 1 0 d`. -/
theorem polyKernel_eq_rkhsPolyKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℕ) : polyKernel (E := E) d = RKHS.polyKernel 1 0 d := by
  ext x x'
  simp [RKHS.polyKernel_apply]

/-- For every degree `d : ℕ`, the homogeneous polynomial kernel `polyKernel d` is a feature-map
kernel. -/
theorem isKernelFunction_polyKernel {E : Type u} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d : ℕ) : IsKernelFunction (polyKernel (E := E) d) := by
  induction d with
  | zero =>
    rw [isKernelFunction_iff_posSemidef]
    refine TauCeti.posSemidef_of_inner_eq (E₀ := ℝ) (Φ₀ := fun _ : E ↦ (1 : ℝ)) fun x x' ↦ ?_
    simp [polyKernel_apply]
  | succ d ih =>
    have heq : polyKernel (E := E) (d + 1) =
        fun x x' ↦ polyKernel d x x' * linearKernel x x' := by
      ext x x'
      simp [pow_succ]
    rw [heq]
    exact ih.mul isKernelFunction_linearKernel

/-- Gaussian radial basis kernel $k(x, x') = \exp(-\|x - x'\|^2 / (2 \sigma^2))$ with bandwidth
parameter `σ : ℝ`. -/
def paperGaussianKernel {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x x' : E) : ℝ :=
  Real.exp (-‖x - x'‖ ^ 2 / (2 * σ ^ 2))

theorem paperGaussianKernel_def {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) :
    paperGaussianKernel (E := E) σ = fun x x' ↦ Real.exp (-‖x - x'‖ ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp]
theorem paperGaussianKernel_apply {E : Type*} [SeminormedAddCommGroup E] (σ : ℝ) (x x' : E) :
    paperGaussianKernel σ x x' = Real.exp (-‖x - x'‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Identification of `paperGaussianKernel σ` with `RKHS.gaussianKernel (√2 * σ)`. -/
theorem paperGaussianKernel_eq_gaussianKernel {E : Type*} [NormedAddCommGroup E] (σ : ℝ) :
    paperGaussianKernel (E := E) σ = RKHS.gaussianKernel (√2 * σ) := by
  ext x x'
  rw [paperGaussianKernel_apply, RKHS.gaussianKernel_def]
  congr 1
  have hsq : (√2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]
  ring

/-- For every bandwidth `σ : ℝ`, `paperGaussianKernel σ` is a valid feature-map kernel on any real
inner product space. -/
theorem isKernelFunction_paperGaussianKernel {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) : IsKernelFunction (paperGaussianKernel (E := E) σ) := by
  rw [isKernelFunction_iff_isPsdKernel, paperGaussianKernel_eq_gaussianKernel]
  exact RKHS.isPsdKernel_gaussianKernel (√2 * σ)

/-- For every `σ > 0`, `paperGaussianKernel σ` is a strictly positive-definite kernel on any real
inner product space. -/
theorem isStrictPdKernel_paperGaussianKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : ℝ} (hσ : 0 < σ) :
    RKHS.IsStrictPdKernel (paperGaussianKernel (E := E) σ) := by
  rw [paperGaussianKernel_eq_gaussianKernel]
  exact RKHS.isStrictPdKernel_gaussianKernel (by positivity)

/-- Homogeneous coordinate augmentation `augmentPoint` is injective. -/
theorem augmentPoint_injective {n : ℕ} : Function.Injective (augmentPoint (n := n)) := by
  intro z₁ z₂ h
  ext j
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v j.castSucc) h

/-- For any feature-map kernel `k`, the augmented Gram matrix `ksvmGramMatrix k x` is positive
semidefinite. -/
theorem posSemidef_ksvmGramMatrix {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : IsKernelFunction k) (x : Fin m → EuclideanSpace ℝ (Fin n)) :
    (ksvmGramMatrix k x).PosSemidef := by
  have hgram : ksvmGramMatrix k x = RKHS.gramMatrix k (fun i ↦ augmentPoint (x i)) := by
    ext i j
    simp [RKHS.gramMatrix_apply]
  rw [hgram]
  exact (isKernelFunction_iff_isPsdKernel.mp hk).posSemidef_gramMatrix _

/-- For any feature-map kernel `k` and any label vector `y`, `ksvmTildeK k x y` is positive
semidefinite. -/
theorem posSemidef_ksvmTildeK {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : IsKernelFunction k) (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    (ksvmTildeK k x y).PosSemidef := by
  rw [ksvmTildeK_def]
  have hct : (labelDiag y)ᴴ = labelDiag y := by
    rw [labelDiag_def, Matrix.diagonal_conjTranspose]
    rfl
  nth_rw 1 [← hct]
  exact (posSemidef_ksvmGramMatrix hk x).conjTranspose_mul_mul_same (labelDiag y)

/-- For any strictly positive-definite kernel `k` and injective training inputs `x`, the augmented
Gram matrix `ksvmGramMatrix k x` is strictly positive definite. -/
theorem posDef_ksvmGramMatrix {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : RKHS.IsStrictPdKernel k) {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : Function.Injective x) :
    (ksvmGramMatrix k x).PosDef := by
  have hgram : ksvmGramMatrix k x = RKHS.gramMatrix k (fun i ↦ augmentPoint (x i)) := by
    ext i j
    simp [RKHS.gramMatrix_apply]
  rw [hgram]
  exact hk.posDef_gramMatrix (augmentPoint_injective.comp hx)

/-- For any strictly positive-definite kernel `k`, injective training inputs `x`, and binary
labels `y`, the label-conjugated kernel matrix `ksvmTildeK k x y` is strictly positive
definite. -/
theorem posDef_ksvmTildeK {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : RKHS.IsStrictPdKernel k) {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : Function.Injective x) {y : Fin m → ℝ} (hy : IsBinaryLabelVec y) :
    (ksvmTildeK k x y).PosDef := by
  rw [ksvmTildeK_def]
  have hct : (labelDiag y)ᴴ = labelDiag y := by
    rw [labelDiag_def, Matrix.diagonal_conjTranspose]
    rfl
  have hinj : Function.Injective (labelDiag y).mulVec := by
    intro u v huv
    ext i
    have hi := congrFun huv i
    simp only [labelDiag_def, Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hy.ne_zero i) hi
  nth_rw 1 [← hct]
  exact (posDef_ksvmGramMatrix hk hx).conjTranspose_mul_mul_same hinj

/-- Under a strictly positive-definite kernel, injective training inputs, and binary labels,
`ksvmTildeK k x y` has invertible determinant. -/
theorem isUnit_det_ksvmTildeK {m n : ℕ}
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : RKHS.IsStrictPdKernel k) {x : Fin m → EuclideanSpace ℝ (Fin n)}
    (hx : Function.Injective x) {y : Fin m → ℝ} (hy : IsBinaryLabelVec y) :
    IsUnit (ksvmTildeK k x y).det :=
  isUnit_iff_ne_zero.mpr (posDef_ksvmTildeK hk hx hy).det_pos.ne'

/-- Specialization of strict positive definiteness and determinant invertibility of
`ksvmTildeK` to `paperGaussianKernel σ` for `σ > 0`. -/
theorem posDef_ksvmTildeK_paperGaussianKernel {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hx : Function.Injective x)
    {y : Fin m → ℝ} (hy : IsBinaryLabelVec y) :
    (ksvmTildeK (paperGaussianKernel σ) x y).PosDef ∧
      IsUnit (ksvmTildeK (paperGaussianKernel σ) x y).det :=
  ⟨posDef_ksvmTildeK (isStrictPdKernel_paperGaussianKernel hσ) hx hy,
    isUnit_det_ksvmTildeK (isStrictPdKernel_paperGaussianKernel hσ) hx hy⟩

/-- Hyperbolic-tangent sigmoid function
$k(x, x') = \tanh(\beta \langle x, x' \rangle + \theta)$. -/
def sigmoidFunction {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β θ : ℝ) (x x' : E) : ℝ :=
  Real.tanh (β * ⟪x, x'⟫_ℝ + θ)

theorem sigmoidFunction_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β θ : ℝ) :
    sigmoidFunction (E := E) β θ = fun x x' ↦ Real.tanh (β * ⟪x, x'⟫_ℝ + θ) := by rfl

@[simp]
theorem sigmoidFunction_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β θ : ℝ) (x x' : E) :
    sigmoidFunction β θ x x' = Real.tanh (β * ⟪x, x'⟫_ℝ + θ) := by rfl

/-- For every real slope `β` and negative offset `θ < 0`, `sigmoidFunction β θ` is not a
feature-map kernel on any real inner product space because its diagonal value at `0` is
`Real.tanh θ < 0`. -/
theorem not_isKernelFunction_sigmoidFunction {E : Type u} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (β : ℝ) {θ : ℝ} (hθ : θ < 0) :
    ¬ IsKernelFunction (sigmoidFunction (E := E) β θ) := by
  intro hk
  have hdiag : 0 ≤ sigmoidFunction β θ (0 : E) 0 := hk.diag_nonneg 0
  simp only [sigmoidFunction_apply, inner_zero_left, mul_zero, zero_add] at hdiag
  have hexp : Real.exp θ < Real.exp (-θ) := Real.exp_lt_exp.mpr (by linarith)
  have hsinh : Real.sinh θ < 0 := by
    rw [Real.sinh_eq]
    linarith
  have hcosh : 0 < Real.cosh θ := Real.cosh_pos θ
  have htanh : Real.tanh θ < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos hsinh hcosh
  exact htanh.not_ge hdiag

/-! ### 2. Nonparametric representer theorem and counterexamples in RKHS -/

private lemma rkhs_kernel_one_eq_inner {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_ℝ := by
  simp

private lemma rkhs_kernel_one_symm {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (x y : X) :
    RKHS.kernel H x y 1 = RKHS.kernel H y x 1 := by
  rw [rkhs_kernel_one_eq_inner, rkhs_kernel_one_eq_inner, real_inner_comm]

/-- Squared-norm expansion of a finite linear combination of reproducing kernel sections in a real
scalar RKHS: `‖∑ i, β i • kerFun H (z i) 1‖^2 = ∑ i, ∑ j, β i * β j * kernel H (z i) (z j) 1`. -/
theorem rkhs_norm_sq_sum_kerFun {m : ℕ} {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (β : Fin m → ℝ) (z : Fin m → X) :
    ‖∑ i : Fin m, β i • RKHS.kerFun H (z i) 1‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, β i * β j * RKHS.kernel H (z i) (z j) 1 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← rkhs_kernel_one_eq_inner (z j) (z i),
    rkhs_kernel_one_symm (z j) (z i)]
  ring

/-- Countable-series version of the RKHS squared-norm expansion: if
`∑' i, β i • kerFun H (z i) 1` converges to `f` in `H`, then the finite double partial sums of
`β i * β j * kernel H (z i) (z j) 1` converge to `‖f‖ ^ 2`. -/
theorem rkhs_norm_sq_hasSum_kerFun {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {β : ℕ → ℝ} {z : ℕ → X} {f : H}
    (hf : HasSum (fun i : ℕ ↦ β i • RKHS.kerFun H (z i) 1) f) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      β i * β j * RKHS.kernel H (z i) (z j) 1) atTop (𝓝 (‖f‖ ^ 2)) := by
  have hpart : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, β i • RKHS.kerFun H (z i) 1)
      atTop (𝓝 f) := hf.tendsto_sum_nat
  have hnorm : Tendsto (fun N : ℕ ↦ ‖∑ i ∈ Finset.range N, β i • RKHS.kerFun H (z i) 1‖ ^ 2)
      atTop (𝓝 (‖f‖ ^ 2)) := (hpart.norm).pow 2
  refine hnorm.congr fun N ↦ ?_
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← rkhs_kernel_one_eq_inner (z j) (z i),
    rkhs_kernel_one_symm (z j) (z i)]
  ring

/-- Extended-real regularized risk functional
`c ((x₁, y₁, f(x₁)), …, (xₘ, yₘ, f(xₘ))) + g(‖f‖)` on a real scalar RKHS `H`. -/
def erealRegRisk {m : ℕ} {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (x : Fin m → X) (y : Fin m → ℝ)
    (c : (Fin m → X × ℝ × ℝ) → EReal) (g : ℝ → ℝ) (f : H) : EReal :=
  c (fun i ↦ (x i, y i, f (x i))) + (g ‖f‖ : EReal)

theorem erealRegRisk_def {m : ℕ} {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (x : Fin m → X) (y : Fin m → ℝ)
    (c : (Fin m → X × ℝ × ℝ) → EReal) (g : ℝ → ℝ) :
    erealRegRisk (H := H) x y c g =
      fun f ↦ c (fun i ↦ (x i, y i, f (x i))) + (g ‖f‖ : EReal) := by rfl

@[simp]
theorem erealRegRisk_apply {m : ℕ} {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H X ℝ] (x : Fin m → X) (y : Fin m → ℝ)
    (c : (Fin m → X × ℝ × ℝ) → EReal) (g : ℝ → ℝ) (f : H) :
    erealRegRisk x y c g f = c (fun i ↦ (x i, y i, f (x i))) + (g ‖f‖ : EReal) := by rfl

private theorem eval_sum_smul_kerFun {m : ℕ} {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (β : Fin m → ℝ) (x : Fin m → X) (z : X) :
    (∑ i : Fin m, β i • RKHS.kerFun H (x i) 1) z =
      ∑ i : Fin m, β i * RKHS.kernel H (x i) z 1 := by
  have heval := map_sum (RKHS.eval H z) (fun i : Fin m ↦ β i • RKHS.kerFun H (x i) 1) Finset.univ
  simp only [RKHS.eval_apply, map_smul, smul_eq_mul] at heval
  rw [heval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RKHS.kerFun_apply, rkhs_kernel_one_symm z (x i)]

/-- Unweighted nonparametric representer theorem: if `g` is strictly increasing on `[0, ∞)` and
`f` globally minimizes `erealRegRisk x y c g` with finite empirical cost (`≠ ⊥` and `≠ ⊤`), then
`f` lies in the finite span of the training kernel sections `RKHS.kerFun H (x i) 1`. -/
theorem unweighted_representer_theorem {m : ℕ} {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {x : Fin m → X} {y : Fin m → ℝ} {c : (Fin m → X × ℝ × ℝ) → EReal} {g : ℝ → ℝ} {f : H}
    (hg : StrictMonoOn g (Set.Ici 0)) (hc_bot : ∀ v, c v ≠ ⊥)
    (hf_top : c (fun i ↦ (x i, y i, f (x i))) ≠ ⊤)
    (hmin : IsMinOn (erealRegRisk x y c g) Set.univ f) :
    ∃ β : Fin m → ℝ, f = ∑ i : Fin m, β i • RKHS.kerFun H (x i) 1 := by
  have hmem : f ∈ RKHS.sampleSubspace H x := by
    by_contra hf_notMem
    let fProj : H := RKHS.sampleProj H x f
    have hnorm_lt : ‖fProj‖ < ‖f‖ := RKHS.norm_sampleProj_lt_of_notMem hf_notMem
    have hg_lt : (g ‖fProj‖ : EReal) < (g ‖f‖ : EReal) :=
      EReal.coe_lt_coe_iff.mpr (hg (norm_nonneg _) (norm_nonneg _) hnorm_lt)
    have hval : (fun i ↦ (x i, y i, fProj (x i))) = fun i ↦ (x i, y i, f (x i)) := by
      ext i <;> simp [fProj]
    let v₀ : Fin m → X × ℝ × ℝ := fun i ↦ (x i, y i, f (x i))
    have hcv : c v₀ = ((c v₀).toReal : EReal) := (EReal.coe_toReal hf_top (hc_bot v₀)).symm
    have hlt : erealRegRisk x y c g fProj < erealRegRisk x y c g f := by
      simp only [erealRegRisk_apply, hval]
      change c v₀ + (g ‖fProj‖ : EReal) < c v₀ + (g ‖f‖ : EReal)
      rw [hcv]
      exact EReal.add_lt_add_left_coe hg_lt (c v₀).toReal
    have hge : erealRegRisk x y c g f ≤ erealRegRisk x y c g fProj := hmin (Set.mem_univ fProj)
    exact hlt.not_ge hge
  rw [RKHS.sampleSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨β, hβ⟩ := hmem
  exact ⟨β, hβ.symm⟩

/-- Repaired label-weighted nonparametric representer theorem: under `StrictMonoOn g (Set.Ici 0)`,
`∀ v, c v ≠ ⊥`, finiteness of `c` at `f`, and nonzero labels `∀ i, y i ≠ 0`, every global
minimizer `f` of `erealRegRisk x y c g` admits coefficients `α : Fin m → ℝ` such that
`f = -∑ i, (α i * y i) • kerFun H (x i) 1` and pointwise
`f z = -∑ i, α i * y i * kernel H (x i) z 1`. -/
theorem nonparametric_representer_theorem {m : ℕ} {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {x : Fin m → X} {y : Fin m → ℝ} {c : (Fin m → X × ℝ × ℝ) → EReal} {g : ℝ → ℝ} {f : H}
    (hg : StrictMonoOn g (Set.Ici 0)) (hc_bot : ∀ v, c v ≠ ⊥)
    (hf_top : c (fun i ↦ (x i, y i, f (x i))) ≠ ⊤) (hy : ∀ i, y i ≠ 0)
    (hmin : IsMinOn (erealRegRisk x y c g) Set.univ f) :
    ∃ α : Fin m → ℝ,
      f = -∑ i : Fin m, (α i * y i) • RKHS.kerFun H (x i) 1 ∧
        ∀ z : X, f z = -∑ i : Fin m, α i * y i * RKHS.kernel H (x i) z 1 := by
  obtain ⟨β, hβ⟩ := unweighted_representer_theorem hg hc_bot hf_top hmin
  refine ⟨fun i ↦ -β i / y i, ?_, ?_⟩
  · rw [hβ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← neg_smul]
    congr 1
    rw [div_mul_cancel₀ _ (hy i), neg_neg]
  · intro z
    have hf_eq : f = -∑ i : Fin m, ((-β i / y i) * y i) • RKHS.kerFun H (x i) 1 := by
      rw [hβ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← neg_smul, div_mul_cancel₀ _ (hy i), neg_neg]
    rw [hf_eq, RKHS.coe_neg, Pi.neg_apply, eval_sum_smul_kerFun]

/-- Real-valued empirical cost specialization of `nonparametric_representer_theorem`, requiring no
finiteness side conditions on `c`. -/
theorem nonparametric_representer_theorem_real {m : ℕ} {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {x : Fin m → X} {y : Fin m → ℝ} {c : (Fin m → X × ℝ × ℝ) → ℝ} {g : ℝ → ℝ} {f : H}
    (hg : StrictMonoOn g (Set.Ici 0)) (hy : ∀ i, y i ≠ 0)
    (hmin : IsMinOn (fun h : H ↦ c (fun i ↦ (x i, y i, h (x i))) + g ‖h‖) Set.univ f) :
    ∃ α : Fin m → ℝ,
      f = -∑ i : Fin m, (α i * y i) • RKHS.kerFun H (x i) 1 ∧
        ∀ z : X, f z = -∑ i : Fin m, α i * y i * RKHS.kernel H (x i) z 1 := by
  have hminE : IsMinOn (erealRegRisk (H := H) x y (fun v ↦ (c v : EReal)) g) Set.univ f := by
    intro h hh
    change erealRegRisk x y (fun v ↦ (c v : EReal)) g f ≤
      erealRegRisk x y (fun v ↦ (c v : EReal)) g h
    simp only [erealRegRisk_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hmin hh
  exact nonparametric_representer_theorem hg (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hy
    hminE

/-- Canonical `RKHS.OfKernel` specialization of `nonparametric_representer_theorem` for any
feature-map kernel `k : X → X → ℝ` (`IsKernelFunction k`). -/
theorem nonparametric_representer_theorem_ofKernel {m : ℕ} {X : Type u} {k : X → X → ℝ}
    (hk : IsKernelFunction k)
    {x : Fin m → X} {y : Fin m → ℝ} {c : (Fin m → X × ℝ × ℝ) → EReal} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ici 0)) (hc_bot : ∀ v, c v ≠ ⊥) (hy : ∀ i, y i ≠ 0) :
    let _ : Fact (RKHS.toOpKernel k).PosSemidef :=
      ⟨(isKernelFunction_iff_isPsdKernel.mp hk).posSemidef_toOpKernel⟩
    ∀ f : RKHS.OfKernel (RKHS.toOpKernel k),
      c (fun i ↦ (x i, y i, f (x i))) ≠ ⊤ →
      IsMinOn (erealRegRisk x y c g) Set.univ f →
      ∃ α : Fin m → ℝ,
        f = -∑ i : Fin m,
          (α i * y i) • RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) (x i) 1 ∧
          ∀ z : X, f z = -∑ i : Fin m, α i * y i * k (x i) z := by
  intro _ f hf_top hmin
  obtain ⟨α, hα_vec, hα_pt⟩ := nonparametric_representer_theorem hg hc_bot hf_top hy hmin
  refine ⟨α, hα_vec, fun z ↦ ?_⟩
  rw [hα_pt z]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hker : RKHS.kernel (RKHS.OfKernel (RKHS.toOpKernel k)) (x i) z 1 = k (x i) z := by
    rw [← RKHS.kerFun_apply, RKHS.kerFun_one_apply (k := k)]
  rw [hker]

/-- Counterexample when a training label is zero (`y 0 = 0`): on `X = ℝ` with the strictly
positive-definite Gaussian kernel `RKHS.gaussianKernel 1`, `g(t) = t`, and finite real
squared-loss cost `c(v) = ((v 0).2.2 - 1)^2`, the regularized risk functional has a unique global
minimizer `f`, yet `f` admits no representation of the form `-∑ i, α i * y i * k(x i, ·)`. -/
theorem not_nonparametric_representer_of_zero_label :
    let k : ℝ → ℝ → ℝ := RKHS.gaussianKernel 1
    let _ : Fact (RKHS.toOpKernel k).PosSemidef :=
      ⟨(RKHS.isPsdKernel_gaussianKernel (E := ℝ) 1).posSemidef_toOpKernel⟩
    let H := RKHS.OfKernel (RKHS.toOpKernel k)
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let y : Fin 1 → ℝ := fun _ ↦ 0
    let c : (Fin 1 → ℝ × ℝ × ℝ) → EReal := fun v ↦ ((((v 0).2.2 - 1) ^ 2 : ℝ) : EReal)
    let g : ℝ → ℝ := id
    RKHS.IsStrictPdKernel k ∧
      StrictMonoOn g (Set.Ici 0) ∧
      (∀ v, c v ≠ ⊥) ∧
      ∃ f : H,
        c (fun i ↦ (x i, y i, f (x i))) ≠ ⊤ ∧
        IsMinOn (erealRegRisk x y c g) Set.univ f ∧
        (∀ h : H, IsMinOn (erealRegRisk x y c g) Set.univ h → h = f) ∧
        ¬ ∃ α : Fin 1 → ℝ, ∀ z : ℝ, f z = -∑ i : Fin 1, α i * y i * k (x i) z := by
  dsimp only
  let k : ℝ → ℝ → ℝ := RKHS.gaussianKernel 1
  let _ : Fact (RKHS.toOpKernel k).PosSemidef :=
    ⟨(RKHS.isPsdKernel_gaussianKernel (E := ℝ) 1).posSemidef_toOpKernel⟩
  let H := RKHS.OfKernel (RKHS.toOpKernel k)
  let x : Fin 1 → ℝ := fun _ ↦ 0
  let y : Fin 1 → ℝ := fun _ ↦ 0
  let c : (Fin 1 → ℝ × ℝ × ℝ) → EReal := fun v ↦ ((((v 0).2.2 - 1) ^ 2 : ℝ) : EReal)
  let g : ℝ → ℝ := id
  let φ : H := RKHS.kerFun H 0 1
  let f₀ : H := (1 / 2 : ℝ) • φ
  have hφ0 : φ 0 = 1 := by
    change RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) 0 1 0 = 1
    rw [RKHS.kerFun_one_apply]
    exact RKHS.gaussianKernel_self 1 0
  have hφ_norm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change ⟪RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) 0 1,
        RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) 0 1⟫_ℝ = 1
      rw [RKHS.inner_kerFun_one_kerFun_one]
      exact RKHS.gaussianKernel_self 1 0
    nlinarith [norm_nonneg φ]
  have hf₀_0 : f₀ 0 = 1 / 2 := by
    simp [f₀, RKHS.coe_smul, hφ0]
  have hf₀_norm : ‖f₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hφ_norm,
      mul_one]
  have hbound : ∀ h : H, (h 0 - 1) ^ 2 + ‖h‖ ≥ 3 / 4 := by
    intro h
    have h_eval : h 0 = ⟪h, φ⟫_ℝ := (RKHS.inner_kerFun_one h 0).symm
    have hcs : h 0 ≤ ‖h‖ := by
      calc
        h 0 ≤ |h 0| := le_abs_self (h 0)
        _ = |⟪h, φ⟫_ℝ| := by rw [h_eval]
        _ ≤ ‖h‖ * ‖φ‖ := abs_real_inner_le_norm h φ
        _ = ‖h‖ := by rw [hφ_norm, mul_one]
    nlinarith [sq_nonneg (h 0 - 1 / 2)]
  have hf₀_val : (f₀ 0 - 1) ^ 2 + ‖f₀‖ = 3 / 4 := by
    rw [hf₀_0, hf₀_norm]
    norm_num
  have hf₀_min : IsMinOn (erealRegRisk x y c g) Set.univ f₀ := by
    intro h _
    change erealRegRisk x y c g f₀ ≤ erealRegRisk x y c g h
    simp only [erealRegRisk_apply, c, g, x, id_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hbound h, hf₀_val]
  refine ⟨RKHS.isStrictPdKernel_gaussianKernel zero_lt_one, strictMono_id.strictMonoOn _,
    fun _ ↦ EReal.coe_ne_bot _, f₀, EReal.coe_ne_top _, hf₀_min, ?_, ?_⟩
  · intro h hh
    have hle : (h 0 - 1) ^ 2 + ‖h‖ ≤ 3 / 4 := by
      have hh0 : erealRegRisk x y c g h ≤ erealRegRisk x y c g f₀ := hh (Set.mem_univ f₀)
      simp only [erealRegRisk_apply, c, g, x, id_eq, ← EReal.coe_add, EReal.coe_le_coe_iff,
        hf₀_val] at hh0
      exact hh0
    have h_eval : h 0 = ⟪h, φ⟫_ℝ := (RKHS.inner_kerFun_one h 0).symm
    have hcs : h 0 ≤ ‖h‖ := by
      calc
        h 0 ≤ |h 0| := le_abs_self (h 0)
        _ = |⟪h, φ⟫_ℝ| := by rw [h_eval]
        _ ≤ ‖h‖ * ‖φ‖ := abs_real_inner_le_norm h φ
        _ = ‖h‖ := by rw [hφ_norm, mul_one]
    have hh0_eq : h 0 = 1 / 2 := by nlinarith [sq_nonneg (h 0 - 1 / 2)]
    have hnorm_eq : ‖h‖ = 1 / 2 := by nlinarith
    have hdiff_sq : ‖h - f₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      have hin : ⟪h, f₀⟫_ℝ = 1 / 4 := by
        simp only [f₀, real_inner_smul_right, ← h_eval, hh0_eq]
        norm_num
      rw [hnorm_eq, hf₀_norm, hin]
      norm_num
    have hdiff_zero : ‖h - f₀‖ = 0 := sq_eq_zero_iff.mp hdiff_sq
    exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)
  · rintro ⟨α, hα⟩
    have h0 := hα 0
    simp only [mul_zero, zero_mul, Finset.sum_const_zero, neg_zero, hf₀_0] at h0
    norm_num at h0

/-- Counterexample when the empirical cost takes the extended value `+∞` (`⊤ : EReal`): on
`X = EuclideanSpace ℝ (Fin 2)` with the strictly positive-definite Gaussian kernel
`RKHS.gaussianKernel 1`, `m = 2` distinct training points, binary labels `y = ![1, -1]`
(`IsBinaryLabelVec y`, hence `∀ i, y i ≠ 0`), `g(t) = t`, and `c ≡ ⊤`, the kernel section centered
at `(0, 1)` globally minimizes `erealRegRisk` (all values equal `⊤`) yet admits no representation
in the span of the two training sections. -/
theorem not_nonparametric_representer_of_top_cost :
    let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := RKHS.gaussianKernel 1
    let _ : Fact (RKHS.toOpKernel k).PosSemidef :=
      ⟨(RKHS.isPsdKernel_gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 1).posSemidef_toOpKernel⟩
    let H := RKHS.OfKernel (RKHS.toOpKernel k)
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0]]
    let y : Fin 2 → ℝ := ![1, -1]
    let c : (Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) → EReal := fun _ ↦ ⊤
    let g : ℝ → ℝ := id
    RKHS.IsStrictPdKernel k ∧
      Function.Injective x ∧
      IsBinaryLabelVec y ∧
      StrictMonoOn g (Set.Ici 0) ∧
      (∀ v, c v ≠ ⊥) ∧
      (∀ i, y i ≠ 0) ∧
      ∃ f : H,
        IsMinOn (erealRegRisk x y c g) Set.univ f ∧
        ¬ ∃ α : Fin 2 → ℝ,
          ∀ z : EuclideanSpace ℝ (Fin 2), f z = -∑ i : Fin 2, α i * y i * k (x i) z := by
  intro k _ H x y c g
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let zExt : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![x 0, x 1, p₂]
  have hzExt_inj : Function.Injective zExt := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [zExt, x, p₂] at h0 h1 ⊢
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 ⊢
  have hy_bin : IsBinaryLabelVec y := by
    rw [isBinaryLabelVec_iff]
    intro i
    fin_cases i <;> simp [y]
  have hk_strict : RKHS.IsStrictPdKernel k := RKHS.isStrictPdKernel_gaussianKernel zero_lt_one
  let f : H := RKHS.kerFun H p₂ 1
  refine ⟨hk_strict, hx_inj, hy_bin, strictMono_id.strictMonoOn _, fun _ ↦ top_ne_bot,
    hy_bin.ne_zero, f, ?_, ?_⟩
  · intro h _
    change erealRegRisk _ _ _ _ f ≤ erealRegRisk _ _ _ _ h
    simp [erealRegRisk_apply, c]
  · rintro ⟨α, hα⟩
    have hpd : (RKHS.gramMatrix k zExt).PosDef := hk_strict.posDef_gramMatrix hzExt_inj
    let v : Fin 3 → ℝ := ![α 0 * y 0, α 1 * y 1, 1]
    have hmul : RKHS.gramMatrix k zExt *ᵥ v = 0 := by
      ext j
      have hj := hα (zExt j)
      have hfj : f (zExt j) = k (zExt j) p₂ := by
        change RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) p₂ 1 (zExt j) = k (zExt j) p₂
        exact RKHS.kerFun_one_apply (k := k) p₂ (zExt j)
      rw [hfj, Fin.sum_univ_two] at hj
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, RKHS.gramMatrix_apply,
        Pi.zero_apply, v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      change k (zExt j) (x 0) * (α 0 * y 0) + k (zExt j) (x 1) * (α 1 * y 1) +
        k (zExt j) p₂ * 1 = 0
      rw [hk_strict.symm (zExt j) (x 0), hk_strict.symm (zExt j) (x 1)]
      linarith
    have hv0 : v = 0 := hpd.mulVec_injective (by simpa using hmul)
    have hv2 : v 2 = 0 := congrFun hv0 2
    simp [v] at hv2

/-! ### 3. Section 3.1 reduction of RKHS 0-1 regularization to $L_{0/1}$-KSVM -/

private theorem toEuclideanLin_apply_coord {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) (i : Fin m) :
    M.toEuclideanLin v i = ∑ j : Fin k, M i j * v j := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private theorem toEuclideanLin_mul_apply {m l k : ℕ} (M : Matrix (Fin m) (Fin l) ℝ)
    (N : Matrix (Fin l) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Infinite-dimensional RKHS 0-1 soft-margin objective
$\frac{1}{2}\|f\|^2 + C \sum_{i=1}^m \ell_{0/1}(1 - y_i f(\widetilde{\mathbf{x}}_i))$ on a real
scalar RKHS over $\mathbb{R}^{n+1}$. -/
def rkhsKSVMObjective {m n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ] (C : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) (f : H) : ℝ :=
  (1 / 2 : ℝ) * ‖f‖ ^ 2 + C * ∑ i : Fin m, zeroOneLoss (1 - y i * f (augmentPoint (x i)))

theorem rkhsKSVMObjective_def {m n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ] (C : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    rkhsKSVMObjective (H := H) C x y = fun f ↦
      (1 / 2 : ℝ) * ‖f‖ ^ 2 +
        C * ∑ i : Fin m, zeroOneLoss (1 - y i * f (augmentPoint (x i))) := by rfl

@[simp]
theorem rkhsKSVMObjective_apply {m n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ] (C : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) (f : H) :
    rkhsKSVMObjective C x y f =
      (1 / 2 : ℝ) * ‖f‖ ^ 2 +
        C * ∑ i : Fin m, zeroOneLoss (1 - y i * f (augmentPoint (x i))) := by rfl

/-- RKHS element $f_{\boldsymbol{\alpha}} = -\sum_{i=1}^m \alpha_i y_i
k(\widetilde{\mathbf{x}}_i, \cdot)$ parameterized by dual coefficients
`α : EuclideanSpace ℝ (Fin m)`. -/
def rkhsDecisionVec {m n : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : H :=
  -∑ i : Fin m, (α i * y i) • RKHS.kerFun H (augmentPoint (x i)) 1

theorem rkhsDecisionVec_def {m n : ℕ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) :
    rkhsDecisionVec H x y =
      fun α ↦ -∑ i : Fin m, (α i * y i) • RKHS.kerFun H (augmentPoint (x i)) 1 := by rfl

@[simp]
theorem rkhsDecisionVec_eval {m n : ℕ} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    rkhsDecisionVec H x y α w =
      -∑ i : Fin m, α i * y i * RKHS.kernel H (augmentPoint (x i)) w 1 := by
  rw [rkhsDecisionVec_def, RKHS.coe_neg, Pi.neg_apply,
    eval_sum_smul_kerFun (fun i ↦ α i * y i) (fun i ↦ augmentPoint (x i)) w]

/-- On every augmented test input `augmentPoint z`, the RKHS element `rkhsDecisionVec H x y α`
evaluates to the finite-dimensional decision function `ksvmDecisionFun k x y α z`. -/
theorem rkhsDecisionVec_augmentPoint_eq_ksvmDecisionFun {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : ∀ z₁ z₂, k z₁ z₂ = RKHS.kernel H z₁ z₂ 1)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    rkhsDecisionVec H x y α (augmentPoint z) = ksvmDecisionFun k x y α z := by
  rw [rkhsDecisionVec_eval, ksvmDecisionFun_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hk]

/-- Squared RKHS norm of `rkhsDecisionVec H x y α` equals the quadratic form
`⟪α, (ksvmTildeK k x y).toEuclideanLin α⟫_ℝ`. -/
theorem norm_sq_rkhsDecisionVec_eq_tildeK_quad {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : ∀ z₁ z₂, k z₁ z₂ = RKHS.kernel H z₁ z₂ 1)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) :
    ‖rkhsDecisionVec H x y α‖ ^ 2 = ⟪α, (ksvmTildeK k x y).toEuclideanLin α⟫_ℝ := by
  rw [rkhsDecisionVec_def, norm_neg,
    rkhs_norm_sq_sum_kerFun (fun i ↦ α i * y i) (fun i ↦ augmentPoint (x i)),
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_apply_coord, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ksvmTildeK_apply, hk]
  ring

private theorem tildeK_toEuclideanLin_apply_eq_neg_margin {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : ∀ z₁ z₂, k z₁ z₂ = RKHS.kernel H z₁ z₂ 1)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (ksvmTildeK k x y).toEuclideanLin α i =
      -y i * rkhsDecisionVec H x y α (augmentPoint (x i)) := by
  rw [toEuclideanLin_apply_coord, rkhsDecisionVec_eval, mul_neg, neg_mul, neg_neg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ksvmTildeK_apply, hk, rkhs_kernel_one_symm (augmentPoint (x i)) (augmentPoint (x j))]
  ring

/-- Whenever `(α, u)` belongs to `ksvmFeasibleSet (ksvmTildeK k x y)`, the infinite-dimensional
RKHS objective at `rkhsDecisionVec H x y α` coincides with `ksvmObjective (ksvmTildeK k x y) C
(α, u)` and its augmented evaluations match `ksvmDecisionFun`. -/
theorem rkhsKSVMObjective_rkhsDecisionVec_eq_ksvmObjective {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : ∀ z₁ z₂, k z₁ z₂ = RKHS.kernel H z₁ z₂ 1) (C : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    {α u : EuclideanSpace ℝ (Fin m)} (hfeas : (α, u) ∈ ksvmFeasibleSet (ksvmTildeK k x y)) :
    rkhsKSVMObjective C x y (rkhsDecisionVec H x y α) =
      ksvmObjective (ksvmTildeK k x y) C (α, u) ∧
      ∀ z : EuclideanSpace ℝ (Fin n),
        rkhsDecisionVec H x y α (augmentPoint z) = ksvmDecisionFun k x y α z := by
  refine ⟨?_, rkhsDecisionVec_augmentPoint_eq_ksvmDecisionFun hk x y α⟩
  rw [mem_ksvmFeasibleSet_iff, isKSVMFeasible_iff] at hfeas
  have hu_coord : ∀ i : Fin m,
      1 - y i * rkhsDecisionVec H x y α (augmentPoint (x i)) = u i := by
    intro i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hfeas
    simp only [PiLp.sub_apply, onesVec_apply] at hi
    have htk := tildeK_toEuclideanLin_apply_eq_neg_margin hk x y α i
    linarith
  rw [rkhsKSVMObjective_apply, ksvmObjective_mk, norm_sq_rkhsDecisionVec_eq_tildeK_quad hk x y α]
  congr 2
  rw [← sum_zeroOneLoss_eq_l0PosCount u]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_coord i]

/-- Every global minimizer `f*` of `rkhsKSVMObjective C x y` over a complete scalar RKHS `H` (with
binary labels) arises as `rkhsDecisionVec H x y α*` for a feasible global minimizer `(α*, u*)` of
`ksvmObjective (ksvmTildeK k x y) C` on `ksvmFeasibleSet`. -/
theorem exists_ksvm_globalMin_of_rkhs_globalMin {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : ∀ z₁ z₂, k z₁ z₂ = RKHS.kernel H z₁ z₂ 1) {C : ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) {y : Fin m → ℝ} (hy : IsBinaryLabelVec y)
    {fStar : H} (hmin : IsMinOn (rkhsKSVMObjective C x y) Set.univ fStar) :
    ∃ αStar uStar : EuclideanSpace ℝ (Fin m),
      (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK k x y) ∧
        fStar = rkhsDecisionVec H x y αStar ∧
        IsMinOn (ksvmObjective (ksvmTildeK k x y) C)
          (ksvmFeasibleSet (ksvmTildeK k x y)) (αStar, uStar) := by
  have hg : StrictMonoOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (Set.Ici 0) := by
    intro a ha b hb hab
    have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by decide)
    linarith
  have hmin_real : IsMinOn
      (fun h : H ↦
        (C * ∑ i : Fin m, zeroOneLoss (1 - y i * h (augmentPoint (x i)))) +
          (1 / 2 : ℝ) * ‖h‖ ^ 2) Set.univ fStar := by
    intro h hh
    change (C * ∑ i : Fin m, zeroOneLoss (1 - y i * fStar (augmentPoint (x i)))) +
        (1 / 2 : ℝ) * ‖fStar‖ ^ 2 ≤
      (C * ∑ i : Fin m, zeroOneLoss (1 - y i * h (augmentPoint (x i)))) +
        (1 / 2 : ℝ) * ‖h‖ ^ 2
    have hle : rkhsKSVMObjective C x y fStar ≤ rkhsKSVMObjective C x y h := hmin hh
    simp only [rkhsKSVMObjective_apply] at hle
    linarith
  obtain ⟨α₀, hα₀, _⟩ := nonparametric_representer_theorem_real
    (x := fun i ↦ augmentPoint (x i)) (y := y)
    (c := fun v ↦ C * ∑ i : Fin m, zeroOneLoss (1 - (v i).2.1 * (v i).2.2))
    hg hy.ne_zero hmin_real
  let αStar : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 α₀
  let uStar : EuclideanSpace ℝ (Fin m) :=
    onesVec m + (ksvmTildeK k x y).toEuclideanLin αStar
  have hfeasStar : (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK k x y) := by
    rw [mem_ksvmFeasibleSet_iff, isKSVMFeasible_iff]
    simp [uStar]
  have hf_eq : fStar = rkhsDecisionVec H x y αStar := by
    rw [hα₀, rkhsDecisionVec_def]
  refine ⟨αStar, uStar, hfeasStar, hf_eq, ?_⟩
  rintro ⟨α, u⟩ hfeas
  change ksvmObjective (ksvmTildeK k x y) C (αStar, uStar) ≤
    ksvmObjective (ksvmTildeK k x y) C (α, u)
  rw [← (rkhsKSVMObjective_rkhsDecisionVec_eq_ksvmObjective hk C x y hfeasStar).1,
    ← (rkhsKSVMObjective_rkhsDecisionVec_eq_ksvmObjective hk C x y hfeas).1, ← hf_eq]
  exact hmin (Set.mem_univ _)

/-- Conversely, if `(α*, u*)` is a feasible global minimizer of
`ksvmObjective (ksvmTildeK k x y) C` on `ksvmFeasibleSet (ksvmTildeK k x y)` and `y` is a binary
label vector, then `rkhsDecisionVec H x y α*` globally minimizes `rkhsKSVMObjective C x y` over
the entire RKHS `H`. -/
theorem rkhs_globalMin_of_ksvm_globalMin {m n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin (n + 1))) ℝ]
    {k : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hk : ∀ z₁ z₂, k z₁ z₂ = RKHS.kernel H z₁ z₂ 1) {C : ℝ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) {y : Fin m → ℝ} (hy : IsBinaryLabelVec y)
    {αStar uStar : EuclideanSpace ℝ (Fin m)}
    (hfeasStar : (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK k x y))
    (hmin : IsMinOn (ksvmObjective (ksvmTildeK k x y) C)
      (ksvmFeasibleSet (ksvmTildeK k x y)) (αStar, uStar)) :
    IsMinOn (rkhsKSVMObjective C x y) Set.univ (rkhsDecisionVec H x y αStar) := by
  intro f _
  change rkhsKSVMObjective C x y (rkhsDecisionVec H x y αStar) ≤ rkhsKSVMObjective C x y f
  let xAug : Fin m → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ augmentPoint (x i)
  let fProj : H := RKHS.sampleProj H xAug f
  have hmem : fProj ∈ RKHS.sampleSubspace H xAug := RKHS.sampleProj_mem xAug f
  rw [RKHS.sampleSubspace_def, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨β, hβ⟩ := hmem
  let α : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ -β i / y i
  have hfProj_eq : fProj = rkhsDecisionVec H x y α := by
    rw [← hβ, rkhsDecisionVec_def]
    dsimp only
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoeff : α i * y i = -β i := by
      change (-β i / y i) * y i = -β i
      exact div_mul_cancel₀ (-β i) (hy.ne_zero i)
    rw [hcoeff, neg_smul, neg_neg]
  let u : EuclideanSpace ℝ (Fin m) := onesVec m + (ksvmTildeK k x y).toEuclideanLin α
  have hfeas : (α, u) ∈ ksvmFeasibleSet (ksvmTildeK k x y) := by
    rw [mem_ksvmFeasibleSet_iff, isKSVMFeasible_iff]
    simp [u]
  have hproj_le : rkhsKSVMObjective C x y fProj ≤ rkhsKSVMObjective C x y f := by
    simp only [rkhsKSVMObjective_apply]
    have hval : ∀ i : Fin m, fProj (augmentPoint (x i)) = f (augmentPoint (x i)) :=
      fun i ↦ RKHS.sampleProj_apply_sample xAug f i
    simp only [hval]
    have hsq : ‖fProj‖ ^ 2 ≤ ‖f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg fProj) (RKHS.norm_sampleProj_le xAug f) 2
    linarith
  have hmin_le : ksvmObjective (ksvmTildeK k x y) C (αStar, uStar) ≤
      ksvmObjective (ksvmTildeK k x y) C (α, u) := hmin hfeas
  calc
    rkhsKSVMObjective C x y (rkhsDecisionVec H x y αStar) =
        ksvmObjective (ksvmTildeK k x y) C (αStar, uStar) :=
      (rkhsKSVMObjective_rkhsDecisionVec_eq_ksvmObjective hk C x y hfeasStar).1
    _ ≤ ksvmObjective (ksvmTildeK k x y) C (α, u) := hmin_le
    _ = rkhsKSVMObjective C x y (rkhsDecisionVec H x y α) :=
      (rkhsKSVMObjective_rkhsDecisionVec_eq_ksvmObjective hk C x y hfeas).1.symm
    _ = rkhsKSVMObjective C x y fProj := by rw [← hfProj_eq]
    _ ≤ rkhsKSVMObjective C x y f := hproj_le

/-! ### 4. Degeneracy of $L_{0/1}$-KSVM under `linearKernel` to bias-regularized $L_{0/1}$-SVM -/

/-- Primal weight vector
$\mathbf{w}(\boldsymbol{\alpha}) = -\sum_{i=1}^m \alpha_i y_i \mathbf{x}_i \in \mathbb{R}^n$
associated with dual coefficients `α`. -/
def linearWeightOfAlpha {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  -∑ i : Fin m, (α i * y i) • x i

theorem linearWeightOfAlpha_def {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) :
    linearWeightOfAlpha x y = fun α ↦ -∑ i : Fin m, (α i * y i) • x i := by rfl

@[simp]
theorem linearWeightOfAlpha_apply {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (α : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    linearWeightOfAlpha x y α j = -∑ i : Fin m, α i * y i * x i j := by
  simp [linearWeightOfAlpha]

/-- Primal bias scalar $b(\boldsymbol{\alpha}) = -\sum_{i=1}^m \alpha_i y_i \in \mathbb{R}$
associated with dual coefficients `α`. -/
def linearBiasOfAlpha {m : ℕ} (y : Fin m → ℝ) (α : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -∑ i : Fin m, α i * y i

theorem linearBiasOfAlpha_def {m : ℕ} (y : Fin m → ℝ) :
    linearBiasOfAlpha y = fun α ↦ -∑ i : Fin m, α i * y i := by rfl

@[simp]
theorem linearBiasOfAlpha_apply {m : ℕ} (y : Fin m → ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    linearBiasOfAlpha y α = -∑ i : Fin m, α i * y i := by rfl

private def packWeightBias {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc w b)

private theorem norm_sq_packWeightBias {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ‖packWeightBias w b‖ ^ 2 = ‖w‖ ^ 2 + b ^ 2 := by
  simp [packWeightBias, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]

private theorem packWeightBias_linearOfAlpha_eq_neg_transpose_mul {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    packWeightBias (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α) =
      -((augmentedDataMatrix x y)ᵀ.toEuclideanLin α) := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · rw [PiLp.neg_apply, toEuclideanLin_apply_coord]
    simp [packWeightBias, mul_comm]
  · intro j
    rw [PiLp.neg_apply, toEuclideanLin_apply_coord]
    simp only [packWeightBias, WithLp.ofLp_toLp, Fin.snoc_castSucc, linearWeightOfAlpha_apply,
      Matrix.transpose_apply, augmentedDataMatrix_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private theorem augmentedDataMatrix_toEuclideanLin_packWeightBias {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (augmentedDataMatrix x y).toEuclideanLin (packWeightBias w b) =
      (labelSignedMatrix x y).toEuclideanLin w + b • WithLp.toLp 2 y := by
  ext i
  rw [toEuclideanLin_apply_coord, PiLp.add_apply, toEuclideanLin_apply_coord,
    Fin.sum_univ_castSucc]
  simp only [augmentedDataMatrix_castSucc, augmentedDataMatrix_last, packWeightBias,
    WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last, PiLp.smul_apply, smul_eq_mul,
    labelSignedMatrix_apply]
  ring

/-- Augmented primal identity $-\sum_{i=1}^m \alpha_i y_i \widetilde{\mathbf{x}}_i =
(\mathbf{w}(\boldsymbol{\alpha})^\top, b(\boldsymbol{\alpha}))^\top$. -/
theorem neg_sum_augmentPoint_eq_snoc {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    -∑ i : Fin m, (α i * y i) • augmentPoint (x i) =
      WithLp.toLp 2 (Fin.snoc (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α)) := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp
  · intro j
    simp

/-- Under `linearKernel`, the label-conjugated Gram matrix `ksvmTildeK linearKernel x y` factors
as `augmentedDataMatrix x y * (augmentedDataMatrix x y)ᵀ`. -/
theorem ksvmTildeK_linearKernel {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) :
    ksvmTildeK linearKernel x y = augmentedDataMatrix x y * (augmentedDataMatrix x y)ᵀ := by
  ext i i'
  rw [ksvmTildeK_apply, linearKernel_apply, inner_augmentPoint, Matrix.mul_apply]
  rw [Fin.sum_univ_castSucc, augmentedDataMatrix_last, Matrix.transpose_apply,
    augmentedDataMatrix_last, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.transpose_apply, augmentedDataMatrix_castSucc]
  have hsum : y i * (∑ j : Fin n, x i' j * x i j) * y i' =
      ∑ j : Fin n, y i * x i j * (y i' * x i' j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

private theorem inner_toEuclideanLin_transpose_right {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hlhs : (∑ i : Fin m, M.toEuclideanLin v i * u i) =
      ∑ i : Fin m, ∑ j : Fin k, M i j * v j * u i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEuclideanLin_apply_coord, Finset.sum_mul]
  have hrhs : (∑ j : Fin k, v j * Mᵀ.toEuclideanLin u j) =
      ∑ j : Fin k, ∑ i : Fin m, v j * (M i j * u i) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanLin_apply_coord, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply]
  rw [hlhs, hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Quadratic regularizer degeneracy under `linearKernel`:
$\frac{1}{2}\langle \boldsymbol{\alpha}, \widetilde{\mathbf{K}}\boldsymbol{\alpha} \rangle =
\frac{1}{2}\|\mathbf{w}(\boldsymbol{\alpha})\|^2 + \frac{1}{2} b(\boldsymbol{\alpha})^2$. -/
theorem half_quad_ksvmTildeK_linearKernel {m n : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin n))
    (y : Fin m → ℝ) (α : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) * ⟪α, (ksvmTildeK linearKernel x y).toEuclideanLin α⟫_ℝ =
      (1 / 2 : ℝ) * ‖linearWeightOfAlpha x y α‖ ^ 2 +
        (1 / 2 : ℝ) * (linearBiasOfAlpha y α) ^ 2 := by
  have hquad : ⟪α, (ksvmTildeK linearKernel x y).toEuclideanLin α⟫_ℝ =
      ‖linearWeightOfAlpha x y α‖ ^ 2 + (linearBiasOfAlpha y α) ^ 2 := by
    rw [ksvmTildeK_linearKernel, toEuclideanLin_mul_apply, inner_toEuclideanLin_transpose_right,
      real_inner_self_eq_norm_sq, ← norm_neg ((augmentedDataMatrix x y)ᵀ.toEuclideanLin α),
      ← packWeightBias_linearOfAlpha_eq_neg_transpose_mul, norm_sq_packWeightBias]
  linarith

/-- Exact objective degeneracy of $L_{0/1}$-KSVM under `linearKernel` into
`biasRegLinearSVMObjective`. -/
theorem ksvmObjective_linearKernel_eq_biasRegLinearSVMObjective {m n : ℕ} (C : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    ksvmObjective (ksvmTildeK linearKernel x y) C (α, u) =
      biasRegLinearSVMObjective C (linearWeightOfAlpha x y α, linearBiasOfAlpha y α, u) := by
  rw [ksvmObjective_mk, biasRegLinearSVMObjective_mk, half_quad_ksvmTildeK_linearKernel,
    add_assoc]

/-- Exact feasibility equivalence between $L_{0/1}$-KSVM under `linearKernel` and the linear
$L_{0/1}$-SVM constraint under `(linearWeightOfAlpha x y α, linearBiasOfAlpha y α)`. -/
theorem isKSVMFeasible_linearKernel_iff_isLinearSVMFeasible {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α u : EuclideanSpace ℝ (Fin m)) :
    IsKSVMFeasible (ksvmTildeK linearKernel x y) α u ↔
      IsLinearSVMFeasible x y (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α) u := by
  rw [isKSVMFeasible_iff, isLinearSVMFeasible_iff, ksvmTildeK_linearKernel,
    toEuclideanLin_mul_apply, add_assoc, ← augmentedDataMatrix_toEuclideanLin_packWeightBias,
    packWeightBias_linearOfAlpha_eq_neg_transpose_mul, map_neg, ← sub_eq_add_neg]

/-- Exact decision-function degeneracy under `linearKernel`:
`ksvmDecisionFun linearKernel x y α z` equals
`linearDecisionFun (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α) z`. -/
theorem ksvmDecisionFun_linearKernel_eq_linearDecisionFun {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    ksvmDecisionFun linearKernel x y α z =
      linearDecisionFun (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α) z := by
  rw [ksvmDecisionFun_apply, linearDecisionFun_apply, linearWeightOfAlpha_def,
    linearBiasOfAlpha_apply, inner_neg_left, sum_inner]
  simp only [linearKernel_apply, inner_augmentPoint, real_inner_smul_left]
  rw [← neg_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem exists_alpha_proj_packWeightBias {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ∃ α : EuclideanSpace ℝ (Fin m),
      (augmentedDataMatrix x y).toEuclideanLin
          (packWeightBias (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α)) =
        (augmentedDataMatrix x y).toEuclideanLin (packWeightBias w b) ∧
      ‖linearWeightOfAlpha x y α‖ ^ 2 + (linearBiasOfAlpha y α) ^ 2 ≤ ‖w‖ ^ 2 + b ^ 2 ∧
      (‖linearWeightOfAlpha x y α‖ ^ 2 + (linearBiasOfAlpha y α) ^ 2 = ‖w‖ ^ 2 + b ^ 2 →
        w = linearWeightOfAlpha x y α ∧ b = linearBiasOfAlpha y α) := by
  let tildeA : Matrix (Fin m) (Fin (n + 1)) ℝ := augmentedDataMatrix x y
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := LinearMap.range tildeAᵀ.toEuclideanLin
  let v : EuclideanSpace ℝ (Fin (n + 1)) := packWeightBias w b
  let vProj : EuclideanSpace ℝ (Fin (n + 1)) := W.starProjection v
  have hvProj_mem : vProj ∈ W := W.starProjection_apply_mem v
  obtain ⟨α₀, hα₀⟩ := LinearMap.mem_range.mp hvProj_mem
  let α : EuclideanSpace ℝ (Fin m) := -α₀
  have hpack : packWeightBias (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α) = vProj := by
    rw [packWeightBias_linearOfAlpha_eq_neg_transpose_mul]
    simp [α, tildeA, hα₀]
  have horth : v - vProj ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hker : tildeA.toEuclideanLin (v - vProj) = 0 := by
    have hin : ⟪tildeA.toEuclideanLin (v - vProj), tildeA.toEuclideanLin (v - vProj)⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_transpose_right, real_inner_comm]
      have hmemW : tildeAᵀ.toEuclideanLin (tildeA.toEuclideanLin (v - vProj)) ∈ W :=
        LinearMap.mem_range_self _ _
      exact (Submodule.mem_orthogonal' W (v - vProj)).mp horth _ hmemW
    exact inner_self_eq_zero.mp hin
  have heq_mul : tildeA.toEuclideanLin vProj = tildeA.toEuclideanLin v :=
    (sub_eq_zero.mp (by rw [← map_sub, hker])).symm
  have hnorm_le : ‖vProj‖ ≤ ‖v‖ := W.norm_starProjection_apply_le v
  have hsq_le : ‖vProj‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg vProj) hnorm_le 2
  refine ⟨α, ?_, ?_, ?_⟩
  · rw [hpack]
    exact heq_mul
  · rw [← norm_sq_packWeightBias, hpack, ← norm_sq_packWeightBias]
    exact hsq_le
  · intro hsq_eq
    rw [← norm_sq_packWeightBias, hpack, ← norm_sq_packWeightBias] at hsq_eq
    have hnorm_eq : ‖vProj‖ = ‖v‖ := by
      nlinarith [norm_nonneg vProj, norm_nonneg v]
    have hv_mem : v ∈ W := (W.mem_iff_norm_starProjection v).mpr hnorm_eq
    have hv_eq : vProj = v := Submodule.starProjection_eq_self_iff.mpr hv_mem
    rw [← hpack] at hv_eq
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j.castSucc) hv_eq.symm
      simpa [v, packWeightBias] using hj
    · have hl := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z (Fin.last n)) hv_eq.symm
      simpa [v, packWeightBias] using hl

/-- Global-minimizer equivalence under `linearKernel`: `(α*, u*)` globally minimizes
`ksvmObjective (ksvmTildeK linearKernel x y) C` on `ksvmFeasibleSet` if and only if
`(linearWeightOfAlpha x y α*, linearBiasOfAlpha y α*, u*)` globally minimizes
`biasRegLinearSVMObjective C` on `linearSVMFeasibleSet x y`. -/
theorem ksvm_linearKernel_globalMin_iff {m n : ℕ} (C : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    (αStar uStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (ksvmObjective (ksvmTildeK linearKernel x y) C)
        (ksvmFeasibleSet (ksvmTildeK linearKernel x y)) (αStar, uStar) ↔
      IsMinOn (biasRegLinearSVMObjective C) (linearSVMFeasibleSet x y)
        (linearWeightOfAlpha x y αStar, linearBiasOfAlpha y αStar, uStar) := by
  constructor
  · intro hmin
    rintro ⟨w, b, u⟩ hfeas
    change biasRegLinearSVMObjective C
        (linearWeightOfAlpha x y αStar, linearBiasOfAlpha y αStar, uStar) ≤
      biasRegLinearSVMObjective C (w, b, u)
    obtain ⟨α, heq_mul, hsq_le, _⟩ := exists_alpha_proj_packWeightBias x y w b
    have hfeas_α_lin :
        IsLinearSVMFeasible x y (linearWeightOfAlpha x y α) (linearBiasOfAlpha y α) u := by
      have hfeas' : IsLinearSVMFeasible x y w b u := mem_linearSVMFeasibleSet_iff.mp hfeas
      rw [isLinearSVMFeasible_iff, add_assoc] at hfeas' ⊢
      rw [← augmentedDataMatrix_toEuclideanLin_packWeightBias, heq_mul,
        augmentedDataMatrix_toEuclideanLin_packWeightBias]
      exact hfeas'
    have hfeas_α : (α, u) ∈ ksvmFeasibleSet (ksvmTildeK linearKernel x y) :=
      mem_ksvmFeasibleSet_iff.mpr
        ((isKSVMFeasible_linearKernel_iff_isLinearSVMFeasible x y α u).mpr hfeas_α_lin)
    have hle1 : ksvmObjective (ksvmTildeK linearKernel x y) C (αStar, uStar) ≤
        ksvmObjective (ksvmTildeK linearKernel x y) C (α, u) := hmin hfeas_α
    rw [ksvmObjective_linearKernel_eq_biasRegLinearSVMObjective,
      ksvmObjective_linearKernel_eq_biasRegLinearSVMObjective] at hle1
    have hle2 :
        biasRegLinearSVMObjective C (linearWeightOfAlpha x y α, linearBiasOfAlpha y α, u) ≤
          biasRegLinearSVMObjective C (w, b, u) := by
      simp only [biasRegLinearSVMObjective_mk]
      linarith
    exact hle1.trans hle2
  · intro hmin
    rintro ⟨α, u⟩ hfeas
    change ksvmObjective (ksvmTildeK linearKernel x y) C (αStar, uStar) ≤
      ksvmObjective (ksvmTildeK linearKernel x y) C (α, u)
    have hfeas_lin :
        (linearWeightOfAlpha x y α, linearBiasOfAlpha y α, u) ∈ linearSVMFeasibleSet x y :=
      mem_linearSVMFeasibleSet_iff.mpr
        ((isKSVMFeasible_linearKernel_iff_isLinearSVMFeasible x y α u).mp
          (mem_ksvmFeasibleSet_iff.mp hfeas))
    rw [ksvmObjective_linearKernel_eq_biasRegLinearSVMObjective,
      ksvmObjective_linearKernel_eq_biasRegLinearSVMObjective]
    exact hmin hfeas_lin

/-- Every feasible global minimizer `(w*, b*, u*)` of `biasRegLinearSVMObjective C` on
`linearSVMFeasibleSet x y` lies in the image of `(linearWeightOfAlpha x y, linearBiasOfAlpha y)`
at a feasible global minimizer `(α*, u*)` of `ksvmObjective (ksvmTildeK linearKernel x y) C`. -/
theorem exists_alpha_of_biasRegLinearSVM_globalMin {m n : ℕ} (C : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : Fin m → ℝ)
    {wStar : EuclideanSpace ℝ (Fin n)} {bStar : ℝ} {uStar : EuclideanSpace ℝ (Fin m)}
    (hfeasStar : (wStar, bStar, uStar) ∈ linearSVMFeasibleSet x y)
    (hmin : IsMinOn (biasRegLinearSVMObjective C) (linearSVMFeasibleSet x y)
      (wStar, bStar, uStar)) :
    ∃ αStar : EuclideanSpace ℝ (Fin m),
      wStar = linearWeightOfAlpha x y αStar ∧
        bStar = linearBiasOfAlpha y αStar ∧
        (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK linearKernel x y) ∧
        IsMinOn (ksvmObjective (ksvmTildeK linearKernel x y) C)
          (ksvmFeasibleSet (ksvmTildeK linearKernel x y)) (αStar, uStar) := by
  obtain ⟨αStar, heq_mul, hsq_le, heq_of_sq_eq⟩ :=
    exists_alpha_proj_packWeightBias x y wStar bStar
  have hfeas_lin :
      (linearWeightOfAlpha x y αStar, linearBiasOfAlpha y αStar, uStar) ∈
        linearSVMFeasibleSet x y := by
    have hfeas' : IsLinearSVMFeasible x y wStar bStar uStar :=
      mem_linearSVMFeasibleSet_iff.mp hfeasStar
    rw [mem_linearSVMFeasibleSet_iff]
    dsimp only
    rw [isLinearSVMFeasible_iff, add_assoc] at hfeas' ⊢
    rw [← augmentedDataMatrix_toEuclideanLin_packWeightBias, heq_mul,
      augmentedDataMatrix_toEuclideanLin_packWeightBias]
    exact hfeas'
  have hobj_ge :
      biasRegLinearSVMObjective C (wStar, bStar, uStar) ≤
        biasRegLinearSVMObjective C
          (linearWeightOfAlpha x y αStar, linearBiasOfAlpha y αStar, uStar) :=
    hmin hfeas_lin
  simp only [biasRegLinearSVMObjective_mk] at hobj_ge
  have hsq_eq :
      ‖linearWeightOfAlpha x y αStar‖ ^ 2 + (linearBiasOfAlpha y αStar) ^ 2 =
        ‖wStar‖ ^ 2 + bStar ^ 2 := by
    linarith
  obtain ⟨hw, hb⟩ := heq_of_sq_eq hsq_eq
  have hfeas_ksvm : (αStar, uStar) ∈ ksvmFeasibleSet (ksvmTildeK linearKernel x y) :=
    mem_ksvmFeasibleSet_iff.mpr
      ((isKSVMFeasible_linearKernel_iff_isLinearSVMFeasible x y αStar uStar).mpr
        (mem_linearSVMFeasibleSet_iff.mp hfeas_lin))
  refine ⟨αStar, hw, hb, hfeas_ksvm, ?_⟩
  rw [ksvm_linearKernel_globalMin_iff, ← hw, ← hb]
  exact hmin

end Papers.arxiv_2203_00399
