module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Fasano, Giovanni Rebaudo, Niccolò
   Anceschi, "Bayesian Inference for the Multinomial Probit Model under Gaussian Prior
   Distribution", arXiv:2206.00720 (v1), https://arxiv.org/abs/2206.00720. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multinomial Probit Model, Unified Skew-Normal & Truncated Normal Carriers (`arXiv:2206.00720v1`)

This module formalizes the foundational definitions and model carriers of Sections 1, 2, and 3 of
Fasano, Rebaudo, and Anceschi (`arXiv:2206.00720v1`):

1. **Discrete-choice Multinomial Probit (MNP) model with class-specific effects** (Section 1,
   Equations `(1)`–`(2)`): standard basis vectors $\mathbf{v}_\ell$ (`stdBasisVec`), contrast
   matrices $\mathbf{V}_{[-\ell]}$ (`contrastMatrix`) and $\bar{\mathbf{V}}_{[-\ell]}$
   (`reducedContrastMatrix`), identifiability baseline $\boldsymbol{\beta}_L = \boldsymbol{0}$
   (`extendBetaZero`), Kronecker observation design block
   $\mathbf{X}_{i[-\ell]} = -\bar{\mathbf{V}}_{[-\ell]} \otimes \mathbf{x}_i^\intercal$
   (`obsDesignBlock`, `obsDesignBlock_eq_kronecker`), latent utility (`latentUtility`), choice event
   (`choiceEvent`), choice probability (`mnpChoiceProb`), isotropic Gaussian prior (`mnpPriorCov`,
   `mnpPriorMeasure`, `mnpPriorPDFReal`), stacked design $\bar{\mathbf{X}}$ (`stackedDesignMatrix`),
   and block-diagonal covariance $\boldsymbol{\Lambda}$ (`obsBlockCov`, `stackedCovMatrix`).
2. **Unified Skew-Normal (SUN) and Truncated Multivariate Normal distributions** (Section 2):
   centered Gaussian CDF $\Phi_h(\mathbf{u}; \mathbf{W})$ (`mvNormalZeroCDF`), diagonal scale matrix
   $\boldsymbol{\omega}$ (`diagScaleMatrix`), correlation matrix $\bar{\boldsymbol{\Omega}}$
   (`corrMatrix`), SUN density (`sunPDFReal`) and measure (`sunMeasure`), and truncated normal
   density (`truncatedNormalPDFReal`) and measure (`truncatedNormalMeasure`).
3. **Posterior SUN Parameters (Section 2) & Dual Variational Matrices (Section 3)**:
   stacked mean (`mnpJointMean`), sample likelihood (`mnpLikelihood`), marginal covariance
   (`mnpMarginalCov`), posterior scale/skewness/correlation matrices (`postScaleMatrix`,
   `postDeltaMatrix`, `postGammaMatrix`), conditional covariance $\mathbf{V}$ (`condBetaCov`),
   conditional mean (`condBetaMean`), and Woodbury matrix $\mathbf{H}$ (`woodburyHMatrix`).

## Main declarations

* `Papers.«arxiv-2206.00720».stdBasisVec`
* `Papers.«arxiv-2206.00720».contrastMatrix`
* `Papers.«arxiv-2206.00720».reducedContrastMatrix`
* `Papers.«arxiv-2206.00720».obsDesignBlock`
* `Papers.«arxiv-2206.00720».obsDesignBlock_eq_kronecker`
* `Papers.«arxiv-2206.00720».extendBetaZero`
* `Papers.«arxiv-2206.00720».latentUtility`
* `Papers.«arxiv-2206.00720».choiceEvent`
* `Papers.«arxiv-2206.00720».mnpChoiceProb`
* `Papers.«arxiv-2206.00720».mnpPriorCov`
* `Papers.«arxiv-2206.00720».mnpPriorMeasure`
* `Papers.«arxiv-2206.00720».mnpPriorPDFReal`
* `Papers.«arxiv-2206.00720».stackedDesignMatrix`
* `Papers.«arxiv-2206.00720».obsBlockCov`
* `Papers.«arxiv-2206.00720».stackedCovMatrix`
* `Papers.«arxiv-2206.00720».mvNormalZeroCDF`
* `Papers.«arxiv-2206.00720».diagScaleMatrix`
* `Papers.«arxiv-2206.00720».corrMatrix`
* `Papers.«arxiv-2206.00720».sunPDFReal`
* `Papers.«arxiv-2206.00720».sunMeasure`
* `Papers.«arxiv-2206.00720».truncatedNormalPDFReal`
* `Papers.«arxiv-2206.00720».truncatedNormalMeasure`
* `Papers.«arxiv-2206.00720».mnpJointMean`
* `Papers.«arxiv-2206.00720».mnpLikelihood`
* `Papers.«arxiv-2206.00720».mnpMarginalCov`
* `Papers.«arxiv-2206.00720».postScaleMatrix`
* `Papers.«arxiv-2206.00720».postDeltaMatrix`
* `Papers.«arxiv-2206.00720».postGammaMatrix`
* `Papers.«arxiv-2206.00720».condBetaCov`
* `Papers.«arxiv-2206.00720».condBetaMean`
* `Papers.«arxiv-2206.00720».woodburyHMatrix`
-/

public section

namespace Papers.arxiv_2206_00720

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Matrix Kronecker ENNReal RealInnerProductSpace

/-! ### 1. Standard Basis Vectors, Contrast Matrices & Kronecker Design Blocks -/

/-- The standard basis vector $\mathbf{v}_\ell \in \mathbb{R}^{m+1}$ with value $1$ in position
$\ell$ and $0$ elsewhere (`main.tex:279`). -/
noncomputable def stdBasisVec {m : ℕ} (ℓ : Fin (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Pi.single ℓ (1 : ℝ))

theorem stdBasisVec_def {m : ℕ} (ℓ : Fin (m + 1)) :
    stdBasisVec ℓ = WithLp.toLp 2 (Pi.single ℓ (1 : ℝ)) := by rfl

@[simp]
theorem stdBasisVec_apply {m : ℕ} (ℓ j : Fin (m + 1)) :
    stdBasisVec ℓ j = if j = ℓ then 1 else 0 := by simp [stdBasisVec]

theorem stdBasisVec_apply_self {m : ℕ} (ℓ : Fin (m + 1)) :
    stdBasisVec ℓ ℓ = 1 := by simp

theorem stdBasisVec_apply_ne {m : ℕ} {ℓ j : Fin (m + 1)} (h : j ≠ ℓ) :
    stdBasisVec ℓ j = 0 := by simp [h]

/-- The $(L-1) \times L$ contrast matrix $\mathbf{V}_{[-\ell]}$ (`main.tex:279`) for $L = m + 1$,
whose $r$-th row ($r \in \mathrm{Fin}\ m$, corresponding to
$k = \ell.\mathrm{succAbove}\ r \neq \ell$) is $(\mathbf{v}_k - \mathbf{v}_\ell)^\intercal$. -/
noncomputable def contrastMatrix {m : ℕ} (ℓ : Fin (m + 1)) :
    Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun (r : Fin m) (j : Fin (m + 1)) ↦
    stdBasisVec (ℓ.succAbove r) j - stdBasisVec ℓ j

theorem contrastMatrix_def {m : ℕ} (ℓ : Fin (m + 1)) :
    contrastMatrix ℓ = Matrix.of fun (r : Fin m) (j : Fin (m + 1)) ↦
      stdBasisVec (ℓ.succAbove r) j - stdBasisVec ℓ j := by rfl

@[simp]
theorem contrastMatrix_apply {m : ℕ} (ℓ : Fin (m + 1)) (r : Fin m) (j : Fin (m + 1)) :
    contrastMatrix ℓ r j =
      (if j = ℓ.succAbove r then 1 else 0) - (if j = ℓ then 1 else 0) := by
  simp [contrastMatrix]

@[simp]
theorem contrastMatrix_mulVec {m : ℕ} (ℓ : Fin (m + 1)) (z : Fin (m + 1) → ℝ) (r : Fin m) :
    (contrastMatrix ℓ *ᵥ z) r = z (ℓ.succAbove r) - z ℓ := by
  simp [mulVec, dotProduct, sub_mul]

/-- The rows of $\mathbf{V}_{[-\ell]}$ are linearly independent: if
$(\mathbf{V}_{[-\ell]})^\intercal \mathbf{u} = \boldsymbol{0}$, then
$\mathbf{u} = \boldsymbol{0}$. -/
theorem contrastMatrix_transpose_mulVec_injective {m : ℕ} (ℓ : Fin (m + 1))
    {u : Fin m → ℝ} (hu : (contrastMatrix ℓ)ᵀ *ᵥ u = 0) : u = 0 := by
  ext r
  have hr := congrFun hu (ℓ.succAbove r)
  simp only [Pi.zero_apply, mulVec, dotProduct, transpose_apply, contrastMatrix_apply] at hr
  have hne : ℓ.succAbove r ≠ ℓ := Fin.succAbove_ne ℓ r
  simp only [hne, ↓reduceIte, sub_zero] at hr
  rw [Finset.sum_eq_single r] at hr
  · simpa using hr
  · intro s _ hsr
    have hne' : ℓ.succAbove r ≠ ℓ.succAbove s :=
      (Fin.succAboveOrderEmb ℓ).injective.ne hsr.symm
    simp [hne']
  · intro hr'
    exact (hr' (Finset.mem_univ r)).elim

/-- The $(L-1) \times (L-1)$ reduced contrast matrix $\bar{\mathbf{V}}_{[-\ell]}$ (`main.tex:280`)
obtained by removing the $L$-th column (`Fin.last m`) from $\mathbf{V}_{[-\ell]}$. -/
noncomputable def reducedContrastMatrix {m : ℕ} (ℓ : Fin (m + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  (contrastMatrix ℓ).submatrix id Fin.castSucc

theorem reducedContrastMatrix_def {m : ℕ} (ℓ : Fin (m + 1)) :
    reducedContrastMatrix ℓ = (contrastMatrix ℓ).submatrix id Fin.castSucc := by rfl

@[simp]
theorem reducedContrastMatrix_apply {m : ℕ} (ℓ : Fin (m + 1)) (r c : Fin m) :
    reducedContrastMatrix ℓ r c = contrastMatrix ℓ r (Fin.castSucc c) := by rfl

/-- A covariate vector $\mathbf{x}_i \in \mathbb{R}^p$ viewed as a $1 \times p$ row matrix
$\mathbf{x}_i^\intercal$ for Kronecker products (`main.tex:280`). -/
noncomputable def rowCovariate {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : Matrix Unit (Fin p) ℝ :=
  Matrix.of fun _ j ↦ x j

theorem rowCovariate_def {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    rowCovariate x = Matrix.of fun _ j ↦ x j := by rfl

@[simp]
theorem rowCovariate_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (u : Unit) (j : Fin p) :
    rowCovariate x u j = x j := by rfl

/-- The $(L-1) \times p(L-1)$ observation design block
$\mathbf{X}_{i[-\ell]} = -\bar{\mathbf{V}}_{[-\ell]} \otimes \mathbf{x}_i^\intercal$
(`main.tex:280`). -/
noncomputable def obsDesignBlock {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (ℓ : Fin (m + 1)) : Matrix (Fin m) (Fin m × Fin p) ℝ :=
  Matrix.of fun (r : Fin m) (cj : Fin m × Fin p) ↦
    -reducedContrastMatrix ℓ r cj.1 * x cj.2

theorem obsDesignBlock_def {m p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (ℓ : Fin (m + 1)) :
    obsDesignBlock x ℓ = Matrix.of fun (r : Fin m) (cj : Fin m × Fin p) ↦
      -reducedContrastMatrix ℓ r cj.1 * x cj.2 := by rfl

@[simp]
theorem obsDesignBlock_apply {m p : ℕ} (x : EuclideanSpace ℝ (Fin p)) (ℓ : Fin (m + 1))
    (r : Fin m) (cj : Fin m × Fin p) :
    obsDesignBlock x ℓ r cj = -reducedContrastMatrix ℓ r cj.1 * x cj.2 := by rfl

/-- Exact Kronecker product identity $\mathbf{X}_{i[-\ell]} = -\bar{\mathbf{V}}_{[-\ell]} \otimes
\mathbf{x}_i^\intercal$ (`main.tex:280`). -/
theorem obsDesignBlock_eq_kronecker {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (ℓ : Fin (m + 1)) :
    obsDesignBlock x ℓ =
      ((-reducedContrastMatrix ℓ) ⊗ₖ rowCovariate x).submatrix (fun r ↦ (r, ())) id := by
  ext r ⟨c, j⟩
  simp [obsDesignBlock, Matrix.kroneckerMap_apply]

/-! ### 2. Identifiability Baseline, Latent Utilities & MNP Model -/

/-- Extension of $\boldsymbol{\beta} = (\boldsymbol{\beta}_1^\intercal, \ldots,
\boldsymbol{\beta}_{L-1}^\intercal)^\intercal \in \mathbb{R}^{p(L-1)}$ to all $L = m + 1$ classes
by setting $\boldsymbol{\beta}_L = \boldsymbol{0}$ for identifiability (`main.tex:241`). -/
noncomputable def extendBetaZero {m p : ℕ} (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    Fin (m + 1) → EuclideanSpace ℝ (Fin p) :=
  Fin.lastCases 0 fun c ↦ WithLp.toLp 2 fun j ↦ β (c, j)

theorem extendBetaZero_def {m p : ℕ} (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    extendBetaZero β = Fin.lastCases 0 fun c ↦ WithLp.toLp 2 fun j ↦ β (c, j) := by rfl

@[simp]
theorem extendBetaZero_castSucc {m p : ℕ} (β : EuclideanSpace ℝ (Fin m × Fin p))
    (c : Fin m) (j : Fin p) :
    extendBetaZero β (Fin.castSucc c) j = β (c, j) := by simp [extendBetaZero]

@[simp]
theorem extendBetaZero_last {m p : ℕ} (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    extendBetaZero β (Fin.last m) = 0 := by simp [extendBetaZero]

/-- For every choice index $\ell \in \mathrm{Fin}\ (m + 1)$, the linear predictor
$\mathbf{x}_i^\intercal \boldsymbol{\beta}_\ell$ equals the sum over non-baseline classes
$c \in \mathrm{Fin}\ m$ weighted by $(\mathbf{v}_\ell)_c$ because
$\boldsymbol{\beta}_L = \boldsymbol{0}$. -/
theorem inner_extendBetaZero_eq_sum {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (ℓ : Fin (m + 1)) :
    ⟪x, extendBetaZero β ℓ⟫ =
      ∑ c : Fin m, stdBasisVec ℓ (Fin.castSucc c) * ∑ j : Fin p, x j * β (c, j) := by
  induction ℓ using Fin.lastCases with
  | last =>
    simp only [extendBetaZero_last, inner_zero_right, stdBasisVec_apply,
      Fin.castSucc_ne_last, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  | cast c₀ =>
    rw [PiLp.inner_apply]
    simp only [extendBetaZero_castSucc, RCLike.inner_apply, conj_trivial, stdBasisVec_apply,
      Fin.castSucc_inj]
    rw [Finset.sum_eq_single c₀]
    · simp [mul_comm]
    · intro c _ hc; simp [hc]
    · intro hc₀; exact (hc₀ (Finset.mem_univ c₀)).elim

/-- Key algebraic identity linking $\mathbf{X}_{i[-\ell]} \boldsymbol{\beta}$ to pairwise mean
utility differences $\mathbf{x}_i^\intercal \boldsymbol{\beta}_\ell -
\mathbf{x}_i^\intercal \boldsymbol{\beta}_k$ (`main.tex:237, 280–285`). -/
theorem obsDesignBlock_mulVec_apply {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (ℓ : Fin (m + 1)) (r : Fin m) :
    (obsDesignBlock x ℓ *ᵥ β.ofLp) r =
      ⟪x, extendBetaZero β ℓ⟫ - ⟪x, extendBetaZero β (ℓ.succAbove r)⟫ := by
  rw [inner_extendBetaZero_eq_sum x β ℓ, inner_extendBetaZero_eq_sum x β (ℓ.succAbove r)]
  rw [← Finset.sum_sub_distrib]
  simp only [mulVec, dotProduct, obsDesignBlock_apply, reducedContrastMatrix_apply,
    contrastMatrix_apply, ← stdBasisVec_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← sub_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- The latent utility vector $\mathbf{z}_i = (z_{i1}, \ldots, z_{iL})^\intercal$
with components $z_{i\ell} = \mathbf{x}_i^\intercal \boldsymbol{\beta}_\ell + \epsilon_{i\ell}$
(`main.tex:230`). -/
noncomputable def latentUtility {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p))
    (ε : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun ℓ ↦ ⟪x, extendBetaZero β ℓ⟫ + ε ℓ

theorem latentUtility_def {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (ε : EuclideanSpace ℝ (Fin (m + 1))) :
    latentUtility x β ε = WithLp.toLp 2 fun ℓ ↦ ⟪x, extendBetaZero β ℓ⟫ + ε ℓ := by rfl

@[simp]
theorem latentUtility_apply {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (ε : EuclideanSpace ℝ (Fin (m + 1)))
    (ℓ : Fin (m + 1)) :
    latentUtility x β ε ℓ = ⟪x, extendBetaZero β ℓ⟫ + ε ℓ := by rfl

/-- The maximal-utility choice event $\{\boldsymbol{\epsilon}_i \in \mathbb{R}^L \mid
z_{i\ell} > z_{ik}, \forall k \neq \ell\}$ of Equation `(1)` (`main.tex:236–239`). -/
def choiceEvent {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (ℓ : Fin (m + 1)) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {ε | ∀ k ≠ ℓ, latentUtility x β ε k < latentUtility x β ε ℓ}

theorem choiceEvent_def {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (ℓ : Fin (m + 1)) :
    choiceEvent x β ℓ =
      {ε | ∀ k ≠ ℓ, latentUtility x β ε k < latentUtility x β ε ℓ} := by rfl

@[simp]
theorem mem_choiceEvent_iff {m p : ℕ} (x : EuclideanSpace ℝ (Fin p))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (ℓ : Fin (m + 1))
    (ε : EuclideanSpace ℝ (Fin (m + 1))) :
    ε ∈ choiceEvent x β ℓ ↔
      ∀ k ≠ ℓ, ⟪x, extendBetaZero β k⟫ + ε k < ⟪x, extendBetaZero β ℓ⟫ + ε ℓ := by rfl

/-- Reformulation of the maximal-utility choice event `(1)` in terms of the contrast matrix
$\mathbf{V}_{[-\ell]}$ and design block $\mathbf{X}_{i[-\ell]}$ (`main.tex:236–238, 279–285`). -/
theorem mem_choiceEvent_iff_contrastMatrix_mulVec_lt {m p : ℕ}
    (x : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin m × Fin p))
    (ℓ : Fin (m + 1)) (ε : EuclideanSpace ℝ (Fin (m + 1))) :
    ε ∈ choiceEvent x β ℓ ↔
      ∀ r : Fin m, (contrastMatrix ℓ *ᵥ ε.ofLp) r < (obsDesignBlock x ℓ *ᵥ β.ofLp) r := by
  simp only [mem_choiceEvent_iff, contrastMatrix_mulVec, obsDesignBlock_mulVec_apply]
  constructor
  · intro h r
    have hr := h (ℓ.succAbove r) (Fin.succAbove_ne ℓ r)
    linarith
  · intro h k hk
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
    have hr := h r
    linarith

/-- The MNP choice probability $\Pr(y_i = \ell \mid \boldsymbol{\beta}_1, \ldots,
\boldsymbol{\beta}_L, \mathbf{x}_i)$ of Equation `(1)` (`main.tex:236–239`). -/
noncomputable def mnpChoiceProb {m p : ℕ} (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin m × Fin p))
    (ℓ : Fin (m + 1)) : ℝ :=
  (multivariateGaussian 0 S).real (choiceEvent x β ℓ)

theorem mnpChoiceProb_def {m p : ℕ} (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin m × Fin p))
    (ℓ : Fin (m + 1)) :
    mnpChoiceProb S x β ℓ = (multivariateGaussian 0 S).real (choiceEvent x β ℓ) := by rfl

/-- The isotropic Gaussian prior covariance matrix $\nu^2 \mathbf{I}_{p(L-1)}$ of Equation `(2)`
(`main.tex:244`). -/
def mnpPriorCov (m p : ℕ) (ν : ℝ) : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ :=
  (ν ^ 2) • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ)

theorem mnpPriorCov_def (m p : ℕ) (ν : ℝ) :
    mnpPriorCov m p ν = (ν ^ 2) • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) := by rfl

theorem mnpPriorCov_posDef {m p : ℕ} {ν : ℝ} (hν : ν ≠ 0) :
    (mnpPriorCov m p ν).PosDef :=
  Matrix.PosDef.smul Matrix.PosDef.one (sq_pos_of_ne_zero hν)

/-- The isotropic Gaussian prior distribution
$\boldsymbol{\beta} \sim \mathrm{N}_{p(L-1)}(\boldsymbol{0}, \nu^2 \mathbf{I}_{p(L-1)})$
of Equation `(2)` (`main.tex:244`). -/
noncomputable def mnpPriorMeasure (m p : ℕ) (ν : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m × Fin p)) :=
  multivariateGaussian 0 (mnpPriorCov m p ν)

theorem mnpPriorMeasure_def (m p : ℕ) (ν : ℝ) :
    mnpPriorMeasure m p ν = multivariateGaussian 0 (mnpPriorCov m p ν) := by rfl

/-- The isotropic Gaussian prior density $\phi_{p(L-1)}(\boldsymbol{\beta};
\nu^2 \mathbf{I}_{p(L-1)})$ of Equation `(2)` (`main.tex:244`). -/
noncomputable def mnpPriorPDFReal (m p : ℕ) (ν : ℝ)
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : ℝ :=
  multivariateGaussianPDFReal 0 (mnpPriorCov m p ν) β

theorem mnpPriorPDFReal_def (m p : ℕ) (ν : ℝ) :
    mnpPriorPDFReal m p ν = multivariateGaussianPDFReal 0 (mnpPriorCov m p ν) := by rfl

@[simp]
theorem mnpPriorPDFReal_apply (m p : ℕ) (ν : ℝ) (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    mnpPriorPDFReal m p ν β = multivariateGaussianPDFReal 0 (mnpPriorCov m p ν) β := by rfl

/-! ### 3. Stacked Design Matrix $\bar{\mathbf{X}}$ and Block-Diagonal Covariance -/

/-- The $n(L-1) \times p(L-1)$ stacked design matrix $\bar{\mathbf{X}}$ (`main.tex:288`) with
row blocks $\bar{\mathbf{X}}_{[i]} = \mathbf{X}_{i[-y_i]}$ for $i \in \mathrm{Fin}\ n$. -/
noncomputable def stackedDesignMatrix {n m p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin n) (Fin m × Fin p) ℝ :=
  Matrix.of fun (ri : Fin m × Fin n) (cj : Fin m × Fin p) ↦
    obsDesignBlock (X ri.2) (y ri.2) ri.1 cj

theorem stackedDesignMatrix_def {n m p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    stackedDesignMatrix X y = Matrix.of fun (ri : Fin m × Fin n) (cj : Fin m × Fin p) ↦
      obsDesignBlock (X ri.2) (y ri.2) ri.1 cj := by rfl

@[simp]
theorem stackedDesignMatrix_apply {n m p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (ri : Fin m × Fin n) (cj : Fin m × Fin p) :
    stackedDesignMatrix X y ri cj = obsDesignBlock (X ri.2) (y ri.2) ri.1 cj := by rfl

@[simp]
theorem stackedDesignMatrix_mulVec_apply {n m p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : Fin m × Fin p → ℝ) (r : Fin m) (i : Fin n) :
    (stackedDesignMatrix X y *ᵥ β) (r, i) = (obsDesignBlock (X i) (y i) *ᵥ β) r := by rfl

/-- The $(L-1) \times (L-1)$ transformed covariance block
$\boldsymbol{\Lambda}_{[ii]} = \mathbf{V}_{[-\ell]} \boldsymbol{\Sigma}
\mathbf{V}_{[-\ell]}^\intercal$ (`main.tex:285, 288`). -/
noncomputable def obsBlockCov {m : ℕ} (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ℓ : Fin (m + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  contrastMatrix ℓ * S * (contrastMatrix ℓ)ᵀ

theorem obsBlockCov_def {m : ℕ} (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (ℓ : Fin (m + 1)) :
    obsBlockCov S ℓ = contrastMatrix ℓ * S * (contrastMatrix ℓ)ᵀ := by rfl

/-- Because $\mathbf{V}_{[-\ell]}$ has full row rank, if $\boldsymbol{\Sigma}$ is positive definite,
then $\boldsymbol{\Lambda}_{[ii]} = \mathbf{V}_{[-\ell]} \boldsymbol{\Sigma}
\mathbf{V}_{[-\ell]}^\intercal$ is positive definite. -/
theorem obsBlockCov_posDef {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.PosDef) (ℓ : Fin (m + 1)) :
    (obsBlockCov S ℓ).PosDef := by
  change (contrastMatrix ℓ * S * (contrastMatrix ℓ)ᴴ).PosDef
  refine hS.mul_mul_conjTranspose_same fun u v huv ↦ ?_
  change u ᵥ* contrastMatrix ℓ = v ᵥ* contrastMatrix ℓ at huv
  have hzero : (contrastMatrix ℓ)ᵀ *ᵥ (u - v) = 0 := by
    rw [mulVec_sub, ← vecMul_transpose, transpose_transpose,
      ← vecMul_transpose, transpose_transpose, huv, sub_self]
  exact sub_eq_zero.mp (contrastMatrix_transpose_mulVec_injective ℓ hzero)

/-- The $n(L-1) \times n(L-1)$ block-diagonal covariance matrix $\boldsymbol{\Lambda}$
(`main.tex:288`) with diagonal blocks $\boldsymbol{\Lambda}_{[ii]} = \mathbf{V}_{[-y_i]}
\boldsymbol{\Sigma} \mathbf{V}_{[-y_i]}^\intercal$ for $i \in \mathrm{Fin}\ n$. -/
noncomputable def stackedCovMatrix {n m : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.blockDiagonal fun i ↦ obsBlockCov S (y i)

theorem stackedCovMatrix_def {n m : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : Fin n → Fin (m + 1)) :
    stackedCovMatrix S y = Matrix.blockDiagonal fun i ↦ obsBlockCov S (y i) := by rfl

@[simp]
theorem stackedCovMatrix_apply_eq {n m : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : Fin n → Fin (m + 1))
    (r s : Fin m) (i : Fin n) :
    stackedCovMatrix S y (r, i) (s, i) = obsBlockCov S (y i) r s := by simp [stackedCovMatrix]

theorem stackedCovMatrix_apply_ne {n m : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : Fin n → Fin (m + 1))
    (r s : Fin m) {i j : Fin n} (hij : i ≠ j) :
    stackedCovMatrix S y (r, i) (s, j) = 0 := by
  simp [stackedCovMatrix, Matrix.blockDiagonal_apply, hij]

/-- Block-wise action of `stackedCovMatrix S y` on a vector `u : Fin m × Fin n → ℝ`. -/
@[simp]
theorem stackedCovMatrix_mulVec_apply {n m : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (y : Fin n → Fin (m + 1))
    (u : Fin m × Fin n → ℝ) (r : Fin m) (i : Fin n) :
    (stackedCovMatrix S y *ᵥ u) (r, i) = (obsBlockCov S (y i) *ᵥ fun s ↦ u (s, i)) r := by
  change ∑ sj : Fin m × Fin n, stackedCovMatrix S y (r, i) sj * u sj =
    ∑ s : Fin m, obsBlockCov S (y i) r s * u (s, i)
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single i]
  · simp [stackedCovMatrix_apply_eq]
  · intro j _ hji; simp [stackedCovMatrix_apply_ne S y r _ (Ne.symm hji)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- If $\boldsymbol{\Sigma}$ is positive definite, then the block-diagonal covariance matrix
$\boldsymbol{\Lambda}$ is positive definite. -/
theorem stackedCovMatrix_posDef {n m : ℕ}
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosDef)
    (y : Fin n → Fin (m + 1)) :
    (stackedCovMatrix S y).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [stackedCovMatrix, IsHermitian, blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun i ↦ (obsBlockCov_posDef hS (y i)).isHermitian.eq)
  · have hne : ∃ i : Fin n, (fun r : Fin m ↦ u (r, i)) ≠ 0 := by
      by_contra h
      push Not at h
      apply hu
      ext ⟨r, i⟩
      exact congrFun (h i) r
    have hsum : star u ⬝ᵥ (stackedCovMatrix S y *ᵥ u) =
        ∑ i : Fin n,
          star (fun r ↦ u (r, i)) ⬝ᵥ (obsBlockCov S (y i) *ᵥ fun s ↦ u (s, i)) := by
      change ∑ ri : Fin m × Fin n, u ri * (stackedCovMatrix S y *ᵥ u) ri =
        ∑ i : Fin n, ∑ r : Fin m, u (r, i) * (obsBlockCov S (y i) *ᵥ fun s ↦ u (s, i)) r
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      rw [stackedCovMatrix_mulVec_apply]
    rw [hsum]
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀,
      (obsBlockCov_posDef hS (y i₀)).dotProduct_mulVec_pos hi₀⟩
    exact (obsBlockCov_posDef hS (y i)).posSemidef.dotProduct_mulVec_nonneg _

/-! ### 4. Orthants, Centered Gaussian CDF & Scale/Correlation Decomposition -/

/-- The closed lower orthant $\{\mathbf{z} \in \mathbb{R}^\iota \mid \forall j, z_j \le u_j\}$. -/
def orthantIic {ι : Type*} (u : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {z | ∀ j, z j ≤ u j}

theorem orthantIic_def {ι : Type*} (u : EuclideanSpace ℝ ι) :
    orthantIic u = {z | ∀ j, z j ≤ u j} := by rfl

@[simp]
theorem mem_orthantIic_iff {ι : Type*} (u z : EuclideanSpace ℝ ι) :
    z ∈ orthantIic u ↔ ∀ j, z j ≤ u j := by rfl

/-- The open lower orthant $\{\mathbf{z} \in \mathbb{R}^\iota \mid \forall j, z_j < u_j\}$. -/
def orthantIio {ι : Type*} (u : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι) :=
  {z | ∀ j, z j < u j}

theorem orthantIio_def {ι : Type*} (u : EuclideanSpace ℝ ι) :
    orthantIio u = {z | ∀ j, z j < u j} := by rfl

@[simp]
theorem mem_orthantIio_iff {ι : Type*} (u z : EuclideanSpace ℝ ι) :
    z ∈ orthantIio u ↔ ∀ j, z j < u j := by rfl

/-- The truncation orthant $A_{-\boldsymbol{\gamma}} = \{\mathbf{a} \in \mathbb{R}^\kappa \mid
\forall j, a_j \ge -\gamma_j\}$ of Equation `(3)` (`main.tex:273`). -/
def orthantAbove {κ : Type*} (γ : EuclideanSpace ℝ κ) : Set (EuclideanSpace ℝ κ) :=
  {a | ∀ j, -γ j ≤ a j}

theorem orthantAbove_def {κ : Type*} (γ : EuclideanSpace ℝ κ) :
    orthantAbove γ = {a | ∀ j, -γ j ≤ a j} := by rfl

@[simp]
theorem mem_orthantAbove_iff {κ : Type*} (γ a : EuclideanSpace ℝ κ) :
    a ∈ orthantAbove γ ↔ ∀ j, -γ j ≤ a j := by rfl

/-- The non-negative orthant $[0, \infty)^\kappa = A_{\boldsymbol{0}}$ (`main.tex:310, 375`). -/
def nonnegOrthant (κ : Type*) : Set (EuclideanSpace ℝ κ) :=
  {a | ∀ j, 0 ≤ a j}

theorem nonnegOrthant_def (κ : Type*) :
    nonnegOrthant κ = {a | ∀ j, 0 ≤ a j} := by rfl

@[simp]
theorem mem_nonnegOrthant_iff {κ : Type*} (a : EuclideanSpace ℝ κ) :
    a ∈ nonnegOrthant κ ↔ ∀ j, 0 ≤ a j := by rfl

@[simp]
theorem orthantAbove_zero (κ : Type*) :
    orthantAbove (0 : EuclideanSpace ℝ κ) = nonnegOrthant κ := by ext a; simp

/-- The cumulative distribution function $\Phi_h(\mathbf{u}; \mathbf{W})$ of a centered multivariate
normal distribution $\mathrm{N}_h(\boldsymbol{0}, \mathbf{W})$ evaluated at $\mathbf{u}$
(`main.tex:267`). -/
noncomputable def mvNormalZeroCDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  ∫ z in orthantIic u, multivariateGaussianPDFReal 0 W z

theorem mvNormalZeroCDF_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    mvNormalZeroCDF W u = ∫ z in orthantIic u, multivariateGaussianPDFReal 0 W z := by rfl

theorem mvNormalZeroCDF_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    0 ≤ mvNormalZeroCDF W u :=
  setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun z ↦ multivariateGaussianPDFReal_nonneg 0 W z)

/-- The diagonal scale matrix $\boldsymbol{\omega} = (\boldsymbol{\Omega} \odot \mathbf{I}_q)^{1/2}$
with diagonal entries $\sqrt{\Omega_{ii}}$ (`main.tex:266`). -/
noncomputable def diagScaleMatrix {ι : Type*} [DecidableEq ι]
    (Ω : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (Ω i i)

theorem diagScaleMatrix_def {ι : Type*} [DecidableEq ι] (Ω : Matrix ι ι ℝ) :
    diagScaleMatrix Ω = Matrix.diagonal fun i ↦ Real.sqrt (Ω i i) := by rfl

@[simp]
theorem diagScaleMatrix_apply_self {ι : Type*} [DecidableEq ι]
    (Ω : Matrix ι ι ℝ) (i : ι) :
    diagScaleMatrix Ω i i = Real.sqrt (Ω i i) := by simp [diagScaleMatrix]

theorem diagScaleMatrix_apply_ne {ι : Type*} [DecidableEq ι]
    (Ω : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    diagScaleMatrix Ω i j = 0 := by simp [diagScaleMatrix, hij]

/-- The standardized correlation matrix $\bar{\boldsymbol{\Omega}} = \boldsymbol{\omega}^{-1}
\boldsymbol{\Omega} \boldsymbol{\omega}^{-1}$ (`main.tex:266`). -/
noncomputable def corrMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (diagScaleMatrix Ω)⁻¹ * Ω * (diagScaleMatrix Ω)⁻¹

theorem corrMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℝ) :
    corrMatrix Ω = (diagScaleMatrix Ω)⁻¹ * Ω * (diagScaleMatrix Ω)⁻¹ := by rfl

/-! ### 5. Unified Skew-Normal (SUN) & Truncated Multivariate Normal Distributions -/

/-- The Unified Skew-Normal density function $p(\boldsymbol{\beta})$ for
$\boldsymbol{\beta} \sim \mathrm{SUN}_{q,h}(\boldsymbol{\xi}, \boldsymbol{\Omega},
\boldsymbol{\Delta}, \boldsymbol{\gamma}, \boldsymbol{\Gamma})$ (`main.tex:261–267`). -/
noncomputable def sunPDFReal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ) (β : EuclideanSpace ℝ ι) : ℝ :=
  multivariateGaussianPDFReal ξ Ω β *
    (mvNormalZeroCDF (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ)
      (γ + WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp)) /
      mvNormalZeroCDF Γ γ)

theorem sunPDFReal_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ) (β : EuclideanSpace ℝ ι) :
    sunPDFReal ξ Ω Δ γ Γ β =
      multivariateGaussianPDFReal ξ Ω β *
        (mvNormalZeroCDF (Γ - Δᵀ * (corrMatrix Ω)⁻¹ * Δ)
          (γ + WithLp.toLp 2 ((Δᵀ * (corrMatrix Ω)⁻¹ * (diagScaleMatrix Ω)⁻¹) *ᵥ (β - ξ).ofLp)) /
          mvNormalZeroCDF Γ γ) := by rfl

/-- The Unified Skew-Normal measure $\mathrm{SUN}_{q,h}(\boldsymbol{\xi}, \boldsymbol{\Omega},
\boldsymbol{\Delta}, \boldsymbol{\gamma}, \boldsymbol{\Gamma})$ on $\mathbb{R}^\iota$
(`main.tex:261–267`). -/
noncomputable def sunMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity fun β ↦ ENNReal.ofReal (sunPDFReal ξ Ω Δ γ Γ β)

theorem sunMeasure_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (ξ : EuclideanSpace ℝ ι) (Ω : Matrix ι ι ℝ) (Δ : Matrix ι κ ℝ)
    (γ : EuclideanSpace ℝ κ) (Γ : Matrix κ κ ℝ) :
    sunMeasure ξ Ω Δ γ Γ =
      volume.withDensity fun β ↦ ENNReal.ofReal (sunPDFReal ξ Ω Δ γ Γ β) := by rfl

/-- The density function of the $h$-variate normal distribution $\mathrm{TN}_h(\mathbf{m},
\mathbf{W}; A)$ truncated to $A \subseteq \mathbb{R}^\kappa$ (`main.tex:270–273`). -/
noncomputable def truncatedNormalPDFReal {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (W : Matrix κ κ ℝ) (A : Set (EuclideanSpace ℝ κ))
    (z : EuclideanSpace ℝ κ) : ℝ :=
  A.indicator (fun x ↦ multivariateGaussianPDFReal m W x /
    ∫ y in A, multivariateGaussianPDFReal m W y) z

theorem truncatedNormalPDFReal_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (W : Matrix κ κ ℝ) (A : Set (EuclideanSpace ℝ κ))
    (z : EuclideanSpace ℝ κ) :
    truncatedNormalPDFReal m W A z =
      A.indicator (fun x ↦ multivariateGaussianPDFReal m W x /
        ∫ y in A, multivariateGaussianPDFReal m W y) z := by rfl

/-- The truncated $h$-variate normal probability measure
$\mathrm{TN}_h(\mathbf{m}, \mathbf{W}; A)$ on $\mathbb{R}^\kappa$ (`main.tex:270–273`). -/
noncomputable def truncatedNormalMeasure {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (W : Matrix κ κ ℝ) (A : Set (EuclideanSpace ℝ κ)) :
    Measure (EuclideanSpace ℝ κ) :=
  volume.withDensity fun z ↦ ENNReal.ofReal (truncatedNormalPDFReal m W A z)

theorem truncatedNormalMeasure_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) (W : Matrix κ κ ℝ) (A : Set (EuclideanSpace ℝ κ)) :
    truncatedNormalMeasure m W A =
      volume.withDensity fun z ↦ ENNReal.ofReal (truncatedNormalPDFReal m W A z) := by rfl

/-! ### 6. Posterior SUN Parameters (Section 2) & Dual Variational Matrices (Section 3) -/

/-- The stacked linear predictor $\bar{\mathbf{X}} \boldsymbol{\beta} \in \mathbb{R}^{n(L-1)}$
(`main.tex:285`). -/
noncomputable def mnpJointMean {n m p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 (stackedDesignMatrix X y *ᵥ β.ofLp)

theorem mnpJointMean_def {n m p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    mnpJointMean X y β = WithLp.toLp 2 (stackedDesignMatrix X y *ᵥ β.ofLp) := by rfl

@[simp]
theorem mnpJointMean_apply {n m p : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) (r : Fin m) (i : Fin n) :
    mnpJointMean X y β (r, i) = (obsDesignBlock (X i) (y i) *ᵥ β.ofLp) r := by rfl

/-- The full-sample MNP likelihood $p(\mathbf{y} \mid \boldsymbol{\beta}, \mathbf{X}) =
\prod_{i=1}^n p(y_i \mid \boldsymbol{\beta}, \mathbf{x}_i)$ (`main.tex:285`). -/
noncomputable def mnpLikelihood {n m p : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) : ℝ :=
  ∏ i : Fin n, mnpChoiceProb S (X i) β (y i)

theorem mnpLikelihood_def {n m p : ℕ}
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (β : EuclideanSpace ℝ (Fin m × Fin p)) :
    mnpLikelihood S X y β = ∏ i : Fin n, mnpChoiceProb S (X i) β (y i) := by rfl

/-- The $n(L-1) \times n(L-1)$ marginal latent utility covariance matrix
$\nu^2 \bar{\mathbf{X}} \bar{\mathbf{X}}^\intercal + \boldsymbol{\Lambda}$ (`main.tex:300, 390`). -/
noncomputable def mnpMarginalCov {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (ν ^ 2) • (stackedDesignMatrix X y * (stackedDesignMatrix X y)ᵀ) + stackedCovMatrix S y

theorem mnpMarginalCov_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    mnpMarginalCov ν S X y =
      (ν ^ 2) • (stackedDesignMatrix X y * (stackedDesignMatrix X y)ᵀ) +
        stackedCovMatrix S y := by rfl

/-- The diagonal scale matrix
$\mathbf{s} = [(\nu^2 \bar{\mathbf{X}} \bar{\mathbf{X}}^\intercal + \boldsymbol{\Lambda})
\odot \mathbf{I}_{n(L-1)}]^{1/2}$ of Theorem 1 (`main.tex:300`). -/
noncomputable def postScaleMatrix {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  diagScaleMatrix (mnpMarginalCov ν S X y)

theorem postScaleMatrix_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    postScaleMatrix ν S X y = diagScaleMatrix (mnpMarginalCov ν S X y) := by rfl

/-- The posterior skewness matrix $\boldsymbol{\Delta}_{\mathrm{pst}} =
\nu \bar{\mathbf{X}}^\intercal \mathbf{s}^{-1}$ of Theorem 1 (`main.tex:300`). -/
noncomputable def postDeltaMatrix {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin p) (Fin m × Fin n) ℝ :=
  ν • ((stackedDesignMatrix X y)ᵀ * (postScaleMatrix ν S X y)⁻¹)

theorem postDeltaMatrix_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    postDeltaMatrix ν S X y =
      ν • ((stackedDesignMatrix X y)ᵀ * (postScaleMatrix ν S X y)⁻¹) := by rfl

/-- The $n(L-1) \times n(L-1)$ posterior correlation matrix
$\boldsymbol{\Gamma}_{\mathrm{pst}} = \mathbf{s}^{-1}(\nu^2 \bar{\mathbf{X}}
\bar{\mathbf{X}}^\intercal + \boldsymbol{\Lambda})\mathbf{s}^{-1}$ of Theorem 1 (`main.tex:300`). -/
noncomputable def postGammaMatrix {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (postScaleMatrix ν S X y)⁻¹ * mnpMarginalCov ν S X y * (postScaleMatrix ν S X y)⁻¹

theorem postGammaMatrix_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    postGammaMatrix ν S X y =
      (postScaleMatrix ν S X y)⁻¹ * mnpMarginalCov ν S X y *
        (postScaleMatrix ν S X y)⁻¹ := by rfl

/-- The conditional posterior covariance matrix
$\mathbf{V} = (\nu^{-2} \mathbf{I}_{p(L-1)} +
\bar{\mathbf{X}}^\intercal \boldsymbol{\Lambda}^{-1} \bar{\mathbf{X}})^{-1}$
of Section 3 (`main.tex:339`). -/
noncomputable def condBetaCov {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ :=
  ((ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) +
    (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y)⁻¹

theorem condBetaCov_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    condBetaCov ν S X y =
      ((ν ^ 2)⁻¹ • (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ) +
        (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ *
          stackedDesignMatrix X y)⁻¹ := by rfl

/-- The conditional posterior mean
$\mathbf{V} \bar{\mathbf{X}}^\intercal \boldsymbol{\Lambda}^{-1} \bar{\mathbf{z}}$
of $\boldsymbol{\beta} \mid \bar{\mathbf{z}}, \bar{\mathbf{y}}, \bar{\mathbf{X}}$
in Section 3 (`main.tex:342`). -/
noncomputable def condBetaMean {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) : EuclideanSpace ℝ (Fin m × Fin p) :=
  WithLp.toLp 2
    ((condBetaCov ν S X y * (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹) *ᵥ z.ofLp)

theorem condBetaMean_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1))
    (z : EuclideanSpace ℝ (Fin m × Fin n)) :
    condBetaMean ν S X y z =
      WithLp.toLp 2
        ((condBetaCov ν S X y * (stackedDesignMatrix X y)ᵀ *
          (stackedCovMatrix S y)⁻¹) *ᵥ z.ofLp) := by rfl

/-- The Woodbury matrix
$\mathbf{H} = \boldsymbol{\Lambda}^{-1} \bar{\mathbf{X}} \mathbf{V}
\bar{\mathbf{X}}^\intercal \boldsymbol{\Lambda}^{-1}$ of Section 3 (`main.tex:391`). -/
noncomputable def woodburyHMatrix {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y * condBetaCov ν S X y *
    (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹

theorem woodburyHMatrix_def {n m p : ℕ} (ν : ℝ)
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → Fin (m + 1)) :
    woodburyHMatrix ν S X y =
      (stackedCovMatrix S y)⁻¹ * stackedDesignMatrix X y * condBetaCov ν S X y *
        (stackedDesignMatrix X y)ᵀ * (stackedCovMatrix S y)⁻¹ := by rfl

end Papers.arxiv_2206_00720
