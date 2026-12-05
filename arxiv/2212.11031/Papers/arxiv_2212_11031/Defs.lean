module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Botond Szabo, Harry van
   Zanten, "Uncertainty quantification for sparse spectral variational approximations in
   Gaussian process regression", arXiv:2212.11031, https://arxiv.org/abs/2212.11031. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.BuresFixedPoint
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Core Definitions for Sparse Spectral Variational Gaussian Process Regression

This module establishes the core mathematical objects for the formalization of Nieman, Szabo,
and van Zanten (`arXiv:2212.11031`), stated directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

- The regression function space `L²(X, μ) := MeasureTheory.Lp ℝ 2 μ` with an orthonormal basis
  `b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)` represented by measurable uniformly bounded functions
  `φ : ℕ → X → ℝ` (`|φ j x| ≤ Cφ`, Assumption `a:bound` / eq. `e:eigbound`).
- The Mercer kernel `mercerKernel` (`e:mercer`) and covariance operator `covOperator` (`e:T`).
- The population spectral features variational posterior mean `varPostMean` (`e:vpmu`),
  covariance matrix `varCovMatrix`, covariance operator `varPostCovOp` (`e:vpcu`), and
  Hilbert-space Gaussian variational posterior measure `varPostMeasure`.
- The frequentist data-generating measure `obsMeasure` (`e:model`) on `Xⁿ × ℝⁿ`.
- Shrinkage weights `nuWeight` (`e:F`), bias/variance/spread quantities `biasTerm`, `varTerm`,
  `spreadTerm` (`def:bias:var`, `def:spread`), coverage ratio `coverageRatio` (`e:Rn`),
  Sobolev class `InSobolevSpace` / `sobolevNormSq` (`def:Sob`), and variational credible balls
  `credibleRadius` / `credibleBall` (`def:credible`).

## Main declarations

- `Papers.arxiv_2212_11031.mercerKernel`, `covOperator`, `priorGP`
- `Papers.arxiv_2212_11031.designMatrix`, `varCovMatrix`, `varPostMeanCoeff`, `varPostMean`
- `Papers.arxiv_2212_11031.varPostCovOp`, `varPostMeasure`
- `Papers.arxiv_2212_11031.designMeasure`, `noiseMeasure`, `dataMeasure`, `obsMeasure`
- `Papers.arxiv_2212_11031.nuWeight`, `biasTerm`, `varTerm`, `spreadTerm`, `contractionRateSq`,
  `coverageRatio`
- `Papers.arxiv_2212_11031.sobolevNormSq`, `InSobolevSpace`, `credibleRadius`, `credibleBall`
- `Papers.arxiv_2212_11031.varPostMeasure_eq_map_stdGaussian_prod_tail`: constructive
  representation of `varPostMeasure` as a pushforward of a fixed product Gaussian measure.

## Source correspondence

- `e:model`, `e:mercer`, `e:T`, `a:bound` (`e:eigbound`), `e:vpmu`, `e:vpcu`, `e:F`,
  `def:bias:var`, `def:spread`, `def:Sob`, `def:credible`, `e:Rn` in
  `variationalUQ.tex` (`arXiv:2212.11031`).

## Formalization Notes

None in the definitions below; the missing `σ⁻²` factor in eq. `e:vpm` (general inducing
variables) is documented in `VariationalKRR.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2212_11031

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped InnerProductSpace BigOperators ENNReal NNReal MatrixOrder

section SecondCountable

/-- Any real Hilbert space admitting a countable `HilbertBasis ℕ ℝ H` is second-countable. -/
theorem secondCountableTopology_of_hilbertBasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) :
    SecondCountableTopology H := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num)
  have hsep : TopologicalSpace.SeparableSpace H :=
    b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous
  exact UniformSpace.secondCountable_of_separable H

end SecondCountable

section AlgebraicKernelAndMatrix

variable {X : Type*}

/-- Mercer series kernel $k(x, y) = \sum_{j=0}^\infty \lambda_j \varphi_j(x) \varphi_j(y)$
(eq. `e:mercer`, 0-indexed). -/
noncomputable def mercerKernel (lam : ℕ → ℝ) (φ : ℕ → X → ℝ) (x y : X) : ℝ :=
  ∑' j : ℕ, lam j * φ j x * φ j y

lemma mercerKernel_def (lam : ℕ → ℝ) (φ : ℕ → X → ℝ) (x y : X) :
    mercerKernel lam φ x y = ∑' j : ℕ, lam j * φ j x * φ j y := by rfl

/-- The Mercer series converges absolutely at every `(x, y)` whenever `lam` is nonnegative and
summable and `φ` is uniformly bounded. -/
theorem summable_mercerKernel_terms {lam : ℕ → ℝ} {φ : ℕ → X → ℝ} {Cφ : ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam)
    (hφ_bdd : ∀ j x, |φ j x| ≤ Cφ) (x y : X) :
    Summable fun j : ℕ ↦ lam j * φ j x * φ j y := by
  have hCφ : 0 ≤ Cφ := le_trans (abs_nonneg _) (hφ_bdd 0 x)
  refine Summable.of_norm_bounded (g := fun j ↦ lam j * Cφ ^ 2) (hlam_sum.mul_right (Cφ ^ 2))
    fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hlam_nn j)]
  have h1 : |φ j x| * |φ j y| ≤ Cφ * Cφ :=
    mul_le_mul (hφ_bdd j x) (hφ_bdd j y) (abs_nonneg _) hCφ
  calc lam j * |φ j x| * |φ j y|
      = lam j * (|φ j x| * |φ j y|) := by ring
    _ ≤ lam j * (Cφ * Cφ) := mul_le_mul_of_nonneg_left h1 (hlam_nn j)
    _ = lam j * Cφ ^ 2 := by ring

/-- Symmetry of the Mercer kernel: `k(x, y) = k(y, x)`. -/
lemma mercerKernel_symm (lam : ℕ → ℝ) (φ : ℕ → X → ℝ) (x y : X) :
    mercerKernel lam φ x y = mercerKernel lam φ y x := by
  simp only [mercerKernel_def]
  congr 1; ext j; ring

/-- The $n \times m$ spectral design matrix $\Phi$ with entries $\Phi_{i, j} = \varphi_j(x_i)$. -/
def designMatrix (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ φ j.1 (x i)

@[simp]
lemma designMatrix_apply (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X)
    (i : Fin n) (j : Fin m) :
    designMatrix φ m x i j = φ j.1 (x i) := by rfl

/-- Stabilized $m \times m$ variational posterior covariance matrix
$C_m = D (I + \sigma^{-2} D \Phi^\top \Phi D)^{-1} D$ with $D = \mathrm{diag}(\sqrt{\lambda_j})$.
When $\lambda_j > 0$ for all $j < m$, it equals $(\Lambda^{-1} + \sigma^{-2}\Phi^\top\Phi)^{-1}$. -/
noncomputable def varCovMatrix (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) : Matrix (Fin m) (Fin m) ℝ :=
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  let Φ := designMatrix φ m x
  D * (1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D))⁻¹ * D

lemma varCovMatrix_def (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    varCovMatrix lam σ φ m x =
      Matrix.diagonal (fun j : Fin m ↦ Real.sqrt (lam j.1)) *
        (1 + σ⁻¹ ^ 2 • (Matrix.diagonal (fun j : Fin m ↦ Real.sqrt (lam j.1)) *
          ((designMatrix φ m x)ᵀ * designMatrix φ m x) *
          Matrix.diagonal (fun j : Fin m ↦ Real.sqrt (lam j.1))))⁻¹ *
        Matrix.diagonal (fun j : Fin m ↦ Real.sqrt (lam j.1)) := by rfl

/-- The inner matrix $I + \sigma^{-2} D \Phi^\top \Phi D$ is positive definite for all `σ`. -/
theorem posDef_one_add_scaled_gram (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
    let Φ := designMatrix φ m x
    (1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)).PosDef := by
  intro D Φ
  have h1 : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
  have hG : (Φᵀ * Φ).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Φ
  have hD : Dᴴ = D := Matrix.diagonal_conjTranspose _
  have hDGD : (D * (Φᵀ * Φ) * D).PosSemidef := by
    have hmul := hG.mul_mul_conjTranspose_same D
    rwa [hD] at hmul
  have hS : (σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)).PosSemidef :=
    hDGD.smul (sq_nonneg σ⁻¹)
  exact h1.add_posSemidef hS

/-- `varCovMatrix` is always positive semidefinite. -/
theorem posSemidef_varCovMatrix (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    (varCovMatrix lam σ φ m x).PosSemidef := by
  rw [varCovMatrix_def]
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  have hA : (1 + σ⁻¹ ^ 2 • (D * ((designMatrix φ m x)ᵀ * designMatrix φ m x) * D)).PosDef :=
    posDef_one_add_scaled_gram lam σ φ m x
  have hD : Dᴴ = D := Matrix.diagonal_conjTranspose _
  have hmul := hA.inv.posSemidef.mul_mul_conjTranspose_same D
  rwa [hD] at hmul

/-- `varCovMatrix` is symmetric. -/
theorem isSymm_varCovMatrix (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    (varCovMatrix lam σ φ m x).IsSymm :=
  (posSemidef_varCovMatrix lam σ φ m x).isHermitian

/-- When all first `m` eigenvalues are strictly positive, `varCovMatrix` coincides with the
standard inverse formula $(\Lambda^{-1} + \sigma^{-2} \Phi^\top \Phi)^{-1}$ from eq. `e:vpcu`. -/
theorem varCovMatrix_eq_inv_add (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (hlam : ∀ j : Fin m, 0 < lam j.1) :
    varCovMatrix lam σ φ m x =
      (Matrix.diagonal (fun j : Fin m ↦ (lam j.1)⁻¹) +
        σ⁻¹ ^ 2 • ((designMatrix φ m x)ᵀ * designMatrix φ m x))⁻¹ := by
  set D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ Real.sqrt (lam j.1)
  set Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j : Fin m ↦ (Real.sqrt (lam j.1))⁻¹
  set Φ := designMatrix φ m x
  set A := 1 + σ⁻¹ ^ 2 • (D * (Φᵀ * Φ) * D)
  have hA : A.PosDef := posDef_one_add_scaled_gram lam σ φ m x
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hD_mul : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam j)).ne'
  have hDinv_mul : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam j)).ne'
  have hDinv_sq : Dinv * Dinv = Matrix.diagonal (fun j : Fin m ↦ (lam j.1)⁻¹) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    rw [← mul_inv, Real.mul_self_sqrt (hlam j).le]
  have hfactor : Matrix.diagonal (fun j : Fin m ↦ (lam j.1)⁻¹) + σ⁻¹ ^ 2 • (Φᵀ * Φ) =
      Dinv * A * Dinv := by
    simp only [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, hDinv_sq]
    congr 2
    calc Φᵀ * Φ = 1 * (Φᵀ * Φ) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Dinv * D) * (Φᵀ * Φ) * (D * Dinv) := by rw [hDinv_mul, hD_mul]
      _ = Dinv * (D * (Φᵀ * Φ) * D) * Dinv := by simp only [Matrix.mul_assoc]
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [hfactor, varCovMatrix_def]
  calc (Dinv * A * Dinv) * (D * A⁻¹ * D)
      = Dinv * A * (Dinv * D) * A⁻¹ * D := by simp only [Matrix.mul_assoc]
    _ = Dinv * (A * A⁻¹) * D := by rw [hDinv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Dinv * D := by rw [Matrix.mul_nonsing_inv A hA_unit, Matrix.mul_one]
    _ = 1 := hDinv_mul

/-- Coefficient vector $\hat{\theta}_m(\boldsymbol{x}, \boldsymbol{y}) \in \mathbb{R}^m$ of the
variational posterior mean in the spectral basis $(\varphi_0, \dots, \varphi_{m-1})$. -/
noncomputable def varPostMeanCoeff (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) : Fin m → ℝ :=
  σ⁻¹ ^ 2 • (varCovMatrix lam σ φ m x *ᵥ ((designMatrix φ m x)ᵀ *ᵥ y))

lemma varPostMeanCoeff_def (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    varPostMeanCoeff lam σ φ m x y =
      σ⁻¹ ^ 2 • (varCovMatrix lam σ φ m x *ᵥ ((designMatrix φ m x)ᵀ *ᵥ y)) := by rfl

/-- Pointwise variational posterior mean function $\hat{f}_m^{\mathrm{v}}(t)$ (eq. `e:vpmu`). -/
noncomputable def varPostMeanFun (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (t : X) : ℝ :=
  ∑ j : Fin m, varPostMeanCoeff lam σ φ m x y j * φ j.1 t

lemma varPostMeanFun_def (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (t : X) :
    varPostMeanFun lam σ φ m x y t =
      ∑ j : Fin m, varPostMeanCoeff lam σ φ m x y j * φ j.1 t := by rfl

/-- Pointwise variational posterior covariance kernel $\hat{k}_m^{\mathrm{v}}(u, v)$
(eq. `e:vpcu`). -/
noncomputable def varPostCovKernel (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (u v : X) : ℝ :=
  (∑ j : Fin m, ∑ l : Fin m, varCovMatrix lam σ φ m x j l * φ j.1 u * φ l.1 v) +
    ∑' j : ℕ, if m ≤ j then lam j * φ j u * φ j v else 0

lemma varPostCovKernel_def (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (u v : X) :
    varPostCovKernel lam σ φ m x u v =
      (∑ j : Fin m, ∑ l : Fin m, varCovMatrix lam σ φ m x j l * φ j.1 u * φ l.1 v) +
        ∑' j : ℕ, if m ≤ j then lam j * φ j u * φ j v else 0 := by rfl

/-- Tail eigenvalues `(if m ≤ j then lam j else 0)` for `j : ℕ`. -/
def tailEigenvalues (lam : ℕ → ℝ) (m : ℕ) (j : ℕ) : ℝ :=
  if m ≤ j then lam j else 0

@[simp]
lemma tailEigenvalues_apply (lam : ℕ → ℝ) (m j : ℕ) :
    tailEigenvalues lam m j = if m ≤ j then lam j else 0 := by rfl

/-- `tailEigenvalues lam m` is bounded (`Memℓp ... ∞`) when `lam` is nonnegative and summable. -/
lemma memℓp_infty_tailEigenvalues {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (m : ℕ) :
    Memℓp (tailEigenvalues lam m) ∞ := by
  refine memℓp_infty_iff.mpr ⟨∑' j, lam j, ?_⟩
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, tailEigenvalues_apply]
  split_ifs
  · rw [abs_of_nonneg (hlam_nn j)]
    exact Summable.le_tsum hlam_sum j fun k _ ↦ hlam_nn k
  · rw [abs_zero]
    exact tsum_nonneg hlam_nn

/-- `tailEigenvalues lam m` is absolutely summable when `lam` is nonnegative and summable. -/
lemma summable_abs_tailEigenvalues {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (m : ℕ) :
    Summable fun j : ℕ ↦ |tailEigenvalues lam m j| := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hlam_sum
  rw [tailEigenvalues_apply]
  split_ifs
  · rw [abs_of_nonneg (hlam_nn j)]
  · rw [abs_zero]; exact hlam_nn j

/-- Response map `(x, ε) ↦ (x, fun i ↦ f₀ (x i) + ε i)` from eq. `e:model`. -/
def obsMap (f₀ : X → ℝ) {n : ℕ} (ω : (Fin n → X) × (Fin n → ℝ)) :
    (Fin n → X) × (Fin n → ℝ) :=
  (ω.1, fun i ↦ f₀ (ω.1 i) + ω.2 i)

@[simp]
lemma obsMap_apply (f₀ : X → ℝ) {n : ℕ} (ω : (Fin n → X) × (Fin n → ℝ)) :
    obsMap f₀ ω = (ω.1, fun i ↦ f₀ (ω.1 i) + ω.2 i) := by rfl

/-- Shrinkage weight $\nu_j = \frac{n \lambda_j}{\sigma^2 + n \lambda_j}$ (eq. `e:F`). -/
noncomputable def nuWeight (lam : ℕ → ℝ) (σ : ℝ) (n j : ℕ) : ℝ :=
  (n : ℝ) * lam j / (σ ^ 2 + (n : ℝ) * lam j)

lemma nuWeight_def (lam : ℕ → ℝ) (σ : ℝ) (n j : ℕ) :
    nuWeight lam σ n j = (n : ℝ) * lam j / (σ ^ 2 + (n : ℝ) * lam j) := by rfl

lemma nuWeight_nonneg {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (n j : ℕ) :
    0 ≤ nuWeight lam σ n j := by
  rw [nuWeight_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hlam j))
    (add_nonneg (sq_nonneg σ) (mul_nonneg (Nat.cast_nonneg n) (hlam j)))

lemma nuWeight_le_one {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (n j : ℕ) :
    nuWeight lam σ n j ≤ 1 := by
  rw [nuWeight_def]
  by_cases h : σ ^ 2 + (n : ℝ) * lam j = 0
  · rw [h, div_zero]; exact zero_le_one
  · have hpos : 0 < σ ^ 2 + (n : ℝ) * lam j :=
      lt_of_le_of_ne
        (add_nonneg (sq_nonneg σ) (mul_nonneg (Nat.cast_nonneg n) (hlam j))) (Ne.symm h)
    rw [div_le_one hpos]; linarith [sq_nonneg σ]

lemma one_sub_nuWeight {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) {σ : ℝ} (hσ : 0 < σ) (n j : ℕ) :
    1 - nuWeight lam σ n j = σ ^ 2 / (σ ^ 2 + (n : ℝ) * lam j) := by
  rw [nuWeight_def]
  have hpos : σ ^ 2 + (n : ℝ) * lam j ≠ 0 := by
    have : 0 < σ ^ 2 + (n : ℝ) * lam j :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (mul_nonneg (Nat.cast_nonneg n) (hlam j))
    exact this.ne'
  field_simp [hpos]; ring

/-- Posterior mean variance term $W_n = \frac{1}{n} \sum_{j < m} \nu_j^2$ (eq. `def:bias:var`). -/
noncomputable def varTerm (lam : ℕ → ℝ) (σ : ℝ) (n m : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (nuWeight lam σ n j) ^ 2

lemma varTerm_def (lam : ℕ → ℝ) (σ : ℝ) (n m : ℕ) :
    varTerm lam σ n m = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, (nuWeight lam σ n j) ^ 2 := by rfl

lemma varTerm_nonneg (lam : ℕ → ℝ) (σ : ℝ) (n m : ℕ) : 0 ≤ varTerm lam σ n m := by
  rw [varTerm_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Posterior spread term $V_n = \frac{1}{n} \sum_{j < m} \nu_j + \sum_{j \ge m} \lambda_j$
(eq. `def:spread`). -/
noncomputable def spreadTerm (lam : ℕ → ℝ) (σ : ℝ) (n m : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ j ∈ Finset.range m, nuWeight lam σ n j) +
    ∑' j : ℕ, tailEigenvalues lam m j

lemma spreadTerm_def (lam : ℕ → ℝ) (σ : ℝ) (n m : ℕ) :
    spreadTerm lam σ n m =
      (n : ℝ)⁻¹ * (∑ j ∈ Finset.range m, nuWeight lam σ n j) +
        ∑' j : ℕ, tailEigenvalues lam m j := by rfl

lemma spreadTerm_nonneg {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (n m : ℕ) :
    0 ≤ spreadTerm lam σ n m := by
  rw [spreadTerm_def]
  refine add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun j _ ↦ nuWeight_nonneg hlam σ n j))
    (tsum_nonneg fun j ↦ by rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam j; exact le_rfl])

/-- The posterior mean variance is always bounded by the posterior spread: $W_n \le V_n$. -/
lemma varTerm_le_spreadTerm {lam : ℕ → ℝ} (hlam : ∀ j, 0 ≤ lam j) (σ : ℝ) (n m : ℕ) :
    varTerm lam σ n m ≤ spreadTerm lam σ n m := by
  rw [varTerm_def, spreadTerm_def]
  have hsum : ∑ j ∈ Finset.range m, (nuWeight lam σ n j) ^ 2 ≤
      ∑ j ∈ Finset.range m, nuWeight lam σ n j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h0 := nuWeight_nonneg hlam σ n j
    have h1 := nuWeight_le_one hlam σ n j
    nlinarith
  have htail : 0 ≤ ∑' j : ℕ, tailEigenvalues lam m j :=
    tsum_nonneg fun j ↦ by rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam j; exact le_rfl]
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))]

/-- `spreadTerm` is strictly positive whenever `0 < n`, `0 < lam 0`, and `lam` is nonnegative and
summable. -/
lemma spreadTerm_pos {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam)
    (hlam0 : 0 < lam 0) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < spreadTerm lam σ n m := by
  rw [spreadTerm_def]
  by_cases hm : m = 0
  · subst hm
    have htail : lam 0 ≤ ∑' j : ℕ, tailEigenvalues lam 0 j := by
      have hsum_t : Summable (tailEigenvalues lam 0) :=
        (summable_abs_tailEigenvalues hlam_nn hlam_sum 0).of_abs
      have h0 : tailEigenvalues lam 0 0 = lam 0 := by simp
      rw [← h0]
      exact hsum_t.le_tsum 0 fun j _ ↦ by
        rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam_nn j; exact le_rfl]
    have h1 : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range 0, nuWeight lam σ n j := by simp
    linarith
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hnu0 : 0 < nuWeight lam σ n 0 := by
      rw [nuWeight_def]
      exact div_pos (mul_pos (Nat.cast_pos.mpr hn) hlam0)
        (add_pos (sq_pos_of_pos hσ) (mul_pos (Nat.cast_pos.mpr hn) hlam0))
    have hsum_pos : 0 < ∑ j ∈ Finset.range m, nuWeight lam σ n j :=
      lt_of_lt_of_le hnu0 (Finset.single_le_sum (f := fun j ↦ nuWeight lam σ n j)
        (fun j _ ↦ nuWeight_nonneg hlam_nn σ n j) (Finset.mem_range.mpr hm_pos))
    have htail : 0 ≤ ∑' j : ℕ, tailEigenvalues lam m j :=
      tsum_nonneg fun j ↦ by
        rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam_nn j; exact le_rfl]
    linarith [mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hsum_pos]

end AlgebraicKernelAndMatrix

section L2ObjectsAndPosterior

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Prior covariance operator $T = \sum_{j=0}^\infty \lambda_j \langle \cdot, \varphi_j\rangle
\varphi_j$ on $L^2(\mathcal{X}, \mu)$ (eq. `e:T`). -/
noncomputable def covOperator (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ProbabilityTheory.hilbertBasisDiagCLM b lam

lemma covOperator_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) :
    covOperator b lam = ProbabilityTheory.hilbertBasisDiagCLM b lam := by rfl

/-- Centered Gaussian process prior $\Pi = \mathcal{N}(0, T)$ on $L^2(\mathcal{X}, \mu)$. -/
noncomputable def priorGP [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) : Measure (Lp ℝ 2 μ) :=
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  ProbabilityTheory.hilbertGaussian 0 (covOperator b lam)

lemma priorGP_def [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) :
    have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
    priorGP b lam = ProbabilityTheory.hilbertGaussian 0 (covOperator b lam) := by rfl

/-- Variational posterior mean $\hat{f}_m^{\mathrm{v}} \in L^2(\mathcal{X}, \mu)$ (eq. `e:vpmu`). -/
noncomputable def varPostMean (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) : Lp ℝ 2 μ :=
  ∑ j : Fin m, varPostMeanCoeff lam σ φ m x y j • b j.1

lemma varPostMean_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    varPostMean b lam σ φ m x y = ∑ j : Fin m, varPostMeanCoeff lam σ φ m x y j • b j.1 := by
  rfl

/-- Inner product of `varPostMean` with a basis element `b j`. -/
theorem inner_varPostMean_basis (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (j : ℕ) :
    ⟪varPostMean b lam σ φ m x y, b j⟫_ℝ =
      if h : j < m then varPostMeanCoeff lam σ φ m x y ⟨j, h⟩ else 0 := by
  rw [varPostMean_def, sum_inner]
  have horth : ∀ k : Fin m, ⟪varPostMeanCoeff lam σ φ m x y k • b k.1, b j⟫_ℝ =
      if k.1 = j then varPostMeanCoeff lam σ φ m x y k else 0 := by
    intro k
    rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp b.orthonormal k.1 j]
    split_ifs <;> simp
  simp_rw [horth]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk; simp [Fin.ext_iff.not.mp hk]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : k.1 ≠ j := fun heq ↦ h (heq ▸ k.2)
    simp [hne]

/-- For `j ≥ m`, the variational posterior mean is orthogonal to `b j`. -/
lemma inner_varPostMean_basis_of_ge (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) {j : ℕ} (hj : m ≤ j) :
    ⟪varPostMean b lam σ φ m x y, b j⟫_ℝ = 0 := by
  rw [inner_varPostMean_basis, dite_eq_right (not_lt.mpr hj)]

/-- Squared $L^2$-norm of `varPostMean` equals the squared Euclidean norm of its coefficients. -/
theorem norm_sq_varPostMean (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    ‖varPostMean b lam σ φ m x y‖ ^ 2 = ∑ j : Fin m, (varPostMeanCoeff lam σ φ m x y j) ^ 2 := by
  have htsum := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (b.repr (varPostMean b lam σ φ m x y))
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, Real.rpow_two, b.repr.norm_map] at htsum
  rw [htsum]
  have hterm : ∀ j : ℕ, ‖b.repr (varPostMean b lam σ φ m x y) j‖ ^ (2 : ℝ) =
      if h : j < m then (varPostMeanCoeff lam σ φ m x y ⟨j, h⟩) ^ 2 else 0 := by
    intro j
    rw [b.repr_apply_apply, real_inner_comm, inner_varPostMean_basis]
    split_ifs with h
    · rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    · simp
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range m) (fun j hj ↦ dite_eq_right (by simpa using hj))]
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    if h : j < m then (varPostMeanCoeff lam σ φ m x y ⟨j, h⟩) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- Variational posterior covariance operator on $L^2(\mathcal{X}, \mu)$ corresponding to
eq. `e:vpcu`: acts as `varCovMatrix` on $\mathrm{span}\{\varphi_0, \dots, \varphi_{m-1}\}$ and
diagonally as $\lambda_j$ on $\mathrm{span}\{\varphi_j : j \ge m\}$. -/
noncomputable def varPostCovOp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (∑ j : Fin m, ∑ l : Fin m,
      varCovMatrix lam σ φ m x j l • rankOne ℝ (b j.1) (b l.1)) +
    ProbabilityTheory.hilbertBasisDiagCLM b (tailEigenvalues lam m)

lemma varPostCovOp_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (φ : ℕ → X → ℝ) {n : ℕ} (m : ℕ) (x : Fin n → X) :
    varPostCovOp b lam σ φ m x =
      (∑ j : Fin m, ∑ l : Fin m,
          varCovMatrix lam σ φ m x j l • rankOne ℝ (b j.1) (b l.1)) +
        ProbabilityTheory.hilbertBasisDiagCLM b (tailEigenvalues lam m) := by rfl

/-- Quadratic form of `varPostCovOp`. -/
theorem inner_varPostCovOp_apply (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (f g : Lp ℝ 2 μ) :
    ⟪varPostCovOp b lam σ φ m x f, g⟫_ℝ =
      (∑ j : Fin m, ∑ l : Fin m,
        varCovMatrix lam σ φ m x j l * ⟪b l.1, f⟫_ℝ * ⟪b j.1, g⟫_ℝ) +
        ∑' j : ℕ, tailEigenvalues lam m j * ⟪b j, f⟫_ℝ * ⟪b j, g⟫_ℝ := by
  rw [varPostCovOp_def, add_apply, inner_add_left]
  congr 1
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, sum_inner, inner_smul_left, RCLike.conj_to_real, rankOne_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · exact ProbabilityTheory.inner_hilbertBasisDiagCLM b
      (memℓp_infty_tailEigenvalues hlam_nn hlam_sum m) f g

/-- `varPostCovOp` is a positive operator on $L^2(\mathcal{X}, \mu)$. -/
theorem isPositive_varPostCovOp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    (varPostCovOp b lam σ φ m x).IsPositive := by
  refine ⟨?_, fun f ↦ ?_⟩
  · intro f g
    change ⟪varPostCovOp b lam σ φ m x f, g⟫_ℝ = ⟪f, varPostCovOp b lam σ φ m x g⟫_ℝ
    rw [inner_varPostCovOp_apply b hlam_nn hlam_sum,
      real_inner_comm (varPostCovOp b lam σ φ m x g) f,
      inner_varPostCovOp_apply b hlam_nn hlam_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hsym : varCovMatrix lam σ φ m x l j = varCovMatrix lam σ φ m x j l :=
        congrFun (congrFun (isSymm_varCovMatrix lam σ φ m x) j) l
      rw [hsym]; ring
    · congr 1; ext j; ring
  · change 0 ≤ ⟪varPostCovOp b lam σ φ m x f, f⟫_ℝ
    rw [inner_varPostCovOp_apply b hlam_nn hlam_sum]
    refine add_nonneg ?_ ?_
    · have hpsd := posSemidef_varCovMatrix lam σ φ m x
      let v : Fin m → ℝ := fun j ↦ ⟪b j.1, f⟫_ℝ
      have hv : 0 ≤ star v ⬝ᵥ (varCovMatrix lam σ φ m x *ᵥ v) :=
        hpsd.dotProduct_mulVec_nonneg v
      convert hv using 1
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, v]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    · refine tsum_nonneg fun j ↦ ?_
      rw [mul_assoc]
      refine mul_nonneg ?_ (mul_self_nonneg _)
      rw [tailEigenvalues_apply]
      split_ifs
      · exact hlam_nn j
      · exact le_rfl

/-- `varPostCovOp` is trace-class whenever `lam` is nonnegative and summable. -/
theorem varPostCovOp_mem_traceClass (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    varPostCovOp b lam σ φ m x ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
  rw [varPostCovOp_def]
  refine Submodule.add_mem _ ?_ ?_
  · refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass _ _)
  · exact ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass b
      (summable_abs_tailEigenvalues hlam_nn hlam_sum m)

/-- Matrix elements of `varPostCovOp` in the basis `b` (matches lines 686–689 of
`variationalUQ.tex`). -/
theorem inner_varPostCovOp_basis (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (i j : ℕ) :
    ⟪varPostCovOp b lam σ φ m x (b j), b i⟫_ℝ =
      if hi : i < m then
        if hj : j < m then varCovMatrix lam σ φ m x ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if i = j then lam j else 0 := by
  rw [inner_varPostCovOp_apply b hlam_nn hlam_sum]
  have horth : ∀ p q : ℕ, ⟪b p, b q⟫_ℝ = if p = q then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have h1 : (∑ k : Fin m, ∑ l : Fin m,
      varCovMatrix lam σ φ m x k l * ⟪b l.1, b j⟫_ℝ * ⟪b k.1, b i⟫_ℝ) =
      if hi : i < m then
        if hj : j < m then varCovMatrix lam σ φ m x ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0 := by
    simp_rw [horth]
    split_ifs with hi hj
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro l _ hl; simp [Fin.ext_iff.not.mp hl]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [Fin.ext_iff.not.mp hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : l.1 ≠ j := fun h ↦ hj (h ▸ l.2)
      simp [hne]
    · refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
      have hne : k.1 ≠ i := fun h ↦ hi (h ▸ k.2)
      simp [hne]
  have h2 : (∑' k : ℕ, tailEigenvalues lam m k * ⟪b k, b j⟫_ℝ * ⟪b k, b i⟫_ℝ) =
      if m ≤ i then if i = j then lam j else 0 else 0 := by
    simp_rw [horth]
    rw [tsum_eq_single i]
    · simp only [↓reduceIte, mul_one, tailEigenvalues_apply]
      split_ifs with hmi hij <;> simp_all
    · intro k hk; simp [hk]
  rw [h1, h2]
  by_cases hi : i < m
  · have hnot : ¬ m ≤ i := not_le.mpr hi
    simp [hi, hnot]
  · have hle : m ≤ i := not_lt.mp hi
    simp [hi, hle]

/-- Exact operator trace of `varPostCovOp` (eq. `e:normSq`):
$\mathrm{tr}(\hat{C}_m) = \mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j$. -/
theorem operatorTrace_varPostCovOp (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ}
    (hlam_nn : ∀ j, 0 ≤ lam j) (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) :
    (varPostCovOp b lam σ φ m x).operatorTrace =
      (varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have htc := varPostCovOp_mem_traceClass b hlam_nn hlam_sum σ φ m x
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
  have hterm : ∀ i : ℕ, ⟪b i, varPostCovOp b lam σ φ m x (b i)⟫_ℝ =
      (if h : i < m then varCovMatrix lam σ φ m x ⟨i, h⟩ ⟨i, h⟩ else 0) +
        tailEigenvalues lam m i := by
    intro i
    rw [real_inner_comm, inner_varPostCovOp_basis b hlam_nn hlam_sum, tailEigenvalues_apply]
    by_cases h : i < m
    · have hnot : ¬ m ≤ i := not_le.mpr h
      simp [h, hnot]
    · have hle : m ≤ i := not_lt.mp h
      simp [h, hle]
  simp_rw [hterm]
  have hsum1 : Summable fun i : ℕ ↦
      if h : i < m then varCovMatrix lam σ φ m x ⟨i, h⟩ ⟨i, h⟩ else 0 :=
    summable_of_ne_finset_zero (s := Finset.range m) fun i hi ↦ dite_eq_right (by simpa using hi)
  have hsum2 : Summable (tailEigenvalues lam m) :=
    (summable_abs_tailEigenvalues hlam_nn hlam_sum m).of_abs
  rw [Summable.tsum_add hsum1 hsum2]
  congr 1
  rw [tsum_eq_sum (s := Finset.range m) fun i hi ↦ dite_eq_right (by simpa using hi)]
  rw [Matrix.trace,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      if h : i < m then varCovMatrix lam σ φ m x ⟨i, h⟩ ⟨i, h⟩ else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag_apply]

/-- The population spectral features variational posterior $\Psi(\cdot \mid \boldsymbol{x},
\boldsymbol{y})$ on $L^2(\mathcal{X}, \mu)$. -/
noncomputable def varPostMeasure [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) : Measure (Lp ℝ 2 μ) :=
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  ProbabilityTheory.hilbertGaussian (varPostMean b lam σ φ m x y) (varPostCovOp b lam σ φ m x)

lemma varPostMeasure_def [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
    varPostMeasure b lam σ φ m x y =
      ProbabilityTheory.hilbertGaussian (varPostMean b lam σ φ m x y)
        (varPostCovOp b lam σ φ m x) := by rfl

/-- `varPostMeasure` is a Gaussian Borel probability measure on $L^2(\mathcal{X}, \mu)$. -/
instance instIsGaussianVarPostMeasure [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    IsGaussian (varPostMeasure b lam σ φ m x y) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  rw [varPostMeasure_def]
  infer_instance

/-- Posterior mean squared spread $\int \|f - \hat{f}_m^{\mathrm{v}}\|^2\, d\Psi(f \mid
\boldsymbol{x}, \boldsymbol{y}) = \mathrm{tr}(C_m) + \sum_{j \ge m} \lambda_j$ (eq. `e:normSq`). -/
theorem integral_norm_sq_sub_varPostMean [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    ∫ f, ‖f - varPostMean b lam σ φ m x y‖ ^ 2 ∂(varPostMeasure b lam σ φ m x y) =
      (varCovMatrix lam σ φ m x).trace + ∑' j : ℕ, tailEigenvalues lam m j := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  have hmem : MemLp id 2 (varPostMeasure b lam σ φ m x y) :=
    IsGaussian.memLp_id (varPostMeasure b lam σ φ m x y) 2 (by simp)
  have hmean : (varPostMeasure b lam σ φ m x y)[id] = varPostMean b lam σ φ m x y := by
    rw [varPostMeasure_def]; exact ProbabilityTheory.integral_id_hilbertGaussian _ _
  have hcov : ProbabilityTheory.centeredCovarianceOperator (varPostMeasure b lam σ φ m x y) =
      varPostCovOp b lam σ φ m x := by
    rw [varPostMeasure_def]
    exact ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian _
      (isPositive_varPostCovOp b hlam_nn hlam_sum σ φ m x)
      (varPostCovOp_mem_traceClass b hlam_nn hlam_sum σ φ m x)
  rw [← hmean, ← ProbabilityTheory.operatorTrace_centeredCovarianceOperator hmem, hcov,
    operatorTrace_varPostCovOp b hlam_nn hlam_sum]

/-- Fixed tail Gaussian measure on $L^2(\mathcal{X}, \mu)$ with covariance
$\mathrm{diag}(\lambda_j \mathbf{1}_{j \ge m})$. -/
noncomputable def tailGaussianMeasure [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (m : ℕ) : Measure (Lp ℝ 2 μ) :=
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  ProbabilityTheory.hilbertGaussian 0
    (ProbabilityTheory.hilbertBasisDiagCLM b (tailEigenvalues lam m))

lemma tailGaussianMeasure_def [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (m : ℕ) :
    have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
    tailGaussianMeasure b lam m =
      ProbabilityTheory.hilbertGaussian 0
        (ProbabilityTheory.hilbertBasisDiagCLM b (tailEigenvalues lam m)) := by rfl

/-- Linear embedding of `EuclideanSpace ℝ (Fin m)` into `Lp ℝ 2 μ` along `b 0, ..., b (m-1)`. -/
noncomputable def headEmbedCLM (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] Lp ℝ 2 μ :=
  ∑ j : Fin m, (EuclideanSpace.proj j).smulRight (b j.1)

@[simp]
lemma headEmbedCLM_apply (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (m : ℕ)
    (v : EuclideanSpace ℝ (Fin m)) :
    headEmbedCLM b m v = ∑ j : Fin m, v j • b j.1 := by
  simp [headEmbedCLM]

/-- Constructive pushforward representation of `varPostMeasure`: it equals the law of
`varPostMean x y + headEmbedCLM b m ((CFC.sqrt C_m).toEuclideanLin z) + w` under the fixed
product measure `(stdGaussian (EuclideanSpace ℝ (Fin m))).prod (tailGaussianMeasure b lam m)`. -/
theorem varPostMeasure_eq_map_stdGaussian_prod_tail
    [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {lam : ℕ → ℝ} (hlam_nn : ∀ j, 0 ≤ lam j)
    (hlam_sum : Summable lam) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) :
    varPostMeasure b lam σ φ m x y =
      ((stdGaussian (EuclideanSpace ℝ (Fin m))).prod (tailGaussianMeasure b lam m)).map
        (fun p : EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ ↦
          varPostMean b lam σ φ m x y +
            headEmbedCLM b m ((CFC.sqrt (varCovMatrix lam σ φ m x)).toEuclideanLin p.1) + p.2) := by
  have : SecondCountableTopology (Lp ℝ 2 μ) := secondCountableTopology_of_hilbertBasis b
  set C := varCovMatrix lam σ φ m x
  set S := CFC.sqrt C
  set L : EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    ((headEmbedCLM b m).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (Lp ℝ 2 μ)) +
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (Lp ℝ 2 μ)
  set μ₀ := (stdGaussian (EuclideanSpace ℝ (Fin m))).prod (tailGaussianMeasure b lam m)
  have hL_eq : (fun p : EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ ↦
      varPostMean b lam σ φ m x y +
        headEmbedCLM b m (S.toEuclideanLin p.1) + p.2) =
      fun p ↦ varPostMean b lam σ φ m x y + L p := by
    ext p; simp [L, add_assoc]
  rw [hL_eq]
  have hgauss_tail : IsGaussian (tailGaussianMeasure b lam m) := by
    rw [tailGaussianMeasure]; infer_instance
  have hmeas_aff : Measurable (fun p : EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ ↦
      varPostMean b lam σ φ m x y + L p) := by fun_prop
  have hmap_prob : IsProbabilityMeasure (μ₀.map (fun p ↦ varPostMean b lam σ φ m x y + L p)) :=
    ⟨by rw [Measure.map_apply hmeas_aff .univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [varPostMeasure_def, ProbabilityTheory.charFun_hilbertGaussian _
    (isPositive_varPostCovOp b hlam_nn hlam_sum σ φ m x)
    (varPostCovOp_mem_traceClass b hlam_nn hlam_sum σ φ m x)]
  rw [MeasureTheory.charFun_apply, integral_map hmeas_aff.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hsplit : ∀ p : EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ,
      Complex.exp ((⟪varPostMean b lam σ φ m x y + L p, t⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp ((⟪t, varPostMean b lam σ φ m x y⟫_ℝ : ℂ) * Complex.I) *
        (Complex.exp ((⟪headEmbedCLM b m (S.toEuclideanLin p.1), t⟫_ℝ : ℂ) * Complex.I) *
          Complex.exp ((⟪p.2, t⟫_ℝ : ℂ) * Complex.I)) := by
    intro p
    rw [real_inner_comm t (varPostMean b lam σ φ m x y + L p), inner_add_right]
    dsimp only [L]
    rw [add_apply]
    change Complex.exp (((⟪t, varPostMean b lam σ φ m x y⟫_ℝ +
        ⟪t, headEmbedCLM b m (S.toEuclideanLin p.1) + p.2⟫_ℝ : ℝ) : ℂ) * Complex.I) = _
    rw [inner_add_right, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul,
      Complex.exp_add, Complex.exp_add, real_inner_comm (headEmbedCLM b m (S.toEuclideanLin p.1)) t,
      real_inner_comm p.2 t]
  simp_rw [hsplit]
  rw [integral_const_mul]
  dsimp only [μ₀]
  rw [integral_prod_mul
    (f := fun z ↦ Complex.exp ((⟪headEmbedCLM b m (S.toEuclideanLin z), t⟫_ℝ : ℂ) * Complex.I))
    (g := fun w ↦ Complex.exp ((⟪w, t⟫_ℝ : ℂ) * Complex.I))]
  have htail_char :
      ∫ w, Complex.exp ((⟪w, t⟫_ℝ : ℂ) * Complex.I) ∂(tailGaussianMeasure b lam m) =
        Complex.exp (-(⟪ProbabilityTheory.hilbertBasisDiagCLM b (tailEigenvalues lam m) t, t⟫_ℝ
          : ℂ) / 2) := by
    have h1 := ProbabilityTheory.charFun_hilbertGaussian (m := (0 : Lp ℝ 2 μ))
      (ProbabilityTheory.isPositive_hilbertBasisDiagCLM b (fun j ↦ by
        rw [tailEigenvalues_apply]; split_ifs <;> [exact hlam_nn j; exact le_rfl]))
      (ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass b
        (summable_abs_tailEigenvalues hlam_nn hlam_sum m)) t
    simpa [tailGaussianMeasure, MeasureTheory.charFun_apply, neg_div] using h1
  have hhead_char :
      ∫ z, Complex.exp ((⟪headEmbedCLM b m (S.toEuclideanLin z), t⟫_ℝ : ℂ) * Complex.I)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin m))) =
        Complex.exp (-((∑ j : Fin m, ∑ l : Fin m,
          C j l * ⟪b l.1, t⟫_ℝ * ⟪b j.1, t⟫_ℝ : ℝ) : ℂ) / 2) := by
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ ⟪b j.1, t⟫_ℝ
    let w : EuclideanSpace ℝ (Fin m) := S.toEuclideanLin u
    have hC_nn : 0 ≤ C := Matrix.nonneg_iff_posSemidef.mpr (posSemidef_varCovMatrix lam σ φ m x)
    have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
    have hS_symm : Sᵀ = S := hS_psd.isHermitian
    have hS_sq : S * S = C := CFC.sqrt_mul_sqrt_self C hC_nn
    have htoEuc : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) (j : Fin m),
        (M.toEuclideanLin v).ofLp j = (M *ᵥ v.ofLp) j := fun _ _ _ ↦ rfl
    have hsym_inner : ∀ a c : EuclideanSpace ℝ (Fin m),
        ⟪a, S.toEuclideanLin c⟫_ℝ = ⟪S.toEuclideanLin a, c⟫_ℝ := by
      intro a c
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, star_trivial, htoEuc, Matrix.mulVec, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hlj : S l j = S j l := congrFun (congrFun hS_symm j) l
      rw [hlj]; ring
    have hinner_eq : ∀ z : EuclideanSpace ℝ (Fin m),
        ⟪headEmbedCLM b m (S.toEuclideanLin z), t⟫_ℝ = ⟪z, w⟫_ℝ := by
      intro z
      rw [real_inner_comm, headEmbedCLM_apply, inner_sum]
      have h1 : ∑ j : Fin m, ⟪t, (S.toEuclideanLin z j) • b j.1⟫_ℝ =
          ⟪u, S.toEuclideanLin z⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right, real_inner_comm (b j.1) t]
        simp [u]
      rw [h1, hsym_inner u z, real_inner_comm w z]
    simp_rw [hinner_eq]
    have hcf := charFun_stdGaussian (E := EuclideanSpace ℝ (Fin m)) w
    rw [MeasureTheory.charFun_apply] at hcf
    rw [hcf]
    have hnorm : ‖w‖ ^ 2 = ∑ j : Fin m, ∑ l : Fin m, C j l * ⟪b l.1, t⟫_ℝ * ⟪b j.1, t⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 : ⟪S.toEuclideanLin u, S.toEuclideanLin u⟫_ℝ =
          ⟪u, (S * S).toEuclideanLin u⟫_ℝ := by
        rw [← hsym_inner u (S.toEuclideanLin u)]
        congr 1
        ext j
        change (S *ᵥ (S *ᵥ u.ofLp)) j = ((S * S) *ᵥ u.ofLp) j
        rw [Matrix.mulVec_mulVec]
      change ⟪S.toEuclideanLin u, S.toEuclideanLin u⟫_ℝ = _
      rw [h1, hS_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, star_trivial, htoEuc, Matrix.mulVec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        simp [u]
    congr 2; congr 1; exact_mod_cast hnorm
  rw [htail_char, hhead_char, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hcov_apply := inner_varPostCovOp_apply b hlam_nn hlam_sum σ φ m x t t
  have hdiag_apply := ProbabilityTheory.inner_hilbertBasisDiagCLM b
    (memℓp_infty_tailEigenvalues hlam_nn hlam_sum m) t t
  rw [hcov_apply, hdiag_apply]
  push_cast; ring

end L2ObjectsAndPosterior

section DataGeneratingModel

variable {X : Type*} [MeasurableSpace X]

/-- Product design measure $\mu^{\otimes n}$ on $\mathcal{X}^n$. -/
noncomputable def designMeasure (μ : Measure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi fun _ : Fin n ↦ μ

lemma designMeasure_def (μ : Measure X) (n : ℕ) :
    designMeasure μ n = Measure.pi fun _ : Fin n ↦ μ := by rfl

/-- Noise measure $\mathcal{N}(0, \sigma^2)^{\otimes n}$ on $\mathbb{R}^n$. -/
noncomputable def noiseMeasure (σ : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

lemma noiseMeasure_def (σ : ℝ) (n : ℕ) :
    noiseMeasure σ n =
      Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by rfl

/-- Joint measure of `(x, ε)` on $\mathcal{X}^n \times \mathbb{R}^n$. -/
noncomputable def dataMeasure (μ : Measure X) (σ : ℝ) (n : ℕ) :
    Measure ((Fin n → X) × (Fin n → ℝ)) :=
  (designMeasure μ n).prod (noiseMeasure σ n)

lemma dataMeasure_def (μ : Measure X) (σ : ℝ) (n : ℕ) :
    dataMeasure μ σ n = (designMeasure μ n).prod (noiseMeasure σ n) := by rfl

instance instIsProbabilityMeasureDesignMeasure (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (designMeasure μ n) := by
  rw [designMeasure]; infer_instance

instance instIsProbabilityMeasureNoiseMeasure (σ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (noiseMeasure σ n) := by
  rw [noiseMeasure]
  have : ∀ _ : Fin n, IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  infer_instance

instance instIsProbabilityMeasureDataMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (σ : ℝ) (n : ℕ) : IsProbabilityMeasure (dataMeasure μ σ n) := by
  rw [dataMeasure]; infer_instance

/-- `obsMap f₀` is measurable whenever `f₀` is measurable. -/
lemma measurable_obsMap {f₀ : X → ℝ} (hf₀ : Measurable f₀) (n : ℕ) :
    Measurable (obsMap f₀ (n := n)) := by
  refine Measurable.prodMk measurable_fst ?_
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact (hf₀.comp ((measurable_pi_apply i).comp measurable_fst)).add
    ((measurable_pi_apply i).comp measurable_snd)

/-- Frequentist data-generating measure $\mathrm{P}_0$ on $\mathcal{X}^n \times \mathbb{R}^n$
under which $x_i \stackrel{\mathrm{iid}}{\sim} \mu$ and
$y_i = f_0(x_i) + \varepsilon_i$ with $\varepsilon_i \stackrel{\mathrm{iid}}{\sim}
\mathcal{N}(0, \sigma^2)$ independent of $\boldsymbol{x}$ (eq. `e:model`). -/
noncomputable def obsMeasure (μ : Measure X) (σ : ℝ) (f₀ : X → ℝ) (n : ℕ) :
    Measure ((Fin n → X) × (Fin n → ℝ)) :=
  (dataMeasure μ σ n).map (obsMap f₀)

lemma obsMeasure_def (μ : Measure X) (σ : ℝ) (f₀ : X → ℝ) (n : ℕ) :
    obsMeasure μ σ f₀ n = (dataMeasure μ σ n).map (obsMap f₀) := by rfl

/-- `obsMeasure` is a probability measure when `μ` is a probability measure and `f₀` is
measurable. -/
lemma isProbabilityMeasure_obsMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (σ : ℝ) {f₀ : X → ℝ} (hf₀ : Measurable f₀) (n : ℕ) :
    IsProbabilityMeasure (obsMeasure μ σ f₀ n) :=
  ⟨by rw [obsMeasure_def, Measure.map_apply (measurable_obsMap hf₀ n) .univ,
    Set.preimage_univ, measure_univ]⟩

end DataGeneratingModel

section RatesAndCredibleBalls

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Squared bias term $B_n = \sum_{j < m} (1 - \nu_j)^2 \langle f_0, \varphi_j\rangle^2 +
\sum_{j \ge m} \langle f_0, \varphi_j\rangle^2$ (eq. `def:bias:var`). -/
noncomputable def biasTerm (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) : ℝ :=
  (∑ j ∈ Finset.range m, (1 - nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2) +
    ∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0

lemma biasTerm_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    biasTerm b lam σ n m f₀ =
      (∑ j ∈ Finset.range m, (1 - nuWeight lam σ n j) ^ 2 * ⟪f₀, b j⟫_ℝ ^ 2) +
        ∑' j : ℕ, if m ≤ j then ⟪f₀, b j⟫_ℝ ^ 2 else 0 := by rfl

lemma biasTerm_nonneg (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) : 0 ≤ biasTerm b lam σ n m f₀ := by
  rw [biasTerm_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (tsum_nonneg fun _ ↦ by split_ifs <;> positivity)

/-- Squared contraction rate $\epsilon_n^2 = B_n + V_n + W_n$ (Theorem `t:contraction`). -/
noncomputable def contractionRateSq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) : ℝ :=
  biasTerm b lam σ n m f₀ + spreadTerm lam σ n m + varTerm lam σ n m

lemma contractionRateSq_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    contractionRateSq b lam σ n m f₀ =
      biasTerm b lam σ n m f₀ + spreadTerm lam σ n m + varTerm lam σ n m := by rfl

/-- Coverage ratio $R_n = (B_n + W_n) / V_n$ (eq. `e:Rn`, Theorem `t:coverage`). -/
noncomputable def coverageRatio (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) : ℝ :=
  (biasTerm b lam σ n m f₀ + varTerm lam σ n m) / spreadTerm lam σ n m

lemma coverageRatio_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ)
    (n m : ℕ) (f₀ : Lp ℝ 2 μ) :
    coverageRatio b lam σ n m f₀ =
      (biasTerm b lam σ n m f₀ + varTerm lam σ n m) / spreadTerm lam σ n m := by rfl

/-- Squared $\beta$-Sobolev norm $\|f\|_\beta^2 = \sum_{j=0}^\infty (j + 1)^{2\beta/d}
\langle f, \varphi_j\rangle^2$ (eq. `def:Sob`). -/
noncomputable def sobolevNormSq (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (d : ℕ) (β : ℝ)
    (f : Lp ℝ 2 μ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f, b j⟫_ℝ ^ 2

lemma sobolevNormSq_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (d : ℕ) (β : ℝ) (f : Lp ℝ 2 μ) :
    sobolevNormSq b d β f =
      ∑' j : ℕ, ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f, b j⟫_ℝ ^ 2 := by rfl

/-- Membership in the $\beta$-Sobolev space $\mathcal{S}^\beta$ (eq. `def:Sob`). -/
def InSobolevSpace (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (d : ℕ) (β : ℝ) (f : Lp ℝ 2 μ) : Prop :=
  Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f, b j⟫_ℝ ^ 2

lemma inSobolevSpace_def (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (d : ℕ) (β : ℝ) (f : Lp ℝ 2 μ) :
    InSobolevSpace b d β f ↔
      Summable fun j : ℕ ↦ ((j + 1 : ℝ) ^ (2 * β / (d : ℝ))) * ⟪f, b j⟫_ℝ ^ 2 := by rfl

/-- Radius $\rho_n$ of the $(1 - \gamma)$-credible ball $C_\gamma$ of the variational posterior
(eq. `def:credible`), defined as the $(1 - \gamma)$-quantile of $\|f - \hat{f}_m^{\mathrm{v}}\|$
under $\Psi(\cdot \mid \boldsymbol{x}, \boldsymbol{y})$. -/
noncomputable def credibleRadius [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (γ : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧
    1 - γ ≤ (varPostMeasure b lam σ φ m x y).real
      (Metric.closedBall (varPostMean b lam σ φ m x y) r)}

lemma credibleRadius_def [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (γ : ℝ) :
    credibleRadius b lam σ φ m x y γ =
      sInf {r : ℝ | 0 ≤ r ∧
        1 - γ ≤ (varPostMeasure b lam σ φ m x y).real
          (Metric.closedBall (varPostMean b lam σ φ m x y) r)} := by rfl

/-- Variational $(1 - \gamma)$-credible ball $C_\gamma = \{f : \|f - \hat{f}_m^{\mathrm{v}}\|
\le \rho_n\}$ (eq. `def:credible`). -/
noncomputable def credibleBall [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (γ : ℝ) : Set (Lp ℝ 2 μ) :=
  Metric.closedBall (varPostMean b lam σ φ m x y) (credibleRadius b lam σ φ m x y γ)

lemma credibleBall_def [MeasurableSpace (Lp ℝ 2 μ)] [BorelSpace (Lp ℝ 2 μ)]
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (lam : ℕ → ℝ) (σ : ℝ) (φ : ℕ → X → ℝ)
    {n : ℕ} (m : ℕ) (x : Fin n → X) (y : Fin n → ℝ) (γ : ℝ) :
    credibleBall b lam σ φ m x y γ =
      Metric.closedBall (varPostMean b lam σ φ m x y) (credibleRadius b lam σ φ m x y γ) := by rfl

end RatesAndCredibleBalls

end Papers.arxiv_2212_11031
