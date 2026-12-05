module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Calibration

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Gaussian Process Surrogate and Maximum Information Gain

This module formalizes the Gaussian process (GP) surrogate predictive mean and variance and the
maximum information gain machinery of Husain, Nguyen, and van den Hengel (*Distributionally Robust
Bayesian Optimization with $\varphi$-divergences*, `arXiv:2203.02128v1`):

1. **GP surrogate predictive mean and variance**: `kernelMatrix`, `kernelVec`, `gpMeanNoiseless`,
   `gpVarNoiseless`, `gpNoiseMatrix`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`, bridges
   to `ProbabilityTheory.simpleKrigingPredMean`, `ProbabilityTheory.simpleKrigingPredCov`,
   `ProbabilityTheory.simpleKrigingMean`, and `ProbabilityTheory.simpleKrigingVar` (including
   product input-context domains $Z = X \times C$), positive definiteness of `gpNoiseMatrix`, ridge
   variance decomposition, and $0 \le \sigma_t^2(z) \le k(z, z) \le 1$.
2. **Maximum information gain and sequential variance sums**: `infoGainMatrix`, `datasetInfoGain`,
   `maxInfoGain`, `prefixDataset`, Schur-complement determinant recursion, `BddAbove` and
   monotonicity of `maxInfoGain`, concavity inequality $s \le \log(1 + c s) / \log(1 + c)$,
   sequential variance bounds along queried trajectories, weighted Cauchy–Schwarz bounds, and an
   explicit `Bool` counterexample at an unqueried point.

## Main declarations

* `Papers.arxiv_2203_02128.kernelMatrix`, `Papers.arxiv_2203_02128.kernelVec`,
  `Papers.arxiv_2203_02128.gpMeanNoiseless`, `Papers.arxiv_2203_02128.gpVarNoiseless`,
  `Papers.arxiv_2203_02128.gpNoiseMatrix`, `Papers.arxiv_2203_02128.gpPosteriorMean`,
  `Papers.arxiv_2203_02128.gpPosteriorVar`, `Papers.arxiv_2203_02128.gpPosteriorStd`.
* `Papers.arxiv_2203_02128.infoGainMatrix`, `Papers.arxiv_2203_02128.datasetInfoGain`,
  `Papers.arxiv_2203_02128.maxInfoGain`, `Papers.arxiv_2203_02128.prefixDataset`,
  `Papers.arxiv_2203_02128.sum_gpPosteriorVar_le_datasetInfoGain`,
  `Papers.arxiv_2203_02128.sum_gpPosteriorVar_le_maxInfoGain`,
  `Papers.arxiv_2203_02128.sum_two_mul_sqrt_beta_mul_le`,
  `Papers.arxiv_2203_02128.counterexample_lemma12_unqueried_point_bool`.

## Source correspondence

* `content/preliminaries.tex:37-68`, `content/appendix_August.tex:3-65, 174-179, 206`
  (Eqs. `eq:gp_mean`, `eq:gp_var`, `eq:gp_mean_xc`, `eq:gp_var_xc`): Section 1.
* `content/theory.tex:174`, `content/appendix_August.tex:207-226` (adapted Lemma 7 of Nguyen et
  al. / compiled Lemma 12 and Eqs. 13–14): Section 2.

## Formalization Notes

* `content/appendix_August.tex:213-216` (`arXiv:2203.02128v1`): the variance-sum inequality is
  stated with $\forall \bx, c \in \mathcal{X} \times \mathcal{C}$, which fails at unqueried points
  (it holds along the queried trajectory); see `counterexample_lemma12_unqueried_point_bool`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2203_02128

/-! ### 1. GP Surrogate Predictive Mean and Variance -/

section GPSurrogate

variable {Z : Type*}

/-- Empirical kernel Gram matrix `(k (D i) (D j))_{i, j}` on `D : Fin t → Z`. -/
def kernelMatrix (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) : Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j ↦ k (D i) (D j)

theorem kernelMatrix_def (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) :
    kernelMatrix k D = Matrix.of fun i j ↦ k (D i) (D j) := by rfl

@[simp, grind =]
theorem kernelMatrix_apply (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (i j : Fin t) :
    kernelMatrix k D i j = k (D i) (D j) := by rfl

/-- Cross-covariance vector `(k z (D i))_i` between `z` and `D`. -/
def kernelVec (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) : Fin t → ℝ := fun i ↦ k z (D i)

theorem kernelVec_def (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    kernelVec k D z = fun i ↦ k z (D i) := by rfl

@[simp, grind =]
theorem kernelVec_apply (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) (i : Fin t) :
    kernelVec k D z i = k z (D i) := by rfl

/-- Noiseless GP posterior predictive mean `k(z, D)ᵀ K(D, D)⁻¹ y`. -/
noncomputable def gpMeanNoiseless (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (y : Fin t → ℝ)
    (z : Z) : ℝ := dotProduct (kernelVec k D z) ((kernelMatrix k D)⁻¹ *ᵥ y)

theorem gpMeanNoiseless_def (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (y : Fin t → ℝ) (z : Z) :
    gpMeanNoiseless k D y z = dotProduct (kernelVec k D z) ((kernelMatrix k D)⁻¹ *ᵥ y) := by rfl

/-- Noiseless GP posterior predictive variance `k(z, z) - k(z, D)ᵀ K(D, D)⁻¹ k(z, D)`. -/
noncomputable def gpVarNoiseless (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) : ℝ :=
  k z z - dotProduct (kernelVec k D z) ((kernelMatrix k D)⁻¹ *ᵥ kernelVec k D z)

theorem gpVarNoiseless_def (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    gpVarNoiseless k D z =
      k z z - dotProduct (kernelVec k D z) ((kernelMatrix k D)⁻¹ *ᵥ kernelVec k D z) := by rfl

/-- Noise-regularized GP Gram matrix `K(D, D) + σ_f² I_t`. -/
noncomputable def gpNoiseMatrix (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) :
    Matrix (Fin t) (Fin t) ℝ :=
  kernelMatrix k D + (σ_f ^ 2) • (1 : Matrix (Fin t) (Fin t) ℝ)

theorem gpNoiseMatrix_def (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) :
    gpNoiseMatrix k σ_f D = kernelMatrix k D + (σ_f ^ 2) • (1 : Matrix (Fin t) (Fin t) ℝ) := by rfl

@[simp, grind =]
theorem gpNoiseMatrix_apply (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (i j : Fin t) :
    gpNoiseMatrix k σ_f D i j = k (D i) (D j) + σ_f ^ 2 * (1 : Matrix (Fin t) (Fin t) ℝ) i j := by
  rfl

/-- Identification of `gpNoiseMatrix` with `ProbabilityTheory.nuggetMatrix`. -/
theorem gpNoiseMatrix_eq_nuggetMatrix (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) :
    gpNoiseMatrix k σ_f D = nuggetMatrix (kernelMatrix k D) (σ_f ^ 2) := by rfl

/-- Noisy GP posterior predictive mean `k(z, D)ᵀ (K(D, D) + σ_f² I_t)⁻¹ y`. -/
noncomputable def gpPosteriorMean (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z)
    (y : Fin t → ℝ) (z : Z) : ℝ :=
  dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ y)

theorem gpPosteriorMean_def (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (y : Fin t → ℝ)
    (z : Z) :
    gpPosteriorMean k σ_f D y z =
      dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ y) := by rfl

/-- Additivity of `gpPosteriorMean` in the observation vector `y`. -/
theorem gpPosteriorMean_add_obs (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z)
    (y₁ y₂ : Fin t → ℝ) (z : Z) :
    gpPosteriorMean k σ_f D (y₁ + y₂) z =
      gpPosteriorMean k σ_f D y₁ z + gpPosteriorMean k σ_f D y₂ z := by
  simp [gpPosteriorMean_def, Matrix.mulVec_add, dotProduct_add]

@[simp, grind =]
theorem gpPosteriorMean_zero (k : Z → Z → ℝ) (σ_f : ℝ) (D : Fin 0 → Z) (y : Fin 0 → ℝ) (z : Z) :
    gpPosteriorMean k σ_f D y z = 0 := by simp [gpPosteriorMean_def]

/-- Noisy GP posterior predictive variance
`k(z, z) - k(z, D)ᵀ (K(D, D) + σ_f² I_t)⁻¹ k(z, D)`. -/
noncomputable def gpPosteriorVar (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    ℝ := k z z - dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z)

theorem gpPosteriorVar_def (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    gpPosteriorVar k σ_f D z =
      k z z - dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z) := by rfl

@[simp, grind =]
theorem gpPosteriorVar_zero (k : Z → Z → ℝ) (σ_f : ℝ) (D : Fin 0 → Z) (z : Z) :
    gpPosteriorVar k σ_f D z = k z z := by simp [gpPosteriorVar_def]

/-- Noisy GP posterior predictive standard deviation `√(gpPosteriorVar k σ_f D z)`. -/
noncomputable def gpPosteriorStd (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    ℝ := Real.sqrt (gpPosteriorVar k σ_f D z)

theorem gpPosteriorStd_def (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    gpPosteriorStd k σ_f D z = Real.sqrt (gpPosteriorVar k σ_f D z) := by rfl

/-- Nonnegativity of `gpPosteriorStd`. -/
theorem gpPosteriorStd_nonneg (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    0 ≤ gpPosteriorStd k σ_f D z := Real.sqrt_nonneg _

private lemma simpleKrigingPredCov_singleton_eq {t : ℕ} (a : ℝ) (v : Fin t → ℝ)
    (A : Matrix (Fin t) (Fin t) ℝ) :
    a - dotProduct v (A⁻¹ *ᵥ v) =
      simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.replicateRow (Fin 1) v)
        A 0 0 := by
  rw [simpleKrigingPredCov_apply]; congr 1
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bridge from `gpMeanNoiseless` to `simpleKrigingPredMean` at zero prior mean and `Fin 1`. -/
theorem gpMeanNoiseless_eq_simpleKrigingPredMean (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z)
    (y : Fin t → ℝ) (z : Z) :
    gpMeanNoiseless k D y z =
      simpleKrigingPredMean (kernelMatrix k D) (Matrix.replicateRow (Fin 1) (kernelVec k D z)) y 0
        0 0 := by
  rw [gpMeanNoiseless_def, simpleKrigingPredMean_apply]; simp [Matrix.mulVec, dotProduct]

/-- Bridge from `gpVarNoiseless` to `simpleKrigingPredCov` at `Fin 1`. -/
theorem gpVarNoiseless_eq_simpleKrigingPredCov (k : Z → Z → ℝ) {t : ℕ} (D : Fin t → Z) (z : Z) :
    gpVarNoiseless k D z =
      simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ k z z)
        (Matrix.replicateRow (Fin 1) (kernelVec k D z)) (kernelMatrix k D) 0 0 :=
  simpleKrigingPredCov_singleton_eq (k z z) (kernelVec k D z) (kernelMatrix k D)

/-- Bridge from `gpPosteriorMean` to `simpleKrigingPredMean` at zero prior mean and `Fin 1`. -/
theorem gpPosteriorMean_eq_simpleKrigingPredMean (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z)
    (y : Fin t → ℝ) (z : Z) :
    gpPosteriorMean k σ_f D y z =
      simpleKrigingPredMean (gpNoiseMatrix k σ_f D)
        (Matrix.replicateRow (Fin 1) (kernelVec k D z)) y 0 0 0 := by
  rw [gpPosteriorMean_def, simpleKrigingPredMean_apply]; simp [Matrix.mulVec, dotProduct]

/-- Bridge from `gpPosteriorVar` to `simpleKrigingPredCov` at `Fin 1`. -/
theorem gpPosteriorVar_eq_simpleKrigingPredCov (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z)
    (z : Z) :
    gpPosteriorVar k σ_f D z =
      simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ k z z)
        (Matrix.replicateRow (Fin 1) (kernelVec k D z)) (gpNoiseMatrix k σ_f D) 0 0 :=
  simpleKrigingPredCov_singleton_eq (k z z) (kernelVec k D z) (gpNoiseMatrix k σ_f D)

/-- Contextual product-domain (`Z = X × C`) bridge from `gpMeanNoiseless` to
`simpleKrigingPredMean`. -/
theorem gpMeanNoiseless_prod_eq_simpleKrigingPredMean {X C : Type*} (k : X × C → X × C → ℝ)
    {t : ℕ} (D : Fin t → X × C) (y : Fin t → ℝ) (x : X) (c : C) :
    gpMeanNoiseless k D y (x, c) =
      simpleKrigingPredMean (kernelMatrix k D)
        (Matrix.replicateRow (Fin 1) (kernelVec k D (x, c))) y 0 0 0 :=
  gpMeanNoiseless_eq_simpleKrigingPredMean k D y (x, c)

/-- Contextual product-domain (`Z = X × C`) bridge from `gpVarNoiseless` to
`simpleKrigingPredCov`. -/
theorem gpVarNoiseless_prod_eq_simpleKrigingPredCov {X C : Type*} (k : X × C → X × C → ℝ)
    {t : ℕ} (D : Fin t → X × C) (x : X) (c : C) :
    gpVarNoiseless k D (x, c) =
      simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ k (x, c) (x, c))
        (Matrix.replicateRow (Fin 1) (kernelVec k D (x, c))) (kernelMatrix k D) 0 0 :=
  gpVarNoiseless_eq_simpleKrigingPredCov k D (x, c)

/-- Contextual product-domain (`Z = X × C`) bridge from `gpPosteriorMean` to
`simpleKrigingPredMean`. -/
theorem gpPosteriorMean_prod_eq_simpleKrigingPredMean {X C : Type*} (k : X × C → X × C → ℝ)
    (σ_f : ℝ) {t : ℕ} (D : Fin t → X × C) (y : Fin t → ℝ) (x : X) (c : C) :
    gpPosteriorMean k σ_f D y (x, c) =
      simpleKrigingPredMean (gpNoiseMatrix k σ_f D)
        (Matrix.replicateRow (Fin 1) (kernelVec k D (x, c))) y 0 0 0 :=
  gpPosteriorMean_eq_simpleKrigingPredMean k σ_f D y (x, c)

/-- Contextual product-domain (`Z = X × C`) bridge from `gpPosteriorVar` to
`simpleKrigingPredCov`. -/
theorem gpPosteriorVar_prod_eq_simpleKrigingPredCov {X C : Type*} (k : X × C → X × C → ℝ)
    (σ_f : ℝ) {t : ℕ} (D : Fin t → X × C) (x : X) (c : C) :
    gpPosteriorVar k σ_f D (x, c) =
      simpleKrigingPredCov (Matrix.of fun _ _ : Fin 1 ↦ k (x, c) (x, c))
        (Matrix.replicateRow (Fin 1) (kernelVec k D (x, c))) (gpNoiseMatrix k σ_f D) 0 0 :=
  gpPosteriorVar_eq_simpleKrigingPredCov k σ_f D (x, c)

/-- Symmetry of `kernelMatrix k D` for symmetric `k`. -/
theorem isSymm_kernelMatrix {k : Z → Z → ℝ} (hk : ∀ x y, k x y = k y x) {t : ℕ}
    (D : Fin t → Z) : (kernelMatrix k D).IsSymm := Matrix.IsSymm.ext fun i j ↦ hk (D j) (D i)

/-- Symmetry of `gpNoiseMatrix k σ_f D` for symmetric `k`. -/
theorem isSymm_gpNoiseMatrix {k : Z → Z → ℝ} (hk : ∀ x y, k x y = k y x) (σ_f : ℝ) {t : ℕ}
    (D : Fin t → Z) : (gpNoiseMatrix k σ_f D).IsSymm :=
  isSymm_nuggetMatrix (isSymm_kernelMatrix hk D) (σ_f ^ 2)

/-- Bridge from `gpPosteriorMean` to `simpleKrigingMean` for symmetric `k`. -/
theorem gpPosteriorMean_eq_simpleKrigingMean {k : Z → Z → ℝ} (hk : ∀ x y, k x y = k y x)
    (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (y : Fin t → ℝ) (z : Z) :
    gpPosteriorMean k σ_f D y z =
      simpleKrigingMean (gpNoiseMatrix k σ_f D) (kernelVec k D z) y 0 := by
  rw [gpPosteriorMean_eq_simpleKrigingPredMean]
  exact simpleKrigingPredMean_replicateRow_apply (isSymm_gpNoiseMatrix hk σ_f D)
    (kernelVec k D z) y 0

/-- Bridge from `gpPosteriorVar` to `simpleKrigingVar` when `k z z = 1`. -/
theorem gpPosteriorVar_eq_simpleKrigingVar (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z)
    {z : Z} (hzz : k z z = 1) :
    gpPosteriorVar k σ_f D z = simpleKrigingVar (gpNoiseMatrix k σ_f D) (kernelVec k D z) 1 := by
  rw [gpPosteriorVar_eq_simpleKrigingPredCov]
  exact simpleKrigingPredCov_diag_eq_simpleKrigingVar
    (Matrix.replicateRow (Fin 1) (kernelVec k D z)) (gpNoiseMatrix k σ_f D) (by simpa using hzz)

/-- Positive semidefiniteness of `kernelMatrix k D` for `IsCovarianceKernel k`. -/
theorem posSemidef_kernelMatrix {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {t : ℕ}
    (D : Fin t → Z) : (kernelMatrix k D).PosSemidef :=
  (hk.comp D Finset.univ).submatrix fun i : Fin t ↦ ⟨i, Finset.mem_univ i⟩

/-- Positive definiteness of `gpNoiseMatrix k σ_f D` for `IsCovarianceKernel k` and `σ_f ≠ 0`. -/
theorem posDef_gpNoiseMatrix {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) : (gpNoiseMatrix k σ_f D).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_kernelMatrix hk D) (sq_pos_of_ne_zero hσ)

/-- Augmented `(t + 1)`-point kernel quadratic form expansion along `Fin.snoc D z` and
`Fin.snoc (-w) 1`. -/
theorem snoc_kernel_quadForm {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {t : ℕ}
    (D : Fin t → Z) (z : Z) (w : Fin t → ℝ) :
    (∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
      Fin.snoc (α := fun _ ↦ ℝ) (-w) 1 i * Fin.snoc (α := fun _ ↦ ℝ) (-w) 1 j *
        k (Fin.snoc (α := fun _ ↦ Z) D z i) (Fin.snoc (α := fun _ ↦ Z) D z j)) =
      k z z - 2 * dotProduct (kernelVec k D z) w + dotProduct w (kernelMatrix k D *ᵥ w) := by
  let z' : Fin (t + 1) → Z := Fin.snoc D z
  let c : Fin (t + 1) → ℝ := Fin.snoc (-w) 1
  change (∑ i : Fin (t + 1), ∑ j : Fin (t + 1), c i * c j * k (z' i) (z' j)) = _
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ i : Fin t, ∑ j : Fin (t + 1),
        c (Fin.castSucc i) * c j * k (z' (Fin.castSucc i)) (z' j)) =
      dotProduct w (kernelMatrix k D *ᵥ w) - dotProduct (kernelVec k D z) w := by
    have hrow : ∀ i : Fin t,
        (∑ j : Fin (t + 1), c (Fin.castSucc i) * c j * k (z' (Fin.castSucc i)) (z' j)) =
          w i * (∑ j : Fin t, k (D i) (D j) * w j) - w i * k z (D i) := fun i ↦ by
      rw [Fin.sum_univ_castSucc]
      simp only [c, z', Fin.snoc_castSucc, Fin.snoc_last, Pi.neg_apply, mul_one,
        hk.symm (D i) z, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun j _ ↦ show -w i * -w j * k (D i) (D j) =
        w i * (k (D i) (D j) * w j) by ring]
      ring
    simp_rw [hrow, Finset.sum_sub_distrib, mul_comm (w _) (k z _)]
    simp [dotProduct, Matrix.mulVec]
  have h2 : (∑ j : Fin (t + 1), c (Fin.last t) * c j * k (z' (Fin.last t)) (z' j)) =
      k z z - dotProduct (kernelVec k D z) w := by
    rw [Fin.sum_univ_castSucc]
    simp [c, z', dotProduct, kernelVec_apply, mul_comm (w _)]; ring
  rw [h1, h2]; ring

/-- **Ridge-regression variance identity**: for `w = (K(D, D) + σ_f² I)⁻¹ k(z, D)`,
`(k(z, z) - 2 k(z, D)ᵀ w + wᵀ K(D, D) w) + σ_f² wᵀ w = gpPosteriorVar k σ_f D z`. -/
theorem gpPosteriorVar_eq_augQuad_add_sigma_sq_dotProduct {k : Z → Z → ℝ}
    (hk : IsCovarianceKernel k) {σ_f : ℝ} (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) (z : Z) :
    (k z z - 2 * dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z) +
        dotProduct ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z)
          (kernelMatrix k D *ᵥ ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z))) +
      σ_f ^ 2 * dotProduct ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z)
        ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z) = gpPosteriorVar k σ_f D z := by
  set w : Fin t → ℝ := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z
  have hunit := (posDef_gpNoiseMatrix hk hσ D).det_pos.ne'.isUnit
  have hmul : gpNoiseMatrix k σ_f D *ᵥ w = kernelVec k D z := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hquad : dotProduct w (kernelMatrix k D *ᵥ w) + σ_f ^ 2 * dotProduct w w =
      dotProduct (kernelVec k D z) w := by
    calc dotProduct w (kernelMatrix k D *ᵥ w) + σ_f ^ 2 * dotProduct w w
        = dotProduct w (kernelMatrix k D *ᵥ w + (σ_f ^ 2) • w) := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = dotProduct w (gpNoiseMatrix k σ_f D *ᵥ w) := by
          congr 1; rw [gpNoiseMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = dotProduct (kernelVec k D z) w := by rw [hmul, dotProduct_comm]
  rw [gpPosteriorVar_def]; change _ = k z z - dotProduct (kernelVec k D z) w
  linarith [hquad]

/-- Nonnegativity of the augmented kernel quadratic form in the ridge-regression identity. -/
theorem augQuad_nonneg {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {t : ℕ} (D : Fin t → Z)
    (z : Z) (w : Fin t → ℝ) :
    0 ≤ k z z - 2 * dotProduct (kernelVec k D z) w + dotProduct w (kernelMatrix k D *ᵥ w) := by
  let z' : Fin (t + 1) → Z := Fin.snoc D z
  let c : Fin (t + 1) → ℝ := Fin.snoc (-w) 1
  have hquad := (posSemidef_kernelMatrix hk z').dotProduct_mulVec_nonneg c
  have heq : star c ⬝ᵥ (kernelMatrix k z' *ᵥ c) =
      ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), c i * c j * k (z' i) (z' j) := by
    simp only [dotProduct, Matrix.mulVec, kernelMatrix_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq] at hquad
  exact (snoc_kernel_quadForm hk D z w) ▸ hquad

/-- Nonnegativity of `gpPosteriorVar k σ_f D z` for `IsCovarianceKernel k` and `σ_f ≠ 0`. -/
theorem gpPosteriorVar_nonneg {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) (z : Z) : 0 ≤ gpPosteriorVar k σ_f D z := by
  let w := (gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z
  have hid := gpPosteriorVar_eq_augQuad_add_sigma_sq_dotProduct hk hσ D z
  have haug := augQuad_nonneg hk D z w
  have hσ2 : 0 ≤ σ_f ^ 2 * dotProduct w w :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  linarith

/-- Posterior predictive variance is bounded above by the prior variance `k z z`. -/
theorem gpPosteriorVar_le_kernel_diag {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) (z : Z) : gpPosteriorVar k σ_f D z ≤ k z z := by
  have hinv := (posDef_gpNoiseMatrix hk hσ D).inv.posSemidef
  have hnn : 0 ≤ dotProduct (kernelVec k D z) ((gpNoiseMatrix k σ_f D)⁻¹ *ᵥ kernelVec k D z) := by
    simpa only [star_trivial] using hinv.dotProduct_mulVec_nonneg (kernelVec k D z)
  rw [gpPosteriorVar_def]; exact sub_le_self _ hnn

/-- When `k z z ≤ 1`, `gpPosteriorVar k σ_f D z ≤ 1`. -/
theorem gpPosteriorVar_le_one {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) {z : Z} (hzz : k z z ≤ 1) :
    gpPosteriorVar k σ_f D z ≤ 1 := (gpPosteriorVar_le_kernel_diag hk hσ D z).trans hzz

/-- When `k z z ≤ 1`, `gpPosteriorStd k σ_f D z ≤ 1`. -/
theorem gpPosteriorStd_le_one {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) {t : ℕ} (D : Fin t → Z) {z : Z} (hzz : k z z ≤ 1) :
    gpPosteriorStd k σ_f D z ≤ 1 := by
  simpa only [gpPosteriorStd_def, Real.sqrt_one] using
    Real.sqrt_le_sqrt (gpPosteriorVar_le_one hk hσ D hzz)

end GPSurrogate

/-! ### 2. Maximum Information Gain and Sequential Variance Sums -/

section InformationGain

variable {Z : Type*}

/-- Normalized information matrix `I_t + σ_f⁻² K(D, D)`. -/
noncomputable def infoGainMatrix (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) :
    Matrix (Fin t) (Fin t) ℝ :=
  (1 : Matrix (Fin t) (Fin t) ℝ) + (σ_f ^ 2)⁻¹ • kernelMatrix k D

theorem infoGainMatrix_def (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) :
    infoGainMatrix k σ_f D = (1 : Matrix (Fin t) (Fin t) ℝ) + (σ_f ^ 2)⁻¹ • kernelMatrix k D := by
  rfl

@[simp, grind =]
theorem infoGainMatrix_apply (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) (i j : Fin t) :
    infoGainMatrix k σ_f D i j =
      (1 : Matrix (Fin t) (Fin t) ℝ) i j + (σ_f ^ 2)⁻¹ * k (D i) (D j) := by rfl

/-- Exact scaling relation `gpNoiseMatrix k σ_f D = σ_f² • infoGainMatrix k σ_f D` for `σ_f ≠ 0`.
-/
theorem gpNoiseMatrix_eq_smul_infoGainMatrix (k : Z → Z → ℝ) {σ_f : ℝ} (hσ : σ_f ≠ 0) {t : ℕ}
    (D : Fin t → Z) : gpNoiseMatrix k σ_f D = (σ_f ^ 2) • infoGainMatrix k σ_f D := by
  ext i j
  simp [gpNoiseMatrix_apply, infoGainMatrix_apply, mul_add,
    mul_inv_cancel_left₀ (pow_ne_zero 2 hσ)]
  ring

/-- Positive definiteness of `infoGainMatrix k σ_f D` whenever `IsCovarianceKernel k`. -/
theorem posDef_infoGainMatrix {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ) {t : ℕ}
    (D : Fin t → Z) : (infoGainMatrix k σ_f D).PosDef := by
  rw [infoGainMatrix_def, add_comm, ← one_smul ℝ (1 : Matrix (Fin t) (Fin t) ℝ), ← nuggetMatrix_def]
  exact posDef_nuggetMatrix_of_posSemidef
    ((posSemidef_kernelMatrix hk D).smul (inv_nonneg.mpr (sq_nonneg σ_f))) zero_lt_one

/-- `1 ≤ (infoGainMatrix k σ_f D).det` whenever `IsCovarianceKernel k`. -/
theorem one_le_det_infoGainMatrix {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ) {t : ℕ}
    (D : Fin t → Z) : 1 ≤ (infoGainMatrix k σ_f D).det :=
  ((posSemidef_kernelMatrix hk D).smul (inv_nonneg.mpr (sq_nonneg σ_f))).one_le_det_one_add

/-- Information gain `log det (I_t + σ_f⁻² K(D, D))` of dataset `D`. -/
noncomputable def datasetInfoGain (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) : ℝ :=
  Real.log (infoGainMatrix k σ_f D).det

theorem datasetInfoGain_def (k : Z → Z → ℝ) (σ_f : ℝ) {t : ℕ} (D : Fin t → Z) :
    datasetInfoGain k σ_f D = Real.log (infoGainMatrix k σ_f D).det := by rfl

/-- Nonnegativity of `datasetInfoGain` whenever `IsCovarianceKernel k`. -/
theorem datasetInfoGain_nonneg {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ) {t : ℕ}
    (D : Fin t → Z) : 0 ≤ datasetInfoGain k σ_f D :=
  Real.log_nonneg (one_le_det_infoGainMatrix hk σ_f D)

/-- Maximum information gain `γ_t = sup_{D : Fin t → Z} datasetInfoGain k σ_f D`. -/
noncomputable def maxInfoGain (k : Z → Z → ℝ) (σ_f : ℝ) (t : ℕ) : ℝ :=
  ⨆ D : Fin t → Z, datasetInfoGain k σ_f D

theorem maxInfoGain_def (k : Z → Z → ℝ) (σ_f : ℝ) (t : ℕ) :
    maxInfoGain k σ_f t = ⨆ D : Fin t → Z, datasetInfoGain k σ_f D := by rfl

@[simp, grind =]
theorem maxInfoGain_zero (k : Z → Z → ℝ) (σ_f : ℝ) : maxInfoGain k σ_f 0 = 0 := by
  simp [maxInfoGain_def, datasetInfoGain_def, infoGainMatrix_def]

/-- Prefix dataset `D₀, …, D_{t-1}` extracted from an infinite trajectory `D : ℕ → Z`. -/
def prefixDataset (D : ℕ → Z) (t : ℕ) : Fin t → Z := fun i ↦ D i.val

theorem prefixDataset_def (D : ℕ → Z) (t : ℕ) : prefixDataset D t = fun i ↦ D i.val := by rfl

@[simp, grind =]
theorem prefixDataset_apply (D : ℕ → Z) (t : ℕ) (i : Fin t) : prefixDataset D t i = D i.val := by
  rfl

private lemma inv_smul_real_mat {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hdet]
  · have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hdet
    have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, hA0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      smul_zero]

/-- **Schur-complement determinant recursion**: adding `D t` multiplies
`det (I + σ_f⁻² K_{D_0..t})` by `1 + σ_f⁻² gpPosteriorVar k σ_f (prefixDataset D t) (D t)`. -/
theorem det_infoGainMatrix_prefixDataset_succ {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) (D : ℕ → Z) (t : ℕ) :
    (infoGainMatrix k σ_f (prefixDataset D (t + 1))).det =
      (infoGainMatrix k σ_f (prefixDataset D t)).det *
        (1 + (σ_f ^ 2)⁻¹ * gpPosteriorVar k σ_f (prefixDataset D t) (D t)) := by
  let A := infoGainMatrix k σ_f (prefixDataset D t)
  let v := kernelVec k (prefixDataset D t) (D t)
  let c : ℝ := (σ_f ^ 2)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero 2 hσ)
  let B : Matrix (Fin t) (Fin 1) ℝ := c • Matrix.replicateCol (Fin 1) v
  let C : Matrix (Fin 1) (Fin t) ℝ := c • Matrix.replicateRow (Fin 1) v
  let Dblk : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 + c * k (D t) (D t)
  have hsub :
      (infoGainMatrix k σ_f (prefixDataset D (t + 1))).submatrix finSumFinEquiv finSumFinEquiv =
        Matrix.fromBlocks A B C Dblk := by
    ext i j
    cases i with
    | inl a => cases j with
      | inl b =>
        rw [Matrix.submatrix_apply, infoGainMatrix_apply]
        simp [A, Matrix.one_apply]
      | inr b =>
        rw [Matrix.submatrix_apply, infoGainMatrix_apply,
          Matrix.one_apply_ne (finSumFinEquiv.injective.ne (by simp))]
        simp [B, c, v, hk.symm (D a.val) (D t)]
    | inr a => cases j with
      | inl b =>
        rw [Matrix.submatrix_apply, infoGainMatrix_apply,
          Matrix.one_apply_ne (finSumFinEquiv.injective.ne (by simp))]
        simp [C, c, v]
      | inr b =>
        cases Subsingleton.elim a b
        rw [Matrix.submatrix_apply, infoGainMatrix_apply, Matrix.one_apply_eq]
        simp [Dblk, c]
  cases (posDef_infoGainMatrix hk σ_f (prefixDataset D t)).isUnit.nonempty_invertible
  have hdet_eq : (infoGainMatrix k σ_f (prefixDataset D (t + 1))).det =
      (Matrix.fromBlocks A B C Dblk).det := by
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  have hinvA : A⁻¹ = (σ_f ^ 2) • (gpNoiseMatrix k σ_f (prefixDataset D t))⁻¹ := by
    have hA_eq : A = c • gpNoiseMatrix k σ_f (prefixDataset D t) := by
      rw [gpNoiseMatrix_eq_smul_infoGainMatrix k hσ, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ),
        one_smul]
    rw [hA_eq, inv_smul_real_mat _ hc, inv_inv]
  have hschur : (Dblk - C * ⅟A * B).det =
      1 + c * gpPosteriorVar k σ_f (prefixDataset D t) (D t) := by
    rw [Matrix.det_unique, invOf_eq_nonsing_inv, Matrix.sub_apply, Matrix.mul_assoc,
      Matrix.mul_apply]
    simp only [Dblk, C, B, Matrix.of_apply, Matrix.smul_apply, Matrix.replicateRow_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, smul_eq_mul, hinvA, gpPosteriorVar_def, c]
    have hsum : (∑ x : Fin t, ((σ_f ^ 2)⁻¹ * v x) *
          ∑ x_1 : Fin t, (σ_f ^ 2 * (gpNoiseMatrix k σ_f (prefixDataset D t))⁻¹ x x_1) *
            ((σ_f ^ 2)⁻¹ * v x_1)) =
        (σ_f ^ 2)⁻¹ * dotProduct v ((gpNoiseMatrix k σ_f (prefixDataset D t))⁻¹ *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [pow_ne_zero 2 hσ]
    rw [hsum]; ring
  rw [hdet_eq, Matrix.det_fromBlocks₁₁, hschur]

/-- Telescoping decomposition of `datasetInfoGain k σ_f (prefixDataset D T)`. -/
theorem datasetInfoGain_prefixDataset {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) (D : ℕ → Z) (T : ℕ) :
    datasetInfoGain k σ_f (prefixDataset D T) =
      ∑ t ∈ Finset.range T,
        Real.log (1 + (σ_f ^ 2)⁻¹ * gpPosteriorVar k σ_f (prefixDataset D t) (D t)) := by
  induction T with
  | zero => simp [datasetInfoGain_def, infoGainMatrix_def]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih, datasetInfoGain_def, datasetInfoGain_def,
      det_infoGainMatrix_prefixDataset_succ hk hσ D T]
    have hdet_pos := lt_of_lt_of_le zero_lt_one
      (one_le_det_infoGainMatrix hk σ_f (prefixDataset D T))
    have hvar_nn := gpPosteriorVar_nonneg hk hσ (prefixDataset D T) (D T)
    rw [Real.log_mul hdet_pos.ne' (by positivity)]

private lemma prefixDataset_trunc {Z : Type*} {t : ℕ} (ht : 0 < t) (D : Fin t → Z) :
    ∃ D_seq : ℕ → Z, prefixDataset D_seq t = D :=
  ⟨fun i ↦ if h : i < t then D ⟨i, h⟩ else D ⟨0, ht⟩, by ext i; simp [prefixDataset_apply, i.isLt]⟩

/-- Determinant upper bound `(infoGainMatrix k σ_f D).det ≤ (1 + σ_f⁻² B)^t` when `∀ z, k z z ≤ B`.
-/
theorem det_infoGainMatrix_le_pow {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f B : ℝ}
    (hσ : σ_f ≠ 0) (hB : ∀ z, k z z ≤ B) {t : ℕ} (D : Fin t → Z) :
    (infoGainMatrix k σ_f D).det ≤ (1 + (σ_f ^ 2)⁻¹ * B) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [infoGainMatrix_def]
  obtain ⟨D_seq, hD⟩ := prefixDataset_trunc ht D
  rw [← hD]
  suffices ∀ s, (infoGainMatrix k σ_f (prefixDataset D_seq s)).det ≤ (1 + (σ_f ^ 2)⁻¹ * B) ^ s from
    this t
  intro s; induction s with
  | zero => simp [infoGainMatrix_def]
  | succ s ih =>
    rw [det_infoGainMatrix_prefixDataset_succ hk hσ D_seq s, pow_succ]
    have hdet_nn := (posDef_infoGainMatrix hk σ_f (prefixDataset D_seq s)).det_pos.le
    have hvar_nn := gpPosteriorVar_nonneg hk hσ (prefixDataset D_seq s) (D_seq s)
    have hvar_le : gpPosteriorVar k σ_f (prefixDataset D_seq s) (D_seq s) ≤ B :=
      (gpPosteriorVar_le_kernel_diag hk hσ _ _).trans (hB _)
    have hfac_nn : 0 ≤ 1 + (σ_f ^ 2)⁻¹ * gpPosteriorVar k σ_f (prefixDataset D_seq s) (D_seq s) :=
      by positivity
    have hfac_le : 1 + (σ_f ^ 2)⁻¹ * gpPosteriorVar k σ_f (prefixDataset D_seq s) (D_seq s) ≤
        1 + (σ_f ^ 2)⁻¹ * B := by gcongr
    exact mul_le_mul ih hfac_le hfac_nn (pow_nonneg (hfac_nn.trans hfac_le) s)

/-- Upper bound `datasetInfoGain k σ_f D ≤ t * log (1 + σ_f⁻² B)` when `∀ z, k z z ≤ B`. -/
theorem datasetInfoGain_le_mul_log {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f B : ℝ}
    (hσ : σ_f ≠ 0) (hB : ∀ z, k z z ≤ B) {t : ℕ} (D : Fin t → Z) :
    datasetInfoGain k σ_f D ≤ (t : ℝ) * Real.log (1 + (σ_f ^ 2)⁻¹ * B) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [datasetInfoGain_def, infoGainMatrix_def]
  rw [datasetInfoGain_def, ← Real.log_pow (1 + (σ_f ^ 2)⁻¹ * B) t]
  exact Real.log_le_log (posDef_infoGainMatrix hk σ_f D).det_pos
    (det_infoGainMatrix_le_pow hk hσ hB D)

/-- Boundedness above of `{datasetInfoGain k σ_f D | D : Fin t → Z}` when `∀ z, k z z ≤ B`. -/
theorem bddAbove_range_datasetInfoGain {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ)
    {B : ℝ} (hB : ∀ z, k z z ≤ B) (t : ℕ) :
    BddAbove (Set.range fun D : Fin t → Z ↦ datasetInfoGain k σ_f D) := by
  by_cases hσ : σ_f = 0
  · exact ⟨0, by rintro _ ⟨D, rfl⟩; simp [datasetInfoGain_def, infoGainMatrix_def, hσ]⟩
  · by_cases hne : Nonempty (Fin t → Z)
    · exact ⟨(t : ℝ) * Real.log (1 + (σ_f ^ 2)⁻¹ * B),
        by rintro _ ⟨D, rfl⟩; exact datasetInfoGain_le_mul_log hk hσ hB D⟩
    · have : IsEmpty (Fin t → Z) := not_nonempty_iff.mp hne
      rw [Set.range_eq_empty]; exact bddAbove_empty

/-- `datasetInfoGain k σ_f D ≤ maxInfoGain k σ_f t` whenever `∀ z, k z z ≤ B`. -/
theorem datasetInfoGain_le_maxInfoGain {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ)
    {B : ℝ} (hB : ∀ z, k z z ≤ B) {t : ℕ} (D : Fin t → Z) :
    datasetInfoGain k σ_f D ≤ maxInfoGain k σ_f t :=
  le_ciSup (bddAbove_range_datasetInfoGain hk σ_f hB t) D

/-- Nonnegativity of `maxInfoGain k σ_f t` whenever `∀ z, k z z ≤ B`. -/
theorem maxInfoGain_nonneg {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (σ_f : ℝ) {B : ℝ}
    (hB : ∀ z, k z z ≤ B) (t : ℕ) : 0 ≤ maxInfoGain k σ_f t := by
  by_cases hne : Nonempty (Fin t → Z)
  · obtain ⟨D⟩ := hne
    exact (datasetInfoGain_nonneg hk σ_f D).trans (datasetInfoGain_le_maxInfoGain hk σ_f hB D)
  · have : IsEmpty (Fin t → Z) := not_nonempty_iff.mp hne
    rw [maxInfoGain_def, Real.iSup_of_isEmpty]

/-- Monotonicity of `maxInfoGain` in the horizon `t` when `∀ z, k z z ≤ B`. -/
theorem maxInfoGain_mono {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) {σ_f B : ℝ}
    (hσ : σ_f ≠ 0) (hB : ∀ z, k z z ≤ B) {s t : ℕ} (hst : s ≤ t) :
    maxInfoGain k σ_f s ≤ maxInfoGain k σ_f t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simpa using maxInfoGain_nonneg hk σ_f hB t
  by_cases hZ : IsEmpty Z
  · have : IsEmpty (Fin s → Z) := ⟨fun f ↦ hZ.false (f ⟨0, hs⟩)⟩
    have : IsEmpty (Fin t → Z) := ⟨fun f ↦ hZ.false (f ⟨0, hs.trans_le hst⟩)⟩
    simp [maxInfoGain_def]
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hZ
  have : Nonempty (Fin s → Z) := ⟨fun _ ↦ z₀⟩
  refine ciSup_le fun D ↦ ?_
  obtain ⟨D_seq, hD⟩ := prefixDataset_trunc hs D
  have hle : datasetInfoGain k σ_f (prefixDataset D_seq s) ≤
      datasetInfoGain k σ_f (prefixDataset D_seq t) := by
    rw [datasetInfoGain_prefixDataset hk hσ, datasetInfoGain_prefixDataset hk hσ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hst) fun r _ _ ↦
      Real.log_nonneg (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (gpPosteriorVar_nonneg hk hσ _ _)))
  exact (hD ▸ hle).trans (datasetInfoGain_le_maxInfoGain hk σ_f hB (prefixDataset D_seq t))

/-- Concavity inequality for `Real.log`: for `0 < c` and `0 ≤ s ≤ 1`,
`s ≤ (1 / Real.log (1 + c)) * Real.log (1 + c * s)`. -/
theorem le_inv_log_mul_log_one_add_mul {c s : ℝ} (hc : 0 < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ≤ (1 / Real.log (1 + c)) * Real.log (1 + c * s) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (by simp : (1 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : 1 + c ∈ Set.Ioi 0)
    (by linarith : 0 ≤ 1 - s) hs0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  rw [show (1 - s) * 1 + s * (1 + c) = 1 + c * s by ring] at hconc
  rw [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.log_pos (by linarith))]
  exact hconc

/-- Sum of sequential predictive variances along `D` bounded by `datasetInfoGain`. -/
theorem sum_gpPosteriorVar_le_datasetInfoGain {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    (hdiag : ∀ z, k z z ≤ 1) {σ_f : ℝ} (hσ : σ_f ≠ 0) (D : ℕ → Z) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPosteriorVar k σ_f (prefixDataset D t) (D t) ≤
      (1 / Real.log (1 + (σ_f ^ 2)⁻¹)) * datasetInfoGain k σ_f (prefixDataset D T) := by
  rw [datasetInfoGain_prefixDataset hk hσ D T, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦
    le_inv_log_mul_log_one_add_mul (inv_pos.mpr (sq_pos_of_ne_zero hσ))
      (gpPosteriorVar_nonneg hk hσ (prefixDataset D t) (D t))
      (gpPosteriorVar_le_one hk hσ (prefixDataset D t) (hdiag (D t)))

/-- Sequential predictive variance bound in terms of `maxInfoGain`: along any trajectory
`D : ℕ → Z`, the sum is at most `(2 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T`. -/
theorem sum_gpPosteriorVar_le_maxInfoGain {k : Z → Z → ℝ} (hk : IsCovarianceKernel k)
    (hdiag : ∀ z, k z z ≤ 1) {σ_f : ℝ} (hσ : σ_f ≠ 0) (D : ℕ → Z) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPosteriorVar k σ_f (prefixDataset D t) (D t) ≤
      (2 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T := by
  have hlog_pos : 0 < Real.log (1 + (σ_f ^ 2)⁻¹) :=
    Real.log_pos (lt_add_of_pos_right 1 (inv_pos.mpr (sq_pos_of_ne_zero hσ)))
  have hmig_nn := maxInfoGain_nonneg hk σ_f hdiag T
  calc ∑ t ∈ Finset.range T, gpPosteriorVar k σ_f (prefixDataset D t) (D t)
      ≤ (1 / Real.log (1 + (σ_f ^ 2)⁻¹)) * datasetInfoGain k σ_f (prefixDataset D T) :=
        sum_gpPosteriorVar_le_datasetInfoGain hk hdiag hσ D T
    _ ≤ (1 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T := by
        gcongr; exact datasetInfoGain_le_maxInfoGain hk σ_f hdiag (prefixDataset D T)
    _ ≤ (2 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T := by gcongr; norm_num

/-- Weighted quadratic sum bound from a sequential variance bound and monotone weights `β`. -/
theorem sum_four_mul_beta_mul_sq_le {k : Z → Z → ℝ} (σ_f : ℝ) {T : ℕ} {β s : ℕ → ℝ}
    (hβ_nonneg : ∀ t ≤ T, 0 ≤ β t) (hβ_mono : ∀ t < T, β t ≤ β T)
    (hs_sum : ∑ t ∈ Finset.range T, (s t) ^ 2 ≤
      (2 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T) :
    ∑ t ∈ Finset.range T, 4 * β t * (s t) ^ 2 ≤
      8 * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹) := by
  have h1 : ∑ t ∈ Finset.range T, 4 * β t * (s t) ^ 2 ≤
      ∑ t ∈ Finset.range T, 4 * β T * (s t) ^ 2 :=
    Finset.sum_le_sum fun t ht ↦ by gcongr; exact hβ_mono t (Finset.mem_range.mp ht)
  calc ∑ t ∈ Finset.range T, 4 * β t * (s t) ^ 2
      ≤ 4 * β T * ∑ t ∈ Finset.range T, (s t) ^ 2 := by simpa [Finset.mul_sum] using h1
    _ ≤ 4 * β T * ((2 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T) := by
        gcongr; exact mul_nonneg (by norm_num) (hβ_nonneg T le_rfl)
    _ = 8 * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹) := by ring

/-- Cauchy–Schwarz linear sum bound `∑ 2 √(β t) s t ≤ √(8 T β T γ_T / log(1 + σ_f⁻²))`. -/
theorem sum_two_mul_sqrt_beta_mul_le {k : Z → Z → ℝ} (σ_f : ℝ) {T : ℕ} {β s : ℕ → ℝ}
    (hβ_nonneg : ∀ t ≤ T, 0 ≤ β t) (hβ_mono : ∀ t < T, β t ≤ β T)
    (hs_nonneg : ∀ t < T, 0 ≤ s t)
    (hs_sum : ∑ t ∈ Finset.range T, (s t) ^ 2 ≤
      (2 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T) :
    ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * s t ≤
      Real.sqrt (8 * (T : ℝ) * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹)) := by
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * s t :=
    Finset.sum_nonneg fun t ht ↦ mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (hs_nonneg t (Finset.mem_range.mp ht))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ))
    fun t ↦ 2 * Real.sqrt (β t) * s t
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq_eq : ∑ t ∈ Finset.range T, (2 * Real.sqrt (β t) * s t) ^ 2 =
      ∑ t ∈ Finset.range T, 4 * β t * (s t) ^ 2 := Finset.sum_congr rfl fun t ht ↦ by
    rw [mul_pow, mul_pow, Real.sq_sqrt (hβ_nonneg t (Finset.mem_range.mp ht).le)]; ring
  rw [hsq_eq] at hcs
  have hquad := sum_four_mul_beta_mul_sq_le σ_f hβ_nonneg hβ_mono hs_sum
  have hle : (∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * s t) ^ 2 ≤
      8 * (T : ℝ) * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹) := calc
    (∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * s t) ^ 2
        ≤ (T : ℝ) * ∑ t ∈ Finset.range T, 4 * β t * (s t) ^ 2 := hcs
    _ ≤ (T : ℝ) * (8 * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹)) := by gcongr
    _ = 8 * (T : ℝ) * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹) := by ring
  rw [← Real.sqrt_sq hsum_nn]; exact Real.sqrt_le_sqrt hle

/-- Explicit finite counterexample on `Z = Bool` showing that the cumulative posterior variance at
an unqueried point `z = true` along the constant query trajectory `D t = false` exceeds
`(2 / Real.log (1 + 1⁻¹)) * maxInfoGain k 1 6` at `T = 6` (compiled Lemma 12). -/
theorem counterexample_lemma12_unqueried_point_bool :
    ∃ (k : Bool → Bool → ℝ) (D : ℕ → Bool) (z : Bool),
      IsCovarianceKernel k ∧ (∀ w, k w w ≤ 1) ∧
      (∀ t, gpPosteriorVar k 1 (prefixDataset D t) z = 1) ∧
      maxInfoGain k 1 6 ≤ Real.log 7 ∧
      (2 / Real.log (1 + ((1 : ℝ) ^ 2)⁻¹)) * maxInfoGain k 1 6 <
        ∑ t ∈ Finset.range 6, gpPosteriorVar k 1 (prefixDataset D t) z := by
  let φ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let k : Bool → Bool → ℝ := fun z₁ z₂ ↦ if z₁ = true ∧ z₂ = true then 1 else 0
  have hk_cov : IsCovarianceKernel k := by
    have heq : k = fun z₁ z₂ ↦ ⟪φ z₁, φ z₂⟫_ℝ := funext fun z₁ ↦ funext fun z₂ ↦ by
      cases z₁ <;> cases z₂ <;> simp [φ, k]
    exact heq ▸ isCovarianceKernel_inner φ
  have hdiag : ∀ w, k w w ≤ 1 := fun w ↦ by cases w <;> norm_num [k]
  let D : ℕ → Bool := fun _ ↦ false
  have hvar : ∀ t, gpPosteriorVar k 1 (prefixDataset D t) true = 1 := fun t ↦ by
    have hvec : kernelVec k (prefixDataset D t) true = 0 := by
      ext i; simp [kernelVec_apply, prefixDataset_apply, D, k]
    simp [gpPosteriorVar_def, hvec, k]
  have hmig : maxInfoGain k 1 6 ≤ Real.log 7 := by
    rw [maxInfoGain_def]
    refine ciSup_le fun D' ↦ ?_
    let u : Fin 6 → ℝ := fun i ↦ if D' i = true then 1 else 0
    have hmat : infoGainMatrix k 1 D' =
        1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit u := by
      ext i j
      rw [infoGainMatrix_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.univ_punit,
        Finset.sum_singleton, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
      simp only [inv_one, one_pow, one_mul]
      congr 1
      dsimp [u, k]; split_ifs <;> simp_all
    have hdet : (infoGainMatrix k 1 D').det = 1 + dotProduct u u := by
      rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hdot_le : dotProduct u u ≤ 6 := calc
      dotProduct u u = ∑ i : Fin 6, u i * u i := rfl
      _ ≤ ∑ _i : Fin 6, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by dsimp [u]; split_ifs <;> norm_num
      _ = 6 := by norm_num
    rw [datasetInfoGain_def]
    exact Real.log_le_log (posDef_infoGainMatrix hk_cov 1 D').det_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : (2 / Real.log (1 + ((1 : ℝ) ^ 2)⁻¹)) * maxInfoGain k 1 6 <
      ∑ t ∈ Finset.range 6, gpPosteriorVar k 1 (prefixDataset D t) true := by
    rw [show ∑ t ∈ Finset.range 6, gpPosteriorVar k 1 (prefixDataset D t) true = 6 by simp [hvar],
      show (1 : ℝ) + ((1 : ℝ) ^ 2)⁻¹ = 2 by norm_num]
    have h1 : (2 / Real.log 2) * maxInfoGain k 1 6 ≤ (2 / Real.log 2) * Real.log 7 := by gcongr
    have h2 : (2 / Real.log 2) * Real.log 7 < 6 := by
      rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ hlog2_pos, mul_comm (Real.log 7) 2,
        show (2 : ℝ) * Real.log 7 = Real.log ((7 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
        show (6 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 6) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by positivity) (by norm_num)
    exact lt_of_le_of_lt h1 h2
  exact ⟨k, D, true, hk_cov, hdiag, hvar, hmig, hlt⟩

end InformationGain

end Papers.arxiv_2203_02128
