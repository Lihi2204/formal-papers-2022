module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihang Xu, Qifeng Liao, Jinglai Li,
   "Domain-decomposed Bayesian inversion based on local Karhunen-Lo\`{e}ve expansions",
   arXiv:2211.04026v1, https://arxiv.org/abs/2211.04026. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.NumericalAnalysis.Approximation.Kernel

/-!
# Adaptive Gaussian Process Interface Model

This module formalizes the adaptive Gaussian process (GP) interface model from Section 4.1 (and
Algorithm 2) of Zhihang Xu, Qifeng Liao, and Jinglai Li, *Domain-decomposed Bayesian inversion
based on local Karhunen–Loève expansions* (`arXiv:2211.04026v1`):

- the squared-exponential (Gaussian) kernel on `EuclideanSpace ℝ (Fin N_D)`, strict positive
  definiteness of its Gram matrix on distinct sensor locations, covariance-kernel validity, and
  the resulting prior GP law;
- the negative log marginal likelihood for hyperparameter estimation and its equivalence with the
  multivariate Gaussian negative log-likelihood;
- the GP posterior predictive mean and variance with observational noise, strict positive
  definiteness of the noisy covariance matrix, bridge identities to simple kriging, and the
  variance bounds `0 ≤ σ(x) ≤ k(x, x)`;
- active learning interface selection (`maxPosteriorVar`, `exists_max_gpPosteriorVar`,
  `exists_nearest_sensor`, and `maxPosteriorVar_lt_iff`) together with a concrete two-dimensional
  interface witness (`exists_gpInterface_witness`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_04026

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ## Gaussian Kernel and Prior GP Law -/

/-- Squared-exponential (Gaussian) covariance kernel with signal standard deviation `σf` and
length-scale `lf` on `EuclideanSpace ℝ (Fin N_D)`. -/
noncomputable def gpGaussianKernel {N_D : ℕ} (σf lf : ℝ)
    (x y : EuclideanSpace ℝ (Fin N_D)) : ℝ :=
  σf ^ 2 * RadialBasis.gaussianKernel (1 / (2 * lf ^ 2)) x y

/-- Unfolding identity for `gpGaussianKernel` in terms of `RadialBasis.gaussianKernel`. -/
theorem gpGaussianKernel_def {N_D : ℕ} (σf lf : ℝ) (x y : EuclideanSpace ℝ (Fin N_D)) :
    gpGaussianKernel σf lf x y =
      σf ^ 2 * RadialBasis.gaussianKernel (1 / (2 * lf ^ 2)) x y := by
  rfl

/-- Exponential formula for the squared-exponential GP kernel. -/
theorem gpGaussianKernel_eq_exp {N_D : ℕ} (σf lf : ℝ) (x y : EuclideanSpace ℝ (Fin N_D)) :
    gpGaussianKernel σf lf x y = σf ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (2 * lf ^ 2)) := by
  rw [gpGaussianKernel_def, RadialBasis.gaussianKernel_def]
  congr 2
  ring

/-- Symmetry of the squared-exponential GP kernel. -/
theorem gpGaussianKernel_symm {N_D : ℕ} (σf lf : ℝ) (x y : EuclideanSpace ℝ (Fin N_D)) :
    gpGaussianKernel σf lf x y = gpGaussianKernel σf lf y x := by
  rw [gpGaussianKernel_def, gpGaussianKernel_def, RadialBasis.gaussianKernel_symm]

/-- Diagonal value of the squared-exponential GP kernel. -/
@[simp]
theorem gpGaussianKernel_self {N_D : ℕ} (σf lf : ℝ) (x : EuclideanSpace ℝ (Fin N_D)) :
    gpGaussianKernel σf lf x x = σf ^ 2 := by
  rw [gpGaussianKernel_def, RadialBasis.gaussianKernel_self, mul_one]

/-- The Gram matrix of the squared-exponential GP kernel at distinct sensor locations is strictly
positive definite whenever `σf ≠ 0` and `lf ≠ 0`. -/
theorem posDef_gpGaussianKernelMatrix {N_D n : ℕ} {σf lf : ℝ} (hσ : σf ≠ 0) (hl : lf ≠ 0)
    {xs : Fin n → EuclideanSpace ℝ (Fin N_D)} (hxs : Function.Injective xs) :
    (Matrix.of fun i j ↦ gpGaussianKernel σf lf (xs i) (xs j)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, gpGaussianKernel_symm]
  · cases n with
    | zero =>
      exact absurd (Subsingleton.elim c 0) hc
    | succ m =>
      have ht : (0 : ℝ) < 1 / (2 * lf ^ 2) := by positivity
      have hcpd := RadialBasis.isStrictlyCPD_bot_gaussianKernel
        (V := EuclideanSpace ℝ (Fin N_D)) ht
      have hquad : 0 < ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          c i * c j * RadialBasis.gaussianKernel (1 / (2 * lf ^ 2)) (xs i) (xs j) :=
        (Matrix.isStrictlyCPD_iff.mp hcpd).2 m xs hxs c hc fun p hp ↦ by
          rw [(Submodule.mem_bot ℝ).mp hp]
          simp
      have hpos : 0 < σf ^ 2 * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          c i * c j * RadialBasis.gaussianKernel (1 / (2 * lf ^ 2)) (xs i) (xs j) :=
        mul_pos (sq_pos_of_ne_zero hσ) hquad
      convert hpos using 1
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, gpGaussianKernel_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- The squared-exponential GP kernel is a valid covariance kernel whenever `lf ≠ 0`. -/
theorem isCovarianceKernel_gpGaussianKernel {N_D : ℕ} (σf : ℝ) {lf : ℝ} (hl : lf ≠ 0) :
    ProbabilityTheory.IsCovarianceKernel (gpGaussianKernel (N_D := N_D) σf lf) := by
  by_cases hσ : σf = 0
  · have hzero : gpGaussianKernel (N_D := N_D) σf lf = fun _ _ ↦ 0 := by
      funext x y
      simp [gpGaussianKernel_def, hσ]
    rw [hzero]
    exact ProbabilityTheory.isCovarianceKernel_zero
  · rw [ProbabilityTheory.isCovarianceKernel_iff]
    intro I
    classical
    let e := (Fintype.equivFin I).symm
    have hpd := posDef_gpGaussianKernelMatrix hσ hl (Subtype.val_injective.comp e.injective)
    have hsub := hpd.posSemidef.submatrix e.symm
    convert hsub using 1
    ext i j
    simp [Matrix.submatrix_apply, e]

/-- Prior Gaussian process law for an interface function with mean function `μ` and
squared-exponential kernel hyperparameters `(σf, lf)`. -/
noncomputable def gpInterfacePriorLaw {N_D : ℕ} (μ : EuclideanSpace ℝ (Fin N_D) → ℝ)
    (σf lf : ℝ) (hl : lf ≠ 0) : Measure (EuclideanSpace ℝ (Fin N_D) → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw μ (gpGaussianKernel σf lf)
    (isCovarianceKernel_gpGaussianKernel σf hl)

/-- Unfolding identity for `gpInterfacePriorLaw`. -/
theorem gpInterfacePriorLaw_def {N_D : ℕ} (μ : EuclideanSpace ℝ (Fin N_D) → ℝ)
    (σf lf : ℝ) (hl : lf ≠ 0) :
    gpInterfacePriorLaw μ σf lf hl =
      ProbabilityTheory.gaussianProcessLaw μ (gpGaussianKernel σf lf)
        (isCovarianceKernel_gpGaussianKernel σf hl) := by
  rfl

/-- The prior GP law on interface functions is a probability measure. -/
theorem isProbabilityMeasure_gpInterfacePriorLaw {N_D : ℕ}
    (μ : EuclideanSpace ℝ (Fin N_D) → ℝ) (σf lf : ℝ) (hl : lf ≠ 0) :
    IsProbabilityMeasure (gpInterfacePriorLaw μ σf lf hl) := by
  rw [gpInterfacePriorLaw_def]
  infer_instance

/-! ## Negative Log Marginal Likelihood -/

/-- Negative log marginal likelihood for GP hyperparameter optimization given covariance matrix
`K` and observation vector `dObs`. -/
noncomputable def gpNegLogMarginalLikelihood {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (dObs : Fin n → ℝ) : ℝ :=
  (1 / 2) * Real.log K.det + (1 / 2) * (dObs ⬝ᵥ (K⁻¹ *ᵥ dObs)) +
    ((n : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Unfolding identity for `gpNegLogMarginalLikelihood`. -/
theorem gpNegLogMarginalLikelihood_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (dObs : Fin n → ℝ) :
    gpNegLogMarginalLikelihood K dObs =
      (1 / 2) * Real.log K.det + (1 / 2) * (dObs ⬝ᵥ (K⁻¹ *ᵥ dObs)) +
        ((n : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rfl

/-- Equivalence between `gpNegLogMarginalLikelihood` and the zero-mean multivariate Gaussian
negative log-likelihood `ProbabilityTheory.mvnNegLogLik`. -/
theorem gpNegLogMarginalLikelihood_eq_mvnNegLogLik {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (dObs : Fin n → ℝ) :
    gpNegLogMarginalLikelihood K dObs =
      ProbabilityTheory.mvnNegLogLik 0 K (WithLp.toLp 2 dObs) := by
  rw [gpNegLogMarginalLikelihood_def, ProbabilityTheory.mvnNegLogLik_def]
  have hinner :
      inner ℝ (WithLp.toLp 2 dObs - 0) (K⁻¹.toEuclideanLin (WithLp.toLp 2 dObs - 0)) =
        dObs ⬝ᵥ (K⁻¹ *ᵥ dObs) := by
    rw [sub_zero, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  rw [hinner, Fintype.card_fin]
  ring

/-- Lower bound on the negative log marginal likelihood when the covariance matrix `K` is
positive semidefinite. -/
theorem gpNegLogMarginalLikelihood_ge_half_log_det {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (dObs : Fin n → ℝ) :
    (1 / 2) * Real.log K.det + ((n : ℝ) / 2) * Real.log (2 * Real.pi) ≤
      gpNegLogMarginalLikelihood K dObs := by
  rw [gpNegLogMarginalLikelihood_eq_mvnNegLogLik]
  have h := ProbabilityTheory.mvnNegLogLik_ge_half_log_det 0 hK (WithLp.toLp 2 dObs)
  rw [Fintype.card_fin] at h
  linarith

/-- The zero-mean multivariate Gaussian density equals `exp (-gpNegLogMarginalLikelihood K dObs)`
when `K` is positive definite. -/
theorem multivariateGaussianPDFReal_eq_exp_neg_gpNegLogMarginalLikelihood {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (dObs : Fin n → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 K (WithLp.toLp 2 dObs) =
      Real.exp (-gpNegLogMarginalLikelihood K dObs) := by
  rw [gpNegLogMarginalLikelihood_eq_mvnNegLogLik,
    ProbabilityTheory.multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik 0 hK]

/-! ## GP Posterior Predictive Mean and Variance -/

/-- Covariance (Gram) matrix `[k(xs s, xs r)]` evaluated at sensor locations `xs`. -/
def gpCovMatrix {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun s r ↦ k (xs s) (xs r)

/-- Unfolding identity for `gpCovMatrix`. -/
theorem gpCovMatrix_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X) :
    gpCovMatrix k xs = Matrix.of fun s r ↦ k (xs s) (xs r) := by
  rfl

/-- Entrywise evaluation of `gpCovMatrix`. -/
@[simp]
theorem gpCovMatrix_apply {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (s r : Fin n) : gpCovMatrix k xs s r = k (xs s) (xs r) := by
  rfl

/-- Observation-noise regularized covariance matrix `K + σObs^2 I`. -/
def gpNoisyCovMatrix {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X) (σObs : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  gpCovMatrix k xs + σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Unfolding identity for `gpNoisyCovMatrix`. -/
theorem gpNoisyCovMatrix_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) :
    gpNoisyCovMatrix k xs σObs =
      gpCovMatrix k xs + σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- Entrywise evaluation of `gpNoisyCovMatrix`. -/
@[simp]
theorem gpNoisyCovMatrix_apply {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) (s r : Fin n) :
    gpNoisyCovMatrix k xs σObs s r =
      k (xs s) (xs r) + σObs ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) s r := by
  rfl

/-- Cross-covariance vector `k_⋆(x)` with entries `k(x, xs s)`. -/
def gpCrossCovVec {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X) (x : X) :
    Fin n → ℝ :=
  fun s ↦ k x (xs s)

/-- Unfolding identity for `gpCrossCovVec`. -/
theorem gpCrossCovVec_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X) (x : X) :
    gpCrossCovVec k xs x = fun s ↦ k x (xs s) := by
  rfl

/-- Entrywise evaluation of `gpCrossCovVec`. -/
@[simp]
theorem gpCrossCovVec_apply {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X) (x : X)
    (s : Fin n) : gpCrossCovVec k xs x s = k x (xs s) := by
  rfl

/-- GP posterior predictive mean `k_⋆^T (K + σObs^2 I)⁻¹ dObs` at test location `x`. -/
noncomputable def gpPosteriorMean {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) (dObs : Fin n → ℝ) (x : X) : ℝ :=
  gpCrossCovVec k xs x ⬝ᵥ ((gpNoisyCovMatrix k xs σObs)⁻¹ *ᵥ dObs)

/-- Unfolding identity for `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) (dObs : Fin n → ℝ) (x : X) :
    gpPosteriorMean k xs σObs dObs x =
      gpCrossCovVec k xs x ⬝ᵥ ((gpNoisyCovMatrix k xs σObs)⁻¹ *ᵥ dObs) := by
  rfl

/-- GP posterior predictive variance `k(x, x) - k_⋆^T (K + σObs^2 I)⁻¹ k_⋆` at `x`. -/
noncomputable def gpPosteriorVar {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) (x : X) : ℝ :=
  k x x - gpCrossCovVec k xs x ⬝ᵥ ((gpNoisyCovMatrix k xs σObs)⁻¹ *ᵥ gpCrossCovVec k xs x)

/-- Unfolding identity for `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) (x : X) :
    gpPosteriorVar k xs σObs x =
      k x x -
        gpCrossCovVec k xs x ⬝ᵥ ((gpNoisyCovMatrix k xs σObs)⁻¹ *ᵥ gpCrossCovVec k xs x) := by
  rfl

/-- Any finite Gram matrix of a covariance kernel is positive semidefinite. -/
theorem posSemidef_gpCovMatrix {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : ProbabilityTheory.IsCovarianceKernel k) (xs : Fin n → X) :
    (gpCovMatrix k xs).PosSemidef := by
  classical
  let I : Finset X := Finset.univ.image xs
  have hI : (Matrix.of fun a b : I ↦ k a b).PosSemidef :=
    (ProbabilityTheory.isCovarianceKernel_iff.mp hk) I
  let f : Fin n → I := fun i ↦ ⟨xs i, Finset.mem_image_of_mem xs (Finset.mem_univ i)⟩
  convert hI.submatrix f using 1
  ext s r
  simp [Matrix.submatrix_apply, f]

/-- Adding nonzero diagonal observation noise to a positive semidefinite Gram matrix yields a
strictly positive definite matrix. -/
theorem posDef_gpNoisyCovMatrix_of_posSemidef {X : Type*} {n : ℕ} {k : X → X → ℝ}
    {xs : Fin n → X} (hK : (gpCovMatrix k xs).PosSemidef) {σObs : ℝ} (hσ : σObs ≠ 0) :
    (gpNoisyCovMatrix k xs σObs).PosDef := by
  rw [gpNoisyCovMatrix_def]
  have h := ProbabilityTheory.posDef_add_add_smul_one Matrix.PosSemidef.zero hK hσ
  simpa using h

/-- The noisy covariance matrix `K + σObs^2 I` of a covariance kernel is strictly positive
definite whenever `σObs ≠ 0`. -/
theorem posDef_gpNoisyCovMatrix {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : ProbabilityTheory.IsCovarianceKernel k) (xs : Fin n → X) {σObs : ℝ}
    (hσ : σObs ≠ 0) : (gpNoisyCovMatrix k xs σObs).PosDef :=
  posDef_gpNoisyCovMatrix_of_posSemidef (posSemidef_gpCovMatrix hk xs) hσ

/-- The GP posterior predictive mean matches `ProbabilityTheory.simpleKrigingPredMean` for a
single test point with zero prior mean. -/
theorem gpPosteriorMean_eq_simpleKrigingPredMean {X : Type*} {n : ℕ} (k : X → X → ℝ)
    (xs : Fin n → X) (σObs : ℝ) (dObs : Fin n → ℝ) (x : X) :
    gpPosteriorMean k xs σObs dObs x =
      ProbabilityTheory.simpleKrigingPredMean (gpNoisyCovMatrix k xs σObs)
        (Matrix.replicateRow (Fin 1) (gpCrossCovVec k xs x)) dObs 0 0 0 := by
  rw [gpPosteriorMean_def, ProbabilityTheory.simpleKrigingPredMean_apply]
  simp [Matrix.mulVec, dotProduct]

/-- The GP posterior predictive variance matches the `(0, 0)` entry of
`ProbabilityTheory.simpleKrigingPredCov` for a single test point. -/
theorem gpPosteriorVar_eq_simpleKrigingPredCov {X : Type*} {n : ℕ} (k : X → X → ℝ)
    (xs : Fin n → X) (σObs : ℝ) (x : X) :
    gpPosteriorVar k xs σObs x =
      ProbabilityTheory.simpleKrigingPredCov
        (Matrix.of fun (_ _ : Fin 1) ↦ k x x)
        (Matrix.replicateRow (Fin 1) (gpCrossCovVec k xs x))
        (gpNoisyCovMatrix k xs σObs) 0 0 := by
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingPredCov_apply]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private theorem posSemidef_fromBlocks_smul_one_zero {n : ℕ} (σObs : ℝ) :
    (Matrix.fromBlocks (σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext a b
    cases a <;> cases b <;>
      simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      mul_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have : v (Sum.inl i) * (σObs ^ 2 * v (Sum.inl i)) = (σObs * v (Sum.inl i)) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _

/-- The GP posterior predictive variance is nonnegative for any covariance kernel and nonzero
observation noise standard deviation. -/
theorem gpPosteriorVar_nonneg {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : ProbabilityTheory.IsCovarianceKernel k) (xs : Fin n → X) {σObs : ℝ}
    (hσ : σObs ≠ 0) (x : X) : 0 ≤ gpPosteriorVar k xs σObs x := by
  rw [gpPosteriorVar_eq_simpleKrigingPredCov]
  have hpd := posDef_gpNoisyCovMatrix hk xs hσ
  let K_mn : Matrix (Fin 1) (Fin n) ℝ := Matrix.replicateRow (Fin 1) (gpCrossCovVec k xs x)
  let K_mm : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ k x x
  have hjoint : (Matrix.fromBlocks (gpCovMatrix k xs) K_mnᵀ K_mn K_mm).PosSemidef := by
    classical
    let pts : Fin n ⊕ Fin 1 → X := Sum.elim xs (fun _ ↦ x)
    let I : Finset X := Finset.univ.image pts
    have hI : (Matrix.of fun a b : I ↦ k a b).PosSemidef :=
      (ProbabilityTheory.isCovarianceKernel_iff.mp hk) I
    let f : Fin n ⊕ Fin 1 → I :=
      fun a ↦ ⟨pts a, Finset.mem_image_of_mem pts (Finset.mem_univ a)⟩
    convert hI.submatrix f using 1
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.submatrix_apply, f, pts, K_mn, K_mm, hk.symm]
  have hblock :
      (Matrix.fromBlocks (gpNoisyCovMatrix k xs σObs) K_mnᵀ K_mn K_mm).PosSemidef := by
    have heq :
        Matrix.fromBlocks (gpNoisyCovMatrix k xs σObs) K_mnᵀ K_mn K_mm =
          Matrix.fromBlocks (gpCovMatrix k xs) K_mnᵀ K_mn K_mm +
            Matrix.fromBlocks (σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
              (0 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [Matrix.fromBlocks_add, gpNoisyCovMatrix_def]
      simp
    rw [heq]
    exact hjoint.add (posSemidef_fromBlocks_smul_one_zero σObs)
  have hschur := ProbabilityTheory.posSemidef_simpleKrigingPredCov hpd hblock
  exact hschur.diag_nonneg

/-- Conditioning on observations never increases the GP variance beyond the prior variance
`k(x, x)`. -/
theorem gpPosteriorVar_le_self {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : ProbabilityTheory.IsCovarianceKernel k) (xs : Fin n → X) {σObs : ℝ}
    (hσ : σObs ≠ 0) (x : X) : gpPosteriorVar k xs σObs x ≤ k x x := by
  rw [gpPosteriorVar_eq_simpleKrigingPredCov]
  have hle := ProbabilityTheory.simpleKrigingPredCov_le
    (Matrix.of fun (_ _ : Fin 1) ↦ k x x)
    (Matrix.replicateRow (Fin 1) (gpCrossCovVec k xs x))
    (posDef_gpNoisyCovMatrix hk xs hσ).posSemidef
  have hnonneg :
      0 ≤ ((Matrix.of fun (_ _ : Fin 1) ↦ k x x) -
        ProbabilityTheory.simpleKrigingPredCov
          (Matrix.of fun (_ _ : Fin 1) ↦ k x x)
          (Matrix.replicateRow (Fin 1) (gpCrossCovVec k xs x))
          (gpNoisyCovMatrix k xs σObs)) 0 0 :=
    (Matrix.le_iff.mp hle).diag_nonneg
  simpa [sub_nonneg] using hnonneg

/-! ## Active Learning Interface Selection and Witness -/

/-- Maximum GP posterior predictive variance over a nonempty finite test set `Δ` on an
interface. -/
noncomputable def maxPosteriorVar {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) (Δ : Finset X) (hΔ : Δ.Nonempty) : ℝ :=
  Δ.sup' hΔ (gpPosteriorVar k xs σObs)

/-- Unfolding identity for `maxPosteriorVar`. -/
theorem maxPosteriorVar_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) (Δ : Finset X) (hΔ : Δ.Nonempty) :
    maxPosteriorVar k xs σObs Δ hΔ = Δ.sup' hΔ (gpPosteriorVar k xs σObs) := by
  rfl

/-- Every nonempty finite interface test set attains its maximum GP posterior variance. -/
theorem exists_max_gpPosteriorVar {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) {Δ : Finset X} (hΔ : Δ.Nonempty) :
    ∃ xBar ∈ Δ, ∀ x ∈ Δ, gpPosteriorVar k xs σObs x ≤ gpPosteriorVar k xs σObs xBar := by
  obtain ⟨xBar, hxBar, hmax⟩ := Finset.exists_mem_eq_sup' hΔ (gpPosteriorVar k xs σObs)
  exact ⟨xBar, hxBar, fun x hx ↦ hmax ▸ Finset.le_sup' (gpPosteriorVar k xs σObs) hx⟩

/-- Every nonempty finite set of candidate sensor locations contains a nearest sensor to any
target interface point `xBar`. -/
theorem exists_nearest_sensor {N_D : ℕ} {Xobs : Finset (EuclideanSpace ℝ (Fin N_D))}
    (hXobs : Xobs.Nonempty) (xBar : EuclideanSpace ℝ (Fin N_D)) :
    ∃ xStar ∈ Xobs, ∀ x ∈ Xobs, ‖xStar - xBar‖ ≤ ‖x - xBar‖ :=
  Finset.exists_min_image Xobs (fun x ↦ ‖x - xBar‖) hXobs

/-- Stopping criterion equivalence: the maximum posterior variance over `Δ` is strictly below
`δTol` if and only if every test point in `Δ` has posterior variance strictly below `δTol`. -/
theorem maxPosteriorVar_lt_iff {X : Type*} {n : ℕ} (k : X → X → ℝ) (xs : Fin n → X)
    (σObs : ℝ) {Δ : Finset X} (hΔ : Δ.Nonempty) (δTol : ℝ) :
    maxPosteriorVar k xs σObs Δ hΔ < δTol ↔
      ∀ x ∈ Δ, gpPosteriorVar k xs σObs x < δTol := by
  rw [maxPosteriorVar_def, Finset.sup'_lt_iff]

/-- Concrete two-dimensional interface witness on `{1} × [0, 1]` with a single sensor at
`(1, 1/2)`, unit hyperparameters `σf = lf = σObs = 1`, and observation `dObs = ![2]`: the
posterior variance is strictly between `0` and `k(x₀, x₀) = 1` (specifically `1/2`), and the
posterior predictive mean is nonzero (`1`). -/
theorem exists_gpInterface_witness :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 2)) (xs : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (dObs : Fin 1 → ℝ),
      x₀ 0 = 1 ∧ 0 ≤ x₀ 1 ∧ x₀ 1 ≤ 1 ∧
      gpPosteriorVar (gpGaussianKernel 1 1) xs 1 x₀ = 1 / 2 ∧
      0 < gpPosteriorVar (gpGaussianKernel 1 1) xs 1 x₀ ∧
      gpPosteriorVar (gpGaussianKernel 1 1) xs 1 x₀ < gpGaussianKernel 1 1 x₀ x₀ ∧
      gpPosteriorMean (gpGaussianKernel 1 1) xs 1 dObs x₀ = 1 ∧
      gpPosteriorMean (gpGaussianKernel 1 1) xs 1 dObs x₀ ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, (1 / 2 : ℝ)]
  let xs : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀
  let dObs : Fin 1 → ℝ := fun _ ↦ 2
  have hM : gpNoisyCovMatrix (gpGaussianKernel 1 1) xs 1 =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [xs]
    norm_num
  have hMinv : (gpNoisyCovMatrix (gpGaussianKernel 1 1) xs 1)⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hM]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    simp
  have hvar : gpPosteriorVar (gpGaussianKernel 1 1) xs 1 x₀ = 1 / 2 := by
    rw [gpPosteriorVar_def, hMinv]
    simp [xs, dotProduct, Matrix.mulVec]
    norm_num
  have hmean : gpPosteriorMean (gpGaussianKernel 1 1) xs 1 dObs x₀ = 1 := by
    rw [gpPosteriorMean_def, hMinv]
    simp [xs, dObs, dotProduct, Matrix.mulVec]
  refine ⟨x₀, xs, dObs, ?_, ?_, ?_, hvar, ?_, ?_, hmean, ?_⟩
  · simp [x₀]
  · norm_num [x₀]
  · norm_num [x₀]
  · linarith
  · rw [hvar, gpGaussianKernel_self]
    norm_num
  · rw [hmean]
    norm_num

end Papers.arxiv_2211_04026

end
