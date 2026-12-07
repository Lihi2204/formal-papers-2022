module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronaldas Paulius Lencevičius, "An Empirical
   Analysis of the Laplace and Neural Tangent Kernels", arXiv:2208.03761 (v2),
   https://arxiv.org/abs/2208.03761. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.UniversalKriging

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Regression, Gaussian Processes, and Neural Networks

This module formalizes Chapter 2 ("Regression") of Ronaldas Paulius Lencevičius,
*An Empirical Analysis of the Laplace and Neural Tangent Kernels* (`arXiv:2208.03761v2`), under
standard Lean axioms:

1. **Data Fitting Problem**:
   * Pointwise regression losses `absErrorLoss` ($|y - \hat{y}|$) and `sqErrorLoss`
     ($(y - \hat{y})^2$), nonnegativity, symmetry, and zero characterizations.
   * Empirical loss functional `empiricalLoss` ($\sum_{i=1}^n L(y_i, f(x_i))$), nonnegativity, and
     exact interpolation characterization $\sum_{i=1}^n L(y_i, f(x_i)) = 0 \iff \forall i,\,
     f(x_i) = y_i$.
   * Linear parametric model `linearModel` ($f(x) = \beta_0 + \beta^\top x$) and ordinary least
     squares objective specialization $\sum_{i=1}^n (y_i - \beta_0 - \beta^\top x_i)^2$.
   * Regularized objective `penalizedEmpiricalLoss` ($\sum_{i=1}^n L(y_i, f(x_i)) + P_\lambda(f)$),
     ridge penalty `ridgePenalty` ($\lambda \sum_{j=1}^d \beta_j^2$), and lasso penalty
     `lassoPenalty` ($\lambda \sum_{j=1}^d |\beta_j|$).
2. **Gaussian Processes**:
   * Positive definite kernel quadratic form `gpKernelQuadForm`
     ($\sum_{i=1}^n \sum_{j=1}^n c_i c_j k(x_i, x_j)$), kernel Gram matrix `gpKernelMatrix` ($K$),
     matrix quadratic form identity $\sum_i \sum_j c_i c_j k(x_i, x_j) = c^\top K c$, and positive
     definiteness predicate `IsPositiveDefiniteKernel`.
   * Equivalences between `IsPositiveDefiniteKernel`, `ProbabilityTheory.IsCovarianceKernel`, and
     `Matrix.PosSemidef`.
   * Functional Gaussian process characterization `IsGaussianProcessWithMeanCov` with mean function
     $m(x) = \mathbb{E}[f(x)]$ and covariance kernel
     $k(x, z) = \mathrm{cov}(f(x), f(z))$, proof that every Gaussian process has a positive
     definite covariance kernel, and the Kolmogorov existence theorem for Gaussian processes
     (`exists_gaussianProcess_of_isPositiveDefiniteKernel`).
   * Prior and posterior Gaussian process regression equations: block kernel matrices
     `gpTrainCovMatrix` ($K_{XX}$), `gpTestCovMatrix` ($K_{X_* X_*}$), `gpTrainTestCovMatrix`
     ($K_{X X_*}$), `gpTestTrainCovMatrix` ($K_{X_* X} = K_{X X_*}^\top$), noise-regularized
     training covariance `gpNoisyTrainMatrix` ($K_{XX} + \sigma^2 I_n$), joint prior covariance
     `gpJointPriorCovMatrix`, posterior mean vector `gpPosteriorMean` and function
     `gpPosteriorMeanFn` ($\bar{f}_* = K_{X_* X}[K_{XX} + \sigma^2 I_n]^{-1} y$), posterior
     covariance matrix `gpPosteriorCov`
     ($\mathrm{cov}(f_*) = K_{X_* X_*} - K_{X_* X}[K_{XX} + \sigma^2 I_n]^{-1} K_{X X_*}$),
     Schur-complement positive semidefiniteness of `gpPosteriorCov`, and exact noiseless
     training-point interpolation.
3. **Neural Networks**:
   * Single neuron `neuron` ($a_k = \sigma(w_k^\top x + b_k)$), multilayer perceptron layer
     parameters `MLPLayerParams`, layer forward map `mlpLayerForward`, recursive hidden-layer
     evaluation `mlpHiddenEval`, output layer `mlpOutputEval`, and full forward pass `mlpEval`.
   * Rectified linear unit activation `relu` ($\sigma(x) = \max(0, x)$) and its algebraic and
     Lipschitz properties.
   * Single-layer infinite-width Gaussian process covariance `singleLayerGPCovUnscaled`
     ($\sigma_b^2 + \sigma_w^2 H \mathbb{E}[h_j(x) h_j(z)]$) and `singleLayerGPCov`
     ($\sigma_b^2 + \omega_w^2 \mathbb{E}[h_j(x) h_j(z)]$), scaling identity under
     $\sigma_w = \omega_w H^{-1/2}$, positive definiteness preservation, and Gaussian process
     existence.

## Main declarations

* `Papers.«arxiv-2208.03761».absErrorLoss`, `Papers.«arxiv-2208.03761».sqErrorLoss`,
  `Papers.«arxiv-2208.03761».empiricalLoss`, `Papers.«arxiv-2208.03761».linearModel`,
  `Papers.«arxiv-2208.03761».penalizedEmpiricalLoss`, `Papers.«arxiv-2208.03761».ridgePenalty`,
  `Papers.«arxiv-2208.03761».lassoPenalty`.
* `Papers.«arxiv-2208.03761».gpKernelQuadForm`, `Papers.«arxiv-2208.03761».gpKernelMatrix`,
  `Papers.«arxiv-2208.03761».IsPositiveDefiniteKernel`,
  `Papers.«arxiv-2208.03761».isPositiveDefiniteKernel_iff_isCovarianceKernel`,
  `Papers.«arxiv-2208.03761».isPositiveDefiniteKernel_iff_posSemidef`.
* `Papers.«arxiv-2208.03761».IsGaussianProcessWithMeanCov`,
  `Papers.«arxiv-2208.03761».IsGaussianProcessWithMeanCov.isPositiveDefiniteKernel`,
  `Papers.«arxiv-2208.03761».exists_gaussianProcess_of_isPositiveDefiniteKernel`.
* `Papers.«arxiv-2208.03761».gpTrainCovMatrix`, `Papers.«arxiv-2208.03761».gpTestCovMatrix`,
  `Papers.«arxiv-2208.03761».gpTrainTestCovMatrix`,
  `Papers.«arxiv-2208.03761».gpTestTrainCovMatrix`,
  `Papers.«arxiv-2208.03761».gpNoisyTrainMatrix`,
  `Papers.«arxiv-2208.03761».gpJointPriorCovMatrix`,
  `Papers.«arxiv-2208.03761».gpPosteriorMean`, `Papers.«arxiv-2208.03761».gpPosteriorMeanFn`,
  `Papers.«arxiv-2208.03761».gpPosteriorCov`.
* `Papers.«arxiv-2208.03761».neuron`, `Papers.«arxiv-2208.03761».MLPLayerParams`,
  `Papers.«arxiv-2208.03761».mlpLayerForward`, `Papers.«arxiv-2208.03761».mlpHiddenEval`,
  `Papers.«arxiv-2208.03761».mlpOutputEval`, `Papers.«arxiv-2208.03761».mlpEval`,
  `Papers.«arxiv-2208.03761».relu`, `Papers.«arxiv-2208.03761».singleLayerGPCovUnscaled`,
  `Papers.«arxiv-2208.03761».singleLayerGPCov`.

## Source correspondence

* `thesis.tex`, Chapter 2 (`\label{ch:regression}`, lines 185–483):
  * Section 2.1 (`\label{sec:datafitting}`, lines 189–240):
    * Eq. `\eqref{eq:generalloss}` (lines 204–207): `absErrorLoss`, `sqErrorLoss`, `empiricalLoss`,
      `empiricalLoss_absErrorLoss_eq_zero_iff`, `empiricalLoss_sqErrorLoss_eq_zero_iff`.
    * Eq. `\eqref{eq:linearmodel}` and Eq. (2.5) (lines 211–223): `linearModel`,
      `empiricalLoss_sqErrorLoss_linearModel`.
    * Eq. `\eqref{eq:penalizedloss}` (lines 227–230): `penalizedEmpiricalLoss`, `ridgePenalty`,
      `lassoPenalty`.
  * Section 2.2 (`\label{sec:gp}`, lines 241–322):
    * Definition 2.2.1 (lines 244–249): `gpKernelQuadForm`, `gpKernelMatrix`,
      `gpKernelQuadForm_eq_dotProduct_mulVec`, `IsPositiveDefiniteKernel`,
      `isPositiveDefiniteKernel_iff_isCovarianceKernel`,
      `isPositiveDefiniteKernel_iff_posSemidef`.
    * Definition 2.2.2 (`\label{def:gp}`, lines 251–269): `IsGaussianProcessWithMeanCov`,
      `IsGaussianProcessWithMeanCov.isPositiveDefiniteKernel`.
    * Theorem 2.2.1 (lines 270–272): `exists_gaussianProcess_of_isPositiveDefiniteKernel`.
    * Eqs. `\eqref{eq:priordist}` and (2.11) (lines 277–303): `gpTrainCovMatrix`,
      `gpTestCovMatrix`, `gpTrainTestCovMatrix`, `gpTestTrainCovMatrix`, `gpNoisyTrainMatrix`,
      `gpJointPriorCovMatrix`, `IsPositiveDefiniteKernel.posDef_gpNoisyTrainMatrix`,
      `IsPositiveDefiniteKernel.posSemidef_gpJointPriorCovMatrix`.
    * Eq. `\eqref{eq:posteriordist}` (lines 313–319): `gpPosteriorMean`, `gpPosteriorMeanFn`,
      `gpPosteriorCov`, `IsPositiveDefiniteKernel.isSymm_gpPosteriorCov`,
      `IsPositiveDefiniteKernel.posSemidef_gpPosteriorCov`, `gpPosteriorMeanFn_train_zero_noise`,
      `gpPosteriorMean_train_zero_noise`.
  * Section 2.3 (`\label{sec:nn}`, lines 323–483):
    * Definition 2.3.1 (lines 328–334): `neuron`, `neuron_def`.
    * Definition 2.3.2 (`\label{def:MLP}`, lines 389–403, Eq. `\eqref{eq:neuralnet}`):
      `MLPLayerParams`, `mlpLayerForward`, `mlpLayerForward_eq_neuron`, `mlpHiddenEval`,
      `mlpOutputEval`, `mlpEval`.
    * Eq. (2.16) (lines 462–467): `relu`, `relu_of_nonneg`, `relu_of_nonpos`, `relu_nonneg`,
      `relu_idem`, `relu_smul_nonneg`, `abs_relu_sub_relu_le`, `relu_sub_relu_neg`,
      `relu_add_relu_neg`.
    * Eq. (2.17) (lines 470–480): `singleLayerGPCovUnscaled`, `singleLayerGPCov`,
      `singleLayerGPCovUnscaled_eq_singleLayerGPCov_of_rpow`,
      `singleLayerGPCovUnscaled_eq_singleLayerGPCov_of_div_sqrt`,
      `IsPositiveDefiniteKernel.singleLayerGPCov`,
      `exists_gaussianProcess_singleLayerGPCov`.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

universe u

namespace Papers.arxiv_2208_03761

/-! ### Section 2.1: Data Fitting Problem -/

section DataFitting

/-- Absolute error regression loss $L(y, \hat{y}) = |y - \hat{y}|$. -/
def absErrorLoss (y yHat : ℝ) : ℝ :=
  |y - yHat|

/-- Definitional expansion of `absErrorLoss`. -/
theorem absErrorLoss_def (y yHat : ℝ) :
    absErrorLoss y yHat = |y - yHat| := rfl

/-- The absolute error loss at identical arguments vanishes. -/
@[simp, grind =]
theorem absErrorLoss_self (y : ℝ) :
    absErrorLoss y y = 0 := by
  simp [absErrorLoss]

/-- Nonnegativity of `absErrorLoss`: $0 \le |y - \hat{y}|$. -/
theorem absErrorLoss_nonneg (y yHat : ℝ) :
    0 ≤ absErrorLoss y yHat :=
  abs_nonneg (y - yHat)

/-- Symmetry of `absErrorLoss`: $|y - \hat{y}| = |\hat{y} - y|$. -/
theorem absErrorLoss_comm (y yHat : ℝ) :
    absErrorLoss y yHat = absErrorLoss yHat y :=
  abs_sub_comm y yHat

/-- The absolute error loss vanishes if and only if $y = \hat{y}$. -/
@[simp, grind =]
theorem absErrorLoss_eq_zero {y yHat : ℝ} :
    absErrorLoss y yHat = 0 ↔ y = yHat := by
  rw [absErrorLoss_def, abs_eq_zero, sub_eq_zero]

/-- Squared error regression loss $L(y, \hat{y}) = (y - \hat{y})^2$. -/
def sqErrorLoss (y yHat : ℝ) : ℝ :=
  (y - yHat) ^ 2

/-- Definitional expansion of `sqErrorLoss`. -/
theorem sqErrorLoss_def (y yHat : ℝ) :
    sqErrorLoss y yHat = (y - yHat) ^ 2 := rfl

/-- The squared error loss at identical arguments vanishes. -/
@[simp, grind =]
theorem sqErrorLoss_self (y : ℝ) :
    sqErrorLoss y y = 0 := by
  simp [sqErrorLoss]

/-- Nonnegativity of `sqErrorLoss`: $0 \le (y - \hat{y})^2$. -/
theorem sqErrorLoss_nonneg (y yHat : ℝ) :
    0 ≤ sqErrorLoss y yHat :=
  sq_nonneg (y - yHat)

/-- Symmetry of `sqErrorLoss`: $(y - \hat{y})^2 = (\hat{y} - y)^2$. -/
theorem sqErrorLoss_comm (y yHat : ℝ) :
    sqErrorLoss y yHat = sqErrorLoss yHat y := by
  simp only [sqErrorLoss]
  ring

/-- The squared error loss vanishes if and only if $y = \hat{y}$. -/
@[simp, grind =]
theorem sqErrorLoss_eq_zero {y yHat : ℝ} :
    sqErrorLoss y yHat = 0 ↔ y = yHat := by
  rw [sqErrorLoss_def, sq_eq_zero_iff, sub_eq_zero]

/-- The squared error loss is the square of the absolute error loss. -/
theorem sqErrorLoss_eq_absErrorLoss_sq (y yHat : ℝ) :
    sqErrorLoss y yHat = (absErrorLoss y yHat) ^ 2 :=
  (sq_abs (y - yHat)).symm

/-- Empirical loss functional $\sum_{i=1}^n L(y_i, f(x_i))$ over a finite training set
$\{(x_i, y_i)\}_{i \in n}$. -/
def empiricalLoss {n : Type*} [Fintype n] {X : Type*}
    (L : ℝ → ℝ → ℝ) (x : n → X) (y : n → ℝ) (f : X → ℝ) : ℝ :=
  ∑ i : n, L (y i) (f (x i))

/-- Definitional expansion of `empiricalLoss`. -/
theorem empiricalLoss_def {n : Type*} [Fintype n] {X : Type*}
    (L : ℝ → ℝ → ℝ) (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    empiricalLoss L x y f = ∑ i : n, L (y i) (f (x i)) := rfl

/-- If the pointwise loss $L$ is everywhere nonnegative, then `empiricalLoss L x y f` is
nonnegative. -/
theorem empiricalLoss_nonneg {n : Type*} [Fintype n] {X : Type*} {L : ℝ → ℝ → ℝ}
    (hL : ∀ a b, 0 ≤ L a b) (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    0 ≤ empiricalLoss L x y f :=
  Finset.sum_nonneg fun i _ ↦ hL (y i) (f (x i))

/-- Nonnegativity of the empirical absolute error loss. -/
theorem empiricalLoss_absErrorLoss_nonneg {n : Type*} [Fintype n] {X : Type*}
    (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    0 ≤ empiricalLoss absErrorLoss x y f :=
  empiricalLoss_nonneg absErrorLoss_nonneg x y f

/-- Nonnegativity of the empirical squared error loss. -/
theorem empiricalLoss_sqErrorLoss_nonneg {n : Type*} [Fintype n] {X : Type*}
    (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    0 ≤ empiricalLoss sqErrorLoss x y f :=
  empiricalLoss_nonneg sqErrorLoss_nonneg x y f

/-- The empirical absolute error loss vanishes if and only if $f$ interpolates every training pair:
$\forall i,\, f(x_i) = y_i$. -/
@[simp, grind =]
theorem empiricalLoss_absErrorLoss_eq_zero_iff {n : Type*} [Fintype n] {X : Type*}
    (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    empiricalLoss absErrorLoss x y f = 0 ↔ ∀ i, f (x i) = y i := by
  rw [empiricalLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ absErrorLoss_nonneg (y i) (f (x i)))]
  simp only [Finset.mem_univ, absErrorLoss_eq_zero, true_implies]
  exact forall_congr' fun _ ↦ eq_comm

/-- The empirical squared error loss vanishes if and only if $f$ interpolates every training pair:
$\forall i,\, f(x_i) = y_i$. -/
@[simp, grind =]
theorem empiricalLoss_sqErrorLoss_eq_zero_iff {n : Type*} [Fintype n] {X : Type*}
    (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    empiricalLoss sqErrorLoss x y f = 0 ↔ ∀ i, f (x i) = y i := by
  rw [empiricalLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sqErrorLoss_nonneg (y i) (f (x i)))]
  simp only [Finset.mem_univ, sqErrorLoss_eq_zero, true_implies]
  exact forall_congr' fun _ ↦ eq_comm

/-- Linear parametric regression model $f(x) = \beta_0 + \beta^\top x$. -/
def linearModel {d : Type*} [Fintype d] (β₀ : ℝ) (β x : d → ℝ) : ℝ :=
  β₀ + dotProduct β x

/-- Definitional expansion of `linearModel`. -/
theorem linearModel_def {d : Type*} [Fintype d] (β₀ : ℝ) (β x : d → ℝ) :
    linearModel β₀ β x = β₀ + dotProduct β x := rfl

/-- Evaluation of `linearModel` at the zero input vector $x = 0$ yields the intercept $\beta_0$. -/
@[simp, grind =]
theorem linearModel_zero_right {d : Type*} [Fintype d] (β₀ : ℝ) (β : d → ℝ) :
    linearModel β₀ β 0 = β₀ := by
  simp [linearModel]

/-- Evaluation of `linearModel` at zero slope vector $\beta = 0$ yields the intercept $\beta_0$. -/
@[simp, grind =]
theorem linearModel_zero_left {d : Type*} [Fintype d] (β₀ : ℝ) (x : d → ℝ) :
    linearModel β₀ 0 x = β₀ := by
  simp [linearModel]

/-- Empirical squared error loss for the linear parametric model reduces to the residual sum of
squares $\sum_{i=1}^n (y_i - \beta_0 - \beta^\top x_i)^2$. -/
theorem empiricalLoss_sqErrorLoss_linearModel {n d : Type*} [Fintype n] [Fintype d]
    (x : n → d → ℝ) (y : n → ℝ) (β₀ : ℝ) (β : d → ℝ) :
    empiricalLoss sqErrorLoss x y (linearModel β₀ β) =
      ∑ i : n, (y i - β₀ - dotProduct β (x i)) ^ 2 := by
  simp only [empiricalLoss, sqErrorLoss, linearModel, sub_add_eq_sub_sub]

/-- Penalized empirical loss objective $\sum_{i=1}^n L(y_i, f(x_i)) + P(f)$. -/
def penalizedEmpiricalLoss {n : Type*} [Fintype n] {X : Type*}
    (L : ℝ → ℝ → ℝ) (P : (X → ℝ) → ℝ) (x : n → X) (y : n → ℝ) (f : X → ℝ) : ℝ :=
  empiricalLoss L x y f + P f

/-- Definitional expansion of `penalizedEmpiricalLoss`. -/
theorem penalizedEmpiricalLoss_def {n : Type*} [Fintype n] {X : Type*}
    (L : ℝ → ℝ → ℝ) (P : (X → ℝ) → ℝ) (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    penalizedEmpiricalLoss L P x y f = empiricalLoss L x y f + P f := rfl

/-- With zero penalty $P = 0$, `penalizedEmpiricalLoss` reduces to `empiricalLoss`. -/
@[simp, grind =]
theorem penalizedEmpiricalLoss_zero_penalty {n : Type*} [Fintype n] {X : Type*}
    (L : ℝ → ℝ → ℝ) (x : n → X) (y : n → ℝ) (f : X → ℝ) :
    penalizedEmpiricalLoss L (fun _ ↦ 0) x y f = empiricalLoss L x y f := by
  simp [penalizedEmpiricalLoss]

/-- Ridge ($L_2$) regularization penalty $P_\lambda(\beta) = \lambda \sum_{j=1}^d \beta_j^2$. -/
def ridgePenalty {d : Type*} [Fintype d] (lam : ℝ) (β : d → ℝ) : ℝ :=
  lam * ∑ j : d, (β j) ^ 2

/-- Definitional expansion of `ridgePenalty`. -/
theorem ridgePenalty_def {d : Type*} [Fintype d] (lam : ℝ) (β : d → ℝ) :
    ridgePenalty lam β = lam * ∑ j : d, (β j) ^ 2 := rfl

/-- The ridge penalty vanishes when $\lambda = 0$. -/
@[simp, grind =]
theorem ridgePenalty_zero_left {d : Type*} [Fintype d] (β : d → ℝ) :
    ridgePenalty 0 β = 0 := by
  simp [ridgePenalty]

/-- The ridge penalty vanishes when $\beta = 0$. -/
@[simp, grind =]
theorem ridgePenalty_zero_right {d : Type*} [Fintype d] (lam : ℝ) :
    ridgePenalty lam (0 : d → ℝ) = 0 := by
  simp [ridgePenalty]

/-- Nonnegativity of `ridgePenalty` for $\lambda \ge 0$. -/
theorem ridgePenalty_nonneg {d : Type*} [Fintype d] {lam : ℝ} (hlam : 0 ≤ lam) (β : d → ℝ) :
    0 ≤ ridgePenalty lam β :=
  mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ sq_nonneg (β j))

/-- For $\lambda > 0$, the ridge penalty vanishes if and only if $\beta = 0$. -/
theorem ridgePenalty_eq_zero_iff {d : Type*} [Fintype d] {lam : ℝ} (hlam : 0 < lam) (β : d → ℝ) :
    ridgePenalty lam β = 0 ↔ β = 0 := by
  rw [ridgePenalty_def, mul_eq_zero, or_iff_right hlam.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (β j))]
  simp [funext_iff]

/-- Lasso ($L_1$) regularization penalty $P_\lambda(\beta) = \lambda \sum_{j=1}^d |\beta_j|$. -/
def lassoPenalty {d : Type*} [Fintype d] (lam : ℝ) (β : d → ℝ) : ℝ :=
  lam * ∑ j : d, |β j|

/-- Definitional expansion of `lassoPenalty`. -/
theorem lassoPenalty_def {d : Type*} [Fintype d] (lam : ℝ) (β : d → ℝ) :
    lassoPenalty lam β = lam * ∑ j : d, |β j| := rfl

/-- The lasso penalty vanishes when $\lambda = 0$. -/
@[simp, grind =]
theorem lassoPenalty_zero_left {d : Type*} [Fintype d] (β : d → ℝ) :
    lassoPenalty 0 β = 0 := by
  simp [lassoPenalty]

/-- The lasso penalty vanishes when $\beta = 0$. -/
@[simp, grind =]
theorem lassoPenalty_zero_right {d : Type*} [Fintype d] (lam : ℝ) :
    lassoPenalty lam (0 : d → ℝ) = 0 := by
  simp [lassoPenalty]

/-- Nonnegativity of `lassoPenalty` for $\lambda \ge 0$. -/
theorem lassoPenalty_nonneg {d : Type*} [Fintype d] {lam : ℝ} (hlam : 0 ≤ lam) (β : d → ℝ) :
    0 ≤ lassoPenalty lam β :=
  mul_nonneg hlam (Finset.sum_nonneg fun j _ ↦ abs_nonneg (β j))

/-- For $\lambda > 0$, the lasso penalty vanishes if and only if $\beta = 0$. -/
theorem lassoPenalty_eq_zero_iff {d : Type*} [Fintype d] {lam : ℝ} (hlam : 0 < lam) (β : d → ℝ) :
    lassoPenalty lam β = 0 ↔ β = 0 := by
  rw [lassoPenalty_def, mul_eq_zero, or_iff_right hlam.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (β j))]
  simp [funext_iff]

end DataFitting

/-! ### Section 2.2: Gaussian Processes -/

section GaussianProcesses

/-- Kernel quadratic form $\sum_{i=1}^n \sum_{j=1}^n c_i c_j k(x_i, x_j)$ for a kernel
$k : X \times X \to \mathbb{R}$, evaluation points $x : n \to X$, and weights
$c : n \to \mathbb{R}$. -/
def gpKernelQuadForm {n : Type*} [Fintype n] {X : Type*}
    (k : X → X → ℝ) (x : n → X) (c : n → ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, c i * c j * k (x i) (x j)

/-- Definitional expansion of `gpKernelQuadForm`. -/
theorem gpKernelQuadForm_def {n : Type*} [Fintype n] {X : Type*}
    (k : X → X → ℝ) (x : n → X) (c : n → ℝ) :
    gpKernelQuadForm k x c = ∑ i : n, ∑ j : n, c i * c j * k (x i) (x j) := rfl

/-- The kernel quadratic form vanishes at the zero weight vector $c = 0$. -/
@[simp, grind =]
theorem gpKernelQuadForm_zero_right {n : Type*} [Fintype n] {X : Type*}
    (k : X → X → ℝ) (x : n → X) :
    gpKernelQuadForm k x 0 = 0 := by
  simp [gpKernelQuadForm]

/-- Pairwise kernel Gram matrix $K_{i, j} = k(x_i, x_j)$ on an index type $n$. -/
def gpKernelMatrix {n : Type*} {X : Type*} (k : X → X → ℝ) (x : n → X) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

/-- Definitional expansion of `gpKernelMatrix`. -/
theorem gpKernelMatrix_def {n : Type*} {X : Type*} (k : X → X → ℝ) (x : n → X) :
    gpKernelMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := rfl

/-- Entrywise evaluation of `gpKernelMatrix`. -/
@[simp, grind =]
theorem gpKernelMatrix_apply {n : Type*} {X : Type*}
    (k : X → X → ℝ) (x : n → X) (i j : n) :
    gpKernelMatrix k x i j = k (x i) (x j) := rfl

/-- Matrix-vector quadratic form identity:
$\sum_{i=1}^n \sum_{j=1}^n c_i c_j k(x_i, x_j) = c^\top K c$. -/
theorem gpKernelQuadForm_eq_dotProduct_mulVec {n : Type*} [Fintype n] {X : Type*}
    (k : X → X → ℝ) (x : n → X) (c : n → ℝ) :
    gpKernelQuadForm k x c = dotProduct c (gpKernelMatrix k x *ᵥ c) := by
  simp only [gpKernelQuadForm, gpKernelMatrix, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A function $k : X \times X \to \mathbb{R}$ is a **positive definite function** (or positive
definite covariance kernel) if it is symmetric ($k(x, z) = k(z, x)$) and for every
$n \in \mathbb{N}$, inputs $x_1, \dots, x_n \in X$, and constants $c_1, \dots, c_n \in \mathbb{R}$,
$\sum_{i=1}^n \sum_{j=1}^n c_i c_j k(x_i, x_j) \ge 0$. -/
def IsPositiveDefiniteKernel {X : Type*} (k : X → X → ℝ) : Prop :=
  (∀ x z, k x z = k z x) ∧
    ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ gpKernelQuadForm k x c

/-- Definitional expansion of `IsPositiveDefiniteKernel`. -/
theorem isPositiveDefiniteKernel_def {X : Type*} (k : X → X → ℝ) :
    IsPositiveDefiniteKernel k =
      ((∀ x z, k x z = k z x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ gpKernelQuadForm k x c) := rfl

namespace IsPositiveDefiniteKernel

/-- Symmetry of a positive definite kernel: $k(x, z) = k(z, x)$. -/
theorem symm {X : Type*} {k : X → X → ℝ} (hk : IsPositiveDefiniteKernel k) (x z : X) :
    k x z = k z x :=
  hk.1 x z

/-- For any finite index type $n$, a positive definite kernel has nonnegative quadratic form
$\sum_{i \in n} \sum_{j \in n} c_i c_j k(x_i, x_j) \ge 0$. -/
theorem gpKernelQuadForm_nonneg {n : Type*} [Fintype n] {X : Type*} {k : X → X → ℝ}
    (hk : IsPositiveDefiniteKernel k) (x : n → X) (c : n → ℝ) :
    0 ≤ gpKernelQuadForm k x c := by
  let e := Fintype.equivFin n
  have heq : gpKernelQuadForm k x c =
      gpKernelQuadForm k (x ∘ e.symm) (c ∘ e.symm) := by
    simp only [gpKernelQuadForm, Function.comp_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
  rw [heq]
  exact hk.2 (Fintype.card n) (x ∘ e.symm) (c ∘ e.symm)

/-- For any index type $n$ and points $x : n \to X$, the kernel Gram matrix
`gpKernelMatrix k x` is symmetric. -/
theorem isSymm_gpKernelMatrix {n : Type*} {X : Type*} {k : X → X → ℝ}
    (hk : IsPositiveDefiniteKernel k) (x : n → X) :
    (gpKernelMatrix k x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ hk.symm (x j) (x i)

/-- For any finite index type $n$ and points $x : n \to X$, the kernel Gram matrix
`gpKernelMatrix k x` is positive semidefinite. -/
theorem posSemidef_gpKernelMatrix {n : Type*} [Finite n] {X : Type*} {k : X → X → ℝ}
    (hk : IsPositiveDefiniteKernel k) (x : n → X) :
    (gpKernelMatrix k x).PosSemidef := by
  cases nonempty_fintype n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simpa using hk.symm (x j) (x i)) fun c ↦ ?_
  rw [star_trivial, ← gpKernelQuadForm_eq_dotProduct_mulVec]
  exact hk.gpKernelQuadForm_nonneg x c

end IsPositiveDefiniteKernel

/-- Equivalence between `IsPositiveDefiniteKernel k` and
`ProbabilityTheory.IsCovarianceKernel k`. -/
theorem isPositiveDefiniteKernel_iff_isCovarianceKernel {X : Type*} {k : X → X → ℝ} :
    IsPositiveDefiniteKernel k ↔ ProbabilityTheory.IsCovarianceKernel k := by
  refine ⟨fun hk I ↦ hk.posSemidef_gpKernelMatrix Subtype.val, fun hk ↦ ⟨hk.symm, fun n x c ↦ ?_⟩⟩
  rw [gpKernelQuadForm_eq_dotProduct_mulVec]
  have hps : (gpKernelMatrix k x).PosSemidef := by
    classical
    exact (hk (Finset.univ.image x)).submatrix
      fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  simpa using hps.dotProduct_mulVec_nonneg c

/-- On a finite domain $X$, `IsPositiveDefiniteKernel k` is equivalent to `Matrix.PosSemidef k`. -/
theorem isPositiveDefiniteKernel_iff_posSemidef {X : Type*} [Finite X] {k : X → X → ℝ} :
    IsPositiveDefiniteKernel k ↔ Matrix.PosSemidef k := by
  refine ⟨fun hk ↦ hk.posSemidef_gpKernelMatrix id, fun hk ↦ ?_⟩
  refine ⟨fun x z ↦ by simpa using hk.isHermitian.apply z x, fun n x c ↦ ?_⟩
  rw [gpKernelQuadForm_eq_dotProduct_mulVec]
  have hsub : (gpKernelMatrix k x).PosSemidef := hk.submatrix x
  simpa using hsub.dotProduct_mulVec_nonneg c

/-- Every positive definite kernel has nonnegative diagonal values: $0 \le k(x, x)$. -/
theorem IsPositiveDefiniteKernel.diag_nonneg {X : Type*} {k : X → X → ℝ}
    (hk : IsPositiveDefiniteKernel k) (x : X) :
    0 ≤ k x x :=
  (isPositiveDefiniteKernel_iff_isCovarianceKernel.mp hk).diag_nonneg x

/-- A real-valued stochastic process $f : X \to \Omega \to \mathbb{R}$ on a probability space
$(\Omega, P)$ is a **Gaussian process with mean function $m : X \to \mathbb{R}$ and covariance
function $k : X \times X \to \mathbb{R}$** ($f(x) \sim \mathcal{GP}(m(x), k(x, z))$) if $f$ is a
Gaussian process (`ProbabilityTheory.IsGaussianProcess f P`), $\mathbb{E}[f(x)] = m(x)$ for all
$x \in X$, and $\mathrm{cov}(f(x), f(z)) = k(x, z)$ for all $x, z \in X$. -/
def IsGaussianProcessWithMeanCov {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : X → Ω → ℝ) (m : X → ℝ) (k : X → X → ℝ) : Prop :=
  IsGaussianProcess f P ∧
    (∀ x, ∫ ω, f x ω ∂P = m x) ∧
    (∀ x z, cov[f x, f z; P] = k x z)

/-- Definitional expansion of `IsGaussianProcessWithMeanCov`. -/
theorem isGaussianProcessWithMeanCov_def {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : X → Ω → ℝ) (m : X → ℝ) (k : X → X → ℝ) :
    IsGaussianProcessWithMeanCov P f m k =
      (IsGaussianProcess f P ∧
        (∀ x, ∫ ω, f x ω ∂P = m x) ∧
        (∀ x z, cov[f x, f z; P] = k x z)) := rfl

/-- If $f$ is a Gaussian process with mean function $m$ and covariance function $k$, then $k$ is a
positive definite kernel. -/
theorem IsGaussianProcessWithMeanCov.isPositiveDefiniteKernel {X Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : X → Ω → ℝ} {m : X → ℝ} {k : X → X → ℝ}
    (hf : IsGaussianProcessWithMeanCov P f m k) :
    IsPositiveDefiniteKernel k := by
  rcases hf with ⟨hgp, _, hcov⟩
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  rw [isPositiveDefiniteKernel_iff_isCovarianceKernel]
  have hkeq : k = fun x z ↦ cov[f x, f z; P] := by
    ext x z
    exact (hcov x z).symm
  rw [hkeq]
  exact isCovarianceKernel_covariance P fun x ↦ (hgp.hasGaussianLaw_eval x).memLp_two

/-- **Kolmogorov Existence Theorem for Gaussian Processes**: for any index set $X$, mean function
$m : X \to \mathbb{R}$, and positive definite kernel $k : X \times X \to \mathbb{R}$, there exists
a probability space $(\Omega, P)$ and a stochastic process $f : X \to \Omega \to \mathbb{R}$ such
that $f \sim \mathcal{GP}(m, k)$. -/
theorem exists_gaussianProcess_of_isPositiveDefiniteKernel {X : Type u}
    (m : X → ℝ) {k : X → X → ℝ} (hk : IsPositiveDefiniteKernel k) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (f : X → Ω → ℝ),
      IsGaussianProcessWithMeanCov P f m k := by
  have hK : IsCovarianceKernel k := isPositiveDefiniteKernel_iff_isCovarianceKernel.mp hk
  exact ⟨X → ℝ, inferInstance, gaussianProcessLaw m k hK, inferInstance, fun x ω ↦ ω x,
    isGaussianProcess_eval_gaussianProcessLaw m k hK,
    integral_eval_gaussianProcessLaw m k hK,
    covariance_eval_gaussianProcessLaw m k hK⟩

/-! #### Gaussian Process Prior and Posterior Regression Equations -/

/-- Training covariance matrix $K_{XX} = [k(x_i, x_j)]_{i, j \in n}$. -/
def gpTrainCovMatrix {n X : Type*} (k : X → X → ℝ) (x : n → X) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ k (x i) (x j)

/-- Definitional expansion of `gpTrainCovMatrix`. -/
theorem gpTrainCovMatrix_def {n X : Type*} (k : X → X → ℝ) (x : n → X) :
    gpTrainCovMatrix k x = Matrix.of fun i j ↦ k (x i) (x j) := rfl

/-- Entrywise evaluation of `gpTrainCovMatrix`. -/
@[simp, grind =]
theorem gpTrainCovMatrix_apply {n X : Type*} (k : X → X → ℝ) (x : n → X) (i j : n) :
    gpTrainCovMatrix k x i j = k (x i) (x j) := rfl

/-- Test covariance matrix $K_{X_* X_*} = [k(x_{* i}, x_{* j})]_{i, j \in m}$. -/
def gpTestCovMatrix {m X : Type*} (k : X → X → ℝ) (xStar : m → X) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ k (xStar i) (xStar j)

/-- Definitional expansion of `gpTestCovMatrix`. -/
theorem gpTestCovMatrix_def {m X : Type*} (k : X → X → ℝ) (xStar : m → X) :
    gpTestCovMatrix k xStar = Matrix.of fun i j ↦ k (xStar i) (xStar j) := rfl

/-- Entrywise evaluation of `gpTestCovMatrix`. -/
@[simp, grind =]
theorem gpTestCovMatrix_apply {m X : Type*} (k : X → X → ℝ) (xStar : m → X) (i j : m) :
    gpTestCovMatrix k xStar i j = k (xStar i) (xStar j) := rfl

/-- Training-to-test cross-covariance matrix $K_{X X_*} = [k(x_i, x_{* j})]_{i \in n, j \in m}$. -/
def gpTrainTestCovMatrix {n m X : Type*} (k : X → X → ℝ) (x : n → X) (xStar : m → X) :
    Matrix n m ℝ :=
  Matrix.of fun i j ↦ k (x i) (xStar j)

/-- Definitional expansion of `gpTrainTestCovMatrix`. -/
theorem gpTrainTestCovMatrix_def {n m X : Type*} (k : X → X → ℝ) (x : n → X) (xStar : m → X) :
    gpTrainTestCovMatrix k x xStar = Matrix.of fun i j ↦ k (x i) (xStar j) := rfl

/-- Entrywise evaluation of `gpTrainTestCovMatrix`. -/
@[simp, grind =]
theorem gpTrainTestCovMatrix_apply {n m X : Type*}
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (i : n) (j : m) :
    gpTrainTestCovMatrix k x xStar i j = k (x i) (xStar j) := rfl

/-- Test-to-training cross-covariance matrix $K_{X_* X} = K_{X X_*}^\top$. -/
def gpTestTrainCovMatrix {n m X : Type*} (k : X → X → ℝ) (x : n → X) (xStar : m → X) :
    Matrix m n ℝ :=
  (gpTrainTestCovMatrix k x xStar)ᵀ

/-- Definitional expansion of `gpTestTrainCovMatrix`. -/
theorem gpTestTrainCovMatrix_def {n m X : Type*} (k : X → X → ℝ) (x : n → X) (xStar : m → X) :
    gpTestTrainCovMatrix k x xStar = (gpTrainTestCovMatrix k x xStar)ᵀ := rfl

/-- Entrywise evaluation of `gpTestTrainCovMatrix`: $(K_{X_* X})_{i, j} = k(x_j, x_{* i})$. -/
@[simp, grind =]
theorem gpTestTrainCovMatrix_apply {n m X : Type*}
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (i : m) (j : n) :
    gpTestTrainCovMatrix k x xStar i j = k (x j) (xStar i) := rfl

/-- When $k$ is symmetric, $(K_{X_* X})_{i, j} = k(x_{* i}, x_j)$. -/
theorem gpTestTrainCovMatrix_apply_of_symm {n m X : Type*}
    {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a) (x : n → X) (xStar : m → X) (i : m) (j : n) :
    gpTestTrainCovMatrix k x xStar i j = k (xStar i) (x j) :=
  hk (x j) (xStar i)

/-- Noise-regularized training covariance matrix $K_{XX} + \sigma^2 I_n$. -/
def gpNoisyTrainMatrix {n X : Type*} [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) : Matrix n n ℝ :=
  gpTrainCovMatrix k x + σSq • (1 : Matrix n n ℝ)

/-- Definitional expansion of `gpNoisyTrainMatrix`. -/
theorem gpNoisyTrainMatrix_def {n X : Type*} [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) :
    gpNoisyTrainMatrix k x σSq = gpTrainCovMatrix k x + σSq • (1 : Matrix n n ℝ) := rfl

/-- Identification of `gpNoisyTrainMatrix` with `ProbabilityTheory.nuggetMatrix`. -/
theorem gpNoisyTrainMatrix_eq_nuggetMatrix {n X : Type*} [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) :
    gpNoisyTrainMatrix k x σSq = ProbabilityTheory.nuggetMatrix (gpTrainCovMatrix k x) σSq := rfl

/-- At zero noise variance $\sigma^2 = 0$, `gpNoisyTrainMatrix` reduces to `gpTrainCovMatrix`. -/
@[simp, grind =]
theorem gpNoisyTrainMatrix_zero {n X : Type*} [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) :
    gpNoisyTrainMatrix k x 0 = gpTrainCovMatrix k x := by
  simp [gpNoisyTrainMatrix]

/-- For a positive definite kernel $k$ and strictly positive noise variance $\sigma^2 > 0$, the
regularized training matrix $K_{XX} + \sigma^2 I_n$ is strictly positive definite. -/
theorem IsPositiveDefiniteKernel.posDef_gpNoisyTrainMatrix {n X : Type*} [Finite n] [DecidableEq n]
    {k : X → X → ℝ} (hk : IsPositiveDefiniteKernel k) (x : n → X) {σSq : ℝ} (hσ : 0 < σSq) :
    (gpNoisyTrainMatrix k x σSq).PosDef :=
  ProbabilityTheory.posDef_nuggetMatrix_of_posSemidef (hk.posSemidef_gpKernelMatrix x) hσ

/-- For a positive definite kernel $k$ and nonnegative noise variance $\sigma^2 \ge 0$, the
regularized training matrix $K_{XX} + \sigma^2 I_n$ is positive semidefinite. -/
theorem IsPositiveDefiniteKernel.posSemidef_gpNoisyTrainMatrix {n X : Type*}
    [Finite n] [DecidableEq n]
    {k : X → X → ℝ} (hk : IsPositiveDefiniteKernel k) (x : n → X) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (gpNoisyTrainMatrix k x σSq).PosSemidef := by
  rw [gpNoisyTrainMatrix_def, Matrix.smul_one_eq_diagonal]
  exact (hk.posSemidef_gpKernelMatrix x).add (.diagonal fun _ ↦ hσ)

/-- Joint prior covariance block matrix
$\begin{bmatrix} K_{XX} + \sigma^2 I_n & K_{X X_*} \\ K_{X_* X} & K_{X_* X_*} \end{bmatrix}$
of the noisy training observations $y$ and noiseless test outputs $f_*$. -/
def gpJointPriorCovMatrix {n m X : Type*} [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (σSq : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (gpNoisyTrainMatrix k x σSq) (gpTrainTestCovMatrix k x xStar)
    (gpTestTrainCovMatrix k x xStar) (gpTestCovMatrix k xStar)

/-- Definitional expansion of `gpJointPriorCovMatrix`. -/
theorem gpJointPriorCovMatrix_def {n m X : Type*} [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (σSq : ℝ) :
    gpJointPriorCovMatrix k x xStar σSq =
      Matrix.fromBlocks (gpNoisyTrainMatrix k x σSq) (gpTrainTestCovMatrix k x xStar)
        (gpTestTrainCovMatrix k x xStar) (gpTestCovMatrix k xStar) := rfl

/-- For a positive definite kernel $k$ and nonnegative noise variance $\sigma^2 \ge 0$, the joint
prior covariance block matrix `gpJointPriorCovMatrix k x xStar σSq` is positive semidefinite. -/
theorem IsPositiveDefiniteKernel.posSemidef_gpJointPriorCovMatrix {n m X : Type*}
    [Finite n] [DecidableEq n] [Finite m]
    {k : X → X → ℝ} (hk : IsPositiveDefiniteKernel k) (x : n → X) (xStar : m → X)
    {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (gpJointPriorCovMatrix k x xStar σSq).PosSemidef := by
  classical
  have hdecomp : gpJointPriorCovMatrix k x xStar σSq =
      gpKernelMatrix k (Sum.elim x xStar) +
        Matrix.diagonal (Sum.elim (fun _ : n ↦ σSq) (fun _ : m ↦ (0 : ℝ))) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;>
        simp [hij, gpJointPriorCovMatrix, gpNoisyTrainMatrix, gpTrainCovMatrix, gpKernelMatrix]
    · simp [gpJointPriorCovMatrix, gpTrainTestCovMatrix, gpKernelMatrix]
    · simp only [Matrix.add_apply, gpKernelMatrix_apply, Sum.elim_inr, Sum.elim_inl, ne_eq,
        reduceCtorEq, not_false_eq_true, diagonal_apply_ne, add_zero]
      exact hk.symm (x j) (xStar i)
    · by_cases hij : i = j <;>
        simp [hij, gpJointPriorCovMatrix, gpTestCovMatrix, gpKernelMatrix]
  rw [hdecomp]
  refine (hk.posSemidef_gpKernelMatrix (Sum.elim x xStar)).add (Matrix.PosSemidef.diagonal ?_)
  rintro (i | j)
  · exact hσ
  · exact le_rfl

/-- Gaussian process posterior predictive mean vector
$\bar{f}_* = K_{X_* X} [K_{XX} + \sigma^2 I_n]^{-1} y \in \mathbb{R}^m$. -/
noncomputable def gpPosteriorMean {n m X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (σSq : ℝ) (y : n → ℝ) : m → ℝ :=
  gpTestTrainCovMatrix k x xStar *ᵥ ((gpNoisyTrainMatrix k x σSq)⁻¹ *ᵥ y)

/-- Definitional expansion of `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {n m X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (σSq : ℝ) (y : n → ℝ) :
    gpPosteriorMean k x xStar σSq y =
      gpTestTrainCovMatrix k x xStar *ᵥ ((gpNoisyTrainMatrix k x σSq)⁻¹ *ᵥ y) := rfl

/-- The GP posterior predictive mean vector vanishes at the zero response vector $y = 0$. -/
@[simp, grind =]
theorem gpPosteriorMean_zero {n m X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (σSq : ℝ) :
    gpPosteriorMean k x xStar σSq 0 = 0 := by
  simp [gpPosteriorMean]

/-- Pointwise Gaussian process posterior predictive mean function
$\bar{f}(z) = \sum_{i=1}^n k(z, x_i) ([K_{XX} + \sigma^2 I_n]^{-1} y)_i$. -/
noncomputable def gpPosteriorMeanFn {n X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) (y : n → ℝ) (z : X) : ℝ :=
  ∑ i : n, k z (x i) * ((gpNoisyTrainMatrix k x σSq)⁻¹ *ᵥ y) i

/-- Definitional expansion of `gpPosteriorMeanFn`. -/
theorem gpPosteriorMeanFn_def {n X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) (y : n → ℝ) (z : X) :
    gpPosteriorMeanFn k x σSq y z =
      ∑ i : n, k z (x i) * ((gpNoisyTrainMatrix k x σSq)⁻¹ *ᵥ y) i := rfl

/-- The pointwise GP posterior mean function vanishes at the zero response vector $y = 0$. -/
@[simp, grind =]
theorem gpPosteriorMeanFn_zero {n X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (σSq : ℝ) (z : X) :
    gpPosteriorMeanFn k x σSq 0 z = 0 := by
  simp [gpPosteriorMeanFn]

/-- When $k$ is symmetric, coordinate $j$ of `gpPosteriorMean k x xStar σSq y` coincides with
`gpPosteriorMeanFn k x σSq y (xStar j)`. -/
theorem gpPosteriorMean_apply_of_symm {n m X : Type*} [Fintype n] [DecidableEq n]
    {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a)
    (x : n → X) (xStar : m → X) (σSq : ℝ) (y : n → ℝ) (j : m) :
    gpPosteriorMean k x xStar σSq y j = gpPosteriorMeanFn k x σSq y (xStar j) := by
  simp only [gpPosteriorMean, gpPosteriorMeanFn, Matrix.mulVec, dotProduct,
    gpTestTrainCovMatrix_apply_of_symm hk]

/-- Exact noiseless interpolation: when $\sigma^2 = 0$ and the training kernel matrix $K_{XX}$ has
nonzero determinant, the GP posterior mean function reproduces every training label:
$\bar{f}(x_i) = y_i$. -/
theorem gpPosteriorMeanFn_train_zero_noise {n X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (hdet : (gpTrainCovMatrix k x).det ≠ 0) (y : n → ℝ) (i : n) :
    gpPosteriorMeanFn k x 0 y (x i) = y i := by
  change (gpTrainCovMatrix k x *ᵥ ((gpNoisyTrainMatrix k x 0)⁻¹ *ᵥ y)) i = y i
  rw [gpNoisyTrainMatrix_zero, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- Exact noiseless interpolation for the posterior mean vector on the training set when $k$ is
symmetric and $\det(K_{XX}) \ne 0$: $\bar{f}_X = K_{XX} K_{XX}^{-1} y = y$. -/
theorem gpPosteriorMean_train_zero_noise {n X : Type*} [Fintype n] [DecidableEq n]
    {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a) (x : n → X)
    (hdet : (gpTrainCovMatrix k x).det ≠ 0) (y : n → ℝ) :
    gpPosteriorMean k x x 0 y = y := by
  ext i
  rw [gpPosteriorMean_apply_of_symm hk, gpPosteriorMeanFn_train_zero_noise k x hdet y i]

/-- Gaussian process posterior covariance matrix
$\mathrm{cov}(f_*) = K_{X_* X_*} - K_{X_* X} [K_{XX} + \sigma^2 I_n]^{-1} K_{X X_*}$. -/
noncomputable def gpPosteriorCov {n m X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (σSq : ℝ) : Matrix m m ℝ :=
  gpTestCovMatrix k xStar -
    gpTestTrainCovMatrix k x xStar * (gpNoisyTrainMatrix k x σSq)⁻¹ *
      gpTrainTestCovMatrix k x xStar

/-- Definitional expansion of `gpPosteriorCov`. -/
theorem gpPosteriorCov_def {n m X : Type*} [Fintype n] [DecidableEq n]
    (k : X → X → ℝ) (x : n → X) (xStar : m → X) (σSq : ℝ) :
    gpPosteriorCov k x xStar σSq =
      gpTestCovMatrix k xStar -
        gpTestTrainCovMatrix k x xStar * (gpNoisyTrainMatrix k x σSq)⁻¹ *
          gpTrainTestCovMatrix k x xStar := rfl

/-- For a positive definite kernel $k$, the GP posterior covariance matrix
`gpPosteriorCov k x xStar σSq` is symmetric. -/
theorem IsPositiveDefiniteKernel.isSymm_gpPosteriorCov {n m X : Type*} [Fintype n] [DecidableEq n]
    {k : X → X → ℝ} (hk : IsPositiveDefiniteKernel k) (x : n → X) (xStar : m → X) (σSq : ℝ) :
    (gpPosteriorCov k x xStar σSq).IsSymm := by
  have hD : (gpTestCovMatrix k xStar).IsSymm := hk.isSymm_gpKernelMatrix xStar
  have hA : (gpNoisyTrainMatrix k x σSq).IsSymm :=
    ProbabilityTheory.isSymm_nuggetMatrix (hk.isSymm_gpKernelMatrix x) σSq
  rw [gpPosteriorCov_def, gpTestTrainCovMatrix_def, Matrix.IsSymm, Matrix.transpose_sub, hD.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.inv.eq,
    Matrix.mul_assoc]

/-- For a positive definite kernel $k$ and strictly positive noise variance $\sigma^2 > 0$, the
Gaussian process posterior covariance matrix
$\mathrm{cov}(f_*) = K_{X_* X_*} - K_{X_* X} [K_{XX} + \sigma^2 I_n]^{-1} K_{X X_*}$
is positive semidefinite. -/
theorem IsPositiveDefiniteKernel.posSemidef_gpPosteriorCov {n m X : Type*}
    [Fintype n] [DecidableEq n] [Finite m]
    {k : X → X → ℝ} (hk : IsPositiveDefiniteKernel k) (x : n → X) (xStar : m → X)
    {σSq : ℝ} (hσ : 0 < σSq) :
    (gpPosteriorCov k x xStar σSq).PosSemidef := by
  classical
  cases nonempty_fintype m
  have hsymm : (gpPosteriorCov k x xStar σSq).IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by
      simpa using (hk.isSymm_gpPosteriorCov x xStar σSq).apply i j
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun c ↦ ?_
  set A := gpNoisyTrainMatrix k x σSq
  set B := gpTrainTestCovMatrix k x xStar
  set D := gpTestCovMatrix k xStar
  have hA : A.PosDef := hk.posDef_gpNoisyTrainMatrix x hσ
  set u : n → ℝ := A⁻¹ *ᵥ (B *ᵥ c)
  set z : n ⊕ m → ℝ := Sum.elim (-u) c
  have hM : (gpJointPriorCovMatrix k x xStar σSq).PosSemidef :=
    hk.posSemidef_gpJointPriorCovMatrix x xStar hσ.le
  have hz := hM.dotProduct_mulVec_nonneg z
  have hAu : A *ᵥ u = B *ᵥ c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hMz : gpJointPriorCovMatrix k x xStar σSq *ᵥ z =
      Sum.elim (0 : n → ℝ) (gpPosteriorCov k x xStar σSq *ᵥ c) := by
    rw [gpJointPriorCovMatrix_def, Matrix.fromBlocks_mulVec]
    have hl : z ∘ Sum.inl = -u := rfl
    have hr : z ∘ Sum.inr = c := rfl
    rw [hl, hr, Matrix.mulVec_neg, hAu, neg_add_cancel]
    congr 1
    rw [gpPosteriorCov_def, gpTestTrainCovMatrix_def, Matrix.sub_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg]
    exact neg_add_eq_sub _ _
  have hdot : star z ⬝ᵥ (gpJointPriorCovMatrix k x xStar σSq *ᵥ z) =
      star c ⬝ᵥ (gpPosteriorCov k x xStar σSq *ᵥ c) := by
    rw [star_trivial, star_trivial, hMz]
    simp [z, dotProduct, Fintype.sum_sum_type]
  linarith

end GaussianProcesses

/-! ### Section 2.3: Neural Networks -/

section NeuralNetworks

/-- Single artificial neuron $a_k = \sigma(w_k^\top x + b_k)$ with activation function
$\sigma : \mathbb{R} \to \mathbb{R}$, weight vector $w : d \to \mathbb{R}$, and bias $b \in
\mathbb{R}$. -/
def neuron {d : Type*} [Fintype d] (σ : ℝ → ℝ) (w : d → ℝ) (b : ℝ) (x : d → ℝ) : ℝ :=
  σ (dotProduct w x + b)

/-- Definitional expansion of `neuron`. -/
theorem neuron_def {d : Type*} [Fintype d] (σ : ℝ → ℝ) (w : d → ℝ) (b : ℝ) (x : d → ℝ) :
    neuron σ w b x = σ (dotProduct w x + b) := rfl

/-- At the zero input vector $x = 0$, `neuron σ w b 0` evaluates to $\sigma(b)$. -/
@[simp, grind =]
theorem neuron_zero_input {d : Type*} [Fintype d] (σ : ℝ → ℝ) (w : d → ℝ) (b : ℝ) :
    neuron σ w b 0 = σ b := by
  simp [neuron]

/-- At the zero weight vector $w = 0$, `neuron σ 0 b x` evaluates to $\sigma(b)$. -/
@[simp, grind =]
theorem neuron_zero_weights {d : Type*} [Fintype d] (σ : ℝ → ℝ) (b : ℝ) (x : d → ℝ) :
    neuron σ 0 b x = σ b := by
  simp [neuron]

/-- A neuron with the identity activation function $\sigma = \mathrm{id}$ coincides with the linear
parametric model `linearModel b w x`. -/
@[simp, grind =]
theorem neuron_id {d : Type*} [Fintype d] (w : d → ℝ) (b : ℝ) (x : d → ℝ) :
    neuron id w b x = linearModel b w x := by
  simp only [neuron, linearModel, id_eq, add_comm]

/-- Layer parameters $(W^{(i)}, \beta^{(i)}, \sigma^{(i)})$ of a hidden layer in a multilayer
perceptron mapping input width `dIn` to output width `dOut`. -/
structure MLPLayerParams (dIn dOut : ℕ) where
  /-- Weight matrix $W^{(i)} \in \mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$. -/
  weight : Matrix (Fin dOut) (Fin dIn) ℝ
  /-- Bias vector $\beta^{(i)} \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
  bias : Fin dOut → ℝ
  /-- Layer activation function $\sigma^{(i)} : \mathbb{R} \to \mathbb{R}$. -/
  activation : ℝ → ℝ

/-- Single hidden-layer forward transformation
$h^{(i)} = \sigma^{(i)}(W^{(i)} h^{(i-1)} + \beta^{(i)})$. -/
def mlpLayerForward {dIn dOut : ℕ}
    (layer : MLPLayerParams dIn dOut) (hPrev : Fin dIn → ℝ) : Fin dOut → ℝ :=
  fun k ↦ layer.activation ((layer.weight *ᵥ hPrev) k + layer.bias k)

/-- Definitional expansion of `mlpLayerForward`. -/
theorem mlpLayerForward_def {dIn dOut : ℕ}
    (layer : MLPLayerParams dIn dOut) (hPrev : Fin dIn → ℝ) :
    mlpLayerForward layer hPrev =
      fun k ↦ layer.activation ((layer.weight *ᵥ hPrev) k + layer.bias k) := rfl

/-- Coordinatewise evaluation of `mlpLayerForward`. -/
@[simp, grind =]
theorem mlpLayerForward_apply {dIn dOut : ℕ}
    (layer : MLPLayerParams dIn dOut) (hPrev : Fin dIn → ℝ) (k : Fin dOut) :
    mlpLayerForward layer hPrev k =
      layer.activation ((layer.weight *ᵥ hPrev) k + layer.bias k) := rfl

/-- Each output coordinate $k$ of `mlpLayerForward` is a single `neuron` with weight row
`layer.weight k` and bias `layer.bias k`. -/
theorem mlpLayerForward_eq_neuron {dIn dOut : ℕ}
    (layer : MLPLayerParams dIn dOut) (hPrev : Fin dIn → ℝ) (k : Fin dOut) :
    mlpLayerForward layer hPrev k =
      neuron layer.activation (layer.weight k) (layer.bias k) hPrev := rfl

/-- Recursive hidden-layer evaluation $h^{(l)}$ of a multilayer perceptron with layer widths
`width : ℕ → ℕ` and layer parameters `layers`:
$h^{(0)} = x$ and $h^{(l+1)} = \sigma^{(l+1)}(W^{(l+1)} h^{(l)} + \beta^{(l+1)})$. -/
def mlpHiddenEval (width : ℕ → ℕ)
    (layers : ∀ l : ℕ, MLPLayerParams (width l) (width (l + 1)))
    (x : Fin (width 0) → ℝ) : ∀ l : ℕ, Fin (width l) → ℝ
  | 0 => x
  | l + 1 => mlpLayerForward (layers l) (mlpHiddenEval width layers x l)

/-- At layer $0$ (the input layer), `mlpHiddenEval` returns the input vector $x$. -/
@[simp, grind =]
theorem mlpHiddenEval_zero (width : ℕ → ℕ)
    (layers : ∀ l : ℕ, MLPLayerParams (width l) (width (l + 1)))
    (x : Fin (width 0) → ℝ) :
    mlpHiddenEval width layers x 0 = x := rfl

/-- Recursive step for `mlpHiddenEval`:
$h^{(l+1)} = \mathrm{mlpLayerForward}(\mathrm{layers}_l, h^{(l)})$. -/
@[simp, grind =]
theorem mlpHiddenEval_succ (width : ℕ → ℕ)
    (layers : ∀ l : ℕ, MLPLayerParams (width l) (width (l + 1)))
    (x : Fin (width 0) → ℝ) (l : ℕ) :
    mlpHiddenEval width layers x (l + 1) =
      mlpLayerForward (layers l) (mlpHiddenEval width layers x l) := rfl

/-- First hidden layer evaluation $h^{(1)} = \sigma^{(1)}(W^{(1)} x + \beta^{(1)})$. -/
theorem mlpHiddenEval_one (width : ℕ → ℕ)
    (layers : ∀ l : ℕ, MLPLayerParams (width l) (width (l + 1)))
    (x : Fin (width 0) → ℝ) :
    mlpHiddenEval width layers x 1 = mlpLayerForward (layers 0) x := rfl

/-- Output layer affine readout $f(x; \theta) = w^\top h^{(L)} + \beta^{(L+1)}$ of a multilayer
perceptron. -/
def mlpOutputEval {dL : ℕ} (wOut : Fin dL → ℝ) (βOut : ℝ) (hL : Fin dL → ℝ) : ℝ :=
  dotProduct wOut hL + βOut

/-- Definitional expansion of `mlpOutputEval`. -/
theorem mlpOutputEval_def {dL : ℕ} (wOut : Fin dL → ℝ) (βOut : ℝ) (hL : Fin dL → ℝ) :
    mlpOutputEval wOut βOut hL = dotProduct wOut hL + βOut := rfl

/-- Full forward evaluation $f(x; \theta) = w^\top h^{(L)} + \beta^{(L+1)}$ of an $L$-hidden-layer
multilayer perceptron. -/
def mlpEval (L : ℕ) (width : ℕ → ℕ)
    (layers : ∀ l : ℕ, MLPLayerParams (width l) (width (l + 1)))
    (wOut : Fin (width L) → ℝ) (βOut : ℝ) (x : Fin (width 0) → ℝ) : ℝ :=
  mlpOutputEval wOut βOut (mlpHiddenEval width layers x L)

/-- Definitional expansion of `mlpEval`. -/
theorem mlpEval_def (L : ℕ) (width : ℕ → ℕ)
    (layers : ∀ l : ℕ, MLPLayerParams (width l) (width (l + 1)))
    (wOut : Fin (width L) → ℝ) (βOut : ℝ) (x : Fin (width 0) → ℝ) :
    mlpEval L width layers wOut βOut x =
      mlpOutputEval wOut βOut (mlpHiddenEval width layers x L) := rfl

/-- Forward evaluation of a single-hidden-layer ($L = 1$) multilayer perceptron:
$f(x; \theta) = w^\top \sigma^{(1)}(W^{(1)} x + \beta^{(1)}) + \beta^{(2)}$. -/
theorem mlpEval_one (width : ℕ → ℕ)
    (layers : ∀ l : ℕ, MLPLayerParams (width l) (width (l + 1)))
    (wOut : Fin (width 1) → ℝ) (βOut : ℝ) (x : Fin (width 0) → ℝ) :
    mlpEval 1 width layers wOut βOut x =
      dotProduct wOut (mlpLayerForward (layers 0) x) + βOut := rfl

/-! #### Rectified Linear Unit (ReLU) Activation Function -/

/-- Rectified Linear Unit (ReLU) activation function $\sigma(x) = \max(0, x)$. -/
def relu (x : ℝ) : ℝ :=
  max 0 x

/-- Definitional expansion of `relu`. -/
theorem relu_def (x : ℝ) :
    relu x = max 0 x := rfl

/-- `relu` at $0$ vanishes. -/
@[simp, grind =]
theorem relu_zero :
    relu 0 = 0 :=
  max_self 0

/-- For $x \ge 0$, $\mathrm{relu}(x) = x$. -/
@[grind =]
theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    relu x = x :=
  max_eq_right hx

/-- For $x \le 0$, $\mathrm{relu}(x) = 0$. -/
@[grind =]
theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    relu x = 0 :=
  max_eq_left hx

/-- Nonnegativity of `relu`: $0 \le \mathrm{relu}(x)$. -/
theorem relu_nonneg (x : ℝ) :
    0 ≤ relu x :=
  le_max_left 0 x

/-- Every real number is bounded above by its ReLU: $x \le \mathrm{relu}(x)$. -/
theorem le_relu (x : ℝ) :
    x ≤ relu x :=
  le_max_right 0 x

/-- Idempotence of `relu`: $\mathrm{relu}(\mathrm{relu}(x)) = \mathrm{relu}(x)$. -/
@[simp, grind =]
theorem relu_idem (x : ℝ) :
    relu (relu x) = relu x :=
  relu_of_nonneg (relu_nonneg x)

/-- Positive homogeneity of `relu`: for $c \ge 0$, $\mathrm{relu}(c x) = c\,\mathrm{relu}(x)$. -/
theorem relu_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    relu (c * x) = c * relu x := by
  rw [relu_def, relu_def, mul_max_of_nonneg 0 x hc, mul_zero]

/-- $1$-Lipschitz continuity of `relu`: $|\mathrm{relu}(x) - \mathrm{relu}(z)| \le |x - z|$. -/
theorem abs_relu_sub_relu_le (x z : ℝ) :
    |relu x - relu z| ≤ |x - z| := by
  rw [relu_def, relu_def]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 z with hz | hz
  · rw [max_eq_right hx, max_eq_right hz]
  · rw [max_eq_right hx, max_eq_left hz, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hz, zero_sub, abs_neg, abs_of_nonneg hz,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hz, sub_self, abs_zero]
    exact abs_nonneg (x - z)

/-- Decomposition of a real number into positive and negative ReLU parts:
$\mathrm{relu}(x) - \mathrm{relu}(-x) = x$. -/
theorem relu_sub_relu_neg (x : ℝ) :
    relu x - relu (-x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx), sub_zero]
  · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Decomposition of absolute value into positive and negative ReLU parts:
$\mathrm{relu}(x) + \mathrm{relu}(-x) = |x|$. -/
theorem relu_add_relu_neg (x : ℝ) :
    relu x + relu (-x) = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [relu_of_nonneg hx, relu_of_nonpos (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [relu_of_nonpos hx, relu_of_nonneg (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

/-! #### Single-Layer Infinite-Width Neural Network Gaussian Process Covariance -/

/-- Unscaled single-hidden-layer neural network covariance function
$k(x, z) = \sigma_b^2 + \sigma_w^2 H \mathbb{E}[h_j(x) h_j(z)]$ for hidden width $H \in \mathbb{N}$,
bias standard deviation $\sigma_b$, weight standard deviation $\sigma_w$, and hidden unit
second-moment kernel $\mathrm{eh}(x, z) = \mathbb{E}[h_j(x) h_j(z)]$. -/
def singleLayerGPCovUnscaled {X : Type*}
    (σb σw : ℝ) (H : ℕ) (eh : X → X → ℝ) (x z : X) : ℝ :=
  σb ^ 2 + σw ^ 2 * (H : ℝ) * eh x z

/-- Definitional expansion of `singleLayerGPCovUnscaled`. -/
theorem singleLayerGPCovUnscaled_def {X : Type*}
    (σb σw : ℝ) (H : ℕ) (eh : X → X → ℝ) (x z : X) :
    singleLayerGPCovUnscaled σb σw H eh x z = σb ^ 2 + σw ^ 2 * (H : ℝ) * eh x z := rfl

/-- Scaled single-layer infinite-width Gaussian process covariance function
$k(x, z) = \sigma_b^2 + \omega_w^2 \mathbb{E}[h_j(x) h_j(z)]$. -/
def singleLayerGPCov {X : Type*}
    (σb ωw : ℝ) (eh : X → X → ℝ) (x z : X) : ℝ :=
  σb ^ 2 + ωw ^ 2 * eh x z

/-- Definitional expansion of `singleLayerGPCov`. -/
theorem singleLayerGPCov_def {X : Type*}
    (σb ωw : ℝ) (eh : X → X → ℝ) (x z : X) :
    singleLayerGPCov σb ωw eh x z = σb ^ 2 + ωw ^ 2 * eh x z := rfl

/-- Under the Neal–Williams width scaling $\sigma_w = \omega_w H^{-1/2}$ with $H > 0$, the unscaled
single-layer covariance $\sigma_b^2 + \sigma_w^2 H \mathbb{E}[h_j(x) h_j(z)]$ equals the width-free
Gaussian process covariance $\sigma_b^2 + \omega_w^2 \mathbb{E}[h_j(x) h_j(z)]$. -/
theorem singleLayerGPCovUnscaled_eq_singleLayerGPCov_of_rpow {X : Type*}
    (σb ωw : ℝ) {H : ℕ} (hH : 0 < H) (eh : X → X → ℝ) (x z : X) :
    singleLayerGPCovUnscaled σb (ωw * (H : ℝ) ^ (-(1 / 2 : ℝ))) H eh x z =
      singleLayerGPCov σb ωw eh x z := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hrpow : ((H : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (H : ℝ) = 1 := by
    rw [← Real.rpow_natCast ((H : ℝ) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hHpos.le]
    norm_num
    exact Real.rpow_neg_one (H : ℝ) ▸ inv_mul_cancel₀ hHpos.ne'
  simp only [singleLayerGPCovUnscaled, singleLayerGPCov]
  calc
    σb ^ 2 + (ωw * (H : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (H : ℝ) * eh x z =
        σb ^ 2 + ωw ^ 2 * (((H : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * (H : ℝ)) * eh x z := by ring
    _ = σb ^ 2 + ωw ^ 2 * eh x z := by rw [hrpow, mul_one]

/-- Square-root formulation of the Neal–Williams width scaling $\sigma_w = \omega_w / \sqrt{H}$
for $H > 0$:
$\sigma_b^2 + (\omega_w / \sqrt{H})^2 H \mathbb{E}[h_j(x) h_j(z)] =
\sigma_b^2 + \omega_w^2 \mathbb{E}[h_j(x) h_j(z)]$. -/
theorem singleLayerGPCovUnscaled_eq_singleLayerGPCov_of_div_sqrt {X : Type*}
    (σb ωw : ℝ) {H : ℕ} (hH : 0 < H) (eh : X → X → ℝ) (x z : X) :
    singleLayerGPCovUnscaled σb (ωw / √(H : ℝ)) H eh x z =
      singleLayerGPCov σb ωw eh x z := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  simp only [singleLayerGPCovUnscaled, singleLayerGPCov, div_pow, Real.sq_sqrt hHpos.le,
    div_mul_cancel₀ _ hHpos.ne']

/-- If the hidden-unit second-moment kernel $\mathrm{eh}$ is positive definite, then the
single-layer infinite-width covariance function
$k(x, z) = \sigma_b^2 + \omega_w^2 \mathrm{eh}(x, z)$ is positive definite. -/
theorem IsPositiveDefiniteKernel.singleLayerGPCov {X : Type*}
    (σb ωw : ℝ) {eh : X → X → ℝ} (heh : IsPositiveDefiniteKernel eh) :
    IsPositiveDefiniteKernel (singleLayerGPCov σb ωw eh) := by
  rw [isPositiveDefiniteKernel_iff_isCovarianceKernel] at heh ⊢
  exact (isCovarianceKernel_const (sq_nonneg σb)).add (heh.smul (sq_nonneg ωw))

/-- Existence of a zero-mean Gaussian process with covariance function
$k(x, z) = \sigma_b^2 + \omega_w^2 \mathrm{eh}(x, z)$ for any positive definite hidden-unit
second-moment kernel $\mathrm{eh}$. -/
theorem exists_gaussianProcess_singleLayerGPCov {X : Type u}
    (σb ωw : ℝ) {eh : X → X → ℝ} (heh : IsPositiveDefiniteKernel eh) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (f : X → Ω → ℝ),
      IsGaussianProcessWithMeanCov P f (fun _ ↦ 0) (singleLayerGPCov σb ωw eh) :=
  exists_gaussianProcess_of_isPositiveDefiniteKernel (fun _ ↦ 0)
    (heh.singleLayerGPCov σb ωw)

end NeuralNetworks

end Papers.arxiv_2208_03761
