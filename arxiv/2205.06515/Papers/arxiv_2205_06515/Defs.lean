module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

/-!
# Core Definitions for Distributed Learning with Limited Communication

This module defines the shared mathematical objects used throughout the Lean 4 formalization of
Xinyi Tong, Jian Xu, and Shao-Lun Huang, *"An Information-theoretic Method for Collaborative
Distributed Learning with Limited Communication"* (`arXiv:2205.06515v1`).

## Main declarations

- Information vectors and distributions (Section II-A): `IsPosDistribution`, `IsDistribution`,
  `infoVec`, `refInfoVec`, `distFromInfoVec`, `empDist`, `empInfoVec`, `statMatrix`,
  `chiSqInfoDist`, `gaussianInfoDensity`, `gaussianInfoMeasure`.
- Empirical risk minimization and the EPR norm matrix (Section II-B, Proposition 1):
  `weightedLossVec`, `popRisk`, `perturbedRisk`, `lossGrad`, `lossHess`, `weightedGradMatrix`,
  `expectedHessian`, `eprNormMatrix`, `lossEPRNormMatrix`, `firstOrderParamShift`.
- Scalar transmission operators and estimators (Section III): `outerProd`, `rankOneProj`,
  `scalarPrecisionMatrix`, `unitScalarPrecisionMatrix`, `scalarMLE`, `scalarMLELiteral`,
  `scalarMLEFromObs`, `scalarObsMeasure`, `scalarNegLogLikelihood`, `linearScalarEstimator`,
  `IsUnbiasedLinearScalarEstimator`, `linearScalarCovMatrix`.
- Spectral reduction, partitions, and vector transmission (Sections III–IV):
  `IsOrthonormalEigenbasis`, `discreteScalarEPR`, `singleNodeEPR`, `twoNodeDiffEPR`,
  `twoNodeSameEPR`, `partitionPermObjective`, `paddedBlockWeights`, `IsMthPartition`,
  `IsIndexedMthPartition`, `allSetPartitions`, `vectorProjMatrix`, `vectorPrecisionMatrix`,
  `orthonormalVectorPrecisionMatrix`, `vectorMLE`, `vectorMLELiteral`, `vectorNegLogLikelihood`,
  `discreteVectorEPR`.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_06515

/-! ### Finite probability distributions and information vectors -/

section InformationVectorDefs

variable {X : Type*}

/-- The information vector $\boldsymbol{\phi} \leftrightarrow Q_X$ associated with a distribution
$Q : \mathcal{X} \to \mathbb{R}$ relative to a reference distribution
$P : \mathcal{X} \to \mathbb{R}$, defined by $\boldsymbol{\phi}(x) = Q(x) / \sqrt{P(x)}$. -/
def infoVec (P Q : X → ℝ) (x : X) : ℝ :=
  Q x / Real.sqrt (P x)

/-- Definitional unfolding of `infoVec`. -/
theorem infoVec_def (P Q : X → ℝ) :
    infoVec P Q = fun x ↦ Q x / Real.sqrt (P x) := by rfl

/-- Pointwise evaluation of `infoVec`. -/
@[simp]
theorem infoVec_apply (P Q : X → ℝ) (x : X) :
    infoVec P Q x = Q x / Real.sqrt (P x) := by rfl

/-- The reference information vector $\boldsymbol{\phi}^* \leftrightarrow P_X$ defined by
$\boldsymbol{\phi}^*(x) = \sqrt{P(x)}$. -/
def refInfoVec (P : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (P x)

/-- Definitional unfolding of `refInfoVec`. -/
theorem refInfoVec_def (P : X → ℝ) :
    refInfoVec P = fun x ↦ Real.sqrt (P x) := by rfl

/-- Pointwise evaluation of `refInfoVec`. -/
@[simp]
theorem refInfoVec_apply (P : X → ℝ) (x : X) :
    refInfoVec P x = Real.sqrt (P x) := by rfl

/-- Reconstruction of a function $Q : \mathcal{X} \to \mathbb{R}$ from its information vector
$\boldsymbol{\phi}$ via $Q(x) = \sqrt{P(x)} \boldsymbol{\phi}(x)$. -/
def distFromInfoVec (P φ : X → ℝ) (x : X) : ℝ :=
  Real.sqrt (P x) * φ x

/-- Definitional unfolding of `distFromInfoVec`. -/
theorem distFromInfoVec_def (P φ : X → ℝ) :
    distFromInfoVec P φ = fun x ↦ Real.sqrt (P x) * φ x := by rfl

/-- Pointwise evaluation of `distFromInfoVec`. -/
@[simp]
theorem distFromInfoVec_apply (P φ : X → ℝ) (x : X) :
    distFromInfoVec P φ x = Real.sqrt (P x) * φ x := by rfl

/-- The empirical distribution $\hat{P}_X$ of $n$ samples $\{x_j\}_{j=1}^n$ in $\mathcal{X}$. -/
def empDist [DecidableEq X] {n : ℕ} (samples : Fin n → X) (x : X) : ℝ :=
  ((Finset.univ.filter fun j : Fin n ↦ samples j = x).card : ℝ) / (n : ℝ)

/-- Definitional unfolding of `empDist`. -/
theorem empDist_def [DecidableEq X] {n : ℕ} (samples : Fin n → X) (x : X) :
    empDist samples x =
      ((Finset.univ.filter fun j : Fin n ↦ samples j = x).card : ℝ) / (n : ℝ) := by rfl

/-- The empirical information vector $\hat{\boldsymbol{\phi}}_i \leftrightarrow \hat{P}_X^{(i)}$
associated with a sample sequence `samples : Fin n → X`. -/
def empInfoVec [DecidableEq X] (P : X → ℝ) {n : ℕ} (samples : Fin n → X) : X → ℝ :=
  infoVec P (empDist samples)

/-- Definitional unfolding of `empInfoVec`. -/
theorem empInfoVec_def [DecidableEq X] (P : X → ℝ) {n : ℕ} (samples : Fin n → X) :
    empInfoVec P samples = infoVec P (empDist samples) := by rfl

/-- The statistic function matrix
$\boldsymbol{F}_i = [\sqrt{P_X(x)} \boldsymbol{f}_i(x)]_{x \in \mathcal{X}} \in
\mathbb{R}^{m \times |\mathcal{X}|}$. -/
def statMatrix {m : ℕ} (P : X → ℝ) (f : X → Fin m → ℝ) : Matrix (Fin m) X ℝ :=
  Matrix.of fun r x ↦ Real.sqrt (P x) * f x r

/-- Entrywise evaluation of `statMatrix`. -/
@[simp]
theorem statMatrix_apply {m : ℕ} (P : X → ℝ) (f : X → Fin m → ℝ) (r : Fin m) (x : X) :
    statMatrix P f r x = Real.sqrt (P x) * f x r := by rfl

/-- A function $P : \mathcal{X} \to \mathbb{R}$ on a finite type $\mathcal{X}$ is a strictly
positive probability distribution if $P(x) > 0$ for all $x \in \mathcal{X}$ and
$\sum_{x \in \mathcal{X}} P(x) = 1$. -/
def IsPosDistribution [Fintype X] (P : X → ℝ) : Prop :=
  (∀ x, 0 < P x) ∧ ∑ x, P x = 1

/-- Definitional unfolding of `IsPosDistribution`. -/
theorem isPosDistribution_def [Fintype X] (P : X → ℝ) :
    IsPosDistribution P ↔ (∀ x, 0 < P x) ∧ ∑ x, P x = 1 := by rfl

/-- Simp characterization of `IsPosDistribution`. -/
@[simp]
theorem isPosDistribution_iff [Fintype X] {P : X → ℝ} :
    IsPosDistribution P ↔ (∀ x, 0 < P x) ∧ ∑ x, P x = 1 := by rfl

/-- Every coordinate of a positive probability distribution is strictly positive. -/
theorem IsPosDistribution.pos [Fintype X] {P : X → ℝ} (hP : IsPosDistribution P) (x : X) :
    0 < P x :=
  hP.1 x

/-- Every coordinate of a positive probability distribution is nonnegative. -/
theorem IsPosDistribution.nonneg [Fintype X] {P : X → ℝ} (hP : IsPosDistribution P) (x : X) :
    0 ≤ P x :=
  (hP.pos x).le

/-- Every coordinate of a positive probability distribution is nonzero. -/
theorem IsPosDistribution.ne_zero [Fintype X] {P : X → ℝ} (hP : IsPosDistribution P) (x : X) :
    P x ≠ 0 :=
  (hP.pos x).ne'

/-- The square root of every coordinate of a positive probability distribution is positive. -/
theorem IsPosDistribution.sqrt_pos [Fintype X] {P : X → ℝ} (hP : IsPosDistribution P) (x : X) :
    0 < Real.sqrt (P x) :=
  Real.sqrt_pos.mpr (hP.pos x)

/-- The square root of every coordinate of a positive probability distribution is nonzero. -/
theorem IsPosDistribution.sqrt_ne_zero [Fintype X] {P : X → ℝ} (hP : IsPosDistribution P)
    (x : X) : Real.sqrt (P x) ≠ 0 :=
  (hP.sqrt_pos x).ne'

/-- The coordinates of a positive probability distribution sum to $1$. -/
theorem IsPosDistribution.sum_eq_one [Fintype X] {P : X → ℝ} (hP : IsPosDistribution P) :
    ∑ x, P x = 1 :=
  hP.2

/-- A function $Q : \mathcal{X} \to \mathbb{R}$ on a finite type $\mathcal{X}$ is a probability
distribution if $Q(x) \ge 0$ for all $x \in \mathcal{X}$ and $\sum_{x \in \mathcal{X}} Q(x) = 1$. -/
def IsDistribution [Fintype X] (Q : X → ℝ) : Prop :=
  (∀ x, 0 ≤ Q x) ∧ ∑ x, Q x = 1

/-- Definitional unfolding of `IsDistribution`. -/
theorem isDistribution_def [Fintype X] (Q : X → ℝ) :
    IsDistribution Q ↔ (∀ x, 0 ≤ Q x) ∧ ∑ x, Q x = 1 := by rfl

/-- Simp characterization of `IsDistribution`. -/
@[simp]
theorem isDistribution_iff [Fintype X] {Q : X → ℝ} :
    IsDistribution Q ↔ (∀ x, 0 ≤ Q x) ∧ ∑ x, Q x = 1 := by rfl

/-- Every strictly positive probability distribution is a probability distribution. -/
theorem IsPosDistribution.isDistribution [Fintype X] {P : X → ℝ} (hP : IsPosDistribution P) :
    IsDistribution P :=
  ⟨hP.nonneg, hP.sum_eq_one⟩

/-- The squared Euclidean distance $\|\boldsymbol{\phi} - \boldsymbol{\phi}^*\|^2 =
\sum_{x \in \mathcal{X}} (\boldsymbol{\phi}(x) - \boldsymbol{\phi}^*(x))^2$ between the information
vector of $Q$ and the reference information vector of $P$. -/
def chiSqInfoDist [Fintype X] (P Q : X → ℝ) : ℝ :=
  ∑ x, (infoVec P Q x - refInfoVec P x) ^ 2

/-- Definitional unfolding of `chiSqInfoDist`. -/
theorem chiSqInfoDist_def [Fintype X] (P Q : X → ℝ) :
    chiSqInfoDist P Q = ∑ x, (infoVec P Q x - refInfoVec P x) ^ 2 := by rfl

/-- The asymptotic Gaussian density function
$\mathbb{P}(\hat{\boldsymbol{\phi}}_i; \boldsymbol{\phi}^*) =
\left(\frac{2\pi}{n_i}\right)^{-|\mathcal{X}|/2}
\exp\left(-\frac{n_i}{2} \|\hat{\boldsymbol{\phi}}_i - \boldsymbol{\phi}^*\|^2\right)$
from eq. (9) (`\label{eq:gau}`). -/
def gaussianInfoDensity [Fintype X] (n : ℝ) (φStar φ : X → ℝ) : ℝ :=
  (2 * Real.pi / n) ^ (- (Fintype.card X : ℝ) / 2) *
    Real.exp (- (n / 2) * ∑ x, (φ x - φStar x) ^ 2)

/-- Definitional unfolding of `gaussianInfoDensity`. -/
theorem gaussianInfoDensity_def [Fintype X] (n : ℝ) (φStar φ : X → ℝ) :
    gaussianInfoDensity n φStar φ =
      (2 * Real.pi / n) ^ (- (Fintype.card X : ℝ) / 2) *
        Real.exp (- (n / 2) * ∑ x, (φ x - φStar x) ^ 2) := by rfl

/-- The isotropic Gaussian probability measure $\mathcal{N}(\boldsymbol{\phi}^*, n^{-1} \mathbf{I})$
on $\mathcal{X} \to \mathbb{R}$, built as a finite product of Mathlib's canonical
`ProbabilityTheory.gaussianReal`. -/
def gaussianInfoMeasure [Fintype X] (n : ℝ) (φStar : X → ℝ) : Measure (X → ℝ) :=
  Measure.pi fun x ↦ gaussianReal (φStar x) (Real.toNNReal n⁻¹)

/-- Definitional unfolding of `gaussianInfoMeasure`. -/
theorem gaussianInfoMeasure_def [Fintype X] (n : ℝ) (φStar : X → ℝ) :
    gaussianInfoMeasure n φStar =
      Measure.pi fun x ↦ gaussianReal (φStar x) (Real.toNNReal n⁻¹) := by rfl

/-- `gaussianInfoMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_gaussianInfoMeasure [Fintype X] (n : ℝ) (φStar : X → ℝ) :
    IsProbabilityMeasure (gaussianInfoMeasure n φStar) := by
  rw [gaussianInfoMeasure_def]
  infer_instance

end InformationVectorDefs

/-! ### Empirical risk minimization, Fréchet derivatives, and the EPR norm matrix -/

section ERMDefs

variable {X : Type*} {D : ℕ}

/-- The weighted loss vector
$\boldsymbol{l}(\boldsymbol{\theta}) =
[\sqrt{P_X(x)} l(x; \boldsymbol{\theta})]_{x \in \mathcal{X}}$. -/
def weightedLossVec (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) (x : X) : ℝ :=
  Real.sqrt (P x) * l x θ

/-- Definitional unfolding of `weightedLossVec`. -/
theorem weightedLossVec_def (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) :
    weightedLossVec P l θ = fun x ↦ Real.sqrt (P x) * l x θ := by rfl

/-- Pointwise evaluation of `weightedLossVec`. -/
@[simp]
theorem weightedLossVec_apply (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) (x : X) :
    weightedLossVec P l θ x = Real.sqrt (P x) * l x θ := by rfl

/-- The population risk $\sum_{x \in \mathcal{X}} P_X(x) l(x; \boldsymbol{\theta})$. -/
def popRisk [Fintype X] (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) : ℝ :=
  ∑ x, P x * l x θ

/-- Definitional unfolding of `popRisk`. -/
theorem popRisk_def [Fintype X] (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) :
    popRisk P l θ = ∑ x, P x * l x θ := by rfl

/-- The perturbed (or empirical) risk $\sum_{x \in \mathcal{X}} Q_X(x) l(x; \boldsymbol{\theta})$.
-/
def perturbedRisk [Fintype X] (Q : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) : ℝ :=
  ∑ x, Q x * l x θ

/-- Definitional unfolding of `perturbedRisk`. -/
theorem perturbedRisk_def [Fintype X] (Q : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θ : Fin D → ℝ) :
    perturbedRisk Q l θ = ∑ x, Q x * l x θ := by rfl

/-- The Fréchet gradient vector $\nabla_{\boldsymbol{\theta}} l(x; \boldsymbol{\theta}) \in
\mathbb{R}^D$ extracted from Mathlib's `fderiv ℝ (l x) θ`. -/
def lossGrad (l : X → (Fin D → ℝ) → ℝ) (x : X) (θ : Fin D → ℝ) : Fin D → ℝ :=
  fun d ↦ fderiv ℝ (l x) θ (Pi.single d 1)

/-- Definitional unfolding of `lossGrad`. -/
theorem lossGrad_def (l : X → (Fin D → ℝ) → ℝ) (x : X) (θ : Fin D → ℝ) :
    lossGrad l x θ = fun d ↦ fderiv ℝ (l x) θ (Pi.single d 1) := by rfl

/-- Coordinatewise evaluation of `lossGrad`. -/
@[simp]
theorem lossGrad_apply (l : X → (Fin D → ℝ) → ℝ) (x : X) (θ : Fin D → ℝ) (d : Fin D) :
    lossGrad l x θ d = fderiv ℝ (l x) θ (Pi.single d 1) := by rfl

/-- The Fréchet Hessian matrix $\nabla^2_{\boldsymbol{\theta}} l(x; \boldsymbol{\theta}) \in
\mathbb{R}^{D \times D}$ extracted from the iterated Fréchet derivative of `l x`. -/
def lossHess (l : X → (Fin D → ℝ) → ℝ) (x : X) (θ : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun d₁ d₂ ↦ fderiv ℝ (fun θ' ↦ lossGrad l x θ' d₁) θ (Pi.single d₂ 1)

/-- Entrywise evaluation of `lossHess`. -/
@[simp]
theorem lossHess_apply (l : X → (Fin D → ℝ) → ℝ) (x : X) (θ : Fin D → ℝ) (d₁ d₂ : Fin D) :
    lossHess l x θ d₁ d₂ = fderiv ℝ (fun θ' ↦ lossGrad l x θ' d₁) θ (Pi.single d₂ 1) := by rfl

/-- The weighted gradient matrix
$\nabla_{\boldsymbol{\theta}} \boldsymbol{l}(\boldsymbol{\theta}^*) \in
\mathbb{R}^{|\mathcal{X}| \times D}$ with entries
$\sqrt{P_X(x)} \nabla_{\boldsymbol{\theta}} l(x; \boldsymbol{\theta}^*)_d$. -/
def weightedGradMatrix (P : X → ℝ) (gradL : X → Fin D → ℝ) : Matrix X (Fin D) ℝ :=
  Matrix.of fun x d ↦ Real.sqrt (P x) * gradL x d

/-- Entrywise evaluation of `weightedGradMatrix`. -/
@[simp]
theorem weightedGradMatrix_apply (P : X → ℝ) (gradL : X → Fin D → ℝ) (x : X) (d : Fin D) :
    weightedGradMatrix P gradL x d = Real.sqrt (P x) * gradL x d := by rfl

/-- The expected Hessian matrix
$\boldsymbol{\Theta} = \sum_{x \in \mathcal{X}} P_X(x)
\nabla^2_{\boldsymbol{\theta}} l(x; \boldsymbol{\theta}^*) \in \mathbb{R}^{D \times D}$. -/
def expectedHessian [Fintype X] (P : X → ℝ) (hessL : X → Matrix (Fin D) (Fin D) ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  ∑ x, P x • hessL x

/-- Definitional unfolding of `expectedHessian`. -/
theorem expectedHessian_def [Fintype X] (P : X → ℝ) (hessL : X → Matrix (Fin D) (Fin D) ℝ) :
    expectedHessian P hessL = ∑ x, P x • hessL x := by rfl

/-- The EPR norm matrix $\mathbf{H} \in \mathbb{R}^{|\mathcal{X}| \times |\mathcal{X}|}$ with
entries
$$\mathbf{H}(x_1, x_2) = \sqrt{P_X(x_1) P_X(x_2)}
\nabla_{\boldsymbol{\theta}} l(x_1; \boldsymbol{\theta}^*)^{\mathrm{T}}
\boldsymbol{\Theta}^\dagger
\nabla_{\boldsymbol{\theta}} l(x_2; \boldsymbol{\theta}^*),$$
where $\boldsymbol{\Theta}^\dagger$ is the Moore–Penrose pseudoinverse
`Matrix.covariancePseudoInverse`. -/
def eprNormMatrix (P : X → ℝ) (gradL : X → Fin D → ℝ) (Θ : Matrix (Fin D) (Fin D) ℝ) :
    Matrix X X ℝ :=
  Matrix.of fun x₁ x₂ ↦
    Real.sqrt (P x₁ * P x₂) * (gradL x₁ ⬝ᵥ (Θ.covariancePseudoInverse *ᵥ gradL x₂))

/-- Entrywise evaluation of `eprNormMatrix`. -/
@[simp]
theorem eprNormMatrix_apply (P : X → ℝ) (gradL : X → Fin D → ℝ)
    (Θ : Matrix (Fin D) (Fin D) ℝ) (x₁ x₂ : X) :
    eprNormMatrix P gradL Θ x₁ x₂ =
      Real.sqrt (P x₁ * P x₂) * (gradL x₁ ⬝ᵥ (Θ.covariancePseudoInverse *ᵥ gradL x₂)) := by rfl

/-- The EPR norm matrix $\mathbf{H}$ of Proposition 1 (`\label{lem:2}`) computed directly from
the Fréchet gradient `lossGrad` and expected Fréchet Hessian `lossHess` of
$l(x; \boldsymbol{\theta})$
at $\boldsymbol{\theta}^*$. -/
def lossEPRNormMatrix [Fintype X] (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ) (θStar : Fin D → ℝ) :
    Matrix X X ℝ :=
  eprNormMatrix P (fun x ↦ lossGrad l x θStar) (expectedHessian P (fun x ↦ lossHess l x θStar))

/-- Definitional unfolding of `lossEPRNormMatrix`. -/
theorem lossEPRNormMatrix_def [Fintype X] (P : X → ℝ) (l : X → (Fin D → ℝ) → ℝ)
    (θStar : Fin D → ℝ) :
    lossEPRNormMatrix P l θStar =
      eprNormMatrix P (fun x ↦ lossGrad l x θStar)
        (expectedHessian P (fun x ↦ lossHess l x θStar)) := by rfl

/-- The first-order asymptotic parameter shift
$-\boldsymbol{\Theta}^\dagger (\nabla_{\boldsymbol{\theta}}
\boldsymbol{l}(\boldsymbol{\theta}^*))^{\mathrm{T}} (\boldsymbol{\phi} - \boldsymbol{\phi}^*)$. -/
def firstOrderParamShift [Fintype X] (P : X → ℝ) (gradL : X → Fin D → ℝ)
    (Θ : Matrix (Fin D) (Fin D) ℝ) (φ : X → ℝ) : Fin D → ℝ :=
  - (Θ.covariancePseudoInverse *ᵥ
      ((weightedGradMatrix P gradL).transpose *ᵥ (φ - refInfoVec P)))

/-- Definitional unfolding of `firstOrderParamShift`. -/
theorem firstOrderParamShift_def [Fintype X] (P : X → ℝ) (gradL : X → Fin D → ℝ)
    (Θ : Matrix (Fin D) (Fin D) ℝ) (φ : X → ℝ) :
    firstOrderParamShift P gradL Θ φ =
      - (Θ.covariancePseudoInverse *ᵥ
          ((weightedGradMatrix P gradL).transpose *ᵥ (φ - refInfoVec P))) := by rfl

end ERMDefs

/-! ### Rank-one outer products, precision matrices, and scalar estimators -/

section ScalarDefs

variable {X : Type*}

/-- The rank-one outer product matrix $\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ with entries
$(\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}})_{x_1, x_2} = u(x_1) u(x_2)$. -/
def outerProd (u : X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun x₁ x₂ ↦ u x₁ * u x₂

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def (u : X → ℝ) :
    outerProd u = Matrix.of fun x₁ x₂ ↦ u x₁ * u x₂ := by rfl

/-- Entrywise evaluation of `outerProd`. -/
@[simp]
theorem outerProd_apply (u : X → ℝ) (x₁ x₂ : X) :
    outerProd u x₁ x₂ = u x₁ * u x₂ := by rfl

/-- Every rank-one outer product matrix $\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ is
symmetric. -/
theorem isSymm_outerProd (u : X → ℝ) : (outerProd u).IsSymm := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp [outerProd_apply, mul_comm]

/-- The transpose of $\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ is itself. -/
@[simp]
theorem transpose_outerProd (u : X → ℝ) : (outerProd u).transpose = outerProd u :=
  isSymm_outerProd u

/-- Scaling a vector by $s$ scales its rank-one outer product by $s^2$. -/
theorem outerProd_smul (s : ℝ) (u : X → ℝ) :
    outerProd (s • u) = (s ^ 2) • outerProd u := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp [outerProd_apply]; ring

/-- Multiplying $\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ by a vector $\boldsymbol{v}$ yields
$(\boldsymbol{u}^{\mathrm{T}} \boldsymbol{v}) \boldsymbol{u}$. -/
@[simp]
theorem outerProd_mulVec [Fintype X] (u v : X → ℝ) :
    outerProd u *ᵥ v = (u ⬝ᵥ v) • u := by
  ext x₁
  simp only [mulVec, dotProduct, outerProd_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x₂ _ ↦ by ring

/-- Left-multiplying $\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ by a row vector
$\boldsymbol{v}^{\mathrm{T}}$ yields $(\boldsymbol{v}^{\mathrm{T}} \boldsymbol{u})
\boldsymbol{u}^{\mathrm{T}}$. -/
@[simp]
theorem vecMul_outerProd [Fintype X] (v u : X → ℝ) :
    v ᵥ* outerProd u = (v ⬝ᵥ u) • u := by
  ext x₂
  simp only [vecMul, dotProduct, outerProd_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x₁ _ ↦ by ring

/-- Squaring a rank-one outer product satisfies
$(\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}})^2 =
(\boldsymbol{u}^{\mathrm{T}} \boldsymbol{u}) \boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$. -/
theorem outerProd_mul_outerProd_self [Fintype X] (u : X → ℝ) :
    outerProd u * outerProd u = (u ⬝ᵥ u) • outerProd u := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- If $\boldsymbol{u}^{\mathrm{T}} \boldsymbol{v} = 0$, then the rank-one outer products
$\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ and $\boldsymbol{v} \boldsymbol{v}^{\mathrm{T}}$ have
zero product. -/
theorem outerProd_mul_outerProd_of_ortho [Fintype X] {u v : X → ℝ} (huv : u ⬝ᵥ v = 0) :
    outerProd u * outerProd v = 0 := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.zero_apply]
  have hsum : (∑ x : X, u x₁ * u x * (v x * v x₂)) = u x₁ * (u ⬝ᵥ v) * v x₂ := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum, huv, mul_zero, zero_mul]

/-- The quadratic form $\boldsymbol{v}^{\mathrm{T}} (\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}})
\boldsymbol{v}$ equals $(\boldsymbol{u}^{\mathrm{T}} \boldsymbol{v})^2$. -/
theorem dotProduct_outerProd_mulVec [Fintype X] (u v : X → ℝ) :
    v ⬝ᵥ (outerProd u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
  rw [outerProd_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v u, sq]

/-- The trace of $\mathbf{H} (\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}})$ equals
$\boldsymbol{u}^{\mathrm{T}} \mathbf{H} \boldsymbol{u}$. -/
theorem trace_mul_outerProd [Fintype X] (H : Matrix X X ℝ) (u : X → ℝ) :
    (H * outerProd u).trace = u ⬝ᵥ (H *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply, dotProduct,
    mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ by ring

/-- The trace of $\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ equals
$\boldsymbol{u}^{\mathrm{T}} \boldsymbol{u}$. -/
@[simp]
theorem trace_outerProd [Fintype X] (u : X → ℝ) : (outerProd u).trace = u ⬝ᵥ u := by
  simp [Matrix.trace, Matrix.diag_apply, outerProd_apply, dotProduct]

/-- Every rank-one outer product matrix $\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}$ on a finite
index type is positive semidefinite. -/
theorem posSemidef_outerProd [Finite X] (u : X → ℝ) : (outerProd u).PosSemidef := by
  cases nonempty_fintype X
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_outerProd u) fun v ↦ ?_
  rw [star_trivial, dotProduct_outerProd_mulVec]
  exact sq_nonneg (u ⬝ᵥ v)

/-- The normalized rank-one orthogonal projection matrix
$\frac{\boldsymbol{u} \boldsymbol{u}^{\mathrm{T}}}{\boldsymbol{u}^{\mathrm{T}} \boldsymbol{u}}$. -/
def rankOneProj [Fintype X] (u : X → ℝ) : Matrix X X ℝ :=
  (u ⬝ᵥ u)⁻¹ • outerProd u

/-- Definitional unfolding of `rankOneProj`. -/
theorem rankOneProj_def [Fintype X] (u : X → ℝ) :
    rankOneProj u = (u ⬝ᵥ u)⁻¹ • outerProd u := by rfl

/-- For a unit vector $\boldsymbol{u}^{\mathrm{T}} \boldsymbol{u} = 1$, `rankOneProj u` coincides
with `outerProd u`. -/
@[simp]
theorem rankOneProj_of_dotProduct_eq_one [Fintype X] {u : X → ℝ} (hu : u ⬝ᵥ u = 1) :
    rankOneProj u = outerProd u := by
  simp [rankOneProj_def, hu]

/-- Every normalized rank-one projection matrix `rankOneProj u` is symmetric. -/
theorem isSymm_rankOneProj [Fintype X] (u : X → ℝ) : (rankOneProj u).IsSymm := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp [rankOneProj_def, outerProd_apply, mul_comm]

/-- The transpose of `rankOneProj u` is itself. -/
@[simp]
theorem transpose_rankOneProj [Fintype X] (u : X → ℝ) : (rankOneProj u).transpose = rankOneProj u :=
  isSymm_rankOneProj u

/-- Every normalized rank-one projection matrix `rankOneProj u` is idempotent. -/
@[simp]
theorem rankOneProj_mul_self [Fintype X] (u : X → ℝ) :
    rankOneProj u * rankOneProj u = rankOneProj u := by
  rw [rankOneProj_def, Matrix.smul_mul, Matrix.mul_smul, outerProd_mul_outerProd_self,
    smul_smul, smul_smul]
  by_cases h : u ⬝ᵥ u = 0
  · simp [h]
  · rw [inv_mul_cancel_right₀ h]

/-- Applying `rankOneProj u` to a vector $\boldsymbol{v}$ depends on $\boldsymbol{v}$ only through
$\boldsymbol{u}^{\mathrm{T}} \boldsymbol{v}$. -/
theorem rankOneProj_mulVec [Fintype X] (u v : X → ℝ) :
    rankOneProj u *ᵥ v = ((u ⬝ᵥ v) / (u ⬝ᵥ u)) • u := by
  rw [rankOneProj_def, smul_mulVec, outerProd_mulVec, smul_smul, div_eq_inv_mul]

/-- Every normalized rank-one projection matrix `rankOneProj u` is positive semidefinite. -/
theorem posSemidef_rankOneProj [Fintype X] (u : X → ℝ) : (rankOneProj u).PosSemidef := by
  rw [rankOneProj_def]
  have hnonneg : 0 ≤ (u ⬝ᵥ u)⁻¹ :=
    inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  exact (posSemidef_outerProd u).smul hnonneg

/-- The unit-normalized scalar-transmission precision matrix
$n_0 \mathbf{I} + \sum_{i=1}^k n_i \boldsymbol{\mu}_i \boldsymbol{\mu}_i^{\mathrm{T}}$. -/
def unitScalarPrecisionMatrix [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) : Matrix X X ℝ :=
  n₀ • (1 : Matrix X X ℝ) + ∑ i : Fin k, n i • outerProd (μ i)

/-- Definitional unfolding of `unitScalarPrecisionMatrix`. -/
theorem unitScalarPrecisionMatrix_def [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) :
    unitScalarPrecisionMatrix n₀ n μ =
      n₀ • (1 : Matrix X X ℝ) + ∑ i : Fin k, n i • outerProd (μ i) := by rfl

/-- When $n_0 > 0$ and $n_i \ge 0$ for all $i$, `unitScalarPrecisionMatrix n₀ n μ` is positive
definite. -/
theorem posDef_unitScalarPrecisionMatrix [Finite X] [DecidableEq X] {k : ℕ} {n₀ : ℝ}
    {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) :
    (unitScalarPrecisionMatrix n₀ n μ).PosDef := by
  cases nonempty_fintype X
  rw [unitScalarPrecisionMatrix_def]
  exact (PosDef.one.smul hn₀).add_posSemidef
    (posSemidef_sum Finset.univ fun i _ ↦ (posSemidef_outerProd (μ i)).smul (hn i))

/-- The scalar-transmission precision (Fisher information) matrix
$A(\boldsymbol{\mu}) = n_0 \mathbf{I} + \sum_{i=1}^k n_i \frac{\boldsymbol{\mu}_i
\boldsymbol{\mu}_i^{\mathrm{T}}}{\boldsymbol{\mu}_i^{\mathrm{T}} \boldsymbol{\mu}_i}$. -/
def scalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) : Matrix X X ℝ :=
  n₀ • (1 : Matrix X X ℝ) + ∑ i : Fin k, n i • rankOneProj (μ i)

/-- Definitional unfolding of `scalarPrecisionMatrix`. -/
theorem scalarPrecisionMatrix_def [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) :
    scalarPrecisionMatrix n₀ n μ =
      n₀ • (1 : Matrix X X ℝ) + ∑ i : Fin k, n i • rankOneProj (μ i) := by rfl

/-- When $n_0 > 0$ and $n_i \ge 0$ for all $i$, `scalarPrecisionMatrix n₀ n μ` is positive
definite. -/
theorem posDef_scalarPrecisionMatrix [Fintype X] [DecidableEq X] {k : ℕ} {n₀ : ℝ} {n : Fin k → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (μ : Fin k → X → ℝ) :
    (scalarPrecisionMatrix n₀ n μ).PosDef := by
  rw [scalarPrecisionMatrix_def]
  exact (PosDef.one.smul hn₀).add_posSemidef
    (posSemidef_sum Finset.univ fun i _ ↦ (posSemidef_rankOneProj (μ i)).smul (hn i))

/-- The sample-size-weighted maximum likelihood estimator for scalar transmission. -/
def scalarMLE [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) : X → ℝ :=
  (scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
    (n₀ • φHat₀ + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ φHat i))

/-- Definitional unfolding of `scalarMLE`. -/
theorem scalarMLE_def [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    scalarMLE n₀ n μ φHat₀ φHat =
      (scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
        (n₀ • φHat₀ + ∑ i : Fin k, n i • (rankOneProj (μ i) *ᵥ φHat i)) := by rfl

/-- The unweighted expression from eq. (16) (`\label{eq:tre}`) omitting $n_i$ in the second sum. -/
def scalarMLELiteral [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) : X → ℝ :=
  (scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
    (n₀ • φHat₀ + ∑ i : Fin k, rankOneProj (μ i) *ᵥ φHat i)

/-- Definitional unfolding of `scalarMLELiteral`. -/
theorem scalarMLELiteral_def [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    scalarMLELiteral n₀ n μ φHat₀ φHat =
      (scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
        (n₀ • φHat₀ + ∑ i : Fin k, rankOneProj (μ i) *ᵥ φHat i) := by rfl

/-- The sample-size-weighted scalar MLE written directly as a function of the transmitted
observations $(\hat{\boldsymbol{\phi}}_0, s_1, \dots, s_k) \in \mathbb{R}^{\mathcal{X}} \times
\mathbb{R}^k$, where $s_i = \boldsymbol{\mu}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i$. -/
def scalarMLEFromObs [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (z : (X → ℝ) × (Fin k → ℝ)) : X → ℝ :=
  (scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
    (n₀ • z.1 + ∑ i : Fin k, (n i * z.2 i / (μ i ⬝ᵥ μ i)) • μ i)

/-- Definitional unfolding of `scalarMLEFromObs`. -/
theorem scalarMLEFromObs_def [Fintype X] [DecidableEq X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (z : (X → ℝ) × (Fin k → ℝ)) :
    scalarMLEFromObs n₀ n μ z =
      (scalarPrecisionMatrix n₀ n μ)⁻¹ *ᵥ
        (n₀ • z.1 + ∑ i : Fin k, (n i * z.2 i / (μ i ⬝ᵥ μ i)) • μ i) := by rfl

/-- The joint Gaussian probability distribution of the observations
$(\hat{\boldsymbol{\phi}}_0, s_1, \dots, s_k)$ under parameter $\boldsymbol{\phi}^*$, where
$\hat{\boldsymbol{\phi}}_0 \sim \mathcal{N}(\boldsymbol{\phi}^*, n_0^{-1} \mathbf{I})$ and
$s_i = \boldsymbol{\mu}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i \sim
\mathcal{N}(\boldsymbol{\mu}_i^{\mathrm{T}} \boldsymbol{\phi}^*,
\|\boldsymbol{\mu}_i\|^2 / n_i)$ are independent. -/
def scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (φStar : X → ℝ) : Measure ((X → ℝ) × (Fin k → ℝ)) :=
  (gaussianInfoMeasure n₀ φStar).prod
    (Measure.pi fun i ↦ gaussianReal (μ i ⬝ᵥ φStar) (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i)))

/-- Definitional unfolding of `scalarObsMeasure`. -/
theorem scalarObsMeasure_def [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (φStar : X → ℝ) :
    scalarObsMeasure n₀ n μ φStar =
      (gaussianInfoMeasure n₀ φStar).prod
        (Measure.pi fun i ↦ gaussianReal (μ i ⬝ᵥ φStar) (Real.toNNReal ((μ i ⬝ᵥ μ i) / n i))) := by
  rfl

/-- `scalarObsMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_scalarObsMeasure [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φStar : X → ℝ) :
    IsProbabilityMeasure (scalarObsMeasure n₀ n μ φStar) := by
  rw [scalarObsMeasure_def]
  infer_instance

/-- The negative Gaussian log-likelihood quadratic objective for scalar transmission. -/
def scalarNegLogLikelihood [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) : ℝ :=
  (n₀ / 2) * ((φHat₀ - φ) ⬝ᵥ (φHat₀ - φ)) +
    ∑ i : Fin k, (n i / 2) * ((φHat i - φ) ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - φ)))

/-- Definitional unfolding of `scalarNegLogLikelihood`. -/
theorem scalarNegLogLikelihood_def [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) :
    scalarNegLogLikelihood n₀ n μ φHat₀ φHat φ =
      (n₀ / 2) * ((φHat₀ - φ) ⬝ᵥ (φHat₀ - φ)) +
        ∑ i : Fin k, (n i / 2) * ((φHat i - φ) ⬝ᵥ (rankOneProj (μ i) *ᵥ (φHat i - φ))) := by rfl

/-- General linear estimator of $\boldsymbol{\phi}^*$ from $\hat{\boldsymbol{\phi}}_0$ and
transmitted scalar statistics $s_i = \boldsymbol{\mu}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i$. -/
def linearScalarEstimator [Fintype X] {k : ℕ} (μ : Fin k → X → ℝ) (L₀ : Matrix X X ℝ)
    (w : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) : X → ℝ :=
  L₀ *ᵥ φHat₀ + ∑ i : Fin k, (μ i ⬝ᵥ φHat i) • w i

/-- Definitional unfolding of `linearScalarEstimator`. -/
theorem linearScalarEstimator_def [Fintype X] {k : ℕ} (μ : Fin k → X → ℝ) (L₀ : Matrix X X ℝ)
    (w : Fin k → X → ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    linearScalarEstimator μ L₀ w φHat₀ φHat =
      L₀ *ᵥ φHat₀ + ∑ i : Fin k, (μ i ⬝ᵥ φHat i) • w i := by rfl

/-- Unbiasedness condition $\mathbf{L}_0 + \sum_{i=1}^k \boldsymbol{w}_i
\boldsymbol{\mu}_i^{\mathrm{T}} = \mathbf{I}$ for a linear scalar-transmission estimator. -/
def IsUnbiasedLinearScalarEstimator [DecidableEq X] {k : ℕ} (μ : Fin k → X → ℝ)
    (L₀ : Matrix X X ℝ) (w : Fin k → X → ℝ) : Prop :=
  L₀ + ∑ i : Fin k, Matrix.of (fun x₁ x₂ ↦ w i x₁ * μ i x₂) = 1

/-- Definitional unfolding of `IsUnbiasedLinearScalarEstimator`. -/
theorem isUnbiasedLinearScalarEstimator_def [DecidableEq X] {k : ℕ} (μ : Fin k → X → ℝ)
    (L₀ : Matrix X X ℝ) (w : Fin k → X → ℝ) :
    IsUnbiasedLinearScalarEstimator μ L₀ w ↔
      L₀ + ∑ i : Fin k, Matrix.of (fun x₁ x₂ ↦ w i x₁ * μ i x₂) = 1 := by rfl

/-- The covariance matrix of a linear scalar-transmission estimator $(\mathbf{L}_0, \boldsymbol{w})$
under independent observations $\mathrm{Cov}(\hat{\boldsymbol{\phi}}_0) = n_0^{-1} \mathbf{I}$ and
$\mathrm{Cov}(\hat{\boldsymbol{\phi}}_i) = n_i^{-1} \mathbf{I}$. -/
def linearScalarCovMatrix [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (L₀ : Matrix X X ℝ) (w : Fin k → X → ℝ) : Matrix X X ℝ :=
  n₀⁻¹ • (L₀ * L₀.transpose) +
    ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • outerProd (w i)

/-- Definitional unfolding of `linearScalarCovMatrix`. -/
theorem linearScalarCovMatrix_def [Fintype X] {k : ℕ} (n₀ : ℝ) (n : Fin k → ℝ) (μ : Fin k → X → ℝ)
    (L₀ : Matrix X X ℝ) (w : Fin k → X → ℝ) :
    linearScalarCovMatrix n₀ n μ L₀ w =
      n₀⁻¹ • (L₀ * L₀.transpose) +
        ∑ i : Fin k, ((μ i ⬝ᵥ μ i) / n i) • outerProd (w i) := by rfl

end ScalarDefs

/-! ### Spectral reduction, partitions, and vector transmission definitions -/

section SpectralAndPartitionDefs

variable {X : Type*}

/-- A tuple of vectors $v : \mathrm{Fin}\, d \to \mathcal{X} \to \mathbb{R}$ and scalars
$\lambda : \mathrm{Fin}\, d \to \mathbb{R}$ forms a complete orthonormal eigenbasis for a matrix
$\mathbf{H} : \mathrm{Matrix}\, \mathcal{X}\, \mathcal{X}\, \mathbb{R}$. -/
structure IsOrthonormalEigenbasis [Fintype X] [DecidableEq X] {d : ℕ} (H : Matrix X X ℝ)
    (lam : Fin d → ℝ) (v : Fin d → X → ℝ) : Prop where
  /-- Orthonormality of the eigenvectors $\{\boldsymbol{v}_j\}_{j=1}^d$. -/
  ortho : ∀ j₁ j₂ : Fin d, v j₁ ⬝ᵥ v j₂ = if j₁ = j₂ then 1 else 0
  /-- Resolution of the identity $\sum_{j=1}^d \boldsymbol{v}_j \boldsymbol{v}_j^{\mathrm{T}} =
  \mathbf{I}$. -/
  sum_outerProd : ∑ j : Fin d, outerProd (v j) = 1
  /-- Spectral decomposition $\mathbf{H} = \sum_{j=1}^d \lambda_j
  \boldsymbol{v}_j \boldsymbol{v}_j^{\mathrm{T}}$. -/
  spectral : H = ∑ j : Fin d, lam j • outerProd (v j)

/-- The discrete eigenvalue-allocation objective of eq. (19) (`\label{eq:oiu}`):
$$\sum_{j=1}^{|\mathcal{X}|} \frac{\lambda_j}{n_0 + \sum_{i=1}^k \mathds{1}\{c_i = j\} n_i}.$$ -/
def discreteScalarEPR {d k : ℕ} (lam : Fin d → ℝ) (n₀ : ℝ) (n : Fin k → ℝ)
    (c : Fin k → Fin d) : ℝ :=
  ∑ j : Fin d, lam j / (n₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), n i)

/-- Definitional unfolding of `discreteScalarEPR`. -/
theorem discreteScalarEPR_def {d k : ℕ} (lam : Fin d → ℝ) (n₀ : ℝ) (n : Fin k → ℝ)
    (c : Fin k → Fin d) :
    discreteScalarEPR lam n₀ n c =
      ∑ j : Fin d, lam j / (n₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), n i) := by rfl

/-- Single-node discrete EPR objective (Proposition 4, eq. (20) `\label{eq:ggt}`). -/
def singleNodeEPR {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ : ℝ) (c₁ : Fin d) : ℝ :=
  lam c₁ / (n₀ + n₁) + ∑ j ∈ Finset.univ.erase c₁, lam j / n₀

/-- Definitional unfolding of `singleNodeEPR`. -/
theorem singleNodeEPR_def {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ : ℝ) (c₁ : Fin d) :
    singleNodeEPR lam n₀ n₁ c₁ =
      lam c₁ / (n₀ + n₁) + ∑ j ∈ Finset.univ.erase c₁, lam j / n₀ := by rfl

/-- Two-node discrete EPR objective under Strategy (a), $c_1 \ne c_2$ (Proposition 5, eq. (21a)
`\label{eq:fgt}`). -/
def twoNodeDiffEPR {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ n₂ : ℝ) (c₁ c₂ : Fin d) : ℝ :=
  lam c₁ / (n₀ + n₁) + lam c₂ / (n₀ + n₂) +
    ∑ j ∈ (Finset.univ.erase c₁).erase c₂, lam j / n₀

/-- Definitional unfolding of `twoNodeDiffEPR`. -/
theorem twoNodeDiffEPR_def {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ n₂ : ℝ) (c₁ c₂ : Fin d) :
    twoNodeDiffEPR lam n₀ n₁ n₂ c₁ c₂ =
      lam c₁ / (n₀ + n₁) + lam c₂ / (n₀ + n₂) +
        ∑ j ∈ (Finset.univ.erase c₁).erase c₂, lam j / n₀ := by rfl

/-- Two-node discrete EPR objective under Strategy (b), $c_1 = c_2$ (Proposition 5, eq. (21b)
`\label{eq:fgtt}`). -/
def twoNodeSameEPR {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ n₂ : ℝ) (c₁ : Fin d) : ℝ :=
  lam c₁ / (n₀ + n₁ + n₂) + ∑ j ∈ Finset.univ.erase c₁, lam j / n₀

/-- Definitional unfolding of `twoNodeSameEPR`. -/
theorem twoNodeSameEPR_def {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ n₂ : ℝ) (c₁ : Fin d) :
    twoNodeSameEPR lam n₀ n₁ n₂ c₁ =
      lam c₁ / (n₀ + n₁ + n₂) + ∑ j ∈ Finset.univ.erase c₁, lam j / n₀ := by rfl

/-- The eigenvalue-permutation objective of eq. (24) (`\label{eq:asd}`):
$\sum_{j=1}^d \frac{\lambda_{\sigma(j)}}{n_0 + w_j}$. -/
def partitionPermObjective {d : ℕ} (lam : Fin d → ℝ) (n₀ : ℝ) (w : Fin d → ℝ)
    (σ : Equiv.Perm (Fin d)) : ℝ :=
  ∑ j : Fin d, lam (σ j) / (n₀ + w j)

/-- Definitional unfolding of `partitionPermObjective`. -/
theorem partitionPermObjective_def {d : ℕ} (lam : Fin d → ℝ) (n₀ : ℝ) (w : Fin d → ℝ)
    (σ : Equiv.Perm (Fin d)) :
    partitionPermObjective lam n₀ w σ = ∑ j : Fin d, lam (σ j) / (n₀ + w j) := by rfl

/-- Zero-padded block sample weights for an indexed family of $r$ node subsets
$t : \mathrm{Fin}\, r \to \mathrm{Finset}\, (\mathrm{Fin}\, k)$. -/
def paddedBlockWeights {k r d : ℕ} (n : Fin k → ℝ) (t : Fin r → Finset (Fin k))
    (j : Fin d) : ℝ :=
  if h : j.val < r then ∑ i ∈ t ⟨j.val, h⟩, n i else 0

/-- Definitional unfolding of `paddedBlockWeights`. -/
theorem paddedBlockWeights_def {k r d : ℕ} (n : Fin k → ℝ) (t : Fin r → Finset (Fin k))
    (j : Fin d) :
    paddedBlockWeights n t j = if h : j.val < r then ∑ i ∈ t ⟨j.val, h⟩, n i else 0 := by rfl

/-- Evaluating `paddedBlockWeights` on an index $j < r$. -/
@[simp]
theorem paddedBlockWeights_of_lt {k r d : ℕ} (n : Fin k → ℝ) (t : Fin r → Finset (Fin k))
    {j : Fin d} (hj : j.val < r) :
    paddedBlockWeights n t j = ∑ i ∈ t ⟨j.val, hj⟩, n i := by
  simp [paddedBlockWeights_def, hj]

/-- Evaluating `paddedBlockWeights` on an index $j \ge r$. -/
@[simp]
theorem paddedBlockWeights_of_ge {k r d : ℕ} (n : Fin k → ℝ) (t : Fin r → Finset (Fin k))
    {j : Fin d} (hj : r ≤ j.val) :
    paddedBlockWeights n t j = 0 := by
  have hnot : ¬ j.val < r := not_lt.mpr hj
  simp [paddedBlockWeights_def, hnot]

/-- **Definition 8**: A literal set-of-subsets $m$-th partition $\mathcal{T}_m$ of a finite index
type $T$ satisfying (1) $\emptyset \notin \mathcal{T}_m$, (2) $\bigcup_{A \in \mathcal{T}_m} A = T$,
and (3) $\sum_{A \in \mathcal{T}_m} \mathds{1}\{t \in A\} = m$ for all $t \in T$. -/
@[mk_iff]
structure IsMthPartition {T : Type*} [Fintype T] [DecidableEq T] (m : ℕ)
    (𝒯 : Finset (Finset T)) : Prop where
  /-- Condition (1): the empty set is not a member of $\mathcal{T}_m$. -/
  empty_notMem : ∅ ∉ 𝒯
  /-- Condition (2): the union of all blocks in $\mathcal{T}_m$ equals $T$. -/
  biUnion_eq_univ : 𝒯.biUnion id = Finset.univ
  /-- Condition (3): every element $t \in T$ belongs to exactly $m$ blocks of $\mathcal{T}_m$. -/
  card_filter_mem_eq : ∀ t : T, (𝒯.filter (fun A ↦ t ∈ A)).card = m

instance instDecidable_isMthPartition {T : Type*} [Fintype T] [DecidableEq T] (m : ℕ)
    (𝒯 : Finset (Finset T)) : Decidable (IsMthPartition m 𝒯) :=
  decidable_of_iff' _ (isMthPartition_iff m 𝒯)

/-- An indexed $m$-th partition of a finite set $T$ into $r$ nonempty blocks (allowing repeated
node subsets when distinct eigenvectors are allocated to the same subset of nodes). -/
structure IsIndexedMthPartition {T : Type*} [Fintype T] [DecidableEq T] {r : ℕ}
    (m : ℕ) (t : Fin r → Finset T) : Prop where
  /-- Condition (1): every block $t_j$ is nonempty. -/
  nonempty : ∀ j : Fin r, (t j).Nonempty
  /-- Condition (2): the union of the blocks equals $T$. -/
  biUnion_eq_univ : Finset.univ.biUnion t = Finset.univ
  /-- Condition (3): every element $a \in T$ appears in exactly $m$ blocks. -/
  card_filter_mem_eq : ∀ a : T, (Finset.univ.filter (fun j : Fin r ↦ a ∈ t j)).card = m

/-- The collection $\mathcal{Q}$ of all standard ($1$-th) partitions of $\{1, \dots, k\}$ searched
by Algorithm 1 (`\label{alg:1}`). -/
def allSetPartitions (k : ℕ) : Finset (Finset (Finset (Fin k))) :=
  (Finset.univ : Finset (Finset (Finset (Fin k)))).filter (IsMthPartition 1)

/-- Definitional unfolding of `allSetPartitions`. -/
theorem allSetPartitions_def (k : ℕ) :
    allSetPartitions k =
      (Finset.univ : Finset (Finset (Finset (Fin k)))).filter (IsMthPartition 1) := by rfl

/-- Membership in `allSetPartitions k` is equivalent to `IsMthPartition 1`. -/
@[simp]
theorem mem_allSetPartitions_iff {k : ℕ} (𝒯 : Finset (Finset (Fin k))) :
    𝒯 ∈ allSetPartitions k ↔ IsMthPartition 1 𝒯 := by
  simp [allSetPartitions_def]

/-- The subspace projection matrix $\bm{F}_i (\bm{F}_i^{\mathrm{T}} \bm{F}_i)^{-1}
\bm{F}_i^{\mathrm{T}}$ onto the column space of a statistic matrix
$\bm{F}_i : \mathrm{Matrix}\, \mathcal{X}\, (\mathrm{Fin}\, m)\, \mathbb{R}$. -/
def vectorProjMatrix [Fintype X] {m : ℕ} (F : Matrix X (Fin m) ℝ) : Matrix X X ℝ :=
  F * (F.transpose * F)⁻¹ * F.transpose

/-- Definitional unfolding of `vectorProjMatrix`. -/
theorem vectorProjMatrix_def [Fintype X] {m : ℕ} (F : Matrix X (Fin m) ℝ) :
    vectorProjMatrix F = F * (F.transpose * F)⁻¹ * F.transpose := by rfl

/-- The vector-transmission precision matrix
$n_0 \mathbf{I} + \sum_{i=1}^k n_i \bm{F}_i (\bm{F}_i^{\mathrm{T}} \bm{F}_i)^{-1}
\bm{F}_i^{\mathrm{T}}$. -/
def vectorPrecisionMatrix [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) : Matrix X X ℝ :=
  n₀ • (1 : Matrix X X ℝ) + ∑ i : Fin k, n i • vectorProjMatrix (F i)

/-- Definitional unfolding of `vectorPrecisionMatrix`. -/
theorem vectorPrecisionMatrix_def [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) :
    vectorPrecisionMatrix n₀ n F =
      n₀ • (1 : Matrix X X ℝ) + ∑ i : Fin k, n i • vectorProjMatrix (F i) := by rfl

/-- The orthonormalized vector-transmission precision matrix
$n_0 \mathbf{I} + \sum_{i=1}^k \sum_{j=1}^m n_i
\boldsymbol{\mu}_i^{(j)} \boldsymbol{\mu}_i^{(j)\mathrm{T}}$. -/
def orthonormalVectorPrecisionMatrix [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → Fin m → X → ℝ) : Matrix X X ℝ :=
  n₀ • (1 : Matrix X X ℝ) +
    ∑ i : Fin k, ∑ j : Fin m, n i • outerProd (μ i j)

/-- Definitional unfolding of `orthonormalVectorPrecisionMatrix`. -/
theorem orthonormalVectorPrecisionMatrix_def [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (μ : Fin k → Fin m → X → ℝ) :
    orthonormalVectorPrecisionMatrix n₀ n μ =
      n₀ • (1 : Matrix X X ℝ) +
        ∑ i : Fin k, ∑ j : Fin m, n i • outerProd (μ i j) := by rfl

/-- The sample-size-weighted maximum likelihood estimator for vector transmission (repaired eq. (25)
`\label{eq:plk}`). -/
def vectorMLE [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) : X → ℝ :=
  (vectorPrecisionMatrix n₀ n F)⁻¹ *ᵥ
    (n₀ • φHat₀ + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ φHat i))

/-- Definitional unfolding of `vectorMLE`. -/
theorem vectorMLE_def [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    vectorMLE n₀ n F φHat₀ φHat =
      (vectorPrecisionMatrix n₀ n F)⁻¹ *ᵥ
        (n₀ • φHat₀ + ∑ i : Fin k, n i • (vectorProjMatrix (F i) *ᵥ φHat i)) := by rfl

/-- The unweighted expression from eq. (25) (`\label{eq:plk}`) omitting $n_i$ in the second sum. -/
def vectorMLELiteral [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) : X → ℝ :=
  (vectorPrecisionMatrix n₀ n F)⁻¹ *ᵥ
    (n₀ • φHat₀ + ∑ i : Fin k, vectorProjMatrix (F i) *ᵥ φHat i)

/-- Definitional unfolding of `vectorMLELiteral`. -/
theorem vectorMLELiteral_def [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    vectorMLELiteral n₀ n F φHat₀ φHat =
      (vectorPrecisionMatrix n₀ n F)⁻¹ *ᵥ
        (n₀ • φHat₀ + ∑ i : Fin k, vectorProjMatrix (F i) *ᵥ φHat i) := by rfl

/-- The negative Gaussian log-likelihood objective for vector transmission. -/
def vectorNegLogLikelihood [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) : ℝ :=
  (n₀ / 2) * ((φHat₀ - φ) ⬝ᵥ (φHat₀ - φ)) +
    ∑ i : Fin k, (n i / 2) * ((φHat i - φ) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - φ)))

/-- Definitional unfolding of `vectorNegLogLikelihood`. -/
theorem vectorNegLogLikelihood_def [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) (φ : X → ℝ) :
    vectorNegLogLikelihood n₀ n F φHat₀ φHat φ =
      (n₀ / 2) * ((φHat₀ - φ) ⬝ᵥ (φHat₀ - φ)) +
        ∑ i : Fin k, (n i / 2) *
          ((φHat i - φ) ⬝ᵥ (vectorProjMatrix (F i) *ᵥ (φHat i - φ))) := by rfl

/-- The sample-size-weighted vector MLE written directly as a function of the transmitted
observations $(\hat{\boldsymbol{\phi}}_0, \boldsymbol{s}_1, \dots, \boldsymbol{s}_k)$ where
$\boldsymbol{s}_i = \bm{F}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i \in \mathbb{R}^m$. -/
def vectorMLEFromObs [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (z : (X → ℝ) × (Fin k → Fin m → ℝ)) : X → ℝ :=
  (vectorPrecisionMatrix n₀ n F)⁻¹ *ᵥ
    (n₀ • z.1 + ∑ i : Fin k, n i • ((F i * ((F i).transpose * F i)⁻¹) *ᵥ z.2 i))

/-- Definitional unfolding of `vectorMLEFromObs`. -/
theorem vectorMLEFromObs_def [Fintype X] [DecidableEq X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (z : (X → ℝ) × (Fin k → Fin m → ℝ)) :
    vectorMLEFromObs n₀ n F z =
      (vectorPrecisionMatrix n₀ n F)⁻¹ *ᵥ
        (n₀ • z.1 + ∑ i : Fin k, n i • ((F i * ((F i).transpose * F i)⁻¹) *ᵥ z.2 i)) := by rfl

/-- The joint Gaussian probability distribution of the vector-transmission observations
$(\hat{\boldsymbol{\phi}}_0, \boldsymbol{s}_1, \dots, \boldsymbol{s}_k)$ when each $\bm{F}_i$
has orthonormal columns, so $\boldsymbol{s}_i = \bm{F}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i
\sim \mathcal{N}(\bm{F}_i^{\mathrm{T}} \boldsymbol{\phi}^*, n_i^{-1} \mathbf{I}_m)$. -/
def vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) :
    Measure ((X → ℝ) × (Fin k → Fin m → ℝ)) :=
  (gaussianInfoMeasure n₀ φStar).prod
    (Measure.pi fun i ↦ Measure.pi fun j ↦
      gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹))

/-- Definitional unfolding of `vectorObsMeasure`. -/
theorem vectorObsMeasure_def [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) :
    vectorObsMeasure n₀ n F φStar =
      (gaussianInfoMeasure n₀ φStar).prod
        (Measure.pi fun i ↦ Measure.pi fun j ↦
          gaussianReal (((F i).transpose *ᵥ φStar) j) (Real.toNNReal (n i)⁻¹)) := by rfl

/-- `vectorObsMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_vectorObsMeasure [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (φStar : X → ℝ) :
    IsProbabilityMeasure (vectorObsMeasure n₀ n F φStar) := by
  rw [vectorObsMeasure_def]
  infer_instance

/-- General linear estimator of $\boldsymbol{\phi}^*$ from $\hat{\boldsymbol{\phi}}_0$ and
transmitted vector statistics $\boldsymbol{s}_i = \bm{F}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i$.
-/
def linearVectorEstimator [Fintype X] {k m : ℕ} (F : Fin k → Matrix X (Fin m) ℝ)
    (L₀ : Matrix X X ℝ) (W : Fin k → Matrix X (Fin m) ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) : X → ℝ :=
  L₀ *ᵥ φHat₀ + ∑ i : Fin k, W i *ᵥ ((F i).transpose *ᵥ φHat i)

/-- Definitional unfolding of `linearVectorEstimator`. -/
theorem linearVectorEstimator_def [Fintype X] {k m : ℕ} (F : Fin k → Matrix X (Fin m) ℝ)
    (L₀ : Matrix X X ℝ) (W : Fin k → Matrix X (Fin m) ℝ)
    (φHat₀ : X → ℝ) (φHat : Fin k → X → ℝ) :
    linearVectorEstimator F L₀ W φHat₀ φHat =
      L₀ *ᵥ φHat₀ + ∑ i : Fin k, W i *ᵥ ((F i).transpose *ᵥ φHat i) := by rfl

/-- Unbiasedness condition $\mathbf{L}_0 + \sum_{i=1}^k \mathbf{W}_i \bm{F}_i^{\mathrm{T}} =
\mathbf{I}$ for a linear vector-transmission estimator. -/
def IsUnbiasedLinearVectorEstimator [DecidableEq X] {k m : ℕ}
    (F : Fin k → Matrix X (Fin m) ℝ) (L₀ : Matrix X X ℝ)
    (W : Fin k → Matrix X (Fin m) ℝ) : Prop :=
  L₀ + ∑ i : Fin k, W i * (F i).transpose = 1

/-- Definitional unfolding of `IsUnbiasedLinearVectorEstimator`. -/
theorem isUnbiasedLinearVectorEstimator_def [DecidableEq X] {k m : ℕ}
    (F : Fin k → Matrix X (Fin m) ℝ) (L₀ : Matrix X X ℝ)
    (W : Fin k → Matrix X (Fin m) ℝ) :
    IsUnbiasedLinearVectorEstimator F L₀ W ↔
      L₀ + ∑ i : Fin k, W i * (F i).transpose = 1 := by rfl

/-- The covariance matrix of a linear vector-transmission estimator $(\mathbf{L}_0, \mathbf{W})$
under independent observations $\mathrm{Cov}(\hat{\boldsymbol{\phi}}_0) = n_0^{-1} \mathbf{I}$ and
$\mathrm{Cov}(\bm{F}_i^{\mathrm{T}} \hat{\boldsymbol{\phi}}_i) =
n_i^{-1} \bm{F}_i^{\mathrm{T}} \bm{F}_i$. -/
def linearVectorCovMatrix [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (L₀ : Matrix X X ℝ)
    (W : Fin k → Matrix X (Fin m) ℝ) : Matrix X X ℝ :=
  n₀⁻¹ • (L₀ * L₀.transpose) +
    ∑ i : Fin k, (n i)⁻¹ • (W i * ((F i).transpose * F i) * (W i).transpose)

/-- Definitional unfolding of `linearVectorCovMatrix`. -/
theorem linearVectorCovMatrix_def [Fintype X] {k m : ℕ} (n₀ : ℝ) (n : Fin k → ℝ)
    (F : Fin k → Matrix X (Fin m) ℝ) (L₀ : Matrix X X ℝ)
    (W : Fin k → Matrix X (Fin m) ℝ) :
    linearVectorCovMatrix n₀ n F L₀ W =
      n₀⁻¹ • (L₀ * L₀.transpose) +
        ∑ i : Fin k, (n i)⁻¹ • (W i * ((F i).transpose * F i) * (W i).transpose) := by rfl

/-- The discrete vector-transmission EPR objective when node $i$'s $j$-th orthonormal column is
allocated to eigenvector $\boldsymbol{v}_{c(i, j)}$. -/
def discreteVectorEPR {d k m : ℕ} (lam : Fin d → ℝ) (n₀ : ℝ) (n : Fin k → ℝ)
    (c : Fin k → Fin m → Fin d) : ℝ :=
  ∑ l : Fin d,
    lam l / (n₀ + ∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i)

/-- Definitional unfolding of `discreteVectorEPR`. -/
theorem discreteVectorEPR_def {d k m : ℕ} (lam : Fin d → ℝ) (n₀ : ℝ) (n : Fin k → ℝ)
    (c : Fin k → Fin m → Fin d) :
    discreteVectorEPR lam n₀ n c =
      ∑ l : Fin d,
        lam l / (n₀ + ∑ i : Fin k, ∑ _ ∈ Finset.univ.filter (fun j ↦ c i j = l), n i) := by rfl

end SpectralAndPartitionDefs

end Papers.arxiv_2205_06515
