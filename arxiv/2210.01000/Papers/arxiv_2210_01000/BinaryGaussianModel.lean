module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of
   Training Deep Learning Classification Systems", arXiv:2210.01000 (v1),
   https://arxiv.org/abs/2210.01000. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2210_01000.ErrorProbabilityBounds
public import Papers.arxiv_2210_01000.Preliminaries
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Mutual Information and Error Probability Bounds for Binary Gaussian Classification

Formalization of Section 7 (`\label{Sec:BinaryClassificationDataModel}`) and Appendices A8–A9 of
Yi, Zhang, Chen, Liu, and Shao (2022), *Mutual Information Learned Classifiers: an
Information-theoretic Viewpoint of Training Deep Learning Classification Systems*
(`arXiv:2210.01000v1`), proved under standard Lean axioms.

## Main declarations

* **Quadratic form expectations**: `integral_quadForm_multivariateGaussian`,
  `integral_sub_quadForm_multivariateGaussian`, `integral_add_quadForm_multivariateGaussian`,
  `integral_mahalanobis_multivariateGaussian`, `integral_sub_mahalanobis_multivariateGaussian`,
  `integral_add_mahalanobis_multivariateGaussian`.
* **Binary Gaussian model**: `classSign`, `binaryGaussianJointDensity`,
  `binaryGaussianJointDensity_nonneg`, `integrable_binaryGaussianJointDensity`,
  `marginalProb_binaryGaussianJointDensity`, `sum_integral_binaryGaussianJointDensity`,
  `integrable_binaryGaussianJointDensity_mul_log`,
  `integrable_marginalDensity_binaryGaussianJointDensity_mul_log`,
  `fst_jointMeasure_binaryGaussianJointDensity`, `condDistrib_binaryGaussianJointDensity_zero`,
  `condDistrib_binaryGaussianJointDensity_one`, `condDiffEntropy_binaryGaussianJointDensity`,
  `discEntropy_binaryGaussianJointDensity`, `hybridMutualInfo_binaryGaussianJointDensity_eq_toReal`.
* **Mutual information bounds**: `binaryGaussianMutualInfo_le`,
  `toReal_mutualInfo_binaryGaussianJointDensity_le`, `binaryGaussianMutualInfo_ge_repaired`,
  `toReal_mutualInfo_binaryGaussianJointDensity_ge_repaired`,
  `exists_quadForm_paper_formula_false`, `exists_binaryGaussian_paper_lower_bound_false`.
* **Error probability lower bounds**: `binaryGaussian_errorProb_ge`,
  `binaryGaussian_errorProb_ge_of_classifier`, `binaryGaussian_errorProb_ge_closedForm`,
  `binaryGaussian_errorProb_ge_of_classifier_closedForm`.
* **Non-vacuity witnesses**: `binaryWitnessQ`, `binaryWitnessMu`, `binaryWitnessSigma`,
  `binaryWitnessDensity`, `hybridMutualInfo_binaryWitness_pos`,
  `binaryWitness_mutualInfo_strict_bounds`, `binaryWitness_errorProb_strict`,
  `binaryNontrivialErrorWitness_strict`.

## Source correspondence

* `\label{Lem:QuadraticFormExpectation}` & Appendix A8: `integral_quadForm_multivariateGaussian`,
  `integral_sub_quadForm_multivariateGaussian`, `integral_add_quadForm_multivariateGaussian`.
* `\label{Defn:BinaryClassificationDataModel}`: `classSign`, `binaryGaussianJointDensity`,
  `fst_jointMeasure_binaryGaussianJointDensity`, `condDistrib_binaryGaussianJointDensity_zero`,
  `condDistrib_binaryGaussianJointDensity_one`, `condDiffEntropy_binaryGaussianJointDensity`,
  `discEntropy_binaryGaussianJointDensity`.
* `\label{Thm:BinaryClassificationDataModelTruthMI}` & Appendix A9:
  `binaryGaussianMutualInfo_le`, `binaryGaussianMutualInfo_ge_repaired`.
* `\label{Corola:ErrorProbabilityBound}`: `binaryGaussian_errorProb_ge`,
  `binaryGaussian_errorProb_ge_of_classifier`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2210_01000

/-! ### 1. Quadratic Form Expectations for Multivariate Gaussians -/

section QuadraticFormExpectations

private def symmMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2⁻¹ : ℝ) • (A + A.transpose)

private lemma isHermitian_symmMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmMatrix A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]; ext i j; simp [symmMatrix]; ring

private lemma inner_toEuclideanLin_symmMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (symmMatrix A).toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin v⟫ := by
  have htr : ⟪v, A.transpose.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin v⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_comm]
  rw [symmMatrix, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    real_inner_smul_right, inner_add_right, htr]; ring

private lemma trace_symmMatrix_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    (symmMatrix A * S).trace = (A * S).trace := by
  have hST : S.transpose = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have htr : (A.transpose * S).trace = (A * S).trace := by
    calc (A.transpose * S).trace = (A.transpose * S.transpose).trace := by rw [hST]
      _ = (S * A).transpose.trace := by rw [Matrix.transpose_mul]
      _ = (S * A).trace := Matrix.trace_transpose _
      _ = (A * S).trace := Matrix.trace_mul_comm S A
  dsimp [symmMatrix]
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, htr, smul_eq_mul]; ring

private lemma mahalanobis_nonneg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ :=
  le_of_le_of_eq ((Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).inner_nonneg_left v)
    (real_inner_comm v (S⁻¹.toEuclideanLin v))

private lemma integral_sub_quadForm_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ c : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ x, ⟪x - c, A.toEuclideanLin (x - c)⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) =
      (A * S).trace + ⟪μ - c, A.toEuclideanLin (μ - c)⟫ := by
  have hid := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
    (P := ProbabilityTheory.multivariateGaussian μ S) IsGaussian.memLp_two_id
    (isHermitian_symmMatrix A) c
  rw [integral_id_multivariateGaussian, covMatrix_multivariateGaussian μ hS] at hid
  simpa only [inner_toEuclideanLin_symmMatrix, trace_symmMatrix_mul A hS] using hid

/-- Repaired expectation $\mathbb{E}[X^T A X] = \mathrm{tr}(A S) + \mu^T A \mu$. -/
theorem integral_quadForm_multivariateGaussian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ x, ⟪x, A.toEuclideanLin x⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) =
      (A * S).trace + ⟪μ, A.toEuclideanLin μ⟫ := by simpa using integral_sub_quadForm_eq A μ 0 hS

/-- Centered quadratic expectation $\mathbb{E}[(X - \mu)^T A (X - \mu)] = \mathrm{tr}(A S)$. -/
theorem integral_sub_quadForm_multivariateGaussian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ x, ⟪x - μ, A.toEuclideanLin (x - μ)⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) =
      (A * S).trace := by simpa using integral_sub_quadForm_eq A μ μ hS

/-- Repaired shifted quadratic expectation
$\mathbb{E}[(X + \mu)^T A (X + \mu)] = \mathrm{tr}(A S) + 4 \mu^T A \mu$. -/
theorem integral_add_quadForm_multivariateGaussian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∫ x, ⟪x + μ, A.toEuclideanLin (x + μ)⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) =
      (A * S).trace + 4 * ⟪μ, A.toEuclideanLin μ⟫ := by
  have h := integral_sub_quadForm_eq A μ (-μ) hS
  have h2 : μ + μ = (2 : ℝ) • μ := (two_smul ℝ μ).symm
  simp only [sub_neg_eq_add, h2, map_smul, real_inner_smul_left, real_inner_smul_right] at h
  linarith

/-- Mahalanobis second moment $\mathbb{E}[X^T S^{-1} X] = n + \mu^T S^{-1} \mu$. -/
theorem integral_mahalanobis_multivariateGaussian {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, ⟪x, S⁻¹.toEuclideanLin x⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) =
      (n : ℝ) + ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  rw [integral_quadForm_multivariateGaussian S⁻¹ μ hS.posSemidef,
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.trace_one, Fintype.card_fin]

/-- Centered Mahalanobis expectation $\mathbb{E}[(X - \mu)^T S^{-1} (X - \mu)] = n$. -/
theorem integral_sub_mahalanobis_multivariateGaussian {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) =
      (n : ℝ) := by
  rw [integral_sub_quadForm_multivariateGaussian S⁻¹ μ hS.posSemidef,
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.trace_one, Fintype.card_fin]

/-- Repaired opposite-mean Mahalanobis expectation
$\mathbb{E}[(X + \mu)^T S^{-1} (X + \mu)] = n + 4 \mu^T S^{-1} \mu$. -/
theorem integral_add_mahalanobis_multivariateGaussian {n : ℕ} (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) =
      (n : ℝ) + 4 * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  rw [integral_add_quadForm_multivariateGaussian S⁻¹ μ hS.posSemidef,
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.trace_one, Fintype.card_fin]

private lemma integrable_multivariateGaussianPDFReal_mul {n : ℕ} {m : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (ProbabilityTheory.multivariateGaussian m S)) :
    Integrable (fun x ↦ multivariateGaussianPDFReal m S x * f x) volume := by
  have hac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume m hS
  refine ((integrable_toReal_rnDeriv_mul_iff hac).2 hf).congr ?_
  filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
  rw [hx, toReal_multivariateGaussianPDF]

private lemma integral_multivariateGaussianPDFReal_mul {n : ℕ} {m : EuclideanSpace ℝ (Fin n)}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, multivariateGaussianPDFReal m S x * f x ∂volume =
      ∫ x, f x ∂(ProbabilityTheory.multivariateGaussian m S) := by
  have hac := InformationTheory.multivariateGaussian_absolutelyContinuous_volume m hS
  rw [← integral_toReal_rnDeriv_mul hac]; refine integral_congr_ae ?_
  filter_upwards [rnDeriv_multivariateGaussian hS m] with x hx
  rw [hx, toReal_multivariateGaussianPDF]

private lemma integrable_multivariateGaussianPDFReal {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume := by
  simpa using integrable_multivariateGaussianPDFReal_mul hS
    (integrable_const (1 : ℝ) : Integrable (fun _ ↦ (1 : ℝ))
      (ProbabilityTheory.multivariateGaussian m S))

private lemma integral_multivariateGaussianPDFReal {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  simpa using integral_multivariateGaussianPDFReal_mul hS (fun _ ↦ (1 : ℝ))

private lemma integrable_pdf_mul_mahalanobis {n : ℕ} (m c : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : Integrable (fun x ↦
      multivariateGaussianPDFReal m S x * ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) volume :=
  integrable_multivariateGaussianPDFReal_mul hS
    (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := ProbabilityTheory.multivariateGaussian m S) IsGaussian.memLp_two_id S⁻¹ c)

end QuadraticFormExpectations

/-! ### 2. Binary Gaussian Mixture Classification Model -/

section BinaryGaussianModelDef

/-- Binary class sign encoding `0 ↦ -1` and `1 ↦ 1` on `Fin 2`. -/
def classSign (y : Fin 2) : ℝ := if y = 0 then -1 else 1
/-- Definitional unfolding of `classSign`. -/
theorem classSign_def (y : Fin 2) : classSign y = if y = 0 then -1 else 1 := rfl
/-- Value of `classSign` at class `0` (`-1`). -/
@[simp, grind =] theorem classSign_zero : classSign 0 = -1 := rfl
/-- Value of `classSign` at class `1` (`1`). -/
@[simp, grind =] theorem classSign_one : classSign 1 = 1 := rfl

/-- Joint hybrid density $p(x, y) = P(Y = y) \, \mathcal{N}(x \mid \mathrm{sign}(y)\mu, S)$. -/
def binaryGaussianJointDensity {n : ℕ} (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : Fin 2) : ℝ :=
  (if y = 0 then q else 1 - q) * multivariateGaussianPDFReal (classSign y • μ) S x

/-- Definitional unfolding of `binaryGaussianJointDensity`. -/
theorem binaryGaussianJointDensity_def {n : ℕ} (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : binaryGaussianJointDensity q μ S = fun x y ↦
      (if y = 0 then q else 1 - q) * multivariateGaussianPDFReal (classSign y • μ) S x := rfl

/-- Evaluation of `binaryGaussianJointDensity` at class `0` (mean `-μ`, prior `q`). -/
@[simp, grind =] theorem binaryGaussianJointDensity_zero {n : ℕ} (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    binaryGaussianJointDensity q μ S x 0 = q * multivariateGaussianPDFReal (-μ) S x := by
  simp [binaryGaussianJointDensity_def]

/-- Evaluation of `binaryGaussianJointDensity` at class `1` (mean `μ`, prior `1 - q`). -/
@[simp, grind =] theorem binaryGaussianJointDensity_one {n : ℕ} (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    binaryGaussianJointDensity q μ S x 1 = (1 - q) * multivariateGaussianPDFReal μ S x := by
  simp [binaryGaussianJointDensity_def]

/-- Nonnegativity of `binaryGaussianJointDensity` for `q ∈ [0, 1]`. -/
theorem binaryGaussianJointDensity_nonneg {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Fin 2) : 0 ≤ binaryGaussianJointDensity q μ S x y := by
  rw [binaryGaussianJointDensity_def]
  refine mul_nonneg ?_ (multivariateGaussianPDFReal_nonneg _ S x)
  split_ifs <;> [exact hq.1; exact sub_nonneg.mpr hq.2]

/-- Slice-wise Lebesgue integrability of `binaryGaussianJointDensity`. -/
theorem integrable_binaryGaussianJointDensity {n : ℕ} (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (y : Fin 2) :
    Integrable (fun x ↦ binaryGaussianJointDensity q μ S x y) := by
  simp_rw [binaryGaussianJointDensity_def]
  exact (integrable_multivariateGaussianPDFReal (classSign y • μ) hS).const_mul _

/-- Marginal class probabilities of `binaryGaussianJointDensity`. -/
theorem marginalProb_binaryGaussianJointDensity {n : ℕ} (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (y : Fin 2) :
    marginalProb (binaryGaussianJointDensity q μ S) y = if y = 0 then q else 1 - q := by
  rw [marginalProb_apply]; simp_rw [binaryGaussianJointDensity_def]
  rw [integral_const_mul, integral_multivariateGaussianPDFReal (classSign y • μ) hS, mul_one]

/-- Marginal class probability at `y = 0` equals `q`. -/
theorem marginalProb_binaryGaussianJointDensity_zero {n : ℕ} (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    marginalProb (binaryGaussianJointDensity q μ S) 0 = q := by
  simpa using marginalProb_binaryGaussianJointDensity q μ hS 0

/-- Marginal class probability at `y = 1` equals `1 - q`. -/
theorem marginalProb_binaryGaussianJointDensity_one {n : ℕ} (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    marginalProb (binaryGaussianJointDensity q μ S) 1 = 1 - q := by
  simpa using marginalProb_binaryGaussianJointDensity q μ hS 1

/-- Total mass of `binaryGaussianJointDensity` equals `1` for positive-definite `S`. -/
theorem sum_integral_binaryGaussianJointDensity {n : ℕ} (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (∑ y : Fin 2, ∫ x, binaryGaussianJointDensity q μ S x y) = 1 := by
  simp_rw [← marginalProb_apply]; rw [Fin.sum_univ_two,
    marginalProb_binaryGaussianJointDensity_zero q μ hS,
    marginalProb_binaryGaussianJointDensity_one q μ hS]; ring

/-- Pointwise mixture formula for `marginalDensity (binaryGaussianJointDensity q μ S)`. -/
theorem marginalDensity_binaryGaussianJointDensity_apply {n : ℕ} (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : marginalDensity (binaryGaussianJointDensity q μ S) x =
      q * multivariateGaussianPDFReal (-μ) S x + (1 - q) * multivariateGaussianPDFReal μ S x := by
  rw [marginalDensity_apply, Fin.sum_univ_two, binaryGaussianJointDensity_zero,
    binaryGaussianJointDensity_one]

/-- Strict positivity of `marginalDensity (binaryGaussianJointDensity q μ S) x`. -/
theorem marginalDensity_binaryGaussianJointDensity_pos {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    0 < marginalDensity (binaryGaussianJointDensity q μ S) x := by
  rw [marginalDensity_binaryGaussianJointDensity_apply]
  have hp0 := multivariateGaussianPDFReal_pos hS.det_pos (-μ) x
  have hp1 := multivariateGaussianPDFReal_pos hS.det_pos μ x
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · simp [hp1]
  · exact add_pos_of_pos_of_nonneg (mul_pos hq0 hp0) (mul_nonneg (sub_nonneg.mpr hq.2) hp1.le)

private lemma log_multivariateGaussianPDFReal_eq {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    Real.log (multivariateGaussianPDFReal m S x) =
      Real.log ((2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) -
        ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2 := by
  have hdet := hS.det_pos
  rw [multivariateGaussianPDFReal_def, Fintype.card_fin,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring

private lemma integrable_multivariateGaussianPDFReal_mul_log {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : Integrable
      (fun x ↦ multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x))
      volume := by
  set L := Real.log ((2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  have heq : (fun x ↦ multivariateGaussianPDFReal m S x *
      Real.log (multivariateGaussianPDFReal m S x)) =
      fun x ↦ L * multivariateGaussianPDFReal m S x -
        2⁻¹ * (multivariateGaussianPDFReal m S x * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) :=
    funext fun x ↦ by rw [log_multivariateGaussianPDFReal_eq m hS x]; ring
  rw [heq]; exact ((integrable_multivariateGaussianPDFReal m hS).const_mul L).sub
    ((integrable_pdf_mul_mahalanobis m m hS).const_mul 2⁻¹)

/-- Slice-wise log-integrability of `binaryGaussianJointDensity`. -/
theorem integrable_binaryGaussianJointDensity_mul_log {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (y : Fin 2) : Integrable (fun x ↦
      binaryGaussianJointDensity q μ S x y * Real.log (binaryGaussianJointDensity q μ S x y)) := by
  set w : ℝ := if y = 0 then q else 1 - q
  have hw0 : 0 ≤ w := by dsimp [w]; split_ifs <;> [exact hq.1; exact sub_nonneg.mpr hq.2]
  rcases eq_or_lt_of_le hw0 with hw_eq | hw_pos
  · have hzero : (fun x ↦ binaryGaussianJointDensity q μ S x y *
        Real.log (binaryGaussianJointDensity q μ S x y)) = 0 := funext fun x ↦ by
      have hp0 : binaryGaussianJointDensity q μ S x y = 0 := by
        rw [binaryGaussianJointDensity_def]
        change w * multivariateGaussianPDFReal (classSign y • μ) S x = 0; rw [← hw_eq, zero_mul]
      simp [hp0]
    rw [hzero]; exact integrable_zero _ _ _
  · have heq : (fun x ↦ binaryGaussianJointDensity q μ S x y *
        Real.log (binaryGaussianJointDensity q μ S x y)) = fun x ↦
        (w * Real.log w) * multivariateGaussianPDFReal (classSign y • μ) S x +
        w * (multivariateGaussianPDFReal (classSign y • μ) S x *
          Real.log (multivariateGaussianPDFReal (classSign y • μ) S x)) := funext fun x ↦ by
      rw [binaryGaussianJointDensity_def]
      change (w * multivariateGaussianPDFReal (classSign y • μ) S x) *
        Real.log (w * multivariateGaussianPDFReal (classSign y • μ) S x) = _
      rw [Real.log_mul hw_pos.ne' (multivariateGaussianPDFReal_pos hS.det_pos _ x).ne']; ring
    rw [heq]; exact ((integrable_multivariateGaussianPDFReal (classSign y • μ) hS).const_mul _).add
      ((integrable_multivariateGaussianPDFReal_mul_log (classSign y • μ) hS).const_mul w)

private lemma log_marginalDensity_binaryGaussian_bounds {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    let Z := (2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    Real.log Z - (q / 2) * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ -
        ((1 - q) / 2) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ ≤
      Real.log (marginalDensity (binaryGaussianJointDensity q μ S) x) ∧
      Real.log (marginalDensity (binaryGaussianJointDensity q μ S) x) ≤ Real.log Z := by
  have hdet := hS.det_pos; set Z := (2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hZ_pos : 0 < Z := by positivity
  set u := -⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ / 2
  set v := -⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2
  have hm_eq : marginalDensity (binaryGaussianJointDensity q μ S) x =
      Z * (q * Real.exp u + (1 - q) * Real.exp v) := by
    rw [marginalDensity_binaryGaussianJointDensity_apply, multivariateGaussianPDFReal_def,
      multivariateGaussianPDFReal_def, Fintype.card_fin]
    simp_rw [sub_neg_eq_add]; dsimp [Z, u, v]; ring
  have hexp_ge : Z * Real.exp (q * u + (1 - q) * v) ≤
      marginalDensity (binaryGaussianJointDensity q μ S) x := hm_eq ▸
    mul_le_mul_of_nonneg_left (convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v) hq.1
      (sub_nonneg.mpr hq.2) (add_sub_cancel q 1)) hZ_pos.le
  have hu_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mahalanobis_nonneg hS (x + μ))) (by norm_num))
  have hv_le : Real.exp v ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mahalanobis_nonneg hS (x - μ))) (by norm_num))
  have hm_le : marginalDensity (binaryGaussianJointDensity q μ S) x ≤ Z := by
    rw [hm_eq]; have h1 := mul_le_mul_of_nonneg_left hu_le hq.1
    have h2 := mul_le_mul_of_nonneg_left hv_le (sub_nonneg.mpr hq.2)
    simpa using mul_le_mul_of_nonneg_left
      (by linarith : q * Real.exp u + (1 - q) * Real.exp v ≤ 1) hZ_pos.le
  have hlog_ge := Real.log_le_log (mul_pos hZ_pos (Real.exp_pos _)) hexp_ge
  rw [Real.log_mul hZ_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_ge
  have hlog_le := Real.log_le_log (marginalDensity_binaryGaussianJointDensity_pos hq μ hS x) hm_le
  dsimp only [Z, u, v] at hlog_ge hlog_le ⊢; exact ⟨by linarith, hlog_le⟩

private lemma integrable_marginalDensity_mul_mahalanobis {n : ℕ} (q : ℝ)
    (μ c : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : Integrable
      (fun x ↦ marginalDensity (binaryGaussianJointDensity q μ S) x *
        ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) volume := by
  have heq : (fun x ↦ marginalDensity (binaryGaussianJointDensity q μ S) x *
      ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) = fun x ↦
      q * (multivariateGaussianPDFReal (-μ) S x * ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) +
      (1 - q) * (multivariateGaussianPDFReal μ S x * ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) :=
    funext fun x ↦ by rw [marginalDensity_binaryGaussianJointDensity_apply]; ring
  rw [heq]; exact ((integrable_pdf_mul_mahalanobis (-μ) c hS).const_mul q).add
    ((integrable_pdf_mul_mahalanobis μ c hS).const_mul (1 - q))

/-- Log-integrability of `marginalDensity (binaryGaussianJointDensity q μ S)`. -/
theorem integrable_marginalDensity_binaryGaussianJointDensity_mul_log {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : Integrable (fun x ↦
      marginalDensity (binaryGaussianJointDensity q μ S) x *
        Real.log (marginalDensity (binaryGaussianJointDensity q μ S) x)) := by
  set p := binaryGaussianJointDensity q μ S
  have hint_m := integrable_marginalDensity (integrable_binaryGaussianJointDensity q μ hS)
  have haesm : AEStronglyMeasurable (fun x ↦
      marginalDensity p x * Real.log (marginalDensity p x)) volume :=
    hint_m.aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable hint_m.aemeasurable).aestronglyMeasurable
  set Z := (2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hfun_add : (fun x ↦ marginalDensity p x * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) =
      fun x ↦ marginalDensity p x * ⟪x - (-μ), S⁻¹.toEuclideanLin (x - (-μ))⟫ :=
    funext fun x ↦ by rw [sub_neg_eq_add]
  have hint_add := hfun_add ▸ integrable_marginalDensity_mul_mahalanobis q μ (-μ) hS
  have hint_sub := integrable_marginalDensity_mul_mahalanobis q μ μ hS
  refine (((hint_m.const_mul |Real.log Z|).add (hint_add.const_mul (q / 2))).add
    (hint_sub.const_mul ((1 - q) / 2))).mono' haesm (ae_of_all _ fun x ↦ ?_)
  obtain ⟨hge, hle⟩ := log_marginalDensity_binaryGaussian_bounds hq μ hS x
  change Real.log Z - (q / 2) * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ -
      ((1 - q) / 2) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ ≤ Real.log (marginalDensity p x) at hge
  change Real.log (marginalDensity p x) ≤ Real.log Z at hle
  have hqa : 0 ≤ (q / 2) * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ :=
    mul_nonneg (by linarith [hq.1]) (mahalanobis_nonneg hS (x + μ))
  have hqb : 0 ≤ ((1 - q) / 2) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ :=
    mul_nonneg (by linarith [hq.2]) (mahalanobis_nonneg hS (x - μ))
  have habs_log : |Real.log (marginalDensity p x)| ≤ |Real.log Z| +
      (q / 2) * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ +
      ((1 - q) / 2) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log Z), le_abs_self (Real.log Z)]
  have hm_nn := marginalDensity_nonneg (binaryGaussianJointDensity_nonneg hq μ S) x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm_nn]
  have hmul := mul_le_mul_of_nonneg_left habs_log hm_nn
  change marginalDensity p x * |Real.log (marginalDensity p x)| ≤
    |Real.log Z| * marginalDensity p x +
    (q / 2) * (marginalDensity p x * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) +
    ((1 - q) / 2) * (marginalDensity p x * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
  linarith

/-- `jointMeasure (binaryGaussianJointDensity q μ S)` is a probability measure. -/
theorem isProbabilityMeasure_binaryGaussianJointDensity {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsProbabilityMeasure (jointMeasure (binaryGaussianJointDensity q μ S)) :=
  isProbabilityMeasure_jointMeasure (binaryGaussianJointDensity_nonneg hq μ S)
    (integrable_binaryGaussianJointDensity q μ hS) (sum_integral_binaryGaussianJointDensity q μ hS)

/-- First marginal `(jointMeasure (binaryGaussianJointDensity q μ S)).fst` as a Gaussian
mixture. -/
theorem fst_jointMeasure_binaryGaussianJointDensity {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (jointMeasure (binaryGaussianJointDensity q μ S)).fst =
      ENNReal.ofReal q • ProbabilityTheory.multivariateGaussian (-μ) S +
        ENNReal.ofReal (1 - q) • ProbabilityTheory.multivariateGaussian μ S := by
  rw [fst_jointMeasure (binaryGaussianJointDensity_nonneg hq μ S)
      (integrable_binaryGaussianJointDensity q μ hS),
    multivariateGaussian_eq_withDensity hS (-μ), multivariateGaussian_eq_withDensity hS μ]
  ext s hs
  rw [withDensity_apply _ hs, add_apply, smul_apply, smul_apply, withDensity_apply _ hs,
    withDensity_apply _ hs, smul_eq_mul, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_multivariateGaussianPDF (-μ) S),
    ← lintegral_const_mul _ (measurable_multivariateGaussianPDF μ S),
    ← lintegral_add_left ((measurable_multivariateGaussianPDF (-μ) S).const_mul _)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [marginalDensity_binaryGaussianJointDensity_apply, multivariateGaussianPDF_def,
    multivariateGaussianPDF_def]; dsimp only
  rw [ENNReal.ofReal_add (mul_nonneg hq.1 (multivariateGaussianPDFReal_nonneg (-μ) S x))
      (mul_nonneg (sub_nonneg.mpr hq.2) (multivariateGaussianPDFReal_nonneg μ S x)),
    ENNReal.ofReal_mul hq.1, ENNReal.ofReal_mul (sub_nonneg.mpr hq.2)]

private lemma condDistrib_binaryGaussianJointDensity_eq {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (y : Fin 2)
    (hy : (if y = 0 then q else 1 - q) ≠ 0) :
    let _ : IsProbabilityMeasure (jointMeasure (binaryGaussianJointDensity q μ S)) :=
      isProbabilityMeasure_binaryGaussianJointDensity hq μ hS
    ProbabilityTheory.condDistrib Prod.fst Prod.snd
        (jointMeasure (binaryGaussianJointDensity q μ S)) y =
      ProbabilityTheory.multivariateGaussian (classSign y • μ) S := by
  have : IsProbabilityMeasure (jointMeasure (binaryGaussianJointDensity q μ S)) :=
    isProbabilityMeasure_binaryGaussianJointDensity hq μ hS
  set w : ℝ := if y = 0 then q else 1 - q
  have hw_nn : 0 ≤ w := by dsimp [w]; split_ifs <;> [exact hq.1; exact sub_nonneg.mpr hq.2]
  have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hy)
  have hsnd_eq : (jointMeasure (binaryGaussianJointDensity q μ S)).map Prod.snd {y} =
      ENNReal.ofReal w := by
    change (jointMeasure (binaryGaussianJointDensity q μ S)).snd {y} = ENNReal.ofReal w
    rw [snd_jointMeasure (binaryGaussianJointDensity_nonneg hq μ S)
        (integrable_binaryGaussianJointDensity q μ hS)
        (sum_integral_binaryGaussianJointDensity q μ hS),
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y), marginalProbPMF_apply,
      marginalProb_binaryGaussianJointDensity q μ hS y]
  have hsnd_ne : (jointMeasure (binaryGaussianJointDensity q μ S)).map Prod.snd {y} ≠ 0 := by
    rw [hsnd_eq]; exact (ENNReal.ofReal_pos.mpr hw_pos).ne'
  ext s hs
  rw [ProbabilityTheory.condDistrib_apply_of_ne_zero measurable_snd measurable_fst y hsnd_ne s,
    Measure.map_apply (measurable_snd.prodMk measurable_fst) ((measurableSet_singleton y).prod hs)]
  have hpre : (fun z : EuclideanSpace ℝ (Fin n) × Fin 2 ↦ (z.2, z.1)) ⁻¹' ({y} ×ˢ s) =
      s ×ˢ ({y} : Set (Fin 2)) := by ext ⟨a, b⟩; simp [and_comm]
  have hs_prod : MeasurableSet (s ×ˢ ({y} : Set (Fin 2))) := hs.prod (measurableSet_singleton y)
  have hmeas_dens : Measurable (fun z : EuclideanSpace ℝ (Fin n) × Fin 2 ↦
      ENNReal.ofReal (binaryGaussianJointDensity q μ S z.1 z.2)) := by
    refine Measurable.ennreal_ofReal ?_
    have heq : (fun z : EuclideanSpace ℝ (Fin n) × Fin 2 ↦
        binaryGaussianJointDensity q μ S z.1 z.2) = fun z ↦ if z.2 = 0 then
          q * multivariateGaussianPDFReal (-μ) S z.1 else
          (1 - q) * multivariateGaussianPDFReal μ S z.1 := funext fun ⟨x, y'⟩ ↦ by
      fin_cases y' <;> simp
    rw [heq]; exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
      (((measurable_multivariateGaussianPDFReal (-μ) S).const_mul q).comp measurable_fst)
      (((measurable_multivariateGaussianPDFReal μ S).const_mul (1 - q)).comp measurable_fst)
  have hmeas_slice : (jointMeasure (binaryGaussianJointDensity q μ S)) (s ×ˢ ({y} : Set (Fin 2))) =
      ENNReal.ofReal w * ProbabilityTheory.multivariateGaussian (classSign y • μ) S s := by
    rw [jointMeasure_def, withDensity_apply _ hs_prod, ← lintegral_indicator hs_prod,
      lintegral_prod_symm _ (hmeas_dens.indicator hs_prod).aemeasurable,
      lintegral_count, tsum_eq_single y]
    · have hind : (fun x ↦ (s ×ˢ ({y} : Set (Fin 2))).indicator
          (fun z : EuclideanSpace ℝ (Fin n) × Fin 2 ↦
            ENNReal.ofReal (binaryGaussianJointDensity q μ S z.1 z.2)) (x, y)) =
          s.indicator (fun x ↦ ENNReal.ofReal w *
            multivariateGaussianPDF (classSign y • μ) S x) := funext fun x ↦ by
        by_cases hx : x ∈ s
        · fin_cases y <;>
            simp [hx, w, multivariateGaussianPDF_def, ENNReal.ofReal_mul, hq.1, sub_nonneg.mpr hq.2]
        · simp [hx]
      rw [hind, lintegral_indicator hs,
        lintegral_const_mul _ (measurable_multivariateGaussianPDF (classSign y • μ) S),
        multivariateGaussian_eq_withDensity hS (classSign y • μ), withDensity_apply _ hs]
    · intro y' hy'; simp [hy']
  rw [hpre, hmeas_slice, hsnd_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw_pos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Conditional distribution of `Prod.fst` given `Prod.snd = 0` is `multivariateGaussian (-μ) S`. -/
theorem condDistrib_binaryGaussianJointDensity_zero {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq0 : q ≠ 0) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    let _ : IsProbabilityMeasure (jointMeasure (binaryGaussianJointDensity q μ S)) :=
      isProbabilityMeasure_binaryGaussianJointDensity hq μ hS
    ProbabilityTheory.condDistrib Prod.fst Prod.snd
        (jointMeasure (binaryGaussianJointDensity q μ S)) 0 =
      ProbabilityTheory.multivariateGaussian (-μ) S := by
  simpa using condDistrib_binaryGaussianJointDensity_eq hq μ hS 0 (by simp [hq0])

/-- Conditional distribution of `Prod.fst` given `Prod.snd = 1` is `multivariateGaussian μ S`. -/
theorem condDistrib_binaryGaussianJointDensity_one {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq1 : q ≠ 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    let _ : IsProbabilityMeasure (jointMeasure (binaryGaussianJointDensity q μ S)) :=
      isProbabilityMeasure_binaryGaussianJointDensity hq μ hS
    ProbabilityTheory.condDistrib Prod.fst Prod.snd
        (jointMeasure (binaryGaussianJointDensity q μ S)) 1 =
      ProbabilityTheory.multivariateGaussian μ S := by
  have h1 : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  simpa using condDistrib_binaryGaussianJointDensity_eq hq μ hS 1 (by simp [h1])

/-- Conditional feature density given `y = 0` equals `multivariateGaussianPDFReal (-μ) S`. -/
theorem condDensity_binaryGaussianJointDensity_zero {n : ℕ} {q : ℝ} (hq0 : q ≠ 0)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : condDensity (binaryGaussianJointDensity q μ S) x 0 =
      multivariateGaussianPDFReal (-μ) S x := by
  rw [condDensity_apply, binaryGaussianJointDensity_zero,
    marginalProb_binaryGaussianJointDensity_zero q μ hS, mul_div_cancel_left₀ _ hq0]

/-- Conditional feature density given `y = 1` equals `multivariateGaussianPDFReal μ S`. -/
theorem condDensity_binaryGaussianJointDensity_one {n : ℕ} {q : ℝ} (hq1 : q ≠ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : condDensity (binaryGaussianJointDensity q μ S) x 1 =
      multivariateGaussianPDFReal μ S x := by
  rw [condDensity_apply, binaryGaussianJointDensity_one,
    marginalProb_binaryGaussianJointDensity_one q μ hS,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hq1.symm)]

private lemma integral_multivariateGaussianPDFReal_mul_log_inv {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, multivariateGaussianPDFReal m S x * Real.log (1 / multivariateGaussianPDFReal m S x) =
      2⁻¹ * Real.log ((2 * π * Real.exp 1) ^ n * S.det) := by
  have hdet := hS.det_pos
  set L := Real.log ((2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
  have heq : (fun x ↦ multivariateGaussianPDFReal m S x *
      Real.log (1 / multivariateGaussianPDFReal m S x)) = fun x ↦ (-L) *
      multivariateGaussianPDFReal m S x +
      2⁻¹ * (multivariateGaussianPDFReal m S x * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) :=
    funext fun x ↦ by rw [one_div, Real.log_inv, log_multivariateGaussianPDFReal_eq m hS x]; ring
  rw [heq, integral_add ((integrable_multivariateGaussianPDFReal m hS).const_mul (-L))
      ((integrable_pdf_mul_mahalanobis m m hS).const_mul 2⁻¹),
    integral_const_mul, integral_const_mul, integral_multivariateGaussianPDFReal m hS,
    integral_multivariateGaussianPDFReal_mul hS (fun x ↦ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫),
    integral_sub_mahalanobis_multivariateGaussian m hS]
  have hL : L = -((n : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log S.det) := by
    dsimp [L]; rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet]; ring
  rw [hL, Real.log_mul (pow_ne_zero n (by positivity)) hdet.ne', Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring

/-- Conditional differential entropy:
$h(X \mid Y) = \frac{1}{2}\log\bigl((2\pi e)^n \det S\bigr)$. -/
theorem condDiffEntropy_binaryGaussianJointDensity {n : ℕ} (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    condDiffEntropy (binaryGaussianJointDensity q μ S) =
      2⁻¹ * Real.log ((2 * π * Real.exp 1) ^ n * S.det) := by
  rw [condDiffEntropy_def, Fin.sum_univ_two, marginalProb_binaryGaussianJointDensity_zero q μ hS,
    marginalProb_binaryGaussianJointDensity_one q μ hS]
  have hterm0 : q * instCondDiffEntropy (binaryGaussianJointDensity q μ S) 0 =
      q * (2⁻¹ * Real.log ((2 * π * Real.exp 1) ^ n * S.det)) := by
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [instCondDiffEntropy_def]; simp_rw [condDensity_binaryGaussianJointDensity_zero hq0 μ hS]
      rw [integral_multivariateGaussianPDFReal_mul_log_inv (-μ) hS]
  have hterm1 : (1 - q) * instCondDiffEntropy (binaryGaussianJointDensity q μ S) 1 =
      (1 - q) * (2⁻¹ * Real.log ((2 * π * Real.exp 1) ^ n * S.det)) := by
    rcases eq_or_ne q 1 with rfl | hq1
    · simp
    · rw [instCondDiffEntropy_def]; simp_rw [condDensity_binaryGaussianJointDensity_one hq1 μ hS]
      rw [integral_multivariateGaussianPDFReal_mul_log_inv μ hS]
  rw [hterm0, hterm1]; ring

/-- Discrete Shannon entropy of the label marginal equals `Real.binEntropy q`. -/
theorem discEntropy_binaryGaussianJointDensity {n : ℕ} (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    discEntropy (marginalProb (binaryGaussianJointDensity q μ S)) = Real.binEntropy q := by
  rw [discEntropy_def, Fin.sum_univ_two, marginalProb_binaryGaussianJointDensity_zero q μ hS,
    marginalProb_binaryGaussianJointDensity_one q μ hS,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog, one_div, Real.log_inv]; ring

/-- Discrete Shannon entropy `shannonEntropyRVReal Prod.snd` equals `Real.binEntropy q`. -/
theorem shannonEntropyRVReal_snd_binaryGaussianJointDensity {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) : InformationTheory.shannonEntropyRVReal
      Prod.snd (jointMeasure (binaryGaussianJointDensity q μ S)) = Real.binEntropy q := by
  rw [InformationTheory.shannonEntropyRVReal_def]
  change InformationTheory.shannonEntropyReal
      (jointMeasure (binaryGaussianJointDensity q μ S)).snd = Real.binEntropy q
  rw [shannonEntropyReal_snd_jointMeasure (binaryGaussianJointDensity_nonneg hq μ S)
      (integrable_binaryGaussianJointDensity q μ hS)
      (sum_integral_binaryGaussianJointDensity q μ hS),
    discEntropy_binaryGaussianJointDensity q μ hS]

/-- Bridge identifying `hybridMutualInfo (binaryGaussianJointDensity q μ S)` with
`(InformationTheory.mutualInfo (jointMeasure (binaryGaussianJointDensity q μ S))).toReal`. -/
theorem hybridMutualInfo_binaryGaussianJointDensity_eq_toReal {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    hybridMutualInfo (binaryGaussianJointDensity q μ S) =
      (InformationTheory.mutualInfo (jointMeasure (binaryGaussianJointDensity q μ S))).toReal :=
  (toReal_mutualInfo_jointMeasure (binaryGaussianJointDensity_nonneg hq μ S)
    (integrable_binaryGaussianJointDensity q μ hS) (sum_integral_binaryGaussianJointDensity q μ hS)
    (integrable_binaryGaussianJointDensity_mul_log hq μ hS)
    (integrable_marginalDensity_binaryGaussianJointDensity_mul_log hq μ hS)).symm

/-- Bridge identifying `InformationTheory.mutualInfoRV Prod.fst Prod.snd (jointMeasure p)` with
`InformationTheory.mutualInfo (jointMeasure p)`. -/
theorem mutualInfoRV_binaryGaussianJointDensity_eq {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ) : InformationTheory.mutualInfoRV
      (Prod.fst : EuclideanSpace ℝ (Fin n) × Fin 2 → EuclideanSpace ℝ (Fin n))
      Prod.snd (jointMeasure p) = InformationTheory.mutualInfo (jointMeasure p) := by
  rw [InformationTheory.mutualInfoRV_def]
  change InformationTheory.mutualInfo ((jointMeasure p).map id) = _; rw [Measure.map_id]

end BinaryGaussianModelDef

/-! ### 3. Mutual Information Bounds for Binary Gaussian Classification -/

section MutualInformationBounds

private lemma integral_marginalDensity_mul_mahalanobis {n : ℕ} (q : ℝ)
    (μ c : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, marginalDensity (binaryGaussianJointDensity q μ S) x *
        ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫ = q * (∫ x, ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫
        ∂(ProbabilityTheory.multivariateGaussian (-μ) S)) +
      (1 - q) * (∫ x, ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫
        ∂(ProbabilityTheory.multivariateGaussian μ S)) := by
  have h0 := integral_multivariateGaussianPDFReal_mul hS (m := -μ)
    (fun x ↦ ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫)
  have h1 := integral_multivariateGaussianPDFReal_mul hS (m := μ)
    (fun x ↦ ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫)
  have heq : (fun x ↦ marginalDensity (binaryGaussianJointDensity q μ S) x *
      ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) = fun x ↦
      q * (multivariateGaussianPDFReal (-μ) S x * ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) +
      (1 - q) * (multivariateGaussianPDFReal μ S x * ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫) :=
    funext fun x ↦ by rw [marginalDensity_binaryGaussianJointDensity_apply]; ring
  rw [heq, integral_add ((integrable_pdf_mul_mahalanobis (-μ) c hS).const_mul q)
      ((integrable_pdf_mul_mahalanobis μ c hS).const_mul (1 - q)),
    integral_const_mul, integral_const_mul, h0, h1]

/-- Upper bound on mutual information: $I(X; Y) \le 4 q (1 - q) \mu^T S^{-1} \mu$. -/
theorem binaryGaussianMutualInfo_le {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    hybridMutualInfo (binaryGaussianJointDensity q μ S) ≤
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  have hdet := hS.det_pos; set p := binaryGaussianJointDensity q μ S
  have hmi_sub := hybridMutualInfo_eq_sub_condDiffEntropy
    (binaryGaussianJointDensity_nonneg hq μ S) (integrable_binaryGaussianJointDensity q μ hS)
    (integrable_binaryGaussianJointDensity_mul_log hq μ hS)
    (integrable_marginalDensity_binaryGaussianJointDensity_mul_log hq μ hS)
  set Z := (2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hlogZ : Real.log Z = -((n : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log S.det) := by
    dsimp [Z]; rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet _).ne',
      Real.log_rpow (by positivity), Real.log_rpow hdet]; ring
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      -(marginalDensity p x * Real.log (marginalDensity p x)) ≤
        marginalDensity p x * (-Real.log Z) +
          (q / 2) * (marginalDensity p x * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) +
          ((1 - q) / 2) * (marginalDensity p x * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) := by
    intro x; have hmul := mul_le_mul_of_nonneg_left
      (log_marginalDensity_binaryGaussian_bounds hq μ hS x).1
      (marginalDensity_nonneg (binaryGaussianJointDensity_nonneg hq μ S) x)
    change marginalDensity p x * (Real.log Z - (q / 2) * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ -
        ((1 - q) / 2) * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) ≤
      marginalDensity p x * Real.log (marginalDensity p x) at hmul
    linarith
  have hint_m := integrable_marginalDensity (integrable_binaryGaussianJointDensity q μ hS)
  have hfun_add : (fun x ↦ marginalDensity p x * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) =
      fun x ↦ marginalDensity p x * ⟪x - (-μ), S⁻¹.toEuclideanLin (x - (-μ))⟫ :=
    funext fun x ↦ by rw [sub_neg_eq_add]
  have hint_add := hfun_add ▸ integrable_marginalDensity_mul_mahalanobis q μ (-μ) hS
  have hint_sub := integrable_marginalDensity_mul_mahalanobis q μ μ hS
  have hi1 := hint_m.mul_const (-Real.log Z)
  have hi2 := hint_add.const_mul (q / 2); have hi3 := hint_sub.const_mul ((1 - q) / 2)
  have hi12 : Integrable (fun x ↦ marginalDensity p x * (-Real.log Z) +
      (q / 2) * (marginalDensity p x * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫)) volume := hi1.add hi2
  have hint_mono := integral_mono
    (integrable_marginalDensity_binaryGaussianJointDensity_mul_log hq μ hS).neg (hi12.add hi3) hpt
  have hint_m_eq := integral_marginalDensity_eq_one
    (integrable_binaryGaussianJointDensity q μ hS) (sum_integral_binaryGaussianJointDensity q μ hS)
  have hneg_inner : ⟪-μ, S⁻¹.toEuclideanLin (-μ)⟫ = ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hint_add_eq : ∫ x, marginalDensity p x * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ =
      (n : ℝ) + 4 * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    have h := integral_marginalDensity_mul_mahalanobis q μ (-μ) hS
    have hfun : ∀ x, ⟪x - -μ, S⁻¹.toEuclideanLin (x - -μ)⟫ =
        ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ := fun x ↦ by rw [sub_neg_eq_add]
    have h0 := integral_sub_mahalanobis_multivariateGaussian (-μ) hS
    simp_rw [hfun] at h h0; rw [h, h0, integral_add_mahalanobis_multivariateGaussian μ hS]; ring
  have hint_sub_eq : ∫ x, marginalDensity p x * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ =
      (n : ℝ) + 4 * q * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    have h := integral_marginalDensity_mul_mahalanobis q μ μ hS
    have hfun : ∀ x, ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ =
        ⟪x + (-μ), S⁻¹.toEuclideanLin (x + (-μ))⟫ := fun x ↦ by rw [sub_eq_add_neg]
    have h0 := integral_add_mahalanobis_multivariateGaussian (-μ) hS
    simp_rw [← hfun] at h0; rw [hneg_inner] at h0
    rw [h, h0, integral_sub_mahalanobis_multivariateGaussian μ hS]; ring
  simp only [Pi.neg_apply, Pi.add_apply] at hint_mono
  rw [integral_neg, integral_add hi12 hi3, integral_add hi1 hi2, integral_mul_const,
    integral_const_mul, integral_const_mul, hint_m_eq, one_mul, hlogZ, hint_add_eq, hint_sub_eq,
    ← InformationTheory.shannonDiffEntropy_def] at hint_mono
  have hcond : condDiffEntropy p =
      (n : ℝ) / 2 * Real.log (2 * π) + 2⁻¹ * Real.log S.det + (n : ℝ) / 2 := by
    rw [condDiffEntropy_binaryGaussianJointDensity q μ hS,
      Real.log_mul (pow_ne_zero n (by positivity)) hdet.ne', Real.log_pow,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
  linarith

/-- Measure-theoretic mutual information upper bound
$I(X; Y) \le 4 q (1 - q) \mu^T S^{-1} \mu$. -/
theorem toReal_mutualInfo_binaryGaussianJointDensity_le {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (InformationTheory.mutualInfo (jointMeasure (binaryGaussianJointDensity q μ S))).toReal ≤
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  rw [← hybridMutualInfo_binaryGaussianJointDensity_eq_toReal hq μ hS]
  exact binaryGaussianMutualInfo_le hq μ hS

private lemma scaled_kl_step {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    x - 2 * Real.sqrt x * Real.sqrt m + m ≤ x * Real.log (x / m) - x + m := by
  have hz_pos := div_pos hx hm; have hsqrt_pos := Real.sqrt_pos.mpr hz_pos
  have hlog := Real.one_sub_inv_le_log_of_pos hsqrt_pos
  have hlog_eq : Real.log (x / m) = 2 * Real.log (Real.sqrt (x / m)) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ← Real.log_pow, Real.sq_sqrt hz_pos.le]
  have h2 : 2 * Real.sqrt (x / m) * (1 - (Real.sqrt (x / m))⁻¹) ≤
      Real.sqrt (x / m) * Real.log (x / m) := by rw [hlog_eq]; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hsqrt_pos.le
  have hsq := Real.mul_self_sqrt hz_pos.le; have hinv := mul_inv_cancel₀ hsqrt_pos.ne'
  have hz : (Real.sqrt (x / m) - 1) ^ 2 ≤ (x / m) * Real.log (x / m) - (x / m) + 1 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hz hm.le
  have hlhs : m * (Real.sqrt (x / m) - 1) ^ 2 = x - 2 * Real.sqrt x * Real.sqrt m + m := by
    rw [Real.sqrt_div hx.le m]; field_simp [(Real.sqrt_pos.mpr hm).ne']
    nlinarith [Real.sq_sqrt hx.le, Real.sq_sqrt hm.le]
  have hrhs : m * (x / m * Real.log (x / m) - x / m + 1) = x * Real.log (x / m) - x + m := by
    field_simp [hm.ne']
  rwa [hlhs, hrhs] at hmul

private lemma pointwise_kl_ge_hellinger {q a b : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) : q * (1 - q) * (a + b - 2 * Real.sqrt (a * b)) ≤
      q * a * Real.log (a / (q * a + (1 - q) * b)) +
        (1 - q) * b * Real.log (b / (q * a + (1 - q) * b)) := by
  set m := q * a + (1 - q) * b
  have hm_pos : 0 < m := by
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · simp [m, hb]
    · exact add_pos_of_pos_of_nonneg (mul_pos hq0 ha) (mul_nonneg (sub_nonneg.mpr hq.2) hb.le)
  have h1 := mul_le_mul_of_nonneg_left (scaled_kl_step ha hm_pos) hq.1
  have h2 := mul_le_mul_of_nonneg_left (scaled_kl_step hb hm_pos) (sub_nonneg.mpr hq.2)
  set s := q * Real.sqrt a + (1 - q) * Real.sqrt b
  have hsum_kl : 2 * m - 2 * Real.sqrt m * s ≤
      q * a * Real.log (a / m) + (1 - q) * b * Real.log (b / m) := by
    have hadd := add_le_add h1 h2; dsimp only [m, s]; linarith
  have hquad_m : m - s ^ 2 ≤ 2 * m - 2 * Real.sqrt m * s := by
    nlinarith [sq_nonneg (Real.sqrt m - s), Real.sq_sqrt hm_pos.le]
  have hm_sub_s : m - s ^ 2 = q * (1 - q) * (a + b - 2 * Real.sqrt (a * b)) := by
    rw [Real.sqrt_mul ha.le b]; dsimp only [m, s]; ring_nf
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]; ring
  linarith

private lemma sqrt_mul_multivariateGaussianPDFReal_neg_self {n : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (multivariateGaussianPDFReal (-μ) S x * multivariateGaussianPDFReal μ S x) =
      Real.exp (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫) * multivariateGaussianPDFReal 0 S x := by
  have hdet := hS.det_pos
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
  have hpol : ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ + ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ =
      2 * ⟪x, S⁻¹.toEuclideanLin x⟫ + 2 * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    have hcross : ⟪μ, S⁻¹.toEuclideanLin x⟫ = ⟪x, S⁻¹.toEuclideanLin μ⟫ :=
      (real_inner_comm _ _).trans (hsym x μ)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hcross]; ring
  set Z := (2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hprod_eq : (Z * Real.exp (-⟪x - (-μ), S⁻¹.toEuclideanLin (x - (-μ))⟫ / 2)) *
      (Z * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2)) =
      (Z * Real.exp (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - ⟪x - 0, S⁻¹.toEuclideanLin (x - 0)⟫ / 2)) ^
        2 := by
    rw [sub_neg_eq_add, sub_zero, mul_pow, ← Real.exp_nat_mul]
    have hexp_eq :
        (-⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ / 2) + (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) =
          (2 : ℕ) * (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - ⟪x, S⁻¹.toEuclideanLin x⟫ / 2) := by
      push_cast; linarith
    calc Z * Real.exp (-⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ / 2) *
          (Z * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2))
        = Z ^ 2 * (Real.exp (-⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ / 2) *
            Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2)) := by ring
      _ = Z ^ 2 * Real.exp ((2 : ℕ) *
            (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - ⟪x, S⁻¹.toEuclideanLin x⟫ / 2)) := by
          rw [← Real.exp_add, hexp_eq]
  change Real.sqrt ((Z * Real.exp (-⟪x - (-μ), S⁻¹.toEuclideanLin (x - (-μ))⟫ / 2)) *
      (Z * Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2))) =
    Real.exp (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫) *
      (Z * Real.exp (-⟪x - 0, S⁻¹.toEuclideanLin (x - 0)⟫ / 2))
  rw [hprod_eq, Real.sqrt_sq (mul_nonneg (by positivity) (Real.exp_pos _).le),
    sub_eq_add_neg, Real.exp_add, neg_div]; ring

private lemma integrable_binaryGaussian_mi_slice {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (y : Fin 2) :
    Integrable (fun x ↦ binaryGaussianJointDensity q μ S x y *
      Real.log (binaryGaussianJointDensity q μ S x y /
        (marginalDensity (binaryGaussianJointDensity q μ S) x *
          marginalProb (binaryGaussianJointDensity q μ S) y))) volume := by
  set p := binaryGaussianJointDensity q μ S
  set w : ℝ := if y = 0 then q else 1 - q
  have hw_nn : 0 ≤ w := by dsimp [w]; split_ifs <;> [exact hq.1; exact sub_nonneg.mpr hq.2]
  rcases eq_or_lt_of_le hw_nn with hw0 | hw_pos
  · have hzero : (fun x ↦ p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y))) =
        0 := funext fun x ↦ by
      have hp0 : p x y = 0 := by
        dsimp only [p]; rw [binaryGaussianJointDensity_def]
        change w * multivariateGaussianPDFReal (classSign y • μ) S x = 0; rw [← hw0, zero_mul]
      simp [hp0]
    rw [hzero]; exact integrable_zero _ _ _
  · have hm_int := integrable_marginalDensity (integrable_binaryGaussianJointDensity q μ hS)
    have hp_int := integrable_binaryGaussianJointDensity q μ hS y
    have hlog_m : Integrable (fun x ↦ p x y * Real.log (marginalDensity p x)) volume := by
      have haesm : AEStronglyMeasurable (fun x ↦ p x y * Real.log (marginalDensity p x)) volume :=
        hp_int.aestronglyMeasurable.mul
          (Real.measurable_log.comp_aemeasurable hm_int.aemeasurable).aestronglyMeasurable
      refine (integrable_marginalDensity_binaryGaussianJointDensity_mul_log hq μ hS).norm.mono'
        haesm (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (binaryGaussianJointDensity_nonneg hq μ S x y),
        abs_of_nonneg (marginalDensity_nonneg (binaryGaussianJointDensity_nonneg hq μ S) x)]
      exact mul_le_mul_of_nonneg_right
        (single_le_marginalDensity (binaryGaussianJointDensity_nonneg hq μ S) x y) (abs_nonneg _)
    have heq : (fun x ↦ p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y))) =
        fun x ↦ p x y * Real.log (p x y) - p x y * Real.log (marginalDensity p x) -
          p x y * Real.log (marginalProb p y) := funext fun x ↦ by
      have hp_pos : 0 < p x y := mul_pos hw_pos (multivariateGaussianPDFReal_pos hS.det_pos _ x)
      have hm_pos := marginalDensity_binaryGaussianJointDensity_pos hq μ hS x
      have hy_ne : marginalProb p y ≠ 0 := by
        rw [marginalProb_binaryGaussianJointDensity q μ hS y]; exact hw_pos.ne'
      rw [Real.log_div hp_pos.ne' (mul_ne_zero hm_pos.ne' hy_ne),
        Real.log_mul hm_pos.ne' hy_ne]; ring
    rw [heq]; exact ((integrable_binaryGaussianJointDensity_mul_log hq μ hS y).sub hlog_m).sub
      (hp_int.mul_const _)

/-- Repaired Hellinger/Bhattacharyya lower bound on mutual information:
$2 q (1 - q) \bigl(1 - \exp(-\frac{1}{2} \mu^T S^{-1} \mu)\bigr) \le I(X; Y)$. -/
theorem binaryGaussianMutualInfo_ge_repaired {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    2 * q * (1 - q) * (1 - Real.exp (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫)) ≤
      hybridMutualInfo (binaryGaussianJointDensity q μ S) := by
  set p := binaryGaussianJointDensity q μ S
  set c := Real.exp (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫)
  have h0 := integrable_multivariateGaussianPDFReal (-μ) hS
  have h1 := integrable_multivariateGaussianPDFReal μ hS
  have h01 : Integrable (fun x ↦
      multivariateGaussianPDFReal (-μ) S x + multivariateGaussianPDFReal μ S x) volume := h0.add h1
  have hz := (integrable_multivariateGaussianPDFReal 0 hS).const_mul (2 * c)
  have hint_lhs := (h01.sub hz).const_mul (q * (1 - q))
  have hint_rhs : Integrable (fun x ↦ ∑ y : Fin 2,
      p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y))) volume :=
    integrable_finsetSum Finset.univ fun y _ ↦ integrable_binaryGaussian_mi_slice hq μ hS y
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      q * (1 - q) * (multivariateGaussianPDFReal (-μ) S x + multivariateGaussianPDFReal μ S x -
        2 * c * multivariateGaussianPDFReal 0 S x) ≤
      ∑ y : Fin 2, p x y * Real.log (p x y / (marginalDensity p x * marginalProb p y)) := by
    intro x
    set a := multivariateGaussianPDFReal (-μ) S x
    set b := multivariateGaussianPDFReal μ S x
    have ha := multivariateGaussianPDFReal_pos hS.det_pos (-μ) x
    have hb := multivariateGaussianPDFReal_pos hS.det_pos μ x
    have hterm0 : p x 0 * Real.log (p x 0 / (marginalDensity p x * marginalProb p 0)) =
        q * a * Real.log (a / (q * a + (1 - q) * b)) := by
      dsimp only [p]; rw [binaryGaussianJointDensity_zero,
        marginalProb_binaryGaussianJointDensity_zero q μ hS,
        marginalDensity_binaryGaussianJointDensity_apply]
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · rw [show (q * a) / ((q * a + (1 - q) * b) * q) = a / (q * a + (1 - q) * b) by
          field_simp [hq0]]
    have hterm1 : p x 1 * Real.log (p x 1 / (marginalDensity p x * marginalProb p 1)) =
        (1 - q) * b * Real.log (b / (q * a + (1 - q) * b)) := by
      dsimp only [p]; rw [binaryGaussianJointDensity_one,
        marginalProb_binaryGaussianJointDensity_one q μ hS,
        marginalDensity_binaryGaussianJointDensity_apply]
      rcases eq_or_ne (1 - q) 0 with hq1 | hq1
      · simp [hq1]
      · rw [show ((1 - q) * b) / ((q * a + (1 - q) * b) * (1 - q)) =
          b / (q * a + (1 - q) * b) by field_simp [hq1]]
    rw [Fin.sum_univ_two, hterm0, hterm1]
    calc q * (1 - q) * (a + b - 2 * c * multivariateGaussianPDFReal 0 S x)
        = q * (1 - q) * (a + b - 2 * Real.sqrt (a * b)) := by
          rw [mul_assoc (2 : ℝ) c, sqrt_mul_multivariateGaussianPDFReal_neg_self μ hS x]
      _ ≤ q * a * Real.log (a / (q * a + (1 - q) * b)) +
            (1 - q) * b * Real.log (b / (q * a + (1 - q) * b)) := pointwise_kl_ge_hellinger hq ha hb
  have hint_mono := integral_mono hint_lhs hint_rhs hpt
  simp only [Pi.sub_apply] at hint_mono
  rw [integral_const_mul, integral_sub h01 hz, integral_add h0 h1, integral_const_mul,
    integral_multivariateGaussianPDFReal (-μ) hS, integral_multivariateGaussianPDFReal μ hS,
    integral_multivariateGaussianPDFReal 0 hS, ← hybridMutualInfo_def] at hint_mono
  linarith

/-- Measure-theoretic mutual information repaired Hellinger/Bhattacharyya lower bound:
$2 q (1 - q) \bigl(1 - \exp(-\frac{1}{2} \mu^T S^{-1} \mu)\bigr) \le I(X; Y)$. -/
theorem toReal_mutualInfo_binaryGaussianJointDensity_ge_repaired {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    2 * q * (1 - q) * (1 - Real.exp (-2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫)) ≤
      (InformationTheory.mutualInfo (jointMeasure (binaryGaussianJointDensity q μ S))).toReal := by
  rw [← hybridMutualInfo_binaryGaussianJointDensity_eq_toReal hq μ hS]
  exact binaryGaussianMutualInfo_ge_repaired hq μ hS

/-- Upper bound `hybridMutualInfo (binaryGaussianJointDensity q μ S) ≤ Real.binEntropy q`. -/
theorem binaryGaussianMutualInfo_le_binEntropy {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    hybridMutualInfo (binaryGaussianJointDensity q μ S) ≤ Real.binEntropy q := by
  set p := binaryGaussianJointDensity q μ S
  have hsub := hybridMutualInfo_eq_sub_condDiscEntropy
    (binaryGaussianJointDensity_nonneg hq μ S) (integrable_binaryGaussianJointDensity q μ hS)
    (integrable_binaryGaussianJointDensity_mul_log hq μ hS)
    (integrable_marginalDensity_binaryGaussianJointDensity_mul_log hq μ hS)
  have hcond_nn : 0 ≤ condDiscEntropy p := by
    rw [condDiscEntropy_def]; refine integral_nonneg fun x ↦ mul_nonneg
      (marginalDensity_nonneg (binaryGaussianJointDensity_nonneg hq μ S) x)
      (Finset.sum_nonneg fun y _ ↦ ?_)
    rcases eq_or_lt_of_le (condProb_nonneg (binaryGaussianJointDensity_nonneg hq μ S) y x) with
      hc0 | hcpos
    · rw [← hc0, zero_mul]
    · exact mul_nonneg hcpos.le (Real.log_nonneg ((one_le_div hcpos).mpr
        (condProb_le_one (binaryGaussianJointDensity_nonneg hq μ S) y x)))
  rw [hsub, discEntropy_binaryGaussianJointDensity q μ hS]; linarith

private lemma inner_single2 (a b : ℝ) :
    ⟪EuclideanSpace.single 0 a,
      ((b • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin) (EuclideanSpace.single 0 a)⟫ =
      a * (b * a) := by
  rw [show ((b • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin) (EuclideanSpace.single 0 a) =
      b • EuclideanSpace.single 0 a by ext i; simp,
    real_inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]; simp; ring

/-- Witness showing that replacing `A` by `S⁻¹` or `S` in the Gaussian quadratic-form expectation
identities fails in general even for `A = I` and `S = 2 • I`. -/
theorem exists_quadForm_paper_formula_false :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ) (μ : EuclideanSpace ℝ (Fin 2)), S.PosDef ∧
      ∫ x, ⟪x, A.toEuclideanLin x⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) ≠
        (A * S).trace + ⟪μ, S⁻¹.toEuclideanLin μ⟫ ∧
      ∫ x, ⟪x + μ, A.toEuclideanLin (x + μ)⟫ ∂(ProbabilityTheory.multivariateGaussian μ S) ≠
        (A * S).trace + 4 * ⟪μ, S.toEuclideanLin μ⟫ := by
  set μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set S : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hS : S.PosDef := Matrix.PosDef.one.smul (by norm_num)
  refine ⟨1, S, μ, hS, ?_⟩
  have h1 : ⟪μ, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin μ⟫ = 1 := by
    have h := inner_single2 1 1; rw [one_smul] at h; exact h.trans (by norm_num)
  have h2 : ⟪μ, S.toEuclideanLin μ⟫ = 2 := (inner_single2 1 2).trans (by norm_num)
  have hinv : S⁻¹ = (2 : ℝ)⁻¹ • 1 := Matrix.inv_eq_right_inv
    (by rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ (by norm_num),
      one_smul])
  have h3 : ⟪μ, S⁻¹.toEuclideanLin μ⟫ = 2⁻¹ := by
    rw [hinv]; exact (inner_single2 1 2⁻¹).trans (by norm_num)
  have htr : ((1 : Matrix (Fin 2) (Fin 2) ℝ) * S).trace = 4 := by
    rw [one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; norm_num
  rw [integral_quadForm_multivariateGaussian 1 μ hS.posSemidef,
    integral_add_quadForm_multivariateGaussian 1 μ hS.posSemidef, htr, h1, h2, h3]
  constructor <;> norm_num

/-- Witness showing that the unbounded linear expression $2 \min(q, 1 - q) \mu^T S^{-1} \mu$
can strictly exceed the binary Gaussian mutual information $I(X; Y) \le \log 2$. -/
theorem exists_binaryGaussian_paper_lower_bound_false :
    ∃ (q : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) (S : Matrix (Fin 2) (Fin 2) ℝ),
      q ∈ Set.Icc (0 : ℝ) 1 ∧ S.PosDef ∧ hybridMutualInfo (binaryGaussianJointDensity q μ S) <
        2 * min q (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  set μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  refine ⟨2⁻¹, μ, 1, ⟨by norm_num, by norm_num⟩, Matrix.PosDef.one, ?_⟩
  have hmi : hybridMutualInfo (binaryGaussianJointDensity 2⁻¹ μ 1) ≤ Real.log 2 := by
    simpa [Real.binEntropy_two_inv] using binaryGaussianMutualInfo_le_binEntropy
      (q := (2⁻¹ : ℝ)) ⟨by norm_num, by norm_num⟩ μ Matrix.PosDef.one
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hquad : ⟪μ, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.toEuclideanLin μ⟫ = 4 := by
    rw [inv_one]; have h := inner_single2 2 1; rw [one_smul] at h; exact h.trans (by norm_num)
  rw [hquad]; have hmin : (2 : ℝ) * min (2⁻¹ : ℝ) (1 - 2⁻¹) * 4 = 4 := by norm_num
  linarith

end MutualInformationBounds

/-! ### 4. Error Probability Lower Bounds for Binary Gaussian Classification -/

section ErrorProbabilityLowerBounds

private lemma binaryGaussian_mi_le_quad {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (InformationTheory.mutualInfoRV
      (Prod.fst : EuclideanSpace ℝ (Fin n) × Fin 2 → EuclideanSpace ℝ (Fin n))
      Prod.snd (jointMeasure (binaryGaussianJointDensity q μ S))).toReal ≤
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  rw [mutualInfoRV_binaryGaussianJointDensity_eq]
  exact toReal_mutualInfo_binaryGaussianJointDensity_le hq μ hS

private lemma binaryGaussian_mi_le_quad_of_law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → Fin 2}
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = jointMeasure (binaryGaussianJointDensity q μ S)) :
    (InformationTheory.mutualInfoRV X Y P).toReal ≤
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  rw [InformationTheory.mutualInfoRV_def, hXY]
  exact toReal_mutualInfo_binaryGaussianJointDensity_le hq μ hS

private lemma binaryGaussian_shannonEntropy_eq_of_law {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} {Y : Ω → Fin 2}
    (hX : Measurable X) (hY : Measurable Y)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = jointMeasure (binaryGaussianJointDensity q μ S)) :
    InformationTheory.shannonEntropyRVReal Y P = Real.binEntropy q := by
  have hmap : P.map Y = (jointMeasure (binaryGaussianJointDensity q μ S)).map Prod.snd := by
    rw [← hXY, Measure.map_map measurable_snd (hX.prodMk hY)]; rfl
  rw [InformationTheory.shannonEntropyRVReal_def, hmap,
    ← InformationTheory.shannonEntropyRVReal_def]
  exact shannonEntropyRVReal_snd_binaryGaussianJointDensity hq μ hS

/-- Error probability lower bound for the binary Gaussian classification model under an arbitrary
stochastic Markov chain $Y \to X \to \hat{Y}$ on any standard Borel probability space whose
$(X, Y)$-marginal follows `jointMeasure (binaryGaussianJointDensity q μ S)`. -/
theorem binaryGaussian_errorProb_ge {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y Yhat : Ω → Fin 2}
    (hX : Measurable X) (hY : Measurable Y) (hYhat : Measurable Yhat)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = jointMeasure (binaryGaussianJointDensity q μ S))
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P) :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Y P -
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Y P -
        (InformationTheory.mutualInfoRV X Y P).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y Yhat P := by
  have hbase := errorProb_ge_of_markov_binary (P := P)
    (Fintype.card_fin 2) hY hX hYhat hmarkov
  have hmi := binaryGaussian_mi_le_quad_of_law hq μ hS hXY
  exact le_trans (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) (by norm_num))) hbase

/-- Error probability lower bound for the binary Gaussian classification model under an arbitrary
measurable deterministic classifier $f : \mathbb{R}^n \to \{0, 1\}$. -/
theorem binaryGaussian_errorProb_ge_of_classifier {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → Fin 2} (hf : Measurable f) :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Prod.snd
        (jointMeasure (binaryGaussianJointDensity q μ S)) -
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Prod.snd
          (jointMeasure (binaryGaussianJointDensity q μ S)) -
        (InformationTheory.mutualInfoRV Prod.fst Prod.snd
          (jointMeasure (binaryGaussianJointDensity q μ S))).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Prod.snd (f ∘ Prod.fst) (jointMeasure (binaryGaussianJointDensity q μ S)) := by
  have : IsProbabilityMeasure (jointMeasure (binaryGaussianJointDensity q μ S)) :=
    isProbabilityMeasure_binaryGaussianJointDensity hq μ hS
  have hbase := errorProb_ge_of_classifier_binary
    (P := jointMeasure (binaryGaussianJointDensity q μ S))
    (Fintype.card_fin 2) measurable_snd.aemeasurable measurable_fst.aemeasurable hf
  have hmi := binaryGaussian_mi_le_quad hq μ hS
  exact le_trans (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) (by norm_num))) hbase

private lemma errorProb_closedForm_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} {Y Yhat : Ω → Fin 2}
    (hX : Measurable X) (hY : Measurable Y)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = jointMeasure (binaryGaussianJointDensity q μ S))
    (hbase : max 0 ((2 + InformationTheory.shannonEntropyRVReal Y P -
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Y P -
        (InformationTheory.mutualInfoRV X Y P).toReal - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y Yhat P) :
    max 0 ((2 + Real.binEntropy q - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((Real.binEntropy q -
        4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y Yhat P := by
  have hH := binaryGaussian_shannonEntropy_eq_of_law hq μ hS hX hY hXY
  have hmi := binaryGaussian_mi_le_quad_of_law hq μ hS hXY
  set M := 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫
  set I := (InformationTheory.mutualInfoRV X Y P).toReal
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hH_le : Real.binEntropy q ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hsq : (Real.binEntropy q - I - 2) ^ 2 ≤ (Real.binEntropy q - M - 2) ^ 2 := by
    have h1 : Real.binEntropy q - M - 2 ≤ Real.binEntropy q - I - 2 := by linarith
    have h2 : Real.binEntropy q - I - 2 ≤ 0 := by linarith
    nlinarith
  have hsqrt : Real.sqrt ((Real.binEntropy q - I - 2) ^ 2 + 4) ≤
      Real.sqrt ((Real.binEntropy q - M - 2) ^ 2 + 4) := Real.sqrt_le_sqrt (by linarith)
  rw [hH] at hbase
  have hle : (2 + Real.binEntropy q - M - Real.sqrt ((Real.binEntropy q - M - 2) ^ 2 + 4)) / 4 ≤
      (2 + Real.binEntropy q - M - Real.sqrt ((Real.binEntropy q - I - 2) ^ 2 + 4)) / 4 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  exact le_trans (max_le_max_left 0 hle) hbase

/-- Closed-form error probability lower bound in terms of `Real.binEntropy q` and
$4 q (1 - q) \mu^T S^{-1} \mu$ under an arbitrary stochastic Markov chain $Y \to X \to \hat{Y}$
on any standard Borel probability space whose $(X, Y)$-marginal follows the binary Gaussian
model. -/
theorem binaryGaussian_errorProb_ge_closedForm {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Y Yhat : Ω → Fin 2}
    (hX : Measurable X) (hY : Measurable Y) (hYhat : Measurable Yhat)
    (hXY : P.map (fun ω ↦ (X ω, Y ω)) = jointMeasure (binaryGaussianJointDensity q μ S))
    (hmarkov : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Y Yhat P) :
    max 0 ((2 + Real.binEntropy q - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((Real.binEntropy q -
        4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - 2) ^ 2 + 4)) / 4) ≤
      errorProb Y Yhat P :=
  errorProb_closedForm_of_bound hq μ hS hX hY hXY
    (binaryGaussian_errorProb_ge hq μ hS hX hY hYhat hXY hmarkov)

/-- Closed-form error probability lower bound in terms of `Real.binEntropy q` and
$4 q (1 - q) \mu^T S^{-1} \mu$ for a measurable deterministic classifier
$f : \mathbb{R}^n \to \{0, 1\}$. -/
theorem binaryGaussian_errorProb_ge_of_classifier_closedForm {n : ℕ} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → Fin 2} (hf : Measurable f) :
    max 0 ((2 + Real.binEntropy q - 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((Real.binEntropy q -
        4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ - 2) ^ 2 + 4)) / 4) ≤
      errorProb Prod.snd (f ∘ Prod.fst) (jointMeasure (binaryGaussianJointDensity q μ S)) :=
  errorProb_closedForm_of_bound hq μ hS measurable_fst measurable_snd
    (by simp)
    (binaryGaussian_errorProb_ge_of_classifier hq μ hS hf)

end ErrorProbabilityLowerBounds

/-! ### 5. Domain-Authentic Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Witness prior weight `q = 1 / 3`. -/
def binaryWitnessQ : ℝ := 1 / 3
/-- Witness mean vector `(1, 2) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def binaryWitnessMu : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
/-- Witness anisotropic diagonal covariance matrix `diag(2, 3)`. -/
def binaryWitnessSigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
/-- Joint density of the two-dimensional anisotropic binary Gaussian witness. -/
def binaryWitnessDensity : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
  binaryGaussianJointDensity binaryWitnessQ binaryWitnessMu binaryWitnessSigma

/-- Positive-definiteness of `binaryWitnessSigma = diag(2, 3)`. -/
theorem posDef_binaryWitnessSigma : binaryWitnessSigma.PosDef :=
  Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma mahalanobis_diag2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, (Matrix.diagonal ![a, b])⁻¹.toEuclideanLin v⟫ = ‖v 0‖ ^ 2 * a⁻¹ + ‖v 1‖ ^ 2 * b⁻¹ := by
  have hinv : (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv
    (by rw [Matrix.diagonal_mul_diagonal]; ext i j
        fin_cases i <;> fin_cases j <;> simp [ha.ne', hb.ne'])
  have hdiag := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) ![a⁻¹, b⁻¹] v
  change ⟪(Matrix.diagonal ![a⁻¹, b⁻¹]).toEuclideanLin v, v⟫ = _ at hdiag
  rw [hinv, real_inner_comm]; simpa [Fin.sum_univ_two, RCLike.re_to_real] using hdiag

/-- Exact Mahalanobis squared distance `⟪binaryWitnessMu, binaryWitnessSigma⁻¹ binaryWitnessMu⟫`
equals `11 / 6`. -/
theorem mahalanobis_binaryWitness :
    ⟪binaryWitnessMu, binaryWitnessSigma⁻¹.toEuclideanLin binaryWitnessMu⟫ = 11 / 6 := by
  rw [binaryWitnessSigma, mahalanobis_diag2 (by norm_num) (by norm_num)]
  simp [binaryWitnessMu]; norm_num

/-- Strict positivity `0 < hybridMutualInfo binaryWitnessDensity`. -/
theorem hybridMutualInfo_binaryWitness_pos : 0 < hybridMutualInfo binaryWitnessDensity := by
  have hq : binaryWitnessQ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [binaryWitnessQ],
    by norm_num [binaryWitnessQ]⟩
  have hge := binaryGaussianMutualInfo_ge_repaired hq binaryWitnessMu posDef_binaryWitnessSigma
  rw [mahalanobis_binaryWitness] at hge
  have hexp : Real.exp (-2⁻¹ * (11 / 6 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos : 0 < 2 * binaryWitnessQ * (1 - binaryWitnessQ) *
      (1 - Real.exp (-2⁻¹ * (11 / 6 : ℝ))) := by rw [binaryWitnessQ]; nlinarith
  exact lt_of_lt_of_le hpos hge

/-- Strict mutual-information bounds on `binaryWitnessDensity`:
`0 < (4 / 9) * (1 - exp(-11 / 12)) ≤ I(X; Y) < 44 / 27`. -/
theorem binaryWitness_mutualInfo_strict_bounds :
    0 < (4 / 9 : ℝ) * (1 - Real.exp (-11 / 12)) ∧
      (4 / 9 : ℝ) * (1 - Real.exp (-11 / 12)) ≤ hybridMutualInfo binaryWitnessDensity ∧
      hybridMutualInfo binaryWitnessDensity <
        4 * binaryWitnessQ * (1 - binaryWitnessQ) *
          ⟪binaryWitnessMu, binaryWitnessSigma⁻¹.toEuclideanLin binaryWitnessMu⟫ := by
  have hq : binaryWitnessQ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [binaryWitnessQ],
    by norm_num [binaryWitnessQ]⟩
  have hge := binaryGaussianMutualInfo_ge_repaired hq binaryWitnessMu posDef_binaryWitnessSigma
  rw [mahalanobis_binaryWitness] at hge
  have hq_val : (4 / 9 : ℝ) * (1 - Real.exp (-11 / 12)) =
      2 * binaryWitnessQ * (1 - binaryWitnessQ) * (1 - Real.exp (-2⁻¹ * (11 / 6 : ℝ))) := by
    rw [binaryWitnessQ]; ring_nf
  have hexp : Real.exp (-11 / 12 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos : 0 < (4 / 9 : ℝ) * (1 - Real.exp (-11 / 12)) := by nlinarith
  have hmi_le_bin := binaryGaussianMutualInfo_le_binEntropy hq binaryWitnessMu
    posDef_binaryWitnessSigma
  have hbin_le : Real.binEntropy binaryWitnessQ ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hub_val : 4 * binaryWitnessQ * (1 - binaryWitnessQ) *
      ⟪binaryWitnessMu, binaryWitnessSigma⁻¹.toEuclideanLin binaryWitnessMu⟫ = 44 / 27 := by
    rw [mahalanobis_binaryWitness, binaryWitnessQ]; norm_num
  refine ⟨hpos, hq_val ▸ hge, ?_⟩; dsimp only [binaryWitnessDensity]; rw [hub_val]; linarith

private lemma errorProb_const_one_eq {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    errorProb Prod.snd ((fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Fin 2)) ∘ Prod.fst)
      (jointMeasure (binaryGaussianJointDensity q μ S)) = q := by
  rw [errorProb_def]
  have hset : ({ω : EuclideanSpace ℝ (Fin n) × Fin 2 |
      Prod.snd ω ≠ ((fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : Fin 2)) ∘ Prod.fst) ω} :
      Set (EuclideanSpace ℝ (Fin n) × Fin 2)) = Prod.snd ⁻¹' ({0} : Set (Fin 2)) := by
    ext ⟨x, y⟩; fin_cases y <;> simp
  rw [hset, Measure.real, ← Measure.snd_apply (measurableSet_singleton 0),
    snd_jointMeasure (binaryGaussianJointDensity_nonneg hq μ S)
      (integrable_binaryGaussianJointDensity q μ hS)
      (sum_integral_binaryGaussianJointDensity q μ hS),
    PMF.toMeasure_apply_singleton _ 0 (measurableSet_singleton 0), marginalProbPMF_apply,
    ENNReal.toReal_ofReal (marginalProb_nonneg (binaryGaussianJointDensity_nonneg hq μ S) 0),
    marginalProb_binaryGaussianJointDensity_zero q μ hS]

/-- Strict inequality in the binary Gaussian error-probability lower bound on
`binaryWitnessDensity` for the constant classifier. -/
theorem binaryWitness_errorProb_strict :
    max 0 ((2 + InformationTheory.shannonEntropyRVReal Prod.snd
        (jointMeasure binaryWitnessDensity) -
      4 * binaryWitnessQ * (1 - binaryWitnessQ) *
        ⟪binaryWitnessMu, binaryWitnessSigma⁻¹.toEuclideanLin binaryWitnessMu⟫ -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Prod.snd
          (jointMeasure binaryWitnessDensity) -
        (InformationTheory.mutualInfoRV
          (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2))
          Prod.snd (jointMeasure binaryWitnessDensity)).toReal - 2) ^ 2 + 4)) / 4) <
      errorProb Prod.snd ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Fin 2)) ∘ Prod.fst)
        (jointMeasure binaryWitnessDensity) := by
  dsimp only [binaryWitnessDensity]
  have hq : binaryWitnessQ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [binaryWitnessQ],
    by norm_num [binaryWitnessQ]⟩
  have hH := shannonEntropyRVReal_snd_binaryGaussianJointDensity hq binaryWitnessMu
    posDef_binaryWitnessSigma
  have hH_le : Real.binEntropy binaryWitnessQ ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hub_val : 4 * binaryWitnessQ * (1 - binaryWitnessQ) *
      ⟪binaryWitnessMu, binaryWitnessSigma⁻¹.toEuclideanLin binaryWitnessMu⟫ = 44 / 27 := by
    rw [mahalanobis_binaryWitness, binaryWitnessQ]; norm_num
  set I := (InformationTheory.mutualInfoRV
    (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2))
    Prod.snd (jointMeasure (binaryGaussianJointDensity binaryWitnessQ binaryWitnessMu
      binaryWitnessSigma))).toReal
  have hsqrt_ge : 2 ≤ Real.sqrt ((Real.binEntropy binaryWitnessQ - I - 2) ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (Real.binEntropy binaryWitnessQ - I - 2)])
  have hnum_neg : (2 + Real.binEntropy binaryWitnessQ - 44 / 27 -
      Real.sqrt ((Real.binEntropy binaryWitnessQ - I - 2) ^ 2 + 4)) / 4 < 0 := by linarith
  rw [hH, hub_val]; change max 0 ((2 + Real.binEntropy binaryWitnessQ - 44 / 27 -
    Real.sqrt ((Real.binEntropy binaryWitnessQ - I - 2) ^ 2 + 4)) / 4) < _
  rw [max_eq_left hnum_neg.le,
    errorProb_const_one_eq hq binaryWitnessMu posDef_binaryWitnessSigma, binaryWitnessQ]; norm_num

/-- Non-trivial positive lower-bound regime witness for the binary Gaussian error-probability
bound: `0 < LB < 1 / 2`. -/
theorem binaryNontrivialErrorWitness_strict :
    let q : ℝ := 2⁻¹
    let μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (4⁻¹ : ℝ)
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let P := jointMeasure (binaryGaussianJointDensity q μ S)
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun _ ↦ 1
    0 < max 0 ((2 + InformationTheory.shannonEntropyRVReal Prod.snd P -
      4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
      Real.sqrt ((InformationTheory.shannonEntropyRVReal Prod.snd P -
        (InformationTheory.mutualInfoRV Prod.fst Prod.snd P).toReal - 2) ^ 2 + 4)) / 4) ∧
      max 0 ((2 + InformationTheory.shannonEntropyRVReal Prod.snd P -
        4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ -
        Real.sqrt ((InformationTheory.shannonEntropyRVReal Prod.snd P -
          (InformationTheory.mutualInfoRV Prod.fst Prod.snd P).toReal - 2) ^ 2 + 4)) / 4) <
        errorProb Prod.snd (f ∘ Prod.fst) P := by
  dsimp only
  set q : ℝ := 2⁻¹; set μ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (4⁻¹ : ℝ)
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hS : S.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hquad : ⟪μ, S⁻¹.toEuclideanLin μ⟫ = 16⁻¹ := by
    rw [mahalanobis_diag2 (by norm_num) (by norm_num)]; simp [μ]; norm_num
  set P := jointMeasure (binaryGaussianJointDensity q μ S)
  set I := (InformationTheory.mutualInfoRV
    (Prod.fst : EuclideanSpace ℝ (Fin 2) × Fin 2 → EuclideanSpace ℝ (Fin 2)) Prod.snd P).toReal
  have hH : InformationTheory.shannonEntropyRVReal Prod.snd P = Real.log 2 := by
    rw [shannonEntropyRVReal_snd_binaryGaussianJointDensity hq μ hS, Real.binEntropy_two_inv]
  have hmi_nn : 0 ≤ I := ENNReal.toReal_nonneg
  have hmi_le : I ≤ 16⁻¹ := by
    dsimp only [I]; rw [mutualInfoRV_binaryGaussianJointDensity_eq]
    have h := toReal_mutualInfo_binaryGaussianJointDensity_le hq μ hS; rw [hquad] at h; linarith
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hsqrt_lt : Real.sqrt ((Real.log 2 - I - 2) ^ 2 + 4) < 2.43 := by
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    have hsq_le : (Real.log 2 - I - 2) ^ 2 ≤ (0.6931471803 - 16⁻¹ - 2 : ℝ) ^ 2 := by
      have h1 : (0.6931471803 - 16⁻¹ - 2 : ℝ) ≤ Real.log 2 - I - 2 := by linarith
      have h2 : Real.log 2 - I - 2 ≤ 0 := by linarith
      nlinarith
    linarith
  have hsqrt_ge : 2 ≤ Real.sqrt ((Real.log 2 - I - 2) ^ 2 + 4) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (Real.log 2 - I - 2)])
  have hq_val : 4 * q * (1 - q) * (16⁻¹ : ℝ) = 16⁻¹ := by dsimp [q]; norm_num
  have hnum_pos : 0 < (2 + Real.log 2 - 4 * q * (1 - q) * 16⁻¹ -
      Real.sqrt ((Real.log 2 - I - 2) ^ 2 + 4)) / 4 := by linarith
  have hnum_lt : (2 + Real.log 2 - 4 * q * (1 - q) * 16⁻¹ -
      Real.sqrt ((Real.log 2 - I - 2) ^ 2 + 4)) / 4 < 2⁻¹ := by linarith
  rw [hH, hquad, errorProb_const_one_eq hq μ hS]
  exact ⟨lt_max_of_lt_right hnum_pos, max_lt (by norm_num) hnum_lt⟩

end NonVacuityWitnesses

end Papers.arxiv_2210_01000

end
