module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu,
Wei Shao, "Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training
Deep Learning Classification Systems", arXiv:2209.10058 (v1), https://arxiv.org/abs/2209.10058.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2209_10058.HybridMeasure
public import Papers.arxiv_2209_10058.QuadraticForms

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Binary Gaussian Classification Data Model and Theorem 5 Mutual Information Bounds

This module formalizes the binary Gaussian classification data model and Theorem 5 from Section 5
and Appendix G of Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, and Wei Shao,
*"Mutual Information Learned Classifiers: an Information-theoretic Viewpoint of Training Deep
Learning Classification Systems"* (`arXiv:2209.10058v1`), proved under standard Lean axioms.

## Main declarations

- **Binary Gaussian data model & hybrid-measure bridges** (in `Papers.«arxiv-2209.10058»`):
  `binaryGaussianJointPDF`, `binaryGaussianMixturePDF`, `binaryGaussianCondDiffEntropy`,
  `binaryGaussianMarginalDiffEntropy`, `binaryGaussianMutualInfo`,
  `binaryGaussianCondLabelEntropy`, `isHybridJointPDF_binaryGaussianJointPDF`,
  `hybridMarginalX_binaryGaussianJointPDF`, `hybridMarginalY_binaryGaussianJointPDF_false`,
  `hybridMarginalY_binaryGaussianJointPDF_true`,
  `discreteEntropy_hybridMarginalY_binaryGaussianJointPDF`,
  `hybridMutualInfo_binaryGaussianJointPDF`, `binaryGaussianJointMeasure`,
  `isProbabilityMeasure_binaryGaussianJointMeasure`,
  `shannonEntropyReal_binaryGaussianJointMeasure_fst`, `mutualInfo_binaryGaussianJointMeasure`,
  `mutualInfo_binaryGaussianJointMeasure_ne_top`, `toReal_mutualInfo_binaryGaussianJointMeasure`.
- **Theorem 5 (mutual information bounds & 1D counterexample)**:
  `log_binaryGaussianMixturePDF_ge`, `log_binaryGaussianMixturePDF_le`,
  `binaryGaussianMarginalDiffEntropy_le_add_four_mul`, `binaryGaussianMutualInfo_le_four_mul`,
  `binaryGaussianIMinus`, `binaryGaussianIPlus`, `binaryGaussianIMinus_eq`,
  `binaryGaussianIPlus_eq`, `binaryGaussianMarginalDiffEntropy_le_add_min_IMinus_IPlus`,
  `binaryGaussianMutualInfo_le_two_mul_min`, `binaryGaussianMarginalDiffEntropy_ge_integral_min`,
  `binaryGaussianMutualInfo_ge_integral_min_sub`, `binaryGaussianMutualInfo_eq_weighted_kl`,
  `binaryGaussianMutualInfo_nonneg`,
  `binaryGaussianMutualInfo_eq_binEntropy_sub_condLabelEntropy`,
  `binaryGaussianMutualInfo_le_binEntropy`, `binaryGaussianMutualInfo_fin_one_lt_two_mul_min`.

## Source correspondence

In `main_AAAI2023_V2.tex`:
- Section 5 (`\eqref{Defn:BinaryClassificationDataModel}`) & Appendix G
  (`\eqref{Eq:XMarginalDistribution}`, `\eqref{Eq:ConditionalEntropy_XcY}`, `\eqref{Eq:XEntropy}`,
  `\eqref{Defn:MIinBinaryClassificationModel}`): data model & hybrid-measure bridges.
- Section 5 Theorem 5 (`\label{Thm:BinaryClassificationDataModelTruthMI}`) & Appendix G
  (`\label{Thm:BinaryClassificationDataModelTruthMIApp}`): MI bounds and 1D counterexample.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_10058

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Binary Gaussian Classification Data Model and Hybrid-Measure Bridges -/

section BinaryGaussianDataModel

variable {n : ℕ}

/-- Hybrid joint density of the binary Gaussian classification model: `false` maps to class `+1`
(weight `1 - q`, mean `+μ`) and `true` maps to class `-1` (weight `q`, mean `-μ`). -/
def binaryGaussianJointPDF (q : ℝ) (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : Bool) : ℝ :=
  if y then q * multivariateGaussianPDFReal (-μ) S x
  else (1 - q) * multivariateGaussianPDFReal μ S x

/-- Definitional unfolding of `binaryGaussianJointPDF`. -/
theorem binaryGaussianJointPDF_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    binaryGaussianJointPDF q μ S = fun x y ↦
      if y then q * multivariateGaussianPDFReal (-μ) S x
      else (1 - q) * multivariateGaussianPDFReal μ S x := by rfl

/-- Pointwise evaluation of `binaryGaussianJointPDF`. -/
@[simp, grind =]
theorem binaryGaussianJointPDF_apply (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : Bool) :
    binaryGaussianJointPDF q μ S x y =
      if y then q * multivariateGaussianPDFReal (-μ) S x
      else (1 - q) * multivariateGaussianPDFReal μ S x := by rfl

/-- Marginal feature density `p_X` of the binary Gaussian classification data model. -/
def binaryGaussianMixturePDF (q : ℝ) (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - q) * multivariateGaussianPDFReal μ S x + q * multivariateGaussianPDFReal (-μ) S x

/-- Definitional unfolding of `binaryGaussianMixturePDF`. -/
theorem binaryGaussianMixturePDF_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    binaryGaussianMixturePDF q μ S = fun x ↦
      (1 - q) * multivariateGaussianPDFReal μ S x +
        q * multivariateGaussianPDFReal (-μ) S x := by rfl

/-- Pointwise evaluation of `binaryGaussianMixturePDF`. -/
@[simp, grind =]
theorem binaryGaussianMixturePDF_apply (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    binaryGaussianMixturePDF q μ S x =
      (1 - q) * multivariateGaussianPDFReal μ S x +
        q * multivariateGaussianPDFReal (-μ) S x := by rfl

/-- Measurability of `binaryGaussianMixturePDF q μ S`. -/
theorem measurable_binaryGaussianMixturePDF (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : Measurable (binaryGaussianMixturePDF q μ S) := by
  rw [binaryGaussianMixturePDF_def]
  exact ((measurable_multivariateGaussianPDFReal μ S).const_mul (1 - q)).add
    ((measurable_multivariateGaussianPDFReal (-μ) S).const_mul q)

/-- For `q ∈ [0, 1]`, `binaryGaussianMixturePDF q μ S` is nonnegative everywhere. -/
theorem binaryGaussianMixturePDF_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ binaryGaussianMixturePDF q μ S x := by
  rw [binaryGaussianMixturePDF_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (multivariateGaussianPDFReal_nonneg μ S x))
    (mul_nonneg hq0 (multivariateGaussianPDFReal_nonneg (-μ) S x))

/-- For `q ∈ [0, 1]` and `hS : S.PosDef`, `binaryGaussianMixturePDF q μ S` is strictly positive. -/
theorem binaryGaussianMixturePDF_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 < binaryGaussianMixturePDF q μ S x := by
  have hp₁ := multivariateGaussianPDFReal_pos hS.det_pos μ x
  have hp₂ := multivariateGaussianPDFReal_pos hS.det_pos (-μ) x
  rw [binaryGaussianMixturePDF_apply]
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp [hp₁]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq1) hp₁.le) (mul_pos hq_pos hp₂)

/-- Integrability of `binaryGaussianMixturePDF q μ S * f` from componentwise integrability. -/
theorem integrable_binaryGaussianMixturePDF_mul (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : Integrable f (multivariateGaussian μ S))
    (hf₂ : Integrable f (multivariateGaussian (-μ) S)) :
    Integrable (fun x ↦ binaryGaussianMixturePDF q μ S x * f x) volume := by
  have h₁ := ((integrable_multivariateGaussianPDFReal_mul_iff μ hS f).mpr hf₁).const_mul (1 - q)
  have h₂ := ((integrable_multivariateGaussianPDFReal_mul_iff (-μ) hS f).mpr hf₂).const_mul q
  refine (h₁.add h₂).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [binaryGaussianMixturePDF_apply]; ring

/-- Expectation against `binaryGaussianMixturePDF q μ S` decomposes into the two Gaussians. -/
theorem integral_binaryGaussianMixturePDF_mul (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : Integrable f (multivariateGaussian μ S))
    (hf₂ : Integrable f (multivariateGaussian (-μ) S)) :
    ∫ x, binaryGaussianMixturePDF q μ S x * f x =
      (1 - q) * (∫ x, f x ∂(multivariateGaussian μ S)) +
        q * (∫ x, f x ∂(multivariateGaussian (-μ) S)) := by
  have h₁ := ((integrable_multivariateGaussianPDFReal_mul_iff μ hS f).mpr hf₁).const_mul (1 - q)
  have h₂ := ((integrable_multivariateGaussianPDFReal_mul_iff (-μ) hS f).mpr hf₂).const_mul q
  have hpt : (fun x ↦ binaryGaussianMixturePDF q μ S x * f x) = fun x ↦
      (1 - q) * (multivariateGaussianPDFReal μ S x * f x) +
        q * (multivariateGaussianPDFReal (-μ) S x * f x) :=
    funext fun x ↦ by rw [binaryGaussianMixturePDF_apply]; ring
  rw [hpt, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_multivariateGaussianPDFReal_mul μ hS f,
    integral_multivariateGaussianPDFReal_mul (-μ) hS f]

/-- When `S.PosDef`, `binaryGaussianMixturePDF q μ S` is integrable. -/
theorem integrable_binaryGaussianMixturePDF (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (binaryGaussianMixturePDF q μ S) volume := by
  simpa only [mul_one] using integrable_binaryGaussianMixturePDF_mul q μ hS
    (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))

/-- When `S.PosDef`, `binaryGaussianMixturePDF q μ S` integrates to `1`. -/
theorem integral_binaryGaussianMixturePDF (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, binaryGaussianMixturePDF q μ S x = 1 := by
  have h := integral_binaryGaussianMixturePDF_mul q μ hS (integrable_const (1 : ℝ))
    (integrable_const (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h; linarith

/-- Conditional differential entropy `h(X | Y)` of the binary Gaussian model. -/
def binaryGaussianCondDiffEntropy (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ n * S.det)

/-- Definitional unfolding of `binaryGaussianCondDiffEntropy`. -/
theorem binaryGaussianCondDiffEntropy_def (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    binaryGaussianCondDiffEntropy n S = 2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ n * S.det) :=
  by rfl

/-- Matrix-determinant form of `binaryGaussianCondDiffEntropy` matching `2⁻¹ * log |2πeΣ|`. -/
theorem binaryGaussianCondDiffEntropy_eq_log_det_smul (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) :
    binaryGaussianCondDiffEntropy n S = 2⁻¹ * Real.log (((2 * Real.pi * Real.exp 1) • S).det) := by
  rw [binaryGaussianCondDiffEntropy_def, Matrix.det_smul, Fintype.card_fin]

/-- Decomposition of `binaryGaussianCondDiffEntropy n S` when `S.PosDef`. -/
theorem binaryGaussianCondDiffEntropy_eq_neg_log_inv_sqrt_add {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) :
    binaryGaussianCondDiffEntropy n S =
      -Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) + (n : ℝ) / 2 := by
  have hdet : 0 < S.det := hS.det_pos
  have hexp : (0 : ℝ) < (Real.exp 1) ^ n := by positivity
  rw [binaryGaussianCondDiffEntropy_def, Real.log_inv, neg_neg, Real.log_sqrt (by positivity),
    mul_pow, show (2 * Real.pi) ^ n * Real.exp 1 ^ n * S.det =
      ((2 * Real.pi) ^ n * S.det) * Real.exp 1 ^ n by ring,
    Real.log_mul (by positivity) hexp.ne', Real.log_pow, Real.log_exp]; ring

/-- Pointwise logarithm of `multivariateGaussianPDFReal m S x` when `S.PosDef`. -/
theorem log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    Real.log (multivariateGaussianPDFReal m S x) =
      Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) -
        2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
  have hdet : 0 < S.det := hS.det_pos
  rw [multivariateGaussianPDFReal_eq_inv_sqrt m hS x,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring

/-- Integrability of `multivariateGaussianPDFReal m S * log (multivariateGaussianPDFReal m S)`. -/
theorem integrable_mul_log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦
      multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x)) volume := by
  rw [integrable_multivariateGaussianPDFReal_mul_iff m hS]
  simp_rw [log_multivariateGaussianPDFReal m hS]
  exact (integrable_const _).sub
    ((integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id S⁻¹ m).const_mul _)

/-- Exact differential entropy of a multivariate Gaussian law. -/
theorem integral_mul_log_multivariateGaussianPDFReal (m : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    -∫ x, multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x) =
      binaryGaussianCondDiffEntropy n S := by
  have hquad := integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := multivariateGaussian m S) IsGaussian.memLp_two_id S⁻¹ m
  rw [integral_multivariateGaussianPDFReal_mul m hS]
  simp_rw [log_multivariateGaussianPDFReal m hS]
  rw [integral_sub (integrable_const _) (hquad.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul,
    integral_inner_sub_inv_toEuclideanLin_multivariateGaussian m hS,
    binaryGaussianCondDiffEntropy_eq_neg_log_inv_sqrt_add hS]; ring

/-- Weighted sum of class-conditional Gaussian differential entropies equals
`binaryGaussianCondDiffEntropy n S`. -/
theorem binaryGaussianCondDiffEntropy_weighted_sum (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (1 - q) * (-∫ x, multivariateGaussianPDFReal μ S x *
        Real.log (multivariateGaussianPDFReal μ S x)) +
      q * (-∫ x, multivariateGaussianPDFReal (-μ) S x *
        Real.log (multivariateGaussianPDFReal (-μ) S x)) =
      binaryGaussianCondDiffEntropy n S := by
  rw [integral_mul_log_multivariateGaussianPDFReal μ hS,
    integral_mul_log_multivariateGaussianPDFReal (-μ) hS]; ring

/-- Marginal differential entropy `h(X)` of the binary Gaussian mixture model. -/
def binaryGaussianMarginalDiffEntropy (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -∫ x, binaryGaussianMixturePDF q μ S x * Real.log (binaryGaussianMixturePDF q μ S x)

/-- Definitional unfolding of `binaryGaussianMarginalDiffEntropy`. -/
theorem binaryGaussianMarginalDiffEntropy_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : binaryGaussianMarginalDiffEntropy q μ S =
      -∫ x, binaryGaussianMixturePDF q μ S x * Real.log (binaryGaussianMixturePDF q μ S x) := by rfl

/-- Mutual information `I(X; Y) = h(X) - h(X | Y)` of the binary Gaussian model. -/
def binaryGaussianMutualInfo (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  binaryGaussianMarginalDiffEntropy q μ S - binaryGaussianCondDiffEntropy n S

/-- Definitional unfolding of `binaryGaussianMutualInfo`. -/
theorem binaryGaussianMutualInfo_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : binaryGaussianMutualInfo q μ S =
      binaryGaussianMarginalDiffEntropy q μ S - binaryGaussianCondDiffEntropy n S := by rfl

/-- Conditional label Shannon entropy `H(Y | X)` of the binary Gaussian model. -/
def binaryGaussianCondLabelEntropy (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ x, binaryGaussianMixturePDF q μ S x *
    Real.binEntropy ((1 - q) * multivariateGaussianPDFReal μ S x / binaryGaussianMixturePDF q μ S x)

/-- Definitional unfolding of `binaryGaussianCondLabelEntropy`. -/
theorem binaryGaussianCondLabelEntropy_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : binaryGaussianCondLabelEntropy q μ S =
      ∫ x, binaryGaussianMixturePDF q μ S x *
        Real.binEntropy ((1 - q) * multivariateGaussianPDFReal μ S x /
          binaryGaussianMixturePDF q μ S x) := by rfl

/-- For `q ∈ [0, 1]` and `S.PosDef`, `binaryGaussianJointPDF q μ S` is a hybrid joint PDF. -/
theorem isHybridJointPDF_binaryGaussianJointPDF {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsHybridJointPDF (binaryGaussianJointPDF q μ S) := by
  rw [isHybridJointPDF_iff]
  refine ⟨fun x y ↦ ?_, fun y ↦ ?_, ?_⟩
  · cases y
    · simpa only [binaryGaussianJointPDF_apply, Bool.false_eq_true, ↓reduceIte] using
        mul_nonneg (sub_nonneg.mpr hq1) (multivariateGaussianPDFReal_nonneg μ S x)
    · simpa only [binaryGaussianJointPDF_apply, ↓reduceIte] using
        mul_nonneg hq0 (multivariateGaussianPDFReal_nonneg (-μ) S x)
  · cases y
    · simpa only [binaryGaussianJointPDF_apply, Bool.false_eq_true, ↓reduceIte] using
        (integrable_multivariateGaussianPDFReal μ hS).const_mul (1 - q)
    · simpa only [binaryGaussianJointPDF_apply, ↓reduceIte] using
        (integrable_multivariateGaussianPDFReal (-μ) hS).const_mul q
  · rw [Fintype.sum_bool]
    simp only [binaryGaussianJointPDF_apply, Bool.false_eq_true, ↓reduceIte, integral_const_mul,
      integral_multivariateGaussianPDFReal μ hS, integral_multivariateGaussianPDFReal (-μ) hS,
      mul_one]; ring

/-- Feature marginal `hybridMarginalX` of `binaryGaussianJointPDF q μ S` is
`binaryGaussianMixturePDF q μ S`. -/
theorem hybridMarginalX_binaryGaussianJointPDF (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hybridMarginalX (binaryGaussianJointPDF q μ S) x = binaryGaussianMixturePDF q μ S x := by
  rw [hybridMarginalX_def, Fintype.sum_bool, binaryGaussianJointPDF_apply,
    binaryGaussianJointPDF_apply, binaryGaussianMixturePDF_apply]
  simp only [Bool.false_eq_true, ↓reduceIte, add_comm]

/-- Marginal label probability of class `false` (`+1`) is `1 - q`. -/
theorem hybridMarginalY_binaryGaussianJointPDF_false (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    hybridMarginalY (binaryGaussianJointPDF q μ S) false = 1 - q := by
  rw [hybridMarginalY_def]
  simp only [binaryGaussianJointPDF_apply, Bool.false_eq_true, ↓reduceIte, integral_const_mul,
    integral_multivariateGaussianPDFReal μ hS, mul_one]

/-- Marginal label probability of class `true` (`-1`) is `q`. -/
theorem hybridMarginalY_binaryGaussianJointPDF_true (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    hybridMarginalY (binaryGaussianJointPDF q μ S) true = q := by
  rw [hybridMarginalY_def]
  simp only [binaryGaussianJointPDF_apply, ↓reduceIte, integral_const_mul,
    integral_multivariateGaussianPDFReal (-μ) hS, mul_one]

/-- Discrete entropy of the label marginal of `binaryGaussianJointPDF q μ S` is `binEntropy q`. -/
theorem discreteEntropy_hybridMarginalY_binaryGaussianJointPDF (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    discreteEntropy (hybridMarginalY (binaryGaussianJointPDF q μ S)) = Real.binEntropy q := by
  rw [discreteEntropy_eq_sum_negMulLog, Fintype.sum_bool,
    hybridMarginalY_binaryGaussianJointPDF_true q μ hS,
    hybridMarginalY_binaryGaussianJointPDF_false q μ hS,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma integrable_const_mul_gaussian_mul_log {w : ℝ} (hw : 0 ≤ w)
    (m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦ (w * multivariateGaussianPDFReal m S x) *
      Real.log (w * multivariateGaussianPDFReal m S x)) volume := by
  rcases hw.eq_or_lt with rfl | hw_pos
  · simp only [zero_mul]; exact integrable_zero (EuclideanSpace ℝ (Fin n)) ℝ volume
  · refine (((integrable_multivariateGaussianPDFReal m hS).const_mul (w * Real.log w)).add
      ((integrable_mul_log_multivariateGaussianPDFReal m hS).const_mul w)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.log_mul hw_pos.ne' (multivariateGaussianPDFReal_pos hS.det_pos m x).ne']; ring

/-- Exact bridge: `hybridMutualInfo (binaryGaussianJointPDF q μ S)` equals
`binaryGaussianMutualInfo q μ S` whenever `q ∈ [0, 1]` and `S.PosDef`. -/
theorem hybridMutualInfo_binaryGaussianJointPDF {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    hybridMutualInfo (binaryGaussianJointPDF q μ S) = binaryGaussianMutualInfo q μ S := by
  have hp := isHybridJointPDF_binaryGaussianJointPDF hq0 hq1 μ hS
  have hlog : ∀ y : Bool, Integrable (fun x ↦
      binaryGaussianJointPDF q μ S x y * Real.log (binaryGaussianJointPDF q μ S x y)) volume := by
    intro y; cases y
    · simpa only [binaryGaussianJointPDF_apply, Bool.false_eq_true, ↓reduceIte] using
        integrable_const_mul_gaussian_mul_log (sub_nonneg.mpr hq1) μ hS
    · simpa only [binaryGaussianJointPDF_apply, ↓reduceIte] using
        integrable_const_mul_gaussian_mul_log hq0 (-μ) hS
  rw [hybridMutualInfo_eq_hybridDiffEntropy_sub_condDiffEntropy hp.nonneg hp.integrable hlog,
    binaryGaussianMutualInfo_def]
  have hmarg : hybridDiffEntropy (hybridMarginalX (binaryGaussianJointPDF q μ S)) =
      binaryGaussianMarginalDiffEntropy q μ S := by
    rw [hybridDiffEntropy_def, binaryGaussianMarginalDiffEntropy_def]
    simp_rw [hybridMarginalX_binaryGaussianJointPDF q μ S]
  have hterm (y : Bool) :
      hybridMarginalY (binaryGaussianJointPDF q μ S) y *
        instCondDiffEntropy (hybridCondX (binaryGaussianJointPDF q μ S)) y =
      hybridMarginalY (binaryGaussianJointPDF q μ S) y * binaryGaussianCondDiffEntropy n S := by
    by_cases hy : hybridMarginalY (binaryGaussianJointPDF q μ S) y = 0
    · rw [hy, zero_mul, zero_mul]
    · congr 1; rw [instCondDiffEntropy_eq_hybridDiffEntropy, hybridDiffEntropy_def]
      cases y
      · rw [hybridMarginalY_binaryGaussianJointPDF_false q μ hS] at hy
        have hpt : ∀ x, hybridCondX (binaryGaussianJointPDF q μ S) x false =
            multivariateGaussianPDFReal μ S x := fun x ↦ by
          rw [hybridCondX_def, hybridMarginalY_binaryGaussianJointPDF_false q μ hS]
          simp only [binaryGaussianJointPDF_apply, Bool.false_eq_true, ↓reduceIte,
            mul_div_cancel_left₀ _ hy]
        simp_rw [hpt]; exact integral_mul_log_multivariateGaussianPDFReal μ hS
      · rw [hybridMarginalY_binaryGaussianJointPDF_true q μ hS] at hy
        have hpt : ∀ x, hybridCondX (binaryGaussianJointPDF q μ S) x true =
            multivariateGaussianPDFReal (-μ) S x := fun x ↦ by
          rw [hybridCondX_def, hybridMarginalY_binaryGaussianJointPDF_true q μ hS]
          simp only [binaryGaussianJointPDF_apply, ↓reduceIte, mul_div_cancel_left₀ _ hy]
        simp_rw [hpt]; exact integral_mul_log_multivariateGaussianPDFReal (-μ) hS
  have hcond : condDiffEntropy (hybridMarginalY (binaryGaussianJointPDF q μ S))
      (hybridCondX (binaryGaussianJointPDF q μ S)) = binaryGaussianCondDiffEntropy n S := by
    rw [condDiffEntropy_def, Fintype.sum_bool, hterm true, hterm false,
      hybridMarginalY_binaryGaussianJointPDF_true q μ hS,
      hybridMarginalY_binaryGaussianJointPDF_false q μ hS]; ring
  rw [hmarg, hcond]

/-- Joint probability measure of `(Y, X)` in the binary Gaussian classification model on
`Bool × EuclideanSpace ℝ (Fin n)`, obtained by swapping `hybridJointMeasure`. -/
def binaryGaussianJointMeasure (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : Measure (Bool × EuclideanSpace ℝ (Fin n)) :=
  (hybridJointMeasure (binaryGaussianJointPDF q μ S)).map Prod.swap

/-- Definitional unfolding of `binaryGaussianJointMeasure`. -/
theorem binaryGaussianJointMeasure_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : binaryGaussianJointMeasure q μ S =
      (hybridJointMeasure (binaryGaussianJointPDF q μ S)).map Prod.swap := by rfl

/-- For `q ∈ [0, 1]` and `S.PosDef`, `binaryGaussianJointMeasure q μ S` is a probability law. -/
theorem isProbabilityMeasure_binaryGaussianJointMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    IsProbabilityMeasure (binaryGaussianJointMeasure q μ S) := by
  have : IsProbabilityMeasure (hybridJointMeasure (binaryGaussianJointPDF q μ S)) :=
    isProbabilityMeasure_hybridJointMeasure (isHybridJointPDF_binaryGaussianJointPDF hq0 hq1 μ hS)
  rw [binaryGaussianJointMeasure_def]
  exact ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Discrete Shannon entropy of `(binaryGaussianJointMeasure q μ S).fst` is `Real.binEntropy q`. -/
theorem shannonEntropyReal_binaryGaussianJointMeasure_fst {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    shannonEntropyReal (binaryGaussianJointMeasure q μ S).fst = Real.binEntropy q := by
  have hp := isHybridJointPDF_binaryGaussianJointPDF hq0 hq1 μ hS
  rw [binaryGaussianJointMeasure_def, Measure.fst_map_swap,
    shannonEntropyReal_hybridJointMeasure_snd hp,
    discreteEntropy_hybridMarginalY_binaryGaussianJointPDF q μ hS]

/-- Exact bridge: `mutualInfo (binaryGaussianJointMeasure q μ S)` equals
`ENNReal.ofReal (binaryGaussianMutualInfo q μ S)`. -/
theorem mutualInfo_binaryGaussianJointMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    mutualInfo (binaryGaussianJointMeasure q μ S) =
      ENNReal.ofReal (binaryGaussianMutualInfo q μ S) := by
  have hp := isHybridJointPDF_binaryGaussianJointPDF hq0 hq1 μ hS
  have : IsProbabilityMeasure (hybridJointMeasure (binaryGaussianJointPDF q μ S)) :=
    isProbabilityMeasure_hybridJointMeasure hp
  rw [binaryGaussianJointMeasure_def, mutualInfo_swap,
    mutualInfo_hybridJointMeasure hp, hybridMutualInfo_binaryGaussianJointPDF hq0 hq1 μ hS]

/-- `mutualInfo (binaryGaussianJointMeasure q μ S)` is finite for `q ∈ [0, 1]` and `S.PosDef`. -/
theorem mutualInfo_binaryGaussianJointMeasure_ne_top {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    mutualInfo (binaryGaussianJointMeasure q μ S) ≠ ∞ := by
  rw [mutualInfo_binaryGaussianJointMeasure hq0 hq1 μ hS]; exact ENNReal.ofReal_ne_top

/-- Real-valued mutual information of `binaryGaussianJointMeasure q μ S` equals
`binaryGaussianMutualInfo q μ S`. -/
theorem toReal_mutualInfo_binaryGaussianJointMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (mutualInfo (binaryGaussianJointMeasure q μ S)).toReal = binaryGaussianMutualInfo q μ S := by
  have hp := isHybridJointPDF_binaryGaussianJointPDF hq0 hq1 μ hS
  rw [mutualInfo_binaryGaussianJointMeasure hq0 hq1 μ hS,
    ← hybridMutualInfo_binaryGaussianJointPDF hq0 hq1 μ hS,
    ENNReal.toReal_ofReal (hybridMutualInfo_nonneg hp)]

end BinaryGaussianDataModel

/-! ### 2. Theorem 5: Mutual Information Bounds and Counterexample -/

section Theorem5MutualInfoBounds

variable {n : ℕ}

private lemma inner_inv_toEuclideanLin_nonneg {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  simpa only [RCLike.re_to_real, real_inner_comm] using
    (Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef).2 v

private lemma integrable_quad_gaussian (m c : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x - c, S⁻¹.toEuclideanLin (x - c)⟫)
      (multivariateGaussian m S) :=
  integrable_inner_toEuclideanLin_sub_of_memLp_two IsGaussian.memLp_two_id S⁻¹ c

private lemma integrable_quad0_gaussian (m : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, S⁻¹.toEuclideanLin x⟫)
      (multivariateGaussian m S) := by
  simpa only [sub_zero] using integrable_quad_gaussian m 0 S

private lemma integrable_lin_gaussian (m μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, S⁻¹.toEuclideanLin μ⟫)
      (multivariateGaussian m S) :=
  ((IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).integrable one_le_two).inner_const _

private lemma exp_convex_combination_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : ℝ) :
    Real.exp ((1 - q) * a + q * b) ≤ (1 - q) * Real.exp a + q * Real.exp b := by
  set c := (1 - q) * a + q * b
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - c)) (sub_nonneg.mpr hq1)
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - c)) hq0
  have hmul := mul_le_mul_of_nonneg_right
    (show 1 ≤ (1 - q) * Real.exp (a - c) + q * Real.exp (b - c) by
      dsimp only [c] at h1 h2; linarith)
    (Real.exp_pos c).le
  rw [one_mul, add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
    sub_add_cancel, sub_add_cancel] at hmul; exact hmul

/-- Quadratic-form convex combination identity for the two Gaussian exponents. -/
theorem binaryGaussian_quadratic_convex_combination (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    (1 - q) * (-2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) +
        q * (-2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) =
      -2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - 2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫ +
        (1 - 2 * q) * ⟪x, S⁻¹.toEuclideanLin μ⟫ := by
  have hcross : ⟪μ, S⁻¹.toEuclideanLin x⟫ = ⟪x, S⁻¹.toEuclideanLin μ⟫ :=
    (real_inner_comm _ _).trans
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian) x μ)
  rw [map_sub, map_add, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_add_left, inner_add_right, inner_add_right, hcross]; ring

/-- Pointwise Jensen lower bound on `log (binaryGaussianMixturePDF q μ S x)`. -/
theorem log_binaryGaussianMixturePDF_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) -
        2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - 2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫ +
        (1 - 2 * q) * ⟪x, S⁻¹.toEuclideanLin μ⟫ ≤
      Real.log (binaryGaussianMixturePDF q μ S x) := by
  have hdet := hS.det_pos
  set c := (Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹
  have hc : 0 < c := by positivity
  set a := -2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫
  set b := -2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫
  have hpdf : binaryGaussianMixturePDF q μ S x = c * ((1 - q) * Real.exp a + q * Real.exp b) := by
    rw [binaryGaussianMixturePDF_apply, multivariateGaussianPDFReal_eq_inv_sqrt μ hS x,
      multivariateGaussianPDFReal_eq_inv_sqrt (-μ) hS x, sub_neg_eq_add]
    dsimp only [c, a, b]; ring_nf
  have hjensen := exp_convex_combination_le hq0 hq1 a b
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  have hquad := binaryGaussian_quadratic_convex_combination q μ hS x
  rw [hpdf, Real.log_mul hc.ne' (lt_of_lt_of_le (Real.exp_pos _) hjensen).ne']
  dsimp only [a, b] at hlog ⊢; linarith

/-- Pointwise upper bound on `log (binaryGaussianMixturePDF q μ S x)`. -/
theorem log_binaryGaussianMixturePDF_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    Real.log (binaryGaussianMixturePDF q μ S x) ≤
      Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) -
        min (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
          (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) := by
  have hdet := hS.det_pos
  set c := (Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹
  have hc : 0 < c := by positivity
  set u := 2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫
  set v := 2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫
  have hpdf : binaryGaussianMixturePDF q μ S x =
      c * ((1 - q) * Real.exp (-u) + q * Real.exp (-v)) := by
    rw [binaryGaussianMixturePDF_apply, multivariateGaussianPDFReal_eq_inv_sqrt μ hS x,
      multivariateGaussianPDFReal_eq_inv_sqrt (-μ) hS x, sub_neg_eq_add]
    dsimp only [c, u, v]; ring_nf
  have hcomb : (1 - q) * Real.exp (-u) + q * Real.exp (-v) ≤ Real.exp (-min u v) := by
    linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (min_le_left u v)))
        (sub_nonneg.mpr hq1),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (min_le_right u v))) hq0]
  have hpos := binaryGaussianMixturePDF_pos hq0 hq1 μ hS x
  rw [hpdf] at hpos ⊢
  have hlog := Real.log_le_log hpos (mul_le_mul_of_nonneg_left hcomb hc.le)
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog; linarith

private lemma integrable_multivariateGaussianPDFReal_mul_log_mixture {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦
      multivariateGaussianPDFReal m S x * Real.log (binaryGaussianMixturePDF q μ S x)) volume := by
  set c₀ := Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹)
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    c₀ - 2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - 2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫ +
      (1 - 2 * q) * ⟪x, S⁻¹.toEuclideanLin μ⟫
  have hL_m : Integrable L (multivariateGaussian m S) :=
    (((integrable_const c₀).sub ((integrable_quad0_gaussian m S).const_mul 2⁻¹)).sub
      (integrable_const _)).add ((integrable_lin_gaussian m μ S).const_mul (1 - 2 * q))
  have hdom := (integrable_multivariateGaussianPDFReal_mul_iff m hS _).mpr
    (hL_m.norm.add (integrable_const |c₀|))
  refine hdom.mono' (((measurable_multivariateGaussianPDFReal m S).mul
      (measurable_binaryGaussianMixturePDF q μ S).log).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hp_nn := multivariateGaussianPDFReal_nonneg m S x
  have hlow := log_binaryGaussianMixturePDF_ge hq0 hq1 μ hS x
  have hlow' : L x ≤ Real.log (binaryGaussianMixturePDF q μ S x) := hlow
  have hmin_nn : 0 ≤ min (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
      (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) :=
    le_min (mul_nonneg (by positivity) (inner_inv_toEuclideanLin_nonneg hS (x - μ)))
      (mul_nonneg (by positivity) (inner_inv_toEuclideanLin_nonneg hS (x + μ)))
  have hhigh : Real.log (binaryGaussianMixturePDF q μ S x) ≤ c₀ := by
    linarith [log_binaryGaussianMixturePDF_le hq0 hq1 μ hS x]
  have habs : |Real.log (binaryGaussianMixturePDF q μ S x)| ≤ |L x| + |c₀| :=
    abs_le.mpr ⟨by linarith [hlow', neg_abs_le (L x), abs_nonneg c₀],
      by linarith [le_abs_self c₀, abs_nonneg (L x)]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
  exact mul_le_mul_of_nonneg_left habs hp_nn

/-- Integrability of `binaryGaussianMixturePDF q μ S * log (binaryGaussianMixturePDF q μ S)`. -/
theorem integrable_mul_log_binaryGaussianMixturePDF {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Integrable (fun x ↦
      binaryGaussianMixturePDF q μ S x * Real.log (binaryGaussianMixturePDF q μ S x)) volume := by
  refine (((integrable_multivariateGaussianPDFReal_mul_log_mixture hq0 hq1 μ μ hS).const_mul
    (1 - q)).add ((integrable_multivariateGaussianPDFReal_mul_log_mixture hq0 hq1 μ (-μ)
      hS).const_mul q)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [binaryGaussianMixturePDF_apply]; ring

/-- Linear expectation identity under `binaryGaussianMixturePDF`. -/
theorem integral_inner_inv_toEuclideanLin_const_binaryGaussianMixturePDF (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, binaryGaussianMixturePDF q μ S x * ((1 - 2 * q) * ⟪x, S⁻¹.toEuclideanLin μ⟫) =
      (1 - 2 * q) ^ 2 * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  rw [integral_binaryGaussianMixturePDF_mul q μ hS ((integrable_lin_gaussian μ μ S).const_mul _)
      ((integrable_lin_gaussian (-μ) μ S).const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_const_multivariateGaussian μ S (S⁻¹.toEuclideanLin μ),
    integral_inner_const_multivariateGaussian (-μ) S (S⁻¹.toEuclideanLin μ), inner_neg_left]; ring

/-- Quadratic expectation identity under `binaryGaussianMixturePDF`. -/
theorem integral_inner_inv_toEuclideanLin_binaryGaussianMixturePDF (q : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∫ x, binaryGaussianMixturePDF q μ S x * (-2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫) =
      -2⁻¹ * ((n : ℝ) + ⟪μ, S⁻¹.toEuclideanLin μ⟫) := by
  rw [integral_binaryGaussianMixturePDF_mul q μ hS ((integrable_quad0_gaussian μ S).const_mul _)
      ((integrable_quad0_gaussian (-μ) S).const_mul _), integral_const_mul, integral_const_mul,
    integral_inner_inv_toEuclideanLin_multivariateGaussian μ hS,
    integral_inner_inv_toEuclideanLin_multivariateGaussian (-μ) hS,
    map_neg, inner_neg_left, inner_neg_right, neg_neg]; ring

/-- Marginal differential entropy upper bound via Jensen's inequality. -/
theorem binaryGaussianMarginalDiffEntropy_le_add_four_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMarginalDiffEntropy q μ S ≤
      binaryGaussianCondDiffEntropy n S + 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  set c₀ := Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) - 2⁻¹ * ⟪μ, S⁻¹.toEuclideanLin μ⟫
  have hc_int := (integrable_binaryGaussianMixturePDF q μ hS).mul_const c₀
  have hquad_int := integrable_binaryGaussianMixturePDF_mul q μ hS
    ((integrable_quad0_gaussian μ S).const_mul (-2⁻¹))
    ((integrable_quad0_gaussian (-μ) S).const_mul (-2⁻¹))
  have hlin_int := integrable_binaryGaussianMixturePDF_mul q μ hS
    ((integrable_lin_gaussian μ μ S).const_mul (1 - 2 * q))
    ((integrable_lin_gaussian (-μ) μ S).const_mul (1 - 2 * q))
  have hint_ge : ∫ x, ((binaryGaussianMixturePDF q μ S x * c₀ +
      binaryGaussianMixturePDF q μ S x * (-2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫)) +
      binaryGaussianMixturePDF q μ S x * ((1 - 2 * q) * ⟪x, S⁻¹.toEuclideanLin μ⟫)) ≤
      ∫ x, binaryGaussianMixturePDF q μ S x * Real.log (binaryGaussianMixturePDF q μ S x) := by
    refine integral_mono ((hc_int.add hquad_int).add hlin_int)
      (integrable_mul_log_binaryGaussianMixturePDF hq0 hq1 μ hS) fun x ↦ ?_
    dsimp only [c₀]
    linarith [mul_le_mul_of_nonneg_left (log_binaryGaussianMixturePDF_ge hq0 hq1 μ hS x)
      (binaryGaussianMixturePDF_nonneg hq0 hq1 μ S x)]
  rw [integral_add (f := fun x ↦ binaryGaussianMixturePDF q μ S x * c₀ +
      binaryGaussianMixturePDF q μ S x * (-2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫))
      (hc_int.add hquad_int) hlin_int,
    integral_add (f := fun x ↦ binaryGaussianMixturePDF q μ S x * c₀) hc_int hquad_int,
    integral_mul_const, integral_binaryGaussianMixturePDF q μ hS, one_mul,
    integral_inner_inv_toEuclideanLin_binaryGaussianMixturePDF q μ hS,
    integral_inner_inv_toEuclideanLin_const_binaryGaussianMixturePDF q μ hS] at hint_ge
  rw [binaryGaussianMarginalDiffEntropy_def,
    binaryGaussianCondDiffEntropy_eq_neg_log_inv_sqrt_add hS]
  dsimp only [c₀] at hint_ge; linarith

/-- **Theorem 5 Mutual Information Upper Bound**: `I(X; Y) ≤ 4 q (1 - q) ⟪μ, S⁻¹ μ⟫`. -/
theorem binaryGaussianMutualInfo_le_four_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMutualInfo q μ S ≤ 4 * q * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  rw [binaryGaussianMutualInfo_def]
  linarith [binaryGaussianMarginalDiffEntropy_le_add_four_mul hq0 hq1 μ hS]

/-- Auxiliary integral `I_-` in the binary Gaussian model. -/
def binaryGaussianIMinus (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ x, binaryGaussianMixturePDF q μ S x * (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)

/-- Definitional unfolding of `binaryGaussianIMinus`. -/
theorem binaryGaussianIMinus_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : binaryGaussianIMinus q μ S =
      ∫ x, binaryGaussianMixturePDF q μ S x * (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) := by rfl

/-- Auxiliary integral `I_+` in the binary Gaussian model. -/
def binaryGaussianIPlus (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∫ x, binaryGaussianMixturePDF q μ S x * (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫)

/-- Definitional unfolding of `binaryGaussianIPlus`. -/
theorem binaryGaussianIPlus_def (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) : binaryGaussianIPlus q μ S =
      ∫ x, binaryGaussianMixturePDF q μ S x * (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫) := by rfl

/-- Closed form for `I_-`. -/
theorem binaryGaussianIMinus_eq (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianIMinus q μ S = (n : ℝ) / 2 + 2 * q * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  have hneg : ∫ x, ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ ∂(multivariateGaussian (-μ) S) =
      (n : ℝ) + 4 * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    simpa only [← sub_eq_add_neg, map_neg, inner_neg_left, inner_neg_right, neg_neg] using
      integral_inner_add_inv_toEuclideanLin_multivariateGaussian (-μ) hS
  rw [binaryGaussianIMinus_def, integral_binaryGaussianMixturePDF_mul q μ hS
      ((integrable_quad_gaussian μ μ S).const_mul 2⁻¹)
      ((integrable_quad_gaussian (-μ) μ S).const_mul 2⁻¹),
    integral_const_mul, integral_const_mul,
    integral_inner_sub_inv_toEuclideanLin_multivariateGaussian μ hS, hneg]; ring

/-- Closed form for `I_+`. -/
theorem binaryGaussianIPlus_eq (q : ℝ) (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianIPlus q μ S = (n : ℝ) / 2 + 2 * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  have hint (m : EuclideanSpace ℝ (Fin n)) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫)
        (multivariateGaussian m S) := by
    simpa only [sub_neg_eq_add] using (integrable_quad_gaussian m (-μ) S).const_mul 2⁻¹
  have hneg :
      ∫ x, ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫ ∂(multivariateGaussian (-μ) S) = (n : ℝ) := by
    simpa only [sub_neg_eq_add] using
      integral_inner_sub_inv_toEuclideanLin_multivariateGaussian (-μ) hS
  rw [binaryGaussianIPlus_def, integral_binaryGaussianMixturePDF_mul q μ hS (hint μ) (hint (-μ)),
    integral_const_mul, integral_const_mul,
    integral_inner_add_inv_toEuclideanLin_multivariateGaussian μ hS, hneg]; ring

private lemma binaryGaussianMarginalDiffEntropy_le_cross_gaussian {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ m : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMarginalDiffEntropy q μ S ≤
      -Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) +
        ∫ x, binaryGaussianMixturePDF q μ S x * (2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) := by
  have hlog_m : Integrable (fun x ↦
      binaryGaussianMixturePDF q μ S x * Real.log (multivariateGaussianPDFReal m S x)) volume := by
    simp_rw [log_multivariateGaussianPDFReal m hS]
    exact integrable_binaryGaussianMixturePDF_mul q μ hS
      ((integrable_const _).sub ((integrable_quad_gaussian μ m S).const_mul 2⁻¹))
      ((integrable_const _).sub ((integrable_quad_gaussian (-μ) m S).const_mul 2⁻¹))
  have hquad_int := integrable_binaryGaussianMixturePDF_mul q μ hS
    ((integrable_quad_gaussian μ m S).const_mul 2⁻¹)
    ((integrable_quad_gaussian (-μ) m S).const_mul 2⁻¹)
  have hle : ∫ x, (binaryGaussianMixturePDF q μ S x - multivariateGaussianPDFReal m S x) ≤
      ∫ x, (binaryGaussianMixturePDF q μ S x * Real.log (binaryGaussianMixturePDF q μ S x) -
        binaryGaussianMixturePDF q μ S x * Real.log (multivariateGaussianPDFReal m S x)) :=
    integral_mono
      ((integrable_binaryGaussianMixturePDF q μ hS).sub
        (integrable_multivariateGaussianPDFReal m hS))
      ((integrable_mul_log_binaryGaussianMixturePDF hq0 hq1 μ hS).sub hlog_m)
      fun x ↦ Real.sub_le_mul_log_sub_mul_log (binaryGaussianMixturePDF_nonneg hq0 hq1 μ S x)
        (multivariateGaussianPDFReal_nonneg m S x)
        fun h0 ↦ absurd h0 (multivariateGaussianPDFReal_pos hS.det_pos m x).ne'
  rw [integral_sub (integrable_binaryGaussianMixturePDF q μ hS)
      (integrable_multivariateGaussianPDFReal m hS),
    integral_binaryGaussianMixturePDF q μ hS, integral_multivariateGaussianPDFReal m hS, sub_self,
    integral_sub (integrable_mul_log_binaryGaussianMixturePDF hq0 hq1 μ hS) hlog_m] at hle
  have hsplit : ∫ x, binaryGaussianMixturePDF q μ S x *
      Real.log (multivariateGaussianPDFReal m S x) =
      Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) -
        ∫ x, binaryGaussianMixturePDF q μ S x * (2⁻¹ * ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫) := by
    rw [← one_mul (Real.log _), ← integral_binaryGaussianMixturePDF q μ hS, ← integral_mul_const,
      ← integral_sub ((integrable_binaryGaussianMixturePDF q μ hS).mul_const _) hquad_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [log_multivariateGaussianPDFReal m hS x]; ring
  rw [binaryGaussianMarginalDiffEntropy_def]; linarith

/-- Cross-entropy upper bound on `h(X)` via `min(I_-, I_+)`. -/
theorem binaryGaussianMarginalDiffEntropy_le_add_min_IMinus_IPlus {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMarginalDiffEntropy q μ S ≤
      -Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) +
        min (binaryGaussianIMinus q μ S) (binaryGaussianIPlus q μ S) := by
  rw [add_min]; refine le_min ?_ ?_
  · rw [binaryGaussianIMinus_def]
    exact binaryGaussianMarginalDiffEntropy_le_cross_gaussian hq0 hq1 μ μ hS
  · rw [binaryGaussianIPlus_def]
    simpa only [sub_neg_eq_add] using
      binaryGaussianMarginalDiffEntropy_le_cross_gaussian hq0 hq1 μ (-μ) hS

/-- **Sharper mutual information upper bound via `min(I_-, I_+)`**:
`I(X; Y) ≤ 2 min(q, 1 - q) ⟪μ, S⁻¹ μ⟫`. -/
theorem binaryGaussianMutualInfo_le_two_mul_min {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMutualInfo q μ S ≤ 2 * min q (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  have hquad_nn := inner_inv_toEuclideanLin_nonneg hS μ
  have hle := binaryGaussianMarginalDiffEntropy_le_add_min_IMinus_IPlus hq0 hq1 μ hS
  rw [binaryGaussianIMinus_eq q μ hS, binaryGaussianIPlus_eq q μ hS] at hle
  have hmin : min ((n : ℝ) / 2 + 2 * q * ⟪μ, S⁻¹.toEuclideanLin μ⟫)
      ((n : ℝ) / 2 + 2 * (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫) =
      (n : ℝ) / 2 + 2 * min q (1 - q) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
    rcases le_total q (1 - q) with hq | hq
    · rw [min_eq_left hq, min_eq_left (by nlinarith)]
    · rw [min_eq_right hq, min_eq_right (by nlinarith)]
  rw [binaryGaussianMutualInfo_def, binaryGaussianCondDiffEntropy_eq_neg_log_inv_sqrt_add hS]
  linarith

/-- Valid integral lower bound on `h(X)` via the pointwise upper bound on `log p_X`. -/
theorem binaryGaussianMarginalDiffEntropy_ge_integral_min {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    -Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹) +
        (∫ x, binaryGaussianMixturePDF q μ S x *
          min (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
            (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫)) ≤
      binaryGaussianMarginalDiffEntropy q μ S := by
  set c₀ := Real.log ((Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹)
  have hmin_m (m : EuclideanSpace ℝ (Fin n)) :=
    Integrable.inf ((integrable_quad_gaussian m μ S).const_mul 2⁻¹)
      (by simpa only [sub_neg_eq_add] using (integrable_quad_gaussian m (-μ) S).const_mul 2⁻¹)
  have hmin_int : Integrable (fun x ↦ binaryGaussianMixturePDF q μ S x *
      min (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
        (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫)) volume :=
    integrable_binaryGaussianMixturePDF_mul q μ hS (hmin_m μ) (hmin_m (-μ))
  have hle : ∫ x, binaryGaussianMixturePDF q μ S x * Real.log (binaryGaussianMixturePDF q μ S x) ≤
      ∫ x, (binaryGaussianMixturePDF q μ S x * c₀ -
        binaryGaussianMixturePDF q μ S x *
          min (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
            (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫)) := by
    refine integral_mono (integrable_mul_log_binaryGaussianMixturePDF hq0 hq1 μ hS)
      (((integrable_binaryGaussianMixturePDF q μ hS).mul_const c₀).sub hmin_int) fun x ↦ ?_
    dsimp only [c₀]
    linarith [mul_le_mul_of_nonneg_left (log_binaryGaussianMixturePDF_le hq0 hq1 μ hS x)
      (binaryGaussianMixturePDF_nonneg hq0 hq1 μ S x)]
  rw [integral_sub ((integrable_binaryGaussianMixturePDF q μ hS).mul_const c₀) hmin_int,
    integral_mul_const, integral_binaryGaussianMixturePDF q μ hS, one_mul] at hle
  rw [binaryGaussianMarginalDiffEntropy_def]; dsimp only [c₀] at hle; linarith

/-- Valid integral lower bound on `I(X; Y)` derived from the pointwise upper bound on `log p_X`. -/
theorem binaryGaussianMutualInfo_ge_integral_min_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (∫ x, binaryGaussianMixturePDF q μ S x *
        min (2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
          (2⁻¹ * ⟪x + μ, S⁻¹.toEuclideanLin (x + μ)⟫)) - (n : ℝ) / 2 ≤
      binaryGaussianMutualInfo q μ S := by
  rw [binaryGaussianMutualInfo_def, binaryGaussianCondDiffEntropy_eq_neg_log_inv_sqrt_add hS]
  linarith [binaryGaussianMarginalDiffEntropy_ge_integral_min hq0 hq1 μ hS]

/-- Exact Kullback–Leibler divergence representation of `binaryGaussianMutualInfo`. -/
theorem binaryGaussianMutualInfo_eq_weighted_kl {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMutualInfo q μ S =
      (1 - q) * (∫ x, multivariateGaussianPDFReal μ S x *
          Real.log (multivariateGaussianPDFReal μ S x / binaryGaussianMixturePDF q μ S x)) +
        q * (∫ x, multivariateGaussianPDFReal (-μ) S x *
          Real.log (multivariateGaussianPDFReal (-μ) S x / binaryGaussianMixturePDF q μ S x)) := by
  have hlog_mix_int m := integrable_multivariateGaussianPDFReal_mul_log_mixture hq0 hq1 μ m hS
  have hkl_eq (m : EuclideanSpace ℝ (Fin n)) :
      ∫ x, multivariateGaussianPDFReal m S x *
          Real.log (multivariateGaussianPDFReal m S x / binaryGaussianMixturePDF q μ S x) =
        (∫ x, multivariateGaussianPDFReal m S x * Real.log (multivariateGaussianPDFReal m S x)) -
        (∫ x, multivariateGaussianPDFReal m S x * Real.log (binaryGaussianMixturePDF q μ S x)) := by
    rw [← integral_sub (integrable_mul_log_multivariateGaussianPDFReal m hS) (hlog_mix_int m)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.log_div (multivariateGaussianPDFReal_pos hS.det_pos m x).ne'
      (binaryGaussianMixturePDF_pos hq0 hq1 μ hS x).ne']; ring
  have hmix_split : ∫ x, binaryGaussianMixturePDF q μ S x *
      Real.log (binaryGaussianMixturePDF q μ S x) =
      (1 - q) * (∫ x, multivariateGaussianPDFReal μ S x *
        Real.log (binaryGaussianMixturePDF q μ S x)) +
      q * (∫ x, multivariateGaussianPDFReal (-μ) S x *
        Real.log (binaryGaussianMixturePDF q μ S x)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hlog_mix_int μ).const_mul (1 - q)) ((hlog_mix_int (-μ)).const_mul q)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [binaryGaussianMixturePDF_apply]; ring
  rw [binaryGaussianMutualInfo_def, binaryGaussianMarginalDiffEntropy_def,
    ← binaryGaussianCondDiffEntropy_weighted_sum q μ hS,
    hkl_eq μ, hkl_eq (-μ), hmix_split]; ring

/-- Nonnegativity of mutual information in the binary Gaussian classification model. -/
theorem binaryGaussianMutualInfo_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    0 ≤ binaryGaussianMutualInfo q μ S := by
  rw [← hybridMutualInfo_binaryGaussianJointPDF hq0 hq1 μ hS]
  exact hybridMutualInfo_nonneg (isHybridJointPDF_binaryGaussianJointPDF hq0 hq1 μ hS)

/-- **Theorem 1 identity `I(X; Y) = H(Y) - H(Y | X)` for the binary Gaussian model**. -/
theorem binaryGaussianMutualInfo_eq_binEntropy_sub_condLabelEntropy {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMutualInfo q μ S = Real.binEntropy q - binaryGaussianCondLabelEntropy q μ S := by
  have hp := isHybridJointPDF_binaryGaussianJointPDF hq0 hq1 μ hS
  rw [← hybridMutualInfo_binaryGaussianJointPDF hq0 hq1 μ hS,
    hybridMutualInfo_eq_discreteEntropy_sub_hybridCondEntropy hp.nonneg hp.integrable,
    discreteEntropy_hybridMarginalY_binaryGaussianJointPDF q μ hS,
    hybridCondEntropy_def, binaryGaussianCondLabelEntropy_def]
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [hybridMarginalX_binaryGaussianJointPDF, instCondEntropy_eq_discreteEntropy,
    discreteEntropy_eq_sum_negMulLog, Fintype.sum_bool,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
  have hpX := (binaryGaussianMixturePDF_pos hq0 hq1 μ hS x).ne'
  have hf : hybridCondY (binaryGaussianJointPDF q μ S) false x =
      (1 - q) * multivariateGaussianPDFReal μ S x / binaryGaussianMixturePDF q μ S x := by
    rw [hybridCondY_def, hybridMarginalX_binaryGaussianJointPDF, binaryGaussianJointPDF_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
  have ht : hybridCondY (binaryGaussianJointPDF q μ S) true x =
      1 - (1 - q) * multivariateGaussianPDFReal μ S x / binaryGaussianMixturePDF q μ S x := by
    rw [hybridCondY_def, hybridMarginalX_binaryGaussianJointPDF, sub_div' hpX,
      binaryGaussianJointPDF_apply, binaryGaussianMixturePDF_apply]; simp
  rw [hf, ht]

/-- Binary-entropy upper bound on `binaryGaussianMutualInfo`. -/
theorem binaryGaussianMutualInfo_le_binEntropy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    binaryGaussianMutualInfo q μ S ≤ Real.binEntropy q := by
  have hcond_nn : 0 ≤ binaryGaussianCondLabelEntropy q μ S := by
    rw [binaryGaussianCondLabelEntropy_def]
    refine integral_nonneg fun x ↦ mul_nonneg (binaryGaussianMixturePDF_nonneg hq0 hq1 μ S x) ?_
    have hpX := binaryGaussianMixturePDF_pos hq0 hq1 μ hS x
    refine Real.binEntropy_nonneg
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (multivariateGaussianPDFReal_nonneg μ S x))
        hpX.le) ?_
    rw [div_le_one hpX, binaryGaussianMixturePDF_apply]
    linarith [mul_nonneg hq0 (multivariateGaussianPDFReal_nonneg (-μ) S x)]
  rw [binaryGaussianMutualInfo_eq_binEntropy_sub_condLabelEntropy hq0 hq1 μ hS]; linarith

/-- **Counterexample to the Theorem 5 lower bound `2 min(q, 1 - q) μᵀ Σ⁻¹ μ ≤ I(X; Y)` on the
paper's 1D benchmark** (`n = 1`, `q = 1/2`, `μ = 1`, `S = 1`). -/
theorem binaryGaussianMutualInfo_fin_one_lt_two_mul_min :
    let μ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    S.PosDef ∧ binaryGaussianMutualInfo (2⁻¹ : ℝ) μ S ≤ Real.log 2 ∧
      binaryGaussianMutualInfo (2⁻¹ : ℝ) μ S <
        2 * min (2⁻¹ : ℝ) (1 - 2⁻¹) * ⟪μ, S⁻¹.toEuclideanLin μ⟫ := by
  dsimp only
  let μ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hle : binaryGaussianMutualInfo (2⁻¹ : ℝ) μ 1 ≤ Real.log 2 := by
    simpa only [Real.binEntropy_two_inv] using
      binaryGaussianMutualInfo_le_binEntropy (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) ≤ 1) μ hS
  refine ⟨hS, hle, ?_⟩
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin μ = μ := by ext i; simp
  have hμ : ⟪μ, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin μ⟫ = 1 := by
    rw [inv_one, h1]; simp [μ]
  have hmin : 2 * min (2⁻¹ : ℝ) (1 - 2⁻¹) *
      ⟪μ, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin μ⟫ = 1 := by rw [hμ]; norm_num
  have hlog2 := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 2) (by norm_num)
  linarith

end Theorem5MutualInfoBounds

end Papers.arxiv_2209_10058

end
