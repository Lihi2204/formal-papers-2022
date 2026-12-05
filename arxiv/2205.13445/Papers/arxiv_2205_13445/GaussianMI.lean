module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hwa Kim, Yunji Kim, Jiyoung Lee, Kang
   Min Yoo, Sang-Woo Lee, "Mutual Information Divergence: A Unified Metric for Multimodal
   Generative Models", arXiv:2205.13445 (v1), https://arxiv.org/abs/2205.13445. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Continuous Mutual Information and Point-wise Mutual Information

This module formalizes Sections 3.1–3.2, the diagonal covariance regularization of Section 4.2,
and Appendix A.1 of Kim, Kim, Lee, Yoo, and Lee (*Mutual Information Divergence: A Unified Metric
for Multimodal Generative Models*, `arXiv:2205.13445v1`).

## Main declarations

* `Papers.arxiv_2205_13445.regCovMatrix`, `Papers.arxiv_2205_13445.posDef_regCovMatrix`:
  diagonal covariance regularization `S + ε • 1` preserving positive definiteness for `ε > 0`.
* `Papers.arxiv_2205_13445.gaussianMutualInfo`,
  `Papers.arxiv_2205_13445.gaussianMutualInfo_nonneg`: closed-form Gaussian continuous mutual
  information `2⁻¹ * Real.log ((Sx.det * Sy.det) / Sz.det)` and its nonnegativity via Fischer's
  determinant inequality.
* `Papers.arxiv_2205_13445.gaussianPMI`: Gaussian point-wise mutual information (PMI) decomposed
  into continuous mutual information and squared Mahalanobis distances.
* `Papers.arxiv_2205_13445.gaussianPDFReal_eq_paper_formula`,
  `Papers.arxiv_2205_13445.log_ratio_gaussianPDFReal_eq_gaussianPMI`: equivalence between
  `TauCeti.Probability.multivariateGaussianPDFReal` and the paper's normalization formula, and
  derivation of `gaussianPMI` from the log-density ratio `log (p(x, y) / (p(x) * p(y)))`.
* `Papers.arxiv_2205_13445.integral_mahalanobisSq_multivariateGaussian`,
  `Papers.arxiv_2205_13445.sample_mahalanobisSq_centered_eq_card`: expectation of the squared
  Mahalanobis distance under `multivariateGaussian μ S` and for centered sample matrices.
* `Papers.arxiv_2205_13445.integral_gaussianPMI_self`,
  `Papers.arxiv_2205_13445.toReal_mutualInfo_multivariateGaussian`: vanishing of the expected
  Mahalanobis correction under the joint Gaussian law and exact equality with
  `InformationTheory.mutualInfo`.

## Source correspondence

* Section 3.1 (`3_method.tex:1-25`, Equations 1–3): `gaussianMutualInfo`,
  `gaussianPDFReal_eq_paper_formula`, `toReal_mutualInfo_multivariateGaussian`.
* Section 3.2 (`3_method.tex:28-41`, Equation 4): `gaussianPMI`,
  `log_ratio_gaussianPDFReal_eq_gaussianPMI`, `integral_gaussianPMI_self`.
* Section 4.2 (`4_experiment.tex:103`): `regCovMatrix`, `posDef_regCovMatrix`.
* Appendix A.1 (`appendix.tex:3-52`, Equations 9–15):
  `log_ratio_gaussianPDFReal_eq_gaussianPMI`, `integral_mahalanobisSq_multivariateGaussian`,
  `sample_mahalanobisSq_centered_eq_card`, `integral_gaussianPMI_self`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2205_13445

section Regularization

variable {ι : Type*} [DecidableEq ι]

/-- Diagonally regularized covariance matrix `S + ε • 1` used for numerical invertibility
(`4_experiment.tex`, Section 4.2). -/
def regCovMatrix (S : Matrix ι ι ℝ) (ε : ℝ) : Matrix ι ι ℝ :=
  S + ε • 1

theorem regCovMatrix_def (S : Matrix ι ι ℝ) (ε : ℝ) :
    regCovMatrix S ε = S + ε • 1 := by
  unfold regCovMatrix
  rfl

/-- Adding a strictly positive multiple of the identity matrix to any positive-semidefinite
covariance matrix yields a positive-definite matrix. -/
theorem posDef_regCovMatrix [Finite ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    (regCovMatrix S ε).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [regCovMatrix_def, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hS.isHermitian.add (by ext i j; simp [Matrix.one_apply, eq_comm]), fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have h1 : 0 ≤ star x ⬝ᵥ (S *ᵥ x) := hS.dotProduct_mulVec_nonneg x
  have h2 : 0 < star x ⬝ᵥ x := Matrix.dotProduct_star_self_pos_iff.mpr hx
  have h3 : 0 < ε * (star x ⬝ᵥ x) := mul_pos hε h2
  linarith

end Regularization

section Definitions

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Closed-form continuous mutual information of jointly Gaussian vectors with marginal
covariances `Sx`, `Sy` and joint covariance `Sz` (`3_method.tex`, Equation 3). -/
def gaussianMutualInfo (Sx : Matrix ι ι ℝ) (Sy : Matrix κ κ ℝ)
    (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((Sx.det * Sy.det) / Sz.det)

theorem gaussianMutualInfo_def (Sx : Matrix ι ι ℝ) (Sy : Matrix κ κ ℝ)
    (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    gaussianMutualInfo Sx Sy Sz = (1 / 2 : ℝ) * Real.log ((Sx.det * Sy.det) / Sz.det) := by
  unfold gaussianMutualInfo
  rfl

/-- By Fischer's determinant inequality (`Sz.det ≤ Sz.toBlocks₁₁.det * Sz.toBlocks₂₂.det`),
the Gaussian mutual information of a nondegenerate joint covariance `Sz` is nonnegative. -/
theorem gaussianMutualInfo_nonneg {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hSz : Sz.PosDef) :
    0 ≤ gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz := by
  have hblocks : Matrix.fromBlocks Sz.toBlocks₁₁ Sz.toBlocks₁₂
      Sz.toBlocks₁₂ᴴ Sz.toBlocks₂₂ = Sz := by
    have h21 : Sz.toBlocks₁₂ᴴ = Sz.toBlocks₂₁ := by
      ext i j
      simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁] using
        congr_fun (congr_fun hSz.isHermitian (Sum.inr i)) (Sum.inl j)
    rw [h21, Matrix.fromBlocks_toBlocks]
  have hpsd : (Matrix.fromBlocks Sz.toBlocks₁₁ Sz.toBlocks₁₂
      Sz.toBlocks₁₂ᴴ Sz.toBlocks₂₂).PosSemidef := by
    rw [hblocks]
    exact hSz.posSemidef
  have hdet_le : Sz.det ≤ Sz.toBlocks₁₁.det * Sz.toBlocks₂₂.det := by
    have h := hpsd.det_fromBlocks_le
    rwa [hblocks] at h
  have hdet_pos : 0 < Sz.det := hSz.det_pos
  have hone_le : 1 ≤ (Sz.toBlocks₁₁.det * Sz.toBlocks₂₂.det) / Sz.det :=
    (one_le_div hdet_pos).mpr hdet_le
  rw [gaussianMutualInfo_def]
  exact mul_nonneg (by norm_num) (Real.log_nonneg hone_le)

/-- Gaussian point-wise mutual information (PMI) of a pair `(x, y)` encoded as
`z ∈ EuclideanSpace ℝ (ι ⊕ κ)` (`3_method.tex`, Equation 4; `appendix.tex`, Appendix A.1,
Equation 15). -/
def gaussianPMI (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ κ)) : ℝ :=
  gaussianMutualInfo Sx Sy Sz +
    (1 / 2 : ℝ) * (mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1 +
      mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2 -
      mahalanobisSq μz Sz z)

theorem gaussianPMI_def (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    gaussianPMI μx Sx μy Sy μz Sz z =
      gaussianMutualInfo Sx Sy Sz +
        (1 / 2 : ℝ) * (mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1 +
          mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2 -
          mahalanobisSq μz Sz z) := by
  unfold gaussianPMI
  rfl

end Definitions

section BlockMatrixHelpers

private lemma posDef_toBlocks₁₁ {ι κ : Type*} {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hSz : Sz.PosDef) : Sz.toBlocks₁₁.PosDef := by
  rw [Matrix.toBlocks₁₁_eq_submatrix]
  exact hSz.submatrix Sum.inl_injective

private lemma posDef_toBlocks₂₂ {ι κ : Type*} {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hSz : Sz.PosDef) : Sz.toBlocks₂₂.PosDef := by
  rw [Matrix.toBlocks₂₂_eq_submatrix]
  exact hSz.submatrix Sum.inr_injective

private lemma posDef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) {Sy : Matrix κ κ ℝ} (hSy : Sy.PosDef) :
    (Matrix.fromBlocks Sx 0 0 Sy).PosDef := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        star_trivial]
    · exact congr_fun (congr_fun hSx.isHermitian i) j
    · rfl
    · rfl
    · exact congr_fun (congr_fun hSy.isHermitian i) j
  · intro x hx
    have hmul : (Matrix.fromBlocks Sx 0 0 Sy) *ᵥ x =
        Sum.elim (Sx *ᵥ (x ∘ Sum.inl)) (Sy *ᵥ (x ∘ Sum.inr)) := by
      ext i
      rcases i with i | i <;> simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks]
    have hdot : star x ⬝ᵥ ((Matrix.fromBlocks Sx 0 0 Sy) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (Sx *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (Sy *ᵥ (x ∘ Sum.inr)) := by
      rw [hmul]
      simp [dotProduct]
    rw [hdot]
    by_cases h1 : x ∘ Sum.inl = 0
    · have h2 : x ∘ Sum.inr ≠ 0 := by
        intro h2
        apply hx
        ext i
        rcases i with i | i
        · exact congr_fun h1 i
        · exact congr_fun h2 i
      have hp1 : 0 ≤ star (x ∘ Sum.inl) ⬝ᵥ (Sx *ᵥ (x ∘ Sum.inl)) :=
        hSx.posSemidef.dotProduct_mulVec_nonneg _
      have hp2 : 0 < star (x ∘ Sum.inr) ⬝ᵥ (Sy *ᵥ (x ∘ Sum.inr)) :=
        hSy.dotProduct_mulVec_pos h2
      linarith
    · have hp1 : 0 < star (x ∘ Sum.inl) ⬝ᵥ (Sx *ᵥ (x ∘ Sum.inl)) :=
        hSx.dotProduct_mulVec_pos h1
      have hp2 : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ (Sy *ᵥ (x ∘ Sum.inr)) :=
        hSy.posSemidef.dotProduct_mulVec_nonneg _
      linarith

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {Sx : Matrix ι ι ℝ} (hSx : Sx.PosSemidef) {Sy : Matrix κ κ ℝ} (hSy : Sy.PosSemidef) :
    (Matrix.fromBlocks Sx 0 0 Sy).PosSemidef := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        star_trivial]
    · exact congr_fun (congr_fun hSx.isHermitian i) j
    · rfl
    · rfl
    · exact congr_fun (congr_fun hSy.isHermitian i) j
  · intro x
    have hmul : (Matrix.fromBlocks Sx 0 0 Sy) *ᵥ x =
        Sum.elim (Sx *ᵥ (x ∘ Sum.inl)) (Sy *ᵥ (x ∘ Sum.inr)) := by
      ext i
      rcases i with i | i <;> simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks]
    have hdot : star x ⬝ᵥ ((Matrix.fromBlocks Sx 0 0 Sy) *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (Sx *ᵥ (x ∘ Sum.inl)) +
          star (x ∘ Sum.inr) ⬝ᵥ (Sy *ᵥ (x ∘ Sum.inr)) := by
      rw [hmul]
      simp [dotProduct]
    rw [hdot]
    exact add_nonneg (hSx.dotProduct_mulVec_nonneg _) (hSy.dotProduct_mulVec_nonneg _)

private lemma klDiv_map_continuousLinearEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  have := Measure.isFiniteMeasure_map μ (e : E → F)
  have := Measure.isFiniteMeasure_map ν (e : E → F)
  apply le_antisymm
  · exact klDiv_map_le μ ν e.continuous.measurable
  · have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.continuous.measurable
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at h
    have hid : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [hid, Measure.map_id, Measure.map_id] at h
    exact h

end BlockMatrixHelpers

section DensityAndMoments

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Explicit agreement between `TauCeti.Probability.multivariateGaussianPDFReal` and the paper's
multivariate normal density formula `((2 * π) ^ D * det S)⁻¹.sqrt * exp (- D_M^2(x) / 2)`
(`3_method.tex`, Equation 2; `appendix.tex`, Appendix A.1, Equation 11). -/
theorem gaussianPDFReal_eq_paper_formula (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ}
    (hdet : 0 < S.det) (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal μ S x =
      ((2 * Real.pi) ^ Fintype.card ι * S.det).sqrt⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * mahalanobisSq μ S x) := by
  rw [multivariateGaussianPDFReal_def, mahalanobisSq_def]
  dsimp only
  have hpi : 0 < (2 * Real.pi) ^ Fintype.card ι := pow_pos (by positivity) _
  have h1 : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) =
      ((2 * Real.pi) ^ Fintype.card ι).sqrt⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  have h2 : S.det ^ (-(1 : ℝ) / 2) = S.det.sqrt⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]
    congr 1
    ring
  rw [h1, h2, Real.sqrt_mul hpi.le, mul_inv]
  congr 2
  ring

/-- Derivation of `gaussianPMI` as the log-ratio of the joint multivariate Gaussian density to
the product of the marginal Gaussian densities (`appendix.tex`, Appendix A.1, Equation 12 &
Equation 15). -/
theorem log_ratio_gaussianPDFReal_eq_gaussianPMI
    (μx : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ} (hdetX : 0 < Sx.det)
    (μy : EuclideanSpace ℝ κ) {Sy : Matrix κ κ ℝ} (hdetY : 0 < Sy.det)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hdetZ : 0 < Sz.det)
    (z : EuclideanSpace ℝ (ι ⊕ κ)) :
    Real.log (multivariateGaussianPDFReal μz Sz z /
      (multivariateGaussianPDFReal μx Sx (EuclideanSpace.sumEquivProd z).1 *
        multivariateGaussianPDFReal μy Sy (EuclideanSpace.sumEquivProd z).2)) =
      gaussianPMI μx Sx μy Sy μz Sz z := by
  have hpX : 0 < multivariateGaussianPDFReal μx Sx (EuclideanSpace.sumEquivProd z).1 :=
    multivariateGaussianPDFReal_pos hdetX μx _
  have hpY : 0 < multivariateGaussianPDFReal μy Sy (EuclideanSpace.sumEquivProd z).2 :=
    multivariateGaussianPDFReal_pos hdetY μy _
  have hpZ : 0 < multivariateGaussianPDFReal μz Sz z :=
    multivariateGaussianPDFReal_pos hdetZ μz z
  have hpiX : 0 < (2 * Real.pi) ^ Fintype.card ι := pow_pos (by positivity) _
  have hpiY : 0 < (2 * Real.pi) ^ Fintype.card κ := pow_pos (by positivity) _
  have hpiZ : 0 < (2 * Real.pi) ^ Fintype.card (ι ⊕ κ) := pow_pos (by positivity) _
  rw [Real.log_div hpZ.ne' (mul_pos hpX hpY).ne', Real.log_mul hpX.ne' hpY.ne',
    gaussianPDFReal_eq_paper_formula μz hdetZ,
    gaussianPDFReal_eq_paper_formula μx hdetX,
    gaussianPDFReal_eq_paper_formula μy hdetY,
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (mul_pos hpiZ hdetZ)).ne')
      (Real.exp_pos _).ne',
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (mul_pos hpiX hdetX)).ne')
      (Real.exp_pos _).ne',
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (mul_pos hpiY hdetY)).ne')
      (Real.exp_pos _).ne',
    Real.log_inv, Real.log_inv, Real.log_inv,
    Real.log_sqrt (mul_pos hpiZ hdetZ).le,
    Real.log_sqrt (mul_pos hpiX hdetX).le,
    Real.log_sqrt (mul_pos hpiY hdetY).le,
    Real.log_mul hpiZ.ne' hdetZ.ne',
    Real.log_mul hpiX.ne' hdetX.ne',
    Real.log_mul hpiY.ne' hdetY.ne',
    Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_exp, Real.log_exp, Real.log_exp,
    gaussianPMI_def, gaussianMutualInfo_def,
    Real.log_div (mul_pos hdetX hdetY).ne' hdetZ.ne', Real.log_mul hdetX.ne' hdetY.ne']
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

/-- The expectation of the squared Mahalanobis distance `mahalanobisSq μ S x` under the
multivariate normal law `multivariateGaussian μ S` (`S.PosDef`) equals the dimension
`Fintype.card ι` (`appendix.tex`, Appendix A.1, Equation 13). -/
theorem integral_mahalanobisSq_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x, mahalanobisSq μ S x ∂(multivariateGaussian μ S) = (Fintype.card ι : ℝ) := by
  have hinv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  simp only [mahalanobisSq_def]
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
    hS.inv.isHermitian μ, integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian μ hS.posSemidef, hinv, Matrix.trace_one,
    sub_self, map_zero, inner_zero_right, add_zero]

/-- Empirical trace derivation of `appendix.tex`, Appendix A.1, Equation 13: for `N > 0` centered
samples `X : Matrix ι (Fin N) ℝ` whose sample covariance `S = Matrix.sampleCovariance X` is
invertible, `(N : ℝ)⁻¹ * (Xᵀ * S⁻¹ * X).trace = Fintype.card ι`. -/
theorem sample_mahalanobisSq_centered_eq_card {N : ℕ} (_hN : 0 < N) (X : Matrix ι (Fin N) ℝ)
    (hdet : (Matrix.sampleCovariance X).det ≠ 0) :
    (N : ℝ)⁻¹ * (Xᵀ * (Matrix.sampleCovariance X)⁻¹ * X).trace = (Fintype.card ι : ℝ) := by
  have hcov : Matrix.sampleCovariance X = (N : ℝ)⁻¹ • (X * Xᵀ) := by
    rw [Matrix.sampleCovariance_def, Fintype.card_fin, one_div]
    rfl
  have hcyc : (Xᵀ * (Matrix.sampleCovariance X)⁻¹ * X).trace =
      ((Matrix.sampleCovariance X)⁻¹ * (X * Xᵀ)).trace := by
    calc
      (Xᵀ * (Matrix.sampleCovariance X)⁻¹ * X).trace
          = (X * (Xᵀ * (Matrix.sampleCovariance X)⁻¹)).trace := Matrix.trace_mul_comm _ _
      _ = ((X * Xᵀ) * (Matrix.sampleCovariance X)⁻¹).trace := by rw [Matrix.mul_assoc]
      _ = ((Matrix.sampleCovariance X)⁻¹ * (X * Xᵀ)).trace := Matrix.trace_mul_comm _ _
  have hinv : (Matrix.sampleCovariance X)⁻¹ * Matrix.sampleCovariance X = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  rw [hcyc, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, ← hcov, hinv,
    Matrix.trace_one]

private def fstCLM :
    EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    EuclideanSpace.sumEquivProd.toContinuousLinearMap

private def sndCLM :
    EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    EuclideanSpace.sumEquivProd.toContinuousLinearMap

omit [DecidableEq κ] in
private lemma integrable_mahalanobisSq_fst_of_memLp_two {P : Measure (EuclideanSpace ℝ (ι ⊕ κ))}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1) P := by
  have hlin0 : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ fstCLM z) 2 P :=
    hP.of_le_mul fstCLM.continuous.aestronglyMeasurable
      (.of_forall fun z ↦ fstCLM.le_opNorm z)
  have hlin : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ fstCLM z - μx) 2 P :=
    hlin0.sub (memLp_const μx)
  have hint : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      ⟪fstCLM z - μx, Sx⁻¹.toEuclideanLin (fstCLM z - μx)⟫) P := by
    simpa only [real_inner_comm] using hlin.integrable_inner_toEuclideanLin Sx⁻¹
  have hfun : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1) =
      fun z ↦ ⟪fstCLM z - μx, Sx⁻¹.toEuclideanLin (fstCLM z - μx)⟫ := by
    ext z
    simp only [mahalanobisSq_def]
    rfl
  rw [hfun]
  exact hint

omit [DecidableEq ι] in
private lemma integrable_mahalanobisSq_snd_of_memLp_two {P : Measure (EuclideanSpace ℝ (ι ⊕ κ))}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2) P := by
  have hlin0 : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ sndCLM z) 2 P :=
    hP.of_le_mul sndCLM.continuous.aestronglyMeasurable
      (.of_forall fun z ↦ sndCLM.le_opNorm z)
  have hlin : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ sndCLM z - μy) 2 P :=
    hlin0.sub (memLp_const μy)
  have hint : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      ⟪sndCLM z - μy, Sy⁻¹.toEuclideanLin (sndCLM z - μy)⟫) P := by
    simpa only [real_inner_comm] using hlin.integrable_inner_toEuclideanLin Sy⁻¹
  have hfun : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2) =
      fun z ↦ ⟪sndCLM z - μy, Sy⁻¹.toEuclideanLin (sndCLM z - μy)⟫ := by
    ext z
    simp only [mahalanobisSq_def]
    rfl
  rw [hfun]
  exact hint

/-- Integrability of `gaussianPMI` under the joint multivariate normal law
`multivariateGaussian μz Sz`. -/
theorem integrable_gaussianPMI_multivariateGaussian
    (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) :
    Integrable (gaussianPMI μx Sx μy Sy μz Sz) (multivariateGaussian μz Sz) := by
  have hP : MemLp (id : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ (ι ⊕ κ)) 2
      (multivariateGaussian μz Sz) := IsGaussian.memLp_two_id
  have h1 := integrable_mahalanobisSq_fst_of_memLp_two hP μx Sx
  have h2 := integrable_mahalanobisSq_snd_of_memLp_two hP μy Sy
  have h3 : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μz Sz z) (multivariateGaussian μz Sz) := by
    simpa only [mahalanobisSq_def] using
      integrable_inner_toEuclideanLin_sub_of_memLp_two hP Sz⁻¹ μz
  exact (integrable_const _).add (((h1.add h2).sub h3).const_mul _)

/-- Under the joint Gaussian distribution `multivariateGaussian μz Sz` with marginal blocks
`(μx, Sx)` and `(μy, Sy)`, the expected Mahalanobis correction vanishes
(`2⁻¹ * (D_x + D_y - (D_x + D_y)) = 0`), so the expected PMI equals `gaussianMutualInfo`
(`appendix.tex`, Appendix A.1, Equations 12 & 14). -/
theorem integral_gaussianPMI_self {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hSz : Sz.PosDef)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) :
    ∫ z, gaussianPMI (EuclideanSpace.sumEquivProd μz).1 Sz.toBlocks₁₁
        (EuclideanSpace.sumEquivProd μz).2 Sz.toBlocks₂₂ μz Sz z
      ∂(multivariateGaussian μz Sz) =
      gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz := by
  have hSx : Sz.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hSz
  have hSy : Sz.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hSz
  set μx := (EuclideanSpace.sumEquivProd μz).1
  set μy := (EuclideanSpace.sumEquivProd μz).2
  have hP : MemLp (id : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ (ι ⊕ κ)) 2
      (multivariateGaussian μz Sz) := IsGaussian.memLp_two_id
  have hmap₁ : (multivariateGaussian μz Sz).map (fstCLM) =
      multivariateGaussian μx Sz.toBlocks₁₁ := by
    have hπ₁ : (fstCLM : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inl k) := rfl
    have hμx : μx = WithLp.toLp 2 fun k ↦ μz.ofLp (Sum.inl k) := rfl
    rw [hπ₁, hμx, Matrix.toBlocks₁₁_eq_submatrix]
    exact map_comp_multivariateGaussian μz hSz.posSemidef (Sum.inl : ι → ι ⊕ κ)
  have hmap₂ : (multivariateGaussian μz Sz).map (sndCLM) =
      multivariateGaussian μy Sz.toBlocks₂₂ := by
    have hπ₂ : (sndCLM : EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ κ) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr k) := rfl
    have hμy : μy = WithLp.toLp 2 fun k ↦ μz.ofLp (Sum.inr k) := rfl
    rw [hπ₂, hμy, Matrix.toBlocks₂₂_eq_submatrix]
    exact map_comp_multivariateGaussian μz hSz.posSemidef (Sum.inr : κ → ι ⊕ κ)
  have h1 := integrable_mahalanobisSq_fst_of_memLp_two hP μx Sz.toBlocks₁₁
  have h2 := integrable_mahalanobisSq_snd_of_memLp_two hP μy Sz.toBlocks₂₂
  have h3 : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μz Sz z) (multivariateGaussian μz Sz) := by
    simpa only [mahalanobisSq_def] using
      integrable_inner_toEuclideanLin_sub_of_memLp_two hP Sz⁻¹ μz
  have hint1 : ∫ z, mahalanobisSq μx Sz.toBlocks₁₁ (EuclideanSpace.sumEquivProd z).1
      ∂(multivariateGaussian μz Sz) = (Fintype.card ι : ℝ) := by
    have hm : AEStronglyMeasurable (fun x ↦ mahalanobisSq μx Sz.toBlocks₁₁ x)
        ((multivariateGaussian μz Sz).map (fstCLM)) := by
      rw [hmap₁]
      exact (Continuous.aestronglyMeasurable (by
        simp only [mahalanobisSq_def]
        fun_prop))
    have h1_apply : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
        mahalanobisSq μx Sz.toBlocks₁₁ (EuclideanSpace.sumEquivProd z).1) =
        fun z ↦ mahalanobisSq μx Sz.toBlocks₁₁ (fstCLM z) := rfl
    rw [h1_apply, ← integral_map (fstCLM).continuous.aemeasurable hm, hmap₁,
      integral_mahalanobisSq_multivariateGaussian μx hSx]
  have hint2 : ∫ z, mahalanobisSq μy Sz.toBlocks₂₂ (EuclideanSpace.sumEquivProd z).2
      ∂(multivariateGaussian μz Sz) = (Fintype.card κ : ℝ) := by
    have hm : AEStronglyMeasurable (fun y ↦ mahalanobisSq μy Sz.toBlocks₂₂ y)
        ((multivariateGaussian μz Sz).map (sndCLM)) := by
      rw [hmap₂]
      exact (Continuous.aestronglyMeasurable (by
        simp only [mahalanobisSq_def]
        fun_prop))
    have h2_apply : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
        mahalanobisSq μy Sz.toBlocks₂₂ (EuclideanSpace.sumEquivProd z).2) =
        fun z ↦ mahalanobisSq μy Sz.toBlocks₂₂ (sndCLM z) := rfl
    rw [h2_apply, ← integral_map (sndCLM).continuous.aemeasurable hm, hmap₂,
      integral_mahalanobisSq_multivariateGaussian μy hSy]
  have hint3 : ∫ z, mahalanobisSq μz Sz z ∂(multivariateGaussian μz Sz) =
      (Fintype.card (ι ⊕ κ) : ℝ) :=
    integral_mahalanobisSq_multivariateGaussian μz hSz
  simp only [gaussianPMI_def]
  rw [integral_add
      (f := fun _ ↦ gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz)
      (g := fun z ↦ (1 / 2 : ℝ) * (mahalanobisSq μx Sz.toBlocks₁₁
        (EuclideanSpace.sumEquivProd z).1 + mahalanobisSq μy Sz.toBlocks₂₂
        (EuclideanSpace.sumEquivProd z).2 - mahalanobisSq μz Sz z))
      (integrable_const _) (((h1.add h2).sub h3).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub
      (f := fun z ↦ mahalanobisSq μx Sz.toBlocks₁₁ (EuclideanSpace.sumEquivProd z).1 +
        mahalanobisSq μy Sz.toBlocks₂₂ (EuclideanSpace.sumEquivProd z).2)
      (g := fun z ↦ mahalanobisSq μz Sz z)
      (h1.add h2) h3,
    integral_add h1 h2, hint1, hint2, hint3]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

private lemma map_sumEquivProd_symm_prod_multivariateGaussian
    (μx : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ} (hSx : Sx.PosSemidef)
    (μy : EuclideanSpace ℝ κ) {Sy : Matrix κ κ ℝ} (hSy : Sy.PosSemidef) :
    ((multivariateGaussian μx Sx).prod (multivariateGaussian μy Sy)).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).symm =
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μx, μy))
        (Matrix.fromBlocks Sx 0 0 Sy) := by
  let S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Sx 0 0 Sy
  let m₀ : EuclideanSpace ℝ (ι ⊕ κ) := EuclideanSpace.sumEquivProd.symm (μx, μy)
  have hS₀ : S₀.PosSemidef := posSemidef_fromBlocks_zero hSx hSy
  have hindep : IndepFun
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian m₀ S₀) := by
    rw [indepFun_sumEquivProd_multivariateGaussian_iff m₀ hS₀]
    ext i j
    simp [S₀, Matrix.fromBlocks]
  have hmap₁ : (multivariateGaussian m₀ S₀).map
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1) =
      multivariateGaussian μx Sx := by
    have h := map_comp_multivariateGaussian m₀ hS₀ (Sum.inl : ι → ι ⊕ κ)
    have hm : (WithLp.toLp 2 fun k : ι ↦ m₀ (Sum.inl k)) = μx := by
      ext i
      simp [m₀]
    have hS : S₀.submatrix Sum.inl Sum.inl = Sx := by
      rw [← Matrix.toBlocks₁₁_eq_submatrix]
      simp [S₀]
    simpa [hm, hS] using h
  have hmap₂ : (multivariateGaussian m₀ S₀).map
      (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).2) =
      multivariateGaussian μy Sy := by
    have h := map_comp_multivariateGaussian m₀ hS₀ (Sum.inr : κ → ι ⊕ κ)
    have hm : (WithLp.toLp 2 fun k : κ ↦ m₀ (Sum.inr k)) = μy := by
      ext j
      simp [m₀]
    have hS : S₀.submatrix Sum.inr Sum.inr = Sy := by
      rw [← Matrix.toBlocks₂₂_eq_submatrix]
      simp [S₀]
    simpa [hm, hS] using h
  have hprod : (multivariateGaussian m₀ S₀).map
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)) =
      (multivariateGaussian μx Sx).prod (multivariateGaussian μy Sy) := by
    rw [← hmap₁, ← hmap₂]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (fstCLM).continuous.aemeasurable (sndCLM).continuous.aemeasurable).mp hindep
  calc
    ((multivariateGaussian μx Sx).prod (multivariateGaussian μy Sy)).map
        EuclideanSpace.sumEquivProd.symm
      = ((multivariateGaussian m₀ S₀).map
          (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ))).map
          EuclideanSpace.sumEquivProd.symm := by rw [hprod]
    _ = (multivariateGaussian m₀ S₀).map
          (EuclideanSpace.sumEquivProd.symm ∘
            (EuclideanSpace.sumEquivProd :
              EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) := by
          rw [Measure.map_map EuclideanSpace.sumEquivProd.symm.continuous.measurable
            EuclideanSpace.sumEquivProd.continuous.measurable]
    _ = multivariateGaussian m₀ S₀ := by
          have hid : (EuclideanSpace.sumEquivProd.symm ∘
              (EuclideanSpace.sumEquivProd :
                EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) = id := by
            funext z
            exact EuclideanSpace.sumEquivProd.symm_apply_apply z
          rw [hid, Measure.map_id]

/-- Exact equivalence between the measure-theoretic mutual information
`InformationTheory.mutualInfo` of a nondegenerate joint multivariate Gaussian law
`multivariateGaussian μz Sz` and the closed-form determinant formula
`gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz` (`3_method.tex`, Equations 1 and 3). -/
theorem toReal_mutualInfo_multivariateGaussian {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hSz : Sz.PosDef) (μz : EuclideanSpace ℝ (ι ⊕ κ)) :
    (mutualInfo ((multivariateGaussian μz Sz).map
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)))).toReal =
      gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)
  set μx := (e μz).1
  set μy := (e μz).2
  have hSx : Sz.toBlocks₁₁.PosDef := posDef_toBlocks₁₁ hSz
  have hSy : Sz.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hSz
  have hfst : ((multivariateGaussian μz Sz).map e).fst =
      multivariateGaussian μx Sz.toBlocks₁₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst e.continuous.measurable]
    have h := map_comp_multivariateGaussian μz hSz.posSemidef (Sum.inl : ι → ι ⊕ κ)
    rw [← Matrix.toBlocks₁₁_eq_submatrix] at h
    exact h
  have hsnd : ((multivariateGaussian μz Sz).map e).snd =
      multivariateGaussian μy Sz.toBlocks₂₂ := by
    rw [Measure.snd, Measure.map_map measurable_snd e.continuous.measurable]
    have h := map_comp_multivariateGaussian μz hSz.posSemidef (Sum.inr : κ → ι ⊕ κ)
    rw [← Matrix.toBlocks₂₂_eq_submatrix] at h
    exact h
  let S₀ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Sz.toBlocks₁₁ 0 0 Sz.toBlocks₂₂
  have hS₀ : S₀.PosDef := posDef_fromBlocks_zero hSx hSy
  have he_symm_map : (((multivariateGaussian μz Sz).map e).fst.prod
      ((multivariateGaussian μz Sz).map e).snd).map e.symm =
      multivariateGaussian μz S₀ := by
    rw [hfst, hsnd, map_sumEquivProd_symm_prod_multivariateGaussian μx hSx.posSemidef
      μy hSy.posSemidef]
    have hm : e.symm (μx, μy) = μz := e.symm_apply_apply μz
    rw [hm]
  have hkl_eq : mutualInfo ((multivariateGaussian μz Sz).map e) =
      klDiv (multivariateGaussian μz Sz) (multivariateGaussian μz S₀) := by
    rw [mutualInfo_def, ← klDiv_map_continuousLinearEquiv e.symm, he_symm_map,
      Measure.map_map e.symm.continuous.measurable
        e.continuous.measurable]
    have hid : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [hid, Measure.map_id]
  have hdet₀ : S₀.det = Sz.toBlocks₁₁.det * Sz.toBlocks₂₂.det :=
    Matrix.det_fromBlocks_zero₁₂ _ _ _
  have hS₀_inv : S₀⁻¹ = Matrix.fromBlocks Sz.toBlocks₁₁⁻¹ 0 0 Sz.toBlocks₂₂⁻¹ := by
    apply Matrix.inv_eq_right_inv
    dsimp only [S₀]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSx.det_pos.ne'),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSy.det_pos.ne')]
  have htr : (S₀⁻¹ * Sz).trace = (Fintype.card (ι ⊕ κ) : ℝ) := by
    have hmul : S₀⁻¹ * Sz =
        Matrix.fromBlocks (Sz.toBlocks₁₁⁻¹ * Sz.toBlocks₁₁) (Sz.toBlocks₁₁⁻¹ * Sz.toBlocks₁₂)
          (Sz.toBlocks₂₂⁻¹ * Sz.toBlocks₂₁) (Sz.toBlocks₂₂⁻¹ * Sz.toBlocks₂₂) := by
      rw [hS₀_inv]
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks Sz]
      rw [Matrix.fromBlocks_multiply]
      simp
    rw [hmul, Matrix.trace, Fintype.sum_sum_type]
    simp [Matrix.fromBlocks,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSx.det_pos.ne'),
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSy.det_pos.ne'),
      Fintype.card_sum]
  rw [hkl_eq, toReal_klDiv_multivariateGaussian μz μz hSz hS₀, hdet₀, htr]
  simp only [sub_self, map_zero, inner_zero_right, add_zero, gaussianMutualInfo_def]
  ring

end DensityAndMoments

end Papers.arxiv_2205_13445
