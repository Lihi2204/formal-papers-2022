module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.VariationalEntropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Optimization.Conic.MatrixFinsler
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Sum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, Yusen He, Yaohua Wang, "Mutual Information Learned Regressor: an
   Information-theoretic Viewpoint of Training Regression Systems", arXiv:2211.12685 (v1),
   https://arxiv.org/abs/2211.12685. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Generalization Performance Bound for Correlated Gaussian Regression

Formalization of Section 5 (`\section{Generalization Performance Bound}`) and the corresponding
Appendix A proofs (Theorem A.7, Lemma A.8, and Corollary 2) of Jirong Yi, Qiaosheng Zhang, Zhen
Chen, Qiao Liu, Wei Shao, Yusen He, and Yaohua Wang, *Mutual Information Learned Regressor: an
Information-theoretic Viewpoint of Training Regression Systems* (`arXiv:2211.12685v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12685.jointCorrCovMatrix`,
  `Papers.arxiv_2211_12685.blockMatrix_det_eq`,
  `Papers.arxiv_2211_12685.jointCorrCovMatrix_det`,
  `Papers.arxiv_2211_12685.jointCorrCovMatrix_posDef`,
  `Papers.arxiv_2211_12685.law_X_eq_stdGaussian`,
  `Papers.arxiv_2211_12685.law_YX_eq_multivariateGaussian`,
  `Papers.arxiv_2211_12685.covMatrix_YX_eq_jointCorrCovMatrix`:
  multi-output correlated Gaussian regression data model
  `X = ρ • Y + √(1 - ρ²) • Z` (`\label{Defn:RepresentationLearningDataModel}`,
  `\label{Eq:JointGaussianStats}`, `\label{Eq:BlockMatrixDeterminant}`).
- `Papers.arxiv_2211_12685.mutualInfoRV_gaussian_regression_model`,
  `Papers.arxiv_2211_12685.toReal_mutualInfoRV_gaussian_regression_model`:
  exact mutual information `I(X; Y) = (n / 2) * log (1 / (1 - ρ²))` (Theorem 5.1 / Theorem A.7).
- `Papers.arxiv_2211_12685.not_fano_continuous_literal`,
  `Papers.arxiv_2211_12685.not_fano_continuous_with_side_info`,
  `Papers.arxiv_2211_12685.fano_continuous_1d_true`,
  `Papers.arxiv_2211_12685.gaussian_regression_mse_lower_bound`,
  `Papers.arxiv_2211_12685.gaussian_regression_mse_lower_bound_via_mi`,
  `Papers.arxiv_2211_12685.gaussian_regression_mmse_attained`,
  `Papers.arxiv_2211_12685.gaussian_regression_zero_estimator_mse`:
  refutation of the literal missing-factor-of-2 continuous Fano inequality (Lemma A.8), the
  corrected 1D continuous Fano / entropy-power lower bound, and the sharp `n`-dimensional
  generalization MSE lower bound `n * (1 - ρ²)` with MMSE attainment at `Ŷ = ρ • X`.
- `Papers.arxiv_2211_12685.claimedGeneralizationLowerBound`,
  `Papers.arxiv_2211_12685.tendsto_claimedGeneralizationLowerBound_atTop`,
  `Papers.arxiv_2211_12685.claimedGeneralizationLowerBound_at_threshold`,
  `Papers.arxiv_2211_12685.tendsto_claimedGeneralizationLowerBound_at_threshold`,
  `Papers.arxiv_2211_12685.tendsto_claimedGeneralizationLowerBound_zero`,
  `Papers.arxiv_2211_12685.nonvacuity_gaussian_regression_model`,
  `Papers.arxiv_2211_12685.refute_cor_generalizationLossViaMI`,
  `Papers.arxiv_2211_12685.not_cor_generalizationLossViaMI`,
  `Papers.arxiv_2211_12685.not_cor_generalizationLossViaMI_of_func`,
  `Papers.arxiv_2211_12685.refute_cor_generalizationLossViaMI_zero_estimator`,
  `Papers.arxiv_2211_12685.refute_cor_generalizationLossViaMI_dim_one`,
  `Papers.arxiv_2211_12685.refute_cor_generalizationLossViaMI_all_subcritical`:
  algebraic asymptotic trichotomy (`\label{Eq:Asymptotic}`) and standard-Lean-axiom refutations of
  Corollary 1 / Corollary 2 across all subcritical correlations.

## Source correspondence

- `\label{Defn:RepresentationLearningDataModel}`, `\label{Eq:JointGaussianStats}`,
  `\label{Eq:BlockMatrixDeterminant}`: `jointCorrCovMatrix`, `blockMatrix_det_eq`,
  `jointCorrCovMatrix_det`, `jointCorrCovMatrix_posDef`, `law_X_eq_stdGaussian`,
  `integral_X_eq_zero`, `covMatrix_X_eq_one`, `law_YX_eq_multivariateGaussian`,
  `covMatrix_YX_eq_jointCorrCovMatrix`.
- `\label{Thm:MIGTinGaussian}`, `\label{Eq:MIGTinJointGuassian}`:
  `mutualInfoRV_gaussian_regression_model`, `toReal_mutualInfoRV_gaussian_regression_model`.
- `\label{Lem:FanoIneqContinuous}`, `\label{Eq:PpltRskLwBd}`:
  `not_fano_continuous_literal`, `not_fano_continuous_with_side_info` (refute literal
  inequality), `fano_continuous_1d_true` (corrected 1D continuous Fano inequality),
  `gaussian_regression_mse_lower_bound`, `gaussian_regression_mse_lower_bound_via_mi`,
  `gaussian_regression_mmse_attained`, `gaussian_regression_zero_estimator_mse`.
- `\label{Cor:GeneralizationLossViaMI}`, `\label{Eq:Asymptotic}`:
  `claimedGeneralizationLowerBound`, `tendsto_claimedGeneralizationLowerBound_atTop`,
  `claimedGeneralizationLowerBound_at_threshold`,
  `tendsto_claimedGeneralizationLowerBound_at_threshold`,
  `tendsto_claimedGeneralizationLowerBound_zero`, `nonvacuity_gaussian_regression_model`,
  `refute_cor_generalizationLossViaMI`, `not_cor_generalizationLossViaMI`,
  `not_cor_generalizationLossViaMI_of_func`, `refute_cor_generalizationLossViaMI_zero_estimator`,
  `refute_cor_generalizationLossViaMI_dim_one`,
  `refute_cor_generalizationLossViaMI_all_subcritical`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2211_12685

/-! ### 1. Correlated Multi-Output Gaussian Regression Data Model -/

section DataModel

/-- Joint covariance matrix `[[I_n, ρ I_n], [ρ I_n, I_n]]` of `(Y, X)` in the multi-output
Gaussian regression data model (`\label{Eq:JointGaussianStats}`). -/
@[expose] def jointCorrCovMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 (ρ • 1) (ρ • 1) 1

/-- Definitional unfolding of `jointCorrCovMatrix`. -/
theorem jointCorrCovMatrix_def (n : ℕ) (ρ : ℝ) :
    jointCorrCovMatrix n ρ = Matrix.fromBlocks 1 (ρ • 1) (ρ • 1) 1 :=
  rfl

/-- Block matrix determinant identity via Schur complement (`\label{Eq:BlockMatrixDeterminant}`):
`det [[A, B], [C, D]] = det (A - B * ⅟D * C) * det D`. -/
theorem blockMatrix_det_eq {m k R : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    [CommRing R] (A : Matrix m m R) (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R)
    [Invertible D] :
    (Matrix.fromBlocks A B C D).det = (A - B * ⅟D * C).det * D.det := by
  rw [Matrix.det_fromBlocks₂₂, mul_comm]

/-- Determinant of the joint covariance matrix `[[I_n, ρ I_n], [ρ I_n, I_n]]` is
`(1 - ρ ^ 2) ^ n` (`\label{Eq:MIGTinGaussian2}`). -/
theorem jointCorrCovMatrix_det (n : ℕ) (ρ : ℝ) :
    (jointCorrCovMatrix n ρ).det = (1 - ρ ^ 2) ^ n := by
  rw [jointCorrCovMatrix_def]
  have hschur : (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (ρ • 1) (ρ • 1) 1).det =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - (ρ • 1) * (ρ • 1)).det :=
    Matrix.det_fromBlocks_one₂₂ 1 (ρ • 1) (ρ • 1)
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ) -
      (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [sub_smul, smul_smul, sq]
  rw [hschur, hsub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- For `ρ ∈ (-1, 1)`, the joint covariance matrix `jointCorrCovMatrix n ρ` is positive
definite. -/
theorem jointCorrCovMatrix_posDef (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (jointCorrCovMatrix n ρ).PosDef := by
  rw [jointCorrCovMatrix_def]
  have htr : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
  nth_rw 2 [← htr]
  refine (Matrix.PosDef.fromBlocks_transpose_iff_of_posDef₁₁ h1
    (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) (1 : Matrix (Fin n) (Fin n) ℝ)).mpr ?_
  have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsub : (1 : Matrix (Fin n) (Fin n) ℝ) -
      (ρ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
        (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [htr, sub_smul, smul_smul, sq]
  rw [hsub]
  exact h1.smul hpos

private lemma ofLp_toEuclideanLin {κ γ : Type*} [Fintype γ] [DecidableEq γ]
    (M : Matrix κ γ ℝ) (v : EuclideanSpace ℝ γ) : (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M v

private lemma inner_sumEquivProd_symm_eq {n : ℕ}
    (p q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    inner ℝ (EuclideanSpace.sumEquivProd.symm p) (EuclideanSpace.sumEquivProd.symm q) =
      inner ℝ p.1 q.1 + inner ℝ p.2 q.2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]
  rfl

private lemma map_sumEquivProd_symm_multivariateGaussian_prod_eq {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S₁).prod
        (multivariateGaussian 0 S₂)).map EuclideanSpace.sumEquivProd.symm =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hpsd : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef :=
    Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hS₁, hS₂⟩
  apply Measure.ext_of_charFun
  ext z
  obtain ⟨⟨t, s⟩, rfl⟩ := EuclideanSpace.sumEquivProd.symm.surjective z
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    charFun_multivariateGaussian hpsd]
  simp_rw [show ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Complex.exp ((inner ℝ (EuclideanSpace.sumEquivProd.symm p)
        (EuclideanSpace.sumEquivProd.symm (t, s)) : ℂ) * Complex.I) =
        Complex.exp ((inner ℝ p.1 t : ℂ) * Complex.I) *
          Complex.exp ((inner ℝ p.2 s : ℂ) * Complex.I) from
    fun p ↦ by rw [inner_sumEquivProd_symm_eq p (t, s), Complex.ofReal_add, add_mul,
      Complex.exp_add]]
  rw [integral_prod_mul (μ := multivariateGaussian 0 S₁) (ν := multivariateGaussian 0 S₂)
      (fun x ↦ Complex.exp ((inner ℝ x t : ℂ) * Complex.I))
      (fun y ↦ Complex.exp ((inner ℝ y s : ℂ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_multivariateGaussian hS₁,
    charFun_multivariateGaussian hS₂, ← Complex.exp_add]
  have hts : (EuclideanSpace.sumEquivProd.symm (t, s)).ofLp = Sum.elim t.ofLp s.ofLp := by
    ext (i | i) <;> rfl
  have hdot : (EuclideanSpace.sumEquivProd.symm (t, s)).ofLp ⬝ᵥ
      (Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ
        (EuclideanSpace.sumEquivProd.symm (t, s)).ofLp =
      t.ofLp ⬝ᵥ S₁ *ᵥ t.ofLp + s.ofLp ⬝ᵥ S₂ *ᵥ s.ofLp := by
    rw [hts, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, hdot, Complex.ofReal_add]
  congr 1
  ring

private lemma map_sumEquivProd_symm_multivariateGaussian_prod {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 := by
  have hpair : P.map (fun ω ↦ (Y ω, Z ω)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).prod
        (multivariateGaussian 0 1) := by
    rw [hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable, hY.map_eq, hZ.map_eq]
  have hcomp : P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) =
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).prod
        (multivariateGaussian 0 1)).map EuclideanSpace.sumEquivProd.symm := by
    rw [← hpair, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hY.aemeasurable.prodMk hZ.aemeasurable)]
    rfl
  rw [hcomp, map_sumEquivProd_symm_multivariateGaussian_prod_eq Matrix.PosSemidef.one
    Matrix.PosSemidef.one, Matrix.fromBlocks_one]

/-- Marginal law of `X = ρ • Y + √(1 - ρ²) • Z` in the Gaussian regression model is standard
Gaussian `N(0, I_n)` (`\label{Eq:JointGaussianStats}`). -/
theorem law_X_eq_stdGaussian {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    P.map (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) = multivariateGaussian 0 1 := by
  have h1 : P.map (fun ω ↦ ρ • Y ω) =
      multivariateGaussian 0 (ρ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hmap := hY.map_eq
    have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 ρ
    simp only [zero_add, smul_zero] at haff
    rw [← haff, ← hmap, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
    rfl
  have h2 : P.map (fun ω ↦ Real.sqrt (1 - ρ ^ 2) • Z ω) =
      multivariateGaussian 0 ((1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have hmap := hZ.map_eq
    have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 (Real.sqrt (1 - ρ ^ 2))
    have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 :=
      Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])
    simp only [zero_add, smul_zero, hsq] at haff
    rw [← haff, ← hmap, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
    rfl
  have hind : IndepFun (fun ω ↦ ρ • Y ω) (fun ω ↦ Real.sqrt (1 - ρ ^ 2) • Z ω) P :=
    hYZ.comp (by fun_prop) (by fun_prop)
  have hadd : P.map (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) =
      (P.map (fun ω ↦ ρ • Y ω)) ∗ (P.map (fun ω ↦ Real.sqrt (1 - ρ ^ 2) • Z ω)) := by
    rw [Measure.conv, ← hind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        ((by fun_prop : AEMeasurable (fun ω ↦ ρ • Y ω) P).prodMk (by fun_prop))]
    rfl
  have hpsd1 : (ρ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg ρ)
  have hpsd2 : ((1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by nlinarith [hρ.1, hρ.2])
  rw [hadd, h1, h2, multivariateGaussian_conv_multivariateGaussian 0 0 hpsd1 hpsd2, add_zero,
    ← add_smul, add_sub_cancel, one_smul]

/-- Mean of `X = ρ • Y + √(1 - ρ²) • Z` vanishes (`\label{Eq:JointGaussianStats}`). -/
theorem integral_X_eq_zero {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    ∫ ω, ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω ∂P = 0 := by
  have hX_meas : AEMeasurable (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) P := by fun_prop
  have hid : ∫ x : EuclideanSpace ℝ (Fin n), x ∂(P.map (fun ω ↦
      ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω)) =
      ∫ ω, ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω ∂P :=
    integral_map hX_meas aestronglyMeasurable_id
  rw [← hid, law_X_eq_stdGaussian hρ hY hZ hYZ, integral_id_multivariateGaussian]

/-- Covariance matrix of `X = ρ • Y + √(1 - ρ²) • Z` is `I_n` (`\label{Eq:JointGaussianStats}`). -/
theorem covMatrix_X_eq_one {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    TauCeti.covMatrix (P.map (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω)) = 1 := by
  rw [law_X_eq_stdGaussian hρ hY hZ hYZ, covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]

/-- Joint law of `(Y, X)` in the multi-output Gaussian regression model is
`N(0, [[I_n, ρ I_n], [ρ I_n, I_n]])` (`\label{Eq:JointGaussianStats}`). -/
theorem law_YX_eq_multivariateGaussian {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (Y ω, ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω)) =
      multivariateGaussian 0 (jointCorrCovMatrix n ρ) := by
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks 1 0 (ρ • 1) (Real.sqrt (1 - ρ ^ 2) • 1)
  have hcomp : (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (Y ω, ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω)) =
      (fun z ↦ L.toEuclideanLin z + 0) ∘
        (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) := by
    funext ω
    have hp : (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)).ofLp =
        Sum.elim (Y ω).ofLp (Z ω).ofLp := by
      ext (i | i) <;> rfl
    have hLp : (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω))).ofLp =
        Sum.elim ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Y ω).ofLp)
          ((ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Y ω).ofLp +
            (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Z ω).ofLp) := by
      rw [ofLp_toEuclideanLin L, hp, Matrix.fromBlocks_mulVec]
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (i | i)
    · change (Y ω).ofLp i =
        (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) + 0).ofLp (Sum.inl i)
      rw [add_zero, hLp]
      simp
    · change (ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω).ofLp i =
        (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) + 0).ofLp (Sum.inr i)
      rw [add_zero, hLp]
      simp [Matrix.smul_mulVec]
  have hsq : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith [hρ.1, hρ.2])]
    ring
  have hcov : L * (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * L.transpose =
      jointCorrCovMatrix n ρ := by
    have hb22 : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        linear_combination hsq
      · ring
    simp only [L, Matrix.mul_one, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.transpose_smul, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, Matrix.one_mul, hb22, jointCorrCovMatrix_def]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop),
    map_sumEquivProd_symm_multivariateGaussian_prod hY hZ hYZ,
    map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0, map_zero, zero_add, hcov]

/-- Covariance matrix of `(Y, X)` in the multi-output Gaussian regression model is
`[[I_n, ρ I_n], [ρ I_n, I_n]]` (`\label{Eq:JointGaussianStats}`). -/
theorem covMatrix_YX_eq_jointCorrCovMatrix {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    TauCeti.covMatrix (P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm
        (Y ω, ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω))) =
      jointCorrCovMatrix n ρ := by
  have hpsd : (jointCorrCovMatrix n ρ).PosSemidef :=
    (jointCorrCovMatrix_posDef n ⟨by linarith [hρ.1], hρ.2⟩).posSemidef
  rw [law_YX_eq_multivariateGaussian hρ hY hZ hYZ, covMatrix_multivariateGaussian 0 hpsd]

end DataModel

/-! ### 2. Mutual Information of Multi-Output Gaussian Regression Model (`Thm:MIGTinGaussian`) -/

section MutualInformationGaussian

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν e.measurable) ?_
  have h := InformationTheory.klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Theorem 5.1 (`\label{Thm:MIGTinGaussian}`, `\label{Eq:MIGTinJointGuassian}`)**:
in the multi-output Gaussian regression model `X = ρ • Y + √(1 - ρ²) • Z` with `Y, Z ~ N(0, I_n)`
independent and `ρ ∈ (0, 1)`, the mutual information is
`I(X; Y) = ENNReal.ofReal ((n : ℝ) / 2 * Real.log (1 / (1 - ρ ^ 2)))`. -/
theorem mutualInfoRV_gaussian_regression_model {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    InformationTheory.mutualInfoRV (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) Y P =
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log (1 / (1 - ρ ^ 2))) := by
  let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω
  change InformationTheory.mutualInfoRV X Y P = _
  have hX_aem : AEMeasurable X P :=
    (hY.aemeasurable.const_smul ρ).add (hZ.aemeasurable.const_smul (Real.sqrt (1 - ρ ^ 2)))
  have hX_law : P.map X = multivariateGaussian 0 1 := law_X_eq_stdGaussian hρ hY hZ hYZ
  rw [InformationTheory.mutualInfoRV_comm hX_aem hY.aemeasurable,
    InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
  have hfst : (P.map fun ω ↦ (Y ω, X ω)).fst = multivariateGaussian 0 1 := by
    rw [Measure.fst_map_prodMk₀ hY.aemeasurable hX_aem, hY.map_eq]
  have hsnd : (P.map fun ω ↦ (Y ω, X ω)).snd = multivariateGaussian 0 1 := by
    rw [Measure.snd_map_prodMk₀ hY.aemeasurable hX_aem, hX_law]
  rw [hfst, hsnd]
  let e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  have hYX_aem : AEMeasurable (fun ω ↦ (Y ω, X ω)) P := hY.aemeasurable.prodMk hX_aem
  have he_map1 : (P.map fun ω ↦ (Y ω, X ω)).map e =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (jointCorrCovMatrix n ρ) := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable hYX_aem]
    exact law_YX_eq_multivariateGaussian hρ hY hZ hYZ
  have he_map2 : ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).prod
      (multivariateGaussian 0 1)).map e =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 := by
    change ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).prod
      (multivariateGaussian 0 1)).map EuclideanSpace.sumEquivProd.symm = _
    rw [map_sumEquivProd_symm_multivariateGaussian_prod_eq Matrix.PosSemidef.one
      Matrix.PosSemidef.one, Matrix.fromBlocks_one]
  rw [← klDiv_map_measurableEquiv (P.map fun ω ↦ (Y ω, X ω)) _ e, he_map1, he_map2]
  have hJ_pd : (jointCorrCovMatrix n ρ).PosDef :=
    jointCorrCovMatrix_posDef n ⟨by linarith [hρ.1], hρ.2⟩
  rw [InformationTheory.klDiv_multivariateGaussian_same_mean 0 hJ_pd Matrix.PosDef.one]
  congr 1
  have htrace : (jointCorrCovMatrix n ρ).trace = (Fintype.card (Fin n ⊕ Fin n) : ℝ) := by
    rw [jointCorrCovMatrix_def]
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [Matrix.det_one, jointCorrCovMatrix_det, inv_one, one_mul, htrace, sub_add_cancel,
    ← one_div_pow, Real.log_pow]
  ring

/-- Real-valued mutual information in the multi-output Gaussian regression model:
`(I(X; Y)).toReal = (n : ℝ) / 2 * Real.log (1 / (1 - ρ ^ 2))` (`\label{Thm:MIGTinGaussian}`). -/
theorem toReal_mutualInfoRV_gaussian_regression_model {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    (InformationTheory.mutualInfoRV (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) Y P).toReal =
      (n : ℝ) / 2 * Real.log (1 / (1 - ρ ^ 2)) := by
  rw [mutualInfoRV_gaussian_regression_model hρ hY hZ hYZ]
  have h1 : 1 ≤ 1 / (1 - ρ ^ 2) := by
    rw [one_le_div (by nlinarith [hρ.1, hρ.2])]
    nlinarith [hρ.1, hρ.2]
  exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg h1))

end MutualInformationGaussian

/-! ### 3. Continuous Fano Inequality (Refutation & True Form) and Sharp `n`D MSE Lower Bound -/

section ContinuousFanoAndMMSE

private lemma one_div_hundred_lt_fano_rhs {v : ℝ≥0} (hv_coe : (v : ℝ) = 1 / 100) :
    (1 / 100 : ℝ) < (2 * Real.pi * Real.exp 1)⁻¹ *
      Real.exp (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)) := by
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have harg : 2 * Real.pi * Real.exp 1 * (v : ℝ) = (2 * Real.pi * Real.exp 1) / 100 := by
    rw [hv_coe]
    ring
  have hsqrt100 : Real.sqrt 100 = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp : Real.exp (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)) =
      Real.sqrt (2 * Real.pi * Real.exp 1) / 10 := by
    rw [harg, mul_comm (2⁻¹ : ℝ), ← Real.rpow_def_of_pos (by positivity),
      show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), hsqrt100]
  rw [hexp]
  have h2pie_lt : 2 * Real.pi * Real.exp 1 < 25 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_lt : Real.sqrt (2 * Real.pi * Real.exp 1) < 5 := by
    rw [← hsqrt25]
    exact Real.sqrt_lt_sqrt (by positivity) h2pie_lt
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := Real.sqrt_pos.mpr h2pie_pos
  have hrhs_gt : (1 / 50 : ℝ) <
      (2 * Real.pi * Real.exp 1)⁻¹ * (Real.sqrt (2 * Real.pi * Real.exp 1) / 10) := by
    have hinv : (2 * Real.pi * Real.exp 1)⁻¹ * (Real.sqrt (2 * Real.pi * Real.exp 1) / 10) =
        (10 * Real.sqrt (2 * Real.pi * Real.exp 1))⁻¹ := by
      have hsq : Real.sqrt (2 * Real.pi * Real.exp 1) * Real.sqrt (2 * Real.pi * Real.exp 1) =
          2 * Real.pi * Real.exp 1 := Real.mul_self_sqrt h2pie_pos.le
      field_simp [h2pie_pos.ne', hsqrt_pos.ne']
      linarith
    rw [hinv, one_div]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  linarith

private lemma condDiffEntropy_eq_of_measure_eq {α : Type*} [MeasurableSpace α]
    {ρ₁ ρ₂ : Measure (α × ℝ)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    InformationTheory.condDiffEntropy ρ₁ = InformationTheory.condDiffEntropy ρ₂ := by
  subst h
  congr!

/-- **Disproof of literal Lemma A.8 (`\label{Lem:FanoIneqContinuous}`, `\label{Eq:PpltRskLwBd}`)**:
because Lemma A.8 omits the factor of `2` in the exponent `exp (2 * h(Y | X))`, the literal
inequality `E[(Y - Ŷ)^2] ≥ (2πe)⁻¹ * exp (h(Y | X))` fails even in 1D with trivial side
information `X = 0` (`h(Y | X) = h(Y)`) and `Y ~ N(0, (1/10)^2)` with `Ŷ = 0`:
`E[Y^2] = 1/100 < 1/(10 √(2πe)) = (2πe)⁻¹ * exp (h(Y))`. -/
theorem not_fano_continuous_literal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ) (yHat : ℝ),
      HasLaw Y (gaussianReal 0 ((1 / 10 : ℝ) ^ 2).toNNReal) P ∧
      ∫ ω, (Y ω - yHat) ^ 2 ∂P <
        (2 * Real.pi * Real.exp 1)⁻¹ *
          Real.exp (InformationTheory.diffEntropy (P.map Y)).toReal := by
  let v : ℝ≥0 := ((1 / 10 : ℝ) ^ 2).toNNReal
  have hv_pos : (0 : ℝ) < v := by norm_num [v]
  have hv_ne : v ≠ 0 := by exact_mod_cast hv_pos.ne'
  refine ⟨ℝ, inferInstance, gaussianReal 0 v, inferInstance, id, 0,
    ⟨aemeasurable_id, Measure.map_id⟩, ?_⟩
  rw [Measure.map_id, InformationTheory.diffEntropy_gaussianReal 0 hv_ne, EReal.toReal_coe]
  have hlhs : ∫ ω : ℝ, (id ω - 0) ^ 2 ∂gaussianReal 0 v = 1 / 100 := by
    have hsq := InformationTheory.integral_sub_sq_eq_variance_add_sq
      (P := gaussianReal 0 v) (memLp_id_gaussianReal 2) 0
    simp only [integral_id_gaussianReal, variance_id_gaussianReal, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    simpa [id_eq] using hsq.trans (by norm_num [v])
  rw [hlhs]
  exact one_div_hundred_lt_fano_rhs (by norm_num [v])

/-- **Negated universal disproof of literal Lemma A.8 with side information and estimator**
(`\label{Lem:FanoIneqContinuous}`, `\label{Eq:PpltRskLwBd}`, `00AISTAT_main.tex:1371-1376`):
even when quantified over explicit side information `X : Ω → ℝ`, measurable estimator
`yHat : ℝ → ℝ` (`Ŷ = yHat ∘ X`), and canonical conditional differential entropy
`InformationTheory.condDiffEntropy (P.map fun ω ↦ (X ω, Y ω))`, the literal bound
`(2πe)⁻¹ * exp (h(Y | X)) ≤ E[(Y - yHat(X))^2]` is false, witnessed by independent
`X ~ N(0, 1)`, `Y ~ N(0, (1/10)^2)` and `yHat := fun _ ↦ 0`. -/
theorem not_fano_continuous_with_side_info :
    ¬ ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℝ) (yHat : ℝ → ℝ),
      Measurable X → Measurable Y → Measurable yHat →
      MemLp Y 2 P → MemLp (yHat ∘ X) 2 P →
      InformationTheory.diffEntropy (P.map Y) ≠ ⊥ →
      InformationTheory.diffEntropy (P.map Y) ≠ ⊤ →
      (2 * Real.pi * Real.exp 1)⁻¹ *
          Real.exp (InformationTheory.condDiffEntropy (P.map fun ω ↦ (X ω, Y ω))) ≤
        ∫ ω, (Y ω - yHat (X ω)) ^ 2 ∂P := by
  intro hall
  let v : ℝ≥0 := ((1 / 10 : ℝ) ^ 2).toNNReal
  have hv_pos : (0 : ℝ) < v := by norm_num [v]
  have hv_ne : v ≠ 0 := by exact_mod_cast hv_pos.ne'
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 v)
  have hmapY : P.map Prod.snd = gaussianReal 0 v := by simp [P]
  have hY2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (hmapY ▸ memLp_id_gaussianReal 2)
  have hbot_v : InformationTheory.diffEntropy (gaussianReal 0 v) ≠ ⊥ := by
    rw [InformationTheory.diffEntropy_gaussianReal 0 hv_ne]
    exact EReal.coe_ne_bot _
  have htop_v : InformationTheory.diffEntropy (gaussianReal 0 v) ≠ ⊤ := by
    rw [InformationTheory.diffEntropy_gaussianReal 0 hv_ne]
    exact EReal.coe_ne_top _
  have hle := hall (ℝ × ℝ) inferInstance P inferInstance Prod.fst Prod.snd (fun _ ↦ 0)
    measurable_fst measurable_snd measurable_const hY2 (memLp_const 0)
    (hmapY ▸ hbot_v) (hmapY ▸ htop_v)
  have hcond_eq : InformationTheory.condDiffEntropy
      (P.map fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v) := by
    have hcongr : InformationTheory.condDiffEntropy
        (P.map fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = InformationTheory.condDiffEntropy P :=
      condDiffEntropy_eq_of_measure_eq Measure.map_id
    have hprod := InformationTheory.condDiffEntropy_prod (gaussianReal 0 1) (gaussianReal 0 v)
      hbot_v htop_v
    rw [InformationTheory.diffEntropy_gaussianReal 0 hv_ne, EReal.coe_eq_coe_iff] at hprod
    exact hcongr.trans hprod
  have hlhs : ∫ ω : ℝ × ℝ, (ω.2 - 0) ^ 2 ∂P = 1 / 100 := by
    have hint : ∫ y : ℝ, (id y - 0) ^ 2 ∂(P.map Prod.snd) =
        ∫ ω : ℝ × ℝ, (ω.2 - 0) ^ 2 ∂P :=
      integral_map measurable_snd.aemeasurable (by fun_prop)
    rw [← hint, hmapY]
    have hsq := InformationTheory.integral_sub_sq_eq_variance_add_sq
      (P := gaussianReal 0 v) (memLp_id_gaussianReal 2) 0
    simp only [integral_id_gaussianReal, variance_id_gaussianReal, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    simpa [id_eq] using hsq.trans (by norm_num [v])
  rw [hcond_eq, hlhs] at hle
  exact not_le_of_gt (one_div_hundred_lt_fano_rhs (by norm_num [v])) hle

/-- **Corrected 1D continuous Fano / entropy-power inequality** (Cover & Thomas 2012, p. 255):
for any square-integrable random variable `Y : Ω → ℝ` with `diffEntropy (P.map Y) ≠ ⊥` and any
constant `yHat : ℝ`,
`(2 * π * e)⁻¹ * exp (2 * h(Y)) ≤ ∫ ω, (Y ω - yHat) ^ 2 ∂P`. -/
theorem fano_continuous_1d_true {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hbot : InformationTheory.diffEntropy (P.map Y) ≠ ⊥) (yHat : ℝ) :
    (2 * Real.pi * Real.exp 1)⁻¹ *
        Real.exp (2 * (InformationTheory.diffEntropy (P.map Y)).toReal) ≤
      ∫ ω, (Y ω - yHat) ^ 2 ∂P := by
  have hYm : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  have hmap2 : MemLp id 2 (P.map Y) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hYm).2 hY
  have hvar_pos : 0 < Var[id; P.map Y] := by
    by_contra hle
    push Not at hle
    have hvar0 : Var[id; P.map Y] = 0 := le_antisymm hle (variance_nonneg id (P.map Y))
    exact hbot (InformationTheory.diffEntropy_of_variance_id_eq_zero hmap2 hvar0)
  have hle_ent := InformationTheory.diffEntropy_le_of_variance_le hmap2 hvar_pos le_rfl
  have htop : InformationTheory.diffEntropy (P.map Y) ≠ ⊤ :=
    InformationTheory.diffEntropy_ne_top_of_memLp_two hmap2
  have hcoe : ((InformationTheory.diffEntropy (P.map Y)).toReal : EReal) =
      InformationTheory.diffEntropy (P.map Y) := EReal.coe_toReal htop hbot
  rw [← hcoe, EReal.coe_le_coe_iff] at hle_ent
  have h2pie_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hexp_le : (2 * Real.pi * Real.exp 1)⁻¹ *
      Real.exp (2 * (InformationTheory.diffEntropy (P.map Y)).toReal) ≤ Var[id; P.map Y] := by
    have hmul : 2 * (InformationTheory.diffEntropy (P.map Y)).toReal ≤
        Real.log (2 * Real.pi * Real.exp 1 * Var[id; P.map Y]) := by linarith
    have hexp1 : Real.exp (2 * (InformationTheory.diffEntropy (P.map Y)).toReal) ≤
        2 * Real.pi * Real.exp 1 * Var[id; P.map Y] := by
      calc Real.exp (2 * (InformationTheory.diffEntropy (P.map Y)).toReal)
          ≤ Real.exp (Real.log (2 * Real.pi * Real.exp 1 * Var[id; P.map Y])) :=
            Real.exp_le_exp.mpr hmul
        _ = 2 * Real.pi * Real.exp 1 * Var[id; P.map Y] :=
            Real.exp_log (mul_pos h2pie_pos hvar_pos)
    calc (2 * Real.pi * Real.exp 1)⁻¹ *
          Real.exp (2 * (InformationTheory.diffEntropy (P.map Y)).toReal)
        ≤ (2 * Real.pi * Real.exp 1)⁻¹ * (2 * Real.pi * Real.exp 1 * Var[id; P.map Y]) :=
          mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr h2pie_pos.le)
      _ = Var[id; P.map Y] := by
          rw [← mul_assoc, inv_mul_cancel₀ h2pie_pos.ne', one_mul]
  have hvar_le_mse : Var[id; P.map Y] ≤ ∫ ω, (Y ω - yHat) ^ 2 ∂P := by
    have hsub := InformationTheory.integral_sub_sq_eq_variance_add_sq hmap2 yHat
    have hint_eq : ∫ x, (x - yHat) ^ 2 ∂(P.map Y) = ∫ ω, (Y ω - yHat) ^ 2 ∂P :=
      integral_map hYm (by fun_prop)
    rw [hint_eq] at hsub
    linarith [sq_nonneg ((∫ x, x ∂P.map Y) - yHat)]
  exact hexp_le.trans hvar_le_mse

private lemma integral_norm_sq_stdGaussian {n : ℕ} :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 ∂(multivariateGaussian 0 1) = n := by
  have h := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) IsGaussian.memLp_two_id 0
  simp only [sub_zero, integral_id_multivariateGaussian, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
    Matrix.trace_one, Fintype.card_fin, zero_add] at h
  exact h

/-- **MMSE attainment by the Bayes-optimal linear estimator `Ŷ = ρ • X`**:
`∫ ω, ‖Y ω - ρ • X ω‖ ^ 2 ∂P = n * (1 - ρ ^ 2)`, proving `gaussian_regression_mse_lower_bound`
is sharp for every `n` and `ρ ∈ (0, 1)`. -/
theorem gaussian_regression_mmse_attained {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P) :
    ∫ ω, ‖Y ω - ρ • (ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω)‖ ^ 2 ∂P =
      (n : ℝ) * (1 - ρ ^ 2) := by
  let a : ℝ := 1 - ρ ^ 2
  let b : ℝ := -(ρ * Real.sqrt (1 - ρ ^ 2))
  have ha_pos : 0 < a := by nlinarith [hρ.1, hρ.2]
  have hpt : ∀ ω, Y ω - ρ • (ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) =
      a • Y ω + b • Z ω := fun ω ↦ by
    ext i
    simp only [a, b, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hpt]
  let E : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ a • Y ω + b • Z ω
  have h1 : P.map (fun ω ↦ a • Y ω) =
      multivariateGaussian 0 (a ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 a
    simp only [zero_add, smul_zero] at haff
    rw [← haff, ← hY.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
    rfl
  have h2 : P.map (fun ω ↦ b • Z ω) =
      multivariateGaussian 0 (b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 b
    simp only [zero_add, smul_zero] at haff
    rw [← haff, ← hZ.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable]
    rfl
  have hind : IndepFun (fun ω ↦ a • Y ω) (fun ω ↦ b • Z ω) P :=
    hYZ.comp (by fun_prop) (by fun_prop)
  have hadd : P.map E =
      (P.map (fun ω ↦ a • Y ω)) ∗ (P.map (fun ω ↦ b • Z ω)) := by
    rw [Measure.conv, ← hind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        ((by fun_prop : AEMeasurable (fun ω ↦ a • Y ω) P).prodMk (by fun_prop))]
    rfl
  have hsum_coeff : a ^ 2 + b ^ 2 = 1 - ρ ^ 2 := by
    have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt ha_pos.le
    calc a ^ 2 + b ^ 2
        = (1 - ρ ^ 2) ^ 2 + ρ ^ 2 * Real.sqrt (1 - ρ ^ 2) ^ 2 := by dsimp [a, b]; ring
      _ = (1 - ρ ^ 2) ^ 2 + ρ ^ 2 * (1 - ρ ^ 2) := by rw [hsq]
      _ = 1 - ρ ^ 2 := by ring
  have hE_law : P.map E = multivariateGaussian 0 ((1 - ρ ^ 2) • 1) := by
    rw [hadd, h1, h2, multivariateGaussian_conv_multivariateGaussian 0 0
        (Matrix.PosSemidef.one.smul (sq_nonneg a)) (Matrix.PosSemidef.one.smul (sq_nonneg b)),
      add_zero, ← add_smul, hsum_coeff]
  have hE_scale : P.map E = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (1 - ρ ^ 2) • x) := by
    have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      Matrix.PosSemidef.one 0 (Real.sqrt (1 - ρ ^ 2))
    have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt ha_pos.le
    simp only [zero_add, smul_zero, hsq] at haff
    exact hE_law.trans haff.symm
  have hEm : AEMeasurable E P :=
    ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
        a • v).measurable.aemeasurable.comp_aemeasurable hY.aemeasurable).add
      ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin n) ↦
        b • v).measurable.aemeasurable.comp_aemeasurable hZ.aemeasurable)
  have hid1 : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 ∂(P.map E) = ∫ ω, ‖E ω‖ ^ 2 ∂P :=
    integral_map hEm (by fun_prop)
  have hid2 : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 ∂
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).map
        (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (1 - ρ ^ 2) • x)) =
      ∫ x : EuclideanSpace ℝ (Fin n), ‖Real.sqrt (1 - ρ ^ 2) • x‖ ^ 2 ∂
        (multivariateGaussian 0 1) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hid1, hE_scale, hid2]
  simp_rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, integral_const_mul]
  rw [Real.sq_sqrt ha_pos.le, integral_norm_sq_stdGaussian]
  ring

/-- **Sharp `n`-dimensional generalization loss lower bound** for the correlated Gaussian data model
(`\label{Defn:RepresentationLearningDataModel}`): for any `n : ℕ`, `ρ ∈ (0, 1)`, independent
`Y, Z ~ N(0, I_n)`, `X = ρ • Y + √(1 - ρ²) • Z`, and any `σ(X)`-measurable `L²` estimator
`Ŷ : Ω → EuclideanSpace ℝ (Fin n)`,
`n * (1 - ρ ^ 2) ≤ ∫ ω, ‖Y ω - Ŷ ω‖ ^ 2 ∂P`. -/
theorem gaussian_regression_mse_lower_bound {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z YHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hY_meas : Measurable Y) (hZ_meas : Measurable Z)
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P)
    (hYHat_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) inferInstance] YHat)
    (hYHat2 : MemLp YHat 2 P) :
    (n : ℝ) * (1 - ρ ^ 2) ≤ ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P := by
  let X : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω
  let V : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ Y ω - ρ • X ω
  let R : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ρ • X ω - YHat ω
  let a : ℝ := 1 - ρ ^ 2
  let b : ℝ := -(ρ * Real.sqrt (1 - ρ ^ 2))
  have ha_pos : 0 < a := by nlinarith [hρ.1, hρ.2]
  have hX_meas : Measurable X :=
    (hY_meas.const_smul ρ).add (hZ_meas.const_smul (Real.sqrt (1 - ρ ^ 2)))
  have hV_meas : Measurable V := hY_meas.sub (hX_meas.const_smul ρ)
  have hV_pt : ∀ ω, V ω = a • Y ω + b • Z ω := fun ω ↦ by
    ext i
    simp only [V, X, a, b, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (a • 1) (b • 1) (ρ • 1) (Real.sqrt (1 - ρ ^ 2) • 1)
  let e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    EuclideanSpace.sumEquivProd.symm.toHomeomorph.toMeasurableEquiv
  have hcomp : (fun ω ↦ e (V ω, X ω)) =
      (fun z ↦ L.toEuclideanLin z + 0) ∘
        (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) := by
    funext ω
    have hp : (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)).ofLp =
        Sum.elim (Y ω).ofLp (Z ω).ofLp := by
      ext (i | i) <;> rfl
    have hLp : (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω))).ofLp =
        Sum.elim
          ((a • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Y ω).ofLp +
            (b • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Z ω).ofLp)
          ((ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Y ω).ofLp +
            (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Z ω).ofLp) := by
      rw [ofLp_toEuclideanLin L, hp, Matrix.fromBlocks_mulVec]
      simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext (i | i)
    · change (V ω).ofLp i =
        (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) + 0).ofLp (Sum.inl i)
      rw [add_zero, hLp, hV_pt ω]
      simp [Matrix.smul_mulVec]
    · change (X ω).ofLp i =
        (L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (Y ω, Z ω)) + 0).ofLp (Sum.inr i)
      rw [add_zero, hLp]
      simp [X, Matrix.smul_mulVec]
  have hsq : Real.sqrt (1 - ρ ^ 2) * Real.sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 :=
    Real.mul_self_sqrt ha_pos.le
  have hcov : L * (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) * L.transpose =
      Matrix.fromBlocks (a • 1) 0 0 1 := by
    have hb11 : (a • (1 : Matrix (Fin n) (Fin n) ℝ)) * (a • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (b • (1 : Matrix (Fin n) (Fin n) ℝ)) * (b • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        a • 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        have halg : a * a + b * b = a := by
          dsimp [a, b]
          linear_combination ρ ^ 2 * hsq
        exact halg
      · ring
    have hb12 : (a • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (b • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        dsimp [a, b]
        linear_combination -ρ * hsq
      · ring
    have hb21 : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (a • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (b • (1 : Matrix (Fin n) (Fin n) ℝ)) = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        dsimp [a, b]
        linear_combination -ρ * hsq
      · ring
    have hb22 : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (Real.sqrt (1 - ρ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        linear_combination hsq
      · ring
    simp only [L, Matrix.mul_one, Matrix.fromBlocks_transpose, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.fromBlocks_multiply, hb11, hb12, hb21, hb22]
  have hVX_map_e : (P.map fun ω ↦ (V ω, X ω)).map e =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (Matrix.fromBlocks (a • 1) 0 0 1) := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (hV_meas.prodMk hX_meas).aemeasurable]
    change P.map (fun ω ↦ e (V ω, X ω)) = _
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop),
      map_sumEquivProd_symm_multivariateGaussian_prod hY hZ hYZ,
      map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0, map_zero, zero_add, hcov]
  have hprod_map_e : ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (a • 1)).prod
      (multivariateGaussian 0 1)).map e =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (Matrix.fromBlocks (a • 1) 0 0 1) :=
    map_sumEquivProd_symm_multivariateGaussian_prod_eq
      (Matrix.PosSemidef.one.smul ha_pos.le) Matrix.PosSemidef.one
  have hVX_law : P.map (fun ω ↦ (V ω, X ω)) =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (a • 1)).prod
        (multivariateGaussian 0 1) := by
    have heq := congrArg (Measure.map e.symm) (hVX_map_e.trans hprod_map_e.symm)
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at heq
  have hV_law : P.map V = multivariateGaussian 0 (a • 1) := by
    rw [← Measure.fst_map_prodMk₀ hV_meas.aemeasurable hX_meas.aemeasurable, hVX_law,
      Measure.fst_prod]
  have hX_law : P.map X = multivariateGaussian 0 1 := law_X_eq_stdGaussian hρ hY hZ hYZ
  have hVX_ind : IndepFun V X P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hV_meas.aemeasurable hX_meas.aemeasurable,
      hVX_law, hV_law, hX_law]
  obtain ⟨yHat, hyHat_meas, hYHat_comp⟩ := hYHat_meas.exists_eq_measurable_comp
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ρ • x - yHat x
  have hg_meas : Measurable g := (measurable_const_smul ρ).sub hyHat_meas
  have hR_eq : R = g ∘ X := funext fun ω ↦ by
    change ρ • X ω - YHat ω = ρ • X ω - yHat (X ω)
    rw [hYHat_comp]
    rfl
  have hR_meas : Measurable R := by
    rw [hR_eq]
    exact hg_meas.comp hX_meas
  have hVR_ind : IndepFun V R P := by
    rw [hR_eq]
    exact hVX_ind.comp measurable_id hg_meas
  have hV2 : MemLp V 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hV_meas.aemeasurable).mp
      (hV_law ▸ IsGaussian.memLp_two_id)
  have hX2 : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mp
      (hX_law ▸ IsGaussian.memLp_two_id)
  have hR2 : MemLp R 2 P := (hX2.const_smul ρ).sub hYHat2
  have hmapV2 : MemLp id 2 (P.map V) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hV_meas.aemeasurable).2 hV2
  have hmapR2 : MemLp id 2 (P.map R) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hR_meas.aemeasurable).2 hR2
  have hfst2 : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1‖) 2
      ((P.map V).prod (P.map R)) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
      (by simpa [Measure.map_fst_prod] using hmapV2)).norm
  have hsnd2 : MemLp (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖) 2
      ((P.map V).prod (P.map R)) :=
    ((memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp
      (by simpa [Measure.map_snd_prod] using hmapR2)).norm
  have hprod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ⟪p.1, p.2⟫)
      ((P.map V).prod (P.map R)) :=
    (hfst2.integrable_mul hsnd2).mono' continuous_inner.aestronglyMeasurable
      (.of_forall fun p ↦ norm_inner_le_norm p.1 p.2)
  have hcross_zero : ∫ ω, ⟪V ω, R ω⟫ ∂P = 0 := by
    have hmap_VR : P.map (fun ω ↦ (V ω, R ω)) = (P.map V).prod (P.map R) :=
      hVR_ind.map_prod_eq_prod_map_map hV_meas.aemeasurable hR_meas.aemeasurable
    have hint_map : ∫ ω, ⟪V ω, R ω⟫ ∂P =
        ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ⟪p.1, p.2⟫ ∂
          ((P.map V).prod (P.map R)) := by
      rw [← hmap_VR, integral_map (hV_meas.prodMk hR_meas).aemeasurable
        continuous_inner.aestronglyMeasurable]
    have hv_int : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦ v) (P.map V) :=
      hmapV2.integrable one_le_two
    have hv_mean : ∫ v : EuclideanSpace ℝ (Fin n), v ∂(P.map V) = 0 := by
      rw [hV_law, integral_id_multivariateGaussian]
    rw [hint_map, integral_prod_symm _ hprod_int]
    refine integral_eq_zero_of_ae (.of_forall fun r ↦ ?_)
    simp_rw [real_inner_comm]
    rw [integral_inner hv_int r, hv_mean, inner_zero_right]
    rfl
  have hV_sq_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hV2.aestronglyMeasurable).mp hV2
  have hR_sq_int : Integrable (fun ω ↦ ‖R ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hR2.aestronglyMeasurable).mp hR2
  have hVR_int : Integrable (fun ω ↦ 2 * ⟪V ω, R ω⟫) P :=
    ((hV2.norm.integrable_mul hR2.norm).mono'
      (hV2.aestronglyMeasurable.inner hR2.aestronglyMeasurable)
      (.of_forall fun ω ↦ norm_inner_le_norm (V ω) (R ω))).const_mul 2
  have hpt_sq : ∀ ω, ‖Y ω - YHat ω‖ ^ 2 = (‖V ω‖ ^ 2 + 2 * ⟪V ω, R ω⟫) + ‖R ω‖ ^ 2 := by
    intro ω
    have hsplit : Y ω - YHat ω = V ω + R ω := by
      dsimp [V, R]
      abel
    rw [hsplit, norm_add_sq_real]
  have hsum_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2 + 2 * ⟪V ω, R ω⟫) P :=
    hV_sq_int.add hVR_int
  have hint_expand : ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P =
      ∫ ω, ‖V ω‖ ^ 2 ∂P + 2 * ∫ ω, ⟪V ω, R ω⟫ ∂P + ∫ ω, ‖R ω‖ ^ 2 ∂P := by
    rw [integral_congr_ae (.of_forall hpt_sq),
      integral_add (f := fun ω ↦ ‖V ω‖ ^ 2 + 2 * ⟪V ω, R ω⟫) (g := fun ω ↦ ‖R ω‖ ^ 2)
        hsum_int hR_sq_int,
      integral_add (f := fun ω ↦ ‖V ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪V ω, R ω⟫) hV_sq_int hVR_int,
      integral_const_mul]
  have hmmse : ∫ ω, ‖V ω‖ ^ 2 ∂P = (n : ℝ) * (1 - ρ ^ 2) :=
    gaussian_regression_mmse_attained hρ hY hZ hYZ
  have hR_nonneg : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg ‖R ω‖
  linarith

/-- Equivalent mutual-information form of the sharp `n`-dimensional generalization MSE lower bound:
`n * exp (-(2 / n) * I(X; Y)) ≤ ∫ ω, ‖Y ω - Ŷ ω‖ ^ 2 ∂P`. -/
theorem gaussian_regression_mse_lower_bound_via_mi {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z YHat : Ω → EuclideanSpace ℝ (Fin n)}
    (hY_meas : Measurable Y) (hZ_meas : Measurable Z)
    (hY : HasLaw Y (multivariateGaussian 0 1) P)
    (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hYZ : IndepFun Y Z P)
    (hYHat_meas : Measurable[MeasurableSpace.comap
      (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) inferInstance] YHat)
    (hYHat2 : MemLp YHat 2 P) :
    (n : ℝ) * Real.exp (-(2 / (n : ℝ)) *
        (InformationTheory.mutualInfoRV
          (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) Y P).toReal) ≤
      ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  rw [toReal_mutualInfoRV_gaussian_regression_model hρ hY hZ hYZ,
    show -(2 / (n : ℝ)) * ((n : ℝ) / 2 * Real.log (1 / (1 - ρ ^ 2))) =
      Real.log (1 - ρ ^ 2) from by
        rw [one_div, Real.log_inv]
        field_simp [hn_pos.ne'],
    Real.exp_log h1ρ]
  exact gaussian_regression_mse_lower_bound hρ hY_meas hZ_meas hY hZ hYZ hYHat_meas hYHat2

/-- Population MSE of the trivial zero estimator `Ŷ = 0` is `n`. -/
theorem gaussian_regression_zero_estimator_mse {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : HasLaw Y (multivariateGaussian 0 1) P) :
    ∫ ω, ‖Y ω - 0‖ ^ 2 ∂P = n := by
  simp_rw [sub_zero]
  have hid : ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 ∂(P.map Y) = ∫ ω, ‖Y ω‖ ^ 2 ∂P :=
    integral_map hY.aemeasurable (by fun_prop)
  rw [← hid, hY.map_eq, integral_norm_sq_stdGaussian]

end ContinuousFanoAndMMSE

/-! ### 4. Corollary 1 (`Cor:GeneralizationLossViaMI`, `Eq:Asymptotic`): Asymptotics & Refutation -/

section CorollaryRefutation

/-- Claimed generalization loss lower bound `b(n, ρ) = (2πe)^{(n - 2)/2} * (1 - ρ^2)^{n / 2}`
from Corollary 1 (`\label{Cor:GeneralizationLossViaMI}`). -/
@[expose] def claimedGeneralizationLowerBound (n : ℕ) (ρ : ℝ) : ℝ :=
  (2 * Real.pi * Real.exp 1) ^ (((n : ℝ) - 2) / 2) * (1 - ρ ^ 2) ^ ((n : ℝ) / 2)

/-- Definitional unfolding of `claimedGeneralizationLowerBound`. -/
theorem claimedGeneralizationLowerBound_def (n : ℕ) (ρ : ℝ) :
    claimedGeneralizationLowerBound n ρ =
      (2 * Real.pi * Real.exp 1) ^ (((n : ℝ) - 2) / 2) * (1 - ρ ^ 2) ^ ((n : ℝ) / 2) :=
  rfl

private lemma claimedGeneralizationLowerBound_eq_base_pow {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    claimedGeneralizationLowerBound n ρ =
      (2 * Real.pi * Real.exp 1)⁻¹ * (Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2))) ^ n := by
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hprod : 0 < 2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2) := mul_pos hc h1ρ
  rw [claimedGeneralizationLowerBound_def]
  have h1 : (2 * Real.pi * Real.exp 1) ^ (((n : ℝ) - 2) / 2) =
      (2 * Real.pi * Real.exp 1)⁻¹ * (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) := by
    rw [show ((n : ℝ) - 2) / 2 = -1 + (n : ℝ) / 2 by ring, Real.rpow_add hc, Real.rpow_neg_one]
  have h2 : (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) * (1 - ρ ^ 2) ^ ((n : ℝ) / 2) =
      (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2)) ^ ((n : ℝ) / 2) :=
    (Real.mul_rpow hc.le h1ρ.le).symm
  have h3 : (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2)) ^ ((n : ℝ) / 2) =
      (Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2))) ^ n := by
    rw [show (n : ℝ) / 2 = (1 / 2 : ℝ) * n by ring, Real.rpow_mul hprod.le,
      ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  rw [h1, mul_assoc, h2, h3]

private lemma two_pi_exp_gt_twelve : 12 < 2 * Real.pi * Real.exp 1 := by
  have hpi := Real.pi_gt_three
  have hexp := Real.exp_one_gt_two
  nlinarith

/-- **Asymptotic trichotomy, subcritical regime (`\label{Eq:Asymptotic}`)**:
if `0 < ρ < √(1 - (2πe)⁻¹)`, then `b(n, ρ) → +∞` as `n → ∞`. -/
theorem tendsto_claimedGeneralizationLowerBound_atTop {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹)) :
    Filter.Tendsto (fun n ↦ claimedGeneralizationLowerBound n ρ) Filter.atTop Filter.atTop := by
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hlt1 : 1 - (2 * Real.pi * Real.exp 1)⁻¹ < 1 := by linarith [inv_pos.mpr hc]
  have hρ_lt1 : ρ < 1 := hρ1.trans_le (Real.sqrt_le_one.mpr hlt1.le)
  have hρ_Ioo : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ_lt1⟩
  have hnonneg : 0 ≤ 1 - (2 * Real.pi * Real.exp 1)⁻¹ := by
    have h12 := two_pi_exp_gt_twelve
    have hinv_le : (2 * Real.pi * Real.exp 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hsq_lt : ρ ^ 2 < 1 - (2 * Real.pi * Real.exp 1)⁻¹ := by
    calc ρ ^ 2 < (Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹)) ^ 2 :=
          sq_lt_sq' (by linarith) hρ1
      _ = 1 - (2 * Real.pi * Real.exp 1)⁻¹ := Real.sq_sqrt hnonneg
  have hbase_gt : 1 < Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hinv : (2 * Real.pi * Real.exp 1) * (2 * Real.pi * Real.exp 1)⁻¹ = 1 :=
      mul_inv_cancel₀ hc.ne'
    nlinarith [hc, hsq_lt, hinv]
  simp_rw [claimedGeneralizationLowerBound_eq_base_pow hρ_Ioo]
  have hpow := (tendsto_rpow_atTop_of_base_gt_one _ hbase_gt).comp tendsto_natCast_atTop_atTop
  have hpow' : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2)) ^ n)
      Filter.atTop Filter.atTop := by
    simpa [Function.comp_def] using hpow
  exact hpow'.const_mul_atTop (inv_pos.mpr hc)

/-- **Asymptotic trichotomy, critical threshold (`\label{Eq:Asymptotic}`)**:
if `ρ = √(1 - (2πe)⁻¹)`, then `b(n, ρ) = (2πe)⁻¹` identically for all `n`. -/
theorem claimedGeneralizationLowerBound_at_threshold {ρ : ℝ}
    (hρ : ρ = Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹)) (n : ℕ) :
    claimedGeneralizationLowerBound n ρ = (2 * Real.pi * Real.exp 1)⁻¹ := by
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hnonneg : 0 ≤ 1 - (2 * Real.pi * Real.exp 1)⁻¹ := by
    have h12 := two_pi_exp_gt_twelve
    have hinv_le : (2 * Real.pi * Real.exp 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hρ_nonneg : 0 ≤ ρ := hρ ▸ Real.sqrt_nonneg _
  have hlt1 : 1 - (2 * Real.pi * Real.exp 1)⁻¹ < 1 := by linarith [inv_pos.mpr hc]
  have hρ_lt1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    simpa using hlt1
  have hρ_Ioo : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ_lt1⟩
  have hbase_eq : Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2)) = 1 := by
    have hsq : ρ ^ 2 = 1 - (2 * Real.pi * Real.exp 1)⁻¹ := by
      rw [hρ, Real.sq_sqrt hnonneg]
    have hprod : 2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2) = 1 := by
      rw [hsq]
      field_simp [hc.ne']
      ring
    rw [hprod, Real.sqrt_one]
  rw [claimedGeneralizationLowerBound_eq_base_pow hρ_Ioo, hbase_eq, one_pow, mul_one]

/-- **Asymptotic trichotomy, critical threshold limit (`\label{Eq:Asymptotic}`)**:
if `ρ = √(1 - (2πe)⁻¹)`, then `b(n, ρ) → (2πe)⁻¹` as `n → ∞`. -/
theorem tendsto_claimedGeneralizationLowerBound_at_threshold {ρ : ℝ}
    (hρ : ρ = Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹)) :
    Filter.Tendsto (fun n ↦ claimedGeneralizationLowerBound n ρ)
      Filter.atTop (nhds (2 * Real.pi * Real.exp 1)⁻¹) := by
  simp_rw [claimedGeneralizationLowerBound_at_threshold hρ]
  exact tendsto_const_nhds

/-- **Asymptotic trichotomy, supercritical regime (`\label{Eq:Asymptotic}`)**:
if `√(1 - (2πe)⁻¹) < ρ < 1`, then `b(n, ρ) → 0` as `n → ∞`. -/
theorem tendsto_claimedGeneralizationLowerBound_zero {ρ : ℝ}
    (hρ0 : Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹) < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n ↦ claimedGeneralizationLowerBound n ρ) Filter.atTop (nhds 0) := by
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hρ_pos : 0 < ρ := (Real.sqrt_nonneg _).trans_lt hρ0
  have hρ_Ioo : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have hnonneg : 0 ≤ 1 - (2 * Real.pi * Real.exp 1)⁻¹ := by
    have h12 := two_pi_exp_gt_twelve
    have hinv_le : (2 * Real.pi * Real.exp 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hsq_gt : 1 - (2 * Real.pi * Real.exp 1)⁻¹ < ρ ^ 2 := by
    calc 1 - (2 * Real.pi * Real.exp 1)⁻¹
        = (Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹)) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ < ρ ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - (2 * Real.pi * Real.exp 1)⁻¹)]) hρ0
  have hbase_nonneg : 0 ≤ Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2)) :=
    Real.sqrt_nonneg _
  have hbase_lt : Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2)) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have hinv : (2 * Real.pi * Real.exp 1) * (2 * Real.pi * Real.exp 1)⁻¹ = 1 :=
      mul_inv_cancel₀ hc.ne'
    nlinarith [hc, hsq_gt, hinv]
  simp_rw [claimedGeneralizationLowerBound_eq_base_pow hρ_Ioo]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt
  simpa using hpow.const_mul (2 * Real.pi * Real.exp 1)⁻¹

/-- **Non-vacuity of the multi-output Gaussian regression data model**: for every dimension `n : ℕ`
and `ρ ∈ (0, 1)`, there exists an explicit probability space `(Ω, P)` and independent standard
Gaussian random vectors `Y, Z : Ω → EuclideanSpace ℝ (Fin n)` satisfying all standing and local
hypotheses of `\label{Defn:RepresentationLearningDataModel}`, `\label{Thm:MIGTinGaussian}`, and
`\label{Cor:GeneralizationLossViaMI}`. -/
theorem nonvacuity_gaussian_regression_model (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable Y ∧ Measurable Z ∧
      HasLaw Y (multivariateGaussian 0 1) P ∧
      HasLaw Z (multivariateGaussian 0 1) P ∧
      IndepFun Y Z P ∧
      ρ ∈ Set.Ioo (0 : ℝ) 1 := by
  let Ω := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let P : Measure Ω :=
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1).prod (multivariateGaussian 0 1)
  have hY_law : HasLaw (Prod.fst : Ω → EuclideanSpace ℝ (Fin n)) (multivariateGaussian 0 1) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hZ_law : HasLaw (Prod.snd : Ω → EuclideanSpace ℝ (Fin n)) (multivariateGaussian 0 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hYZ : IndepFun (Prod.fst : Ω → EuclideanSpace ℝ (Fin n)) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [P]
  exact ⟨Ω, inferInstance, P, inferInstance, Prod.fst, Prod.snd,
    measurable_fst, measurable_snd, hY_law, hZ_law, hYZ, hρ⟩

private lemma refute_cor_generalizationLossViaMI_func_witness :
    ∃ (n : ℕ) (_ : 1 ≤ n) (ρ : ℝ) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z : Ω → EuclideanSpace ℝ (Fin n))
      (yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      Measurable Y ∧ Measurable Z ∧
      HasLaw Y (multivariateGaussian 0 1) P ∧
      HasLaw Z (multivariateGaussian 0 1) P ∧
      IndepFun Y Z P ∧
      Measurable yHat ∧
      MemLp (yHat ∘ fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) 2 P ∧
      ∫ ω, ‖Y ω - yHat (ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω)‖ ^ 2 ∂P <
        claimedGeneralizationLowerBound n ρ := by
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨Ω, _, P, _, Y, Z, hYm, hZm, hY, hZ, hYZ, _⟩ :=
    nonvacuity_gaussian_regression_model 4 hρ
  let X : Ω → EuclideanSpace ℝ (Fin 4) :=
    fun ω ↦ (1 / 2 : ℝ) • Y ω + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) • Z ω
  let yHat : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x ↦ (1 / 2 : ℝ) • x
  have hX_law : P.map X = multivariateGaussian 0 1 := law_X_eq_stdGaussian hρ hY hZ hYZ
  have hX2 : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop : AEMeasurable X P)).mp
      (hX_law ▸ IsGaussian.memLp_two_id)
  have hyHat2 : MemLp (yHat ∘ X) 2 P := hX2.const_smul (1 / 2 : ℝ)
  have hmse : ∫ ω, ‖Y ω - yHat (X ω)‖ ^ 2 ∂P = 3 := by
    have hmmse := gaussian_regression_mmse_attained hρ hY hZ hYZ
    simpa [yHat, X] using hmmse.trans (by norm_num)
  have hbound : 3 < claimedGeneralizationLowerBound 4 (1 / 2) := by
    rw [claimedGeneralizationLowerBound_def]
    have hexp1 : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
    have hexp2 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [hexp1, hexp2, div_self two_ne_zero, Real.rpow_one, Real.rpow_two]
    have hpi := Real.pi_gt_three
    have hexp := Real.exp_one_gt_d9
    nlinarith
  exact ⟨4, by decide, 1 / 2, hρ, Ω, inferInstance, P, inferInstance, Y, Z, yHat,
    hYm, hZm, hY, hZ, hYZ, measurable_const_smul (1 / 2 : ℝ), hyHat2, hmse ▸ hbound⟩

/-- **Refutation of Corollary 1 (restated as Corollary 2 in Appendix A,
`\label{Cor:GeneralizationLossViaMI}`)**:
under ALL standing and local hypotheses of the Gaussian regression data model (`n = 4`,
`ρ = 1/2 ∈ (0, 1)`, independent `Y, Z ~ N(0, I_4)`, `X = ρ • Y + √(1 - ρ²) • Z`) and for BOTH
the Bayes-optimal estimator `Ŷ = ρ • X` and the trivial zero estimator `Ŷ = 0`, the true
population risk strictly violates the claimed lower bound
`b(n, ρ) = (2πe)^{(n-2)/2} (1 - ρ²)^{n/2}`:
`E[‖Y - (1/2)•X‖²] = 3 < (9/8) π e = b(4, 1/2)` and `E[‖Y - 0‖²] = 4 < (9/8) π e = b(4, 1/2)`. -/
theorem refute_cor_generalizationLossViaMI :
    ∃ (n : ℕ) (_ : 1 ≤ n) (ρ : ℝ) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z YHat : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable Y ∧ Measurable Z ∧
      HasLaw Y (multivariateGaussian 0 1) P ∧
      HasLaw Z (multivariateGaussian 0 1) P ∧
      IndepFun Y Z P ∧
      Measurable[MeasurableSpace.comap
        (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) inferInstance] YHat ∧
      MemLp YHat 2 P ∧
      ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P < claimedGeneralizationLowerBound n ρ := by
  obtain ⟨n, hn, ρ, hρ, Ω, hM, P, hP, Y, Z, yHat, hYm, hZm, hY, hZ, hYZ, hyHatm, hyHat2, hlt⟩ :=
    refute_cor_generalizationLossViaMI_func_witness
  exact ⟨n, hn, ρ, hρ, Ω, hM, P, hP, Y, Z,
    yHat ∘ (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω), hYm, hZm, hY, hZ, hYZ,
    hyHatm.comp (Measurable.of_comap_le le_rfl), hyHat2, hlt⟩

/-- **Negated universal form of Corollary 1 (`\label{Cor:GeneralizationLossViaMI}`)**:
the claimed lower bound `claimedGeneralizationLowerBound n ρ ≤ ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P` does
not hold universally over all `n ≥ 1`, `ρ ∈ (0, 1)`, independent `Y, Z ~ N(0, I_n)`, and
`σ(X)`-measurable `L²` estimators `YHat`. -/
theorem not_cor_generalizationLossViaMI :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (ρ : ℝ) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z YHat : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable Y → Measurable Z →
      HasLaw Y (multivariateGaussian 0 1) P →
      HasLaw Z (multivariateGaussian 0 1) P →
      IndepFun Y Z P →
      Measurable[MeasurableSpace.comap
        (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) inferInstance] YHat →
      MemLp YHat 2 P →
      claimedGeneralizationLowerBound n ρ ≤ ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P := by
  intro hall
  obtain ⟨n, hn, ρ, hρ, Ω, hM, P, hP, Y, Z, YHat, hYm, hZm, hY, hZ, hYZ, hYHatm, hYHat2, hlt⟩ :=
    refute_cor_generalizationLossViaMI
  exact not_le_of_gt hlt (hall n hn ρ hρ Ω hM P hP Y Z YHat hYm hZm hY hZ hYZ hYHatm hYHat2)

/-- **Negated universal functional form of Corollary 1 (`\label{Cor:GeneralizationLossViaMI}`)**:
even when quantified explicitly over measurable function estimators
`yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` (`00AISTAT_main.tex:451`) with
`MemLp (yHat ∘ X) 2 P`, the claimed lower bound
`claimedGeneralizationLowerBound n ρ ≤ ∫ ω, ‖Y ω - yHat (X ω)‖ ^ 2 ∂P` fails. -/
theorem not_cor_generalizationLossViaMI_of_func :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (ρ : ℝ) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z : Ω → EuclideanSpace ℝ (Fin n))
      (yHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      Measurable Y → Measurable Z →
      HasLaw Y (multivariateGaussian 0 1) P →
      HasLaw Z (multivariateGaussian 0 1) P →
      IndepFun Y Z P →
      Measurable yHat →
      MemLp (yHat ∘ fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) 2 P →
      claimedGeneralizationLowerBound n ρ ≤
        ∫ ω, ‖Y ω - yHat (ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω)‖ ^ 2 ∂P := by
  intro hall
  obtain ⟨n, hn, ρ, hρ, Ω, hM, P, hP, Y, Z, yHat, hYm, hZm, hY, hZ, hYZ, hyHatm, hyHat2, hlt⟩ :=
    refute_cor_generalizationLossViaMI_func_witness
  exact not_le_of_gt hlt (hall n hn ρ hρ Ω hM P hP Y Z yHat hYm hZm hY hZ hYZ hyHatm hyHat2)

/-- **Refutation of Corollary 1 (restated as Corollary 2 in Appendix A) with trivial constant
estimator `Ŷ = 0`**:
under ALL standing and local hypotheses (`n = 4`, `ρ = 1/2`), even the zero estimator `Ŷ = 0`
has MSE `4 < (9/8) π e = b(4, 1/2)`. -/
theorem refute_cor_generalizationLossViaMI_zero_estimator :
    ∃ (n : ℕ) (_ : 1 ≤ n) (ρ : ℝ) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z YHat : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable Y ∧ Measurable Z ∧
      HasLaw Y (multivariateGaussian 0 1) P ∧
      HasLaw Z (multivariateGaussian 0 1) P ∧
      IndepFun Y Z P ∧
      Measurable[MeasurableSpace.comap
        (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) inferInstance] YHat ∧
      MemLp YHat 2 P ∧
      ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P < claimedGeneralizationLowerBound n ρ := by
  have hρ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨Ω, _, P, _, Y, Z, hYm, hZm, hY, hZ, hYZ, _⟩ :=
    nonvacuity_gaussian_regression_model 4 hρ
  let X : Ω → EuclideanSpace ℝ (Fin 4) :=
    fun ω ↦ (1 / 2 : ℝ) • Y ω + Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) • Z ω
  let YHat : Ω → EuclideanSpace ℝ (Fin 4) := 0
  have hYHat_meas : Measurable[MeasurableSpace.comap X inferInstance] YHat := measurable_const
  have hYHat2 : MemLp YHat 2 P := memLp_const (0 : EuclideanSpace ℝ (Fin 4))
  have hmse : ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P = 4 := by
    have h0 := gaussian_regression_zero_estimator_mse hY
    simpa [YHat] using h0
  have hbound : 4 < claimedGeneralizationLowerBound 4 (1 / 2) := by
    rw [claimedGeneralizationLowerBound_def]
    have hexp1 : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
    have hexp2 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [hexp1, hexp2, div_self two_ne_zero, Real.rpow_one, Real.rpow_two]
    have hpi := Real.pi_gt_three
    have hexp := Real.exp_one_gt_d9
    nlinarith
  exact ⟨4, by decide, 1 / 2, hρ, Ω, inferInstance, P, inferInstance, Y, Z, YHat,
    hYm, hZm, hY, hZ, hYZ, hYHat_meas, hYHat2, hmse ▸ hbound⟩

/-- **1D refutation of Corollary 1 (`\label{Cor:GeneralizationLossViaMI}`)**:
even in dimension `n = 1` (the scalar case where `Lem:FanoIneqContinuous` was applied directly),
for `ρ = 39 / 40 ∈ (0, 1)` and `Ŷ = ρ • X`,
`E[(Y - Ŷ)^2] = 79 / 1600 < √((79 / 1600) / (2πe)) = b(1, 39 / 40)`. -/
theorem refute_cor_generalizationLossViaMI_dim_one :
    ∃ (ρ : ℝ) (_ : ρ ∈ Set.Ioo (0 : ℝ) 1)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z YHat : Ω → EuclideanSpace ℝ (Fin 1)),
      Measurable Y ∧ Measurable Z ∧
      HasLaw Y (multivariateGaussian 0 1) P ∧
      HasLaw Z (multivariateGaussian 0 1) P ∧
      IndepFun Y Z P ∧
      Measurable[MeasurableSpace.comap
        (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) inferInstance] YHat ∧
      MemLp YHat 2 P ∧
      ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P < claimedGeneralizationLowerBound 1 ρ := by
  have hρ : (39 / 40 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨Ω, _, P, _, Y, Z, hYm, hZm, hY, hZ, hYZ, _⟩ :=
    nonvacuity_gaussian_regression_model 1 hρ
  let X : Ω → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ (39 / 40 : ℝ) • Y ω + Real.sqrt (1 - (39 / 40 : ℝ) ^ 2) • Z ω
  let YHat : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ (39 / 40 : ℝ) • X ω
  have hYHat_meas : Measurable[MeasurableSpace.comap X inferInstance] YHat :=
    (measurable_const_smul (39 / 40 : ℝ)).comp (Measurable.of_comap_le le_rfl)
  have hX_law : P.map X = multivariateGaussian 0 1 := law_X_eq_stdGaussian hρ hY hZ hYZ
  have hX2 : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop : AEMeasurable X P)).mp
      (hX_law ▸ IsGaussian.memLp_two_id)
  have hYHat2 : MemLp YHat 2 P := hX2.const_smul (39 / 40 : ℝ)
  have hmse : ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P = 79 / 1600 := by
    have hmmse := gaussian_regression_mmse_attained hρ hY hZ hYZ
    simpa [YHat, X] using hmmse.trans (by norm_num)
  have hbound : (79 / 1600 : ℝ) < claimedGeneralizationLowerBound 1 (39 / 40) := by
    rw [claimedGeneralizationLowerBound_def]
    have h1 : (((1 : ℕ) : ℝ) - 2) / 2 = -(1 / 2 : ℝ) := by norm_num
    have h2 : (((1 : ℕ) : ℝ) / 2) = 1 / 2 := by norm_num
    have h3 : (1 : ℝ) - (39 / 40 : ℝ) ^ 2 = 79 / 1600 := by norm_num
    rw [h1, h2, h3]
    have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    rw [Real.rpow_neg hc.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hprod_lt : 2 * Real.pi * Real.exp 1 * (79 / 1600 : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hsqrt_lt : Real.sqrt (2 * Real.pi * Real.exp 1 * (79 / 1600 : ℝ)) < 1 :=
      (Real.sqrt_lt' one_pos).mpr (by simpa using hprod_lt)
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1 * (79 / 1600 : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hdiv_gt : (79 / 1600 : ℝ) < (79 / 1600 : ℝ) /
        Real.sqrt (2 * Real.pi * Real.exp 1 * (79 / 1600 : ℝ)) := by
      rw [lt_div_iff₀ hsqrt_pos]
      nlinarith
    have hrw : (Real.sqrt (2 * Real.pi * Real.exp 1))⁻¹ * Real.sqrt (79 / 1600) =
        (79 / 1600 : ℝ) / Real.sqrt (2 * Real.pi * Real.exp 1 * (79 / 1600 : ℝ)) := by
      rw [Real.sqrt_mul hc.le]
      have hsq : Real.sqrt (79 / 1600) * Real.sqrt (79 / 1600) = 79 / 1600 :=
        Real.mul_self_sqrt (by norm_num)
      field_simp [hc.ne']
      linarith
    exact hrw ▸ hdiv_gt
  exact ⟨39 / 40, hρ, Ω, inferInstance, P, inferInstance, Y, Z, YHat,
    hYm, hZm, hY, hZ, hYZ, hYHat_meas, hYHat2, hmse ▸ hbound⟩

/-- **Systematic high-dimensional refutation across ALL subcritical correlations**:
for EVERY `ρ ∈ (0, √(1 - (2πe)⁻¹))`, there exists dimension `n ≥ 1` such that on the genuine
`n`-dimensional Gaussian data model, the Bayes-optimal estimator `Ŷ = ρ • X` strictly violates
Corollary 1's bound `b(n, ρ)` (because `n * (1 - ρ²)` grows linearly in `n` while `b(n, ρ)` grows
exponentially). -/
theorem refute_cor_generalizationLossViaMI_all_subcritical {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹))) :
    ∃ (n : ℕ) (_ : 1 ≤ n)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Z YHat : Ω → EuclideanSpace ℝ (Fin n)),
      Measurable Y ∧ Measurable Z ∧
      HasLaw Y (multivariateGaussian 0 1) P ∧
      HasLaw Z (multivariateGaussian 0 1) P ∧
      IndepFun Y Z P ∧
      Measurable[MeasurableSpace.comap
        (fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω) inferInstance] YHat ∧
      MemLp YHat 2 P ∧
      ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P < claimedGeneralizationLowerBound n ρ := by
  have hc : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hlt1 : 1 - (2 * Real.pi * Real.exp 1)⁻¹ < 1 := by linarith [inv_pos.mpr hc]
  have hρ_lt1 : ρ < 1 := hρ.2.trans_le (Real.sqrt_le_one.mpr hlt1.le)
  have hρ_Ioo : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ.1, hρ_lt1⟩
  have hρ_Ioo' : ρ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ_lt1⟩
  have hnonneg : 0 ≤ 1 - (2 * Real.pi * Real.exp 1)⁻¹ := by
    have h12 := two_pi_exp_gt_twelve
    have hinv_le : (2 * Real.pi * Real.exp 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hsq_lt : ρ ^ 2 < 1 - (2 * Real.pi * Real.exp 1)⁻¹ := by
    have h0 : 0 ≤ ρ := hρ.1.le
    calc ρ ^ 2 < (Real.sqrt (1 - (2 * Real.pi * Real.exp 1)⁻¹)) ^ 2 := by
          nlinarith [h0, hρ.2, Real.sqrt_nonneg (1 - (2 * Real.pi * Real.exp 1)⁻¹)]
      _ = 1 - (2 * Real.pi * Real.exp 1)⁻¹ := Real.sq_sqrt hnonneg
  let B : ℝ := Real.sqrt (2 * Real.pi * Real.exp 1 * (1 - ρ ^ 2))
  have hB_gt : 1 < B := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hinv : (2 * Real.pi * Real.exp 1) * (2 * Real.pi * Real.exp 1)⁻¹ = 1 :=
      mul_inv_cancel₀ hc.ne'
    nlinarith [hc, hsq_lt, hinv]
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt
  have htend_div : Filter.Tendsto (fun n : ℕ ↦ B ^ n / (n : ℝ)) Filter.atTop Filter.atTop := by
    have hexp := (tendsto_exp_mul_div_rpow_atTop 1 (Real.log B) hlogB_pos).comp
      tendsto_natCast_atTop_atTop
    have heq : (fun x : ℝ ↦ Real.exp (Real.log B * x) / x ^ (1 : ℝ)) ∘ (Nat.cast : ℕ → ℝ) =
        fun n : ℕ ↦ B ^ n / (n : ℝ) := by
      funext n
      simp only [Function.comp_apply, Real.rpow_one]
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hB_gt)]
    exact heq ▸ hexp
  have htend_ratio : Filter.Tendsto (fun n : ℕ ↦ claimedGeneralizationLowerBound n ρ / (n : ℝ))
      Filter.atTop Filter.atTop := by
    have hrew : (fun n : ℕ ↦ claimedGeneralizationLowerBound n ρ / (n : ℝ)) =
        fun n : ℕ ↦ (B ^ n / (n : ℝ)) * (2 * Real.pi * Real.exp 1)⁻¹ := by
      funext n
      rw [claimedGeneralizationLowerBound_eq_base_pow hρ_Ioo']
      dsimp [B]
      ring
    rw [hrew]
    exact htend_div.atTop_mul_const (inv_pos.mpr hc)
  obtain ⟨N, hN⟩ := (htend_ratio.eventually_gt_atTop (1 - ρ ^ 2)).exists_forall_of_atTop
  let n : ℕ := max N 1
  have hn_ge_N : N ≤ n := le_max_left N 1
  have hn_ge_one : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_ge_one
  have hratio_gt : 1 - ρ ^ 2 < claimedGeneralizationLowerBound n ρ / (n : ℝ) := hN n hn_ge_N
  have hbound : (n : ℝ) * (1 - ρ ^ 2) < claimedGeneralizationLowerBound n ρ := by
    rw [lt_div_iff₀ hn_pos] at hratio_gt
    linarith
  obtain ⟨Ω, _, P, _, Y, Z, hYm, hZm, hY, hZ, hYZ, _⟩ :=
    nonvacuity_gaussian_regression_model n hρ_Ioo
  let X : Ω → EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ ρ • Y ω + Real.sqrt (1 - ρ ^ 2) • Z ω
  let YHat : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ρ • X ω
  have hYHat_meas : Measurable[MeasurableSpace.comap X inferInstance] YHat :=
    (measurable_const_smul ρ).comp (Measurable.of_comap_le le_rfl)
  have hX_law : P.map X = multivariateGaussian 0 1 := law_X_eq_stdGaussian hρ_Ioo hY hZ hYZ
  have hX2 : MemLp X 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop : AEMeasurable X P)).mp
      (hX_law ▸ IsGaussian.memLp_two_id)
  have hYHat2 : MemLp YHat 2 P := hX2.const_smul ρ
  have hmse : ∫ ω, ‖Y ω - YHat ω‖ ^ 2 ∂P = (n : ℝ) * (1 - ρ ^ 2) :=
    gaussian_regression_mmse_attained hρ_Ioo hY hZ hYZ
  exact ⟨n, hn_ge_one, Ω, inferInstance, P, inferInstance, Y, Z, YHat,
    hYm, hZm, hY, hZ, hYZ, hYHat_meas, hYHat2, hmse ▸ hbound⟩

end CorollaryRefutation

end Papers.arxiv_2211_12685
