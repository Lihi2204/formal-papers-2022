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

public import Papers.arxiv_2205_13445.GaussianMI

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Mutual Information Divergence: Bias–Variance and KL Divergence Decompositions

This module formalizes Section 3.3 and Appendices A.2–A.3 of Kim, Kim, Lee, Yoo, and Lee
(*Mutual Information Divergence: A Unified Metric for Multimodal Generative Models*,
`arXiv:2205.13445v1`), together with a non-degenerate correlated Gaussian non-vacuity witness.

## Main declarations

* `Papers.arxiv_2205_13445.gaussianMID`,
  `Papers.arxiv_2205_13445.gaussianMID_eq_mutualInfo_add_half_integral`,
  `Papers.arxiv_2205_13445.empiricalGaussianMID`: population and empirical Mutual Information
  Divergence (MID) defined as the expectation of `gaussianPMI` over evaluating samples.
* `Papers.arxiv_2205_13445.integral_mahalanobisSq_eq_bias_variance`,
  `Papers.arxiv_2205_13445.empirical_mahalanobisSq_eq_bias_variance`,
  `Papers.arxiv_2205_13445.integral_mahalanobisSq_eq_card_of_same_moments`: population and
  finite-sample matrix-trace bias–variance decompositions of the expected squared Mahalanobis
  distance (`3_method.tex`, Equation 6; `appendix.tex`, Appendix A.2, Equations 16–22).
* `Papers.arxiv_2205_13445.toReal_klDiv_multivariateGaussian_paper_form`,
  `Papers.arxiv_2205_13445.gaussianMID_eq_klDiv_general`,
  `Papers.arxiv_2205_13445.gaussianMID_eq_klDiv_same_condition`,
  `Papers.arxiv_2205_13445.gaussianMID_self_eq_gaussianMutualInfo`: Duchi's Gaussian KL
  formula and the exact decomposition of `gaussianMID` into evaluation mutual information plus
  marginal and joint Gaussian KL divergences (`3_method.tex`, Equation 7; `appendix.tex`,
  Appendix A.3, unnumbered Duchi KL formula & Equations 23–25).
* `Papers.arxiv_2205_13445.nonvacuity_correlated_bivariate_mid`: joint satisfiability witness on
  a non-degenerate correlated bivariate normal distribution on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`.

## Source correspondence

* Section 3.3 (`3_method.tex:43-82`, Equations 5–7): `gaussianMID`,
  `gaussianMID_eq_mutualInfo_add_half_integral`, `integral_mahalanobisSq_eq_bias_variance`,
  `integral_mahalanobisSq_eq_card_of_same_moments`, `gaussianMID_eq_klDiv_same_condition`,
  `gaussianMID_self_eq_gaussianMutualInfo`.
* Appendix A.2 (`appendix.tex:54-71`, Equations 16–22): `integral_mahalanobisSq_eq_bias_variance`,
  `empirical_mahalanobisSq_eq_bias_variance`.
* Appendix A.3 (`appendix.tex:73-96`, unnumbered Duchi KL formula & Equations 23–25):
  `toReal_klDiv_multivariateGaussian_paper_form`, `gaussianMID_eq_klDiv_general`,
  `gaussianMID_eq_klDiv_same_condition`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2205_13445

section MIDDefinitions

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Population Mutual Information Divergence (MID): expectation of `gaussianPMI` with respect to
an evaluation probability measure `Q` on `EuclideanSpace ℝ (ι ⊕ κ)` (`3_method.tex`, Equation 5). -/
def gaussianMID (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (Q : Measure (EuclideanSpace ℝ (ι ⊕ κ))) : ℝ :=
  ∫ z, gaussianPMI μx Sx μy Sy μz Sz z ∂Q

theorem gaussianMID_def (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (Q : Measure (EuclideanSpace ℝ (ι ⊕ κ))) :
    gaussianMID μx Sx μy Sy μz Sz Q = ∫ z, gaussianPMI μx Sx μy Sy μz Sz z ∂Q := by
  unfold gaussianMID
  rfl

private def projFstCLM : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    EuclideanSpace.sumEquivProd.toContinuousLinearMap

private def projSndCLM : EuclideanSpace ℝ (ι ⊕ κ) →L[ℝ] EuclideanSpace ℝ κ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)).comp
    EuclideanSpace.sumEquivProd.toContinuousLinearMap

omit [DecidableEq κ] in
private lemma integrable_mahalanobisSq_projFst {Q : Measure (EuclideanSpace ℝ (ι ⊕ κ))}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q)
    (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1) Q := by
  have hlin0 : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ projFstCLM z) 2 Q :=
    hQ.of_le_mul projFstCLM.continuous.aestronglyMeasurable
      (.of_forall fun z ↦ projFstCLM.le_opNorm z)
  have hlin : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ projFstCLM z - μx) 2 Q :=
    hlin0.sub (memLp_const μx)
  have hint : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      ⟪projFstCLM z - μx, Sx⁻¹.toEuclideanLin (projFstCLM z - μx)⟫) Q := by
    simpa only [real_inner_comm] using hlin.integrable_inner_toEuclideanLin Sx⁻¹
  have hfun : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1) =
      fun z ↦ ⟪projFstCLM z - μx, Sx⁻¹.toEuclideanLin (projFstCLM z - μx)⟫ := by
    ext z
    simp only [mahalanobisSq_def]
    rfl
  rw [hfun]
  exact hint

omit [DecidableEq ι] in
private lemma integrable_mahalanobisSq_projSnd {Q : Measure (EuclideanSpace ℝ (ι ⊕ κ))}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ) :
    Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2) Q := by
  have hlin0 : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ projSndCLM z) 2 Q :=
    hQ.of_le_mul projSndCLM.continuous.aestronglyMeasurable
      (.of_forall fun z ↦ projSndCLM.le_opNorm z)
  have hlin : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ projSndCLM z - μy) 2 Q :=
    hlin0.sub (memLp_const μy)
  have hint : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      ⟪projSndCLM z - μy, Sy⁻¹.toEuclideanLin (projSndCLM z - μy)⟫) Q := by
    simpa only [real_inner_comm] using hlin.integrable_inner_toEuclideanLin Sy⁻¹
  have hfun : (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
      mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2) =
      fun z ↦ ⟪projSndCLM z - μy, Sy⁻¹.toEuclideanLin (projSndCLM z - μy)⟫ := by
    ext z
    simp only [mahalanobisSq_def]
    rfl
  rw [hfun]
  exact hint

/-- Decomposition of `gaussianMID` into reference mutual information plus half the expected
squared Mahalanobis distance discrepancy (`3_method.tex`, Equation 5). -/
theorem gaussianMID_eq_mutualInfo_add_half_integral
    (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    {Q : Measure (EuclideanSpace ℝ (ι ⊕ κ))} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q) :
    gaussianMID μx Sx μy Sy μz Sz Q =
      gaussianMutualInfo Sx Sy Sz +
        (1 / 2 : ℝ) * ∫ z, (mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1 +
          mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2 -
          mahalanobisSq μz Sz z) ∂Q := by
  have h1 := integrable_mahalanobisSq_projFst hQ μx Sx
  have h2 := integrable_mahalanobisSq_projSnd hQ μy Sy
  have h3 : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ mahalanobisSq μz Sz z) Q := by
    simpa only [mahalanobisSq_def] using
      integrable_inner_toEuclideanLin_sub_of_memLp_two hQ Sz⁻¹ μz
  rw [gaussianMID_def]
  simp only [gaussianPMI_def]
  rw [integral_add
      (f := fun _ ↦ gaussianMutualInfo Sx Sy Sz)
      (g := fun z ↦ (1 / 2 : ℝ) * (mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1 +
        mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2 - mahalanobisSq μz Sz z))
      (integrable_const _) (((h1.add h2).sub h3).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-- Empirical Mutual Information Divergence over `N` evaluating sample pairs `z_hat : Fin N → _`
(`3_method.tex`, Equation 5 & Line 81). -/
def empiricalGaussianMID {N : ℕ}
    (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (z_hat : Fin N → EuclideanSpace ℝ (ι ⊕ κ)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, gaussianPMI μx Sx μy Sy μz Sz (z_hat i)

theorem empiricalGaussianMID_def {N : ℕ}
    (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (z_hat : Fin N → EuclideanSpace ℝ (ι ⊕ κ)) :
    empiricalGaussianMID μx Sx μy Sy μz Sz z_hat =
      (N : ℝ)⁻¹ * ∑ i : Fin N, gaussianPMI μx Sx μy Sy μz Sz (z_hat i) := by
  unfold empiricalGaussianMID
  rfl

/-- Expansion of `empiricalGaussianMID` for `0 < N` into `gaussianMutualInfo` plus half the
sample-average Mahalanobis distance discrepancy. -/
theorem empiricalGaussianMID_eq_mutualInfo_add_half_avg {N : ℕ} (hN : 0 < N)
    (μx : EuclideanSpace ℝ ι) (Sx : Matrix ι ι ℝ)
    (μy : EuclideanSpace ℝ κ) (Sy : Matrix κ κ ℝ)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) (Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)
    (z_hat : Fin N → EuclideanSpace ℝ (ι ⊕ κ)) :
    empiricalGaussianMID μx Sx μy Sy μz Sz z_hat =
      gaussianMutualInfo Sx Sy Sz +
        (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
          (mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd (z_hat i)).1 +
            mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd (z_hat i)).2 -
            mahalanobisSq μz Sz (z_hat i))) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalGaussianMID_def]
  simp only [gaussianPMI_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_add, inv_mul_cancel_left₀ hN_ne]
  ring

end MIDDefinitions

section BiasVarianceDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bias–variance decomposition of the expected squared Mahalanobis distance** (`3_method.tex`,
Equation 6; `appendix.tex`, Appendix A.2, Equation 22): for any
square-integrable Borel probability measure `Q` on `EuclideanSpace ℝ ι` with mean `μ_hat` and
covariance `S_hat = TauCeti.covMatrix Q`, and any positive-definite reference covariance `Sx`,
`∫ x, mahalanobisSq μx Sx x ∂Q = ⟪μ_hat - μx, Sx⁻¹ (μ_hat - μx)⟫ + tr(Sx⁻¹ (S_hat - Sx)) + D`. -/
theorem integral_mahalanobisSq_eq_bias_variance {Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q)
    (μx : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) :
    ∫ x, mahalanobisSq μx Sx x ∂Q =
      ⟪(∫ y, y ∂Q) - μx, Sx⁻¹.toEuclideanLin ((∫ y, y ∂Q) - μx)⟫ +
        (Sx⁻¹ * (TauCeti.covMatrix Q - Sx)).trace + (Fintype.card ι : ℝ) := by
  have hinv : Sx⁻¹ * Sx = 1 :=
    Matrix.nonsing_inv_mul Sx (isUnit_iff_ne_zero.mpr hSx.det_pos.ne')
  have htr_sub : (Sx⁻¹ * (TauCeti.covMatrix Q - Sx)).trace =
      (Sx⁻¹ * TauCeti.covMatrix Q).trace - (Fintype.card ι : ℝ) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hinv, Matrix.trace_one]
  simp only [mahalanobisSq_def]
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add hQ hSx.inv.isHermitian μx, htr_sub]
  ring

/-- **Finite-sample matrix-trace bias–variance decomposition** (`appendix.tex`,
Appendix A.2, Equations 16–22): for `N > 0` evaluation vectors
`x_hat : Fin N → EuclideanSpace ℝ ι` with sample mean `μ_hat = N⁻¹ • ∑ k, x_hat k` and sample
covariance `S_hat = N⁻¹ • ∑ k, Matrix.vecMulVec (x_hat k - μ_hat) (x_hat k - μ_hat)`,
`N⁻¹ * ∑ k, mahalanobisSq μx Sx (x_hat k) = ⟪μ_hat - μx, Sx⁻¹ (μ_hat - μx)⟫ +
tr(Sx⁻¹ (S_hat - Sx)) + D`. -/
theorem empirical_mahalanobisSq_eq_bias_variance {N : ℕ} (hN : 0 < N)
    (x_hat : Fin N → EuclideanSpace ℝ ι)
    (μx : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef) :
    let μ_hat : EuclideanSpace ℝ ι := (N : ℝ)⁻¹ • ∑ k : Fin N, x_hat k
    let S_hat : Matrix ι ι ℝ :=
      (N : ℝ)⁻¹ • ∑ k : Fin N, Matrix.vecMulVec (x_hat k - μ_hat).ofLp (x_hat k - μ_hat).ofLp
    (N : ℝ)⁻¹ * ∑ k : Fin N, mahalanobisSq μx Sx (x_hat k) =
      ⟪μ_hat - μx, Sx⁻¹.toEuclideanLin (μ_hat - μx)⟫ +
        (Sx⁻¹ * (S_hat - Sx)).trace + (Fintype.card ι : ℝ) := by
  intro μ_hat S_hat
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsym : Sx⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hSx.inv.isHermitian
  have hsum_zero : ∑ k : Fin N, (x_hat k - μ_hat) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [μ_hat]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have hpt : ∀ k : Fin N, mahalanobisSq μx Sx (x_hat k) =
      mahalanobisSq μ_hat Sx (x_hat k) +
        2 * ⟪x_hat k - μ_hat, Sx⁻¹.toEuclideanLin (μ_hat - μx)⟫ +
        ⟪μ_hat - μx, Sx⁻¹.toEuclideanLin (μ_hat - μx)⟫ := by
    intro k
    simp only [mahalanobisSq_def]
    have hx : x_hat k - μx = (x_hat k - μ_hat) + (μ_hat - μx) := by abel
    have hcross : ⟪μ_hat - μx, Sx⁻¹.toEuclideanLin (x_hat k - μ_hat)⟫ =
        ⟪x_hat k - μ_hat, Sx⁻¹.toEuclideanLin (μ_hat - μx)⟫ :=
      (real_inner_comm _ _).trans (hsym (x_hat k - μ_hat) (μ_hat - μx))
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right, hcross]
    ring
  have hcross_sum : ∑ k : Fin N, ⟪x_hat k - μ_hat, Sx⁻¹.toEuclideanLin (μ_hat - μx)⟫ = 0 := by
    have hcomm : (∑ k : Fin N, ⟪x_hat k - μ_hat, Sx⁻¹.toEuclideanLin (μ_hat - μx)⟫) =
        ∑ k : Fin N, ⟪Sx⁻¹.toEuclideanLin (μ_hat - μx), x_hat k - μ_hat⟫ :=
      Finset.sum_congr rfl fun k _ ↦ real_inner_comm _ _
    rw [hcomm, ← inner_sum, hsum_zero, inner_zero_right]
  have hquad_tr : (N : ℝ)⁻¹ * ∑ k : Fin N, mahalanobisSq μ_hat Sx (x_hat k) =
      (Sx⁻¹ * S_hat).trace := by
    have hterm : ∀ k : Fin N, mahalanobisSq μ_hat Sx (x_hat k) =
        (Sx⁻¹ * Matrix.vecMulVec (x_hat k - μ_hat).ofLp (x_hat k - μ_hat).ofLp).trace := by
      intro k
      rw [mahalanobisSq_def, ← Matrix.toEuclideanCLM_apply]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Matrix.toEuclideanCLM_apply_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : Sx⁻¹ j i = Sx⁻¹ i j := by
        simpa using congr_fun (congr_fun hSx.inv.isHermitian i) j
      rw [hij]
      ring
    simp_rw [hterm]
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul]
  have hinv : Sx⁻¹ * Sx = 1 :=
    Matrix.nonsing_inv_mul Sx (isUnit_iff_ne_zero.mpr hSx.det_pos.ne')
  have htr_sub : (Sx⁻¹ * (S_hat - Sx)).trace = (Sx⁻¹ * S_hat).trace - (Fintype.card ι : ℝ) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hinv, Matrix.trace_one]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcross_sum, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add, hquad_tr, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul, htr_sub]
  ring

/-- When the evaluation distribution `Q` has the same first two moments `(μx, Sx)` as the
reference distribution, the expected squared Mahalanobis distance equals the dimension
`Fintype.card ι` (`3_method.tex`, Line 64). -/
theorem integral_mahalanobisSq_eq_card_of_same_moments {Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q)
    {μx : EuclideanSpace ℝ ι} {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef)
    (hmean : ∫ y, y ∂Q = μx) (hcov : TauCeti.covMatrix Q = Sx) :
    ∫ y, mahalanobisSq μx Sx y ∂Q = (Fintype.card ι : ℝ) := by
  rw [integral_mahalanobisSq_eq_bias_variance hQ μx hSx, hmean, hcov, sub_self, sub_self,
    Matrix.mul_zero, Matrix.trace_zero, map_zero, inner_zero_right, zero_add, zero_add]

end BiasVarianceDecomposition

section KLDivergenceRelation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Duchi's closed-form formula for the Kullback–Leibler divergence between two nondegenerate
multivariate normal distributions (`appendix.tex`, Appendix A.3, unnumbered Duchi KL formula). -/
theorem toReal_klDiv_multivariateGaussian_paper_form
    (μ₀ μ₁ : EuclideanSpace ℝ ι) {S₀ S₁ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hS₁ : S₁.PosDef) :
    (klDiv (multivariateGaussian μ₀ S₀) (multivariateGaussian μ₁ S₁)).toReal =
      (1 / 2 : ℝ) * ((S₁⁻¹ * (S₀ - S₁)).trace +
        ⟪μ₁ - μ₀, S₁⁻¹.toEuclideanLin (μ₁ - μ₀)⟫ + Real.log (S₁.det / S₀.det)) := by
  have hinv : S₁⁻¹ * S₁ = 1 :=
    Matrix.nonsing_inv_mul S₁ (isUnit_iff_ne_zero.mpr hS₁.det_pos.ne')
  have htr : (S₁⁻¹ * (S₀ - S₁)).trace = (S₁⁻¹ * S₀).trace - (Fintype.card ι : ℝ) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hinv, Matrix.trace_one]
  rw [toReal_klDiv_multivariateGaussian μ₀ μ₁ hS₀ hS₁, htr]
  ring

private lemma half_integral_mahalanobisSq_eq_klDiv_add_half_log_det
    {Q : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {S_hat : Matrix ι ι ℝ} (hS_hat : S_hat.PosDef) (hcov : TauCeti.covMatrix Q = S_hat) :
    let μ_hat := ∫ x, x ∂Q
    (1 / 2 : ℝ) * (∫ x, mahalanobisSq μ S x ∂Q) =
      (klDiv (multivariateGaussian μ_hat S_hat) (multivariateGaussian μ S)).toReal +
        (1 / 2 : ℝ) * (Fintype.card ι : ℝ) - (1 / 2 : ℝ) * Real.log (S.det / S_hat.det) := by
  intro μ_hat
  have hsym : S⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.inv.isHermitian
  have hquad_symm : ⟪μ - μ_hat, S⁻¹.toEuclideanLin (μ - μ_hat)⟫ =
      ⟪μ_hat - μ, S⁻¹.toEuclideanLin (μ_hat - μ)⟫ := by
    have hneg : μ - μ_hat = -(μ_hat - μ) := by abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  rw [integral_mahalanobisSq_eq_bias_variance hQ μ hS, hcov,
    toReal_klDiv_multivariateGaussian_paper_form μ_hat μ hS_hat hS, hquad_symm]
  dsimp only [μ_hat]
  ring

/-- **KL divergence identity for Mutual Information Divergence** (`appendix.tex`,
Appendix A.3, Equations 23–24): for any square-integrable evaluation
probability measure `Q` on `EuclideanSpace ℝ (ι ⊕ κ)` whose marginal and joint covariances
`Sx_hat`, `Sy_hat`, `Sz_hat` are positive definite,
`MID = I(X_hat; Y_hat) + D_KL(p(x_hat) ‖ p(x)) + D_KL(p(y_hat) ‖ p(y)) - D_KL(p(z_hat) ‖ p(z))`. -/
theorem gaussianMID_eq_klDiv_general
    (μx : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef)
    (μy : EuclideanSpace ℝ κ) {Sy : Matrix κ κ ℝ} (hSy : Sy.PosDef)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hSz : Sz.PosDef)
    {Q : Measure (EuclideanSpace ℝ (ι ⊕ κ))} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q)
    {Sx_hat : Matrix ι ι ℝ} (hSx_hat : Sx_hat.PosDef)
    {Sy_hat : Matrix κ κ ℝ} (hSy_hat : Sy_hat.PosDef)
    {Sz_hat : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hSz_hat : Sz_hat.PosDef)
    (hcovX : TauCeti.covMatrix (Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1)) = Sx_hat)
    (hcovY : TauCeti.covMatrix (Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2)) = Sy_hat)
    (hcovZ : TauCeti.covMatrix Q = Sz_hat) :
    let μx_hat := ∫ x, x ∂(Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1))
    let μy_hat := ∫ y, y ∂(Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2))
    let μz_hat := ∫ z, z ∂Q
    gaussianMID μx Sx μy Sy μz Sz Q =
      gaussianMutualInfo Sx_hat Sy_hat Sz_hat +
        (klDiv (multivariateGaussian μx_hat Sx_hat) (multivariateGaussian μx Sx)).toReal +
        (klDiv (multivariateGaussian μy_hat Sy_hat) (multivariateGaussian μy Sy)).toReal -
        (klDiv (multivariateGaussian μz_hat Sz_hat) (multivariateGaussian μz Sz)).toReal := by
  intro μx_hat μy_hat μz_hat
  let Qx := Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
  let Qy := Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2)
  have hmeasX :
      Measurable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).1) :=
    projFstCLM.continuous.measurable
  have hmeasY :
      Measurable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd z).2) :=
    projSndCLM.continuous.measurable
  have : IsProbabilityMeasure Qx :=
    ⟨by rw [Measure.map_apply hmeasX .univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure Qy :=
    ⟨by rw [Measure.map_apply hmeasY .univ, Set.preimage_univ, measure_univ]⟩
  have hQx : MemLp id 2 Qx := by
    have hcomp : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ projFstCLM z) 2 Q :=
      hQ.of_le_mul projFstCLM.continuous.aestronglyMeasurable
        (.of_forall fun z ↦ projFstCLM.le_opNorm z)
    exact (memLp_map_measure_iff (aestronglyMeasurable_id) hmeasX.aemeasurable).mpr hcomp
  have hQy : MemLp id 2 Qy := by
    have hcomp : MemLp (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ projSndCLM z) 2 Q :=
      hQ.of_le_mul projSndCLM.continuous.aestronglyMeasurable
        (.of_forall fun z ↦ projSndCLM.le_opNorm z)
    exact (memLp_map_measure_iff (aestronglyMeasurable_id) hmeasY.aemeasurable).mpr hcomp
  have h1 := integrable_mahalanobisSq_projFst hQ μx Sx
  have h2 := integrable_mahalanobisSq_projSnd hQ μy Sy
  have h3 : Integrable (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ mahalanobisSq μz Sz z) Q := by
    simpa only [mahalanobisSq_def] using
      integrable_inner_toEuclideanLin_sub_of_memLp_two hQ Sz⁻¹ μz
  have hintX : ∫ z, mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1 ∂Q =
      ∫ x, mahalanobisSq μx Sx x ∂Qx := by
    have hm : AEStronglyMeasurable (fun x ↦ mahalanobisSq μx Sx x) Qx :=
      Continuous.aestronglyMeasurable (by simp only [mahalanobisSq_def]; fun_prop)
    exact (integral_map hmeasX.aemeasurable hm).symm
  have hintY : ∫ z, mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2 ∂Q =
      ∫ y, mahalanobisSq μy Sy y ∂Qy := by
    have hm : AEStronglyMeasurable (fun y ↦ mahalanobisSq μy Sy y) Qy :=
      Continuous.aestronglyMeasurable (by simp only [mahalanobisSq_def]; fun_prop)
    exact (integral_map hmeasY.aemeasurable hm).symm
  have hklX := half_integral_mahalanobisSq_eq_klDiv_add_half_log_det hQx μx hSx hSx_hat hcovX
  have hklY := half_integral_mahalanobisSq_eq_klDiv_add_half_log_det hQy μy hSy hSy_hat hcovY
  have hklZ := half_integral_mahalanobisSq_eq_klDiv_add_half_log_det hQ μz hSz hSz_hat hcovZ
  have hlogX : Real.log (Sx.det / Sx_hat.det) = Real.log Sx.det - Real.log Sx_hat.det :=
    Real.log_div hSx.det_pos.ne' hSx_hat.det_pos.ne'
  have hlogY : Real.log (Sy.det / Sy_hat.det) = Real.log Sy.det - Real.log Sy_hat.det :=
    Real.log_div hSy.det_pos.ne' hSy_hat.det_pos.ne'
  have hlogZ : Real.log (Sz.det / Sz_hat.det) = Real.log Sz.det - Real.log Sz_hat.det :=
    Real.log_div hSz.det_pos.ne' hSz_hat.det_pos.ne'
  have hmi_ref : gaussianMutualInfo Sx Sy Sz =
      (1 / 2 : ℝ) * (Real.log Sx.det + Real.log Sy.det - Real.log Sz.det) := by
    rw [gaussianMutualInfo_def, Real.log_div (mul_pos hSx.det_pos hSy.det_pos).ne' hSz.det_pos.ne',
      Real.log_mul hSx.det_pos.ne' hSy.det_pos.ne']
  have hmi_eval : gaussianMutualInfo Sx_hat Sy_hat Sz_hat =
      (1 / 2 : ℝ) * (Real.log Sx_hat.det + Real.log Sy_hat.det - Real.log Sz_hat.det) := by
    rw [gaussianMutualInfo_def,
      Real.log_div (mul_pos hSx_hat.det_pos hSy_hat.det_pos).ne' hSz_hat.det_pos.ne',
      Real.log_mul hSx_hat.det_pos.ne' hSy_hat.det_pos.ne']
  rw [gaussianMID_eq_mutualInfo_add_half_integral μx Sx μy Sy μz Sz hQ,
    integral_sub
      (f := fun z ↦ mahalanobisSq μx Sx (EuclideanSpace.sumEquivProd z).1 +
        mahalanobisSq μy Sy (EuclideanSpace.sumEquivProd z).2)
      (g := fun z ↦ mahalanobisSq μz Sz z)
      (h1.add h2) h3,
    integral_add h1 h2, hintX, hintY, mul_sub, mul_add]
  dsimp only [Qx, Qy] at hklX hklY
  rw [hklX, hklY, hklZ, hlogX, hlogY, hlogZ, hmi_ref, hmi_eval]
  dsimp only [μx_hat, μy_hat, μz_hat]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

/-- **Specialized KL divergence identity when the condition distribution is shared**
(`3_method.tex`, Equation 7; `appendix.tex`, Appendix A.3, Equation 25): when
`(μy_hat, Sy_hat) = (μy, Sy)`, the condition KL term `D_KL(p(y_hat) ‖ p(y))` vanishes, yielding
`MID = I(X_hat; Y_hat) + D_KL(p(x_hat) ‖ p(x)) - D_KL(p(z_hat) ‖ p(z))`. -/
theorem gaussianMID_eq_klDiv_same_condition
    (μx : EuclideanSpace ℝ ι) {Sx : Matrix ι ι ℝ} (hSx : Sx.PosDef)
    (μy : EuclideanSpace ℝ κ) {Sy : Matrix κ κ ℝ} (hSy : Sy.PosDef)
    (μz : EuclideanSpace ℝ (ι ⊕ κ)) {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hSz : Sz.PosDef)
    {Q : Measure (EuclideanSpace ℝ (ι ⊕ κ))} [IsProbabilityMeasure Q] (hQ : MemLp id 2 Q)
    {Sx_hat : Matrix ι ι ℝ} (hSx_hat : Sx_hat.PosDef)
    {Sz_hat : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hSz_hat : Sz_hat.PosDef)
    (hcovX : TauCeti.covMatrix (Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1)) = Sx_hat)
    (hmeanY : ∫ y, y ∂(Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2)) = μy)
    (hcovY : TauCeti.covMatrix (Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2)) = Sy)
    (hcovZ : TauCeti.covMatrix Q = Sz_hat) :
    let μx_hat := ∫ x, x ∂(Q.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1))
    let μz_hat := ∫ z, z ∂Q
    gaussianMID μx Sx μy Sy μz Sz Q =
      gaussianMutualInfo Sx_hat Sy Sz_hat +
        (klDiv (multivariateGaussian μx_hat Sx_hat) (multivariateGaussian μx Sx)).toReal -
        (klDiv (multivariateGaussian μz_hat Sz_hat) (multivariateGaussian μz Sz)).toReal := by
  have hgen := gaussianMID_eq_klDiv_general μx hSx μy hSy μz hSz hQ hSx_hat hSy hSz_hat
    hcovX hcovY hcovZ
  dsimp only at hgen ⊢
  rw [hgen, hmeanY, klDiv_self]
  simp

/-- When the evaluation distribution `Q` coincides with the reference joint Gaussian distribution
`multivariateGaussian μz Sz` (with marginal blocks `(μx, Sx)` and `(μy, Sy)`), `gaussianMID`
reduces directly to `gaussianMutualInfo Sx Sy Sz` (`3_method.tex`, Line 46; `4_experiment.tex`,
Line 69). -/
theorem gaussianMID_self_eq_gaussianMutualInfo {Sz : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hSz : Sz.PosDef) (μz : EuclideanSpace ℝ (ι ⊕ κ)) :
    gaussianMID (EuclideanSpace.sumEquivProd μz).1 Sz.toBlocks₁₁
        (EuclideanSpace.sumEquivProd μz).2 Sz.toBlocks₂₂ μz Sz
        (multivariateGaussian μz Sz) =
      gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz := by
  rw [gaussianMID_def]
  exact integral_gaussianPMI_self hSz μz

end KLDivergenceRelation

section NonVacuity

/-- **Intended-domain non-vacuity witness**: on the non-degenerate correlated bivariate normal
distribution `multivariateGaussian μz Sz` over `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` with nonzero mean
`μz = WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))` and equicorrelated covariance
`Sz = Matrix.equicorr (Fin 1 ⊕ Fin 1) (1 / 2)` (`ρ = 1 / 2`), the covariance `Sz` is positive
definite, the continuous mutual information is strictly positive (`2⁻¹ * Real.log (4 / 3) > 0`),
and the conclusions of `toReal_mutualInfo_multivariateGaussian` and
`gaussianMID_self_eq_gaussianMutualInfo` hold jointly. -/
theorem nonvacuity_correlated_bivariate_mid :
    let μz : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ)))
    let Sz : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.equicorr (Fin 1 ⊕ Fin 1) (1 / 2)
    Sz.PosDef ∧
      0 < gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz ∧
      (mutualInfo ((multivariateGaussian μz Sz).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 1) (κ := Fin 1)))).toReal =
        gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz ∧
      gaussianMID (EuclideanSpace.sumEquivProd μz).1 Sz.toBlocks₁₁
          (EuclideanSpace.sumEquivProd μz).2 Sz.toBlocks₂₂ μz Sz
          (multivariateGaussian μz Sz) =
        gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz := by
  intro μz Sz
  have hSz : Sz.PosDef := by
    apply Matrix.posDef_equicorr_of_mem_Ioo
    · simp
    · simp only [Fintype.card_sum, Fintype.card_fin]
      constructor <;> norm_num
  have hdetZ : Sz.det = 3 / 4 := by
    dsimp only [Sz]
    rw [Matrix.det_equicorr]
    simp only [Fintype.card_sum, Fintype.card_fin]
    norm_num
  have hdetX : Sz.toBlocks₁₁.det = 1 := by
    have h1 : Sz.toBlocks₁₁ = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Sz, Matrix.toBlocks₁₁, Matrix.equicorr_apply]
    rw [h1, Matrix.det_one]
  have hdetY : Sz.toBlocks₂₂.det = 1 := by
    have h2 : Sz.toBlocks₂₂ = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Sz, Matrix.toBlocks₂₂, Matrix.equicorr_apply]
    rw [h2, Matrix.det_one]
  have hmi_pos : 0 < gaussianMutualInfo Sz.toBlocks₁₁ Sz.toBlocks₂₂ Sz := by
    rw [gaussianMutualInfo_def, hdetX, hdetY, hdetZ]
    have hgt : (1 : ℝ) < (1 * 1) / (3 / 4) := by norm_num
    exact mul_pos (by norm_num) (Real.log_pos hgt)
  exact ⟨hSz, hmi_pos, toReal_mutualInfo_multivariateGaussian hSz μz,
    gaussianMID_self_eq_gaussianMutualInfo hSz μz⟩

end NonVacuity

end Papers.arxiv_2205_13445
