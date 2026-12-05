module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12930.PosteriorConjugacy
public import Papers.arxiv_2208_12930.PriorPushforward

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Incomplete-Data Likelihood Factorization and Joint Modeling Posterior Predictive

Formalizes the scalar Gaussian identification, variable-wise block likelihood factorization,
and Bayesian joint-modeling (JM) posterior predictive distribution for incomplete multivariate
normal data under a conjugate Normal--Inverse-Wishart (NIW) prior in Cai, van Buuren, and Vink
(`arXiv:2208.12930v1`, Sections 2.1 and 3):

1. **Scalar Gaussian identification & block likelihood factorization**:
   `scalarGaussian_eq_gaussianReal`, `multivariateGaussianPDF_block_factorization`, and
   `completeDataLikelihood_block_factorization` factorizing the complete-data multivariate normal
   likelihood into the conditional linear regression factor on $Y_j \mid Y_{-j}, \theta_j$ and
   the marginal normal factor on $Y_{-j} \mid \theta_{-j}$.
2. **Incomplete-data NIW posterior & conditional imputation kernel**:
   `incompleteDataPartition`, `niwIncompleteDataPosterior`, strict positivity and finiteness of
   the per-parameter missing-data marginal likelihood
   (`lintegral_completeDataLikelihood_yMis_pos`,
   `lintegral_completeDataLikelihood_yMis_lt_top`), and the conditional imputation Markov kernel
   `jointImputationKernel`.
3. **Joint modeling posterior predictive distribution & closed-form density**:
   `jmMissingPredictive`, `jmMissingDensity`, integration of the complete-data likelihood against
   the NIW prior (`lintegral_completeDataLikelihood_niw`), identification with
   `niwMarginalLikelihoodReal` (`jmMissingDensity_eq_niwMarginal`), continuity, strict positivity,
   finiteness, and `jmMissingPredictive_eq_withDensity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section BlockLikelihoodFactorization

/-- Identification of the `1`-dimensional coordinate-projected `scalarGaussian m v` with
Mathlib's `ProbabilityTheory.gaussianReal m ⟨v, hv.le⟩` for `0 < v`. -/
theorem scalarGaussian_eq_gaussianReal (m : ℝ) {v : ℝ} (hv : 0 < v) :
    scalarGaussian m v = gaussianReal m ⟨v, hv.le⟩ := by
  let v' : ℝ≥0 := NNReal.mk v hv.le
  have hv_coe : (v' : ℝ) = v := rfl
  have hv_ne : v' ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv_coe]
    exact hv.ne'
  change scalarGaussian m v = gaussianReal m v'
  rw [scalarGaussian_eq_withDensity m hv, gaussianReal_of_var_ne_zero m hv_ne]
  congr 1
  funext α
  rw [gaussianPDF_def, gaussianPDFReal_def, scalarGaussianPDFReal_of_pos hv]
  dsimp only
  rw [hv_coe]
  have hpi_v : (2 * Real.pi * v) ^ (-(1 / 2 : ℝ)) = (√(2 * Real.pi * v))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  rw [hpi_v]

/-- Single-row block factorization of `multivariateGaussianPDF`: for positive-definite `S`, the
`(q + 1)`-dimensional multivariate normal density factors as the univariate normal linear
regression density of `coordJ j y` given `coordsNegJ j y` times the `q`-dimensional marginal
normal density of `coordsNegJ j y`. -/
theorem multivariateGaussianPDF_block_factorization {q : ℕ} (j : Fin (q + 1))
    (y : EuclideanSpace ℝ (Fin (q + 1))) {θ : JointParam q}
    (hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    multivariateGaussianPDF θ.1 (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) y =
      ENNReal.ofReal (scalarGaussianPDFReal
          ((thetaJ j θ).1 + ⟪(thetaJ j θ).2.1, coordsNegJ j y⟫)
          (thetaJ j θ).2.2 (coordJ j y)) *
        multivariateGaussianPDF (thetaNegJ j θ).1 (thetaNegJ j θ).2.1 (coordsNegJ j y) := by
  let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := θ.2
  have hblock := (posDef_iff_blockSubmatrix_and_schurScalar_pos j θ.2).mp hS
  have hS_neg : (blockSubmatrix j S_mat).PosDef := hblock.1
  have hσ : 0 < schurScalar j S_mat := hblock.2
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (scalarGaussianPDFReal_nonneg _ _ _)]
  dsimp only
  refine congr_arg ENNReal.ofReal ?_
  rw [thetaJ_def, thetaNegJ_def]
  dsimp only
  have hS_neg_eq : (blockSymmSubmatrix j θ.2).1 = blockSubmatrix j S_mat :=
    coe_blockSymmSubmatrix j θ.2
  rw [hS_neg_eq, scalarGaussianPDFReal_of_pos hσ, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]
  dsimp only
  have hdet : S_mat.det = schurScalar j S_mat * (blockSubmatrix j S_mat).det :=
    det_eq_schurScalar_mul_det_blockSubmatrix j hS
  have hquad := gaussianQuadForm_block_decomp j y θ.1 hS
  dsimp only at hquad
  have hres :
      coordJ j y - (regressionIntercept j θ.1 S_mat + ⟪regressionSlope j S_mat, coordsNegJ j y⟫) =
        regressionIntercept j y S_mat + ⟪regressionSlope j S_mat, coordsNegJ j θ.1⟫ -
          coordJ j θ.1 := by
    rw [regressionIntercept_def, regressionIntercept_def]
    ring
  have h2pi :
      (2 * Real.pi) ^ (-(Fintype.card (Fin (q + 1)) : ℝ) / 2) =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.pi) ^ (-(Fintype.card (Fin q) : ℝ) / 2) := by
    simp only [Fintype.card_fin]
    rw [← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  have hdet_pow :
      S_mat.det ^ (-(1 : ℝ) / 2) =
        (schurScalar j S_mat) ^ (-(1 / 2 : ℝ)) *
          (blockSubmatrix j S_mat).det ^ (-(1 : ℝ) / 2) := by
    rw [hdet, Real.mul_rpow hσ.le hS_neg.det_pos.le]
    congr 2
    ring
  have hpre_σ :
      (2 * Real.pi * schurScalar j S_mat) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (schurScalar j S_mat) ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow (by positivity) hσ.le
  have hexp_σ :
      -(regressionIntercept j y S_mat + ⟪regressionSlope j S_mat, coordsNegJ j θ.1⟫ -
            coordJ j θ.1) ^ 2 / (2 * schurScalar j S_mat) =
        -((schurScalar j S_mat)⁻¹ *
            (regressionIntercept j y S_mat + ⟪regressionSlope j S_mat, coordsNegJ j θ.1⟫ -
              coordJ j θ.1) ^ 2) / 2 := by
    field_simp [hσ.ne']
  have hexp_split :
      Real.exp (-(⟪coordsNegJ j y - coordsNegJ j θ.1,
            (blockSubmatrix j S_mat)⁻¹.toEuclideanLin (coordsNegJ j y - coordsNegJ j θ.1)⟫ +
          (schurScalar j S_mat)⁻¹ *
            (regressionIntercept j y S_mat + ⟪regressionSlope j S_mat, coordsNegJ j θ.1⟫ -
              coordJ j θ.1) ^ 2) / 2) =
        Real.exp (-⟪coordsNegJ j y - coordsNegJ j θ.1,
            (blockSubmatrix j S_mat)⁻¹.toEuclideanLin (coordsNegJ j y - coordsNegJ j θ.1)⟫ / 2) *
          Real.exp (-((schurScalar j S_mat)⁻¹ *
            (regressionIntercept j y S_mat + ⟪regressionSlope j S_mat, coordsNegJ j θ.1⟫ -
              coordJ j θ.1) ^ 2) / 2) := by
    rw [neg_add, add_div, Real.exp_add]
  rw [hquad, hexp_split, h2pi, hdet_pow, hpre_σ, hres, hexp_σ]
  ring

/-- **Variable-wise block factorization of the complete-data likelihood**: for any joint
parameter `θ = (μ, Σ)` with `Σ.PosDef`, the `n`-sample multivariate normal likelihood factors as
the conditional linear regression likelihood of `Y_j` given `(Y_{-j}, θ_j)` multiplied by the
marginal normal likelihood of `Y_{-j}` given `θ_{-j}`. -/
theorem completeDataLikelihood_block_factorization {q n : ℕ} (j : Fin (q + 1))
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) {θ : JointParam q}
    (hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    completeDataLikelihood Y θ =
      (∏ i : Fin n, ENNReal.ofReal (scalarGaussianPDFReal
          ((thetaJ j θ).1 + ⟪(thetaJ j θ).2.1, coordsNegJ j (Y i)⟫)
          (thetaJ j θ).2.2 (coordJ j (Y i)))) *
        (∏ i : Fin n, multivariateGaussianPDF
          (thetaNegJ j θ).1 (thetaNegJ j θ).2.1 (coordsNegJ j (Y i))) := by
  rw [completeDataLikelihood_of_posDef Y hS]
  simp_rw [multivariateGaussianPDF_block_factorization j _ hS]
  exact Finset.prod_mul_distrib

end BlockLikelihoodFactorization

section IncompleteDataPosterior

/-- Joint Normal--Inverse-Wishart incomplete-data marginal partition constant
`p(Y_obs) = ∫ p(Y_obs, Y_mis | θ) π(dθ) dY_mis`. -/
def incompleteDataPartition {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
    ∂volume ∂(normalInverseWishartMeasure μ₀ τ m Λ)

theorem incompleteDataPartition_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    incompleteDataPartition obsMask yObs μ₀ τ m Λ =
      ∫⁻ θ, ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
        ∂volume ∂(normalInverseWishartMeasure μ₀ τ m Λ) := by
  unfold incompleteDataPartition
  rfl

/-- Strict positivity of `incompleteDataPartition` on the valid NIW hyperparameter domain. -/
theorem incompleteDataPartition_pos' {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (q : ℝ) < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) :
    0 < incompleteDataPartition obsMask yObs μ₀ τ m Λ := by
  have hm' : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  rw [incompleteDataPartition_def]
  exact incompleteDataPartition_pos obsMask yObs μ₀ hτ hm' hΛ

/-- Finiteness of `incompleteDataPartition` on the valid NIW hyperparameter domain. -/
theorem incompleteDataPartition_lt_top' {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (q : ℝ) < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) :
    incompleteDataPartition obsMask yObs μ₀ τ m Λ < ⊤ := by
  have hm' : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  rw [incompleteDataPartition_def]
  exact incompleteDataPartition_lt_top obsMask yObs μ₀ hτ hm' hΛ

/-- Exact Bayesian parameter posterior `p(θ | Y_obs)` under the Normal--Inverse-Wishart prior
obtained by marginalizing out the missing entries `yMis`. -/
def niwIncompleteDataPosterior {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Measure (JointParam q) :=
  bayesPosterior (normalInverseWishartMeasure μ₀ τ m Λ)
    (fun θ ↦ ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume)

theorem niwIncompleteDataPosterior_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    niwIncompleteDataPosterior obsMask yObs μ₀ τ m Λ =
      bayesPosterior (normalInverseWishartMeasure μ₀ τ m Λ)
        (fun θ ↦
          ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume) := by
  unfold niwIncompleteDataPosterior
  rfl

private lemma withDensity_incompleteDataMarginal_univ {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    ((normalInverseWishartMeasure μ₀ τ m Λ).withDensity
        (fun θ ↦ ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
          ∂volume)) Set.univ =
      incompleteDataPartition obsMask yObs μ₀ τ m Λ := by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, incompleteDataPartition_def]

@[simp]
theorem niwIncompleteDataPosterior_apply {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (s : Set (JointParam q)) :
    niwIncompleteDataPosterior obsMask yObs μ₀ τ m Λ s =
      (incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
        ((normalInverseWishartMeasure μ₀ τ m Λ).withDensity
          (fun θ ↦ ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
            ∂volume)) s := by
  rw [niwIncompleteDataPosterior_def, bayesPosterior_apply,
    withDensity_incompleteDataMarginal_univ]

/-- On the valid NIW hyperparameter domain, `niwIncompleteDataPosterior` is a probability
measure. -/
theorem isProbabilityMeasure_niwIncompleteDataPosterior {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsProbabilityMeasure (niwIncompleteDataPosterior obsMask yObs μ₀ τ m Λ) := by
  rw [niwIncompleteDataPosterior_def]
  refine isProbabilityMeasure_bayesPosterior _ _ ?_ ?_
  · rw [withDensity_incompleteDataMarginal_univ]
    exact incompleteDataPartition_pos' obsMask yObs μ₀ hτ hm hΛ
  · rw [withDensity_incompleteDataMarginal_univ]
    exact (incompleteDataPartition_lt_top' obsMask yObs μ₀ hτ hm hΛ).ne

private lemma volume_pi_univ_ne_zero' {ι : Type*} [Fintype ι] :
    (volume : Measure (ι → ℝ)) Set.univ ≠ 0 := by
  rw [volume_pi, Measure.pi_univ]
  intro hzero
  rw [Finset.prod_eq_zero_iff] at hzero
  rcases hzero with ⟨_, _, h⟩
  simp at h

/-- Strict positivity of the missing-data marginal likelihood `∫ p(Y_obs, yMis | θ) dyMis` for
every joint parameter `θ` with positive-definite covariance. -/
theorem lintegral_completeDataLikelihood_yMis_pos {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    {θ : JointParam q} (hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    0 < ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume := by
  have hm_y : Measurable fun yMis : MissingCoord obsMask → ℝ ↦
      completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ :=
    (measurable_uncurry_completeDataLikelihood q n).comp
      ((measurable_completeDataMatrix obsMask yObs).prodMk measurable_const)
  refine (lintegral_pos_iff_support hm_y).mpr ?_
  have hsupp : Function.support (fun yMis : MissingCoord obsMask → ℝ ↦
      completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ) = Set.univ := by
    ext yMis
    simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
    rw [completeDataLikelihood_of_posDef _ hS]
    have hpos_prod : 0 < ∏ i : Fin n, multivariateGaussianPDFReal θ.1
        (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
        (completeDataMatrix obsMask yObs yMis i) :=
      Finset.prod_pos fun i _ ↦ multivariateGaussianPDFReal_pos hS.det_pos _ _
    have heq_prod :
        (∏ i : Fin n, multivariateGaussianPDF θ.1
          (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
          (completeDataMatrix obsMask yObs yMis i)) =
          ENNReal.ofReal (∏ i : Fin n, multivariateGaussianPDFReal θ.1
            (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
            (completeDataMatrix obsMask yObs yMis i)) := by
      simp_rw [multivariateGaussianPDF_def]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        multivariateGaussianPDFReal_nonneg _ _ _).symm
    rw [heq_prod]
    exact (ENNReal.ofReal_pos.mpr hpos_prod).ne'
  rw [hsupp]
  exact (volume_pi_univ_ne_zero' (ι := MissingCoord obsMask)).bot_lt

private abbrev RowMis' {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) (i : Fin n) :=
  {c : Fin (q + 1) // obsMask i c = false}

private abbrev RowObs' {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) (i : Fin n) :=
  {c : Fin (q + 1) // obsMask i c = true}

private def rowSplitEquiv' {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) (i : Fin n) :
    RowMis' obsMask i ⊕ RowObs' obsMask i ≃ Fin (q + 1) where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun c :=
    if h : obsMask i c = true then Sum.inr ⟨c, h⟩
    else Sum.inl ⟨c, Bool.eq_false_iff.mpr h⟩
  left_inv x := by rcases x with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [hc]
  right_inv c := by by_cases h : obsMask i c = true <;> simp [h]

private def missingCoordSigmaEquiv' {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    (i : Fin n) × RowMis' obsMask i ≃ MissingCoord obsMask where
  toFun p := ⟨(p.1, p.2.1), p.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma lintegral_prod_pi_fin' : ∀ {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i)) [∀ i, SigmaFinite (μ i)]
    (g : ∀ i, E i → ℝ≥0∞), (∀ i, Measurable (g i)) →
    (∫⁻ f : ∀ i, E i, ∏ i : Fin n, g i (f i) ∂Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ x : E i, g i x ∂(μ i)
  | 0, _, _, _, _, _, _ => by simp
  | n + 1, E, _, μ, _, g, hg => by
      let e := MeasurableEquiv.piFinSuccAbove E 0
      have he : MeasurePreserving e (Measure.pi μ)
          ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) :=
        measurePreserving_piFinSuccAbove μ 0
      have hprod_eq : (fun x : E 0 × (∀ i : Fin n, E i.succ) ↦
            ∏ i : Fin (n + 1), g i (e.symm x i)) =
          fun x ↦ g 0 x.1 * ∏ i : Fin n, g i.succ (x.2 i) := by
        funext x
        rw [Fin.prod_univ_succ]
        congr 1
      have hm_e : Measurable fun x : E 0 × (∀ i : Fin n, E i.succ) ↦
          g 0 x.1 * ∏ i : Fin n, g i.succ (x.2 i) :=
        ((hg 0).comp measurable_fst).mul
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (hg i.succ).comp ((measurable_pi_apply i).comp measurable_snd))
      have h1 : (∫⁻ f : ∀ i, E i, ∏ i : Fin (n + 1), g i (f i) ∂Measure.pi μ) =
          ∫⁻ x : E 0 × (∀ i : Fin n, E i.succ),
            g 0 x.1 * ∏ i : Fin n, g i.succ (x.2 i)
            ∂((μ 0).prod (Measure.pi fun i : Fin n ↦ μ i.succ)) := by
        rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
        exact lintegral_congr fun x ↦ congr_fun hprod_eq x
      rw [h1, lintegral_prod _ hm_e.aemeasurable]
      have h2 : (fun x₀ : E 0 ↦ ∫⁻ x' : (∀ i : Fin n, E i.succ),
            g 0 x₀ * ∏ i : Fin n, g i.succ (x' i)
            ∂Measure.pi fun i : Fin n ↦ μ i.succ) =
          fun x₀ ↦ g 0 x₀ * ∫⁻ x' : (∀ i : Fin n, E i.succ),
            ∏ i : Fin n, g i.succ (x' i) ∂Measure.pi fun i : Fin n ↦ μ i.succ := funext fun x₀ ↦
        lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ ↦
          (hg i.succ).comp (measurable_pi_apply i))
      rw [h2, lintegral_mul_const _ (hg 0),
        lintegral_prod_pi_fin' (fun i : Fin n ↦ μ i.succ) (fun i ↦ g i.succ)
          (fun i ↦ hg i.succ),
        Fin.prod_univ_succ]

private lemma posDef_quadForm_lower_bound {p : ℕ} (hp : 0 < p)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p),
      c * ∑ r : Fin p, (x r) ^ 2 ≤ ⟪x, M.toEuclideanLin x⟫ := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  let hMh := hM.isHermitian
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hMh.eigenvalues
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
  refine ⟨c, hc_pos, fun x ↦ ?_⟩
  let U : Matrix (Fin p) (Fin p) ℝ := hMh.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hMh.eigenvalues * Uᵀ := by
    have hs := hMh.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hUU : U * Uᵀ = 1 := by
    have hu := hMh.eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff] at hu
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hc1 : c • (1 : Matrix (Fin p) (Fin p) ℝ) =
      U * Matrix.diagonal (fun _ : Fin p ↦ c) * Uᵀ := by
    have hdiag : Matrix.diagonal (fun _ : Fin p ↦ c) = c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hdiff_psd : (M - c • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    have hdiff_eq : M - c • (1 : Matrix (Fin p) (Fin p) ℝ) =
        U * Matrix.diagonal (fun i ↦ hMh.eigenvalues i - c) * Uᵀ := by
      conv_lhs => rw [hspec, hc1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      simp [Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hdiff_eq]
    have hd_psd : (Matrix.diagonal (fun i ↦ hMh.eigenvalues i - c)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hd_psd.mul_mul_conjTranspose_same U
  have hnonneg : 0 ≤ x.ofLp ⬝ᵥ (M - c • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec x.ofLp :=
    hdiff_psd.dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hnonneg
  have hinner : x.ofLp ⬝ᵥ M.mulVec x.ofLp = ⟪x, M.toEuclideanLin x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct_comm]
  have hsq : x.ofLp ⬝ᵥ x.ofLp = ∑ r : Fin p, (x r) ^ 2 := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ (sq (x r)).symm
  rw [hinner, hsq] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- Finiteness of the missing-data marginal likelihood `∫ p(Y_obs, yMis | θ) dyMis` for every
joint parameter `θ` with positive-definite covariance. -/
theorem lintegral_completeDataLikelihood_yMis_lt_top {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    {θ : JointParam q} (hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume < ⊤ := by
  let S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := θ.2
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : MissingCoord obsMask ↦ ℝ)
    (missingCoordSigmaEquiv' obsMask)
  let e₂ := MeasurableEquiv.piCurry (fun (i : Fin n) (_ : RowMis' obsMask i) ↦ ℝ)
  have he₁ : MeasurePreserving e₁
      (volume : Measure ((i : Fin n) × RowMis' obsMask i → ℝ))
      (volume : Measure (MissingCoord obsMask → ℝ)) :=
    volume_measurePreserving_piCongrLeft (fun _ : MissingCoord obsMask ↦ ℝ)
      (missingCoordSigmaEquiv' obsMask)
  have he₂ : MeasurePreserving e₂
      (volume : Measure ((i : Fin n) × RowMis' obsMask i → ℝ))
      (volume : Measure (∀ i : Fin n, RowMis' obsMask i → ℝ)) := by
    simpa [volume_pi] using
      TauCeti.measurePreserving_piCurry
        (fun (i : Fin n) (_ : RowMis' obsMask i) ↦ (volume : Measure ℝ))
  let rowVec : ∀ i : Fin n, (RowMis' obsMask i → ℝ) → EuclideanSpace ℝ (Fin (q + 1)) :=
    fun i z ↦ WithLp.toLp 2 fun c ↦
      if h : obsMask i c = true then yObs i c else z ⟨c, Bool.eq_false_iff.mpr h⟩
  let g : ∀ i : Fin n, (RowMis' obsMask i → ℝ) → ℝ≥0∞ :=
    fun i z ↦ multivariateGaussianPDF θ.1 S (rowVec i z)
  have hg_meas : ∀ i : Fin n, Measurable (g i) := fun i ↦ by
    refine (measurable_multivariateGaussianPDF _ _).comp ?_
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun c ↦ ?_)
    by_cases h : obsMask i c = true
    · simp only [dite_eq_left h]; exact measurable_const
    · simp only [dite_eq_right h]
      exact measurable_pi_apply (⟨c, Bool.eq_false_iff.mpr h⟩ : RowMis' obsMask i)
  have hcd_eq : ∀ f : (∀ i : Fin n, RowMis' obsMask i → ℝ),
      completeDataLikelihood (completeDataMatrix obsMask yObs (e₁ (e₂.symm f))) θ =
        ∏ i : Fin n, g i (f i) := fun f ↦ by
    rw [completeDataLikelihood_of_posDef _ hS]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hrow : completeDataMatrix obsMask yObs (e₁ (e₂.symm f)) i = rowVec i (f i) := by
      ext c
      by_cases h : obsMask i c = true
      · simp only [completeDataMatrix_def, completeDataRow_def, rowVec, WithLp.ofLp_toLp,
          dite_eq_left h]
      · simp only [completeDataMatrix_def, completeDataRow_def, rowVec, WithLp.ofLp_toLp,
          dite_eq_right h]
        exact MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : MissingCoord obsMask ↦ ℝ) (missingCoordSigmaEquiv' obsMask)
          (e₂.symm f) ⟨i, ⟨c, Bool.eq_false_iff.mpr h⟩⟩
    rw [hrow]
  have hint_eq :
      (∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume) =
        ∏ i : Fin n, ∫⁻ z : RowMis' obsMask i → ℝ, g i z ∂volume := by
    rw [← he₁.lintegral_comp_emb e₁.measurableEmbedding,
      ← he₂.symm.lintegral_comp_emb e₂.symm.measurableEmbedding, lintegral_congr hcd_eq]
    simpa [volume_pi] using
      lintegral_prod_pi_fin' (fun i : Fin n ↦ (volume : Measure (RowMis' obsMask i → ℝ))) g
        hg_meas
  rw [hint_eq]
  refine ENNReal.prod_lt_top fun i _ ↦ ?_
  obtain ⟨c, hc_pos, hquad_lb⟩ := posDef_quadForm_lower_bound (Nat.succ_pos q) hS.inv
  let v_c : ℝ≥0 := NNReal.mk c⁻¹ (inv_nonneg.mpr hc_pos.le)
  have hv_c_coe : (v_c : ℝ) = c⁻¹ := rfl
  have hv_c_ne : v_c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv_c_coe]
    exact inv_ne_zero hc_pos.ne'
  let C_S : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin (q + 1)) : ℝ) / 2) *
    S.det ^ (-(1 : ℝ) / 2)
  have hCS_nn : 0 ≤ C_S :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
  let K_c : ℝ := √(2 * Real.pi * c⁻¹)
  have hKc_pos : 0 < K_c := Real.sqrt_pos.mpr (by positivity)
  have hrow_le : ∀ z : RowMis' obsMask i → ℝ,
      g i z ≤ ENNReal.ofReal (C_S * K_c ^ Fintype.card (RowMis' obsMask i)) *
        ∏ k : RowMis' obsMask i, gaussianPDF (θ.1 k.1) v_c (z k) := fun z ↦ by
    have hsum_ge :
        ∑ k : RowMis' obsMask i, (z k - θ.1 k.1) ^ 2 ≤
          ∑ r : Fin (q + 1), (rowVec i z r - θ.1 r) ^ 2 := by
      rw [← Equiv.sum_comp (rowSplitEquiv' obsMask i), Fintype.sum_sum_type]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [rowSplitEquiv', rowVec, k.2]
    have hq_ge :
        c * ∑ k : RowMis' obsMask i, (z k - θ.1 k.1) ^ 2 ≤
          ⟪rowVec i z - θ.1, S⁻¹.toEuclideanLin (rowVec i z - θ.1)⟫ :=
      (mul_le_mul_of_nonneg_left hsum_ge hc_pos.le).trans (hquad_lb (rowVec i z - θ.1))
    have hexp_le :
        Real.exp (-⟪rowVec i z - θ.1, S⁻¹.toEuclideanLin (rowVec i z - θ.1)⟫ / 2) ≤
          ∏ k : RowMis' obsMask i,
            (K_c * gaussianPDFReal (θ.1 k.1) v_c (z k)) := by
      have hfactor : ∀ k : RowMis' obsMask i,
          K_c * gaussianPDFReal (θ.1 k.1) v_c (z k) =
            Real.exp (-(c / 2) * (z k - θ.1 k.1) ^ 2) := fun k ↦ by
        rw [gaussianPDFReal_def]
        dsimp only [K_c]
        rw [hv_c_coe, ← mul_assoc, mul_inv_cancel₀ hKc_pos.ne', one_mul]
        congr 1
        field_simp [hc_pos.ne']
      simp_rw [hfactor, ← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (by linarith)
    have hprod_eq :
        (∏ k : RowMis' obsMask i, (K_c * gaussianPDFReal (θ.1 k.1) v_c (z k))) =
          K_c ^ Fintype.card (RowMis' obsMask i) *
            ∏ k : RowMis' obsMask i, gaussianPDFReal (θ.1 k.1) v_c (z k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    have hreal_le :
        multivariateGaussianPDFReal θ.1 S (rowVec i z) ≤
          (C_S * K_c ^ Fintype.card (RowMis' obsMask i)) *
            ∏ k : RowMis' obsMask i, gaussianPDFReal (θ.1 k.1) v_c (z k) := by
      rw [multivariateGaussianPDFReal_def]
      dsimp only [C_S]
      calc (2 * Real.pi) ^ (-(Fintype.card (Fin (q + 1)) : ℝ) / 2) *
            S.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪rowVec i z - θ.1, S⁻¹.toEuclideanLin (rowVec i z - θ.1)⟫ / 2)
          ≤ C_S * ∏ k : RowMis' obsMask i,
              (K_c * gaussianPDFReal (θ.1 k.1) v_c (z k)) :=
            mul_le_mul_of_nonneg_left hexp_le hCS_nn
        _ = (C_S * K_c ^ Fintype.card (RowMis' obsMask i)) *
              ∏ k : RowMis' obsMask i, gaussianPDFReal (θ.1 k.1) v_c (z k) := by
            rw [hprod_eq]; ring
    have henn_prod :
        (∏ k : RowMis' obsMask i, gaussianPDF (θ.1 k.1) v_c (z k)) =
          ENNReal.ofReal (∏ k : RowMis' obsMask i, gaussianPDFReal (θ.1 k.1) v_c (z k)) := by
      simp_rw [gaussianPDF_def]
      exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦ gaussianPDFReal_nonneg _ _ _).symm
    dsimp only [g]
    rw [multivariateGaussianPDF_def, henn_prod,
      ← ENNReal.ofReal_mul (mul_nonneg hCS_nn (pow_nonneg hKc_pos.le _))]
    exact ENNReal.ofReal_le_ofReal hreal_le
  let d := Fintype.card (RowMis' obsMask i)
  let e_i : Fin d ≃ RowMis' obsMask i := (Fintype.equivFin (RowMis' obsMask i)).symm
  let e_pi := MeasurableEquiv.piCongrLeft (fun _ : RowMis' obsMask i ↦ ℝ) e_i
  have he_pi : MeasurePreserving e_pi volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : RowMis' obsMask i ↦ ℝ) e_i
  have hprod_meas : Measurable fun z : RowMis' obsMask i → ℝ ↦
      ∏ k : RowMis' obsMask i, gaussianPDF (θ.1 k.1) v_c (z k) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      (measurable_gaussianPDF _ _).comp (measurable_pi_apply k)
  have hint_prod_one :
      (∫⁻ z : RowMis' obsMask i → ℝ,
        ∏ k : RowMis' obsMask i, gaussianPDF (θ.1 k.1) v_c (z k) ∂volume) = 1 := by
    rw [← he_pi.lintegral_comp_emb e_pi.measurableEmbedding]
    have hreidx : (fun u : Fin d → ℝ ↦
          ∏ k : RowMis' obsMask i, gaussianPDF (θ.1 k.1) v_c (e_pi u k)) =
        fun u : Fin d → ℝ ↦ ∏ a : Fin d, gaussianPDF (θ.1 (e_i a).1) v_c (u a) := by
      funext u
      rw [← Equiv.prod_comp e_i]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rw [hreidx]
    have hfact :
        (∫⁻ u : Fin d → ℝ, ∏ a : Fin d, gaussianPDF (θ.1 (e_i a).1) v_c (u a) ∂volume) =
          ∏ a : Fin d, ∫⁻ x : ℝ, gaussianPDF (θ.1 (e_i a).1) v_c x ∂volume := by
      simpa [volume_pi] using
        lintegral_prod_pi_fin' (fun _ : Fin d ↦ (volume : Measure ℝ))
          (fun a x ↦ gaussianPDF (θ.1 (e_i a).1) v_c x)
          (fun a ↦ measurable_gaussianPDF _ _)
    rw [hfact]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    exact lintegral_gaussianPDF_eq_one _ hv_c_ne
  calc (∫⁻ z : RowMis' obsMask i → ℝ, g i z ∂volume)
      ≤ ∫⁻ z : RowMis' obsMask i → ℝ,
          ENNReal.ofReal (C_S * K_c ^ d) *
            ∏ k : RowMis' obsMask i, gaussianPDF (θ.1 k.1) v_c (z k) ∂volume :=
        lintegral_mono hrow_le
    _ = ENNReal.ofReal (C_S * K_c ^ d) *
          ∫⁻ z : RowMis' obsMask i → ℝ,
            ∏ k : RowMis' obsMask i, gaussianPDF (θ.1 k.1) v_c (z k) ∂volume :=
        lintegral_const_mul _ hprod_meas
    _ = ENNReal.ofReal (C_S * K_c ^ d) := by rw [hint_prod_one, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Conditional imputation Markov kernel `θ ↦ p(Y_mis | Y_obs, θ)`, defined as the normalized
Bayesian conditional density of `yMis` given `(yObs, θ)` on the positive-definite cone and as
`Measure.dirac 0` outside. -/
def jointImputationKernel {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) :
    Kernel (JointParam q) (MissingCoord obsMask → ℝ) where
  toFun θ := by
    classical
    exact if (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef then
      bayesPosterior volume
        (fun yMis ↦ completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ)
    else Measure.dirac 0
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hpos_set : MeasurableSet
        {θ : JointParam q | (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef} :=
      (measurableSet_posDefMatrix (q + 1)).preimage measurable_snd
    have heq_ite :
        (fun b : JointParam q ↦
          (if (b.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef then
            bayesPosterior volume
              (fun yMis ↦ completeDataLikelihood (completeDataMatrix obsMask yObs yMis) b)
          else Measure.dirac 0) s) =
          fun b ↦ if (b.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef then
            (bayesPosterior volume
              (fun yMis ↦ completeDataLikelihood (completeDataMatrix obsMask yObs yMis) b)) s
          else (Measure.dirac 0) s := by
      funext b
      split_ifs <;> rfl
    rw [heq_ite]
    refine Measurable.ite hpos_set ?_ measurable_const
    have huniv : Measurable fun θ : JointParam q ↦
        (volume.withDensity (fun yMis ↦
          completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ)) Set.univ := by
      have heq : (fun θ : JointParam q ↦
          (volume.withDensity (fun yMis ↦
            completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ)) Set.univ) =
          fun θ ↦ ∫⁻ yMis, incompleteDataJointWeight obsMask yObs θ yMis ∂volume := by
        funext θ
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        refine lintegral_congr fun yMis ↦ ?_
        rw [incompleteDataJointWeight_def]
      rw [heq]
      exact (measurable_incompleteDataJointWeight_uncurry obsMask yObs).lintegral_prod_right'
    have hset : Measurable fun θ : JointParam q ↦
        (volume.withDensity (fun yMis ↦
          completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ)) s := by
      have heq : (fun θ : JointParam q ↦
          (volume.withDensity (fun yMis ↦
            completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ)) s) =
          fun θ ↦ ∫⁻ yMis,
            (Set.univ ×ˢ s).indicator (Function.uncurry (incompleteDataJointWeight obsMask yObs))
              (θ, yMis) ∂volume := by
        funext θ
        rw [withDensity_apply _ hs, ← lintegral_indicator hs]
        refine lintegral_congr fun yMis ↦ ?_
        by_cases hy : yMis ∈ s
        · have hmem : (θ, yMis) ∈ (Set.univ ×ˢ s) := ⟨Set.mem_univ θ, hy⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
          exact (incompleteDataJointWeight_def obsMask yObs θ yMis).symm
        · have hmem : (θ, yMis) ∉ (Set.univ ×ˢ s) := fun h ↦ hy h.2
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem]
      rw [heq]
      exact ((measurable_incompleteDataJointWeight_uncurry obsMask yObs).indicator
        (MeasurableSet.univ.prod hs)).lintegral_prod_right'
    simp only [bayesPosterior_apply]
    exact huniv.inv.mul hset

theorem jointImputationKernel_apply {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (θ : JointParam q) :
    jointImputationKernel obsMask yObs θ =
      by
        classical
        exact if (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef then
          bayesPosterior volume
            (fun yMis ↦ completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ)
        else Measure.dirac 0 := by
  unfold jointImputationKernel
  rfl

@[simp]
theorem jointImputationKernel_of_posDef {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) {θ : JointParam q}
    (hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    jointImputationKernel obsMask yObs θ =
      bayesPosterior volume
        (fun yMis ↦ completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ) := by
  classical
  rw [jointImputationKernel_apply, ite_eq_left hS]

@[simp]
theorem jointImputationKernel_of_not_posDef {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) {θ : JointParam q}
    (hS : ¬ (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    jointImputationKernel obsMask yObs θ = Measure.dirac 0 := by
  classical
  rw [jointImputationKernel_apply, ite_eq_right hS]

instance instIsMarkovKernelJointImputationKernel {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    IsMarkovKernel (jointImputationKernel obsMask yObs) where
  isProbabilityMeasure θ := by
    by_cases hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef
    · rw [jointImputationKernel_of_posDef obsMask yObs hS]
      refine isProbabilityMeasure_bayesPosterior _ _ ?_ ?_
      · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        exact lintegral_completeDataLikelihood_yMis_pos obsMask yObs hS
      · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        exact (lintegral_completeDataLikelihood_yMis_lt_top obsMask yObs hS).ne
    · rw [jointImputationKernel_of_not_posDef obsMask yObs hS]
      infer_instance

end IncompleteDataPosterior

section JointModelingPredictive

/-- **Joint modeling posterior predictive distribution** of the missing data `Y_mis` given
observed data `Y_obs` under the conjugate Normal--Inverse-Wishart prior (Section 2.1, L52–54):
`p(Y_mis | Y_obs) = ∫ p(Y_mis | Y_obs, θ) p(dθ | Y_obs)`. -/
def jmMissingPredictive {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) : Measure (MissingCoord obsMask → ℝ) :=
  jointModelingPredictive (fun _ : Unit ↦ jointImputationKernel obsMask yObs)
    (fun _ : Unit ↦ niwIncompleteDataPosterior obsMask yObs μ₀ τ m Λ) ()

theorem jmMissingPredictive_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    jmMissingPredictive obsMask yObs μ₀ τ m Λ =
      jointModelingPredictive (fun _ : Unit ↦ jointImputationKernel obsMask yObs)
        (fun _ : Unit ↦ niwIncompleteDataPosterior obsMask yObs μ₀ τ m Λ) () := by
  unfold jmMissingPredictive
  rfl

@[simp]
theorem jmMissingPredictive_apply {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) {s : Set (MissingCoord obsMask → ℝ)}
    (hs : MeasurableSet s) :
    jmMissingPredictive obsMask yObs μ₀ τ m Λ s =
      ∫⁻ θ, jointImputationKernel obsMask yObs θ s
        ∂(niwIncompleteDataPosterior obsMask yObs μ₀ τ m Λ) := by
  rw [jmMissingPredictive_def, jointModelingPredictive_apply _ _ _ hs]

/-- On the valid NIW hyperparameter domain, `jmMissingPredictive` is a probability measure. -/
theorem isProbabilityMeasure_jmMissingPredictive {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IsProbabilityMeasure (jmMissingPredictive obsMask yObs μ₀ τ m Λ) := by
  have := isProbabilityMeasure_niwIncompleteDataPosterior obsMask yObs μ₀ hτ hm hΛ
  rw [jmMissingPredictive_def]
  exact isProbabilityMeasure_jointModelingPredictive _ _ ()

/-- Closed-form posterior predictive Lebesgue density of `jmMissingPredictive`:
`p(yMis | yObs) = p(yObs)⁻¹ * ∫ p(yObs, yMis | θ) π(dθ)`. -/
def jmMissingDensity {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (yMis : MissingCoord obsMask → ℝ) : ℝ≥0∞ :=
  (incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
    ∫⁻ θ, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
      ∂(normalInverseWishartMeasure μ₀ τ m Λ)

theorem jmMissingDensity_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    jmMissingDensity obsMask yObs μ₀ τ m Λ = fun yMis ↦
      (incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
        ∫⁻ θ, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
          ∂(normalInverseWishartMeasure μ₀ τ m Λ) := by
  unfold jmMissingDensity
  rfl

@[simp]
theorem jmMissingDensity_apply {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (yMis : MissingCoord obsMask → ℝ) :
    jmMissingDensity obsMask yObs μ₀ τ m Λ yMis =
      (incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
        ∫⁻ θ, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
          ∂(normalInverseWishartMeasure μ₀ τ m Λ) := by
  rw [jmMissingDensity_def]

/-- Integrating the complete-data multivariate normal likelihood against the Normal--Inverse-Wishart
prior equals `ENNReal.ofReal (niwMarginalLikelihoodReal μ₀ τ m Λ Y)`. -/
theorem lintegral_completeDataLikelihood_niw {q n : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    ∫⁻ θ, completeDataLikelihood Y θ ∂(normalInverseWishartMeasure μ₀ τ m Λ) =
      ENNReal.ofReal (niwMarginalLikelihoodReal μ₀ τ m Λ Y) := by
  have hm' : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  have hτn : 0 < niwPostTau τ n := niwPostTau_pos hτ n
  have hmn : ((q + 1 : ℕ) : ℝ) - 1 < niwPostDf m n := niwPostDf_gt hm' n
  have hΛn : (niwPostScatter μ₀ τ Λ Y).PosDef := posDef_niwPostScatter μ₀ hτ hΛ Y
  have : IsProbabilityMeasure
      (normalInverseWishartMeasure (niwPostMean μ₀ τ Y) (niwPostTau τ n) (niwPostDf m n)
        (niwPostScatter μ₀ τ Λ Y)) :=
    isProbabilityMeasure_normalInverseWishartMeasure _ hτn hmn hΛn
  rw [normalInverseWishartMeasure_eq_withDensity μ₀ hτ hm' hΛ,
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_normalInverseWishartPDF μ₀ τ m Λ).aemeasurable
      (measurable_completeDataLikelihood Y).aemeasurable]
  simp_rw [Pi.mul_apply, niw_pdf_mul_completeDataLikelihood μ₀ hτ hm' hΛ Y]
  rw [lintegral_const_mul _ (measurable_normalInverseWishartPDF _ _ _ _), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ,
    ← normalInverseWishartMeasure_eq_withDensity _ hτn hmn hΛn, measure_univ, mul_one]

/-- Expresses `jmMissingDensity` directly in terms of the closed-form NIW marginal likelihood
`niwMarginalLikelihoodReal` evaluated on the imputed data matrix. -/
theorem jmMissingDensity_eq_niwMarginal {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (q : ℝ) < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) (yMis : MissingCoord obsMask → ℝ) :
    jmMissingDensity obsMask yObs μ₀ τ m Λ yMis =
      (incompleteDataPartition obsMask yObs μ₀ τ m Λ)⁻¹ *
        ENNReal.ofReal (niwMarginalLikelihoodReal μ₀ τ m Λ
          (completeDataMatrix obsMask yObs yMis)) := by
  rw [jmMissingDensity_apply, lintegral_completeDataLikelihood_niw μ₀ hτ hm hΛ]

/-- Continuity of `yMis ↦ niwMarginalLikelihoodReal μ₀ τ m Λ (completeDataMatrix ... yMis)` when
`0 < τ` and `Λ.PosDef`. -/
theorem continuous_niwMarginalLikelihoodReal_completeDataMatrix {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ)
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    Continuous fun yMis : MissingCoord obsMask → ℝ ↦
      niwMarginalLikelihoodReal μ₀ τ m Λ (completeDataMatrix obsMask yObs yMis) := by
  have hY : Continuous (completeDataMatrix obsMask yObs) := by
    rw [show completeDataMatrix obsMask yObs = fun yMis i ↦
        completeDataRow obsMask yObs yMis i from funext (completeDataMatrix_def obsMask yObs)]
    refine continuous_pi fun i ↦ ?_
    rw [show (fun yMis ↦ completeDataRow obsMask yObs yMis i) = fun yMis ↦
        WithLp.toLp 2 fun c : Fin (q + 1) ↦
          if h : obsMask i c = true then yObs i c else yMis ⟨(i, c), Bool.eq_false_iff.mpr h⟩ from
      funext fun yMis ↦ completeDataRow_def obsMask yObs yMis i]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c ↦ ?_)
    by_cases h : obsMask i c = true
    · simp only [dite_eq_left h]; exact continuous_const
    · simp only [dite_eq_right h]
      exact continuous_apply (⟨(i, c), Bool.eq_false_iff.mpr h⟩ : MissingCoord obsMask)
  have hμn : Continuous fun yMis : MissingCoord obsMask → ℝ ↦
      niwPostMean μ₀ τ (completeDataMatrix obsMask yObs yMis) := by
    simp_rw [niwPostMean_def]
    refine Continuous.const_smul ?_ (τ + (n : ℝ))⁻¹
    exact Continuous.const_add
      (continuous_multiset_sum Finset.univ.val fun i _ ↦ (continuous_apply i).comp hY)
      (τ • μ₀)
  have hvecMulVec : ∀ {f : (MissingCoord obsMask → ℝ) → EuclideanSpace ℝ (Fin (q + 1))},
      Continuous f → Continuous fun yMis ↦ Matrix.vecMulVec (f yMis).ofLp (f yMis).ofLp := by
    intro f hf
    have hof : Continuous fun yMis ↦ (f yMis).ofLp := (PiLp.continuous_ofLp 2 _).comp hf
    refine continuous_matrix fun r c ↦ ?_
    exact ((continuous_apply r).comp hof).mul ((continuous_apply c).comp hof)
  have hscatter : Continuous fun yMis : MissingCoord obsMask → ℝ ↦
      niwPostScatter μ₀ τ Λ (completeDataMatrix obsMask yObs yMis) := by
    simp_rw [niwPostScatter_def]
    refine (Continuous.const_add ?_ Λ).add ?_
    · exact (hvecMulVec (continuous_const.sub hμn)).const_smul τ
    · refine continuous_multiset_sum Finset.univ.val fun i _ ↦ ?_
      exact hvecMulVec (((continuous_apply i).comp hY).sub hμn)
  have hdet : Continuous fun yMis : MissingCoord obsMask → ℝ ↦
      (niwPostScatter μ₀ τ Λ (completeDataMatrix obsMask yObs yMis)).det ^ ((m + n) / 2) :=
    hscatter.matrix_det.rpow_const fun yMis ↦ Or.inl
      (posDef_niwPostScatter μ₀ hτ hΛ (completeDataMatrix obsMask yObs yMis)).det_pos.ne'
  have hdet_ne : ∀ yMis : MissingCoord obsMask → ℝ,
      (niwPostScatter μ₀ τ Λ (completeDataMatrix obsMask yObs yMis)).det ^ ((m + n) / 2) ≠ 0 :=
    fun yMis ↦ (Real.rpow_pos_of_pos
      (posDef_niwPostScatter μ₀ hτ hΛ (completeDataMatrix obsMask yObs yMis)).det_pos _).ne'
  simp_rw [niwMarginalLikelihoodReal_def]
  exact (continuous_const.mul (continuous_const.div hdet hdet_ne)).mul continuous_const

@[fun_prop]
theorem measurable_jmMissingDensity {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :
    Measurable (jmMissingDensity obsMask yObs μ₀ τ m Λ) := by
  by_cases hvalid : 0 < τ ∧ ((q + 1 : ℕ) : ℝ) - 1 < m ∧ Λ.PosDef
  · have : SFinite (normalInverseWishartMeasure μ₀ τ m Λ) :=
      have := isProbabilityMeasure_normalInverseWishartMeasure μ₀ hvalid.1 hvalid.2.1 hvalid.2.2
      inferInstance
    rw [jmMissingDensity_def]
    refine measurable_const.mul ?_
    have heq :
        (fun yMis : MissingCoord obsMask → ℝ ↦
          ∫⁻ θ, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
            ∂(normalInverseWishartMeasure μ₀ τ m Λ)) =
        fun yMis ↦ ∫⁻ θ,
          (Function.uncurry (incompleteDataJointWeight obsMask yObs) ∘ Prod.swap) (yMis, θ)
          ∂(normalInverseWishartMeasure μ₀ τ m Λ) := by
      funext yMis
      exact lintegral_congr fun θ ↦ (incompleteDataJointWeight_def obsMask yObs θ yMis).symm
    rw [heq]
    exact ((measurable_incompleteDataJointWeight_uncurry obsMask yObs).comp
      measurable_swap).lintegral_prod_right'
  · have hzero : normalInverseWishartMeasure μ₀ τ m Λ = 0 := by
      by_cases hτ : 0 < τ
      · by_cases hm : ((q + 1 : ℕ) : ℝ) - 1 < m
        · have hΛ : ¬ Λ.PosDef := fun h ↦ hvalid ⟨hτ, hm, h⟩
          exact normalInverseWishartMeasure_of_not_posDef μ₀ τ m hΛ
        · exact normalInverseWishartMeasure_of_le μ₀ τ Λ (not_lt.mp hm)
      · exact normalInverseWishartMeasure_of_tau_nonpos μ₀ (not_lt.mp hτ) m Λ
    rw [jmMissingDensity_def, hzero]
    simp [measurable_const]

/-- Strict positivity of `jmMissingDensity` at every missing-data configuration `yMis`. -/
theorem jmMissingDensity_pos {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (q : ℝ) < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) (yMis : MissingCoord obsMask → ℝ) :
    0 < jmMissingDensity obsMask yObs μ₀ τ m Λ yMis := by
  have hm' : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  rw [jmMissingDensity_eq_niwMarginal obsMask yObs μ₀ hτ hm hΛ]
  refine ENNReal.mul_pos ?_ ?_
  · exact ENNReal.inv_ne_zero.mpr (incompleteDataPartition_lt_top' obsMask yObs μ₀ hτ hm hΛ).ne
  · exact (ENNReal.ofReal_pos.mpr
      (niwMarginalLikelihoodReal_pos μ₀ hτ hm' hΛ (completeDataMatrix obsMask yObs yMis))).ne'

/-- Finiteness of `jmMissingDensity` at every missing-data configuration `yMis`. -/
theorem jmMissingDensity_ne_top {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (q : ℝ) < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) (yMis : MissingCoord obsMask → ℝ) :
    jmMissingDensity obsMask yObs μ₀ τ m Λ yMis ≠ ⊤ := by
  rw [jmMissingDensity_eq_niwMarginal obsMask yObs μ₀ hτ hm hΛ]
  refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
  exact ENNReal.inv_ne_top.mpr (incompleteDataPartition_pos' obsMask yObs μ₀ hτ hm hΛ).ne'

/-- **Closed-form density theorem for the joint modeling posterior predictive distribution**:
`jmMissingPredictive obsMask yObs μ₀ τ m Λ = volume.withDensity (jmMissingDensity ...)`. -/
theorem jmMissingPredictive_eq_withDensity {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : (q : ℝ) < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) :
    jmMissingPredictive obsMask yObs μ₀ τ m Λ =
      volume.withDensity (jmMissingDensity obsMask yObs μ₀ τ m Λ) := by
  have hm' : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  have : IsProbabilityMeasure (normalInverseWishartMeasure μ₀ τ m Λ) :=
    isProbabilityMeasure_normalInverseWishartMeasure μ₀ hτ hm' hΛ
  let π := normalInverseWishartMeasure μ₀ τ m Λ
  have hunc : Measurable fun p : JointParam q × (MissingCoord obsMask → ℝ) ↦
      completeDataLikelihood (completeDataMatrix obsMask yObs p.2) p.1 := by
    have heq : (fun p : JointParam q × (MissingCoord obsMask → ℝ) ↦
          completeDataLikelihood (completeDataMatrix obsMask yObs p.2) p.1) =
        Function.uncurry (incompleteDataJointWeight obsMask yObs) :=
      funext fun p ↦ (incompleteDataJointWeight_def obsMask yObs p.1 p.2).symm
    rw [heq]
    exact measurable_incompleteDataJointWeight_uncurry obsMask yObs
  let L : JointParam q → ℝ≥0∞ := fun θ ↦
    ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume
  have hL_meas : Measurable L := hunc.lintegral_prod_right'
  ext s hs
  have hker_meas : Measurable fun θ : JointParam q ↦ jointImputationKernel obsMask yObs θ s :=
    Kernel.measurable_coe _ hs
  rw [jmMissingPredictive_apply obsMask yObs μ₀ τ m Λ hs,
    niwIncompleteDataPosterior_def, bayesPosterior_def, withDensity_incompleteDataMarginal_univ,
    lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul₀ hL_meas.aemeasurable hker_meas.aemeasurable]
  have hintegrand : ∀ θ : JointParam q,
      L θ * jointImputationKernel obsMask yObs θ s =
        ∫⁻ yMis, s.indicator (fun yMis ↦
          completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ) yMis ∂volume := by
    intro θ
    by_cases hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef
    · have hpos : 0 < L θ := lintegral_completeDataLikelihood_yMis_pos obsMask yObs hS
      have htop : L θ < ⊤ := lintegral_completeDataLikelihood_yMis_lt_top obsMask yObs hS
      rw [jointImputationKernel_of_posDef obsMask yObs hS, bayesPosterior_apply,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        withDensity_apply _ hs, ← lintegral_indicator hs, ← mul_assoc,
        ENNReal.mul_inv_cancel hpos.ne' htop.ne, one_mul]
    · have hzero_fn : (fun yMis ↦
          completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ) = 0 := by
        funext yMis
        exact completeDataLikelihood_of_not_posDef _ hS
      have hL_zero : L θ = 0 := by simp only [L, hzero_fn]; exact lintegral_zero
      rw [hL_zero, zero_mul]
      simp [hzero_fn]
  simp_rw [Pi.mul_apply, hintegrand]
  have hunc_meas : Measurable (Function.uncurry fun (θ : JointParam q)
      (yMis : MissingCoord obsMask → ℝ) ↦
        s.indicator (fun yMis ↦
          completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ) yMis) := by
    have heq : (Function.uncurry fun (θ : JointParam q) (yMis : MissingCoord obsMask → ℝ) ↦
          s.indicator (fun yMis ↦
            completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ) yMis) =
        (Set.univ ×ˢ s).indicator (Function.uncurry (incompleteDataJointWeight obsMask yObs)) := by
      funext ⟨θ, yMis⟩
      by_cases hy : yMis ∈ s
      · have hmem : (θ, yMis) ∈ (Set.univ ×ˢ s) := ⟨Set.mem_univ θ, hy⟩
        simp [Set.indicator_of_mem hy, Set.indicator_of_mem hmem, incompleteDataJointWeight_def]
      · have hmem : (θ, yMis) ∉ (Set.univ ×ˢ s) := fun h ↦ hy h.2
        simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem]
    rw [heq]
    exact (measurable_incompleteDataJointWeight_uncurry obsMask yObs).indicator
      (MeasurableSet.univ.prod hs)
  rw [lintegral_lintegral_swap hunc_meas.aemeasurable]
  have hinner_ind : ∀ yMis : MissingCoord obsMask → ℝ,
      (∫⁻ θ, s.indicator (fun yMis ↦
          completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ) yMis ∂π) =
        s.indicator (fun yMis ↦ ∫⁻ θ,
          completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂π) yMis := by
    intro yMis
    by_cases hy : yMis ∈ s
    · simp only [Set.indicator_of_mem hy]
    · simp only [Set.indicator_of_notMem hy, lintegral_zero]
  dsimp only [π] at hinner_ind
  simp_rw [hinner_ind]
  have hind_meas : Measurable fun yMis : MissingCoord obsMask → ℝ ↦
      s.indicator (fun yMis ↦ ∫⁻ θ,
        completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂π) yMis :=
    Measurable.indicator (hunc.comp measurable_swap).lintegral_prod_right' hs
  dsimp only [π] at hind_meas
  rw [← lintegral_const_mul _ hind_meas, withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun yMis ↦ ?_
  by_cases hy : yMis ∈ s
  · simp [hy, jmMissingDensity_apply]
  · simp [hy]

end JointModelingPredictive

end Papers.arxiv_2208_12930
