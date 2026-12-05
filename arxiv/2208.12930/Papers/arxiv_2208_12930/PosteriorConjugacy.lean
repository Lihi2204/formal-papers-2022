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

public import Papers.arxiv_2208_12930.PriorFactorization

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

/-!
# Normal--Inverse-Wishart Posterior Conjugacy and Incomplete-Data Partition Bounds

Formalizes the Bayesian posterior calculations needed for the Normal--Inverse-Wishart (NIW) joint
model and variable-wise regression conditionals in Cai, van Buuren, and Vink
(`arXiv:2208.12930v1`, Sections 2–4):

1. **Normalized Bayes posterior**: `bayesPosterior`, probability-measure normalization when the
   marginal normalizing constant is positive and finite, and direct identification of conjugate
   posteriors via `bayesPosterior_eq_of_withDensity_smul`.
2. **Complete-data NIW conjugacy**: closed-form hyperparameter updates (`niwPostTau`,
   `niwPostMean`, `niwPostDf`, `niwPostScatter`), positive marginal likelihood
   `niwMarginalLikelihoodReal`, and exact conjugacy `niw_posterior_eq_normalInverseWishart`.
3. **Incomplete-data carriers and partition bounds**: canonical missing-pattern index types
   (`MissingCoord`, `ColMissingIndex`, `ColObservedIndex`), complete-data assembly
   (`completeDataRow`, `completeDataMatrix`), and strict positivity and finiteness of the joint
   NIW incomplete-data marginal partition integral (`incompleteDataPartition_pos`,
   `incompleteDataPartition_lt_top`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section BayesPosterior

/-- Normalized Bayesian posterior measure obtained by reweighting `prior` by likelihood `lik` and
dividing by the marginal normalizing constant `(prior.withDensity lik) Set.univ`. -/
def bayesPosterior {Θ : Type*} [MeasurableSpace Θ] (prior : Measure Θ) (lik : Θ → ℝ≥0∞) :
    Measure Θ :=
  ((prior.withDensity lik) Set.univ)⁻¹ • (prior.withDensity lik)

theorem bayesPosterior_def {Θ : Type*} [MeasurableSpace Θ] (prior : Measure Θ)
    (lik : Θ → ℝ≥0∞) :
    bayesPosterior prior lik =
      ((prior.withDensity lik) Set.univ)⁻¹ • (prior.withDensity lik) := by
  unfold bayesPosterior; rfl

@[simp]
theorem bayesPosterior_apply {Θ : Type*} [MeasurableSpace Θ] (prior : Measure Θ)
    (lik : Θ → ℝ≥0∞) (s : Set Θ) :
    bayesPosterior prior lik s =
      ((prior.withDensity lik) Set.univ)⁻¹ * (prior.withDensity lik) s := by
  unfold bayesPosterior; rfl

/-- When the marginal normalizing constant `(prior.withDensity lik) Set.univ` is strictly positive
and finite, `bayesPosterior prior lik` is a probability measure. -/
theorem isProbabilityMeasure_bayesPosterior {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (lik : Θ → ℝ≥0∞)
    (hpos : 0 < (prior.withDensity lik) Set.univ)
    (htop : (prior.withDensity lik) Set.univ ≠ ⊤) :
    IsProbabilityMeasure (bayesPosterior prior lik) :=
  ⟨by rw [bayesPosterior_apply, ENNReal.inv_mul_cancel hpos.ne' htop]⟩

/-- If `prior.withDensity lik` equals a positive real multiple of a probability measure `target`,
then the normalized Bayes posterior `bayesPosterior prior lik` equals `target`. -/
theorem bayesPosterior_eq_of_withDensity_smul {Θ : Type*} [MeasurableSpace Θ]
    (prior target : Measure Θ) (lik : Θ → ℝ≥0∞) {c : ℝ} (hc : 0 < c)
    [IsProbabilityMeasure target]
    (h : prior.withDensity lik = ENNReal.ofReal c • target) :
    bayesPosterior prior lik = target := by
  have huniv : (prior.withDensity lik) Set.univ = ENNReal.ofReal c := by
    rw [h, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [bayesPosterior_def, huniv, h, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_smul]

end BayesPosterior

section CompleteDataConjugacy

private lemma measurable_matrix_inv {p : ℕ} :
    Measurable fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

private lemma measurable_toEuclideanLin_comp {X : Type*} [MeasurableSpace X] {p : ℕ}
    {M : X → Matrix (Fin p) (Fin p) ℝ} (hM : Measurable M)
    {v : X → EuclideanSpace ℝ (Fin p)} (hv : Measurable v) :
    Measurable fun x ↦ (M x).toEuclideanLin (v x) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun r ↦ ?_)
  change Measurable fun x ↦ ∑ k : Fin p, M x r k * (v x).ofLp k
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply r).comp hM)).mul
    ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hv))

/-- Posterior sample-size precision `τₙ = τ + n` under `n` complete observations. -/
def niwPostTau (τ : ℝ) (n : ℕ) : ℝ := τ + n

theorem niwPostTau_def (τ : ℝ) (n : ℕ) : niwPostTau τ n = τ + n := by unfold niwPostTau; rfl

theorem niwPostTau_pos {τ : ℝ} (hτ : 0 < τ) (n : ℕ) : 0 < niwPostTau τ n := by
  rw [niwPostTau_def]
  positivity

/-- Posterior mean `μₙ = (τ + n)⁻¹ (τ μ₀ + ∑ i, Y i)` under `n` complete observations. -/
def niwPostMean {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) : EuclideanSpace ℝ (Fin (q + 1)) :=
  (τ + n)⁻¹ • (τ • μ₀ + ∑ i, Y i)

theorem niwPostMean_def {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    niwPostMean μ₀ τ Y = (τ + n)⁻¹ • (τ • μ₀ + ∑ i, Y i) := by unfold niwPostMean; rfl

/-- Posterior degrees of freedom `mₙ = m + n` under `n` complete observations. -/
def niwPostDf (m : ℝ) (n : ℕ) : ℝ := m + n

theorem niwPostDf_def (m : ℝ) (n : ℕ) : niwPostDf m n = m + n := by unfold niwPostDf; rfl

theorem niwPostDf_gt {q : ℕ} {m : ℝ} (hm : ((q + 1 : ℕ) : ℝ) - 1 < m) (n : ℕ) :
    ((q + 1 : ℕ) : ℝ) - 1 < niwPostDf m n := by
  rw [niwPostDf_def]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Posterior scale matrix
`Λₙ = Λ + τ (μ₀ - μₙ)(μ₀ - μₙ)ᵀ + ∑ i, (Y i - μₙ)(Y i - μₙ)ᵀ`. -/
def niwPostScatter {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Λ + τ • Matrix.vecMulVec (μ₀ - niwPostMean μ₀ τ Y).ofLp
      (μ₀ - niwPostMean μ₀ τ Y).ofLp +
    ∑ i, Matrix.vecMulVec (Y i - niwPostMean μ₀ τ Y).ofLp
      (Y i - niwPostMean μ₀ τ Y).ofLp

theorem niwPostScatter_def {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    niwPostScatter μ₀ τ Λ Y =
      Λ + τ • Matrix.vecMulVec (μ₀ - niwPostMean μ₀ τ Y).ofLp
          (μ₀ - niwPostMean μ₀ τ Y).ofLp +
        ∑ i, Matrix.vecMulVec (Y i - niwPostMean μ₀ τ Y).ofLp
          (Y i - niwPostMean μ₀ τ Y).ofLp := by unfold niwPostScatter; rfl

/-- The posterior NIW scale matrix `niwPostScatter` is positive definite whenever `0 < τ` and
`Λ.PosDef`. -/
theorem posDef_niwPostScatter {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    {τ : ℝ} (hτ : 0 < τ) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    (niwPostScatter μ₀ τ Λ Y).PosDef := by
  rw [niwPostScatter_def]
  have h1 : (τ • Matrix.vecMulVec (μ₀ - niwPostMean μ₀ τ Y).ofLp
      (μ₀ - niwPostMean μ₀ τ Y).ofLp).PosSemidef := by
    simpa [star_trivial] using
      (Matrix.posSemidef_vecMulVec_self_star (μ₀ - niwPostMean μ₀ τ Y).ofLp).smul hτ.le
  have h2 : (∑ i : Fin n, Matrix.vecMulVec (Y i - niwPostMean μ₀ τ Y).ofLp
      (Y i - niwPostMean μ₀ τ Y).ofLp).PosSemidef := by
    refine Finset.sum_induction _
      (fun M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun i _ ↦ ?_
    simpa [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (Y i - niwPostMean μ₀ τ Y).ofLp
  exact (hΛ.add_posSemidef h1).add_posSemidef h2

/-- Complete-data i.i.d. multivariate normal likelihood `∏ i, p(Y i | μ, Σ)`, guarded to vanish
when `θ.2` is not positive definite. -/
def completeDataLikelihood {q n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1)))
    (θ : JointParam q) : ℝ≥0∞ :=
  by
    classical
    exact if (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef then
      ∏ i : Fin n, multivariateGaussianPDF θ.1
        (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Y i)
    else 0

theorem completeDataLikelihood_def {q n : ℕ} (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1)))
    (θ : JointParam q) :
    completeDataLikelihood Y θ =
      by
        classical
        exact if (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef then
          ∏ i : Fin n, multivariateGaussianPDF θ.1
            (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Y i)
        else 0 := by unfold completeDataLikelihood; rfl

@[simp]
theorem completeDataLikelihood_of_posDef {q n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) {θ : JointParam q}
    (hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    completeDataLikelihood Y θ =
      ∏ i : Fin n, multivariateGaussianPDF θ.1
        (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Y i) := by
  classical
  rw [completeDataLikelihood_def, ite_eq_left hS]

@[simp]
theorem completeDataLikelihood_of_not_posDef {q n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) {θ : JointParam q}
    (hS : ¬ (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef) :
    completeDataLikelihood Y θ = 0 := by
  classical
  rw [completeDataLikelihood_def, ite_eq_right hS]

/-- Joint measurability of `completeDataLikelihood` in the data matrix `Y` and joint parameter
`θ`. -/
theorem measurable_uncurry_completeDataLikelihood (q n : ℕ) :
    Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      completeDataLikelihood p.1 p.2 := by
  classical
  have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      completeDataLikelihood p.1 p.2) = fun p ↦
        if (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef then
          ∏ i : Fin n, multivariateGaussianPDF p.2.1
            (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (p.1 i)
        else 0 := funext fun p ↦ completeDataLikelihood_def p.1 p.2
  rw [heq]
  have hpos_set : MeasurableSet
      {p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q |
        (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef} :=
    (measurableSet_posDefMatrix (q + 1)).preimage (measurable_snd.comp measurable_snd)
  refine Measurable.ite hpos_set ?_ measurable_const
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  have hm_S : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
    continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_snd)
  have hdet : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).det :=
    (Continuous.matrix_det continuous_id).measurable.comp hm_S
  have hinv : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹ :=
    measurable_matrix_inv.comp hm_S
  have hdiff : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      p.1 i - p.2.1 :=
    ((measurable_pi_apply i).comp measurable_fst).sub (measurable_fst.comp measurable_snd)
  have hquad : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      ⟪p.1 i - p.2.1,
        (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹.toEuclideanLin (p.1 i - p.2.1)⟫ :=
    continuous_inner.measurable.comp (hdiff.prodMk (measurable_toEuclideanLin_comp hinv hdiff))
  have hreal : Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      multivariateGaussianPDFReal p.2.1
        (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (p.1 i) := by
    simp only [multivariateGaussianPDFReal_def]
    exact (measurable_const.mul (hdet.pow_const (-(1 : ℝ) / 2))).mul
      (Real.measurable_exp.comp (hquad.neg.div_const 2))
  have heq_pdf : (fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
      multivariateGaussianPDF p.2.1 (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (p.1 i)) =
      fun p ↦ ENNReal.ofReal (multivariateGaussianPDFReal p.2.1
        (p.2.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (p.1 i)) :=
    funext fun p ↦ congr_fun (multivariateGaussianPDF_def _ _) _
  rw [heq_pdf]
  exact hreal.ennreal_ofReal

@[fun_prop]
theorem measurable_completeDataLikelihood {q n : ℕ}
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    Measurable (completeDataLikelihood Y) :=
  (measurable_uncurry_completeDataLikelihood q n).comp (measurable_const.prodMk measurable_id)

/-- Closed-form marginal likelihood constant of the Normal--Inverse-Wishart model under `n`
complete `(q + 1)`-dimensional Gaussian observations `Y`. -/
def niwMarginalLikelihoodReal {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) (τ m : ℝ)
    (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) : ℝ :=
  Real.pi ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) *
    (multivariateGamma (q + 1) ((m + n) / 2) / multivariateGamma (q + 1) (m / 2)) *
    (Λ.det ^ (m / 2) / (niwPostScatter μ₀ τ Λ Y).det ^ ((m + n) / 2)) *
    (τ / (τ + n)) ^ (((q + 1 : ℕ) : ℝ) / 2)

theorem niwMarginalLikelihoodReal_def {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    (τ m : ℝ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    niwMarginalLikelihoodReal μ₀ τ m Λ Y =
      Real.pi ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) *
        (multivariateGamma (q + 1) ((m + n) / 2) / multivariateGamma (q + 1) (m / 2)) *
        (Λ.det ^ (m / 2) / (niwPostScatter μ₀ τ Λ Y).det ^ ((m + n) / 2)) *
        (τ / (τ + n)) ^ (((q + 1 : ℕ) : ℝ) / 2) := by
  unfold niwMarginalLikelihoodReal
  rfl

/-- On the valid hyperparameter domain, `niwMarginalLikelihoodReal` is strictly positive. -/
theorem niwMarginalLikelihoodReal_pos {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    {τ m : ℝ} (hτ : 0 < τ) (hm : ((q + 1 : ℕ) : ℝ) - 1 < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    0 < niwMarginalLikelihoodReal μ₀ τ m Λ Y := by
  rw [niwMarginalLikelihoodReal_def]
  have hpi : 0 < Real.pi ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  have hm1 : (((q + 1 : ℕ) : ℝ) - 1) / 2 < m / 2 := by linarith
  have hm2 : (((q + 1 : ℕ) : ℝ) - 1) / 2 < (m + n) / 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg1 : 0 < multivariateGamma (q + 1) (m / 2) := multivariateGamma_pos hm1
  have hg2 : 0 < multivariateGamma (q + 1) ((m + n) / 2) := multivariateGamma_pos hm2
  have hΛ_det : 0 < Λ.det := hΛ.det_pos
  have hΛn_det : 0 < (niwPostScatter μ₀ τ Λ Y).det :=
    (posDef_niwPostScatter μ₀ hτ hΛ Y).det_pos
  have hτ_pos : 0 < τ / (τ + n) := div_pos hτ (by positivity)
  positivity

private lemma trace_vecMulVec_mul_eq_inner {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    Matrix.trace (Matrix.vecMulVec v.ofLp v.ofLp * M) = ⟪v, M.toEuclideanLin v⟫ := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]

private lemma inner_symm_mul_left_comm {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪v, M.toEuclideanLin u⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M i j = M j i := congr_fun (congr_fun hM j) i
  rw [hij]
  ring

private lemma niw_exponent_identity {q n : ℕ} (μ₀ : EuclideanSpace ℝ (Fin (q + 1)))
    {τ : ℝ} (hτ : 0 < τ) (Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) (μ : EuclideanSpace ℝ (Fin (q + 1)))
    {S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hS : S.PosDef) :
    Matrix.trace (Λ * S⁻¹) +
        τ * ⟪μ - μ₀, S⁻¹.toEuclideanLin (μ - μ₀)⟫ +
        ∑ i : Fin n, ⟪Y i - μ, S⁻¹.toEuclideanLin (Y i - μ)⟫ =
      Matrix.trace (niwPostScatter μ₀ τ Λ Y * S⁻¹) +
        (τ + n) * ⟪μ - niwPostMean μ₀ τ Y, S⁻¹.toEuclideanLin (μ - niwPostMean μ₀ τ Y)⟫ := by
  let μn := niwPostMean μ₀ τ Y
  let d := μn - μ
  have hSinv_sym : S⁻¹.IsSymm := hS.inv.isHermitian
  have hquad_exp : ∀ x : EuclideanSpace ℝ (Fin (q + 1)),
      ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ =
        ⟪x - μn, S⁻¹.toEuclideanLin (x - μn)⟫ +
          2 * ⟪x - μn, S⁻¹.toEuclideanLin d⟫ +
          ⟪d, S⁻¹.toEuclideanLin d⟫ := fun x ↦ by
    have hx : x - μ = (x - μn) + d := by dsimp [d]; abel
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_symm_mul_left_comm hSinv_sym d (x - μn)]
    ring
  have hμ₀_sym : ⟪μ - μ₀, S⁻¹.toEuclideanLin (μ - μ₀)⟫ =
      ⟪μ₀ - μ, S⁻¹.toEuclideanLin (μ₀ - μ)⟫ := by
    have hneg : μ - μ₀ = -(μ₀ - μ) := (neg_sub μ₀ μ).symm
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hd_sym : ⟪d, S⁻¹.toEuclideanLin d⟫ =
      ⟪μ - μn, S⁻¹.toEuclideanLin (μ - μn)⟫ := by
    have hneg : d = -(μ - μn) := by dsimp [d]; abel
    rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hsum_zero : τ • (μ₀ - μn) + ∑ i : Fin n, (Y i - μn) = 0 := by
    have hτn : τ + n ≠ 0 := by positivity
    calc τ • (μ₀ - μn) + ∑ i : Fin n, (Y i - μn)
        = (τ • μ₀ + ∑ i : Fin n, Y i) - (τ • μn + ∑ _i : Fin n, μn) := by
          simp only [smul_sub, Finset.sum_sub_distrib]; abel
      _ = (τ • μ₀ + ∑ i : Fin n, Y i) - (τ + n) • μn := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]
      _ = 0 := by
          dsimp [μn]
          rw [niwPostMean_def, smul_smul, mul_inv_cancel₀ hτn, one_smul, sub_self]
  have hcross_zero :
      τ * (2 * ⟪μ₀ - μn, S⁻¹.toEuclideanLin d⟫) +
        ∑ i : Fin n, (2 * ⟪Y i - μn, S⁻¹.toEuclideanLin d⟫) = 0 := by
    calc τ * (2 * ⟪μ₀ - μn, S⁻¹.toEuclideanLin d⟫) +
          ∑ i : Fin n, (2 * ⟪Y i - μn, S⁻¹.toEuclideanLin d⟫)
        = 2 * (⟪τ • (μ₀ - μn), S⁻¹.toEuclideanLin d⟫ +
            ⟪∑ i : Fin n, (Y i - μn), S⁻¹.toEuclideanLin d⟫) := by
          rw [← Finset.mul_sum, real_inner_smul_left, ← sum_inner]; ring
      _ = 2 * ⟪τ • (μ₀ - μn) + ∑ i : Fin n, (Y i - μn), S⁻¹.toEuclideanLin d⟫ := by
          rw [inner_add_left]
      _ = 0 := by rw [hsum_zero, inner_zero_left, mul_zero]
  have htrace_diff :
      Matrix.trace (niwPostScatter μ₀ τ Λ Y * S⁻¹) =
        Matrix.trace (Λ * S⁻¹) +
          τ * ⟪μ₀ - μn, S⁻¹.toEuclideanLin (μ₀ - μn)⟫ +
          ∑ i : Fin n, ⟪Y i - μn, S⁻¹.toEuclideanLin (Y i - μn)⟫ := by
    rw [niwPostScatter_def, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum]
    simp only [smul_eq_mul, trace_vecMulVec_mul_eq_inner]
    rfl
  rw [htrace_diff, hμ₀_sym, hquad_exp μ₀]
  simp_rw [hquad_exp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hd_sym]
  linear_combination hcross_zero

private lemma smul_matrix_inv_pos {p : ℕ} {r : ℝ} (hr : r ≠ 0) (M : Matrix (Fin p) (Fin p) ℝ) :
    (r • M)⁻¹ = r⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul,
      Matrix.mul_nonsing_inv M hM]
  · have hdet : ¬ IsUnit (r • M).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact fun hu ↦ hM (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hM, smul_zero]

private lemma smul_toEuclideanLin_eq {p : ℕ} (r : ℝ) (M : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    (r • M).toEuclideanLin v = r • M.toEuclideanLin v := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Pointwise density product identity for Normal--Inverse-Wishart conjugacy. -/
theorem niw_pdf_mul_completeDataLikelihood {q n : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ)
    (hm : ((q + 1 : ℕ) : ℝ) - 1 < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) (θ : JointParam q) :
    normalInverseWishartPDF μ₀ τ m Λ θ * completeDataLikelihood Y θ =
      ENNReal.ofReal (niwMarginalLikelihoodReal μ₀ τ m Λ Y) *
        normalInverseWishartPDF (niwPostMean μ₀ τ Y) (niwPostTau τ n) (niwPostDf m n)
          (niwPostScatter μ₀ τ Λ Y) θ := by
  by_cases hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef
  · have hτn : 0 < niwPostTau τ n := niwPostTau_pos hτ n
    have hmn : ((q + 1 : ℕ) : ℝ) - 1 < niwPostDf m n := niwPostDf_gt hm n
    have hΛn : (niwPostScatter μ₀ τ Λ Y).PosDef := posDef_niwPostScatter μ₀ hτ hΛ Y
    have hC_nonneg : 0 ≤ niwMarginalLikelihoodReal μ₀ τ m Λ Y :=
      (niwMarginalLikelihoodReal_pos μ₀ hτ hm hΛ Y).le
    rw [completeDataLikelihood_of_posDef Y hS, normalInverseWishartPDF_def,
      normalInverseWishartPDF_def]
    have hprod_ofReal :
        (∏ i : Fin n, multivariateGaussianPDF θ.1
            (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Y i)) =
          ENNReal.ofReal (∏ i : Fin n, multivariateGaussianPDFReal θ.1
            (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (Y i)) := by
      simp_rw [multivariateGaussianPDF_def]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        multivariateGaussianPDFReal_nonneg _ _ _).symm
    rw [hprod_ofReal,
      ← ENNReal.ofReal_mul (normalInverseWishartPDFReal_nonneg _ _ _ _ _),
      ← ENNReal.ofReal_mul hC_nonneg]
    congr 1
    set S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
    set Λn := niwPostScatter μ₀ τ Λ Y
    set μn := niwPostMean μ₀ τ Y
    rw [normalInverseWishartPDFReal_of_posDef μ₀ hτ hm hΛ hS,
      normalInverseWishartPDFReal_of_posDef μn hτn hmn hΛn hS,
      inverseWishartPDFReal_of_posDef m Λ hS,
      inverseWishartPDFReal_of_posDef (niwPostDf m n) Λn hS,
      multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    simp_rw [multivariateGaussianPDFReal_def]
    rw [niwMarginalLikelihoodReal_def, niwPostTau_def, niwPostDf_def]
    have hinv1 : (τ⁻¹ • S_mat)⁻¹ = τ • S_mat⁻¹ := by
      rw [smul_matrix_inv_pos (inv_ne_zero hτ.ne'), inv_inv]
    have hτn_pos : 0 < τ + n := by positivity
    have hinv2 : ((τ + n)⁻¹ • S_mat)⁻¹ = (τ + n) • S_mat⁻¹ := by
      rw [smul_matrix_inv_pos (inv_ne_zero hτn_pos.ne'), inv_inv]
    have hdet1 : (τ⁻¹ • S_mat).det = (τ⁻¹) ^ (q + 1) * S_mat.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    have hdet2 : ((τ + n)⁻¹ • S_mat).det = ((τ + n)⁻¹) ^ (q + 1) * S_mat.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    have hprod_gauss :
        (∏ i : Fin n, ((2 * Real.pi) ^ (-(Fintype.card (Fin (q + 1)) : ℝ) / 2) *
            S_mat.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪Y i - θ.1, S_mat⁻¹.toEuclideanLin (Y i - θ.1)⟫ / 2))) =
          ((2 * Real.pi) ^ (-(Fintype.card (Fin (q + 1)) : ℝ) / 2) *
              S_mat.det ^ (-(1 : ℝ) / 2)) ^ n *
            Real.exp (-(∑ i : Fin n,
              ⟪Y i - θ.1, S_mat⁻¹.toEuclideanLin (Y i - θ.1)⟫) / 2) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin n,
        ← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hprod_gauss, hdet1, hdet2]
    have hexp_comb :
        Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 2) *
            Real.exp (-⟪θ.1 - μ₀, (τ⁻¹ • S_mat)⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ / 2) *
            Real.exp (-(∑ i : Fin n,
              ⟪Y i - θ.1, S_mat⁻¹.toEuclideanLin (Y i - θ.1)⟫) / 2) =
          Real.exp (-Matrix.trace (Λn * S_mat⁻¹) / 2) *
            Real.exp (-⟪θ.1 - μn, ((τ + n)⁻¹ • S_mat)⁻¹.toEuclideanLin (θ.1 - μn)⟫ / 2) := by
      rw [hinv1, hinv2]
      simp only [smul_toEuclideanLin_eq, real_inner_smul_right, ← Real.exp_add]
      congr 1
      linarith [niw_exponent_identity μ₀ hτ Λ Y θ.1 hS]
    have hdetS_pos : 0 < S_mat.det := hS.det_pos
    have h2pi_pow :
        ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2)) ^ n =
          (2 : ℝ) ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) *
            Real.pi ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ _), ← Real.rpow_mul (by positivity),
        Real.mul_rpow (by positivity) Real.pi_pos.le]
      congr 2 <;> push_cast <;> ring
    have hdetS_pow :
        S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
            ((τ⁻¹) ^ (q + 1) * S_mat.det) ^ (-(1 : ℝ) / 2) *
            (S_mat.det ^ (-(1 : ℝ) / 2)) ^ n =
          ((τ⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) *
            (S_mat.det ^ (-((m + n + (q + 1 : ℕ) + 1) / 2)) * S_mat.det ^ (-(1 : ℝ) / 2)) := by
      rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hτ.le) _) hdetS_pos.le,
        ← Real.rpow_natCast (S_mat.det ^ _), ← Real.rpow_mul hdetS_pos.le,
        ← mul_assoc, mul_comm _ (((τ⁻¹) ^ (q + 1)) ^ _), mul_assoc, mul_assoc,
        ← Real.rpow_add hdetS_pos, ← Real.rpow_add hdetS_pos]
      congr 1
      rw [← Real.rpow_add hdetS_pos]
      congr 1
      push_cast
      ring
    have hdetS_pow2 :
        (((τ + n)⁻¹) ^ (q + 1) * S_mat.det) ^ (-(1 : ℝ) / 2) =
          (((τ + n)⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) * S_mat.det ^ (-(1 : ℝ) / 2) :=
      Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hτn_pos.le) _) hdetS_pos.le
    have hτ_pow :
        ((τ⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) =
          (τ / (τ + n)) ^ (((q + 1 : ℕ) : ℝ) / 2) *
            (((τ + n)⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) := by
      have h1 : ∀ {x : ℝ}, 0 < x →
          ((x⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) = x ^ (((q + 1 : ℕ) : ℝ) / 2) := fun {x} hx ↦ by
        rw [← Real.rpow_natCast x⁻¹ (q + 1), ← Real.rpow_mul (inv_nonneg.mpr hx.le),
          Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
        congr 1
        ring
      rw [h1 hτ, h1 hτn_pos, Real.div_rpow hτ.le hτn_pos.le]
      field_simp [(Real.rpow_pos_of_pos hτn_pos _).ne']
    have h2_pow :
        (2 : ℝ) ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) =
          ((2 : ℝ) ^ ((m + n) * (q + 1 : ℕ) / 2))⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_add (by positivity)]
      congr 1
      push_cast
      ring
    have hm1 : (((q + 1 : ℕ) : ℝ) - 1) / 2 < m / 2 := by linarith
    have hm2 : (((q + 1 : ℕ) : ℝ) - 1) / 2 < (m + n) / 2 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hg1 : multivariateGamma (q + 1) (m / 2) ≠ 0 := (multivariateGamma_pos hm1).ne'
    have hg2 : multivariateGamma (q + 1) ((m + n) / 2) ≠ 0 := (multivariateGamma_pos hm2).ne'
    have hΛn_det : Λn.det ^ ((m + n) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hΛn.det_pos _).ne'
    simp only [Fintype.card_fin]
    change (Λ.det ^ (m / 2) * S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
            Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 2) /
          ((2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * multivariateGamma (q + 1) (m / 2))) *
          ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
            ((τ⁻¹) ^ (q + 1) * S_mat.det) ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪θ.1 - μ₀, (τ⁻¹ • S_mat)⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ / 2)) *
          (((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) * S_mat.det ^ (-(1 : ℝ) / 2)) ^ n *
            Real.exp (-(∑ i : Fin n,
              ⟪Y i - θ.1, S_mat⁻¹.toEuclideanLin (Y i - θ.1)⟫) / 2)) =
        Real.pi ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) *
          (multivariateGamma (q + 1) ((m + n) / 2) / multivariateGamma (q + 1) (m / 2)) *
          (Λ.det ^ (m / 2) / Λn.det ^ ((m + n) / 2)) *
          (τ / (τ + n)) ^ (((q + 1 : ℕ) : ℝ) / 2) *
          (Λn.det ^ ((m + n) / 2) * S_mat.det ^ (-((m + n + (q + 1 : ℕ) + 1) / 2)) *
            Real.exp (-Matrix.trace (Λn * S_mat⁻¹) / 2) /
              ((2 : ℝ) ^ ((m + n) * (q + 1 : ℕ) / 2) *
                multivariateGamma (q + 1) ((m + n) / 2)) *
            ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
              (((τ + n)⁻¹) ^ (q + 1) * S_mat.det) ^ (-(1 : ℝ) / 2) *
              Real.exp (-⟪θ.1 - μn, ((τ + n)⁻¹ • S_mat)⁻¹.toEuclideanLin (θ.1 - μn)⟫ / 2)))
    calc _
        = (Λ.det ^ (m / 2) / multivariateGamma (q + 1) (m / 2)) *
            (2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
            ((Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 2) *
              Real.exp (-⟪θ.1 - μ₀, (τ⁻¹ • S_mat)⁻¹.toEuclideanLin (θ.1 - μ₀)⟫ / 2) *
              Real.exp (-(∑ i : Fin n,
                ⟪Y i - θ.1, S_mat⁻¹.toEuclideanLin (Y i - θ.1)⟫) / 2))) *
            ((2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2)) ^ n *
            (S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
              ((τ⁻¹) ^ (q + 1) * S_mat.det) ^ (-(1 : ℝ) / 2) *
              (S_mat.det ^ (-(1 : ℝ) / 2)) ^ n) /
            (2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) := by rw [mul_pow]; ring
      _ = (Λ.det ^ (m / 2) / multivariateGamma (q + 1) (m / 2)) *
            (2 * Real.pi) ^ (-((q + 1 : ℕ) : ℝ) / 2) *
            (Real.exp (-Matrix.trace (Λn * S_mat⁻¹) / 2) *
              Real.exp (-⟪θ.1 - μn,
                ((τ + n)⁻¹ • S_mat)⁻¹.toEuclideanLin (θ.1 - μn)⟫ / 2)) *
            Real.pi ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) *
            ((2 : ℝ) ^ (-((n * (q + 1) : ℕ) : ℝ) / 2) / (2 : ℝ) ^ (m * (q + 1 : ℕ) / 2)) *
            ((τ / (τ + n)) ^ (((q + 1 : ℕ) : ℝ) / 2) *
              (((τ + n)⁻¹) ^ (q + 1)) ^ (-(1 : ℝ) / 2) *
              (S_mat.det ^ (-((m + n + (q + 1 : ℕ) + 1) / 2)) *
                S_mat.det ^ (-(1 : ℝ) / 2))) := by
          rw [hexp_comb, h2pi_pow, hdetS_pow, hτ_pow]; ring
      _ = _ := by rw [h2_pow, hdetS_pow2]; field_simp [hg1, hg2, hΛn_det]
  · rw [completeDataLikelihood_of_not_posDef Y hS, mul_zero,
      normalInverseWishartPDF_def, normalInverseWishartPDFReal_of_not_posDef _ _ _ _ hS,
      ENNReal.ofReal_zero, mul_zero]

/-- **Complete-data Normal--Inverse-Wishart posterior conjugacy**: conditioning the prior
`NIW_{q+1}(μ₀, τ, m, Λ)` on `n` complete i.i.d. observations `Y : Fin n → ℝ^{q+1}` yields
`NIW_{q+1}(μₙ, τ + n, m + n, Λₙ)`. -/
theorem niw_posterior_eq_normalInverseWishart {q n : ℕ}
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ)
    (hm : ((q + 1 : ℕ) : ℝ) - 1 < m) {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hΛ : Λ.PosDef) (Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))) :
    bayesPosterior (normalInverseWishartMeasure μ₀ τ m Λ) (completeDataLikelihood Y) =
      normalInverseWishartMeasure (niwPostMean μ₀ τ Y) (niwPostTau τ n) (niwPostDf m n)
        (niwPostScatter μ₀ τ Λ Y) := by
  have hτn : 0 < niwPostTau τ n := niwPostTau_pos hτ n
  have hmn : ((q + 1 : ℕ) : ℝ) - 1 < niwPostDf m n := niwPostDf_gt hm n
  have hΛn : (niwPostScatter μ₀ τ Λ Y).PosDef := posDef_niwPostScatter μ₀ hτ hΛ Y
  have : IsProbabilityMeasure
      (normalInverseWishartMeasure (niwPostMean μ₀ τ Y) (niwPostTau τ n) (niwPostDf m n)
        (niwPostScatter μ₀ τ Λ Y)) :=
    isProbabilityMeasure_normalInverseWishartMeasure _ hτn hmn hΛn
  refine bayesPosterior_eq_of_withDensity_smul _ _ _
    (niwMarginalLikelihoodReal_pos μ₀ hτ hm hΛ Y) ?_
  rw [normalInverseWishartMeasure_eq_withDensity μ₀ hτ hm hΛ,
    ← withDensity_mul _ (measurable_normalInverseWishartPDF μ₀ τ m Λ)
      (measurable_completeDataLikelihood Y)]
  have hfn :
      normalInverseWishartPDF μ₀ τ m Λ * completeDataLikelihood Y =
        ENNReal.ofReal (niwMarginalLikelihoodReal μ₀ τ m Λ Y) •
          normalInverseWishartPDF (niwPostMean μ₀ τ Y) (niwPostTau τ n) (niwPostDf m n)
            (niwPostScatter μ₀ τ Λ Y) :=
    funext fun θ ↦ niw_pdf_mul_completeDataLikelihood μ₀ hτ hm hΛ Y θ
  rw [hfn, withDensity_smul _ (measurable_normalInverseWishartPDF _ _ _ _),
    ← normalInverseWishartMeasure_eq_withDensity _ hτn hmn hΛn]

end CompleteDataConjugacy

section IncompleteDataCarriers

/-- Index subtype of all missing entries `(i, c)` where `obsMask i c = false`. -/
abbrev MissingCoord {n p : ℕ} (obsMask : Fin n → Fin p → Bool) :=
  {c : Fin n × Fin p // obsMask c.1 c.2 = false}

/-- Row indices where column `j` is missing (`obsMask i j = false`). -/
abbrev ColMissingIndex {n p : ℕ} (obsMask : Fin n → Fin p → Bool) (j : Fin p) :=
  {i : Fin n // obsMask i j = false}

/-- Row indices where column `j` is observed (`obsMask i j = true`). -/
abbrev ColObservedIndex {n p : ℕ} (obsMask : Fin n → Fin p → Bool) (j : Fin p) :=
  {i : Fin n // obsMask i j = true}

/-- Assembles row `i` of the complete data matrix from observed matrix `yObs` and missing-entry
vector `yMis`. -/
def completeDataRow {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (yMis : MissingCoord obsMask → ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2 fun c : Fin (q + 1) ↦
    if h : obsMask i c = true then yObs i c
    else yMis ⟨(i, c), Bool.eq_false_iff.mpr h⟩

theorem completeDataRow_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (yMis : MissingCoord obsMask → ℝ) (i : Fin n) :
    completeDataRow obsMask yObs yMis i =
      WithLp.toLp 2 fun c : Fin (q + 1) ↦
        if h : obsMask i c = true then yObs i c
        else yMis ⟨(i, c), Bool.eq_false_iff.mpr h⟩ := by unfold completeDataRow; rfl

@[fun_prop]
theorem measurable_completeDataRow {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (i : Fin n) :
    Measurable fun yMis : MissingCoord obsMask → ℝ ↦
      completeDataRow obsMask yObs yMis i := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun c ↦ ?_)
  by_cases h : obsMask i c = true
  · simp only [dite_eq_left h]; exact measurable_const
  · simp only [dite_eq_right h]
    exact measurable_pi_apply (⟨(i, c), Bool.eq_false_iff.mpr h⟩ : MissingCoord obsMask)

/-- Complete data matrix `Y : Fin n → EuclideanSpace ℝ (Fin (q + 1))` assembled from
`(yObs, yMis)`. -/
def completeDataMatrix {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (yMis : MissingCoord obsMask → ℝ) :
    Fin n → EuclideanSpace ℝ (Fin (q + 1)) :=
  fun i ↦ completeDataRow obsMask yObs yMis i

theorem completeDataMatrix_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (yMis : MissingCoord obsMask → ℝ) :
    completeDataMatrix obsMask yObs yMis =
      fun i ↦ completeDataRow obsMask yObs yMis i := by unfold completeDataMatrix; rfl

@[fun_prop]
theorem measurable_completeDataMatrix {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) :
    Measurable (completeDataMatrix obsMask yObs) :=
  measurable_pi_iff.mpr fun i ↦ measurable_completeDataRow obsMask yObs i

/-- Unnormalized complete-data joint posterior weight `p(Y_obs, Y_mis | θ)` as a function of
`(θ, yMis)`. -/
def incompleteDataJointWeight {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (θ : JointParam q)
    (yMis : MissingCoord obsMask → ℝ) : ℝ≥0∞ :=
  completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ

theorem incompleteDataJointWeight_def {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (θ : JointParam q)
    (yMis : MissingCoord obsMask → ℝ) :
    incompleteDataJointWeight obsMask yObs θ yMis =
      completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ := by
  unfold incompleteDataJointWeight; rfl

@[fun_prop]
theorem measurable_incompleteDataJointWeight_uncurry {n q : ℕ}
    (obsMask : Fin n → Fin (q + 1) → Bool) (yObs : Fin n → Fin (q + 1) → ℝ) :
    Measurable (Function.uncurry (incompleteDataJointWeight obsMask yObs)) := by
  have heq : Function.uncurry (incompleteDataJointWeight obsMask yObs) =
      (fun p : (Fin n → EuclideanSpace ℝ (Fin (q + 1))) × JointParam q ↦
        completeDataLikelihood p.1 p.2) ∘
        fun p : JointParam q × (MissingCoord obsMask → ℝ) ↦
          (completeDataMatrix obsMask yObs p.2, p.1) := rfl
  rw [heq]
  exact (measurable_uncurry_completeDataLikelihood q n).comp
    (((measurable_completeDataMatrix obsMask yObs).comp measurable_snd).prodMk measurable_fst)

end IncompleteDataCarriers

section PartitionBounds

private lemma volume_pi_univ_ne_zero {ι : Type*} [Fintype ι] :
    (volume : Measure (ι → ℝ)) Set.univ ≠ 0 := by
  rw [volume_pi, Measure.pi_univ]
  intro hzero
  rw [Finset.prod_eq_zero_iff] at hzero
  rcases hzero with ⟨_, _, h⟩
  simp at h

/-- Positivity of the joint NIW incomplete-data marginal normalizing constant. -/
theorem incompleteDataPartition_pos {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : ((q + 1 : ℕ) : ℝ) - 1 < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    0 < ∫⁻ θ, ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
      ∂volume ∂(normalInverseWishartMeasure μ₀ τ m Λ) := by
  let F : JointParam q → ℝ≥0∞ := fun θ ↦
    ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume
  have hF_meas : Measurable F :=
    (measurable_incompleteDataJointWeight_uncurry obsMask yObs).lintegral_prod_right'
  refine (lintegral_pos_iff_support hF_meas).mpr ?_
  have hsub : {θ : JointParam q | (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef} ⊆
      Function.support F := by
    intro θ hS
    simp only [Function.mem_support, ne_eq, F]
    have hinner_pos : 0 < ∫⁻ yMis,
        completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume := by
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
      exact (volume_pi_univ_ne_zero (ι := MissingCoord obsMask)).bot_lt
    exact hinner_pos.ne'
  have hpos_cone : normalInverseWishartMeasure μ₀ τ m Λ
      {θ : JointParam q | (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef} = 1 := by
    have := isProbabilityMeasure_normalInverseWishartMeasure μ₀ hτ hm hΛ
    have hmeas_pos : MeasurableSet
        {θ : JointParam q | (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef} :=
      (measurableSet_posDefMatrix (q + 1)).preimage measurable_snd
    have hcompl : normalInverseWishartMeasure μ₀ τ m Λ
        {θ : JointParam q | (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef}ᶜ = 0 := by
      have hpre : {θ : JointParam q |
            (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef}ᶜ =
          Prod.snd ⁻¹' {S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) |
            (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef}ᶜ := rfl
      rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_posDefMatrix (q + 1)).compl,
        map_snd_normalInverseWishartMeasure μ₀ hτ m Λ, inverseWishartMeasure_compl_posDef]
    have hadd := measure_add_measure_compl hmeas_pos (μ := normalInverseWishartMeasure μ₀ τ m Λ)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  rw [pos_iff_ne_zero]
  intro hzero
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞)
        = normalInverseWishartMeasure μ₀ τ m Λ
            {θ : JointParam q | (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef} :=
          hpos_cone.symm
      _ ≤ normalInverseWishartMeasure μ₀ τ m Λ (Function.support F) := measure_mono hsub
      _ = 0 := hzero
  exact one_ne_zero (le_zero_iff.mp h1)

private abbrev RowMis {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) (i : Fin n) :=
  {c : Fin (q + 1) // obsMask i c = false}

private abbrev RowObs {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) (i : Fin n) :=
  {c : Fin (q + 1) // obsMask i c = true}

private def rowSplitEquiv {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) (i : Fin n) :
    RowMis obsMask i ⊕ RowObs obsMask i ≃ Fin (q + 1) where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun c :=
    if h : obsMask i c = true then Sum.inr ⟨c, h⟩
    else Sum.inl ⟨c, Bool.eq_false_iff.mpr h⟩
  left_inv x := by rcases x with ⟨c, hc⟩ | ⟨c, hc⟩ <;> simp [hc]
  right_inv c := by by_cases h : obsMask i c = true <;> simp [h]

private def missingCoordSigmaEquiv {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool) :
    (i : Fin n) × RowMis obsMask i ≃ MissingCoord obsMask where
  toFun p := ⟨(p.1, p.2.1), p.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma lintegral_prod_pi_fin : ∀ {n : ℕ} {E : Fin n → Type*}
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
        lintegral_prod_pi_fin (fun i : Fin n ↦ μ i.succ) (fun i ↦ g i.succ)
          (fun i ↦ hg i.succ),
        Fin.prod_univ_succ]

private lemma trace_mul_nonneg_of_posSemidef {p : ℕ}
    {P Q : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ Matrix.trace (P * Q) := by
  have hQ_herm : Q.IsHermitian := hQ.isHermitian
  let U : Matrix (Fin p) (Fin p) ℝ := hQ_herm.eigenvectorUnitary
  let d : Fin p → ℝ := hQ_herm.eigenvalues
  have hspec : Q = U * Matrix.diagonal d * Uᵀ := by
    have hs := hQ_herm.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hcyc : Matrix.trace (P * Q) = Matrix.trace ((Uᵀ * P * U) * Matrix.diagonal d) := by
    rw [hspec]
    calc Matrix.trace (P * (U * Matrix.diagonal d * Uᵀ))
        = Matrix.trace ((P * U * Matrix.diagonal d) * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᵀ * (P * U * Matrix.diagonal d)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Uᵀ * P * U) * Matrix.diagonal d) := by simp only [Matrix.mul_assoc]
  have hUPU : (Uᵀ * P * U).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.conjTranspose_mul_mul_same U
  rw [hcyc, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hUPU.diag_nonneg) (hQ.eigenvalues_nonneg i)

private lemma posDef_eigenvalue_lower_bound {p : ℕ} (hp : 0 < p)
    {Λ : Matrix (Fin p) (Fin p) ℝ} (hΛ : Λ.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Matrix (Fin p) (Fin p) ℝ}, S.PosDef →
      c * S⁻¹.trace ≤ Matrix.trace (Λ * S⁻¹) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  let hΛh := hΛ.isHermitian
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hΛh.eigenvalues
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hΛ.eigenvalues_pos i
  refine ⟨c, hc_pos, fun {S} hS ↦ ?_⟩
  let U : Matrix (Fin p) (Fin p) ℝ := hΛh.eigenvectorUnitary
  have hspec : Λ = U * Matrix.diagonal hΛh.eigenvalues * Uᵀ := by
    have hs := hΛh.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hUU : U * Uᵀ = 1 := by
    have hu := hΛh.eigenvectorUnitary.prop
    rw [Matrix.mem_unitaryGroup_iff] at hu
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hc1 : c • (1 : Matrix (Fin p) (Fin p) ℝ) =
      U * Matrix.diagonal (fun _ : Fin p ↦ c) * Uᵀ := by
    have hdiag : Matrix.diagonal (fun _ : Fin p ↦ c) = c • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have hdiff_psd : (Λ - c • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    have hdiff_eq : Λ - c • (1 : Matrix (Fin p) (Fin p) ℝ) =
        U * Matrix.diagonal (fun i ↦ hΛh.eigenvalues i - c) * Uᵀ := by
      conv_lhs => rw [hspec, hc1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext i j
      simp [Matrix.diagonal_apply]
      split_ifs <;> ring
    rw [hdiff_eq]
    have hd_psd : (Matrix.diagonal (fun i ↦ hΛh.eigenvalues i - c)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hd_psd.mul_mul_conjTranspose_same U
  have htr := trace_mul_nonneg_of_posSemidef hdiff_psd hS.inv.posSemidef
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul] at htr
  linarith

private lemma one_add_pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {t : ℝ}, 0 ≤ t → (1 + t) ^ N * Real.exp (-a * t) ≤ K := by
  let r : ℝ := a / max 1 (N : ℝ)
  have hmax_pos : 0 < max (1 : ℝ) (N : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hr_pos : 0 < r := div_pos ha hmax_pos
  let M : ℝ := max 1 r⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨M ^ N, pow_pos hM_pos N, fun {t} ht ↦ ?_⟩
  have h1t : 1 + t ≤ M * (1 + r * t) := by
    have h1 : 1 ≤ M := le_max_left _ _
    have h2 : t ≤ M * (r * t) := by
      calc t = r⁻¹ * (r * t) := by field_simp [hr_pos.ne']
        _ ≤ M * (r * t) := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hr_pos.le ht)
    nlinarith
  have hpow : (1 + t) ^ N ≤ M ^ N * (1 + r * t) ^ N := by
    calc (1 + t) ^ N ≤ (M * (1 + r * t)) ^ N := pow_le_pow_left₀ (by linarith) h1t N
      _ = M ^ N * (1 + r * t) ^ N := mul_pow _ _ _
  have hexp_1 : 1 + r * t ≤ Real.exp (r * t) := add_comm 1 (r * t) ▸ Real.add_one_le_exp (r * t)
  have hexp_N : (1 + r * t) ^ N ≤ Real.exp ((N : ℝ) * (r * t)) := by
    calc (1 + r * t) ^ N ≤ (Real.exp (r * t)) ^ N := pow_le_pow_left₀ (by positivity) hexp_1 N
      _ = Real.exp ((N : ℝ) * (r * t)) := by rw [← Real.exp_nat_mul]
  have hNr_le : (N : ℝ) * (r * t) ≤ a * t := by
    have hNle : (N : ℝ) * r ≤ a := by
      calc (N : ℝ) * r = ((N : ℝ) / max 1 (N : ℝ)) * a := by dsimp [r]; ring
        _ ≤ 1 * a :=
          mul_le_mul_of_nonneg_right ((div_le_one hmax_pos).mpr (le_max_right _ _)) ha.le
        _ = a := one_mul a
    calc (N : ℝ) * (r * t) = ((N : ℝ) * r) * t := by ring
      _ ≤ a * t := mul_le_mul_of_nonneg_right hNle ht
  calc (1 + t) ^ N * Real.exp (-a * t)
      ≤ M ^ N * Real.exp ((N : ℝ) * (r * t)) * Real.exp (-a * t) :=
        mul_le_mul_of_nonneg_right
          (hpow.trans (mul_le_mul_of_nonneg_left hexp_N (pow_pos hM_pos N).le))
          (Real.exp_pos _).le
    _ ≤ M ^ N * Real.exp (a * t) * Real.exp (-a * t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNr_le) (pow_pos hM_pos N).le)
          (Real.exp_pos _).le
    _ = M ^ N := by rw [mul_assoc, ← Real.exp_add]; simp

private lemma submatrix_inv_equiv' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (M : Matrix n n ℝ) (hM : IsUnit M.det) :
    (M⁻¹).submatrix e e = (M.submatrix e e)⁻¹ := by
  have hright : (M.submatrix e e) * ((M⁻¹).submatrix e e) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e fun i ↦ M (e a) i * M⁻¹ i (e b)]
    have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congr_fun (congr_fun hmul (e a)) (e b)
  exact (Matrix.inv_eq_right_inv hright).symm

private lemma row_gaussian_lintegral_le {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (i : Fin n)
    (μ : EuclideanSpace ℝ (Fin (q + 1))) {S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ}
    (hS : S.PosDef) :
    let rowVec : (RowMis obsMask i → ℝ) → EuclideanSpace ℝ (Fin (q + 1)) := fun z ↦
      WithLp.toLp 2 fun c ↦
        if h : obsMask i c = true then yObs i c else z ⟨c, Bool.eq_false_iff.mpr h⟩
    ∫⁻ z : RowMis obsMask i → ℝ, multivariateGaussianPDF μ S (rowVec z) ∂volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (RowObs obsMask i) : ℝ) / 2) *
        (1 + S⁻¹.trace) ^ (q + 1)) := by
  intro rowVec
  let ι₁ := RowMis obsMask i
  let ι₂ := RowObs obsMask i
  let e : ι₁ ⊕ ι₂ ≃ Fin (q + 1) := rowSplitEquiv obsMask i
  let μ' : EuclideanSpace ℝ (ι₁ ⊕ ι₂) := WithLp.toLp 2 fun idx ↦ μ (e idx)
  let S' : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := S.submatrix e e
  have hS' : S'.PosDef := hS.submatrix e.injective
  let S₁₁ := S'.submatrix Sum.inl Sum.inl
  let S₁₂ := S'.submatrix Sum.inl Sum.inr
  let S₂₁ := S'.submatrix Sum.inr Sum.inl
  let S₂₂ := S'.submatrix Sum.inr Sum.inr
  have hS₂₂ : S₂₂.PosDef := hS'.submatrix Sum.inr_injective
  let C : Matrix ι₁ ι₁ ℝ := S'.gaussianCondCov
  have hC : C.PosDef := hS'.gaussianCondCov
  have hS₂₁_eq : S₂₁ = S₁₂ᵀ := by
    ext a b; exact (hS'.isHermitian.apply (Sum.inr a) (Sum.inl b)).symm
  have hC_eq : C = S₁₁ - S₁₂ * S₂₂⁻¹ * S₂₁ := Matrix.gaussianCondCov_of_posDef hS₂₂
  let R : Matrix ι₁ ι₂ ℝ := S₁₂ * S₂₂⁻¹
  let U : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.blockUpperShear R
  let U_inv : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := Matrix.blockUpperShear (-R)
  have hS_blocks : S' = Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ := by ext (a | a) (b | b) <;> rfl
  have hS₂₂_inv_sym : (S₂₂⁻¹)ᵀ = S₂₂⁻¹ := hS₂₂.inv.isHermitian
  have hR_T : Rᵀ = S₂₂⁻¹ * S₂₁ := by dsimp [R]; rw [Matrix.transpose_mul, hS₂₂_inv_sym, hS₂₁_eq]
  have hRS₂₂ : R * S₂₂ = S₁₂ := by
    dsimp [R]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS₂₂.det_pos.ne'.isUnit, Matrix.mul_one]
  have hS₂₂RT : S₂₂ * Rᵀ = S₂₁ := by
    rw [hR_T, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hS₂₂.det_pos.ne'.isUnit,
      Matrix.one_mul]
  have hS_ldu : U * Matrix.fromBlocks C 0 0 S₂₂ * Uᵀ = S' := by
    have hU : U = Matrix.fromBlocks 1 R 0 1 := Matrix.blockUpperShear_def R
    have hUT : Uᵀ = Matrix.fromBlocks 1 0 Rᵀ 1 := by
      rw [Matrix.transpose_blockUpperShear, Matrix.blockLowerShear_def]
    rw [hUT, hU, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, hRS₂₂, hS₂₂RT, hC_eq]
    rw [hS_blocks]; congr 1; rw [hR_T, ← Matrix.mul_assoc, sub_add_cancel]
  have hdet_S : S.det = C.det * S₂₂.det := by
    rw [← Matrix.det_submatrix_equiv_self e S]
    change S'.det = C.det * S₂₂.det
    rw [← hS_ldu, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_blockUpperShear, Matrix.det_fromBlocks_zero₁₂, one_mul, mul_one]
  have hS'_inv : S'⁻¹ = U_invᵀ * Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹ * U_inv := by
    have hU_inv_def : U_inv = Matrix.fromBlocks 1 (-R) 0 1 := Matrix.blockUpperShear_def (-R)
    have hU_def : U = Matrix.fromBlocks 1 R 0 1 := Matrix.blockUpperShear_def R
    have hUU : U * U_inv = 1 := by
      rw [hU_def, hU_inv_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    have hUU' : U_inv * U = 1 := by
      rw [hU_def, hU_inv_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
    have hT : Uᵀ * U_invᵀ = 1 := by rw [← Matrix.transpose_mul, hUU', Matrix.transpose_one]
    have hΔ : Matrix.fromBlocks C 0 0 S₂₂ * Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹ = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp [Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit,
        Matrix.mul_nonsing_inv _ hS₂₂.det_pos.ne'.isUnit, Matrix.fromBlocks_one]
    refine Matrix.inv_eq_right_inv ?_
    calc S' * (U_invᵀ * Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹ * U_inv)
        = U * Matrix.fromBlocks C 0 0 S₂₂ * (Uᵀ * U_invᵀ) *
            Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹ * U_inv := by
          rw [← hS_ldu]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.fromBlocks C 0 0 S₂₂ * Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹) * U_inv := by
          rw [hT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hΔ, Matrix.mul_one, hUU]
  have hS'_inv_sub : S₂₂⁻¹ + Rᵀ * C⁻¹ * R = S'⁻¹.submatrix Sum.inr Sum.inr := by
    have hU_inv_def : U_inv = Matrix.fromBlocks 1 (-R) 0 1 := Matrix.blockUpperShear_def (-R)
    have hU_invT_def : U_invᵀ = Matrix.fromBlocks 1 0 (-R)ᵀ 1 := by
      rw [Matrix.transpose_blockUpperShear, Matrix.blockLowerShear_def]
    rw [hS'_inv, hU_invT_def, hU_inv_def]; ext a b; simp [Matrix.fromBlocks_multiply]; ring
  have hS₂₂_trace_le : S₂₂⁻¹.trace ≤ S⁻¹.trace := by
    have h1 : (Rᵀ * C⁻¹ * R).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hC.inv.posSemidef.conjTranspose_mul_mul_same R
    have h2 : S₂₂⁻¹.trace ≤ (S'⁻¹.submatrix Sum.inr Sum.inr).trace := by
      rw [← hS'_inv_sub, Matrix.trace_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ h1.diag_nonneg)
    have h3 : (S'⁻¹.submatrix Sum.inr Sum.inr).trace ≤ S'⁻¹.trace := by
      rw [Matrix.trace, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.submatrix_apply, Fintype.sum_sum_type]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun a _ ↦ hS'.inv.posSemidef.diag_nonneg)
    have h4 : S'⁻¹.trace = S⁻¹.trace := by
      rw [← submatrix_inv_equiv' e S hS.det_pos.ne'.isUnit]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e fun c ↦ S⁻¹ c c
    linarith
  have hS₂₂_det_bound : S₂₂.det ^ (-(1 : ℝ) / 2) ≤ (1 + S⁻¹.trace) ^ (q + 1) := by
    have hM := hS₂₂.inv
    have hMh := hM.isHermitian
    have hM_det_le : S₂₂⁻¹.det ≤ S₂₂⁻¹.trace ^ Fintype.card ι₂ := by
      rw [hMh.det_eq_prod_eigenvalues, hMh.trace_eq_sum_eigenvalues]
      calc ∏ a : ι₂, hMh.eigenvalues a
          ≤ ∏ _a : ι₂, ∑ b : ι₂, hMh.eigenvalues b :=
            Finset.prod_le_prod₀ (fun a _ ↦ (hM.eigenvalues_pos a).le) fun a _ ↦
              Finset.single_le_sum (fun b _ ↦ (hM.eigenvalues_pos b).le) (Finset.mem_univ a)
        _ = (∑ b : ι₂, hMh.eigenvalues b) ^ Fintype.card ι₂ := by
            rw [Finset.prod_const, Finset.card_univ]
    have hSinv_nonneg : 0 ≤ S⁻¹.trace :=
      Finset.sum_nonneg fun c _ ↦ hS.inv.posSemidef.diag_nonneg
    have hM_tr_nonneg : 0 ≤ S₂₂⁻¹.trace :=
      Finset.sum_nonneg fun c _ ↦ hM.posSemidef.diag_nonneg
    have hpow_le : S₂₂⁻¹.det ≤ S⁻¹.trace ^ Fintype.card ι₂ :=
      hM_det_le.trans (pow_le_pow_left₀ hM_tr_nonneg hS₂₂_trace_le _)
    have hrpow_sqrt : S₂₂.det ^ (-(1 : ℝ) / 2) = √(S₂₂⁻¹.det) := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', neg_div, one_div,
        Real.rpow_neg hS₂₂.det_pos.le, Real.sqrt_eq_rpow, one_div,
        Real.inv_rpow hS₂₂.det_pos.le]
    rw [hrpow_sqrt]
    have hsqrt_le : √(S₂₂⁻¹.det) ≤ (1 + S⁻¹.trace) ^ Fintype.card ι₂ := by
      refine (Real.sqrt_le_sqrt hpow_le).trans ?_
      rcases le_or_gt (S⁻¹.trace) 1 with ht1 | ht1
      · have hle1 : S⁻¹.trace ^ Fintype.card ι₂ ≤ 1 := pow_le_one₀ hSinv_nonneg ht1
        calc √(S⁻¹.trace ^ Fintype.card ι₂) ≤ 1 :=
              Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
          _ = 1 ^ Fintype.card ι₂ := (one_pow _).symm
          _ ≤ (1 + S⁻¹.trace) ^ Fintype.card ι₂ := pow_le_pow_left₀ zero_le_one (by linarith) _
      · have hge1 : 1 ≤ S⁻¹.trace ^ Fintype.card ι₂ := one_le_pow₀ ht1.le
        calc √(S⁻¹.trace ^ Fintype.card ι₂) ≤ S⁻¹.trace ^ Fintype.card ι₂ :=
              Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
          _ ≤ (1 + S⁻¹.trace) ^ Fintype.card ι₂ := pow_le_pow_left₀ hSinv_nonneg (by linarith) _
    have hcard_le : Fintype.card ι₂ ≤ q + 1 := by
      simpa [ι₂, Fintype.card_fin] using
        Fintype.card_subtype_le (fun c : Fin (q + 1) ↦ obsMask i c = true)
    exact hsqrt_le.trans (pow_le_pow_right₀ (by linarith) hcard_le)
  let x_obs : EuclideanSpace ℝ ι₂ := WithLp.toLp 2 fun c : ι₂ ↦ yObs i c.1
  let m_cond : EuclideanSpace ℝ ι₁ := μ'.gaussianCondMean S' x_obs
  have hpoint : ∀ z : ι₁ → ℝ,
      multivariateGaussianPDF μ S (rowVec z) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) * S₂₂.det ^ (-(1 : ℝ) / 2)) *
          multivariateGaussianPDF m_cond C (WithLp.toLp 2 z) := fun z ↦ by
    let x_mis : EuclideanSpace ℝ ι₁ := WithLp.toLp 2 z
    let x' : EuclideanSpace ℝ (ι₁ ⊕ ι₂) :=
      WithLp.toLp 2 (Sum.elim z fun c : ι₂ ↦ yObs i c.1)
    have hinv_e : (S⁻¹).submatrix e e = S'⁻¹ :=
      submatrix_inv_equiv' e S hS.det_pos.ne'.isUnit
    have hquad_e :
        ⟪rowVec z - μ, S⁻¹.toEuclideanLin (rowVec z - μ)⟫ =
          ⟪x' - μ', S'⁻¹.toEuclideanLin (x' - μ')⟫ := by
      have hx_e : ∀ idx : ι₁ ⊕ ι₂, (rowVec z) (e idx) = x' idx := by
        rintro (⟨c, hc⟩ | ⟨c, hc⟩) <;> simp [rowVec, x', e, rowSplitEquiv, hc]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
        WithLp.ofLp_sub, Pi.sub_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [hx_e idx]
      congr 1
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [hx_e b']
      have hab : S⁻¹ (e idx) (e b') = S'⁻¹ idx b' := by rw [← hinv_e]; rfl
      rw [hab]
    have hm_cond_eq : m_cond = (EuclideanSpace.sumEquivProd μ').1 +
        R.toEuclideanLin (x_obs - (EuclideanSpace.sumEquivProd μ').2) :=
      EuclideanSpace.gaussianCondMean_of_posDef μ' hS₂₂ x_obs
    have hquad_split :
        ⟪x' - μ', S'⁻¹.toEuclideanLin (x' - μ')⟫ =
          ⟪x_mis - m_cond, C⁻¹.toEuclideanLin (x_mis - m_cond)⟫ +
            ⟪x_obs - (EuclideanSpace.sumEquivProd μ').2,
              S₂₂⁻¹.toEuclideanLin (x_obs - (EuclideanSpace.sumEquivProd μ').2)⟫ := by
      let d : ι₁ ⊕ ι₂ → ℝ := (x' - μ').ofLp
      let w : ι₁ ⊕ ι₂ → ℝ := U_inv.mulVec d
      have hw_inl : ∀ a : ι₁, w (Sum.inl a) = (x_mis - m_cond) a := fun a ↦ by
        dsimp [w, U_inv]; rw [Matrix.blockUpperShear_def]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.one_apply, Matrix.neg_apply, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul,
          Finset.sum_neg_distrib, hm_cond_eq]
        change (x_mis a - μ' (Sum.inl a)) +
            -(∑ b : ι₂, R a b * (x_obs b - μ' (Sum.inr b))) =
          x_mis a - (μ' (Sum.inl a) + ∑ b : ι₂, R a b * (x_obs b - μ' (Sum.inr b)))
        ring
      have hw_inr : ∀ b : ι₂, w (Sum.inr b) = (x_obs b - μ' (Sum.inr b)) := fun b ↦ by
        dsimp [w, U_inv]; rw [Matrix.blockUpperShear_def]
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply, d, x', x_obs]
      have hq1 : ⟪x' - μ', S'⁻¹.toEuclideanLin (x' - μ')⟫ =
          d ⬝ᵥ (U_invᵀ * Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹ * U_inv).mulVec d := by
        rw [← hS'_inv, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Matrix.toLpLin_apply, dotProduct_comm]
      have hq2 : d ⬝ᵥ (U_invᵀ * Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹ * U_inv).mulVec d =
          w ⬝ᵥ (Matrix.fromBlocks C⁻¹ 0 0 S₂₂⁻¹).mulVec w := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hq1, hq2, dotProduct, Fintype.sum_sum_type]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        hw_inl, hw_inr]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec,
        WithLp.ofLp_sub, Pi.sub_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hq_obs_nonneg :
        0 ≤ ⟪x_obs - (EuclideanSpace.sumEquivProd μ').2,
          S₂₂⁻¹.toEuclideanLin (x_obs - (EuclideanSpace.sumEquivProd μ').2)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        dotProduct_comm]
      exact hS₂₂.inv.posSemidef.dotProduct_mulVec_nonneg _
    rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hS₂₂.det_pos.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only
    rw [hquad_e, hquad_split, hdet_S, Real.mul_rpow hC.det_pos.le hS₂₂.det_pos.le]
    have hcard_sum : (Fintype.card (Fin (q + 1)) : ℝ) =
        (Fintype.card ι₁ : ℝ) + (Fintype.card ι₂ : ℝ) := by
      have h := Fintype.card_congr e; rw [Fintype.card_sum] at h; exact_mod_cast h.symm
    have h2pi_split : (2 * Real.pi) ^ (-(Fintype.card (Fin (q + 1)) : ℝ) / 2) =
        (2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι₁ : ℝ) / 2) := by
      rw [hcard_sum, ← Real.rpow_add (by positivity)]; congr 1; ring
    rw [h2pi_split]
    have hexp_le :
        Real.exp (-(⟪x_mis - m_cond, C⁻¹.toEuclideanLin (x_mis - m_cond)⟫ +
            ⟪x_obs - (EuclideanSpace.sumEquivProd μ').2,
              S₂₂⁻¹.toEuclideanLin (x_obs - (EuclideanSpace.sumEquivProd μ').2)⟫) / 2) ≤
          Real.exp (-⟪x_mis - m_cond, C⁻¹.toEuclideanLin (x_mis - m_cond)⟫ / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    calc (2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι₁ : ℝ) / 2) *
          (C.det ^ (-(1 : ℝ) / 2) * S₂₂.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(⟪x_mis - m_cond, C⁻¹.toEuclideanLin (x_mis - m_cond)⟫ +
            ⟪x_obs - (EuclideanSpace.sumEquivProd μ').2,
              S₂₂⁻¹.toEuclideanLin (x_obs - (EuclideanSpace.sumEquivProd μ').2)⟫) / 2)
        ≤ (2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) *
            (2 * Real.pi) ^ (-(Fintype.card ι₁ : ℝ) / 2) *
            (C.det ^ (-(1 : ℝ) / 2) * S₂₂.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪x_mis - m_cond, C⁻¹.toEuclideanLin (x_mis - m_cond)⟫ / 2) :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg
              (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                (Real.rpow_nonneg (by positivity) _))
              (mul_nonneg (Real.rpow_nonneg hC.det_pos.le _)
                (Real.rpow_nonneg hS₂₂.det_pos.le _)))
      _ = ((2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) * S₂₂.det ^ (-(1 : ℝ) / 2)) *
            ((2 * Real.pi) ^ (-(Fintype.card ι₁ : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2) *
              Real.exp (-⟪x_mis - m_cond, C⁻¹.toEuclideanLin (x_mis - m_cond)⟫ / 2)) := by ring
  have hint_one :
      (∫⁻ z : ι₁ → ℝ, multivariateGaussianPDF m_cond C (WithLp.toLp 2 z) ∂volume) = 1 := by
    have h_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (ι₁ → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp ι₁
    rw [← h_toLp.symm.lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (ι₁ → ℝ)).symm.measurableEmbedding]
    have heq : (fun x : EuclideanSpace ℝ ι₁ ↦
          multivariateGaussianPDF m_cond C
            (WithLp.toLp 2 ((MeasurableEquiv.toLp 2 (ι₁ → ℝ)).symm x))) =
        multivariateGaussianPDF m_cond C := rfl
    rw [heq, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← multivariateGaussian_eq_withDensity hC m_cond, measure_univ]
  have hle1 :
      (∫⁻ z : ι₁ → ℝ, multivariateGaussianPDF μ S (rowVec z) ∂volume) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) *
          S₂₂.det ^ (-(1 : ℝ) / 2)) := by
    calc (∫⁻ z : ι₁ → ℝ, multivariateGaussianPDF μ S (rowVec z) ∂volume)
        ≤ ∫⁻ z : ι₁ → ℝ,
            ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) *
              S₂₂.det ^ (-(1 : ℝ) / 2)) *
              multivariateGaussianPDF m_cond C (WithLp.toLp 2 z) ∂volume :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) *
            S₂₂.det ^ (-(1 : ℝ) / 2)) *
            ∫⁻ z : ι₁ → ℝ, multivariateGaussianPDF m_cond C (WithLp.toLp 2 z) ∂volume :=
          lintegral_const_mul _ ((measurable_multivariateGaussianPDF m_cond C).comp
            (WithLp.measurable_toLp 2 _))
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card ι₂ : ℝ) / 2) *
            S₂₂.det ^ (-(1 : ℝ) / 2)) := by rw [hint_one, mul_one]
  exact hle1.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hS₂₂_det_bound (by positivity)))

/-- Finiteness of the joint NIW incomplete-data marginal normalizing constant. -/
theorem incompleteDataPartition_lt_top {n q : ℕ} (obsMask : Fin n → Fin (q + 1) → Bool)
    (yObs : Fin n → Fin (q + 1) → ℝ) (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ}
    (hτ : 0 < τ) (hm : ((q + 1 : ℕ) : ℝ) - 1 < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    ∫⁻ θ, ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
      ∂volume ∂(normalInverseWishartMeasure μ₀ τ m Λ) < ⊤ := by
  let c₀ : ℝ := ∏ i : Fin n, (2 * Real.pi) ^ (-(Fintype.card (RowObs obsMask i) : ℝ) / 2)
  have hc₀_nonneg : 0 ≤ c₀ := Finset.prod_nonneg fun _ _ ↦ by positivity
  let Φ : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) → ℝ≥0∞ := fun S ↦
    ENNReal.ofReal (c₀ * (1 + (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹.trace) ^ (n * (q + 1)))
  have hΦ_meas : Measurable Φ := by
    let val : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) →
        Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := Subtype.val
    have hinv : Measurable fun S ↦ (val S)⁻¹ :=
      measurable_matrix_inv.comp continuous_subtype_val.measurable
    have htr : Measurable fun S ↦ (val S)⁻¹.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hinv)
    exact ((measurable_const.mul ((measurable_const.add htr).pow_const _))).ennreal_ofReal
  let e₁ := MeasurableEquiv.piCongrLeft (fun _ : MissingCoord obsMask ↦ ℝ)
    (missingCoordSigmaEquiv obsMask)
  let e₂ := MeasurableEquiv.piCurry (fun (i : Fin n) (_ : RowMis obsMask i) ↦ ℝ)
  have he₁ : MeasurePreserving e₁
      (volume : Measure ((i : Fin n) × RowMis obsMask i → ℝ))
      (volume : Measure (MissingCoord obsMask → ℝ)) :=
    volume_measurePreserving_piCongrLeft (fun _ : MissingCoord obsMask ↦ ℝ)
      (missingCoordSigmaEquiv obsMask)
  have he₂ : MeasurePreserving e₂
      (volume : Measure ((i : Fin n) × RowMis obsMask i → ℝ))
      (volume : Measure (∀ i : Fin n, RowMis obsMask i → ℝ)) := by
    simpa [volume_pi] using
      TauCeti.measurePreserving_piCurry
        (fun (i : Fin n) (_ : RowMis obsMask i) ↦ (volume : Measure ℝ))
  have hinner_bound : ∀ θ : JointParam q,
      (∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume) ≤
        Φ θ.2 := fun θ ↦ by
    by_cases hS : (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef
    · let rowVec : ∀ i : Fin n, (RowMis obsMask i → ℝ) → EuclideanSpace ℝ (Fin (q + 1)) :=
        fun i z ↦ WithLp.toLp 2 fun c ↦
          if h : obsMask i c = true then yObs i c else z ⟨c, Bool.eq_false_iff.mpr h⟩
      let g : ∀ i : Fin n, (RowMis obsMask i → ℝ) → ℝ≥0∞ :=
        fun i z ↦ multivariateGaussianPDF θ.1 (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)
          (rowVec i z)
      have hg_meas : ∀ i : Fin n, Measurable (g i) := fun i ↦ by
        refine (measurable_multivariateGaussianPDF _ _).comp ?_
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun c ↦ ?_)
        by_cases h : obsMask i c = true
        · simp only [dite_eq_left h]; exact measurable_const
        · simp only [dite_eq_right h]
          exact measurable_pi_apply (⟨c, Bool.eq_false_iff.mpr h⟩ : RowMis obsMask i)
      have hcd_eq : ∀ f : (∀ i : Fin n, RowMis obsMask i → ℝ),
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
              (β := fun _ : MissingCoord obsMask ↦ ℝ) (missingCoordSigmaEquiv obsMask)
              (e₂.symm f) ⟨i, ⟨c, Bool.eq_false_iff.mpr h⟩⟩
        rw [hrow]
      have hint_eq :
          (∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ ∂volume) =
            ∏ i : Fin n, ∫⁻ z : RowMis obsMask i → ℝ, g i z ∂volume := by
        rw [← he₁.lintegral_comp_emb e₁.measurableEmbedding,
          ← he₂.symm.lintegral_comp_emb e₂.symm.measurableEmbedding]
        rw [lintegral_congr hcd_eq]
        simpa [volume_pi] using
          lintegral_prod_pi_fin (fun i : Fin n ↦ (volume : Measure (RowMis obsMask i → ℝ))) g
            hg_meas
      rw [hint_eq]
      have hrow_le : ∀ i : Fin n,
          (∫⁻ z : RowMis obsMask i → ℝ, g i z ∂volume) ≤
            ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (RowObs obsMask i) : ℝ) / 2) *
              (1 + (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹.trace) ^ (q + 1)) :=
        fun i ↦ row_gaussian_lintegral_le obsMask yObs i θ.1 hS
      calc (∏ i : Fin n, ∫⁻ z : RowMis obsMask i → ℝ, g i z ∂volume)
          ≤ ∏ i : Fin n,
              ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (RowObs obsMask i) : ℝ) / 2) *
                (1 + (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹.trace) ^ (q + 1)) :=
            Finset.prod_le_prod fun i _ ↦ hrow_le i
        _ = ENNReal.ofReal (∏ i : Fin n,
              ((2 * Real.pi) ^ (-(Fintype.card (RowObs obsMask i) : ℝ) / 2) *
                (1 + (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹.trace) ^ (q + 1))) := by
            exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
              have hS_nn : 0 ≤ (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)⁻¹.trace :=
                Finset.sum_nonneg fun c _ ↦ hS.inv.posSemidef.diag_nonneg
              positivity).symm
        _ = Φ θ.2 := by
            dsimp only [Φ, c₀]
            congr 1
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← pow_mul, mul_comm (q + 1) n]
    · have hzero : (∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
          ∂volume) = 0 := by
        simp [completeDataLikelihood_of_not_posDef _ hS]
      rw [hzero]
      exact bot_le
  have hbound_niw :
      (∫⁻ θ, ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
        ∂volume ∂(normalInverseWishartMeasure μ₀ τ m Λ)) ≤
        ∫⁻ S, Φ S ∂inverseWishartMeasure m Λ := by
    calc (∫⁻ θ, ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
          ∂volume ∂(normalInverseWishartMeasure μ₀ τ m Λ))
        ≤ ∫⁻ θ, Φ θ.2 ∂(normalInverseWishartMeasure μ₀ τ m Λ) := lintegral_mono hinner_bound
      _ = ∫⁻ S, Φ S ∂((normalInverseWishartMeasure μ₀ τ m Λ).map Prod.snd) :=
          (lintegral_map hΦ_meas measurable_snd).symm
      _ = ∫⁻ S, Φ S ∂inverseWishartMeasure m Λ := by
          rw [map_snd_normalInverseWishartMeasure μ₀ hτ m Λ]
  obtain ⟨c, hc_pos, htr_lb⟩ := posDef_eigenvalue_lower_bound (Nat.succ_pos q) hΛ
  obtain ⟨K, hK_pos, hexp_ub⟩ :=
    one_add_pow_mul_exp_neg_le (a := c / 4) (by positivity) (n * (q + 1))
  let C_top : ℝ := c₀ * (2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * K
  have hC_top_nonneg : 0 ≤ C_top := by positivity
  have hΛ_half : ((2⁻¹ : ℝ) • Λ).PosDef := hΛ.smul (by positivity)
  have h_iw_le : ∀ S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
      inverseWishartPDF m Λ S * Φ S ≤
        ENNReal.ofReal C_top * inverseWishartPDF m ((2⁻¹ : ℝ) • Λ) S := fun S ↦ by
    by_cases hS : (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef
    · let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
      rw [inverseWishartPDF_def, inverseWishartPDF_def,
        ← ENNReal.ofReal_mul (inverseWishartPDFReal_nonneg hΛ hm S),
        ← ENNReal.ofReal_mul hC_top_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inverseWishartPDFReal_of_posDef m Λ hS,
        inverseWishartPDFReal_of_posDef m ((2⁻¹ : ℝ) • Λ) hS]
      have hdet_half : ((2⁻¹ : ℝ) • Λ).det ^ (m / 2) =
          (2 : ℝ) ^ (-(m * (q + 1 : ℕ) / 2)) * Λ.det ^ (m / 2) := by
        rw [Matrix.det_smul, Fintype.card_fin, Real.mul_rpow (pow_nonneg (by positivity) _)
          hΛ.det_pos.le, ← Real.rpow_natCast (2⁻¹ : ℝ), ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        congr 2; ring
      have htr_half : Matrix.trace (((2⁻¹ : ℝ) • Λ) * S_mat⁻¹) =
          2⁻¹ * Matrix.trace (Λ * S_mat⁻¹) := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have hSinv_nn : 0 ≤ S_mat⁻¹.trace :=
        Finset.sum_nonneg fun r _ ↦ hS.inv.posSemidef.diag_nonneg
      have hexp_split : Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 2) =
          Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 4) *
            Real.exp (-Matrix.trace (((2⁻¹ : ℝ) • Λ) * S_mat⁻¹) / 2) := by
        rw [htr_half, ← Real.exp_add]; congr 1; ring
      have hexp_bound : (1 + S_mat⁻¹.trace) ^ (n * (q + 1)) *
            Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 4) ≤ K := by
        have hle1 : Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 4) ≤
            Real.exp (-(c / 4) * S_mat⁻¹.trace) :=
          Real.exp_le_exp.mpr (by have := htr_lb hS; linarith)
        exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg (by linarith) _)).trans
          (hexp_ub hSinv_nn)
      have h2_pow : (2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * (2 : ℝ) ^ (-(m * (q + 1 : ℕ) / 2)) = 1 := by
        rw [← Real.rpow_add (by positivity)]; simp
      have hden_pos : 0 < (2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * multivariateGamma (q + 1) (m / 2) :=
        mul_pos (Real.rpow_pos_of_pos two_pos _) (multivariateGamma_pos (by linarith))
      have hSdet_nn : 0 ≤ S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) :=
        Real.rpow_nonneg hS.det_pos.le _
      have hΛdet_nn : 0 ≤ Λ.det ^ (m / 2) := Real.rpow_nonneg hΛ.det_pos.le _
      change (Λ.det ^ (m / 2) * S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
            Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 2) /
            ((2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * multivariateGamma (q + 1) (m / 2))) *
            (c₀ * (1 + S_mat⁻¹.trace) ^ (n * (q + 1))) ≤
          C_top * (((2⁻¹ : ℝ) • Λ).det ^ (m / 2) *
            S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
            Real.exp (-Matrix.trace (((2⁻¹ : ℝ) • Λ) * S_mat⁻¹) / 2) /
            ((2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * multivariateGamma (q + 1) (m / 2)))
      rw [hexp_split]
      calc _
          = (c₀ * ((1 + S_mat⁻¹.trace) ^ (n * (q + 1)) *
                Real.exp (-Matrix.trace (Λ * S_mat⁻¹) / 4))) *
              (Λ.det ^ (m / 2) * S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
                Real.exp (-Matrix.trace (((2⁻¹ : ℝ) • Λ) * S_mat⁻¹) / 2) /
                ((2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * multivariateGamma (q + 1) (m / 2))) := by ring
        _ ≤ (c₀ * K) *
              (Λ.det ^ (m / 2) * S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
                Real.exp (-Matrix.trace (((2⁻¹ : ℝ) • Λ) * S_mat⁻¹) / 2) /
                ((2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * multivariateGamma (q + 1) (m / 2))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_bound hc₀_nonneg)
              (div_nonneg (mul_nonneg (mul_nonneg hΛdet_nn hSdet_nn) (Real.exp_pos _).le)
                hden_pos.le)
        _ = _ := by
            dsimp [C_top]; rw [hdet_half]
            linear_combination
              (c₀ * K * (Λ.det ^ (m / 2) * S_mat.det ^ (-((m + (q + 1 : ℕ) + 1) / 2)) *
                Real.exp (-Matrix.trace (((2⁻¹ : ℝ) • Λ) * S_mat⁻¹) / 2) /
                ((2 : ℝ) ^ (m * (q + 1 : ℕ) / 2) * multivariateGamma (q + 1) (m / 2)))) *
                h2_pow.symm
    · rw [inverseWishartPDF_of_not_posDef m Λ hS, zero_mul,
        inverseWishartPDF_of_not_posDef m ((2⁻¹ : ℝ) • Λ) hS, mul_zero]
  have : IsProbabilityMeasure (inverseWishartMeasure m ((2⁻¹ : ℝ) • Λ)) :=
    isProbabilityMeasure_inverseWishartMeasure hΛ_half hm
  calc (∫⁻ θ, ∫⁻ yMis, completeDataLikelihood (completeDataMatrix obsMask yObs yMis) θ
        ∂volume ∂(normalInverseWishartMeasure μ₀ τ m Λ))
      ≤ ∫⁻ S, Φ S ∂inverseWishartMeasure m Λ := hbound_niw
    _ = ∫⁻ S, inverseWishartPDF m Λ S * Φ S ∂symmetricLebesgue (q + 1) := by
        rw [inverseWishartMeasure_of_posDef hΛ hm,
          lintegral_withDensity_eq_lintegral_mul₀
            (measurable_inverseWishartPDF m Λ).aemeasurable hΦ_meas.aemeasurable]
        rfl
    _ ≤ ∫⁻ S, ENNReal.ofReal C_top * inverseWishartPDF m ((2⁻¹ : ℝ) • Λ) S
          ∂symmetricLebesgue (q + 1) := lintegral_mono h_iw_le
    _ = ENNReal.ofReal C_top *
          ∫⁻ S, inverseWishartPDF m ((2⁻¹ : ℝ) • Λ) S ∂symmetricLebesgue (q + 1) :=
        lintegral_const_mul _ (measurable_inverseWishartPDF m ((2⁻¹ : ℝ) • Λ))
    _ = ENNReal.ofReal C_top := by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
          ← inverseWishartMeasure_of_posDef hΛ_half hm, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

end PartitionBounds

end Papers.arxiv_2208_12930
