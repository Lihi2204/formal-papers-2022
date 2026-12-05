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

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import PaperLib.Statistics.GaussianProcess.Calibration
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bayesian Inverse Problem and Metropolis–Hastings Sampling

Formalization of the Bayesian inverse problem setup and Metropolis–Hastings sampling framework
from Section 2.1 (and Algorithm 1) of Zhihang Xu, Qifeng Liao, and Jinglai Li,
*Domain-decomposed Bayesian inversion based on local Karhunen–Loève expansions*
(`arXiv:2211.04026v1`).

## Main definitions and results

* `dataMisfit`: the quadratic data-misfit functional `η(ξ; dObs) = ‖dObs - F ξ‖² / (2 σObs²)`.
* `gaussianLikelihood`: the isotropic zero-mean Gaussian observation likelihood and its exact
  factorization `gaussianLikelihood_eq_const_mul_exp_neg_dataMisfit`.
* `bayesianUnnormDensity`, `bayesianPosterior`: Bayes' rule as a normalized density measure,
  its normalization (`isProbabilityMeasure_bayesianPosterior`), and equivalence with the Gibbs
  posterior (`bayesianPosterior_eq_gibbsPosterior`,
  `bayesianPosterior_gaussianLikelihood_eq_gibbsPosterior`).
* `mhAcceptRatio`, `mhTransitionOp`: the Metropolis–Hastings acceptance ratio and transition
  operator in the paper's argument convention, the repaired detailed-balance identity
  (`mhTransitionOp_detailedBalance`), the symmetric-proposal reduction (`mhAcceptRatio_of_symm`),
  and a genuine 1D Gaussian counterexample disproving the swapped detailed-balance equation printed
  in the source (`printed_detailedBalance_ne_of_lt`,
  `exists_counterexample_printed_detailedBalance`).
* `bayesianMHKernel`: the measure-theoretic Metropolis–Hastings Markov kernel, its exact law match
  with the uniform accept/reject step (`map_acceptRejectStep_bayesianMHKernel`), reversibility
  (`isReversible_bayesianMHKernel`), and invariance (`invariant_bayesianMHKernel`) with respect to
  `bayesianPosterior`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_04026

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Data-misfit functional and Gaussian observation likelihood -/

/-- Data-misfit functional `η(ξ; dObs) = ‖dObs - F ξ‖² / (2 σObs²)` associated with a forward
model `F`, observed data `dObs`, and observation-noise standard deviation `σObs`. -/
noncomputable def dataMisfit {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) (σObs : ℝ) (ξ : Θ) : ℝ :=
  ‖dObs - F ξ‖ ^ 2 / (2 * σObs ^ 2)

/-- Definitional expansion of `dataMisfit`. -/
theorem dataMisfit_def {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) (σObs : ℝ) :
    dataMisfit F dObs σObs = fun ξ ↦ ‖dObs - F ξ‖ ^ 2 / (2 * σObs ^ 2) := by rfl

/-- Pointwise evaluation of `dataMisfit`. -/
@[simp, grind =]
theorem dataMisfit_apply {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) (σObs : ℝ) (ξ : Θ) :
    dataMisfit F dObs σObs ξ = ‖dObs - F ξ‖ ^ 2 / (2 * σObs ^ 2) := by rfl

/-- The data-misfit functional is nonnegative everywhere. -/
theorem dataMisfit_nonneg {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) (σObs : ℝ) (ξ : Θ) :
    0 ≤ dataMisfit F dObs σObs ξ := by
  rw [dataMisfit_apply]
  positivity

/-- Gaussian observation likelihood `L(dObs | ξ) = π_ε(dObs - F ξ)` for zero-mean isotropic
Gaussian observation noise with covariance `σObs² • I_n`. -/
noncomputable def gaussianLikelihood {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) (σObs : ℝ) (ξ : Θ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0
    (σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (dObs - F ξ)

/-- Definitional expansion of `gaussianLikelihood`. -/
theorem gaussianLikelihood_def {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) (σObs : ℝ) :
    gaussianLikelihood F dObs σObs = fun ξ ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (dObs - F ξ) := by rfl

/-- Pointwise evaluation of `gaussianLikelihood`. -/
@[simp, grind =]
theorem gaussianLikelihood_apply {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) (σObs : ℝ) (ξ : Θ) :
    gaussianLikelihood F dObs σObs ξ =
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (dObs - F ξ) := by rfl

/-- Exact factorization of the isotropic Gaussian observation likelihood into the normalizing
constant `(2 π σObs²) ^ (-n / 2)` times `exp (-dataMisfit F dObs σObs ξ)`. -/
theorem gaussianLikelihood_eq_const_mul_exp_neg_dataMisfit {Θ : Type*} {n : ℕ}
    (F : Θ → EuclideanSpace ℝ (Fin n)) (dObs : EuclideanSpace ℝ (Fin n))
    {σObs : ℝ} (hσ : σObs ≠ 0) (ξ : Θ) :
    gaussianLikelihood F dObs σObs ξ =
      (2 * Real.pi * σObs ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-dataMisfit F dObs σObs ξ) := by
  have hσ2 : 0 < σObs ^ 2 := sq_pos_of_ne_zero hσ
  have h2piσ : 0 < 2 * Real.pi * σObs ^ 2 := by positivity
  have hS : (σObs ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hσ2
  rw [gaussianLikelihood_apply,
    ProbabilityTheory.multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik 0 hS (dObs - F ξ),
    ProbabilityTheory.mvnNegLogLik_smul_one 0 hσ (dObs - F ξ),
    Real.rpow_def_of_pos h2piσ, ← Real.exp_add, dataMisfit_apply]
  simp only [Fintype.card_fin, sub_zero]
  congr 1
  ring

/-- The isotropic Gaussian observation likelihood is strictly positive whenever `0 < σObs`. -/
theorem gaussianLikelihood_pos {Θ : Type*} {n : ℕ} (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) {σObs : ℝ} (hσ : 0 < σObs) (ξ : Θ) :
    0 < gaussianLikelihood F dObs σObs ξ := by
  rw [gaussianLikelihood_eq_const_mul_exp_neg_dataMisfit F dObs hσ.ne' ξ]
  positivity

/-! ### Bayesian posterior measure and Bayes' rule -/

/-- Unnormalized Bayesian posterior density `ENNReal.ofReal (L ξ * π₀ ξ)`. -/
noncomputable def bayesianUnnormDensity {Θ : Type*} (L π₀ : Θ → ℝ) (ξ : Θ) : ℝ≥0∞ :=
  ENNReal.ofReal (L ξ * π₀ ξ)

/-- Definitional expansion of `bayesianUnnormDensity`. -/
theorem bayesianUnnormDensity_def {Θ : Type*} (L π₀ : Θ → ℝ) :
    bayesianUnnormDensity L π₀ = fun ξ ↦ ENNReal.ofReal (L ξ * π₀ ξ) := by rfl

/-- Pointwise evaluation of `bayesianUnnormDensity`. -/
@[simp, grind =]
theorem bayesianUnnormDensity_apply {Θ : Type*} (L π₀ : Θ → ℝ) (ξ : Θ) :
    bayesianUnnormDensity L π₀ ξ = ENNReal.ofReal (L ξ * π₀ ξ) := by rfl

/-- The unnormalized Bayesian density is everywhere finite. -/
theorem bayesianUnnormDensity_ne_top {Θ : Type*} (L π₀ : Θ → ℝ) (ξ : Θ) :
    bayesianUnnormDensity L π₀ ξ ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Measurability of `bayesianUnnormDensity` for measurable likelihood and prior density. -/
theorem measurable_bayesianUnnormDensity {Θ : Type*} [MeasurableSpace Θ] {L π₀ : Θ → ℝ}
    (hL : Measurable L) (hπ₀ : Measurable π₀) :
    Measurable (bayesianUnnormDensity L π₀) := by
  rw [bayesianUnnormDensity_def]
  exact ENNReal.measurable_ofReal.comp (hL.mul hπ₀)

/-- Bayesian posterior measure formed by normalizing the unnormalized density `L * π₀` against a
reference measure `ν`. -/
noncomputable def bayesianPosterior {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    (L π₀ : Θ → ℝ) : Measure Θ :=
  ProbabilityTheory.normalizedDensityMeasure ν (bayesianUnnormDensity L π₀)

/-- Definitional expansion of `bayesianPosterior`. -/
theorem bayesianPosterior_def {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (L π₀ : Θ → ℝ) :
    bayesianPosterior ν L π₀ =
      ProbabilityTheory.normalizedDensityMeasure ν (bayesianUnnormDensity L π₀) := by rfl

/-- Evaluation of `bayesianPosterior` on a measurable set via Bayes' rule. -/
theorem bayesianPosterior_apply {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (L π₀ : Θ → ℝ)
    {s : Set Θ} (hs : MeasurableSet s) :
    bayesianPosterior ν L π₀ s =
      (∫⁻ ξ, bayesianUnnormDensity L π₀ ξ ∂ν)⁻¹ * ∫⁻ ξ in s, bayesianUnnormDensity L π₀ ξ ∂ν :=
  ProbabilityTheory.normalizedDensityMeasure_apply ν (bayesianUnnormDensity L π₀) hs

/-- When the marginal evidence is strictly positive and finite, `bayesianPosterior` is a
probability measure. -/
theorem isProbabilityMeasure_bayesianPosterior {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {L π₀ : Θ → ℝ}
    (hpos : 0 < ∫⁻ ξ, bayesianUnnormDensity L π₀ ξ ∂ν)
    (htop : ∫⁻ ξ, bayesianUnnormDensity L π₀ ξ ∂ν ≠ ⊤) :
    IsProbabilityMeasure (bayesianPosterior ν L π₀) :=
  ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- When the likelihood is proportional to `exp (-η)` with a positive proportionality constant `c`,
the proportionality constant cancels and `bayesianPosterior` equals the Gibbs posterior with
potential `η` and prior measure `μ₀ = ν.withDensity (fun ξ ↦ ENNReal.ofReal (π₀ ξ))`. -/
theorem bayesianPosterior_eq_gibbsPosterior {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    {L π₀ η : Θ → ℝ} {c : ℝ} (hc : 0 < c)
    (hL : ∀ ξ, L ξ = c * Real.exp (-η ξ))
    (hπ₀_meas : AEMeasurable π₀ ν) (hπ₀_nn : ∀ ξ, 0 ≤ π₀ ξ)
    (hη_meas : AEMeasurable η ν)
    (hInt : Integrable (fun ξ ↦ Real.exp (-η ξ))
      (ν.withDensity (fun ξ ↦ ENNReal.ofReal (π₀ ξ)))) :
    bayesianPosterior ν L π₀ =
      ProbabilityTheory.gibbsPosterior (ν.withDensity (fun ξ ↦ ENNReal.ofReal (π₀ ξ))) η := by
  set μ₀ : Measure Θ := ν.withDensity (fun ξ ↦ ENNReal.ofReal (π₀ ξ))
  have hπ₀_enn : AEMeasurable (fun ξ ↦ ENNReal.ofReal (π₀ ξ)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable hπ₀_meas
  have hexp_enn : AEMeasurable (fun ξ ↦ ENNReal.ofReal (Real.exp (-η ξ))) ν :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)).comp_aemeasurable
      hη_meas
  have hprod_enn :
      AEMeasurable (fun ξ ↦ ENNReal.ofReal (π₀ ξ) * ENNReal.ofReal (Real.exp (-η ξ))) ν :=
    hπ₀_enn.mul hexp_enn
  have hdens : ∀ ξ, bayesianUnnormDensity L π₀ ξ =
      ENNReal.ofReal c * (ENNReal.ofReal (π₀ ξ) * ENNReal.ofReal (Real.exp (-η ξ))) := by
    intro ξ
    rw [bayesianUnnormDensity_apply, hL ξ]
    have hmul : c * Real.exp (-η ξ) * π₀ ξ = c * (π₀ ξ * Real.exp (-η ξ)) := by ring
    rw [hmul, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul (hπ₀_nn ξ)]
  have hset_eq : ∀ s : Set Θ, MeasurableSet s →
      ∫⁻ ξ in s, bayesianUnnormDensity L π₀ ξ ∂ν =
        ENNReal.ofReal c * ∫⁻ ξ in s, ENNReal.ofReal (Real.exp (-η ξ)) ∂μ₀ := by
    intro s hs
    simp_rw [hdens]
    rw [lintegral_const_mul'' (ENNReal.ofReal c) hprod_enn.restrict]
    congr 1
    exact (setLIntegral_withDensity_eq_lintegral_mul₀ hπ₀_enn hexp_enn hs).symm
  have huniv_eq : ∫⁻ ξ, bayesianUnnormDensity L π₀ ξ ∂ν =
      ENNReal.ofReal c * ∫⁻ ξ, ENNReal.ofReal (Real.exp (-η ξ)) ∂μ₀ := by
    simpa [Measure.restrict_univ] using hset_eq Set.univ MeasurableSet.univ
  by_cases hμ₀ : μ₀ = 0
  · ext s hs
    rw [bayesianPosterior_apply ν L π₀ hs, hset_eq s hs, hμ₀,
      ProbabilityTheory.gibbsPosterior_apply _ _ hs]
    simp
  · have : NeZero μ₀ := ⟨hμ₀⟩
    have hZ_pos : 0 < ProbabilityTheory.gibbsPartition μ₀ η :=
      ProbabilityTheory.gibbsPartition_pos hInt
    have hZ_enn : ENNReal.ofReal (ProbabilityTheory.gibbsPartition μ₀ η) =
        ∫⁻ ξ, ENNReal.ofReal (Real.exp (-η ξ)) ∂μ₀ := by
      rw [ProbabilityTheory.gibbsPartition_eq_integral,
        ofReal_integral_eq_lintegral_ofReal hInt
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    have hc_ne0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc
    have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
    ext s hs
    rw [bayesianPosterior_apply ν L π₀ hs, huniv_eq, hset_eq s hs, ← hZ_enn,
      ProbabilityTheory.gibbsPosterior_apply μ₀ η hs]
    have hg : ∀ ξ, ENNReal.ofReal (ProbabilityTheory.gibbsDensity μ₀ η ξ) =
        (ENNReal.ofReal (ProbabilityTheory.gibbsPartition μ₀ η))⁻¹ *
          ENNReal.ofReal (Real.exp (-η ξ)) := by
      intro ξ
      rw [ProbabilityTheory.gibbsDensity_apply,
        ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le),
        ENNReal.ofReal_inv_of_pos hZ_pos]
    simp_rw [hg]
    rw [lintegral_const_mul'' _ (hexp_enn.mono_ac (withDensity_absolutelyContinuous _ _)).restrict,
      ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_ne_top), mul_assoc,
      mul_left_comm (ENNReal.ofReal c)⁻¹, ← mul_assoc (ENNReal.ofReal c)⁻¹,
      ENNReal.inv_mul_cancel hc_ne0 hc_ne_top, one_mul]

/-- Specialization of `bayesianPosterior_eq_gibbsPosterior` to the isotropic Gaussian observation
likelihood and quadratic data-misfit potential. -/
theorem bayesianPosterior_gaussianLikelihood_eq_gibbsPosterior {Θ : Type*} [MeasurableSpace Θ]
    {n : ℕ} (ν : Measure Θ) (F : Θ → EuclideanSpace ℝ (Fin n))
    (dObs : EuclideanSpace ℝ (Fin n)) {σObs : ℝ} (hσ : 0 < σObs)
    {π₀ : Θ → ℝ} (hπ₀_meas : AEMeasurable π₀ ν) (hπ₀_nn : ∀ ξ, 0 ≤ π₀ ξ)
    (hF_meas : AEMeasurable F ν)
    (hInt : Integrable (fun ξ ↦ Real.exp (-dataMisfit F dObs σObs ξ))
      (ν.withDensity (fun ξ ↦ ENNReal.ofReal (π₀ ξ)))) :
    bayesianPosterior ν (gaussianLikelihood F dObs σObs) π₀ =
      ProbabilityTheory.gibbsPosterior (ν.withDensity (fun ξ ↦ ENNReal.ofReal (π₀ ξ)))
        (dataMisfit F dObs σObs) := by
  have hc : 0 < (2 * Real.pi * σObs ^ 2) ^ (-(n : ℝ) / 2) := by positivity
  have hη_meas : AEMeasurable (dataMisfit F dObs σObs) ν := by
    rw [dataMisfit_def]
    exact (((aemeasurable_const.sub hF_meas).norm.pow_const 2).div_const (2 * σObs ^ 2))
  exact bayesianPosterior_eq_gibbsPosterior ν hc
    (fun ξ ↦ gaussianLikelihood_eq_const_mul_exp_neg_dataMisfit F dObs hσ.ne' ξ)
    hπ₀_meas hπ₀_nn hη_meas hInt

/-! ### Metropolis–Hastings acceptance ratio, transition operator, and detailed balance -/

/-- Real-valued Metropolis–Hastings acceptance probability `α(ξStar, ξCurr)` for proposing
`ξStar` from current state `ξCurr`, where `Q ξStar ξCurr` denotes the proposal density
`Q(ξStar | ξCurr)` of proposing `ξStar` given `ξCurr`. -/
noncomputable def mhAcceptRatio {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ)
    (ξStar ξCurr : Θ) : ℝ :=
  min 1 ((Q ξCurr ξStar * L ξStar * π₀ ξStar) / (Q ξStar ξCurr * L ξCurr * π₀ ξCurr))

/-- Definitional expansion of `mhAcceptRatio`. -/
theorem mhAcceptRatio_def {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ) :
    mhAcceptRatio L π₀ Q = fun ξStar ξCurr ↦
      min 1 ((Q ξCurr ξStar * L ξStar * π₀ ξStar) / (Q ξStar ξCurr * L ξCurr * π₀ ξCurr)) := by
  rfl

/-- Pointwise evaluation of `mhAcceptRatio`. -/
@[simp, grind =]
theorem mhAcceptRatio_apply {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ) (ξStar ξCurr : Θ) :
    mhAcceptRatio L π₀ Q ξStar ξCurr =
      min 1 ((Q ξCurr ξStar * L ξStar * π₀ ξStar) / (Q ξStar ξCurr * L ξCurr * π₀ ξCurr)) := by
  rfl

/-- Real-valued Metropolis–Hastings transition operator
`h(ξStar, ξCurr) = Q(ξStar | ξCurr) * α(ξStar, ξCurr)` representing the accepted transition
density from current state `ξCurr` to candidate state `ξStar`. -/
noncomputable def mhTransitionOp {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ)
    (ξStar ξCurr : Θ) : ℝ :=
  Q ξStar ξCurr * mhAcceptRatio L π₀ Q ξStar ξCurr

/-- Definitional expansion of `mhTransitionOp`. -/
theorem mhTransitionOp_def {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ) :
    mhTransitionOp L π₀ Q = fun ξStar ξCurr ↦
      Q ξStar ξCurr * mhAcceptRatio L π₀ Q ξStar ξCurr := by rfl

/-- Pointwise evaluation of `mhTransitionOp`. -/
@[simp, grind =]
theorem mhTransitionOp_apply {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ) (ξStar ξCurr : Θ) :
    mhTransitionOp L π₀ Q ξStar ξCurr =
      Q ξStar ξCurr * mhAcceptRatio L π₀ Q ξStar ξCurr := by rfl

/-- Symmetric-proposal simplification of the Metropolis–Hastings acceptance probability. -/
theorem mhAcceptRatio_of_symm {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ) {ξStar ξCurr : Θ}
    (hsymm : Q ξCurr ξStar = Q ξStar ξCurr) (hQ : Q ξStar ξCurr ≠ 0) :
    mhAcceptRatio L π₀ Q ξStar ξCurr =
      min 1 ((L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr)) := by
  rw [mhAcceptRatio_apply, hsymm, mul_assoc (Q ξStar ξCurr), mul_assoc (Q ξStar ξCurr),
    mul_div_mul_left _ _ hQ]

/-- Detailed balance for the Metropolis–Hastings transition operator `h(ξStar, ξCurr)` with
respect to the normalized posterior density `(L ξ * π₀ ξ) / Z`. -/
theorem mhTransitionOp_detailedBalance {Θ : Type*} (L π₀ : Θ → ℝ) (Q : Θ → Θ → ℝ)
    {ξCurr ξStar : Θ} {Z : ℝ}
    (hCurr : 0 < L ξCurr * π₀ ξCurr) (hStar : 0 < L ξStar * π₀ ξStar)
    (hQfwd : 0 < Q ξStar ξCurr) (hQbwd : 0 < Q ξCurr ξStar) (hZ : 0 < Z) :
    ((L ξCurr * π₀ ξCurr) / Z) * mhTransitionOp L π₀ Q ξStar ξCurr =
      ((L ξStar * π₀ ξStar) / Z) * mhTransitionOp L π₀ Q ξCurr ξStar := by
  have h1 : 0 < ((L ξCurr * π₀ ξCurr) / Z) * Q ξStar ξCurr := by positivity
  have h2 : 0 < ((L ξStar * π₀ ξStar) / Z) * Q ξCurr ξStar := by positivity
  rw [mhTransitionOp_apply, mhTransitionOp_apply, mhAcceptRatio_apply, mhAcceptRatio_apply,
    ← mul_assoc, ← mul_assoc, mul_min_of_nonneg _ _ h1.le, mul_min_of_nonneg _ _ h2.le,
    mul_one, mul_one]
  have hL : ((L ξCurr * π₀ ξCurr) / Z) * Q ξStar ξCurr *
      ((Q ξCurr ξStar * L ξStar * π₀ ξStar) / (Q ξStar ξCurr * L ξCurr * π₀ ξCurr)) =
      ((L ξStar * π₀ ξStar) / Z) * Q ξCurr ξStar := by
    have hLc : L ξCurr ≠ 0 := left_ne_zero_of_mul hCurr.ne'
    have hPc : π₀ ξCurr ≠ 0 := right_ne_zero_of_mul hCurr.ne'
    field_simp [hZ.ne', hQfwd.ne', hLc, hPc]
  have hR : ((L ξStar * π₀ ξStar) / Z) * Q ξCurr ξStar *
      ((Q ξStar ξCurr * L ξCurr * π₀ ξCurr) / (Q ξCurr ξStar * L ξStar * π₀ ξStar)) =
      ((L ξCurr * π₀ ξCurr) / Z) * Q ξStar ξCurr := by
    have hLs : L ξStar ≠ 0 := left_ne_zero_of_mul hStar.ne'
    have hPs : π₀ ξStar ≠ 0 := right_ne_zero_of_mul hStar.ne'
    field_simp [hZ.ne', hQbwd.ne', hLs, hPs]
  rw [hL, hR, min_comm]

/-- Compatibility between `mhAcceptRatio` and `ProbabilityTheory.mhAcceptProb` lifted via
`ENNReal.ofReal` (accounting for the swapped argument order `q ξCurr ξStar = Q ξStar ξCurr`). -/
theorem mhAcceptRatio_eq_toReal_mhAcceptProb {Θ : Type*} {L π₀ : Θ → ℝ} {Q : Θ → Θ → ℝ}
    {ξStar ξCurr : Θ}
    (hCurr : 0 < L ξCurr * π₀ ξCurr) (hStar : 0 ≤ L ξStar * π₀ ξStar)
    (hQfwd : 0 < Q ξStar ξCurr) (hQbwd : 0 ≤ Q ξCurr ξStar) :
    (ProbabilityTheory.mhAcceptProb (bayesianUnnormDensity L π₀)
        (fun θ θ' ↦ ENNReal.ofReal (Q θ' θ)) ξCurr ξStar).toReal =
      mhAcceptRatio L π₀ Q ξStar ξCurr := by
  have hprod_ne : (L ξCurr * π₀ ξCurr) * Q ξStar ξCurr ≠ 0 := (mul_pos hCurr hQfwd).ne'
  rw [bayesianUnnormDensity_def,
    ProbabilityTheory.mhAcceptProb_ofReal_toReal (π := fun ξ ↦ L ξ * π₀ ξ)
      (q := fun θ θ' ↦ Q θ' θ) hCurr.le hStar hQfwd.le hQbwd,
    ite_eq_right_iff.mpr fun h ↦ (hprod_ne h).elim, mhAcceptRatio_apply]
  congr 2 <;> ring

/-- For any positive target weights with `L ξStar * π₀ ξStar < L ξCurr * π₀ ξCurr`, positive
symmetric proposal `Q`, and positive normalizing constant `Z`, the argument-swapped detailed
balance equation fails strictly. -/
theorem printed_detailedBalance_ne_of_lt {Θ : Type*} {L π₀ : Θ → ℝ} {Q : Θ → Θ → ℝ}
    {ξCurr ξStar : Θ} {Z : ℝ}
    (hCurr : 0 < L ξCurr * π₀ ξCurr) (hStar : 0 < L ξStar * π₀ ξStar)
    (hlt : L ξStar * π₀ ξStar < L ξCurr * π₀ ξCurr)
    (hQ : 0 < Q ξStar ξCurr) (hsymm : Q ξCurr ξStar = Q ξStar ξCurr) (hZ : 0 < Z) :
    ((L ξCurr * π₀ ξCurr) / Z) * mhTransitionOp L π₀ Q ξCurr ξStar ≠
      ((L ξStar * π₀ ξStar) / Z) * mhTransitionOp L π₀ Q ξStar ξCurr := by
  have hrat_gt : 1 ≤ (L ξCurr * π₀ ξCurr) / (L ξStar * π₀ ξStar) :=
    (one_le_div hStar).mpr hlt.le
  have hrat_lt : (L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr) ≤ 1 :=
    (div_le_one hCurr).mpr hlt.le
  have hα1 : mhAcceptRatio L π₀ Q ξCurr ξStar = 1 := by
    rw [mhAcceptRatio_of_symm L π₀ Q hsymm.symm (hsymm ▸ hQ.ne'), min_eq_left hrat_gt]
  have hα2 : mhAcceptRatio L π₀ Q ξStar ξCurr =
      (L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr) := by
    rw [mhAcceptRatio_of_symm L π₀ Q hsymm hQ.ne', min_eq_right hrat_lt]
  rw [mhTransitionOp_apply, mhTransitionOp_apply, hα1, hα2, hsymm, mul_one]
  apply ne_of_gt
  have hmul : (L ξStar * π₀ ξStar) * ((L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr)) <
      L ξCurr * π₀ ξCurr := by
    have h1 : (L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr) < 1 := (div_lt_one hCurr).mpr hlt
    calc
      (L ξStar * π₀ ξStar) * ((L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr))
          < (L ξStar * π₀ ξStar) * 1 := mul_lt_mul_of_pos_left h1 hStar
      _ = L ξStar * π₀ ξStar := mul_one _
      _ < L ξCurr * π₀ ξCurr := hlt
  have hdiv : ((L ξStar * π₀ ξStar) * ((L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr))) / Z *
      Q ξStar ξCurr < ((L ξCurr * π₀ ξCurr) / Z) * Q ξStar ξCurr :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hmul hZ) hQ
  calc
    ((L ξStar * π₀ ξStar) / Z) *
        (Q ξStar ξCurr * ((L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr)))
      = ((L ξStar * π₀ ξStar) * ((L ξStar * π₀ ξStar) / (L ξCurr * π₀ ξCurr))) / Z *
          Q ξStar ξCurr := by ring
    _ < ((L ξCurr * π₀ ξCurr) / Z) * Q ξStar ξCurr := hdiv

/-- Genuine 1D Gaussian Bayesian inverse-problem counterexample demonstrating that the
argument-swapped detailed balance equation fails strictly under all standing assumptions (positive
Gaussian likelihood, positive normalized standard Gaussian prior, positive symmetric normalized
Gaussian random-walk proposal, and every positive evidence constant `Z`). -/
theorem exists_counterexample_printed_detailedBalance :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (dObs : EuclideanSpace ℝ (Fin 1)) (σObs : ℝ)
      (π₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ξCurr ξStar : EuclideanSpace ℝ (Fin 1)),
      0 < σObs ∧
      (∀ ξ, 0 < gaussianLikelihood F dObs σObs ξ) ∧
      (∀ ξ, 0 < π₀ ξ) ∧
      (∫⁻ ξ, ENNReal.ofReal (π₀ ξ) ∂volume = 1) ∧
      (∀ ξ' ξ, 0 < Q ξ' ξ) ∧
      (∀ ξ' ξ, Q ξ' ξ = Q ξ ξ') ∧
      (∀ ξ, ∫⁻ ξ', ENNReal.ofReal (Q ξ' ξ) ∂volume = 1) ∧
      ∀ Z : ℝ, 0 < Z →
        let L := gaussianLikelihood F dObs σObs
        ((L ξCurr * π₀ ξCurr) / Z) * mhTransitionOp L π₀ Q ξCurr ξStar ≠
          ((L ξStar * π₀ ξStar) / Z) * mhTransitionOp L π₀ Q ξStar ξCurr := by
  let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let dObs : EuclideanSpace ℝ (Fin 1) := 0
  let σObs : ℝ := 1
  let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun ξ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 1 ξ
  let Q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun ξ' ξ ↦ TauCeti.Probability.multivariateGaussianPDFReal ξ 1 ξ'
  let ξCurr : EuclideanSpace ℝ (Fin 1) := 0
  let ξStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h1S : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hgauss_formula : ∀ m x : EuclideanSpace ℝ (Fin 1),
      TauCeti.Probability.multivariateGaussianPDFReal m (1 : Matrix (Fin 1) (Fin 1) ℝ) x =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / 2) := by
    intro m x
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp
    rw [h1,
      ProbabilityTheory.multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik m
        (h1 ▸ h1S) x,
      ProbabilityTheory.mvnNegLogLik_smul_one m one_ne_zero x,
      Real.rpow_def_of_pos (by positivity : 0 < 2 * Real.pi), ← Real.exp_add]
    simp only [Fintype.card_fin, Nat.cast_one, one_pow, mul_one, div_one]
    congr 1
    ring
  have hgauss_int : ∀ m : EuclideanSpace ℝ (Fin 1),
      ∫⁻ x, ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal m (1 : Matrix (Fin 1) (Fin 1) ℝ) x)
        ∂volume = 1 := by
    intro m
    have hmeas := TauCeti.Probability.multivariateGaussian_eq_withDensity h1S m
    have hprob : IsProbabilityMeasure (ProbabilityTheory.multivariateGaussian m
        (1 : Matrix (Fin 1) (Fin 1) ℝ)) := inferInstance
    have h1 := hprob.measure_univ
    rw [hmeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      TauCeti.Probability.multivariateGaussianPDF_def] at h1
    exact h1
  refine ⟨F, dObs, σObs, π₀, Q, ξCurr, ξStar, zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    exact gaussianLikelihood_pos F dObs zero_lt_one ξ
  · intro ξ
    rw [show π₀ ξ = TauCeti.Probability.multivariateGaussianPDFReal 0 1 ξ from rfl,
      hgauss_formula]
    positivity
  · exact hgauss_int 0
  · intro ξ' ξ
    rw [show Q ξ' ξ = TauCeti.Probability.multivariateGaussianPDFReal ξ 1 ξ' from rfl,
      hgauss_formula]
    positivity
  · intro ξ' ξ
    change TauCeti.Probability.multivariateGaussianPDFReal ξ 1 ξ' =
      TauCeti.Probability.multivariateGaussianPDFReal ξ' 1 ξ
    rw [hgauss_formula, hgauss_formula, norm_sub_rev]
  · intro ξ
    exact hgauss_int ξ
  · intro Z hZ
    have hL_pos : ∀ ξ, 0 < gaussianLikelihood F dObs σObs ξ :=
      fun ξ ↦ gaussianLikelihood_pos F dObs zero_lt_one ξ
    have hπ₀_pos : ∀ ξ, 0 < π₀ ξ := fun ξ ↦ by
      change 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 1 ξ
      rw [hgauss_formula]
      positivity
    have hQ_pos : 0 < Q ξStar ξCurr := by
      change 0 < TauCeti.Probability.multivariateGaussianPDFReal ξCurr 1 ξStar
      rw [hgauss_formula]
      positivity
    have hQ_symm : Q ξCurr ξStar = Q ξStar ξCurr := by
      change TauCeti.Probability.multivariateGaussianPDFReal ξStar 1 ξCurr =
        TauCeti.Probability.multivariateGaussianPDFReal ξCurr 1 ξStar
      rw [hgauss_formula, hgauss_formula, norm_sub_rev]
    have hnorm1 : ‖ξStar‖ = 1 := by simp [ξStar]
    have hL0 : gaussianLikelihood F dObs σObs ξCurr = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [gaussianLikelihood_eq_const_mul_exp_neg_dataMisfit F dObs one_ne_zero ξCurr,
        dataMisfit_apply]
      simp [F, dObs, ξCurr]
    have hL1 : gaussianLikelihood F dObs σObs ξStar =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2)) := by
      rw [gaussianLikelihood_eq_const_mul_exp_neg_dataMisfit F dObs one_ne_zero ξStar,
        dataMisfit_apply]
      simp [F, dObs, hnorm1]
    have hπ0 : π₀ ξCurr = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      change TauCeti.Probability.multivariateGaussianPDFReal 0 1 ξCurr = _
      rw [hgauss_formula]
      simp [ξCurr]
    have hπ1 : π₀ ξStar = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2)) := by
      change TauCeti.Probability.multivariateGaussianPDFReal 0 1 ξStar = _
      rw [hgauss_formula, sub_zero, hnorm1]
      norm_num
    have hlt : gaussianLikelihood F dObs σObs ξStar * π₀ ξStar <
        gaussianLikelihood F dObs σObs ξCurr * π₀ ξCurr := by
      rw [hL1, hπ1, hL0, hπ0]
      have hc2 : 0 < ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 := by positivity
      have hexp_lt : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) < 1 := by
        rw [← Real.exp_add]
        norm_num
      calc
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2)) *
            ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2)))
          = ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 *
              (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ))) := by ring
        _ < ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ 2 * 1 := mul_lt_mul_of_pos_left hexp_lt hc2
        _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by ring
    exact printed_detailedBalance_ne_of_lt
      (mul_pos (hL_pos ξCurr) (hπ₀_pos ξCurr))
      (mul_pos (hL_pos ξStar) (hπ₀_pos ξStar))
      hlt hQ_pos hQ_symm hZ

/-! ### Measure-theoretic Metropolis–Hastings kernel, reversibility, and invariance -/

/-- Measure-theoretic Metropolis–Hastings Markov kernel targeting `bayesianPosterior ν L π₀` with
proposal density `q` relative to the reference measure `ν`. -/
noncomputable def bayesianMHKernel {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν]
    (L π₀ : Θ → ℝ) (q : Θ → Θ → ℝ≥0∞) : Kernel Θ Θ :=
  ProbabilityTheory.mhKernel ν (bayesianUnnormDensity L π₀) q

/-- Definitional expansion of `bayesianMHKernel`. -/
theorem bayesianMHKernel_def {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) [SFinite ν]
    (L π₀ : Θ → ℝ) (q : Θ → Θ → ℝ≥0∞) :
    bayesianMHKernel ν L π₀ q = ProbabilityTheory.mhKernel ν (bayesianUnnormDensity L π₀) q := by
  rfl

/-- When the proposal density `q` integrates to `1` against `ν`, `bayesianMHKernel` is a Markov
kernel. -/
theorem isMarkovKernel_bayesianMHKernel {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [SFinite ν] {L π₀ : Θ → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hL : Measurable L) (hπ₀ : Measurable π₀) (hq : Measurable (Function.uncurry q))
    (hprob : ∀ ξ, ∫⁻ ξ', q ξ ξ' ∂ν = 1) :
    IsMarkovKernel (bayesianMHKernel ν L π₀ q) :=
  ProbabilityTheory.isMarkovKernel_mhKernel ν
    (measurable_bayesianUnnormDensity hL hπ₀) hq hprob

/-- Pushing forward a proposal sample `ξStar ~ ν.withDensity (q ξ)` together with an independent
`Uniform[0, 1]` draw through the accept/reject step reproduces the one-step transition law of
`bayesianMHKernel`. -/
theorem map_acceptRejectStep_bayesianMHKernel {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [SFinite ν] {L π₀ : Θ → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hL : Measurable L) (hπ₀ : Measurable π₀) (hq : Measurable (Function.uncurry q))
    (hprob : ∀ ξ, ∫⁻ ξ', q ξ ξ' ∂ν = 1) (ξ : Θ) :
    Measure.map
        (ProbabilityTheory.acceptRejectStep
          (ProbabilityTheory.mhAcceptProb (bayesianUnnormDensity L π₀) q) ξ)
        ((ProbabilityTheory.proposalDensityKernel ν q ξ).prod
          (TauCeti.Probability.uniformMeasure 0 1)) =
      bayesianMHKernel ν L π₀ q ξ := by
  have : IsMarkovKernel (ProbabilityTheory.proposalDensityKernel ν q) :=
    ProbabilityTheory.isMarkovKernel_proposalDensityKernel ν hq hprob
  rw [bayesianMHKernel_def, ProbabilityTheory.mhKernel_def]
  exact ProbabilityTheory.map_acceptRejectStep_prod_eq_acceptRejectKernel
    (ProbabilityTheory.proposalDensityKernel ν q)
    (ProbabilityTheory.measurable_uncurry_mhAcceptProb
      (measurable_bayesianUnnormDensity hL hπ₀) hq)
    (ProbabilityTheory.mhAcceptProb_le_one _ _) ξ

/-- Measure-theoretic detailed balance (reversibility) of `bayesianMHKernel` with respect to
`bayesianPosterior ν L π₀`. -/
theorem isReversible_bayesianMHKernel {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [SigmaFinite ν] {L π₀ : Θ → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hL : Measurable L) (hπ₀ : Measurable π₀) (hq : Measurable (Function.uncurry q))
    (hq_top : ∀ ξ ξ', q ξ ξ' ≠ ⊤) :
    (bayesianMHKernel ν L π₀ q).IsReversible (bayesianPosterior ν L π₀) :=
  ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure ν
    (measurable_bayesianUnnormDensity hL hπ₀) hq
    (bayesianUnnormDensity_ne_top L π₀) hq_top

/-- Stationarity (invariance) of `bayesianPosterior ν L π₀` under `bayesianMHKernel`. -/
theorem invariant_bayesianMHKernel {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ)
    [SigmaFinite ν] {L π₀ : Θ → ℝ} {q : Θ → Θ → ℝ≥0∞}
    (hL : Measurable L) (hπ₀ : Measurable π₀) (hq : Measurable (Function.uncurry q))
    (hq_top : ∀ ξ ξ', q ξ ξ' ≠ ⊤) (hprob : ∀ ξ, ∫⁻ ξ', q ξ ξ' ∂ν = 1) :
    (bayesianMHKernel ν L π₀ q).Invariant (bayesianPosterior ν L π₀) :=
  ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure ν
    (measurable_bayesianUnnormDensity hL hπ₀) hq
    (bayesianUnnormDensity_ne_top L π₀) hq_top hprob

end Papers.arxiv_2211_04026
