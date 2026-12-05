module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Sufficiency.NeymanFisher
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Papers.arxiv_2208_03630.GeneralizedEstimators

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Tilted
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Tilted

/-!
# Normal Location Family Example

Formalization of Section 7.2 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and Fisher
Information Bounds*:

- **General location family**: location measure `locationMeasure f θ` ($P_\theta(dx) =
  f(x - \theta) \, dx$), probability measure verification `isProbabilityMeasure_locationMeasure`,
  and median property `cdf_locationMeasure_self`.
- **Normal location family and sufficient statistic**: sample-mean sufficiency pushforward law
  `map_sampleMean_iidNormal_eq_normalSufficientMeasure` (and its canonical
  `ProbabilityTheory.sampleMean` bridge
  `map_sampleMean_iidNormal_eq_normalSufficientMeasure_canonical` and
  `hasLaw_sampleMean_iidNormal`) showing that the sample mean of $n > 0$ i.i.d.
  $N(\theta, \sigma^2)$ observations has distribution `normalSufficientMeasure n σ θ`
  ($N(\theta, \sigma^2 / n)$), measure-theoretic sufficiency
  `isCondExpSufficientStatistic_sampleMean_iidNormal` and MLE uniqueness
  `mle_iidNormal_iff_eq_sampleMean`, together with the global model chart
  `normalLocationChart`.
- **Standardized score, pivotal distribution, and unit $\Lambda$-efficiency**: linear
  standardized score `normalStdScore`, root characterization `normalStdScore_root_iff`, pivotal
  $N(0, 1)$ vertical distribution `map_normalStdScore_eq_stdGaussian`, horizontal sampling
  distribution `map_affine_stdGaussian_eq_normalSufficientMeasure`, quadratic-mean score regularity
  `hasScoreAt_normalSufficientMeasure` and Fisher information $n / \sigma^2$, membership in
  $\mathcal{G}$ (`normalStdScore_isGenEstimator`), pointwise identification with
  `stdGenEstimator` (`stdGenEstimator_normalScore_eq`), and unit $\Lambda$-efficiency of
  `normalStdScore` and `id`.

## Main declarations

- `Papers.arxiv_2208_03630.locationMeasure`,
  `Papers.arxiv_2208_03630.isProbabilityMeasure_locationMeasure`,
  `Papers.arxiv_2208_03630.cdf_locationMeasure_self`.
- `Papers.arxiv_2208_03630.normalSufficientMeasure`,
  `Papers.arxiv_2208_03630.normalSufficientMeasure_one_eq_locationMeasure`,
  `Papers.arxiv_2208_03630.map_sampleMean_iidNormal_eq_normalSufficientMeasure`,
  `Papers.arxiv_2208_03630.map_sampleMean_iidNormal_eq_normalSufficientMeasure_canonical`,
  `Papers.arxiv_2208_03630.hasLaw_sampleMean_iidNormal`,
  `Papers.arxiv_2208_03630.isCondExpSufficientStatistic_sampleMean_iidNormal`,
  `Papers.arxiv_2208_03630.mle_iidNormal_iff_eq_sampleMean`,
  `Papers.arxiv_2208_03630.normalLocationChart`,
  `Papers.arxiv_2208_03630.normalLocationChart_paramMeasure`.
- `Papers.arxiv_2208_03630.normalStdScore`,
  `Papers.arxiv_2208_03630.deriv_normalStdScore`,
  `Papers.arxiv_2208_03630.normalStdScore_root_iff`,
  `Papers.arxiv_2208_03630.map_normalStdScore_eq_stdGaussian`,
  `Papers.arxiv_2208_03630.map_affine_stdGaussian_eq_normalSufficientMeasure`,
  `Papers.arxiv_2208_03630.hasScoreAt_normalSufficientMeasure`,
  `Papers.arxiv_2208_03630.toReal_fisherInfo_normalSufficientMeasure`,
  `Papers.arxiv_2208_03630.normalStdScore_isGenEstimator`,
  `Papers.arxiv_2208_03630.stdGenEstimator_normalScore_eq`,
  `Papers.arxiv_2208_03630.genEstimatorLambda_normalStdScore`,
  `Papers.arxiv_2208_03630.genEstimatorLambdaEff_normalStdScore`,
  `Papers.arxiv_2208_03630.pointEstimatorLambda_normalMean`,
  `Papers.arxiv_2208_03630.pointEstimatorLambdaEff_normalMean`.

## Source correspondence

- `m2rev1.tex` (`arXiv:2208.03630`, Section 7.2, "Normal Location
  Family").

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_03630

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Section 7.2: Normal Location Family -/

section NormalLocationFamily

/-- General location family measure $P_\theta(dx) = f(x - \theta) \, dx$ generated by a density
template $f : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def locationMeasure (f : ℝ → ℝ) (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f (x - θ)))

/-- Definitional unfolding of `locationMeasure`. -/
lemma locationMeasure_def (f : ℝ → ℝ) (θ : ℝ) :
    locationMeasure f θ = volume.withDensity (fun x ↦ ENNReal.ofReal (f (x - θ))) := rfl

/-- Pointwise evaluation of `locationMeasure`. -/
@[simp, grind =] theorem locationMeasure_apply (f : ℝ → ℝ) (θ : ℝ) :
    locationMeasure f θ = volume.withDensity (fun x ↦ ENNReal.ofReal (f (x - θ))) := rfl

private lemma integrable_of_integral_eq_one {f : ℝ → ℝ} (hf_mass : ∫ x, f x = 1) :
    Integrable f volume := by
  by_contra hni
  rw [integral_undef hni] at hf_mass
  exact zero_ne_one hf_mass

/-- Every measurable nonnegative density template $f$ with $\int f(x) \, dx = 1$ defines a
probability measure `locationMeasure f θ` for every location parameter $\theta \in \mathbb{R}$. -/
theorem isProbabilityMeasure_locationMeasure {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_mass : ∫ x, f x = 1) (θ : ℝ) :
    IsProbabilityMeasure (locationMeasure f θ) := by
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf_mass
  have hm_shift : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - θ))) :=
    (hf_meas.comp (measurable_id.sub_const θ)).ennreal_ofReal
  refine ⟨?_⟩
  rw [locationMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hmp : MeasurePreserving (fun y : ℝ ↦ y + θ) volume volume :=
    measurePreserving_add_right volume θ
  conv_lhs => rw [← hmp.map_eq]
  rw [lintegral_map hm_shift hmp.measurable]
  simp_rw [add_sub_cancel_right]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hf_mass, ENNReal.ofReal_one]

/-- When $\int_{-\infty}^0 f(x) \, dx = 1 / 2$, the location parameter $\theta$ is the median of
`locationMeasure f θ` ($\mathrm{cdf}(P_\theta)(\theta) = 1 / 2$). -/
theorem cdf_locationMeasure_self {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[volume] f) (hf_mass : ∫ x, f x = 1)
    (hf_med : ∫ x in Set.Iic 0, f x = 1 / 2) (θ : ℝ) :
    ProbabilityTheory.cdf (locationMeasure f θ) θ = 1 / 2 := by
  have : IsProbabilityMeasure (locationMeasure f θ) :=
    isProbabilityMeasure_locationMeasure hf_meas hf_nn hf_mass θ
  have hf_int : Integrable f volume := integrable_of_integral_eq_one hf_mass
  have hm_shift : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f (x - θ))) :=
    (hf_meas.comp (measurable_id.sub_const θ)).ennreal_ofReal
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, locationMeasure_apply,
    withDensity_apply _ measurableSet_Iic]
  have hmp : MeasurePreserving (fun y : ℝ ↦ y + θ) volume volume :=
    measurePreserving_add_right volume θ
  have hpre : (fun y : ℝ ↦ y + θ) ⁻¹' Set.Iic θ = Set.Iic 0 := by ext y; simp
  have hlint : ∫⁻ x in Set.Iic θ, ENNReal.ofReal (f (x - θ)) ∂volume =
      ∫⁻ y in Set.Iic 0, ENNReal.ofReal (f y) ∂volume := by
    conv_lhs => rw [← hmp.map_eq]
    rw [setLIntegral_map measurableSet_Iic hm_shift hmp.measurable, hpre]
    simp_rw [add_sub_cancel_right]
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_restrict_of_ae hf_nn),
    hf_med, ENNReal.toReal_ofReal (by norm_num)]

/-- Sufficient statistic distribution $\bar{X} \sim N(\theta, \sigma^2 / n)$ for $n$ i.i.d.
observations from $N(\theta, \sigma^2)$. -/
@[expose] noncomputable def normalSufficientMeasure (n : ℕ) (σ : ℝ≥0) (θ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal θ (σ ^ 2 / n)

/-- Definitional unfolding of `normalSufficientMeasure`. -/
lemma normalSufficientMeasure_def (n : ℕ) (σ : ℝ≥0) (θ : ℝ) :
    normalSufficientMeasure n σ θ = ProbabilityTheory.gaussianReal θ (σ ^ 2 / n) := rfl

/-- Pointwise evaluation of `normalSufficientMeasure`. -/
@[simp, grind =] theorem normalSufficientMeasure_apply (n : ℕ) (σ : ℝ≥0) (θ : ℝ) :
    normalSufficientMeasure n σ θ = ProbabilityTheory.gaussianReal θ (σ ^ 2 / n) := rfl

/-- Every `normalSufficientMeasure n σ θ` is a probability measure. -/
instance instIsProbabilityMeasureNormalSufficientMeasure (n : ℕ) (σ : ℝ≥0) (θ : ℝ) :
    IsProbabilityMeasure (normalSufficientMeasure n σ θ) := by
  rw [normalSufficientMeasure_apply]; infer_instance

/-- For $n = 1$ and $\sigma > 0$, the sufficient-statistic distribution
`normalSufficientMeasure 1 σ θ` ($N(\theta, \sigma^2)$) coincides with the normal location family
measure `locationMeasure` generated by the rescaled standard normal density
$x \mapsto f(x / \sigma) / \sigma$, where $f = \mathrm{gaussianPDFReal}\;0\;1$
(`m2rev1.tex:753–763`). -/
theorem normalSufficientMeasure_one_eq_locationMeasure {σ : ℝ≥0} (hσ : 0 < σ) (θ : ℝ) :
    normalSufficientMeasure 1 σ θ =
      locationMeasure
        (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 (x / (σ : ℝ)) / (σ : ℝ)) θ := by
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [normalSufficientMeasure_apply, Nat.cast_one, div_one,
    ProbabilityTheory.gaussianReal_of_var_ne_zero θ hv, locationMeasure_apply]
  congr 1
  ext x
  simp only [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def,
    NNReal.coe_pow, NNReal.coe_one, mul_one, sub_zero]
  congr 1
  have hexp : -(x - θ) ^ 2 / (2 * (σ : ℝ) ^ 2) = -((x - θ) / (σ : ℝ)) ^ 2 / 2 := by
    field_simp [hσ_pos.ne']
  rw [hexp, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ_pos.le,
    mul_inv, div_eq_mul_inv]
  ring

/-- For $n > 0$ i.i.d. observations from $N(\theta, \sigma^2)$, the pushforward law of the
sample mean $\bar{x} = n^{-1} \sum_{i=1}^n x_i$ equals `normalSufficientMeasure n σ θ`
($N(\theta, \sigma^2 / n)$). -/
theorem map_sampleMean_iidNormal_eq_normalSufficientMeasure {n : ℕ} (hn : 0 < n)
    (σ : ℝ≥0) (θ : ℝ) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal θ (σ ^ 2)).map
      (fun x : Fin n → ℝ ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, x i)) =
    normalSufficientMeasure n σ θ := by
  classical
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal θ (σ ^ 2)
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin n,
      HasLaw (fun x : Fin n → ℝ ↦ x i) (ProbabilityTheory.gaussianReal θ (σ ^ 2)) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hsum : ∀ s : Finset (Fin n),
      HasLaw (∑ i ∈ s, fun x : Fin n → ℝ ↦ x i)
        (ProbabilityTheory.gaussianReal (s.card • θ) (s.card • σ ^ 2)) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, zero_smul,
        ProbabilityTheory.gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hadd :=
        (hindep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hlaw j).aemeasurable) hi).symm.hasLaw_add
          (hlaw i) ih
      rw [ProbabilityTheory.gaussianReal_conv_gaussianReal] at hadd
      simpa only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, succ_nsmul'] using hadd
  have hsum_univ :
      HasLaw (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i)
        (ProbabilityTheory.gaussianReal (n • θ) (n • σ ^ 2)) μ := by
    have hfn : (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) =
        ∑ i ∈ Finset.univ, fun x : Fin n → ℝ ↦ x i := by
      funext x
      simp
    have h := hsum Finset.univ
    simpa only [← hfn, Finset.card_univ, Fintype.card_fin] using h
  have hmean := ProbabilityTheory.gaussianReal_const_mul hsum_univ (n : ℝ)⁻¹
  rw [hmean.map_eq, normalSufficientMeasure_apply]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  congr 1
  · rw [nsmul_eq_mul, inv_mul_cancel_left₀ hn_ne]
  · apply NNReal.coe_injective
    push_cast
    field_simp
    ring

/-- Canonical `ProbabilityTheory.sampleMean` pushforward law for $n > 0$ i.i.d. observations
from $N(\theta, \sigma^2)$: the pushforward equals `normalSufficientMeasure n σ θ`. -/
theorem map_sampleMean_iidNormal_eq_normalSufficientMeasure_canonical {n : ℕ} (hn : 0 < n)
    (σ : ℝ≥0) (θ : ℝ) :
    (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal θ (σ ^ 2)).map
      (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) =
    normalSufficientMeasure n σ θ := by
  have hfn : (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) =
      fun x : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, x i := by
    rw [ProbabilityTheory.sampleMean_def]
    ext x
    simp only [Fintype.card_fin, div_eq_inv_mul]
  rw [hfn]
  exact map_sampleMean_iidNormal_eq_normalSufficientMeasure hn σ θ

/-- Law of the canonical sample mean `ProbabilityTheory.sampleMean` for $n > 0$ i.i.d.
observations from $N(\theta, \sigma^2)$. -/
theorem hasLaw_sampleMean_iidNormal {n : ℕ} (hn : 0 < n) (σ : ℝ≥0) (θ : ℝ) :
    HasLaw (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ)
      (normalSufficientMeasure n σ θ)
      (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal θ (σ ^ 2)) := by
  refine ⟨?_, map_sampleMean_iidNormal_eq_normalSufficientMeasure_canonical hn σ θ⟩
  have hm : Measurable (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) := by
    rw [ProbabilityTheory.sampleMean_def]
    fun_prop
  exact hm.aemeasurable

/-- Measure-theoretic sufficiency of the canonical sample mean `ProbabilityTheory.sampleMean`
for $n$ i.i.d. normal location observations
$\theta \mapsto \mathcal{N}(\theta, \sigma^2)^{\otimes n}$ ($\sigma > 0$). -/
theorem isCondExpSufficientStatistic_sampleMean_iidNormal (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ProbabilityTheory.IsCondExpSufficientStatistic
      (fun θ : ℝ ↦ Measure.pi fun _ : Fin n ↦
        ProbabilityTheory.gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩)
      (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) :=
  ProbabilityTheory.isCondExpSufficientStatistic_sampleMean_pi_gaussianReal n hσ

/-- Uniqueness of the maximum-likelihood estimator for an i.i.d. normal location sample
$x \in \mathbb{R}^n$ ($n > 0$, $\sigma > 0$): $\theta_0$ maximizes the joint Gaussian density
$\theta \mapsto \prod_{i=1}^n \varphi_{\theta, \sigma^2}(x_i)$ if and only if
$\theta_0 = \bar{x}$. -/
theorem mle_iidNormal_iff_eq_sampleMean {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin n → ℝ) (θ₀ : ℝ) :
    (∀ θ : ℝ,
      (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) ≤
        (∏ i : Fin n, ProbabilityTheory.gaussianPDFReal θ₀ ⟨σ ^ 2, sq_nonneg σ⟩ (x i))) ↔
      θ₀ = ProbabilityTheory.sampleMean x :=
  ProbabilityTheory.gaussianReal_pi_mle_iff_eq_sampleMean hn hσ x θ₀

/-- Global statistical model chart for the normal location family
$\{N(\theta, \sigma^2 / n) : \theta \in \mathbb{R}\}$. -/
@[expose]
noncomputable def normalLocationChart (n : ℕ) (σ : ℝ≥0) : StatModelChart ℝ ℝ where
  model := normalSufficientMeasure n σ
  isProbability _ := inferInstance
  coord := id
  paramSet := Set.univ
  isOpen_paramSet := isOpen_univ
  ordConnected_paramSet := Set.ordConnected_univ
  coordInv := id
  left_inv _ := rfl
  right_inv _ _ := rfl
  mem_paramSet _ := Set.mem_univ _

/-- Parameterized measure of `normalLocationChart n σ`. -/
theorem normalLocationChart_paramMeasure (n : ℕ) (σ : ℝ≥0) (θ : ℝ) :
    (normalLocationChart n σ).paramMeasure θ = normalSufficientMeasure n σ θ := by
  rw [StatModelChart.paramMeasure_apply]; rfl

/-- Standardized score $\hat{s}(\theta) = \frac{\sqrt{n}}{\sigma}(\bar{x} - \theta)$ for the
normal location family. -/
@[expose] noncomputable def normalStdScore (n : ℕ) (σ θ xbar : ℝ) : ℝ :=
  (√(n : ℝ) / σ) * (xbar - θ)

/-- Definitional unfolding of `normalStdScore`. -/
lemma normalStdScore_def (n : ℕ) (σ θ xbar : ℝ) :
    normalStdScore n σ θ xbar = (√(n : ℝ) / σ) * (xbar - θ) := rfl

/-- Pointwise evaluation of `normalStdScore`. -/
@[simp, grind =] theorem normalStdScore_apply (n : ℕ) (σ θ xbar : ℝ) :
    normalStdScore n σ θ xbar = (√(n : ℝ) / σ) * (xbar - θ) := rfl

/-- Constant slope of `normalStdScore` with respect to $\theta$:
$\frac{\partial}{\partial \theta} \hat{s}(\theta; \bar{x}) = -\frac{\sqrt{n}}{\sigma}$
(`m2rev1.tex:768`). -/
theorem deriv_normalStdScore (n : ℕ) (σ θ xbar : ℝ) :
    deriv (fun s ↦ normalStdScore n σ s xbar) θ = -(√(n : ℝ) / σ) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ xbar - s) (-1) θ :=
    ((hasDerivAt_const θ xbar).fun_sub (hasDerivAt_id' θ)).congr_deriv (zero_sub 1)
  exact ((h1.const_mul (√(n : ℝ) / σ)).congr_deriv (by ring)).deriv

/-- Root characterization for `normalStdScore`: for $n > 0$ and $\sigma > 0$,
$\hat{s}(\theta; \bar{x}) = 0 \iff \theta = \bar{x}$. -/
theorem normalStdScore_root_iff {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (θ xbar : ℝ) :
    normalStdScore n σ θ xbar = 0 ↔ θ = xbar := by
  have hpos : 0 < √(n : ℝ) / σ := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hσ
  rw [normalStdScore_apply, mul_eq_zero, or_iff_right hpos.ne', sub_eq_zero, eq_comm]

/-- Exact pivotal standard normal vertical distribution: for all $n > 0$, $\sigma > 0$, and every
$\theta \in \mathbb{R}$, the pushforward of `normalSufficientMeasure n σ θ` under
`normalStdScore n σ θ` is $N(0, 1)$. -/
theorem map_normalStdScore_eq_stdGaussian {n : ℕ} (hn : 0 < n)
    {σ : ℝ≥0} (hσ : 0 < σ) (θ : ℝ) :
    (normalSufficientMeasure n σ θ).map (normalStdScore n σ θ) =
      ProbabilityTheory.gaussianReal 0 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  rw [normalSufficientMeasure_apply,
    show normalStdScore n σ θ =
        fun xbar : ℝ ↦ (-(√(n : ℝ) / (σ : ℝ)) * θ) + (√(n : ℝ) / (σ : ℝ)) * xbar from
      funext fun xbar ↦ by rw [normalStdScore_apply]; ring,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  congr 1
  · ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_natCast, NNReal.coe_one, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne', hσ_pos.ne']

/-- Exact horizontal sampling distribution of the sample mean $\bar{X}$:
$(\sigma / \sqrt{n}) N(0, 1) + \theta = N(\theta, \sigma^2 / n)$. -/
theorem map_affine_stdGaussian_eq_normalSufficientMeasure {n : ℕ} (hn : 0 < n)
    (σ : ℝ≥0) (θ : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).map (fun z : ℝ ↦ θ + ((σ : ℝ) / √(n : ℝ)) * z) =
      normalSufficientMeasure n σ θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul, normalSufficientMeasure_apply]
  congr 1
  · ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mk, mul_one, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_natCast, div_pow, Real.sq_sqrt hn_pos.le]

/-- Quadratic-mean differentiability of `normalSufficientMeasure n ⟨σ, hσ.le⟩` at every
$\theta \in \mathbb{R}$, with score $u(\bar{x}) = \frac{n}{\sigma^2}(\bar{x} - \theta)$ and
Fisher information $I(\theta) = \frac{n}{\sigma^2}$. -/
theorem hasScoreAt_normalSufficientMeasure {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    ∃ u : Lp ℝ 2 (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0) θ),
      InformationTheory.HasScoreAt (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) θ u ∧
      ((u : ℝ → ℝ) =ᵐ[normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0) θ]
        fun xbar ↦ ((n : ℝ) / σ ^ 2) * (xbar - θ)) ∧
      (InformationTheory.fisherInfo (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) θ).toReal =
        (n : ℝ) / σ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let σnn : ℝ≥0 := ⟨σ, hσ.le⟩
  let v : ℝ≥0 := σnn ^ 2 / n
  have hv_coe : (v : ℝ) = σ ^ 2 / n := by
    rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]; rfl
  have hv_ne : (v : ℝ) ≠ 0 := by rw [hv_coe]; exact (div_pos (sq_pos_of_pos hσ) hn_pos).ne'
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  let X : ℝ → ℝ := fun x ↦ x
  let c : ℝ := (v : ℝ)⁻¹
  have hc_eq : c = (n : ℝ) / σ ^ 2 := by rw [show c = (v : ℝ)⁻¹ from rfl, hv_coe, inv_div]
  have hmem : ∀ t : ℝ, t ∈ interior (ProbabilityTheory.integrableExpSet X μ₀) := fun t ↦ by
    rw [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ]; exact Set.mem_univ t
  let t₀ : ℝ := c * θ
  have hscore_t := InformationTheory.hasScoreAt_tilted_mul (X := X) (μ := μ₀) (hmem t₀)
  have htilt_eq : ∀ s : ℝ, μ₀.tilted (fun x ↦ (c * s) * X x) =
      normalSufficientMeasure n σnn s := fun s ↦ by
    rw [normalSufficientMeasure_apply, show (fun x ↦ (c * s) * X x) = fun x ↦ (c * s) * x from rfl,
      TauCeti.Probability.gaussianReal_tilted_mul 0 v (c * s), zero_add, ← mul_assoc,
      show (v : ℝ) * c = 1 from mul_inv_cancel₀ hv_ne, one_mul]
  have hcomp := hscore_t.comp_hasDerivAt
    (((hasDerivAt_id' θ).const_mul c).congr_deriv (mul_one c))
  have hlp : MemLp (fun xbar : ℝ ↦ ((n : ℝ) / σ ^ 2) * (xbar - θ)) 2
      (normalSufficientMeasure n σnn θ) := by
    rw [normalSufficientMeasure_apply]
    exact ((ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const θ)).const_mul _
  let u : Lp ℝ 2 (normalSufficientMeasure n σnn θ) :=
    hlp.toLp (fun xbar ↦ ((n : ℝ) / σ ^ 2) * (xbar - θ))
  have hu_ae : (u : ℝ → ℝ) =ᵐ[normalSufficientMeasure n σnn θ]
      fun xbar ↦ ((n : ℝ) / σ ^ 2) * (xbar - θ) := MemLp.coeFn_toLp hlp
  have hcgf : deriv (ProbabilityTheory.cgf X μ₀) t₀ = θ := by
    rw [← ProbabilityTheory.integral_tilted_mul_self (hmem t₀), htilt_eq θ,
      normalSufficientMeasure_apply]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hae_congr : (((c • InformationTheory.tiltedScore X μ₀ (hmem t₀) :
      Lp ℝ 2 (μ₀.tilted (fun x ↦ (c * θ) * X x))) : ℝ → ℝ)) =ᵐ[
      μ₀.tilted (fun x ↦ (c * θ) * X x)] u := by
    have hu_ae' : (u : ℝ → ℝ) =ᵐ[μ₀.tilted (fun x ↦ (c * θ) * X x)]
        fun xbar ↦ ((n : ℝ) / σ ^ 2) * (xbar - θ) := by rw [htilt_eq θ]; exact hu_ae
    filter_upwards [Lp.coeFn_smul c (InformationTheory.tiltedScore X μ₀ (hmem t₀)),
      InformationTheory.tiltedScore_ae_eq (hmem t₀), hu_ae'] with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hcgf, hx3, hc_eq]
  have hscore_u := hcomp.congr_nhds (Eventually.of_forall htilt_eq) hae_congr
  have hfi : (InformationTheory.fisherInfo (normalSufficientMeasure n σnn) θ).toReal =
      (n : ℝ) / σ ^ 2 := by
    rw [hscore_u.toReal_fisherInfo_eq_variance, variance_congr hu_ae,
      normalSufficientMeasure_apply, variance_const_mul,
      variance_sub_const measurable_id'.aestronglyMeasurable]
    change ((n : ℝ) / σ ^ 2) ^ 2 *
      ProbabilityTheory.variance (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal θ v) =
      (n : ℝ) / σ ^ 2
    rw [ProbabilityTheory.variance_fun_id_gaussianReal, hv_coe]
    field_simp [hn_pos.ne', hσ.ne']
  exact ⟨u, hscore_u, hu_ae, hfi⟩

/-- Exact real-valued Fisher information
`(fisherInfo (normalSufficientMeasure n ⟨σ, hσ.le⟩) θ).toReal = n / σ ^ 2` for $n > 0$ and
$\sigma > 0$. -/
theorem toReal_fisherInfo_normalSufficientMeasure {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    (InformationTheory.fisherInfo (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) θ).toReal =
      (n : ℝ) / σ ^ 2 :=
  (hasScoreAt_normalSufficientMeasure hn hσ θ).choose_spec.2.2

/-- Membership of `normalStdScore n σ` in the generalized estimator space $\mathcal{G}$ for
`normalSufficientMeasure n ⟨σ, hσ.le⟩`. -/
theorem normalStdScore_isGenEstimator {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) :
    IsGenEstimator (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) Set.univ
      (fun θ xbar ↦ ((n : ℝ) / σ ^ 2) * (xbar - θ)) (normalStdScore n σ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let σnn : ℝ≥0 := ⟨σ, hσ.le⟩
  let v : ℝ≥0 := σnn ^ 2 / n
  have hv_coe : (v : ℝ) = σ ^ 2 / n := by
    rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]; rfl
  rw [isGenEstimator_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ _
    have hcont : Continuous (normalStdScore n σ θ) := by
      rw [show normalStdScore n σ θ = fun xbar ↦ (√(n : ℝ) / σ) * (xbar - θ) from
        funext (normalStdScore_apply n σ θ)]
      fun_prop
    exact hcont.measurable
  · intro θ _
    change ∫ y, normalStdScore n σ θ y ∂(normalSufficientMeasure n σnn θ) = 0
    rw [show normalStdScore n σ θ = fun xbar ↦ (√(n : ℝ) / σ) * (xbar - θ) from
        funext (normalStdScore_apply n σ θ),
      normalSufficientMeasure_apply, integral_const_mul]
    have hint_id : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal θ v) :=
      (ProbabilityTheory.memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
    rw [integral_sub hint_id (integrable_const θ), ProbabilityTheory.integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  · intro θ _
    change MemLp (normalStdScore n σ θ) 2 (normalSufficientMeasure n σnn θ)
    rw [normalSufficientMeasure_apply]
    exact (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const θ) |>.const_mul _
  · intro xbar
    rw [show (fun θ ↦ normalStdScore n σ θ xbar) =
        fun θ ↦ (√(n : ℝ) / σ) * (xbar - θ) from funext fun θ ↦ normalStdScore_apply n σ θ xbar]
    exact (((differentiable_const xbar).sub differentiable_id).const_mul _).differentiableOn
  · intro θ _
    change -∫ y, deriv (fun s ↦ normalStdScore n σ s y) θ ∂(normalSufficientMeasure n σnn θ) =
      ∫ y, normalStdScore n σ θ y * (((n : ℝ) / σ ^ 2) * (y - θ))
        ∂(normalSufficientMeasure n σnn θ)
    simp_rw [deriv_normalStdScore n σ θ, integral_const, probReal_univ, one_smul, neg_neg]
    have hmul : (fun xbar : ℝ ↦ normalStdScore n σ θ xbar * (((n : ℝ) / σ ^ 2) * (xbar - θ))) =
        fun xbar : ℝ ↦ ((√(n : ℝ) / σ) * ((n : ℝ) / σ ^ 2)) * (xbar - θ) ^ 2 := by
      ext xbar; rw [normalStdScore_apply]; ring
    have hvar : ∫ xbar : ℝ, (xbar - θ) ^ 2 ∂(normalSufficientMeasure n σnn θ) = σ ^ 2 / n := by
      have hveq : ProbabilityTheory.variance (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal θ v) =
          ∫ x : ℝ, (x - ∫ z, z ∂(ProbabilityTheory.gaussianReal θ v)) ^ 2
            ∂(ProbabilityTheory.gaussianReal θ v) :=
        variance_eq_integral measurable_id'.aemeasurable
      rw [ProbabilityTheory.variance_fun_id_gaussianReal,
        ProbabilityTheory.integral_id_gaussianReal, hv_coe] at hveq
      exact hveq.symm
    rw [hmul, integral_const_mul, hvar]
    field_simp [hn_pos.ne', hσ.ne']
  · intro θ _
    rw [show (fun xbar : ℝ ↦ normalStdScore n σ θ xbar * (((n : ℝ) / σ ^ 2) * (xbar - θ))) =
        fun xbar : ℝ ↦ ((√(n : ℝ) / σ) * ((n : ℝ) / σ ^ 2)) * (xbar - θ) ^ 2 from
      funext fun xbar ↦ by rw [normalStdScore_apply]; ring]
    exact integral_nonneg fun xbar ↦ by positivity

/-- Pointwise identification of `stdGenEstimator` on the normal score
$u(\theta, \bar{x}) = \frac{n}{\sigma^2}(\bar{x} - \theta)$ with `normalStdScore n σ θ xbar`. -/
theorem stdGenEstimator_normalScore_eq {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    (θ xbar : ℝ) :
    stdGenEstimator (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0))
      (fun θ x ↦ ((n : ℝ) / σ ^ 2) * (x - θ)) θ xbar =
    normalStdScore n σ θ xbar := by
  let σnn : ℝ≥0 := ⟨σ, hσ.le⟩
  have hvar : ProbabilityTheory.variance (fun x : ℝ ↦ ((n : ℝ) / σ ^ 2) * (x - θ))
      (normalSufficientMeasure n σnn θ) = (n : ℝ) / σ ^ 2 := by
    rw [normalSufficientMeasure_apply, variance_const_mul,
      variance_sub_const measurable_id'.aestronglyMeasurable,
      ProbabilityTheory.variance_fun_id_gaussianReal,
      NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
    change ((n : ℝ) / σ ^ 2) ^ 2 * (σ ^ 2 / (n : ℝ)) = (n : ℝ) / σ ^ 2
    field_simp [(Nat.cast_pos.mpr hn).ne', hσ.ne']
  change stdGenEstimator (normalSufficientMeasure n σnn)
      (fun θ x ↦ ((n : ℝ) / σ ^ 2) * (x - θ)) θ xbar = normalStdScore n σ θ xbar
  rw [stdGenEstimator_apply, hvar, normalStdScore_apply,
    Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_sq hσ.le]
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hcalc : (√(n : ℝ) ^ 2 / σ ^ 2 * (xbar - θ)) / (√(n : ℝ) / σ) =
      (√(n : ℝ) / σ) * (xbar - θ) := by
    field_simp [hσ.ne', hsqrt_ne]
  rw [Real.sq_sqrt (Nat.cast_pos.mpr hn).le] at hcalc
  exact hcalc

/-- Exact squared slope $\Lambda(\hat{s})(\theta) = n / \sigma^2$ for `normalStdScore n σ` on
`normalSufficientMeasure n ⟨σ, hσ.le⟩`. -/
theorem genEstimatorLambda_normalStdScore {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    InformationTheory.genEstimatorLambda
      (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) (normalStdScore n σ) θ =
      (n : ℝ) / σ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let σnn : ℝ≥0 := ⟨σ, hσ.le⟩
  have hσ_nn : 0 < σnn := hσ
  change InformationTheory.genEstimatorLambda (normalSufficientMeasure n σnn)
    (normalStdScore n σ) θ = (n : ℝ) / σ ^ 2
  have hvar : ProbabilityTheory.variance (normalStdScore n σ θ)
      (normalSufficientMeasure n σnn θ) = 1 := by
    have hm : Measurable (normalStdScore n σ θ) := by
      rw [show normalStdScore n σ θ = fun xbar ↦ (√(n : ℝ) / σ) * (xbar - θ) from
        funext (normalStdScore_apply n σ θ)]
      fun_prop
    rw [← variance_id_map hm.aemeasurable,
      show (normalSufficientMeasure n σnn θ).map (normalStdScore n σ θ) =
        ProbabilityTheory.gaussianReal 0 1 from map_normalStdScore_eq_stdGaussian hn hσ_nn θ,
      ProbabilityTheory.variance_id_gaussianReal]
    simp
  rw [InformationTheory.genEstimatorLambda_def, hvar, div_one]
  simp_rw [deriv_normalStdScore n σ θ, integral_const, probReal_univ, one_smul]
  rw [neg_sq, div_pow, Real.sq_sqrt hn_pos.le]

/-- Unit generalized $\Lambda$-efficiency of `normalStdScore n σ` for all $n > 0$, $\sigma > 0$,
and $\theta \in \mathbb{R}$. -/
theorem genEstimatorLambdaEff_normalStdScore {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    InformationTheory.genEstimatorLambdaEff
      (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) (normalStdScore n σ) θ = 1 := by
  have hfi : (n : ℝ) / σ ^ 2 ≠ 0 := (div_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hσ)).ne'
  rw [InformationTheory.genEstimatorLambdaEff_def, genEstimatorLambda_normalStdScore hn hσ θ,
    toReal_fisherInfo_normalSufficientMeasure hn hσ θ, div_self hfi]

/-- Exact squared slope $\Lambda(\bar{X})(\theta) = n / \sigma^2$ for the sample mean `id` on
`normalSufficientMeasure n ⟨σ, hσ.le⟩`. -/
theorem pointEstimatorLambda_normalMean {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda
      (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) id θ = (n : ℝ) / σ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  let σnn : ℝ≥0 := ⟨σ, hσ.le⟩
  change InformationTheory.pointEstimatorLambda (normalSufficientMeasure n σnn) id θ =
    (n : ℝ) / σ ^ 2
  have hunb : ∀ᶠ s in 𝓝 θ,
      ∫ xbar : ℝ, id xbar ∂(normalSufficientMeasure n σnn s) = s :=
    Eventually.of_forall fun s ↦ ProbabilityTheory.integral_id_gaussianReal
  rw [InformationTheory.pointEstimatorLambda_of_unbiased hunb, normalSufficientMeasure_apply,
    ProbabilityTheory.variance_id_gaussianReal]
  change ((σnn ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ)⁻¹ = (n : ℝ) / σ ^ 2
  rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  change (σ ^ 2 / (n : ℝ))⁻¹ = (n : ℝ) / σ ^ 2
  field_simp [hn_ne, hσ.ne']

/-- Unit $\Lambda$-efficiency of the sample mean `id` for all $n > 0$, $\sigma > 0$, and
$\theta \in \mathbb{R}$. -/
theorem pointEstimatorLambdaEff_normalMean {n : ℕ} (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    InformationTheory.pointEstimatorLambdaEff
      (normalSufficientMeasure n (⟨σ, hσ.le⟩ : ℝ≥0)) id θ = 1 := by
  have hfi : (n : ℝ) / σ ^ 2 ≠ 0 := (div_pos (Nat.cast_pos.mpr hn) (sq_pos_of_pos hσ)).ne'
  rw [InformationTheory.pointEstimatorLambdaEff_def, pointEstimatorLambda_normalMean hn hσ θ,
    toReal_fisherInfo_normalSufficientMeasure hn hσ θ, div_self hfi]

end NormalLocationFamily

end Papers.arxiv_2208_03630
