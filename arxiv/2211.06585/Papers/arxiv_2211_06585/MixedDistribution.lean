module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Basic
public import PaperLib.Statistics.Survival.Defs
public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Density

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# The New Mixed Distribution and Its Statistical Properties

Formalizes Section 3 of Therar Kadri and Amina Halat, *"The New Mixed Hypoexponential-G Family"*
(`arXiv:2211.06585v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **New Mixed Distribution** (Section 3, Definition 7, `\label{mix}`): a linear combination
   $f_Y(t) = \sum_{i \in I} A_i f_{X_i}(t)$ with real weights $A_i \in \mathbb{R}$ (allowing
   negative weights) summing to $\sum_{i \in I} A_i = 1$ such that $f_Y(t) \ge 0$, both in the
   continuous density setting (`signedMixedDensity`, `signedMixedMeasure`) and in the discrete
   probability mass setting (`discreteSignedMixedPMF`).
2. **Distributional identities** (Section 3.1):
   - Cumulative distribution function (`\label{cdf}`): $F_Y(t) = \sum_{i \in I} A_i F_{X_i}(t)$
     (continuous and discrete).
   - Reliability / survival function (`\label{reliability}`):
     $R_Y(t) = \sum_{i \in I} A_i R_{X_i}(t)$ (continuous and discrete).
   - Hazard rate function (`\label{hazard}`):
     $h_Y(t) = (\sum_{i \in I} A_i f_{X_i}(t)) / (\sum_{i \in I} A_i R_{X_i}(t))$.
   - Moment generating function (`\label{mgf}`):
     $\Phi_Y(t) = \sum_{i \in I} A_i \Phi_{X_i}(t)$ (continuous and discrete).
   - $k$-th raw moment (`\label{nmoment}`):
     $E[Y^k] = \sum_{i \in I} A_i E[X_i^k]$ (continuous and discrete).
   - Weight normalization (Lemma 1): $\sum_{i \in I} A_i = 1$ from $\lim_{t \to \infty} F_Y(t) = 1$
     and from `IsProbabilityMeasure (signedMixedMeasure s A f)`.
3. **Parameter estimation** (Section 3.2):
   - Maximum likelihood estimation (`\label{ml}`): log-likelihood expansion, score derivative,
     local-extremum/maximizer score equations, and coordinate-wise vector-parameter score equation.
   - Method of moments (`\label{moments}`): theoretical moment expansion and sample-moment
     estimating equations.

## Main declarations

* `Papers.«arxiv-2211.06585».signedMixedDensity`, `Papers.«arxiv-2211.06585».signedMixedMeasure`,
  `Papers.«arxiv-2211.06585».IsSignedMixedDensity`,
  `Papers.«arxiv-2211.06585».isProbabilityMeasure_signedMixedMeasure`,
  `Papers.«arxiv-2211.06585».discreteSignedMixedPMF`,
  `Papers.«arxiv-2211.06585».IsDiscreteSignedMixed`,
  `Papers.«arxiv-2211.06585».sum_discreteSignedMixedPMF_eq_one`,
  `Papers.«arxiv-2211.06585».tsum_discreteSignedMixedPMF_eq_one`.
* `cdf_signedMixedMeasure`, `discrete_cdf_signedMixed`, `discrete_tsum_cdf_signedMixed`,
  `survivalFun_signedMixedMeasure`, `discrete_survivalFun_signedMixed`,
  `discrete_tsum_survivalFun_signedMixed`, `hazard_signedMixedMeasure`,
  `hazardRate_signedMixedMeasure`, `mgf_signedMixedMeasure`,
  `discrete_mgf_signedMixed`, `discrete_tsum_mgf_signedMixed`, `moment_signedMixedMeasure`,
  `discrete_moment_signedMixed`, `discrete_tsum_moment_signedMixed`, `sum_weights_eq_one_of_cdf`,
  `sum_weights_eq_one_of_integral`,
  `sum_weights_eq_one_of_isProbabilityMeasure_signedMixedMeasure`.
* `mixedLikelihood`, `mixedLogLikelihood`, `mixedScore`, `mixedLogLikelihood_eq_sum_log`,
  `hasDerivAt_mixedLogLikelihood`, `mixedScore_eq_zero_of_isLocalExtr`,
  `mixedScore_eq_zero_of_isLocalMax_likelihood`,
  `mixedScore_coord_eq_zero_of_isLocalMax_likelihood`, `mixedPopMoment`, `sampleMoment`,
  `methodOfMoments_iff`, `exists_nondegenerate_signedMixed_and_mle`.

## Source correspondence

* `Amina.tex`, Section 3 (`\label{mix}`, `\label{cdf}`,
  `\label{reliability}`, `\label{hazard}`, `\label{mgf}`, `\label{nmoment}`, Lemma on lines
  557–584, `\label{ml}`, `\label{moments}`).

## Formalization Notes

* Corollary `\label{hazard}` (`Amina.tex:465`, `arXiv:2211.06585v1`) prints $F_{X_i}(t)$ in the
  numerator instead of $f_{X_i}(t)$, whereas line 475 of its proof and line 856 use $f_{X_i}(t)$.
  Theorems `hazard_signedMixedMeasure` and `hazardRate_signedMixedMeasure` formalize the ratio
  with $f_{X_i}(t)$; see `Papers/arxiv-2211.06585/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2211_06585

/-! ### Private Finset Sum Helpers -/

section Helpers

private lemma integrable_finset_sum_meas {κ : Type*} (s : Finset κ) (μ : Measure ℝ)
    (g : κ → ℝ → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun t ↦ ∑ i ∈ s, g i t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (mem_insert_self a s)).add (ih fun i hi ↦ hg i (mem_insert_of_mem hi))

private lemma integral_finset_sum_meas {κ : Type*} (s : Finset κ) (μ : Measure ℝ)
    (g : κ → ℝ → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ t, ∑ i ∈ s, g i t ∂μ = ∑ i ∈ s, ∫ t, g i t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hg a (mem_insert_self a s))
      (integrable_finset_sum_meas s μ g fun i hi ↦ hg i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (mem_insert_of_mem hi)]

private lemma tendsto_finset_sum_real {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ) (L : κ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

end Helpers

/-! ### Section 3: Definition of the New Mixed Distribution -/

section Definitions

variable {ι : Type*}

/-- The linear combination density $f_Y(t) = \sum_{i \in s} A_i f_{X_i}(t)$ of a New Mixed
Distribution with real weights $A_i \in \mathbb{R}$ (`\label{mix}`). -/
def signedMixedDensity (s : Finset ι) (A : ι → ℝ) (f : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, A i * f i t

/-- Definitional unfolding of `signedMixedDensity`. -/
theorem signedMixedDensity_def (s : Finset ι) (A : ι → ℝ) (f : ι → ℝ → ℝ) (t : ℝ) :
    signedMixedDensity s A f t = ∑ i ∈ s, A i * f i t := rfl

/-- The Lebesgue-density measure associated with `signedMixedDensity s A f`. -/
def signedMixedMeasure (s : Finset ι) (A : ι → ℝ) (f : ι → ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (signedMixedDensity s A f t))

/-- Definitional unfolding of `signedMixedMeasure`. -/
theorem signedMixedMeasure_def (s : Finset ι) (A : ι → ℝ) (f : ι → ℝ → ℝ) :
    signedMixedMeasure s A f =
      volume.withDensity (fun t ↦ ENNReal.ofReal (signedMixedDensity s A f t)) := rfl

/-- Predicate asserting that `fY` is a valid continuous New Mixed Distribution density formed
from component densities `f` with real weights `A` summing to `1` (`\label{mix}`). -/
def IsSignedMixedDensity (s : Finset ι) (A : ι → ℝ) (f : ι → ℝ → ℝ) (fY : ℝ → ℝ) : Prop :=
  (∑ i ∈ s, A i = 1) ∧ (∀ t, fY t = signedMixedDensity s A f t) ∧ (∀ t, 0 ≤ fY t)

/-- Measurability of `signedMixedDensity` when each component density is measurable. -/
@[fun_prop]
theorem measurable_signedMixedDensity (s : Finset ι) (A : ι → ℝ) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (signedMixedDensity s A f) := by
  unfold signedMixedDensity
  exact Finset.measurable_sum s fun i hi ↦ measurable_const.mul (hf i hi)

/-- Integrability of `signedMixedDensity` when each component density is integrable. -/
theorem integrable_signedMixedDensity (s : Finset ι) (A : ι → ℝ) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (signedMixedDensity s A f) :=
  integrable_finset_sum_meas s volume _ fun i hi ↦ (hf i hi).const_mul (A i)

/-- Total integral of `signedMixedDensity` equals `1` when component densities integrate to `1`
and weights sum to `1`. -/
theorem integral_signedMixedDensity_eq_one (s : Finset ι) {A : ι → ℝ} {f : ι → ℝ → ℝ}
    (hA : ∑ i ∈ s, A i = 1) (hf_int : ∀ i ∈ s, Integrable (f i))
    (hf_one : ∀ i ∈ s, ∫ t, f i t = 1) :
    ∫ t, signedMixedDensity s A f t = 1 := by
  unfold signedMixedDensity
  rw [integral_finset_sum_meas s volume _ fun i hi ↦ (hf_int i hi).const_mul (A i)]
  simp_rw [integral_const_mul]
  rwa [sum_congr rfl fun i hi ↦ by rw [hf_one i hi, mul_one]]

/-- Whenever `signedMixedDensity s A f` is everywhere nonnegative and its component densities
are integrable and integrate to `1` with `∑ i ∈ s, A i = 1`, `signedMixedMeasure s A f` is a
probability measure. -/
theorem isProbabilityMeasure_signedMixedMeasure (s : Finset ι) {A : ι → ℝ} {f : ι → ℝ → ℝ}
    (hA : ∑ i ∈ s, A i = 1) (hf_int : ∀ i ∈ s, Integrable (f i))
    (hf_one : ∀ i ∈ s, ∫ t, f i t = 1)
    (hnonneg : ∀ t, 0 ≤ signedMixedDensity s A f t) :
    IsProbabilityMeasure (signedMixedMeasure s A f) where
  measure_univ := by
    rw [signedMixedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_signedMixedDensity s A hf_int)
        (ae_of_all _ hnonneg),
      integral_signedMixedDensity_eq_one s hA hf_int hf_one, ENNReal.ofReal_one]

/-- Discrete linear combination probability mass function
$p_Y(x) = \sum_{i \in s} A_i p_{X_i}(x)$. -/
def discreteSignedMixedPMF {α : Type*} (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (x : α) : ℝ :=
  ∑ i ∈ s, A i * p i x

/-- Definitional unfolding of `discreteSignedMixedPMF`. -/
theorem discreteSignedMixedPMF_def {α : Type*} (s : Finset ι) (A : ι → ℝ)
    (p : ι → α → ℝ) (x : α) :
    discreteSignedMixedPMF s A p x = ∑ i ∈ s, A i * p i x := rfl

/-- Predicate asserting that `pY` is a valid discrete New Mixed Distribution PMF on a
sample space `α`. -/
def IsDiscreteSignedMixed {α : Type*} (s : Finset ι) (A : ι → ℝ)
    (p : ι → α → ℝ) (pY : α → ℝ) : Prop :=
  (∑ i ∈ s, A i = 1) ∧ (∀ x, pY x = discreteSignedMixedPMF s A p x) ∧ (∀ x, 0 ≤ pY x)

/-- Total mass of `discreteSignedMixedPMF` is `1` when component PMFs sum to `1` and weights
sum to `1`. -/
theorem sum_discreteSignedMixedPMF_eq_one {α : Type*} [Fintype α] (s : Finset ι)
    {A : ι → ℝ} {p : ι → α → ℝ} (hA : ∑ i ∈ s, A i = 1)
    (hp_one : ∀ i ∈ s, ∑ x : α, p i x = 1) :
    ∑ x : α, discreteSignedMixedPMF s A p x = 1 := by
  unfold discreteSignedMixedPMF
  rw [Finset.sum_comm]
  rwa [sum_congr rfl fun i hi ↦ by rw [← Finset.mul_sum, hp_one i hi, mul_one]]

/-- Total mass of `discreteSignedMixedPMF` over a (possibly countably infinite) sample space `α`
is `1` when component PMFs are summable and sum to `1`, and weights sum to `1`. -/
theorem tsum_discreteSignedMixedPMF_eq_one {α : Type*} (s : Finset ι) {A : ι → ℝ}
    {p : ι → α → ℝ} (hA : ∑ i ∈ s, A i = 1) (hp_sum : ∀ i ∈ s, Summable (p i))
    (hp_one : ∀ i ∈ s, ∑' x : α, p i x = 1) :
    ∑' x : α, discreteSignedMixedPMF s A p x = 1 := by
  unfold discreteSignedMixedPMF
  rw [Summable.tsum_finsetSum fun i hi ↦ (hp_sum i hi).mul_left (A i)]
  rwa [sum_congr rfl fun i hi ↦ by rw [(hp_sum i hi).tsum_mul_left, hp_one i hi, mul_one]]

end Definitions

/-! ### Section 3.1: Properties of the New Mixed Distribution -/

section Properties

variable {ι : Type*}

/-- Helper: a component density `f i` with `0 ≤ f i t`, integrable, and `∫ f i = 1` induces a
probability measure `μ i = volume.withDensity (ENNReal.ofReal ∘ f i)`. -/
private lemma isProbabilityMeasure_component {g : ℝ → ℝ}
    (hg_int : Integrable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_one : ∫ t, g t = 1) :
    IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (g t)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
      hg_one, ENNReal.ofReal_one]

/-- **Theorem 2 (`\label{cdf}`, continuous)**: The cumulative distribution function of a New
Mixed Distribution is the linear combination $F_Y(t) = \sum_{i \in I} A_i F_{X_i}(t)$. -/
theorem cdf_signedMixedMeasure (s : Finset ι) {A : ι → ℝ} {f : ι → ℝ → ℝ}
    (hA : ∑ i ∈ s, A i = 1) (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ t, 0 ≤ f i t)
    (hf_one : ∀ i ∈ s, ∫ t, f i t = 1)
    (hnonneg : ∀ t, 0 ≤ signedMixedDensity s A f t) (t : ℝ) :
    cdf (signedMixedMeasure s A f) t =
      ∑ i ∈ s, A i * cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) t := by
  have hpY := isProbabilityMeasure_signedMixedMeasure s hA hf_int hf_one hnonneg
  rw [cdf_eq_real, measureReal_def, signedMixedMeasure, withDensity_apply _ measurableSet_Iic,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg)
      (measurable_signedMixedDensity s A hf_meas).aestronglyMeasurable]
  unfold signedMixedDensity
  rw [integral_finset_sum_meas s (volume.restrict (Iic t)) _ fun i hi ↦
    (hf_int i hi).integrableOn.const_mul (A i)]
  refine sum_congr rfl fun i hi ↦ ?_
  have hpi := isProbabilityMeasure_component (hf_int i hi) (hf_nonneg i hi) (hf_one i hi)
  rw [integral_const_mul, @cdf_eq_real _ hpi t, measureReal_def,
    withDensity_apply _ measurableSet_Iic,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hf_nonneg i hi))
      (hf_meas i hi).aestronglyMeasurable]

/-- **Theorem 2 (`\label{cdf}`, discrete)**: For a discrete mixed PMF on a finite sample space,
$F_Y(t) = \sum_{x \le t} p_Y(x) = \sum_{i \in I} A_i \sum_{x \le t} p_{X_i}(x)$. -/
theorem discrete_cdf_signedMixed {α : Type*} [LinearOrder α] (J : Finset α)
    (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (t : α) :
    ∑ x ∈ J with x ≤ t, discreteSignedMixedPMF s A p x =
      ∑ i ∈ s, A i * ∑ x ∈ J with x ≤ t, p i x := by
  unfold discreteSignedMixedPMF
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Theorem 2 (`\label{cdf}`, countable discrete)**: For a discrete mixed PMF on a (possibly
countably infinite) sample space,
$F_Y(t) = \sum_{x \le t} p_Y(x) = \sum_{i \in I} A_i \sum_{x \le t} p_{X_i}(x)$. -/
theorem discrete_tsum_cdf_signedMixed {α : Type*} [Preorder α] (s : Finset ι) (A : ι → ℝ)
    (p : ι → α → ℝ) (t : α) (hp_sum : ∀ i ∈ s, Summable (p i)) :
    ∑' x : {x : α // x ≤ t}, discreteSignedMixedPMF s A p x.1 =
      ∑ i ∈ s, A i * ∑' x : {x : α // x ≤ t}, p i x.1 := by
  unfold discreteSignedMixedPMF
  have hsub : ∀ i ∈ s, Summable fun x : {x : α // x ≤ t} ↦ p i x.1 :=
    fun i hi ↦ (hp_sum i hi).subtype (· ≤ t)
  rw [Summable.tsum_finsetSum fun i hi ↦ (hsub i hi).mul_left (A i)]
  exact sum_congr rfl fun i hi ↦ (hsub i hi).tsum_mul_left (A i)

/-- **Theorem 3 (`\label{reliability}`, continuous)**: The reliability function of a New Mixed
Distribution is $R_Y(t) = 1 - F_Y(t) = \sum_{i \in I} A_i R_{X_i}(t)$. -/
theorem survivalFun_signedMixedMeasure (s : Finset ι) {A : ι → ℝ} {f : ι → ℝ → ℝ}
    (hA : ∑ i ∈ s, A i = 1) (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ t, 0 ≤ f i t)
    (hf_one : ∀ i ∈ s, ∫ t, f i t = 1)
    (hnonneg : ∀ t, 0 ≤ signedMixedDensity s A f t) (t : ℝ) :
    survivalFun (signedMixedMeasure s A f) t =
      ∑ i ∈ s, A i * survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) t := by
  simp_rw [survivalFun_def,
    cdf_signedMixedMeasure s hA hf_meas hf_int hf_nonneg hf_one hnonneg t,
    mul_sub, mul_one, Finset.sum_sub_distrib, hA]

/-- **Theorem 3 (`\label{reliability}`, discrete)**: For a discrete mixed PMF,
$R_Y(t) = \sum_{x > t} p_Y(x) = \sum_{i \in I} A_i \sum_{x > t} p_{X_i}(x)$. -/
theorem discrete_survivalFun_signedMixed {α : Type*} [LinearOrder α] (J : Finset α)
    (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (t : α) :
    ∑ x ∈ J with t < x, discreteSignedMixedPMF s A p x =
      ∑ i ∈ s, A i * ∑ x ∈ J with t < x, p i x := by
  unfold discreteSignedMixedPMF
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Theorem 3 (`\label{reliability}`, countable discrete)**: For a discrete mixed PMF on a
(possibly countably infinite) sample space,
$R_Y(t) = \sum_{x > t} p_Y(x) = \sum_{i \in I} A_i \sum_{x > t} p_{X_i}(x)$. -/
theorem discrete_tsum_survivalFun_signedMixed {α : Type*} [Preorder α] (s : Finset ι) (A : ι → ℝ)
    (p : ι → α → ℝ) (t : α) (hp_sum : ∀ i ∈ s, Summable (p i)) :
    ∑' x : {x : α // t < x}, discreteSignedMixedPMF s A p x.1 =
      ∑ i ∈ s, A i * ∑' x : {x : α // t < x}, p i x.1 := by
  unfold discreteSignedMixedPMF
  have hsub : ∀ i ∈ s, Summable fun x : {x : α // t < x} ↦ p i x.1 :=
    fun i hi ↦ (hp_sum i hi).subtype (t < ·)
  rw [Summable.tsum_finsetSum fun i hi ↦ (hsub i hi).mul_left (A i)]
  exact sum_congr rfl fun i hi ↦ (hsub i hi).tsum_mul_left (A i)

/-- **Corollary 1 (`\label{hazard}`)**: The hazard rate function $h_Y(t) = f_Y(t) / R_Y(t)$ of
a New Mixed Distribution equals
$(\sum_{i \in I} A_i f_{X_i}(t)) / (\sum_{i \in I} A_i R_{X_i}(t))$. -/
theorem hazard_signedMixedMeasure (s : Finset ι) {A : ι → ℝ} {f : ι → ℝ → ℝ}
    (hA : ∑ i ∈ s, A i = 1) (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ t, 0 ≤ f i t)
    (hf_one : ∀ i ∈ s, ∫ t, f i t = 1)
    (hnonneg : ∀ t, 0 ≤ signedMixedDensity s A f t) (t : ℝ) :
    signedMixedDensity s A f t / survivalFun (signedMixedMeasure s A f) t =
      (∑ i ∈ s, A i * f i t) /
        (∑ i ∈ s, A i * survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) t) := by
  rw [signedMixedDensity_def,
    survivalFun_signedMixedMeasure s hA hf_meas hf_int hf_nonneg hf_one hnonneg t]

/-- **Corollary 1 (`\label{hazard}`, canonical `ProbabilityTheory.hazardRate`)**: Under
continuity of the mixed density at `t` and positive survival
`survivalFun (signedMixedMeasure s A f) t`, the canonical `PaperLib` hazard rate equals
$(\sum_{i \in I} A_i f_{X_i}(t)) / (\sum_{i \in I} A_i R_{X_i}(t))$. -/
theorem hazardRate_signedMixedMeasure (s : Finset ι) {A : ι → ℝ} {f : ι → ℝ → ℝ}
    (hA : ∑ i ∈ s, A i = 1) (hf_meas : ∀ i ∈ s, Measurable (f i))
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hf_one : ∀ i ∈ s, ∫ x, f i x = 1)
    (hnonneg : ∀ x, 0 ≤ signedMixedDensity s A f x) {t : ℝ}
    (hcont : ContinuousAt (signedMixedDensity s A f) t)
    (hsurv : 0 < survivalFun (signedMixedMeasure s A f) t) :
    ProbabilityTheory.hazardRate (signedMixedMeasure s A f) t =
      (∑ i ∈ s, A i * f i t) /
        (∑ i ∈ s, A i * survivalFun (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) t) := by
  have hpY := isProbabilityMeasure_signedMixedMeasure s hA hf_int hf_one hnonneg
  have hg_int : Integrable (signedMixedDensity s A f) :=
    integrable_signedMixedDensity s A hf_int
  have hcdf_eq : ∀ u : ℝ, cdf (signedMixedMeasure s A f) u =
      (∫ x in (0 : ℝ)..u, signedMixedDensity s A f x) +
        ∫ x in Iic (0 : ℝ), signedMixedDensity s A f x := fun u ↦ by
    have hIic : ∀ v : ℝ, cdf (signedMixedMeasure s A f) v =
        ∫ x in Iic v, signedMixedDensity s A f x := fun v ↦ by
      rw [cdf_eq_real, measureReal_def, signedMixedMeasure, withDensity_apply _ measurableSet_Iic,
        ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg)
          (measurable_signedMixedDensity s A hf_meas).aestronglyMeasurable]
    rw [hIic u, ← intervalIntegral.integral_Iic_sub_Iic hg_int.integrableOn
      hg_int.integrableOn]
    ring
  have hderiv_int : HasDerivAt
      (fun u ↦ (∫ x in (0 : ℝ)..u, signedMixedDensity s A f x) +
        ∫ x in Iic (0 : ℝ), signedMixedDensity s A f x)
      (signedMixedDensity s A f t) t :=
    (intervalIntegral.integral_hasDerivAt_right hg_int.intervalIntegrable
      (measurable_signedMixedDensity s A hf_meas).stronglyMeasurable.stronglyMeasurableAtFilter
      hcont).add_const _
  have hderiv_cdf : HasDerivAt (cdf (signedMixedMeasure s A f)) (signedMixedDensity s A f t) t :=
    hderiv_int.congr_of_eventuallyEq (Filter.Eventually.of_forall hcdf_eq)
  rw [ProbabilityTheory.hazardRate_eq_div_of_hasDerivAt hderiv_cdf hsurv,
    hazard_signedMixedMeasure s hA hf_meas hf_int hf_nonneg hf_one hnonneg t]

/-- **Theorem 4 (`\label{mgf}`, continuous)**: Under exponential integrability of each component,
the moment generating function of a New Mixed Distribution is
$\Phi_Y(t) = \sum_{i \in I} A_i \Phi_{X_i}(t)$. -/
theorem mgf_signedMixedMeasure (s : Finset ι) (A : ι → ℝ) {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hnonneg : ∀ x, 0 ≤ signedMixedDensity s A f x) (t : ℝ)
    (hint : ∀ i ∈ s, Integrable (fun x ↦ Real.exp (t * x) * f i x)) :
    mgf id (signedMixedMeasure s A f) t =
      ∑ i ∈ s, A i * mgf id (volume.withDensity fun x ↦ ENNReal.ofReal (f i x)) t := by
  rw [mgf, signedMixedMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_signedMixedDensity s A hf_meas).aemeasurable (ae_of_all _ hnonneg)]
  simp_rw [id_eq, smul_eq_mul]
  have hrewrite : ∫ x, signedMixedDensity s A f x * Real.exp (t * x) =
      ∫ x, ∑ i ∈ s, A i * (Real.exp (t * x) * f i x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; unfold signedMixedDensity; rw [Finset.sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring)
  rw [hrewrite, integral_finset_sum_meas s volume _ fun i hi ↦ (hint i hi).const_mul (A i)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [integral_const_mul, mgf,
    TauCeti.Probability.integral_withDensity_ofReal (hf_meas i hi).aemeasurable
      (ae_of_all _ (hf_nonneg i hi))]
  simp only [id_eq, smul_eq_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- **Theorem 4 (`\label{mgf}`, discrete)**: For a discrete mixed PMF on a state space `α` with
real values `x : α → ℝ`, $\Phi_Y(t) = \sum_{j \in J} e^{t x_j} p_Y(j) =
\sum_{i \in I} A_i \Phi_{X_i}(t)$. -/
theorem discrete_mgf_signedMixed {α : Type*} (J : Finset α) (x : α → ℝ)
    (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (t : ℝ) :
    ∑ j ∈ J, Real.exp (t * x j) * discreteSignedMixedPMF s A p j =
      ∑ i ∈ s, A i * ∑ j ∈ J, Real.exp (t * x j) * p i j := by
  unfold discreteSignedMixedPMF
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Theorem 4 (`\label{mgf}`, countable discrete)**: For a discrete mixed PMF on a (possibly
countably infinite) state space `α` with real values `x : α → ℝ`,
$\Phi_Y(t) = \sum_{j} e^{t x_j} p_Y(j) = \sum_{i \in I} A_i \Phi_{X_i}(t)$. -/
theorem discrete_tsum_mgf_signedMixed {α : Type*} (x : α → ℝ) (s : Finset ι) (A : ι → ℝ)
    (p : ι → α → ℝ) (t : ℝ)
    (hint : ∀ i ∈ s, Summable fun j : α ↦ Real.exp (t * x j) * p i j) :
    ∑' j : α, Real.exp (t * x j) * discreteSignedMixedPMF s A p j =
      ∑ i ∈ s, A i * ∑' j : α, Real.exp (t * x j) * p i j := by
  unfold discreteSignedMixedPMF
  simp_rw [Finset.mul_sum]
  have hrew : (fun j : α ↦ ∑ i ∈ s, Real.exp (t * x j) * (A i * p i j)) =
      fun j : α ↦ ∑ i ∈ s, A i * (Real.exp (t * x j) * p i j) := by
    ext j
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hrew, Summable.tsum_finsetSum fun i hi ↦ (hint i hi).mul_left (A i)]
  exact sum_congr rfl fun i hi ↦ (hint i hi).tsum_mul_left (A i)

/-- **Theorem 5 (`\label{nmoment}`, continuous)**: Under integrability of $x^k$ against each
component density, the $k$-th raw moment of a New Mixed Distribution is
$E[Y^k] = \sum_{i \in I} A_i E[X_i^k]$. -/
theorem moment_signedMixedMeasure (s : Finset ι) (A : ι → ℝ) {f : ι → ℝ → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hnonneg : ∀ x, 0 ≤ signedMixedDensity s A f x) (k : ℕ)
    (hint : ∀ i ∈ s, Integrable (fun x ↦ x ^ k * f i x)) :
    ∫ x, x ^ k ∂signedMixedMeasure s A f =
      ∑ i ∈ s, A i * ∫ x, x ^ k ∂volume.withDensity fun x ↦ ENNReal.ofReal (f i x) := by
  rw [signedMixedMeasure,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_signedMixedDensity s A hf_meas).aemeasurable (ae_of_all _ hnonneg)]
  simp_rw [smul_eq_mul]
  have hrewrite : ∫ x, signedMixedDensity s A f x * x ^ k =
      ∫ x, ∑ i ∈ s, A i * (x ^ k * f i x) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; unfold signedMixedDensity; rw [Finset.sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring)
  rw [hrewrite, integral_finset_sum_meas s volume _ fun i hi ↦ (hint i hi).const_mul (A i)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [integral_const_mul,
    TauCeti.Probability.integral_withDensity_ofReal (hf_meas i hi).aemeasurable
      (ae_of_all _ (hf_nonneg i hi))]
  simp only [smul_eq_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- **Theorem 5 (`\label{nmoment}`, discrete)**: For a discrete mixed PMF on a state space `α`
with real values `x : α → ℝ`, $E[Y^k] = \sum_{j \in J} x_j^k p_Y(j) =
\sum_{i \in I} A_i E[X_i^k]$. -/
theorem discrete_moment_signedMixed {α : Type*} (J : Finset α) (x : α → ℝ)
    (s : Finset ι) (A : ι → ℝ) (p : ι → α → ℝ) (k : ℕ) :
    ∑ j ∈ J, (x j) ^ k * discreteSignedMixedPMF s A p j =
      ∑ i ∈ s, A i * ∑ j ∈ J, (x j) ^ k * p i j := by
  unfold discreteSignedMixedPMF
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Theorem 5 (`\label{nmoment}`, countable discrete)**: For a discrete mixed PMF on a
(possibly countably infinite) state space `α` with real values `x : α → ℝ`,
$E[Y^k] = \sum_{j} x_j^k p_Y(j) = \sum_{i \in I} A_i E[X_i^k]$. -/
theorem discrete_tsum_moment_signedMixed {α : Type*} (x : α → ℝ) (s : Finset ι) (A : ι → ℝ)
    (p : ι → α → ℝ) (k : ℕ) (hint : ∀ i ∈ s, Summable fun j : α ↦ (x j) ^ k * p i j) :
    ∑' j : α, (x j) ^ k * discreteSignedMixedPMF s A p j =
      ∑ i ∈ s, A i * ∑' j : α, (x j) ^ k * p i j := by
  unfold discreteSignedMixedPMF
  simp_rw [Finset.mul_sum]
  have hrew : (fun j : α ↦ ∑ i ∈ s, (x j) ^ k * (A i * p i j)) =
      fun j : α ↦ ∑ i ∈ s, A i * ((x j) ^ k * p i j) := by
    ext j
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hrew, Summable.tsum_finsetSum fun i hi ↦ (hint i hi).mul_left (A i)]
  exact sum_congr rfl fun i hi ↦ (hint i hi).tsum_mul_left (A i)

/-- **Lemma 1 (CDF limit proof, lines 557–584)**: If $F_Y(t) = \sum_{i \in I} A_i F_{X_i}(t)$ where
$Y$ and each $X_i$ are probability measures on $\mathbb{R}$, taking $t \to \infty$ gives
$\sum_{i \in I} A_i = 1$. -/
theorem sum_weights_eq_one_of_cdf (s : Finset ι) (A : ι → ℝ)
    (μY : Measure ℝ) [IsProbabilityMeasure μY] (μ : ι → Measure ℝ)
    (hμ : ∀ i ∈ s, IsProbabilityMeasure (μ i))
    (hcdf : ∀ t : ℝ, cdf μY t = ∑ i ∈ s, A i * cdf (μ i) t) :
    ∑ i ∈ s, A i = 1 := by
  have hcdf_real : ∀ t : ℝ, μY.real (Iic t) = ∑ i ∈ s, A i * (μ i).real (Iic t) := fun t ↦ by
    have ht := hcdf t
    rw [cdf_eq_real μY t] at ht
    rw [ht]
    exact sum_congr rfl fun i hi ↦ by rw [@cdf_eq_real (μ i) (hμ i hi) t]
  have hlimY : Tendsto (fun t ↦ μY.real (Iic t)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop μY).congr (cdf_eq_real μY)
  have hlimSum :
      Tendsto (fun t ↦ ∑ i ∈ s, A i * (μ i).real (Iic t)) atTop (𝓝 (∑ i ∈ s, A i)) := by
    refine tendsto_finset_sum_real s (fun i t ↦ A i * (μ i).real (Iic t)) A fun i hi ↦ ?_
    have hlimi : Tendsto (fun t ↦ (μ i).real (Iic t)) atTop (𝓝 1) :=
      (tendsto_cdf_atTop (μ i)).congr (@cdf_eq_real (μ i) (hμ i hi))
    simpa only [mul_one] using hlimi.const_mul (A i)
  have hlimY' : Tendsto (fun t ↦ ∑ i ∈ s, A i * (μ i).real (Iic t)) atTop (𝓝 1) :=
    hlimY.congr hcdf_real
  exact tendsto_nhds_unique hlimSum hlimY'

/-- **Lemma 1 (density-integral form)**: If $\int f_Y = 1$ and each component density satisfies
$\int f_{X_i} = 1$, then $\sum_{i \in I} A_i = 1$. -/
theorem sum_weights_eq_one_of_integral (s : Finset ι) (A : ι → ℝ) {f : ι → ℝ → ℝ}
    (hf_int : ∀ i ∈ s, Integrable (f i)) (hf_one : ∀ i ∈ s, ∫ t, f i t = 1)
    (htot : ∫ t, signedMixedDensity s A f t = 1) :
    ∑ i ∈ s, A i = 1 := by
  unfold signedMixedDensity at htot
  rw [integral_finset_sum_meas s volume _ fun i hi ↦ (hf_int i hi).const_mul (A i)] at htot
  simp_rw [integral_const_mul] at htot
  rwa [sum_congr rfl fun i hi ↦ by rw [hf_one i hi, mul_one]] at htot

/-- Direct probability-measure form of weight normalization: whenever `signedMixedMeasure s A f`
is a probability measure formed from component densities `f`, $\sum_{i \in I} A_i = 1$. -/
theorem sum_weights_eq_one_of_isProbabilityMeasure_signedMixedMeasure (s : Finset ι) (A : ι → ℝ)
    {f : ι → ℝ → ℝ} (hf_int : ∀ i ∈ s, Integrable (f i))
    (hf_one : ∀ i ∈ s, ∫ t, f i t = 1) (hnonneg : ∀ t, 0 ≤ signedMixedDensity s A f t)
    [IsProbabilityMeasure (signedMixedMeasure s A f)] :
    ∑ i ∈ s, A i = 1 := by
  have huniv : signedMixedMeasure s A f univ = 1 := IsProbabilityMeasure.measure_univ
  rw [signedMixedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_signedMixedDensity s A hf_int)
      (ae_of_all _ hnonneg), ← ENNReal.ofReal_one] at huniv
  have hint : ∫ t, signedMixedDensity s A f t = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) zero_le_one).mp huniv
  exact sum_weights_eq_one_of_integral s A hf_int hf_one hint

end Properties

/-! ### Section 3.2: Parameter Estimation (MLE and Method of Moments) -/

section ParameterEstimation

variable {ι Θ : Type*}

/-- Likelihood function $L(x_1,\dots,x_n; \theta) = \prod_{i=1}^n f_Y(x_i \mid \theta)$ for a
parametric New Mixed Distribution (`\label{ml}`). -/
def mixedLikelihood {n : ℕ} (s : Finset ι) (A : ι → Θ → ℝ) (f : ι → ℝ → Θ → ℝ)
    (x : Fin n → ℝ) (θ : Θ) : ℝ :=
  ∏ i : Fin n, signedMixedDensity s (fun j ↦ A j θ) (fun j t ↦ f j t θ) (x i)

/-- Log-likelihood function $\ln L(x_1,\dots,x_n; \theta) = \sum_{i=1}^n \ln \sum_{j \in J}
A_j(\theta) f_{X_j}(x_i \mid \theta)$ (`\label{ml}`). -/
def mixedLogLikelihood {n : ℕ} (s : Finset ι) (A : ι → Θ → ℝ) (f : ι → ℝ → Θ → ℝ)
    (x : Fin n → ℝ) (θ : Θ) : ℝ :=
  ∑ i : Fin n, Real.log (signedMixedDensity s (fun j ↦ A j θ) (fun j t ↦ f j t θ) (x i))

/-- Score function $\sum_{i=1}^n \frac{\sum_{j \in J} \frac{\partial}{\partial \theta}
(A_j f_{X_j})(x_i, \theta)}{\sum_{j \in J} A_j(\theta) f_{X_j}(x_i \mid \theta)}$ (`\label{ml}`). -/
def mixedScore {n : ℕ} (s : Finset ι) (A : ι → ℝ → ℝ) (f : ι → ℝ → ℝ → ℝ)
    (dAf : ι → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin n,
    (∑ j ∈ s, dAf j (x i) θ) /
      signedMixedDensity s (fun j ↦ A j θ) (fun j t ↦ f j t θ) (x i)

/-- **Theorem 6 (`\label{ml}`, log-likelihood expansion)**: When each observation has strictly
positive mixed density, $\ln \prod_{i=1}^n f_Y(x_i \mid \theta) = \sum_{i=1}^n \ln \sum_{j \in J}
A_j(\theta) f_{X_j}(x_i \mid \theta)$. -/
theorem mixedLogLikelihood_eq_sum_log {n : ℕ} (s : Finset ι) (A : ι → Θ → ℝ)
    (f : ι → ℝ → Θ → ℝ) (x : Fin n → ℝ) (θ : Θ)
    (hpos : ∀ i : Fin n,
      0 < signedMixedDensity s (fun j ↦ A j θ) (fun j t ↦ f j t θ) (x i)) :
    Real.log (mixedLikelihood s A f x θ) = mixedLogLikelihood s A f x θ := by
  unfold mixedLikelihood mixedLogLikelihood
  rw [Real.log_prod]
  intro i _
  exact (hpos i).ne'

/-- **Theorem 6 (`\label{ml}`, score derivative)**: Differentiating `mixedLogLikelihood` with
respect to a scalar parameter $\theta$ yields `mixedScore`. -/
theorem hasDerivAt_mixedLogLikelihood {n : ℕ} (s : Finset ι) (A : ι → ℝ → ℝ)
    (f : ι → ℝ → ℝ → ℝ) (dAf : ι → ℝ → ℝ → ℝ) (x : Fin n → ℝ) (θ : ℝ)
    (hpos : ∀ i : Fin n,
      0 < signedMixedDensity s (fun j ↦ A j θ) (fun j t ↦ f j t θ) (x i))
    (hderiv : ∀ i : Fin n, ∀ j ∈ s,
      HasDerivAt (fun u ↦ A j u * f j (x i) u) (dAf j (x i) θ) θ) :
    HasDerivAt (mixedLogLikelihood s A f x) (mixedScore s A f dAf x θ) θ := by
  unfold mixedLogLikelihood mixedScore
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hsum : HasDerivAt
      (fun u ↦ signedMixedDensity s (fun j ↦ A j u) (fun j t ↦ f j t u) (x i))
      (∑ j ∈ s, dAf j (x i) θ) θ := by
    unfold signedMixedDensity
    exact HasDerivAt.fun_sum fun j hj ↦ hderiv i j hj
  exact hsum.log (hpos i).ne'

/-- **Theorem 6 (`\label{ml}`, score equation)**: At any local extremum $\hat{\theta}$ of the
log-likelihood function, the score function vanishes:
$\sum_{i=1}^n \frac{\sum_{j \in J} \frac{\partial}{\partial \theta}(A_j f_{X_j})
(x_i, \hat{\theta})}{\sum_{j \in J} A_j(\hat{\theta}) f_{X_j}(x_i \mid \hat{\theta})} = 0$. -/
theorem mixedScore_eq_zero_of_isLocalExtr {n : ℕ} (s : Finset ι) (A : ι → ℝ → ℝ)
    (f : ι → ℝ → ℝ → ℝ) (dAf : ι → ℝ → ℝ → ℝ) (x : Fin n → ℝ) {θ_hat : ℝ}
    (hextr : IsLocalExtr (mixedLogLikelihood s A f x) θ_hat)
    (hpos : ∀ i : Fin n,
      0 < signedMixedDensity s (fun j ↦ A j θ_hat) (fun j t ↦ f j t θ_hat) (x i))
    (hderiv : ∀ i : Fin n, ∀ j ∈ s,
      HasDerivAt (fun u ↦ A j u * f j (x i) u) (dAf j (x i) θ_hat) θ_hat) :
    mixedScore s A f dAf x θ_hat = 0 := by
  have hd := hasDerivAt_mixedLogLikelihood s A f dAf x θ_hat hpos hderiv
  exact hextr.hasDerivAt_eq_zero hd

/-- First-order MLE score condition at a local maximizer of the likelihood function
$L(x_1,\dots,x_n;\theta) = \prod_{i=1}^n f_Y(x_i \mid \theta)$. -/
theorem mixedScore_eq_zero_of_isLocalMax_likelihood {n : ℕ} (s : Finset ι)
    (A : ι → ℝ → ℝ) (f : ι → ℝ → ℝ → ℝ) (dAf : ι → ℝ → ℝ → ℝ) (x : Fin n → ℝ) {θ_hat : ℝ}
    (hmax : IsLocalMax (mixedLikelihood s A f x) θ_hat)
    (hpos : ∀ i : Fin n,
      0 < signedMixedDensity s (fun j ↦ A j θ_hat) (fun j t ↦ f j t θ_hat) (x i))
    (hderiv : ∀ i : Fin n, ∀ j ∈ s,
      HasDerivAt (fun u ↦ A j u * f j (x i) u) (dAf j (x i) θ_hat) θ_hat) :
    mixedScore s A f dAf x θ_hat = 0 := by
  have hpos_ev : ∀ᶠ u in 𝓝 θ_hat, ∀ i : Fin n,
      0 < signedMixedDensity s (fun j ↦ A j u) (fun j t ↦ f j t u) (x i) :=
    Filter.eventually_all.mpr fun i ↦
      (HasDerivAt.fun_sum fun j hj ↦ hderiv i j hj).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (hpos i))
  have hmax_log : IsLocalMax (mixedLogLikelihood s A f x) θ_hat := by
    filter_upwards [hmax, hpos_ev] with u hu hpu
    rw [← mixedLogLikelihood_eq_sum_log s A f x u hpu,
      ← mixedLogLikelihood_eq_sum_log s A f x θ_hat hpos]
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ hpu i) hu
  exact mixedScore_eq_zero_of_isLocalExtr s A f dAf x (Or.inr hmax_log) hpos hderiv

/-- Coordinate-wise partial-derivative MLE score condition for a vector parameter
$\vec{\theta} \in \mathbb{R}^p$ at a local maximizer $\vec{\hat{\theta}}$ of the likelihood. -/
theorem mixedScore_coord_eq_zero_of_isLocalMax_likelihood {p n : ℕ} (s : Finset ι)
    (A : ι → (Fin p → ℝ) → ℝ) (f : ι → ℝ → (Fin p → ℝ) → ℝ)
    (dAf : ι → ℝ → (Fin p → ℝ) → ℝ) (x : Fin n → ℝ) {θ_hat : Fin p → ℝ} (r : Fin p)
    (hmax : IsLocalMax (mixedLikelihood s A f x) θ_hat)
    (hpos : ∀ i : Fin n,
      0 < signedMixedDensity s (fun j ↦ A j θ_hat) (fun j t ↦ f j t θ_hat) (x i))
    (hderiv : ∀ i : Fin n, ∀ j ∈ s,
      HasDerivAt
        (fun u ↦ A j (Function.update θ_hat r u) * f j (x i) (Function.update θ_hat r u))
        (dAf j (x i) θ_hat) (θ_hat r)) :
    ∑ i : Fin n, (∑ j ∈ s, dAf j (x i) θ_hat) /
      signedMixedDensity s (fun j ↦ A j θ_hat) (fun j t ↦ f j t θ_hat) (x i) = 0 := by
  let A_r : ι → ℝ → ℝ := fun j u ↦ A j (Function.update θ_hat r u)
  let f_r : ι → ℝ → ℝ → ℝ := fun j t u ↦ f j t (Function.update θ_hat r u)
  let dAf_r : ι → ℝ → ℝ → ℝ := fun j t _ ↦ dAf j t θ_hat
  have hmax_r : IsLocalMax (mixedLikelihood s A_r f_r x) (θ_hat r) := by
    have hc : Continuous (fun u ↦ Function.update θ_hat r u) :=
      (continuous_update (A := fun _ ↦ ℝ) r).comp (continuous_const.prodMk continuous_id)
    have ht : Tendsto (fun u ↦ Function.update θ_hat r u) (𝓝 (θ_hat r)) (𝓝 θ_hat) := by
      simpa only [Function.update_eq_self] using (hc.continuousAt (x := θ_hat r)).tendsto
    simpa only [IsLocalMax, IsMaxFilter, mixedLikelihood, A_r, f_r,
      Function.update_eq_self] using ht.eventually hmax
  simpa only [mixedScore, A_r, f_r, dAf_r, Function.update_eq_self] using
    mixedScore_eq_zero_of_isLocalMax_likelihood s A_r f_r dAf_r x hmax_r
      (by simpa only [A_r, f_r, Function.update_eq_self] using hpos) hderiv

/-- The $k$-th theoretical moment $g_k(\theta) = \sum_{i \in I} A_i(\theta) E[X_i(\theta)^k]$
for Method of Moments estimation (`\label{moments}`). -/
def mixedPopMoment (s : Finset ι) (A : ι → Θ → ℝ) (μ : ι → Θ → Measure ℝ)
    (θ : Θ) (k : ℕ) : ℝ :=
  ∑ i ∈ s, A i θ * ∫ x, x ^ k ∂μ i θ

/-- The $k$-th sample moment $\hat{\mu}_k = \frac{1}{m} \sum_{j=1}^m y_j^k$
(`\label{moments}`). -/
def sampleMoment {m : ℕ} (y : Fin m → ℝ) (k : ℕ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, (y j) ^ k

/-- **Theorem 7 (`\label{moments}`, Method of Moments)**: Matching the first $n$ sample moments
$\hat{\mu}_k$ to the $k$-th moments of the New Mixed Distribution $Y(\hat{\theta})$ is equivalent
to solving the system $\hat{\mu}_k = \sum_{i \in I} A_i(\hat{\theta}) E[X_i(\hat{\theta})^k]$
for $k = 1, \dots, n$. -/
theorem methodOfMoments_iff {n m : ℕ} (s : Finset ι) (A : ι → Θ → ℝ)
    (f : ι → ℝ → Θ → ℝ) (y : Fin m → ℝ) (θ_hat : Θ)
    (hf_meas : ∀ i ∈ s, Measurable (fun x ↦ f i x θ_hat))
    (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x θ_hat)
    (hnonneg : ∀ x, 0 ≤ signedMixedDensity s (fun i ↦ A i θ_hat) (fun i t ↦ f i t θ_hat) x)
    (hint : ∀ k ∈ Finset.Icc 1 n, ∀ i ∈ s, Integrable (fun x ↦ x ^ k * f i x θ_hat)) :
    (∀ k ∈ Finset.Icc 1 n,
      sampleMoment y k =
        ∫ x, x ^ k ∂signedMixedMeasure s (fun i ↦ A i θ_hat) (fun i t ↦ f i t θ_hat)) ↔
    (∀ k ∈ Finset.Icc 1 n,
      sampleMoment y k =
        mixedPopMoment s A
          (fun i θ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f i x θ)) θ_hat k) := by
  refine forall₂_congr fun k hk ↦ ?_
  rw [moment_signedMixedMeasure s (fun i ↦ A i θ_hat) hf_meas hf_nonneg hnonneg k (hint k hk),
    mixedPopMoment]

end ParameterEstimation

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private def cauchyMixA : Fin 2 → ℝ → ℝ := fun i _ ↦ (![2, -1] : Fin 2 → ℝ) i

private def cauchyMixF : Fin 2 → ℝ → ℝ → ℝ :=
  ![fun t θ ↦ (Real.pi * (1 + (t - θ) ^ 2))⁻¹,
    fun t θ ↦ (2 * Real.pi * (1 + ((t - θ) / 2) ^ 2))⁻¹]

private def cauchyMixDAf : Fin 2 → ℝ → ℝ → ℝ :=
  ![fun t θ ↦ 4 * (t - θ) / (Real.pi * (1 + (t - θ) ^ 2) ^ 2),
    fun t θ ↦ -(t - θ) / (4 * Real.pi * (1 + ((t - θ) / 2) ^ 2) ^ 2)]

private lemma cauchyMixF_zero_eq (t : ℝ) :
    cauchyMixF 0 t 0 = Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
  simp only [cauchyMixF, Matrix.cons_val_zero, sub_zero, mul_inv, mul_comm]

private lemma cauchyMixF_one_eq (t : ℝ) :
    cauchyMixF 1 t 0 = (2 * Real.pi)⁻¹ * (1 + (t / 2) ^ 2)⁻¹ := by
  simp only [cauchyMixF, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, mul_inv, mul_comm]

private lemma cauchyMixDensity_eq (t u : ℝ) :
    signedMixedDensity Finset.univ (fun j ↦ cauchyMixA j u) (fun j s ↦ cauchyMixF j s u) t =
      6 / (Real.pi * (1 + (t - u) ^ 2) * (4 + (t - u) ^ 2)) := by
  rw [signedMixedDensity, Fin.sum_univ_two]
  simp only [cauchyMixA, cauchyMixF, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (0 : ℝ) < 1 + (t - u) ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + ((t - u) / 2) ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma cauchyMix_hasDerivAt (t : ℝ) (j : Fin 2) :
    HasDerivAt (fun u ↦ cauchyMixA j u * cauchyMixF j t u) (cauchyMixDAf j t 0) 0 := by
  fin_cases j
  · have hd0 : HasDerivAt (fun u ↦ Real.pi * (1 + (t - u) ^ 2))
        (Real.pi * (2 * (t - 0) ^ 1 * (-1))) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_sub t).pow 2).const_add 1).const_mul Real.pi
    have hinv := (hd0.inv (by positivity)).const_mul 2
    have hval : 2 * (-(Real.pi * (2 * (t - 0) ^ 1 * (-1))) /
        (Real.pi * (1 + (t - 0) ^ 2)) ^ 2) = cauchyMixDAf 0 t 0 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h1 : (0 : ℝ) < 1 + (t - 0) ^ 2 := by positivity
      simp only [cauchyMixDAf, Matrix.cons_val_zero]
      field_simp
      ring
    rw [hval] at hinv
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    rfl
  · have hd1 : HasDerivAt (fun u ↦ 2 * Real.pi * (1 + ((t - u) / 2) ^ 2))
        (2 * Real.pi * (2 * ((t - 0) / 2) ^ 1 * (-1 / 2))) 0 := by
      simpa using
        ((((((hasDerivAt_id (0 : ℝ)).const_sub t).div_const 2).pow 2).const_add 1).const_mul
          (2 * Real.pi))
    have hinv := (hd1.inv (by positivity)).const_mul (-1)
    have hval : (-1) * (-(2 * Real.pi * (2 * ((t - 0) / 2) ^ 1 * (-1 / 2))) /
        (2 * Real.pi * (1 + ((t - 0) / 2) ^ 2)) ^ 2) = cauchyMixDAf 1 t 0 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h2 : (0 : ℝ) < 1 + ((t - 0) / 2) ^ 2 := by positivity
      simp only [cauchyMixDAf, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      ring
    rw [hval] at hinv
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    rfl

/-- Non-vacuity witnesses: (1) a genuinely signed 2-component exponential mixture with negative
weight $A = (2, -1)$ giving a valid `IsSignedMixedDensity` and `IsProbabilityMeasure`, (2) a
`Fin 2` signed Cauchy mixture scalar MLE maximizer at $\hat{\theta} = 0$ with positive density,
exact derivative, and zero `mixedScore`, (3) a `Fin 2` coordinate-vector MLE witness for
`mixedScore_coord_eq_zero_of_isLocalMax_likelihood`, and (4) a `Fin 2` signed discrete mixture
witness for `IsDiscreteSignedMixed`. -/
theorem exists_nondegenerate_signedMixed_and_mle :
    (∃ (A : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ), A 1 < 0 ∧
      (∀ i, Measurable (f i)) ∧ (∀ i, Integrable (f i)) ∧
      (∀ i t, 0 ≤ f i t) ∧ (∀ i, ∫ t, f i t = 1) ∧
      IsSignedMixedDensity Finset.univ A f (signedMixedDensity Finset.univ A f) ∧
      IsProbabilityMeasure (signedMixedMeasure Finset.univ A f)) ∧
    (∃ (A : Fin 2 → ℝ → ℝ) (f dAf : Fin 2 → ℝ → ℝ → ℝ) (x : Fin 2 → ℝ) (θ_hat : ℝ),
      A 1 θ_hat < 0 ∧ (∑ i, A i θ_hat = 1) ∧
      (∀ i, Measurable (fun t ↦ f i t θ_hat)) ∧
      (∀ i, Integrable (fun t ↦ f i t θ_hat)) ∧
      (∀ i t, 0 ≤ f i t θ_hat) ∧ (∀ i, ∫ t, f i t θ_hat = 1) ∧
      IsLocalMax (mixedLikelihood Finset.univ A f x) θ_hat ∧
      (∀ i, 0 < signedMixedDensity Finset.univ
        (fun j ↦ A j θ_hat) (fun j t ↦ f j t θ_hat) (x i)) ∧
      (∀ i j, HasDerivAt (fun u ↦ A j u * f j (x i) u) (dAf j (x i) θ_hat) θ_hat) ∧
      mixedScore Finset.univ A f dAf x θ_hat = 0) ∧
    (∃ (A : Fin 2 → (Fin 2 → ℝ) → ℝ) (f dAf : Fin 2 → ℝ → (Fin 2 → ℝ) → ℝ)
        (x : Fin 2 → ℝ) (θ_hat : Fin 2 → ℝ),
      A 1 θ_hat < 0 ∧ (∑ i, A i θ_hat = 1) ∧
      (∀ i, Measurable (fun t ↦ f i t θ_hat)) ∧
      (∀ i, Integrable (fun t ↦ f i t θ_hat)) ∧
      (∀ i t, 0 ≤ f i t θ_hat) ∧ (∀ i, ∫ t, f i t θ_hat = 1) ∧
      IsLocalMax (mixedLikelihood Finset.univ A f x) θ_hat ∧
      (∀ i, 0 < signedMixedDensity Finset.univ
        (fun j ↦ A j θ_hat) (fun j t ↦ f j t θ_hat) (x i)) ∧
      (∀ r : Fin 2, ∀ i j,
        HasDerivAt
          (fun u ↦ A j (Function.update θ_hat r u) * f j (x i) (Function.update θ_hat r u))
          (dAf j (x i) θ_hat) (θ_hat r)) ∧
      (∀ _ : Fin 2, ∑ i : Fin 2, (∑ j : Fin 2, dAf j (x i) θ_hat) /
        signedMixedDensity Finset.univ (fun j ↦ A j θ_hat) (fun j t ↦ f j t θ_hat) (x i) = 0)) ∧
    (∃ (A : Fin 2 → ℝ) (p : Fin 2 → Fin 3 → ℝ),
      A 1 < 0 ∧ (∀ i k, 0 ≤ p i k) ∧ (∀ i, ∑ k : Fin 3, p i k = 1) ∧
      IsDiscreteSignedMixed Finset.univ A p (discreteSignedMixedPMF Finset.univ A p) ∧
      ∑ k : Fin 3, discreteSignedMixedPMF Finset.univ A p k = 1) := by
  constructor
  · let A : Fin 2 → ℝ := ![2, -1]
    let g : ℝ → ℝ → ℝ := fun c ↦ (Ici (0 : ℝ)).indicator (fun t ↦ c * Real.exp (-c * t))
    let f : Fin 2 → ℝ → ℝ := ![g 1, g 2]
    have hg : ∀ c : ℝ, 0 < c → Measurable (g c) ∧ Integrable (g c) ∧
        (∀ t, 0 ≤ g c t) ∧ ∫ t, g c t = 1 := fun c hc ↦
      ⟨(measurable_const.mul ((measurable_const.mul measurable_id).exp)).indicator
        measurableSet_Ici, (integrable_indicator_iff measurableSet_Ici).mpr <|
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr <|
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul c,
        fun t ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hc.le (Real.exp_nonneg _)) t, by
        rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
          integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]; simp [hc.ne']⟩
    have h1 := hg 1 one_pos; have h2 := hg 2 two_pos
    have hA : ∑ i : Fin 2, A i = 1 := by simp [A, Fin.sum_univ_two]; norm_num
    have hfi : ∀ i, Integrable (f i) := Fin.forall_fin_two.mpr ⟨h1.2.1, h2.2.1⟩
    have hf1 : ∀ i, ∫ t, f i t = 1 := Fin.forall_fin_two.mpr ⟨h1.2.2.2, h2.2.2.2⟩
    have hnn : ∀ t, 0 ≤ signedMixedDensity Finset.univ A f t := fun t ↦ by
      rw [signedMixedDensity, Fin.sum_univ_two]; change 0 ≤ 2 * g 1 t + (-1) * g 2 t
      by_cases ht : 0 ≤ t
      · simp only [g, Set.indicator_of_mem (Set.mem_Ici.mpr ht), one_mul, neg_one_mul]
        have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hsq : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsq]; nlinarith [Real.exp_nonneg (-t)]
      · simp [g, ht]
    exact ⟨A, f, by norm_num [A], Fin.forall_fin_two.mpr ⟨h1.1, h2.1⟩, hfi,
      Fin.forall_fin_two.mpr ⟨h1.2.2.1, h2.2.2.1⟩, hf1, ⟨hA, fun _ ↦ rfl, hnn⟩,
      isProbabilityMeasure_signedMixedMeasure Finset.univ hA (fun i _ ↦ hfi i)
        (fun i _ ↦ hf1 i) hnn⟩
  · let x : Fin 2 → ℝ := ![-1, 1]
    have hA_neg : cauchyMixA 1 0 < 0 := by norm_num [cauchyMixA]
    have hA_sum : ∑ i : Fin 2, cauchyMixA i 0 = 1 := by
      simp [cauchyMixA, Fin.sum_univ_two]; norm_num
    have hf_meas : ∀ i, Measurable (fun t ↦ cauchyMixF i t 0) :=
      Fin.forall_fin_two.mpr
        ⟨(Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).measurable,
         (Continuous.inv₀ (by fun_prop) fun t ↦ by positivity).measurable⟩
    have hf_int0 : Integrable (fun t ↦ cauchyMixF 0 t 0) := by
      rw [funext cauchyMixF_zero_eq]
      exact integrable_inv_one_add_sq.const_mul Real.pi⁻¹
    have hf_int1 : Integrable (fun t ↦ cauchyMixF 1 t 0) := by
      rw [funext cauchyMixF_one_eq]
      exact ((integrable_comp_div_iff (fun y : ℝ ↦ (1 + y ^ 2)⁻¹)
        (by norm_num : (2 : ℝ) ≠ 0)).mpr integrable_inv_one_add_sq).const_mul (2 * Real.pi)⁻¹
    have hf_int : ∀ i, Integrable (fun t ↦ cauchyMixF i t 0) :=
      Fin.forall_fin_two.mpr ⟨hf_int0, hf_int1⟩
    have hf_nonneg : ∀ i t, 0 ≤ cauchyMixF i t 0 := Fin.forall_fin_two.mpr
      ⟨fun t ↦ inv_nonneg.mpr (by positivity), fun t ↦ inv_nonneg.mpr (by positivity)⟩
    have hf_one0 : ∫ t, cauchyMixF 0 t 0 = 1 := by
      rw [funext cauchyMixF_zero_eq, integral_const_mul, integral_univ_inv_one_add_sq,
        inv_mul_cancel₀ Real.pi_ne_zero]
    have hf_one1 : ∫ t, cauchyMixF 1 t 0 = 1 := by
      rw [funext cauchyMixF_one_eq, integral_const_mul,
        Measure.integral_comp_div (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 2, smul_eq_mul,
        integral_univ_inv_one_add_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    have hf_one : ∀ i, ∫ t, cauchyMixF i t 0 = 1 := Fin.forall_fin_two.mpr ⟨hf_one0, hf_one1⟩
    have hmax : IsLocalMax (mixedLikelihood Finset.univ cauchyMixA cauchyMixF x) 0 :=
      Filter.Eventually.of_forall fun u ↦ by
        simp_rw [mixedLikelihood, Fin.prod_univ_two, cauchyMixDensity_eq]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        have hden_pos : 0 < Real.pi ^ 2 * 100 := by positivity
        have hden_le : Real.pi ^ 2 * 100 ≤
            Real.pi * (1 + (-1 - u) ^ 2) * (4 + (-1 - u) ^ 2) *
              (Real.pi * (1 + (1 - u) ^ 2) * (4 + (1 - u) ^ 2)) := by
          have hid :
              Real.pi * (1 + (-1 - u) ^ 2) * (4 + (-1 - u) ^ 2) *
                (Real.pi * (1 + (1 - u) ^ 2) * (4 + (1 - u) ^ 2)) =
              Real.pi ^ 2 * ((u ^ 4 + 4) * (u ^ 4 + 6 * u ^ 2 + 25)) := by ring
          rw [hid]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Real.pi)
          nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
        have hprod :
            6 / (Real.pi * (1 + (-1 - u) ^ 2) * (4 + (-1 - u) ^ 2)) *
              (6 / (Real.pi * (1 + (1 - u) ^ 2) * (4 + (1 - u) ^ 2))) =
            36 / (Real.pi * (1 + (-1 - u) ^ 2) * (4 + (-1 - u) ^ 2) *
              (Real.pi * (1 + (1 - u) ^ 2) * (4 + (1 - u) ^ 2))) := by
          rw [div_mul_div_comm]; norm_num
        have hval0 :
            36 / (Real.pi ^ 2 * 100) =
            6 / (Real.pi * (1 + (-1 : ℝ) ^ 2) * (4 + (-1 : ℝ) ^ 2)) *
              (6 / (Real.pi * (1 + (1 : ℝ) ^ 2) * (4 + (1 : ℝ) ^ 2))) := by
          rw [div_mul_div_comm]; ring
        rw [hprod, ← hval0]
        exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    have hpos : ∀ i, 0 < signedMixedDensity Finset.univ (fun j ↦ cauchyMixA j 0)
        (fun j t ↦ cauchyMixF j t 0) (x i) := fun i ↦ by rw [cauchyMixDensity_eq]; positivity
    have hderiv : ∀ i j, HasDerivAt (fun u ↦ cauchyMixA j u * cauchyMixF j (x i) u)
        (cauchyMixDAf j (x i) 0) 0 := fun i j ↦ cauchyMix_hasDerivAt (x i) j
    have hscore : mixedScore Finset.univ cauchyMixA cauchyMixF cauchyMixDAf x 0 = 0 :=
      mixedScore_eq_zero_of_isLocalMax_likelihood Finset.univ cauchyMixA cauchyMixF cauchyMixDAf x
        hmax hpos (fun i j _ ↦ hderiv i j)
    let A' : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j θ ↦ cauchyMixA j (θ 0 + θ 1)
    let f' : Fin 2 → ℝ → (Fin 2 → ℝ) → ℝ := fun j t θ ↦ cauchyMixF j t (θ 0 + θ 1)
    let dAf' : Fin 2 → ℝ → (Fin 2 → ℝ) → ℝ := fun j t θ ↦ cauchyMixDAf j t (θ 0 + θ 1)
    have hmax' : IsLocalMax (mixedLikelihood Finset.univ A' f' x) (0 : Fin 2 → ℝ) := by
      have hcont : Continuous fun θ : Fin 2 → ℝ ↦ θ 0 + θ 1 :=
        (continuous_apply 0).add (continuous_apply 1)
      have ht : Tendsto (fun θ : Fin 2 → ℝ ↦ θ 0 + θ 1) (𝓝 (0 : Fin 2 → ℝ)) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := (0 : Fin 2 → ℝ))).tendsto
      have hev : ∀ᶠ θ in 𝓝 (0 : Fin 2 → ℝ),
          mixedLikelihood Finset.univ cauchyMixA cauchyMixF x (θ 0 + θ 1) ≤
            mixedLikelihood Finset.univ cauchyMixA cauchyMixF x 0 := ht.eventually hmax
      refine hev.mono fun θ hθ ↦ ?_
      simpa only [mixedLikelihood, A', f', Pi.zero_apply, add_zero] using hθ
    have hpos' : ∀ i, 0 < signedMixedDensity Finset.univ
        (fun j ↦ A' j (0 : Fin 2 → ℝ)) (fun j t ↦ f' j t (0 : Fin 2 → ℝ)) (x i) := by
      simpa only [A', f', Pi.zero_apply, add_zero] using hpos
    have hderiv' : ∀ r : Fin 2, ∀ i j,
        HasDerivAt
          (fun u ↦ A' j (Function.update (0 : Fin 2 → ℝ) r u) *
            f' j (x i) (Function.update (0 : Fin 2 → ℝ) r u))
          (dAf' j (x i) (0 : Fin 2 → ℝ)) ((0 : Fin 2 → ℝ) r) := by
      intro r i j
      have hfn : (fun u ↦ A' j (Function.update (0 : Fin 2 → ℝ) r u) *
          f' j (x i) (Function.update (0 : Fin 2 → ℝ) r u)) =
          fun u ↦ cauchyMixA j u * cauchyMixF j (x i) u := by
        ext u
        fin_cases r <;> simp [A', f']
      rw [hfn]
      simpa only [dAf', Pi.zero_apply, add_zero] using hderiv i j
    have hscore' : ∀ r : Fin 2, ∑ i : Fin 2, (∑ j : Fin 2, dAf' j (x i) (0 : Fin 2 → ℝ)) /
        signedMixedDensity Finset.univ (fun j ↦ A' j (0 : Fin 2 → ℝ))
          (fun j t ↦ f' j t (0 : Fin 2 → ℝ)) (x i) = 0 := fun r ↦
      mixedScore_coord_eq_zero_of_isLocalMax_likelihood Finset.univ A' f' dAf' x r
        hmax' hpos' (fun i j _ ↦ hderiv' r i j)
    let A_d : Fin 2 → ℝ := ![2, -1]
    let p_d : Fin 2 → Fin 3 → ℝ :=
      ![(![1 / 2, 1 / 3, 1 / 6] : Fin 3 → ℝ), ![1 / 2, 1 / 6, 1 / 3]]
    have hA_d : ∑ i : Fin 2, A_d i = 1 := by simp [A_d, Fin.sum_univ_two]; norm_num
    have hp_nn : ∀ i k, 0 ≤ p_d i k := by
      intro i k; fin_cases i <;> fin_cases k <;> norm_num [p_d]
    have hp_one : ∀ i, ∑ k : Fin 3, p_d i k = 1 := by
      intro i; fin_cases i <;> simp [p_d, Fin.sum_univ_three] <;> norm_num
    have hdisc :
        IsDiscreteSignedMixed Finset.univ A_d p_d (discreteSignedMixedPMF Finset.univ A_d p_d) :=
      ⟨hA_d, fun _ ↦ rfl, fun k ↦ by
        fin_cases k <;> simp [discreteSignedMixedPMF, Fin.sum_univ_two, A_d, p_d] <;> norm_num⟩
    refine ⟨⟨cauchyMixA, cauchyMixF, cauchyMixDAf, x, 0, hA_neg, hA_sum, hf_meas, hf_int,
        hf_nonneg, hf_one, hmax, hpos, hderiv, hscore⟩,
      ⟨A', f', dAf', x, (0 : Fin 2 → ℝ), by simpa only [A', Pi.zero_apply, add_zero] using hA_neg,
        by simpa only [A', Pi.zero_apply, add_zero] using hA_sum,
        by simpa only [f', Pi.zero_apply, add_zero] using hf_meas,
        by simpa only [f', Pi.zero_apply, add_zero] using hf_int,
        by simpa only [f', Pi.zero_apply, add_zero] using hf_nonneg,
        by simpa only [f', Pi.zero_apply, add_zero] using hf_one,
        hmax', hpos', hderiv', hscore'⟩,
      ⟨A_d, p_d, by norm_num [A_d], hp_nn, hp_one, hdisc,
        sum_discreteSignedMixedPMF_eq_one Finset.univ hA_d fun i _ ↦ hp_one i⟩⟩

end NonVacuity

end Papers.arxiv_2211_06585
