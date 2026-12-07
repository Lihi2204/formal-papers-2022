module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection with Leave-one-out Density Estimation", arXiv:2211.00223 (v2),
   https://arxiv.org/abs/2211.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Density Estimation Definitions, Canonical KL Bridge, and Leave-One-Out KDE

This module provides the core definitions and canonical library bridges for Section II of Yuchen
Liang and Venugopal V. Veeravalli,
*"Quickest Change Detection with Leave-one-out Density Estimation"* (`arXiv:2211.00223v2`):

1. Probability densities `IsDensityWithRespectTo`, density support `densitySupport`, KL divergence
   `densityKL` bridged to Mathlib's `InformationTheory.klDiv`
   (`toReal_klDiv_withDensity_eq_densityKL`), and integrated squared error `integratedSqError`.
2. Stochastic density-estimation risk functionals: `klLoss`,
   `mise`, `totalLogRatioVariance`,
   `SatisfiesBoundedSupportDensity`, `SatisfiesKLLossRate`,
   `SatisfiesTotalVarianceRate`, and the leave-one-out Fubini bridge
   `integral_comp_indepFun_withDensity` and `integral_log_ratio_eq_klLoss`.
3. Leave-one-out kernel density estimator `looKDE` bridged to
   `ProbabilityTheory.scaledKernel` and `ProbabilityTheory.parzenRosenblattKDE`.

## Main declarations

- `Papers.arxiv_2211_00223.densitySupport`
- `Papers.arxiv_2211_00223.IsDensityWithRespectTo`
- `Papers.arxiv_2211_00223.densityKL`
- `Papers.arxiv_2211_00223.toReal_klDiv_withDensity_eq_densityKL`
- `Papers.arxiv_2211_00223.integratedSqError`
- `Papers.arxiv_2211_00223.klLoss`
- `Papers.arxiv_2211_00223.mise`
- `Papers.arxiv_2211_00223.totalLogRatioVariance`
- `Papers.arxiv_2211_00223.SatisfiesBoundedSupportDensity`
- `Papers.arxiv_2211_00223.SatisfiesKLLossRate`
- `Papers.arxiv_2211_00223.SatisfiesTotalVarianceRate`
- `Papers.arxiv_2211_00223.integral_comp_indepFun_withDensity`
- `Papers.arxiv_2211_00223.integral_log_ratio_eq_klLoss`
- `Papers.arxiv_2211_00223.looKDE`
- `Papers.arxiv_2211_00223.looKDE_eq_parzenRosenblattKDE`
- `Papers.arxiv_2211_00223.isDensityWithRespectTo_looKDE`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_00223

/-! ### Probability densities, KL divergence, and integrated squared error -/

section DensityFoundations

variable {α : Type*}

/-- The support `{x : α | 0 < p x}` of a nonnegative density `p`. -/
def densitySupport (p : α → ℝ) : Set α := {x : α | 0 < p x}

/-- Unfolding lemma for `densitySupport`. -/
lemma densitySupport_def (p : α → ℝ) : densitySupport p = {x : α | 0 < p x} := by rfl

/-- Membership in `densitySupport p` holds iff `0 < p x`. -/
@[simp, grind =] lemma mem_densitySupport_iff {p : α → ℝ} {x : α} :
    x ∈ densitySupport p ↔ 0 < p x := by rfl

variable [MeasurableSpace α]

/-- A function `p : α → ℝ` is a probability density with respect to a reference measure `μ` if it
is measurable, everywhere nonnegative, and integrates to `1` with respect to `μ`. -/
def IsDensityWithRespectTo (μ : Measure α) (p : α → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1

/-- Unfolding lemma for `IsDensityWithRespectTo`. -/
lemma isDensityWithRespectTo_def (μ : Measure α) (p : α → ℝ) :
    IsDensityWithRespectTo μ p = (Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1) := by rfl

/-- Characterization of `IsDensityWithRespectTo`. -/
@[simp, grind =] lemma isDensityWithRespectTo_iff {μ : Measure α} {p : α → ℝ} :
    IsDensityWithRespectTo μ p ↔ Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1 := by rfl

/-- Every probability density with respect to `μ` is measurable. -/
lemma IsDensityWithRespectTo.measurable {μ : Measure α} {p : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) : Measurable p := hp.1

/-- Every probability density with respect to `μ` is pointwise nonnegative. -/
lemma IsDensityWithRespectTo.nonneg {μ : Measure α} {p : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) (x : α) : 0 ≤ p x := hp.2.1 x

/-- Every probability density with respect to `μ` has total integral `1`. -/
lemma IsDensityWithRespectTo.integral_eq_one {μ : Measure α} {p : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) : ∫ x, p x ∂μ = 1 := hp.2.2

/-- Every probability density with respect to `μ` is `μ`-integrable. -/
lemma IsDensityWithRespectTo.integrable {μ : Measure α} {p : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) : Integrable p μ := by
  by_contra hnot
  have h0 : ∫ x, p x ∂μ = 0 := integral_undef hnot
  linarith [hp.integral_eq_one]

/-- Weighting `μ` by `ENNReal.ofReal ∘ p` yields a probability measure when `p` is a density with
respect to `μ`. -/
theorem IsDensityWithRespectTo.isProbabilityMeasure_withDensity {μ : Measure α} {p : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
    hp.integral_eq_one, ENNReal.ofReal_one]⟩

/-- If `p` is measurable, `densitySupport p` is a measurable set. -/
lemma measurableSet_densitySupport {p : α → ℝ} (hp : Measurable p) :
    MeasurableSet (densitySupport p) := measurableSet_lt measurable_const hp

/-- Every probability density has nonempty support `{x | 0 < p x}`. -/
lemma IsDensityWithRespectTo.densitySupport_nonempty {μ : Measure α} {p : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) : (densitySupport p).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hp0 : ∀ x, p x = 0 := fun x ↦ by
    have hx : x ∉ densitySupport p := by simp [hemp]
    exact le_antisymm (not_lt.mp hx) (hp.nonneg x)
  have h0 : ∫ x, p x ∂μ = 0 := by simp [hp0]
  linarith [hp.integral_eq_one]

/-- Under `μ.withDensity (ENNReal.ofReal ∘ p)`, almost every point lies in `densitySupport p`. -/
lemma IsDensityWithRespectTo.ae_mem_densitySupport {μ : Measure α} {p : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) :
    ∀ᵐ x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p x)), x ∈ densitySupport p := by
  rw [ae_iff]
  have hmeas : MeasurableSet (densitySupport p)ᶜ :=
    (measurableSet_densitySupport hp.measurable).compl
  change (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) (densitySupport p)ᶜ = 0
  rw [withDensity_apply _ hmeas]
  refine (lintegral_eq_zero_iff hp.measurable.ennreal_ofReal).mpr ?_
  filter_upwards [ae_restrict_mem hmeas] with x hx
  have hx0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.nonneg x)
  simp [hx0]

/-- The Kullback–Leibler divergence `D(p ‖ q) = ∫ p(x) log(p(x) / q(x)) dμ(x)` between densities
`p` and `q` with respect to `μ`. -/
def densityKL (μ : Measure α) (p q : α → ℝ) : ℝ :=
  ∫ x, p x * Real.log (p x / q x) ∂μ

/-- Unfolding lemma for `densityKL`. -/
lemma densityKL_def (μ : Measure α) (p q : α → ℝ) :
    densityKL μ p q = ∫ x, p x * Real.log (p x / q x) ∂μ := by rfl

/-- The KL divergence of any function `p` with itself vanishes. -/
@[simp, grind =] theorem densityKL_self (μ : Measure α) (p : α → ℝ) :
    densityKL μ p p = 0 := by
  rw [densityKL_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : p x = 0
  · simp [hx]
  · simp [div_self hx]

/-- For a nonnegative density `p`, `densityKL μ p q` equals the integral restricted to
`densitySupport p = {x | 0 < p x}`. -/
theorem densityKL_eq_setIntegral_densitySupport (μ : Measure α) {p : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (q : α → ℝ) :
    densityKL μ p q = ∫ x in densitySupport p, p x * Real.log (p x / q x) ∂μ := by
  rw [densityKL_def, ← integral_indicator (measurableSet_densitySupport hp_meas)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 0 < p x
  · rw [Set.indicator_of_mem hx]
  · have hx0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp_nn x)
    rw [Set.indicator_of_notMem hx]
    dsimp only
    rw [hx0, zero_mul]

/-- **Canonical Mathlib KL-divergence bridge**: for densities `p` and `q` with respect to a
`σ`-finite reference measure `μ` such that `0 < p x → 0 < q x`, the real part of Mathlib's
canonical `InformationTheory.klDiv` between `μ.withDensity (ofReal ∘ p)` and
`μ.withDensity (ofReal ∘ q)` equals `densityKL μ p q`. -/
theorem toReal_klDiv_withDensity_eq_densityKL {μ : Measure α} [SigmaFinite μ] {p q : α → ℝ}
    (hp : IsDensityWithRespectTo μ p) (hq : IsDensityWithRespectTo μ q)
    (hsupp : ∀ x, 0 < p x → 0 < q x) :
    (InformationTheory.klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (p x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (q x))).toReal = densityKL μ p q := by
  let P := μ.withDensity fun x ↦ ENNReal.ofReal (p x)
  let Q := μ.withDensity fun x ↦ ENNReal.ofReal (q x)
  have _ : IsProbabilityMeasure P := hp.isProbabilityMeasure_withDensity
  have _ : IsProbabilityMeasure Q := hq.isProbabilityMeasure_withDensity
  have hPQ : P ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    rw [withDensity_apply _ hs] at hQs ⊢
    have hq_ae : ∀ᵐ x ∂μ.restrict s, ENNReal.ofReal (q x) = 0 :=
      (lintegral_eq_zero_iff hq.measurable.ennreal_ofReal).mp hQs
    refine (lintegral_eq_zero_iff hp.measurable.ennreal_ofReal).mpr ?_
    filter_upwards [hq_ae] with x hqx
    have hq0 : q x ≤ 0 := ENNReal.ofReal_eq_zero.mp hqx
    have hp0 : p x ≤ 0 := by
      by_contra hlt
      exact not_lt.mpr hq0 (hsupp x (not_le.mp hlt))
    exact ENNReal.ofReal_eq_zero.mpr hp0
  have hP_rn : P.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (p x) :=
    Measure.rnDeriv_withDensity μ hp.measurable.ennreal_ofReal
  have hQ_rn : Q.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (q x) :=
    Measure.rnDeriv_withDensity μ hq.measurable.ennreal_ofReal
  have hP_ac_μ : P ≪ μ := withDensity_absolutelyContinuous μ _
  have hmul : (P.rnDeriv Q) * (Q.rnDeriv μ) =ᵐ[μ] P.rnDeriv μ :=
    Measure.rnDeriv_mul_rnDeriv hPQ
  have hrn_ae : ∀ᵐ x ∂P, P.rnDeriv Q x = ENNReal.ofReal (p x / q x) := by
    filter_upwards [hP_ac_μ.ae_eq hP_rn, hP_ac_μ.ae_eq hQ_rn, hP_ac_μ.ae_eq hmul,
      hp.ae_mem_densitySupport] with x hxP hxQ hxm hpx
    have hqx : 0 < q x := hsupp x hpx
    have hq_ne0 : ENNReal.ofReal (q x) ≠ 0 := (ENNReal.ofReal_pos.mpr hqx).ne'
    have hq_top : ENNReal.ofReal (q x) ≠ ⊤ := ENNReal.ofReal_ne_top
    have heq : P.rnDeriv Q x * ENNReal.ofReal (q x) = ENNReal.ofReal (p x) := by
      simpa only [Pi.mul_apply, hxQ, hxP] using hxm
    have hdiv : P.rnDeriv Q x = ENNReal.ofReal (p x) / ENNReal.ofReal (q x) := by
      rw [← heq, ENNReal.mul_div_cancel_right hq_ne0 hq_top]
    rw [hdiv, ← ENNReal.ofReal_div_of_pos hqx]
  have hllr_ae : ∀ᵐ x ∂P, llr P Q x = Real.log (p x / q x) := by
    filter_upwards [hrn_ae, hp.ae_mem_densitySupport] with x hxr hpx
    have hqx : 0 < q x := hsupp x hpx
    change Real.log ((P.rnDeriv Q x).toReal) = Real.log (p x / q x)
    rw [hxr, ENNReal.toReal_ofReal (div_nonneg hpx.le hqx.le)]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hPQ (by simp),
    integral_congr_ae hllr_ae,
    integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), densityKL_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp.nonneg x), smul_eq_mul]

/-- The integrated squared error `∫ (q(x) - p(x))^2 dμ(x)` between two density functions. -/
def integratedSqError (μ : Measure α) (p q : α → ℝ) : ℝ :=
  ∫ x, (q x - p x) ^ 2 ∂μ

/-- Unfolding lemma for `integratedSqError`. -/
lemma integratedSqError_def (μ : Measure α) (p q : α → ℝ) :
    integratedSqError μ p q = ∫ x, (q x - p x) ^ 2 ∂μ := by rfl

/-- `integratedSqError` is always nonnegative. -/
theorem integratedSqError_nonneg (μ : Measure α) (p q : α → ℝ) :
    0 ≤ integratedSqError μ p q :=
  integral_nonneg fun x ↦ sq_nonneg (q x - p x)

/-- `integratedSqError μ p p` vanishes identically. -/
@[simp, grind =] theorem integratedSqError_self (μ : Measure α) (p : α → ℝ) :
    integratedSqError μ p p = 0 := by
  simp [integratedSqError_def]

end DensityFoundations

/-! ### Stochastic risk functionals and Fubini leave-one-out expectation bridge -/

section StochasticDefs

variable {Ω α : Type*}

/-- The total variance `Var_p(∑_{i = k}^n log(p(X_i) / p̂^{n,k}_{-i}(X_i)))` of the leave-one-out
log-density ratios over window `[k, n]`. -/
def totalLogRatioVariance [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → α) (p : α → ℝ)
    (pHat : ℕ → Ω → α → ℝ) (n k : ℕ) : ℝ :=
  Var[fun ω ↦ ∑ i ∈ Finset.Icc k n, Real.log (p (X i ω) / pHat i ω (X i ω)); P]

/-- Unfolding lemma for `totalLogRatioVariance`. -/
lemma totalLogRatioVariance_def [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → α) (p : α → ℝ)
    (pHat : ℕ → Ω → α → ℝ) (n k : ℕ) :
    totalLogRatioVariance P X p pHat n k =
      Var[fun ω ↦ ∑ i ∈ Finset.Icc k n, Real.log (p (X i ω) / pHat i ω (X i ω)); P] := by rfl

/-- `totalLogRatioVariance` is always nonnegative. -/
theorem totalLogRatioVariance_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → α)
    (p : α → ℝ) (pHat : ℕ → Ω → α → ℝ) (n k : ℕ) :
    0 ≤ totalLogRatioVariance P X p pHat n k :=
  variance_nonneg _ P

/-- Polynomial total log-ratio variance bound (Eq. (2), `main.tex:151–154`):
`totalLogRatioVariance P X p (pHat n k) n k ≤ C₂ * (n - k + 1)^β₂`. -/
def SatisfiesTotalVarianceRate [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → α) (p : α → ℝ)
    (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (C₂ β₂ : ℝ) (n k : ℕ) : Prop :=
  totalLogRatioVariance P X p (pHat n k) n k ≤ C₂ * ((n - k + 1 : ℕ) : ℝ) ^ β₂

/-- Unfolding lemma for `SatisfiesTotalVarianceRate`. -/
lemma satisfiesTotalVarianceRate_def [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → α)
    (p : α → ℝ) (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (C₂ β₂ : ℝ) (n k : ℕ) :
    SatisfiesTotalVarianceRate P X p pHat C₂ β₂ n k =
      (totalLogRatioVariance P X p (pHat n k) n k ≤ C₂ * ((n - k + 1 : ℕ) : ℝ) ^ β₂) := by rfl

/-- Bounded density hypothesis (Eq. (4), `main.tex:168–170`) from Lemma II.1:
`0 < ζ_low ≤ p(x), p̂(ω, x) ≤ ζ_high` for all `x ∈ densitySupport p` and `ω`, with `p` and
`p̂(ω, ·)` probability densities supported on `densitySupport p`. -/
def SatisfiesBoundedSupportDensity [MeasurableSpace α] (μ : Measure α) (p : α → ℝ)
    (pHat : Ω → α → ℝ) (ζ_low ζ_high : ℝ) : Prop :=
  0 < ζ_low ∧ IsDensityWithRespectTo μ p ∧ (∀ ω, IsDensityWithRespectTo μ (pHat ω)) ∧
    (∀ ω, ∫ x in densitySupport p, pHat ω x ∂μ = 1) ∧
    (∀ x ∈ densitySupport p, ζ_low ≤ p x ∧ p x ≤ ζ_high) ∧
    (∀ ω, ∀ x ∈ densitySupport p, ζ_low ≤ pHat ω x ∧ pHat ω x ≤ ζ_high)

/-- Unfolding lemma for `SatisfiesBoundedSupportDensity`. -/
lemma satisfiesBoundedSupportDensity_def [MeasurableSpace α] (μ : Measure α) (p : α → ℝ)
    (pHat : Ω → α → ℝ) (ζ_low ζ_high : ℝ) :
    SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high =
      (0 < ζ_low ∧ IsDensityWithRespectTo μ p ∧ (∀ ω, IsDensityWithRespectTo μ (pHat ω)) ∧
        (∀ ω, ∫ x in densitySupport p, pHat ω x ∂μ = 1) ∧
        (∀ x ∈ densitySupport p, ζ_low ≤ p x ∧ p x ≤ ζ_high) ∧
        (∀ ω, ∀ x ∈ densitySupport p, ζ_low ≤ pHat ω x ∧ pHat ω x ≤ ζ_high)) := by rfl

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- The expected Kullback–Leibler loss `𝔼_p[D(p ‖ p̂)]` of a random density estimator
`pHat : Ω → α → ℝ`. -/
def klLoss (P : Measure Ω) (μ : Measure α) (p : α → ℝ) (pHat : Ω → α → ℝ) : ℝ :=
  ∫ ω, densityKL μ p (pHat ω) ∂P

/-- Unfolding lemma for `klLoss`. -/
lemma klLoss_def (P : Measure Ω) (μ : Measure α) (p : α → ℝ) (pHat : Ω → α → ℝ) :
    klLoss P μ p pHat = ∫ ω, densityKL μ p (pHat ω) ∂P := by rfl

/-- The Mean-Integrated Squared Error `MISE(p, p̂) = 𝔼_p[∫ (p̂(x) - p(x))^2 dμ(x)]` of a random
density estimator `pHat : Ω → α → ℝ`. -/
def mise (P : Measure Ω) (μ : Measure α) (p : α → ℝ) (pHat : Ω → α → ℝ) : ℝ :=
  ∫ ω, integratedSqError μ p (pHat ω) ∂P

/-- Unfolding lemma for `mise`. -/
lemma mise_def (P : Measure Ω) (μ : Measure α) (p : α → ℝ) (pHat : Ω → α → ℝ) :
    mise P μ p pHat = ∫ ω, integratedSqError μ p (pHat ω) ∂P := by rfl

/-- `mise` is always nonnegative. -/
theorem mise_nonneg (P : Measure Ω) (μ : Measure α) (p : α → ℝ) (pHat : Ω → α → ℝ) :
    0 ≤ mise P μ p pHat :=
  integral_nonneg fun ω ↦ integratedSqError_nonneg μ p (pHat ω)

/-- Polynomial KL-loss decay condition (Eq. (1), `main.tex:139–142`):
`klLoss P μ p (pHat n k i) ≤ C₁ / (n - k)^β₁`. -/
def SatisfiesKLLossRate (P : Measure Ω) (μ : Measure α) (p : α → ℝ)
    (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (C₁ β₁ : ℝ) (n k : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc k n, klLoss P μ p (pHat n k i) ≤ C₁ / ((n - k : ℕ) : ℝ) ^ β₁

/-- Unfolding lemma for `SatisfiesKLLossRate`. -/
lemma satisfiesKLLossRate_def (P : Measure Ω) (μ : Measure α) (p : α → ℝ)
    (pHat : ℕ → ℕ → ℕ → Ω → α → ℝ) (C₁ β₁ : ℝ) (n k : ℕ) :
    SatisfiesKLLossRate P μ p pHat C₁ β₁ n k =
      (∀ i ∈ Finset.Icc k n, klLoss P μ p (pHat n k i) ≤ C₁ / ((n - k : ℕ) : ℝ) ^ β₁) := by rfl

/-- **Fubini / leave-one-out expectation bridge**: if `Y : Ω → Γ` (representing the leave-one-out
sample `X^{n,k}_{-i}`) and `X : Ω → α` are independent under `P`, and `X` has density `p` with
respect to a measure `μ`, then for any jointly integrable function `g : Γ × α → ℝ`,
`∫ ω, g (Y ω, X ω) ∂P = ∫ ω, (∫ x, p x * g (Y ω, x) ∂μ) ∂P`. -/
theorem integral_comp_indepFun_withDensity {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {Y : Ω → Γ} {X : Ω → α}
    (hY : Measurable Y) (hX : Measurable X) (hindep : IndepFun Y X P) {p : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hX_law : P.map X = μ.withDensity fun x ↦ ENNReal.ofReal (p x)) {g : Γ × α → ℝ}
    (hg_meas : StronglyMeasurable g)
    (hg_int : Integrable (fun ω ↦ g (Y ω, X ω)) P) :
    ∫ ω, g (Y ω, X ω) ∂P = ∫ ω, (∫ x, p x * g (Y ω, x) ∂μ) ∂P := by
  have hYX : Measurable fun ω ↦ (Y ω, X ω) := hY.prodMk hX
  have hmap_prod : P.map (fun ω ↦ (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).mp hindep
  have _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by simp [Measure.map_apply hY MeasurableSet.univ]⟩
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by simp [Measure.map_apply hX MeasurableSet.univ]⟩
  have hg_prod_int : Integrable g ((P.map Y).prod (P.map X)) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hYX.aemeasurable).mpr hg_int
  have hslice_meas : AEStronglyMeasurable (fun y ↦ ∫ x, g (y, x) ∂(P.map X)) (P.map Y) :=
    hg_meas.aestronglyMeasurable.integral_prod_right'
  have hslice_eq (y : Γ) : ∫ x, g (y, x) ∂(P.map X) = ∫ x, p x * g (y, x) ∂μ := by
    rw [hX_law, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul]
  calc ∫ ω, g (Y ω, X ω) ∂P
      = ∫ z, g z ∂(P.map (fun ω ↦ (Y ω, X ω))) :=
        (integral_map hYX.aemeasurable hg_meas.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂((P.map Y).prod (P.map X)) := by rw [hmap_prod]
    _ = ∫ y, (∫ x, g (y, x) ∂(P.map X)) ∂(P.map Y) := integral_prod g hg_prod_int
    _ = ∫ ω, (∫ x, g (Y ω, x) ∂(P.map X)) ∂P :=
        integral_map hY.aemeasurable hslice_meas
    _ = ∫ ω, (∫ x, p x * g (Y ω, x) ∂μ) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ hslice_eq (Y ω))

/-- **Leave-one-out expected log-likelihood ratio identity** (lines 187–188 and 600 of
`arXiv:2211.00223v2`): if `p̂(ω, x) = Φ(Y(ω), x)` where `Y` is independent of `X_i` and `X_i` has
density `p` with respect to `μ`, then
`𝔼_p[log(p(X_i) / p̂(X_i))] = klLoss P μ p p̂`. -/
theorem integral_log_ratio_eq_klLoss {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {Y : Ω → Γ} {X : Ω → α}
    (hY : Measurable Y) (hX : Measurable X) (hindep : IndepFun Y X P) {p : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hX_law : P.map X = μ.withDensity fun x ↦ ENNReal.ofReal (p x)) {Φ : Γ → α → ℝ}
    (hΦ_meas : Measurable (Function.uncurry Φ))
    (hint : Integrable (fun ω ↦ Real.log (p (X ω) / Φ (Y ω) (X ω))) P) :
    ∫ ω, Real.log (p (X ω) / Φ (Y ω) (X ω)) ∂P = klLoss P μ p (fun ω x ↦ Φ (Y ω) x) := by
  let g : Γ × α → ℝ := fun z ↦ Real.log (p z.2 / Φ z.1 z.2)
  have hg_meas : StronglyMeasurable g :=
    (Real.measurable_log.comp ((hp_meas.comp measurable_snd).div hΦ_meas)).stronglyMeasurable
  exact integral_comp_indepFun_withDensity hY hX hindep hp_meas hp_nn hX_law hg_meas hint

end StochasticDefs

/-! ### Leave-one-out Kernel Density Estimator -/

section LooKDE

/-- The leave-one-out kernel density estimator (Eq. (6), `main.tex:211–214` of
`arXiv:2211.00223v2`):
`p̂^{n,k}_{-i}(x)(y) = ((n - k) * h)⁻¹ * ∑_{j ∈ Icc k n \ {i}} K((y - x_j) / h)`. -/
def looKDE (K : ℝ → ℝ) (h : ℝ) (n k i : ℕ) (x : ℕ → ℝ) (y : ℝ) : ℝ :=
  (((n - k : ℕ) : ℝ) * h)⁻¹ *
    ∑ j ∈ (Finset.Icc k n).erase i, K ((y - x j) / h)

/-- Unfolding lemma for `looKDE`. -/
lemma looKDE_def (K : ℝ → ℝ) (h : ℝ) (n k i : ℕ) (x : ℕ → ℝ) (y : ℝ) :
    looKDE K h n k i x y =
      (((n - k : ℕ) : ℝ) * h)⁻¹ *
        ∑ j ∈ (Finset.Icc k n).erase i, K ((y - x j) / h) := by rfl

/-- Representation of `looKDE` in terms of `ProbabilityTheory.scaledKernel K h`. -/
theorem looKDE_eq_inv_mul_sum_scaledKernel (K : ℝ → ℝ) (h : ℝ) (n k i : ℕ) (x : ℕ → ℝ) (y : ℝ) :
    looKDE K h n k i x y =
      ((n - k : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ (Finset.Icc k n).erase i, ProbabilityTheory.scaledKernel K h (y - x j) := by
  simp only [looKDE_def, ProbabilityTheory.scaledKernel_apply, ← Finset.mul_sum, mul_inv_rev]
  ring

/-- **Canonical Parzen–Rosenblatt KDE bridge**: for `k ≤ i ≤ n`, `looKDE` equals
`ProbabilityTheory.parzenRosenblattKDE` evaluated on `(Finset.Icc k n).erase i`. -/
theorem looKDE_eq_parzenRosenblattKDE (K : ℝ → ℝ) (h : ℝ) {n k i : ℕ}
    (hki : k ≤ i) (hin : i ≤ n) (x : ℕ → ℝ) (y : ℝ) :
    looKDE K h n k i x y =
      ProbabilityTheory.parzenRosenblattKDE K h
        (fun j : ((Finset.Icc k n).erase i) ↦ x j.1) y := by
  rw [looKDE_eq_inv_mul_sum_scaledKernel, ProbabilityTheory.parzenRosenblattKDE_apply,
    Fintype.card_coe]
  have hmem : i ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨hki, hin⟩
  have hcard : ((Finset.Icc k n).erase i).card = n - k := by
    rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]; omega
  rw [hcard, Finset.sum_coe_sort ((Finset.Icc k n).erase i)
    (fun j ↦ ProbabilityTheory.scaledKernel K h (y - x j))]

/-- For `K ≥ 0` and `h > 0`, `looKDE K h n k i x y` is everywhere nonnegative. -/
theorem looKDE_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u) {h : ℝ} (hh : 0 ≤ h)
    (n k i : ℕ) (x : ℕ → ℝ) (y : ℝ) :
    0 ≤ looKDE K h n k i x y := by
  rw [looKDE_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hh))
    (Finset.sum_nonneg fun j _ ↦ hK ((y - x j) / h))

/-- Spatial Borel measurability of `looKDE K h n k i x` for measurable `K`. -/
theorem measurable_looKDE {K : ℝ → ℝ} (hK : Measurable K) (h : ℝ) (n k i : ℕ) (x : ℕ → ℝ) :
    Measurable (looKDE K h n k i x) := by
  unfold looKDE
  exact measurable_const.mul <| Finset.measurable_sum _ fun j _ ↦
    hK.comp ((measurable_id.sub measurable_const).div_const h)

/-- For any Lebesgue integrable kernel `K` and `h > 0`, `looKDE K h n k i x` is Lebesgue
integrable on `ℝ`. -/
theorem integrable_looKDE {K : ℝ → ℝ} (hK : Integrable K volume) {h : ℝ} (hh : 0 < h)
    (n k i : ℕ) (x : ℕ → ℝ) :
    Integrable (looKDE K h n k i x) volume := by
  have hfun : looKDE K h n k i x = fun y ↦
      ((n - k : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ (Finset.Icc k n).erase i, ProbabilityTheory.scaledKernel K h (y - x j) :=
    funext (looKDE_eq_inv_mul_sum_scaledKernel K h n k i x)
  rw [hfun]
  exact (integrable_finsetSum _ fun j _ ↦
    (ProbabilityTheory.integrable_scaledKernel hK hh).comp_sub_right (x j)).const_mul _

/-- For `k ≤ i ≤ n` with `k < n`, any integrable kernel `K`, and `h > 0`,
`∫ y, looKDE K h n k i x y = ∫ u, K u`. -/
theorem integral_looKDE {K : ℝ → ℝ} (hK : Integrable K volume) {h : ℝ} (hh : 0 < h)
    {n k i : ℕ} (hki : k ≤ i) (hin : i ≤ n) (hkn : k < n) (x : ℕ → ℝ) :
    ∫ y, looKDE K h n k i x y = ∫ u, K u := by
  have hfun : looKDE K h n k i x = fun y ↦
      ((n - k : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ (Finset.Icc k n).erase i, ProbabilityTheory.scaledKernel K h (y - x j) :=
    funext (looKDE_eq_inv_mul_sum_scaledKernel K h n k i x)
  rw [hfun, integral_const_mul, integral_finsetSum _ fun j _ ↦
    (ProbabilityTheory.integrable_scaledKernel hK hh).comp_sub_right (x j)]
  have hterm : ∀ j ∈ (Finset.Icc k n).erase i,
      ∫ y, ProbabilityTheory.scaledKernel K h (y - x j) = ∫ u, K u := fun j _ ↦
    (integral_sub_right_eq_self (ProbabilityTheory.scaledKernel K h) (x j)).trans
      (ProbabilityTheory.integral_scaledKernel K hh)
  have hmem : i ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨hki, hin⟩
  have hcard : ((Finset.Icc k n).erase i).card = n - k := by
    rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]; omega
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul,
    inv_mul_cancel_left₀ hnk_ne]

/-- If `K` is a probability density kernel (`ProbabilityTheory.IsDensityKernel K`), `h > 0`, and
`k ≤ i ≤ n` with `k < n`, then `looKDE K h n k i x` integrates to `1` over `ℝ`. -/
theorem integral_looKDE_eq_one {K : ℝ → ℝ} (hK : ProbabilityTheory.IsDensityKernel K)
    {h : ℝ} (hh : 0 < h) {n k i : ℕ} (hki : k ≤ i) (hin : i ≤ n) (hkn : k < n) (x : ℕ → ℝ) :
    ∫ y, looKDE K h n k i x y = 1 :=
  (integral_looKDE hK.integrable hh hki hin hkn x).trans hK.integral_eq_one

/-- For a measurable probability density kernel `K`, `h > 0`, and `k ≤ i ≤ n` with `k < n`,
`looKDE K h n k i x` is a probability density with respect to Lebesgue measure on `ℝ`. -/
theorem isDensityWithRespectTo_looKDE {K : ℝ → ℝ} (hK_meas : Measurable K)
    (hK : ProbabilityTheory.IsDensityKernel K) {h : ℝ} (hh : 0 < h)
    {n k i : ℕ} (hki : k ≤ i) (hin : i ≤ n) (hkn : k < n) (x : ℕ → ℝ) :
    IsDensityWithRespectTo volume (looKDE K h n k i x) :=
  ⟨measurable_looKDE hK_meas h n k i x, looKDE_nonneg hK.nonneg hh.le n k i x,
    integral_looKDE_eq_one hK hh hki hin hkn x⟩

/-- **Leave-one-out coordinate invariance**: `looKDE K h n k i x` depends only on the coordinates
`x j` for `j ∈ Icc k n \ {i}`, and in particular is invariant under arbitrary modifications of the
left-out coordinate `x i`. -/
theorem looKDE_eq_of_eqOn_erase (K : ℝ → ℝ) (h : ℝ) (n k i : ℕ) {x x' : ℕ → ℝ}
    (heq : ∀ j ∈ (Finset.Icc k n).erase i, x j = x' j) (y : ℝ) :
    looKDE K h n k i x y = looKDE K h n k i x' y := by
  simp only [looKDE_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [heq j hj]

/-- Updating the left-out observation `x i` leaves `looKDE K h n k i x` unchanged. -/
@[simp, grind =] theorem looKDE_update_self (K : ℝ → ℝ) (h : ℝ) (n k i : ℕ)
    (x : ℕ → ℝ) (v y : ℝ) :
    looKDE K h n k i (Function.update x i v) y = looKDE K h n k i x y :=
  looKDE_eq_of_eqOn_erase K h n k i
    (fun _ hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) v x) y

end LooKDE

end Papers.arxiv_2211_00223
