module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2206_12011.CycleExpectation
public import Papers.arxiv_2206_12011.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Unconditional Converse and Ingster–Suslina Method

This module formalizes the Bayes mixture likelihood ratio, the Bayes-optimal detection test and
total-variation risk identity, the general Ingster–Suslina second-moment reduction, the truncated
likelihood risk inequality, and the unconditional second-moment converse bound for correlated
Gaussian database detection under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_12011.bayesMixtureMeasure` and
  `Papers.arxiv_2206_12011.bayesLikelihoodRatio`: mixture alternate measure
  `\mathbb{P}_1 = \mathbb{E}_{\sigma \sim \pi}[\mathbb{P}_{1|\sigma}]` and its Radon–Nikodym
  likelihood ratio `L = \mathbb{E}_{\sigma \sim \pi}[L_\sigma]` with respect to `nullMeasure d n`.
* `Papers.arxiv_2206_12011.bayesOptimalTest`,
  `Papers.arxiv_2206_12011.one_sub_minimaxBayesDetectionRisk_eq`, and
  `Papers.arxiv_2206_12011.one_sub_minimaxBayesDetectionRisk_eq_half_tvDist`: exact Bayes
  detection risk identity `1 - R^*_\pi = \frac{1}{2} \mathbb{E}_0 |L - 1|`.
* `Papers.arxiv_2206_12011.one_sub_minimaxBayesDetectionRisk_ne_integral_abs_for_counterexample`:
  explicit verification at `d = 1`, `n = 1`, `ρ = 1 / 2` that omitting the `1 / 2` factor in
  `1 - R^*_\pi = \mathbb{E}_0 |L - 1|` fails.
* `Papers.arxiv_2206_12011.integral_weighted_sum_sq_eq`,
  `Papers.arxiv_2206_12011.ingster_suslina_eq`, and
  `Papers.arxiv_2206_12011.ingster_suslina_weighted_eq`: general and likelihood-ratio
  Ingster–Suslina second-moment identities (`lemma: ingster-suslina`).
* `Papers.arxiv_2206_12011.one_sub_minimaxDetectionRisk_le_truncated` and
  `Papers.arxiv_2206_12011.integral_truncatedLikelihood_eq`: truncated-likelihood risk bound and
  first-moment Fubini identity.
* `Papers.arxiv_2206_12011.integral_bayesLikelihoodRatio_sq_uniform_le`,
  `Papers.arxiv_2206_12011.unconditional_detection_converse`, and
  `Papers.arxiv_2206_12011.unconditional_detection_converse_tendsto`: unconditional
  second-moment bound `1 - \sqrt{(1 - \rho^2)^{-dn} - 1} \le R^*` and asymptotic converse
  `R^* \to 1` whenever `d * n * \rho^2 \to 0` (`lemma: converse-unconditional`).

## Source correspondence

* `5-Converse.tex`:
  - Equation `eq: risklower`: `one_sub_minimaxBayesDetectionRisk_eq`,
    `minimaxDetectionRisk_ge_one_sub_half_sqrt_second_moment`,
    `minimaxDetectionRisk_ge_one_sub_sqrt_second_moment`.
  - `lemma: ingster-suslina`: `integral_weighted_sum_sq_eq`, `ingster_suslina_eq`,
    `ingster_suslina_integral_eq`.
  - `lemma: converse-unconditional`: `unconditional_detection_converse_sharp`,
    `unconditional_detection_converse`, `unconditional_detection_converse_tendsto`.
  - Equation `eq: risk-truncated`: `one_sub_minimaxDetectionRisk_le_truncated`,
    `integral_truncatedLikelihood_eq`.
* `app-Converse.tex` (Section A.3):
  - `app: unconditional-converse`: `integral_likelihoodRatio_mul_null`,
    `integral_bayesLikelihoodRatio_sq_uniform_eq`, `integral_bayesLikelihoodRatio_sq_uniform_le`.

## Formalization Notes

In `5-Converse.tex`, lines 7 and 33 omit the `1 / 2` factor in
the total-variation identity `1 - R^*_\pi = \frac{1}{2} \mathbb{E}_0 |L - 1|`, writing
`1 - R^*_\pi = \mathbb{E}_0 |L - 1|`. Both the exact identity with `1 / 2` and a counterexample
(`d = 1`, `n = 1`, `ρ = 1 / 2`) to the unhalved equality are formalized here; the resulting
Cauchy–Schwarz upper bounds in `eq: risklower` and `eq: risk-truncated` still hold because
`1 / 2 \le 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2206_12011

open scoped Papers.arxiv_2206_12011

/-! ### 1. Bayes Mixture Measure, Likelihood Ratio, and Total Variation Risk Identity -/

section BayesMixtureAndRisk

/-- Uniform prior distribution on `Equiv.Perm (Fin n)` induced by
`Equiv.Perm.uniformMeasure (Fin n)`. -/
def uniformPermPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  (Equiv.Perm.uniformMeasure (Fin n)).toPMF

/-- Defining formula for `uniformPermPMF`. -/
theorem uniformPermPMF_def (n : ℕ) :
    uniformPermPMF n = (Equiv.Perm.uniformMeasure (Fin n)).toPMF := (rfl)

/-- Pointwise evaluation of `uniformPermPMF`. -/
@[simp, grind =]
theorem uniformPermPMF_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    uniformPermPMF n σ = (n.factorial : ℝ≥0∞)⁻¹ := by
  rw [uniformPermPMF_def, Measure.toPMF_apply, Equiv.Perm.uniformMeasure_singleton,
    Fintype.card_fin]

/-- The measure associated with `uniformPermPMF n` is `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem uniformPermPMF_toMeasure (n : ℕ) :
    (uniformPermPMF n).toMeasure = Equiv.Perm.uniformMeasure (Fin n) := by
  rw [uniformPermPMF_def, Measure.toPMF_toMeasure]

/-- Mixture alternate measure `\mathbb{P}_1 = \mathbb{E}_{\sigma \sim \pi}[\mathbb{P}_{1|\sigma}]`
on `DatabasePair d n`. -/
def bayesMixtureMeasure (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    Measure (DatabasePair d n) :=
  Measure.sum fun σ => π σ • altMeasure d n ρ σ

/-- Defining formula for `bayesMixtureMeasure`. -/
theorem bayesMixtureMeasure_def (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    bayesMixtureMeasure d n ρ π = Measure.sum fun σ => π σ • altMeasure d n ρ σ := (rfl)

/-- Evaluation of `bayesMixtureMeasure` on a measurable set. -/
theorem bayesMixtureMeasure_apply (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    {s : Set (DatabasePair d n)} (hs : MeasurableSet s) :
    bayesMixtureMeasure d n ρ π s = ∑ σ : Equiv.Perm (Fin n), π σ * altMeasure d n ρ σ s := by
  rw [bayesMixtureMeasure_def, Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [smul_eq_mul]

/-- `bayesMixtureMeasure d n ρ π` is a probability measure. -/
instance instIsProbabilityMeasureBayesMixtureMeasure (d n : ℕ) (ρ : ℝ)
    (π : PMF (Equiv.Perm (Fin n))) : IsProbabilityMeasure (bayesMixtureMeasure d n ρ π) where
  measure_univ := by
    rw [bayesMixtureMeasure_apply d n ρ π MeasurableSet.univ]
    simp_rw [measure_univ, mul_one]
    simpa [tsum_fintype] using π.tsum_coe

/-- Bayes mixture likelihood ratio `L(p) = \sum_{\sigma \in S_n} \pi(\sigma) L_\sigma(p)`
with respect to `nullMeasure d n`. -/
def bayesLikelihoodRatio (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (p : DatabasePair d n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * likelihoodRatio d n ρ σ p

/-- Defining formula for `bayesLikelihoodRatio`. -/
theorem bayesLikelihoodRatio_def (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    bayesLikelihoodRatio d n ρ π =
      fun p => ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * likelihoodRatio d n ρ σ p := (rfl)

/-- Pointwise evaluation of `bayesLikelihoodRatio`. -/
@[simp, grind =]
theorem bayesLikelihoodRatio_apply (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (p : DatabasePair d n) :
    bayesLikelihoodRatio d n ρ π p =
      ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * likelihoodRatio d n ρ σ p := (rfl)

private lemma sum_pmf_toReal_eq_one {ι : Type*} [Fintype ι] (π : PMF ι) :
    ∑ σ : ι, (π σ).toReal = 1 := by
  have hpi : ∑ σ : ι, π σ = 1 := by simpa [tsum_fintype] using π.tsum_coe
  rw [← ENNReal.toReal_sum (fun σ _ => π.apply_ne_top σ), hpi, ENNReal.toReal_one]

/-- Nonnegativity of `bayesLikelihoodRatio`. -/
theorem bayesLikelihoodRatio_nonneg (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (p : DatabasePair d n) : 0 ≤ bayesLikelihoodRatio d n ρ π p := by
  rw [bayesLikelihoodRatio_apply]
  exact Finset.sum_nonneg fun σ _ =>
    mul_nonneg ENNReal.toReal_nonneg (likelihoodRatio_nonneg d n ρ σ p)

/-- Positivity of `bayesLikelihoodRatio` for `|ρ| < 1`. -/
theorem bayesLikelihoodRatio_pos (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (p : DatabasePair d n) :
    0 < bayesLikelihoodRatio d n ρ π p := by
  rw [bayesLikelihoodRatio_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin n), (π σ).toReal = 1 := sum_pmf_toReal_eq_one π
  have hex : ∃ σ : Equiv.Perm (Fin n), 0 < (π σ).toReal := by
    by_contra h
    push Not at h
    have hzero : ∑ σ : Equiv.Perm (Fin n), (π σ).toReal = 0 :=
      Finset.sum_eq_zero fun σ _ => le_antisymm (h σ) ENNReal.toReal_nonneg
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hex
  refine lt_of_lt_of_le (mul_pos hσ₀ (likelihoodRatio_pos d n hρ σ₀ p)) ?_
  exact Finset.single_le_sum (f := fun σ => (π σ).toReal * likelihoodRatio d n ρ σ p)
    (fun σ _ => mul_nonneg ENNReal.toReal_nonneg (likelihoodRatio_nonneg d n ρ σ p))
    (Finset.mem_univ σ₀)

/-- Measurability of `bayesLikelihoodRatio d n ρ π`. -/
@[fun_prop]
theorem measurable_bayesLikelihoodRatio (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    Measurable (bayesLikelihoodRatio d n ρ π) := by
  rw [bayesLikelihoodRatio_def]
  fun_prop

/-- `bayesLikelihoodRatio d n ρ π` is integrable under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integrable_bayesLikelihoodRatio_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    Integrable (bayesLikelihoodRatio d n ρ π) (nullMeasure d n) := by
  rw [bayesLikelihoodRatio_def]
  exact integrable_finsetSum Finset.univ fun σ _ =>
    (integrable_likelihoodRatio_null d n hρ σ).const_mul _

/-- The Bayes likelihood ratio has expectation `1` under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integral_bayesLikelihoodRatio_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    ∫ p, bayesLikelihoodRatio d n ρ π p ∂(nullMeasure d n) = 1 := by
  simp_rw [bayesLikelihoodRatio_apply]
  rw [integral_finsetSum Finset.univ fun σ _ =>
    (integrable_likelihoodRatio_null d n hρ σ).const_mul _]
  simp_rw [integral_const_mul, integral_likelihoodRatio_null d n hρ, mul_one]
  exact sum_pmf_toReal_eq_one π

/-- Radon–Nikodym representation of `bayesMixtureMeasure d n ρ π` with respect to
`nullMeasure d n` for `|ρ| < 1`. -/
theorem bayesMixtureMeasure_eq_withDensity (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    bayesMixtureMeasure d n ρ π =
      (nullMeasure d n).withDensity
        (fun p => ENNReal.ofReal (bayesLikelihoodRatio d n ρ π p)) := by
  ext s hs
  rw [bayesMixtureMeasure_apply d n ρ π hs, withDensity_apply _ hs]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      π σ * altMeasure d n ρ σ s =
        ∫⁻ p in s, ENNReal.ofReal ((π σ).toReal * likelihoodRatio d n ρ σ p)
          ∂(nullMeasure d n) := by
    intro σ
    rw [altMeasure_eq_withDensity d n hρ σ, withDensity_apply _ hs,
      ← lintegral_const_mul _ (measurable_likelihoodRatio d n ρ σ).ennreal_ofReal]
    refine setLIntegral_congr_fun hs fun p _ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (π.apply_ne_top σ)]
  simp_rw [hterm]
  rw [← lintegral_finsetSum Finset.univ fun σ _ =>
    ((measurable_likelihoodRatio d n ρ σ).const_mul _).ennreal_ofReal]
  refine setLIntegral_congr_fun hs fun p _ => ?_
  rw [bayesLikelihoodRatio_apply,
    ENNReal.ofReal_sum_of_nonneg fun σ _ =>
      mul_nonneg ENNReal.toReal_nonneg (likelihoodRatio_nonneg d n ρ σ p)]

/-- Bochner integral change-of-variables formula against `bayesMixtureMeasure d n ρ π` for
`|ρ| < 1`. -/
theorem integral_mul_bayesLikelihoodRatio_eq {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (g : DatabasePair d n → ℝ) :
    ∫ p, g p ∂(bayesMixtureMeasure d n ρ π) =
      ∫ p, bayesLikelihoodRatio d n ρ π p * g p ∂(nullMeasure d n) := by
  rw [bayesMixtureMeasure_eq_withDensity d n hρ π,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_bayesLikelihoodRatio d n ρ π).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (bayesLikelihoodRatio_nonneg d n ρ π p), smul_eq_mul]

/-- Total variation distance (Mathlib convention, in `[0, 2]`) between `bayesMixtureMeasure` and
`nullMeasure` equals `\mathbb{E}_0 |L - 1|` for `|ρ| < 1`. -/
theorem tvDist_bayesMixtureMeasure_null_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    tvDist (bayesMixtureMeasure d n ρ π) (nullMeasure d n) =
      ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) := by
  rw [bayesMixtureMeasure_eq_withDensity d n hρ π]
  have hint_real := integrable_bayesLikelihoodRatio_null d n hρ π
  have hint_enn : Integrable (fun p => ENNReal.ofReal (bayesLikelihoodRatio d n ρ π p))
      (nullMeasure d n) := by
    refine ⟨(measurable_bayesLikelihoodRatio d n ρ π).ennreal_ofReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hnorm : (fun p => ‖ENNReal.ofReal (bayesLikelihoodRatio d n ρ π p)‖ₑ) =
        fun p => ENNReal.ofReal (bayesLikelihoodRatio d n ρ π p) := rfl
    rw [hnorm, ← ofReal_integral_eq_lintegral_ofReal hint_real
      (.of_forall fun p => bayesLikelihoodRatio_nonneg d n ρ π p)]
    exact ENNReal.ofReal_lt_top
  rw [tvDist_withDensity_self_eq_integral hint_enn]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (bayesLikelihoodRatio_nonneg d n ρ π p), abs_sub_comm]

/-- Bayes detection risk expressed directly using `bayesMixtureMeasure`. -/
theorem bayesDetectionRisk_eq_mixture {d n : ℕ} (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    {φ : DetectionTest d n} (hφ : Measurable φ) :
    bayesDetectionRisk ρ π φ =
      falseAlarmProb φ + (bayesMixtureMeasure d n ρ π).real {p | φ p = false} := by
  have hs : MeasurableSet {p : DatabasePair d n | φ p = false} :=
    hφ (measurableSet_singleton false)
  rw [bayesDetectionRisk_def]
  congr 1
  simp_rw [missedDetectionProb_def, Measure.real]
  rw [bayesMixtureMeasure_apply d n ρ π hs, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ENNReal.toReal_mul]
  · intro σ _
    exact ENNReal.mul_ne_top (π.apply_ne_top σ) (measure_ne_top _ _)

/-- Integral representation of `bayesDetectionRisk` under `nullMeasure d n` for `|ρ| < 1`. -/
theorem bayesDetectionRisk_eq_integral {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) {φ : DetectionTest d n} (hφ : Measurable φ) :
    bayesDetectionRisk ρ π φ =
      ∫ p, (if φ p = true then (1 : ℝ) else bayesLikelihoodRatio d n ρ π p)
        ∂(nullMeasure d n) := by
  have hs : MeasurableSet {p : DatabasePair d n | φ p = true} :=
    hφ (measurableSet_singleton true)
  have hcompl : {p : DatabasePair d n | φ p = false} = {p | φ p = true}ᶜ := by
    ext p
    cases φ p <;> simp
  rw [bayesDetectionRisk_eq_mixture ρ π hφ, falseAlarmProb_def, hcompl,
    ← integral_indicator_one hs, ← integral_indicator_one hs.compl,
    integral_mul_bayesLikelihoodRatio_eq hρ π]
  let f1 : DatabasePair d n → ℝ := fun p => {p | φ p = true}.indicator (fun _ => (1 : ℝ)) p
  let f2 : DatabasePair d n → ℝ :=
    fun p => bayesLikelihoodRatio d n ρ π p * {p | φ p = true}ᶜ.indicator (fun _ => (1 : ℝ)) p
  have hint1 : Integrable f1 (nullMeasure d n) := (integrable_const (1 : ℝ)).indicator hs
  have hint2 : Integrable f2 (nullMeasure d n) := by
    have heq : f2 = {p | φ p = true}ᶜ.indicator (bayesLikelihoodRatio d n ρ π) := by
      ext p
      by_cases hp : p ∈ {p | φ p = true}ᶜ <;> simp [f2, hp]
    rw [heq]
    exact (integrable_bayesLikelihoodRatio_null d n hρ π).indicator hs.compl
  change ∫ p, f1 p ∂(nullMeasure d n) + ∫ p, f2 p ∂(nullMeasure d n) = _
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae (.of_forall fun p => ?_)
  by_cases hp : φ p = true
  · have hp' : p ∈ {p | φ p = true} := hp
    simp [f1, f2, hp, hp']
  · have hp' : p ∉ {p | φ p = true} := hp
    simp [f1, f2, hp, hp']

private lemma integrable_abs_bayesLikelihoodRatio_sub_one (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    Integrable (fun p => |bayesLikelihoodRatio d n ρ π p - 1|) (nullMeasure d n) :=
  ((integrable_bayesLikelihoodRatio_null d n hρ π).sub (integrable_const 1)).abs

private lemma min_one_eq_half_add_sub_abs (x : ℝ) :
    min 1 x = (1 + x - |x - 1|) / 2 := by
  by_cases hx : 1 ≤ x
  · rw [min_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hx)]
    ring
  · have hlt : x < 1 := lt_of_not_ge hx
    rw [min_eq_right hlt.le, abs_of_neg (sub_neg.mpr hlt)]
    ring

private lemma integral_min_one_bayesLikelihoodRatio_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    ∫ p, min 1 (bayesLikelihoodRatio d n ρ π p) ∂(nullMeasure d n) =
      1 - (1 / 2 : ℝ) * ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) := by
  have h1 : Integrable (fun _ : DatabasePair d n => (1 : ℝ)) (nullMeasure d n) :=
    integrable_const 1
  have hL := integrable_bayesLikelihoodRatio_null d n hρ π
  have h1L : Integrable (fun p => 1 + bayesLikelihoodRatio d n ρ π p) (nullMeasure d n) :=
    h1.add hL
  have habs := integrable_abs_bayesLikelihoodRatio_sub_one d n hρ π
  simp_rw [min_one_eq_half_add_sub_abs, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
  rw [integral_const_mul, integral_sub h1L habs, integral_add h1 hL,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_bayesLikelihoodRatio_null d n hρ π]
  ring

private lemma integrable_min_one_bayesLikelihoodRatio (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    Integrable (fun p => min 1 (bayesLikelihoodRatio d n ρ π p)) (nullMeasure d n) := by
  simp_rw [min_one_eq_half_add_sub_abs, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
  exact (((integrable_const (1 : ℝ)).add (integrable_bayesLikelihoodRatio_null d n hρ π)).sub
    (integrable_abs_bayesLikelihoodRatio_sub_one d n hρ π)).const_mul _

/-- Every measurable detection test has Bayes risk at least
`1 - (1 / 2) * \mathbb{E}_0 |L - 1|`. -/
theorem one_sub_half_integral_abs_le_bayesDetectionRisk {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) {φ : DetectionTest d n} (hφ : Measurable φ) :
    1 - (1 / 2 : ℝ) * ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) ≤
      bayesDetectionRisk ρ π φ := by
  rw [← integral_min_one_bayesLikelihoodRatio_eq d n hρ π,
    bayesDetectionRisk_eq_integral hρ π hφ]
  have hint_rhs : Integrable
      (fun p => if φ p = true then (1 : ℝ) else bayesLikelihoodRatio d n ρ π p)
      (nullMeasure d n) := by
    have hs : MeasurableSet {p : DatabasePair d n | φ p = true} :=
      hφ (measurableSet_singleton true)
    have heq : (fun p => if φ p = true then (1 : ℝ) else bayesLikelihoodRatio d n ρ π p) =
        fun p => {p | φ p = true}.indicator (fun _ => (1 : ℝ)) p +
          {p | φ p = true}ᶜ.indicator (bayesLikelihoodRatio d n ρ π) p := by
      ext p
      by_cases hp : φ p = true <;> simp [hp]
    rw [heq]
    exact ((integrable_const (1 : ℝ)).indicator hs).add
      ((integrable_bayesLikelihoodRatio_null d n hρ π).indicator hs.compl)
  refine integral_mono (integrable_min_one_bayesLikelihoodRatio d n hρ π) hint_rhs fun p => ?_
  split_ifs
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Bayes-optimal likelihood-ratio test `\phi^*(p) = \mathbf{1}\{L(p) \ge 1\}`. -/
def bayesOptimalTest (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) : DetectionTest d n :=
  fun p => decide (1 ≤ bayesLikelihoodRatio d n ρ π p)

/-- Defining formula for `bayesOptimalTest`. -/
theorem bayesOptimalTest_def (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    bayesOptimalTest d n ρ π = fun p => decide (1 ≤ bayesLikelihoodRatio d n ρ π p) := (rfl)

/-- Evaluation of `bayesOptimalTest` at a database pair. -/
@[simp, grind =]
theorem bayesOptimalTest_apply (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n)))
    (p : DatabasePair d n) :
    bayesOptimalTest d n ρ π p = decide (1 ≤ bayesLikelihoodRatio d n ρ π p) := (rfl)

/-- Measurability of `bayesOptimalTest d n ρ π`. -/
theorem measurable_bayesOptimalTest (d n : ℕ) (ρ : ℝ) (π : PMF (Equiv.Perm (Fin n))) :
    Measurable (bayesOptimalTest d n ρ π) := by
  have heq : bayesOptimalTest d n ρ π =
      fun p => if 1 ≤ bayesLikelihoodRatio d n ρ π p then true else false := by
    ext p
    rw [bayesOptimalTest_apply]
    split_ifs with hp
    · exact decide_eq_true hp
    · exact decide_eq_false hp
  rw [heq]
  exact Measurable.ite
    (measurableSet_le measurable_const (measurable_bayesLikelihoodRatio d n ρ π))
    measurable_const measurable_const

/-- The likelihood-ratio test attains `1 - (1 / 2) * \mathbb{E}_0 |L - 1|`. -/
theorem bayesDetectionRisk_bayesOptimalTest_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    bayesDetectionRisk ρ π (bayesOptimalTest d n ρ π) =
      1 - (1 / 2 : ℝ) * ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) := by
  rw [bayesDetectionRisk_eq_integral hρ π (measurable_bayesOptimalTest d n ρ π),
    ← integral_min_one_bayesLikelihoodRatio_eq d n hρ π]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [bayesOptimalTest_apply]
  split_ifs with h
  · exact (min_eq_left (of_decide_eq_true h)).symm
  · have hlt : bayesLikelihoodRatio d n ρ π p < 1 :=
      lt_of_not_ge fun hle => h (decide_eq_true hle)
    exact (min_eq_right hlt.le).symm

/-- Exact Bayes minimax risk identity `R^*_\pi = 1 - \frac{1}{2} \mathbb{E}_0 |L - 1|`. -/
theorem minimaxBayesDetectionRisk_eq_one_sub_half_integral_abs (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    minimaxBayesDetectionRisk d n ρ π =
      1 - (1 / 2 : ℝ) * ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) := by
  refine le_antisymm ?_ ?_
  · rw [← bayesDetectionRisk_bayesOptimalTest_eq d n hρ π]
    exact minimaxBayesDetectionRisk_le ρ π (measurable_bayesOptimalTest d n ρ π)
  · rw [minimaxBayesDetectionRisk_def]
    refine le_csInf ⟨bayesDetectionRisk ρ π (fun _ => false), fun _ => false,
      measurable_const, rfl⟩ ?_
    rintro r ⟨φ, hφ, rfl⟩
    exact one_sub_half_integral_abs_le_bayesDetectionRisk hρ π hφ

/-- Exact total-variation Bayes risk identity
`1 - R^*_\pi = \frac{1}{2} \mathbb{E}_0 |L - 1|`. -/
theorem one_sub_minimaxBayesDetectionRisk_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    1 - minimaxBayesDetectionRisk d n ρ π =
      (1 / 2 : ℝ) * ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) := by
  rw [minimaxBayesDetectionRisk_eq_one_sub_half_integral_abs d n hρ π]
  ring

/-- Total-variation Bayes risk identity in terms of Mathlib's `tvDist`. -/
theorem one_sub_minimaxBayesDetectionRisk_eq_half_tvDist (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    1 - minimaxBayesDetectionRisk d n ρ π =
      (1 / 2 : ℝ) * tvDist (bayesMixtureMeasure d n ρ π) (nullMeasure d n) := by
  rw [one_sub_minimaxBayesDetectionRisk_eq d n hρ π, tvDist_bayesMixtureMeasure_null_eq d n hρ π]

/-- Minimax detection risk lower bound via `L^1` total-variation distance. -/
theorem minimaxDetectionRisk_ge_one_sub_half_integral_abs (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    1 - (1 / 2 : ℝ) * ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) ≤
      minimaxDetectionRisk d n ρ := by
  rw [← minimaxBayesDetectionRisk_eq_one_sub_half_integral_abs d n hρ π]
  exact minimaxBayesDetectionRisk_le_minimaxDetectionRisk d n ρ π

/-- Minimax detection risk lower bound via `(1 / 2) * tvDist`. -/
theorem minimaxDetectionRisk_ge_one_sub_half_tvDist (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    1 - (1 / 2 : ℝ) * tvDist (bayesMixtureMeasure d n ρ π) (nullMeasure d n) ≤
      minimaxDetectionRisk d n ρ := by
  rw [tvDist_bayesMixtureMeasure_null_eq d n hρ π]
  exact minimaxDetectionRisk_ge_one_sub_half_integral_abs d n hρ π

/-- Minimax detection risk lower bound via `tvDist` (weaker unhalved corollary). -/
theorem minimaxDetectionRisk_ge_one_sub_tv (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    1 - tvDist (bayesMixtureMeasure d n ρ π) (nullMeasure d n) ≤
      minimaxDetectionRisk d n ρ := by
  have hnn : 0 ≤ tvDist (bayesMixtureMeasure d n ρ π) (nullMeasure d n) := tvDist_nonneg
  linarith [minimaxDetectionRisk_ge_one_sub_half_tvDist d n hρ π]

/-- Concrete counterexample (`d = 1`, `n = 1`, `ρ = 1 / 2`) verifying that omitting the `1 / 2`
factor in `1 - R^*_\pi = \mathbb{E}_0 |L - 1|` (`5-Converse.tex`, lines 7 and 33) fails. -/
theorem one_sub_minimaxBayesDetectionRisk_ne_integral_abs_for_counterexample :
    1 - minimaxBayesDetectionRisk 1 1 (1 / 2) (uniformPermPMF 1) ≠
      ∫ p, |bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p - 1| ∂(nullMeasure 1 1) := by
  intro heq
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hexact := one_sub_minimaxBayesDetectionRisk_eq 1 1 hρ (uniformPermPMF 1)
  have hint_zero :
      ∫ p, |bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p - 1|
        ∂(nullMeasure 1 1) = 0 := by
    linarith
  have hae_zero :
      (fun p => |bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p - 1|) =ᵐ[
        nullMeasure 1 1] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun p => abs_nonneg _)
      (integrable_abs_bayesLikelihoodRatio_sub_one 1 1 hρ _)).mp hint_zero
  have hae_sq :
      (fun p => bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p ^ 2) =ᵐ[
        nullMeasure 1 1] fun _ => (1 : ℝ) := by
    filter_upwards [hae_zero] with p hp
    have hp1 : bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p = 1 :=
      sub_eq_zero.mp (abs_eq_zero.mp hp)
    rw [hp1, one_pow]
  have hL_eq : ∀ p : DatabasePair 1 1,
      bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p =
        likelihoodRatio 1 1 (1 / 2) 1 p := fun p => by
    rw [bayesLikelihoodRatio_apply]
    have huniq : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext σ
      simp [Subsingleton.elim σ 1]
    rw [huniq, Finset.sum_singleton, uniformPermPMF_apply, Nat.factorial_one, Nat.cast_one,
      inv_one, ENNReal.toReal_one, one_mul]
  have hsq_one :
      ∫ p, likelihoodRatio 1 1 (1 / 2) 1 p * likelihoodRatio 1 1 (1 / 2) 1 p
        ∂(nullMeasure 1 1) = 1 := by
    have heq_sq :
        (fun p => likelihoodRatio 1 1 (1 / 2) 1 p * likelihoodRatio 1 1 (1 / 2) 1 p) =
          fun p => bayesLikelihoodRatio 1 1 (1 / 2) (uniformPermPMF 1) p ^ 2 := by
      ext p
      rw [hL_eq p, sq]
    rw [heq_sq, integral_congr_ae hae_sq, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hsq_val := integral_likelihoodRatio_mul_id_null 1 1 hρ 1
  have hprod_val :
      (∏ C ∈ Finset.univ.image (1 : Equiv.Perm (Fin 1)).cycleOrbit,
        (1 - (1 / 2 : ℝ) ^ (2 * C.card)) ^ (-((1 : ℕ) : ℝ))) = 4 / 3 := by
    have himg : Finset.univ.image (1 : Equiv.Perm (Fin 1)).cycleOrbit = {{0}} := by
      ext C
      simp [Fin.eq_zero]
    rw [himg, Finset.prod_singleton, Finset.card_singleton]
    norm_num
  linarith

end BayesMixtureAndRisk

/-! ### 2. General Ingster–Suslina Method and Cross-Permutation Integrals -/

section IngsterSuslina

/-- Finite-parameter Ingster–Suslina square-integrability criterion. -/
theorem integrable_weighted_sum_sq_of_integrable_mul {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} (π : PMF ι) (f : ι → Ω → ℝ)
    (hint : ∀ σ τ : ι, Integrable (fun x => f σ x * f τ x) μ) :
    Integrable (fun x => (∑ σ : ι, (π σ).toReal * f σ x) ^ 2) μ := by
  have heq : (fun x => (∑ σ : ι, (π σ).toReal * f σ x) ^ 2) =
      fun x => ∑ σ : ι, ∑ τ : ι, (π σ).toReal * (π τ).toReal * (f σ x * f τ x) := by
    ext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun σ _ =>
    integrable_finsetSum Finset.univ fun τ _ => (hint σ τ).const_mul _

/-- General finite-parameter Ingster–Suslina identity (`lemma: ingster-suslina`):
`\int (\sum_\sigma \pi(\sigma) f_\sigma)^2 d\mu =`
`\sum_{\sigma, \tau} \pi(\sigma)\pi(\tau) \int f_\sigma f_\tau d\mu`. -/
theorem integral_weighted_sum_sq_eq {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (π : PMF ι) (f : ι → Ω → ℝ)
    (hint : ∀ σ τ : ι, Integrable (fun x => f σ x * f τ x) μ) :
    ∫ x, (∑ σ : ι, (π σ).toReal * f σ x) ^ 2 ∂μ =
      ∑ σ : ι, ∑ τ : ι, (π σ).toReal * (π τ).toReal * ∫ x, f σ x * f τ x ∂μ := by
  have heq : (fun x => (∑ σ : ι, (π σ).toReal * f σ x) ^ 2) =
      fun x => ∑ σ : ι, ∑ τ : ι, (π σ).toReal * (π τ).toReal * (f σ x * f τ x) := by
    ext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [heq, integral_finsetSum Finset.univ fun σ _ =>
    integrable_finsetSum Finset.univ fun τ _ => (hint σ τ).const_mul _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum Finset.univ fun τ _ => (hint σ τ).const_mul _]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_const_mul]

/-- Integration against `PMF.toMeasure` on a finite discrete space equals the weighted sum. -/
theorem integral_pmf_toMeasure_eq_sum {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (π : PMF ι) (g : ι → ℝ) :
    ∫ σ, g σ ∂π.toMeasure = ∑ σ : ι, (π σ).toReal * g σ := by
  classical
  have hdecomp : g = fun x => ∑ σ : ι, ({σ} : Set ι).indicator (fun _ => g σ) x := by
    ext x
    simp
  have hint : ∀ σ : ι, Integrable (({σ} : Set ι).indicator (fun _ => g σ)) π.toMeasure :=
    fun σ => (integrable_const (g σ)).indicator (measurableSet_singleton σ)
  conv_lhs => rw [hdecomp]
  rw [integral_finsetSum Finset.univ fun σ _ => hint σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_indicator (measurableSet_singleton σ), setIntegral_const, smul_eq_mul,
    Measure.real, π.toMeasure_apply_singleton σ (measurableSet_singleton σ), mul_comm]

/-- Product-measure expectation form of the finite-parameter Ingster–Suslina identity. -/
theorem integral_weighted_sum_sq_eq_integral_prod {ι Ω : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] {μ : Measure Ω} (π : PMF ι)
    (f : ι → Ω → ℝ) (hint : ∀ σ τ : ι, Integrable (fun x => f σ x * f τ x) μ) :
    ∫ x, (∑ σ : ι, (π σ).toReal * f σ x) ^ 2 ∂μ =
      ∫ q : ι × ι, (∫ x, f q.1 x * f q.2 x ∂μ) ∂(π.toMeasure.prod π.toMeasure) := by
  rw [integral_weighted_sum_sq_eq π f hint]
  have hmeas : Measurable (fun q : ι × ι => ∫ x, f q.1 x * f q.2 x ∂μ) :=
    Measurable.of_discrete
  have hint_prod : Integrable (fun q : ι × ι => ∫ x, f q.1 x * f q.2 x ∂μ)
      (π.toMeasure.prod π.toMeasure) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    exact (Integrable.of_finite (μ := π.toMeasure.prod π.toMeasure)
      (f := fun q : ι × ι => ∫ x, f q.1 x * f q.2 x ∂μ)).hasFiniteIntegral
  rw [integral_prod _ hint_prod]
  simp_rw [integral_pmf_toMeasure_eq_sum π]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => by ring

/-- `L_\sigma * L_1` is integrable under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integrable_likelihoodRatio_mul_id_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    Integrable (fun p => likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p)
      (nullMeasure d n) := by
  simp_rw [likelihoodRatio_mul_id_eq_prod_orbits d n ρ σ]
  exact (integral_prod_disjoint_cycleOrbits_null d n hρ σ (Finset.univ.image σ.cycleOrbit)
    (pairwiseDisjoint_image_cycleOrbit σ)
    (fun _ hC _ hi => invariant_of_mem_image_cycleOrbit σ hC hi)).1

/-- `L_\sigma * L_\tau` is integrable under `nullMeasure d n` for all `σ, τ` when `|ρ| < 1`. -/
theorem integrable_likelihoodRatio_mul_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ τ : Equiv.Perm (Fin n)) :
    Integrable (fun p => likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p)
      (nullMeasure d n) := by
  have hmp := measurePreserving_permPairMap_null d n 1 τ⁻¹
  have hmeas : AEStronglyMeasurable
      (fun p => likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p) (nullMeasure d n) :=
    ((measurable_likelihoodRatio d n ρ σ).mul
      (measurable_likelihoodRatio d n ρ τ)).aestronglyMeasurable
  refine (hmp.integrable_comp hmeas).mp ?_
  have heq : (fun p => likelihoodRatio d n ρ σ (permPairMap 1 τ⁻¹ p) *
      likelihoodRatio d n ρ τ (permPairMap 1 τ⁻¹ p)) =
      fun p => likelihoodRatio d n ρ (τ⁻¹ * σ) p * likelihoodRatio d n ρ 1 p := by
    ext p
    rw [likelihoodRatio_permPair, likelihoodRatio_permPair, inv_mul_cancel]
  change Integrable (fun p => likelihoodRatio d n ρ σ (permPairMap 1 τ⁻¹ p) *
    likelihoodRatio d n ρ τ (permPairMap 1 τ⁻¹ p)) (nullMeasure d n)
  rw [heq]
  exact integrable_likelihoodRatio_mul_id_null d n hρ (τ⁻¹ * σ)

/-- Symmetry identity `\mathbb{E}_0[L_\sigma L_\tau] = \mathbb{E}_0[L_{\tau^{-1}\sigma} L_1]`. -/
theorem integral_likelihoodRatio_mul_null (d n : ℕ) (ρ : ℝ) (σ τ : Equiv.Perm (Fin n)) :
    ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p ∂(nullMeasure d n) =
      ∫ p, likelihoodRatio d n ρ (τ⁻¹ * σ) p * likelihoodRatio d n ρ 1 p
        ∂(nullMeasure d n) := by
  let e : DatabasePair d n ≃ᵐ DatabasePair d n :=
    { toFun := permPairMap 1 τ⁻¹
      invFun := permPairMap 1 τ
      left_inv := fun p => by rw [permPairMap_comp, mul_one, inv_mul_cancel, permPairMap_one]
      right_inv := fun p => by rw [permPairMap_comp, mul_one, mul_inv_cancel, permPairMap_one]
      measurable_toFun := measurable_permPairMap 1 τ⁻¹
      measurable_invFun := measurable_permPairMap 1 τ }
  have hmp : MeasurePreserving e (nullMeasure d n) (nullMeasure d n) :=
    measurePreserving_permPairMap_null d n 1 τ⁻¹
  rw [← hmp.integral_comp'
    (fun p => likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change likelihoodRatio d n ρ σ (permPairMap 1 τ⁻¹ p) *
      likelihoodRatio d n ρ τ (permPairMap 1 τ⁻¹ p) = _
  rw [likelihoodRatio_permPair, likelihoodRatio_permPair, inv_mul_cancel]

/-- The squared Bayes likelihood ratio `L^2` is integrable under `nullMeasure d n` for
`|ρ| < 1`. -/
theorem integrable_bayesLikelihoodRatio_sq_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    Integrable (fun p => bayesLikelihoodRatio d n ρ π p ^ 2) (nullMeasure d n) := by
  simp_rw [bayesLikelihoodRatio_apply]
  exact integrable_weighted_sum_sq_of_integrable_mul π (likelihoodRatio d n ρ)
    (fun σ τ => integrable_likelihoodRatio_mul_null d n hρ σ τ)

/-- Any measurable function `Ltilde` satisfying `0 \le Ltilde \le L` has `Ltilde^2` integrable
under `nullMeasure d n` for `|ρ| < 1`. -/
theorem integrable_sq_of_nonneg_of_le_bayesLikelihoodRatio {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) {Ltilde : DatabasePair d n → ℝ} (hmeas : Measurable Ltilde)
    (hnonneg : ∀ p, 0 ≤ Ltilde p) (hle : ∀ p, Ltilde p ≤ bayesLikelihoodRatio d n ρ π p) :
    Integrable (fun p => Ltilde p ^ 2) (nullMeasure d n) := by
  refine (integrable_bayesLikelihoodRatio_sq_null d n hρ π).mono'
    (hmeas.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hp1 : 0 ≤ Ltilde p := hnonneg p
  have hp2 : Ltilde p ≤ bayesLikelihoodRatio d n ρ π p := hle p
  nlinarith

/-- Ingster–Suslina second-moment identity (`lemma: ingster-suslina`) for
`bayesLikelihoodRatio`. -/
theorem ingster_suslina_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (π : PMF (Equiv.Perm (Fin n))) :
    ∫ p, bayesLikelihoodRatio d n ρ π p ^ 2 ∂(nullMeasure d n) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (π σ).toReal * (π τ).toReal *
          ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p ∂(nullMeasure d n) := by
  simp_rw [bayesLikelihoodRatio_apply]
  exact integral_weighted_sum_sq_eq π (likelihoodRatio d n ρ)
    (fun σ τ => integrable_likelihoodRatio_mul_null d n hρ σ τ)

/-- Product-expectation form of the Ingster–Suslina identity (`lemma: ingster-suslina`). -/
theorem ingster_suslina_integral_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) :
    ∫ p, bayesLikelihoodRatio d n ρ π p ^ 2 ∂(nullMeasure d n) =
      ∫ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (∫ p, likelihoodRatio d n ρ q.1 p * likelihoodRatio d n ρ q.2 p ∂(nullMeasure d n))
          ∂(π.toMeasure.prod π.toMeasure) := by
  simp_rw [bayesLikelihoodRatio_apply]
  exact integral_weighted_sum_sq_eq_integral_prod π (likelihoodRatio d n ρ)
    (fun σ τ => integrable_likelihoodRatio_mul_null d n hρ σ τ)

/-- Ingster–Suslina identity for arbitrary measurable nonnegative weights bounded by
`likelihoodRatio`. -/
theorem ingster_suslina_weighted_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (w : Equiv.Perm (Fin n) → DatabasePair d n → ℝ)
    (hw_meas : ∀ σ, Measurable (w σ)) (hw_nonneg : ∀ σ p, 0 ≤ w σ p)
    (hw_le : ∀ σ p, w σ p ≤ likelihoodRatio d n ρ σ p) :
    Integrable (fun p => (∑ σ : Equiv.Perm (Fin n), (π σ).toReal * w σ p) ^ 2)
        (nullMeasure d n) ∧
      ∫ p, (∑ σ : Equiv.Perm (Fin n), (π σ).toReal * w σ p) ^ 2 ∂(nullMeasure d n) =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (π σ).toReal * (π τ).toReal * ∫ p, w σ p * w τ p ∂(nullMeasure d n) := by
  have hint : ∀ σ τ : Equiv.Perm (Fin n),
      Integrable (fun p => w σ p * w τ p) (nullMeasure d n) := by
    intro σ τ
    refine (integrable_likelihoodRatio_mul_null d n hρ σ τ).mono'
      ((hw_meas σ).mul (hw_meas τ)).aestronglyMeasurable (.of_forall fun p => ?_)
    have h1 : 0 ≤ w σ p := hw_nonneg σ p
    have h2 : 0 ≤ w τ p := hw_nonneg τ p
    have h3 : w σ p ≤ likelihoodRatio d n ρ σ p := hw_le σ p
    have h4 : w τ p ≤ likelihoodRatio d n ρ τ p := hw_le τ p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h2)]
    exact mul_le_mul h3 h4 h2 (likelihoodRatio_nonneg d n ρ σ p)
  exact ⟨integrable_weighted_sum_sq_of_integrable_mul π w hint,
    integral_weighted_sum_sq_eq π w hint⟩

end IngsterSuslina

/-! ### 3. Second-Moment and Truncated Risk Bounds, and Unconditional Converse -/

section SecondMomentAndUnconditionalConverse

private lemma integral_of_sq_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) μ) : Integrable f μ := by
  have hbound : Integrable (fun x => f x ^ 2 + 1) μ := hf2.add (integrable_const 1)
  refine hbound.mono' hf.aestronglyMeasurable (.of_forall fun x => ?_)
  have h0 : 0 ≤ (|f x| - 1) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at h0
  rw [Real.norm_eq_abs]
  have habs : 0 ≤ |f x| := abs_nonneg _
  linarith

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  set c : ℝ := ∫ x, |f x| ∂μ
  have hsub : Integrable (fun x => f x ^ 2 - 2 * c * |f x|) μ :=
    hf2.sub (hf.abs.const_mul (2 * c))
  have hadd : Integrable (fun x => f x ^ 2 - 2 * c * |f x| + c ^ 2) μ :=
    hsub.add (integrable_const (c ^ 2))
  have hc2 : c ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
    have h_nn : 0 ≤ ∫ x, (|f x| - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have heq : (fun x => (|f x| - c) ^ 2) = fun x => f x ^ 2 - 2 * c * |f x| + c ^ 2 := by
      ext x
      rw [sub_sq, sq_abs]
      ring
    rw [heq, integral_add hsub (integrable_const (c ^ 2)),
      integral_sub hf2 (hf.abs.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at h_nn
    change 0 ≤ ∫ x, f x ^ 2 ∂μ - 2 * c * c + c ^ 2 at h_nn
    linarith
  exact Real.le_sqrt_of_sq_le hc2

/-- Cauchy–Schwarz Bayes risk lower bound (`eq: risklower`, sharp `1 / 2` form). -/
theorem one_sub_minimaxBayesDetectionRisk_le_half_sqrt_second_moment (d n : ℕ) {ρ : ℝ}
    (hρ : |ρ| < 1) (π : PMF (Equiv.Perm (Fin n))) :
    1 - minimaxBayesDetectionRisk d n ρ π ≤
      (1 / 2 : ℝ) *
        Real.sqrt (∫ p, bayesLikelihoodRatio d n ρ π p ^ 2 ∂(nullMeasure d n) - 1) := by
  rw [one_sub_minimaxBayesDetectionRisk_eq d n hρ π]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : Integrable (fun _ : DatabasePair d n => (1 : ℝ)) (nullMeasure d n) :=
    integrable_const 1
  have hL := integrable_bayesLikelihoodRatio_null d n hρ π
  have hL2 := integrable_bayesLikelihoodRatio_sq_null d n hρ π
  have hsub : Integrable (fun p => bayesLikelihoodRatio d n ρ π p - 1) (nullMeasure d n) :=
    hL.sub h1
  have hdiff : Integrable (fun p => bayesLikelihoodRatio d n ρ π p ^ 2 -
      2 * bayesLikelihoodRatio d n ρ π p) (nullMeasure d n) :=
    hL2.sub (hL.const_mul 2)
  have hsub2 :
      Integrable (fun p => (bayesLikelihoodRatio d n ρ π p - 1) ^ 2) (nullMeasure d n) := by
    have heq : (fun p => (bayesLikelihoodRatio d n ρ π p - 1) ^ 2) =
        fun p => bayesLikelihoodRatio d n ρ π p ^ 2 - 2 * bayesLikelihoodRatio d n ρ π p + 1 := by
      ext p; ring
    rw [heq]
    exact hdiff.add h1
  have hcs := integral_abs_le_sqrt_integral_sq hsub hsub2
  have heq_int :
      ∫ p, (bayesLikelihoodRatio d n ρ π p - 1) ^ 2 ∂(nullMeasure d n) =
        ∫ p, bayesLikelihoodRatio d n ρ π p ^ 2 ∂(nullMeasure d n) - 1 := by
    have heq : (fun p => (bayesLikelihoodRatio d n ρ π p - 1) ^ 2) =
        fun p => bayesLikelihoodRatio d n ρ π p ^ 2 - 2 * bayesLikelihoodRatio d n ρ π p + 1 := by
      ext p; ring
    rw [heq, integral_add hdiff h1, integral_sub hL2 (hL.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_bayesLikelihoodRatio_null d n hρ π]
    ring
  rwa [heq_int] at hcs

/-- Minimax detection risk lower bound via the sharp `(1 / 2) * √(E_0[L^2] - 1)` estimate. -/
theorem minimaxDetectionRisk_ge_one_sub_half_sqrt_second_moment (d n : ℕ) {ρ : ℝ}
    (hρ : |ρ| < 1) (π : PMF (Equiv.Perm (Fin n))) :
    1 - (1 / 2 : ℝ) *
        Real.sqrt (∫ p, bayesLikelihoodRatio d n ρ π p ^ 2 ∂(nullMeasure d n) - 1) ≤
      minimaxDetectionRisk d n ρ := by
  have h1 := one_sub_minimaxBayesDetectionRisk_le_half_sqrt_second_moment d n hρ π
  have h2 := minimaxBayesDetectionRisk_le_minimaxDetectionRisk d n ρ π
  linarith

/-- Minimax detection risk lower bound via `√(E_0[L^2] - 1)` (`eq: risklower`). -/
theorem minimaxDetectionRisk_ge_one_sub_sqrt_second_moment (d n : ℕ) {ρ : ℝ}
    (hρ : |ρ| < 1) (π : PMF (Equiv.Perm (Fin n))) :
    1 - Real.sqrt (∫ p, bayesLikelihoodRatio d n ρ π p ^ 2 ∂(nullMeasure d n) - 1) ≤
      minimaxDetectionRisk d n ρ := by
  have h1 := minimaxDetectionRisk_ge_one_sub_half_sqrt_second_moment d n hρ π
  have hnn : 0 ≤ Real.sqrt (∫ p, bayesLikelihoodRatio d n ρ π p ^ 2 ∂(nullMeasure d n) - 1) :=
    Real.sqrt_nonneg _
  linarith

/-- Truncated-likelihood risk inequality (`eq: risk-truncated`, sharp `1 / 2` form). -/
theorem one_sub_minimaxBayesDetectionRisk_le_half_truncated {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (Ltilde : DatabasePair d n → ℝ) (hmeas : Measurable Ltilde)
    (hle : ∀ p, Ltilde p ≤ bayesLikelihoodRatio d n ρ π p)
    (hsq : Integrable (fun p => Ltilde p ^ 2) (nullMeasure d n)) :
    1 - minimaxBayesDetectionRisk d n ρ π ≤
      (1 / 2 : ℝ) *
        (Real.sqrt (∫ p, Ltilde p ^ 2 ∂(nullMeasure d n) - 1 +
            2 * (1 - ∫ p, Ltilde p ∂(nullMeasure d n))) +
          (1 - ∫ p, Ltilde p ∂(nullMeasure d n))) := by
  rw [one_sub_minimaxBayesDetectionRisk_eq d n hρ π]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : Integrable (fun _ : DatabasePair d n => (1 : ℝ)) (nullMeasure d n) :=
    integrable_const 1
  have hL := integrable_bayesLikelihoodRatio_null d n hρ π
  have hLt_int : Integrable Ltilde (nullMeasure d n) := integral_of_sq_integrable hmeas hsq
  have hsub_int : Integrable (fun p => Ltilde p - 1) (nullMeasure d n) := hLt_int.sub h1
  have hquad_diff : Integrable (fun p => Ltilde p ^ 2 - 2 * Ltilde p) (nullMeasure d n) :=
    hsq.sub (hLt_int.const_mul 2)
  have hsub2_eq : (fun p => (Ltilde p - 1) ^ 2) = fun p => Ltilde p ^ 2 - 2 * Ltilde p + 1 := by
    ext p; ring
  have hsub2_int : Integrable (fun p => (Ltilde p - 1) ^ 2) (nullMeasure d n) := by
    rw [hsub2_eq]
    exact hquad_diff.add h1
  have hcs := integral_abs_le_sqrt_integral_sq hsub_int hsub2_int
  have hsub2_int_eq :
      ∫ p, (Ltilde p - 1) ^ 2 ∂(nullMeasure d n) =
        ∫ p, Ltilde p ^ 2 ∂(nullMeasure d n) - 1 +
          2 * (1 - ∫ p, Ltilde p ∂(nullMeasure d n)) := by
    rw [hsub2_eq, integral_add hquad_diff h1,
      integral_sub hsq (hLt_int.const_mul 2), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, mul_one]
    ring
  rw [hsub2_int_eq] at hcs
  have hdiff_int : Integrable (fun p => bayesLikelihoodRatio d n ρ π p - Ltilde p)
      (nullMeasure d n) :=
    hL.sub hLt_int
  have hint_le :
      ∫ p, |bayesLikelihoodRatio d n ρ π p - 1| ∂(nullMeasure d n) ≤
        ∫ p, (|Ltilde p - 1| + (bayesLikelihoodRatio d n ρ π p - Ltilde p))
          ∂(nullMeasure d n) := by
    refine integral_mono (integrable_abs_bayesLikelihoodRatio_sub_one d n hρ π)
      (hsub_int.abs.add hdiff_int) fun p => ?_
    have htri := abs_add_le (Ltilde p - 1) (bayesLikelihoodRatio d n ρ π p - Ltilde p)
    have hdiff_nn : 0 ≤ bayesLikelihoodRatio d n ρ π p - Ltilde p := sub_nonneg.mpr (hle p)
    rw [show (Ltilde p - 1) + (bayesLikelihoodRatio d n ρ π p - Ltilde p) =
      bayesLikelihoodRatio d n ρ π p - 1 by ring, abs_of_nonneg hdiff_nn] at htri
    exact htri
  rw [integral_add hsub_int.abs hdiff_int, integral_sub hL hLt_int,
    integral_bayesLikelihoodRatio_null d n hρ π] at hint_le
  linarith

/-- Truncated-likelihood risk inequality (`eq: risk-truncated`, unhalved form matching
`5-Converse.tex` line 34). -/
theorem one_sub_minimaxDetectionRisk_le_truncated {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (Ltilde : DatabasePair d n → ℝ) (hmeas : Measurable Ltilde)
    (hle : ∀ p, Ltilde p ≤ bayesLikelihoodRatio d n ρ π p)
    (hsq : Integrable (fun p => Ltilde p ^ 2) (nullMeasure d n)) :
    1 - minimaxDetectionRisk d n ρ ≤
      Real.sqrt (∫ p, Ltilde p ^ 2 ∂(nullMeasure d n) - 1 +
          2 * (1 - ∫ p, Ltilde p ∂(nullMeasure d n))) +
        (1 - ∫ p, Ltilde p ∂(nullMeasure d n)) := by
  have hLt_int : Integrable Ltilde (nullMeasure d n) := integral_of_sq_integrable hmeas hsq
  have hL_ge : ∫ p, Ltilde p ∂(nullMeasure d n) ≤ 1 := by
    rw [← integral_bayesLikelihoodRatio_null d n hρ π]
    exact integral_mono hLt_int (integrable_bayesLikelihoodRatio_null d n hρ π) hle
  have hrem_nn : 0 ≤ 1 - ∫ p, Ltilde p ∂(nullMeasure d n) := sub_nonneg.mpr hL_ge
  have hsqrt_nn : 0 ≤ Real.sqrt (∫ p, Ltilde p ^ 2 ∂(nullMeasure d n) - 1 +
      2 * (1 - ∫ p, Ltilde p ∂(nullMeasure d n))) := Real.sqrt_nonneg _
  have hbayes := one_sub_minimaxBayesDetectionRisk_le_half_truncated hρ π Ltilde hmeas hle hsq
  have hmin := minimaxBayesDetectionRisk_le_minimaxDetectionRisk d n ρ π
  linarith

/-- Truncated-likelihood minimax risk lower bound (`eq: risk-truncated`). -/
theorem minimaxDetectionRisk_ge_one_sub_truncated {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (Ltilde : DatabasePair d n → ℝ) (hmeas : Measurable Ltilde)
    (hle : ∀ p, Ltilde p ≤ bayesLikelihoodRatio d n ρ π p)
    (hsq : Integrable (fun p => Ltilde p ^ 2) (nullMeasure d n)) :
    1 - (Real.sqrt (∫ p, Ltilde p ^ 2 ∂(nullMeasure d n) - 1 +
          2 * (1 - ∫ p, Ltilde p ∂(nullMeasure d n))) +
        (1 - ∫ p, Ltilde p ∂(nullMeasure d n))) ≤
      minimaxDetectionRisk d n ρ := by
  linarith [one_sub_minimaxDetectionRisk_le_truncated hρ π Ltilde hmeas hle hsq]

/-- Fubini first-moment identity for truncated likelihood ratios (`5-Converse.tex`, line 39):
`\mathbb{E}_0[\tilde{L}] = \mathbb{E}_{\sigma \sim \pi}[\mathbb{P}_{1|\sigma}(\Gamma_\sigma)]`.
-/
theorem integral_truncatedLikelihood_eq {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (π : PMF (Equiv.Perm (Fin n))) (Γ : Equiv.Perm (Fin n) → Set (DatabasePair d n))
    (hΓ : ∀ σ, MeasurableSet (Γ σ)) :
    ∫ p, (∑ σ : Equiv.Perm (Fin n),
        (π σ).toReal * (Γ σ).indicator (likelihoodRatio d n ρ σ) p) ∂(nullMeasure d n) =
      ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * (altMeasure d n ρ σ).real (Γ σ) := by
  have hint : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun p => (π σ).toReal * (Γ σ).indicator (likelihoodRatio d n ρ σ) p)
        (nullMeasure d n) := fun σ =>
    ((integrable_likelihoodRatio_null d n hρ σ).indicator (hΓ σ)).const_mul _
  rw [integral_finsetSum Finset.univ fun σ _ => hint σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul]
  congr 1
  have heq : (Γ σ).indicator (likelihoodRatio d n ρ σ) =
      fun p => likelihoodRatio d n ρ σ p * (Γ σ).indicator (fun _ => (1 : ℝ)) p := by
    ext p
    by_cases hp : p ∈ Γ σ <;> simp [hp]
  rw [heq, ← integral_mul_likelihoodRatio_eq_altMeasure hρ σ _,
    integral_indicator (hΓ σ), setIntegral_const, smul_eq_mul, mul_one]

/-- Uniform-prior Ingster–Suslina symmetry reduction (`app-Converse.tex`, line 166):
`\mathbb{E}_0[L^2] = \mathbb{E}_{\sigma \sim \mathrm{Unif}(S_n)}[\mathbb{E}_0[L_\sigma L_1]]`.
-/
theorem integral_bayesLikelihoodRatio_sq_uniform_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p, bayesLikelihoodRatio d n ρ (uniformPermPMF n) p ^ 2 ∂(nullMeasure d n) =
      ∫ σ : Equiv.Perm (Fin n),
        (∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n))
          ∂(Equiv.Perm.uniformMeasure (Fin n)) := by
  let π : PMF (Equiv.Perm (Fin n)) := uniformPermPMF n
  rw [ingster_suslina_eq d n hρ π]
  have hpmf : ∀ σ : Equiv.Perm (Fin n),
      (π σ).toReal = ((Fintype.card (Fin n)).factorial : ℝ)⁻¹ := fun σ => by
    rw [uniformPermPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin]
  have hinner : ∀ τ : Equiv.Perm (Fin n),
      (∑ σ : Equiv.Perm (Fin n), (π σ).toReal * (π τ).toReal *
        ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p ∂(nullMeasure d n)) =
      (π τ).toReal *
        ∫ σ : Equiv.Perm (Fin n),
          (∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n))
            ∂(Equiv.Perm.uniformMeasure (Fin n)) := by
    intro τ
    have hperm_sum :
        (∑ σ : Equiv.Perm (Fin n), (π σ).toReal * (π τ).toReal *
          ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p ∂(nullMeasure d n)) =
        (π τ).toReal * (((Fintype.card (Fin n)).factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            ∫ p, likelihoodRatio d n ρ (τ⁻¹ * σ) p * likelihoodRatio d n ρ 1 p
              ∂(nullMeasure d n)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_likelihoodRatio_mul_null d n ρ σ τ, hpmf σ]
      ring
    rw [hperm_sum]
    congr 1
    rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ⁻¹)
      (fun σ => ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n))
  calc
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), (π σ).toReal * (π τ).toReal *
        ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p ∂(nullMeasure d n)
      = ∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), (π σ).toReal * (π τ).toReal *
          ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ τ p ∂(nullMeasure d n) :=
        Finset.sum_comm
    _ = ∑ τ : Equiv.Perm (Fin n), (π τ).toReal *
          ∫ σ : Equiv.Perm (Fin n),
            (∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n))
              ∂(Equiv.Perm.uniformMeasure (Fin n)) :=
        Finset.sum_congr rfl fun τ _ => hinner τ
    _ = (∑ τ : Equiv.Perm (Fin n), (π τ).toReal) *
          ∫ σ : Equiv.Perm (Fin n),
            (∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n))
              ∂(Equiv.Perm.uniformMeasure (Fin n)) :=
        (Finset.sum_mul _ _ _).symm
    _ = ∫ σ : Equiv.Perm (Fin n),
          (∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n))
            ∂(Equiv.Perm.uniformMeasure (Fin n)) := by
        rw [sum_pmf_toReal_eq_one π, one_mul]

/-- Unconditional second-moment upper bound `\mathbb{E}_0[L^2] \le (1 - \rho^2)^{-dn}` under the
uniform prior (`app-Converse.tex`, line 172). -/
theorem integral_bayesLikelihoodRatio_sq_uniform_le (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p, bayesLikelihoodRatio d n ρ (uniformPermPMF n) p ^ 2 ∂(nullMeasure d n) ≤
      (1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ)) := by
  rw [integral_bayesLikelihoodRatio_sq_uniform_eq d n hρ]
  have hint1 : Integrable
      (fun σ : Equiv.Perm (Fin n) =>
        ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n))
      (Equiv.Perm.uniformMeasure (Fin n)) :=
    Equiv.Perm.integrable_uniformMeasure _
  have hint2 : Integrable (fun _ : Equiv.Perm (Fin n) => (1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ)))
      (Equiv.Perm.uniformMeasure (Fin n)) :=
    integrable_const _
  refine (integral_mono hint1 hint2 fun σ =>
    integral_likelihoodRatio_mul_id_null_le d n hρ σ).trans_eq ?_
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Sharp unconditional converse bound (`lemma: converse-unconditional`, with `1 / 2` factor). -/
theorem unconditional_detection_converse_sharp (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    1 - (1 / 2 : ℝ) * Real.sqrt ((1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ)) - 1) ≤
      minimaxDetectionRisk d n ρ := by
  have hcs := minimaxDetectionRisk_ge_one_sub_half_sqrt_second_moment d n hρ (uniformPermPMF n)
  have hsq : Real.sqrt
      (∫ p, bayesLikelihoodRatio d n ρ (uniformPermPMF n) p ^ 2 ∂(nullMeasure d n) - 1) ≤
      Real.sqrt ((1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ)) - 1) :=
    Real.sqrt_le_sqrt (sub_le_sub_right (integral_bayesLikelihoodRatio_sq_uniform_le d n hρ) 1)
  linarith

/-- Unconditional second-moment converse (`lemma: converse-unconditional`, `5-Converse.tex`,
line 20): `R^* \ge 1 - \sqrt{(1 - \rho^2)^{-dn} - 1}`. -/
theorem unconditional_detection_converse (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    1 - Real.sqrt ((1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ)) - 1) ≤ minimaxDetectionRisk d n ρ := by
  have hnn : 0 ≤ Real.sqrt ((1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ)) - 1) := Real.sqrt_nonneg _
  linarith [unconditional_detection_converse_sharp d n hρ]

/-- Asymptotic unconditional detection converse (`lemma: converse-unconditional`,
`5-Converse.tex`, line 21): if `d * n * \rho^2 \to 0` (i.e., `\rho^2 = o(1 / (dn))`), then
`R^* \to 1`. -/
theorem unconditional_detection_converse_tendsto {ι : Type*} {l : Filter ι}
    {d n : ι → ℕ} {ρ : ι → ℝ} (hρ : ∀ᶠ k in l, |ρ k| < 1)
    (htend : Filter.Tendsto (fun k => (d k : ℝ) * (n k : ℝ) * ρ k ^ 2) l (nhds 0)) :
    Filter.Tendsto (fun k => minimaxDetectionRisk (d k) (n k) (ρ k)) l (nhds 1) := by
  have hhalf : ∀ᶠ k in l, (d k : ℝ) * (n k : ℝ) * ρ k ^ 2 < 1 / 2 :=
    htend.eventually (gt_mem_nhds (by norm_num))
  let u : ι → ℝ := fun k => -((d k * n k : ℕ) : ℝ) * Real.log (1 - ρ k ^ 2)
  have hu_bounds : ∀ᶠ k in l, 0 ≤ u k ∧ u k ≤ 2 * ((d k : ℝ) * (n k : ℝ) * ρ k ^ 2) := by
    filter_upwards [hρ, hhalf] with k hρk hhk
    by_cases hdn : d k * n k = 0
    · have hdn_r : ((d k * n k : ℕ) : ℝ) = 0 := by exact_mod_cast hdn
      have hd_or_n : (d k : ℝ) * (n k : ℝ) = 0 := by
        simpa [Nat.cast_mul] using hdn_r
      simp [u, hd_or_n]
    · have hdn_ge : 1 ≤ ((d k * n k : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hdn
      have hdn_nn : (0 : ℝ) ≤ ((d k * n k : ℕ) : ℝ) := Nat.cast_nonneg _
      have hρsq_nn : 0 ≤ ρ k ^ 2 := sq_nonneg _
      have hρsq_le : ρ k ^ 2 ≤ (d k : ℝ) * (n k : ℝ) * ρ k ^ 2 := by
        have hcast : ((d k * n k : ℕ) : ℝ) = (d k : ℝ) * (n k : ℝ) := by push_cast; rfl
        rw [← hcast]
        exact le_mul_of_one_le_left hρsq_nn hdn_ge
      have hρsq_half : ρ k ^ 2 ≤ 1 / 2 := hρsq_le.trans hhk.le
      have hlog_nn : 0 ≤ -Real.log (1 - ρ k ^ 2) :=
        Real.neg_log_one_sub_nonneg hρsq_nn (by linarith)
      have hlog_le : -Real.log (1 - ρ k ^ 2) ≤ 2 * ρ k ^ 2 := by
        have h1 := Real.neg_log_one_sub_le_add_two_mul_sq hρsq_half
        nlinarith
      have hu_eq : u k = ((d k * n k : ℕ) : ℝ) * (-Real.log (1 - ρ k ^ 2)) := by
        dsimp [u]
        ring
      rw [hu_eq]
      refine ⟨mul_nonneg hdn_nn hlog_nn, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hlog_le hdn_nn
      have hcast : ((d k * n k : ℕ) : ℝ) = (d k : ℝ) * (n k : ℝ) := by push_cast; rfl
      rw [hcast]
      rw [hcast] at hmul
      linarith
  have hu_tend : Filter.Tendsto u l (nhds 0) := by
    have h2 : Filter.Tendsto (fun k => 2 * ((d k : ℝ) * (n k : ℝ) * ρ k ^ 2)) l (nhds 0) := by
      simpa using htend.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (hu_bounds.mono fun k hk => hk.1) (hu_bounds.mono fun k hk => hk.2)
  have hexp_tend : Filter.Tendsto (fun k => Real.exp (u k)) l (nhds 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hu_tend
  have hrpow_eq :
      ∀ᶠ k in l, (1 - ρ k ^ 2) ^ (-((d k * n k : ℕ) : ℝ)) = Real.exp (u k) := by
    filter_upwards [hρ] with k hρk
    have hpos : 0 < 1 - ρ k ^ 2 := by nlinarith [abs_lt.1 hρk]
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    dsimp [u]
    ring
  have hrpow_tend :
      Filter.Tendsto (fun k => (1 - ρ k ^ 2) ^ (-((d k * n k : ℕ) : ℝ))) l (nhds 1) :=
    hexp_tend.congr' (hrpow_eq.mono fun k hk => hk.symm)
  have hsub_tend :
      Filter.Tendsto (fun k => (1 - ρ k ^ 2) ^ (-((d k * n k : ℕ) : ℝ)) - 1) l (nhds 0) := by
    simpa using hrpow_tend.sub_const 1
  have hsqrt_tend :
      Filter.Tendsto (fun k => Real.sqrt ((1 - ρ k ^ 2) ^ (-((d k * n k : ℕ) : ℝ)) - 1)) l
        (nhds 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsub_tend
  have hlb_tend :
      Filter.Tendsto (fun k => 1 - Real.sqrt ((1 - ρ k ^ 2) ^ (-((d k * n k : ℕ) : ℝ)) - 1)) l
        (nhds 1) := by
    simpa using tendsto_const_nhds.sub hsqrt_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend tendsto_const_nhds
    (hρ.mono fun k hρk => unconditional_detection_converse (d k) (n k) hρk)
    (.of_forall fun k => minimaxDetectionRisk_le_one (d k) (n k) (ρ k))

end SecondMomentAndUnconditionalConverse

end Papers.arxiv_2206_12011

end
