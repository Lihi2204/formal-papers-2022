module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import PaperLib.Statistics.Sequential.EProcess
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.StoppedValue

/-!
# Anytime-Valid Testing, the Gaussian t-Test, and the Filtration Counterexample

This module formalizes Section 5, the four-part guiding Gaussian t-test example, and Appendix B of
Pérez-Ortiz, Lardy, de Heide, and Grünwald, *E-statistics, group invariance and anytime valid
testing* (`arXiv:2208.07610`, *Annals of Statistics*, 2024).

## Main declarations

- **Sequential maximal-invariant likelihood ratio process**:
  `Papers.«arxiv-2208.07610».maxInvFiltration`,
  `Papers.«arxiv-2208.07610».maxInvFiltration_eq_comap`,
  `Papers.«arxiv-2208.07610».maxInvLRProcess`,
  `Papers.«arxiv-2208.07610».isTestMartingale_maxInvLRProcess`,
  `Papers.«arxiv-2208.07610».maxInvLRProcess_anytime_valid`,
  `Papers.«arxiv-2208.07610».maxInvLRProcess_iSup_anytime_valid`,
  `Papers.«arxiv-2208.07610».maxInvLRProcess_isEVariable_stoppedValue_indicator`,
  `Papers.«arxiv-2208.07610».maxInvLRProcess_isEVariable_stoppedValue_of_ae_ne_top`,
  `Papers.«arxiv-2208.07610».stoppedValueExt`,
  `Papers.«arxiv-2208.07610».maxInvLRProcess_isEVariable_stoppedValueExt`,
  `Papers.«arxiv-2208.07610».tTestSeqGaussianWitness_isTestMartingale`.
- **Guiding example (Gaussian t-test)**:
  `Papers.«arxiv-2208.07610».ScaleGroup`, `Papers.«arxiv-2208.07610».scaleParamAction`,
  `Papers.«arxiv-2208.07610».tTestEffectSize`,
  `Papers.«arxiv-2208.07610».tTestEffectSize_maxInv`,
  `Papers.«arxiv-2208.07610».scaleDataAction`, `Papers.«arxiv-2208.07610».tTestMaxInv`,
  `Papers.«arxiv-2208.07610».tTestMaxInv_maxInv`,
  `Papers.«arxiv-2208.07610».tTestGaussianMeasure`,
  `Papers.«arxiv-2208.07610».tTestGaussianMeasure_map_scale`,
  `Papers.«arxiv-2208.07610».tTestHaarIntegral`,
  `Papers.«arxiv-2208.07610».tTestHaarBayesFactor`,
  `Papers.«arxiv-2208.07610».tTestHaarBayesFactor_scale`,
  `Papers.«arxiv-2208.07610».tTestStatistic`,
  `Papers.«arxiv-2208.07610».tTestStatistic_maxInv_on_sufficient`,
  `Papers.«arxiv-2208.07610».tTestHaarIntegral_zero_eq`,
  `Papers.«arxiv-2208.07610».tTestHaarPrintedIntegrand`,
  `Papers.«arxiv-2208.07610».not_integrableOn_tTestHaarPrintedIntegrand_of_sampleMean_eq_zero`,
  `Papers.«arxiv-2208.07610».not_integrableOn_tTestHaarPrintedIntegrand_witness`.
- **Appendix B filtration counterexample**:
  `Papers.«arxiv-2208.07610».tTestMixedBF`, `Papers.«arxiv-2208.07610».tildeT2`,
  `Papers.«arxiv-2208.07610».tTestMixedBF_eq_closed_form`,
  `Papers.«arxiv-2208.07610».tTestMixedBF_one_eq_one`,
  `Papers.«arxiv-2208.07610».tTestMixedBF_two_eq_tildeT2`,
  `Papers.«arxiv-2208.07610».counterexampleCondExp`,
  `Papers.«arxiv-2208.07610».continuous_counterexampleCondExp`,
  `Papers.«arxiv-2208.07610».counterexampleCondExp_neg`,
  `Papers.«arxiv-2208.07610».counterexampleStoppingTime`,
  `Papers.«arxiv-2208.07610».counterexampleStoppedTildeT`,
  `Papers.«arxiv-2208.07610».integral_counterexampleStoppedTildeT_eq`,
  `Papers.«arxiv-2208.07610».one_lt_counterexampleCondExp_of_mem_Icc`,
  `Papers.«arxiv-2208.07610».one_lt_integral_counterexampleStoppedTildeT`,
  `Papers.«arxiv-2208.07610».not_isEVariable_counterexampleStoppedTildeT`,
  `Papers.«arxiv-2208.07610».measurable_counterexampleStoppingTime_data`,
  `Papers.«arxiv-2208.07610».not_measurable_counterexampleStoppingTime_maxInv`.

## Source correspondence

From `HaarPaper.tex` (`arXiv:2208.07610`):

- `\label{sec:anyt-valid-test}`, `\label{eq:grow_sequential_estat}`,
  `\label{prop:grow_also_av}`: `maxInvFiltration`, `maxInvFiltration_eq_comap`,
  `maxInvLRProcess`, `isTestMartingale_maxInvLRProcess`.
- `\label{prop:main_sequential_result}`, `\label{item:anytime_validity}`,
  `\label{item:stopped_e_stat}`, `\label{eq:optstopone}`:
  `maxInvLRProcess_anytime_valid`, `maxInvLRProcess_iSup_anytime_valid`,
  `maxInvLRProcess_isEVariable_stoppedValue_indicator`,
  `maxInvLRProcess_isEVariable_stoppedValue_of_ae_ne_top`,
  `maxInvLRProcess_isEVariable_stoppedValueExt`.
- `\label{ex:t-test}`, `\label{eq:ttesthaar}`: `ScaleGroup`, `tTestEffectSize`,
  `tTestEffectSize_maxInv`, `tTestMaxInv`, `tTestMaxInv_maxInv`, `tTestGaussianMeasure`,
  `tTestGaussianMeasure_map_scale`, `tTestHaarIntegral`, `tTestHaarBayesFactor`,
  `tTestHaarBayesFactor_scale`, `tTestStatistic`, `tTestStatistic_maxInv_on_sufficient`,
  `tTestSeqGaussianWitness_isTestMartingale`, `tTestHaarPrintedIntegrand`,
  `not_integrableOn_tTestHaarPrintedIntegrand_of_sampleMean_eq_zero`,
  `not_integrableOn_tTestHaarPrintedIntegrand_witness`.
- `\label{sec:filtration_counterexample}`: `tTestMixedBF`, `tildeT2`,
  `tTestMixedBF_one_eq_one`, `tTestMixedBF_two_eq_tildeT2`, `counterexampleCondExp`,
  `continuous_counterexampleCondExp`, `counterexampleCondExp_neg`, `counterexampleStoppingTime`,
  `counterexampleStoppedTildeT`, `integral_counterexampleStoppedTildeT_eq`,
  `one_lt_counterexampleCondExp_of_mem_Icc`, `one_lt_integral_counterexampleStoppedTildeT`,
  `not_isEVariable_counterexampleStoppedTildeT`, `measurable_counterexampleStoppingTime_data`,
  `not_measurable_counterexampleStoppingTime_maxInv`.

## Formalization notes

In `HaarPaper.tex` (`arXiv:2208.07610`, Example `ex:t-test`, display `eq:ttesthaar`), the
integrand for the right-Haar Bayes factor omits the likelihood scale factor `σ ^ (-n)` (writing
`1 / σ` instead of `σ ^ (-(n + 1))`) and prints `\bar{X}{\sigma}` instead of `\bar{X} / \sigma`.
With `1 / σ` alone, the integral diverges on `(0, ∞)` whenever `sampleMean x = 0` (formally
verified by `not_integrableOn_tTestHaarPrintedIntegrand_of_sampleMean_eq_zero` and the concrete
witness `not_integrableOn_tTestHaarPrintedIntegrand_witness`), and `sampleMean x * σ` breaks scale
invariance. We formalize the true right-Haar Bayes factor obtained by integrating the Gaussian
product density against `dσ / σ` (`tTestHaarIntegral` and `tTestHaarBayesFactor`), which is
scale-invariant and yields the exact Appendix B formulas `tildeT1 = 1` and `tildeT2`.
In Appendix B (`sec:filtration_counterexample`), the prose states that the prior on `δ₁` is normal
with mean `0` and "variance `κ`", while the displayed formula immediately below uses density
`(2 π κ²)^(-1/2) exp(-δ₁² / (2 κ²))` (variance `κ²`), matching the closed form `tildeT2` with
`κ²`. We follow the displayed formula with variance `κ²`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2208_07610

/-! ### Sequential maximal-invariant filtration and test martingale (`prop:grow_also_av`) -/

section SequentialMaxInv

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
variable {ℳ : ℕ → Type*} [mℳ : ∀ n, MeasurableSpace (ℳ n)]

/-- Natural filtration `ℱ_M n = ⨆ k ≤ n, (mℳ k).comap (M k)` generated by a sequence of
measurable statistics `M : (n : ℕ) → Ω → ℳ n`. -/
def maxInvFiltration (M : (n : ℕ) → Ω → ℳ n) (hM : ∀ n, Measurable (M n)) :
    Filtration ℕ mΩ where
  seq n := ⨆ (k : ℕ) (_ : k ≤ n), (mℳ k).comap (M k)
  mono' _ _ hij := biSup_mono fun _ hk ↦ hk.trans hij
  le' _ := iSup₂_le fun k _ ↦ (hM k).comap_le

lemma maxInvFiltration_def (M : (n : ℕ) → Ω → ℳ n) (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    maxInvFiltration M hM n = ⨆ (k : ℕ) (_ : k ≤ n), (mℳ k).comap (M k) := rfl

@[simp, grind =]
lemma maxInvFiltration_apply (M : (n : ℕ) → Ω → ℳ n) (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    (maxInvFiltration M hM) n = ⨆ (k : ℕ) (_ : k ≤ n), (mℳ k).comap (M k) := rfl

/-- **Filtration collapse**: when each earlier maximal invariant `M k` (`k ≤ n`) factors measurably
through `M n`, the filtration `ℱ_M n` collapses to `(mℳ n).comap (M n)`. -/
theorem maxInvFiltration_eq_comap (M : (n : ℕ) → Ω → ℳ n) (hM : ∀ n, Measurable (M n))
    (hfac : ∀ ⦃k n : ℕ⦄, k ≤ n → ∃ φ : ℳ n → ℳ k, Measurable φ ∧ M k = φ ∘ M n) (n : ℕ) :
    maxInvFiltration M hM n = (mℳ n).comap (M n) := by
  refine le_antisymm (iSup₂_le fun k hkn ↦ ?_) (le_iSup₂_of_le n le_rfl le_rfl)
  obtain ⟨φ, hφ, hcomp⟩ := hfac hkn
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hφ.comap_le

variable {G : Type*} [One G]

/-- The maximal-invariant likelihood ratio process
`T*_n(ω) = (d((Q 1).map (M n)) / d((P 1).map (M n)) (M n ω)).toReal`. -/
def maxInvLRProcess (M : (n : ℕ) → Ω → ℳ n) (P Q : G → Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (((Q 1).map (M n)).rnDeriv ((P 1).map (M n)) (M n ω)).toReal

lemma maxInvLRProcess_def (M : (n : ℕ) → Ω → ℳ n) (P Q : G → Measure Ω) :
    maxInvLRProcess M P Q =
      fun n ω ↦ (((Q 1).map (M n)).rnDeriv ((P 1).map (M n)) (M n ω)).toReal := rfl

@[simp, grind =]
lemma maxInvLRProcess_apply (M : (n : ℕ) → Ω → ℳ n) (P Q : G → Measure Ω) (n : ℕ) (ω : Ω) :
    maxInvLRProcess M P Q n ω =
      (((Q 1).map (M n)).rnDeriv ((P 1).map (M n)) (M n ω)).toReal := rfl

/-- Every value of `maxInvLRProcess` is nonnegative. -/
lemma maxInvLRProcess_nonneg (M : (n : ℕ) → Ω → ℳ n) (P Q : G → Measure Ω) (n : ℕ) (ω : Ω) :
    0 ≤ maxInvLRProcess M P Q n ω := ENNReal.toReal_nonneg

private lemma setIntegral_maxInvLRProcess_preimage {M : (n : ℕ) → Ω → ℳ n}
    (hM : ∀ n, Measurable (M n)) {P Q : G → Measure Ω}
    [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n))
    (hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n))
    (g : G) (n : ℕ) {B : Set (ℳ n)} (hB : MeasurableSet B) :
    ∫ ω in (M n) ⁻¹' B, maxInvLRProcess M P Q n ω ∂(P g) = ((Q 1).map (M n)).real B := by
  let f : ℳ n → ℝ := fun y ↦ (((Q 1).map (M n)).rnDeriv ((P 1).map (M n)) y).toReal
  have hf_meas : StronglyMeasurable f :=
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal).stronglyMeasurable
  have hrew : ∫ ω in (M n) ⁻¹' B, maxInvLRProcess M P Q n ω ∂(P g) =
      ∫ y in B, f y ∂((P g).map (M n)) :=
    (setIntegral_map hB hf_meas.aestronglyMeasurable (hM n).aemeasurable (μ := P g)).symm
  rw [hrew, hPinv g n]
  exact Measure.setIntegral_toReal_rnDeriv (hac n) B

/-- **Proposition `prop:grow_also_av`**: the maximal-invariant likelihood ratio process
`maxInvLRProcess M P Q` is a test martingale with respect to `maxInvFiltration M hM` under every
null distribution `P g` (`g : G`). -/
theorem isTestMartingale_maxInvLRProcess {M : (n : ℕ) → Ω → ℳ n} (hM : ∀ n, Measurable (M n))
    {P Q : G → Measure Ω} [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n))
    (hfac : ∀ ⦃k n : ℕ⦄, k ≤ n → ∃ φ : ℳ n → ℳ k, Measurable φ ∧ M k = φ ∘ M n)
    (hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n)) (g : G) :
    IsTestMartingale (maxInvLRProcess M P Q) (maxInvFiltration M hM) (P g) := by
  have hadp : StronglyAdapted (maxInvFiltration M hM) (maxInvLRProcess M P Q) := fun n ↦
    ((((Measure.measurable_rnDeriv _ _).ennreal_toReal).comp (comap_measurable (M n))).mono
      (le_iSup₂_of_le n le_rfl le_rfl : (mℳ n).comap (M n) ≤ maxInvFiltration M hM n)
      le_rfl).stronglyMeasurable
  have hint : ∀ n, Integrable (maxInvLRProcess M P Q n) (P g) := fun n ↦ by
    let f : ℳ n → ℝ := fun y ↦ (((Q 1).map (M n)).rnDeriv ((P 1).map (M n)) y).toReal
    have hf : AEStronglyMeasurable f ((P g).map (M n)) :=
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal).aestronglyMeasurable
    rw [show maxInvLRProcess M P Q n = f ∘ M n from rfl,
      ← integrable_map_measure hf (hM n).aemeasurable, hPinv g n]
    exact Measure.integrable_toReal_rnDeriv
  have hmart : Martingale (maxInvLRProcess M P Q) (maxInvFiltration M hM) (P g) := by
    rw [hadp.martingale_iff_setIntegral_eq hint]
    intro k n hkn A hA
    rw [maxInvFiltration_eq_comap M hM hfac k] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨φ, hφ, hcomp⟩ := hfac hkn
    rw [setIntegral_maxInvLRProcess_preimage hM hPinv hac g k hB,
      show M k ⁻¹' B = M n ⁻¹' (φ ⁻¹' B) by rw [hcomp, Set.preimage_comp],
      setIntegral_maxInvLRProcess_preimage hM hPinv hac g n (hφ hB),
      show (Q 1).map (M k) = ((Q 1).map (M n)).map φ by rw [hcomp, Measure.map_map hφ (hM n)],
      measureReal_def, Measure.map_apply hφ hB, ← measureReal_def]
  refine ⟨hmart, fun n ↦ Eventually.of_forall (maxInvLRProcess_nonneg M P Q n), ?_⟩
  rw [← setIntegral_univ, ← Set.preimage_univ (f := M 0),
    setIntegral_maxInvLRProcess_preimage hM hPinv hac g 0 MeasurableSet.univ, probReal_univ]

/-- **Proposition `prop:main_sequential_result` (Part 1, pointwise)**: the sequential test
`ξ_n = 1_{T*_n ≥ 1 / α}` is anytime valid at level `α > 0` under every null distribution `P g`. -/
theorem maxInvLRProcess_anytime_valid {M : (n : ℕ) → Ω → ℳ n} (hM : ∀ n, Measurable (M n))
    {P Q : G → Measure Ω} [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n))
    (hfac : ∀ ⦃k n : ℕ⦄, k ≤ n → ∃ φ : ℳ n → ℳ k, Measurable φ ∧ M k = φ ∘ M n)
    (hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n)) {α : ℝ} (hα : 0 < α) (g : G) :
    (P g).real {ω | ∃ n : ℕ, 1 / α ≤ maxInvLRProcess M P Q n ω} ≤ α :=
  (isTestMartingale_maxInvLRProcess hM hPinv hfac hac g).isEProcess.measureReal_exists_one_div_le hα

/-- **Proposition `prop:main_sequential_result` (Part 1, supremum over the null)**:
`⨆ g : G, (P g).real {ω | ∃ n, 1 / α ≤ T*_n(ω)} ≤ α` for every `0 < α`. -/
theorem maxInvLRProcess_iSup_anytime_valid {M : (n : ℕ) → Ω → ℳ n} (hM : ∀ n, Measurable (M n))
    {P Q : G → Measure Ω} [∀ g, IsProbabilityMeasure (P g)] [∀ g, IsProbabilityMeasure (Q g)]
    (hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n))
    (hfac : ∀ ⦃k n : ℕ⦄, k ≤ n → ∃ φ : ℳ n → ℳ k, Measurable φ ∧ M k = φ ∘ M n)
    (hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n)) {α : ℝ} (hα : 0 < α) :
    ⨆ g : G, (P g).real {ω | ∃ n : ℕ, 1 / α ≤ maxInvLRProcess M P Q n ω} ≤ α :=
  ciSup_le (maxInvLRProcess_anytime_valid hM hPinv hfac hac hα)

/-- **Proposition `prop:main_sequential_result` (Part 2, finite-horizon indicator)**: for any
`ℱ_M`-stopping time `N : Ω → WithTop ℕ` and any `g : G`,
`{ω | N ω ≠ ⊤}.indicator (stoppedValue T* N)` is an e-variable under `P g`. -/
theorem maxInvLRProcess_isEVariable_stoppedValue_indicator {M : (n : ℕ) → Ω → ℳ n}
    (hM : ∀ n, Measurable (M n)) {P Q : G → Measure Ω} [∀ g, IsProbabilityMeasure (P g)]
    [∀ g, IsProbabilityMeasure (Q g)] (hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n))
    (hfac : ∀ ⦃k n : ℕ⦄, k ≤ n → ∃ φ : ℳ n → ℳ k, Measurable φ ∧ M k = φ ∘ M n)
    (hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n))
    {N : Ω → WithTop ℕ} (hN : IsStoppingTime (maxInvFiltration M hM) N) (g : G) :
    IsEVariable ({ω | N ω ≠ ⊤}.indicator (stoppedValue (maxInvLRProcess M P Q) N)) (P g) :=
  (isTestMartingale_maxInvLRProcess hM hPinv hfac hac
    g).isEProcess.isEVariable_stoppedValue_indicator hN

/-- **Proposition `prop:main_sequential_result` (Part 2, a.s. finite stopping time)**: if
`N < ⊤` `(P g)`-almost everywhere, then `stoppedValue T* N` is an e-variable under `P g`. -/
theorem maxInvLRProcess_isEVariable_stoppedValue_of_ae_ne_top {M : (n : ℕ) → Ω → ℳ n}
    (hM : ∀ n, Measurable (M n)) {P Q : G → Measure Ω} [∀ g, IsProbabilityMeasure (P g)]
    [∀ g, IsProbabilityMeasure (Q g)] (hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n))
    (hfac : ∀ ⦃k n : ℕ⦄, k ≤ n → ∃ φ : ℳ n → ℳ k, Measurable φ ∧ M k = φ ∘ M n)
    (hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n))
    {N : Ω → WithTop ℕ} (hN : IsStoppingTime (maxInvFiltration M hM) N) (g : G)
    (hfin : ∀ᵐ ω ∂(P g), N ω ≠ ⊤) :
    IsEVariable (stoppedValue (maxInvLRProcess M P Q) N) (P g) :=
  (isTestMartingale_maxInvLRProcess hM hPinv hfac hac
    g).isEProcess.isEVariable_stoppedValue_of_ae_ne_top hN hfin

/-- Extended stopped value of a nonnegative process `X : ℕ → Ω → ℝ` at a possibly infinite
stopping time `N : Ω → WithTop ℕ`, taking the `ℝ≥0∞`-liminf
`(liminf (ENNReal.ofReal (X n ω))).toReal` on `{N = ⊤}` (agreeing a.s. with the Doob limit
`X_∞`). -/
def stoppedValueExt (X : ℕ → Ω → ℝ) (N : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  if N ω = ⊤ then (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (X n ω)) atTop).toReal
  else stoppedValue X N ω

lemma stoppedValueExt_def (X : ℕ → Ω → ℝ) (N : Ω → WithTop ℕ) :
    stoppedValueExt X N = fun ω ↦
      if N ω = ⊤ then (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (X n ω)) atTop).toReal
      else stoppedValue X N ω := rfl

@[simp, grind =]
lemma stoppedValueExt_apply (X : ℕ → Ω → ℝ) (N : Ω → WithTop ℕ) (ω : Ω) :
    stoppedValueExt X N ω =
      if N ω = ⊤ then (Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (X n ω)) atTop).toReal
      else stoppedValue X N ω := rfl

/-- **Proposition `prop:main_sequential_result` (Part 2, extended stopping time `N ≤ ∞`)**:
for any `ℱ_M`-stopping time `N : Ω → WithTop ℕ`, `stoppedValueExt T* N` is an e-variable under
every `P g` (matching Durrett's optional stopping theorem via Fatou's lemma and bounded optional
stopping). -/
theorem maxInvLRProcess_isEVariable_stoppedValueExt {M : (n : ℕ) → Ω → ℳ n}
    (hM : ∀ n, Measurable (M n)) {P Q : G → Measure Ω} [∀ g, IsProbabilityMeasure (P g)]
    [∀ g, IsProbabilityMeasure (Q g)] (hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n))
    (hfac : ∀ ⦃k n : ℕ⦄, k ≤ n → ∃ φ : ℳ n → ℳ k, Measurable φ ∧ M k = φ ∘ M n)
    (hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n))
    {N : Ω → WithTop ℕ} (hN : IsStoppingTime (maxInvFiltration M hM) N) (g : G) :
    IsEVariable (stoppedValueExt (maxInvLRProcess M P Q) N) (P g) := by
  have hTM := isTestMartingale_maxInvLRProcess hM hPinv hfac hac g
  have hSM := hTM.martingale.supermartingale
  set T := maxInvLRProcess M P Q
  let τn : ℕ → Ω → WithTop ℕ := fun n ω ↦ min (N ω) n
  have hτn (n : ℕ) : IsStoppingTime (maxInvFiltration M hM) (τn n) := hN.min_const n
  have hint_n (n : ℕ) : Integrable (stoppedValue T (τn n)) (P g) :=
    hSM.integrable_stoppedValue (hτn n) (fun _ ↦ min_le_right _ _)
  have hnn_T (n : ℕ) (ω : Ω) : 0 ≤ T n ω := maxInvLRProcess_nonneg M P Q n ω
  have hnn_ext : ∀ ω, 0 ≤ stoppedValueExt T N ω := fun ω ↦ by
    rw [stoppedValueExt_apply]; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact hnn_T _ ω
  have hmeas_T (n : ℕ) : Measurable (T n) :=
    (hTM.stronglyAdapted n).measurable.mono ((maxInvFiltration M hM).le n) le_rfl
  have hmeas_ext : Measurable (stoppedValueExt T N) := by
    rw [stoppedValueExt_def]
    exact Measurable.ite hN.measurableSet_eq_top
      ((Measurable.liminf fun n ↦ (hmeas_T n).ennreal_ofReal).ennreal_toReal)
      (measurable_stoppedValue_of_countable hmeas_T hN.measurable')
  have hlim_le : ∀ ω, ENNReal.ofReal (stoppedValueExt T N ω) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue T (τn n) ω)) atTop := fun ω ↦ by
    rw [stoppedValueExt_apply]; split_ifs with hω
    · have heq : (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue T (τn n) ω)) =
          fun n : ℕ ↦ ENNReal.ofReal (T n ω) := funext fun n ↦ by
        rw [stoppedValue_of_eq (i := n) (by simp [τn, hω])]
      rw [heq]; exact ENNReal.ofReal_toReal_le
    · lift N ω to ℕ using hω with k hk
      have hev : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (stoppedValue T (τn n) ω) = ENNReal.ofReal (stoppedValue T N ω) := by
        filter_upwards [eventually_ge_atTop k] with n hn
        have hmin : min (N ω) (n : WithTop ℕ) = N ω := by
          rw [← hk]; exact min_eq_left (WithTop.coe_le_coe.2 hn)
        simp only [stoppedValue, τn, hmin]
      rw [Filter.liminf_congr hev, Filter.liminf_const]
  have hlint : ∫⁻ ω, ENNReal.ofReal (stoppedValueExt T N ω) ∂(P g) ≤ 1 :=
    calc ∫⁻ ω, ENNReal.ofReal (stoppedValueExt T N ω) ∂(P g)
        ≤ ∫⁻ ω, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (stoppedValue T (τn n) ω))
            atTop ∂(P g) := lintegral_mono hlim_le
      _ ≤ Filter.liminf (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue T (τn n) ω) ∂(P g))
            atTop := lintegral_liminf_le' fun n ↦ (hint_n n).aemeasurable.ennreal_ofReal
      _ ≤ Filter.liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n)
            (Eventually.of_forall fun ω ↦ hnn_T _ ω)]
          have hle := hSM.expected_stoppedValue_le (hτn n) (fun _ ↦ min_le_right _ _)
          rw [hTM.integral_zero_eq_one] at hle
          exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one
      _ = 1 := Filter.liminf_const _
  have hint_ext : Integrable (stoppedValueExt T N) (P g) :=
    ⟨hmeas_ext.stronglyMeasurable.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_ext)]
      exact hlint.trans_lt ENNReal.one_lt_top⟩
  refine ⟨hint_ext, Eventually.of_forall hnn_ext, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hint_ext (Eventually.of_forall hnn_ext), ENNReal.ofReal_one]
  exact hlint

end SequentialMaxInv

/-! ### Guiding Example: Gaussian t-Test (`ex:t-test`) -/

section TTestExample

/-- The positive real scale group `(ℝ⁺, ·)` modeled as `{c : ℝ // 0 < c}` with its canonical
Mathlib `CommGroup` structure from `Mathlib.Algebra.Order.Positive.Field`. -/
abbrev ScaleGroup := {c : ℝ // 0 < c}

/-- Action of the positive scale group on the Gaussian parameter space `ℝ × ScaleGroup` by
`c • (μ, σ) = (c * μ, c * σ)`. -/
def scaleParamAction (c : ScaleGroup) (θ : ℝ × ScaleGroup) : ℝ × ScaleGroup :=
  (c.1 * θ.1, c * θ.2)

lemma scaleParamAction_def :
    scaleParamAction = fun (c : ScaleGroup) (θ : ℝ × ScaleGroup) ↦ (c.1 * θ.1, c * θ.2) := rfl

@[simp, grind =]
lemma scaleParamAction_apply (c : ScaleGroup) (θ : ℝ × ScaleGroup) :
    scaleParamAction c θ = (c.1 * θ.1, c * θ.2) := rfl

/-- Effect-size parameter `δ(μ, σ) = μ / σ` for the Gaussian t-test. -/
def tTestEffectSize (θ : ℝ × ScaleGroup) : ℝ := θ.1 / θ.2.1

lemma tTestEffectSize_def : tTestEffectSize = fun (θ : ℝ × ScaleGroup) ↦ θ.1 / θ.2.1 := rfl

@[simp, grind =]
lemma tTestEffectSize_apply (θ : ℝ × ScaleGroup) : tTestEffectSize θ = θ.1 / θ.2.1 := rfl

/-- The effect size `δ(μ, σ) = μ / σ` is maximally invariant on `ℝ × ScaleGroup` under
`scaleParamAction`. -/
theorem tTestEffectSize_maxInv (θ₁ θ₂ : ℝ × ScaleGroup) :
    tTestEffectSize θ₁ = tTestEffectSize θ₂ ↔ ∃ c : ScaleGroup, scaleParamAction c θ₁ = θ₂ := by
  constructor
  · intro h
    refine ⟨θ₂.2 * θ₁.2⁻¹, Prod.ext ?_ (by simp)⟩
    have h2 : θ₂.2.1 ≠ 0 := θ₂.2.2.ne'
    simp only [tTestEffectSize_apply] at h
    rw [scaleParamAction_apply, show (θ₂.2 * θ₁.2⁻¹ : ScaleGroup).1 = θ₂.2.1 * θ₁.2.1⁻¹ from rfl]
    calc (θ₂.2.1 * θ₁.2.1⁻¹) * θ₁.1 = θ₂.2.1 * (θ₁.1 / θ₁.2.1) := by ring
      _ = θ₂.2.1 * (θ₂.1 / θ₂.2.1) := by rw [h]
      _ = θ₂.1 := by field_simp [h2]
  · rintro ⟨c, rfl⟩
    rw [tTestEffectSize_apply, tTestEffectSize_apply, scaleParamAction_apply,
      show (c * θ₁.2 : ScaleGroup).1 = c.1 * θ₁.2.1 from rfl]
    exact (mul_div_mul_left θ₁.1 θ₁.2.1 c.2.ne').symm

/-- Coordinatewise positive scaling on `Fin (n + 1) → ℝ`. -/
def scaleDataAction {n : ℕ} (c : ScaleGroup) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ c.1 * x i

lemma scaleDataAction_def {n : ℕ} :
    scaleDataAction (n := n) = fun (c : ScaleGroup) (x : Fin (n + 1) → ℝ) i ↦ c.1 * x i := rfl

@[simp, grind =]
lemma scaleDataAction_apply {n : ℕ} (c : ScaleGroup) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    scaleDataAction c x i = c.1 * x i := rfl

/-- The maximal invariant statistic `m_n(x) = (x_0 / |x_0|, …, x_n / |x_0|)` for the scale group
acting on `Fin (n + 1) → ℝ`. -/
def tTestMaxInv {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun i ↦ x i / |x 0|

lemma tTestMaxInv_def {n : ℕ} : tTestMaxInv (n := n) = fun x i ↦ x i / |x 0| := rfl

@[simp, grind =]
lemma tTestMaxInv_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    tTestMaxInv x i = x i / |x 0| := rfl

@[fun_prop]
lemma measurable_tTestMaxInv {n : ℕ} : Measurable (tTestMaxInv (n := n)) := by
  rw [tTestMaxInv_def]; fun_prop

/-- `tTestMaxInv` is maximally invariant on `{x : Fin (n + 1) → ℝ | x 0 ≠ 0}` under
`scaleDataAction`. -/
theorem tTestMaxInv_maxInv {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x 0 ≠ 0) (hy : y 0 ≠ 0) :
    tTestMaxInv x = tTestMaxInv y ↔ ∃ c : ScaleGroup, scaleDataAction c x = y := by
  constructor
  · intro h
    refine ⟨⟨|y 0| / |x 0|, div_pos (abs_pos.mpr hy) (abs_pos.mpr hx)⟩, funext fun i ↦ ?_⟩
    have hi : x i / |x 0| = y i / |y 0| := congr_fun h i
    have hy' : |y 0| ≠ 0 := (abs_pos.mpr hy).ne'
    simp only [scaleDataAction_apply]
    calc (|y 0| / |x 0|) * x i = |y 0| * (x i / |x 0|) := by ring
      _ = |y 0| * (y i / |y 0|) := by rw [hi]
      _ = y i := by field_simp [hy']
  · rintro ⟨c, rfl⟩
    funext i
    simp only [tTestMaxInv_apply, scaleDataAction_apply, abs_mul, abs_of_pos c.2]
    exact (mul_div_mul_left (x i) |x 0| c.2.ne').symm

/-- Product Gaussian law `N(μ, σ²) ^⊗ (n + 1)` for an i.i.d. sample of size `n + 1`. -/
def tTestGaussianMeasure (n : ℕ) (θ : ℝ × ScaleGroup) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _))

lemma tTestGaussianMeasure_def (n : ℕ) (θ : ℝ × ScaleGroup) :
    tTestGaussianMeasure n θ =
      Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal θ.1 (NNReal.mk (θ.2.1 ^ 2) (sq_nonneg _)) := rfl

instance instIsProbabilityMeasure_tTestGaussianMeasure (n : ℕ) (θ : ℝ × ScaleGroup) :
    IsProbabilityMeasure (tTestGaussianMeasure n θ) := by
  rw [tTestGaussianMeasure_def]; exact Measure.pi.instIsProbabilityMeasure _

/-- **Scale invariance of the Gaussian product family**: pushing `N(μ, σ²) ^⊗ (n + 1)` forward
along `scaleDataAction c` yields `N(c μ, (c σ)²) ^⊗ (n + 1)`. -/
theorem tTestGaussianMeasure_map_scale (n : ℕ) (c : ScaleGroup) (θ : ℝ × ScaleGroup) :
    (tTestGaussianMeasure n θ).map (scaleDataAction c) =
      tTestGaussianMeasure n (scaleParamAction c θ) := by
  rw [tTestGaussianMeasure_def, tTestGaussianMeasure_def,
    show scaleDataAction (n := n) c = fun x i ↦ c.1 * x i from rfl]
  rw [Measure.pi_map_pi (f := fun _ y ↦ c.1 * y) fun _ ↦ (measurable_const_mul c.1).aemeasurable]
  congr 1; funext _
  rw [gaussianReal_map_const_mul, scaleParamAction_apply]; congr 1; ext; simp [mul_pow]

/-- The distribution of `tTestMaxInv` under `tTestGaussianMeasure n (c • θ)` is independent of the
scale factor `c : ScaleGroup`. -/
theorem tTestGaussianMeasure_map_maxInv_scale (n : ℕ) (c : ScaleGroup) (θ : ℝ × ScaleGroup) :
    (tTestGaussianMeasure n (scaleParamAction c θ)).map tTestMaxInv =
      (tTestGaussianMeasure n θ).map tTestMaxInv := by
  rw [← tTestGaussianMeasure_map_scale n c θ,
    Measure.map_map measurable_tTestMaxInv (by rw [scaleDataAction_def]; fun_prop)]
  congr 1; funext x i
  simp only [Function.comp_apply, tTestMaxInv_apply, scaleDataAction_apply, abs_mul, abs_of_pos c.2]
  exact mul_div_mul_left (x i) |x 0| c.2.ne'

private lemma absolutelyContinuous_pi_const {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    ∀ n : ℕ, (Measure.pi fun _ : Fin n ↦ μ) ≪ (Measure.pi fun _ : Fin n ↦ ν)
  | 0 => by
      have heq : (Measure.pi fun _ : Fin 0 ↦ μ) = (Measure.pi fun _ : Fin 0 ↦ ν) :=
        Measure.pi_eq fun _ _ ↦ by simp
      exact heq ▸ Measure.AbsolutelyContinuous.rfl
  | n + 1 => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have h1 := MeasurePreserving.symm e
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0)
      have h2 := MeasurePreserving.symm e
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0)
      rw [← h1.map_eq, ← h2.map_eq]
      exact (h.prod (absolutelyContinuous_pi_const h n)).map e.symm.measurable

/-- **Intended-domain sequential witness (`ex:t-test` + `prop:grow_also_av`)**: on the infinite
Gaussian sequence space `(ℕ → ℝ)` with scale-invariant null `P c = N(0, c²) ^⊗ ℕ` and alternative
`Q c = N(c δ, c²) ^⊗ ℕ`, the sequential maximal invariants `M_n(ω) = tTestMaxInv (fun i ↦ ω i)`
satisfy every hypothesis of `isTestMartingale_maxInvLRProcess`, giving a genuine test martingale
under every `P c`. -/
theorem tTestSeqGaussianWitness_isTestMartingale (δ : ℝ) :
    let M : (n : ℕ) → (ℕ → ℝ) → (Fin (n + 1) → ℝ) := fun _ ω ↦ tTestMaxInv (fun i ↦ ω i)
    let hM : ∀ n, Measurable (M n) := fun _ ↦
      measurable_tTestMaxInv.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ))
    let P : ScaleGroup → Measure (ℕ → ℝ) :=
      fun c ↦ Measure.infinitePi fun _ ↦ gaussianReal 0 (NNReal.mk (c.1 ^ 2) (sq_nonneg _))
    let Q : ScaleGroup → Measure (ℕ → ℝ) :=
      fun c ↦ Measure.infinitePi fun _ ↦ gaussianReal (c.1 * δ) (NNReal.mk (c.1 ^ 2) (sq_nonneg _))
    ∀ c : ScaleGroup, IsTestMartingale (maxInvLRProcess M P Q) (maxInvFiltration M hM) (P c) := by
  intro M hM P Q c
  have hrest : ∀ n : ℕ, Measurable (fun ω : ℕ → ℝ ↦ fun i : Fin (n + 1) ↦ ω i) := fun _ ↦
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  have hproj : ∀ (μ : ℝ) (s : ScaleGroup) (n : ℕ),
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal μ (NNReal.mk (s.1 ^ 2) (sq_nonneg _))).map
        (fun ω : ℕ → ℝ ↦ fun i : Fin (n + 1) ↦ ω i) =
      tTestGaussianMeasure n (μ, s) := fun μ s n ↦ by
    rw [tTestGaussianMeasure_def, ← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  have hPinv : ∀ g n, (P g).map (M n) = (P 1).map (M n) := fun g n ↦ by
    have hcomp : M n = tTestMaxInv ∘ (fun ω : ℕ → ℝ ↦ fun i : Fin (n + 1) ↦ ω i) := rfl
    rw [hcomp, ← Measure.map_map measurable_tTestMaxInv (hrest n),
      ← Measure.map_map measurable_tTestMaxInv (hrest n), hproj 0 g n, hproj 0 1 n]
    simpa [scaleParamAction_apply] using
      tTestGaussianMeasure_map_maxInv_scale n g (0, (1 : ScaleGroup))
  have hfac : ∀ ⦃k n : ℕ⦄, k ≤ n →
      ∃ φ : (Fin (n + 1) → ℝ) → (Fin (k + 1) → ℝ), Measurable φ ∧ M k = φ ∘ M n := fun k n hkn ↦
    ⟨fun y i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hkn)⟩,
      Measurable.of_eval fun _ ↦ measurable_pi_apply _,
      funext fun ω ↦ funext fun i ↦ rfl⟩
  have hac : ∀ n, (Q 1).map (M n) ≪ (P 1).map (M n) := fun n ↦ by
    have hcomp : M n = tTestMaxInv ∘ (fun ω : ℕ → ℝ ↦ fun i : Fin (n + 1) ↦ ω i) := rfl
    rw [hcomp, ← Measure.map_map measurable_tTestMaxInv (hrest n),
      ← Measure.map_map measurable_tTestMaxInv (hrest n),
      hproj ((1 : ScaleGroup).1 * δ) 1 n, hproj 0 1 n]
    refine Measure.AbsolutelyContinuous.map ?_ measurable_tTestMaxInv
    rw [tTestGaussianMeasure_def, tTestGaussianMeasure_def]
    have hv : (NNReal.mk ((1 : ScaleGroup).1 ^ 2) (sq_nonneg _) : ℝ≥0) ≠ 0 := by
      intro h; have : (1 : ℝ) ^ 2 = 0 := congr_arg Subtype.val h; norm_num at this
    exact absolutelyContinuous_pi_const
      ((gaussianReal_absolutelyContinuous _ hv).trans (gaussianReal_absolutelyContinuous' _ hv))
      (n + 1)
  exact isTestMartingale_maxInvLRProcess hM hPinv hfac hac c

/-- Right-Haar marginal likelihood integral for the Gaussian t-test (`dσ / σ` on `(0, ∞)`). -/
def tTestHaarIntegral (n : ℕ) (δ : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∫ σ in Ioi (0 : ℝ),
    σ ^ (-((n + 1 : ℕ) + 1 : ℝ)) *
      Real.exp (-((n + 1 : ℕ) : ℝ) / 2 *
        ((sampleMean x / σ - δ) ^ 2 + sampleSumSqDev x / (((n + 1 : ℕ) : ℝ) * σ ^ 2)))

lemma tTestHaarIntegral_def (n : ℕ) (δ : ℝ) (x : Fin (n + 1) → ℝ) :
    tTestHaarIntegral n δ x =
      ∫ σ in Ioi (0 : ℝ),
        σ ^ (-((n + 1 : ℕ) + 1 : ℝ)) *
          Real.exp (-((n + 1 : ℕ) : ℝ) / 2 *
            ((sampleMean x / σ - δ) ^ 2 + sampleSumSqDev x / (((n + 1 : ℕ) : ℝ) * σ ^ 2))) := rfl

/-- Right-Haar Bayes factor `T^*_n(x) = tTestHaarIntegral n δ₁ x / tTestHaarIntegral n δ₀ x`. -/
def tTestHaarBayesFactor (n : ℕ) (δ₁ δ₀ : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  tTestHaarIntegral n δ₁ x / tTestHaarIntegral n δ₀ x

lemma tTestHaarBayesFactor_def (n : ℕ) (δ₁ δ₀ : ℝ) (x : Fin (n + 1) → ℝ) :
    tTestHaarBayesFactor n δ₁ δ₀ x = tTestHaarIntegral n δ₁ x / tTestHaarIntegral n δ₀ x := rfl

@[simp, grind =]
lemma tTestHaarBayesFactor_apply (n : ℕ) (δ₁ δ₀ : ℝ) (x : Fin (n + 1) → ℝ) :
    tTestHaarBayesFactor n δ₁ δ₀ x = tTestHaarIntegral n δ₁ x / tTestHaarIntegral n δ₀ x := rfl

/-- Under positive rescaling `x ↦ c • x`, `tTestHaarIntegral` transforms homogeneously of degree
`-(n + 1)`. -/
theorem tTestHaarIntegral_scale (n : ℕ) (δ : ℝ) (c : ScaleGroup) (x : Fin (n + 1) → ℝ) :
    tTestHaarIntegral n δ (scaleDataAction c x) =
      c.1 ^ (-((n + 1 : ℕ) : ℝ)) * tTestHaarIntegral n δ x := by
  rw [tTestHaarIntegral_def, tTestHaarIntegral_def]
  have hmean : sampleMean (scaleDataAction c x) = c.1 * sampleMean x := by
    simpa [scaleDataAction_def] using sampleMean_const_mul c.1 x
  have hssq : sampleSumSqDev (scaleDataAction c x) = c.1 ^ 2 * sampleSumSqDev x := by
    simpa [scaleDataAction_def] using sampleSumSqDev_const_mul c.1 x
  let g : ℝ → ℝ := fun u ↦
    u ^ (-((n + 1 : ℕ) + 1 : ℝ)) *
      Real.exp (-((n + 1 : ℕ) : ℝ) / 2 *
        ((sampleMean x / u - δ) ^ 2 + sampleSumSqDev x / (((n + 1 : ℕ) : ℝ) * u ^ 2)))
  have hcongr : ∫ σ in Ioi (0 : ℝ),
      σ ^ (-((n + 1 : ℕ) + 1 : ℝ)) *
        Real.exp (-((n + 1 : ℕ) : ℝ) / 2 *
          ((sampleMean (scaleDataAction c x) / σ - δ) ^ 2 +
            sampleSumSqDev (scaleDataAction c x) / (((n + 1 : ℕ) : ℝ) * σ ^ 2))) =
      ∫ σ in Ioi (0 : ℝ), c.1 ^ (-((n + 1 : ℕ) : ℝ)) * (c.1⁻¹ * g (c.1⁻¹ * σ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
    have hc : 0 < c.1 := c.2
    have hσ0 : 0 < σ := hσ
    have hpow : σ ^ (-((n + 1 : ℕ) + 1 : ℝ)) =
        c.1 ^ (-((n + 1 : ℕ) : ℝ)) * (c.1⁻¹ * (c.1⁻¹ * σ) ^ (-((n + 1 : ℕ) + 1 : ℝ))) := by
      rw [Real.mul_rpow (inv_pos.mpr hc).le hσ0.le, Real.inv_rpow hc.le,
        ← Real.rpow_neg hc.le, ← Real.rpow_neg_one c.1, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add hc, ← Real.rpow_add hc,
        show -((n + 1 : ℕ) : ℝ) + -1 + -(-((n + 1 : ℕ) + 1 : ℝ)) = 0 by ring,
        Real.rpow_zero, one_mul]
    have harg1 : sampleMean (scaleDataAction c x) / σ = sampleMean x / (c.1⁻¹ * σ) := by
      rw [hmean]; field_simp [hc.ne', hσ0.ne']
    have harg2 : sampleSumSqDev (scaleDataAction c x) / (((n + 1 : ℕ) : ℝ) * σ ^ 2) =
        sampleSumSqDev x / (((n + 1 : ℕ) : ℝ) * (c.1⁻¹ * σ) ^ 2) := by
      rw [hssq]; field_simp [hc.ne', hσ0.ne']
    simp only [g, harg1, harg2]; rw [hpow]; ring
  have hsub' := MeasureTheory.integral_comp_mul_left_Ioi g 0 (inv_pos.mpr c.2)
  simp only [mul_zero, smul_eq_mul, inv_inv] at hsub'
  rw [hcongr, integral_const_mul, integral_const_mul, hsub', inv_mul_cancel_left₀ c.2.ne']

/-- The right-Haar Bayes factor `tTestHaarBayesFactor` is scale-invariant under
`scaleDataAction`. -/
theorem tTestHaarBayesFactor_scale (n : ℕ) (δ₁ δ₀ : ℝ) (c : ScaleGroup) (x : Fin (n + 1) → ℝ) :
    tTestHaarBayesFactor n δ₁ δ₀ (scaleDataAction c x) = tTestHaarBayesFactor n δ₁ δ₀ x := by
  rw [tTestHaarBayesFactor_apply, tTestHaarBayesFactor_apply, tTestHaarIntegral_scale,
    tTestHaarIntegral_scale]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos c.2 _).ne'

/-- The Gaussian t-statistic `sampleMean x / √(sampleSumSqDev x / (n + 1))`. -/
def tTestStatistic {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  sampleMean x / Real.sqrt (sampleSumSqDev x / ((n + 1 : ℕ) : ℝ))

lemma tTestStatistic_def {n : ℕ} :
    tTestStatistic (n := n) =
      fun x ↦ sampleMean x / Real.sqrt (sampleSumSqDev x / ((n + 1 : ℕ) : ℝ)) := rfl

@[simp, grind =]
lemma tTestStatistic_apply {n : ℕ} (x : Fin (n + 1) → ℝ) :
    tTestStatistic x = sampleMean x / Real.sqrt (sampleSumSqDev x / ((n + 1 : ℕ) : ℝ)) := rfl

/-- `tTestStatistic` is scale-invariant under `scaleDataAction`. -/
theorem tTestStatistic_scale {n : ℕ} (c : ScaleGroup) (x : Fin (n + 1) → ℝ) :
    tTestStatistic (scaleDataAction c x) = tTestStatistic x := by
  rw [tTestStatistic_apply, tTestStatistic_apply,
    show sampleMean (scaleDataAction c x) = c.1 * sampleMean x by
      simpa [scaleDataAction_def] using sampleMean_const_mul c.1 x,
    show sampleSumSqDev (scaleDataAction c x) = c.1 ^ 2 * sampleSumSqDev x by
      simpa [scaleDataAction_def] using sampleSumSqDev_const_mul c.1 x,
    mul_div_assoc (c.1 ^ 2), Real.sqrt_mul (sq_nonneg c.1), Real.sqrt_sq c.2.le]
  exact mul_div_mul_left _ _ c.2.ne'

/-- On the sufficient statistic space `(μ̂, σ̂) ∈ ℝ × ScaleGroup`, the ratio `μ̂ / σ̂` is maximally
invariant under the induced scale action `(μ̂, σ̂) ↦ (c μ̂, c σ̂)`. -/
theorem tTestStatistic_maxInv_on_sufficient (s₁ s₂ : ℝ × ScaleGroup) :
    s₁.1 / s₁.2.1 = s₂.1 / s₂.2.1 ↔ ∃ c : ScaleGroup, scaleParamAction c s₁ = s₂ :=
  tTestEffectSize_maxInv s₁ s₂

private lemma integral_rpow_neg_exp_inv_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ σ in Ioi (0 : ℝ), σ ^ (-(2 * a + 1)) * Real.exp (-r * σ ^ (-2 : ℝ)) =
      (1 / 2 : ℝ) * (1 / r) ^ a * Real.Gamma a := by
  let g : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (y ^ (a - 1) * Real.exp (-(r * y)))
  have hsub := MeasureTheory.integral_comp_rpow_Ioi g (p := (-2 : ℝ)) (by norm_num)
  have hlhs : ∫ σ in Ioi (0 : ℝ), σ ^ (-(2 * a + 1)) * Real.exp (-r * σ ^ (-2 : ℝ)) =
      ∫ σ in Ioi (0 : ℝ), (|(-2 : ℝ)| * σ ^ (-2 - 1 : ℝ)) • g (σ ^ (-2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
    simp only [g, smul_eq_mul]
    rw [show |(-2 : ℝ)| = 2 by norm_num, ← Real.rpow_mul hσ.le]
    have hmul : σ ^ (-2 - 1 : ℝ) * σ ^ (-2 * (a - 1)) = σ ^ (-(2 * a + 1)) := by
      rw [← Real.rpow_add hσ]; congr 1; ring
    rw [show -(r * σ ^ (-2 : ℝ)) = -r * σ ^ (-2 : ℝ) by ring, ← hmul]; ring
  rw [hlhs, hsub]
  simp only [g]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, mul_assoc]

/-- Explicit evaluation of the `δ = 0` right-Haar integral when `0 < ∑ i, x i ^ 2`. -/
theorem tTestHaarIntegral_zero_eq (n : ℕ) {x : Fin (n + 1) → ℝ}
    (hx : 0 < ∑ i : Fin (n + 1), x i ^ 2) :
    tTestHaarIntegral n 0 x =
      (1 / 2 : ℝ) * (2 / (∑ i : Fin (n + 1), x i ^ 2)) ^ (((n + 1 : ℕ) : ℝ) / 2) *
        Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) := by
  set S : ℝ := ∑ i : Fin (n + 1), x i ^ 2
  have hdecomp : S = sampleSumSqDev x + ((n + 1 : ℕ) : ℝ) * sampleMean x ^ 2 := by
    simpa [S] using sum_sq_eq_sumSqDev_add_mul_sampleMean_sq x
  have hrew : tTestHaarIntegral n 0 x =
      ∫ σ in Ioi (0 : ℝ),
        σ ^ (-(2 * (((n + 1 : ℕ) : ℝ) / 2) + 1)) * Real.exp (-(S / 2) * σ ^ (-2 : ℝ)) := by
    rw [tTestHaarIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [show -((n + 1 : ℕ) + 1 : ℝ) = -(2 * (((n + 1 : ℕ) : ℝ) / 2) + 1) by ring]; congr 2
    rw [show σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ by rw [Real.rpow_neg hσ.le, Real.rpow_two], hdecomp]
    field_simp [hn, hσ.ne']; ring
  rw [hrew, integral_rpow_neg_exp_inv_sq (by positivity) (by positivity), one_div_div]

/-- Explicit positivity of `tTestHaarIntegral n 0 x` when `0 < ∑ i, x i ^ 2`. -/
lemma tTestHaarIntegral_zero_pos (n : ℕ) {x : Fin (n + 1) → ℝ}
    (hx : 0 < ∑ i : Fin (n + 1), x i ^ 2) : 0 < tTestHaarIntegral n 0 x := by
  rw [tTestHaarIntegral_zero_eq n hx]; positivity

/-- The literal printed integrand of display `eq:ttesthaar` in `HaarPaper.tex`, which writes
`1 / σ` instead of `σ ^ (-(n + 1))` and `sampleMean x * σ` instead of `sampleMean x / σ`. -/
def tTestHaarPrintedIntegrand (n : ℕ) (δ : ℝ) (x : Fin (n + 1) → ℝ) (σ : ℝ) : ℝ :=
  (1 / σ) *
    Real.exp (-((n + 1 : ℕ) : ℝ) / 2 *
      ((sampleMean x * σ - δ) ^ 2 + sampleSumSqDev x / (((n + 1 : ℕ) : ℝ) * σ ^ 2)))

lemma tTestHaarPrintedIntegrand_def (n : ℕ) (δ : ℝ) (x : Fin (n + 1) → ℝ) :
    tTestHaarPrintedIntegrand n δ x = fun σ ↦
      (1 / σ) *
        Real.exp (-((n + 1 : ℕ) : ℝ) / 2 *
          ((sampleMean x * σ - δ) ^ 2 + sampleSumSqDev x / (((n + 1 : ℕ) : ℝ) * σ ^ 2))) := rfl

@[simp, grind =]
lemma tTestHaarPrintedIntegrand_apply (n : ℕ) (δ : ℝ) (x : Fin (n + 1) → ℝ) (σ : ℝ) :
    tTestHaarPrintedIntegrand n δ x σ =
      (1 / σ) *
        Real.exp (-((n + 1 : ℕ) : ℝ) / 2 *
          ((sampleMean x * σ - δ) ^ 2 + sampleSumSqDev x / (((n + 1 : ℕ) : ℝ) * σ ^ 2))) := rfl

/-- **Erratum counterexample (`eq:ttesthaar`)**: whenever `sampleMean x = 0`, the literal printed
integrand of display `eq:ttesthaar` in `HaarPaper.tex` is not integrable on `(0, ∞)` for any
`δ : ℝ` (on `(1, ∞)`, it dominates a positive constant multiple of `σ⁻¹`). -/
theorem not_integrableOn_tTestHaarPrintedIntegrand_of_sampleMean_eq_zero {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : sampleMean x = 0) (δ : ℝ) :
    ¬ IntegrableOn (tTestHaarPrintedIntegrand n δ x) (Ioi (0 : ℝ)) := by
  intro hint
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  set C : ℝ := Real.exp (-N / 2 * (δ ^ 2 + sampleSumSqDev x / N))
  have hC : 0 < C := Real.exp_pos _
  have h1 : IntegrableOn (fun σ ↦ C⁻¹ * tTestHaarPrintedIntegrand n δ x σ) (Ioi (1 : ℝ)) :=
    (hint.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C⁻¹
  have hinv : IntegrableOn (·⁻¹) (Ioi (1 : ℝ)) := by
    refine h1.mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    have hσ1 : 1 < σ := hσ
    have hσ0 : 0 < σ := zero_lt_one.trans hσ1
    have hsq : 1 ≤ σ ^ 2 := by nlinarith
    have hdiv : sampleSumSqDev x / (N * σ ^ 2) ≤ sampleSumSqDev x / N :=
      div_le_div_of_nonneg_left (sampleSumSqDev_nonneg x) hN (le_mul_of_one_le_right hN.le hsq)
    have hexp : C ≤ Real.exp (-N / 2 * ((sampleMean x * σ - δ) ^ 2 +
        sampleSumSqDev x / (N * σ ^ 2))) := by
      refine Real.exp_le_exp.mpr ?_
      rw [hx, zero_mul, zero_sub, neg_sq]
      nlinarith
    have hdom : σ⁻¹ ≤ C⁻¹ * tTestHaarPrintedIntegrand n δ x σ := by
      rw [tTestHaarPrintedIntegrand_apply, one_div]
      calc σ⁻¹ = C⁻¹ * (σ⁻¹ * C) := by field_simp [hC.ne']
        _ ≤ C⁻¹ * (σ⁻¹ * Real.exp (-N / 2 * ((sampleMean x * σ - δ) ^ 2 +
              sampleSumSqDev x / (N * σ ^ 2)))) := by gcongr
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hσ0.le)]
    exact hdom
  exact not_integrableOn_Ioi_inv hinv

/-- Concrete witness for display `eq:ttesthaar`: at `n = 2`, `x = ![1, -1]`, and `δ = 0`, the
literal printed integrand `(1 / σ) * exp (-1 / σ²)` is not integrable on `(0, ∞)`. -/
theorem not_integrableOn_tTestHaarPrintedIntegrand_witness :
    ¬ IntegrableOn (tTestHaarPrintedIntegrand 1 0 ![1, -1]) (Ioi (0 : ℝ)) :=
  not_integrableOn_tTestHaarPrintedIntegrand_of_sampleMean_eq_zero
    (by simp [sampleMean_apply, Fin.sum_univ_two]) 0

end TTestExample

/-! ### Appendix B: Analytical derivation of `T̃₁`, `T̃₂` and the filtration counterexample -/

section FiltrationCounterexample

/-- Closed-form two-sample Gaussian-mixture Bayes factor from Appendix B:
`tildeT2 κ x₁ x₂ = √(2 κ² + 1) * (x₁² + x₂²) / (κ² (x₁ - x₂)² + (x₁² + x₂²))`. -/
def tildeT2 (κ x₁ x₂ : ℝ) : ℝ :=
  Real.sqrt (2 * κ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2) / (κ ^ 2 * (x₁ - x₂) ^ 2 + (x₁ ^ 2 + x₂ ^ 2))

lemma tildeT2_def :
    tildeT2 = fun κ x₁ x₂ ↦
      Real.sqrt (2 * κ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2) /
        (κ ^ 2 * (x₁ - x₂) ^ 2 + (x₁ ^ 2 + x₂ ^ 2)) := rfl

@[simp, grind =]
lemma tildeT2_apply (κ x₁ x₂ : ℝ) :
    tildeT2 κ x₁ x₂ =
      Real.sqrt (2 * κ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2) /
        (κ ^ 2 * (x₁ - x₂) ^ 2 + (x₁ ^ 2 + x₂ ^ 2)) := rfl

lemma tildeT2_nonneg (κ x₁ x₂ : ℝ) : 0 ≤ tildeT2 κ x₁ x₂ := by rw [tildeT2_apply]; positivity

lemma tildeT2_le_sqrt (κ x₁ x₂ : ℝ) : tildeT2 κ x₁ x₂ ≤ Real.sqrt (2 * κ ^ 2 + 1) := by
  rw [tildeT2_apply]
  by_cases h0 : x₁ ^ 2 + x₂ ^ 2 = 0
  · simp [h0]
  · have hpos : 0 < x₁ ^ 2 + x₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hden : x₁ ^ 2 + x₂ ^ 2 ≤ κ ^ 2 * (x₁ - x₂) ^ 2 + (x₁ ^ 2 + x₂ ^ 2) := by
      linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg (x₁ - x₂))]
    rw [div_le_iff₀ (hpos.trans_le hden)]
    exact mul_le_mul_of_nonneg_left hden (Real.sqrt_nonneg _)

lemma tildeT2_neg_neg (κ x₁ x₂ : ℝ) : tildeT2 κ (-x₁) (-x₂) = tildeT2 κ x₁ x₂ := by
  simp only [tildeT2_apply]; congr 1 <;> ring

/-- Gaussian mixture of `tTestHaarBayesFactor n δ₁ 0 x` under `δ₁ ~ N(0, κ²)` (Appendix B). -/
def tTestMixedBF (n : ℕ) (κ : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∫ δ₁, tTestHaarBayesFactor n δ₁ 0 x ∂(gaussianReal 0 (NNReal.mk (κ ^ 2) (sq_nonneg _)))

lemma tTestMixedBF_def (n : ℕ) (κ : ℝ) (x : Fin (n + 1) → ℝ) :
    tTestMixedBF n κ x =
      ∫ δ₁, tTestHaarBayesFactor n δ₁ 0 x ∂(gaussianReal 0 (NNReal.mk (κ ^ 2) (sq_nonneg _))) :=
  rfl

private lemma gaussian_shift_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℝ) :
    ∫ δ : ℝ, (1 / Real.sqrt (2 * Real.pi * b)) * Real.exp (-(δ ^ 2) / (2 * b)) *
        Real.exp (-a / 2 * (m - δ) ^ 2) =
      (1 / Real.sqrt (a * b + 1)) * Real.exp (-(a / (2 * (a * b + 1))) * m ^ 2) := by
  have hab : 0 < a * b + 1 := by positivity
  set c : ℝ := (a * b + 1) / (2 * b)
  set μ : ℝ := a * b / (a * b + 1) * m
  have hcomp : ∀ δ : ℝ,
      -(δ ^ 2) / (2 * b) + (-a / 2 * (m - δ) ^ 2) =
        -(a / (2 * (a * b + 1))) * m ^ 2 + (-c * (δ - μ) ^ 2) := fun δ ↦ by
    simp only [c, μ]; field_simp [hb.ne', hab.ne']; ring
  have hrew : ∀ δ : ℝ,
      (1 / Real.sqrt (2 * Real.pi * b)) * Real.exp (-(δ ^ 2) / (2 * b)) *
        Real.exp (-a / 2 * (m - δ) ^ 2) =
      ((1 / Real.sqrt (2 * Real.pi * b)) * Real.exp (-(a / (2 * (a * b + 1))) * m ^ 2)) *
        Real.exp (-c * (δ - μ) ^ 2) := fun δ ↦ by
    rw [mul_assoc, ← Real.exp_add, hcomp δ, Real.exp_add]; ring
  simp_rw [hrew]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-c * u ^ 2)) μ,
    integral_gaussian]
  have hsqrt : (1 / Real.sqrt (2 * Real.pi * b)) * Real.sqrt (Real.pi / c) =
      1 / Real.sqrt (a * b + 1) := by
    rw [show Real.pi / c = (2 * Real.pi * b) / (a * b + 1) by
        simp only [c]; field_simp [hb.ne', hab.ne'],
      Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt (2 * Real.pi * b) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt (a * b + 1) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
    field_simp [h1, h2]
  rw [mul_right_comm, hsqrt]

private lemma tTestMixedBF_num_eq (n : ℕ) {κ : ℝ} (hκ : 0 < κ) {x : Fin (n + 1) → ℝ}
    (hx : 0 < ∑ i : Fin (n + 1), x i ^ 2) :
    let N : ℝ := ((n + 1 : ℕ) : ℝ)
    let Q : ℝ := sampleSumSqDev x + N * sampleMean x ^ 2 / (N * κ ^ 2 + 1)
    ∫ δ₁, tTestHaarIntegral n δ₁ x ∂(gaussianReal 0 (NNReal.mk (κ ^ 2) (sq_nonneg _))) =
      (1 / Real.sqrt (N * κ ^ 2 + 1)) * ((1 / 2 : ℝ) * (2 / Q) ^ (N / 2) * Real.Gamma (N / 2)) := by
  intro N Q
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  set SS : ℝ := sampleSumSqDev x
  set xb : ℝ := sampleMean x
  set v : ℝ≥0 := NNReal.mk (κ ^ 2) (sq_nonneg _)
  have hv : v ≠ 0 := fun h ↦ (sq_pos_of_pos hκ).ne' (congr_arg Subtype.val h)
  have hNK : 0 < N * κ ^ 2 + 1 := by positivity
  have hQ : 0 < Q := by
    have hdecomp : ∑ i : Fin (n + 1), x i ^ 2 = SS + N * xb ^ 2 := by
      simpa [SS, N, xb] using sum_sq_eq_sumSqDev_add_mul_sampleMean_sq x
    have hSS : 0 ≤ SS := sampleSumSqDev_nonneg x
    have hQge : (∑ i : Fin (n + 1), x i ^ 2) / (N * κ ^ 2 + 1) ≤ Q := by
      rw [hdecomp, add_div]
      have : SS / (N * κ ^ 2 + 1) ≤ SS :=
        div_le_self hSS (by linarith [mul_pos hN (sq_pos_of_pos hκ)])
      dsimp only [Q]; linarith
    exact (div_pos hx hNK).trans_le hQge
  let F : ℝ → ℝ → ℝ := fun δ₁ σ ↦
    gaussianPDFReal 0 v δ₁ *
      (σ ^ (-(N + 1)) * Real.exp (-N / 2 * ((xb / σ - δ₁) ^ 2 + SS / (N * σ ^ 2))))
  have hF_nn : ∀ δ₁ σ, 0 < σ → 0 ≤ F δ₁ σ := fun δ₁ σ hσ ↦ by
    have hg := gaussianPDFReal_nonneg 0 v δ₁
    have hp : 0 ≤ σ ^ (-(N + 1)) := Real.rpow_nonneg hσ.le _
    dsimp only [F]; positivity
  have hF_meas : Measurable (Function.uncurry F) := by
    change Measurable fun p : ℝ × ℝ ↦ gaussianPDFReal 0 v p.1 *
      (p.2 ^ (-(N + 1)) * Real.exp (-N / 2 * ((xb / p.2 - p.1) ^ 2 + SS / (N * p.2 ^ 2))))
    fun_prop
  have hinner_δ : ∀ σ : ℝ, 0 < σ →
      ∫ δ₁, F δ₁ σ = (1 / Real.sqrt (N * κ ^ 2 + 1)) *
        (σ ^ (-(2 * (N / 2) + 1)) * Real.exp (-(Q / 2) * σ ^ (-2 : ℝ))) := fun σ hσ ↦ by
    have hrew : ∀ δ₁ : ℝ, F δ₁ σ = (σ ^ (-(N + 1)) * Real.exp (-SS / (2 * σ ^ 2))) *
        ((1 / Real.sqrt (2 * Real.pi * κ ^ 2)) * Real.exp (-(δ₁ ^ 2) / (2 * κ ^ 2)) *
          Real.exp (-N / 2 * (xb / σ - δ₁) ^ 2)) := fun δ₁ ↦ by
      dsimp only [F]; rw [gaussianPDFReal_def]; dsimp only
      rw [show (v : ℝ) = κ ^ 2 from rfl, sub_zero,
        show -N / 2 * ((xb / σ - δ₁) ^ 2 + SS / (N * σ ^ 2)) =
          -SS / (2 * σ ^ 2) + -N / 2 * (xb / σ - δ₁) ^ 2 by field_simp [hN.ne', hσ.ne']; ring,
        Real.exp_add, one_div]; ring
    simp_rw [hrew]
    rw [integral_const_mul, gaussian_shift_integral hN (sq_pos_of_pos hκ) (xb / σ)]
    have hexp : -SS / (2 * σ ^ 2) + -(N / (2 * (N * κ ^ 2 + 1))) * (xb / σ) ^ 2 =
        -(Q / 2) * σ ^ (-2 : ℝ) := by
      rw [show σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ by rw [Real.rpow_neg hσ.le, Real.rpow_two]]
      dsimp only [Q]; field_simp [hσ.ne', hNK.ne']; ring
    rw [show -(N + 1) = -(2 * (N / 2) + 1) by ring]
    calc σ ^ (-(2 * (N / 2) + 1)) * Real.exp (-SS / (2 * σ ^ 2)) *
          (1 / Real.sqrt (N * κ ^ 2 + 1) *
            Real.exp (-(N / (2 * (N * κ ^ 2 + 1))) * (xb / σ) ^ 2))
        = (1 / Real.sqrt (N * κ ^ 2 + 1)) * (σ ^ (-(2 * (N / 2) + 1)) *
            (Real.exp (-SS / (2 * σ ^ 2)) *
              Real.exp (-(N / (2 * (N * κ ^ 2 + 1))) * (xb / σ) ^ 2))) := by ring
      _ = (1 / Real.sqrt (N * κ ^ 2 + 1)) *
            (σ ^ (-(2 * (N / 2) + 1)) * Real.exp (-(Q / 2) * σ ^ (-2 : ℝ))) := by
          rw [← Real.exp_add, hexp]
  have houter_σ : ∫ σ in Ioi (0 : ℝ),
      σ ^ (-(2 * (N / 2) + 1)) * Real.exp (-(Q / 2) * σ ^ (-2 : ℝ)) =
      (1 / 2 : ℝ) * (2 / Q) ^ (N / 2) * Real.Gamma (N / 2) := by
    rw [integral_rpow_neg_exp_inv_sq (by positivity) (by positivity), one_div_div]
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm.aemeasurable]
    have hlint_δ : ∀ σ ∈ Ioi (0 : ℝ), ∫⁻ δ₁, ‖Function.uncurry F (δ₁, σ)‖ₑ =
        ENNReal.ofReal ((1 / Real.sqrt (N * κ ^ 2 + 1)) *
          (σ ^ (-(2 * (N / 2) + 1)) * Real.exp (-(Q / 2) * σ ^ (-2 : ℝ)))) := fun σ hσ ↦ by
      have hcongr : ∫⁻ δ₁, ‖Function.uncurry F (δ₁, σ)‖ₑ = ∫⁻ δ₁, ENNReal.ofReal (F δ₁ σ) :=
        lintegral_congr fun δ₁ ↦ Real.eNorm_eq_ofReal (hF_nn δ₁ σ hσ)
      have hint_δ : Integrable (fun δ₁ ↦ F δ₁ σ) := by
        refine ((integrable_gaussianPDFReal 0 v).const_mul (σ ^ (-(N + 1)))).mono'
          (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Eventually.of_forall fun δ₁ ↦ ?_)
        rw [Real.norm_of_nonneg (hF_nn δ₁ σ hσ)]
        have hexp : Real.exp (-N / 2 * ((xb / σ - δ₁) ^ 2 + SS / (N * σ ^ 2))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ (xb / σ - δ₁) ^ 2 + SS / (N * σ ^ 2) :=
            add_nonneg (sq_nonneg _) (div_nonneg (sampleSumSqDev_nonneg x) (by positivity))
          nlinarith
        have h1 := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hσ.le (-(N + 1)))
        simpa [F, mul_comm] using mul_le_mul_of_nonneg_left h1 (gaussianPDFReal_nonneg 0 v δ₁)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_δ
        (Eventually.of_forall fun δ₁ ↦ hF_nn δ₁ σ hσ), hinner_δ σ hσ]
    have hint_outer : IntegrableOn
        (fun σ ↦ (1 / Real.sqrt (N * κ ^ 2 + 1)) *
          (σ ^ (-(2 * (N / 2) + 1)) * Real.exp (-(Q / 2) * σ ^ (-2 : ℝ)))) (Ioi 0) := by
      have hpos : 0 < (1 / 2 : ℝ) * (2 / Q) ^ (N / 2) * Real.Gamma (N / 2) := by positivity
      refine Integrable.const_mul
        (by by_contra hnot; exact (houter_σ ▸ hpos.ne') (integral_undef hnot)) _
    rw [setLIntegral_congr_fun measurableSet_Ioi hlint_δ,
      ← ofReal_integral_eq_lintegral_ofReal hint_outer
        (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ ↦ by
          have hp : 0 ≤ σ ^ (-(2 * (N / 2) + 1)) := Real.rpow_nonneg hσ.le _; positivity)]
    exact ENNReal.ofReal_lt_top
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hrew_l : ∀ δ₁, gaussianPDFReal 0 v δ₁ • tTestHaarIntegral n δ₁ x =
      ∫ σ in Ioi (0 : ℝ), F δ₁ σ := fun δ₁ ↦ by
    rw [tTestHaarIntegral_def, smul_eq_mul, ← integral_const_mul]
  simp_rw [hrew_l]
  rw [integral_integral_swap hF_int,
    setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ hinner_δ σ hσ,
    integral_const_mul, houter_σ]

/-- Closed-form analytical formula for `tTestMixedBF n κ x` when `κ > 0` and `∑ i, x i ^ 2 > 0`. -/
theorem tTestMixedBF_eq_closed_form (n : ℕ) {κ : ℝ} (hκ : 0 < κ) {x : Fin (n + 1) → ℝ}
    (hx : 0 < ∑ i : Fin (n + 1), x i ^ 2) :
    tTestMixedBF n κ x =
      (1 / Real.sqrt (((n + 1 : ℕ) : ℝ) * κ ^ 2 + 1)) *
        ((∑ i : Fin (n + 1), x i ^ 2) /
          (sampleSumSqDev x +
            ((n + 1 : ℕ) : ℝ) * sampleMean x ^ 2 / (((n + 1 : ℕ) : ℝ) * κ ^ 2 + 1))) ^
          (((n + 1 : ℕ) : ℝ) / 2) := by
  set N : ℝ := ((n + 1 : ℕ) : ℝ)
  set S : ℝ := ∑ i : Fin (n + 1), x i ^ 2
  set Q : ℝ := sampleSumSqDev x + N * sampleMean x ^ 2 / (N * κ ^ 2 + 1)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hNK : 0 < N * κ ^ 2 + 1 := by positivity
  have hQ : 0 < Q := by
    have hdecomp : S = sampleSumSqDev x + N * sampleMean x ^ 2 := by
      simpa [S, N] using sum_sq_eq_sumSqDev_add_mul_sampleMean_sq x
    have hQge : S / (N * κ ^ 2 + 1) ≤ Q := by
      rw [hdecomp, add_div]
      have : sampleSumSqDev x / (N * κ ^ 2 + 1) ≤ sampleSumSqDev x :=
        div_le_self (sampleSumSqDev_nonneg x) (by linarith [mul_pos hN (sq_pos_of_pos hκ)])
      dsimp only [Q]; linarith
    exact (div_pos hx hNK).trans_le hQge
  rw [tTestMixedBF_def]
  simp_rw [tTestHaarBayesFactor_apply, div_eq_mul_inv]
  rw [integral_mul_const, tTestMixedBF_num_eq n hκ hx, tTestHaarIntegral_zero_eq n hx]
  have hΓ : Real.Gamma (N / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (2 / Q) ^ (N / 2) / (2 / S) ^ (N / 2) = (S / Q) ^ (N / 2) := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1; field_simp [hQ.ne', hx.ne']
  have hdiv : (1 / Real.sqrt (N * κ ^ 2 + 1)) * ((1 / 2) * (2 / Q) ^ (N / 2) * Real.Gamma (N / 2)) *
      ((1 / 2) * (2 / S) ^ (N / 2) * Real.Gamma (N / 2))⁻¹ =
      (1 / Real.sqrt (N * κ ^ 2 + 1)) * ((2 / Q) ^ (N / 2) / (2 / S) ^ (N / 2)) := by
    field_simp [hΓ]
  rw [hdiv, hpow]; simp only [div_eq_mul_inv]

/-- **Appendix B (`n = 1`)**: for any `κ > 0` and `x : Fin 1 → ℝ` with `x 0 ≠ 0`,
`tTestMixedBF 0 κ x = 1`. -/
theorem tTestMixedBF_one_eq_one {κ : ℝ} (hκ : 0 < κ) {x : Fin 1 → ℝ} (hx : x 0 ≠ 0) :
    tTestMixedBF 0 κ x = 1 := by
  have hsum : ∑ i : Fin 1, x i ^ 2 = x 0 ^ 2 := by simp
  have hmean : sampleMean x = x 0 := by simp
  have hssq : sampleSumSqDev x = 0 := by simp [sampleSumSqDev_apply]
  rw [tTestMixedBF_eq_closed_form 0 hκ (hsum ▸ sq_pos_of_ne_zero hx), hsum, hmean, hssq]
  simp only [Nat.cast_one, one_mul, zero_add]
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (sq_pos_of_ne_zero hx).ne',
    ← Real.sqrt_eq_rpow, one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne']

/-- **Appendix B (`n = 2`)**: for any `κ > 0` and `(x₁, x₂) ≠ (0, 0)`,
`tTestMixedBF 1 κ ![x₁, x₂] = tildeT2 κ x₁ x₂`. -/
theorem tTestMixedBF_two_eq_tildeT2 {κ x₁ x₂ : ℝ} (hκ : 0 < κ) (hx : 0 < x₁ ^ 2 + x₂ ^ 2) :
    tTestMixedBF 1 κ ![x₁, x₂] = tildeT2 κ x₁ x₂ := by
  have hsum : ∑ i : Fin 2, (![x₁, x₂] i) ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by simp [Fin.sum_univ_two]
  have hmean : sampleMean ![x₁, x₂] = (x₁ + x₂) / 2 := by
    simp only [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hssq : sampleSumSqDev ![x₁, x₂] = (x₁ - x₂) ^ 2 / 2 := by
    simp only [sampleSumSqDev_apply, Fin.sum_univ_two, hmean, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [tTestMixedBF_eq_closed_form 1 hκ (hsum ▸ hx), hsum, hmean, hssq, tildeT2_apply]
  have h2κ : 0 < 2 * κ ^ 2 + 1 := by positivity
  have hden_eq : (x₁ - x₂) ^ 2 / 2 + 2 * ((x₁ + x₂) / 2) ^ 2 / (2 * κ ^ 2 + 1) =
      (κ ^ 2 * (x₁ - x₂) ^ 2 + (x₁ ^ 2 + x₂ ^ 2)) / (2 * κ ^ 2 + 1) := by
    field_simp [h2κ.ne']; ring
  rw [show (((1 + 1 : ℕ) : ℝ) / 2) = 1 by norm_num, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num,
    Real.rpow_one, hden_eq]
  have hden2 : 0 < κ ^ 2 * (x₁ - x₂) ^ 2 + (x₁ ^ 2 + x₂ ^ 2) := by
    linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg (x₁ - x₂))]
  field_simp [h2κ.ne', hden2.ne', (Real.sqrt_pos.mpr h2κ).ne']
  exact (Real.sq_sqrt h2κ.le).symm

/-- Conditional expectation `f(x) = E_{X₂ ~ N(0, 1)}[tildeT2 κ x X₂]` from Appendix B. -/
def counterexampleCondExp (κ x : ℝ) : ℝ := ∫ y, tildeT2 κ x y ∂(gaussianReal 0 1)

lemma counterexampleCondExp_def (κ : ℝ) :
    counterexampleCondExp κ = fun x ↦ ∫ y, tildeT2 κ x y ∂(gaussianReal 0 1) := rfl

@[simp, grind =]
lemma counterexampleCondExp_apply (κ x : ℝ) :
    counterexampleCondExp κ x = ∫ y, tildeT2 κ x y ∂(gaussianReal 0 1) := rfl

/-- `counterexampleCondExp κ` is an even function: `f(-x) = f(x)`. -/
theorem counterexampleCondExp_neg (κ x : ℝ) :
    counterexampleCondExp κ (-x) = counterexampleCondExp κ x := by
  rw [counterexampleCondExp_apply, counterexampleCondExp_apply]
  have hmap : (gaussianReal 0 1).map (fun y : ℝ ↦ -y) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hmeas : AEStronglyMeasurable (fun y ↦ tildeT2 κ (-x) y)
      ((gaussianReal 0 1).map (fun y : ℝ ↦ -y)) :=
    (by rw [tildeT2_def]; fun_prop : Measurable (fun y ↦ tildeT2 κ (-x) y)).aestronglyMeasurable
  calc ∫ y, tildeT2 κ (-x) y ∂(gaussianReal 0 1)
      = ∫ y, tildeT2 κ (-x) y ∂((gaussianReal 0 1).map (fun y : ℝ ↦ -y)) := by rw [hmap]
    _ = ∫ y, tildeT2 κ (-x) (-y) ∂(gaussianReal 0 1) := integral_map (by fun_prop) hmeas
    _ = ∫ y, tildeT2 κ x y ∂(gaussianReal 0 1) := by
        congr 1; funext y; exact tildeT2_neg_neg κ x y

/-- `counterexampleCondExp κ` is continuous on `ℝ`. -/
theorem continuous_counterexampleCondExp (κ : ℝ) : Continuous (counterexampleCondExp κ) := by
  rw [counterexampleCondExp_def]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ Real.sqrt (2 * κ ^ 2 + 1))
    (fun x ↦ (by rw [tildeT2_def]; fun_prop : Measurable _).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (tildeT2_nonneg κ x y)]; exact tildeT2_le_sqrt κ x y)
    (integrable_const _) ?_
  have hne0 : ∀ᵐ y ∂(gaussianReal 0 1), y ≠ 0 := by
    rw [ae_iff, show {a : ℝ | ¬ a ≠ 0} = {0} by ext a; simp,
      gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  filter_upwards [hne0] with y hy
  rw [tildeT2_def]
  refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
  have : 0 < x ^ 2 + y ^ 2 := by positivity
  linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg (x - y))]

private lemma integrable_counterexampleCondExp (κ : ℝ) :
    Integrable (counterexampleCondExp κ) (gaussianReal 0 1) := by
  refine Integrable.mono' (integrable_const (Real.sqrt (2 * κ ^ 2 + 1)))
    (continuous_counterexampleCondExp κ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [counterexampleCondExp_apply,
    Real.norm_of_nonneg (integral_nonneg fun y ↦ tildeT2_nonneg κ x y)]
  have hint_y : Integrable (fun y ↦ tildeT2 κ x y) (gaussianReal 0 1) :=
    Integrable.mono' (integrable_const (Real.sqrt (2 * κ ^ 2 + 1)))
      (by rw [tildeT2_def]; fun_prop : Measurable _).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (tildeT2_nonneg κ x y)]; exact tildeT2_le_sqrt κ x y)
  exact (integral_mono hint_y (integrable_const _) (fun y ↦ tildeT2_le_sqrt κ x y)).trans_eq
    (by simp)

/-- The non-`M`-adapted stopping time `N*` from Appendix B: `2` if `|x₁| ∈ [a, b]`, else `1`. -/
def counterexampleStoppingTime (a b : ℝ) (p : ℝ × ℝ) : ℕ :=
  if |p.1| ∈ Icc a b then 2 else 1

lemma counterexampleStoppingTime_def (a b : ℝ) :
    counterexampleStoppingTime a b = fun p : ℝ × ℝ ↦ if |p.1| ∈ Icc a b then 2 else 1 := rfl

@[simp, grind =]
lemma counterexampleStoppingTime_apply (a b : ℝ) (p : ℝ × ℝ) :
    counterexampleStoppingTime a b p = if |p.1| ∈ Icc a b then 2 else 1 := rfl

/-- The optionally stopped statistic `T̃_{N*}(x₁, x₂)` using `T̃₁ = 1` and `T̃₂(x₁, x₂)`. -/
def counterexampleStoppedTildeT (a b κ : ℝ) (p : ℝ × ℝ) : ℝ :=
  if counterexampleStoppingTime a b p = 2 then tildeT2 κ p.1 p.2 else 1

lemma counterexampleStoppedTildeT_def (a b κ : ℝ) :
    counterexampleStoppedTildeT a b κ =
      fun p : ℝ × ℝ ↦ if counterexampleStoppingTime a b p = 2 then tildeT2 κ p.1 p.2 else 1 := rfl

@[simp, grind =]
lemma counterexampleStoppedTildeT_apply (a b κ : ℝ) (p : ℝ × ℝ) :
    counterexampleStoppedTildeT a b κ p =
      if counterexampleStoppingTime a b p = 2 then tildeT2 κ p.1 p.2 else 1 := rfl

/-- **Appendix B expectation identity**: under `(X₁, X₂) ~ N(0, 1) × N(0, 1)`,
`E[T̃_{N*}] = P(|X₁| ∉ [a, b]) + ∫_{|x| ∈ [a, b]} f(x) dN(0, 1)(x)`. -/
theorem integral_counterexampleStoppedTildeT_eq (a b κ : ℝ) :
    ∫ p, counterexampleStoppedTildeT a b κ p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (gaussianReal 0 1).real {x : ℝ | |x| ∉ Icc a b} +
        ∫ x in {x : ℝ | |x| ∈ Icc a b}, counterexampleCondExp κ x ∂(gaussianReal 0 1) := by
  let S : Set ℝ := {x : ℝ | |x| ∈ Icc a b}
  have hS : MeasurableSet S := measurableSet_Icc.preimage continuous_abs.measurable
  have hrew : ∀ p : ℝ × ℝ, counterexampleStoppedTildeT a b κ p =
      if p.1 ∈ S then tildeT2 κ p.1 p.2 else 1 := fun p ↦ by
    simp only [counterexampleStoppedTildeT_apply, counterexampleStoppingTime_apply, S,
      Set.mem_ofPred_eq]
    by_cases h : |p.1| ∈ Icc a b <;> simp [h]
  have hint_prod : Integrable (counterexampleStoppedTildeT a b κ)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have hm : Measurable (counterexampleStoppedTildeT a b κ) := by
      rw [show counterexampleStoppedTildeT a b κ =
          fun p : ℝ × ℝ ↦ if p.1 ∈ S then tildeT2 κ p.1 p.2 else 1 from funext hrew]
      exact Measurable.ite (hS.preimage measurable_fst) (by rw [tildeT2_def]; fun_prop)
        measurable_const
    refine Integrable.mono' (integrable_const (max (Real.sqrt (2 * κ ^ 2 + 1)) 1))
      hm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [hrew p]; split_ifs
    · rw [Real.norm_of_nonneg (tildeT2_nonneg κ p.1 p.2)]
      exact (tildeT2_le_sqrt κ p.1 p.2).trans (le_max_left _ _)
    · simp
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ, ∫ y, counterexampleStoppedTildeT a b κ (x, y) ∂(gaussianReal 0 1) =
      S.indicator (counterexampleCondExp κ) x + Sᶜ.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    rw [show (fun y ↦ counterexampleStoppedTildeT a b κ (x, y)) =
        fun y ↦ if x ∈ S then tildeT2 κ x y else 1 from funext fun y ↦ hrew (x, y)]
    by_cases hx : x ∈ S <;> simp [hx, counterexampleCondExp_apply]
  simp_rw [hinner]
  rw [integral_add ((integrable_counterexampleCondExp κ).indicator hS)
      ((integrable_const (1 : ℝ)).indicator hS.compl),
    integral_indicator hS, integral_indicator hS.compl, setIntegral_const, smul_eq_mul, mul_one,
    add_comm]
  rfl

private lemma intervalIntegral_inv_one_add_mul_sq {c h : ℝ} (hc : 0 < c) :
    ∫ u in (-h)..h, (1 + c ^ 2 * u ^ 2)⁻¹ = (2 / c) * Real.arctan (c * h) := by
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun v : ℝ ↦ (1 + v ^ 2)⁻¹)
    (a := -h) (b := h) hc.ne'
  simp only [smul_eq_mul, mul_neg] at hsub
  rw [show (∫ u in (-h)..h, (1 + c ^ 2 * u ^ 2)⁻¹) =
      ∫ u in (-h)..h, (1 + (c * u) ^ 2)⁻¹ by congr 1; funext u; ring_nf,
    ← mul_left_cancel_iff_of_pos hc]
  calc c * ∫ u in (-h)..h, (1 + (c * u) ^ 2)⁻¹
      = ∫ v in (-(c * h))..(c * h), (1 + v ^ 2)⁻¹ := by
        rw [hsub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ = Real.arctan (c * h) - Real.arctan (-(c * h)) := by
        have := integral_inv_one_add_sq (a := -(c * h)) (b := c * h); norm_cast at this
    _ = c * ((2 / c) * Real.arctan (c * h)) := by
        rw [Real.arctan_neg]; field_simp [hc.ne']; ring

private lemma counterexample_lower_const_gt_one :
    let κ : ℝ := 200
    let A : ℝ := 17 / 10
    let c : ℝ := κ / Real.sqrt A
    1 < (((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(121 / 200 : ℝ))) *
          Real.sqrt (2 * κ ^ 2 + 1)) * ((2 / c) * Real.arctan (c * (1 / 20 : ℝ))) := by
  intro κ A c
  have hA : 0 < A := by norm_num [A]
  have hκ : 0 < κ := by norm_num [κ]
  have hc : 0 < c := div_pos hκ (Real.sqrt_pos.mpr hA)
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
  have hexp_lo : (679 / 800 : ℝ) ^ 4 ≤ Real.exp (-(121 / 200 : ℝ)) := by
    have h1 : (679 / 800 : ℝ) ≤ Real.exp (-(121 / 800 : ℝ)) := by
      have := Real.add_one_le_exp (-(121 / 800 : ℝ)); linarith
    calc (679 / 800 : ℝ) ^ 4 ≤ (Real.exp (-(121 / 800 : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) h1 4
      _ = Real.exp (-(121 / 200 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hsqrtA_hi : Real.sqrt A < 14 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num [A]
  have hsqrtA_lo : 13 / 10 < Real.sqrt A := by rw [Real.lt_sqrt (by norm_num)]; norm_num [A]
  have hch_gt : (7 : ℝ) < c * (1 / 20) := by
    rw [show c * (1 / 20 : ℝ) = 10 / Real.sqrt A by simp only [c, κ]; ring,
      lt_div_iff₀ (Real.sqrt_pos.mpr hA)]
    linarith
  have harctan_gt : (142 / 100 : ℝ) < Real.arctan (c * (1 / 20)) := by
    have hpos : (0 : ℝ) < c * (1 / 20) := by linarith
    have hinv : Real.arctan (c * (1 / 20)) = Real.pi / 2 - Real.arctan (c * (1 / 20))⁻¹ := by
      simpa [inv_inv] using Real.arctan_inv_of_pos (inv_pos.mpr hpos)
    have hsmall : Real.arctan (c * (1 / 20))⁻¹ < (c * (1 / 20))⁻¹ :=
      Real.arctan_lt_self (inv_pos.mpr hpos)
    have hinv7 : (c * (1 / 20))⁻¹ < 1 / 7 := by
      rw [one_div (7 : ℝ)]; exact inv_strictAnti₀ (by norm_num) hch_gt
    linarith
  have hsqrt_ratio : 2 * Real.sqrt A / Real.sqrt Real.pi ≤
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * κ ^ 2 + 1) * (2 / c) := by
    have h1 : Real.sqrt 2 * κ ≤ Real.sqrt (2 * κ ^ 2 + 1) :=
      calc Real.sqrt 2 * κ = Real.sqrt 2 * Real.sqrt (κ ^ 2) := by rw [Real.sqrt_sq hκ.le]
        _ = Real.sqrt (2 * κ ^ 2) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt (2 * κ ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    have h3 : (1 / Real.sqrt (2 * Real.pi)) * (Real.sqrt 2 * κ) * (2 / c) =
        2 * Real.sqrt A / Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num) Real.pi]; simp only [c]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        (Real.sqrt_pos.mpr Real.pi_pos).ne', hκ.ne', (Real.sqrt_pos.mpr hA).ne']
    rw [← h3]; gcongr
  have hsqrtpi_hi : Real.sqrt Real.pi < 178 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hratio_lo : (2 * (13 / 10) / (178 / 100) : ℝ) < 2 * Real.sqrt A / Real.sqrt Real.pi :=
    calc (2 * (13 / 10) / (178 / 100) : ℝ) < 2 * Real.sqrt A / (178 / 100) := by gcongr
      _ < 2 * Real.sqrt A / Real.sqrt Real.pi :=
          div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.mpr Real.pi_pos) hsqrtpi_hi
  have hp1 : (2 * (13 / 10) / (178 / 100)) * ((679 / 800) ^ 4) <
      (2 * Real.sqrt A / Real.sqrt Real.pi) * Real.exp (-(121 / 200 : ℝ)) :=
    calc (2 * (13 / 10) / (178 / 100)) * ((679 / 800) ^ 4)
        < (2 * Real.sqrt A / Real.sqrt Real.pi) * ((679 / 800) ^ 4) := by gcongr
      _ ≤ (2 * Real.sqrt A / Real.sqrt Real.pi) * Real.exp (-(121 / 200 : ℝ)) := by gcongr
  have hstep1 : (1 : ℝ) < (2 * Real.sqrt A / Real.sqrt Real.pi) *
      Real.exp (-(121 / 200 : ℝ)) * Real.arctan (c * (1 / 20)) :=
    calc (1 : ℝ) < (2 * (13 / 10) / (178 / 100)) * ((679 / 800) ^ 4) * (142 / 100) := by norm_num
      _ < (2 * Real.sqrt A / Real.sqrt Real.pi) * Real.exp (-(121 / 200 : ℝ)) * (142 / 100) := by
          gcongr
      _ ≤ (2 * Real.sqrt A / Real.sqrt Real.pi) * Real.exp (-(121 / 200 : ℝ)) *
            Real.arctan (c * (1 / 20)) := by gcongr
  have harctan_nn : 0 ≤ Real.arctan (c * (1 / 20)) := (Real.arctan_pos.mpr (by positivity)).le
  have hstep2 : (2 * Real.sqrt A / Real.sqrt Real.pi) * Real.exp (-(121 / 200 : ℝ)) *
        Real.arctan (c * (1 / 20)) ≤
      ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * κ ^ 2 + 1) * (2 / c)) *
        Real.exp (-(121 / 200 : ℝ)) * Real.arctan (c * (1 / 20)) := by gcongr
  have hcomb : (((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(121 / 200 : ℝ))) *
      Real.sqrt (2 * κ ^ 2 + 1)) * ((2 / c) * Real.arctan (c * (1 / 20))) =
      ((1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (2 * κ ^ 2 + 1) * (2 / c)) *
        Real.exp (-(121 / 200 : ℝ)) * Real.arctan (c * (1 / 20)) := by ring
  linarith

/-- **Analytic strict lower bound for Appendix B**: with `κ = 200`, for every
`x ∈ [95/100, 105/100]`, we have `1 < counterexampleCondExp 200 x`. Proved purely analytically
via the exact `arctan` integral on `[x - 1/20, x + 1/20]`. -/
theorem one_lt_counterexampleCondExp_of_mem_Icc {x : ℝ}
    (hx : x ∈ Icc (95 / 100 : ℝ) (105 / 100)) :
    1 < counterexampleCondExp 200 x := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  set κ : ℝ := 200
  set h : ℝ := 1 / 20
  set A : ℝ := 17 / 10
  set c : ℝ := κ / Real.sqrt A
  have hA : 0 < A := by norm_num [A]
  have hκ : 0 < κ := by norm_num [κ]
  have hh : 0 < h := by norm_num [h]
  have hc : 0 < c := div_pos hκ (Real.sqrt_pos.mpr hA)
  rw [counterexampleCondExp_apply, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hint_full : Integrable (fun y ↦ gaussianPDFReal 0 1 y * tildeT2 κ x y) := by
    refine ((integrable_gaussianPDFReal 0 1).const_mul (Real.sqrt (2 * κ ^ 2 + 1))).mono'
      ((measurable_gaussianPDFReal 0 1).mul (by rw [tildeT2_def]; fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (tildeT2_nonneg _ _ _)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (tildeT2_le_sqrt κ x y) (gaussianPDFReal_nonneg _ _ _)
  have hrestrict : ∫ y in Ioc (x - h) (x + h), gaussianPDFReal 0 1 y * tildeT2 κ x y ≤
      ∫ y, gaussianPDFReal 0 1 y * tildeT2 κ x y :=
    setIntegral_le_integral hint_full
      (Eventually.of_forall fun y ↦
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (tildeT2_nonneg _ _ _))
  set M_lo : ℝ :=
    ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(121 / 200 : ℝ))) * Real.sqrt (2 * κ ^ 2 + 1)
  have hpw : ∀ y ∈ Ioc (x - h) (x + h),
      M_lo * (1 + c ^ 2 * (y - x) ^ 2)⁻¹ ≤ gaussianPDFReal 0 1 y * tildeT2 κ x y := by
    intro y ⟨hy1, hy2⟩
    have hy_lo : 9 / 10 ≤ y := by dsimp only [h] at hy1; linarith
    have hy_hi : y ≤ 11 / 10 := by dsimp only [h] at hy2; linarith
    have hxy_sq : A ≤ x ^ 2 + y ^ 2 := by
      have h1 : (95 / 100 : ℝ) ^ 2 + (9 / 10 : ℝ) ^ 2 ≤ x ^ 2 + y ^ 2 := by nlinarith
      have h2 : (17 / 10 : ℝ) ≤ (95 / 100 : ℝ) ^ 2 + (9 / 10 : ℝ) ^ 2 := by norm_num
      dsimp only [A]; linarith
    have hxy_pos : 0 < x ^ 2 + y ^ 2 := hA.trans_le hxy_sq
    have hpdf : (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(121 / 200 : ℝ)) ≤
        gaussianPDFReal 0 1 y := by
      rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one, one_div]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have : y ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by nlinarith
      linarith
    have hT : Real.sqrt (2 * κ ^ 2 + 1) * (1 + c ^ 2 * (y - x) ^ 2)⁻¹ ≤ tildeT2 κ x y := by
      rw [tildeT2_apply, ← div_eq_mul_inv]
      have hden1 : 0 < 1 + c ^ 2 * (y - x) ^ 2 := by positivity
      have hden2 : 0 < κ ^ 2 * (x - y) ^ 2 + (x ^ 2 + y ^ 2) := by
        linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg (x - y))]
      rw [div_le_div_iff₀ hden1 hden2]
      have hcmp : κ ^ 2 * (x - y) ^ 2 / (x ^ 2 + y ^ 2) ≤ c ^ 2 * (y - x) ^ 2 := by
        rw [show c ^ 2 = κ ^ 2 / A by simp only [c, div_pow, Real.sq_sqrt hA.le],
          show (y - x) ^ 2 = (x - y) ^ 2 by ring, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hA hxy_sq
      have hmul : κ ^ 2 * (x - y) ^ 2 + (x ^ 2 + y ^ 2) ≤
          (x ^ 2 + y ^ 2) * (1 + c ^ 2 * (y - x) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hcmp hxy_pos.le
        rw [mul_div_cancel₀ _ hxy_pos.ne'] at this; linarith
      calc Real.sqrt (2 * κ ^ 2 + 1) * (κ ^ 2 * (x - y) ^ 2 + (x ^ 2 + y ^ 2))
          ≤ Real.sqrt (2 * κ ^ 2 + 1) * ((x ^ 2 + y ^ 2) * (1 + c ^ 2 * (y - x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * κ ^ 2 + 1) * (x ^ 2 + y ^ 2) * (1 + c ^ 2 * (y - x) ^ 2) := by ring
    calc M_lo * (1 + c ^ 2 * (y - x) ^ 2)⁻¹
        = ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(121 / 200 : ℝ))) *
            (Real.sqrt (2 * κ ^ 2 + 1) * (1 + c ^ 2 * (y - x) ^ 2)⁻¹) := by ring
      _ ≤ gaussianPDFReal 0 1 y * tildeT2 κ x y :=
          mul_le_mul hpdf hT (by positivity) (gaussianPDFReal_nonneg _ _ _)
  have hcont_lo : Continuous (fun y : ℝ ↦ M_lo * (1 + c ^ 2 * (y - x) ^ 2)⁻¹) :=
    continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y ↦ by positivity)
  have hle_int : ∫ y in Ioc (x - h) (x + h), M_lo * (1 + c ^ 2 * (y - x) ^ 2)⁻¹ ≤
      ∫ y in Ioc (x - h) (x + h), gaussianPDFReal 0 1 y * tildeT2 κ x y :=
    setIntegral_mono_on hcont_lo.integrableOn_Ioc hint_full.integrableOn measurableSet_Ioc hpw
  have hval_lo : ∫ y in Ioc (x - h) (x + h), M_lo * (1 + c ^ 2 * (y - x) ^ 2)⁻¹ =
      M_lo * ((2 / c) * Real.arctan (c * h)) := by
    rw [← intervalIntegral.integral_of_le (by linarith : x - h ≤ x + h),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ (1 + c ^ 2 * u ^ 2)⁻¹) x,
      show x - h - x = -h by ring, show x + h - x = h by ring,
      intervalIntegral_inv_one_add_mul_sq hc]
  have h1 : 1 < M_lo * ((2 / c) * Real.arctan (c * h)) := counterexample_lower_const_gt_one
  linarith [h1, hval_lo ▸ hle_int, hrestrict]

/-- **Appendix B main counterexample theorem**: for `a = 95/100`, `b = 105/100`, and `κ = 200`,
the optionally stopped mixed Bayes factor `T̃_{N*}` has expectation strictly greater than `1` under
`N(0, 1) × N(0, 1)`. -/
theorem one_lt_integral_counterexampleStoppedTildeT :
    1 < ∫ p, counterexampleStoppedTildeT (95 / 100) (105 / 100) 200 p
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [integral_counterexampleStoppedTildeT_eq]
  set S : Set ℝ := {x : ℝ | |x| ∈ Icc (95 / 100 : ℝ) (105 / 100)}
  have hS_meas : MeasurableSet S := measurableSet_Icc.preimage continuous_abs.measurable
  have hgt : ∀ x ∈ S, 1 < counterexampleCondExp 200 x := fun x hx ↦ by
    have hx' : |x| ∈ Icc (95 / 100 : ℝ) (105 / 100) := hx
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx'; exact one_lt_counterexampleCondExp_of_mem_Icc hx'
    · rw [abs_of_nonpos h0] at hx'; rw [← counterexampleCondExp_neg]
      exact one_lt_counterexampleCondExp_of_mem_Icc hx'
  have hS_pos : 0 < (gaussianReal 0 1) S := by
    have hsub : Ioo (95 / 100 : ℝ) (105 / 100) ⊆ S := fun x hx ↦ by
      exact show |x| ∈ Icc _ _ by rw [abs_of_nonneg (by linarith [hx.1])]; exact ⟨hx.1.le, hx.2.le⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ measurableSet_Ioo,
      setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
    have hvol : 0 < volume (Ioo (95 / 100 : ℝ) (105 / 100)) := by rw [Real.volume_Ioo]; norm_num
    exact lt_of_lt_of_le hvol (measure_mono fun x hx ↦ ⟨(gaussianPDF_pos 0 one_ne_zero x).ne', hx⟩)
  have hint_f : IntegrableOn (counterexampleCondExp 200) S (gaussianReal 0 1) :=
    (integrable_counterexampleCondExp 200).integrableOn
  have hstrict : (gaussianReal 0 1).real S <
      ∫ x in S, counterexampleCondExp 200 x ∂(gaussianReal 0 1) := by
    have hdiff_pos : 0 < ∫ x in S, (counterexampleCondExp 200 x - 1) ∂(gaussianReal 0 1) := by
      have hsupp : MeasurableSet (Function.support fun x ↦ counterexampleCondExp 200 x - 1) :=
        measurableSet_support ((continuous_counterexampleCondExp 200).measurable.sub_const 1)
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hS_meas fun x hx ↦ sub_nonneg.mpr (hgt x hx).le)
        (hint_f.sub integrableOn_const), Measure.restrict_apply hsupp]
      exact lt_of_lt_of_le hS_pos (measure_mono fun x hx ↦ ⟨sub_ne_zero.mpr (hgt x hx).ne', hx⟩)
    rw [integral_sub hint_f integrableOn_const, setIntegral_const, smul_eq_mul,
      mul_one] at hdiff_pos
    linarith
  have hsum_prob : (gaussianReal 0 1).real {x : ℝ | |x| ∉ Icc (95 / 100 : ℝ) (105 / 100)} +
      (gaussianReal 0 1).real S = 1 := by
    rw [show {x : ℝ | |x| ∉ Icc (95 / 100 : ℝ) (105 / 100)} = Sᶜ from rfl, add_comm,
      ← measureReal_union disjoint_compl_right hS_meas.compl, Set.union_compl_self, probReal_univ]
  linarith

/-- Consequently, `counterexampleStoppedTildeT (95 / 100) (105 / 100) 200` is **not** an
e-variable under the standard Gaussian null `N(0, 1) × N(0, 1)`. -/
theorem not_isEVariable_counterexampleStoppedTildeT :
    ¬ IsEVariable (counterexampleStoppedTildeT (95 / 100) (105 / 100) 200)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun h ↦ by
  linarith [h.integral_le_one, one_lt_integral_counterexampleStoppedTildeT]

/-- `counterexampleStoppingTime a b` is measurable with respect to the first coordinate `X₁`
(hence adapted to the full-data filtration `ℱ_X`). -/
theorem measurable_counterexampleStoppingTime_data (a b : ℝ) :
    Measurable[MeasurableSpace.comap (fun p : ℝ × ℝ ↦ p.1) inferInstance]
      (counterexampleStoppingTime a b) := by
  have h1 : Measurable (fun x : ℝ ↦ if |x| ∈ Icc a b then (2 : ℕ) else 1) :=
    Measurable.ite (measurableSet_Icc.preimage continuous_abs.measurable)
      measurable_const measurable_const
  exact h1.comp (comap_measurable (fun p : ℝ × ℝ ↦ p.1))

/-- `counterexampleStoppingTime a b` (for `0 < a < b`) is **not** measurable with respect to the
first maximal invariant `M₁(x₁, x₂) = x₁ / |x₁|` (hence is not a stopping time for `ℱ_M`). -/
theorem not_measurable_counterexampleStoppingTime_maxInv {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ¬ Measurable[MeasurableSpace.comap (fun p : ℝ × ℝ ↦ p.1 / |p.1|) inferInstance]
        (counterexampleStoppingTime a b) := by
  intro hm
  obtain ⟨B, _, hB⟩ := hm (measurableSet_singleton 2)
  have hp1_mem : (a, (0 : ℝ)) ∈ counterexampleStoppingTime a b ⁻¹' {2} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, counterexampleStoppingTime_apply,
      abs_of_pos ha, Set.mem_Icc]
    simp [hab.le]
  have hp2_not : (b + 1, (0 : ℝ)) ∉ counterexampleStoppingTime a b ⁻¹' {2} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, counterexampleStoppingTime_apply,
      abs_of_pos (by linarith : 0 < b + 1), Set.mem_Icc]
    simp [show ¬ b + 1 ≤ b by linarith]
  have h1 : (1 : ℝ) ∈ B := by
    rw [← hB] at hp1_mem
    simpa [abs_of_pos ha, div_self ha.ne'] using hp1_mem
  have h2 : (b + 1, (0 : ℝ)) ∈ (fun p : ℝ × ℝ ↦ p.1 / |p.1|) ⁻¹' B := by
    have hb1 : 0 < b + 1 := by linarith
    simpa [abs_of_pos hb1, div_self hb1.ne'] using h1
  exact hp2_not (hB ▸ h2)

end FiltrationCounterexample

end Papers.arxiv_2208_07610
