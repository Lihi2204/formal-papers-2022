module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gamma.Quantile
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Definitions for Tight Relative Estimation of Bernoulli Means

Core probability definitions, shifted (1-based) geometric and negative binomial distributions,
uniform hitting times, DKLR and GBAS estimators, tilting constants, and shifted-grid unbiased
estimators from Mark Huber, *Tight relative estimation in the mean of Bernoulli random variables*
(`arXiv:2210.12861v1`).

## Main declarations

* `Papers.«arxiv-2210.12861».IsRas`: $(\epsilon, \delta)$-randomized approximation scheme predicate.
* `Papers.«arxiv-2210.12861».shiftedGeoMeasure`: 1-based geometric law $\mathrm{Geo}(p)$ on
  `{1, 2, ...}`.
* `Papers.«arxiv-2210.12861».shiftedNegBinMeasure`: 1-based negative binomial law
  $\mathrm{NegBin}(k, p)$ on `{k, k + 1, ...}`.
* `Papers.«arxiv-2210.12861».uniformBernoulliCount` and
  `Papers.«arxiv-2210.12861».uniformHittingTime`: coupled Bernoulli counts and $k$-th success
  hitting times $T_k(p)$ from a sequence of uniforms.
* `Papers.«arxiv-2210.12861».dklrEstimator`, `Papers.«arxiv-2210.12861».gbasEstimator`,
  `Papers.«arxiv-2210.12861».gbasRelativeErrorProb`, `Papers.«arxiv-2210.12861».findKError`,
  `Papers.«arxiv-2210.12861».findK`, `Papers.«arxiv-2210.12861».twoStageLowerBound`,
  `Papers.«arxiv-2210.12861».twoStagePartitionSteps`, `Papers.«arxiv-2210.12861».twoStageGrid`,
  `Papers.«arxiv-2210.12861».twoStageSampleSize`,
  `Papers.«arxiv-2210.12861».twoStageDklrEstimator`: DKLR, GBAS, and two-stage DKLR estimators.
* `Papers.«arxiv-2210.12861».tiltFactor`, `Papers.«arxiv-2210.12861».tiltedEstimator`,
  `Papers.«arxiv-2210.12861».speedupEstimate`: tail-balancing tilt factor and speedup formula.
* `Papers.«arxiv-2210.12861».shiftedGridPoint`,
  `Papers.«arxiv-2210.12861».shiftedGridUnbiasedEstimator`,
  `Papers.«arxiv-2210.12861».unbiasedToBiasedRatio`: shifted-grid points, unbiased estimator
  $\hat{p}_{\mathrm{unb}}$, and ratio $r = \hat{p}_{\mathrm{unb}} / \hat{p}_{\mathrm{b}}$.

## Source correspondence

* Section 1 (`arXiv:2210.12861v1`, eqs. (1)–(7)): `IsRas`, `shiftedGeoMeasure`, `dklrConstant`,
  `dklrSampleSize`, `dklrEstimator`, `gbasEstimator`, `gbasRelativeErrorProb`, `gbasSampleSize`.
* Section 2 (`arXiv:2210.12861v1`, eqs. (8)–(20)): `uniformBernoulliCount`, `uniformHittingTime`,
  `shiftedNegBinMeasure`, `findKError`, `findK`, `twoStageLowerBound`, `twoStagePartitionSteps`,
  `twoStageGrid`, `twoStageSampleSize`, `twoStageDklrEstimator`, `tiltFactor`, `tiltedEstimator`,
  `speedupEstimate`.
* Section 3 (`arXiv:2210.12861v1`, eqs. (21)–(25)): `shiftedGridPoint`,
  `shiftedGridUnbiasedEstimator`, `unbiasedToBiasedRatio`.

## Formalization notes

See `Papers/arxiv-2210.12861/README.md` (`## Formalization Notes`) for minor formula
discrepancies in `arXiv:2210.12861v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators

/-! ### Randomized Approximation Schemes and Shifted Discrete Laws -/

/-- An estimator `pHat` on `(Ω, P)` is an `(ε, δ)`-randomized approximation scheme (`ras`) for
`p` when the probability that its relative error `|pHat ω / p - 1|` exceeds `ε` is at most `δ`. -/
def IsRas {Ω : Type*} [MeasurableSpace Ω] (p ε δ : ℝ) (P : Measure Ω) (pHat : Ω → ℝ) : Prop :=
  P.real {ω : Ω | |pHat ω / p - 1| > ε} ≤ δ

theorem isRas_iff {Ω : Type*} [MeasurableSpace Ω] (p ε δ : ℝ) (P : Measure Ω) (pHat : Ω → ℝ) :
    IsRas p ε δ P pHat ↔ P.real {ω : Ω | |pHat ω / p - 1| > ε} ≤ δ := by
  exact Iff.rfl

/-- The 1-based geometric distribution `Geo(p)` on `ℕ`, supported on `{1, 2, ...}` with mass
`p * (1 - p) ^ (i - 1)` at `i ≥ 1`, obtained by shifting `negativeBinomialMeasure 1 p` by `+ 1`. -/
def shiftedGeoMeasure (p : ℝ) : Measure ℕ :=
  (TauCeti.Probability.negativeBinomialMeasure 1 p).map (· + 1)

theorem shiftedGeoMeasure_def (p : ℝ) :
    shiftedGeoMeasure p = (TauCeti.Probability.negativeBinomialMeasure 1 p).map (· + 1) := by
  rfl

/-- The 1-based negative binomial distribution `NegBin(k, p)` on `ℕ`, representing the number of
Bernoulli trials required to observe `k` successes (supported on `{k, k + 1, ...}`), obtained by
shifting `negativeBinomialMeasure k p` by `+ k`. -/
def shiftedNegBinMeasure (k : ℕ) (p : ℝ) : Measure ℕ :=
  (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p).map (· + k)

theorem shiftedNegBinMeasure_def (k : ℕ) (p : ℝ) :
    shiftedNegBinMeasure k p =
      (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p).map (· + k) := by
  rfl

@[simp]
theorem shiftedNegBinMeasure_one (p : ℝ) : shiftedNegBinMeasure 1 p = shiftedGeoMeasure p := by
  simp [shiftedNegBinMeasure, shiftedGeoMeasure]

theorem isProbabilityMeasure_shiftedNegBinMeasure {k : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (shiftedNegBinMeasure k p) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg k) hp hp1
  exact (Measure.isProbabilityMeasure_map_iff (measurable_add_const k).aemeasurable).mpr hprob

theorem isProbabilityMeasure_shiftedGeoMeasure {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (shiftedGeoMeasure p) := by
  rw [← shiftedNegBinMeasure_one]
  exact isProbabilityMeasure_shiftedNegBinMeasure hp hp1

@[simp]
theorem shiftedNegBinMeasure_real_singleton_add {k n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (shiftedNegBinMeasure k p).real {n + k} =
      (Nat.choose (n + k - 1) n : ℝ) * p ^ k * (1 - p) ^ n := by
  rw [shiftedNegBinMeasure, Measure.real,
    Measure.map_apply (measurable_add_const k) (measurableSet_singleton _)]
  have hpre : (fun m : ℕ ↦ m + k) ⁻¹' {n + k} = {n} := by
    ext m
    simp
  rw [hpre, ← Measure.real,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg k) hp hp1 n,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg k) n,
    Ring.multichoose_eq]
  change Ring.choose ((k : ℝ) + (n : ℝ) - 1) n * p ^ (k : ℝ) * (1 - p) ^ n = _
  rw [Real.rpow_natCast]
  rcases eq_or_ne k 0 with rfl | hk
  · cases n with
    | zero => simp
    | succ m => simp [Ring.choose_natCast]
  · have hcast : ((k : ℝ) + (n : ℝ) - 1) = ((n + k - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ n + k := by omega
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcast, Ring.choose_natCast]

@[simp]
theorem shiftedNegBinMeasure_real_singleton_of_lt {k m : ℕ} (hm : m < k) (p : ℝ) :
    (shiftedNegBinMeasure k p).real {m} = 0 := by
  rw [shiftedNegBinMeasure, Measure.real,
    Measure.map_apply (measurable_add_const k) (measurableSet_singleton _)]
  have hpre : (fun j : ℕ ↦ j + k) ⁻¹' {m} = ∅ := by
    ext j
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    omega
  simp [hpre]

@[simp]
theorem shiftedGeoMeasure_real_singleton_zero (p : ℝ) :
    (shiftedGeoMeasure p).real {0} = 0 := by
  rw [← shiftedNegBinMeasure_one]
  exact shiftedNegBinMeasure_real_singleton_of_lt Nat.zero_lt_one p

@[simp]
theorem shiftedGeoMeasure_real_singleton_succ {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    (shiftedGeoMeasure p).real {n + 1} = p * (1 - p) ^ n := by
  rw [← shiftedNegBinMeasure_one, shiftedNegBinMeasure_real_singleton_add hp hp1]
  simp

/-! ### Uniform Coupling and Hitting Times -/

/-- Number of indices `i < t` where `U i ω < p`, counting successes in the first `t` coupled
Bernoulli trials `𝟏(U i < p)`. -/
def uniformBernoulliCount {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (t : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range t).filter fun i ↦ U i ω < p).card

theorem uniformBernoulliCount_def {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (t : ℕ) (ω : Ω) :
    uniformBernoulliCount U p t ω = ((Finset.range t).filter fun i ↦ U i ω < p).card := by
  rfl

/-- The `k`-th success hitting time `T_k(p) = inf {t : #{i < t | U i < p} ≥ k}` for a sequence
`U` of random variables, returning `0` if fewer than `k` successes ever occur. -/
def uniformHittingTime {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (k : ℕ) (ω : Ω) : ℕ :=
  sInf {t : ℕ | k ≤ uniformBernoulliCount U p t ω}

theorem uniformHittingTime_def {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (k : ℕ) (ω : Ω) :
    uniformHittingTime U p k ω = sInf {t : ℕ | k ≤ uniformBernoulliCount U p t ω} := by
  rfl

/-! ### DKLR, GBAS, and Two-Stage Estimators -/

/-- The real sample-size threshold `1 + (1 + ε) * 4 * (e - 2) * ε⁻² * log(2 * δ⁻¹)` in the
Dagum–Karp–Luby–Ross (`DKLR`) algorithm. -/
def dklrConstant (ε δ : ℝ) : ℝ :=
  1 + (1 + ε) * 4 * (Real.exp 1 - 2) * (ε ^ 2)⁻¹ * Real.log (2 * δ⁻¹)

theorem dklrConstant_def (ε δ : ℝ) :
    dklrConstant ε δ = 1 + (1 + ε) * 4 * (Real.exp 1 - 2) * (ε ^ 2)⁻¹ * Real.log (2 * δ⁻¹) := by
  rfl

/-- The integer sample count `⌈1 + (1 + ε) * 4 * (e - 2) * ε⁻² * log(2 * δ⁻¹)⌉₊` in `DKLR`. -/
def dklrSampleSize (ε δ : ℝ) : ℕ :=
  ⌈dklrConstant ε δ⌉₊

theorem dklrSampleSize_def (ε δ : ℝ) :
    dklrSampleSize ε δ = ⌈dklrConstant ε δ⌉₊ := by
  rfl

/-- The `DKLR` estimator `(k - 1) / S` given `k` geometric draws with sum `S`. -/
def dklrEstimator (k : ℕ) (S : ℝ) : ℝ :=
  ((k : ℝ) - 1) / S

theorem dklrEstimator_def (k : ℕ) (S : ℝ) :
    dklrEstimator k S = ((k : ℝ) - 1) / S := by
  rfl

/-- The `GBAS` estimator `(k - 1) / M` given `k` exponential draws with sum `M`. -/
def gbasEstimator (k : ℕ) (M : ℝ) : ℝ :=
  ((k : ℝ) - 1) / M

theorem gbasEstimator_def (k : ℕ) (M : ℝ) :
    gbasEstimator k M = ((k : ℝ) - 1) / M := by
  rfl

/-- The scale-free relative error probability `ℙ(|1 / X - 1| > ε)` where `X ~ Gamma(k, k - 1)`. -/
def gbasRelativeErrorProb (k : ℕ) (ε : ℝ) : ℝ :=
  (ProbabilityTheory.gammaMeasure (k : ℝ) ((k : ℝ) - 1)).real {x : ℝ | |1 / x - 1| > ε}

theorem gbasRelativeErrorProb_def (k : ℕ) (ε : ℝ) :
    gbasRelativeErrorProb k ε =
      (ProbabilityTheory.gammaMeasure (k : ℝ) ((k : ℝ) - 1)).real {x : ℝ | |1 / x - 1| > ε} := by
  rfl

/-- The smallest integer `k ≥ 2` such that `gbasRelativeErrorProb k ε ≤ δ`. -/
def gbasSampleSize (ε δ : ℝ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ gbasRelativeErrorProb k ε ≤ δ}

theorem gbasSampleSize_def (ε δ : ℝ) :
    gbasSampleSize ε δ = sInf {k : ℕ | 2 ≤ k ∧ gbasRelativeErrorProb k ε ≤ δ} := by
  rfl

/-- The combined upper- and lower-tail bounding probability
`ℙ(T_k(a) > (k - 1) / ((1 - ε) * b)) + ℙ(T_k(b) < (k - 1) / ((1 + ε) * a))`
used by `find_k` on an interval `[a, b]`. -/
def findKError (ε a b : ℝ) (k : ℕ) : ℝ :=
  (shiftedNegBinMeasure k a).real {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * b) < (t : ℝ)} +
    (shiftedNegBinMeasure k b).real {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * a)}

theorem findKError_def (ε a b : ℝ) (k : ℕ) :
    findKError ε a b k =
      (shiftedNegBinMeasure k a).real {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * b) < (t : ℝ)} +
        (shiftedNegBinMeasure k b).real {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * a)} := by
  rfl

/-- The `find_k` subroutine (`arXiv:2210.12861v1`, §2): smallest `k ≥ 2` achieving
`findKError ε a b k ≤ δ`. -/
def findK (ε δ a b : ℝ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ findKError ε a b k ≤ δ}

theorem findK_def (ε δ a b : ℝ) :
    findK ε δ a b = sInf {k : ℕ | 2 ≤ k ∧ findKError ε a b k ≤ δ} := by
  rfl

/-- Sharp Stage-1 lower bound `a = p̂₁ / (1 + √ε)` for `two_stage_dklr` (`arXiv:2210.12861v1`,
§2.2 & Appendix A.1). -/
def twoStageLowerBound (ε pHat₁ : ℝ) : ℝ :=
  pHat₁ / (1 + Real.sqrt ε)

theorem twoStageLowerBound_def (ε pHat₁ : ℝ) :
    twoStageLowerBound ε pHat₁ = pHat₁ / (1 + Real.sqrt ε) := by
  rfl

/-- Number of subintervals in the Stage-2 partition of `[a, 1]` with subinterval width at most
`min (ε * (1 - a) / 10) (ε * a / 2) ≤ ε * (1 - a) / 10`. -/
def twoStagePartitionSteps (ε a : ℝ) : ℕ :=
  ⌈(1 - a) / min (ε * (1 - a) / 10) (ε * a / 2)⌉₊

theorem twoStagePartitionSteps_def (ε a : ℝ) :
    twoStagePartitionSteps ε a = ⌈(1 - a) / min (ε * (1 - a) / 10) (ε * a / 2)⌉₊ := by
  rfl

/-- Grid endpoints `a = a₀ < a₁ < ⋯ < aₘ = 1` for the Stage-2 partition of `[a, 1]`. -/
def twoStageGrid (ε a : ℝ) (i : ℕ) : ℝ :=
  a + (i : ℝ) * ((1 - a) / (twoStagePartitionSteps ε a : ℝ))

theorem twoStageGrid_def (ε a : ℝ) (i : ℕ) :
    twoStageGrid ε a i = a + (i : ℝ) * ((1 - a) / (twoStagePartitionSteps ε a : ℝ)) := by
  rfl

/-- Stage-2 sample size `K(a)`: smallest `k ≥ 2` simultaneously satisfying
`findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2` on every subinterval
of `[a, 1]`. -/
def twoStageSampleSize (ε δ a : ℝ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ ∀ i < twoStagePartitionSteps ε a,
    findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2}

theorem twoStageSampleSize_def (ε δ a : ℝ) :
    twoStageSampleSize ε δ a =
      sInf {k : ℕ | 2 ≤ k ∧ ∀ i < twoStagePartitionSteps ε a,
        findKError ε (twoStageGrid ε a i) (twoStageGrid ε a (i + 1)) k ≤ δ / 2} := by
  rfl

/-- Output of the `two_stage_dklr` algorithm given Stage-1 estimate `pHat₁` and independent
Stage-2 geometric stream `R`: returns `1` if `twoStageLowerBound ε (pHat₁ ω) ≥ 1`, and otherwise
returns `(K - 1) / (R 0 + ⋯ + R (K - 1))` with `K = twoStageSampleSize ε δ a`. -/
def twoStageDklrEstimator {Ω : Type*} (ε δ : ℝ) (pHat₁ : Ω → ℝ) (R : ℕ → Ω → ℕ) (ω : Ω) : ℝ :=
  if 1 ≤ twoStageLowerBound ε (pHat₁ ω) then 1
  else
    let k := twoStageSampleSize ε δ (twoStageLowerBound ε (pHat₁ ω))
    dklrEstimator k ((∑ i ∈ Finset.range k, R i ω : ℕ) : ℝ)

theorem twoStageDklrEstimator_def {Ω : Type*} (ε δ : ℝ) (pHat₁ : Ω → ℝ) (R : ℕ → Ω → ℕ) (ω : Ω) :
    twoStageDklrEstimator ε δ pHat₁ R ω =
      if 1 ≤ twoStageLowerBound ε (pHat₁ ω) then 1
      else
        let k := twoStageSampleSize ε δ (twoStageLowerBound ε (pHat₁ ω))
        dklrEstimator k ((∑ i ∈ Finset.range k, R i ω : ℕ) : ℝ) := by
  rfl

/-! ### Tilting and Speedup Formula -/

/-- The tail-balancing tilt divisor
`c_tilt(ε) = 2 * ε / ((1 - ε ^ 2) * log(1 + 2 * ε / (1 - ε)))`. -/
def tiltFactor (ε : ℝ) : ℝ :=
  2 * ε / ((1 - ε ^ 2) * Real.log (1 + 2 * ε / (1 - ε)))

theorem tiltFactor_def (ε : ℝ) :
    tiltFactor ε = 2 * ε / ((1 - ε ^ 2) * Real.log (1 + 2 * ε / (1 - ε))) := by
  rfl

/-- The tilted estimator `est / c_tilt(ε)`. -/
def tiltedEstimator (ε est : ℝ) : ℝ :=
  est / tiltFactor ε

theorem tiltedEstimator_def (ε est : ℝ) :
    tiltedEstimator ε est = est / tiltFactor ε := by
  rfl

/-- The asymptotic speedup estimate
`ρ(p, ε, δ) = (log(δ⁻¹) / (log 2 + log(δ⁻¹))) / (1 - p * (1 - √ε) / (1 + √ε) + ε)`
comparing two-stage `DKLR` against `GBAS`. -/
def speedupEstimate (p ε δ : ℝ) : ℝ :=
  (Real.log δ⁻¹ / (Real.log 2 + Real.log δ⁻¹)) *
    (1 / (1 - p * ((1 - Real.sqrt ε) / (1 + Real.sqrt ε)) + ε))

theorem speedupEstimate_def (p ε δ : ℝ) :
    speedupEstimate p ε δ =
      (Real.log δ⁻¹ / (Real.log 2 + Real.log δ⁻¹)) *
        (1 / (1 - p * ((1 - Real.sqrt ε) / (1 + Real.sqrt ε)) + ε)) := by
  rfl

/-! ### Shifted-Grid Unbiased Estimator -/

/-- The `i`-th point `((i + u) / n) mod 1` (`0 ≤ i < n`) of the randomly shifted grid on `[0, 1)`.
-/
def shiftedGridPoint (n i : ℕ) (u : ℝ) : ℝ :=
  Int.fract (((i : ℝ) + u) / (n : ℝ))

theorem shiftedGridPoint_def (n i : ℕ) (u : ℝ) :
    shiftedGridPoint n i u = Int.fract (((i : ℝ) + u) / (n : ℝ)) := by
  rfl

/-- The shifted-grid unbiased estimator
`p̂_unb = (k - 1) * (1 / n) * ∑_{i=0}^{n-1} 1 / F⁻¹_{[G | M]}(U_i)`
where `F⁻¹_{[G | M]}` is `TauCeti.inverseRegularizedGamma M`. -/
def shiftedGridUnbiasedEstimator (k n : ℕ) (M : ℝ) (u : ℝ) : ℝ :=
  ((k : ℝ) - 1) * (1 / (n : ℝ)) *
    ∑ i ∈ Finset.range n, (TauCeti.inverseRegularizedGamma M (shiftedGridPoint n i u))⁻¹

theorem shiftedGridUnbiasedEstimator_def (k n : ℕ) (M : ℝ) (u : ℝ) :
    shiftedGridUnbiasedEstimator k n M u =
      ((k : ℝ) - 1) * (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n, (TauCeti.inverseRegularizedGamma M (shiftedGridPoint n i u))⁻¹ := by
  rfl

/-- The ratio `r = p̂_unb / p̂_b = M * (1 / n) * ∑_{i=0}^{n-1} 1 / F⁻¹_{[G | M]}(U_i)` comparing
the shifted-grid unbiased estimator to the biased `DKLR` estimator `(k - 1) / M`. -/
def unbiasedToBiasedRatio (n : ℕ) (M : ℝ) (u : ℝ) : ℝ :=
  M * (1 / (n : ℝ)) *
    ∑ i ∈ Finset.range n, (TauCeti.inverseRegularizedGamma M (shiftedGridPoint n i u))⁻¹

theorem unbiasedToBiasedRatio_def (n : ℕ) (M : ℝ) (u : ℝ) :
    unbiasedToBiasedRatio n M u =
      M * (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n, (TauCeti.inverseRegularizedGamma M (shiftedGridPoint n i u))⁻¹ := by
  rfl

end Papers.arxiv_2210_12861

end
