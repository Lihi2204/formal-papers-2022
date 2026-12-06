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

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Process.Stopping
public import TauCeti.Probability.Distributions.Gamma.Quantile
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Definitions for Tight Relative Estimation of Bernoulli Means

Core probability definitions, natural stream filtrations, stopping-time randomized approximation
schemes (`ras`), shifted (1-based) geometric and negative binomial distributions, uniform and
Bernoulli hitting times, DKLR, GBAS, and two-stage DKLR estimators, tilting constants, and
shifted-grid unbiased estimators from Mark Huber, *Tight relative estimation in the mean of
Bernoulli random variables* (`arXiv:2210.12861v1`).

## Main declarations

* `Papers.arxiv_2210_12861.IsRas`, `Papers.arxiv_2210_12861.streamFiltration`,
  `Papers.arxiv_2210_12861.IsStoppingTimeRas`: $(\epsilon, \delta)$-randomized approximation scheme
  predicates with and without explicit stopping-time filtration and integrability.
* `Papers.arxiv_2210_12861.shiftedGeoMeasure`: 1-based geometric law $\mathrm{Geo}(p)$ on
  `{1, 2, ...}`.
* `Papers.arxiv_2210_12861.shiftedNegBinMeasure`: 1-based negative binomial law
  $\mathrm{NegBin}(k, p)$ on `{k, k + 1, ...}`.
* `Papers.arxiv_2210_12861.uniformBernoulliCount`,
  `Papers.arxiv_2210_12861.uniformHittingTime`, `Papers.arxiv_2210_12861.bernoulliCount`,
  `Papers.arxiv_2210_12861.bernoulliHittingTimeTop`,
  `Papers.arxiv_2210_12861.bernoulliHittingTime`: coupled uniform and Bernoulli stream counts and
  $k$-th success hitting times $T_k(p)$.
* `Papers.arxiv_2210_12861.dklrEstimator`, `Papers.arxiv_2210_12861.gbasEstimator`,
  `Papers.arxiv_2210_12861.gbasRelativeErrorProb`, `Papers.arxiv_2210_12861.findKError`,
  `Papers.arxiv_2210_12861.findK`, `Papers.arxiv_2210_12861.twoStageLowerBound`,
  `Papers.arxiv_2210_12861.twoStagePartitionSteps`, `Papers.arxiv_2210_12861.twoStageGrid`,
  `Papers.arxiv_2210_12861.twoStageSampleSize`,
  `Papers.arxiv_2210_12861.twoStageDklrEstimator`, `Papers.arxiv_2210_12861.gbasStreamSum`,
  `Papers.arxiv_2210_12861.twoStageStoppingTime`,
  `Papers.arxiv_2210_12861.twoStageStreamEstimator`: DKLR, GBAS, and two-stage DKLR estimators
  (both random-variable and Bernoulli-stream stopping-time forms).
* `Papers.arxiv_2210_12861.tiltFactor`, `Papers.arxiv_2210_12861.tiltedEstimator`,
  `Papers.arxiv_2210_12861.speedupEstimate`: tail-balancing tilt factor and speedup formula.
* `Papers.arxiv_2210_12861.shiftedGridPoint`,
  `Papers.arxiv_2210_12861.shiftedGridUnbiasedEstimator`,
  `Papers.arxiv_2210_12861.unbiasedToBiasedRatio`: shifted-grid points, unbiased estimator
  $\hat{p}_{\mathrm{unb}}$, and ratio $r = \hat{p}_{\mathrm{unb}} / \hat{p}_{\mathrm{b}}$.

## Source correspondence

* Section 1 (`arXiv:2210.12861v1`, eqs. (1)–(8)): `IsRas`, `streamFiltration`,
  `IsStoppingTimeRas`, `bernoulliCount`, `bernoulliHittingTimeTop`, `bernoulliHittingTime`,
  `shiftedGeoMeasure`, `dklrConstant`, `dklrSampleSize`, `dklrEstimator`, `gbasEstimator`,
  `gbasRelativeErrorProb`, `gbasSampleSize`, `gbasStreamSum`.
* Section 2 (`arXiv:2210.12861v1`, eqs. (9)–(17) & §2.1): `uniformBernoulliCount`,
  `uniformHittingTime`, `shiftedNegBinMeasure`, `findKError`, `findK`, `twoStageLowerBound`,
  `twoStagePartitionSteps`, `twoStageGrid`, `twoStageSampleSize`, `twoStageDklrEstimator`,
  `twoStageStoppingTime`, `twoStageStreamEstimator`, `tiltFactor`, `tiltedEstimator`,
  `speedupEstimate`.
* Section 3 (`arXiv:2210.12861v1`, eqs. (18)–(23)): `shiftedGridPoint`,
  `shiftedGridUnbiasedEstimator`, `unbiasedToBiasedRatio`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for minor formula discrepancies in `arXiv:2210.12861v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators

/-! ### Randomized Approximation Schemes, Filtrations, and Shifted Discrete Laws -/

/-- An estimator `pHat` on `(Ω, P)` satisfies the `(ε, δ)` relative-error probability bound for
`p`: `ℙ(|pHat / p - 1| > ε) ≤ δ` (`arXiv:2210.12861v1`, §1, eq. (2)). -/
def IsRas {Ω : Type*} [MeasurableSpace Ω] (p ε δ : ℝ) (P : Measure Ω) (pHat : Ω → ℝ) : Prop :=
  P.real {ω : Ω | |pHat ω / p - 1| > ε} ≤ δ

theorem isRas_iff {Ω : Type*} [MeasurableSpace Ω] (p ε δ : ℝ) (P : Measure Ω) (pHat : Ω → ℝ) :
    IsRas p ε δ P pHat ↔ P.real {ω : Ω | |pHat ω / p - 1| > ε} ≤ δ := by
  exact Iff.rfl

/-- The natural stream filtration generated by the first `t` observations `X 0, ..., X (t - 1)`
(`t = 0` corresponds to `⊥`). -/
def streamFiltration {Ω α : Type*} [m : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i)) : Filtration ℕ m where
  seq t := ⨆ (i : ℕ) (_ : i < t), MeasurableSpace.comap (X i) mα
  mono' _ _ hst := iSup₂_mono' fun i hi ↦ ⟨i, lt_of_lt_of_le hi hst, le_rfl⟩
  le' _ := iSup₂_le fun i _ ↦ (hX i).comap_le

theorem streamFiltration_apply {Ω α : Type*} [m : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i)) (t : ℕ) :
    streamFiltration X hX t = ⨆ (i : ℕ) (_ : i < t), MeasurableSpace.comap (X i) mα := by
  rfl

theorem measurable_streamFiltration_of_lt {Ω α : Type*} [MeasurableSpace Ω]
    [mα : MeasurableSpace α] {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i)) {i t : ℕ}
    (hit : i < t) : Measurable[streamFiltration X hX t] (X i) := by
  intro s hs
  exact le_iSup₂ (f := fun i (_ : i < t) ↦ MeasurableSpace.comap (X i) mα) i hit _ ⟨s, hs, rfl⟩

/-- Full stopping-time `(ε, δ)`-randomized approximation scheme (`arXiv:2210.12861v1`, §1,
eqs. (1)–(2)): `τ` is an almost-surely finite, integrable stopping time with respect to the
filtration `ℱ`, `pHat` is measurable with respect to the stopped σ-algebra `ℱ_τ`
(`pHat = pHat(B_1, ..., B_τ)`), and `ℙ(|pHat / p - 1| > ε) ≤ δ`. -/
def IsStoppingTimeRas {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℕ m)
    (p ε δ : ℝ) (P : Measure Ω) (τ : Ω → WithTop ℕ) (pHat : Ω → ℝ) : Prop :=
  ∃ hτ : IsStoppingTime ℱ τ,
    (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
    Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P ∧
    @Measurable Ω ℝ hτ.measurableSpace _ pHat ∧
    IsRas p ε δ P pHat

theorem isStoppingTimeRas_iff {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m}
    {p ε δ : ℝ} {P : Measure Ω} {τ : Ω → WithTop ℕ} {pHat : Ω → ℝ} :
    IsStoppingTimeRas ℱ p ε δ P τ pHat ↔
      ∃ hτ : IsStoppingTime ℱ τ,
        (∀ᵐ ω ∂P, τ ω ≠ ⊤) ∧
        Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P ∧
        @Measurable Ω ℝ hτ.measurableSpace _ pHat ∧
        IsRas p ε δ P pHat := by
  rfl

theorem IsStoppingTimeRas.mk {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m}
    {p ε δ : ℝ} {P : Measure Ω} {τ : Ω → WithTop ℕ} {pHat : Ω → ℝ}
    (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P)
    (hmeas : @Measurable Ω ℝ hτ.measurableSpace _ pHat) (hras : IsRas p ε δ P pHat) :
    IsStoppingTimeRas ℱ p ε δ P τ pHat := by
  exact ⟨hτ, hfin, hint, hmeas, hras⟩

theorem IsStoppingTimeRas.isStoppingTime {Ω : Type*} [m : MeasurableSpace Ω]
    {ℱ : Filtration ℕ m} {p ε δ : ℝ} {P : Measure Ω} {τ : Ω → WithTop ℕ} {pHat : Ω → ℝ}
    (h : IsStoppingTimeRas ℱ p ε δ P τ pHat) : IsStoppingTime ℱ τ := by
  exact h.1

theorem IsStoppingTimeRas.ae_ne_top {Ω : Type*} [m : MeasurableSpace Ω]
    {ℱ : Filtration ℕ m} {p ε δ : ℝ} {P : Measure Ω} {τ : Ω → WithTop ℕ} {pHat : Ω → ℝ}
    (h : IsStoppingTimeRas ℱ p ε δ P τ pHat) : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
  exact h.2.1

theorem IsStoppingTimeRas.integrable {Ω : Type*} [m : MeasurableSpace Ω]
    {ℱ : Filtration ℕ m} {p ε δ : ℝ} {P : Measure Ω} {τ : Ω → WithTop ℕ} {pHat : Ω → ℝ}
    (h : IsStoppingTimeRas ℱ p ε δ P τ pHat) :
    Integrable (fun ω ↦ (((τ ω).untopD 0 : ℕ) : ℝ)) P := by
  exact h.2.2.1

theorem IsStoppingTimeRas.measurable {Ω : Type*} [m : MeasurableSpace Ω]
    {ℱ : Filtration ℕ m} {p ε δ : ℝ} {P : Measure Ω} {τ : Ω → WithTop ℕ} {pHat : Ω → ℝ}
    (h : IsStoppingTimeRas ℱ p ε δ P τ pHat) :
    @Measurable Ω ℝ h.isStoppingTime.measurableSpace _ pHat := by
  exact h.2.2.2.1

theorem IsStoppingTimeRas.isRas {Ω : Type*} [m : MeasurableSpace Ω]
    {ℱ : Filtration ℕ m} {p ε δ : ℝ} {P : Measure Ω} {τ : Ω → WithTop ℕ} {pHat : Ω → ℝ}
    (h : IsStoppingTimeRas ℱ p ε δ P τ pHat) : IsRas p ε δ P pHat := by
  exact h.2.2.2.2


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

/-- Number of successes in the first `t` trials `B 0, ..., B (t - 1)` of a `{0, 1}`-valued
Bernoulli stream `B : ℕ → Ω → ℕ`. -/
def bernoulliCount {Ω : Type*} (B : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range t, B i ω

theorem bernoulliCount_def {Ω : Type*} (B : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    bernoulliCount B t ω = ∑ i ∈ Finset.range t, B i ω := by
  rfl

@[simp]
theorem bernoulliCount_zero {Ω : Type*} (B : ℕ → Ω → ℕ) (ω : Ω) :
    bernoulliCount B 0 ω = 0 := by
  simp [bernoulliCount_def]

theorem bernoulliCount_succ {Ω : Type*} (B : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    bernoulliCount B (t + 1) ω = bernoulliCount B t ω + B t ω := by
  simp [bernoulliCount_def, Finset.sum_range_succ]

theorem bernoulliCount_mono {Ω : Type*} (B : ℕ → Ω → ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (ω : Ω) :
    bernoulliCount B t₁ ω ≤ bernoulliCount B t₂ ω := by
  exact Finset.sum_le_sum_of_subset (Finset.range_mono ht)

theorem measurable_bernoulliCount_streamFiltration {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} (hB : ∀ i, Measurable (B i)) (t : ℕ) :
    Measurable[streamFiltration B hB t] (bernoulliCount B t) := by
  classical
  change Measurable[streamFiltration B hB t] fun ω ↦ ∑ i ∈ Finset.range t, B i ω
  exact Finset.measurable_sum (Finset.range t) fun i hi ↦
    measurable_streamFiltration_of_lt hB (Finset.mem_range.mp hi)

/-- The `WithTop ℕ`-valued `k`-th success hitting time `T_k(B) = inf {t : ∑_{i < t} B_i ≥ k}` on a
Bernoulli stream `B`, taking value `⊤` if fewer than `k` successes ever occur. -/
def bernoulliHittingTimeTop {Ω : Type*} (B : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | k ≤ bernoulliCount B t ω})

theorem bernoulliHittingTimeTop_def {Ω : Type*} (B : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    bernoulliHittingTimeTop B k ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | k ≤ bernoulliCount B t ω}) := by
  rfl

/-- Equivalence `T_k(B) ≤ t ↔ k ≤ ∑_{i < t} B_i` for every `t : ℕ` and `ω : Ω`. -/
theorem bernoulliHittingTimeTop_le_iff {Ω : Type*} (B : ℕ → Ω → ℕ) (k t : ℕ) (ω : Ω) :
    bernoulliHittingTimeTop B k ω ≤ (t : WithTop ℕ) ↔ k ≤ bernoulliCount B t ω := by
  classical
  rw [bernoulliHittingTimeTop_def]
  constructor
  · intro hle
    have hne : ((Nat.cast : ℕ → WithTop ℕ) '' {s : ℕ | k ≤ bernoulliCount B s ω}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hle
    obtain ⟨s, hs, hs_eq⟩ :=
      csInf_mem (s := (Nat.cast : ℕ → WithTop ℕ) '' {s : ℕ | k ≤ bernoulliCount B s ω}) hne
    have hst : (s : WithTop ℕ) ≤ (t : WithTop ℕ) := hs_eq.symm ▸ hle
    exact hs.trans (bernoulliCount_mono B (WithTop.coe_le_coe.mp hst) ω)
  · intro hk
    exact sInf_le ⟨t, hk, rfl⟩

/-- `bernoulliHittingTimeTop B k` is a stopping time with respect to `streamFiltration B hB`. -/
theorem isStoppingTime_bernoulliHittingTimeTop {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} (hB : ∀ i, Measurable (B i)) (k : ℕ) :
    IsStoppingTime (streamFiltration B hB) (bernoulliHittingTimeTop B k) := by
  intro t
  have heq : {ω : Ω | bernoulliHittingTimeTop B k ω ≤ (t : WithTop ℕ)} =
      {ω : Ω | k ≤ bernoulliCount B t ω} := by
    ext ω
    exact bernoulliHittingTimeTop_le_iff B k t ω
  change MeasurableSet[streamFiltration B hB t]
    {ω : Ω | bernoulliHittingTimeTop B k ω ≤ (t : WithTop ℕ)}
  rw [heq]
  exact (measurable_bernoulliCount_streamFiltration hB t) (measurableSet_Ici (a := k))

/-- The `ℕ`-valued `k`-th success hitting time on a Bernoulli stream `B`, returning `0` on the
null event `T_k(B) = ⊤`. -/
def bernoulliHittingTime {Ω : Type*} (B : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℕ :=
  (bernoulliHittingTimeTop B k ω).untopD 0

theorem bernoulliHittingTime_def {Ω : Type*} (B : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    bernoulliHittingTime B k ω = (bernoulliHittingTimeTop B k ω).untopD 0 := by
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

/-- The `Gamma(k, p)` sum `∑_{i < T_k(B)} A_i` generated by running `GBAS` on a Bernoulli stream `B`
and auxiliary rate-1 exponential stream `A` (`arXiv:2210.12861v1`, §1, Theorem 1.1). -/
def gbasStreamSum {Ω : Type*} (B : ℕ → Ω → ℕ) (A : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (bernoulliHittingTime B k ω), A i ω

theorem gbasStreamSum_def {Ω : Type*} (B : ℕ → Ω → ℕ) (A : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    gbasStreamSum B A k ω = ∑ i ∈ Finset.range (bernoulliHittingTime B k ω), A i ω := by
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
§2.2 & Appendix A.2). -/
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

/-- Total Bernoulli-sample stopping time `T₁ + T₂` of `two_stage_dklr` driven by a Bernoulli
stream `B` and auxiliary rate-1 exponential stream `A`: stops at `T₁ = T_{k₁}(B)` if
`a = p̂₁ / (1 + √ε) ≥ 1`, and otherwise continues until `k₁ + K(a)` successes occur. -/
def twoStageStoppingTime {Ω : Type*} (ε δ : ℝ) (k₁ : ℕ) (B : ℕ → Ω → ℕ) (A : ℕ → Ω → ℝ)
    (ω : Ω) : WithTop ℕ :=
  let τ₁ := bernoulliHittingTimeTop B k₁ ω
  if τ₁ = ⊤ then ⊤
  else
    let a := twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω))
    if 1 ≤ a then τ₁
    else bernoulliHittingTimeTop B (k₁ + twoStageSampleSize ε δ a) ω

theorem twoStageStoppingTime_def {Ω : Type*} (ε δ : ℝ) (k₁ : ℕ) (B : ℕ → Ω → ℕ) (A : ℕ → Ω → ℝ)
    (ω : Ω) :
    twoStageStoppingTime ε δ k₁ B A ω =
      let τ₁ := bernoulliHittingTimeTop B k₁ ω
      if τ₁ = ⊤ then ⊤
      else
        let a := twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω))
        if 1 ≤ a then τ₁
        else bernoulliHittingTimeTop B (k₁ + twoStageSampleSize ε δ a) ω := by
  rfl

/-- Bernoulli-stream realization of `two_stage_dklr`: uses `T₁ = T_{k₁}(B)` and `A` for Stage-1
`GBAS`, and uses the subsequent `T₂ = T_{k₁ + K(a)}(B) - T₁` Bernoulli trials for Stage-2
`DKLR`. -/
def twoStageStreamEstimator {Ω : Type*} (ε δ : ℝ) (k₁ : ℕ) (B : ℕ → Ω → ℕ) (A : ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  let a := twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω))
  if 1 ≤ a then 1
  else
    let k₂ := twoStageSampleSize ε δ a
    dklrEstimator k₂ ((bernoulliHittingTime B (k₁ + k₂) ω - bernoulliHittingTime B k₁ ω : ℕ) : ℝ)

theorem twoStageStreamEstimator_def {Ω : Type*} (ε δ : ℝ) (k₁ : ℕ) (B : ℕ → Ω → ℕ)
    (A : ℕ → Ω → ℝ) (ω : Ω) :
    twoStageStreamEstimator ε δ k₁ B A ω =
      let a := twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω))
      if 1 ≤ a then 1
      else
        let k₂ := twoStageSampleSize ε δ a
        dklrEstimator k₂
          ((bernoulliHittingTime B (k₁ + k₂) ω - bernoulliHittingTime B k₁ ω : ℕ) : ℝ) := by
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
