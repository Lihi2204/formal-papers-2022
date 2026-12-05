module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Discrete Age
   of Information of Infinite Size Status Updating System", arXiv:2204.11532 (v1),
   https://arxiv.org/abs/2204.11532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11532.AverageAoI
public import PaperLib.Probability.Queueing.DiscreteUpdating
public import PaperLib.Probability.Queueing.DiscreteAoI
public import PaperLib.Probability.Queueing.BufferlessAoI
public import PaperLib.Probability.Queueing.MM1AoI

/-!
# Size-1 $Ber/Geo/1/1$ Benchmark and Continuous-vs-Discrete Gap Analysis

Derivation of the Section IV comparative benchmark formulas for the bufferless discrete
$Ber/Geo/1/1$ system and the continuous-time $M/M/1/1$ and $M/M/1/\infty$ queues from genuine
stochastic queueing and renewal models under standard Lean axioms, together with continuous-versus-
discrete dominance, light-traffic gap boundedness for $\rho < 1/2$, and heavy-traffic gap
divergence as $\rho \to 1^-$.

## Main declarations

- `Papers.arxiv_2204_11532.berGeo11StationaryMeasure_isInvariant_and_unique`,
  `Papers.arxiv_2204_11532.aoiOneMarginal`,
  `Papers.arxiv_2204_11532.aoiOneMarginal_eq_berGeo11Marginal_of_ne`,
  `Papers.arxiv_2204_11532.aoiOneMarginal_eq_map_berGeo11StationaryMeasure_real`,
  `Papers.arxiv_2204_11532.aoiOneMarginal_pos`,
  `Papers.arxiv_2204_11532.hasSum_aoiOneMarginal`,
  `Papers.arxiv_2204_11532.aoiOneMarginalPMF`,
  `Papers.arxiv_2204_11532.aoiOneMarginalPMF_eq_map_berGeo11StationaryPMF`,
  `Papers.arxiv_2204_11532.aoiOneMarginalMeasure`,
  `Papers.arxiv_2204_11532.aoiOneMarginalMeasure_eq_map_berGeo11StationaryMeasure`,
  `Papers.arxiv_2204_11532.map_aoi_eval_berGeo11PathLaw_eq_aoiOneMarginalMeasure`:
  irreducibility and unique stationary measure of `berGeo11Kernel`, derivation of the closed-form
  stationary marginal distribution of $\Delta_1$ for $Ber/Geo/1/1$, positivity, unit mass,
  canonical `PMF ℕ` and `Measure ℕ`, and time-slot stationarity along `berGeo11PathLaw`.
- `Papers.arxiv_2204_11532.aoiOneMeanByLoad`, `Papers.arxiv_2204_11532.aoiOneMean`,
  `Papers.arxiv_2204_11532.aoiOneMean_eq_aoiOneMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiOneMean_eq_integral_berGeo11StationaryMeasure`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad_eq_integral_berGeo11StationaryMeasure`,
  `Papers.arxiv_2204_11532.hasSum_nat_mul_aoiOneMarginal`,
  `Papers.arxiv_2204_11532.integral_aoiOneMarginalMeasure`,
  `Papers.arxiv_2204_11532.tendsto_cesaro_aoiOne_ae`,
  `Papers.arxiv_2204_11532.tendsto_cesaro_aoiOne_L1`,
  `Papers.arxiv_2204_11532.tendsto_cesaro_aoiOneByLoad_ae`:
  closed-form average AoI $\overline{\Delta}_1$, Bochner expectations under the stationary measure
  and marginal measure, and almost-sure and $L^1$ Cesàro ergodic convergence.
- `Papers.arxiv_2204_11532.mm11Mean`,
  `Papers.arxiv_2204_11532.mm11Mean_eq_tendsto_timeAvg_of_isMM1BufferOneQueue`,
  `Papers.arxiv_2204_11532.mm11Mean_eq_ae_tendsto_timeAvg_of_isMM1BufferOneQueue`,
  `Papers.arxiv_2204_11532.mm11Mean_eq_tendsto_timeAvg`,
  `Papers.arxiv_2204_11532.mm11Mean_eq_limUnder_timeAvg`,
  `Papers.arxiv_2204_11532.mm1InfMean`,
  `Papers.arxiv_2204_11532.mm1InfMean_eq_tendsto_timeAvg_of_isMM1Queue`,
  `Papers.arxiv_2204_11532.mm1InfMean_eq_tendsto_timeAvg`,
  `Papers.arxiv_2204_11532.mm1InfMean_eq_limUnder_timeAvg`,
  `Papers.arxiv_2204_11532.exists_section4_stochastic_models_witness`:
  stochastic renewal and queueing derivations of the continuous $M/M/1/1$ and $M/M/1/\infty$
  mean AoI formulas and a simultaneous concrete non-vacuity witness.
- `Papers.arxiv_2204_11532.mm11Mean_sub_aoiOneMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad_lt_mm11Mean`,
  `Papers.arxiv_2204_11532.mm1InfMean_sub_aoiInfMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_lt_mm1InfMean`,
  `Papers.arxiv_2204_11532.mm1InfMean_sub_aoiInfMeanByLoad_lt_of_lt_half`,
  `Papers.arxiv_2204_11532.tendsto_mm1InfMean_sub_aoiInfMeanByLoad_one`:
  strict dominance of continuous over discrete AoI, light-traffic gap bound for $\rho < 1/2$, and
  heavy-traffic divergence as $\rho \to 1^-$.

## Source correspondence

Labels below refer to `bare_conf.tex` (`arXiv:2204.11532v1`):

- Section IV (`\label{sec4}`, `\label{E36}`–`\label{E37}`):
  `Papers.arxiv_2204_11532.berGeo11StationaryMeasure_isInvariant_and_unique`,
  `Papers.arxiv_2204_11532.aoiOneMarginal`,
  `Papers.arxiv_2204_11532.aoiOneMarginal_eq_berGeo11Marginal_of_ne`,
  `Papers.arxiv_2204_11532.aoiOneMarginal_eq_map_berGeo11StationaryMeasure_real`,
  `Papers.arxiv_2204_11532.hasSum_aoiOneMarginal`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad`,
  `Papers.arxiv_2204_11532.aoiOneMean_eq_integral_berGeo11StationaryMeasure`,
  `Papers.arxiv_2204_11532.integral_aoiOneMarginalMeasure`,
  `Papers.arxiv_2204_11532.tendsto_cesaro_aoiOne_ae`.
- Section IV (`\label{E38}`–`\label{E39}` and Property (i), lines 874–875):
  `Papers.arxiv_2204_11532.mm11Mean`,
  `Papers.arxiv_2204_11532.mm11Mean_eq_tendsto_timeAvg_of_isMM1BufferOneQueue`,
  `Papers.arxiv_2204_11532.mm11Mean_eq_tendsto_timeAvg`,
  `Papers.arxiv_2204_11532.mm1InfMean`,
  `Papers.arxiv_2204_11532.mm1InfMean_eq_tendsto_timeAvg_of_isMM1Queue`,
  `Papers.arxiv_2204_11532.mm1InfMean_eq_tendsto_timeAvg`,
  `Papers.arxiv_2204_11532.aoiOneMeanByLoad_lt_mm11Mean`,
  `Papers.arxiv_2204_11532.aoiInfMeanByLoad_lt_mm1InfMean`,
  `Papers.arxiv_2204_11532.mm1InfMean_sub_aoiInfMeanByLoad_lt_of_lt_half`,
  `Papers.arxiv_2204_11532.tendsto_mm1InfMean_sub_aoiInfMeanByLoad_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section SizeOneSystem

/-- Counting-measure irreducibility, invariance, and uniqueness of the stationary probability
measure of the bufferless $Ber/Geo/1/1$ Markov kernel `berGeo11Kernel p γ`. -/
theorem berGeo11StationaryMeasure_isInvariant_and_unique {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    (berGeo11Kernel p γ).IsIrreducible Measure.count ∧
      (berGeo11Kernel p γ).Invariant (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) ∧
      ∀ (μ : Measure DiscreteAoIState) [IsProbabilityMeasure μ],
        (berGeo11Kernel p γ).Invariant μ →
        μ = berGeo11StationaryMeasure hp0 hp1 hq0 hq1 :=
  ⟨isIrreducible_berGeo11Kernel hp0 hp1 hq0 hq1,
    invariant_berGeo11Kernel hp0 hp1 hq0 hq1,
    fun μ _ hinv ↦ eq_berGeo11StationaryMeasure_of_invariant hp0 hp1 hq0 hq1 μ hinv⟩

/-- Stationary marginal weight `Pr{Δ_1 = n}` (`0` at `n = 0`) of the bufferless size-1
$Ber/Geo/1/1$ status updating system. -/
@[expose] noncomputable def aoiOneMarginal (p γ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    p * (1 - p) * γ ^ 3 * ((1 - p) ^ n - (1 - γ) ^ n) /
        ((p + γ - p * γ) * (γ - p) ^ 2) -
      (p * γ) ^ 2 * (n : ℝ) * (1 - γ) ^ n /
        ((p + γ - p * γ) * (γ - p))

/-- Definitional equation for `aoiOneMarginal`. -/
lemma aoiOneMarginal_def (p γ : ℝ) (n : ℕ) :
    aoiOneMarginal p γ n =
      if n = 0 then 0
      else
        p * (1 - p) * γ ^ 3 * ((1 - p) ^ n - (1 - γ) ^ n) /
            ((p + γ - p * γ) * (γ - p) ^ 2) -
          (p * γ) ^ 2 * (n : ℝ) * (1 - γ) ^ n /
            ((p + γ - p * γ) * (γ - p)) := rfl

/-- At `n = 0`, `aoiOneMarginal p γ 0 = 0`. -/
@[simp]
lemma aoiOneMarginal_zero (p γ : ℝ) :
    aoiOneMarginal p γ 0 = 0 := by
  simp [aoiOneMarginal_def]

/-- Closed-form evaluation of `aoiOneMarginal p γ n` for `n ≥ 1`. -/
@[simp, grind =]
lemma aoiOneMarginal_of_one_le (p γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    aoiOneMarginal p γ n =
      p * (1 - p) * γ ^ 3 * ((1 - p) ^ n - (1 - γ) ^ n) /
          ((p + γ - p * γ) * (γ - p) ^ 2) -
        (p * γ) ^ 2 * (n : ℝ) * (1 - γ) ^ n /
          ((p + γ - p * γ) * (γ - p)) := by
  rw [aoiOneMarginal_def]
  simp [show n ≠ 0 by omega]

/-- Evaluation of `aoiOneMarginal p γ 1` at `n = 1`. -/
lemma aoiOneMarginal_one_eq {p γ : ℝ} (hpg : p + γ - p * γ ≠ 0) (hgp : γ ≠ p) :
    aoiOneMarginal p γ 1 = p * γ ^ 2 / (p + γ - p * γ) := by
  rw [aoiOneMarginal_of_one_le p γ le_rfl]
  simp only [pow_one, Nat.cast_one, mul_one]
  have hgp' : γ - p ≠ 0 := sub_ne_zero.mpr hgp
  field_simp [hpg, hgp']
  ring

/-- For `γ ≠ p`, the closed-form formula `aoiOneMarginal p γ n` agrees for every `n : ℕ` with the
Markov-chain stationary marginal `berGeo11Marginal p γ n`. -/
theorem aoiOneMarginal_eq_berGeo11Marginal_of_ne {p γ : ℝ} (hgp : γ ≠ p) (n : ℕ) :
    aoiOneMarginal p γ n = berGeo11Marginal p γ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [aoiOneMarginal_of_one_le p γ (Nat.pos_of_ne_zero hn0),
      berGeo11Marginal_eq_of_ne hgp (Nat.pos_of_ne_zero hn0)]

/-- Derivation of `aoiOneMarginal` as the pushforward real probability mass of the AoI coordinate
under the unique invariant measure `berGeo11StationaryMeasure`. -/
theorem aoiOneMarginal_eq_map_berGeo11StationaryMeasure_real {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) (n : ℕ) :
    aoiOneMarginal p γ n =
      ((berGeo11StationaryMeasure hp0 hp1 hq0 hq1).map DiscreteAoIState.aoi).real {n} := by
  rw [map_aoi_berGeo11StationaryMeasure, berGeo11MarginalMeasure_real_singleton,
    aoiOneMarginal_eq_berGeo11Marginal_of_ne hgp n]

/-- Strict positivity of `aoiOneMarginal p γ n` for all `n ≥ 1` when `0 < p < 1`, `0 < γ < 1`, and
`p ≠ γ`. -/
theorem aoiOneMarginal_pos {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) {n : ℕ} (hn : 1 ≤ n) :
    0 < aoiOneMarginal p γ n := by
  rw [aoiOneMarginal_eq_berGeo11Marginal_of_ne hgp n]
  exact berGeo11Marginal_pos hp0 hp1 hq0 hq1 hn

/-- Nonnegativity of `aoiOneMarginal p γ n` for all `n : ℕ` when `0 < p < 1`, `0 < γ < 1`, and
`p ≠ γ`. -/
theorem aoiOneMarginal_nonneg {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) (n : ℕ) :
    0 ≤ aoiOneMarginal p γ n := by
  rw [aoiOneMarginal_eq_berGeo11Marginal_of_ne hgp n]
  exact berGeo11Marginal_nonneg hp0 hp1 hq0 hq1 n

/-- Total probability mass of `aoiOneMarginal` over `ℕ` equals `1` (`HasSum`). -/
theorem hasSum_aoiOneMarginal {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    HasSum (aoiOneMarginal p γ) 1 := by
  have hfun : aoiOneMarginal p γ = berGeo11Marginal p γ :=
    funext (aoiOneMarginal_eq_berGeo11Marginal_of_ne hgp)
  rw [hfun]
  exact hasSum_berGeo11Marginal hp0 hp1 hq0 hq1

/-- Total probability mass of `aoiOneMarginal` over `ℕ` equals `1` (`tsum`). -/
theorem tsum_aoiOneMarginal {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    (∑' n : ℕ, aoiOneMarginal p γ n) = 1 :=
  (hasSum_aoiOneMarginal hp0 hp1 hq0 hq1 hgp).tsum_eq

/-- Canonical marginal `PMF ℕ` of the stationary Age of Information $\Delta_1$ for the size-1
$Ber/Geo/1/1$ status updating system. -/
@[expose] noncomputable def aoiOneMarginalPMF {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (aoiOneMarginal p γ n),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (aoiOneMarginal_nonneg hp0 hp1 hq0 hq1 hgp)
        (hasSum_aoiOneMarginal hp0 hp1 hq0 hq1 hgp).summable,
        tsum_aoiOneMarginal hp0 hp1 hq0 hq1 hgp, ENNReal.ofReal_one])⟩

/-- Underlying function of `aoiOneMarginalPMF`. -/
lemma aoiOneMarginalPMF_def {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    (aoiOneMarginalPMF hp0 hp1 hq0 hq1 hgp : ℕ → ℝ≥0∞) =
      fun n ↦ ENNReal.ofReal (aoiOneMarginal p γ n) := rfl

/-- Pointwise evaluation of `aoiOneMarginalPMF`. -/
@[simp, grind =]
lemma aoiOneMarginalPMF_apply {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) (n : ℕ) :
    aoiOneMarginalPMF hp0 hp1 hq0 hq1 hgp n = ENNReal.ofReal (aoiOneMarginal p γ n) := rfl

/-- Identification of `aoiOneMarginalPMF` with the AoI pushforward of `berGeo11StationaryPMF`. -/
theorem aoiOneMarginalPMF_eq_map_berGeo11StationaryPMF {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    aoiOneMarginalPMF hp0 hp1 hq0 hq1 hgp =
      (berGeo11StationaryPMF hp0 hp1 hq0 hq1).map DiscreteAoIState.aoi := by
  ext n
  rw [aoiOneMarginalPMF_apply, map_aoi_berGeo11StationaryPMF_apply,
    aoiOneMarginal_eq_berGeo11Marginal_of_ne hgp n]

/-- Canonical stationary probability `Measure ℕ` of $\Delta_1$ for $Ber/Geo/1/1$. -/
@[expose] noncomputable def aoiOneMarginalMeasure {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    Measure ℕ :=
  (aoiOneMarginalPMF hp0 hp1 hq0 hq1 hgp).toMeasure

/-- Definitional equation for `aoiOneMarginalMeasure`. -/
lemma aoiOneMarginalMeasure_def {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp =
      (aoiOneMarginalPMF hp0 hp1 hq0 hq1 hgp).toMeasure := rfl

/-- `aoiOneMarginalMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureAoIOneMarginalMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    IsProbabilityMeasure (aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

/-- Singleton extended-real mass of `aoiOneMarginalMeasure`. -/
@[simp, grind =]
theorem aoiOneMarginalMeasure_apply_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) (n : ℕ) :
    aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp {n} =
      ENNReal.ofReal (aoiOneMarginal p γ n) := by
  rw [aoiOneMarginalMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton n),
    aoiOneMarginalPMF_apply]

/-- Singleton real mass of `aoiOneMarginalMeasure`. -/
@[simp, grind =]
theorem aoiOneMarginalMeasure_real_singleton {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) (n : ℕ) :
    (aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp).real {n} = aoiOneMarginal p γ n := by
  rw [measureReal_def, aoiOneMarginalMeasure_apply_singleton,
    ENNReal.toReal_ofReal (aoiOneMarginal_nonneg hp0 hp1 hq0 hq1 hgp n)]

/-- Identification of `aoiOneMarginalMeasure` with the AoI pushforward of
`berGeo11StationaryMeasure`. -/
theorem aoiOneMarginalMeasure_eq_map_berGeo11StationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp =
      (berGeo11StationaryMeasure hp0 hp1 hq0 hq1).map DiscreteAoIState.aoi := by
  rw [map_aoi_berGeo11StationaryMeasure, aoiOneMarginalMeasure_def, berGeo11MarginalMeasure_def,
    aoiOneMarginalPMF_eq_map_berGeo11StationaryPMF hp0 hp1 hq0 hq1 hgp,
    map_aoi_berGeo11StationaryPMF]

/-- Time-slot stationarity along `berGeo11PathLaw`: at every slot `k : ℕ`, the law of `(ω k).aoi`
under the stationary $Ber/Geo/1/1$ Markov chain equals `aoiOneMarginalMeasure`. -/
theorem map_aoi_eval_berGeo11PathLaw_eq_aoiOneMarginalMeasure {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1)
    (hgp : (γ : ℝ) ≠ (p : ℝ)) (k : ℕ) :
    (berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ).map
        (fun ω : ℕ → DiscreteAoIState ↦ (ω k).aoi) =
      aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp := by
  rw [aoiOneMarginalMeasure_eq_map_berGeo11StationaryMeasure,
    map_aoi_berGeo11StationaryMeasure,
    map_aoi_eval_berGeo11PathLaw_stationary hp0 hp1 hq0 hq1 k]

/-- Closed-form average AoI `overline{Δ}_1` of the size-1 $Ber/Geo/1/1$ system expressed in
`(γ, ρ_d)` where `ρ_d = p / γ` is the discrete traffic intensity. -/
@[expose] noncomputable def aoiOneMeanByLoad (γ ρ : ℝ) : ℝ :=
  berGeo11AverageAoIByLoad γ ρ

/-- Definitional equation for `aoiOneMeanByLoad`. -/
lemma aoiOneMeanByLoad_def (γ ρ : ℝ) :
    aoiOneMeanByLoad γ ρ = 1 / γ * ((1 - γ) + 1 / ρ + ρ / (1 / (1 - γ) + ρ)) :=
  berGeo11AverageAoIByLoad_def γ ρ

/-- Closed-form average AoI `overline{Δ}_1` of the size-1 $Ber/Geo/1/1$ system expressed directly in
`(p, γ)`. -/
@[expose] noncomputable def aoiOneMean (p γ : ℝ) : ℝ :=
  berGeo11AverageAoI p γ

/-- Definitional equation for `aoiOneMean`. -/
lemma aoiOneMean_def (p γ : ℝ) :
    aoiOneMean p γ = (1 - γ) / γ + 1 / p + p * (1 - γ) / (γ * (p + γ - p * γ)) :=
  berGeo11AverageAoI_def p γ

/-- Equivalence of `(p, γ)` and `(γ, ρ_d)` expressions for the size-1 average AoI `aoiOneMean`
when `p ≠ 0`, `γ ≠ 0, 1`, and `p + γ - p * γ ≠ 0`. -/
theorem aoiOneMean_eq_aoiOneMeanByLoad {p γ : ℝ}
    (hp0 : p ≠ 0) (hq0 : γ ≠ 0) (hq1 : γ ≠ 1) (hpg : p + γ - p * γ ≠ 0) :
    aoiOneMean p γ = aoiOneMeanByLoad γ (aoiInfTrafficIntensity p γ) := by
  have htr : aoiInfTrafficIntensity p γ = berGeo11TrafficIntensity p γ := by
    rw [aoiInfTrafficIntensity_def, berGeo11TrafficIntensity_def]
  rw [htr]
  exact berGeo11AverageAoI_eq_berGeo11AverageAoIByLoad hp0 hq0 hq1 hpg

/-- Derivation of `aoiOneMean p γ` as the stationary Bochner expectation of the AoI coordinate
under `berGeo11StationaryMeasure`. -/
theorem aoiOneMean_eq_integral_berGeo11StationaryMeasure {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < γ) (hq1 : γ < 1) :
    aoiOneMean p γ =
      ∫ x : DiscreteAoIState, (x.aoi : ℝ) ∂(berGeo11StationaryMeasure hp0 hp1 hq0 hq1) :=
  (integral_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1).symm

/-- Derivation of `aoiOneMeanByLoad γ ρ` as the stationary Bochner expectation of the AoI
coordinate under `berGeo11StationaryMeasure` with arrival probability `p = ρ * γ`. -/
theorem aoiOneMeanByLoad_eq_integral_berGeo11StationaryMeasure {γ ρ : ℝ}
    (hq0 : 0 < γ) (hq1 : γ < 1) (hρ0 : 0 < ρ) (hργ1 : ρ * γ < 1) :
    aoiOneMeanByLoad γ ρ =
      ∫ x : DiscreteAoIState, (x.aoi : ℝ)
        ∂(berGeo11StationaryMeasure (mul_pos hρ0 hq0) hργ1 hq0 hq1) := by
  have h := integral_aoi_berGeo11StationaryMeasure_eq_byLoad (mul_pos hρ0 hq0) hργ1 hq0 hq1
  rw [berGeo11TrafficIntensity_def, mul_div_cancel_right₀ ρ hq0.ne'] at h
  exact h.symm

/-- Almost-sure Cesàro time-average AoI convergence along the stationary $Ber/Geo/1/1$ Markov
chain path law to `aoiOneMean p γ`. -/
theorem tendsto_cesaro_aoiOne_ae {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    ∀ᵐ ω ∂berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((ω k).aoi : ℝ)) atTop
        (𝓝 (aoiOneMean p γ)) :=
  ae_tendsto_cesaro_aoi_berGeo11PathLaw hp0 hp1 hq0 hq1

/-- $L^1$ Cesàro time-average AoI convergence along the stationary $Ber/Geo/1/1$ Markov chain
path law to `aoiOneMean p γ`. -/
theorem tendsto_cesaro_aoiOne_L1 {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, |(n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((ω k).aoi : ℝ) - aoiOneMean p γ|
        ∂berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ)
      atTop (𝓝 0) :=
  tendsto_integral_abs_cesaro_aoi_berGeo11PathLaw hp0 hp1 hq0 hq1

/-- Almost-sure Cesàro time-average AoI convergence along the stationary $Ber/Geo/1/1$ Markov
chain path law to the load-parameterized mean `aoiOneMeanByLoad γ (aoiInfTrafficIntensity p γ)`. -/
theorem tendsto_cesaro_aoiOneByLoad_ae {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    ∀ᵐ ω ∂berGeo11PathLaw (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) p γ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ((ω k).aoi : ℝ)) atTop
        (𝓝 (aoiOneMeanByLoad γ (aoiInfTrafficIntensity p γ))) := by
  have hpg : (0 : ℝ) < (p : ℝ) + (γ : ℝ) - (p : ℝ) * (γ : ℝ) := by nlinarith
  rw [← aoiOneMean_eq_aoiOneMeanByLoad hp0.ne' hq0.ne' hq1.ne hpg.ne']
  exact tendsto_cesaro_aoiOne_ae hp0 hp1 hq0 hq1

/-- Integrability of `n ↦ (n : ℝ)` under `aoiOneMarginalMeasure`. -/
theorem integrable_aoiOneMarginalMeasure {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp) := by
  rw [aoiOneMarginalMeasure_eq_map_berGeo11StationaryMeasure hp0 hp1 hq0 hq1 hgp]
  exact (integrable_map_measure
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).aestronglyMeasurable
    (measurable_of_countable DiscreteAoIState.aoi).aemeasurable).mpr
    (integrable_aoi_berGeo11StationaryMeasure hp0 hp1 hq0 hq1)

/-- Bochner expectation of AoI under `aoiOneMarginalMeasure` in `(p, γ)`. -/
theorem integral_aoiOneMarginalMeasure {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    ∫ n : ℕ, (n : ℝ) ∂(aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp) = aoiOneMean p γ := by
  rw [aoiOneMarginalMeasure_eq_map_berGeo11StationaryMeasure hp0 hp1 hq0 hq1 hgp,
    map_aoi_berGeo11StationaryMeasure]
  exact integral_berGeo11MarginalMeasure hp0 hp1 hq0 hq1

/-- Bochner expectation of AoI under `aoiOneMarginalMeasure` in `(γ, ρ_d)`. -/
theorem integral_aoiOneMarginalMeasure_eq_byLoad {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    ∫ n : ℕ, (n : ℝ) ∂(aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp) =
      aoiOneMeanByLoad γ (aoiInfTrafficIntensity p γ) := by
  have hpg_pos : 0 < p + γ - p * γ := by nlinarith
  rw [integral_aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp,
    aoiOneMean_eq_aoiOneMeanByLoad hp0.ne' hq0.ne' hq1.ne hpg_pos.ne']

/-- Series expectation derivation for `Ber/Geo/1/1`: for `0 < p < 1`, `0 < γ < 1`, and `p ≠ γ`,
`∑' n : ℕ, n * Pr{Δ_1 = n} = aoiOneMean p γ`. -/
theorem hasSum_nat_mul_aoiOneMarginal {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * aoiOneMarginal p γ n) (aoiOneMean p γ) := by
  set μ := aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp
  have hint : Integrable (fun n : ℕ ↦ (n : ℝ)) μ :=
    integrable_aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) * aoiOneMarginal p γ n) := by
    have hdir : Integrable (fun n : ℕ ↦ (n : ℝ))
        (Measure.sum fun n : ℕ ↦ μ {n} • Measure.dirac n) := by
      rwa [Measure.sum_smul_dirac μ]
    have hs := (integrable_sum_dirac_iff (fun n ↦ measure_ne_top μ {n})).mp hdir
    have heq : (fun n : ℕ ↦ (μ {n}).toReal * ‖(n : ℝ)‖) =
        fun n : ℕ ↦ (n : ℝ) * aoiOneMarginal p γ n := by
      ext n
      rw [← measureReal_def, aoiOneMarginalMeasure_real_singleton,
        Real.norm_of_nonneg (Nat.cast_nonneg n), mul_comm]
    rwa [heq] at hs
  have htsum : (∑' n : ℕ, (n : ℝ) * aoiOneMarginal p γ n) = aoiOneMean p γ := by
    have h := integral_countable hint
    rw [integral_aoiOneMarginalMeasure hp0 hp1 hq0 hq1 hgp] at h
    have hfn : (fun n : ℕ ↦ μ.real {n} • (n : ℝ)) =
        fun n : ℕ ↦ (n : ℝ) * aoiOneMarginal p γ n := by
      ext n
      rw [aoiOneMarginalMeasure_real_singleton, smul_eq_mul, mul_comm]
    rw [hfn] at h
    exact h.symm
  exact htsum ▸ hsum.hasSum

/-- Closed-form `tsum` average AoI for `Ber/Geo/1/1` in `(p, γ)`. -/
theorem tsum_nat_mul_aoiOneMarginal {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    (∑' n : ℕ, (n : ℝ) * aoiOneMarginal p γ n) = aoiOneMean p γ :=
  (hasSum_nat_mul_aoiOneMarginal hp0 hp1 hq0 hq1 hgp).tsum_eq

/-- Closed-form `tsum` average AoI for `Ber/Geo/1/1` in `(γ, ρ_d)`. -/
theorem tsum_nat_mul_aoiOneMarginal_eq_byLoad {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < γ) (hq1 : γ < 1) (hgp : γ ≠ p) :
    (∑' n : ℕ, (n : ℝ) * aoiOneMarginal p γ n) =
      aoiOneMeanByLoad γ (aoiInfTrafficIntensity p γ) := by
  have hpg_pos : 0 < p + γ - p * γ := by nlinarith
  rw [tsum_nat_mul_aoiOneMarginal hp0 hp1 hq0 hq1 hgp,
    aoiOneMean_eq_aoiOneMeanByLoad hp0.ne' hq0.ne' hq1.ne hpg_pos.ne']

end SizeOneSystem

section ContinuousModelsAndGapAnalysis

/-- Average continuous AoI `overline{Δ}_{M/M/1/1}` of a continuous-time size-1 system with
service rate `μ` and traffic load `ρ`. -/
@[expose] noncomputable def mm11Mean (μ ρ : ℝ) : ℝ :=
  mm1BufferOneAverageAoIByLoad μ ρ

/-- Definitional equation for `mm11Mean`. -/
lemma mm11Mean_def (μ ρ : ℝ) :
    mm11Mean μ ρ = 1 / μ * (1 + 1 / ρ + ρ / (1 + ρ)) := by
  rw [mm11Mean, mm1BufferOneAverageAoIByLoad_def, one_div, one_div]

/-- Stochastic renewal derivation of `mm11Mean`: for any bufferless $M/M/1/1$ queue with arrival
rate `ρ * μ` and service rate `μ`, the expected time-average cumulative AoI converges to
`mm11Mean μ ρ` as `T → ∞`. -/
theorem mm11Mean_eq_tendsto_timeAvg_of_isMM1BufferOneQueue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ρ : ℝ} {S Idl : ℕ → Ω → ℝ} (hQ : IsMM1BufferOneQueue (ρ * μ) μ S Idl P) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ ω, cumulativeAoI (mm1BufferOneGenTime (S · ω) (Idl · ω))
          (mm1BufferOneDelivTime (S · ω) (Idl · ω)) T ∂P)
      atTop (𝓝 (mm11Mean μ ρ)) := by
  have h := hQ.tendsto_integral_timeAvg_ageOfInformation
  rwa [mm1BufferOneAverageAoI_eq_mm1BufferOneAverageAoIByLoad,
    mul_div_cancel_right₀ ρ hQ.mu_pos.ne'] at h

/-- Almost-sure sample-path renewal derivation of `mm11Mean`: for any bufferless $M/M/1/1$ queue
with arrival rate `ρ * μ` and service rate `μ`, the time-average cumulative AoI converges almost
surely to `mm11Mean μ ρ` as `T → ∞`. -/
theorem mm11Mean_eq_ae_tendsto_timeAvg_of_isMM1BufferOneQueue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ρ : ℝ} {S Idl : ℕ → Ω → ℝ} (hQ : IsMM1BufferOneQueue (ρ * μ) μ S Idl P) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦
        T⁻¹ * cumulativeAoI (mm1BufferOneGenTime (S · ω) (Idl · ω))
          (mm1BufferOneDelivTime (S · ω) (Idl · ω)) T)
      atTop (𝓝 (mm11Mean μ ρ)) := by
  have h := hQ.ae_tendsto_timeAvg_ageOfInformation
  rwa [mm1BufferOneAverageAoI_eq_mm1BufferOneAverageAoIByLoad,
    mul_div_cancel_right₀ ρ hQ.mu_pos.ne'] at h

/-- Expected time-average AoI convergence to `mm11Mean μ ρ` on the canonical bufferless $M/M/1/1$
path measure `mm1BufferOnePathMeasure (ρ * μ) μ` for `0 < μ` and `0 < ρ`. -/
theorem mm11Mean_eq_tendsto_timeAvg {μ ρ : ℝ} (hμ0 : 0 < μ) (hρ0 : 0 < ρ) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ ω, cumulativeAoI (mm1BufferOneGenTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2))
          (mm1BufferOneDelivTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2)) T
          ∂mm1BufferOnePathMeasure (ρ * μ) μ)
      atTop (𝓝 (mm11Mean μ ρ)) := by
  have h := tendsto_integral_timeAvg_mm1BufferOnePathMeasure_byLoad (mul_pos hρ0 hμ0) hμ0
  rwa [mul_div_cancel_right₀ ρ hμ0.ne'] at h

/-- Representation of `mm11Mean μ ρ` as the `limUnder` of expected time-average cumulative AoI
under `mm1BufferOnePathMeasure (ρ * μ) μ` for `0 < μ` and `0 < ρ`. -/
theorem mm11Mean_eq_limUnder_timeAvg {μ ρ : ℝ} (hμ0 : 0 < μ) (hρ0 : 0 < ρ) :
    mm11Mean μ ρ = limUnder atTop (fun T : ℝ ↦
      T⁻¹ * ∫ ω, cumulativeAoI (mm1BufferOneGenTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2))
        (mm1BufferOneDelivTime (fun n ↦ (ω n).1) (fun n ↦ (ω n).2)) T
        ∂mm1BufferOnePathMeasure (ρ * μ) μ) :=
  (mm11Mean_eq_tendsto_timeAvg hμ0 hρ0).limUnder_eq.symm

/-- Average continuous AoI `overline{Δ}_{M/M/1/\infty}` of a continuous-time infinite-size system
with service rate `μ` and traffic load `ρ`. -/
@[expose] noncomputable def mm1InfMean (μ ρ : ℝ) : ℝ :=
  1 / μ * mm1NormAverageAoI ρ

/-- Definitional equation for `mm1InfMean`. -/
lemma mm1InfMean_def (μ ρ : ℝ) :
    mm1InfMean μ ρ = 1 / μ * (1 + 1 / ρ + ρ ^ 2 / (1 - ρ)) := by
  rw [mm1InfMean, mm1NormAverageAoI_def, ← one_div ρ]

/-- Stochastic queueing derivation of `mm1InfMean`: for any underloaded (`ρ < 1`) stationary FCFS
$M/M/1/\infty$ queue with arrival rate `ρ * μ`, service rate `μ`, and stationary initial wait
`W₀ ~ mm1WaitingMeasure (ρ * μ) μ` independent of `(S, A)`, the expected time-average cumulative
AoI converges to `mm1InfMean μ ρ` as `T → ∞`. -/
theorem mm1InfMean_eq_tendsto_timeAvg_of_isMM1Queue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ ρ : ℝ} (hρ1 : ρ < 1) {S A : ℕ → Ω → ℝ} (hQ : IsMM1Queue (ρ * μ) μ S A P)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀)
    (hW₀_law : HasLaw W₀ (mm1WaitingMeasure (ρ * μ) μ) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ ω, cumulativeAoI (mm1GenTime (A · ω))
          (mm1DelivTime (W₀ ω) (S · ω) (A · ω)) T ∂P)
      atTop (𝓝 (mm1InfMean μ ρ)) := by
  have hlt : ρ * μ < μ := mul_lt_of_lt_one_left hQ.mu_pos hρ1
  have h := hQ.tendsto_integral_timeAvg_ageOfInformation hlt hW₀_meas hW₀_law hW₀_indep
  rw [mm1AverageAoI_eq_inv_mul_mm1NormAverageAoI hQ.mu_pos.ne',
    mul_div_cancel_right₀ ρ hQ.mu_pos.ne', ← one_div] at h
  exact h

/-- Expected time-average AoI convergence to `mm1InfMean μ ρ` on the canonical stationary FCFS
$M/M/1/\infty$ path measure `mm1StationaryPathMeasure (ρ * μ) μ` for `0 < μ` and `0 < ρ < 1`. -/
theorem mm1InfMean_eq_tendsto_timeAvg {μ ρ : ℝ} (hμ0 : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ * ∫ p, cumulativeAoI (mm1GenTime (fun n ↦ (p.2 n).2))
          (mm1DelivTime p.1 (fun n ↦ (p.2 n).1) (fun n ↦ (p.2 n).2)) T
          ∂mm1StationaryPathMeasure (ρ * μ) μ)
      atTop (𝓝 (mm1InfMean μ ρ)) := by
  have hlt : ρ * μ < μ := mul_lt_of_lt_one_left hμ0 hρ1
  have h := tendsto_integral_timeAvg_mm1StationaryPathMeasure_norm (mul_pos hρ0 hμ0) hlt
  rw [mul_div_cancel_right₀ ρ hμ0.ne', ← one_div] at h
  exact h

/-- Representation of `mm1InfMean μ ρ` as the `limUnder` of expected time-average cumulative AoI
under `mm1StationaryPathMeasure (ρ * μ) μ` for `0 < μ` and `0 < ρ < 1`. -/
theorem mm1InfMean_eq_limUnder_timeAvg {μ ρ : ℝ} (hμ0 : 0 < μ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    mm1InfMean μ ρ = limUnder atTop (fun T : ℝ ↦
      T⁻¹ * ∫ p, cumulativeAoI (mm1GenTime (fun n ↦ (p.2 n).2))
        (mm1DelivTime p.1 (fun n ↦ (p.2 n).1) (fun n ↦ (p.2 n).2)) T
        ∂mm1StationaryPathMeasure (ρ * μ) μ) :=
  (mm1InfMean_eq_tendsto_timeAvg hμ0 hρ0 hρ1).limUnder_eq.symm

/-- Simultaneous non-vacuity witness instantiating the $Ber/Geo/1/1$, $M/M/1/1$, and $M/M/1/\infty$
stochastic queueing models at `(p, γ) = (1 / 4, 1 / 2)` and `(μ, ρ) = (1, 1 / 2)` with exact mean
AoI values `27 / 5`, `10 / 3`, and `7 / 2`. -/
theorem exists_section4_stochastic_models_witness :
    ∃ (p γ : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
      (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) (μ ρ : ℝ),
      (p : ℝ) = 1 / 4 ∧ (γ : ℝ) = 1 / 2 ∧ μ = 1 ∧ ρ = 1 / 2 ∧
      (berGeo11Kernel p γ).IsIrreducible Measure.count ∧
      (berGeo11Kernel p γ).Invariant (berGeo11StationaryMeasure hp0 hp1 hq0 hq1) ∧
      aoiOneMean p γ = 27 / 5 ∧
      IsMM1BufferOneQueue (ρ * μ) μ (fun n ω ↦ (ω n).1) (fun n ω ↦ (ω n).2)
        (mm1BufferOnePathMeasure (ρ * μ) μ) ∧
      mm11Mean μ ρ = 10 / 3 ∧
      IsMM1Queue (ρ * μ) μ (fun n q ↦ (q.2 n).1) (fun n q ↦ (q.2 n).2)
        (mm1StationaryPathMeasure (ρ * μ) μ) ∧
      mm1InfMean μ ρ = 7 / 2 := by
  let p₀ : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let γ₀ : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp0 : 0 < (p₀ : ℝ) := by change (0 : ℝ) < 1 / 4; norm_num
  have hp1 : (p₀ : ℝ) < 1 := by change (1 / 4 : ℝ) < 1; norm_num
  have hq0 : 0 < (γ₀ : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have hq1 : (γ₀ : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hlam : (0 : ℝ) < (1 / 2 : ℝ) * 1 := by norm_num
  have hlt : (1 / 2 : ℝ) * 1 < 1 := by norm_num
  refine ⟨p₀, γ₀, hp0, hp1, hq0, hq1, 1, 1 / 2, rfl, rfl, rfl, rfl,
    isIrreducible_berGeo11Kernel hp0 hp1 hq0 hq1,
    invariant_berGeo11Kernel hp0 hp1 hq0 hq1, ?_,
    isMM1BufferOneQueue_mm1BufferOnePathMeasure hlam zero_lt_one, ?_,
    isMM1Queue_mm1StationaryPathMeasure hlam hlt, ?_⟩
  · rw [aoiOneMean_def]
    change (1 - (1 / 2 : ℝ)) / (1 / 2) + 1 / (1 / 4) +
      (1 / 4) * (1 - 1 / 2) / ((1 / 2) * (1 / 4 + 1 / 2 - (1 / 4) * (1 / 2))) = 27 / 5
    norm_num
  · rw [mm11Mean_def]
    norm_num
  · rw [mm1InfMean_def]
    norm_num

/-- Exact gap identity between continuous `M/M/1/1` average AoI and discrete `Ber/Geo/1/1` average
AoI at matching service rate `γ`:
`overline{Δ}_{M/M/1/1}(γ, ρ) - overline{Δ}_{Ber/Geo/1/1}(γ, ρ) = 1 + ρ / ((1+ρ)(1+(1-γ)ρ))`. -/
theorem mm11Mean_sub_aoiOneMeanByLoad {γ ρ : ℝ}
    (hq0 : γ ≠ 0) (hq1 : γ ≠ 1) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ -1) (hden : 1 + (1 - γ) * ρ ≠ 0) :
    mm11Mean γ ρ - aoiOneMeanByLoad γ ρ = 1 + ρ / ((1 + ρ) * (1 + (1 - γ) * ρ)) := by
  rw [mm11Mean_def, aoiOneMeanByLoad_def]
  have h1q : 1 - γ ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hρ_neg : 1 + ρ ≠ 0 := by intro h; exact hρ1 (by linarith)
  have hden2 : 1 + ρ * (1 - γ) ≠ 0 := by
    intro h
    apply hden
    linear_combination h
  have hden' : 1 / (1 - γ) + ρ ≠ 0 := by
    intro h
    have hmul : (1 - γ) * (1 / (1 - γ) + ρ) = 0 := by rw [h, mul_zero]
    have hexp : (1 - γ) * (1 / (1 - γ) + ρ) = 1 + (1 - γ) * ρ := by field_simp [h1q]
    exact hden (hexp ▸ hmul)
  field_simp [hq0, h1q, hρ0, hρ_neg, hden, hden2, hden']
  ring

/-- Strict dominance for size 1: for `0 < γ < 1` and `ρ > 0`, discrete `Ber/Geo/1/1` average AoI
is strictly smaller than continuous `M/M/1/1` average AoI (by more than `1` slot). -/
theorem aoiOneMeanByLoad_lt_mm11Mean {γ ρ : ℝ}
    (hq0 : 0 < γ) (hq1 : γ < 1) (hρ0 : 0 < ρ) :
    aoiOneMeanByLoad γ ρ + 1 < mm11Mean γ ρ := by
  have hden : 0 < 1 + (1 - γ) * ρ := by nlinarith
  rw [← sub_pos,
    show mm11Mean γ ρ - (aoiOneMeanByLoad γ ρ + 1) =
      (mm11Mean γ ρ - aoiOneMeanByLoad γ ρ) - 1 by ring,
    mm11Mean_sub_aoiOneMeanByLoad hq0.ne' hq1.ne hρ0.ne' (by linarith) hden.ne',
    add_sub_cancel_left]
  positivity

/-- Exact gap identity between continuous `M/M/1/∞` average AoI and discrete `Ber/Geo/1/∞` average
AoI at matching service rate `γ`:
`overline{Δ}_{M/M/1/∞}(γ, ρ) - overline{Δ}_{Ber/Geo/1/∞}(γ, ρ) = 1 + ρ^2 / (1 - ρ)`. -/
theorem mm1InfMean_sub_aoiInfMeanByLoad {γ ρ : ℝ}
    (hq0 : γ ≠ 0) (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    mm1InfMean γ ρ - aoiInfMeanByLoad γ ρ = 1 + ρ ^ 2 / (1 - ρ) := by
  rw [mm1InfMean_def, aoiInfMeanByLoad_def]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ1.symm
  field_simp [hq0, hρ0, h1ρ]
  ring

/-- Strict dominance for infinite size: for `0 < γ` and `0 < ρ < 1`, discrete `Ber/Geo/1/∞`
average AoI is strictly smaller than continuous `M/M/1/∞` average AoI (by more than `1` slot). -/
theorem aoiInfMeanByLoad_lt_mm1InfMean {γ ρ : ℝ}
    (hq0 : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    aoiInfMeanByLoad γ ρ + 1 < mm1InfMean γ ρ := by
  rw [← sub_pos,
    show mm1InfMean γ ρ - (aoiInfMeanByLoad γ ρ + 1) =
      (mm1InfMean γ ρ - aoiInfMeanByLoad γ ρ) - 1 by ring,
    mm1InfMean_sub_aoiInfMeanByLoad hq0.ne' hρ0.ne' hρ1.ne, add_sub_cancel_left]
  exact div_pos (sq_pos_of_pos hρ0) (sub_pos.mpr hρ1)

/-- Small-load gap bound for infinite size: for `0 < γ` and light traffic `0 < ρ < 1 / 2`, the
continuous-minus-discrete AoI difference lies strictly in `(1, 3 / 2)`. -/
theorem mm1InfMean_sub_aoiInfMeanByLoad_lt_of_lt_half {γ ρ : ℝ}
    (hq0 : 0 < γ) (hρ0 : 0 < ρ) (hρ_half : ρ < 1 / 2) :
    mm1InfMean γ ρ - aoiInfMeanByLoad γ ρ < 3 / 2 := by
  have hρ1 : ρ < 1 := by linarith
  rw [mm1InfMean_sub_aoiInfMeanByLoad hq0.ne' hρ0.ne' hρ1.ne]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [← sub_pos]
  have heq : 3 / 2 - (1 + ρ ^ 2 / (1 - ρ)) = ((1 - 2 * ρ) * (1 + ρ)) / (2 * (1 - ρ)) := by
    field_simp [h1ρ.ne']
    ring
  rw [heq]
  have h12 : 0 < 1 - 2 * ρ := by linarith
  have h1p : 0 < 1 + ρ := by linarith
  positivity

/-- Heavy-traffic gap divergence for infinite size: as `ρ → 1⁻`, the continuous-minus-discrete AoI
difference `overline{Δ}_{M/M/1/∞}(γ, ρ) - overline{Δ}_{Ber/Geo/1/∞}(γ, ρ)` diverges to `+∞`. -/
theorem tendsto_mm1InfMean_sub_aoiInfMeanByLoad_one {γ : ℝ} (hq0 : γ ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ mm1InfMean γ ρ - aoiInfMeanByLoad γ ρ) (𝓝[<] 1) atTop := by
  have hcont : ContinuousWithinAt (fun ρ : ℝ ↦ (1 + ρ ^ 2) - ρ) (Set.Iio 1) 1 := by fun_prop
  have hev : (fun ρ : ℝ ↦ mm1InfMean γ ρ - aoiInfMeanByLoad γ ρ) =ᶠ[𝓝[<] 1]
      fun ρ : ℝ ↦ ((1 + ρ ^ 2) - ρ) / (1 - ρ) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with ρ hρ
    rw [mm1InfMean_sub_aoiInfMeanByLoad hq0 hρ.1.ne' hρ.2.ne]
    field_simp [(sub_pos.mpr hρ.2).ne']
    ring
  rw [tendsto_congr' hev]
  have hinv : Tendsto (fun ρ : ℝ ↦ (1 - ρ)⁻¹) (𝓝[<] 1) atTop := by
    have hsc : ContinuousAt (fun ρ : ℝ ↦ 1 - ρ) 1 := by fun_prop
    have ht : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝 1) (𝓝 0) := by
      simpa using hsc.tendsto
    have hsub : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨ht.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun ρ (hρ : ρ < 1) ↦ sub_pos.mpr hρ⟩
    exact tendsto_inv_nhdsGT_zero.comp hsub
  have hpos : (0 : ℝ) < (1 + (1 : ℝ) ^ 2) - 1 := by norm_num
  simpa [div_eq_mul_inv] using Tendsto.pos_mul_atTop hpos hcont.tendsto hinv

end ContinuousModelsAndGapAnalysis

end Papers.arxiv_2204_11532
