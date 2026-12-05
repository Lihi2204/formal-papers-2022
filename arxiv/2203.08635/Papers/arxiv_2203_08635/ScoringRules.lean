module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Fissler, Hajo Holzmann,
   "Measurability of functionals and of ideal point forecasts", arXiv:2203.08635 (v1),
   https://arxiv.org/abs/2203.08635, DOI: https://doi.org/10.1214/22-EJS2062. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08635.MomentsAndQuantiles

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Measurability of Scoring Rules, CRPS, and Logarithmic Score

This module formalizes Section 5 (`\label{sec:scoring rules}`, lines 699–804) of Tobias Fissler
and Hajo Holzmann, *Measurability of functionals and of ideal point forecasts*
(`arXiv:2203.08635v1`, `main.tex`).

## Main declarations

- **Scoring rules, strict propriety, and forecast evaluation (`\eqref{eq:scorerule}`,
  `\eqref{eq:expvalue}`)**:
  `Papers.«arxiv-2203.08635».ScoringRule`,
  `Papers.«arxiv-2203.08635».expectedScore`,
  `Papers.«arxiv-2203.08635».expectedRealScore`,
  `Papers.«arxiv-2203.08635».IsStrictlyProperScoringRule`,
  `Papers.«arxiv-2203.08635».measurable_forecast_scoringRule`,
  `Papers.«arxiv-2203.08635».measurable_forecast_scoringRule_of_regularCondProb`.
- **Joint measurability from one-sided continuity (`\label{lem:measscore}`)**:
  `Papers.«arxiv-2203.08635».measurable_scoringRule_of_rightContinuous`,
  `Papers.«arxiv-2203.08635».measurable_scoringRule_of_leftContinuous`.
- **Multivariate hyperrectangle extension (Remark, lines 758–760)**:
  `Papers.«arxiv-2203.08635».measurable_scoringRule_hyperrectangle`.
- **Continuous Ranked Probability Score (`\eqref{eq:brierscore}`)**:
  `Papers.«arxiv-2203.08635».crpsIntegrand`,
  `Papers.«arxiv-2203.08635».crpsScore`,
  `Papers.«arxiv-2203.08635».integrable_crpsIntegrand`,
  `Papers.«arxiv-2203.08635».lipschitzWith_crpsScore`,
  `Papers.«arxiv-2203.08635».continuous_crpsScore`,
  `Papers.«arxiv-2203.08635».measurable_crpsScore_left`,
  `Papers.«arxiv-2203.08635».measurable_ereal_crpsScore`,
  `Papers.«arxiv-2203.08635».measurable_crpsScore`,
  `Papers.«arxiv-2203.08635».idealForecast_crpsScore_measurable_of_regularCondProb`.
- **Logarithmic score (`\label{ex:log score}`)**:
  `Papers.«arxiv-2203.08635».logScore`,
  `Papers.«arxiv-2203.08635».IsRightContinuousDensity`,
  `Papers.«arxiv-2203.08635».densityProbaMeasure`,
  `Papers.«arxiv-2203.08635».continuousWithinAt_logScore`,
  `Papers.«arxiv-2203.08635».tendsto_diffQuotient_cdf_density`,
  `Papers.«arxiv-2203.08635».measurable_logScore`,
  `Papers.«arxiv-2203.08635».expDensity`,
  `Papers.«arxiv-2203.08635».isRightContinuousDensity_expDensity`.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.08635v1`, Section 5,
lines 699–804):
- Scoring rules, strict propriety, and forecast evaluation (`\eqref{eq:scorerule}`,
  `\eqref{eq:expvalue}`, lines 703–735): `ScoringRule`, `expectedScore`, `expectedRealScore`,
  `IsStrictlyProperScoringRule`, `measurable_forecast_scoringRule`,
  `measurable_forecast_scoringRule_of_regularCondProb`.
- Lemma (`\label{lem:measscore}`, lines 736–756):
  `measurable_scoringRule_of_rightContinuous`, `measurable_scoringRule_of_leftContinuous`.
- Multivariate hyperrectangle remark (lines 758–760): `measurable_scoringRule_hyperrectangle`.
- Continuous ranked probability score (`\eqref{eq:brierscore}`, lines 762–781):
  `crpsIntegrand`, `crpsScore`, `integrable_crpsIntegrand`, `lipschitzWith_crpsScore`,
  `continuous_crpsScore`, `measurable_crpsScore_left`, `measurable_ereal_crpsScore`,
  `measurable_crpsScore`, `idealForecast_crpsScore_measurable_of_regularCondProb`.
- Logarithmic score (`\label{ex:log score}`, lines 784–804): `logScore`,
  `IsRightContinuousDensity`, `densityProbaMeasure`, `continuousWithinAt_logScore`,
  `tendsto_diffQuotient_cdf_density`, `measurable_logScore`, `expDensity`,
  `isRightContinuousDensity_expDensity`.
-/

@[expose] public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Scoring rules, strict propriety, and forecast evaluation -/

section ScoringRuleDefs

/-- A scoring rule $\mathrm{S} : \mathcal{P} \times \mathcal{O} \to (-\infty, \infty]$ assigning an
extended-real score $\mathrm{S}(P, y) \in (-\infty, \infty]$ to a predictive distribution `P` and an
observation `y` (`\eqref{eq:scorerule}`). -/
abbrev ScoringRule (𝓨 : Type*) [MeasurableSpace 𝓨] : Type _ :=
  ProbabilityMeasure 𝓨 → 𝓨 → EReal

variable {𝓨 : Type*} [MeasurableSpace 𝓨]

/-- Expected score $\mathbb{E}_Q[\mathrm{S}(P; Y)] = \int \mathrm{S}(P; y)\,dQ(y)$ in
`EReal`, defined via the positive and negative extended-real Lebesgue integrals. -/
noncomputable def expectedScore (S_rule : ScoringRule 𝓨)
    (P Q : ProbabilityMeasure 𝓨) : EReal :=
  ((∫⁻ y, (S_rule P y).toENNReal ∂(Q : Measure 𝓨)) : EReal) -
    ((∫⁻ y, (-S_rule P y).toENNReal ∂(Q : Measure 𝓨)) : EReal)

/-- Definitional unfolding of `expectedScore`. -/
theorem expectedScore_def (S_rule : ScoringRule 𝓨) (P Q : ProbabilityMeasure 𝓨) :
    expectedScore S_rule P Q =
      ((∫⁻ y, (S_rule P y).toENNReal ∂(Q : Measure 𝓨)) : EReal) -
        ((∫⁻ y, (-S_rule P y).toENNReal ∂(Q : Measure 𝓨)) : EReal) :=
  rfl

/-- Evaluation formula for `expectedScore`. -/
@[simp, grind =]
theorem expectedScore_apply (S_rule : ScoringRule 𝓨) (P Q : ProbabilityMeasure 𝓨) :
    expectedScore S_rule P Q =
      ((∫⁻ y, (S_rule P y).toENNReal ∂(Q : Measure 𝓨)) : EReal) -
        ((∫⁻ y, (-S_rule P y).toENNReal ∂(Q : Measure 𝓨)) : EReal) :=
  rfl

/-- When `S_rule P` is everywhere nonnegative, `expectedScore S_rule P Q` reduces to the lower
Lebesgue integral `((∫⁻ y, (S_rule P y).toENNReal ∂Q) : EReal)`. -/
theorem expectedScore_eq_lintegral_of_nonneg {S_rule : ScoringRule 𝓨}
    {P : ProbabilityMeasure 𝓨} (hnonneg : ∀ y, 0 ≤ S_rule P y) (Q : ProbabilityMeasure 𝓨) :
    expectedScore S_rule P Q =
      ((∫⁻ y, (S_rule P y).toENNReal ∂(Q : Measure 𝓨)) : EReal) := by
  have hneg : ∀ y, (-S_rule P y).toENNReal = 0 := fun y ↦
    EReal.toENNReal_eq_zero_iff.mpr (by simpa using hnonneg y)
  simp [expectedScore_apply, hneg]

/-- Real-valued expected score $\mathbb{E}_Q[\mathrm{S}(P; Y)] = \int \mathrm{S}(P; y)\,dQ(y)$ for
a real-valued scoring rule `S_real`. -/
noncomputable def expectedRealScore (S_real : ProbabilityMeasure 𝓨 → 𝓨 → ℝ)
    (P Q : ProbabilityMeasure 𝓨) : ℝ :=
  ∫ y, S_real P y ∂(Q : Measure 𝓨)

/-- Definitional unfolding of `expectedRealScore`. -/
theorem expectedRealScore_def (S_real : ProbabilityMeasure 𝓨 → 𝓨 → ℝ)
    (P Q : ProbabilityMeasure 𝓨) :
    expectedRealScore S_real P Q = ∫ y, S_real P y ∂(Q : Measure 𝓨) :=
  rfl

/-- Evaluation formula for `expectedRealScore`. -/
@[simp, grind =]
theorem expectedRealScore_apply (S_real : ProbabilityMeasure 𝓨 → 𝓨 → ℝ)
    (P Q : ProbabilityMeasure 𝓨) :
    expectedRealScore S_real P Q = ∫ y, S_real P y ∂(Q : Measure 𝓨) :=
  rfl

/-- For a `Q`-integrable real-valued scoring rule `S_real P`, the extended-real `expectedScore` of
`fun P y ↦ (S_real P y : EReal)` agrees with `(expectedRealScore S_real P Q : EReal)`. -/
theorem expectedScore_coe_eq_expectedRealScore {S_real : ProbabilityMeasure 𝓨 → 𝓨 → ℝ}
    {P Q : ProbabilityMeasure 𝓨} (hint : Integrable (S_real P) (Q : Measure 𝓨)) :
    expectedScore (fun P y ↦ (S_real P y : EReal)) P Q =
      (expectedRealScore S_real P Q : EReal) := by
  have hneg_lt : (∫⁻ a, ENNReal.ofReal (-S_real P a) ∂(Q : Measure 𝓨)) ≠ ⊤ :=
    hint.neg.lintegral_lt_top.ne
  rw [expectedScore_apply, expectedRealScore_apply,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, EReal.coe_sub]
  simp only [EReal.coe_ennreal_toReal hint.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal hneg_lt]
  congr 1

/-- A scoring rule `S_rule` is strictly `S`-proper if the true distribution `Q ∈ S` uniquely
minimizes the expected score among all `P ∈ S` (`\eqref{eq:scorerule}`–line 721). -/
def IsStrictlyProperScoringRule (S_rule : ScoringRule 𝓨)
    (S : Set (ProbabilityMeasure 𝓨)) : Prop :=
  ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → expectedScore S_rule Q Q < expectedScore S_rule P Q

/-- Definitional unfolding of `IsStrictlyProperScoringRule`. -/
theorem isStrictlyProperScoringRule_def (S_rule : ScoringRule 𝓨)
    (S : Set (ProbabilityMeasure 𝓨)) :
    IsStrictlyProperScoringRule S_rule S =
      (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → expectedScore S_rule Q Q < expectedScore S_rule P Q) :=
  rfl

/-- Characterization of `IsStrictlyProperScoringRule`. -/
@[simp, grind =]
theorem isStrictlyProperScoringRule_iff (S_rule : ScoringRule 𝓨)
    (S : Set (ProbabilityMeasure 𝓨)) :
    IsStrictlyProperScoringRule S_rule S ↔
      ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → expectedScore S_rule Q Q < expectedScore S_rule P Q :=
  Iff.rfl

/-- Equivalence between extended-real and real strict `S`-propriety for a real-valued scoring rule
integrable across `S × S`. -/
theorem isStrictlyProperScoringRule_coe_iff {S_real : ProbabilityMeasure 𝓨 → 𝓨 → ℝ}
    {S : Set (ProbabilityMeasure 𝓨)}
    (hint : ∀ P ∈ S, ∀ Q ∈ S, Integrable (S_real P) (Q : Measure 𝓨)) :
    IsStrictlyProperScoringRule (fun P y ↦ (S_real P y : EReal)) S ↔
      ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → expectedRealScore S_real Q Q < expectedRealScore S_real P Q := by
  simp only [isStrictlyProperScoringRule_iff]
  refine ⟨fun h P hP Q hQ hne ↦ ?_, fun h P hP Q hQ hne ↦ ?_⟩
  · have hlt := h P hP Q hQ hne
    rwa [expectedScore_coe_eq_expectedRealScore (hint Q hQ Q hQ),
      expectedScore_coe_eq_expectedRealScore (hint P hP Q hQ), EReal.coe_lt_coe_iff] at hlt
  · rw [expectedScore_coe_eq_expectedRealScore (hint Q hQ Q hQ),
      expectedScore_coe_eq_expectedRealScore (hint P hP Q hQ), EReal.coe_lt_coe_iff]
    exact h P hP Q hQ hne

end ScoringRuleDefs

section ForecastEvaluation

/-- **Forecast evaluation measurability (`\eqref{eq:expvalue}`).** If `S_rule : ↥S → 𝓨 → EReal`
is jointly measurable, `mF ≤ mΩ`, `κ` is a Markov kernel from `(Ω, mF)` to `𝓨` taking values in
`S`, and `Y : Ω → 𝓨` is `mΩ`-measurable, then the realized forecast score
`ω ↦ S_rule ⟨κ.probabilityMeasure ω, hmem ω⟩ (Y ω)` is `mΩ`-measurable. -/
theorem measurable_forecast_scoringRule {Ω 𝓨 : Type*} [MeasurableSpace 𝓨]
    {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {S : Set (ProbabilityMeasure 𝓨)} {S_rule : ↥S → 𝓨 → EReal}
    (hS : Measurable (Function.uncurry S_rule))
    (κ : @Kernel Ω 𝓨 mF _) [@IsMarkovKernel Ω 𝓨 mF _ κ]
    (hmem : ∀ ω, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ _ ω ∈ S)
    {Y : Ω → 𝓨} (hY : Measurable[mΩ] Y) :
    Measurable[mΩ]
      (fun ω ↦ S_rule ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ _ ω, hmem ω⟩ (Y ω)) := by
  have hk_mF : @Measurable Ω (ProbabilityMeasure 𝓨) mF _
      (@Kernel.probabilityMeasure Ω 𝓨 _ mF κ _) :=
    @Kernel.measurable_probabilityMeasure Ω 𝓨 _ mF κ _
  have hk_mΩ : Measurable[mΩ] (@Kernel.probabilityMeasure Ω 𝓨 _ mF κ _) :=
    hk_mF.mono hmF le_rfl
  have hpair : Measurable[mΩ]
      (fun ω ↦ ((⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ _ ω, hmem ω⟩ : ↥S), Y ω)) :=
    (Measurable.subtype_mk hk_mΩ).prodMk hY
  exact hS.comp hpair

/-- Specialization of `measurable_forecast_scoringRule` to a regular conditional probability `κ`
of `Y` given `mF ≤ mΩ` (`\eqref{eq:expvalue}`). -/
theorem measurable_forecast_scoringRule_of_regularCondProb {Ω 𝓨 : Type*} [MeasurableSpace 𝓨]
    {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    {P : Measure Ω} {Y : Ω → 𝓨} (hY : Measurable[mΩ] Y)
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {S : Set (ProbabilityMeasure 𝓨)} {S_rule : ↥S → 𝓨 → EReal}
    (hS : Measurable (Function.uncurry S_rule))
    (hmem : ∀ ω, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S) :
    Measurable[mΩ]
      (fun ω ↦ S_rule ⟨@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω, hmem ω⟩ (Y ω)) := by
  let _ : IsMarkovKernel κ := hκ.1
  exact measurable_forecast_scoringRule hmF hS κ hmem hY

end ForecastEvaluation

/-! ### Section 2: Lemma `\label{lem:measscore}` and hyperrectangle extension -/

section LemmaMeasScore

private noncomputable def dyadicCeilIndex (n : ℕ) (t : ℝ) : ℤ :=
  ⌈t * (2 : ℝ) ^ n⌉ - 1

private lemma measurable_dyadicCeilIndex (n : ℕ) : Measurable (dyadicCeilIndex n) := by
  refine Monotone.measurable fun s t hst ↦ ?_
  unfold dyadicCeilIndex
  gcongr

private lemma dyadicCeilIndex_bounds (n : ℕ) (t : ℝ) :
    ((dyadicCeilIndex n t : ℝ) / (2 : ℝ) ^ n) < t ∧
      t ≤ (((dyadicCeilIndex n t + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) ∧
      (((dyadicCeilIndex n t + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) ≤ t + 1 / (2 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  unfold dyadicCeilIndex
  have h1 : ((⌈t * (2 : ℝ) ^ n⌉ - 1 : ℤ) : ℝ) < t * (2 : ℝ) ^ n := by
    push_cast
    linarith [Int.ceil_lt_add_one (t * (2 : ℝ) ^ n)]
  have h2 : t * (2 : ℝ) ^ n ≤ (((⌈t * (2 : ℝ) ^ n⌉ - 1 + 1 : ℤ) : ℝ)) := by
    push_cast
    linarith [Int.le_ceil (t * (2 : ℝ) ^ n)]
  have h3 : (((⌈t * (2 : ℝ) ^ n⌉ - 1 + 1 : ℤ) : ℝ)) ≤ t * (2 : ℝ) ^ n + 1 := by
    push_cast
    linarith [Int.ceil_lt_add_one (t * (2 : ℝ) ^ n)]
  refine ⟨(div_lt_iff₀ hpos).mpr h1, (le_div_iff₀ hpos).mpr h2, ?_⟩
  rw [div_le_iff₀ hpos]
  linarith [one_div_mul_cancel hpos.ne']

private noncomputable def dyadicRightGrid (O : Set ℝ) (y₀ : ↥O) (n : ℕ) (k : ℤ) : ↥O := by
  classical
  let r : ℝ := ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
  let I : Set ℝ := Set.Ioc ((k : ℝ) / (2 : ℝ) ^ n) r
  exact if hr : r ∈ O then ⟨r, hr⟩
    else if hs : sSup (O ∩ I) ∈ O then ⟨sSup (O ∩ I), hs⟩
    else y₀

private lemma tendsto_dyadicRightGrid {O : Set ℝ} (hO : O.OrdConnected) (y₀ y : ↥O) :
    Tendsto (fun n ↦ dyadicRightGrid O y₀ n (dyadicCeilIndex n (y : ℝ)))
      atTop (𝓝[Set.Ici y] y) := by
  rw [tendsto_nhdsWithin_iff]
  by_cases hmax : ∃ w ∈ O, (y : ℝ) < w
  · obtain ⟨w, hwO, hyw⟩ := hmax
    have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hev : ∀ᶠ n in atTop,
        (y : ℝ) ≤ (dyadicRightGrid O y₀ n (dyadicCeilIndex n (y : ℝ)) : ℝ) ∧
        (dyadicRightGrid O y₀ n (dyadicCeilIndex n (y : ℝ)) : ℝ) ≤
          (y : ℝ) + 1 / (2 : ℝ) ^ n := by
      filter_upwards [hpow.eventually (gt_mem_nhds (sub_pos.mpr hyw))] with n hn
      obtain ⟨_, hyr, hr_le⟩ := dyadicCeilIndex_bounds n (y : ℝ)
      let k := dyadicCeilIndex n (y : ℝ)
      let r : ℝ := ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
      have hrO : r ∈ O := hO.out y.2 hwO ⟨hyr, by linarith⟩
      have hgrid : dyadicRightGrid O y₀ n k = ⟨r, hrO⟩ := by
        dsimp only [dyadicRightGrid]
        rw [dite_eq_left hrO]
      rw [hgrid]
      exact ⟨hyr, hr_le⟩
    refine ⟨?_, ?_⟩
    · rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
      have hlim : Tendsto (fun n : ℕ ↦ (y : ℝ) + 1 / (2 : ℝ) ^ n) atTop (𝓝 (y : ℝ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (y : ℝ))).add hpow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
      · filter_upwards [hev] with n hn
        dsimp only [Function.comp_apply]
        exact hn.1
      · filter_upwards [hev] with n hn
        dsimp only [Function.comp_apply]
        exact hn.2
    · filter_upwards [hev] with n hn
      exact hn.1
  · push Not at hmax
    have hconst : ∀ n : ℕ, dyadicRightGrid O y₀ n (dyadicCeilIndex n (y : ℝ)) = y := by
      intro n
      obtain ⟨hly, hyr, _⟩ := dyadicCeilIndex_bounds n (y : ℝ)
      let k := dyadicCeilIndex n (y : ℝ)
      let r : ℝ := ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
      let I : Set ℝ := Set.Ioc ((k : ℝ) / (2 : ℝ) ^ n) r
      by_cases hrO : r ∈ O
      · have hyr_eq : r = (y : ℝ) := le_antisymm (hmax r hrO) hyr
        dsimp only [dyadicRightGrid]
        rw [dite_eq_left hrO]
        exact Subtype.ext hyr_eq
      · have hgreatest : IsGreatest (O ∩ I) (y : ℝ) := by
          refine ⟨⟨y.2, hly, hyr⟩, ?_⟩
          rintro z ⟨hzO, _⟩
          exact hmax z hzO
        have hsup : sSup (O ∩ I) = (y : ℝ) := hgreatest.csSup_eq
        have hsO : sSup (O ∩ I) ∈ O := hsup ▸ y.2
        dsimp only [dyadicRightGrid]
        rw [dite_eq_right hrO, dite_eq_left hsO]
        exact Subtype.ext hsup
    simp_rw [hconst]
    exact ⟨tendsto_const_nhds, Eventually.of_forall fun _ ↦ le_rfl⟩

private noncomputable def dyadicFloorIndex (n : ℕ) (t : ℝ) : ℤ :=
  ⌊t * (2 : ℝ) ^ n⌋

private lemma measurable_dyadicFloorIndex (n : ℕ) : Measurable (dyadicFloorIndex n) := by
  refine Monotone.measurable fun s t hst ↦ ?_
  unfold dyadicFloorIndex
  gcongr

private lemma dyadicFloorIndex_bounds (n : ℕ) (t : ℝ) :
    ((dyadicFloorIndex n t : ℝ) / (2 : ℝ) ^ n) ≤ t ∧
      t < (((dyadicFloorIndex n t + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n) ∧
      t - 1 / (2 : ℝ) ^ n ≤ ((dyadicFloorIndex n t : ℝ) / (2 : ℝ) ^ n) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  unfold dyadicFloorIndex
  have h1 : ((⌊t * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) ≤ t * (2 : ℝ) ^ n :=
    Int.floor_le (t * (2 : ℝ) ^ n)
  have h2 : t * (2 : ℝ) ^ n < (((⌊t * (2 : ℝ) ^ n⌋ + 1 : ℤ) : ℝ)) := by
    push_cast
    exact Int.lt_floor_add_one (t * (2 : ℝ) ^ n)
  have h3 : t * (2 : ℝ) ^ n - 1 ≤ ((⌊t * (2 : ℝ) ^ n⌋ : ℤ) : ℝ) := by
    linarith [Int.lt_floor_add_one (t * (2 : ℝ) ^ n)]
  refine ⟨(div_le_iff₀ hpos).mpr h1, (lt_div_iff₀ hpos).mpr h2, ?_⟩
  rw [le_div_iff₀ hpos]
  linarith [one_div_mul_cancel hpos.ne']

private noncomputable def dyadicLeftGrid (O : Set ℝ) (y₀ : ↥O) (n : ℕ) (k : ℤ) : ↥O := by
  classical
  let l : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  let I : Set ℝ := Set.Ico l (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
  exact if hl : l ∈ O then ⟨l, hl⟩
    else if hs : sInf (O ∩ I) ∈ O then ⟨sInf (O ∩ I), hs⟩
    else y₀

private lemma tendsto_dyadicLeftGrid {O : Set ℝ} (hO : O.OrdConnected) (y₀ y : ↥O) :
    Tendsto (fun n ↦ dyadicLeftGrid O y₀ n (dyadicFloorIndex n (y : ℝ)))
      atTop (𝓝[Set.Iic y] y) := by
  rw [tendsto_nhdsWithin_iff]
  by_cases hmin : ∃ w ∈ O, w < (y : ℝ)
  · obtain ⟨w, hwO, hwy⟩ := hmin
    have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    have hev : ∀ᶠ n in atTop,
        (y : ℝ) - 1 / (2 : ℝ) ^ n ≤
          (dyadicLeftGrid O y₀ n (dyadicFloorIndex n (y : ℝ)) : ℝ) ∧
        (dyadicLeftGrid O y₀ n (dyadicFloorIndex n (y : ℝ)) : ℝ) ≤ (y : ℝ) := by
      filter_upwards [hpow.eventually (gt_mem_nhds (sub_pos.mpr hwy))] with n hn
      obtain ⟨hly, _, hl_ge⟩ := dyadicFloorIndex_bounds n (y : ℝ)
      let k := dyadicFloorIndex n (y : ℝ)
      let l : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      have hlO : l ∈ O := hO.out hwO y.2 ⟨by linarith, hly⟩
      have hgrid : dyadicLeftGrid O y₀ n k = ⟨l, hlO⟩ := by
        dsimp only [dyadicLeftGrid]
        rw [dite_eq_left hlO]
      rw [hgrid]
      exact ⟨hl_ge, hly⟩
    refine ⟨?_, ?_⟩
    · rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
      have hlim : Tendsto (fun n : ℕ ↦ (y : ℝ) - 1 / (2 : ℝ) ^ n) atTop (𝓝 (y : ℝ)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (y : ℝ))).sub hpow
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
      · filter_upwards [hev] with n hn
        dsimp only [Function.comp_apply]
        exact hn.1
      · filter_upwards [hev] with n hn
        dsimp only [Function.comp_apply]
        exact hn.2
    · filter_upwards [hev] with n hn
      exact hn.2
  · push Not at hmin
    have hconst : ∀ n : ℕ, dyadicLeftGrid O y₀ n (dyadicFloorIndex n (y : ℝ)) = y := by
      intro n
      obtain ⟨hly, hyu, _⟩ := dyadicFloorIndex_bounds n (y : ℝ)
      let k := dyadicFloorIndex n (y : ℝ)
      let l : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      let I : Set ℝ := Set.Ico l (((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
      by_cases hlO : l ∈ O
      · have hly_eq : l = (y : ℝ) := le_antisymm hly (hmin l hlO)
        dsimp only [dyadicLeftGrid]
        rw [dite_eq_left hlO]
        exact Subtype.ext hly_eq
      · have hleast : IsLeast (O ∩ I) (y : ℝ) := by
          refine ⟨⟨y.2, hly, hyu⟩, ?_⟩
          rintro z ⟨hzO, _⟩
          exact hmin z hzO
        have hinf : sInf (O ∩ I) = (y : ℝ) := hleast.csInf_eq
        have hsO : sInf (O ∩ I) ∈ O := hinf ▸ y.2
        dsimp only [dyadicLeftGrid]
        rw [dite_eq_right hlO, dite_eq_left hsO]
        exact Subtype.ext hinf
    simp_rw [hconst]
    exact ⟨tendsto_const_nhds, Eventually.of_forall fun _ ↦ le_rfl⟩

private lemma measurable_uncurry_of_countable_slices {𝒳 ι : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    {g : 𝒳 → ι → EReal} (hg : ∀ k : ι, Measurable (fun x : 𝒳 ↦ g x k)) :
    Measurable (Function.uncurry g) := by
  intro E hE
  have hpre : Function.uncurry g ⁻¹' E =
      ⋃ k : ι, ((fun x : 𝒳 ↦ g x k) ⁻¹' E) ×ˢ {k} := by
    ext ⟨x, k⟩
    simp only [Function.uncurry_apply_pair, mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨k, hx, rfl⟩, fun ⟨k', hx, hkk'⟩ ↦ hkk' ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hg k hE).prod (measurableSet_singleton k)

private lemma measurable_of_rightContinuous_interval {𝒳 : Type*} [MeasurableSpace 𝒳]
    {O : Set ℝ} (hO : O.OrdConnected) {f : 𝒳 → ↥O → EReal}
    (hmeas : ∀ y : ↥O, Measurable (fun x : 𝒳 ↦ f x y))
    (hrc : ∀ x : 𝒳, ∀ y : ↥O, ContinuousWithinAt (f x) (Set.Ici y) y) :
    Measurable (Function.uncurry f) := by
  rcases isEmpty_or_nonempty ↥O with hempty | hne
  · intro E _
    have hsub : Function.uncurry f ⁻¹' E = ∅ := by
      ext ⟨_, y⟩
      exact isEmptyElim y
    rw [hsub]
    exact MeasurableSet.empty
  · obtain ⟨y₀⟩ := hne
    let approx : ℕ → 𝒳 × ↥O → EReal := fun n q ↦
      f q.1 (dyadicRightGrid O y₀ n (dyadicCeilIndex n (q.2 : ℝ)))
    have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
      intro n
      have hgrid : Measurable (fun q : 𝒳 × ↥O ↦ (q.1, dyadicCeilIndex n (q.2 : ℝ))) :=
        measurable_fst.prodMk
          ((measurable_dyadicCeilIndex n).comp (measurable_subtype_coe.comp measurable_snd))
      have hslice : Measurable (Function.uncurry fun x : 𝒳 ↦ fun k : ℤ ↦
          f x (dyadicRightGrid O y₀ n k)) :=
        measurable_uncurry_of_countable_slices fun k ↦ hmeas (dyadicRightGrid O y₀ n k)
      exact hslice.comp hgrid
    have htend : ∀ q : 𝒳 × ↥O, Tendsto (fun n ↦ approx n q) atTop
        (𝓝 (Function.uncurry f q)) := fun ⟨x, y⟩ ↦
      (hrc x y).tendsto.comp (tendsto_dyadicRightGrid hO y₀ y)
    exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)

private lemma measurable_of_rightContinuous_real {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f : 𝒳 → ℝ → EReal}
    (hmeas : ∀ y : ℝ, Measurable (fun x : 𝒳 ↦ f x y))
    (hrc : ∀ x : 𝒳, ∀ y : ℝ, ContinuousWithinAt (f x) (Set.Ici y) y) :
    Measurable (Function.uncurry f) := by
  let g : 𝒳 → ↥(Set.univ : Set ℝ) → EReal := fun x y ↦ f x y.1
  have hg : Measurable (Function.uncurry g) :=
    measurable_of_rightContinuous_interval ordConnected_univ
      (fun y ↦ hmeas y.1)
      (fun x y ↦ (hrc x y.1).comp continuous_subtype_val.continuousWithinAt fun _ hz ↦ hz)
  have heq : Function.uncurry f =
      fun q : 𝒳 × ℝ ↦ Function.uncurry g (q.1, ⟨q.2, Set.mem_univ q.2⟩) := rfl
  rw [heq]
  exact hg.comp (measurable_fst.prodMk (measurable_snd.subtype_mk))

/-- **Joint measurability from right-continuity (`\label{lem:measscore}`).** For any interval
`O : Set ℝ` (`O.OrdConnected`), any family `S : Set (ProbabilityMeasure ↥O)`, and any scoring rule
`S_rule : ↥S → ↥O → EReal` that is trace-Giry measurable in `P` for every `y ∈ O` and
right-continuous in `y` for every `P ∈ S`, `Function.uncurry S_rule` is jointly measurable. -/
theorem measurable_scoringRule_of_rightContinuous {O : Set ℝ} (hO : O.OrdConnected)
    {S : Set (ProbabilityMeasure ↥O)} {S_rule : ↥S → ↥O → EReal}
    (hmeas : ∀ y : ↥O, Measurable (fun P : ↥S ↦ S_rule P y))
    (hrc : ∀ P : ↥S, ∀ y : ↥O, ContinuousWithinAt (S_rule P) (Set.Ici y) y) :
    Measurable (Function.uncurry S_rule) :=
  measurable_of_rightContinuous_interval hO hmeas hrc

/-- **Joint measurability from left-continuity (`\label{lem:measscore}`).** Symmetric counterpart
of `measurable_scoringRule_of_rightContinuous` for left-continuous scoring rules on an interval
`O : Set ℝ`. -/
theorem measurable_scoringRule_of_leftContinuous {O : Set ℝ} (hO : O.OrdConnected)
    {S : Set (ProbabilityMeasure ↥O)} {S_rule : ↥S → ↥O → EReal}
    (hmeas : ∀ y : ↥O, Measurable (fun P : ↥S ↦ S_rule P y))
    (hlc : ∀ P : ↥S, ∀ y : ↥O, ContinuousWithinAt (S_rule P) (Set.Iic y) y) :
    Measurable (Function.uncurry S_rule) := by
  rcases isEmpty_or_nonempty ↥O with hempty | hne
  · intro E _
    have hsub : Function.uncurry S_rule ⁻¹' E = ∅ := by
      ext ⟨_, y⟩
      exact isEmptyElim y
    rw [hsub]
    exact MeasurableSet.empty
  · obtain ⟨y₀⟩ := hne
    let approx : ℕ → ↥S × ↥O → EReal := fun n q ↦
      S_rule q.1 (dyadicLeftGrid O y₀ n (dyadicFloorIndex n (q.2 : ℝ)))
    have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
      intro n
      have hgrid : Measurable (fun q : ↥S × ↥O ↦ (q.1, dyadicFloorIndex n (q.2 : ℝ))) :=
        measurable_fst.prodMk
          ((measurable_dyadicFloorIndex n).comp (measurable_subtype_coe.comp measurable_snd))
      have hslice : Measurable (Function.uncurry fun P : ↥S ↦ fun k : ℤ ↦
          S_rule P (dyadicLeftGrid O y₀ n k)) :=
        measurable_uncurry_of_countable_slices fun k ↦ hmeas (dyadicLeftGrid O y₀ n k)
      exact hslice.comp hgrid
    have htend : ∀ q : ↥S × ↥O, Tendsto (fun n ↦ approx n q) atTop
        (𝓝 (Function.uncurry S_rule q)) := fun ⟨P, y⟩ ↦
      (hlc P y).tendsto.comp (tendsto_dyadicLeftGrid hO y₀ y)
    exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)

private noncomputable def dyadicMultiGrid {d : ℕ} (O : Fin d → Set ℝ)
    (y₀ : ∀ i, ↥(O i)) (n : ℕ) (k : Fin d → ℤ) : ↥(Set.univ.pi O) :=
  ⟨fun i ↦ (dyadicRightGrid (O i) (y₀ i) n (k i) : ℝ),
    fun i _ ↦ (dyadicRightGrid (O i) (y₀ i) n (k i)).2⟩

private lemma tendsto_dyadicMultiGrid {d : ℕ} {O : Fin d → Set ℝ}
    (hO : ∀ i, (O i).OrdConnected) (y₀ : ∀ i, ↥(O i)) (y : ↥(Set.univ.pi O)) :
    Tendsto (fun n ↦ dyadicMultiGrid O y₀ n (fun i ↦ dyadicCeilIndex n (y.1 i)))
      atTop (𝓝[Set.Ici y] y) := by
  rw [tendsto_nhdsWithin_iff]
  have hcoord : ∀ i : Fin d,
      Tendsto (fun n ↦ dyadicRightGrid (O i) (y₀ i) n (dyadicCeilIndex n (y.1 i)))
        atTop (𝓝[Set.Ici ⟨y.1 i, y.2 i trivial⟩] ⟨y.1 i, y.2 i trivial⟩) :=
    fun i ↦ tendsto_dyadicRightGrid (hO i) (y₀ i) ⟨y.1 i, y.2 i trivial⟩
  refine ⟨?_, ?_⟩
  · rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff, tendsto_pi_nhds]
    intro i
    exact (Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mp
      (tendsto_nhdsWithin_iff.mp (hcoord i)).1)
  · have hev_all : ∀ᶠ n in atTop, ∀ i : Fin d,
        y.1 i ≤ (dyadicRightGrid (O i) (y₀ i) n (dyadicCeilIndex n (y.1 i)) : ℝ) :=
      eventually_all.mpr fun i ↦ (tendsto_nhdsWithin_iff.mp (hcoord i)).2
    filter_upwards [hev_all] with n hn i
    exact hn i

/-- **Multivariate hyperrectangle extension (Section 5 Remark, lines 758–760).** If
`H = Set.univ.pi O` is a hyperrectangle in `Fin d → ℝ` with interval sides `O i`, and
`S_rule : ↥S → ↥H → EReal` is trace-Giry measurable in `P` for every `y ∈ H` and coordinatewise
right-continuous (`ContinuousWithinAt (S_rule P) (Set.Ici y) y`) for every `P ∈ S`, then
`Function.uncurry S_rule` is jointly measurable. -/
theorem measurable_scoringRule_hyperrectangle {d : ℕ} {O : Fin d → Set ℝ}
    (hO : ∀ i, (O i).OrdConnected)
    {S : Set (ProbabilityMeasure ↥(Set.univ.pi O))}
    {S_rule : ↥S → ↥(Set.univ.pi O) → EReal}
    (hmeas : ∀ y : ↥(Set.univ.pi O), Measurable (fun P : ↥S ↦ S_rule P y))
    (hrc : ∀ P : ↥S, ∀ y : ↥(Set.univ.pi O), ContinuousWithinAt (S_rule P) (Set.Ici y) y) :
    Measurable (Function.uncurry S_rule) := by
  rcases Classical.em (∀ i : Fin d, Nonempty ↥(O i)) with hne | hnot
  · let y₀ : ∀ i : Fin d, ↥(O i) := fun i ↦ Classical.choice (hne i)
    let approx : ℕ → ↥S × ↥(Set.univ.pi O) → EReal := fun n q ↦
      S_rule q.1 (dyadicMultiGrid O y₀ n (fun i ↦ dyadicCeilIndex n (q.2.1 i)))
    have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
      intro n
      have hidx : Measurable (fun y : ↥(Set.univ.pi O) ↦
          fun i : Fin d ↦ dyadicCeilIndex n (y.1 i)) :=
        measurable_pi_iff.mpr fun i ↦
          (measurable_dyadicCeilIndex n).comp
            ((measurable_pi_apply i).comp measurable_subtype_coe)
      have hgrid : Measurable (fun q : ↥S × ↥(Set.univ.pi O) ↦
          (q.1, fun i : Fin d ↦ dyadicCeilIndex n (q.2.1 i))) :=
        measurable_fst.prodMk (hidx.comp measurable_snd)
      have hslice : Measurable (Function.uncurry fun P : ↥S ↦ fun k : Fin d → ℤ ↦
          S_rule P (dyadicMultiGrid O y₀ n k)) :=
        measurable_uncurry_of_countable_slices fun k ↦ hmeas (dyadicMultiGrid O y₀ n k)
      exact hslice.comp hgrid
    have htend : ∀ q : ↥S × ↥(Set.univ.pi O), Tendsto (fun n ↦ approx n q) atTop
        (𝓝 (Function.uncurry S_rule q)) := fun ⟨P, y⟩ ↦
      (hrc P y).tendsto.comp (tendsto_dyadicMultiGrid hO y₀ y)
    exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)
  · push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    intro E _
    have hsub : Function.uncurry S_rule ⁻¹' E = ∅ := by
      ext ⟨_, y⟩
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun _ ↦ hi.false ⟨y.1 i, y.2 i trivial⟩
    rw [hsub]
    exact MeasurableSet.empty

end LemmaMeasScore

/-! ### Section 3: Continuous Ranked Probability Score (`\eqref{eq:brierscore}`) -/

section CRPS

/-- The CRPS integrand $z \mapsto (F(z) - \mathbf{1}\{y \le z\})^2$ for a probability measure `P`
on `ℝ` and observation `y : ℝ` (`\eqref{eq:brierscore}`). -/
noncomputable def crpsIntegrand (P : ProbabilityMeasure ℝ) (y z : ℝ) : ℝ :=
  ((P : Measure ℝ).real (Set.Iic z) - Set.indicator (Set.Ici y) 1 z) ^ 2

/-- Definitional unfolding of `crpsIntegrand`. -/
theorem crpsIntegrand_def (P : ProbabilityMeasure ℝ) (y z : ℝ) :
    crpsIntegrand P y z =
      ((P : Measure ℝ).real (Set.Iic z) - Set.indicator (Set.Ici y) 1 z) ^ 2 :=
  rfl

/-- Evaluation formula for `crpsIntegrand`. -/
@[simp, grind =]
theorem crpsIntegrand_apply (P : ProbabilityMeasure ℝ) (y z : ℝ) :
    crpsIntegrand P y z =
      ((P : Measure ℝ).real (Set.Iic z) - Set.indicator (Set.Ici y) 1 z) ^ 2 :=
  rfl

/-- The Continuous Ranked Probability Score
$\mathrm{CRPS}(P, y) = \int_{-\infty}^{\infty} (F_P(z) - \mathbf{1}\{y \le z\})^2\,dz$
(`\eqref{eq:brierscore}`). -/
noncomputable def crpsScore (P : ProbabilityMeasure ℝ) (y : ℝ) : ℝ :=
  ∫ z : ℝ, crpsIntegrand P y z

/-- Definitional unfolding of `crpsScore`. -/
theorem crpsScore_def (P : ProbabilityMeasure ℝ) (y : ℝ) :
    crpsScore P y = ∫ z : ℝ, crpsIntegrand P y z :=
  rfl

/-- Evaluation formula for `crpsScore`. -/
@[simp, grind =]
theorem crpsScore_apply (P : ProbabilityMeasure ℝ) (y : ℝ) :
    crpsScore P y = ∫ z : ℝ, crpsIntegrand P y z :=
  rfl

/-- `crpsScore P y` is nonnegative for every `P` and `y`. -/
theorem crpsScore_nonneg (P : ProbabilityMeasure ℝ) (y : ℝ) :
    0 ≤ crpsScore P y :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma measurable_crpsIntegrand (P : ProbabilityMeasure ℝ) (y : ℝ) :
    Measurable (crpsIntegrand P y) := by
  have hcdf : Measurable (fun z : ℝ ↦ (P : Measure ℝ).real (Set.Iic z)) := by
    have heq : (fun z : ℝ ↦ (P : Measure ℝ).real (Set.Iic z)) = ⇑(cdf (P : Measure ℝ)) := by
      ext z
      exact (cdf_eq_real (P : Measure ℝ) z).symm
    rw [heq]
    exact (monotone_cdf (P : Measure ℝ)).measurable
  have hind : Measurable (Set.indicator (Set.Ici y) (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ici
  exact (hcdf.sub hind).pow_const 2

private lemma crpsIntegrand_nonneg (P : ProbabilityMeasure ℝ) (y z : ℝ) :
    0 ≤ crpsIntegrand P y z :=
  sq_nonneg _

private lemma crpsIntegrand_le_one (P : ProbabilityMeasure ℝ) (y z : ℝ) :
    crpsIntegrand P y z ≤ 1 := by
  have hF0 : 0 ≤ (P : Measure ℝ).real (Set.Iic z) := measureReal_nonneg
  have hF1 : (P : Measure ℝ).real (Set.Iic z) ≤ 1 := evalProba_le_one (Set.Iic z) P
  rw [crpsIntegrand_apply]
  by_cases hzy : y ≤ z
  · rw [Set.indicator_of_mem hzy]
    change ((P : Measure ℝ).real (Set.Iic z) - 1) ^ 2 ≤ 1
    nlinarith
  · rw [Set.indicator_of_notMem hzy]
    nlinarith

private lemma crpsIntegrand_le_tail_right {P : ProbabilityMeasure ℝ}
    (hP : P ∈ integrableProbaSet ℝ) {y z : ℝ} (hz : max 1 y ≤ z) :
    crpsIntegrand P y z ≤ (∫ x, |x| ∂(P : Measure ℝ)) ^ 2 / z ^ 2 := by
  have hz1 : 1 ≤ z := (le_max_left 1 y).trans hz
  have hzy : y ≤ z := (le_max_right 1 y).trans hz
  have hzpos : 0 < z := by linarith
  have hind : Set.indicator (Set.Ici y) (1 : ℝ → ℝ) z = 1 := Set.indicator_of_mem hzy _
  have hcompl : (P : Measure ℝ).real (Set.Iic z) - 1 = -(P : Measure ℝ).real (Set.Ioi z) := by
    have hunion : (P : Measure ℝ).real (Set.Iic z) + (P : Measure ℝ).real (Set.Ioi z) = 1 := by
      rw [← compl_Iic, ← measureReal_union disjoint_compl_right measurableSet_Iic.compl,
        Set.union_compl_self, probReal_univ]
    linarith
  have hmarkov : z * (P : Measure ℝ).real (Set.Ioi z) ≤ ∫ x, |x| ∂(P : Measure ℝ) := by
    have hsub : Set.Ioi z ⊆ {x : ℝ | z ≤ |x|} := fun x hx ↦
      le_trans (le_of_lt hx) (le_abs_self x)
    calc z * (P : Measure ℝ).real (Set.Ioi z)
        ≤ z * (P : Measure ℝ).real {x : ℝ | z ≤ |x|} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hzpos.le
      _ ≤ ∫ x, |x| ∂(P : Measure ℝ) :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hP : Integrable id (P : Measure ℝ)).norm z
  have htail0 : 0 ≤ (P : Measure ℝ).real (Set.Ioi z) := measureReal_nonneg
  have htail_le : (P : Measure ℝ).real (Set.Ioi z) ≤ (∫ x, |x| ∂(P : Measure ℝ)) / z :=
    (le_div_iff₀' hzpos).mpr hmarkov
  rw [crpsIntegrand_apply, hind, hcompl, neg_sq]
  calc ((P : Measure ℝ).real (Set.Ioi z)) ^ 2
      ≤ ((∫ x, |x| ∂(P : Measure ℝ)) / z) ^ 2 := pow_le_pow_left₀ htail0 htail_le 2
    _ = (∫ x, |x| ∂(P : Measure ℝ)) ^ 2 / z ^ 2 := div_pow _ z 2

private lemma crpsIntegrand_le_tail_left {P : ProbabilityMeasure ℝ}
    (hP : P ∈ integrableProbaSet ℝ) {y z : ℝ} (hz : z < min (-1) y) :
    crpsIntegrand P y z ≤ (∫ x, |x| ∂(P : Measure ℝ)) ^ 2 / z ^ 2 := by
  have hz1 : z < -1 := hz.trans_le (min_le_left (-1) y)
  have hzy : z < y := hz.trans_le (min_le_right (-1) y)
  have hzneg : z < 0 := by linarith
  have hind : Set.indicator (Set.Ici y) (1 : ℝ → ℝ) z = 0 :=
    Set.indicator_of_notMem (not_le.mpr hzy) _
  have hmarkov : (-z) * (P : Measure ℝ).real (Set.Iic z) ≤ ∫ x, |x| ∂(P : Measure ℝ) := by
    have hsub : Set.Iic z ⊆ {x : ℝ | -z ≤ |x|} := fun x hx ↦
      le_trans (neg_le_neg hx) (neg_le_abs x)
    calc (-z) * (P : Measure ℝ).real (Set.Iic z)
        ≤ (-z) * (P : Measure ℝ).real {x : ℝ | -z ≤ |x|} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)
      _ ≤ ∫ x, |x| ∂(P : Measure ℝ) :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hP : Integrable id (P : Measure ℝ)).norm (-z)
  have htail0 : 0 ≤ (P : Measure ℝ).real (Set.Iic z) := measureReal_nonneg
  have htail_le : (P : Measure ℝ).real (Set.Iic z) ≤ (∫ x, |x| ∂(P : Measure ℝ)) / (-z) :=
    (le_div_iff₀' (by linarith)).mpr hmarkov
  rw [crpsIntegrand_apply, hind, sub_zero]
  calc ((P : Measure ℝ).real (Set.Iic z)) ^ 2
      ≤ ((∫ x, |x| ∂(P : Measure ℝ)) / (-z)) ^ 2 := pow_le_pow_left₀ htail0 htail_le 2
    _ = (∫ x, |x| ∂(P : Measure ℝ)) ^ 2 / z ^ 2 := by rw [div_pow, neg_sq]

private lemma integrableOn_one_div_sq_Ioi {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / z ^ 2) (Set.Ioi R) volume := by
  have hint : IntegrableOn (fun z : ℝ ↦ z ^ (-2 : ℝ)) (Set.Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR
  refine hint.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
  dsimp only
  have hzpos : 0 < z := hR.trans hz
  norm_num [Real.rpow_neg hzpos.le, one_div]

private lemma integrableOn_one_div_sq_Iio {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / z ^ 2) (Set.Iio (-R)) volume := by
  have hmp : MeasurePreserving (fun z : ℝ ↦ -z) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun z : ℝ ↦ -z) ⁻¹' (Set.Ioi R) = Set.Iio (-R) := by
    ext z; simp
  have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
    (s := Set.Ioi R)).mpr (integrableOn_one_div_sq_Ioi hR)
  rw [hpre] at hcomp
  refine hcomp.congr_fun (fun z _ ↦ ?_) measurableSet_Iio
  simp

/-- For every distribution `P ∈ integrableProbaSet ℝ` (finite first moment) and every `y : ℝ`,
the CRPS integrand is Lebesgue integrable on `ℝ` (`\eqref{eq:brierscore}`). -/
theorem integrable_crpsIntegrand {P : ProbabilityMeasure ℝ}
    (hP : P ∈ integrableProbaSet ℝ) (y : ℝ) :
    Integrable (crpsIntegrand P y) volume := by
  let R : ℝ := max 1 (|y| + 1)
  have hR1 : 1 ≤ R := le_max_left 1 (|y| + 1)
  have hRpos : 0 < R := by linarith
  have hRy : |y| + 1 ≤ R := le_max_right 1 (|y| + 1)
  let C : ℝ := (∫ x, |x| ∂(P : Measure ℝ)) ^ 2
  have hmid : IntegrableOn (crpsIntegrand P y) (Set.Icc (-R) R) volume := by
    refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (measurable_crpsIntegrand P y).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (crpsIntegrand_nonneg P y z)]
    exact crpsIntegrand_le_one P y z
  have hright : IntegrableOn (crpsIntegrand P y) (Set.Ioi R) volume := by
    refine ((integrableOn_one_div_sq_Ioi hRpos).const_mul C).mono'
      (measurable_crpsIntegrand P y).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (crpsIntegrand_nonneg P y z), ← mul_div_assoc, mul_one]
    have hzy : max 1 y ≤ z := by
      refine max_le (hR1.trans hz.le) ?_
      linarith [le_abs_self y, hz.out]
    exact crpsIntegrand_le_tail_right hP hzy
  have hleft : IntegrableOn (crpsIntegrand P y) (Set.Iio (-R)) volume := by
    refine ((integrableOn_one_div_sq_Iio hRpos).const_mul C).mono'
      (measurable_crpsIntegrand P y).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Iio).mono fun z hz ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (crpsIntegrand_nonneg P y z), ← mul_div_assoc, mul_one]
    have hzy : z < min (-1) y := by
      refine lt_min (by linarith [hz.out]) ?_
      linarith [neg_abs_le y, hz.out]
    exact crpsIntegrand_le_tail_left hP hzy
  have huniv : (Set.Iio (-R) ∪ Set.Icc (-R) R) ∪ Set.Ioi R = Set.univ := by
    ext z
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases h1 : z < -R
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : z ≤ R
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← integrableOn_univ, ← huniv]
  exact (hleft.union hmid).union hright

private lemma abs_crpsIntegrand_sub_le (P : ProbabilityMeasure ℝ) (y₁ y₂ z : ℝ) :
    |crpsIntegrand P y₁ z - crpsIntegrand P y₂ z| ≤
      |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z - Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z| := by
  set a : ℝ := (P : Measure ℝ).real (Set.Iic z)
  set b₁ : ℝ := Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z
  set b₂ : ℝ := Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := evalProba_le_one (Set.Iic z) P
  have hfac : (a - b₁) ^ 2 - (a - b₂) ^ 2 = (2 * a - b₁ - b₂) * (b₂ - b₁) := by ring
  rw [crpsIntegrand_apply, crpsIntegrand_apply, hfac, abs_mul, abs_sub_comm b₂ b₁]
  by_cases h1 : y₁ ≤ z <;> by_cases h2 : y₂ ≤ z
  · have hb1 : b₁ = 1 := Set.indicator_of_mem h1 _
    have hb2 : b₂ = 1 := Set.indicator_of_mem h2 _
    rw [hb1, hb2]
    norm_num
  · have hb1 : b₁ = 1 := Set.indicator_of_mem h1 _
    have hb2 : b₂ = 0 := Set.indicator_of_notMem h2 _
    rw [hb1, hb2]
    norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hb1 : b₁ = 0 := Set.indicator_of_notMem h1 _
    have hb2 : b₂ = 1 := Set.indicator_of_mem h2 _
    rw [hb1, hb2]
    norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hb1 : b₁ = 0 := Set.indicator_of_notMem h1 _
    have hb2 : b₂ = 0 := Set.indicator_of_notMem h2 _
    rw [hb1, hb2]
    norm_num

private lemma integral_abs_indicator_Ici_sub (y₁ y₂ : ℝ) :
    ∫ z : ℝ, |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z -
      Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z| = |y₁ - y₂| := by
  rcases le_total y₁ y₂ with hle | hle
  · have heq : (fun z : ℝ ↦ |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z -
        Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z|) =
        Set.indicator (Set.Ico y₁ y₂) (1 : ℝ → ℝ) := by
      ext z
      by_cases hz1 : y₁ ≤ z <;> by_cases hz2 : y₂ ≤ z
      · have hnot : z ∉ Set.Ico y₁ y₂ := fun h ↦ not_le.mpr h.2 hz2
        simp [hz1, hz2, hnot]
      · have hmem : z ∈ Set.Ico y₁ y₂ := ⟨hz1, not_le.mp hz2⟩
        simp [hz1, hz2, hmem]
      · exfalso; exact hz1 (hle.trans hz2)
      · have hnot : z ∉ Set.Ico y₁ y₂ := fun h ↦ hz1 h.1
        simp [hz1, hz2, hnot]
    rw [heq, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
      max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · have heq : (fun z : ℝ ↦ |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z -
        Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z|) =
        Set.indicator (Set.Ico y₂ y₁) (1 : ℝ → ℝ) := by
      ext z
      by_cases hz1 : y₁ ≤ z <;> by_cases hz2 : y₂ ≤ z
      · have hnot : z ∉ Set.Ico y₂ y₁ := fun h ↦ not_le.mpr h.2 hz1
        simp [hz1, hz2, hnot]
      · exfalso; exact hz2 (hle.trans hz1)
      · have hmem : z ∈ Set.Ico y₂ y₁ := ⟨hz2, not_le.mp hz1⟩
        simp [hz1, hz2, hmem]
      · have hnot : z ∉ Set.Ico y₂ y₁ := fun h ↦ hz2 h.1
        simp [hz1, hz2, hnot]
    rw [heq, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
      max_eq_left (by linarith), abs_of_nonneg (by linarith)]

/-- **Continuity of CRPS in the observation `y` (line 779).** For every `P ∈ integrableProbaSet ℝ`,
`y ↦ crpsScore P y` is 1-Lipschitz (`|crpsScore P y₁ - crpsScore P y₂| ≤ |y₁ - y₂|`) and hence
continuous on `ℝ`. -/
theorem lipschitzWith_crpsScore {P : ProbabilityMeasure ℝ}
    (hP : P ∈ integrableProbaSet ℝ) :
    LipschitzWith 1 (crpsScore P) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y₁ y₂
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, crpsScore_apply, crpsScore_apply,
    ← integral_sub (integrable_crpsIntegrand hP y₁) (integrable_crpsIntegrand hP y₂)]
  have hint_ind : Integrable (fun z : ℝ ↦
      |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z -
        Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z|) volume := by
    rcases le_total y₁ y₂ with hle | hle
    · have heq : (fun z : ℝ ↦ |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z -
          Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z|) =
          Set.indicator (Set.Ico y₁ y₂) (1 : ℝ → ℝ) := by
        ext z
        by_cases hz1 : y₁ ≤ z <;> by_cases hz2 : y₂ ≤ z
        · have hnot : z ∉ Set.Ico y₁ y₂ := fun h ↦ not_le.mpr h.2 hz2
          simp [hz1, hz2, hnot]
        · have hmem : z ∈ Set.Ico y₁ y₂ := ⟨hz1, not_le.mp hz2⟩
          simp [hz1, hz2, hmem]
        · exfalso; exact hz1 (hle.trans hz2)
        · have hnot : z ∉ Set.Ico y₁ y₂ := fun h ↦ hz1 h.1
          simp [hz1, hz2, hnot]
      rw [heq]
      exact (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Ico
    · have heq : (fun z : ℝ ↦ |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z -
          Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z|) =
          Set.indicator (Set.Ico y₂ y₁) (1 : ℝ → ℝ) := by
        ext z
        by_cases hz1 : y₁ ≤ z <;> by_cases hz2 : y₂ ≤ z
        · have hnot : z ∉ Set.Ico y₂ y₁ := fun h ↦ not_le.mpr h.2 hz1
          simp [hz1, hz2, hnot]
        · exfalso; exact hz2 (hle.trans hz1)
        · have hmem : z ∈ Set.Ico y₂ y₁ := ⟨hz2, not_le.mp hz1⟩
          simp [hz1, hz2, hmem]
        · have hnot : z ∉ Set.Ico y₂ y₁ := fun h ↦ hz2 h.1
          simp [hz1, hz2, hnot]
      rw [heq]
      exact (integrableOn_const (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Ico
  calc |∫ z : ℝ, (crpsIntegrand P y₁ z - crpsIntegrand P y₂ z)|
      ≤ ∫ z : ℝ, |crpsIntegrand P y₁ z - crpsIntegrand P y₂ z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ, |Set.indicator (Set.Ici y₁) (1 : ℝ → ℝ) z -
          Set.indicator (Set.Ici y₂) (1 : ℝ → ℝ) z| :=
        integral_mono ((integrable_crpsIntegrand hP y₁).sub (integrable_crpsIntegrand hP y₂)).abs
          hint_ind (abs_crpsIntegrand_sub_le P y₁ y₂)
    _ = |y₁ - y₂| := integral_abs_indicator_Ici_sub y₁ y₂

/-- Continuity of `crpsScore P` on `ℝ` for every `P ∈ integrableProbaSet ℝ` (line 779). -/
theorem continuous_crpsScore {P : ProbabilityMeasure ℝ}
    (hP : P ∈ integrableProbaSet ℝ) :
    Continuous (crpsScore P) :=
  (lipschitzWith_crpsScore hP).continuous

private lemma continuousWithinAt_crpsIntegrand (P : ProbabilityMeasure ℝ) (y z : ℝ) :
    ContinuousWithinAt (crpsIntegrand P y) (Set.Ici z) z := by
  have hcdf : ContinuousWithinAt (fun t : ℝ ↦ (P : Measure ℝ).real (Set.Iic t)) (Set.Ici z) z := by
    convert (cdf (P : Measure ℝ)).right_continuous z using 1
    ext t
    exact (cdf_eq_real (P : Measure ℝ) t).symm
  have hind : ContinuousWithinAt (Set.indicator (Set.Ici y) (1 : ℝ → ℝ)) (Set.Ici z) z := by
    by_cases hzy : y ≤ z
    · have heq : Set.EqOn (Set.indicator (Set.Ici y) (1 : ℝ → ℝ)) (fun _ ↦ (1 : ℝ)) (Set.Ici z) :=
        fun t ht ↦ Set.indicator_of_mem (hzy.trans ht) _
      exact continuousWithinAt_const.congr heq (heq (by change z ≤ z; exact le_rfl))
    · have hlt : z < y := not_le.mp hzy
      have hev : ∀ᶠ t in 𝓝[Set.Ici z] z,
          Set.indicator (Set.Ici y) (1 : ℝ → ℝ) t = 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht
        exact Set.indicator_of_notMem (not_le.mpr ht) _
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (Set.indicator_of_notMem hzy _)
  exact (hcdf.sub hind).pow 2

private noncomputable def riemannGridRight (M : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  let N : ℕ := m + 1;
  let h : ℝ := 2 * M / (N : ℝ);
  let j : ℕ := min m ⌊(z + M) / h⌋₊;
  -M + ((j + 1 : ℕ) : ℝ) * h

private lemma riemannGridRight_bounds {M : ℝ} (hM : 0 < M) (m : ℕ) {z : ℝ}
    (hz : z ∈ Set.Ioc (-M) M) :
    z ≤ riemannGridRight M m z ∧
      riemannGridRight M m z ≤ z + 2 * M / ((m + 1 : ℕ) : ℝ) := by
  let N : ℕ := m + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let h : ℝ := 2 * M / (N : ℝ)
  have hhpos : 0 < h := by positivity
  let u : ℝ := (z + M) / h
  have hu_pos : 0 < u := div_pos (by linarith [hz.1]) hhpos
  have hu_le : u ≤ (N : ℝ) := by
    rw [div_le_iff₀ hhpos]
    have hNh : (N : ℝ) * h = 2 * M := mul_div_cancel₀ (2 * M) hNpos.ne'
    linarith [hz.2]
  have hfl_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hfl_lt : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  by_cases hcase : ⌊u⌋₊ ≤ m
  · have hmin : min m ⌊u⌋₊ = ⌊u⌋₊ := min_eq_right hcase
    dsimp only [riemannGridRight]
    rw [hmin]
    have hmul1 : u * h = z + M := div_mul_cancel₀ _ hhpos.ne'
    change z ≤ -M + ((⌊u⌋₊ + 1 : ℕ) : ℝ) * h ∧ -M + ((⌊u⌋₊ + 1 : ℕ) : ℝ) * h ≤ z + h
    push_cast
    refine ⟨?_, ?_⟩
    · have : u * h ≤ ((⌊u⌋₊ : ℝ) + 1) * h :=
        mul_le_mul_of_nonneg_right hfl_lt.le hhpos.le
      linarith
    · have : ((⌊u⌋₊ : ℝ) + 1) * h ≤ (u + 1) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hhpos.le
      linarith
  · have hm_lt : m < ⌊u⌋₊ := not_le.mp hcase
    have hm1_le : (m + 1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hm_lt
    have hmin : min m ⌊u⌋₊ = m := min_eq_left hm_lt.le
    dsimp only [riemannGridRight]
    rw [hmin]
    have hNh : ((m : ℝ) + 1) * h = 2 * M := by
      have hNcast : ((m : ℝ) + 1) = (N : ℝ) := by simp [N]
      rw [hNcast]
      exact mul_div_cancel₀ (2 * M) hNpos.ne'
    have hmul1 : u * h = z + M := div_mul_cancel₀ _ hhpos.ne'
    have hzu : z + M ≤ ((m : ℝ) + 1) * h := by
      calc z + M = u * h := hmul1.symm
        _ ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hu_le hhpos.le
        _ = 2 * M := mul_div_cancel₀ (2 * M) hNpos.ne'
        _ = ((m : ℝ) + 1) * h := hNh.symm
    have hfl_ge : ((m : ℝ) + 1) * h ≤ u * h :=
      mul_le_mul_of_nonneg_right (hm1_le.trans hfl_le) hhpos.le
    change z ≤ -M + ((m + 1 : ℕ) : ℝ) * h ∧ -M + ((m + 1 : ℕ) : ℝ) * h ≤ z + h
    push_cast
    have heq_zm : ((m : ℝ) + 1) * h = z + M := le_antisymm (hfl_ge.trans_eq hmul1) hzu
    rw [heq_zm]
    exact ⟨by linarith, by linarith [hhpos.le]⟩

private lemma measurable_riemannGridRight (M : ℝ) (m : ℕ) :
    Measurable (riemannGridRight M m) := by
  unfold riemannGridRight
  have hlin : Measurable (fun z : ℝ ↦ (z + M) / (2 * M / ((m + 1 : ℕ) : ℝ))) := by fun_prop
  have hfl : Measurable (fun z : ℝ ↦ ⌊(z + M) / (2 * M / ((m + 1 : ℕ) : ℝ))⌋₊) :=
    (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h).comp hlin
  have hmin : Measurable (fun z : ℝ ↦ min m ⌊(z + M) / (2 * M / ((m + 1 : ℕ) : ℝ))⌋₊) :=
    (Monotone.measurable fun _ _ h ↦ min_le_min_left m h).comp hfl
  have hcast : Measurable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)) :=
    Monotone.measurable fun _ _ h ↦ Nat.cast_le.mpr (Nat.add_le_add_right h 1)
  exact measurable_const.add ((hcast.comp hmin).mul measurable_const)

private lemma integrable_finset_sum_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ℝ) (f : ℝ → α → ℝ) (hf : ∀ c ∈ s, Integrable (f c) μ) :
    Integrable (fun z ↦ ∑ c ∈ s, f c z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun z ↦ ∑ c ∈ insert a t, f c z) =
        fun z ↦ f a z + ∑ c ∈ t, f c z := by
      ext z
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_aux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ℝ) (f : ℝ → α → ℝ) (hf : ∀ c ∈ s, Integrable (f c) μ) :
    (∫ z, ∑ c ∈ s, f c z ∂μ) = ∑ c ∈ s, ∫ z, f c z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfun : (fun z ↦ ∑ c ∈ insert a t, f c z) =
        fun z ↦ f a z + ∑ c ∈ t, f c z := by
      ext z
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux μ t f fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)),
      Finset.sum_insert ha, ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

private lemma measurable_crpsTrunc {S : Set (ProbabilityMeasure ℝ)} (y : ℝ) (n : ℕ) :
    Measurable (fun P : ↥S ↦
      ∫ z in Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), crpsIntegrand P.1 y z) := by
  let M : ℝ := (n : ℝ) + 1
  have hM : 0 < M := by positivity
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (-M) M)) := ⟨by simp⟩
  let approx : ℕ → ↥S → ℝ := fun m P ↦
    ∫ z in Set.Ioc (-M) M, crpsIntegrand P.1 y (riemannGridRight M m z)
  have happrox_meas : ∀ m : ℕ, Measurable (approx m) := by
    intro m
    let grid : Finset ℝ := (Finset.range (m + 1)).image fun j ↦
      -M + ((j + 1 : ℕ) : ℝ) * (2 * M / ((m + 1 : ℕ) : ℝ))
    have hrange : ∀ z : ℝ, riemannGridRight M m z ∈ grid := fun z ↦ by
      simp only [grid, Finset.mem_image, Finset.mem_range, riemannGridRight]
      exact ⟨min m ⌊(z + M) / (2 * M / ((m + 1 : ℕ) : ℝ))⌋₊,
        Nat.lt_succ_of_le (min_le_left _ _), rfl⟩
    have hdecomp : approx m = fun P : ↥S ↦
        ∑ c ∈ grid, crpsIntegrand P.1 y c *
          (volume.restrict (Set.Ioc (-M) M)).real (riemannGridRight M m ⁻¹' {c}) := by
      ext P
      have hsum_fn : (fun z : ℝ ↦ crpsIntegrand P.1 y (riemannGridRight M m z)) =
          fun z : ℝ ↦ ∑ c ∈ grid, Set.indicator (riemannGridRight M m ⁻¹' {c})
            (fun _ ↦ crpsIntegrand P.1 y c) z := by
        ext z
        rw [Finset.sum_eq_single (riemannGridRight M m z)]
        · simp
        · intro c _ hc
          simp [Ne.symm hc]
        · intro hnot
          exact absurd (hrange z) hnot
      dsimp only [approx]
      rw [hsum_fn, integral_finset_sum_aux]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hmc : MeasurableSet (riemannGridRight M m ⁻¹' {c}) :=
          (measurable_riemannGridRight M m) (measurableSet_singleton c)
        rw [integral_indicator_const (crpsIntegrand P.1 y c) hmc, smul_eq_mul, mul_comm]
      · intro c _
        have hmc : MeasurableSet (riemannGridRight M m ⁻¹' {c}) :=
          (measurable_riemannGridRight M m) (measurableSet_singleton c)
        exact (integrableOn_const (C := crpsIntegrand P.1 y c)
          (measure_ne_top _ _)).integrable_indicator hmc
    rw [hdecomp]
    refine Finset.measurable_sum grid fun c _ ↦ ?_
    refine Measurable.mul ?_ measurable_const
    have heval : (fun P : ↥S ↦ crpsIntegrand P.1 y c) =
        fun P : ↥S ↦ (evalProba (Set.Iic c) P.1 - Set.indicator (Set.Ici y) 1 c) ^ 2 := by
      ext P
      simp [crpsIntegrand_apply, evalProba_apply]
    rw [heval]
    exact ((measurable_evalProba_subtype measurableSet_Iic).sub measurable_const).pow_const 2
  have htend : ∀ P : ↥S, Tendsto (fun m ↦ approx m P) atTop
      (𝓝 (∫ z in Set.Ioc (-M) M, crpsIntegrand P.1 y z)) := by
    intro P
    have hpow : Tendsto (fun m : ℕ ↦ 2 * M / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      (fun m ↦ ((measurable_crpsIntegrand P.1 y).comp
        (measurable_riemannGridRight M m)).aestronglyMeasurable)
      (integrableOn_const (C := (1 : ℝ))
        (Real.volume_Ioc (a := -M) (b := M) ▸ ENNReal.ofReal_ne_top))
      (fun m ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (crpsIntegrand_nonneg P.1 y _)]
        exact crpsIntegrand_le_one P.1 y _)
      ((ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦ ?_)
    have hgrid_tend : Tendsto (fun m ↦ riemannGridRight M m z) atTop (𝓝[Set.Ici z] z) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ (riemannGridRight_bounds hM m hz).1⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hpow)
        (Eventually.of_forall fun m ↦ (riemannGridRight_bounds hM m hz).1)
        (Eventually.of_forall fun m ↦ (riemannGridRight_bounds hM m hz).2)
    exact (continuousWithinAt_crpsIntegrand P.1 y z).tendsto.comp hgrid_tend
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htend)

/-- **Trace-Giry measurability of CRPS in the distribution `P` for fixed `y` (line 780).**
For any subfamily `S ⊆ integrableProbaSet ℝ` and any `y : ℝ`, `P ↦ crpsScore P.1 y` is measurable
for the trace Giry $\sigma$-algebra on `↥S`. -/
@[fun_prop]
theorem measurable_crpsScore_left {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ integrableProbaSet ℝ) (y : ℝ) :
    Measurable (fun P : ↥S ↦ crpsScore P.1 y) := by
  let approx : ℕ → ↥S → ℝ := fun n P ↦
    ∫ z in Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), crpsIntegrand P.1 y z
  have htend : ∀ P : ↥S, Tendsto (fun n ↦ approx n P) atTop (𝓝 (crpsScore P.1 y)) := by
    intro P
    have heq : ∀ n : ℕ, approx n P =
        ∫ z : ℝ, Set.indicator (Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
          (crpsIntegrand P.1 y) z := fun n ↦ by
      rw [integral_indicator measurableSet_Ioc]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (crpsIntegrand P.1 y)
      (fun n ↦ ((measurable_crpsIntegrand P.1 y).indicator measurableSet_Ioc).aestronglyMeasurable)
      (integrable_crpsIntegrand (hS P.2) y)
      (fun n ↦ ae_of_all _ fun z ↦ ?_)
      (ae_of_all _ fun z ↦ ?_)
    · by_cases hz : z ∈ Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs,
          abs_of_nonneg (crpsIntegrand_nonneg P.1 y z)]
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact crpsIntegrand_nonneg P.1 y z
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |z|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : |z| < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hzmem : z ∈ Set.Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
        ⟨by linarith [neg_abs_le z], by linarith [le_abs_self z]⟩
      exact (Set.indicator_of_mem hzmem (crpsIntegrand P.1 y)).symm
  exact measurable_of_tendsto_metrizable (measurable_crpsTrunc y) (tendsto_pi_nhds.mpr htend)

/-- **Joint extended-real measurability of CRPS (`\eqref{eq:brierscore}`).** For any subfamily
`S ⊆ integrableProbaSet ℝ`, `q ↦ (crpsScore q.1.1 q.2 : EReal)` is jointly measurable on `↥S × ℝ`
via Lemma `\label{lem:measscore}`. -/
theorem measurable_ereal_crpsScore {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun q : ↥S × ℝ ↦ (crpsScore q.1.1 q.2 : EReal)) :=
  measurable_of_rightContinuous_real
    (fun y ↦ continuous_coe_real_ereal.measurable.comp (measurable_crpsScore_left hS y))
    (fun P _ ↦ continuous_coe_real_ereal.continuousWithinAt.comp
      (continuous_crpsScore (hS P.2)).continuousWithinAt (Set.mapsTo_univ _ _))

/-- **Joint real measurability of CRPS (`\eqref{eq:brierscore}`).** For any subfamily
`S ⊆ integrableProbaSet ℝ`, `q ↦ crpsScore q.1.1 q.2` is jointly measurable on `↥S × ℝ`. -/
theorem measurable_crpsScore {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ integrableProbaSet ℝ) :
    Measurable (fun q : ↥S × ℝ ↦ crpsScore q.1.1 q.2) := by
  have heq : (fun q : ↥S × ℝ ↦ crpsScore q.1.1 q.2) =
      fun q : ↥S × ℝ ↦ ((crpsScore q.1.1 q.2 : EReal)).toReal := by
    ext q
    simp
  rw [heq]
  exact measurable_ereal_toReal.comp (measurable_ereal_crpsScore hS)

/-- Ideal forecast evaluation measurability for CRPS (`\eqref{eq:expvalue}` +
`\eqref{eq:brierscore}`). -/
theorem idealForecast_crpsScore_measurable_of_regularCondProb
    {Ω : Type*} {mF mΩ : MeasurableSpace Ω} (hmF : mF ≤ mΩ)
    {P : @Measure Ω mΩ} {Y : Ω → ℝ} (hY : @Measurable Ω ℝ mΩ Real.measurableSpace Y)
    {κ : @Kernel Ω ℝ mF _} (hκ : IsRegularCondProb mΩ mF P Y κ)
    {S : Set (ProbabilityMeasure ℝ)} (hS : S ⊆ integrableProbaSet ℝ)
    (hmem : ∀ ω, @Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω ∈ S) :
    @Measurable Ω ℝ mΩ Real.measurableSpace
      (fun ω ↦ crpsScore (@Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω) (Y ω)) := by
  let _ : MeasurableSpace Ω := mΩ
  let S_crps : ↥S → ℝ → EReal := fun Q y ↦ (crpsScore Q.1 y : EReal)
  have hS_crps : Measurable (Function.uncurry S_crps) := measurable_ereal_crpsScore hS
  have her := measurable_forecast_scoringRule_of_regularCondProb hmF hY hκ hS_crps hmem
  convert measurable_ereal_toReal.comp her using 1
  ext ω
  simp only [Function.comp_apply, S_crps, EReal.toReal_coe]

end CRPS

/-! ### Section 4: Logarithmic score (`\label{ex:log score}`) -/

section LogarithmicScore

/-- The logarithmic score $\mathrm{LOGS}(p, y) = -\log p(y)$ for $p(y) > 0$ and $+\infty$ for
$p(y) \le 0$ (`\label{ex:log score}`). -/
noncomputable def logScore (p : ℝ → ℝ) (y : ℝ) : EReal :=
  if 0 < p y then ((-Real.log (p y) : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `logScore`. -/
theorem logScore_def (p : ℝ → ℝ) (y : ℝ) :
    logScore p y = if 0 < p y then ((-Real.log (p y) : ℝ) : EReal) else ⊤ :=
  rfl

/-- Evaluation formula for `logScore`. -/
@[simp, grind =]
theorem logScore_apply (p : ℝ → ℝ) (y : ℝ) :
    logScore p y = if 0 < p y then ((-Real.log (p y) : ℝ) : EReal) else ⊤ :=
  rfl

/-- At points where `0 < p y`, `logScore p y` equals `((-Real.log (p y) : ℝ) : EReal)`. -/
theorem logScore_of_pos {p : ℝ → ℝ} {y : ℝ} (hpy : 0 < p y) :
    logScore p y = ((-Real.log (p y) : ℝ) : EReal) :=
  ite_eq_left hpy

/-- At points where `p y ≤ 0`, `logScore p y` equals `⊤`. -/
theorem logScore_of_nonpos {p : ℝ → ℝ} {y : ℝ} (hpy : p y ≤ 0) :
    logScore p y = ⊤ :=
  ite_eq_right (not_lt.mpr hpy)

/-- A right-continuous Lebesgue probability density on `ℝ` (`\label{ex:log score}`). -/
def IsRightContinuousDensity (p : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, ContinuousWithinAt p (Set.Ici x) x) ∧
    Integrable p volume ∧ ∫ x, p x = 1

/-- Definitional unfolding of `IsRightContinuousDensity`. -/
theorem isRightContinuousDensity_def (p : ℝ → ℝ) :
    IsRightContinuousDensity p =
      ((∀ x, 0 ≤ p x) ∧ (∀ x, ContinuousWithinAt p (Set.Ici x) x) ∧
        Integrable p volume ∧ ∫ x, p x = 1) :=
  rfl

/-- Characterization of `IsRightContinuousDensity`. -/
@[simp, grind =]
theorem isRightContinuousDensity_iff (p : ℝ → ℝ) :
    IsRightContinuousDensity p ↔
      (∀ x, 0 ≤ p x) ∧ (∀ x, ContinuousWithinAt p (Set.Ici x) x) ∧
        Integrable p volume ∧ ∫ x, p x = 1 :=
  Iff.rfl

/-- The probability measure `volume.withDensity (fun x ↦ ENNReal.ofReal (p x))` induced by a
right-continuous Lebesgue density `p` (`\label{ex:log score}`). -/
noncomputable def densityProbaMeasure (p : ℝ → ℝ) (hp : IsRightContinuousDensity p) :
    ProbabilityMeasure ℝ :=
  ⟨volume.withDensity (fun x ↦ ENNReal.ofReal (p x)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp.2.2.1 (Eventually.of_forall hp.1),
      hp.2.2.2, ENNReal.ofReal_one]⟩⟩

/-- Definitional unfolding of `densityProbaMeasure`. -/
theorem densityProbaMeasure_def (p : ℝ → ℝ) (hp : IsRightContinuousDensity p) :
    (densityProbaMeasure p hp : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
  rfl

/-- Evaluation of `densityProbaMeasure p hp` on any measurable set `B : Set ℝ`. -/
theorem densityProbaMeasure_real_apply (p : ℝ → ℝ) (hp : IsRightContinuousDensity p)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (densityProbaMeasure p hp : Measure ℝ).real B = ∫ x in B, p x := by
  rw [densityProbaMeasure_def, measureReal_def, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hp.2.2.1.integrableOn (Eventually.of_forall hp.1),
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun x _ ↦ hp.1 x)]

/-- **Right-continuity of the logarithmic score in `y` (`\label{ex:log score}`, line 796).**
For every right-continuous density `p` and `y : ℝ`, `logScore p` is right-continuous at `y`. -/
theorem continuousWithinAt_logScore {p : ℝ → ℝ} (hp : IsRightContinuousDensity p) (y : ℝ) :
    ContinuousWithinAt (logScore p) (Set.Ici y) y := by
  rcases eq_or_lt_of_le (hp.1 y) with hpy0 | hpy_pos
  · rw [ContinuousWithinAt, logScore_of_nonpos hpy0.ge, EReal.tendsto_nhds_top_iff_real]
    intro M
    have hdelta : 0 < Real.exp (-M) := Real.exp_pos (-M)
    have hev : ∀ᶠ t in 𝓝[Set.Ici y] y, p t < Real.exp (-M) := by
      have ht := (hp.2.1 y).tendsto
      rw [← hpy0] at ht
      exact ht.eventually (gt_mem_nhds hdelta)
    filter_upwards [hev] with t ht
    rcases eq_or_lt_of_le (hp.1 t) with hpt0 | hpt_pos
    · rw [logScore_of_nonpos hpt0.ge]
      exact EReal.coe_lt_top M
    · rw [logScore_of_pos hpt_pos, EReal.coe_lt_coe_iff]
      have hlog : Real.log (p t) < -M := by
        rw [Real.log_lt_iff_lt_exp hpt_pos]
        exact ht
      linarith
  · have hev : ∀ᶠ t in 𝓝[Set.Ici y] y, 0 < p t :=
      (hp.2.1 y).eventually (lt_mem_nhds hpy_pos)
    have hlog_rc : ContinuousWithinAt (fun t : ℝ ↦ -Real.log (p t)) (Set.Ici y) y :=
      (Real.continuousAt_log hpy_pos.ne').neg.comp_continuousWithinAt (hp.2.1 y)
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ ((-Real.log (p t) : ℝ) : EReal))
        (Set.Ici y) y :=
      continuous_coe_real_ereal.continuousWithinAt.comp hlog_rc (Set.mapsTo_univ _ _)
    refine hcont.congr_of_eventuallyEq ?_ (logScore_of_pos hpy_pos)
    filter_upwards [hev] with t ht
    exact logScore_of_pos ht

/-- **Difference-quotient density recovery (`\label{ex:log score}`, line 800).** For a
right-continuous Lebesgue density `p` with associated probability measure
`P = densityProbaMeasure p hp`, `(n + 1) * (F_P(y + 1 / (n + 1)) - F_P(y)) → p y` as `n → ∞`. -/
theorem tendsto_diffQuotient_cdf_density {p : ℝ → ℝ} (hp : IsRightContinuousDensity p) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
      ((densityProbaMeasure p hp : Measure ℝ).real (Set.Iic (y + 1 / ((n : ℝ) + 1))) -
        (densityProbaMeasure p hp : Measure ℝ).real (Set.Iic y)))
      atTop (𝓝 (p y)) := by
  have hdiff : ∀ n : ℕ,
      (densityProbaMeasure p hp : Measure ℝ).real (Set.Iic (y + 1 / ((n : ℝ) + 1))) -
        (densityProbaMeasure p hp : Measure ℝ).real (Set.Iic y) =
      ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t := by
    intro n
    have hle : y ≤ y + 1 / ((n : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
    have hunion : Set.Iic (y + 1 / ((n : ℝ) + 1)) =
        Set.Iic y ∪ Set.Ioc y (y + 1 / ((n : ℝ) + 1)) :=
      (Set.Iic_union_Ioc_eq_Iic hle).symm
    have hdisj : Disjoint (Set.Iic y) (Set.Ioc y (y + 1 / ((n : ℝ) + 1))) :=
      Set.Iic_disjoint_Ioc le_rfl
    rw [hunion, measureReal_union hdisj measurableSet_Ioc, add_sub_cancel_left,
      densityProbaMeasure_real_apply p hp measurableSet_Ioc]
  simp_rw [hdiff]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hp.2.1 y) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hh_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hn_pos
  have hh_lt_δ : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ hn_pos]
    have hN' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 : 1 < δ * ((N : ℝ) + 1) := by
      have := (div_lt_iff₀ hδ).mp hN
      linarith
    nlinarith
  have hvol : volume.real (Set.Ioc y (y + 1 / ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by
    rw [Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left hh_pos.le]
  have hlower : (p y - ε / 2) * (1 / ((n : ℝ) + 1)) ≤
      ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t := by
    calc (p y - ε / 2) * (1 / ((n : ℝ) + 1))
        = ∫ _ in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), (p y - ε / 2) := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t := by
          refine setIntegral_mono_on (integrableOn_const (C := p y - ε / 2) (by simp))
            hp.2.2.1.integrableOn measurableSet_Ioc fun t ht ↦ ?_
          have hdist : dist t y < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [ht.2]
          have hpt := hcont (le_of_lt ht.1) hdist
          rw [Real.dist_eq, abs_lt] at hpt
          linarith
  have hupper : ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t ≤
      (p y + ε / 2) * (1 / ((n : ℝ) + 1)) := by
    calc ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t
        ≤ ∫ _ in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), (p y + ε / 2) := by
          refine setIntegral_mono_on hp.2.2.1.integrableOn
            (integrableOn_const (C := p y + ε / 2) (by simp))
            measurableSet_Ioc fun t ht ↦ ?_
          have hdist : dist t y < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            linarith [ht.2]
          have hpt := hcont (le_of_lt ht.1) hdist
          rw [Real.dist_eq, abs_lt] at hpt
          linarith
      _ = (p y + ε / 2) * (1 / ((n : ℝ) + 1)) := by
          rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
  have hmul_cancel : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 :=
    mul_one_div_cancel hn_pos.ne'
  have hlo' : p y - ε / 2 ≤ ((n : ℝ) + 1) * ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t := by
    calc p y - ε / 2 = ((n : ℝ) + 1) * ((p y - ε / 2) * (1 / ((n : ℝ) + 1))) := by
          rw [← mul_assoc, mul_comm ((n : ℝ) + 1), mul_assoc, hmul_cancel, mul_one]
      _ ≤ ((n : ℝ) + 1) * ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t :=
          mul_le_mul_of_nonneg_left hlower hn_pos.le
  have hhi' : ((n : ℝ) + 1) * ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t ≤ p y + ε / 2 := by
    calc ((n : ℝ) + 1) * ∫ t in Set.Ioc y (y + 1 / ((n : ℝ) + 1)), p t
        ≤ ((n : ℝ) + 1) * ((p y + ε / 2) * (1 / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hupper hn_pos.le
      _ = p y + ε / 2 := by
          rw [← mul_assoc, mul_comm ((n : ℝ) + 1), mul_assoc, hmul_cancel, mul_one]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Joint measurability of the logarithmic score (`\label{ex:log score}`, lines 784–804).**
For any family `S : Set (ProbabilityMeasure ℝ)` equipped with a density map `dens : ↥S → ℝ → ℝ`
such that each `dens P` is a right-continuous Lebesgue density representing `P.1`, the
logarithmic score `(P, y) ↦ logScore (dens P) y` is jointly measurable on `↥S × ℝ`. -/
theorem measurable_logScore {S : Set (ProbabilityMeasure ℝ)}
    (dens : ↥S → ℝ → ℝ)
    (hdens : ∀ P : ↥S, ∃ hp : IsRightContinuousDensity (dens P),
      densityProbaMeasure (dens P) hp = P.1) :
    Measurable (fun q : ↥S × ℝ ↦ logScore (dens q.1) q.2) := by
  have hleft : ∀ y : ℝ, Measurable (fun P : ↥S ↦ logScore (dens P) y) := by
    intro y
    let dq : ℕ → ↥S → ℝ := fun n P ↦ ((n : ℝ) + 1) *
      (evalProba (Set.Iic (y + 1 / ((n : ℝ) + 1))) P.1 - evalProba (Set.Iic y) P.1)
    have hdq_meas : ∀ n : ℕ, Measurable (dq n) := fun n ↦
      measurable_const.mul ((measurable_evalProba_subtype measurableSet_Iic).sub
        (measurable_evalProba_subtype measurableSet_Iic))
    have hdq_tend : ∀ P : ↥S, Tendsto (fun n ↦ dq n P) atTop (𝓝 (dens P y)) := by
      intro P
      obtain ⟨hp, hPeq⟩ := hdens P
      have heq : ∀ n : ℕ, dq n P = ((n : ℝ) + 1) *
          ((densityProbaMeasure (dens P) hp : Measure ℝ).real (Set.Iic (y + 1 / ((n : ℝ) + 1))) -
            (densityProbaMeasure (dens P) hp : Measure ℝ).real (Set.Iic y)) := fun n ↦ by
        simp [dq, evalProba_apply, hPeq]
      simp_rw [heq]
      exact tendsto_diffQuotient_cdf_density hp y
    have hdens_meas : Measurable (fun P : ↥S ↦ dens P y) :=
      measurable_of_tendsto_metrizable hdq_meas (tendsto_pi_nhds.mpr hdq_tend)
    let phi : ℝ → EReal := fun r ↦ if 0 < r then ((-Real.log r : ℝ) : EReal) else ⊤
    have hphi : Measurable phi :=
      Measurable.ite measurableSet_Ioi
        (continuous_coe_real_ereal.measurable.comp Real.measurable_log.neg) measurable_const
    exact hphi.comp hdens_meas
  exact measurable_of_rightContinuous_real hleft fun P y ↦ by
    obtain ⟨hp, _⟩ := hdens P
    exact continuousWithinAt_logScore hp y

/-- Standard exponential density $p(x) = \mathbf{1}_{[0, \infty)}(x) e^{-x}$, providing a
right-continuous Lebesgue probability density with a jump discontinuity at $0$. -/
noncomputable def expDensity (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x) else 0

/-- `expDensity` is a right-continuous Lebesgue probability density on `ℝ`. -/
theorem isRightContinuousDensity_expDensity : IsRightContinuousDensity expDensity := by
  have hind : expDensity = Set.indicator (Set.Ici 0) (fun x : ℝ ↦ Real.exp (-x)) := by
    ext x
    simp only [expDensity, Set.indicator_apply, Set.mem_Ici]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · unfold expDensity
    split_ifs <;> positivity
  · by_cases hx : 0 ≤ x
    · have heq : Set.EqOn expDensity (fun t : ℝ ↦ Real.exp (-t)) (Set.Ici x) :=
        fun t ht ↦ ite_eq_left (hx.trans ht)
      exact (Real.continuous_exp.comp continuous_neg).continuousWithinAt.congr heq (ite_eq_left hx)
    · have hlt : x < 0 := not_le.mp hx
      have hev : ∀ᶠ t in 𝓝[Set.Ici x] x, expDensity t = 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht
        exact ite_eq_right (not_le.mpr ht)
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (ite_eq_right hx)
  · rw [hind]
    exact ((integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm).integrable_indicator
      measurableSet_Ici
  · rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_neg_Ioi_zero]

end LogarithmicScore

end Papers.arxiv_2203_08635
