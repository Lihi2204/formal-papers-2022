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

public import PaperLib.Probability.Cdf.ERealQuantile
public import PaperLib.Probability.Decision.RiskMeasure
public import Papers.arxiv_2203_08635.ForecastingFoundations

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Moments, Higher-Moment Functionals, and Quantiles

This module formalizes Examples `\ref{ex:moments}` and `\ref{ex:quantiles}` in Section 3 of
Tobias Fissler and Hajo Holzmann, *Measurability of functionals and of ideal point forecasts*
(`arXiv:2203.08635v1`, `main.tex`, lines 463–512). Skewness,
kurtosis, and the Sharpe ratio are guarded by `0 < varianceFunctional P` on their exact
positive-variance moment domains.

## Main declarations

- **Moments (`\label{ex:moments}`)**: `Papers.«arxiv-2203.08635».momentProbaSet`,
  `Papers.«arxiv-2203.08635».measurableSet_momentProbaSet`,
  `Papers.«arxiv-2203.08635».momentFunctional`,
  `Papers.«arxiv-2203.08635».measurable_momentFunctional_indicator_one`,
  `Papers.«arxiv-2203.08635».measurable_momentFunctional_simpleFunc`,
  `Papers.«arxiv-2203.08635».measurable_momentFunctional`,
  `Papers.«arxiv-2203.08635».measurable_comp_momentFunctional`,
  `Papers.«arxiv-2203.08635».varianceFunctional`,
  `Papers.«arxiv-2203.08635».skewnessFunctional`,
  `Papers.«arxiv-2203.08635».kurtosisFunctional`,
  `Papers.«arxiv-2203.08635».sharpeRatioFunctional`,
  `Papers.«arxiv-2203.08635».idealForecast_momentFunctional_measurable_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».ae_mem_momentProbaSet_of_integrable`,
  `Papers.«arxiv-2203.08635».momentFunctional_regularCondProb_ae_eq_condExp`,
  and Gaussian witnesses.
- **Quantiles (`\label{ex:quantiles}`)**:
  `Papers.«arxiv-2203.08635».measurable_erealLowerQuantile_subtype`,
  `Papers.«arxiv-2203.08635».measurable_erealVaR_subtype`,
  `Papers.«arxiv-2203.08635».preimage_Ioi_erealLowerQuantile_eq`,
  `Papers.«arxiv-2203.08635».preimage_Ici_erealVaR_eq`,
  `Papers.«arxiv-2203.08635».erealQuantile_endpoints`,
  `Papers.«arxiv-2203.08635».valueAtRiskFunctional`,
  `Papers.«arxiv-2203.08635».measurable_valueAtRiskFunctional`,
  `Papers.«arxiv-2203.08635».measurable_valueAtRiskFunctional_subtype`,
  `Papers.«arxiv-2203.08635».isEffrosMeasurable_quantileInterval_subtype`,
  `Papers.«arxiv-2203.08635».idealForecast_erealLowerQuantile_measurable_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».idealForecast_erealVaR_measurable_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».idealForecast_valueAtRiskFunctional_measurable_of_regularCondProb`,
  `Papers.«arxiv-2203.08635».exists_idealForecast_measurableSelection_quantileInterval`,
  `Papers.«arxiv-2203.08635».exists_idealForecast_measurableSelection_quantileInterval_condDistrib`.

## Source correspondence

Source file: `main.tex` (`arXiv:2203.08635v1`, Section 3,
lines 463–512):
- `\label{ex:moments}` (lines 463–476): `momentProbaSet`, `measurableSet_momentProbaSet`,
  `momentFunctional`, `measurable_momentFunctional*`, `measurable_comp_momentFunctional`,
  `varianceFunctional`, `skewnessFunctional`, `kurtosisFunctional`, `sharpeRatioFunctional`,
  `idealForecast_momentFunctional_measurable_of_regularCondProb`,
  `momentFunctional_regularCondProb_ae_eq_condExp`.
- `\label{ex:quantiles}` (lines 479–512): `measurable_erealLowerQuantile_subtype`,
  `measurable_erealVaR_subtype`, `preimage_Ioi_erealLowerQuantile_eq`,
  `preimage_Ici_erealVaR_eq`, `erealQuantile_endpoints`, `valueAtRiskFunctional`,
  `measurable_valueAtRiskFunctional*`, `isEffrosMeasurable_quantileInterval_subtype`,
  `idealForecast_*_measurable_of_regularCondProb`,
  `exists_idealForecast_measurableSelection_quantileInterval*`.
-/

@[expose] public section

namespace Papers.arxiv_2203_08635

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Moments and higher-moment functionals (`\label{ex:moments}`) -/

section Moments

variable {𝓨 : Type*} [MeasurableSpace 𝓨]

/-- The domain $\mathcal{P}_h$ of probability measures on $\mathcal{Y}$ for which $h$ is
integrable. -/
def momentProbaSet (h : 𝓨 → ℝ) : Set (ProbabilityMeasure 𝓨) :=
  {P : ProbabilityMeasure 𝓨 | Integrable h (P : Measure 𝓨)}

/-- Definitional unfolding of `MeasureTheory.momentProbaSet`. -/
theorem momentProbaSet_def (h : 𝓨 → ℝ) :
    momentProbaSet h = {P : ProbabilityMeasure 𝓨 | Integrable h (P : Measure 𝓨)} :=
  rfl

/-- Membership characterization for `MeasureTheory.momentProbaSet`. -/
@[simp, grind =]
theorem mem_momentProbaSet_iff {h : 𝓨 → ℝ} {P : ProbabilityMeasure 𝓨} :
    P ∈ momentProbaSet h ↔ Integrable h (P : Measure 𝓨) := Iff.rfl

/-- On `ℝ`, `momentProbaSet id` coincides with `integrableProbaSet ℝ`. -/
theorem momentProbaSet_id_eq_integrableProbaSet :
    momentProbaSet (id : ℝ → ℝ) = integrableProbaSet ℝ := by
  ext P; rw [mem_momentProbaSet_iff, mem_integrableProbaSet_iff]

/-- For any measurable function `h : 𝓨 → ℝ`, the integrable-law domain `momentProbaSet h` is
measurable in the Giry $\sigma$-algebra on `ProbabilityMeasure 𝓨`. -/
theorem measurableSet_momentProbaSet {h : 𝓨 → ℝ} (hh : Measurable h) :
    MeasurableSet (momentProbaSet h) := by
  have hsm : StronglyMeasurable h := hh.stronglyMeasurable
  have hlint : Measurable fun P : ProbabilityMeasure 𝓨 ↦
      ∫⁻ y, ‖h y‖ₑ ∂(P : Measure 𝓨) :=
    (Measure.measurable_lintegral hsm.eNorm).comp measurable_subtype_coe
  have heq : momentProbaSet h =
      {P : ProbabilityMeasure 𝓨 | ∫⁻ y, ‖h y‖ₑ ∂(P : Measure 𝓨) < ⊤} := by
    ext P
    simp only [momentProbaSet_def, Set.mem_ofPred_eq, Integrable, hsm.aestronglyMeasurable,
      HasFiniteIntegral, true_and]
  rw [heq]
  exact measurableSet_lt hlint measurable_const

/-- Euclidean observation-domain bridge for `MeasureTheory.momentProbaSet`: a probability
measure on `↥O` integrates `h ∘ Subtype.val` iff its pushforward along `Subtype.val` belongs to
`momentProbaSet h`. -/
theorem mem_momentProbaSet_euclidean_iff {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (P : ProbabilityMeasure ↥O) :
    P ∈ momentProbaSet (fun y : ↥O ↦ h y) ↔
      P.map (Subtype.val : ↥O → EuclideanSpace ℝ (Fin d)) ∈ momentProbaSet h := by
  rw [mem_momentProbaSet_iff, mem_momentProbaSet_iff, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure hh.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  rfl

/-- For a measurable function `h` on `EuclideanSpace ℝ (Fin d)` and any observation domain `O`,
the integrable-law domain on `ProbabilityMeasure ↥O` is Giry-measurable. -/
theorem measurableSet_momentProbaSet_euclidean {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) :
    MeasurableSet (momentProbaSet (fun y : ↥O ↦ h y)) :=
  measurableSet_momentProbaSet (hh.comp measurable_subtype_coe)

/-- The moment functional $T_h(\mathbb{P}) = \int_{\mathcal{Y}} h(y)\,d\mathbb{P}(y)$ on
`ProbabilityMeasure 𝓨`. -/
noncomputable def momentFunctional (h : 𝓨 → ℝ) (P : ProbabilityMeasure 𝓨) : ℝ :=
  ∫ y, h y ∂(P : Measure 𝓨)

/-- Definitional unfolding of `MeasureTheory.momentFunctional`. -/
theorem momentFunctional_def (h : 𝓨 → ℝ) :
    momentFunctional h = fun P : ProbabilityMeasure 𝓨 ↦ ∫ y, h y ∂(P : Measure 𝓨) :=
  rfl

/-- Evaluation formula for `MeasureTheory.momentFunctional`. -/
@[simp, grind =]
theorem momentFunctional_apply (h : 𝓨 → ℝ) (P : ProbabilityMeasure 𝓨) :
    momentFunctional h P = ∫ y, h y ∂(P : Measure 𝓨) :=
  rfl

/-- On `ℝ`, `momentFunctional id` coincides with `meanFunctional`. -/
theorem momentFunctional_id_eq_meanFunctional (P : ProbabilityMeasure ℝ) :
    momentFunctional id P = meanFunctional P := rfl

/-- Euclidean observation-domain bridge for `MeasureTheory.momentFunctional`: pushing forward a
probability measure along `Subtype.val` preserves the moment integral. -/
theorem momentFunctional_euclidean_eq {d : ℕ} {O : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : Measurable h) (P : ProbabilityMeasure ↥O) :
    momentFunctional (fun y : ↥O ↦ h y) P =
      momentFunctional h (P.map (Subtype.val : ↥O → EuclideanSpace ℝ (Fin d))) := by
  rw [momentFunctional_apply, momentFunctional_apply, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_subtype_coe.aemeasurable hh.aestronglyMeasurable]

/-- On an indicator `Set.indicator B 1` of a measurable set `B`, `momentFunctional` equals
`evalProba B`. -/
theorem momentFunctional_indicator_one {B : Set 𝓨} (hB : MeasurableSet B)
    (P : ProbabilityMeasure 𝓨) :
    momentFunctional (Set.indicator B (1 : 𝓨 → ℝ)) P =
      evalProba B P := by
  rw [momentFunctional_apply, integral_indicator_one hB, evalProba_apply]

/-- Indicator step of `\label{ex:moments}`: `P ↦ momentFunctional (Set.indicator B 1) P.1` is
trace-Giry measurable for any measurable `B`. -/
@[fun_prop]
theorem measurable_momentFunctional_indicator_one {S : Set (ProbabilityMeasure 𝓨)}
    {B : Set 𝓨} (hB : MeasurableSet B) :
    Measurable (fun P : ↥S ↦ momentFunctional (Set.indicator B (1 : 𝓨 → ℝ)) P.1) := by
  simpa only [momentFunctional_indicator_one hB] using
    measurable_evalProba_subtype hB

private lemma momentFunctional_simpleFunc_eq (φ : SimpleFunc 𝓨 ℝ)
    (P : ProbabilityMeasure 𝓨) :
    momentFunctional φ P =
      ∑ c ∈ φ.range, c * evalProba (φ ⁻¹' {c}) P := by
  rw [momentFunctional_apply, SimpleFunc.integral_eq_sum _ (φ.integrable_of_isFiniteMeasure)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [evalProba_apply, smul_eq_mul, mul_comm]

/-- Simple-function step of `\label{ex:moments}`: for any `φ : SimpleFunc 𝓨 ℝ`,
`P ↦ momentFunctional φ P.1` is a finite linear combination of evaluation maps and hence
trace-Giry measurable. -/
theorem measurable_momentFunctional_simpleFunc (S : Set (ProbabilityMeasure 𝓨))
    (φ : SimpleFunc 𝓨 ℝ) :
    Measurable (fun P : ↥S ↦ momentFunctional φ P.1) := by
  simp_rw [momentFunctional_simpleFunc_eq]
  refine Finset.measurable_sum φ.range fun c _ ↦ measurable_const.mul ?_
  exact measurable_evalProba_subtype (φ.measurableSet_preimage {c})

private lemma measurable_momentFunctional_nonneg {S : Set (ProbabilityMeasure 𝓨)}
    {h : 𝓨 → ℝ} (hh : Measurable h) (h0 : ∀ y, 0 ≤ h y) (hS : S ⊆ momentProbaSet h) :
    Measurable (fun P : ↥S ↦ momentFunctional h P.1) := by
  let g : 𝓨 → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h y)
  let φ : ℕ → SimpleFunc 𝓨 ℝ := fun n ↦ (SimpleFunc.eapprox g n).map ENNReal.toReal
  have hg_lt_top : ∀ y, g y < ⊤ := fun _ ↦ ENNReal.ofReal_lt_top
  have hφ_meas : ∀ n, Measurable (fun P : ↥S ↦ momentFunctional (φ n) P.1) := fun n ↦
    measurable_momentFunctional_simpleFunc S (φ n)
  have hφ_norm_le : ∀ n y, ‖φ n y‖ ≤ h y := fun n y ↦ by
    have hle : SimpleFunc.eapprox g n y ≤ g y := by
      simpa only [g, ← SimpleFunc.iSup_eapprox_apply hh.ennreal_ofReal y] using
        le_iSup (fun m ↦ SimpleFunc.eapprox g m y) n
    dsimp only [φ, SimpleFunc.coe_map, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_ofReal (h0 y)]
    exact ENNReal.toReal_mono (hg_lt_top y).ne hle
  have hφ_tend : ∀ y, Tendsto (fun n ↦ φ n y) atTop (𝓝 (h y)) := fun y ↦ by
    have ht := (ENNReal.tendsto_toReal (hg_lt_top y).ne).comp
      (SimpleFunc.tendsto_eapprox (f := g) hh.ennreal_ofReal y)
    simpa only [φ, SimpleFunc.coe_map, Function.comp_def, g, ENNReal.toReal_ofReal (h0 y)] using ht
  have htend : ∀ P : ↥S, Tendsto (fun n ↦ momentFunctional (φ n) P.1) atTop
      (𝓝 (momentFunctional h P.1)) := fun P ↦
    tendsto_integral_of_dominated_convergence h (fun n ↦ (φ n).measurable.aestronglyMeasurable)
      (hS P.2) (fun n ↦ Eventually.of_forall (hφ_norm_le n)) (Eventually.of_forall hφ_tend)
  exact measurable_of_tendsto_metrizable hφ_meas (tendsto_pi_nhds.mpr htend)

/-- **Measurability of moment functionals (`\label{ex:moments}`).** For any measurable function
`h : 𝓨 → ℝ` and any subfamily `S ⊆ momentProbaSet h`, `P ↦ momentFunctional h P.1` is
measurable with respect to the trace Giry $\sigma$-algebra on `↥S`. -/
@[fun_prop]
theorem measurable_momentFunctional {S : Set (ProbabilityMeasure 𝓨)}
    {h : 𝓨 → ℝ} (hh : Measurable h) (hS : S ⊆ momentProbaSet h) :
    Measurable (fun P : ↥S ↦ momentFunctional h P.1) := by
  let hp : 𝓨 → ℝ := fun y ↦ max (h y) 0
  let hm : 𝓨 → ℝ := fun y ↦ max (-h y) 0
  have hhp : Measurable hp := hh.max measurable_const
  have hhm : Measurable hm := hh.neg.max measurable_const
  have hSp : S ⊆ momentProbaSet hp := fun P hP ↦ (hS hP).pos_part
  have hSm : S ⊆ momentProbaSet hm := fun P hP ↦ (hS hP).neg_part
  have heq : (fun P : ↥S ↦ momentFunctional h P.1) =
      fun P : ↥S ↦ momentFunctional hp P.1 - momentFunctional hm P.1 := by
    ext P
    have hPi := hS P.2
    rw [momentFunctional_apply, momentFunctional_apply, momentFunctional_apply,
      ← integral_sub hPi.pos_part hPi.neg_part]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [hp, hm]; linarith [max_zero_sub_max_neg_zero_eq_self (h y)])
  rw [heq]
  exact (measurable_momentFunctional_nonneg hhp (fun _ ↦ le_max_right _ _) hSp).sub
    (measurable_momentFunctional_nonneg hhm (fun _ ↦ le_max_right _ _) hSm)

/-- **Multi-moment Borel composition corollary (line 476).** Any Borel-measurable function `g` of
finitely many moments `momentFunctional (h i)` is trace-Giry measurable on any subfamily `S`
where all `h i` are integrable. -/
theorem measurable_comp_momentFunctional {k : ℕ} {S : Set (ProbabilityMeasure 𝓨)}
    {h : Fin k → 𝓨 → ℝ} (hh : ∀ i, Measurable (h i))
    (hS : ∀ i, S ⊆ momentProbaSet (h i)) {g : (Fin k → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (fun P : ↥S ↦ g (fun i ↦ momentFunctional (h i) P.1)) :=
  hg.comp (measurable_pi_iff.mpr fun i ↦ measurable_momentFunctional (hh i) (hS i))

end Moments

/-! ### Ideal forecast and conditional expectation for general moments -/

section MomentIdealForecast

/-- Ideal point forecast measurability for `MeasureTheory.momentFunctional`: if `κ` is a regular
conditional probability of `Y` given `mF` whose conditional distributions everywhere belong to
`S ⊆ momentProbaSet h`, then `ω ↦ momentFunctional h (κ.probabilityMeasure ω)` is
`mF`-measurable. -/
theorem idealForecast_momentFunctional_measurable_of_regularCondProb
    {Ω 𝓨 : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} {Y : Ω → 𝓨} {κ : @Kernel Ω 𝓨 mF _}
    (hκ : IsRegularCondProb mΩ mF P Y κ)
    {h : 𝓨 → ℝ} (hh : Measurable h) {S : Set (ProbabilityMeasure 𝓨)}
    (hS : S ⊆ momentProbaSet h)
    (hκS : ∀ ω, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ S) :
    Measurable[mF] (fun ω ↦ momentFunctional h (@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω)) :=
  idealForecast_measurable_of_regularCondProb hκ hκS (measurable_momentFunctional hh hS)

private noncomputable def mapKernelAux
    {Ω 𝓨 : Type*} {mF : MeasurableSpace Ω} [MeasurableSpace 𝓨]
    (κ : @Kernel Ω 𝓨 mF _) (h : 𝓨 → ℝ) : @Kernel Ω ℝ mF _ :=
  let _ : MeasurableSpace Ω := mF
  Kernel.map κ h

private lemma mapKernelAux_apply
    {Ω 𝓨 : Type*} {mF : MeasurableSpace Ω} [MeasurableSpace 𝓨]
    (κ : @Kernel Ω 𝓨 mF _) {h : 𝓨 → ℝ} (hh : Measurable h) (ω : Ω) :
    mapKernelAux κ h ω = (κ ω).map h := by
  let _ : MeasurableSpace Ω := mF
  exact Kernel.map_apply κ hh ω

private lemma isRegularCondProb_map_of_regularCondProb
    {Ω 𝓨 : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {P : Measure Ω} {Y : Ω → 𝓨} {κ : @Kernel Ω 𝓨 mF _}
    (hκ : IsRegularCondProb mΩ mF P Y κ) {h : 𝓨 → ℝ} (hh : Measurable h) :
    IsRegularCondProb mΩ mF P (h ∘ Y) (mapKernelAux κ h) := by
  let _ : MeasurableSpace Ω := mF
  let _ : IsMarkovKernel κ := hκ.1
  have hmk : @IsMarkovKernel Ω ℝ mF _ (mapKernelAux κ h) :=
    ⟨fun ω ↦ by
      rw [mapKernelAux_apply κ hh ω]
      exact (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).mpr inferInstance⟩
  refine ⟨hmk, fun E hE B hB ↦ ?_⟩
  rw [show (h ∘ Y) ⁻¹' B = Y ⁻¹' (h ⁻¹' B) from rfl, hκ.2 hE (hh hB)]
  refine lintegral_congr fun ω ↦ ?_
  rw [mapKernelAux_apply κ hh ω, Measure.map_apply hh hB]

/-- If `h ∘ Y` is `P`-integrable and `κ` is a regular conditional probability of `Y` given
`mF ≤ mΩ`, then `κ.probabilityMeasure ω ∈ momentProbaSet h` for `P`-almost every `ω`. -/
theorem ae_mem_momentProbaSet_of_integrable
    {Ω 𝓨 : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (hmF : mF ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → 𝓨} {h : 𝓨 → ℝ} (hh : Measurable h) (hhY : Integrable (h ∘ Y) P)
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ) :
    ∀ᵐ ω ∂P, @Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω ∈ momentProbaSet h := by
  have hκ' := isRegularCondProb_map_of_regularCondProb hκ hh
  filter_upwards [ae_mem_integrableProbaSet_of_integrable hmF hhY hκ'] with ω hω
  rw [mem_integrableProbaSet_iff] at hω
  let _ : MeasurableSpace Ω := mF
  let _ : IsMarkovKernel κ := hκ.1
  let _ : IsMarkovKernel (mapKernelAux κ h) := hκ'.1
  rw [Kernel.probabilityMeasure_toMeasure, mapKernelAux_apply κ hh ω] at hω
  rw [mem_momentProbaSet_iff, Kernel.probabilityMeasure_toMeasure]
  exact (integrable_map_measure aestronglyMeasurable_id hh.aemeasurable).1 hω

/-- Conditional expectation identification for general moments: if `h ∘ Y` is `P`-integrable and
`κ` is a regular conditional probability of `Y` given `mF ≤ mΩ`, then `ω ↦ momentFunctional h
(κ.probabilityMeasure ω)` agrees `P`-almost everywhere with `P[h ∘ Y | mF]`. -/
theorem momentFunctional_regularCondProb_ae_eq_condExp
    {Ω 𝓨 : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝓨]
    (hmF : mF ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → 𝓨} {h : 𝓨 → ℝ} (hh : Measurable h) (hhY : Integrable (h ∘ Y) P)
    {κ : @Kernel Ω 𝓨 mF _} (hκ : IsRegularCondProb mΩ mF P Y κ) :
    (fun ω ↦ momentFunctional h (@Kernel.probabilityMeasure Ω 𝓨 _ mF κ hκ.1 ω)) =ᵐ[P]
      P[h ∘ Y | mF] := by
  have hκ' := isRegularCondProb_map_of_regularCondProb hκ hh
  filter_upwards [meanFunctional_regularCondProb_ae_eq_condExp hmF hhY hκ'] with ω hω
  let _ : MeasurableSpace Ω := mF
  let _ : IsMarkovKernel κ := hκ.1
  let _ : IsMarkovKernel (mapKernelAux κ h) := hκ'.1
  rw [momentFunctional_apply, Kernel.probabilityMeasure_toMeasure]
  rw [meanFunctional_apply, Kernel.probabilityMeasure_toMeasure, mapKernelAux_apply κ hh ω,
    integral_map (f := fun y : ℝ ↦ y) hh.aemeasurable aestronglyMeasurable_id] at hω
  exact hω

end MomentIdealForecast

/-! ### Higher-moment statistical functionals on `ProbabilityMeasure ℝ` -/

section HigherMoments

/-- Variance functional on `ProbabilityMeasure ℝ`: $\mathrm{Var}(\mathbb{P}) =
\int_{\mathbb{R}} (y - \mathbb{E}[\mathbb{P}])^2\,d\mathbb{P}(y)$. -/
noncomputable def varianceFunctional (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ y, (y - meanFunctional P) ^ 2 ∂(P : Measure ℝ)

/-- Definitional unfolding of `MeasureTheory.varianceFunctional`. -/
theorem varianceFunctional_def :
    varianceFunctional =
      fun P : ProbabilityMeasure ℝ ↦ ∫ y, (y - meanFunctional P) ^ 2 ∂(P : Measure ℝ) :=
  rfl

/-- Evaluation formula for `MeasureTheory.varianceFunctional`. -/
@[simp, grind =]
theorem varianceFunctional_apply (P : ProbabilityMeasure ℝ) :
    varianceFunctional P = ∫ y, (y - meanFunctional P) ^ 2 ∂(P : Measure ℝ) :=
  rfl

/-- `MeasureTheory.varianceFunctional` is always nonnegative. -/
theorem varianceFunctional_nonneg (P : ProbabilityMeasure ℝ) :
    0 ≤ varianceFunctional P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Skewness functional on `ProbabilityMeasure ℝ`, guarded by `0 < varianceFunctional P`. -/
noncomputable def skewnessFunctional (P : ProbabilityMeasure ℝ) : ℝ :=
  if 0 < varianceFunctional P then
    (∫ y, (y - meanFunctional P) ^ 3 ∂(P : Measure ℝ)) /
      (Real.sqrt (varianceFunctional P)) ^ 3
  else 0

/-- Definitional unfolding of `MeasureTheory.skewnessFunctional`. -/
theorem skewnessFunctional_def :
    skewnessFunctional = fun P : ProbabilityMeasure ℝ ↦
      if 0 < varianceFunctional P then
        (∫ y, (y - meanFunctional P) ^ 3 ∂(P : Measure ℝ)) /
          (Real.sqrt (varianceFunctional P)) ^ 3
      else 0 :=
  rfl

/-- Evaluation formula for `MeasureTheory.skewnessFunctional` under positive variance. -/
theorem skewnessFunctional_eq_of_pos {P : ProbabilityMeasure ℝ}
    (hvar : 0 < varianceFunctional P) :
    skewnessFunctional P =
      (∫ y, (y - meanFunctional P) ^ 3 ∂(P : Measure ℝ)) /
        (Real.sqrt (varianceFunctional P)) ^ 3 := by
  dsimp only [skewnessFunctional]; split_ifs; rfl

/-- Kurtosis functional on `ProbabilityMeasure ℝ`, guarded by `0 < varianceFunctional P`. -/
noncomputable def kurtosisFunctional (P : ProbabilityMeasure ℝ) : ℝ :=
  if 0 < varianceFunctional P then
    (∫ y, (y - meanFunctional P) ^ 4 ∂(P : Measure ℝ)) / (varianceFunctional P) ^ 2
  else 0

/-- Definitional unfolding of `MeasureTheory.kurtosisFunctional`. -/
theorem kurtosisFunctional_def :
    kurtosisFunctional = fun P : ProbabilityMeasure ℝ ↦
      if 0 < varianceFunctional P then
        (∫ y, (y - meanFunctional P) ^ 4 ∂(P : Measure ℝ)) / (varianceFunctional P) ^ 2
      else 0 :=
  rfl

/-- Evaluation formula for `MeasureTheory.kurtosisFunctional` under positive variance. -/
theorem kurtosisFunctional_eq_of_pos {P : ProbabilityMeasure ℝ}
    (hvar : 0 < varianceFunctional P) :
    kurtosisFunctional P =
      (∫ y, (y - meanFunctional P) ^ 4 ∂(P : Measure ℝ)) / (varianceFunctional P) ^ 2 := by
  dsimp only [kurtosisFunctional]; split_ifs; rfl

/-- Sharpe ratio functional with benchmark `r` on `ProbabilityMeasure ℝ`, guarded by
`0 < varianceFunctional P`. -/
noncomputable def sharpeRatioFunctional (r : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  if 0 < varianceFunctional P then
    (meanFunctional P - r) / Real.sqrt (varianceFunctional P)
  else 0

/-- Definitional unfolding of `MeasureTheory.sharpeRatioFunctional`. -/
theorem sharpeRatioFunctional_def (r : ℝ) :
    sharpeRatioFunctional r = fun P : ProbabilityMeasure ℝ ↦
      if 0 < varianceFunctional P then
        (meanFunctional P - r) / Real.sqrt (varianceFunctional P)
      else 0 :=
  rfl

/-- Evaluation formula for `MeasureTheory.sharpeRatioFunctional` under positive variance. -/
theorem sharpeRatioFunctional_eq_of_pos (r : ℝ) {P : ProbabilityMeasure ℝ}
    (hvar : 0 < varianceFunctional P) :
    sharpeRatioFunctional r P = (meanFunctional P - r) / Real.sqrt (varianceFunctional P) := by
  dsimp only [sharpeRatioFunctional]; split_ifs; rfl

private lemma integrable_pow_of_integrable_pow_le {P : ProbabilityMeasure ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hn : Integrable (fun y : ℝ ↦ y ^ n) (P : Measure ℝ)) :
    Integrable (fun y : ℝ ↦ y ^ m) (P : Measure ℝ) := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hn.norm)
    (measurable_id.pow_const m).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  simp only [Real.norm_eq_abs, abs_pow]
  rcases le_total |y| 1 with hy | hy
  · exact (pow_le_one₀ (abs_nonneg y) hy).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ hy hmn).trans (le_add_of_nonneg_left zero_le_one)

private lemma mem_momentProbaSet_pow_of_le {P : ProbabilityMeasure ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hP : P ∈ momentProbaSet (fun y : ℝ ↦ y ^ n)) :
    P ∈ momentProbaSet (fun y : ℝ ↦ y ^ m) :=
  integrable_pow_of_integrable_pow_le hmn hP

private lemma mem_momentProbaSet_id_of_pow {P : ProbabilityMeasure ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hP : P ∈ momentProbaSet (fun y : ℝ ↦ y ^ n)) : P ∈ momentProbaSet (id : ℝ → ℝ) := by
  rw [mem_momentProbaSet_iff]; change Integrable (fun y : ℝ ↦ y) (P : Measure ℝ)
  simpa only [pow_one] using integrable_pow_of_integrable_pow_le hn hP

/-- On `momentProbaSet (fun y ↦ y ^ 2)`, `varianceFunctional P` equals
`momentFunctional (fun y ↦ y ^ 2) P - (momentFunctional id P) ^ 2`. -/
theorem varianceFunctional_eq_momentFunctional_sub_sq {P : ProbabilityMeasure ℝ}
    (hP : P ∈ momentProbaSet (fun y : ℝ ↦ y ^ 2)) :
    varianceFunctional P =
      momentFunctional (fun y : ℝ ↦ y ^ 2) P - (momentFunctional id P) ^ 2 := by
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) (P : Measure ℝ) := hP
  have h1 : Integrable (fun y : ℝ ↦ y) (P : Measure ℝ) := by
    simpa only [pow_one] using integrable_pow_of_integrable_pow_le (m := 1) (by norm_num) h2
  set μ := momentFunctional id P
  have hexp : (fun y : ℝ ↦ (y - meanFunctional P) ^ 2) = fun y ↦ (y ^ 2 - 2 * μ * y) + μ ^ 2 := by
    ext y; rw [← momentFunctional_id_eq_meanFunctional P]; ring
  rw [varianceFunctional_apply, hexp,
    integral_add (f := fun y ↦ y ^ 2 - 2 * μ * y) (g := fun _ ↦ μ ^ 2)
      (h2.sub (h1.const_mul _)) (integrable_const _),
    integral_sub (f := fun y ↦ y ^ 2) (g := fun y ↦ 2 * μ * y) h2 (h1.const_mul _),
    integral_const_mul (2 * μ) (fun y : ℝ ↦ y), integral_const, probReal_univ, one_smul]
  change momentFunctional (fun y : ℝ ↦ y ^ 2) P - 2 * μ * momentFunctional id P + μ ^ 2 = _
  ring

private lemma central_moment_three_eq {P : ProbabilityMeasure ℝ}
    (hP : P ∈ momentProbaSet (fun y : ℝ ↦ y ^ 3)) :
    (∫ y, (y - meanFunctional P) ^ 3 ∂(P : Measure ℝ)) =
      momentFunctional (fun y : ℝ ↦ y ^ 3) P -
        3 * momentFunctional id P * momentFunctional (fun y : ℝ ↦ y ^ 2) P +
        2 * (momentFunctional id P) ^ 3 := by
  have h3 : Integrable (fun y : ℝ ↦ y ^ 3) (P : Measure ℝ) := hP
  have h2 := integrable_pow_of_integrable_pow_le (m := 2) (by norm_num) h3
  have h1 : Integrable (fun y : ℝ ↦ y) (P : Measure ℝ) := by
    simpa only [pow_one] using integrable_pow_of_integrable_pow_le (m := 1) (by norm_num) h3
  set μ := momentFunctional id P
  have hexp : (fun y : ℝ ↦ (y - meanFunctional P) ^ 3) =
      fun y ↦ (y ^ 3 - 3 * μ * y ^ 2) + (3 * μ ^ 2 * y - μ ^ 3) := by
    ext y; rw [← momentFunctional_id_eq_meanFunctional P]; ring
  rw [hexp,
    integral_add (f := fun y ↦ y ^ 3 - 3 * μ * y ^ 2) (g := fun y ↦ 3 * μ ^ 2 * y - μ ^ 3)
      (h3.sub (h2.const_mul _)) ((h1.const_mul _).sub (integrable_const _)),
    integral_sub (f := fun y ↦ y ^ 3) (g := fun y ↦ 3 * μ * y ^ 2) h3 (h2.const_mul _),
    integral_sub (f := fun y ↦ 3 * μ ^ 2 * y) (g := fun _ ↦ μ ^ 3) (h1.const_mul _)
      (integrable_const _),
    integral_const_mul (3 * μ) (fun y : ℝ ↦ y ^ 2),
    integral_const_mul (3 * μ ^ 2) (fun y : ℝ ↦ y), integral_const, probReal_univ, one_smul]
  change (momentFunctional (fun y : ℝ ↦ y ^ 3) P -
      3 * μ * momentFunctional (fun y : ℝ ↦ y ^ 2) P) + (3 * μ ^ 2 * μ - μ ^ 3) = _
  ring

private lemma central_moment_four_eq {P : ProbabilityMeasure ℝ}
    (hP : P ∈ momentProbaSet (fun y : ℝ ↦ y ^ 4)) :
    (∫ y, (y - meanFunctional P) ^ 4 ∂(P : Measure ℝ)) =
      momentFunctional (fun y : ℝ ↦ y ^ 4) P -
        4 * momentFunctional id P * momentFunctional (fun y : ℝ ↦ y ^ 3) P +
        6 * (momentFunctional id P) ^ 2 * momentFunctional (fun y : ℝ ↦ y ^ 2) P -
        3 * (momentFunctional id P) ^ 4 := by
  have h4 : Integrable (fun y : ℝ ↦ y ^ 4) (P : Measure ℝ) := hP
  have h3 := integrable_pow_of_integrable_pow_le (m := 3) (by norm_num) h4
  have h2 := integrable_pow_of_integrable_pow_le (m := 2) (by norm_num) h4
  have h1 : Integrable (fun y : ℝ ↦ y) (P : Measure ℝ) := by
    simpa only [pow_one] using integrable_pow_of_integrable_pow_le (m := 1) (by norm_num) h4
  set μ := momentFunctional id P
  have hexp : (fun y : ℝ ↦ (y - meanFunctional P) ^ 4) =
      fun y ↦ ((y ^ 4 - 4 * μ * y ^ 3) + (6 * μ ^ 2 * y ^ 2 - 4 * μ ^ 3 * y)) + μ ^ 4 := by
    ext y; rw [← momentFunctional_id_eq_meanFunctional P]; ring
  rw [hexp,
    integral_add (f := fun y ↦ (y ^ 4 - 4 * μ * y ^ 3) + (6 * μ ^ 2 * y ^ 2 - 4 * μ ^ 3 * y))
      (g := fun _ ↦ μ ^ 4)
      ((h4.sub (h3.const_mul _)).add ((h2.const_mul _).sub (h1.const_mul _))) (integrable_const _),
    integral_add (f := fun y ↦ y ^ 4 - 4 * μ * y ^ 3)
      (g := fun y ↦ 6 * μ ^ 2 * y ^ 2 - 4 * μ ^ 3 * y)
      (h4.sub (h3.const_mul _)) ((h2.const_mul _).sub (h1.const_mul _)),
    integral_sub (f := fun y ↦ y ^ 4) (g := fun y ↦ 4 * μ * y ^ 3) h4 (h3.const_mul _),
    integral_sub (f := fun y ↦ 6 * μ ^ 2 * y ^ 2) (g := fun y ↦ 4 * μ ^ 3 * y)
      (h2.const_mul _) (h1.const_mul _),
    integral_const_mul (4 * μ) (fun y : ℝ ↦ y ^ 3),
    integral_const_mul (6 * μ ^ 2) (fun y : ℝ ↦ y ^ 2),
    integral_const_mul (4 * μ ^ 3) (fun y : ℝ ↦ y), integral_const, probReal_univ, one_smul]
  change ((momentFunctional (fun y : ℝ ↦ y ^ 4) P -
      4 * μ * momentFunctional (fun y : ℝ ↦ y ^ 3) P) +
      (6 * μ ^ 2 * momentFunctional (fun y : ℝ ↦ y ^ 2) P - 4 * μ ^ 3 * μ)) + μ ^ 4 = _
  ring

/-- The `k`-th moment domain `momentProbaSet (fun y : ℝ ↦ y ^ k)` is Giry-measurable. -/
theorem measurableSet_momentProbaSet_pow (k : ℕ) :
    MeasurableSet (momentProbaSet (fun y : ℝ ↦ y ^ k)) :=
  measurableSet_momentProbaSet (measurable_id.pow_const k)

/-- `MeasureTheory.varianceFunctional` is trace-Giry measurable on any subfamily of
`momentProbaSet (fun y : ℝ ↦ y ^ 2)`. -/
@[fun_prop]
theorem measurable_varianceFunctional {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ momentProbaSet (fun y : ℝ ↦ y ^ 2)) :
    Measurable (fun P : ↥S ↦ varianceFunctional P.1) := by
  let hfun : Fin 2 → ℝ → ℝ := ![id, fun y ↦ y ^ 2]
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 1 - (x 0) ^ 2
  have heq : (fun P : ↥S ↦ varianceFunctional P.1) =
      fun P : ↥S ↦ g (fun i ↦ momentFunctional (hfun i) P.1) := by
    ext P
    exact varianceFunctional_eq_momentFunctional_sub_sq (hS P.2)
  rw [heq]
  refine measurable_comp_momentFunctional (h := hfun) (g := g) ?_ ?_ (by fun_prop)
  · intro i; fin_cases i <;> first | exact measurable_id | exact measurable_id.pow_const _
  · intro i; fin_cases i
    · exact fun _ hP ↦ mem_momentProbaSet_id_of_pow (by norm_num) (hS hP)
    · exact hS

/-- The positive-variance second-moment domain `{P ∈ momentProbaSet (·^2) | 0 < variance P}` is
Giry-measurable. -/
theorem measurableSet_posVarianceProbaSet :
    MeasurableSet {P : ProbabilityMeasure ℝ |
      P ∈ momentProbaSet (fun y : ℝ ↦ y ^ 2) ∧ 0 < varianceFunctional P} := by
  have hsub := measurableSet_momentProbaSet_pow 2
  have hm := measurable_varianceFunctional Subset.rfl
  have hopen : MeasurableSet {P : ↥(momentProbaSet (fun y : ℝ ↦ y ^ 2)) |
      0 < varianceFunctional P.1} := measurableSet_lt measurable_const hm
  have heq : {P : ProbabilityMeasure ℝ |
        P ∈ momentProbaSet (fun y : ℝ ↦ y ^ 2) ∧ 0 < varianceFunctional P} =
      Subtype.val '' {P : ↥(momentProbaSet (fun y : ℝ ↦ y ^ 2)) |
        0 < varianceFunctional P.1} := by
    ext P; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨P, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, hEq⟩ ↦ hEq ▸ ⟨h1, h2⟩⟩
  rw [heq]; exact hsub.subtype_image hopen

/-- `MeasureTheory.skewnessFunctional` is trace-Giry measurable on any subfamily of the exact
guarded domain `momentProbaSet (fun y : ℝ ↦ y ^ 3) ∩ {P | 0 < varianceFunctional P}`. -/
@[fun_prop]
theorem measurable_skewnessFunctional {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ momentProbaSet (fun y : ℝ ↦ y ^ 3) ∩
      {P : ProbabilityMeasure ℝ | 0 < varianceFunctional P}) :
    Measurable (fun P : ↥S ↦ skewnessFunctional P.1) := by
  let hfun : Fin 3 → ℝ → ℝ := ![id, fun y ↦ y ^ 2, fun y ↦ y ^ 3]
  let g : (Fin 3 → ℝ) → ℝ := fun x ↦
    (x 2 - 3 * x 0 * x 1 + 2 * (x 0) ^ 3) / (Real.sqrt (x 1 - (x 0) ^ 2)) ^ 3
  have heq : (fun P : ↥S ↦ skewnessFunctional P.1) =
      fun P : ↥S ↦ g (fun i ↦ momentFunctional (hfun i) P.1) := by
    ext P; have hmem := hS P.2
    rw [skewnessFunctional_eq_of_pos hmem.2, central_moment_three_eq hmem.1,
      varianceFunctional_eq_momentFunctional_sub_sq
        (mem_momentProbaSet_pow_of_le (by norm_num) hmem.1)]
    rfl
  rw [heq]
  refine measurable_comp_momentFunctional (h := hfun) (g := g) ?_ ?_ (by fun_prop)
  · intro i; fin_cases i <;> first | exact measurable_id | exact measurable_id.pow_const _
  · intro i; fin_cases i
    · exact fun _ hP ↦ mem_momentProbaSet_id_of_pow (by norm_num) (hS hP).1
    · exact fun _ hP ↦ mem_momentProbaSet_pow_of_le (by norm_num) (hS hP).1
    · exact fun _ hP ↦ (hS hP).1

/-- `MeasureTheory.kurtosisFunctional` is trace-Giry measurable on any subfamily of the exact
guarded domain `momentProbaSet (fun y : ℝ ↦ y ^ 4) ∩ {P | 0 < varianceFunctional P}`. -/
@[fun_prop]
theorem measurable_kurtosisFunctional {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ momentProbaSet (fun y : ℝ ↦ y ^ 4) ∩
      {P : ProbabilityMeasure ℝ | 0 < varianceFunctional P}) :
    Measurable (fun P : ↥S ↦ kurtosisFunctional P.1) := by
  let hfun : Fin 4 → ℝ → ℝ := ![id, fun y ↦ y ^ 2, fun y ↦ y ^ 3, fun y ↦ y ^ 4]
  let g : (Fin 4 → ℝ) → ℝ := fun x ↦
    (x 3 - 4 * x 0 * x 2 + 6 * (x 0) ^ 2 * x 1 - 3 * (x 0) ^ 4) / (x 1 - (x 0) ^ 2) ^ 2
  have heq : (fun P : ↥S ↦ kurtosisFunctional P.1) =
      fun P : ↥S ↦ g (fun i ↦ momentFunctional (hfun i) P.1) := by
    ext P; have hmem := hS P.2
    rw [kurtosisFunctional_eq_of_pos hmem.2, central_moment_four_eq hmem.1,
      varianceFunctional_eq_momentFunctional_sub_sq
        (mem_momentProbaSet_pow_of_le (by norm_num) hmem.1)]
    rfl
  rw [heq]
  refine measurable_comp_momentFunctional (h := hfun) (g := g) ?_ ?_ (by fun_prop)
  · intro i; fin_cases i <;> first | exact measurable_id | exact measurable_id.pow_const _
  · intro i; fin_cases i
    · exact fun _ hP ↦ mem_momentProbaSet_id_of_pow (by norm_num) (hS hP).1
    · exact fun _ hP ↦ mem_momentProbaSet_pow_of_le (by norm_num) (hS hP).1
    · exact fun _ hP ↦ mem_momentProbaSet_pow_of_le (by norm_num) (hS hP).1
    · exact fun _ hP ↦ (hS hP).1

/-- `MeasureTheory.sharpeRatioFunctional` is trace-Giry measurable on any subfamily of the exact
guarded domain `momentProbaSet (fun y : ℝ ↦ y ^ 2) ∩ {P | 0 < varianceFunctional P}`. -/
@[fun_prop]
theorem measurable_sharpeRatioFunctional (r : ℝ) {S : Set (ProbabilityMeasure ℝ)}
    (hS : S ⊆ momentProbaSet (fun y : ℝ ↦ y ^ 2) ∩
      {P : ProbabilityMeasure ℝ | 0 < varianceFunctional P}) :
    Measurable (fun P : ↥S ↦ sharpeRatioFunctional r P.1) := by
  let hfun : Fin 2 → ℝ → ℝ := ![id, fun y ↦ y ^ 2]
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - r) / Real.sqrt (x 1 - (x 0) ^ 2)
  have heq : (fun P : ↥S ↦ sharpeRatioFunctional r P.1) =
      fun P : ↥S ↦ g (fun i ↦ momentFunctional (hfun i) P.1) := by
    ext P; have hmem := hS P.2
    rw [sharpeRatioFunctional_eq_of_pos r hmem.2,
      ← momentFunctional_id_eq_meanFunctional P.1,
      varianceFunctional_eq_momentFunctional_sub_sq hmem.1]
    rfl
  rw [heq]
  refine measurable_comp_momentFunctional (h := hfun) (g := g) ?_ ?_ (by fun_prop)
  · intro i; fin_cases i <;> first | exact measurable_id | exact measurable_id.pow_const _
  · intro i; fin_cases i
    · exact fun _ hP ↦ mem_momentProbaSet_id_of_pow (by norm_num) (hS hP).1
    · exact fun _ hP ↦ (hS hP).1

section GaussianWitness

/-- Every real Gaussian law belongs to `momentProbaSet (fun y : ℝ ↦ y ^ k)` for all `k : ℕ`. -/
theorem mem_momentProbaSet_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    (gaussianReal μ v).toProbabilityMeasure ∈ momentProbaSet (fun y : ℝ ↦ y ^ k) := by
  rw [mem_momentProbaSet_iff, Measure.coe_toProbabilityMeasure]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) k (gaussianReal μ v) := memLp_id_gaussianReal k
    refine (hmem.integrable_norm_pow hk).mono'
      (measurable_id.pow_const k).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simp [Real.norm_eq_abs]

/-- The variance functional at `gaussianReal μ v` equals `v`. -/
theorem varianceFunctional_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    varianceFunctional (gaussianReal μ v).toProbabilityMeasure = (v : ℝ) := by
  rw [varianceFunctional_apply, meanFunctional_apply, Measure.coe_toProbabilityMeasure,
    integral_id_gaussianReal]
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v 1

/-- The skewness functional at `gaussianReal μ v` (`0 < v`) equals `0`. -/
theorem skewnessFunctional_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    skewnessFunctional (gaussianReal μ v).toProbabilityMeasure = 0 := by
  have hvar : 0 < varianceFunctional (gaussianReal μ v).toProbabilityMeasure :=
    (varianceFunctional_gaussianReal μ v).symm ▸ NNReal.coe_pos.mpr hv
  rw [skewnessFunctional_eq_of_pos hvar, meanFunctional_apply, Measure.coe_toProbabilityMeasure]
  have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ v 1
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, Nat.reduceMul, Nat.reduceAdd] at hcm
  rw [hcm, zero_div]

/-- The kurtosis functional at `gaussianReal μ v` (`0 < v`) equals `3`. -/
theorem kurtosisFunctional_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    kurtosisFunctional (gaussianReal μ v).toProbabilityMeasure = 3 := by
  have hvar : 0 < varianceFunctional (gaussianReal μ v).toProbabilityMeasure :=
    (varianceFunctional_gaussianReal μ v).symm ▸ NNReal.coe_pos.mpr hv
  rw [kurtosisFunctional_eq_of_pos hvar, varianceFunctional_gaussianReal, meanFunctional_apply,
    Measure.coe_toProbabilityMeasure, integral_id_gaussianReal,
    TauCeti.Probability.integral_sub_pow_four_gaussianReal]
  field_simp [(NNReal.coe_pos.mpr hv).ne']

/-- The Sharpe ratio functional at `gaussianReal μ v` (`0 < v`) equals `(μ - r) / √v`. -/
theorem sharpeRatioFunctional_gaussianReal (r μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    sharpeRatioFunctional r (gaussianReal μ v).toProbabilityMeasure =
      (μ - r) / Real.sqrt (v : ℝ) := by
  have hvar : 0 < varianceFunctional (gaussianReal μ v).toProbabilityMeasure :=
    (varianceFunctional_gaussianReal μ v).symm ▸ NNReal.coe_pos.mpr hv
  rw [sharpeRatioFunctional_eq_of_pos r hvar, varianceFunctional_gaussianReal,
    meanFunctional_apply, Measure.coe_toProbabilityMeasure, integral_id_gaussianReal]

/-- Non-degenerate Gaussian witness for all higher-moment functionals at `gaussianReal 0 1`. -/
theorem gaussianReal_zero_one_moment_witness :
    let P : ProbabilityMeasure ℝ := (gaussianReal 0 1).toProbabilityMeasure
    P ∈ momentProbaSet (fun y : ℝ ↦ y ^ 4) ∧ 0 < varianceFunctional P ∧
      varianceFunctional P = 1 ∧ skewnessFunctional P = 0 ∧
      kurtosisFunctional P = 3 ∧ sharpeRatioFunctional (-1) P = 1 :=
  ⟨mem_momentProbaSet_pow_gaussianReal 0 1 4,
    by rw [varianceFunctional_gaussianReal]; norm_num,
    by rw [varianceFunctional_gaussianReal]; norm_num,
    skewnessFunctional_gaussianReal 0 one_pos, kurtosisFunctional_gaussianReal 0 one_pos,
    by rw [sharpeRatioFunctional_gaussianReal (-1) 0 one_pos]; norm_num⟩

end GaussianWitness

end HigherMoments

/-! ### Section 2: Quantiles (`\label{ex:quantiles}`) -/

section Quantiles

/-- Trace-Giry measurability of the extended-real lower quantile `erealLowerQuantile · α` on any
subfamily `S : Set (ProbabilityMeasure ℝ)` for every level `α : ℝ`. -/
@[fun_prop]
theorem measurable_erealLowerQuantile_subtype (S : Set (ProbabilityMeasure ℝ)) (α : ℝ) :
    Measurable (fun P : ↥S ↦ erealLowerQuantile (P.1 : Measure ℝ) α) :=
  (measurable_erealLowerQuantile α).comp measurable_subtype_coe

/-- Trace-Giry measurability of the extended-real upper quantile `erealVaR · α` on any subfamily
`S : Set (ProbabilityMeasure ℝ)` for every level `α : ℝ`. -/
@[fun_prop]
theorem measurable_erealVaR_subtype (S : Set (ProbabilityMeasure ℝ)) (α : ℝ) :
    Measurable (fun P : ↥S ↦ erealVaR (P.1 : Measure ℝ) α) :=
  (measurable_erealVaR α).comp measurable_subtype_coe

/-- Explicit preimage identity from `\label{ex:quantiles}`: for `0 < α` and `p : ℝ`,
`{P : ↥S | (p : EReal) < q_α⁻(P)} = {P : ↥S | evalProba (Set.Iic p) P.1 < α}`. -/
theorem preimage_Ioi_erealLowerQuantile_eq (S : Set (ProbabilityMeasure ℝ))
    {α : ℝ} (hα : 0 < α) (p : ℝ) :
    {P : ↥S | (p : EReal) < erealLowerQuantile (P.1 : Measure ℝ) α} =
      {P : ↥S | evalProba (Set.Iic p) P.1 < α} := by
  ext P
  simp only [Set.mem_ofPred_eq, evalProba_apply]
  exact coe_lt_erealLowerQuantile_iff_measureReal (P.1 : Measure ℝ) hα

/-- Explicit preimage identity for `erealVaR`: for `α < 1` and `p : ℝ`,
`{P : ↥S | (p : EReal) ≤ q_α⁺(P)} = {P : ↥S | evalProba (Set.Iio p) P.1 ≤ α}`. -/
theorem preimage_Ici_erealVaR_eq (S : Set (ProbabilityMeasure ℝ))
    {α : ℝ} (hα : α < 1) (p : ℝ) :
    {P : ↥S | (p : EReal) ≤ erealVaR (P.1 : Measure ℝ) α} =
      {P : ↥S | evalProba (Set.Iio p) P.1 ≤ α} := by
  ext P
  simp only [Set.mem_ofPred_eq, evalProba_apply]
  exact coe_le_erealVaR_iff (P.1 : Measure ℝ) hα

/-- Endpoint bridges at `α = 0` and `α = 1` for `erealLowerQuantile` and `erealVaR` on
`ProbabilityMeasure ℝ`. -/
theorem erealQuantile_endpoints (P : ProbabilityMeasure ℝ) :
    erealLowerQuantile (P : Measure ℝ) 0 = ⊥ ∧
      erealVaR (P : Measure ℝ) 0 = ⨅ x : (P : Measure ℝ).support, (x.1 : EReal) ∧
      erealLowerQuantile (P : Measure ℝ) 1 = essSup (fun x : ℝ ↦ (x : EReal)) (P : Measure ℝ) ∧
      erealLowerQuantile (P : Measure ℝ) 1 =
        ⨆ x : (P : Measure ℝ).support, (x.1 : EReal) ∧
      erealVaR (P : Measure ℝ) 1 = ⊤ :=
  ⟨erealLowerQuantile_zero (P : Measure ℝ),
    erealVaR_zero_eq_iInf_support (P : Measure ℝ),
    erealLowerQuantile_one_eq_essSup (P : Measure ℝ),
    erealLowerQuantile_one_eq_iSup_support (P : Measure ℝ),
    erealVaR_of_one_le (P : Measure ℝ) le_rfl⟩

/-- Real-valued lower quantile / Value-at-Risk functional on `ProbabilityMeasure ℝ` at level `α`.
For interior levels `α ∈ (0, 1)`, this is finite and equals the unique real quantile
`ProbabilityTheory.valueAtRisk (P : Measure ℝ) α = (P : Measure ℝ).quantile α`. -/
noncomputable def valueAtRiskFunctional (α : ℝ) (P : ProbabilityMeasure ℝ) : ℝ :=
  valueAtRisk (P : Measure ℝ) α

/-- Definitional unfolding of `MeasureTheory.valueAtRiskFunctional`. -/
theorem valueAtRiskFunctional_def (α : ℝ) :
    valueAtRiskFunctional α = fun P : ProbabilityMeasure ℝ ↦ valueAtRisk (P : Measure ℝ) α :=
  rfl

/-- Evaluation formula for `MeasureTheory.valueAtRiskFunctional`. -/
@[simp, grind =]
theorem valueAtRiskFunctional_apply (α : ℝ) (P : ProbabilityMeasure ℝ) :
    valueAtRiskFunctional α P = valueAtRisk (P : Measure ℝ) α :=
  rfl

/-- `MeasureTheory.valueAtRiskFunctional` equals `(P : Measure ℝ).quantile α`. -/
theorem valueAtRiskFunctional_eq_quantile (α : ℝ) (P : ProbabilityMeasure ℝ) :
    valueAtRiskFunctional α P = (P : Measure ℝ).quantile α :=
  valueAtRisk_apply (P : Measure ℝ) α

/-- For every level `α : ℝ`, `valueAtRiskFunctional α P` equals
`(erealLowerQuantile (P : Measure ℝ) α).toReal`. -/
theorem valueAtRiskFunctional_eq_toReal_erealLowerQuantile (α : ℝ) (P : ProbabilityMeasure ℝ) :
    valueAtRiskFunctional α P = (erealLowerQuantile (P : Measure ℝ) α).toReal := by
  rw [valueAtRiskFunctional_eq_quantile]
  rcases le_or_gt α 0 with h0 | h0
  · rw [Measure.quantile_of_nonpos _ h0, erealLowerQuantile_of_nonpos _ h0, EReal.toReal_bot]
  · rcases lt_trichotomy α 1 with h1 | rfl | h1
    · rw [erealLowerQuantile_eq_quantile _ h0 h1, EReal.toReal_coe]
    · by_cases hne : {x : ℝ | 1 ≤ cdf (P : Measure ℝ) x}.Nonempty
      · have hbdd := Measure.bddBelow_setOf_le_cdf (P : Measure ℝ) zero_lt_one
        have hle : erealLowerQuantile (P : Measure ℝ) 1 ≤ ((P : Measure ℝ).quantile 1 : EReal) := by
          rw [erealLowerQuantile_le_coe_iff _ zero_lt_one]
          have hlim : Tendsto (fun n : ℕ ↦
              cdf (P : Measure ℝ) ((P : Measure ℝ).quantile 1 + 1 / ((n : ℝ) + 1)))
              atTop (𝓝 (cdf (P : Measure ℝ) ((P : Measure ℝ).quantile 1))) := by
            refine ((cdf (P : Measure ℝ)).right_continuous _).tendsto.comp
              (tendsto_nhdsWithin_iff.mpr ⟨?_,
                Eventually.of_forall fun _ ↦ le_add_of_nonneg_right (by positivity)⟩)
            simpa only [add_zero] using (tendsto_const_nhds (x := (P : Measure ℝ).quantile 1)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
          have hlt : sInf {x : ℝ | 1 ≤ cdf (P : Measure ℝ) x} <
              (P : Measure ℝ).quantile 1 + 1 / ((n : ℝ) + 1) :=
            (Measure.quantile_def (P : Measure ℝ) 1) ▸ lt_add_of_pos_right _ (by positivity)
          obtain ⟨y, hy, hyq⟩ := exists_lt_of_csInf_lt hne hlt
          exact hy.trans (monotone_cdf _ hyq.le)
        have hge : ((P : Measure ℝ).quantile 1 : EReal) ≤ erealLowerQuantile (P : Measure ℝ) 1 := by
          rw [erealLowerQuantile_of_pos _ zero_lt_one]
          refine le_sInf ?_
          rintro _ ⟨x, hx, rfl⟩
          exact EReal.coe_le_coe_iff.mpr (Measure.quantile_def (P : Measure ℝ) 1 ▸ csInf_le hbdd hx)
        rw [le_antisymm hle hge, EReal.toReal_coe]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [Measure.quantile_def, erealLowerQuantile_of_pos _ zero_lt_one, hne,
          Real.sInf_empty, Set.image_empty, sInf_empty, EReal.toReal_top]
    · rw [Measure.quantile_of_one_lt _ h1, erealLowerQuantile_of_one_lt _ h1, EReal.toReal_top]

/-- At interior levels `α ∈ (0, 1)`, `erealLowerQuantile` is the coercion of
`valueAtRiskFunctional α P`. -/
theorem coe_valueAtRiskFunctional_eq_erealLowerQuantile {α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (P : ProbabilityMeasure ℝ) :
    (valueAtRiskFunctional α P : EReal) = erealLowerQuantile (P : Measure ℝ) α := by
  rw [valueAtRiskFunctional_eq_quantile, erealLowerQuantile_eq_quantile _ h0 h1]

/-- Giry measurability of `MeasureTheory.valueAtRiskFunctional α` on `ProbabilityMeasure ℝ` for
every level `α : ℝ`. -/
@[fun_prop]
theorem measurable_valueAtRiskFunctional (α : ℝ) :
    Measurable (valueAtRiskFunctional α) := by
  have heq : valueAtRiskFunctional α =
      fun P : ProbabilityMeasure ℝ ↦ (erealLowerQuantile (P : Measure ℝ) α).toReal :=
    funext (valueAtRiskFunctional_eq_toReal_erealLowerQuantile α)
  rw [heq]
  exact measurable_ereal_toReal.comp (measurable_erealLowerQuantile α)

/-- Trace-Giry measurability of `MeasureTheory.valueAtRiskFunctional α` on any subfamily
`S : Set (ProbabilityMeasure ℝ)`. -/
@[fun_prop]
theorem measurable_valueAtRiskFunctional_subtype (S : Set (ProbabilityMeasure ℝ)) (α : ℝ) :
    Measurable (fun P : ↥S ↦ valueAtRiskFunctional α P.1) :=
  (measurable_valueAtRiskFunctional α).comp measurable_subtype_coe

/-- For every interior level `α ∈ (0, 1)` and subfamily `S : Set (ProbabilityMeasure ℝ)`, the
closed quantile interval multifunction `P ↦ quantileInterval (P.1 : Measure ℝ) α` is Effros
measurable for the trace Giry $\sigma$-algebra on `↥S`. -/
theorem isEffrosMeasurable_quantileInterval_subtype (S : Set (ProbabilityMeasure ℝ))
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsEffrosMeasurable (fun P : ↥S ↦ quantileInterval (P.1 : Measure ℝ) α) :=
  isEffrosMeasurable_quantileInterval_of_measurable measurable_subtype_coe h0 h1

end Quantiles

section QuantileIdealForecast

/-- Ideal forecast measurability for `erealLowerQuantile`: if `κ` is a regular conditional
probability of `Y` given `mF`, then `ω ↦ erealLowerQuantile (κ ω) α` is `mF`-measurable. -/
theorem idealForecast_erealLowerQuantile_measurable_of_regularCondProb
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {κ : @Kernel Ω ℝ mF _}
    (hκ : IsRegularCondProb mΩ mF P Y κ) (α : ℝ) :
    Measurable[mF] (fun ω ↦ erealLowerQuantile (κ ω) α) := by
  let _ : IsMarkovKernel κ := hκ.1
  simpa only [Kernel.probabilityMeasure_toMeasure] using
    idealForecast_measurable_of_regularCondProb hκ (fun _ ↦ Set.mem_univ _)
      (measurable_erealLowerQuantile_subtype Set.univ α)

/-- Ideal forecast measurability for `erealVaR`: if `κ` is a regular conditional probability of
`Y` given `mF`, then `ω ↦ erealVaR (κ ω) α` is `mF`-measurable. -/
theorem idealForecast_erealVaR_measurable_of_regularCondProb
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {κ : @Kernel Ω ℝ mF _}
    (hκ : IsRegularCondProb mΩ mF P Y κ) (α : ℝ) :
    Measurable[mF] (fun ω ↦ erealVaR (κ ω) α) := by
  let _ : IsMarkovKernel κ := hκ.1
  simpa only [Kernel.probabilityMeasure_toMeasure] using
    idealForecast_measurable_of_regularCondProb hκ (fun _ ↦ Set.mem_univ _)
      (measurable_erealVaR_subtype Set.univ α)

/-- Ideal forecast measurability for `valueAtRiskFunctional`: if `κ` is a regular conditional
probability of `Y` given `mF`, then `ω ↦ valueAtRiskFunctional α (κ.probabilityMeasure ω)` is
`mF`-measurable. -/
theorem idealForecast_valueAtRiskFunctional_measurable_of_regularCondProb
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {κ : @Kernel Ω ℝ mF _}
    (hκ : IsRegularCondProb mΩ mF P Y κ) (α : ℝ) :
    Measurable[mF]
      (fun ω ↦ valueAtRiskFunctional α (@Kernel.probabilityMeasure Ω ℝ _ mF κ hκ.1 ω)) :=
  idealForecast_measurable_of_regularCondProb hκ (fun _ ↦ Set.mem_univ _)
    (measurable_valueAtRiskFunctional_subtype Set.univ α)

/-- For any regular conditional probability `κ` of `Y` given `mF` and interior level `α ∈ (0, 1)`,
the ideal quantile interval multifunction `ω ↦ quantileInterval (κ ω) α` is Effros measurable
for `mF` and admits an everywhere `mF`-measurable selection. -/
theorem exists_idealForecast_measurableSelection_quantileInterval
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {κ : @Kernel Ω ℝ mF _}
    (hκ : IsRegularCondProb mΩ mF P Y κ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    @IsEffrosMeasurable Ω ℝ mF _ (fun ω ↦ quantileInterval (κ ω) α) ∧
      ∃ φ : Ω → ℝ, @IsEverywhereMeasurableSelection Ω ℝ mF Real.measurableSpace
        (fun ω ↦ quantileInterval (κ ω) α) φ := by
  let _ : MeasurableSpace Ω := mF; let _ : IsMarkovKernel κ := hκ.1
  exact ⟨isEffrosMeasurable_quantileInterval_kernel κ h0 h1,
    exists_everywhereMeasurableSelection_quantileInterval_kernel κ h0 h1⟩

/-- Specialization of
`ProbabilityTheory.exists_idealForecast_measurableSelection_quantileInterval` to the canonical
regular conditional distribution `ProbabilityTheory.condDistrib` on a finite-measure space. -/
theorem exists_idealForecast_measurableSelection_quantileInterval_condDistrib
    {Ω : Type*} {mF : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hmF : mF ≤ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    let κ := @condDistrib Ω Ω ℝ _ _ _ mΩ mF Y id P _
    @IsEffrosMeasurable Ω ℝ mF _ (fun ω ↦ quantileInterval (κ ω) α) ∧
      ∃ φ : Ω → ℝ, @IsEverywhereMeasurableSelection Ω ℝ mF Real.measurableSpace
        (fun ω ↦ quantileInterval (κ ω) α) φ :=
  exists_idealForecast_measurableSelection_quantileInterval
    (isRegularCondProb_condDistrib hmF P hY) h0 h1

end QuantileIdealForecast

end Papers.arxiv_2203_08635
