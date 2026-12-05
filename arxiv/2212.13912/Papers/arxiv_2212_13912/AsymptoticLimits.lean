module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sarah Boufelja Y., Anthony Quinn, Martin Corless, Robert Shorten,
"Fully Probabilistic Design for Optimal Transport", arXiv:2212.13912 (v1),
https://arxiv.org/abs/2212.13912. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2212_13912.OptimalTransport
public import Papers.arxiv_2212_13912.FullyProbabilisticDesign
public import Papers.arxiv_2212_13912.MainTheorem
public import Papers.arxiv_2212_13912.StrongConvexity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Ultrafilter
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Entropic.ZeroTemperature

/-!
# High- and Zero-Temperature Asymptotics of FPD–OT

Formalization of Remark 1 of Boufelja Y., Quinn, Corless, and Shorten,
*Fully Probabilistic Design for Optimal Transport* (`arXiv:2212.13912v1`), analyzing both
asymptotic regimes of the FPD–OT regularization parameter `ε`:

1. **High-temperature limit (`ε → ∞`)**: the normalizing constant `gibbsNormConst φ c ε → 1`, the
   extended Gibbs ideal design `extendedGibbsMeasure φ c ε` converges to the reference measure `φ`
   in total variation (`etvDist` and `tvDist`), the FPD objective and constrained infimum converge
   to those of `fpdObj φ`, and FPD–OT minimizers over any convex constraint set `K` converge in
   total variation (`etvDist` and `tvDist`) to the reference FPD minimizer `π⁰_{FPD, φ}` via
   quadratic growth.
2. **Zero-temperature limit (`ε → 0⁺`)**: the reference-regularised OT objective `regOTObj c ε φ π`
   converges to `kantorovichObj c π` whenever `klDiv π φ < ∞`, the constrained regularised value
   over any constraint set `K` decreases to the finite-KL Kantorovich infimum (matching
   `TauCeti.transportCost` on compact pseudometric spaces), weak limits and weak cluster points of
   FPD–OT minimizers on compact metric spaces or finite discrete spaces recover Kantorovich optimal
   transport plans (with unconditional weak convergence when the Kantorovich minimizer is unique),
   and a concrete `Bool × Bool` realization witnesses both `ε → ∞` and `ε → 0⁺` convergence.

## Main declarations

- **High-temperature regime (`ε → ∞`)**:
  `Papers.arxiv_2212_13912.tendsto_gibbsNormConst_atTop`,
  `Papers.arxiv_2212_13912.tendsto_densityGibbsNormConst_atTop`,
  `Papers.arxiv_2212_13912.tendsto_extendedGibbsDensity_atTop`,
  `Papers.arxiv_2212_13912.tendsto_etvDist_extendedGibbsMeasure_atTop`,
  `Papers.arxiv_2212_13912.tendsto_tvDist_extendedGibbsMeasure_atTop`,
  `Papers.arxiv_2212_13912.tendsto_fpdObj_extendedGibbsMeasure_atTop`,
  `Papers.arxiv_2212_13912.tendsto_iInf_fpdObj_extendedGibbsMeasure_atTop`,
  `Papers.arxiv_2212_13912.tendsto_etvDist_fpdMinimizer_extendedGibbsMeasure_atTop`,
  `Papers.arxiv_2212_13912.tendsto_tvDist_fpdMinimizer_extendedGibbsMeasure_atTop`.
- **Zero-temperature regime (`ε → 0⁺`)**:
  `Papers.arxiv_2212_13912.tendsto_regOTObj_nhdsGT_zero`,
  `Papers.arxiv_2212_13912.iInf_regOTObj_pos`,
  `Papers.arxiv_2212_13912.tendsto_iInf_regOTObj_nhdsGT_zero`,
  `Papers.arxiv_2212_13912.tendsto_iInf_regOTObj_prod_transportCost_of_continuous`,
  `Papers.arxiv_2212_13912.mem_kantorovichMinimizerSet_of_tendsto_fpdMinimizer_of_continuous`,
  `Papers.arxiv_2212_13912.exists_clusterPt_kantorovichMinimizerSet_of_compactSpace`,
  `Papers.arxiv_2212_13912.tendsto_fpdMinimizer_of_unique_kantorovichMinimizer_of_compactSpace`,
  `Papers.arxiv_2212_13912.mem_kantorovichMinimizerSet_of_tendsto_fpdMinimizer_finite`,
  `Papers.arxiv_2212_13912.exists_clusterPt_kantorovichMinimizerSet_finite`,
  `Papers.arxiv_2212_13912.tendsto_fpdMinimizer_of_unique_kantorovichMinimizer_finite`.
- **Concrete `Bool × Bool` asymptotic witness**:
  `Papers.arxiv_2212_13912.exists_bool_asymptotic_fpdOT_limits`.

## Source correspondence

- `Fully_Probabilistic_Design_for_Optimal_Transport.tex`,
  Section 4.1, Remark 1 (lines 322–326, `arXiv:2212.13912v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13912

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### High-Temperature Asymptotics (`ε → ∞`) -/

private lemma fpdObj_extendedGibbsMeasure_add_neg_log_eq {Ω : Type*} [MeasurableSpace Ω]
    {φ π : Measure Ω} [IsProbabilityMeasure φ] [IsProbabilityMeasure π]
    {c : Ω → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdObj (extendedGibbsMeasure φ c ε) π +
        ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) =
      ∫⁻ z, ENNReal.ofReal (c z / ε) ∂π + fpdObj φ π := by
  have htilted := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := π) (ν := φ)
    (f := fun z ↦ c z / ε) (hc_meas.div_const ε).aemeasurable
    (ae_of_all _ fun z ↦ div_nonneg (hc z) hε.le)
  rw [fpdObj_def, fpdObj_def, extendedGibbsMeasure_def, gibbsNormConst_def]
  simpa [gibbsKernel_def] using htilted

private lemma tendsto_exp_neg_div_atTop (a : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-(a / ε))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun ε : ℝ ↦ -(a / ε)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ))).neg
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp h0

/-- As `ε → ∞`, the normalizing constant `gibbsNormConst φ c ε = ∫ exp(-c/ε) dφ` of a probability
measure `φ` and measurable nonnegative cost `c` converges to `1`. -/
theorem tendsto_gibbsNormConst_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {c : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) :
    Tendsto (fun ε : ℝ ↦ gibbsNormConst φ c ε) atTop (𝓝 1) := by
  have h1 : (1 : ℝ) = ∫ _, (1 : ℝ) ∂φ := by simp
  rw [h1]
  simp_rw [gibbsNormConst_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
    (integrable_const 1) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε _
    rw [gibbsKernel_def]
    exact (hc_meas.div_const ε).neg.exp.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    exact ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (gibbsKernel_pos c ε z).le]
      exact gibbsKernel_le_one (hc z) hε
  · refine ae_of_all _ fun z ↦ ?_
    simp_rw [gibbsKernel_apply]
    exact tendsto_exp_neg_div_atTop (c z)

/-- Density-level counterpart: `densityGibbsNormConst lam c φ ε → 1` as `ε → ∞` for any
probability density `φ`. -/
theorem tendsto_densityGibbsNormConst_atTop {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} {c φ : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂lam = 1) :
    Tendsto (fun ε : ℝ ↦ densityGibbsNormConst lam c φ ε) atTop (𝓝 1) := by
  have hφ_prob : InformationTheory.IsProbDensity lam φ := by
    rw [InformationTheory.isProbDensity_iff]
    exact ⟨hφ_meas.aemeasurable, ae_of_all _ hφ0, integrable_of_integral_eq_one hφ1, hφ1⟩
  have : IsProbabilityMeasure (lam.withDensity fun z ↦ ENNReal.ofReal (φ z)) :=
    hφ_prob.isProbabilityMeasure_withDensity
  simp_rw [← gibbsNormConst_withDensity_eq hφ_meas hφ0]
  exact tendsto_gibbsNormConst_atTop hc_meas hc

/-- Pointwise convergence `extendedGibbsDensity lam c φ ε z → φ z` as `ε → ∞` for any probability
density `φ`. -/
theorem tendsto_extendedGibbsDensity_atTop {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} {c φ : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂lam = 1) (z : Ω) :
    Tendsto (fun ε : ℝ ↦ extendedGibbsDensity lam c φ ε z) atTop (𝓝 (φ z)) := by
  simp_rw [extendedGibbsDensity_apply, gibbsKernel_apply]
  have hexp := tendsto_exp_neg_div_atTop (c z)
  have hZ := tendsto_densityGibbsNormConst_atTop hc_meas hc hφ_meas hφ0 hφ1
  simpa using hexp.mul (tendsto_const_nhds.div hZ one_ne_zero)

private lemma tendsto_neg_log_gibbsNormConst_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {c : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) atTop (𝓝 0) := by
  have hZ := tendsto_gibbsNormConst_atTop (φ := φ) hc_meas hc
  have hlog : Tendsto (fun ε : ℝ ↦ -Real.log (gibbsNormConst φ c ε)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hZ |>.neg
  simpa using ENNReal.tendsto_ofReal hlog

/-- **High-temperature convergence of the ideal design in `etvDist`**: as `ε → ∞`, the extended
Gibbs measure `extendedGibbsMeasure φ c ε` converges to the reference probability measure `φ` in
extended total variation distance. -/
theorem tendsto_etvDist_extendedGibbsMeasure_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {c : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) :
    Tendsto (fun ε : ℝ ↦ etvDist (extendedGibbsMeasure φ c ε) φ) atTop (𝓝 0) := by
  have hbound : ∀ᶠ ε : ℝ in atTop,
      etvDist (extendedGibbsMeasure φ c ε) φ ≤
        (2 * ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) ^ (2 : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    have hG : IsProbabilityMeasure (extendedGibbsMeasure φ c ε) :=
      isProbabilityMeasure_extendedGibbsMeasure (φ := φ) hc_meas hc hε
    have hint_exp : Integrable (fun z ↦ Real.exp (-(c z / ε))) φ := by
      rw [← gibbsKernel_def]
      exact integrable_gibbsKernel (φ := φ) hc_meas hc hε
    have hGφ : extendedGibbsMeasure φ c ε ≪ φ := extendedGibbsMeasure_absolutelyContinuous φ c ε
    have hllr : MeasureTheory.llr (extendedGibbsMeasure φ c ε) φ =ᵐ[extendedGibbsMeasure φ c ε]
        fun z ↦ -(c z / ε) - Real.log (gibbsNormConst φ c ε) := by
      have h1 : MeasureTheory.llr (extendedGibbsMeasure φ c ε) φ =ᵐ[φ]
          fun z ↦ -(c z / ε) - Real.log (gibbsNormConst φ c ε) + MeasureTheory.llr φ φ z := by
        rw [extendedGibbsMeasure_def, gibbsNormConst_def]
        simpa [gibbsKernel_def] using MeasureTheory.llr_tilted_left Measure.AbsolutelyContinuous.rfl
          hint_exp (hc_meas.div_const ε).neg.aemeasurable
      filter_upwards [hGφ.ae_le h1, hGφ.ae_le (MeasureTheory.llr_self φ)] with z hz1 hz2
      simp [hz1, hz2]
    have hbound_llr : ∀ᵐ z ∂extendedGibbsMeasure φ c ε,
        MeasureTheory.llr (extendedGibbsMeasure φ c ε) φ z ≤
          -Real.log (gibbsNormConst φ c ε) := by
      filter_upwards [hllr] with z hz
      rw [hz]
      have : 0 ≤ c z / ε := div_nonneg (hc z) hε.le
      linarith
    have hint_llr : Integrable (MeasureTheory.llr (extendedGibbsMeasure φ c ε) φ)
        (extendedGibbsMeasure φ c ε) :=
      TauCeti.integrable_llr_of_ae_le hGφ (integrable_const _) hbound_llr
    have hkl : InformationTheory.klDiv (extendedGibbsMeasure φ c ε) φ ≤
        ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) := by
      rw [InformationTheory.klDiv_of_ac_of_integrable hGφ hint_llr, probReal_univ, probReal_univ,
        add_sub_cancel_right]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (integral_mono_ae hint_llr (integrable_const _) hbound_llr).trans_eq ?_
      simp
    have hpinsker : etvDist (extendedGibbsMeasure φ c ε) φ ^ 2 ≤
        2 * ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) :=
      TauCeti.etvDist_sq_le_two_mul_klDiv.trans (by gcongr)
    rw [ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    exact hpinsker
  have hlim : Tendsto
      (fun ε : ℝ ↦ (2 * ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) ^ (2 : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun ε : ℝ ↦ 2 * ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (tendsto_neg_log_gibbsNormConst_atTop (φ := φ) hc_meas hc) (Or.inr ENNReal.ofNat_ne_top)
    have hrpow := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0 |>.comp hmul
    simpa [Function.comp_def] using hrpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- Real-valued total variation convergence `tvDist (extendedGibbsMeasure φ c ε) φ → 0` as
`ε → ∞`. -/
theorem tendsto_tvDist_extendedGibbsMeasure_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {c : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) :
    Tendsto (fun ε : ℝ ↦ tvDist (extendedGibbsMeasure φ c ε) φ) atTop (𝓝 0) := by
  have hetv := tendsto_etvDist_extendedGibbsMeasure_atTop (φ := φ) hc_meas hc
  have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hetv
  simpa [tvDist, Function.comp_def] using htoReal

/-- **High-temperature pointwise FPD objective convergence**: for any probability measure `π` with
finite transport cost `∫⁻ ofReal(c) dπ < ∞`, `fpdObj (extendedGibbsMeasure φ c ε) π → fpdObj φ π`
as `ε → ∞`. -/
theorem tendsto_fpdObj_extendedGibbsMeasure_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ π : Measure Ω} [IsProbabilityMeasure φ] [IsProbabilityMeasure π] {c : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    (hc_int : ∫⁻ z, ENNReal.ofReal (c z) ∂π ≠ ⊤) :
    Tendsto (fun ε : ℝ ↦ fpdObj (extendedGibbsMeasure φ c ε) π) atTop (𝓝 (fpdObj φ π)) := by
  have hcost_lim : Tendsto (fun ε : ℝ ↦ ∫⁻ z, ENNReal.ofReal (c z / ε) ∂π) atTop (𝓝 0) := by
    have heq : ∀ᶠ ε : ℝ in atTop,
        ∫⁻ z, ENNReal.ofReal (c z / ε) ∂π =
          ENNReal.ofReal ε⁻¹ * ∫⁻ z, ENNReal.ofReal (c z) ∂π := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
      rw [← lintegral_const_mul _ hc_meas.ennreal_ofReal]
      refine lintegral_congr fun z ↦ ?_
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hε.le)]
    have hinv : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_inv_atTop_zero
    have hmul : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε⁻¹ * ∫⁻ z, ENNReal.ofReal (c z) ∂π)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hinv (Or.inr hc_int)
    exact hmul.congr' (heq.mono fun _ h ↦ h.symm)
  have hZ_lim := tendsto_neg_log_gibbsNormConst_atTop (φ := φ) hc_meas hc
  by_cases hkl : fpdObj φ π = ⊤
  · rw [hkl]
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    have htilted := fpdObj_extendedGibbsMeasure_add_neg_log_eq (φ := φ) (π := π) hc_meas hc hε
    rw [hkl, add_top] at htilted
    rcases ENNReal.add_eq_top.1 htilted with htop | hZtop
    · exact htop.symm
    · exact absurd hZtop ENNReal.ofReal_ne_top
  · have hsum : Tendsto
        (fun ε : ℝ ↦ (∫⁻ z, ENNReal.ofReal (c z / ε) ∂π + fpdObj φ π) -
          ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)))
        atTop (𝓝 (fpdObj φ π)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ∫⁻ z, ENNReal.ofReal (c z / ε) ∂π + fpdObj φ π)
          atTop (𝓝 (0 + fpdObj φ π)) :=
        hcost_lim.add tendsto_const_nhds
      rw [zero_add] at h1
      have hsub := ENNReal.Tendsto.sub h1 hZ_lim (Or.inr ENNReal.zero_ne_top)
      simpa using hsub
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    have htilted := fpdObj_extendedGibbsMeasure_add_neg_log_eq (φ := φ) (π := π) hc_meas hc hε
    rw [← htilted, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]

/-- **High-temperature constrained infimum convergence**: when every `γ ∈ K` is a probability
measure and every finite-KL plan `γ ∈ K` has `∫⁻ ofReal(c) dγ < ∞`, the constrained FPD infimum
`⨅ π ∈ K, fpdObj (extendedGibbsMeasure φ c ε) π` converges to `⨅ π ∈ K, fpdObj φ π` as `ε → ∞`. -/
theorem tendsto_iInf_fpdObj_extendedGibbsMeasure_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {K : Set (Measure Ω)}
    (hK : ∀ γ ∈ K, IsProbabilityMeasure γ) {c : Ω → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    (hcK : ∀ γ ∈ K, fpdObj φ γ ≠ ⊤ → ∫⁻ z, ENNReal.ofReal (c z) ∂γ ≠ ⊤) :
    Tendsto (fun ε : ℝ ↦ ⨅ π ∈ K, fpdObj (extendedGibbsMeasure φ c ε) π)
      atTop (𝓝 (⨅ π ∈ K, fpdObj φ π)) := by
  set V := ⨅ π ∈ K, fpdObj φ π
  have hlower : ∀ ε : ℝ, 0 < ε →
      V - ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) ≤
        ⨅ π ∈ K, fpdObj (extendedGibbsMeasure φ c ε) π := by
    intro ε hε
    refine le_iInf₂ fun π hπ ↦ tsub_le_iff_right.2 ?_
    have := hK π hπ
    have htilted := fpdObj_extendedGibbsMeasure_add_neg_log_eq (φ := φ) (π := π) hc_meas hc hε
    exact (iInf₂_le π hπ).trans (le_add_self.trans_eq htilted.symm)
  by_cases hV : V = ⊤
  · rw [hV]
    refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun M ↦ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    have hl := hlower ε hε
    rw [hV, ENNReal.top_sub ENNReal.ofReal_ne_top] at hl
    exact ENNReal.coe_lt_top.trans_le hl
  · refine ENNReal.tendsto_nhds hV |>.2 fun δ hδ ↦ ?_
    have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
    obtain ⟨π₀, hπ₀K, hπ₀V⟩ : ∃ π₀ ∈ K, fpdObj φ π₀ < V + δ / 2 := by
      have hlt : V < V + δ / 2 := ENNReal.lt_add_right hV hδ2.ne'
      simpa only [V, iInf_lt_iff, exists_prop] using hlt
    have := hK π₀ hπ₀K
    have hπ₀_fin : fpdObj φ π₀ ≠ ⊤ := (hπ₀V.trans_le le_top).ne_top
    have hπ₀_lim := tendsto_fpdObj_extendedGibbsMeasure_atTop (φ := φ) (π := π₀)
      hc_meas hc (hcK π₀ hπ₀K hπ₀_fin)
    have hev_upper : ∀ᶠ ε : ℝ in atTop,
        fpdObj (extendedGibbsMeasure φ c ε) π₀ ≤ V + δ := by
      have hmem : Iic (fpdObj φ π₀ + δ / 2) ∈ 𝓝 (fpdObj φ π₀) :=
        Iic_mem_nhds (ENNReal.lt_add_right hπ₀_fin hδ2.ne')
      filter_upwards [hπ₀_lim.eventually hmem] with ε hε
      calc fpdObj (extendedGibbsMeasure φ c ε) π₀
          ≤ fpdObj φ π₀ + δ / 2 := hε
        _ ≤ (V + δ / 2) + δ / 2 := add_le_add hπ₀V.le le_rfl
        _ = V + (δ / 2 + δ / 2) := add_assoc _ _ _
        _ = V + δ := by rw [ENNReal.add_halves]
    have hev_Z : ∀ᶠ ε : ℝ in atTop,
        ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) ≤ δ :=
      (tendsto_neg_log_gibbsNormConst_atTop (φ := φ) hc_meas hc).eventually
        (Iic_mem_nhds hδ)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_upper, hev_Z] with ε hε hup hZ
    refine ⟨?_, (iInf₂_le π₀ hπ₀K).trans hup⟩
    exact (tsub_le_tsub_left hZ V).trans (hlower ε hε)

/-- **High-temperature minimizer convergence in `etvDist`**: over any convex set `K` of probability
measures, if `π₀ ∈ fpdMinimizerSet φ K` has finite objective and integrable cost, then every family
of FPD–OT minimizers `πs ε ∈ fpdMinimizerSet (extendedGibbsMeasure φ c ε) K` converges to `π₀` in
`etvDist` as `ε → ∞`. -/
theorem tendsto_etvDist_fpdMinimizer_extendedGibbsMeasure_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {K : Set (Measure Ω)}
    (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {c : Ω → ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    {π₀ : Measure Ω} (hπ₀ : π₀ ∈ fpdMinimizerSet φ K) (hfin₀ : fpdObj φ π₀ ≠ ⊤)
    (hc₀ : ∫⁻ z, ENNReal.ofReal (c z) ∂π₀ ≠ ⊤)
    {πs : ℝ → Measure Ω}
    (hπs : ∀ᶠ ε : ℝ in atTop, πs ε ∈ fpdMinimizerSet (extendedGibbsMeasure φ c ε) K) :
    Tendsto (fun ε : ℝ ↦ etvDist (πs ε) π₀) atTop (𝓝 0) := by
  have hπ₀K := (isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hπ₀)).1
  have := hK π₀ hπ₀K
  set B : ℝ → ℝ≥0∞ := fun ε ↦
    (2 * ((fpdObj (extendedGibbsMeasure φ c ε) π₀ +
      ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) - fpdObj φ π₀)) ^ (2 : ℝ)⁻¹
  have hbound : ∀ᶠ ε : ℝ in atTop, etvDist (πs ε) π₀ ≤ B ε := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hπs] with ε hε hπε
    have hπε' := isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hπε)
    have := hK (πs ε) hπε'.1
    have hqg := quadratic_growth_fpdObj_minimizer hconv hK hπ₀ hfin₀ hπε'.1
    have htilted := fpdObj_extendedGibbsMeasure_add_neg_log_eq (φ := φ) (π := πs ε) hc_meas hc hε
    have hub : fpdObj φ (πs ε) ≤ fpdObj (extendedGibbsMeasure φ c ε) π₀ +
        ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) := by
      calc fpdObj φ (πs ε)
          ≤ ∫⁻ z, ENNReal.ofReal (c z / ε) ∂(πs ε) + fpdObj φ (πs ε) := le_add_self
        _ = fpdObj (extendedGibbsMeasure φ c ε) (πs ε) +
              ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) := htilted.symm
        _ ≤ fpdObj (extendedGibbsMeasure φ c ε) π₀ +
              ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) :=
            add_le_add (hπε'.2 _ hπ₀K) le_rfl
    have hdiff : (2⁻¹ : ℝ≥0∞) * etvDist π₀ (πs ε) ^ 2 ≤
        (fpdObj (extendedGibbsMeasure φ c ε) π₀ +
          ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) - fpdObj φ π₀ :=
      ENNReal.le_sub_of_add_le_left hfin₀ (hqg.trans hub)
    have hsq : etvDist (πs ε) π₀ ^ 2 ≤
        2 * ((fpdObj (extendedGibbsMeasure φ c ε) π₀ +
          ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) - fpdObj φ π₀) := by
      rw [etvDist_comm]
      calc etvDist π₀ (πs ε) ^ 2
          = 2 * ((2⁻¹ : ℝ≥0∞) * etvDist π₀ (πs ε) ^ 2) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ _ := mul_le_mul_right hdiff 2
    rw [ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two]
    exact hsq
  have hBlim : Tendsto B atTop (𝓝 0) := by
    have h1 := tendsto_fpdObj_extendedGibbsMeasure_atTop (φ := φ) (π := π₀) hc_meas hc hc₀
    have h2 := tendsto_neg_log_gibbsNormConst_atTop (φ := φ) hc_meas hc
    have hadd : Tendsto
        (fun ε : ℝ ↦ fpdObj (extendedGibbsMeasure φ c ε) π₀ +
          ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)))
        atTop (𝓝 (fpdObj φ π₀)) := by
      simpa using h1.add h2
    have hsub : Tendsto
        (fun ε : ℝ ↦ (fpdObj (extendedGibbsMeasure φ c ε) π₀ +
          ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) - fpdObj φ π₀)
        atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.sub hadd tendsto_const_nhds (Or.inr hfin₀)
      simpa [tsub_self] using h
    have hmul : Tendsto
        (fun ε : ℝ ↦ 2 * ((fpdObj (extendedGibbsMeasure φ c ε) π₀ +
          ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε))) - fpdObj φ π₀))
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hsub (Or.inr ENNReal.ofNat_ne_top)
    have hrpow := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0 |>.comp hmul
    simpa [B, Function.comp_def] using hrpow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBlim
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- Real-valued total variation convergence `tvDist (πs ε) π₀ → 0` as `ε → ∞` for FPD–OT
minimizers. -/
theorem tendsto_tvDist_fpdMinimizer_extendedGibbsMeasure_atTop {Ω : Type*} [MeasurableSpace Ω]
    {φ : Measure Ω} [IsProbabilityMeasure φ] {K : Set (Measure Ω)}
    (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {c : Ω → ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    {π₀ : Measure Ω} (hπ₀ : π₀ ∈ fpdMinimizerSet φ K) (hfin₀ : fpdObj φ π₀ ≠ ⊤)
    (hc₀ : ∫⁻ z, ENNReal.ofReal (c z) ∂π₀ ≠ ⊤)
    {πs : ℝ → Measure Ω}
    (hπs : ∀ᶠ ε : ℝ in atTop, πs ε ∈ fpdMinimizerSet (extendedGibbsMeasure φ c ε) K) :
    Tendsto (fun ε : ℝ ↦ tvDist (πs ε) π₀) atTop (𝓝 0) := by
  have hetv := tendsto_etvDist_fpdMinimizer_extendedGibbsMeasure_atTop
    hconv hK hc_meas hc hπ₀ hfin₀ hc₀ hπs
  have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hetv
  simpa [tvDist, Function.comp_def] using htoReal

/-! ### Zero-Temperature Asymptotics (`ε → 0⁺`) -/

/-- **Zero-temperature pointwise convergence of the regularised OT objective**: for any candidate
plan `π` with `klDiv π φ < ∞`, `regOTObj c ε φ π → kantorovichObj c π` as `ε → 0⁺`. -/
theorem tendsto_regOTObj_nhdsGT_zero {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) {φ π : Measure (ΩS × ΩT)}
    (hkl : InformationTheory.klDiv π φ ≠ ⊤) :
    Tendsto (fun ε : ℝ≥0 ↦ regOTObj c ε φ π) (𝓝[>] 0) (𝓝 (kantorovichObj c π)) := by
  simp_rw [regOTObj_def, kantorovichObj_def]
  have hcoe : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) :=
    (ENNReal.tendsto_coe.2 tendsto_id).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞) * InformationTheory.klDiv π φ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hcoe (Or.inr hkl)
  simpa using tendsto_const_nhds.add hmul

/-- Over any constraint set `K`, the infimum over positive temperatures `ε > 0` of the
`φ`-regularised OT value equals the Kantorovich infimum restricted to plans with `klDiv π φ < ∞`. -/
theorem iInf_regOTObj_pos {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (φ : Measure (ΩS × ΩT)) (K : Set (Measure (ΩS × ΩT))) :
    ⨅ (ε : ℝ≥0) (_ : 0 < ε) (π ∈ K), regOTObj c ε φ π =
      ⨅ (π ∈ K) (_ : InformationTheory.klDiv π φ ≠ ⊤), kantorovichObj c π := by
  refine le_antisymm
    (le_iInf₂ fun π hπ ↦ le_iInf fun hkl ↦ ?_)
    (le_iInf₂ fun ε hε ↦ le_iInf₂ fun π hπ ↦ ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨ε, hε, hεδ⟩ := ENNReal.exists_nnreal_pos_mul_lt hkl (ENNReal.coe_ne_zero.2 hδ.ne')
    refine ((iInf₂_le ε hε).trans (iInf₂_le π hπ)).trans ?_
    rw [regOTObj_def, kantorovichObj_def]
    gcongr
  · rw [regOTObj_def]
    by_cases hkl : InformationTheory.klDiv π φ = ⊤
    · rw [hkl, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hε.ne'), add_top]
      exact le_top
    · rw [← kantorovichObj_def]
      exact ((iInf₂_le π hπ).trans (iInf_le _ hkl)).trans le_self_add

/-- **Zero-temperature constrained value convergence**: over any constraint set `K`, as `ε → 0⁺`
the regularised OT infimum converges to the finite-KL Kantorovich infimum
`⨅ (π ∈ K) (_ : klDiv π φ ≠ ⊤), kantorovichObj c π`. -/
theorem tendsto_iInf_regOTObj_nhdsGT_zero {ΩS ΩT : Type*}
    [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (φ : Measure (ΩS × ΩT)) (K : Set (Measure (ΩS × ΩT))) :
    Tendsto (fun ε : ℝ≥0 ↦ ⨅ π ∈ K, regOTObj c ε φ π) (𝓝[>] 0)
      (𝓝 (⨅ (π ∈ K) (_ : InformationTheory.klDiv π φ ≠ ⊤), kantorovichObj c π)) := by
  have hmono : Monotone fun ε : ℝ≥0 ↦ ⨅ π ∈ K, regOTObj c ε φ π := by
    intro ε₁ ε₂ hε
    refine iInf₂_mono fun π _ ↦ ?_
    rw [regOTObj_def, regOTObj_def]
    gcongr
  rw [← iInf_regOTObj_pos]
  simpa [sInf_image] using hmono.tendsto_nhdsGT 0

private lemma isKantorovichMinimizer_of_cluster_fpdMinimizers_klDiv_ne_top
    {ι ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {K : Set (Measure (ΩS × ΩT))} (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    (hklK : ∀ γ ∈ K, InformationTheory.klDiv γ φ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    {l : Filter ι} [l.NeBot] {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → Measure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l, πs i ∈ fpdMinimizerSet (extendedGibbsMeasure φ c (εs i)) K)
    {π : Measure (ΩS × ΩT)} (hπK : π ∈ K)
    (hlim : kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) π ≤
      liminf (fun i ↦ kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) (πs i)) l) :
    IsKantorovichMinimizer (fun z ↦ ENNReal.ofReal (c z)) K π := by
  rw [isKantorovichMinimizer_iff]
  refine ⟨hπK, fun σ hσ ↦ ?_⟩
  have hev_pos : ∀ᶠ i in l, 0 < εs i := hεs.eventually self_mem_nhdsWithin
  have hev_le : ∀ᶠ i in l,
      kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) (πs i) ≤
        regOTObj (fun z ↦ ENNReal.ofReal (c z)) (εs i) φ σ := by
    filter_upwards [hev_pos, hopt] with i hi hπi
    rw [fpdMinimizerSet_extendedGibbsMeasure_eq hK hc_meas hc hi, mem_regOTMinimizerSet_iff,
      isRegOTMinimizer_iff] at hπi
    calc kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) (πs i)
        ≤ regOTObj (fun z ↦ ENNReal.ofReal (c z)) (εs i) φ (πs i) := by
          rw [kantorovichObj_def, regOTObj_def]
          exact le_self_add
      _ ≤ regOTObj (fun z ↦ ENNReal.ofReal (c z)) (εs i) φ σ := hπi.2 _ hσ
  have hσ_lim : Tendsto
      (fun i ↦ regOTObj (fun z ↦ ENNReal.ofReal (c z)) (εs i) φ σ)
      l (𝓝 (kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) σ)) :=
    (tendsto_regOTObj_nhdsGT_zero _ (hklK σ hσ)).comp hεs
  calc kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) π
      ≤ liminf (fun i ↦ kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) (πs i)) l := hlim
    _ ≤ liminf (fun i ↦ regOTObj (fun z ↦ ENNReal.ofReal (c z)) (εs i) φ σ) l :=
        liminf_le_liminf hev_le
    _ = kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) σ := hσ_lim.liminf_eq

/-- **Zero-temperature value convergence on compact pseudometric spaces**: for continuous
nonnegative cost `c` on compact pseudometric spaces and product reference `μ.prod ν`, the
regularised OT value over `couplingSet μ ν` converges to `TauCeti.transportCost c μ ν` as
`ε → 0⁺`. -/
theorem tendsto_iInf_regOTObj_prod_transportCost_of_continuous
    {ΩS ΩT : Type*} [PseudoMetricSpace ΩS] [MeasurableSpace ΩS] [OpensMeasurableSpace ΩS]
    [CompactSpace ΩS] [PseudoMetricSpace ΩT] [MeasurableSpace ΩT] [OpensMeasurableSpace ΩT]
    [CompactSpace ΩT] {c : ΩS × ΩT → ℝ≥0} (hc : Continuous c)
    (μ : Measure ΩS) [IsFiniteMeasure μ] (ν : Measure ΩT) :
    Tendsto (fun ε : ℝ≥0 ↦ ⨅ π ∈ couplingSet μ ν, regOTObj (fun z ↦ (c z : ℝ≥0∞)) ε (μ.prod ν) π)
      (𝓝[>] 0) (𝓝 (TauCeti.transportCost (fun z ↦ (c z : ℝ≥0∞)) μ ν)) := by
  have heq : (fun ε : ℝ≥0 ↦
      ⨅ π ∈ couplingSet μ ν, regOTObj (fun z ↦ (c z : ℝ≥0∞)) ε (μ.prod ν) π) =
      fun ε : ℝ≥0 ↦ TauCeti.entropicTransportCost (fun z ↦ (c z : ℝ≥0∞)) ε μ ν := by
    ext ε
    refine le_antisymm
      (TauCeti.le_entropicTransportCost fun π hπ ↦
        (iInf₂_le π (mem_couplingSet_iff.2 hπ)).trans_eq (regOTObj_def _ _ _ _))
      (le_iInf₂ fun π hπ ↦ by
        rw [regOTObj_def]
        exact TauCeti.entropicTransportCost_le (mem_couplingSet_iff.1 hπ) _ ε)
  rw [heq]
  exact TauCeti.tendsto_entropicTransportCost_transportCost_of_continuous hc μ ν

private lemma isKantorovichMinimizer_of_tendsto_fpdMinimizer_extendedGibbsMeasure
    {ι ΩS ΩT : Type*} [TopologicalSpace ΩS] [MeasurableSpace ΩS] [OpensMeasurableSpace ΩS]
    [T1Space (ProbabilityMeasure ΩS)] [TopologicalSpace ΩT] [MeasurableSpace ΩT]
    [OpensMeasurableSpace ΩT] [T1Space (ProbabilityMeasure ΩT)]
    [OpensMeasurableSpace (ΩS × ΩT)] [TopologicalSpace.PseudoMetrizableSpace (ΩS × ΩT)]
    {c : ΩS × ΩT → ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z)
    (hc_lsc : LowerSemicontinuous fun z ↦ ENNReal.ofReal (c z))
    {μ : ProbabilityMeasure ΩS} {ν : ProbabilityMeasure ΩT}
    (hval : Tendsto
      (fun ε : ℝ≥0 ↦
        TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ.toMeasure ν.toMeasure)
      (𝓝[>] 0)
      (𝓝 (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ.toMeasure ν.toMeasure)))
    {l : Filter ι} [l.NeBot] {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → ProbabilityMeasure (ΩS × ΩT)} {π : ProbabilityMeasure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l,
      (πs i).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure (μ.toMeasure.prod ν.toMeasure) c (εs i))
          (couplingSet μ.toMeasure ν.toMeasure))
    (hπ : Tendsto πs l (𝓝 π)) :
    π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
      (couplingSet μ.toMeasure ν.toMeasure) := by
  have hev_pos : ∀ᶠ i in l, 0 < εs i := hεs.eventually self_mem_nhdsWithin
  have hopt_ent : ∀ᶠ i in l,
      TauCeti.IsCoupling (πs i).toMeasure μ.toMeasure ν.toMeasure ∧
        ∫⁻ z, ENNReal.ofReal (c z) ∂(πs i).toMeasure +
          εs i * InformationTheory.klDiv (πs i).toMeasure (μ.toMeasure.prod ν.toMeasure) =
            TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal (c z)) (εs i)
              μ.toMeasure ν.toMeasure := by
    filter_upwards [hev_pos, hopt] with i hi hπi
    rw [fpdMinimizerSet_extendedGibbsMeasure_couplingSet_eq hc_meas hc hi,
      mem_regOTMinimizerSet_iff, isRegOTMinimizer_couplingSet_prod_iff] at hπi
    refine ⟨mem_couplingSet_iff.1 hπi.1, ?_⟩
    rw [← regOTObj_def]
    exact hπi.2
  have hopt_kanto := TauCeti.isOptimalCoupling_of_tendsto_of_entropicTransportCost
    hc_lsc hval hεs hopt_ent hπ
  rw [mem_kantorovichMinimizerSet_iff, isKantorovichMinimizer_couplingSet_iff]
  exact hopt_kanto

/-- **Zero-temperature weak-limit optimality on compact metric spaces**: for continuous nonnegative
cost `c` on compact metric Borel spaces, if `πs i` are FPD–OT minimizers for the product-reference
extended Gibbs measure `extendedGibbsMeasure (μ.toMeasure.prod ν.toMeasure) c (εs i)` over
`couplingSet μ.toMeasure ν.toMeasure` with `εs i → 0⁺` and `πs i → π` weakly, then `π.toMeasure`
belongs to `kantorovichMinimizerSet` on `couplingSet μ.toMeasure ν.toMeasure`. -/
theorem mem_kantorovichMinimizerSet_of_tendsto_fpdMinimizer_of_continuous
    {ι ΩS ΩT : Type*} [MetricSpace ΩS] [CompactSpace ΩS] [MeasurableSpace ΩS] [BorelSpace ΩS]
    [MetricSpace ΩT] [CompactSpace ΩT] [MeasurableSpace ΩT] [BorelSpace ΩT]
    {c : ΩS × ΩT → ℝ} (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z)
    {μ : ProbabilityMeasure ΩS} {ν : ProbabilityMeasure ΩT}
    {l : Filter ι} [l.NeBot] {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → ProbabilityMeasure (ΩS × ΩT)} {π : ProbabilityMeasure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l,
      (πs i).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure (μ.toMeasure.prod ν.toMeasure) c (εs i))
          (couplingSet μ.toMeasure ν.toMeasure))
    (hπ : Tendsto πs l (𝓝 π)) :
    π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
      (couplingSet μ.toMeasure ν.toMeasure) := by
  let cNN : ΩS × ΩT → ℝ≥0 := fun z ↦ ⟨c z, hc0 z⟩
  have hcNN : Continuous cNN := Continuous.subtype_mk hc hc0
  have hcoe : (fun z ↦ ENNReal.ofReal (c z)) = fun z ↦ (cNN z : ℝ≥0∞) := by
    ext z
    exact ENNReal.ofReal_eq_coe_nnreal (hc0 z)
  have hval : Tendsto
      (fun ε : ℝ≥0 ↦
        TauCeti.entropicTransportCost (fun z ↦ ENNReal.ofReal (c z)) ε μ.toMeasure ν.toMeasure)
      (𝓝[>] 0)
      (𝓝 (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) μ.toMeasure ν.toMeasure)) := by
    simp_rw [hcoe]
    exact TauCeti.tendsto_entropicTransportCost_transportCost_of_continuous
      hcNN μ.toMeasure ν.toMeasure
  exact isKantorovichMinimizer_of_tendsto_fpdMinimizer_extendedGibbsMeasure
    hc.measurable hc0 (ENNReal.continuous_ofReal.comp hc).lowerSemicontinuous hval hεs hopt hπ

/-- **Zero-temperature cluster-point existence and optimality on compact metric spaces**: along any
nontrivial filter `l` with `εs → 0⁺`, any family `πs` of FPD–OT minimizers for the
product-reference extended Gibbs measure on compact metric Borel spaces admits a weak cluster point
`π`, and every weak cluster point belongs to `kantorovichMinimizerSet` on
`couplingSet μ.toMeasure ν.toMeasure`. -/
theorem exists_clusterPt_kantorovichMinimizerSet_of_compactSpace
    {ι ΩS ΩT : Type*} [MetricSpace ΩS] [CompactSpace ΩS] [MeasurableSpace ΩS] [BorelSpace ΩS]
    [MetricSpace ΩT] [CompactSpace ΩT] [MeasurableSpace ΩT] [BorelSpace ΩT]
    {c : ΩS × ΩT → ℝ} (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z)
    {μ : ProbabilityMeasure ΩS} {ν : ProbabilityMeasure ΩT}
    {l : Filter ι} [l.NeBot] {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → ProbabilityMeasure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l,
      (πs i).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure (μ.toMeasure.prod ν.toMeasure) c (εs i))
          (couplingSet μ.toMeasure ν.toMeasure)) :
    (∃ π : ProbabilityMeasure (ΩS × ΩT),
      MapClusterPt π l πs ∧
        π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
          (couplingSet μ.toMeasure ν.toMeasure)) ∧
      ∀ π : ProbabilityMeasure (ΩS × ΩT), MapClusterPt π l πs →
        π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
          (couplingSet μ.toMeasure ν.toMeasure) := by
  have hcl : ∀ π : ProbabilityMeasure (ΩS × ΩT), MapClusterPt π l πs →
      π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
        (couplingSet μ.toMeasure ν.toMeasure) := by
    intro π hpt
    obtain ⟨U, hUl, hUπ⟩ := mapClusterPt_iff_ultrafilter.1 hpt
    exact mem_kantorovichMinimizerSet_of_tendsto_fpdMinimizer_of_continuous
      hc hc0 (hεs.mono_left hUl) (hopt.filter_mono hUl) hUπ
  have hcomp := TauCeti.isCompact_setOfPred_isCoupling_of_compactSpace μ ν
  have hmem : ∀ᶠ i in l,
      πs i ∈ {π : ProbabilityMeasure (ΩS × ΩT) |
        TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure} :=
    hopt.mono fun i hi ↦
      mem_couplingSet_iff.1 ((isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hi)).1)
  obtain ⟨π, _, hpt⟩ := hcomp.exists_mapClusterPt (Filter.tendsto_principal.2 hmem)
  exact ⟨⟨π, hpt, hcl π hpt⟩, hcl⟩

/-- **Zero-temperature unconditional weak convergence under Kantorovich uniqueness**: on compact
metric Borel spaces with continuous nonnegative cost `c`, if `π₀` is the unique Kantorovich
minimizer on `couplingSet μ.toMeasure ν.toMeasure`, then every `εs → 0⁺` family `πs` of FPD–OT
minimizers for `extendedGibbsMeasure (μ.toMeasure.prod ν.toMeasure) c (εs i)` converges weakly to
`π₀`. -/
theorem tendsto_fpdMinimizer_of_unique_kantorovichMinimizer_of_compactSpace
    {ι ΩS ΩT : Type*} [MetricSpace ΩS] [CompactSpace ΩS] [MeasurableSpace ΩS] [BorelSpace ΩS]
    [MetricSpace ΩT] [CompactSpace ΩT] [MeasurableSpace ΩT] [BorelSpace ΩT]
    {c : ΩS × ΩT → ℝ} (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z)
    {μ : ProbabilityMeasure ΩS} {ν : ProbabilityMeasure ΩT}
    {π₀ : ProbabilityMeasure (ΩS × ΩT)}
    (huniq : kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
      (couplingSet μ.toMeasure ν.toMeasure) ⊆ {π₀.toMeasure})
    {l : Filter ι} {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → ProbabilityMeasure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l,
      (πs i).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure (μ.toMeasure.prod ν.toMeasure) c (εs i))
          (couplingSet μ.toMeasure ν.toMeasure)) :
    Tendsto πs l (𝓝 π₀) := by
  rcases eq_or_neBot l with rfl | hne
  · simp
  have hcomp := TauCeti.isCompact_setOfPred_isCoupling_of_compactSpace μ ν
  have hmem : ∀ᶠ i in l,
      πs i ∈ {π : ProbabilityMeasure (ΩS × ΩT) |
        TauCeti.IsCoupling π.toMeasure μ.toMeasure ν.toMeasure} :=
    hopt.mono fun i hi ↦
      mem_couplingSet_iff.1 ((isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hi)).1)
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt hmem fun π _ hpt ↦ ?_
  have hπ_min := (exists_clusterPt_kantorovichMinimizerSet_of_compactSpace hc hc0 hεs hopt).2 π hpt
  exact ProbabilityMeasure.toMeasure_injective (mem_singleton_iff.1 (huniq hπ_min))

private lemma klDiv_ne_top_of_finite_singleton_ne_zero
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {γ φ : Measure Ω} [IsFiniteMeasure γ]
    (hφ : ∀ z, φ {z} ≠ 0) :
    InformationTheory.klDiv γ φ ≠ ⊤ := by
  have hac : γ ≪ φ := by
    intro s hs
    have hs0 : ∀ z ∈ s, φ {z} = 0 := fun z hz ↦
      measure_mono_null (singleton_subset_iff.2 hz) hs
    have hsempty : s = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦ hφ z (hs0 z hz)
    simp [hsempty]
  exact InformationTheory.klDiv_ne_top hac Integrable.of_finite

/-- **Zero-temperature minimizer limit on finite discrete spaces**: on finite discrete Borel spaces
with arbitrary reference probability measure `φ` assigning nonzero mass to every singleton, any weak
limit `π` along `εs → 0⁺` of FPD–OT minimizers over `ProbabilityMeasure.toMeasure '' K` for a
closed constraint set `K` belongs to `kantorovichMinimizerSet` on
`ProbabilityMeasure.toMeasure '' K`. -/
theorem mem_kantorovichMinimizerSet_of_tendsto_fpdMinimizer_finite
    {ι ΩS ΩT : Type*} [Finite ΩS] [TopologicalSpace ΩS] [DiscreteTopology ΩS]
    [MeasurableSpace ΩS] [BorelSpace ΩS]
    [Finite ΩT] [TopologicalSpace ΩT] [DiscreteTopology ΩT]
    [MeasurableSpace ΩT] [BorelSpace ΩT]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ] (hφ : ∀ z, φ {z} ≠ 0)
    {K : Set (ProbabilityMeasure (ΩS × ΩT))} (hK_closed : IsClosed K)
    {c : ΩS × ΩT → ℝ} (hc : ∀ z, 0 ≤ c z)
    {l : Filter ι} [l.NeBot] {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → ProbabilityMeasure (ΩS × ΩT)} {π : ProbabilityMeasure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l,
      (πs i).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure φ c (εs i)) (ProbabilityMeasure.toMeasure '' K))
    (hπ : Tendsto πs l (𝓝 π)) :
    π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
      (ProbabilityMeasure.toMeasure '' K) := by
  have hmemK : ∀ᶠ i in l, πs i ∈ K := by
    refine hopt.mono fun i hi ↦ ?_
    obtain ⟨σ, hσK, hσeq⟩ := (isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hi)).1
    rwa [← ProbabilityMeasure.toMeasure_injective hσeq]
  have hπK : π ∈ K := hK_closed.mem_of_tendsto hπ hmemK
  have hKm : ∀ γ ∈ ProbabilityMeasure.toMeasure '' K, IsProbabilityMeasure γ := by
    rintro _ ⟨σ, _, rfl⟩
    infer_instance
  have hklK : ∀ γ ∈ ProbabilityMeasure.toMeasure '' K, InformationTheory.klDiv γ φ ≠ ⊤ := by
    rintro _ ⟨σ, _, rfl⟩
    exact klDiv_ne_top_of_finite_singleton_ne_zero hφ
  have hc_cont : Continuous c := continuous_of_discreteTopology
  let f : BoundedContinuousFunction (ΩS × ΩT) ℝ≥0 :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ ⟨c z, hc z⟩, Continuous.subtype_mk hc_cont hc⟩
  have hf_eq : ∀ μ : ProbabilityMeasure (ΩS × ΩT),
      kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) μ.toMeasure =
        ∫⁻ z, (f z : ℝ≥0∞) ∂μ.toMeasure := by
    intro μ
    rw [kantorovichObj_def]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (hc z)]
    rfl
  have htend : Tendsto
      (fun i ↦ kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) (πs i).toMeasure) l
      (𝓝 (kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) π.toMeasure)) := by
    simp_rw [hf_eq]
    exact (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hπ) f
  rw [mem_kantorovichMinimizerSet_iff]
  exact isKantorovichMinimizer_of_cluster_fpdMinimizers_klDiv_ne_top
    hKm hklK hc_cont.measurable hc hεs hopt (mem_image_of_mem _ hπK) htend.liminf_eq.ge

/-- **Zero-temperature cluster-point existence and optimality on finite discrete spaces**: along
any nontrivial filter `l` with `εs → 0⁺`, any family `πs` of FPD–OT minimizers over
`ProbabilityMeasure.toMeasure '' K` for a closed constraint set `K` and a positive-singleton
reference probability measure `φ` admits a weak cluster point `π`, and every weak cluster point
belongs to `kantorovichMinimizerSet` on `ProbabilityMeasure.toMeasure '' K`. -/
theorem exists_clusterPt_kantorovichMinimizerSet_finite
    {ι ΩS ΩT : Type*} [Finite ΩS] [TopologicalSpace ΩS] [DiscreteTopology ΩS]
    [MeasurableSpace ΩS] [BorelSpace ΩS]
    [Finite ΩT] [TopologicalSpace ΩT] [DiscreteTopology ΩT]
    [MeasurableSpace ΩT] [BorelSpace ΩT]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ] (hφ : ∀ z, φ {z} ≠ 0)
    {K : Set (ProbabilityMeasure (ΩS × ΩT))} (hK_closed : IsClosed K)
    {c : ΩS × ΩT → ℝ} (hc : ∀ z, 0 ≤ c z)
    {l : Filter ι} [l.NeBot] {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → ProbabilityMeasure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l,
      (πs i).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure φ c (εs i)) (ProbabilityMeasure.toMeasure '' K)) :
    (∃ π : ProbabilityMeasure (ΩS × ΩT),
      MapClusterPt π l πs ∧
        π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
          (ProbabilityMeasure.toMeasure '' K)) ∧
      ∀ π : ProbabilityMeasure (ΩS × ΩT), MapClusterPt π l πs →
        π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
          (ProbabilityMeasure.toMeasure '' K) := by
  have hcl : ∀ π : ProbabilityMeasure (ΩS × ΩT), MapClusterPt π l πs →
      π.toMeasure ∈ kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
        (ProbabilityMeasure.toMeasure '' K) := by
    intro π hpt
    obtain ⟨U, hUl, hUπ⟩ := mapClusterPt_iff_ultrafilter.1 hpt
    exact mem_kantorovichMinimizerSet_of_tendsto_fpdMinimizer_finite
      hφ hK_closed hc (hεs.mono_left hUl) (hopt.filter_mono hUl) hUπ
  have hcomp : IsCompact K := hK_closed.isCompact
  have hmem : ∀ᶠ i in l, πs i ∈ K := by
    refine hopt.mono fun i hi ↦ ?_
    obtain ⟨σ, hσK, hσeq⟩ := (isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hi)).1
    rwa [← ProbabilityMeasure.toMeasure_injective hσeq]
  obtain ⟨π, _, hpt⟩ := hcomp.exists_mapClusterPt (Filter.tendsto_principal.2 hmem)
  exact ⟨⟨π, hpt, hcl π hpt⟩, hcl⟩

/-- **Zero-temperature unconditional weak convergence under Kantorovich uniqueness on finite
discrete spaces**: for a closed constraint set `K` and positive-singleton reference `φ`, if `π₀` is
the unique Kantorovich minimizer on `ProbabilityMeasure.toMeasure '' K`, then every `εs → 0⁺`
family `πs` of FPD–OT minimizers converges weakly to `π₀`. -/
theorem tendsto_fpdMinimizer_of_unique_kantorovichMinimizer_finite
    {ι ΩS ΩT : Type*} [Finite ΩS] [TopologicalSpace ΩS] [DiscreteTopology ΩS]
    [MeasurableSpace ΩS] [BorelSpace ΩS]
    [Finite ΩT] [TopologicalSpace ΩT] [DiscreteTopology ΩT]
    [MeasurableSpace ΩT] [BorelSpace ΩT]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ] (hφ : ∀ z, φ {z} ≠ 0)
    {K : Set (ProbabilityMeasure (ΩS × ΩT))} (hK_closed : IsClosed K)
    {c : ΩS × ΩT → ℝ} (hc : ∀ z, 0 ≤ c z)
    {π₀ : ProbabilityMeasure (ΩS × ΩT)}
    (huniq : kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
      (ProbabilityMeasure.toMeasure '' K) ⊆ {π₀.toMeasure})
    {l : Filter ι} {εs : ι → ℝ≥0} (hεs : Tendsto εs l (𝓝[>] 0))
    {πs : ι → ProbabilityMeasure (ΩS × ΩT)}
    (hopt : ∀ᶠ i in l,
      (πs i).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure φ c (εs i)) (ProbabilityMeasure.toMeasure '' K)) :
    Tendsto πs l (𝓝 π₀) := by
  rcases eq_or_neBot l with rfl | hne
  · simp
  have hcomp : IsCompact K := hK_closed.isCompact
  have hmem : ∀ᶠ i in l, πs i ∈ K := by
    refine hopt.mono fun i hi ↦ ?_
    obtain ⟨σ, hσK, hσeq⟩ := (isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hi)).1
    rwa [← ProbabilityMeasure.toMeasure_injective hσeq]
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt hmem fun π _ hpt ↦ ?_
  have hπ_min :=
    (exists_clusterPt_kantorovichMinimizerSet_finite hφ hK_closed hc hεs hopt).2 π hpt
  exact ProbabilityMeasure.toMeasure_injective (mem_singleton_iff.1 (huniq hπ_min))

private lemma bool_measure_fst_singleton {m : Measure (Bool × Bool)} (a : Bool) :
    m.fst {a} = m {(a, false)} + m {(a, true)} := by
  rw [Measure.fst_apply (measurableSet_singleton a)]
  have hsplit : (Prod.fst ⁻¹' ({a} : Set Bool) : Set (Bool × Bool)) =
      {(a, false)} ∪ {(a, true)} := by
    ext ⟨x, y⟩
    cases a <;> cases x <;> cases y <;> simp
  rw [hsplit, measure_union (by simp) (measurableSet_singleton _)]

private lemma bool_measure_snd_singleton {m : Measure (Bool × Bool)} (b : Bool) :
    m.snd {b} = m {(false, b)} + m {(true, b)} := by
  rw [Measure.snd_apply (measurableSet_singleton b)]
  have hsplit : (Prod.snd ⁻¹' ({b} : Set Bool) : Set (Bool × Bool)) =
      {(false, b)} ∪ {(true, b)} := by
    ext ⟨x, y⟩
    cases b <;> cases x <;> cases y <;> simp
  rw [hsplit, measure_union (by simp) (measurableSet_singleton _)]

/-- **Concrete `Bool × Bool` non-vacuity and Remark 1 asymptotic witness**: for the asymmetric
marginal `μ = (1/3, 2/3)` on `Bool`, off-diagonal unit cost `c`, independent product reference
`μ.prod μ`, and diagonal coupling `πDiag`, there exists a family
`πs : ℝ≥0 → ProbabilityMeasure (Bool × Bool)` of FPD–OT minimizers for `ε > 0` that converges in
total variation to `μ.prod μ` as `ε → ∞` and converges weakly to `πDiag` as `ε → 0⁺`. -/
theorem exists_bool_asymptotic_fpdOT_limits :
    let μ : ProbabilityMeasure Bool :=
      ⟨densityMeasure Measure.count (fun b : Bool ↦ if b then 2 / 3 else 1 / 3), by
        simp only [isProbabilityMeasure_iff, densityMeasure_def,
          withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
          Fintype.sum_bool, ↓reduceIte, Measure.count_singleton, mul_one, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num⟩
    let c : Bool × Bool → ℝ := fun z ↦ if z.1 = z.2 then 0 else 1
    let πDiag : ProbabilityMeasure (Bool × Bool) :=
      ⟨densityMeasure Measure.count
        (fun z : Bool × Bool ↦ if z.1 = z.2 then (if z.1 then 2 / 3 else 1 / 3) else 0), by
        rw [isProbabilityMeasure_iff, densityMeasure_def, withDensity_apply _ MeasurableSet.univ,
          Measure.restrict_univ, lintegral_fintype]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Measure.count_singleton,
          mul_one, Bool.true_eq_false, Bool.false_eq_true, ENNReal.ofReal_zero, add_zero, zero_add]
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num⟩
    ∃ πs : ℝ≥0 → ProbabilityMeasure (Bool × Bool),
      (∀ ε : ℝ≥0, 0 < ε →
        (πs ε).toMeasure ∈
          fpdMinimizerSet (extendedGibbsMeasure (μ.toMeasure.prod μ.toMeasure) c ε)
            (couplingSet μ.toMeasure μ.toMeasure)) ∧
      Tendsto (fun ε : ℝ ↦
        tvDist (πs ⟨max ε 0, le_max_right _ _⟩).toMeasure (μ.toMeasure.prod μ.toMeasure))
        atTop (𝓝 0) ∧
      Tendsto πs (𝓝[>] 0) (𝓝 πDiag) := by
  intro μ c πDiag
  have hc_meas : Measurable c := measurable_of_countable _
  have hc0 : ∀ z, 0 ≤ c z := fun z ↦ by
    dsimp only [c]
    split_ifs <;> norm_num
  have hc_int : ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.toMeasure.prod μ.toMeasure) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by simp)
      (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun z ↦ ?_)
    dsimp only [c]
    split_ifs <;> norm_num
  let πs : ℝ≥0 → ProbabilityMeasure (Bool × Bool) := fun ε ↦
    if hε : 0 < ε then
      (⟨Classical.choose
          (existsUnique_fpdMinimizer_extendedGibbsMeasure_prod_couplingSet
            (μ := μ.toMeasure) (ν := μ.toMeasure) hc_meas hc0 hε hc_int).exists,
        (mem_couplingSet_iff.1
          (isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1
            (Classical.choose_spec
              (existsUnique_fpdMinimizer_extendedGibbsMeasure_prod_couplingSet
                (μ := μ.toMeasure) (ν :=
                  μ.toMeasure) hc_meas hc0 hε hc_int).exists))).1).isProbabilityMeasure⟩ :
        ProbabilityMeasure (Bool × Bool))
    else πDiag
  have hπs_mem : ∀ {ε : ℝ≥0}, 0 < ε →
      (πs ε).toMeasure ∈
        fpdMinimizerSet (extendedGibbsMeasure (μ.toMeasure.prod μ.toMeasure) c ε)
          (couplingSet μ.toMeasure μ.toMeasure) := by
    intro ε hε
    have hπs_eq : (πs ε).toMeasure = Classical.choose
        (existsUnique_fpdMinimizer_extendedGibbsMeasure_prod_couplingSet
          (μ := μ.toMeasure) (ν := μ.toMeasure) hc_meas hc0 hε hc_int).exists :=
      congrArg ProbabilityMeasure.toMeasure (dite_eq_left hε)
    rw [hπs_eq]
    exact Classical.choose_spec
      (existsUnique_fpdMinimizer_extendedGibbsMeasure_prod_couplingSet
        (μ := μ.toMeasure) (ν := μ.toMeasure) hc_meas hc0 hε hc_int).exists
  refine ⟨πs, fun ε hε ↦ hπs_mem hε, ?_, ?_⟩
  · set φ : Measure (Bool × Bool) := μ.toMeasure.prod μ.toMeasure
    set K₀ : Set (Measure (Bool × Bool)) := couplingSet μ.toMeasure μ.toMeasure
    have hφ_min : φ ∈ fpdMinimizerSet φ K₀ := by
      rw [mem_fpdMinimizerSet_iff, isFPDMinimizer_iff]
      refine ⟨prod_mem_couplingSet _ _, fun σ _ ↦ ?_⟩
      simp [fpdObj_def]
    have hφ_fin : fpdObj φ φ ≠ ⊤ := by simp
    have hπs_ev : ∀ᶠ ε : ℝ in atTop,
        (πs ⟨max ε 0, le_max_right _ _⟩).toMeasure ∈
          fpdMinimizerSet (extendedGibbsMeasure φ c ε) K₀ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
      set εnn : ℝ≥0 := ⟨max ε 0, le_max_right _ _⟩
      have hεnn_pos : 0 < εnn := NNReal.coe_pos.1 (lt_max_of_lt_left hε)
      have hεnn_coe : (εnn : ℝ) = ε := max_eq_left hε.le
      have hmin := hπs_mem hεnn_pos
      have hG : extendedGibbsMeasure φ c (εnn : ℝ) = extendedGibbsMeasure φ c ε := by
        rw [hεnn_coe]
      rwa [hG] at hmin
    exact tendsto_tvDist_fpdMinimizer_extendedGibbsMeasure_atTop
      (convex_couplingSet _ _) (fun _ hγ ↦ (mem_couplingSet_iff.1 hγ).isProbabilityMeasure)
      hc_meas hc0 hφ_min hφ_fin hc_int hπs_ev
  · have hμ_sing : ∀ b : Bool,
        μ.toMeasure {b} = ENNReal.ofReal (if b then 2 / 3 else 1 / 3) := by
      intro b
      change densityMeasure Measure.count (fun b : Bool ↦ if b then 2 / 3 else 1 / 3) {b} = _
      rw [densityMeasure_apply _ _ (measurableSet_singleton b), lintegral_singleton,
        Measure.count_singleton, mul_one]
    have hφ_pos : ∀ z : Bool × Bool, (μ.toMeasure.prod μ.toMeasure) {z} ≠ 0 := by
      rintro ⟨a, b⟩
      rw [← Set.singleton_prod_singleton, Measure.prod_prod, hμ_sing a, hμ_sing b]
      cases a <;> cases b <;> norm_num
    set K : Set (ProbabilityMeasure (Bool × Bool)) :=
      {π | TauCeti.IsCoupling π.toMeasure μ.toMeasure μ.toMeasure}
    have hK_closed : IsClosed K := TauCeti.isClosed_setOfPred_isCoupling μ μ
    have hK_img : ProbabilityMeasure.toMeasure '' K = couplingSet μ.toMeasure μ.toMeasure := by
      ext γ
      simp only [mem_image, mem_ofPred_eq, K, mem_couplingSet_iff]
      refine ⟨?_, fun hγ ↦ ⟨⟨γ, hγ.isProbabilityMeasure⟩, hγ, rfl⟩⟩
      rintro ⟨π, hπ, rfl⟩
      exact hπ
    have hπDiag_sing : ∀ z : Bool × Bool,
        πDiag.toMeasure {z} =
          ENNReal.ofReal (if z.1 = z.2 then (if z.1 then 2 / 3 else 1 / 3) else 0) := by
      intro z
      change densityMeasure Measure.count
        (fun z : Bool × Bool ↦ if z.1 = z.2 then (if z.1 then 2 / 3 else 1 / 3) else 0) {z} = _
      rw [densityMeasure_apply _ _ (measurableSet_singleton z), lintegral_singleton,
        Measure.count_singleton, mul_one]
    have hπDiag_coup : πDiag.toMeasure ∈ couplingSet μ.toMeasure μ.toMeasure := by
      rw [mem_couplingSet_iff]
      refine TauCeti.IsCoupling.mk (Measure.ext_of_singleton fun a ↦ ?_)
        (Measure.ext_of_singleton fun b ↦ ?_)
      · rw [bool_measure_fst_singleton, hπDiag_sing, hπDiag_sing, hμ_sing]
        cases a <;> simp
      · rw [bool_measure_snd_singleton, hπDiag_sing, hπDiag_sing, hμ_sing]
        cases b <;> simp
    have hπDiag_obj :
        kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) πDiag.toMeasure = 0 := by
      rw [kantorovichObj_def, lintegral_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_bool]
      simp [c, hπDiag_sing]
    have huniq : kantorovichMinimizerSet (fun z ↦ ENNReal.ofReal (c z))
        (ProbabilityMeasure.toMeasure '' K) ⊆ {πDiag.toMeasure} := by
      intro γ hγ
      rw [hK_img, mem_kantorovichMinimizerSet_iff, isKantorovichMinimizer_iff] at hγ
      have hγ_coup : TauCeti.IsCoupling γ μ.toMeasure μ.toMeasure :=
        mem_couplingSet_iff.1 hγ.1
      have hγ0 : kantorovichObj (fun z ↦ ENNReal.ofReal (c z)) γ = 0 :=
        le_zero_iff.1 ((hγ.2 _ hπDiag_coup).trans_eq hπDiag_obj)
      rw [kantorovichObj_def, lintegral_fintype] at hγ0
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, c, ↓reduceIte, Bool.true_eq_false,
        Bool.false_eq_true, ENNReal.ofReal_zero, zero_mul, zero_add, ENNReal.ofReal_one, one_mul,
        add_zero] at hγ0
      have htf : γ {(true, false)} = 0 := (add_eq_zero.1 hγ0).1
      have hft : γ {(false, true)} = 0 := (add_eq_zero.1 hγ0).2
      have hff : γ {(false, false)} = ENNReal.ofReal (1 / 3) := by
        have h := congrArg (fun m : Measure Bool ↦ m {false}) hγ_coup.fst_eq
        rw [bool_measure_fst_singleton, hft, add_zero, hμ_sing] at h
        simpa using h
      have htt : γ {(true, true)} = ENNReal.ofReal (2 / 3) := by
        have h := congrArg (fun m : Measure Bool ↦ m {true}) hγ_coup.fst_eq
        rw [bool_measure_fst_singleton, htf, zero_add, hμ_sing] at h
        simpa using h
      rw [mem_singleton_iff]
      refine Measure.ext_of_singleton fun z ↦ ?_
      rcases z with ⟨_ | _, _ | _⟩ <;> simp [hff, hft, htf, htt, hπDiag_sing]
    refine tendsto_fpdMinimizer_of_unique_kantorovichMinimizer_finite
      hφ_pos hK_closed hc0 huniq tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hK_img]
    exact hπs_mem hε

end Papers.arxiv_2212_13912
