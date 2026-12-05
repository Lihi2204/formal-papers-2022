module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sarah Boufelja Y., Anthony Quinn, Martin Corless, Robert Shorten,
"Fully Probabilistic Design for Optimal Transport", arXiv:2212.13912 (v1),
https://arxiv.org/abs/2212.13912. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_13912.OptimalTransport
public import Papers.arxiv_2212_13912.FullyProbabilisticDesign

import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.Probability.Density

/-!
# Main FPD–OT Equivalence Theorem and Boltzmann Specialization

Formalization of Section 4.1 of Boufelja Y., Quinn,
Corless, and Shorten, *Fully Probabilistic Design for Optimal Transport* (`arXiv:2212.13912v1`),
establishing the equivalence between reference-regularised optimal transport and Fully Probabilistic
Design with the extended Gibbs kernel, together with Remark 3 (two-factor decomposition), Remark 4,
and the Corollary specializing to the Boltzmann distribution and Boltzmann–Shannon entropy
regularisation.

## Main declarations

- **Measure-level Main Theorem**:
  `Papers.arxiv_2212_13912.regOTObj_eq_mul_fpdObj_extendedGibbsMeasure_add`,
  `Papers.arxiv_2212_13912.isFPDMinimizer_extendedGibbsMeasure_iff`,
  `Papers.arxiv_2212_13912.isFPDMinimizerAC_extendedGibbsMeasure_iff`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet_extendedGibbsMeasure_eq`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet_extendedGibbsMeasure_couplingSet_eq`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet_extendedGibbsMeasure_prod_couplingSet_eq`.
- **Density-level Main Theorem**:
  `Papers.arxiv_2212_13912.densityRegOTObj_eq_mul_densityFPDObj_extendedGibbsDensity_add`,
  `Papers.arxiv_2212_13912.isDensityFPDMinimizer_extendedGibbsDensity_iff`,
  `Papers.arxiv_2212_13912.densityFPDMinimizerSet_extendedGibbsDensity_eq`,
  `Papers.arxiv_2212_13912.densityFPDMinimizerSet_extendedGibbsDensity_couplingSet_eq`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet_densityMeasure_extendedGibbs_eq`.
- **Remark 3 (Two-factor decomposition)**:
  `Papers.arxiv_2212_13912.extendedGibbsMeasure_eq_withDensity_gibbsKernel`,
  `Papers.arxiv_2212_13912.extendedGibbsMeasure_const_cost`,
  `Papers.arxiv_2212_13912.extendedGibbsDensity_const_cost`.
- **Remark 4 and Corollary (Boltzmann specialization)**:
  `Papers.arxiv_2212_13912.boltzmannNormConst`,
  `Papers.arxiv_2212_13912.boltzmannNormConst_def`,
  `Papers.arxiv_2212_13912.boltzmannDensity`,
  `Papers.arxiv_2212_13912.boltzmannDensity_def`,
  `Papers.arxiv_2212_13912.boltzmannMeasure`,
  `Papers.arxiv_2212_13912.boltzmannMeasure_def`,
  `Papers.arxiv_2212_13912.boltzmannNormConst_pos`,
  `Papers.arxiv_2212_13912.isProbDensity_boltzmannDensity`,
  `Papers.arxiv_2212_13912.isProbabilityMeasure_boltzmannMeasure`,
  `Papers.arxiv_2212_13912.extendedGibbsDensity_uniformDensity_eq_boltzmannDensity`,
  `Papers.arxiv_2212_13912.boltzmannMeasure_eq_densityMeasure`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet_boltzmannMeasure_eq`,
  `Papers.arxiv_2212_13912.fpdMinimizerSet_boltzmannMeasure_couplingSet_eq`,
  `Papers.arxiv_2212_13912.densityFPDMinimizerSet_boltzmannDensity_eq`,
  `Papers.arxiv_2212_13912.densityFPDMinimizerSet_boltzmannDensity_couplingSet_eq`.

## Source correspondence

- `Fully_Probabilistic_Design_for_Optimal_Transport.tex`,
  Section 4.1 (, `arXiv:2212.13912v1`):
  - Theorem 1 (, Eq. (7) , Eq. (8) lines 302–303,
    proof Eqs. (9)–(10) lines 310–320):
    `regOTObj_eq_mul_fpdObj_extendedGibbsMeasure_add`,
    `isFPDMinimizer_extendedGibbsMeasure_iff`,
    `isFPDMinimizerAC_extendedGibbsMeasure_iff`,
    `fpdMinimizerSet_extendedGibbsMeasure_eq`,
    `fpdMinimizerSet_extendedGibbsMeasure_couplingSet_eq`,
    `fpdMinimizerSet_extendedGibbsMeasure_prod_couplingSet_eq`,
    `densityRegOTObj_eq_mul_densityFPDObj_extendedGibbsDensity_add`,
    `isDensityFPDMinimizer_extendedGibbsDensity_iff`,
    `densityFPDMinimizerSet_extendedGibbsDensity_eq`,
    `densityFPDMinimizerSet_extendedGibbsDensity_couplingSet_eq`,
    `fpdMinimizerSet_densityMeasure_extendedGibbs_eq`.
  - Remark 3 (two-factor structure of `π^I`, line 328):
    `extendedGibbsMeasure_eq_withDensity_gibbsKernel`,
    `extendedGibbsDensity_eq_inv_mul_gibbsKernel_mul` (in `FullyProbabilisticDesign`),
    `extendedGibbsMeasure_const_cost`, `extendedGibbsDensity_const_cost`.
  - Remark 4 and Corollary (Boltzmann specialization, Eq. (11) and unnumbered display at
    lines 329, 332–340):
    `boltzmannNormConst`, `boltzmannDensity`, `boltzmannMeasure`,
    `extendedGibbsDensity_uniformDensity_eq_boltzmannDensity`,
    `boltzmannMeasure_eq_densityMeasure`, `fpdMinimizerSet_boltzmannMeasure_eq`,
    `fpdMinimizerSet_boltzmannMeasure_couplingSet_eq`,
    `densityFPDMinimizerSet_boltzmannDensity_eq`,
    `densityFPDMinimizerSet_boltzmannDensity_couplingSet_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13912

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Measure-level FPD–OT Equivalence -/

private lemma lintegral_ofReal_div_mul_coe {Ω : Type*} [MeasurableSpace Ω]
    {π : Measure Ω} {c : Ω → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hε : 0 < ε) :
    (ε : ℝ≥0∞) * ∫⁻ z, ENNReal.ofReal (c z / ε) ∂π =
      ∫⁻ z, ENNReal.ofReal (c z) ∂π := by
  have hmeas : Measurable fun z ↦ ENNReal.ofReal (c z / ε) :=
    (hc_meas.div_const _).ennreal_ofReal
  rw [← lintegral_const_mul _ hmeas]
  refine lintegral_congr fun z ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ε.coe_nonneg,
    mul_div_cancel₀ _ (NNReal.coe_pos.2 hε).ne']

/-- **Measure-level FPD–OT objective identity**: for probability measures `φ` and `π`,
measurable nonnegative cost `c`, and `ε > 0`,
`regOTObj (ENNReal.ofReal ∘ c) ε φ π = ε * fpdObj (extendedGibbsMeasure φ c ε) π - ε * log Z`,
where `Z = gibbsNormConst φ c ε`. -/
theorem regOTObj_eq_mul_fpdObj_extendedGibbsMeasure_add
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {φ π : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ] [IsProbabilityMeasure π]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    regOTObj (fun z ↦ ENNReal.ofReal (c z)) ε φ π =
      (ε : ℝ≥0∞) * fpdObj (extendedGibbsMeasure φ c ε) π +
        (ε : ℝ≥0∞) * ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) := by
  have htilted := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := π) (ν := φ)
    (f := fun z ↦ c z / (ε : ℝ)) (hc_meas.div_const _).aemeasurable
    (ae_of_all _ fun z ↦ div_nonneg (hc z) ε.coe_nonneg)
  have hmul := congrArg ((ε : ℝ≥0∞) * ·) htilted
  simp only [mul_add] at hmul
  rw [lintegral_ofReal_div_mul_coe hc_meas hε] at hmul
  rw [regOTObj_def, fpdObj_def, extendedGibbsMeasure_def, gibbsNormConst_def]
  simpa [gibbsKernel_def] using hmul.symm

/-- **Measure-level FPD–OT minimizer equivalence**: over any constraint set `K` of probability
measures, a measure `π` is an FPD minimizer with ideal design `extendedGibbsMeasure φ c ε` if and
only if it is a `φ`-regularised OT minimizer over `K`. -/
theorem isFPDMinimizer_extendedGibbsMeasure_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {φ π : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {K : Set (Measure (ΩS × ΩT))} (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    IsFPDMinimizer (extendedGibbsMeasure φ c ε) K π ↔
      IsRegOTMinimizer (fun z ↦ ENNReal.ofReal (c z)) ε φ K π := by
  rw [isFPDMinimizer_iff, isRegOTMinimizer_iff]
  refine and_congr_right fun hπ ↦ ?_
  have := hK π hπ
  refine forall₂_congr fun γ hγ ↦ ?_
  have := hK γ hγ
  rw [regOTObj_eq_mul_fpdObj_extendedGibbsMeasure_add hc_meas hc hε,
    regOTObj_eq_mul_fpdObj_extendedGibbsMeasure_add hc_meas hc hε]
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  have hcst : (ε : ℝ≥0∞) * ENNReal.ofReal (-Real.log (gibbsNormConst φ c ε)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  rw [ENNReal.add_le_add_iff_right hcst, ENNReal.mul_le_mul_iff_right hε0 ENNReal.coe_ne_top]

/-- Equivalent form of `isFPDMinimizer_extendedGibbsMeasure_iff` with the explicit absolute
continuity restriction `π ≪ extendedGibbsMeasure φ c ε` (`IsFPDMinimizerAC`) when `K` admits a
plan with finite `klDiv · φ` and finite transport cost. -/
theorem isFPDMinimizerAC_extendedGibbsMeasure_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {φ π : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {K : Set (Measure (ΩS × ΩT))} (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hfin : ∃ γ ∈ K, InformationTheory.klDiv γ φ ≠ ⊤ ∧ ∫⁻ z, ENNReal.ofReal (c z) ∂γ ≠ ⊤) :
    IsFPDMinimizerAC (extendedGibbsMeasure φ c ε) K π ↔
      IsRegOTMinimizer (fun z ↦ ENNReal.ofReal (c z)) ε φ K π := by
  obtain ⟨γ, hγK, hγkl, hγc⟩ := hfin
  have := hK γ hγK
  have hfin' : ∃ γ ∈ K, InformationTheory.klDiv γ (extendedGibbsMeasure φ c ε) ≠ ⊤ := by
    refine ⟨γ, hγK, ?_⟩
    rw [← fpdObj_def]
    exact (fpdObj_extendedGibbsMeasure_ne_top_iff hc_meas hc (NNReal.coe_pos.2 hε)).2 ⟨hγkl, hγc⟩
  rw [isFPDMinimizerAC_iff_isFPDMinimizer hfin']
  exact isFPDMinimizer_extendedGibbsMeasure_iff hK hc_meas hc hε

/-- **Set-valued FPD–OT equivalence**: the FPD minimizer set with ideal design
`extendedGibbsMeasure φ c ε` over any constraint set `K` of probability measures equals the
reference-regularised OT minimizer set. -/
theorem fpdMinimizerSet_extendedGibbsMeasure_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {K : Set (Measure (ΩS × ΩT))} (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdMinimizerSet (extendedGibbsMeasure φ c ε) K =
      regOTMinimizerSet (fun z ↦ ENNReal.ofReal (c z)) ε φ K := by
  ext π
  simp only [mem_fpdMinimizerSet_iff, mem_regOTMinimizerSet_iff]
  exact isFPDMinimizer_extendedGibbsMeasure_iff hK hc_meas hc hε

/-- Specialization of `fpdMinimizerSet_extendedGibbsMeasure_eq` to the coupling set
`couplingSet μ ν` when `μ` is a probability measure. -/
theorem fpdMinimizerSet_extendedGibbsMeasure_couplingSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdMinimizerSet (extendedGibbsMeasure φ c ε) (couplingSet μ ν) =
      regOTMinimizerSet (fun z ↦ ENNReal.ofReal (c z)) ε φ (couplingSet μ ν) :=
  fpdMinimizerSet_extendedGibbsMeasure_eq
    (fun _ hγ ↦ (mem_couplingSet_iff.1 hγ).isProbabilityMeasure) hc_meas hc hε

/-- Characterization of the FPD minimizer set when the reference measure is the independent
product `μ.prod ν`, linking directly to `TauCeti.entropicTransportCost` and
`TauCeti.schroedingerValue`. -/
theorem fpdMinimizerSet_extendedGibbsMeasure_prod_couplingSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdMinimizerSet (extendedGibbsMeasure (μ.prod ν) c ε) (couplingSet μ ν) =
      {π ∈ couplingSet μ ν |
        InformationTheory.klDiv π (extendedGibbsMeasure (μ.prod ν) c ε) =
          TauCeti.schroedingerValue (extendedGibbsMeasure (μ.prod ν) c ε) μ ν} := by
  rw [fpdMinimizerSet_extendedGibbsMeasure_couplingSet_eq hc_meas hc hε]
  ext π
  simp only [mem_regOTMinimizerSet_iff, isRegOTMinimizer_couplingSet_prod_iff, mem_ofPred_eq]
  refine and_congr_right fun hπ ↦ ?_
  rw [regOTObj_def,
    TauCeti.lintegral_add_mul_klDiv_eq_entropicTransportCost_iff
      (mem_couplingSet_iff.1 hπ) hc_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top) hε.ne']
  have heq : ((μ.prod ν).tilted fun z ↦ -((ENNReal.ofReal (c z)).toReal / ε)) =
      extendedGibbsMeasure (μ.prod ν) c ε := by
    rw [extendedGibbsMeasure_def]
    congr 1
    ext z
    rw [ENNReal.toReal_ofReal (hc z)]
  rw [heq]

/-! ### Density-level FPD–OT Equivalence (`dλ` formulation) -/

private lemma ae_pos_of_densityMeasure_ac
    {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω} {π φ : Ω → ℝ}
    (hπ : InformationTheory.IsProbDensity lam π)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hac : densityMeasure lam π ≪ densityMeasure lam φ) :
    ∀ᵐ z ∂lam, π z = 0 ∨ 0 < φ z := by
  have hZ : MeasurableSet {z | φ z = 0} := hφ_meas (measurableSet_singleton 0)
  have hφZ : densityMeasure lam φ {z | φ z = 0} = 0 := by
    rw [densityMeasure_apply lam φ hZ,
      setLIntegral_eq_zero_iff' hZ hφ_meas.ennreal_ofReal.aemeasurable.restrict]
    exact ae_of_all _ fun z hz ↦ by rw [mem_ofPred_eq] at hz; simp [hz]
  have hπZ : densityMeasure lam π {z | φ z = 0} = 0 := hac hφZ
  rw [densityMeasure_apply lam π hZ,
    setLIntegral_eq_zero_iff' hZ hπ.aemeasurable.ennreal_ofReal.restrict] at hπZ
  filter_upwards [hπZ, hπ.ae_nonneg] with z hz hnn
  rcases eq_or_lt_of_le (hφ0 z) with h0 | hpos
  · left
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (hz h0.symm)) hnn
  · exact Or.inr hpos

private lemma integrable_mul_log_extendedGibbsDensity_and_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {c φ π : Ω → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂lam = 1)
    (hπ : InformationTheory.IsProbDensity lam π)
    (hac : densityMeasure lam π ≪ densityMeasure lam φ) :
    (fun z ↦ π z * Real.log (π z / extendedGibbsDensity lam c φ ε z)) =ᵐ[lam]
      fun z ↦ π z * Real.log (π z / φ z) + (ε : ℝ)⁻¹ * (c z * π z) +
        Real.log (densityGibbsNormConst lam c φ ε) * π z := by
  have hZ : 0 < densityGibbsNormConst lam c φ ε :=
    densityGibbsNormConst_pos hc_meas hc hε hφ_meas hφ0 hφ1
  filter_upwards [ae_pos_of_densityMeasure_ac hπ hφ_meas hφ0 hac, hπ.ae_nonneg]
    with z hpos hπ0
  rcases eq_or_lt_of_le hπ0 with hπz0 | hπpos
  · simp [← hπz0]
  · have hφpos : 0 < φ z := hpos.resolve_left hπpos.ne'
    have hdiv : π z / extendedGibbsDensity lam c φ ε z =
        (π z / φ z) * (densityGibbsNormConst lam c φ ε * Real.exp (c z / ε)) := by
      rw [extendedGibbsDensity_apply, gibbsKernel_apply, Real.exp_neg]
      field_simp [hφpos.ne', hZ.ne', Real.exp_pos (c z / ε)]
    rw [hdiv, Real.log_mul (div_pos hπpos hφpos).ne' (mul_pos hZ (Real.exp_pos _)).ne',
      Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- **Density-level objective identity**: under absolute continuity `π dλ ≪ φ dλ` and
integrability of `c * π` and `π * log (π / φ)`, `densityRegOTObj lam c ε φ π` equals
`ε * densityFPDObj lam (extendedGibbsDensity lam c φ ε) π - ε * log Z`. -/
theorem densityRegOTObj_eq_mul_densityFPDObj_extendedGibbsDensity_add
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c φ π : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂lam = 1)
    (hπ : InformationTheory.IsProbDensity lam π)
    (hac : densityMeasure lam π ≪ densityMeasure lam φ)
    (hintc : Integrable (fun z ↦ c z * π z) lam)
    (hintKL : Integrable (fun z ↦ π z * Real.log (π z / φ z)) lam) :
    densityRegOTObj lam c ε φ π =
      (ε : ℝ) * densityFPDObj lam (extendedGibbsDensity lam c φ ε) π +
        (ε : ℝ) * (-Real.log (densityGibbsNormConst lam c φ ε)) := by
  have hε0 : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.2 hε).ne'
  have hae := integrable_mul_log_extendedGibbsDensity_and_ae_eq hc_meas hc hε
    hφ_meas hφ0 hφ1 hπ hac
  have h1 : Integrable
      (fun z ↦ π z * Real.log (π z / φ z) + (ε : ℝ)⁻¹ * (c z * π z)) lam :=
    hintKL.add (hintc.const_mul (ε : ℝ)⁻¹)
  have h2 : Integrable (fun z ↦ Real.log (densityGibbsNormConst lam c φ ε) * π z) lam :=
    hπ.integrable.const_mul _
  rw [densityFPDObj_def, InformationTheory.densityKLDiv_def, integral_congr_ae hae,
    integral_add h1 h2, integral_add hintKL (hintc.const_mul (ε : ℝ)⁻¹),
    integral_const_mul, integral_const_mul, hπ.integral_eq_one, mul_one,
    densityRegOTObj_def, densityKantorovichObj_def, densityKL_eq_integral]
  field_simp [hε0]
  ring

/-- **Density-level FPD–OT minimizer equivalence**: over any class `K` of probability densities
absolutely continuous with respect to `φ` and having integrable cost and log-ratio terms, FPD
minimization against `extendedGibbsDensity lam c φ ε` over `K` is equivalent to `φ`-regularised OT
minimization over `K`. -/
theorem isDensityFPDMinimizer_extendedGibbsDensity_iff
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c φ : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    {K : Set (ΩS × ΩT → ℝ)} {π : ΩS × ΩT → ℝ}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂lam = 1)
    (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ)
    (hacK : ∀ σ ∈ K, densityMeasure lam σ ≪ densityMeasure lam φ)
    (hintcK : ∀ σ ∈ K, Integrable (fun z ↦ c z * σ z) lam)
    (hintKLK : ∀ σ ∈ K, Integrable (fun z ↦ σ z * Real.log (σ z / φ z)) lam) :
    IsDensityFPDMinimizer lam (extendedGibbsDensity lam c φ ε) K π ↔
      IsDensityRegOTMinimizer lam c ε φ K π := by
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  rw [isDensityFPDMinimizer_iff, isDensityRegOTMinimizer_iff]
  refine and_congr_right fun hπK ↦ forall₂_congr fun σ hσ ↦ ?_
  rw [densityRegOTObj_eq_mul_densityFPDObj_extendedGibbsDensity_add
        hc_meas hc hε hφ_meas hφ0 hφ1 (hK π hπK) (hacK π hπK) (hintcK π hπK) (hintKLK π hπK),
      densityRegOTObj_eq_mul_densityFPDObj_extendedGibbsDensity_add
        hc_meas hc hε hφ_meas hφ0 hφ1 (hK σ hσ) (hacK σ hσ) (hintcK σ hσ) (hintKLK σ hσ)]
  constructor <;> intro h
  · gcongr
  · exact (mul_le_mul_iff_right₀ hεpos).1 (le_of_add_le_add_right h)

/-- **Density-level set equality**: when every density `σ ∈ K` is absolutely continuous with
respect to `φ` and has integrable cost and log-ratio, the FPD and regularised OT minimizer sets in
`K` coincide. -/
theorem densityFPDMinimizerSet_extendedGibbsDensity_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c φ : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    {K : Set (ΩS × ΩT → ℝ)}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂lam = 1)
    (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ)
    (hacK : ∀ σ ∈ K, densityMeasure lam σ ≪ densityMeasure lam φ)
    (hintcK : ∀ σ ∈ K, Integrable (fun z ↦ c z * σ z) lam)
    (hintKLK : ∀ σ ∈ K, Integrable (fun z ↦ σ z * Real.log (σ z / φ z)) lam) :
    densityFPDMinimizerSet lam (extendedGibbsDensity lam c φ ε) K =
      densityRegOTMinimizerSet lam c ε φ K := by
  ext π
  simp only [mem_densityFPDMinimizerSet_iff, mem_densityRegOTMinimizerSet_iff]
  exact isDensityFPDMinimizer_extendedGibbsDensity_iff hc_meas hc hε hφ_meas hφ0 hφ1
    hK hacK hintcK hintKLK

/-- Specialization of `densityFPDMinimizerSet_extendedGibbsDensity_eq` to the density coupling
set `densityCouplingSet lamS lamT μ ν`. -/
theorem densityFPDMinimizerSet_extendedGibbsDensity_couplingSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT} {μ : ΩS → ℝ} {ν : ΩT → ℝ}
    {c φ : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂(lamS.prod lamT) = 1)
    (hacK : ∀ σ ∈ densityCouplingSet lamS lamT μ ν,
      densityMeasure (lamS.prod lamT) σ ≪ densityMeasure (lamS.prod lamT) φ)
    (hintcK : ∀ σ ∈ densityCouplingSet lamS lamT μ ν,
      Integrable (fun z ↦ c z * σ z) (lamS.prod lamT))
    (hintKLK : ∀ σ ∈ densityCouplingSet lamS lamT μ ν,
      Integrable (fun z ↦ σ z * Real.log (σ z / φ z)) (lamS.prod lamT)) :
    densityFPDMinimizerSet (lamS.prod lamT)
        (extendedGibbsDensity (lamS.prod lamT) c φ ε)
        (densityCouplingSet lamS lamT μ ν) =
      densityRegOTMinimizerSet (lamS.prod lamT) c ε φ
        (densityCouplingSet lamS lamT μ ν) :=
  densityFPDMinimizerSet_extendedGibbsDensity_eq hc_meas hc hε hφ_meas hφ0 hφ1
    (fun _ hσ ↦ (mem_densityCouplingSet_iff.1 hσ).1) hacK hintcK hintKLK

/-- Measure-lifted density equivalence requiring no per-competitor integrability or absolute
continuity hypotheses (non-AC or non-integrable plans automatically receive `+∞`). -/
theorem fpdMinimizerSet_densityMeasure_extendedGibbs_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} {c φ : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    {K : Set (ΩS × ΩT → ℝ)}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hφ_meas : Measurable φ) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z ∂lam = 1)
    (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ) :
    fpdMinimizerSet (densityMeasure lam (extendedGibbsDensity lam c φ ε))
        (densityMeasure lam '' K) =
      regOTMinimizerSet (fun z ↦ ENNReal.ofReal (c z)) ε (densityMeasure lam φ)
        (densityMeasure lam '' K) := by
  have hφ_prob : InformationTheory.IsProbDensity lam φ := by
    rw [InformationTheory.isProbDensity_iff]
    exact ⟨hφ_meas.aemeasurable, ae_of_all _ hφ0, integrable_of_integral_eq_one hφ1, hφ1⟩
  have hφ_prob_wd : IsProbabilityMeasure (lam.withDensity fun z ↦ ENNReal.ofReal (φ z)) := by
    rw [← densityMeasure_def]
    exact isProbabilityMeasure_densityMeasure hφ_prob
  conv_lhs => arg 1; rw [densityMeasure_def]
  conv_rhs => arg 3; rw [densityMeasure_def]
  rw [← extendedGibbsMeasure_withDensity_eq hc_meas hφ_meas hφ0]
  refine fpdMinimizerSet_extendedGibbsMeasure_eq ?_ hc_meas hc hε
  rintro γ ⟨σ, hσ, rfl⟩
  exact isProbabilityMeasure_densityMeasure (hK σ hσ)

/-! ### Two-Factor Structure of the Ideal Design -/

/-- **Measure-level two-factor decomposition**: `extendedGibbsMeasure φ c ε` equals `φ` weighted by
the normalized Gibbs kernel `(gibbsNormConst φ c ε)⁻¹ * gibbsKernel c ε`. -/
theorem extendedGibbsMeasure_eq_withDensity_gibbsKernel
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (φ : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) :
    extendedGibbsMeasure φ c ε =
      φ.withDensity fun z ↦
        ENNReal.ofReal ((gibbsNormConst φ c ε)⁻¹ * gibbsKernel c ε z) := by
  rw [extendedGibbsMeasure_def, Measure.tilted, gibbsNormConst_def]
  congr 1
  ext z
  simp_rw [gibbsKernel_apply, div_eq_inv_mul]

/-- When the transport cost is identically constant, the extended Gibbs measure reduces to the
reference measure `φ`, confirming that the preference factor `φ` dominates alone. -/
theorem extendedGibbsMeasure_const_cost
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (φ : Measure (ΩS × ΩT)) [IsProbabilityMeasure φ] (a ε : ℝ) :
    extendedGibbsMeasure φ (fun _ ↦ a) ε = φ := by
  rw [extendedGibbsMeasure_def]
  exact MeasureTheory.tilted_const φ (-(a / ε))

/-- Density-level counterpart of `extendedGibbsMeasure_const_cost`: for a constant cost and
probability density `φ`, the extended Gibbs density coincides with `φ`. -/
theorem extendedGibbsDensity_const_cost
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) {φ : ΩS × ΩT → ℝ} (hφ1 : ∫ z, φ z ∂lam = 1) (a ε : ℝ) :
    extendedGibbsDensity lam (fun _ ↦ a) φ ε = φ := by
  ext z
  rw [extendedGibbsDensity_apply, densityGibbsNormConst_def]
  simp_rw [gibbsKernel_apply]
  have hconst : ∫ w, Real.exp (-(a / ε)) * φ w ∂lam = Real.exp (-(a / ε)) := by
    rw [integral_const_mul, hφ1, mul_one]
  rw [hconst, mul_div_assoc', mul_comm (Real.exp (-(a / ε))) (φ z), mul_div_assoc,
    div_self (Real.exp_pos _).ne', mul_one]

/-! ### Boltzmann Specialization -/

/-- The Boltzmann normalizing constant `∫ z, gibbsKernel c ε z ∂lam` with respect to the
dominating measure `lam`. -/
def boltzmannNormConst {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) : ℝ :=
  gibbsNormConst lam c ε

/-- Definitional unfolding of `boltzmannNormConst`. -/
theorem boltzmannNormConst_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) :
    boltzmannNormConst lam c ε = ∫ z, gibbsKernel c ε z ∂lam := by
  rw [boltzmannNormConst, gibbsNormConst_def]

/-- The Boltzmann ideal density `z ↦ gibbsKernel c ε z / boltzmannNormConst lam c ε`. -/
def boltzmannDensity {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) : ΩS × ΩT → ℝ :=
  fun z ↦ gibbsKernel c ε z / boltzmannNormConst lam c ε

/-- Definitional unfolding of `boltzmannDensity`. -/
theorem boltzmannDensity_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) :
    boltzmannDensity lam c ε = fun z ↦ gibbsKernel c ε z / boltzmannNormConst lam c ε := by
  rfl

/-- Pointwise evaluation of `boltzmannDensity`. -/
@[simp, grind =]
theorem boltzmannDensity_apply {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) (z : ΩS × ΩT) :
    boltzmannDensity lam c ε z = gibbsKernel c ε z / boltzmannNormConst lam c ε := by
  rfl

/-- The Boltzmann ideal probability measure `extendedGibbsMeasure (uniformProbMeasure lam) c ε`. -/
def boltzmannMeasure {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) : Measure (ΩS × ΩT) :=
  extendedGibbsMeasure (uniformProbMeasure lam) c ε

/-- Definitional unfolding of `boltzmannMeasure`. -/
theorem boltzmannMeasure_def {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) :
    boltzmannMeasure lam c ε = extendedGibbsMeasure (uniformProbMeasure lam) c ε := by
  rfl

/-- Positivity of `boltzmannNormConst lam c ε` on a nonzero finite measure space. -/
theorem boltzmannNormConst_pos {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    0 < boltzmannNormConst lam c ε := by
  have hfin : IsFiniteMeasure lam := ⟨lt_top_iff_ne_top.mpr htop⟩
  rw [boltzmannNormConst_def]
  have hint := integrable_gibbsKernel hc_meas hc hε (φ := lam)
  have hne : 0 < lam (Function.support (gibbsKernel c ε)) := by
    have hsupp : Function.support (gibbsKernel c ε) = Set.univ := by
      ext z
      simp
    rw [hsupp]
    exact pos_iff_ne_zero.2 h0
  exact (integral_pos_iff_support_of_nonneg (fun z ↦ (gibbsKernel_pos c ε z).le) hint).2 hne

/-- Relation between `densityGibbsNormConst` at `uniformDensity lam` and `boltzmannNormConst`. -/
theorem densityGibbsNormConst_uniformDensity_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (lam : Measure (ΩS × ΩT)) (c : ΩS × ΩT → ℝ) (ε : ℝ) :
    densityGibbsNormConst lam c (uniformDensity lam) ε =
      (lam.real Set.univ)⁻¹ * boltzmannNormConst lam c ε := by
  rw [densityGibbsNormConst_def, boltzmannNormConst_def]
  simp_rw [uniformDensity_def, mul_comm (gibbsKernel c ε _)]
  exact integral_const_mul _ _

/-- **Boltzmann reduction of the extended Gibbs density**: when `0 < lam Set.univ < ⊤`, the
extended Gibbs density specialized to the uniform distribution reduces to
`boltzmannDensity lam c ε`, canceling the uniform normalization factor `(lam.real univ)⁻¹`. -/
theorem extendedGibbsDensity_uniformDensity_eq_boltzmannDensity
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    (c : ΩS × ΩT → ℝ) (ε : ℝ) :
    extendedGibbsDensity lam c (uniformDensity lam) ε = boltzmannDensity lam c ε := by
  have hlam : lam.real Set.univ ≠ 0 := (ENNReal.toReal_pos h0 htop).ne'
  ext z
  rw [extendedGibbsDensity_apply, boltzmannDensity_apply,
    densityGibbsNormConst_uniformDensity_eq, uniformDensity_def]
  dsimp only
  field_simp [hlam]

private lemma measurable_uniformDensity {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) :
    Measurable (uniformDensity lam) := by
  rw [uniformDensity_def]
  exact measurable_const

private lemma uniformDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) (z : Ω) :
    0 ≤ uniformDensity lam z := by
  rw [uniformDensity_def]
  exact inv_nonneg.2 ENNReal.toReal_nonneg

/-- `boltzmannDensity lam c ε` is a probability density with respect to `lam` whenever
`0 < lam Set.univ < ⊤`. -/
theorem isProbDensity_boltzmannDensity
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    InformationTheory.IsProbDensity lam (boltzmannDensity lam c ε) := by
  have hU := isProbDensity_uniformDensity h0 htop
  rw [← extendedGibbsDensity_uniformDensity_eq_boltzmannDensity h0 htop c ε]
  exact isProbDensity_extendedGibbsDensity hc_meas hc hε
    (measurable_uniformDensity lam) (uniformDensity_nonneg lam) hU.integral_eq_one

/-- `boltzmannMeasure lam c ε` is a probability measure whenever `0 < lam Set.univ < ⊤`. -/
theorem isProbabilityMeasure_boltzmannMeasure
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} {ε : ℝ} (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    IsProbabilityMeasure (boltzmannMeasure lam c ε) := by
  have := isProbabilityMeasure_uniformProbMeasure h0 htop
  rw [boltzmannMeasure_def]
  exact isProbabilityMeasure_extendedGibbsMeasure hc_meas hc hε

/-- Measure-density bridge: `boltzmannMeasure lam c ε` is the Radon–Nikodym measure with density
`boltzmannDensity lam c ε` with respect to `lam`. -/
theorem boltzmannMeasure_eq_densityMeasure
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} {ε : ℝ} (hc_meas : Measurable c) :
    boltzmannMeasure lam c ε = densityMeasure lam (boltzmannDensity lam c ε) := by
  rw [boltzmannMeasure_def, ← densityMeasure_uniformDensity_eq, densityMeasure_def,
    densityMeasure_def,
    extendedGibbsMeasure_withDensity_eq hc_meas
      (measurable_uniformDensity lam) (uniformDensity_nonneg lam),
    extendedGibbsDensity_uniformDensity_eq_boltzmannDensity h0 htop c ε]

/-- **Measure-level FPD–Boltzmann OT equivalence**: over any constraint set `K` of probability
measures on a nonzero finite reference space, FPD with ideal design `boltzmannMeasure lam c ε`
coincides with Boltzmann–Shannon entropy-regularised optimal transport. -/
theorem fpdMinimizerSet_boltzmannMeasure_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {K : Set (Measure (ΩS × ΩT))} (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdMinimizerSet (boltzmannMeasure lam c ε) K =
      boltzmannRegOTMinimizerSet lam (fun z ↦ ENNReal.ofReal (c z)) ε K := by
  have := isProbabilityMeasure_uniformProbMeasure h0 htop
  rw [boltzmannMeasure_def, boltzmannRegOTMinimizerSet_def]
  exact fpdMinimizerSet_extendedGibbsMeasure_eq hK hc_meas hc hε

/-- Specialization of `fpdMinimizerSet_boltzmannMeasure_eq` to the coupling set `couplingSet μ ν`
when `μ` is a probability measure. -/
theorem fpdMinimizerSet_boltzmannMeasure_couplingSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε) :
    fpdMinimizerSet (boltzmannMeasure lam c ε) (couplingSet μ ν) =
      boltzmannRegOTMinimizerSet lam (fun z ↦ ENNReal.ofReal (c z)) ε (couplingSet μ ν) :=
  fpdMinimizerSet_boltzmannMeasure_eq h0 htop
    (fun _ hγ ↦ (mem_couplingSet_iff.1 hγ).isProbabilityMeasure) hc_meas hc hε

/-- **Density-level FPD–Boltzmann OT equivalence**: over any class `K` of integrable probability
densities on a nonzero finite reference space, FPD with the Boltzmann ideal density coincides with
Boltzmann–Shannon entropy-regularised optimal transport. -/
theorem densityFPDMinimizerSet_boltzmannDensity_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0} {K : Set (ΩS × ΩT → ℝ)}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ)
    (hintcK : ∀ σ ∈ K, Integrable (fun z ↦ c z * σ z) lam)
    (hintKLK : ∀ σ ∈ K,
      Integrable (fun z ↦ σ z * Real.log (σ z / uniformDensity lam z)) lam) :
    densityFPDMinimizerSet lam (boltzmannDensity lam c ε) K =
      densityBoltzmannRegOTMinimizerSet lam c ε K := by
  have hU := isProbDensity_uniformDensity h0 htop
  have hacK : ∀ σ ∈ K,
      densityMeasure lam σ ≪ densityMeasure lam (uniformDensity lam) := fun σ _ ↦ by
    rw [densityMeasure_uniformDensity_eq, uniformProbMeasure_def]
    exact (densityMeasure_absolutelyContinuous lam σ).smul_right (ENNReal.inv_ne_zero.2 htop)
  rw [← extendedGibbsDensity_uniformDensity_eq_boltzmannDensity h0 htop c ε,
    densityBoltzmannRegOTMinimizerSet_def]
  exact densityFPDMinimizerSet_extendedGibbsDensity_eq hc_meas hc hε
    (measurable_uniformDensity lam) (uniformDensity_nonneg lam)
    hU.integral_eq_one hK hacK hintcK hintKLK

/-- Specialization of `densityFPDMinimizerSet_boltzmannDensity_eq` to the density coupling set
`densityCouplingSet lamS lamT μ ν`. -/
theorem densityFPDMinimizerSet_boltzmannDensity_couplingSet_eq
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lamS : Measure ΩS} {lamT : Measure ΩT}
    (h0 : (lamS.prod lamT) Set.univ ≠ 0) (htop : (lamS.prod lamT) Set.univ ≠ ⊤)
    {μ : ΩS → ℝ} {ν : ΩT → ℝ} {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hintcK : ∀ σ ∈ densityCouplingSet lamS lamT μ ν,
      Integrable (fun z ↦ c z * σ z) (lamS.prod lamT))
    (hintKLK : ∀ σ ∈ densityCouplingSet lamS lamT μ ν,
      Integrable (fun z ↦ σ z * Real.log (σ z / uniformDensity (lamS.prod lamT) z))
        (lamS.prod lamT)) :
    densityFPDMinimizerSet (lamS.prod lamT)
        (boltzmannDensity (lamS.prod lamT) c ε)
        (densityCouplingSet lamS lamT μ ν) =
      densityBoltzmannRegOTMinimizerSet (lamS.prod lamT) c ε
        (densityCouplingSet lamS lamT μ ν) :=
  densityFPDMinimizerSet_boltzmannDensity_eq h0 htop hc_meas hc hε
    (fun _ hσ ↦ (mem_densityCouplingSet_iff.1 hσ).1) hintcK hintKLK

end Papers.arxiv_2212_13912
