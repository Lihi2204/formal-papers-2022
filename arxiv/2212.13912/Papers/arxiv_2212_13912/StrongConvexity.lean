module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sarah Boufelja Y., Anthony Quinn, Martin Corless, Robert Shorten,
"Fully Probabilistic Design for Optimal Transport", arXiv:2212.13912 (v1),
https://arxiv.org/abs/2212.13912. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2212_13912.OptimalTransport
public import Papers.arxiv_2212_13912.FullyProbabilisticDesign
public import Papers.arxiv_2212_13912.MainTheorem

import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Strong Convexity, Uniqueness, and Quadratic Growth

Formalization of Remark 2 of Boufelja Y., Quinn, Corless, and Shorten,
*Fully Probabilistic Design for Optimal Transport* (`arXiv:2212.13912v1`), proving `1`-strong
convexity of the Kullback–Leibler / FPD objective and `ε`-strong convexity of reference-regularised
optimal transport with respect to total variation (`etvDist` and `tvDist`), quadratic growth around
minimizers, uniqueness over convex constraint sets, almost-everywhere uniqueness for density
minimizers, and existence and uniqueness on the coupling polytope `couplingSet μ ν`.

## Main declarations

- **Convexity of couplings**: `Papers.arxiv_2212_13912.convex_couplingSet`.
- **1-strong convexity of FPD / KL divergence**:
  `Papers.arxiv_2212_13912.fpdObj_strongConvex`,
  `Papers.arxiv_2212_13912.fpdObj_strongConvex_tvDist`,
  `Papers.arxiv_2212_13912.quadratic_growth_fpdObj_minimizer`,
  `Papers.arxiv_2212_13912.quadratic_growth_fpdObj_minimizer_tvDist`.
- **ε-strong convexity of regularised OT**:
  `Papers.arxiv_2212_13912.regOTObj_strongConvex`,
  `Papers.arxiv_2212_13912.regOTObj_strongConvex_tvDist`,
  `Papers.arxiv_2212_13912.boltzmannRegOTObj_strongConvex`,
  `Papers.arxiv_2212_13912.quadratic_growth_regOTObj_minimizer`.
- **Uniqueness (Remark 2)**:
  `Papers.arxiv_2212_13912.eq_of_isFPDMinimizer`,
  `Papers.arxiv_2212_13912.subsingleton_fpdMinimizerSet`,
  `Papers.arxiv_2212_13912.eq_of_isRegOTMinimizer`,
  `Papers.arxiv_2212_13912.subsingleton_regOTMinimizerSet`,
  `Papers.arxiv_2212_13912.subsingleton_boltzmannRegOTMinimizerSet`,
  `Papers.arxiv_2212_13912.ae_eq_of_mem_densityFPDMinimizerSet`,
  `Papers.arxiv_2212_13912.ae_eq_of_mem_densityRegOTMinimizerSet`.
- **Existence and uniqueness on `couplingSet μ ν`**:
  `Papers.arxiv_2212_13912.existsUnique_fpdMinimizer_couplingSet`,
  `Papers.arxiv_2212_13912.existsUnique_fpdMinimizer_extendedGibbsMeasure_couplingSet`,
  `Papers.arxiv_2212_13912.existsUnique_fpdMinimizer_extendedGibbsMeasure_prod_couplingSet`,
  `Papers.arxiv_2212_13912.existsUnique_regOTMinimizer_couplingSet`,
  `Papers.arxiv_2212_13912.existsUnique_boltzmannRegOTMinimizer_couplingSet`.

## Source correspondence

- `Fully_Probabilistic_Design_for_Optimal_Transport.tex`,
  Section 2 (line 180) and Section 4.1, Remark 2 (line 327, `arXiv:2212.13912v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_13912

open MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Convexity of `couplingSet` and total variation of convex combinations -/

/-- The coupling set `couplingSet μ ν` is convex under `ℝ≥0`-convex combinations. -/
theorem convex_couplingSet {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (μ : Measure ΩS) (ν : Measure ΩT) :
    Convex ℝ≥0 (couplingSet μ ν) := by
  intro π₁ hπ₁ π₂ hπ₂ a b _ _ hab
  have ha : a = 1 - b := eq_tsub_of_add_eq hab
  have hb : b ≤ 1 := by
    rw [← hab]
    exact le_add_self
  rw [ha]
  exact smul_add_smul_mem_couplingSet hπ₁ hπ₂ hb

private lemma isProbabilityMeasure_smul_add_smul {Ω : Type*} [MeasurableSpace Ω]
    {π₁ π₂ : Measure Ω} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • π₁ + b • π₂) := by
  refine ⟨?_⟩
  rw [add_apply, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add,
    hab, ENNReal.coe_one]

private lemma etvDist_smul_add_smul_left {Ω : Type*} [MeasurableSpace Ω]
    (π₁ π₂ : Measure Ω) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    etvDist π₁ (a • π₁ + b • π₂) = (b : ℝ≥0∞) * etvDist π₁ π₂ := by
  have := isProbabilityMeasure_smul_add_smul (π₁ := π₁) (π₂ := π₂) hab
  have hm1 : π₁ Set.univ = (a • π₁ + b • π₂) Set.univ := by
    simp [← ENNReal.coe_add, hab]
  have hm2 : π₁ Set.univ = π₂ Set.univ := by simp
  rw [etvDist_eq_two_mul_iSup_sub hm1, etvDist_eq_two_mul_iSup_sub hm2,
    ← mul_assoc, mul_comm (b : ℝ≥0∞) 2, mul_assoc]
  congr 1
  simp only [ENNReal.mul_iSup]
  refine iSup_congr fun A ↦ iSup_congr fun _ ↦ ?_
  have hsplit : π₁ A = (a : ℝ≥0∞) * π₁ A + (b : ℝ≥0∞) * π₁ A := by
    rw [← add_mul, ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]
  rw [add_apply, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]
  conv_lhs => arg 1; rw [hsplit]
  rw [ENNReal.add_sub_add_eq_sub_left (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.mul_sub fun _ _ ↦ ENNReal.coe_ne_top]

private lemma etvDist_smul_add_smul_right {Ω : Type*} [MeasurableSpace Ω]
    (π₁ π₂ : Measure Ω) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    etvDist π₂ (a • π₁ + b • π₂) = (a : ℝ≥0∞) * etvDist π₁ π₂ := by
  rw [add_comm] at hab
  rw [add_comm (a • π₁), etvDist_smul_add_smul_left π₂ π₁ hab, etvDist_comm]

/-! ### 1-Strong Convexity of KL Divergence / FPD Objective -/

private lemma integrable_llr_of_le_smul_add {Ω : Type*} [MeasurableSpace Ω]
    {π₁ π₂ : Measure Ω} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {a b : ℝ≥0} (ha : 0 < a) (hab : a + b = 1) :
    let πm := a • π₁ + b • π₂
    π₁ ≪ πm ∧ Integrable (MeasureTheory.llr π₁ πm) π₁ := by
  intro πm
  have := isProbabilityMeasure_smul_add_smul (π₁ := π₁) (π₂ := π₂) hab
  have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  have hle : a • π₁ ≤ πm := le_add_of_nonneg_right bot_le
  have hac : π₁ ≪ πm := by
    intro s hs
    have h0 : (a • π₁) s = 0 := le_antisymm ((hle s).trans hs.le) bot_le
    rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left ha0
  refine ⟨hac, ?_⟩
  have hrn1 : (a • π₁).rnDeriv πm ≤ᵐ[πm] 1 := Measure.rnDeriv_le_one_of_le hle
  have hrn2 : (a • π₁).rnDeriv πm =ᵐ[πm] a • π₁.rnDeriv πm :=
    Measure.rnDeriv_smul_left' π₁ πm a
  have hbound : ∀ᵐ x ∂π₁, MeasureTheory.llr π₁ πm x ≤ Real.log (a⁻¹ : ℝ) := by
    filter_upwards [hac.ae_le hrn1, hac.ae_le hrn2, Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_lt_top π₁ πm)] with x h1 h2 hpos hlt
    have hmul : (a : ℝ≥0∞) * π₁.rnDeriv πm x ≤ 1 := by
      calc (a : ℝ≥0∞) * π₁.rnDeriv πm x = (a • π₁.rnDeriv πm) x := rfl
        _ = (a • π₁).rnDeriv πm x := h2.symm
        _ ≤ 1 := h1
    have hle_inv : π₁.rnDeriv πm x ≤ (a⁻¹ : ℝ≥0) := by
      rw [ENNReal.coe_inv ha.ne', ENNReal.le_inv_iff_mul_le]
      rwa [mul_comm]
    have htoReal : (π₁.rnDeriv πm x).toReal ≤ (a⁻¹ : ℝ) := by
      have h := ENNReal.toReal_mono ENNReal.coe_ne_top hle_inv
      simpa using h
    rw [MeasureTheory.llr_def]
    exact Real.log_le_log (ENNReal.toReal_pos hpos.ne' hlt.ne) htoReal
  exact TauCeti.integrable_llr_of_ae_le hac (integrable_const _) hbound

private lemma klDiv_convex_combination_add {Ω : Type*} [MeasurableSpace Ω]
    {π₁ π₂ ρ : Measure Ω} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] [IsFiniteMeasure ρ]
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (h1 : InformationTheory.klDiv π₁ ρ ≠ ⊤) (h2 : InformationTheory.klDiv π₂ ρ ≠ ⊤) :
    InformationTheory.klDiv (a • π₁ + b • π₂) ρ +
        (a : ℝ≥0∞) * InformationTheory.klDiv π₁ (a • π₁ + b • π₂) +
        (b : ℝ≥0∞) * InformationTheory.klDiv π₂ (a • π₁ + b • π₂) =
      (a : ℝ≥0∞) * InformationTheory.klDiv π₁ ρ +
        (b : ℝ≥0∞) * InformationTheory.klDiv π₂ ρ := by
  set πm := a • π₁ + b • π₂
  have := isProbabilityMeasure_smul_add_smul (π₁ := π₁) (π₂ := π₂) hab
  obtain ⟨h1ρ, hint1ρ⟩ := InformationTheory.klDiv_ne_top_iff.1 h1
  obtain ⟨h2ρ, hint2ρ⟩ := InformationTheory.klDiv_ne_top_iff.1 h2
  obtain ⟨h1m, hint1m⟩ := integrable_llr_of_le_smul_add (π₁ := π₁) (π₂ := π₂) ha hab
  have hab' : b + a = 1 := add_comm a b ▸ hab
  obtain ⟨h2m, hint2m⟩ := by
    simpa only [add_comm (b • π₂)] using
      integrable_llr_of_le_smul_add (π₁ := π₂) (π₂ := π₁) hb hab'
  have hmρ : πm ≪ ρ := (h1ρ.smul_left a).add_left (h2ρ.smul_left b)
  have hchain1 : MeasureTheory.llr πm ρ =ᵐ[π₁]
      fun x ↦ MeasureTheory.llr π₁ ρ x - MeasureTheory.llr π₁ πm x := by
    filter_upwards [TauCeti.llr_add_llr h1m h1ρ] with x hx
    dsimp only [Pi.add_apply] at hx
    linarith
  have hchain2 : MeasureTheory.llr πm ρ =ᵐ[π₂]
      fun x ↦ MeasureTheory.llr π₂ ρ x - MeasureTheory.llr π₂ πm x := by
    filter_upwards [TauCeti.llr_add_llr h2m h2ρ] with x hx
    dsimp only [Pi.add_apply] at hx
    linarith
  have hint_m_1 : Integrable (MeasureTheory.llr πm ρ) π₁ :=
    (integrable_congr hchain1).2 (hint1ρ.sub hint1m)
  have hint_m_2 : Integrable (MeasureTheory.llr πm ρ) π₂ :=
    (integrable_congr hchain2).2 (hint2ρ.sub hint2m)
  have hint_m : Integrable (MeasureTheory.llr πm ρ) πm :=
    hint_m_1.smul_measure_nnreal.add_measure hint_m_2.smul_measure_nnreal
  have hint_eq : ∫ x, MeasureTheory.llr πm ρ x ∂πm =
      (a : ℝ) * (∫ x, MeasureTheory.llr π₁ ρ x ∂π₁ - ∫ x, MeasureTheory.llr π₁ πm x ∂π₁) +
        (b : ℝ) * (∫ x, MeasureTheory.llr π₂ ρ x ∂π₂ - ∫ x, MeasureTheory.llr π₂ πm x ∂π₂) := by
    dsimp only [πm]
    rw [integral_add_measure hint_m_1.smul_measure_nnreal hint_m_2.smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_congr_ae hchain1, integral_congr_ae hchain2,
      integral_sub hint1ρ hint1m, integral_sub hint2ρ hint2m]
    simp only [NNReal.smul_def, smul_eq_mul]
  have hreal_eq :
      (InformationTheory.klDiv πm ρ).toReal +
          (a : ℝ) * (InformationTheory.klDiv π₁ πm).toReal +
          (b : ℝ) * (InformationTheory.klDiv π₂ πm).toReal =
        (a : ℝ) * (InformationTheory.klDiv π₁ ρ).toReal +
          (b : ℝ) * (InformationTheory.klDiv π₂ ρ).toReal := by
    rw [InformationTheory.toReal_klDiv hmρ hint_m,
      InformationTheory.toReal_klDiv h1m hint1m,
      InformationTheory.toReal_klDiv h2m hint2m,
      InformationTheory.toReal_klDiv h1ρ hint1ρ,
      InformationTheory.toReal_klDiv h2ρ hint2ρ, hint_eq]
    simp only [probReal_univ]
    have habR : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    linear_combination (1 - ρ.real Set.univ) * habR
  have hkm : InformationTheory.klDiv πm ρ ≠ ⊤ := InformationTheory.klDiv_ne_top hmρ hint_m
  have hk1m : InformationTheory.klDiv π₁ πm ≠ ⊤ := InformationTheory.klDiv_ne_top h1m hint1m
  have hk2m : InformationTheory.klDiv π₂ πm ≠ ⊤ := InformationTheory.klDiv_ne_top h2m hint2m
  have hlhs_fin : InformationTheory.klDiv πm ρ + (a : ℝ≥0∞) * InformationTheory.klDiv π₁ πm +
      (b : ℝ≥0∞) * InformationTheory.klDiv π₂ πm ≠ ⊤ := by finiteness
  have hrhs_fin : (a : ℝ≥0∞) * InformationTheory.klDiv π₁ ρ +
      (b : ℝ≥0∞) * InformationTheory.klDiv π₂ ρ ≠ ⊤ := by finiteness
  rw [← ENNReal.ofReal_toReal hlhs_fin, ← ENNReal.ofReal_toReal hrhs_fin,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add hkm (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.coe_toReal]
  rw [hreal_eq]

private lemma klDiv_strongConvex {Ω : Type*} [MeasurableSpace Ω]
    {π₁ π₂ ρ : Measure Ω} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] [IsFiniteMeasure ρ]
    {a b : ℝ≥0} (hab : a + b = 1) :
    InformationTheory.klDiv (a • π₁ + b • π₂) ρ +
        (2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2 ≤
      (a : ℝ≥0∞) * InformationTheory.klDiv π₁ ρ +
        (b : ℝ≥0∞) * InformationTheory.klDiv π₂ ρ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb : b = 1 := by simpa using hab
    simp [hb]
  rcases eq_or_ne b 0 with rfl | hb0
  · have ha : a = 1 := by simpa using hab
    simp [ha]
  by_cases h1 : InformationTheory.klDiv π₁ ρ = ⊤
  · simp [h1, ha0]
  by_cases h2 : InformationTheory.klDiv π₂ ρ = ⊤
  · simp [h2, hb0]
  have ha : 0 < a := pos_iff_ne_zero.2 ha0
  have hb : 0 < b := pos_iff_ne_zero.2 hb0
  set πm := a • π₁ + b • π₂
  have := isProbabilityMeasure_smul_add_smul (π₁ := π₁) (π₂ := π₂) hab
  have hp1 : (b : ℝ≥0∞) ^ 2 * etvDist π₁ π₂ ^ 2 ≤ 2 * InformationTheory.klDiv π₁ πm := by
    rw [← mul_pow, ← etvDist_smul_add_smul_left π₁ π₂ hab]
    exact TauCeti.etvDist_sq_le_two_mul_klDiv
  have hp2 : (a : ℝ≥0∞) ^ 2 * etvDist π₁ π₂ ^ 2 ≤ 2 * InformationTheory.klDiv π₂ πm := by
    rw [← mul_pow, ← etvDist_smul_add_smul_right π₁ π₂ hab]
    exact TauCeti.etvDist_sq_le_two_mul_klDiv
  have htwo : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hs1 : (2⁻¹ : ℝ≥0∞) * a * b ^ 2 * etvDist π₁ π₂ ^ 2 ≤
      (a : ℝ≥0∞) * InformationTheory.klDiv π₁ πm := by
    calc (2⁻¹ : ℝ≥0∞) * a * b ^ 2 * etvDist π₁ π₂ ^ 2
        = ((2⁻¹ : ℝ≥0∞) * a) * ((b : ℝ≥0∞) ^ 2 * etvDist π₁ π₂ ^ 2) := by ring
      _ ≤ ((2⁻¹ : ℝ≥0∞) * a) * (2 * InformationTheory.klDiv π₁ πm) := by gcongr
      _ = ((2⁻¹ : ℝ≥0∞) * 2) * (a * InformationTheory.klDiv π₁ πm) := by ring
      _ = a * InformationTheory.klDiv π₁ πm := by rw [htwo, one_mul]
  have hs2 : (2⁻¹ : ℝ≥0∞) * b * a ^ 2 * etvDist π₁ π₂ ^ 2 ≤
      (b : ℝ≥0∞) * InformationTheory.klDiv π₂ πm := by
    calc (2⁻¹ : ℝ≥0∞) * b * a ^ 2 * etvDist π₁ π₂ ^ 2
        = ((2⁻¹ : ℝ≥0∞) * b) * ((a : ℝ≥0∞) ^ 2 * etvDist π₁ π₂ ^ 2) := by ring
      _ ≤ ((2⁻¹ : ℝ≥0∞) * b) * (2 * InformationTheory.klDiv π₂ πm) := by gcongr
      _ = ((2⁻¹ : ℝ≥0∞) * 2) * (b * InformationTheory.klDiv π₂ πm) := by ring
      _ = b * InformationTheory.klDiv π₂ πm := by rw [htwo, one_mul]
  have hsum : (2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2 ≤
      (a : ℝ≥0∞) * InformationTheory.klDiv π₁ πm +
        (b : ℝ≥0∞) * InformationTheory.klDiv π₂ πm := by
    calc (2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2
        = (2⁻¹ : ℝ≥0∞) * a * b * ((b : ℝ≥0∞) + a) * etvDist π₁ π₂ ^ 2 := by
          rw [← ENNReal.coe_add, add_comm b a, hab, ENNReal.coe_one, mul_one]
      _ = (2⁻¹ : ℝ≥0∞) * a * b ^ 2 * etvDist π₁ π₂ ^ 2 +
            (2⁻¹ : ℝ≥0∞) * b * a ^ 2 * etvDist π₁ π₂ ^ 2 := by ring
      _ ≤ _ := add_le_add hs1 hs2
  calc InformationTheory.klDiv πm ρ + (2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2
      ≤ InformationTheory.klDiv πm ρ +
          ((a : ℝ≥0∞) * InformationTheory.klDiv π₁ πm +
            (b : ℝ≥0∞) * InformationTheory.klDiv π₂ πm) := add_le_add le_rfl hsum
    _ = InformationTheory.klDiv πm ρ + (a : ℝ≥0∞) * InformationTheory.klDiv π₁ πm +
          (b : ℝ≥0∞) * InformationTheory.klDiv π₂ πm := by ring
    _ = (a : ℝ≥0∞) * InformationTheory.klDiv π₁ ρ +
          (b : ℝ≥0∞) * InformationTheory.klDiv π₂ ρ :=
        klDiv_convex_combination_add ha hb hab h1 h2

/-- **1-Strong convexity of the FPD / KL objective**: for probability measures
`π₁`, `π₂`, a finite ideal design `πI`, and convex weights `a + b = 1`,
`fpdObj πI (a • π₁ + b • π₂) + 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2` is at most
`a * fpdObj πI π₁ + b * fpdObj πI π₂`. -/
theorem fpdObj_strongConvex {Ω : Type*} [MeasurableSpace Ω]
    {π₁ π₂ πI : Measure Ω} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [IsFiniteMeasure πI] {a b : ℝ≥0} (hab : a + b = 1) :
    fpdObj πI (a • π₁ + b • π₂) + (2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2 ≤
      (a : ℝ≥0∞) * fpdObj πI π₁ + (b : ℝ≥0∞) * fpdObj πI π₂ := by
  simpa only [fpdObj_def] using klDiv_strongConvex (π₁ := π₁) (π₂ := π₂) (ρ := πI) hab

/-- Real-valued **1-strong convexity of `fpdObj`** with respect to `MeasureTheory.tvDist` on its
finite-value domain. -/
theorem fpdObj_strongConvex_tvDist {Ω : Type*} [MeasurableSpace Ω]
    {π₁ π₂ πI : Measure Ω} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    [IsFiniteMeasure πI] {a b : ℝ≥0} (hab : a + b = 1)
    (h1 : fpdObj πI π₁ ≠ ⊤) (h2 : fpdObj πI π₂ ≠ ⊤) :
    (fpdObj πI (a • π₁ + b • π₂)).toReal + (2⁻¹ : ℝ) * a * b * tvDist π₁ π₂ ^ 2 ≤
      (a : ℝ) * (fpdObj πI π₁).toReal + (b : ℝ) * (fpdObj πI π₂).toReal := by
  have hle := fpdObj_strongConvex (π₁ := π₁) (π₂ := π₂) (πI := πI) hab
  have hrhs_fin : (a : ℝ≥0∞) * fpdObj πI π₁ + (b : ℝ≥0∞) * fpdObj πI π₂ ≠ ⊤ := by finiteness
  have hlhs_fin : fpdObj πI (a • π₁ + b • π₂) +
      (2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top hrhs_fin hle
  have hm_fin : fpdObj πI (a • π₁ + b • π₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hlhs_fin le_self_add
  have hd_fin : (2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top hlhs_fin le_add_self
  have htoReal := ENNReal.toReal_mono hrhs_fin hle
  rw [ENNReal.toReal_add hm_fin hd_fin, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal] at htoReal
  simpa [tvDist, mul_assoc] using htoReal

/-! ### ε-Strong Convexity of Reference-Regularised Optimal Transport -/

/-- **ε-Strong convexity of reference-regularised OT**: for probability measures
`π₁`, `π₂`, a finite reference `φ`, and convex weights `a + b = 1`,
`regOTObj c ε φ (a • π₁ + b • π₂) + ε * 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2` is at most
`a * regOTObj c ε φ π₁ + b * regOTObj c ε φ π₂`. -/
theorem regOTObj_strongConvex {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) {φ π₁ π₂ : Measure (ΩS × ΩT)}
    [IsFiniteMeasure φ] [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {a b : ℝ≥0} (hab : a + b = 1) :
    regOTObj c ε φ (a • π₁ + b • π₂) +
        (ε : ℝ≥0∞) * 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2 ≤
      (a : ℝ≥0∞) * regOTObj c ε φ π₁ + (b : ℝ≥0∞) * regOTObj c ε φ π₂ := by
  have hlin : ∫⁻ z, c z ∂(a • π₁ + b • π₂) =
      (a : ℝ≥0∞) * ∫⁻ z, c z ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, c z ∂π₂ := by
    rw [lintegral_add_measure, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul,
      lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]
  have hkl := mul_le_mul_right (klDiv_strongConvex (π₁ := π₁) (π₂ := π₂) (ρ := φ) hab)
    (ε : ℝ≥0∞)
  rw [mul_add, mul_add] at hkl
  rw [regOTObj_def, regOTObj_def, regOTObj_def, hlin]
  calc (a : ℝ≥0∞) * ∫⁻ z, c z ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, c z ∂π₂ +
          (ε : ℝ≥0∞) * InformationTheory.klDiv (a • π₁ + b • π₂) φ +
          (ε : ℝ≥0∞) * 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2
      = (a : ℝ≥0∞) * ∫⁻ z, c z ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, c z ∂π₂ +
          ((ε : ℝ≥0∞) * InformationTheory.klDiv (a • π₁ + b • π₂) φ +
            (ε : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) * a * b * etvDist π₁ π₂ ^ 2)) := by ring
    _ ≤ (a : ℝ≥0∞) * ∫⁻ z, c z ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, c z ∂π₂ +
          ((ε : ℝ≥0∞) * ((a : ℝ≥0∞) * InformationTheory.klDiv π₁ φ) +
            (ε : ℝ≥0∞) * ((b : ℝ≥0∞) * InformationTheory.klDiv π₂ φ)) :=
        add_le_add le_rfl hkl
    _ = (a : ℝ≥0∞) * (∫⁻ z, c z ∂π₁ + (ε : ℝ≥0∞) * InformationTheory.klDiv π₁ φ) +
          (b : ℝ≥0∞) * (∫⁻ z, c z ∂π₂ + (ε : ℝ≥0∞) * InformationTheory.klDiv π₂ φ) := by ring

/-- Real-valued **ε-strong convexity of `regOTObj`** with respect to `MeasureTheory.tvDist` on its
finite-value domain. -/
theorem regOTObj_strongConvex_tvDist {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) {φ π₁ π₂ : Measure (ΩS × ΩT)}
    [IsFiniteMeasure φ] [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {a b : ℝ≥0} (hab : a + b = 1)
    (h1 : regOTObj c ε φ π₁ ≠ ⊤) (h2 : regOTObj c ε φ π₂ ≠ ⊤) :
    (regOTObj c ε φ (a • π₁ + b • π₂)).toReal + (ε : ℝ) * 2⁻¹ * a * b * tvDist π₁ π₂ ^ 2 ≤
      (a : ℝ) * (regOTObj c ε φ π₁).toReal + (b : ℝ) * (regOTObj c ε φ π₂).toReal := by
  have hle := regOTObj_strongConvex c ε (φ := φ) (π₁ := π₁) (π₂ := π₂) hab
  have hrhs_fin : (a : ℝ≥0∞) * regOTObj c ε φ π₁ + (b : ℝ≥0∞) * regOTObj c ε φ π₂ ≠ ⊤ := by
    finiteness
  have hlhs_fin : regOTObj c ε φ (a • π₁ + b • π₂) +
      (ε : ℝ≥0∞) * 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top hrhs_fin hle
  have hm_fin : regOTObj c ε φ (a • π₁ + b • π₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hlhs_fin le_self_add
  have hd_fin : (ε : ℝ≥0∞) * 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top hlhs_fin le_add_self
  have htoReal := ENNReal.toReal_mono hrhs_fin hle
  rw [ENNReal.toReal_add hm_fin hd_fin, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal] at htoReal
  simpa [tvDist, mul_assoc] using htoReal

private lemma isFiniteMeasure_uniformProbMeasure {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} (htop : lam Set.univ ≠ ⊤) :
    IsFiniteMeasure (uniformProbMeasure lam) := by
  rw [uniformProbMeasure_def]
  rcases eq_or_ne (lam Set.univ) 0 with h0 | h0
  · rw [Measure.measure_univ_eq_zero.1 h0, smul_zero]
    infer_instance
  · refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]
    exact ENNReal.one_lt_top

/-- **ε-Strong convexity of Boltzmann–Shannon entropy-regularised OT** on a finite reference
measure space. -/
theorem boltzmannRegOTObj_strongConvex {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (htop : lam Set.univ ≠ ⊤)
    (c : ΩS × ΩT → ℝ≥0∞) (ε : ℝ≥0) {π₁ π₂ : Measure (ΩS × ΩT)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] {a b : ℝ≥0} (hab : a + b = 1) :
    boltzmannRegOTObj lam c ε (a • π₁ + b • π₂) +
        (ε : ℝ≥0∞) * 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2 ≤
      (a : ℝ≥0∞) * boltzmannRegOTObj lam c ε π₁ +
        (b : ℝ≥0∞) * boltzmannRegOTObj lam c ε π₂ := by
  have := isFiniteMeasure_uniformProbMeasure htop
  rw [boltzmannRegOTObj_def, boltzmannRegOTObj_def, boltzmannRegOTObj_def]
  exact regOTObj_strongConvex c ε hab

/-! ### Quadratic Growth and Uniqueness over Convex Constraint Sets -/

private lemma quadratic_growth_of_strongConvex {Ω : Type*} [MeasurableSpace Ω]
    {f : Measure Ω → ℝ≥0∞} {m : ℝ≥0∞} (hm : m ≠ ⊤)
    (hstrong : ∀ ⦃π₁ π₂ : Measure Ω⦄, IsProbabilityMeasure π₁ → IsProbabilityMeasure π₂ →
      ∀ ⦃a b : ℝ≥0⦄, a + b = 1 →
        f (a • π₁ + b • π₂) + m * 2⁻¹ * a * b * etvDist π₁ π₂ ^ 2 ≤ a * f π₁ + b * f π₂)
    {K : Set (Measure Ω)} (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {π₀ π : Measure Ω} (hπ₀ : π₀ ∈ K) (hmin : IsMinOn f K π₀) (hfin : f π₀ ≠ ⊤) (hπ : π ∈ K) :
    f π₀ + m * 2⁻¹ * etvDist π₀ π ^ 2 ≤ f π := by
  by_cases hπtop : f π = ⊤
  · simp [hπtop]
  have := hK π₀ hπ₀
  have := hK π hπ
  have hd_fin : etvDist π₀ π ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (etvDist_ne_top π₀ π)
  have hinv_fin : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
  have hm2_fin : m * 2⁻¹ ≠ ⊤ := ENNReal.mul_ne_top hm hinv_fin
  have hstep : ∀ n : ℕ,
      (f π₀).toReal + (m * 2⁻¹).toReal * (1 - ((n + 2 : ℝ))⁻¹) * (etvDist π₀ π ^ 2).toReal ≤
        (f π).toReal := by
    intro n
    set t : ℝ≥0 := (n + 2 : ℝ≥0)⁻¹
    have ht0 : 0 < t := inv_pos.2 (by positivity)
    have ht1 : t ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      exact_mod_cast (by omega : 1 ≤ n + 2)
    have hab : (1 - t) + t = 1 := tsub_add_cancel_of_le ht1
    have hmix : (1 - t) • π₀ + t • π ∈ K := hconv hπ₀ hπ (1 - t).2 t.2 hab
    have hsc := hstrong (hK π₀ hπ₀) (hK π hπ) hab
    have hopt : f π₀ + m * 2⁻¹ * (1 - t) * t * etvDist π₀ π ^ 2 ≤
        ((1 - t : ℝ≥0) : ℝ≥0∞) * f π₀ + (t : ℝ≥0∞) * f π :=
      (add_le_add (hmin hmix) le_rfl).trans hsc
    have hrhs_fin : ((1 - t : ℝ≥0) : ℝ≥0∞) * f π₀ + (t : ℝ≥0∞) * f π ≠ ⊤ := by finiteness
    have htoReal := ENNReal.toReal_mono hrhs_fin hopt
    have hl_fin : m * 2⁻¹ * (1 - t) * t * etvDist π₀ π ^ 2 ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hm2_fin ENNReal.coe_ne_top)
        ENNReal.coe_ne_top) hd_fin
    rw [ENNReal.toReal_add hfin hl_fin, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_mul (a := m) (b := 2⁻¹),
      ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.2 ht1) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.coe_toReal, ENNReal.coe_toReal,
      NNReal.coe_sub ht1, NNReal.coe_one] at htoReal
    have ht0R : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 ht0
    have ht_coe : (t : ℝ) = ((n + 2 : ℝ))⁻¹ := by
      simp [t]
    rw [← ht_coe]
    have hdiff : 0 ≤ (t : ℝ) * ((f π).toReal - (f π₀).toReal -
        (m * 2⁻¹).toReal * (1 - (t : ℝ)) * (etvDist π₀ π ^ 2).toReal) := by
      linarith
    have hnonneg : 0 ≤ (f π).toReal - (f π₀).toReal -
        (m * 2⁻¹).toReal * (1 - (t : ℝ)) * (etvDist π₀ π ^ 2).toReal :=
      nonneg_of_mul_nonneg_right hdiff ht0R
    linarith
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (f π₀).toReal +
        (m * 2⁻¹).toReal * (1 - ((n + 2 : ℝ))⁻¹) * (etvDist π₀ π ^ 2).toReal)
      Filter.atTop
      (𝓝 ((f π₀).toReal + (m * 2⁻¹).toReal * (1 - 0) * (etvDist π₀ π ^ 2).toReal)) :=
    tendsto_const_nhds.add
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ (2 : ℝ)
          tendsto_natCast_atTop_atTop)))).mul tendsto_const_nhds)
  have hreal_le := le_of_tendsto hlim (Filter.Eventually.of_forall hstep)
  simp only [sub_zero, mul_one] at hreal_le
  have hofReal := ENNReal.ofReal_le_ofReal hreal_le
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin, ENNReal.ofReal_toReal hm2_fin,
    ENNReal.ofReal_toReal hd_fin, ENNReal.ofReal_toReal hπtop] at hofReal
  exact hofReal

/-- **Quadratic growth for FPD minimizers**: on a convex set `K` of probability measures with a
finite ideal design `πI`, any minimizer `π₀ ∈ fpdMinimizerSet πI K` of finite objective satisfies
`fpdObj πI π₀ + 2⁻¹ * etvDist π₀ π ^ 2 ≤ fpdObj πI π` for all `π ∈ K`. -/
theorem quadratic_growth_fpdObj_minimizer {Ω : Type*} [MeasurableSpace Ω]
    {πI : Measure Ω} [IsFiniteMeasure πI] {K : Set (Measure Ω)}
    (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {π₀ π : Measure Ω} (hπ₀ : π₀ ∈ fpdMinimizerSet πI K) (hfin : fpdObj πI π₀ ≠ ⊤)
    (hπ : π ∈ K) :
    fpdObj πI π₀ + (2⁻¹ : ℝ≥0∞) * etvDist π₀ π ^ 2 ≤ fpdObj πI π := by
  rw [mem_fpdMinimizerSet_iff, isFPDMinimizer_def] at hπ₀
  have h := quadratic_growth_of_strongConvex (f := fpdObj πI) (m := 1) ENNReal.one_ne_top
    (fun _ _ _ _ _ _ hab ↦ by
      simpa only [one_mul] using fpdObj_strongConvex (πI := πI) hab)
    hconv hK hπ₀.1 hπ₀.2 hfin hπ
  simpa only [one_mul] using h

/-- Real-valued quadratic growth for FPD minimizers in `tvDist`. -/
theorem quadratic_growth_fpdObj_minimizer_tvDist {Ω : Type*} [MeasurableSpace Ω]
    {πI : Measure Ω} [IsFiniteMeasure πI] {K : Set (Measure Ω)}
    (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {π₀ π : Measure Ω} (hπ₀ : π₀ ∈ fpdMinimizerSet πI K) (hfin₀ : fpdObj πI π₀ ≠ ⊤)
    (hπ : π ∈ K) (hfin : fpdObj πI π ≠ ⊤) :
    (fpdObj πI π₀).toReal + (2⁻¹ : ℝ) * tvDist π₀ π ^ 2 ≤ (fpdObj πI π).toReal := by
  have hπ₀' := (isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hπ₀)).1
  have := hK π₀ hπ₀'
  have := hK π hπ
  have hle := quadratic_growth_fpdObj_minimizer hconv hK hπ₀ hfin₀ hπ
  have hd_fin : (2⁻¹ : ℝ≥0∞) * etvDist π₀ π ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
      (ENNReal.pow_ne_top (etvDist_ne_top π₀ π))
  have htoReal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_add hfin₀ hd_fin, ENNReal.toReal_mul, ENNReal.toReal_pow] at htoReal
  simpa [tvDist] using htoReal

/-- **Quadratic growth for regularised OT minimizers**: on a convex set `K` of probability
measures with a finite reference `φ`, any minimizer `π₀ ∈ regOTMinimizerSet c ε φ K` of finite
objective satisfies `regOTObj c ε φ π₀ + ε * 2⁻¹ * etvDist π₀ π ^ 2 ≤ regOTObj c ε φ π`. -/
theorem quadratic_growth_regOTObj_minimizer {ΩS ΩT : Type*}
    [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {φ : Measure (ΩS × ΩT)} [IsFiniteMeasure φ]
    {K : Set (Measure (ΩS × ΩT))} (hconv : Convex ℝ≥0 K)
    (hK : ∀ γ ∈ K, IsProbabilityMeasure γ) {π₀ π : Measure (ΩS × ΩT)}
    (hπ₀ : π₀ ∈ regOTMinimizerSet c ε φ K) (hfin : regOTObj c ε φ π₀ ≠ ⊤) (hπ : π ∈ K) :
    regOTObj c ε φ π₀ + (ε : ℝ≥0∞) * 2⁻¹ * etvDist π₀ π ^ 2 ≤ regOTObj c ε φ π := by
  rw [mem_regOTMinimizerSet_iff, isRegOTMinimizer_def] at hπ₀
  exact quadratic_growth_of_strongConvex (f := regOTObj c ε φ) (m := (ε : ℝ≥0∞)) ENNReal.coe_ne_top
    (fun _ _ _ _ _ _ hab ↦ regOTObj_strongConvex c ε hab) hconv hK hπ₀.1 hπ₀.2 hfin hπ

/-- **Uniqueness of FPD minimizers**: over a convex set `K` of probability measures with a finite
ideal design `πI`, any two FPD minimizers with finite objective coincide. -/
theorem eq_of_isFPDMinimizer {Ω : Type*} [MeasurableSpace Ω]
    {πI : Measure Ω} [IsFiniteMeasure πI] {K : Set (Measure Ω)}
    (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    {π₁ π₂ : Measure Ω} (hπ₁ : π₁ ∈ fpdMinimizerSet πI K) (hπ₂ : π₂ ∈ fpdMinimizerSet πI K)
    (hfin : fpdObj πI π₁ ≠ ⊤) :
    π₁ = π₂ := by
  have hπ₁' := isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hπ₁)
  have hπ₂' := isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hπ₂)
  have := hK π₁ hπ₁'.1
  have := hK π₂ hπ₂'.1
  have hqg := quadratic_growth_fpdObj_minimizer hconv hK hπ₁ hfin hπ₂'.1
  have heq : fpdObj πI π₂ = fpdObj πI π₁ :=
    le_antisymm (hπ₂'.2 _ hπ₁'.1) (hπ₁'.2 _ hπ₂'.1)
  rw [heq] at hqg
  have h0 : (2⁻¹ : ℝ≥0∞) * etvDist π₁ π₂ ^ 2 = 0 := by
    have := (ENNReal.add_le_add_iff_left hfin).1 (hqg.trans_eq (add_zero _).symm)
    exact le_antisymm this bot_le
  rw [mul_eq_zero, pow_eq_zero_iff two_ne_zero] at h0
  exact etvDist_eq_zero_iff.1 (h0.resolve_left (by simp))

/-- Set-valued **uniqueness of FPD minimizers**: `fpdMinimizerSet πI K` is a subsingleton whenever
`K` is convex and admits a finite-KL member. -/
theorem subsingleton_fpdMinimizerSet {Ω : Type*} [MeasurableSpace Ω]
    {πI : Measure Ω} [IsFiniteMeasure πI] {K : Set (Measure Ω)}
    (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ)
    (hfin : ∃ γ ∈ K, fpdObj πI γ ≠ ⊤) :
    (fpdMinimizerSet πI K).Subsingleton := by
  obtain ⟨γ, hγK, hγfin⟩ := hfin
  intro π₁ hπ₁ π₂ hπ₂
  have hπ₁_fin : fpdObj πI π₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hγfin ((isFPDMinimizer_iff.1 (mem_fpdMinimizerSet_iff.1 hπ₁)).2 _ hγK)
  exact eq_of_isFPDMinimizer hconv hK hπ₁ hπ₂ hπ₁_fin

/-- **Uniqueness of regularised OT minimizers**: when `0 < ε`, over a convex set `K` of probability
measures with a finite reference `φ`, any two minimizers with finite objective coincide. -/
theorem eq_of_isRegOTMinimizer {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {φ : Measure (ΩS × ΩT)} [IsFiniteMeasure φ]
    {K : Set (Measure (ΩS × ΩT))} (hconv : Convex ℝ≥0 K)
    (hK : ∀ γ ∈ K, IsProbabilityMeasure γ) (hε : 0 < ε)
    {π₁ π₂ : Measure (ΩS × ΩT)}
    (hπ₁ : π₁ ∈ regOTMinimizerSet c ε φ K) (hπ₂ : π₂ ∈ regOTMinimizerSet c ε φ K)
    (hfin : regOTObj c ε φ π₁ ≠ ⊤) :
    π₁ = π₂ := by
  have hπ₁' := isRegOTMinimizer_iff.1 (mem_regOTMinimizerSet_iff.1 hπ₁)
  have hπ₂' := isRegOTMinimizer_iff.1 (mem_regOTMinimizerSet_iff.1 hπ₂)
  have := hK π₁ hπ₁'.1
  have := hK π₂ hπ₂'.1
  have hqg := quadratic_growth_regOTObj_minimizer hconv hK hπ₁ hfin hπ₂'.1
  have heq : regOTObj c ε φ π₂ = regOTObj c ε φ π₁ :=
    le_antisymm (hπ₂'.2 _ hπ₁'.1) (hπ₁'.2 _ hπ₂'.1)
  rw [heq] at hqg
  have h0 : (ε : ℝ≥0∞) * 2⁻¹ * etvDist π₁ π₂ ^ 2 = 0 := by
    have := (ENNReal.add_le_add_iff_left hfin).1 (hqg.trans_eq (add_zero _).symm)
    exact le_antisymm this bot_le
  rw [mul_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at h0
  rcases h0 with (hε0 | hinv) | hd
  · exact absurd (ENNReal.coe_eq_zero.1 hε0) hε.ne'
  · simp at hinv
  · exact etvDist_eq_zero_iff.1 hd

/-- Set-valued **uniqueness of regularised OT minimizers**: `regOTMinimizerSet c ε φ K` is a
subsingleton when `0 < ε` and `K` is convex and admits a finite-objective member. -/
theorem subsingleton_regOTMinimizerSet {ΩS ΩT : Type*}
    [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {φ : Measure (ΩS × ΩT)} [IsFiniteMeasure φ]
    {K : Set (Measure (ΩS × ΩT))} (hconv : Convex ℝ≥0 K)
    (hK : ∀ γ ∈ K, IsProbabilityMeasure γ) (hε : 0 < ε)
    (hfin : ∃ γ ∈ K, regOTObj c ε φ γ ≠ ⊤) :
    (regOTMinimizerSet c ε φ K).Subsingleton := by
  obtain ⟨γ, hγK, hγfin⟩ := hfin
  intro π₁ hπ₁ π₂ hπ₂
  have hπ₁_fin : regOTObj c ε φ π₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hγfin ((isRegOTMinimizer_iff.1 (mem_regOTMinimizerSet_iff.1 hπ₁)).2 _ hγK)
  exact eq_of_isRegOTMinimizer hconv hK hε hπ₁ hπ₂ hπ₁_fin

/-- Set-valued **uniqueness for Boltzmann–Shannon entropy-regularised OT** on a finite reference
measure space. -/
theorem subsingleton_boltzmannRegOTMinimizerSet {ΩS ΩT : Type*}
    [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (htop : lam Set.univ ≠ ⊤)
    {c : ΩS × ΩT → ℝ≥0∞} {ε : ℝ≥0} {K : Set (Measure (ΩS × ΩT))}
    (hconv : Convex ℝ≥0 K) (hK : ∀ γ ∈ K, IsProbabilityMeasure γ) (hε : 0 < ε)
    (hfin : ∃ γ ∈ K, boltzmannRegOTObj lam c ε γ ≠ ⊤) :
    (boltzmannRegOTMinimizerSet lam c ε K).Subsingleton := by
  have := isFiniteMeasure_uniformProbMeasure htop
  rw [boltzmannRegOTMinimizerSet_def]
  simp_rw [boltzmannRegOTObj_def] at hfin
  exact subsingleton_regOTMinimizerSet hconv hK hε hfin

/-! ### Almost-everywhere Uniqueness for Density Minimizers -/

private lemma convex_densityMeasure_image {Ω : Type*} [MeasurableSpace Ω] {lam : Measure Ω}
    {K : Set (Ω → ℝ)} (hconv : Convex ℝ K)
    (hK : ∀ σ ∈ K, AEMeasurable σ lam ∧ ∀ᵐ z ∂lam, 0 ≤ σ z) :
    Convex ℝ≥0 (densityMeasure lam '' K) := by
  rintro _ ⟨σ₁, hσ₁, rfl⟩ _ ⟨σ₂, hσ₂, rfl⟩ a b _ _ hab
  have hσ_mem : (a : ℝ) • σ₁ + (b : ℝ) • σ₂ ∈ K :=
    hconv hσ₁ hσ₂ a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
  refine ⟨(a : ℝ) • σ₁ + (b : ℝ) • σ₂, hσ_mem, ?_⟩
  let f₁ := (hK σ₁ hσ₁).1.ennreal_ofReal
  let f₂ := (hK σ₂ hσ₂).1.ennreal_ofReal
  have hf₁ : densityMeasure lam σ₁ = lam.withDensity (f₁.mk _) := by
    rw [densityMeasure_def]
    exact withDensity_congr_ae f₁.ae_eq_mk
  have hf₂ : densityMeasure lam σ₂ = lam.withDensity (f₂.mk _) := by
    rw [densityMeasure_def]
    exact withDensity_congr_ae f₂.ae_eq_mk
  have hcongr : densityMeasure lam ((a : ℝ) • σ₁ + (b : ℝ) • σ₂) =
      lam.withDensity ((a : ℝ≥0∞) • f₁.mk _ + (b : ℝ≥0∞) • f₂.mk _) := by
    rw [densityMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [(hK σ₁ hσ₁).2, (hK σ₂ hσ₂).2, f₁.ae_eq_mk, f₂.ae_eq_mk]
      with z hz₁ hz₂ hm₁ hm₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg hz₁) (mul_nonneg b.coe_nonneg hz₂),
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal, hm₁, hm₂]
  rw [hcongr, hf₁, hf₂, withDensity_add_left (f₁.measurable_mk.const_smul _),
    withDensity_smul _ f₁.measurable_mk, withDensity_smul _ f₂.measurable_mk]
  rfl

/-- **Almost-everywhere uniqueness of density FPD minimizers**: on a convex class `K` of
probability densities absolutely continuous with respect to a reference density `πI`, any two
minimizers agree `lam`-almost everywhere. -/
theorem ae_eq_of_mem_densityFPDMinimizerSet {Ω : Type*} [MeasurableSpace Ω]
    {lam : Measure Ω} [SigmaFinite lam] {πI : Ω → ℝ}
    (hπI : InformationTheory.IsProbDensity lam πI)
    {K : Set (Ω → ℝ)} (hconv : Convex ℝ K)
    (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ)
    (hacK : ∀ σ ∈ K, densityMeasure lam σ ≪ densityMeasure lam πI)
    (hintK : ∀ σ ∈ K, Integrable (fun z ↦ σ z * Real.log (σ z / πI z)) lam)
    {π₁ π₂ : Ω → ℝ}
    (hπ₁ : π₁ ∈ densityFPDMinimizerSet lam πI K)
    (hπ₂ : π₂ ∈ densityFPDMinimizerSet lam πI K) :
    π₁ =ᵐ[lam] π₂ := by
  have := isProbabilityMeasure_densityMeasure hπI
  have hconv_m : Convex ℝ≥0 (densityMeasure lam '' K) :=
    convex_densityMeasure_image hconv fun σ hσ ↦ ⟨(hK σ hσ).aemeasurable, (hK σ hσ).ae_nonneg⟩
  have hKm : ∀ γ ∈ densityMeasure lam '' K, IsProbabilityMeasure γ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact isProbabilityMeasure_densityMeasure (hK σ hσ)
  have hmem : ∀ {π : Ω → ℝ}, π ∈ densityFPDMinimizerSet lam πI K →
      densityMeasure lam π ∈ fpdMinimizerSet (densityMeasure lam πI) (densityMeasure lam '' K) := by
    intro π hπ
    rw [mem_densityFPDMinimizerSet_iff, isDensityFPDMinimizer_iff] at hπ
    rw [mem_fpdMinimizerSet_iff, isFPDMinimizer_iff]
    refine ⟨mem_image_of_mem _ hπ.1, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    rw [fpdObj_def, ← extDensityKL_def,
      extDensityKL_eq_ofReal_densityKL (hK π hπ.1) hπI (hacK π hπ.1) (hintK π hπ.1),
      fpdObj_def, ← extDensityKL_def,
      extDensityKL_eq_ofReal_densityKL (hK σ hσ) hπI (hacK σ hσ) (hintK σ hσ),
      densityKL_def, densityKL_def, ← densityFPDObj_def, ← densityFPDObj_def]
    exact ENNReal.ofReal_le_ofReal (hπ.2 _ hσ)
  have h1m := hmem hπ₁
  have h2m := hmem hπ₂
  have hπ₁' := isDensityFPDMinimizer_iff.1 (mem_densityFPDMinimizerSet_iff.1 hπ₁)
  have hπ₂' := isDensityFPDMinimizer_iff.1 (mem_densityFPDMinimizerSet_iff.1 hπ₂)
  have hfin : fpdObj (densityMeasure lam πI) (densityMeasure lam π₁) ≠ ⊤ := by
    rw [fpdObj_def, ← extDensityKL_def,
      extDensityKL_eq_ofReal_densityKL (hK π₁ hπ₁'.1) hπI (hacK π₁ hπ₁'.1) (hintK π₁ hπ₁'.1)]
    exact ENNReal.ofReal_ne_top
  have heq : densityMeasure lam π₁ = densityMeasure lam π₂ :=
    eq_of_isFPDMinimizer hconv_m hKm h1m h2m hfin
  rw [densityMeasure_def, densityMeasure_def,
    withDensity_eq_iff_of_sigmaFinite (hK π₁ hπ₁'.1).aemeasurable.ennreal_ofReal
      (hK π₂ hπ₂'.1).aemeasurable.ennreal_ofReal] at heq
  filter_upwards [heq, (hK π₁ hπ₁'.1).ae_nonneg, (hK π₂ hπ₂'.1).ae_nonneg] with z hz h1 h2
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).1 hz

/-- **Almost-everywhere uniqueness of density regularised OT minimizers** when `0 < ε`. -/
theorem ae_eq_of_mem_densityRegOTMinimizerSet {ΩS ΩT : Type*}
    [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} [SigmaFinite lam] {c φ : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc0 : ∀ z, 0 ≤ c z) (hε : 0 < ε) (hφ : InformationTheory.IsProbDensity lam φ)
    {K : Set (ΩS × ΩT → ℝ)} (hconv : Convex ℝ K)
    (hK : ∀ σ ∈ K, InformationTheory.IsProbDensity lam σ)
    (hacK : ∀ σ ∈ K, densityMeasure lam σ ≪ densityMeasure lam φ)
    (hintcK : ∀ σ ∈ K, Integrable (fun z ↦ c z * σ z) lam)
    (hintKLK : ∀ σ ∈ K, Integrable (fun z ↦ σ z * Real.log (σ z / φ z)) lam)
    {π₁ π₂ : ΩS × ΩT → ℝ}
    (hπ₁ : π₁ ∈ densityRegOTMinimizerSet lam c ε φ K)
    (hπ₂ : π₂ ∈ densityRegOTMinimizerSet lam c ε φ K) :
    π₁ =ᵐ[lam] π₂ := by
  have := isProbabilityMeasure_densityMeasure hφ
  have hconv_m : Convex ℝ≥0 (densityMeasure lam '' K) :=
    convex_densityMeasure_image hconv fun σ hσ ↦ ⟨(hK σ hσ).aemeasurable, (hK σ hσ).ae_nonneg⟩
  have hKm : ∀ γ ∈ densityMeasure lam '' K, IsProbabilityMeasure γ := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact isProbabilityMeasure_densityMeasure (hK σ hσ)
  have hmem : ∀ {π : ΩS × ΩT → ℝ}, π ∈ densityRegOTMinimizerSet lam c ε φ K →
      densityMeasure lam π ∈
        regOTMinimizerSet (fun z ↦ ENNReal.ofReal (c z)) ε (densityMeasure lam φ)
          (densityMeasure lam '' K) := by
    intro π hπ
    rw [mem_densityRegOTMinimizerSet_iff] at hπ
    rw [mem_regOTMinimizerSet_iff]
    exact (isRegOTMinimizer_densityMeasure_iff hc0 hφ hK hacK hintcK hintKLK
      (isDensityRegOTMinimizer_iff.1 hπ).1).2 hπ
  have hπ₁' := isDensityRegOTMinimizer_iff.1 (mem_densityRegOTMinimizerSet_iff.1 hπ₁)
  have hπ₂' := isDensityRegOTMinimizer_iff.1 (mem_densityRegOTMinimizerSet_iff.1 hπ₂)
  have hfin : regOTObj (fun z ↦ ENNReal.ofReal (c z)) ε (densityMeasure lam φ)
      (densityMeasure lam π₁) ≠ ⊤ := by
    rw [regOTObj_densityMeasure_eq hc0 hφ (hK π₁ hπ₁'.1) (hacK π₁ hπ₁'.1)
      (hintcK π₁ hπ₁'.1) (hintKLK π₁ hπ₁'.1)]
    exact ENNReal.ofReal_ne_top
  have heq : densityMeasure lam π₁ = densityMeasure lam π₂ :=
    eq_of_isRegOTMinimizer hconv_m hKm hε (hmem hπ₁) (hmem hπ₂) hfin
  rw [densityMeasure_def, densityMeasure_def,
    withDensity_eq_iff_of_sigmaFinite (hK π₁ hπ₁'.1).aemeasurable.ennreal_ofReal
      (hK π₂ hπ₂'.1).aemeasurable.ennreal_ofReal] at heq
  filter_upwards [heq, (hK π₁ hπ₁'.1).ae_nonneg, (hK π₂ hπ₂'.1).ae_nonneg] with z hz h1 h2
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).1 hz

/-! ### Existence and Uniqueness on `couplingSet μ ν` -/

/-- **Existence and uniqueness of the FPD minimizer on `couplingSet μ ν`**: for a probability
measure `μ` and a finite ideal design `πI`, whenever some coupling has finite KL divergence against
`πI`, there exists a unique FPD minimizer in `couplingSet μ ν`. -/
theorem existsUnique_fpdMinimizer_couplingSet {ΩS ΩT : Type*}
    [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {πI : Measure (ΩS × ΩT)} [IsFiniteMeasure πI]
    (hfin : ∃ γ ∈ couplingSet μ ν, InformationTheory.klDiv γ πI ≠ ⊤) :
    ∃! π, π ∈ fpdMinimizerSet πI (couplingSet μ ν) := by
  obtain ⟨γ, hγ, hγfin⟩ := hfin
  have hS : TauCeti.schroedingerValue πI μ ν ≠ ⊤ :=
    ne_top_of_le_ne_top hγfin (TauCeti.schroedingerValue_le_klDiv (mem_couplingSet_iff.1 hγ) πI)
  obtain ⟨π, ⟨hπ, hπval⟩, huniq⟩ := TauCeti.existsUnique_isCoupling_klDiv_eq_schroedingerValue hS
  refine ⟨π, mem_fpdMinimizerSet_iff.2 (isFPDMinimizer_iff.2 ⟨mem_couplingSet_iff.2 hπ, ?_⟩),
    fun σ hσ ↦ ?_⟩
  · intro σ hσ
    rw [fpdObj_def, fpdObj_def, hπval]
    exact TauCeti.schroedingerValue_le_klDiv (mem_couplingSet_iff.1 hσ) πI
  · dsimp only at hσ
    rw [mem_fpdMinimizerSet_iff, isFPDMinimizer_iff] at hσ
    refine huniq σ ⟨mem_couplingSet_iff.1 hσ.1, ?_⟩
    have hle := hσ.2 _ (mem_couplingSet_iff.2 hπ)
    rw [fpdObj_def, fpdObj_def, hπval] at hle
    exact le_antisymm hle (TauCeti.schroedingerValue_le_klDiv (mem_couplingSet_iff.1 hσ.1) πI)

/-- Existence and uniqueness of the FPD minimizer for the extended Gibbs measure
`extendedGibbsMeasure φ c ε` on `couplingSet μ ν` whenever some coupling has finite `klDiv · φ`
and finite transport cost. -/
theorem existsUnique_fpdMinimizer_extendedGibbsMeasure_couplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hfin : ∃ γ ∈ couplingSet μ ν,
      InformationTheory.klDiv γ φ ≠ ⊤ ∧ ∫⁻ z, ENNReal.ofReal (c z) ∂γ ≠ ⊤) :
    ∃! π, π ∈ fpdMinimizerSet (extendedGibbsMeasure φ c ε) (couplingSet μ ν) := by
  have := isProbabilityMeasure_extendedGibbsMeasure (φ := φ) hc_meas hc (NNReal.coe_pos.2 hε)
  obtain ⟨γ, hγ, hγkl, hγc⟩ := hfin
  have hγ_prob : IsProbabilityMeasure γ := (mem_couplingSet_iff.1 hγ).isProbabilityMeasure
  refine existsUnique_fpdMinimizer_couplingSet ⟨γ, hγ, ?_⟩
  rw [← fpdObj_def (extendedGibbsMeasure φ c ε) γ]
  exact (fpdObj_extendedGibbsMeasure_ne_top_iff (π := γ) (φ := φ) hc_meas hc
    (NNReal.coe_pos.2 hε)).2 ⟨hγkl, hγc⟩

/-- Unconditional existence and uniqueness of the FPD minimizer for the product-reference
extended Gibbs measure `extendedGibbsMeasure (μ.prod ν) c ε` when `c` has finite product
integral. -/
theorem existsUnique_fpdMinimizer_extendedGibbsMeasure_prod_couplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hc_int : ∫⁻ z, ENNReal.ofReal (c z) ∂μ.prod ν ≠ ⊤) :
    ∃! π, π ∈ fpdMinimizerSet (extendedGibbsMeasure (μ.prod ν) c ε) (couplingSet μ ν) := by
  refine existsUnique_fpdMinimizer_extendedGibbsMeasure_couplingSet hc_meas hc hε
    ⟨μ.prod ν, prod_mem_couplingSet μ ν, ?_, hc_int⟩
  simp [InformationTheory.klDiv_self]

/-- Existence and uniqueness of the regularised OT minimizer on `couplingSet μ ν`. -/
theorem existsUnique_regOTMinimizer_couplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {φ : Measure (ΩS × ΩT)} [IsProbabilityMeasure φ]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hfin : ∃ γ ∈ couplingSet μ ν,
      InformationTheory.klDiv γ φ ≠ ⊤ ∧ ∫⁻ z, ENNReal.ofReal (c z) ∂γ ≠ ⊤) :
    ∃! π, π ∈ regOTMinimizerSet (fun z ↦ ENNReal.ofReal (c z)) ε φ (couplingSet μ ν) := by
  rw [← fpdMinimizerSet_extendedGibbsMeasure_couplingSet_eq hc_meas hc hε]
  exact existsUnique_fpdMinimizer_extendedGibbsMeasure_couplingSet hc_meas hc hε hfin

/-- Existence and uniqueness of the Boltzmann–Shannon entropy-regularised OT minimizer on
`couplingSet μ ν` for a nonzero finite reference space. -/
theorem existsUnique_boltzmannRegOTMinimizer_couplingSet
    {ΩS ΩT : Type*} [MeasurableSpace ΩS] [MeasurableSpace ΩT]
    {lam : Measure (ΩS × ΩT)} (h0 : lam Set.univ ≠ 0) (htop : lam Set.univ ≠ ⊤)
    {μ : Measure ΩS} {ν : Measure ΩT} [IsProbabilityMeasure μ]
    {c : ΩS × ΩT → ℝ} {ε : ℝ≥0}
    (hc_meas : Measurable c) (hc : ∀ z, 0 ≤ c z) (hε : 0 < ε)
    (hfin : ∃ γ ∈ couplingSet μ ν,
      InformationTheory.klDiv γ (uniformProbMeasure lam) ≠ ⊤ ∧
        ∫⁻ z, ENNReal.ofReal (c z) ∂γ ≠ ⊤) :
    ∃! π, π ∈ boltzmannRegOTMinimizerSet lam (fun z ↦ ENNReal.ofReal (c z)) ε
      (couplingSet μ ν) := by
  have := isProbabilityMeasure_uniformProbMeasure h0 htop
  rw [boltzmannRegOTMinimizerSet_def]
  exact existsUnique_regOTMinimizer_couplingSet (φ := uniformProbMeasure lam) hc_meas hc hε hfin

end Papers.arxiv_2212_13912
