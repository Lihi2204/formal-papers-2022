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
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Composite-Null E-Statistics, Mixtures, Weak Duality, and Group-Invariant REGROW

This module develops composite-null e-statistics, worst-case growth-rate optimality (GROW),
relative GROW (REGROW), Bayes mixture measures, weak Kullback–Leibler–GROW duality, and the
group-invariant equivalence between GROW and REGROW:

1. **Composite-null e-statistics, GROW, and REGROW**: `IsCompositeEStatistic`, reciprocal Markov
   type-I error control, optional-continuation product closure (`mul_compProd`,
   `mul_of_condExp_le_one`), `HasLogGrowth`, `growObjective`, `oracleBestGrowth`,
   `relGrowObjective`, `IsGrowEStatistic`, and `IsRelGrowEStatistic`.
2. **Mixtures and weak KL–GROW duality**: `mixtureMeasure κ π = κ ∘ₘ π`, e-variable preservation
   under mixtures, single-measure KL log-growth bounds, unconditional weak duality, and witness
   packaging (`ghk_duality_of_witness`) for strong KL–GROW duality.
3. **Group-invariant kernels, KL quasi-invariance, and GROW ⇔ REGROW**: `IsGroupInvariantKernel`,
   `klDiv_map_measurableEquiv`, `IsGroupInvariantKernel.map_mixtureMeasure_smul`,
   `klDiv_mixtureMeasure_quasiInvariant`, `iInf_klDiv_mixtureMeasure_eq_of_isGroupInvariantKernel`,
   `oracleBestGrowth_eq_of_isGroupInvariantKernel`, and `isRelGrowEStatistic_iff_isGrowEStatistic`.

## Main declarations

- `Papers.«arxiv-2208.07610».isEVariable_of_lintegral_ofReal_le_one`.
- `Papers.«arxiv-2208.07610».IsCompositeEStatistic`,
  `Papers.«arxiv-2208.07610».IsCompositeEStatistic.isEVariable`,
  `Papers.«arxiv-2208.07610».IsCompositeEStatistic.measureReal_one_div_le`,
  `Papers.«arxiv-2208.07610».IsCompositeEStatistic.mul_compProd`,
  `Papers.«arxiv-2208.07610».IsCompositeEStatistic.mul_of_condExp_le_one`.
- `Papers.«arxiv-2208.07610».HasLogGrowth`, `Papers.«arxiv-2208.07610».growObjective`,
  `Papers.«arxiv-2208.07610».oracleBestGrowth`, `Papers.«arxiv-2208.07610».relGrowObjective`,
  `Papers.«arxiv-2208.07610».IsGrowEStatistic`, `Papers.«arxiv-2208.07610».IsRelGrowEStatistic`.
- `Papers.«arxiv-2208.07610».mixtureMeasure`,
  `Papers.«arxiv-2208.07610».IsCompositeEStatistic.isEVariable_mixtureMeasure`,
  `Papers.«arxiv-2208.07610».ofReal_integral_log_le_klDiv`,
  `Papers.«arxiv-2208.07610».integral_log_le_toReal_klDiv`,
  `Papers.«arxiv-2208.07610».oracleBestGrowth_nonneg`,
  `Papers.«arxiv-2208.07610».integral_log_le_oracleBestGrowth`,
  `Papers.«arxiv-2208.07610».oracleBestGrowth_le_toReal_klDiv`,
  `Papers.«arxiv-2208.07610».oracleBestGrowth_le_toReal_klDiv_mixtureMeasure`,
  `Papers.«arxiv-2208.07610».iInf_ereal_integral_log_le_toReal_klDiv_mixtureMeasure`,
  `Papers.«arxiv-2208.07610».growObjective_le_toReal_klDiv_mixtureMeasure`,
  `Papers.«arxiv-2208.07610».ghk_duality_of_witness`.
- `Papers.«arxiv-2208.07610».IsGroupInvariantKernel`,
  `Papers.«arxiv-2208.07610».klDiv_map_measurableEquiv`,
  `Papers.«arxiv-2208.07610».IsGroupInvariantKernel.map_mixtureMeasure_smul`,
  `Papers.«arxiv-2208.07610».klDiv_mixtureMeasure_quasiInvariant`,
  `Papers.«arxiv-2208.07610».iInf_klDiv_mixtureMeasure_eq_of_isGroupInvariantKernel`,
  `Papers.«arxiv-2208.07610».oracleBestGrowth_eq_of_isGroupInvariantKernel`,
  `Papers.«arxiv-2208.07610».isRelGrowEStatistic_iff_isGrowEStatistic`.

## Source correspondence

From `HaarPaper.tex` (`arXiv:2208.07610`):

- `\label{eq:def_evalue_intro}`, `\label{sec:motivation}`: `IsCompositeEStatistic`,
  `IsCompositeEStatistic.measureReal_one_div_le`, `IsCompositeEStatistic.mul_compProd`,
  `IsCompositeEStatistic.mul_of_condExp_le_one`.
- `\label{eq:grow_objective}`, `\label{eq:relative_grow_objective}`: `HasLogGrowth`,
  `growObjective`, `oracleBestGrowth`, `relGrowObjective`, `IsGrowEStatistic`,
  `IsRelGrowEStatistic`.
- `\label{eq:kl_is_quasi_invariant}`, `\label{eq:baby_kl_duality}`, `\label{prop:relgrow_is_grow}`:
  `IsGroupInvariantKernel`, `klDiv_mixtureMeasure_quasiInvariant`,
  `iInf_klDiv_mixtureMeasure_eq_of_isGroupInvariantKernel`,
  `oracleBestGrowth_eq_of_isGroupInvariantKernel`, `isRelGrowEStatistic_iff_isGrowEStatistic`.

-/

@[expose] public section

open Filter Function Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2208_07610

/-! ### Utility lemmas -/

section Helpers

/-- A `μ`-almost everywhere strongly measurable, `μ`-almost everywhere nonnegative real function
whose `ENNReal.ofReal` Lebesgue integral under `μ` is at most `1` is an e-variable under `μ`. -/
lemma isEVariable_of_lintegral_ofReal_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → ℝ} (hmeas : AEStronglyMeasurable T μ) (hnn : 0 ≤ᵐ[μ] T)
    (hlint : ∫⁻ x, ENNReal.ofReal (T x) ∂μ ≤ 1) : IsEVariable T μ := by
  have hint : Integrable T μ := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr_ae (hnn.mono fun _ hx ↦ Real.eNorm_eq_ofReal hx)]
    exact hlint.trans_lt ENNReal.one_lt_top
  refine ⟨hint, hnn, ?_⟩
  rw [← ENNReal.ofReal_one] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1
    ((ofReal_integral_eq_lintegral_ofReal hint hnn) ▸ hlint)

private lemma ereal_coe_iInf_eq {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hf : BddBelow (range f)) :
    ((⨅ i, f i : ℝ) : EReal) = ⨅ i, ((f i : ℝ) : EReal) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.coe_le_coe_iff.2 (ciInf_le hf i)) ?_
  rcases eq_or_ne (⨅ i, ((f i : ℝ) : EReal)) ⊥ with hbot | hbot
  · rw [hbot]; exact bot_le
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have htop : (⨅ i, ((f i : ℝ) : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top (f i₀)) (iInf_le _ i₀)
    set r : ℝ := (⨅ i, ((f i : ℝ) : EReal)).toReal
    have hr : ((r : ℝ) : EReal) = ⨅ i, ((f i : ℝ) : EReal) := EReal.coe_toReal htop hbot
    rw [← hr, EReal.coe_le_coe_iff]
    refine le_ciInf fun i ↦ EReal.coe_le_coe_iff.1 ?_
    rw [hr]; exact iInf_le _ i

end Helpers

/-! ### Composite-null e-statistics, growth rates, GROW, and REGROW -/

section CompositeEStatistic

variable {Θ₀ Θ₁ Ω : Type*} [MeasurableSpace Ω]

/-- A real statistic `T : Ω → ℝ` is a *composite-null e-statistic* for a null family
`P : Θ₀ → Measure Ω` if `T` is an e-variable under every `P θ₀`. -/
def IsCompositeEStatistic (P : Θ₀ → Measure Ω) (T : Ω → ℝ) : Prop :=
  ∀ θ₀, IsEVariable T (P θ₀)

lemma isCompositeEStatistic_def (P : Θ₀ → Measure Ω) (T : Ω → ℝ) :
    IsCompositeEStatistic P T = ∀ θ₀, IsEVariable T (P θ₀) := rfl

@[simp, grind =]
lemma isCompositeEStatistic_iff {P : Θ₀ → Measure Ω} {T : Ω → ℝ} :
    IsCompositeEStatistic P T ↔ ∀ θ₀, IsEVariable T (P θ₀) := Iff.rfl

/-- Every composite-null e-statistic is an e-variable under each member `P θ₀`. -/
protected lemma IsCompositeEStatistic.isEVariable {P : Θ₀ → Measure Ω} {T : Ω → ℝ}
    (h : IsCompositeEStatistic P T) (θ₀ : Θ₀) : IsEVariable T (P θ₀) := h θ₀

/-- Every composite-null e-statistic is `P θ₀`-almost everywhere nonnegative for each `θ₀`. -/
protected lemma IsCompositeEStatistic.ae_nonneg {P : Θ₀ → Measure Ω} {T : Ω → ℝ}
    (h : IsCompositeEStatistic P T) (θ₀ : Θ₀) : 0 ≤ᵐ[P θ₀] T := (h θ₀).ae_nonneg

/-- Every composite-null e-statistic is `P θ₀`-integrable for each `θ₀`. -/
protected lemma IsCompositeEStatistic.integrable {P : Θ₀ → Measure Ω} {T : Ω → ℝ}
    (h : IsCompositeEStatistic P T) (θ₀ : Θ₀) : Integrable T (P θ₀) := (h θ₀).integrable

/-- Every composite-null e-statistic has expectation at most `1` under each `P θ₀`. -/
protected lemma IsCompositeEStatistic.integral_le_one {P : Θ₀ → Measure Ω} {T : Ω → ℝ}
    (h : IsCompositeEStatistic P T) (θ₀ : Θ₀) : ∫ x, T x ∂(P θ₀) ≤ 1 := (h θ₀).integral_le_one

/-- Type-I error control (`ℝ≥0∞` form) for a composite-null e-statistic at threshold `1 / α`. -/
theorem IsCompositeEStatistic.measure_one_div_le {P : Θ₀ → Measure Ω} {T : Ω → ℝ}
    (h : IsCompositeEStatistic P T) (θ₀ : Θ₀) {α : ℝ} (hα : 0 < α) :
    P θ₀ {x | 1 / α ≤ T x} ≤ ENNReal.ofReal α := (h θ₀).measure_one_div_le hα

/-- Type-I error control (real-measure form) for a composite-null e-statistic at `1 / α`. -/
theorem IsCompositeEStatistic.measureReal_one_div_le {P : Θ₀ → Measure Ω} {T : Ω → ℝ}
    (h : IsCompositeEStatistic P T) (θ₀ : Θ₀) {α : ℝ} (hα : 0 < α) :
    (P θ₀).real {x | 1 / α ≤ T x} ≤ α := (h θ₀).measureReal_one_div_le hα

/-- The constant zero function is a composite-null e-statistic for any family `P`. -/
lemma isCompositeEStatistic_zero (P : Θ₀ → Measure Ω) : IsCompositeEStatistic P 0 :=
  fun θ₀ ↦ isEVariable_zero (P θ₀)

/-- The constant one function is a composite-null e-statistic for any probability family `P`. -/
lemma isCompositeEStatistic_one (P : Θ₀ → Measure Ω) [∀ θ₀, IsProbabilityMeasure (P θ₀)] :
    IsCompositeEStatistic P 1 := fun θ₀ ↦ isEVariable_one (P θ₀)

/-- **Optional-continuation product closure (two-stage experiment form)**: if `T₁` is a measurable
composite-null e-statistic for `P₁` and `T₂ x₁` is a conditional e-variable under `κ₂ θ₀ x₁` for
every `θ₀, x₁`, then `(x₁, x₂) ↦ T₁ x₁ * T₂ x₁ x₂` is a composite-null e-statistic for
`θ₀ ↦ P₁ θ₀ ⊗ₘ κ₂ θ₀`. -/
theorem IsCompositeEStatistic.mul_compProd {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Θ₀ → Measure Ω₁} [∀ θ₀, SFinite (P₁ θ₀)]
    {κ₂ : Θ₀ → Kernel Ω₁ Ω₂} [∀ θ₀, IsSFiniteKernel (κ₂ θ₀)]
    {T₁ : Ω₁ → ℝ} {T₂ : Ω₁ → Ω₂ → ℝ}
    (hT₁_meas : Measurable T₁) (hT₂_meas : Measurable T₂.uncurry)
    (hT₁ : IsCompositeEStatistic P₁ T₁)
    (hT₂ : ∀ θ₀ x₁, IsEVariable (T₂ x₁) (κ₂ θ₀ x₁)) :
    IsCompositeEStatistic (fun θ₀ ↦ P₁ θ₀ ⊗ₘ κ₂ θ₀) (fun p ↦ T₁ p.1 * T₂ p.1 p.2) := by
  intro θ₀
  have hprod_meas : Measurable fun p : Ω₁ × Ω₂ ↦ T₁ p.1 * T₂ p.1 p.2 :=
    (hT₁_meas.comp measurable_fst).mul hT₂_meas
  have hnn : 0 ≤ᵐ[P₁ θ₀ ⊗ₘ κ₂ θ₀] fun p ↦ T₁ p.1 * T₂ p.1 p.2 := by
    change ∀ᵐ p ∂(P₁ θ₀ ⊗ₘ κ₂ θ₀), 0 ≤ T₁ p.1 * T₂ p.1 p.2
    rw [Measure.ae_compProd_iff (measurableSet_le measurable_const hprod_meas)]
    filter_upwards [(hT₁ θ₀).ae_nonneg] with x₁ hx₁
    filter_upwards [(hT₂ θ₀ x₁).ae_nonneg] with x₂ hx₂ using mul_nonneg hx₁ hx₂
  refine isEVariable_of_lintegral_ofReal_le_one hprod_meas.aestronglyMeasurable hnn ?_
  have hof : Measurable fun p : Ω₁ × Ω₂ ↦ ENNReal.ofReal (T₁ p.1 * T₂ p.1 p.2) :=
    ENNReal.measurable_ofReal.comp hprod_meas
  rw [Measure.lintegral_compProd hof]
  have hinner : ∀ᵐ x₁ ∂(P₁ θ₀),
      ∫⁻ x₂, ENNReal.ofReal (T₁ x₁ * T₂ x₁ x₂) ∂(κ₂ θ₀ x₁) ≤ ENNReal.ofReal (T₁ x₁) := by
    filter_upwards [(hT₁ θ₀).ae_nonneg] with x₁ hx₁
    have heq : (fun x₂ ↦ ENNReal.ofReal (T₁ x₁ * T₂ x₁ x₂)) =
        fun x₂ ↦ ENNReal.ofReal (T₁ x₁) * ENNReal.ofReal (T₂ x₁ x₂) := by
      ext x₂; exact ENNReal.ofReal_mul hx₁
    have hmeas₂ : Measurable fun x₂ ↦ ENNReal.ofReal (T₂ x₁ x₂) :=
      ENNReal.measurable_ofReal.comp (hT₂_meas.comp (measurable_const.prodMk measurable_id))
    rw [heq, lintegral_const_mul _ hmeas₂,
      ← ofReal_integral_eq_lintegral_ofReal (hT₂ θ₀ x₁).integrable (hT₂ θ₀ x₁).ae_nonneg]
    calc ENNReal.ofReal (T₁ x₁) * ENNReal.ofReal (∫ x₂, T₂ x₁ x₂ ∂(κ₂ θ₀ x₁))
        ≤ ENNReal.ofReal (T₁ x₁) * ENNReal.ofReal 1 := by
          gcongr; exact (hT₂ θ₀ x₁).integral_le_one
      _ = ENNReal.ofReal (T₁ x₁) := by simp
  calc ∫⁻ x₁, ∫⁻ x₂, ENNReal.ofReal (T₁ x₁ * T₂ x₁ x₂) ∂(κ₂ θ₀ x₁) ∂(P₁ θ₀)
      ≤ ∫⁻ x₁, ENNReal.ofReal (T₁ x₁) ∂(P₁ θ₀) := lintegral_mono_ae hinner
    _ = ENNReal.ofReal (∫ x₁, T₁ x₁ ∂(P₁ θ₀)) :=
        (ofReal_integral_eq_lintegral_ofReal (hT₁ θ₀).integrable (hT₁ θ₀).ae_nonneg).symm
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (hT₁ θ₀).integral_le_one
    _ = 1 := ENNReal.ofReal_one

/-- A statistic `T : Ω → ℝ` has *well-defined finite expected log-growth* under `μ` if `0 < T`
holds `μ`-a.e. (guarding against `Real.log 0 = 0`) and `log ∘ T` is `μ`-integrable. -/
def HasLogGrowth (μ : Measure Ω) (T : Ω → ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 < T x) ∧ Integrable (fun x ↦ Real.log (T x)) μ

lemma hasLogGrowth_def (μ : Measure Ω) (T : Ω → ℝ) :
    HasLogGrowth μ T = ((∀ᵐ x ∂μ, 0 < T x) ∧ Integrable (fun x ↦ Real.log (T x)) μ) := rfl

@[simp, grind =]
lemma hasLogGrowth_iff {μ : Measure Ω} {T : Ω → ℝ} :
    HasLogGrowth μ T ↔ (∀ᵐ x ∂μ, 0 < T x) ∧ Integrable (fun x ↦ Real.log (T x)) μ := Iff.rfl

/-- Projection to strict positivity almost everywhere. -/
protected lemma HasLogGrowth.ae_pos {μ : Measure Ω} {T : Ω → ℝ} (h : HasLogGrowth μ T) :
    ∀ᵐ x ∂μ, 0 < T x := h.1

/-- Projection to integrability of `Real.log ∘ T`. -/
protected lemma HasLogGrowth.integrable_log {μ : Measure Ω} {T : Ω → ℝ} (h : HasLogGrowth μ T) :
    Integrable (fun x ↦ Real.log (T x)) μ := h.2

/-- The constant one statistic has well-defined finite log-growth under any measure `μ`. -/
lemma hasLogGrowth_one (μ : Measure Ω) : HasLogGrowth μ 1 :=
  ⟨ae_of_all _ fun _ ↦ zero_lt_one, by simp⟩

/-- Worst-case expected log-growth objective `⨅ θ₁, ∫ x, Real.log (T x) ∂(Q θ₁)`. -/
noncomputable def growObjective (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) : ℝ :=
  ⨅ θ₁, ∫ x, Real.log (T x) ∂(Q θ₁)

lemma growObjective_def (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) :
    growObjective Q T = ⨅ θ₁, ∫ x, Real.log (T x) ∂(Q θ₁) := rfl

/-- Oracle best expected log-growth achievable against `Q` by measurable composite-null
e-statistics for `P` with well-defined log-growth under `Q`. -/
noncomputable def oracleBestGrowth (P : Θ₀ → Measure Ω) (Q : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic P T ∧ HasLogGrowth Q T ∧
    r = ∫ x, Real.log (T x) ∂Q}

lemma oracleBestGrowth_def (P : Θ₀ → Measure Ω) (Q : Measure Ω) :
    oracleBestGrowth P Q =
      sSup {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic P T ∧ HasLogGrowth Q T ∧
        r = ∫ x, Real.log (T x) ∂Q} := rfl

/-- Relative GROW objective `⨅ θ₁, (∫ x, Real.log (T x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁))`. -/
noncomputable def relGrowObjective (P : Θ₀ → Measure Ω) (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) : ℝ :=
  ⨅ θ₁, (∫ x, Real.log (T x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁))

lemma relGrowObjective_def (P : Θ₀ → Measure Ω) (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) :
    relGrowObjective P Q T = ⨅ θ₁, (∫ x, Real.log (T x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁)) := rfl

/-- A measurable statistic `T` is *worst-case growth-rate optimal (GROW)* for testing `P` against
`Q` if `T` is a composite-null e-statistic with well-defined log-growth under every `Q θ₁` whose
worst-case expected log-growth (in `EReal`) dominates that of every measurable composite-null
e-statistic with well-defined log-growth. -/
def IsGrowEStatistic (P : Θ₀ → Measure Ω) (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) : Prop :=
  Measurable T ∧ IsCompositeEStatistic P T ∧ (∀ θ₁, HasLogGrowth (Q θ₁) T) ∧
    ∀ T' : Ω → ℝ, Measurable T' → IsCompositeEStatistic P T' → (∀ θ₁, HasLogGrowth (Q θ₁) T') →
      (⨅ θ₁, ((∫ x, Real.log (T' x) ∂(Q θ₁) : ℝ) : EReal)) ≤
        ⨅ θ₁, ((∫ x, Real.log (T x) ∂(Q θ₁) : ℝ) : EReal)

lemma isGrowEStatistic_def (P : Θ₀ → Measure Ω) (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) :
    IsGrowEStatistic P Q T =
      (Measurable T ∧ IsCompositeEStatistic P T ∧ (∀ θ₁, HasLogGrowth (Q θ₁) T) ∧
        ∀ T' : Ω → ℝ, Measurable T' → IsCompositeEStatistic P T' →
          (∀ θ₁, HasLogGrowth (Q θ₁) T') →
          (⨅ θ₁, ((∫ x, Real.log (T' x) ∂(Q θ₁) : ℝ) : EReal)) ≤
            ⨅ θ₁, ((∫ x, Real.log (T x) ∂(Q θ₁) : ℝ) : EReal)) := rfl

@[simp, grind =]
lemma isGrowEStatistic_iff {P : Θ₀ → Measure Ω} {Q : Θ₁ → Measure Ω} {T : Ω → ℝ} :
    IsGrowEStatistic P Q T ↔
      Measurable T ∧ IsCompositeEStatistic P T ∧ (∀ θ₁, HasLogGrowth (Q θ₁) T) ∧
        ∀ T' : Ω → ℝ, Measurable T' → IsCompositeEStatistic P T' →
          (∀ θ₁, HasLogGrowth (Q θ₁) T') →
          (⨅ θ₁, ((∫ x, Real.log (T' x) ∂(Q θ₁) : ℝ) : EReal)) ≤
            ⨅ θ₁, ((∫ x, Real.log (T x) ∂(Q θ₁) : ℝ) : EReal) := Iff.rfl

/-- A measurable statistic `T` is *relatively GROW (REGROW)* for testing `P` against `Q` if `T` is
a composite-null e-statistic with well-defined log-growth under every `Q θ₁` whose worst-case
expected log-growth regret relative to `oracleBestGrowth P (Q θ₁)` (in `EReal`) dominates that of
every measurable composite-null e-statistic with well-defined log-growth. -/
def IsRelGrowEStatistic (P : Θ₀ → Measure Ω) (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) : Prop :=
  Measurable T ∧ IsCompositeEStatistic P T ∧ (∀ θ₁, HasLogGrowth (Q θ₁) T) ∧
    ∀ T' : Ω → ℝ, Measurable T' → IsCompositeEStatistic P T' → (∀ θ₁, HasLogGrowth (Q θ₁) T') →
      (⨅ θ₁, ((∫ x, Real.log (T' x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁) : ℝ) : EReal)) ≤
        ⨅ θ₁, ((∫ x, Real.log (T x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁) : ℝ) : EReal)

lemma isRelGrowEStatistic_def (P : Θ₀ → Measure Ω) (Q : Θ₁ → Measure Ω) (T : Ω → ℝ) :
    IsRelGrowEStatistic P Q T =
      (Measurable T ∧ IsCompositeEStatistic P T ∧ (∀ θ₁, HasLogGrowth (Q θ₁) T) ∧
        ∀ T' : Ω → ℝ, Measurable T' → IsCompositeEStatistic P T' →
          (∀ θ₁, HasLogGrowth (Q θ₁) T') →
          (⨅ θ₁, ((∫ x, Real.log (T' x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁) : ℝ) : EReal)) ≤
            ⨅ θ₁, ((∫ x, Real.log (T x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁) : ℝ) : EReal)) := rfl

@[simp, grind =]
lemma isRelGrowEStatistic_iff {P : Θ₀ → Measure Ω} {Q : Θ₁ → Measure Ω} {T : Ω → ℝ} :
    IsRelGrowEStatistic P Q T ↔
      Measurable T ∧ IsCompositeEStatistic P T ∧ (∀ θ₁, HasLogGrowth (Q θ₁) T) ∧
        ∀ T' : Ω → ℝ, Measurable T' → IsCompositeEStatistic P T' →
          (∀ θ₁, HasLogGrowth (Q θ₁) T') →
          (⨅ θ₁, ((∫ x, Real.log (T' x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁) : ℝ) : EReal)) ≤
            ⨅ θ₁, ((∫ x, Real.log (T x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁) : ℝ) : EReal) := Iff.rfl

/-- Real-valued comparison for a GROW e-statistic against any bounded-below competitor on a
nonempty alternative index set. -/
theorem IsGrowEStatistic.growObjective_le [Nonempty Θ₁] {P : Θ₀ → Measure Ω} {Q : Θ₁ → Measure Ω}
    {T T' : Ω → ℝ} (hT : IsGrowEStatistic P Q T)
    (hT'_meas : Measurable T') (hT'_e : IsCompositeEStatistic P T')
    (hT'_log : ∀ θ₁, HasLogGrowth (Q θ₁) T')
    (hbdd : BddBelow (range fun θ₁ ↦ ∫ x, Real.log (T x) ∂(Q θ₁)))
    (hbdd' : BddBelow (range fun θ₁ ↦ ∫ x, Real.log (T' x) ∂(Q θ₁))) :
    growObjective Q T' ≤ growObjective Q T := by
  rw [growObjective_def, growObjective_def, ← EReal.coe_le_coe_iff,
    ereal_coe_iInf_eq hbdd', ereal_coe_iInf_eq hbdd]
  exact hT.2.2.2 T' hT'_meas hT'_e hT'_log

/-- Real-valued comparison for a relatively GROW e-statistic against any bounded-below competitor
on a nonempty alternative index set. -/
theorem IsRelGrowEStatistic.relGrowObjective_le [Nonempty Θ₁] {P : Θ₀ → Measure Ω}
    {Q : Θ₁ → Measure Ω} {T T' : Ω → ℝ} (hT : IsRelGrowEStatistic P Q T)
    (hT'_meas : Measurable T') (hT'_e : IsCompositeEStatistic P T')
    (hT'_log : ∀ θ₁, HasLogGrowth (Q θ₁) T')
    (hbdd : BddBelow (range fun θ₁ ↦ ∫ x, Real.log (T x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁)))
    (hbdd' : BddBelow (range fun θ₁ ↦ ∫ x, Real.log (T' x) ∂(Q θ₁) - oracleBestGrowth P (Q θ₁))) :
    relGrowObjective P Q T' ≤ relGrowObjective P Q T := by
  rw [relGrowObjective_def, relGrowObjective_def, ← EReal.coe_le_coe_iff,
    ereal_coe_iInf_eq hbdd', ereal_coe_iInf_eq hbdd]
  exact hT.2.2.2 T' hT'_meas hT'_e hT'_log

end CompositeEStatistic

section CondExpContinuation

/-- **Optional-continuation product closure (conditional-expectation form)**: if `T₁` is an
`m`-strongly measurable composite-null e-statistic for `P` and `T₂` is `P θ₀`-a.e. nonnegative with
`(P θ₀)[T₂ | m] ≤ 1` for every `θ₀`, then `T₁ * T₂` is a composite-null e-statistic for `P`. -/
theorem IsCompositeEStatistic.mul_of_condExp_le_one {Θ₀ Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Θ₀ → Measure Ω} [∀ θ₀, SigmaFinite ((P θ₀).trim hm)]
    {T₁ T₂ : Ω → ℝ} (hT₁_meas : StronglyMeasurable[m] T₁)
    (hT₁ : IsCompositeEStatistic P T₁)
    (hT₂_nn : ∀ θ₀, 0 ≤ᵐ[P θ₀] T₂) (hT₂_int : ∀ θ₀, Integrable T₂ (P θ₀))
    (hprod_int : ∀ θ₀, Integrable (T₁ * T₂) (P θ₀))
    (hcond : ∀ θ₀, (P θ₀)[T₂ | m] ≤ᵐ[P θ₀] 1) :
    IsCompositeEStatistic P (T₁ * T₂) := by
  intro θ₀
  refine ⟨hprod_int θ₀, (hT₁ θ₀).ae_nonneg.mp ((hT₂_nn θ₀).mono fun _ h₂ h₁ ↦ mul_nonneg h₁ h₂), ?_⟩
  have hpull := condExp_mul_of_stronglyMeasurable_left hT₁_meas (hprod_int θ₀) (hT₂_int θ₀)
  have hle : (P θ₀)[T₁ * T₂ | m] ≤ᵐ[P θ₀] T₁ := by
    filter_upwards [hpull, (hT₁ θ₀).ae_nonneg, hcond θ₀] with x hpx hx₁ hx₂
    rw [hpx]; exact (mul_le_mul_of_nonneg_left hx₂ hx₁).trans_eq (mul_one _)
  calc ∫ x, (T₁ * T₂) x ∂(P θ₀)
      = ∫ x, (P θ₀)[T₁ * T₂ | m] x ∂(P θ₀) := (integral_condExp hm).symm
    _ ≤ ∫ x, T₁ x ∂(P θ₀) := integral_mono_ae integrable_condExp (hT₁ θ₀).integrable hle
    _ ≤ 1 := (hT₁ θ₀).integral_le_one

end CondExpContinuation

/-! ### Mixtures (Bayes marginals) and weak KL–GROW duality -/

section SingleMeasureBounds

variable {Θ₀ Ω : Type*} [MeasurableSpace Ω]

/-- **Single-measure KL–e-variable bound (`ℝ≥0∞` form)**: for probability measures `μ` and `ν`,
any e-variable `T` under `μ` with well-defined log-growth under `ν` satisfies
`ENNReal.ofReal (∫ x, Real.log (T x) ∂ν) ≤ klDiv ν μ`. -/
theorem ofReal_integral_log_le_klDiv {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : Ω → ℝ} (hT : IsEVariable T μ) (hlog : HasLogGrowth ν T) :
    ENNReal.ofReal (∫ x, Real.log (T x) ∂ν) ≤ klDiv ν μ := by
  let s : Set Ω := {x | 0 < T x}
  have hind_eq : s.indicator (fun x ↦ Real.exp (Real.log (T x))) =ᵐ[μ] T := by
    filter_upwards [hT.ae_nonneg] with x hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs, Real.exp_log hxs]
    · exact (Set.indicator_of_notMem hxs _).trans (le_antisymm (not_lt.1 hxs) hx).symm
  have hind_int : Integrable (s.indicator fun x ↦ Real.exp (Real.log (T x))) μ :=
    hT.integrable.congr hind_eq.symm
  have hdv := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv hlog.ae_pos
    hlog.integrable_log hind_int
  have hsub_nonpos : ∫ x, (s.indicator (fun x ↦ Real.exp (Real.log (T x))) x - 1) ∂μ ≤ 0 := by
    rw [integral_sub hind_int (integrable_const 1), integral_congr_ae hind_eq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_nonpos]
    exact hT.integral_le_one
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hdv

/-- **Single-measure KL–e-variable bound (real form)**: when `klDiv ν μ ≠ ⊤`, every e-variable `T`
under `μ` with well-defined log-growth under `ν` satisfies
`∫ x, Real.log (T x) ∂ν ≤ (klDiv ν μ).toReal`. -/
theorem integral_log_le_toReal_klDiv {μ ν : Measure Ω} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {T : Ω → ℝ} (hT : IsEVariable T μ) (hlog : HasLogGrowth ν T)
    (hfin : klDiv ν μ ≠ ⊤) :
    ∫ x, Real.log (T x) ∂ν ≤ (klDiv ν μ).toReal := by
  have h := ofReal_integral_log_le_klDiv hT hlog
  by_cases hpos : 0 ≤ ∫ x, Real.log (T x) ∂ν
  · rw [← ENNReal.toReal_ofReal hpos]; exact ENNReal.toReal_mono hfin h
  · exact (not_le.1 hpos).le.trans ENNReal.toReal_nonneg

private lemma oracleSet_nonempty {P : Θ₀ → Measure Ω} [∀ θ₀, IsProbabilityMeasure (P θ₀)]
    (Q : Measure Ω) :
    {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic P T ∧ HasLogGrowth Q T ∧
      r = ∫ x, Real.log (T x) ∂Q}.Nonempty :=
  ⟨0, 1, measurable_const, isCompositeEStatistic_one P, hasLogGrowth_one Q, by simp⟩

private lemma oracleSet_bddAbove {P : Θ₀ → Measure Ω} [∀ θ₀, IsProbabilityMeasure (P θ₀)]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {θ₀ : Θ₀} (hfin : klDiv Q (P θ₀) ≠ ⊤) :
    BddAbove {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic P T ∧ HasLogGrowth Q T ∧
      r = ∫ x, Real.log (T x) ∂Q} :=
  ⟨(klDiv Q (P θ₀)).toReal, by
    rintro r ⟨T, -, hTe, hTlog, rfl⟩; exact integral_log_le_toReal_klDiv (hTe θ₀) hTlog hfin⟩

/-- When some null member has finite KL divergence from `Q`, `oracleBestGrowth P Q ≥ 0`. -/
theorem oracleBestGrowth_nonneg {P : Θ₀ → Measure Ω} [∀ θ₀, IsProbabilityMeasure (P θ₀)]
    {Q : Measure Ω} [IsProbabilityMeasure Q] (hfin : ∃ θ₀, klDiv Q (P θ₀) ≠ ⊤) :
    0 ≤ oracleBestGrowth P Q := by
  obtain ⟨θ₀, hθ₀⟩ := hfin
  rw [oracleBestGrowth_def]
  exact le_csSup (oracleSet_bddAbove hθ₀) ⟨1, measurable_const, isCompositeEStatistic_one P,
    hasLogGrowth_one Q, by simp⟩

/-- Every measurable composite-null e-statistic with well-defined log-growth under `Q` has expected
log-growth at most `oracleBestGrowth P Q` whenever some null member has finite KL from `Q`. -/
theorem integral_log_le_oracleBestGrowth {P : Θ₀ → Measure Ω} [∀ θ₀, IsProbabilityMeasure (P θ₀)]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT : IsCompositeEStatistic P T) (hlog : HasLogGrowth Q T)
    (hfin : ∃ θ₀, klDiv Q (P θ₀) ≠ ⊤) :
    ∫ x, Real.log (T x) ∂Q ≤ oracleBestGrowth P Q := by
  obtain ⟨θ₀, hθ₀⟩ := hfin
  rw [oracleBestGrowth_def]
  exact le_csSup (oracleSet_bddAbove hθ₀) ⟨T, hT_meas, hT, hlog, rfl⟩

/-- `oracleBestGrowth P Q` is bounded above by `(klDiv Q (P θ₀)).toReal` whenever
`klDiv Q (P θ₀) ≠ ⊤`. -/
theorem oracleBestGrowth_le_toReal_klDiv {P : Θ₀ → Measure Ω} [∀ θ₀, IsProbabilityMeasure (P θ₀)]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {θ₀ : Θ₀} (hfin : klDiv Q (P θ₀) ≠ ⊤) :
    oracleBestGrowth P Q ≤ (klDiv Q (P θ₀)).toReal := by
  rw [oracleBestGrowth_def]
  exact csSup_le (oracleSet_nonempty Q) fun _ ⟨_, _, hTe, hTlog, hr⟩ ↦
    hr ▸ integral_log_le_toReal_klDiv (hTe θ₀) hTlog hfin

private lemma integrable_pos_log_of_isEVariable {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT : IsEVariable T μ) (hpos : ∀ᵐ x ∂ν, 0 < T x)
    (hfin : klDiv ν μ ≠ ⊤) :
    Integrable (fun x ↦ max (Real.log (T x)) 0) ν := by
  obtain ⟨hνμ, hllr⟩ := klDiv_ne_top_iff.1 hfin
  have hkl_int : Integrable (fun x ↦ klFun (ν.rnDeriv μ x).toReal) μ :=
    (integrable_klFun_rnDeriv_iff hνμ).2 hllr
  let s : Set Ω := {x | 0 < T x}
  let g : Ω → ℝ := s.indicator (fun x ↦ max (Real.log (T x)) 0)
  have hg_meas : Measurable g :=
    (hT_meas.log.max measurable_const).indicator (measurableSet_lt measurable_const hT_meas)
  have hdom : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal * g x) μ := by
    refine (hkl_int.add hT.integrable).mono'
      (((Measure.measurable_rnDeriv ν μ).ennreal_toReal.mul hg_meas).aestronglyMeasurable) ?_
    filter_upwards [hT.ae_nonneg] with x hx
    have hgx_nn : 0 ≤ g x := Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hgx_nn)]
    dsimp only [g, Pi.add_apply]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
      have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
        (x := (ν.rnDeriv μ x).toReal) ENNReal.toReal_nonneg (max (Real.log (T x)) 0)
      have hexp : Real.exp (max (Real.log (T x)) 0) - 1 ≤ T x := by
        rcases le_total (Real.log (T x)) 0 with hle | hle
        · rw [max_eq_right hle, Real.exp_zero, sub_self]; exact hx
        · rw [max_eq_left hle, Real.exp_log hxs]; linarith
      linarith
    · rw [Set.indicator_of_notMem hxs, mul_zero]
      exact add_nonneg (klFun_nonneg ENNReal.toReal_nonneg) hx
  exact ((integrable_toReal_rnDeriv_mul_iff hνμ).1 hdom).congr
    (hpos.mono fun x hx ↦ Set.indicator_of_mem hx _)

end SingleMeasureBounds

section MixturesAndWeakDuality

variable {Θ Θ₀ Θ₁ Ω 𝒱 : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]
  [MeasurableSpace Ω] [MeasurableSpace 𝒱]

/-- The *Bayes marginal (mixture) measure* associated with a kernel `κ : Kernel Θ Ω` and a prior
`π : Measure Θ`, defined by kernel-measure composition `κ ∘ₘ π`. -/
noncomputable def mixtureMeasure (κ : Kernel Θ Ω) (π : Measure Θ) : Measure Ω :=
  κ ∘ₘ π

lemma mixtureMeasure_def (κ : Kernel Θ Ω) (π : Measure Θ) :
    mixtureMeasure κ π = κ ∘ₘ π := rfl

@[simp, grind =]
lemma mixtureMeasure_apply (κ : Kernel Θ Ω) (π : Measure Θ) {s : Set Ω} (hs : MeasurableSet s) :
    mixtureMeasure κ π s = ∫⁻ θ, κ θ s ∂π :=
  Measure.bind_apply hs κ.aemeasurable

@[simp, grind =]
lemma mixtureMeasure_dirac (κ : Kernel Θ Ω) (θ : Θ) :
    mixtureMeasure κ (Measure.dirac θ) = κ θ :=
  Measure.dirac_bind (Kernel.measurable κ) θ

@[simp, grind =]
lemma mixtureMeasure_add (κ : Kernel Θ Ω) (π₁ π₂ : Measure Θ) :
    mixtureMeasure κ (π₁ + π₂) = mixtureMeasure κ π₁ + mixtureMeasure κ π₂ :=
  Measure.comp_add

@[simp, grind =]
lemma mixtureMeasure_smul (κ : Kernel Θ Ω) (a : ℝ≥0∞) (π : Measure Θ) :
    mixtureMeasure κ (a • π) = a • mixtureMeasure κ π :=
  Measure.comp_smul a

@[simp]
lemma mixtureMeasure_nnreal_smul (κ : Kernel Θ Ω) (a : ℝ≥0) (π : Measure Θ) :
    mixtureMeasure κ (a • π) = a • mixtureMeasure κ π := by
  change mixtureMeasure κ ((a : ℝ≥0∞) • π) = (a : ℝ≥0∞) • mixtureMeasure κ π
  exact mixtureMeasure_smul κ (a : ℝ≥0∞) π

/-- Pushforward of a mixture measure along a measurable map `f` equals the mixture of `κ.map f`. -/
lemma mixtureMeasure_map (κ : Kernel Θ Ω) (π : Measure Θ) {f : Ω → 𝒱} (hf : Measurable f) :
    (mixtureMeasure κ π).map f = mixtureMeasure (κ.map f) π :=
  Measure.map_comp π κ hf

/-- A mixture of a Markov kernel under a probability prior is a probability measure. -/
instance isProbabilityMeasure_mixtureMeasure (κ : Kernel Θ Ω) (π : Measure Θ)
    [IsMarkovKernel κ] [IsProbabilityMeasure π] :
    IsProbabilityMeasure (mixtureMeasure κ π) := by
  rw [mixtureMeasure_def]; infer_instance

/-- A mixture of a finite kernel under a finite prior is a finite measure. -/
instance isFiniteMeasure_mixtureMeasure (κ : Kernel Θ Ω) (π : Measure Θ)
    [IsFiniteKernel κ] [IsFiniteMeasure π] :
    IsFiniteMeasure (mixtureMeasure κ π) := by
  rw [mixtureMeasure_def]; infer_instance

/-- Every composite-null e-statistic for `κ₀` that is a.e. strongly measurable under
`mixtureMeasure κ₀ π₀` is an e-variable under `mixtureMeasure κ₀ π₀` for any probability prior
`π₀`. -/
theorem IsCompositeEStatistic.isEVariable_mixtureMeasure {κ₀ : Kernel Θ₀ Ω}
    {π₀ : Measure Θ₀} [IsProbabilityMeasure π₀] {T : Ω → ℝ}
    (hT : IsCompositeEStatistic κ₀ T)
    (hT_meas : AEStronglyMeasurable T (mixtureMeasure κ₀ π₀)) :
    IsEVariable T (mixtureMeasure κ₀ π₀) := by
  set T₀ := hT_meas.mk T
  have hT₀_meas : Measurable T₀ := hT_meas.stronglyMeasurable_mk.measurable
  have hT_eq : T =ᵐ[mixtureMeasure κ₀ π₀] T₀ := hT_meas.ae_eq_mk
  have hT₀_e : ∀ᵐ θ₀ ∂π₀, IsEVariable T₀ (κ₀ θ₀) :=
    (Measure.ae_ae_of_ae_comp hT_eq).mono fun θ₀ hθ₀ ↦ (hT θ₀).congr hθ₀
  have hnn₀ : 0 ≤ᵐ[mixtureMeasure κ₀ π₀] T₀ :=
    Measure.ae_comp_of_ae_ae (measurableSet_le measurable_const hT₀_meas)
      (hT₀_e.mono fun _ h ↦ h.ae_nonneg)
  have hlint : ∫⁻ x, ENNReal.ofReal (T₀ x) ∂(mixtureMeasure κ₀ π₀) ≤ 1 := by
    have hof : AEMeasurable (fun x ↦ ENNReal.ofReal (T₀ x)) (κ₀ ∘ₘ π₀) :=
      (ENNReal.measurable_ofReal.comp hT₀_meas).aemeasurable
    rw [mixtureMeasure_def, Measure.lintegral_bind κ₀.aemeasurable hof]
    calc ∫⁻ θ₀, ∫⁻ x, ENNReal.ofReal (T₀ x) ∂(κ₀ θ₀) ∂π₀
        ≤ ∫⁻ _θ₀, (1 : ℝ≥0∞) ∂π₀ := by
          refine lintegral_mono_ae (hT₀_e.mono fun θ₀ hθ₀ ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal hθ₀.integrable hθ₀.ae_nonneg,
            ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hθ₀.integral_le_one
      _ = 1 := by simp
  exact (isEVariable_of_lintegral_ofReal_le_one hT₀_meas.aestronglyMeasurable hnn₀ hlint).congr
    hT_eq.symm

/-- `oracleBestGrowth κ₀ Q` is bounded above by `(klDiv Q (mixtureMeasure κ₀ π₀)).toReal` for every
probability prior `π₀` with finite KL divergence. -/
theorem oracleBestGrowth_le_toReal_klDiv_mixtureMeasure {κ₀ : Kernel Θ₀ Ω} [IsMarkovKernel κ₀]
    {π₀ : Measure Θ₀} [IsProbabilityMeasure π₀] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hfin : klDiv Q (mixtureMeasure κ₀ π₀) ≠ ⊤) :
    oracleBestGrowth κ₀ Q ≤ (klDiv Q (mixtureMeasure κ₀ π₀)).toReal := by
  rw [oracleBestGrowth_def]
  exact csSup_le (oracleSet_nonempty Q) fun _ ⟨_, hTm, hTe, hTlog, hr⟩ ↦
    hr ▸ integral_log_le_toReal_klDiv (hTe.isEVariable_mixtureMeasure hTm.aestronglyMeasurable)
      hTlog hfin

/-- **Weak KL–GROW duality (`EReal` form)**: for Markov kernels `κ₀, κ₁`, probability priors
`π₀, π₁` with finite mixture KL divergence, and any measurable composite-null e-statistic `T` with
well-defined log-growth under every `κ₁ θ₁`, the worst-case expected log-growth is at most
`(klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)).toReal`. -/
theorem iInf_ereal_integral_log_le_toReal_klDiv_mixtureMeasure
    {κ₀ : Kernel Θ₀ Ω} [IsMarkovKernel κ₀] {κ₁ : Kernel Θ₁ Ω} [IsMarkovKernel κ₁]
    {π₀ : Measure Θ₀} [IsProbabilityMeasure π₀] {π₁ : Measure Θ₁} [IsProbabilityMeasure π₁]
    {T : Ω → ℝ} (hT_meas : Measurable T) (hT : IsCompositeEStatistic κ₀ T)
    (hlog : ∀ θ₁, HasLogGrowth (κ₁ θ₁) T)
    (hfin : klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀) ≠ ⊤) :
    (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) ≤
      ((klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)).toReal : EReal) := by
  set μ := mixtureMeasure κ₀ π₀
  set ν := mixtureMeasure κ₁ π₁
  have hTμ : IsEVariable T μ := hT.isEVariable_mixtureMeasure hT_meas.aestronglyMeasurable
  have hpos_ν : ∀ᵐ x ∂ν, 0 < T x :=
    Measure.ae_comp_of_ae_ae (measurableSet_lt measurable_const hT_meas)
      (ae_of_all _ fun θ₁ ↦ (hlog θ₁).ae_pos)
  rcases eq_or_ne (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) ⊥ with hbot | hbot
  · rw [hbot]; exact bot_le
  obtain ⟨θ₀⟩ := nonempty_of_isProbabilityMeasure π₁
  have htop : (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ θ₀)
  set c := (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)).toReal
  have hc_eq : ((c : ℝ) : EReal) = ⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal) :=
    EReal.coe_toReal htop hbot
  have hc_le : ∀ θ₁, c ≤ ∫ x, Real.log (T x) ∂(κ₁ θ₁) := fun θ₁ ↦
    EReal.coe_le_coe_iff.1 (hc_eq ▸ iInf_le _ θ₁)
  rw [← hc_eq, EReal.coe_le_coe_iff]
  let fpos : Ω → ℝ := fun x ↦ max (Real.log (T x)) 0
  let fneg : Ω → ℝ := fun x ↦ max (-Real.log (T x)) 0
  have hfpos_int : Integrable fpos ν := integrable_pos_log_of_isEVariable hT_meas hTμ hpos_ν hfin
  have hfpos_meas : Measurable fpos := hT_meas.log.max measurable_const
  have hfneg_meas : Measurable fneg := hT_meas.log.neg.max measurable_const
  have hfneg_lint_lt : ∫⁻ x, ENNReal.ofReal (fneg x) ∂ν < ⊤ := by
    have hsplit : ∀ θ₁, ∫⁻ x, ENNReal.ofReal (fneg x) ∂(κ₁ θ₁) ≤
        (∫⁻ x, ENNReal.ofReal (fpos x) ∂(κ₁ θ₁)) + ENNReal.ofReal |c| := by
      intro θ₁
      have hpos_i : Integrable fpos (κ₁ θ₁) := (hlog θ₁).integrable_log.pos_part
      have hneg_i : Integrable fneg (κ₁ θ₁) := (hlog θ₁).integrable_log.neg_part
      have hpos_nn : 0 ≤ᵐ[κ₁ θ₁] fpos := ae_of_all _ fun _ ↦ le_max_right _ _
      have hneg_nn : 0 ≤ᵐ[κ₁ θ₁] fneg := ae_of_all _ fun _ ↦ le_max_right _ _
      have hint_le : ∫ x, fneg x ∂(κ₁ θ₁) ≤ (∫ x, fpos x ∂(κ₁ θ₁)) + |c| := by
        have h1 : ∫ x, fpos x ∂(κ₁ θ₁) - ∫ x, fneg x ∂(κ₁ θ₁) = ∫ x, Real.log (T x) ∂(κ₁ θ₁) := by
          rw [← integral_sub hpos_i hneg_i]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only [fpos, fneg]; rcases le_total (Real.log (T x)) 0 with h | h <;> simp [h])
        linarith [hc_le θ₁, neg_le_abs c]
      rw [← ofReal_integral_eq_lintegral_ofReal hneg_i hneg_nn,
        ← ofReal_integral_eq_lintegral_ofReal hpos_i hpos_nn,
        ← ENNReal.ofReal_add (integral_nonneg_of_ae hpos_nn) (abs_nonneg c)]
      exact ENNReal.ofReal_le_ofReal hint_le
    have hof_neg : AEMeasurable (fun x ↦ ENNReal.ofReal (fneg x)) (κ₁ ∘ₘ π₁) :=
      (ENNReal.measurable_ofReal.comp hfneg_meas).aemeasurable
    have hof_pos : AEMeasurable (fun x ↦ ENNReal.ofReal (fpos x)) (κ₁ ∘ₘ π₁) :=
      (ENNReal.measurable_ofReal.comp hfpos_meas).aemeasurable
    rw [show ν = κ₁ ∘ₘ π₁ from rfl, Measure.lintegral_bind κ₁.aemeasurable hof_neg]
    calc ∫⁻ θ₁, ∫⁻ x, ENNReal.ofReal (fneg x) ∂(κ₁ θ₁) ∂π₁
        ≤ ∫⁻ θ₁, ((∫⁻ x, ENNReal.ofReal (fpos x) ∂(κ₁ θ₁)) + ENNReal.ofReal |c|) ∂π₁ :=
          lintegral_mono hsplit
      _ = (∫⁻ θ₁, ∫⁻ x, ENNReal.ofReal (fpos x) ∂(κ₁ θ₁) ∂π₁) + ENNReal.ofReal |c| := by
          rw [lintegral_add_right _ measurable_const]; simp
      _ = (∫⁻ x, ENNReal.ofReal (fpos x) ∂ν) + ENNReal.ofReal |c| := by
          rw [show ν = κ₁ ∘ₘ π₁ from rfl, Measure.lintegral_bind κ₁.aemeasurable hof_pos]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨by
          rw [← ofReal_integral_eq_lintegral_ofReal hfpos_int
            (ae_of_all _ fun _ ↦ le_max_right _ _)]
          exact ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hfneg_int : Integrable fneg ν := by
    refine ⟨hfneg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun x ↦ ‖fneg x‖ₑ) = fun x ↦ ENNReal.ofReal (fneg x) by
      ext x; exact Real.eNorm_eq_ofReal (le_max_right _ _)]
    exact hfneg_lint_lt
  have hlog_ν : Integrable (fun x ↦ Real.log (T x)) ν :=
    (hfpos_int.sub hfneg_int).congr (ae_of_all _ fun x ↦ by
      dsimp only [fpos, fneg]; rcases le_total (Real.log (T x)) 0 with h | h <;> simp [h])
  have hν_eq : ν = (κ₁ ∘ₖ Kernel.const Unit π₁) () := by
    rw [show ν = κ₁ ∘ₘ π₁ from rfl, Measure.comp_eq_comp_const_apply]
  have hlog_comp : Integrable (fun x ↦ Real.log (T x)) ((κ₁ ∘ₖ Kernel.const Unit π₁) ()) :=
    hν_eq ▸ hlog_ν
  have hfubini : ∫ x, Real.log (T x) ∂ν = ∫ θ₁, ∫ x, Real.log (T x) ∂(κ₁ θ₁) ∂π₁ := by
    rw [hν_eq, Kernel.integral_comp hlog_comp, Kernel.const_apply]
  have hint_θ₁ : Integrable (fun θ₁ ↦ ∫ x, Real.log (T x) ∂(κ₁ θ₁)) π₁ := by
    simpa only [Kernel.const_apply] using hlog_comp.integral_comp
  have hc_le_ν : c ≤ ∫ x, Real.log (T x) ∂ν := by
    rw [hfubini]
    calc c = ∫ _θ₁, c ∂π₁ := by simp
      _ ≤ ∫ θ₁, ∫ x, Real.log (T x) ∂(κ₁ θ₁) ∂π₁ :=
          integral_mono (integrable_const c) hint_θ₁ hc_le
  exact hc_le_ν.trans (integral_log_le_toReal_klDiv hTμ ⟨hpos_ν, hlog_ν⟩ hfin)

/-- **Weak KL–GROW duality (real form)**: when the range of expected log-growths is bounded below,
`growObjective κ₁ T ≤ (klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)).toReal`. -/
theorem growObjective_le_toReal_klDiv_mixtureMeasure
    {κ₀ : Kernel Θ₀ Ω} [IsMarkovKernel κ₀] {κ₁ : Kernel Θ₁ Ω} [IsMarkovKernel κ₁]
    {π₀ : Measure Θ₀} [IsProbabilityMeasure π₀] {π₁ : Measure Θ₁} [IsProbabilityMeasure π₁]
    {T : Ω → ℝ} (hT_meas : Measurable T) (hT : IsCompositeEStatistic κ₀ T)
    (hlog : ∀ θ₁, HasLogGrowth (κ₁ θ₁) T)
    (hbdd : BddBelow (range fun θ₁ ↦ ∫ x, Real.log (T x) ∂(κ₁ θ₁)))
    (hfin : klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀) ≠ ⊤) :
    growObjective κ₁ T ≤ (klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)).toReal := by
  have := nonempty_of_isProbabilityMeasure π₁
  rw [growObjective_def, ← EReal.coe_le_coe_iff, ereal_coe_iInf_eq hbdd]
  exact iInf_ereal_integral_log_le_toReal_klDiv_mixtureMeasure hT_meas hT hlog hfin

/-- **KL–GROW strong duality from an achieving candidate**: if the infimum of mixture KL divergences
equals a finite value `klDiv QsV PsV` and `Tstar` is a measurable composite-null e-statistic with
well-defined log-growth at least `(klDiv QsV PsV).toReal` under every `κ₁ θ₁`, then `Tstar` is a
GROW e-statistic achieving `growObjective κ₁ Tstar = (klDiv QsV PsV).toReal` (for `Nonempty Θ₁`)
and the `EReal` KL–GROW minimax duality identity. -/
theorem ghk_duality_of_witness
    {κ₀ : Kernel Θ₀ Ω} [IsMarkovKernel κ₀] {κ₁ : Kernel Θ₁ Ω} [IsMarkovKernel κ₁]
    {PsV QsV : Measure 𝒱} {Tstar : Ω → ℝ}
    (hfin : klDiv QsV PsV ≠ ⊤)
    (hinf : (⨅ (π₀ : Measure Θ₀) (_ : IsProbabilityMeasure π₀)
        (π₁ : Measure Θ₁) (_ : IsProbabilityMeasure π₁),
      klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) = klDiv QsV PsV)
    (hT_meas : Measurable Tstar) (hT_e : IsCompositeEStatistic κ₀ Tstar)
    (hT_log : ∀ θ₁, HasLogGrowth (κ₁ θ₁) Tstar)
    (hT_ge : ∀ θ₁, (klDiv QsV PsV).toReal ≤ ∫ x, Real.log (Tstar x) ∂(κ₁ θ₁)) :
    IsGrowEStatistic κ₀ κ₁ Tstar ∧
      (Nonempty Θ₁ → growObjective κ₁ Tstar = (klDiv QsV PsV).toReal) ∧
      (⨆ (T : Ω → ℝ) (_ : Measurable T) (_ : IsCompositeEStatistic κ₀ T)
          (_ : ∀ θ₁, HasLogGrowth (κ₁ θ₁) T),
        ⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) =
        ((klDiv QsV PsV).toReal : EReal) := by
  have hupper : ∀ T : Ω → ℝ, Measurable T → IsCompositeEStatistic κ₀ T →
      (∀ θ₁, HasLogGrowth (κ₁ θ₁) T) →
      (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) ≤
        ((klDiv QsV PsV).toReal : EReal) := by
    intro T hTm hTe hTl
    have hε_le : ∀ ε : ℝ, 0 < ε →
        (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) ≤
          (((klDiv QsV PsV).toReal + ε : ℝ) : EReal) := by
      intro ε hε
      have hlt : (⨅ (π₀ : Measure Θ₀) (_ : IsProbabilityMeasure π₀)
          (π₁ : Measure Θ₁) (_ : IsProbabilityMeasure π₁),
          klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)) <
            klDiv QsV PsV + ENNReal.ofReal ε := by
        rw [hinf]; exact ENNReal.lt_add_right hfin (ENNReal.ofReal_pos.2 hε).ne'
      have hex : ∃ (π₀ : Measure Θ₀) (_ : IsProbabilityMeasure π₀)
          (π₁ : Measure Θ₁) (_ : IsProbabilityMeasure π₁),
          klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀) <
            klDiv QsV PsV + ENNReal.ofReal ε := by simpa only [iInf_lt_iff] using hlt
      obtain ⟨π₀, hπ₀, π₁, hπ₁, hkl_lt⟩ := hex
      have hkl_fin : klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀) ≠ ⊤ :=
        ne_top_of_lt (hkl_lt.trans_le (ENNReal.add_lt_top.2
          ⟨hfin.lt_top, ENNReal.ofReal_lt_top⟩).le)
      have htoReal : (klDiv (mixtureMeasure κ₁ π₁) (mixtureMeasure κ₀ π₀)).toReal ≤
          (klDiv QsV PsV).toReal + ε := by
        have hle := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) hkl_lt.le
        rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at hle
      exact (iInf_ereal_integral_log_le_toReal_klDiv_mixtureMeasure
        (π₀ := π₀) (π₁ := π₁) hTm hTe hTl hkl_fin).trans (EReal.coe_le_coe_iff.2 htoReal)
    cases hx : (⨅ θ₁, ((∫ x, Real.log (T x) ∂(κ₁ θ₁) : ℝ) : EReal)) with
    | bot => exact bot_le
    | top =>
      have h1 := hε_le 1 zero_lt_one
      rw [hx] at h1
      exact absurd (top_le_iff.1 h1) (EReal.coe_ne_top _)
    | coe r =>
      exact EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.1 (hx ▸ hε_le ε hε))
  have hT_inf_ge : ((klDiv QsV PsV).toReal : EReal) ≤
      ⨅ θ₁, ((∫ x, Real.log (Tstar x) ∂(κ₁ θ₁) : ℝ) : EReal) :=
    le_iInf fun θ₁ ↦ EReal.coe_le_coe_iff.2 (hT_ge θ₁)
  have hT_inf_eq : (⨅ θ₁, ((∫ x, Real.log (Tstar x) ∂(κ₁ θ₁) : ℝ) : EReal)) =
      ((klDiv QsV PsV).toReal : EReal) :=
    le_antisymm (hupper Tstar hT_meas hT_e hT_log) hT_inf_ge
  refine ⟨⟨hT_meas, hT_e, hT_log, fun T' hTm hTe hTl ↦ (hupper T' hTm hTe hTl).trans hT_inf_ge⟩,
    fun hne ↦ ?_, le_antisymm (iSup₂_le fun T hTm ↦ iSup₂_le fun hTe hTl ↦ hupper T hTm hTe hTl) ?_⟩
  · have hbdd : BddBelow (range fun θ₁ ↦ ∫ x, Real.log (Tstar x) ∂(κ₁ θ₁)) :=
      ⟨(klDiv QsV PsV).toReal, by rintro _ ⟨θ₁, rfl⟩; exact hT_ge θ₁⟩
    rw [growObjective_def, ← EReal.coe_eq_coe_iff, ereal_coe_iInf_eq hbdd, hT_inf_eq]
  · exact hT_inf_eq.symm.trans_le <|
      le_iSup_of_le Tstar <| le_iSup_of_le hT_meas <|
        le_iSup_of_le hT_e <| le_iSup (fun _ ↦ _) hT_log

end MixturesAndWeakDuality

/-! ### Group-invariant kernels, KL quasi-invariance, and GROW ⇔ REGROW -/

section GroupInvariance

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]

/-- A kernel `κ : Kernel G Ω` is *group-invariant* if `(κ h).map (g • ·) = κ (g * h)` for all
`g, h : G`. -/
def IsGroupInvariantKernel (κ : Kernel G Ω) : Prop :=
  ∀ g h : G, (κ h).map (g • ·) = κ (g * h)

lemma isGroupInvariantKernel_def (κ : Kernel G Ω) :
    IsGroupInvariantKernel κ = ∀ g h : G, (κ h).map (g • ·) = κ (g * h) := rfl

@[simp, grind =]
lemma isGroupInvariantKernel_iff {κ : Kernel G Ω} :
    IsGroupInvariantKernel κ ↔ ∀ g h : G, (κ h).map (g • ·) = κ (g * h) := Iff.rfl

/-- Invariance of Kullback–Leibler divergence under a measurable equivalence. -/
theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  simpa [Measure.map_map e.symm.measurable e.measurable] using
    klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

/-- Pushing forward a mixture of a group-invariant kernel by `a • ·` shifts the prior by left
multiplication `a * ·`. -/
theorem IsGroupInvariantKernel.map_mixtureMeasure_smul [MeasurableConstSMul G Ω]
    [MeasurableMul₂ G] {κ : Kernel G Ω} (hκ : IsGroupInvariantKernel κ) (π : Measure G) (a : G) :
    (mixtureMeasure κ π).map (a • ·) = mixtureMeasure κ (π.map (a * ·)) := by
  ext s hs
  rw [Measure.map_apply (measurable_const_smul a) hs,
    mixtureMeasure_apply κ π (measurable_const_smul a hs),
    mixtureMeasure_apply κ (π.map (a * ·)) hs,
    lintegral_map (Kernel.measurable_coe κ hs) (measurable_const_mul a)]
  exact lintegral_congr fun k ↦ by rw [← Measure.map_apply (measurable_const_smul a) hs, hκ a k]

/-- **Quasi-invariance of mixture KL divergence**: for group-invariant Markov kernels `κ₀, κ₁`,
any `g, h : G`, and any probability prior `π` on `G`,
`klDiv (κ₁ g) (mixtureMeasure κ₀ π) = klDiv (κ₁ h) (mixtureMeasure κ₀ (π.map ((h * g⁻¹) * ·)))`. -/
theorem klDiv_mixtureMeasure_quasiInvariant [MeasurableConstSMul G Ω] [MeasurableMul₂ G]
    {κ₀ κ₁ : Kernel G Ω} [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hκ₀ : IsGroupInvariantKernel κ₀) (hκ₁ : IsGroupInvariantKernel κ₁)
    (π : Measure G) [IsProbabilityMeasure π] (g h : G) :
    klDiv (κ₁ g) (mixtureMeasure κ₀ π) =
      klDiv (κ₁ h) (mixtureMeasure κ₀ (π.map ((h * g⁻¹) * ·))) := by
  set a := h * g⁻¹
  let e : Ω ≃ᵐ Ω := MeasurableEquiv.smul a
  have h1 : (κ₁ g).map e = κ₁ h := by
    change (κ₁ g).map (a • ·) = κ₁ h; rw [hκ₁ a g, inv_mul_cancel_right]
  have h0 : (mixtureMeasure κ₀ π).map e = mixtureMeasure κ₀ (π.map (a * ·)) :=
    hκ₀.map_mixtureMeasure_smul π a
  rw [← h1, ← h0, klDiv_map_measurableEquiv]

/-- The infimum KL divergence from `κ₁ g` to the mixture hull of `κ₀` is constant in `g : G`. -/
theorem iInf_klDiv_mixtureMeasure_eq_of_isGroupInvariantKernel
    [MeasurableConstSMul G Ω] [MeasurableMul₂ G]
    {κ₀ κ₁ : Kernel G Ω} [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hκ₀ : IsGroupInvariantKernel κ₀) (hκ₁ : IsGroupInvariantKernel κ₁) (g h : G) :
    (⨅ (π : Measure G) (_ : IsProbabilityMeasure π), klDiv (κ₁ g) (mixtureMeasure κ₀ π)) =
      ⨅ (π : Measure G) (_ : IsProbabilityMeasure π), klDiv (κ₁ h) (mixtureMeasure κ₀ π) := by
  have hle : ∀ g₁ g₂ : G,
      (⨅ (π : Measure G) (_ : IsProbabilityMeasure π), klDiv (κ₁ g₁) (mixtureMeasure κ₀ π)) ≤
        ⨅ (π : Measure G) (_ : IsProbabilityMeasure π), klDiv (κ₁ g₂) (mixtureMeasure κ₀ π) := by
    intro g₁ g₂
    refine le_iInf₂ fun π _ ↦ ?_
    rw [klDiv_mixtureMeasure_quasiInvariant hκ₀ hκ₁ π g₂ g₁]
    exact iInf₂_le _ (inferInstance : IsProbabilityMeasure (π.map ((g₁ * g₂⁻¹) * ·)))
  exact le_antisymm (hle g h) (hle h g)

private lemma isCompositeEStatistic_comp_smul [MeasurableConstSMul G Ω]
    {κ₀ : Kernel G Ω} (hκ₀ : IsGroupInvariantKernel κ₀) {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT : IsCompositeEStatistic κ₀ T) (a : G) :
    IsCompositeEStatistic κ₀ (fun x ↦ T (a⁻¹ • x)) := by
  intro k
  have hmap : (κ₀ k).map (a⁻¹ • ·) = κ₀ (a⁻¹ * k) := hκ₀ a⁻¹ k
  have hsmul : Measurable (fun x : Ω ↦ a⁻¹ • x) := measurable_const_smul a⁻¹
  have hEk := hT (a⁻¹ * k)
  refine ⟨(integrable_map_measure hT_meas.aestronglyMeasurable hsmul.aemeasurable).1
      (hmap ▸ hEk.integrable),
    ?_, ?_⟩
  · change ∀ᵐ x ∂(κ₀ k), 0 ≤ T (a⁻¹ • x)
    exact ae_of_ae_map hsmul.aemeasurable (hmap ▸ hEk.ae_nonneg)
  · rw [← integral_map hsmul.aemeasurable hT_meas.aestronglyMeasurable, hmap]
    exact hEk.integral_le_one

private lemma oracleSet_subset_of_isGroupInvariantKernel [MeasurableConstSMul G Ω]
    {κ₀ κ₁ : Kernel G Ω} (hκ₀ : IsGroupInvariantKernel κ₀) (hκ₁ : IsGroupInvariantKernel κ₁)
    (g h : G) :
    {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic κ₀ T ∧ HasLogGrowth (κ₁ g) T ∧
      r = ∫ x, Real.log (T x) ∂(κ₁ g)} ⊆
    {r : ℝ | ∃ T : Ω → ℝ, Measurable T ∧ IsCompositeEStatistic κ₀ T ∧ HasLogGrowth (κ₁ h) T ∧
      r = ∫ x, Real.log (T x) ∂(κ₁ h)} := by
  rintro r ⟨T, hTm, hTe, hTlog, rfl⟩
  set a := h * g⁻¹
  have hsmul : Measurable (fun x : Ω ↦ a⁻¹ • x) := measurable_const_smul a⁻¹
  have hmap : (κ₁ h).map (a⁻¹ • ·) = κ₁ g := by rw [hκ₁ a⁻¹ h]; simp [a]
  refine ⟨fun x ↦ T (a⁻¹ • x), hTm.comp hsmul, isCompositeEStatistic_comp_smul hκ₀ hTm hTe a,
    ⟨ae_of_ae_map hsmul.aemeasurable (hmap ▸ hTlog.ae_pos),
      (integrable_map_measure hTm.log.aestronglyMeasurable hsmul.aemeasurable).1
        (hmap ▸ hTlog.integrable_log)⟩, ?_⟩
  rw [← integral_map hsmul.aemeasurable hTm.log.aestronglyMeasurable, hmap]

/-- **Constancy of oracle best growth in group-invariant models**: for group-invariant kernels
`κ₀, κ₁`, the map `g ↦ oracleBestGrowth κ₀ (κ₁ g)` is constant on `G`. -/
theorem oracleBestGrowth_eq_of_isGroupInvariantKernel [MeasurableConstSMul G Ω]
    {κ₀ κ₁ : Kernel G Ω} (hκ₀ : IsGroupInvariantKernel κ₀) (hκ₁ : IsGroupInvariantKernel κ₁)
    (g h : G) :
    oracleBestGrowth κ₀ (κ₁ g) = oracleBestGrowth κ₀ (κ₁ h) := by
  rw [oracleBestGrowth_def, oracleBestGrowth_def]
  exact congrArg sSup (Subset.antisymm
    (oracleSet_subset_of_isGroupInvariantKernel hκ₀ hκ₁ g h)
    (oracleSet_subset_of_isGroupInvariantKernel hκ₀ hκ₁ h g))

private lemma ereal_iInf_sub_const {ι : Type*} (f : ι → ℝ) (c : ℝ) :
    (⨅ i, ((f i - c : ℝ) : EReal)) = (⨅ i, ((f i : ℝ) : EReal)) + ((-c : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · have hadd : (⨅ i, ((f i - c : ℝ) : EReal)) + ((c : ℝ) : EReal) ≤
        ⨅ i, ((f i : ℝ) : EReal) := by
      refine le_iInf fun i ↦ ?_
      calc (⨅ j, ((f j - c : ℝ) : EReal)) + ((c : ℝ) : EReal)
          ≤ ((f i - c : ℝ) : EReal) + ((c : ℝ) : EReal) := by gcongr; exact iInf_le _ i
        _ = ((f i : ℝ) : EReal) := by rw [← EReal.coe_add, sub_add_cancel]
    calc (⨅ i, ((f i - c : ℝ) : EReal))
        = (⨅ i, ((f i - c : ℝ) : EReal)) + ((c : ℝ) : EReal) + ((-c : ℝ) : EReal) := by
          rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
      _ ≤ (⨅ i, ((f i : ℝ) : EReal)) + ((-c : ℝ) : EReal) := by gcongr
  · refine le_iInf fun i ↦ ?_
    calc (⨅ j, ((f j : ℝ) : EReal)) + ((-c : ℝ) : EReal)
        ≤ ((f i : ℝ) : EReal) + ((-c : ℝ) : EReal) := by gcongr; exact iInf_le _ i
      _ = ((f i - c : ℝ) : EReal) := by rw [← EReal.coe_add, sub_eq_add_neg]

/-- **Equivalence of GROW and relatively GROW in group-invariant models**: for group-invariant
kernels `κ₀, κ₁`, a statistic `T` is relatively GROW if and only if it is GROW. -/
theorem isRelGrowEStatistic_iff_isGrowEStatistic [MeasurableConstSMul G Ω]
    {κ₀ κ₁ : Kernel G Ω} (hκ₀ : IsGroupInvariantKernel κ₀) (hκ₁ : IsGroupInvariantKernel κ₁)
    (T : Ω → ℝ) :
    IsRelGrowEStatistic κ₀ κ₁ T ↔ IsGrowEStatistic κ₀ κ₁ T := by
  set c := oracleBestGrowth κ₀ (κ₁ 1)
  have hconst : ∀ g : G, oracleBestGrowth κ₀ (κ₁ g) = c := fun g ↦
    oracleBestGrowth_eq_of_isGroupInvariantKernel hκ₀ hκ₁ g 1
  simp only [isRelGrowEStatistic_iff, isGrowEStatistic_iff, hconst]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun T' _ _ _ ↦ ?_
  rw [ereal_iInf_sub_const, ereal_iInf_sub_const]
  constructor
  · intro h
    calc (⨅ g, ((∫ x, Real.log (T' x) ∂(κ₁ g) : ℝ) : EReal))
        = (⨅ g, ((∫ x, Real.log (T' x) ∂(κ₁ g) : ℝ) : EReal)) + ((-c : ℝ) : EReal) +
            ((c : ℝ) : EReal) := by
          rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
      _ ≤ (⨅ g, ((∫ x, Real.log (T x) ∂(κ₁ g) : ℝ) : EReal)) + ((-c : ℝ) : EReal) +
            ((c : ℝ) : EReal) := by gcongr
      _ = ⨅ g, ((∫ x, Real.log (T x) ∂(κ₁ g) : ℝ) : EReal) := by
          rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
  · intro h; gcongr

end GroupInvariance

end Papers.arxiv_2208_07610
