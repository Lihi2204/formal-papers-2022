module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Salar Hosseini, Paeiz Azmi, Nader
   Mokari, "Average Age of Information Minimization in Reliable Covert Communication on
   Time-Varying Channels", arXiv:2205.01533 (v1), https://arxiv.org/abs/2205.01533. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2205_01533.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Log-Uniform Noise Uncertainty, Radiometer Detection, and Covertness Bounds

This module formalizes the measure-theoretic radiometer detection analysis at the warden Willie
and the resulting covertness constraints from `arXiv:2205.01533v1`, using standard Lean axioms.

## Main declarations

- **Log-uniform noise uncertainty PDF and probability measure**:
  `noiseUncertaintyPdf_nonneg`, `noiseUncertaintyPdf_measurable`,
  `intervalIntegral_noiseUncertaintyPdf`, `isProbabilityMeasure_noiseUncertaintyMeasure`.
- **Closed-form radiometer error probabilities**:
  `willieFalseAlarmProb_eq_closedForm`, `willieMissDetectionProb_eq_closedForm`,
  `willieTotalErrorRate_eq_closedForm`, `willieTotalErrorRate_nonneg`,
  `willieTotalErrorRate_le_two`, `willieTotalErrorRate_le_one`,
  `willieTotalErrorClosedForm_moderate_pieces`, `willieTotalErrorClosedForm_highPower_zero`.
- **Theorem 1 and Appendix A**:
  `willieTotalErrorRate_anti_left`, `willieTotalErrorRate_strictAnti_left`,
  `willieTotalErrorRate_mono_right`, `willieTotalErrorRate_strictMono_right`,
  `theorem_one_moderate_regime`, `theorem_one_high_power_regime`.
- **Covertness equivalence and comparative statics (`\label{covert}`,
  Section IV)**:
  `covertness_constraint_iff_power_le`, `covertness_constraint_implies_moderate_regime`,
  `minTotalErrorRatePaperFormula_strictAnti_power`,
  `minTotalErrorRatePaperFormula_strictMono_distance`.

## Source correspondence

Corresponds to `2022-05-03.tex` (`arXiv:2205.01533v1`):
- Section II.B–C: log-uniform noise uncertainty and error rates.
- Theorem 1 (`2022-05-03.tex:190-191`) and Appendix A (`\label{xi}`, `2022-05-03.tex:348-360`):
  optimal detection threshold `ϑ*` and minimum total error rate `ξ*` across both moderate- and
  high-power regimes.
- Section III eq. (11d), eq. (13c), and Section IV
  (`2022-05-03.tex:312-313`): covertness power cap and comparative statics.
-/

public section

namespace Papers.arxiv_2205_01533

open MeasureTheory

/-! ### 1. Log-Uniform Noise Uncertainty PDF and Probability Measure -/

private theorem log_mu_pos {μ : ℝ} (hμ : 1 < μ) : 0 < Real.log μ :=
  Real.log_pos hμ

private theorem two_log_mu_pos {μ : ℝ} (hμ : 1 < μ) : 0 < 2 * Real.log μ :=
  mul_pos two_pos (log_mu_pos hμ)

private theorem two_log_mu_inv_pos {μ : ℝ} (hμ : 1 < μ) : 0 < 1 / (2 * Real.log μ) :=
  div_pos zero_lt_one (two_log_mu_pos hμ)

private theorem mu_pos {μ : ℝ} (hμ : 1 < μ) : 0 < μ :=
  zero_lt_one.trans hμ

private theorem lower_pos {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ) : 0 < σSq₀ / μ :=
  div_pos hσ (mu_pos hμ)

private theorem lower_le_upper {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    σSq₀ / μ ≤ μ * σSq₀ := by
  have hμ_pos : 0 < μ := mu_pos hμ
  rw [div_le_iff₀ hμ_pos]
  have h2 : (1 : ℝ) ≤ μ * μ := by nlinarith
  calc
    σSq₀ = σSq₀ * 1 := (mul_one σSq₀).symm
    _ ≤ σSq₀ * (μ * μ) := mul_le_mul_of_nonneg_left h2 hσ.le
    _ = μ * σSq₀ * μ := by ring

private theorem hasDerivAt_log_div_two_log_mu {μ x : ℝ} (hμ : 1 < μ) (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log t / (2 * Real.log μ)) (1 / (2 * Real.log μ * x)) x := by
  have h1 : HasDerivAt (fun t ↦ Real.log t / (2 * Real.log μ)) (x⁻¹ / (2 * Real.log μ)) x :=
    (Real.hasDerivAt_log hx).div_const (2 * Real.log μ)
  have h2log_ne : 2 * Real.log μ ≠ 0 := (two_log_mu_pos hμ).ne'
  have h_eq : x⁻¹ / (2 * Real.log μ) = 1 / (2 * Real.log μ * x) := by
    field_simp
  rwa [h_eq] at h1

private theorem intervalIntegral_one_div_two_log_mu {μ a b : ℝ} (hμ : 1 < μ)
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (1 / (2 * Real.log μ * x)) = Real.log (b / a) / (2 * Real.log μ) := by
  have h2log_ne : 2 * Real.log μ ≠ 0 := (two_log_mu_pos hμ).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hb_ne : b ≠ 0 := hb_pos.ne'
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Real.log t / (2 * Real.log μ)) (1 / (2 * Real.log μ * x)) x := by
    intro x hx
    rw [huIcc] at hx
    exact hasDerivAt_log_div_two_log_mu hμ (lt_of_lt_of_le ha hx.1).ne'
  have hcont : ContinuousOn (fun x ↦ 1 / (2 * Real.log μ * x)) (Set.uIcc a b) := by
    rw [huIcc]
    refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_
    intro x hx
    exact mul_ne_zero h2log_ne (lt_of_lt_of_le ha hx.1).ne'
  have hint : IntervalIntegrable (fun x ↦ 1 / (2 * Real.log μ * x)) volume a b :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Real.log_div hb_ne ha_ne]
  ring

/-- Nonnegativity of `noiseUncertaintyPdf` everywhere on `ℝ` for `0 < σSq₀` and `1 < μ`. -/
theorem noiseUncertaintyPdf_nonneg {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ) (x : ℝ) :
    0 ≤ noiseUncertaintyPdf σSq₀ μ x := by
  rw [noiseUncertaintyPdf_def]
  split_ifs with h
  · have hx : 0 < x := lt_of_lt_of_le (lower_pos hσ hμ) h.1
    exact div_nonneg zero_le_one (mul_pos (two_log_mu_pos hμ) hx).le
  · exact le_rfl

/-- Measurability of `noiseUncertaintyPdf σSq₀ μ` as a function `ℝ → ℝ`. -/
theorem noiseUncertaintyPdf_measurable (σSq₀ μ : ℝ) :
    Measurable (noiseUncertaintyPdf σSq₀ μ) := by
  have h_eq : noiseUncertaintyPdf σSq₀ μ =
      fun x ↦ if x ∈ Set.Icc (σSq₀ / μ) (μ * σSq₀) then 1 / (2 * Real.log μ * x) else 0 := by
    ext x
    rw [noiseUncertaintyPdf_def]
    rfl
  rw [h_eq]
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact measurable_const.div (measurable_const.mul measurable_id)

private theorem integrableOn_noiseUncertaintyPdf_Icc {σSq₀ μ a b : ℝ} (hσ : 0 < σSq₀)
    (hμ : 1 < μ) (ha : σSq₀ / μ ≤ a) :
    IntegrableOn (fun x ↦ 1 / (2 * Real.log μ * x)) (Set.Icc a b) volume := by
  have ha_pos : 0 < a := lt_of_lt_of_le (lower_pos hσ hμ) ha
  have h2log_ne : 2 * Real.log μ ≠ 0 := (two_log_mu_pos hμ).ne'
  refine ContinuousOn.integrableOn_Icc ?_
  refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) ?_
  intro x hx
  exact mul_ne_zero h2log_ne (lt_of_lt_of_le ha_pos hx.1).ne'

private theorem integrable_noiseUncertaintyPdf {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    Integrable (noiseUncertaintyPdf σSq₀ μ) volume := by
  have h_eq : noiseUncertaintyPdf σSq₀ μ =
      (Set.Icc (σSq₀ / μ) (μ * σSq₀)).indicator (fun x ↦ 1 / (2 * Real.log μ * x)) := by
    ext x
    rw [noiseUncertaintyPdf_def, Set.indicator_apply]
    rfl
  rw [h_eq]
  have hint := integrableOn_noiseUncertaintyPdf_Icc (b := μ * σSq₀) hσ hμ le_rfl
  exact hint.integrable_indicator measurableSet_Icc

/-- Normalization of `noiseUncertaintyPdf` over its support `[σ̌² / μ, μ σ̌²]`:
`∫ x in (σ̌² / μ)..(μ σ̌²), f_{σ_w²}(x) dx = 1`. -/
theorem intervalIntegral_noiseUncertaintyPdf {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    ∫ x in (σSq₀ / μ)..(μ * σSq₀), noiseUncertaintyPdf σSq₀ μ x = 1 := by
  have h_le : σSq₀ / μ ≤ μ * σSq₀ := lower_le_upper hσ hμ
  have hcongr : Set.EqOn (noiseUncertaintyPdf σSq₀ μ) (fun x ↦ 1 / (2 * Real.log μ * x))
      (Set.uIcc (σSq₀ / μ) (μ * σSq₀)) := by
    intro x hx
    rw [Set.uIcc_of_le h_le] at hx
    rw [noiseUncertaintyPdf_def]
    exact ite_eq_left_iff.mpr fun hneg ↦ (hneg hx).elim
  rw [intervalIntegral.integral_congr hcongr]
  rw [intervalIntegral_one_div_two_log_mu hμ (lower_pos hσ hμ) h_le]
  have h_ratio : μ * σSq₀ / (σSq₀ / μ) = μ ^ 2 := by
    have hσ_ne : σSq₀ ≠ 0 := hσ.ne'
    have hμ_ne : μ ≠ 0 := (mu_pos hμ).ne'
    field_simp
  rw [h_ratio, Real.log_pow]
  have hlog_ne : Real.log μ ≠ 0 := (log_mu_pos hμ).ne'
  push_cast
  field_simp

private theorem setLIntegral_ofReal_noiseUncertaintyPdf_eq_setIntegral {σSq₀ μ : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (s : Set ℝ) :
    ∫⁻ x in s, ENNReal.ofReal (noiseUncertaintyPdf σSq₀ μ x) ∂volume =
      ENNReal.ofReal (∫ x in s, noiseUncertaintyPdf σSq₀ μ x ∂volume) := by
  have hint : Integrable (noiseUncertaintyPdf σSq₀ μ) (volume.restrict s) :=
    (integrable_noiseUncertaintyPdf hσ hμ).integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict s] noiseUncertaintyPdf σSq₀ μ :=
    Filter.Eventually.of_forall (noiseUncertaintyPdf_nonneg hσ hμ)
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn).symm

private theorem setIntegral_noiseUncertaintyPdf_inter_eq {σSq₀ μ : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫ x in s, noiseUncertaintyPdf σSq₀ μ x ∂volume =
      ∫ x in s ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀),
        (1 / (2 * Real.log μ * x)) ∂volume := by
  have h1 : ∫ x in s, noiseUncertaintyPdf σSq₀ μ x ∂volume =
      ∫ x in s ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀),
        noiseUncertaintyPdf σSq₀ μ x ∂volume := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (s := s ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀)) (t := s)
      (f := noiseUncertaintyPdf σSq₀ μ) (μ := volume) hs Set.inter_subset_left ?_
    intro x hx
    rw [noiseUncertaintyPdf_def]
    exact ite_eq_right_iff.mpr fun hmem ↦ (hx.2 ⟨hx.1, hmem⟩).elim
  rw [h1]
  refine MeasureTheory.setIntegral_congr_fun (hs.inter measurableSet_Icc) ?_
  intro x hx
  rw [noiseUncertaintyPdf_def]
  exact ite_eq_left_iff.mpr fun hneg ↦ (hneg hx.2).elim

private theorem setIntegral_noiseUncertaintyPdf_univ {σSq₀ μ : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    ∫ x in Set.univ, noiseUncertaintyPdf σSq₀ μ x ∂volume = 1 := by
  rw [setIntegral_noiseUncertaintyPdf_inter_eq MeasurableSet.univ, Set.univ_inter]
  have h_le : σSq₀ / μ ≤ μ * σSq₀ := lower_le_upper hσ hμ
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h_le]
  have hcongr : Set.EqOn (fun x ↦ 1 / (2 * Real.log μ * x)) (noiseUncertaintyPdf σSq₀ μ)
      (Set.uIcc (σSq₀ / μ) (μ * σSq₀)) := by
    intro x hx
    rw [Set.uIcc_of_le h_le] at hx
    rw [noiseUncertaintyPdf_def]
    exact (ite_eq_left_iff.mpr fun hneg ↦ (hneg hx).elim).symm
  rw [intervalIntegral.integral_congr hcongr]
  exact intervalIntegral_noiseUncertaintyPdf hσ hμ

/-- `noiseUncertaintyMeasure σSq₀ μ` is a probability measure on `ℝ` whenever `0 < σSq₀` and
`1 < μ`. -/
theorem isProbabilityMeasure_noiseUncertaintyMeasure {σSq₀ μ : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    IsProbabilityMeasure (noiseUncertaintyMeasure σSq₀ μ) := by
  refine ⟨?_⟩
  rw [noiseUncertaintyMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ]
  rw [setLIntegral_ofReal_noiseUncertaintyPdf_eq_setIntegral hσ hμ _]
  rw [setIntegral_noiseUncertaintyPdf_univ hσ hμ, ENNReal.ofReal_one]

/-! ### 2. Exact Evaluation of `P_{FA}`, `P_{MD}`, and `ξ` -/

private theorem noiseUncertaintyMeasure_real_eq_setIntegral {σSq₀ μ : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) {s : Set ℝ} (hs : MeasurableSet s) :
    (noiseUncertaintyMeasure σSq₀ μ).real s =
      ∫ x in s ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀),
        (1 / (2 * Real.log μ * x)) ∂volume := by
  rw [MeasureTheory.measureReal_def, noiseUncertaintyMeasure_def]
  rw [MeasureTheory.withDensity_apply _ hs]
  rw [setLIntegral_ofReal_noiseUncertaintyPdf_eq_setIntegral hσ hμ _]
  rw [setIntegral_noiseUncertaintyPdf_inter_eq hs]
  have hnn : 0 ≤ ∫ x in s ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀),
      (1 / (2 * Real.log μ * x)) ∂volume := by
    refine MeasureTheory.setIntegral_nonneg (hs.inter measurableSet_Icc) ?_
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (lower_pos hσ hμ) hx.2.1
    exact div_nonneg zero_le_one (mul_pos (two_log_mu_pos hμ) hx_pos).le
  exact ENNReal.toReal_ofReal hnn

/-- Exact evaluation of Willie's false alarm probability `P_{FA}(ϑ)`. -/
theorem willieFalseAlarmProb_eq_closedForm {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (ϑ : ℝ) :
    willieFalseAlarmProb σSq₀ μ ϑ = willieFalseAlarmClosedForm σSq₀ μ ϑ := by
  rw [willieFalseAlarmProb_def, willieFalseAlarmClosedForm_def]
  rw [noiseUncertaintyMeasure_real_eq_setIntegral hσ hμ measurableSet_Ici]
  have h_le : σSq₀ / μ ≤ μ * σSq₀ := lower_le_upper hσ hμ
  split_ifs with h1 h2
  · have h_inter : Set.Ici ϑ ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀) =
        Set.Icc (σSq₀ / μ) (μ * σSq₀) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨(h1.trans_le hx.1).le, hx⟩⟩
    rw [h_inter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h_le]
    rw [intervalIntegral_one_div_two_log_mu hμ (lower_pos hσ hμ) h_le]
    have h_arg : μ * σSq₀ / (σSq₀ / μ) = μ ^ 2 := by
      have hσ_ne : σSq₀ ≠ 0 := hσ.ne'
      have hμ_ne : μ ≠ 0 := (mu_pos hμ).ne'
      field_simp
    rw [h_arg, Real.log_pow]
    have hlog_ne : Real.log μ ≠ 0 := (log_mu_pos hμ).ne'
    push_cast
    field_simp
  · have hϑ_ge : σSq₀ / μ ≤ ϑ := not_lt.mp h1
    have h2' : ϑ ≤ μ * σSq₀ := by linarith
    have h_inter : Set.Ici ϑ ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀) = Set.Icc ϑ (μ * σSq₀) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, hϑ_ge.trans hx.1, hx.2⟩⟩
    have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (lower_pos hσ hμ) hϑ_ge
    rw [h_inter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h2']
    rw [intervalIntegral_one_div_two_log_mu hμ hϑ_pos h2', mul_comm μ σSq₀]
    ring
  · have h_gt : μ * σSq₀ < ϑ := by linarith
    have h_inter : Set.Ici ϑ ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hx1 hx2
      linarith
    rw [h_inter, MeasureTheory.setIntegral_empty]

/-- Exact evaluation of Willie's miss detection probability `P_{MD}(ϑ)`. -/
theorem willieMissDetectionProb_eq_closedForm {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (pₐ hₐw ϑ : ℝ) :
    willieMissDetectionProb σSq₀ μ pₐ hₐw ϑ =
      willieMissDetectionClosedForm σSq₀ μ pₐ hₐw ϑ := by
  rw [willieMissDetectionProb_def, willieMissDetectionClosedForm_def]
  rw [noiseUncertaintyMeasure_real_eq_setIntegral hσ hμ measurableSet_Iic]
  have h_le : σSq₀ / μ ≤ μ * σSq₀ := lower_le_upper hσ hμ
  split_ifs with h1 h2
  · have h_lt : ϑ - pₐ * hₐw < σSq₀ / μ := by linarith
    have h_inter : Set.Iic (ϑ - pₐ * hₐw) ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hx1 hx2
      linarith
    rw [h_inter, MeasureTheory.setIntegral_empty]
  · have h_ge : σSq₀ / μ ≤ ϑ - pₐ * hₐw := by linarith
    have h_le' : ϑ - pₐ * hₐw ≤ μ * σSq₀ := by linarith
    have h_inter : Set.Iic (ϑ - pₐ * hₐw) ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀) =
        Set.Icc (σSq₀ / μ) (ϑ - pₐ * hₐw) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, hx.2.trans h_le'⟩⟩
    rw [h_inter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h_ge]
    rw [intervalIntegral_one_div_two_log_mu hμ (lower_pos hσ hμ) h_ge]
    have h_ratio : (ϑ - pₐ * hₐw) / (σSq₀ / μ) = μ * (ϑ - pₐ * hₐw) / σSq₀ := by
      have hσ_ne : σSq₀ ≠ 0 := hσ.ne'
      have hμ_ne : μ ≠ 0 := (mu_pos hμ).ne'
      field_simp
    rw [h_ratio]
    ring
  · have h_gt : μ * σSq₀ < ϑ - pₐ * hₐw := by linarith
    have h_inter : Set.Iic (ϑ - pₐ * hₐw) ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀) =
        Set.Icc (σSq₀ / μ) (μ * σSq₀) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hx.2.trans h_gt.le, hx⟩⟩
    rw [h_inter, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h_le]
    rw [intervalIntegral_one_div_two_log_mu hμ (lower_pos hσ hμ) h_le]
    have h_arg : μ * σSq₀ / (σSq₀ / μ) = μ ^ 2 := by
      have hσ_ne : σSq₀ ≠ 0 := hσ.ne'
      have hμ_ne : μ ≠ 0 := (mu_pos hμ).ne'
      field_simp
    rw [h_arg, Real.log_pow]
    have hlog_ne : Real.log μ ≠ 0 := (log_mu_pos hμ).ne'
    push_cast
    field_simp

/-- Equality between the measure-theoretic total error rate `ξ(ϑ)` and its closed form. -/
theorem willieTotalErrorRate_eq_closedForm {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (pₐ hₐw ϑ : ℝ) :
    willieTotalErrorRate σSq₀ μ pₐ hₐw ϑ = willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ := by
  rw [willieTotalErrorRate_def, willieTotalErrorClosedForm_def]
  rw [willieFalseAlarmProb_eq_closedForm hσ hμ ϑ,
    willieMissDetectionProb_eq_closedForm hσ hμ pₐ hₐw ϑ]

/-- Nonnegativity of `willieTotalErrorRate` for any parameters and threshold `ϑ`. -/
theorem willieTotalErrorRate_nonneg (σSq₀ μ pₐ hₐw ϑ : ℝ) :
    0 ≤ willieTotalErrorRate σSq₀ μ pₐ hₐw ϑ := by
  rw [willieTotalErrorRate_def, willieFalseAlarmProb_def, willieMissDetectionProb_def]
  exact add_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg

/-- Upper bound `ξ(ϑ) ≤ 2` whenever `0 < σSq₀` and `1 < μ`. -/
theorem willieTotalErrorRate_le_two {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (pₐ hₐw ϑ : ℝ) :
    willieTotalErrorRate σSq₀ μ pₐ hₐw ϑ ≤ 2 := by
  have : IsProbabilityMeasure (noiseUncertaintyMeasure σSq₀ μ) :=
    isProbabilityMeasure_noiseUncertaintyMeasure hσ hμ
  rw [willieTotalErrorRate_def, willieFalseAlarmProb_def, willieMissDetectionProb_def]
  have h1 : (noiseUncertaintyMeasure σSq₀ μ).real (Set.Ici ϑ) ≤ 1 :=
    MeasureTheory.measureReal_le_one
  have h2 : (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iic (ϑ - pₐ * hₐw)) ≤ 1 :=
    MeasureTheory.measureReal_le_one
  linarith

/-- Sharp upper bound `ξ(ϑ) ≤ 1` when `0 < σSq₀`, `1 < μ`, and `0 ≤ pₐ * hₐw`. -/
theorem willieTotalErrorRate_le_one {σSq₀ μ pₐ hₐw : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (hp : 0 ≤ pₐ * hₐw) (ϑ : ℝ) :
    willieTotalErrorRate σSq₀ μ pₐ hₐw ϑ ≤ 1 := by
  have : IsProbabilityMeasure (noiseUncertaintyMeasure σSq₀ μ) :=
    isProbabilityMeasure_noiseUncertaintyMeasure hσ hμ
  rw [willieTotalErrorRate_def, willieFalseAlarmProb_def, willieMissDetectionProb_def]
  have h_sub_io : Set.Iio ϑ ⊆ (Set.Ici ϑ)ᶜ := fun x hx ↦ not_le_of_gt hx
  have h_sub_ic : Set.Iic (ϑ - pₐ * hₐw) ⊆ Set.Iic ϑ := fun x hx ↦ by
    simp only [Set.mem_Iic] at hx ⊢
    linarith
  have h_singleton : (noiseUncertaintyMeasure σSq₀ μ).real {ϑ} = 0 := by
    rw [noiseUncertaintyMeasure_real_eq_setIntegral hσ hμ (MeasurableSet.singleton ϑ)]
    have h_zero : volume ({ϑ} ∩ Set.Icc (σSq₀ / μ) (μ * σSq₀)) = 0 :=
      MeasureTheory.measure_mono_null Set.inter_subset_left Real.volume_singleton
    exact MeasureTheory.setIntegral_measure_zero _ h_zero
  have h_iic_eq_iio : (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iic ϑ) =
      (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iio ϑ) := by
    have h_union : Set.Iio ϑ ∪ {ϑ} = Set.Iic ϑ := Set.Iio_union_right
    have h_disj : Disjoint (Set.Iio ϑ) {ϑ} :=
      Set.disjoint_singleton_right.mpr (lt_irrefl ϑ)
    rw [← h_union, MeasureTheory.measureReal_union h_disj (MeasurableSet.singleton ϑ),
      h_singleton, add_zero]
  have h_le1 : (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iic (ϑ - pₐ * hₐw)) ≤
      (noiseUncertaintyMeasure σSq₀ μ).real (Set.Ici ϑ)ᶜ := by
    calc
      (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iic (ϑ - pₐ * hₐw))
        ≤ (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iic ϑ) :=
          MeasureTheory.measureReal_mono h_sub_ic
      _ = (noiseUncertaintyMeasure σSq₀ μ).real (Set.Iio ϑ) := h_iic_eq_iio
      _ ≤ (noiseUncertaintyMeasure σSq₀ μ).real (Set.Ici ϑ)ᶜ :=
          MeasureTheory.measureReal_mono h_sub_io
  have h_compl := MeasureTheory.measureReal_add_measureReal_compl
    (μ := noiseUncertaintyMeasure σSq₀ μ) (s := Set.Ici ϑ) measurableSet_Ici
  have h_univ : (noiseUncertaintyMeasure σSq₀ μ).real Set.univ = 1 :=
    MeasureTheory.isProbabilityMeasure_iff_real.mp this
  linarith

/-- Explicit 5-piece formula (`\label{xi}`, eq. (20)) for `willieTotalErrorClosedForm` in the
moderate-power regime `0 ≤ p_a h_{aw} ≤ σ̌² (μ - μ⁻¹)`. -/
theorem willieTotalErrorClosedForm_moderate_pieces {σSq₀ μ pₐ hₐw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hp_nn : 0 ≤ pₐ * hₐw)
    (hp_le : pₐ * hₐw ≤ σSq₀ * (μ - μ⁻¹)) :
    (∀ ϑ < σSq₀ / μ, willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ = 1) ∧
    (∀ ϑ, σSq₀ / μ ≤ ϑ → ϑ < pₐ * hₐw + σSq₀ / μ →
      willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ =
        (1 / (2 * Real.log μ)) * Real.log (σSq₀ * μ / ϑ)) ∧
    (∀ ϑ, pₐ * hₐw + σSq₀ / μ ≤ ϑ → ϑ ≤ σSq₀ * μ →
      willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ =
        (1 / (2 * Real.log μ)) * Real.log (σSq₀ * μ / ϑ) +
          (1 / (2 * Real.log μ)) * Real.log (μ * (ϑ - pₐ * hₐw) / σSq₀)) ∧
    (∀ ϑ, σSq₀ * μ < ϑ → ϑ ≤ pₐ * hₐw + σSq₀ * μ →
      willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ =
        (1 / (2 * Real.log μ)) * Real.log (μ * (ϑ - pₐ * hₐw) / σSq₀)) ∧
    (∀ ϑ, pₐ * hₐw + σSq₀ * μ < ϑ →
      willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ = 1) := by
  have _ := lower_pos hσ hμ
  have h_mid : pₐ * hₐw + σSq₀ / μ ≤ σSq₀ * μ := by
    have h_eq : σSq₀ * (μ - μ⁻¹) + σSq₀ / μ = σSq₀ * μ := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ϑ hϑ
    rw [willieTotalErrorClosedForm_def, willieFalseAlarmClosedForm_def,
      willieMissDetectionClosedForm_def]
    split_ifs <;> linarith
  · intro ϑ hϑ1 hϑ2
    rw [willieTotalErrorClosedForm_def, willieFalseAlarmClosedForm_def,
      willieMissDetectionClosedForm_def]
    split_ifs <;> linarith
  · intro ϑ hϑ1 hϑ2
    rw [willieTotalErrorClosedForm_def, willieFalseAlarmClosedForm_def,
      willieMissDetectionClosedForm_def]
    split_ifs <;> linarith
  · intro ϑ hϑ1 hϑ2
    rw [willieTotalErrorClosedForm_def, willieFalseAlarmClosedForm_def,
      willieMissDetectionClosedForm_def]
    split_ifs <;> linarith
  · intro ϑ hϑ
    rw [willieTotalErrorClosedForm_def, willieFalseAlarmClosedForm_def,
      willieMissDetectionClosedForm_def]
    split_ifs <;> linarith

/-- In the high-power regime `σ̌² (μ - μ⁻¹) < p_a h_{aw}`, the closed-form total error rate
vanishes identically on the gap `(σ̌² μ, p_a h_{aw} + σ̌² / μ)`. -/
theorem willieTotalErrorClosedForm_highPower_zero {σSq₀ μ pₐ hₐw ϑ : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (h_gap_left : σSq₀ * μ < ϑ) (h_gap_right : ϑ < pₐ * hₐw + σSq₀ / μ) :
    willieTotalErrorClosedForm σSq₀ μ pₐ hₐw ϑ = 0 := by
  have h_bot_le_top : σSq₀ / μ ≤ σSq₀ * μ := by
    have := lower_le_upper hσ hμ
    linarith
  rw [willieTotalErrorClosedForm_def, willieFalseAlarmClosedForm_def,
    willieMissDetectionClosedForm_def]
  split_ifs <;> linarith

/-! ### 3. Theorem 1 and Appendix A -/

private theorem willieFalseAlarmClosedForm_antitone {σSq₀ μ : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    Antitone (willieFalseAlarmClosedForm σSq₀ μ) := by
  intro a b hab
  rw [willieFalseAlarmClosedForm_def, willieFalseAlarmClosedForm_def]
  have hlog_nn : 0 ≤ 1 / (2 * Real.log μ) := (two_log_mu_inv_pos hμ).le
  split_ifs with hb1 hb2 ha1 ha2 ha1 ha2
  · exact le_rfl
  · linarith
  · linarith
  · have hb_pos : 0 < b := lt_of_lt_of_le (lower_pos hσ hμ) (not_lt.mp hb1)
    have h_ratio_le : σSq₀ * μ / b ≤ μ ^ 2 := by
      have h_b_ge : σSq₀ / μ ≤ b := not_lt.mp hb1
      have hμ_pos : 0 < μ := mu_pos hμ
      rw [div_le_iff₀ hb_pos]
      have h1 : σSq₀ * μ = μ ^ 2 * (σSq₀ / μ) := by
        have hμ_ne : μ ≠ 0 := hμ_pos.ne'
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left h_b_ge (sq_nonneg μ)
    have h_log_le : Real.log (σSq₀ * μ / b) ≤ Real.log (μ ^ 2) :=
      Real.log_le_log (div_pos (mul_pos hσ (mu_pos hμ)) hb_pos) h_ratio_le
    calc
      1 / (2 * Real.log μ) * Real.log (σSq₀ * μ / b)
        ≤ 1 / (2 * Real.log μ) * Real.log (μ ^ 2) := mul_le_mul_of_nonneg_left h_log_le hlog_nn
      _ = 1 := by
        rw [Real.log_pow]
        have hlog_ne : Real.log μ ≠ 0 := (log_mu_pos hμ).ne'
        push_cast
        field_simp
  · have ha_pos : 0 < a := lt_of_lt_of_le (lower_pos hσ hμ) (not_lt.mp ha1)
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    have h_div_le : σSq₀ * μ / b ≤ σSq₀ * μ / a :=
      div_le_div_of_nonneg_left (mul_pos hσ (mu_pos hμ)).le ha_pos hab
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos (mul_pos hσ (mu_pos hμ)) hb_pos) h_div_le) hlog_nn
  · linarith
  · exact zero_le_one
  · have ha_pos : 0 < a := by
      have := lower_pos hσ hμ
      linarith
    have ha2' : a ≤ σSq₀ * μ := by linarith
    have h_ge_one : 1 ≤ σSq₀ * μ / a := (one_le_div ha_pos).mpr ha2'
    exact mul_nonneg hlog_nn (Real.log_nonneg h_ge_one)
  · exact le_rfl

private theorem willieMissDetectionClosedForm_monotone {σSq₀ μ : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (pₐ hₐw : ℝ) :
    Monotone (willieMissDetectionClosedForm σSq₀ μ pₐ hₐw) := by
  intro a b hab
  rw [willieMissDetectionClosedForm_def, willieMissDetectionClosedForm_def]
  have hlog_nn : 0 ≤ 1 / (2 * Real.log μ) := (two_log_mu_inv_pos hμ).le
  split_ifs with ha1 ha2 hb1 hb2 hb1 hb2
  · exact le_rfl
  · have hb_ge : σSq₀ / μ ≤ b - pₐ * hₐw := by linarith
    have h_ge_one : 1 ≤ μ * (b - pₐ * hₐw) / σSq₀ := by
      rw [one_le_div hσ]
      have h_eq : μ * (σSq₀ / μ) = σSq₀ := by
        have hμ_ne : μ ≠ 0 := (mu_pos hμ).ne'
        field_simp
      nlinarith [mu_pos hμ]
    exact mul_nonneg hlog_nn (Real.log_nonneg h_ge_one)
  · exact zero_le_one
  · linarith
  · have ha_ge : σSq₀ / μ ≤ a - pₐ * hₐw := by linarith
    have ha_diff_pos : 0 < a - pₐ * hₐw := lt_of_lt_of_le (lower_pos hσ hμ) ha_ge
    have h_div_le : μ * (a - pₐ * hₐw) / σSq₀ ≤ μ * (b - pₐ * hₐw) / σSq₀ := by
      apply div_le_div_of_nonneg_right _ hσ.le
      exact mul_le_mul_of_nonneg_left (by linarith) (mu_pos hμ).le
    have ha_arg_pos : 0 < μ * (a - pₐ * hₐw) / σSq₀ :=
      div_pos (mul_pos (mu_pos hμ) ha_diff_pos) hσ
    exact mul_le_mul_of_nonneg_left (Real.log_le_log ha_arg_pos h_div_le) hlog_nn
  · have ha_diff_pos : 0 < a - pₐ * hₐw := lt_of_lt_of_le (lower_pos hσ hμ) (by linarith)
    have ha_le : μ * (a - pₐ * hₐw) / σSq₀ ≤ μ ^ 2 := by
      rw [div_le_iff₀ hσ]
      have ha_bound : a - pₐ * hₐw ≤ σSq₀ * μ := by linarith
      nlinarith [mu_pos hμ]
    have ha_arg_pos : 0 < μ * (a - pₐ * hₐw) / σSq₀ :=
      div_pos (mul_pos (mu_pos hμ) ha_diff_pos) hσ
    calc
      1 / (2 * Real.log μ) * Real.log (μ * (a - pₐ * hₐw) / σSq₀)
        ≤ 1 / (2 * Real.log μ) * Real.log (μ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log ha_arg_pos ha_le) hlog_nn
      _ = 1 := by
        rw [Real.log_pow]
        have hlog_ne : Real.log μ ≠ 0 := (log_mu_pos hμ).ne'
        push_cast
        field_simp
  · linarith
  · linarith
  · exact le_rfl

private theorem pmd_zero_of_le_threshold {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    {pₐ hₐw x : ℝ} (hx : x ≤ pₐ * hₐw + σSq₀ / μ) :
    willieMissDetectionClosedForm σSq₀ μ pₐ hₐw x = 0 := by
  rw [willieMissDetectionClosedForm_def]
  split_ifs with hx1 hx2
  · rfl
  · have hx_eq : x = pₐ * hₐw + σSq₀ / μ := le_antisymm hx (not_lt.mp hx1)
    rw [hx_eq]
    have h_arg : μ * (pₐ * hₐw + σSq₀ / μ - pₐ * hₐw) / σSq₀ = 1 := by
      have hσ_ne : σSq₀ ≠ 0 := hσ.ne'
      have hμ_ne : μ ≠ 0 := (mu_pos hμ).ne'
      field_simp
      ring
    rw [h_arg, Real.log_one, mul_zero]
  · have h_le : σSq₀ / μ ≤ σSq₀ * μ := by
      have := lower_le_upper hσ hμ
      linarith
    linarith

/-- `willieTotalErrorRate` is antitone on `(-∞, ϑ*]` whenever `0 < σSq₀` and `1 < μ`. -/
theorem willieTotalErrorRate_anti_left {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (pₐ hₐw : ℝ) :
    AntitoneOn (willieTotalErrorRate σSq₀ μ pₐ hₐw)
      (Set.Iic (optimalDetectionThreshold σSq₀ μ pₐ hₐw)) := by
  intro a ha b hb hab
  simp only [Set.mem_Iic] at ha hb
  rw [willieTotalErrorRate_eq_closedForm hσ hμ, willieTotalErrorRate_eq_closedForm hσ hμ]
  rw [willieTotalErrorClosedForm_def, willieTotalErrorClosedForm_def]
  rw [optimalDetectionThreshold_def] at ha hb
  rw [pmd_zero_of_le_threshold hσ hμ ha, pmd_zero_of_le_threshold hσ hμ hb, add_zero, add_zero]
  exact willieFalseAlarmClosedForm_antitone hσ hμ hab

/-- `willieTotalErrorRate` is strictly antitone on `[σ̌² / μ, ϑ*]` in the moderate-power regime
`p_a h_{aw} ≤ σ̌² (μ - μ⁻¹)`. -/
theorem willieTotalErrorRate_strictAnti_left {σSq₀ μ pₐ hₐw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hp_le : pₐ * hₐw ≤ σSq₀ * (μ - μ⁻¹)) :
    StrictAntiOn (willieTotalErrorRate σSq₀ μ pₐ hₐw)
      (Set.Icc (σSq₀ / μ) (optimalDetectionThreshold σSq₀ μ pₐ hₐw)) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  rw [willieTotalErrorRate_eq_closedForm hσ hμ, willieTotalErrorRate_eq_closedForm hσ hμ]
  rw [willieTotalErrorClosedForm_def, willieTotalErrorClosedForm_def]
  rw [optimalDetectionThreshold_def] at ha hb
  have h_mid : pₐ * hₐw + σSq₀ / μ ≤ σSq₀ * μ := by
    have h_eq : σSq₀ * (μ - μ⁻¹) + σSq₀ / μ = σSq₀ * μ := by ring
    linarith
  rw [pmd_zero_of_le_threshold hσ hμ ha.2, pmd_zero_of_le_threshold hσ hμ hb.2,
    add_zero, add_zero]
  rw [willieFalseAlarmClosedForm_def, willieFalseAlarmClosedForm_def]
  rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr ha.1 hlt).elim)]
  rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg (ha.2.trans h_mid)).elim)]
  rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hb.1 hlt).elim)]
  rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg (hb.2.trans h_mid)).elim)]
  have ha_pos : 0 < a := lt_of_lt_of_le (lower_pos hσ hμ) ha.1
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab.le
  have h_num_pos : 0 < σSq₀ * μ := mul_pos hσ (mu_pos hμ)
  have h_lt : σSq₀ * μ / b < σSq₀ * μ / a := div_lt_div_of_pos_left h_num_pos ha_pos hab
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos h_num_pos hb_pos) h_lt)
    (two_log_mu_inv_pos hμ)

private theorem pfa_add_pmd_eq_moderate {σSq₀ μ pₐ hₐw x : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hp_nn : 0 ≤ pₐ * hₐw)
    (hx1 : pₐ * hₐw + σSq₀ / μ ≤ x) (hx2 : x ≤ σSq₀ * μ) :
    willieFalseAlarmClosedForm σSq₀ μ x +
      willieMissDetectionClosedForm σSq₀ μ pₐ hₐw x =
    (1 / (2 * Real.log μ)) * Real.log (μ ^ 2 * (x - pₐ * hₐw) / x) := by
  have hx_ge_low : σSq₀ / μ ≤ x := by linarith
  have hx_le_high : x ≤ pₐ * hₐw + σSq₀ * μ := by linarith
  rw [willieFalseAlarmClosedForm_def, willieMissDetectionClosedForm_def]
  rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hx_ge_low hlt).elim)]
  rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg hx2).elim)]
  rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hx1 hlt).elim)]
  rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg hx_le_high).elim)]
  have hx_pos : 0 < x := lt_of_lt_of_le (lower_pos hσ hμ) hx_ge_low
  have h_diff_pos : 0 < x - pₐ * hₐw := by
    have := lower_pos hσ hμ
    linarith
  have h_arg1_ne : (σSq₀ * μ / x) ≠ 0 :=
    (div_pos (mul_pos hσ (mu_pos hμ)) hx_pos).ne'
  have h_arg2_ne : (μ * (x - pₐ * hₐw) / σSq₀) ≠ 0 :=
    (div_pos (mul_pos (mu_pos hμ) h_diff_pos) hσ).ne'
  have h_prod : (σSq₀ * μ / x) * (μ * (x - pₐ * hₐw) / σSq₀) =
      μ ^ 2 * (x - pₐ * hₐw) / x := by
    have hσ_ne : σSq₀ ≠ 0 := hσ.ne'
    have hx_ne : x ≠ 0 := hx_pos.ne'
    field_simp
  rw [← mul_add, ← Real.log_mul h_arg1_ne h_arg2_ne, h_prod]

private theorem pfa_eq_zero_of_gt_top {σSq₀ μ x : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ)
    (hx : σSq₀ * μ < x) :
    willieFalseAlarmClosedForm σSq₀ μ x = 0 := by
  rw [willieFalseAlarmClosedForm_def]
  have hx_ge : σSq₀ / μ ≤ x := by
    have := lower_le_upper hσ hμ
    linarith
  rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hx_ge hlt).elim)]
  rw [ite_eq_right_iff.mpr (fun hle ↦ (not_le.mpr hx hle).elim)]

private theorem pfa_at_top_eq_zero {σSq₀ μ : ℝ} (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    willieFalseAlarmClosedForm σSq₀ μ (σSq₀ * μ) = 0 := by
  rw [willieFalseAlarmClosedForm_def]
  have h_ge : σSq₀ / μ ≤ σSq₀ * μ := by
    have := lower_le_upper hσ hμ
    linarith
  rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr h_ge hlt).elim)]
  rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg le_rfl).elim)]
  have h_one : σSq₀ * μ / (σSq₀ * μ) = 1 :=
    div_self (mul_pos hσ (mu_pos hμ)).ne'
  rw [h_one, Real.log_one, mul_zero]

/-- `willieTotalErrorRate` is monotone on `[ϑ*, ∞)` whenever `0 < σSq₀`, `1 < μ`, and
`0 ≤ pₐ * hₐw`. -/
theorem willieTotalErrorRate_mono_right {σSq₀ μ pₐ hₐw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hp : 0 ≤ pₐ * hₐw) :
    MonotoneOn (willieTotalErrorRate σSq₀ μ pₐ hₐw)
      (Set.Ici (optimalDetectionThreshold σSq₀ μ pₐ hₐw)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  rw [willieTotalErrorRate_eq_closedForm hσ hμ, willieTotalErrorRate_eq_closedForm hσ hμ]
  rw [willieTotalErrorClosedForm_def, willieTotalErrorClosedForm_def]
  rw [optimalDetectionThreshold_def] at ha hb
  by_cases h_reg : pₐ * hₐw + σSq₀ / μ ≤ σSq₀ * μ
  · have h_mono_mid : ∀ u v, pₐ * hₐw + σSq₀ / μ ≤ u → u ≤ v → v ≤ σSq₀ * μ →
        (1 / (2 * Real.log μ)) * Real.log (μ ^ 2 * (u - pₐ * hₐw) / u) ≤
          (1 / (2 * Real.log μ)) * Real.log (μ ^ 2 * (v - pₐ * hₐw) / v) := by
      intro u v hu huv hv
      have hu_pos : 0 < u := by
        have := lower_pos hσ hμ
        linarith
      have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
      have hu_diff_pos : 0 < u - pₐ * hₐw := by
        have := lower_pos hσ hμ
        linarith
      have h_arg_u_pos : 0 < μ ^ 2 * (u - pₐ * hₐw) / u :=
        div_pos (mul_pos (sq_pos_of_pos (mu_pos hμ)) hu_diff_pos) hu_pos
      have h_frac_le : μ ^ 2 * (u - pₐ * hₐw) / u ≤ μ ^ 2 * (v - pₐ * hₐw) / v := by
        rw [div_le_div_iff₀ hu_pos hv_pos]
        have h_diff_eq :
            μ ^ 2 * (v - pₐ * hₐw) * u - μ ^ 2 * (u - pₐ * hₐw) * v =
              μ ^ 2 * (pₐ * hₐw) * (v - u) := by ring
        have h_nn : 0 ≤ μ ^ 2 * (pₐ * hₐw) * (v - u) :=
          mul_nonneg (mul_nonneg (sq_nonneg μ) hp) (sub_nonneg.mpr huv)
        linarith
      exact mul_le_mul_of_nonneg_left (Real.log_le_log h_arg_u_pos h_frac_le)
        (two_log_mu_inv_pos hμ).le
    by_cases ha_top : a ≤ σSq₀ * μ
    · by_cases hb_top : b ≤ σSq₀ * μ
      · rw [pfa_add_pmd_eq_moderate hσ hμ hp ha ha_top,
          pfa_add_pmd_eq_moderate hσ hμ hp hb hb_top]
        exact h_mono_mid a b ha hab hb_top
      · have hb_gt : σSq₀ * μ < b := not_le.mp hb_top
        have h_step1 : willieFalseAlarmClosedForm σSq₀ μ a +
            willieMissDetectionClosedForm σSq₀ μ pₐ hₐw a ≤
            willieFalseAlarmClosedForm σSq₀ μ (σSq₀ * μ) +
              willieMissDetectionClosedForm σSq₀ μ pₐ hₐw (σSq₀ * μ) := by
          rw [pfa_add_pmd_eq_moderate hσ hμ hp ha ha_top,
            pfa_add_pmd_eq_moderate hσ hμ hp h_reg le_rfl]
          exact h_mono_mid a (σSq₀ * μ) ha ha_top le_rfl
        rw [pfa_at_top_eq_zero hσ hμ, zero_add] at h_step1
        rw [pfa_eq_zero_of_gt_top hσ hμ hb_gt, zero_add]
        exact h_step1.trans (willieMissDetectionClosedForm_monotone hσ hμ pₐ hₐw hb_gt.le)
    · have ha_gt : σSq₀ * μ < a := not_le.mp ha_top
      have hb_gt : σSq₀ * μ < b := lt_of_lt_of_le ha_gt hab
      rw [pfa_eq_zero_of_gt_top hσ hμ ha_gt, pfa_eq_zero_of_gt_top hσ hμ hb_gt,
        zero_add, zero_add]
      exact willieMissDetectionClosedForm_monotone hσ hμ pₐ hₐw hab
  · have h_gt_top : σSq₀ * μ < pₐ * hₐw + σSq₀ / μ := not_le.mp h_reg
    have ha_gt : σSq₀ * μ < a := lt_of_lt_of_le h_gt_top ha
    have hb_gt : σSq₀ * μ < b := lt_of_lt_of_le ha_gt hab
    rw [pfa_eq_zero_of_gt_top hσ hμ ha_gt, pfa_eq_zero_of_gt_top hσ hμ hb_gt,
      zero_add, zero_add]
    exact willieMissDetectionClosedForm_monotone hσ hμ pₐ hₐw hab

/-- `willieTotalErrorRate` is strictly monotone on `[ϑ*, p_a h_{aw} + σ̌² μ]` whenever
`0 < σSq₀`, `1 < μ`, and `0 < pₐ * hₐw`. -/
theorem willieTotalErrorRate_strictMono_right {σSq₀ μ pₐ hₐw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hp : 0 < pₐ * hₐw) :
    StrictMonoOn (willieTotalErrorRate σSq₀ μ pₐ hₐw)
      (Set.Icc (optimalDetectionThreshold σSq₀ μ pₐ hₐw) (pₐ * hₐw + σSq₀ * μ)) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  rw [willieTotalErrorRate_eq_closedForm hσ hμ, willieTotalErrorRate_eq_closedForm hσ hμ]
  rw [willieTotalErrorClosedForm_def, willieTotalErrorClosedForm_def]
  rw [optimalDetectionThreshold_def] at ha hb
  have h_pmd_strict : ∀ u v, pₐ * hₐw + σSq₀ / μ ≤ u → u < v → v ≤ pₐ * hₐw + σSq₀ * μ →
      willieMissDetectionClosedForm σSq₀ μ pₐ hₐw u <
        willieMissDetectionClosedForm σSq₀ μ pₐ hₐw v := by
    intro u v hu huv hv
    have hu_le : u ≤ pₐ * hₐw + σSq₀ * μ := huv.le.trans hv
    have hv_ge : pₐ * hₐw + σSq₀ / μ ≤ v := hu.trans huv.le
    rw [willieMissDetectionClosedForm_def, willieMissDetectionClosedForm_def]
    rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hu hlt).elim)]
    rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg hu_le).elim)]
    rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hv_ge hlt).elim)]
    rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg hv).elim)]
    have hu_diff_pos : 0 < u - pₐ * hₐw := by
      have := lower_pos hσ hμ
      linarith
    have hu_arg_pos : 0 < μ * (u - pₐ * hₐw) / σSq₀ :=
      div_pos (mul_pos (mu_pos hμ) hu_diff_pos) hσ
    have h_arg_lt : μ * (u - pₐ * hₐw) / σSq₀ < μ * (v - pₐ * hₐw) / σSq₀ := by
      apply div_lt_div_of_pos_right _ hσ
      exact mul_lt_mul_of_pos_left (by linarith) (mu_pos hμ)
    exact mul_lt_mul_of_pos_left (Real.log_lt_log hu_arg_pos h_arg_lt) (two_log_mu_inv_pos hμ)
  by_cases h_reg : pₐ * hₐw + σSq₀ / μ ≤ σSq₀ * μ
  · have h_strict_mid : ∀ u v, pₐ * hₐw + σSq₀ / μ ≤ u → u < v → v ≤ σSq₀ * μ →
        (1 / (2 * Real.log μ)) * Real.log (μ ^ 2 * (u - pₐ * hₐw) / u) <
          (1 / (2 * Real.log μ)) * Real.log (μ ^ 2 * (v - pₐ * hₐw) / v) := by
      intro u v hu huv hv
      have hu_pos : 0 < u := by
        have := lower_pos hσ hμ
        linarith
      have hv_pos : 0 < v := hu_pos.trans huv
      have hu_diff_pos : 0 < u - pₐ * hₐw := by
        have := lower_pos hσ hμ
        linarith
      have h_arg_u_pos : 0 < μ ^ 2 * (u - pₐ * hₐw) / u :=
        div_pos (mul_pos (sq_pos_of_pos (mu_pos hμ)) hu_diff_pos) hu_pos
      have h_frac_lt : μ ^ 2 * (u - pₐ * hₐw) / u < μ ^ 2 * (v - pₐ * hₐw) / v := by
        rw [div_lt_div_iff₀ hu_pos hv_pos]
        have h_diff_eq :
            μ ^ 2 * (v - pₐ * hₐw) * u - μ ^ 2 * (u - pₐ * hₐw) * v =
              μ ^ 2 * (pₐ * hₐw) * (v - u) := by ring
        have h_pos : 0 < μ ^ 2 * (pₐ * hₐw) * (v - u) :=
          mul_pos (mul_pos (sq_pos_of_pos (mu_pos hμ)) hp) (sub_pos.mpr huv)
        linarith
      exact mul_lt_mul_of_pos_left (Real.log_lt_log h_arg_u_pos h_frac_lt)
        (two_log_mu_inv_pos hμ)
    by_cases ha_top : a ≤ σSq₀ * μ
    · by_cases hb_top : b ≤ σSq₀ * μ
      · rw [pfa_add_pmd_eq_moderate hσ hμ hp.le ha.1 ha_top,
          pfa_add_pmd_eq_moderate hσ hμ hp.le hb.1 hb_top]
        exact h_strict_mid a b ha.1 hab hb_top
      · have hb_gt : σSq₀ * μ < b := not_le.mp hb_top
        have h_le_mid : willieFalseAlarmClosedForm σSq₀ μ a +
            willieMissDetectionClosedForm σSq₀ μ pₐ hₐw a ≤
            willieMissDetectionClosedForm σSq₀ μ pₐ hₐw (σSq₀ * μ) := by
          by_cases ha_eq : a = σSq₀ * μ
          · rw [ha_eq, pfa_at_top_eq_zero hσ hμ, zero_add]
          · have ha_lt : a < σSq₀ * μ := lt_of_le_of_ne ha_top ha_eq
            have hlt := h_strict_mid a (σSq₀ * μ) ha.1 ha_lt le_rfl
            rw [← pfa_add_pmd_eq_moderate hσ hμ hp.le ha.1 ha_top,
              ← pfa_add_pmd_eq_moderate hσ hμ hp.le h_reg le_rfl,
              pfa_at_top_eq_zero hσ hμ, zero_add] at hlt
            exact hlt.le
        have h_lt_b : willieMissDetectionClosedForm σSq₀ μ pₐ hₐw (σSq₀ * μ) <
            willieMissDetectionClosedForm σSq₀ μ pₐ hₐw b :=
          h_pmd_strict (σSq₀ * μ) b h_reg hb_gt hb.2
        rw [pfa_eq_zero_of_gt_top hσ hμ hb_gt, zero_add]
        exact lt_of_le_of_lt h_le_mid h_lt_b
    · have ha_gt : σSq₀ * μ < a := not_le.mp ha_top
      have hb_gt : σSq₀ * μ < b := ha_gt.trans hab
      rw [pfa_eq_zero_of_gt_top hσ hμ ha_gt, pfa_eq_zero_of_gt_top hσ hμ hb_gt,
        zero_add, zero_add]
      exact h_pmd_strict a b ha.1 hab hb.2
  · have h_gt_top : σSq₀ * μ < pₐ * hₐw + σSq₀ / μ := not_le.mp h_reg
    have ha_gt : σSq₀ * μ < a := lt_of_lt_of_le h_gt_top ha.1
    have hb_gt : σSq₀ * μ < b := ha_gt.trans hab
    rw [pfa_eq_zero_of_gt_top hσ hμ ha_gt, pfa_eq_zero_of_gt_top hσ hμ hb_gt,
      zero_add, zero_add]
    exact h_pmd_strict a b ha.1 hab hb.2

/-- **Theorem 1 (Moderate-Power Regime)**: When `0 < σSq₀`, `1 < μ`, `0 ≤ p_a h_{aw}`, and
`p_a h_{aw} ≤ σ̌² (μ - μ⁻¹)`, Willie's total error rate at `ϑ* = p_a h_{aw} + σ̌² / μ` equals
`minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw`, and `ϑ*` globally minimizes `willieTotalErrorRate`
over `ℝ`. -/
theorem theorem_one_moderate_regime {σSq₀ μ pₐ hₐw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hp_nn : 0 ≤ pₐ * hₐw)
    (hp_le : pₐ * hₐw ≤ σSq₀ * (μ - μ⁻¹)) :
    willieTotalErrorRate σSq₀ μ pₐ hₐw (optimalDetectionThreshold σSq₀ μ pₐ hₐw) =
      minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw ∧
    (∀ ϑ : ℝ, minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw ≤
      willieTotalErrorRate σSq₀ μ pₐ hₐw ϑ) ∧
    IsMinOn (willieTotalErrorRate σSq₀ μ pₐ hₐw) Set.univ
      (optimalDetectionThreshold σSq₀ μ pₐ hₐw) := by
  have h_eq : willieTotalErrorRate σSq₀ μ pₐ hₐw (optimalDetectionThreshold σSq₀ μ pₐ hₐw) =
      minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw := by
    rw [willieTotalErrorRate_eq_closedForm hσ hμ, willieTotalErrorClosedForm_def,
      optimalDetectionThreshold_def, minTotalErrorRatePaperFormula_def]
    have h_mid : pₐ * hₐw + σSq₀ / μ ≤ σSq₀ * μ := by
      have h_eq' : σSq₀ * (μ - μ⁻¹) + σSq₀ / μ = σSq₀ * μ := by ring
      linarith
    have h_ge_low : σSq₀ / μ ≤ pₐ * hₐw + σSq₀ / μ := by linarith
    rw [willieFalseAlarmClosedForm_def]
    rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr h_ge_low hlt).elim)]
    rw [ite_eq_left_iff.mpr (fun hneg ↦ (hneg h_mid).elim)]
    rw [pmd_zero_of_le_threshold hσ hμ le_rfl, add_zero, mul_comm σSq₀ μ]
  have h_min : ∀ ϑ : ℝ, willieTotalErrorRate σSq₀ μ pₐ hₐw
      (optimalDetectionThreshold σSq₀ μ pₐ hₐw) ≤ willieTotalErrorRate σSq₀ μ pₐ hₐw ϑ := by
    intro ϑ
    rcases le_or_gt ϑ (optimalDetectionThreshold σSq₀ μ pₐ hₐw) with hϑ | hϑ
    · exact willieTotalErrorRate_anti_left hσ hμ pₐ hₐw hϑ (Set.mem_Iic.mpr le_rfl) hϑ
    · exact willieTotalErrorRate_mono_right hσ hμ hp_nn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hϑ.le) hϑ.le
  refine ⟨h_eq, ?_, ?_⟩
  · intro ϑ
    rw [← h_eq]
    exact h_min ϑ
  · rw [isMinOn_univ_iff]
    exact h_min

/-- **Theorem 1 (High-Power Regime)**: When `0 < σSq₀`, `1 < μ`, and
`σ̌² (μ - μ⁻¹) < p_a h_{aw}`, Willie's total error rate vanishes at `ϑ* = p_a h_{aw} + σ̌² / μ`,
and `ϑ*` globally minimizes `willieTotalErrorRate` over `ℝ`. -/
theorem theorem_one_high_power_regime {σSq₀ μ pₐ hₐw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hp_gt : σSq₀ * (μ - μ⁻¹) < pₐ * hₐw) :
    willieTotalErrorRate σSq₀ μ pₐ hₐw (optimalDetectionThreshold σSq₀ μ pₐ hₐw) = 0 ∧
    IsMinOn (willieTotalErrorRate σSq₀ μ pₐ hₐw) Set.univ
      (optimalDetectionThreshold σSq₀ μ pₐ hₐw) := by
  have h_gt_top : σSq₀ * μ < optimalDetectionThreshold σSq₀ μ pₐ hₐw := by
    rw [optimalDetectionThreshold_def]
    have h_eq : σSq₀ * (μ - μ⁻¹) + σSq₀ / μ = σSq₀ * μ := by ring
    linarith
  have h_zero : willieTotalErrorRate σSq₀ μ pₐ hₐw
      (optimalDetectionThreshold σSq₀ μ pₐ hₐw) = 0 := by
    rw [willieTotalErrorRate_eq_closedForm hσ hμ, willieTotalErrorClosedForm_def]
    rw [pfa_eq_zero_of_gt_top hσ hμ h_gt_top]
    rw [optimalDetectionThreshold_def, pmd_zero_of_le_threshold hσ hμ le_rfl, add_zero]
  refine ⟨h_zero, ?_⟩
  rw [isMinOn_univ_iff]
  intro ϑ
  rw [h_zero]
  exact willieTotalErrorRate_nonneg σSq₀ μ pₐ hₐw ϑ

/-! ### 4. Covertness Constraint Equivalence and Comparative Statics -/

/-- Equivalence between the covertness constraint `ξ* ≥ 1 - ε_w` and the closed-form transmit
power cap
`p_a ≤ (σ̌² / h_{aw}) (μ^{2 ε_w - 1} - μ⁻¹)`. -/
theorem covertness_constraint_iff_power_le {σSq₀ μ pₐ hₐw εw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hh : 0 < hₐw) (hp : 0 ≤ pₐ) :
    1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw ↔
      pₐ ≤ (σSq₀ / hₐw) * (μ ^ (2 * εw - 1) - μ⁻¹) := by
  rw [minTotalErrorRatePaperFormula_def]
  have hμ_pos : 0 < μ := mu_pos hμ
  have h2log_pos : 0 < 2 * Real.log μ := two_log_mu_pos hμ
  have hdenom_pos : 0 < pₐ * hₐw + σSq₀ / μ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp hh.le) (lower_pos hσ hμ)
  have hratio_pos : 0 < μ * σSq₀ / (pₐ * hₐw + σSq₀ / μ) :=
    div_pos (mul_pos hμ_pos hσ) hdenom_pos
  have h_mul_eq :
      (1 / (2 * Real.log μ)) * Real.log (μ * σSq₀ / (pₐ * hₐw + σSq₀ / μ)) =
        Real.log (μ * σSq₀ / (pₐ * hₐw + σSq₀ / μ)) / (2 * Real.log μ) := by
    ring
  rw [h_mul_eq, le_div_iff₀ h2log_pos]
  rw [Real.le_log_iff_exp_le hratio_pos]
  have h_exp_eq : Real.exp ((1 - εw) * (2 * Real.log μ)) = μ ^ (2 - 2 * εw) := by
    rw [Real.rpow_def_of_pos hμ_pos]
    congr 1
    ring
  rw [h_exp_eq, le_div_iff₀ hdenom_pos]
  have h_rpow_prod : μ ^ (2 * εw - 1) * μ ^ (2 - 2 * εw) = μ := by
    rw [← Real.rpow_add hμ_pos]
    have h_exp_sum : (2 * εw - 1) + (2 - 2 * εw) = (1 : ℝ) := by ring
    rw [h_exp_sum, Real.rpow_one]
  have h_rpow_pos : 0 < μ ^ (2 - 2 * εw) := Real.rpow_pos_of_pos hμ_pos _
  have h_id : μ ^ (2 - 2 * εw) * (σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) + σSq₀ / μ) = μ * σSq₀ := by
    have h1 : σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) + σSq₀ / μ = σSq₀ * μ ^ (2 * εw - 1) := by ring
    rw [h1]
    calc
      μ ^ (2 - 2 * εw) * (σSq₀ * μ ^ (2 * εw - 1))
        = σSq₀ * (μ ^ (2 * εw - 1) * μ ^ (2 - 2 * εw)) := by ring
      _ = σSq₀ * μ := by rw [h_rpow_prod]
      _ = μ * σSq₀ := mul_comm σSq₀ μ
  constructor
  · intro h
    have h_prod_le : μ ^ (2 - 2 * εw) * (pₐ * hₐw + σSq₀ / μ) ≤
        μ ^ (2 - 2 * εw) * (σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) + σSq₀ / μ) := by
      linarith
    have h_inner : pₐ * hₐw + σSq₀ / μ ≤ σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) + σSq₀ / μ :=
      (mul_le_mul_iff_right₀ h_rpow_pos).mp h_prod_le
    have h_paw : pₐ * hₐw ≤ σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) := by linarith
    have hh_ne : hₐw ≠ 0 := hh.ne'
    calc
      pₐ = (pₐ * hₐw) / hₐw := by field_simp
      _ ≤ (σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹)) / hₐw := div_le_div_of_nonneg_right h_paw hh.le
      _ = (σSq₀ / hₐw) * (μ ^ (2 * εw - 1) - μ⁻¹) := by ring
  · intro h
    have h_paw : pₐ * hₐw ≤ σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) := by
      have hh_ne : hₐw ≠ 0 := hh.ne'
      calc
        pₐ * hₐw ≤ (σSq₀ / hₐw) * (μ ^ (2 * εw - 1) - μ⁻¹) * hₐw :=
          mul_le_mul_of_nonneg_right h hh.le
        _ = σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) := by field_simp
    have h_inner : pₐ * hₐw + σSq₀ / μ ≤ σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) + σSq₀ / μ := by
      linarith
    have h_prod_le : μ ^ (2 - 2 * εw) * (pₐ * hₐw + σSq₀ / μ) ≤
        μ ^ (2 - 2 * εw) * (σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) + σSq₀ / μ) :=
      mul_le_mul_of_nonneg_left h_inner h_rpow_pos.le
    linarith

/-- For `ε_w < 1`, the covertness constraint `1 - ε_w ≤ ξ*` automatically implies the
moderate-power regime bound `p_a h_{aw} ≤ σ̌² (μ - μ⁻¹)`. -/
theorem covertness_constraint_implies_moderate_regime {σSq₀ μ pₐ hₐw εw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hh : 0 < hₐw) (hp : 0 ≤ pₐ) (hε1 : εw < 1)
    (hcov : 1 - εw ≤ minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw) :
    pₐ * hₐw ≤ σSq₀ * (μ - μ⁻¹) := by
  have hp_le : pₐ ≤ (σSq₀ / hₐw) * (μ ^ (2 * εw - 1) - μ⁻¹) :=
    (covertness_constraint_iff_power_le hσ hμ hh hp).mp hcov
  have h_rpow_le : μ ^ (2 * εw - 1) ≤ μ := by
    calc
      μ ^ (2 * εw - 1) ≤ μ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hμ.le (by linarith)
      _ = μ := Real.rpow_one μ
  have hh_ne : hₐw ≠ 0 := hh.ne'
  calc
    pₐ * hₐw ≤ ((σSq₀ / hₐw) * (μ ^ (2 * εw - 1) - μ⁻¹)) * hₐw :=
      mul_le_mul_of_nonneg_right hp_le hh.le
    _ = σSq₀ * (μ ^ (2 * εw - 1) - μ⁻¹) := by field_simp
    _ ≤ σSq₀ * (μ - μ⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hσ.le

/-- `minTotalErrorRatePaperFormula` is strictly decreasing in Alice's transmit power `p_a ≥ 0`
whenever `0 < σSq₀`, `1 < μ`, and `0 < h_{aw}` (Section IV, Fig. 2). -/
theorem minTotalErrorRatePaperFormula_strictAnti_power {σSq₀ μ hₐw : ℝ}
    (hσ : 0 < σSq₀) (hμ : 1 < μ) (hh : 0 < hₐw) :
    StrictAntiOn (fun pₐ ↦ minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hp
  simp only [Set.mem_Ici] at hp₁ hp₂
  dsimp only
  rw [minTotalErrorRatePaperFormula_def, minTotalErrorRatePaperFormula_def]
  have hd₁ : 0 < p₁ * hₐw + σSq₀ / μ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp₁ hh.le) (lower_pos hσ hμ)
  have hd₂ : 0 < p₂ * hₐw + σSq₀ / μ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hp₂ hh.le) (lower_pos hσ hμ)
  have hd_lt : p₁ * hₐw + σSq₀ / μ < p₂ * hₐw + σSq₀ / μ := by
    nlinarith [hh]
  have hnum_pos : 0 < μ * σSq₀ := mul_pos (mu_pos hμ) hσ
  have h_ratio_lt : μ * σSq₀ / (p₂ * hₐw + σSq₀ / μ) <
      μ * σSq₀ / (p₁ * hₐw + σSq₀ / μ) :=
    div_lt_div_of_pos_left hnum_pos hd₁ hd_lt
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hnum_pos hd₂) h_ratio_lt) (two_log_mu_inv_pos hμ)

/-- Under the path-loss model `h_{aw}(d) = χ d^{-α}` with `χ > 0`, `α > 0`, `p_a > 0`,
`σ̌² > 0`, and `μ > 1`, Willie's minimum error rate `ξ*` strictly **increases** with the
Alice–Willie distance `d > 0` (rigorous correction to the verbal slip in Section IV). -/
theorem minTotalErrorRatePaperFormula_strictMono_distance {χ α pₐ σSq₀ μ : ℝ}
    (hχ : 0 < χ) (hα : 0 < α) (hp : 0 < pₐ) (hσ : 0 < σSq₀) (hμ : 1 < μ) :
    StrictMonoOn
      (fun d ↦ minTotalErrorRatePaperFormula σSq₀ μ pₐ (pathLossChannelGain χ d α))
      (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hd
  simp only [Set.mem_Ioi] at hd₁ hd₂
  dsimp only
  rw [minTotalErrorRatePaperFormula_def, minTotalErrorRatePaperFormula_def]
  rw [pathLossChannelGain_def, pathLossChannelGain_def]
  have h_rpow_lt : d₂ ^ (-α) < d₁ ^ (-α) :=
    Real.rpow_lt_rpow_of_neg hd₁ hd (neg_lt_zero.mpr hα)
  have h_gain_lt : χ * d₂ ^ (-α) < χ * d₁ ^ (-α) :=
    mul_lt_mul_of_pos_left h_rpow_lt hχ
  have hd₂_pos : 0 < pₐ * (χ * d₂ ^ (-α)) + σSq₀ / μ := by
    have h1 : 0 < χ * d₂ ^ (-α) := mul_pos hχ (Real.rpow_pos_of_pos hd₂ _)
    exact add_pos (mul_pos hp h1) (lower_pos hσ hμ)
  have hd_lt : pₐ * (χ * d₂ ^ (-α)) + σSq₀ / μ < pₐ * (χ * d₁ ^ (-α)) + σSq₀ / μ := by
    nlinarith [hp]
  have hnum_pos : 0 < μ * σSq₀ := mul_pos (mu_pos hμ) hσ
  have h_ratio_lt : μ * σSq₀ / (pₐ * (χ * d₁ ^ (-α)) + σSq₀ / μ) <
      μ * σSq₀ / (pₐ * (χ * d₂ ^ (-α)) + σSq₀ / μ) :=
    div_lt_div_of_pos_left hnum_pos hd₂_pos hd_lt
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hnum_pos (hd₂_pos.trans hd_lt)) h_ratio_lt)
    (two_log_mu_inv_pos hμ)

end Papers.arxiv_2205_01533
