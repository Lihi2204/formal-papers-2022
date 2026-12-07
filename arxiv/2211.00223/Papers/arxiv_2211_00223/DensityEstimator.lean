module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection with Leave-one-out Density Estimation", arXiv:2211.00223 (v2),
   https://arxiv.org/abs/2211.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00223.DensityDefs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma II.1: Connecting MISE, KL Loss, and Total Log-Ratio Variance

This module formalizes Lemma II.1 of Yuchen Liang and Venugopal V. Veeravalli,
*"Quickest Change Detection with Leave-one-out Density Estimation"* (`arXiv:2211.00223v2`),
together with:
- Automatic finiteness of `μ (densitySupport p)` and automatic integrability / `MemLp 2` bounds
  from `SatisfiesBoundedSupportDensity`.
- `lemma_Dest_klLoss`, `lemma_Dest_klLoss_rate`, `variance_log_ratio_le_mul_mise`,
  `totalLogRatioVariance_le_mul_sum_mise`, `lemma_Dest_totalVariance`,
  `lemma_Dest_totalVariance_rpow`, `lemma_Dest_totalVariance_of_succ_mise`, `lemma_Dest`, and
  `lemma_Dest_pos_and_rate_range`.
- Counterexamples to the unadjusted `(n - k + 1)^(2 - β₁)` variance factor
  (`exists_lemma_Dest_unadjusted_variance_counterexample`) and to the literal bounded-support KL
  bound without support containment
  (`exists_lemma_Dest_kl_without_support_containment_counterexample`).
- Non-vacuity witness on `ℝ` with Lebesgue measure (`exists_boundedSupportDensity_real_witness`).

## Main declarations

- `Papers.arxiv_2211_00223.measure_densitySupport_le_ofReal_inv`
- `Papers.arxiv_2211_00223.densityKL_le_inv_mul_integratedSqError`
- `Papers.arxiv_2211_00223.integral_mul_sq_log_div_le_mul_integratedSqError`
- `Papers.arxiv_2211_00223.variance_log_ratio_le_mul_mise`
- `Papers.arxiv_2211_00223.variance_finset_sum_le_card_mul_sum`
- `Papers.arxiv_2211_00223.lemma_Dest_klLoss`
- `Papers.arxiv_2211_00223.lemma_Dest_klLoss_rate`
- `Papers.arxiv_2211_00223.totalLogRatioVariance_le_mul_sum_mise`
- `Papers.arxiv_2211_00223.lemma_Dest_totalVariance`
- `Papers.arxiv_2211_00223.lemma_Dest_totalVariance_rpow`
- `Papers.arxiv_2211_00223.lemma_Dest_totalVariance_of_succ_mise`
- `Papers.arxiv_2211_00223.lemma_Dest`
- `Papers.arxiv_2211_00223.lemma_Dest_pos_and_rate_range`
- `Papers.arxiv_2211_00223.exists_lemma_Dest_unadjusted_variance_counterexample`
- `Papers.arxiv_2211_00223.exists_lemma_Dest_kl_without_support_containment_counterexample`
- `Papers.arxiv_2211_00223.exists_boundedSupportDensity_real_witness`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_00223

/-! ### Pointwise logarithmic inequalities and deterministic KL / log-ratio bounds -/

section PointwiseBounds

private lemma mul_log_div_le_sq_div_add_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) ≤ (a - b) ^ 2 / b + (a - b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h : (0 - b) ^ 2 / b + (0 - b) = 0 := by field_simp [hb.ne']; ring
    linarith [show (0 : ℝ) * Real.log (0 / b) = 0 by ring]
  · have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hb)
    have hmul : a * Real.log (a / b) ≤ a * (a / b - 1) :=
      mul_le_mul_of_nonneg_left hlog ha
    have hid : a * (a / b - 1) = (a - b) ^ 2 / b + (a - b) := by
      field_simp [hb.ne']; ring
    linarith

private lemma mul_log_div_le_sq_div_lower_add_sub {a b ζ_low : ℝ} (ha : 0 ≤ a) (hζ : 0 < ζ_low)
    (hb : ζ_low ≤ b) :
    a * Real.log (a / b) ≤ (b - a) ^ 2 / ζ_low + (a - b) := by
  have hb_pos : 0 < b := hζ.trans_le hb
  have h1 := mul_log_div_le_sq_div_add_sub ha hb_pos
  have h2 : (a - b) ^ 2 / b ≤ (b - a) ^ 2 / ζ_low := by
    rw [sub_sq_comm a b]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hζ hb
  linarith

private lemma abs_log_div_le_abs_sub_div {a b ζ_low : ℝ} (hζ : 0 < ζ_low) (ha : ζ_low ≤ a)
    (hb : ζ_low ≤ b) :
    |Real.log (a / b)| ≤ |b - a| / ζ_low := by
  have ha_pos : 0 < a := hζ.trans_le ha
  have hb_pos : 0 < b := hζ.trans_le hb
  rcases le_total b a with hba | hab
  · have h1 : 1 ≤ a / b := (one_le_div hb_pos).mpr hba
    have hlog_nn : 0 ≤ Real.log (a / b) := Real.log_nonneg h1
    have hlog_le : Real.log (a / b) ≤ (a - b) / b := by
      have h := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
      have hid : a / b - 1 = (a - b) / b := by field_simp [hb_pos.ne']
      linarith
    rw [abs_of_nonneg hlog_nn, abs_sub_comm b a, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hlog_le.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hζ hb)
  · have h1 : 1 ≤ b / a := (one_le_div ha_pos).mpr hab
    have hlog_nn : 0 ≤ Real.log (b / a) := Real.log_nonneg h1
    have hlog_eq : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    have hlog_le : Real.log (b / a) ≤ (b - a) / a := by
      have h := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      have hid : b / a - 1 = (b - a) / a := by field_simp [ha_pos.ne']
      linarith
    rw [hlog_eq, abs_neg, abs_of_nonneg hlog_nn, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact hlog_le.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hζ ha)

private lemma sq_log_div_le_sq_sub_div_sq {a b ζ_low : ℝ} (hζ : 0 < ζ_low) (ha : ζ_low ≤ a)
    (hb : ζ_low ≤ b) :
    Real.log (a / b) ^ 2 ≤ (b - a) ^ 2 / ζ_low ^ 2 := by
  have habs := abs_log_div_le_abs_sub_div hζ ha hb
  have hsq : |Real.log (a / b)| ^ 2 ≤ (|b - a| / ζ_low) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  simpa only [sq_abs, div_pow] using hsq

private lemma mul_sq_log_div_le_mul_sq_sub {a b ζ_low ζ_high : ℝ} (hζ : 0 < ζ_low)
    (ha_low : ζ_low ≤ a) (ha_high : a ≤ ζ_high) (hb_low : ζ_low ≤ b) :
    a * Real.log (a / b) ^ 2 ≤ (ζ_high / ζ_low ^ 2) * (b - a) ^ 2 := by
  have ha_nn : 0 ≤ a := (hζ.trans_le ha_low).le
  calc a * Real.log (a / b) ^ 2
      ≤ a * ((b - a) ^ 2 / ζ_low ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_log_div_le_sq_sub_div_sq hζ ha_low hb_low) ha_nn
    _ ≤ ζ_high * ((b - a) ^ 2 / ζ_low ^ 2) :=
        mul_le_mul_of_nonneg_right ha_high (div_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (ζ_high / ζ_low ^ 2) * (b - a) ^ 2 := by ring

private lemma abs_log_div_le_log_ratio {a b ζ_low ζ_high : ℝ} (hζ : 0 < ζ_low)
    (ha_low : ζ_low ≤ a) (ha_high : a ≤ ζ_high) (hb_low : ζ_low ≤ b) (hb_high : b ≤ ζ_high) :
    |Real.log (a / b)| ≤ Real.log (ζ_high / ζ_low) := by
  have ha_pos : 0 < a := hζ.trans_le ha_low
  have hb_pos : 0 < b := hζ.trans_le hb_low
  have hζ_high_pos : 0 < ζ_high := ha_pos.trans_le ha_high
  rw [abs_le]
  constructor
  · have h1 : ζ_low / ζ_high ≤ a / b := div_le_div₀ ha_pos.le ha_low hb_pos hb_high
    have hlog := Real.log_le_log (div_pos hζ hζ_high_pos) h1
    have hinv : Real.log (ζ_low / ζ_high) = -Real.log (ζ_high / ζ_low) := by
      rw [← Real.log_inv, inv_div]
    linarith
  · have h2 : a / b ≤ ζ_high / ζ_low := div_le_div₀ hζ_high_pos.le ha_high hζ hb_low
    exact Real.log_le_log (div_pos ha_pos hb_pos) h2

/-- If `p` is a probability density with `0 < ζ_low ≤ p x` on `densitySupport p`, then
`μ (densitySupport p) ≤ ENNReal.ofReal ζ_low⁻¹ < ⊤`. -/
theorem measure_densitySupport_le_ofReal_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → ℝ} {ζ_low : ℝ} (hζ : 0 < ζ_low) (hp : IsDensityWithRespectTo μ p)
    (hp_low : ∀ x ∈ densitySupport p, ζ_low ≤ p x) :
    μ (densitySupport p) ≤ ENNReal.ofReal ζ_low⁻¹ := by
  have hmeas : MeasurableSet (densitySupport p) := measurableSet_densitySupport hp.measurable
  have h1 : ENNReal.ofReal ζ_low * μ (densitySupport p) ≤ 1 := by
    calc ENNReal.ofReal ζ_low * μ (densitySupport p)
        = ∫⁻ _ in densitySupport p, ENNReal.ofReal ζ_low ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in densitySupport p, ENNReal.ofReal (p x) ∂μ :=
          setLIntegral_mono' hmeas fun x hx ↦ ENNReal.ofReal_le_ofReal (hp_low x hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (p x) ∂μ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ x, p x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg)).symm
      _ = 1 := by rw [hp.integral_eq_one, ENNReal.ofReal_one]
  have hζ_ne0 : ENNReal.ofReal ζ_low ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have hζ_top : ENNReal.ofReal ζ_low ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ (densitySupport p)
      = (ENNReal.ofReal ζ_low)⁻¹ * (ENNReal.ofReal ζ_low * μ (densitySupport p)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hζ_ne0 hζ_top, one_mul]
    _ ≤ (ENNReal.ofReal ζ_low)⁻¹ * 1 := by gcongr
    _ = ENNReal.ofReal ζ_low⁻¹ := by rw [mul_one, ENNReal.ofReal_inv_of_pos hζ]

private lemma ae_eq_zero_outside_densitySupport {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp : IsDensityWithRespectTo μ p) (hq : IsDensityWithRespectTo μ q)
    (hq_supp : ∫ x in densitySupport p, q x ∂μ = 1) :
    ∀ᵐ x ∂(μ.restrict (densitySupport p)ᶜ), q x = 0 := by
  have hmeas : MeasurableSet (densitySupport p) := measurableSet_densitySupport hp.measurable
  have hadd := integral_add_compl hmeas hq.integrable
  have hcompl_zero : ∫ x in (densitySupport p)ᶜ, q x ∂μ = 0 := by
    linarith [hq.integral_eq_one, hq_supp, hadd]
  exact (integral_eq_zero_iff_of_nonneg (fun x ↦ hq.nonneg x) hq.integrable.integrableOn).mp
    hcompl_zero

private lemma isFiniteMeasure_restrict_densitySupport {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : α → ℝ} {ζ_low : ℝ} (hζ : 0 < ζ_low)
    (hp : IsDensityWithRespectTo μ p) (hp_low : ∀ x ∈ densitySupport p, ζ_low ≤ p x) :
    IsFiniteMeasure (μ.restrict (densitySupport p)) :=
  ⟨by
    simpa only [Measure.restrict_apply_univ] using
      (measure_densitySupport_le_ofReal_inv hζ hp hp_low).trans_lt ENNReal.ofReal_lt_top⟩

/-- Deterministic KL-to-ISE inequality from the proof of Lemma II.1:
if `p` and `q` are densities with respect to `μ` supported on `densitySupport p` such that
`0 < ζ_low ≤ p(x), q(x) ≤ ζ_high` for `x ∈ densitySupport p`, then
`densityKL μ p q ≤ ζ_low⁻¹ * integratedSqError μ p q`. -/
theorem densityKL_le_inv_mul_integratedSqError {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} {ζ_low ζ_high : ℝ} (hζ : 0 < ζ_low) (hp : IsDensityWithRespectTo μ p)
    (hq : IsDensityWithRespectTo μ q) (hq_supp : ∫ x in densitySupport p, q x ∂μ = 1)
    (hp_bdd : ∀ x ∈ densitySupport p, ζ_low ≤ p x ∧ p x ≤ ζ_high)
    (hq_bdd : ∀ x ∈ densitySupport p, ζ_low ≤ q x ∧ q x ≤ ζ_high) :
    densityKL μ p q ≤ ζ_low⁻¹ * integratedSqError μ p q := by
  have hmeas : MeasurableSet (densitySupport p) := measurableSet_densitySupport hp.measurable
  have _ : IsFiniteMeasure (μ.restrict (densitySupport p)) :=
    isFiniteMeasure_restrict_densitySupport hζ hp fun x hx ↦ (hp_bdd x hx).1
  have hkl_int : IntegrableOn (fun x ↦ p x * Real.log (p x / q x)) (densitySupport p) μ := by
    refine Integrable.mono' (integrable_const (ζ_high * Real.log (ζ_high / ζ_low))) ?_ ?_
    · exact (hp.measurable.mul (Real.measurable_log.comp
        (hp.measurable.div hq.measurable))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hmeas] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg x)]
      exact mul_le_mul (hp_bdd x hx).2
        (abs_log_div_le_log_ratio hζ (hp_bdd x hx).1 (hp_bdd x hx).2
          (hq_bdd x hx).1 (hq_bdd x hx).2)
        (abs_nonneg _) (by linarith [(hp_bdd x hx).1, (hp_bdd x hx).2])
  have hise_on : IntegrableOn (fun x ↦ (q x - p x) ^ 2) (densitySupport p) μ := by
    refine Integrable.mono' (integrable_const (ζ_high ^ 2)) ?_ ?_
    · exact ((hq.measurable.sub hp.measurable).pow_const 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hmeas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |q x - p x| ≤ ζ_high := by
        rw [abs_le]
        constructor <;>
          linarith [(hp_bdd x hx).1, (hp_bdd x hx).2, (hq_bdd x hx).1, (hq_bdd x hx).2]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hise_full : Integrable (fun x ↦ (q x - p x) ^ 2) μ := by
    rw [← integrableOn_univ, ← Set.union_compl_self (densitySupport p)]
    refine hise_on.union ?_
    have hzero : ∀ᵐ x ∂(μ.restrict (densitySupport p)ᶜ), (q x - p x) ^ 2 = 0 := by
      filter_upwards [ae_eq_zero_outside_densitySupport hp hq hq_supp,
        ae_restrict_mem hmeas.compl] with x hqx hpx
      rw [Set.mem_compl_iff, mem_densitySupport_iff] at hpx
      have hp0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp.nonneg x)
      simp [hqx, hp0]
    exact (integrable_zero _ _ _).congr (hzero.mono fun _ h ↦ h.symm)
  have hsub_on : IntegrableOn (fun x ↦ p x - q x) (densitySupport p) μ :=
    hp.integrable.integrableOn.sub hq.integrable.integrableOn
  have hp_supp : ∫ x in densitySupport p, p x ∂μ = 1 := by
    have hadd := integral_add_compl hmeas hp.integrable
    have hcompl : ∫ x in (densitySupport p)ᶜ, p x ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem hmeas.compl] with x hx
      rw [Set.mem_compl_iff, mem_densitySupport_iff] at hx
      exact le_antisymm (not_lt.mp hx) (hp.nonneg x)
    linarith [hp.integral_eq_one, hadd, hcompl]
  rw [densityKL_eq_setIntegral_densitySupport μ hp.measurable hp.nonneg q]
  have hle : ∫ x in densitySupport p, p x * Real.log (p x / q x) ∂μ ≤
      ∫ x in densitySupport p, ((q x - p x) ^ 2 / ζ_low + (p x - q x)) ∂μ := by
    refine integral_mono_ae hkl_int ((hise_on.div_const ζ_low).add hsub_on) ?_
    filter_upwards [ae_restrict_mem hmeas] with x hx
    exact mul_log_div_le_sq_div_lower_add_sub (hp.nonneg x) hζ (hq_bdd x hx).1
  rw [integral_add (hise_on.div_const ζ_low) hsub_on,
    integral_sub hp.integrable.integrableOn hq.integrable.integrableOn,
    hp_supp, hq_supp, sub_self, add_zero, integral_div, div_eq_inv_mul] at hle
  have hset_le : ∫ x in densitySupport p, (q x - p x) ^ 2 ∂μ ≤ integratedSqError μ p q := by
    rw [integratedSqError_def]
    exact setIntegral_le_integral hise_full (ae_of_all _ fun x ↦ sq_nonneg _)
  exact hle.trans (mul_le_mul_of_nonneg_left hset_le (inv_nonneg.mpr hζ.le))

/-- Deterministic second-moment log-ratio inequality from the proof of Lemma II.1: if `0 < ζ_low
≤ p(x), q(x) ≤ ζ_high` on `densitySupport p` and
`∫ x in densitySupport p, q x ∂μ = 1`, then
`∫ x, p x * (Real.log (p x / q x))^2 ∂μ ≤ (ζ_high / ζ_low^2) * integratedSqError μ p q`. -/
theorem integral_mul_sq_log_div_le_mul_integratedSqError {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q : α → ℝ} {ζ_low ζ_high : ℝ} (hζ : 0 < ζ_low)
    (hp : IsDensityWithRespectTo μ p) (hq : IsDensityWithRespectTo μ q)
    (hq_supp : ∫ x in densitySupport p, q x ∂μ = 1)
    (hp_bdd : ∀ x ∈ densitySupport p, ζ_low ≤ p x ∧ p x ≤ ζ_high)
    (hq_bdd : ∀ x ∈ densitySupport p, ζ_low ≤ q x ∧ q x ≤ ζ_high) :
    ∫ x, p x * Real.log (p x / q x) ^ 2 ∂μ ≤
      (ζ_high / ζ_low ^ 2) * integratedSqError μ p q := by
  have hmeas : MeasurableSet (densitySupport p) := measurableSet_densitySupport hp.measurable
  have _ : IsFiniteMeasure (μ.restrict (densitySupport p)) :=
    isFiniteMeasure_restrict_densitySupport hζ hp fun x hx ↦ (hp_bdd x hx).1
  have hζ_high_nn : 0 ≤ ζ_high := by
    rcases hp.densitySupport_nonempty with ⟨x₀, hx₀⟩
    linarith [(hp_bdd x₀ hx₀).1, (hp_bdd x₀ hx₀).2]
  have hsq_on : IntegrableOn (fun x ↦ p x * Real.log (p x / q x) ^ 2) (densitySupport p) μ := by
    refine Integrable.mono'
      (integrable_const (ζ_high * Real.log (ζ_high / ζ_low) ^ 2)) ?_ ?_
    · exact (hp.measurable.mul ((Real.measurable_log.comp
        (hp.measurable.div hq.measurable)).pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hmeas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.nonneg x) (sq_nonneg _))]
      have hlog := abs_log_div_le_log_ratio hζ (hp_bdd x hx).1 (hp_bdd x hx).2
        (hq_bdd x hx).1 (hq_bdd x hx).2
      have hsq : Real.log (p x / q x) ^ 2 ≤ Real.log (ζ_high / ζ_low) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlog 2
      exact mul_le_mul (hp_bdd x hx).2 hsq (sq_nonneg _) hζ_high_nn
  have hise_on : IntegrableOn (fun x ↦ (q x - p x) ^ 2) (densitySupport p) μ := by
    refine Integrable.mono' (integrable_const (ζ_high ^ 2)) ?_ ?_
    · exact ((hq.measurable.sub hp.measurable).pow_const 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hmeas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |q x - p x| ≤ ζ_high := by
        rw [abs_le]
        constructor <;>
          linarith [(hp_bdd x hx).1, (hp_bdd x hx).2, (hq_bdd x hx).1, (hq_bdd x hx).2]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hise_full : Integrable (fun x ↦ (q x - p x) ^ 2) μ := by
    rw [← integrableOn_univ, ← Set.union_compl_self (densitySupport p)]
    refine hise_on.union ?_
    have hzero : ∀ᵐ x ∂(μ.restrict (densitySupport p)ᶜ), (q x - p x) ^ 2 = 0 := by
      filter_upwards [ae_eq_zero_outside_densitySupport hp hq hq_supp,
        ae_restrict_mem hmeas.compl] with x hqx hpx
      rw [Set.mem_compl_iff, mem_densitySupport_iff] at hpx
      have hp0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp.nonneg x)
      simp [hqx, hp0]
    exact (integrable_zero _ _ _).congr (hzero.mono fun _ h ↦ h.symm)
  have hrestrict :
      ∫ x, p x * Real.log (p x / q x) ^ 2 ∂μ =
        ∫ x in densitySupport p, p x * Real.log (p x / q x) ^ 2 ∂μ := by
    rw [← integral_indicator hmeas]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ densitySupport p
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      rw [mem_densitySupport_iff] at hx
      have hx0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.nonneg x)
      dsimp only
      rw [hx0, zero_mul]
  rw [hrestrict]
  have hle :
      ∫ x in densitySupport p, p x * Real.log (p x / q x) ^ 2 ∂μ ≤
        ∫ x in densitySupport p, (ζ_high / ζ_low ^ 2) * (q x - p x) ^ 2 ∂μ := by
    refine integral_mono_ae hsq_on (hise_on.const_mul _) ?_
    filter_upwards [ae_restrict_mem hmeas] with x hx
    exact mul_sq_log_div_le_mul_sq_sub hζ (hp_bdd x hx).1 (hp_bdd x hx).2 (hq_bdd x hx).1
  rw [integral_const_mul] at hle
  have hset_le : ∫ x in densitySupport p, (q x - p x) ^ 2 ∂μ ≤ integratedSqError μ p q := by
    rw [integratedSqError_def]
    exact setIntegral_le_integral hise_full (ae_of_all _ fun x ↦ sq_nonneg _)
  exact hle.trans (mul_le_mul_of_nonneg_left hset_le (div_nonneg hζ_high_nn (sq_nonneg _)))

end PointwiseBounds

/-! ### Lemma II.1: KL-Loss and Total-Variance Bounds from MISE -/

section LemmaDest

variable {Ω α : Type*}

private lemma nonneg_zeta_high_of_bdd [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    {pHat : Ω → α → ℝ} {ζ_low ζ_high : ℝ}
    (hbdd : SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high) :
    0 ≤ ζ_high := by
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ, hp, _, _, hp_bdd, _⟩
  rcases hp.densitySupport_nonempty with ⟨x₀, hx₀⟩
  linarith [(hp_bdd x₀ hx₀).1, (hp_bdd x₀ hx₀).2]

variable [MeasurableSpace Ω] [MeasurableSpace α]

private lemma integrable_densityKL_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {p : α → ℝ} {pHat : Ω → α → ℝ} {ζ_low ζ_high : ℝ}
    (hbdd : SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high)
    (hpHat_meas : Measurable (Function.uncurry pHat)) :
    Integrable (fun ω ↦ densityKL μ p (pHat ω)) P := by
  have hζ_high_nn : 0 ≤ ζ_high := nonneg_zeta_high_of_bdd hbdd
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ, hp, _, _, hp_bdd, hpHat_bdd⟩
  have hmeas : MeasurableSet (densitySupport p) := measurableSet_densitySupport hp.measurable
  have _ : IsFiniteMeasure (μ.restrict (densitySupport p)) :=
    isFiniteMeasure_restrict_densitySupport hζ hp fun x hx ↦ (hp_bdd x hx).1
  have hjoint : StronglyMeasurable fun z : Ω × α ↦ p z.2 * Real.log (p z.2 / pHat z.1 z.2) :=
    ((hp.measurable.comp measurable_snd).mul
      (Real.measurable_log.comp
        ((hp.measurable.comp measurable_snd).div hpHat_meas))).stronglyMeasurable
  have hsm : AEStronglyMeasurable (fun ω ↦ densityKL μ p (pHat ω)) P := by
    have h1 := (hjoint.aestronglyMeasurable
      (μ := P.prod (μ.restrict (densitySupport p)))).integral_prod_right'
    refine h1.congr (ae_of_all _ fun ω ↦ ?_)
    exact (densityKL_eq_setIntegral_densitySupport μ hp.measurable hp.nonneg (pHat ω)).symm
  refine Integrable.mono'
    (integrable_const
      (ζ_high * Real.log (ζ_high / ζ_low) * (μ.restrict (densitySupport p)).real univ))
    hsm (ae_of_all _ fun ω ↦ ?_)
  rw [densityKL_eq_setIntegral_densitySupport μ hp.measurable hp.nonneg (pHat ω)]
  have hpt : ∀ᵐ x ∂(μ.restrict (densitySupport p)),
      ‖p x * Real.log (p x / pHat ω x)‖ ≤ ζ_high * Real.log (ζ_high / ζ_low) := by
    filter_upwards [ae_restrict_mem hmeas] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg x)]
    exact mul_le_mul (hp_bdd x hx).2
      (abs_log_div_le_log_ratio hζ (hp_bdd x hx).1 (hp_bdd x hx).2
        (hpHat_bdd ω x hx).1 (hpHat_bdd ω x hx).2) (abs_nonneg _) hζ_high_nn
  have hnorm_int :
      IntegrableOn (fun x ↦ ‖p x * Real.log (p x / pHat ω x)‖) (densitySupport p) μ := by
    refine Integrable.mono' (integrable_const (ζ_high * Real.log (ζ_high / ζ_low))) ?_ ?_
    · exact ((hp.measurable.mul (Real.measurable_log.comp
        (hp.measurable.div
          (hpHat_meas.comp (measurable_const.prodMk measurable_id))))).norm).aestronglyMeasurable
    · filter_upwards [hpt] with x hx
      simpa only [norm_norm] using hx
  calc ‖∫ x in densitySupport p, p x * Real.log (p x / pHat ω x) ∂μ‖
      ≤ ∫ x in densitySupport p, ‖p x * Real.log (p x / pHat ω x)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ in densitySupport p, (ζ_high * Real.log (ζ_high / ζ_low)) ∂μ :=
        integral_mono_ae hnorm_int (integrable_const _) hpt
    _ = ζ_high * Real.log (ζ_high / ζ_low) * (μ.restrict (densitySupport p)).real univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

private lemma integrable_integratedSqError_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {p : α → ℝ} {pHat : Ω → α → ℝ} {ζ_low ζ_high : ℝ}
    (hbdd : SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high)
    (hpHat_meas : Measurable (Function.uncurry pHat)) :
    Integrable (fun ω ↦ integratedSqError μ p (pHat ω)) P := by
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ, hp, hpHat, hpHat_supp, hp_bdd, hpHat_bdd⟩
  have hmeas : MeasurableSet (densitySupport p) := measurableSet_densitySupport hp.measurable
  have _ : IsFiniteMeasure (μ.restrict (densitySupport p)) :=
    isFiniteMeasure_restrict_densitySupport hζ hp fun x hx ↦ (hp_bdd x hx).1
  have hise_on (ω : Ω) : IntegrableOn (fun x ↦ (pHat ω x - p x) ^ 2) (densitySupport p) μ := by
    refine Integrable.mono' (integrable_const (ζ_high ^ 2)) ?_ ?_
    · exact (((hpHat ω).measurable.sub hp.measurable).pow_const 2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hmeas] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |pHat ω x - p x| ≤ ζ_high := by
        rw [abs_le]
        constructor <;> linarith [(hp_bdd x hx).1, (hp_bdd x hx).2,
          (hpHat_bdd ω x hx).1, (hpHat_bdd ω x hx).2]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hise_eq (ω : Ω) :
      integratedSqError μ p (pHat ω) = ∫ x in densitySupport p, (pHat ω x - p x) ^ 2 ∂μ := by
    rw [integratedSqError_def]
    have hzero : ∀ᵐ x ∂(μ.restrict (densitySupport p)ᶜ), (pHat ω x - p x) ^ 2 = 0 := by
      filter_upwards [ae_eq_zero_outside_densitySupport hp (hpHat ω) (hpHat_supp ω),
        ae_restrict_mem hmeas.compl] with x hqx hpx
      rw [Set.mem_compl_iff, mem_densitySupport_iff] at hpx
      have hp0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp.nonneg x)
      simp [hqx, hp0]
    have hise_full : Integrable (fun x ↦ (pHat ω x - p x) ^ 2) μ := by
      rw [← integrableOn_univ, ← Set.union_compl_self (densitySupport p)]
      exact (hise_on ω).union ((integrable_zero _ _ _).congr (hzero.mono fun _ h ↦ h.symm))
    have hadd := integral_add_compl hmeas hise_full
    have hc : ∫ x in (densitySupport p)ᶜ, (pHat ω x - p x) ^ 2 ∂μ = 0 :=
      integral_eq_zero_of_ae hzero
    linarith
  have hjoint : StronglyMeasurable fun z : Ω × α ↦ (pHat z.1 z.2 - p z.2) ^ 2 :=
    ((hpHat_meas.sub (hp.measurable.comp measurable_snd)).pow_const 2).stronglyMeasurable
  have hsm : AEStronglyMeasurable (fun ω ↦ integratedSqError μ p (pHat ω)) P := by
    have h1 := (hjoint.aestronglyMeasurable
      (μ := P.prod (μ.restrict (densitySupport p)))).integral_prod_right'
    exact h1.congr (ae_of_all _ fun ω ↦ (hise_eq ω).symm)
  refine Integrable.mono'
    (integrable_const (ζ_high ^ 2 * (μ.restrict (densitySupport p)).real univ))
    hsm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integratedSqError_nonneg μ p (pHat ω)), hise_eq ω]
  calc ∫ x in densitySupport p, (pHat ω x - p x) ^ 2 ∂μ
      ≤ ∫ _ in densitySupport p, ζ_high ^ 2 ∂μ := by
        refine integral_mono_ae (hise_on ω) (integrable_const _) ?_
        filter_upwards [ae_restrict_mem hmeas] with x hx
        have h1 : |pHat ω x - p x| ≤ ζ_high := by
          rw [abs_le]
          constructor <;> linarith [(hp_bdd x hx).1, (hp_bdd x hx).2,
            (hpHat_bdd ω x hx).1, (hpHat_bdd ω x hx).2]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = ζ_high ^ 2 * (μ.restrict (densitySupport p)).real univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

private lemma integrable_sq_log_outer_of_bdd {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {p : α → ℝ} {pHat : Ω → α → ℝ} {ζ_low ζ_high : ℝ}
    (hbdd : SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high)
    (hpHat_meas : Measurable (Function.uncurry pHat)) :
    Integrable (fun ω ↦ ∫ x, p x * Real.log (p x / pHat ω x) ^ 2 ∂μ) P := by
  have hζ_high_nn : 0 ≤ ζ_high := nonneg_zeta_high_of_bdd hbdd
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ, hp, _, _, hp_bdd, hpHat_bdd⟩
  have hmeas : MeasurableSet (densitySupport p) := measurableSet_densitySupport hp.measurable
  have _ : IsFiniteMeasure (μ.restrict (densitySupport p)) :=
    isFiniteMeasure_restrict_densitySupport hζ hp fun x hx ↦ (hp_bdd x hx).1
  have hrest (ω : Ω) :
      ∫ x, p x * Real.log (p x / pHat ω x) ^ 2 ∂μ =
        ∫ x in densitySupport p, p x * Real.log (p x / pHat ω x) ^ 2 ∂μ := by
    rw [← integral_indicator hmeas]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ densitySupport p
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      rw [mem_densitySupport_iff] at hx
      have hx0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.nonneg x)
      dsimp only
      rw [hx0, zero_mul]
  have hjoint :
      StronglyMeasurable fun z : Ω × α ↦ p z.2 * Real.log (p z.2 / pHat z.1 z.2) ^ 2 :=
    ((hp.measurable.comp measurable_snd).mul
      ((Real.measurable_log.comp
        ((hp.measurable.comp measurable_snd).div hpHat_meas)).pow_const 2)).stronglyMeasurable
  have hsm :
      AEStronglyMeasurable (fun ω ↦ ∫ x, p x * Real.log (p x / pHat ω x) ^ 2 ∂μ) P := by
    have h1 := (hjoint.aestronglyMeasurable
      (μ := P.prod (μ.restrict (densitySupport p)))).integral_prod_right'
    exact h1.congr (ae_of_all _ fun ω ↦ (hrest ω).symm)
  refine Integrable.mono'
    (integrable_const
      (ζ_high * Real.log (ζ_high / ζ_low) ^ 2 * (μ.restrict (densitySupport p)).real univ))
    hsm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _)), hrest ω]
  have hpt : ∀ᵐ x ∂(μ.restrict (densitySupport p)),
      p x * Real.log (p x / pHat ω x) ^ 2 ≤ ζ_high * Real.log (ζ_high / ζ_low) ^ 2 := by
    filter_upwards [ae_restrict_mem hmeas] with x hx
    have hlog := abs_log_div_le_log_ratio hζ (hp_bdd x hx).1 (hp_bdd x hx).2
      (hpHat_bdd ω x hx).1 (hpHat_bdd ω x hx).2
    have hsq : Real.log (p x / pHat ω x) ^ 2 ≤ Real.log (ζ_high / ζ_low) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlog 2
    exact mul_le_mul (hp_bdd x hx).2 hsq (sq_nonneg _) hζ_high_nn
  have hsq_on :
      IntegrableOn (fun x ↦ p x * Real.log (p x / pHat ω x) ^ 2) (densitySupport p) μ := by
    refine Integrable.mono' (integrable_const (ζ_high * Real.log (ζ_high / ζ_low) ^ 2)) ?_ ?_
    · exact (hp.measurable.mul ((Real.measurable_log.comp
        (hp.measurable.div (hpHat_meas.comp
          (measurable_const.prodMk measurable_id)))).pow_const 2)).aestronglyMeasurable
    · filter_upwards [hpt] with x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.nonneg x) (sq_nonneg _))]
  calc ∫ x in densitySupport p, p x * Real.log (p x / pHat ω x) ^ 2 ∂μ
      ≤ ∫ _ in densitySupport p, (ζ_high * Real.log (ζ_high / ζ_low) ^ 2) ∂μ :=
        integral_mono_ae hsq_on (integrable_const _) hpt
    _ = ζ_high * Real.log (ζ_high / ζ_low) ^ 2 * (μ.restrict (densitySupport p)).real univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

private lemma memLp_log_ratio_of_bdd {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {Y : Ω → Γ} {X : Ω → α}
    (hY : Measurable Y) (hX : Measurable X) {p : α → ℝ}
    (hX_law : P.map X = μ.withDensity fun x ↦ ENNReal.ofReal (p x)) {Φ : Γ → α → ℝ}
    (hΦ_meas : Measurable (Function.uncurry Φ)) {ζ_low ζ_high : ℝ}
    (hbdd : SatisfiesBoundedSupportDensity μ p (fun ω x ↦ Φ (Y ω) x) ζ_low ζ_high) :
    MemLp (fun ω ↦ Real.log (p (X ω) / Φ (Y ω) (X ω))) 2 P := by
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ, hp, _, _, hp_bdd, hpHat_bdd⟩
  have hZ_meas : Measurable fun ω ↦ Real.log (p (X ω) / Φ (Y ω) (X ω)) :=
    Real.measurable_log.comp ((hp.measurable.comp hX).div (hΦ_meas.comp (hY.prodMk hX)))
  have hae_supp : ∀ᵐ ω ∂P, X ω ∈ densitySupport p := by
    have h1 := hp.ae_mem_densitySupport
    rw [← hX_law] at h1
    exact ae_of_ae_map hX.aemeasurable h1
  refine MemLp.of_bound hZ_meas.aestronglyMeasurable (Real.log (ζ_high / ζ_low)) ?_
  filter_upwards [hae_supp] with ω hω
  rw [Real.norm_eq_abs]
  exact abs_log_div_le_log_ratio hζ (hp_bdd (X ω) hω).1 (hp_bdd (X ω) hω).2
    (hpHat_bdd ω (X ω) hω).1 (hpHat_bdd ω (X ω) hω).2

/-- **Single-sample log-ratio variance bound from the proof of Lemma II.1**
(`main.tex:195–200` of `arXiv:2211.00223v2`): if `p̂(ω, x) = Φ(Y(ω), x)` where `Y`
is independent of `X` under `P`, `X` has density `p` with respect to `μ`, and `p, p̂` satisfy
`SatisfiesBoundedSupportDensity μ p p̂ ζ_low ζ_high`, then
`Var_p(log(p(X) / p̂(X))) ≤ (ζ_high / ζ_low^2) * MISE(p, p̂)`. -/
theorem variance_log_ratio_le_mul_mise {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {Y : Ω → Γ} {X : Ω → α}
    (hY : Measurable Y) (hX : Measurable X) (hindep : IndepFun Y X P) {p : α → ℝ}
    (hX_law : P.map X = μ.withDensity fun x ↦ ENNReal.ofReal (p x)) {Φ : Γ → α → ℝ}
    (hΦ_meas : Measurable (Function.uncurry Φ)) {ζ_low ζ_high : ℝ}
    (hbdd : SatisfiesBoundedSupportDensity μ p (fun ω x ↦ Φ (Y ω) x) ζ_low ζ_high) :
    Var[fun ω ↦ Real.log (p (X ω) / Φ (Y ω) (X ω)); P] ≤
      (ζ_high / ζ_low ^ 2) * mise P μ p (fun ω x ↦ Φ (Y ω) x) := by
  have hpHat_meas : Measurable (Function.uncurry fun ω x ↦ Φ (Y ω) x) :=
    hΦ_meas.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  have hmem := memLp_log_ratio_of_bdd hY hX hX_law hΦ_meas hbdd
  have hsq_outer := integrable_sq_log_outer_of_bdd (P := P) hbdd hpHat_meas
  have hmise_outer := integrable_integratedSqError_of_bdd (P := P) hbdd hpHat_meas
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ, hp, hpHat, hpHat_supp, hp_bdd, hpHat_bdd⟩
  let Z : Ω → ℝ := fun ω ↦ Real.log (p (X ω) / Φ (Y ω) (X ω))
  have hZ_meas : Measurable Z :=
    Real.measurable_log.comp ((hp.measurable.comp hX).div (hΦ_meas.comp (hY.prodMk hX)))
  let g : Γ × α → ℝ := fun z ↦ Real.log (p z.2 / Φ z.1 z.2) ^ 2
  have hg_meas : StronglyMeasurable g :=
    ((Real.measurable_log.comp
      ((hp.measurable.comp measurable_snd).div hΦ_meas)).pow_const 2).stronglyMeasurable
  have hfub :
      ∫ ω, Z ω ^ 2 ∂P = ∫ ω, (∫ x, p x * Real.log (p x / Φ (Y ω) x) ^ 2 ∂μ) ∂P :=
    integral_comp_indepFun_withDensity hY hX hindep hp.measurable hp.nonneg hX_law hg_meas
      hmem.integrable_sq
  have hvar_le : Var[Z; P] ≤ ∫ ω, Z ω ^ 2 ∂P :=
    variance_le_expectation_sq hZ_meas.aestronglyMeasurable
  have houter_le :
      ∫ ω, (∫ x, p x * Real.log (p x / Φ (Y ω) x) ^ 2 ∂μ) ∂P ≤
        ∫ ω, (ζ_high / ζ_low ^ 2) * integratedSqError μ p (fun x ↦ Φ (Y ω) x) ∂P :=
    integral_mono hsq_outer (hmise_outer.const_mul (ζ_high / ζ_low ^ 2)) fun ω ↦
      integral_mul_sq_log_div_le_mul_integratedSqError hζ hp (hpHat ω) (hpHat_supp ω)
        hp_bdd (hpHat_bdd ω)
  calc Var[Z; P]
      ≤ ∫ ω, Z ω ^ 2 ∂P := hvar_le
    _ = ∫ ω, (∫ x, p x * Real.log (p x / Φ (Y ω) x) ^ 2 ∂μ) ∂P := hfub
    _ ≤ ∫ ω, (ζ_high / ζ_low ^ 2) * integratedSqError μ p (fun x ↦ Φ (Y ω) x) ∂P := houter_le
    _ = (ζ_high / ζ_low ^ 2) * mise P μ p (fun ω x ↦ Φ (Y ω) x) := by
        rw [integral_const_mul, ← mise_def]

/-- **Cauchy–Schwarz variance inequality for finite sums**: for any finite index set
`s : Finset ι` and square-integrable random variables `f : ι → Ω → ℝ`,
`Var[∑ i ∈ s, f i; P] ≤ s.card * ∑ i ∈ s, Var[f i; P]`. -/
theorem variance_finset_sum_le_card_mul_sum {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    Var[fun ω ↦ ∑ i ∈ s, f i ω; P] ≤ (s.card : ℝ) * ∑ i ∈ s, Var[f i; P] := by
  have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := memLp_finsetSum s hf
  rw [variance_eq_integral hsum_mem.aemeasurable]
  let c : ι → Ω → ℝ := fun i ω ↦ f i ω - ∫ ω', f i ω' ∂P
  have hc_mem (i : ι) (hi : i ∈ s) : MemLp (c i) 2 P := (hf i hi).sub (memLp_const _)
  have hc_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ c i ω ^ 2) P := (hc_mem i hi).integrable_sq
  have hsum_eq (ω : Ω) :
      (∑ i ∈ s, f i ω) - (∫ ω', (∑ i ∈ s, f i ω') ∂P) = ∑ i ∈ s, c i ω := by
    rw [integral_finsetSum s fun i hi ↦ (hf i hi).integrable one_le_two, ← Finset.sum_sub_distrib]
  have hpt (ω : Ω) : (∑ i ∈ s, c i ω) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, c i ω ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ c i ω)
  have hlhs_int : Integrable (fun ω ↦ ((∑ i ∈ s, f i ω) - ∫ ω', (∑ i ∈ s, f i ω') ∂P) ^ 2) P :=
    (hsum_mem.sub (memLp_const _)).integrable_sq
  have hrhs_int : Integrable (fun ω ↦ (s.card : ℝ) * ∑ i ∈ s, c i ω ^ 2) P :=
    (integrable_finsetSum s hc_int).const_mul (s.card : ℝ)
  calc ∫ ω, ((∑ i ∈ s, f i ω) - ∫ ω', (∑ i ∈ s, f i ω') ∂P) ^ 2 ∂P
      ≤ ∫ ω, ((s.card : ℝ) * ∑ i ∈ s, c i ω ^ 2) ∂P :=
        integral_mono hlhs_int hrhs_int fun ω ↦ by rw [hsum_eq ω]; exact hpt ω
    _ = (s.card : ℝ) * ∑ i ∈ s, ∫ ω, c i ω ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum s hc_int]
    _ = (s.card : ℝ) * ∑ i ∈ s, Var[f i; P] := by
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact (variance_eq_integral (hf i hi).aemeasurable).symm

/-- **Lemma II.1, Part 1 (KL-loss bound)**: under the bounded-density
hypothesis Eq. (4) (`main.tex:168–170`) and joint measurability of `pHat`,
`klLoss P μ p pHat ≤ ζ_low⁻¹ * mise P μ p pHat`. -/
theorem lemma_Dest_klLoss {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {p : α → ℝ} {pHat : Ω → α → ℝ} {ζ_low ζ_high : ℝ}
    (hpHat_meas : Measurable (Function.uncurry pHat))
    (hbdd : SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high) :
    klLoss P μ p pHat ≤ ζ_low⁻¹ * mise P μ p pHat := by
  have hkl_outer := integrable_densityKL_of_bdd (P := P) hbdd hpHat_meas
  have hmise_outer := integrable_integratedSqError_of_bdd (P := P) hbdd hpHat_meas
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ, hp, hpHat, hpHat_supp, hp_bdd, hpHat_bdd⟩
  have hle : ∫ ω, densityKL μ p (pHat ω) ∂P ≤
      ∫ ω, ζ_low⁻¹ * integratedSqError μ p (pHat ω) ∂P :=
    integral_mono hkl_outer (hmise_outer.const_mul ζ_low⁻¹) fun ω ↦
      densityKL_le_inv_mul_integratedSqError hζ hp (hpHat ω) (hpHat_supp ω) hp_bdd (hpHat_bdd ω)
  rwa [integral_const_mul, ← klLoss_def, ← mise_def] at hle

/-- Rate specialization of `lemma_Dest_klLoss`: under the bounded-density
hypothesis Eq. (4) (`main.tex:168–170`) and `mise P μ p (pHat n k i) ≤ C₃ / (n - k)^β₁` for each
`i ∈ [k, n]`, `SatisfiesKLLossRate P μ p pHat (C₃ / ζ_low) β₁ n k` holds with `C₁ = C₃ / ζ_low`. -/
theorem lemma_Dest_klLoss_rate {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure α}
    {p : α → ℝ} {pHat : ℕ → ℕ → ℕ → Ω → α → ℝ} {ζ_low ζ_high C₃ β₁ : ℝ} {n k : ℕ}
    (hpHat_meas : ∀ i ∈ Finset.Icc k n, Measurable (Function.uncurry (pHat n k i)))
    (hbdd : ∀ i ∈ Finset.Icc k n,
      SatisfiesBoundedSupportDensity μ p (pHat n k i) ζ_low ζ_high)
    (hmise_le : ∀ i ∈ Finset.Icc k n,
      mise P μ p (pHat n k i) ≤ C₃ / ((n - k : ℕ) : ℝ) ^ β₁) :
    SatisfiesKLLossRate P μ p pHat (C₃ / ζ_low) β₁ n k := by
  rw [satisfiesKLLossRate_def]
  intro i hi
  have hζ : 0 < ζ_low := by
    have hb := hbdd i hi
    rw [satisfiesBoundedSupportDensity_def] at hb
    exact hb.1
  calc klLoss P μ p (pHat n k i)
      ≤ ζ_low⁻¹ * mise P μ p (pHat n k i) :=
        lemma_Dest_klLoss (hpHat_meas i hi) (hbdd i hi)
    _ ≤ ζ_low⁻¹ * (C₃ / ((n - k : ℕ) : ℝ) ^ β₁) :=
        mul_le_mul_of_nonneg_left (hmise_le i hi) (inv_nonneg.mpr hζ.le)
    _ = (C₃ / ζ_low) / ((n - k : ℕ) : ℝ) ^ β₁ := by ring

/-- Total log-ratio variance bound from the proof of Lemma II.1 (`main.tex:197–204`
of `arXiv:2211.00223v2`). -/
theorem totalLogRatioVariance_le_mul_sum_mise {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {X : ℕ → Ω → α} {Y : ℕ → Ω → Γ}
    {p : α → ℝ} {Φ : ℕ → Γ → α → ℝ} {ζ_low ζ_high : ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hY : ∀ i ∈ Finset.Icc k n, Measurable (Y i))
    (hX : ∀ i ∈ Finset.Icc k n, Measurable (X i))
    (hindep : ∀ i ∈ Finset.Icc k n, IndepFun (Y i) (X i) P)
    (hX_law : ∀ i ∈ Finset.Icc k n, P.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hΦ_meas : ∀ i ∈ Finset.Icc k n, Measurable (Function.uncurry (Φ i)))
    (hbdd : ∀ i ∈ Finset.Icc k n,
      SatisfiesBoundedSupportDensity μ p (fun ω x ↦ Φ i (Y i ω) x) ζ_low ζ_high) :
    totalLogRatioVariance P X p (fun i ω x ↦ Φ i (Y i ω) x) n k ≤
      ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) *
        ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ i (Y i ω) x) := by
  rw [totalLogRatioVariance_def]
  have hcard : (Finset.Icc k n).card = n - k + 1 := by rw [Nat.card_Icc]; omega
  have hmem : ∀ i ∈ Finset.Icc k n,
      MemLp (fun ω ↦ Real.log (p (X i ω) / Φ i (Y i ω) (X i ω))) 2 P := fun i hi ↦
    memLp_log_ratio_of_bdd (hY i hi) (hX i hi) (hX_law i hi) (hΦ_meas i hi) (hbdd i hi)
  have hvar_le : ∀ i ∈ Finset.Icc k n,
      Var[fun ω ↦ Real.log (p (X i ω) / Φ i (Y i ω) (X i ω)); P] ≤
        (ζ_high / ζ_low ^ 2) * mise P μ p (fun ω x ↦ Φ i (Y i ω) x) := fun i hi ↦
    variance_log_ratio_le_mul_mise (hY i hi) (hX i hi) (hindep i hi) (hX_law i hi)
      (hΦ_meas i hi) (hbdd i hi)
  calc Var[fun ω ↦ ∑ i ∈ Finset.Icc k n, Real.log (p (X i ω) / Φ i (Y i ω) (X i ω)); P]
      ≤ ((Finset.Icc k n).card : ℝ) *
          ∑ i ∈ Finset.Icc k n,
            Var[fun ω ↦ Real.log (p (X i ω) / Φ i (Y i ω) (X i ω)); P] :=
        variance_finset_sum_le_card_mul_sum (Finset.Icc k n) hmem
    _ ≤ ((n - k + 1 : ℕ) : ℝ) *
          ∑ i ∈ Finset.Icc k n, ((ζ_high / ζ_low ^ 2) * mise P μ p (fun ω x ↦ Φ i (Y i ω) x)) := by
        rw [hcard]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hvar_le) (Nat.cast_nonneg _)
    _ = ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) *
          ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ i (Y i ω) x) := by
        rw [← Finset.mul_sum]; ring

/-- **Lemma II.1, Part 2 (exact proof-term form, `main.tex:202–205`)**: under bounded support
Eq. (4) (`main.tex:168–170`), leave-one-out independence `IndepFun (Y i) (X i) P`, and
`mise P μ p (pHat i) ≤ C₃ / (n - k)^β₁` for all `i ∈ [k, n]`,
`totalLogRatioVariance P X p pHat n k ≤
  (ζ_high * C₃ / ζ_low^2) * (n - k + 1)^2 / (n - k)^β₁`. -/
theorem lemma_Dest_totalVariance {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {X : ℕ → Ω → α} {Y : ℕ → Ω → Γ}
    {p : α → ℝ} {Φ : ℕ → Γ → α → ℝ} {ζ_low ζ_high C₃ β₁ : ℝ} {n k : ℕ}
    (hkn : k ≤ n)
    (hY : ∀ i ∈ Finset.Icc k n, Measurable (Y i))
    (hX : ∀ i ∈ Finset.Icc k n, Measurable (X i))
    (hindep : ∀ i ∈ Finset.Icc k n, IndepFun (Y i) (X i) P)
    (hX_law : ∀ i ∈ Finset.Icc k n, P.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hΦ_meas : ∀ i ∈ Finset.Icc k n, Measurable (Function.uncurry (Φ i)))
    (hbdd : ∀ i ∈ Finset.Icc k n,
      SatisfiesBoundedSupportDensity μ p (fun ω x ↦ Φ i (Y i ω) x) ζ_low ζ_high)
    (hmise_le : ∀ i ∈ Finset.Icc k n,
      mise P μ p (fun ω x ↦ Φ i (Y i ω) x) ≤ C₃ / ((n - k : ℕ) : ℝ) ^ β₁) :
    totalLogRatioVariance P X p (fun i ω x ↦ Φ i (Y i ω) x) n k ≤
      (ζ_high * C₃ / ζ_low ^ 2) * ((n - k + 1 : ℕ) : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ β₁ := by
  have hk_mem : k ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩
  have hζ_high : 0 ≤ ζ_high := nonneg_zeta_high_of_bdd (hbdd k hk_mem)
  have hcard : (Finset.Icc k n).card = n - k + 1 := by rw [Nat.card_Icc]; omega
  have hsum : ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ i (Y i ω) x) ≤
      ((n - k + 1 : ℕ) : ℝ) * (C₃ / ((n - k : ℕ) : ℝ) ^ β₁) := by
    calc ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ i (Y i ω) x)
        ≤ ∑ _ ∈ Finset.Icc k n, (C₃ / ((n - k : ℕ) : ℝ) ^ β₁) := Finset.sum_le_sum hmise_le
      _ = ((n - k + 1 : ℕ) : ℝ) * (C₃ / ((n - k : ℕ) : ℝ) ^ β₁) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hcoeff : 0 ≤ ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hζ_high (sq_nonneg _))
  calc totalLogRatioVariance P X p (fun i ω x ↦ Φ i (Y i ω) x) n k
      ≤ ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) *
          ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ i (Y i ω) x) :=
        totalLogRatioVariance_le_mul_sum_mise hkn hY hX hindep hX_law hΦ_meas hbdd
    _ ≤ ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) *
          (((n - k + 1 : ℕ) : ℝ) * (C₃ / ((n - k : ℕ) : ℝ) ^ β₁)) :=
        mul_le_mul_of_nonneg_left hsum hcoeff
    _ = (ζ_high * C₃ / ζ_low ^ 2) * ((n - k + 1 : ℕ) : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ β₁ := by
        ring

/-- **Lemma II.1, Part 2 (repaired power form with `β₂ = 2 - β₁`, Eq. (2))**: for
`k < n` and `0 ≤ β₁`, since `n - k + 1 ≤ 2 * (n - k)`, we have
`SatisfiesTotalVarianceRate P X p pHat (2^β₁ * ζ_high * C₃ / ζ_low^2) (2 - β₁) n k`. -/
theorem lemma_Dest_totalVariance_rpow {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {X : ℕ → Ω → α}
    {Y : ℕ → ℕ → ℕ → Ω → Γ} {p : α → ℝ} {Φ : ℕ → ℕ → ℕ → Γ → α → ℝ}
    {ζ_low ζ_high C₃ β₁ : ℝ} {n k : ℕ}
    (hkn : k < n) (hC₃ : 0 ≤ C₃) (hβ₁ : 0 ≤ β₁)
    (hY : ∀ i ∈ Finset.Icc k n, Measurable (Y n k i))
    (hX : ∀ i ∈ Finset.Icc k n, Measurable (X i))
    (hindep : ∀ i ∈ Finset.Icc k n, IndepFun (Y n k i) (X i) P)
    (hX_law : ∀ i ∈ Finset.Icc k n, P.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hΦ_meas : ∀ i ∈ Finset.Icc k n, Measurable (Function.uncurry (Φ n k i)))
    (hbdd : ∀ i ∈ Finset.Icc k n,
      SatisfiesBoundedSupportDensity μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) ζ_low ζ_high)
    (hmise_le : ∀ i ∈ Finset.Icc k n,
      mise P μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) ≤ C₃ / ((n - k : ℕ) : ℝ) ^ β₁) :
    SatisfiesTotalVarianceRate P X p (fun n' k' i ω x ↦ Φ n' k' i (Y n' k' i ω) x)
      (2 ^ β₁ * ζ_high * C₃ / ζ_low ^ 2) (2 - β₁) n k := by
  rw [satisfiesTotalVarianceRate_def]
  have hk_mem : k ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨le_rfl, hkn.le⟩
  have hζ_high : 0 ≤ ζ_high := nonneg_zeta_high_of_bdd (hbdd k hk_mem)
  have h1 := lemma_Dest_totalVariance hkn.le hY hX hindep hX_law hΦ_meas hbdd hmise_le
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  have hnk1_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hle_two : ((n - k + 1 : ℕ) : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - k + 1 ≤ 2 * (n - k))
  have hrpow_le : ((n - k + 1 : ℕ) : ℝ) ^ β₁ ≤ 2 ^ β₁ * ((n - k : ℕ) : ℝ) ^ β₁ := by
    calc ((n - k + 1 : ℕ) : ℝ) ^ β₁
        ≤ (2 * ((n - k : ℕ) : ℝ)) ^ β₁ := Real.rpow_le_rpow hnk1_pos.le hle_two hβ₁
      _ = 2 ^ β₁ * ((n - k : ℕ) : ℝ) ^ β₁ := Real.mul_rpow zero_le_two hnk_pos.le
  have hdiv_le : ((n - k + 1 : ℕ) : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ β₁ ≤
      2 ^ β₁ * ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) := by
    have hpow_nk : 0 < ((n - k : ℕ) : ℝ) ^ β₁ := Real.rpow_pos_of_pos hnk_pos β₁
    have hsplit : ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) * ((n - k + 1 : ℕ) : ℝ) ^ β₁ =
        ((n - k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Real.rpow_add hnk1_pos, sub_add_cancel, Real.rpow_two]
    rw [div_le_iff₀ hpow_nk]
    calc ((n - k + 1 : ℕ) : ℝ) ^ 2
        = ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) * ((n - k + 1 : ℕ) : ℝ) ^ β₁ := hsplit.symm
      _ ≤ ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) * (2 ^ β₁ * ((n - k : ℕ) : ℝ) ^ β₁) :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_pos_of_pos hnk1_pos _).le
      _ = 2 ^ β₁ * ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) * ((n - k : ℕ) : ℝ) ^ β₁ := by ring
  have hcoeff_nn : 0 ≤ ζ_high * C₃ / ζ_low ^ 2 :=
    div_nonneg (mul_nonneg hζ_high hC₃) (sq_nonneg _)
  calc totalLogRatioVariance P X p (fun i ω x ↦ Φ n k i (Y n k i ω) x) n k
      ≤ (ζ_high * C₃ / ζ_low ^ 2) * ((n - k + 1 : ℕ) : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ β₁ := h1
    _ = (ζ_high * C₃ / ζ_low ^ 2) * (((n - k + 1 : ℕ) : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ β₁) := by
        ring
    _ ≤ (ζ_high * C₃ / ζ_low ^ 2) * (2 ^ β₁ * ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁)) :=
        mul_le_mul_of_nonneg_left hdiv_le hcoeff_nn
    _ = (2 ^ β₁ * ζ_high * C₃ / ζ_low ^ 2) * ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) := by ring

/-- **Lemma II.1, Part 2 (literal constant `C₂ = ζ_high * C₃ / ζ_low^2` under `(n - k + 1)`
MISE indexing)**: if `MISE(p, p̂^{n,k}_{-i}) ≤ C₃ / (n - k + 1)^β₁`, then
`SatisfiesTotalVarianceRate P X p pHat (ζ_high * C₃ / ζ_low^2) (2 - β₁) n k`. -/
theorem lemma_Dest_totalVariance_of_succ_mise {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure α} {X : ℕ → Ω → α}
    {Y : ℕ → ℕ → ℕ → Ω → Γ} {p : α → ℝ} {Φ : ℕ → ℕ → ℕ → Γ → α → ℝ}
    {ζ_low ζ_high C₃ β₁ : ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hY : ∀ i ∈ Finset.Icc k n, Measurable (Y n k i))
    (hX : ∀ i ∈ Finset.Icc k n, Measurable (X i))
    (hindep : ∀ i ∈ Finset.Icc k n, IndepFun (Y n k i) (X i) P)
    (hX_law : ∀ i ∈ Finset.Icc k n, P.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hΦ_meas : ∀ i ∈ Finset.Icc k n, Measurable (Function.uncurry (Φ n k i)))
    (hbdd : ∀ i ∈ Finset.Icc k n,
      SatisfiesBoundedSupportDensity μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) ζ_low ζ_high)
    (hmise_le : ∀ i ∈ Finset.Icc k n,
      mise P μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) ≤ C₃ / ((n - k + 1 : ℕ) : ℝ) ^ β₁) :
    SatisfiesTotalVarianceRate P X p (fun n' k' i ω x ↦ Φ n' k' i (Y n' k' i ω) x)
      (ζ_high * C₃ / ζ_low ^ 2) (2 - β₁) n k := by
  rw [satisfiesTotalVarianceRate_def]
  have hk_mem : k ∈ Finset.Icc k n := Finset.mem_Icc.mpr ⟨le_rfl, hkn⟩
  have hζ_high : 0 ≤ ζ_high := nonneg_zeta_high_of_bdd (hbdd k hk_mem)
  have hcard : (Finset.Icc k n).card = n - k + 1 := by rw [Nat.card_Icc]; omega
  have hnk1_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hsum : ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) ≤
      ((n - k + 1 : ℕ) : ℝ) * (C₃ / ((n - k + 1 : ℕ) : ℝ) ^ β₁) := by
    calc ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ n k i (Y n k i ω) x)
        ≤ ∑ _ ∈ Finset.Icc k n, (C₃ / ((n - k + 1 : ℕ) : ℝ) ^ β₁) := Finset.sum_le_sum hmise_le
      _ = ((n - k + 1 : ℕ) : ℝ) * (C₃ / ((n - k + 1 : ℕ) : ℝ) ^ β₁) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hcoeff : 0 ≤ ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hζ_high (sq_nonneg _))
  have hpow : ((n - k + 1 : ℕ) : ℝ) ^ 2 / ((n - k + 1 : ℕ) : ℝ) ^ β₁ =
      ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hnk1_pos]
  calc totalLogRatioVariance P X p (fun i ω x ↦ Φ n k i (Y n k i ω) x) n k
      ≤ ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) *
          ∑ i ∈ Finset.Icc k n, mise P μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) :=
        totalLogRatioVariance_le_mul_sum_mise hkn hY hX hindep hX_law hΦ_meas hbdd
    _ ≤ ((n - k + 1 : ℕ) : ℝ) * (ζ_high / ζ_low ^ 2) *
          (((n - k + 1 : ℕ) : ℝ) * (C₃ / ((n - k + 1 : ℕ) : ℝ) ^ β₁)) :=
        mul_le_mul_of_nonneg_left hsum hcoeff
    _ = (ζ_high * C₃ / ζ_low ^ 2) *
          (((n - k + 1 : ℕ) : ℝ) ^ 2 / ((n - k + 1 : ℕ) : ℝ) ^ β₁) := by ring
    _ = (ζ_high * C₃ / ζ_low ^ 2) * ((n - k + 1 : ℕ) : ℝ) ^ (2 - β₁) := by rw [hpow]

/-- **Combined Lemma II.1 (`main.tex:165–208` of `arXiv:2211.00223v2`)**:
under the bounded-support condition Eq. (4) (`main.tex:168–170`), leave-one-out independence
`IndepFun (Y n k i) (X i) P`, and the MISE rate bound `MISE(p, p̂^{n,k}_{-i}) ≤ C₃ / (n - k)^β₁`,
both Eq. (1) (`main.tex:139–142`, `SatisfiesKLLossRate` with `C₁ = C₃ / ζ_low`) and
Eq. (2) (`main.tex:151–154`, `SatisfiesTotalVarianceRate` with `β₂ = 2 - β₁`) hold. -/
theorem lemma_Dest {Γ : Type*} [MeasurableSpace Γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {X : ℕ → Ω → α} {Y : ℕ → ℕ → ℕ → Ω → Γ} {p : α → ℝ}
    {Φ : ℕ → ℕ → ℕ → Γ → α → ℝ} {ζ_low ζ_high C₃ β₁ : ℝ} {n k : ℕ}
    (hkn : k < n) (hC₃ : 0 ≤ C₃) (hβ₁ : 0 ≤ β₁)
    (hY : ∀ i ∈ Finset.Icc k n, Measurable (Y n k i))
    (hX : ∀ i ∈ Finset.Icc k n, Measurable (X i))
    (hindep : ∀ i ∈ Finset.Icc k n, IndepFun (Y n k i) (X i) P)
    (hX_law : ∀ i ∈ Finset.Icc k n, P.map (X i) = μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    (hΦ_meas : ∀ i ∈ Finset.Icc k n, Measurable (Function.uncurry (Φ n k i)))
    (hbdd : ∀ i ∈ Finset.Icc k n,
      SatisfiesBoundedSupportDensity μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) ζ_low ζ_high)
    (hmise_le : ∀ i ∈ Finset.Icc k n,
      mise P μ p (fun ω x ↦ Φ n k i (Y n k i ω) x) ≤ C₃ / ((n - k : ℕ) : ℝ) ^ β₁) :
    SatisfiesKLLossRate P μ p (fun n' k' i ω x ↦ Φ n' k' i (Y n' k' i ω) x)
        (C₃ / ζ_low) β₁ n k ∧
      SatisfiesTotalVarianceRate P X p (fun n' k' i ω x ↦ Φ n' k' i (Y n' k' i ω) x)
        (2 ^ β₁ * ζ_high * C₃ / ζ_low ^ 2) (2 - β₁) n k := by
  have hpHat_meas : ∀ i ∈ Finset.Icc k n,
      Measurable (Function.uncurry fun ω x ↦ Φ n k i (Y n k i ω) x) := fun i hi ↦
    (hΦ_meas i hi).comp (((hY i hi).comp measurable_fst).prodMk measurable_snd)
  exact ⟨lemma_Dest_klLoss_rate hpHat_meas hbdd hmise_le,
    lemma_Dest_totalVariance_rpow hkn hC₃ hβ₁ hY hX hindep hX_law hΦ_meas hbdd hmise_le⟩

omit [MeasurableSpace Ω] in
/-- **Positivity and exponent-range companion to Lemma II.1 (`main.tex:138` and
`165–178` of `arXiv:2211.00223v2`)**: under `SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high`
with `0 < C₃` and `0 < β₁ < 1`, the Lemma II.1 constants `C₁ = C₃ / ζ_low` and
`C₂ = 2 ^ β₁ * ζ_high * C₃ / ζ_low ^ 2` are strictly positive, the variance exponent
`β₂ = 2 - β₁` lies in `(1, 2)`, and `4 * β₁ + (2 - β₁) > 2` (so Case 1 of Lemma III.2 holds
automatically whenever Lemma II.1 applies with `0 < β₁ < 1`). -/
theorem lemma_Dest_pos_and_rate_range {μ : Measure α} {p : α → ℝ} {pHat : Ω → α → ℝ}
    {ζ_low ζ_high C₃ β₁ : ℝ}
    (hbdd : SatisfiesBoundedSupportDensity μ p pHat ζ_low ζ_high)
    (hC₃ : 0 < C₃) (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 1) :
    0 < C₃ / ζ_low ∧
      0 < 2 ^ β₁ * ζ_high * C₃ / ζ_low ^ 2 ∧
      (1 < 2 - β₁ ∧ 2 - β₁ < 2) ∧
      2 < 4 * β₁ + (2 - β₁) := by
  rw [satisfiesBoundedSupportDensity_def] at hbdd
  rcases hbdd with ⟨hζ_low, hp, _, _, hp_bdd, _⟩
  rcases hp.densitySupport_nonempty with ⟨x₀, hx₀⟩
  have hζ_high : 0 < ζ_high := lt_of_lt_of_le hζ_low ((hp_bdd x₀ hx₀).1.trans (hp_bdd x₀ hx₀).2)
  have hpow : (0 : ℝ) < 2 ^ β₁ := Real.rpow_pos_of_pos zero_lt_two β₁
  refine ⟨div_pos hC₃ hζ_low,
    div_pos (mul_pos (mul_pos hpow hζ_high) hC₃) (sq_pos_of_pos hζ_low),
    ⟨by linarith, by linarith⟩, by linarith⟩

end LemmaDest

/-! ### Discrepancy Counterexamples and Real-Line Non-Vacuity Witness -/

section DiscrepancyCounterexamplesAndWitness

private noncomputable def twoPointProb : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure twoPointProb := ⟨by
  simp [twoPointProb, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_twoPointProb (g : Bool → ℝ) :
    ∫ b, g b ∂twoPointProb = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  rw [twoPointProb, integral_add_measure (Integrable.of_finite.smul_measure (by simp))
      (Integrable.of_finite.smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  norm_num

private noncomputable def pairTwoPointProb : Measure (Bool × Bool) :=
  twoPointProb.prod twoPointProb

private instance : IsProbabilityMeasure pairTwoPointProb := by
  dsimp [pairTwoPointProb]; infer_instance

private lemma integral_pairTwoPointProb (g : Bool × Bool → ℝ) :
    ∫ ω, g ω ∂pairTwoPointProb =
      (1 / 4 : ℝ) * (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
  rw [pairTwoPointProb, integral_prod _ Integrable.of_finite]
  simp only [integral_twoPointProb]
  ring

/-- **Counterexample to the unadjusted `(n - k + 1)^(2 - β₁)` factor in Lemma II.1**: on the
product probability space `(Bool × Bool, P)` with i.i.d. uniform
observations `X₁(ω) = ω.1`, `X₂(ω) = ω.2` of constant density `p(x) = 1` with respect to the
uniform reference measure `μ`, exponent `β₁ = 3 / 4 ∈ (0, 1)` (so `β₂ = 2 - β₁ = 5 / 4 ∈ (1, 2)`),
and window `k = 1, n = 2` (`n - k = 1`, `n - k + 1 = 2`), the sample-homogeneous leave-one-out
density estimator `p̂ᵢ(ω, x) = Φ(X_{3-i}(ω), x)` satisfies all Section II standing assumptions
(i.i.d. law with density `p`, leave-one-out factorization and independence `p̂ᵢ ⟂ Xᵢ`, sample
homogeneity, Eq. (4) (`main.tex:168–170`), and `MISE ≤ C₃ / (2 - 1)^β₁`), yet
`totalLogRatioVariance` strictly exceeds `(ζ_high * C₃ / ζ_low^2) * (2 - 1 + 1)^(2 - β₁)`. -/
theorem exists_lemma_Dest_unadjusted_variance_counterexample :
    ∃ (P : Measure (Bool × Bool)) (μ : Measure Bool)
      (X : ℕ → Bool × Bool → Bool) (p : Bool → ℝ) (pHat : ℕ → Bool × Bool → Bool → ℝ)
      (ζ_low ζ_high C₃ β₁ : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧
      (0 < β₁ ∧ β₁ < 1) ∧
      IndepFun (X 1) (X 2) P ∧
      (∀ i ∈ Finset.Icc 1 2,
        P.map (X i) = μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) ∧
      (∃ Φ : Bool → Bool → ℝ,
        (∀ ω x, pHat 1 ω x = Φ (X 2 ω) x) ∧ (∀ ω x, pHat 2 ω x = Φ (X 1 ω) x)) ∧
      (∀ i ∈ Finset.Icc 1 2, IndepFun (pHat i) (X i) P) ∧
      (∀ ω x, pHat 1 ω x = pHat 2 (ω.2, ω.1) x) ∧
      (∀ i ∈ Finset.Icc 1 2,
        SatisfiesBoundedSupportDensity μ p (pHat i) ζ_low ζ_high) ∧
      (∀ i ∈ Finset.Icc 1 2,
        mise P μ p (pHat i) ≤ C₃ / ((2 - 1 : ℕ) : ℝ) ^ β₁) ∧
      (ζ_high * C₃ / ζ_low ^ 2) * ((2 - 1 + 1 : ℕ) : ℝ) ^ (2 - β₁) <
        totalLogRatioVariance P X p pHat 2 1 := by
  let ε : ℝ := 1 / 10
  let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
  let p : Bool → ℝ := fun _ ↦ 1
  let X : ℕ → Bool × Bool → Bool := fun i ω ↦ if i = 1 then ω.1 else ω.2
  let Φ : Bool → Bool → ℝ := fun y x ↦ 1 + ε * sgn y * sgn x
  let pHat : ℕ → Bool × Bool → Bool → ℝ := fun i ω x ↦
    if i = 1 then Φ ω.2 x else Φ ω.1 x
  have hX1 : X 1 = Prod.fst := rfl
  have hX2 : X 2 = Prod.snd := rfl
  have hindep12 : IndepFun (X 1) (X 2) pairTwoPointProb := by
    rw [hX1, hX2, indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change Measure.map id pairTwoPointProb = _
    rw [Measure.map_id, pairTwoPointProb, Measure.map_fst_prod, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hsupp_eq : densitySupport p = Set.univ := by
    ext x; simp [densitySupport_def, p]
  refine ⟨pairTwoPointProb, twoPointProb, X, p, pHat, 9 / 10, 11 / 10, 1 / 100, 3 / 4,
    inferInstance, inferInstance, ⟨by norm_num, by norm_num⟩, hindep12, ?_,
    ⟨Φ, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro i hi
    have hwd : twoPointProb.withDensity (fun x ↦ ENNReal.ofReal (p x)) = twoPointProb := by
      simp [p]
    rw [hwd]
    have hi' : i = 1 ∨ i = 2 := by
      simp only [Finset.mem_Icc] at hi; omega
    rcases hi' with rfl | rfl
    · rw [hX1, pairTwoPointProb, Measure.map_fst_prod, measure_univ, one_smul]
    · rw [hX2, pairTwoPointProb, Measure.map_snd_prod, measure_univ, one_smul]
  · intro i hi
    have hi' : i = 1 ∨ i = 2 := by
      simp only [Finset.mem_Icc] at hi; omega
    rcases hi' with rfl | rfl
    · have hp1 : pHat 1 = Φ ∘ X 2 := by funext ω x; rfl
      rw [hp1]
      exact hindep12.symm.comp (measurable_of_countable Φ) measurable_id
    · have hp2 : pHat 2 = Φ ∘ X 1 := by funext ω x; rfl
      rw [hp2]
      exact hindep12.comp (measurable_of_countable Φ) measurable_id
  · intro i _
    rw [satisfiesBoundedSupportDensity_def]
    refine ⟨by norm_num, ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
      fun ω x _ ↦ ?_⟩
    · rw [isDensityWithRespectTo_iff]
      refine ⟨measurable_const, fun _ ↦ zero_le_one, ?_⟩
      rw [integral_twoPointProb]; dsimp [p]; norm_num
    · rw [isDensityWithRespectTo_iff]
      refine ⟨measurable_of_countable _, fun x ↦ ?_, ?_⟩
      · by_cases hi : i = 1
        · cases h2 : ω.2 <;> cases x <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h2] <;> norm_num
        · cases h1 : ω.1 <;> cases x <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h1] <;> norm_num
      · rw [integral_twoPointProb]
        by_cases hi : i = 1
        · cases h2 : ω.2 <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h2] <;> norm_num
        · cases h1 : ω.1 <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h1] <;> norm_num
    · rw [hsupp_eq, Measure.restrict_univ, integral_twoPointProb]
      by_cases hi : i = 1
      · cases h2 : ω.2 <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h2] <;> norm_num
      · cases h1 : ω.1 <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h1] <;> norm_num
    · by_cases hi : i = 1
      · cases h2 : ω.2 <;> cases x <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h2] <;>
          constructor <;> norm_num
      · cases h1 : ω.1 <;> cases x <;> dsimp [pHat, Φ, ε, sgn] <;> simp [hi, h1] <;>
          constructor <;> norm_num
  · intro i _
    rw [mise_def, integral_pairTwoPointProb]
    simp only [integratedSqError_def, integral_twoPointProb, Nat.reduceSub, Nat.cast_one,
      Real.one_rpow]
    by_cases hi : i = 1 <;> dsimp [pHat, Φ, p, ε, sgn] <;> simp [hi] <;> norm_num
  · have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := rfl
    let S : Bool × Bool → ℝ :=
      fun ω ↦ ∑ i ∈ Finset.Icc 1 2, Real.log (p (X i ω) / pHat i ω (X i ω))
    rw [totalLogRatioVariance_def,
      variance_eq_integral (measurable_of_countable S).aemeasurable,
      integral_pairTwoPointProb]
    simp only [S, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), integral_pairTwoPointProb]
    dsimp [X, p, pHat, Φ, ε, sgn]
    have hlog_ge : (2 / 11 : ℝ) ≤ Real.log (11 / 9 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 11)
      have hinv : Real.log (9 / 11 : ℝ) = -Real.log (11 / 9 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hlog_diff :
        Real.log (1 / (1 + 1 / 10 * -1 * 1)) - Real.log (1 / (1 + 1 / 10 * 1 * 1)) =
          Real.log (11 / 9 : ℝ) := by
      have h1 : (1 / (1 + 1 / 10 * -1 * 1) : ℝ) = 10 / 9 := by norm_num
      have h2 : (1 / (1 + 1 / 10 * 1 * 1) : ℝ) = 10 / 11 := by norm_num
      rw [h1, h2, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hsq_ge : (4 / 121 : ℝ) ≤ Real.log (11 / 9 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 11) hlog_ge 2
      linarith
    have hrpow_lt : ((2 - 1 + 1 : ℕ) : ℝ) ^ (2 - (3 / 4 : ℝ)) < 238 / 100 := by
      have hbase : ((2 - 1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      have hexp : (2 : ℝ) - 3 / 4 = 5 / 4 := by norm_num
      rw [hbase, hexp]
      have hpow4 : ((2 : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) < (238 / 100 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (5 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hmul : (5 / 4 : ℝ) * (4 : ℕ) = (5 : ℕ) := by norm_num
        rw [hmul, Real.rpow_natCast]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4
    nlinarith

/-- **Counterexample to the literal KL bound in Lemma II.1 without support
containment**: on `(ℝ, volume)` with product law `P = ν × ν`, `ν = p · volume`, `p = 1_{[0, 1]}`,
and deterministic density estimator
`p̂(ω, x) = q(x) = (3 / 4) 1_{[0, 1]}(x) + (1 / 400) 1_{(1, 101]}(x)`, all standing hypotheses of
Lemma II.1 and the literal pointwise bound Eq. (4) (`main.tex:168–170`,
`3 / 4 ≤ p(x), p̂(ω, x) ≤ 1` for all `x ∈ densitySupport p = [0, 1]`) hold with
`C₃ = 101 / 1600`, `β₁ = 1 / 2`, and `MISE ≤ C₃ / (2 - 1)^β₁`, yet
`klLoss = log(4 / 3) ≥ 1 / 4 > 101 / 1200 = (C₃ / ζ_low) / (2 - 1)^β₁`. The support-containment
condition `∫ x in densitySupport p, p̂(ω, x) dμ(x) = 1` in `SatisfiesBoundedSupportDensity` is
therefore necessary. -/
theorem exists_lemma_Dest_kl_without_support_containment_counterexample :
    ∃ (P : Measure (ℝ × ℝ)) (X : ℕ → ℝ × ℝ → ℝ)
      (p : ℝ → ℝ) (pHat : ℕ → ℝ × ℝ → ℝ → ℝ) (ζ_low ζ_high C₃ β₁ : ℝ),
      IsProbabilityMeasure P ∧ 0 < ζ_low ∧ ζ_low ≤ ζ_high ∧ 0 < β₁ ∧ β₁ < 1 ∧
      IndepFun (X 1) (X 2) P ∧
      (∀ i ∈ Finset.Icc 1 2,
        P.map (X i) = (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (p x))) ∧
      IsDensityWithRespectTo (volume : Measure ℝ) p ∧
      (∀ i ∈ Finset.Icc 1 2, ∀ ω, IsDensityWithRespectTo (volume : Measure ℝ) (pHat i ω)) ∧
      (∀ i ∈ Finset.Icc 1 2, IndepFun (pHat i) (X i) P) ∧
      (∀ i ∈ Finset.Icc 1 2, ∀ ω, ∀ x ∈ densitySupport p,
        ζ_low ≤ p x ∧ p x ≤ ζ_high ∧ ζ_low ≤ pHat i ω x ∧ pHat i ω x ≤ ζ_high) ∧
      (∀ i ∈ Finset.Icc 1 2,
        mise P (volume : Measure ℝ) p (pHat i) ≤ C₃ / ((2 - 1 : ℕ) : ℝ) ^ β₁) ∧
      (C₃ / ζ_low) / ((2 - 1 : ℕ) : ℝ) ^ β₁ < klLoss P (volume : Measure ℝ) p (pHat 1) := by
  let s₁ : Set ℝ := Set.Icc (0 : ℝ) 1
  let s₂ : Set ℝ := Set.Ioc (1 : ℝ) 101
  let p : ℝ → ℝ := s₁.indicator (fun _ ↦ (1 : ℝ))
  let q : ℝ → ℝ := fun x ↦
    s₁.indicator (fun _ ↦ (3 / 4 : ℝ)) x + s₂.indicator (fun _ ↦ (1 / 400 : ℝ)) x
  let ν : Measure ℝ := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (p x))
  let P : Measure (ℝ × ℝ) := ν.prod ν
  let X : ℕ → ℝ × ℝ → ℝ := fun i ω ↦ if i = 1 then ω.1 else ω.2
  let pHat : ℕ → ℝ × ℝ → ℝ → ℝ := fun _ _ ↦ q
  have hint₁ (c : ℝ) : Integrable (s₁.indicator (fun _ ↦ c)) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hint₂ (c : ℝ) : Integrable (s₂.indicator (fun _ ↦ c)) (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hi₁ (c : ℝ) : ∫ x, s₁.indicator (fun _ ↦ c) x = c := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, one_mul]
  have hi₂ (c : ℝ) : ∫ x, s₂.indicator (fun _ ↦ c) x = 100 * c := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
      Real.volume_Ioc, smul_eq_mul]
    norm_num
  have hp : IsDensityWithRespectTo (volume : Measure ℝ) p := by
    rw [isDensityWithRespectTo_iff]
    exact ⟨measurable_const.indicator measurableSet_Icc,
      fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, hi₁ 1⟩
  have hq : IsDensityWithRespectTo (volume : Measure ℝ) q := by
    rw [isDensityWithRespectTo_iff]
    refine ⟨(measurable_const.indicator measurableSet_Icc).add
        (measurable_const.indicator measurableSet_Ioc),
      fun x ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by norm_num) x)
        (Set.indicator_nonneg (fun _ _ ↦ by norm_num) x), ?_⟩
    change ∫ x, (s₁.indicator (fun _ ↦ (3 / 4 : ℝ)) x +
      s₂.indicator (fun _ ↦ (1 / 400 : ℝ)) x) = 1
    rw [integral_add (hint₁ _) (hint₂ _), hi₁, hi₂]
    norm_num
  have _ : IsProbabilityMeasure ν := hp.isProbabilityMeasure_withDensity
  have hP : IsProbabilityMeasure P := inferInstance
  have hX1 : X 1 = Prod.fst := rfl
  have hX2 : X 2 = Prod.snd := rfl
  have hindep12 : IndepFun (X 1) (X 2) P := by
    rw [hX1, hX2, indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change Measure.map id (ν.prod ν) = _
    simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
  have hsupp : densitySupport p = s₁ := by
    ext x
    simp only [mem_densitySupport_iff, p]
    by_cases hx : x ∈ s₁ <;> simp [hx]
  have hdisj : Disjoint s₁ s₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hise : integratedSqError (volume : Measure ℝ) p q = 101 / 1600 := by
    have hsq : (fun x ↦ (q x - p x) ^ 2) = fun x ↦
        s₁.indicator (fun _ ↦ (1 / 16 : ℝ)) x +
          s₂.indicator (fun _ ↦ (1 / 160000 : ℝ)) x := by
      funext x
      by_cases hx₁ : x ∈ s₁
      · have hx₂ : x ∉ s₂ := Set.disjoint_left.mp hdisj hx₁
        simp only [p, q, Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂]
        norm_num
      · by_cases hx₂ : x ∈ s₂
        · simp only [p, q, Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂]
          norm_num
        · simp only [p, q, Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₂]
          norm_num
    rw [integratedSqError_def, hsq, integral_add (hint₁ _) (hint₂ _), hi₁, hi₂]
    norm_num
  have hkl : densityKL (volume : Measure ℝ) p q = Real.log (4 / 3 : ℝ) := by
    rw [densityKL_eq_setIntegral_densitySupport _ hp.measurable hp.nonneg, hsupp]
    have hcongr : ∫ x in s₁, p x * Real.log (p x / q x) =
        ∫ _ in s₁, Real.log (4 / 3 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx₁ ↦ ?_
      have hx₂ : x ∉ s₂ := Set.disjoint_left.mp hdisj hx₁
      simp only [p, q, Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂, add_zero, one_mul]
      norm_num
    rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, one_mul]
  refine ⟨P, X, p, pHat, 3 / 4, 1, 101 / 1600, 1 / 2,
    hP, by norm_num, by norm_num, by norm_num, by norm_num, hindep12, ?_, hp,
    fun _ _ _ ↦ hq, fun i _ ↦ indepFun_const_left q (X i), ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i = 1 ∨ i = 2 := by
      simp only [Finset.mem_Icc] at hi; omega
    rcases hi' with rfl | rfl
    · dsimp only [P]
      rw [hX1, Measure.map_fst_prod, measure_univ, one_smul]
    · dsimp only [P]
      rw [hX2, Measure.map_snd_prod, measure_univ, one_smul]
  · intro _ _ _ x hx
    rw [hsupp] at hx
    have hx₂ : x ∉ s₂ := Set.disjoint_left.mp hdisj hx
    simp only [p, pHat, q, Set.indicator_of_mem hx, Set.indicator_of_notMem hx₂]
    norm_num
  · intro i _
    rw [mise_def]
    simp only [pHat, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, hise, Nat.reduceSub, Nat.cast_one, Real.one_rpow, div_one, le_refl]
  · rw [klLoss_def]
    simp only [pHat, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      one_smul, hkl, Nat.reduceSub, Nat.cast_one, Real.one_rpow, div_one]
    have hlog_ge : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    linarith

/-- **Non-vacuity of `SatisfiesBoundedSupportDensity` on `ℝ` with Lebesgue measure**:
the uniform density `p = 1_{(0, 1)}` and a genuine data-dependent two-bin density estimator on
`(0, 1)` satisfy `SatisfiesBoundedSupportDensity volume p pHat (1 / 2) (3 / 2)`. -/
theorem exists_boundedSupportDensity_real_witness :
    ∃ (p : ℝ → ℝ) (pHat : Bool → ℝ → ℝ),
      pHat true ≠ pHat false ∧
      SatisfiesBoundedSupportDensity (volume : Measure ℝ) p pHat (1 / 2) (3 / 2) := by
  let p : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  let fT : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then (3 / 2 : ℝ) else (1 / 2 : ℝ)
  let fF : ℝ → ℝ := fun x ↦ if x < (1 / 2 : ℝ) then (1 / 2 : ℝ) else (3 / 2 : ℝ)
  let pHat : Bool → ℝ → ℝ := fun b ↦ (Set.Ioo (0 : ℝ) 1).indicator (if b then fT else fF)
  have hsupp : densitySupport p = Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_densitySupport_iff, p]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx]
  have hp_int : ∫ x, p x = 1 := by
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real_def,
      Real.volume_Ioo]
    simp
  have hhalf_int (a b : ℝ) :
      ∫ x in Set.Ioo (0 : ℝ) 1, (if x < (1 / 2 : ℝ) then a else b) = (a + b) / 2 := by
    have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ico (1 / 2 : ℝ) 1 := by
      ext x; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]; constructor
      · rintro ⟨h0, h1⟩
        rcases lt_or_ge x (1 / 2) with h | h <;> [left; right] <;> exact ⟨by linarith, by linarith⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2 : ℝ) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have hm1 : MeasurableSet {x : ℝ | x < (1 / 2 : ℝ)} := measurableSet_Iio
    have hint : IntegrableOn (fun x : ℝ ↦ if x < 1 / 2 then a else b) (Set.Ioo 0 1) volume := by
      have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.mono' (integrable_const (max |a| |b|))
        (measurable_const.ite hm1 measurable_const).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [hsplit, setIntegral_union hdisj measurableSet_Ico
      (hint.mono_set (by rw [hsplit]; exact Set.subset_union_left))
      (hint.mono_set (by rw [hsplit]; exact Set.subset_union_right))]
    have hL :
        ∫ x in Set.Ioo (0 : ℝ) (1 / 2), (if x < (1 / 2 : ℝ) then a else b) = (1 / 2) * a := by
      have hcongr : ∫ x in Set.Ioo (0 : ℝ) (1 / 2), (if x < (1 / 2 : ℝ) then a else b) =
          ∫ _ in Set.Ioo (0 : ℝ) (1 / 2), a :=
        setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          split_ifs with h
          · rfl
          · exfalso; linarith [hx.2]
      rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    have hR :
        ∫ x in Set.Ico (1 / 2 : ℝ) 1, (if x < (1 / 2 : ℝ) then a else b) = (1 / 2) * b := by
      have hcongr : ∫ x in Set.Ico (1 / 2 : ℝ) 1, (if x < (1 / 2 : ℝ) then a else b) =
          ∫ _ in Set.Ico (1 / 2 : ℝ) 1, b :=
        setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
          split_ifs with h
          · exfalso; linarith [hx.1]
          · rfl
      rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ico]
      norm_num
    rw [hL, hR]; ring
  refine ⟨p, pHat, ?_, ?_⟩
  · intro heq
    have hval := congr_fun heq (1 / 4 : ℝ)
    have hmem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    simp only [pHat, fT, fF, Set.indicator_of_mem hmem, ite_true] at hval
    norm_num at hval
  · rw [satisfiesBoundedSupportDensity_def]
    refine ⟨by norm_num, ?_, fun b ↦ ?_, fun b ↦ ?_, fun x hx ↦ ?_, fun b x hx ↦ ?_⟩
    · rw [isDensityWithRespectTo_iff]
      refine ⟨measurable_const.indicator measurableSet_Ioo, fun x ↦ ?_, hp_int⟩
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [p, hx]
    · rw [isDensityWithRespectTo_iff]
      have hm : Measurable (pHat b) := by
        cases b <;>
          exact (measurable_const.ite measurableSet_Iio measurable_const).indicator
            measurableSet_Ioo
      refine ⟨hm, fun x ↦ ?_, ?_⟩
      · by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
        · cases b <;> dsimp [pHat, fT, fF] <;> rw [Set.indicator_of_mem hx] <;>
            split_ifs <;> norm_num
        · simp [pHat, hx]
      · cases b <;> dsimp [pHat, fT, fF] <;>
          rw [integral_indicator measurableSet_Ioo, hhalf_int] <;> norm_num
    · rw [hsupp]
      cases b <;> dsimp [pHat, fT, fF] <;>
        rw [setIntegral_indicator measurableSet_Ioo, Set.inter_self, hhalf_int] <;> norm_num
    · rw [hsupp] at hx
      simp only [p, Set.indicator_of_mem hx]
      norm_num
    · rw [hsupp] at hx
      cases b <;> dsimp [pHat, fT, fF] <;> rw [Set.indicator_of_mem hx] <;>
        split_ifs <;> norm_num

end DiscrepancyCounterexamplesAndWitness

end Papers.arxiv_2211_00223
