module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import PaperLib.Analysis.Fourier.HankelTransform

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Wireless Channel Fading, Power Control, and Shot-Noise Geometry

Stochastic-geometry and wireless-channel results for hierarchical over-the-air federated learning
under the Matérn cluster process with holes (MCP-H) spatial model and Rayleigh block fading,
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».volume_annulus2D`, `isProbabilityMeasure_annulusUniformMeasure`,
  `integral_annularRadialPDF_eq_one`, `integral_radial_annulusUniformMeasure`,
  `integral_rpow_annularRadialPDF`, `integral_rpow_norm_annulusUniformMeasure`: planar ring area,
  uniform probability measure, polar disintegration, and radial power moments.
* `Papers.«arxiv-2211.16162».expMeasure_one_real_Ici`, `setIntegral_inv_expMeasure_one_Ioi`,
  `setIntegral_inv_expMeasure_one_Ici`, `cond_integral_inv_expMeasure_one_Ioi`,
  `cond_integral_inv_expMeasure_one_ne_expIntegralE1`, `integral_id_expMeasure_inv_sq`,
  `setIntegral_inv_expMeasure_inv_sq_Ioi`, `cond_integral_inv_expMeasure_inv_sq_Ioi`,
  `cond_integral_inv_expMeasure_inv_sq_ne_unscaled`: Rayleigh fading inverse moments and
  conditional-expectation counterexamples.
* `Papers.«arxiv-2211.16162».uplinkPowerAlloc_channel_inversion`, `norm_uplinkPowerAlloc_sq`,
  `expected_uplinkPowerAlloc_sq`, `expected_uplinkPowerAlloc_sq_optimalPowerParam`: truncated
  channel-inversion pre-equalization and average transmit power.
* `Papers.«arxiv-2211.16162».campbell_downlink_interference`,
  `downlinkBeta_eq_campbell_plus_noise`, `uplinkClusterSpatialFactor`, `uplinkInterferencePsi`,
  `integrableOn_uplinkClusterSpatialFactor`, `campbell_uplink_interference_add_noise`,
  `norm_polarVec2D_sub_sq`, `not_integrableOn_unrestricted_uplink_polar`: Campbell shot-noise
  integrals and divergence of the unrestricted polar integral.

## Source correspondence

* `MultiAirFed_FINAL.tex` (`arXiv:2211.16162v3`), Section II.A–B, Section IV.A–B
  (`\label{poweralloc}`, `\label{upper_error_derive}`, `\label{downlink_error_derive}`,
  `\label{beta_def}`), and Section V (`\label{dbo}`). See `README.md#formalization-notes` for
  Rayleigh conditioning factors and uplink polar guard-zone details.
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Real InnerProductSpace

/-! ### Planar Annular Cluster Measure and Radial Moments -/

private lemma isCompact_annulus2D (r₀ R : ℝ) : IsCompact (annulus2D r₀ R) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).of_isClosed_subset
    (annulus2D_def r₀ R ▸ (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    fun _ hy ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulus2D_iff.mp hy).2

private lemma ae_mem_annulus2D (r₀ R : ℝ) :
    ∀ᵐ y ∂(annulusUniformMeasure r₀ R), y ∈ annulus2D r₀ R := by
  rw [ae_iff, annulusUniformMeasure_apply,
    show {y | y ∉ annulus2D r₀ R} ∩ annulus2D r₀ R = ∅ by ext; simp, measure_empty, mul_zero]

private lemma setIntegral_radial_annulus2D {r₀ R : ℝ} (hr₀ : 0 ≤ r₀)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc r₀ R)) :
    (∫ y in annulus2D r₀ R, g ‖y‖) =
      ∫ r : ℝ, if r ∈ Icc r₀ R then 2 * Real.pi * r * g r else 0 := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := (annulus2D r₀ R).indicator fun y ↦ g ‖y‖
  have hintF : Integrable F volume :=
    (integrable_indicator_iff (measurableSet_annulus2D r₀ R)).mpr
      ((hg.comp continuous_norm.continuousOn fun _ hy ↦
        mem_annulus2D_iff.mp hy).integrableOn_compact (isCompact_annulus2D r₀ R))
  rw [← integral_indicator (measurableSet_annulus2D r₀ R),
    MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi hintF]
  have hpolar : ∀ r ∈ Ioi (0 : ℝ), r • (∫ θ in (0 : ℝ)..(2 * Real.pi), F (polarVec2D r θ)) =
      (Icc r₀ R).indicator (fun u ↦ 2 * Real.pi * u * g u) r := fun r hr ↦ by
    have hconst : ∀ θ : ℝ, F (polarVec2D r θ) = if r ∈ Icc r₀ R then g r else 0 := fun θ ↦ by
      dsimp only [F]
      split_ifs with hmem
      · rw [indicator_of_mem (mem_annulus2D_iff.mpr
          (by simpa [norm_polarVec2D_of_nonneg hr.le] using hmem)), norm_polarVec2D_of_nonneg hr.le]
      · exact indicator_of_notMem (fun h ↦ hmem (by
          simpa [norm_polarVec2D_of_nonneg hr.le] using mem_annulus2D_iff.mp h)) _
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, indicator_apply]
    split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpolar, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  simp only [indicator_apply, mem_Ioi, mem_Icc]
  by_cases hr : 0 < r
  · simp [hr]
  · simp only [hr, ite_false]; split_ifs with hmem
    exacts [by simp [le_antisymm (not_lt.mp hr) (hr₀.trans hmem.1)], rfl]

/-- Lebesgue area `π (R² - r₀²)` of the closed planar ring `annulus2D r₀ R` for `0 ≤ r₀ ≤ R`. -/
theorem volume_annulus2D {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hR : r₀ ≤ R) :
    volume (annulus2D r₀ R) = ENNReal.ofReal (Real.pi * (R ^ 2 - r₀ ^ 2)) := by
  have hlt : volume (annulus2D r₀ R) < ⊤ := (isCompact_annulus2D r₀ R).measure_lt_top
  have hreal : volume.real (annulus2D r₀ R) = Real.pi * (R ^ 2 - r₀ ^ 2) := by
    have h1 := setIntegral_radial_annulus2D (R := R) hr₀ (g := fun _ ↦ (1 : ℝ)) continuousOn_const
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    have hind : (fun r : ℝ ↦ if r ∈ Icc r₀ R then 2 * Real.pi * r * 1 else 0) =
        (Icc r₀ R).indicator fun r ↦ 2 * Real.pi * r := by ext r; simp [indicator_apply]
    rw [h1, hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [← ENNReal.ofReal_toReal hlt.ne, ← Measure.real_def, hreal]

/-- For `0 ≤ r₀ < R`, `annulusUniformMeasure r₀ R` is a probability measure on `ℝ²`. -/
theorem isProbabilityMeasure_annulusUniformMeasure {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hrR : r₀ < R) :
    IsProbabilityMeasure (annulusUniformMeasure r₀ R) := by
  refine ⟨?_⟩
  rw [annulusUniformMeasure_apply, univ_inter, volume_annulus2D hr₀ hrR.le]
  have hpos : 0 < Real.pi * (R ^ 2 - r₀ ^ 2) := mul_pos Real.pi_pos (by nlinarith)
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Polar disintegration of radial expectations under `annulusUniformMeasure r₀ R`. -/
theorem integral_radial_annulusUniformMeasure {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hrR : r₀ < R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc r₀ R)) :
    (∫ y, g ‖y‖ ∂(annulusUniformMeasure r₀ R)) = ∫ r, annularRadialPDF r₀ R r * g r := by
  rw [annulusUniformMeasure_def, integral_smul_measure, volume_annulus2D hr₀ hrR.le,
    setIntegral_radial_annulus2D hr₀ hg]
  have hpos : 0 < Real.pi * (R ^ 2 - r₀ ^ 2) := mul_pos Real.pi_pos (by nlinarith)
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only; rw [annularRadialPDF_apply]
  split_ifs; exacts [by field_simp [Real.pi_ne_zero], by simp]

/-- The radial density `annularRadialPDF r₀ R` integrates to `1` over `ℝ` when `0 ≤ r₀ < R`. -/
theorem integral_annularRadialPDF_eq_one {r₀ R : ℝ} (hr₀ : 0 ≤ r₀) (hrR : r₀ < R) :
    (∫ y, annularRadialPDF r₀ R y) = 1 := by
  have := isProbabilityMeasure_annulusUniformMeasure hr₀ hrR
  simpa [integral_const, probReal_univ] using
    (integral_radial_annulusUniformMeasure hr₀ hrR (g := fun _ ↦ (1 : ℝ)) continuousOn_const).symm

/-- Closed-form `α`-th power moment of `annularRadialPDF r₀ R` for `0 < r₀ < R` and `-2 < α`. -/
theorem integral_rpow_annularRadialPDF {r₀ R α : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hα : -2 < α) :
    (∫ r, annularRadialPDF r₀ R r * r ^ α) = annularRadialMomentFormula r₀ R α := by
  have hind : (fun r : ℝ ↦ annularRadialPDF r₀ R r * r ^ α) =
      (Icc r₀ R).indicator (fun r ↦ 2 / (R ^ 2 - r₀ ^ 2) * r ^ (α + 1)) := by
    ext r; rw [annularRadialPDF_apply, indicator_apply]
    split_ifs with hr
    · have hrpow : r * r ^ α = r ^ (α + 1) := by
        nth_rw 1 [← Real.rpow_one r]; rw [← Real.rpow_add (hr₀.trans_le hr.1), add_comm]
      rw [div_mul_eq_mul_div, mul_assoc, hrpow, mul_div_right_comm]
    · simp
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hrR.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < α + 1)), annularRadialMomentFormula_apply,
    show α + 1 + 1 = α + 2 by ring]
  nth_rw 3 [show α + 2 = 2 + α by ring]; ring

/-- Closed-form `α`-th radial moment `∫ ‖y‖^α ∂(annulusUniformMeasure r₀ R)` for `0 < r₀ < R`
and `-2 < α`. -/
theorem integral_rpow_norm_annulusUniformMeasure {r₀ R α : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hα : -2 < α) :
    (∫ y, ‖y‖ ^ α ∂(annulusUniformMeasure r₀ R)) = annularRadialMomentFormula r₀ R α :=
  (integral_radial_annulusUniformMeasure hr₀.le hrR
    (continuousOn_id.rpow_const fun _ hr ↦ Or.inl (hr₀.trans_le hr.1).ne')).trans
    (integral_rpow_annularRadialPDF hr₀ hrR hα)

/-! ### Rayleigh Fading Channel Gains on `ProbabilityTheory.expMeasure` -/

private lemma cond_eq_smul_restrict {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Set Ω) :
    ProbabilityTheory.cond μ s = (μ s)⁻¹ • μ.restrict s := by
  ext t ht; rw [ProbabilityTheory.cond_apply' ht μ, smul_apply, Measure.restrict_apply ht,
    inter_comm, smul_eq_mul]

/-- Tail probability `(expMeasure 1).real (Ici th₁) = exp (-th₁)` for `0 ≤ th₁`. -/
theorem expMeasure_one_real_Ici {th₁ : ℝ} (hth₁ : 0 ≤ th₁) :
    (ProbabilityTheory.expMeasure 1).real (Ici th₁) = Real.exp (-th₁) := by
  rw [measureReal_def, measure_congr Ioi_ae_eq_Ici.symm, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one th₁,
    ite_eq_left_iff.mpr fun h ↦ absurd hth₁ h, one_mul]

/-- Truncated inverse moment of `expMeasure 1` over `(th₁, ∞)` equals `Real.expIntegralE1 th₁`. -/
theorem setIntegral_inv_expMeasure_one_Ioi {th₁ : ℝ} (hth₁ : 0 < th₁) :
    (∫ u in Ioi th₁, u⁻¹ ∂(ProbabilityTheory.expMeasure 1)) = Real.expIntegralE1 th₁ := by
  rw [← integral_indicator measurableSet_Ioi,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one, Real.expIntegralE1_apply]
  have hcongr : ∀ u ∈ Ioi (0 : ℝ),
      (1 * Real.exp (-(1 * u))) • (Ioi th₁).indicator (fun x : ℝ ↦ x⁻¹) u =
        (Ioi th₁).indicator (fun x : ℝ ↦ Real.exp (-x) / x) u := fun u _ ↦ by
    simp only [indicator_apply, mem_Ioi, smul_eq_mul, one_mul, div_eq_mul_inv]; split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : th₁ < u; exacts [by simp [hu, hth₁.trans hu], by simp [hu]]

/-- Truncated inverse moment of `expMeasure 1` over `[th₁, ∞)` equals `Real.expIntegralE1 th₁`. -/
theorem setIntegral_inv_expMeasure_one_Ici {th₁ : ℝ} (hth₁ : 0 < th₁) :
    (∫ u in Ici th₁, u⁻¹ ∂(ProbabilityTheory.expMeasure 1)) = Real.expIntegralE1 th₁ := by
  rw [integral_Ici_eq_integral_Ioi, setIntegral_inv_expMeasure_one_Ioi hth₁]

/-- Conditional inverse moment of `expMeasure 1` given `u > th₁` equals
`exp(th₁) * Real.expIntegralE1 th₁` for `0 < th₁`. -/
theorem cond_integral_inv_expMeasure_one_Ioi {th₁ : ℝ} (hth₁ : 0 < th₁) :
    (∫ u, u⁻¹ ∂(ProbabilityTheory.cond (ProbabilityTheory.expMeasure 1) (Ioi th₁))) =
      Real.exp th₁ * Real.expIntegralE1 th₁ := by
  rw [cond_eq_smul_restrict, integral_smul_measure, setIntegral_inv_expMeasure_one_Ioi hth₁,
    TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one th₁,
    ite_eq_left_iff.mpr fun h ↦ absurd hth₁.le h, one_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_neg, neg_neg, smul_eq_mul]

/-- Genuine-carrier counterexample at `th₁ = 1`: conditional inverse expectation under
`expMeasure 1` given `{u > 1}` differs from `Real.expIntegralE1 1`. -/
theorem cond_integral_inv_expMeasure_one_ne_expIntegralE1 :
    (∫ u, u⁻¹ ∂(ProbabilityTheory.cond (ProbabilityTheory.expMeasure 1) (Ioi 1))) ≠
      Real.expIntegralE1 1 := by
  rw [cond_integral_inv_expMeasure_one_Ioi zero_lt_one]
  nlinarith [Real.expIntegralE1_pos zero_lt_one, Real.one_lt_exp_iff.mpr zero_lt_one]

/-- Mean `σd²` of a downlink Rayleigh squared channel gain under `expMeasure (1 / σd²)`. -/
theorem integral_id_expMeasure_inv_sq {σd : ℝ} (hσd : 0 < σd) :
    (∫ u, u ∂(ProbabilityTheory.expMeasure (1 / σd ^ 2))) = σd ^ 2 := by
  rw [TauCeti.Probability.integral_id_expMeasure (div_pos zero_lt_one (sq_pos_of_pos hσd)),
    one_div, inv_inv]

/-- Truncated inverse moment of `expMeasure (1 / σd²)` over `(th₀, ∞)` for `0 < σd`, `0 < th₀`. -/
theorem setIntegral_inv_expMeasure_inv_sq_Ioi {σd th₀ : ℝ} (hσd : 0 < σd) (hth₀ : 0 < th₀) :
    (∫ u in Ioi th₀, u⁻¹ ∂(ProbabilityTheory.expMeasure (1 / σd ^ 2))) =
      (1 / σd ^ 2) * Real.expIntegralE1 (th₀ / σd ^ 2) := by
  have hsq : 0 < σd ^ 2 := sq_pos_of_pos hσd
  rw [(TauCeti.Probability.expMeasure_map_const_mul (r := 1) hsq).symm,
    setIntegral_map measurableSet_Ioi (f := fun u : ℝ ↦ u⁻¹)
      measurable_id.inv.aestronglyMeasurable (measurable_const_mul _).aemeasurable]
  have hpre : (fun x : ℝ ↦ σd ^ 2 * x) ⁻¹' Ioi th₀ = Ioi (th₀ / σd ^ 2) := by
    ext x; simp only [mem_preimage, mem_Ioi, div_lt_iff₀ hsq, mul_comm]
  rw [hpre, setIntegral_congr_fun (g := fun x : ℝ ↦ (1 / σd ^ 2) * x⁻¹) measurableSet_Ioi
      fun x _ ↦ by rw [mul_inv, one_div],
    integral_const_mul, setIntegral_inv_expMeasure_one_Ioi (div_pos hth₀ hsq)]

/-- Conditional inverse moment of `expMeasure (1 / σd²)` given `u > th₀`. -/
theorem cond_integral_inv_expMeasure_inv_sq_Ioi {σd th₀ : ℝ} (hσd : 0 < σd) (hth₀ : 0 < th₀) :
    (∫ u, u⁻¹ ∂(ProbabilityTheory.cond (ProbabilityTheory.expMeasure (1 / σd ^ 2)) (Ioi th₀))) =
      (Real.exp (th₀ / σd ^ 2) / σd ^ 2) * Real.expIntegralE1 (th₀ / σd ^ 2) := by
  rw [cond_eq_smul_restrict, integral_smul_measure,
    setIntegral_inv_expMeasure_inv_sq_Ioi hσd hth₀,
    TauCeti.Probability.measure_Ioi_expMeasure (div_pos zero_lt_one (sq_pos_of_pos hσd)) th₀,
    ite_eq_left_iff.mpr fun h ↦ absurd hth₀.le h, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_neg, neg_neg, smul_eq_mul,
    show 1 / σd ^ 2 * th₀ = th₀ / σd ^ 2 by ring]; ring

/-- Genuine-carrier counterexample at `σd = 1`, `th₀ = 1`: the conditional downlink inverse
moment differs from `(1 / σd²) * Real.expIntegralE1 (th₀ / σd²)`. -/
theorem cond_integral_inv_expMeasure_inv_sq_ne_unscaled :
    (∫ u, u⁻¹ ∂(ProbabilityTheory.cond (ProbabilityTheory.expMeasure (1 / (1 : ℝ) ^ 2))
      (Ioi 1))) ≠ (1 / (1 : ℝ) ^ 2) * Real.expIntegralE1 (1 / (1 : ℝ) ^ 2) := by
  simpa using cond_integral_inv_expMeasure_one_ne_expIntegralE1

/-! ### Truncated Channel-Inversion Power Control -/

/-- Above `th₁ ≤ ‖f‖²` (`0 < th₁`, `y ≠ 0`), `uplinkPowerAlloc` inverts the uplink channel to
yield received amplitude `√ρ`. -/
theorem uplinkPowerAlloc_channel_inversion {ρ α th₁ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {f : ℂ}
    (hth₁ : 0 < th₁) (hf : th₁ ≤ ‖f‖ ^ 2) (hy : y ≠ 0) :
    uplinkPowerAlloc ρ α th₁ y f * (((‖y‖ ^ (-α / 2) : ℝ) : ℂ) * f) = (Real.sqrt ρ : ℂ) := by
  rw [uplinkPowerAlloc_apply, ite_eq_left_iff.mpr fun h ↦ absurd hf h]
  have hyc : ((‖y‖ ^ (-α / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).ne'
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf; linarith
  exact div_mul_cancel₀ _ (mul_ne_zero hyc hf0)

/-- Pointwise squared magnitude of `uplinkPowerAlloc ρ α th₁ y f` for `0 ≤ ρ`, `0 < th₁`, and
`0 < ‖y‖`. -/
theorem norm_uplinkPowerAlloc_sq {ρ α th₁ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} {f : ℂ}
    (hρ : 0 ≤ ρ) (hth₁ : 0 < th₁) (hy : 0 < ‖y‖) :
    ‖uplinkPowerAlloc ρ α th₁ y f‖ ^ 2 =
      if th₁ ≤ ‖f‖ ^ 2 then ρ * ‖y‖ ^ α * (‖f‖ ^ 2)⁻¹ else 0 := by
  rw [uplinkPowerAlloc_apply]; split_ifs with hf
  · rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hρ]
    have hrpow : (‖y‖ ^ (-α / 2)) ^ 2 = (‖y‖ ^ α)⁻¹ := by
      rw [← Real.rpow_natCast (‖y‖ ^ (-α / 2)) 2, ← Real.rpow_mul hy.le,
        show -α / 2 * ((2 : ℕ) : ℝ) = -α by push_cast; ring, Real.rpow_neg hy.le]
    have hfnz : ‖f‖ ^ 2 ≠ 0 := by linarith
    rw [hrpow]; field_simp [hfnz, (Real.rpow_pos_of_pos hy α).ne']
  · simp

/-- Expected transmit power `E[‖uplinkPowerAlloc ρ α th₁ (Y ω) (F ω)‖²]` under independent
`annulusUniformMeasure r₀ R` placement and `expMeasure 1` squared fading gain. -/
theorem expected_uplinkPowerAlloc_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin 2)} {F : Ω → ℂ} {ρ α th₁ r₀ R : ℝ}
    (hY : Measurable Y) (hF : Measurable F) (hY_law : P.map Y = annulusUniformMeasure r₀ R)
    (hF_law : P.map (fun ω ↦ ‖F ω‖ ^ 2) = ProbabilityTheory.expMeasure 1)
    (hindep : ProbabilityTheory.IndepFun Y (fun ω ↦ ‖F ω‖ ^ 2) P)
    (hρ : 0 ≤ ρ) (hth₁ : 0 < th₁) (hr₀ : 0 < r₀) (hrR : r₀ < R) (hα : -2 < α) :
    (∫ ω, ‖uplinkPowerAlloc ρ α th₁ (Y ω) (F ω)‖ ^ 2 ∂P) =
      ρ * Real.expIntegralE1 th₁ * annularRadialMomentFormula r₀ R α := by
  have hae_Y : ∀ᵐ ω ∂P, Y ω ∈ annulus2D r₀ R :=
    ae_of_ae_map hY.aemeasurable (hY_law ▸ ae_mem_annulus2D r₀ R)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ρ * ‖y‖ ^ α
  let ψ : ℝ → ℝ := (Ici th₁).indicator fun u ↦ u⁻¹
  have hcongr : (fun ω ↦ ‖uplinkPowerAlloc ρ α th₁ (Y ω) (F ω)‖ ^ 2) =ᵐ[P]
      fun ω ↦ φ (Y ω) * ψ (‖F ω‖ ^ 2) := by
    filter_upwards [hae_Y] with ω hω
    rw [norm_uplinkPowerAlloc_sq hρ hth₁ (hr₀.trans_le (mem_annulus2D_iff.mp hω).1)]
    simp only [φ, ψ, indicator_apply, mem_Ici]; split_ifs <;> ring
  have hFsq : Measurable fun ω ↦ ‖F ω‖ ^ 2 := (continuous_norm.pow 2).measurable.comp hF
  have hφ_meas : Measurable φ := measurable_const.mul (continuous_norm.measurable.pow_const α)
  have hψ_meas : Measurable ψ := measurable_id.inv.indicator measurableSet_Ici
  rw [integral_congr_ae hcongr,
    hindep.integral_fun_comp_mul_comp hY.aemeasurable hFsq.aemeasurable
      hφ_meas.aestronglyMeasurable hψ_meas.aestronglyMeasurable,
    ← integral_map hY.aemeasurable hφ_meas.aestronglyMeasurable,
    ← integral_map hFsq.aemeasurable hψ_meas.aestronglyMeasurable, hY_law, hF_law]
  simp only [φ, ψ]
  rw [integral_const_mul, integral_rpow_norm_annulusUniformMeasure hr₀ hrR hα,
    integral_indicator measurableSet_Ici, setIntegral_inv_expMeasure_one_Ici hth₁]; ring

/-- Selecting `ρ = optimalPowerParam r₀ R α th₁ Pu` (`0 ≤ Pu`) achieves average transmit power
`Pu`. -/
theorem expected_uplinkPowerAlloc_sq_optimalPowerParam {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin 2)} {F : Ω → ℂ} {α th₁ r₀ R Pu : ℝ}
    (hY : Measurable Y) (hF : Measurable F) (hY_law : P.map Y = annulusUniformMeasure r₀ R)
    (hF_law : P.map (fun ω ↦ ‖F ω‖ ^ 2) = ProbabilityTheory.expMeasure 1)
    (hindep : ProbabilityTheory.IndepFun Y (fun ω ↦ ‖F ω‖ ^ 2) P)
    (hPu : 0 ≤ Pu) (hth₁ : 0 < th₁) (hr₀ : 0 < r₀) (hrR : r₀ < R) (hα : -2 < α) :
    (∫ ω, ‖uplinkPowerAlloc (optimalPowerParam r₀ R α th₁ Pu) α th₁ (Y ω) (F ω)‖ ^ 2 ∂P) =
      Pu := by
  have hE1_pos : 0 < Real.expIntegralE1 th₁ := Real.expIntegralE1_pos hth₁
  have hdiff_sq : 0 < R ^ 2 - r₀ ^ 2 := by nlinarith
  have hdiff_rpow : 0 < R ^ (α + 2) - r₀ ^ (α + 2) :=
    sub_pos.mpr (Real.rpow_lt_rpow hr₀.le hrR (by linarith))
  have h2α : 0 < 2 + α := by linarith
  have hρ : 0 ≤ optimalPowerParam r₀ R α th₁ Pu := optimalPowerParam_def r₀ R α th₁ Pu ▸
    mul_nonneg (div_nonneg (mul_pos h2α hdiff_sq).le
      (mul_pos (mul_pos zero_lt_two hE1_pos) hdiff_rpow).le) hPu
  rw [expected_uplinkPowerAlloc_sq hY hF hY_law hF_law hindep hρ hth₁ hr₀ hrR hα,
    optimalPowerParam_def, annularRadialMomentFormula_apply]
  field_simp [h2α.ne', hdiff_sq.ne', hE1_pos.ne', hdiff_rpow.ne']

/-! ### Campbell's Theorem Shot-Noise Integrals on `IsPoissonRandomMeasure` -/

private lemma integrableOn_norm_rpow_exterior {c α : ℝ} (hc : 0 < c) (hα : 2 < α) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ (-α))
      {z : EuclideanSpace ℝ (Fin 2) | c ≤ ‖z‖} volume := by
  rw [← integrable_indicator_iff (isClosed_le continuous_const continuous_norm).measurableSet,
    MeasureTheory.integrable_polar_euclideanFinTwo_iff]
  have hind : Integrable ((Ici c).indicator fun u : ℝ ↦ u ^ (1 - α)) volume := by
    rw [integrable_indicator_iff measurableSet_Ici, ← integrableOn_congr_set_ae Ioi_ae_eq_Ici]
    exact integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α < -1) hc
  have hprod : IntegrableOn
      (fun p : ℝ × ℝ ↦ (Ici c).indicator (fun r : ℝ ↦ r ^ (1 - α)) p.1 * (1 : ℝ))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hind.integrableOn (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  refine hprod.congr_fun (fun p hp ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
  simp only [indicator_apply, mem_ofPred, mem_Ici, norm_polarVec2D_of_nonneg (le_of_lt hp.1),
    smul_eq_mul, mul_one]
  split_ifs
  · rw [show (1 - α : ℝ) = 1 + -α by ring, Real.rpow_add hp.1, Real.rpow_one]
  · simp

private lemma setIntegral_norm_rpow_exterior {c α : ℝ} (hc : 0 < c) (hα : 2 < α) :
    (∫ z in {z : EuclideanSpace ℝ (Fin 2) | c ≤ ‖z‖}, ‖z‖ ^ (-α)) =
      2 * Real.pi / ((α - 2) * c ^ (α - 2)) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {z | c ≤ ‖z‖}
  have hs : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hint : Integrable (S.indicator fun z ↦ ‖z‖ ^ (-α)) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_norm_rpow_exterior hc hα)
  rw [← integral_indicator hs, MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi hint]
  have hpolar : ∀ r ∈ Ioi (0 : ℝ),
      r • (∫ θ in (0 : ℝ)..(2 * Real.pi), (S.indicator fun z ↦ ‖z‖ ^ (-α)) (polarVec2D r θ)) =
        (Ici c).indicator (fun u : ℝ ↦ 2 * Real.pi * u ^ (1 - α)) r := fun r hr ↦ by
    have hconst : ∀ θ : ℝ, (S.indicator fun z ↦ ‖z‖ ^ (-α)) (polarVec2D r θ) =
        if c ≤ r then r ^ (-α) else 0 :=
      fun _ ↦ by simp [S, indicator_apply, norm_polarVec2D_of_nonneg hr.le]
    simp_rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, indicator_apply,
      mem_Ici]
    split_ifs
    · rw [show (1 - α : ℝ) = 1 + -α by ring, Real.rpow_add hr, Real.rpow_one]; ring
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpolar, ← integral_indicator measurableSet_Ioi]
  have hind_eq : (Ioi (0 : ℝ)).indicator
      ((Ici c).indicator fun u : ℝ ↦ 2 * Real.pi * u ^ (1 - α)) =
      (Ici c).indicator fun u : ℝ ↦ 2 * Real.pi * u ^ (1 - α) := by
    ext r; by_cases hcr : c ≤ r <;> simp [indicator_apply, hcr, hc.trans_le]
  rw [hind_eq, integral_indicator measurableSet_Ici, ← setIntegral_congr_set Ioi_ae_eq_Ici,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : 1 - α < -1) hc,
    show 1 - α + 1 = -(α - 2) by ring, Real.rpow_neg hc.le]
  have hden : α - 2 ≠ 0 := by linarith
  field_simp [hden, (Real.rpow_pos_of_pos hc (α - 2)).ne']

/-- Campbell's theorem evaluation of the expected downlink shot-noise interference power at
reference device `y₀` generated by a Poisson point process `Φp` with intensity `lamP`. -/
theorem campbell_downlink_interference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φp : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lamP Pd σd r₀ α : ℝ}
    (y₀ : EuclideanSpace ℝ (Fin 2)) (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hα : 2 < α)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φp (ENNReal.ofReal lamP •
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict {x | r₀ ≤ ‖x + y₀‖})) :
    (∫ ω, (∫ x, Pd * σd ^ 2 * ‖x + y₀‖ ^ (-α) ∂Φp ω) ∂P) =
      Pd * (2 * Real.pi * lamP * σd ^ 2 / ((α - 2) * r₀ ^ (α - 2))) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Pd * σd ^ 2 * ‖x + y₀‖ ^ (-α)
  have hg_meas : Measurable g :=
    measurable_const.mul ((continuous_id.add continuous_const).norm.measurable.pow_const (-α))
  have hs0 : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | r₀ ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hs_shift : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | r₀ ≤ ‖x + y₀‖} :=
    hs0.preimage (continuous_id.add continuous_const).measurable
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    {z : EuclideanSpace ℝ (Fin 2) | r₀ ≤ ‖z‖}.indicator fun z ↦ Pd * σd ^ 2 * ‖z‖ ^ (-α)
  have hf0_int : Integrable f0 volume := (integrable_indicator_iff hs0).mpr
    ((integrableOn_norm_rpow_exterior hr₀ hα).const_mul (Pd * σd ^ 2))
  have hmp := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2))) y₀
  have hemb := (Homeomorph.addRight y₀).measurableEmbedding
  have heq : {x : EuclideanSpace ℝ (Fin 2) | r₀ ≤ ‖x + y₀‖}.indicator g = fun x ↦ f0 (x + y₀) :=
    by ext x; simp [f0, g, indicator_apply]
  have hg_vol_int : IntegrableOn g {x : EuclideanSpace ℝ (Fin 2) | r₀ ≤ ‖x + y₀‖} volume := by
    rw [← integrable_indicator_iff hs_shift, heq]
    exact (hmp.integrable_comp_emb hemb).mpr hf0_int
  rw [hΦ.integral_integral_eq hg_meas (hg_vol_int.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, ENNReal.toReal_ofReal hlamP, smul_eq_mul,
    ← integral_indicator hs_shift, heq, hmp.integral_comp hemb,
    show (∫ z, f0 z) = ∫ z in {z : EuclideanSpace ℝ (Fin 2) | r₀ ≤ ‖z‖},
      Pd * σd ^ 2 * ‖z‖ ^ (-α) from integral_indicator hs0,
    integral_const_mul, setIntegral_norm_rpow_exterior hr₀ hα]; ring

/-- Dividing expected downlink interference power by `Pd > 0` and adding `σn² / Pd` recovers
`downlinkBeta lamP σd α r₀ σn Pd`. -/
theorem downlinkBeta_eq_campbell_plus_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φp : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lamP Pd σd r₀ α σn : ℝ}
    (y₀ : EuclideanSpace ℝ (Fin 2)) (hlamP : 0 ≤ lamP) (hPd : 0 < Pd) (hr₀ : 0 < r₀) (hα : 2 < α)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φp (ENNReal.ofReal lamP •
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict {x | r₀ ≤ ‖x + y₀‖})) :
    (∫ ω, (∫ x, Pd * σd ^ 2 * ‖x + y₀‖ ^ (-α) ∂Φp ω) ∂P) / Pd + σn ^ 2 / Pd =
      downlinkBeta lamP σd α r₀ σn Pd := by
  rw [campbell_downlink_interference y₀ hlamP hr₀ hα hΦ,
    mul_div_cancel_left₀ _ hPd.ne', downlinkBeta_apply]

/-- Expected per-device uplink path-loss ratio from an interfering cluster at `x` to the
reference server at the origin under the protective guard zone `r₀ ≤ ‖x + y‖`. -/
noncomputable def uplinkClusterSpatialFactor (r₀ R α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y, (if r₀ ≤ ‖x + y‖ then ‖x + y‖ ^ (-α) / ‖y‖ ^ (-α) else 0) ∂(annulusUniformMeasure r₀ R)

theorem uplinkClusterSpatialFactor_def (r₀ R α : ℝ) :
    uplinkClusterSpatialFactor r₀ R α = fun x ↦
      ∫ y, (if r₀ ≤ ‖x + y‖ then ‖x + y‖ ^ (-α) / ‖y‖ ^ (-α) else 0)
        ∂(annulusUniformMeasure r₀ R) := by rfl

@[simp]
theorem uplinkClusterSpatialFactor_apply (r₀ R α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    uplinkClusterSpatialFactor r₀ R α x =
      ∫ y, (if r₀ ≤ ‖x + y‖ then ‖x + y‖ ^ (-α) / ‖y‖ ^ (-α) else 0)
        ∂(annulusUniformMeasure r₀ R) := by rfl

/-- Repaired MCP-H uplink inter-cluster interference-plus-noise constant `Ψ`. -/
noncomputable def uplinkInterferencePsi (M : ℕ) (ρ lamP th₁ r₀ R α σn : ℝ) : ℝ :=
  ρ * (M : ℝ) * lamP * Real.expIntegralE1 th₁ *
    (∫ x in {x | 2 * r₀ ≤ ‖x‖}, uplinkClusterSpatialFactor r₀ R α x) + σn ^ 2

theorem uplinkInterferencePsi_def (M : ℕ) (ρ lamP th₁ r₀ R α σn : ℝ) :
    uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn =
      ρ * (M : ℝ) * lamP * Real.expIntegralE1 th₁ *
        (∫ x in {x | 2 * r₀ ≤ ‖x‖}, uplinkClusterSpatialFactor r₀ R α x) + σn ^ 2 := by rfl

@[simp]
theorem uplinkInterferencePsi_apply (M : ℕ) (ρ lamP th₁ r₀ R α σn : ℝ) :
    uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn =
      ρ * (M : ℝ) * lamP * Real.expIntegralE1 th₁ *
        (∫ x in {x | 2 * r₀ ≤ ‖x‖}, uplinkClusterSpatialFactor r₀ R α x) + σn ^ 2 := by rfl

private lemma measurable_uplinkClusterSpatialFactor {r₀ R α : ℝ} (hr₀ : 0 ≤ r₀) (hrR : r₀ < R) :
    Measurable (uplinkClusterSpatialFactor r₀ R α) := by
  have := isProbabilityMeasure_annulusUniformMeasure hr₀ hrR
  refine (Measurable.ite
    (measurableSet_le measurable_const (continuous_fst.add continuous_snd).norm.measurable)
    (((continuous_fst.add continuous_snd).norm.measurable.pow_const (-α)).div
      (continuous_snd.norm.measurable.pow_const (-α)))
    measurable_const).stronglyMeasurable.integral_prod_right'.measurable

private lemma uplinkClusterSpatialFactor_le_of_bound {r₀ R α B : ℝ}
    (hr₀ : 0 ≤ r₀) (hrR : r₀ < R) (hB : 0 ≤ B) (x : EuclideanSpace ℝ (Fin 2))
    (hbound : ∀ y ∈ annulus2D r₀ R, r₀ ≤ ‖x + y‖ → ‖x + y‖ ^ (-α) / ‖y‖ ^ (-α) ≤ B) :
    uplinkClusterSpatialFactor r₀ R α x ≤ B := by
  have := isProbabilityMeasure_annulusUniformMeasure hr₀ hrR
  rw [uplinkClusterSpatialFactor_apply]
  let Kx : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    if r₀ ≤ ‖x + y‖ then ‖x + y‖ ^ (-α) / ‖y‖ ^ (-α) else 0
  have hKx_meas : Measurable Kx := Measurable.ite
    (measurableSet_le measurable_const (continuous_const.add continuous_id).norm.measurable)
    (((continuous_const.add continuous_id).norm.measurable.pow_const (-α)).div
      (continuous_id.norm.measurable.pow_const (-α))) measurable_const
  have hKx_le : ∀ᵐ y ∂(annulusUniformMeasure r₀ R), Kx y ≤ B := by
    filter_upwards [ae_mem_annulus2D r₀ R] with y hy
    simp only [Kx]; split_ifs with hxy; exacts [hbound y hy hxy, hB]
  have hKx_int : Integrable Kx (annulusUniformMeasure r₀ R) := by
    refine (integrable_const B).mono' hKx_meas.aestronglyMeasurable ?_
    filter_upwards [hKx_le] with y hy
    have h0 : 0 ≤ Kx y := by
      simp only [Kx]; split_ifs; exacts [div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _), le_rfl]
    rwa [Real.norm_of_nonneg h0]
  exact (integral_mono_ae hKx_int (integrable_const B) hKx_le).trans_eq
    (by simp [integral_const, probReal_univ])

/-- Pointwise nonnegativity of `uplinkClusterSpatialFactor r₀ R α x`. -/
theorem uplinkClusterSpatialFactor_nonneg (r₀ R α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uplinkClusterSpatialFactor r₀ R α x := by
  rw [uplinkClusterSpatialFactor_apply]; refine integral_nonneg fun y ↦ ?_
  split_ifs; exacts [div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _), le_rfl]

/-- Lebesgue integrability of `uplinkClusterSpatialFactor r₀ R α` over `{x ∈ ℝ² | 2 * r₀ ≤ ‖x‖}`
for all `0 < r₀ < R` and `2 < α`. -/
theorem integrableOn_uplinkClusterSpatialFactor {r₀ R α : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hα : 2 < α) :
    IntegrableOn (uplinkClusterSpatialFactor r₀ R α)
      {x : EuclideanSpace ℝ (Fin 2) | 2 * r₀ ≤ ‖x‖} volume := by
  have hmeas := measurable_uplinkClusterSpatialFactor (α := α) hr₀.le hrR
  have hRpos : 0 < R := hr₀.trans hrR
  have hy_bound : ∀ {y : EuclideanSpace ℝ (Fin 2)}, y ∈ annulus2D r₀ R →
      (‖y‖ ^ (-α))⁻¹ ≤ R ^ α := fun {y} hy ↦ by
    rcases mem_annulus2D_iff.mp hy with ⟨hy1, hy2⟩
    have hypos : 0 < ‖y‖ := hr₀.trans_le hy1
    rw [Real.rpow_neg hypos.le, inv_inv]; exact Real.rpow_le_rpow hypos.le hy2 (by linarith)
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 2 * r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 2 * R < ‖x‖}
  have hunion : {x : EuclideanSpace ℝ (Fin 2) | 2 * r₀ ≤ ‖x‖} = S₁ ∪ S₂ := by
    ext x; simp only [S₁, S₂, mem_ofPred, mem_union]
    exact ⟨fun h ↦ (le_or_gt ‖x‖ (2 * R)).imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
  rw [hunion]; refine IntegrableOn.union ?_ ?_
  · have hS₁_lt : volume S₁ < ⊤ := lt_of_le_of_lt (measure_mono fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2)
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R)).measure_lt_top
    have hB₁_nn : 0 ≤ r₀ ^ (-α) * R ^ α :=
      mul_nonneg (Real.rpow_nonneg hr₀.le _) (Real.rpow_nonneg hRpos.le _)
    refine (integrableOn_const (C := r₀ ^ (-α) * R ^ α) (hs := hS₁_lt.ne)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet] with x _
    rw [Real.norm_of_nonneg (uplinkClusterSpatialFactor_nonneg r₀ R α x)]
    refine uplinkClusterSpatialFactor_le_of_bound hr₀.le hrR hB₁_nn x fun y hy hxy ↦ ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr₀ hxy (by linarith : -α ≤ 0)) (hy_bound hy)
      (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg hr₀.le _)
  · have hext : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (2 ^ α * R ^ α) * ‖x‖ ^ (-α)) S₂ volume :=
      IntegrableOn.mono_set
        ((integrableOn_norm_rpow_exterior (by linarith : 0 < 2 * R) hα).const_mul
          (2 ^ α * R ^ α)) fun _ hx ↦ show 2 * R ≤ _ from le_of_lt hx
    refine hext.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet]
      with x (hx : 2 * R < ‖x‖)
    rw [Real.norm_of_nonneg (uplinkClusterSpatialFactor_nonneg r₀ R α x)]
    have hxpos : 0 < ‖x‖ := by linarith
    have hB₂_nn : 0 ≤ (2 ^ α * R ^ α) * ‖x‖ ^ (-α) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hRpos.le _))
        (Real.rpow_nonneg hxpos.le _)
    refine uplinkClusterSpatialFactor_le_of_bound hr₀.le hrR hB₂_nn x fun y hy _ ↦ ?_
    have hhalf : ‖x‖ / 2 ≤ ‖x + y‖ := by
      have htri : ‖x‖ - ‖y‖ ≤ ‖x + y‖ := by simpa [sub_neg_eq_add] using norm_sub_norm_le x (-y)
      linarith [(mem_annulus2D_iff.mp hy).2]
    have h1 : ‖x + y‖ ^ (-α) ≤ 2 ^ α * ‖x‖ ^ (-α) := by
      have hle := Real.rpow_le_rpow_of_nonpos (half_pos hxpos) hhalf (by linarith : -α ≤ 0)
      rwa [Real.div_rpow hxpos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm] at hle
    rw [div_eq_mul_inv]
    exact (mul_le_mul h1 (hy_bound hy) (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hxpos.le _))).trans_eq
      (by ring)

/-- Nonnegativity of `uplinkInterferencePsi` when `0 ≤ ρ`, `0 ≤ lamP`, and `0 < th₁`. -/
theorem uplinkInterferencePsi_nonneg (M : ℕ) {ρ lamP th₁ r₀ R α : ℝ} (σn : ℝ)
    (hρ : 0 ≤ ρ) (hlamP : 0 ≤ lamP) (hth₁ : 0 < th₁) :
    0 ≤ uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn := by
  rw [uplinkInterferencePsi_apply]
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hρ (Nat.cast_nonneg M)) hlamP)
    (Real.expIntegralE1_pos hth₁).le)
    (integral_nonneg fun x ↦ uplinkClusterSpatialFactor_nonneg r₀ R α x)) (sq_nonneg σn)

/-- Campbell's theorem evaluation of the expected MCP-H uplink inter-cluster interference plus
receiver AWGN variance on `IsPoissonRandomMeasure`. -/
theorem campbell_uplink_interference_add_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φp : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (M : ℕ) {ρ lamP th₁ r₀ R α σn : ℝ}
    (hlamP : 0 ≤ lamP) (hr₀ : 0 < r₀) (hrR : r₀ < R) (hα : 2 < α)
    (hΦ : TauCeti.Probability.IsPoissonRandomMeasure P Φp (ENNReal.ofReal lamP •
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict {x | 2 * r₀ ≤ ‖x‖})) :
    (∫ ω, (ρ * (M : ℝ) * Real.expIntegralE1 th₁ *
        ∫ x, uplinkClusterSpatialFactor r₀ R α x ∂Φp ω) ∂P) + σn ^ 2 =
      uplinkInterferencePsi M ρ lamP th₁ r₀ R α σn := by
  have hmeas := measurable_uplinkClusterSpatialFactor (α := α) hr₀.le hrR
  have hint_Λ := (integrableOn_uplinkClusterSpatialFactor hr₀ hrR hα).smul_measure
    (c := ENNReal.ofReal lamP) ENNReal.ofReal_ne_top
  rw [integral_const_mul, hΦ.integral_integral_eq hmeas hint_Λ, integral_smul_measure,
    ENNReal.toReal_ofReal hlamP, smul_eq_mul, uplinkInterferencePsi_apply]; ring

/-- Polar cosine-law expansion of `‖polarVec2D x θ - polarVec2D y 0‖²` for `y ≠ 0`. -/
theorem norm_polarVec2D_sub_sq {x θ y : ℝ} (hy : y ≠ 0) :
    ‖polarVec2D x θ - polarVec2D y 0‖ ^ 2 =
      y ^ 2 * (1 + x ^ 2 / y ^ 2 - 2 * (x / y) * Real.cos θ) := by
  rw [norm_sub_sq_real, norm_polarVec2D, norm_polarVec2D, sq_abs, sq_abs,
    inner_polarVec2D, sub_zero]; field_simp [hy]; ring

/-- Genuine-carrier non-integrability of the unrestricted polar uplink interference integrand
when `0 < r₀`, `2 * r₀ < R`, and `2 ≤ α`, due to the singularity along `x = y ∈ (2 * r₀, R)`
and `θ = 0` when the reference-server guard zone is omitted. -/
theorem not_integrableOn_unrestricted_uplink_polar {r₀ R α : ℝ}
    (hr₀ : 0 < r₀) (hR : 2 * r₀ < R) (hα : 2 ≤ α) :
    ¬ IntegrableOn (fun p : ℝ × ℝ × ℝ ↦
      p.2.2 * (1 + p.1 ^ 2 / p.2.2 ^ 2 - 2 * (p.1 / p.2.2) * Real.cos p.2.1) ^ (-α / 2) * p.1)
      (Ici (2 * r₀) ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc r₀ R) volume := by
  intro hInt
  have h2r₀ : 0 < 2 * r₀ := by linarith
  have hRpos : 0 < R := hr₀.trans (by linarith)
  let C₁ : ℝ := 1 / (2 * r₀) ^ 2 + R / (2 * r₀)
  have hC₁_pos : 0 < C₁ := add_pos (div_pos zero_lt_one (sq_pos_of_pos h2r₀)) (div_pos hRpos h2r₀)
  let δ : ℝ := min ((R - 2 * r₀) / 2) (1 / (1 + C₁))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos zero_lt_one (by linarith))
  have hδ_lt_one : δ < 1 :=
    lt_of_le_of_lt (min_le_right _ _) ((div_lt_one (by linarith)).mpr (by linarith))
  have hδ_room : 2 * r₀ + 2 * δ ≤ R := by linarith [min_le_left ((R - 2 * r₀) / 2) (1 / (1 + C₁))]
  let py : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.2
  let pθ : ℝ × ℝ × ℝ → ℝ := fun p ↦ p.2.1
  let W : Set (ℝ × ℝ × ℝ) := {p | 2 * r₀ < p.2.2 ∧ p.2.2 < 2 * r₀ + δ ∧ p.2.2 < p.1 ∧
    p.1 < p.2.2 + δ ∧ 0 < p.2.1 ∧ p.2.1 < p.1 - p.2.2}
  have hpy : Continuous py := continuous_snd.comp continuous_snd
  have hpθ : Continuous pθ := continuous_fst.comp continuous_snd
  have hW_meas : MeasurableSet W := ((isOpen_lt continuous_const hpy).inter <|
    (isOpen_lt hpy continuous_const).inter <| (isOpen_lt hpy continuous_fst).inter <|
    (isOpen_lt continuous_fst (hpy.add continuous_const)).inter <|
    (isOpen_lt continuous_const hpθ).inter <|
      isOpen_lt hpθ (continuous_fst.sub hpy)).measurableSet
  have hW_sub : W ⊆ Ici (2 * r₀) ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc r₀ R := by
    intro p ⟨hy1, hy2, hx1, hx2, hθ1, hθ2⟩; simp only [mem_prod, mem_Ici, mem_Icc]
    exact ⟨by linarith, ⟨by linarith, by linarith [Real.two_le_pi]⟩, ⟨by linarith, by linarith⟩⟩
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦
    p.2.2 * (1 + p.1 ^ 2 / p.2.2 ^ 2 - 2 * (p.1 / p.2.2) * Real.cos p.2.1) ^ (-α / 2) * p.1
  have hIntW : Integrable (W.indicator F) volume :=
    (integrable_indicator_iff hW_meas).mpr (hInt.mono_set hW_sub)
  let c₀ : ℝ := 4 * r₀ ^ 2 / C₁
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos (by norm_num) (sq_pos_of_pos hr₀)) hC₁_pos
  let h : ℝ × ℝ × ℝ → ℝ≥0∞ := W.indicator fun p ↦ ENNReal.ofReal (c₀ * ((p.1 - p.2.2) ^ 2)⁻¹)
  have hh_meas : Measurable h := Measurable.indicator (ENNReal.measurable_ofReal.comp
    (measurable_const.mul (((continuous_fst.sub hpy).pow 2).measurable.inv))) hW_meas
  have hh_le : ∀ p : ℝ × ℝ × ℝ, h p ≤ ‖W.indicator F p‖ₑ := fun p ↦ by
    by_cases hp : p ∈ W
    · simp only [h, indicator_of_mem hp]
      rcases hp with ⟨hy1, hy2, hx1, hx2, hθ1, hθ2⟩
      have hy_pos : 0 < p.2.2 := by linarith
      have hx_pos : 0 < p.1 := by linarith
      have hu_pos : 0 < p.1 - p.2.2 := sub_pos.mpr hx1
      have hu_lt_δ : p.1 - p.2.2 < δ := by linarith
      have hcos_id : 1 - Real.cos p.2.1 = 2 * Real.sin (p.2.1 / 2) ^ 2 := by
        have h2 := Real.cos_two_mul' (p.2.1 / 2)
        rw [show 2 * (p.2.1 / 2) = p.2.1 by ring, Real.cos_sq' (p.2.1 / 2)] at h2; linarith
      have h1_sub_cos_pos : 0 < 1 - Real.cos p.2.1 := hcos_id ▸ mul_pos zero_lt_two
        (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hθ1)
          (by linarith [Real.two_le_pi])))
      have h1_sub_cos_le : 1 - Real.cos p.2.1 ≤ p.2.1 ^ 2 / 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := p.2.1 / 2)) 2
        rw [sq_abs, sq_abs] at hsq; linarith [hcos_id]
      let Q : ℝ := 1 + p.1 ^ 2 / p.2.2 ^ 2 - 2 * (p.1 / p.2.2) * Real.cos p.2.1
      have hQ_eq : Q = (p.1 - p.2.2) ^ 2 / p.2.2 ^ 2 +
          2 * (p.1 / p.2.2) * (1 - Real.cos p.2.1) := by
        simp only [Q]; field_simp [hy_pos.ne']; ring
      have hQ_pos : 0 < Q := hQ_eq ▸ add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _)
        (sq_nonneg _)) (mul_pos (mul_pos zero_lt_two (div_pos hx_pos hy_pos)) h1_sub_cos_pos)
      have hQ_le : Q ≤ C₁ * (p.1 - p.2.2) ^ 2 := by
        rw [hQ_eq]
        have hterm1 : (p.1 - p.2.2) ^ 2 / p.2.2 ^ 2 ≤ (1 / (2 * r₀) ^ 2) * (p.1 - p.2.2) ^ 2 := by
          rw [div_eq_mul_inv, one_div, mul_comm ((p.1 - p.2.2) ^ 2)]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (sq_pos_of_pos h2r₀) (pow_le_pow_left₀ h2r₀.le hy1.le 2)) (sq_nonneg _)
        have hxy : p.1 / p.2.2 ≤ R / (2 * r₀) :=
          (div_le_div_of_nonneg_right (by linarith : p.1 ≤ R) hy_pos.le).trans
            (div_le_div_of_nonneg_left hRpos.le h2r₀ hy1.le)
        have hterm2 : 2 * (p.1 / p.2.2) * (1 - Real.cos p.2.1) ≤
            (R / (2 * r₀)) * (p.1 - p.2.2) ^ 2 :=
          (mul_le_mul (by linarith) h1_sub_cos_le h1_sub_cos_pos.le
            (by linarith [(div_pos hRpos h2r₀).le])).trans <|
            (show 2 * (R / (2 * r₀)) * (p.2.1 ^ 2 / 2) = (R / (2 * r₀)) * p.2.1 ^ 2 by ring) ▸
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ1.le hθ2.le 2) (div_pos hRpos h2r₀).le
        exact (add_le_add hterm1 hterm2).trans_eq (by simp only [C₁]; ring)
      have hQ_le_one : Q ≤ 1 := by
        have hu_sq : (p.1 - p.2.2) ^ 2 ≤ 1 / (1 + C₁) :=
          (by nlinarith [hu_lt_δ.trans hδ_lt_one] : (p.1 - p.2.2) ^ 2 ≤ p.1 - p.2.2).trans
            (hu_lt_δ.le.trans (min_le_right _ _))
        exact hQ_le.trans ((mul_le_mul_of_nonneg_left hu_sq hC₁_pos.le).trans
          (by rw [mul_one_div, div_le_one (by linarith)]; linarith))
      have hQ_rpow_ge : (C₁ * (p.1 - p.2.2) ^ 2)⁻¹ ≤ Q ^ (-α / 2) := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge hQ_pos hQ_le_one (by linarith : -α / 2 ≤ -1)
        rw [Real.rpow_neg_one] at h1; exact (inv_anti₀ hQ_pos hQ_le).trans h1
      have hinv_pos : 0 < (C₁ * (p.1 - p.2.2) ^ 2)⁻¹ :=
        inv_pos.mpr (mul_pos hC₁_pos (sq_pos_of_pos hu_pos))
      have hF_ge : c₀ * ((p.1 - p.2.2) ^ 2)⁻¹ ≤ F p :=
        (show c₀ * ((p.1 - p.2.2) ^ 2)⁻¹ = 4 * r₀ ^ 2 * (C₁ * (p.1 - p.2.2) ^ 2)⁻¹ by
          simp only [c₀, mul_inv]; ring) ▸
          (mul_le_mul (by nlinarith) hQ_rpow_ge hinv_pos.le (mul_pos hy_pos hx_pos).le).trans_eq
            (by simp only [F, Q]; ring)
      rw [← ofReal_norm, Real.norm_of_nonneg
        ((mul_pos hc₀_pos (inv_pos.mpr (sq_pos_of_pos hu_pos))).le.trans hF_ge)]
      exact ENNReal.ofReal_le_ofReal hF_ge
    · simp [h, hp]
  have hfin : (∫⁻ p, h p) < ⊤ := lt_of_le_of_lt (lintegral_mono hh_le) hIntW.2
  have htonelli : (∫⁻ p : ℝ × ℝ × ℝ, h p) = ∫⁻ y : ℝ, ∫⁻ x : ℝ, ∫⁻ θ : ℝ, h (x, (θ, y)) := by
    have hq_meas : Measurable (fun q : ℝ × ℝ ↦ ∫⁻ x : ℝ, h (x, q)) := hh_meas.lintegral_prod_left'
    rw [Measure.volume_eq_prod, lintegral_prod_symm h hh_meas.aemeasurable,
      Measure.volume_eq_prod, lintegral_prod_symm _ hq_meas.aemeasurable]
    exact lintegral_congr fun y ↦ lintegral_lintegral_swap
      (hh_meas.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).aemeasurable
  have hinner_θ : ∀ y ∈ Ioo (2 * r₀) (2 * r₀ + δ), ∀ x ∈ Ioo y (y + δ),
      (∫⁻ θ : ℝ, h (x, (θ, y))) = ENNReal.ofReal (c₀ * (x - y)⁻¹) := fun y hy x hx ↦ by
    have heq : (fun θ : ℝ ↦ h (x, (θ, y))) =
        (Ioo 0 (x - y)).indicator fun _ ↦ ENNReal.ofReal (c₀ * ((x - y) ^ 2)⁻¹) := by
      ext θ; simp [h, W, indicator_apply, hy.1, hy.2, hx.1, hx.2]
    rw [heq, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul (mul_nonneg hc₀_pos.le (inv_nonneg.mpr (sq_nonneg _)))]
    congr 1; field_simp [(sub_pos.mpr hx.1).ne']
  have hinner_x : ∀ y ∈ Ioo (2 * r₀) (2 * r₀ + δ),
      (∫⁻ x : ℝ, ∫⁻ θ : ℝ, h (x, (θ, y))) = ⊤ := fun y hy ↦ by
    by_contra hne_top
    have hlt : (∫⁻ x in Ioo y (y + δ), ENNReal.ofReal (c₀ * (x - y)⁻¹)) < ⊤ :=
      ((setLIntegral_congr_fun measurableSet_Ioo (hinner_θ y hy)).symm.le.trans
        (setLIntegral_le_lintegral _ _)).trans_lt (lt_top_iff_ne_top.mpr hne_top)
    have hint_x : IntegrableOn (fun x : ℝ ↦ c₀ * (x - y)⁻¹) (Ioo y (y + δ)) volume := by
      refine ⟨(((measurable_id.sub measurable_const).inv).const_mul c₀).aestronglyMeasurable,
        lt_of_le_of_lt (lintegral_mono_ae ?_) hlt⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (inv_nonneg.mpr (sub_pos.mpr hx.1).le))]
    have hind_u : Integrable (fun u : ℝ ↦
        ((Ioo y (y + δ)).indicator fun x : ℝ ↦ c₀ * (x - y)⁻¹) (u + y)) volume :=
      ((measurePreserving_add_right volume y).integrable_comp_emb
        (Homeomorph.addRight y).measurableEmbedding).mpr
        ((integrable_indicator_iff measurableSet_Ioo).mpr hint_x)
    have heq_u : (fun u : ℝ ↦
        ((Ioo y (y + δ)).indicator fun x : ℝ ↦ c₀ * (x - y)⁻¹) (u + y)) =
        (Ioo 0 δ).indicator fun u : ℝ ↦ c₀ * u⁻¹ := by
      ext u; by_cases hu : u ∈ Ioo 0 δ
      · simp [hu, show u + y ∈ Ioo y (y + δ) from ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      · simp [hu, show u + y ∉ Ioo y (y + δ) from
          fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩]
    rw [heq_u, integrable_indicator_iff measurableSet_Ioo] at hind_u
    have hinv_Ioo : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioo 0 δ) volume := by
      change Integrable (fun u : ℝ ↦ u⁻¹) (volume.restrict (Ioo 0 δ))
      simpa [hc₀_pos.ne'] using hind_u.const_mul c₀⁻¹
    exact ((intervalIntegrable_inv_iff.mp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_pos.le).mpr hinv_Ioo)).resolve_left
      hδ_pos.ne) left_mem_uIcc
  have htop : (∫⁻ p : ℝ × ℝ × ℝ, h p) = ⊤ := by
    rw [htonelli, eq_top_iff]
    calc (⊤ : ℝ≥0∞) = ⊤ * ENNReal.ofReal δ :=
          (ENNReal.top_mul (ENNReal.ofReal_pos.mpr hδ_pos).ne').symm
      _ = ∫⁻ _ in Ioo (2 * r₀) (2 * r₀ + δ), (⊤ : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left]
      _ = ∫⁻ y in Ioo (2 * r₀) (2 * r₀ + δ), ∫⁻ x : ℝ, ∫⁻ θ : ℝ, h (x, (θ, y)) :=
          (setLIntegral_congr_fun measurableSet_Ioo hinner_x).symm
      _ ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ, ∫⁻ θ : ℝ, h (x, (θ, y)) := setLIntegral_le_lintegral _ _
  rw [htop] at hfin; exact lt_irrefl ⊤ hfin

end Papers.arxiv_2211_16162
