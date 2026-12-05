module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Prodromos Vasileios
   Mekikis, Sotiris A Tegos, Panagiotis D Diamantoulakis, Christos K Liaskos, George K
   Karagiannidis, "Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection",
   arXiv:2208.06016 (v1), https://arxiv.org/abs/2208.06016. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.VonMises.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Channel Model and Spatial Geometry for UAV-Mounted RIS IoT Networks

This module formalizes the system channel model and spatial disk geometry from Sections II and
III-A of Tyrovolas et al., *"Energy-Aware Design of UAV-mounted RIS Networks for IoT Data
Collection"* (`arXiv:2208.06016v1`).

## Main declarations

Under `namespace Papers.arxiv_2208_06016`:

* **Spatial disk geometry**: `sensorUavDist`, `cdf_sensorUavDist` (with lower/upper boundary
  lemmas), `invSqDistPDF`, `map_invSq_sensorUavDist`, and `integral_invSqDistPDF_paperTypo_ne_one`
  on the canonical upstream carrier `TauCeti.Probability.uniformBallMeasure 0 R`.
* **Circular phase-error cosine moments**: `integral_cos_vonMisesMeasure` and
  `integral_sq_cos_vonMisesMeasure` on the canonical upstream carrier
  `TauCeti.Probability.vonMisesMeasure 0 κ`.
* **Baseband channel and Nakagami moment matching**: `pathLoss`, `risReceivedSymbol`,
  `risEffectiveChannel`, `risReceivedSymbol_eq_effective`, `risSpreadParam`, `risShapeParam`,
  `risSpreadParam_pos`, `risShapeParam_pos_of_le_one`, `risShapeParam_pos_of_unit`,
  `risElementMeasure`, `isProbabilityMeasure_risElementMeasure`, `risNormalizedRealPart`,
  `sq_integral_risNormalizedRealPart_eq_risSpreadParam`, and
  `momentMatch_risNormalizedRealPart_eq_risShapeParam` on the canonical upstream carriers
  `TauCeti.Probability.nakagamiMeasure` and `TauCeti.Probability.vonMisesMeasure`.
* **SNR and Code Combining coverage**: `instSNR`, `instSNR_eq_of_Z`, `snrThresholdParam`,
  `snrThresholdParamUnit`, `snrThreshold_le_iff`, `risChannelMeasure`,
  `isProbabilityMeasure_risChannelMeasure`, `ccInstSNR`, `coverageProbFormula`, and
  `ccCoverageProbFormula`.

## Source correspondence

* Section II, Eq. (1): `risReceivedSymbol`.
* Section II, Eq. (2): `pathLoss`.
* Section II, Eq. (3): `risEffectiveChannel` and `risReceivedSymbol_eq_effective`.
* Section II, Eqs. (4)–(5): `risShapeParam`, `risSpreadParam`, `risSpreadParam_pos`,
  `risShapeParam_pos_of_le_one`, `risShapeParam_pos_of_unit`, `risElementMeasure`,
  `risNormalizedRealPart`, `sq_integral_risNormalizedRealPart_eq_risSpreadParam`, and
  `momentMatch_risNormalizedRealPart_eq_risShapeParam`.
* Section II, Eqs. (6)–(7): `instSNR` and `instSNR_eq_of_Z`.
* Section III-A, Eq. (14) (`\label{ef}`): `cdf_sensorUavDist` and boundary lemmas.
* Section III-A, Eq. (15) (`\label{11}`): `snrThresholdParam`, `snrThresholdParamUnit`, and
  `snrThreshold_le_iff`.
* Section III-A, Eq. (17) (`\label{pdf_apos}`): `invSqDistPDF` and `map_invSq_sensorUavDist`.
* Section III-A & III-B, Eqs. (15) & (22) (`\label{11}`, `\label{prop2}`):
  `coverageProbFormula` and `ccCoverageProbFormula`.

## Formalization notes

* In Section III-A, Eq. (17) (`\label{pdf_apos}`, `arXiv:2208.06016v1`), the support interval of
  the PDF of `d₁⁻²` is misprinted as `[(h² + R²)⁻¹, (R²)⁻¹]` instead of `[(h² + R²)⁻¹, (h²)⁻¹]`
  (the authors use the corrected upper limit `(h²)⁻¹` in the subsequent integral Eq. (18),
  `\label{19}`). `invSqDistPDF` uses the corrected support `[(h² + R²)⁻¹, (h²)⁻¹]`, and
  `integral_invSqDistPDF_paperTypo_ne_one` verifies that the misprinted interval integrates to
  `h² / R² ≠ 1` whenever `0 < h`, `0 < R`, and `h ≠ R`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2208_06016

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Spatial Disk Distribution and Sensor-UAV Distance -/

private lemma volume_ball_fin_two {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball (Fin 2) 0 r, Fintype.card_fin]
  have hpi : √Real.pi ^ 2 / Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = Real.pi := by
    have htwo : ((2 : ℕ) : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [htwo, Real.sq_sqrt Real.pi_pos.le, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hpi, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma volume_closedBall_fin_two {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_fin_two hr]

private lemma uniformBallMeasure_eq_smul_restrict_closedBall {R : ℝ} (hR : 0 < R) :
    TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R =
      (ENNReal.ofReal (Real.pi * R ^ 2))⁻¹ •
        volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
  rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero hR.ne', ProbabilityTheory.cond,
    volume_ball_fin_two hR.le]
  congr 1
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hsub : s ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ s ∩ Metric.closedBall 0 R :=
    Set.inter_subset_inter_right s Metric.ball_subset_closedBall
  have hdiff_sub :
      (s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) \
        (s ∩ Metric.ball 0 R) ⊆ Metric.closedBall 0 R \ Metric.ball 0 R := by
    intro x hx
    exact ⟨hx.1.2, fun hxb ↦ hx.2 ⟨hx.1.1, hxb⟩⟩
  have hnull : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R \
      Metric.ball 0 R) = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) < ⊤).ne,
      Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
  have hsdiff0 : volume ((s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) \
      (s ∩ Metric.ball 0 R)) = 0 :=
    measure_mono_null hdiff_sub hnull
  have hunion : s ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R =
      (s ∩ Metric.ball 0 R) ∪ ((s ∩ Metric.closedBall 0 R) \ (s ∩ Metric.ball 0 R)) :=
    (Set.union_sdiff_cancel hsub).symm
  rw [hunion, measure_union disjoint_sdiff_self_right
    ((hs.inter measurableSet_closedBall).diff (hs.inter measurableSet_ball)), hsdiff0, add_zero]

/-- Euclidean distance `d₁ = √(‖p‖² + h²)` from a ground sensor at `p ∈ ℝ²` to a UAV hovering
at height `h` above the origin. -/
def sensorUavDist (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(‖p‖ ^ 2 + h ^ 2)

/-- Unfolding lemma for `sensorUavDist`. -/
theorem sensorUavDist_def (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sensorUavDist h p = √(‖p‖ ^ 2 + h ^ 2) :=
  rfl

/-- `sensorUavDist h` is measurable. -/
@[fun_prop]
theorem measurable_sensorUavDist (h : ℝ) : Measurable (sensorUavDist h) := by
  unfold sensorUavDist
  fun_prop

/-- `sensorUavDist h p` is always nonnegative. -/
@[simp]
theorem sensorUavDist_nonneg (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sensorUavDist h p :=
  Real.sqrt_nonneg _

/-- Squaring `sensorUavDist h p` gives `‖p‖² + h²`. -/
@[simp, grind =]
theorem sq_sensorUavDist (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sensorUavDist h p ^ 2 = ‖p‖ ^ 2 + h ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Lower bound `h ≤ sensorUavDist h p` for `0 ≤ h`. -/
theorem le_sensorUavDist {h : ℝ} (hh : 0 ≤ h) (p : EuclideanSpace ℝ (Fin 2)) :
    h ≤ sensorUavDist h p := by
  rw [sensorUavDist_def]
  calc
    h = √(h ^ 2) := (Real.sqrt_sq hh).symm
    _ ≤ √(‖p‖ ^ 2 + h ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])

/-- Almost-sure bounds `h ≤ sensorUavDist h p ≤ √(h² + R²)` under
`TauCeti.Probability.uniformBallMeasure 0 R`. -/
theorem ae_bounds_sensorUavDist {R h : ℝ} (hh : 0 ≤ h) :
    ∀ᵐ p ∂TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R,
      h ≤ sensorUavDist h p ∧ sensorUavDist h p ≤ √(h ^ 2 + R ^ 2) := by
  filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin 2)) R] with p hp
  have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  refine ⟨le_sensorUavDist hh p, ?_⟩
  rw [sensorUavDist_def]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg p])

/-- For `0 < R`, `0 ≤ h`, and `x ≤ h`, the sublevel set `{p | sensorUavDist h p ≤ x}` has
probability `0` under `TauCeti.Probability.uniformBallMeasure 0 R`. -/
theorem cdf_sensorUavDist_of_le_of_nonneg {R h x : ℝ} (hR : 0 < R) (hh : 0 ≤ h) (hx : x ≤ h) :
    (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).real
      {p | sensorUavDist h p ≤ x} = 0 := by
  have hsub : {p : EuclideanSpace ℝ (Fin 2) | sensorUavDist h p ≤ x} ⊆ {0} := by
    intro p hp
    have hsq : ‖p‖ ^ 2 + h ^ 2 ≤ h ^ 2 := by
      rw [← sq_sensorUavDist h p]
      exact sq_le_sq' (by linarith [sensorUavDist_nonneg h p]) (hp.trans hx)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg p])
  have hvol0 : volume {p : EuclideanSpace ℝ (Fin 2) | sensorUavDist h p ≤ x} = 0 :=
    measure_mono_null hsub (measure_singleton 0)
  rw [measureReal_def, uniformBallMeasure_eq_smul_restrict_closedBall hR, smul_apply,
    Measure.restrict_apply' measurableSet_closedBall]
  simp [measure_mono_null Set.inter_subset_left hvol0]

/-- Boundary lemma for the CDF of `sensorUavDist`: for `0 < R`, `0 < h`, and `x ≤ h`, the
probability that `sensorUavDist h p ≤ x` is `0`. -/
@[simp]
theorem cdf_sensorUavDist_of_le {R h x : ℝ} (hR : 0 < R) (hh : 0 < h) (hx : x ≤ h) :
    (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).real
      {p | sensorUavDist h p ≤ x} = 0 :=
  cdf_sensorUavDist_of_le_of_nonneg hR hh.le hx

/-- Upper boundary lemma for the CDF of `sensorUavDist`: for `0 < R` and `√(h² + R²) ≤ x`, the
probability that `sensorUavDist h p ≤ x` is `1`. -/
@[simp]
theorem cdf_sensorUavDist_of_ge {R h x : ℝ} (hR : 0 < R) (hx : √(h ^ 2 + R ^ 2) ≤ x) :
    (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).real
      {p | sensorUavDist h p ≤ x} = 1 := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  have hprob : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  have hae : ∀ᵐ p ∂P, p ∈ {p | sensorUavDist h p ≤ x} := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
        (0 : EuclideanSpace ℝ (Fin 2)) R] with p hp
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    have hle : sensorUavDist h p ≤ √(h ^ 2 + R ^ 2) := by
      rw [sensorUavDist_def]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg p])
    exact hle.trans hx
  have heq : {p : EuclideanSpace ℝ (Fin 2) | sensorUavDist h p ≤ x} =ᵐ[P] Set.univ :=
    Filter.eventuallyEqSet_univ.mpr hae
  rw [measureReal_congr heq, probReal_univ]

private lemma sq_le_sq_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 ≤ b ^ 2 ↔ a ≤ b :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Cumulative distribution function of `sensorUavDist h` under
`TauCeti.Probability.uniformBallMeasure 0 R`: for `0 < R`, `0 ≤ h`, and `h ≤ x ≤ √(h² + R²)`,
the probability that `sensorUavDist h p ≤ x` equals `(x² - h²) / R²`. -/
theorem cdf_sensorUavDist {R h x : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hx₁ : h ≤ x) (hx₂ : x ≤ √(h ^ 2 + R ^ 2)) :
    (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).real
      {p | sensorUavDist h p ≤ x} = (x ^ 2 - h ^ 2) / R ^ 2 := by
  set r : ℝ := √(x ^ 2 - h ^ 2)
  have hxh : 0 ≤ x ^ 2 - h ^ 2 := by nlinarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = x ^ 2 - h ^ 2 := Real.sq_sqrt hxh
  have hxRsq : x ^ 2 ≤ h ^ 2 + R ^ 2 :=
    (sq_le_sq' (by linarith) hx₂).trans_eq (Real.sq_sqrt (by positivity))
  have hrR : r ≤ R := by
    rw [← Real.sqrt_sq hR.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hset : {p : EuclideanSpace ℝ (Fin 2) | sensorUavDist h p ≤ x} = Metric.closedBall 0 r := by
    ext p
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, sensorUavDist_def,
      Real.sqrt_le_iff, hh.trans hx₁, true_and]
    rw [← sq_le_sq_iff_of_nonneg (norm_nonneg p) hr0, hrsq, le_sub_iff_add_le]
  have hinter : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ Metric.closedBall 0 R =
      Metric.closedBall 0 r :=
    Set.inter_eq_left.mpr (Metric.closedBall_subset_closedBall hrR)
  rw [hset, measureReal_def, uniformBallMeasure_eq_smul_restrict_closedBall hR, smul_apply,
    Measure.restrict_apply' measurableSet_closedBall, hinter, volume_closedBall_fin_two hr0,
    smul_eq_mul, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), hrsq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Probability density function of the inverse squared sensor-UAV distance `d₁⁻²` on
`[(h² + R²)⁻¹, (h²)⁻¹]`. -/
def invSqDistPDF (R h y : ℝ) : ℝ :=
  if (h ^ 2 + R ^ 2)⁻¹ ≤ y ∧ y ≤ (h ^ 2)⁻¹ then 1 / (y * R) ^ 2 else 0

/-- Unfolding lemma for `invSqDistPDF`. -/
theorem invSqDistPDF_def (R h y : ℝ) :
    invSqDistPDF R h y =
      if (h ^ 2 + R ^ 2)⁻¹ ≤ y ∧ y ≤ (h ^ 2)⁻¹ then 1 / (y * R) ^ 2 else 0 :=
  rfl

/-- `invSqDistPDF` is nonnegative everywhere. -/
theorem invSqDistPDF_nonneg (R h y : ℝ) : 0 ≤ invSqDistPDF R h y := by
  rw [invSqDistPDF_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- `invSqDistPDF` is measurable. -/
@[fun_prop]
theorem measurable_invSqDistPDF (R h : ℝ) : Measurable (invSqDistPDF R h) := by
  unfold invSqDistPDF
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Value of `invSqDistPDF` inside its support `[(h² + R²)⁻¹, (h²)⁻¹]`. -/
@[simp, grind =]
theorem invSqDistPDF_of_mem {R h y : ℝ} (h₁ : (h ^ 2 + R ^ 2)⁻¹ ≤ y) (h₂ : y ≤ (h ^ 2)⁻¹) :
    invSqDistPDF R h y = 1 / (y * R) ^ 2 := by
  rw [invSqDistPDF_def, ite_eq_left ⟨h₁, h₂⟩]

/-- Value of `invSqDistPDF` outside its support `[(h² + R²)⁻¹, (h²)⁻¹]`. -/
@[simp]
theorem invSqDistPDF_of_not_mem {R h y : ℝ}
    (hy : ¬ ((h ^ 2 + R ^ 2)⁻¹ ≤ y ∧ y ≤ (h ^ 2)⁻¹)) :
    invSqDistPDF R h y = 0 := by
  rw [invSqDistPDF_def, ite_eq_right hy]

private lemma integral_inv_mul_sq {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : R ≠ 0) :
    ∫ t in a..b, 1 / (t * R) ^ 2 = (a⁻¹ - b⁻¹) / R ^ 2 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (t * R) ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦
      pow_ne_zero 2 (mul_ne_zero (ha.trans_le ht.1).ne' hR)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -(u⁻¹ / R ^ 2)) (1 / (t * R) ^ 2) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    refine ((hasDerivAt_inv ht0).div_const (R ^ 2)).neg.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

private lemma lintegral_invSqDistPDF_Iic_of_le {R h y : ℝ} (ha : 0 < (h ^ 2 + R ^ 2)⁻¹)
    (hay : (h ^ 2 + R ^ 2)⁻¹ ≤ y) (hyb : y ≤ (h ^ 2)⁻¹) (hR : 0 < R) :
    (∫⁻ t in Set.Iic y, ENNReal.ofReal (invSqDistPDF R h t)) =
      ENNReal.ofReal ((h ^ 2 + R ^ 2 - y⁻¹) / R ^ 2) := by
  set a : ℝ := (h ^ 2 + R ^ 2)⁻¹
  have hsplit : Set.Iic y = Set.Iio a ∪ Set.Icc a y := by
    ext t
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun hty ↦ lt_or_ge t a |>.imp id fun hat ↦ ⟨hat, hty⟩,
      fun h ↦ h.elim (fun hta ↦ hta.le.trans hay) And.right⟩
  have hdisj : Disjoint (Set.Iio a) (Set.Icc a y) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_le_of_gt h1 h2.1
  rw [hsplit, lintegral_union measurableSet_Icc hdisj]
  have hzero : (∫⁻ t in Set.Iio a, ENNReal.ofReal (invSqDistPDF R h t)) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iio fun t ht ↦ ?_
    simp [invSqDistPDF_of_not_mem (fun hmem ↦ not_le_of_gt ht hmem.1)]
  have hcongr : (∫⁻ t in Set.Icc a y, ENNReal.ofReal (invSqDistPDF R h t)) =
      ∫⁻ t in Set.Ioc a y, ENNReal.ofReal (1 / (t * R) ^ 2) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [invSqDistPDF_of_mem ht.1.le (ht.2.trans hyb)]
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (t * R) ^ 2) (Set.Icc a y) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦
      pow_ne_zero 2 (mul_ne_zero (ha.trans_le ht.1).ne' hR.ne')
  have hint : IntegrableOn (fun t : ℝ ↦ 1 / (t * R) ^ 2) (Set.Ioc a y) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hzero, zero_add, hcongr,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    ← intervalIntegral.integral_of_le hay, integral_inv_mul_sq ha hay hR.ne', inv_inv]

/-- Pushforward of `TauCeti.Probability.uniformBallMeasure 0 R` under
`p ↦ (sensorUavDist h p)⁻¹ ^ 2` has Lebesgue density `invSqDistPDF R h`. -/
theorem map_invSq_sensorUavDist {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).map
        (fun p ↦ (sensorUavDist h p)⁻¹ ^ 2) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (invSqDistPDF R h y)) := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  have hprobU : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (sensorUavDist h p)⁻¹ ^ 2
  have hf : Measurable f := by fun_prop
  have hprobMap : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hprobU
  refine Measure.ext_of_Iic (P.map f)
    (volume.withDensity (fun y ↦ ENNReal.ofReal (invSqDistPDF R h y))) fun y ↦ ?_
  rw [Measure.map_apply hf measurableSet_Iic, withDensity_apply _ measurableSet_Iic]
  set a : ℝ := (h ^ 2 + R ^ 2)⁻¹
  set b : ℝ := (h ^ 2)⁻¹
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := inv_anti₀ (by positivity) (by linarith [sq_nonneg R])
  have hf_eq (p : EuclideanSpace ℝ (Fin 2)) : f p = (‖p‖ ^ 2 + h ^ 2)⁻¹ := by
    simp only [f, inv_pow, sq_sensorUavDist]
  rcases lt_or_ge y a with hya | hay
  · have hinter0 :
        f ⁻¹' Set.Iic y ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Metric.mem_closedBall,
        dist_zero_right, Set.mem_empty_iff_false, iff_false, not_and, hf_eq]
      intro hfp hpR
      linarith [inv_anti₀ (by positivity : (0 : ℝ) < ‖p‖ ^ 2 + h ^ 2)
        (by nlinarith [norm_nonneg p] : ‖p‖ ^ 2 + h ^ 2 ≤ h ^ 2 + R ^ 2)]
    dsimp only [P]
    rw [uniformBallMeasure_eq_smul_restrict_closedBall hR, smul_apply,
      Measure.restrict_apply' measurableSet_closedBall, hinter0, measure_empty, smul_zero,
      setLIntegral_eq_zero measurableSet_Iic fun t ht ↦ by
        simp [invSqDistPDF_of_not_mem (fun hmem ↦ not_le_of_gt (ht.trans_lt hya) hmem.1)]]
  · rcases le_or_gt y b with hyb | hby
    · have hy0 : 0 < y := ha0.trans_le hay
      have hyinv : h ^ 2 ≤ y⁻¹ ∧ y⁻¹ ≤ h ^ 2 + R ^ 2 :=
        ⟨by simpa [b] using inv_anti₀ hy0 hyb, by simpa [a] using inv_anti₀ ha0 hay⟩
      set r : ℝ := √(y⁻¹ - h ^ 2)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hrsq : r ^ 2 = y⁻¹ - h ^ 2 := Real.sq_sqrt (by linarith)
      have hrR : r ≤ R := by rw [← Real.sqrt_sq hR.le]; exact Real.sqrt_le_sqrt (by linarith)
      have hinter : f ⁻¹' Set.Iic y ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R =
          Metric.closedBall 0 R \ Metric.ball 0 r := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Metric.mem_closedBall,
          dist_zero_right, Set.mem_sdiff, Metric.mem_ball, not_lt, hf_eq]
        rw [and_comm]
        refine and_congr_right fun _hp ↦ ?_
        rw [inv_le_comm₀ (by positivity) hy0, ← sq_le_sq_iff_of_nonneg hr0 (norm_nonneg p),
          hrsq, sub_le_iff_le_add]
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Metric.closedBall 0 R :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR)
      have hmeas : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
        measurableSet_ball
      have hL : P (f ⁻¹' Set.Iic y) = ENNReal.ofReal ((h ^ 2 + R ^ 2 - y⁻¹) / R ^ 2) := by
        dsimp only [P]
        rw [uniformBallMeasure_eq_smul_restrict_closedBall hR, smul_apply,
          Measure.restrict_apply' measurableSet_closedBall, hinter,
          measure_sdiff hsub hmeas.nullMeasurableSet
            (measure_ball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) < ⊤).ne,
          volume_closedBall_fin_two hR.le, volume_ball_fin_two hr0,
          ← ENNReal.ofReal_sub _ (by positivity), hrsq,
          ← ENNReal.ofReal_inv_of_pos (by positivity), smul_eq_mul,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
      rw [hL, lintegral_invSqDistPDF_Iic_of_le ha0 hay hyb hR]
    · have huniv : f ⁻¹' Set.Iic y = Set.univ :=
        Set.eq_univ_of_forall fun p ↦ by
          simpa [hf_eq] using (inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖p‖])).trans hby.le
      have hcongr : (∫⁻ t in Set.Iic y, ENNReal.ofReal (invSqDistPDF R h t)) =
          ∫⁻ t in Set.Iic b, ENNReal.ofReal (invSqDistPDF R h t) := by
        rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
        refine lintegral_congr fun t ↦ ?_
        by_cases htb : t ≤ b
        · simp [htb, htb.trans hby.le]
        · by_cases hty : t ≤ y <;> simp [htb, hty, invSqDistPDF_of_not_mem (fun hm ↦ htb hm.2)]
      have hone : (h ^ 2 + R ^ 2 - b⁻¹) / R ^ 2 = 1 := by
        simp only [b, inv_inv]; field_simp; ring
      rw [huniv, measure_univ, hcongr, lintegral_invSqDistPDF_Iic_of_le ha0 hab le_rfl hR,
        hone, ENNReal.ofReal_one]

/-- The measure weighted by `invSqDistPDF R h` is a probability measure for `0 < R` and `0 < h`. -/
theorem isProbabilityMeasure_withDensity_invSqDistPDF {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (invSqDistPDF R h y)) := by
  have hprob : IsProbabilityMeasure
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  rw [← map_invSq_sensorUavDist hR hh]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob

/-- Integrating `1 / (y * R)²` over the source's misprinted interval `[(h² + R²)⁻¹, (R²)⁻¹]`
equals `h² / R²`. -/
theorem integral_invSqDistPDF_paperTypo {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    (∫ y in (h ^ 2 + R ^ 2)⁻¹..(R ^ 2)⁻¹, 1 / (y * R) ^ 2) = h ^ 2 / R ^ 2 := by
  have ha : 0 < (h ^ 2 + R ^ 2)⁻¹ := by positivity
  have hab : (h ^ 2 + R ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith [sq_nonneg h])
  rw [integral_inv_mul_sq ha hab hR.ne', inv_inv, inv_inv]
  ring

/-- Integrating `1 / (y * R)²` over the source's misprinted interval `[(h² + R²)⁻¹, (R²)⁻¹]`
does not equal `1` when `0 < h`, `0 < R`, and `h ≠ R`. -/
theorem integral_invSqDistPDF_paperTypo_ne_one {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hhR : h ≠ R) :
    (∫ y in (h ^ 2 + R ^ 2)⁻¹..(R ^ 2)⁻¹, 1 / (y * R) ^ 2) ≠ 1 := by
  rw [integral_invSqDistPDF_paperTypo hR hh, ne_eq, div_eq_one_iff_eq (pow_ne_zero 2 hR.ne')]
  rcases lt_trichotomy h R with hlt | rfl | hgt
  · exact (by nlinarith : h ^ 2 ≠ R ^ 2)
  · exact absurd rfl hhR
  · exact (by nlinarith : h ^ 2 ≠ R ^ 2)

/-! ### 2. Circular Phase-Error Moments on the Canonical Von Mises Law -/

private lemma cos_lift_eq_re_fourier_one (φ : AddCircle (2 * Real.pi)) :
    Real.cos_periodic.lift φ = (fourier 1 φ).re := by
  induction φ using QuotientAddGroup.induction_on with
  | _ x =>
    rw [Function.Periodic.lift_coe, fourier_coe_apply]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (x : ℂ) / (2 * Real.pi : ℝ) =
          (x : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [hexp, Complex.exp_ofReal_mul_I_re]

private lemma sq_cos_lift_eq_re_fourier_two (φ : AddCircle (2 * Real.pi)) :
    (Real.cos_periodic.lift φ) ^ 2 = 1 / 2 + (1 / 2 : ℝ) * (fourier 2 φ).re := by
  induction φ using QuotientAddGroup.induction_on with
  | _ x =>
    rw [Function.Periodic.lift_coe, fourier_coe_apply, Real.cos_sq]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I * (2 : ℤ) * (x : ℂ) / (2 * Real.pi : ℝ) =
          ((2 * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [hexp, Complex.exp_ofReal_mul_I_re]
    ring

private lemma continuous_cos_lift : Continuous Real.cos_periodic.lift := by
  have heq : Real.cos_periodic.lift = fun φ ↦ (fourier 1 φ).re :=
    funext cos_lift_eq_re_fourier_one
  rw [heq]
  exact Complex.continuous_re.comp (fourier 1).continuous

/-- Expected cosine of the circular phase error under `TauCeti.Probability.vonMisesMeasure 0 κ`
equals `I₁(κ) / I₀(κ)` for `0 ≤ κ`. -/
theorem integral_cos_vonMisesMeasure {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ φ, Real.cos_periodic.lift φ ∂TauCeti.Probability.vonMisesMeasure 0 κ =
      Real.besselI 1 κ / Real.besselI 0 κ := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  have hf : Integrable (fourier 1) (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    (fourier 1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [cos_lift_eq_re_fourier_one]
  change ∫ φ, Complex.reCLM (fourier 1 φ) ∂TauCeti.Probability.vonMisesMeasure 0 κ = _
  rw [Complex.reCLM.integral_comp_comm hf,
    TauCeti.Probability.integral_fourier_vonMisesMeasure 0 hκ 1]
  simp

/-- Expected squared cosine of the circular phase error under
`TauCeti.Probability.vonMisesMeasure 0 κ` equals `(I₀(κ) + I₂(κ)) / (2 * I₀(κ))` for `0 ≤ κ`. -/
theorem integral_sq_cos_vonMisesMeasure {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ φ, (Real.cos_periodic.lift φ) ^ 2 ∂TauCeti.Probability.vonMisesMeasure 0 κ =
      (Real.besselI 0 κ + Real.besselI 2 κ) / (2 * Real.besselI 0 κ) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  have hf : Integrable (fourier 2) (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    (fourier 2).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : Integrable (fun φ ↦ (fourier 2 φ).re) (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    Complex.reCLM.integrable_comp hf
  simp_rw [sq_cos_lift_eq_re_fourier_two]
  rw [integral_add (integrable_const _) (hre.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have hre_int :
      ∫ φ, (fourier 2 φ).re ∂TauCeti.Probability.vonMisesMeasure 0 κ =
        Real.besselI 2 κ / Real.besselI 0 κ := by
    change ∫ φ, Complex.reCLM (fourier 2 φ) ∂TauCeti.Probability.vonMisesMeasure 0 κ = _
    rw [Complex.reCLM.integral_comp_comm hf,
      TauCeti.Probability.integral_fourier_vonMisesMeasure 0 hκ 2]
    simp
  rw [hre_int]
  have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  field_simp

/-! ### 3. Baseband Signal, Effective Channel, Nakagami Moment Matching & SNR -/

/-- Large-scale path loss `l_p = C₀ * (d₀² / (d₁ d₂)^n)` for the cascaded sensor-UAV-AP link. -/
def pathLoss (C0 d0 d1 d2 n : ℝ) : ℝ :=
  C0 * (d0 ^ 2 / (d1 * d2) ^ n)

/-- Unfolding lemma for `pathLoss`. -/
theorem pathLoss_def (C0 d0 d1 d2 n : ℝ) :
    pathLoss C0 d0 d1 d2 n = C0 * (d0 ^ 2 / (d1 * d2) ^ n) :=
  rfl

/-- Baseband equivalent of the received symbol at the AP via an `N`-element UAV-mounted RIS
with complex sensor-RIS and RIS-AP channel coefficients `H₁` and `H₂`. -/
def risReceivedSymbol (lp G Pt : ℝ) (H1 H2 : ℕ → ℂ) (ω : ℕ → ℝ) (N : ℕ) (X W : ℂ) : ℂ :=
  (√(lp * G * Pt) : ℂ) *
    (∑ i ∈ Finset.Icc 1 N,
      (‖H1 i‖ : ℂ) * (‖H2 i‖ : ℂ) *
        Complex.exp (-Complex.I * ((ω i + Complex.arg (H1 i) + Complex.arg (H2 i) : ℝ) : ℂ))) *
    X + W

/-- Unfolding lemma for `risReceivedSymbol`. -/
theorem risReceivedSymbol_def (lp G Pt : ℝ) (H1 H2 : ℕ → ℂ) (ω : ℕ → ℝ) (N : ℕ) (X W : ℂ) :
    risReceivedSymbol lp G Pt H1 H2 ω N X W =
      (√(lp * G * Pt) : ℂ) *
        (∑ i ∈ Finset.Icc 1 N,
          (‖H1 i‖ : ℂ) * (‖H2 i‖ : ℂ) *
            Complex.exp
              (-Complex.I * ((ω i + Complex.arg (H1 i) + Complex.arg (H2 i) : ℝ) : ℂ))) *
        X + W :=
  rfl

/-- Effective cascaded RIS channel `H = ∑ i ∈ [1, N], ‖H₁(i)‖ * exp(-j φ(i))`. -/
def risEffectiveChannel (H1 : ℕ → ℂ) (φ : ℕ → ℝ) (N : ℕ) : ℂ :=
  ∑ i ∈ Finset.Icc 1 N, (‖H1 i‖ : ℂ) * Complex.exp (-Complex.I * (φ i : ℂ))

/-- Unfolding lemma for `risEffectiveChannel`. -/
theorem risEffectiveChannel_def (H1 : ℕ → ℂ) (φ : ℕ → ℝ) (N : ℕ) :
    risEffectiveChannel H1 φ N =
      ∑ i ∈ Finset.Icc 1 N, (‖H1 i‖ : ℂ) * Complex.exp (-Complex.I * (φ i : ℂ)) :=
  rfl

/-- When the UAV-AP link has unit modulus (`‖H₂(i)‖ = 1`) and residual phase `φ(i)`, the
received symbol simplifies to `√(l_p G P_t) * H * X + W`. -/
theorem risReceivedSymbol_eq_effective (lp G Pt : ℝ) (H1 H2 : ℕ → ℂ) (ω φ : ℕ → ℝ)
    (N : ℕ) (X W : ℂ) (hH2 : ∀ i ∈ Finset.Icc 1 N, ‖H2 i‖ = 1)
    (hφ : ∀ i ∈ Finset.Icc 1 N, ω i + Complex.arg (H1 i) + Complex.arg (H2 i) = φ i) :
    risReceivedSymbol lp G Pt H1 H2 ω N X W =
      (√(lp * G * Pt) : ℂ) * risEffectiveChannel H1 φ N * X + W := by
  rw [risReceivedSymbol_def, risEffectiveChannel_def]
  congr 3
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hH2 i hi, hφ i hi, Complex.ofReal_one, mul_one]

/-- Approximating Nakagami-`m` spread parameter `Ω̃` for `|H| / N`. -/
def risSpreadParam (m Ω κ : ℝ) : ℝ :=
  (Real.besselI 1 κ * Real.Gamma (m + 1 / 2) * √Ω /
    (Real.besselI 0 κ * Real.Gamma m * √m)) ^ 2

/-- Unfolding lemma for `risSpreadParam`. -/
theorem risSpreadParam_def (m Ω κ : ℝ) :
    risSpreadParam m Ω κ =
      (Real.besselI 1 κ * Real.Gamma (m + 1 / 2) * √Ω /
        (Real.besselI 0 κ * Real.Gamma m * √m)) ^ 2 :=
  rfl

/-- Approximating Nakagami-`m` shape parameter `m̃` for `|H| / N`. -/
def risShapeParam (N : ℕ) (m Ω κ : ℝ) : ℝ :=
  (N : ℝ) * risSpreadParam m Ω κ * Real.besselI 0 κ /
    (2 * Real.besselI 0 κ + 2 * Real.besselI 2 κ - 4 * risSpreadParam m Ω κ * Real.besselI 0 κ)

/-- Unfolding lemma for `risShapeParam`. -/
theorem risShapeParam_def (N : ℕ) (m Ω κ : ℝ) :
    risShapeParam N m Ω κ =
      (N : ℝ) * risSpreadParam m Ω κ * Real.besselI 0 κ /
        (2 * Real.besselI 0 κ + 2 * Real.besselI 2 κ -
          4 * risSpreadParam m Ω κ * Real.besselI 0 κ) :=
  rfl

/-- For `0 < m`, `0 < Ω`, and `0 < κ`, the approximating Nakagami spread parameter `Ω̃` is
strictly positive. -/
theorem risSpreadParam_pos {m Ω κ : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hκ : 0 < κ) :
    0 < risSpreadParam m Ω κ := by
  rw [risSpreadParam_def]
  have hI1 : 0 < Real.besselI 1 κ := Real.besselI_pos (by norm_num) hκ
  have hI0 : 0 < Real.besselI 0 κ := Real.besselI_zero_left_pos κ
  have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hGm' : 0 < Real.Gamma (m + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma risSpreadParam_eq_mul_one {m Ω κ : ℝ} (hΩ : 0 ≤ Ω) :
    risSpreadParam m Ω κ = Ω * risSpreadParam m 1 κ := by
  rw [risSpreadParam_def, risSpreadParam_def, Real.sqrt_one, mul_one, div_pow, div_pow,
    mul_pow, Real.sq_sqrt hΩ]
  ring

private lemma besselI_ratio_sq_lt (κ : ℝ) :
    (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2 <
      (Real.besselI 0 κ + Real.besselI 2 κ) / (2 * Real.besselI 0 κ) := by
  set c : ℝ := Real.besselI 1 κ / Real.besselI 0 κ
  have hI0 : 0 < Real.besselI 0 κ := Real.besselI_zero_left_pos κ
  have hpi : 0 < (2 : ℝ) * Real.pi * Real.besselI 0 κ := mul_pos Real.two_pi_pos hI0
  set g : ℝ → ℝ := fun φ ↦ Real.exp (κ * Real.cos φ) * (Real.cos φ - c) ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hint : IntervalIntegrable g volume (-Real.pi) Real.pi := hg_cont.intervalIntegrable _ _
  have hint_pos : 0 < ∫ φ in (-Real.pi)..Real.pi, g φ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hnonneg : 0 ≤ g := fun φ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    refine lt_of_lt_of_le ?_ (setIntegral_mono_set hint.1 (ae_of_all _ hnonneg)
      Set.Ioo_subset_Ioc_self.eventuallySubset)
    rw [integral_pos_iff_support_of_nonneg hnonneg (hint.1.mono_set Set.Ioo_subset_Ioc_self),
      Measure.restrict_apply' measurableSet_Ioo]
    by_cases hc1 : c = 1
    · refine (hg_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume
        ⟨Real.pi / 2, ?_, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
      simp [g, hc1, Real.cos_pi_div_two]
    · refine (hg_cont.isOpen_support.inter isOpen_Ioo).measure_pos volume
        ⟨0, ?_, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩⟩
      simp [g, sub_ne_zero.mpr (Ne.symm hc1)]
  have hi (u : ℝ → ℝ) (hu : Continuous u) :
      IntervalIntegrable (fun φ : ℝ ↦ Real.exp (κ * Real.cos φ) * u φ) volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcongr : (∫ φ in (-Real.pi)..Real.pi, g φ) =
      ∫ φ in (-Real.pi)..Real.pi,
        (Real.exp (κ * Real.cos φ) * Real.cos φ ^ 2 -
          2 * c * (Real.exp (κ * Real.cos φ) * Real.cos φ)) +
          c ^ 2 * Real.exp (κ * Real.cos φ) :=
    intervalIntegral.integral_congr fun φ _hφ ↦ by simp only [g]; ring
  have hrew : (∫ φ in (-Real.pi)..Real.pi, g φ) =
      (∫ φ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ ^ 2) -
        2 * c * (∫ φ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ) +
        c ^ 2 * (∫ φ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos φ)) := by
    rw [hcongr, intervalIntegral.integral_add
        ((hi _ (by fun_prop)).sub ((hi _ (by fun_prop)).const_mul _))
        ((by fun_prop : Continuous _).intervalIntegrable _ _ |>.const_mul _),
      intervalIntegral.integral_sub (hi _ (by fun_prop)) ((hi _ (by fun_prop)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h0 := Real.integral_exp_mul_cos_mul_cos κ 0
  have h1 := Real.integral_exp_mul_cos_mul_cos κ 1
  have h2 := Real.integral_exp_mul_cos_mul_cos κ 2
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul,
    Nat.cast_ofNat] at h0 h1 h2
  have hsq : (∫ φ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ ^ 2) =
      Real.pi * (Real.besselI 0 κ + Real.besselI 2 κ) := by
    have hcongr2 : ∫ φ in (-Real.pi)..Real.pi, Real.exp (κ * Real.cos φ) * Real.cos φ ^ 2 =
        ∫ φ in (-Real.pi)..Real.pi,
          (1 / 2 : ℝ) * Real.exp (κ * Real.cos φ) +
            (1 / 2 : ℝ) * (Real.exp (κ * Real.cos φ) * Real.cos (2 * φ)) :=
      intervalIntegral.integral_congr fun φ _hφ ↦ by rw [Real.cos_sq]; ring
    rw [hcongr2, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, h2]
    ring
  have hvar := div_pos hint_pos hpi
  rw [hrew, hsq, h1, h0] at hvar
  have hsimpl :
      (Real.pi * (Real.besselI 0 κ + Real.besselI 2 κ) -
          2 * c * (2 * Real.pi * Real.besselI 1 κ) +
          c ^ 2 * (2 * Real.pi * Real.besselI 0 κ)) /
        (2 * Real.pi * Real.besselI 0 κ) =
      (Real.besselI 0 κ + Real.besselI 2 κ) / (2 * Real.besselI 0 κ) - c ^ 2 := by
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hI0' : Real.besselI 0 κ ≠ 0 := hI0.ne'
    simp only [c]
    field_simp
    ring
  linarith

/-- Variance-based strict upper bound on `4 * risSpreadParam m 1 κ * I₀(κ)` needed for the
positivity of `risShapeParam`. -/
theorem four_mul_risSpreadParam_lt {m : ℝ} (hm : 0 < m) (κ : ℝ) :
    4 * risSpreadParam m 1 κ * Real.besselI 0 κ <
      2 * Real.besselI 0 κ + 2 * Real.besselI 2 κ := by
  have hvar : 0 ≤ variance id (TauCeti.Probability.nakagamiMeasure m 1) :=
    ProbabilityTheory.variance_nonneg id (TauCeti.Probability.nakagamiMeasure m 1)
  rw [TauCeti.Probability.variance_id_nakagamiMeasure hm zero_lt_one] at hvar
  have hnak : (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / m ≤ 1 := by linarith
  have hI0 : 0 < Real.besselI 0 κ := Real.besselI_zero_left_pos κ
  have hspread : risSpreadParam m 1 κ =
      (Real.besselI 1 κ / Real.besselI 0 κ) ^ 2 *
        ((Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / m) := by
    rw [risSpreadParam_def, Real.sqrt_one, mul_one, div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hm.le]
    ring
  have hlt : risSpreadParam m 1 κ <
      (Real.besselI 0 κ + Real.besselI 2 κ) / (2 * Real.besselI 0 κ) := by
    rw [hspread]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (sq_nonneg _) hnak) (besselI_ratio_sq_lt κ)
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 4 * Real.besselI 0 κ)
  have hR : 4 * Real.besselI 0 κ *
      ((Real.besselI 0 κ + Real.besselI 2 κ) / (2 * Real.besselI 0 κ)) =
      2 * Real.besselI 0 κ + 2 * Real.besselI 2 κ := by
    field_simp; ring
  linarith

/-- For `1 ≤ N`, `0 < m`, `0 < Ω ≤ 1`, and `0 < κ`, the approximating Nakagami shape parameter
`m̃` is strictly positive. -/
theorem risShapeParam_pos_of_le_one {N : ℕ} {m Ω κ : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ0 : 0 < Ω) (hΩ1 : Ω ≤ 1) (hκ : 0 < κ) :
    0 < risShapeParam N m Ω κ := by
  rw [risShapeParam_def]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hspread : 0 < risSpreadParam m Ω κ := risSpreadParam_pos hm hΩ0 hκ
  have hspread1 : 0 < risSpreadParam m 1 κ := risSpreadParam_pos hm zero_lt_one hκ
  have hspread_le : risSpreadParam m Ω κ ≤ risSpreadParam m 1 κ := by
    rw [risSpreadParam_eq_mul_one hΩ0.le]
    nlinarith
  have hI0 : 0 < Real.besselI 0 κ := Real.besselI_zero_left_pos κ
  have hmul_le :
      4 * risSpreadParam m Ω κ * Real.besselI 0 κ ≤
        4 * risSpreadParam m 1 κ * Real.besselI 0 κ := by
    nlinarith
  have hden : 0 < 2 * Real.besselI 0 κ + 2 * Real.besselI 2 κ -
      4 * risSpreadParam m Ω κ * Real.besselI 0 κ := by
    linarith [four_mul_risSpreadParam_lt hm κ]
  positivity

/-- For `1 ≤ N`, `0 < m`, `Ω = 1`, and `0 < κ`, the approximating Nakagami shape parameter `m̃`
is strictly positive. -/
theorem risShapeParam_pos_of_unit {N : ℕ} {m Ω κ : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ : Ω = 1) (hκ : 0 < κ) :
    0 < risShapeParam N m Ω κ :=
  hΩ ▸ risShapeParam_pos_of_le_one hN hm zero_lt_one le_rfl hκ

/-- Joint product law of `N` independent RIS elements, each with Nakagami-`(m, Ω)` sensor-RIS
amplitude and centered Von Mises-`κ` residual phase error. -/
def risElementMeasure (N : ℕ) (m Ω κ : ℝ) :
    Measure (Fin N → ℝ × AddCircle (2 * Real.pi)) :=
  Measure.pi fun _ : Fin N ↦
    (TauCeti.Probability.nakagamiMeasure m Ω).prod (TauCeti.Probability.vonMisesMeasure 0 κ)

/-- Unfolding lemma for `risElementMeasure`. -/
theorem risElementMeasure_def (N : ℕ) (m Ω κ : ℝ) :
    risElementMeasure N m Ω κ =
      Measure.pi fun _ : Fin N ↦
        (TauCeti.Probability.nakagamiMeasure m Ω).prod
          (TauCeti.Probability.vonMisesMeasure 0 κ) :=
  rfl

/-- For `0 < m`, `0 < Ω`, and `0 ≤ κ`, `risElementMeasure N m Ω κ` is a probability measure. -/
theorem isProbabilityMeasure_risElementMeasure {N : ℕ} {m Ω κ : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hκ : 0 ≤ κ) :
    IsProbabilityMeasure (risElementMeasure N m Ω κ) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure m Ω) :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  let _ : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  rw [risElementMeasure_def]
  infer_instance

/-- Normalized real-part effective RIS channel observable
`N⁻¹ * ∑ i : Fin N, r_i * cos(φ_i)` on `risElementMeasure`. -/
def risNormalizedRealPart {N : ℕ} (ξ : Fin N → ℝ × AddCircle (2 * Real.pi)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (ξ i).1 * Real.cos_periodic.lift (ξ i).2

/-- Unfolding lemma for `risNormalizedRealPart`. -/
theorem risNormalizedRealPart_def {N : ℕ} (ξ : Fin N → ℝ × AddCircle (2 * Real.pi)) :
    risNormalizedRealPart ξ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (ξ i).1 * Real.cos_periodic.lift (ξ i).2 :=
  rfl

private lemma integrable_singleRealPart {m Ω κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun z : ℝ × AddCircle (2 * Real.pi) ↦ z.1 * Real.cos_periodic.lift z.2)
      ((TauCeti.Probability.nakagamiMeasure m Ω).prod
        (TauCeti.Probability.vonMisesMeasure 0 κ)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  have h1 : Integrable (fun r : ℝ ↦ r) (TauCeti.Probability.nakagamiMeasure m Ω) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω 1
  have h2 : Integrable Real.cos_periodic.lift (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    continuous_cos_lift.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact h1.smul_prod h2

private lemma memLp_two_singleRealPart {m Ω κ : ℝ} (hκ : 0 ≤ κ) :
    MemLp (fun z : ℝ × AddCircle (2 * Real.pi) ↦ z.1 * Real.cos_periodic.lift z.2) 2
      ((TauCeti.Probability.nakagamiMeasure m Ω).prod
        (TauCeti.Probability.vonMisesMeasure 0 κ)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  have hmeas : Measurable
      (fun z : ℝ × AddCircle (2 * Real.pi) ↦ z.1 * Real.cos_periodic.lift z.2) :=
    measurable_fst.mul (continuous_cos_lift.measurable.comp measurable_snd)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have h1 : Integrable (fun r : ℝ ↦ r ^ 2) (TauCeti.Probability.nakagamiMeasure m Ω) :=
    TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω 2
  have h2 : Integrable (fun φ ↦ (Real.cos_periodic.lift φ) ^ 2)
      (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    (continuous_cos_lift.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  simpa only [smul_eq_mul, mul_pow] using (h1.smul_prod h2)

/-- Squared expectation of `risNormalizedRealPart` under `risElementMeasure N m Ω κ` equals the
approximating Nakagami spread parameter `risSpreadParam m Ω κ`. -/
theorem sq_integral_risNormalizedRealPart_eq_risSpreadParam {N : ℕ} {m Ω κ : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ : 0 < Ω) (hκ : 0 ≤ κ) :
    (∫ ξ, risNormalizedRealPart ξ ∂risElementMeasure N m Ω κ) ^ 2 = risSpreadParam m Ω κ := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure m Ω) :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  let _ : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  let ν := (TauCeti.Probability.nakagamiMeasure m Ω).prod
    (TauCeti.Probability.vonMisesMeasure 0 κ)
  set g : ℝ × AddCircle (2 * Real.pi) → ℝ := fun z ↦ z.1 * Real.cos_periodic.lift z.2
  have hg_int : Integrable g ν := integrable_singleRealPart hκ
  have hg_lp : MemLp g 2 ν := memLp_two_singleRealPart hκ
  have hcoord (i : Fin N) : ∫ ξ, g (ξ i) ∂Measure.pi (fun _ : Fin N ↦ ν) = ∫ z, g z ∂ν := by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) i
    have hmap := integral_map (μ := Measure.pi (fun _ : Fin N ↦ ν)) (φ := Function.eval i)
      hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg_int.aestronglyMeasurable) (f := g)
    rw [← hmap, hmp.map_eq]
  have hmean :
      ∫ ξ, risNormalizedRealPart ξ ∂risElementMeasure N m Ω κ = ∫ z, g z ∂ν := by
    simp_rw [risNormalizedRealPart_def, risElementMeasure_def]
    change ∫ ξ, (N : ℝ)⁻¹ * ∑ i : Fin N, (g ∘ Function.eval i) ξ
      ∂Measure.pi (fun _ : Fin N ↦ ν) = _
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        (hg_lp.comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin N ↦ ν) i)).integrable one_le_two]
    simp_rw [Function.comp_apply, hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hg_eval :
      ∫ z, g z ∂ν =
        (√(Ω / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) *
          (Real.besselI 1 κ / Real.besselI 0 κ) := by
    dsimp only [g, ν]
    rw [MeasureTheory.integral_prod_mul (fun r : ℝ ↦ r) Real.cos_periodic.lift,
      TauCeti.Probability.integral_id_nakagamiMeasure hm hΩ,
      integral_cos_vonMisesMeasure hκ]
  rw [hmean, hg_eval, Real.sqrt_div hΩ.le, risSpreadParam_def]
  ring

/-- Gaussian/Nakagami moment-matching identity relating `risSpreadParam m 1 κ` and four times the
variance of `risNormalizedRealPart` under `risElementMeasure N m 1 κ` to `risShapeParam N m 1 κ`. -/
theorem momentMatch_risNormalizedRealPart_eq_risShapeParam {N : ℕ} {m κ : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hκ : 0 ≤ κ) :
    risSpreadParam m 1 κ /
        (4 * ProbabilityTheory.variance risNormalizedRealPart (risElementMeasure N m 1 κ)) =
      risShapeParam N m 1 κ := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure m 1) :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm zero_lt_one
  let _ : IsProbabilityMeasure (TauCeti.Probability.vonMisesMeasure 0 κ) :=
    TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hκ
  let ν := (TauCeti.Probability.nakagamiMeasure m 1).prod
    (TauCeti.Probability.vonMisesMeasure 0 κ)
  set g : ℝ × AddCircle (2 * Real.pi) → ℝ := fun z ↦ z.1 * Real.cos_periodic.lift z.2
  have hg_lp : MemLp g 2 ν := memLp_two_singleRealPart hκ
  have hg_sq :
      ∫ z, g z ^ 2 ∂ν = (Real.besselI 0 κ + Real.besselI 2 κ) / (2 * Real.besselI 0 κ) := by
    have hmul :
        (fun z : ℝ × AddCircle (2 * Real.pi) ↦ g z ^ 2) =
          fun z ↦ z.1 ^ 2 * (Real.cos_periodic.lift z.2) ^ 2 := by
      ext z
      simp [g, mul_pow]
    dsimp only [ν]
    rw [hmul,
      MeasureTheory.integral_prod_mul (fun r : ℝ ↦ r ^ 2)
        (fun φ ↦ (Real.cos_periodic.lift φ) ^ 2),
      TauCeti.Probability.integral_sq_nakagamiMeasure hm zero_lt_one,
      integral_sq_cos_vonMisesMeasure hκ, one_mul]
  have hg_mean_sq : (∫ z, g z ∂ν) ^ 2 = risSpreadParam m 1 κ := by
    have heval :
        ∫ z, g z ∂ν =
          (√((1 : ℝ) / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) *
            (Real.besselI 1 κ / Real.besselI 0 κ) := by
      dsimp only [g, ν]
      rw [MeasureTheory.integral_prod_mul (fun r : ℝ ↦ r) Real.cos_periodic.lift,
        TauCeti.Probability.integral_id_nakagamiMeasure hm zero_lt_one,
        integral_cos_vonMisesMeasure hκ]
    rw [heval, Real.sqrt_div zero_le_one, risSpreadParam_def]
    ring
  have hg_var :
      ProbabilityTheory.variance g ν =
        (Real.besselI 0 κ + Real.besselI 2 κ) / (2 * Real.besselI 0 κ) -
          risSpreadParam m 1 κ := by
    rw [ProbabilityTheory.variance_eq_sub hg_lp]
    simp only [Pi.pow_apply, hg_sq, hg_mean_sq]
  have hvar_sum :
      ProbabilityTheory.variance risNormalizedRealPart (risElementMeasure N m 1 κ) =
        (N : ℝ)⁻¹ * ProbabilityTheory.variance g ν := by
    have hfun :
        risNormalizedRealPart =
          fun ξ : Fin N → ℝ × AddCircle (2 * Real.pi) ↦
            (N : ℝ)⁻¹ * ((∑ i : Fin N, fun ω : Fin N → _ ↦ g (ω i)) ξ) := by
      ext ξ
      simp [risNormalizedRealPart_def, g]
    rw [hfun, risElementMeasure_def, ProbabilityTheory.variance_const_mul,
      ProbabilityTheory.variance_sum_pi (fun _ ↦ hg_lp)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI0 : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
  have hvar4 :
      4 * ProbabilityTheory.variance risNormalizedRealPart (risElementMeasure N m 1 κ) =
        (2 * Real.besselI 0 κ + 2 * Real.besselI 2 κ -
          4 * risSpreadParam m 1 κ * Real.besselI 0 κ) /
          ((N : ℝ) * Real.besselI 0 κ) := by
    rw [hvar_sum, hg_var]
    field_simp
    ring
  rw [hvar4, risShapeParam_def]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- Instantaneous received SNR `γ_r = γ_t C₀ G N² (d₀ / (d₁ d₂))² H̃²`. -/
def instSNR (γt C0 G : ℝ) (N : ℕ) (d0 d1 d2 HtildeSq : ℝ) : ℝ :=
  γt * C0 * G * (N : ℝ) ^ 2 * (d0 / (d1 * d2)) ^ 2 * HtildeSq

/-- Unfolding lemma for `instSNR`. -/
theorem instSNR_def (γt C0 G : ℝ) (N : ℕ) (d0 d1 d2 HtildeSq : ℝ) :
    instSNR γt C0 G N d0 d1 d2 HtildeSq =
      γt * C0 * G * (N : ℝ) ^ 2 * (d0 / (d1 * d2)) ^ 2 * HtildeSq :=
  rfl

/-- Factoring out `Z = d₁⁻² H̃²` from `instSNR`. -/
theorem instSNR_eq_of_Z (γt C0 G : ℝ) (N : ℕ) (d0 d1 d2 HtildeSq : ℝ) :
    instSNR γt C0 G N d0 d1 d2 HtildeSq =
      γt * C0 * G * (N : ℝ) ^ 2 * (d1⁻¹ ^ 2 * HtildeSq) * (d0 / d2) ^ 2 := by
  rw [instSNR_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Normalized SNR threshold parameter `w = γ_thr d₂² / (γ_t d₀² C₀ G N²)`. -/
def snrThresholdParam (γthr d2 γt d0 C0 G : ℝ) (N : ℕ) : ℝ :=
  γthr * d2 ^ 2 / (γt * d0 ^ 2 * C0 * G * (N : ℝ) ^ 2)

/-- Unfolding lemma for `snrThresholdParam`. -/
theorem snrThresholdParam_def (γthr d2 γt d0 C0 G : ℝ) (N : ℕ) :
    snrThresholdParam γthr d2 γt d0 C0 G N =
      γthr * d2 ^ 2 / (γt * d0 ^ 2 * C0 * G * (N : ℝ) ^ 2) :=
  rfl

/-- Unit-gain normalized SNR threshold parameter `w = γ_thr d₂² / (γ_t d₀² C₀ N²)`. -/
def snrThresholdParamUnit (γthr d2 γt d0 C0 : ℝ) (N : ℕ) : ℝ :=
  γthr * d2 ^ 2 / (γt * d0 ^ 2 * C0 * (N : ℝ) ^ 2)

/-- Unfolding lemma for `snrThresholdParamUnit`. -/
theorem snrThresholdParamUnit_def (γthr d2 γt d0 C0 : ℝ) (N : ℕ) :
    snrThresholdParamUnit γthr d2 γt d0 C0 N =
      γthr * d2 ^ 2 / (γt * d0 ^ 2 * C0 * (N : ℝ) ^ 2) :=
  rfl

/-- At unit antenna gain `G = 1`, `snrThresholdParam` reduces to `snrThresholdParamUnit`. -/
@[simp, grind =]
theorem snrThresholdParam_one (γthr d2 γt d0 C0 : ℝ) (N : ℕ) :
    snrThresholdParam γthr d2 γt d0 C0 1 N = snrThresholdParamUnit γthr d2 γt d0 C0 N := by
  simp [snrThresholdParam_def, snrThresholdParamUnit_def]

/-- Equivalence between `γ_thr ≤ γ_r` and `w ≤ d₁⁻² H̃²` for positive link parameters. -/
@[simp, grind =]
theorem snrThreshold_le_iff {γthr γt C0 G d0 d1 d2 HtildeSq : ℝ} {N : ℕ}
    (hγt : 0 < γt) (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hd1 : 0 < d1) (hN : 1 ≤ N) :
    γthr ≤ instSNR γt C0 G N d0 d1 d2 HtildeSq ↔
      snrThresholdParam γthr d2 γt d0 C0 G N ≤ d1⁻¹ ^ 2 * HtildeSq := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd10 : d1 ≠ 0 := hd1.ne'
  have hd20 : d2 ≠ 0 := hd2.ne'
  have hA : 0 < γt * C0 * G * (N : ℝ) ^ 2 * (d0 / d2) ^ 2 := by positivity
  have hfact : instSNR γt C0 G N d0 d1 d2 HtildeSq =
      (d1⁻¹ ^ 2 * HtildeSq) * (γt * C0 * G * (N : ℝ) ^ 2 * (d0 / d2) ^ 2) := by
    rw [instSNR_def]; field_simp
  rw [hfact, ← div_le_iff₀ hA, snrThresholdParam_def]
  exact ⟨fun h ↦ le_trans (by field_simp; rfl) h, fun h ↦ le_trans (by field_simp; rfl) h⟩

/-! ### 4. Multi-Round Code Combining Channel Space and Coverage Formulas -/

/-- Joint probability space for a random sensor location on a disk of radius `R` and `L` i.i.d.
Gamma-distributed effective fading power gains with integer shape `kHat` and scale `θ`. -/
def risChannelMeasure (R : ℝ) (L kHat : ℕ) (θ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :=
  (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).prod
    (Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹)

/-- Unfolding lemma for `risChannelMeasure`. -/
theorem risChannelMeasure_def (R : ℝ) (L kHat : ℕ) (θ : ℝ) :
    risChannelMeasure R L kHat θ =
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).prod
        (Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) :=
  rfl

/-- For `0 < R`, `1 ≤ kHat`, and `0 < θ`, `risChannelMeasure R L kHat θ` is a probability
measure. -/
theorem isProbabilityMeasure_risChannelMeasure {R : ℝ} {L kHat : ℕ} {θ : ℝ}
    (hR : 0 < R) (hk : 1 ≤ kHat) (hθ : 0 < θ) :
    IsProbabilityMeasure (risChannelMeasure R L kHat θ) := by
  have h1 : IsProbabilityMeasure
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  have h2 := fun _ : Fin L ↦ ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
  rw [risChannelMeasure_def]
  infer_instance

/-- Instantaneous received SNR after `l` Code Combining transmission rounds on
`risChannelMeasure`. -/
def ccInstSNR (γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) (l : ℕ) {L : ℕ}
    (ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) : ℝ :=
  instSNR γt C0 G N d0 (sensorUavDist h ω.1) d2
    (∑ i ∈ Finset.Iio l, if hi : i < L then ω.2 ⟨i, hi⟩ else 0)

/-- Unfolding lemma for `ccInstSNR`. -/
theorem ccInstSNR_def (γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) (l : ℕ) {L : ℕ}
    (ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :
    ccInstSNR γt C0 G N d0 d2 h l ω =
      instSNR γt C0 G N d0 (sensorUavDist h ω.1) d2
        (∑ i ∈ Finset.Iio l, if hi : i < L then ω.2 ⟨i, hi⟩ else 0) :=
  rfl

/-- At `0` transmission rounds, `ccInstSNR` vanishes. -/
@[simp]
theorem ccInstSNR_zero (γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :
    ccInstSNR γt C0 G N d0 d2 h 0 ω = 0 := by
  simp [ccInstSNR_def, instSNR_def]

/-- Single-round `ccInstSNR` (`l = 1`) when `0 < L`. -/
theorem ccInstSNR_one (γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ} (hL : 0 < L)
    (ω : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :
    ccInstSNR γt C0 G N d0 d2 h 1 ω =
      instSNR γt C0 G N d0 (sensorUavDist h ω.1) d2 (ω.2 ⟨0, hL⟩) := by
  have hIio : Finset.Iio 1 = {0} := rfl
  rw [ccInstSNR_def, hIio, Finset.sum_singleton, dite_eq_left hL]

/-- Measurability of `ccInstSNR` in the channel state `ω`. -/
@[fun_prop]
theorem measurable_ccInstSNR (γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) (l L : ℕ) :
    Measurable (ccInstSNR γt C0 G N d0 d2 h l (L := L)) := by
  unfold ccInstSNR instSNR
  fun_prop

/-- Closed-form approximation for the single-transmission coverage probability `P_c`. -/
def coverageProbFormula (R h θ w : ℝ) (kHat : ℕ) : ℝ :=
  (θ / (R ^ 2 * w)) *
    ∑ i ∈ Finset.range kHat,
      (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
        TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ)

/-- Unfolding lemma for `coverageProbFormula`. -/
theorem coverageProbFormula_def (R h θ w : ℝ) (kHat : ℕ) :
    coverageProbFormula R h θ w kHat =
      (θ / (R ^ 2 * w)) *
        ∑ i ∈ Finset.range kHat,
          (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ) :=
  rfl

/-- Closed-form approximation for the `l`-round Code Combining coverage probability `P_{c,l}`. -/
def ccCoverageProbFormula (R h θ w : ℝ) (l kHat : ℕ) : ℝ :=
  coverageProbFormula R h θ w (l * kHat)

/-- Unfolding lemma for `ccCoverageProbFormula`. -/
theorem ccCoverageProbFormula_def (R h θ w : ℝ) (l kHat : ℕ) :
    ccCoverageProbFormula R h θ w l kHat = coverageProbFormula R h θ w (l * kHat) :=
  rfl

end Papers.arxiv_2208_06016
