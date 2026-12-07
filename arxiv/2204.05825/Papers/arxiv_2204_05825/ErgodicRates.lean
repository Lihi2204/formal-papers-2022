module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yue, Sotiris A. Tegos, Panagiotis D.
   Diamantoulakis, Zheng Ma, George K. Karagiannidis, "On the Ergodic Rate of Cognitive Radio
   Inspired Uplink Multiple Access", arXiv:2204.05825 (v3), https://arxiv.org/abs/2204.05825.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2204_05825.SystemModel

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import PaperLib.NumericalAnalysis.Quadrature.GaussLaguerre
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ergodic Rate Definitions and Event Decompositions

Formalizes Section III (, `eq. (10)`, and , `eq. (20)`) and the
ergodic-rate baselines of Section IV of Yue, Tegos, Diamantoulakis, Ma, and Karagiannidis
(`arXiv:2204.05825v3`):

* The joint product exponential SNR measure `(expMeasure rS).prod (expMeasure rP)` and joint
  Rayleigh-fading density `g(x, y) = rS * rP * exp (-(rS * x)) * exp (-(rP * y))`.
* Linear-growth integrability bounds for all instantaneous rate functions (`CR-RSMA`, `CR-SIC`,
  `CSI`, and `QoS`) under the joint SNR distribution.
* Ergodic SU rates `ergodicRateRSMA`, `ergodicRateSIC`, `ergodicRateCSI`, and `ergodicRateQoS`.
* Exact event decompositions into truncated expectations `E{ · | A } = ∫_A · dP`:
  `crRsmaJ1 + crRsmaJ2 + crRsmaJ3 = ergodicRateRSMA` (, `eq. (10)`) and
  `crSicJ1 + crSicJ2 + crSicJ3 + crSicJ4 = ergodicRateSIC` (, `eq. (20)`),
  together with their double Lebesgue integral representations over `(0, ∞)²`.

## Main declarations

* `Papers.arxiv_2204_05825.jointSnrMeasure`, `Papers.arxiv_2204_05825.jointSnrDensity`,
  `Papers.arxiv_2204_05825.map_snrScale_prod_expMeasure_one`,
  `Papers.arxiv_2204_05825.prob_rsmaRegimes_add`,
  `Papers.arxiv_2204_05825.integral_jointSnrMeasure_eq_Ioi`.
* `Papers.arxiv_2204_05825.ergodicRateRSMA`, `Papers.arxiv_2204_05825.ergodicRateSIC`,
  `Papers.arxiv_2204_05825.ergodicRateCSI`, `Papers.arxiv_2204_05825.ergodicRateQoS`.
* `Papers.arxiv_2204_05825.crRsmaJ1`, `Papers.arxiv_2204_05825.crRsmaJ2`,
  `Papers.arxiv_2204_05825.crRsmaJ3`, `Papers.arxiv_2204_05825.ergodicRateRSMA_eq_add`.
* `Papers.arxiv_2204_05825.crSicJ1`, `Papers.arxiv_2204_05825.crSicJ2`,
  `Papers.arxiv_2204_05825.crSicJ3`, `Papers.arxiv_2204_05825.crSicJ4`,
  `Papers.arxiv_2204_05825.ergodicRateSIC_eq_add`.

## Source correspondence

* `ergodic.tex` (`arXiv:2204.05825v3`):
  - Section III-A (, `eq. (10)`): `map_snrScale_prod_expMeasure_one`,
    `prob_rsmaRegimes_add`, `ergodicRateRSMA`, `crRsmaJ1`, `crRsmaJ2`, `crRsmaJ3`,
    `ergodicRateRSMA_eq_add`.
  - Section III-B (, `eq. (20)`): `ergodicRateSIC`, `crSicJ1`, `crSicJ2`,
    `crSicJ3`, `crSicJ4`, `ergodicRateSIC_eq_add`.
  - Section IV (`CSI` and `QoS` ergodic benchmarks): `ergodicRateCSI`, `ergodicRateQoS`.

## Formalization notes

None in the definitions or decompositions of this module; see `Papers/arxiv_2204_05825/README.md`
(`## Formalization Notes`) for closed-form expressions in Theorem 1 (`eq. (11)–(13)`, `(17)–(19)`),
Theorem 2 (`eq. (22)`), and endpoint wording in Proposition 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05825

open MeasureTheory ProbabilityTheory Set

section JointMeasureAndIntegrability

/-- Joint distribution of the independent exponential SNRs `(γS, γP)` with rates `rS` and `rP`. -/
@[nolint defsWithUnderscore]
def jointSnrMeasure (rS rP : ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.expMeasure rS).prod (ProbabilityTheory.expMeasure rP)

/-- Definitional unfolding lemma for `jointSnrMeasure`. -/
lemma jointSnrMeasure_def (rS rP : ℝ) :
    jointSnrMeasure rS rP =
      (ProbabilityTheory.expMeasure rS).prod (ProbabilityTheory.expMeasure rP) :=
  jointSnrMeasure.eq_1 rS rP

/-- `jointSnrMeasure rS rP` is a probability measure whenever `0 < rS` and `0 < rP`. -/
lemma isProbabilityMeasure_jointSnrMeasure {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) :
    IsProbabilityMeasure (jointSnrMeasure rS rP) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  rw [jointSnrMeasure_def]
  infer_instance

/-- Scaling independent unit-rate exponential channel gains `(|h_S|², |h_P|²) ~ Exp(1) ⊗ Exp(1)`
by positive average gains `(γ0S * lS, γ0P * lP)` yields `jointSnrMeasure (snrRate γ0S lS)
(snrRate γ0P lP)`. -/
theorem map_snrScale_prod_expMeasure_one {γ0S lS γ0P lP : ℝ} (hγ0S : 0 < γ0S) (hlS : 0 < lS)
    (hγ0P : 0 < γ0P) (hlP : 0 < lP) :
    Measure.map (fun p : ℝ × ℝ ↦ (γ0S * lS * p.1, γ0P * lP * p.2))
        ((ProbabilityTheory.expMeasure 1).prod (ProbabilityTheory.expMeasure 1)) =
      jointSnrMeasure (snrRate γ0S lS) (snrRate γ0P lP) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [jointSnrMeasure_def, ← map_snrScale_expMeasure_one hγ0S hlS,
    ← map_snrScale_expMeasure_one hγ0P hlP]
  exact (Measure.map_prod_map (ProbabilityTheory.expMeasure 1) (ProbabilityTheory.expMeasure 1)
    (measurable_const_mul (γ0S * lS)) (measurable_const_mul (γ0P * lP))).symm

/-- Joint exponential PDF `g(x, y) = rS * rP * exp (-(rS * x)) * exp (-(rP * y))` on `(0, ∞)²`. -/
@[nolint defsWithUnderscore]
def jointSnrDensity (rS rP x y : ℝ) : ℝ :=
  rS * rP * Real.exp (-(rS * x)) * Real.exp (-(rP * y))

/-- Definitional unfolding lemma for `jointSnrDensity`. -/
lemma jointSnrDensity_def (rS rP x y : ℝ) :
    jointSnrDensity rS rP x y = rS * rP * Real.exp (-(rS * x)) * Real.exp (-(rP * y)) :=
  jointSnrDensity.eq_1 rS rP x y

/-- Positivity of `jointSnrDensity` for `0 < rS` and `0 < rP`. -/
lemma jointSnrDensity_pos {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) (x y : ℝ) :
    0 < jointSnrDensity rS rP x y := by
  rw [jointSnrDensity_def]
  positivity

/-- Nonnegativity of `jointSnrDensity` for `0 < rS` and `0 < rP`. -/
lemma jointSnrDensity_nonneg {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) (x y : ℝ) :
    0 ≤ jointSnrDensity rS rP x y :=
  (jointSnrDensity_pos hrS hrP x y).le

/-- Measurability of `p ↦ jointSnrDensity rS rP p.1 p.2`. -/
lemma measurable_jointSnrDensity (rS rP : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ jointSnrDensity rS rP p.1 p.2) := by
  simp_rw [jointSnrDensity_def]
  fun_prop

private lemma expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.expMeasure r (Set.Iic 0) = 0 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hreal : (ProbabilityTheory.expMeasure r).real (Set.Iic 0) = 0 := by
    rw [← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hr 0]
    simp
  rw [measureReal_def] at hreal
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)

private lemma expMeasure_singleton {r : ℝ} (a : ℝ) :
    ProbabilityTheory.expMeasure r {a} = 0 := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
  exact withDensity_absolutelyContinuous volume _ Real.volume_singleton

/-- Almost everywhere under `expMeasure r` (`0 < r`), `0 < x`. -/
lemma ae_pos_expMeasure {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂(ProbabilityTheory.expMeasure r), 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by
    ext x; simp [Set.mem_Iic, not_lt]
  rw [hset]
  exact expMeasure_Iic_zero hr

/-- Almost everywhere under `jointSnrMeasure rS rP` (`0 < rS`, `0 < rP`), `0 < p.1 ∧ 0 < p.2`. -/
lemma ae_pos_jointSnrMeasure {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) :
    ∀ᵐ p ∂(jointSnrMeasure rS rP), 0 < p.1 ∧ 0 < p.2 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  rw [jointSnrMeasure_def]
  have h1 : ∀ᵐ p : ℝ × ℝ ∂((ProbabilityTheory.expMeasure rS).prod
      (ProbabilityTheory.expMeasure rP)), 0 < p.1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
    filter_upwards [ae_pos_expMeasure hrS] with x hx
    exact ae_of_all _ fun _ ↦ hx
  have h2 : ∀ᵐ p : ℝ × ℝ ∂((ProbabilityTheory.expMeasure rS).prod
      (ProbabilityTheory.expMeasure rP)), 0 < p.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
    exact ae_of_all _ fun _ ↦ ae_pos_expMeasure hrP
  exact h1.and h2

/-- Almost everywhere under `jointSnrMeasure rS rP` (`0 < rS`, `0 < rP`), `p.2 ≠ θP`. -/
lemma ae_snd_ne_jointSnrMeasure {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) (θP : ℝ) :
    ∀ᵐ p ∂(jointSnrMeasure rS rP), p.2 ≠ θP := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  rw [jointSnrMeasure_def, ae_iff]
  have hmeas : MeasurableSet {p : ℝ × ℝ | ¬ p.2 ≠ θP} := by
    simpa [not_not] using measurableSet_eq_fun measurable_snd measurable_const
  rw [Measure.prod_apply hmeas]
  have hzero : (fun x : ℝ ↦ ProbabilityTheory.expMeasure rP
      (Prod.mk x ⁻¹' {p : ℝ × ℝ | ¬ p.2 ≠ θP})) = fun _ ↦ 0 := by
    ext x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | ¬ p.2 ≠ θP} = {θP} := by
      ext y; simp
    rw [hpre, expMeasure_singleton]
  rw [hzero, lintegral_zero]

/-- Reduction of an integrable expectation over `jointSnrMeasure rS rP` to an iterated Lebesgue
integral on `(0, ∞)` against `jointSnrDensity rS rP`. -/
theorem integral_jointSnrMeasure_eq_Ioi {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP)
    {f : ℝ → ℝ → ℝ} (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) (jointSnrMeasure rS rP)) :
    ∫ p : ℝ × ℝ, f p.1 p.2 ∂(jointSnrMeasure rS rP) =
      ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ),
        f x y * jointSnrDensity rS rP x y := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  rw [jointSnrMeasure_def] at hf ⊢
  rw [integral_prod _ hf, Quadrature.integral_expMeasure_eq_Ioi hrS]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [Quadrature.integral_expMeasure_eq_Ioi hrP, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [jointSnrDensity_def]
  ring

/-- Reduction of an integrable expectation over `jointSnrMeasure rS rP` to an iterated Lebesgue
integral in `(y, x)` order (`∫ y in Ioi 0, ∫ x in Ioi 0, ...`). -/
theorem integral_jointSnrMeasure_eq_Ioi_yx {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP)
    {f : ℝ → ℝ → ℝ} (hf : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) (jointSnrMeasure rS rP)) :
    ∫ p : ℝ × ℝ, f p.1 p.2 ∂(jointSnrMeasure rS rP) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ),
        f x y * jointSnrDensity rS rP x y := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  rw [jointSnrMeasure_def] at hf ⊢
  rw [integral_prod_symm _ hf, Quadrature.integral_expMeasure_eq_Ioi hrP]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [Quadrature.integral_expMeasure_eq_Ioi hrS, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [jointSnrDensity_def]
  ring

/-- Integrability of `p ↦ max p.1 0` under `jointSnrMeasure rS rP` (`0 < rS`, `0 < rP`). -/
lemma integrable_max_fst_jointSnrMeasure {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable (fun p : ℝ × ℝ ↦ max p.1 0) (jointSnrMeasure rS rP) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  have hint_exp : Integrable (fun x : ℝ ↦ max x 0) (ProbabilityTheory.expMeasure rS) := by
    have hIoi : IntegrableOn (fun x : ℝ ↦ x * (rS * Real.exp (-(rS * x)))) (Set.Ioi 0) := by
      have h0 : IntegrableOn (fun x : ℝ ↦ x ^ ((2 : ℝ) - 1) * Real.exp (-(rS * x)))
          (Set.Ioi 0) :=
        Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
          (s := 2) (c := rS) (a := 0) (by norm_num) hrS le_rfl
      have hmul : IntegrableOn (fun x : ℝ ↦ rS * (x ^ ((2 : ℝ) - 1) * Real.exp (-(rS * x))))
          (Set.Ioi 0) := h0.const_mul rS
      refine hmul.congr_fun (fun x (_ : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      ring
    rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
    have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 rS) :=
      ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal 1 rS)
    rw [integrable_withDensity_iff hmeas (by filter_upwards with _; exact ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : ℝ ↦ max x 0 * (ProbabilityTheory.gammaPDF 1 rS x).toReal) =ᵐ[volume]
        Set.indicator (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x * (rS * Real.exp (-(rS * x)))) := by
      filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x (hx : x ≠ 0)
      rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
      · rw [ProbabilityTheory.gammaPDF_of_neg hx_neg, ENNReal.toReal_zero, mul_zero,
          Set.indicator_of_notMem (by simp [hx_neg.le])]
      · rw [ProbabilityTheory.gammaPDF_of_nonneg hx_pos.le, ENNReal.toReal_ofReal (by positivity),
          Set.indicator_of_mem hx_pos, max_eq_left hx_pos.le]
        simp [Real.rpow_zero]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr hIoi).congr hcongr.symm
  rw [jointSnrMeasure_def]
  exact hint_exp.comp_fst (ProbabilityTheory.expMeasure rP)

/-- Integrability criterion on `jointSnrMeasure rS rP`: any `AEStronglyMeasurable` function bounded
a.e. by `C * max p.1 0` is integrable. -/
lemma integrable_of_bound_fst_jointSnrMeasure {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP)
    {f : ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (jointSnrMeasure rS rP))
    {C : ℝ} (hbd : ∀ᵐ p ∂(jointSnrMeasure rS rP), |f p| ≤ C * max p.1 0) :
    Integrable f (jointSnrMeasure rS rP) := by
  refine ((integrable_max_fst_jointSnrMeasure hrS hrP).const_mul C).mono' hf_meas ?_
  filter_upwards [hbd] with p hle
  simpa only [Real.norm_eq_abs] using hle

/-- Elementary linear upper bound on `B * log₂(1 + x)` for `0 ≤ B`, `0 ≤ x`. -/
lemma mul_logb_one_add_le {B x : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) :
    B * Real.logb 2 (1 + x) ≤ (B / Real.log 2) * x := by
  rw [Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  calc B * (Real.log (1 + x) / Real.log 2)
      = (B / Real.log 2) * Real.log (1 + x) := by ring
    _ ≤ (B / Real.log 2) * x :=
        mul_le_mul_of_nonneg_left hlog (div_nonneg hB hlog2.le)

/-- Nonnegativity and linear upper bound for `suRateRSMA` on `[0, ∞)²`. -/
lemma suRateRSMA_bounds {B θP γS γP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hγS : 0 ≤ γS) (hγP : 0 ≤ γP) :
    0 ≤ suRateRSMA B θP γS γP ∧ suRateRSMA B θP γS γP ≤ (B / Real.log 2) * γS := by
  rw [suRateRSMA_eq_piecewise hθP hγS hγP]
  have hlogb_le : B * Real.logb 2 (1 + γS) ≤ (B / Real.log 2) * γS :=
    mul_logb_one_add_le hB.le hγS
  split_ifs with hlt hmid
  · have hdiv : γS / (1 + γP) ≤ γS := div_le_self hγS (by linarith)
    have h0 : 0 ≤ B * Real.logb 2 (1 + γS / (1 + γP)) := by
      have hden : 0 ≤ 1 + γP := by linarith
      exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hγS hden]))
    have h1 : B * Real.logb 2 (1 + γS / (1 + γP)) ≤ B * Real.logb 2 (1 + γS) :=
      mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)) hB.le
    exact ⟨h0, h1.trans hlogb_le⟩
  · have hlo : 1 ≤ (1 + γS + γP) / (1 + θP) :=
      (one_le_div (by linarith)).mpr (by linarith [not_lt.mp hlt])
    have hhi : (1 + γS + γP) / (1 + θP) ≤ 1 + γS := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h0 : 0 ≤ B * Real.logb 2 ((1 + γS + γP) / (1 + θP)) :=
      mul_nonneg hB.le (Real.logb_nonneg (by norm_num) hlo)
    have h1 : B * Real.logb 2 ((1 + γS + γP) / (1 + θP)) ≤ B * Real.logb 2 (1 + γS) :=
      mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) (by positivity) hhi) hB.le
    exact ⟨h0, h1.trans hlogb_le⟩
  · exact ⟨mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith)), hlogb_le⟩

private lemma measurable_mul_logb2 {f : ℝ × ℝ → ℝ} (hf : Measurable f) (B : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ B * Real.logb 2 (f p)) := by
  have hrew : (fun p : ℝ × ℝ ↦ B * Real.logb 2 (f p)) =
      fun p : ℝ × ℝ ↦ B * (Real.log (f p) / Real.log 2) := by
    ext p; rw [Real.logb]
  rw [hrew]
  exact measurable_const.mul ((Real.measurable_log.comp hf).div_const _)

/-- Measurability of `p ↦ suRateRSMA B θP p.1 p.2`. -/
lemma measurable_suRateRSMA (B θP : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ suRateRSMA B θP p.1 p.2) := by
  have hα : Measurable (fun p : ℝ × ℝ ↦ rsmaAlpha θP p.1 p.2) := by
    simp_rw [rsmaAlpha_def]
    refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const ?_)
    · exact measurableSet_le measurable_const
        (measurable_snd.div (measurable_fst.add measurable_const))
    · exact measurableSet_lt measurable_snd measurable_const
    · fun_prop
  simp_rw [suRateRSMA_def]
  exact (measurable_mul_logb2 (by fun_prop) B).add (measurable_mul_logb2 (by fun_prop) B)

/-- Measurability of `p ↦ suRateSIC B θP p.1 p.2`. -/
lemma measurable_suRateSIC (B θP : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ suRateSIC B θP p.1 p.2) := by
  have hc : Measurable (fun p : ℝ × ℝ ↦ sicPowerFactor θP p.1 p.2) := by
    simp_rw [sicPowerFactor_def]
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.mul (measurable_fst.add measurable_const)))
  have hcond : MeasurableSet {p : ℝ × ℝ |
      p.2 ≤ θP ∨ (θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1)} := by
    have hfst : Measurable (fun p : ℝ × ℝ ↦ p.1) := measurable_fst
    have hsnd : Measurable (fun p : ℝ × ℝ ↦ p.2) := measurable_snd
    have hθ : Measurable (fun _ : ℝ × ℝ ↦ θP) := measurable_const
    exact (measurableSet_le hsnd hθ).union
      ((measurableSet_lt hθ hsnd).inter
        (measurableSet_lt ((hsnd.div_const θP).sub measurable_const)
          (hfst.div (measurable_const.add hsnd))))
  have hrew : (fun p : ℝ × ℝ ↦ suRateSIC B θP p.1 p.2) =
      fun p : ℝ × ℝ ↦
        if p.2 ≤ θP ∨ (θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1) then
          B * Real.logb 2 (1 + p.1 / (1 + p.2))
        else B * Real.logb 2 (1 + sicPowerFactor θP p.1 p.2 * p.1) := by
    ext p
    rw [suRateSIC_def, sicDecodingOrder_def]
    split_ifs <;> simp [suRateSICWithOrder_def]
  rw [hrew]
  exact Measurable.ite hcond (measurable_mul_logb2 (by fun_prop) B)
    (measurable_mul_logb2 (by fun_prop) B)

/-- Measurability of `p ↦ suRateCSI B p.1 p.2`. -/
lemma measurable_suRateCSI (B : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ suRateCSI B p.1 p.2) := by
  simp_rw [suRateCSI_def]
  exact measurable_mul_logb2 (by fun_prop) B

/-- Measurability of `p ↦ suRateQoS B θP p.1 p.2`. -/
lemma measurable_suRateQoS (B θP : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ suRateQoS B θP p.1 p.2) := by
  simp_rw [suRateQoS_def]
  refine Measurable.ite ?_ (measurable_mul_logb2 (by fun_prop) B) measurable_const
  exact measurableSet_lt (measurable_const.mul (measurable_fst.add measurable_const)) measurable_snd

/-- Integrability of `suRateRSMA` under `jointSnrMeasure rS rP`. -/
lemma integrable_suRateRSMA_jointSnrMeasure {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable (fun p : ℝ × ℝ ↦ suRateRSMA B θP p.1 p.2) (jointSnrMeasure rS rP) := by
  refine integrable_of_bound_fst_jointSnrMeasure hrS hrP
    (measurable_suRateRSMA B θP).aestronglyMeasurable (C := B / Real.log 2) ?_
  filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
  have hbd := suRateRSMA_bounds hB hθP hp.1.le hp.2.le
  rw [abs_of_nonneg hbd.1, max_eq_left hp.1.le]
  exact hbd.2

/-- Integrability of `suRateSIC` under `jointSnrMeasure rS rP`. -/
lemma integrable_suRateSIC_jointSnrMeasure {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable (fun p : ℝ × ℝ ↦ suRateSIC B θP p.1 p.2) (jointSnrMeasure rS rP) := by
  refine integrable_of_bound_fst_jointSnrMeasure hrS hrP
    (measurable_suRateSIC B θP).aestronglyMeasurable (C := B / Real.log 2) ?_
  filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
  have hle_rsma := suRateSIC_le_suRateRSMA hB hθP hp.1.le hp.2.le
  have hbd := suRateRSMA_bounds hB hθP hp.1.le hp.2.le
  have h0 : 0 ≤ suRateSIC B θP p.1 p.2 := by
    have hden : 0 ≤ 1 + p.2 := by linarith [hp.2]
    rw [suRateSIC_eq_piecewise hθP hp.1.le]
    split_ifs
    · exact mul_nonneg hB.le
        (Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hp.1.le hden]))
    · exact mul_nonneg hB.le
        (Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hp.1.le hden]))
    · exact mul_nonneg hB.le
        (Real.logb_nonneg (by norm_num) ((one_le_div hθP).mpr (not_le.mp ‹_›).le))
    · exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith))
  rw [abs_of_nonneg h0, max_eq_left hp.1.le]
  exact hle_rsma.trans hbd.2

/-- Integrability of `suRateCSI` under `jointSnrMeasure rS rP`. -/
lemma integrable_suRateCSI_jointSnrMeasure {B rS rP : ℝ} (hB : 0 < B)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable (fun p : ℝ × ℝ ↦ suRateCSI B p.1 p.2) (jointSnrMeasure rS rP) := by
  refine integrable_of_bound_fst_jointSnrMeasure hrS hrP
    (measurable_suRateCSI B).aestronglyMeasurable (C := B / Real.log 2) ?_
  filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
  have hle := suRateCSI_le_suRateSIC hB one_pos hp.1.le (γP := p.2)
  have hbd := suRateRSMA_bounds hB one_pos hp.1.le hp.2.le
  have h0 : 0 ≤ suRateCSI B p.1 p.2 := by
    have hden : 0 ≤ 1 + p.2 := by linarith [hp.2]
    rw [suRateCSI_def]
    exact mul_nonneg hB.le
      (Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hp.1.le hden]))
  rw [abs_of_nonneg h0, max_eq_left hp.1.le]
  exact (hle.trans (suRateSIC_le_suRateRSMA hB one_pos hp.1.le hp.2.le)).trans hbd.2

/-- Integrability of `suRateQoS` under `jointSnrMeasure rS rP`. -/
lemma integrable_suRateQoS_jointSnrMeasure {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable (fun p : ℝ × ℝ ↦ suRateQoS B θP p.1 p.2) (jointSnrMeasure rS rP) := by
  refine integrable_of_bound_fst_jointSnrMeasure hrS hrP
    (measurable_suRateQoS B θP).aestronglyMeasurable (C := B / Real.log 2) ?_
  filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
  have h0 : 0 ≤ suRateQoS B θP p.1 p.2 := by
    rw [suRateQoS_def]
    split_ifs
    · exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith))
    · exact le_rfl
  rw [abs_of_nonneg h0, max_eq_left hp.1.le]
  exact ((suRateQoS_le_suRateSIC hB hθP hp.1.le hp.2.le).trans
    (suRateSIC_le_suRateRSMA hB hθP hp.1.le hp.2.le)).trans
    (suRateRSMA_bounds hB hθP hp.1.le hp.2.le).2

end JointMeasureAndIntegrability

section ErgodicRatesAndDecompositions

/-- Ergodic SU rate `C̄_R` of the CR-RSMA protocol. -/
@[nolint defsWithUnderscore]
def ergodicRateRSMA (B θP rS rP : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, suRateRSMA B θP p.1 p.2 ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `ergodicRateRSMA`. -/
lemma ergodicRateRSMA_def (B θP rS rP : ℝ) :
    ergodicRateRSMA B θP rS rP =
      ∫ p : ℝ × ℝ, suRateRSMA B θP p.1 p.2 ∂(jointSnrMeasure rS rP) :=
  ergodicRateRSMA.eq_1 B θP rS rP

/-- Ergodic SU rate `C̄_S` of the CR-SIC protocol. -/
@[nolint defsWithUnderscore]
def ergodicRateSIC (B θP rS rP : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, suRateSIC B θP p.1 p.2 ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `ergodicRateSIC`. -/
lemma ergodicRateSIC_def (B θP rS rP : ℝ) :
    ergodicRateSIC B θP rS rP =
      ∫ p : ℝ × ℝ, suRateSIC B θP p.1 p.2 ∂(jointSnrMeasure rS rP) :=
  ergodicRateSIC.eq_1 B θP rS rP

/-- Ergodic SU rate `C̄_C` of the conventional CSI-based NOMA baseline. -/
@[nolint defsWithUnderscore]
def ergodicRateCSI (B rS rP : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, suRateCSI B p.1 p.2 ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `ergodicRateCSI`. -/
lemma ergodicRateCSI_def (B rS rP : ℝ) :
    ergodicRateCSI B rS rP =
      ∫ p : ℝ × ℝ, suRateCSI B p.1 p.2 ∂(jointSnrMeasure rS rP) :=
  ergodicRateCSI.eq_1 B rS rP

/-- Ergodic SU rate `C̄_Q` of the conventional QoS-based NOMA baseline. -/
@[nolint defsWithUnderscore]
def ergodicRateQoS (B θP rS rP : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, suRateQoS B θP p.1 p.2 ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `ergodicRateQoS`. -/
lemma ergodicRateQoS_def (B θP rS rP : ℝ) :
    ergodicRateQoS B θP rS rP =
      ∫ p : ℝ × ℝ, suRateQoS B θP p.1 p.2 ∂(jointSnrMeasure rS rP) :=
  ergodicRateQoS.eq_1 B θP rS rP

/-- First event integral `C̄_{R,J1}` (`E{ B log₂(1 + γS/(1+γP)) | γP < θP }`), denoting the
truncated expectation over `{γP < θP}`. -/
@[nolint defsWithUnderscore]
def crRsmaJ1 (B θP rS rP : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | p.2 < θP}, B * Real.logb 2 (1 + p.1 / (1 + p.2)) ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `crRsmaJ1`. -/
lemma crRsmaJ1_def (B θP rS rP : ℝ) :
    crRsmaJ1 B θP rS rP =
      ∫ p in {p : ℝ × ℝ | p.2 < θP},
        B * Real.logb 2 (1 + p.1 / (1 + p.2)) ∂(jointSnrMeasure rS rP) :=
  crRsmaJ1.eq_1 B θP rS rP

/-- Second event integral `C̄_{R,J2}`
(`E{ B log₂((1 + γS + γP)/(1 + θP)) | θP ≤ γP < θP(1 + γS) }`),
denoting the truncated expectation over `{θP ≤ γP < θP (1 + γS)}`. -/
@[nolint defsWithUnderscore]
def crRsmaJ2 (B θP rS rP : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)},
    B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP)) ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `crRsmaJ2`. -/
lemma crRsmaJ2_def (B θP rS rP : ℝ) :
    crRsmaJ2 B θP rS rP =
      ∫ p in {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)},
        B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP)) ∂(jointSnrMeasure rS rP) :=
  crRsmaJ2.eq_1 B θP rS rP

/-- Third event integral `C̄_{R,J3}` (`E{ B log₂(1 + γS) | γP ≥ θP(1 + γS) }`), denoting the
truncated expectation over `{γP ≥ θP (1 + γS)}`. -/
@[nolint defsWithUnderscore]
def crRsmaJ3 (B θP rS rP : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | θP * (1 + p.1) ≤ p.2},
    B * Real.logb 2 (1 + p.1) ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `crRsmaJ3`. -/
lemma crRsmaJ3_def (B θP rS rP : ℝ) :
    crRsmaJ3 B θP rS rP =
      ∫ p in {p : ℝ × ℝ | θP * (1 + p.1) ≤ p.2},
        B * Real.logb 2 (1 + p.1) ∂(jointSnrMeasure rS rP) :=
  crRsmaJ3.eq_1 B θP rS rP

/-- First event integral `C̄_{S,J1}` of CR-SIC (identical to `crRsmaJ1`). -/
@[nolint defsWithUnderscore]
def crSicJ1 (B θP rS rP : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | p.2 < θP}, B * Real.logb 2 (1 + p.1 / (1 + p.2)) ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `crSicJ1`. -/
lemma crSicJ1_def (B θP rS rP : ℝ) :
    crSicJ1 B θP rS rP =
      ∫ p in {p : ℝ × ℝ | p.2 < θP},
        B * Real.logb 2 (1 + p.1 / (1 + p.2)) ∂(jointSnrMeasure rS rP) :=
  crSicJ1.eq_1 B θP rS rP

/-- Exact equality `crSicJ1 = crRsmaJ1`. -/
lemma crSicJ1_eq_crRsmaJ1 (B θP rS rP : ℝ) :
    crSicJ1 B θP rS rP = crRsmaJ1 B θP rS rP := by
  rw [crSicJ1_def, crRsmaJ1_def]

/-- Second event integral `C̄_{S,J2}` of CR-SIC:
`E{ B log₂(γP / θP) | θP ≤ γP < θP (1 + γS), γS / (1 + γP) ≤ γP / θP - 1 }`. -/
@[nolint defsWithUnderscore]
def crSicJ2 (B θP rS rP : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 / (1 + p.2) ≤ p.2 / θP - 1},
    B * Real.logb 2 (p.2 / θP) ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `crSicJ2`. -/
lemma crSicJ2_def (B θP rS rP : ℝ) :
    crSicJ2 B θP rS rP =
      ∫ p in {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 / (1 + p.2) ≤ p.2 / θP - 1},
        B * Real.logb 2 (p.2 / θP) ∂(jointSnrMeasure rS rP) :=
  crSicJ2.eq_1 B θP rS rP

/-- Third event integral `C̄_{S,J3}` of CR-SIC:
`E{ B log₂(1 + γS / (1 + γP)) | γS / (1 + γP) > γP / θP - 1, γP > θP }`. -/
@[nolint defsWithUnderscore]
def crSicJ3 (B θP rS rP : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1},
    B * Real.logb 2 (1 + p.1 / (1 + p.2)) ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `crSicJ3`. -/
lemma crSicJ3_def (B θP rS rP : ℝ) :
    crSicJ3 B θP rS rP =
      ∫ p in {p : ℝ × ℝ | θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1},
        B * Real.logb 2 (1 + p.1 / (1 + p.2)) ∂(jointSnrMeasure rS rP) :=
  crSicJ3.eq_1 B θP rS rP

/-- Fourth event integral `C̄_{S,J4}` of CR-SIC (identical to `crRsmaJ3`). -/
@[nolint defsWithUnderscore]
def crSicJ4 (B θP rS rP : ℝ) : ℝ :=
  ∫ p in {p : ℝ × ℝ | θP * (1 + p.1) ≤ p.2},
    B * Real.logb 2 (1 + p.1) ∂(jointSnrMeasure rS rP)

/-- Definitional unfolding lemma for `crSicJ4`. -/
lemma crSicJ4_def (B θP rS rP : ℝ) :
    crSicJ4 B θP rS rP =
      ∫ p in {p : ℝ × ℝ | θP * (1 + p.1) ≤ p.2},
        B * Real.logb 2 (1 + p.1) ∂(jointSnrMeasure rS rP) :=
  crSicJ4.eq_1 B θP rS rP

/-- Exact equality `crSicJ4 = crRsmaJ3`. -/
lemma crSicJ4_eq_crRsmaJ3 (B θP rS rP : ℝ) :
    crSicJ4 B θP rS rP = crRsmaJ3 B θP rS rP := by
  rw [crSicJ4_def, crRsmaJ3_def]

private lemma integrable_indicator_of_bound_fst {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hbd : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → p ∈ S → |f p| ≤ C * p.1) :
    Integrable (S.indicator f) (jointSnrMeasure rS rP) := by
  refine integrable_of_bound_fst_jointSnrMeasure hrS hrP (hf.indicator hS).aestronglyMeasurable
    (C := max C 0) ?_
  filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
  rw [max_eq_left hp.1.le]
  by_cases hpS : p ∈ S
  · rw [Set.indicator_of_mem hpS]
    exact (hbd p hp.1 hp.2 hpS).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hp.1.le)
  · rw [Set.indicator_of_notMem hpS, abs_zero]
    exact mul_nonneg (le_max_right C 0) hp.1.le

private lemma integrable_crRsmaJ1_ind {B θP rS rP : ℝ} (hB : 0 < B) (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable ({p : ℝ × ℝ | p.2 < θP}.indicator
      (fun p ↦ B * Real.logb 2 (1 + p.1 / (1 + p.2)))) (jointSnrMeasure rS rP) := by
  refine integrable_indicator_of_bound_fst hrS hrP
    (measurableSet_lt measurable_snd measurable_const)
    (measurable_mul_logb2 (by fun_prop) B) (C := B / Real.log 2) fun p hp1 hp2 _ ↦ ?_
  have hden : 0 ≤ 1 + p.2 := by linarith
  have h0 : 0 ≤ B * Real.logb 2 (1 + p.1 / (1 + p.2)) := mul_nonneg hB.le
    (Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hp1.le hden]))
  rw [abs_of_nonneg h0]
  have hle : 1 + p.1 / (1 + p.2) ≤ 1 + p.1 := by
    linarith [div_le_self hp1.le (by linarith : 1 ≤ 1 + p.2)]
  exact (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by positivity) hle)
    hB.le).trans (mul_logb_one_add_le hB.le hp1.le)

private lemma integrable_crRsmaJ2_ind {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable ({p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)}.indicator
      (fun p ↦ B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP)))) (jointSnrMeasure rS rP) := by
  refine integrable_indicator_of_bound_fst hrS hrP
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd
        (measurable_const.mul (measurable_const.add measurable_fst))))
    (measurable_mul_logb2 (by fun_prop) B) (C := B / Real.log 2) fun p hp1 _ hpS ↦ ?_
  have hpS1 : θP ≤ p.2 := hpS.1
  have hpS2 : p.2 < θP * (1 + p.1) := hpS.2
  have hlo : 1 ≤ (1 + p.1 + p.2) / (1 + θP) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hhi : (1 + p.1 + p.2) / (1 + θP) ≤ 1 + p.1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h0 : 0 ≤ B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP)) :=
    mul_nonneg hB.le (Real.logb_nonneg (by norm_num) hlo)
  rw [abs_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by positivity) hhi)
    hB.le).trans (mul_logb_one_add_le hB.le hp1.le)

private lemma integrable_crRsmaJ3_ind {B θP rS rP : ℝ} (hB : 0 < B) (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable ({p : ℝ × ℝ | θP * (1 + p.1) ≤ p.2}.indicator
      (fun p ↦ B * Real.logb 2 (1 + p.1))) (jointSnrMeasure rS rP) := by
  refine integrable_indicator_of_bound_fst hrS hrP
    (measurableSet_le (measurable_const.mul (measurable_const.add measurable_fst)) measurable_snd)
    (measurable_mul_logb2 (by fun_prop) B) (C := B / Real.log 2) fun p hp1 _ _ ↦ ?_
  have h0 : 0 ≤ B * Real.logb 2 (1 + p.1) :=
    mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith))
  rw [abs_of_nonneg h0]
  exact mul_logb_one_add_le hB.le hp1.le

private lemma integrable_crSicJ2_ind {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable
      ({p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 / (1 + p.2) ≤ p.2 / θP - 1}.indicator
        (fun p ↦ B * Real.logb 2 (p.2 / θP))) (jointSnrMeasure rS rP) := by
  have hS2 : MeasurableSet {p : ℝ × ℝ |
      θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 / (1 + p.2) ≤ p.2 / θP - 1} :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd
          (measurable_const.mul (measurable_const.add measurable_fst))).inter
        (measurableSet_le (measurable_fst.div (measurable_const.add measurable_snd))
          ((measurable_snd.div_const θP).sub measurable_const)))
  refine integrable_indicator_of_bound_fst hrS hrP hS2
    (measurable_mul_logb2 (by fun_prop) B) (C := B / Real.log 2) fun p hp1 _ hpS ↦ ?_
  have h0 : 0 ≤ B * Real.logb 2 (p.2 / θP) :=
    mul_nonneg hB.le (Real.logb_nonneg (by norm_num) ((one_le_div hθP).mpr hpS.1))
  have hle : p.2 / θP ≤ 1 + p.1 := (div_le_iff₀ hθP).mpr (by linarith [hpS.2.1])
  rw [abs_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (div_pos (hθP.trans_le hpS.1) hθP) hle)
    hB.le).trans (mul_logb_one_add_le hB.le hp1.le)

private lemma integrable_crSicJ3_ind {B θP rS rP : ℝ} (hB : 0 < B)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Integrable ({p : ℝ × ℝ | θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1}.indicator
      (fun p ↦ B * Real.logb 2 (1 + p.1 / (1 + p.2)))) (jointSnrMeasure rS rP) := by
  have hS3 : MeasurableSet {p : ℝ × ℝ | θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1} :=
    (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ × ℝ ↦ θP))
        measurable_snd).inter
      (measurableSet_lt ((measurable_snd.div_const θP).sub measurable_const)
        (measurable_fst.div (measurable_const.add measurable_snd)))
  refine integrable_indicator_of_bound_fst hrS hrP hS3
    (measurable_mul_logb2 (by fun_prop) B) (C := B / Real.log 2) fun p hp1 hp2 _ ↦ ?_
  have hden : 0 ≤ 1 + p.2 := by linarith
  have h0 : 0 ≤ B * Real.logb 2 (1 + p.1 / (1 + p.2)) := mul_nonneg hB.le
    (Real.logb_nonneg (by norm_num) (by linarith [div_nonneg hp1.le hden]))
  rw [abs_of_nonneg h0]
  have hle : 1 + p.1 / (1 + p.2) ≤ 1 + p.1 := by
    linarith [div_le_self hp1.le (by linarith : 1 ≤ 1 + p.2)]
  exact (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by positivity) hle)
    hB.le).trans (mul_logb_one_add_le hB.le hp1.le)

/-- **CR-RSMA ergodic rate decomposition**:
`ergodicRateRSMA B θP rS rP = crRsmaJ1 B θP rS rP + crRsmaJ2 B θP rS rP + crRsmaJ3 B θP rS rP`. -/
theorem ergodicRateRSMA_eq_add {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateRSMA B θP rS rP =
      crRsmaJ1 B θP rS rP + crRsmaJ2 B θP rS rP + crRsmaJ3 B θP rS rP := by
  let S1 : Set (ℝ × ℝ) := {p | p.2 < θP}
  let S2 : Set (ℝ × ℝ) := {p | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)}
  let S3 : Set (ℝ × ℝ) := {p | θP * (1 + p.1) ≤ p.2}
  have hS1 : MeasurableSet S1 := measurableSet_lt measurable_snd measurable_const
  have hS2 : MeasurableSet S2 := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.mul (measurable_const.add measurable_fst)))
  have hS3 : MeasurableSet S3 :=
    measurableSet_le (measurable_const.mul (measurable_const.add measurable_fst)) measurable_snd
  let f1 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1 / (1 + p.2))
  let f2 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP))
  let f3 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1)
  have hint1 : Integrable (S1.indicator f1) (jointSnrMeasure rS rP) :=
    integrable_crRsmaJ1_ind (θP := θP) hB hrS hrP
  have hint2 : Integrable (S2.indicator f2) (jointSnrMeasure rS rP) :=
    integrable_crRsmaJ2_ind hB hθP hrS hrP
  have hint3 : Integrable (S3.indicator f3) (jointSnrMeasure rS rP) :=
    integrable_crRsmaJ3_ind (θP := θP) hB hrS hrP
  have hae : (fun p : ℝ × ℝ ↦ suRateRSMA B θP p.1 p.2) =ᵐ[jointSnrMeasure rS rP]
      fun p : ℝ × ℝ ↦ S1.indicator f1 p + S2.indicator f2 p + S3.indicator f3 p := by
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    rw [suRateRSMA_eq_piecewise hθP hp.1.le hp.2.le]
    by_cases h1 : p.2 < θP
    · have hp1 : p ∈ S1 := h1
      have hnot2 : p ∉ S2 := fun h ↦ h1.not_ge h.1
      have hnot3 : p ∉ S3 := fun h ↦ (not_le.mpr (lt_of_lt_of_le h1 (by nlinarith [hp.1]))) h
      simp only [h1, ↓reduceIte]
      rw [Set.indicator_of_mem hp1, Set.indicator_of_notMem hnot2,
        Set.indicator_of_notMem hnot3, add_zero, add_zero]
    · by_cases h2 : p.2 < θP * (1 + p.1)
      · have hp2 : p ∈ S2 := ⟨not_lt.mp h1, h2⟩
        have hnot1 : p ∉ S1 := h1
        have hnot3 : p ∉ S3 := fun h ↦ h2.not_ge h
        simp only [h1, h2, ↓reduceIte]
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hp2,
          Set.indicator_of_notMem hnot3, zero_add, add_zero]
      · have hp3 : p ∈ S3 := not_lt.mp h2
        have hnot1 : p ∉ S1 := h1
        have hnot2 : p ∉ S2 := fun h ↦ h2 h.2
        simp only [h1, h2, ↓reduceIte]
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
          Set.indicator_of_mem hp3, zero_add, zero_add]
  calc ergodicRateRSMA B θP rS rP
      = ∫ p : ℝ × ℝ, suRateRSMA B θP p.1 p.2 ∂jointSnrMeasure rS rP :=
        ergodicRateRSMA_def B θP rS rP
    _ = ∫ p : ℝ × ℝ, (S1.indicator f1 p + S2.indicator f2 p) + S3.indicator f3 p
          ∂jointSnrMeasure rS rP := integral_congr_ae hae
    _ = ∫ p : ℝ × ℝ, S1.indicator f1 p + S2.indicator f2 p ∂jointSnrMeasure rS rP +
          ∫ p : ℝ × ℝ, S3.indicator f3 p ∂jointSnrMeasure rS rP :=
        integral_add (hint1.add hint2) hint3
    _ = ∫ p : ℝ × ℝ, S1.indicator f1 p ∂jointSnrMeasure rS rP +
          ∫ p : ℝ × ℝ, S2.indicator f2 p ∂jointSnrMeasure rS rP +
          ∫ p : ℝ × ℝ, S3.indicator f3 p ∂jointSnrMeasure rS rP := by
        rw [integral_add hint1 hint2]
    _ = crRsmaJ1 B θP rS rP + crRsmaJ2 B θP rS rP + crRsmaJ3 B θP rS rP := by
        rw [crRsmaJ1_def, crRsmaJ2_def, crRsmaJ3_def, ← integral_indicator hS1,
          ← integral_indicator hS2, ← integral_indicator hS3]

/-- The three CR-RSMA SNR regimes `{γP < θP}`, `{θP ≤ γP < θP (1 + γS)}`, and
`{θP (1 + γS) ≤ γP}` partition the positive quadrant with total probability `1` under
`jointSnrMeasure rS rP` (`0 < θP`, `0 < rS`, `0 < rP`). -/
theorem prob_rsmaRegimes_add {θP rS rP : ℝ} (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP) :
    (jointSnrMeasure rS rP {p : ℝ × ℝ | p.2 < θP}).toReal +
      (jointSnrMeasure rS rP {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)}).toReal +
      (jointSnrMeasure rS rP {p : ℝ × ℝ | θP * (1 + p.1) ≤ p.2}).toReal = 1 := by
  have _ : IsProbabilityMeasure (jointSnrMeasure rS rP) :=
    isProbabilityMeasure_jointSnrMeasure hrS hrP
  let S1 : Set (ℝ × ℝ) := {p | p.2 < θP}
  let S2 : Set (ℝ × ℝ) := {p | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)}
  let S3 : Set (ℝ × ℝ) := {p | θP * (1 + p.1) ≤ p.2}
  have hS1 : MeasurableSet S1 := measurableSet_lt measurable_snd measurable_const
  have hS2 : MeasurableSet S2 := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.mul (measurable_const.add measurable_fst)))
  have hS3 : MeasurableSet S3 :=
    measurableSet_le (measurable_const.mul (measurable_const.add measurable_fst)) measurable_snd
  have hint1 : Integrable (S1.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (jointSnrMeasure rS rP) :=
    (integrable_const (1 : ℝ)).indicator hS1
  have hint2 : Integrable (S2.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (jointSnrMeasure rS rP) :=
    (integrable_const (1 : ℝ)).indicator hS2
  have hint3 : Integrable (S3.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (jointSnrMeasure rS rP) :=
    (integrable_const (1 : ℝ)).indicator hS3
  have hae : (fun p : ℝ × ℝ ↦ S1.indicator (fun _ ↦ (1 : ℝ)) p +
      S2.indicator (fun _ ↦ (1 : ℝ)) p + S3.indicator (fun _ ↦ (1 : ℝ)) p) =ᵐ[jointSnrMeasure rS rP]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    by_cases h1 : p.2 < θP
    · have hp1 : p ∈ S1 := h1
      have hnot2 : p ∉ S2 := fun h ↦ h1.not_ge h.1
      have hnot3 : p ∉ S3 := fun h ↦ (not_le.mpr (lt_of_lt_of_le h1 (by nlinarith [hp.1]))) h
      rw [Set.indicator_of_mem hp1, Set.indicator_of_notMem hnot2,
        Set.indicator_of_notMem hnot3, add_zero, add_zero]
    · by_cases h2 : p.2 < θP * (1 + p.1)
      · have hp2 : p ∈ S2 := ⟨not_lt.mp h1, h2⟩
        have hnot1 : p ∉ S1 := h1
        have hnot3 : p ∉ S3 := fun h ↦ h2.not_ge h
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hp2,
          Set.indicator_of_notMem hnot3, zero_add, add_zero]
      · have hp3 : p ∈ S3 := not_lt.mp h2
        have hnot1 : p ∉ S1 := h1
        have hnot2 : p ∉ S2 := fun h ↦ h2 h.2
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
          Set.indicator_of_mem hp3, zero_add, zero_add]
  have hint_sum :
      ∫ p : ℝ × ℝ, (S1.indicator (fun _ ↦ (1 : ℝ)) p +
        S2.indicator (fun _ ↦ (1 : ℝ)) p + S3.indicator (fun _ ↦ (1 : ℝ)) p)
        ∂jointSnrMeasure rS rP = 1 := by
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hint12 : Integrable (fun p : ℝ × ℝ ↦
      S1.indicator (fun _ ↦ (1 : ℝ)) p + S2.indicator (fun _ ↦ (1 : ℝ)) p)
      (jointSnrMeasure rS rP) := hint1.add hint2
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_indicator_const 1 hS1, integral_indicator_const 1 hS2,
    integral_indicator_const 1 hS3] at hint_sum
  simpa only [smul_eq_mul, mul_one, measureReal_def] using hint_sum

/-- **CR-SIC ergodic rate decomposition**:
`ergodicRateSIC B θP rS rP =
  crSicJ1 B θP rS rP + crSicJ2 B θP rS rP + crSicJ3 B θP rS rP + crSicJ4 B θP rS rP`. -/
theorem ergodicRateSIC_eq_add {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateSIC B θP rS rP =
      crSicJ1 B θP rS rP + crSicJ2 B θP rS rP + crSicJ3 B θP rS rP + crSicJ4 B θP rS rP := by
  let S1 : Set (ℝ × ℝ) := {p | p.2 < θP}
  let S2 : Set (ℝ × ℝ) := {p | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 / (1 + p.2) ≤ p.2 / θP - 1}
  let S3 : Set (ℝ × ℝ) := {p | θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1}
  let S4 : Set (ℝ × ℝ) := {p | θP * (1 + p.1) ≤ p.2}
  have hS1 : MeasurableSet S1 := measurableSet_lt measurable_snd measurable_const
  have hS2 : MeasurableSet S2 := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd
        (measurable_const.mul (measurable_const.add measurable_fst))).inter
      (measurableSet_le (measurable_fst.div (measurable_const.add measurable_snd))
        ((measurable_snd.div_const θP).sub measurable_const)))
  have hS3 : MeasurableSet S3 :=
    (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ × ℝ ↦ θP))
        measurable_snd).inter
      (measurableSet_lt ((measurable_snd.div_const θP).sub measurable_const)
        (measurable_fst.div (measurable_const.add measurable_snd)))
  have hS4 : MeasurableSet S4 :=
    measurableSet_le (measurable_const.mul (measurable_const.add measurable_fst)) measurable_snd
  let f1 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1 / (1 + p.2))
  let f2 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (p.2 / θP)
  let f4 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1)
  have hint1 : Integrable (S1.indicator f1) (jointSnrMeasure rS rP) :=
    integrable_crRsmaJ1_ind (θP := θP) hB hrS hrP
  have hint2 : Integrable (S2.indicator f2) (jointSnrMeasure rS rP) :=
    integrable_crSicJ2_ind hB hθP hrS hrP
  have hint3 : Integrable (S3.indicator f1) (jointSnrMeasure rS rP) :=
    integrable_crSicJ3_ind (θP := θP) hB hrS hrP
  have hint4 : Integrable (S4.indicator f4) (jointSnrMeasure rS rP) :=
    integrable_crRsmaJ3_ind (θP := θP) hB hrS hrP
  have hae : (fun p : ℝ × ℝ ↦ suRateSIC B θP p.1 p.2) =ᵐ[jointSnrMeasure rS rP]
      fun p : ℝ × ℝ ↦
        S1.indicator f1 p + S2.indicator f2 p + S3.indicator f1 p + S4.indicator f4 p := by
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP,
      ae_snd_ne_jointSnrMeasure hrS hrP θP] with p hp hne
    rw [suRateSIC_eq_piecewise hθP hp.1.le]
    by_cases h1 : p.2 < θP
    · have hle : p.2 ≤ θP := h1.le
      have hp1 : p ∈ S1 := h1
      have hnot2 : p ∉ S2 := fun h ↦ h1.not_ge h.1
      have hnot3 : p ∉ S3 := fun h ↦ h1.not_gt h.1
      have hnot4 : p ∉ S4 := fun h ↦ (not_le.mpr (lt_of_lt_of_le h1 (by nlinarith [hp.1]))) h
      simp only [hle, ↓reduceIte]
      rw [Set.indicator_of_mem hp1, Set.indicator_of_notMem hnot2,
        Set.indicator_of_notMem hnot3, Set.indicator_of_notMem hnot4, add_zero, add_zero,
        add_zero]
    · have hgt : θP < p.2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hne)
      have hnot_le : ¬ p.2 ≤ θP := not_le.mpr hgt
      have hnot1 : p ∉ S1 := h1
      by_cases hmid : p.2 < θP * (1 + p.1)
      · have hnot4 : p ∉ S4 := fun h ↦ hmid.not_ge h
        by_cases hcmp : p.1 / (1 + p.2) > p.2 / θP - 1
        · have hp3 : p ∈ S3 := ⟨hgt, hcmp⟩
          have hnot2 : p ∉ S2 := fun h ↦ hcmp.not_ge h.2.2
          simp only [hnot_le, hmid, hcmp, ↓reduceIte]
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
            Set.indicator_of_mem hp3, Set.indicator_of_notMem hnot4, zero_add, zero_add, add_zero]
        · have hp2 : p ∈ S2 := ⟨hgt.le, hmid, not_lt.mp hcmp⟩
          have hnot3 : p ∉ S3 := fun h ↦ hcmp h.2
          simp only [hnot_le, hmid, hcmp, ↓reduceIte]
          rw [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hp2,
            Set.indicator_of_notMem hnot3, Set.indicator_of_notMem hnot4,
            zero_add, add_zero, add_zero]
      · have hp4 : p ∈ S4 := not_lt.mp hmid
        have hnot2 : p ∉ S2 := fun h ↦ hmid h.2.1
        have hnot3 : p ∉ S3 := fun h ↦ by
          have hge : θP * (p.1 + 1) ≤ p.2 := by linarith [hp4]
          have h1' : p.1 ≤ p.2 / θP - 1 := by
            have : p.1 + 1 ≤ p.2 / θP := (le_div_iff₀ hθP).mpr (by linarith)
            linarith
          have h2' : p.1 / (1 + p.2) ≤ p.1 := div_le_self hp.1.le (by linarith [hp.2])
          linarith [h.2]
        simp only [hnot_le, hmid, ↓reduceIte]
        rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
          Set.indicator_of_notMem hnot3, Set.indicator_of_mem hp4, zero_add, zero_add, zero_add]
  calc ergodicRateSIC B θP rS rP
      = ∫ p : ℝ × ℝ, suRateSIC B θP p.1 p.2 ∂jointSnrMeasure rS rP :=
        ergodicRateSIC_def B θP rS rP
    _ = ∫ p : ℝ × ℝ, ((S1.indicator f1 p + S2.indicator f2 p) + S3.indicator f1 p) +
          S4.indicator f4 p ∂jointSnrMeasure rS rP := integral_congr_ae hae
    _ = ∫ p : ℝ × ℝ, (S1.indicator f1 p + S2.indicator f2 p) + S3.indicator f1 p
            ∂jointSnrMeasure rS rP +
          ∫ p : ℝ × ℝ, S4.indicator f4 p ∂jointSnrMeasure rS rP :=
        integral_add ((hint1.add hint2).add hint3) hint4
    _ = (∫ p : ℝ × ℝ, S1.indicator f1 p + S2.indicator f2 p ∂jointSnrMeasure rS rP +
            ∫ p : ℝ × ℝ, S3.indicator f1 p ∂jointSnrMeasure rS rP) +
          ∫ p : ℝ × ℝ, S4.indicator f4 p ∂jointSnrMeasure rS rP :=
        congrArg (· + _) (integral_add (hint1.add hint2) hint3)
    _ = ((∫ p : ℝ × ℝ, S1.indicator f1 p ∂jointSnrMeasure rS rP +
              ∫ p : ℝ × ℝ, S2.indicator f2 p ∂jointSnrMeasure rS rP) +
            ∫ p : ℝ × ℝ, S3.indicator f1 p ∂jointSnrMeasure rS rP) +
          ∫ p : ℝ × ℝ, S4.indicator f4 p ∂jointSnrMeasure rS rP :=
        congrArg (fun x ↦ (x + _) + _) (integral_add hint1 hint2)
    _ = crSicJ1 B θP rS rP + crSicJ2 B θP rS rP + crSicJ3 B θP rS rP + crSicJ4 B θP rS rP := by
        rw [crSicJ1_def, crSicJ2_def, crSicJ3_def, crSicJ4_def, ← integral_indicator hS1,
          ← integral_indicator hS2, ← integral_indicator hS3, ← integral_indicator hS4]

/-- Iterated Lebesgue integral representation of `crRsmaJ1` in `(x, y)` order over `(0, ∞)²`. -/
theorem crRsmaJ1_eq_Ioi {B θP rS rP : ℝ} (hB : 0 < B) (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ1 B θP rS rP =
      ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioo (0 : ℝ) θP,
        B * Real.logb 2 (1 + x / (1 + y)) * jointSnrDensity rS rP x y := by
  let S1 : Set (ℝ × ℝ) := {p | p.2 < θP}
  have hS1 : MeasurableSet S1 := measurableSet_lt measurable_snd measurable_const
  let f1 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1 / (1 + p.2))
  have hint1 := integrable_crRsmaJ1_ind (θP := θP) hB hrS hrP
  rw [crRsmaJ1_def, ← integral_indicator hS1]
  have hprod := integral_jointSnrMeasure_eq_Ioi hrS hrP
    (f := fun x y ↦ S1.indicator f1 (x, y)) hint1
  refine hprod.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_)
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; ext y
  by_cases hy0 : 0 < y <;> by_cases hyθ : y < θP
  · have hy_mem : y ∈ Set.Ioo (0 : ℝ) θP := ⟨hy0, hyθ⟩
    have hm : (x, y) ∈ S1 := hyθ
    rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hy_mem, Set.indicator_of_mem hm]
  · have hy_nmem : y ∉ Set.Ioo (0 : ℝ) θP := fun h ↦ hyθ h.2
    have hnm : (x, y) ∉ S1 := hyθ
    rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hy_nmem, Set.indicator_of_notMem hnm,
      zero_mul]
  · have hy_nmem : y ∉ Set.Ioo (0 : ℝ) θP := fun h ↦ hy0 h.1
    rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy_nmem]
  · have hy_nmem : y ∉ Set.Ioo (0 : ℝ) θP := fun h ↦ hy0 h.1
    rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hy_nmem]

/-- Iterated Lebesgue integral representation of `crRsmaJ1` in `(y, x)` order over `(0, ∞)²`. -/
theorem crRsmaJ1_eq_Ioi_yx {B θP rS rP : ℝ} (hB : 0 < B) (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ1 B θP rS rP =
      ∫ y in Set.Ioo (0 : ℝ) θP, ∫ x in Set.Ioi (0 : ℝ),
        B * Real.logb 2 (1 + x / (1 + y)) * jointSnrDensity rS rP x y := by
  let S1 : Set (ℝ × ℝ) := {p | p.2 < θP}
  have hS1 : MeasurableSet S1 := measurableSet_lt measurable_snd measurable_const
  let f1 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1 / (1 + p.2))
  have hint1 := integrable_crRsmaJ1_ind (θP := θP) hB hrS hrP
  rw [crRsmaJ1_def, ← integral_indicator hS1]
  have hprod := integral_jointSnrMeasure_eq_Ioi_yx hrS hrP
    (f := fun x y ↦ S1.indicator f1 (x, y)) hint1
  rw [hprod, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; ext y
  by_cases hy0 : 0 < y
  · by_cases hyθ : y < θP
    · have hm : y ∈ Set.Ioo (0 : ℝ) θP := ⟨hy0, hyθ⟩
      rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hm]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have hxy : (x, y) ∈ S1 := hyθ
      rw [Set.indicator_of_mem hxy]
    · have hnm : y ∉ Set.Ioo (0 : ℝ) θP := fun h ↦ hyθ h.2
      rw [Set.indicator_of_mem hy0, Set.indicator_of_notMem hnm]
      trans ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ)
      · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        have hxy : (x, y) ∉ S1 := hyθ
        rw [Set.indicator_of_notMem hxy, zero_mul]
      · simp
  · have hnm : y ∉ Set.Ioo (0 : ℝ) θP := fun h ↦ hy0 h.1
    rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hnm]

/-- Iterated Lebesgue integral representation of `crRsmaJ2` in `(y, x)` order. -/
theorem crRsmaJ2_eq_Ioi_yx {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ2 B θP rS rP =
      ∫ y in Set.Ioi θP, ∫ x in Set.Ioi (y / θP - 1),
        B * Real.logb 2 ((1 + x + y) / (1 + θP)) * jointSnrDensity rS rP x y := by
  let S2 : Set (ℝ × ℝ) := {p | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)}
  have hS2 : MeasurableSet S2 := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.mul (measurable_const.add measurable_fst)))
  let f2 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP))
  have hint2 := integrable_crRsmaJ2_ind hB hθP hrS hrP
  rw [crRsmaJ2_def, ← integral_indicator hS2]
  have hprod := integral_jointSnrMeasure_eq_Ioi_yx hrS hrP
    (f := fun x y ↦ S2.indicator f2 (x, y)) hint2
  rw [hprod, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hae_y : Set.indicator (Set.Ioi (0 : ℝ)) (fun y ↦ ∫ x in Set.Ioi (0 : ℝ),
        S2.indicator f2 (x, y) * jointSnrDensity rS rP x y) =ᵐ[volume]
      Set.indicator (Set.Ioi θP) (fun y ↦ ∫ x in Set.Ioi (y / θP - 1),
        B * Real.logb 2 ((1 + x + y) / (1 + θP)) * jointSnrDensity rS rP x y) := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := θP))] with y (hyne : y ≠ θP)
    by_cases hy0 : 0 < y
    · rw [Set.indicator_of_mem hy0]
      rcases lt_or_gt_of_ne hyne with hlt | hgt
      · have hnot : y ∉ Set.Ioi θP := not_lt.mpr hlt.le
        rw [Set.indicator_of_notMem hnot]
        trans ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ)
        · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          have hnot2 : (x, y) ∉ S2 := fun h ↦ hlt.not_ge h.1
          rw [Set.indicator_of_notMem hnot2, zero_mul]
        · simp
      · rw [Set.indicator_of_mem hgt]
        have hpos_a : 0 < y / θP - 1 := sub_pos.mpr ((one_lt_div hθP).mpr hgt)
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        congr 1; ext x
        by_cases hx0 : 0 < x
        · by_cases hx_gt : y / θP - 1 < x
          · have hmem2 : (x, y) ∈ S2 := ⟨hgt.le, by rw [← div_lt_iff₀' hθP]; linarith⟩
            have hx_mem : x ∈ Set.Ioi (y / θP - 1) := hx_gt
            rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx_mem, Set.indicator_of_mem hmem2]
          · have hnot2 : (x, y) ∉ S2 := fun h ↦ hx_gt (by
              have : y / θP < 1 + x := (div_lt_iff₀' hθP).mpr h.2
              linarith)
            have hx_nmem : x ∉ Set.Ioi (y / θP - 1) := hx_gt
            rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx_nmem,
              Set.indicator_of_notMem hnot2, zero_mul]
        · have hnot_gt : x ∉ Set.Ioi (y / θP - 1) := fun h ↦ hx0 (hpos_a.trans h)
          rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hnot_gt]
    · have hnot : y ∉ Set.Ioi θP := fun h ↦ hy0 (hθP.trans h)
      rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hnot]
  exact integral_congr_ae hae_y

/-- Iterated Lebesgue integral representation of `crRsmaJ3` over `(0, ∞)²`. -/
theorem crRsmaJ3_eq_Ioi {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crRsmaJ3 B θP rS rP =
      ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (θP * (1 + x)),
        B * Real.logb 2 (1 + x) * jointSnrDensity rS rP x y := by
  let S3 : Set (ℝ × ℝ) := {p | θP * (1 + p.1) ≤ p.2}
  have hS3 : MeasurableSet S3 :=
    measurableSet_le (measurable_const.mul (measurable_const.add measurable_fst)) measurable_snd
  let f3 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1)
  have hint3 := integrable_crRsmaJ3_ind (θP := θP) hB hrS hrP
  rw [crRsmaJ3_def, ← integral_indicator hS3]
  have hprod := integral_jointSnrMeasure_eq_Ioi hrS hrP
    (f := fun x y ↦ S3.indicator f3 (x, y)) hint3
  refine hprod.trans (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
  have hpos_b : 0 < θP * (1 + x) := mul_pos hθP (by linarith)
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := θP * (1 + x)))]
    with y (hyne : y ≠ θP * (1 + x))
  by_cases hy0 : 0 < y
  · rw [Set.indicator_of_mem hy0]
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · have hnot3 : (x, y) ∉ S3 := not_le.mpr hlt
      have hnot_y : y ∉ Set.Ioi (θP * (1 + x)) := not_lt.mpr hlt.le
      rw [Set.indicator_of_notMem hnot3, Set.indicator_of_notMem hnot_y, zero_mul]
    · have hmem3 : (x, y) ∈ S3 := hgt.le
      have hy_mem : y ∈ Set.Ioi (θP * (1 + x)) := hgt
      rw [Set.indicator_of_mem hmem3, Set.indicator_of_mem hy_mem]
  · have hnot_y : y ∉ Set.Ioi (θP * (1 + x)) := fun h ↦ hy0 (hpos_b.trans h)
    rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hnot_y]

/-- Iterated Lebesgue integral representation of `crSicJ2` in `(x, y)` order over `(0, ∞)²`. -/
theorem crSicJ2_eq_Ioi {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ2 B θP rS rP =
      ∫ x in Set.Ioi (0 : ℝ),
        ∫ y in {y : ℝ | θP ≤ y ∧ y < θP * (1 + x) ∧ x / (1 + y) ≤ y / θP - 1},
          B * Real.logb 2 (y / θP) * jointSnrDensity rS rP x y := by
  let S2 : Set (ℝ × ℝ) := {p | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 / (1 + p.2) ≤ p.2 / θP - 1}
  have hS2 : MeasurableSet S2 := (measurableSet_le measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd
        (measurable_const.mul (measurable_const.add measurable_fst))).inter
      (measurableSet_le (measurable_fst.div (measurable_const.add measurable_snd))
        ((measurable_snd.div_const θP).sub measurable_const)))
  let f2 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (p.2 / θP)
  have hint2 := integrable_crSicJ2_ind hB hθP hrS hrP
  rw [crSicJ2_def, ← integral_indicator hS2]
  have hprod := integral_jointSnrMeasure_eq_Ioi hrS hrP
    (f := fun x y ↦ S2.indicator f2 (x, y)) hint2
  refine hprod.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_)
  let Ax : Set ℝ := {y : ℝ | θP ≤ y ∧ y < θP * (1 + x) ∧ x / (1 + y) ≤ y / θP - 1}
  have hAx : MeasurableSet Ax := (measurableSet_le measurable_const measurable_id).inter
    ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le (measurable_const.div (measurable_const.add measurable_id))
        ((measurable_id.div_const θP).sub measurable_const)))
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator hAx]
  congr 1; ext y
  by_cases hy0 : 0 < y
  · rw [Set.indicator_of_mem hy0]
    by_cases hyA : y ∈ Ax
    · have hm : (x, y) ∈ S2 := hyA
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hyA]
    · have hnm : (x, y) ∉ S2 := hyA
      rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hyA, zero_mul]
  · have hnm : y ∉ Ax := fun h ↦ hy0 (hθP.trans_le h.1)
    rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hnm]

/-- Iterated Lebesgue integral representation of `crSicJ3` in `(y, x)` order:
`∫ y in Ioi θP, ∫ x in Ioi ((1 + y) * (y / θP - 1)), ...`. -/
theorem crSicJ3_eq_Ioi_yx {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    crSicJ3 B θP rS rP =
      ∫ y in Set.Ioi θP, ∫ x in Set.Ioi ((1 + y) * (y / θP - 1)),
        B * Real.logb 2 (1 + x / (1 + y)) * jointSnrDensity rS rP x y := by
  let S3 : Set (ℝ × ℝ) := {p | θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1}
  have hS3 : MeasurableSet S3 :=
    (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ × ℝ ↦ θP))
        measurable_snd).inter
      (measurableSet_lt ((measurable_snd.div_const θP).sub measurable_const)
        (measurable_fst.div (measurable_const.add measurable_snd)))
  let f3 : ℝ × ℝ → ℝ := fun p ↦ B * Real.logb 2 (1 + p.1 / (1 + p.2))
  have hint3 := integrable_crSicJ3_ind (θP := θP) hB hrS hrP
  rw [crSicJ3_def, ← integral_indicator hS3]
  have hprod := integral_jointSnrMeasure_eq_Ioi_yx hrS hrP
    (f := fun x y ↦ S3.indicator f3 (x, y)) hint3
  rw [hprod, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1; ext y
  by_cases hy0 : 0 < y
  · rw [Set.indicator_of_mem hy0]
    by_cases hyθ : θP < y
    · rw [Set.indicator_of_mem hyθ]
      have hpos_th : 0 < (1 + y) * (y / θP - 1) :=
        mul_pos (by linarith) (sub_pos.mpr ((one_lt_div hθP).mpr hyθ))
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases hx0 : 0 < x
      · by_cases hx_gt : (1 + y) * (y / θP - 1) < x
        · have hm : (x, y) ∈ S3 := ⟨hyθ, (lt_div_iff₀' (by linarith : 0 < 1 + y)).mpr hx_gt⟩
          have hx_mem : x ∈ Set.Ioi ((1 + y) * (y / θP - 1)) := hx_gt
          rw [Set.indicator_of_mem hx0, Set.indicator_of_mem hx_mem, Set.indicator_of_mem hm]
        · have hnm : (x, y) ∉ S3 := fun h ↦ hx_gt ((lt_div_iff₀' (by linarith : 0 < 1 + y)).mp h.2)
          have hx_nmem : x ∉ Set.Ioi ((1 + y) * (y / θP - 1)) := hx_gt
          rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx_nmem,
            Set.indicator_of_notMem hnm, zero_mul]
      · have hnot : x ∉ Set.Ioi ((1 + y) * (y / θP - 1)) := fun h ↦ hx0 (hpos_th.trans h)
        rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hnot]
    · rw [Set.indicator_of_notMem hyθ]
      trans ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ)
      · refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        have hnm : (x, y) ∉ S3 := fun h ↦ hyθ h.1
        rw [Set.indicator_of_notMem hnm, zero_mul]
      · simp
  · have hnm : y ∉ Set.Ioi θP := fun h ↦ hy0 (hθP.trans h)
    rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hnm]

end ErgodicRatesAndDecompositions

end Papers.arxiv_2204_05825
