module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import PaperLib.InformationTheory.KullbackLeibler.Cauchy
import PaperLib.Probability.Distributions.CauchyTangent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Cauchy Location Score, Sample Median Density, and Kullback–Leibler Divergence

Analytic and probabilistic foundations for the Cauchy location family
`{cauchyMeasure θ 1 : θ ∈ ℝ}`:

1. **Single-observation Cauchy score and Fisher information**: the score function
   `cauchySingleScore θ x = 2 * (x - θ) / ((x - θ) ^ 2 + 1)`, its second moment `1 / 2`,
   differentiability in quadratic mean `HasScoreAt (fun s ↦ cauchyMeasure s 1) θ`, and
   parametric Fisher information `I₁ = 1 / 2`.
2. **Cauchy sample median density, order-statistic law, and variance threshold**: for odd sample
   size `n = 2 * k + 1`, the density `cauchyMedianPDFReal k θ`, its positivity and unit integral,
   its induced probability measure `cauchyMedianMeasure k θ`, identification with the `k`-th
   order statistic of `2 * k + 1` i.i.d. `cauchyMeasure θ 1` variables, and the sharp
   second-moment integrability threshold (`k ∈ {0, 1}` non-integrable vs. `2 ≤ k` integrable).
3. **Closed-form Cauchy Kullback–Leibler divergence**: unit-scale specialization of
   `PaperLib.InformationTheory.KullbackLeibler.Cauchy` giving absolute continuity,
   log-likelihood ratio identification and integrability, and the exact formula
   `klDiv (cauchyMeasure θ₁ 1) (cauchyMeasure θ₂ 1) = ENNReal.ofReal (log ((θ₁ - θ₂) ^ 2 + 4) -
   log 4)`.

## Main declarations

- `Papers.arxiv_2208_03630.cauchySingleScore`,
  `Papers.arxiv_2208_03630.integral_cauchySingleScore_sq`,
  `Papers.arxiv_2208_03630.hasScoreAt_cauchyMeasure`,
  `Papers.arxiv_2208_03630.fisherInfo_cauchyMeasure`
- `Papers.arxiv_2208_03630.cauchyMedianPDFReal`,
  `Papers.arxiv_2208_03630.cauchyMedianPDFReal_pos`,
  `Papers.arxiv_2208_03630.integral_cauchyMedianPDFReal_eq_one`,
  `Papers.arxiv_2208_03630.cauchyMedianMeasure`,
  `Papers.arxiv_2208_03630.instIsProbabilityMeasureCauchyMedianMeasure`,
  `Papers.arxiv_2208_03630.cauchyMedianMeasure_eq_map_orderStatistic`,
  `Papers.arxiv_2208_03630.not_integrable_sq_cauchyMedianPDFReal_zero`,
  `Papers.arxiv_2208_03630.not_integrable_sq_cauchyMedianPDFReal_one`,
  `Papers.arxiv_2208_03630.integrable_sq_cauchyMedianPDFReal_of_two_le`
- `Papers.arxiv_2208_03630.cauchyMeasure_absolutelyContinuous`,
  `Papers.arxiv_2208_03630.llr_cauchyMeasure_ae`,
  `Papers.arxiv_2208_03630.integrable_llr_cauchyMeasure`,
  `Papers.arxiv_2208_03630.klDiv_cauchyMeasure`,
  `Papers.arxiv_2208_03630.toReal_klDiv_cauchyMeasure`

## Source correspondence

- `m2rev1.tex` (arXiv:2208.03630), Section 7.3
  ("Cauchy Location Family" and Kullback–Leibler divergence formula).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_03630

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Single-Observation Cauchy Location Score and Fisher Information -/

section SingleObservationScore

/-- Single-observation location score function `2 * (x - θ) / ((x - θ) ^ 2 + 1)` for the
unit-scale Cauchy family. -/
noncomputable def cauchySingleScore (θ x : ℝ) : ℝ :=
  2 * (x - θ) / ((x - θ) ^ 2 + 1)

/-- Definitional unfolding of `cauchySingleScore`. -/
lemma cauchySingleScore_def (θ x : ℝ) :
    cauchySingleScore θ x = 2 * (x - θ) / ((x - θ) ^ 2 + 1) := by rfl

/-- Pointwise evaluation of `cauchySingleScore`. -/
@[simp, grind =]
theorem cauchySingleScore_apply (θ x : ℝ) :
    cauchySingleScore θ x = 2 * (x - θ) / ((x - θ) ^ 2 + 1) := by rfl

/-- Continuity of `cauchySingleScore θ`. -/
@[fun_prop]
theorem continuous_cauchySingleScore (θ : ℝ) : Continuous (cauchySingleScore θ) := by
  have hfun : cauchySingleScore θ = fun x ↦ 2 * (x - θ) / ((x - θ) ^ 2 + 1) :=
    funext (cauchySingleScore_apply θ)
  rw [hfun]
  exact Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity

/-- Measurability of `cauchySingleScore θ`. -/
@[fun_prop]
theorem measurable_cauchySingleScore (θ : ℝ) : Measurable (cauchySingleScore θ) :=
  (continuous_cauchySingleScore θ).measurable

/-- Pointwise bound `|cauchySingleScore θ x| ≤ 1`. -/
theorem abs_cauchySingleScore_le_one (θ x : ℝ) : |cauchySingleScore θ x| ≤ 1 := by
  rw [cauchySingleScore_apply, abs_div, abs_mul, abs_of_pos zero_lt_two,
    abs_of_pos (by positivity : 0 < (x - θ) ^ 2 + 1), div_le_one (by positivity)]
  nlinarith [sq_nonneg (|x - θ| - 1), sq_abs (x - θ)]

/-- Square-integrability of `cauchySingleScore θ` under `cauchyMeasure θ 1`. -/
theorem memLp_cauchySingleScore (θ : ℝ) :
    MemLp (cauchySingleScore θ) 2 (cauchyMeasure θ 1) := by
  refine MemLp.of_bound (continuous_cauchySingleScore θ).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  have h := abs_cauchySingleScore_le_one θ x
  rwa [Real.norm_eq_abs]

/-- The single-observation Cauchy score viewed as an element of `Lp ℝ 2 (cauchyMeasure θ 1)`. -/
noncomputable def cauchySingleScoreLp (θ : ℝ) : Lp ℝ 2 (cauchyMeasure θ 1) :=
  (memLp_cauchySingleScore θ).toLp (cauchySingleScore θ)

/-- Definitional unfolding of `cauchySingleScoreLp`. -/
lemma cauchySingleScoreLp_def (θ : ℝ) :
    cauchySingleScoreLp θ = (memLp_cauchySingleScore θ).toLp (cauchySingleScore θ) := by rfl

/-- Almost-everywhere equality between `cauchySingleScoreLp θ` and `cauchySingleScore θ`. -/
theorem cauchySingleScoreLp_ae_eq (θ : ℝ) :
    (cauchySingleScoreLp θ : ℝ → ℝ) =ᵐ[cauchyMeasure θ 1] cauchySingleScore θ :=
  (memLp_cauchySingleScore θ).coeFn_toLp

private lemma measurable_tan_real : Measurable Real.tan := by
  rw [show Real.tan = fun x : ℝ ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

private lemma cauchySingleScore_zero_tan_sq (u : ℝ) :
    cauchySingleScore 0 (Real.tan u) ^ 2 = (1 - Real.cos (4 * u)) / 2 := by
  rw [cauchySingleScore_apply, sub_zero]
  by_cases hcos : Real.cos u = 0
  · have hcos2 : Real.cos (2 * u) = -1 := by
      rw [Real.cos_two_mul, hcos]
      norm_num
    have hcos4 : Real.cos (4 * u) = 1 := by
      rw [show (4 : ℝ) * u = 2 * (2 * u) by ring, Real.cos_two_mul, hcos2]
      norm_num
    rw [Real.tan_eq_sin_div_cos, hcos, div_zero, mul_zero, zero_div, zero_pow two_ne_zero, hcos4]
    norm_num
  · have hdenom : Real.tan u ^ 2 + 1 = (Real.cos u ^ 2)⁻¹ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos]
      exact Real.sin_sq_add_cos_sq u
    have hval : 2 * Real.tan u / (Real.tan u ^ 2 + 1) = Real.sin (2 * u) := by
      rw [hdenom, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
      field_simp [hcos]
    rw [hval]
    have hcos4 := Real.cos_two_mul (2 * u)
    rw [show 2 * (2 * u) = 4 * u by ring] at hcos4
    linarith [Real.sin_sq_add_cos_sq (2 * u), hcos4]

/-- The expected squared single-observation Cauchy score equals `1 / 2`. -/
theorem integral_cauchySingleScore_sq (θ : ℝ) :
    ∫ x, cauchySingleScore θ x ^ 2 * cauchyPDFReal θ 1 x = 1 / 2 := by
  have htrans : ∫ x, cauchySingleScore θ x ^ 2 * cauchyPDFReal θ 1 x =
      ∫ x, cauchySingleScore 0 x ^ 2 * cauchyPDFReal 0 1 x := by
    rw [← integral_add_right_eq_self _ θ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [cauchySingleScore_apply, cauchyPDFReal_def]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ cauchySingleScore 0 x ^ 2) (cauchyMeasure 0 1) :=
    ((continuous_cauchySingleScore 0).pow 2).aestronglyMeasurable
  have hpush : ∫ x, cauchySingleScore 0 x ^ 2 * cauchyPDFReal 0 1 x =
      ∫ u, cauchySingleScore 0 (Real.tan u) ^ 2 ∂
        (TauCeti.Probability.uniformMeasure (-(π / 2)) (π / 2)) := by
    rw [show (fun x ↦ cauchySingleScore 0 x ^ 2 * cauchyPDFReal 0 1 x) =
        fun x ↦ cauchyPDFReal 0 1 x • cauchySingleScore 0 x ^ 2 from funext fun x ↦ mul_comm _ _,
      ← TauCeti.Probability.integral_cauchyMeasure_eq 0 one_ne_zero,
      ← ProbabilityTheory.map_tan_uniformMeasure,
      integral_map measurable_tan_real.aemeasurable
        (ProbabilityTheory.map_tan_uniformMeasure ▸ hmeas)]
  have hcos_int : ∫ u in -(π / 2)..(π / 2), Real.cos (4 * u) = 0 := by
    have hder : ∀ u ∈ Set.uIcc (-(π / 2)) (π / 2),
        HasDerivAt (fun t ↦ Real.sin (4 * t) / 4) (Real.cos (4 * u)) u := by
      intro u _
      have hc := (Real.hasDerivAt_sin (4 * u)).comp u
        (((hasDerivAt_id' u).const_mul 4).congr_deriv (mul_one 4))
      exact ((hc.div_const 4) : HasDerivAt (fun t ↦ Real.sin (4 * t) / 4) _ u).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h1 : Real.sin (4 * (π / 2)) = 0 := by
      rw [show (4 : ℝ) * (π / 2) = 2 * π by ring, Real.sin_two_pi]
    have h2 : Real.sin (4 * -(π / 2)) = 0 := by
      rw [show (4 : ℝ) * -(π / 2) = -(2 * π) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
    rw [h1, h2]
    ring
  rw [htrans, hpush,
    TauCeti.Probability.integral_uniformMeasure (by linarith [Real.pi_pos] : -(π / 2) ≤ π / 2)]
  simp_rw [cauchySingleScore_zero_tan_sq]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-(π / 2)) (π / 2) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ Real.cos (4 * u)) volume (-(π / 2)) (π / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const, hcos_int, smul_eq_mul, smul_eq_mul]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma cauchy_sqrt_hasDerivAt (x s : ℝ) :
    HasDerivAt (fun t ↦ √(cauchyPDFReal t 1 x))
      (π * (x - s) * (π * ((x - s) ^ 2 + 1)) ^ (-(3 / 2 : ℝ))) s := by
  have hfun : (fun t ↦ √(cauchyPDFReal t 1 x)) =
      fun t ↦ (π * ((x - t) ^ 2 + 1)) ^ (-(1 / 2 : ℝ)) := by
    ext t
    have hpdf : cauchyPDFReal t 1 x = (π * ((x - t) ^ 2 + 1))⁻¹ := by
      rw [cauchyPDFReal_def, NNReal.coe_one, one_pow, mul_one, ← mul_inv, mul_comm π]
    rw [hpdf, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
  rw [hfun]
  have hpos : 0 < π * ((x - s) ^ 2 + 1) := by positivity
  have hq : HasDerivAt (fun t ↦ π * ((x - t) ^ 2 + 1)) (-2 * π * (x - s)) s := by
    have hsub : HasDerivAt (fun t ↦ x - t) (-1) s := (hasDerivAt_id' s).const_sub x
    have hsq := (hsub.pow 2).add_const 1
    exact ((hsq.const_mul π) : HasDerivAt (fun t ↦ π * ((x - t) ^ 2 + 1)) _ s).congr_deriv
      (by ring)
  have hr := hq.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
  refine hr.congr_deriv ?_
  rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
  ring

private lemma cauchy_sqrt_deriv_at_eq (θ x : ℝ) :
    (1 / 2 : ℝ) * cauchySingleScore θ x * √(cauchyPDFReal θ 1 x) =
      π * (x - θ) * (π * ((x - θ) ^ 2 + 1)) ^ (-(3 / 2 : ℝ)) := by
  have hpos : 0 < π * ((x - θ) ^ 2 + 1) := by positivity
  have hpdf : cauchyPDFReal θ 1 x = (π * ((x - θ) ^ 2 + 1))⁻¹ := by
    rw [cauchyPDFReal_def, NNReal.coe_one, one_pow, mul_one, ← mul_inv, mul_comm π]
  rw [cauchySingleScore_apply, hpdf, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  have hmul : (π * ((x - θ) ^ 2 + 1)) ^ (-1 : ℝ) *
      (π * ((x - θ) ^ 2 + 1)) ^ (-(1 / 2 : ℝ)) =
      (π * ((x - θ) ^ 2 + 1)) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hpos]
    norm_num
  calc
    (1 / 2 : ℝ) * (2 * (x - θ) / ((x - θ) ^ 2 + 1)) *
        (π * ((x - θ) ^ 2 + 1)) ^ (-(1 / 2 : ℝ))
      = π * (x - θ) * ((π * ((x - θ) ^ 2 + 1))⁻¹ *
          (π * ((x - θ) ^ 2 + 1)) ^ (-(1 / 2 : ℝ))) := by
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
    _ = π * (x - θ) * ((π * ((x - θ) ^ 2 + 1)) ^ (-1 : ℝ) *
          (π * ((x - θ) ^ 2 + 1)) ^ (-(1 / 2 : ℝ))) := by
        rw [Real.rpow_neg_one]
    _ = π * (x - θ) * (π * ((x - θ) ^ 2 + 1)) ^ (-(3 / 2 : ℝ)) := by rw [hmul]

private lemma abs_cauchy_sqrt_deriv_le (θ x s : ℝ) (hs : |s - θ| ≤ 1) :
    |π * (x - s) * (π * ((x - s) ^ 2 + 1)) ^ (-(3 / 2 : ℝ))| ≤
      3 * π ^ (-(1 / 2 : ℝ)) * ((x - θ) ^ 2 + 1)⁻¹ := by
  have hpi : 0 < π := Real.pi_pos
  have hq : 0 < (x - s) ^ 2 + 1 := by positivity
  rw [abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  rw [Real.mul_rpow hpi.le hq.le]
  have hxs_le : |x - s| ≤ ((x - s) ^ 2 + 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg (x - s)), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpow1 : π * π ^ (-(3 / 2 : ℝ)) = π ^ (-(1 / 2 : ℝ)) := by
    rw [show π * π ^ (-(3 / 2 : ℝ)) = π ^ (1 + -(3 / 2 : ℝ)) by
      rw [Real.rpow_add hpi, Real.rpow_one]]
    norm_num
  have hpow2 : ((x - s) ^ 2 + 1) ^ (1 / 2 : ℝ) * ((x - s) ^ 2 + 1) ^ (-(3 / 2 : ℝ)) =
      ((x - s) ^ 2 + 1)⁻¹ := by
    rw [← Real.rpow_add hq, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hquad : (x - θ) ^ 2 + 1 ≤ 3 * ((x - s) ^ 2 + 1) := by
    have hdiff : (x - θ) ^ 2 ≤ 2 * (x - s) ^ 2 + 2 * (s - θ) ^ 2 := by
      have hid : x - θ = (x - s) + (s - θ) := by ring
      rw [hid]
      nlinarith [sq_nonneg ((x - s) - (s - θ))]
    have hs2 : (s - θ) ^ 2 ≤ 1 := by nlinarith [sq_abs (s - θ), abs_nonneg (s - θ)]
    linarith [sq_nonneg (x - s)]
  have hinv : ((x - s) ^ 2 + 1)⁻¹ ≤ 3 * ((x - θ) ^ 2 + 1)⁻¹ := by
    have hb : (0 : ℝ) < (x - θ) ^ 2 + 1 := by positivity
    calc
      ((x - s) ^ 2 + 1)⁻¹
        = ((x - θ) ^ 2 + 1) * (((x - s) ^ 2 + 1)⁻¹ * ((x - θ) ^ 2 + 1)⁻¹) := by
            field_simp [hb.ne']
      _ ≤ (3 * ((x - s) ^ 2 + 1)) * (((x - s) ^ 2 + 1)⁻¹ * ((x - θ) ^ 2 + 1)⁻¹) := by gcongr
      _ = 3 * ((x - θ) ^ 2 + 1)⁻¹ := by field_simp [hq.ne']
  calc
    π * |x - s| * (π ^ (-(3 / 2 : ℝ)) * ((x - s) ^ 2 + 1) ^ (-(3 / 2 : ℝ)))
      = (π * π ^ (-(3 / 2 : ℝ))) *
          (|x - s| * ((x - s) ^ 2 + 1) ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ π ^ (-(1 / 2 : ℝ)) *
          (((x - s) ^ 2 + 1) ^ (1 / 2 : ℝ) * ((x - s) ^ 2 + 1) ^ (-(3 / 2 : ℝ))) := by
        rw [hpow1]
        gcongr
    _ = π ^ (-(1 / 2 : ℝ)) * ((x - s) ^ 2 + 1)⁻¹ := by rw [hpow2]
    _ ≤ π ^ (-(1 / 2 : ℝ)) * (3 * ((x - θ) ^ 2 + 1)⁻¹) := by gcongr
    _ = 3 * π ^ (-(1 / 2 : ℝ)) * ((x - θ) ^ 2 + 1)⁻¹ := by ring

private lemma volume_ac_cauchyMeasure (θ : ℝ) : volume ≪ cauchyMeasure θ 1 := by
  rw [cauchyMeasure_of_scale_ne_zero θ one_ne_zero]
  refine withDensity_absolutelyContinuous' (measurable_cauchyPDF θ 1).aemeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [cauchyPDF_def]
  exact (ENNReal.ofReal_pos.mpr (cauchyPDF_pos θ one_ne_zero x)).ne'

/-- Quadratic-mean differentiability of the unit-scale Cauchy location family
`s ↦ cauchyMeasure s 1` at `θ` with score `cauchySingleScoreLp θ`. -/
theorem hasScoreAt_cauchyMeasure (θ : ℝ) :
    InformationTheory.HasScoreAt (fun s ↦ cauchyMeasure s 1) θ (cauchySingleScoreLp θ) := by
  rw [InformationTheory.hasScoreAt_iff]
  refine ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let g : ℝ → ℝ → ℝ := fun s x ↦ √(cauchyPDFReal s 1 x)
  let g' : ℝ → ℝ → ℝ := fun s x ↦
    π * (x - s) * (π * ((x - s) ^ 2 + 1)) ^ (-(3 / 2 : ℝ))
  let F : ℝ → ℝ → ℝ := fun h x ↦ (h⁻¹ * (g (θ + h) x - g θ x) - g' θ x) ^ 2
  have hF_meas : ∀ h : ℝ, AEStronglyMeasurable (F h) volume := fun h ↦ by
    have hc1 : Continuous (g (θ + h)) :=
      (TauCeti.Probability.contDiff_cauchyPDFReal (θ + h) 1 (n := 0)).continuous.sqrt
    have hc2 : Continuous (g θ) :=
      (TauCeti.Probability.contDiff_cauchyPDFReal θ 1 (n := 0)).continuous.sqrt
    have hc3 : Continuous (g' θ) :=
      (by fun_prop : Continuous fun x : ℝ ↦ π * (x - θ)).mul
        ((by fun_prop : Continuous fun x : ℝ ↦ π * ((x - θ) ^ 2 + 1)).rpow_const
          fun _ ↦ Or.inl (by positivity))
    exact (((hc1.sub hc2).const_mul h⁻¹).sub hc3).pow 2 |>.aestronglyMeasurable
  have hbound_int : Integrable (fun x ↦ 36 * cauchyPDFReal θ 1 x) volume :=
    (integrable_cauchyPDFReal θ).const_mul 36
  have hF_dom : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∀ᵐ x ∂volume, ‖F h x‖ ≤ 36 * cauchyPDFReal θ 1 x := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
      self_mem_nhdsWithin] with h hh_ball hh_ne
    have hh1 : |h| ≤ 1 := (by simpa [Real.dist_eq] using hh_ball : |h| < 1).le
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    let C : ℝ := 3 * π ^ (-(1 / 2 : ℝ)) * ((x - θ) ^ 2 + 1)⁻¹
    have hmvt : |g (θ + h) x - g θ x| ≤ C * |h| := by
      have h0_mem : θ ∈ Icc (θ - 1) (θ + 1) := ⟨by linarith, by linarith⟩
      have hh_mem : θ + h ∈ Icc (θ - 1) (θ + 1) :=
        ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
      have hsub : ‖g (θ + h) x - g θ x‖ ≤ C * ‖(θ + h) - θ‖ :=
        (convex_Icc (θ - 1) (θ + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s ↦ g s x) (f' := fun s ↦ g' s x) (C := C)
          (fun s _ ↦ (cauchy_sqrt_hasDerivAt x s).hasDerivWithinAt)
          (fun s hs ↦ by
            rcases hs with ⟨hs1, hs2⟩
            rw [Real.norm_eq_abs]
            exact abs_cauchy_sqrt_deriv_le θ x s (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩))
          h0_mem hh_mem
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using hsub
    have hterm1 : |h⁻¹ * (g (θ + h) x - g θ x)| ≤ C := by
      rw [abs_mul, abs_inv]
      calc
        |h|⁻¹ * |g (θ + h) x - g θ x| ≤ |h|⁻¹ * (C * |h|) := by gcongr
        _ = C := by field_simp [abs_ne_zero.mpr hh_ne]
    have hterm2 : |g' θ x| ≤ C := by
      simpa [C, g'] using abs_cauchy_sqrt_deriv_le θ x θ (by simp)
    have hdiff : |h⁻¹ * (g (θ + h) x - g θ x) - g' θ x| ≤ 2 * C := by
      calc
        |h⁻¹ * (g (θ + h) x - g θ x) - g' θ x|
          ≤ |h⁻¹ * (g (θ + h) x - g θ x)| + |g' θ x| := abs_sub _ _
        _ ≤ C + C := add_le_add hterm1 hterm2
        _ = 2 * C := by ring
    have hsq1 : F h x ≤ (2 * C) ^ 2 := by
      dsimp only [F]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have hpi : 0 < π := Real.pi_pos
    have hinv_le : ((x - θ) ^ 2 + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x - θ)])
    have hinv_sq : ((x - θ) ^ 2 + 1)⁻¹ ^ 2 ≤ ((x - θ) ^ 2 + 1)⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) hinv_le
    have hC_sq : (2 * C) ^ 2 =
        36 * (π ^ (-(1 / 2 : ℝ))) ^ 2 * ((x - θ) ^ 2 + 1)⁻¹ ^ 2 := by
      dsimp only [C]
      ring
    have hpi_sq : (π ^ (-(1 / 2 : ℝ))) ^ 2 = π⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul hpi.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
        Real.rpow_neg_one]
    rw [hC_sq, hpi_sq] at hsq1
    calc
      F h x ≤ 36 * π⁻¹ * ((x - θ) ^ 2 + 1)⁻¹ ^ 2 := hsq1
      _ ≤ 36 * π⁻¹ * ((x - θ) ^ 2 + 1)⁻¹ := by gcongr
      _ = 36 * cauchyPDFReal θ 1 x := by
          rw [cauchyPDFReal_def, NNReal.coe_one, one_pow, mul_one]
          ring
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun h ↦ F h x) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    refine ae_of_all _ fun x ↦ ?_
    have hslope :
        Tendsto (fun h : ℝ ↦ h⁻¹ * (g (θ + h) x - g θ x)) (𝓝[≠] (0 : ℝ)) (𝓝 (g' θ x)) := by
      simpa [smul_eq_mul] using (cauchy_sqrt_hasDerivAt x θ).tendsto_slope_zero
    have hsub := hslope.sub (tendsto_const_nhds (x := g' θ x))
    simpa [F, sub_self] using hsub.pow 2
  have hint_lim := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ ↦ (0 : ℝ)) (l := 𝓝[≠] (0 : ℝ))
    (fun x ↦ 36 * cauchyPDFReal θ 1 x)
    (Eventually.of_forall hF_meas) hF_dom hbound_int hF_lim
  simp only [integral_zero] at hint_lim
  refine hint_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh_ne
  have hac0 : cauchyMeasure θ 1 ≪ volume := by
    rw [cauchyMeasure_of_scale_ne_zero θ one_ne_zero]
    exact withDensity_absolutelyContinuous _ _
  have hach : cauchyMeasure (θ + h) 1 ≪ volume := by
    rw [cauchyMeasure_of_scale_ne_zero (θ + h) one_ne_zero]
    exact withDensity_absolutelyContinuous _ _
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hac0 hach, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hrn0 : (cauchyMeasure θ 1).rnDeriv volume =ᵐ[volume] cauchyPDF θ 1 := by
    rw [cauchyMeasure_of_scale_ne_zero θ one_ne_zero]
    exact Measure.rnDeriv_withDensity volume (measurable_cauchyPDF θ 1)
  have hrnh : (cauchyMeasure (θ + h) 1).rnDeriv volume =ᵐ[volume] cauchyPDF (θ + h) 1 := by
    rw [cauchyMeasure_of_scale_ne_zero (θ + h) one_ne_zero]
    exact Measure.rnDeriv_withDensity volume (measurable_cauchyPDF (θ + h) 1)
  have huae : (cauchySingleScoreLp θ : ℝ → ℝ) =ᵐ[volume] cauchySingleScore θ :=
    (volume_ac_cauchyMeasure θ).ae_le (cauchySingleScoreLp_ae_eq θ)
  filter_upwards [hrn0, hrnh, huae] with x hx0 hxh hxu
  rw [hx0, hxh, hxu, cauchyPDF_def, cauchyPDF_def,
    ENNReal.toReal_ofReal (cauchyPDF_pos θ one_ne_zero x).le,
    ENNReal.toReal_ofReal (cauchyPDF_pos (θ + h) one_ne_zero x).le]
  change (h⁻¹ * (g (θ + h) x - g θ x) - g' θ x) ^ 2 =
    h⁻¹ ^ 2 * (g (θ + h) x - g θ x - (h / 2) * cauchySingleScore θ x * g θ x) ^ 2
  rw [show (h / 2) * cauchySingleScore θ x * g θ x =
      h * ((1 / 2) * cauchySingleScore θ x * g θ x) by ring,
    cauchy_sqrt_deriv_at_eq θ x]
  change (h⁻¹ * (g (θ + h) x - g θ x) - g' θ x) ^ 2 =
    h⁻¹ ^ 2 * (g (θ + h) x - g θ x - h * g' θ x) ^ 2
  have hh0 : h ≠ 0 := hh_ne
  have hid : h⁻¹ * (g (θ + h) x - g θ x) - g' θ x =
      h⁻¹ * (g (θ + h) x - g θ x - h * g' θ x) := by
    field_simp [hh0]
  rw [hid, mul_pow]

/-- Existence form of quadratic-mean differentiability for the unit-scale Cauchy location family
with score almost everywhere equal to `cauchySingleScore θ`. -/
theorem exists_hasScoreAt_cauchyMeasure (θ : ℝ) :
    ∃ u : Lp ℝ 2 (cauchyMeasure θ 1),
      InformationTheory.HasScoreAt (fun s ↦ cauchyMeasure s 1) θ u ∧
        (u : ℝ → ℝ) =ᵐ[cauchyMeasure θ 1] cauchySingleScore θ :=
  ⟨cauchySingleScoreLp θ, hasScoreAt_cauchyMeasure θ, cauchySingleScoreLp_ae_eq θ⟩

/-- Extended-real Fisher information of the unit-scale Cauchy location family equals
`ENNReal.ofReal (1 / 2)`. -/
theorem fisherInfo_cauchyMeasure_eq (θ : ℝ) :
    InformationTheory.fisherInfo (fun s ↦ cauchyMeasure s 1) θ = ENNReal.ofReal (1 / 2) := by
  rw [(hasScoreAt_cauchyMeasure θ).fisherInfo_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  congr 1
  have hae : (fun x : ℝ ↦ ‖(cauchySingleScoreLp θ : ℝ → ℝ) x‖ ^ 2) =ᵐ[cauchyMeasure θ 1]
      fun x : ℝ ↦ cauchySingleScore θ x ^ 2 := by
    filter_upwards [cauchySingleScoreLp_ae_eq θ] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, TauCeti.Probability.integral_cauchyMeasure_eq θ one_ne_zero]
  simp_rw [smul_eq_mul, mul_comm (cauchyPDFReal θ 1 _)]
  exact integral_cauchySingleScore_sq θ

/-- The Fisher information of the unit-scale Cauchy location family equals `1 / 2`. -/
theorem fisherInfo_cauchyMeasure (θ : ℝ) :
    (InformationTheory.fisherInfo (fun s ↦ cauchyMeasure s 1) θ).toReal = 1 / 2 := by
  rw [fisherInfo_cauchyMeasure_eq θ, ENNReal.toReal_ofReal (by norm_num)]

end SingleObservationScore

/-! ### Cauchy Sample Median Density, Law Identification, and Variance Threshold -/

section SampleMedian

/-- Probability density function of the sample median of `2 * k + 1` i.i.d. unit-scale Cauchy
observations with location parameter `θ`. -/
noncomputable def cauchyMedianPDFReal (k : ℕ) (θ z : ℝ) : ℝ :=
  ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi)) *
    (1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2) ^ k * (1 + (z - θ) ^ 2)⁻¹

/-- Definitional unfolding of `cauchyMedianPDFReal`. -/
lemma cauchyMedianPDFReal_def (k : ℕ) (θ z : ℝ) :
    cauchyMedianPDFReal k θ z =
      ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi)) *
        (1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2) ^ k * (1 + (z - θ) ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation of `cauchyMedianPDFReal`. -/
@[simp, grind =]
theorem cauchyMedianPDFReal_apply (k : ℕ) (θ z : ℝ) :
    cauchyMedianPDFReal k θ z =
      ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi)) *
        (1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2) ^ k * (1 + (z - θ) ^ 2)⁻¹ := by rfl

/-- Continuity of `cauchyMedianPDFReal k θ`. -/
@[fun_prop]
theorem continuous_cauchyMedianPDFReal (k : ℕ) (θ : ℝ) :
    Continuous (cauchyMedianPDFReal k θ) := by
  have hfun : cauchyMedianPDFReal k θ = fun z ↦
      ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * Real.pi)) *
        (1 / 4 - Real.arctan (z - θ) ^ 2 / Real.pi ^ 2) ^ k * (1 + (z - θ) ^ 2)⁻¹ :=
    funext (cauchyMedianPDFReal_apply k θ)
  rw [hfun]
  exact ((continuous_const.mul ((continuous_const.sub
    ((Real.continuous_arctan.comp (continuous_id.sub continuous_const)).pow 2 |>.div_const
      _)).pow k)).mul
    (Continuous.inv₀ (by fun_prop) fun z ↦ by positivity))

/-- Measurability of `cauchyMedianPDFReal k θ`. -/
@[fun_prop]
theorem measurable_cauchyMedianPDFReal (k : ℕ) (θ : ℝ) :
    Measurable (cauchyMedianPDFReal k θ) :=
  (continuous_cauchyMedianPDFReal k θ).measurable

private lemma quarter_sub_arctan_sq_div_pi_sq_pos (y : ℝ) :
    0 < 1 / 4 - Real.arctan y ^ 2 / π ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  have habs : |Real.arctan y| < π / 2 := Real.abs_arctan_lt_pi_div_two y
  have hsq : Real.arctan y ^ 2 < (π / 2) ^ 2 := by
    rw [← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg (Real.arctan y)]) habs
  have hdiv : Real.arctan y ^ 2 / π ^ 2 < 1 / 4 := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hpi) (by norm_num)]
    linarith [show (π / 2) ^ 2 * 4 = 1 * π ^ 2 by ring]
  linarith

/-- Strict positivity of `cauchyMedianPDFReal k θ z` for all `k`, `θ`, and `z`. -/
theorem cauchyMedianPDFReal_pos (k : ℕ) (θ z : ℝ) : 0 < cauchyMedianPDFReal k θ z := by
  rw [cauchyMedianPDFReal_apply]
  have hfac1 : (0 : ℝ) < Nat.factorial (2 * k + 1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpi : 0 < π := Real.pi_pos
  have hterm : 0 < 1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2 :=
    quarter_sub_arctan_sq_div_pi_sq_pos (z - θ)
  have hinv : 0 < (1 + (z - θ) ^ 2)⁻¹ := by positivity
  exact mul_pos (mul_pos (div_pos hfac1 (mul_pos (sq_pos_of_pos hfac2) hpi)) (pow_pos hterm k)) hinv

/-- Lebesgue integrability of `cauchyMedianPDFReal k θ` on `ℝ`. -/
theorem integrable_cauchyMedianPDFReal (k : ℕ) (θ : ℝ) :
    Integrable (cauchyMedianPDFReal k θ) := by
  let C : ℝ := ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) * (1 / 4) ^ k
  refine ((integrable_cauchyPDFReal θ (γ := 1)).const_mul C).mono'
    (measurable_cauchyMedianPDFReal k θ).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (cauchyMedianPDFReal_pos k θ z).le, cauchyMedianPDFReal_apply,
    cauchyPDFReal_def, NNReal.coe_one, one_pow, mul_one]
  have hnn : 0 ≤ 1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2 :=
    (quarter_sub_arctan_sq_div_pi_sq_pos (z - θ)).le
  have hle : 1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2 ≤ 1 / 4 := by
    linarith [div_nonneg (sq_nonneg (Real.arctan (z - θ))) (sq_nonneg π)]
  have hpow : (1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2) ^ k ≤ (1 / 4) ^ k :=
    pow_le_pow_left₀ hnn hle k
  have hfac_nn : 0 ≤ (Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2 := by positivity
  have hinv_nn : 0 ≤ (1 + (z - θ) ^ 2)⁻¹ := by positivity
  calc
    ((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * π)) *
        (1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2) ^ k * (1 + (z - θ) ^ 2)⁻¹
      = ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) *
          (1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2) ^ k *
          (π⁻¹ * (1 + (z - θ) ^ 2)⁻¹) := by ring
    _ ≤ ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) * (1 / 4) ^ k *
          (π⁻¹ * (1 + (z - θ) ^ 2)⁻¹) := by gcongr
    _ = C * (π⁻¹ * ((z - θ) ^ 2 + 1)⁻¹) := by
        dsimp only [C]
        ring_nf

private lemma beta_succ_self_eq (k : ℕ) :
    ProbabilityTheory.beta ((k : ℝ) + 1) ((k : ℝ) + 1) =
      (Nat.factorial k : ℝ) ^ 2 / (Nat.factorial (2 * k + 1) : ℝ) := by
  rw [ProbabilityTheory.beta]
  have hsum : (k : ℝ) + 1 + ((k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [hsum, Real.Gamma_nat_eq_factorial k, Real.Gamma_nat_eq_factorial (2 * k + 1)]
  ring

private lemma hasDerivAt_regularizedIncompleteBeta_arctan (k : ℕ) (θ z : ℝ) :
    HasDerivAt
      (fun x ↦ TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((k : ℝ) + 1)
        (1 / 2 + Real.arctan (x - θ) / π))
      (cauchyMedianPDFReal k θ z) z := by
  let u : ℝ → ℝ := fun x ↦ 1 / 2 + Real.arctan (x - θ) / π
  have hpi : 0 < π := Real.pi_pos
  have habs : |Real.arctan (z - θ)| < π / 2 := Real.abs_arctan_lt_pi_div_two (z - θ)
  have hu0 : 0 < u z := by
    dsimp only [u]
    have h1 : -(π / 2) < Real.arctan (z - θ) := (abs_lt.mp habs).1
    have h2 : -(1 / 2 : ℝ) < Real.arctan (z - θ) / π := by
      rw [lt_div_iff₀ hpi]
      linarith
    linarith
  have hu1 : u z < 1 := by
    dsimp only [u]
    have h1 : Real.arctan (z - θ) < π / 2 := (abs_lt.mp habs).2
    have h2 : Real.arctan (z - θ) / π < 1 / 2 := by
      rw [div_lt_iff₀ hpi]
      linarith
    linarith
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hbeta := TauCeti.hasDerivAt_regularizedIncompleteBeta ha ha hu0 hu1
  have hu_deriv : HasDerivAt u (π⁻¹ * (1 + (z - θ) ^ 2)⁻¹) z := by
    have ha1 := (Real.hasDerivAt_arctan (z - θ)).comp z ((hasDerivAt_id' z).sub_const θ)
    have ha2 : HasDerivAt (fun x ↦ Real.arctan (x - θ) / π)
        ((1 + (z - θ) ^ 2)⁻¹ / π) z := by
      simpa using ha1.div_const π
    exact (ha2.const_add (1 / 2 : ℝ)).congr_deriv (by ring)
  have hcomp := hbeta.comp z hu_deriv
  refine hcomp.congr_deriv ?_
  have hpow_sub : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
  have hprod : u z ^ k * (1 - u z) ^ k = (1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2) ^ k := by
    rw [← mul_pow]
    congr 1
    dsimp only [u]
    ring
  rw [hpow_sub, Real.rpow_natCast, Real.rpow_natCast, hprod, beta_succ_self_eq k,
    cauchyMedianPDFReal_apply]
  rw [div_eq_mul_inv, inv_div]
  ring

private lemma tendsto_regularizedIncompleteBeta_arctan_atBot (k : ℕ) (θ : ℝ) :
    Tendsto
      (fun x ↦ TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((k : ℝ) + 1)
        (1 / 2 + Real.arctan (x - θ) / π))
      atBot (𝓝 0) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : Tendsto (fun x : ℝ ↦ x - θ) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-θ) tendsto_id
  have harctan : Tendsto (fun x : ℝ ↦ Real.arctan (x - θ)) atBot (𝓝 (-(π / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hsub
  have hu : Tendsto (fun x : ℝ ↦ 1 / 2 + Real.arctan (x - θ) / π) atBot (𝓝 0) := by
    have hdiv := (harctan.div_const π).const_add (1 / 2 : ℝ)
    have h0 : (1 / 2 : ℝ) + -(π / 2) / π = 0 := by
      field_simp [Real.pi_ne_zero]
      ring
    rwa [h0] at hdiv
  have hcont := (TauCeti.continuous_regularizedIncompleteBeta ha.ne' ((k : ℝ) + 1)).tendsto 0
  rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' ((k : ℝ) + 1) le_rfl] at hcont
  exact hcont.comp hu

private lemma tendsto_regularizedIncompleteBeta_arctan_atTop (k : ℕ) (θ : ℝ) :
    Tendsto
      (fun x ↦ TauCeti.regularizedIncompleteBeta ((k : ℝ) + 1) ((k : ℝ) + 1)
        (1 / 2 + Real.arctan (x - θ) / π))
      atTop (𝓝 1) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsub : Tendsto (fun x : ℝ ↦ x - θ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-θ) tendsto_id
  have harctan : Tendsto (fun x : ℝ ↦ Real.arctan (x - θ)) atTop (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsub
  have hu : Tendsto (fun x : ℝ ↦ 1 / 2 + Real.arctan (x - θ) / π) atTop (𝓝 1) := by
    have hdiv := (harctan.div_const π).const_add (1 / 2 : ℝ)
    have h1 : (1 / 2 : ℝ) + (π / 2) / π = 1 := by
      field_simp [Real.pi_ne_zero]
      ring
    rwa [h1] at hdiv
  have hcont := (TauCeti.continuous_regularizedIncompleteBeta ha.ne' ((k : ℝ) + 1)).tendsto 1
  rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le ha le_rfl] at hcont
  exact hcont.comp hu

/-- Normalization of the Cauchy sample median density: `∫ z, cauchyMedianPDFReal k θ z = 1`. -/
theorem integral_cauchyMedianPDFReal_eq_one (k : ℕ) (θ : ℝ) :
    ∫ z, cauchyMedianPDFReal k θ z = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_regularizedIncompleteBeta_arctan k θ)
    (integrable_cauchyMedianPDFReal k θ) (tendsto_regularizedIncompleteBeta_arctan_atBot k θ)
    (tendsto_regularizedIncompleteBeta_arctan_atTop k θ), sub_zero]

/-- Probability measure on `ℝ` induced by the Cauchy sample median density `cauchyMedianPDFReal`. -/
noncomputable def cauchyMedianMeasure (k : ℕ) (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (cauchyMedianPDFReal k θ z))

/-- Definitional unfolding of `cauchyMedianMeasure`. -/
lemma cauchyMedianMeasure_def (k : ℕ) (θ : ℝ) :
    cauchyMedianMeasure k θ =
      volume.withDensity (fun z ↦ ENNReal.ofReal (cauchyMedianPDFReal k θ z)) := by rfl

/-- Evaluation of `cauchyMedianMeasure` on a measurable set. -/
@[simp, grind =]
theorem cauchyMedianMeasure_apply (k : ℕ) (θ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    cauchyMedianMeasure k θ s = ∫⁻ z in s, ENNReal.ofReal (cauchyMedianPDFReal k θ z) := by
  rw [cauchyMedianMeasure_def, withDensity_apply _ hs]

/-- The Cauchy sample median measure is a probability measure. -/
instance instIsProbabilityMeasureCauchyMedianMeasure (k : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (cauchyMedianMeasure k θ) where
  measure_univ := by
    rw [cauchyMedianMeasure_apply k θ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_cauchyMedianPDFReal k θ)
        (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le),
      integral_cauchyMedianPDFReal_eq_one k θ, ENNReal.ofReal_one]

/-- The `k`-th order statistic of `2 * k + 1` i.i.d. `cauchyMeasure θ 1` variables has law
`cauchyMedianMeasure k θ`. -/
theorem cauchyMedianMeasure_eq_map_orderStatistic (k : ℕ) (θ : ℝ) :
    cauchyMedianMeasure k θ =
      (Measure.pi fun _ : Fin (2 * k + 1) ↦ cauchyMeasure θ 1).map
        (TauCeti.orderStatistic ⟨k, by omega⟩) := by
  let idx : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hprob : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin (2 * k + 1) ↦ cauchyMeasure θ 1).map
        (TauCeti.orderStatistic idx)) :=
    (Measure.isProbabilityMeasure_map_iff
      (TauCeti.measurable_orderStatistic idx).aemeasurable).2 inferInstance
  refine (Measure.cdf_eq_iff _ _).1 ?_
  ext x
  rw [cdf_eq_real, cauchyMedianMeasure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le) measurableSet_Iic
      (measurable_cauchyMedianPDFReal k θ).aemeasurable,
    integral_Iic_of_hasDerivAt_of_tendsto'
      (fun z _ ↦ hasDerivAt_regularizedIncompleteBeta_arctan k θ z)
      (integrable_cauchyMedianPDFReal k θ).integrableOn
      (tendsto_regularizedIncompleteBeta_arctan_atBot k θ),
    sub_zero, TauCeti.Probability.cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta,
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero θ one_ne_zero x]
  simp only [NNReal.coe_one, div_one]
  congr 1
  push_cast
  ring

/-- For sample size `1` (`k = 0`), the Cauchy median has infinite second moment. -/
theorem not_integrable_sq_cauchyMedianPDFReal_zero (θ : ℝ) :
    ¬ Integrable (fun z ↦ z ^ 2 * cauchyMedianPDFReal 0 θ z) := by
  intro hint
  let c : ℝ := π⁻¹ * (1 + (1 + |θ|) ^ 2)⁻¹
  have hc : 0 < c := by positivity
  have hbound : ∀ᶠ z in atTop, c ≤ z ^ 2 * cauchyMedianPDFReal 0 θ z := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz_pos : 0 < z := zero_lt_one.trans_le hz
    have habs : |z - θ| ≤ (1 + |θ|) * z := by
      calc
        |z - θ| ≤ |z| + |θ| := abs_sub z θ
        _ = z + |θ| := by rw [abs_of_pos hz_pos]
        _ ≤ z + |θ| * z := by nlinarith [abs_nonneg θ]
        _ = (1 + |θ|) * z := by ring
    have hsq : (z - θ) ^ 2 ≤ (1 + |θ|) ^ 2 * z ^ 2 := by
      rw [← sq_abs (z - θ)]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    have hden : 1 + (z - θ) ^ 2 ≤ (1 + (1 + |θ|) ^ 2) * z ^ 2 := by
      have hz2 : 1 ≤ z ^ 2 := by nlinarith
      linarith
    have hinv : (1 + (1 + |θ|) ^ 2)⁻¹ * (z ^ 2)⁻¹ ≤ (1 + (z - θ) ^ 2)⁻¹ := by
      simp_rw [← one_div]
      rw [div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) (by positivity)]
      linarith
    rw [cauchyMedianPDFReal_apply]
    simp only [mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, Nat.factorial_zero, one_pow,
      one_mul, one_div, pow_zero, mul_one]
    calc
      c = π⁻¹ * ((1 + (1 + |θ|) ^ 2)⁻¹ * (z ^ 2 * (z ^ 2)⁻¹)) := by
          dsimp only [c]
          field_simp [hz_pos.ne']
      _ = z ^ 2 * (π⁻¹ * ((1 + (1 + |θ|) ^ 2)⁻¹ * (z ^ 2)⁻¹)) := by ring
      _ ≤ z ^ 2 * (π⁻¹ * (1 + (z - θ) ^ 2)⁻¹) := by gcongr
  exact TauCeti.MeasureTheory.not_integrable_of_eventually_le_atTop hc hbound hint

private lemma half_mul_le_arctan_of_nonneg_of_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ)) volume 0 t := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) volume 0 t :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).intervalIntegrable 0 t
  have hmono : ∫ _ in (0 : ℝ)..t, (1 / 2 : ℝ) ≤ ∫ s in (0 : ℝ)..t, (1 + s ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on ht0 hint1 hint2 fun s hs ↦ ?_
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
    linarith
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt Real.arctan (1 + s ^ 2)⁻¹ s :=
    fun s _ ↦ (Real.hasDerivAt_arctan s).congr_deriv (one_div _)
  have hftc : ∫ s in (0 : ℝ)..t, (1 + s ^ 2)⁻¹ = Real.arctan t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2, Real.arctan_zero, sub_zero]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hftc] at hmono
  linarith

/-- For sample size `3` (`k = 1`), the Cauchy median has infinite second moment. -/
theorem not_integrable_sq_cauchyMedianPDFReal_one (θ : ℝ) :
    ¬ Integrable (fun z ↦ z ^ 2 * cauchyMedianPDFReal 1 θ z) := by
  intro hint
  let a : ℝ := max 1 (θ + 1)
  let c : ℝ := (6 / π) * ((4 * π)⁻¹ * (1 + |θ|)⁻¹) * (1 + (1 + |θ|) ^ 2)⁻¹
  have hc : 0 < c := by positivity
  have hbound : ∀ z ∈ Ioi a, c * z⁻¹ ≤ z ^ 2 * cauchyMedianPDFReal 1 θ z := by
    intro z hz
    have hza : a < z := mem_Ioi.mp hz
    have hz1 : 1 ≤ z := (le_max_left 1 (θ + 1)).trans hza.le
    have hz_pos : 0 < z := zero_lt_one.trans_le hz1
    have hy1 : 1 ≤ z - θ := by linarith [le_max_right 1 (θ + 1)]
    have hy_pos : 0 < z - θ := zero_lt_one.trans_le hy1
    have habs : z - θ ≤ (1 + |θ|) * z := by
      calc
        z - θ ≤ z + |θ| := by linarith [neg_le_abs θ]
        _ ≤ z + |θ| * z := by nlinarith [abs_nonneg θ]
        _ = (1 + |θ|) * z := by ring
    have hcomp : 1 / 2 - Real.arctan (z - θ) / π = Real.arctan (z - θ)⁻¹ / π := by
      rw [Real.arctan_inv_of_pos hy_pos]
      field_simp [Real.pi_ne_zero]
    have harctan_lb : (z - θ)⁻¹ / 2 ≤ Real.arctan (z - θ)⁻¹ :=
      half_mul_le_arctan_of_nonneg_of_le_one (inv_nonneg.mpr hy_pos.le)
        (inv_le_one_of_one_le₀ hy1)
    have hsub_lb : (2 * π)⁻¹ * (z - θ)⁻¹ ≤ 1 / 2 - Real.arctan (z - θ) / π := by
      rw [hcomp]
      have h1 : (z - θ)⁻¹ / 2 / π ≤ Real.arctan (z - θ)⁻¹ / π :=
        div_le_div_of_nonneg_right harctan_lb Real.pi_pos.le
      linarith [show (z - θ)⁻¹ / 2 / π = (2 * π)⁻¹ * (z - θ)⁻¹ by ring]
    have hadd_lb : 1 / 2 ≤ 1 / 2 + Real.arctan (z - θ) / π := by
      have harc_nn : 0 ≤ Real.arctan (z - θ) := Real.arctan_nonneg.mpr hy_pos.le
      linarith [div_nonneg harc_nn Real.pi_pos.le]
    have hfac_lb : (4 * π)⁻¹ * (z - θ)⁻¹ ≤ 1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2 := by
      have hid : 1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2 =
          (1 / 2 + Real.arctan (z - θ) / π) * (1 / 2 - Real.arctan (z - θ) / π) := by ring
      rw [hid]
      calc
        (4 * π)⁻¹ * (z - θ)⁻¹ = (1 / 2) * ((2 * π)⁻¹ * (z - θ)⁻¹) := by ring
        _ ≤ (1 / 2 + Real.arctan (z - θ) / π) * (1 / 2 - Real.arctan (z - θ) / π) :=
            mul_le_mul hadd_lb hsub_lb (by positivity) (by positivity)
    have hy_inv : (1 + |θ|)⁻¹ * z⁻¹ ≤ (z - θ)⁻¹ := by
      simp_rw [← one_div]
      rw [div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) hy_pos]
      exact habs
    have hden : 1 + (z - θ) ^ 2 ≤ (1 + (1 + |θ|) ^ 2) * z ^ 2 := by
      have hsq : (z - θ) ^ 2 ≤ (1 + |θ|) ^ 2 * z ^ 2 :=
        (pow_le_pow_left₀ hy_pos.le habs 2).trans_eq (by ring)
      have hz2 : 1 ≤ z ^ 2 := by nlinarith
      linarith
    have hden_inv : (1 + (1 + |θ|) ^ 2)⁻¹ * (z ^ 2)⁻¹ ≤ (1 + (z - θ) ^ 2)⁻¹ := by
      simp_rw [← one_div]
      rw [div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) (by positivity)]
      linarith
    rw [cauchyMedianPDFReal_apply]
    simp only [mul_one, Nat.reduceAdd, Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, one_pow, pow_one]
    have h6 : (3 : ℝ) * 2 / (1 * π) = 6 / π := by ring
    rw [h6]
    calc
      c * z⁻¹
        = (6 / π) * ((4 * π)⁻¹ * ((1 + |θ|)⁻¹ * z⁻¹)) *
            ((1 + (1 + |θ|) ^ 2)⁻¹ * (z ^ 2 * (z ^ 2)⁻¹)) := by
          dsimp only [c]
          field_simp [hz_pos.ne']
      _ = z ^ 2 * ((6 / π) * ((4 * π)⁻¹ * ((1 + |θ|)⁻¹ * z⁻¹)) *
            ((1 + (1 + |θ|) ^ 2)⁻¹ * (z ^ 2)⁻¹)) := by ring
      _ ≤ z ^ 2 * ((6 / π) * ((4 * π)⁻¹ * (z - θ)⁻¹) * (1 + (z - θ) ^ 2)⁻¹) := by gcongr
      _ ≤ z ^ 2 * ((6 / π) * (1 / 4 - Real.arctan (z - θ) ^ 2 / π ^ 2) *
            (1 + (z - θ) ^ 2)⁻¹) := by gcongr
  have hinv_int : IntegrableOn (fun z : ℝ ↦ z⁻¹) (Ioi a) volume := by
    have hsub_int : IntegrableOn (fun z : ℝ ↦ z ^ 2 * cauchyMedianPDFReal 1 θ z) (Ioi a) :=
      hint.integrableOn
    refine (hsub_int.const_mul c⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hza : a < z := mem_Ioi.mp hz
    have hz_pos : 0 < z := zero_lt_one.trans_le ((le_max_left 1 (θ + 1)).trans hza.le)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
    calc
      z⁻¹ = c⁻¹ * (c * z⁻¹) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * (z ^ 2 * cauchyMedianPDFReal 1 θ z) :=
          mul_le_mul_of_nonneg_left (hbound z hz) (inv_nonneg.mpr hc.le)
  exact not_integrableOn_Ioi_inv hinv_int

private lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan) (f' := fun x ↦ (1 + x ^ 2)⁻¹) (C := 1)
    (fun x _ ↦ (Real.hasDerivAt_arctan x).congr_deriv (one_div _) |>.hasDerivWithinAt)
    (fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg x]))
    (mem_univ 0) (mem_univ t)
  simp only [Real.arctan_zero, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (Real.arctan_nonneg.mpr ht), abs_of_nonneg ht, one_mul] at hmvt
  exact hmvt

private lemma integrable_sq_cauchyMedianPDFReal_zero_loc {k : ℕ} (hk : 2 ≤ k) :
    Integrable (fun y ↦ y ^ 2 * cauchyMedianPDFReal k 0 y) := by
  let C : ℝ := ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) *
    (1 / 4) ^ (k - 2) * π⁻¹ ^ 2
  refine ((integrable_cauchyMedianPDFReal k 0).add
    ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul C)).mono'
    (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  have hpdf_nn : 0 ≤ cauchyMedianPDFReal k 0 y := (cauchyMedianPDFReal_pos k 0 y).le
  have hcauchy_nn : 0 ≤ cauchyPDFReal 0 1 y := (cauchyPDF_pos 0 one_ne_zero y).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) hpdf_nn)]
  by_cases hy : |y| ≤ 1
  · have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
    calc
      y ^ 2 * cauchyMedianPDFReal k 0 y ≤ 1 * cauchyMedianPDFReal k 0 y := by gcongr
      _ = cauchyMedianPDFReal k 0 y := one_mul _
      _ ≤ cauchyMedianPDFReal k 0 y + C * cauchyPDFReal 0 1 y :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) hcauchy_nn)
  · push Not at hy
    have hy_pos : 0 < |y| := zero_lt_one.trans hy
    have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
    have hcomp : 1 / 2 - Real.arctan |y| / π = Real.arctan |y|⁻¹ / π := by
      rw [Real.arctan_inv_of_pos hy_pos]
      field_simp [Real.pi_ne_zero]
    have hsub_ub : 1 / 2 - Real.arctan |y| / π ≤ |y|⁻¹ / π := by
      rw [hcomp]
      exact div_le_div_of_nonneg_right (arctan_le_self_of_nonneg (inv_nonneg.mpr hy_pos.le))
        Real.pi_pos.le
    have hadd_ub : 1 / 2 + Real.arctan |y| / π ≤ 1 := by
      have harc : Real.arctan |y| < π / 2 := (abs_lt.mp (Real.abs_arctan_lt_pi_div_two |y|)).2
      have hdiv : Real.arctan |y| / π < 1 / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]
        linarith
      linarith
    have harctan_abs : Real.arctan y ^ 2 = Real.arctan |y| ^ 2 := by
      rcases abs_choice y with h | h
      · rw [h]
      · rw [h, Real.arctan_neg, neg_sq]
    have hq_ub : 1 / 4 - Real.arctan y ^ 2 / π ^ 2 ≤ |y|⁻¹ / π := by
      rw [harctan_abs, show 1 / 4 - Real.arctan |y| ^ 2 / π ^ 2 =
          (1 / 2 - Real.arctan |y| / π) * (1 / 2 + Real.arctan |y| / π) by ring]
      calc
        (1 / 2 - Real.arctan |y| / π) * (1 / 2 + Real.arctan |y| / π)
          ≤ (|y|⁻¹ / π) * 1 := mul_le_mul hsub_ub hadd_ub
              (by linarith [div_nonneg (Real.arctan_nonneg.mpr hy_pos.le) Real.pi_pos.le])
              (by positivity)
        _ = |y|⁻¹ / π := mul_one _
    have hq_nn : 0 ≤ 1 / 4 - Real.arctan y ^ 2 / π ^ 2 :=
      (quarter_sub_arctan_sq_div_pi_sq_pos y).le
    have hq_quarter : 1 / 4 - Real.arctan y ^ 2 / π ^ 2 ≤ 1 / 4 := by
      linarith [div_nonneg (sq_nonneg (Real.arctan y)) (sq_nonneg π)]
    have hk_split : k = (k - 2) + 2 := (Nat.sub_add_cancel hk).symm
    have hpow_ub : (1 / 4 - Real.arctan y ^ 2 / π ^ 2) ^ k ≤
        (1 / 4) ^ (k - 2) * π⁻¹ ^ 2 * (y ^ 2)⁻¹ := by
      conv_lhs => rw [hk_split, pow_add]
      have hp1 : (1 / 4 - Real.arctan y ^ 2 / π ^ 2) ^ (k - 2) ≤ (1 / 4) ^ (k - 2) :=
        pow_le_pow_left₀ hq_nn hq_quarter (k - 2)
      have hp2 : (1 / 4 - Real.arctan y ^ 2 / π ^ 2) ^ 2 ≤ (|y|⁻¹ / π) ^ 2 :=
        pow_le_pow_left₀ hq_nn hq_ub 2
      have hp2' : (|y|⁻¹ / π) ^ 2 = π⁻¹ ^ 2 * (y ^ 2)⁻¹ := by
        rw [div_pow, inv_pow, sq_abs]
        ring
      calc
        (1 / 4 - Real.arctan y ^ 2 / π ^ 2) ^ (k - 2) * (1 / 4 - Real.arctan y ^ 2 / π ^ 2) ^ 2
          ≤ (1 / 4) ^ (k - 2) * (|y|⁻¹ / π) ^ 2 :=
              mul_le_mul hp1 hp2 (sq_nonneg _) (by positivity)
        _ = (1 / 4) ^ (k - 2) * π⁻¹ ^ 2 * (y ^ 2)⁻¹ := by rw [hp2']; ring
    have hy2_cauchy : y ^ 2 * cauchyMedianPDFReal k 0 y ≤ C * cauchyPDFReal 0 1 y := by
      rw [cauchyMedianPDFReal_apply, sub_zero, cauchyPDFReal_def, sub_zero, NNReal.coe_one,
        one_pow, mul_one]
      have hfac_nn : 0 ≤ (Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2 := by
        positivity
      have hinv_nn : 0 ≤ (1 + y ^ 2)⁻¹ := by positivity
      calc
        y ^ 2 * (((Nat.factorial (2 * k + 1) : ℝ) / ((Nat.factorial k : ℝ) ^ 2 * π)) *
            (1 / 4 - Real.arctan y ^ 2 / π ^ 2) ^ k * (1 + y ^ 2)⁻¹)
          = ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) *
              (1 / 4 - Real.arctan y ^ 2 / π ^ 2) ^ k *
              (y ^ 2 * (π⁻¹ * (1 + y ^ 2)⁻¹)) := by ring
        _ ≤ ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) *
              ((1 / 4) ^ (k - 2) * π⁻¹ ^ 2 * (y ^ 2)⁻¹) *
              (y ^ 2 * (π⁻¹ * (1 + y ^ 2)⁻¹)) := by gcongr
        _ = C * (π⁻¹ * (y ^ 2 + 1)⁻¹) := by
            dsimp only [C]
            field_simp [hy_ne]
            ring
    exact hy2_cauchy.trans (le_add_of_nonneg_left hpdf_nn)

/-- For odd sample sizes `2 * k + 1 ≥ 5` (`2 ≤ k`), the Cauchy sample median has finite second
moment. -/
theorem integrable_sq_cauchyMedianPDFReal_of_two_le {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    Integrable (fun z ↦ z ^ 2 * cauchyMedianPDFReal k θ z) := by
  have hshift : Integrable (fun z ↦ (z - θ) ^ 2 * cauchyMedianPDFReal k θ z) := by
    have hcomp := (integrable_sq_cauchyMedianPDFReal_zero_loc hk).comp_sub_right θ
    refine hcomp.congr (ae_of_all _ fun z ↦ ?_)
    simp [cauchyMedianPDFReal_apply]
  refine ((hshift.const_mul 2).add
    ((integrable_cauchyMedianPDFReal k θ).const_mul (2 * θ ^ 2))).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hpdf_nn : 0 ≤ cauchyMedianPDFReal k θ z := (cauchyMedianPDFReal_pos k θ z).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg z) hpdf_nn)]
  have hz2 : z ^ 2 ≤ 2 * (z - θ) ^ 2 + 2 * θ ^ 2 := by
    have hid : z = (z - θ) + θ := by ring
    rw [hid]
    nlinarith [sq_nonneg ((z - θ) - θ)]
  calc
    z ^ 2 * cauchyMedianPDFReal k θ z
      ≤ (2 * (z - θ) ^ 2 + 2 * θ ^ 2) * cauchyMedianPDFReal k θ z := by gcongr
    _ = 2 * ((z - θ) ^ 2 * cauchyMedianPDFReal k θ z) +
          2 * θ ^ 2 * cauchyMedianPDFReal k θ z := by ring

end SampleMedian

/-! ### Closed-Form Cauchy Kullback–Leibler Divergence -/

section KullbackLeibler

/-- Any two unit-scale Cauchy location measures are mutually absolutely continuous. -/
theorem cauchyMeasure_absolutelyContinuous (θ₁ θ₂ : ℝ) :
    cauchyMeasure θ₁ 1 ≪ cauchyMeasure θ₂ 1 :=
  InformationTheory.cauchyMeasure_absolutelyContinuous_cauchyMeasure
    θ₁ θ₂ one_ne_zero one_ne_zero

/-- Almost-everywhere formula for the log-likelihood ratio between two unit-scale Cauchy laws. -/
theorem llr_cauchyMeasure_ae (θ₁ θ₂ : ℝ) :
    llr (cauchyMeasure θ₁ 1) (cauchyMeasure θ₂ 1) =ᵐ[cauchyMeasure θ₁ 1]
      fun x ↦ Real.log (((x - θ₂) ^ 2 + 1) / ((x - θ₁) ^ 2 + 1)) := by
  have h := InformationTheory.llr_cauchyMeasure_ae θ₁ θ₂ one_ne_zero one_ne_zero
  simpa only [NNReal.coe_one, div_one, Real.log_one, zero_add, one_pow] using h

/-- Integrability of the log-likelihood ratio between two unit-scale Cauchy laws. -/
theorem integrable_llr_cauchyMeasure (θ₁ θ₂ : ℝ) :
    Integrable (llr (cauchyMeasure θ₁ 1) (cauchyMeasure θ₂ 1)) (cauchyMeasure θ₁ 1) :=
  InformationTheory.integrable_llr_cauchyMeasure θ₁ θ₂ one_ne_zero one_ne_zero

/-- Closed-form Kullback–Leibler divergence between two unit-scale Cauchy location measures. -/
theorem klDiv_cauchyMeasure (θ₁ θ₂ : ℝ) :
    InformationTheory.klDiv (cauchyMeasure θ₁ 1) (cauchyMeasure θ₂ 1) =
      ENNReal.ofReal (Real.log ((θ₁ - θ₂) ^ 2 + 4) - Real.log 4) := by
  rw [InformationTheory.klDiv_cauchyMeasure_same_scale θ₁ θ₂ one_ne_zero]
  congr 1
  have harg : 1 + (θ₁ - θ₂) ^ 2 / (4 * ((1 : ℝ≥0) : ℝ) ^ 2) =
      ((θ₁ - θ₂) ^ 2 + 4) / 4 := by
    simp only [NNReal.coe_one, one_pow, mul_one]
    ring
  rw [harg, Real.log_div (by positivity) (by norm_num)]

/-- Real-valued Kullback–Leibler divergence between two unit-scale Cauchy location measures. -/
theorem toReal_klDiv_cauchyMeasure (θ₁ θ₂ : ℝ) :
    (InformationTheory.klDiv (cauchyMeasure θ₁ 1) (cauchyMeasure θ₂ 1)).toReal =
      Real.log ((θ₁ - θ₂) ^ 2 + 4) - Real.log 4 := by
  rw [InformationTheory.toReal_klDiv_cauchyMeasure_same_scale θ₁ θ₂ one_ne_zero]
  have harg : 1 + (θ₁ - θ₂) ^ 2 / (4 * ((1 : ℝ≥0) : ℝ) ^ 2) =
      ((θ₁ - θ₂) ^ 2 + 4) / 4 := by
    simp only [NNReal.coe_one, one_pow, mul_one]
    ring
  rw [harg, Real.log_div (by positivity) (by norm_num)]

end KullbackLeibler

end Papers.arxiv_2208_03630
