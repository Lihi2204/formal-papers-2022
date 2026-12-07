module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_12250.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Activation Function Examples: ReLU, Heaviside, DReLU, and Hyperbolic Tangent

This module defines the concrete activation functions and frequency profiles analyzed in
Abrahamsen and Lin's study of antisymmetrized neural networks (`ReLU`, Heaviside step function,
normalized double ReLU, and `tanh`), and proves the Fourier inversion formula, origin bound,
tail decay rate, and roughness of `ReLU` in Lean with standard axioms.

## Main declarations

* Activation functions and frequency profiles: `reluAct`, `heavisideAct`, `dreluAct`, `reluHat`,
  `tanhAct`, `tanhHat`.
* Sine integral linear bound: `abs_sineIntegral_le_abs`.
* Tail decay exponent connections and cocompact ratio upgrade:
  `coe_le_tailDecay_of_hasUpperTailDecay`, `tailDecay_le_coe_of_hasLowerTildeTailDecay`,
  `tailDecay_eq_of_hasUpper_of_hasLowerTilde`, `tailDecay_eq_top_of_isSmooth`,
  `IsGeneralizedRoughActivation.tailDecay_eq`,
  `tendsto_pointToTail_cocompact_of_atTop_of_norm_neg`.
* ReLU Fourier inversion and roughness: `highPass_reluAct`, `lowPass_reluAct`,
  `hasFourierInversionDeg_reluAct`, `hasFourierInversion_reluAct`,
  `hasPolyOriginBound_reluHat`, `freqTail_reluHat`, `tailDecay_reluHat`,
  `isRoughActivation_reluHat`, `isStrictGeneralizedRoughActivation_reluHat`,
  `isGeneralizedRoughActivation_reluHat`.

## Source correspondence

* `reluAct`, `reluHat`, `tanhAct`, `tanhHat`: Table 1 (`tab:activationexamples`) of
  `arXiv:2205.12250v2`.
* `heavisideAct`, `dreluAct`: Section 2 and Section 10 of `arXiv:2205.12250v2`.
* `abs_sineIntegral_le_abs`, `highPass_reluAct`, `lowPass_reluAct`,
  `hasFourierInversionDeg_reluAct`: Appendix D of `arXiv:2205.12250v2`.
* `coe_le_tailDecay_of_hasUpperTailDecay`, `tailDecay_le_coe_of_hasLowerTildeTailDecay`,
  `tailDecay_eq_of_hasUpper_of_hasLowerTilde`, `tailDecay_eq_top_of_isSmooth`,
  `IsGeneralizedRoughActivation.tailDecay_eq`, `freqTail_reluHat`, `tailDecay_reluHat`,
  `isRoughActivation_reluHat`, `isStrictGeneralizedRoughActivation_reluHat`,
  `isGeneralizedRoughActivation_reluHat`: Section 3 and Section 9 of `arXiv:2205.12250v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

/-! ### Activation Function Definitions and Frequency Profiles -/

/-- ReLU activation function `τ_ReLU(y) = max(0, y)`. -/
@[expose]
def reluAct (y : ℝ) : ℂ :=
  ((max (0 : ℝ) y : ℝ) : ℂ)

/-- Heaviside step activation function `τ_HS(y) = 1_{y > 0}`. -/
@[expose]
def heavisideAct (y : ℝ) : ℂ :=
  if 0 < y then 1 else 0

/-- Normalized double ReLU (DReLU) activation `τ_κ(y) = κ max(-1, min(1, y))`. -/
@[expose]
def dreluAct (κ y : ℝ) : ℂ :=
  ((κ * max (-1 : ℝ) (min 1 y) : ℝ) : ℂ)

/-- Regular part of the Fourier transform of ReLU: `τ̂_ReLU(θ) = -(√(2π) θ^2)⁻¹` for `θ ≠ 0`. -/
@[expose]
def reluHat (θ : ℝ) : ℂ :=
  if θ = 0 then 0 else -((Real.sqrt (2 * Real.pi) * θ ^ 2)⁻¹ : ℂ)

/-- Hyperbolic tangent activation function `τ(y) = tanh(y)`. -/
@[expose]
def tanhAct (y : ℝ) : ℂ :=
  (Real.tanh y : ℂ)

/-- Fourier transform of `tanh`: `τ̂(θ) = -i √(π/2) / sinh(π θ / 2)` for `θ ≠ 0`. -/
@[expose]
def tanhHat (θ : ℝ) : ℂ :=
  if θ = 0 then 0
  else -Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ)

theorem reluAct_def (y : ℝ) : reluAct y = ((max (0 : ℝ) y : ℝ) : ℂ) := rfl

@[simp]
theorem reluAct_apply (y : ℝ) : reluAct y = ((max (0 : ℝ) y : ℝ) : ℂ) := rfl

theorem heavisideAct_def (y : ℝ) : heavisideAct y = if 0 < y then 1 else 0 := rfl

@[simp]
theorem heavisideAct_apply (y : ℝ) : heavisideAct y = if 0 < y then 1 else 0 := rfl

theorem dreluAct_def (κ y : ℝ) : dreluAct κ y = ((κ * max (-1 : ℝ) (min 1 y) : ℝ) : ℂ) := rfl

@[simp]
theorem dreluAct_apply (κ y : ℝ) : dreluAct κ y = ((κ * max (-1 : ℝ) (min 1 y) : ℝ) : ℂ) := rfl

theorem reluHat_def (θ : ℝ) :
    reluHat θ = if θ = 0 then 0 else -((Real.sqrt (2 * Real.pi) * θ ^ 2)⁻¹ : ℂ) := rfl

@[simp]
theorem reluHat_zero : reluHat 0 = 0 := ite_eq_left rfl

@[simp]
theorem reluHat_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    reluHat θ = -((Real.sqrt (2 * Real.pi) * θ ^ 2)⁻¹ : ℂ) := ite_eq_right hθ

theorem reluHat_neg (θ : ℝ) : reluHat (-θ) = reluHat θ := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · simp [hθ, neg_ne_zero.mpr hθ]

theorem tanhAct_def (y : ℝ) : tanhAct y = (Real.tanh y : ℂ) := rfl

@[simp]
theorem tanhAct_apply (y : ℝ) : tanhAct y = (Real.tanh y : ℂ) := rfl

theorem tanhHat_def (θ : ℝ) :
    tanhHat θ =
      if θ = 0 then 0
      else -Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ) :=
  rfl

@[simp]
theorem tanhHat_zero : tanhHat 0 = 0 := ite_eq_left rfl

@[simp]
theorem tanhHat_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    tanhHat θ =
      -Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ) :=
  ite_eq_right hθ

theorem tanhHat_neg (θ : ℝ) : tanhHat (-θ) = -tanhHat θ := by
  by_cases hθ : θ = 0
  · subst hθ; simp
  · simp only [tanhHat_of_ne_zero hθ, tanhHat_of_ne_zero (neg_ne_zero.mpr hθ)]
    have harg : Real.pi * -θ / 2 = -(Real.pi * θ / 2) := by ring
    rw [harg, Real.sinh_neg, Complex.ofReal_neg]
    ring

/-! ### Shared Symmetry and Null-Set Helpers -/

private lemma integrableOn_Iio_neg_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (t : ℝ) :
    IntegrableOn f (Set.Iio (-t)) ↔ IntegrableOn (fun θ : ℝ ↦ f (-θ)) (Set.Ioi t) := by
  have hpre : Neg.neg ⁻¹' Set.Iio (-t) = Set.Ioi t := by
    ext x
    simp
  have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Set.Iio (-t))
  rw [hpre] at hmp
  exact hmp.symm

private lemma setIntegral_Iio_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) :
    (∫ θ in Set.Iio (-t), f θ) = ∫ θ in Set.Ioi t, f (-θ) := by
  have hpre : Neg.neg ⁻¹' Set.Iio (-t) = Set.Ioi t := by
    ext x
    simp
  have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Iio (-t))
  rw [hpre] at h
  exact h.symm

private lemma ae_set_le_abs_eq_Iio_union_Ioi (t : ℝ) :
    {θ : ℝ | t ≤ |θ|} =ᵐ[volume] Set.Iio (-t) ∪ Set.Ioi t := by
  have hne : ∀ᵐ θ ∂volume, θ ≠ -t ∧ θ ≠ t := by
    rw [ae_iff]
    refine measure_mono_null (t := ({-t, t} : Set ℝ)) (fun θ hθ ↦ ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_and, not_not] at hθ
      by_cases h1 : θ = -t
      · simp [h1]
      · simp [hθ h1]
    · exact Set.Finite.measure_zero (by simp) volume
  filter_upwards [hne] with θ hθ
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, le_abs]
  constructor
  · rintro (h | h)
    · exact Or.inr (lt_of_le_of_ne h (Ne.symm hθ.2))
    · exact Or.inl (lt_of_le_of_ne (by linarith) hθ.1)
  · rintro (h | h)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

private lemma ae_set_le_abs_eq_lt_abs (t : ℝ) :
    {θ : ℝ | t ≤ |θ|} =ᵐ[volume] {θ : ℝ | t < |θ|} := by
  have hne : ∀ᵐ θ ∂volume, θ ≠ -t ∧ θ ≠ t := by
    rw [ae_iff]
    refine measure_mono_null (t := ({-t, t} : Set ℝ)) (fun θ hθ ↦ ?_) ?_
    · simp only [Set.mem_ofPred_eq, not_and, not_not] at hθ
      by_cases h1 : θ = -t
      · simp [h1]
      · simp [hθ h1]
    · exact Set.Finite.measure_zero (by simp) volume
  filter_upwards [hne] with θ hθ
  simp only [le_abs, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl (lt_of_le_of_ne h (Ne.symm hθ.2))
    · exact Or.inr (lt_of_le_of_ne h fun heq ↦ hθ.1 (by linarith))
  · rintro (h | h)
    · exact Or.inl h.le
    · exact Or.inr h.le

private lemma measurable_reluHat : Measurable reluHat :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-! ### Sine Integral Linear Bound -/

/-- Pointwise linear bound `|Si(y)| ≤ |y|`. -/
theorem abs_sineIntegral_le_abs (y : ℝ) : |Real.sineIntegral y| ≤ |y| := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → |Real.sineIntegral x| ≤ x by
    rcases le_total 0 y with hy | hy
    · simpa [abs_of_nonneg hy] using hnonneg y hy
    · have hny : 0 ≤ -y := neg_nonneg.mpr hy
      rw [← abs_neg (Real.sineIntegral y), ← Real.sineIntegral_neg, abs_of_nonpos hy]
      exact hnonneg (-y) hny
  intro x hx
  rw [Real.sineIntegral_def]
  calc
    |∫ s in (0 : ℝ)..x, Real.sinc s|
      ≤ ∫ s in (0 : ℝ)..x, |Real.sinc s| :=
        intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ _s in (0 : ℝ)..x, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hx
          (Real.continuous_sinc.abs.intervalIntegrable 0 x)
          intervalIntegrable_const (fun s _ ↦ Real.abs_sinc_le_one s)
    _ = x := by simp

/-! ### ReLU High-Pass, Low-Pass, Fourier Inversion, and Roughness -/

private lemma integrableOn_cos_div_sq_Ioi {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ Real.cos (θ * y) / θ ^ 2) (Set.Ioi ε) := by
  have hint_rpow : IntegrableOn (fun θ : ℝ ↦ θ ^ (-(2 : ℝ))) (Set.Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hε
  refine hint_rpow.mono' (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
  have hθ0 : 0 < θ := lt_trans hε hθ
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hθ0), div_eq_mul_inv,
    ← Real.rpow_natCast θ 2, ← Real.rpow_neg hθ0.le]
  simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (θ * y))
    (Real.rpow_nonneg hθ0.le (-(2 : ℝ)))

private lemma intervalIntegral_cos_div_sq_eq {ε R y : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    (∫ θ in ε..R, Real.cos (θ * y) / θ ^ 2) =
      Real.cos (ε * y) / ε - Real.cos (R * y) / R -
        y * (Real.sineIntegral (R * y) - Real.sineIntegral (ε * y)) := by
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc ε R := by
    rw [Set.uIcc_of_le hR]
    intro h0
    linarith [h0.1]
  have hu : ∀ θ ∈ Set.uIcc ε R,
      HasDerivAt (fun t ↦ Real.cos (t * y)) (-y * Real.sin (θ * y)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ t * y) (1 * y) θ := (hasDerivAt_id θ).mul_const y
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (θ * y)).comp θ h1
  have hv : ∀ θ ∈ Set.uIcc ε R, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (θ ^ (-2 : ℤ)) θ := by
    intro θ hθ
    have hθ0 : θ ≠ 0 := fun h ↦ h0_not_mem (h ▸ hθ)
    convert (hasDerivAt_inv hθ0).neg using 1
    rw [zpow_neg, zpow_two, sq]
    ring
  have hu' : IntervalIntegrable (fun θ ↦ -y * Real.sin (θ * y)) volume ε R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hv' : IntervalIntegrable (fun θ : ℝ ↦ θ ^ (-2 : ℤ)) volume ε R := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ θ ^ (-2 : ℤ)) (Set.uIcc ε R) := by
      refine ContinuousOn.zpow₀ continuousOn_id _ fun θ hθ ↦ Or.inl ?_
      exact fun h ↦ h0_not_mem (h ▸ hθ)
    exact hcont.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs :
      (∫ θ in ε..R, Real.cos (θ * y) * θ ^ (-2 : ℤ)) =
        ∫ θ in ε..R, Real.cos (θ * y) / θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [zpow_neg, zpow_two, sq, div_eq_mul_inv]
  have hrhs_int :
      (∫ θ in ε..R, (-y * Real.sin (θ * y)) * -θ⁻¹) =
        y * (Real.sineIntegral (R * y) - Real.sineIntegral (ε * y)) := by
    by_cases hy : y = 0
    · subst hy
      simp
    · have hcongr :
          (∫ θ in ε..R, (-y * Real.sin (θ * y)) * -θ⁻¹) =
            y * (y * ∫ θ in ε..R, Real.sinc (θ * y)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        have hθ0 : θ ≠ 0 := fun h ↦ h0_not_mem (h ▸ hθ)
        have hθy0 : θ * y ≠ 0 := mul_ne_zero hθ0 hy
        rw [Real.sinc_of_ne_zero hθy0]
        field_simp [hθ0, hy]
      have hcomp := intervalIntegral.integral_comp_mul_right Real.sinc hy (a := ε) (b := R)
      have hadj :
          (∫ x in (ε * y)..(R * y), Real.sinc x) =
            Real.sineIntegral (R * y) - Real.sineIntegral (ε * y) := by
        have hsum := intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 (ε * y))
          (Real.continuous_sinc.intervalIntegrable (μ := volume) (ε * y) (R * y))
        rw [Real.sineIntegral_def, Real.sineIntegral_def]
        linarith
      rw [hcongr, hcomp, smul_eq_mul, hadj]
      field_simp [hy]
  rw [← hlhs, hibp, hrhs_int]
  ring

private lemma tendsto_cos_mul_div_self_atTop (y : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.cos (R * y) / R) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_eq_mul_inv]
  simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (R * y)) (inv_nonneg.mpr hR.le)

private lemma tendsto_mul_sineIntegral_mul_atTop (y : ℝ) :
    Tendsto (fun R : ℝ ↦ y * Real.sineIntegral (R * y)) atTop (𝓝 (Real.pi * |y| / 2)) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hlim : Tendsto (fun R : ℝ ↦ R * y) atTop atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg hy tendsto_id
    have hcomp : Tendsto (fun R : ℝ ↦ y * Real.sineIntegral (R * y)) atTop
        (𝓝 (y * -(Real.pi / 2))) :=
      (Real.tendsto_sineIntegral_atBot.comp hlim).const_mul y
    have heq : y * -(Real.pi / 2) = Real.pi * |y| / 2 := by
      rw [abs_of_neg hy]
      ring
    rwa [heq] at hcomp
  · simp
  · have hlim : Tendsto (fun R : ℝ ↦ R * y) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hy tendsto_id
    have hcomp : Tendsto (fun R : ℝ ↦ y * Real.sineIntegral (R * y)) atTop
        (𝓝 (y * (Real.pi / 2))) :=
      (Real.tendsto_sineIntegral_atTop.comp hlim).const_mul y
    have heq : y * (Real.pi / 2) = Real.pi * |y| / 2 := by
      rw [abs_of_pos hy]
      ring
    rwa [heq] at hcomp

private lemma integral_Ioi_cos_div_sq {ε y : ℝ} (hε : 0 < ε) :
    (∫ θ in Set.Ioi ε, Real.cos (θ * y) / θ ^ 2) =
      Real.cos (ε * y) / ε - Real.pi * |y| / 2 + y * Real.sineIntegral (ε * y) := by
  have hint := integrableOn_cos_div_sq_Ioi hε y
  have h1 : Tendsto (fun R : ℝ ↦ ∫ θ in ε..R, Real.cos (θ * y) / θ ^ 2) atTop
      (𝓝 (∫ θ in Set.Ioi ε, Real.cos (θ * y) / θ ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi ε hint tendsto_id
  have h2 : Tendsto
      (fun R : ℝ ↦ Real.cos (ε * y) / ε - Real.cos (R * y) / R -
        (y * Real.sineIntegral (R * y) - y * Real.sineIntegral (ε * y)))
      atTop
      (𝓝 (Real.cos (ε * y) / ε - 0 - (Real.pi * |y| / 2 - y * Real.sineIntegral (ε * y)))) := by
    refine (tendsto_const_nhds.sub (tendsto_cos_mul_div_self_atTop y)).sub ?_
    exact (tendsto_mul_sineIntegral_mul_atTop y).sub
      (tendsto_const_nhds (x := y * Real.sineIntegral (ε * y)))
  have hev : (fun R : ℝ ↦ ∫ θ in ε..R, Real.cos (θ * y) / θ ^ 2) =ᶠ[atTop]
      (fun R : ℝ ↦ Real.cos (ε * y) / ε - Real.cos (R * y) / R -
        (y * Real.sineIntegral (R * y) - y * Real.sineIntegral (ε * y))) := by
    filter_upwards [eventually_ge_atTop ε] with R hR
    simpa only [mul_sub] using intervalIntegral_cos_div_sq_eq hε hR
  have hlim := tendsto_nhds_unique (h1.congr' hev) h2
  linarith

private lemma norm_reluHat_eq {θ : ℝ} (hθ : θ ≠ 0) :
    ‖reluHat θ‖ = (Real.sqrt (2 * Real.pi))⁻¹ * |θ| ^ (-(2 : ℝ)) := by
  rw [reluHat_of_ne_zero hθ, norm_neg, norm_inv]
  have hcast : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (θ : ℂ) ^ 2 =
      ((Real.sqrt (2 * Real.pi) * θ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_ne_zero hθ)),
    mul_inv, ← sq_abs θ, ← Real.rpow_natCast |θ| 2, ← Real.rpow_neg (abs_nonneg θ)]
  norm_num

private lemma integrableOn_reluHat_gt_abs {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn reluHat {θ : ℝ | ε < |θ|} := by
  have hset : {θ : ℝ | ε < |θ|} = Set.Iio (-ε) ∪ Set.Ioi ε := by
    ext θ; simp [lt_abs, lt_neg, or_comm]
  rw [hset]
  have hint_Ioi : IntegrableOn reluHat (Set.Ioi ε) := by
    have hdom : IntegrableOn (fun θ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * θ ^ (-(2 : ℝ)))
        (Set.Ioi ε) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hε).const_mul _
    refine hdom.mono' measurable_reluHat.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
    have hθ0 : 0 < θ := lt_trans hε hθ
    rw [norm_reluHat_eq hθ0.ne', abs_of_pos hθ0]
  have hint_Iio : IntegrableOn reluHat (Set.Iio (-ε)) := by
    rw [integrableOn_Iio_neg_iff]
    simpa [reluHat_neg] using hint_Ioi
  exact hint_Iio.union hint_Ioi

/-- Explicit high-pass integral formula for ReLU (Appendix D, Equation 62). -/
theorem highPass_reluAct (ε y : ℝ) (hε : 0 < ε) :
    highPass reluHat ε y =
      (|y| / 2 : ℂ) - (Real.cos (ε * y) / (Real.pi * ε) : ℂ) -
        (y * Real.sineIntegral (ε * y) / Real.pi : ℂ) := by
  have hint_gt : IntegrableOn (fun θ : ℝ ↦ reluHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)))
      {θ : ℝ | ε < |θ|} := by
    refine ((integrableOn_reluHat_gt_abs hε).bdd_mul (c := 1)
      (by fun_prop : Measurable (fun θ : ℝ ↦
        Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)))).aestronglyMeasurable ?_).congr
      (ae_of_all _ fun θ ↦ mul_comm _ _)
    refine ae_of_all _ fun θ ↦ ?_
    have harg : Complex.I * (θ : ℂ) * (y : ℂ) = ((θ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hset : {θ : ℝ | ε < |θ|} = Set.Iio (-ε) ∪ Set.Ioi ε := by
    ext θ; simp [lt_abs, lt_neg, or_comm]
  have hdisj : Disjoint (Set.Iio (-ε)) (Set.Ioi ε) :=
    Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hint_Ioi : IntegrableOn
      (fun θ : ℝ ↦ reluHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) (Set.Ioi ε) :=
    hint_gt.mono_set (hset ▸ Set.subset_union_right)
  have hint_Iio : IntegrableOn
      (fun θ : ℝ ↦ reluHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) (Set.Iio (-ε)) :=
    hint_gt.mono_set (hset ▸ Set.subset_union_left)
  have hneg_int :
      (∫ θ in Set.Iio (-ε), reluHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) =
        ∫ θ in Set.Ioi ε, reluHat θ * Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) := by
    rw [setIntegral_Iio_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
    rw [reluHat_neg, Complex.ofReal_neg]
    congr 2
    ring
  have hint_Ioi_neg : IntegrableOn
      (fun θ : ℝ ↦ reluHat θ * Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ))) (Set.Ioi ε) := by
    have hcomp := (integrableOn_Iio_neg_iff
      (fun θ : ℝ ↦ reluHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) ε).mp hint_Iio
    refine hcomp.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [reluHat_neg, Complex.ofReal_neg]
    congr 2
    ring
  have hcomb :
      (∫ θ in {θ : ℝ | ε < |θ|}, reluHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) =
        ∫ θ in Set.Ioi ε,
          (-((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 2) *
            ((Real.cos (θ * y) / θ ^ 2 : ℝ) : ℂ) := by
    rw [hset, setIntegral_union hdisj measurableSet_Ioi hint_Iio hint_Ioi, hneg_int,
      ← integral_add hint_Ioi_neg hint_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    have hθ0 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hε hθ).ne'
    rw [reluHat_of_ne_zero (lt_trans hε hθ).ne']
    have hcos :
        Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) +
            Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) =
          2 * (Real.cos (θ * y) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) =
          Complex.exp (((θ * y : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) =
          Complex.exp (-(((θ * y : ℝ) : ℂ) * Complex.I)) := by push_cast; ring_nf
      rw [h1, h2, Complex.ofReal_cos, Complex.cos, add_comm]
      ring
    calc
      -((Real.sqrt (2 * Real.pi) * (θ : ℂ) ^ 2)⁻¹) *
            Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) +
          -((Real.sqrt (2 * Real.pi) * (θ : ℂ) ^ 2)⁻¹) *
            Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))
        = -((Real.sqrt (2 * Real.pi) * (θ : ℂ) ^ 2)⁻¹) *
            (Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) +
              Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) := by ring
      _ = -((Real.sqrt (2 * Real.pi) * (θ : ℂ) ^ 2)⁻¹) * (2 * (Real.cos (θ * y) : ℂ)) := by
            rw [hcos]
      _ = (-((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * 2) *
            ((Real.cos (θ * y) / θ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_div, Complex.ofReal_pow]
            field_simp [hθ0]
  rw [highPass_def, hcomb, integral_const_mul, integral_complex_ofReal,
    integral_Ioi_cos_div_sq hε]
  have hsqrt_sq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (-((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * 2 *
          (((Real.cos (ε * y) : ℝ) : ℂ) / (ε : ℂ) - (Real.pi : ℂ) * ((|y| : ℝ) : ℂ) / 2 +
            (y : ℂ) * (Real.sineIntegral (ε * y) : ℂ)))
      = -(2 : ℂ) * (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2)⁻¹ *
          (((Real.cos (ε * y) : ℝ) : ℂ) / (ε : ℂ) - (Real.pi : ℂ) * ((|y| : ℝ) : ℂ) / 2 +
            (y : ℂ) * (Real.sineIntegral (ε * y) : ℂ)) := by ring
    _ = -(Real.pi : ℂ)⁻¹ *
          (((Real.cos (ε * y) : ℝ) : ℂ) / (ε : ℂ) - (Real.pi : ℂ) * ((|y| : ℝ) : ℂ) / 2 +
            (y : ℂ) * (Real.sineIntegral (ε * y) : ℂ)) := by
          rw [hsqrt_sq]
          field_simp [hpi_ne]
    _ = ((|y| : ℝ) : ℂ) / 2 - ((Real.cos (ε * y) : ℝ) : ℂ) / ((Real.pi : ℂ) * (ε : ℂ)) -
          (y : ℂ) * (Real.sineIntegral (ε * y) : ℂ) / (Real.pi : ℂ) := by
          field_simp [hpi_ne, hε_ne]
          ring

/-- Explicit low-pass remainder formula for ReLU (Appendix D, Equation 63). -/
theorem lowPass_reluAct (ε y : ℝ) (hε : 0 < ε) :
    lowPass reluAct reluHat ε y =
      (y / 2 : ℂ) + (Real.cos (ε * y) / (Real.pi * ε) : ℂ) +
        (y * Real.sineIntegral (ε * y) / Real.pi : ℂ) := by
  rw [lowPass_def, reluAct_apply, highPass_reluAct ε y hε]
  have hmax : ((max (0 : ℝ) y : ℝ) : ℂ) = ((|y| : ℝ) : ℂ) / 2 + (y / 2 : ℂ) := by
    rcases le_total 0 y with hy | hy
    · rw [max_eq_right hy, abs_of_nonneg hy]
      ring
    · rw [max_eq_left hy, abs_of_nonpos hy]
      push_cast; ring
  rw [hmax]
  ring

private lemma abs_cos_sub_one_le_half_sq (z : ℝ) : |Real.cos z - 1| ≤ z ^ 2 / 2 := by
  have hid : Real.cos z - 1 = -2 * Real.sin (z / 2) ^ 2 := by
    have h2 : Real.cos z = Real.cos (2 * (z / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (z / 2)]
  rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  have hsin : |Real.sin (z / 2)| ^ 2 ≤ (z / 2) ^ 2 := by
    calc
      |Real.sin (z / 2)| ^ 2 ≤ |z / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := z / 2)) 2
      _ = (z / 2) ^ 2 := sq_abs _
  linarith

/-- Bounded-degree Fourier inversion for ReLU (`deg = 1`, `p(y) = y/2`, `C_ε = 1/(πε)`,
`g(y) = (3/(2π)) y^2`; Appendix D, Equation 64). -/
theorem hasFourierInversionDeg_reluAct :
    HasFourierInversionDeg reluAct reluHat 1 := by
  refine ⟨?_, measurable_reluHat, fun _ hε ↦ integrableOn_reluHat_gt_abs hε, ?_⟩
  · exact (Complex.continuous_ofReal.comp (continuous_const.max continuous_id)).measurable
  refine ⟨Polynomial.C (1 / 2 : ℂ) * Polynomial.X,
    fun ε ↦ ((Real.pi * ε)⁻¹ : ℂ),
    fun y ↦ (3 / (2 * Real.pi)) * y ^ 2,
    Polynomial.C (3 / (2 * Real.pi)) * Polynomial.X ^ 2,
    1, 1, ?_, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · intro y
    refine ⟨by positivity, ?_⟩
    simp [sq_abs]
  · intro ε hε _ y
    rw [lowPass_reluAct ε y hε]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hdiff :
        (y / 2 : ℂ) + (Real.cos (ε * y) / (Real.pi * ε) : ℂ) +
            (y * Real.sineIntegral (ε * y) / Real.pi : ℂ) -
          (1 / 2 : ℂ) * (y : ℂ) - ((Real.pi * ε)⁻¹ : ℂ) =
          (((Real.cos (ε * y) - 1) / (Real.pi * ε) +
            y * Real.sineIntegral (ε * y) / Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have hpi : 0 < Real.pi := Real.pi_pos
    calc
      |(Real.cos (ε * y) - 1) / (Real.pi * ε) + y * Real.sineIntegral (ε * y) / Real.pi|
        ≤ |(Real.cos (ε * y) - 1) / (Real.pi * ε)| + |y * Real.sineIntegral (ε * y) / Real.pi| :=
          abs_add_le _ _
      _ = |Real.cos (ε * y) - 1| / (Real.pi * ε) + |y| * |Real.sineIntegral (ε * y)| / Real.pi := by
          rw [abs_div, abs_of_pos (mul_pos hpi hε), abs_div, abs_of_pos hpi, abs_mul]
      _ ≤ ((ε * y) ^ 2 / 2) / (Real.pi * ε) + |y| * |ε * y| / Real.pi := by
          refine add_le_add ?_ ?_
          · exact div_le_div_of_nonneg_right (abs_cos_sub_one_le_half_sq (ε * y))
              (mul_pos hpi hε).le
          · exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_sineIntegral_le_abs (ε * y)) (abs_nonneg y)) hpi.le
      _ = 1 * ε * ((3 / (2 * Real.pi)) * y ^ 2) := by
          rw [abs_mul, abs_of_pos hε]
          have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
          have hε0 : ε ≠ 0 := hε.ne'
          have hpi0 : Real.pi ≠ 0 := hpi.ne'
          calc
            ((ε * y) ^ 2 / 2) / (Real.pi * ε) + |y| * (ε * |y|) / Real.pi
              = (ε * y ^ 2) / (2 * Real.pi) + (ε * |y| ^ 2) / Real.pi := by
                  field_simp [hε0, hpi0]
            _ = (ε * y ^ 2) / (2 * Real.pi) + (ε * y ^ 2) / Real.pi := by rw [hsq]
            _ = 1 * ε * ((3 / (2 * Real.pi)) * y ^ 2) := by ring

/-- Fourier inversion property for ReLU. -/
theorem hasFourierInversion_reluAct :
    HasFourierInversion reluAct reluHat :=
  (hasFourierInversion_iff_exists_deg reluAct reluHat).mpr ⟨1, hasFourierInversionDeg_reluAct⟩

/-- Origin pole bound `‖τ̂_ReLU(θ)‖ ≤ (√(2π))⁻¹ |θ|^{-2}` near `θ = 0`. -/
theorem hasPolyOriginBound_reluHat :
    HasPolyOriginBound reluHat := by
  refine ⟨2, (Real.sqrt (2 * Real.pi))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  intro θ hθ _
  rw [norm_reluHat_eq hθ, Real.rpow_neg (abs_nonneg θ)]
  norm_num

/-- Exact frequency tail `T_{τ̂_ReLU}(t) = (3π)⁻¹ t^{-3}` for `t > 0`. -/
theorem freqTail_reluHat (t : ℝ) (ht : 0 < t) :
    freqTail reluHat t = (3 * Real.pi)⁻¹ * t ^ (-(3 : ℝ)) := by
  have hdisj : Disjoint (Set.Iio (-t)) (Set.Ioi t) :=
    Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  have hint_Ioi : IntegrableOn (fun θ : ℝ ↦ ‖reluHat θ‖ ^ 2) (Set.Ioi t) := by
    have heq : Set.EqOn (fun θ : ℝ ↦ ‖reluHat θ‖ ^ 2)
        (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * θ ^ (-(4 : ℝ))) (Set.Ioi t) := by
      intro θ hθ
      have hθ0 : 0 < θ := lt_trans ht hθ
      dsimp only
      rw [norm_reluHat_eq hθ0.ne', abs_of_pos hθ0, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (θ ^ (-(2 : ℝ))) 2, ← Real.rpow_mul hθ0.le]
      norm_num
    have hbase : IntegrableOn (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * θ ^ (-(4 : ℝ))) (Set.Ioi t) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) ht).const_mul _
    exact hbase.congr_fun heq.symm measurableSet_Ioi
  have hint_Iio : IntegrableOn (fun θ : ℝ ↦ ‖reluHat θ‖ ^ 2) (Set.Iio (-t)) := by
    rw [integrableOn_Iio_neg_iff]
    simpa [reluHat_neg] using hint_Ioi
  have hneg_int :
      (∫ θ in Set.Iio (-t), ‖reluHat θ‖ ^ 2) = ∫ θ in Set.Ioi t, ‖reluHat θ‖ ^ 2 := by
    rw [setIntegral_Iio_neg]
    simp [reluHat_neg]
  have hIoi_val :
      (∫ θ in Set.Ioi t, ‖reluHat θ‖ ^ 2) = (2 * Real.pi)⁻¹ * (t ^ (-(3 : ℝ)) / 3) := by
    have heq : Set.EqOn (fun θ : ℝ ↦ ‖reluHat θ‖ ^ 2)
        (fun θ : ℝ ↦ (2 * Real.pi)⁻¹ * θ ^ (-(4 : ℝ))) (Set.Ioi t) := by
      intro θ hθ
      have hθ0 : 0 < θ := lt_trans ht hθ
      dsimp only
      rw [norm_reluHat_eq hθ0.ne', abs_of_pos hθ0, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (θ ^ (-(2 : ℝ))) 2, ← Real.rpow_mul hθ0.le]
      norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) ht]
    norm_num
  rw [freqTail_def, setIntegral_congr_set (ae_set_le_abs_eq_Iio_union_Ioi t),
    setIntegral_union hdisj measurableSet_Ioi hint_Iio hint_Ioi, hneg_int, hIoi_val]
  ring

/-- ReLU is a rough activation function with decay exponent `k = 2` (tail decay `K = 3`). -/
theorem isRoughActivation_reluHat :
    IsRoughActivation reluHat 2 := by
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨by norm_num, -1, -1, by norm_num, by norm_num,
    (Real.sqrt (2 * Real.pi))⁻¹, (Real.sqrt (2 * Real.pi))⁻¹, 1,
    hc_pos, le_rfl, zero_lt_one, ?_, ?_⟩
  · intro θ hθ
    have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
    refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * θ ^ (-(2 : ℝ)), le_rfl, le_rfl, ?_⟩
    rw [reluHat_of_ne_zero hθ0.ne', Real.rpow_neg hθ0.le]
    norm_num
    ring
  · intro θ hθ
    have hθ0 : 0 < -θ := by linarith
    refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * (-θ) ^ (-(2 : ℝ)), le_rfl, le_rfl, ?_⟩
    rw [reluHat_of_ne_zero (by linarith), Real.rpow_neg hθ0.le]
    norm_num
    ring

private lemma hasUpperTailDecay_reluHat :
    HasUpperTailDecay reluHat 3 := by
  refine ⟨?_, (3 * Real.pi)⁻¹, inv_pos.mpr (by positivity), 1, zero_lt_one, ?_⟩
  · intro t ht
    rw [integrableOn_congr_set_ae (ae_set_le_abs_eq_lt_abs t)]
    have hs : MeasurableSet {θ : ℝ | t < |θ|} := measurableSet_lt measurable_const measurable_norm
    have hdom : IntegrableOn (fun θ : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * t⁻¹ ^ 2) * ‖reluHat θ‖)
        {θ : ℝ | t < |θ|} :=
      (integrableOn_reluHat_gt_abs ht).norm.const_mul _
    refine hdom.mono' (measurable_reluHat.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with θ hθ
    have htθ : t < |θ| := hθ
    have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at htθ; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [norm_reluHat_eq hθ0, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (abs_nonneg θ), Real.rpow_natCast, ← inv_pow]
    gcongr
  · intro t ht
    rw [freqTail_reluHat t (lt_of_lt_of_le zero_lt_one ht)]

private lemma hasLowerTildeTailDecay_reluHat :
    HasLowerTildeTailDecay reluHat 3 := by
  refine ⟨(3 * Real.pi)⁻¹, inv_pos.mpr (by positivity), 0, 2, by norm_num, ?_⟩
  intro t ht
  rw [freqTail_reluHat t (by linarith)]
  simp

private lemma gaussian_shift_reluHat_lower {σ θ : ℝ}
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 2) (hθ : 1 ≤ |θ|) :
    (3 / 100 : ℝ) ≤
      ((∫ z : ℝ, reluHat (if 0 ≤ θ then θ + |z| else θ - |z|)
        ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)))) / reluHat θ).re := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  set μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at hθ; linarith
  have h_re_ratio :
      ((∫ z : ℝ, reluHat (if 0 ≤ θ then θ + |z| else θ - |z|) ∂μ) / reluHat θ).re =
        ∫ z : ℝ, |θ| ^ 2 / (|θ| + |z|) ^ 2 ∂μ := by
    have hpoint : ∀ z : ℝ,
        reluHat (if 0 ≤ θ then θ + |z| else θ - |z|) / reluHat θ =
          ((|θ| ^ 2 / (|θ| + |z|) ^ 2 : ℝ) : ℂ) := by
      intro z
      split_ifs with hs
      · have hpos1 : 0 < θ := lt_of_lt_of_le zero_lt_one (abs_of_nonneg hs ▸ hθ)
        have hpos2 : 0 < θ + |z| := by linarith [abs_nonneg z]
        rw [reluHat_of_ne_zero hpos2.ne', reluHat_of_ne_zero hpos1.ne', abs_of_nonneg hs]
        have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
        have h1 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos1.ne'
        have h2 : ((θ + |z| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos2.ne'
        rw [Complex.ofReal_add] at h2
        push_cast
        field_simp [hsqrt, h1, h2]
      · have hneg1 : θ < 0 := not_le.mp hs
        have habs : |θ| = -θ := abs_of_neg hneg1
        have hneg2 : θ - |z| < 0 := by linarith [abs_nonneg z]
        rw [reluHat_of_ne_zero hneg2.ne, reluHat_of_ne_zero hneg1.ne, habs]
        have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
        have h1 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg1.ne
        have h2 : ((-θ + |z| : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by linarith [abs_nonneg z])
        have h2' : ((θ - |z| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg2.ne
        rw [Complex.ofReal_add, Complex.ofReal_neg] at h2
        rw [Complex.ofReal_sub] at h2'
        push_cast
        field_simp [hsqrt, h1, h2, h2']
        ring
    have hdiv :
        (∫ z : ℝ, reluHat (if 0 ≤ θ then θ + |z| else θ - |z|) ∂μ) / reluHat θ =
          ∫ z : ℝ, ((|θ| ^ 2 / (|θ| + |z|) ^ 2 : ℝ) : ℂ) ∂μ := by
      rw [div_eq_mul_inv, mul_comm, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [mul_comm, ← div_eq_mul_inv, hpoint z]
    rw [hdiv, integral_complex_ofReal, Complex.ofReal_re]
  rw [h_re_ratio]
  set A : Set ℝ := {z : ℝ | |z| ≤ 4}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_norm measurable_const
  have hint_g : Integrable (fun z : ℝ ↦ |θ| ^ 2 / (|θ| + |z|) ^ 2) μ := by
    refine Integrable.of_bound
      (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact pow_le_pow_left₀ (abs_nonneg θ) (by linarith [abs_nonneg z]) 2
  have hlow_on_A : ∀ z ∈ A, (1 / 25 : ℝ) ≤ |θ| ^ 2 / (|θ| + |z|) ^ 2 := by
    intro z hz
    have hz4 : |z| ≤ 4 := hz
    have hden : (|θ| + |z|) ^ 2 ≤ 25 * |θ| ^ 2 := by
      have hlin : |θ| + |z| ≤ 5 * |θ| := by linarith
      calc
        (|θ| + |z|) ^ 2 ≤ (5 * |θ|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        _ = 25 * |θ| ^ 2 := by ring
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hθ)]
  have hset_int :
      (1 / 25 : ℝ) * μ.real A ≤ ∫ z : ℝ, |θ| ^ 2 / (|θ| + |z|) ^ 2 ∂μ := by
    calc
      (1 / 25 : ℝ) * μ.real A
        = ∫ _z in A, (1 / 25 : ℝ) ∂μ := by simp [Measure.real, mul_comm]
      _ ≤ ∫ z in A, |θ| ^ 2 / (|θ| + |z|) ^ 2 ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
            hint_g.integrableOn hA_meas hlow_on_A
      _ ≤ ∫ z : ℝ, |θ| ^ 2 / (|θ| + |z|) ^ 2 ∂μ :=
          setIntegral_le_integral hint_g (ae_of_all _ fun _ ↦ by positivity)
  have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal' 2 (by simp) (μ := 0) (v := v)).integrable_norm_rpow
        (by simp) (by simp)
  have hcompl_bound : μ.real Aᶜ ≤ 1 / 4 := by
    have hmarkov :
        (16 : ℝ) * μ.real {z : ℝ | (16 : ℝ) ≤ z ^ 2} ≤ ∫ z : ℝ, z ^ 2 ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq 16
    have hsub : Aᶜ ⊆ {z : ℝ | (16 : ℝ) ≤ z ^ 2} := by
      intro z hz
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
      have hsq : (4 : ℝ) ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ (by norm_num) hz.le 2
      rw [sq_abs] at hsq
      simp only [Set.mem_ofPred_eq]
      linarith
    have hmeas_mono : μ.real Aᶜ ≤ μ.real {z : ℝ | (16 : ℝ) ≤ z ^ 2} :=
      measureReal_mono hsub
    have hsq_val : ∫ z : ℝ, z ^ 2 ∂μ = σ ^ 2 := by
      rw [TauCeti.Probability.integral_sq_gaussianReal, hv_coe]
      ring
    have hσ_sq : σ ^ 2 ≤ 4 := by nlinarith
    linarith
  have hA_prob : (3 / 4 : ℝ) ≤ μ.real A := by
    have huniv : μ.real A + μ.real Aᶜ = μ.real Set.univ := by
      rw [← measureReal_union disjoint_compl_right hA_meas.compl, Set.union_compl_self]
    rw [probReal_univ] at huniv
    linarith
  linarith

/-! ### Tail Decay Exponent Connections and Generalized Roughness -/

/-- An upper tail bound `T_{τ̂}(t) ≤ C t^{-K}` implies `K ≤ tailDecay τhat`. -/
theorem coe_le_tailDecay_of_hasUpperTailDecay {τhat : ℝ → ℂ} {K : ℝ}
    (h : HasUpperTailDecay τhat K) : (K : EReal) ≤ tailDecay τhat := by
  rw [hasUpperTailDecay_def] at h
  rcases h with ⟨_, C, hC, t₀, _, hbound⟩
  have hle : ∀ a : ℝ, a < K → (a : EReal) ≤ tailDecay τhat := by
    intro a ha
    have haK : 0 < K - a := sub_pos.mpr ha
    have hlog_large : ∀ᶠ t : ℝ in Filter.atTop, Real.log C / (K - a) ≤ Real.log t :=
      (tendsto_atTop.mp Real.tendsto_log_atTop) (Real.log C / (K - a))
    have hev : ∀ᶠ t : ℝ in Filter.atTop,
        (a : EReal) ≤
          if freqTail τhat t = 0 then (⊤ : EReal)
          else ((-Real.log (freqTail τhat t) / Real.log t : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop (1 : ℝ), hlog_large]
        with t ht_t₀ ht1 hlogC
      split_ifs with hft
      · exact le_top
      · rw [EReal.coe_le_coe_iff]
        have ht_pos : 0 < t := lt_trans zero_lt_one ht1
        have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
        have hft_pos : 0 < freqTail τhat t :=
          lt_of_le_of_ne (freqTail_nonneg τhat t) (Ne.symm hft)
        have hlog_le : Real.log (freqTail τhat t) ≤ Real.log C - K * Real.log t := by
          have h1 : Real.log (freqTail τhat t) ≤ Real.log (C * t ^ (-K)) :=
            Real.log_le_log hft_pos (hbound t ht_t₀)
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos ht_pos (-K)).ne',
            Real.log_rpow ht_pos (-K)] at h1
          linarith
        have hC_le : Real.log C ≤ K * Real.log t - a * Real.log t :=
          by linarith [show Real.log t * (K - a) = K * Real.log t - a * Real.log t by ring,
            (div_le_iff₀ haK).mp hlogC]
        rw [le_div_iff₀ hlogt_pos]
        linarith
    rw [tailDecay_def]
    exact le_trans (Filter.le_liminf_of_le (h := hev)) Filter.liminf_le_limsup
  by_contra! hlt
  obtain ⟨a, ha1, ha2⟩ := EReal.exists_between_coe_real hlt
  exact not_le_of_gt ha1 (hle a (EReal.coe_lt_coe_iff.mp ha2))

/-- A lower tilde tail bound `c t^{-K} (log t)^{-p} ≤ T_{τ̂}(t)` implies `tailDecay τhat ≤ K`. -/
theorem tailDecay_le_coe_of_hasLowerTildeTailDecay {τhat : ℝ → ℂ} {K : ℝ}
    (h : HasLowerTildeTailDecay τhat K) : tailDecay τhat ≤ (K : EReal) := by
  rw [hasLowerTildeTailDecay_def] at h
  rcases h with ⟨c, hc, p, t₀, ht₀, hbound⟩
  have hle : ∀ b : ℝ, K < b → tailDecay τhat ≤ (b : EReal) := by
    intro b hb
    have hloglog :
        Filter.Tendsto (fun t : ℝ ↦ Real.log (Real.log t) / Real.log t) Filter.atTop (𝓝 0) := by
      have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) Filter.atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      have hcomp := h0.comp Real.tendsto_log_atTop
      simp only [Function.comp_def, Real.rpow_one] at hcomp
      exact hcomp
    have hconst :
        Filter.Tendsto (fun t : ℝ ↦ (-Real.log c) / Real.log t) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hrhs_tend :
        Filter.Tendsto
          (fun t : ℝ ↦ K + (-Real.log c) / Real.log t +
            (p : ℝ) * (Real.log (Real.log t) / Real.log t))
          Filter.atTop (𝓝 K) := by
      simpa using (tendsto_const_nhds.add hconst).add (tendsto_const_nhds.mul hloglog)
    have hrhs_lt :
        ∀ᶠ t : ℝ in Filter.atTop,
          K + (-Real.log c) / Real.log t +
            (p : ℝ) * (Real.log (Real.log t) / Real.log t) < b :=
      hrhs_tend.eventually_lt_const hb
    have hev : ∀ᶠ t : ℝ in Filter.atTop,
        (if freqTail τhat t = 0 then (⊤ : EReal)
          else ((-Real.log (freqTail τhat t) / Real.log t : ℝ) : EReal)) ≤ (b : EReal) := by
      filter_upwards [eventually_ge_atTop t₀, hrhs_lt] with t ht_t₀ hlt_b
      have ht1 : 1 < t := lt_of_lt_of_le ht₀ ht_t₀
      have ht_pos : 0 < t := lt_trans zero_lt_one ht1
      have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
      have hlow_pos : 0 < c * t ^ (-K) * (Real.log t) ^ (-(p : ℤ)) :=
        mul_pos (mul_pos hc (Real.rpow_pos_of_pos ht_pos (-K)))
          (zpow_pos hlogt_pos (-(p : ℤ)))
      have hft_pos : 0 < freqTail τhat t := lt_of_lt_of_le hlow_pos (hbound t ht_t₀)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hft_pos.ne'), EReal.coe_le_coe_iff]
      have hlog_le :
          Real.log (c * t ^ (-K) * (Real.log t) ^ (-(p : ℤ))) ≤ Real.log (freqTail τhat t) :=
        Real.log_le_log hlow_pos (hbound t ht_t₀)
      have hlog_eq :
          Real.log (c * t ^ (-K) * (Real.log t) ^ (-(p : ℤ))) =
            Real.log c - K * Real.log t - (p : ℝ) * Real.log (Real.log t) := by
        rw [Real.log_mul (mul_pos hc (Real.rpow_pos_of_pos ht_pos (-K))).ne'
            (zpow_pos hlogt_pos (-(p : ℤ))).ne',
          Real.log_mul hc.ne' (Real.rpow_pos_of_pos ht_pos (-K)).ne',
          Real.log_rpow ht_pos (-K), Real.log_zpow (Real.log t) (-(p : ℤ))]
        push_cast
        ring
      have hdiv_le :
          -Real.log (freqTail τhat t) / Real.log t ≤
            K + (-Real.log c) / Real.log t +
              (p : ℝ) * (Real.log (Real.log t) / Real.log t) := by
        have hneg : -Real.log (freqTail τhat t) ≤
            -(Real.log c - K * Real.log t - (p : ℝ) * Real.log (Real.log t)) := by
          linarith
        calc
          -Real.log (freqTail τhat t) / Real.log t
            ≤ -(Real.log c - K * Real.log t - (p : ℝ) * Real.log (Real.log t)) / Real.log t :=
              div_le_div_of_nonneg_right hneg hlogt_pos.le
          _ = K + (-Real.log c) / Real.log t +
                (p : ℝ) * (Real.log (Real.log t) / Real.log t) := by
              have hlogt0 : Real.log t ≠ 0 := hlogt_pos.ne'
              field_simp [hlogt0]
              ring
      exact le_trans hdiv_le hlt_b.le
    rw [tailDecay_def]
    exact Filter.limsup_le_of_le (h := hev)
  by_contra! hlt
  obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real hlt
  exact not_le_of_gt hb2 (hle b (EReal.coe_lt_coe_iff.mp hb1))

/-- Combined upper and lower tilde tail bounds determine `tailDecay τhat = K`. -/
theorem tailDecay_eq_of_hasUpper_of_hasLowerTilde {τhat : ℝ → ℂ} {K : ℝ}
    (hup : HasUpperTailDecay τhat K) (hlo : HasLowerTildeTailDecay τhat K) :
    tailDecay τhat = (K : EReal) :=
  le_antisymm (tailDecay_le_coe_of_hasLowerTildeTailDecay hlo)
    (coe_le_tailDecay_of_hasUpperTailDecay hup)

/-- Smooth activations have infinite tail decay exponent `tailDecay τhat = ⊤`. -/
theorem tailDecay_eq_top_of_isSmooth {τhat : ℝ → ℂ} (h : IsSmoothActivation τhat) :
    tailDecay τhat = ⊤ := by
  rw [isSmoothActivation_def] at h
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hlt : (y : EReal) < ((y + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  exact lt_of_lt_of_le hlt (coe_le_tailDecay_of_hasUpperTailDecay (h (y + 1)))

/-- Generalized rough activations with exponent `K` satisfy `tailDecay τhat = K`. -/
theorem IsGeneralizedRoughActivation.tailDecay_eq {τhat : ℝ → ℂ} {K : ℝ}
    (h : IsGeneralizedRoughActivation τhat K) : tailDecay τhat = (K : EReal) := by
  rw [isGeneralizedRoughActivation_def] at h
  exact tailDecay_eq_of_hasUpper_of_hasLowerTilde h.2.1 h.2.2.1

/-- For an activation whose frequency magnitude is even, `Filter.atTop` decay of the
pointwise-to-tail ratio `‖τ̂(θ)‖^2 / T_{τ̂}(|θ|)` upgrades to `Filter.cocompact ℝ`. -/
theorem tendsto_pointToTail_cocompact_of_atTop_of_norm_neg {τhat : ℝ → ℂ}
    (hnorm : ∀ θ : ℝ, ‖τhat (-θ)‖ = ‖τhat θ‖)
    (hlim : Filter.Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|)
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|)
      (Filter.cocompact ℝ) (𝓝 0) := by
  have heq :
      (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2 / freqTail τhat |θ|) =
        (fun t : ℝ ↦ ‖τhat t‖ ^ 2 / freqTail τhat |t|) ∘ (fun θ : ℝ ↦ ‖θ‖) := by
    ext θ
    dsimp only [Function.comp_def]
    rw [Real.norm_eq_abs, abs_abs]
    rcases le_total 0 θ with hθ | hθ
    · rw [abs_of_nonneg hθ]
    · rw [abs_of_nonpos hθ, hnorm θ]
  rw [heq]
  exact hlim.comp (tendsto_norm_cocompact_atTop (E := ℝ))

/-- ReLU satisfies the strict (literal-threshold) generalized roughness condition (`K = 3`). -/
theorem isStrictGeneralizedRoughActivation_reluHat :
    IsStrictGeneralizedRoughActivation reluHat 3 := by
  refine ⟨by norm_num, hasUpperTailDecay_reluHat, hasLowerTildeTailDecay_reluHat, ?_,
    3 / 100, by norm_num, ?_⟩
  · have hlim : Tendsto (fun θ : ℝ ↦ (3 / 2 : ℝ) * |θ|⁻¹) (Filter.cocompact ℝ) (𝓝 0) := by
      convert (tendsto_inv_atTop_zero.const_mul (3 / 2 : ℝ)).comp
        (tendsto_norm_cocompact_atTop (E := ℝ)) using 1
      · ext θ; simp [Real.norm_eq_abs]
      · simp
    refine hlim.congr' ?_
    have hev : ∀ᶠ θ : ℝ in Filter.cocompact ℝ, 1 ≤ |θ| :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_ge_atTop (1 : ℝ))
    filter_upwards [hev] with θ hθ
    have hθ0 : 0 < |θ| := lt_of_lt_of_le zero_lt_one hθ
    rw [freqTail_reluHat |θ| hθ0, norm_reluHat_eq (abs_pos.mp hθ0),
      mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (|θ| ^ (-(2 : ℝ))) 2, ← Real.rpow_mul hθ0.le]
    have hpow : |θ| ^ (-(2 : ℝ) * ((2 : ℕ) : ℝ)) = |θ| ^ (-(3 : ℝ)) * |θ|⁻¹ := by
      rw [← Real.rpow_neg_one |θ|, ← Real.rpow_add hθ0]
      norm_num
    have hne : |θ| ^ (-(3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hθ0 _).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hpow]
    field_simp [hne, hpi]
  · intro σ hσ θ hθ _
    have hθ1 : 1 ≤ |θ| := (lt_of_not_ge fun hle ↦ hθ (abs_le.mp hle)).le
    exact gaussian_shift_reluHat_lower hσ.1 hσ.2 hθ1

/-- ReLU satisfies the generalized roughness condition (`K = 3`). -/
theorem isGeneralizedRoughActivation_reluHat :
    IsGeneralizedRoughActivation reluHat 3 :=
  isStrictGeneralizedRoughActivation_reluHat.isGeneralizedRoughActivation

/-- ReLU has frequency tail decay exponent `tailDecay reluHat = 3`. -/
theorem tailDecay_reluHat : tailDecay reluHat = (3 : EReal) :=
  isGeneralizedRoughActivation_reluHat.tailDecay_eq

end Papers.arxiv_2205_12250

end
