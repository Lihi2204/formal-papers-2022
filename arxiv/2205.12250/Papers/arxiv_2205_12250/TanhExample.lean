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

public import Papers.arxiv_2205_12250.ActivationExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Hyperbolic Tangent Activation: Fourier Inversion, Origin Bound, and Smoothness

This module establishes the low-pass integral representation, bounded-degree and general Fourier
inversion formulas, origin pole bound, super-polynomial frequency tail decay, and smoothness of the
hyperbolic tangent activation (`tanhAct`, `tanhHat`) in Lean with standard axioms.

## Main declarations

* `lowPass_tanhAct`: truncated Fourier integral identity for `tanhAct` (Appendix D, Equation 65).
* `hasFourierInversionDeg_tanhAct`, `hasFourierInversion_tanhAct`: bounded-degree (`deg = 0`) and
  general Fourier inversion properties for `tanhAct` (Appendix D, Equation 66).
* `hasPolyOriginBound_tanhHat`: origin pole bound `‖τ̂_tanh(θ)‖ ≤ √(2/π) |θ|^{-1}` near `θ = 0`.
* `isSmoothActivation_tanhHat`: super-polynomial frequency tail decay `IsSmoothActivation tanhHat`
  (Section 3 and Section 9).
* `tailDecay_tanhHat`: Fourier tail decay exponent `tailDecay tanhHat = ⊤` (Section 3,
  Definition 2).

## Source correspondence

* `lowPass_tanhAct`, `hasFourierInversionDeg_tanhAct`, `hasFourierInversion_tanhAct`: Appendix D
  of `arXiv:2205.12250v1`.
* `hasPolyOriginBound_tanhHat`, `isSmoothActivation_tanhHat`, `tailDecay_tanhHat`: Section 3 and
  Section 9 of `arXiv:2205.12250v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

/-! ### Hyperbolic Tangent Low-Pass, Fourier Inversion, and Smoothness -/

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

private lemma measurable_tanhHat : Measurable tanhHat :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

private lemma norm_tanhHat_le_inv_abs {θ : ℝ} (hθ : θ ≠ 0) :
    ‖tanhHat θ‖ ≤ Real.sqrt (2 / Real.pi) * |θ|⁻¹ := by
  rw [tanhHat_of_ne_zero hθ, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    Complex.norm_real, Real.norm_eq_abs, Real.abs_sinh,
    show |Real.pi * θ / 2| = Real.pi * |θ| / 2 by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
  have hu_pos : 0 < Real.pi * |θ| / 2 := by positivity
  have hsinh_ge : Real.pi * |θ| / 2 ≤ Real.sinh (Real.pi * |θ| / 2) :=
    Real.self_le_sinh_iff.mpr hu_pos.le
  calc
    Real.sqrt (Real.pi / 2) / Real.sinh (Real.pi * |θ| / 2)
      ≤ Real.sqrt (Real.pi / 2) / (Real.pi * |θ| / 2) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hu_pos hsinh_ge
    _ = Real.sqrt (2 / Real.pi) * |θ|⁻¹ := by
        have hsqrt : Real.sqrt (Real.pi / 2) / (Real.pi / 2) = Real.sqrt (2 / Real.pi) := by
          have hp0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
          have h20 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
          rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), div_div_div_eq]
          have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
            (Real.mul_self_sqrt Real.pi_pos.le).symm
          have h2_eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 :=
            (Real.mul_self_sqrt (by norm_num)).symm
          calc Real.sqrt Real.pi * 2 / (Real.sqrt 2 * Real.pi)
              = Real.sqrt Real.pi * (Real.sqrt 2 * Real.sqrt 2) /
                  (Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by
                rw [← hpi_eq, ← h2_eq]
            _ = Real.sqrt 2 / Real.sqrt Real.pi := by
                field_simp [hp0.ne', h20.ne']
        calc
          Real.sqrt (Real.pi / 2) / (Real.pi * |θ| / 2)
            = (Real.sqrt (Real.pi / 2) / (Real.pi / 2)) * |θ|⁻¹ := by ring
          _ = Real.sqrt (2 / Real.pi) * |θ|⁻¹ := by rw [hsqrt]

private lemma norm_tanhHat_le_exp {θ : ℝ} (hθ : 1 ≤ |θ|) :
    ‖tanhHat θ‖ ≤ 4 * Real.sqrt (Real.pi / 2) * Real.exp (-Real.pi * |θ| / 2) := by
  have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at hθ; linarith
  rw [tanhHat_of_ne_zero hθ0, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    Complex.norm_real, Real.norm_eq_abs, Real.abs_sinh,
    show |Real.pi * θ / 2| = Real.pi * |θ| / 2 by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
  set u : ℝ := Real.pi * |θ| / 2
  have hu : 1 ≤ u := by
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    have hmul : 2 * 1 ≤ Real.pi * |θ| := mul_le_mul hpi hθ (by positivity) (by positivity)
    dsimp [u]
    linarith
  have hexp_neg : Real.exp (-u) ≤ Real.exp u / 2 := by
    have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp u := by
      calc
        (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ u + 1 := by linarith
        _ ≤ Real.exp u := Real.add_one_le_exp u
    linarith
  have hsinh : Real.exp u / 4 ≤ Real.sinh u := by
    rw [Real.sinh_eq]
    linarith
  calc
    Real.sqrt (Real.pi / 2) / Real.sinh u
      ≤ Real.sqrt (Real.pi / 2) / (Real.exp u / 4) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsinh
    _ = 4 * Real.sqrt (Real.pi / 2) * Real.exp (-Real.pi * |θ| / 2) := by
        have hneg : -Real.pi * |θ| / 2 = -u := by simp [u]; ring
        rw [hneg, Real.exp_neg]
        ring

private lemma integrableOn_tanhHat_gt_abs {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn tanhHat {θ : ℝ | ε < |θ|} := by
  have hIoi : IntegrableOn tanhHat (Set.Ioi ε) := by
    have h1 : IntegrableOn tanhHat (Set.Ioc ε 1) := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).const_mul
        (Real.sqrt (2 / Real.pi) * ε⁻¹)).mono'
        measurable_tanhHat.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hθ0 : 0 < θ := lt_trans hε hθ.1
      refine le_trans (norm_tanhHat_le_inv_abs hθ0.ne') ?_
      rw [abs_of_pos hθ0]
      calc Real.sqrt (2 / Real.pi) * θ⁻¹
          ≤ Real.sqrt (2 / Real.pi) * ε⁻¹ :=
            mul_le_mul_of_nonneg_left ((inv_le_inv₀ hθ0 hε).mpr hθ.1.le) (by positivity)
        _ = Real.sqrt (2 / Real.pi) * ε⁻¹ * 1 := (mul_one _).symm
    have h2 : IntegrableOn tanhHat (Set.Ioi 1) := by
      have hexp_half : IntegrableOn (fun θ : ℝ ↦ Real.exp (-Real.pi * θ / 2)) (Set.Ioi 1) := by
        have h := integrableOn_exp_mul_Ioi (a := -Real.pi / 2)
          (by linarith [Real.pi_pos]) 1
        refine h.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioi
        ring_nf
      refine (hexp_half.const_mul (4 * Real.sqrt (Real.pi / 2))).mono'
        measurable_tanhHat.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
      have hθpos : 0 < θ := lt_trans zero_lt_one hθ
      have hθ1 : 1 ≤ |θ| := by rw [abs_of_pos hθpos]; exact hθ.le
      refine le_trans (norm_tanhHat_le_exp hθ1) ?_
      rw [abs_of_pos hθpos]
    have hunion : Set.Ioi ε ⊆ Set.Ioc ε 1 ∪ Set.Ioi 1 := by
      intro θ hθ
      rcases le_or_gt θ 1 with hle | hgt
      · exact Or.inl ⟨hθ, hle⟩
      · exact Or.inr hgt
    exact (h1.union h2).mono_set hunion
  have hIio : IntegrableOn tanhHat (Set.Iio (-ε)) := by
    rw [integrableOn_Iio_neg_iff]
    simpa [tanhHat_neg] using hIoi
  have hset : {θ : ℝ | ε < |θ|} = Set.Iio (-ε) ∪ Set.Ioi ε := by
    ext θ; simp [lt_abs, lt_neg, or_comm]
  rw [hset]
  exact hIio.union hIoi

private lemma norm_cexp_I_mul_sub_one_le (z : ℝ) :
    ‖Complex.exp (Complex.I * (z : ℂ)) - 1‖ ≤ |z| := by
  have hdiff : Complex.exp (Complex.I * (z : ℂ)) - 1 =
      ((Real.cos z - 1 : ℝ) : ℂ) + Complex.I * (Real.sin z : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hnorm_sq : ‖Complex.exp (Complex.I * (z : ℂ)) - 1‖ ^ 2 ≤ |z| ^ 2 := by
    have hre : (Complex.exp (Complex.I * (z : ℂ)) - 1).re = Real.cos z - 1 := by
      rw [hdiff, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]
      ring
    have him : (Complex.exp (Complex.I * (z : ℂ)) - 1).im = Real.sin z := by
      rw [hdiff, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re]
      ring
    calc ‖Complex.exp (Complex.I * (z : ℂ)) - 1‖ ^ 2
        = Complex.normSq (Complex.exp (Complex.I * (z : ℂ)) - 1) :=
          (Complex.normSq_eq_norm_sq _).symm
      _ = (Real.cos z - 1) ^ 2 + Real.sin z ^ 2 := by
          rw [Complex.normSq_apply, hre, him]; ring
      _ = 2 - 2 * Real.cos z := by
          have h1 : Real.cos z ^ 2 + Real.sin z ^ 2 = 1 := Real.cos_sq_add_sin_sq z
          linarith
      _ = 4 * Real.sin (z / 2) ^ 2 := by
          have h2 : Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
            have hcos := Real.cos_two_mul (z / 2)
            have hsin : Real.sin (z / 2) ^ 2 + Real.cos (z / 2) ^ 2 = 1 :=
              Real.sin_sq_add_cos_sq (z / 2)
            rw [show 2 * (z / 2) = z by ring] at hcos
            linarith
          linarith
      _ ≤ 4 * (z / 2) ^ 2 := by
          have hsin_sq : Real.sin (z / 2) ^ 2 ≤ (z / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (z / 2)), ← sq_abs (z / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
          linarith
      _ = |z| ^ 2 := by rw [sq_abs]; ring
  exact le_of_sq_le_sq hnorm_sq (abs_nonneg z)

private lemma integrable_tanhHat_mul_cexp_sub_one (y : ℝ) :
    Integrable (fun θ : ℝ ↦
      tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)) := by
  have hmeas : AEStronglyMeasurable
      (fun θ : ℝ ↦ tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)) :=
    (measurable_tanhHat.mul (by fun_prop)).aestronglyMeasurable
  have hIoc : IntegrableOn
      (fun θ : ℝ ↦ tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1))
      (Set.Icc (-1) 1) := by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).const_mul
      (Real.sqrt (2 / Real.pi) * |y|)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ _
    by_cases hθ : θ = 0
    · simp only [hθ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self,
        norm_zero]
      positivity
    · rw [norm_mul]
      have h1 : ‖tanhHat θ‖ ≤ Real.sqrt (2 / Real.pi) * |θ|⁻¹ := norm_tanhHat_le_inv_abs hθ
      have harg : Complex.I * (θ : ℂ) * (y : ℂ) = Complex.I * ((θ * y : ℝ) : ℂ) := by
        push_cast; ring
      have h2 : ‖Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1‖ ≤ |θ| * |y| := by
        rw [harg, ← abs_mul]
        exact norm_cexp_I_mul_sub_one_le (θ * y)
      calc
        ‖tanhHat θ‖ * ‖Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1‖
          ≤ (Real.sqrt (2 / Real.pi) * |θ|⁻¹) * (|θ| * |y|) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = Real.sqrt (2 / Real.pi) * |y| * 1 := by
            have hθabs : |θ| ≠ 0 := abs_ne_zero.mpr hθ
            field_simp [hθabs]
  have hgt : IntegrableOn
      (fun θ : ℝ ↦ tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1))
      {θ : ℝ | (1 : ℝ) < |θ|} := by
    refine ((integrableOn_tanhHat_gt_abs zero_lt_one).bdd_mul (c := 2)
      (by fun_prop : Measurable (fun θ : ℝ ↦
        Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)).aestronglyMeasurable ?_).congr
      (ae_of_all _ fun θ ↦ mul_comm _ _)
    filter_upwards with θ
    have harg : Complex.I * (θ : ℂ) * (y : ℂ) = ((θ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    calc
      ‖Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [harg, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  have huniv : (Set.univ : Set ℝ) = Set.Icc (-1) 1 ∪ {θ : ℝ | (1 : ℝ) < |θ|} := by
    ext θ
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq, true_iff]
    by_cases h : |θ| ≤ 1
    · exact Or.inl (abs_le.mp h)
    · exact Or.inr (not_le.mp h)
  rw [← integrableOn_univ, huniv]
  exact hIoc.union hgt

private lemma integral_Ioi_exp_neg_mul_sin_param {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    (∫ θ in Set.Ioi (0 : ℝ), Real.exp (-(a * θ)) * Real.sin (θ * y)) =
      y / (a ^ 2 + y ^ 2) := by
  have hcomp := MeasureTheory.integral_comp_mul_right_Ioi
    (fun x : ℝ ↦ Real.exp (-(x * (a / y))) * Real.sin x) (0 : ℝ) hy
  have heq : (fun θ : ℝ ↦ Real.exp (-(a * θ)) * Real.sin (θ * y)) =
      fun θ : ℝ ↦ Real.exp (-(θ * y * (a / y))) * Real.sin (θ * y) := by
    ext θ
    have hy0 : y ≠ 0 := hy.ne'
    have harg : a * θ = θ * y * (a / y) := by field_simp [hy0]
    rw [harg]
  rw [heq, hcomp, zero_mul, smul_eq_mul,
    TauCeti.integral_Ioi_exp_neg_mul_mul_sin (div_pos ha hy)]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp [hy0]
  ring

private lemma hasSum_two_exp_neg_mul_sin {θ y : ℝ} (hθ : 0 < θ) :
    HasSum (fun k : ℕ ↦
      2 * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) * θ)) * Real.sin (θ * y))
      (Real.sin (θ * y) / Real.sinh (Real.pi * θ / 2)) := by
  set u : ℝ := Real.pi * θ / 2
  have hu : 0 < u := by positivity
  set r : ℝ := Real.exp (-2 * u)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun k : ℕ ↦ 2 * Real.exp (-u) * Real.sin (θ * y) * r ^ k)
      ((2 * Real.exp (-u) * Real.sin (θ * y)) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left _
  have hterm : (fun k : ℕ ↦ 2 * Real.exp (-u) * Real.sin (θ * y) * r ^ k) =
      fun k : ℕ ↦ 2 * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) * θ)) * Real.sin (θ * y) := by
    ext k
    simp only [r, ← Real.exp_nat_mul]
    calc (2 * Real.exp (-u) * Real.sin (θ * y)) * Real.exp ((k : ℝ) * (-2 * u))
        = 2 * (Real.exp (-u) * Real.exp ((k : ℝ) * (-2 * u))) * Real.sin (θ * y) := by ring
      _ = 2 * Real.exp (-u + (k : ℝ) * (-2 * u)) * Real.sin (θ * y) := by rw [← Real.exp_add]
      _ = 2 * Real.exp (-(((2 * (k : ℝ) + 1) * Real.pi / 2) * θ)) * Real.sin (θ * y) := by
          congr 3; simp [u]; ring
  have hval : (2 * Real.exp (-u) * Real.sin (θ * y)) * (1 - r)⁻¹ =
      Real.sin (θ * y) / Real.sinh u := by
    rw [Real.sinh_eq]
    have hexp_pos : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hsub : Real.exp u - Real.exp (-u) ≠ 0 := by
      have : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have h1r : 1 - r = Real.exp (-u) * (Real.exp u - Real.exp (-u)) := by
      simp only [r]
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      have h0 : -u + u = 0 := by ring
      have h2 : -u + -u = -2 * u := by ring
      rw [h0, h2, Real.exp_zero]
    rw [h1r, Real.exp_neg]
    field_simp [hexp_pos, hsub]
  rw [← hterm, ← hval]
  exact hgeom

private lemma integral_Ioi_sin_div_sinh_of_pos {y : ℝ} (hy : 0 < y) :
    (∫ θ in Set.Ioi (0 : ℝ), Real.sin (θ * y) / Real.sinh (Real.pi * θ / 2)) =
      Real.tanh y := by
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi / 2
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by positivity
  let F : ℕ → ℝ → ℝ := fun k θ ↦ 2 * Real.exp (-(a k * θ)) * Real.sin (θ * y)
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioi 0) := by
    intro k
    have hexp := (integrableOn_exp_mul_Ioi (a := -a k) (neg_lt_zero.mpr (ha_pos k)) 0).const_mul 2
    refine hexp.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ _
    dsimp [F]
    change |2 * Real.exp (-(a k * θ)) * Real.sin (θ * y)| ≤ 2 * Real.exp (-a k * θ)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    have hle : |Real.sin (θ * y)| ≤ 1 := Real.abs_sin_le_one (θ * y)
    have hexp_eq : Real.exp (-(a k * θ)) = Real.exp (-a k * θ) := by ring_nf
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le hle) (by positivity)
  have hF_norm_le : ∀ k : ℕ,
      (∫ θ in Set.Ioi (0 : ℝ), ‖F k θ‖) ≤ 8 * y / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    intro k
    have hdom : IntegrableOn (fun θ : ℝ ↦ (2 * y) * (θ * Real.exp (-(a k * θ)))) (Set.Ioi 0) := by
      have hintg := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a k)
        (by norm_num) (ha_pos k)
      have heq : (fun θ : ℝ ↦ (2 * y) * (θ ^ ((2 : ℝ) - 1) * Real.exp (-(a k * θ)))) =ᵐ[
          volume.restrict (Set.Ioi 0)]
          fun θ : ℝ ↦ (2 * y) * (θ * Real.exp (-(a k * θ))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ _
        have h1 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [h1, Real.rpow_one]
      exact (hintg.const_mul (2 * y)).congr heq
    have hdom_val :
        (∫ θ in Set.Ioi (0 : ℝ), (2 * y) * (θ * Real.exp (-(a k * θ)))) =
          8 * y / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
      have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a k) (by norm_num) (ha_pos k)
      have h1 : (2 : ℝ) - 1 = 1 := by norm_num
      have hg2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      simp_rw [h1, Real.rpow_one, hg2] at hg
      have heq : (∫ θ in Set.Ioi (0 : ℝ), θ * Real.exp (-(a k * θ))) =
          (1 / a k) ^ 2 * 1 := by
        simpa [Real.rpow_two] using hg
      rw [integral_const_mul, heq]
      simp only [a]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpi, hk]
      ring
    calc
      (∫ θ in Set.Ioi (0 : ℝ), ‖F k θ‖)
        ≤ ∫ θ in Set.Ioi (0 : ℝ), (2 * y) * (θ * Real.exp (-(a k * θ))) := by
          refine setIntegral_mono_on (hF_int k).norm hdom measurableSet_Ioi fun θ hθ ↦ ?_
          have hθ0 : 0 < θ := hθ
          dsimp [F]
          change |2 * Real.exp (-(a k * θ)) * Real.sin (θ * y)| ≤
            2 * y * (θ * Real.exp (-(a k * θ)))
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (Real.exp_pos _)]
          have hsin : |Real.sin (θ * y)| ≤ θ * y := by
            calc
              |Real.sin (θ * y)| ≤ |θ * y| := Real.abs_sin_le_abs
              _ = θ * y := abs_of_pos (mul_pos hθ0 hy)
          calc
            2 * Real.exp (-(a k * θ)) * |Real.sin (θ * y)|
              ≤ 2 * Real.exp (-(a k * θ)) * (θ * y) :=
                mul_le_mul_of_nonneg_left hsin (by positivity)
            _ = (2 * y) * (θ * Real.exp (-(a k * θ))) := by ring
      _ = 8 * y / ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) := hdom_val
  have hsum_norm : Summable fun k : ℕ ↦ ∫ θ in Set.Ioi (0 : ℝ), ‖F k θ‖ := by
    have hcomp : Summable fun k : ℕ ↦ (8 * y / Real.pi ^ 2) * (((k : ℝ) + 1) ^ 2)⁻¹ := by
      have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
        (Real.summable_one_div_nat_pow.mpr one_lt_two).congr fun n ↦ one_div _
      simpa [Nat.cast_add, Nat.cast_one] using
        (hbase.comp_injective Nat.succ_injective).mul_left (8 * y / Real.pi ^ 2)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hcomp
    refine le_trans (hF_norm_le k) ?_
    have hk1 : ((k : ℝ) + 1) ^ 2 ≤ (2 * (k : ℝ) + 1) ^ 2 := by
      have : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact pow_le_pow_left₀ (by positivity) this 2
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_comm (((2 * (k : ℝ) + 1) ^ 2)⁻¹),
      ← mul_assoc (8 * y)]
    gcongr
  have hae_tsum :
      (fun θ : ℝ ↦ Real.sin (θ * y) / Real.sinh (Real.pi * θ / 2)) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun θ : ℝ ↦ ∑' k : ℕ, F k θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
    exact (hasSum_two_exp_neg_mul_sin hθ).tsum_eq.symm
  rw [integral_congr_ae hae_tsum,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  have hterm_int :
      (fun k : ℕ ↦ ∫ θ in Set.Ioi (0 : ℝ), F k θ) =
        fun k : ℕ ↦ (2 / Real.pi) *
          (2 * (2 * y / Real.pi) / ((2 * y / Real.pi) ^ 2 + (2 * (k : ℝ) + 1) ^ 2)) := by
    ext k
    dsimp [F]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_Ioi_exp_neg_mul_sin_param (ha_pos k) hy]
    simp only [a]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hden]
    ring
  rw [hterm_int]
  have hseries := (TauCeti.hasSum_pi_div_two_mul_tanh (2 * y / Real.pi)).mul_left (2 / Real.pi)
  have harg : Real.pi * (2 * y / Real.pi) / 2 = y := by
    field_simp [Real.pi_ne_zero]
  have hlim_eq : 2 / Real.pi * (Real.pi / 2 * Real.tanh (Real.pi * (2 * y / Real.pi) / 2)) =
      Real.tanh y := by
    rw [harg]
    field_simp [Real.pi_ne_zero]
  rw [hseries.tsum_eq, hlim_eq]

private lemma integral_Ioi_sin_div_sinh (y : ℝ) :
    (∫ θ in Set.Ioi (0 : ℝ), Real.sin (θ * y) / Real.sinh (Real.pi * θ / 2)) =
      Real.tanh y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hpos : 0 < -y := neg_pos.mpr hy
    have heq : (fun θ : ℝ ↦ Real.sin (θ * y) / Real.sinh (Real.pi * θ / 2)) =
        fun θ : ℝ ↦ -(Real.sin (θ * (-y)) / Real.sinh (Real.pi * θ / 2)) := by
      ext θ
      have : θ * y = -(θ * (-y)) := by ring
      rw [this, Real.sin_neg, neg_div]
    rw [heq, integral_neg, integral_Ioi_sin_div_sinh_of_pos hpos, ← Real.tanh_neg, neg_neg]
  · simp
  · exact integral_Ioi_sin_div_sinh_of_pos hy

private lemma global_fourier_tanh (y : ℝ) :
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ θ : ℝ, tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1) =
      (Real.tanh y : ℂ) := by
  have hint := integrable_tanhHat_mul_cexp_sub_one y
  have hsplit :
      (∫ θ : ℝ, tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)) =
        (∫ θ in Set.Iio (0 : ℝ),
            tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)) +
          (∫ θ in Set.Ioi (0 : ℝ),
            tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)) := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
    have hunion : Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = ({(0 : ℝ)} : Set ℝ)ᶜ := by
      ext θ
      rcases lt_trichotomy θ 0 with hlt | rfl | hgt
      · simp [ne_of_lt hlt]
      · simp
      · simp [ne_of_gt hgt]
    have hcompl_ae : ({(0 : ℝ)} : Set ℝ)ᶜ =ᵐ[volume] (Set.univ : Set ℝ) := by
      rw [ae_eq_univ, compl_compl]
      exact (measure_singleton (0 : ℝ) : (volume : Measure ℝ) {0} = 0)
    rw [← setIntegral_univ, ← setIntegral_congr_set hcompl_ae, ← hunion,
      setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hneg_int :
      (∫ θ in Set.Iio (0 : ℝ), tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)) =
        ∫ θ in Set.Ioi (0 : ℝ),
          (-tanhHat θ) * (Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) - 1) := by
    have h0 : (-0 : ℝ) = 0 := neg_zero
    conv_lhs => rw [← h0]
    rw [setIntegral_Iio_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
    rw [tanhHat_neg, Complex.ofReal_neg]
    congr 2
    ring
  have hint_Ioi_neg : IntegrableOn
      (fun θ : ℝ ↦ (-tanhHat θ) * (Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) - 1))
      (Set.Ioi (0 : ℝ)) := by
    have h0 : (-0 : ℝ) = 0 := neg_zero
    have hcomp := (integrableOn_Iio_neg_iff
      (fun θ : ℝ ↦ tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)) 0).mp
      (h0 ▸ hint.integrableOn)
    refine hcomp.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [tanhHat_neg, Complex.ofReal_neg]
    congr 2
    ring
  rw [hsplit, hneg_int, ← integral_add hint_Ioi_neg hint.integrableOn]
  have hcongr :
      (∫ θ in Set.Ioi (0 : ℝ),
        ((-tanhHat θ) * (Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) - 1) +
          tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1))) =
        ∫ θ in Set.Ioi (0 : ℝ),
          ((2 * Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
            ((Real.sin (θ * y) / Real.sinh (Real.pi * θ / 2) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := Set.mem_Ioi.mp hθ
    have hθ0 : θ ≠ 0 := hθ_pos.ne'
    rw [tanhHat_of_ne_zero hθ0]
    have hsin :
        Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) -
            Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) =
          2 * Complex.I * (Real.sin (θ * y) : ℂ) := by
      have h1 : Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) =
          Complex.exp (((θ * y : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
      have h2 : Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) =
          Complex.exp (-(((θ * y : ℝ) : ℂ) * Complex.I)) := by push_cast; ring_nf
      rw [h1, h2, Complex.ofReal_sin, Complex.sin]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    have hsinh_pos : 0 < Real.sinh (Real.pi * θ / 2) :=
      Real.sinh_pos_iff.mpr (by positivity)
    have hsinh_ne : ((Real.sinh (Real.pi * θ / 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsinh_pos.ne'
    have hI : (-Complex.I) * (2 * Complex.I) = 2 := by
      calc
        (-Complex.I) * (2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = -2 * (-1) := by rw [Complex.I_mul_I]
        _ = 2 := by ring
    calc
      (-(-Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ))) *
            (Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ)) - 1) +
          (-Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)
        = (-Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) -
              Complex.exp (-Complex.I * (θ : ℂ) * (y : ℂ))) := by ring
      _ = (-Complex.I * (Real.sqrt (Real.pi / 2) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ)) *
            (2 * Complex.I * (Real.sin (θ * y) : ℂ)) := by rw [hsin]
      _ = ((-Complex.I) * (2 * Complex.I)) * (Real.sqrt (Real.pi / 2) : ℂ) *
            ((Real.sin (θ * y) : ℂ) / (Real.sinh (Real.pi * θ / 2) : ℂ)) := by
          field_simp [hsinh_ne]
      _ = ((2 * Real.sqrt (Real.pi / 2) : ℝ) : ℂ) *
            ((Real.sin (θ * y) / Real.sinh (Real.pi * θ / 2) : ℝ) : ℂ) := by
          rw [hI, Complex.ofReal_mul, Complex.ofReal_div]
          push_cast
          ring
  rw [hcongr, integral_const_mul, integral_complex_ofReal, integral_Ioi_sin_div_sinh y]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * Real.sqrt (Real.pi / 2)) = 1 := by
    have h2pi : Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi / 2) := by
      have h2eq : (2 * Real.pi : ℝ) = (2 : ℝ) ^ 2 * (Real.pi / 2) := by ring
      rw [h2eq, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
    rw [h2pi, inv_mul_cancel₀ (by positivity)]
  rw [← mul_assoc, hsqrt, one_mul]

/-- Low-pass integral representation for `tanh` (Appendix D, Equation 65). -/
theorem lowPass_tanhAct (ε y : ℝ) (hε : 0 < ε) :
    lowPass tanhAct tanhHat ε y =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ θ in Set.Ioo (-ε) ε,
          tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1) := by
  let f : ℝ → ℂ := fun θ ↦ tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)
  have hf_int : Integrable f := integrable_tanhHat_mul_cexp_sub_one y
  have hae_lt : {θ : ℝ | |θ| < ε} =ᵐ[volume] Set.Ioo (-ε) ε := by
    have heq : {θ : ℝ | |θ| < ε} = Set.Ioo (-ε) ε := by
      ext θ; simp [abs_lt]
    rw [heq]
  have hsplit :
      (∫ θ : ℝ, f θ) =
        (∫ θ in Set.Ioo (-ε) ε, f θ) + ∫ θ in {θ : ℝ | ε < |θ|}, f θ := by
    have hdisj : Disjoint {θ : ℝ | |θ| < ε} {θ : ℝ | ε < |θ|} :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦
        by linarith [Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2]
    have hcompl : ({θ : ℝ | |θ| < ε} ∪ {θ : ℝ | ε < |θ|}) = ({-ε, ε} : Set ℝ)ᶜ := by
      ext θ
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro hor hmem
        rcases hor with h1 | h2
        · rcases hmem with rfl | rfl <;> simp [abs_of_pos hε] at h1
        · rcases hmem with rfl | rfl <;> simp [abs_of_pos hε] at h2
      · intro h
        push Not at h
        rcases lt_trichotomy |θ| ε with h1 | h2 | h3
        · exact Or.inl h1
        · rcases (abs_eq hε.le).mp h2 with rfl | rfl
          · exact False.elim (h.2 rfl)
          · exact False.elim (h.1 rfl)
        · exact Or.inr h3
    have hcompl_ae : ({-ε, ε} : Set ℝ)ᶜ =ᵐ[volume] (Set.univ : Set ℝ) := by
      rw [ae_eq_univ]
      exact Set.Finite.measure_zero (by simp) volume
    rw [← setIntegral_univ, ← setIntegral_congr_set hcompl_ae, ← hcompl,
      setIntegral_union hdisj (measurableSet_lt measurable_const measurable_norm)
        hf_int.integrableOn hf_int.integrableOn,
      setIntegral_congr_set hae_lt]
  have hodd_tail : (∫ θ in {θ : ℝ | ε < |θ|}, tanhHat θ) = 0 := by
    have hset : {θ : ℝ | ε < |θ|} = Set.Iio (-ε) ∪ Set.Ioi ε := by
      ext θ; simp [lt_abs, lt_neg, or_comm]
    have hdisj : Disjoint (Set.Iio (-ε)) (Set.Ioi ε) :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
    have hint_gt := integrableOn_tanhHat_gt_abs hε
    have hneg_int : (∫ θ in Set.Iio (-ε), tanhHat θ) = -∫ θ in Set.Ioi ε, tanhHat θ := by
      rw [setIntegral_Iio_neg]
      simp_rw [tanhHat_neg]
      exact integral_neg tanhHat
    rw [hset, setIntegral_union hdisj measurableSet_Ioi
      (hint_gt.mono_set (hset ▸ Set.subset_union_left))
      (hint_gt.mono_set (hset ▸ Set.subset_union_right)), hneg_int]
    ring
  have htail_eq :
      (∫ θ in {θ : ℝ | ε < |θ|}, f θ) =
        ∫ θ in {θ : ℝ | ε < |θ|}, tanhHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) := by
    have hint_exp :
        IntegrableOn (fun θ : ℝ ↦ tanhHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)))
          {θ : ℝ | ε < |θ|} := by
      refine ((integrableOn_tanhHat_gt_abs hε).bdd_mul (c := 1)
        (by fun_prop : Measurable (fun θ : ℝ ↦
          Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)))).aestronglyMeasurable ?_).congr
        (ae_of_all _ fun θ ↦ mul_comm _ _)
      filter_upwards with θ
      have harg : Complex.I * (θ : ℂ) * (y : ℂ) = ((θ * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hcongr :
        (∫ θ in {θ : ℝ | ε < |θ|}, f θ) =
          ∫ θ in {θ : ℝ | ε < |θ|},
            (tanhHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - tanhHat θ) := by
      refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_norm) fun θ _ ↦ ?_
      dsimp [f]; ring
    rw [hcongr, integral_sub hint_exp (integrableOn_tanhHat_gt_abs hε), hodd_tail, sub_zero]
  rw [lowPass_def, tanhAct_apply, ← global_fourier_tanh y, highPass_def]
  change ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ θ : ℝ, f θ) -
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        (∫ θ in {θ : ℝ | ε < |θ|}, tanhHat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))) =
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ θ in Set.Ioo (-ε) ε, f θ)
  rw [hsplit, htail_eq]
  ring

/-- Bounded-degree Fourier inversion for `tanh` (`deg = 0`, `p = 0`, `C_ε = 0`,
`g(y) = (2/π) |y|`; Appendix D, Equation 66). -/
theorem hasFourierInversionDeg_tanhAct :
    HasFourierInversionDeg tanhAct tanhHat 0 := by
  have htanh_cont : Continuous Real.tanh := by
    rw [show Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  refine ⟨?_, measurable_tanhHat, fun _ hε ↦ integrableOn_tanhHat_gt_abs hε, ?_⟩
  · exact (Complex.continuous_ofReal.comp htanh_cont).measurable
  refine ⟨0, fun _ ↦ 0, fun y ↦ (2 / Real.pi) * |y|,
    Polynomial.C (2 / Real.pi) * Polynomial.X,
    1, 1, by simp, zero_lt_one, zero_lt_one, ?_, ?_⟩
  · intro y
    refine ⟨by positivity, ?_⟩
    simp
  · intro ε hε _ y
    rw [lowPass_tanhAct ε y hε]
    simp only [Polynomial.eval_zero, sub_zero]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hint_bound :
        ‖∫ θ in Set.Ioo (-ε) ε,
            tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)‖ ≤
          (2 * ε) * (Real.sqrt (2 / Real.pi) * |y|) := by
      calc
        ‖∫ θ in Set.Ioo (-ε) ε,
            tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)‖
          ≤ ∫ θ in Set.Ioo (-ε) ε,
              ‖tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _θ in Set.Ioo (-ε) ε, (Real.sqrt (2 / Real.pi) * |y|) := by
            refine setIntegral_mono_on
              (integrable_tanhHat_mul_cexp_sub_one y).integrableOn.norm
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun θ _ ↦ ?_
            by_cases hθ : θ = 0
            · simp only [hθ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self,
                norm_zero]
              positivity
            · rw [norm_mul]
              have h1 : ‖tanhHat θ‖ ≤ Real.sqrt (2 / Real.pi) * |θ|⁻¹ :=
                norm_tanhHat_le_inv_abs hθ
              have harg : Complex.I * (θ : ℂ) * (y : ℂ) = Complex.I * ((θ * y : ℝ) : ℂ) := by
                push_cast; ring
              have h2 : ‖Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1‖ ≤ |θ| * |y| := by
                rw [harg, ← abs_mul]
                exact norm_cexp_I_mul_sub_one_le (θ * y)
              calc
                ‖tanhHat θ‖ * ‖Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1‖
                  ≤ (Real.sqrt (2 / Real.pi) * |θ|⁻¹) * (|θ| * |y|) :=
                    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                _ = Real.sqrt (2 / Real.pi) * |y| := by
                    have hθabs : |θ| ≠ 0 := abs_ne_zero.mpr hθ
                    field_simp [hθabs]
        _ = (2 * ε) * (Real.sqrt (2 / Real.pi) * |y|) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith)]
            ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ *
          ‖∫ θ in Set.Ioo (-ε) ε,
            tanhHat θ * (Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ)) - 1)‖
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((2 * ε) * (Real.sqrt (2 / Real.pi) * |y|)) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
      _ = 1 * ε * ((2 / Real.pi) * |y|) := by
          have hsqrt : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 / Real.pi) = (Real.pi)⁻¹ := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), mul_inv,
              div_eq_mul_inv]
            have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            calc
              (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * (Real.sqrt Real.pi)⁻¹)
                = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) *
                    ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) := by ring
              _ = 1 * (Real.sqrt Real.pi ^ 2)⁻¹ := by
                    rw [inv_mul_cancel₀ h2, sq, mul_inv]
              _ = (Real.pi)⁻¹ := by
                    rw [one_mul, Real.sq_sqrt Real.pi_pos.le]
          calc
            (Real.sqrt (2 * Real.pi))⁻¹ * ((2 * ε) * (Real.sqrt (2 / Real.pi) * |y|))
              = (2 * ε * |y|) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 / Real.pi)) := by
                  ring
            _ = (2 * ε * |y|) * (Real.pi)⁻¹ := by rw [hsqrt]
            _ = 1 * ε * ((2 / Real.pi) * |y|) := by ring

/-- Fourier inversion property for `tanh`. -/
theorem hasFourierInversion_tanhAct :
    HasFourierInversion tanhAct tanhHat :=
  (hasFourierInversion_iff_exists_deg tanhAct tanhHat).mpr ⟨0, hasFourierInversionDeg_tanhAct⟩

/-- Origin pole bound `‖τ̂_tanh(θ)‖ ≤ √(2/π) |θ|^{-1}` near `θ = 0`. -/
theorem hasPolyOriginBound_tanhHat :
    HasPolyOriginBound tanhHat := by
  refine ⟨1, Real.sqrt (2 / Real.pi), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro θ hθ _
  rw [zpow_neg, Nat.cast_one, zpow_one]
  exact norm_tanhHat_le_inv_abs hθ

private lemma hasUpperTailDecay_tanhHat (K : ℝ) :
    HasUpperTailDecay tanhHat K := by
  let m : ℕ := Nat.ceil (max K 0) + 2
  have hm_ge_two : 2 ≤ m := Nat.le_add_left 2 _
  have hm_ge_two_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have hm_ge_K : K + 2 ≤ (m : ℝ) := by
    have h1 : max K 0 ≤ (Nat.ceil (max K 0) : ℝ) := Nat.le_ceil _
    have h2 : K ≤ max K 0 := le_max_left _ _
    push_cast [m]
    linarith
  let C₁ : ℝ := 8 * Real.pi * (Nat.factorial m : ℝ) * Real.pi ^ (-(m : ℝ))
  have hC₁_pos : 0 < C₁ := by positivity
  have hpoint_rpow : ∀ θ : ℝ, 1 ≤ |θ| → ‖tanhHat θ‖ ^ 2 ≤ C₁ * |θ| ^ (-(m : ℝ)) := by
    intro θ hθ
    have hθ_pos : 0 < |θ| := lt_of_lt_of_le zero_lt_one hθ
    have h1 : ‖tanhHat θ‖ ^ 2 ≤ (8 * Real.pi) * Real.exp (-Real.pi * |θ|) := by
      calc
        ‖tanhHat θ‖ ^ 2
          ≤ (4 * Real.sqrt (Real.pi / 2) * Real.exp (-Real.pi * |θ| / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_tanhHat_le_exp hθ) 2
        _ = 16 * (Real.sqrt (Real.pi / 2)) ^ 2 * (Real.exp (-Real.pi * |θ| / 2)) ^ 2 := by ring
        _ = (8 * Real.pi) * Real.exp (-Real.pi * |θ|) := by
            rw [Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
            have harg : ((2 : ℕ) : ℝ) * (-Real.pi * |θ| / 2) = -Real.pi * |θ| := by
              push_cast; ring
            rw [harg]
            ring
    have hexp_bound : Real.exp (-Real.pi * |θ|) ≤
        (Nat.factorial m : ℝ) * (Real.pi * |θ|) ^ (-(m : ℝ)) := by
      have hx : 0 ≤ Real.pi * |θ| := by positivity
      have hsum := Real.sum_le_exp_of_nonneg hx (m + 1)
      have hterm : (Real.pi * |θ|) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (Real.pi * |θ|) :=
        le_trans (Finset.single_le_sum
          (f := fun i : ℕ ↦ (Real.pi * |θ|) ^ i / (Nat.factorial i : ℝ))
          (fun i _ ↦ div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
          (Finset.self_mem_range_succ m)) hsum
      have hneg : -Real.pi * |θ| = -(Real.pi * |θ|) := by ring
      rw [hneg, Real.exp_neg, Real.rpow_neg hx, Real.rpow_natCast]
      calc
        (Real.exp (Real.pi * |θ|))⁻¹
          ≤ ((Real.pi * |θ|) ^ m / (Nat.factorial m : ℝ))⁻¹ :=
            inv_anti₀ (by positivity) hterm
        _ = (Nat.factorial m : ℝ) * ((Real.pi * |θ|) ^ m)⁻¹ := by
            rw [inv_div, div_eq_mul_inv]
    calc
      ‖tanhHat θ‖ ^ 2
        ≤ (8 * Real.pi) * Real.exp (-Real.pi * |θ|) := h1
      _ ≤ (8 * Real.pi) * ((Nat.factorial m : ℝ) * (Real.pi * |θ|) ^ (-(m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ = C₁ * |θ| ^ (-(m : ℝ)) := by
          dsimp [C₁]
          rw [Real.mul_rpow Real.pi_pos.le hθ_pos.le]
          ring
  refine ⟨?_, C₁ * (2 / ((m : ℝ) - 1)), by positivity, 1, zero_lt_one, ?_⟩
  · intro t ht
    rw [integrableOn_congr_set_ae (ae_set_le_abs_eq_lt_abs t)]
    have hs : MeasurableSet {θ : ℝ | t < |θ|} := measurableSet_lt measurable_const measurable_norm
    have hdom : IntegrableOn (fun θ : ℝ ↦ (Real.sqrt (2 / Real.pi) * t⁻¹) * ‖tanhHat θ‖)
        {θ : ℝ | t < |θ|} :=
      (integrableOn_tanhHat_gt_abs ht).norm.const_mul _
    refine hdom.mono' (measurable_tanhHat.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with θ hθ
    have htθ : t < |θ| := hθ
    have hθ0 : θ ≠ 0 := fun h ↦ by simp [h] at htθ; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine le_trans (norm_tanhHat_le_inv_abs hθ0) ?_
    gcongr
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hdisj : Disjoint (Set.Iio (-t)) (Set.Ioi t) :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
    have hint_rpow_Ioi : IntegrableOn (fun θ : ℝ ↦ C₁ * θ ^ (-(m : ℝ))) (Set.Ioi t) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) ht0).const_mul C₁
    have hint_Ioi : IntegrableOn (fun θ : ℝ ↦ ‖tanhHat θ‖ ^ 2) (Set.Ioi t) := by
      refine hint_rpow_Ioi.mono' (measurable_tanhHat.norm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
      have hθpos : 0 < θ := lt_trans ht0 hθ
      have hθ1 : 1 ≤ |θ| := by rw [abs_of_pos hθpos]; exact le_trans ht hθ.le
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hp := hpoint_rpow θ hθ1
      rwa [abs_of_pos hθpos] at hp
    have hint_Iio : IntegrableOn (fun θ : ℝ ↦ ‖tanhHat θ‖ ^ 2) (Set.Iio (-t)) := by
      rw [integrableOn_Iio_neg_iff]
      simpa [tanhHat_neg] using hint_Ioi
    have hneg_int :
        (∫ θ in Set.Iio (-t), ‖tanhHat θ‖ ^ 2) = ∫ θ in Set.Ioi t, ‖tanhHat θ‖ ^ 2 := by
      rw [setIntegral_Iio_neg]
      simp [tanhHat_neg]
    have hIoi_bound :
        (∫ θ in Set.Ioi t, ‖tanhHat θ‖ ^ 2) ≤ C₁ * (t ^ (-(m : ℝ) + 1) / ((m : ℝ) - 1)) := by
      calc
        (∫ θ in Set.Ioi t, ‖tanhHat θ‖ ^ 2)
          ≤ ∫ θ in Set.Ioi t, C₁ * θ ^ (-(m : ℝ)) := by
            refine setIntegral_mono_on hint_Ioi hint_rpow_Ioi measurableSet_Ioi fun θ hθ ↦ ?_
            have hθpos : 0 < θ := lt_trans ht0 hθ
            have hθ1 : 1 ≤ |θ| := by rw [abs_of_pos hθpos]; exact le_trans ht hθ.le
            simpa [abs_of_pos hθpos] using hpoint_rpow θ hθ1
        _ = C₁ * (t ^ (-(m : ℝ) + 1) / ((m : ℝ) - 1)) := by
            rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht0]
            congr 1
            have hm1 : -(m : ℝ) + 1 = -((m : ℝ) - 1) := by ring
            rw [hm1, div_neg, neg_div, neg_neg]
    rw [freqTail_def, setIntegral_congr_set (ae_set_le_abs_eq_Iio_union_Ioi t),
      setIntegral_union hdisj measurableSet_Ioi hint_Iio hint_Ioi, hneg_int]
    calc
      (∫ θ in Set.Ioi t, ‖tanhHat θ‖ ^ 2) + (∫ θ in Set.Ioi t, ‖tanhHat θ‖ ^ 2)
        ≤ 2 * (C₁ * (t ^ (-(m : ℝ) + 1) / ((m : ℝ) - 1))) := by linarith
      _ = (C₁ * (2 / ((m : ℝ) - 1))) * t ^ (-(m : ℝ) + 1) := by ring
      _ ≤ (C₁ * (2 / ((m : ℝ) - 1))) * t ^ (-K) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
            (by positivity)

/-- `tanh` is a smooth activation function (super-polynomial Fourier tail decay). -/
theorem isSmoothActivation_tanhHat :
    IsSmoothActivation tanhHat :=
  hasUpperTailDecay_tanhHat

/-- `tanh` has Fourier tail decay exponent `⊤` (`∞`), matching Definition 2
(`def:smoothrough`). -/
theorem tailDecay_tanhHat : tailDecay tanhHat = ⊤ :=
  tailDecay_eq_top_of_isSmooth isSmoothActivation_tanhHat

end Papers.arxiv_2205_12250

end
