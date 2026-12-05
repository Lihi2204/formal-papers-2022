module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import Papers.arxiv_2201_07621.Defs
public import Papers.arxiv_2201_07621.Distributions
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Deterministic Stieltjes Equations, Silverstein Limit, and Matrix Resolvent Reductions

Deterministic analytic and matrix-resolvent machinery for `arXiv:2201.07621v1`:
1. Quadratic Stieltjes equation & Vieta uniqueness for `shiftedKestenMcKayMeasure c`
   (`c ∈ (0, 1]`) and `shiftedArcsineMeasure` (`c = 1`).
2. Regularized Silverstein `δ → 0⁺` fixed-point limit for `regJacobiStieltjes c δ`.
3. Matrix resolvent reductions (`jacobiGramMatrix`, `jacobiRegMatrix`, `anisoRegMatrix`).

## Source correspondence
* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), §1.1–§1.3 (lines 133–246).

## Source Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07621

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-! ### Part 1: Stieltjes quadratic equation and uniqueness for shifted Kesten–McKay -/

section StieltjesQuadratic

private lemma im_ne_zero_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) (a : ℝ) : (a : ℂ) - z ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg Complex.im h)

private lemma im_ne_zero_sub_one {z : ℂ} (hz : z.im ≠ 0) : 1 - z ≠ 0 := by
  simpa using im_ne_zero_ofReal_sub hz 1

private lemma re_im_resolvent_one_add_mul_I (y x : ℝ) :
    (resolvent (R := ℝ) (1 + (y : ℂ) * Complex.I) x).re = (x - 1) / ((x - 1) ^ 2 + y ^ 2) ∧
      (resolvent (R := ℝ) (1 + (y : ℂ) * Complex.I) x).im = y / ((x - 1) ^ 2 + y ^ 2) := by
  constructor <;> simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap,
    Complex.inv_re, Complex.inv_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply] <;> ring

private lemma integral_sq_cos_div_sq_sin_add {R y : ℝ} (hR : 0 < R) (hy : 0 < y) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (R ^ 2 * Real.cos θ ^ 2) / (R ^ 2 * Real.sin θ ^ 2 + y ^ 2) =
      Real.pi * (Real.sqrt (R ^ 2 + y ^ 2) / y - 1) := by
  let f : ℝ → ℝ := fun θ ↦ (R ^ 2 * Real.cos θ ^ 2) / (R ^ 2 * Real.sin θ ^ 2 + y ^ 2)
  have hfc : Continuous f := by fun_prop (disch := intro _; positivity)
  set β : ℝ := Real.sqrt (R ^ 2 + y ^ 2) / y; have hβ0 : 0 < β := by positivity
  have hβ2 : β ^ 2 = R ^ 2 / y ^ 2 + 1 := by rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hP := intervalIntegral.continuous_primitive (μ := volume)
    (fun _ _ ↦ hfc.intervalIntegrable _ _) 0
  have hprim : Tendsto (fun a : ℝ ↦ ∫ θ in (-a)..a, f θ) (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ)) := by
    simp_rw [fun a : ℝ ↦ show ∫ θ in (-a)..a, f θ = (∫ θ in 0..a, f θ) - ∫ θ in 0..(-a), f θ
      from by rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable _ 0)
        (hfc.intervalIntegrable 0 _), intervalIntegral.integral_symm 0 (-a)]; ring]
    exact ((hP.sub (hP.comp continuous_neg)).tendsto _).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ a in 𝓝[<] (Real.pi / 2),
      ∫ θ in (-a)..a, f θ = 2 * β * Real.arctan (β * Real.tan a) - 2 * a := by
    filter_upwards [Ioo_mem_nhdsLT (half_pos Real.pi_pos)] with a ha
    have hGd : ∀ θ ∈ uIcc (-a) a,
        HasDerivAt (fun θ ↦ β * Real.arctan (β * Real.tan θ) - θ) (f θ) θ := fun θ hθ ↦ by
      rw [uIcc_of_le (by linarith [ha.1])] at hθ
      have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [ha.2, hθ.1], by linarith [ha.2, hθ.2]⟩).ne'
      refine (((Real.hasDerivAt_arctan (β * Real.tan θ)).comp θ ((Real.hasDerivAt_tan
        hc).const_mul β)).const_mul β |>.sub (hasDerivAt_id θ)).congr_deriv ?_
      have hd : (1 + (β * Real.tan θ) ^ 2) * Real.cos θ ^ 2 =
          (R ^ 2 * Real.sin θ ^ 2 + y ^ 2) / y ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp; rw [hβ2]; field_simp
        linear_combination y ^ 2 * Real.cos_sq_add_sin_sq θ
      have hpos1 : 0 < 1 + (β * Real.tan θ) ^ 2 := by positivity
      have hpos2 : 0 < R ^ 2 * Real.sin θ ^ 2 + y ^ 2 := by positivity
      dsimp only [f]; rw [show β * (1 / (1 + (β * Real.tan θ) ^ 2) * (β * (1 / Real.cos θ ^ 2))) -
        1 = β ^ 2 / ((1 + (β * Real.tan θ) ^ 2) * Real.cos θ ^ 2) - 1 by field_simp, hd]
      field_simp; rw [hβ2]; field_simp; linear_combination -R ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (hfc.intervalIntegrable (-a) a),
      Real.tan_neg, mul_neg, Real.arctan_neg]; ring
  have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨Real.cos_pi_div_two ▸ (Real.continuous_cos.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_of_mem (Ioo_mem_nhdsLT (half_pos Real.pi_pos)) fun _ ha ↦
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩⟩
  have htan : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := ((Real.sin_pi_div_two ▸
    (Real.continuous_sin.tendsto _).mono_left nhdsWithin_le_nhds : Tendsto Real.sin _ (𝓝 1)
    ).pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos)).congr fun x ↦ by
      simp [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have hlim := (((Real.tendsto_arctan_atTop.comp (htan.const_mul_atTop hβ0)).mono_right
    nhdsWithin_le_nhds).const_mul (2 * β)).sub
    (((continuous_const_mul (2 : ℝ)).tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds)
  have h2 : 2 * β * (Real.pi / 2) - 2 * (Real.pi / 2) =
      Real.pi * (Real.sqrt (R ^ 2 + y ^ 2) / y - 1) := by dsimp [β]; ring
  exact tendsto_nhds_unique hprim (Tendsto.congr' (hev.mono fun _ h ↦ h.symm) <| by
    simpa only [Function.comp_def, h2] using hlim)

private lemma integral_inv_sq_sin_add {y : ℝ} (hy : 0 < y) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), y / (Real.sin θ ^ 2 + y ^ 2) =
      Real.pi / Real.sqrt (1 + y ^ 2) := by
  have h1y : 0 < 1 + y ^ 2 := by positivity
  have hd (θ : ℝ) : Real.sin θ ^ 2 + y ^ 2 ≠ 0 := by positivity
  have heq : (fun θ : ℝ ↦ (1 + y ^ 2) * (y / (Real.sin θ ^ 2 + y ^ 2))) =
      fun θ ↦ y + y * (Real.cos θ ^ 2 / (Real.sin θ ^ 2 + y ^ 2)) := funext fun θ ↦ by
    rw [mul_div_assoc', show (1 + y ^ 2) * y = y * (Real.sin θ ^ 2 + y ^ 2) + y * Real.cos θ ^ 2
      from by linear_combination -y * Real.cos_sq_add_sin_sq θ,
      add_div, mul_div_cancel_right₀ _ (hd θ), mul_div_assoc]
  have hsq := integral_sq_cos_div_sq_sin_add zero_lt_one hy; simp only [one_pow, one_mul] at hsq
  apply mul_left_cancel₀ h1y.ne'
  rw [← intervalIntegral.integral_const_mul, heq, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) ((by fun_prop (disch := exact hd) :
      Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hsq]
  simp only [sub_neg_eq_add, smul_eq_mul]; field_simp [hy.ne', (Real.sqrt_pos.mpr h1y).ne']
  linear_combination 2 * Real.sq_sqrt h1y.le

private lemma integral_shiftedArcsine_eq {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂shiftedArcsineMeasure =
      Real.pi⁻¹ * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f (1 - Real.sin θ) := by
  rw [shiftedArcsineMeasure_eq_map_equilibriumArcsineMeasure, integral_map (by fun_prop)
    hf.aestronglyMeasurable, ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_integral_cos]
  have hsh := intervalIntegral.integral_comp_add_right
    (fun θ : ℝ ↦ f (1 + Real.cos θ)) (Real.pi / 2) (a := -(Real.pi / 2)) (b := Real.pi / 2)
  simp only [neg_add_cancel, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring,
    Real.cos_add_pi_div_two, ← sub_eq_add_neg] at hsh; rw [← hsh]

private lemma integral_shiftedKestenMcKay_eq {c : ℝ} (hc0 : 0 < c) (hclt : c < 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (1 - Real.sqrt (c * (2 - c))) (1 + Real.sqrt (c * (2 - c))))) :
    ∫ x, h x ∂shiftedKestenMcKayMeasure c =
      (Real.pi * c)⁻¹ * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        ((c * (2 - c) * Real.cos θ ^ 2) / (1 - c * (2 - c) * Real.sin θ ^ 2)) *
          h (1 + Real.sqrt (c * (2 - c)) * Real.sin θ) := by
  rw [shiftedKestenMcKayMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_shiftedKestenMcKayDensity c).ennreal_ofReal (ae_of_all _ fun _ ↦ by simp)]
  simp_rw [ENNReal.toReal_ofReal (shiftedKestenMcKayDensity_nonneg c _), smul_eq_mul]
  set R : ℝ := Real.sqrt (c * (2 - c)); have hR0 : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hR2 : R ^ 2 = c * (2 - c) := Real.sq_sqrt (by nlinarith)
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (c * (2 - c) - (x - 1) ^ 2) / (Real.pi * c * x * (2 - x))
  have hgc : ContinuousOn g (Icc (1 - R) (1 + R)) := by
    have hR1 : R < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by nlinarith)
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr hclt)])
    fun_prop (disch := intro x hx; exact (mul_pos (mul_pos (mul_pos Real.pi_pos hc0)
      (by linarith [hx.1])) (by linarith [hx.2])).ne')
  have hSet : EqOn (fun x ↦ shiftedKestenMcKayDensity c x * h x) (fun x ↦ g x * h x)
      (Icc (1 - R) (1 + R)) := fun x hx ↦ by
    dsimp only; by_cases hxoo : x ∈ Ioo (1 - R) (1 + R)
    · simp [shiftedKestenMcKayDensity_def, hc0, hclt.le,
        show x ∈ Ioo (1 - sqrt (c * (2 - c))) (1 + sqrt (c * (2 - c))) from hxoo, g]
    · have hsq : c * (2 - c) - (x - 1) ^ 2 = 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hxoo
        rcases hxoo with h1 | h2 <;> [rw [le_antisymm h1 hx.1]; rw [le_antisymm hx.2 h2]] <;>
          linarith [hR2]
      rw [shiftedKestenMcKayDensity_def,
        ite_eq_right_iff.mpr fun h' ↦ False.elim (hxoo h'.2.2), zero_mul]; simp [g, hsq]
  let φ : ℝ → ℝ := fun θ ↦ 1 + R * Real.sin θ
  have hcov := intervalIntegral.integral_comp_mul_deriv' (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (f := φ) (f' := fun θ ↦ R * Real.cos θ) (g := fun x ↦ g x * h x)
    (fun θ _ ↦ by simpa [φ] using ((Real.hasDerivAt_sin θ).const_mul R).const_add 1)
    (continuous_const.mul Real.continuous_cos).continuousOn ((hgc.mul hh).mono <| by
      rintro _ ⟨θ, _, rfl⟩; exact ⟨by dsimp [φ]; nlinarith [Real.neg_one_le_sin θ],
        by dsimp [φ]; nlinarith [Real.sin_le_one θ]⟩)
  rw [show φ (-(Real.pi / 2)) = 1 - R by simp [φ]; ring,
    show φ (Real.pi / 2) = 1 + R by simp [φ]] at hcov
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1 - R) (1 + R)) (fun x hx ↦ by
      rw [shiftedKestenMcKayDensity_def, ite_eq_right_iff.mpr
        fun h' ↦ False.elim (hx ⟨h'.2.2.1.le, h'.2.2.2.le⟩), zero_mul]),
    setIntegral_congr_fun measurableSet_Icc hSet, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : 1 - R ≤ 1 + R), ← hcov,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
  have hfd : 1 - c * (2 - c) * Real.sin θ ^ 2 ≠ 0 := by
    have := sq_pos_of_pos (sub_pos.mpr hclt)
    nlinarith [Real.sin_sq_le_one θ, sq_nonneg (Real.sin θ)]
  dsimp only [Function.comp_def, Pi.mul_apply, g, φ]
  rw [show c * (2 - c) - (1 + R * Real.sin θ - 1) ^ 2 = (R * Real.cos θ) ^ 2 from by
      rw [← hR2]; linear_combination -R ^ 2 * Real.cos_sq_add_sin_sq θ,
    Real.sqrt_sq (mul_nonneg hR0.le (Real.cos_nonneg_of_mem_Icc (Ioc_subset_Icc_self hθ))),
    mul_assoc (Real.pi * c) _, show (1 + R * Real.sin θ) * (2 - (1 + R * Real.sin θ)) =
      1 - c * (2 - c) * Real.sin θ ^ 2 from by rw [← hR2]; ring, ← hR2]
  field_simp [(mul_pos Real.pi_pos hc0).ne', hfd]

private lemma intervalIntegral_eq_zero_of_odd {k : ℝ → ℝ} (a : ℝ) (hk : ∀ θ, k (-θ) = -k θ) :
    ∫ θ in (-a)..a, k θ = 0 := by
  have h := intervalIntegral.integral_comp_neg k (a := -a) (b := a)
  simp_rw [hk, intervalIntegral.integral_neg, neg_neg] at h; linarith

/-- Exact evaluation of the Stieltjes transform of `shiftedKestenMcKayMeasure c` along `1 + i y`
for `c ∈ (0, 1]` and `y > 0`. -/
theorem resolventTransform_shiftedKestenMcKayMeasure_one_add_mul_I {c y : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hy : 0 < y) :
    resolventTransform (shiftedKestenMcKayMeasure c) (1 + (y : ℂ) * Complex.I) =
      Complex.I * (((Real.sqrt (c * (2 - c) + y ^ 2) - (1 - c) * y) /
        (c * (1 + y ^ 2)) : ℝ) : ℂ) := by
  have _ := isProbabilityMeasure_shiftedKestenMcKayMeasure hc0 hc1
  set z : ℂ := 1 + (y : ℂ) * Complex.I
  have hint := integrable_resolvent_of_im_ne_zero (μ := shiftedKestenMcKayMeasure c) (z := z)
    (by simpa [z] using hy.ne')
  have hden (x : ℝ) : (x - 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hc_re : Continuous fun x : ℝ ↦ (x - 1) / ((x - 1) ^ 2 + y ^ 2) := by
    fun_prop (disch := exact hden)
  have hc_im : Continuous fun x : ℝ ↦ y / ((x - 1) ^ 2 + y ^ 2) := by fun_prop (disch := exact hden)
  have hre_zero : (resolventTransform (shiftedKestenMcKayMeasure c) z).re = 0 := by
    have hre_eq : (resolventTransform (shiftedKestenMcKayMeasure c) z).re =
        ∫ x, (x - 1) / ((x - 1) ^ 2 + y ^ 2) ∂shiftedKestenMcKayMeasure c := by
      simpa [resolventTransform_apply, fun x ↦ (re_im_resolvent_one_add_mul_I y x).1, z] using
        (Complex.reCLM.integral_comp_comm hint).symm
    rcases eq_or_lt_of_le hc1 with rfl | hclt
    · rw [hre_eq, shiftedKestenMcKayMeasure_one, integral_shiftedArcsine_eq hc_re,
        intervalIntegral_eq_zero_of_odd _ fun θ ↦ by simp [Real.sin_neg]; ring, mul_zero]
    · rw [hre_eq, integral_shiftedKestenMcKay_eq hc0 hclt hc_re.continuousOn,
        intervalIntegral_eq_zero_of_odd _ fun θ ↦ by simp [Real.cos_neg, Real.sin_neg]; ring,
        mul_zero]
  have him_eq : (resolventTransform (shiftedKestenMcKayMeasure c) z).im =
      ∫ x, y / ((x - 1) ^ 2 + y ^ 2) ∂shiftedKestenMcKayMeasure c := by
    simpa [z] using im_resolventTransform (μ := shiftedKestenMcKayMeasure c) (z := z)
  have him_val : (resolventTransform (shiftedKestenMcKayMeasure c) z).im =
      (Real.sqrt (c * (2 - c) + y ^ 2) - (1 - c) * y) / (c * (1 + y ^ 2)) := by
    rcases eq_or_lt_of_le hc1 with rfl | hclt
    · rw [him_eq, shiftedKestenMcKayMeasure_one, integral_shiftedArcsine_eq hc_im]
      simp only [sub_sub_cancel_left, neg_sq]; rw [integral_inv_sq_sin_add hy, div_eq_mul_inv,
        ← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
      have hsqrt_ne : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      norm_num only; field_simp; simp [Real.mul_self_sqrt (by positivity : 0 ≤ 1 + y ^ 2)]
    · set R : ℝ := Real.sqrt (c * (2 - c)); have hR0 : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
      have hR2 : R ^ 2 = c * (2 - c) := Real.sq_sqrt (by nlinarith)
      have hR1 : R < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by nlinarith)
        (by nlinarith [sq_pos_of_pos (sub_pos.mpr hclt)])
      have hmass : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (R ^ 2 * Real.cos θ ^ 2) / (1 - R ^ 2 * Real.sin θ ^ 2) = Real.pi * c := by
        have hm := integral_shiftedKestenMcKay_eq hc0 hclt (h := fun _ ↦ 1) continuousOn_const
        simp only [integral_const, probReal_univ, one_smul, ← hR2] at hm
        exact ((inv_mul_eq_iff_eq_mul₀ (mul_pos Real.pi_pos hc0).ne').mp
          (by simpa using hm.symm)).trans (mul_one _)
      have hd1 (θ : ℝ) : 0 < 1 - R ^ 2 * Real.sin θ ^ 2 := by
        nlinarith [Real.sin_sq_le_one θ, sq_pos_of_pos hR0, hR1]
      have hd2 (θ : ℝ) : 0 < R ^ 2 * Real.sin θ ^ 2 + y ^ 2 := by positivity
      have hpf : (fun θ : ℝ ↦ (1 + y ^ 2) * ((c * (2 - c) * Real.cos θ ^ 2 /
            (1 - c * (2 - c) * Real.sin θ ^ 2)) * (y / ((1 + R * Real.sin θ - 1) ^ 2 + y ^ 2)))) =
          fun θ ↦ y * ((R ^ 2 * Real.cos θ ^ 2) / (R ^ 2 * Real.sin θ ^ 2 + y ^ 2)) +
            y * ((R ^ 2 * Real.cos θ ^ 2) / (1 - R ^ 2 * Real.sin θ ^ 2)) := funext fun θ ↦ by
        rw [← hR2, show (1 + R * Real.sin θ - 1) ^ 2 + y ^ 2 = R ^ 2 * Real.sin θ ^ 2 + y ^ 2
          by ring]; field_simp [(hd1 θ).ne', (hd2 θ).ne']; ring
      have h1y : 0 < 1 + y ^ 2 := by positivity
      rw [him_eq, integral_shiftedKestenMcKay_eq hc0 hclt hc_im.continuousOn]
      apply mul_left_cancel₀ h1y.ne'
      rw [← mul_assoc, mul_comm (1 + y ^ 2) (Real.pi * c)⁻¹, mul_assoc,
        ← intervalIntegral.integral_const_mul, hpf, intervalIntegral.integral_add
          ((by fun_prop (disch := intro θ; exact (hd2 θ).ne') :
            Continuous _).intervalIntegrable _ _)
          ((by fun_prop (disch := intro θ; exact (hd1 θ).ne') :
            Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_sq_cos_div_sq_sin_add hR0 hy, hmass, hR2]
      field_simp [(mul_pos Real.pi_pos hc0).ne', h1y.ne', hy.ne']; ring
  refine Complex.ext ?_ ?_ <;> simp only [hre_zero, him_val, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- Quadratic Stieltjes equation for `shiftedKestenMcKayMeasure c` on `ℂ⁺`. -/
theorem resolventTransform_shiftedKestenMcKayMeasure_quadratic_eq_zero {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {u : ℂ} (hu : 0 < u.im) :
    (c : ℂ) * u * (2 - u) * (resolventTransform (shiftedKestenMcKayMeasure c) u) ^ 2 +
      2 * (1 - (c : ℂ)) * (u - 1) * resolventTransform (shiftedKestenMcKayMeasure c) u +
      (2 - (c : ℂ)) = 0 := by
  have _ := isProbabilityMeasure_shiftedKestenMcKayMeasure hc0 hc1
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  let m : ℂ → ℂ := resolventTransform (shiftedKestenMcKayMeasure c)
  let F : ℂ → ℂ := fun w ↦
    (c : ℂ) * w * (2 - w) * (m w) ^ 2 + 2 * (1 - (c : ℂ)) * (w - 1) * m w + (2 - (c : ℂ))
  have hmd : DifferentiableOn ℂ m U := fun w hw ↦ ((MeasureTheory.hasDerivAt_resolventTransform w
    fun ⟨_, _, hx⟩ ↦ (show (0 : ℝ) < w.im from hw).ne' (by rw [← hx]; simp)).differentiableAt
    ).differentiableWithinAt
  have hFa : AnalyticOnNhd ℂ F U := (by fun_prop (disch := exact hmd) :
    DifferentiableOn ℂ F U).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)
  let seq : ℕ → ℂ := fun k ↦ 1 + (((1 + ((k : ℝ) + 1)⁻¹) : ℝ) : ℂ) * Complex.I
  have hne (k : ℕ) : seq k ≠ 1 + Complex.I := fun h ↦ by
    have := congrArg Complex.im h
    simp only [seq, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at this
    linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim : Tendsto seq atTop (𝓝 (1 + Complex.I)) := by
    simpa [seq] using (tendsto_const_nhds (x := (1 : ℂ))).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
  have hzero (k : ℕ) : F (seq k) = 0 := by
    set y : ℝ := 1 + ((k : ℝ) + 1)⁻¹; have hy : 0 < y := by positivity
    set α : ℝ := (Real.sqrt (c * (2 - c) + y ^ 2) - (1 - c) * y) / (c * (1 + y ^ 2))
    have hc1y : c * (1 + y ^ 2) ≠ 0 := (mul_pos hc0 (by positivity)).ne'
    have hX : (c * (1 + y ^ 2) * α + (1 - c) * y) ^ 2 = c * (2 - c) + y ^ 2 := by
      rw [show c * (1 + y ^ 2) * α + (1 - c) * y = Real.sqrt (c * (2 - c) + y ^ 2) from by
        dsimp [α]; field_simp [hc1y]; ring, Real.sq_sqrt (by nlinarith)]
    have hreal : -(c * (1 + y ^ 2) * α ^ 2 + 2 * (1 - c) * y * α) + (2 - c) = 0 :=
      mul_left_cancel₀ hc1y (by rw [mul_zero]; linear_combination -hX)
    dsimp only [F, m, seq]
    rw [resolventTransform_shiftedKestenMcKayMeasure_one_add_mul_I hc0 hc1 hy]
    have hpoly_I : (c : ℂ) * (1 + (y : ℂ) * Complex.I) * (2 - (1 + (y : ℂ) * Complex.I)) *
        (Complex.I * (α : ℂ)) ^ 2 + 2 * (1 - (c : ℂ)) * ((1 + (y : ℂ) * Complex.I) - 1) *
        (Complex.I * (α : ℂ)) + (2 - (c : ℂ)) =
        ((-(c * (1 + y ^ 2) * α ^ 2 + 2 * (1 - c) * y * α) + (2 - c) : ℝ) : ℂ) := by
      rw [mul_assoc (c : ℂ) (1 + (y : ℂ) * Complex.I),
        show (1 + (y : ℂ) * Complex.I) * (2 - (1 + (y : ℂ) * Complex.I)) =
          1 + (y : ℂ) ^ 2 by linear_combination -(y : ℂ) ^ 2 * Complex.I_sq,
        show (Complex.I * (α : ℂ)) ^ 2 = -((α : ℂ) ^ 2) by
          linear_combination (α : ℂ) ^ 2 * Complex.I_sq,
        mul_assoc (2 * (1 - (c : ℂ))) _,
        show ((1 + (y : ℂ) * Complex.I) - 1) * (Complex.I * (α : ℂ)) =
          -((y : ℂ) * (α : ℂ)) by linear_combination (y : ℂ) * (α : ℂ) * Complex.I_sq]
      push_cast; ring
    rw [hpoly_I, hreal, Complex.ofReal_zero]
  exact hFa.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (by simp [U])
    ((tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hne⟩).frequently
      (Frequently.of_forall hzero)) hu

/-- Quadratic Stieltjes equation for `shiftedArcsineMeasure` on `ℂ⁺`. -/
theorem resolventTransform_shiftedArcsineMeasure_quadratic_eq_zero {u : ℂ} (hu : 0 < u.im) :
    u * (2 - u) * (resolventTransform shiftedArcsineMeasure u) ^ 2 + 1 = 0 := by
  have h := resolventTransform_shiftedKestenMcKayMeasure_quadratic_eq_zero zero_lt_one le_rfl hu
  rw [shiftedKestenMcKayMeasure_one] at h; norm_num at h; exact h

/-- Vieta uniqueness for `resolventTransform (shiftedKestenMcKayMeasure c) u` on `ℂ⁺`. -/
theorem eq_resolventTransform_shiftedKestenMcKayMeasure_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {u : ℂ} (hu : 0 < u.im) {m : ℂ} :
    m = resolventTransform (shiftedKestenMcKayMeasure c) u ↔ 0 < m.im ∧
      (c : ℂ) * u * (2 - u) * m ^ 2 + 2 * (1 - (c : ℂ)) * (u - 1) * m + (2 - (c : ℂ)) = 0 := by
  have hprob := isProbabilityMeasure_shiftedKestenMcKayMeasure hc0 hc1
  set ms := resolventTransform (shiftedKestenMcKayMeasure c) u
  refine ⟨fun h ↦ h ▸ ⟨im_resolventTransform_pos hprob.ne_zero hu,
    resolventTransform_shiftedKestenMcKayMeasure_quadratic_eq_zero hc0 hc1 hu⟩, ?_⟩
  rintro ⟨hm_im, hq⟩; by_contra hne
  have hlin := (mul_eq_zero.mp (show (m - ms) *
      ((c : ℂ) * u * (2 - u) * (m + ms) + 2 * (1 - (c : ℂ)) * (u - 1)) = 0 by
    linear_combination hq -
      resolventTransform_shiftedKestenMcKayMeasure_quadratic_eq_zero hc0 hc1 hu)).resolve_left
    (sub_ne_zero.mpr hne)
  have hu0 : u ≠ 0 := fun h ↦ hu.ne' (by rw [h, Complex.zero_im])
  have hu2 : 2 - u ≠ 0 := by simpa using im_ne_zero_ofReal_sub hu.ne' 2
  set w := u - 1; have hup : u * (2 - u) = 1 - w ^ 2 := by dsimp [w]; ring
  have h1w : 1 - w ^ 2 ≠ 0 := hup ▸ mul_ne_zero hu0 hu2
  have hsum : m + ms = ((-(2 * (1 - c) / c) : ℝ) : ℂ) * (w / (1 - w ^ 2)) :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc0.ne') hu0) hu2) <| by
      rw [show (c : ℂ) * u * (2 - u) * (m + ms) = -2 * (1 - (c : ℂ)) * w by linear_combination hlin,
        mul_assoc (c : ℂ) u (2 - u), hup]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hc0.ne', h1w]
  have hr_im : 0 < (w / (1 - w ^ 2)).im := by
    have hn : w.im * (1 - w ^ 2).re - w.re * (1 - w ^ 2).im = w.im * (1 + w.re ^ 2 + w.im ^ 2) := by
      simp [sq, Complex.mul_re, Complex.mul_im]; ring
    rw [Complex.div_im, ← sub_div, hn]
    exact div_pos (mul_pos (by simpa [w] using hu) (by positivity)) (Complex.normSq_pos.mpr h1w)
  have hle : (m + ms).im ≤ 0 := by
    rw [hsum, Complex.im_ofReal_mul]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hc1)) hc0.le)) hr_im.le
  linarith [im_resolventTransform_pos hprob.ne_zero hu, Complex.add_im m ms]

end StieltjesQuadratic

/-! ### Part 2: Regularized Silverstein fixed-point limit as `δ → 0⁺` -/

section SilversteinLimit

/-- Regularized inverse-shifted Marchenko–Pastur population measure `regInvMPMeasure c δ`
associated with parameter `r = c / (2 - c)` and shift `δ > 0`. -/
def regInvMPMeasure (c δ : ℝ) : Measure ℝ :=
  (TauCeti.Probability.marchenkoPastur (Real.toNNReal (c / (2 - c)))).map
    fun x : ℝ ↦ (((2 - c) / c) * max x 0 + δ)⁻¹

/-- Definitional expansion of `regInvMPMeasure`. -/
theorem regInvMPMeasure_def (c δ : ℝ) : regInvMPMeasure c δ =
    (TauCeti.Probability.marchenkoPastur (Real.toNNReal (c / (2 - c)))).map
      (fun x : ℝ ↦ (((2 - c) / c) * max x 0 + δ)⁻¹) := by rfl

private lemma continuous_regInvMap {c δ : ℝ} (hc0 : 0 < c) (_hc1 : c ≤ 1) (hδ : 0 < δ) :
    Continuous (fun x : ℝ ↦ (((2 - c) / c) * max x 0 + δ)⁻¹) :=
  ((continuous_const.mul (continuous_id.max continuous_const)).add continuous_const).inv₀ fun x ↦
    (add_pos_of_nonneg_of_pos (mul_nonneg (div_pos (by linarith) hc0).le
      (le_max_right x 0)) hδ).ne'

private lemma support_regInvMPMeasure_subset {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ) :
    (regInvMPMeasure c δ).support ⊆ Icc (0 : ℝ) δ⁻¹ := by
  have hmem (x : ℝ) : (((2 - c) / c) * max x 0 + δ)⁻¹ ∈ Icc (0 : ℝ) δ⁻¹ := by
    have hd : δ ≤ ((2 - c) / c) * max x 0 + δ := by
      nlinarith [div_pos (by linarith : 0 < 2 - c) hc0, le_max_right x 0]
    exact ⟨inv_nonneg.mpr (hδ.le.trans hd), (inv_le_inv₀ (hδ.trans_le hd) hδ).mpr hd⟩
  have hc : regInvMPMeasure c δ (Icc (0 : ℝ) δ⁻¹)ᶜ = 0 := by
    rw [regInvMPMeasure_def, Measure.map_apply (continuous_regInvMap hc0 hc1 hδ).measurable
      measurableSet_Icc.compl, show _ ⁻¹' (Icc (0 : ℝ) δ⁻¹)ᶜ = ∅ from by ext x; simp [hmem x],
      measure_empty]
  exact fun x hx ↦ by_contra fun hn ↦ absurd hc (ne_of_gt ((Measure.mem_support_iff_forall x).mp
    hx _ (isClosed_Icc.isOpen_compl.mem_nhds hn)))

/-- For `c ∈ (0, 1]` and `δ > 0`, `regInvMPMeasure c δ` is a compactly supported nonnegative
probability measure. -/
theorem isCompactNonnegProbMeasure_regInvMPMeasure {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hδ : 0 < δ) : IsCompactNonnegProbMeasure (regInvMPMeasure c δ) := by
  have hsub := support_regInvMPMeasure_subset hc0 hc1 hδ
  have _ := TauCeti.Probability.isProbabilityMeasure_marchenkoPastur (Real.toNNReal (c / (2 - c)))
  rw [isCompactNonnegProbMeasure_iff, regInvMPMeasure_def]
  exact ⟨(Measure.isProbabilityMeasure_map_iff (continuous_regInvMap hc0 hc1 hδ).aemeasurable).2
    inferInstance, isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub,
    hsub.trans Icc_subset_Ici_self⟩

/-- Upper support edge bound `upperSupportEdge (regInvMPMeasure c δ) ≤ δ⁻¹`. -/
theorem upperSupportEdge_regInvMPMeasure_le {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ) :
    upperSupportEdge (regInvMPMeasure c δ) ≤ δ⁻¹ :=
  (upperSupportEdge_def (regInvMPMeasure c δ)).symm ▸
    csSup_le (isCompactNonnegProbMeasure_regInvMPMeasure hc0 hc1 hδ).support_nonempty fun _ hx ↦
      (support_regInvMPMeasure_subset hc0 hc1 hδ hx).2

private lemma im_div_one_sub_eq (z : ℂ) : (z / (1 - z)).im = z.im / Complex.normSq (1 - z) := by
  rw [Complex.div_im, ← sub_div]; congr 1; simp; ring

/-- The Möbius map `z ↦ z / (1 - z)` preserves `ℂ⁺`: `0 < z.im → 0 < (z / (1 - z)).im`. -/
theorem im_div_one_sub_pos {z : ℂ} (hz : 0 < z.im) : 0 < (z / (1 - z)).im :=
  im_div_one_sub_eq z ▸ div_pos hz (Complex.normSq_pos.mpr (im_ne_zero_sub_one hz.ne'))

private lemma im_div_one_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) : (z / (1 - z)).im ≠ 0 :=
  im_div_one_sub_eq z ▸ div_ne_zero hz (Complex.normSq_pos.mpr (im_ne_zero_sub_one hz)).ne'

/-- Regularized Jacobi Stieltjes function `(1 - z)⁻¹ + (1 - z)⁻² m_{comp}(z / (1 - z))`
associated with `regInvMPMeasure c δ`, defined via `resolventTransform` of
`generalizedCompanionMPMeasure` so it extends analytically to both `ℂ⁺` and `ℂ⁻`. -/
def regJacobiStieltjes (c δ : ℝ) (z : ℂ) : ℂ :=
  (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 *
    resolventTransform (generalizedCompanionMPMeasure 1 (regInvMPMeasure c δ)) (z / (1 - z))

/-- Definitional expansion of `regJacobiStieltjes`. -/
theorem regJacobiStieltjes_def (c δ : ℝ) (z : ℂ) : regJacobiStieltjes c δ z = (1 - z)⁻¹ +
    (1 - z)⁻¹ ^ 2 * resolventTransform (generalizedCompanionMPMeasure 1 (regInvMPMeasure c δ))
      (z / (1 - z)) := by rfl

/-- On `ℂ⁺`, `regJacobiStieltjes c δ z` agrees with the Silverstein-equation expression in terms of
`generalizedCompanionMPStieltjes 1 (regInvMPMeasure c δ)`. -/
theorem regJacobiStieltjes_eq_of_im_pos {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    {z : ℂ} (hz : 0 < z.im) :
    regJacobiStieltjes c δ z = (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 *
      generalizedCompanionMPStieltjes 1 (regInvMPMeasure c δ) (z / (1 - z)) := by
  rw [regJacobiStieltjes_def, resolventTransform_generalizedCompanionMPMeasure zero_le_one
    (isCompactNonnegProbMeasure_regInvMPMeasure hc0 hc1 hδ) (im_div_one_sub_pos hz)]

/-- Conjugate symmetry `regJacobiStieltjes c δ (conj z) = conj (regJacobiStieltjes c δ z)`. -/
theorem regJacobiStieltjes_conj (c δ : ℝ) (z : ℂ) :
    regJacobiStieltjes c δ (starRingEnd ℂ z) = starRingEnd ℂ (regJacobiStieltjes c δ z) := by
  rw [regJacobiStieltjes_def, regJacobiStieltjes_def, show starRingEnd ℂ z / (1 - starRingEnd ℂ z) =
    starRingEnd ℂ (z / (1 - z)) from by simp, Measure.resolventTransform_conj]; simp

private lemma resolvent_div_one_add {t z : ℂ} (ht1 : t + 1 ≠ 0) (h1z : 1 - z ≠ 0)
    (htζ : t - z / (1 - z) ≠ 0) :
    (t / (t + 1) - z)⁻¹ = (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 * (t - z / (1 - z))⁻¹ := by
  have htz : t - z / (1 - z) = (t - t * z - z) / (1 - z) := by field_simp [h1z]
  have hne : t - t * z - z ≠ 0 := fun h ↦ htζ (by rw [htz, h, zero_div])
  rw [show t / (t + 1) - z = (t - t * z - z) / (t + 1) by field_simp [ht1]; ring, inv_div, htz,
    inv_div, eq_comm, eq_div_iff hne, add_mul, mul_assoc, div_mul_cancel₀ _ hne]
  linear_combination ((t + 1) + (1 - z)⁻¹) * inv_mul_cancel₀ h1z

/-- For `c ∈ (0, 1]` and `δ > 0`, `regJacobiStieltjes c δ z` is the resolvent transform on
`ℂ \ ℝ` of a probability measure supported on `[0, 1]`. -/
theorem regJacobiStieltjes_eq_resolventTransform_measure {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hδ : 0 < δ) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) ∧
      ∀ z : ℂ, z.im ≠ 0 → regJacobiStieltjes c δ z = resolventTransform μ z := by
  have hcomp := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure zero_le_one
    (isCompactNonnegProbMeasure_regInvMPMeasure hc0 hc1 hδ)
  have _ := hcomp.isProbabilityMeasure; let φ : ℝ → ℝ := fun t ↦ t / (max t 0 + 1)
  have hφ : Continuous φ := continuous_id.div ((continuous_id.max continuous_const).add
    continuous_const) fun t ↦ (by linarith [le_max_right t 0] : max t 0 + 1 ≠ 0)
  let ν := (generalizedCompanionMPMeasure 1 (regInvMPMeasure c δ)).map φ
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  refine ⟨ν, inferInstance, ?_, fun z hz ↦ ?_⟩
  · rw [ae_iff, show {a : ℝ | a ∉ Icc (0 : ℝ) 1} = (Icc (0 : ℝ) 1)ᶜ from rfl,
      Measure.map_apply hφ.measurable measurableSet_Icc.compl]
    refine measure_mono_null ?_ (ae_iff.mp hcomp.ae_mem_Icc_upperSupportEdge)
    exact fun t ht hm ↦ ht ⟨div_nonneg hm.1 (by positivity),
      (div_le_one (by positivity)).mpr (by rw [max_eq_left hm.1]; linarith [le_max_right t 0])⟩
  · have hζ := im_div_one_sub_ne_zero hz
    rw [resolventTransform_apply, integral_map hφ.aemeasurable (integrable_resolvent_of_im_ne_zero
        hz).aestronglyMeasurable, regJacobiStieltjes_def, resolventTransform_apply]
    have hint_eq : ∫ t : ℝ, resolvent z (φ t)
        ∂generalizedCompanionMPMeasure 1 (regInvMPMeasure c δ) =
        ∫ t : ℝ, (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 * resolvent (z / (1 - z)) t
          ∂generalizedCompanionMPMeasure 1 (regInvMPMeasure c δ) := by
      refine integral_congr_ae (hcomp.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_)
      simp only [φ, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, max_eq_left ht.1]
      push_cast
      exact resolvent_div_one_add (by exact_mod_cast (by linarith [ht.1] : t + 1 ≠ 0))
        (im_ne_zero_sub_one hz) (im_ne_zero_ofReal_sub hζ t)
    rw [hint_eq, integral_add (integrable_const _) ((integrable_resolvent_of_im_ne_zero
        (μ := generalizedCompanionMPMeasure 1 (regInvMPMeasure c δ)) hζ).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]

private lemma symmetricLift_resolvent {μ : Measure ℝ} (hprob : IsProbabilityMeasure μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) {u : ℂ} (hu : 0 < u.im) (hre : u.re ≠ 1) :
    ‖(u - 1) * resolventTransform μ ((u - 1) ^ 2)‖ ≤ u.im⁻¹ ∧
      u.im / (2 + ‖u‖) ^ 2 ≤ ((u - 1) * resolventTransform μ ((u - 1) ^ 2)).im := by
  let f1 : ℝ → ℝ := fun x ↦ 1 + sqrt (max x 0); let f2 : ℝ → ℝ := fun x ↦ 1 - sqrt (max x 0)
  have hf1 : Continuous f1 := continuous_const.add (continuous_id.max continuous_const).sqrt
  have hf2 : Continuous f2 := continuous_const.sub (continuous_id.max continuous_const).sqrt
  let ν : Measure ℝ := ENNReal.ofReal (1 / 2) • μ.map f1 + ENNReal.ofReal (1 / 2) • μ.map f2
  have _ := (Measure.isProbabilityMeasure_map_iff hf1.aemeasurable).2 hprob
  have _ := (Measure.isProbabilityMeasure_map_iff hf2.aemeasurable).2 hprob
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hν_supp : ∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 2 := by
    have hsub {f : ℝ → ℝ} (hf : Continuous f) (hm : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 2) :
        (μ.map f) (Icc (0 : ℝ) 2)ᶜ = 0 := by
      rw [Measure.map_apply hf.measurable measurableSet_Icc.compl]
      refine measure_mono_null ?_ (ae_iff.mp hsupp); exact fun x hx h ↦ hx (hm x h)
    have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : sqrt (max x 0) ∈ Icc (0 : ℝ) 1 :=
      ⟨sqrt_nonneg _, sqrt_le_one.mpr (max_le hx.2 zero_le_one)⟩
    rw [ae_iff]; change (ENNReal.ofReal (1 / 2) • μ.map f1 + ENNReal.ofReal (1 / 2) • μ.map f2)
      (Icc (0 : ℝ) 2)ᶜ = 0
    rw [add_apply, smul_apply, smul_apply,
      hsub hf1 fun x hx ↦ ⟨by dsimp [f1]; linarith [(hs x hx).1],
        by dsimp [f1]; linarith [(hs x hx).2]⟩,
      hsub hf2 fun x hx ↦ ⟨by dsimp [f2]; linarith [(hs x hx).2],
        by dsimp [f2]; linarith [(hs x hx).1]⟩, smul_zero, add_zero]
  have hz_im : ((u - 1) ^ 2).im ≠ 0 := fun h ↦ by
    rw [sq, Complex.mul_im] at h
    exact mul_ne_zero (sub_ne_zero.mpr hre) hu.ne' (by simp at h; linarith)
  have heq : resolventTransform ν u = (u - 1) * resolventTransform μ ((u - 1) ^ 2) := by
    have h1 := integrable_resolvent_of_im_ne_zero (μ := μ.map f1) hu.ne'
    have h2 := integrable_resolvent_of_im_ne_zero (μ := μ.map f2) hu.ne'
    have hadd := integral_add (h1.comp_aemeasurable hf1.aemeasurable)
      (h2.comp_aemeasurable hf2.aemeasurable)
    dsimp only [Function.comp_def] at hadd; rw [resolventTransform_apply]; dsimp only [ν]
    rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
        (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), integral_map hf1.aemeasurable h1.aestronglyMeasurable,
      integral_map hf2.aemeasurable h2.aestronglyMeasurable]
    simp_rw [Complex.real_smul]; rw [← mul_add, ← hadd, resolventTransform_apply,
      ← integral_const_mul ((1 / 2 : ℝ) : ℂ), ← integral_const_mul (u - 1)]
    refine integral_congr_ae ?_; filter_upwards [hsupp] with x hx
    have hsq : (sqrt x : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast sq_sqrt hx.1
    have hd1 : (1 + (sqrt x : ℂ) - u) ≠ 0 := fun h ↦ hu.ne' (by simpa using congrArg Complex.im h)
    have hd2 : (1 - (sqrt x : ℂ) - u) ≠ 0 := fun h ↦ hu.ne' (by simpa using congrArg Complex.im h)
    have hdz : ((sqrt x : ℂ) ^ 2 - (u - 1) ^ 2) ≠ 0 := fun h ↦
      hz_im (by have := congrArg Complex.im (hsq ▸ h); simpa using this)
    simp only [f1, f2, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, max_eq_left hx.1]
    push_cast; rw [← hsq]; field_simp [hd1, hd2, hdz]; ring
  have hnorm : ‖resolventTransform ν u‖ ≤ u.im⁻¹ := by
    simpa [abs_of_pos hu, probReal_univ] using norm_resolventTransform_le (μ := ν) (z := u) hu.ne'
  have him : u.im / (2 + ‖u‖) ^ 2 ≤ (resolventTransform ν u).im := by
    rw [im_resolventTransform]
    have hm := integral_mono_ae (integrable_const (u.im / (2 + ‖u‖) ^ 2)) (by simpa
      [Complex.im_resolvent_real] using (integrable_resolvent_of_im_ne_zero (μ := ν) hu.ne').im) ?_
    · rwa [integral_const, probReal_univ, one_smul] at hm
    · filter_upwards [hν_supp] with x hx
      have hns : (x - u.re) ^ 2 + u.im ^ 2 = ‖(x : ℂ) - u‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hle : ‖(x : ℂ) - u‖ ≤ 2 + ‖u‖ := (norm_sub_le _ _).trans <| by
        rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg hx.1]; linarith [hx.2]
      exact div_le_div_of_nonneg_left hu.le (by positivity)
        (hns ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2)
  exact ⟨heq ▸ hnorm, heq ▸ him⟩

private lemma inv_div_one_add_inv_mul {a w : ℂ} (ha : a ≠ 0) : a⁻¹ / (1 + a⁻¹ * w) = (a + w)⁻¹ := by
  rw [div_eq_mul_inv, mul_comm, ← mul_inv_rev, mul_add, mul_one, mul_inv_cancel_left₀ ha]

private lemma integrable_div_one_add_mul {μ : Measure ℝ} (hH : IsCompactNonnegProbMeasure μ)
    {w : ℂ} (hw : w.im ≠ 0) : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * w)) μ :=
  hH.integrable_of_continuousOn <| Continuous.continuousOn <| Complex.continuous_ofReal.div
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ht ↦ by
      rcases mul_eq_zero.mp (by simpa using congrArg Complex.im ht : t * w.im = 0) with rfl | h0
      · norm_num at ht
      · exact hw h0

private lemma silverstein_poly_of_pos {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    {z : ℂ} (hz : 0 < z.im) :
    let r : ℝ := c / (2 - c); let ζ : ℂ := z / (1 - z)
    let w : ℂ := generalizedCompanionMPStieltjes 1 (regInvMPMeasure c δ) ζ
    let ξ : ℂ := -(r : ℂ) * (w + (δ : ℂ))
    0 < w.im ∧ ξ.im < 0 ∧
      (r : ℂ) * resolventTransform (TauCeti.Probability.marchenkoPastur (toNNReal r)) ξ =
        ζ + w⁻¹ ∧
      -(r : ℂ) * (w + (δ : ℂ)) * (ζ * w + 1) ^ 2 +
          w * (-(r : ℂ) * (w + (δ : ℂ)) + (r : ℂ) - 1) * (ζ * w + 1) + (r : ℂ) * w ^ 2 = 0 := by
  intro r ζ w ξ; have hr0 : 0 < r := div_pos hc0 (by linarith)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hH := isCompactNonnegProbMeasure_regInvMPMeasure hc0 hc1 hδ; have hζ := im_div_one_sub_pos hz
  have hw : 0 < w.im := im_generalizedCompanionMPStieltjes_pos zero_le_one hH hζ
  have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by rw [h, Complex.zero_im])
  have hξ : ξ.im < 0 := by rw [show ξ.im = -r * w.im by simp [ξ]]; nlinarith
  have hmap : ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w) ∂regInvMPMeasure c δ =
      (r : ℂ) * resolventTransform (TauCeti.Probability.marchenkoPastur (toNNReal r)) ξ := by
    rw [regInvMPMeasure_def, integral_map (continuous_regInvMap hc0 hc1 hδ).aemeasurable
      (integrable_div_one_add_mul hH hw.ne').aestronglyMeasurable, resolventTransform_apply,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_nonneg_marchenkoPastur (toNNReal r)] with x hx
    have hden1 : ((r⁻¹ * x + δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (by have := inv_pos.mpr hr0; positivity : 0 < r⁻¹ * x + δ).ne'
    have ha : ((r⁻¹ * x + δ : ℝ) : ℂ) * (r : ℂ) = (x : ℂ) + (r : ℂ) * (δ : ℂ) := by
      push_cast; field_simp [hrc]
    simp only [show (2 - c) / c = r⁻¹ from by dsimp [r]; rw [inv_div], max_eq_left hx, resolvent,
      Ring.inverse_eq_inv', Complex.coe_algebraMap, ξ]
    rw [Complex.ofReal_inv, inv_div_one_add_inv_mul hden1, show (x : ℂ) - -(r : ℂ) * (w + (δ : ℂ)) =
        (r : ℂ) * (((r⁻¹ * x + δ : ℝ) : ℂ) + w) by linear_combination -ha, mul_inv,
      ← mul_assoc, mul_inv_cancel₀ hrc, one_mul]
  have hg_eq : (r : ℂ) * resolventTransform (TauCeti.Probability.marchenkoPastur (toNNReal r))
      ξ = ζ + w⁻¹ := by
    have hfix := neg_inv_generalizedCompanionMPStieltjes_eq zero_le_one hH hζ
    dsimp only [w, ζ] at hmap hfix ⊢; simp only [Complex.ofReal_one, one_mul] at hfix
    rw [← hmap]; linear_combination hfix
  refine ⟨hw, hξ, hg_eq, ?_⟩
  have hquad := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero
    (y := toNNReal r) (z := ξ) fun ⟨_, _, hx⟩ ↦ hξ.ne (by rw [← hx]; simp)
  rw [coe_toNNReal r hr0.le] at hquad
  have hm : resolventTransform (TauCeti.Probability.marchenkoPastur (toNNReal r)) ξ =
      (ζ * w + 1) / ((r : ℂ) * w) := by
    rw [show (ζ * w + 1) / ((r : ℂ) * w) = (ζ + w⁻¹) / (r : ℂ) by field_simp [hrc, hw0], ← hg_eq]
    field_simp [hrc]
  rw [hm] at hquad
  have hquad' := congrArg (· * ((r : ℂ) * w ^ 2)) hquad
  rw [zero_mul] at hquad'
  refine Eq.trans ?_ hquad'
  dsimp only [ξ]; field_simp [hrc, hw0]

private lemma w_ne_zero_of_one {U : Filter ℝ} [U.NeBot] {z : ℂ} (hz : 0 < z.im)
    (hw_tend : Tendsto (fun δ ↦
      generalizedCompanionMPStieltjes 1 (regInvMPMeasure 1 δ) (z / (1 - z))) U (𝓝 0))
    (hδ_pos : ∀ᶠ δ in U, 0 < δ) : False := by
  let ζ : ℂ := z / (1 - z)
  let w : ℝ → ℂ := fun δ ↦ generalizedCompanionMPStieltjes 1 (regInvMPMeasure 1 δ) ζ
  let P : ℝ → ℂ := fun δ ↦ (ζ * w δ + 1) * ((ζ + 1) * w δ + 1)
  have hP : Tendsto P U (𝓝 1) := by
    simpa [P] using ((hw_tend.const_mul ζ).add (tendsto_const_nhds (x := (1 : ℂ)))).mul
      ((hw_tend.const_mul (ζ + 1)).add (tendsto_const_nhds (x := (1 : ℂ))))
  obtain ⟨δ, hδ, hPle, hwle⟩ := (hδ_pos.and (((tendsto_iff_norm_sub_tendsto_zero.mp hP).eventually
    (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))).and ((norm_zero (E := ℂ) ▸
      hw_tend.norm).eventually (Iic_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 8)
      (by positivity : 0 < 1 / (4 * (|ζ.re| + 1)))))))).exists
  have hwle1 : ‖w δ‖ ≤ 1 / 8 := hwle.trans (min_le_left _ _)
  have hwle2 : ‖w δ‖ * (|ζ.re| + 1) ≤ 1 / 4 := (mul_le_mul_of_nonneg_right
    (hwle.trans (min_le_right _ _)) (by positivity)).trans_eq (by field_simp)
  obtain ⟨hw_im, _, hg_eq, hpoly⟩ := silverstein_poly_of_pos zero_lt_one le_rfl hδ hz
  have hpoly1 : (w δ + (δ : ℂ)) * P δ = w δ ^ 2 := by
    simp only [show (1 : ℝ) / (2 - 1) = 1 from by norm_num, Complex.ofReal_one] at hpoly
    dsimp [P]; linear_combination -hpoly
  have hP_ge : (9 / 10 : ℝ) ≤ ‖P δ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (P δ); rw [norm_one, norm_sub_rev] at this; linarith
  have hwd_norm : ‖w δ + (δ : ℂ)‖ ≤ (10 / 9 : ℝ) * ‖w δ‖ ^ 2 := by
    have h := congrArg norm hpoly1; rw [norm_mul, norm_pow] at h; nlinarith [norm_nonneg (w δ + δ)]
  have hwd_le : ‖w δ + (δ : ℂ)‖ ≤ (5 / 36 : ℝ) * ‖w δ‖ :=
    hwd_norm.trans (by nlinarith [norm_nonneg (w δ)])
  have hw_pos : 0 < ‖w δ‖ := norm_pos_iff.mpr fun h ↦
    hw_im.ne' (by change (w δ).im = 0; rw [h, Complex.zero_im])
  have hns : ‖w δ‖ ^ 2 = (w δ).re ^ 2 + (w δ).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have him_sq : (w δ).im ^ 2 ≤ (5 / 36 : ℝ) ^ 2 * ‖w δ‖ ^ 2 := by
    have : |(w δ).im| ≤ (5 / 36 : ℝ) * ‖w δ‖ := by
      simpa using (Complex.abs_im_le_norm (w δ + (δ : ℂ))).trans hwd_le
    rw [← sq_abs (w δ).im]; nlinarith [abs_nonneg (w δ).im]
  have hw_re : (w δ).re ≤ -(1 / 2 : ℝ) * ‖w δ‖ := by
    have : (w δ).re < 0 := by_contra fun hnn ↦ by
      have hle := (abs_le.mp ((Complex.abs_re_le_norm (w δ + (δ : ℂ))).trans hwd_le)).2
      simp only [Complex.add_re, Complex.ofReal_re] at hle; nlinarith [not_lt.mp hnn]
    nlinarith [sq_nonneg ((w δ).re + (1 / 2) * ‖w δ‖), sq_nonneg ‖w δ‖]
  have hwd_re_pos : 0 < (w δ + (δ : ℂ)).re := by
    have hw2 : (1 / 5 : ℝ) * ‖w δ‖ ^ 2 ≤ (w δ ^ 2).re := by
      rw [sq (w δ), Complex.mul_re, ← sq ((w δ).re), ← sq ((w δ).im)]; linarith [sq_nonneg ‖w δ‖]
    have herr : |((w δ + (δ : ℂ)) * (P δ - 1)).re| ≤ (1 / 9 : ℝ) * ‖w δ‖ ^ 2 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; nlinarith [norm_nonneg (w δ + (δ : ℂ))])
    rw [show w δ + (δ : ℂ) = w δ ^ 2 - (w δ + (δ : ℂ)) * (P δ - 1) by linear_combination hpoly1,
      Complex.sub_re]; linarith [(abs_le.mp herr).2, sq_pos_of_pos hw_pos]
  have hre := Complex.reCLM.integral_comp_comm <| integrable_resolvent_of_im_ne_zero
    (μ := TauCeti.Probability.marchenkoPastur 1) (z := -(w δ + (δ : ℂ))) (by simpa using hw_im.ne')
  have hg_eq' : resolventTransform (TauCeti.Probability.marchenkoPastur 1) (-(w δ + (δ : ℂ))) =
      ζ + (w δ)⁻¹ := by
    simpa [show (1 : ℝ) / (2 - 1) = 1 from by norm_num, toNNReal_one] using hg_eq
  have hnn : 0 ≤ (ζ + (w δ)⁻¹).re := by
    simp only [Complex.reCLM_apply] at hre; rw [← hg_eq', resolventTransform_apply, ← hre]
    refine integral_nonneg_of_ae
      (TauCeti.Probability.ae_nonneg_marchenkoPastur 1 |>.mono fun x hx ↦ ?_)
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, Complex.inv_re,
      Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  rw [Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq, show ζ.re + (w δ).re / ‖w δ‖ ^ 2 =
    ((w δ).re + ζ.re * ‖w δ‖ ^ 2) / ‖w δ‖ ^ 2 by field_simp [hw_pos.ne']; ring] at hnn
  have hnum : (w δ).re + ζ.re * ‖w δ‖ ^ 2 < 0 := by
    nlinarith [hw_re, hw_pos, hwle2, le_abs_self ζ.re, norm_nonneg (w δ)]
  linarith [hnn, div_neg_of_neg_of_pos hnum (sq_pos_of_pos hw_pos)]

private lemma w_ne_zero_of_lt_one {U : Filter ℝ} [U.NeBot] {c : ℝ} (hc0 : 0 < c) (hclt : c < 1)
    {z : ℂ} (hz : 0 < z.im) (hw_tend : Tendsto (fun δ ↦
      generalizedCompanionMPStieltjes 1 (regInvMPMeasure c δ) (z / (1 - z))) U (𝓝 0))
    (hδ_pos : ∀ᶠ δ in U, 0 < δ) : False := by
  let ζ : ℂ := z / (1 - z); have hζ : 0 < ζ.im := im_div_one_sub_pos hz
  let w : ℝ → ℂ := fun δ ↦ generalizedCompanionMPStieltjes 1 (regInvMPMeasure c δ) ζ
  set r : ℝ := c / (2 - c); have hr0 : 0 < r := div_pos hc0 (by linarith)
  have hr1 : r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let a : ℝ := (1 - sqrt r) ^ 2; let M : ℝ := ‖ζ‖ + 2 * r / a
  have ha_pos : 0 < a := sq_pos_of_pos (sub_pos.mpr (sqrt_one ▸ sqrt_lt_sqrt hr0.le
    ((div_lt_one (by linarith)).mpr (by linarith))))
  have hinv_bound : ∀ᶠ δ in U, ‖w δ‖⁻¹ ≤ M := by
    filter_upwards [hδ_pos, (norm_zero (E := ℂ) ▸ hw_tend.norm).eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < a / (2 * r)))] with δ hδ hw_le
    have hH := isCompactNonnegProbMeasure_regInvMPMeasure hc0 hclt.le hδ
    have hfix := neg_inv_generalizedCompanionMPStieltjes_eq zero_le_one hH hζ
    have hw_im := im_generalizedCompanionMPStieltjes_pos zero_le_one hH hζ
    have hsupp : ∀ᵐ x ∂(TauCeti.Probability.marchenkoPastur (toNNReal r)),
        x ∈ Icc a ((1 + sqrt r) ^ 2) := by
      have hmp := TauCeti.Probability.support_marchenkoPastur_of_le_one
        (y := toNNReal r) (toNNReal_le_iff_le_coe.mpr hr1)
      rw [coe_toNNReal r hr0.le] at hmp; exact hmp ▸ ae_iff.mpr Measure.measure_compl_support
    have hint_le : ‖∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w δ) ∂regInvMPMeasure c δ‖ ≤ 2 * r / a := by
      rw [regInvMPMeasure_def, integral_map (continuous_regInvMap hc0 hclt.le hδ).aemeasurable
        (integrable_div_one_add_mul hH hw_im.ne').aestronglyMeasurable]
      have _ := TauCeti.Probability.isProbabilityMeasure_marchenkoPastur (toNNReal r)
      refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ, mul_one])
      filter_upwards [hsupp] with x hx
      have hden_ge : a / r ≤ r⁻¹ * x + δ := by
        have : a / r ≤ r⁻¹ * x := by
          rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_left hx.1 (by positivity)
        linarith
      have hden_lt : 0 < r⁻¹ * x + δ := lt_of_lt_of_le (div_pos ha_pos hr0) hden_ge
      have hnorm_ge : a / (2 * r) ≤ ‖((r⁻¹ * x + δ : ℝ) : ℂ) + w δ‖ := by
        have htri := norm_sub_norm_le ((r⁻¹ * x + δ : ℝ) : ℂ) (-w δ)
        rw [sub_neg_eq_add, Complex.norm_real, norm_eq_abs, abs_of_nonneg hden_lt.le, norm_neg]
          at htri
        linarith [show a / r - a / (2 * r) = a / (2 * r) by field_simp [hr0.ne']; ring]
      simp only [show (2 - c) / c = r⁻¹ from by dsimp [r]; rw [inv_div],
        max_eq_left (le_trans (sq_nonneg _) hx.1)]
      rw [Complex.ofReal_inv, inv_div_one_add_inv_mul (Complex.ofReal_ne_zero.mpr hden_lt.ne'),
        norm_inv]
      exact ((inv_le_inv₀ (lt_of_lt_of_le (by positivity) hnorm_ge) (by positivity)).mpr
        hnorm_ge).trans_eq (by rw [inv_div])
    rw [← norm_inv, ← norm_neg]; change ‖-(w δ)⁻¹‖ ≤ M
    simp only [Complex.ofReal_one, one_mul] at hfix
    rw [show -(w δ)⁻¹ = ζ - ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * w δ) ∂regInvMPMeasure c δ from hfix]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hint_le)
  have hinv_tend : Tendsto (fun δ ↦ ‖w δ‖⁻¹) U atTop :=
    tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr ⟨norm_zero (E := ℂ) ▸ hw_tend.norm,
      hδ_pos.mono fun δ hδ ↦ norm_pos_iff.mpr fun h ↦ (im_generalizedCompanionMPStieltjes_pos
        zero_le_one (isCompactNonnegProbMeasure_regInvMPMeasure hc0 hclt.le hδ) hζ).ne'
        (by rw [show generalizedCompanionMPStieltjes 1 (regInvMPMeasure c δ) ζ = w δ from rfl,
          h, Complex.zero_im])⟩
  obtain ⟨δ, h1, h2⟩ := (hinv_bound.and (hinv_tend.eventually_gt_atTop M)).exists; linarith

private lemma tendsto_regJacobiStieltjes_mul_of_one_lt_re {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {u : ℂ} (hu : 0 < u.im) (hre : 1 < u.re) :
    Tendsto (fun δ : ℝ ↦ (u - 1) * regJacobiStieltjes c δ ((u - 1) ^ 2)) (𝓝[>] 0)
      (𝓝 (resolventTransform (shiftedKestenMcKayMeasure c) u)) := by
  let z : ℂ := (u - 1) ^ 2
  have hz : 0 < z.im := by
    have : z.im = 2 * (u.re - 1) * u.im := by simp [z, sq, Complex.mul_im]; ring
    nlinarith
  have h1z : 1 - z ≠ 0 := im_ne_zero_sub_one hz.ne'
  have hu1 : u - 1 ≠ 0 := fun h ↦ hu.ne' (by simpa using congrArg Complex.im h)
  let ζ : ℂ := z / (1 - z); let f : ℝ → ℂ := fun δ ↦ (u - 1) * regJacobiStieltjes c δ z
  have hsym (δ : ℝ) (hδ : 0 < δ) : ‖f δ‖ ≤ u.im⁻¹ ∧ u.im / (2 + ‖u‖) ^ 2 ≤ (f δ).im := by
    obtain ⟨μ, hμ_prob, hμ_supp, hμ_eq⟩ :=
      regJacobiStieltjes_eq_resolventTransform_measure hc0 hc1 hδ
    simpa [f, hμ_eq z hz.ne'] using symmetricLift_resolvent hμ_prob hμ_supp hu hre.ne'
  have hball : ∀ᶠ δ in 𝓝[>] 0, f δ ∈ Metric.closedBall (0 : ℂ) u.im⁻¹ :=
    eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hsym δ hδ).1
  refine (isCompact_closedBall (0 : ℂ) u.im⁻¹).tendsto_nhds_of_unique_mapClusterPt hball ?_
  intro m_u _ hcl; let U : Filter ℝ := 𝓝[>] 0 ⊓ comap f (𝓝 m_u)
  have _ : U.NeBot := by dsimp [U]; rw [inf_comm]; exact Filter.neBot_inf_comap_iff_map'.mpr hcl
  have hf_tend : Tendsto f U (𝓝 m_u) := tendsto_comap.mono_left inf_le_right
  have hδ_pos : ∀ᶠ δ in U, 0 < δ := mem_inf_of_left self_mem_nhdsWithin
  have hm_u_im : 0 < m_u.im := lt_of_lt_of_le (div_pos hu (by positivity))
    (ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hf_tend)
      (hδ_pos.mono fun δ hδ ↦ (hsym δ hδ).2))
  let m₀ : ℂ := (u - 1)⁻¹ * m_u; let w₀ : ℂ := (1 - z) * ((1 - z) * m₀ - 1)
  let w : ℝ → ℂ := fun δ ↦ generalizedCompanionMPStieltjes 1 (regInvMPMeasure c δ) ζ
  have hw_tend : Tendsto w U (𝓝 w₀) := by
    refine (((hf_tend.const_mul (u - 1)⁻¹).const_mul (1 - z) |>.sub
      tendsto_const_nhds).const_mul (1 - z)).congr' (hδ_pos.mono fun δ hδ ↦ ?_)
    rw [show f δ = (u - 1) * ((1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 * w δ) from by
      dsimp [f, w, ζ]; rw [regJacobiStieltjes_eq_of_im_pos hc0 hc1 hδ hz]]
    field_simp [hu1, h1z]; ring
  set r : ℝ := c / (2 - c)
  have hw₀_ne : w₀ ≠ 0 := fun hw₀_zero ↦ by
    rw [hw₀_zero] at hw_tend; rcases eq_or_lt_of_le hc1 with rfl | hclt
    · exact w_ne_zero_of_one hz hw_tend hδ_pos
    · exact w_ne_zero_of_lt_one hc0 hclt hz hw_tend hδ_pos
  have hpoly_lim : -(r : ℂ) * w₀ * (ζ * w₀ + 1) ^ 2 +
      w₀ * (-(r : ℂ) * w₀ + (r : ℂ) - 1) * (ζ * w₀ + 1) + (r : ℂ) * w₀ ^ 2 = 0 := by
    let P : ℂ × ℂ → ℂ := fun p ↦ -(r : ℂ) * (p.1 + p.2) * (ζ * p.1 + 1) ^ 2 +
      p.1 * (-(r : ℂ) * (p.1 + p.2) + (r : ℂ) - 1) * (ζ * p.1 + 1) + (r : ℂ) * p.1 ^ 2
    have hd_c : Tendsto (fun δ : ℝ ↦ (δ : ℂ)) U (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds))
    simpa only [P, Function.comp_def, add_zero] using tendsto_nhds_unique (((by fun_prop :
      Continuous P).continuousAt (x := (w₀, 0))).tendsto.comp (hw_tend.prodMk_nhds hd_c))
      (tendsto_const_nhds.congr' (hδ_pos.mono fun _ hδ ↦
        (silverstein_poly_of_pos hc0 hc1 hδ hz).2.2.2.symm))
  have hquad_w₀ : (r : ℂ) * ζ * (ζ + 1) * w₀ ^ 2 + ((r : ℂ) + 1) * ζ * w₀ + 1 = 0 :=
    mul_left_cancel₀ hw₀_ne (by rw [mul_zero]; linear_combination -hpoly_lim)
  have h2c : (2 - (c : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (2 - c : ℝ) ≠ 0)
  have hr_eq : (r : ℂ) * (2 - (c : ℂ)) = (c : ℂ) := by dsimp [r]; push_cast; field_simp [h2c]
  have hquad_m₀ :
      (c : ℂ) * z * (1 - z) * m₀ ^ 2 + 2 * (1 - (c : ℂ)) * z * m₀ + (2 - (c : ℂ)) = 0 := by
    rw [show (r : ℂ) * ζ * (ζ + 1) * w₀ ^ 2 = (r : ℂ) * z * ((1 - z) * m₀ - 1) ^ 2 by
        dsimp [ζ, w₀]; field_simp [h1z]; ring,
      show ((r : ℂ) + 1) * ζ * w₀ = ((r : ℂ) + 1) * z * ((1 - z) * m₀ - 1) by
        dsimp [ζ, w₀]; field_simp [h1z]] at hquad_w₀
    have hmul := congrArg (· * (2 - (c : ℂ))) hquad_w₀
    rw [zero_mul, show ((r : ℂ) * z * ((1 - z) * m₀ - 1) ^ 2 +
        ((r : ℂ) + 1) * z * ((1 - z) * m₀ - 1) + 1) * (2 - (c : ℂ)) =
        ((c : ℂ) * z * (1 - z) * m₀ ^ 2 + 2 * (1 - (c : ℂ)) * z * m₀ + (2 - (c : ℂ))) * (1 - z) by
      linear_combination (z * ((1 - z) * m₀ - 1) ^ 2 + z * ((1 - z) * m₀ - 1)) * hr_eq] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right h1z
  have hquad_u : (c : ℂ) * u * (2 - u) * m_u ^ 2 + 2 * (1 - (c : ℂ)) * (u - 1) * m_u +
      (2 - (c : ℂ)) = 0 := by
    have hm_u : (u - 1) * m₀ = m_u := by dsimp [m₀]; field_simp [hu1]
    rw [mul_assoc (c : ℂ) u (2 - u), show u * (2 - u) = 1 - z by dsimp [z]; ring, ← hm_u]
    convert hquad_m₀ using 1; dsimp [z]; ring
  exact (eq_resolventTransform_shiftedKestenMcKayMeasure_iff hc0 hc1 hu).mpr ⟨hm_u_im, hquad_u⟩

/-- Regularized Silverstein limit as `δ → 0⁺`: for `c ∈ (0, 1]` and any `u ∈ ℂ⁺` with
`u.re ≠ 1`, `(u - 1) * regJacobiStieltjes c δ ((u - 1) ^ 2)` converges to
`resolventTransform (shiftedKestenMcKayMeasure c) u`. -/
theorem tendsto_regJacobiStieltjes_mul_nhdsGT_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {u : ℂ} (hu : 0 < u.im) (hre : u.re ≠ 1) :
    Tendsto (fun δ : ℝ ↦ (u - 1) * regJacobiStieltjes c δ ((u - 1) ^ 2)) (𝓝[>] 0)
      (𝓝 (resolventTransform (shiftedKestenMcKayMeasure c) u)) := by
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · let u' : ℂ := 2 - starRingEnd ℂ u
    have hu' : 0 < u'.im := by simpa [u'] using hu
    have hre' : 1 < u'.re := by simp [u']; linarith
    have heq_fn : (fun δ : ℝ ↦ -starRingEnd ℂ ((u' - 1) * regJacobiStieltjes c δ ((u' - 1) ^ 2))) =
        fun δ : ℝ ↦ (u - 1) * regJacobiStieltjes c δ ((u - 1) ^ 2) := by
      ext δ
      have hu'_sub : u' - 1 = -starRingEnd ℂ (u - 1) := by simp only [u', map_sub, map_one]; ring
      rw [show (u' - 1) ^ 2 = starRingEnd ℂ ((u - 1) ^ 2) by rw [hu'_sub, neg_sq, map_pow],
        hu'_sub, regJacobiStieltjes_conj, map_mul, map_neg, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_conj, neg_mul, neg_neg]
    have hm_conj : -starRingEnd ℂ (resolventTransform (shiftedKestenMcKayMeasure c) u') =
        resolventTransform (shiftedKestenMcKayMeasure c) u := by
      set m' := resolventTransform (shiftedKestenMcKayMeasure c) u'
      have hm'_spec := (eq_resolventTransform_shiftedKestenMcKayMeasure_iff hc0 hc1 hu').mp rfl
      have hm_quad : (c : ℂ) * u * (2 - u) * (-starRingEnd ℂ m') ^ 2 +
          2 * (1 - (c : ℂ)) * (u - 1) * (-starRingEnd ℂ m') + (2 - (c : ℂ)) = 0 := by
        have hc_eq := congrArg (starRingEnd ℂ) hm'_spec.2
        have h2 : starRingEnd ℂ (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
        have hsu : starRingEnd ℂ u' = 2 - u := by simp [u', h2]
        simp only [map_add, map_mul, map_pow, map_sub, map_one, h2, Complex.conj_ofReal,
          map_zero, hsu] at hc_eq; linear_combination hc_eq
      exact (eq_resolventTransform_shiftedKestenMcKayMeasure_iff hc0 hc1 hu).mpr
        ⟨by simpa using hm'_spec.1, hm_quad⟩
    simpa only [Function.comp_def, heq_fn, hm_conj] using
      (continuous_neg.comp Complex.continuous_conj).continuousAt.tendsto.comp
        (tendsto_regJacobiStieltjes_mul_of_one_lt_re hc0 hc1 hu' hre')
  · exact tendsto_regJacobiStieltjes_mul_of_one_lt_re hc0 hc1 hu hgt

end SilversteinLimit

/-! ### Part 3: Deterministic matrix resolvent reductions -/

section MatrixResolventReductions

open scoped Matrix MatrixOrder

/-- Symmetric Jacobi Gram matrix `A^{1/2} (A + B)⁻¹ A^{1/2}` on `Fin p`. -/
def jacobiGramMatrix {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt A * (A + B)⁻¹ * CFC.sqrt A

/-- Definitional expansion of `jacobiGramMatrix`. -/
theorem jacobiGramMatrix_def {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    jacobiGramMatrix A B = CFC.sqrt A * (A + B)⁻¹ * CFC.sqrt A := by rfl

/-- Regularized Jacobi matrix `A^{1/2} (A + B + δ I_p)⁻¹ A^{1/2}`. -/
def jacobiRegMatrix {p : ℕ} (δ : ℝ) (A B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt A * (A + B + δ • 1)⁻¹ * CFC.sqrt A

/-- Definitional expansion of `jacobiRegMatrix`. -/
theorem jacobiRegMatrix_def {p : ℕ} (δ : ℝ) (A B : Matrix (Fin p) (Fin p) ℝ) :
    jacobiRegMatrix δ A B = CFC.sqrt A * (A + B + δ • 1)⁻¹ * CFC.sqrt A := by rfl

/-- Regularized anisotropic sample matrix `(B + δ I_p)⁻¹/² A (B + δ I_p)⁻¹/²`. -/
def anisoRegMatrix {p : ℕ} (δ : ℝ) (A B : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  CFC.sqrt (B + δ • 1)⁻¹ * A * CFC.sqrt (B + δ • 1)⁻¹

/-- Definitional expansion of `anisoRegMatrix`. -/
theorem anisoRegMatrix_def {p : ℕ} (δ : ℝ) (A B : Matrix (Fin p) (Fin p) ℝ) :
    anisoRegMatrix δ A B = CFC.sqrt (B + δ • 1)⁻¹ * A * CFC.sqrt (B + δ • 1)⁻¹ := by rfl

private lemma cfc_sqrt_inv_transpose {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).inv.isHermitian.eq

private lemma cfc_sqrt_inv_mul_self {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ hM.nonneg]

private lemma posSemidef_cfc_sqrt_conj {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) :
    (CFC.sqrt A * M * CFC.sqrt A).PosSemidef := by
  nth_rewrite 1 [← (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
  exact hM.conjTranspose_mul_mul_same _

/-- `jacobiGramMatrix A B` is positive semidefinite for positive-semidefinite `A` and `B`. -/
theorem posSemidef_jacobiGramMatrix {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (jacobiGramMatrix A B).PosSemidef :=
  posSemidef_cfc_sqrt_conj A (hA.add hB).inv

/-- `jacobiGramMatrix A B` is Hermitian for positive-semidefinite `A` and `B`. -/
theorem isHermitian_jacobiGramMatrix {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (jacobiGramMatrix A B).IsHermitian :=
  (posSemidef_jacobiGramMatrix hA hB).isHermitian

/-- `jacobiRegMatrix δ A B` is positive semidefinite for PSD `A, B` and `δ > 0`. -/
theorem posSemidef_jacobiRegMatrix {p : ℕ} {δ : ℝ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hδ : 0 < δ) :
    (jacobiRegMatrix δ A B).PosSemidef :=
  posSemidef_cfc_sqrt_conj A ((hA.add hB).add (Matrix.PosSemidef.one.smul hδ.le)).inv

/-- `jacobiRegMatrix δ A B` is Hermitian for PSD `A, B` and `δ > 0`. -/
theorem isHermitian_jacobiRegMatrix {p : ℕ} {δ : ℝ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hδ : 0 < δ) :
    (jacobiRegMatrix δ A B).IsHermitian := (posSemidef_jacobiRegMatrix hA hB hδ).isHermitian

/-- `anisoRegMatrix δ A B` is positive semidefinite whenever `A` is positive semidefinite. -/
theorem posSemidef_anisoRegMatrix {p : ℕ} {δ : ℝ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (_hB : B.PosSemidef) (_hδ : 0 < δ) :
    (anisoRegMatrix δ A B).PosSemidef := posSemidef_cfc_sqrt_conj (B + δ • 1)⁻¹ hA

/-- `anisoRegMatrix δ A B` is Hermitian whenever `A` is positive semidefinite. -/
theorem isHermitian_anisoRegMatrix {p : ℕ} {δ : ℝ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hδ : 0 < δ) :
    (anisoRegMatrix δ A B).IsHermitian := (posSemidef_anisoRegMatrix hA hB hδ).isHermitian

private lemma isHermitian_map_ofReal {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (M.map Complex.ofReal).IsHermitian := by
  ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j

private lemma resolventTransform_spectralMeasure_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (M.spectralMeasure hM : Measure ℝ) z =
      ((Fintype.card ι : ℕ) : ℂ)⁻¹ * ((M.map Complex.ofReal) - z • 1)⁻¹.trace := by
  have hMc := isHermitian_map_ofReal hM
  have hspec : (M.map Complex.ofReal).spectralMeasure hMc = M.spectralMeasure hM := by
    rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
    refine TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
      (Multiset.map_injective Complex.ofReal_injective ?_)
    have h1 : Multiset.map Complex.ofReal (Multiset.map hMc.eigenvalues Finset.univ.val) =
        (M.map Complex.ofReal).charpoly.roots := by
      simpa [Multiset.map_map, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
        hMc.roots_charpoly_eq_eigenvalues.symm
    have h2 : Multiset.map Complex.ofReal (Multiset.map hM.eigenvalues Finset.univ.val) =
        (M.charpoly.map Complex.ofRealHom).roots := by
      rw [hM.charpoly_eq]; simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      change _ = (∏ x : ι,
        (Polynomial.X - Polynomial.C (Complex.ofReal (hM.eigenvalues x)))).roots
      rw [Polynomial.roots_prod]
      · simp [Multiset.map_map]
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [h1, h2]; exact (Matrix.charpoly_map M Complex.ofRealHom).symm ▸ rfl
  exact hspec ▸ Matrix.resolventTransform_spectralMeasure _ hMc
    (hMc.notMem_spectrum_of_im_ne_zero hz)

private lemma posSemidef_orthProj {p m : ℕ} {X : Matrix (Fin p) (Fin m) ℝ}
    (hX : (X * Xᵀ).PosDef) :
    (Xᵀ * (X * Xᵀ)⁻¹ * X).PosSemidef ∧ (1 - Xᵀ * (X * Xᵀ)⁻¹ * X).PosSemidef := by
  let P := Xᵀ * (X * Xᵀ)⁻¹ * X
  have hXXt : (X * Xᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose X
  have hP_sym : Pᵀ = P := by
    dsimp [P]; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial (X * Xᵀ)⁻¹, Matrix.conjTranspose_nonsing_inv,
      hXXt.isHermitian.eq, Matrix.mul_assoc]
  have hP_idem : P * P = P := by
    by_cases hp : p = 0
    · subst hp; ext i j; simp [P, Matrix.mul_apply]
    · have _ : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
      rw [show P * P = Xᵀ * (X * Xᵀ)⁻¹ * ((X * Xᵀ) * (X * Xᵀ)⁻¹) * X by simp [P, Matrix.mul_assoc],
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX.det_pos.ne'), Matrix.mul_one]
  have h0 := Matrix.posSemidef_conjTranspose_mul_self P
  have h1 := Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP_sym, hP_idem] at h0
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
    hP_sym, mul_sub, sub_mul, sub_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, hP_idem,
    sub_self, sub_zero] at h1
  exact ⟨h0, h1⟩

private lemma inv_unitary_conj_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [Field R]
    {U : Matrix ι ι R} (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) {f : ι → R} (hf : ∀ i, f i ≠ 0) :
    (U * Matrix.diagonal f * Uᵀ)⁻¹ = U * Matrix.diagonal (fun i ↦ (f i)⁻¹) * Uᵀ :=
  Matrix.inv_eq_right_inv <| by
    rw [show U * Matrix.diagonal f * Uᵀ * (U * Matrix.diagonal (fun i ↦ (f i)⁻¹) * Uᵀ) =
        U * (Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (f i)⁻¹)) * Uᵀ by
      simp only [Matrix.mul_assoc], hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
      show (fun i ↦ f i * (f i)⁻¹) = fun _ ↦ (1 : R) from funext fun i ↦ mul_inv_cancel₀ (hf i),
      Matrix.diagonal_one, Matrix.mul_one, hUUt]

private lemma inv_unitary_conj_diagonal_shift {p : ℕ} {U : Matrix (Fin p) (Fin p) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) {lam : Fin p → ℝ} (c : ℝ) (hc : ∀ i, lam i + c ≠ 0) :
    (U * Matrix.diagonal lam * Uᵀ + c • 1)⁻¹ =
      U * Matrix.diagonal (fun i ↦ (lam i + c)⁻¹) * Uᵀ := by
  have hd : c • (1 : Matrix (Fin p) (Fin p) ℝ) = U * Matrix.diagonal (fun _ ↦ c) * Uᵀ := by
    rw [show Matrix.diagonal (fun _ : Fin p ↦ c) = c • (1 : Matrix (Fin p) (Fin p) ℝ) by
      ext i j; by_cases hij : i = j <;> simp [hij], Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUUt]
  rw [hd, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  exact inv_unitary_conj_diagonal hUtU hUUt hc

private lemma unitary_spectral_real {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) :
    let U := (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  intro U
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have h3 := hM.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h3
  change M = U * Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) * star U at h3
  rw [hst] at h1 h2 h3; exact ⟨h1, h2, by simpa [Function.comp_def] using h3⟩

private lemma isHermitian_diagonal_real {p : ℕ} (f : Fin p → ℝ) :
    (Matrix.diagonal f).IsHermitian := by ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma resolventTransform_eq_sum_of_charpoly_diagonal {p : ℕ} [Nonempty (Fin p)]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.IsHermitian) (f : Fin p → ℝ)
    (hchar : M.charpoly = (Matrix.diagonal f).charpoly) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (M.spectralMeasure hM : Measure ℝ) z =
      (p : ℂ)⁻¹ * ∑ i : Fin p, ((f i : ℂ) - z)⁻¹ := by
  rw [Matrix.spectralMeasure_eq_of_charpoly_eq hM (isHermitian_diagonal_real f) hchar,
    resolventTransform_spectralMeasure_real (isHermitian_diagonal_real f) hz, Fintype.card_fin,
    show (Matrix.diagonal f).map Complex.ofReal - z • 1 = (1 : Matrix (Fin p) (Fin p) ℂ) *
      Matrix.diagonal (fun i ↦ (f i : ℂ) - z) * (1 : Matrix (Fin p) (Fin p) ℂ)ᵀ by
        rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]; ext i j
        by_cases h : i = j <;> simp [h],
    inv_unitary_conj_diagonal (U := (1 : Matrix (Fin p) (Fin p) ℂ)) (by simp) (by simp)
      fun i ↦ im_ne_zero_ofReal_sub hz (f i),
    Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_diagonal]

/-- Block resolvent reduction (`LSD_blockCov.tex` §1.3): for `X * Xᵀ > 0` and `Y * Yᵀ > 0`,
`resolventTransform` of `tildeCorr X Y` at `u ∈ ℂ⁺` (`u.re ≠ 1`) equals
`(u - 1) * resolventTransform (jacobiGramMatrix A B) ((u - 1) ^ 2)`. -/
theorem resolventTransform_tildeCorr_eq_jacobiGramMatrix {p m : ℕ} [Nonempty (Fin p)]
    {X Y : Matrix (Fin p) (Fin m) ℝ} (hX : (X * Xᵀ).PosDef) (hY : (Y * Yᵀ).PosDef)
    {u : ℂ} (hu : 0 < u.im) (hre : u.re ≠ 1) :
    let P_X : Matrix (Fin m) (Fin m) ℝ := Xᵀ * (X * Xᵀ)⁻¹ * X
    let A : Matrix (Fin p) (Fin p) ℝ := (p : ℝ)⁻¹ • (Y * P_X * Yᵀ)
    let B : Matrix (Fin p) (Fin p) ℝ := (p : ℝ)⁻¹ • (Y * (1 - P_X) * Yᵀ)
    have hA : A.PosSemidef := by
      simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((posSemidef_orthProj hX).1.mul_mul_conjTranspose_same Y).smul
          (inv_nonneg.mpr p.cast_nonneg)
    have hB : B.PosSemidef := by
      simpa [B, Matrix.conjTranspose_eq_transpose_of_trivial] using
        ((posSemidef_orthProj hX).2.mul_mul_conjTranspose_same Y).smul
          (inv_nonneg.mpr p.cast_nonneg)
    resolventTransform ((tildeCorr X Y).spectralMeasure (isHermitian_tildeCorr X Y) : Measure ℝ) u =
      (u - 1) * resolventTransform
        ((jacobiGramMatrix A B).spectralMeasure (isHermitian_jacobiGramMatrix hA hB) : Measure ℝ)
        ((u - 1) ^ 2) := by
  intro P_X A B hA hB
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (Classical.arbitrary (Fin p))).ne'
  let Υ := UpsilonBlock (X * Xᵀ) (X * Yᵀ) (Y * Yᵀ)
  have hchar_J : (Υᵀ * Υ).charpoly = (jacobiGramMatrix A B).charpoly := by
    have h1 : Υᵀ * Υ = (CFC.sqrt (Y * Yᵀ))⁻¹ * (Y * P_X * Yᵀ) * (CFC.sqrt (Y * Yᵀ))⁻¹ := by
      simp only [Υ, P_X, UpsilonBlock_def, Matrix.transpose_mul, cfc_sqrt_inv_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (CFC.sqrt (X * Xᵀ))⁻¹ (CFC.sqrt (X * Xᵀ))⁻¹ _,
        cfc_sqrt_inv_mul_self hX.posSemidef]
    have hinv_smul : (A + B)⁻¹ = (p : ℝ) • (Y * Yᵀ)⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [show A + B = (p : ℝ)⁻¹ • (Y * Yᵀ) by dsimp [A, B]; rw [← smul_add, ← Matrix.add_mul,
          ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one], Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, inv_mul_cancel₀ hp_ne, one_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hY.det_pos.ne')]
    rw [h1, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc,
      cfc_sqrt_inv_mul_self hY.posSemidef, Matrix.charpoly_mul_comm, jacobiGramMatrix_def,
      Matrix.mul_assoc (CFC.sqrt A), Matrix.charpoly_mul_comm (CFC.sqrt A),
      Matrix.mul_assoc (A + B)⁻¹, CFC.sqrt_mul_sqrt_self _ hA.nonneg, hinv_smul]
    simp only [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hp_ne, one_smul,
      Matrix.mul_assoc]
  have hYtY : (Υᵀ * Υ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self Υ
  have hYYt : (Υ * Υᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self Υ
  rw [← Matrix.spectralMeasure_eq_of_charpoly_eq hYtY (isHermitian_jacobiGramMatrix hA hB) hchar_J,
    ← Matrix.spectralMeasure_eq_of_charpoly_eq hYYt hYtY (Matrix.charpoly_mul_comm Υ Υᵀ)]
  let Uc := Υ.map Complex.ofReal; let w := 1 - u
  have hw_ne : w ≠ 0 := im_ne_zero_sub_one hu.ne'
  have hw2_im : ((u - 1) ^ 2).im ≠ 0 := fun h ↦ by
    rw [sq, Complex.mul_im] at h
    exact mul_ne_zero (sub_ne_zero.mpr hre) hu.ne' (by simp at h; linarith)
  have hw2_eq : w ^ 2 = (u - 1) ^ 2 := by dsimp [w]; ring
  let R₁ : Matrix (Fin p) (Fin p) ℂ := (Uc * Ucᴴ - (u - 1) ^ 2 • 1)⁻¹
  have hUcR₁ : (Uc * Ucᴴ) * R₁ = 1 + w ^ 2 • R₁ := by
    have h := Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      ((Matrix.isHermitian_mul_conjTranspose_self Uc).isUnit_sub_smul_one_of_im_ne_zero hw2_im))
    rw [← hw2_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
    exact sub_eq_iff_eq_add.mp (by simpa [R₁, hw2_eq] using h)
  have hM_block : (tildeCorr X Y).map Complex.ofReal - u • 1 =
      Matrix.fromBlocks (w • 1) Uc Ucᴴ (w • 1) := by
    rw [tildeCorr_def, standardizedBlockCorr_eq_blockCov hX hY, blockCov_def]
    ext (i | i) (j | j) <;> [by_cases h : i = j <;> simp [w, h]; simp [Uc, Υ];
      simp [Uc, Υ, Matrix.conjTranspose_apply]; by_cases h : i = j <;> simp [w, h]]
  let Minv := Matrix.fromBlocks ((-w) • R₁) (R₁ * Uc) (Ucᴴ * R₁) (w⁻¹ • 1 - w⁻¹ • (Ucᴴ * R₁ * Uc))
  have hMinv : ((tildeCorr X Y).map Complex.ofReal - u • 1)⁻¹ = Minv :=
    Matrix.inv_eq_right_inv <| by
      rw [hM_block, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]; congr 1
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, mul_neg, ← sq, neg_smul,
          ← Matrix.mul_assoc Uc Ucᴴ R₁, hUcR₁, add_comm, add_neg_cancel_right]
      · rw [Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, show Uc * (Ucᴴ * R₁ * Uc) = (Uc * Ucᴴ * R₁) * Uc by
            simp only [Matrix.mul_assoc], hUcR₁, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
          smul_add, smul_smul, show w⁻¹ * w ^ 2 = w by field_simp [hw_ne]]; abel
      · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, neg_smul, neg_add_cancel]
      · rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, ← Matrix.mul_assoc Ucᴴ R₁ Uc,
          add_comm (Ucᴴ * R₁ * Uc)]
        simp only [smul_smul, mul_inv_cancel₀ hw_ne, one_smul, sub_add_cancel]
  have htr_Minv : Minv.trace = 2 * (u - 1) * R₁.trace := by
    have hc : (Ucᴴ * R₁ * Uc).trace = (1 : Matrix (Fin p) (Fin p) ℂ).trace + w ^ 2 * R₁.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUcR₁, Matrix.trace_add, Matrix.trace_smul,
        smul_eq_mul]
    simp only [Minv, Matrix.trace, Fintype.sum_sum_type]
    change ((-w) • R₁).trace +
      (w⁻¹ • (1 : Matrix (Fin p) (Fin p) ℂ) - w⁻¹ • (Ucᴴ * R₁ * Uc)).trace = _
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, hc, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, show w⁻¹ * w ^ 2 = w by field_simp [hw_ne],
      show w = -(u - 1) by dsimp [w]; ring, show (∑ i, R₁.diag i) = R₁.trace from rfl]; ring
  have hmap_eq2 : Uc * Ucᴴ = (Υ * Υᵀ).map Complex.ofReal := by ext i j; simp [Uc, Matrix.mul_apply]
  rw [resolventTransform_spectralMeasure_real (isHermitian_tildeCorr X Y) hu.ne',
    resolventTransform_spectralMeasure_real hYYt hw2_im, hMinv, htr_Minv, ← hmap_eq2]
  simp only [Fintype.card_sum, Fintype.card_fin, two_mul, Nat.cast_add]; field_simp; ring

/-- Rational Möbius resolvent relation between `jacobiRegMatrix δ A B` and
`anisoRegMatrix δ A B`. -/
theorem resolventTransform_jacobiRegMatrix_eq_anisoRegMatrix {p : ℕ} [Nonempty (Fin p)]
    {δ : ℝ} {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hδ : 0 < δ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform ((jacobiRegMatrix δ A B).spectralMeasure
        (isHermitian_jacobiRegMatrix hA hB hδ) : Measure ℝ) z =
      (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 * resolventTransform ((anisoRegMatrix δ A B).spectralMeasure
        (isHermitian_anisoRegMatrix hA hB hδ) : Measure ℝ) (z / (1 - z)) := by
  let M := B + δ • 1; have hM : M.PosDef := (Matrix.PosDef.one.smul hδ).posSemidef_add hB
  let S := CFC.sqrt M⁻¹; set G := anisoRegMatrix δ A B
  have hG : G.PosSemidef := posSemidef_anisoRegMatrix hA hB hδ
  have hS_sq : S * S = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hM.posSemidef.inv.nonneg
  have hS_unit : IsUnit S.det := Matrix.isUnit_det_of_right_inverse (B := S * M) (by
    rw [← Matrix.mul_assoc, hS_sq,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')])
  have hSM : S * M * S = 1 := by
    have h1 : S⁻¹ = M * S := Matrix.inv_eq_left_inv (by
      rw [Matrix.mul_assoc, hS_sq,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM.det_pos.ne')])
    simpa [h1, Matrix.mul_assoc] using Matrix.mul_nonsing_inv S hS_unit
  have hAM_inv : (A + B + δ • 1)⁻¹ = S * (G + 1)⁻¹ * S := by
    have hG1 : S * (A + M) * S = G + 1 := by
      dsimp [G, anisoRegMatrix, S, M]; rw [Matrix.mul_add, Matrix.add_mul, hSM]
    rw [show A + B + δ • 1 = A + M by dsimp [M]; abel_nf,
      show (A + M)⁻¹ = (S * S⁻¹) * (A + M)⁻¹ * (S⁻¹ * S) by
        rw [Matrix.mul_nonsing_inv _ hS_unit, Matrix.nonsing_inv_mul _ hS_unit,
          Matrix.one_mul, Matrix.mul_one],
      show (G + 1)⁻¹ = S⁻¹ * (A + M)⁻¹ * S⁻¹ by
        rw [← hG1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc]
  set U := (hG.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  set lam := hG.isHermitian.eigenvalues
  obtain ⟨hUtU, hUUt, hG_spec⟩ := unitary_spectral_real hG.isHermitian
  let d1 : Fin p → ℝ := fun i ↦ lam i / (lam i + 1)
  have hchar_J : (jacobiRegMatrix δ A B).charpoly = (Matrix.diagonal d1).charpoly := by
    rw [jacobiRegMatrix_def, hAM_inv, Matrix.mul_assoc, Matrix.charpoly_mul_comm (CFC.sqrt A) _,
      Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self _ hA.nonneg,
      show S * (G + 1)⁻¹ * S * A = (S * (G + 1)⁻¹) * (S * A) by simp only [Matrix.mul_assoc],
      Matrix.charpoly_mul_comm, show (S * A) * (S * (G + 1)⁻¹) = G * (G + 1)⁻¹ by
        simp only [G, anisoRegMatrix, S, M, Matrix.mul_assoc],
      show (G + 1)⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i + 1)⁻¹) * Uᵀ from hG_spec ▸ by
        simpa using inv_unitary_conj_diagonal_shift hUtU hUUt 1
          fun i ↦ by linarith [hG.eigenvalues_nonneg i],
      show G = U * Matrix.diagonal lam * Uᵀ from hG_spec,
      show U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i ↦ (lam i + 1)⁻¹) * Uᵀ) =
        U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (lam i + 1)⁻¹) * Uᵀ) by
          simp only [Matrix.mul_assoc],
      hUtU, Matrix.mul_one, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUtU, Matrix.mul_one,
      Matrix.diagonal_mul_diagonal]
    congr 2
  have hchar_G : G.charpoly = (Matrix.diagonal lam).charpoly := by
    rw [hG_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have h1z := im_ne_zero_sub_one hz; have hζ := im_div_one_sub_ne_zero hz
  rw [resolventTransform_eq_sum_of_charpoly_diagonal (isHermitian_jacobiRegMatrix hA hB hδ) d1
      hchar_J hz,
    resolventTransform_eq_sum_of_charpoly_diagonal (isHermitian_anisoRegMatrix hA hB hδ) lam
      hchar_G hζ,
    Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ show ((d1 i : ℂ) - z)⁻¹ =
        (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 * ((lam i : ℂ) - z / (1 - z))⁻¹ by
      dsimp only [d1]; push_cast
      exact resolvent_div_one_add (by exact_mod_cast (by linarith [hG.eigenvalues_nonneg i] :
        lam i + 1 ≠ 0)) h1z (im_ne_zero_ofReal_sub hζ (lam i)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos (Classical.arbitrary (Fin p))).ne'
  field_simp [hp_c]

open scoped Matrix.Norms.L2Operator in
/-- Deterministic `δ`-regularization bound between `jacobiGramMatrix A B` and
`jacobiRegMatrix δ A B` when `A + B` is positive definite. -/
theorem norm_resolventTransform_jacobiGramMatrix_sub_jacobiRegMatrix_le {p : ℕ}
    [Nonempty (Fin p)] {δ : ℝ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A + B).PosDef) (hδ : 0 < δ)
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform ((jacobiGramMatrix A B).spectralMeasure
        (isHermitian_jacobiGramMatrix hA hB) : Measure ℝ) z -
      resolventTransform ((jacobiRegMatrix δ A B).spectralMeasure
        (isHermitian_jacobiRegMatrix hA hB hδ) : Measure ℝ) z‖ ≤
      |z.im|⁻¹ ^ 2 * ((p : ℝ)⁻¹ * (δ • (A + B + δ • 1)⁻¹).trace) := by
  let S₀ := A + B; set U := (hAB.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  set lam := hAB.isHermitian.eigenvalues; have hlam_pos : ∀ i, 0 < lam i := hAB.eigenvalues_pos
  obtain ⟨hUtU, hUUt, hS₀_spec⟩ := unitary_spectral_real hAB.isHermitian
  have hSδ_inv : (S₀ + δ • 1)⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i + δ)⁻¹) * Uᵀ :=
    show (A + B + δ • 1)⁻¹ = _ from
      hS₀_spec ▸ inv_unitary_conj_diagonal_shift hUtU hUUt δ fun i ↦ by linarith [hlam_pos i]
  let d : Fin p → ℝ := fun i ↦ δ * ((lam i)⁻¹ * (lam i + δ)⁻¹)
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ mul_nonneg hδ.le (mul_nonneg (inv_nonneg.mpr (hlam_pos i).le)
    (inv_nonneg.mpr (by linarith [hlam_pos i])))
  have hdiff_inv : S₀⁻¹ - (S₀ + δ • 1)⁻¹ = U * Matrix.diagonal d * Uᵀ := by
    rw [show S₀⁻¹ = U * Matrix.diagonal (fun i ↦ (lam i)⁻¹) * Uᵀ from show (A + B)⁻¹ = _ from
        hS₀_spec ▸ inv_unitary_conj_diagonal hUtU hUUt fun i ↦ (hlam_pos i).ne',
      hSδ_inv, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub,
      show (fun i ↦ (lam i)⁻¹ - (lam i + δ)⁻¹) = d from funext fun i ↦ by
        dsimp [d]; field_simp [(hlam_pos i).ne', (by linarith [hlam_pos i] : 0 < lam i + δ).ne']
        ring]
  let Δ := jacobiGramMatrix A B - jacobiRegMatrix δ A B
  have hΔ_eq : Δ = CFC.sqrt A * (U * Matrix.diagonal d * Uᵀ) * CFC.sqrt A := by
    simp [Δ, jacobiGramMatrix, jacobiRegMatrix, S₀, ← hdiff_inv, Matrix.mul_sub, Matrix.sub_mul]
  have hΔ_psd : Δ.PosSemidef := by
    have hd_psd : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_diagonal_real d) fun x ↦ by
        simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
        exact Finset.sum_nonneg fun j _ ↦ by nlinarith [sq_nonneg (x j), hd_nn j]
    rw [hΔ_eq]; refine posSemidef_cfc_sqrt_conj A ?_
    rw [← Matrix.transpose_transpose U, ← Matrix.conjTranspose_eq_transpose_of_trivial Uᵀ]
    exact hd_psd.conjTranspose_mul_mul_same Uᵀ
  have hΔ_tr_le : Δ.trace ≤ (δ • (A + B + δ • 1)⁻¹).trace := by
    have hcyc : Δ.trace = ∑ i, (Uᵀ * A * U) i i * d i := by
      rw [hΔ_eq, hA.trace_sqrt_mul_mul_sqrt, show (U * Matrix.diagonal d * Uᵀ * A).trace =
        (Uᵀ * A * U * Matrix.diagonal d).trace from by
          simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm (U * Matrix.diagonal d) (Uᵀ * A)]
      simp [Matrix.trace, Matrix.mul_diagonal]
    have hAtil_le : ∀ i, (Uᵀ * A * U) i i ≤ lam i := fun i ↦ by
      have hB_nn : 0 ≤ (Uᵀ * B * U) i i := (by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial U]
        exact hB.conjTranspose_mul_mul_same U : (Uᵀ * B * U).PosSemidef).diag_nonneg
      have h1 : Uᵀ * A * U + Uᵀ * B * U = Matrix.diagonal lam := by
        rw [← Matrix.add_mul, ← Matrix.mul_add, hS₀_spec, show Uᵀ * (U * Matrix.diagonal lam * Uᵀ) *
          U = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) by simp only [Matrix.mul_assoc],
          hUtU, Matrix.one_mul, Matrix.mul_one]
      linarith [show (Uᵀ * A * U) i i + (Uᵀ * B * U) i i = lam i from
        by simpa [Matrix.add_apply] using congrFun (congrFun h1 i) i]
    rw [hcyc, show (δ • (A + B + δ • 1)⁻¹).trace = ∑ i, δ * (lam i + δ)⁻¹ by
      change (δ • (S₀ + δ • 1)⁻¹).trace = _
      rw [Matrix.trace_smul, hSδ_inv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU,
        Matrix.one_mul, Matrix.trace_diagonal, smul_eq_mul, Finset.mul_sum]]
    exact Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (hAtil_le i) (hd_nn i)).trans_eq
      (by dsimp [d]; field_simp [(hlam_pos i).ne'])
  let J₀c := (jacobiGramMatrix A B).map Complex.ofReal
  let Jδc := (jacobiRegMatrix δ A B).map Complex.ofReal
  have hJ₀c := isHermitian_map_ofReal (isHermitian_jacobiGramMatrix hA hB)
  have hJδc := isHermitian_map_ofReal (isHermitian_jacobiRegMatrix hA hB hδ)
  let R₀ := (J₀c - z • 1)⁻¹; let Rδ := (Jδc - z • 1)⁻¹
  set V_r := (hΔ_psd.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  set mu := hΔ_psd.isHermitian.eigenvalues
  obtain ⟨hVtV, _, hsr⟩ := unitary_spectral_real hΔ_psd.isHermitian
  let V : Matrix (Fin p) (Fin p) ℂ := V_r.map Complex.ofReal
  have hV_unit : Vᴴ * V = 1 := by
    ext i j; have hij := congrArg Complex.ofReal (congrFun (congrFun hVtV i) j)
    by_cases heq : i = j <;> simpa [V, V_r, Matrix.mul_apply, Matrix.one_apply, heq] using hij
  have hV_norm : ‖V‖ ≤ 1 := by
    have h1 : ‖Vᴴ * V‖ ≤ 1 := by rw [hV_unit]; exact Matrix.l2_opNorm_one_le
    rw [show Vᴴ * V = star V * V from rfl, CStarRing.norm_star_mul_self] at h1
    nlinarith [norm_nonneg V, sq_nonneg (‖V‖ - 1)]
  have hW_le : ‖Vᴴ * Rδ * R₀ * V‖ ≤ |z.im|⁻¹ ^ 2 := by
    have hVh : ‖Vᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hV_norm
    have hn (M : Matrix (Fin p) (Fin p) ℂ) : 0 ≤ ‖M‖ := norm_nonneg M
    have hRδ : ‖Rδ‖ ≤ |z.im|⁻¹ := by simpa using hJδc.l2_opNorm_inv_sub_smul_one_le hz
    have hR₀ : ‖R₀‖ ≤ |z.im|⁻¹ := by simpa using hJ₀c.l2_opNorm_inv_sub_smul_one_le hz
    refine (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans <|
      mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hVh hRδ (hn _) zero_le_one))
        hR₀ (hn _) (by positivity)) hV_norm (hn _) (by positivity)).trans_eq (by ring)
  have htr_norm : ‖(R₀ - Rδ).trace‖ ≤ |z.im|⁻¹ ^ 2 * Δ.trace := by
    let Δc := Δ.map Complex.ofReal; let Dc := Matrix.diagonal (fun i ↦ (mu i : ℂ))
    have hres_diff : R₀ - Rδ = -(R₀ * Δc * Rδ) := by
      have h := hJ₀c.inv_sub_smul_one_sub_inv_sub_smul_one hJδc hz hz
      simp only [sub_self, zero_smul, add_zero] at h
      rw [h, show Jδc - J₀c = -Δc by ext i j; simp [J₀c, Jδc, Δ, Δc], Matrix.mul_neg,
        Matrix.neg_mul]
    have hΔc_spec : Δc = V * Dc * Vᴴ := by
      ext i j; simpa [Δc, Dc, V, V_r, mu, Matrix.mul_apply, Matrix.diagonal_apply] using
        congrArg Complex.ofReal (congrFun (congrFun hsr i) j)
    have hcyc : (R₀ * (V * Dc * Vᴴ) * Rδ).trace = (Vᴴ * Rδ * R₀ * V * Dc).trace := by
      rw [show R₀ * (V * Dc * Vᴴ) * Rδ = (R₀ * V * Dc) * (Vᴴ * Rδ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [hres_diff, Matrix.trace_neg, norm_neg, hΔc_spec, hcyc, show (Vᴴ * Rδ * R₀ * V * Dc).trace =
        ∑ i, (Vᴴ * Rδ * R₀ * V) i i * (mu i : ℂ) by simp [Dc, Matrix.trace, Matrix.mul_diagonal],
      hΔ_psd.isHermitian.trace_eq_sum_eigenvalues, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hmu_nn : 0 ≤ mu i := hΔ_psd.eigenvalues_nonneg i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmu_nn]
    exact mul_le_mul_of_nonneg_right ((Matrix.norm_apply_le_l2_opNorm _ i i).trans hW_le) hmu_nn
  rw [resolventTransform_spectralMeasure_real (isHermitian_jacobiGramMatrix hA hB) hz,
    resolventTransform_spectralMeasure_real (isHermitian_jacobiRegMatrix hA hB hδ) hz]
  change ‖((Fintype.card (Fin p) : ℕ) : ℂ)⁻¹ * R₀.trace -
    ((Fintype.card (Fin p) : ℕ) : ℂ)⁻¹ * Rδ.trace‖ ≤ _
  rw [← mul_sub, ← Matrix.trace_sub, norm_mul, norm_inv, Fintype.card_fin, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (htr_norm.trans (mul_le_mul_of_nonneg_left hΔ_tr_le
    (sq_nonneg _))) (inv_nonneg.mpr p.cast_nonneg)).trans_eq (by ring)

end MatrixResolventReductions

end Papers.arxiv_2201_07621

end
