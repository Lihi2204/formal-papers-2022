module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.CharacteristicRoots
public import Papers.arxiv_2206_03133.KernelConvolution
public import Papers.arxiv_2206_03133.Linearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Laplace Transform Relations for Delay Solutions and the Fundamental Kernel

Formalization of the Laplace-transform algebraic identity `\eqref{Laplaced}` from Section 6 and
the corresponding kernel identity `h(s) * \hat{\mathfrak{K}}(s) = 1` from
Section 9 of Niko Sauer, *"Epidemics: towards understanding undulation and
decay"*, `arXiv:2206.03133v1`, in Lean with standard Lean axioms.

## Main declarations

* `integrableOn_cexp_neg_mul_linearDelaySol`: exponential Laplace integrability of solutions to
  the homogeneous linear delay equation for `c * exp b - b < s.re`.
* `charQuasiPoly_mul_laplaceTransform`: Laplace transform relation `\eqref{Laplaced}`,
  `h(s) * \hat{f}(s) = H(s)`.
* `integrableOn_cexp_neg_mul_delayKernel`, `charQuasiPoly_mul_laplaceTransform_delayKernel`:
  exponential Laplace integrability and identity `h(s) * \hat{\mathfrak{K}}(s) = 1` for the
  fundamental delay kernel `\mathfrak{K}`.

## Source correspondence

* Section 6 (`\eqref{Laplaced}`): `integrableOn_cexp_neg_mul_linearDelaySol`,
  `charQuasiPoly_mul_laplaceTransform`.
* Section 9 (`\eqref{def_kernel}`): `integrableOn_cexp_neg_mul_delayKernel`,
  `charQuasiPoly_mul_laplaceTransform_delayKernel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Laplace Transform Relation `\eqref{Laplaced}` -/

private lemma linearDelayInitNorm_nonneg {b c : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ} :
    0 ≤ linearDelayInitNorm b c φ := by
  rw [linearDelayInitNorm_def]
  have hint : 0 ≤ ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s| :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  positivity

private lemma integrableOn_cexp_neg_mul_of_exp_bound {g : ℝ → ℝ} {σ₀ C : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (_hC : 0 ≤ C)
    (hg_bd : ∀ t ≥ 0, |g t| ≤ C * Real.exp (σ₀ * t)) {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0) := by
  have hα : 0 < s.re - σ₀ := sub_pos.mpr hs
  have hexp_int : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s.re - σ₀) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    exact Complex.continuous_ofReal.comp_continuousOn (hg_cont.mono Ioi_subset_Ici_self)
  refine hexp_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    show (-s * (t : ℂ)).re = -s.re * t by simp]
  calc Real.exp (-s.re * t) * |g t|
      ≤ Real.exp (-s.re * t) * (C * Real.exp (σ₀ * t)) :=
        mul_le_mul_of_nonneg_left (hg_bd t ht0) (Real.exp_pos _).le
    _ = C * Real.exp (-(s.re - σ₀) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Exponential integrability of `t ↦ exp(-s * t) * f(t)` on `(0, ∞)` for solutions of the
homogeneous linear delay equation when `c * exp b - b < s.re`. -/
theorem integrableOn_cexp_neg_mul_linearDelaySol {b c : ℝ} (hc : 0 ≤ c)
    {φ f : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    (hf : IsNonHomLinearDelaySol b c φ (fun _ ↦ 0) f)
    {s : ℂ} (hs : c * Real.exp b - b < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0) :=
  integrableOn_cexp_neg_mul_of_exp_bound
    (hf.continuousOn.mono (Ici_subset_Ici.mpr (by norm_num)))
    (linearDelayInitNorm_nonneg hc)
    (fun _ ht ↦ homLinearDelay_bound hc hφ hf ht) hs

private lemma intervalIntegral_cexp_neg_mul_shift_sub_one {s : ℂ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici (-1))) {T : ℝ} (hT : 1 ≤ T) :
    (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f (t - 1) : ℂ)) =
      Complex.exp (-s) * (∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (f u : ℂ)) +
        Complex.exp (-s) * (∫ u in (0 : ℝ)..(T - 1), Complex.exp (-s * (u : ℂ)) * (f u : ℂ)) := by
  have hrew :
      (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f (t - 1) : ℂ)) =
        ∫ t in (0 : ℝ)..T, Complex.exp (-s * ((t - 1 + 1 : ℝ) : ℂ)) * (f (t - 1) : ℂ) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ Complex.exp (-s * ((u + 1 : ℝ) : ℂ)) * (f u : ℂ)) 1 (a := 0) (b := T)
  have hcongr :
      (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f (t - 1) : ℂ)) =
        ∫ u in (-1 : ℝ)..(T - 1),
          Complex.exp (-s) * (Complex.exp (-s * (u : ℂ)) * (f u : ℂ)) := by
    rw [hrew, hshift, zero_sub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : Complex.exp (-s * ((u + 1 : ℝ) : ℂ)) =
        Complex.exp (-s) * Complex.exp (-s * (u : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, mul_assoc]
  have hint_all :
      ContinuousOn (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (f u : ℂ)) (Icc (-1) (T - 1)) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_continuousOn (hf_cont.mono Icc_subset_Ici_self))
  have h1 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (f u : ℂ))
      volume (-1) 0 :=
    (hint_all.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by norm_num)
  have h2 : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) * (f u : ℂ))
      volume 0 (T - 1) :=
    (hint_all.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc (by linarith)
  rw [hcongr, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2, mul_add]

private lemma tendsto_intervalIntegral_cexp_neg_mul_Ioi {g : ℝ → ℝ} {s : ℂ}
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (g t : ℂ))
      atTop (𝓝 (LaplaceTransform.laplaceTransform g s)) := by
  rw [LaplaceTransform.laplaceTransform_def]
  exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id

private lemma tendsto_intervalIntegral_cexp_neg_mul_sub_one_Ioi {g : ℝ → ℝ} {s : ℂ}
    (hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..(T - 1), Complex.exp (-s * (t : ℂ)) * (g t : ℂ))
      atTop (𝓝 (LaplaceTransform.laplaceTransform g s)) := by
  rw [LaplaceTransform.laplaceTransform_def]
  exact intervalIntegral_tendsto_integral_Ioi 0 hint
    (tendsto_atTop_add_const_right atTop (-1) tendsto_id)

private lemma tendsto_cexp_neg_mul_of_exp_bound {g : ℝ → ℝ} {σ₀ C : ℝ}
    (_hC : 0 ≤ C) (hg_bd : ∀ t ≥ 0, |g t| ≤ C * Real.exp (σ₀ * t)) {s : ℂ} (hs : σ₀ < s.re) :
    Tendsto (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ)) * (g T : ℂ)) atTop (𝓝 0) := by
  have hα : 0 < s.re - σ₀ := sub_pos.mpr hs
  have hexp0 : Tendsto (fun T : ℝ ↦ C * Real.exp (-(s.re - σ₀) * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    show (-s * (T : ℂ)).re = -s.re * T by simp]
  calc Real.exp (-s.re * T) * |g T|
      ≤ Real.exp (-s.re * T) * (C * Real.exp (σ₀ * T)) :=
        mul_le_mul_of_nonneg_left (hg_bd T hT) (Real.exp_pos _).le
    _ = C * Real.exp (-(s.re - σ₀) * T) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Laplace transform equation (`\eqref{Laplaced}`):**
For `0 ≤ c`, continuous initial history `φ` on `[-1, 0]`, homogeneous solution `f` of
`f'(t) + b f(t) + c f(t - 1) = 0`, and `s : ℂ` with `c * exp b - b < s.re`:
`h(s) * \hat{f}(s) = H(s)`, where `h = charQuasiPoly b c` and `H = laplaceInitTerm b c φ`. -/
theorem charQuasiPoly_mul_laplaceTransform {b c : ℝ} (hc : 0 ≤ c)
    {φ f : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    (hf : IsNonHomLinearDelaySol b c φ (fun _ ↦ 0) f)
    {s : ℂ} (hs : c * Real.exp b - b < s.re) :
    charQuasiPoly b c s * LaplaceTransform.laplaceTransform f s = laplaceInitTerm b c φ s := by
  have hint := integrableOn_cexp_neg_mul_linearDelaySol hc hφ hf hs
  have ht1 := tendsto_intervalIntegral_cexp_neg_mul_Ioi hint
  have ht2 := tendsto_intervalIntegral_cexp_neg_mul_sub_one_Ioi hint
  have ht3 := tendsto_cexp_neg_mul_of_exp_bound
    (linearDelayInitNorm_nonneg hc) (fun _ ht ↦ homLinearDelay_bound hc hφ hf ht) hs
  have hlim :
      Tendsto
        (fun T : ℝ ↦
          (s + (b : ℂ)) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) +
            (c : ℂ) * Complex.exp (-s) *
              (∫ t in (0 : ℝ)..(T - 1), Complex.exp (-s * (t : ℂ)) * (f t : ℂ)))
        atTop (𝓝 (charQuasiPoly b c s * LaplaceTransform.laplaceTransform f s)) := by
    have h0 := ((tendsto_const_nhds (x := s + (b : ℂ))).mul ht1).add
      ((tendsto_const_nhds (x := (c : ℂ) * Complex.exp (-s))).mul ht2)
    have hlim_eq :
        (s + (b : ℂ)) * LaplaceTransform.laplaceTransform f s +
            (c : ℂ) * Complex.exp (-s) * LaplaceTransform.laplaceTransform f s =
          charQuasiPoly b c s * LaplaceTransform.laplaceTransform f s := by
      rw [charQuasiPoly_apply]; ring
    rw [← hlim_eq]
    exact h0.congr fun T ↦ by ring
  have hev :
      ∀ᶠ T : ℝ in atTop,
        (s + (b : ℂ)) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) +
          (c : ℂ) * Complex.exp (-s) *
            (∫ t in (0 : ℝ)..(T - 1), Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) =
          laplaceInitTerm b c φ s - Complex.exp (-s * (T : ℂ)) * (f T : ℂ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hu_cont : ContinuousOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) (uIcc 0 T) :=
      Continuous.continuousOn (by fun_prop)
    have hv_cont : ContinuousOn (fun t : ℝ ↦ (f t : ℂ)) (uIcc 0 T) := by
      rw [uIcc_of_le (by linarith)]
      exact Complex.continuous_ofReal.comp_continuousOn
        (hf.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))
    have huu' : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
          (-s * Complex.exp (-s * (t : ℂ))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s * 1) t :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (-s)
      refine hlin.cexp.congr_deriv (by ring)
    have hvv' : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
        HasDerivAt (fun x : ℝ ↦ (f x : ℂ)) ((-b * f t - c * f (t - 1) : ℝ) : ℂ) t := by
      intro t ht
      rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      have hfd := hf.hasDerivAt ht.1
      have hcmp : HasDerivAt (fun x : ℝ ↦ (f x : ℂ))
          (((0 - b * f t - c * f (t - 1) : ℝ) : ℂ)) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hfd
      convert hcmp using 2
      ring
    have hu'_int : IntervalIntegrable (fun t : ℝ ↦ -s * Complex.exp (-s * (t : ℂ))) volume 0 T :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hv'_int : IntervalIntegrable
        (fun t : ℝ ↦ ((-b * f t - c * f (t - 1) : ℝ) : ℂ)) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine (continuousOn_const.mul (hf.continuousOn.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))).sub
        (continuousOn_const.mul ?_)
      exact hf.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ by change -1 ≤ t - 1; linarith [ht.1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont huu' hvv' hu'_int hv'_int
    have hshift := intervalIntegral_cexp_neg_mul_shift_sub_one (s := s) hf.continuousOn hT
    have hinit_int :
        (∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (f u : ℂ)) =
          ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hu
      rw [hf.init_eq hu]
    have hf0_eq : f 0 = φ 0 := hf.init_eq ⟨by norm_num, le_rfl⟩
    have h_lhs_split :
        (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * ((-b * f t - c * f (t - 1) : ℝ) : ℂ)) =
          -(b : ℂ) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) -
            (c : ℂ) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f (t - 1) : ℂ)) := by
      have hi1 : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (-(b : ℂ) * (f t : ℂ))) volume 0 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith)]
        exact (Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (hf.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))))
      have hi2 : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((c : ℂ) * (f (t - 1) : ℂ))) volume 0 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith)]
        refine (Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (hf.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
              fun t ht ↦ by change -1 ≤ t - 1; linarith [ht.1])))
      have hsub_eq :
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((-b * f t - c * f (t - 1) : ℝ) : ℂ)) =
            fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (-(b : ℂ) * (f t : ℂ)) -
              Complex.exp (-s * (t : ℂ)) * ((c : ℂ) * (f (t - 1) : ℂ)) := by
        ext t; push_cast; ring
      rw [hsub_eq, intervalIntegral.integral_sub hi1 hi2]
      have hpull1 :
          (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (-(b : ℂ) * (f t : ℂ))) =
            -(b : ℂ) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
      have hpull2 :
          (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * ((c : ℂ) * (f (t - 1) : ℂ))) =
            (c : ℂ) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f (t - 1) : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
      rw [hpull1, hpull2]
    have hpull_s :
        (∫ t in (0 : ℝ)..T, -s * Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) =
          -s * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [h_lhs_split, hpull_s, hshift, hinit_int] at hibp
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hf0_eq] at hibp
    rw [laplaceInitTerm_apply]
    linear_combination -hibp
  have hlim2 :
      Tendsto (fun T : ℝ ↦ laplaceInitTerm b c φ s - Complex.exp (-s * (T : ℂ)) * (f T : ℂ))
        atTop (𝓝 (laplaceInitTerm b c φ s)) := by
    simpa using (tendsto_const_nhds (x := laplaceInitTerm b c φ s)).sub ht3
  exact tendsto_nhds_unique (hlim.congr' hev) hlim2

private lemma delayKernel_exp_bound {b c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ≥ 0, |delayKernel b c t| ≤ C * Real.exp (max (c * Real.exp b - b) 0 * t) := by
  let φK : ℝ → ℝ := fun u ↦ Real.exp (-b * (u + 1))
  have hφK : ContinuousOn φK (Icc (-1) 0) := by fun_prop
  set C₀ := linearDelayInitNorm b c φK
  have hC₀ : 0 ≤ C₀ := linearDelayInitNorm_nonneg hc
  set σ₀ := max (c * Real.exp b - b) 0
  have hσ₀ : 0 ≤ σ₀ := le_max_right _ _
  refine ⟨max C₀ 1, by positivity, fun t ht ↦ ?_⟩
  rcases le_total t 1 with ht1 | ht1
  · rw [delayKernel_of_mem_Icc b c ⟨ht, ht1⟩, abs_of_pos (Real.exp_pos _)]
    rcases le_total 0 b with hb0 | hb0
    · have hexp1 : Real.exp (-b * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hexp2 : (1 : ℝ) ≤ Real.exp (σ₀ * t) := Real.one_le_exp (mul_nonneg hσ₀ ht)
      calc Real.exp (-b * t) ≤ 1 := hexp1
        _ ≤ 1 * Real.exp (σ₀ * t) := by linarith
        _ ≤ max C₀ 1 * Real.exp (σ₀ * t) := by gcongr; exact le_max_right _ _
    · have hle : -b * t ≤ σ₀ * t := by
        have h1 : c * Real.exp b - b ≤ σ₀ := le_max_left _ _
        have h2 : 0 ≤ c * Real.exp b := mul_nonneg hc (Real.exp_pos b).le
        nlinarith
      calc Real.exp (-b * t) ≤ Real.exp (σ₀ * t) := Real.exp_le_exp.mpr hle
        _ = 1 * Real.exp (σ₀ * t) := (one_mul _).symm
        _ ≤ max C₀ 1 * Real.exp (σ₀ * t) := by gcongr; exact le_max_right _ _
  · rw [delayKernel_of_nonneg b c ht]
    have hsol := isNonHomLinearDelaySol_linearDelaySol (b := b) (c := c) hφK
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
    have hbd := homLinearDelay_bound hc hφK hsol (by linarith : 0 ≤ t - 1)
    have hle : (c * Real.exp b - b) * (t - 1) ≤ σ₀ * t := by
      have h1 : c * Real.exp b - b ≤ σ₀ := le_max_left _ _
      nlinarith
    calc |linearDelaySol b c φK (fun _ ↦ 0) (t - 1)|
        ≤ C₀ * Real.exp ((c * Real.exp b - b) * (t - 1)) := hbd
      _ ≤ C₀ * Real.exp (σ₀ * t) := by gcongr
      _ ≤ max C₀ 1 * Real.exp (σ₀ * t) := by gcongr; exact le_max_left _ _

/-- Exponential integrability of `t ↦ exp(-s * t) * delayKernel b c t` on `(0, ∞)` when
`max (c * exp b - b) 0 < s.re`. -/
theorem integrableOn_cexp_neg_mul_delayKernel {b c : ℝ} (hc : 0 ≤ c)
    {s : ℂ} (hs : max (c * Real.exp b - b) 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) (Ioi 0) := by
  obtain ⟨C, hC, hbd⟩ := delayKernel_exp_bound hc
  exact integrableOn_cexp_neg_mul_of_exp_bound (delayKernel_continuousOn b c) hC hbd hs

/-- Laplace transform of the fundamental delay kernel `\mathfrak{K}` (`\eqref{def_kernel}`):
`h(s) * \hat{\mathfrak{K}}(s) = 1` for all `s : ℂ` with `max (c * exp b - b) 0 < s.re`. -/
theorem charQuasiPoly_mul_laplaceTransform_delayKernel {b c : ℝ} (hc : 0 ≤ c)
    {s : ℂ} (hs : max (c * Real.exp b - b) 0 < s.re) :
    charQuasiPoly b c s * LaplaceTransform.laplaceTransform (delayKernel b c) s = 1 := by
  obtain ⟨C, hC, hbd⟩ := delayKernel_exp_bound hc
  have hint := integrableOn_cexp_neg_mul_delayKernel hc hs
  have ht1 := tendsto_intervalIntegral_cexp_neg_mul_Ioi hint
  have ht2 := tendsto_intervalIntegral_cexp_neg_mul_sub_one_Ioi hint
  have ht3 := tendsto_cexp_neg_mul_of_exp_bound hC hbd hs
  have hlim :
      Tendsto
        (fun T : ℝ ↦
          (s + (b : ℂ)) *
              (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) +
            (c : ℂ) * Complex.exp (-s) *
              (∫ t in (0 : ℝ)..(T - 1), Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)))
        atTop
        (𝓝 (charQuasiPoly b c s * LaplaceTransform.laplaceTransform (delayKernel b c) s)) := by
    have h0 := ((tendsto_const_nhds (x := s + (b : ℂ))).mul ht1).add
      ((tendsto_const_nhds (x := (c : ℂ) * Complex.exp (-s))).mul ht2)
    have hlim_eq :
        (s + (b : ℂ)) * LaplaceTransform.laplaceTransform (delayKernel b c) s +
            (c : ℂ) * Complex.exp (-s) *
              LaplaceTransform.laplaceTransform (delayKernel b c) s =
          charQuasiPoly b c s * LaplaceTransform.laplaceTransform (delayKernel b c) s := by
      rw [charQuasiPoly_apply]; ring
    rw [← hlim_eq]
    exact h0.congr fun T ↦ by ring
  have hev :
      ∀ᶠ T : ℝ in atTop,
        (s + (b : ℂ)) *
            (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) +
          (c : ℂ) * Complex.exp (-s) *
            (∫ t in (0 : ℝ)..(T - 1), Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) =
          1 - Complex.exp (-s * (T : ℂ)) * (delayKernel b c T : ℂ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hK_cont : ContinuousOn (fun t : ℝ ↦ (delayKernel b c t : ℂ)) (Ici 0) :=
      Complex.continuous_ofReal.comp_continuousOn (delayKernel_continuousOn b c)
    have hu_cont : ∀ p q : ℝ,
        ContinuousOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) (uIcc p q) := fun p q ↦
      Continuous.continuousOn (by fun_prop)
    have huu' : ∀ p q : ℝ, ∀ t ∈ Ioo (min p q) (max p q),
        HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
          (-s * Complex.exp (-s * (t : ℂ))) t := by
      intro p q t _
      have hlin : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s * 1) t :=
        (Complex.ofRealCLM.hasDerivAt).const_mul (-s)
      refine hlin.cexp.congr_deriv (by ring)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (hu_cont 0 1) (by rw [uIcc_of_le zero_le_one]; exact hK_cont.mono Icc_subset_Ici_self)
      (huu' 0 1)
      (fun t ht ↦ by
        rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
        have hd := delayKernel_hasDerivAt_Ioo b c ht
        have hzero : delayKernel b c (t - 1) = 0 := delayKernel_of_neg b c (by linarith [ht.2])
        have hcmp : HasDerivAt (fun x : ℝ ↦ (delayKernel b c x : ℂ))
            (((-b * delayKernel b c t : ℝ) : ℂ)) t := by
          refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
          rw [hzero]; simp [mul_zero, sub_zero]
        exact hcmp)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        exact (continuousOn_const (c := -b)).mul
          ((delayKernel_continuousOn b c).mono Icc_subset_Ici_self))
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (hu_cont 1 T)
      (by
        rw [uIcc_of_le hT]
        exact hK_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))
      (huu' 1 T)
      (fun t ht ↦ by
        rw [min_eq_left hT, max_eq_right hT] at ht
        have hcmp : HasDerivAt (fun x : ℝ ↦ (delayKernel b c x : ℂ))
            (((-b * delayKernel b c t - c * delayKernel b c (t - 1) : ℝ) : ℂ)) t :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
            (delayKernel_hasDerivAt_gt_one b c ht.1)
        exact hcmp)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
      (by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT]
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine ((continuousOn_const (c := -b)).mul ((delayKernel_continuousOn b c).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one)))).sub
          ((continuousOn_const (c := c)).mul ?_)
        exact (delayKernel_continuousOn b c).comp (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ by change 0 ≤ t - 1; linarith [ht.1])
    have hi_0T :
        IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ))
          volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hexp_cont : Continuous (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) := by fun_prop
      have hcont : ContinuousOn
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) (Icc 0 T) :=
        (hexp_cont.continuousOn.mono (subset_univ _)).mul (hK_cont.mono Icc_subset_Ici_self)
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi_01 :
        IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ))
          volume 0 1 := by
      refine hi_0T.mono_set ?_
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hT
    have hi_1T :
        IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ))
          volume 1 T := by
      refine hi_0T.mono_set ?_
      rw [uIcc_of_le hT, uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_left zero_le_one
    have hadj_K := intervalIntegral.integral_add_adjacent_intervals hi_01 hi_1T
    have hshift :
        (∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c (t - 1) : ℂ)) =
          Complex.exp (-s) *
            ∫ u in (0 : ℝ)..(T - 1), Complex.exp (-s * (u : ℂ)) * (delayKernel b c u : ℂ) := by
      have hs1 := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ Complex.exp (-s * ((u + 1 : ℝ) : ℂ)) * (delayKernel b c u : ℂ)) 1
        (a := 1) (b := T)
      have hs1' :
          (∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c (t - 1) : ℂ)) =
            ∫ u in (0 : ℝ)..(T - 1),
              Complex.exp (-s * ((u + 1 : ℝ) : ℂ)) * (delayKernel b c u : ℂ) := by
        simpa [sub_self, sub_add_cancel] using hs1
      rw [hs1', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hexp : Complex.exp (-s * ((u + 1 : ℝ) : ℂ)) =
          Complex.exp (-s) * Complex.exp (-s * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, mul_assoc]
    have hsplit1 :
        (∫ t in (0 : ℝ)..1, Complex.exp (-s * (t : ℂ)) * ((-b * delayKernel b c t : ℝ) : ℂ)) =
          -(b : ℂ) * ∫ t in (0 : ℝ)..1, Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; push_cast; ring
    have hsplit2 :
        (∫ t in (1 : ℝ)..T,
            Complex.exp (-s * (t : ℂ)) *
              ((-b * delayKernel b c t - c * delayKernel b c (t - 1) : ℝ) : ℂ)) =
          -(b : ℂ) * (∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) -
            (c : ℂ) *
              ∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c (t - 1) : ℂ) := by
      have j1 : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (-(b : ℂ) * (delayKernel b c t : ℂ)))
          volume 1 T := by
        convert hi_1T.const_mul (-(b : ℂ)) using 1; ext t; ring
      have j2 : IntervalIntegrable
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((c : ℂ) * (delayKernel b c (t - 1) : ℂ)))
          volume 1 T := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hT]
        refine (Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            ((delayKernel_continuousOn b c).comp (continuous_id.sub continuous_const).continuousOn
              fun t ht ↦ by change 0 ≤ t - 1; linarith [ht.1])))
      have hsub_eq :
          (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
              ((-b * delayKernel b c t - c * delayKernel b c (t - 1) : ℝ) : ℂ)) =
            fun t : ℝ ↦
              Complex.exp (-s * (t : ℂ)) * (-(b : ℂ) * (delayKernel b c t : ℂ)) -
                Complex.exp (-s * (t : ℂ)) * ((c : ℂ) * (delayKernel b c (t - 1) : ℂ)) := by
        ext t; push_cast; ring
      rw [hsub_eq, intervalIntegral.integral_sub j1 j2]
      have p1 :
          (∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (-(b : ℂ) * (delayKernel b c t : ℂ))) =
            -(b : ℂ) * ∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
      have p2 :
          (∫ t in (1 : ℝ)..T,
              Complex.exp (-s * (t : ℂ)) * ((c : ℂ) * (delayKernel b c (t - 1) : ℂ))) =
            (c : ℂ) *
              ∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c (t - 1) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
      rw [p1, p2]
    have hp1 :
        (∫ t in (0 : ℝ)..1, -s * Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) =
          -s * ∫ t in (0 : ℝ)..1, Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    have hp2 :
        (∫ t in (1 : ℝ)..T, -s * Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ)) =
          -s * ∫ t in (1 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (delayKernel b c t : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
    rw [hsplit1, hp1] at hibp1
    rw [hsplit2, hp2, hshift] at hibp2
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, delayKernel_zero,
      Complex.ofReal_one] at hibp1
    linear_combination -hibp1 - hibp2 - (s + (b : ℂ)) * hadj_K
  have hlim2 :
      Tendsto (fun T : ℝ ↦ 1 - Complex.exp (-s * (T : ℂ)) * (delayKernel b c T : ℂ))
        atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub ht3
  exact tendsto_nhds_unique (hlim.congr' hev) hlim2

end Papers.arxiv_2206_03133

end
