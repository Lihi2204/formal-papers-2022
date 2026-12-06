/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Karlsson, Massimiliano Pallich,
   "Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
   $\mathbb{Z}/n\mathbb{Z}$", arXiv:2209.03590, https://arxiv.org/abs/2209.03590. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2209_03590.Defs

import PaperLib.Analysis.Asymptotics.ZetaEulerMaclaurin
import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2209_03590.SineAsymptoticsEngine
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic

/-!
# Complex-Exponent Three-Term Sidi / Friedli–Karlsson Asymptotic Expansion

Proves `Papers.arxiv_2209_03590.sum_Ico_sin_cpow_neg_asymptotic` for complex $s$ with
$-1 < \mathrm{Re}(s) < 1$ (covering $s = 0$ and the critical strip), corresponding to the
3-term asymptotic expansion in Section 4 (`main.tex:316`) of Karlsson and Pallich
(`arXiv:2209.03590`), under standard Lean axioms.
-/

public section

open scoped Real BigOperators Topology Nat
open Complex Filter Set MeasureTheory Asymptotics

namespace Papers.arxiv_2209_03590

/-! ### 3. General 3-Term Sidi / Friedli–Karlsson Asymptotic Expansion (`-1 < Re(s) < 1`) -/

/-- Exact Beta–Gamma evaluation of $\int_0^1 (\sin(\pi x))^{-s}\,dx$ for $\mathrm{Re}(s) < 1$. -/
private lemma integral_sin_pi_cpow_neg {s : ℂ} (hs : s.re < 1) :
    IntervalIntegrable (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s)) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s) =
        ((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma (1 / 2 - s / 2) /
          Complex.Gamma (1 - s / 2) := by
  have hre_pos : 0 < (1 / 2 - s / 2).re := by simp; linarith
  have hhalf_int : IntervalIntegrable
      (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s)) volume 0 (1 / 2) := by
    have hdom_r : IntervalIntegrable (fun x : ℝ ↦ x ^ (-s.re)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    set C : ℝ := max 1 ((2 : ℝ) ^ (-s.re))
    have hC_nonneg : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
    have hdom : IntervalIntegrable (fun x : ℝ ↦ C * (x ^ (-s.re) + 1)) volume 0 (1 / 2) :=
      (hdom_r.add intervalIntegrable_const).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hdom ⊢
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s))
          (Ioo (0 : ℝ) (1 / 2)) := by
        intro x hx
        have hsin_pos : 0 < Real.sin (Real.pi * x) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
            (by nlinarith [Real.pi_pos, hx.2])
        have hslit : ((Real.sin (Real.pi * x) : ℝ) : ℂ) ∈ Complex.slitPlane :=
          Or.inl (by rw [Complex.ofReal_re]; exact hsin_pos)
        have hinner : Continuous (fun y : ℝ ↦ ((Real.sin (Real.pi * y) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        have hcp : ContinuousAt (fun z : ℂ ↦ z ^ (-s))
            ((fun y : ℝ ↦ ((Real.sin (Real.pi * y) : ℝ) : ℂ)) x) :=
          _root_.continuousAt_cpow_const hslit
        exact (ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (-s))
          (f := fun y : ℝ ↦ ((Real.sin (Real.pi * y) : ℝ) : ℂ))
          hcp hinner.continuousAt).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hsin_pos : 0 < Real.sin (Real.pi * x) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1)
          (by nlinarith [Real.pi_pos, hx.2])
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hsin_pos, Complex.neg_re]
      by_cases hs0 : 0 ≤ s.re
      · have h2x : 2 * x ≤ Real.sin (Real.pi * x) := by
          have h := Real.mul_le_sin (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hx.1))
            (by nlinarith [Real.pi_pos, hx.2])
          have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by
            field_simp [Real.pi_ne_zero]
          linarith
        have hle : Real.sin (Real.pi * x) ^ (-s.re) ≤ (2 * x) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) h2x (by linarith)
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hx.1)] at hle
        calc
          Real.sin (Real.pi * x) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) * x ^ (-s.re) := hle
          _ ≤ C * x ^ (-s.re) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hx.1) _)
          _ ≤ C * (x ^ (-s.re) + 1) := by
            nlinarith [hC_nonneg]
      · have hle1 : Real.sin (Real.pi * x) ^ (-s.re) ≤ 1 :=
          Real.rpow_le_one (le_of_lt hsin_pos) (Real.sin_le_one _) (by linarith)
        have hxnn : 0 ≤ x ^ (-s.re) := Real.rpow_nonneg (le_of_lt hx.1) _
        have h1C : (1 : ℝ) ≤ C := le_max_left _ _
        nlinarith
  have hsecond_int : IntervalIntegrable
      (fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s)) volume (1 / 2) 1 := by
    have hcomp := (hhalf_int.comp_sub_left 1).symm
    have heq : (fun x : ℝ ↦ ((Real.sin (Real.pi * (1 - x)) : ℝ) : ℂ) ^ (-s)) =
        fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s) := by
      ext x
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [heq] at hcomp
    rwa [show (1 : ℝ) - 0 = 1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
  refine ⟨hhalf_int.trans hsecond_int, ?_⟩
  have hsym_val : ∫ x in (1 / 2 : ℝ)..1, ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s) =
      ∫ x in (0 : ℝ)..(1 / 2), ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (1 / 2 : ℝ)) (b := 1)
      (f := fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s)) 1
    have heq : (fun x : ℝ ↦ ((Real.sin (Real.pi * (1 - x)) : ℝ) : ℂ) ^ (-s)) =
        fun x : ℝ ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s) := by
      ext x; rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [heq] at hcomp
    rwa [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
  rw [← intervalIntegral.integral_add_adjacent_intervals hhalf_int hsecond_int, hsym_val,
    ← two_mul]
  have hscale : ∫ x in (0 : ℝ)..(1 / 2), ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s) =
      ((Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(Real.pi / 2), ((Real.sin θ : ℝ) : ℂ) ^ (-s) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1 / 2)
      (c := Real.pi) (fun θ : ℝ ↦ ((Real.sin θ : ℝ) : ℂ) ^ (-s)) Real.pi_ne_zero
    simp only [mul_zero, show Real.pi * (1 / 2) = Real.pi / 2 by ring,
      Complex.real_smul, Complex.ofReal_inv] at hcomp
    exact hcomp
  rw [hscale]
  have hsin_sub := TauCeti.integral_comp_sin_eq_integral_rpow (a := (0 : ℝ)) (b := Real.pi / 2)
    (by rw [abs_zero]; positivity) (by rw [abs_of_pos (by positivity)])
    (fun t : ℝ ↦ (t : ℂ) ^ (-s))
  simp only [Real.sin_zero, Real.sin_pi_div_two] at hsin_sub
  rw [hsin_sub]
  have hsq_sub : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (-1 / 2 : ℝ) • (t : ℂ) ^ (-s) =
      (1 / 2 : ℂ) * Complex.betaIntegral (1 / 2 - s / 2) (1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, Complex.betaIntegral,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext u
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
      · rintro ⟨hu0, hu1⟩
        refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt (le_of_lt hu0)⟩
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
        simpa using hu1
    have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
      (f := fun t : ℝ ↦ t ^ 2) (f' := fun t : ℝ ↦ 2 * t)
      (fun t _ ↦ (hasDerivAt_pow 2 t).hasDerivWithinAt.congr_deriv (by ring))
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        simp only [mem_Ioo] at ht₁ ht₂
        nlinarith [sq_nonneg (t₁ - t₂)])
      (fun u : ℝ ↦ (u : ℂ) ^ ((1 / 2 - s / 2) - 1) * (1 - (u : ℂ)) ^ ((1 / 2 : ℂ) - 1))
    rw [himg] at hjac
    rw [hjac, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp only [mem_Ioo] at ht
    have ht0 : 0 < t := ht.1
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have habs : |2 * t| = 2 * t := abs_of_pos (by linarith)
    rw [habs, Complex.real_smul, Complex.real_smul, Complex.ofReal_cpow (le_of_lt h1t2)]
    have h1sub : ((1 - t ^ 2 : ℝ) : ℂ) = 1 - ((t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1sub]
    have ht_pow : ((t ^ 2 : ℝ) : ℂ) ^ (1 / 2 - s / 2 - 1) = (t : ℂ) ^ (-s - 1) := by
      have hcast : ((t ^ 2 : ℝ) : ℂ) = (((t ^ (2 : ℝ) : ℝ) : ℂ)) := by norm_cast
      rw [hcast, ← Complex.cpow_mul_ofReal_nonneg (le_of_lt ht0)]
      congr 1
      push_cast
      ring
    have ht_mul : (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
      calc
        (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-s - 1) := by
          rw [Complex.cpow_one]
        _ = (t : ℂ) ^ (1 + (-s - 1)) := (Complex.cpow_add _ _ htC).symm
        _ = (t : ℂ) ^ (-s) := by congr 1; ring
    have hexp_half : ((-1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) - 1 := by push_cast; ring
    rw [ht_pow, hexp_half, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc
      (1 - ((t ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) * (t : ℂ) ^ (-s)
          = (1 - ((t ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) * ((t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
            rw [ht_mul]
      _ = 1 / 2 * ((2 * (t : ℂ)) * ((t : ℂ) ^ (-s - 1) *
            (1 - ((t ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1))) := by ring
  rw [hsq_sub, Complex.betaIntegral_eq_Gamma_mul_div _ _ hre_pos (by norm_num),
    show (1 / 2 - s / 2) + 1 / 2 = 1 - s / 2 by ring, Complex.Gamma_one_half_eq]
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    push_cast
    rfl
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : (Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [← hsqrt]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hsq : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (Real.pi : ℂ) := by
    rw [sq, ← Complex.cpow_add _ _ hpiC, show (1 / 2 : ℂ) + 1 / 2 = 1 by ring, Complex.cpow_one]
  rw [Complex.ofReal_div, Complex.ofReal_one, hsqrt]
  field_simp [hpiC, hsqrt_ne]
  rw [hsq]
  ring

/-- Regularity of the one-sided complex power `x ↦ if 0 < x then (x : ℂ) ^ w else 0` of order `n`
whenever `n < w.re`, together with vanishing of its derivatives at `0` up to order `n`. -/
private lemma contDiff_posCpow (n : ℕ) : ∀ w : ℂ, (n : ℝ) < w.re →
    ContDiff ℝ (n : ℕ) (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ w else 0) ∧
    ∀ k ≤ n, iteratedDeriv k (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ w else 0) 0 = 0 := by
  induction n with
  | zero =>
    intro w hw
    have hcont : Continuous (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ w else 0) := by
      rw [continuous_iff_continuousAt]
      intro x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hy))).symm
      · rw [ContinuousAt, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0))]
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hw_pos : 0 < w.re := by simpa using hw
        have hlim : Tendsto (fun t : ℝ ↦ t ^ w.re) (𝓝[>] 0) (𝓝 0) := by
          have hc := (Real.continuousAt_rpow_const (0 : ℝ) w.re
            (Or.inr (le_of_lt hw_pos))).continuousWithinAt (s := Ioi 0)
          rw [ContinuousWithinAt, Real.zero_rpow (ne_of_gt hw_pos)] at hc
          exact hc
        rw [Metric.tendsto_nhds] at hlim
        have hmem := hlim ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
        obtain ⟨δ, hδ, hball⟩ := hmem
        rw [Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        by_cases hy0 : 0 < y
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy0 h), dist_zero_right,
            Complex.norm_cpow_eq_rpow_re_of_pos hy0]
          have hnn : 0 ≤ y ^ w.re := Real.rpow_nonneg (le_of_lt hy0) _
          have hb := hball hy hy0
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hb
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy0), dist_self]
          exact hε
      · have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
        have hcp : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ w) x :=
          (_root_.continuousAt_cpow_const hslit).comp Complex.continuous_ofReal.continuousAt
        refine hcp.congr ?_
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hy h).symm
    refine ⟨contDiff_zero.mpr hcont, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ n ih =>
    intro w hw
    have hw1 : (n : ℝ) < (w - 1).re := by simp; push_cast at hw; linarith
    obtain ⟨hcd_sub, hderiv_sub⟩ := ih (w - 1) hw1
    have hhasDeriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ if 0 < y then (y : ℂ) ^ w else 0)
        (w * (if 0 < x then (x : ℂ) ^ (w - 1) else 0)) x := by
      intro x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (le_of_lt hx))), mul_zero]
        refine (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hy))
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)), mul_zero,
          hasDerivAt_iff_tendsto_slope_zero]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl 0)), Metric.tendsto_nhds]
        intro ε hε
        have hre_pos : 0 < (w - 1).re := by simp; push_cast at hw; linarith
        have hlim : Tendsto (fun t : ℝ ↦ t ^ (w - 1).re) (𝓝[>] 0) (𝓝 0) := by
          have hc := (Real.continuousAt_rpow_const (0 : ℝ) (w - 1).re
            (Or.inr (le_of_lt hre_pos))).continuousWithinAt (s := Ioi 0)
          rw [ContinuousWithinAt, Real.zero_rpow (ne_of_gt hre_pos)] at hc
          exact hc
        rw [Metric.tendsto_nhds] at hlim
        have hmem := hlim ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
        obtain ⟨δ, hδ, hball⟩ := hmem
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun t ht _ ↦ ?_⟩
        simp only [zero_add, sub_zero, dist_zero_right]
        by_cases ht0 : 0 < t
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h), Complex.real_smul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos ht0,
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hpow : t⁻¹ * t ^ w.re = t ^ (w - 1).re := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
            congr 1; simp; ring
          rw [hpow]
          have hnn : 0 ≤ t ^ (w - 1).re := Real.rpow_nonneg (le_of_lt ht0) _
          have hb := hball ht ht0
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hb
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht0), smul_zero, norm_zero]
          exact hε
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
        have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
        have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
          simpa [mul_one] using
            ((hasDerivAt_id (x : ℂ)).cpow_const hslit (c := w)).comp_ofReal
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hderiv_eq : deriv (fun y : ℝ ↦ if 0 < y then (y : ℂ) ^ w else 0) =
        fun x : ℝ ↦ w * (if 0 < x then (x : ℂ) ^ (w - 1) else 0) := by
      ext x; exact (hhasDeriv x).deriv
    have hcd_succ : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
        (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ w else 0) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hhasDeriv x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      rw [hderiv_eq]
      exact contDiff_const.mul hcd_sub
    refine ⟨hcd_succ, fun k hk ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k =>
      rw [iteratedDeriv_succ', hderiv_eq, iteratedDeriv_const_mul_field,
        hderiv_sub k (by omega), mul_zero]

/-- Smoothness and Taylor vanishing of `sinc(π x)^{-s} - 1 - (s π^2 / 6) x^2 - c_2 x^4` near `0`. -/
private lemma sinc_cpow_neg_taylor (s : ℂ) :
    let h : ℝ → ℂ := fun x ↦
      Complex.exp ((-s) * (Real.log (Real.sinc (Real.pi * x)) : ℂ))
    let p : ℝ → ℂ := fun x ↦
      1 + (s * (Real.pi : ℂ) ^ 2 / 6) * (x : ℂ) ^ 2 +
        (s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 360) * (x : ℂ) ^ 4
    ContDiffAt ℝ (6 : ℕ) (fun x : ℝ ↦ h x - p x) 0 ∧
      ∀ k ≤ 5, iteratedDeriv k (fun x : ℝ ↦ h x - p x) 0 = 0 := by
  intro h p
  set u : ℝ → ℝ := fun x ↦ Real.sinc (Real.pi * x)
  have hu_cd : ContDiff ℝ ⊤ u :=
    (Real.contDiff_sinc.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hu0 : u 0 = 1 := by simp [u, Real.sinc_zero]
  have hu_d (k : ℕ) : iteratedDeriv k u 0 = Real.pi ^ k * iteratedDeriv k Real.sinc 0 := by
    have := congr_fun (TauCeti.iteratedDeriv_comp_mul_left k Real.pi Real.sinc) 0
    simpa [u, smul_eq_mul] using this
  have hL_cd : ContDiffAt ℝ (6 : ℕ) (fun x : ℝ ↦ Real.log (u x)) 0 :=
    (hu_cd.of_le le_top).contDiffAt.log (by rw [hu0]; norm_num)
  have hh_cd : ContDiffAt ℝ (6 : ℕ) h 0 := by
    refine ContDiffAt.cexp (contDiffAt_const.mul ?_)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hL_cd
  have hp_cd : ContDiffAt ℝ (6 : ℕ) p 0 := by
    refine ((contDiff_const.add (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 2))).add
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 4))).contDiffAt
  refine ⟨hh_cd.sub hp_cd, ?_⟩
  set L : ℝ → ℝ := fun x ↦ Real.log (u x)
  have hL_ev : (fun x : ℝ ↦ u x * deriv L x) =ᶠ[𝓝 (0 : ℝ)] deriv u := by
    have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < u x :=
      hu_cd.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hu0]; norm_num))
    filter_upwards [hpos] with x hx
    have hdu : HasDerivAt u (deriv u x) x := (hu_cd.differentiable (by decide) x).hasDerivAt
    have hdL : HasDerivAt L (deriv u x / u x) x := hdu.log (ne_of_gt hx)
    rw [hdL.deriv, mul_div_cancel₀ _ (ne_of_gt hx)]
  have hL_cd_on : ContDiffAt ℝ (5 : ℕ) (deriv L) 0 := by
    have h5 : ContDiffAt ℝ ((5 + 1 : ℕ) : WithTop ℕ∞) L 0 := hL_cd
    have hd := h5.fderiv_right (m := (5 : ℕ)) (by norm_cast)
    have hclm : ContDiffAt ℝ (5 : ℕ) (fun x ↦ (fderiv ℝ L x) (1 : ℝ)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 hd
    exact hclm.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ rfl)
  have hL_mul_d (m : ℕ) (hm : m ≤ 4) :
      iteratedDeriv m (fun x ↦ u x * deriv L x) 0 = iteratedDeriv (m + 1) u 0 := by
    rw [hL_ev.iteratedDeriv_eq m, ← iteratedDeriv_succ']
  have hL_leib (m : ℕ) (hm : m ≤ 4) :
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        iteratedDeriv i u 0 * iteratedDeriv (m - i + 1) L 0 = iteratedDeriv (m + 1) u 0 := by
    have h1 := hL_mul_d m hm
    have hfn : (fun x ↦ u x * deriv L x) = u * deriv L := rfl
    have hu_m : ContDiffAt ℝ (m : ℕ) u 0 := (hu_cd.of_le (by simp)).contDiffAt
    have hLm : ContDiffAt ℝ (m : ℕ) (deriv L) 0 :=
      hL_cd_on.of_le (by exact_mod_cast (show m ≤ 5 by omega))
    rw [hfn, iteratedDeriv_mul hu_m hLm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← iteratedDeriv_succ', mul_assoc]
  have hu1 : iteratedDeriv 1 u 0 = 0 := by rw [hu_d, iteratedDeriv_one, Real.deriv_sinc_zero]; simp
  have hu2 : iteratedDeriv 2 u 0 = -Real.pi ^ 2 / 3 := by
    rw [hu_d, Real.iteratedDeriv_two_sinc_zero]; ring
  have hu3 : iteratedDeriv 3 u 0 = 0 := by
    rw [hu_d, Real.iteratedDeriv_three_sinc_zero]; simp
  have hu4 : iteratedDeriv 4 u 0 = Real.pi ^ 4 / 5 := by
    rw [hu_d, Real.iteratedDeriv_four_sinc_zero]; ring
  have hu5 : iteratedDeriv 5 u 0 = 0 := by
    rw [hu_d, Real.iteratedDeriv_five_sinc_zero]; simp
  have hL0 : L 0 = 0 := by simp [L, hu0]
  have hL1 : iteratedDeriv 1 L 0 = 0 := by
    have h := hL_leib 0 (by omega)
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero,
      hu0, hu1, Nat.sub_self, zero_add] at h
    exact h
  have hL2 : iteratedDeriv 2 L 0 = -Real.pi ^ 2 / 3 := by
    have h := hL_leib 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero, hu0, hu1, hu2, hL1,
      mul_zero, add_zero] at h
    exact h
  have hL3 : iteratedDeriv 3 L 0 = 0 := by
    have h := hL_leib 2 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, one_mul,
      iteratedDeriv_zero, hu0, hu1, hu2, hu3, hL1, hL2, mul_zero, zero_mul, add_zero] at h
    exact h
  have hL4 : iteratedDeriv 4 L 0 = -2 * Real.pi ^ 4 / 15 := by
    have h := hL_leib 3 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      hu0, hu1, hu2, hu3, hu4, hL1, hL2, hL3] at h
    norm_num at h
    linarith
  have hL5 : iteratedDeriv 5 L 0 = 0 := by
    have h := hL_leib 4 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_zero,
      hu0, hu1, hu2, hu3, hu4, hu5, hL1, hL2, hL3, hL4] at h
    norm_num at h
    linarith
  set q : ℝ → ℂ := fun x ↦ (-s) * ((deriv L x : ℝ) : ℂ)
  have hq_cd : ContDiffAt ℝ (5 : ℕ) q 0 :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hL_cd_on)
  have hh_deriv_ev : deriv h =ᶠ[𝓝 (0 : ℝ)] (fun x ↦ q x * h x) := by
    have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < u x :=
      hu_cd.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hu0]; norm_num))
    filter_upwards [hpos] with x hx
    have hdu : HasDerivAt u (deriv u x) x := (hu_cd.differentiable (by decide) x).hasDerivAt
    have hdL : HasDerivAt L (deriv L x) x :=
      (hdu.log (ne_of_gt hx)).congr_deriv (hdu.log (ne_of_gt hx)).deriv.symm
    have hdLC : HasDerivAt (fun y : ℝ ↦ (L y : ℂ)) ((deriv L x : ℝ) : ℂ) x := by
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdL
    have hdh : HasDerivAt h (Complex.exp ((-s) * (L x : ℂ)) * ((-s) * ((deriv L x : ℝ) : ℂ))) x :=
      (hdLC.const_mul (-s)).cexp
    rw [hdh.deriv]
    simp only [h, q, L, u]
    ring
  have hq_d (m : ℕ) (hm : m ≤ 4) :
      iteratedDeriv m q 0 = (-s) * ((iteratedDeriv (m + 1) L 0 : ℝ) : ℂ) := by
    have hclm := ContinuousLinearMap.iteratedDeriv_comp_left Complex.ofRealCLM
      (hL_cd_on.of_le (by exact_mod_cast (show m ≤ 5 by omega))) (i := m) le_rfl
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at hclm
    rw [show q = fun x ↦ (-s) * ((deriv L x : ℝ) : ℂ) from rfl, iteratedDeriv_const_mul_field, hclm,
      ← iteratedDeriv_succ']
  have hh_rec (m : ℕ) (hm : m ≤ 4) :
      iteratedDeriv (m + 1) h 0 =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) *
          iteratedDeriv i q 0 * iteratedDeriv (m - i) h 0 := by
    rw [iteratedDeriv_succ', hh_deriv_ev.iteratedDeriv_eq m]
    have hfn : (fun x ↦ q x * h x) = q * h := rfl
    rw [hfn, iteratedDeriv_mul (hq_cd.of_le (by exact_mod_cast (show m ≤ 5 by omega)))
      (hh_cd.of_le (by exact_mod_cast (show m ≤ 6 by omega)))]
  have hh0 : iteratedDeriv 0 h 0 = 1 := by simp [h, Real.sinc_zero]
  have hq0 : iteratedDeriv 0 q 0 = 0 := by rw [hq_d 0 (by omega), hL1]; simp
  have hq1 : iteratedDeriv 1 q 0 = s * (Real.pi : ℂ) ^ 2 / 3 := by
    rw [hq_d 1 (by omega), hL2]; push_cast; ring
  have hq2 : iteratedDeriv 2 q 0 = 0 := by rw [hq_d 2 (by omega), hL3]; simp
  have hq3 : iteratedDeriv 3 q 0 = 2 * s * (Real.pi : ℂ) ^ 4 / 15 := by
    rw [hq_d 3 (by omega), hL4]; push_cast; ring
  have hq4 : iteratedDeriv 4 q 0 = 0 := by rw [hq_d 4 (by omega), hL5]; simp
  have hh1 : iteratedDeriv 1 h 0 = 0 := by
    rw [hh_rec 0 (by omega)]; simp [hq0]
  have hh2 : iteratedDeriv 2 h 0 = s * (Real.pi : ℂ) ^ 2 / 3 := by
    rw [hh_rec 1 (by omega)]
    simp [Finset.sum_range_succ, hq0, hq1, hh0, hh1]
  have hh3 : iteratedDeriv 3 h 0 = 0 := by
    rw [hh_rec 2 (by omega)]
    simp [Finset.sum_range_succ, hq0, hq1, hq2, hh0, hh1, hh2]
  have hh4 : iteratedDeriv 4 h 0 = s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 15 := by
    rw [hh_rec 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hh0, hh1, hh2, hh3,
      hq0, hq1, hq2, hq3]
    norm_num
    ring
  have hh5 : iteratedDeriv 5 h 0 = 0 := by
    rw [hh_rec 4 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hh0, hh1, hh2, hh3, hh4,
      hq0, hq1, hq2, hq3, hq4]
    norm_num
  have hpow_d (m k : ℕ) : iteratedDeriv k (fun x : ℝ ↦ (x : ℂ) ^ m) 0 =
      if k = m then (m.factorial : ℂ) else 0 := by
    have hclm := ContinuousLinearMap.iteratedDeriv_comp_left Complex.ofRealCLM
      ((contDiff_id.pow m).contDiffAt (x := (0 : ℝ))) (i := k) le_rfl
    simp only [Function.comp_def, Complex.ofRealCLM_apply, id_eq] at hclm
    have hcomp : (fun x : ℝ ↦ ((x ^ m : ℝ) : ℂ)) = fun x : ℝ ↦ (x : ℂ) ^ m := by
      ext x; push_cast; rfl
    rw [← hcomp, hclm, iteratedDeriv_pow]
    split_ifs with hkm
    · subst hkm; rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]; simp
    · by_cases hlt : k < m
      · rw [zero_pow (by omega), mul_zero, Complex.ofReal_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul,
          Complex.ofReal_zero]
  have hp_d (k : ℕ) : iteratedDeriv k p 0 =
      (if k = 0 then 1 else 0) +
      (s * (Real.pi : ℂ) ^ 2 / 6) * (if k = 2 then 2 else 0) +
      (s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 360) * (if k = 4 then 24 else 0) := by
    have hc0 : ContDiffAt ℝ (k : ℕ) (fun _ : ℝ ↦ (1 : ℂ)) 0 := contDiffAt_const
    have hc2 : ContDiffAt ℝ (k : ℕ)
        (fun x : ℝ ↦ (s * (Real.pi : ℂ) ^ 2 / 6) * (x : ℂ) ^ 2) 0 :=
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 2)).contDiffAt
    have hc4 : ContDiffAt ℝ (k : ℕ)
        (fun x : ℝ ↦ (s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 360) * (x : ℂ) ^ 4) 0 :=
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).pow 4)).contDiffAt
    have hc02 : ContDiffAt ℝ (k : ℕ)
        ((fun _ : ℝ ↦ (1 : ℂ)) + fun x : ℝ ↦ (s * (Real.pi : ℂ) ^ 2 / 6) * (x : ℂ) ^ 2) 0 :=
      hc0.add hc2
    have hfn : p = ((fun _ : ℝ ↦ (1 : ℂ)) +
        (fun x : ℝ ↦ (s * (Real.pi : ℂ) ^ 2 / 6) * (x : ℂ) ^ 2)) +
        (fun x : ℝ ↦ (s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 360) * (x : ℂ) ^ 4) := rfl
    rw [hfn, iteratedDeriv_add hc02 hc4, iteratedDeriv_add hc0 hc2,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, hpow_d 2 k, hpow_d 4 k]
    have hconst : iteratedDeriv k (fun _ : ℝ ↦ (1 : ℂ)) 0 = if k = 0 then 1 else 0 := by
      cases k with
      | zero => simp
      | succ k => simp [iteratedDeriv_succ']
    rw [hconst]
    norm_num [Nat.factorial]
  intro k hk
  have hfn : (fun x : ℝ ↦ h x - p x) = h - p := rfl
  rw [hfn, iteratedDeriv_sub (hh_cd.of_le (by exact_mod_cast (show k ≤ 6 by omega)))
    (hp_cd.of_le (by exact_mod_cast (show k ≤ 6 by omega))), hp_d k]
  interval_cases k
  · simp [hh0]
  · simp [hh1]
  · rw [hh2]; simp; ring
  · simp [hh3]
  · rw [hh4]; simp; ring
  · simp [hh5]

/-- Three-term Sidi / Friedli–Karlsson / Meiners–Vertman asymptotic expansion:
for every $s \in \mathbb{C}$ with $-1 < \mathrm{Re}(s) < 1$ (covering $s = 0$ and the entire
critical strip),
$$\sum_{k=1}^{n-1} (\sin(\pi k / n))^{-s}
  = \frac{1}{\sqrt{\pi}} \frac{\Gamma(1/2 - s/2)}{\Gamma(1 - s/2)} n
    + 2 \pi^{-s} \zeta(s) n^s
    + \frac{s}{3} \pi^{2-s} \zeta(s - 2) n^{s-2}
    + O(n^{-3}).$$ -/
theorem sum_Ico_sin_cpow_neg_asymptotic {s : ℂ} (hs_lo : -1 < s.re) (hs_hi : s.re < 1) :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.Ico 1 n, ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) ^ (-s)) -
        ((((1 / Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma (1 / 2 - s / 2) /
            Complex.Gamma (1 - s / 2)) * (n : ℂ) +
          2 * (Real.pi : ℂ) ^ (-s) * riemannZeta s * (n : ℂ) ^ s +
          (s / 3) * (Real.pi : ℂ) ^ (2 - s) * riemannZeta (s - 2) * (n : ℂ) ^ (s - 2)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ)) := by
  set c : ℕ → ℂ := fun j ↦
    match j with
    | 0 => (Real.pi : ℂ) ^ (-s)
    | 1 => (s / 6) * (Real.pi : ℂ) ^ (2 - s)
    | _ => (s * (5 * s + 2) / 360) * (Real.pi : ℂ) ^ (4 - s)
  set w : ℕ → ℂ := fun j ↦
    match j with
    | 0 => s
    | 1 => s - 2
    | _ => s - 4
  set f : ℝ → ℂ := fun x ↦ ((Real.sin (Real.pi * x) : ℝ) : ℂ) ^ (-s)
  set h_s : ℝ → ℂ := fun x ↦
    Complex.exp ((-s) * (Real.log (Real.sinc (Real.pi * x)) : ℂ))
  set p_s : ℝ → ℂ := fun x ↦
    1 + (s * (Real.pi : ℂ) ^ 2 / 6) * (x : ℂ) ^ 2 +
      (s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 360) * (x : ℂ) ^ 4
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  set g_raw : ℝ → ℂ := fun x ↦
    if x ≤ 0 then
      -∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j)
    else if x < 1 then
      f x - ∑ j ∈ Finset.range 3, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j))
    else
      -∑ j ∈ Finset.range 3, c j * (x : ℂ) ^ (-w j)
  set g : ℝ → ℂ := fun x ↦ (χ x : ℂ) * g_raw x
  have ⟨_, hrem_d⟩ := sinc_cpow_neg_taylor s
  set rem : ℝ → ℂ := fun x ↦ h_s x - p_s x
  set H : ℂ → ℂ := fun z ↦
    Complex.exp ((-s) * Complex.log (Complex.sinc ((Real.pi : ℂ) * z))) -
      (1 + (s * (Real.pi : ℂ) ^ 2 / 6) * z ^ 2 +
        (s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 360) * z ^ 4)
  have hH_an : AnalyticAt ℂ H 0 := by
    have hmul_an : AnalyticAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) * z) 0 :=
      analyticAt_const.mul analyticAt_id
    have hsinc_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sinc ((Real.pi : ℂ) * z)) 0 := by
      have hc := (Complex.analyticAt_sinc ((Real.pi : ℂ) * 0)).comp hmul_an
      simpa [Function.comp_def] using hc
    have hlog_an : AnalyticAt ℂ (fun z : ℂ ↦ Complex.log (Complex.sinc ((Real.pi : ℂ) * z))) 0 := by
      have h0 : Complex.sinc ((Real.pi : ℂ) * 0) ∈ Complex.slitPlane := by
        simp [Complex.sinc_zero]
      have hclog : AnalyticAt ℂ Complex.log ((fun z : ℂ ↦ Complex.sinc ((Real.pi : ℂ) * z)) 0) :=
        analyticAt_clog h0
      exact AnalyticAt.comp (f := fun z : ℂ ↦ Complex.sinc ((Real.pi : ℂ) * z))
        (g := Complex.log) hclog hsinc_an
    have hexp_an : AnalyticAt ℂ
        (fun z : ℂ ↦ Complex.exp ((-s) * Complex.log (Complex.sinc ((Real.pi : ℂ) * z)))) 0 :=
      (analyticAt_const.mul hlog_an).cexp
    have hpoly_an : AnalyticAt ℂ
        (fun z : ℂ ↦ 1 + (s * (Real.pi : ℂ) ^ 2 / 6) * z ^ 2 +
          (s * (5 * s + 2) * (Real.pi : ℂ) ^ 4 / 360) * z ^ 4) 0 :=
      (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))).add
        (analyticAt_const.mul (analyticAt_id.pow 4))
    exact hexp_an.sub hpoly_an
  have hH_eq_rem : (fun x : ℝ ↦ H (x : ℂ)) =ᶠ[𝓝 (0 : ℝ)] rem := by
    have hball : ∀ᶠ x : ℝ in 𝓝 0, |Real.pi * x| < Real.pi := by
      have hcont : Continuous (fun x : ℝ ↦ |Real.pi * x|) :=
        continuous_abs.comp (continuous_const.mul continuous_id)
      exact hcont.continuousAt.eventually (Iio_mem_nhds (by simpa using Real.pi_pos))
    filter_upwards [hball] with x hx
    have hsinc_pos : 0 < Real.sinc (Real.pi * x) := Real.sinc_pos hx
    simp only [H, rem, h_s, p_s]
    rw [← Complex.ofReal_mul, Complex.sinc_ofReal, Complex.ofReal_log (le_of_lt hsinc_pos)]
  obtain ⟨F, hF_an, hF_eq⟩ := hH_an.exists_eventuallyEq_sum_add_pow_mul 6
  have hH_d0 (k : ℕ) (hk : k ≤ 5) : iteratedDeriv k H 0 = 0 := by
    have hreal_eq : iteratedDeriv k (fun x : ℝ ↦ H (x : ℂ)) 0 = iteratedDeriv k H 0 := by
      have hrec : ∀ (m : ℕ) (G : ℂ → ℂ), AnalyticAt ℂ G 0 →
          iteratedDeriv m (fun x : ℝ ↦ G (x : ℂ)) 0 = iteratedDeriv m G 0 := by
        intro m
        induction m with
        | zero => intro G _; simp
        | succ m ihm =>
          intro G hG
          have hev : deriv (fun x : ℝ ↦ G (x : ℂ)) =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ deriv G (x : ℂ) := by
            have hd : ∀ᶠ z : ℂ in 𝓝 0, DifferentiableAt ℂ G z :=
              hG.eventually_analyticAt.mono fun z hz ↦ hz.differentiableAt
            filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
              (by simpa [Complex.ofReal_zero] using hd)] with x hx
            exact hx.hasDerivAt.comp_ofReal.deriv
          rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, iteratedDeriv_succ']
          exact ihm (deriv G) hG.deriv
      exact hrec k H hH_an
    rw [← hreal_eq, hH_eq_rem.iteratedDeriv_eq k, hrem_d k hk]
  have hrem_factor : ∀ᶠ x : ℝ in 𝓝 0, rem x = (x : ℂ) ^ 6 * F (x : ℂ) := by
    have hF_ev0 : ∀ᶠ z : ℂ in 𝓝 ((0 : ℝ) : ℂ),
        H z = (∑ i ∈ Finset.range 6, (z ^ i / (i.factorial : ℂ)) • iteratedDeriv i H 0) +
          z ^ 6 • F z := by
      rwa [Complex.ofReal_zero]
    have hF_evR : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ),
        H (x : ℂ) =
          (∑ i ∈ Finset.range 6, ((x : ℂ) ^ i / (i.factorial : ℂ)) • iteratedDeriv i H 0) +
          (x : ℂ) ^ 6 • F (x : ℂ) :=
      Complex.continuous_ofReal.continuousAt.eventually hF_ev0
    filter_upwards [hH_eq_rem, hF_evR] with x hx1 hx2
    rw [← hx1, hx2]
    have hsum0 :
        ∑ i ∈ Finset.range 6, ((x : ℂ) ^ i / (i.factorial : ℂ)) • iteratedDeriv i H 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_range] at hi
      rw [hH_d0 i (by omega), smul_zero]
    rw [hsum0, zero_add, smul_eq_mul]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_eq_sinc : ∀ x ∈ Ioo (0 : ℝ) 1,
      f x = (Real.pi : ℂ) ^ (-s) * (x : ℂ) ^ (-s) * h_s x := by
    intro x hx
    have hpx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx.1
    have hsinc_pos : 0 < Real.sinc (Real.pi * x) :=
      Real.sinc_pos (by rw [abs_of_pos hpx_pos]; nlinarith [Real.pi_pos, hx.2])
    have hsin_eq : Real.sin (Real.pi * x) = Real.pi * x * Real.sinc (Real.pi * x) := by
      rw [Real.sinc_of_ne_zero (ne_of_gt hpx_pos), mul_div_cancel₀ _ (ne_of_gt hpx_pos)]
    simp only [f, h_s]
    rw [hsin_eq, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (mul_nonneg (le_of_lt Real.pi_pos) (le_of_lt hx.1))
        (le_of_lt hsinc_pos),
      Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (le_of_lt Real.pi_pos) (le_of_lt hx.1),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hsinc_pos)),
      ← Complex.ofReal_log (le_of_lt hsinc_pos), mul_comm ((-s))]
  have hsum_left_eq : ∀ x : ℝ, 0 < x →
      ∑ j ∈ Finset.range 3, c j * (x : ℂ) ^ (-w j) =
        (Real.pi : ℂ) ^ (-s) * (x : ℂ) ^ (-s) * p_s x := by
    intro x hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c, w, p_s]
    have hp2 : (Real.pi : ℂ) ^ (2 - s) = (Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ 2 := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hpiC]
      congr 1; push_cast; ring
    have hp4 : (Real.pi : ℂ) ^ (4 - s) = (Real.pi : ℂ) ^ (-s) * (Real.pi : ℂ) ^ 4 := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hpiC]
      congr 1; push_cast; ring
    have hx2 : (x : ℂ) ^ (-(s - 2)) = (x : ℂ) ^ (-s) * (x : ℂ) ^ 2 := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hxC]
      congr 1; push_cast; ring
    have hx4 : (x : ℂ) ^ (-(s - 4)) = (x : ℂ) ^ (-s) * (x : ℂ) ^ 4 := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hxC]
      congr 1; push_cast; ring
    rw [hp2, hp4, hx2, hx4]
    ring
  have hg_raw_sym : ∀ x : ℝ, g_raw (1 - x) = g_raw x := by
    intro x
    simp only [g_raw]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 : ¬ (1 - x ≤ 0) := by linarith
      have h2 : ¬ (1 - x < 1) := by linarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt hx) h)]
    · norm_num
    · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
      · have h1 : ¬ (1 - x ≤ 0) := by linarith
        have h2 : 1 - x < 1 := by linarith
        have h3 : ¬ (x ≤ 0) := by linarith
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3), ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)]
        have hsin : f (1 - x) = f x := by
          simp only [f]
          rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
        rw [hsin]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (1 - (1 - x) : ℝ) = x by ring, add_comm]
      · norm_num
      · have h1 : 1 - x ≤ 0 := by linarith
        have h2 : ¬ (x ≤ 0) := by linarith
        have h3 : ¬ (x < 1) := by linarith
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (1 - (1 - x) : ℝ) = x by ring]
  have hχ_sym : ∀ x : ℝ, χ (1 - x) = χ x := by
    intro x
    have h := χ.sub (x - 1 / 2)
    have h1 : (1 / 2 : ℝ) - (x - 1 / 2) = 1 - x := by ring
    have h2 : (1 / 2 : ℝ) + (x - 1 / 2) = x := by ring
    rwa [h1, h2] at h
  have hsym : ∀ x : ℝ, g (1 - x) = g x := fun x ↦ by
    simp only [g, hχ_sym, hg_raw_sym]
  have hpos_cd := contDiff_posCpow 4 (6 - s) (by simp; linarith)
  have hg_raw_near0 : g_raw =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ (Real.pi : ℂ) ^ (-s) * ((if 0 < x then (x : ℂ) ^ (6 - s) else 0) * F (x : ℂ)) -
        ∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j) := by
    filter_upwards [hrem_factor, Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hrem hx1
    have hx1' : x < 1 := hx1
    by_cases hx0 : 0 < x
    · have hnotle : ¬ (x ≤ 0) := not_le.mpr hx0
      simp only [g_raw, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotle),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx1' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)]
      have hsplit : ∑ j ∈ Finset.range 3, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j)) =
          (∑ j ∈ Finset.range 3, c j * (x : ℂ) ^ (-w j)) +
            ∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
      rw [hsplit, hsin_eq_sinc x ⟨hx0, hx1'⟩, hsum_left_eq x hx0]
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx0)
      have hpow6 : (x : ℂ) ^ (-s) * (x : ℂ) ^ 6 = (x : ℂ) ^ (6 - s) := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hxC]
        congr 1; push_cast; ring
      have hrem_eq : (Real.pi : ℂ) ^ (-s) * (x : ℂ) ^ (-s) * h_s x -
          (Real.pi : ℂ) ^ (-s) * (x : ℂ) ^ (-s) * p_s x =
          (Real.pi : ℂ) ^ (-s) * ((x : ℂ) ^ (6 - s) * F (x : ℂ)) := by
        calc
          (Real.pi : ℂ) ^ (-s) * (x : ℂ) ^ (-s) * h_s x -
              (Real.pi : ℂ) ^ (-s) * (x : ℂ) ^ (-s) * p_s x
              = (Real.pi : ℂ) ^ (-s) * (x : ℂ) ^ (-s) * rem x := by simp only [rem]; ring
          _ = (Real.pi : ℂ) ^ (-s) * ((x : ℂ) ^ (-s) * (x : ℂ) ^ 6 * F (x : ℂ)) := by
            rw [hrem]; ring
          _ = (Real.pi : ℂ) ^ (-s) * ((x : ℂ) ^ (6 - s) * F (x : ℂ)) := by rw [hpow6]
      linear_combination hrem_eq
    · have hle : x ≤ 0 := not_lt.mp hx0
      simp only [g_raw, ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), zero_mul, mul_zero, zero_sub]
  have hcpow_one_sub_cd (w₀ : ℂ) {x : ℝ} (hx : x < 1) :
      ContDiffAt ℝ (4 : ℕ) (fun y : ℝ ↦ ((1 - y : ℝ) : ℂ) ^ (-w₀)) x := by
    have hpos : 0 < 1 - x := by linarith
    have hcd_exp : ContDiffAt ℝ (4 : ℕ)
        (fun y : ℝ ↦ Complex.exp ((-w₀) * (Real.log (1 - y) : ℂ))) x :=
      ContDiffAt.cexp (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiff_const.sub contDiff_id).contDiffAt.log (ne_of_gt hpos))))
    refine hcd_exp.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp only [mem_Iio] at hy
    have hy' : 0 < 1 - y := by linarith
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hy')),
      ← Complex.ofReal_log (le_of_lt hy'), mul_comm]
  have hcpow_pos_cd (w₀ : ℂ) {x : ℝ} (hx : 0 < x) :
      ContDiffAt ℝ (4 : ℕ) (fun y : ℝ ↦ (y : ℂ) ^ (-w₀)) x := by
    have hcd_exp : ContDiffAt ℝ (4 : ℕ)
        (fun y : ℝ ↦ Complex.exp ((-w₀) * (Real.log y : ℂ))) x :=
      ContDiffAt.cexp (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (contDiff_id.contDiffAt.log (ne_of_gt hx))))
    refine hcd_exp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [mem_Ioi] at hy
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)),
      ← Complex.ofReal_log (le_of_lt hy), mul_comm]
  have hF_cd_all (m : ℕ) : ContDiffAt ℝ (m : ℕ) (fun x : ℝ ↦ F (x : ℂ)) 0 := by
    have hF_at : ContDiffAt ℝ (m : ℕ) F (Complex.ofRealCLM (0 : ℝ)) := by
      simpa using (hF_an.contDiffAt (n := (m : ℕ))).restrict_scalars ℝ
    have hc : ContDiffAt ℝ (m : ℕ) (F ∘ Complex.ofRealCLM) 0 :=
      hF_at.comp (0 : ℝ) Complex.ofRealCLM.contDiff.contDiffAt
    simpa [Function.comp_def, Complex.ofRealCLM_apply] using hc
  have hg_raw_cd_at0 : ContDiffAt ℝ (4 : ℕ) g_raw 0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hg_raw_near0
    have hpart1 : ContDiffAt ℝ (4 : ℕ)
        (fun x : ℝ ↦ (Real.pi : ℂ) ^ (-s) *
          ((if 0 < x then (x : ℂ) ^ (6 - s) else 0) * F (x : ℂ))) 0 :=
      contDiffAt_const.mul (hpos_cd.1.contDiffAt.mul (hF_cd_all 4))
    have hpart2 : ContDiffAt ℝ (4 : ℕ)
        (fun x : ℝ ↦ ∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j)) 0 :=
      ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hcpow_one_sub_cd (w j) (by norm_num))
    exact hpart1.sub hpart2
  have hg_cd : ContDiff ℝ (4 : ℕ) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hfar : (3 / 4 : ℝ) < |x - 1 / 2|
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hopen : ∀ᶠ y : ℝ in 𝓝 x, (3 / 4 : ℝ) < |y - 1 / 2| :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.eventually
          (Ioi_mem_nhds hfar)
      filter_upwards [hopen] with y hy
      have hdist : χ.rOut ≤ dist y (1 / 2 : ℝ) := by
        rw [Real.dist_eq]; exact le_of_lt hy
      simp [g, χ.zero_of_le_dist hdist]
    · have hχ_cd : ContDiffAt ℝ (4 : ℕ) (fun y : ℝ ↦ (χ y : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x χ.contDiffAt
      refine hχ_cd.mul ?_
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · have hpart : ContDiffAt ℝ (4 : ℕ)
            (fun y : ℝ ↦ -∑ j ∈ Finset.range 3, c j * ((1 - y : ℝ) : ℂ) ^ (-w j)) x :=
          (ContDiffAt.sum fun j _ ↦
            contDiffAt_const.mul (hcpow_one_sub_cd (w j) (by linarith))).neg
        refine hpart.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hx0] with y hy
        simp only [mem_Iio] at hy
        simp [g_raw, le_of_lt hy]
      · exact hg_raw_cd_at0
      · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
        · have hf_cd : ContDiffAt ℝ (4 : ℕ) f x := by
            have hsin_pos : 0 < Real.sin (Real.pi * x) :=
              Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
                (by nlinarith [Real.pi_pos, hx1])
            have hcd_exp : ContDiffAt ℝ (4 : ℕ)
                (fun y : ℝ ↦ Complex.exp ((-s) * (Real.log (Real.sin (Real.pi * y)) : ℂ))) x :=
              ContDiffAt.cexp (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
                ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt.log
                  (ne_of_gt hsin_pos))))
            refine hcd_exp.congr_of_eventuallyEq ?_
            have hsin_cont : Continuous (fun y : ℝ ↦ Real.sin (Real.pi * y)) :=
              Real.continuous_sin.comp (continuous_const.mul continuous_id)
            have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < Real.sin (Real.pi * y) :=
              hsin_cont.continuousAt.eventually (Ioi_mem_nhds hsin_pos)
            filter_upwards [hpos_ev] with y hy
            simp only [f]
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)),
              ← Complex.ofReal_log (le_of_lt hy), mul_comm]
          have hsum_cd : ContDiffAt ℝ (4 : ℕ)
              (fun y : ℝ ↦ ∑ j ∈ Finset.range 3,
                c j * ((y : ℂ) ^ (-w j) + ((1 - y : ℝ) : ℂ) ^ (-w j))) x :=
            ContDiffAt.sum fun j _ ↦
              contDiffAt_const.mul ((hcpow_pos_cd (w j) hx0).add (hcpow_one_sub_cd (w j) hx1))
          refine (hf_cd.sub hsum_cd).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
          simp [g_raw, not_le.mpr hy.1, hy.2]
        · have hsub_cd : ContDiffAt ℝ (4 : ℕ) (fun y : ℝ ↦ (1 : ℝ) - y) 1 :=
            (contDiff_const.sub contDiff_id).contDiffAt
          have hg0' : ContDiffAt ℝ (4 : ℕ) g_raw ((1 : ℝ) - 1) := by simpa using hg_raw_cd_at0
          have hcomp : ContDiffAt ℝ (4 : ℕ) (fun y : ℝ ↦ g_raw (1 - y)) 1 := by
            simpa [Function.comp_def] using hg0'.comp (1 : ℝ) hsub_cd
          exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hg_raw_sym y).symm)
        · have hpart : ContDiffAt ℝ (4 : ℕ)
              (fun y : ℝ ↦ -∑ j ∈ Finset.range 3, c j * (y : ℂ) ^ (-w j)) x :=
            (ContDiffAt.sum fun j _ ↦
              contDiffAt_const.mul (hcpow_pos_cd (w j) (by linarith))).neg
          refine hpart.congr_of_eventuallyEq ?_
          filter_upwards [Ioi_mem_nhds hx1] with y hy
          simp only [mem_Ioi] at hy
          simp [g_raw, not_le.mpr (by linarith : (0 : ℝ) < y), not_lt.mpr (le_of_lt hy)]
  have hχ_one_Icc : ∀ x ∈ Icc (0 : ℝ) 1, χ x = 1 := fun x hx ↦ by
    refine χ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrel : ∀ x ∈ Ioo (0 : ℝ) 1,
      g x = f x - ∑ j ∈ Finset.range 3, c j * ((x : ℂ) ^ (-w j) + ((1 - x : ℝ) : ℂ) ^ (-w j)) := by
    intro x hx
    simp only [g, hχ_one_Icc x ⟨le_of_lt hx.1, le_of_lt hx.2⟩, Complex.ofReal_one, one_mul,
      g_raw, not_le.mpr hx.1, hx.2, ↓reduceIte]
  have hg0 : g 0 = -∑ j ∈ Finset.range 3, c j := by
    simp only [g, hχ_one_Icc 0 ⟨le_rfl, by norm_num⟩, Complex.ofReal_one, one_mul,
      g_raw, le_rfl, ↓reduceIte, sub_zero, Complex.ofReal_one, Complex.one_cpow, mul_one]
  have hχ_ev0 : χ =ᶠ[𝓝 (0 : ℝ)] 1 := by
    refine χ.eventuallyEq_one_of_mem_ball ?_
    rw [Metric.mem_ball, Real.dist_eq]
    norm_num [χ]
  have hg_deriv : ∀ k ∈ Finset.Icc 1 2,
      iteratedDeriv (2 * k - 1) g 0 =
        -∑ j ∈ Finset.range 3, c j * (_root_.ascPochhammer ℂ (2 * k - 1)).eval (w j) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hgev : g =ᶠ[𝓝 (0 : ℝ)] g_raw := by
      filter_upwards [hχ_ev0] with y hy
      simp [g, hy]
    rw [hgev.iteratedDeriv_eq (2 * k - 1), hg_raw_near0.iteratedDeriv_eq (2 * k - 1)]
    have hF_cd : ContDiffAt ℝ (2 * k - 1 : ℕ) (fun x : ℝ ↦ F (x : ℂ)) 0 := hF_cd_all (2 * k - 1)
    have hpos_k : ContDiffAt ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ (6 - s) else 0) 0 :=
      (hpos_cd.1.of_le (by exact_mod_cast (show 2 * k - 1 ≤ 4 by omega))).contDiffAt
    have hpart1_cd : ContDiffAt ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ (Real.pi : ℂ) ^ (-s) *
          ((if 0 < x then (x : ℂ) ^ (6 - s) else 0) * F (x : ℂ))) 0 :=
      contDiffAt_const.mul (hpos_k.mul hF_cd)
    have hpart2_cd : ContDiffAt ℝ (2 * k - 1 : ℕ)
        (fun x : ℝ ↦ ∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j)) 0 :=
      ContDiffAt.sum fun j _ ↦
        contDiffAt_const.mul ((hcpow_one_sub_cd (w j) (by norm_num)).of_le
          (by exact_mod_cast (show 2 * k - 1 ≤ 4 by omega)))
    have hsub_fn : (fun x : ℝ ↦ (Real.pi : ℂ) ^ (-s) *
        ((if 0 < x then (x : ℂ) ^ (6 - s) else 0) * F (x : ℂ)) -
        ∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j)) =
        (fun x : ℝ ↦ (Real.pi : ℂ) ^ (-s) *
          ((if 0 < x then (x : ℂ) ^ (6 - s) else 0) * F (x : ℂ))) -
        (fun x : ℝ ↦ ∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j)) := rfl
    rw [hsub_fn, iteratedDeriv_sub hpart1_cd hpart2_cd]
    have hpart1_zero : iteratedDeriv (2 * k - 1)
        (fun x : ℝ ↦ (Real.pi : ℂ) ^ (-s) *
          ((if 0 < x then (x : ℂ) ^ (6 - s) else 0) * F (x : ℂ))) 0 = 0 := by
      rw [iteratedDeriv_const_mul_field]
      have hmul_fn : (fun x : ℝ ↦ (if 0 < x then (x : ℂ) ^ (6 - s) else 0) * F (x : ℂ)) =
          (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ (6 - s) else 0) * (fun x : ℝ ↦ F (x : ℂ)) := rfl
      rw [hmul_fn, iteratedDeriv_mul
        ((hpos_cd.1.of_le (by exact_mod_cast (show 2 * k - 1 ≤ 4 by omega))).contDiffAt) hF_cd]
      have hsum0 : ∑ i ∈ Finset.range ((2 * k - 1) + 1),
          (((2 * k - 1).choose i : ℕ) : ℂ) *
            iteratedDeriv i (fun x : ℝ ↦ if 0 < x then (x : ℂ) ^ (6 - s) else 0) 0 *
            iteratedDeriv ((2 * k - 1) - i) (fun x : ℝ ↦ F (x : ℂ)) 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_range] at hi
        rw [hpos_cd.2 i (by omega), mul_zero, zero_mul]
      rw [hsum0, mul_zero]
    rw [hpart1_zero, zero_sub]
    congr 1
    have hfn : (fun x : ℝ ↦ ∑ j ∈ Finset.range 3, c j * ((1 - x : ℝ) : ℂ) ^ (-w j)) =
        ∑ j ∈ Finset.range 3, fun x : ℝ ↦ c j * ((1 - x : ℝ) : ℂ) ^ (-w j) := by ext x; simp
    rw [hfn, iteratedDeriv_sum fun j _ ↦
      contDiffAt_const.mul ((hcpow_one_sub_cd (w j) (by norm_num)).of_le
        (by exact_mod_cast (show 2 * k - 1 ≤ 4 by omega)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field,
      Asymptotics.iteratedDeriv_one_sub_cpow_neg (2 * k - 1) (w j) (by norm_num : (0 : ℝ) < 1)]
    simp [Complex.one_cpow]
  obtain ⟨hf_int, hint_f⟩ := integral_sin_pi_cpow_neg hs_hi
  have hmain := sin_asymptotic_cancel_sum (J := Finset.range 3) (c := c) (w := w) (f := f) (g := g)
    (r := 2) (by omega) hg_cd hsym hrel hg0 hg_deriv
    (fun j hj ↦ by
      simp only [Finset.mem_range] at hj
      interval_cases j <;> simp only [w] <;> norm_num <;> linarith)
    (fun j hj ↦ by
      simp only [Finset.mem_range] at hj
      intro h; have := congr_arg Complex.re h
      interval_cases j <;> simp only [w] at this <;> norm_num at this <;> linarith)
    (fun j hj ↦ by
      simp only [Finset.mem_range] at hj
      interval_cases j <;> simp only [w] <;> norm_num <;> linarith)
    hf_int
  have hexp : 1 - (2 * (2 : ℕ) : ℝ) = (-3 : ℝ) := by norm_num
  rw [hexp, hint_f] at hmain
  have hj2 : (fun n : ℕ ↦ 2 * (c 2 * riemannZeta (w 2) * (n : ℂ) ^ (w 2)))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ)) := by
    refine IsBigO.of_bound ‖2 * c 2 * riemannZeta (w 2)‖ (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show 2 * (c 2 * riemannZeta (w 2) * (n : ℂ) ^ (w 2)) =
        (2 * c 2 * riemannZeta (w 2)) * (n : ℂ) ^ (w 2) by ring,
      norm_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hn_pos) _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by simp [w]; linarith)
  refine (hmain.add hj2).congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  have hsum_eq : ∑ k ∈ Finset.Ico 1 n,
      ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) ^ (-s) =
      ∑ k ∈ Finset.Ico 1 n, f ((k : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [f]
    congr 3
    ring
  dsimp only
  rw [hsum_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c, w]
  ring

end Papers.arxiv_2209_03590
