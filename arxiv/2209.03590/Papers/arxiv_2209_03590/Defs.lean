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

public import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.BesselKernel
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.BetaProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic

/-!
# Core Definitions for `arxiv-2209.03590`

Core spectral zeta functions studied in Karlsson and Pallich,
*Volumes of spheres and special values of zeta functions of $\mathbb{Z}$ and
$\mathbb{Z}/n\mathbb{Z}$* (`arXiv:2209.03590`):

* `Papers.arxiv_2209_03590.zetaZ`: the meromorphic spectral zeta function of $\mathbb{Z}$,
  $\zeta_{\mathbb{Z}}(s) = 4^{-s} \pi^{-1/2} \Gamma(1/2 - s) / \Gamma(1 - s)$.
* `Papers.arxiv_2209_03590.completedZetaZ`: the completed function
  $Z(s) = \pi 2^s \zeta_{\mathbb{Z}}(s/2)$.
* `Papers.arxiv_2209_03590.zetaZMod`: the spectral zeta function of $\mathbb{Z}/n\mathbb{Z}$,
  $\zeta_{\mathbb{Z}/n\mathbb{Z}}(s) = 4^{-s} \sum_{k=1}^{n-1} (\sin(\pi k / n))^{-2s}$, bridged
  directly to the nonzero spectrum of the discrete Laplacian `zmodLaplacian` on `ZMod n`.

## Main declarations

* `Papers.arxiv_2209_03590.zetaZ`, `zetaZ_def`, `zetaZ_eq_Gamma_div_Gamma_sq`:
  definition and Dubout's $\Gamma(1 - 2s) / \Gamma(1 - s)^2$ identity.
* `Papers.arxiv_2209_03590.zetaZ_eq_mellin_besselI`, `zetaZ_eq_mellin_latticeHeatKernel`:
  Mellin transform representations
  $\zeta_{\mathbb{Z}}(s) = \Gamma(s)^{-1} \int_0^\infty e^{-2t} I_0(2t) t^{s-1}\,dt$
  for $0 < \mathrm{Re}(s) < 1/2$ on `Real.besselI 0` and `Lattice.heatKernel 1 0`.
* `Papers.arxiv_2209_03590.completedZetaZ`, `completedZetaZ_def`,
  `completedZetaZ_eq_sqrt_pi_mul_Gamma_div`, `cos_mul_completedZetaZ_eq_sin_mul`:
  definition and $s \leftrightarrow 1 - s$ functional symmetry.
* `Papers.arxiv_2209_03590.zmodLaplacian`, `zmodLaplacian_stdAddChar`,
  `zetaZMod`, `zetaZMod_def`, `zetaZMod_eq_sum_zmod`, `zetaZMod_neg_nat`,
  `zetaZMod_neg_half_sub_nat`, `zetaZMod_pos_nat`, `zetaZMod_zero`:
  discrete circle Laplacian on `ZMod n`, character eigenfunctions via `ZMod.stdAddChar`, spectral
  zeta function over `ZMod n \ {0}`, and specialization formulas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.03590`), Section 1:
* Lines 128–130: `zetaZ_eq_mellin_besselI`, `zetaZ_eq_mellin_latticeHeatKernel`.
* Lines 134–137: `completedZetaZ`, `cos_mul_completedZetaZ_eq_sin_mul`.
* Lines 152–156: `zetaZ`, `zetaZ_eq_Gamma_div_Gamma_sq`.
* Line 193: `zmodLaplacian`, `zmodLaplacian_stdAddChar`, `zetaZMod`, `zetaZMod_eq_sum_zmod`.

## Formalization Notes

None.
-/

public section

open scoped Real BigOperators Topology
open Complex Filter Set MeasureTheory

namespace Papers.arxiv_2209_03590

/-! ### Spectral Zeta Function of $\mathbb{Z}$ and Completed Function $Z(s)$ -/

/-- The meromorphic spectral zeta function of $\mathbb{Z}$,
$\zeta_{\mathbb{Z}}(s) = 4^{-s} \pi^{-1/2} \Gamma(1/2 - s) / \Gamma(1 - s)$. -/
noncomputable def zetaZ (s : ℂ) : ℂ :=
  (4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2 - s) *
    (Complex.Gamma (1 - s))⁻¹

/-- Definitional unfolding of `zetaZ`. -/
theorem zetaZ_def (s : ℂ) :
    zetaZ s =
      (4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma (1 / 2 - s) *
        (Complex.Gamma (1 - s))⁻¹ := by
  rfl

/-- Dubout's Gamma-ratio identity
$\zeta_{\mathbb{Z}}(s) = \Gamma(1 - 2s) / \Gamma(1 - s)^2$. -/
theorem zetaZ_eq_Gamma_div_Gamma_sq (s : ℂ) :
    zetaZ s = Complex.Gamma (1 - 2 * s) / Complex.Gamma (1 - s) ^ 2 :=
  Complex.Gamma_one_sub_two_mul_div_Gamma_sq s

/-- Real-valued expression for `zetaZ` at a real argument. -/
theorem zetaZ_ofReal (x : ℝ) :
    zetaZ (x : ℂ) =
      (((4 : ℝ) ^ (-x) * Real.pi ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2 - x) *
        (Real.Gamma (1 - x))⁻¹ : ℝ) : ℂ) := by
  rw [zetaZ_def]
  have h4 : (4 : ℂ) ^ (-(x : ℂ)) = (((4 : ℝ) ^ (-x) : ℝ) : ℂ) := by
    have := Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4) (-x)
    simpa using this.symm
  have hpi : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    have := Complex.ofReal_cpow (le_of_lt Real.pi_pos) (-(1 / 2 : ℝ))
    simpa using this.symm
  have hg1 : Complex.Gamma (1 / 2 - (x : ℂ)) = (Real.Gamma (1 / 2 - x) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  have hg2 : Complex.Gamma (1 - (x : ℂ)) = (Real.Gamma (1 - x) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  rw [h4, hpi, hg1, hg2]
  push_cast
  ring

/-- The completed spectral zeta function $Z(s) = \frac{1}{2} (2\pi) 2^s \zeta_{\mathbb{Z}}(s/2)
= \pi 2^s \zeta_{\mathbb{Z}}(s/2)$. -/
noncomputable def completedZetaZ (s : ℂ) : ℂ :=
  (Real.pi : ℂ) * (2 : ℂ) ^ s * zetaZ (s / 2)

/-- Definitional unfolding of `completedZetaZ`. -/
theorem completedZetaZ_def (s : ℂ) :
    completedZetaZ s = (Real.pi : ℂ) * (2 : ℂ) ^ s * zetaZ (s / 2) := by
  rfl

/-- Simplified Gamma-ratio formula $Z(s) = \sqrt{\pi}\,\Gamma((1 - s)/2) / \Gamma(1 - s/2)$. -/
theorem completedZetaZ_eq_sqrt_pi_mul_Gamma_div (s : ℂ) :
    completedZetaZ s =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma ((1 - s) / 2) / Complex.Gamma (1 - s / 2) := by
  rw [completedZetaZ_def, zetaZ_def]
  have h42 : (2 : ℂ) ^ s * (4 : ℂ) ^ (-(s / 2)) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
      Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0), ← Complex.exp_add]
    have hlog4 : Complex.log (4 : ℂ) = 2 * Complex.log (2 : ℂ) := by
      have h4r : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
      have h2r : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h4r, h2r, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4),
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
      have : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      rw [this]
      push_cast
      ring
    rw [hlog4]
    have hexp0 : Complex.log 2 * s + 2 * Complex.log 2 * -(s / 2) = 0 := by ring
    rw [hexp0, Complex.exp_zero]
  have hpi : (Real.pi : ℂ) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      have := Complex.ofReal_cpow (le_of_lt Real.pi_pos) (-(1 / 2 : ℝ))
      simpa using this.symm
    rw [h1, ← Complex.ofReal_mul]
    congr 1
    rw [Real.rpow_neg (le_of_lt Real.pi_pos), ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hsq]
    exact (Real.sq_sqrt (le_of_lt Real.pi_pos)).symm
  have harg : (1 / 2 : ℂ) - s / 2 = (1 - s) / 2 := by ring
  rw [harg]
  calc
    (Real.pi : ℂ) * (2 : ℂ) ^ s *
        ((4 : ℂ) ^ (-(s / 2)) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.Gamma ((1 - s) / 2) *
          (Complex.Gamma (1 - s / 2))⁻¹)
        = ((Real.pi : ℂ) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ))) *
            ((2 : ℂ) ^ s * (4 : ℂ) ^ (-(s / 2))) *
            Complex.Gamma ((1 - s) / 2) * (Complex.Gamma (1 - s / 2))⁻¹ := by ring
    _ = ((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma ((1 - s) / 2) /
          Complex.Gamma (1 - s / 2) := by
        rw [hpi, h42, mul_one, ← div_eq_mul_inv]

/-- Real-argument form of `completedZetaZ`. -/
theorem completedZetaZ_ofReal (x : ℝ) :
    completedZetaZ (x : ℂ) =
      ((Real.sqrt Real.pi * Real.Gamma ((1 - x) / 2) / Real.Gamma (1 - x / 2) : ℝ) : ℂ) := by
  rw [completedZetaZ_eq_sqrt_pi_mul_Gamma_div]
  have hg1 : Complex.Gamma ((1 - (x : ℂ)) / 2) = (Real.Gamma ((1 - x) / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  have hg2 : Complex.Gamma (1 - (x : ℂ) / 2) = (Real.Gamma (1 - x / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]
    congr 1
    push_cast
    ring
  rw [hg1, hg2]
  push_cast
  ring

/-- Functional equation of `completedZetaZ` under $s \leftrightarrow 1 - s$:
$\cos(\pi s / 2) Z(s) = \sin(\pi s / 2) Z(1 - s)$ away from poles of $Z(s)$ and $Z(1 - s)$. -/
theorem cos_mul_completedZetaZ_eq_sin_mul {s : ℂ}
    (hs1 : ∀ m : ℕ, (1 - s) / 2 ≠ -(m : ℂ)) (hs2 : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    Complex.cos ((Real.pi : ℂ) * s / 2) * completedZetaZ s =
      Complex.sin ((Real.pi : ℂ) * s / 2) * completedZetaZ (1 - s) := by
  rw [completedZetaZ_eq_sqrt_pi_mul_Gamma_div, completedZetaZ_eq_sqrt_pi_mul_Gamma_div]
  have harg1 : (1 - (1 - s)) / 2 = s / 2 := by ring
  have harg2 : 1 - (1 - s) / 2 = (1 + s) / 2 := by ring
  rw [harg1, harg2]
  have hrefl1 : Complex.Gamma ((1 - s) / 2) * Complex.Gamma ((1 + s) / 2) =
      (Real.pi : ℂ) / Complex.cos ((Real.pi : ℂ) * s / 2) := by
    have h := Complex.Gamma_mul_Gamma_one_sub ((1 - s) / 2)
    have h1 : 1 - (1 - s) / 2 = (1 + s) / 2 := by ring
    have h2 : (Real.pi : ℂ) * ((1 - s) / 2) = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 := by
      ring
    rw [h1, h2, Complex.sin_pi_div_two_sub] at h
    exact h
  have hrefl2 : Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    have h2 : (Real.pi : ℂ) * (s / 2) = (Real.pi : ℂ) * s / 2 := by ring
    rw [h2] at h
    exact h
  have hg1 : Complex.Gamma ((1 - s) / 2) ≠ 0 := Complex.Gamma_ne_zero hs1
  have hg2 : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hs2
  by_cases hc : Complex.cos ((Real.pi : ℂ) * s / 2) = 0
  · rw [hc, div_zero] at hrefl1
    have hgp : Complex.Gamma ((1 + s) / 2) = 0 := (mul_eq_zero.mp hrefl1).resolve_left hg1
    rw [hc, zero_mul, hgp, div_zero, mul_zero]
  · by_cases hsin : Complex.sin ((Real.pi : ℂ) * s / 2) = 0
    · rw [hsin, div_zero] at hrefl2
      have hgm : Complex.Gamma (1 - s / 2) = 0 := (mul_eq_zero.mp hrefl2).resolve_left hg2
      rw [hsin, zero_mul, hgm, div_zero, mul_zero]
    · have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hgp : Complex.Gamma ((1 + s) / 2) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hrefl1
        exact div_ne_zero hpi0 hc hrefl1.symm
      have hgm : Complex.Gamma (1 - s / 2) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hrefl2
        exact div_ne_zero hpi0 hsin hrefl2.symm
      have h1 : Complex.cos ((Real.pi : ℂ) * s / 2) *
          (Complex.Gamma ((1 - s) / 2) * Complex.Gamma ((1 + s) / 2)) = (Real.pi : ℂ) := by
        rw [hrefl1, mul_div_cancel₀ _ hc]
      have h2 : Complex.sin ((Real.pi : ℂ) * s / 2) *
          (Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2)) = (Real.pi : ℂ) := by
        rw [hrefl2, mul_div_cancel₀ _ hsin]
      have hcross : Complex.cos ((Real.pi : ℂ) * s / 2) *
            (((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma ((1 - s) / 2)) *
            Complex.Gamma ((1 + s) / 2) =
          Complex.sin ((Real.pi : ℂ) * s / 2) *
            (((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.Gamma (s / 2)) *
            Complex.Gamma (1 - s / 2) := by
        linear_combination ((Real.sqrt Real.pi : ℝ) : ℂ) * (h1 - h2)
      rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hgm hgp]
      exact hcross

/-! ### Mellin Transform Representation of $\zeta_{\mathbb{Z}}(s)$ -/

/-- For `0 < a` and `0 < s.re`, the scaled Gamma integral
$\int_0^\infty e^{-a t} t^{s-1}\,dt = a^{-s} \Gamma(s)$. -/
private lemma integral_exp_neg_mul_cpow_Ioi {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
      ((a : ℝ) : ℂ) ^ (-s) * Complex.Gamma s := by
  have hGamma : Complex.Gamma s =
      ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [Complex.Gamma_eq_integral hs]
    rfl
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ ((Real.exp (-u) : ℝ) : ℂ) * (u : ℂ) ^ (s - 1)) (0 : ℝ) ha
  simp only [mul_zero] at hsub
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ((Real.exp (-(a * t)) : ℝ) : ℂ) * ((a * t : ℝ) : ℂ) ^ (s - 1))
      (fun t : ℝ ↦ ((a : ℝ) : ℂ) ^ (s - 1) *
        (((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))) (Set.Ioi 0) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    have hmul : ((a * t : ℝ) : ℂ) ^ (s - 1) = ((a : ℝ) : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (le_of_lt ha) (le_of_lt ht0)]
    rw [hmul]
    ring
  have hrew : ∫ t in Set.Ioi (0 : ℝ),
      ((Real.exp (-(a * t)) : ℝ) : ℂ) * ((a * t : ℝ) : ℂ) ^ (s - 1) =
      ((a : ℝ) : ℂ) ^ (s - 1) *
        ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-(a * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.integral_const_mul]
  rw [hrew, ← hGamma] at hsub
  have haC : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hapow : ((a : ℝ) : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero haC]
    exact Complex.exp_ne_zero _
  have hsmul : (a⁻¹ : ℝ) • Complex.Gamma s = ((a : ℝ) : ℂ)⁻¹ * Complex.Gamma s := by
    rw [Complex.real_smul, Complex.ofReal_inv]
  rw [hsmul] at hsub
  have hinv : ((a : ℝ) : ℂ) ^ (s - 1) * ((a : ℝ) : ℂ) ^ (-s) = ((a : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ haC]
    have : s - 1 + -s = (-1 : ℂ) := by ring
    rw [this, Complex.cpow_neg_one]
  apply mul_left_cancel₀ hapow
  rw [hsub, ← mul_assoc, hinv]

/-- Beta evaluation of the sine power integral
$\int_0^{\pi/2} (\sin u)^{-2s}\,du = \frac{1}{2} \sqrt{\pi} \Gamma(1/2 - s) / \Gamma(1 - s)$
for $\mathrm{Re}(s) < 1/2$. -/
private lemma integral_sin_cpow_Ioo_pi_div_two {s : ℂ} (hs1 : s.re < 1 / 2) :
    ∫ u in (0 : ℝ)..(Real.pi / 2), ((Real.sin u : ℝ) : ℂ) ^ (-(2 * s)) =
      (1 / 2 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.Gamma (1 / 2 - s) / Complex.Gamma (1 - s) := by
  have hsub := TauCeti.integral_comp_sin_eq_integral_rpow
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (by simp [le_of_lt (half_pos Real.pi_pos)])
    (by simp [abs_of_nonneg (le_of_lt (half_pos Real.pi_pos))])
    (fun t : ℝ ↦ (t : ℂ) ^ (-(2 * s)))
  simp only [Real.sin_zero, Real.sin_pi_div_two] at hsub
  rw [hsub]
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div (1 / 2 - s) (1 / 2)
    (by simp; linarith) (by norm_num)
  have hgamma_half : Complex.Gamma (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  have hadd : (1 / 2 - s) + (1 / 2 : ℂ) = 1 - s := by ring
  rw [hgamma_half, hadd] at hbeta
  have hcv : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (-1 / 2 : ℝ) • (t : ℂ) ^ (-(2 * s)) =
      (1 / 2 : ℂ) * Complex.betaIntegral (1 / 2 - s) (1 / 2) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hbij : Set.InjOn (fun t : ℝ ↦ t ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      nlinarith [hx.1, hy.1]
    have himg : (fun t : ℝ ↦ t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr hy0, ?_⟩, Real.sq_sqrt (le_of_lt hy0)⟩
        rw [Real.sqrt_lt' (by norm_num)]
        simpa using hy1
    have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t) (Set.Ioo (0 : ℝ) 1) t := by
      intro t _
      simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hderiv hbij
      (fun x : ℝ ↦ (x : ℂ) ^ (1 / 2 - s - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1))
    rw [himg] at hcov
    rw [hcov, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1mt : 0 < 1 - t ^ 2 := by nlinarith
    have habs : |2 * t| = 2 * t := abs_of_pos (by linarith)
    rw [habs, Complex.real_smul, Complex.real_smul]
    have hcp1 : ((t ^ 2 : ℝ) : ℂ) ^ (1 / 2 - s - 1) = (t : ℂ) ^ (-(2 * s) - 1) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
      have ht2C : ((t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos ht0))
      rw [Complex.cpow_def_of_ne_zero ht2C, Complex.cpow_def_of_ne_zero htC]
      congr 1
      rw [← Complex.ofReal_log (le_of_lt (sq_pos_of_pos ht0)),
        ← Complex.ofReal_log (le_of_lt ht0), Real.log_pow]
      push_cast
      ring
    have hcp2 : (1 - ((t ^ 2 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) =
        (((1 - t ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
      have hsubc : (1 : ℂ) - ((t ^ 2 : ℝ) : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hsubc, Complex.ofReal_cpow (le_of_lt h1mt)]
      congr 1
      norm_num
    have htmul : (t : ℂ) * (t : ℂ) ^ (-(2 * s) - 1) = (t : ℂ) ^ (-(2 * s)) := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht0)
      calc
        (t : ℂ) * (t : ℂ) ^ (-(2 * s) - 1)
            = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(2 * s) - 1) := by rw [Complex.cpow_one]
        _ = (t : ℂ) ^ (1 + (-(2 * s) - 1)) := (Complex.cpow_add _ _ htC).symm
        _ = (t : ℂ) ^ (-(2 * s)) := by congr 1; ring
    rw [hcp1, hcp2]
    push_cast
    calc
      (((1 - t ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(2 * s))
          = (((1 - t ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
              ((t : ℂ) * (t : ℂ) ^ (-(2 * s) - 1)) := by rw [htmul]
      _ = (1 / 2 : ℂ) * (2 * (t : ℂ) *
            ((t : ℂ) ^ (-(2 * s) - 1) * (((1 - t ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ))) := by ring
  rw [hcv, hbeta]
  ring

/-- Integral representation
$e^{-2t} I_0(2t) = \frac{2}{\pi} \int_0^{\pi/2} e^{-4 t \sin^2 u}\,du$. -/
private lemma exp_neg_two_mul_besselI_zero (t : ℝ) :
    Real.exp (-2 * t) * Real.besselI 0 (2 * t) =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(4 * t * Real.sin u ^ 2)) := by
  have hb := Real.integral_exp_mul_cos_mul_cos (2 * t) 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hb
  have h1 : Real.besselI 0 (2 * t) = (2 * Real.pi)⁻¹ * ∫ θ in -Real.pi..Real.pi,
      Real.exp (2 * t * Real.cos θ) := by
    rw [hb]
    field_simp [Real.pi_ne_zero]
  have hcont : Continuous (fun θ : ℝ ↦ Real.exp (2 * t * Real.cos θ)) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  have heven : ∫ θ in -Real.pi..Real.pi, Real.exp (2 * t * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * t * Real.cos θ) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := -Real.pi) (b := 0) (c := Real.pi)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    rw [← hsplit]
    have hneg : ∫ θ in -Real.pi..0, Real.exp (2 * t * Real.cos θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * t * Real.cos θ) := by
      have hc := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := 0)
        (fun θ : ℝ ↦ Real.exp (2 * t * Real.cos θ))
      simp only [neg_zero, neg_neg, Real.cos_neg] at hc
      exact hc
    rw [hneg]
    ring
  have hhalf : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (2 * t * Real.cos θ) =
      2 * ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (2 * t * Real.cos (2 * u)) := by
    have hc := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (c := (2 : ℝ)) (fun θ : ℝ ↦ Real.exp (2 * t * Real.cos θ))
    simp only [mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at hc
    have hc' := hc (by norm_num)
    linarith
  have hcongr : ∫ u in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-2 * t) * Real.exp (2 * t * Real.cos (2 * u)) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-(4 * t * Real.sin u ^ 2)) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← Real.exp_add, Real.cos_two_mul']
    congr 1
    have hsc := Real.sin_sq_add_cos_sq u
    linear_combination 2 * t * hsc
  rw [h1, heven, hhalf]
  calc
    Real.exp (-2 * t) *
        ((2 * Real.pi)⁻¹ * (2 * (2 * ∫ u in (0 : ℝ)..(Real.pi / 2),
          Real.exp (2 * t * Real.cos (2 * u)))))
        = (2 / Real.pi) * (Real.exp (-2 * t) * ∫ u in (0 : ℝ)..(Real.pi / 2),
            Real.exp (2 * t * Real.cos (2 * u))) := by
          field_simp [Real.pi_ne_zero]
    _ = (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-2 * t) * Real.exp (2 * t * Real.cos (2 * u)) := by
          rw [intervalIntegral.integral_const_mul]
    _ = (2 / Real.pi) * ∫ u in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-(4 * t * Real.sin u ^ 2)) := by rw [hcongr]

/-- Mellin transform representation of the spectral zeta function of $\mathbb{Z}$:
for $0 < \mathrm{Re}(s) < 1/2$,
$$\zeta_{\mathbb{Z}}(s) = \frac{1}{\Gamma(s)} \int_0^\infty e^{-2t} I_0(2t) t^{s-1}\,dt.$$ -/
theorem zetaZ_eq_mellin_besselI {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2) :
    zetaZ s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          ((Real.exp (-2 * t) * Real.besselI 0 (2 * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
  set S : Set ℝ := Set.Ioi (0 : ℝ)
  set U : Set ℝ := Set.Ioo (0 : ℝ) (Real.pi / 2)
  set F : ℝ × ℝ → ℂ := fun p ↦
    ((Real.exp (-(4 * p.1 * Real.sin p.2 ^ 2)) : ℝ) : ℂ) * (p.1 : ℂ) ^ (s - 1)
  have hpi2 : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hF_meas : AEStronglyMeasurable F ((volume.restrict S).prod (volume.restrict U)) := by
    have hcont : ContinuousOn F (S ×ˢ U) := by
      refine ContinuousOn.mul ?_ ?_
      · refine Continuous.continuousOn ?_
        exact Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (Continuous.neg ((continuous_const.mul continuous_fst).mul
              ((Real.continuous_sin.comp continuous_snd).pow 2))))
      · intro p hp
        refine ContinuousAt.continuousWithinAt ?_
        have hp1 : 0 < p.1 := hp.1
        have hp0 : (p.1 : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hp1)
        exact ContinuousAt.comp (g := fun z : ℂ ↦ z ^ (s - 1)) (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ))
          (_root_.continuousAt_cpow_const hp0)
          (Complex.continuous_ofReal.comp continuous_fst).continuousAt
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
  have hnorm_eq : ∀ p : ℝ × ℝ, p.1 ∈ S → p.2 ∈ U →
      ‖F p‖ = Real.exp (-(4 * Real.sin p.2 ^ 2 * p.1)) * p.1 ^ (s.re - 1) := by
    intro ⟨t, u⟩ ht hu
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp only [Complex.sub_re, Complex.one_re]
    congr 2
    ring
  have hinner_int : ∀ u ∈ U,
      ∫ t in S, ‖F (t, u)‖ = (4 * Real.sin u ^ 2) ^ (-s.re) * Real.Gamma s.re := by
    intro u hu
    have hsin : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have ha : 0 < 4 * Real.sin u ^ 2 := by positivity
    have hcongr : Set.EqOn (fun t ↦ ‖F (t, u)‖)
        (fun t ↦ t ^ (s.re - 1) * Real.exp (-(4 * Real.sin u ^ 2 * t))) S := by
      intro t ht
      dsimp only
      rw [hnorm_eq (t, u) ht hu, mul_comm]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 ha]
    rw [one_div, Real.inv_rpow (le_of_lt ha), Real.rpow_neg (le_of_lt ha)]
  have hsin_int : IntegrableOn (fun u : ℝ ↦ (Real.sin u) ^ (-(2 * s.re))) U volume := by
    have hdom : IntegrableOn (fun u : ℝ ↦ ((2 / Real.pi) ^ (-(2 * s.re))) * u ^ (-(2 * s.re)))
        U volume := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(2 * s.re))) volume 0 (Real.pi / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hpi2)] at h1
      exact h1.const_mul _
    refine hdom.mono' ?_ ?_
    · have hcont : ContinuousOn (fun u : ℝ ↦ Real.sin u ^ (-(2 * s.re))) U := by
        intro u hu
        have hsin : 0 < Real.sin u :=
          Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
        exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hsin))).comp
          Real.continuous_sin.continuousAt |>.continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsin_pos : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hjordan : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin hu.1.le hu.2.le
      have h2pi_pos : (0 : ℝ) < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
      have hprod_pos : (0 : ℝ) < 2 / Real.pi * u := mul_pos h2pi_pos hu.1
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hsin_pos _),
        ← Real.mul_rpow (le_of_lt h2pi_pos) (le_of_lt hu.1)]
      exact Real.rpow_le_rpow_of_nonpos hprod_pos hjordan (by linarith)
  have hF_int : Integrable F ((volume.restrict S).prod (volume.restrict U)) := by
    rw [MeasureTheory.integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsin : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have ha : 0 < 4 * Real.sin u ^ 2 := by positivity
      have hint_real : IntegrableOn
          (fun t : ℝ ↦ Real.exp (-(4 * Real.sin u ^ 2 * t)) * t ^ (s.re - 1)) S volume := by
        have hg := Real.GammaIntegral_convergent hs0
        have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (f := fun x : ℝ ↦ Real.exp (-x) * x ^ (s.re - 1)) (c := (0 : ℝ)) ha).mpr
          (by simpa [mul_zero] using hg)
        have heq : Set.EqOn
            (fun t : ℝ ↦
              Real.exp (-(4 * Real.sin u ^ 2 * t)) * (4 * Real.sin u ^ 2 * t) ^ (s.re - 1))
            (fun t : ℝ ↦ (4 * Real.sin u ^ 2) ^ (s.re - 1) *
              (Real.exp (-(4 * Real.sin u ^ 2 * t)) * t ^ (s.re - 1))) S := by
          intro t ht
          dsimp only
          have ht0 : 0 < t := ht
          rw [Real.mul_rpow (le_of_lt ha) (le_of_lt ht0)]
          ring
        have hscaled : IntegrableOn
            (fun t : ℝ ↦ (4 * Real.sin u ^ 2) ^ (s.re - 1) *
              (Real.exp (-(4 * Real.sin u ^ 2 * t)) * t ^ (s.re - 1))) S volume :=
          hcomp.congr_fun heq measurableSet_Ioi
        have hne : (4 * Real.sin u ^ 2) ^ (s.re - 1) ≠ 0 :=
          ne_of_gt (Real.rpow_pos_of_pos ha _)
        have hmul : IntegrableOn
            (fun t : ℝ ↦ ((4 * Real.sin u ^ 2) ^ (s.re - 1))⁻¹ *
              ((4 * Real.sin u ^ 2) ^ (s.re - 1) *
                (Real.exp (-(4 * Real.sin u ^ 2 * t)) * t ^ (s.re - 1)))) S volume :=
          hscaled.const_mul ((4 * Real.sin u ^ 2) ^ (s.re - 1))⁻¹
        refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [inv_mul_cancel_left₀ hne]
      refine hint_real.mono' ?_ ?_
      · have hcont : ContinuousOn (fun t : ℝ ↦ F (t, u)) S := by
          intro t ht
          refine ContinuousAt.continuousWithinAt ?_
          refine ContinuousAt.mul ?_ ?_
          · exact (Complex.continuous_ofReal.comp
              (Real.continuous_exp.comp
                (Continuous.neg ((continuous_const.mul continuous_id).mul
                  continuous_const)))).continuousAt
          · have ht1 : 0 < t := ht
            have ht0 : (t : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ht1)
            exact (_root_.continuousAt_cpow_const ht0).comp Complex.continuous_ofReal.continuousAt
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [hnorm_eq (t, u) ht hu]
    · have hcongr : Set.EqOn
          (fun u : ℝ ↦ ((4 : ℝ) ^ (-s.re) * Real.Gamma s.re) * (Real.sin u) ^ (-(2 * s.re)))
          (fun u : ℝ ↦ ∫ t in S, ‖F (t, u)‖) U := by
        intro u hu
        dsimp only
        rw [hinner_int u hu]
        have hsin : 0 < Real.sin u :=
          Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (Real.sin u) 2,
          ← Real.rpow_mul (le_of_lt hsin)]
        have hexp : (2 : ℕ) * (-s.re) = -(2 * s.re) := by push_cast; ring
        rw [hexp]
        ring
      have hmul : IntegrableOn
          (fun u : ℝ ↦ ((4 : ℝ) ^ (-s.re) * Real.Gamma s.re) * (Real.sin u) ^ (-(2 * s.re)))
          U volume := hsin_int.const_mul _
      exact hmul.congr_fun hcongr measurableSet_Ioo
  have hfubini := MeasureTheory.integral_prod_symm F hF_int
  rw [MeasureTheory.integral_prod F hF_int] at hfubini
  have hlhs : ∫ u in U, ∫ t in S, F (t, u) =
      (Real.pi / 2 : ℂ) * Complex.Gamma s * zetaZ s := by
    have h1 : Set.EqOn (fun u : ℝ ↦ ∫ t in S, F (t, u))
        (fun u : ℝ ↦ (4 : ℂ) ^ (-s) * Complex.Gamma s *
          ((Real.sin u : ℝ) : ℂ) ^ (-(2 * s))) U := by
      intro u hu
      dsimp only
      have hsin : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have ha : 0 < 4 * Real.sin u ^ 2 := by positivity
      have hrewrite : ∫ t in S, F (t, u) =
          ∫ t in S, ((Real.exp (-(4 * Real.sin u ^ 2 * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        simp only [F]
        congr 3
        ring
      rw [hrewrite, integral_exp_neg_mul_cpow_Ioi ha hs0]
      have h4s : ((4 * Real.sin u ^ 2 : ℝ) : ℂ) ^ (-s) =
          (4 : ℂ) ^ (-s) * ((Real.sin u : ℝ) : ℂ) ^ (-(2 * s)) := by
        have hsinC : ((Real.sin u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsin)
        have hsin2C : ((Real.sin u ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos hsin))
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (sq_nonneg _)]
        have h4c : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
        rw [h4c]
        congr 1
        rw [Complex.cpow_def_of_ne_zero hsin2C, Complex.cpow_def_of_ne_zero hsinC]
        congr 1
        rw [← Complex.ofReal_log (le_of_lt (sq_pos_of_pos hsin)),
          ← Complex.ofReal_log (le_of_lt hsin), Real.log_pow]
        push_cast
        ring
      rw [h4s]
      ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h1,
      MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hpi2),
      integral_sin_cpow_Ioo_pi_div_two hs1, zetaZ_def]
    have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) =
        (Real.pi : ℂ) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) := by
      have h1 : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.pi ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        have := Complex.ofReal_cpow (le_of_lt Real.pi_pos) (-(1 / 2 : ℝ))
        simpa using this.symm
      rw [h1, ← Complex.ofReal_mul]
      congr 1
      rw [Real.rpow_neg (le_of_lt Real.pi_pos), ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
      field_simp [hsq]
      exact Real.sq_sqrt (le_of_lt Real.pi_pos)
    rw [hsqrt]
    ring
  have hrhs : ∫ t in S, ∫ u in U, F (t, u) =
      (Real.pi / 2 : ℂ) *
        ∫ t in S, ((Real.exp (-2 * t) * Real.besselI 0 (2 * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [F]
    rw [MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_of_lt hpi2),
      intervalIntegral.integral_ofReal, exp_neg_two_mul_besselI_zero]
    push_cast
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi0]
  rw [hlhs, hrhs] at hfubini
  have hpi2C : (Real.pi / 2 : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero this (by norm_num)
  have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hcancel : Complex.Gamma s * zetaZ s =
      ∫ t in S, ((Real.exp (-2 * t) * Real.besselI 0 (2 * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    apply mul_left_cancel₀ hpi2C
    calc
      (Real.pi / 2 : ℂ) * (Complex.Gamma s * zetaZ s)
          = (Real.pi / 2 : ℂ) * Complex.Gamma s * zetaZ s := by ring
      _ = (Real.pi / 2 : ℂ) *
            ∫ t in S, ((Real.exp (-2 * t) * Real.besselI 0 (2 * t) : ℝ) : ℂ) *
              (t : ℂ) ^ (s - 1) := hfubini.symm
  rw [← hcancel, inv_mul_cancel_left₀ hGne]

section
open PaperLib

/-- Mellin transform of the canonical lattice heat kernel `Lattice.heatKernel 1 0` at the origin of
`ℤ` (unit hopping rate): for $0 < \mathrm{Re}(s) < 1/2$,
$$\zeta_{\mathbb{Z}}(s) = \frac{1}{\Gamma(s)} \int_0^\infty K_0(t)\, t^{s-1}\,dt.$$ -/
theorem zetaZ_eq_mellin_latticeHeatKernel {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1 / 2) :
    zetaZ s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (Lattice.heatKernel 1 0 t : ℂ) * (t : ℂ) ^ (s - 1) := by
  rw [zetaZ_eq_mellin_besselI hs0 hs1]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [Lattice.heatKernel_def]

end

/-! ### Spectral Zeta Function of the Discrete Circle $\mathbb{Z}/n\mathbb{Z}$ -/

/-- The discrete Laplacian on the cyclic group `ZMod n` (Cayley graph with generators `{±1}`):
$(\Delta f)(x) = 2 f(x) - f(x + 1) - f(x - 1)$. -/
def zmodLaplacian (n : ℕ) (f : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  2 * f x - f (x + 1) - f (x - 1)

/-- Definitional unfolding of `zmodLaplacian`. -/
theorem zmodLaplacian_def (n : ℕ) (f : ZMod n → ℂ) :
    zmodLaplacian n f = fun x ↦ 2 * f x - f (x + 1) - f (x - 1) := by
  rfl

/-- Pointwise evaluation of `zmodLaplacian`. -/
@[simp]
theorem zmodLaplacian_apply (n : ℕ) (f : ZMod n → ℂ) (x : ZMod n) :
    zmodLaplacian n f x = 2 * f x - f (x + 1) - f (x - 1) := by
  rfl

/-- Every additive character `y ↦ ZMod.stdAddChar (k * y)` on `ZMod n` (`n ≥ 1`) is an
eigenfunction of `zmodLaplacian n` with eigenvalue $4 \sin^2(\pi k / n)$. -/
theorem zmodLaplacian_stdAddChar (n : ℕ) [NeZero n] (k x : ZMod n) :
    zmodLaplacian n (fun y : ZMod n ↦ ZMod.stdAddChar (k * y)) x =
      ((4 * Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) *
        ZMod.stdAddChar (k * x) := by
  rw [zmodLaplacian_apply]
  have hp : k * (x + 1) = k * x + k := by ring
  have hm : k * (x - 1) = k * x + (-k) := by ring
  rw [hp, hm, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have hk_pos : k = (((k.val : ℤ) : ZMod n)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hk_neg : -k = ((-((k.val : ℤ)) : ℤ) : ZMod n) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
  have hchar_pos : ZMod.stdAddChar k = Complex.exp ((θ : ℂ) * Complex.I) := by
    conv_lhs => rw [hk_pos]
    rw [ZMod.stdAddChar_coe]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hchar_neg : ZMod.stdAddChar (-k) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    conv_lhs => rw [hk_neg]
    rw [ZMod.stdAddChar_coe]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hsum : ZMod.stdAddChar k + ZMod.stdAddChar (-k) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [hchar_pos, hchar_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      Complex.cos, show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring]
    ring
  have htrig : 2 - 2 * Real.cos θ = 4 * Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) ^ 2 := by
    have h2 : θ = 2 * (Real.pi * (k.val : ℝ) / (n : ℝ)) := by simp only [θ]; ring
    rw [h2, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (k.val : ℝ) / (n : ℝ))
    linarith
  calc 2 * ZMod.stdAddChar (k * x) -
        ZMod.stdAddChar (k * x) * ZMod.stdAddChar k -
        ZMod.stdAddChar (k * x) * ZMod.stdAddChar (-k)
      = (2 - (ZMod.stdAddChar k + ZMod.stdAddChar (-k))) * ZMod.stdAddChar (k * x) := by ring
    _ = ((2 - 2 * Real.cos θ : ℝ) : ℂ) * ZMod.stdAddChar (k * x) := by
        rw [hsum]; push_cast; ring
    _ = ((4 * Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) *
          ZMod.stdAddChar (k * x) := by rw [htrig]

/-- The spectral zeta function of the discrete circle $\mathbb{Z}/n\mathbb{Z}$:
$$\zeta_{\mathbb{Z}/n\mathbb{Z}}(s)
  = \frac{1}{4^s} \sum_{k=1}^{n-1} \frac{1}{\sin(\pi k / n)^{2s}}.$$ -/
noncomputable def zetaZMod (n : ℕ) (s : ℂ) : ℂ :=
  (4 : ℂ) ^ (-s) *
    ∑ k ∈ Finset.Ico 1 n, ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) ^ (-(2 * s))

/-- Definitional unfolding of `zetaZMod`. -/
theorem zetaZMod_def (n : ℕ) (s : ℂ) :
    zetaZMod n s =
      (4 : ℂ) ^ (-s) *
        ∑ k ∈ Finset.Ico 1 n, ((Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) : ℝ) : ℂ) ^ (-(2 * s)) := by
  rfl

/-- Representation of `zetaZMod n s` directly as the spectral sum
$\sum_{k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}} \lambda_k^{-s}$ over the nonzero eigenvalues
$\lambda_k = 4 \sin^2(\pi k / n)$ of `zmodLaplacian n` on `ZMod n`. -/
theorem zetaZMod_eq_sum_zmod (n : ℕ) [NeZero n] (s : ℂ) :
    zetaZMod n s =
      ∑ k ∈ Finset.univ.erase (0 : ZMod n),
        ((4 * Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) ^ (-s) := by
  rw [zetaZMod_def, Finset.mul_sum]
  symm
  refine Finset.sum_nbij ZMod.val ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_erase] at hk
    rw [Finset.mem_Ico]
    have hk0 : k.val ≠ 0 := fun h0 ↦ hk.1 ((ZMod.val_eq_zero k).mp h0)
    exact ⟨Nat.pos_of_ne_zero hk0, ZMod.val_lt k⟩
  · intro k₁ _ k₂ _ heq
    exact ZMod.val_injective n heq
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Ico] at hj
    have hval : ((j : ZMod n)).val = j := ZMod.val_natCast_of_lt hj.2
    refine ⟨(j : ZMod n), ?_, hval⟩
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    rw [h0, ZMod.val_zero] at hval
    omega
  · intro k hk
    rw [Finset.mem_erase] at hk
    have hk0 : k.val ≠ 0 := fun h0 ↦ hk.1 ((ZMod.val_eq_zero k).mp h0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hk_pos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hangle_lt : Real.pi * (k.val : ℝ) / (n : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (ZMod.val_lt k)) Real.pi_pos
    have hsin_pos : 0 < Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) hangle_lt
    have hsinC : ((Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hsin_pos)
    have hsin2C : ((Real.sin (Real.pi * (k.val : ℝ) / (n : ℝ)) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sq_pos_of_pos hsin_pos))
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (sq_nonneg _),
      show ((4 : ℝ) : ℂ) = (4 : ℂ) by norm_num]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hsin2C, Complex.cpow_def_of_ne_zero hsinC]
    congr 1
    rw [← Complex.ofReal_log (le_of_lt (sq_pos_of_pos hsin_pos)),
      ← Complex.ofReal_log (le_of_lt hsin_pos), Real.log_pow]
    push_cast
    ring

/-- Evaluation of `zetaZMod` at a negative integer `-m`:
$\zeta_{\mathbb{Z}/n\mathbb{Z}}(-m) = 2^{2m} \sum_{k=1}^{n-1} \sin^{2m}(\pi k / n)$. -/
theorem zetaZMod_neg_nat (n m : ℕ) :
    zetaZMod n (-(m : ℂ)) =
      (((2 : ℝ) ^ (2 * m) * ∑ k ∈ Finset.Ico 1 n,
        Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ (2 * m) : ℝ) : ℂ) := by
  rw [zetaZMod_def]
  have h4 : (4 : ℂ) ^ (-(-(m : ℂ))) = (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) := by
    rw [neg_neg, Complex.cpow_natCast]
    push_cast
    rw [pow_mul]
    norm_num
  rw [h4]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : -(2 * -(m : ℂ)) = ((2 * m : ℕ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.cpow_natCast]

/-- Evaluation of `zetaZMod` at a negative half-integer `-(1/2) - m`:
$\zeta_{\mathbb{Z}/n\mathbb{Z}}(-1/2 - m) = 2^{2m+1} \sum_{k=1}^{n-1} \sin^{2m+1}(\pi k / n)$. -/
theorem zetaZMod_neg_half_sub_nat (n m : ℕ) :
    zetaZMod n (-(1 / 2 : ℂ) - (m : ℂ)) =
      (((2 : ℝ) ^ (2 * m + 1) * ∑ k ∈ Finset.Ico 1 n,
        Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ (2 * m + 1) : ℝ) : ℂ) := by
  rw [zetaZMod_def]
  have h4 : (4 : ℂ) ^ (-(-(1 / 2 : ℂ) - (m : ℂ))) = (((2 : ℝ) ^ (2 * m + 1) : ℝ) : ℂ) := by
    have he : -(-(1 / 2 : ℂ) - (m : ℂ)) = (((m : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [he]
    have hof := Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4) ((m : ℝ) + 1 / 2)
    have h4c : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
    rw [← h4c, ← hof]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * ((m : ℝ) + 1 / 2) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [h4]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : -(2 * (-(1 / 2 : ℂ) - (m : ℂ))) = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.cpow_natCast]

/-- Evaluation of `zetaZMod` at a positive integer `m`:
$\zeta_{\mathbb{Z}/n\mathbb{Z}}(m) = 4^{-m} \sum_{k=1}^{n-1} \sin(\pi k / n)^{-2m}$. -/
theorem zetaZMod_pos_nat (n m : ℕ) :
    zetaZMod n (m : ℂ) =
      ((((4 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.Ico 1 n,
        (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ (2 * m))⁻¹ : ℝ) : ℂ) := by
  rw [zetaZMod_def]
  have h4 : (4 : ℂ) ^ (-(m : ℂ)) = ((((4 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
    push_cast
    rfl
  rw [h4]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : -(2 * (m : ℂ)) = -((2 * m : ℕ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]

/-- Value at $s = 0$: $\zeta_{\mathbb{Z}/n\mathbb{Z}}(0) = n - 1$ for $n \ge 1$. -/
theorem zetaZMod_zero {n : ℕ} (hn : 1 ≤ n) :
    zetaZMod n 0 = ((n - 1 : ℕ) : ℂ) := by
  rw [zetaZMod_def]
  simp [hn]

end Papers.arxiv_2209_03590
