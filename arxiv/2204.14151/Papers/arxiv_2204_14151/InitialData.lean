/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Min Li, Weipeng Zhu,
   "Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space",
   arXiv:2204.14151, https://arxiv.org/abs/2204.14151, DOI:
   https://doi.org/10.1007/s00605-023-01882-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PseudoParabolic.Sobolev1D
public import Papers.arxiv_2204_14151.LittlewoodPaley
public import TauCeti.Analysis.Sobolev.BesselPotential.Besov

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Oscillatory Initial Data and Dyadic Square Lower Bounds for Degasperis–Procesi

This module constructs the frequency-localized Schwartz wave packets and oscillatory initial data
`(u₀, ρ₀)` for the norm-inflation proof of the two-component Degasperis–Procesi system in critical
Besov space (`arXiv:2204.14151`), using Mathlib's `2π` Fourier normalization, and proves
Lemmas 3.1 and 3.2.

## Main declarations

* `Papers.arxiv_2204_14151.thetaBump`, `Papers.arxiv_2204_14151.thetaHat`,
  `Papers.arxiv_2204_14151.theta`, `Papers.arxiv_2204_14151.phi`,
  `Papers.arxiv_2204_14151.indexSetN`, `Papers.arxiv_2204_14151.besovWindowNorm`:
  wave-packet building blocks, dyadic index window `ℕ(n)`, and restricted Besov window norm.
* `Papers.arxiv_2204_14151.uZeroSchwartz`, `Papers.arxiv_2204_14151.uZeroWkp`,
  `Papers.arxiv_2204_14151.uZeroBesov`, `Papers.arxiv_2204_14151.rhoZeroSchwartz`,
  `Papers.arxiv_2204_14151.rhoZeroWkp`, `Papers.arxiv_2204_14151.rhoZeroBesov`: initial data
  `(u₀, ρ₀)` in Schwartz, `W^{k,2}(ℝ)`, and Besov.
* `Papers.arxiv_2204_14151.exists_rhoZero_linfty_and_besov_le`: `O(n^{-1/2} log n)` upper
  bounds for `ρ₀`.
* `Papers.arxiv_2204_14151.rhoZeroSqSchwartz`, `Papers.arxiv_2204_14151.rhoZeroSqBesov`,
  `Papers.arxiv_2204_14151.boldB`,
  `Papers.arxiv_2204_14151.exists_besovWindowNorm_rhoZeroSq_ge`: asymptotic `c (log n)²` lower
  bound for the dyadic window sum of `ρ₀²`.

## Source correspondence

* `arXiv:2204.14151` (`main.tex`):
  * Section 3 & Lemma 3.1: `theta`, `phi`,
    `indexSetN`, `besovWindowNorm`, `uZero*`, `rhoZero*`, `fourier_rhoZeroSchwartz_support`,
    `littlewoodPaleyBlock_rhoZeroSchwartz`, `norm_rhoZeroBesov_eq`,
    `exists_phi_add_checkChi_decay`, `norm_wkpEval1D_rhoZeroWkp`,
    `exists_rhoZero_linfty_and_besov_le`.
  * Section 3.1, Lemma 3.2:
    `rhoZeroSqSchwartz`, `rhoZeroSqBesov`, `boldB`, `paperBlock_rhoZeroSqSchwartz_eq`,
    `exists_capU2_block_linfty_le`, `capU11_block_boldB_ge`,
    `exists_capU12_block_boldB_le`, `exists_besovWindowNorm_rhoZeroSq_ge`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Filter MeasureTheory Metric Set Topology FourierTransform ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace SchwartzMap ZeroAtInfty

/-! ### 1. Frequency-Localized Wave Packets and Initial Data `(u₀, ρ₀)` -/

/-- Smooth radial 1D frequency cutoff `ContDiffBump (0 : ℝ)` with inner radius `1 / 200` and outer
radius `1 / 100`. -/
def thetaBump : ContDiffBump (0 : ℝ) := ⟨1 / 200, 1 / 100, by positivity, by norm_num⟩
@[simp] theorem thetaBump_rIn : thetaBump.rIn = 1 / 200 := (rfl)
@[simp] theorem thetaBump_rOut : thetaBump.rOut = 1 / 100 := (rfl)

/-- Smooth even Schwartz bump `θ̂ ∈ 𝓢(ℝ, ℂ)` equal to `1` on `|ξ| ≤ 1 / 200` and supported in
`|ξ| < 1 / 100`. -/
def thetaHat : 𝓢(ℝ, ℂ) :=
  (thetaBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp thetaBump.contDiff)
@[simp] theorem thetaHat_apply (ξ : ℝ) : thetaHat ξ = (thetaBump ξ : ℂ) := (rfl)
theorem thetaHat_even (ξ : ℝ) : thetaHat (-ξ) = thetaHat ξ := by simp [thetaBump.neg]
theorem thetaHat_im_eq_zero (ξ : ℝ) : (thetaHat ξ).im = 0 := by simp
theorem thetaHat_eq_zero_of_le_abs {ξ : ℝ} (hξ : 1 / 100 ≤ |ξ|) : thetaHat ξ = 0 := by
  rw [thetaHat_apply, thetaBump.zero_of_le_dist
    (by simpa [dist_zero_right, Real.norm_eq_abs] using hξ), Complex.ofReal_zero]
theorem abs_lt_of_thetaHat_ne_zero {ξ : ℝ} (hξ : thetaHat ξ ≠ 0) : |ξ| < 1 / 100 := by
  by_contra h; exact hξ (thetaHat_eq_zero_of_le_abs (not_lt.1 h))

/-- Inverse Fourier transform `θ = 𝓕⁻ θ̂ ∈ 𝓢(ℝ, ℂ)` used as the spatial wave-packet envelope. -/
def theta : 𝓢(ℝ, ℂ) := 𝓕⁻ thetaHat
theorem theta_def : theta = 𝓕⁻ thetaHat := (rfl)
@[simp] theorem fourier_theta : 𝓕 theta = thetaHat :=
  FourierTransform.fourier_fourierInv_eq thetaHat

theorem theta_apply_eq_integral (x : ℝ) :
    theta x = ∫ ξ : ℝ, (thetaBump ξ : ℂ) * Complex.exp (2 * Real.pi * x * ξ * Complex.I) := by
  rw [theta_def, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; congr 1 with ξ
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, thetaHat_apply, mul_comm]
  refine congrArg ((thetaBump ξ : ℂ) * Complex.exp ·) ?_
  simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
@[simp] theorem theta_even (x : ℝ) : theta (-x) = theta x := by
  rw [theta_def, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq,
    ← MeasureTheory.integral_neg_eq_self]; congr 1 with ξ; simp [thetaBump.neg]
@[simp] theorem theta_im_eq_zero (x : ℝ) : (theta x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, theta_apply_eq_integral, ← integral_conj,
    ← MeasureTheory.integral_neg_eq_self]
  congr 1 with ξ; rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, thetaBump.neg]
  congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
  push_cast; ring
theorem theta_eq_ofReal_re (x : ℝ) : theta x = ((theta x).re : ℂ) := Complex.ext rfl (by simp)
theorem theta_re_eq_integral (x : ℝ) :
    (theta x).re = ∫ ξ : ℝ, thetaBump ξ * Real.cos (2 * Real.pi * x * ξ) := by
  rw [theta_apply_eq_integral]
  have hcast (ξ : ℝ) : (2 : ℂ) * ↑Real.pi * ↑x * ↑ξ * Complex.I =
      ((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hint : Integrable
      (fun ξ : ℝ ↦ (thetaBump ξ : ℂ) * Complex.exp (2 * Real.pi * x * ξ * Complex.I)) volume := by
    refine (thetaHat.integrable (μ := volume)).norm.mono'
      (((Complex.continuous_ofReal.comp thetaBump.continuous).mul
        (Complex.continuous_exp.comp (by fun_prop))).aestronglyMeasurable)
      (.of_forall fun ξ ↦ by
        rw [norm_mul, hcast, Complex.norm_exp_ofReal_mul_I, mul_one, thetaHat_apply])
  have hre := Complex.reCLM.integral_comp_comm hint
  rw [Complex.reCLM_apply] at hre; rw [← hre]; congr 1 with ξ
  rw [Complex.reCLM_apply, hcast, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
theorem theta_zero_re_pos : 0 < (theta 0).re := by
  rw [theta_re_eq_integral]; simpa using (thetaBump.integral_pos (μ := volume))
private lemma hasTemperateGrowth_two_pi_mul (freq : ℝ) :
    (fun x : ℝ ↦ 2 * Real.pi * freq * x).HasTemperateGrowth := by
  convert ((2 * Real.pi * freq) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth using 1
  ext x; simp [mul_assoc]
private lemma hasTemperateGrowth_sin_mul (freq : ℝ) :
    (fun x : ℝ ↦ (Real.sin (2 * Real.pi * freq * x) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    (Real.hasTemperateGrowth_sin.comp (hasTemperateGrowth_two_pi_mul freq))
private lemma hasTemperateGrowth_cos_mul (freq : ℝ) :
    (fun x : ℝ ↦ (Real.cos (2 * Real.pi * freq * x) : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    (Real.hasTemperateGrowth_cos.comp (hasTemperateGrowth_two_pi_mul freq))
/-- Pointwise multiplication `f · g` on `𝓢(ℝ, ℂ)`. -/
def mulSchwartz (f g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

/-- Sine frequency modulation `f ↦ (x ↦ sin(2π · freq · x) f(x))` on `𝓢(ℝ, ℂ)`. -/
def sinModSchwartz (freq : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.sin (2 * Real.pi * freq * x) : ℂ)) f

/-- Cosine frequency modulation `f ↦ (x ↦ cos(2π · freq · x) f(x))` on `𝓢(ℝ, ℂ)`. -/
def cosModSchwartz (freq : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.cos (2 * Real.pi * freq * x) : ℂ)) f
theorem mulSchwartz_def (f g : 𝓢(ℝ, ℂ)) :
    mulSchwartz f g = SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g := (rfl)
theorem sinModSchwartz_def (freq : ℝ) (f : 𝓢(ℝ, ℂ)) :
    sinModSchwartz freq f =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.sin (2 * Real.pi * freq * x) : ℂ)) f := (rfl)
theorem cosModSchwartz_def (freq : ℝ) (f : 𝓢(ℝ, ℂ)) :
    cosModSchwartz freq f =
      SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Real.cos (2 * Real.pi * freq * x) : ℂ)) f := (rfl)
@[simp] theorem mulSchwartz_apply (f g : 𝓢(ℝ, ℂ)) (x : ℝ) : mulSchwartz f g x = f x * g x := (rfl)
@[simp] theorem sinModSchwartz_apply (freq : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    sinModSchwartz freq f x = (Real.sin (2 * Real.pi * freq * x) : ℂ) * f x := by
  simpa [sinModSchwartz, smul_eq_mul] using
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_sin_mul freq) f x
@[simp] theorem cosModSchwartz_apply (freq : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    cosModSchwartz freq f x = (Real.cos (2 * Real.pi * freq * x) : ℂ) * f x := by
  simpa [cosModSchwartz, smul_eq_mul] using
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cos_mul freq) f x
private lemma integrable_fourierChar_smul_1d (c ξ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪x, c⟫ • f x))
      volume :=
  ((f.integrable (μ := volume)).norm).mono'
    (((by fun_prop : Continuous fun x : ℝ ↦ Real.fourierChar (-⟪x, ξ⟫)).smul
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.fourierChar ⟪x, c⟫).smul
        f.continuous)).aestronglyMeasurable) (.of_forall fun _ ↦ by simp)

/-- Fourier transform formula for sine-modulated Schwartz functions. -/
theorem fourier_sinModSchwartz_apply (freq : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (sinModSchwartz freq f) ξ = (1 / (2 * Complex.I)) * (𝓕 f (ξ - freq) - 𝓕 f (ξ + freq)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hsin (α : ℝ) : (1 / (2 * Complex.I)) *
      (Complex.exp (↑α * Complex.I) - Complex.exp (-(↑α * Complex.I))) = (Real.sin α : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI]; simp only [Complex.I_sq]; ring
  have hrew : (fun x : ℝ ↦ Real.fourierChar (-⟪x, ξ⟫) • sinModSchwartz freq f x) =
      fun x : ℝ ↦ (1 / (2 * Complex.I)) *
        (Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪x, freq⟫ • f x) -
         Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪x, -freq⟫ • f x)) := by
    ext x; rw [sinModSchwartz_apply, ← hsin (2 * Real.pi * freq * x)]
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply,
      conj_trivial]
    push_cast; ring_nf
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrable_fourierChar_smul_1d freq ξ f)
      (integrable_fourierChar_smul_1d (-freq) ξ f)]
  have h1 := TauCeti.fourier_fourierChar_smul (f : ℝ → ℂ) freq ξ
  have h2 := TauCeti.fourier_fourierChar_smul (f : ℝ → ℂ) (-freq) ξ
  rw [Real.fourier_eq] at h1 h2; rw [h1, h2, sub_neg_eq_add]; rfl

/-- Fourier transform formula for cosine-modulated Schwartz functions. -/
theorem fourier_cosModSchwartz_apply (freq : ℝ) (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (cosModSchwartz freq f) ξ = (1 / 2 : ℂ) * (𝓕 f (ξ - freq) + 𝓕 f (ξ + freq)) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hcos (α : ℝ) : (1 / 2 : ℂ) *
      (Complex.exp (↑α * Complex.I) + Complex.exp (-(↑α * Complex.I))) = (Real.cos α : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]; simp only [mul_comm (↑α : ℂ) Complex.I]; ring
  have hrew : (fun x : ℝ ↦ Real.fourierChar (-⟪x, ξ⟫) • cosModSchwartz freq f x) =
      fun x : ℝ ↦ (1 / 2 : ℂ) *
        (Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪x, freq⟫ • f x) +
         Real.fourierChar (-⟪x, ξ⟫) • (Real.fourierChar ⟪x, -freq⟫ • f x)) := by
    ext x; rw [cosModSchwartz_apply, ← hcos (2 * Real.pi * freq * x)]
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, RCLike.inner_apply,
      conj_trivial]
    push_cast; ring_nf
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (integrable_fourierChar_smul_1d freq ξ f)
      (integrable_fourierChar_smul_1d (-freq) ξ f)]
  have h1 := TauCeti.fourier_fourierChar_smul (f : ℝ → ℂ) freq ξ
  have h2 := TauCeti.fourier_fourierChar_smul (f : ℝ → ℂ) (-freq) ξ
  rw [Real.fourier_eq] at h1 h2; rw [h1, h2, sub_neg_eq_add]; rfl

/-- Frequency-shifted Schwartz wavelet `φ(x) = θ(x) sin(2π (17 / 24) x)`. -/
def phi : 𝓢(ℝ, ℂ) := sinModSchwartz (17 / 24) theta
theorem phi_def : phi = sinModSchwartz (17 / 24) theta := (rfl)
theorem phi_apply (x : ℝ) : phi x = theta x * (Real.sin (2 * Real.pi * (17 / 24) * x) : ℂ) := by
  rw [phi_def, sinModSchwartz_apply, mul_comm]
@[simp] theorem phi_im_eq_zero (x : ℝ) : (phi x).im = 0 := by
  rw [phi_apply, theta_eq_ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_im]
theorem phi_eq_ofReal_re (x : ℝ) : phi x = ((phi x).re : ℂ) := Complex.ext rfl (by simp)
theorem fourier_phi_apply (ξ : ℝ) :
    𝓕 phi ξ = (1 / (2 * Complex.I)) * (thetaHat (ξ - 17 / 24) - thetaHat (ξ + 17 / 24)) := by
  rw [phi_def, fourier_sinModSchwartz_apply, fourier_theta]
/-- Narrow annular support `17 / 24 - 1 / 100 ≤ |ξ| ≤ 17 / 24 + 1 / 100` of `𝓕 phi`. -/
theorem fourier_phi_support_bounds {ξ : ℝ} (hξ : 𝓕 phi ξ ≠ 0) :
    17 / 24 - 1 / 100 ≤ |ξ| ∧ |ξ| ≤ 17 / 24 + 1 / 100 := by
  rw [fourier_phi_apply] at hξ
  have hor : thetaHat (ξ - 17 / 24) ≠ 0 ∨ thetaHat (ξ + 17 / 24) ≠ 0 := by
    by_contra h; push Not at h; exact hξ (by rw [h.1, h.2, sub_self, mul_zero])
  rcases hor with h | h <;> have hlt := abs_lt.1 (abs_lt_of_thetaHat_ne_zero h)
  · rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩

/-- Dyadic index window `ℕ(n) = {k ∈ [1, n] : n / 4 ≤ k ≤ n / 2}`. -/
def indexSetN (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun (k : ℕ) ↦ (n : ℝ) / 4 ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) / 2)
theorem indexSetN_def (n : ℕ) :
    indexSetN n =
      (Finset.Icc 1 n).filter (fun (k : ℕ) ↦ (n : ℝ) / 4 ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) / 2) := (rfl)
@[simp, grind =] theorem mem_indexSetN {n k : ℕ} :
    k ∈ indexSetN n ↔ 1 ≤ k ∧ (n : ℝ) / 4 ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) / 2 := by
  rw [indexSetN_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨⟨h1, _⟩, hlo, hhi⟩ ↦ ⟨h1, hlo, hhi⟩, fun ⟨h1, hlo, hhi⟩ ↦ ⟨⟨h1, ?_⟩, hlo, hhi⟩⟩
  exact_mod_cast (show (k : ℝ) ≤ (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
theorem mem_indexSetN_nat_bounds {n k : ℕ} (hk : k ∈ indexSetN n) :
    1 ≤ k ∧ n ≤ 4 * k ∧ 2 * k ≤ n := by
  rw [mem_indexSetN] at hk
  exact ⟨hk.1, by exact_mod_cast (show (n : ℝ) ≤ 4 * (k : ℝ) by linarith [hk.2.1]),
    by exact_mod_cast (show 2 * (k : ℝ) ≤ (n : ℝ) by linarith [hk.2.2])⟩
theorem card_indexSetN_le (n : ℕ) : ((indexSetN n).card : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)

/-- Lower cardinality bound `n / 8 ≤ (indexSetN n).card` for `n ≥ 16`. -/
theorem card_indexSetN_ge_of_le {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) / 8 ≤ ((indexSetN n).card : ℝ) := by
  let s : Finset ℕ := Finset.Icc ((n + 3) / 4) (n / 2)
  have hsub : s ⊆ indexSetN n := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [mem_indexSetN]
    have hlo : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (show n ≤ 4 * k by omega)
    have hhi : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * k ≤ n by omega)
    exact ⟨by omega, by linarith, by linarith⟩
  have hcard : n ≤ 8 * (indexSetN n).card := by
    have hs := Finset.card_le_card hsub
    have hsc : s.card = n / 2 + 1 - (n + 3) / 4 := Nat.card_Icc _ _; omega
  have hreal : (n : ℝ) ≤ 8 * ((indexSetN n).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Sharp lower cardinality bound `n / 4 ≤ (indexSetN n).card` when `4 ∣ n` and `4 ≤ n`. -/
theorem card_indexSetN_ge_of_dvd {n : ℕ} (hdvd : 4 ∣ n) (hn : 4 ≤ n) :
    (n : ℝ) / 4 ≤ ((indexSetN n).card : ℝ) := by
  rcases hdvd with ⟨m, rfl⟩
  let s : Finset ℕ := Finset.Icc m (2 * m)
  have hsub : s ⊆ indexSetN (4 * m) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [mem_indexSetN]
    have hlo : ((4 * m : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (show 4 * m ≤ 4 * k by omega)
    have hhi : 2 * (k : ℝ) ≤ ((4 * m : ℕ) : ℝ) := by exact_mod_cast (show 2 * k ≤ 4 * m by omega)
    exact ⟨by omega, by linarith, by linarith⟩
  have hcard : 4 * m ≤ 4 * (indexSetN (4 * m)).card := by
    have hs := Finset.card_le_card hsub
    have hsc : s.card = 2 * m + 1 - m := Nat.card_Icc _ _; omega
  have hreal : ((4 * m : ℕ) : ℝ) ≤ 4 * ((indexSetN (4 * m)).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- Restricted Besov window seminorm `∑_{j ∈ indexSetN n} 2^{s j} ‖Δ_j u‖_{L^∞}`. -/
def besovWindowNorm (n : ℕ) {s : ℝ} {q : ℝ≥0∞}
    (u : TauCeti.BesovSpace ℂ paperChi s ∞ q) : ℝ :=
  ∑ j ∈ indexSetN n, (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block (j + 1)‖
theorem besovWindowNorm_def (n : ℕ) {s : ℝ} {q : ℝ≥0∞}
    (u : TauCeti.BesovSpace ℂ paperChi s ∞ q) :
    besovWindowNorm n u = ∑ j ∈ indexSetN n, (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block (j + 1)‖ := (rfl)
@[simp] theorem besovWindowNorm_zero_order (n : ℕ) {q : ℝ≥0∞}
    (u : TauCeti.BesovSpace ℂ paperChi 0 ∞ q) :
    besovWindowNorm n u = ∑ j ∈ indexSetN n, ‖u.block (j + 1)‖ := by simp [besovWindowNorm_def]

/-- Window seminorm domination `besovWindowNorm n u ≤ 2^{-s} ‖u‖_{B^s_{∞,1}}`. -/
theorem besovWindowNorm_le_two_rpow_neg_mul_norm (n : ℕ) {s : ℝ}
    (u : TauCeti.BesovSpace ℂ paperChi s ∞ 1) :
    besovWindowNorm n u ≤ (2 : ℝ) ^ (-s) * ‖u‖ := by
  have hsum : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (s * (k : ℝ)) * ‖u.block k‖) :=
    ((lp.memℓp u.weightedBlocks).summable (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).congr fun k ↦ by
      rw [ENNReal.toReal_one, Real.rpow_one, u.norm_weightedBlocks_apply]
  have hnorm : ‖u‖ = ∑' k : ℕ, (2 : ℝ) ^ (s * (k : ℝ)) * ‖u.block k‖ := by
    rw [u.norm_eq_tsum_rpow ENNReal.one_ne_top]; simp
  have hinj : Set.InjOn (fun j : ℕ ↦ j + 1) (indexSetN n : Set ℕ) := fun _ _ _ _ h ↦ by
    dsimp at h; omega
  have hfin_le :
      ∑ j ∈ indexSetN n, (2 : ℝ) ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖u.block (j + 1)‖ ≤ ‖u‖ := by
    rw [← Finset.sum_image (f := fun k : ℕ ↦ (2 : ℝ) ^ (s * (k : ℝ)) * ‖u.block k‖)
      (g := fun j : ℕ ↦ j + 1) hinj, hnorm]
    exact hsum.sum_le_tsum _ fun _ _ ↦ by positivity
  rw [besovWindowNorm_def]
  have hfactor : ∑ j ∈ indexSetN n, (2 : ℝ) ^ (s * (j : ℝ)) * ‖u.block (j + 1)‖ =
      (2 : ℝ) ^ (-s) *
        ∑ j ∈ indexSetN n, (2 : ℝ) ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖u.block (j + 1)‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring
  rw [hfactor]; exact mul_le_mul_of_nonneg_left hfin_le (by positivity)

/-- Dyadic dilation `x ↦ 2 ^ ℓ * x` as a continuous linear equivalence on `ℝ`. -/
def scaleTwoPowEquiv (ℓ : ℕ) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse (((2 : ℝ) ^ ℓ) • ContinuousLinearMap.id ℝ ℝ)
    ((((2 : ℝ) ^ ℓ)⁻¹) • ContinuousLinearMap.id ℝ ℝ)
    (fun x ↦ by
      change ((2 : ℝ) ^ ℓ)⁻¹ * ((2 : ℝ) ^ ℓ * x) = x
      field_simp [(by positivity : (2 : ℝ) ^ ℓ ≠ 0)])
    (fun x ↦ by
      change (2 : ℝ) ^ ℓ * (((2 : ℝ) ^ ℓ)⁻¹ * x) = x
      field_simp [(by positivity : (2 : ℝ) ^ ℓ ≠ 0)])
@[simp] theorem scaleTwoPowEquiv_apply (ℓ : ℕ) (x : ℝ) :
    scaleTwoPowEquiv ℓ x = (2 : ℝ) ^ ℓ * x := (rfl)
@[simp] theorem scaleTwoPowEquiv_symm_apply (ℓ : ℕ) (x : ℝ) :
    (scaleTwoPowEquiv ℓ).symm x = ((2 : ℝ) ^ ℓ)⁻¹ * x := (rfl)

/-- Affine shift-and-scale operator `f ↦ (x ↦ f(2^ℓ (x - 2^{2n + ℓ})))` on `𝓢(ℝ, ℂ)`. -/
def packetShiftScale (n ℓ : ℕ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compSubConstCLM ℂ ((2 : ℝ) ^ (2 * n + ℓ))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleTwoPowEquiv ℓ) f)

/-- Shifted and rescaled wave packet `φ(2^ℓ (x - 2^{2n + ℓ}))` in `𝓢(ℝ, ℂ)`. -/
def shiftedPhi (n ℓ : ℕ) : 𝓢(ℝ, ℂ) := packetShiftScale n ℓ phi

/-- Wave-packet envelope sum `∑_{ℓ ∈ ℕ(n)} φ(2^ℓ (x - 2^{2n + ℓ}))` in `𝓢(ℝ, ℂ)`. -/
def envelopeSum (n : ℕ) : 𝓢(ℝ, ℂ) := ∑ ℓ ∈ indexSetN n, shiftedPhi n ℓ
theorem packetShiftScale_def (n ℓ : ℕ) (f : 𝓢(ℝ, ℂ)) :
    packetShiftScale n ℓ f = SchwartzMap.compSubConstCLM ℂ ((2 : ℝ) ^ (2 * n + ℓ))
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleTwoPowEquiv ℓ) f) := (rfl)
theorem shiftedPhi_def (n ℓ : ℕ) : shiftedPhi n ℓ = packetShiftScale n ℓ phi := (rfl)
theorem envelopeSum_def (n : ℕ) : envelopeSum n = ∑ ℓ ∈ indexSetN n, shiftedPhi n ℓ := (rfl)
@[simp] theorem packetShiftScale_apply (n ℓ : ℕ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    packetShiftScale n ℓ f x = f ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))) := by
  simp [packetShiftScale]
@[simp] theorem shiftedPhi_apply (n ℓ : ℕ) (x : ℝ) :
    shiftedPhi n ℓ x = phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))) := by simp [shiftedPhi]
@[simp] theorem envelopeSum_apply (n : ℕ) (x : ℝ) :
    envelopeSum n x = ∑ ℓ ∈ indexSetN n, phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))) := by
  simp [envelopeSum]

/-- Zero initial velocity `u₀ = 0` in Schwartz space `𝓢(ℝ, ℂ)`. -/
def uZeroSchwartz : 𝓢(ℝ, ℂ) := 0

/-- Zero initial velocity `u₀ = 0` in Sobolev space `W^{3,2}(ℝ)`. -/
def uZeroWkp : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 3 := 0

/-- Zero initial velocity `u₀ = 0` in critical Besov space `B^1_{∞,1}(ℝ)`. -/
def uZeroBesov : TauCeti.BesovSpace ℂ paperChi 1 ∞ 1 := 0
theorem uZeroSchwartz_def : uZeroSchwartz = 0 := (rfl)
theorem uZeroWkp_def : uZeroWkp = 0 := (rfl)
theorem uZeroBesov_def : uZeroBesov = 0 := (rfl)
theorem norm_uZeroWkp : ‖uZeroWkp‖ = 0 := by simp [uZeroWkp]
@[simp] theorem norm_uZeroBesov : ‖uZeroBesov‖ = 0 := by simp [uZeroBesov]

/-- Oscillatory initial density `ρ₀` in Schwartz space `𝓢(ℝ, ℂ)`. -/
def rhoZeroSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) :=
  (((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n : ℝ) : ℂ) •
    sinModSchwartz ((17 / 12 : ℝ) * (2 : ℝ) ^ n) (envelopeSum n)
theorem rhoZeroSchwartz_def (n : ℕ) :
    rhoZeroSchwartz n = (((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n : ℝ) : ℂ) •
      sinModSchwartz ((17 / 12 : ℝ) * (2 : ℝ) ^ n) (envelopeSum n) := (rfl)
theorem rhoZeroSchwartz_apply (n : ℕ) (x : ℝ) :
    rhoZeroSchwartz n x = (((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n *
      Real.sin (2 * Real.pi * (17 / 12) * (2 : ℝ) ^ n * x) *
      ∑ ℓ ∈ indexSetN n, (phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))).re : ℝ) : ℂ) := by
  rw [rhoZeroSchwartz_def, smul_apply, sinModSchwartz_apply, envelopeSum_apply]
  have hsum : (∑ ℓ ∈ indexSetN n, phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))) =
      ((∑ ℓ ∈ indexSetN n, (phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ phi_eq_ofReal_re _
  rw [hsum, smul_eq_mul]; push_cast; ring_nf
@[simp] theorem rhoZeroSchwartz_re (n : ℕ) (x : ℝ) :
    (rhoZeroSchwartz n x).re = (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n *
      Real.sin (2 * Real.pi * (17 / 12) * (2 : ℝ) ^ n * x) *
      ∑ ℓ ∈ indexSetN n, (phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))).re := by
  rw [rhoZeroSchwartz_apply, Complex.ofReal_re]
@[simp] theorem rhoZeroSchwartz_im (n : ℕ) (x : ℝ) : (rhoZeroSchwartz n x).im = 0 := by
  rw [rhoZeroSchwartz_apply, Complex.ofReal_im]

private lemma existsUnique_wkp_of_real_schwartz (k : ℕ) (f : 𝓢(ℝ, ℂ))
    (hf_im : ∀ x : ℝ, (f x).im = 0) :
    ∃! u : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 k,
      TauCeti.wkpValue1D k u = (f.postcompCLM Complex.reCLM).toLp 2 volume := by
  let fR : 𝓢(ℝ, ℝ) := f.postcompCLM Complex.reCLM
  have hcomp : Complex.ofRealCLM.compLp (fR.toLp 2 volume) = f.toLp 2 volume := Lp.ext <| by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (fR.toLp 2 volume),
      fR.coeFn_toLp 2 volume, f.coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, Complex.ofRealCLM_apply, h2, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, h3]
    exact Complex.ext rfl (hf_im x).symm
  have hF : Lp.fourierTransformₗᵢ ℝ ℂ (Complex.ofRealCLM.compLp (fR.toLp 2 volume)) =
      (𝓕 f).toLp 2 volume := by rw [hcomp]; exact SchwartzMap.toLp_fourier_eq f
  refine TauCeti.existsUnique_wkp_of_forall_integrable_fourier k (fR.toLp 2 volume) fun j _ ↦ ?_
  rw [hF]
  refine (((𝓕 f).integrable_norm_pow_mul_norm_sq (μ := volume) (2 * j)).const_mul
    ((2 * Real.pi) ^ (2 * j))).congr ?_
  filter_upwards [(𝓕 f : 𝓢(ℝ, ℂ)).coeFn_toLp 2 volume] with ξ hξ
  rw [hξ, Real.norm_eq_abs, mul_pow, pow_mul |ξ| 2 j, sq_abs, ← pow_mul, mul_comm 2 j]; ring

/-- Canonical Sobolev lift `ρ₀ ∈ W^{2,2}(ℝ)` of the oscillatory initial density. -/
def rhoZeroWkp (n : ℕ) : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 :=
  (existsUnique_wkp_of_real_schwartz 2 (rhoZeroSchwartz n) (rhoZeroSchwartz_im n)).exists.choose
theorem wkpValue1D_rhoZeroWkp (n : ℕ) :
    TauCeti.wkpValue1D 2 (rhoZeroWkp n) =
      ((rhoZeroSchwartz n).postcompCLM Complex.reCLM).toLp 2 volume :=
  (existsUnique_wkp_of_real_schwartz 2 (rhoZeroSchwartz n)
    (rhoZeroSchwartz_im n)).exists.choose_spec
theorem wkpEval1D_rhoZeroWkp (n : ℕ) (x : ℝ) :
    TauCeti.wkpEval1D 2 (by omega) (rhoZeroWkp n) x = (rhoZeroSchwartz n x).re := by
  let fR : 𝓢(ℝ, ℝ) := (rhoZeroSchwartz n).postcompCLM Complex.reCLM
  have hae : (TauCeti.wkpEval1D 2 (by omega) (rhoZeroWkp n) : ℝ → ℝ) =ᵐ[volume] fR :=
    (TauCeti.wkpValue1D_ae_eq_wkpEval1D 2 (by omega) (rhoZeroWkp n)).symm.trans
      (by rw [wkpValue1D_rhoZeroWkp]; exact fR.coeFn_toLp 2 volume)
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (TauCeti.wkpEval1D 2 (by omega) (rhoZeroWkp n)).continuous fR.continuous).mp hae) x

/-- Canonical Besov lift `ρ₀ ∈ B^0_{∞,1}(ℝ)` of the oscillatory initial density. -/
def rhoZeroBesov (n : ℕ) : TauCeti.BesovSpace ℂ paperChi 0 ∞ 1 :=
  SchwartzMap.toBesovSpaceCLM ℂ paperChi 0 ∞ 1 (rhoZeroSchwartz n)
theorem rhoZeroBesov_def (n : ℕ) :
    rhoZeroBesov n = SchwartzMap.toBesovSpaceCLM ℂ paperChi 0 ∞ 1 (rhoZeroSchwartz n) := (rfl)
@[simp] theorem toDistr_rhoZeroBesov (n : ℕ) :
    (rhoZeroBesov n).toDistr = (rhoZeroSchwartz n : 𝓢'(ℝ, ℂ)) :=
  SchwartzMap.toDistr_toBesovSpaceCLM paperChi 0 ∞ 1 (rhoZeroSchwartz n)

/-- Compatibility of `rhoZeroWkp n` and `rhoZeroBesov n` in `𝓢'(ℝ, ℂ)`. -/
theorem toTemperedDistribution_rhoZeroWkp (n : ℕ) :
    ((Complex.ofRealCLM.compLp (TauCeti.wkpValue1D 2 (rhoZeroWkp n)) : Lp ℂ 2 volume) :
        𝓢'(ℝ, ℂ)) = (rhoZeroBesov n).toDistr := by
  rw [toDistr_rhoZeroBesov, wkpValue1D_rhoZeroWkp]
  let fR : 𝓢(ℝ, ℝ) := (rhoZeroSchwartz n).postcompCLM Complex.reCLM
  have hcomp : Complex.ofRealCLM.compLp (fR.toLp 2 volume) = (rhoZeroSchwartz n).toLp 2 volume :=
    Lp.ext <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (fR.toLp 2 volume),
        fR.coeFn_toLp 2 volume, (rhoZeroSchwartz n).coeFn_toLp 2 volume] with x h1 h2 h3
      rw [h1, Complex.ofRealCLM_apply, h2, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, h3]
      exact Complex.ext rfl (rhoZeroSchwartz_im n x).symm
  rw [hcomp, Lp.toTemperedDistribution_toLp_eq]

/-! ### 3. Lemma 3.1: Fourier Support, Rapid Decay, and Initial-Data Upper Bounds -/

private lemma fourier_smul_s (c : ℂ) (f : 𝓢(ℝ, ℂ)) : (𝓕 (c • f) : 𝓢(ℝ, ℂ)) = c • 𝓕 f :=
  map_smul (SchwartzMap.fourierTransformCLM ℂ) c f
private lemma fourier_sum_s {ι : Type*} (s : Finset ι) (f : ι → 𝓢(ℝ, ℂ)) :
    (𝓕 (∑ i ∈ s, f i) : 𝓢(ℝ, ℂ)) = ∑ i ∈ s, 𝓕 (f i) :=
  map_sum (SchwartzMap.fourierTransformCLM ℂ) f s
private lemma lp_eq_of_td_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : Lp ℂ p (volume : Measure ℝ)}
    (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h
private lemma fourier_mulSchwartz_ne_zero {f g : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (h : 𝓕 (mulSchwartz f g) ξ ≠ 0) : ∃ t : ℝ, 𝓕 f t ≠ 0 ∧ 𝓕 g (ξ - t) ≠ 0 := by
  by_contra hall; push Not at hall; apply h
  rw [mulSchwartz, SchwartzMap.fourier_pairing_apply]
  refine MeasureTheory.integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
  by_cases ht : 𝓕 f t = 0 <;> simp [ht, hall t]
private lemma fourier_compSubConst_1d (a : ℝ) (g : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ a g) ξ = Real.fourierChar (-⟪a, ξ⟫) • 𝓕 g ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← MeasureTheory.integral_add_right_eq_self _ a, Circle.smul_def, smul_eq_mul,
    ← MeasureTheory.integral_const_mul]
  congr 1 with x; simp only [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right,
    RCLike.inner_apply, conj_trivial, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
private lemma fourier_packetShiftScale_ne_zero (n ℓ : ℕ) {f : 𝓢(ℝ, ℂ)} {ξ : ℝ}
    (hξ : 𝓕 (packetShiftScale n ℓ f) ξ ≠ 0) : 𝓕 f (((2 : ℝ) ^ ℓ)⁻¹ * ξ) ≠ 0 := by
  let a : ℝ := (2 : ℝ) ^ (2 * n + ℓ); let A : ℝ ≃L[ℝ] ℝ := scaleTwoPowEquiv ℓ
  have hcomp : 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f) ξ =
      |A.toLinearEquiv.toLinearMap.det|⁻¹ • 𝓕 f (((2 : ℝ) ^ ℓ)⁻¹ * ξ) := by
    rw [SchwartzMap.fourier_coe,
      show ⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f) = (f : ℝ → ℂ) ∘ A from rfl,
      ContinuousLinearEquiv.fourier_comp]
    have hadj : ContinuousLinearMap.adjoint (A.symm : ℝ →L[ℝ] ℝ) ξ = ((2 : ℝ) ^ ℓ)⁻¹ * ξ := by
      have hsym : (A.symm : ℝ →L[ℝ] ℝ) = (((2 : ℝ) ^ ℓ)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
        ext; simp [A]
      rw [hsym, map_smul, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
    rw [hadj, ← SchwartzMap.fourier_coe]
  rw [packetShiftScale_def] at hξ
  change 𝓕 (SchwartzMap.compSubConstCLM ℂ a
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f)) ξ ≠ 0 at hξ
  rw [fourier_compSubConst_1d, hcomp] at hξ; exact fun h0 ↦ hξ (by rw [h0, smul_zero, smul_zero])
private lemma fourier_shiftedPhi_support_bounds {n ℓ : ℕ} {ξ : ℝ}
    (hξ : 𝓕 (shiftedPhi n ℓ) ξ ≠ 0) :
    (17 / 24 - 1 / 100) * (2 : ℝ) ^ ℓ ≤ |ξ| ∧ |ξ| ≤ (17 / 24 + 1 / 100) * (2 : ℝ) ^ ℓ := by
  have hphi := fourier_phi_support_bounds (fourier_packetShiftScale_ne_zero n ℓ hξ)
  have h2ℓ : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.2 h2ℓ)] at hphi
  exact ⟨(mul_le_mul_of_nonneg_right hphi.1 h2ℓ.le).trans_eq (by field_simp [h2ℓ.ne']),
    le_of_eq_of_le (by field_simp [h2ℓ.ne']) (mul_le_mul_of_nonneg_right hphi.2 h2ℓ.le)⟩
private lemma fourier_envelopeSum_support_bounds (n : ℕ) {ξ : ℝ}
    (hξ : 𝓕 (envelopeSum n) ξ ≠ 0) : ∃ ℓ ∈ indexSetN n,
      (17 / 24 - 1 / 100) * (2 : ℝ) ^ ℓ ≤ |ξ| ∧ |ξ| ≤ (17 / 24 + 1 / 100) * (2 : ℝ) ^ ℓ := by
  rw [envelopeSum_def, fourier_sum_s, sum_apply] at hξ; by_contra hall; push Not at hall; apply hξ
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  by_contra h0; have hb := fourier_shiftedPhi_support_bounds h0
  exact absurd hb.2 (not_le.2 (hall ℓ hℓ hb.1))
private lemma two_pow_le_div_256 {a b : ℕ} (h : a + 8 ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b / 256 := by
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  rw [pow_add] at hp; linarith [show (2 : ℝ) ^ 8 = 256 by norm_num]
private lemma two_pow_gap_ge {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b) :
    2 * (2 : ℝ) ^ (2 * n) ≤ |(2 : ℝ) ^ (2 * n + a) - (2 : ℝ) ^ (2 * n + b)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : 2 * (2 : ℝ) ^ (2 * n + a) ≤ (2 : ℝ) ^ (2 * n + b) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * n + a + 1 ≤ 2 * n + b)
      rwa [pow_succ'] at this
    have hge : 2 * (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n + a) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * n + 1 ≤ 2 * n + a)
      rwa [pow_succ'] at this
    rw [abs_of_neg (by linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n))])]; linarith
  · have hp : 2 * (2 : ℝ) ^ (2 * n + b) ≤ (2 : ℝ) ^ (2 * n + a) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * n + b + 1 ≤ 2 * n + a)
      rwa [pow_succ'] at this
    have hge : 2 * (2 : ℝ) ^ (2 * n) ≤ (2 : ℝ) ^ (2 * n + b) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * n + 1 ≤ 2 * n + b)
      rwa [pow_succ'] at this
    rw [abs_of_pos (by linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n))])]; linarith

/-- Fourier support localization for `rhoZeroSchwartz n`:
`|(17 / 12) * 2 ^ n ± ξ| ≤ (17 / 12) * 2 ^ ℓ + 1 / 2` for some `ℓ ∈ indexSetN n`, and
`(33 / 24) * 2 ^ n ≤ |ξ| ≤ (35 / 24) * 2 ^ n` when `16 ≤ n`. -/
theorem fourier_rhoZeroSchwartz_support {n : ℕ} {ξ : ℝ}
    (hξ : 𝓕 (rhoZeroSchwartz n) ξ ≠ 0) :
    (∃ ℓ ∈ indexSetN n,
      (17 / 12 : ℝ) * (2 : ℝ) ^ n - (17 / 12) * (2 : ℝ) ^ ℓ - 1 / 2 ≤ |ξ| ∧
      |ξ| ≤ (17 / 12 : ℝ) * (2 : ℝ) ^ n + (17 / 12) * (2 : ℝ) ^ ℓ + 1 / 2) ∧
    (16 ≤ n → (33 / 24 : ℝ) * (2 : ℝ) ^ n ≤ |ξ| ∧ |ξ| ≤ (35 / 24 : ℝ) * (2 : ℝ) ^ n) := by
  rw [rhoZeroSchwartz_def, fourier_smul_s, smul_apply, smul_eq_mul,
    fourier_sinModSchwartz_apply] at hξ
  let freq : ℝ := (17 / 12 : ℝ) * (2 : ℝ) ^ n
  have hor : 𝓕 (envelopeSum n) (ξ - freq) ≠ 0 ∨ 𝓕 (envelopeSum n) (ξ + freq) ≠ 0 := by
    by_contra h; push Not at h; exact hξ (by rw [h.1, h.2, sub_self, mul_zero, mul_zero])
  have hf_nn : 0 ≤ freq := by positivity
  have hbranch (sgn : ℝ) (hsgn : sgn = freq ∨ sgn = -freq)
      (hsupp : 𝓕 (envelopeSum n) (ξ - sgn) ≠ 0) :
      (∃ ℓ ∈ indexSetN n,
        freq - (17 / 12) * (2 : ℝ) ^ ℓ - 1 / 2 ≤ |ξ| ∧
        |ξ| ≤ freq + (17 / 12) * (2 : ℝ) ^ ℓ + 1 / 2) ∧
      (16 ≤ n → (33 / 24 : ℝ) * (2 : ℝ) ^ n ≤ |ξ| ∧ |ξ| ≤ (35 / 24 : ℝ) * (2 : ℝ) ^ n) := by
    obtain ⟨ℓ, hℓ, _, hhi⟩ := fourier_envelopeSum_support_bounds n hsupp
    have hsgn_abs : |sgn| = freq := by rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg hf_nn]
    have htri1 : |sgn| - |ξ - sgn| ≤ |ξ| := by
      have := abs_sub_abs_le_abs_sub sgn ξ; rw [abs_sub_comm] at this; linarith
    have htri2 : |ξ| ≤ |sgn| + |ξ - sgn| := by
      simpa [add_sub_cancel] using abs_add_le sgn (ξ - sgn)
    refine ⟨⟨ℓ, hℓ, by linarith, by linarith⟩, fun hn ↦ ?_⟩
    have hℓ_nat := (mem_indexSetN_nat_bounds hℓ).2.2
    have h2ℓ_le : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ n / 256 := two_pow_le_div_256 (by omega)
    exact ⟨by dsimp [freq] at hsgn_abs; linarith, by dsimp [freq] at hsgn_abs; linarith⟩
  rcases hor with h | h
  · exact hbranch freq (Or.inl rfl) h
  · exact hbranch (-freq) (Or.inr rfl) (by simpa [sub_neg_eq_add] using h)

private lemma littlewoodPaley_paperChi_eq_ite_of_narrow_annulus {n : ℕ} (k : ℕ) {ξ : ℝ}
    (hlo : (33 / 24 : ℝ) * (2 : ℝ) ^ n ≤ |ξ|) (hhi : |ξ| ≤ (35 / 24 : ℝ) * (2 : ℝ) ^ n) :
    paperChi.inhomogeneousLittlewoodPaley k ξ = if k = n + 1 then 1 else 0 := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  split_ifs with hk
  · subst hk; rw [paperChi_inhomogeneousLittlewoodPaley_succ]
    refine paperPhi_eq_one_of_abs_bounds ?_ ?_ <;>
      rw [abs_mul, abs_of_pos (inv_pos.2 h2n), inv_mul_eq_div]
    · rw [le_div_iff₀ h2n]; linarith
    · rw [div_le_iff₀ h2n]; linarith
  · rcases k with _ | m
    · rw [paperChi.inhomogeneousLittlewoodPaley_zero]
      exact paperChi_eq_zero_of_le_abs
        (by linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := n)])
    · rcases lt_or_gt_of_ne (fun h ↦ hk (congrArg Nat.succ h)) with hlt | hgt
      · rw [paperChi_inhomogeneousLittlewoodPaley_succ]
        have hpow : 2 * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : m + 1 ≤ n)
          rwa [pow_succ'] at this
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        refine paperPhi_eq_zero_of_le_abs ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 h2m), inv_mul_eq_div, le_div_iff₀ h2m]; linarith
      · refine paperChi.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le ?_
        have hpow : 2 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n + 1 ≤ m)
          rwa [pow_succ'] at this
        rw [Real.norm_eq_abs, paperChi_rIn]; linarith

/-- Single-block localization `littlewoodPaleyBlock ℂ paperChi k (ρ₀(n)) = δ_{k, n+1} ρ₀(n)`
for `n ≥ 16`. -/
theorem littlewoodPaleyBlock_rhoZeroSchwartz {n : ℕ} (hn : 16 ≤ n) (k : ℕ) :
    TemperedDistribution.littlewoodPaleyBlock ℂ paperChi k (rhoZeroSchwartz n : 𝓢'(ℝ, ℂ)) =
      if k = n + 1 then (rhoZeroSchwartz n : 𝓢'(ℝ, ℂ)) else 0 :=
  TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite paperChi
    (j := n + 1) (fun m _ hξ ↦ littlewoodPaley_paperChi_eq_ite_of_narrow_annulus m
      ((fourier_rhoZeroSchwartz_support hξ).2 hn).1
      ((fourier_rhoZeroSchwartz_support hξ).2 hn).2) k

/-- Integer-indexed dyadic localization `paperBlock j (ρ₀(n)) = δ_{j, n} ρ₀(n)` for `n ≥ 16`. -/
theorem paperBlock_rhoZeroSchwartz {n : ℕ} (hn : 16 ≤ n) (j : ℤ) :
    paperBlock j (rhoZeroSchwartz n : 𝓢'(ℝ, ℂ)) =
      if j = (n : ℤ) then (rhoZeroSchwartz n : 𝓢'(ℝ, ℂ)) else 0 := by
  by_cases hneg2 : j ≤ -2
  · rw [paperBlock_of_le_neg_two hneg2, zero_apply, ite_eq_right (by omega)]
  · by_cases hneg1 : j = -1
    · subst hneg1
      rw [paperBlock_neg_one, littlewoodPaleyBlock_rhoZeroSchwartz hn 0,
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [paperBlock_of_nonneg (by omega), littlewoodPaleyBlock_rhoZeroSchwartz hn (j.toNat + 1)]
      split_ifs <;> first | rfl | omega

/-- Exact Besov norm identity `‖rhoZeroBesov n‖_{B^0_{∞,1}} = ‖rhoZeroSchwartz n‖_{L^∞}` for
`n ≥ 16`. -/
theorem norm_rhoZeroBesov_eq {n : ℕ} (hn : 16 ≤ n) :
    ‖rhoZeroBesov n‖ = ‖(rhoZeroSchwartz n).toLp ∞‖ := by
  obtain ⟨v, hv_eq, hv_norm⟩ := TauCeti.BesovSpace.exists_toDistr_eq_and_norm_eq (F := ℂ)
    (φ := paperChi) (s := 0) (p := ∞) (q := 1) (n + 1) (rhoZeroSchwartz n) fun m _ hξ ↦
      littlewoodPaley_paperChi_eq_ite_of_narrow_annulus m
        ((fourier_rhoZeroSchwartz_support hξ).2 hn).1
        ((fourier_rhoZeroSchwartz_support hξ).2 hn).2
  rw [show rhoZeroBesov n = v from TauCeti.BesovSpace.ext (by simp [hv_eq]), hv_norm]; simp

private noncomputable def checkPaperChi : 𝓢(ℝ, ℂ) :=
  𝓕⁻ ((paperChi.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp paperChi.contDiff))

private lemma exists_schwartz_decay_of_order (f : 𝓢(ℝ, ℂ)) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C * (1 + |x|) ^ (-(M : ℝ)) := by
  let S : ℝ := (Finset.Iic (M, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨max ((2 : ℝ) ^ M * S) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
  have hdec := f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, 0)) le_rfl le_rfl x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdec
  have hpos : 0 < 1 + |x| := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos M)]
  exact (mul_comm ‖f x‖ _).trans_le (hdec.trans (le_max_left _ _))

/-- Rapid spatial decay `‖φ(x)‖ + ‖χ̌(x)‖ ≤ C (1 + |x|)^{-M}` for any order `M : ℕ`. -/
theorem exists_phi_add_checkChi_decay (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      ‖phi x‖ + ‖𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x‖ ≤ C * (1 + |x|) ^ (-(M : ℝ)) := by
  obtain ⟨C₁, _, hφ⟩ := exists_schwartz_decay_of_order phi M
  obtain ⟨C₂, _, hχ⟩ := exists_schwartz_decay_of_order checkPaperChi M
  refine ⟨C₁ + C₂, by positivity, fun x ↦ ?_⟩
  have hchk : 𝓕⁻ (fun ξ : ℝ ↦ (paperChi ξ : ℂ)) x = checkPaperChi x := by
    rw [checkPaperChi, SchwartzMap.fourierInv_coe]; rfl
  rw [hchk]; linarith [hφ x, hχ x]

private lemma norm_rhoZeroSchwartz_eq_abs_re (n : ℕ) (x : ℝ) :
    ‖rhoZeroSchwartz n x‖ = |(rhoZeroSchwartz n x).re| := by
  conv_lhs => rw [show rhoZeroSchwartz n x = ((rhoZeroSchwartz n x).re : ℂ) from
    Complex.ext rfl (rhoZeroSchwartz_im n x)]
  rw [Complex.norm_real, Real.norm_eq_abs]
private lemma norm_le_norm_toLp_top_of_schwartz (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖f x‖ ≤ ‖f.toLp ∞ volume‖ := by
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), ‖f y‖ ≤ ‖f.toLp ∞ volume‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top (f.toLp ∞ volume), f.coeFn_toLp ∞ volume] with y h1 h2
    simpa [h2] using h1
  by_contra hgt; push Not at hgt
  exact (isOpen_lt continuous_const f.continuous.norm).measure_ne_zero volume ⟨x, hgt⟩
    (measure_mono_null (fun _ hy ↦ not_le.2 hy) (ae_iff.1 hae))

/-- Exact `L^∞` norm equality `‖wkpEval1D 2 (rhoZeroWkp n)‖ = ‖(rhoZeroSchwartz n).toLp ∞‖`. -/
theorem norm_wkpEval1D_rhoZeroWkp (n : ℕ) :
    ‖TauCeti.wkpEval1D 2 (by omega) (rhoZeroWkp n)‖ = ‖(rhoZeroSchwartz n).toLp ∞‖ := by
  let g := TauCeti.wkpEval1D 2 (by omega) (rhoZeroWkp n)
  refine le_antisymm ?_ ?_
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro x; change ‖TauCeti.wkpEval1D 2 (by omega) (rhoZeroWkp n) x‖ ≤ _
    rw [wkpEval1D_rhoZeroWkp, Real.norm_eq_abs, ← norm_rhoZeroSchwartz_eq_abs_re]
    exact norm_le_norm_toLp_top_of_schwartz (rhoZeroSchwartz n) x
  · rw [SchwartzMap.norm_toLp,
      eLpNorm_exponent_top (rhoZeroSchwartz n).continuous.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg g)
      (eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_))
    have hx := (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g)) ▸
      BoundedContinuousFunction.norm_coe_le_norm g.toBCF x
    rw [norm_rhoZeroSchwartz_eq_abs_re, ← wkpEval1D_rhoZeroWkp]; simpa [Real.norm_eq_abs] using hx
private theorem exists_sum_abs_shiftedPhi_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (x : ℝ),
      ∑ ℓ ∈ indexSetN n, ‖phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))‖ ≤ K := by
  obtain ⟨C, hC, hdec⟩ := exists_schwartz_decay_of_order phi 100
  have hgeom : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) := by
    simpa [one_div] using summable_geometric_two
  have ht_nn : 0 ≤ ∑' k : ℕ, ((2 : ℝ) ^ k)⁻¹ := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C * (1 + ∑' k : ℕ, ((2 : ℝ) ^ k)⁻¹), by positivity, fun n x ↦ ?_⟩
  have hrhs : ∑ ℓ ∈ indexSetN n, ‖phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))‖ ≤
      C * ∑ ℓ ∈ indexSetN n,
        (1 + |(2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))|) ^ (-(100 : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦ hdec _
  have h100 (y : ℝ) : (1 + |y|) ^ (-(100 : ℝ)) ≤ (1 + |y|)⁻¹ := by
    rw [← Real.rpow_neg_one (1 + |y|)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num)
  let S := indexSetN n; rcases S.eq_empty_or_nonempty with hS | hS
  · change ∑ ℓ ∈ S, ‖phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))‖ ≤ _
    rw [hS, Finset.sum_empty]; positivity
  · obtain ⟨j₀, hj₀, hj₀_min⟩ := S.exists_min_image (fun m ↦ |x - (2 : ℝ) ^ (2 * n + m)|) hS
    refine hrhs.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have hterm_j0 :
        (1 + |(2 : ℝ) ^ j₀ * (x - (2 : ℝ) ^ (2 * n + j₀))|) ^ (-(100 : ℝ)) ≤ 1 :=
      (h100 _).trans (inv_le_one_of_one_le₀
        (by linarith [abs_nonneg ((2 : ℝ) ^ j₀ * (x - (2 : ℝ) ^ (2 * n + j₀)))]))
    have hrest : ∀ ℓ ∈ S.erase j₀, (1 + |(2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))|) ^
        (-(100 : ℝ)) ≤ ((2 : ℝ) ^ ℓ)⁻¹ := fun ℓ hℓ ↦ by
      have hℓS := Finset.mem_of_mem_erase hℓ; have hmin := hj₀_min ℓ hℓS
      have hpow_gap := two_pow_gap_ge (n := n) (mem_indexSetN.1 hℓS).1 (mem_indexSetN.1 hj₀).1
        (Finset.ne_of_mem_erase hℓ)
      have htri : |(2 : ℝ) ^ (2 * n + ℓ) - (2 : ℝ) ^ (2 * n + j₀)| ≤
          |x - (2 : ℝ) ^ (2 * n + ℓ)| + |x - (2 : ℝ) ^ (2 * n + j₀)| := by
        have := abs_add_le ((2 : ℝ) ^ (2 * n + ℓ) - x) (x - (2 : ℝ) ^ (2 * n + j₀))
        rw [abs_sub_comm ((2 : ℝ) ^ (2 * n + ℓ)) x] at this; simpa [sub_add_sub_cancel] using this
      have hgap : (1 : ℝ) ≤ |x - (2 : ℝ) ^ (2 * n + ℓ)| := by
        linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := 2 * n)]
      refine (h100 _).trans ?_; rw [inv_le_inv₀ (by positivity) (by positivity), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity]
    have hsum_er : ∑ ℓ ∈ S.erase j₀, (1 + |(2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))|) ^
        (-(100 : ℝ)) ≤ ∑' k : ℕ, ((2 : ℝ) ^ k)⁻¹ :=
      (Finset.sum_le_sum hrest).trans (hgeom.sum_le_tsum _ fun _ _ ↦ by positivity)
    rw [← Finset.add_sum_erase S _ hj₀]; linarith
/-- Uniform upper bounds for `ρ₀` in `L^∞(ℝ)` and `B^0_{∞,1}(ℝ)`. -/
theorem exists_rhoZero_linfty_and_besov_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃n : ℕ⦄, 16 ≤ n →
      ‖(rhoZeroSchwartz n).toLp ∞‖ ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n ∧
      ‖rhoZeroBesov n‖ ≤ C * ‖(rhoZeroSchwartz n).toLp ∞‖ ∧
      ‖rhoZeroBesov n‖ ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n := by
  obtain ⟨K, _, hsum⟩ := exists_sum_abs_shiftedPhi_le
  refine ⟨max K 1, by positivity, fun n hn ↦ ?_⟩
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnp : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hlinf :
      ‖(rhoZeroSchwartz n).toLp ∞‖ ≤ max K 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n := by
    rw [SchwartzMap.norm_toLp,
      eLpNorm_exponent_top (rhoZeroSchwartz n).continuous.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_))
    rw [norm_rhoZeroSchwartz_eq_abs_re, rhoZeroSchwartz_re, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hnp, abs_of_nonneg hlog]
    have hphi_sum : |∑ ℓ ∈ indexSetN n,
        (phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))).re| ≤ K :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
        Complex.abs_re_le_norm _)).trans (hsum n x)
    have hfac : |Real.sin (2 * Real.pi * (17 / 12) * (2 : ℝ) ^ n * x)| *
        |∑ ℓ ∈ indexSetN n, (phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))).re| ≤ max K 1 :=
      (mul_le_mul (Real.abs_sin_le_one _) hphi_sum (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]; exact le_max_left K 1)
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ↑n *
          |Real.sin (2 * Real.pi * (17 / 12) * 2 ^ n * x)| *
          |∑ ℓ ∈ indexSetN n, (phi (2 ^ ℓ * (x - 2 ^ (2 * n + ℓ)))).re|
        = (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ↑n *
            (|Real.sin (2 * Real.pi * (17 / 12) * 2 ^ n * x)| *
            |∑ ℓ ∈ indexSetN n, (phi (2 ^ ℓ * (x - 2 ^ (2 * n + ℓ)))).re|) := by ring
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ↑n * max K 1 :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg hnp hlog)
      _ = max K 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log ↑n := by ring
  refine ⟨hlinf, ?_, by rwa [norm_rhoZeroBesov_eq hn]⟩
  rw [norm_rhoZeroBesov_eq hn]; exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right K 1)

/-! ### 4. Lemma 3.2: Lower Bound for the Squared Initial Datum `ρ₀²` -/

/-- Pointwise square `(rhoZeroSchwartz n) ^ 2` in Schwartz space `𝓢(ℝ, ℂ)`. -/
def rhoZeroSqSchwartz (n : ℕ) : 𝓢(ℝ, ℂ) := mulSchwartz (rhoZeroSchwartz n) (rhoZeroSchwartz n)

/-- Besov lift of `(rhoZeroSchwartz n) ^ 2` in `B^0_{∞,∞}(ℝ)`. -/
def rhoZeroSqBesov (n : ℕ) : TauCeti.BesovSpace ℂ paperChi 0 ∞ ∞ :=
  SchwartzMap.toBesovSpaceCLM ℂ paperChi 0 ∞ ∞ (rhoZeroSqSchwartz n)
theorem rhoZeroSqSchwartz_def (n : ℕ) :
    rhoZeroSqSchwartz n = mulSchwartz (rhoZeroSchwartz n) (rhoZeroSchwartz n) := (rfl)
theorem rhoZeroSqBesov_def (n : ℕ) :
    rhoZeroSqBesov n = SchwartzMap.toBesovSpaceCLM ℂ paperChi 0 ∞ ∞ (rhoZeroSqSchwartz n) := (rfl)
@[simp] theorem rhoZeroSqSchwartz_apply (n : ℕ) (x : ℝ) :
    rhoZeroSqSchwartz n x = rhoZeroSchwartz n x * rhoZeroSchwartz n x := (rfl)
@[simp] theorem toDistr_rhoZeroSqBesov (n : ℕ) :
    (rhoZeroSqBesov n).toDistr = (rhoZeroSqSchwartz n : 𝓢'(ℝ, ℂ)) :=
  SchwartzMap.toDistr_toBesovSpaceCLM paperChi 0 ∞ ∞ (rhoZeroSqSchwartz n)

/-- Localization interval `B_j = {x : 2^j |x - 2^{2n+j}| ≤ 1}`. -/
def boldB (n j : ℕ) : Set ℝ := {x : ℝ | (2 : ℝ) ^ j * |x - (2 : ℝ) ^ (2 * n + j)| ≤ 1}
theorem boldB_def (n j : ℕ) :
    boldB n j = {x : ℝ | (2 : ℝ) ^ j * |x - (2 : ℝ) ^ (2 * n + j)| ≤ 1} := (rfl)
@[simp, grind =] theorem mem_boldB {n j : ℕ} {x : ℝ} :
    x ∈ boldB n j ↔ (2 : ℝ) ^ j * |x - (2 : ℝ) ^ (2 * n + j)| ≤ 1 := Iff.rfl
theorem center_mem_boldB (n j : ℕ) : (2 : ℝ) ^ (2 * n + j) ∈ boldB n j := by simp [mem_boldB]

/-- Diagonal squared wave-packet sum `U₁ = ∑_{ℓ ∈ ℕ(n)} φ(2^ℓ (x - 2^{2n+ℓ}))²`. -/
def capU1 (n : ℕ) : 𝓢(ℝ, ℂ) := ∑ ℓ ∈ indexSetN n, mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n ℓ)

/-- Off-diagonal squared wave-packet sum
`U₂ = ∑_{ℓ ≠ m} φ(2^ℓ (x - 2^{2n+ℓ})) φ(2^m (x - 2^{2n+m}))`. -/
def capU2 (n : ℕ) : 𝓢(ℝ, ℂ) :=
  ∑ ℓ ∈ indexSetN n, ∑ m ∈ (indexSetN n).erase ℓ, mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n m)

/-- Diagonal squared wave-packet sum `U_{1,2}` excluding index `j`. -/
def capU12 (n j : ℕ) : 𝓢(ℝ, ℂ) :=
  ∑ ℓ ∈ (indexSetN n).erase j, mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n ℓ)

/-- High-frequency cosine-modulated component `Φ₂(x) = (1 / 2) θ(x)² cos(2π (17 / 12) x)`
of `φ²`. -/
def capPhi2 : 𝓢(ℝ, ℂ) := ((1 / 2 : ℝ) : ℂ) • cosModSchwartz (17 / 12) (mulSchwartz theta theta)

private noncomputable def capU (n : ℕ) : 𝓢(ℝ, ℂ) := mulSchwartz (envelopeSum n) (envelopeSum n)
private noncomputable def thetaSq : 𝓢(ℝ, ℂ) := mulSchwartz theta theta
private noncomputable def capPhi1 : 𝓢(ℝ, ℂ) := ((1 / 2 : ℝ) : ℂ) • thetaSq

private lemma mulSchwartz_phi_self : mulSchwartz phi phi = capPhi1 - capPhi2 := by
  ext x; simp only [mulSchwartz_apply, sub_apply, capPhi1, capPhi2, smul_apply,
    cosModSchwartz_apply, smul_eq_mul, thetaSq]
  rw [phi_apply, theta_eq_ofReal_re]
  set r : ℝ := (theta x).re; set α : ℝ := 2 * Real.pi * (17 / 24) * x
  rw [show 2 * Real.pi * (17 / 12 : ℝ) * x = 2 * α by dsimp [α]; ring]
  have hsin : Real.sin α * Real.sin α = 1 / 2 - 1 / 2 * Real.cos (2 * α) := by
    rw [Real.cos_two_mul, ← sq, Real.cos_sq']; ring
  exact_mod_cast (show (r * Real.sin α) * (r * Real.sin α) =
    (1 / 2) * (r * r) - (1 / 2) * (Real.cos (2 * α) * (r * r)) by nlinarith [hsin])

private lemma fourier_thetaSq_support_bounds {ξ : ℝ} (hξ : 𝓕 thetaSq ξ ≠ 0) : |ξ| < 1 / 50 := by
  obtain ⟨t, ht1, ht2⟩ := fourier_mulSchwartz_ne_zero hξ; rw [fourier_theta] at ht1 ht2
  have htri : |ξ| ≤ |t| + |ξ - t| := by simpa [add_sub_cancel] using abs_add_le t (ξ - t)
  linarith [abs_lt_of_thetaHat_ne_zero ht1, abs_lt_of_thetaHat_ne_zero ht2]

private lemma fourier_capPhi2_support_bounds {ξ : ℝ} (hξ : 𝓕 capPhi2 ξ ≠ 0) :
    17 / 12 - 1 / 50 ≤ |ξ| ∧ |ξ| ≤ 17 / 12 + 1 / 50 := by
  rw [capPhi2, fourier_smul_s, smul_apply, smul_eq_mul, fourier_cosModSchwartz_apply] at hξ
  have hor : 𝓕 thetaSq (ξ - 17 / 12) ≠ 0 ∨ 𝓕 thetaSq (ξ + 17 / 12) ≠ 0 := by
    by_contra h; push Not at h
    change 𝓕 (mulSchwartz theta theta) (ξ - 17 / 12) = 0 ∧
      𝓕 (mulSchwartz theta theta) (ξ + 17 / 12) = 0 at h
    exact hξ (by rw [h.1, h.2, add_zero, mul_zero, mul_zero])
  rcases hor with h | h <;> have hlt := abs_lt.1 (fourier_thetaSq_support_bounds h)
  · rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩

private lemma paperBlock_packetShiftScale_capPhi1_eq_zero (n j : ℕ) :
    paperBlock (j : ℤ) (packetShiftScale n j capPhi1 : 𝓢'(ℝ, ℂ)) = 0 := by
  rw [paperBlock_natCast, TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq]
  have hsmul : SchwartzMap.smulLeftCLM ℂ
      (fun ξ ↦ (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ))
      (𝓕 (packetShiftScale n j capPhi1)) = 0 := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (paperChi.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley (j + 1)),
      paperChi_inhomogeneousLittlewoodPaley_succ]
    by_cases h0 : 𝓕 (packetShiftScale n j capPhi1) ξ = 0
    · simp [h0]
    · have h1 := fourier_packetShiftScale_ne_zero n j h0
      rw [capPhi1, fourier_smul_s, smul_apply, smul_eq_mul] at h1
      have hb := fourier_thetaSq_support_bounds (right_ne_zero_of_mul h1)
      have hlo : |((2 : ℝ) ^ j)⁻¹ * ξ| ≤ 3 / 4 := by linarith
      rw [paperPhi_eq_zero_of_abs_le hlo, Complex.ofReal_zero, zero_smul]; rfl
  rw [SchwartzMap.fourierMultiplierCLM_apply, hsmul, FourierTransform.fourierInv_zero, map_zero]

private lemma paperBlock_packetShiftScale_capPhi2_eq_self (n j : ℕ) :
    paperBlock (j : ℤ) (packetShiftScale n j capPhi2 : 𝓢'(ℝ, ℂ)) =
      (packetShiftScale n j capPhi2 : 𝓢'(ℝ, ℂ)) := by
  rw [paperBlock_natCast, TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq]
  have hsmul : SchwartzMap.smulLeftCLM ℂ
      (fun ξ ↦ (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ))
      (𝓕 (packetShiftScale n j capPhi2)) = 𝓕 (packetShiftScale n j capPhi2) := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (paperChi.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley (j + 1)),
      paperChi_inhomogeneousLittlewoodPaley_succ]
    by_cases h0 : 𝓕 (packetShiftScale n j capPhi2) ξ = 0
    · simp [h0]
    · have hb := fourier_capPhi2_support_bounds (fourier_packetShiftScale_ne_zero n j h0)
      rw [paperPhi_eq_one_of_abs_bounds (by linarith [hb.1]) (by linarith [hb.2]),
        Complex.ofReal_one, one_smul]
  rw [SchwartzMap.fourierMultiplierCLM_apply, hsmul, FourierTransform.fourierInv_fourier_eq]

/-- Frequency identity `Δ_j (ρ₀²) = (1 / 2) n⁻¹ (log n)² Δ_j U` for `16 ≤ n` and
`j ∈ indexSetN n`. -/
theorem paperBlock_rhoZeroSqSchwartz_eq {n j : ℕ} (hn : 16 ≤ n) (hj : j ∈ indexSetN n) :
    paperBlock (j : ℤ) (rhoZeroSqSchwartz n : 𝓢'(ℝ, ℂ)) =
      (((1 / 2 : ℝ) * (n : ℝ)⁻¹ * (Real.log n) ^ 2 : ℝ) : ℂ) •
        paperBlock (j : ℤ) (mulSchwartz (envelopeSum n) (envelopeSum n) : 𝓢'(ℝ, ℂ)) := by
  set c : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log n
  let modU : 𝓢(ℝ, ℂ) := cosModSchwartz ((17 / 6 : ℝ) * (2 : ℝ) ^ n) (capU n)
  have hdecomp : rhoZeroSqSchwartz n =
      (((1 / 2 : ℝ) * c ^ 2 : ℝ) : ℂ) • capU n - (((1 / 2 : ℝ) * c ^ 2 : ℝ) : ℂ) • modU := by
    ext x; simp only [rhoZeroSqSchwartz_apply, rhoZeroSchwartz_apply, sub_apply, smul_apply,
      smul_eq_mul, modU, cosModSchwartz_apply, capU, mulSchwartz_apply, envelopeSum_apply]
    have hsum : (∑ ℓ ∈ indexSetN n, phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))) =
        ((∑ ℓ ∈ indexSetN n, (phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ phi_eq_ofReal_re _
    rw [hsum]
    set S : ℝ := ∑ ℓ ∈ indexSetN n, (phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))).re
    set α : ℝ := 2 * Real.pi * (17 / 12) * (2 : ℝ) ^ n * x
    have hsin2 : Real.sin α * Real.sin α = 1 / 2 - 1 / 2 * Real.cos (2 * α) := by
      rw [Real.cos_two_mul, ← sq, Real.cos_sq']; ring
    have h2α : 2 * α = 2 * Real.pi * ((17 / 6 : ℝ) * (2 : ℝ) ^ n) * x := by dsimp [α]; ring
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; rw [← h2α]; linear_combination c ^ 2 * S ^ 2 * hsin2
  have hmodU_vanish : paperBlock (j : ℤ) (modU : 𝓢'(ℝ, ℂ)) = 0 := by
    rw [paperBlock_natCast, TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq]
    have hsmul : SchwartzMap.smulLeftCLM ℂ
        (fun ξ ↦ (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) (𝓕 modU) = 0 := by
      ext ξ
      rw [SchwartzMap.smulLeftCLM_apply_apply
        (paperChi.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley (j + 1)),
        paperChi_inhomogeneousLittlewoodPaley_succ]
      by_cases h0 : 𝓕 modU ξ = 0
      · simp [h0]
      · rw [show modU = cosModSchwartz ((17 / 6 : ℝ) * (2 : ℝ) ^ n) (capU n) from rfl,
          fourier_cosModSchwartz_apply] at h0
        have hor : 𝓕 (capU n) (ξ - (17 / 6 : ℝ) * (2 : ℝ) ^ n) ≠ 0 ∨
            𝓕 (capU n) (ξ + (17 / 6 : ℝ) * (2 : ℝ) ^ n) ≠ 0 := by
          by_contra h; push Not at h; exact h0 (by rw [h.1, h.2, add_zero, mul_zero])
        have hcapU_bd (η : ℝ) (hη : 𝓕 (capU n) η ≠ 0) : |η| ≤ (1 / 12 : ℝ) * (2 : ℝ) ^ n := by
          obtain ⟨t, ht1, ht2⟩ := fourier_mulSchwartz_ne_zero hη
          obtain ⟨ℓ₁, hℓ₁, _, hhi₁⟩ := fourier_envelopeSum_support_bounds n ht1
          obtain ⟨ℓ₂, hℓ₂, _, hhi₂⟩ := fourier_envelopeSum_support_bounds n ht2
          have hℓ₁_nat := (mem_indexSetN_nat_bounds hℓ₁).2.2
          have hℓ₂_nat := (mem_indexSetN_nat_bounds hℓ₂).2.2
          have h2ℓ₁ := two_pow_le_div_256 (a := ℓ₁) (b := n) (by omega)
          have h2ℓ₂ := two_pow_le_div_256 (a := ℓ₂) (b := n) (by omega)
          linarith [show |η| ≤ |t| + |η - t| by simpa [add_sub_cancel] using abs_add_le t (η - t)]
        have hξ_lb : (11 / 4 : ℝ) * (2 : ℝ) ^ n ≤ |ξ| := by
          rcases hor with h | h <;> have hbd := hcapU_bd _ h
          · have htri := abs_sub_abs_le_abs_sub ((17 / 6 : ℝ) * (2 : ℝ) ^ n) ξ
            rw [abs_sub_comm, abs_of_pos (by positivity : (0 : ℝ) < (17 / 6 : ℝ) * (2 : ℝ) ^ n)]
              at htri; linarith
          · have htri := abs_sub_abs_le_abs_sub (-((17 / 6 : ℝ) * (2 : ℝ) ^ n)) ξ
            rw [abs_sub_comm, sub_neg_eq_add, abs_neg,
              abs_of_pos (by positivity : (0 : ℝ) < (17 / 6 : ℝ) * (2 : ℝ) ^ n)] at htri; linarith
        have hj_nat := (mem_indexSetN_nat_bounds hj).2.2
        have hpow := two_pow_le_div_256 (a := j) (b := n) (by omega)
        have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        rw [paperPhi_eq_zero_of_le_abs (by
          rw [abs_mul, abs_of_pos (inv_pos.2 h2j), inv_mul_eq_div, le_div_iff₀ h2j]; linarith),
          Complex.ofReal_zero, zero_smul]; rfl
    rw [SchwartzMap.fourierMultiplierCLM_apply, hsmul, FourierTransform.fourierInv_zero, map_zero]
  have hc_sq : (1 / 2 : ℝ) * c ^ 2 = (1 / 2 : ℝ) * (n : ℝ)⁻¹ * (Real.log n) ^ 2 := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp [c]; rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]; ring
  rw [hdecomp, map_sub (SchwartzMap.toTemperedDistributionCLM ℝ ℂ volume),
    map_smul (SchwartzMap.toTemperedDistributionCLM ℝ ℂ volume),
    map_smul (SchwartzMap.toTemperedDistributionCLM ℝ ℂ volume),
    map_sub, map_smul, map_smul, hmodU_vanish, smul_zero, sub_zero, hc_sq]; rfl
private lemma capU_eq_add (n : ℕ) : capU n = capU1 n + capU2 n := by
  ext x; simp only [capU, capU1, capU2, mulSchwartz_apply, envelopeSum_apply, add_apply, sum_apply,
    shiftedPhi_apply]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase (indexSetN n) _ hℓ]
private lemma capU1_eq_add {n j : ℕ} (hj : j ∈ indexSetN n) :
    capU1 n = mulSchwartz (shiftedPhi n j) (shiftedPhi n j) + capU12 n j := by
  ext x; simp only [capU1, capU12, add_apply, sum_apply, mulSchwartz_apply]
  rw [← Finset.add_sum_erase _ _ hj]
private lemma exists_paperBlock_schwartz_eq (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    ∃ g : Lp ℂ ∞ (volume : Measure ℝ), paperBlock (j : ℤ) (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ)) := by
  obtain ⟨_, hC⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le
    (F := ℂ) (E := ℝ) paperChi
  obtain ⟨g, hg, _⟩ := hC (p := ∞) (j + 1) (f.toLp ∞ volume)
  rw [Lp.toTemperedDistribution_toLp_eq] at hg; exact ⟨g, by simpa [paperBlock_natCast] using hg⟩
private lemma neg100_rpow_le_of_pow_le {c : ℝ} {e : ℕ} (hc : (2 : ℝ) ^ e ≤ 1 + c) :
    (1 + c) ^ (-(100 : ℝ)) ≤ (2 : ℝ) ^ (-100 * (e : ℝ)) := by
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hc (by norm_num)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf

private lemma capU2_pointwise_le {Kφ : ℝ} (hKφ : 0 < Kφ)
    (hdecφ : ∀ x : ℝ, ‖phi x‖ ≤ Kφ * (1 + |x|) ^ (-(100 : ℝ))) (n : ℕ) (x : ℝ) :
    ‖capU2 n x‖ ≤ Kφ ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := by
  have hterm : ∀ ℓ ∈ indexSetN n, ∀ m ∈ (indexSetN n).erase ℓ,
      ‖shiftedPhi n ℓ x * shiftedPhi n m x‖ ≤ Kφ ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := by
    intro ℓ hℓ m hm; have hmS := Finset.mem_of_mem_erase hm
    rw [shiftedPhi_apply, shiftedPhi_apply, norm_mul]
    have h1 := hdecφ ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))
    have h2 := hdecφ ((2 : ℝ) ^ m * (x - (2 : ℝ) ^ (2 * n + m)))
    have hgap := two_pow_gap_ge (n := n) (mem_indexSetN.1 hℓ).1 (mem_indexSetN.1 hmS).1
      (Finset.ne_of_mem_erase hm).symm
    have htri : |(2 : ℝ) ^ (2 * n + ℓ) - (2 : ℝ) ^ (2 * n + m)| ≤
        |x - (2 : ℝ) ^ (2 * n + ℓ)| + |x - (2 : ℝ) ^ (2 * n + m)| := by
      have := abs_add_le ((2 : ℝ) ^ (2 * n + ℓ) - x) (x - (2 : ℝ) ^ (2 * n + m))
      rw [abs_sub_comm ((2 : ℝ) ^ (2 * n + ℓ)) x] at this; simpa [sub_add_sub_cancel] using this
    have hmax : (2 : ℝ) ^ (2 * n) ≤
        max (|x - (2 : ℝ) ^ (2 * n + ℓ)|) (|x - (2 : ℝ) ^ (2 * n + m)|) := by
      linarith [le_max_left (|x - (2 : ℝ) ^ (2 * n + ℓ)|) (|x - (2 : ℝ) ^ (2 * n + m)|),
        le_max_right (|x - (2 : ℝ) ^ (2 * n + ℓ)|) (|x - (2 : ℝ) ^ (2 * n + m)|)]
    have hpow1 : ∀ k : ℕ, (1 + |(2 : ℝ) ^ k * (x - (2 : ℝ) ^ (2 * n + k))|) ^ (-(100 : ℝ)) ≤ 1 :=
      fun k ↦ Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [abs_nonneg ((2 : ℝ) ^ k * (x - (2 : ℝ) ^ (2 * n + k)))]) (by norm_num)
    have hpow200 : ∀ k : ℕ, (2 : ℝ) ^ (2 * n) ≤ |x - (2 : ℝ) ^ (2 * n + k)| →
        (1 + |(2 : ℝ) ^ k * (x - (2 : ℝ) ^ (2 * n + k))|) ^ (-(100 : ℝ)) ≤
          (2 : ℝ) ^ (-200 * (n : ℝ)) := fun k hk ↦
      (neg100_rpow_le_of_pow_le (e := 2 * n) (by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
        nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k),
          abs_nonneg (x - (2 : ℝ) ^ (2 * n + k))])).trans_eq (by push_cast; ring_nf)
    have hden : (1 + |(2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))|) ^ (-(100 : ℝ)) *
        (1 + |(2 : ℝ) ^ m * (x - (2 : ℝ) ^ (2 * n + m))|) ^ (-(100 : ℝ)) ≤
        (2 : ℝ) ^ (-200 * (n : ℝ)) := by
      rcases le_max_iff.1 hmax with hL | hR
      · exact (mul_le_mul (hpow200 ℓ hL) (hpow1 m) (by positivity) (by positivity)).trans_eq
          (mul_one _)
      · exact (mul_le_mul (hpow1 ℓ) (hpow200 m hR) (by positivity) zero_le_one).trans_eq
          (one_mul _)
    calc ‖phi ((2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ)))‖ *
          ‖phi ((2 : ℝ) ^ m * (x - (2 : ℝ) ^ (2 * n + m)))‖
        ≤ (Kφ * (1 + |(2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))|) ^ (-(100 : ℝ))) *
            (Kφ * (1 + |(2 : ℝ) ^ m * (x - (2 : ℝ) ^ (2 * n + m))|) ^ (-(100 : ℝ))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = Kφ ^ 2 * ((1 + |(2 : ℝ) ^ ℓ * (x - (2 : ℝ) ^ (2 * n + ℓ))|) ^ (-(100 : ℝ)) *
            (1 + |(2 : ℝ) ^ m * (x - (2 : ℝ) ^ (2 * n + m))|) ^ (-(100 : ℝ))) := by ring
      _ ≤ Kφ ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := mul_le_mul_of_nonneg_left hden (sq_nonneg Kφ)
  have hcard : ((indexSetN n).card : ℝ) ≤ (n : ℝ) := card_indexSetN_le n
  have hsum_bd : ‖capU2 n x‖ ≤ ∑ ℓ ∈ indexSetN n, ∑ _m ∈ (indexSetN n).erase ℓ,
      Kφ ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := by
    simp only [capU2, sum_apply, mulSchwartz_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum (hterm ℓ hℓ)))
  refine hsum_bd.trans ?_
  calc ∑ ℓ ∈ indexSetN n, ∑ _m ∈ (indexSetN n).erase ℓ, (Kφ ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)))
      ≤ ∑ _ℓ ∈ indexSetN n, (n : ℝ) * (Kφ ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ))) := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_; rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_erase_le.trans (by exact_mod_cast hcard)) (by positivity)
    _ ≤ (n : ℝ) * ((n : ℝ) * (Kφ ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Kφ ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := by ring

/-- Super-exponential `L^∞` upper bound `‖Δ_j(U₂(n))‖_{L^∞} ≤ C n² 2^{-200 n}` for off-diagonal
product interactions (`j ∈ indexSetN n`, `n ≥ 16`). -/
theorem exists_capU2_block_linfty_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃n j : ℕ⦄, 16 ≤ n → j ∈ indexSetN n →
      ∃ g : Lp ℂ ∞ (volume : Measure ℝ),
        (g : 𝓢'(ℝ, ℂ)) = paperBlock (j : ℤ) (capU2 n : 𝓢'(ℝ, ℂ)) ∧
        ‖g‖ ≤ C * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := by
  obtain ⟨Kφ, hKφ, hdecφ⟩ := exists_schwartz_decay_of_order phi 100
  obtain ⟨C₀, hC₀⟩ := TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le
    (F := ℂ) (E := ℝ) paperChi
  refine ⟨max C₀ 1 * Kφ ^ 2, by positivity, fun n j _ _ ↦ ?_⟩
  obtain ⟨g, hg, hgn⟩ := hC₀ (p := ∞) (j + 1) ((capU2 n).toLp ∞ volume)
  rw [Lp.toTemperedDistribution_toLp_eq, ← paperBlock_natCast] at hg; refine ⟨g, hg.symm, ?_⟩
  have hcapU2_le :
      ‖(capU2 n).toLp ∞ volume‖ ≤ Kφ ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := by
    rw [SchwartzMap.norm_toLp, eLpNorm_exponent_top (capU2 n).continuous.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNormEssSup_le_of_ae_bound (.of_forall (capU2_pointwise_le hKφ hdecφ n)))
  calc ‖g‖ ≤ C₀ * ‖(capU2 n).toLp ∞ volume‖ := hgn
    _ ≤ max C₀ 1 * (Kφ ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ))) :=
        mul_le_mul (le_max_left _ _) hcapU2_le (norm_nonneg _) (by positivity)
    _ = max C₀ 1 * Kφ ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) := by ring

/-- Exact formula and center-point lower bound `θ(0)² / 2` on `boldB n j` for the diagonal
dyadic block `Δ_j(φ_{n,j}²)`. -/
theorem capU11_block_boldB_ge (n j : ℕ) :
    paperBlock (j : ℤ) (mulSchwartz (shiftedPhi n j) (shiftedPhi n j) : 𝓢'(ℝ, ℂ)) =
      (-(packetShiftScale n j capPhi2 : 𝓢'(ℝ, ℂ))) ∧
    ‖(-(packetShiftScale n j capPhi2)) ((2 : ℝ) ^ (2 * n + j))‖ = (theta 0).re ^ 2 / 2 ∧
    (2 : ℝ) ^ (2 * n + j) ∈ boldB n j := by
  have hshift : mulSchwartz (shiftedPhi n j) (shiftedPhi n j) =
      packetShiftScale n j capPhi1 - packetShiftScale n j capPhi2 := by
    ext x; have h := congrArg (fun f : 𝓢(ℝ, ℂ) ↦
      f ((2 : ℝ) ^ j * (x - (2 : ℝ) ^ (2 * n + j)))) mulSchwartz_phi_self
    simpa [mulSchwartz_apply, sub_apply] using h
  refine ⟨?_, ?_, center_mem_boldB n j⟩
  · rw [hshift, map_sub (SchwartzMap.toTemperedDistributionCLM ℝ ℂ volume), map_sub,
      paperBlock_packetShiftScale_capPhi1_eq_zero, paperBlock_packetShiftScale_capPhi2_eq_self,
      zero_sub]
  · rw [neg_apply, norm_neg, packetShiftScale_apply, sub_self, mul_zero]
    simp only [capPhi2, smul_apply, cosModSchwartz_apply, smul_eq_mul,
      mulSchwartz_apply, mul_zero, Real.cos_zero, Complex.ofReal_one]
    have ht0 : theta 0 * theta 0 = (((theta 0).re ^ 2 : ℝ) : ℂ) := by
      have hre := theta_eq_ofReal_re 0; rw [hre, ← Complex.ofReal_mul]; simp [sq]
    rw [one_mul, ht0, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]; ring
private noncomputable def kernelPhi1 : 𝓢(ℝ, ℂ) :=
  𝓕⁻ ((hasCompactSupport_paperPhi.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp contDiff_paperPhi))
private lemma paperBlock_eq_integral_kernelPhi1 (j : ℕ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ((SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ : ℝ ↦ (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) f) : 𝓢(ℝ, ℂ)) x =
      ∫ y : ℝ, (((2 : ℝ) ^ j : ℝ) : ℂ) * kernelPhi1 ((2 : ℝ) ^ j * (x - y)) * f y := by
  let σ : 𝓢(ℝ, ℂ) := ((paperChi.hasCompactSupport_inhomogeneousLittlewoodPaley (j + 1)).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (paperChi.contDiff_inhomogeneousLittlewoodPaley (j + 1)))
  have hfm : SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ : ℝ ↦ (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) f x =
      SchwartzMap.fourierMultiplierCLM ℂ σ f x := by congr 1
  rw [hfm, SchwartzMap.fourierMultiplierCLM_apply_eq_integral (F := ℂ) σ f x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hσ_dil : (σ : ℝ → ℂ) = fun ξ ↦ (paperPhi (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) := by
    ext ξ; change (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ) = _
    rw [paperChi_inhomogeneousLittlewoodPaley_succ, smul_eq_mul]
  have hdil := TauCeti.fourierInv_comp_smul (E := ℝ) (F := ℂ)
    (fun ξ : ℝ ↦ (paperPhi ξ : ℂ)) (((2 : ℝ) ^ j)⁻¹) (x - y)
  rw [Module.finrank_self, pow_one, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j),
    inv_inv] at hdil
  have hker : 𝓕⁻ σ (x - y) = (((2 : ℝ) ^ j : ℝ) : ℂ) * kernelPhi1 ((2 : ℝ) ^ j * (x - y)) := by
    rw [SchwartzMap.fourierInv_coe, hσ_dil, hdil, Complex.real_smul, smul_eq_mul]
    congr 1; rw [kernelPhi1, SchwartzMap.fourierInv_coe]; rfl
  dsimp only; rw [hker, smul_eq_mul]
private lemma integrable_scaled_decay {r : ℝ} (hr : (1 : ℝ) < r) (a c : ℝ) (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ (1 + a * |y - c|) ^ (-r)) volume ∧
    ∫ y : ℝ, (1 + a * |y - c|) ^ (-r) = a⁻¹ * ∫ z : ℝ, (1 + |z|) ^ (-r) := by
  have hbase : Integrable (fun z : ℝ ↦ (1 + |z|) ^ (-r)) volume := by
    refine (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r)
      (by rw [Module.finrank_self, Nat.cast_one]; exact hr)).congr (.of_forall fun z ↦ ?_)
    simp [Real.norm_eq_abs]
  have hrew : (fun y : ℝ ↦ (1 + a * |y - c|) ^ (-r)) = fun y ↦ (1 + |a * y - a * c|) ^ (-r) := by
    ext y; rw [← mul_sub, abs_mul, abs_of_pos ha]
  rw [hrew]; refine ⟨(hbase.comp_sub_right (a * c)).comp_smul ha.ne', ?_⟩
  rw [Measure.integral_comp_mul_left (fun z : ℝ ↦ (1 + |z - a * c|) ^ (-r)) a,
    smul_eq_mul, abs_inv, abs_of_pos ha,
    MeasureTheory.integral_sub_right_eq_self (fun z : ℝ ↦ (1 + |z|) ^ (-r)) (a * c)]

private lemma capU12_term_integral_le {K_ker Kφ : ℝ} (hK_ker : 0 < K_ker) (hKφ : 0 < Kφ)
    (hdec_ker : ∀ x : ℝ, ‖kernelPhi1 x‖ ≤ K_ker * (1 + |x|) ^ (-(100 : ℝ)))
    (hdecφ : ∀ x : ℝ, ‖phi x‖ ≤ Kφ * (1 + |x|) ^ (-(100 : ℝ)))
    {n j ℓ : ℕ} (hn : 16 ≤ n) (hj : j ∈ indexSetN n) (hℓ : ℓ ∈ (indexSetN n).erase j)
    {x : ℝ} (hxB : x ∈ boldB n j) :
    ‖∫ y : ℝ, (((2 : ℝ) ^ j : ℝ) : ℂ) * kernelPhi1 ((2 : ℝ) ^ j * (x - y)) *
        mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n ℓ) y‖ ≤
      K_ker * Kφ ^ 2 *
        ((∫ y : ℝ, (1 + |y|) ^ (-(200 : ℝ))) + ∫ t : ℝ, (1 + |t|) ^ (-(100 : ℝ))) *
        (2 : ℝ) ^ (-100 * (n : ℝ)) := by
  let I_ker : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(100 : ℝ))
  let I_phi : ℝ := ∫ y : ℝ, (1 + |y|) ^ (-(200 : ℝ))
  have hI_phi_nn : 0 ≤ I_phi := integral_nonneg fun _ ↦ by positivity
  have hℓS := Finset.mem_of_mem_erase hℓ
  have hkernel_bd (y : ℝ) :
      ‖(((2 : ℝ) ^ j : ℝ) : ℂ) * kernelPhi1 ((2 : ℝ) ^ j * (x - y)) *
          mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n ℓ) y‖ ≤
        K_ker * Kφ ^ 2 * ((2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
          (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ))) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mulSchwartz_apply, shiftedPhi_apply, norm_mul]
    have hk : ‖kernelPhi1 ((2 : ℝ) ^ j * (x - y))‖ ≤
        K_ker * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) := by
      simpa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)] using
        hdec_ker ((2 : ℝ) ^ j * (x - y))
    have hp : ‖phi ((2 : ℝ) ^ ℓ * (y - (2 : ℝ) ^ (2 * n + ℓ)))‖ ≤
        Kφ * (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(100 : ℝ)) := by
      simpa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)] using
        hdecφ ((2 : ℝ) ^ ℓ * (y - (2 : ℝ) ^ (2 * n + ℓ)))
    have h200 : (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(100 : ℝ)) *
        (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(100 : ℝ)) =
        (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc (2 : ℝ) ^ j * ‖kernelPhi1 ((2 : ℝ) ^ j * (x - y))‖ *
          (‖phi ((2 : ℝ) ^ ℓ * (y - (2 : ℝ) ^ (2 * n + ℓ)))‖ *
            ‖phi ((2 : ℝ) ^ ℓ * (y - (2 : ℝ) ^ (2 * n + ℓ)))‖)
        ≤ (2 : ℝ) ^ j * (K_ker * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ))) *
            ((Kφ * (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(100 : ℝ))) *
              (Kφ * (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(100 : ℝ)))) := by gcongr
      _ = _ := by rw [← h200]; ring
  let A1 : Set ℝ := {y : ℝ | |y - (2 : ℝ) ^ (2 * n + j)| ≤ (2 : ℝ) ^ (2 * n)}
  let A2 : Set ℝ := {y : ℝ | (2 : ℝ) ^ (2 * n) < |y - (2 : ℝ) ^ (2 * n + j)|}
  have hA1_m : MeasurableSet A1 :=
    (isClosed_le (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  have hA2_m : MeasurableSet A2 :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).measurableSet
  have hgap_pow := two_pow_gap_ge (n := n) (mem_indexSetN.1 hℓS).1 (mem_indexSetN.1 hj).1
    (Finset.ne_of_mem_erase hℓ)
  obtain ⟨hint_phi_s, hval_phi_s⟩ := integrable_scaled_decay (r := 200) (by norm_num)
    ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ (2 * n + ℓ)) (by positivity)
  obtain ⟨hint_ker_s0, hval_ker_s0⟩ := integrable_scaled_decay (r := 100) (by norm_num)
    ((2 : ℝ) ^ j) x (by positivity)
  have hint_ker_s : Integrable
      (fun y : ℝ ↦ (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ))) volume :=
    (hint_ker_s0.const_mul ((2 : ℝ) ^ j)).congr
      (.of_forall fun _ ↦ by dsimp only; rw [abs_sub_comm])
  have hval_ker_s : ∫ y : ℝ, (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) = I_ker := by
    have hc : (fun y : ℝ ↦ (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ))) =
        fun y ↦ (1 + (2 : ℝ) ^ j * |y - x|) ^ (-(100 : ℝ)) := by ext; rw [abs_sub_comm]
    rw [integral_const_mul, hc, hval_ker_s0, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0), one_mul]
  have hint_main : Integrable (fun y : ℝ ↦
      (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
        (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ))) volume := by
    refine (hint_phi_s.const_mul ((2 : ℝ) ^ j)).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    have h1 : (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j) (abs_nonneg (x - y))])
        (by norm_num)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) (by positivity)
  have hdom_A1 : ∫ y in A1, (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
        (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ)) ≤
      I_ker * (2 : ℝ) ^ (-400 * (n : ℝ)) := by
    refine ((setIntegral_mono_on hint_main.integrableOn
      (hint_ker_s.const_mul ((2 : ℝ) ^ (-400 * (n : ℝ)))).integrableOn hA1_m fun y hy ↦ ?_).trans
        (setIntegral_le_integral (hint_ker_s.const_mul _)
          (.of_forall fun _ ↦ by positivity))).trans_eq
      (by rw [integral_const_mul, hval_ker_s, mul_comm])
    change |y - (2 : ℝ) ^ (2 * n + j)| ≤ (2 : ℝ) ^ (2 * n) at hy
    have htri : |(2 : ℝ) ^ (2 * n + ℓ) - (2 : ℝ) ^ (2 * n + j)| ≤
        |y - (2 : ℝ) ^ (2 * n + j)| + |y - (2 : ℝ) ^ (2 * n + ℓ)| := by
      have := abs_add_le (y - (2 : ℝ) ^ (2 * n + j)) ((2 : ℝ) ^ (2 * n + ℓ) - y)
      rw [abs_sub_comm ((2 : ℝ) ^ (2 * n + ℓ)) y] at this
      simpa [add_comm, sub_add_sub_cancel] using this
    have h1 : (2 : ℝ) ^ (2 * n) ≤ 1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)| := by
      nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := ℓ),
        abs_nonneg (y - (2 : ℝ) ^ (2 * n + ℓ))]
    have h400 : (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ)) ≤
        (2 : ℝ) ^ (-400 * (n : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring)
    rw [mul_comm ((2 : ℝ) ^ (-400 * (n : ℝ)))]
    exact mul_le_mul_of_nonneg_left h400 (by positivity)
  have hdom_A2 : ∫ y in A2, (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
        (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ)) ≤
      I_phi * (2 : ℝ) ^ (-100 * (n : ℝ)) := by
    have hI_le : ∫ y : ℝ, (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ)) ≤
        I_phi := by
      rw [hval_phi_s]
      exact mul_le_of_le_one_left hI_phi_nn (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
    have hexp_le : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-100 * (2 * (n : ℝ) - 1 + j)) ≤
        (2 : ℝ) ^ (-100 * (n : ℝ)) := by
      rw [← Real.rpow_add two_pos]; refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      linarith [show (16 : ℝ) ≤ n by exact_mod_cast hn, show (0 : ℝ) ≤ j by positivity]
    refine ((setIntegral_mono_on hint_main.integrableOn
      (hint_phi_s.const_mul
        ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ (-100 * (2 * (n : ℝ) - 1 + j)))).integrableOn
      hA2_m fun y hy ↦ ?_).trans (setIntegral_le_integral (hint_phi_s.const_mul _)
        (.of_forall fun _ ↦ by positivity))).trans
      (by rw [integral_const_mul]; exact (mul_le_mul hexp_le hI_le
        (integral_nonneg fun _ ↦ by positivity) (by positivity)).trans_eq (mul_comm _ _))
    change (2 : ℝ) ^ (2 * n) < |y - (2 : ℝ) ^ (2 * n + j)| at hy; rw [mem_boldB] at hxB
    have hx1 : |x - (2 : ℝ) ^ (2 * n + j)| ≤ 1 := by
      nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := j),
        abs_nonneg (x - (2 : ℝ) ^ (2 * n + j))]
    have htri : |y - (2 : ℝ) ^ (2 * n + j)| ≤ |x - y| + |x - (2 : ℝ) ^ (2 * n + j)| := by
      have := abs_add_le (y - x) (x - (2 : ℝ) ^ (2 * n + j))
      rw [abs_sub_comm y x] at this; simpa [add_comm, sub_add_sub_cancel] using this
    have h2n_eq : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
      have := pow_succ' (2 : ℝ) (2 * n - 1); rwa [show 2 * n - 1 + 1 = 2 * n by omega] at this
    have hxy : (2 : ℝ) ^ (2 * n - 1) ≤ |x - y| := by
      linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := 2 * n - 1)]
    have h100 : (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) ≤
        (2 : ℝ) ^ (-100 * (2 * (n : ℝ) - 1 + j)) := by
      refine (neg100_rpow_le_of_pow_le (e := 2 * n - 1 + j) (by
        rw [pow_add]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity])).trans_eq ?_
      congr 1; rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
    rw [Real.rpow_natCast]; gcongr
  have hsplit_int :
      ∫ y : ℝ, (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
          (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ)) =
        (∫ y in A1, (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
          (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ))) +
        (∫ y in A2, (2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
          (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ))) := by
    have hdisj : Disjoint A1 A2 := Set.disjoint_left.2 fun _ hy1 hy2 ↦
      not_lt_of_ge (Set.mem_ofPred_eq.mp hy1) (Set.mem_ofPred_eq.mp hy2)
    have hunion : A1 ∪ A2 = Set.univ := by
      ext y; simp only [A1, A2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_or_gt _ _
    rw [← setIntegral_union hdisj hA2_m hint_main.integrableOn hint_main.integrableOn, hunion,
      setIntegral_univ]
  have h400_le : (2 : ℝ) ^ (-400 * (n : ℝ)) ≤ (2 : ℝ) ^ (-100 * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [show (0 : ℝ) ≤ n by positivity])
  calc ‖∫ y : ℝ, (((2 : ℝ) ^ j : ℝ) : ℂ) * kernelPhi1 ((2 : ℝ) ^ j * (x - y)) *
          mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n ℓ) y‖
      ≤ ∫ y : ℝ, K_ker * Kφ ^ 2 * ((2 : ℝ) ^ j * (1 + (2 : ℝ) ^ j * |x - y|) ^ (-(100 : ℝ)) *
          (1 + (2 : ℝ) ^ ℓ * |y - (2 : ℝ) ^ (2 * n + ℓ)|) ^ (-(200 : ℝ))) :=
        (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (.of_forall fun _ ↦ norm_nonneg _) (hint_main.const_mul _) (.of_forall hkernel_bd))
    _ ≤ K_ker * Kφ ^ 2 * (I_ker * (2 : ℝ) ^ (-400 * (n : ℝ)) +
          I_phi * (2 : ℝ) ^ (-100 * (n : ℝ))) := by
        rw [integral_const_mul, hsplit_int]
        exact mul_le_mul_of_nonneg_left (add_le_add hdom_A1 hdom_A2) (by positivity)
    _ ≤ K_ker * Kφ ^ 2 * (I_ker * (2 : ℝ) ^ (-100 * (n : ℝ)) +
          I_phi * (2 : ℝ) ^ (-100 * (n : ℝ))) := by gcongr
    _ = K_ker * Kφ ^ 2 * (I_phi + I_ker) * (2 : ℝ) ^ (-100 * (n : ℝ)) := by ring

/-- Convolution tail bound on `boldB n j`:
`‖(Δ_j U_{1,2})(x)‖ ≤ C 2^{-n}` for `x ∈ boldB n j`, `16 ≤ n`, `j ∈ indexSetN n`. -/
theorem exists_capU12_block_boldB_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃n j : ℕ⦄, 16 ≤ n → j ∈ indexSetN n →
      ∀ (g : Lp ℂ ∞ (volume : Measure ℝ)),
        (g : 𝓢'(ℝ, ℂ)) = paperBlock (j : ℤ) (capU12 n j : 𝓢'(ℝ, ℂ)) →
        ∃ S : 𝓢(ℝ, ℂ), (S : 𝓢'(ℝ, ℂ)) = paperBlock (j : ℤ) (capU12 n j : 𝓢'(ℝ, ℂ)) ∧
          (∀ x ∈ boldB n j, ‖S x‖ ≤ C * (2 : ℝ) ^ (-(n : ℝ))) ∧
          (∀ᵐ x ∂volume, x ∈ boldB n j → ‖g x‖ ≤ C * (2 : ℝ) ^ (-(n : ℝ))) := by
  obtain ⟨K_ker, hK_ker, hdec_ker⟩ := exists_schwartz_decay_of_order kernelPhi1 100
  obtain ⟨Kφ, hKφ, hdecφ⟩ := exists_schwartz_decay_of_order phi 100
  let I_ker : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(100 : ℝ))
  let I_phi : ℝ := ∫ y : ℝ, (1 + |y|) ^ (-(200 : ℝ))
  have hI_ker_nn : 0 ≤ I_ker := integral_nonneg fun _ ↦ by positivity
  have hI_phi_nn : 0 ≤ I_phi := integral_nonneg fun _ ↦ by positivity
  let C : ℝ := max (K_ker * Kφ ^ 2 * (I_phi + I_ker)) 1
  refine ⟨C, by positivity, fun n j hn hj g hg ↦ ?_⟩
  let S : 𝓢(ℝ, ℂ) := SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : ℝ ↦ (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) (capU12 n j)
  have hS_td : (S : 𝓢'(ℝ, ℂ)) = paperBlock (j : ℤ) (capU12 n j : 𝓢'(ℝ, ℂ)) := by
    rw [paperBlock_natCast, TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq]
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] S := by
    rw [lp_eq_of_td_eq (hg.trans (hS_td.symm.trans (Lp.toTemperedDistribution_toLp_eq S).symm))]
    exact S.coeFn_toLp ∞ volume
  have hS_bd : ∀ x ∈ boldB n j, ‖S x‖ ≤ C * (2 : ℝ) ^ (-(n : ℝ)) := fun x hxB ↦ by
    have hS_int : S x = ∑ ℓ ∈ (indexSetN n).erase j,
        ∫ y : ℝ, (((2 : ℝ) ^ j : ℝ) : ℂ) * kernelPhi1 ((2 : ℝ) ^ j * (x - y)) *
          mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n ℓ) y := by
      have hfm : S = ∑ ℓ ∈ (indexSetN n).erase j,
          SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ : ℝ ↦ (paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ))
            (mulSchwartz (shiftedPhi n ℓ) (shiftedPhi n ℓ)) := map_sum _ _ _
      rw [hfm, sum_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ paperBlock_eq_integral_kernelPhi1 j _ x
    have hcard_le : (((indexSetN n).erase j).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (by exact_mod_cast card_indexSetN_le n))
    have hpow_bd : (n : ℝ) * (2 : ℝ) ^ (-100 * (n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
      have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      calc (n : ℝ) * (2 : ℝ) ^ (-100 * (n : ℝ))
          ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-100 * (n : ℝ)) := by
            rw [Real.rpow_natCast]; exact mul_le_mul_of_nonneg_right hn_le_2 (by positivity)
        _ ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
            rw [← Real.rpow_add two_pos]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two
              (by linarith [show (0 : ℝ) ≤ n by positivity])
    calc ‖S x‖
        ≤ ∑ _ℓ ∈ (indexSetN n).erase j,
            K_ker * Kφ ^ 2 * (I_phi + I_ker) * (2 : ℝ) ^ (-100 * (n : ℝ)) := by
          rw [hS_int]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦
            capU12_term_integral_le hK_ker hKφ hdec_ker hdecφ hn hj hℓ hxB)
      _ ≤ (n : ℝ) * (C * (2 : ℝ) ^ (-100 * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact le_max_left _ _
      _ = C * ((n : ℝ) * (2 : ℝ) ^ (-100 * (n : ℝ))) := by ring
      _ ≤ C * (2 : ℝ) ^ (-(n : ℝ)) := mul_le_mul_of_nonneg_left hpow_bd (by positivity)
  refine ⟨S, hS_td, hS_bd, ?_⟩; filter_upwards [hg_ae] with x hx hxB; rw [hx]; exact hS_bd x hxB

/-- Asymptotic lower bound for the dyadic window sum of `ρ₀²`. -/
theorem exists_besovWindowNorm_rhoZeroSq_ge :
    ∃ c : ℝ, ∃ N : ℕ, 0 < c ∧ 16 ≤ N ∧ ∀ ⦃n : ℕ⦄, N ≤ n →
      c * (Real.log n) ^ 2 ≤ besovWindowNorm n (rhoZeroSqBesov n) := by
  obtain ⟨C₂, _, hU₂⟩ := exists_capU2_block_linfty_le
  obtain ⟨C₁₂, _, hU₁₂⟩ := exists_capU12_block_boldB_le
  let c₀ : ℝ := (theta 0).re ^ 2 / 2
  have hc₀ : 0 < c₀ := div_pos (sq_pos_of_pos theta_zero_re_pos) (by norm_num)
  have hlim_U₂ : Tendsto (fun n : ℕ ↦ C₂ * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)))
      atTop (𝓝 0) := by
    have h0 : ‖(2 : ℝ) ^ (-200 : ℝ)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
    have hpow := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 h0).const_mul C₂
    rw [mul_zero] at hpow; refine hpow.congr' (.of_forall fun n ↦ ?_)
    dsimp only
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-200 : ℝ)) n, ← Real.rpow_mul zero_le_two, mul_assoc]
  have hlim_U₁₂ : Tendsto (fun n : ℕ ↦ C₁₂ * (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by positivity) (by norm_num)).const_mul C₁₂
    rw [mul_zero] at h0; refine h0.congr' (.of_forall fun n ↦ ?_)
    dsimp only; rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (hlim_U₂.eventually (gt_mem_nhds (by linarith : 0 < c₀ / 8)))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hlim_U₁₂.eventually (gt_mem_nhds (by linarith : 0 < c₀ / 8)))
  let N : ℕ := max 16 (max N₁ N₂)
  refine ⟨c₀ / 32, N, by positivity, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  have hU2_small : C₂ * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-200 * (n : ℝ)) < c₀ / 8 :=
    hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hU12_small : C₁₂ * (2 : ℝ) ^ (-(n : ℝ)) < c₀ / 8 :=
    hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hterm : ∀ j ∈ indexSetN n,
      (c₀ / 4) * (n : ℝ)⁻¹ * (Real.log n) ^ 2 ≤ ‖(rhoZeroSqBesov n).block (j + 1)‖ := by
    intro j hj; let k : ℝ := (1 / 2 : ℝ) * (n : ℝ)⁻¹ * (Real.log n) ^ 2
    have hk_nn : 0 ≤ k := by positivity
    obtain ⟨g₂, hg₂, hg₂_norm⟩ := hU₂ hn16 hj
    obtain ⟨g₁₂, hg₁₂⟩ := exists_paperBlock_schwartz_eq j (capU12 n j)
    obtain ⟨S₁₂, hS₁₂_td, hS₁₂_bd, _⟩ := hU₁₂ hn16 hj g₁₂ hg₁₂.symm
    let w₁₁ : 𝓢(ℝ, ℂ) := -(packetShiftScale n j capPhi2)
    have hlp_eq : (rhoZeroSqBesov n).block (j + 1) =
        ((k : ℝ) : ℂ) • ((w₁₁ + S₁₂).toLp ∞ volume + g₂) := by
      apply lp_eq_of_td_eq
      have hblk := TauCeti.BesovSpace.coe_block (rhoZeroSqBesov n) (j + 1)
      rw [toDistr_rhoZeroSqBesov, ← paperBlock_natCast,
        paperBlock_rhoZeroSqSchwartz_eq hn16 hj] at hblk
      rw [hblk, Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_add,
        Lp.toTemperedDistribution_toLp_eq, show mulSchwartz (envelopeSum n) (envelopeSum n) =
          capU n from rfl, capU_eq_add, capU1_eq_add hj, add_assoc]
      simp only [map_add (SchwartzMap.toTemperedDistributionCLM ℝ ℂ volume), map_add]
      have h11 : paperBlock (j : ℤ) (mulSchwartz (shiftedPhi n j) (shiftedPhi n j) : 𝓢'(ℝ, ℂ)) =
          (w₁₁ : 𝓢'(ℝ, ℂ)) := by simpa [w₁₁, map_neg] using (capU11_block_boldB_ge n j).1
      rw [h11, hS₁₂_td, ← hg₂]; simp [k, add_assoc]
    rw [hlp_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hk_nn]
    have hf_val : 7 * c₀ / 8 ≤ ‖(w₁₁ + S₁₂) ((2 : ℝ) ^ (2 * n + j))‖ := by
      have hw0 : ‖w₁₁ ((2 : ℝ) ^ (2 * n + j))‖ = c₀ := (capU11_block_boldB_ge n j).2.1
      have hs0 : ‖S₁₂ ((2 : ℝ) ^ (2 * n + j))‖ ≤ c₀ / 8 :=
        (hS₁₂_bd _ (center_mem_boldB n j)).trans hU12_small.le
      have htri := norm_sub_norm_le (w₁₁ ((2 : ℝ) ^ (2 * n + j))) (-S₁₂ ((2 : ℝ) ^ (2 * n + j)))
      rw [sub_neg_eq_add, norm_neg] at htri
      change ‖w₁₁ ((2 : ℝ) ^ (2 * n + j))‖ - ‖S₁₂ ((2 : ℝ) ^ (2 * n + j))‖ ≤
        ‖(w₁₁ + S₁₂) ((2 : ℝ) ^ (2 * n + j))‖ at htri; linarith
    have hf_norm : 7 * c₀ / 8 ≤ ‖(w₁₁ + S₁₂).toLp ∞ volume‖ :=
      hf_val.trans (norm_le_norm_toLp_top_of_schwartz (w₁₁ + S₁₂) ((2 : ℝ) ^ (2 * n + j)))
    have hg₂_le : ‖g₂‖ ≤ c₀ / 8 := hg₂_norm.trans hU2_small.le
    have htri_g2 := norm_sub_norm_le ((w₁₁ + S₁₂).toLp ∞ volume) (-g₂)
    rw [sub_neg_eq_add, norm_neg] at htri_g2
    calc (c₀ / 4) * (n : ℝ)⁻¹ * (Real.log n) ^ 2 = k * (c₀ / 2) := by dsimp [k]; ring
      _ ≤ k * ‖(w₁₁ + S₁₂).toLp ∞ volume + g₂‖ := mul_le_mul_of_nonneg_left (by linarith) hk_nn
  rw [besovWindowNorm_zero_order]
  have hsum_ge := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc c₀ / 32 * (Real.log n) ^ 2
      = ((n : ℝ) / 8) * ((c₀ / 4) * (n : ℝ)⁻¹ * (Real.log n) ^ 2) := by
        field_simp [hn_pos.ne']; ring
    _ ≤ ((indexSetN n).card : ℝ) * ((c₀ / 4) * (n : ℝ)⁻¹ * (Real.log n) ^ 2) :=
        mul_le_mul_of_nonneg_right (card_indexSetN_ge_of_le hn16) (by positivity)
    _ ≤ ∑ j ∈ indexSetN n, ‖(rhoZeroSqBesov n).block (j + 1)‖ := hsum_ge

end Papers.arxiv_2204_14151
