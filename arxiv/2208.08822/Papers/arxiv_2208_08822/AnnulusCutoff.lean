/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Cristian Gavrus, "A deterministic counterexample for
high dimensional L^2 L^\infty Strichartz estimates for the Wave equation", arXiv:2208.08822
(staged 2022-08-18; version number unavailable offline), https://arxiv.org/abs/2208.08822.
Copyright © 2022 Cristian Gavrus, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode)
and provided without warranties (CC BY 4.0 Section 5). Adapted into a Lean 4 formalization;
this notice does not imply endorsement by the author. -/

public import Papers.arxiv_2208_08822.Defs

import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Smooth Radial Annulus Cutoffs and Frequency-Localized Riesz Preimages

Constructs smooth radial annulus cutoffs, frequency-weighted Riesz symbols, and their Schwartz
Fourier multipliers inside `namespace Papers.«arxiv-2208.08822»`:

* `annulusCutoff`, `contDiff_annulusCutoff`, `hasCompactSupport_annulusCutoff`,
  `annulusCutoff_zero`, `norm_annulusCutoff_sub_one_le`: smooth radial bump annulus cutoffs.
* `annulusRieszSymbol`, `contDiff_annulusRieszSymbol`, `hasCompactSupport_annulusRieszSymbol`:
  smooth compactly supported frequency-weighted Riesz symbols `(2π ‖ξ‖)^s * annulusCutoff`.
* `annulusFreqCut`, `annulusRieszPreimage`, `fourier_annulusFreqCut`,
  `fourier_annulusRieszPreimage`: Schwartz frequency cutoffs and smoothed Riesz preimages.
* `homSobolevNorm_annulusRieszPreimage`: exact `\dot{H}^{(n-1)/2}` norm identity for smoothed
  annulus Riesz preimages.
* `dense_annulusFreqCut`: density of annulus-localized Schwartz functions in `L²(ℝⁿ)` for `1 ≤ n`.
-/

namespace Papers.arxiv_2208_08822

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace SchwartzMap

/-- Smooth radial annulus cutoff `ξ ↦ χ (R⁻¹ * ‖ξ‖) - χ (r⁻¹ * ‖ξ‖)` vanishing near `0` and
outside `closedBall 0 (R * χ.rOut)`. -/
def annulusCutoff {E : Type*} [NormedAddCommGroup E] (χ : ContDiffBump (0 : ℝ))
    (r R : ℝ) (ξ : E) : ℂ :=
  ((χ (R⁻¹ * ‖ξ‖) - χ (r⁻¹ * ‖ξ‖) : ℝ) : ℂ)

/-- Definitional unfolding of `annulusCutoff`. -/
theorem annulusCutoff_def {E : Type*} [NormedAddCommGroup E] (χ : ContDiffBump (0 : ℝ))
    (r R : ℝ) (ξ : E) :
    annulusCutoff χ r R ξ = ((χ (R⁻¹ * ‖ξ‖) - χ (r⁻¹ * ‖ξ‖) : ℝ) : ℂ) := by
  rfl

/-- Smoothness of `annulusCutoff χ r R` everywhere on an inner product space. -/
theorem contDiff_annulusCutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : ContDiffBump (0 : ℝ)) (r R : ℝ) :
    ContDiff ℝ ∞ (annulusCutoff χ r R : E → ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_comp_norm_of_contDiffBump χ R⁻¹).sub (contDiff_comp_norm_of_contDiffBump χ r⁻¹))

/-- Compact support of `annulusCutoff χ r R` when `r ≠ 0` and `R ≠ 0` in finite dimension. -/
theorem hasCompactSupport_annulusCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (χ : ContDiffBump (0 : ℝ)) {r R : ℝ} (hr : r ≠ 0) (hR : R ≠ 0) :
    HasCompactSupport (annulusCutoff χ r R : E → ℂ) := by
  have h1 : HasCompactSupport (fun ξ : E ↦ χ (R⁻¹ * ‖ξ‖)) := by
    have hC := hasCompactSupport_comp_norm_of_contDiffBump (E := E) χ (inv_ne_zero hR)
    simpa [Function.comp_def] using hC.comp_left (g := Complex.re) Complex.zero_re
  have h2 : HasCompactSupport (fun ξ : E ↦ χ (r⁻¹ * ‖ξ‖)) := by
    have hC := hasCompactSupport_comp_norm_of_contDiffBump (E := E) χ (inv_ne_zero hr)
    simpa [Function.comp_def] using hC.comp_left (g := Complex.re) Complex.zero_re
  exact (h1.sub h2).comp_left Complex.ofReal_zero

private lemma annulusCutoff_eq_zero_of_norm_lt {E : Type*} [NormedAddCommGroup E]
    (χ : ContDiffBump (0 : ℝ)) {r R : ℝ} (hr : 0 < r) (hrR : r < R) {ξ : E}
    (hξ : ‖ξ‖ < r * χ.rIn) :
    annulusCutoff χ r R ξ = 0 := by
  have hrIn : 0 < χ.rIn := χ.rIn_pos
  have hR : 0 < R := hr.trans hrR
  have h_r : r⁻¹ * ‖ξ‖ < χ.rIn := by
    calc r⁻¹ * ‖ξ‖ < r⁻¹ * (r * χ.rIn) := mul_lt_mul_of_pos_left hξ (inv_pos.2 hr)
      _ = χ.rIn := by field_simp
  have h_R : R⁻¹ * ‖ξ‖ < χ.rIn := by
    have hle : R⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hR hr).2 hrR.le
    calc R⁻¹ * ‖ξ‖ ≤ r⁻¹ * ‖ξ‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg ξ)
      _ < χ.rIn := h_r
  have h1 : χ (R⁻¹ * ‖ξ‖) = 1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      rw [Real.norm_of_nonneg (by positivity)]; exact h_R.le))
  have h2 : χ (r⁻¹ * ‖ξ‖) = 1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
      rw [Real.norm_of_nonneg (by positivity)]; exact h_r.le))
  simp [annulusCutoff, h1, h2]

/-- Vanishing of `annulusCutoff χ r R` at the origin. -/
@[simp]
theorem annulusCutoff_zero {E : Type*} [NormedAddCommGroup E]
    (χ : ContDiffBump (0 : ℝ)) (r R : ℝ) :
    annulusCutoff χ r R (0 : E) = 0 := by
  simp [annulusCutoff]

/-- Pointwise bound `‖annulusCutoff χ r R ξ - 1‖ ≤ 2` for radial bump cutoffs. -/
theorem norm_annulusCutoff_sub_one_le {E : Type*} [NormedAddCommGroup E]
    (χ : ContDiffBump (0 : ℝ)) (r R : ℝ) (ξ : E) :
    ‖annulusCutoff χ r R ξ - 1‖ ≤ 2 := by
  rw [annulusCutoff, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 := χ.nonneg (x := R⁻¹ * ‖ξ‖)
  have h2 := χ.le_one (x := R⁻¹ * ‖ξ‖)
  have h3 := χ.nonneg (x := r⁻¹ * ‖ξ‖)
  have h4 := χ.le_one (x := r⁻¹ * ‖ξ‖)
  rw [abs_le]
  constructor <;> linarith

/-- The smooth compactly supported radial annulus symbol with frequency weight `(2π ‖ξ‖)^s`. -/
def annulusRieszSymbol {E : Type*} [NormedAddCommGroup E] (s : ℝ)
    (χ : ContDiffBump (0 : ℝ)) (r R : ℝ) (ξ : E) : ℂ :=
  (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * annulusCutoff χ r R ξ

/-- Definitional unfolding of `annulusRieszSymbol`. -/
theorem annulusRieszSymbol_def {E : Type*} [NormedAddCommGroup E] (s : ℝ)
    (χ : ContDiffBump (0 : ℝ)) (r R : ℝ) (ξ : E) :
    annulusRieszSymbol s χ r R ξ =
      (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * annulusCutoff χ r R ξ := by
  rfl

/-- Smoothness of `annulusRieszSymbol s χ r R` everywhere on `E` when `0 < r < R`. -/
theorem contDiff_annulusRieszSymbol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ContDiff ℝ ∞ (annulusRieszSymbol s χ r R : E → ℂ) := by
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  by_cases hξ : ‖ξ‖ < r * χ.rIn
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hξ] with y hy
    rw [annulusRieszSymbol, annulusCutoff_eq_zero_of_norm_lt χ hr hrR hy, mul_zero]
  · have hξ_ne : ξ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hξ
      exact hξ (mul_pos hr χ.rIn_pos)
    have hpow : ContDiffAt ℝ ∞ (fun y : E ↦ (2 * Real.pi * ‖y‖) ^ s) ξ :=
      ((contDiffAt_const (c := 2 * Real.pi)).mul (contDiffAt_norm ℝ hξ_ne)).rpow_const_of_ne
        (by positivity)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ hpow).mul
      ((contDiff_annulusCutoff χ r R).contDiffAt)

/-- Compact support of `annulusRieszSymbol s χ r R` when `0 < r < R`. -/
theorem hasCompactSupport_annulusRieszSymbol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (s : ℝ) (χ : ContDiffBump (0 : ℝ))
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    HasCompactSupport (annulusRieszSymbol s χ r R : E → ℂ) :=
  (hasCompactSupport_annulusCutoff χ hr.ne' (hr.trans hrR).ne').mul_left

/-- The frequency-localized Schwartz function `φ_{r, R} := 𝓕⁻ (annulusCutoff χ r R · 𝓕 φ)`. -/
def annulusFreqCut (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (annulusCutoff χ r R) φ

/-- Definitional unfolding of `annulusFreqCut`. -/
theorem annulusFreqCut_def (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    annulusFreqCut n χ r R φ = SchwartzMap.fourierMultiplierCLM ℂ (annulusCutoff χ r R) φ := by
  rfl

/-- The Schwartz preimage `u_{r, R} := 𝓕⁻ (annulusRieszSymbol (-((n-1)/2)) χ r R · 𝓕 φ)` whose
`\dot{H}^{(n-1)/2}` norm equals the `L²` norm of `annulusFreqCut n χ r R φ`. -/
def annulusRieszPreimage (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (annulusRieszSymbol (-(((n : ℝ) - 1) / 2)) χ r R) φ

/-- Definitional unfolding of `annulusRieszPreimage`. -/
theorem annulusRieszPreimage_def (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    annulusRieszPreimage n χ r R φ =
      SchwartzMap.fourierMultiplierCLM ℂ (annulusRieszSymbol (-(((n : ℝ) - 1) / 2)) χ r R) φ := by
  rfl

/-- Fourier transform of the annulus-localized Schwartz function `annulusFreqCut n χ r R φ`. -/
@[simp]
theorem fourier_annulusFreqCut (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (annulusFreqCut n χ r R φ) ξ = annulusCutoff χ r R ξ * 𝓕 φ ξ := by
  have htemp : Function.HasTemperateGrowth
      (annulusCutoff χ r R : EuclideanSpace ℝ (Fin n) → ℂ) :=
    (hasCompactSupport_annulusCutoff χ hr.ne' (hr.trans hrR).ne').hasTemperateGrowth
      (contDiff_annulusCutoff χ r R)
  rw [annulusFreqCut, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply htemp]
  rfl

/-- Fourier transform of the smoothed annulus Riesz preimage `annulusRieszPreimage n χ r R φ`. -/
@[simp]
theorem fourier_annulusRieszPreimage (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (annulusRieszPreimage n χ r R φ) ξ =
      (((2 * Real.pi * ‖ξ‖) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
        annulusCutoff χ r R ξ * 𝓕 φ ξ := by
  have htemp : Function.HasTemperateGrowth
      (annulusRieszSymbol (-(((n : ℝ) - 1) / 2)) χ r R : EuclideanSpace ℝ (Fin n) → ℂ) :=
    (hasCompactSupport_annulusRieszSymbol (-(((n : ℝ) - 1) / 2)) χ r R hr hrR).hasTemperateGrowth
      (contDiff_annulusRieszSymbol _ χ r R hr hrR)
  rw [annulusRieszPreimage, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply htemp]
  change ((((2 * Real.pi * ‖ξ‖) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
      annulusCutoff χ r R ξ) * 𝓕 φ ξ = _
  ring

/-- The homogeneous `\dot{H}^{(n-1)/2}` norm of the smoothed annulus Riesz preimage
`annulusRieszPreimage n χ r R φ` equals the `L²` norm of the frequency cutoff
`annulusFreqCut n χ r R φ` whenever `0 < r < R`. -/
theorem homSobolevNorm_annulusRieszPreimage (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (r R : ℝ)
    (hr : 0 < r) (hrR : r < R) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Lp.homSobolevNorm (((n : ℝ) - 1) / 2) ((annulusRieszPreimage n χ r R φ).toLp 2 volume) =
      ‖(annulusFreqCut n χ r R φ).toLp 2 volume‖ := by
  rw [Lp.homSobolevNorm_def, ← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.toLp_fourier_eq, SchwartzMap.norm_toLp]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards
    [(𝓕 (annulusRieszPreimage n χ r R φ) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).coeFn_toLp 2 volume]
    with ξ hξ
  rw [hξ, fourier_annulusRieszPreimage n χ r R hr hrR, fourier_annulusFreqCut n χ r R hr hrR]
  by_cases h0 : ξ = 0
  · subst h0
    simp
  · have hpos : 0 < 2 * Real.pi * ‖ξ‖ := mul_pos (by positivity) (norm_pos_iff.2 h0)
    have hpow : (2 * Real.pi * ‖ξ‖) ^ (((n : ℝ) - 1) / 2) *
        (2 * Real.pi * ‖ξ‖) ^ (-(((n : ℝ) - 1) / 2)) = 1 := by
      rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
    rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, hpow,
      Complex.ofReal_one, one_mul]

private lemma tendsto_annulusFreqCut {n : ℕ} (hn : 1 ≤ n) (χ : ContDiffBump (0 : ℝ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Tendsto (fun k : ℕ ↦ (annulusFreqCut n χ ((k : ℝ) + 1)⁻¹ ((k : ℝ) + 2) φ).toLp 2 volume)
      atTop (𝓝 (φ.toLp 2 volume)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let r (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let R (k : ℕ) : ℝ := (k : ℝ) + 2
  have hr_pos (k : ℕ) : 0 < r k := by positivity
  have hrR (k : ℕ) : r k < R k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv : r k ≤ 1 := inv_le_one_of_one_le₀ hk1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq (k : ℕ) :
      ‖(annulusFreqCut n χ (r k) (R k) φ).toLp 2 volume - φ.toLp 2 volume‖ ^ 2 =
        ∫ ξ : E, ‖(annulusCutoff χ (r k) (R k) ξ - 1) * 𝓕 φ ξ‖ ^ 2 := by
    have hsub : (annulusFreqCut n χ (r k) (R k) φ).toLp 2 volume - φ.toLp 2 volume =
        (annulusFreqCut n χ (r k) (R k) φ - φ).toLp 2 volume := by
      rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℝ) (F := ℂ),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ) (F := ℂ), ← map_sub, SchwartzMap.toLpCLM_apply]
    rw [hsub, ← Lp.norm_fourier_eq, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    have hmul : annulusCutoff χ (r k) (R k) ξ * 𝓕 φ ξ - 𝓕 φ ξ =
        (annulusCutoff χ (r k) (R k) ξ - 1) * 𝓕 φ ξ := by ring
    rw [fourier_annulusFreqCut n χ (r k) (R k) (hr_pos k) (hrR k), hmul, norm_mul]
  have hdim : 0 < Module.finrank ℝ E := by simp [E]; omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  have hae_ne : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  have hlim : ∀ᵐ ξ : E ∂volume,
      Tendsto (fun k : ℕ ↦ ‖(annulusCutoff χ (r k) (R k) ξ - 1) * 𝓕 φ ξ‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hae_ne] with ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hR_tend : Tendsto (fun k : ℕ ↦ (R k)⁻¹ * ‖ξ‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (R k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h1.mul_const ‖ξ‖
    have hr_tend : Tendsto (fun k : ℕ ↦ (r k)⁻¹ * ‖ξ‖) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : (fun k : ℕ ↦ (r k)⁻¹ * ‖ξ‖) = fun k : ℕ ↦ ((k : ℝ) + 1) * ‖ξ‖ := by
        ext k; simp [r]
      rw [h2]
      exact h1.atTop_mul_const hξ_pos
    have h_ev1 : ∀ᶠ k : ℕ in atTop, χ ((R k)⁻¹ * ‖ξ‖) = 1 := by
      filter_upwards [hR_tend (Metric.ball_mem_nhds 0 χ.rIn_pos)] with k hk
      exact χ.one_of_mem_closedBall (ball_subset_closedBall hk)
    have h_ev0 : ∀ᶠ k : ℕ in atTop, χ ((r k)⁻¹ * ‖ξ‖) = 0 := by
      filter_upwards [hr_tend.eventually_ge_atTop χ.rOut] with k hk
      refine χ.zero_of_le_dist ?_
      rw [_root_.dist_zero_right, Real.norm_of_nonneg (by positivity)]
      exact hk
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [h_ev1, h_ev0] with k h1 h0
    simp [annulusCutoff, h1, h0]
  have hint_sq : Integrable (fun ξ : E ↦ 4 * ‖𝓕 φ ξ‖ ^ 2) volume :=
    ((𝓕 φ).memLp 2 volume).integrable_norm_pow two_ne_zero |>.const_mul 4
  have hmeas (k : ℕ) :
      AEStronglyMeasurable (fun ξ : E ↦ ‖(annulusCutoff χ (r k) (R k) ξ - 1) * 𝓕 φ ξ‖ ^ 2)
        volume := by
    refine (((((contDiff_annulusCutoff χ (r k) (R k)).continuous.sub continuous_const).mul
      (𝓕 φ).continuous).norm).pow 2).aestronglyMeasurable
  have hbound (k : ℕ) : ∀ᵐ ξ : E ∂volume,
      ‖‖(annulusCutoff χ (r k) (R k) ξ - 1) * 𝓕 φ ξ‖ ^ 2‖ ≤ 4 * ‖𝓕 φ ξ‖ ^ 2 := by
    refine ae_of_all _ fun ξ ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hle := norm_annulusCutoff_sub_one_le χ (r k) (R k) ξ
    calc ‖annulusCutoff χ (r k) (R k) ξ - 1‖ ^ 2 * ‖𝓕 φ ξ‖ ^ 2
        ≤ 2 ^ 2 * ‖𝓕 φ ξ‖ ^ 2 := by gcongr
      _ = 4 * ‖𝓕 φ ξ‖ ^ 2 := by norm_num
  have htend_sq := tendsto_integral_of_dominated_convergence (fun ξ ↦ 4 * ‖𝓕 φ ξ‖ ^ 2)
    hmeas hint_sq hbound hlim
  simp only [integral_zero] at htend_sq
  have htend_norm_sq : Tendsto (fun k : ℕ ↦
      ‖(annulusFreqCut n χ (r k) (R k) φ).toLp 2 volume - φ.toLp 2 volume‖ ^ 2) atTop (𝓝 0) :=
    htend_sq.congr fun k ↦ (hnorm_sq k).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_norm_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Density of smooth radial annulus-localized Schwartz functions in `L²(ℝⁿ)` for `1 ≤ n`. -/
theorem dense_annulusFreqCut {n : ℕ} (hn : 1 ≤ n) (χ : ContDiffBump (0 : ℝ)) :
    Dense { ψ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) |
      ∃ (r R : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
        0 < r ∧ r < R ∧ ψ = (annulusFreqCut n χ r R φ).toLp 2 volume } := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (Lp ℂ 2 (volume : Measure E)) :=
    { ψ | ∃ (r R : ℝ) (φ : 𝓢(E, ℂ)),
        0 < r ∧ r < R ∧ ψ = (annulusFreqCut n χ r R φ).toLp 2 volume }
  have hS_schwartz : ∀ φ : 𝓢(E, ℂ), φ.toLp 2 volume ∈ closure S := by
    intro φ
    refine mem_closure_of_tendsto (tendsto_annulusFreqCut hn χ φ)
      (Eventually.of_forall fun k ↦ ?_)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨((k : ℝ) + 1)⁻¹, (k : ℝ) + 2, φ, by positivity, ?_, rfl⟩
    calc ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
      _ < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [dense_iff_closure_eq, eq_univ_iff_forall]
  intro y
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := (2 : ℝ≥0∞))
      (μ := (volume : Measure E)) ENNReal.ofNat_ne_top
  have hy : y ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E))) :=
    hd.closure_eq.symm ▸ mem_univ y
  refine closure_minimal ?_ isClosed_closure hy
  rintro _ ⟨φ, rfl⟩
  exact hS_schwartz φ

end

end

end Papers.arxiv_2208_08822
