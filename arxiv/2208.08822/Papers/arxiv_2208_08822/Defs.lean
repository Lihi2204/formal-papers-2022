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

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev
public import PaperLib.MeasureTheory.Function.MixedLp
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.Wave.HalfWave

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Inversion

/-!
# Core Definitions for the `L^2_t L^\infty_x` Wave Strichartz Counterexample

Defines the core objects from Sections 1–2 of Cristian Gavrus (`arXiv:2208.08822`, 2022) inside
`namespace Papers.«arxiv-2208.08822»`:
* `halfWaveSol`: free half-wave evolution `e^{it|D|} u` on Schwartz functions.
* `HasWaveL2LInftyStrichartz`, `HasRealWaveL2LInftyStrichartz`: homogeneous `L^2_t L^\infty_x`
  wave Strichartz estimate `\eqref{W}` for complex and real Schwartz data.
* `invRpowLaplacianWeighted`, `waveRieszSlice`, `waveDualityIntegral`, `HasDualWaveStrichartz`:
  dual Strichartz operator and estimate `\eqref{StrD}`.
* `contDiff_comp_norm_of_contDiffBump`, `hasCompactSupport_comp_norm_of_contDiffBump`:
  smoothness and compact support of radial bump cutoffs.
* `travelingWaveDatum`: traveling-wave test profile `F(t, x) = f(t) h(x - c t dir)`.
-/

namespace Papers.arxiv_2208_08822

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace SchwartzMap

/-- The free half-wave evolution `e^{it|D|} u` of a Schwartz function
`u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, defined pointwise via the Fourier inversion integral
with symbol `ξ ↦ exp(2πi t ‖ξ‖)`. -/
def halfWaveSol {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝓕⁻ (fun ξ ↦ Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ) x

/-- Definitional unfolding of `halfWaveSol`. -/
theorem halfWaveSol_def {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfWaveSol u t x =
      𝓕⁻ (fun ξ ↦ Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ) x := by
  rfl

/-- The homogeneous `L^2_t L^\infty_x` wave Strichartz estimate `\eqref{W}` with constant `C`:
`0 < C` and `‖e^{it|D|} u‖_{L^2_t L^\infty_x} ≤ C ‖u‖_{\dot{H}^{(n-1)/2}}` for all complex
Schwartz functions `u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`. -/
def HasWaveL2LInftyStrichartz (n : ℕ) (C : ℝ) : Prop :=
  0 < C ∧
    ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      eMixedLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol u p.2 p.1)
          ∞ 2 volume volume ≤
        ENNReal.ofReal (C * Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2))

/-- Definitional unfolding of `HasWaveL2LInftyStrichartz`. -/
theorem hasWaveL2LInftyStrichartz_def (n : ℕ) (C : ℝ) :
    HasWaveL2LInftyStrichartz n C ↔
      0 < C ∧
        ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          eMixedLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol u p.2 p.1)
              ∞ 2 volume volume ≤
            ENNReal.ofReal (C * Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2)) := by
  rfl

/-- The homogeneous `L^2_t L^\infty_x` wave Strichartz estimate restricted to real-valued
Schwartz initial data `u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)`. -/
def HasRealWaveL2LInftyStrichartz (n : ℕ) (C : ℝ) : Prop :=
  0 < C ∧
    ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      let uℂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := u.postcompCLM Complex.ofRealCLM
      eMixedLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol uℂ p.2 p.1)
          ∞ 2 volume volume ≤
        ENNReal.ofReal (C * Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (uℂ.toLp 2))

/-- Definitional unfolding of `HasRealWaveL2LInftyStrichartz`. -/
theorem hasRealWaveL2LInftyStrichartz_def (n : ℕ) (C : ℝ) :
    HasRealWaveL2LInftyStrichartz n C ↔
      0 < C ∧
        ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
          let uℂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := u.postcompCLM Complex.ofRealCLM
          eMixedLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol uℂ p.2 p.1)
              ∞ 2 volume volume ≤
            ENNReal.ofReal (C * Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (uℂ.toLp 2)) := by
  rfl

/-- The frequency-weighted Fourier transform `ξ ↦ (2π ‖ξ‖)^s * 𝓕 g ξ` representing `|D|^s g`
on the Fourier side. -/
def invRpowLaplacianWeighted {n : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * 𝓕 g ξ

/-- Definitional unfolding of `invRpowLaplacianWeighted`. -/
theorem invRpowLaplacianWeighted_def {n : ℕ} (s : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    invRpowLaplacianWeighted s g ξ = (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * 𝓕 g ξ := by
  rfl

/-- The `L²` realization of `|D|^{-(n-1)/2} g` whenever
`ξ ↦ (2π ‖ξ‖)^{-(n-1)/2} * 𝓕 g ξ` belongs to `L²(ℝⁿ)`, and `0` otherwise. -/
def waveRieszSlice (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  @dite _ (MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume)
    (Classical.propDecidable _) (fun h ↦ 𝓕⁻ (h.toLp _)) (fun _ ↦ 0)

/-- Definitional unfolding of `waveRieszSlice`. -/
theorem waveRieszSlice_def (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    waveRieszSlice n g =
      @dite _ (MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume)
        (Classical.propDecidable _) (fun h ↦ 𝓕⁻ (h.toLp _)) (fun _ ↦ 0) := by
  rfl

/-- Unfolding `waveRieszSlice n g` when the weighted Fourier transform lies in `L²`. -/
theorem waveRieszSlice_of_memLp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume) :
    waveRieszSlice n g = 𝓕⁻ (h.toLp _) := by
  rw [waveRieszSlice_def]
  exact dite_eq_left h

/-- Unfolding `waveRieszSlice n g` to `0` when the weighted Fourier transform fails to lie in
`L²`. -/
theorem waveRieszSlice_of_not_memLp {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : ¬ MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume) :
    waveRieszSlice n g = 0 := by
  rw [waveRieszSlice_def]
  exact dite_eq_right h

/-- The dual wave Strichartz integral `∫_{-∞}^{∞} e^{-it|D|} |D|^{-(n-1)/2} F(t) dt` in
`L²(ℝⁿ)`. -/
def waveDualityIntegral (n : ℕ) (F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ∫ t : ℝ, TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n (fun x ↦ F (t, x)))

/-- Definitional unfolding of `waveDualityIntegral`. -/
theorem waveDualityIntegral_def (n : ℕ) (F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ) :
    waveDualityIntegral n F =
      ∫ t : ℝ, TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n (fun x ↦ F (t, x))) := by
  rfl

/-- The dual wave Strichartz estimate `\eqref{StrD}` with constant `C`:
`0 < C` and `‖∫ e^{-it|D|} |D|^{-(n-1)/2} F(t) dt‖_{L^2_x} ≤ C ‖F‖_{L^2_t L^1_x}` for all
`F ∈ L^2_t L^1_x ∩ L^1_t \dot{H}^{-(n-1)/2}_x`. -/
def HasDualWaveStrichartz (n : ℕ) (C : ℝ) : Prop :=
  0 < C ∧
    ∀ F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ,
      MemMixedLp (F ∘ Prod.swap) 1 2 volume volume →
      (∀ᵐ t : ℝ,
        MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x))) 2 volume) →
      Integrable (fun t : ℝ ↦
        (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x)))
          2 volume).toReal) volume →
      ‖waveDualityIntegral n F‖ ≤ C * mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume

/-- Definitional unfolding of `HasDualWaveStrichartz`. -/
theorem hasDualWaveStrichartz_def (n : ℕ) (C : ℝ) :
    HasDualWaveStrichartz n C ↔
      0 < C ∧
        ∀ F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ,
          MemMixedLp (F ∘ Prod.swap) 1 2 volume volume →
          (∀ᵐ t : ℝ,
            MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
              (fun x ↦ F (t, x))) 2 volume) →
          Integrable (fun t : ℝ ↦
            (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x)))
              2 volume).toReal) volume →
          ‖waveDualityIntegral n F‖ ≤ C * mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume := by
  rfl

/-- Composing a radial bump `χ : ContDiffBump (0 : ℝ)` with `ξ ↦ c * ‖ξ‖` is smooth everywhere on
`E` because `χ` is constant `1` on a neighborhood of `0` and `‖·‖` is smooth away from `0`. -/
theorem contDiff_comp_norm_of_contDiffBump {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (χ : ContDiffBump (0 : ℝ)) (c : ℝ) :
    ContDiff ℝ ∞ (fun ξ : E ↦ χ (c * ‖ξ‖)) := by
  refine contDiff_iff_contDiffAt.2 fun ξ ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul]
    exact contDiffAt_const
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · refine contDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
      have hr : (0 : ℝ) < χ.rIn / |c| := div_pos χ.rIn_pos (abs_pos.2 hc)
      filter_upwards [ball_mem_nhds (0 : E) hr] with y hy
      rw [mem_ball_zero_iff] at hy
      refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg y)]
      exact ((mul_lt_mul_of_pos_left hy (abs_pos.2 hc)).trans_eq
        (mul_div_cancel₀ _ (abs_ne_zero.2 hc))).le
    · exact χ.contDiff.contDiffAt.comp ξ
        (contDiffAt_const.mul (contDiffAt_norm ℝ hξ))

/-- Compact support of `ξ ↦ χ (c * ‖ξ‖)` whenever `c ≠ 0` on a finite-dimensional space. -/
theorem hasCompactSupport_comp_norm_of_contDiffBump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (χ : ContDiffBump (0 : ℝ)) {c : ℝ} (hc : c ≠ 0) :
    HasCompactSupport (fun ξ : E ↦ (χ (c * ‖ξ‖) : ℂ)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (χ.rOut / |c|)) fun ξ hξ ↦ ?_
  rw [mem_closedBall_zero_iff, not_le, div_lt_iff₀' (abs_pos.2 hc)] at hξ
  have hge : χ.rOut ≤ dist (c * ‖ξ‖) 0 := by
    rw [_root_.dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg ξ)]
    exact hξ.le
  rw [χ.zero_of_le_dist hge, Complex.ofReal_zero]

/-- The traveling-wave test datum `F(t, x) = f(t) * h(x - (c * t) • dir)` from Section 2. -/
def travelingWaveDatum (n : ℕ) (f : 𝓢(ℝ, ℂ)) (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  f p.1 * h (p.2 - (c * p.1) • dir)

/-- Definitional unfolding of `travelingWaveDatum`. -/
theorem travelingWaveDatum_def (n : ℕ) (f : 𝓢(ℝ, ℂ)) (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    travelingWaveDatum n f h c dir p = f p.1 * h (p.2 - (c * p.1) • dir) := by
  rfl

end

end

end Papers.arxiv_2208_08822
