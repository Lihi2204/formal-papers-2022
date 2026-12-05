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

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2208_08822.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Traveling-Wave Test Family for the Dual Wave Strichartz Estimate

This module establishes the mixed-norm, Riesz-slice integrability, Bochner integrability, and
Fourier evaluation properties of the traveling-wave profile
`travelingWaveDatum n f h c dir (t, x) = f t * h (x - (c * t) • dir)` from Section 2 of
Cristian Gavrus, *A deterministic counterexample for high dimensional $L^2 L^\infty$ Strichartz
estimates for the Wave equation* (`arXiv:2208.08822`, staged 2022-08-18; version number unavailable
offline), inside `namespace Papers.«arxiv-2208.08822»`:

* `memMixedLp_travelingWaveDatum`, `mixedLpNorm_travelingWaveDatum`: `L^2_t L^1_x` membership
  and exact norm factorization `‖h‖_{L^1} ‖f‖_{L^2}` independent of `c` and `dir`.
* `memLp_invRpow_travelingWaveDatum_slice`, `integrable_invRpow_norm_travelingWaveDatum`:
  fixed-time `\dot{H}^{-(n-1)/2}` slice membership and `L^1_t` Bochner integrability of the
  slice norms.
* `fourier_waveDualityIntegral_travelingWaveDatum`: Fourier-side evaluation of
  `waveDualityIntegral n (travelingWaveDatum n f h c dir)`.
-/

namespace Papers.arxiv_2208_08822

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real RealInnerProductSpace SchwartzMap

private lemma continuous_travelingWaveDatum (n : ℕ) (f : 𝓢(ℝ, ℂ))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) :
    Continuous (travelingWaveDatum n f h c dir) := by
  have heq : travelingWaveDatum n f h c dir =
      fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f p.1 * h (p.2 - (c * p.1) • dir) :=
    funext (travelingWaveDatum_def n f h c dir)
  rw [heq]
  exact (f.continuous.comp continuous_fst).mul
    (h.continuous.comp (continuous_snd.sub ((continuous_const.mul continuous_fst).smul
      continuous_const)))

private lemma fourier_comp_sub_right {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℂ)
    (v₀ ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ h (x - v₀)) ξ = (𝐞 (-⟪v₀, ξ⟫) : ℂ) * 𝓕 h ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪x, ξ⟫) • h (x - v₀)) =
      fun x ↦ ((fun y : EuclideanSpace ℝ (Fin n) ↦ (𝐞 (-⟪v₀, ξ⟫) : ℂ) * (𝐞 (-⟪y, ξ⟫) • h y))
        (x - v₀)) := by
    ext x
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← mul_assoc, Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_add]
    congr 2
    rw [inner_sub_left]
    push_cast
    ring
  rw [hfn]
  exact integral_sub_right_eq_self
    (fun y : EuclideanSpace ℝ (Fin n) ↦ (𝐞 (-⟪v₀, ξ⟫) : ℂ) * (𝐞 (-⟪y, ξ⟫) • h y)) v₀

private lemma fourier_travelingWaveDatum_slice {n : ℕ} (f : 𝓢(ℝ, ℂ))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c : ℝ) (dir : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x ↦ travelingWaveDatum n f h c dir (t, x)) ξ =
      f t * (𝐞 (-⟪(c * t) • dir, ξ⟫) : ℂ) * 𝓕 h ξ := by
  have heq : (fun x ↦ travelingWaveDatum n f h c dir (t, x)) =
      fun x ↦ f t * h (x - (c * t) • dir) :=
    funext fun x ↦ travelingWaveDatum_def n f h c dir (t, x)
  have hcongr : ∫ x, 𝐞 (-⟪x, ξ⟫) • (f t * h (x - (c * t) • dir)) =
      ∫ x, f t * (𝐞 (-⟪x, ξ⟫) • h (x - (c * t) • dir)) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [Circle.smul_def, smul_eq_mul]
      ring)
  rw [heq, Real.fourier_eq, hcongr, integral_const_mul, ← Real.fourier_eq,
    fourier_comp_sub_right, ← SchwartzMap.fourier_coe, mul_assoc]

private lemma eLpNorm_travelingWaveDatum_slice {n : ℕ} (f : 𝓢(ℝ, ℂ))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ travelingWaveDatum n f h c dir (t, x)) 1 volume =
      ‖f t‖ₑ * eLpNorm (⇑h) 1 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have heq : (fun x : E ↦ travelingWaveDatum n f h c dir (t, x)) =
      f t • fun x : E ↦ h (x - (c * t) • dir) :=
    funext fun x ↦ travelingWaveDatum_def n f h c dir (t, x)
  have hmeas_shift : AEStronglyMeasurable (fun x : E ↦ h (x - (c * t) • dir)) volume :=
    (h.continuous.comp (continuous_sub_right ((c * t) • dir))).aestronglyMeasurable
  rw [heq, eLpNorm_const_smul]
  congr 1
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas_shift,
    eLpNorm_one_eq_lintegral_eNorm h.continuous.aestronglyMeasurable]
  exact lintegral_sub_right_eq_self (μ := volume) (fun y : E ↦ ‖h y‖ₑ) ((c * t) • dir)

private lemma eMixedLpNorm_travelingWaveDatum (n : ℕ) (f : 𝓢(ℝ, ℂ))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) :
    eMixedLpNorm (travelingWaveDatum n f h c dir ∘ Prod.swap) 1 2 volume volume =
      eLpNorm (⇑f) 2 volume * eLpNorm (⇑h) 1 volume := by
  rw [eMixedLpNorm_swap]
  simp_rw [eLpNorm_travelingWaveDatum_slice, mul_comm _ (eLpNorm (⇑h) 1 volume)]
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ ‖f t‖ₑ) volume :=
    f.continuous.aestronglyMeasurable.eNorm.aestronglyMeasurable
  rw [eLpNorm_const_mul_ennreal hf_meas, eLpNorm_eNorm _ f.continuous.aestronglyMeasurable,
    mul_comm]

/-- For Schwartz profiles `f` and `h`, the traveling-wave datum
`(x, t) ↦ f t * h (x - (c * t) • dir)` belongs to `L^2_t L^1_x`. -/
theorem memMixedLp_travelingWaveDatum (n : ℕ) (f : 𝓢(ℝ, ℂ))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) :
    MemMixedLp (travelingWaveDatum n f h c dir ∘ Prod.swap) 1 2 volume volume := by
  have hmeas : AEStronglyMeasurable (travelingWaveDatum n f h c dir ∘ Prod.swap)
      (volume.prod volume) :=
    ((continuous_travelingWaveDatum n f h c dir).comp continuous_swap).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [eMixedLpNorm_travelingWaveDatum]
  exact ENNReal.mul_lt_top (f.memLp 2 volume).eLpNorm_lt_top (h.memLp 1 volume).eLpNorm_lt_top

/-- Exact `L^2_t L^1_x` norm factorization for `travelingWaveDatum`:
`‖F‖_{L^2_t L^1_x} = ‖h‖_{L^1_x} * ‖f‖_{L^2_t}`, independent of `c` and `dir`. -/
theorem mixedLpNorm_travelingWaveDatum (n : ℕ) (f : 𝓢(ℝ, ℂ))
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) :
    mixedLpNorm (travelingWaveDatum n f h c dir ∘ Prod.swap) 1 2 volume volume =
      ‖h.toLp 1 volume‖ * ‖f.toLp 2 volume‖ := by
  rw [mixedLpNorm_def, eMixedLpNorm_travelingWaveDatum, ENNReal.toReal_mul,
    SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, mul_comm]

/-- Fixed-time Riesz-slice integrability: if `h ∈ \dot{H}^{-(n-1)/2}`, then for every `t : ℝ`,
the time slice `x ↦ travelingWaveDatum n f h c dir (t, x)` lies in `\dot{H}^{-(n-1)/2}`. -/
theorem memLp_invRpow_travelingWaveDatum_slice {n : ℕ} (f : 𝓢(ℝ, ℂ))
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hh : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume)
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
      (fun x ↦ travelingWaveDatum n f h c dir (t, x))) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hcont : Continuous (fun ξ : E ↦ f t * (𝐞 (-⟪(c * t) • dir, ξ⟫) : ℂ)) :=
    continuous_const.mul (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id).neg))
  have heq : invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
        (fun x ↦ travelingWaveDatum n f h c dir (t, x)) =
      fun ξ ↦ (f t * (𝐞 (-⟪(c * t) • dir, ξ⟫) : ℂ)) *
        invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ := by
    ext ξ
    rw [invRpowLaplacianWeighted_def, fourier_travelingWaveDatum_slice,
      invRpowLaplacianWeighted_def, SchwartzMap.fourier_coe]
    ring
  rw [heq]
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ (f t * (𝐞 (-⟪(c * t) • dir, ξ⟫) : ℂ)) *
      invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ) volume :=
    hcont.aestronglyMeasurable.mul hh.aestronglyMeasurable
  refine (hh.const_mul (f t)).mono hmeas (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_mul]

/-- Bochner integrability in time of the `\dot{H}^{-(n-1)/2}_x` slice norm of
`travelingWaveDatum n f h c dir`. -/
theorem integrable_invRpow_norm_travelingWaveDatum {n : ℕ} (f : 𝓢(ℝ, ℂ))
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hh : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume)
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun t : ℝ ↦
      (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
        (fun x ↦ travelingWaveDatum n f h c dir (t, x))) 2 volume).toReal) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have heq_eLp (t : ℝ) :
      eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
          (fun x ↦ travelingWaveDatum n f h c dir (t, x))) 2 volume =
        ‖f t‖ₑ * eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume := by
    have hsm : MemLp (fun ξ : E ↦
        f t * invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ) 2 volume :=
      hh.const_mul (f t)
    have heLp1 :
        eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
            (fun x ↦ travelingWaveDatum n f h c dir (t, x))) 2 volume =
          eLpNorm (fun ξ : E ↦
            f t * invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ) 2 volume := by
      refine eLpNorm_congr_eNorm_ae
        (memLp_invRpow_travelingWaveDatum_slice f hh c dir t).aestronglyMeasurable
        hsm.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
      rw [invRpowLaplacianWeighted_def, fourier_travelingWaveDatum_slice,
        invRpowLaplacianWeighted_def, SchwartzMap.fourier_coe]
      have halg : (((2 * Real.pi * ‖ξ‖) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) *
            (f t * (𝐞 (-⟪(c * t) • dir, ξ⟫) : ℂ) * 𝓕 (⇑h) ξ) =
          (𝐞 (-⟪(c * t) • dir, ξ⟫) : ℂ) *
            (f t * ((((2 * Real.pi * ‖ξ‖) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) * 𝓕 (⇑h) ξ)) := by
        ring
      rw [halg, eNorm_mul, Circle.eNorm_coe, one_mul]
    rw [heLp1, show (fun ξ : E ↦ f t * invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ) =
      f t • invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h from rfl, eLpNorm_const_smul]
  have heq_real : (fun t : ℝ ↦
        (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
          (fun x ↦ travelingWaveDatum n f h c dir (t, x))) 2 volume).toReal) =
      fun t : ℝ ↦ ‖f t‖ *
        (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume).toReal := by
    ext t
    rw [heq_eLp t, ENNReal.toReal_mul, toReal_eNorm]
  rw [heq_real]
  exact f.integrable.norm.mul_const _

private def travelingPhase {n : ℕ} (c : ℝ) (dir : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (𝐞 (-(t * (‖ξ‖ + c * ⟪dir, ξ⟫))) : ℂ)

private lemma continuous_travelingPhase_space {n : ℕ} (c : ℝ) (dir : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    Continuous (fun ξ ↦ travelingPhase c dir t ξ) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.mul
    (continuous_norm.add (continuous_const.mul (continuous_const.inner continuous_id)))).neg)

private lemma continuous_travelingPhase_time {n : ℕ} (c : ℝ)
    (dir ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun t : ℝ ↦ travelingPhase c dir t ξ) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_id.mul continuous_const).neg)

private lemma continuous_travelingPhase_prod {n : ℕ} (c : ℝ)
    (dir : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ travelingPhase c dir p.1 p.2) := by
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖) :=
    continuous_norm.comp continuous_snd
  have h2 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ c * ⟪dir, p.2⟫) :=
    continuous_const.mul (continuous_const.inner continuous_snd)
  have h3 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      -(p.1 * (‖p.2‖ + c * ⟪dir, p.2⟫))) :=
    (continuous_fst.mul (h1.add h2)).neg
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp h3)

private lemma coeFn_fourier_halfWave_travelingWave {n : ℕ} (f : 𝓢(ℝ, ℂ))
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hh : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume)
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ⇑(𝓕 (TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n
        (fun x ↦ travelingWaveDatum n f h c dir (t, x)))) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun ξ ↦ f t * travelingPhase c dir t ξ *
        invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ := by
  let F := travelingWaveDatum n f h c dir
  filter_upwards
    [TauCeti.coeFn_fourier_halfWavePropagator (F := ℂ) (-t) (waveRieszSlice n (fun x ↦ F (t, x))),
      fourier_waveRieszSlice (memLp_invRpow_travelingWaveDatum_slice f hh c dir t)] with ξ h1 h2
  rw [h1, smul_eq_mul, h2, invRpowLaplacianWeighted_def, fourier_travelingWaveDatum_slice,
    SchwartzMap.fourier_coe]
  have hph : Complex.exp (((2 * Real.pi * (-t) * ‖ξ‖ : ℝ) : ℂ) * Complex.I) *
        (𝐞 (-⟪(c * t) • dir, ξ⟫) : ℂ) = travelingPhase c dir t ξ := by
    rw [travelingPhase, real_inner_smul_left, Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [invRpowLaplacianWeighted_def, ← hph]
  ring

private lemma integrable_halfWave_travelingWaveDatum {n : ℕ} (f : 𝓢(ℝ, ℂ))
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hh : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume)
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun t : ℝ ↦ TauCeti.halfWavePropagator ℂ (-t)
      (waveRieszSlice n (fun x ↦ travelingWaveDatum n f h c dir (t, x)))) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let G : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun t ↦ TauCeti.halfWavePropagator ℂ (-t)
      (waveRieszSlice n (fun x ↦ travelingWaveDatum n f h c dir (t, x)))
  let ψ₀ : E → ℂ := invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h
  let g : ℝ → E → ℂ := fun t ξ ↦ f t * travelingPhase c dir t ξ * ψ₀ ξ
  have hg_mem (t : ℝ) : MemLp (g t) 2 (volume : Measure E) := by
    have hmeas : AEStronglyMeasurable (g t) volume :=
      ((continuous_const.mul (continuous_travelingPhase_space c dir t)).aestronglyMeasurable).mul
        hh.aestronglyMeasurable
    refine (hh.const_mul (f t)).mono hmeas (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [g, travelingPhase]
    rw [norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_mul]
  have hFG_cont : Continuous (fun t : ℝ ↦ (𝓕 (G t) : Lp ℂ 2 (volume : Measure E))) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq (s : ℝ) :
        ‖(𝓕 (G s) : Lp ℂ 2 (volume : Measure E)) - 𝓕 (G t)‖ ^ 2 =
          ∫ ξ : E, ‖g s ξ - g t ξ‖ ^ 2 := by
      have hae : ⇑((𝓕 (G s) : Lp ℂ 2 (volume : Measure E)) - 𝓕 (G t)) =ᵐ[volume]
          fun ξ ↦ g s ξ - g t ξ := by
        filter_upwards [Lp.coeFn_sub (𝓕 (G s) : Lp ℂ 2 (volume : Measure E)) (𝓕 (G t)),
          coeFn_fourier_halfWave_travelingWave f hh c dir s,
          coeFn_fourier_halfWave_travelingWave f hh c dir t] with ξ h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hmem_sub : MemLp (fun ξ ↦ g s ξ - g t ξ) 2 (volume : Measure E) :=
        (hg_mem s).sub (hg_mem t)
      rw [Lp.norm_def, eLpNorm_congr_ae hae,
        hmem_sub.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
      simp only [ENNReal.toReal_ofNat]
      have hnn : 0 ≤ ∫ ξ : E, ‖g s ξ - g t ξ‖ ^ (2 : ℝ) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn]
      norm_num
    obtain ⟨Cf, _, hCf⟩ := f.decay 0 0
    have hf_bd (τ : ℝ) : ‖f τ‖ ≤ Cf := by simpa using hCf τ
    have hint_bd : Integrable (fun ξ : E ↦ (2 * Cf) ^ 2 * ‖ψ₀ ξ‖ ^ 2) volume :=
      (hh.integrable_norm_pow two_ne_zero).const_mul _
    have hmeas_diff (s : ℝ) :
        AEStronglyMeasurable (fun ξ : E ↦ ‖g s ξ - g t ξ‖ ^ 2) volume :=
      ((continuous_pow 2).comp_aestronglyMeasurable
        (((hg_mem s).sub (hg_mem t)).aestronglyMeasurable.norm))
    have hbound (s : ℝ) : ∀ᵐ ξ : E ∂volume,
        ‖‖g s ξ - g t ξ‖ ^ 2‖ ≤ (2 * Cf) ^ 2 * ‖ψ₀ ξ‖ ^ 2 := by
      refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hg_bd (τ : ℝ) : ‖g τ ξ‖ ≤ Cf * ‖ψ₀ ξ‖ := by
        dsimp only [g, travelingPhase]
        rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
        exact mul_le_mul_of_nonneg_right (hf_bd τ) (norm_nonneg _)
      have htri : ‖g s ξ - g t ξ‖ ≤ 2 * Cf * ‖ψ₀ ξ‖ := by
        calc ‖g s ξ - g t ξ‖ ≤ ‖g s ξ‖ + ‖g t ξ‖ := norm_sub_le _ _
          _ ≤ Cf * ‖ψ₀ ξ‖ + Cf * ‖ψ₀ ξ‖ := add_le_add (hg_bd s) (hg_bd t)
          _ = 2 * Cf * ‖ψ₀ ξ‖ := by ring
      calc ‖g s ξ - g t ξ‖ ^ 2 ≤ (2 * Cf * ‖ψ₀ ξ‖) ^ 2 := by gcongr
        _ = (2 * Cf) ^ 2 * ‖ψ₀ ξ‖ ^ 2 := by ring
    have hlim : ∀ᵐ ξ : E ∂volume,
        Tendsto (fun s : ℝ ↦ ‖g s ξ - g t ξ‖ ^ 2) (𝓝 t) (𝓝 0) := by
      refine ae_of_all _ fun ξ ↦ ?_
      have hcont_ξ : Continuous (fun s : ℝ ↦ g s ξ) :=
        ((f.continuous.mul (continuous_travelingPhase_time c dir ξ)).mul continuous_const)
      have hsub_t : Continuous (fun s : ℝ ↦ ‖g s ξ - g t ξ‖ ^ 2) :=
        (hcont_ξ.sub continuous_const).norm.pow 2
      simpa using hsub_t.tendsto t
    have htend_sq := tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ (2 * Cf) ^ 2 * ‖ψ₀ ξ‖ ^ 2) (Eventually.of_forall hmeas_diff)
      (Eventually.of_forall hbound) hint_bd hlim
    simp only [integral_zero] at htend_sq
    have htend_norm_sq : Tendsto
        (fun s : ℝ ↦ ‖(𝓕 (G s) : Lp ℂ 2 (volume : Measure E)) - 𝓕 (G t)‖ ^ 2) (𝓝 t) (𝓝 0) :=
      htend_sq.congr fun s ↦ (hnorm_sq s).symm
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_norm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)
  have hG_meas : AEStronglyMeasurable G volume := by
    have hG_eq : G = fun t ↦ (Lp.fourierTransformₗᵢ E ℂ).symm (𝓕 (G t)) := by
      funext t
      exact ((Lp.fourierTransformₗᵢ E ℂ).symm_apply_apply (G t)).symm
    rw [hG_eq]
    exact ((Lp.fourierTransformₗᵢ E ℂ).symm.continuous.comp hFG_cont).aestronglyMeasurable
  refine (integrable_invRpow_norm_travelingWaveDatum f hh c dir).mono' hG_meas
    (ae_of_all _ fun t ↦ ?_)
  rw [TauCeti.norm_phasePropagator_apply,
    norm_waveRieszSlice (memLp_invRpow_travelingWaveDatum_slice f hh c dir t)]

private lemma integrable_conj_mul_travelingPhase {n : ℕ} (f : 𝓢(ℝ, ℂ))
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hh : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume)
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n))
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      star (v p.2) * (f p.1 * travelingPhase c dir p.1 p.2 *
        invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h p.2)) (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ψ₀ : E → ℂ := invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h
  have hint_vψ : Integrable (fun ξ : E ↦ ‖v ξ‖ * ‖ψ₀ ξ‖) volume := by
    refine ((L2.integrable_inner (𝕜 := ℂ) v (hh.toLp ψ₀)).norm).congr ?_
    filter_upwards [hh.coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply, norm_mul, Complex.norm_conj, mul_comm]
  have hmeas : AEStronglyMeasurable (fun p : ℝ × E ↦
      star (v p.2) * (f p.1 * travelingPhase c dir p.1 p.2 * ψ₀ p.2)) (volume.prod volume) := by
    have hv_meas : AEStronglyMeasurable (fun p : ℝ × E ↦ star (v p.2)) (volume.prod volume) :=
      ((Lp.aestronglyMeasurable v).star).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hf_meas : AEStronglyMeasurable (fun p : ℝ × E ↦ f p.1) (volume.prod volume) :=
      (f.continuous.comp continuous_fst).aestronglyMeasurable
    have hph_meas : AEStronglyMeasurable (fun p : ℝ × E ↦ travelingPhase c dir p.1 p.2)
        (volume.prod volume) :=
      (continuous_travelingPhase_prod c dir).aestronglyMeasurable
    have hψ_meas : AEStronglyMeasurable (fun p : ℝ × E ↦ ψ₀ p.2) (volume.prod volume) :=
      hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact hv_meas.mul ((hf_meas.mul hph_meas).mul hψ_meas)
  refine ((f.integrable.norm).mul_prod hint_vψ).mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hlhs : ‖star (v p.2) * (f p.1 * travelingPhase c dir p.1 p.2 * ψ₀ p.2)‖ =
      ‖f p.1‖ * (‖v p.2‖ * ‖ψ₀ p.2‖) := by
    rw [norm_mul, norm_star, norm_mul, norm_mul, travelingPhase, Circle.norm_coe, mul_one]
    ring
  exact le_of_eq hlhs

/-- Fourier-side evaluation of `waveDualityIntegral` on `travelingWaveDatum`:
`𝓕 (waveDualityIntegral n (travelingWaveDatum n f h c dir))` agrees almost everywhere with
`ξ ↦ (2π ‖ξ‖)^{-(n-1)/2} 𝓕 h ξ 𝓕 f (‖ξ‖ + c ⟪dir, ξ⟫)`. -/
theorem fourier_waveDualityIntegral_travelingWaveDatum {n : ℕ} (f : 𝓢(ℝ, ℂ))
    {h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hh : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume)
    (c : ℝ) (dir : EuclideanSpace ℝ (Fin n)) :
    (𝓕 (waveDualityIntegral n (travelingWaveDatum n f h c dir)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦
        invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ *
          𝓕 f (‖ξ‖ + c * ⟪dir, ξ⟫) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := travelingWaveDatum n f h c dir
  let G : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun t ↦ TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n (fun x ↦ F (t, x)))
  let ψ₀ : E → ℂ := invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h
  let g : ℝ → E → ℂ := fun t ξ ↦ f t * travelingPhase c dir t ξ * ψ₀ ξ
  let rhs : E → ℂ := fun ξ ↦ ψ₀ ξ * 𝓕 f (‖ξ‖ + c * ⟪dir, ξ⟫)
  have hG_int : Integrable G volume := integrable_halfWave_travelingWaveDatum f hh c dir
  have hFG_int : Integrable (fun t : ℝ ↦ (𝓕 (G t) : Lp ℂ 2 (volume : Measure E))) volume :=
    (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap.integrable_comp hG_int
  have hmem_rhs : MemLp rhs 2 (volume : Measure E) := by
    have hmeas : AEStronglyMeasurable rhs volume :=
      hh.aestronglyMeasurable.mul (((𝓕 f).continuous.comp
        (continuous_norm.add
          (continuous_const.mul (continuous_const.inner continuous_id)))).aestronglyMeasurable)
    have hbound : ∀ ξ : E, ‖rhs ξ‖ ≤ ‖f.toLp 1 volume‖ * ‖ψ₀ ξ‖ := by
      intro ξ
      rw [norm_mul, mul_comm ‖ψ₀ ξ‖]
      gcongr
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, SchwartzMap.norm_toLp_one]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp [Circle.norm_smul]
    refine (hh.const_mul ((‖f.toLp 1 volume‖ : ℂ))).mono hmeas (ae_of_all _ fun ξ ↦ ?_)
    exact (hbound ξ).trans_eq (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)])
  have hfour_comm :
      (𝓕 (waveDualityIntegral n F) : Lp ℂ 2 (volume : Measure E)) = ∫ t : ℝ, 𝓕 (G t) := by
    rw [waveDualityIntegral_def]
    exact ((Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap.integral_comp_comm
      hG_int).symm
  have hLp_eq : (𝓕 (waveDualityIntegral n F) : Lp ℂ 2 (volume : Measure E)) =
      hmem_rhs.toLp rhs := by
    rw [hfour_comm]
    refine ext_inner_left ℂ fun v ↦ ?_
    have hcomm_inner : ⟪v, ∫ t : ℝ, (𝓕 (G t) : Lp ℂ 2 (volume : Measure E))⟫_ℂ =
        ∫ t : ℝ, ⟪v, (𝓕 (G t) : Lp ℂ 2 (volume : Measure E))⟫_ℂ :=
      ((innerSL ℂ v).integral_comp_comm hFG_int).symm
    have hinner_t (t : ℝ) :
        ⟪v, (𝓕 (G t) : Lp ℂ 2 (volume : Measure E))⟫_ℂ = ∫ ξ : E, star (v ξ) * g t ξ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourier_halfWave_travelingWave f hh c dir t] with ξ hξ
      rw [hξ, RCLike.inner_apply, RCLike.star_def, mul_comm]
    have hint_prod := integrable_conj_mul_travelingPhase f hh c dir v
    have hLHS : ⟪v, ∫ t : ℝ, (𝓕 (G t) : Lp ℂ 2 (volume : Measure E))⟫_ℂ =
        ∫ ξ : E, ⟪v ξ, rhs ξ⟫_ℂ := by
      rw [hcomm_inner]
      simp_rw [hinner_t]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      have halg : (fun t : ℝ ↦ star (v ξ) * g t ξ) =
          fun t : ℝ ↦ (star (v ξ) * ψ₀ ξ) *
            ((𝐞 (-⟪t, ‖ξ‖ + c * ⟪dir, ξ⟫⟫)) • f t) := by
        ext t
        dsimp only [g, travelingPhase]
        simp only [Circle.smul_def, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        have hexp : (𝐞 (-(t * (‖ξ‖ + c * ⟪dir, ξ⟫))) : ℂ) =
            (𝐞 (-((‖ξ‖ + c * ⟪dir, ξ⟫) * t)) : ℂ) := by
          congr 2
          ring
        rw [hexp]
        ring
      dsimp only
      rw [halg, integral_const_mul, ← Real.fourier_eq, ← SchwartzMap.fourier_coe]
      simp only [rhs, RCLike.inner_apply, RCLike.star_def]
      ring
    have hRHS : ⟪v, hmem_rhs.toLp rhs⟫_ℂ = ∫ ξ : E, ⟪v ξ, rhs ξ⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_rhs.coeFn_toLp] with ξ hξ
      rw [hξ]
    exact hLHS.trans hRHS.symm
  rw [hLp_eq]
  exact hmem_rhs.coeFn_toLp

/-- **Strengthened non-vacuity of the dual Strichartz admissibility hypotheses.**
For every dimension `1 ≤ n`, there exists a nonzero space-time test function
`F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ` in `L^2_t L^1_x ∩ L^1_t \dot{H}^{-(n-1)/2}_x` with both
strictly positive `L^2_t L^1_x` norm and strictly positive `L^2_x` norm of
`waveDualityIntegral n F`. -/
theorem exists_dual_wave_input_and_integral_pos {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ,
      F ≠ 0 ∧
      0 < ‖waveDualityIntegral n F‖ ∧
      0 < mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume ∧
      MemMixedLp (F ∘ Prod.swap) 1 2 volume volume ∧
      (∀ᵐ t : ℝ,
        MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x))) 2 volume) ∧
      Integrable (fun t : ℝ ↦
        (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x)))
          2 volume).toReal) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let f : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  let h : 𝓢(E, ℂ) := littlewoodPaleyDeltaZero n χ 0
  let F : ℝ × E → ℂ := travelingWaveDatum n f h 0 0
  have hh_mem := memLp_invRpowLaplacian_littlewoodPaleyDeltaZero hn χ 0
  have hF_eq : ∀ (t : ℝ) (x : E), F (t, x) = f t * h x := by
    intro t x
    dsimp only [F]
    rw [travelingWaveDatum_def, zero_mul, zero_smul, sub_zero]
  have hf_pos : 0 < ‖f.toLp 2 volume‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have hlp0 : f.toLp 2 volume = 0 := norm_eq_zero.1 h0
    have hae : (f : ℝ → ℂ) =ᵐ[volume] 0 := by
      filter_upwards [f.coeFn_toLp 2 volume,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht1 ht2
      rw [← ht1, hlp0, ht2, Pi.zero_apply]
    have hfun0 : (f : ℝ → ℂ) = 0 := (f.continuous.ae_eq_iff_eq volume continuous_const).1 hae
    have hf0 : f 0 = 0 := congrFun hfun0 0
    rw [SchwartzMap.gaussian_apply, norm_zero] at hf0
    simp at hf0
  have hh_pos : 0 < ‖h.toLp 1 volume‖ := norm_toLp_one_littlewoodPaleyDeltaZero_pos n χ 0
  have hF_ne : F ≠ 0 := by
    intro h0
    have hh0 : (h : E → ℂ) = 0 := by
      ext x
      have hx := congrFun h0 (0, x)
      rw [Pi.zero_apply, hF_eq, SchwartzMap.gaussian_apply, norm_zero] at hx
      simpa using hx
    have hlp0 : h.toLp 1 volume = 0 := by
      ext1
      filter_upwards [h.coeFn_toLp 1 volume,
        Lp.coeFn_zero ℂ 1 (volume : Measure E)] with x hx1 hx2
      rw [hx1, hh0, hx2]
    rw [hlp0, norm_zero] at hh_pos
    exact lt_irrefl 0 hh_pos
  have hW_pos : 0 < ‖waveDualityIntegral n F‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have hW0 : waveDualityIntegral n F = 0 := norm_eq_zero.1 h0
    have hFW0 : (𝓕 (waveDualityIntegral n F) : Lp ℂ 2 (volume : Measure E)) = 0 := by
      rw [hW0, FourierTransform.fourier_zero]
    have hae0 : (fun ξ : E ↦
        invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h ξ *
          𝓕 f (‖ξ‖ + 0 * ⟪(0 : E), ξ⟫)) =ᵐ[volume] 0 := by
      filter_upwards [fourier_waveDualityIntegral_travelingWaveDatum f hh_mem 0 0,
        Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ1 hξ2
      rw [← hξ1, hFW0, hξ2, Pi.zero_apply]
    let U : Set E := {ξ : E | 0 < ‖ξ‖ ∧ ‖ξ‖ < 1 / 2}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hU_ne : U.Nonempty := by
      let i0 : Fin n := ⟨0, by omega⟩
      have hnorm1 : ‖EuclideanSpace.single i0 (1 : ℝ)‖ = 1 := by simp
      refine ⟨(1 / 4 : ℝ) • EuclideanSpace.single i0 1, ?_⟩
      simp only [U, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4),
        hnorm1, mul_one]
      norm_num
    have hU_meas : volume U ≠ 0 := hU_open.measure_ne_zero volume hU_ne
    have h_not_ae : ¬ (∀ᵐ ξ : E ∂volume, ξ ∉ U) := by
      rw [ae_iff]
      simpa [not_not] using hU_meas
    apply h_not_ae
    filter_upwards [hae0] with ξ hξ hξU
    rw [Pi.zero_apply, invRpowLaplacianWeighted_def, ← SchwartzMap.fourier_coe,
      fourier_littlewoodPaleyDeltaZero] at hξ
    have hnorm_pos : 0 < ‖ξ‖ := hξU.1
    have hnorm_lt : ‖ξ‖ < 1 / 2 := hξU.2
    have hpow_ne : (((2 * Real.pi * ‖ξ‖) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hχ_eq : χ ((2 : ℝ) ^ (-(0 : ℤ)) * ‖ξ‖) = 1 := by
      refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
      rw [neg_zero, zpow_zero, one_mul, Real.norm_of_nonneg hnorm_pos.le]
      exact hnorm_lt.le
    have hf_four : 𝓕 f (‖ξ‖ + 0 * ⟪(0 : E), ξ⟫) =
        Complex.exp (-Real.pi * (‖ξ‖ : ℂ) ^ 2) := by
      rw [zero_mul, add_zero, SchwartzMap.fourier_coe]
      have hf_coe : (⇑f : ℝ → ℂ) = fun x : ℝ ↦ Complex.exp (-Real.pi * 1 * (x : ℂ) ^ 2) := by
        ext x
        dsimp only [f]
        rw [SchwartzMap.gaussian_apply, Real.norm_eq_abs]
        congr 1
        norm_cast
        rw [sq_abs]
        ring
      rw [hf_coe, fourier_gaussian_pi (b := 1) (by norm_num)]
      simp [div_one]
    rw [hχ_eq, Complex.ofReal_one, hf_four] at hξ
    exact mul_ne_zero (mul_ne_zero hpow_ne one_ne_zero) (Complex.exp_ne_zero _) hξ
  have hmixed_pos : 0 < mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume := by
    rw [mixedLpNorm_travelingWaveDatum]
    exact mul_pos hh_pos hf_pos
  exact ⟨F, hF_ne, hW_pos, hmixed_pos, memMixedLp_travelingWaveDatum n f h 0 0,
    ae_of_all _ fun t ↦ memLp_invRpow_travelingWaveDatum_slice f hh_mem 0 0 t,
    integrable_invRpow_norm_travelingWaveDatum f hh_mem 0 0⟩

end

end

end Papers.arxiv_2208_08822
