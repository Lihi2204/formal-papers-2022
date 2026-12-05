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
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Free Half-Wave Evolution, Wave Equation Verification, and Strichartz Equivalence

Analytic properties of `halfWaveSol` from Section 1 of Cristian Gavrus, *A deterministic
counterexample for high dimensional $L^2 L^\infty$ Strichartz estimates for the Wave equation*
(`arXiv:2208.08822`): initial-value recovery (`halfWaveSol_zero_time`), spacetime continuity and
measurability (`continuous_halfWaveSol`, `aestronglyMeasurable_halfWaveSol`), `L²` propagator
agreement (`halfWaveSol_ae_eq_halfWavePropagator`, `eLpNorm_halfWaveSol_top_eq`,
`hasWaveL2LInftyStrichartz_iff_halfWavePropagator`), time differentiability and `C²` spatial
regularity (`differentiableAt_halfWaveSol_time`, `differentiableAt_deriv_halfWaveSol_time`,
`contDiff_two_halfWaveSol_space`), free wave equation verification
(`hasWaveEquation_halfWaveSol`, `hasWaveEquation_iteratedDeriv_halfWaveSol`), and Gaussian
non-vacuity witnesses (`exists_schwartz_wave_norms_pos`, `exists_real_schwartz_wave_norms_pos`).
-/

namespace Papers.arxiv_2208_08822

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ComplexInnerProductSpace ContDiff ENNReal Laplacian Real RealInnerProductSpace
open scoped SchwartzMap

private lemma integrable_norm_pow_mul_fourier {n : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ k * ‖𝓕 u ξ‖) volume :=
  SchwartzMap.integrable_pow_mul volume (𝓕 u) k

private lemma integrable_norm_fourier {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖𝓕 u ξ‖) volume :=
  (integrable_norm_pow_mul_fourier u 0).congr
    (ae_of_all _ fun ξ ↦ by simp only [pow_zero, one_mul])

private def halfWaveIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  𝐞 ⟪ξ, x⟫ • (Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ)

private lemma norm_halfWaveIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    ‖halfWaveIntegrand u t x ξ‖ = ‖𝓕 u ξ‖ := by
  rw [halfWaveIntegrand, Circle.norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma continuous_halfWaveIntegrand_freq {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun ξ ↦ halfWaveIntegrand u t x ξ) :=
  (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)).mul
        continuous_const)).mul (𝓕 u).continuous)

private lemma integrable_halfWaveIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ ↦ halfWaveIntegrand u t x ξ) volume := by
  refine (integrable_norm_fourier u).mono
    (continuous_halfWaveIntegrand_freq u t x).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_halfWaveIntegrand, Real.norm_of_nonneg (norm_nonneg _)]

private lemma halfWaveSol_eq_integral {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfWaveSol u t x = ∫ ξ, halfWaveIntegrand u t x ξ := by
  rw [halfWaveSol_def, Real.fourierInv_eq]; rfl

/-- At `t = 0`, `halfWaveSol u 0 x` recovers the initial datum `u x`. -/
@[simp]
theorem halfWaveSol_zero_time {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    halfWaveSol u 0 x = u x := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (((2 * Real.pi * (0 : ℝ) * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ) =
      ⇑(𝓕 u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) := by
    ext ξ; simp
  rw [halfWaveSol_def, heq, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

/-- The free half-wave solution `halfWaveSol u` is jointly continuous in `(t, x)`. -/
theorem continuous_halfWaveSol {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ halfWaveSol u p.1 p.2) := by
  simp_rw [halfWaveSol_eq_integral]
  refine continuous_of_dominated (bound := fun ξ ↦ ‖𝓕 u ξ‖)
    (fun p ↦ (integrable_halfWaveIntegrand u p.1 p.2).1)
    (fun p ↦ ae_of_all _ fun ξ ↦ (norm_halfWaveIntegrand u p.1 p.2 ξ).le)
    (integrable_norm_fourier u) (ae_of_all _ fun ξ ↦ ?_)
  refine (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul ?_
  refine (Complex.continuous_exp.comp ?_).mul continuous_const
  exact (Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_fst).mul continuous_const)).mul continuous_const

/-- The free half-wave solution `(x, t) ↦ halfWaveSol u t x` is strongly measurable on
the product measure. -/
theorem aestronglyMeasurable_halfWaveSol {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol u p.2 p.1)
      (volume.prod volume) :=
  ((continuous_halfWaveSol u).comp continuous_swap).aestronglyMeasurable

/-- At every fixed time `t`, `halfWaveSol u t` agrees almost everywhere with
`TauCeti.halfWavePropagator ℂ t (u.toLp 2)`. -/
theorem halfWaveSol_ae_eq_halfWavePropagator {n : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (t : ℝ) :
    halfWaveSol u t =ᵐ[volume] ⇑(TauCeti.halfWavePropagator ℂ t (u.toLp 2)) := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun ξ ↦ Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ
  have hg_int : Integrable g volume := by
    refine (integrable_norm_fourier u).mono ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)).mul
          continuous_const)).mul (𝓕 u).continuous).aestronglyMeasurable
    · dsimp only [g]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Real.norm_of_nonneg (norm_nonneg _)]
  have hg_memL1 : MemLp g 1 volume := memLp_one_iff_integrable.2 hg_int
  let v := TauCeti.halfWavePropagator ℂ t (u.toLp 2)
  have hv_fourier_ae : (𝓕 v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      (hg_memL1.toLp g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    filter_upwards [TauCeti.coeFn_fourier_halfWavePropagator (F := ℂ) t (u.toLp 2),
      hg_memL1.coeFn_toLp, (𝓕 u).coeFn_toLp 2] with ξ h1 h2 h3
    rw [h1, SchwartzMap.toLp_fourier_eq, h3, h2]
    simp only [smul_eq_mul, g]
  have hv_dist : 𝓕 (v : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) =
      ((hg_memL1.toLp g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) := by
    rw [MeasureTheory.Lp.fourier_toTemperedDistribution_eq v]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hv_fourier_ae.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ]
  have hv_ae : v =ᵐ[volume] 𝓕⁻ ⇑(hg_memL1.toLp g) :=
    MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq hv_dist
  have hfx (x : EuclideanSpace ℝ (Fin n)) : 𝓕⁻ ⇑(hg_memL1.toLp g) x = halfWaveSol u t x := by
    rw [halfWaveSol_def, Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hg_memL1.coeFn_toLp.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  exact (hv_ae.trans (Eventually.of_forall hfx)).symm

/-- At every time `t`, the `L^\infty_x` norm of `halfWaveSol u t` equals that of
`TauCeti.halfWavePropagator ℂ t (u.toLp 2)`. -/
theorem eLpNorm_halfWaveSol_top_eq {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (t : ℝ) :
    eLpNorm (halfWaveSol u t) ∞ volume =
      eLpNorm (⇑(TauCeti.halfWavePropagator ℂ t (u.toLp 2))) ∞ volume :=
  eLpNorm_congr_ae (halfWaveSol_ae_eq_halfWavePropagator u t)

private def dtPhase {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (k : ℕ)
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi * ‖ξ‖ * Complex.I) ^ k) * halfWaveIntegrand u t x ξ

private lemma aestronglyMeasurable_dtPhase {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (k : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun ξ ↦ dtPhase u k t x ξ) volume := by
  have h1 : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)).mul continuous_const
  have hpow : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) * Complex.I) ^ k) := h1.pow k
  have hpow' : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi * ‖ξ‖ * Complex.I) ^ k) := by
    simpa [Complex.ofReal_mul] using hpow
  exact (hpow'.mul (continuous_halfWaveIntegrand_freq u t x)).aestronglyMeasurable

private lemma norm_dtPhase {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (k : ℕ) (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    ‖dtPhase u k t x ξ‖ = (2 * Real.pi) ^ k * (‖ξ‖ ^ k * ‖𝓕 u ξ‖) := by
  rw [dtPhase, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg ξ), norm_halfWaveIntegrand,
    mul_pow, mul_assoc]

private lemma integrable_dtPhase {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (k : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ ↦ dtPhase u k t x ξ) volume := by
  refine ((integrable_norm_pow_mul_fourier u k).const_mul ((2 * Real.pi) ^ k)).mono
    (aestronglyMeasurable_dtPhase u k t x) (ae_of_all _ fun ξ ↦ ?_)
  rw [norm_dtPhase, Real.norm_of_nonneg (by positivity)]

private lemma hasDerivAt_dtPhase {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (k : ℕ) (x ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun τ ↦ dtPhase u k τ x ξ) (dtPhase u (k + 1) t x ξ) t := by
  let c : ℂ := (2 * (Real.pi : ℂ) * (‖ξ‖ : ℂ)) * Complex.I
  have hlin : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ) * c) c t := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp ((τ : ℂ) * c))
      (Complex.exp ((t : ℂ) * c) * c) t := hlin.cexp
  let A : ℂ := (2 * Real.pi * ‖ξ‖ * Complex.I) ^ k * (𝐞 ⟪ξ, x⟫ : ℂ) * 𝓕 u ξ
  have hexp_eq (τ : ℝ) : (τ : ℂ) * c = (((2 * Real.pi * τ * ‖ξ‖ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [c]; push_cast; ring
  convert hexp.const_mul A using 1
  · ext τ; simp only [dtPhase, halfWaveIntegrand, Circle.smul_def, smul_eq_mul, A, hexp_eq]
    push_cast; ring
  · simp only [dtPhase, halfWaveIntegrand, Circle.smul_def, smul_eq_mul, pow_succ, A, c, hexp_eq]
    push_cast; ring

private lemma hasDerivAt_dtPhase_integral {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ ξ, dtPhase u k τ x ξ) (∫ ξ, dtPhase u (k + 1) t x ξ) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun τ ↦ aestronglyMeasurable_dtPhase u k τ x)
    (integrable_dtPhase u k t x) (aestronglyMeasurable_dtPhase u (k + 1) t x)
    (ae_of_all _ fun ξ τ _ ↦ (norm_dtPhase u (k + 1) τ x ξ).le)
    ((integrable_norm_pow_mul_fourier u (k + 1)).const_mul ((2 * Real.pi) ^ (k + 1)))
    (ae_of_all _ fun ξ τ _ ↦ hasDerivAt_dtPhase u k x ξ τ)).2

private lemma halfWaveSol_time_eq_dtPhase {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    (fun τ ↦ halfWaveSol u τ x) = fun τ ↦ ∫ ξ, dtPhase u 0 τ x ξ := by
  ext τ; rw [halfWaveSol_eq_integral]; simp [dtPhase]

/-- For every Schwartz datum `u` and spatial point `x`, `t ↦ halfWaveSol u t x` is
differentiable at every time `t`. -/
theorem differentiableAt_halfWaveSol_time {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun τ ↦ halfWaveSol u τ x) t := by
  rw [halfWaveSol_time_eq_dtPhase]
  exact (hasDerivAt_dtPhase_integral u 0 x t).differentiableAt

/-- For every Schwartz datum `u` and spatial point `x`, `t ↦ deriv (fun s ↦ halfWaveSol u s x) t`
is differentiable at every time `t`. -/
theorem differentiableAt_deriv_halfWaveSol_time {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (fun τ ↦ deriv (fun s ↦ halfWaveSol u s x) τ) t := by
  have h1 : (fun τ ↦ deriv (fun s ↦ halfWaveSol u s x) τ) = fun τ ↦ ∫ ξ, dtPhase u 1 τ x ξ := by
    ext τ; rw [halfWaveSol_time_eq_dtPhase]; exact (hasDerivAt_dtPhase_integral u 0 x τ).deriv
  rw [h1]
  exact (hasDerivAt_dtPhase_integral u 1 x t).differentiableAt

private lemma deriv_deriv_halfWaveSol_time {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (deriv (fun s ↦ halfWaveSol u s x)) t =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (-(2 * Real.pi) ^ 2 * (‖ξ‖ : ℂ) ^ 2) * halfWaveIntegrand u t x ξ := by
  have h1 : deriv (fun s ↦ halfWaveSol u s x) = fun s ↦ ∫ ξ, dtPhase u 1 s x ξ := by
    ext s; rw [halfWaveSol_time_eq_dtPhase]; exact (hasDerivAt_dtPhase_integral u 0 x s).deriv
  rw [h1, (hasDerivAt_dtPhase_integral u 1 x t).deriv]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only [dtPhase]
  linear_combination ((2 * Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 * Complex.I_sq) *
    halfWaveIntegrand u t x ξ

private def dxIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ (innerSL ℝ ξ)
    ((2 * Real.pi * Complex.I) * halfWaveIntegrand u t x ξ)

private def dx2Integrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) (innerSL ℝ ξ)
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ (innerSL ℝ ξ)
      (-(2 * Real.pi) ^ 2 * halfWaveIntegrand u t x ξ))

private lemma norm_dxIntegrand_le {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    ‖dxIntegrand u t x ξ‖ ≤ (2 * Real.pi) * (‖ξ‖ ^ 1 * ‖𝓕 u ξ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(⟪ξ, v⟫ : ℂ) * ((2 * Real.pi * Complex.I) * halfWaveIntegrand u t x ξ)‖ ≤ _
  simp only [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, norm_halfWaveIntegrand, pow_one]
  calc ‖⟪ξ, v⟫‖ * (2 * Real.pi * ‖𝓕 u ξ‖)
      ≤ (‖ξ‖ * ‖v‖) * (2 * Real.pi * ‖𝓕 u ξ‖) :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm ξ v) (by positivity)
    _ = 2 * Real.pi * (‖ξ‖ * ‖𝓕 u ξ‖) * ‖v‖ := by ring

private lemma norm_dx2Integrand_le {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    ‖dx2Integrand u t x ξ‖ ≤ (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u ξ‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(⟪ξ, w⟫ : ℂ) * ((⟪ξ, v⟫ : ℂ) * (-(2 * Real.pi) ^ 2 * halfWaveIntegrand u t x ξ))‖ ≤ _
  simp only [norm_mul, Complex.norm_real, norm_neg, norm_pow, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le, norm_halfWaveIntegrand]
  have hw : ‖⟪ξ, w⟫‖ ≤ ‖ξ‖ * ‖w‖ := norm_inner_le_norm ξ w
  have hv : ‖⟪ξ, v⟫‖ ≤ ‖ξ‖ * ‖v‖ := norm_inner_le_norm ξ v
  calc ‖⟪ξ, w⟫‖ * (‖⟪ξ, v⟫‖ * ((2 * Real.pi) ^ 2 * ‖𝓕 u ξ‖))
      ≤ (‖ξ‖ * ‖w‖) * ((‖ξ‖ * ‖v‖) * ((2 * Real.pi) ^ 2 * ‖𝓕 u ξ‖)) := by gcongr
    _ = (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u ξ‖) * ‖w‖ * ‖v‖ := by ring

private lemma hasFDerivAt_halfWaveIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ halfWaveIntegrand u t y ξ) (dxIntegrand u t x ξ) x := by
  let g0 : ℂ := Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ
  have hchar := (Real.hasDerivAt_fourierChar ⟪ξ, x⟫).hasFDerivAt.comp x (innerSL ℝ ξ).hasFDerivAt
  have hfn : (fun y ↦ halfWaveIntegrand u t y ξ) =
      fun y ↦ ((fun x ↦ (𝐞 x : ℂ)) ∘ inner ℝ ξ) y * g0 := by
    ext y; simp only [Function.comp_apply, halfWaveIntegrand, g0, Circle.smul_def, smul_eq_mul]
  rw [hfn]
  refine (hchar.mul_const g0).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, Complex.real_smul,
    dxIntegrand, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    halfWaveIntegrand, g0, Circle.smul_def, smul_eq_mul]
  ring

private lemma aestronglyMeasurable_dxIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun ξ ↦ dxIntegrand u t x ξ) volume :=
  (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ).continuous.comp
    (innerSL ℝ).continuous).clm_apply
      (continuous_const.mul (continuous_halfWaveIntegrand_freq u t x))).aestronglyMeasurable

private lemma aestronglyMeasurable_dx2Integrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun ξ ↦ dx2Integrand u t x ξ) volume := by
  have hmid : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ (innerSL ℝ ξ)
        (-(2 * Real.pi) ^ 2 * halfWaveIntegrand u t x ξ)) :=
    ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ).continuous.comp
      (innerSL ℝ).continuous).clm_apply
        (continuous_const.mul (continuous_halfWaveIntegrand_freq u t x))
  exact (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ)).continuous.comp
      (innerSL ℝ).continuous).clm_apply hmid).aestronglyMeasurable

private lemma integrable_dxIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun ξ ↦ dxIntegrand u t x ξ) volume :=
  ((integrable_norm_pow_mul_fourier u 1).const_mul (2 * Real.pi)).mono'
    (aestronglyMeasurable_dxIntegrand u t x) (ae_of_all _ fun ξ ↦ norm_dxIntegrand_le u t x ξ)

private lemma hasFDerivAt_dxIntegrand {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x ξ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y ↦ dxIntegrand u t y ξ) (dx2Integrand u t x ξ) x := by
  let g0 : ℂ := Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ
  let M : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ (innerSL ℝ ξ)).comp
      ((ContinuousLinearMap.mul ℝ ℂ) ((2 * Real.pi * Complex.I) * g0))
  have hchar := (Real.hasDerivAt_fourierChar ⟪ξ, x⟫).hasFDerivAt.comp x (innerSL ℝ ξ).hasFDerivAt
  have hcomp := M.hasFDerivAt.comp x hchar
  have heq : (⇑M ∘ (fun x : ℝ ↦ (𝐞 x : ℂ)) ∘ inner ℝ ξ) = fun y ↦ dxIntegrand u t y ξ := by
    ext y v
    simp only [Function.comp_apply, M, dxIntegrand, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.mul_apply', innerSL_apply_apply, Complex.real_smul,
      halfWaveIntegrand, g0, Circle.smul_def, smul_eq_mul]
    ring
  rw [heq] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [_root_.smul_apply, M, dx2Integrand, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
    Complex.real_smul, halfWaveIntegrand, g0, Circle.smul_def, smul_eq_mul]
  linear_combination ((⟪ξ, w⟫ : ℂ) * (⟪ξ, v⟫ : ℂ) *
    (2 * Real.pi : ℂ) ^ 2 * (𝐞 ⟪ξ, x⟫ : ℂ) * g0) * Complex.I_sq

private lemma hasFDerivAt_halfWaveSol_space {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (halfWaveSol u t) (∫ ξ, dxIntegrand u t x ξ) x := by
  rw [show halfWaveSol u t = fun y ↦ ∫ ξ, halfWaveIntegrand u t y ξ from
    funext (halfWaveSol_eq_integral u t)]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun ξ ↦ (2 * Real.pi) * (‖ξ‖ ^ 1 * ‖𝓕 u ξ‖)) Filter.univ_mem
    (Eventually.of_forall fun y ↦ (integrable_halfWaveIntegrand u t y).1)
    (integrable_halfWaveIntegrand u t x) (aestronglyMeasurable_dxIntegrand u t x)
    (ae_of_all _ fun ξ y _ ↦ norm_dxIntegrand_le u t y ξ)
    ((integrable_norm_pow_mul_fourier u 1).const_mul (2 * Real.pi))
    (ae_of_all _ fun ξ y _ ↦ hasFDerivAt_halfWaveIntegrand u t y ξ)

private lemma fderiv_halfWaveSol_space {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) :
    fderiv ℝ (halfWaveSol u t) = fun x ↦ ∫ ξ, dxIntegrand u t x ξ :=
  funext fun x ↦ (hasFDerivAt_halfWaveSol_space u t x).fderiv

private lemma hasFDerivAt_fderiv_halfWaveSol_space {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fderiv ℝ (halfWaveSol u t)) (∫ ξ, dx2Integrand u t x ξ) x := by
  rw [fderiv_halfWaveSol_space u t]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun ξ ↦ (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u ξ‖)) Filter.univ_mem
    (Eventually.of_forall fun y ↦ aestronglyMeasurable_dxIntegrand u t y)
    (integrable_dxIntegrand u t x) (aestronglyMeasurable_dx2Integrand u t x)
    (ae_of_all _ fun ξ y _ ↦ norm_dx2Integrand_le u t y ξ)
    ((integrable_norm_pow_mul_fourier u 2).const_mul ((2 * Real.pi) ^ 2))
    (ae_of_all _ fun ξ y _ ↦ hasFDerivAt_dxIntegrand u t y ξ)

private lemma fderiv_fderiv_halfWaveSol_space {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (halfWaveSol u t)) x = ∫ ξ, dx2Integrand u t x ξ :=
  (hasFDerivAt_fderiv_halfWaveSol_space u t x).fderiv

/-- At every fixed time `t`, the spatial profile `x ↦ halfWaveSol u t x` is `C²`. -/
theorem contDiff_two_halfWaveSol_space {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) :
    ContDiff ℝ 2 (halfWaveSol u t) := by
  have h2 : (2 : WithTop ℕ∞) = ((1 : WithTop ℕ∞) + 1) := by norm_num
  have h1 : (1 : WithTop ℕ∞) = ((0 : WithTop ℕ∞) + 1) := by norm_num
  rw [h2, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_halfWaveSol_space u t x).differentiableAt, by simp, ?_⟩
  rw [h1, contDiff_succ_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_fderiv_halfWaveSol_space u t x).differentiableAt, by simp, ?_⟩
  rw [contDiff_zero, show fderiv ℝ (fderiv ℝ (halfWaveSol u t)) =
    fun x ↦ ∫ ξ, dx2Integrand u t x ξ from funext (fderiv_fderiv_halfWaveSol_space u t)]
  refine continuous_of_dominated
    (bound := fun ξ ↦ (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u ξ‖))
    (fun x ↦ aestronglyMeasurable_dx2Integrand u t x)
    (fun x ↦ ae_of_all _ fun ξ ↦ norm_dx2Integrand_le u t x ξ)
    ((integrable_norm_pow_mul_fourier u 2).const_mul ((2 * Real.pi) ^ 2))
    (ae_of_all _ fun ξ ↦ ?_)
  have hmid : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ (innerSL ℝ ξ)
        (-(2 * Real.pi) ^ 2 * halfWaveIntegrand u t x ξ)) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℂ (innerSL ℝ ξ)).continuous.comp
      (continuous_const.mul ((Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id)).smul continuous_const))
  exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) (innerSL ℝ ξ)).continuous.comp hmid

private lemma laplacian_halfWaveSol {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (halfWaveSol u t) x =
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (-(2 * Real.pi) ^ 2 * (‖ξ‖ : ℂ) ^ 2) * halfWaveIntegrand u t x ξ := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, fderiv_fderiv_halfWaveSol_space]
  have hint_dx2 : Integrable (fun ξ ↦ dx2Integrand u t x ξ) volume :=
    ((integrable_norm_pow_mul_fourier u 2).const_mul ((2 * Real.pi) ^ 2)).mono'
      (aestronglyMeasurable_dx2Integrand u t x) (ae_of_all _ fun ξ ↦ norm_dx2Integrand_le u t x ξ)
  have hterm (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
      (∫ ξ, dx2Integrand u t x ξ) (![b i, b i] 0) (![b i, b i] 1) =
        ∫ ξ, (-(2 * Real.pi) ^ 2 * (⟪ξ, b i⟫ : ℂ) ^ 2) * halfWaveIntegrand u t x ξ := by
    have h1 := ContinuousLinearMap.integral_apply hint_dx2 (b i)
    have hint1 : Integrable (fun ξ ↦ dx2Integrand u t x ξ (b i)) volume :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) (b i)).integrable_comp
        hint_dx2
    change (∫ ξ, dx2Integrand u t x ξ) (b i) (b i) = _
    rw [h1, ContinuousLinearMap.integral_apply hint1 (b i)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    change (⟪ξ, b i⟫ : ℂ) * ((⟪ξ, b i⟫ : ℂ) * (-(2 * Real.pi) ^ 2 * halfWaveIntegrand u t x ξ)) = _
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  have hint_i (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) : Integrable (fun ξ ↦
      (-(2 * Real.pi) ^ 2 * (⟪ξ, b i⟫ : ℂ) ^ 2) * halfWaveIntegrand u t x ξ) volume := by
    refine ((integrable_norm_pow_mul_fourier u 2).const_mul ((2 * Real.pi) ^ 2)).mono' ?_
      (ae_of_all _ fun ξ ↦ ?_)
    · exact ((continuous_const.mul ((Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)).pow 2)).mul
        (continuous_halfWaveIntegrand_freq u t x)).aestronglyMeasurable
    · simp only [norm_mul, norm_neg, norm_pow, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, norm_halfWaveIntegrand]
      have hinner : |⟪ξ, b i⟫| ≤ ‖ξ‖ := by
        simpa [b.orthonormal.1 i] using abs_real_inner_le_norm ξ (b i)
      have hsq : |⟪ξ, b i⟫| ^ 2 ≤ ‖ξ‖ ^ 2 :=
        sq_le_sq.2 (by simpa only [abs_of_nonneg (norm_nonneg ξ), abs_abs] using hinner)
      calc (2 * Real.pi) ^ 2 * |⟪ξ, b i⟫| ^ 2 * ‖𝓕 u ξ‖
          ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 u ξ‖ := by gcongr
        _ = (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 2 * ‖𝓕 u ξ‖) := by ring
  rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only; rw [← Finset.sum_mul, ← Finset.mul_sum]; norm_cast; rw [b.sum_sq_inner_left ξ]

/-- **Free wave equation (`(-∂_t^2 + Δ) v = 0`).** For every Schwartz initial datum
`u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, `v(t, x) = halfWaveSol u t x` satisfies
`(-∂_t^2 + Δ) v = 0` everywhere on `ℝ × ℝⁿ`. -/
theorem hasWaveEquation_halfWaveSol {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -(deriv (deriv (fun s ↦ halfWaveSol u s x)) t) + Δ (halfWaveSol u t) x = 0 := by
  rw [deriv_deriv_halfWaveSol_time, laplacian_halfWaveSol, neg_add_cancel]

/-- **Free wave equation in `iteratedDeriv 2` form (`(-∂_t^2 + Δ) v = 0`).** -/
theorem hasWaveEquation_iteratedDeriv_halfWaveSol {n : ℕ} (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -(iteratedDeriv 2 (fun s ↦ halfWaveSol u s x) t) + Δ (halfWaveSol u t) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hasWaveEquation_halfWaveSol u t x

/-- Equivalence between `HasWaveL2LInftyStrichartz` expressed via pointwise `halfWaveSol` and via
the `L²` unitary propagator `TauCeti.halfWavePropagator`. -/
theorem hasWaveL2LInftyStrichartz_iff_halfWavePropagator (n : ℕ) (C : ℝ) :
    HasWaveL2LInftyStrichartz n C ↔
      0 < C ∧
        ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          eLpNorm (fun t ↦ eLpNorm (⇑(TauCeti.halfWavePropagator ℂ t (u.toLp 2))) ∞ volume)
              2 volume ≤
            ENNReal.ofReal (C * Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2)) := by
  rw [hasWaveL2LInftyStrichartz_def]
  refine and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  have heq : (fun t ↦ eLpNorm (fun x ↦ halfWaveSol u t x) ∞ volume) =
      fun t ↦ eLpNorm (⇑(TauCeti.halfWavePropagator ℂ t (u.toLp 2))) ∞ volume :=
    funext fun t ↦ eLpNorm_halfWaveSol_top_eq u t
  rw [eMixedLpNorm_def, heq]

private lemma exists_in_ball_of_ae {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] {c : E} {r : ℝ} (hr : 0 < r)
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∃ x ∈ Metric.ball c r, P x := by
  by_contra h; push Not at h
  exact (Metric.measure_ball_pos μ c hr).ne' (measure_mono_null (fun x hx ↦ h x hx) (ae_iff.1 hP))

private lemma schwartz_gaussian_wave_norms_pos {n : ℕ} (hn : 1 ≤ n) :
    let u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
    0 < Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2) ∧
      0 < eMixedLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol u p.2 p.1)
        ∞ 2 volume volume := by
  dsimp only
  let u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  refine ⟨?_, ?_⟩
  · have hu_ne : u.toLp 2 ≠ 0 := by
      intro h0
      have hae := (u.coeFn_toLp 2).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume)
      have hval := congrFun ((u.continuous.ae_eq_iff_eq volume continuous_zero).1 hae) 0
      simp [u] at hval
    have hs : 0 ≤ (((n : ℝ) - 1) / 2) := by
      have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
      linarith
    have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp; omega
    exact lt_of_le_of_ne (Lp.homSobolevNorm_nonneg _ _)
      (Ne.symm (mt (Lp.homSobolevNorm_eq_zero_iff hdim
        (SchwartzMap.memHomSobolev_of_nonneg hs u)).1 hu_ne))
  · have h00 : halfWaveSol u 0 0 = 1 := by simp [u]
    have hopen : IsOpen
        {p : ℝ × EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) < ‖halfWaveSol u p.1 p.2‖} :=
      isOpen_lt continuous_const (continuous_halfWaveSol u).norm
    have hmem0 : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈
        {p : ℝ × EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) < ‖halfWaveSol u p.1 p.2‖} := by
      simp only [mem_ofPred_eq, h00, norm_one]; norm_num
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.1 hopen _ hmem0
    have hmixed_pos : ∀ t ∈ Metric.ball (0 : ℝ) δ,
        (ENNReal.ofReal (1 / 2) : ℝ≥0∞) ≤ eLpNorm (fun x ↦ halfWaveSol u t x) ∞ volume := by
      intro t ht
      have hmeas_t : AEStronglyMeasurable (fun x ↦ halfWaveSol u t x) volume :=
        ((continuous_halfWaveSol u).comp
          (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
      rw [eLpNorm_exponent_top hmeas_t]
      by_contra hlt; rw [not_le] at hlt
      obtain ⟨x, hx_ball, hx_lt⟩ := exists_in_ball_of_ae hδ_pos (ae_lt_of_essSup_lt hlt)
      have hpair : (t, x) ∈ Metric.ball ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) δ := by
        simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨ht, hx_ball⟩
      have hgt := hδ hpair
      rw [mem_ofPred_eq] at hgt
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hx_lt
      linarith
    rw [eMixedLpNorm_def]
    by_contra hle0; rw [not_lt, nonpos_iff_eq_zero] at hle0
    obtain ⟨t, ht_ball, ht_zero⟩ :=
      exists_in_ball_of_ae hδ_pos ((eLpNorm_eq_zero_iff two_ne_zero).1 hle0)
    have hge := hmixed_pos t ht_ball
    rw [ht_zero] at hge
    exact (by norm_num : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2)).not_ge hge

/-- **Non-vacuity check for homogeneous wave Strichartz norms**: for every `1 ≤ n`, the standard
Schwartz Gaussian `u(x) = exp(-π ‖x‖²)` satisfies `0 < homSobolevNorm ((n - 1) / 2) (u.toLp 2)`
and `0 < eMixedLpNorm (fun p ↦ halfWaveSol u p.2 p.1) ∞ 2 volume volume`. -/
theorem exists_schwartz_wave_norms_pos {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      0 < Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2) ∧
      0 < eMixedLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol u p.2 p.1)
        ∞ 2 volume volume :=
  ⟨_, schwartz_gaussian_wave_norms_pos hn⟩

/-- **Non-vacuity check for real-valued homogeneous wave Strichartz norms**: for every `1 ≤ n`,
the real Schwartz Gaussian `u(x) = exp(-π ‖x‖²)` embeds into complex Schwartz space with
strictly positive `\dot{H}^{(n-1)/2}` and `L^2_t L^\infty_x` norms. -/
theorem exists_real_schwartz_wave_norms_pos {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      let uℂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := u.postcompCLM Complex.ofRealCLM
      0 < Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (uℂ.toLp 2) ∧
      0 < eMixedLpNorm (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ halfWaveSol uℂ p.2 p.1)
        ∞ 2 volume volume := by
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
  let u : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) := g.postcompCLM Complex.reCLM
  have huℂ : u.postcompCLM Complex.ofRealCLM = g := by
    ext x
    have hx : g x = ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      simp only [g, SchwartzMap.gaussian_apply, Complex.ofReal_exp, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_pow]
    simp only [SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, u, hx,
      Complex.ofReal_re]
  refine ⟨u, ?_⟩
  dsimp only; rw [huℂ]; exact schwartz_gaussian_wave_norms_pos hn

end

end

end Papers.arxiv_2208_08822
