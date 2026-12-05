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
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Littlewood–Paley Projections and Homogeneous Sobolev Slice Lemmas

This module develops the Fourier-analytic properties of the fractional Riesz slice `waveRieszSlice`
and the radial Littlewood–Paley operators `P_{\le k}` from Sections 1–2 of Cristian Gavrus,
*A deterministic counterexample for high dimensional $L^2 L^\infty$ Strichartz estimates for
the Wave equation* (`arXiv:2208.08822`, staged 2022-08-18; version number unavailable offline),
inside `namespace Papers.«arxiv-2208.08822»`:

* `fourier_waveRieszSlice`, `norm_waveRieszSlice`: `L²` Fourier representation and Plancherel
  norm identity for `waveRieszSlice n g`.
* `memLp_invRpowLaplacianWeighted_iff_memHomSobolev`,
  `eLpNorm_invRpowLaplacianWeighted_eq_homSobolevNorm`: compatibility bridges between the
  pointwise weighted Fourier transform `invRpowLaplacianWeighted` and
  `PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev`.
* `littlewoodPaleyDeltaZero`, `fourier_littlewoodPaleyDeltaZero`,
  `littlewoodPaleyProj`, `fourier_littlewoodPaleyProj`: smoothed radial Littlewood–Paley
  projections `P_{\le k}` and Dirac approximations `P_{\le k} \delta_0`.
* `integral_dirac_sub_littlewoodPaleyDeltaZero`: Dirac delta convolution identity.
* `norm_toLp_one_littlewoodPaleyDeltaZero`, `norm_toLp_one_littlewoodPaleyDeltaZero_pos`:
  `L¹` scaling invariance and strict positivity of `‖P_{\le k} \delta_0‖_{L^1}`.
* `memLp_invRpowLaplacian_littlewoodPaleyDeltaZero`: membership of `P_{\le k} \delta_0` in
  `\dot{H}^{-(n-1)/2}(\mathbb{R}^n)` for all `1 ≤ n`.
* `exists_dual_wave_input_nonempty`: non-vacuity witness inhabiting all admissibility hypotheses
  of `HasDualWaveStrichartz n C` for every `1 ≤ n`.
-/

namespace Papers.arxiv_2208_08822

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Fourier Properties of `waveRieszSlice` and Homogeneous Sobolev Bridges -/

/-- The `L²` Fourier transform of `waveRieszSlice n g` agrees almost everywhere with the
weighted Fourier transform `ξ ↦ (2π ‖ξ‖)^{-(n-1)/2} 𝓕 g ξ` whenever the latter belongs to `L²`. -/
theorem fourier_waveRieszSlice {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume) :
    (𝓕 (waveRieszSlice n g) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g := by
  rw [waveRieszSlice_of_memLp hg, FourierTransform.fourier_fourierInv_eq]
  exact hg.coeFn_toLp

/-- By Plancherel, the `L²` norm of `waveRieszSlice n g` equals the `L²` norm of
`ξ ↦ (2π ‖ξ‖)^{-(n-1)/2} 𝓕 g ξ` whenever the latter belongs to `L²`. -/
theorem norm_waveRieszSlice {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume) :
    ‖waveRieszSlice n g‖ =
      (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume).toReal := by
  rw [waveRieszSlice_of_memLp hg, ← Lp.norm_fourier_eq,
    FourierTransform.fourier_fourierInv_eq, Lp.norm_toLp]

private lemma ae_eq_invRpowLaplacianWeighted {n : ℕ} (s : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_int : Integrable g volume) (hg_lp : MemLp g 2 volume) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) •
      (𝓕 (hg_lp.toLp g) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) =ᵐ[volume]
      invRpowLaplacianWeighted s g := by
  filter_upwards [hg_int.coeFn_fourier_toLp hg_lp] with ξ hξ
  rw [invRpowLaplacianWeighted_def, hξ, smul_eq_mul]

/-- Compatibility bridge with `MeasureTheory.Lp.MemHomSobolev`: for `g ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`,
`ξ ↦ (2π ‖ξ‖)^s 𝓕 g ξ` belongs to `L²(ℝⁿ)` if and only if `g` belongs to `\dot{H}^s(ℝⁿ)`. -/
theorem memLp_invRpowLaplacianWeighted_iff_memHomSobolev {n : ℕ} (s : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_int : Integrable g volume) (hg_lp : MemLp g 2 volume) :
    MemLp (invRpowLaplacianWeighted s g) 2 volume ↔ Lp.MemHomSobolev s (hg_lp.toLp g) := by
  rw [Lp.memHomSobolev_def]
  exact memLp_congr_ae (ae_eq_invRpowLaplacianWeighted s hg_int hg_lp).symm

/-- Compatibility bridge with `MeasureTheory.Lp.homSobolevNorm`: for `g ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`,
the `L²` norm of `ξ ↦ (2π ‖ξ‖)^s 𝓕 g ξ` equals `Lp.homSobolevNorm s (hg_lp.toLp g)`. -/
theorem eLpNorm_invRpowLaplacianWeighted_eq_homSobolevNorm {n : ℕ} (s : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_int : Integrable g volume) (hg_lp : MemLp g 2 volume) :
    (eLpNorm (invRpowLaplacianWeighted s g) 2 volume).toReal =
      Lp.homSobolevNorm s (hg_lp.toLp g) := by
  rw [Lp.homSobolevNorm_def, eLpNorm_congr_ae (ae_eq_invRpowLaplacianWeighted s hg_int hg_lp).symm]

/-! ### 2. Radial Littlewood–Paley Projections and Dirac Approximation `P_{\le k} \delta_0` -/

private lemma contDiff_lpRadialSymbol (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (χ ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_comp_norm_of_contDiffBump χ ((2 : ℝ) ^ (-k)))

private lemma hasCompactSupport_lpRadialSymbol (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (χ ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℂ)) :=
  hasCompactSupport_comp_norm_of_contDiffBump χ (zpow_ne_zero (-k) two_ne_zero)

private lemma hasTemperateGrowth_lpRadialSymbol (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    Function.HasTemperateGrowth
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (χ ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℂ)) :=
  (hasCompactSupport_lpRadialSymbol n χ k).hasTemperateGrowth (contDiff_lpRadialSymbol n χ k)

/-- Smoothed radial Littlewood–Paley approximation `P_{\le k} \delta_0` to the Dirac mass at `0`,
defined as the Schwartz inverse Fourier transform of `ξ ↦ χ(2^{-k} ‖ξ‖)`. -/
def littlewoodPaleyDeltaZero (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  𝓕⁻ ((hasCompactSupport_comp_norm_of_contDiffBump (E := EuclideanSpace ℝ (Fin n)) χ
    (zpow_ne_zero (-k) two_ne_zero)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_comp_norm_of_contDiffBump χ ((2 : ℝ) ^ (-k)))))

/-- Definitional unfolding of `littlewoodPaleyDeltaZero`. -/
theorem littlewoodPaleyDeltaZero_def (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    littlewoodPaleyDeltaZero n χ k =
      𝓕⁻ ((hasCompactSupport_comp_norm_of_contDiffBump (E := EuclideanSpace ℝ (Fin n)) χ
        (zpow_ne_zero (-k) two_ne_zero)).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (contDiff_comp_norm_of_contDiffBump χ ((2 : ℝ) ^ (-k)))))
          := by
  rfl

/-- Fourier transform of `P_{\le k} \delta_0`:
`𝓕 (littlewoodPaleyDeltaZero n χ k) ξ = χ(2^{-k} ‖ξ‖)`. -/
@[simp]
theorem fourier_littlewoodPaleyDeltaZero (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (littlewoodPaleyDeltaZero n χ k) ξ = ((χ ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℝ) : ℂ) := by
  simp only [littlewoodPaleyDeltaZero_def, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Radial Littlewood–Paley frequency projection `P_{\le k} h` on Schwartz functions, defined by
`𝓕 (P_{\le k} h)(ξ) = χ(2^{-k} ‖ξ‖) 𝓕 h(ξ)`. -/
def littlewoodPaleyProj (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (χ ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℂ)) h

/-- Definitional unfolding of `littlewoodPaleyProj`. -/
theorem littlewoodPaleyProj_def (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    littlewoodPaleyProj n χ k h =
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (χ ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℂ)) h := by
  rfl

/-- Fourier transform of `P_{\le k} h`:
`𝓕 (littlewoodPaleyProj n χ k h) ξ = χ(2^{-k} ‖ξ‖) * 𝓕 h ξ`. -/
@[simp]
theorem fourier_littlewoodPaleyProj (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ)
    (h : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (littlewoodPaleyProj n χ k h) ξ = ((χ ((2 : ℝ) ^ (-k) * ‖ξ‖) : ℝ) : ℂ) * 𝓕 h ξ := by
  have htemp := hasTemperateGrowth_lpRadialSymbol n χ k
  rw [littlewoodPaleyProj_def, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply htemp]
  rfl

/-- Convolution with the Dirac mass `δ₀` recovers `littlewoodPaleyDeltaZero n χ k` pointwise:
`∫ y, P_{\le k} δ₀(x - y) dδ₀(y) = P_{\le k} δ₀(x)`. -/
theorem integral_dirac_sub_littlewoodPaleyDeltaZero (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        littlewoodPaleyDeltaZero n χ k (x - y) ∂(Measure.dirac 0) =
      littlewoodPaleyDeltaZero n χ k x := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      littlewoodPaleyDeltaZero n χ k (x - y)) :=
    (littlewoodPaleyDeltaZero n χ k).continuous.comp (continuous_sub_left x)
  rw [integral_dirac' _ 0 hcont.stronglyMeasurable, sub_zero]

/-! ### 3. `L¹` Scaling Invariance and Positivity of `P_{\le k} \delta_0` -/

/-- Scale invariance of the `L¹` norm of `P_{\le k} \delta_0`:
`‖(littlewoodPaleyDeltaZero n χ k).toLp 1 volume‖ =`
`‖(littlewoodPaleyDeltaZero n χ 0).toLp 1 volume‖` for every `k : ℤ`. -/
theorem norm_toLp_one_littlewoodPaleyDeltaZero (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    ‖(littlewoodPaleyDeltaZero n χ k).toLp 1 volume‖ =
      ‖(littlewoodPaleyDeltaZero n χ 0).toLp 1 volume‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let h0 : 𝓢(E, ℂ) := littlewoodPaleyDeltaZero n χ 0
  let hk : 𝓢(E, ℂ) := littlewoodPaleyDeltaZero n χ k
  have hc : (2 : ℝ) ^ (-k) ≠ 0 := zpow_ne_zero (-k) two_ne_zero
  have hFour : ⇑(𝓕 hk : 𝓢(E, ℂ)) = fun ξ : E ↦ (𝓕 h0 : 𝓢(E, ℂ)) ((2 : ℝ) ^ (-k) • ξ) := by
    ext ξ
    dsimp only [hk, h0]
    rw [fourier_littlewoodPaleyDeltaZero, fourier_littlewoodPaleyDeltaZero,
      norm_smul, Real.norm_of_nonneg (zpow_nonneg zero_le_two (-k))]
    simp
  have hfun : ⇑hk = 𝓕⁻ (fun ξ : E ↦ (𝓕 h0 : 𝓢(E, ℂ)) ((2 : ℝ) ^ (-k) • ξ)) := by
    have hinv : ⇑hk = ⇑(𝓕⁻ (𝓕 hk : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) := by
      rw [FourierTransform.fourierInv_fourier_eq]
    rw [hinv, SchwartzMap.fourierInv_coe, hFour]
  have hfun0 : ⇑h0 = ⇑(𝓕⁻ (𝓕 h0 : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) := by
    rw [FourierTransform.fourierInv_fourier_eq]
  rw [SchwartzMap.norm_toLp_one, SchwartzMap.norm_toLp_one]
  change ∫ y : E, ‖hk y‖ = ∫ y : E, ‖h0 y‖
  rw [hfun, TauCeti.integral_norm_fourierInv_comp_smul (⇑(𝓕 h0 : 𝓢(E, ℂ))) hc,
    ← SchwartzMap.fourierInv_coe, ← hfun0]

/-- For every `n`, `χ`, and `k : ℤ`, the `L¹` norm of `P_{\le k} \delta_0` is strictly positive. -/
theorem norm_toLp_one_littlewoodPaleyDeltaZero_pos (n : ℕ) (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    0 < ‖(littlewoodPaleyDeltaZero n χ k).toLp 1 volume‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
  have hlp0 : (littlewoodPaleyDeltaZero n χ k).toLp 1 volume = 0 := norm_eq_zero.1 h0
  have hae : (littlewoodPaleyDeltaZero n χ k : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [(littlewoodPaleyDeltaZero n χ k).coeFn_toLp 1 volume,
      Lp.coeFn_zero ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))] with x hx1 hx2
    rw [← hx1, hlp0, hx2, Pi.zero_apply]
  have hfun0 : (littlewoodPaleyDeltaZero n χ k : EuclideanSpace ℝ (Fin n) → ℂ) = 0 :=
    ((littlewoodPaleyDeltaZero n χ k).continuous.ae_eq_iff_eq volume continuous_const).1 hae
  have hF0 : 𝓕 (littlewoodPaleyDeltaZero n χ k) 0 = 0 := by
    rw [SchwartzMap.fourier_coe, hfun0, Real.fourier_eq]
    simp
  rw [fourier_littlewoodPaleyDeltaZero, norm_zero, mul_zero,
    χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), Complex.ofReal_one] at hF0
  exact one_ne_zero hF0

/-! ### 4. `\dot{H}^{-(n-1)/2}` Membership of `P_{\le k} \delta_0` for `1 ≤ n` -/

/-- For every dimension `1 ≤ n` and every `k : ℤ`, the frequency-weighted Fourier transform
`ξ ↦ (2π ‖ξ‖)^{-(n-1)/2} 𝓕 (P_{\le k} δ₀)(ξ)` belongs to `L²(ℝⁿ)`. -/
theorem memLp_invRpowLaplacian_littlewoodPaleyDeltaZero {n : ℕ} (hn : 1 ≤ n)
    (χ : ContDiffBump (0 : ℝ)) (k : ℤ) :
    MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2))
      ⇑(littlewoodPaleyDeltaZero n χ k)) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  let s : ℝ := -(((n : ℝ) - 1) / 2)
  let ψ : E → ℂ := invRpowLaplacianWeighted s ⇑(littlewoodPaleyDeltaZero n χ k)
  have hψ_eq : ψ = fun ξ : E ↦
      (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * 𝓕 (⇑(littlewoodPaleyDeltaZero n χ k)) ξ :=
    funext (invRpowLaplacianWeighted_def s _)
  have hmeas : AEStronglyMeasurable ψ volume := by
    rw [hψ_eq]
    have hpow : Measurable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul continuous_norm).measurable.pow_const s)
    have hfour : Continuous (𝓕 (⇑(littlewoodPaleyDeltaZero n χ k))) := by
      rw [← SchwartzMap.fourier_coe]
      exact (𝓕 (littlewoodPaleyDeltaZero n χ k)).continuous
    exact hpow.aestronglyMeasurable.mul hfour.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  let c : ℝ := (2 : ℝ) ^ (-k)
  have hc_pos : 0 < c := zpow_pos zero_lt_two (-k)
  let R : ℝ := χ.rOut / c + 1
  have hsupp : Function.support (fun ξ : E ↦ ‖ψ ξ‖ ^ 2) ⊆ ball (0 : E) R := by
    intro ξ hξ
    rw [Function.mem_support] at hξ
    rw [mem_ball_zero_iff]
    by_contra hle
    rw [not_lt] at hle
    have hdist : χ.rOut ≤ dist (c * ‖ξ‖) 0 := by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
      have h1 : χ.rOut / c ≤ ‖ξ‖ := by linarith
      calc χ.rOut = c * (χ.rOut / c) := (mul_div_cancel₀ _ hc_pos.ne').symm
        _ ≤ c * ‖ξ‖ := mul_le_mul_of_nonneg_left h1 hc_pos.le
    have hψ0 : ψ ξ = 0 := by
      dsimp only [ψ, c]
      rw [invRpowLaplacianWeighted_def, ← SchwartzMap.fourier_coe,
        fourier_littlewoodPaleyDeltaZero, χ.zero_of_le_dist hdist, Complex.ofReal_zero, mul_zero]
    exact hξ (by simp [hψ0])
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
  let C : ℝ := (2 * Real.pi) ^ (-((n : ℝ) - 1))
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hdom_ball : IntegrableOn (fun ξ : E ↦ C * ‖ξ - (0 : E)‖ ^ (-((n : ℝ) - 1)))
      (ball (0 : E) R) volume := by
    rw [TauCeti.integrableOn_fun_norm_sub_addHaar (f := fun y : ℝ ↦ C * y ^ (-((n : ℝ) - 1)))]
    have hcongr : EqOn (fun y : ℝ ↦ y ^ (Module.finrank ℝ E - 1) • (C * y ^ (-((n : ℝ) - 1))))
        (fun _ : ℝ ↦ C) (Ioo 0 R) := by
      intro y hy
      dsimp only
      have hy_pos : 0 < y := hy.1
      have hfr : Module.finrank ℝ E - 1 = n - 1 := by simp [E]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
      rw [smul_eq_mul, hfr, ← Real.rpow_natCast y (n - 1), hcast]
      calc y ^ ((n : ℝ) - 1) * (C * y ^ (-((n : ℝ) - 1)))
          = C * (y ^ ((n : ℝ) - 1) * y ^ (-((n : ℝ) - 1))) := by ring
        _ = C * 1 := by rw [← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero]
        _ = C := mul_one C
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun hcongr.symm
      measurableSet_Ioo
  refine hdom_ball.mono' ((continuous_pow 2).comp_aestronglyMeasurable hmeas.restrict.norm) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ξ _
  rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero]
  dsimp only [ψ]
  rw [invRpowLaplacianWeighted_def, ← SchwartzMap.fourier_coe, fourier_littlewoodPaleyDeltaZero,
    norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s),
    Real.norm_of_nonneg (χ.nonneg (x := (2 : ℝ) ^ (-k) * ‖ξ‖)), mul_pow, ← Real.rpow_two,
    ← Real.rpow_mul (by positivity)]
  have hexp : s * 2 = -((n : ℝ) - 1) := by dsimp only [s]; ring
  rw [hexp, Real.mul_rpow (by positivity) (norm_nonneg ξ)]
  have hχ_sq : χ ((2 : ℝ) ^ (-k) * ‖ξ‖) ^ 2 ≤ 1 := by
    have hle1 := χ.le_one (x := (2 : ℝ) ^ (-k) * ‖ξ‖)
    have hnn := χ.nonneg (x := (2 : ℝ) ^ (-k) * ‖ξ‖)
    nlinarith
  calc ((2 * Real.pi) ^ (-((n : ℝ) - 1)) * ‖ξ‖ ^ (-((n : ℝ) - 1))) *
        χ ((2 : ℝ) ^ (-k) * ‖ξ‖) ^ 2
      ≤ ((2 * Real.pi) ^ (-((n : ℝ) - 1)) * ‖ξ‖ ^ (-((n : ℝ) - 1))) * 1 :=
        mul_le_mul_of_nonneg_left hχ_sq (mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg ξ) _))
    _ = C * ‖ξ‖ ^ (-((n : ℝ) - 1)) := mul_one _

/-! ### 5. Non-Vacuity of the Dual Wave Strichartz Hypotheses -/

/-- **Non-vacuity of the dual Strichartz admissibility hypotheses.**
For every dimension `1 ≤ n`, there exists a nonzero space-time test function
`F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ` in `L^2_t L^1_x ∩ L^1_t \dot{H}^{-(n-1)/2}_x` with strictly
positive `L^2_t L^1_x` norm. -/
theorem exists_dual_wave_input_nonempty {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ,
      F ≠ 0 ∧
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
  have heMixed : eMixedLpNorm (F ∘ Prod.swap) 1 2 volume volume =
      eLpNorm (⇑h) 1 volume * eLpNorm (⇑f) 2 volume := by
    rw [eMixedLpNorm_swap]
    have hslice (t : ℝ) :
        eLpNorm (fun x : E ↦ F (t, x)) 1 volume = ‖f t‖ₑ * eLpNorm (⇑h) 1 volume := by
      have hfn : (fun x : E ↦ F (t, x)) = f t • (⇑h) := funext (hF_eq t)
      rw [hfn, eLpNorm_const_smul]
    simp_rw [hslice, mul_comm _ (eLpNorm (⇑h) 1 volume)]
    have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ ‖f t‖ₑ) volume :=
      f.continuous.aestronglyMeasurable.eNorm.aestronglyMeasurable
    rw [eLpNorm_const_mul_ennreal hf_meas, eLpNorm_eNorm _ f.continuous.aestronglyMeasurable,
      mul_comm]
  have hmixed_pos : 0 < mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume := by
    rw [mixedLpNorm_def, heMixed, ENNReal.toReal_mul, ← SchwartzMap.norm_toLp (f := h),
      ← SchwartzMap.norm_toLp (f := f)]
    exact mul_pos hh_pos hf_pos
  have hmixed_mem : MemMixedLp (F ∘ Prod.swap) 1 2 volume volume := by
    have hcont : Continuous (F ∘ Prod.swap) :=
      ((f.continuous.comp continuous_snd).mul (h.continuous.comp continuous_fst)).congr
        fun ⟨x, t⟩ ↦ (hF_eq t x).symm
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [heMixed]
    exact ENNReal.mul_lt_top (h.memLp 1 volume).eLpNorm_lt_top (f.memLp 2 volume).eLpNorm_lt_top
  have hh_mem := memLp_invRpowLaplacian_littlewoodPaleyDeltaZero hn χ 0
  have hweighted_eq (t : ℝ) :
      invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x)) =
        f t • invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h := by
    ext ξ
    have hfn : (fun x : E ↦ F (t, x)) = fun x : E ↦ f t * h x := funext (hF_eq t)
    rw [invRpowLaplacianWeighted_def, hfn, Real.fourier_eq]
    have hcongr : ∫ x : E, 𝐞 (-⟪x, ξ⟫) • (f t * h x) = f t * ∫ x : E, 𝐞 (-⟪x, ξ⟫) • h x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [hcongr, ← Real.fourier_eq, Pi.smul_apply, invRpowLaplacianWeighted_def, smul_eq_mul]
    ring
  refine ⟨F, hF_ne, hmixed_pos, hmixed_mem, ae_of_all _ fun t ↦ ?_, ?_⟩
  · rw [hweighted_eq t]
    exact hh_mem.const_smul (f t)
  · have hint_fn : (fun t : ℝ ↦
        (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x)))
          2 volume).toReal) =
        fun t : ℝ ↦ ‖f t‖ *
          (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) ⇑h) 2 volume).toReal := by
      ext t
      rw [hweighted_eq t, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
    rw [hint_fn]
    exact f.integrable.norm.mul_const _

end

end

end Papers.arxiv_2208_08822
