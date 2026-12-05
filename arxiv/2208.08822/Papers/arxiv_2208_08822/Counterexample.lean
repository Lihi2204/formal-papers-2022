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

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2208_08822.Duality
import Papers.arxiv_2208_08822.LittlewoodPaley
import Papers.arxiv_2208_08822.TravelingWave
import Papers.arxiv_2208_08822.WaveEquation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Deterministic Counterexample to High-Dimensional `L^2_t L^\infty_x` Wave Strichartz Estimates

This module formalizes Section 2 (the Fourier `n = 3` remark, the main counterexample for
`n ≥ 4`, and the real-valued reduction) of Cristian Gavrus, *A deterministic counterexample for
high dimensional $L^2 L^\infty$ Strichartz estimates for the Wave equation*
(`arXiv:2208.08822`, staged 2022-08-18; version number unavailable offline) inside
`namespace Papers.«arxiv-2208.08822»`.

Taking `F_k(t, x) = f(t) h_k(x - c t ω)` where `f(t) = exp(-π t²)`,
`h_k = littlewoodPaleyDeltaZero n χ k` approximates the Dirac mass `δ₀`, and `ω ∈ S^{n-1}` is a
unit direction, we:
1. Pass `k → ∞` via Fatou's lemma and decompose into polar and spherical slice coordinates on
   `S^{d+1}` (`n = d + 2`).
2. Derive contradictions for `n = 3` (`c = 1`, `θ ∈ (π/2, π)`) and for all `n ≥ 4` (`c = 2`,
   `θ ∈ (π/2, 2π/3)`), refuting `HasDualWaveStrichartz`.
3. Deduce via duality (`hasDualWaveStrichartz_of_hasWaveL2LInftyStrichartz`) that the complex
   homogeneous `L^2_t L^\infty_x` wave Strichartz estimate fails in `n = 3` and every `n ≥ 4`.
4. Transfer the refutation to real-valued Schwartz data (`HasRealWaveL2LInftyStrichartz`) by
   splitting any complex Schwartz datum into its real and imaginary parts.

## Main declarations

* `not_hasDualWaveStrichartz_three`: failure of the dual wave Strichartz estimate when `n = 3`
  using `c = 1`.
* `not_hasDualWaveStrichartz_of_four_le`: failure of the dual wave Strichartz estimate for every
  `4 ≤ n` using `c = 2`.
* `not_hasWaveL2LInftyStrichartz_three`, `not_hasWaveL2LInftyStrichartz_of_four_le`,
  `not_wave_strichartz_statementW`, `not_exists_uniform_waveL2LInftyStrichartz`: refutation of the
  complex homogeneous `L^2_t L^\infty_x` wave Strichartz estimate for `n = 3` and all `4 ≤ n`.
* `hasWaveL2LInftyStrichartz_two_mul_of_real`: real-to-complex Strichartz implication with constant
  `2 * C`.
* `not_hasRealWaveL2LInftyStrichartz_three`, `not_hasRealWaveL2LInftyStrichartz_of_four_le`,
  `not_real_wave_strichartz_statementW`: refutation of the real homogeneous `L^2_t L^\infty_x`
  wave Strichartz estimate for `n = 3` and all `4 ≤ n`.
-/

namespace Papers.arxiv_2208_08822

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real RealInnerProductSpace SchwartzMap

/-! ### 1. Passage to `k → ∞`, Polar-Slice Decomposition, and Dual Counterexamples -/

private def gaussianTimeProfile : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)

private lemma fourier_gaussianTimeProfile (η : ℝ) :
    𝓕 gaussianTimeProfile η = Complex.exp (-Real.pi * (η : ℂ) ^ 2) := by
  have hcoe : (gaussianTimeProfile : ℝ → ℂ) =
      fun x : ℝ ↦ Complex.exp (-Real.pi * (1 : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    have hsq : (‖x‖ : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
      rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [gaussianTimeProfile, SchwartzMap.gaussian_apply, hsq, mul_one]
  rw [SchwartzMap.fourier_coe, hcoe, fourier_gaussian_pi (b := (1 : ℂ)) (by norm_num)]
  simp [Complex.one_cpow]

private lemma lintegral_norm_fourier_gaussianTimeProfile_pos :
    0 < ∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2) := by
  have hmono : ∫⁻ η in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-2 * Real.pi)) ≤
      ∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2) := by
    refine le_trans (setLIntegral_mono' measurableSet_Ioo fun η hη ↦ ?_)
      (lintegral_mono_set Ioo_subset_Ioi_self)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [fourier_gaussianTimeProfile η, Complex.norm_exp]
    have hre : (-Real.pi * (η : ℂ) ^ 2).re = -Real.pi * η ^ 2 := by norm_cast
    rw [hre, ← Real.exp_nat_mul]
    have hexp_le : -2 * Real.pi ≤ (2 : ℕ) * (-Real.pi * η ^ 2) := by
      have hsq : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
      push_cast
      nlinarith [Real.pi_pos]
    exact Real.exp_le_exp.2 hexp_le
  refine lt_of_lt_of_le ?_ hmono
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.ofReal_pos]
  exact Real.exp_pos _

private lemma setLIntegral_Ioo_sub_inv_eq_top {b a : ℝ} (hab : b < a) :
    ∫⁻ s in Ioo b a, ENNReal.ofReal ((s - b)⁻¹) = ⊤ := by
  by_contra hne
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo b a)] fun s : ℝ ↦ (s - b)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact inv_nonneg.2 (sub_nonneg.2 hs.1.le)
  have hmeas : Measurable (fun s : ℝ ↦ (s - b)⁻¹) := (measurable_id.sub measurable_const).inv
  have hint_ioo : IntegrableOn (fun s : ℝ ↦ (s - b)⁻¹) (Ioo b a) volume :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).1 hne
  have hint_iv : IntervalIntegrable (fun s : ℝ ↦ (s - b)⁻¹) volume b a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le (by simp) (by simp)).2 hint_ioo
  rw [intervalIntegrable_sub_inv_iff] at hint_iv
  rcases hint_iv with rfl | hb_notMem
  · exact hab.ne rfl
  · exact hb_notMem left_mem_uIcc

private lemma dual_wave_fatou_bound {d : ℕ} {C : ℝ} (hStr : HasDualWaveStrichartz (d + 2) C)
    (χ : ContDiffBump (0 : ℝ)) (c : ℝ) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin (d + 2)),
        ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-((d : ℝ) + 1)) *
          ‖𝓕 gaussianTimeProfile
            (‖ξ‖ + c * ⟪EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ), ξ⟫)‖ ^ 2) ≤
      ENNReal.ofReal
        ((C * (‖(littlewoodPaleyDeltaZero (d + 2) χ 0).toLp 1 volume‖ *
          ‖gaussianTimeProfile.toLp 2 volume‖)) ^ 2) := by
  rw [hasDualWaveStrichartz_def] at hStr
  let E := EuclideanSpace ℝ (Fin (d + 2))
  let ω : E := EuclideanSpace.single (Fin.last (d + 1)) 1
  let f := gaussianTimeProfile
  let h (k : ℕ) := littlewoodPaleyDeltaZero (d + 2) χ (k : ℤ)
  let M : ℝ := C * (‖(littlewoodPaleyDeltaZero (d + 2) χ 0).toLp 1 volume‖ * ‖f.toLp 2 volume‖)
  have hn : 1 ≤ d + 2 := by omega
  let φ_fn (k : ℕ) (ξ : E) : ℂ :=
    invRpowLaplacianWeighted (-((((d + 2 : ℕ) : ℝ) - 1) / 2)) ⇑(h k) ξ *
      𝓕 f (‖ξ‖ + c * ⟪ω, ξ⟫)
  have hbound_k (k : ℕ) :
      ∫⁻ ξ : E, ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
    have hh_mem := memLp_invRpowLaplacian_littlewoodPaleyDeltaZero hn χ (k : ℤ)
    have hdual := hStr.2 (travelingWaveDatum (d + 2) f (h k) c ω)
      (memMixedLp_travelingWaveDatum (d + 2) f (h k) c ω)
      (ae_of_all _ (memLp_invRpow_travelingWaveDatum_slice f hh_mem c ω))
      (integrable_invRpow_norm_travelingWaveDatum f hh_mem c ω)
    rw [mixedLpNorm_travelingWaveDatum, norm_toLp_one_littlewoodPaleyDeltaZero (d + 2) χ (k : ℤ)]
      at hdual
    let v : Lp ℂ 2 (volume : Measure E) :=
      𝓕 (waveDualityIntegral (d + 2) (travelingWaveDatum (d + 2) f (h k) c ω))
    have hv_norm : ‖v‖ ≤ M := by simpa only [v, Lp.norm_fourier_eq] using hdual
    have hv_ae : ⇑v =ᵐ[volume] φ_fn k :=
      fourier_waveDualityIntegral_travelingWaveDatum f hh_mem c ω
    have heLp_eq : ∫⁻ ξ : E, ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2) = ENNReal.ofReal (‖v‖ ^ 2) := by
      have hsq : ∫⁻ ξ : E, ‖v ξ‖ₑ ^ (2 : ℝ) =
          (eLpNorm (⇑v) 2 (volume : Measure E)) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable v),
          ENNReal.toReal_ofNat, lintegral_rpow_eNorm_eq_rpow_eLpNorm' zero_lt_two]
      have hl : ∫⁻ ξ : E, ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2) = ∫⁻ ξ : E, ‖v ξ‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr_ae (hv_ae.mono fun ξ hξ ↦ ?_)
        dsimp only
        rw [hξ, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hl, hsq, ENNReal.rpow_two, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v),
        ← Lp.norm_def, ← ENNReal.ofReal_pow (norm_nonneg v)]
    rw [heLp_eq]
    exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [norm_nonneg v]) hv_norm)
  let g_lim (ξ : E) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-((d : ℝ) + 1)) * ‖𝓕 f (‖ξ‖ + c * ⟪ω, ξ⟫)‖ ^ 2)
  have hlim_inf (ξ : E) :
      liminf (fun k : ℕ ↦ ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2)) atTop = g_lim ξ := by
    have hpow_lim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖ξ‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const ‖ξ‖
    have hev_eq : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2) = g_lim ξ := by
      filter_upwards [hpow_lim (Metric.ball_mem_nhds 0 χ.rIn_pos)] with k hk
      have harg : (2 : ℝ) ^ (-(k : ℤ)) * ‖ξ‖ ∈ closedBall (0 : ℝ) χ.rIn := by
        rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
          at hk
        rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast,
          ← inv_pow, ← one_div]
        exact hk.le
      have hχ1 : χ ((2 : ℝ) ^ (-(k : ℤ)) * ‖ξ‖) = 1 := χ.one_of_mem_closedBall harg
      have hF : 𝓕 (⇑(h k)) ξ = 1 := by
        rw [← SchwartzMap.fourier_coe, fourier_littlewoodPaleyDeltaZero, hχ1, Complex.ofReal_one]
      have hexp : (-((((d + 2 : ℕ) : ℝ) - 1) / 2)) * 2 = -((d : ℝ) + 1) := by
        push_cast; ring
      dsimp only [φ_fn, g_lim]
      rw [invRpowLaplacianWeighted_def, hF, mul_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow, ← Real.rpow_two,
        ← Real.rpow_mul (by positivity), hexp]
    exact (tendsto_const_nhds.congr' (hev_eq.mono fun _ hk ↦ hk.symm)).liminf_eq
  have hmeas_k (k : ℕ) : Measurable (fun ξ : E ↦ ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2)) := by
    have h1 : Measurable (fun ξ : E ↦
        invRpowLaplacianWeighted (-((((d + 2 : ℕ) : ℝ) - 1) / 2)) ⇑(h k) ξ) := by
      simp only [invRpowLaplacianWeighted_def]
      refine (Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul continuous_norm).measurable.pow_const _)).mul ?_
      have hcont : Continuous (𝓕 (⇑(h k))) := by
        rw [← SchwartzMap.fourier_coe]; exact (𝓕 (h k)).continuous
      exact hcont.measurable
    have h2 : Continuous (fun ξ : E ↦ 𝓕 f (‖ξ‖ + c * ⟪ω, ξ⟫)) :=
      (𝓕 f).continuous.comp
        (continuous_norm.add (continuous_const.mul (continuous_const.inner continuous_id)))
    exact ((h1.mul h2.measurable).norm.pow_const 2).ennreal_ofReal
  calc ∫⁻ ξ : E, g_lim ξ
      = ∫⁻ ξ : E, liminf (fun k : ℕ ↦ ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2)) atTop := by
        congr 1 with ξ; exact (hlim_inf ξ).symm
    _ ≤ liminf (fun k : ℕ ↦ ∫⁻ ξ : E, ENNReal.ofReal (‖φ_fn k ξ‖ ^ 2)) atTop :=
        lintegral_liminf_le hmeas_k
    _ ≤ ENNReal.ofReal (M ^ 2) :=
        Filter.liminf_le_of_frequently_le' (Eventually.of_forall hbound_k).frequently

private lemma measurable_dualWaveInnerRay (d : ℕ) (c : ℝ) :
    Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 ↦
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile
        (r * (1 + c * ⟪EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ),
          (u : EuclideanSpace ℝ (Fin (d + 2)))⟫))‖ ^ 2)) := by
  let ω : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single (Fin.last (d + 1)) 1
  have hm : Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun r ↦
        ENNReal.ofReal (‖𝓕 gaussianTimeProfile (r * (1 + c * ⟪ω, (p.1 : _)⟫))‖ ^ 2)) p.2) := by
    refine Measurable.indicator ?_ (measurableSet_Ioi.preimage measurable_snd)
    refine (((𝓕 gaussianTimeProfile).continuous.comp (continuous_snd.mul (continuous_const.add
      (continuous_const.mul (continuous_const.inner
        (continuous_subtype_val.comp continuous_fst)))))).measurable.norm.pow_const
        2).ennreal_ofReal
  simpa only [lintegral_indicator measurableSet_Ioi] using hm.lintegral_prod_right'

private lemma polar_dualWave_eq (d : ℕ) (c : ℝ) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin (d + 2)),
        ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-((d : ℝ) + 1)) *
          ‖𝓕 gaussianTimeProfile
            (‖ξ‖ + c * ⟪EuclideanSpace.single (Fin.last (d + 1)) (1 : ℝ), ξ⟫)‖ ^ 2) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) *
        ∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
          ENNReal.ofReal (Real.cos s ^ d) *
            ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
              ∫⁻ r in Ioi (0 : ℝ),
                ENNReal.ofReal (‖𝓕 gaussianTimeProfile (r * (1 + c * Real.sin s))‖ ^ 2)) := by
  let E := EuclideanSpace ℝ (Fin (d + 2))
  let ω : E := EuclideanSpace.single (Fin.last (d + 1)) 1
  let f := gaussianTimeProfile
  let g_lim (ξ : E) : ℝ≥0∞ :=
    ENNReal.ofReal ((2 * Real.pi * ‖ξ‖) ^ (-((d : ℝ) + 1)) * ‖𝓕 f (‖ξ‖ + c * ⟪ω, ξ⟫)‖ ^ 2)
  let innerRay : sphere (0 : E) 1 → ℝ≥0∞ := fun u ↦
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 f (r * (1 + c * ⟪ω, (u : E)⟫))‖ ^ 2)
  have hdim : 0 < Module.finrank ℝ E := by simp [E]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) hdim
  have hg_lim_meas : Measurable g_lim :=
    (((continuous_const.mul continuous_norm).measurable.pow_const _).mul
      (((𝓕 f).continuous.comp (continuous_norm.add
        (continuous_const.mul (continuous_const.inner continuous_id)))).measurable.norm.pow_const
        2)).ennreal_ofReal
  have hinner_meas : Measurable innerRay := measurable_dualWaveInnerRay d c
  have hpolar : ∫⁻ ξ : E, g_lim ξ =
      ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) *
        ∫⁻ u : sphere (0 : E) 1, innerRay u ∂(volume : Measure E).toSphere := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := volume) hg_lim_meas,
      ← lintegral_const_mul _ hinner_meas]
    refine lintegral_congr fun u ↦ ?_
    have hu1 : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hr_eq : Set.EqOn
        (fun r : ℝ ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * g_lim (r • (u : E)))
        (fun r : ℝ ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) *
          ENNReal.ofReal (‖𝓕 f (r * (1 + c * ⟪ω, (u : E)⟫))‖ ^ 2))
        (Ioi 0) := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr_pos.le]
      have harg : ‖r • (u : E)‖ + c * ⟪ω, r • (u : E)⟫ = r * (1 + c * ⟪ω, (u : E)⟫) := by
        rw [hnorm, real_inner_smul_right]; ring
      have hfr : Module.finrank ℝ E - 1 = d + 1 := by simp [E]
      have hpow : r ^ (d + 1) * (2 * Real.pi * r) ^ (-((d : ℝ) + 1)) =
          (2 * Real.pi) ^ (-((d : ℝ) + 1)) := by
        rw [Real.mul_rpow (by positivity) hr_pos.le, ← Real.rpow_natCast r (d + 1),
          Nat.cast_add, Nat.cast_one, mul_left_comm, ← Real.rpow_add hr_pos, add_neg_cancel,
          Real.rpow_zero, mul_one]
      dsimp only [g_lim]
      rw [hfr, harg, ← ENNReal.ofReal_mul (pow_nonneg hr_pos.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      congr 1; rw [hnorm, ← mul_assoc, hpow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hr_eq]
    have hrmeas :
        Measurable (fun r : ℝ ↦ ENNReal.ofReal (‖𝓕 f (r * (1 + c * ⟪ω, (u : E)⟫))‖ ^ 2)) :=
      (((𝓕 f).continuous.comp (continuous_id.mul continuous_const)).measurable.norm.pow_const
        2).ennreal_ofReal
    exact lintegral_const_mul _ hrmeas
  rw [hpolar, lintegral_toSphere_fin_succ d hinner_meas]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  congr 1
  have hconst_η (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
      innerRay (sphereSlice η s) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 f (r * (1 + c * Real.sin s))‖ ^ 2) := by
    have hinn : ⟪ω, (sphereSlice η s : E)⟫ = Real.sin s := by
      dsimp only [ω]
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, sphereSlice_last]
    simp only [innerRay, hinn]
  simp_rw [hconst_η]
  rw [lintegral_const, mul_comm]

private lemma dual_wave_polar_slice_bound {d : ℕ} {C : ℝ} (hStr : HasDualWaveStrichartz (d + 2) C)
    (c : ℝ) {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_sub : I ⊆ Ioo (-Real.pi / 2) (Real.pi / 2)) (hI_pos : ∀ s ∈ I, 0 < 1 + c * Real.sin s) :
    ∫⁻ s in I, ENNReal.ofReal (Real.cos s ^ d * (1 + c * Real.sin s)⁻¹) ≠ ⊤ := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hfatou := (polar_dualWave_eq d c).symm.trans_le (dual_wave_fatou_bound hStr χ c)
  have hlow_I :
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
          (∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2)) *
          ∫⁻ s in I, ENNReal.ofReal (Real.cos s ^ d * (1 + c * Real.sin s)⁻¹) ≤
        ∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
          ENNReal.ofReal (Real.cos s ^ d) *
            ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
              ∫⁻ r in Ioi (0 : ℝ),
                ENNReal.ofReal
                  (‖𝓕 gaussianTimeProfile (r * (1 + c * Real.sin s))‖ ^ 2)) := by
    refine le_trans ?_ (lintegral_mono_set hI_sub)
    have hI_congr : Set.EqOn
        (fun s : ℝ ↦ ENNReal.ofReal (Real.cos s ^ d) *
          ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
            ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (‖𝓕 gaussianTimeProfile (r * (1 + c * Real.sin s))‖ ^ 2)))
        (fun s : ℝ ↦
          ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
            ∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2)) *
            ENNReal.ofReal (Real.cos s ^ d * (1 + c * Real.sin s)⁻¹))
        I := by
      intro s hs
      have ha_pos : 0 < 1 + c * Real.sin s := hI_pos s hs
      have hcos_nn : 0 ≤ Real.cos s :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hI_sub hs).1], (hI_sub hs).2.le⟩
      have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow
        (fun η : ℝ ↦ ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2)) ha_pos measurableSet_Ioi
        (S := Ioi 0) (T := Ioi 0) (fun r ↦ (mul_pos_iff_of_pos_left ha_pos).symm)
        Ioi_subset_Ici_self 0
      have hsub_clean :
          ∫⁻ r in Ioi (0 : ℝ),
              ENNReal.ofReal (‖𝓕 gaussianTimeProfile (r * (1 + c * Real.sin s))‖ ^ 2) =
            ENNReal.ofReal ((1 + c * Real.sin s)⁻¹) *
              ∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2) := by
        have hLHS : (fun r : ℝ ↦
            ENNReal.ofReal (‖𝓕 gaussianTimeProfile (r * (1 + c * Real.sin s))‖ ^ 2)) =
            fun r : ℝ ↦
              ENNReal.ofReal (‖𝓕 gaussianTimeProfile ((1 + c * Real.sin s) * r)‖ ^ 2) *
                ENNReal.ofReal (r ^ (0 : ℝ)) := by
          ext r; rw [mul_comm r, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
        have hRHS : (fun η : ℝ ↦ ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2)) =
            fun η : ℝ ↦ ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2) *
              ENNReal.ofReal (η ^ (0 : ℝ)) := by
          ext η; rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one]
        rw [hLHS, hsub, zero_add, Real.rpow_neg_one, ← hRHS]
      dsimp only
      rw [hsub_clean, ENNReal.ofReal_mul (pow_nonneg hcos_nn d)]
      ring
    rw [setLIntegral_congr_fun hI_meas hI_congr]
    have hs_meas : Measurable (fun s : ℝ ↦
        ENNReal.ofReal (Real.cos s ^ d * (1 + c * Real.sin s)⁻¹)) :=
      (((Real.continuous_cos.pow d).measurable).mul
        ((continuous_const.add (continuous_const.mul Real.continuous_sin)).measurable).inv
      ).ennreal_ofReal
    exact (lintegral_const_mul _ hs_meas).ge
  have hne_0 : ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) *
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
        ∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2)) ≠ 0 := by
    have h1 : ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).ne'
    have hnontriv : Nontrivial (EuclideanSpace ℝ (Fin (d + 1))) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
    have h2 : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ ≠ 0 :=
      (Measure.measure_univ_pos.2
        (Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))))).ne'
    exact mul_ne_zero h1 (mul_ne_zero h2 lintegral_norm_fourier_gaussianTimeProfile_pos.ne')
  intro htop
  have hprod_eq_top :
      ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) *
          ∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
            ENNReal.ofReal (Real.cos s ^ d) *
              ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
                ∫⁻ r in Ioi (0 : ℝ),
                  ENNReal.ofReal (‖𝓕 gaussianTimeProfile (r * (1 + c * Real.sin s))‖ ^ 2)) =
        ⊤ := by
    refine top_le_iff.1 ?_
    calc (⊤ : ℝ≥0∞)
        = (ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) *
            ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
              ∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2))) *
            ∫⁻ s in I, ENNReal.ofReal (Real.cos s ^ d * (1 + c * Real.sin s)⁻¹) := by
          rw [htop, ENNReal.mul_top hne_0]
      _ = ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) + 1))) *
            ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere univ *
              (∫⁻ η in Ioi (0 : ℝ), ENNReal.ofReal (‖𝓕 gaussianTimeProfile η‖ ^ 2)) *
              ∫⁻ s in I, ENNReal.ofReal (Real.cos s ^ d * (1 + c * Real.sin s)⁻¹)) := by
          simp only [mul_assoc]
      _ ≤ _ := by gcongr
  rw [hprod_eq_top] at hfatou
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hfatou)

/-- **Low-dimensional Fourier counterexample (`n = 3`).**
Even in dimension `n = 3`, the dual wave Strichartz estimate fails for every `C : ℝ` (seen by
taking `c = 1` and integrating near the null cone boundary). -/
theorem not_hasDualWaveStrichartz_three (C : ℝ) : ¬ HasDualWaveStrichartz 3 C := by
  intro hStr
  let b : ℝ := -Real.pi / 2
  let a : ℝ := -Real.pi / 2 + 1
  let I : Set ℝ := Ioo b a
  have hab : b < a := by dsimp only [b, a]; linarith
  have hI_sub : I ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    intro s hs
    dsimp only [I, b, a] at hs
    exact ⟨hs.1, lt_trans hs.2 (by linarith [Real.pi_gt_three])⟩
  have hI_pos : ∀ s ∈ I, 0 < 1 + 1 * Real.sin s := by
    intro s hs
    have hs_ioo := hI_sub hs
    have hlt : Real.sin (-(Real.pi / 2)) < Real.sin s :=
      Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨by linarith [hs_ioo.1], hs_ioo.2.le⟩ (by linarith [hs_ioo.1])
    rw [Real.sin_neg, Real.sin_pi_div_two] at hlt
    linarith
  have hbound : ∫⁻ s in I, ENNReal.ofReal ((s - b)⁻¹) ≤
      ENNReal.ofReal (Real.pi / 4) *
        ∫⁻ s in I, ENNReal.ofReal (Real.cos s ^ 1 * (1 + 1 * Real.sin s)⁻¹) := by
    have hmeas :
        Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.cos s ^ 1 * (1 + 1 * Real.sin s)⁻¹)) :=
      (((Real.continuous_cos.pow 1).measurable).mul
        ((continuous_const.add (continuous_const.mul Real.continuous_sin)).measurable).inv
      ).ennreal_ofReal
    rw [← lintegral_const_mul _ hmeas]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set u : ℝ := s - b
    have hu_pos : 0 < u := sub_pos.2 hs.1
    have hu_lt1 : u < 1 := by dsimp only [I, b, a] at hs; dsimp only [u, b]; linarith [hs.1, hs.2]
    have hu_le_half : u ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hcos_eq : Real.cos s = Real.sin u := by
      have hs_eq : s = u + (-Real.pi / 2) := by dsimp only [u, b]; ring
      rw [hs_eq, ← Real.sin_add_pi_div_two]
      congr 1; ring
    have hsin_eq : 1 + 1 * Real.sin s = 2 * Real.sin (u / 2) ^ 2 := by
      have hs_eq : s = u + (-Real.pi / 2) := by dsimp only [u, b]; ring
      rw [one_mul, hs_eq]
      have hneg : Real.sin (u + -Real.pi / 2) = -Real.cos u := by
        have h1 : Real.cos u = Real.sin (u + Real.pi / 2) := (Real.sin_add_pi_div_two u).symm
        have h2 : u + -Real.pi / 2 = (u + Real.pi / 2) - Real.pi := by ring
        rw [h2, Real.sin_sub_pi, h1]
      have harg2 : 2 * (u / 2) = u := by ring
      rw [hneg, Real.sin_sq_eq_half_sub, harg2]; ring
    have hcos_lb : (2 / Real.pi) * u ≤ Real.cos s := by
      rw [hcos_eq]; exact Real.mul_le_sin hu_pos.le hu_le_half
    have hden_ub : 1 + 1 * Real.sin s ≤ u ^ 2 / 2 := by
      rw [hsin_eq]
      have hsin_le : Real.sin (u / 2) ≤ u / 2 := Real.sin_le (by positivity)
      have hsin_nn : 0 ≤ Real.sin (u / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
      nlinarith [sq_nonneg (u / 2 - Real.sin (u / 2))]
    have hinv_lb : (u ^ 2 / 2)⁻¹ ≤ (1 + 1 * Real.sin s)⁻¹ :=
      (inv_le_inv₀ (by positivity) (hI_pos s hs)).2 hden_ub
    calc u⁻¹ = (Real.pi / 4) * (((2 / Real.pi) * u) * (u ^ 2 / 2)⁻¹) := by
          field_simp [hu_pos.ne', Real.pi_ne_zero]; norm_num
      _ ≤ (Real.pi / 4) * (Real.cos s ^ 1 * (1 + 1 * Real.sin s)⁻¹) := by
          rw [pow_one]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hcos_lb hinv_lb (inv_nonneg.2 (by positivity))
              (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(hI_sub hs).1], (hI_sub hs).2.le⟩))
            (by positivity)
  have hfin := dual_wave_polar_slice_bound (d := 1) hStr 1 measurableSet_Ioo hI_sub hI_pos
  have htop : ∫⁻ s in I, ENNReal.ofReal ((s - b)⁻¹) = ⊤ := setLIntegral_Ioo_sub_inv_eq_top hab
  rw [htop, top_le_iff, ENNReal.mul_eq_top] at hbound
  rcases hbound with ⟨_, h_top⟩ | ⟨h_top, _⟩
  · exact hfin h_top
  · exact ENNReal.ofReal_ne_top h_top

/-- **Dual counterexample in dimensions `n ≥ 4`.** For every dimension `4 ≤ n` and every
constant `C : ℝ`, the dual wave Strichartz estimate `HasDualWaveStrichartz n C` fails. -/
theorem not_hasDualWaveStrichartz_of_four_le {n : ℕ} (hn : 4 ≤ n) (C : ℝ) :
    ¬ HasDualWaveStrichartz n C := by
  intro hStr
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 2 := ⟨n - 2, by omega⟩
  let b : ℝ := -Real.pi / 6
  let I : Set ℝ := Ioo b 0
  have hb0 : b < 0 := by dsimp only [b]; linarith [Real.pi_pos]
  have hI_sub : I ⊆ Ioo (-Real.pi / 2) (Real.pi / 2) := by
    intro s hs
    dsimp only [I, b] at hs
    exact ⟨by linarith [Real.pi_pos, hs.1], lt_trans hs.2 (by linarith [Real.pi_pos])⟩
  have hI_pos : ∀ s ∈ I, 0 < 1 + 2 * Real.sin s := by
    intro s hs
    have hs_ioo := hI_sub hs
    have hs_b : -(Real.pi / 6) < s := by dsimp only [I, b] at hs; linarith [hs.1]
    have hlt : Real.sin (-(Real.pi / 6)) < Real.sin s :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hs_ioo.1], hs_ioo.2.le⟩ hs_b
    rw [Real.sin_neg, Real.sin_pi_div_six] at hlt
    linarith
  let K : ℝ := 2 * 2 ^ d
  have hK_pos : 0 < K := by positivity
  have hbound : ∫⁻ s in I, ENNReal.ofReal ((s - b)⁻¹) ≤
      ENNReal.ofReal K *
        ∫⁻ s in I, ENNReal.ofReal (Real.cos s ^ d * (1 + 2 * Real.sin s)⁻¹) := by
    have hmeas :
        Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.cos s ^ d * (1 + 2 * Real.sin s)⁻¹)) :=
      (((Real.continuous_cos.pow d).measurable).mul
        ((continuous_const.add (continuous_const.mul Real.continuous_sin)).measurable).inv
      ).ennreal_ofReal
    rw [← lintegral_const_mul _ hmeas]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
    rw [← ENNReal.ofReal_mul hK_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcos_lb : (1 / 2 : ℝ) ≤ Real.cos s := by
      have hanti := Real.strictAntiOn_cos.antitoneOn
      have hneg_s : -s ∈ Icc (0 : ℝ) Real.pi := by
        dsimp only [I, b] at hs
        exact ⟨by linarith [hs.2], by linarith [hs.1, Real.pi_pos]⟩
      have hpi6 : Real.pi / 6 ∈ Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hle : Real.cos (Real.pi / 6) ≤ Real.cos (-s) := by
        refine hanti hneg_s hpi6 ?_
        dsimp only [I, b] at hs; linarith [hs.1]
      rw [Real.cos_neg, Real.cos_pi_div_six] at hle
      have hsqrt3 : (1 : ℝ) ≤ √3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hcos_pow_lb : (1 / 2 : ℝ) ^ d ≤ Real.cos s ^ d :=
      pow_le_pow_left₀ (by norm_num) hcos_lb d
    have hden_ub : 1 + 2 * Real.sin s ≤ 2 * (s - b) := by
      have hsin_eq : 1 + 2 * Real.sin s = 2 * (Real.sin s - Real.sin (-Real.pi / 6)) := by
        rw [neg_div, Real.sin_neg, Real.sin_pi_div_six]; ring
      have hlip := Real.abs_sin_sub_sin_le s (-Real.pi / 6)
      have habs : |s - -Real.pi / 6| = s - b := by
        dsimp only [I, b] at hs ⊢; rw [abs_of_nonneg (by linarith [hs.1])]
      rw [hsin_eq]
      calc 2 * (Real.sin s - Real.sin (-Real.pi / 6))
          ≤ 2 * |Real.sin s - Real.sin (-Real.pi / 6)| := by gcongr; exact le_abs_self _
        _ ≤ 2 * |s - -Real.pi / 6| := by gcongr
        _ = 2 * (s - b) := by rw [habs]
    have hinv_lb : (2 * (s - b))⁻¹ ≤ (1 + 2 * Real.sin s)⁻¹ :=
      (inv_le_inv₀ (mul_pos two_pos (sub_pos.2 hs.1)) (hI_pos s hs)).2 hden_ub
    calc (s - b)⁻¹ = K * ((1 / 2 : ℝ) ^ d * (2 * (s - b))⁻¹) := by
          dsimp only [K]
          have hsb : s - b ≠ 0 := (sub_pos.2 hs.1).ne'
          field_simp [hsb]; rw [← mul_pow]; norm_num
      _ ≤ K * (Real.cos s ^ d * (1 + 2 * Real.sin s)⁻¹) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul hcos_pow_lb hinv_lb
              (inv_nonneg.2 (mul_pos two_pos (sub_pos.2 hs.1)).le)
              (pow_nonneg
                (Real.cos_nonneg_of_mem_Icc
                  ⟨by linarith [(hI_sub hs).1], (hI_sub hs).2.le⟩) d))
            hK_pos.le
  have hfin := dual_wave_polar_slice_bound hStr 2 measurableSet_Ioo hI_sub hI_pos
  have htop : ∫⁻ s in I, ENNReal.ofReal ((s - b)⁻¹) = ⊤ := setLIntegral_Ioo_sub_inv_eq_top hb0
  rw [htop, top_le_iff, ENNReal.mul_eq_top] at hbound
  rcases hbound with ⟨_, h_top⟩ | ⟨h_top, _⟩
  · exact hfin h_top
  · exact ENNReal.ofReal_ne_top h_top

/-! ### 2. Refutation of Complex and Real `L^2_t L^\infty_x` Wave Strichartz Estimates -/

/-- **Low-dimensional counterexample (`n = 3`).**
No constant `C : ℝ` satisfies the homogeneous `L^2_t L^\infty_x` wave Strichartz estimate in
dimension `n = 3`. -/
theorem not_hasWaveL2LInftyStrichartz_three (C : ℝ) : ¬ HasWaveL2LInftyStrichartz 3 C :=
  fun hW ↦ not_hasDualWaveStrichartz_three C
    (hasDualWaveStrichartz_of_hasWaveL2LInftyStrichartz (by omega) hW)

/-- **Counterexample for every dimension `n ≥ 4`.**
For every `4 ≤ n` and every `C : ℝ`, the homogeneous `L^2_t L^\infty_x` wave Strichartz estimate
`HasWaveL2LInftyStrichartz n C` is false. -/
theorem not_hasWaveL2LInftyStrichartz_of_four_le {n : ℕ} (hn : 4 ≤ n) (C : ℝ) :
    ¬ HasWaveL2LInftyStrichartz n C :=
  fun hW ↦ not_hasDualWaveStrichartz_of_four_le hn C
    (hasDualWaveStrichartz_of_hasWaveL2LInftyStrichartz (by omega) hW)

/-- **Failure of the homogeneous `L^2_t L^\infty_x` wave Strichartz estimate for `n ≥ 4`.**
There does not exist a family of constants `C(n)` for which `HasWaveL2LInftyStrichartz n (C(n))`
holds across all dimensions `4 ≤ n`. -/
theorem not_wave_strichartz_statementW :
    ¬ (∀ n : ℕ, 4 ≤ n → ∃ C : ℝ, HasWaveL2LInftyStrichartz n C) :=
  fun h ↦
    let ⟨C, hC⟩ := h 4 (le_refl 4)
    not_hasWaveL2LInftyStrichartz_of_four_le (le_refl 4) C hC

/-- **Failure of any dimension-uniform constant for `n ≥ 4`.**
There does not exist a uniform constant `C : ℝ` valid for `HasWaveL2LInftyStrichartz n C`
across all `4 ≤ n`. -/
theorem not_exists_uniform_waveL2LInftyStrichartz :
    ¬ (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → HasWaveL2LInftyStrichartz n C) :=
  fun ⟨C, hC⟩ ↦
    not_hasWaveL2LInftyStrichartz_of_four_le (le_refl 4) C (hC 4 (le_refl 4))

private lemma halfWaveSol_add_smul {n : ℕ}
    (w₁ w₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (a : ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfWaveSol (w₁ + a • w₂) t x = halfWaveSol w₁ t x + a • halfWaveSol w₂ t x := by
  let E := EuclideanSpace ℝ (Fin n)
  let ph (ξ : E) : ℂ :=
    𝐞 ⟪ξ, x⟫ • Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)
  have hint (w : 𝓢(E, ℂ)) : Integrable (fun ξ : E ↦ ph ξ * 𝓕 w ξ) volume := by
    refine (𝓕 w).integrable.norm.mono ?_ (ae_of_all _ fun ξ ↦ ?_)
    · exact (((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_norm)).mul
            continuous_const))).mul (𝓕 w).continuous).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _), Circle.norm_smul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  have hpt (w : 𝓢(E, ℂ)) : halfWaveSol w t x = ∫ ξ : E, ph ξ * 𝓕 w ξ := by
    rw [halfWaveSol_def, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [ph, Circle.smul_def, smul_eq_mul, mul_assoc]
  rw [hpt (w₁ + a • w₂), hpt w₁, hpt w₂, smul_eq_mul, ← integral_const_mul,
    ← integral_add (hint w₁) ((hint w₂).const_mul a)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hF : 𝓕 (w₁ + a • w₂) ξ = 𝓕 w₁ ξ + a * 𝓕 w₂ ξ := by
    rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_add, map_smul,
      add_apply, smul_apply, SchwartzMap.fourierTransformCLM_apply,
      SchwartzMap.fourierTransformCLM_apply, smul_eq_mul]
  dsimp only
  rw [hF]
  ring

private lemma fourier_conj_schwartz {n : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦ starRingEnd ℂ (u x)) ξ =
      starRingEnd ℂ (𝓕 u (-ξ)) := by
  rw [Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, map_mul, ← Complex.exp_conj]
  congr 1
  simp only [Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  push_cast
  ring

private lemma integrable_fourierChar_mul_schwartz {n : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪x, ξ⟫) • u x) volume := by
  refine u.integrable.norm.mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
      u.continuous).aestronglyMeasurable
  · rw [Circle.norm_smul, Real.norm_of_nonneg (norm_nonneg _)]

private lemma integrable_fourierChar_mul_conj_schwartz {n : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 𝐞 (-⟪x, ξ⟫) • starRingEnd ℂ (u x)) volume := by
  refine u.integrable.norm.mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
      (continuous_star.comp u.continuous)).aestronglyMeasurable
  · rw [Circle.norm_smul, Complex.norm_conj, Real.norm_of_nonneg (norm_nonneg _)]

private lemma fourier_reSchwartz_norm_le {n : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 ((u.postcompCLM Complex.reCLM).postcompCLM Complex.ofRealCLM) ξ‖ ≤
      (1 / 2) * (‖𝓕 u ξ‖ + ‖𝓕 u (-ξ)‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  let w₁ : 𝓢(E, ℂ) := (u.postcompCLM Complex.reCLM).postcompCLM Complex.ofRealCLM
  have hfun : (⇑w₁ : E → ℂ) =
      fun x : E ↦ (1 / 2 : ℂ) * (u x + starRingEnd ℂ (u x)) := by
    ext x
    simp only [w₁, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    rw [Complex.add_conj (u x)]
    push_cast
    ring
  have hcongr : ∫ x : E, 𝐞 (-⟪x, ξ⟫) • ((1 / 2 : ℂ) * (u x + starRingEnd ℂ (u x))) =
      (1 / 2 : ℂ) * ((∫ x : E, 𝐞 (-⟪x, ξ⟫) • u x) +
        (∫ x : E, 𝐞 (-⟪x, ξ⟫) • starRingEnd ℂ (u x))) := by
    have hpt : (fun x : E ↦ 𝐞 (-⟪x, ξ⟫) • ((1 / 2 : ℂ) * (u x + starRingEnd ℂ (u x)))) =
        fun x : E ↦ (1 / 2 : ℂ) * (𝐞 (-⟪x, ξ⟫) • u x + 𝐞 (-⟪x, ξ⟫) • starRingEnd ℂ (u x)) := by
      ext x; simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hpt, integral_const_mul, integral_add (integrable_fourierChar_mul_schwartz u ξ)
      (integrable_fourierChar_mul_conj_schwartz u ξ)]
  have hFu : ∫ x : E, 𝐞 (-⟪x, ξ⟫) • u x = 𝓕 u ξ := (Real.fourier_eq _ _).symm
  have hFu_conj : ∫ x : E, 𝐞 (-⟪x, ξ⟫) • starRingEnd ℂ (u x) = starRingEnd ℂ (𝓕 u (-ξ)) :=
    (Real.fourier_eq _ _).symm.trans (fourier_conj_schwartz u ξ)
  have hF : 𝓕 w₁ ξ = (1 / 2 : ℂ) * (𝓕 u ξ + starRingEnd ℂ (𝓕 u (-ξ))) := by
    rw [SchwartzMap.fourier_coe, hfun, Real.fourier_eq, hcongr, hFu, hFu_conj]
  change ‖𝓕 w₁ ξ‖ ≤ _
  rw [hF, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  gcongr
  exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])

private lemma fourier_imSchwartz_norm_le {n : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖𝓕 ((u.postcompCLM Complex.imCLM).postcompCLM Complex.ofRealCLM) ξ‖ ≤
      (1 / 2) * (‖𝓕 u ξ‖ + ‖𝓕 u (-ξ)‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  let w₂ : 𝓢(E, ℂ) := (u.postcompCLM Complex.imCLM).postcompCLM Complex.ofRealCLM
  have hfun : (⇑w₂ : E → ℂ) =
      fun x : E ↦ (-(1 / 2 : ℂ) * Complex.I) * (u x - starRingEnd ℂ (u x)) := by
    ext x
    simp only [w₂, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.imCLM_apply]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [Complex.sub_conj (u x)]
    push_cast
    linear_combination ((u x).im : ℂ) * hI2
  have hcongr : ∫ x : E, 𝐞 (-⟪x, ξ⟫) •
        ((-(1 / 2 : ℂ) * Complex.I) * (u x - starRingEnd ℂ (u x))) =
      (-(1 / 2 : ℂ) * Complex.I) * ((∫ x : E, 𝐞 (-⟪x, ξ⟫) • u x) -
        (∫ x : E, 𝐞 (-⟪x, ξ⟫) • starRingEnd ℂ (u x))) := by
    have hpt : (fun x : E ↦ 𝐞 (-⟪x, ξ⟫) •
          ((-(1 / 2 : ℂ) * Complex.I) * (u x - starRingEnd ℂ (u x)))) =
        fun x : E ↦ (-(1 / 2 : ℂ) * Complex.I) *
          (𝐞 (-⟪x, ξ⟫) • u x - 𝐞 (-⟪x, ξ⟫) • starRingEnd ℂ (u x)) := by
      ext x; simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hpt, integral_const_mul, integral_sub (integrable_fourierChar_mul_schwartz u ξ)
      (integrable_fourierChar_mul_conj_schwartz u ξ)]
  have hFu : ∫ x : E, 𝐞 (-⟪x, ξ⟫) • u x = 𝓕 u ξ := (Real.fourier_eq _ _).symm
  have hFu_conj : ∫ x : E, 𝐞 (-⟪x, ξ⟫) • starRingEnd ℂ (u x) = starRingEnd ℂ (𝓕 u (-ξ)) :=
    (Real.fourier_eq _ _).symm.trans (fourier_conj_schwartz u ξ)
  have hF : 𝓕 w₂ ξ =
      (-(1 / 2 : ℂ) * Complex.I) * (𝓕 u ξ - starRingEnd ℂ (𝓕 u (-ξ))) := by
    rw [SchwartzMap.fourier_coe, hfun, Real.fourier_eq, hcongr, hFu, hFu_conj]
  change ‖𝓕 w₂ ξ‖ ≤ _
  rw [hF, norm_mul, norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
    Complex.norm_I, mul_one]
  gcongr
  exact (norm_sub_le _ _).trans_eq (by rw [Complex.norm_conj])

private lemma homSobolevNorm_le_of_fourier_symm_bound {n : ℕ}
    (u w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (hF : ∀ ξ : EuclideanSpace ℝ (Fin n), ‖𝓕 w ξ‖ ≤ (1 / 2) * (‖𝓕 u ξ‖ + ‖𝓕 u (-ξ)‖)) :
    Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (w.toLp 2) ≤
      Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let s : ℝ := ((n : ℝ) - 1) / 2
  let Φu : E → ℂ := invRpowLaplacianWeighted s ⇑u
  let Φw : E → ℂ := invRpowLaplacianWeighted s ⇑w
  have hu_eq : (u.memLp 2 volume).toLp ⇑u = u.toLp 2 := rfl
  have hw_eq : (w.memLp 2 volume).toLp ⇑w = w.toLp 2 := rfl
  rw [← hw_eq, ← hu_eq,
    ← eLpNorm_invRpowLaplacianWeighted_eq_homSobolevNorm s w.integrable (w.memLp 2 volume),
    ← eLpNorm_invRpowLaplacianWeighted_eq_homSobolevNorm s u.integrable (u.memLp 2 volume)]
  have hΦu_meas : AEStronglyMeasurable Φu volume := by
    have hΦu_eq : Φu = fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * 𝓕 (⇑u) ξ :=
      funext (invRpowLaplacianWeighted_def s ⇑u)
    rw [hΦu_eq]
    have hpow : Measurable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul continuous_norm).measurable.pow_const s)
    exact (hpow.mul (𝓕 u).continuous.measurable).aestronglyMeasurable
  have hΦw_meas : AEStronglyMeasurable Φw volume := by
    have hΦw_eq : Φw = fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ) * 𝓕 (⇑w) ξ :=
      funext (invRpowLaplacianWeighted_def s ⇑w)
    rw [hΦw_eq]
    have hpow : Measurable (fun ξ : E ↦ (((2 * Real.pi * ‖ξ‖) ^ s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_const.mul continuous_norm).measurable.pow_const s)
    exact (hpow.mul (𝓕 w).continuous.measurable).aestronglyMeasurable
  have hΦu_ne_top : eLpNorm Φu 2 volume ≠ ⊤ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hzero : Φu = 0 := by
        ext ξ
        have hξ0 : ξ = 0 := Subsingleton.elim ξ 0
        dsimp only [Φu]
        rw [invRpowLaplacianWeighted_def, hξ0]
        simp [s]
      simp [hzero]
    · have hs_nn : 0 ≤ s := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
        dsimp only [s]; linarith
      have hmem := SchwartzMap.memHomSobolev_of_nonneg hs_nn u
      rw [← hu_eq,
        ← memLp_invRpowLaplacianWeighted_iff_memHomSobolev s u.integrable (u.memLp 2 volume)]
        at hmem
      exact hmem.eLpNorm_ne_top
  have hpt (ξ : E) : ‖Φw ξ‖ ≤ (1 / 2 : ℝ) * ‖Φu ξ‖ + (1 / 2 : ℝ) * ‖Φu (-ξ)‖ := by
    have hwt_nn : 0 ≤ (2 * Real.pi * ‖ξ‖) ^ s := Real.rpow_nonneg (by positivity) _
    have h1 : ‖Φw ξ‖ = (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 w ξ‖ := by
      dsimp only [Φw]
      rw [invRpowLaplacianWeighted_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hwt_nn, SchwartzMap.fourier_coe]
    have h2 : ‖Φu ξ‖ = (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 u ξ‖ := by
      dsimp only [Φu]
      rw [invRpowLaplacianWeighted_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hwt_nn, SchwartzMap.fourier_coe]
    have h3 : ‖Φu (-ξ)‖ = (2 * Real.pi * ‖ξ‖) ^ s * ‖𝓕 u (-ξ)‖ := by
      dsimp only [Φu]
      rw [invRpowLaplacianWeighted_def, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hwt_nn, SchwartzMap.fourier_coe]
    rw [h1, h2, h3]
    have hmul := mul_le_mul_of_nonneg_left (hF ξ) hwt_nn
    linarith
  have hΦu_neg_meas : AEStronglyMeasurable (fun ξ : E ↦ Φu (-ξ)) volume :=
    hΦu_meas.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure E))
  have hneg_norm : eLpNorm (fun ξ : E ↦ ‖Φu (-ξ)‖) 2 volume = eLpNorm Φu 2 volume := by
    rw [eLpNorm_norm _ hΦu_neg_meas, show (fun ξ : E ↦ Φu (-ξ)) = Φu ∘ Neg.neg from rfl,
      eLpNorm_comp_measurePreserving hΦu_meas (Measure.measurePreserving_neg (volume : Measure E))]
  have heLp_le : eLpNorm Φw 2 volume ≤ eLpNorm Φu 2 volume := by
    calc eLpNorm Φw 2 volume
        ≤ eLpNorm (fun ξ : E ↦ (1 / 2 : ℝ) * ‖Φu ξ‖ + (1 / 2 : ℝ) * ‖Φu (-ξ)‖) 2 volume :=
          eLpNorm_mono_real hΦw_meas hpt
      _ ≤ eLpNorm (fun ξ : E ↦ (1 / 2 : ℝ) * ‖Φu ξ‖) 2 volume +
            eLpNorm (fun ξ : E ↦ (1 / 2 : ℝ) * ‖Φu (-ξ)‖) 2 volume :=
          eLpNorm_add_le one_le_two
      _ = ‖(1 / 2 : ℝ)‖ₑ * eLpNorm (fun ξ : E ↦ ‖Φu ξ‖) 2 volume +
            ‖(1 / 2 : ℝ)‖ₑ * eLpNorm (fun ξ : E ↦ ‖Φu (-ξ)‖) 2 volume := by
          rw [show (fun ξ : E ↦ (1 / 2 : ℝ) * ‖Φu ξ‖) = (1 / 2 : ℝ) • fun ξ : E ↦ ‖Φu ξ‖ from rfl,
            show (fun ξ : E ↦ (1 / 2 : ℝ) * ‖Φu (-ξ)‖) =
              (1 / 2 : ℝ) • fun ξ : E ↦ ‖Φu (-ξ)‖ from rfl,
            eLpNorm_const_smul, eLpNorm_const_smul]
      _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) * eLpNorm Φu 2 volume := by
          rw [eLpNorm_norm _ hΦu_meas, hneg_norm, Real.eNorm_eq_ofReal (by norm_num), add_mul]
      _ = eLpNorm Φu 2 volume := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  exact ENNReal.toReal_mono hΦu_ne_top heLp_le

/-- **Real-to-complex Strichartz transfer.** If the homogeneous `L^2_t L^\infty_x` wave Strichartz
estimate holds for all real-valued Schwartz initial data with constant `C`, then it holds for all
complex-valued Schwartz initial data with constant `2 * C`. -/
theorem hasWaveL2LInftyStrichartz_two_mul_of_real {n : ℕ} {C : ℝ}
    (hR : HasRealWaveL2LInftyStrichartz n C) :
    HasWaveL2LInftyStrichartz n (2 * C) := by
  rw [hasRealWaveL2LInftyStrichartz_def] at hR
  rw [hasWaveL2LInftyStrichartz_def]
  refine ⟨mul_pos two_pos hR.1, fun u ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin n)
  let s : ℝ := ((n : ℝ) - 1) / 2
  let uRe : 𝓢(E, ℝ) := u.postcompCLM Complex.reCLM
  let uIm : 𝓢(E, ℝ) := u.postcompCLM Complex.imCLM
  let w₁ : 𝓢(E, ℂ) := uRe.postcompCLM Complex.ofRealCLM
  let w₂ : 𝓢(E, ℂ) := uIm.postcompCLM Complex.ofRealCLM
  have hw₁_est :
      eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol w₁ p.2 p.1) ∞ 2 volume volume ≤
        ENNReal.ofReal (C * Lp.homSobolevNorm s (w₁.toLp 2 volume)) :=
    hR.2 uRe
  have hw₂_est :
      eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol w₂ p.2 p.1) ∞ 2 volume volume ≤
        ENNReal.ofReal (C * Lp.homSobolevNorm s (w₂.toLp 2 volume)) :=
    hR.2 uIm
  have hu_decomp : u = w₁ + Complex.I • w₂ := by
    ext x
    simp only [w₁, w₂, uRe, uIm, add_apply, smul_apply,
      SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]
    have hri := (Complex.re_add_im (u x)).symm
    linear_combination hri
  have hw₁_sob : Lp.homSobolevNorm s (w₁.toLp 2 volume) ≤ Lp.homSobolevNorm s (u.toLp 2 volume) :=
    homSobolevNorm_le_of_fourier_symm_bound u w₁ (fourier_reSchwartz_norm_le u)
  have hw₂_sob : Lp.homSobolevNorm s (w₂.toLp 2 volume) ≤ Lp.homSobolevNorm s (u.toLp 2 volume) :=
    homSobolevNorm_le_of_fourier_symm_bound u w₂ (fourier_imSchwartz_norm_le u)
  have hsol_eq : (fun p : E × ℝ ↦ halfWaveSol u p.2 p.1) =
      (fun p : E × ℝ ↦ halfWaveSol w₁ p.2 p.1) +
        (Complex.I • fun p : E × ℝ ↦ halfWaveSol w₂ p.2 p.1) := by
    ext p
    rw [hu_decomp, halfWaveSol_add_smul]
    rfl
  have hstep1 :
      eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol u p.2 p.1) ∞ 2 volume volume ≤
        ENNReal.ofReal (C * Lp.homSobolevNorm s (w₁.toLp 2 volume)) +
          ENNReal.ofReal (C * Lp.homSobolevNorm s (w₂.toLp 2 volume)) := by
    calc eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol u p.2 p.1) ∞ 2 volume volume
        ≤ eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol w₁ p.2 p.1) ∞ 2 volume volume +
            eMixedLpNorm (Complex.I • fun p : E × ℝ ↦ halfWaveSol w₂ p.2 p.1)
              ∞ 2 volume volume := by
          rw [hsol_eq]
          exact eMixedLpNorm_add_le le_top one_le_two
            ((aestronglyMeasurable_halfWaveSol w₁).add
              ((aestronglyMeasurable_halfWaveSol w₂).const_smul Complex.I))
      _ = eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol w₁ p.2 p.1) ∞ 2 volume volume +
            eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol w₂ p.2 p.1) ∞ 2 volume volume := by
          rw [eMixedLpNorm_const_smul Complex.I (aestronglyMeasurable_halfWaveSol w₂),
            ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (C * Lp.homSobolevNorm s (w₁.toLp 2 volume)) +
            ENNReal.ofReal (C * Lp.homSobolevNorm s (w₂.toLp 2 volume)) :=
          add_le_add hw₁_est hw₂_est
  have hstep2 :
      ENNReal.ofReal (C * Lp.homSobolevNorm s (w₁.toLp 2 volume)) +
          ENNReal.ofReal (C * Lp.homSobolevNorm s (w₂.toLp 2 volume)) ≤
        ENNReal.ofReal ((2 * C) * Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2 volume)) := by
    calc ENNReal.ofReal (C * Lp.homSobolevNorm s (w₁.toLp 2 volume)) +
            ENNReal.ofReal (C * Lp.homSobolevNorm s (w₂.toLp 2 volume))
        ≤ ENNReal.ofReal (C * Lp.homSobolevNorm s (u.toLp 2 volume)) +
            ENNReal.ofReal (C * Lp.homSobolevNorm s (u.toLp 2 volume)) :=
          add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw₁_sob hR.1.le))
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw₂_sob hR.1.le))
      _ = ENNReal.ofReal ((2 * C) * Lp.homSobolevNorm (((n : ℝ) - 1) / 2) (u.toLp 2 volume)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hR.1.le (Lp.homSobolevNorm_nonneg _ _))
            (mul_nonneg hR.1.le (Lp.homSobolevNorm_nonneg _ _))]
          dsimp only [s]; congr 1; ring
  exact hstep1.trans hstep2

/-- **Real-valued counterexample in dimension `n = 3`.**
No constant `C : ℝ` satisfies the homogeneous `L^2_t L^\infty_x` wave Strichartz estimate on
real-valued Schwartz initial data in dimension `n = 3`. -/
theorem not_hasRealWaveL2LInftyStrichartz_three (C : ℝ) :
    ¬ HasRealWaveL2LInftyStrichartz 3 C :=
  fun hR ↦ not_hasWaveL2LInftyStrichartz_three (2 * C)
    (hasWaveL2LInftyStrichartz_two_mul_of_real hR)

/-- **Real-valued counterexample in dimensions `n ≥ 4`.**
For every `4 ≤ n` and every `C : ℝ`, the homogeneous `L^2_t L^\infty_x` wave Strichartz estimate
fails even when restricted to real-valued Schwartz initial data. -/
theorem not_hasRealWaveL2LInftyStrichartz_of_four_le {n : ℕ} (hn : 4 ≤ n) (C : ℝ) :
    ¬ HasRealWaveL2LInftyStrichartz n C :=
  fun hR ↦ not_hasWaveL2LInftyStrichartz_of_four_le hn (2 * C)
    (hasWaveL2LInftyStrichartz_two_mul_of_real hR)

/-- **Failure of the real homogeneous `L^2_t L^\infty_x` wave Strichartz estimate for `n ≥ 4`.**
There does not exist a family of constants `C(n)` for which `HasRealWaveL2LInftyStrichartz n (C(n))`
holds across all dimensions `4 ≤ n`. -/
theorem not_real_wave_strichartz_statementW :
    ¬ (∀ n : ℕ, 4 ≤ n → ∃ C : ℝ, HasRealWaveL2LInftyStrichartz n C) :=
  fun h ↦
    let ⟨C, hC⟩ := h 4 (le_refl 4)
    not_hasRealWaveL2LInftyStrichartz_of_four_le (le_refl 4) C hC

/-- **Failure of any dimension-uniform constant for real data and `n ≥ 4`.**
There does not exist a uniform constant `C : ℝ` valid for `HasRealWaveL2LInftyStrichartz n C`
across all `4 ≤ n`. -/
theorem not_exists_uniform_realWaveL2LInftyStrichartz :
    ¬ (∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → HasRealWaveL2LInftyStrichartz n C) :=
  fun ⟨C, hC⟩ ↦
    not_hasRealWaveL2LInftyStrichartz_of_four_le (le_refl 4) C (hC 4 (le_refl 4))

end

end

end Papers.arxiv_2208_08822
