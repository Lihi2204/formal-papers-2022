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

public import Papers.arxiv_2208_08822.AnnulusCutoff
public import Papers.arxiv_2208_08822.Defs

import PaperLib.Analysis.UnboundedOperator.EuclideanLaplacian
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2208_08822.LittlewoodPaley
import Papers.arxiv_2208_08822.WaveEquation
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Duality Between Homogeneous `L^2_t L^\infty_x` and Dual Wave Strichartz Estimates

This module formalizes the duality implication
`HasWaveL2LInftyStrichartz n C → HasDualWaveStrichartz n C` from Section 2 of Cristian Gavrus,
*A deterministic counterexample for high dimensional $L^2 L^\infty$ Strichartz estimates for
the Wave equation* (`arXiv:2208.08822`, staged 2022-08-18; version number unavailable offline)
inside `namespace Papers.«arxiv-2208.08822»`:

* `inner_halfWavePropagator_waveRieszSlice_eq`: pointwise duality identity equating
  `⟪(annulusFreqCut n χ r R φ).toLp 2 volume, halfWavePropagator ℂ (-t) (waveRieszSlice n g)⟫_ℂ`
  with `∫ x, star (halfWaveSol u t x) * g x` for `u = annulusRieszPreimage n χ r R φ`.
* `hasDualWaveStrichartz_of_hasWaveL2LInftyStrichartz`: the duality theorem showing
  `HasWaveL2LInftyStrichartz n C → HasDualWaveStrichartz n C` for all `1 ≤ n`.
-/

namespace Papers.arxiv_2208_08822

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real RealInnerProductSpace SchwartzMap

/-- **Pointwise duality identity.** For `0 < r < R`, any `φ : 𝓢(ℝⁿ, ℂ)` with smoothed preimage
`u = annulusRieszPreimage n χ r R φ`, and any `g ∈ L¹(ℝⁿ)` with `|D|^{-(n-1)/2} g ∈ L²(ℝⁿ)`,
`⟪(annulusFreqCut n χ r R φ).toLp 2 volume, halfWavePropagator ℂ (-t) (waveRieszSlice n g)⟫_ℂ =`
`∫ x, star (halfWaveSol u t x) * g x`. -/
theorem inner_halfWavePropagator_waveRieszSlice_eq {n : ℕ} (χ : ContDiffBump (0 : ℝ))
    (r R : ℝ) (hr : 0 < r) (hrR : r < R) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg_int : Integrable g volume)
    (hg_mem : MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) g) 2 volume)
    (t : ℝ) :
    ⟪(annulusFreqCut n χ r R φ).toLp 2 volume,
        TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n g)⟫_ℂ =
      ∫ x : EuclideanSpace ℝ (Fin n),
        star (halfWaveSol (annulusRieszPreimage n χ r R φ) t x) * g x := by
  let E := EuclideanSpace ℝ (Fin n)
  let φ_cut := annulusFreqCut n χ r R φ
  let u := annulusRieszPreimage n χ r R φ
  rw [← Lp.inner_fourier_eq, L2.inner_def]
  have hae : (fun ξ : E ↦
        ⟪(𝓕 (φ_cut.toLp 2 volume) : Lp ℂ 2 (volume : Measure E)) ξ,
          (𝓕 (TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n g)) :
            Lp ℂ 2 (volume : Measure E)) ξ⟫_ℂ) =ᵐ[volume]
      fun ξ : E ↦
        star (Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ) *
          𝓕 g ξ := by
    filter_upwards [(𝓕 φ_cut : 𝓢(E, ℂ)).coeFn_toLp 2 volume,
      TauCeti.coeFn_fourier_halfWavePropagator (F := ℂ) (-t) (waveRieszSlice n g),
      fourier_waveRieszSlice hg_mem] with ξ h1 h2 h3
    rw [SchwartzMap.toLp_fourier_eq, h1, h2, h3, invRpowLaplacianWeighted_def]
    simp only [RCLike.inner_apply, RCLike.star_def, smul_eq_mul]
    dsimp only [φ_cut, u]
    rw [fourier_annulusFreqCut n χ r R hr hrR, fourier_annulusRieszPreimage n χ r R hr hrR]
    have hconj_exp :
        starRingEnd ℂ (Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((2 * Real.pi * (-t) * ‖ξ‖ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
        Complex.ofReal_neg]
      ring
    simp only [map_mul, Complex.conj_ofReal, hconj_exp]
    ring
  rw [integral_congr_ae hae]
  have hexpand : (fun ξ : E ↦
        star (Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ) * 𝓕 g ξ) =
      fun ξ : E ↦ ∫ x : E,
        star (𝐞 ⟪ξ, x⟫ •
          (Complex.exp (((2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u ξ)) * g x := by
    ext ξ
    rw [Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, star_mul, Complex.star_def]
    have hchar :
        starRingEnd ℂ (Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((2 * Real.pi * (-⟪x, ξ⟫) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
        Complex.ofReal_neg, real_inner_comm ξ x]
      ring
    rw [hchar]
    ring
  rw [hexpand]
  have hint_prod : Integrable (fun p : E × E ↦
        star (𝐞 ⟪p.1, p.2⟫ •
          (Complex.exp (((2 * Real.pi * t * ‖p.1‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u p.1)) * g p.2)
      (volume.prod volume) := by
    have hmeas_left : Continuous (fun p : E × E ↦
        star (𝐞 ⟪p.1, p.2⟫ •
          (Complex.exp (((2 * Real.pi * t * ‖p.1‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u p.1))) := by
      refine continuous_star.comp ((Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_snd)).smul ?_)
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_norm.comp continuous_fst))).mul continuous_const)).mul
        ((𝓕 u).continuous.comp continuous_fst)
    have hmeas : AEStronglyMeasurable (fun p : E × E ↦
        star (𝐞 ⟪p.1, p.2⟫ •
          (Complex.exp (((2 * Real.pi * t * ‖p.1‖ : ℝ) : ℂ) * Complex.I) * 𝓕 u p.1)) * g p.2)
        (volume.prod volume) :=
      hmeas_left.aestronglyMeasurable.mul
        (hg_int.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hmaj : Integrable (fun p : E × E ↦ ‖𝓕 u p.1‖ * ‖g p.2‖) (volume.prod volume) :=
      ((𝓕 u).integrable.norm).mul_prod hg_int.norm
    refine hmaj.mono' hmeas (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_star, Circle.norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_mul_const, halfWaveSol_def, Real.fourierInv_eq]
  simp only [RCLike.star_def, integral_conj]
  dsimp only [u]

private lemma aestronglyMeasurable_of_memMixedLp_swap {n : ℕ}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hF : MemMixedLp (F ∘ Prod.swap) 1 2 volume volume) :
    AEStronglyMeasurable F (volume.prod volume) := by
  have heq : F = (F ∘ Prod.swap) ∘ Prod.swap := by
    ext ⟨t, x⟩; rfl
  rw [heq]
  exact hF.aestronglyMeasurable.comp_measurePreserving Measure.measurePreserving_swap

private lemma ae_integrable_slice_of_memMixedLp {n : ℕ}
    {F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hF : MemMixedLp (F ∘ Prod.swap) 1 2 volume volume) :
    ∀ᵐ t : ℝ ∂volume, Integrable (fun x ↦ F (t, x)) volume := by
  have heLp_lt : ∀ᵐ t : ℝ ∂volume,
      eLpNorm (fun x ↦ F (t, x)) 1 volume < (⊤ : ℝ≥0∞) := by
    let g : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (fun x ↦ F (t, x)) 1 volume
    have hg_meas : AEStronglyMeasurable g volume := hF.aestronglyMeasurable.eLpNorm_prod_left
    have hg_eLp : eLpNorm g 2 volume < (⊤ : ℝ≥0∞) := by
      simpa [g, eMixedLpNorm_swap] using hF.eMixedLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg_meas] at hg_eLp
    have hpow_ne : ∫⁻ t : ℝ, ‖g t‖ₑ ^ (2 : ℝ) ∂volume ≠ (⊤ : ℝ≥0∞) := by
      rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' zero_lt_two]
      exact (ENNReal.rpow_lt_top_of_nonneg zero_le_two hg_eLp.ne).ne
    have hlt_pow : ∀ᵐ t : ℝ ∂volume, ‖g t‖ₑ ^ (2 : ℝ) < (⊤ : ℝ≥0∞) :=
      ae_lt_top' (hg_meas.eNorm.pow_const _) hpow_ne
    filter_upwards [hlt_pow] with t ht
    rw [eNorm_eq_self] at ht
    by_contra hnot
    simp only [not_lt, top_le_iff] at hnot
    dsimp only [g] at ht
    rw [hnot, ENNReal.top_rpow_of_pos zero_lt_two] at ht
    exact lt_irrefl (⊤ : ℝ≥0∞) ht
  filter_upwards [heLp_lt] with t hlt
  exact memLp_one_iff_integrable.1 (memLp_iff.2 hlt)

private lemma integrable_dualIntegrand {n : ℕ} {F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hF_mixed : MemMixedLp (F ∘ Prod.swap) 1 2 volume volume)
    (hF_mem : ∀ᵐ t : ℝ,
      MemLp (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x))) 2 volume)
    (hF_int : Integrable (fun t : ℝ ↦
      (eLpNorm (invRpowLaplacianWeighted (-(((n : ℝ) - 1) / 2)) (fun x ↦ F (t, x)))
        2 volume).toReal) volume)
    (hn : 1 ≤ n) :
    Integrable (fun t : ℝ ↦
      TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n (fun x ↦ F (t, x)))) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let G : ℝ → Lp ℂ 2 (volume : Measure E) :=
    fun t ↦ TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n (fun x ↦ F (t, x)))
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hF_meas := aestronglyMeasurable_of_memMixedLp_swap hF_mixed
  have hF_slice := ae_integrable_slice_of_memMixedLp hF_mixed
  have hweak_cut : ∀ (r R : ℝ) (φ : 𝓢(E, ℂ)), 0 < r → r < R →
      AEStronglyMeasurable (fun t : ℝ ↦
        ⟪(annulusFreqCut n χ r R φ).toLp 2 volume, G t⟫_ℂ) volume := by
    intro r R φ hr hrR
    let u := annulusRieszPreimage n χ r R φ
    have hprod_meas : AEStronglyMeasurable
        (fun p : ℝ × E ↦ star (halfWaveSol u p.1 p.2) * F p) (volume.prod volume) :=
      (((continuous_star.comp (continuous_halfWaveSol u)).aestronglyMeasurable).mul hF_meas)
    have hint_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ ∫ x : E, star (halfWaveSol u t x) * F (t, x)) volume :=
      hprod_meas.integral_prod_right'
    refine hint_meas.congr ?_
    filter_upwards [hF_slice, hF_mem] with t ht_int ht_mem
    exact (inner_halfWavePropagator_waveRieszSlice_eq χ r R hr hrR φ ht_int ht_mem t).symm
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure E)) :=
    MeasureTheory.separableSpace_lp_two_volume E
  have hweak_all : ∀ v : Lp ℂ 2 (volume : Measure E),
      AEStronglyMeasurable (fun t : ℝ ↦ ⟪v, G t⟫_ℂ) volume := by
    intro v
    have hv : v ∈ closure { ψ : Lp ℂ 2 (volume : Measure E) |
        ∃ (r R : ℝ) (φ : 𝓢(E, ℂ)),
          0 < r ∧ r < R ∧ ψ = (annulusFreqCut n χ r R φ).toLp 2 volume } :=
      (dense_annulusFreqCut hn χ).closure_eq.symm ▸ mem_univ v
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 hv
    have hseq_meas : ∀ k : ℕ,
        AEStronglyMeasurable (fun t : ℝ ↦ ⟪seq k, G t⟫_ℂ) volume := by
      intro k
      obtain ⟨r, R, φ, hr, hrR, hseq⟩ := hseq_mem k
      rw [hseq]
      exact hweak_cut r R φ hr hrR
    refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (ae_of_all _ fun t ↦ ?_)
    exact hseq_lim.inner tendsto_const_nhds
  have hG_meas : AEStronglyMeasurable G volume :=
    TauCeti.aestronglyMeasurable_iff_forall_inner.2 hweak_all
  refine hF_int.mono' hG_meas ?_
  filter_upwards [hF_mem] with t ht_mem
  change ‖TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n (fun x ↦ F (t, x)))‖ ≤ _
  rw [TauCeti.norm_phasePropagator_apply, norm_waveRieszSlice ht_mem]

/-- **Main Duality Theorem.** If `1 ≤ n` and the homogeneous `L^2_t L^\infty_x` wave Strichartz
estimate `HasWaveL2LInftyStrichartz n C` holds, then `HasDualWaveStrichartz n C` holds with the
exact same constant `C`. -/
theorem hasDualWaveStrichartz_of_hasWaveL2LInftyStrichartz {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    (hW : HasWaveL2LInftyStrichartz n C) : HasDualWaveStrichartz n C := by
  rw [hasWaveL2LInftyStrichartz_def] at hW
  rw [hasDualWaveStrichartz_def]
  let E := EuclideanSpace ℝ (Fin n)
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨hW.1, fun F hF_mixed hF_mem hF_int ↦ ?_⟩
  have hG_int := integrable_dualIntegrand hF_mixed hF_mem hF_int hn
  have hF_slice := ae_integrable_slice_of_memMixedLp hF_mixed
  let y : Lp ℂ 2 (volume : Measure E) := waveDualityIntegral n F
  let M : ℝ := C * mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume
  have hM_nn : 0 ≤ M := mul_nonneg hW.1.le (mixedLpNorm_nonneg _ _ _ _ _)
  have hpair_cut : ∀ (r R : ℝ) (φ : 𝓢(E, ℂ)), 0 < r → r < R →
      ‖⟪(annulusFreqCut n χ r R φ).toLp 2 volume, y⟫_ℂ‖ ≤
        M * ‖(annulusFreqCut n χ r R φ).toLp 2 volume‖ := by
    intro r R φ hr hrR
    let φ_cut := annulusFreqCut n χ r R φ
    let u := annulusRieszPreimage n χ r R φ
    have hinner_eq :
        ⟪φ_cut.toLp 2 volume, y⟫_ℂ = ∫ t : ℝ, ∫ x : E, star (halfWaveSol u t x) * F (t, x) := by
      have hcomm := (innerSL ℂ (φ_cut.toLp 2 volume)).integral_comp_comm hG_int
      have hy_def : y = ∫ t : ℝ, TauCeti.halfWavePropagator ℂ (-t)
          (waveRieszSlice n (fun x ↦ F (t, x))) :=
        waveDualityIntegral_def n F
      rw [← hy_def] at hcomm
      have hinner_comm : ⟪φ_cut.toLp 2 volume, y⟫_ℂ =
          ∫ t : ℝ, ⟪φ_cut.toLp 2 volume,
            TauCeti.halfWavePropagator ℂ (-t) (waveRieszSlice n (fun x ↦ F (t, x)))⟫_ℂ := by
        simpa using hcomm.symm
      rw [hinner_comm]
      refine integral_congr_ae ?_
      filter_upwards [hF_slice, hF_mem] with t ht_int ht_mem
      exact inner_halfWavePropagator_waveRieszSlice_eq χ r R hr hrR φ ht_int ht_mem t
    let U : E × ℝ → ℂ := fun p ↦ star (halfWaveSol u p.2 p.1)
    have hU_meas : AEStronglyMeasurable U (volume.prod volume) :=
      (continuous_star.comp (continuous_halfWaveSol u)).comp
        continuous_swap |>.aestronglyMeasurable
    have hU_eMixed : eMixedLpNorm U ∞ 2 volume volume =
        eMixedLpNorm (fun p : E × ℝ ↦ halfWaveSol u p.2 p.1) ∞ 2 volume volume := by
      simp only [eMixedLpNorm_def, U]
      congr 1 with t
      refine eLpNorm_congr_eNorm_ae ?_ ?_
        (ae_of_all _ fun x ↦ by rw [← ofReal_norm, ← ofReal_norm, norm_star])
      · exact ((continuous_star.comp (continuous_halfWaveSol u)).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact ((continuous_halfWaveSol u).comp
          (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hU_lt : eMixedLpNorm U ∞ 2 volume volume < ⊤ := by
      rw [hU_eMixed]
      exact (hW.2 u).trans_lt ENNReal.ofReal_lt_top
    have hU_mem : MemMixedLp U ∞ 2 volume volume := ⟨hU_meas, hU_lt⟩
    have hprod_int : Integrable (fun p : E × ℝ ↦ U p * (F ∘ Prod.swap) p) (volume.prod volume) :=
      hU_mem.integrable_mul hF_mixed
    have hprod_swap : Integrable (fun p : ℝ × E ↦ star (halfWaveSol u p.1 p.2) * F p)
        (volume.prod volume) :=
      hprod_int.swap.congr (ae_of_all _ fun ⟨t, x⟩ ↦ rfl)
    have hswap : ∫ t : ℝ, ∫ x : E, star (halfWaveSol u t x) * F (t, x) =
        ∫ p : E × ℝ, U p * (F ∘ Prod.swap) p := by
      rw [← integral_prod _ hprod_swap, ← integral_prod_swap]
      rfl
    have hU_bd : mixedLpNorm U ∞ 2 volume volume ≤ C * ‖φ_cut.toLp 2 volume‖ := by
      rw [mixedLpNorm_def, hU_eMixed]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW.2 u)).trans_eq ?_
      rw [← homSobolevNorm_annulusRieszPreimage n χ r R hr hrR φ, ENNReal.toReal_ofReal]
      exact mul_nonneg hW.1.le (Lp.homSobolevNorm_nonneg _ _)
    rw [hinner_eq, hswap]
    calc ‖∫ p : E × ℝ, U p * (F ∘ Prod.swap) p‖
        ≤ ∫ p : E × ℝ, ‖U p * (F ∘ Prod.swap) p‖ := norm_integral_le_integral_norm _
      _ = mixedLpNorm (fun p : E × ℝ ↦ U p * (F ∘ Prod.swap) p) 1 1 volume volume := by
          have heq1 : ∫ p : E × ℝ, ‖U p * (F ∘ Prod.swap) p‖ =
              lpNorm (fun p : E × ℝ ↦ U p * (F ∘ Prod.swap) p) 1 (volume.prod volume) :=
            (lpNorm_one_eq_integral_norm hprod_int.aestronglyMeasurable).symm
          rw [heq1, ← mixedLpNorm_eq_lpNorm_prod hprod_int.aestronglyMeasurable 1]
      _ ≤ mixedLpNorm U ∞ 2 volume volume * mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume :=
          mixedLpNorm_mul_le hU_mem hF_mixed
      _ ≤ (C * ‖φ_cut.toLp 2 volume‖) * mixedLpNorm (F ∘ Prod.swap) 1 2 volume volume := by
          exact mul_le_mul_of_nonneg_right hU_bd (mixedLpNorm_nonneg _ _ _ _ _)
      _ = M * ‖φ_cut.toLp 2 volume‖ := by
          dsimp only [M]
          ring
  have hpair_all : ∀ v : Lp ℂ 2 (volume : Measure E), ‖⟪v, y⟫_ℂ‖ ≤ M * ‖v‖ := by
    have hclosed : IsClosed { v : Lp ℂ 2 (volume : Measure E) | ‖⟪v, y⟫_ℂ‖ ≤ M * ‖v‖ } :=
      isClosed_le ((continuous_id.inner continuous_const).norm)
        (continuous_const.mul continuous_norm)
    have hsub : { ψ : Lp ℂ 2 (volume : Measure E) |
          ∃ (r R : ℝ) (φ : 𝓢(E, ℂ)),
            0 < r ∧ r < R ∧ ψ = (annulusFreqCut n χ r R φ).toLp 2 volume } ⊆
        { v : Lp ℂ 2 (volume : Measure E) | ‖⟪v, y⟫_ℂ‖ ≤ M * ‖v‖ } := by
      rintro _ ⟨r, R, φ, hr, hrR, rfl⟩
      exact hpair_cut r R φ hr hrR
    have hmem := hclosed.closure_subset_iff.2 hsub
    rw [(dense_annulusFreqCut hn χ).closure_eq] at hmem
    intro v
    exact hmem (mem_univ v)
  have hy2 := hpair_all y
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg y), sq] at hy2
  change ‖y‖ ≤ M
  by_cases hy0 : y = 0
  · rw [hy0, norm_zero]
    exact hM_nn
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    exact (mul_le_mul_iff_left₀ hy_pos).1 hy2

end

end

end Papers.arxiv_2208_08822
