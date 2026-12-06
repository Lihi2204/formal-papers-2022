module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Younus Bhat, Aamir Hamid Dar, Didar
   Urynbassarova, Altyn Urynbassarova, "Quadratic phase wave packet transform", arXiv:2202.12942
   (v1), https://arxiv.org/abs/2202.12942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Moyal
public import Papers.arxiv_2202_12942.Defs

/-!
# Classical Fourier, Wavelet, Windowed Fourier, and Quadratic-Phase Wavelet Preliminaries

This module formalizes Subsections 2.1–2.4 and 2.6 of `main.tex`
(`arXiv:2202.12942v1`), *"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir
Hamid Dar, Didar Urynbassarova, and Altyn Urynbassarova, under standard Lean axioms.

## Main declarations

* Fourier and continuous wavelet transforms: `paperFourier_eq_fourier`,
  `paperFourier_eq_angularFourierCLM`, `paperFourier_eq_bochnerFourier`,
  `cwtFun_eq_integral_dilateWavelet`.
* Windowed Fourier transform and inversion: `wftFun_eq_stftFun`, `wft_toLp_eq_wftFun`,
  `wft_eq_integral`, `wftSynthesisFun`, `wftSynthesisFun_wft_ae_eq`,
  `wftSynthesisFun_wft_eq_of_continuous`.
* Wave packet transform and wavelet dilation `L^p` norm scaling:
  `wptFun_eq_wftFun_unscaled`, `wptFun_eq_wftFun_dilate`, `wptFun_eq_paperFourier`,
  `eLpNorm_unscaledDilateWavelet_translate`, `eLpNorm_dilateWavelet_translate`,
  `eLpNorm_dilateWavelet_translate_ennreal`, `memLp_dilateWavelet_translate_iff`.
* Quadratic-phase wavelets and continuous quadratic-phase wavelet transform:
  `eLpNorm_qpwFun`, `eLpNorm_qpwFun_two`, `memLp_qpwFun_iff`, `memLp_qpwFun`, `qpwLp`,
  `coeFn_qpwLp`, `norm_qpwLp`, `cqpwt`, `cqpwt_eq_integral`, `cqpwt_toLp_eq_cqpwtFun`.

## Source correspondence

Corresponds to Subsections 2.1–2.4 and 2.6 (`\label{sec 2}`) of
`main.tex` (`arXiv:2202.12942v1`):

* `\eqref{ft}`: `paperFourier_eq_fourier`, `paperFourier_eq_angularFourierCLM`,
  `paperFourier_eq_bochnerFourier`.
* `\eqref{cwt}`: `cwtFun_eq_integral_dilateWavelet`.
* `\eqref{wft}`, `\eqref{iwft}`: `wftFun_eq_stftFun`, `wft_toLp_eq_wftFun`, `wft_eq_integral`,
  `wftSynthesisFun`, `wftSynthesisFun_wft_ae_eq`, `wftSynthesisFun_wft_eq_of_continuous`.
* `\eqref{wpt}`, `\label{lem11}`: `wptFun_eq_wftFun_unscaled`, `wptFun_eq_wftFun_dilate`,
  `wptFun_eq_paperFourier`, `eLpNorm_unscaledDilateWavelet_translate`,
  `eLpNorm_dilateWavelet_translate`, `eLpNorm_dilateWavelet_translate_ennreal`,
  `memLp_dilateWavelet_translate_iff`.
* `\eqref{cqpwt}`, `\label{psi}`: `eLpNorm_qpwFun`, `eLpNorm_qpwFun_two`, `memLp_qpwFun_iff`,
  `memLp_qpwFun`, `qpwLp`, `coeFn_qpwLp`, `norm_qpwLp`, `cqpwt`, `cqpwt_eq_integral`,
  `cqpwt_toLp_eq_cqpwtFun`.

See `README.md#formalization-notes` for details on the extraneous factor `b` in Eq. (2.4)
and the `α^{-1/2}` normalization of `ψ_α` in Eq. (2.5) and Lemma 2.1.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_neg_I_ofReal (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]

/-! ### Classical Fourier, CWT, and WFT Identities -/

/-- Comparison between `paperFourier` and Mathlib's `Real.fourierIntegral` (`𝓕`). -/
theorem paperFourier_eq_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    paperFourier f ξ = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 f) (ξ / (2 * Real.pi)) := by
  rw [paperFourier_def, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm (f t), RCLike.inner_apply, conj_trivial]
  congr 2
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- Agreement of `paperFourier` with `MeasureTheory.angularFourierCLM` on Schwartz functions. -/
theorem paperFourier_eq_angularFourierCLM (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    paperFourier (f : ℝ → ℂ) ξ = MeasureTheory.angularFourierCLM f ξ := by
  rw [paperFourier_def, MeasureTheory.angularFourierCLM_apply, Module.finrank_self, pow_one]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; congr 2; rw [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Agreement of `paperFourier` with `MeasureTheory.bochnerFourier` on `ℝ`. -/
theorem paperFourier_eq_bochnerFourier (f : ℝ → ℂ) (ξ : ℝ) :
    paperFourier f ξ = MeasureTheory.bochnerFourier f ξ := by
  rw [paperFourier_def, MeasureTheory.bochnerFourier_def, Module.finrank_self, Nat.cast_one,
    Complex.real_smul]
  congr 1
  · have hreal : (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg Real.two_pi_pos.le]; congr 1; ring
    exact_mod_cast hreal
  · refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm (f t), RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring

/-- Expressing `cwtFun` directly as the inner-product integral against `dilateWavelet α ψ (· - β)`.
-/
theorem cwtFun_eq_integral_dilateWavelet (ψ f : ℝ → ℂ) (β α : ℝ) :
    cwtFun ψ f β α = ∫ t : ℝ, f t * star (dilateWavelet α ψ (t - β)) := by
  rw [cwtFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [dilateWavelet_apply, star_mul', ← Complex.ofReal_inv, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Agreement of `wftFun` with `Gabor.Euclidean.stftFun` at frequency `ξ / (2π)`. -/
theorem wftFun_eq_stftFun (φ f : ℝ → ℂ) (ξ β : ℝ) :
    wftFun φ f ξ β = Gabor.Euclidean.stftFun φ f β (ξ / (2 * Real.pi)) := by
  rw [wftFun_def, Gabor.Euclidean.stftFun_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; congr 2; rw [RCLike.inner_apply, conj_trivial]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- Agreement of `wft` on `MemLp.toLp` classes with `wftFun`. -/
theorem wft_toLp_eq_wftFun {φ f : ℝ → ℂ} (hφ : MemLp φ 2 volume) (hf : MemLp f 2 volume)
    (ξ β : ℝ) : wft (hφ.toLp φ) (hf.toLp f) ξ β = wftFun φ f ξ β := by
  rw [wft_def, Gabor.Euclidean.stft_toLp_eq_stftFun hφ hf, wftFun_eq_stftFun]

/-- Integral representation of `wft` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem wft_eq_integral (φ f : Lp ℂ 2 (volume : Measure ℝ)) (ξ β : ℝ) :
    wft φ f ξ β = ∫ t : ℝ, (f : ℝ → ℂ) t * star ((φ : ℝ → ℂ) (t - β)) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
  rw [wft_def, Gabor.Euclidean.stft_eq_integral]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; congr 2; rw [RCLike.inner_apply, conj_trivial]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-! ### Windowed Fourier Transform Inversion -/

/-- Pointwise angular-frequency synthesis integral
`∫ q : ℝ × ℝ, G q.1 q.2 * exp(i q.1 t) * ψ (t - q.2)` for the windowed Fourier transform. -/
def wftSynthesisFun (ψ : ℝ → ℂ) (G : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, G q.1 q.2 * Complex.exp (Complex.I * (q.1 : ℂ) * (t : ℂ)) * ψ (t - q.2)

/-- Definitional unfolding of `wftSynthesisFun`. -/
theorem wftSynthesisFun_def (ψ : ℝ → ℂ) (G : ℝ → ℝ → ℂ) (t : ℝ) :
    wftSynthesisFun ψ G t =
      ∫ q : ℝ × ℝ, G q.1 q.2 * Complex.exp (Complex.I * (q.1 : ℂ) * (t : ℂ)) * ψ (t - q.2) := by
  rfl

/-- Pointwise evaluation of `wftSynthesisFun`. -/
@[simp, grind =]
theorem wftSynthesisFun_apply (ψ : ℝ → ℂ) (G : ℝ → ℝ → ℂ) (t : ℝ) :
    wftSynthesisFun ψ G t =
      ∫ q : ℝ × ℝ, G q.1 q.2 * Complex.exp (Complex.I * (q.1 : ℂ) * (t : ℂ)) * ψ (t - q.2) := by
  rfl

private lemma map_scaleSwap_volume {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun p : ℝ × ℝ ↦ (c * p.2, p.1)) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal |c|⁻¹ • (volume : Measure (ℝ × ℝ)) := by
  have hcomp : (fun p : ℝ × ℝ ↦ (c * p.2, p.1)) =
      Prod.map (c * ·) id ∘ Prod.swap := rfl
  have hmeas_c : Measurable (Prod.map (c * ·) (id : ℝ → ℝ)) :=
    (measurable_const_mul c).prodMap measurable_id
  rw [hcomp, ← Measure.map_map hmeas_c measurable_swap, Measure.volume_eq_prod,
    Measure.measurePreserving_swap.map_eq, ← Measure.map_prod_map _ _
      (measurable_const_mul c) measurable_id, Measure.map_id, Real.map_volume_mul_left hc,
    abs_inv, Measure.prod_smul_left, ← Measure.volume_eq_prod]

private lemma integrable_stft_of_integrable_wft {φ f : Lp ℂ 2 (volume : Measure ℝ)}
    (hint : Integrable (fun q : ℝ × ℝ ↦ wft φ f q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    Integrable (fun p : ℝ × ℝ ↦ Gabor.Euclidean.stft φ f p.1 p.2)
      (volume : Measure (ℝ × ℝ)) := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2, p.1)) :=
    ((measurable_const_mul (2 * Real.pi)).comp measurable_snd).prodMk measurable_fst
  have hsmul : Integrable (fun q : ℝ × ℝ ↦ wft φ f q.1 q.2)
      (ENNReal.ofReal |2 * Real.pi|⁻¹ • (volume : Measure (ℝ × ℝ))) :=
    hint.smul_measure ENNReal.ofReal_ne_top
  rw [← map_scaleSwap_volume hc] at hsmul
  refine (hsmul.comp_measurable hmeas).congr (.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [wft_apply, mul_div_cancel_left₀ _ hc]

private lemma wftSynthesisFun_wft_eq_two_pi_stftSynthesisFun
    (φ f : Lp ℂ 2 (volume : Measure ℝ)) {ψ : ℝ → ℂ} (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖ψ u‖ ≤ C)
    (hint : Integrable (fun q : ℝ × ℝ ↦ wft φ f q.1 q.2) (volume : Measure (ℝ × ℝ)))
    (t : ℝ) :
    wftSynthesisFun ψ (wft φ f) t = (2 * Real.pi : ℂ) *
      Gabor.Euclidean.stftSynthesisFun ψ
        (fun p : ℝ × ℝ ↦ Gabor.Euclidean.stft φ f p.1 p.2) t := by
  obtain ⟨_, _⟩ := hψ_bdd
  let H : ℝ × ℝ → ℂ :=
    fun q ↦ wft φ f q.1 q.2 * Complex.exp (Complex.I * (q.1 : ℂ) * (t : ℂ)) * ψ (t - q.2)
  have hH_meas : AEStronglyMeasurable H (volume : Measure (ℝ × ℝ)) := by
    refine (hint.aestronglyMeasurable.mul ?_).mul ?_
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          continuous_const)).aestronglyMeasurable
    · exact (hψ_cont.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hmeas_map : Measurable (fun p : ℝ × ℝ ↦ (2 * Real.pi * p.2, p.1)) :=
    ((measurable_const_mul (2 * Real.pi)).comp measurable_snd).prodMk measurable_fst
  have hmap_int := integral_map hmeas_map.aemeasurable
    (μ := (volume : Measure (ℝ × ℝ))) (f := H)
  rw [map_scaleSwap_volume hc] at hmap_int
  have hH_map_asm : AEStronglyMeasurable H
      (ENNReal.ofReal |2 * Real.pi|⁻¹ • (volume : Measure (ℝ × ℝ))) :=
    hH_meas.mono_ac Measure.smul_absolutelyContinuous
  have hmap_eq := hmap_int hH_map_asm
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
    abs_of_pos Real.two_pi_pos, Complex.real_smul, Complex.ofReal_inv] at hmap_eq
  have hmul := congrArg (fun z : ℂ ↦ (2 * Real.pi : ℂ) * z) hmap_eq
  have hpi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hc
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc, mul_inv_cancel₀ hpi_c,
    one_mul] at hmul
  rw [wftSynthesisFun_def]
  change ∫ q : ℝ × ℝ, H q = _
  rw [hmul, Gabor.Euclidean.stftSynthesisFun_def]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only [H]
  rw [wft_apply, mul_div_cancel_left₀ _ hc, Gabor.Euclidean.timeFreqShiftFun_apply,
    RCLike.inner_apply, conj_trivial]
  have hexp : Complex.exp (Complex.I * ((2 * Real.pi * p.2 : ℝ) : ℂ) * (t : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((p.2 * t : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [hexp]
  ring

/-- Almost-everywhere windowed Fourier reconstruction on `Lp ℂ 2 (volume : Measure ℝ)`:
when `wft φ f ∈ L¹(ℝ × ℝ)` and `ψ ∈ L²(ℝ)` is bounded and continuous,
`(2π ⟪φ, ψ⟫_ℂ)⁻¹ • wftSynthesisFun ψ (wft φ f) =ᵐ[volume] f` whenever `⟪φ, ψ⟫_ℂ ≠ 0`. -/
theorem wftSynthesisFun_wft_ae_eq {φ f : Lp ℂ 2 (volume : Measure ℝ)} {ψ : ℝ → ℂ}
    (hψ2 : MemLp ψ 2 (volume : Measure ℝ)) (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖ψ u‖ ≤ C) (hinner : ⟪φ, hψ2.toLp ψ⟫_ℂ ≠ 0)
    (hint : Integrable (fun q : ℝ × ℝ ↦ wft φ f q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    (fun t : ℝ ↦ ((2 * Real.pi : ℂ) * ⟪φ, hψ2.toLp ψ⟫_ℂ)⁻¹ *
      wftSynthesisFun ψ (wft φ f) t) =ᵐ[volume] ⇑f := by
  have hstft_int := integrable_stft_of_integrable_wft hint
  have hpi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  filter_upwards [Gabor.Euclidean.stftSynthesisFun_stft_ae_eq hψ2 hψ_cont hψ_bdd hstft_int,
    Lp.coeFn_smul ⟪φ, hψ2.toLp ψ⟫_ℂ f] with t ht hsmul
  rw [wftSynthesisFun_wft_eq_two_pi_stftSynthesisFun φ f hψ_cont hψ_bdd hint t,
    ht, hsmul, Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm ((2 * Real.pi : ℂ)⁻¹),
    mul_assoc, inv_mul_cancel_left₀ hpi_c, inv_mul_cancel_left₀ hinner]

/-- Everywhere pointwise windowed Fourier reconstruction: if `f₀ : ℝ → ℂ` is continuous and
square-integrable, `wft φ (hf₀.toLp f₀) ∈ L¹(ℝ × ℝ)`, `ψ` is bounded, continuous, and in `L²(ℝ)`,
and `⟪φ, ψ⟫_ℂ ≠ 0`, then `((2π ⟪φ, ψ⟫_ℂ)⁻¹) * ∫∫ G_φ[f₀](ξ, β) exp(i ξ t) ψ(t - β) dξ dβ = f₀ t` at
every `t : ℝ`. -/
theorem wftSynthesisFun_wft_eq_of_continuous {φ : Lp ℂ 2 (volume : Measure ℝ)}
    {f₀ ψ : ℝ → ℂ} (hf₀ : MemLp f₀ 2 (volume : Measure ℝ)) (hf₀_cont : Continuous f₀)
    (hψ2 : MemLp ψ 2 (volume : Measure ℝ)) (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖ψ u‖ ≤ C) (hinner : ⟪φ, hψ2.toLp ψ⟫_ℂ ≠ 0)
    (hint : Integrable (fun q : ℝ × ℝ ↦ wft φ (hf₀.toLp f₀) q.1 q.2)
      (volume : Measure (ℝ × ℝ))) (t : ℝ) :
    ((2 * Real.pi : ℂ) * ⟪φ, hψ2.toLp ψ⟫_ℂ)⁻¹ *
      wftSynthesisFun ψ (wft φ (hf₀.toLp f₀)) t = f₀ t := by
  have hstft_int := integrable_stft_of_integrable_wft hint
  have hpi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [wftSynthesisFun_wft_eq_two_pi_stftSynthesisFun φ (hf₀.toLp f₀) hψ_cont hψ_bdd hint t,
    mul_inv, mul_comm ((2 * Real.pi : ℂ)⁻¹), mul_assoc, inv_mul_cancel_left₀ hpi_c]
  exact Gabor.Euclidean.stftSynthesisFun_stft_eq_of_continuous hf₀ hf₀_cont hψ2 hψ_cont hψ_bdd
    hinner hstft_int t

/-! ### Wave Packet Transform and Wavelet Dilation `L^p` Scaling -/

/-- Relation between `wptFun` and `wftFun` using `unscaledDilateWavelet α ψ`. -/
theorem wptFun_eq_wftFun_unscaled (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    wptFun ψ f ξ β α =
      ((Real.sqrt (2 * Real.pi * α))⁻¹ : ℂ) * wftFun (unscaledDilateWavelet α ψ) f ξ β := by
  rw [wptFun_def, wftFun_def]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [unscaledDilateWavelet_apply]

/-- Relation between `wptFun` and `wftFun` using the `L²`-normalized `dilateWavelet α ψ`:
`WPT_f(ξ, β, α) = (2π)^{-1/2} * wftFun (dilateWavelet α ψ) f ξ β`. -/
theorem wptFun_eq_wftFun_dilate (α : ℝ) (ψ f : ℝ → ℂ) (ξ β : ℝ) :
    wptFun ψ f ξ β α =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * wftFun (dilateWavelet α ψ) f ξ β := by
  rw [wptFun_def, wftFun_def, Real.sqrt_mul Real.two_pi_pos.le α]
  have hconst : (((Real.sqrt (2 * Real.pi) * Real.sqrt α : ℝ) : ℂ))⁻¹ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt α)⁻¹ : ℂ) := by
    rw [Complex.ofReal_mul, mul_inv]
  rw [hconst, mul_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [dilateWavelet_apply, star_mul', ← Complex.ofReal_inv, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Relation between `wptFun` and `paperFourier`. -/
theorem wptFun_eq_paperFourier (α : ℝ) (ψ f : ℝ → ℂ) (ξ β : ℝ) :
    wptFun ψ f ξ β α = paperFourier (fun t ↦ f t * star (dilateWavelet α ψ (t - β))) ξ := by
  rw [wptFun_eq_wftFun_dilate α, paperFourier_def, wftFun_def]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  rw [show -Complex.I * (ξ : ℂ) * (t : ℂ) = -Complex.I * (t : ℂ) * (ξ : ℂ) by ring]

private lemma aestronglyMeasurable_comp_sub_div_iff {ψ : ℝ → ℂ} {α : ℝ} (hα : 0 < α) (β : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ψ ((t - β) / α)) volume ↔
      AEStronglyMeasurable ψ volume := by
  have h1 := (measurePreserving_sub_right (volume : Measure ℝ) β).quasiMeasurePreserving
  have h2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hα.ne')
  have h1' := (measurePreserving_add_right (volume : Measure ℝ) β).quasiMeasurePreserving
  have h2' := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hα.ne'
  have hcomp_eq : (fun t : ℝ ↦ ψ ((t - β) / α)) =
      (fun u : ℝ ↦ ψ (α⁻¹ • u)) ∘ (fun t : ℝ ↦ t - β) := by ext t; simp [div_eq_inv_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : AEStronglyMeasurable (fun u : ℝ ↦ ψ (α⁻¹ • u)) volume := by
      refine (h.comp_quasiMeasurePreserving h1').congr (.of_forall fun u ↦ ?_)
      simp [div_eq_inv_mul]
    refine (h'.comp_quasiMeasurePreserving h2').congr (.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  · rw [hcomp_eq]; exact (h.comp_quasiMeasurePreserving h2).comp_quasiMeasurePreserving h1

private lemma eLpNorm_comp_sub_div_of_pos (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (β : ℝ) {p : ℝ}
    (hp : 0 < p) :
    eLpNorm (fun t : ℝ ↦ ψ ((t - β) / α)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (α ^ (1 / p)) * eLpNorm ψ (ENNReal.ofReal p) volume := by
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hqt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  by_cases hmeas : AEStronglyMeasurable ψ volume
  · have hmeas' : AEStronglyMeasurable (fun t : ℝ ↦ ψ ((t - β) / α)) volume :=
      (aestronglyMeasurable_comp_sub_div_iff hα β).mpr hmeas
    rw [eLpNorm_eq_eLpNorm' hq0 hqt hmeas', eLpNorm_eq_eLpNorm' hq0 hqt hmeas, eLpNorm', eLpNorm',
      htoReal]
    have hshift : ∫⁻ t : ℝ, ‖ψ ((t - β) / α)‖ₑ ^ p ∂volume =
        ∫⁻ u : ℝ, ‖ψ (α⁻¹ • u)‖ₑ ^ p ∂volume := by
      have hcomp := (measurePreserving_sub_right (volume : Measure ℝ) β).lintegral_comp_emb
        (measurableEmbedding_subRight β) (fun u : ℝ ↦ ‖ψ (α⁻¹ • u)‖ₑ ^ p)
      simpa only [Function.comp_def, smul_eq_mul, inv_mul_eq_div] using hcomp
    have hdil : ∫⁻ u : ℝ, ‖ψ (α⁻¹ • u)‖ₑ ^ p ∂volume =
        ENNReal.ofReal α * ∫⁻ y : ℝ, ‖ψ y‖ₑ ^ p ∂volume := by
      have hmap : ∫⁻ y : ℝ, ‖ψ y‖ₑ ^ p ∂(Measure.map (fun u : ℝ ↦ α⁻¹ • u) volume) =
          ∫⁻ u : ℝ, ‖ψ (α⁻¹ • u)‖ₑ ^ p ∂volume := by
        refine lintegral_map' ?_ (measurable_const_smul α⁻¹).aemeasurable
        exact (hmeas.eNorm.pow_const p).mono_ac (by
          rw [Measure.map_addHaar_smul volume (inv_ne_zero hα.ne')]
          exact Measure.smul_absolutelyContinuous)
      rw [← hmap, Measure.map_addHaar_smul volume (inv_ne_zero hα.ne'), lintegral_smul_measure,
        smul_eq_mul, Module.finrank_self, pow_one, abs_inv, abs_of_pos (inv_pos.mpr hα), inv_inv]
    rw [hshift, hdil, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hα.le (by positivity)]
  · have hmeas' : ¬ AEStronglyMeasurable (fun t : ℝ ↦ ψ ((t - β) / α)) volume :=
      fun h ↦ hmeas ((aestronglyMeasurable_comp_sub_div_iff hα β).mp h)
    rw [eLpNorm_of_not_aestronglyMeasurable hmeas', eLpNorm_of_not_aestronglyMeasurable hmeas,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hα _)).ne']

/-- `L^p` norm scaling for unscaled dilated-translated wavelets `t ↦ ψ((t - β) / α)` with `α > 0`
and `p ≥ 1`. -/
theorem eLpNorm_unscaledDilateWavelet_translate (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun t : ℝ ↦ unscaledDilateWavelet α ψ (t - β)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (α ^ (1 / p)) * eLpNorm ψ (ENNReal.ofReal p) volume := by
  have hfun : (fun t : ℝ ↦ unscaledDilateWavelet α ψ (t - β)) =
      fun t : ℝ ↦ ψ ((t - β) / α) := by ext t; rw [unscaledDilateWavelet_apply]
  rw [hfun]
  exact eLpNorm_comp_sub_div_of_pos ψ hα β (zero_lt_one.trans_le hp)

/-- `L^p` norm scaling for `L²`-normalized dilated-translated wavelets
`t ↦ dilateWavelet α ψ (t - β)` with `α > 0` and `p ≥ 1`. -/
theorem eLpNorm_dilateWavelet_translate (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (α ^ (1 / p - 1 / 2)) * eLpNorm ψ (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hfun : (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) =
      ((Real.sqrt α)⁻¹ : ℂ) • (fun t : ℝ ↦ ψ ((t - β) / α)) := by
    ext t; rw [dilateWavelet_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, eLpNorm_const_smul, eLpNorm_comp_sub_div_of_pos ψ hα β hp_pos, ← mul_assoc]
  congr 1
  have hsqrt_pos : 0 < (Real.sqrt α)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hα)
  have hnorm : ‖((Real.sqrt α)⁻¹ : ℂ)‖ = (Real.sqrt α)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le]
  have hen : ‖((Real.sqrt α)⁻¹ : ℂ)‖ₑ = ENNReal.ofReal (α ^ (-(1 / 2 : ℝ))) := by
    rw [← ofReal_norm, hnorm, Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le]
  rw [hen, ← ENNReal.ofReal_mul (Real.rpow_nonneg hα.le _), ← Real.rpow_add hα]
  congr 2; ring

/-- `ℝ≥0∞`-exponent version of `L^p` norm scaling for `dilateWavelet α ψ (· - β)` with `α > 0`
and `1 ≤ p < ∞`. -/
theorem eLpNorm_dilateWavelet_translate_ennreal (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) p volume =
      ENNReal.ofReal (α ^ (1 / p.toReal - 1 / 2)) * eLpNorm ψ p volume := by
  have hp_real : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hpt hp1
  have h := eLpNorm_dilateWavelet_translate ψ hα β hp_real
  rwa [ENNReal.ofReal_toReal hpt] at h

/-- `L^p` membership equivalence for `t ↦ dilateWavelet α ψ (t - β)` with `α > 0` and `p ≥ 1`. -/
theorem memLp_dilateWavelet_translate_iff {ψ : ℝ → ℂ} {α : ℝ} (hα : 0 < α) (β : ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) (ENNReal.ofReal p) volume ↔
      MemLp ψ (ENNReal.ofReal p) volume := by
  have hc_pos : 0 < α ^ (1 / p - 1 / 2) := Real.rpow_pos_of_pos hα _
  have hc0 : ENNReal.ofReal (α ^ (1 / p - 1 / 2)) ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  rw [memLp_iff, memLp_iff, eLpNorm_dilateWavelet_translate ψ hα β hp, ENNReal.mul_lt_top_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩⟩
  rcases h with ⟨_, h⟩ | h | h
  · exact h
  · exact absurd h hc0
  · rw [h]; exact ENNReal.zero_lt_top

/-! ### Quadratic-Phase Wavelets and Continuous Quadratic-Phase Wavelet Transform -/

private lemma aestronglyMeasurable_qpwFun_iff (μ : QPFTParam) {ψ : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (β : ℝ) :
    AEStronglyMeasurable (qpwFun μ ψ β α) volume ↔ AEStronglyMeasurable ψ volume := by
  let mod : ℝ → ℂ := fun t ↦
    Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ))
  have hmod_c : Continuous mod := by unfold mod; fun_prop
  have hdil_iff : AEStronglyMeasurable (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) volume ↔
      AEStronglyMeasurable ψ volume := by
    have hfun : (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) =
        fun t : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ) * ψ ((t - β) / α) := by
      ext t; rw [dilateWavelet_apply]
    rw [hfun]
    refine ⟨fun h ↦ ?_, fun h ↦ ((aestronglyMeasurable_comp_sub_div_iff hα β).mpr h).const_mul _⟩
    have h2 : (fun t : ℝ ↦ ((Real.sqrt α : ℝ) : ℂ) *
        (((Real.sqrt α)⁻¹ : ℂ) * ψ ((t - β) / α))) = fun t : ℝ ↦ ψ ((t - β) / α) := by
      ext t; rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne', Complex.ofReal_one, one_mul]
    exact (aestronglyMeasurable_comp_sub_div_iff hα β).mp (h2 ▸ h.const_mul _)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : (fun t : ℝ ↦ star (mod t) * qpwFun μ ψ β α t) =
        fun t : ℝ ↦ dilateWavelet α ψ (t - β) := by
      ext t; dsimp only [mod]
      rw [qpwFun_apply, mul_left_comm, star_exp_neg_I_ofReal, ← Complex.exp_add,
        show Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ) +
          -Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one]
    exact hdil_iff.mp (h2 ▸ (continuous_star.comp hmod_c).aestronglyMeasurable.mul h)
  · have hqpw : qpwFun μ ψ β α = fun t ↦ dilateWavelet α ψ (t - β) * mod t := by
      ext t; rw [qpwFun_apply]
    rw [hqpw]
    exact (hdil_iff.mpr h).mul hmod_c.aestronglyMeasurable

/-- `L^p` norm scaling for quadratic-phase wavelets `qpwFun μ ψ β α` with `α > 0` and `p ≥ 1`. -/
theorem eLpNorm_qpwFun (μ : QPFTParam) (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (β : ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (qpwFun μ ψ β α) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (α ^ (1 / p - 1 / 2)) * eLpNorm ψ (ENNReal.ofReal p) volume := by
  by_cases hmeas : AEStronglyMeasurable ψ volume
  · have hmeas_qpw : AEStronglyMeasurable (qpwFun μ ψ β α) volume :=
      (aestronglyMeasurable_qpwFun_iff μ hα β).mpr hmeas
    have hmeas_dil : AEStronglyMeasurable (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) volume := by
      have hfun : (fun t : ℝ ↦ dilateWavelet α ψ (t - β)) =
          fun t : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ) * ψ ((t - β) / α) := by
        ext t; rw [dilateWavelet_apply]
      rw [hfun]
      exact ((aestronglyMeasurable_comp_sub_div_iff hα β).mpr hmeas).const_mul _
    rw [eLpNorm_congr_norm_ae hmeas_qpw hmeas_dil (.of_forall fun t ↦ ?_),
      eLpNorm_dilateWavelet_translate ψ hα β hp]
    rw [qpwFun_apply, norm_mul, norm_exp_neg_I_ofReal, mul_one]
  · have hmeas_qpw : ¬ AEStronglyMeasurable (qpwFun μ ψ β α) volume :=
      fun h ↦ hmeas ((aestronglyMeasurable_qpwFun_iff μ hα β).mp h)
    rw [eLpNorm_of_not_aestronglyMeasurable hmeas_qpw, eLpNorm_of_not_aestronglyMeasurable hmeas,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hα _)).ne']

/-- `L²` seminorm invariance `eLpNorm (qpwFun μ ψ β α) 2 volume = eLpNorm ψ 2 volume` for `α > 0`.
-/
theorem eLpNorm_qpwFun_two (μ : QPFTParam) (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    eLpNorm (qpwFun μ ψ β α) 2 volume = eLpNorm ψ 2 volume := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, eLpNorm_qpwFun μ ψ hα β (by norm_num)]
  norm_num

/-- `L²` membership equivalence for quadratic-phase wavelets with `α > 0`. -/
theorem memLp_qpwFun_iff (μ : QPFTParam) {ψ : ℝ → ℂ} {α : ℝ} (hα : 0 < α) (β : ℝ) :
    MemLp (qpwFun μ ψ β α) 2 volume ↔ MemLp ψ 2 volume := by
  rw [memLp_iff, memLp_iff, eLpNorm_qpwFun_two μ ψ hα β]

/-- `L²` membership for quadratic-phase wavelets `qpwFun μ ψ β α` when `ψ ∈ L²(ℝ, ℂ)` and `α > 0`.
-/
theorem memLp_qpwFun (μ : QPFTParam) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : MemLp (qpwFun μ ψ β α) 2 volume :=
  (memLp_qpwFun_iff μ hα β).mpr hψ

/-- Quadratic-phase wavelet as an element of `Lp ℂ 2 (volume : Measure ℝ)` for `α > 0`. -/
def qpwLp (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_qpwFun μ (Lp.memLp ψ) hα β).toLp (qpwFun μ ψ β α)

/-- Definitional unfolding of `qpwLp`. -/
theorem qpwLp_def (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (β : ℝ) :
    qpwLp μ ψ hα β = (memLp_qpwFun μ (Lp.memLp ψ) hα β).toLp (qpwFun μ ψ β α) := by rfl

/-- Almost-everywhere evaluation of `qpwLp μ ψ hα β`. -/
theorem coeFn_qpwLp (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : (⇑(qpwLp μ ψ hα β) : ℝ → ℂ) =ᵐ[volume] qpwFun μ ψ β α :=
  (memLp_qpwFun μ (Lp.memLp ψ) hα β).coeFn_toLp

/-- `L²` norm preservation `‖qpwLp μ ψ hα β‖ = ‖ψ‖` for `α > 0`. -/
theorem norm_qpwLp (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : ‖qpwLp μ ψ hα β‖ = ‖ψ‖ := by
  rw [qpwLp_def, Lp.norm_toLp, eLpNorm_qpwFun_two μ ψ hα β, Lp.norm_def]

/-- Hilbert-space continuous quadratic-phase wavelet transform on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def cqpwt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ℂ :=
  qpftConst μ.b * ⟪qpwLp μ ψ hα β, f⟫_ℂ

/-- Definitional unfolding of `cqpwt`. -/
theorem cqpwt_def (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : cqpwt μ ψ f hα β = qpftConst μ.b * ⟪qpwLp μ ψ hα β, f⟫_ℂ := by rfl

/-- Pointwise evaluation of `cqpwt`. -/
@[simp, grind =]
theorem cqpwt_apply (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (β : ℝ) : cqpwt μ ψ f hα β = qpftConst μ.b * ⟪qpwLp μ ψ hα β, f⟫_ℂ := by rfl

/-- Integral representation of `cqpwt` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem cqpwt_eq_integral (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (β : ℝ) :
    cqpwt μ ψ f hα β = qpftConst μ.b * ∫ t : ℝ, (f : ℝ → ℂ) t * star (qpwFun μ ψ β α t) := by
  rw [cqpwt_def, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coeFn_qpwLp μ ψ hα β] with t ht
  rw [ht, RCLike.inner_apply, starRingEnd_apply, mul_comm]

/-- Agreement of `cqpwt` on `MemLp.toLp` classes with `cqpwtFun` for `α > 0`. -/
theorem cqpwt_toLp_eq_cqpwtFun (μ : QPFTParam) {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    (hf : MemLp f 2 volume) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    cqpwt μ (hψ.toLp ψ) (hf.toLp f) hα β = cqpwtFun μ ψ f β α := by
  rw [cqpwt_eq_integral, cqpwtFun_def]
  congr 1
  refine integral_congr_ae ?_
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ (t - β) / α) volume volume := by
    have h1 := (measurePreserving_sub_right (volume : Measure ℝ) β).quasiMeasurePreserving
    have h2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hα.ne')
    have hcomp : (fun t : ℝ ↦ (t - β) / α) = (fun u : ℝ ↦ α⁻¹ • u) ∘ (fun t : ℝ ↦ t - β) := by
      ext t; simp [div_eq_inv_mul]
    rw [hcomp]
    exact h2.comp h1
  filter_upwards [hf.coeFn_toLp, hqmp.ae_eq_comp hψ.coeFn_toLp] with t hft hψt
  dsimp only [Function.comp_apply] at hψt
  rw [hft, qpwFun_apply, qpwFun_apply, dilateWavelet_apply, dilateWavelet_apply, hψt]

end

end Papers.arxiv_2202_12942
