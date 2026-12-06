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

public import Papers.arxiv_2202_12942.QPFTHeisenberg
public import Papers.arxiv_2202_12942.QPWPT
import PaperLib.Analysis.Gabor.Symmetry
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Heisenberg-Type Uncertainty Inequality and Specializations for the QP-WPT

This module formalizes Theorem 4.3 (`\label{hsb thm}`) and Remark 4.4 (`\label{remm}`) in Section 4
(`main.tex:597–672`, `\label{sec 4}`) of `main.tex`
(`arXiv:2202.12942v1`), *"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid
Dar, Didar Urynbassarova, and Altyn Urynbassarova, under standard Lean axioms.

## Main declarations

* QP-WPT Heisenberg-type uncertainty inequality: `lintegral_heisenberg_qpwpt`, `heisenberg_qpwpt`,
  `heisenberg_qpwpt_iterated`, `sqrt_heisenberg_qpwpt`, `heisenberg_qpwpt_schwartz`.
* Parameter specializations: `heisenberg_qpwpt_lct`, `heisenberg_qpwpt_frft`,
  `heisenberg_qpwpt_classicalWPT`.

## Source correspondence

Corresponds to Theorem 4.3 (`\label{hsb thm}`, `\eqref{hsb eqn}`, `\eqref{hsb7}`,
`main.tex:597–648`) and Remark 4.4 (`\label{remm}`, `main.tex:649–672`) in Section 4 of
`main.tex` (`arXiv:2202.12942v1`).

-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_lp_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ x : α, ‖(u : α → ℂ) x‖ ^ 2 ∂ν := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

private lemma ofReal_norm_lp_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : α, ENNReal.ofReal (‖(u : α → ℂ) x‖ ^ 2) ∂ν := by
  rw [norm_lp_sq_eq_integral u,
    ofReal_integral_eq_lintegral_ofReal ((Lp.memLp u).integrable_norm_pow two_ne_zero)
      (.of_forall fun _ ↦ sq_nonneg _)]

private lemma measurePreserving_sub_left_real (t : ℝ) :
    MeasurePreserving (fun z : ℝ ↦ t - z) (volume : Measure ℝ) (volume : Measure ℝ) := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) t).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))

private lemma hasTemperateGrowth_chirpPoly (a d : ℝ) :
    (fun t : ℝ ↦ Complex.exp (Complex.I * ((a * t ^ 2 + d * t : ℝ) : ℂ))).HasTemperateGrowth := by
  have hx : (fun t : ℝ ↦ t).HasTemperateGrowth := Function.HasTemperateGrowth.id
  have hp : (fun t : ℝ ↦ a * t ^ 2 + d * t).HasTemperateGrowth := by
    have heq : (fun t : ℝ ↦ a * (t * t) + d * t) = fun t : ℝ ↦ a * t ^ 2 + d * t := by
      ext t; ring
    rw [← heq]
    exact ((Function.HasTemperateGrowth.const a).mul (hx.mul hx)).add
      ((Function.HasTemperateGrowth.const d).mul hx)
  have hexp : (fun t : ℝ ↦ Complex.exp (((a * t ^ 2 + d * t : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((a * t ^ 2 + d * t : ℝ) : ℂ)) := by
    ext t; rw [mul_comm]
  rw [← hexp]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hp

private lemma integrable_sq_mul_norm_sq_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ t ^ 2 * ‖φ t‖ ^ 2) volume := by
  let tφ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) φ
  have htφ : Integrable (fun t : ℝ ↦ ‖tφ t‖ ^ 2) volume :=
    (tφ.memLp 2 volume).integrable_norm_pow two_ne_zero
  refine htφ.congr (.of_forall fun t ↦ ?_)
  dsimp only [tφ]
  rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id, id_eq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

/-! ### Heisenberg-Type Inequality for the QP-WPT -/

private lemma lintegral_norm_qpwFun_sq (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    {ψ₀ : ℝ → ℂ} (hψ₀_meas : Measurable ψ₀) (hψ₀_ae : (ψ : ℝ → ℂ) =ᵐ[volume] ψ₀)
    {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ∫⁻ β : ℝ, ENNReal.ofReal (‖qpwFun μ ψ₀ β α t‖ ^ 2) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have hnorm_eq : ∀ β : ℝ, ‖qpwFun μ ψ₀ β α t‖ ^ 2 = ‖dilateWavelet α ψ₀ (t - β)‖ ^ 2 := fun β ↦ by
    rw [qpwFun_apply, norm_mul, norm_exp_neg_I_ofReal, mul_one]
  simp_rw [hnorm_eq]
  have hmeas_dil : Measurable (fun u : ℝ ↦ ENNReal.ofReal (‖dilateWavelet α ψ₀ u‖ ^ 2)) := by
    have h1 : Measurable (dilateWavelet α ψ₀) := by
      have heq : dilateWavelet α ψ₀ = fun u : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ) * ψ₀ (u / α) := by
        ext u; rw [dilateWavelet_apply]
      rw [heq]
      exact measurable_const.mul (hψ₀_meas.comp (measurable_id.div_const α))
    exact (h1.norm.pow_const 2).ennreal_ofReal
  rw [(measurePreserving_sub_left_real t).lintegral_comp hmeas_dil]
  have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ α⁻¹ • u) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hα.ne')
  have hdil_ae : (⇑(dilateWaveletLp α hα ψ) : ℝ → ℂ) =ᵐ[volume] dilateWavelet α ψ₀ := by
    filter_upwards [coeFn_dilateWaveletLp α hα ψ, hqmp.ae_eq_comp hψ₀_ae] with u hu1 hu2
    dsimp only [Function.comp_apply] at hu2
    rw [smul_eq_mul] at hu2
    rw [hu1, dilateWavelet_apply, dilateWavelet_apply, div_eq_inv_mul, hu2]
  have hlint : ∫⁻ u : ℝ, ENNReal.ofReal (‖dilateWavelet α ψ₀ u‖ ^ 2) =
      ENNReal.ofReal (‖dilateWaveletLp α hα ψ‖ ^ 2) := by
    rw [ofReal_norm_lp_sq (dilateWaveletLp α hα ψ)]
    exact lintegral_congr_ae (hdil_ae.symm.mono fun u hu ↦ by dsimp only at hu ⊢; rw [hu])
  rw [hlint, norm_dilateWaveletLp]

/-- Unconditional `ℝ≥0∞` Heisenberg-type uncertainty inequality for the QP-WPT on `L²(ℝ, ℂ)` with
`α > 0`. -/
theorem lintegral_heisenberg_qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal (((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2) ≤
      (∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2)) *
        (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)) := by
  by_cases hψ0 : ‖ψ‖ = 0
  · rw [hψ0, mul_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    exact zero_le
  let ψ₀ : ℝ → ℂ := (Lp.aestronglyMeasurable ψ).mk ψ
  let f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hψ₀_meas : Measurable ψ₀ := (Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.measurable
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hψ₀_ae : (ψ : ℝ → ℂ) =ᵐ[volume] ψ₀ := (Lp.aestronglyMeasurable ψ).ae_eq_mk
  have hf₀_ae : (f : ℝ → ℂ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hψ₀_lp : MemLp ψ₀ 2 volume := (Lp.memLp ψ).ae_eq hψ₀_ae
  have hf₀_lp : MemLp f₀ 2 volume := (Lp.memLp f).ae_eq hf₀_ae
  have hψ₀_toLp : hψ₀_lp.toLp ψ₀ = ψ := Lp.ext (hψ₀_lp.coeFn_toLp.trans hψ₀_ae.symm)
  have hf₀_toLp : hf₀_lp.toLp f₀ = f := Lp.ext (hf₀_lp.coeFn_toLp.trans hf₀_ae.symm)
  let slice₀ : ℝ → ℝ → ℂ := fun β t ↦ f₀ t * star (qpwFun μ ψ₀ β α t)
  have hqpw_meas : Measurable (fun p : ℝ × ℝ ↦ qpwFun μ ψ₀ p.1 α p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ qpwFun μ ψ₀ p.1 α p.2) =
        fun p : ℝ × ℝ ↦ (((Real.sqrt α)⁻¹ : ℂ) * ψ₀ ((p.2 - p.1) / α)) *
          Complex.exp (-Complex.I * ((μ.a * (p.2 ^ 2 - p.1 ^ 2) + μ.d * (p.2 - p.1) : ℝ) : ℂ)) := by
      ext p; rw [qpwFun_apply, dilateWavelet_apply]
    rw [heq]
    exact (measurable_const.mul (hψ₀_meas.comp ((measurable_snd.sub measurable_fst).div_const α)))
      |>.mul (by fun_prop : Continuous _).measurable
  have hslice_meas : Measurable (fun p : ℝ × ℝ ↦ slice₀ p.1 p.2) :=
    (hf₀_meas.comp measurable_snd).mul (continuous_star.measurable.comp hqpw_meas)
  have hslice_int : ∀ β : ℝ, Integrable (slice₀ β) volume := fun β ↦
    hf₀_lp.integrable_mul (memLp_qpwFun μ hψ₀_lp hα β).star
  have hqpwpt_eq : ∀ ξ β : ℝ, qpwpt μ ψ f hα ξ β = qpftFun μ (slice₀ β) ξ := fun ξ β ↦ by
    rw [← hψ₀_toLp, ← hf₀_toLp, qpwpt_toLp_eq_qpwptFun μ hψ₀_lp hf₀_lp hα ξ β,
      qpwptFun_def, qpftFun_def]
  have htonelli : ∀ (w : ℝ → ℝ) (hw_m : Measurable w) (hw_nn : ∀ t, 0 ≤ w t),
      ∫⁻ β : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (w t * ‖slice₀ β t‖ ^ 2) =
        ENNReal.ofReal (‖ψ‖ ^ 2) * ∫⁻ t : ℝ, ENNReal.ofReal (w t * ‖(f : ℝ → ℂ) t‖ ^ 2) := by
    intro w hw_m hw_nn
    have hm : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (w p.2 * ‖slice₀ p.1 p.2‖ ^ 2)) :=
      ((hw_m.comp measurable_snd).mul (hslice_meas.norm.pow_const 2)).ennreal_ofReal
    rw [← lintegral_prod _ hm.aemeasurable, lintegral_prod_symm _ hm.aemeasurable]
    have hinner : ∀ t : ℝ, ∫⁻ β : ℝ, ENNReal.ofReal (w t * ‖slice₀ β t‖ ^ 2) =
        ENNReal.ofReal (‖ψ‖ ^ 2) * ENNReal.ofReal (w t * ‖f₀ t‖ ^ 2) := fun t ↦ by
      have hm_β : Measurable (fun β : ℝ ↦ ENNReal.ofReal (‖qpwFun μ ψ₀ β α t‖ ^ 2)) :=
        ((hqpw_meas.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).ennreal_ofReal
      have hsplit : (fun β : ℝ ↦ ENNReal.ofReal (w t * ‖slice₀ β t‖ ^ 2)) =
          fun β : ℝ ↦ ENNReal.ofReal (w t * ‖f₀ t‖ ^ 2) *
            ENNReal.ofReal (‖qpwFun μ ψ₀ β α t‖ ^ 2) := by
        ext β; dsimp only [slice₀]
        rw [norm_mul, norm_star, mul_pow, ← mul_assoc,
          ENNReal.ofReal_mul (mul_nonneg (hw_nn t) (sq_nonneg _))]
      rw [hsplit, lintegral_const_mul _ hm_β, lintegral_norm_qpwFun_sq μ hψ₀_meas hψ₀_ae hα t,
        mul_comm]
    simp_rw [hinner]
    have hm_wf : Measurable (fun t : ℝ ↦ ENNReal.ofReal (w t * ‖f₀ t‖ ^ 2)) :=
      (hw_m.mul (hf₀_meas.norm.pow_const 2)).ennreal_ofReal
    rw [lintegral_const_mul _ hm_wf]
    congr 1
    exact lintegral_congr_ae (hf₀_ae.symm.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have hae_memLp : ∀ᵐ β : ℝ ∂volume, MemLp (slice₀ β) 2 volume := by
    have hm_β : Measurable (fun β : ℝ ↦ ∫⁻ t : ℝ, ENNReal.ofReal (1 * ‖slice₀ β t‖ ^ 2)) :=
      ((measurable_const.mul (hslice_meas.norm.pow_const 2)).ennreal_ofReal).lintegral_prod_right'
    have hlt_top : (∫⁻ β : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (1 * ‖slice₀ β t‖ ^ 2)) ≠ ⊤ := by
      rw [htonelli (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)]
      simp_rw [one_mul, ← ofReal_norm_lp_sq f]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
    filter_upwards [ae_lt_top hm_β hlt_top] with β hβ_fin
    have hmeas_b : Measurable (slice₀ β) :=
      hslice_meas.comp (measurable_const.prodMk measurable_id)
    rw [memLp_two_iff_integrable_sq_norm hmeas_b.aestronglyMeasurable]
    refine ⟨(hmeas_b.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa only [one_mul, Real.eNorm_eq_ofReal (sq_nonneg _)] using hβ_fin
  let A : ℝ → ℝ≥0∞ := fun β ↦
    (∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖slice₀ β t‖ ^ 2)) ^ ((1 : ℝ) / 2)
  let B : ℝ → ℝ≥0∞ := fun β ↦
    (∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2)) ^ ((1 : ℝ) / 2)
  have hA_meas : Measurable A :=
    ((((measurable_snd.pow_const 2).mul
      (hslice_meas.norm.pow_const 2)).ennreal_ofReal).lintegral_prod_right').pow_const ((1 : ℝ) / 2)
  have hB_meas : Measurable B := by
    have hcont_q : Continuous (fun p : ℝ × ℝ ↦ p.2 ^ 2 * ‖qpwpt μ ψ f hα p.2 p.1‖ ^ 2) :=
      (continuous_snd.pow 2).mul
        (((continuous_qpwpt μ ψ f hα).comp (continuous_snd.prodMk continuous_fst)).norm.pow 2)
    exact (hcont_q.measurable.ennreal_ofReal.lintegral_prod_right').pow_const ((1 : ℝ) / 2)
  have hslice_ineq : ∀ᵐ β : ℝ ∂volume,
      ENNReal.ofReal (2 * |μ.b|)⁻¹ * (∫⁻ ξ : ℝ, ENNReal.ofReal (‖qpwpt μ ψ f hα ξ β‖ ^ 2)) ≤
        A β * B β := by
    filter_upwards [hae_memLp] with β hβ
    let gLp : Lp ℂ 2 (volume : Measure ℝ) := hβ.toLp (slice₀ β)
    have hqpft := lintegral_heisenberg_qpftLIE μ gLp
    have hQ_ae : (⇑(qpftLIE μ gLp) : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ qpwpt μ ψ f hα ξ β := by
      filter_upwards [coeFn_qpftLIE_of_integrable μ (hslice_int β) hβ] with ξ hξ
      rw [hξ, hqpwpt_eq ξ β]
    have hmass_β : ENNReal.ofReal (‖gLp‖ ^ 2) =
        ∫⁻ ξ : ℝ, ENNReal.ofReal (‖qpwpt μ ψ f hα ξ β‖ ^ 2) := by
      rw [← norm_qpftLIE μ gLp, ofReal_norm_lp_sq (qpftLIE μ gLp)]
      exact lintegral_congr_ae (hQ_ae.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])
    have ht_β : ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(gLp : ℝ → ℂ) t‖ ^ 2) =
        ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖slice₀ β t‖ ^ 2) :=
      lintegral_congr_ae (hβ.coeFn_toLp.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
    have hξ_β : ∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖(qpftLIE μ gLp : ℝ → ℂ) ξ‖ ^ 2) =
        ∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2) :=
      lintegral_congr_ae (hQ_ae.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])
    rw [ht_β, hξ_β] at hqpft
    have hrpow := ENNReal.rpow_le_rpow hqpft (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hrpow
    have hlhs : (ENNReal.ofReal (((2 * |μ.b|)⁻¹ * ‖gLp‖ ^ 2) ^ 2)) ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal (2 * |μ.b|)⁻¹ * ∫⁻ ξ : ℝ, ENNReal.ofReal (‖qpwpt μ ψ f hα ξ β‖ ^ 2) := by
      have hnn : 0 ≤ (2 * |μ.b|)⁻¹ * ‖gLp‖ ^ 2 := by positivity
      rw [ENNReal.ofReal_pow hnn, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_mul (by positivity), hmass_β]
    rwa [hlhs] at hrpow
  have hint_β := lintegral_mono_ae hslice_ineq
  have hlhs_eval : ∫⁻ β : ℝ, ENNReal.ofReal (2 * |μ.b|)⁻¹ *
        (∫⁻ ξ : ℝ, ENNReal.ofReal (‖qpwpt μ ψ f hα ξ β‖ ^ 2)) =
      ENNReal.ofReal ((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖ ^ 2) := by
    have hm_q : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)) :=
      (((continuous_qpwpt μ ψ f hα).norm.pow 2).measurable).ennreal_ofReal
    have hm_β : Measurable (fun β : ℝ ↦ ∫⁻ ξ : ℝ, ENNReal.ofReal (‖qpwpt μ ψ f hα ξ β‖ ^ 2)) :=
      hm_q.lintegral_prod_left'
    rw [lintegral_const_mul _ hm_β, ← lintegral_prod_symm _ hm_q.aemeasurable,
      ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_qpwpt_sq μ ψ f hα)
        (.of_forall fun _ ↦ sq_nonneg _),
      integral_norm_qpwpt_sq μ ψ f hα, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
    hA_meas.aemeasurable hB_meas.aemeasurable
  have hA2 : (∫⁻ β : ℝ, A β ^ (2 : ℝ)) =
      ENNReal.ofReal (‖ψ‖ ^ 2) * ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) := by
    rw [← htonelli (fun t ↦ t ^ 2) (measurable_id.pow_const 2) sq_nonneg]
    refine lintegral_congr fun β ↦ ?_
    dsimp only [A]
    rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
  have hB2 : (∫⁻ β : ℝ, B β ^ (2 : ℝ)) =
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) := by
    have hm_q2 : Measurable
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)) :=
      (((continuous_fst.pow 2).mul ((continuous_qpwpt μ ψ f hα).norm.pow 2)).measurable)
        |>.ennreal_ofReal
    have heq : (∫⁻ β : ℝ, B β ^ (2 : ℝ)) =
        ∫⁻ β : ℝ, ∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2) := by
      refine lintegral_congr fun β ↦ ?_
      dsimp only [B]
      rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
    rw [heq, ← lintegral_prod_symm _ hm_q2.aemeasurable, ← Measure.volume_eq_prod]
  rw [hlhs_eval] at hint_β
  rw [hA2, hB2] at hcs
  have hcomb : ENNReal.ofReal ((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖ ^ 2) ≤
      (ENNReal.ofReal (‖ψ‖ ^ 2) *
        ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2)) ^ (1 / 2 : ℝ) *
      (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)) ^ (1 / 2 : ℝ) :=
    le_trans hint_β hcs
  have hsq := ENNReal.rpow_le_rpow hcomb (zero_le_two : (0 : ℝ) ≤ 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  have hlhs_sq : (ENNReal.ofReal ((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖ ^ 2)) ^ (2 : ℝ) =
      ENNReal.ofReal (‖ψ‖ ^ 2) *
        ENNReal.ofReal (((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  rw [hlhs_sq, mul_assoc (ENNReal.ofReal (‖ψ‖ ^ 2))] at hsq
  let Cψ : ℝ≥0∞ := ENNReal.ofReal (‖ψ‖ ^ 2)
  have hC0 : Cψ ≠ 0 := by
    dsimp only [Cψ]; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact sq_pos_of_ne_zero hψ0
  have hCtop : Cψ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancel : Cψ⁻¹ * (Cψ * ENNReal.ofReal (((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2)) ≤
      Cψ⁻¹ * (Cψ * ((∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2)) *
        (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)))) := by
    gcongr
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hC0 hCtop, one_mul, one_mul] at hcancel

/-- Bochner-integral Heisenberg-type uncertainty inequality for the QP-WPT on `ℝ × ℝ` under finite
spatial and phase-space frequency second moments. -/
theorem heisenberg_qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α)
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) volume)
    (hξ : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ))) :
    ((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        (∫ q : ℝ × ℝ, q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) := by
  have hlint := lintegral_heisenberg_qpwpt μ ψ f hα
  have ht_eq := ofReal_integral_eq_lintegral_ofReal ht (.of_forall fun _ ↦ by positivity)
  have hξ_eq := ofReal_integral_eq_lintegral_ofReal hξ (.of_forall fun _ ↦ by positivity)
  rw [← ht_eq, ← hξ_eq, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ by positivity)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (integral_nonneg fun _ ↦ by positivity)
      (integral_nonneg fun _ ↦ by positivity))).mp hlint

/-- Iterated-integral Heisenberg-type uncertainty inequality for the QP-WPT:
`((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 ≤
  (∫ t, t ^ 2 * ‖f t‖ ^ 2) * (∫ ξ, ∫ β, ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2)`. -/
theorem heisenberg_qpwpt_iterated (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α)
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) volume)
    (hξ : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ))) :
    ((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        (∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2) := by
  have hprod := heisenberg_qpwpt μ ψ f hα ht hξ
  have hfub : (∫ q : ℝ × ℝ, q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) =
      ∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2 := by
    rw [Measure.volume_eq_prod] at hξ ⊢
    exact integral_prod (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) hξ
  rwa [hfub] at hprod

/-- Square-root form of the QP-WPT Heisenberg-type uncertainty inequality under finite spatial and
phase-space frequency second moments. -/
theorem sqrt_heisenberg_qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α)
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) volume)
    (hξ : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ))) :
    (2 * |μ.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖ ≤
      Real.sqrt (∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        Real.sqrt (∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2) := by
  set It : ℝ := ∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2
  set Iξ : ℝ := ∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt μ ψ f hα ξ β‖ ^ 2
  have hIt : 0 ≤ It := integral_nonneg fun _ ↦ by positivity
  have hIξ : 0 ≤ Iξ := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity
  have hiter := heisenberg_qpwpt_iterated μ ψ f hα ht hξ
  rw [show It * Iξ = (Real.sqrt It * Real.sqrt Iξ) ^ 2 by
    rw [mul_pow, Real.sq_sqrt hIt, Real.sq_sqrt hIξ]] at hiter
  have hsqrt := Real.sqrt_le_sqrt hiter
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt

private lemma integrable_freq_sq_norm_stft_sq_schwartz (gSch hSch : 𝓢(ℝ, ℂ)) :
    Integrable (fun p : ℝ × ℝ ↦
      p.2 ^ 2 * ‖Gabor.Euclidean.stft (gSch.toLp 2 volume) (hSch.toLp 2 volume) p.1 p.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
  let G : 𝓢(ℝ, ℂ) := 𝓕 gSch
  let H : 𝓢(ℝ, ℂ) := 𝓕 hSch
  let G₁ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) G
  let H₁ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) H
  have hG_lp : Lp.fourierTransformₗᵢ ℝ ℂ (gSch.toLp 2 volume) = G.toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq gSch
  have hH_lp : Lp.fourierTransformₗᵢ ℝ ℂ (hSch.toLp 2 volume) = H.toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq hSch
  have hstft_toLp : ∀ (φ₁ φ₂ : 𝓢(ℝ, ℂ)) (x ω : ℝ),
      Gabor.Euclidean.stft (φ₁.toLp 2 volume) (φ₂.toLp 2 volume) x ω =
        Gabor.Euclidean.stftFun φ₁ φ₂ x ω := fun φ₁ φ₂ x ω ↦ by
    have h1 : φ₁.toLp 2 (μ := volume) = (φ₁.memLp 2 volume).toLp (φ₁ : ℝ → ℂ) :=
      Lp.ext ((φ₁.coeFn_toLp 2 volume).trans (φ₁.memLp 2 volume).coeFn_toLp.symm)
    have h2 : φ₂.toLp 2 (μ := volume) = (φ₂.memLp 2 volume).toLp (φ₂ : ℝ → ℂ) :=
      Lp.ext ((φ₂.coeFn_toLp 2 volume).trans (φ₂.memLp 2 volume).coeFn_toLp.symm)
    rw [h1, h2, Gabor.Euclidean.stft_toLp_eq_stftFun (φ₁.memLp 2 volume) (φ₂.memLp 2 volume)]
  have hmul_stft : ∀ β ω : ℝ,
      (ω : ℂ) * Gabor.Euclidean.stftFun G H ω (-β) =
        Gabor.Euclidean.stftFun G H₁ ω (-β) - Gabor.Euclidean.stftFun G₁ H ω (-β) := fun β ω ↦ by
    rw [Gabor.Euclidean.stftFun_def, Gabor.Euclidean.stftFun_def, Gabor.Euclidean.stftFun_def,
      ← integral_const_mul]
    have hint_pair : ∀ (φ₁ φ₂ : 𝓢(ℝ, ℂ)), Integrable (fun ξ : ℝ ↦
        (φ₂ : ℝ → ℂ) ξ * star ((φ₁ : ℝ → ℂ) (ξ - ω)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, -β⟫_ℝ : ℂ))) volume := fun φ₁ φ₂ ↦ by
      have hsub : MemLp (fun ξ : ℝ ↦ star ((φ₁ : ℝ → ℂ) (ξ - ω))) 2 volume :=
        ((φ₁.memLp 2 volume).comp_measurePreserving
          (measurePreserving_sub_right (volume : Measure ℝ) ω)).star
      have hprod := (φ₂.memLp 2 volume).integrable_mul hsub
      refine hprod.norm.mono'
        (hprod.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [norm_mul, show -2 * Real.pi * Complex.I * (⟪ξ, -β⟫_ℝ : ℂ) =
          -Complex.I * ((2 * Real.pi * ⟪ξ, -β⟫_ℝ : ℝ) : ℂ) by push_cast; ring,
        norm_exp_neg_I_ofReal, mul_one, Pi.mul_apply]
    rw [← integral_sub (hint_pair G H₁) (hint_pair G₁ H)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only [G₁, H₁]
    rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id,
      SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id,
      id_eq, id_eq, Complex.real_smul, Complex.real_smul, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    push_cast; ring
  have hmp_rot : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.2, -p.1))
      (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    have hcomp : (fun p : ℝ × ℝ ↦ (p.2, -p.1)) =
        Prod.map (id : ℝ → ℝ) Neg.neg ∘ Prod.swap := rfl
    rw [hcomp]
    exact ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)).comp
      Measure.measurePreserving_swap
  have hrot_meas : Measurable (fun p : ℝ × ℝ ↦ (p.2, -p.1)) :=
    measurable_snd.prodMk measurable_fst.neg
  have hdom1 : Integrable (fun p : ℝ × ℝ ↦
      ‖Gabor.Euclidean.stft (G.toLp 2 volume) (H₁.toLp 2 volume) p.2 (-p.1)‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
    have h := Gabor.Euclidean.integrable_norm_stft_sq (G.toLp 2 volume) (H₁.toLp 2 volume)
    rw [← hmp_rot.map_eq] at h
    exact h.comp_measurable hrot_meas
  have hdom2 : Integrable (fun p : ℝ × ℝ ↦
      ‖Gabor.Euclidean.stft (G₁.toLp 2 volume) (H.toLp 2 volume) p.2 (-p.1)‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
    have h := Gabor.Euclidean.integrable_norm_stft_sq (G₁.toLp 2 volume) (H.toLp 2 volume)
    rw [← hmp_rot.map_eq] at h
    exact h.comp_measurable hrot_meas
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      p.2 ^ 2 * ‖Gabor.Euclidean.stft (gSch.toLp 2 volume) (hSch.toLp 2 volume) p.1 p.2‖ ^ 2) :=
    (continuous_snd.pow 2).mul ((Gabor.Euclidean.continuous_stft _ _).norm.pow 2)
  refine ((hdom1.const_mul 2).add (hdom2.const_mul 2)).mono' hcont.aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Pi.add_apply]
  have hft_norm := Gabor.Euclidean.norm_stft_fourierTransform
    (gSch.toLp 2 volume) (hSch.toLp 2 volume) p.2 (-p.1)
  rw [neg_neg, hG_lp, hH_lp] at hft_norm
  rw [Real.norm_of_nonneg (by positivity), ← hft_norm, hstft_toLp G H p.2 (-p.1)]
  have hnorm_prod : p.2 ^ 2 * ‖Gabor.Euclidean.stftFun G H p.2 (-p.1)‖ ^ 2 =
      ‖(p.2 : ℂ) * Gabor.Euclidean.stftFun G H p.2 (-p.1)‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm_prod, hmul_stft p.1 p.2, ← hstft_toLp G H₁ p.2 (-p.1), ← hstft_toLp G₁ H p.2 (-p.1)]
  set z₁ : ℂ := Gabor.Euclidean.stft (G.toLp 2 volume) (H₁.toLp 2 volume) p.2 (-p.1)
  set z₂ : ℂ := Gabor.Euclidean.stft (G₁.toLp 2 volume) (H.toLp 2 volume) p.2 (-p.1)
  have htri : ‖z₁ - z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_sub_le z₁ z₂
  have hsq1 : ‖z₁ - z₂‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]

/-- Unconditional Schwartz-space Heisenberg-type uncertainty inequality for `qpwptFun` when
`ψ, f ∈ 𝓢(ℝ, ℂ)` and `α > 0`. -/
theorem heisenberg_qpwpt_schwartz (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ} (hα : 0 < α) :
    ((2 * |μ.b|)⁻¹ * (∫ t : ℝ, ‖f t‖ ^ 2) * Real.sqrt (∫ t : ℝ, ‖ψ t‖ ^ 2)) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖f t‖ ^ 2) *
        (∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) := by
  have hψ₂ : MemLp (ψ : ℝ → ℂ) 2 volume := ψ.memLp 2 volume
  have hf₂ : MemLp (f : ℝ → ℂ) 2 volume := f.memLp 2 volume
  let ψLp : Lp ℂ 2 (volume : Measure ℝ) := hψ₂.toLp ψ
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf₂.toLp f
  have ht_int : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(fLp : ℝ → ℂ) t‖ ^ 2) volume :=
    (integrable_sq_mul_norm_sq_schwartz f).congr
      (hf₂.coeFn_toLp.symm.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  let gSch : 𝓢(ℝ, ℂ) := MeasureTheory.scaleCLE α hα.ne' ψ
  let hSch : 𝓢(ℝ, ℂ) := qpftConst μ.b •
    SchwartzMap.smulLeftCLM ℂ
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ))) f
  have hg_lp : dilateWaveletLp α hα ψLp = gSch.toLp 2 volume := by
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ α⁻¹ • t) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hα.ne')
    filter_upwards [coeFn_dilateWaveletLp α hα ψLp, gSch.coeFn_toLp 2 volume,
      hqmp.ae_eq_comp hψ₂.coeFn_toLp] with t ht1 ht2 ht3
    dsimp only [Function.comp_apply] at ht3
    rw [smul_eq_mul] at ht3
    rw [ht1, ht2, dilateWavelet_apply]
    dsimp only [gSch, ψLp]
    rw [MeasureTheory.scaleCLE_apply, abs_of_pos hα, Real.rpow_neg hα.le, ← Real.sqrt_eq_rpow,
      Complex.ofReal_inv, div_eq_inv_mul, ht3]
  have hh_lp : qpwptChirpSignalLp μ fLp = hSch.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_qpwptChirpSignalLp μ fLp, hSch.coeFn_toLp 2 volume,
      hf₂.coeFn_toLp] with t ht1 ht2 ht3
    rw [ht1, ht2, qpwptChirpSignalFun_apply, ht3]
    dsimp only [hSch]
    rw [smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpPoly (2 * μ.a) (2 * μ.d)),
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have hξ_int : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwpt μ ψLp fLp hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
    have hstft := integrable_freq_sq_norm_stft_sq_schwartz gSch hSch
    let c : ℝ := -μ.b / (2 * Real.pi)
    have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
    have hmap_vol : Measure.map (fun q : ℝ × ℝ ↦ (q.2, c * q.1)) (volume : Measure (ℝ × ℝ)) =
        ENNReal.ofReal |c⁻¹| • (volume : Measure (ℝ × ℝ)) := by
      have hcomp : (fun q : ℝ × ℝ ↦ (q.2, c * q.1)) =
          Prod.map (id : ℝ → ℝ) (c * ·) ∘ Prod.swap := rfl
      rw [hcomp, ← Measure.map_map (measurable_id.prodMap (measurable_const_mul c)) measurable_swap,
        Measure.volume_eq_prod, Measure.measurePreserving_swap.map_eq,
        ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul c),
        Measure.map_id, Real.map_volume_mul_left hc, Measure.prod_smul_right,
        ← Measure.volume_eq_prod]
    have hsmul := hstft.smul_measure (c := ENNReal.ofReal |c⁻¹|) ENNReal.ofReal_ne_top
    rw [← hmap_vol] at hsmul
    have hmeas_phi : Measurable (fun q : ℝ × ℝ ↦ (q.2, c * q.1)) :=
      measurable_snd.prodMk ((measurable_const_mul c).comp measurable_fst)
    have hcomp_int := (hsmul.comp_measurable hmeas_phi).const_mul (c ^ 2)⁻¹
    refine hcomp_int.congr (.of_forall fun q ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [norm_qpwpt_eq_norm_stft, hg_lp, hh_lp,
      show -μ.b * q.1 / (2 * Real.pi) = c * q.1 by dsimp only [c]; ring]
    field_simp [hc]
  have hmain := heisenberg_qpwpt_iterated μ ψLp fLp hα ht_int hξ_int
  have hnorm_f : ‖fLp‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    rw [norm_lp_sq_eq_integral fLp]
    exact integral_congr_ae (hf₂.coeFn_toLp.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have hnorm_ψ : ‖ψLp‖ = Real.sqrt (∫ t : ℝ, ‖ψ t‖ ^ 2) := by
    have hsq : ‖ψLp‖ ^ 2 = ∫ t : ℝ, ‖ψ t‖ ^ 2 := by
      rw [norm_lp_sq_eq_integral ψLp]
      exact integral_congr_ae (hψ₂.coeFn_toLp.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hint_t : ∫ t : ℝ, t ^ 2 * ‖(fLp : ℝ → ℂ) t‖ ^ 2 = ∫ t : ℝ, t ^ 2 * ‖f t‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have hint_q : (∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt μ ψLp fLp hα ξ β‖ ^ 2) =
      ∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun ξ ↦ integral_congr_ae (.of_forall fun β ↦ ?_))
    dsimp only
    rw [qpwpt_toLp_eq_qpwptFun μ hψ₂ hf₂ hα ξ β]
  rwa [hnorm_f, hnorm_ψ, hint_t, hint_q] at hmain

/-! ### Parameter Specializations -/

/-- Heisenberg-type uncertainty inequality for the linear canonical wave packet specialization
`QPFTParam.lct a b c hb`, with lower bound `((|b| / 2) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2`. -/
theorem heisenberg_qpwpt_lct (a b c : ℝ) (hb : b ≠ 0) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α)
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) volume)
    (hξ : Integrable (fun q : ℝ × ℝ ↦
      q.1 ^ 2 * ‖qpwpt (QPFTParam.lct a b c hb) ψ f hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ))) :
    ((|b| / 2) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        (∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt (QPFTParam.lct a b c hb) ψ f hα ξ β‖ ^ 2) := by
  have h := heisenberg_qpwpt_iterated (QPFTParam.lct a b c hb) ψ f hα ht hξ
  have hlhs : ((2 * |(QPFTParam.lct a b c hb).b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 =
      ((|b| / 2) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 := by
    rw [QPFTParam.lct_b, abs_div, abs_neg, abs_one]
    have hb0 : |b| ≠ 0 := abs_ne_zero.mpr hb
    congr 1; field_simp [hb0]
  rwa [hlhs] at h

/-- Heisenberg-type uncertainty inequality for the fractional wave packet specialization
`QPFTParam.frft θ hsin`, with lower bound `((Real.sin θ / 2) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2`. -/
theorem heisenberg_qpwpt_frft (θ : ℝ) (hsin : Real.sin θ ≠ 0)
    (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) volume)
    (hξ : Integrable (fun q : ℝ × ℝ ↦
      q.1 ^ 2 * ‖qpwpt (QPFTParam.frft θ hsin) ψ f hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ))) :
    ((Real.sin θ / 2) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        (∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt (QPFTParam.frft θ hsin) ψ f hα ξ β‖ ^ 2) := by
  have h := heisenberg_qpwpt_iterated (QPFTParam.frft θ hsin) ψ f hα ht hξ
  have hlhs : ((2 * |(QPFTParam.frft θ hsin).b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 =
      ((Real.sin θ / 2) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 := by
    rw [QPFTParam.frft_b, abs_neg, abs_inv]
    have hsin0 : |Real.sin θ| ≠ 0 := abs_ne_zero.mpr hsin
    have hinv : (2 * |Real.sin θ|⁻¹)⁻¹ = |Real.sin θ| / 2 := by field_simp [hsin0]
    rw [hinv, mul_pow, mul_pow, div_pow, sq_abs, ← div_pow, ← mul_pow, ← mul_pow]
  rwa [hlhs] at h

/-- Heisenberg-type uncertainty inequality for the classical wave packet specialization
`QPFTParam.classicalWPT`, with lower bound `((1 / 2 : ℝ) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2`. -/
theorem heisenberg_qpwpt_classicalWPT (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) volume)
    (hξ : Integrable (fun q : ℝ × ℝ ↦
      q.1 ^ 2 * ‖qpwpt QPFTParam.classicalWPT ψ f hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ))) :
    ((1 / 2 : ℝ) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        (∫ ξ : ℝ, ∫ β : ℝ, ξ ^ 2 * ‖qpwpt QPFTParam.classicalWPT ψ f hα ξ β‖ ^ 2) := by
  have h := heisenberg_qpwpt_iterated QPFTParam.classicalWPT ψ f hα ht hξ
  have hlhs : ((2 * |QPFTParam.classicalWPT.b|)⁻¹ * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 =
      ((1 / 2 : ℝ) * ‖f‖ ^ 2 * ‖ψ‖) ^ 2 := by
    rw [QPFTParam.classicalWPT_b]; norm_num
  rwa [hlhs] at h

end

end Papers.arxiv_2202_12942
