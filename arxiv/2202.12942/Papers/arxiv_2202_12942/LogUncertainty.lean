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

public import PaperLib.Analysis.Fourier.Uncertainty.BecknerLogReal
public import Papers.arxiv_2202_12942.LiebUncertainty
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Beckner Logarithmic Uncertainty Principle for the Quadratic-Phase Wave Packet Transform

This module formalizes the Schwartz-window realization and Beckner's logarithmic uncertainty
principle for the quadratic-phase wave packet transform (QP-WPT) in Section 4 (`\label{sec 4}`,
`main.tex:550–595`) of `main.tex` (`arXiv:2202.12942v1`),
*"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar
Urynbassarova, and Altyn Urynbassarova, under standard Lean axioms.

## Main declarations

* Schwartz-window construction: `qpwptFourierWindowSchwartz`, `qpwptFourierWindowSchwartz_def`,
  `qpwptFourierWindowSchwartz_apply`.
* Unconditional phase-space logarithmic integrability:
  `integrable_log_abs_mul_norm_qpwptFun_sq_schwartz`,
  `integrable_log_abs_mul_norm_qpwpt_sq_schwartz`.
* Sharp and paper-constant logarithmic uncertainty inequalities:
  `logarithmic_uncertainty_qpwpt_prod_sharp`, `logarithmic_uncertainty_qpwpt_sharp`,
  `logarithmic_uncertainty_qpwpt_prod`, `logarithmic_uncertainty_qpwpt`,
  `logarithmic_uncertainty_qpwptFun`.

## Source correspondence

Corresponds to Theorem 4.2 (`\label{log eqn}`, `main.tex:550–595`) of
`main.tex` (`arXiv:2202.12942v1`).

See `README.md#formalization-notes` for details on the Schwartz regularity hypothesis on `ψ`
required for `g_β ∈ 𝓢(ℝ, ℂ)` (`main.tex:562`), the `|b|` Jacobian in Eq. (4.10), and the
sharp angular-frequency constant `+ log 2` versus the cycle-frequency constant `- log π` in
Eq. (4.8).
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform ComplexConjugate Complex SchwartzMap Pointwise

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma hasTemperateGrowth_chirpExp (μ : QPFTParam) :
    Function.HasTemperateGrowth
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ))) := by
  have hpoly : Function.HasTemperateGrowth (fun t : ℝ ↦ 2 * μ.a * t ^ 2 + 2 * μ.d * t) := by
    fun_prop
  have hcomp := Complex.hasTemperateGrowth_exp_mul_I.comp hpoly
  refine (show (fun t : ℝ ↦
      Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ))) =
      (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) ∘
        (fun t : ℝ ↦ 2 * μ.a * t ^ 2 + 2 * μ.d * t) from ?_) ▸ hcomp
  ext t; dsimp only [Function.comp_apply]; rw [mul_comm]

private lemma hasTemperateGrowth_star_dilateWavelet (ψ : 𝓢(ℝ, ℂ)) (β α : ℝ) :
    Function.HasTemperateGrowth (fun t : ℝ ↦ star (dilateWavelet α (ψ : ℝ → ℂ) (t - β))) := by
  have haff : Function.HasTemperateGrowth (fun t : ℝ ↦ (t - β) * α⁻¹) := by fun_prop
  have hψ_comp : Function.HasTemperateGrowth (fun t : ℝ ↦ (ψ : ℝ → ℂ) ((t - β) / α)) := by
    simpa only [Function.comp_def, div_eq_mul_inv] using ψ.hasTemperateGrowth.comp haff
  have hconst : Function.HasTemperateGrowth (fun _ : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ)) := by fun_prop
  have hdil_eq : (fun t : ℝ ↦ dilateWavelet α (ψ : ℝ → ℂ) (t - β)) =
      (fun _ : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ)) • (fun t : ℝ ↦ (ψ : ℝ → ℂ) ((t - β) / α)) := by
    ext t; exact dilateWavelet_apply α ψ (t - β)
  have hdil : Function.HasTemperateGrowth (fun t : ℝ ↦ dilateWavelet α (ψ : ℝ → ℂ) (t - β)) :=
    hdil_eq ▸ hconst.smul hψ_comp
  have hconj := Complex.conjCLE.toContinuousLinearEquiv.hasTemperateGrowth.comp hdil
  have hfn : (fun t : ℝ ↦ star (dilateWavelet α (ψ : ℝ → ℂ) (t - β))) =
      Complex.conjCLE.toContinuousLinearEquiv ∘
        (fun t : ℝ ↦ dilateWavelet α (ψ : ℝ → ℂ) (t - β)) := rfl
  rwa [hfn]

private lemma hasTemperateGrowth_windowMultiplier (μ : QPFTParam) (ψ : 𝓢(ℝ, ℂ)) (β α : ℝ) :
    Function.HasTemperateGrowth (fun t : ℝ ↦
      Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
        star (dilateWavelet α (ψ : ℝ → ℂ) (t - β))) :=
  (hasTemperateGrowth_chirpExp μ).smul (hasTemperateGrowth_star_dilateWavelet ψ β α)

/-- Schwartz-space realization of the chirp-windowed signal `qpwptFourierWindowFun μ ψ f β α`
for `ψ, f ∈ 𝓢(ℝ, ℂ)`. -/
def qpwptFourierWindowSchwartz (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) (β α : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
      star (dilateWavelet α (ψ : ℝ → ℂ) (t - β))) f

/-- Definitional unfolding of `qpwptFourierWindowSchwartz`. -/
theorem qpwptFourierWindowSchwartz_def (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) (β α : ℝ) :
    qpwptFourierWindowSchwartz μ ψ f β α =
      SchwartzMap.smulLeftCLM ℂ
        (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
          star (dilateWavelet α (ψ : ℝ → ℂ) (t - β))) f := by rfl

/-- Pointwise agreement of `qpwptFourierWindowSchwartz` with `qpwptFourierWindowFun`. -/
@[simp, grind =]
theorem qpwptFourierWindowSchwartz_apply (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) (β α t : ℝ) :
    (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t =
      qpwptFourierWindowFun μ ψ f β α t := by
  rw [qpwptFourierWindowSchwartz_def,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_windowMultiplier μ ψ β α),
    smul_eq_mul, qpwptFourierWindowFun_apply]
  ring

private lemma qpwpt_schwartz_eq_qpwptFun (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) :
    qpwpt μ (ψ.toLp 2) (f.toLp 2) hα ξ β = qpwptFun μ ψ f ξ β α :=
  qpwpt_toLp_eq_qpwptFun μ (ψ.memLp 2 volume) (f.memLp 2 volume) hα ξ β

private lemma lintegral_sub_left_real (G : ℝ → ℝ≥0∞) (t : ℝ) :
    (∫⁻ β : ℝ, G (t - β)) = ∫⁻ u : ℝ, G u := by
  have h1 : (fun β : ℝ ↦ G (t - β)) = fun β : ℝ ↦ G (t + -β) := by ext β; rw [sub_eq_add_neg]
  rw [h1, lintegral_neg_eq_self (fun u : ℝ ↦ G (t + u)), lintegral_add_left_eq_self G t]

private lemma integral_sub_left_real (G : ℝ → ℝ) (t : ℝ) :
    (∫ β : ℝ, G (t - β)) = ∫ u : ℝ, G u := by
  have h1 : (fun β : ℝ ↦ G (t - β)) = fun β : ℝ ↦ G (t + -β) := by ext β; rw [sub_eq_add_neg]
  rw [h1, integral_neg_eq_self (fun u : ℝ ↦ G (t + u)), integral_add_left_eq_self G t]

private lemma integrable_mul_translate_sub {F G : ℝ → ℝ} (hF : Integrable F volume)
    (hG : Integrable G volume) :
    Integrable (fun p : ℝ × ℝ ↦ F p.1 * G (p.1 - p.2)) (volume : Measure (ℝ × ℝ)) := by
  have hmp : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.1 - p.2))
      (volume.prod volume) (volume.prod volume) := by
    have hcomp : (fun p : ℝ × ℝ ↦ (p.1, p.1 - p.2)) =
        (fun q : ℝ × ℝ ↦ (q.1, q.1 + q.2)) ∘ Prod.map id Neg.neg := by
      ext p <;> simp [sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_prod_add volume volume).comp
      ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume))
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F p.1 * G (p.1 - p.2))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact (hF.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
      (hG.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp hmp.quasiMeasurePreserving))
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, Measure.volume_eq_prod]
  have hae_prod : AEMeasurable (fun p : ℝ × ℝ ↦ ‖F p.1 * G (p.1 - p.2)‖ₑ)
      (volume.prod volume) := by rw [← Measure.volume_eq_prod]; exact hmeas.eNorm
  rw [lintegral_prod _ hae_prod]
  calc ∫⁻ t : ℝ, ∫⁻ β : ℝ, ‖F t * G (t - β)‖ₑ
      = ∫⁻ t : ℝ, ‖F t‖ₑ * ∫⁻ β : ℝ, ‖G (t - β)‖ₑ := by
        refine lintegral_congr fun t ↦ ?_
        simp_rw [eNorm_mul]
        exact lintegral_const_mul'' _
          ((hG.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
            ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.comp
              (measurePreserving_add_left volume (-t)).quasiMeasurePreserving)).congr
            (.of_forall fun β ↦ by dsimp only [Function.comp_apply]; ring_nf))
    _ = ∫⁻ t : ℝ, ‖F t‖ₑ * ∫⁻ u : ℝ, ‖G u‖ₑ := by
        refine lintegral_congr fun t ↦ ?_; rw [lintegral_sub_left_real (fun u ↦ ‖G u‖ₑ) t]
    _ = (∫⁻ t : ℝ, ‖F t‖ₑ) * (∫⁻ u : ℝ, ‖G u‖ₑ) :=
        lintegral_mul_const'' _ hF.aestronglyMeasurable.eNorm
    _ < ⊤ := ENNReal.mul_lt_top hF.hasFiniteIntegral hG.hasFiniteIntegral

private lemma integral_mul_translate_sub {F G : ℝ → ℝ} (hF : Integrable F volume)
    (hG : Integrable G volume) :
    Integrable (fun β : ℝ ↦ ∫ t : ℝ, F t * G (t - β)) volume ∧
      (∫ β : ℝ, ∫ t : ℝ, F t * G (t - β)) = (∫ t : ℝ, F t) * (∫ u : ℝ, G u) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ F p.1 * G (p.1 - p.2)) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using integrable_mul_translate_sub hF hG
  refine ⟨hprod.swap.integral_prod_left, ?_⟩
  rw [← integral_integral_swap hprod]
  calc ∫ t : ℝ, ∫ β : ℝ, F t * G (t - β)
      = ∫ t : ℝ, F t * ∫ β : ℝ, G (t - β) :=
        integral_congr_ae (.of_forall fun t ↦ integral_const_mul (F t) _)
    _ = ∫ t : ℝ, F t * ∫ u : ℝ, G u :=
        integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [integral_sub_left_real G t])
    _ = (∫ t : ℝ, F t) * (∫ u : ℝ, G u) := integral_mul_const _ F

private def qpwptChirpSchwartz (μ : QPFTParam) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun t : ℝ ↦ Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ))) f

private lemma qpwptChirpSchwartz_apply (μ : QPFTParam) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (qpwptChirpSchwartz μ f : ℝ → ℂ) t =
      Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) * f t := by
  rw [qpwptChirpSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_chirpExp μ),
    smul_eq_mul]

private def conjDilateSchwartz (ψ : 𝓢(ℝ, ℂ)) {α : ℝ} (hα : 0 < α) : 𝓢(ℝ, ℂ) :=
  (((Real.sqrt α)⁻¹ : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (Units.mk0 α⁻¹ (inv_ne_zero hα.ne')) : ℝ ≃L[ℝ] ℝ)
      ψ).postcompCLM Complex.conjCLE.toContinuousLinearMap

private lemma conjDilateSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) {α : ℝ} (hα : 0 < α) (u : ℝ) :
    (conjDilateSchwartz ψ hα : ℝ → ℂ) u = star (dilateWavelet α (ψ : ℝ → ℂ) u) := by
  simp [conjDilateSchwartz, smul_apply, dilateWavelet_apply, div_eq_inv_mul]

private lemma hasDerivAt_comp_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → F} {u' : F} (t β : ℝ) (hu : HasDerivAt u u' (t - β)) :
    HasDerivAt (fun s : ℝ ↦ u (s - β)) u' t := by
  simpa only [Function.comp_def, one_smul] using hu.scomp t ((hasDerivAt_id' t).sub_const β)

private lemma deriv_qpwptFourierWindowSchwartz (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) (β t : ℝ) :
    deriv (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t =
      SchwartzMap.derivCLM ℂ ℂ (qpwptChirpSchwartz μ f) t *
        (conjDilateSchwartz ψ hα : ℝ → ℂ) (t - β) +
      (qpwptChirpSchwartz μ f : ℝ → ℂ) t *
        SchwartzMap.derivCLM ℂ ℂ (conjDilateSchwartz ψ hα) (t - β) := by
  let f₁ := qpwptChirpSchwartz μ f
  let ψ_α := conjDilateSchwartz ψ hα
  have hfun : (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) =
      fun s : ℝ ↦ (f₁ : ℝ → ℂ) s * (ψ_α : ℝ → ℂ) (s - β) := by
    ext s
    rw [qpwptFourierWindowSchwartz_apply, qpwptFourierWindowFun_apply, qpwptChirpSchwartz_apply,
      conjDilateSchwartz_apply]
  have hd1 : HasDerivAt (f₁ : ℝ → ℂ) (SchwartzMap.derivCLM ℂ ℂ f₁ t) t := by
    rw [SchwartzMap.derivCLM_apply (𝕜 := ℂ)]; exact f₁.hasDerivAt t
  have hd2 : HasDerivAt (fun s : ℝ ↦ (ψ_α : ℝ → ℂ) (s - β))
      (SchwartzMap.derivCLM ℂ ℂ ψ_α (t - β)) t := by
    rw [SchwartzMap.derivCLM_apply (𝕜 := ℂ)]
    exact hasDerivAt_comp_sub_const t β (ψ_α.hasDerivAt (t - β))
  rw [hfun]
  exact (hd1.mul hd2).deriv

private lemma exists_integrable_norm_qpwptFun_sq_le (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    ∃ J : ℝ → ℝ, Integrable J volume ∧ ∀ ξ β : ℝ, ‖qpwptFun μ ψ f ξ β α‖ ^ 2 ≤ J β := by
  let f₁ := qpwptChirpSchwartz μ f
  let ψ_α := conjDilateSchwartz ψ hα
  have hJ_int : Integrable (fun β : ℝ ↦ (|μ.b| / (2 * Real.pi)) * (∫ s : ℝ, ‖(f₁ : ℝ → ℂ) s‖) *
      ∫ t : ℝ, ‖(f₁ : ℝ → ℂ) t‖ * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2) volume :=
    ((integral_mul_translate_sub f₁.integrable.norm
      ((ψ_α.memLp 2 volume).integrable_norm_pow two_ne_zero)).1).const_mul _
  refine ⟨_, hJ_int, fun ξ β ↦ ?_⟩
  set M : ℝ := ∫ s : ℝ, ‖(f₁ : ℝ → ℂ) s‖
  set I : ℝ := ∫ t : ℝ, ‖(f₁ : ℝ → ℂ) t‖ * ‖(ψ_α : ℝ → ℂ) (t - β)‖
  set J₀ : ℝ := ∫ t : ℝ, ‖(f₁ : ℝ → ℂ) t‖ * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2
  have hM_nn : 0 ≤ M := integral_nonneg fun s ↦ norm_nonneg ((f₁ : ℝ → ℂ) s)
  have hI_nn : 0 ≤ I := integral_nonneg fun t ↦
    mul_nonneg (norm_nonneg ((f₁ : ℝ → ℂ) t)) (norm_nonneg ((ψ_α : ℝ → ℂ) (t - β)))
  have hA_int : Integrable (fun t : ℝ ↦ ‖(f₁ : ℝ → ℂ) t‖) volume := f₁.integrable.norm
  have hB_bdd : ∀ t : ℝ, ‖(ψ_α : ℝ → ℂ) (t - β)‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ_α :=
    fun t ↦ SchwartzMap.norm_le_seminorm ℝ ψ_α (t - β)
  have hAB_int : Integrable (fun t : ℝ ↦ ‖(f₁ : ℝ → ℂ) t‖ * ‖(ψ_α : ℝ → ℂ) (t - β)‖) volume := by
    refine (hA_int.const_mul (SchwartzMap.seminorm ℝ 0 0 ψ_α)).mono'
      ((f₁.continuous.norm.mul
        (ψ_α.continuous.comp (continuous_id.sub continuous_const)).norm).aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    have hn1 : 0 ≤ ‖(f₁ : ℝ → ℂ) t‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖(ψ_α : ℝ → ℂ) (t - β)‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hn1 hn2), mul_comm (SchwartzMap.seminorm ℝ 0 0 ψ_α)]
    exact mul_le_mul_of_nonneg_left (hB_bdd t) hn1
  have hAB2_int :
      Integrable (fun t : ℝ ↦ ‖(f₁ : ℝ → ℂ) t‖ * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2) volume := by
    refine (hA_int.const_mul ((SchwartzMap.seminorm ℝ 0 0 ψ_α) ^ 2)).mono'
      ((f₁.continuous.norm.mul
        ((ψ_α.continuous.comp (continuous_id.sub continuous_const)).norm.pow
          2)).aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    have hn1 : 0 ≤ ‖(f₁ : ℝ → ℂ) t‖ := norm_nonneg _
    have hn2 : 0 ≤ ‖(ψ_α : ℝ → ℂ) (t - β)‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hn1 (sq_nonneg _)),
      mul_comm ((SchwartzMap.seminorm ℝ 0 0 ψ_α) ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn2 (hB_bdd t) 2) hn1
  have hcs : I ^ 2 ≤ M * J₀ := by
    rcases hM_nn.eq_or_lt with hM0 | hM_pos
    · have hI_le : I ≤ SchwartzMap.seminorm ℝ 0 0 ψ_α * M := by
        rw [← integral_const_mul]
        refine integral_mono hAB_int (hA_int.const_mul _) fun t ↦ ?_
        dsimp only; rw [mul_comm (SchwartzMap.seminorm ℝ 0 0 ψ_α)]
        exact mul_le_mul_of_nonneg_left (hB_bdd t) (norm_nonneg ((f₁ : ℝ → ℂ) t))
      rw [← hM0, mul_zero] at hI_le
      rw [le_antisymm hI_le hI_nn, ← hM0]; simp
    · have hquad_nn : 0 ≤ ∫ t : ℝ,
          ‖(f₁ : ℝ → ℂ) t‖ * (M * ‖(ψ_α : ℝ → ℂ) (t - β)‖ - I) ^ 2 :=
        integral_nonneg fun t ↦ mul_nonneg (norm_nonneg ((f₁ : ℝ → ℂ) t)) (sq_nonneg _)
      let p₁ : ℝ → ℝ := fun t ↦ M ^ 2 * (‖(f₁ : ℝ → ℂ) t‖ * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2)
      let p₂ : ℝ → ℝ := fun t ↦ (2 * M * I) * (‖(f₁ : ℝ → ℂ) t‖ * ‖(ψ_α : ℝ → ℂ) (t - β)‖)
      let p₃ : ℝ → ℝ := fun t ↦ I ^ 2 * ‖(f₁ : ℝ → ℂ) t‖
      have hp₁ : Integrable p₁ volume := hAB2_int.const_mul _
      have hp₂ : Integrable p₂ volume := hAB_int.const_mul _
      have hp₃ : Integrable p₃ volume := hA_int.const_mul _
      have hquad_eq : (∫ t : ℝ, ‖(f₁ : ℝ → ℂ) t‖ * (M * ‖(ψ_α : ℝ → ℂ) (t - β)‖ - I) ^ 2) =
          M * (M * J₀ - I ^ 2) := by
        calc (∫ t : ℝ, ‖(f₁ : ℝ → ℂ) t‖ * (M * ‖(ψ_α : ℝ → ℂ) (t - β)‖ - I) ^ 2)
            = ∫ t : ℝ, (p₁ t - p₂ t) + p₃ t :=
              integral_congr_ae (.of_forall fun t ↦ by dsimp only [p₁, p₂, p₃]; ring)
          _ = (∫ t : ℝ, p₁ t - p₂ t) + ∫ t : ℝ, p₃ t :=
              integral_add (f := fun t ↦ p₁ t - p₂ t) (g := p₃) (hp₁.sub hp₂) hp₃
          _ = (∫ t : ℝ, p₁ t) - (∫ t : ℝ, p₂ t) + ∫ t : ℝ, p₃ t := by
              rw [integral_sub hp₁ hp₂]
          _ = M * (M * J₀ - I ^ 2) := by
              dsimp only [p₁, p₂, p₃]
              rw [integral_const_mul, integral_const_mul, integral_const_mul]
              dsimp only [M, I, J₀]; ring
      rw [hquad_eq] at hquad_nn
      linarith [nonneg_of_mul_nonneg_right hquad_nn hM_pos]
  have hpt : ‖paperFourier (qpwptFourierWindowFun μ ψ f β α) (-μ.b * ξ)‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * I := by
    rw [paperFourier_def, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hAB_int
      (.of_forall fun t ↦ ?_)
    dsimp only
    have hexp1 : ‖Complex.exp (-Complex.I * (t : ℂ) * ((-μ.b * ξ : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * (t : ℂ) * ((-μ.b * ξ : ℝ) : ℂ) =
        Complex.I * ((μ.b * t * ξ : ℝ) : ℂ) by push_cast; ring, norm_exp_I_ofReal]
    rw [norm_mul, hexp1, mul_one, ← qpwptFourierWindowSchwartz_apply,
      show (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t =
        (f₁ : ℝ → ℂ) t * (ψ_α : ℝ → ℂ) (t - β) by
        rw [qpwptFourierWindowSchwartz_apply, qpwptFourierWindowFun_apply,
          qpwptChirpSchwartz_apply, conjDilateSchwartz_apply],
      norm_mul]
  rw [norm_qpwptFun_sq_eq_norm_paperFourier_sq]
  calc |μ.b| * ‖paperFourier (qpwptFourierWindowFun μ ψ f β α) (-μ.b * ξ)‖ ^ 2
      ≤ |μ.b| * ((Real.sqrt (2 * Real.pi))⁻¹ * I) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hpt 2) (abs_nonneg _)
    _ = (|μ.b| / (2 * Real.pi)) * I ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le]; ring
    _ ≤ (|μ.b| / (2 * Real.pi)) * (M * J₀) :=
        mul_le_mul_of_nonneg_left hcs (div_nonneg (abs_nonneg _) Real.two_pi_pos.le)
    _ = (|μ.b| / (2 * Real.pi)) * M * J₀ := by ring

private lemma integral_sq_mul_norm_qpwptFun_sq (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) (β α : ℝ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) volume ∧
      (∫ ξ : ℝ, ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) =
        (μ.b ^ 2)⁻¹ * ∫ t : ℝ, ‖deriv (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t‖ ^ 2 := by
  let g : 𝓢(ℝ, ℂ) := qpwptFourierWindowSchwartz μ ψ f β α
  let g' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ g
  have hc : -μ.b / (2 * Real.pi) ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
  have hg'_eq : (g' : ℝ → ℂ) = deriv (g : ℝ → ℂ) := by
    ext t; exact SchwartzMap.derivCLM_apply (𝕜 := ℂ) g t
  have hft_deriv : ∀ ω : ℝ, ‖((𝓕 g' : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ω‖ ^ 2 =
      4 * Real.pi ^ 2 * ω ^ 2 * ‖((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ω‖ ^ 2 := fun ω ↦ by
    have h1 : ((𝓕 g' : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ω =
        (2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)) • ((𝓕 g : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ω := by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, hg'_eq]
      exact congrFun (Real.fourier_deriv g.integrable g.differentiable
        (hg'_eq ▸ g'.integrable)) ω
    rw [h1, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs]
    ring
  have hpt : ∀ ξ : ℝ, ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2 =
      (|μ.b| / (2 * Real.pi * μ.b ^ 2)) *
        ‖((𝓕 g' : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ((-μ.b / (2 * Real.pi)) * ξ)‖ ^ 2 := fun ξ ↦ by
    have harg : (-μ.b * ξ) / (2 * Real.pi) = (-μ.b / (2 * Real.pi)) * ξ := by ring
    rw [norm_qpwptFun_sq_eq_norm_paperFourier_sq,
      show qpwptFourierWindowFun μ ψ f β α = (g : ℝ → ℂ) by
        ext t; exact (qpwptFourierWindowSchwartz_apply μ ψ f β α t).symm,
      paperFourier_eq_fourier, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt Real.two_pi_pos.le, ← SchwartzMap.fourier_coe, harg,
      hft_deriv ((-μ.b / (2 * Real.pi)) * ξ)]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [μ.hb, hpi]
    ring
  have hg'_sq_int : Integrable (fun ω : ℝ ↦ ‖((𝓕 g' : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ω‖ ^ 2) volume :=
    ((𝓕 g').memLp 2 volume).integrable_norm_pow two_ne_zero
  have hint : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) volume := by
    refine ((hg'_sq_int.comp_mul_left' hc).const_mul (|μ.b| / (2 * Real.pi * μ.b ^ 2))).congr
      (.of_forall fun ξ ↦ ?_)
    dsimp only [Function.comp_apply]; exact (hpt ξ).symm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (.of_forall hpt), integral_const_mul]
  have hscale := Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ ‖((𝓕 g' : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ω‖ ^ 2) (-μ.b / (2 * Real.pi))
  have habs : |(-μ.b / (2 * Real.pi))⁻¹| = (2 * Real.pi) / |μ.b| := by
    rw [abs_inv, abs_div, abs_neg, abs_of_pos Real.two_pi_pos, inv_div]
  rw [habs, smul_eq_mul] at hscale
  rw [hscale, SchwartzMap.integral_norm_sq_fourier g']
  have hderiv_int : (∫ x : ℝ, ‖(g' : ℝ → ℂ) x‖ ^ 2) = ∫ t : ℝ, ‖deriv (g : ℝ → ℂ) t‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [g']; rw [SchwartzMap.derivCLM_apply (𝕜 := ℂ) g t]
  rw [hderiv_int]
  dsimp only [g]
  have hb_abs : |μ.b| ≠ 0 := abs_ne_zero.mpr μ.hb
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hb_abs, μ.hb, hpi]

private lemma integrable_norm_sq_mul_translate_schwartz (u v : 𝓢(ℝ, ℂ)) (β : ℝ) :
    Integrable (fun t : ℝ ↦ ‖(u : ℝ → ℂ) t‖ ^ 2 * ‖(v : ℝ → ℂ) (t - β)‖ ^ 2) volume := by
  have hu_int : Integrable (fun t : ℝ ↦ ‖(u : ℝ → ℂ) t‖ ^ 2) volume :=
    (u.memLp 2 volume).integrable_norm_pow two_ne_zero
  refine (hu_int.const_mul ((SchwartzMap.seminorm ℝ 0 0 v) ^ 2)).mono'
    (((u.continuous.norm.pow 2).mul
      ((v.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2)).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    mul_comm ((SchwartzMap.seminorm ℝ 0 0 v) ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg ((v : ℝ → ℂ) (t - β)))
      (SchwartzMap.norm_le_seminorm ℝ v (t - β)) 2) (sq_nonneg _)

private lemma exists_integrable_sq_mul_norm_qpwptFun_sq_le (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ))
    {α : ℝ} (hα : 0 < α) :
    ∃ D : ℝ → ℝ, Integrable D volume ∧
      ∀ β : ℝ, (∫ ξ : ℝ, ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) ≤ D β := by
  let f₁ := qpwptChirpSchwartz μ f
  let ψ_α := conjDilateSchwartz ψ hα
  let f₁' := SchwartzMap.derivCLM ℂ ℂ f₁
  let ψ_α' := SchwartzMap.derivCLM ℂ ℂ ψ_α
  have hD₁ : Integrable
      (fun β : ℝ ↦ 2 * ∫ t : ℝ, ‖(f₁' : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2) volume :=
    (integral_mul_translate_sub ((f₁'.memLp 2 volume).integrable_norm_pow two_ne_zero)
      ((ψ_α.memLp 2 volume).integrable_norm_pow two_ne_zero)).1.const_mul 2
  have hD₂ : Integrable
      (fun β : ℝ ↦ 2 * ∫ t : ℝ, ‖(f₁ : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α' : ℝ → ℂ) (t - β)‖ ^ 2) volume :=
    (integral_mul_translate_sub ((f₁.memLp 2 volume).integrable_norm_pow two_ne_zero)
      ((ψ_α'.memLp 2 volume).integrable_norm_pow two_ne_zero)).1.const_mul 2
  refine ⟨_, (hD₁.add hD₂).const_mul (μ.b ^ 2)⁻¹, fun β ↦ ?_⟩
  rw [(integral_sq_mul_norm_qpwptFun_sq μ ψ f β α).2]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
  simp only [Pi.add_apply]
  have hi1 := integrable_norm_sq_mul_translate_schwartz f₁' ψ_α β
  have hi2 := integrable_norm_sq_mul_translate_schwartz f₁ ψ_α' β
  have hg'_int : Integrable
      (fun t : ℝ ↦ ‖deriv (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t‖ ^ 2) volume := by
    have heq : (fun t : ℝ ↦ ‖deriv (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t‖ ^ 2) =
        fun t : ℝ ↦ ‖(SchwartzMap.derivCLM ℂ ℂ
          (qpwptFourierWindowSchwartz μ ψ f β α) : ℝ → ℂ) t‖ ^ 2 := by
      ext t; rw [SchwartzMap.derivCLM_apply (𝕜 := ℂ)]
    rw [heq]
    exact ((SchwartzMap.derivCLM ℂ ℂ (qpwptFourierWindowSchwartz μ ψ f β α)).memLp 2
      volume).integrable_norm_pow two_ne_zero
  calc (∫ t : ℝ, ‖deriv (qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t‖ ^ 2)
      ≤ ∫ t : ℝ, (2 * (‖(f₁' : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2) +
          2 * (‖(f₁ : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α' : ℝ → ℂ) (t - β)‖ ^ 2)) := by
        refine integral_mono hg'_int
          (Integrable.add (f := fun t ↦ 2 * (‖(f₁' : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2))
            (g := fun t ↦ 2 * (‖(f₁ : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α' : ℝ → ℂ) (t - β)‖ ^ 2))
            (hi1.const_mul 2) (hi2.const_mul 2)) fun t ↦ ?_
        dsimp only [f₁, ψ_α, f₁', ψ_α']
        rw [deriv_qpwptFourierWindowSchwartz μ ψ f hα β t]
        set z : ℂ := SchwartzMap.derivCLM ℂ ℂ (qpwptChirpSchwartz μ f) t *
          (conjDilateSchwartz ψ hα : ℝ → ℂ) (t - β)
        set w : ℂ := (qpwptChirpSchwartz μ f : ℝ → ℂ) t *
          SchwartzMap.derivCLM ℂ ℂ (conjDilateSchwartz ψ hα) (t - β)
        have hsq : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
          have htri := norm_add_le z w
          nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg (z + w)]
        simpa only [z, w, norm_mul, mul_pow] using hsq
    _ = 2 * (∫ t : ℝ, ‖(f₁' : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2) +
          2 * (∫ t : ℝ, ‖(f₁ : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α' : ℝ → ℂ) (t - β)‖ ^ 2) := by
        rw [integral_add (f := fun t ↦ 2 * (‖(f₁' : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α : ℝ → ℂ) (t - β)‖ ^ 2))
          (g := fun t ↦ 2 * (‖(f₁ : ℝ → ℂ) t‖ ^ 2 * ‖(ψ_α' : ℝ → ℂ) (t - β)‖ ^ 2))
          (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul, integral_const_mul]

private lemma integrableOn_abs_log_Icc :
    IntegrableOn (fun ξ : ℝ ↦ |Real.log (|ξ|)|) (Icc (-1 : ℝ) 1) volume := by
  have hrpow : IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Icc (-1 : ℝ) 1) volume := by
    have h01 : IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume :=
      (by simpa [uIoc_of_le zero_le_one] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := 1) (by norm_num : (-1 : ℝ) < -1 / 2)).1 :
        IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume).congr_fun
        (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
    have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Ioc (-1 : ℝ) 0) volume := by
      have hcomp := (h01.mono_set Ioo_subset_Ioc_self).comp_neg
      rw [show -Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 by ext x; simp [and_comm]] at hcomp
      exact (hcomp.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Ioo).congr_set_ae
        Ioo_ae_eq_Ioc.symm
    exact ((by rw [← Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one]; exact hneg.union h01 :
      IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Ioc (-1 : ℝ) 1) volume)).congr_set_ae
      Ioc_ae_eq_Icc.symm
  refine (hrpow.const_mul 2).mono'
    ((continuous_abs.measurable.comp
      (Real.measurable_log.comp continuous_abs.measurable)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · simp
  · have habs_pos : 0 < |ξ| := abs_pos.mpr hξ0
    rw [abs_of_nonpos (Real.log_nonpos habs_pos.le (abs_le.mpr hξ)), ← Real.log_inv]
    have hle := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos habs_pos (-1 / 2))).trans
      (sub_le_self _ zero_le_one)
    rw [Real.log_rpow habs_pos] at hle
    rw [Real.log_inv]; linarith

private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : Integrable u ν) (hv : Integrable v ν) :
    Integrable (fun x ↦ u x + v x) ν :=
  hu.add hv

private lemma integrable_sub_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : Integrable u ν) (hv : Integrable v ν) :
    Integrable (fun x ↦ u x - v x) ν :=
  hu.sub hv

private lemma lintegral_prod_eq_lintegral_snd_fst {H : ℝ → ℝ → ℝ≥0∞}
    (hH : Measurable (fun q : ℝ × ℝ ↦ H q.1 q.2)) :
    (∫⁻ q : ℝ × ℝ, H q.1 q.2) = ∫⁻ β : ℝ, ∫⁻ ξ : ℝ, H ξ β := by
  have hp : Measurable (Function.uncurry H) := hH
  rw [Measure.volume_eq_prod, lintegral_prod (fun q : ℝ × ℝ ↦ H q.1 q.2) hH.aemeasurable,
    lintegral_lintegral_swap (f := H) hp.aemeasurable]

private lemma integrable_integral_fst_of_prod {H : ℝ → ℝ → ℝ}
    (hH : Integrable (fun q : ℝ × ℝ ↦ H q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    Integrable (fun β : ℝ ↦ ∫ ξ : ℝ, H ξ β) volume ∧
      (∫ β : ℝ, ∫ ξ : ℝ, H ξ β) = ∫ q : ℝ × ℝ, H q.1 q.2 := by
  have hp : Integrable (fun q : ℝ × ℝ ↦ H q.1 q.2) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hH
  refine ⟨hp.swap.integral_prod_left, ?_⟩
  rw [← integral_integral_swap hp, ← integral_prod _ hp, ← Measure.volume_eq_prod]

private lemma integral_prod_eq_integral_fst_snd {H : ℝ → ℝ → ℝ}
    (hH : Integrable (fun q : ℝ × ℝ ↦ H q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    (∫ q : ℝ × ℝ, H q.1 q.2) = ∫ ξ : ℝ, ∫ β : ℝ, H ξ β := by
  have hp : Integrable (fun q : ℝ × ℝ ↦ H q.1 q.2) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hH
  rw [← integral_prod _ hp, ← Measure.volume_eq_prod]

private lemma integrable_sq_mul_norm_qpwptFun_sq_prod (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
  have hmeas_qpwpt : Measurable
      (fun q : ℝ × ℝ ↦ ‖qpwpt μ (ψ.memLp 2 volume |>.toLp ψ)
        (f.memLp 2 volume |>.toLp f) hα q.1 q.2‖ ^ 2) :=
    ((continuous_qpwpt μ ((ψ.memLp 2 volume).toLp ψ)
      ((f.memLp 2 volume).toLp f) hα).norm.pow 2).measurable
  have hmeas : Measurable (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) := by
    have heq : (fun q : ℝ × ℝ ↦ q.1 ^ 2 * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) =
        fun q : ℝ × ℝ ↦ q.1 ^ 2 *
          ‖qpwpt μ ((ψ.memLp 2 volume).toLp ψ) ((f.memLp 2 volume).toLp f) hα q.1 q.2‖ ^ 2 := by
      ext q
      rw [qpwpt_toLp_eq_qpwptFun μ (ψ.memLp 2 volume) (f.memLp 2 volume) hα q.1 q.2]
    rw [heq]
    exact (continuous_fst.pow 2).measurable.mul hmeas_qpwpt
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  obtain ⟨D, hD_int, hderiv_le⟩ := exists_integrable_sq_mul_norm_qpwptFun_sq_le μ ψ f hα
  have hmeas_enorm : Measurable
      (fun q : ℝ × ℝ ↦ ‖q.1 ^ 2 * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2‖ₑ) := hmeas.eNorm
  rw [lintegral_prod_eq_lintegral_snd_fst
    (H := fun ξ β ↦ ‖ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2‖ₑ) hmeas_enorm]
  have hD_fin := hD_int.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hD_fin
  refine (lintegral_mono fun β ↦ ?_).trans_lt hD_fin
  have hslice := integral_sq_mul_norm_qpwptFun_sq μ ψ f β α
  have hpt : (fun ξ : ℝ ↦ ‖ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2‖ₑ) =
      fun ξ : ℝ ↦ ENNReal.ofReal (ξ ^ 2 * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) := by
    ext ξ
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal hslice.1
    (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)), Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((hderiv_le β).trans (le_abs_self (D β)))

/-- Pointwise `qpwptFun` form of unconditional joint `L¹(ℝ × ℝ)` logarithmic integrability for
`ψ, f ∈ 𝓢(ℝ, ℂ)` and `α > 0`. -/
theorem integrable_log_abs_mul_norm_qpwptFun_sq_schwartz (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ))
    {α : ℝ} (hα : 0 < α) :
    Integrable (fun q : ℝ × ℝ ↦ Real.log |q.1| * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
  have hmeas_qpwpt : Measurable (fun q : ℝ × ℝ ↦ ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) := by
    have heq : (fun q : ℝ × ℝ ↦ ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) =
        fun q : ℝ × ℝ ↦
          ‖qpwpt μ ((ψ.memLp 2 volume).toLp ψ) ((f.memLp 2 volume).toLp f) hα q.1 q.2‖ ^ 2 := by
      ext q; rw [qpwpt_toLp_eq_qpwptFun μ (ψ.memLp 2 volume) (f.memLp 2 volume) hα q.1 q.2]
    rw [heq]
    exact ((continuous_qpwpt μ ((ψ.memLp 2 volume).toLp ψ)
      ((f.memLp 2 volume).toLp f) hα).norm.pow 2).measurable
  have hmeas : Measurable (fun q : ℝ × ℝ ↦ Real.log |q.1| * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) :=
    (Real.measurable_log.comp (continuous_abs.comp continuous_fst).measurable).mul hmeas_qpwpt
  let L₁ : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator fun ξ ↦ |Real.log (|ξ|)|
  have hL₁_int : Integrable L₁ volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr integrableOn_abs_log_Icc
  have hL₁_nn : ∀ ξ : ℝ, 0 ≤ L₁ ξ := fun ξ ↦ indicator_nonneg (fun _ _ ↦ abs_nonneg _) ξ
  have hlog_le : ∀ ξ : ℝ, |Real.log (|ξ|)| ≤ L₁ ξ + ξ ^ 2 := fun ξ ↦ by
    by_cases hξ : ξ ∈ Icc (-1 : ℝ) 1
    · simp only [L₁, indicator_of_mem hξ]; exact le_add_of_nonneg_right (sq_nonneg ξ)
    · simp only [L₁, indicator_of_notMem hξ, zero_add]
      have h1 : 1 < |ξ| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hξ
        rcases hξ with h | h
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h)
      rw [abs_of_nonneg (Real.log_nonneg h1.le)]
      exact ((Real.log_le_sub_one_of_pos (zero_lt_one.trans h1)).trans (by linarith)).trans
        (by rw [← sq_abs]; nlinarith)
  obtain ⟨J, hJ_int, hJ_le⟩ := exists_integrable_norm_qpwptFun_sq_le μ ψ f hα
  have hmaj1_int : Integrable (fun q : ℝ × ℝ ↦ L₁ q.1 * J q.2) (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact hL₁_int.mul_prod hJ_int
  have hmaj2_int := integrable_sq_mul_norm_qpwptFun_sq_prod μ ψ f hα
  refine (integrable_add_fn hmaj1_int hmaj2_int).mono' hmeas.aestronglyMeasurable
    (.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖qpwptFun μ ψ f q.1 q.2 α‖)]
  calc |Real.log (|q.1|)| * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2
      ≤ (L₁ q.1 + q.1 ^ 2) * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hlog_le q.1) (sq_nonneg _)
    _ = L₁ q.1 * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2 +
          q.1 ^ 2 * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2 := add_mul _ _ _
    _ ≤ L₁ q.1 * J q.2 + q.1 ^ 2 * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hJ_le q.1 q.2) (hL₁_nn q.1)) _

/-- Unconditional joint `L¹(ℝ × ℝ)` integrability of `(ξ, β) ↦ log |ξ| * ‖qpwpt ... ξ β‖²` for
Schwartz functions `ψ, f ∈ 𝓢(ℝ, ℂ)` and `α > 0`. -/
theorem integrable_log_abs_mul_norm_qpwpt_sq_schwartz (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    Integrable
      (fun q : ℝ × ℝ ↦ Real.log |q.1| * ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα q.1 q.2‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
  refine (integrable_log_abs_mul_norm_qpwptFun_sq_schwartz μ ψ f hα).congr (.of_forall fun q ↦ ?_)
  dsimp only
  rw [qpwpt_schwartz_eq_qpwptFun μ ψ f hα q.1 q.2]

private lemma integral_norm_schwartz_sq (u : 𝓢(ℝ, ℂ)) :
    (∫ t : ℝ, ‖(u : ℝ → ℂ) t‖ ^ 2) = ‖u.toLp 2‖ ^ 2 := by
  rw [SchwartzMap.norm_toLp' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

private lemma integral_norm_dilateWavelet_schwartz_sq (ψ : 𝓢(ℝ, ℂ)) {α : ℝ} (hα : 0 < α) :
    (∫ u : ℝ, ‖dilateWavelet α (ψ : ℝ → ℂ) u‖ ^ 2) = ‖ψ.toLp 2‖ ^ 2 := by
  have hscale := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ ‖dilateWavelet α (ψ : ℝ → ℂ) u‖ ^ 2) α
  rw [abs_inv, abs_of_pos hα, smul_eq_mul] at hscale
  have hpt : (fun s : ℝ ↦ ‖dilateWavelet α (ψ : ℝ → ℂ) (α * s)‖ ^ 2) =
      fun s : ℝ ↦ α⁻¹ * ‖(ψ : ℝ → ℂ) s‖ ^ 2 := by
    ext s
    rw [dilateWavelet_apply, mul_div_cancel_left₀ s hα.ne', norm_mul, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
      inv_pow, Real.sq_sqrt hα.le]
  have hmul := congrArg (fun x : ℝ ↦ α * x) hscale
  rw [hpt, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul,
    ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul
  rw [← hmul, integral_norm_schwartz_sq ψ]

private lemma slice_logarithmic_uncertainty_qpwptFun_sharp (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ))
    (β α : ℝ) :
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2) *
        (∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 * ‖dilateWavelet α (ψ : ℝ → ℂ) (t - β)‖ ^ 2) ≤
      (∫ t : ℝ, (Real.log |t| * ‖(f : ℝ → ℂ) t‖ ^ 2) *
          ‖dilateWavelet α (ψ : ℝ → ℂ) (t - β)‖ ^ 2) +
        Real.log |μ.b| * (∫ ξ : ℝ, ‖qpwptFun μ ψ f ξ β α‖ ^ 2) +
        (∫ ξ : ℝ, Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) := by
  let g : 𝓢(ℝ, ℂ) := qpwptFourierWindowSchwartz μ ψ f β α
  have hbeck : (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2) *
      (∫ t : ℝ, ‖g t‖ ^ 2) ≤
    (∫ t : ℝ, Real.log |t| * ‖g t‖ ^ 2) +
      (∫ η : ℝ, Real.log |η| *
        ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 g) (η / (2 * Real.pi))‖ ^ 2) :=
    SchwartzMap.beckner_logarithmic_uncertainty_angular_real g
  have hg_norm : ∀ t : ℝ, ‖g t‖ ^ 2 =
      ‖(f : ℝ → ℂ) t‖ ^ 2 * ‖dilateWavelet α (ψ : ℝ → ℂ) (t - β)‖ ^ 2 := fun t ↦ by
    change ‖(qpwptFourierWindowSchwartz μ ψ f β α : ℝ → ℂ) t‖ ^ 2 = _
    rw [qpwptFourierWindowSchwartz_apply, qpwptFourierWindowFun_apply, norm_mul, norm_mul,
      norm_exp_I_ofReal, one_mul, norm_star, mul_pow]
  have hFang_qpwpt : ∀ ξ : ℝ,
      |μ.b| * ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 g) ((-μ.b * ξ) / (2 * Real.pi))‖ ^ 2 =
        ‖qpwptFun μ ψ f ξ β α‖ ^ 2 := fun ξ ↦ by
    rw [norm_qpwptFun_sq_eq_norm_paperFourier_sq,
      show qpwptFourierWindowFun μ ψ f β α = (g : ℝ → ℂ) by
        ext t; exact (qpwptFourierWindowSchwartz_apply μ ψ f β α t).symm,
      paperFourier_eq_fourier, ← SchwartzMap.fourier_coe]
  have hqpwpt_fourier : ∀ ξ : ℝ, ‖qpwptFun μ ψ f ξ β α‖ ^ 2 =
      (|μ.b| / (2 * Real.pi)) * ‖(𝓕 g) ((-μ.b / (2 * Real.pi)) * ξ)‖ ^ 2 := fun ξ ↦ by
    rw [← hFang_qpwpt ξ, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt Real.two_pi_pos.le,
      show (-μ.b * ξ) / (2 * Real.pi) = (-μ.b / (2 * Real.pi)) * ξ by ring]
    ring
  have hc : -μ.b / (2 * Real.pi) ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
  have hFg_sq_int : Integrable (fun ω : ℝ ↦ ‖(𝓕 g) ω‖ ^ 2) volume :=
    ((𝓕 g).memLp 2 volume).integrable_norm_pow two_ne_zero
  have hFg_log_int : Integrable (fun ω : ℝ ↦ Real.log |ω| * ‖(𝓕 g) ω‖ ^ 2) volume :=
    SchwartzMap.integrable_log_abs_mul_norm_sq_real (𝓕 g)
  have hξ_sq_int : Integrable (fun ξ : ℝ ↦ ‖qpwptFun μ ψ f ξ β α‖ ^ 2) volume := by
    refine ((hFg_sq_int.comp_mul_left' hc).const_mul (|μ.b| / (2 * Real.pi))).congr
      (.of_forall fun ξ ↦ ?_)
    dsimp only [Function.comp_apply]; exact (hqpwpt_fourier ξ).symm
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hξ_log_int : Integrable (fun ξ : ℝ ↦ Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) volume := by
    have h1 : Integrable (fun ξ : ℝ ↦ Real.log |(-μ.b / (2 * Real.pi)) * ξ| *
        ‖(𝓕 g) ((-μ.b / (2 * Real.pi)) * ξ)‖ ^ 2) volume := hFg_log_int.comp_mul_left' hc
    have h2 : Integrable (fun ξ : ℝ ↦ Real.log |-μ.b / (2 * Real.pi)| *
        ‖(𝓕 g) ((-μ.b / (2 * Real.pi)) * ξ)‖ ^ 2) volume :=
      (hFg_sq_int.comp_mul_left' hc).const_mul _
    refine ((integrable_sub_fn h1 h2).const_mul (|μ.b| / (2 * Real.pi))).congr ?_
    filter_upwards [hzero] with ξ hξ
    rw [hqpwpt_fourier ξ, abs_mul, Real.log_mul (abs_ne_zero.mpr hc) (abs_ne_zero.mpr hξ)]
    ring
  have hfreq_eq : (∫ η : ℝ, Real.log |η| *
        ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 g) (η / (2 * Real.pi))‖ ^ 2) =
      Real.log |μ.b| * (∫ ξ : ℝ, ‖qpwptFun μ ψ f ξ β α‖ ^ 2) +
        (∫ ξ : ℝ, Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) := by
    have hscale := Measure.integral_comp_mul_left
      (fun η : ℝ ↦ Real.log |η| *
        ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 g) (η / (2 * Real.pi))‖ ^ 2) (-μ.b)
    rw [abs_inv, abs_neg, smul_eq_mul] at hscale
    have hb_ne : |μ.b| ≠ 0 := abs_ne_zero.mpr μ.hb
    have hmul := congrArg (fun x : ℝ ↦ |μ.b| * x) hscale
    rw [← mul_assoc, mul_inv_cancel₀ hb_ne, one_mul, ← integral_const_mul] at hmul
    rw [← hmul]
    have hae : (fun ξ : ℝ ↦ |μ.b| * (Real.log |-μ.b * ξ| *
          ‖((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (𝓕 g) ((-μ.b * ξ) / (2 * Real.pi))‖ ^ 2)) =ᵐ[volume]
        fun ξ : ℝ ↦ Real.log |μ.b| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2 +
          Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2 := by
      filter_upwards [hzero] with ξ hξ
      have hlog : Real.log |-μ.b * ξ| = Real.log |μ.b| + Real.log |ξ| := by
        rw [abs_mul, abs_neg, Real.log_mul hb_ne (abs_ne_zero.mpr hξ)]
      rw [hlog, ← hFang_qpwpt ξ]
      ring
    rw [integral_congr_ae hae,
      integral_add (f := fun ξ ↦ Real.log |μ.b| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2)
        (g := fun ξ ↦ Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2)
        (hξ_sq_int.const_mul _) hξ_log_int, integral_const_mul]
  have ht1 : (∫ t : ℝ, ‖g t‖ ^ 2) =
      ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 * ‖dilateWavelet α (ψ : ℝ → ℂ) (t - β)‖ ^ 2 :=
    integral_congr_ae (.of_forall hg_norm)
  have ht2 : (∫ t : ℝ, Real.log |t| * ‖g t‖ ^ 2) =
      ∫ t : ℝ, (Real.log |t| * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        ‖dilateWavelet α (ψ : ℝ → ℂ) (t - β)‖ ^ 2 :=
    integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hg_norm t, mul_assoc])
  rw [ht1, ht2, hfreq_eq, ← add_assoc] at hbeck
  exact hbeck

private lemma sub_mul_le_of_mul_le_add {K L A B C D : ℝ}
    (h : K * (A * B) ≤ B * C + L * (B * A) + D) :
    (K - L) * A * B ≤ B * C + D := by linarith

/-- Sharp Beckner logarithmic uncertainty principle for the QP-WPT in product-measure form:
for `ψ, f ∈ 𝓢(ℝ, ℂ)` and `α > 0`,
`(Γ'(1/4) / Γ(1/4) + log 2 - log |μ.b|) * ‖f‖₂² * ‖ψ‖₂² ≤
  ‖ψ‖₂² * ∫ log |t| * ‖f(t)‖² dt + ∫_{ℝ × ℝ} log |ξ| * ‖W^μ_f(ξ, β, α)‖² d(ξ, β)`. -/
theorem logarithmic_uncertainty_qpwpt_prod_sharp (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2 - Real.log |μ.b|) *
        ‖f.toLp 2‖ ^ 2 * ‖ψ.toLp 2‖ ^ 2 ≤
      ‖ψ.toLp 2‖ ^ 2 * (∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) +
        ∫ q : ℝ × ℝ, Real.log |q.1| * ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα q.1 q.2‖ ^ 2 := by
  have hf_sq_int : Integrable (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ ^ 2) volume :=
    (f.memLp 2 volume).integrable_norm_pow two_ne_zero
  have hf_log_int : Integrable (fun t : ℝ ↦ Real.log |t| * ‖(f : ℝ → ℂ) t‖ ^ 2) volume :=
    SchwartzMap.integrable_log_abs_mul_norm_sq_real f
  have hdil_int : Integrable (fun u : ℝ ↦ ‖dilateWavelet α (ψ : ℝ → ℂ) u‖ ^ 2) volume := by
    have heq : (fun u : ℝ ↦ ‖dilateWavelet α (ψ : ℝ → ℂ) u‖ ^ 2) =
        fun u : ℝ ↦ ‖(conjDilateSchwartz ψ hα : ℝ → ℂ) u‖ ^ 2 := by
      ext u; rw [conjDilateSchwartz_apply, norm_star]
    rw [heq]
    exact ((conjDilateSchwartz ψ hα).memLp 2 volume).integrable_norm_pow two_ne_zero
  have hLHS := integral_mul_translate_sub hf_sq_int hdil_int
  have hRHS1 := integral_mul_translate_sub hf_log_int hdil_int
  have hsq_fun_int : Integrable (fun q : ℝ × ℝ ↦ ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2)
      (volume : Measure (ℝ × ℝ)) := by
    refine (integrable_norm_qpwpt_sq μ ((ψ.memLp 2 volume).toLp ψ)
      ((f.memLp 2 volume).toLp f) hα).congr (.of_forall fun q ↦ ?_)
    dsimp only
    rw [qpwpt_toLp_eq_qpwptFun μ (ψ.memLp 2 volume) (f.memLp 2 volume) hα q.1 q.2]
  have hRHS2 := integrable_integral_fst_of_prod
    (H := fun ξ β ↦ ‖qpwptFun μ ψ f ξ β α‖ ^ 2) hsq_fun_int
  have hRHS3 := integrable_integral_fst_of_prod
    (H := fun ξ β ↦ Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2)
    (integrable_log_abs_mul_norm_qpwptFun_sq_schwartz μ ψ f hα)
  let K : ℝ := deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2
  have hR12_int := integrable_add_fn hRHS1.1 (hRHS2.1.const_mul (Real.log |μ.b|))
  have hR123_int := integrable_add_fn hR12_int hRHS3.1
  have hint_mono := integral_mono (hLHS.1.const_mul K) hR123_int
    (fun β ↦ slice_logarithmic_uncertainty_qpwptFun_sharp μ ψ f β α)
  have hsq_val : (∫ q : ℝ × ℝ, ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) =
      ‖ψ.toLp 2‖ ^ 2 * ‖f.toLp 2‖ ^ 2 := by
    have heq : (∫ q : ℝ × ℝ, ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) =
        ∫ q : ℝ × ℝ, ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα q.1 q.2‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      dsimp only; rw [qpwpt_schwartz_eq_qpwptFun μ ψ f hα q.1 q.2]
    rw [heq, integral_norm_qpwpt_sq]
  have hlog_val : (∫ q : ℝ × ℝ, Real.log |q.1| * ‖qpwptFun μ ψ f q.1 q.2 α‖ ^ 2) =
      ∫ q : ℝ × ℝ, Real.log |q.1| * ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα q.1 q.2‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only; rw [qpwpt_schwartz_eq_qpwptFun μ ψ f hα q.1 q.2]
  rw [integral_const_mul, hLHS.2, integral_norm_schwartz_sq f,
    integral_norm_dilateWavelet_schwartz_sq ψ hα,
    integral_add hR12_int hRHS3.1, integral_add hRHS1.1 (hRHS2.1.const_mul _),
    integral_const_mul, hRHS1.2, integral_norm_dilateWavelet_schwartz_sq ψ hα,
    hRHS2.2, hRHS3.2, hsq_val, hlog_val, mul_comm (∫ t : ℝ, _)] at hint_mono
  exact sub_mul_le_of_mul_le_add hint_mono

/-- Sharp Beckner logarithmic uncertainty principle for the QP-WPT in iterated-integral form:
for `ψ, f ∈ 𝓢(ℝ, ℂ)` and `α > 0`,
`(Γ'(1/4) / Γ(1/4) + log 2 - log |μ.b|) * ‖f‖₂² * ‖ψ‖₂² ≤
  ‖ψ‖₂² * ∫ log |t| * ‖f(t)‖² dt + ∫_ℝ ∫_ℝ log |ξ| * ‖W^μ_f(ξ, β, α)‖² dβ dξ`. -/
theorem logarithmic_uncertainty_qpwpt_sharp (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2 - Real.log |μ.b|) *
        ‖f.toLp 2‖ ^ 2 * ‖ψ.toLp 2‖ ^ 2 ≤
      ‖ψ.toLp 2‖ ^ 2 * (∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) +
        ∫ ξ : ℝ, ∫ β : ℝ, Real.log |ξ| * ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα ξ β‖ ^ 2 := by
  have heq := integral_prod_eq_integral_fst_snd
    (H := fun ξ β ↦ Real.log |ξ| * ‖qpwpt μ (ψ.toLp 2 volume) (f.toLp 2 volume) hα ξ β‖ ^ 2)
    (integrable_log_abs_mul_norm_qpwpt_sq_schwartz μ ψ f hα)
  linarith [logarithmic_uncertainty_qpwpt_prod_sharp μ ψ f hα]

private lemma cycle_const_le_angular_const (μ : QPFTParam) :
    deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log Real.pi - Real.log |μ.b| ≤
      deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2 - Real.log |μ.b| := by
  have hpos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.two_le_pi])
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero] at hpos
  linarith

/-- Logarithmic uncertainty principle for the QP-WPT in product-measure form with constant
`Γ'(1/4) / Γ(1/4) - log π - log |μ.b|` for `ψ, f ∈ 𝓢(ℝ, ℂ)` and `α > 0`. -/
theorem logarithmic_uncertainty_qpwpt_prod (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log Real.pi - Real.log |μ.b|) *
        ‖f.toLp 2‖ ^ 2 * ‖ψ.toLp 2‖ ^ 2 ≤
      ‖ψ.toLp 2‖ ^ 2 * (∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) +
        ∫ q : ℝ × ℝ, Real.log |q.1| * ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα q.1 q.2‖ ^ 2 :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cycle_const_le_angular_const μ) (sq_nonneg _))
    (sq_nonneg _)).trans (logarithmic_uncertainty_qpwpt_prod_sharp μ ψ f hα)

/-- Logarithmic uncertainty principle for the QP-WPT in iterated-integral form:
for `ψ, f ∈ 𝓢(ℝ, ℂ)` and `α > 0`,
`(Γ'(1/4) / Γ(1/4) - log π - log |μ.b|) * ‖f‖₂² * ‖ψ‖₂² ≤
  ‖ψ‖₂² * ∫ log |t| * ‖f(t)‖² dt + ∫_ℝ ∫_ℝ log |ξ| * ‖W^μ_f(ξ, β, α)‖² dβ dξ`. -/
theorem logarithmic_uncertainty_qpwpt (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log Real.pi - Real.log |μ.b|) *
        ‖f.toLp 2‖ ^ 2 * ‖ψ.toLp 2‖ ^ 2 ≤
      ‖ψ.toLp 2‖ ^ 2 * (∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) +
        ∫ ξ : ℝ, ∫ β : ℝ, Real.log |ξ| * ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα ξ β‖ ^ 2 :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cycle_const_le_angular_const μ) (sq_nonneg _))
    (sq_nonneg _)).trans (logarithmic_uncertainty_qpwpt_sharp μ ψ f hα)

/-- Pointwise `qpwptFun` form of the logarithmic uncertainty principle for `ψ, f ∈ 𝓢(ℝ, ℂ)` and
`α > 0`. -/
theorem logarithmic_uncertainty_qpwptFun (μ : QPFTParam) (ψ f : 𝓢(ℝ, ℂ)) {α : ℝ}
    (hα : 0 < α) :
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log Real.pi - Real.log |μ.b|) *
        ‖f.toLp 2‖ ^ 2 * ‖ψ.toLp 2‖ ^ 2 ≤
      ‖ψ.toLp 2‖ ^ 2 * (∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) +
        ∫ ξ : ℝ, ∫ β : ℝ, Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2 := by
  have heq : (∫ ξ : ℝ, ∫ β : ℝ, Real.log |ξ| * ‖qpwptFun μ ψ f ξ β α‖ ^ 2) =
      ∫ ξ : ℝ, ∫ β : ℝ, Real.log |ξ| * ‖qpwpt μ (ψ.toLp 2) (f.toLp 2) hα ξ β‖ ^ 2 := by
    refine integral_congr_ae (.of_forall fun ξ ↦ integral_congr_ae (.of_forall fun β ↦ ?_))
    dsimp only; rw [qpwpt_schwartz_eq_qpwptFun μ ψ f hα ξ β]
  rw [heq]
  exact logarithmic_uncertainty_qpwpt μ ψ f hα

end

end Papers.arxiv_2202_12942
