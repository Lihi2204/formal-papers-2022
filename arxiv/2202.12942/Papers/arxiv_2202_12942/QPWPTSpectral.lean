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

public import Papers.arxiv_2202_12942.QPFTConvolution
public import Papers.arxiv_2202_12942.QPWPT
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Spectral QPFT Representation of the Quadratic-Phase Wave Packet Transform

This module formalizes Theorem 3.2 (`\label{th1}`) and its supporting QPFT-of-atom identities in
Section 3 of `main.tex` (`arXiv:2202.12942v1`), *"Quadratic phase
wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, and Altyn
Urynbassarova, under standard Lean axioms.

## Main declarations

* Auxiliary QPFT identities (`main.tex:295–307`): `qpftFun_mul_qpftKernel`, `qpftFun_qpwFun`,
  `qpwptChirpPosLp`, `coeFn_qpwptChirpPosLp`.
* Spectral representation of the QP-WPT (`\label{th1}`): `qpwptFun_eq_integral_qpftFun`,
  `qpwpt_eq_integral_qpftLIE`.

## Source correspondence

Corresponds to Theorem 3.2 (`\label{th1}`, `main.tex:284–317`) of
`main.tex` (`arXiv:2202.12942v1`).

## Formalization notes

See `README.md#formalization-notes` for details on the complex conjugation of the second QPFT
factor and the `K_μ(β, w)` vs. `K_μ(w, β)` argument order in `\label{th1}`.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma star_exp_I_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

/-- Pointwise QPFT of `t ↦ qpftKernel μ t ξ * f t`. -/
theorem qpftFun_mul_qpftKernel (μ : QPFTParam) (f : ℝ → ℂ) (ξ w : ℝ) :
    qpftFun μ (fun t ↦ qpftKernel μ t ξ * f t) w =
      qpftConst μ.b * Complex.exp (-Complex.I * ((2 * μ.c * w * ξ : ℝ) : ℂ)) *
        qpftFun μ (fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t)
          (w + ξ) := by
  rw [qpftFun_def, qpftFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpftKernel_apply, qpftKernel_apply, qpftKernel_apply]
  have hexp : Complex.exp (Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
      Complex.exp (Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * w + μ.c * w ^ 2 + μ.d * t + μ.e * w : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((2 * μ.c * w * ξ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * (w + ξ) + μ.c * (w + ξ) ^ 2 + μ.d * t +
              μ.e * (w + ξ) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc qpftConst μ.b * Complex.exp (Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) * f t *
        (qpftConst μ.b * Complex.exp (Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * w + μ.c * w ^ 2 + μ.d * t + μ.e * w : ℝ) : ℂ)))
      = qpftConst μ.b * qpftConst μ.b * f t *
          (Complex.exp (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((μ.a * t ^ 2 + μ.b * t * w + μ.c * w ^ 2 + μ.d * t + μ.e * w : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hexp]; ring

/-- Pointwise QPFT of the quadratic-phase wavelet `qpwFun μ ψ β α` for `α > 0`. -/
theorem qpftFun_qpwFun (μ : QPFTParam) (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (β w : ℝ) :
    qpftFun μ (qpwFun μ ψ β α) w =
      ((Real.sqrt α : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
            μ.c * (α * w) ^ 2 - μ.e * (α * w) : ℝ) : ℂ)) *
        qpftFun μ (fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * ψ u)
          (α * w) := by
  rw [qpftFun_def, qpftFun_def]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun s : ℝ ↦ qpwFun μ ψ β α (s + β) * qpftKernel μ (s + β) w) (-β)
  have hsimp : (fun t : ℝ ↦ qpwFun μ ψ β α (t + -β + β) * qpftKernel μ (t + -β + β) w) =
      fun t : ℝ ↦ qpwFun μ ψ β α t * qpftKernel μ t w := by
    ext t; simp
  rw [hsimp] at hshift
  rw [hshift]
  have hmul' : (∫ s : ℝ, qpwFun μ ψ β α (s + β) * qpftKernel μ (s + β) w) =
      (α : ℂ) * ∫ u : ℝ, qpwFun μ ψ β α (α * u + β) * qpftKernel μ (α * u + β) w := by
    have hcomp_mul := Measure.integral_comp_mul_left
      (fun s : ℝ ↦ qpwFun μ ψ β α (s + β) * qpftKernel μ (s + β) w) α
    have habs : |α⁻¹| = α⁻¹ := abs_of_pos (inv_pos.mpr hα)
    rw [habs, Complex.real_smul, Complex.ofReal_inv] at hcomp_mul
    have hmul_a := congrArg (fun z : ℂ ↦ (α : ℂ) * z) hcomp_mul
    have ha0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul] at hmul_a
    exact hmul_a.symm
  rw [hmul', ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [qpwFun_apply, dilateWavelet_apply, qpftKernel_apply, qpftKernel_apply]
  have harg : (α * u + β - β) / α = u := by field_simp [hα.ne']; ring
  rw [harg]
  have hsqrt : (α : ℂ) * ((Real.sqrt α)⁻¹ : ℂ) = ((Real.sqrt α : ℝ) : ℂ) := by
    have hr : α * (Real.sqrt α)⁻¹ = Real.sqrt α := by
      have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      calc α * (Real.sqrt α)⁻¹ = (Real.sqrt α * Real.sqrt α) * (Real.sqrt α)⁻¹ := by
            rw [Real.mul_self_sqrt hα.le]
        _ = Real.sqrt α := by field_simp [hs]
    exact_mod_cast hr
  have hexp : Complex.exp (-Complex.I *
        ((μ.a * ((α * u + β) ^ 2 - β ^ 2) + μ.d * (α * u + β - β) : ℝ) : ℂ)) *
      Complex.exp (Complex.I *
        ((μ.a * (α * u + β) ^ 2 + μ.b * (α * u + β) * w + μ.c * w ^ 2 + μ.d * (α * u + β) +
          μ.e * w : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
        ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
          μ.c * (α * w) ^ 2 - μ.e * (α * w) : ℝ) : ℂ)) *
        (Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((μ.a * u ^ 2 + μ.b * u * (α * w) + μ.c * (α * w) ^ 2 + μ.d * u +
              μ.e * (α * w) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = ((α : ℂ) * ((Real.sqrt α)⁻¹ : ℂ)) * ψ u * qpftConst μ.b *
          (Complex.exp (-Complex.I *
            ((μ.a * ((α * u + β) ^ 2 - β ^ 2) + μ.d * (α * u + β - β) : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((μ.a * (α * u + β) ^ 2 + μ.b * (α * u + β) * w + μ.c * w ^ 2 +
                μ.d * (α * u + β) + μ.e * w : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hsqrt, hexp]; ring

/-- Continuous linear chirp-modulation operator `f ↦ (t ↦ exp(i(a t² + d t)) * f(t))` on `Lp ℂ 2`.
-/
def qpwptChirpPosLp (μ : QPFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ))
  have hu_c : Continuous u := by unfold u; fun_prop
  Lp.multiplicationOperator
    ((memLp_top_of_bound (μ := volume) hu_c.aestronglyMeasurable 1
      (.of_forall fun _ ↦ (norm_exp_I_ofReal _).le)).toLp u)

/-- Almost-everywhere evaluation of `qpwptChirpPosLp μ f`. -/
theorem coeFn_qpwptChirpPosLp (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(qpwptChirpPosLp μ f) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t := by
  let u : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ))
  have hu_c : Continuous u := by unfold u; fun_prop
  let uMem : MemLp u ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hu_c.aestronglyMeasurable 1 (.of_forall fun _ ↦ (norm_exp_I_ofReal _).le)
  filter_upwards [Lp.multiplicationOperator_ae (uMem.toLp u) f, uMem.coeFn_toLp] with t h1 h2
  change (⇑(Lp.multiplicationOperator (uMem.toLp u) f) : ℝ → ℂ) t = _
  rw [h1, h2, smul_eq_mul]

/-- Pointwise spectral representation of `qpwptFun` on `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)` in terms of the QPFT
of chirp-modulated `f` and `ψ` for `α > 0`. -/
theorem qpwptFun_eq_integral_qpftFun (μ : QPFTParam) {ψ f : ℝ → ℂ} (hψ₁ : Integrable ψ volume)
    (hψ₂ : MemLp ψ 2 volume) (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    {α : ℝ} (hα : 0 < α) (ξ β : ℝ) :
    qpwptFun μ ψ f ξ β α = ((Real.sqrt α : ℝ) : ℂ) * qpftConst μ.b *
      ∫ w : ℝ, Complex.exp (-Complex.I *
          ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
            μ.c * (α * w) ^ 2 - μ.e * (α * w) + 2 * μ.c * w * ξ : ℝ) : ℂ)) *
        qpftFun μ (fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t)
          (w + ξ) *
        star (qpftFun μ
          (fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * ψ u)
          (α * w)) := by
  let fξ : ℝ → ℂ := fun t ↦ qpftKernel μ t ξ * f t
  have hfξ₁ : Integrable fξ volume := by
    have hk_c : Continuous (fun t : ℝ ↦ qpftKernel μ t ξ) := by
      have heq : (fun t : ℝ ↦ qpftKernel μ t ξ) = fun t ↦ qpftConst μ.b * Complex.exp
          (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
        ext t; rw [qpftKernel_apply]
      rw [heq]; fun_prop
    refine (hf₁.norm.const_mul (Real.sqrt (|μ.b| / (2 * Real.pi)))).mono'
      (hk_c.aestronglyMeasurable.mul hf₁.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    dsimp only [fξ]; rw [norm_mul, norm_qpftKernel]
  have hfξ₂ : MemLp fξ 2 volume := by
    have hk_c : Continuous (fun t : ℝ ↦ qpftKernel μ t ξ) := by
      have heq : (fun t : ℝ ↦ qpftKernel μ t ξ) = fun t ↦ qpftConst μ.b * Complex.exp
          (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
        ext t; rw [qpftKernel_apply]
      rw [heq]; fun_prop
    refine (hf₂.const_smul (qpftConst μ.b)).mono
      (hk_c.aestronglyMeasurable.mul hf₂.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
    dsimp only [fξ, Pi.smul_apply]
    rw [norm_mul, norm_qpftKernel, smul_eq_mul, norm_mul, norm_qpftConst]
  have hqpw₁ : Integrable (qpwFun μ ψ β α) volume := by
    rw [← memLp_one_iff_integrable] at hψ₁ ⊢
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
    rw [h1, memLp_iff, eLpNorm_qpwFun μ ψ hα β le_rfl]
    rw [h1] at hψ₁
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ₁.eLpNorm_lt_top
  have hqpw₂ : MemLp (qpwFun μ ψ β α) 2 volume := memLp_qpwFun μ hψ₂ hα β
  have hparseval := integral_inner_qpftFun μ hqpw₁ hqpw₂ hfξ₁ hfξ₂
  have hrhs : (∫ t : ℝ, ⟪qpwFun μ ψ β α t, fξ t⟫_ℂ) = qpwptFun μ ψ f ξ β α := by
    rw [qpwptFun_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [fξ]; rw [RCLike.inner_apply, starRingEnd_apply]; ring
  rw [← hrhs, ← hparseval, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, starRingEnd_apply, qpftFun_mul_qpftKernel μ f ξ w,
    qpftFun_qpwFun μ ψ hα β w, star_mul', star_mul', star_exp_I_ofReal, Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def]
  have hexp : Complex.exp (-Complex.I * ((2 * μ.c * w * ξ : ℝ) : ℂ)) *
      Complex.exp (-Complex.I *
        ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
          μ.c * (α * w) ^ 2 - μ.e * (α * w) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I *
        ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
          μ.c * (α * w) ^ 2 - μ.e * (α * w) + 2 * μ.c * w * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = ((Real.sqrt α : ℝ) : ℂ) * qpftConst μ.b *
          (Complex.exp (-Complex.I * ((2 * μ.c * w * ξ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I *
              ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
                μ.c * (α * w) ^ 2 - μ.e * (α * w) : ℝ) : ℂ))) *
          qpftFun μ (fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t)
            (w + ξ) *
          star (qpftFun μ
            (fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * ψ u)
            (α * w)) := by ring
    _ = _ := by rw [hexp]; ring

/-- Unitary `L²(ℝ)` spectral representation of `qpwpt` in terms of `qpftLIE` for `α > 0`. -/
theorem qpwpt_eq_integral_qpftLIE (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) (ξ β : ℝ) :
    qpwpt μ ψ f hα ξ β = ((Real.sqrt α : ℝ) : ℂ) * qpftConst μ.b *
      ∫ w : ℝ, Complex.exp (-Complex.I *
          ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
            μ.c * (α * w) ^ 2 - μ.e * (α * w) + 2 * μ.c * w * ξ : ℝ) : ℂ)) *
        (qpftLIE μ (qpwptChirpPosLp μ f) : ℝ → ℂ) (w + ξ) *
        star ((qpftLIE μ (qpftChirpConjLp μ ψ) : ℝ → ℂ) (α * w)) := by
  let phase : ℝ → ℂ := fun w ↦ Complex.exp (-Complex.I *
    ((μ.a * β ^ 2 + μ.b * β * w + μ.c * w ^ 2 + μ.d * β + μ.e * w -
      μ.c * (α * w) ^ 2 - μ.e * (α * w) + 2 * μ.c * w * ξ : ℝ) : ℂ))
  have hphase_c : Continuous phase := by unfold phase; fun_prop
  let phaseMem : MemLp phase ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hphase_c.aestronglyMeasurable 1
      (.of_forall fun _ ↦ (norm_exp_neg_I_ofReal _).le)
  let dilCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    ((MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne').toContinuousLinearEquiv
      : Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ)).toContinuousLinearMap
  let shiftF : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    ((Lp.multiplicationOperator (phaseMem.toLp phase)).comp
      (Gabor.Euclidean.translateLp (-ξ)).toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((qpftLIE μ).toContinuousLinearEquiv.toContinuousLinearMap.comp (qpwptChirpPosLp μ))
  let scaleΨ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    dilCLM.comp
      ((qpftLIE μ).toContinuousLinearEquiv.toContinuousLinearMap.comp (qpftChirpConjLp μ))
  let Rfn : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun ψ' f' ↦
    ((Real.sqrt α : ℝ) : ℂ) * qpftConst μ.b *
      ∫ w : ℝ, phase w * (qpftLIE μ (qpwptChirpPosLp μ f') : ℝ → ℂ) (w + ξ) *
        star ((qpftLIE μ (qpftChirpConjLp μ ψ') : ℝ → ℂ) (α * w))
  have hR_inner : ∀ ψ' f' : Lp ℂ 2 (volume : Measure ℝ),
      Rfn ψ' f' = qpftConst μ.b * ⟪scaleΨ ψ', shiftF f'⟫_ℂ := by
    intro ψ' f'
    rw [L2.inner_def]
    dsimp only [Rfn]
    have hint_eq : (((Real.sqrt α : ℝ) : ℂ) *
        ∫ w : ℝ, phase w * (qpftLIE μ (qpwptChirpPosLp μ f') : ℝ → ℂ) (w + ξ) *
          star ((qpftLIE μ (qpftChirpConjLp μ ψ') : ℝ → ℂ) (α * w))) =
        ∫ w : ℝ, ⟪(scaleΨ ψ' : ℝ → ℂ) w, (shiftF f' : ℝ → ℂ) w⟫_ℂ := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      let F_f := qpftLIE μ (qpwptChirpPosLp μ f')
      let F_ψ := qpftLIE μ (qpftChirpConjLp μ ψ')
      have hsf : (shiftF f' : ℝ → ℂ) =ᵐ[volume] fun w ↦ phase w * (F_f : ℝ → ℂ) (w + ξ) := by
        change (⇑(Lp.multiplicationOperator (phaseMem.toLp phase)
          (Gabor.Euclidean.translateLp (-ξ) F_f)) : ℝ → ℂ) =ᵐ[volume] _
        filter_upwards [Lp.multiplicationOperator_ae (phaseMem.toLp phase)
            (Gabor.Euclidean.translateLp (-ξ) F_f),
          phaseMem.coeFn_toLp,
          Gabor.Euclidean.coeFn_translateLp (-ξ) F_f] with w h1 h2 h3
        rw [h1, h2, smul_eq_mul, h3, Gabor.Euclidean.translateFun_apply, sub_neg_eq_add]
      have hsψ : (scaleΨ ψ' : ℝ → ℂ) =ᵐ[volume]
          fun w ↦ (|α| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • (F_ψ : ℝ → ℂ) (α • w) := by
        let dEquiv := MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne'
        change (⇑(dEquiv F_ψ) : ℝ → ℂ) =ᵐ[volume] _
        exact MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv α hα.ne' F_ψ
      filter_upwards [hsf, hsψ] with w hw_f hw_ψ
      rw [hw_f, hw_ψ, RCLike.inner_apply, starRingEnd_apply, Module.finrank_self, Nat.cast_one,
        abs_of_pos hα, ← Real.sqrt_eq_rpow, Complex.real_smul, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    calc ((Real.sqrt α : ℝ) : ℂ) * qpftConst μ.b *
          ∫ w : ℝ, phase w * (qpftLIE μ (qpwptChirpPosLp μ f') : ℝ → ℂ) (w + ξ) *
            star ((qpftLIE μ (qpftChirpConjLp μ ψ') : ℝ → ℂ) (α * w))
        = qpftConst μ.b * (((Real.sqrt α : ℝ) : ℂ) *
          ∫ w : ℝ, phase w * (qpftLIE μ (qpwptChirpPosLp μ f') : ℝ → ℂ) (w + ξ) *
            star ((qpftLIE μ (qpftChirpConjLp μ ψ') : ℝ → ℂ) (α * w))) := by ring
      _ = qpftConst μ.b * ∫ w : ℝ, ⟪(scaleΨ ψ' : ℝ → ℂ) w, (shiftF f' : ℝ → ℂ) w⟫_ℂ := by
          rw [hint_eq]
  have hAtom_cont :
      Continuous (fun ψ' : Lp ℂ 2 (volume : Measure ℝ) ↦ qpwptAtomLp μ ψ' hα ξ β) := by
    refine (LipschitzWith.of_dist_le_mul
      (K := ⟨Real.sqrt (|μ.b| / (2 * Real.pi)), Real.sqrt_nonneg _⟩) fun ψ₁ ψ₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : qpwptAtomLp μ ψ₁ hα ξ β - qpwptAtomLp μ ψ₂ hα ξ β =
        qpwptAtomLp μ (ψ₁ - ψ₂) hα ξ β := by
      apply Lp.ext
      have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ (t - β) / α) volume volume := by
        have h1 := (measurePreserving_sub_right (volume : Measure ℝ) β).quasiMeasurePreserving
        have h2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hα.ne')
        have hcomp : (fun t : ℝ ↦ (t - β) / α) = (fun u : ℝ ↦ α⁻¹ • u) ∘ (fun t : ℝ ↦ t - β) := by
          ext t; simp [div_eq_inv_mul]
        rw [hcomp]; exact h2.comp h1
      filter_upwards [Lp.coeFn_sub (qpwptAtomLp μ ψ₁ hα ξ β) (qpwptAtomLp μ ψ₂ hα ξ β),
        coeFn_qpwptAtomLp μ ψ₁ hα ξ β, coeFn_qpwptAtomLp μ ψ₂ hα ξ β,
        coeFn_qpwptAtomLp μ (ψ₁ - ψ₂) hα ξ β,
        hqmp.ae_eq_comp (Lp.coeFn_sub ψ₁ ψ₂)] with t h1 h2 h3 h4 h5
      dsimp only [Function.comp_apply, Pi.sub_apply] at h1 h5 ⊢
      rw [h1, h2, h3, h4, qpwptAtom_apply, qpwptAtom_apply, qpwptAtom_apply,
        dilateWavelet_apply, dilateWavelet_apply, dilateWavelet_apply, h5]
      ring
    rw [hsub, norm_qpwptAtomLp]; rfl
  change qpwpt μ ψ f hα ξ β = Rfn ψ f
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun ψ' ↦ qpwpt μ ψ' f hα ξ β = Rfn ψ' f) ψ
    (isClosed_eq (by
        have heq : (fun ψ' ↦ qpwpt μ ψ' f hα ξ β) = fun ψ' ↦ ⟪qpwptAtomLp μ ψ' hα ξ β, f⟫_ℂ :=
          funext fun ψ' ↦ qpwpt_apply μ ψ' f hα ξ β
        rw [heq]; exact hAtom_cont.inner continuous_const)
      (by
        have heq : (fun ψ' ↦ Rfn ψ' f) = fun ψ' ↦ qpftConst μ.b * ⟪scaleΨ ψ', shiftF f⟫_ℂ :=
          funext fun ψ' ↦ hR_inner ψ' f
        rw [heq]; exact continuous_const.mul (scaleΨ.continuous.inner continuous_const)))
    fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have hφ_toLp : φ.toLp 2 (μ := volume) = hφ₂.toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  rw [hφ_toLp]
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on
    (p := fun f' ↦ qpwpt μ (hφ₂.toLp (φ : ℝ → ℂ)) f' hα ξ β = Rfn (hφ₂.toLp (φ : ℝ → ℂ)) f') f
    (isClosed_eq (by
        have heq : (fun f' ↦ qpwpt μ (hφ₂.toLp (φ : ℝ → ℂ)) f' hα ξ β) =
            fun f' ↦ ⟪qpwptAtomLp μ (hφ₂.toLp (φ : ℝ → ℂ)) hα ξ β, f'⟫_ℂ :=
          funext fun f' ↦ qpwpt_apply μ _ f' hα ξ β
        rw [heq]; exact continuous_const.inner continuous_id)
      (by
        have heq : Rfn (hφ₂.toLp (φ : ℝ → ℂ)) =
            fun f' ↦ qpftConst μ.b * ⟪scaleΨ (hφ₂.toLp (φ : ℝ → ℂ)), shiftF f'⟫_ℂ :=
          funext fun f' ↦ hR_inner _ f'
        rw [heq]; exact continuous_const.mul (continuous_const.inner shiftF.continuous)))
    fun η ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hη₂ : MemLp (η : ℝ → ℂ) 2 volume := η.memLp 2 volume
  have hη_toLp : η.toLp 2 (μ := volume) = hη₂.toLp (η : ℝ → ℂ) :=
    Lp.ext ((η.coeFn_toLp 2 volume).trans hη₂.coeFn_toLp.symm)
  rw [hη_toLp, qpwpt_toLp_eq_qpwptFun μ hφ₂ hη₂ hα ξ β,
    qpwptFun_eq_integral_qpftFun μ φ.integrable hφ₂ η.integrable hη₂ hα ξ β]
  dsimp only [Rfn]
  congr 1
  let η_pos : ℝ → ℂ :=
    fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * η t
  have hηp₁ : Integrable η_pos volume :=
    η.integrable.norm.mono' ((by fun_prop : Continuous _).aestronglyMeasurable.mul
      η.integrable.aestronglyMeasurable)
      (.of_forall fun t ↦ by dsimp only [η_pos]; rw [norm_mul, norm_exp_I_ofReal, one_mul])
  have hηp₂ : MemLp η_pos 2 volume :=
    hη₂.mono ((by fun_prop : Continuous _).aestronglyMeasurable.mul hη₂.aestronglyMeasurable)
      (.of_forall fun t ↦ by dsimp only [η_pos]; rw [norm_mul, norm_exp_I_ofReal, one_mul])
  have hpos_lp : qpwptChirpPosLp μ (hη₂.toLp (η : ℝ → ℂ)) = hηp₂.toLp η_pos := by
    apply Lp.ext
    filter_upwards [coeFn_qpwptChirpPosLp μ (hη₂.toLp (η : ℝ → ℂ)), hη₂.coeFn_toLp,
      hηp₂.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
  let φ_neg : ℝ → ℂ :=
    fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * φ u
  have hφn₁ : Integrable φ_neg volume :=
    φ.integrable.norm.mono' ((by fun_prop : Continuous _).aestronglyMeasurable.mul
      φ.integrable.aestronglyMeasurable)
      (.of_forall fun u ↦ by dsimp only [φ_neg]; rw [norm_mul, norm_exp_neg_I_ofReal, one_mul])
  have hφn₂ : MemLp φ_neg 2 volume :=
    hφ₂.mono ((by fun_prop : Continuous _).aestronglyMeasurable.mul hφ₂.aestronglyMeasurable)
      (.of_forall fun u ↦ by dsimp only [φ_neg]; rw [norm_mul, norm_exp_neg_I_ofReal, one_mul])
  have hneg_lp : qpftChirpConjLp μ (hφ₂.toLp (φ : ℝ → ℂ)) = hφn₂.toLp φ_neg := by
    apply Lp.ext
    filter_upwards [coeFn_qpftChirpConjLp μ (hφ₂.toLp (φ : ℝ → ℂ)), hφ₂.coeFn_toLp,
      hφn₂.coeFn_toLp] with u h1 h2 h3
    rw [h1, h2, h3]
  rw [hpos_lp, hneg_lp]
  refine integral_congr_ae ?_
  have hqmp_add := (measurePreserving_add_right (volume : Measure ℝ) ξ).quasiMeasurePreserving
  have hqmp_mul := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hα.ne'
  filter_upwards [hqmp_add.ae_eq_comp (coeFn_qpftLIE_of_integrable μ hηp₁ hηp₂),
    hqmp_mul.ae_eq_comp (coeFn_qpftLIE_of_integrable μ hφn₁ hφn₂)] with w hw1 hw2
  dsimp only [Function.comp_apply, smul_eq_mul] at hw1 hw2
  rw [hw1, hw2]

end

end Papers.arxiv_2202_12942
