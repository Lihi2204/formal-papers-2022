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

public import Papers.arxiv_2202_12942.QPFT
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Quadratic-Phase Convolution Theorems

This module formalizes the quadratic-phase convolution operator and its $L^1 \times L^1$,
$L^1 \times L^2$, and unconditional $L^2 \times L^2$ Fourier-factorization theorems in Subsection
2.5 of `main.tex` (`arXiv:2202.12942v1`), *"Quadratic phase wave
packet transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, and Altyn
Urynbassarova, under standard Lean axioms.

## Main declarations

* Chirp demodulation on $L^2(\mathbb{R})$: `qpftChirpConjLp`, `coeFn_qpftChirpConjLp`.
* Quadratic-phase convolution regularity and factorization: `integrable_qpftConv`,
  `memLp_qpftConv_two`, `qpftFun_qpftConv`, `qpftLIE_qpftConv`,
  `qpftInvFun_mul_qpftLIE_eq_qpftConv`.

## Source correspondence

Corresponds to Theorem 2.3 (`\label{nth3}`, `\eqref{convdef}`) in Subsection 2.5 (`\label{sec 2}`)
of `main.tex` (`arXiv:2202.12942v1`).

See `README.md#formalization-notes` for details on the $L^1 \times L^2$ vs. $L^2 \times L^2$
integrability domain of Theorem 2.3.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap
  Convolution

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma integrable_mul_unimodular {u f : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) (hf : Integrable f volume) :
    Integrable (fun x ↦ u x * f x) volume :=
  hf.norm.mono' (hu_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul, hu_norm x, one_mul])

private lemma memLp_mul_unimodular {u f : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) {p : ℝ≥0∞} (hf : MemLp f p volume) :
    MemLp (fun x ↦ u x * f x) p volume :=
  hf.mono (hu_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul, hu_norm x, one_mul])

private lemma measurePreserving_sub_left_real (t : ℝ) :
    MeasurePreserving (fun z : ℝ ↦ t - z) (volume : Measure ℝ) (volume : Measure ℝ) := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) t).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))

private def unimodularMulCLM (u : ℝ → ℂ) (hu_cont : Continuous u) (hu_norm : ∀ x, ‖u x‖ = 1) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator
    ((memLp_top_of_bound (μ := volume) hu_cont.aestronglyMeasurable 1
      (.of_forall fun x ↦ (hu_norm x).le)).toLp u)

private lemma coeFn_unimodularMulCLM (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(unimodularMulCLM u hu_cont hu_norm f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ u x * f x := by
  let uLp : MemLp u ∞ (volume : Measure ℝ) := memLp_top_of_bound (μ := volume)
    hu_cont.aestronglyMeasurable 1 (.of_forall fun x ↦ (hu_norm x).le)
  filter_upwards [Lp.multiplicationOperator_ae (uLp.toLp u) f, uLp.coeFn_toLp] with x h1 h2
  change (⇑(Lp.multiplicationOperator (uLp.toLp u) f) : ℝ → ℂ) x = _
  rw [h1, h2, smul_eq_mul]

private lemma continuous_chirpConj (μ : QPFTParam) :
    Continuous (fun u : ℝ ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ))) := by
  fun_prop

/-- Continuous linear chirp-demodulation operator
`g ↦ (u ↦ exp(-i(a u² + d u)) * g(u))` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
def qpftChirpConjLp (μ : QPFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  unimodularMulCLM
    (fun u : ℝ ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)))
    (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _)

/-- Almost-everywhere evaluation of `qpftChirpConjLp μ g`. -/
theorem coeFn_qpftChirpConjLp (μ : QPFTParam) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(qpftChirpConjLp μ g) : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * g u :=
  coeFn_unimodularMulCLM _ (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _) g

private lemma qpftConv_eq_mul_convolution (μ : QPFTParam) (f g : ℝ → ℂ) (t : ℝ) :
    qpftConv μ f g t = Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
      ((fun z : ℝ ↦ Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ)) * f z)
        ⋆[ContinuousLinearMap.mul ℂ ℂ] g) t := by
  rw [qpftConv_def, MeasureTheory.convolution_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [ContinuousLinearMap.mul_apply']
  have hexp : Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Integrability of the quadratic-phase convolution `qpftConv μ f g` for `f, g ∈ L¹(ℝ, ℂ)`. -/
theorem integrable_qpftConv (μ : QPFTParam) {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) : Integrable (qpftConv μ f g) volume := by
  have hu_c : Continuous (fun z : ℝ ↦
      Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ))) := by fun_prop
  have hF₁ : Integrable (fun z : ℝ ↦
      Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ)) * f z) volume :=
    integrable_mul_unimodular hu_c (fun _ ↦ norm_exp_I_ofReal _) hf
  have hconv : Integrable
      ((fun z : ℝ ↦ Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ)) * f z)
        ⋆[ContinuousLinearMap.mul ℂ ℂ] g) volume :=
    hF₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
  have heq : qpftConv μ f g = fun t : ℝ ↦
      Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
        ((fun z : ℝ ↦ Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ)) * f z)
          ⋆[ContinuousLinearMap.mul ℂ ℂ] g) t :=
    funext (qpftConv_eq_mul_convolution μ f g)
  rw [heq]
  exact integrable_mul_unimodular (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _) hconv

/-- `L²` membership of `qpftConv μ f g` for `f ∈ L¹(ℝ, ℂ)` and `g ∈ L²(ℝ, ℂ)`. -/
theorem memLp_qpftConv_two (μ : QPFTParam) {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg₂ : MemLp g 2 volume) : MemLp (qpftConv μ f g) 2 volume := by
  let uIn : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ))
  have huIn_c : Continuous uIn := by unfold uIn; fun_prop
  have hF₁ : Integrable (fun z ↦ uIn z * f z) volume :=
    integrable_mul_unimodular huIn_c (fun _ ↦ norm_exp_I_ofReal _) hf
  have hF₁₁ : MemLp (fun z ↦ uIn z * f z) 1 volume := memLp_one_iff_integrable.mpr hF₁
  have hconv_lt :
      eLpNorm ((fun z ↦ uIn z * f z) ⋆[ContinuousLinearMap.mul ℂ ℂ] g) 2 volume < ∞ := by
    refine (MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ)
      hF₁.aestronglyMeasurable hg₂.aestronglyMeasurable one_le_two).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hF₁₁.eLpNorm_lt_top)
      hg₂.eLpNorm_lt_top
  have hconv₂ : MemLp ((fun z ↦ uIn z * f z) ⋆[ContinuousLinearMap.mul ℂ ℂ] g) 2 volume :=
    memLp_iff.mpr hconv_lt
  have heq : qpftConv μ f g = fun t : ℝ ↦
      Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
        ((fun z ↦ uIn z * f z) ⋆[ContinuousLinearMap.mul ℂ ℂ] g) t :=
    funext (qpftConv_eq_mul_convolution μ f g)
  rw [heq]
  exact memLp_mul_unimodular (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _) hconv₂

/-- Convolution theorem for the pointwise quadratic-phase Fourier transform on `L¹(ℝ, ℂ)`. -/
theorem qpftFun_qpftConv (μ : QPFTParam) {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (ξ : ℝ) :
    qpftFun μ (qpftConv μ f g) ξ =
      (qpftConst μ.b)⁻¹ * Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
        qpftFun μ f ξ *
        qpftFun μ (fun u ↦
          Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * g u) ξ := by
  let uIn : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ))
  have huIn_c : Continuous uIn := by unfold uIn; fun_prop
  let F₁ : ℝ → ℂ := fun z ↦ uIn z * f z
  have hF₁ : Integrable F₁ volume :=
    integrable_mul_unimodular huIn_c (fun _ ↦ norm_exp_I_ofReal _) hf
  let gtilde : ℝ → ℂ :=
    fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * g u
  have hmod_conv : (fun t : ℝ ↦ uIn t * qpftConv μ f g t) =
      (F₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] g) := by
    ext t; dsimp only [uIn, F₁]
    rw [qpftConv_eq_mul_convolution, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ) +
        -Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  have hmod_gtilde : (fun u : ℝ ↦ uIn u * gtilde u) = g := by
    ext u; dsimp only [gtilde, uIn]
    rw [← mul_assoc, ← Complex.exp_add,
      show Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ) +
        -Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  rw [qpftFun_eq_fourier μ (qpftConv μ f g) ξ, hmod_conv,
    Real.fourier_mul_convolution_eq hF₁ hg (-μ.b * ξ / (2 * Real.pi)),
    qpftFun_eq_fourier μ f ξ, qpftFun_eq_fourier μ gtilde ξ, hmod_gtilde]
  have hcb : (qpftConst μ.b)⁻¹ * qpftConst μ.b = 1 := inv_mul_cancel₀ (qpftConst_ne_zero μ.hb)
  have hexp : Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ) +
      Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
  calc qpftConst μ.b * Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
        (𝓕 F₁ (-μ.b * ξ / (2 * Real.pi)) * 𝓕 g (-μ.b * ξ / (2 * Real.pi)))
      = ((qpftConst μ.b)⁻¹ * qpftConst μ.b) *
          (Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ))) *
          (qpftConst μ.b * Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
            (𝓕 F₁ (-μ.b * ξ / (2 * Real.pi)) * 𝓕 g (-μ.b * ξ / (2 * Real.pi)))) := by
          rw [hcb, hexp, one_mul, one_mul]
    _ = _ := by ring

private lemma ae_integrable_qpftConv_integrand (μ : QPFTParam) {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg₂ : MemLp g 2 volume) :
    ∀ᵐ t : ℝ ∂volume, Integrable (fun z : ℝ ↦ f z * g (t - z) *
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ))) volume := by
  have hlin := MeasureTheory.lintegral_lconvolution_sq_le (μ := volume)
    (f := fun z : ℝ ↦ ‖f z‖ₑ) (g := fun u : ℝ ↦ ‖g u‖ₑ)
    hf.aestronglyMeasurable.eNorm hg₂.aestronglyMeasurable.eNorm
  have hfg_lt : (∫⁻ y : ℝ, ‖f y‖ₑ) ^ 2 * ∫⁻ x : ℝ, ‖g x‖ₑ ^ 2 < ⊤ := by
    have hf1 : ∫⁻ y : ℝ, ‖f y‖ₑ < ⊤ := hf.hasFiniteIntegral
    have hg_sq : ∫⁻ x : ℝ, ‖g x‖ₑ ^ 2 < ⊤ := by
      have heLp := hg₂.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg₂.aestronglyMeasurable,
        eLpNorm', ENNReal.toReal_ofNat] at heLp
      have hpow := ENNReal.rpow_lt_top_of_nonneg (show (0 : ℝ) ≤ 2 by positivity) heLp.ne
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        show (fun x : ℝ ↦ ‖g x‖ₑ ^ (2 : ℝ)) = fun x : ℝ ↦ ‖g x‖ₑ ^ (2 : ℕ) by
          ext x; exact ENNReal.rpow_ofNat _ 2] at hpow
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hf1) hg_sq
  have hfin_ae : ∀ᵐ t : ℝ ∂volume,
      ((fun z : ℝ ↦ ‖f z‖ₑ) ⋆ₗ[volume] (fun u : ℝ ↦ ‖g u‖ₑ)) t ^ 2 < ⊤ :=
    ae_lt_top' ((MeasureTheory.aemeasurable_lconvolution hf.aestronglyMeasurable.eNorm
      hg₂.aestronglyMeasurable.eNorm).pow_const 2) (hlin.trans_lt hfg_lt).ne
  filter_upwards [hfin_ae] with t ht
  have ht1 : ∫⁻ z : ℝ, ‖f z‖ₑ * ‖g (t - z)‖ₑ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hconv_eq : ((fun z : ℝ ↦ ‖f z‖ₑ) ⋆ₗ[volume] (fun u : ℝ ↦ ‖g u‖ₑ)) t =
        ∫⁻ z : ℝ, ‖f z‖ₑ * ‖g (t - z)‖ₑ := by
      simp [MeasureTheory.lconvolution_def, sub_eq_add_neg, add_comm]
    rw [hconv_eq, htop, ENNReal.top_pow two_ne_zero] at ht
    exact lt_irrefl _ ht
  have hmeas_gt : AEStronglyMeasurable (fun z : ℝ ↦ g (t - z)) volume :=
    hg₂.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_left_real t)
  have hexp_c : Continuous (fun z : ℝ ↦
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ))) := by fun_prop
  refine ⟨(hf.aestronglyMeasurable.mul hmeas_gt).mul hexp_c.aestronglyMeasurable, ?_⟩
  change ∫⁻ z : ℝ, ‖f z * g (t - z) *
    Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ))‖ₑ < ⊤
  simpa only [eNorm_mul, ← ofReal_norm (Complex.exp _), norm_exp_neg_I_ofReal, ENNReal.ofReal_one,
    mul_one] using ht1

/-- Unitary `L²` convolution theorem for the quadratic-phase Fourier transform (`f ∈ L¹(ℝ, ℂ)`,
`g ∈ L²(ℝ, ℂ)`): `qpftLIE μ (qpftConv μ f g)` equals
`(qpftConst μ.b)⁻¹ * exp(-i(c ξ² + e ξ)) * qpftFun μ f ξ * qpftLIE μ (qpftChirpConjLp μ g) ξ`
almost everywhere. -/
theorem qpftLIE_qpftConv (μ : QPFTParam) {f : ℝ → ℂ} (hf : Integrable f volume)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(qpftLIE μ ((memLp_qpftConv_two μ hf (Lp.memLp g)).toLp (qpftConv μ f g))) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ (qpftConst μ.b)⁻¹ * Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
        qpftFun μ f ξ * (⇑(qpftLIE μ (qpftChirpConjLp μ g)) : ℝ → ℂ) ξ := by
  let mult : ℝ → ℂ := fun ξ ↦
    (qpftConst μ.b)⁻¹ * Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      qpftFun μ f ξ
  have hQf_cont : Continuous (qpftFun μ f) := by
    have heq : qpftFun μ f = fun ξ : ℝ ↦
        qpftConst μ.b * Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
          (𝓕 (fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t))
            (-μ.b * ξ / (2 * Real.pi)) := funext (qpftFun_eq_fourier μ f)
    rw [heq]
    have hF_cont : Continuous
        (𝓕 (fun t ↦ Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂
        (integrable_mul_unimodular (by fun_prop) (fun _ ↦ norm_exp_I_ofReal _) hf)
    exact ((continuous_const.mul (by fun_prop)).mul (hF_cont.comp (by fun_prop)))
  have hmult_cont : Continuous mult := ((continuous_const.mul (by fun_prop)).mul hQf_cont)
  let M : ℝ := ‖(qpftConst μ.b)⁻¹‖ * (Real.sqrt (|μ.b| / (2 * Real.pi)) * ∫ t : ℝ, ‖f t‖)
  have hmult_bdd : ∀ ξ : ℝ, ‖mult ξ‖ ≤ M := fun ξ ↦ by
    dsimp only [mult, M]
    rw [norm_mul, norm_mul, norm_exp_neg_I_ofReal, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [qpftFun_def]
    calc ‖∫ t : ℝ, f t * qpftKernel μ t ξ‖
        ≤ ∫ t : ℝ, ‖f t * qpftKernel μ t ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, Real.sqrt (|μ.b| / (2 * Real.pi)) * ‖f t‖ := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only; rw [norm_mul, norm_qpftKernel, mul_comm]
      _ = Real.sqrt (|μ.b| / (2 * Real.pi)) * ∫ t : ℝ, ‖f t‖ := integral_const_mul _ _
  let multMem : MemLp mult ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound hmult_cont.aestronglyMeasurable M (.of_forall hmult_bdd)
  let Rop : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.multiplicationOperator (multMem.toLp mult)).comp
      ((qpftLIE μ).toContinuousLinearEquiv.toContinuousLinearMap.comp (qpftChirpConjLp μ))
  let convMap : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun u ↦
    (memLp_qpftConv_two μ hf (Lp.memLp u)).toLp (qpftConv μ f u)
  have hconvMap_lip : ∀ u₁ u₂ : Lp ℂ 2 (volume : Measure ℝ),
      ‖convMap u₁ - convMap u₂‖ ≤ (eLpNorm f 1 volume).toReal * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    have hsub_ae : (⇑(convMap u₁ - convMap u₂) : ℝ → ℂ) =ᵐ[volume]
        qpftConv μ f (fun u : ℝ ↦ (u₁ : ℝ → ℂ) u - (u₂ : ℝ → ℂ) u) := by
      filter_upwards [Lp.coeFn_sub (convMap u₁) (convMap u₂),
        (memLp_qpftConv_two μ hf (Lp.memLp u₁)).coeFn_toLp,
        (memLp_qpftConv_two μ hf (Lp.memLp u₂)).coeFn_toLp,
        ae_integrable_qpftConv_integrand μ hf (Lp.memLp u₁),
        ae_integrable_qpftConv_integrand μ hf (Lp.memLp u₂)] with t h1 h2 h3 hint1 hint2
      rw [h1, Pi.sub_apply, h2, h3, qpftConv_def, qpftConv_def, qpftConv_def,
        ← integral_sub hint1 hint2]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only; ring
    let uIn : ℝ → ℂ := fun z ↦ Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ))
    have huIn_c : Continuous uIn := by unfold uIn; fun_prop
    have hF₁ : Integrable (fun z ↦ uIn z * f z) volume :=
      integrable_mul_unimodular huIn_c (fun _ ↦ norm_exp_I_ofReal _) hf
    have heLp_F₁ : eLpNorm (fun z ↦ uIn z * f z) 1 volume = eLpNorm f 1 volume :=
      eLpNorm_congr_norm_ae (huIn_c.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        hf.aestronglyMeasurable (.of_forall fun z ↦ by rw [norm_mul, norm_exp_I_ofReal, one_mul])
    have hd_meas : AEStronglyMeasurable (fun u : ℝ ↦ (u₁ : ℝ → ℂ) u - (u₂ : ℝ → ℂ) u) volume :=
      (Lp.aestronglyMeasurable u₁).sub (Lp.aestronglyMeasurable u₂)
    have heLp_le : eLpNorm (qpftConv μ f (fun u : ℝ ↦ (u₁ : ℝ → ℂ) u - (u₂ : ℝ → ℂ) u))
        2 volume ≤ eLpNorm f 1 volume * eLpNorm (u₁ - u₂) 2 volume := by
      have hnorm_conv : eLpNorm (qpftConv μ f (fun u : ℝ ↦ (u₁ : ℝ → ℂ) u - (u₂ : ℝ → ℂ) u))
          2 volume = eLpNorm ((fun z ↦ uIn z * f z) ⋆[ContinuousLinearMap.mul ℂ ℂ]
            (fun u : ℝ ↦ (u₁ : ℝ → ℂ) u - (u₂ : ℝ → ℂ) u)) 2 volume := by
        refine eLpNorm_congr_norm_ae
          (memLp_qpftConv_two μ hf ((Lp.memLp u₁).sub (Lp.memLp u₂))).aestronglyMeasurable
          (MeasureTheory.AEStronglyMeasurable.convolution (L := ContinuousLinearMap.mul ℂ ℂ)
            hF₁.aestronglyMeasurable hd_meas) (.of_forall fun t ↦ ?_)
        rw [qpftConv_eq_mul_convolution, norm_mul, norm_exp_neg_I_ofReal, one_mul]
      rw [hnorm_conv]
      refine (MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ)
        hF₁.aestronglyMeasurable hd_meas one_le_two).trans ?_
      have hmul_le : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
        rw [← ENNReal.ofReal_one, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
      have hsub_norm : eLpNorm (fun u : ℝ ↦ (u₁ : ℝ → ℂ) u - (u₂ : ℝ → ℂ) u) 2 volume =
          eLpNorm (u₁ - u₂) 2 volume :=
        eLpNorm_congr_ae (Lp.coeFn_sub u₁ u₂).symm
      rw [heLp_F₁, hsub_norm]
      calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm f 1 volume * eLpNorm (u₁ - u₂) 2 volume
          ≤ 1 * eLpNorm f 1 volume * eLpNorm (u₁ - u₂) 2 volume := by gcongr
        _ = eLpNorm f 1 volume * eLpNorm (u₁ - u₂) 2 volume := by rw [one_mul]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hsub_ae, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top.ne
        (Lp.eLpNorm_ne_top _)) heLp_le
  have hconvMap_cont : Continuous convMap := by
    refine (LipschitzWith.of_dist_le_mul (K := (eLpNorm f 1 volume).toNNReal)
      fun u₁ u₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ENNReal.coe_toNNReal_eq_toReal]
    exact hconvMap_lip u₁ u₂
  have hop_eq : qpftLIE μ (convMap g) = Rop g := by
    refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction_on
      (p := fun u ↦ qpftLIE μ (convMap u) = Rop u) g
      (isClosed_eq ((qpftLIE μ).continuous.comp hconvMap_cont) Rop.continuous) fun ψ ↦ ?_
    dsimp only [SchwartzMap.toLpCLM_apply]
    let gn : Lp ℂ 2 (volume : Measure ℝ) := ψ.toLp 2 (μ := volume)
    change qpftLIE μ (convMap gn) = Rop gn
    have hgn_ae : (gn : ℝ → ℂ) =ᵐ[volume] (ψ : ℝ → ℂ) := ψ.coeFn_toLp 2 volume
    have hconv_ae : qpftConv μ f gn =ᵐ[volume] qpftConv μ f ψ := by
      filter_upwards [ae_integrable_qpftConv_integrand μ hf (Lp.memLp gn)] with t _
      rw [qpftConv_def, qpftConv_def]
      refine integral_congr_ae ?_
      filter_upwards [(measurePreserving_sub_left_real t).quasiMeasurePreserving.ae_eq_comp
        hgn_ae] with z hz
      dsimp only [Function.comp_apply] at hz ⊢
      rw [hz]
    have htoLp_eq : convMap gn = (memLp_qpftConv_two μ hf (ψ.memLp 2 volume)).toLp
        (qpftConv μ f ψ) := by
      apply Lp.ext
      filter_upwards [(memLp_qpftConv_two μ hf (Lp.memLp gn)).coeFn_toLp,
        (memLp_qpftConv_two μ hf (ψ.memLp 2 volume)).coeFn_toLp, hconv_ae] with t h1 h2 h3
      rw [h1, h2, h3]
    let ψ_mod : ℝ → ℂ :=
      fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * ψ u
    have hψm₁ : Integrable ψ_mod volume :=
      integrable_mul_unimodular (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _)
        ψ.integrable
    have hψm₂ : MemLp ψ_mod 2 volume :=
      memLp_mul_unimodular (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _)
        (ψ.memLp 2 volume)
    have hchirp_eq : qpftChirpConjLp μ gn = hψm₂.toLp ψ_mod := by
      apply Lp.ext
      filter_upwards [coeFn_qpftChirpConjLp μ gn, hgn_ae, hψm₂.coeFn_toLp] with u h1 h2 h3
      rw [h1, h2, h3]
    rw [htoLp_eq]
    apply Lp.ext
    have hRop : Rop gn = Lp.multiplicationOperator (multMem.toLp mult)
        (qpftLIE μ (hψm₂.toLp ψ_mod)) := by
      dsimp only [Rop, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [hchirp_eq]
    rw [hRop]
    filter_upwards [coeFn_qpftLIE_of_integrable μ (integrable_qpftConv μ hf ψ.integrable)
        (memLp_qpftConv_two μ hf (ψ.memLp 2 volume)),
      Lp.multiplicationOperator_ae (multMem.toLp mult) (qpftLIE μ (hψm₂.toLp ψ_mod)),
      multMem.coeFn_toLp,
      coeFn_qpftLIE_of_integrable μ hψm₁ hψm₂] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, smul_eq_mul, h4, qpftFun_qpftConv μ hf ψ.integrable ξ]
  change (⇑(qpftLIE μ (convMap g)) : ℝ → ℂ) =ᵐ[volume] _
  rw [hop_eq]
  filter_upwards [Lp.multiplicationOperator_ae (multMem.toLp mult)
      (qpftLIE μ (qpftChirpConjLp μ g)), multMem.coeFn_toLp] with ξ h1 h2
  change (⇑(Lp.multiplicationOperator (multMem.toLp mult)
    (qpftLIE μ (qpftChirpConjLp μ g))) : ℝ → ℂ) ξ = _
  rw [h1, h2, smul_eq_mul]

/-- Unconditional `L²(ℝ) × L²(ℝ)` quadratic-phase convolution identity via `qpftInvFun`: for all
`f, g ∈ L²(ℝ, ℂ)` and every `t ∈ ℝ`, the inverse QPFT integral of
`(qpftConst μ.b)⁻¹ * exp(-i(c ξ² + e ξ)) * qpftLIE μ f ξ * qpftLIE μ (qpftChirpConjLp μ g) ξ`
equals `qpftConv μ f g t`. -/
theorem qpftInvFun_mul_qpftLIE_eq_qpftConv (μ : QPFTParam)
    (f g : Lp ℂ 2 (volume : Measure ℝ)) (t : ℝ) :
    qpftInvFun μ (fun ξ ↦ (qpftConst μ.b)⁻¹ *
      Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      (qpftLIE μ f : ℝ → ℂ) ξ * (qpftLIE μ (qpftChirpConjLp μ g) : ℝ → ℂ) ξ) t =
    qpftConv μ f g t := by
  let Lfun : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun u ↦
    qpftInvFun μ (fun ξ ↦ (qpftConst μ.b)⁻¹ *
      Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      (qpftLIE μ u : ℝ → ℂ) ξ * (qpftLIE μ (qpftChirpConjLp μ g) : ℝ → ℂ) ξ) t
  let Rfun : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun u ↦ qpftConv μ u g t
  let H_g : Lp ℂ 2 (volume : Measure ℝ) := qpftLIE μ (qpftChirpConjLp μ g)
  have hgt_mem : MemLp (fun z : ℝ ↦ star ((g : ℝ → ℂ) (t - z) *
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ)))) 2 volume := by
    have hg_shift : MemLp (fun z : ℝ ↦ (g : ℝ → ℂ) (t - z)) 2 volume :=
      (Lp.memLp g).comp_measurePreserving (measurePreserving_sub_left_real t)
    have hprod : MemLp (fun z : ℝ ↦
        Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ)) *
          (g : ℝ → ℂ) (t - z)) 2 volume :=
      memLp_mul_unimodular (by fun_prop) (fun _ ↦ norm_exp_neg_I_ofReal _) hg_shift
    refine hprod.mono (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [norm_star, mul_comm]
  let gtLp : Lp ℂ 2 (volume : Measure ℝ) := hgt_mem.toLp _
  have hR_inner : ∀ u : Lp ℂ 2 (volume : Measure ℝ), Rfun u = ⟪gtLp, u⟫_ℂ := by
    intro u
    rw [L2.inner_def]
    dsimp only [Rfun]
    rw [qpftConv_def]
    refine integral_congr_ae ?_
    filter_upwards [hgt_mem.coeFn_toLp] with z hz
    rw [hz, RCLike.inner_apply, starRingEnd_apply, star_star]
    ring
  have hR_cont : Continuous Rfun := by
    rw [funext hR_inner]; exact continuous_const.inner continuous_id
  let W_g : ℝ → ℂ := fun ξ ↦ star ((qpftConst μ.b)⁻¹ *
    Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
    (H_g : ℝ → ℂ) ξ * star (qpftKernel μ t ξ))
  have hW_mem : MemLp W_g 2 volume := by
    let cMod : ℝ := ‖(qpftConst μ.b)⁻¹‖ * Real.sqrt (|μ.b| / (2 * Real.pi))
    have hmeas : AEStronglyMeasurable W_g volume := by
      have hk_c : Continuous (fun ξ : ℝ ↦ star (qpftKernel μ t ξ)) := by
        have heq : (fun ξ : ℝ ↦ star (qpftKernel μ t ξ)) = fun ξ ↦ star (qpftConst μ.b *
            Complex.exp (Complex.I *
              ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ))) := by
          ext ξ; rw [qpftKernel_apply]
        rw [heq]; fun_prop
      exact ((((continuous_const.mul (by fun_prop)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable H_g)).mul hk_c.aestronglyMeasurable).star)
    refine ((Lp.memLp H_g).const_smul (cMod : ℂ)).mono hmeas (.of_forall fun ξ ↦ ?_)
    dsimp only [W_g, cMod, Pi.smul_apply]
    rw [norm_star, norm_mul, norm_mul, norm_mul, norm_exp_neg_I_ofReal, mul_one, norm_star,
      norm_qpftKernel, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
    ring_nf; rfl
  let WLp : Lp ℂ 2 (volume : Measure ℝ) := hW_mem.toLp W_g
  have hL_inner : ∀ u : Lp ℂ 2 (volume : Measure ℝ), Lfun u = ⟪WLp, qpftLIE μ u⟫_ℂ := by
    intro u
    rw [L2.inner_def]
    dsimp only [Lfun]
    rw [qpftInvFun_def]
    refine integral_congr_ae ?_
    filter_upwards [hW_mem.coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply, starRingEnd_apply, star_star]
    ring
  have hL_cont : Continuous Lfun := by
    rw [funext hL_inner]; exact continuous_const.inner (qpftLIE μ).continuous
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun u ↦ Lfun u = Rfun u) f
    (isClosed_eq hL_cont hR_cont) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have htoLp : φ.toLp 2 (μ := volume) = hφ₂.toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  rw [htoLp]
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun v ↦
    qpftInvFun μ (fun ξ ↦ (qpftConst μ.b)⁻¹ *
      Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      (qpftLIE μ (hφ₂.toLp (φ : ℝ → ℂ)) : ℝ → ℂ) ξ *
      (qpftLIE μ (qpftChirpConjLp μ v) : ℝ → ℂ) ξ) t
  let R₂ : Lp ℂ 2 (volume : Measure ℝ) → ℂ := fun v ↦ qpftConv μ (hφ₂.toLp (φ : ℝ → ℂ)) v t
  let F_φ : Lp ℂ 2 (volume : Measure ℝ) := qpftLIE μ (hφ₂.toLp (φ : ℝ → ℂ))
  let W_φ : ℝ → ℂ := fun ξ ↦ star ((qpftConst μ.b)⁻¹ *
    Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
    (F_φ : ℝ → ℂ) ξ * star (qpftKernel μ t ξ))
  have hWφ_mem : MemLp W_φ 2 volume := by
    let cMod : ℝ := ‖(qpftConst μ.b)⁻¹‖ * Real.sqrt (|μ.b| / (2 * Real.pi))
    have hmeas : AEStronglyMeasurable W_φ volume := by
      have hk_c : Continuous (fun ξ : ℝ ↦ star (qpftKernel μ t ξ)) := by
        have heq : (fun ξ : ℝ ↦ star (qpftKernel μ t ξ)) = fun ξ ↦ star (qpftConst μ.b *
            Complex.exp (Complex.I *
              ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ))) := by
          ext ξ; rw [qpftKernel_apply]
        rw [heq]; fun_prop
      exact ((((continuous_const.mul (by fun_prop)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable F_φ)).mul hk_c.aestronglyMeasurable).star)
    refine ((Lp.memLp F_φ).const_smul (cMod : ℂ)).mono hmeas (.of_forall fun ξ ↦ ?_)
    dsimp only [W_φ, cMod, Pi.smul_apply]
    rw [norm_star, norm_mul, norm_mul, norm_mul, norm_exp_neg_I_ofReal, mul_one, norm_star,
      norm_qpftKernel, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
    ring_nf; rfl
  let WφLp : Lp ℂ 2 (volume : Measure ℝ) := hWφ_mem.toLp W_φ
  have hL₂_inner : ∀ v : Lp ℂ 2 (volume : Measure ℝ),
      L₂ v = ⟪WφLp, qpftLIE μ (qpftChirpConjLp μ v)⟫_ℂ := by
    intro v; rw [L2.inner_def]; dsimp only [L₂]; rw [qpftInvFun_def]
    refine integral_congr_ae ?_
    filter_upwards [hWφ_mem.coeFn_toLp] with ξ hξ
    rw [hξ, RCLike.inner_apply, starRingEnd_apply, star_star]
    dsimp only [F_φ]; ring
  have hL₂_cont : Continuous L₂ := by
    rw [funext hL₂_inner]
    exact continuous_const.inner ((qpftLIE μ).continuous.comp (qpftChirpConjLp μ).continuous)
  have hφt_mem : MemLp (fun u : ℝ ↦ star ((φ : ℝ → ℂ) (t - u) *
      Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - (t - u) ^ 2) + μ.d * u : ℝ) : ℂ)))) 2 volume := by
    have hφ_shift : MemLp (fun u : ℝ ↦ (φ : ℝ → ℂ) (t - u)) 2 volume :=
      hφ₂.comp_measurePreserving (measurePreserving_sub_left_real t)
    have hprod : MemLp (fun u : ℝ ↦
        Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - (t - u) ^ 2) + μ.d * u : ℝ) : ℂ)) *
          (φ : ℝ → ℂ) (t - u)) 2 volume :=
      memLp_mul_unimodular (by fun_prop) (fun _ ↦ norm_exp_neg_I_ofReal _) hφ_shift
    refine hprod.mono (by fun_prop) (.of_forall fun u ↦ ?_)
    rw [norm_star, mul_comm]
  let φtLp : Lp ℂ 2 (volume : Measure ℝ) := hφt_mem.toLp _
  have hR₂_inner : ∀ v : Lp ℂ 2 (volume : Measure ℝ), R₂ v = ⟪φtLp, v⟫_ℂ := by
    intro v; rw [L2.inner_def]; dsimp only [R₂]; rw [qpftConv_def]
    have hcov := integral_sub_left_eq_self (μ := volume)
      (fun z : ℝ ↦ (hφ₂.toLp (φ : ℝ → ℂ) : ℝ → ℂ) z * (v : ℝ → ℂ) (t - z) *
        Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - z ^ 2) + μ.d * (t - z) : ℝ) : ℂ))) t
    rw [← hcov]
    refine integral_congr_ae ?_
    filter_upwards [hφt_mem.coeFn_toLp,
      (measurePreserving_sub_left_real t).quasiMeasurePreserving.ae_eq_comp hφ₂.coeFn_toLp]
      with u hu hφu
    dsimp only [Function.comp_apply] at hφu ⊢
    rw [hu, hφu, RCLike.inner_apply, starRingEnd_apply, star_star, show t - (t - u) = u by ring]
    ring
  have hR₂_cont : Continuous R₂ := by
    rw [funext hR₂_inner]; exact continuous_const.inner continuous_id
  change L₂ g = R₂ g
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun v ↦ L₂ v = R₂ v) g
    (isClosed_eq hL₂_cont hR₂_cont) fun ψ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hψ₂ : MemLp (ψ : ℝ → ℂ) 2 volume := ψ.memLp 2 volume
  have hψ_toLp : ψ.toLp 2 (μ := volume) = hψ₂.toLp (ψ : ℝ → ℂ) :=
    Lp.ext ((ψ.coeFn_toLp 2 volume).trans hψ₂.coeFn_toLp.symm)
  rw [hψ_toLp]
  have hR₂_ψ : R₂ (hψ₂.toLp (ψ : ℝ → ℂ)) = qpftConv μ φ ψ t := by
    dsimp only [R₂]; rw [qpftConv_def, qpftConv_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ₂.coeFn_toLp,
      (measurePreserving_sub_left_real t).quasiMeasurePreserving.ae_eq_comp hψ₂.coeFn_toLp]
      with z hφz hψz
    dsimp only [Function.comp_apply] at hψz ⊢
    rw [hφz, hψz]
  let ψ_mod : ℝ → ℂ :=
    fun u ↦ Complex.exp (-Complex.I * ((μ.a * u ^ 2 + μ.d * u : ℝ) : ℂ)) * ψ u
  have hψm₁ : Integrable ψ_mod volume :=
    integrable_mul_unimodular (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _)
      ψ.integrable
  have hψm₂ : MemLp ψ_mod 2 volume :=
    memLp_mul_unimodular (continuous_chirpConj μ) (fun _ ↦ norm_exp_neg_I_ofReal _) hψ₂
  have hchirp_ψ : qpftChirpConjLp μ (hψ₂.toLp (ψ : ℝ → ℂ)) = hψm₂.toLp ψ_mod := by
    apply Lp.ext
    filter_upwards [coeFn_qpftChirpConjLp μ (hψ₂.toLp (ψ : ℝ → ℂ)), hψ₂.coeFn_toLp,
      hψm₂.coeFn_toLp] with u h1 h2 h3
    rw [h1, h2, h3]
  have hL₂_ψ : L₂ (hψ₂.toLp (ψ : ℝ → ℂ)) = qpftInvFun μ (qpftFun μ (qpftConv μ φ ψ)) t := by
    dsimp only [L₂]; rw [hchirp_ψ, qpftInvFun_def, qpftInvFun_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_qpftLIE_of_integrable μ φ.integrable hφ₂,
      coeFn_qpftLIE_of_integrable μ hψm₁ hψm₂] with ξ h1 h2
    rw [h1, h2, qpftFun_qpftConv μ φ.integrable ψ.integrable ξ]
  rw [hL₂_ψ, hR₂_ψ]
  have hQconv_int : Integrable (qpftFun μ (qpftConv μ φ ψ)) volume := by
    have heq : qpftFun μ (qpftConv μ φ ψ) = fun ξ : ℝ ↦
        (qpftConst μ.b)⁻¹ * Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
          (qpftFun μ φ ξ * qpftFun μ ψ_mod ξ) := by
      ext ξ; rw [qpftFun_qpftConv μ φ.integrable ψ.integrable ξ]; ring
    rw [heq]
    have hprod_int : Integrable (fun ξ : ℝ ↦ qpftFun μ φ ξ * qpftFun μ ψ_mod ξ) volume := by
      have h1 := memLp_qpftFun_two μ φ.integrable hφ₂
      have h2 := memLp_qpftFun_two μ hψm₁ hψm₂
      have hin := L2.integrable_inner (𝕜 := ℂ) (h1.toLp (qpftFun μ φ)) (h2.toLp (qpftFun μ ψ_mod))
      have hin' : Integrable (fun ξ : ℝ ↦ star (qpftFun μ φ ξ) * qpftFun μ ψ_mod ξ) volume := by
        refine hin.congr ?_
        filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with ξ ha hb
        rw [RCLike.inner_apply, starRingEnd_apply, ha, hb, mul_comm]
      exact hin'.norm.mono' (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable)
        (.of_forall fun ξ ↦ by rw [norm_mul, norm_mul, norm_star])
    refine (hprod_int.norm.const_mul ‖(qpftConst μ.b)⁻¹‖).mono'
      (((continuous_const.mul (by fun_prop)).aestronglyMeasurable).mul
        ((memLp_qpftFun_two μ φ.integrable hφ₂).aestronglyMeasurable.mul
          (memLp_qpftFun_two μ hψm₁ hψm₂).aestronglyMeasurable)) (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_mul, norm_exp_neg_I_ofReal, mul_one]
  have hconv_cont : Continuous (qpftConv μ φ ψ) := by
    have heq : qpftConv μ φ ψ = fun s : ℝ ↦
        Complex.exp (-Complex.I * ((μ.a * s ^ 2 + μ.d * s : ℝ) : ℂ)) *
          ((fun z : ℝ ↦ Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ)) * φ z)
            ⋆[ContinuousLinearMap.mul ℂ ℂ] (ψ : ℝ → ℂ)) s :=
      funext (qpftConv_eq_mul_convolution μ φ ψ)
    rw [heq]
    have hbdd : BddAbove (range fun z : ℝ ↦
        ‖Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ)) * φ z‖) := by
      refine ⟨SchwartzMap.seminorm ℝ 0 0 φ, forall_mem_range.mpr fun z ↦ ?_⟩
      rw [norm_mul, norm_exp_I_ofReal, one_mul]
      simpa using φ.le_seminorm ℝ 0 0 z
    exact (continuous_chirpConj μ).mul
      (hbdd.continuous_convolution_left_of_integrable (L := ContinuousLinearMap.mul ℂ ℂ)
        ((by fun_prop : Continuous fun z : ℝ ↦
          Complex.exp (Complex.I * ((μ.a * z ^ 2 + μ.d * z : ℝ) : ℂ))).mul φ.continuous)
        ψ.integrable)
  exact qpftInvFun_qpftFun_of_integrable μ (integrable_qpftConv μ φ.integrable ψ.integrable)
    hQconv_int hconv_cont.continuousAt

end

end Papers.arxiv_2202_12942
