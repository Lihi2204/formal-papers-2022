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

public import PaperLib.Analysis.Gabor.Symmetry
public import Papers.arxiv_2202_12942.QPFT
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Algebraic Covariance Properties of the Quadratic-Phase Fourier Transform

This module formalizes the linearity, translation, reflection, modulation, and complex conjugation
covariance theorems for the quadratic-phase Fourier transform in Subsection 2.5 of
`main.tex` (`arXiv:2202.12942v1`), *"Quadratic phase wave packet
transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, and Altyn Urynbassarova,
under standard Lean axioms.

## Main declarations

* Pointwise QPFT covariance properties: `qpftFun_linear`, `qpftFun_translate`, `qpftFun_add_arg`,
  `qpftFun_neg_arg`, `qpftFun_modulate`, `qpftFun_star`.
* Unitary $L^2(\mathbb{R})$ QPFT covariance properties: `qpftLIE_linear`, `qpftLIE_translate`,
  `qpftLIE_neg_arg`, `qpftLIE_modulate`, `qpftLIE_star`.

## Source correspondence

Corresponds to Theorem 2.2 (`\label{nth2}`) in Subsection 2.5 (`\label{sec 2}`) of
`main.tex` (`arXiv:2202.12942v1`).

See `README.md#formalization-notes` for details on the translation sign and modulation phase
in Theorem 2.2.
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

private lemma lp2_eq_of_schwartz_integrable
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ (φ : 𝓢(ℝ, ℂ)) (hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume),
      T₁ (hφ₂.toLp φ) = T₂ (hφ₂.toLp φ)) :
    ∀ f : Lp ℂ 2 (volume : Measure ℝ), T₁ f = T₂ f := by
  intro f
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have htoLp : φ.toLp 2 (μ := volume) = hφ₂.toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  rw [htoLp]
  exact heq φ hφ₂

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

/-! ### Pointwise Algebraic Covariance Properties -/

private lemma integrable_mul_qpftKernel (μ : QPFTParam) {f : ℝ → ℂ} (hf : Integrable f volume)
    (ξ : ℝ) : Integrable (fun t : ℝ ↦ f t * qpftKernel μ t ξ) volume := by
  have hcont : Continuous (fun t : ℝ ↦ qpftKernel μ t ξ) := by
    have heq : (fun t : ℝ ↦ qpftKernel μ t ξ) = fun t ↦ qpftConst μ.b * Complex.exp
        (Complex.I * ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
      ext t; rw [qpftKernel_apply]
    rw [heq]; fun_prop
  refine (hf.norm.const_mul (Real.sqrt (|μ.b| / (2 * Real.pi)))).mono'
    (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_qpftKernel, mul_comm]

/-- Linearity of the pointwise QPFT on integrable functions. -/
theorem qpftFun_linear (μ : QPFTParam) {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (α β : ℂ) (ξ : ℝ) :
    qpftFun μ (fun t ↦ α * f t + β * g t) ξ = α * qpftFun μ f ξ + β * qpftFun μ g ξ := by
  rw [qpftFun_def, qpftFun_def, qpftFun_def]
  have hfK : Integrable (fun t : ℝ ↦ α * (f t * qpftKernel μ t ξ)) volume :=
    (integrable_mul_qpftKernel μ hf ξ).const_mul α
  have hgK : Integrable (fun t : ℝ ↦ β * (g t * qpftKernel μ t ξ)) volume :=
    (integrable_mul_qpftKernel μ hg ξ).const_mul β
  have hrew : (fun t : ℝ ↦ (α * f t + β * g t) * qpftKernel μ t ξ) =
      fun t : ℝ ↦ α * (f t * qpftKernel μ t ξ) + β * (g t * qpftKernel μ t ξ) := by
    ext t; ring
  rw [hrew, integral_add hfK hgK, integral_const_mul, integral_const_mul]

/-- Right-shift translation covariance of the pointwise QPFT:
`Q_μ[t ↦ f(t - τ)](ξ) = exp(i(a τ² + b τ ξ + d τ)) Q_μ[t ↦ exp(2 i a τ t) f(t)](ξ)`. -/
theorem qpftFun_translate (μ : QPFTParam) (f : ℝ → ℂ) (τ ξ : ℝ) :
    qpftFun μ (fun t ↦ f (t - τ)) ξ =
      Complex.exp (Complex.I * ((μ.a * τ ^ 2 + μ.b * τ * ξ + μ.d * τ : ℝ) : ℂ)) *
        qpftFun μ (fun t ↦ Complex.exp (Complex.I * ((2 * μ.a * τ * t : ℝ) : ℂ)) * f t) ξ := by
  rw [qpftFun_def, qpftFun_def, ← integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ f u * qpftKernel μ (u + τ) ξ) τ
  have hsimp : (fun t : ℝ ↦ f (t - τ) * qpftKernel μ ((t - τ) + τ) ξ) =
      fun t : ℝ ↦ f (t - τ) * qpftKernel μ t ξ := by ext t; rw [sub_add_cancel]
  rw [hsimp] at hshift
  rw [hshift]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [qpftKernel_apply, qpftKernel_apply]
  have hexp : Complex.exp (Complex.I *
        ((μ.a * (u + τ) ^ 2 + μ.b * (u + τ) * ξ + μ.c * ξ ^ 2 + μ.d * (u + τ) +
          μ.e * ξ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((μ.a * τ ^ 2 + μ.b * τ * ξ + μ.d * τ : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * μ.a * τ * u : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((μ.a * u ^ 2 + μ.b * u * ξ + μ.c * ξ ^ 2 + μ.d * u + μ.e * ξ : ℝ) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc f u * (qpftConst μ.b * Complex.exp (Complex.I *
          ((μ.a * (u + τ) ^ 2 + μ.b * (u + τ) * ξ + μ.c * ξ ^ 2 + μ.d * (u + τ) +
            μ.e * ξ : ℝ) : ℂ)))
      = f u * qpftConst μ.b * Complex.exp (Complex.I *
          ((μ.a * (u + τ) ^ 2 + μ.b * (u + τ) * ξ + μ.c * ξ ^ 2 + μ.d * (u + τ) +
            μ.e * ξ : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hexp]; ring

/-- Left-shift translation covariance of the pointwise QPFT:
`Q_μ[t ↦ f(t + τ)](ξ) = exp(-i(-a τ² + b τ ξ + d τ)) Q_μ[t ↦ exp(-2 i a τ t) f(t)](ξ)`. -/
theorem qpftFun_add_arg (μ : QPFTParam) (f : ℝ → ℂ) (τ ξ : ℝ) :
    qpftFun μ (fun t ↦ f (t + τ)) ξ =
      Complex.exp (Complex.I * ((μ.a * τ ^ 2 - μ.b * τ * ξ - μ.d * τ : ℝ) : ℂ)) *
        qpftFun μ (fun t ↦ Complex.exp (-Complex.I * ((2 * μ.a * τ * t : ℝ) : ℂ)) * f t) ξ := by
  have h := qpftFun_translate μ f (-τ) ξ
  simp only [sub_neg_eq_add, even_two.neg_pow, mul_neg, neg_mul] at h
  rw [h]
  have h1 : Complex.exp (Complex.I * ((μ.a * τ ^ 2 + -(μ.b * τ * ξ) + -(μ.d * τ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((μ.a * τ ^ 2 - μ.b * τ * ξ - μ.d * τ : ℝ) : ℂ)) := by
    rfl
  have h2 : (fun t : ℝ ↦ Complex.exp (Complex.I * ((-(2 * μ.a * τ * t) : ℝ) : ℂ)) * f t) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * ((2 * μ.a * τ * t : ℝ) : ℂ)) * f t := by
    ext t; congr 1; congr 1; push_cast; ring
  rw [h1, h2]

/-- Spatial reflection covariance of the pointwise QPFT: `Q_μ[t ↦ f(-t)](ξ) = Q_{μ'}[f](-ξ)`. -/
theorem qpftFun_neg_arg (μ : QPFTParam) (f : ℝ → ℂ) (ξ : ℝ) :
    qpftFun μ (fun t ↦ f (-t)) ξ = qpftFun μ.reflectParam f (-ξ) := by
  rw [qpftFun_def, qpftFun_def,
    ← integral_neg_eq_self (μ := volume) (fun u : ℝ ↦ f u * qpftKernel μ.reflectParam u (-ξ))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpftKernel_apply, qpftKernel_apply]
  simp only [QPFTParam.reflectParam_a, QPFTParam.reflectParam_b, QPFTParam.reflectParam_c,
    QPFTParam.reflectParam_d, QPFTParam.reflectParam_e]
  congr 2; congr 1; push_cast; ring

/-- Frequency modulation covariance of the pointwise QPFT:
`Q_μ[t ↦ exp(i α t) f(t)](ξ) = exp(-i(c α² + 2 c α b ξ + e α b) / b²) Q_μ[f](ξ + α / b)`. -/
theorem qpftFun_modulate (μ : QPFTParam) (f : ℝ → ℂ) (α ξ : ℝ) :
    qpftFun μ (fun t ↦ Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) * f t) ξ =
      Complex.exp (-Complex.I *
        (((μ.c * α ^ 2 + 2 * μ.c * α * μ.b * ξ + μ.e * α * μ.b) / μ.b ^ 2 : ℝ) : ℂ)) *
        qpftFun μ f (ξ + α / μ.b) := by
  rw [qpftFun_def, qpftFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpftKernel_apply, qpftKernel_apply]
  have hexp : Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) =
      Complex.exp (-Complex.I *
        (((μ.c * α ^ 2 + 2 * μ.c * α * μ.b * ξ + μ.e * α * μ.b) / μ.b ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * (ξ + α / μ.b) + μ.c * (ξ + α / μ.b) ^ 2 +
            μ.d * t + μ.e * (ξ + α / μ.b) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hb : (μ.b : ℂ) ≠ 0 := by exact_mod_cast μ.hb
    push_cast; field_simp [hb]; ring
  calc Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) * f t *
        (qpftConst μ.b * Complex.exp (Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)))
      = f t * qpftConst μ.b * (Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hexp]; ring

/-- Complex conjugation covariance of the pointwise QPFT: `Q_μ[star ∘ f](ξ) = star (Q_{-μ}[f](ξ))`.
-/
theorem qpftFun_star (μ : QPFTParam) (f : ℝ → ℂ) (ξ : ℝ) :
    qpftFun μ (fun t ↦ star (f t)) ξ = star (qpftFun μ.neg f ξ) := by
  rw [qpftFun_def, qpftFun_def, Complex.star_def, ← Complex.conjCLE_apply,
    ← Complex.conjCLE.integral_comp_comm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.conjCLE_apply, map_mul, ← Complex.star_def, star_qpftKernel, qpftKernel_apply]
  simp only [QPFTParam.neg_a, QPFTParam.neg_b, QPFTParam.neg_c, QPFTParam.neg_d, QPFTParam.neg_e,
    neg_neg]
  congr 2; congr 1; push_cast; ring

/-! ### Unitary `L²(ℝ)` Algebraic Covariance Properties -/

/-- Linearity of the unitary `L²` QPFT operator. -/
theorem qpftLIE_linear (μ : QPFTParam) (f g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℂ) :
    qpftLIE μ (α • f + β • g) = α • qpftLIE μ f + β • qpftLIE μ g := by
  rw [map_add, map_smul, map_smul]

/-- Translation covariance of the unitary `L²` QPFT operator. -/
theorem qpftLIE_translate (μ : QPFTParam) (τ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(qpftLIE μ (Gabor.Euclidean.translateLp τ f)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (Complex.I * ((μ.a * τ ^ 2 + μ.b * τ * ξ + μ.d * τ : ℝ) : ℂ)) *
        (⇑(qpftLIE μ (Gabor.Euclidean.modulateLp (μ.a * τ / Real.pi) f)) : ℝ → ℂ) ξ := by
  let uPhase : ℝ → ℂ := fun ξ ↦
    Complex.exp (Complex.I * ((μ.a * τ ^ 2 + μ.b * τ * ξ + μ.d * τ : ℝ) : ℂ))
  have hu_c : Continuous uPhase := by unfold uPhase; fun_prop
  have hu_n : ∀ ξ, ‖uPhase ξ‖ = 1 := fun _ ↦ norm_exp_I_ofReal _
  have hop : qpftLIE μ (Gabor.Euclidean.translateLp τ f) =
      unimodularMulCLM uPhase hu_c hu_n
        (qpftLIE μ (Gabor.Euclidean.modulateLp (μ.a * τ / Real.pi) f)) := by
    refine lp2_eq_of_schwartz_integrable
      ((qpftLIE μ).continuous.comp (Gabor.Euclidean.translateLp τ).continuous)
      ((unimodularMulCLM uPhase hu_c hu_n).continuous.comp
        ((qpftLIE μ).continuous.comp (Gabor.Euclidean.modulateLp (μ.a * τ / Real.pi)).continuous))
      (fun φ hφ₂ ↦ ?_) f
    dsimp only [Function.comp_apply]
    let f_tr : ℝ → ℂ := fun t ↦ φ (t - τ)
    have htr₁ : Integrable f_tr volume := φ.integrable.comp_sub_right τ
    have htr₂ : MemLp f_tr 2 volume :=
      hφ₂.comp_measurePreserving (measurePreserving_sub_right (volume : Measure ℝ) τ)
    have htr_lp : Gabor.Euclidean.translateLp τ (hφ₂.toLp (φ : ℝ → ℂ)) = htr₂.toLp f_tr := by
      apply Lp.ext
      filter_upwards [Gabor.Euclidean.coeFn_translateLp_toLp τ hφ₂, htr₂.coeFn_toLp] with t h1 h2
      rw [h1, Gabor.Euclidean.translateFun_apply, h2]
    let uIn : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((2 * μ.a * τ * t : ℝ) : ℂ))
    have huIn_c : Continuous uIn := by unfold uIn; fun_prop
    have huIn_n : ∀ t, ‖uIn t‖ = 1 := fun _ ↦ norm_exp_I_ofReal _
    let f_mod : ℝ → ℂ := fun t ↦ uIn t * φ t
    have hmod₁ : Integrable f_mod volume := integrable_mul_unimodular huIn_c huIn_n φ.integrable
    have hmod₂ : MemLp f_mod 2 volume := memLp_mul_unimodular huIn_c huIn_n hφ₂
    have hmod_lp : Gabor.Euclidean.modulateLp (μ.a * τ / Real.pi) (hφ₂.toLp (φ : ℝ → ℂ)) =
        hmod₂.toLp f_mod := by
      apply Lp.ext
      filter_upwards [Gabor.Euclidean.coeFn_modulateLp (μ.a * τ / Real.pi) (hφ₂.toLp (φ : ℝ → ℂ)),
        hφ₂.coeFn_toLp, hmod₂.coeFn_toLp] with t h1 h2 h3
      rw [h1, Gabor.Euclidean.modulateFun_apply, h2, h3]
      dsimp only [f_mod, uIn]; congr 2; rw [RCLike.inner_apply, conj_trivial]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [htr_lp, hmod_lp]
    apply Lp.ext
    filter_upwards [coeFn_qpftLIE_of_integrable μ htr₁ htr₂,
      coeFn_unimodularMulCLM uPhase hu_c hu_n (qpftLIE μ (hmod₂.toLp f_mod)),
      coeFn_qpftLIE_of_integrable μ hmod₁ hmod₂] with ξ h1 h2 h3
    rw [h1, h2, h3]
    exact qpftFun_translate μ φ τ ξ
  rw [hop]
  exact coeFn_unimodularMulCLM uPhase hu_c hu_n _

/-- Spatial reflection covariance of the unitary `L²` QPFT operator. -/
theorem qpftLIE_neg_arg (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    qpftLIE μ (Gabor.reflectLp f) = Gabor.reflectLp (qpftLIE μ.reflectParam f) := by
  refine lp2_eq_of_schwartz_integrable
    ((qpftLIE μ).continuous.comp Gabor.reflectLp.continuous)
    (Gabor.reflectLp.continuous.comp (qpftLIE μ.reflectParam).continuous)
    (fun φ hφ₂ ↦ ?_) f
  dsimp only [Function.comp_apply]
  let f_neg : ℝ → ℂ := fun t ↦ φ (-t)
  have hneg₁ : Integrable f_neg volume := φ.integrable.comp_neg
  have hneg₂ : MemLp f_neg 2 volume :=
    hφ₂.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hneg_lp : Gabor.reflectLp (hφ₂.toLp (φ : ℝ → ℂ)) = hneg₂.toLp f_neg := by
    apply Lp.ext
    filter_upwards [Gabor.coeFn_reflectLp_toLp hφ₂, hneg₂.coeFn_toLp] with t h1 h2
    rw [h1, Gabor.reflectFun_apply, h2]
  rw [hneg_lp]
  apply Lp.ext
  filter_upwards [coeFn_qpftLIE_of_integrable μ hneg₁ hneg₂,
    Gabor.coeFn_reflectLp (qpftLIE μ.reflectParam (hφ₂.toLp (φ : ℝ → ℂ))),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_qpftLIE_of_integrable μ.reflectParam φ.integrable hφ₂)] with ξ h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, Gabor.reflectFun_apply, h3]
  exact qpftFun_neg_arg μ φ ξ

/-- Frequency modulation covariance of the unitary `L²` QPFT operator. -/
theorem qpftLIE_modulate (μ : QPFTParam) (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(qpftLIE μ (Gabor.Euclidean.modulateLp (α / (2 * Real.pi)) f)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (-Complex.I *
          (((μ.c * α ^ 2 + 2 * μ.c * α * μ.b * ξ + μ.e * α * μ.b) / μ.b ^ 2 : ℝ) : ℂ)) *
        (⇑(Gabor.Euclidean.translateLp (-α / μ.b) (qpftLIE μ f)) : ℝ → ℂ) ξ := by
  let uPhase : ℝ → ℂ := fun ξ ↦ Complex.exp (-Complex.I *
    (((μ.c * α ^ 2 + 2 * μ.c * α * μ.b * ξ + μ.e * α * μ.b) / μ.b ^ 2 : ℝ) : ℂ))
  have hu_c : Continuous uPhase := by unfold uPhase; fun_prop
  have hu_n : ∀ ξ, ‖uPhase ξ‖ = 1 := fun _ ↦ norm_exp_neg_I_ofReal _
  have hop : qpftLIE μ (Gabor.Euclidean.modulateLp (α / (2 * Real.pi)) f) =
      unimodularMulCLM uPhase hu_c hu_n (Gabor.Euclidean.translateLp (-α / μ.b) (qpftLIE μ f)) := by
    refine lp2_eq_of_schwartz_integrable
      ((qpftLIE μ).continuous.comp (Gabor.Euclidean.modulateLp (α / (2 * Real.pi))).continuous)
      ((unimodularMulCLM uPhase hu_c hu_n).continuous.comp
        ((Gabor.Euclidean.translateLp (-α / μ.b)).continuous.comp (qpftLIE μ).continuous))
      (fun φ hφ₂ ↦ ?_) f
    dsimp only [Function.comp_apply]
    let uIn : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * ((α * t : ℝ) : ℂ))
    have huIn_c : Continuous uIn := by unfold uIn; fun_prop
    have huIn_n : ∀ t, ‖uIn t‖ = 1 := fun _ ↦ norm_exp_I_ofReal _
    let f_mod : ℝ → ℂ := fun t ↦ uIn t * φ t
    have hmod₁ : Integrable f_mod volume := integrable_mul_unimodular huIn_c huIn_n φ.integrable
    have hmod₂ : MemLp f_mod 2 volume := memLp_mul_unimodular huIn_c huIn_n hφ₂
    have hmod_lp : Gabor.Euclidean.modulateLp (α / (2 * Real.pi)) (hφ₂.toLp (φ : ℝ → ℂ)) =
        hmod₂.toLp f_mod := by
      apply Lp.ext
      filter_upwards [Gabor.Euclidean.coeFn_modulateLp (α / (2 * Real.pi)) (hφ₂.toLp (φ : ℝ → ℂ)),
        hφ₂.coeFn_toLp, hmod₂.coeFn_toLp] with t h1 h2 h3
      rw [h1, Gabor.Euclidean.modulateFun_apply, h2, h3]
      dsimp only [f_mod, uIn]; congr 2; rw [RCLike.inner_apply, conj_trivial]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [hpi]
    rw [hmod_lp]
    apply Lp.ext
    have hqmp :=
      (measurePreserving_sub_right (volume : Measure ℝ) (-α / μ.b)).quasiMeasurePreserving
    filter_upwards [coeFn_qpftLIE_of_integrable μ hmod₁ hmod₂,
      coeFn_unimodularMulCLM uPhase hu_c hu_n
        (Gabor.Euclidean.translateLp (-α / μ.b) (qpftLIE μ (hφ₂.toLp (φ : ℝ → ℂ)))),
      Gabor.Euclidean.coeFn_translateLp (-α / μ.b) (qpftLIE μ (hφ₂.toLp (φ : ℝ → ℂ))),
      hqmp.ae_eq_comp (coeFn_qpftLIE_of_integrable μ φ.integrable hφ₂)] with ξ h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4
    rw [h1, h2, h3, Gabor.Euclidean.translateFun_apply, h4,
      show ξ - -α / μ.b = ξ + α / μ.b by ring]
    exact qpftFun_modulate μ φ α ξ
  rw [hop]
  exact coeFn_unimodularMulCLM uPhase hu_c hu_n _

/-- Complex conjugation covariance of the unitary `L²` QPFT operator:
`qpftLIE μ (star f) = star (qpftLIE μ.neg f)`. -/
theorem qpftLIE_star (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    qpftLIE μ (star f) = star (qpftLIE μ.neg f) := by
  refine lp2_eq_of_schwartz_integrable
    ((qpftLIE μ).continuous.comp continuous_star)
    (continuous_star.comp (qpftLIE μ.neg).continuous)
    (fun φ hφ₂ ↦ ?_) f
  dsimp only [Function.comp_apply]
  let f_conj : ℝ → ℂ := fun t ↦ star (φ t)
  have hconj₁ : Integrable f_conj volume :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp φ.integrable).congr (.of_forall fun _ ↦ rfl)
  have hconj₂ : MemLp f_conj 2 volume := by
    refine hφ₂.mono hφ₂.aestronglyMeasurable.star (.of_forall fun t ↦ ?_)
    dsimp only [f_conj]; rw [norm_star]
  have hstar_lp : star (hφ₂.toLp (φ : ℝ → ℂ)) = hconj₂.toLp f_conj := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (hφ₂.toLp (φ : ℝ → ℂ)), hφ₂.coeFn_toLp,
      hconj₂.coeFn_toLp] with t h1 h2 h3
    rw [h1, Pi.star_apply, h2, h3]
  rw [hstar_lp]
  apply Lp.ext
  filter_upwards [coeFn_qpftLIE_of_integrable μ hconj₁ hconj₂,
    Lp.coeFn_star (qpftLIE μ.neg (hφ₂.toLp (φ : ℝ → ℂ))),
    coeFn_qpftLIE_of_integrable μ.neg φ.integrable hφ₂] with ξ h1 h2 h3
  rw [h1, h2, Pi.star_apply, h3]
  exact qpftFun_star μ φ ξ

end

end Papers.arxiv_2202_12942
