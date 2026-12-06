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

public import Papers.arxiv_2202_12942.ClassicalTransforms
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Quadratic-Phase Fourier Transform, Inversion, Parseval, and Plancherel

This module formalizes the unitary $L^2(\mathbb{R})$ operator, pointwise integral evaluation,
inversion theorem, Parseval relation, and Plancherel energy identity for the quadratic-phase Fourier
transform (QPFT) in Subsection 2.5 of `main.tex`
(`arXiv:2202.12942v1`), *"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid
Dar, Didar Urynbassarova, and Altyn Urynbassarova, under standard Lean axioms.

## Main declarations

* Benchmark specialization and unitary $L^2(\mathbb{R})$ operator: `qpftFun_fourier`, `qpftLIE`,
  `coeFn_qpftLIE_of_integrable`, `memLp_qpftFun_two`, `eLpNorm_qpftFun_two`.
* QPFT inversion: `qpftLIE_symm_qpftLIE`, `qpftLIE_qpftLIE_symm`,
  `coeFn_qpftLIE_symm_of_integrable`, `qpftInvFun_qpftFun_of_integrable`, `qpftInvFun_qpftFun`.
* Parseval and Plancherel identities: `inner_qpftLIE`, `norm_qpftLIE`, `integral_norm_sq_qpftLIE`,
  `integral_inner_qpftFun`, `integral_norm_sq_qpftFun`.

## Source correspondence

Corresponds to the first half of Subsection 2.5 (`\label{sec 2}`) of
`main.tex` (`arXiv:2202.12942v1`):

* `\label{qpft}` (`\eqref{eqnqpft}`, `\eqref{eqnker}`): `qpftFun_fourier`, `qpftLIE`,
  `coeFn_qpftLIE_of_integrable`, `memLp_qpftFun_two`, `eLpNorm_qpftFun_two`.
* `\label{thinvqpft}` (`\eqref{eqninvqpft}`): `qpftLIE_symm_qpftLIE`, `qpftLIE_qpftLIE_symm`,
  `coeFn_qpftLIE_symm_of_integrable`, `qpftInvFun_qpftFun_of_integrable`, `qpftInvFun_qpftFun`.
* Parseval and Plancherel identities (`main.tex:200–207`): `inner_qpftLIE`, `norm_qpftLIE`,
  `integral_norm_sq_qpftLIE`, `integral_inner_qpftFun`, `integral_norm_sq_qpftFun`.

See `README.md#formalization-notes` for details on Eq. (2.7).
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

private def unimodularLp (u : ℝ → ℂ) (hu_cont : Continuous u) (hu_norm : ∀ x, ‖u x‖ = 1) :
    Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_of_bound hu_cont.aestronglyMeasurable 1 (.of_forall fun x ↦ (hu_norm x).le)).toLp u

private lemma coeFn_unimodularLp (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) :
    (⇑(unimodularLp u hu_cont hu_norm) : ℝ → ℂ) =ᵐ[volume] u :=
  (memLp_top_of_bound hu_cont.aestronglyMeasurable 1 (.of_forall fun x ↦ (hu_norm x).le)).coeFn_toLp

private def unimodularMulLIE (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  let uInv : ℝ → ℂ := fun x ↦ star (u x)
  have huInv_cont : Continuous uInv := continuous_star.comp hu_cont
  have huInv_norm : ∀ x, ‖uInv x‖ = 1 := fun x ↦ by dsimp only [uInv]; rw [norm_star, hu_norm x]
  have hcomp : ∀ (v w : ℝ → ℂ) (hv_c : Continuous v) (hv_n : ∀ x, ‖v x‖ = 1)
      (hw_c : Continuous w) (hw_n : ∀ x, ‖w x‖ = 1) (hvw : ∀ x, v x * w x = 1)
      (f : Lp ℂ 2 (volume : Measure ℝ)),
      Lp.multiplicationOperator (unimodularLp v hv_c hv_n)
        (Lp.multiplicationOperator (unimodularLp w hw_c hw_n) f) = f := by
    intro v w hv_c hv_n hw_c hw_n hvw f
    change (Lp.multiplicationOperator (unimodularLp v hv_c hv_n) ∘L
      Lp.multiplicationOperator (unimodularLp w hw_c hw_n)) f = f
    rw [Lp.multiplicationOperator_comp_multiplicationOperator]
    have hae : (⇑(unimodularLp v hv_c hv_n * unimodularLp w hw_c hw_n) : ℝ → ℂ) =ᵐ[volume]
        fun _ : ℝ ↦ (1 : ℂ) := by
      filter_upwards [Lp.coeFn_mul (unimodularLp v hv_c hv_n) (unimodularLp w hw_c hw_n),
        coeFn_unimodularLp v hv_c hv_n, coeFn_unimodularLp w hw_c hw_n] with x hmul hv hw
      rw [hmul, Pi.mul_apply, hv, hw, hvw x]
    rw [Lp.multiplicationOperator_of_ae_eq_const hae, smul_apply, one_smul]
    rfl
  { toLinearEquiv :=
      { toFun := Lp.multiplicationOperator (unimodularLp u hu_cont hu_norm)
        invFun := Lp.multiplicationOperator (unimodularLp uInv huInv_cont huInv_norm)
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := hcomp uInv u huInv_cont huInv_norm hu_cont hu_norm fun x ↦ by
          dsimp only [uInv]
          rw [mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hu_norm x]
          norm_num
        right_inv := hcomp u uInv hu_cont hu_norm huInv_cont huInv_norm fun x ↦ by
          dsimp only [uInv]
          rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm x]
          norm_num }
    norm_map' := fun f ↦ Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
      ((coeFn_unimodularLp u hu_cont hu_norm).mono fun x hx ↦ by rw [hx, hu_norm x]) f }

private lemma coeFn_unimodularMulLIE (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(unimodularMulLIE u hu_cont hu_norm f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ u x * f x := by
  filter_upwards [Lp.multiplicationOperator_ae (unimodularLp u hu_cont hu_norm) f,
    coeFn_unimodularLp u hu_cont hu_norm] with x h1 h2
  change (⇑(Lp.multiplicationOperator (unimodularLp u hu_cont hu_norm) f) : ℝ → ℂ) x = _
  rw [h1, h2, smul_eq_mul]

private lemma coeFn_unimodularMulLIE_symm (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑((unimodularMulLIE u hu_cont hu_norm).symm f) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ star (u x) * f x := by
  let uInv : ℝ → ℂ := fun x ↦ star (u x)
  have huInv_cont : Continuous uInv := continuous_star.comp hu_cont
  have huInv_norm : ∀ x, ‖uInv x‖ = 1 := fun x ↦ by dsimp only [uInv]; rw [norm_star, hu_norm x]
  filter_upwards [Lp.multiplicationOperator_ae (unimodularLp uInv huInv_cont huInv_norm) f,
    coeFn_unimodularLp uInv huInv_cont huInv_norm] with x h1 h2
  change (⇑(Lp.multiplicationOperator (unimodularLp uInv huInv_cont huInv_norm) f) : ℝ → ℂ) x = _
  rw [h1, h2, smul_eq_mul]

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

private lemma unimodularMulLIE_toLp (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    unimodularMulLIE u hu_cont hu_norm (hf.toLp f) =
      (memLp_mul_unimodular hu_cont hu_norm hf).toLp (fun x ↦ u x * f x) := by
  apply Lp.ext
  filter_upwards [coeFn_unimodularMulLIE u hu_cont hu_norm (hf.toLp f),
    hf.coeFn_toLp, (memLp_mul_unimodular hu_cont hu_norm hf).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]

private lemma unimodularMulLIE_symm_toLp (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    (unimodularMulLIE u hu_cont hu_norm).symm (hf.toLp f) =
      (memLp_mul_unimodular (u := fun x ↦ star (u x)) hu_cont.star
        (fun x ↦ by rw [norm_star, hu_norm x]) hf).toLp
        (fun x ↦ star (u x) * f x) := by
  apply Lp.ext
  filter_upwards [coeFn_unimodularMulLIE_symm u hu_cont hu_norm (hf.toLp f), hf.coeFn_toLp,
    (memLp_mul_unimodular (u := fun x ↦ star (u x)) hu_cont.star
      (fun x ↦ by rw [norm_star, hu_norm x]) hf).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]

/-! ### Benchmark Specialization and Unitary `L²` QPFT Operator -/

/-- Benchmark evaluation: at `QPFTParam.fourier = (0, -1, 0, 0, 0)`, `qpftFun` reduces to
`exp(i π / 4) * paperFourier f ξ`. -/
theorem qpftFun_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    qpftFun QPFTParam.fourier f ξ =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * paperFourier f ξ := by
  rw [qpftFun_def, paperFourier_def]
  have hconst : qpftConst QPFTParam.fourier.b =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) := by
    rw [QPFTParam.fourier_b, qpftConst_eq_mul_lctPhaseFactor (by norm_num),
      MeasureTheory.lctPhaseFactor_of_neg (by norm_num)]
    simp [mul_comm]
  have hint : ∫ t : ℝ, f t * qpftKernel QPFTParam.fourier t ξ =
      qpftConst QPFTParam.fourier.b *
        ∫ t : ℝ, f t * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [qpftKernel_apply]
    simp only [QPFTParam.fourier_a, QPFTParam.fourier_b, QPFTParam.fourier_c,
      QPFTParam.fourier_d, QPFTParam.fourier_e, zero_mul, sq, zero_add, add_zero, neg_one_mul]
    rw [show Complex.I * ((-t * ξ : ℝ) : ℂ) = -Complex.I * (t : ℂ) * (ξ : ℂ) by push_cast; ring]
    ring
  rw [hint, hconst, mul_assoc]

private def qpftInMod (μ : QPFTParam) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ))

private lemma continuous_qpftInMod (μ : QPFTParam) : Continuous (qpftInMod μ) := by
  unfold qpftInMod; fun_prop

private lemma norm_qpftInMod (μ : QPFTParam) (t : ℝ) : ‖qpftInMod μ t‖ = 1 :=
  norm_exp_I_ofReal _

private def qpftOutMod (μ : QPFTParam) (ξ : ℝ) : ℂ :=
  MeasureTheory.lctPhaseFactor μ.b * Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ))

private lemma continuous_qpftOutMod (μ : QPFTParam) : Continuous (qpftOutMod μ) := by
  unfold qpftOutMod; fun_prop

private lemma norm_qpftOutMod (μ : QPFTParam) (ξ : ℝ) : ‖qpftOutMod μ ξ‖ = 1 := by
  rw [qpftOutMod, norm_mul, MeasureTheory.norm_lctPhaseFactor μ.hb, norm_exp_I_ofReal, mul_one]

/-- Unitary `L²(ℝ, ℂ)` quadratic-phase Fourier transform operator `qpftLIE μ`. -/
def qpftLIE (μ : QPFTParam) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((unimodularMulLIE (qpftInMod μ) (continuous_qpftInMod μ) (norm_qpftInMod μ)).trans
    MeasureTheory.angularFourierLIE).trans
    ((MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-μ.b) (neg_ne_zero.mpr μ.hb)).trans
      (unimodularMulLIE (qpftOutMod μ) (continuous_qpftOutMod μ) (norm_qpftOutMod μ)))

private lemma qpftFun_eq_bochnerFourier (μ : QPFTParam) (f : ℝ → ℂ) (ξ : ℝ) :
    qpftFun μ f ξ = qpftOutMod μ ξ *
      ((|-μ.b| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        MeasureTheory.bochnerFourier (fun t ↦ qpftInMod μ t * f t) ((-μ.b) • ξ)) := by
  rw [qpftFun_def, qpftOutMod, MeasureTheory.bochnerFourier_def, Complex.real_smul,
    Complex.real_smul, Module.finrank_self, Nat.cast_one]
  simp_rw [qpftKernel_apply, smul_eq_mul, qpftConst_eq_mul_lctPhaseFactor μ.hb]
  have hcoeff : ((Real.sqrt (|μ.b| / (2 * Real.pi)) : ℝ) : ℂ) * MeasureTheory.lctPhaseFactor μ.b =
      MeasureTheory.lctPhaseFactor μ.b *
        (((|-μ.b| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)) := by
    rw [mul_comm (MeasureTheory.lctPhaseFactor μ.b)]
    congr 1
    have hreal : Real.sqrt (|μ.b| / (2 * Real.pi)) =
        |-μ.b| ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [abs_neg, Real.sqrt_div (abs_nonneg μ.b), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        div_eq_mul_inv, ← Real.rpow_neg Real.two_pi_pos.le]
      congr 2; ring
    exact_mod_cast hreal
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpftInMod, RCLike.inner_apply, conj_trivial]
  have hexp : Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      (Complex.exp (-((-μ.b * ξ * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ))) =
      Complex.exp (Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc f t * (((Real.sqrt (|μ.b| / (2 * Real.pi)) : ℝ) : ℂ) * MeasureTheory.lctPhaseFactor μ.b *
          Complex.exp (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)))
      = (((Real.sqrt (|μ.b| / (2 * Real.pi)) : ℝ) : ℂ) * MeasureTheory.lctPhaseFactor μ.b) *
          (f t * Complex.exp (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hcoeff, ← hexp]; ring

/-- Almost-everywhere agreement of `qpftLIE μ` with the pointwise integral `qpftFun μ` on
`L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`. -/
theorem coeFn_qpftLIE_of_integrable (μ : QPFTParam) {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    (⇑(qpftLIE μ (hf₂.toLp f)) : ℝ → ℂ) =ᵐ[volume] qpftFun μ f := by
  let g : ℝ → ℂ := fun t ↦ qpftInMod μ t * f t
  have hg : Integrable g volume :=
    integrable_mul_unimodular (continuous_qpftInMod μ) (norm_qpftInMod μ) hf
  have hg₂ : MemLp g 2 volume :=
    memLp_mul_unimodular (continuous_qpftInMod μ) (norm_qpftInMod μ) hf₂
  have hc : -μ.b ≠ 0 := neg_ne_zero.mpr μ.hb
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ (-μ.b) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  let F₁ : Lp ℂ 2 (volume : Measure ℝ) := MeasureTheory.angularFourierLIE (hg₂.toLp g)
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) :=
    MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-μ.b) hc F₁
  have hF₁ : (⇑F₁ : ℝ → ℂ) =ᵐ[volume] MeasureTheory.bochnerFourier g := by
    simpa only [F₁, MeasureTheory.angularFourierLIE_eq_bochnerPlancherelEquiv] using
      hg.coeFn_bochnerPlancherelEquiv_toLp hg₂
  have hstep : qpftLIE μ (hf₂.toLp f) =
      unimodularMulLIE (qpftOutMod μ) (continuous_qpftOutMod μ) (norm_qpftOutMod μ) F₂ := by
    have hin := unimodularMulLIE_toLp (qpftInMod μ) (continuous_qpftInMod μ) (norm_qpftInMod μ) hf₂
    change unimodularMulLIE (qpftOutMod μ) (continuous_qpftOutMod μ) (norm_qpftOutMod μ)
      (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-μ.b) hc
        (MeasureTheory.angularFourierLIE
          (unimodularMulLIE (qpftInMod μ) (continuous_qpftInMod μ) (norm_qpftInMod μ)
            (hf₂.toLp f)))) = _
    rw [hin]
  rw [hstep]
  filter_upwards [coeFn_unimodularMulLIE (qpftOutMod μ) (continuous_qpftOutMod μ)
      (norm_qpftOutMod μ) F₂,
    MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-μ.b) hc F₁,
    hqmp.ae_eq_comp hF₁] with ξ h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3, qpftFun_eq_bochnerFourier]

/-- For `f ∈ L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, `qpftFun μ f` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_qpftFun_two (μ : QPFTParam) {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) : MemLp (qpftFun μ f) 2 volume :=
  (Lp.memLp (qpftLIE μ (hf₂.toLp f))).ae_eq (coeFn_qpftLIE_of_integrable μ hf hf₂)

/-- `L²` seminorm preservation `eLpNorm (qpftFun μ f) 2 volume = eLpNorm f 2 volume` on
`L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`. -/
theorem eLpNorm_qpftFun_two (μ : QPFTParam) {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) : eLpNorm (qpftFun μ f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (coeFn_qpftLIE_of_integrable μ hf hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, (qpftLIE μ).norm_map]

/-! ### QPFT Inversion, Parseval, and Plancherel Theorems -/

/-- Left inversion of the unitary `L²` QPFT operator: `(qpftLIE μ).symm (qpftLIE μ f) = f`. -/
theorem qpftLIE_symm_qpftLIE (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (qpftLIE μ).symm (qpftLIE μ f) = f := (qpftLIE μ).symm_apply_apply f

/-- Right inversion of the unitary `L²` QPFT operator: `qpftLIE μ ((qpftLIE μ).symm F) = F`. -/
theorem qpftLIE_qpftLIE_symm (μ : QPFTParam) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    qpftLIE μ ((qpftLIE μ).symm F) = F := (qpftLIE μ).apply_symm_apply F

private lemma qpftInvFun_eq_bochnerFourierInv (μ : QPFTParam) (F : ℝ → ℂ) (t : ℝ) :
    qpftInvFun μ F t = star (qpftInMod μ t) *
      MeasureTheory.bochnerFourierInv
        (fun ω : ℝ ↦ (|(-μ.b)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          (star (qpftOutMod μ ((-μ.b)⁻¹ • ω)) * F ((-μ.b)⁻¹ • ω))) t := by
  have hc : -μ.b ≠ 0 := neg_ne_zero.mpr μ.hb
  rw [qpftInvFun_def, MeasureTheory.bochnerFourierInv_def, Complex.real_smul,
    Module.finrank_self, Nat.cast_one]
  have hcov := Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ Complex.exp ((⟪ω, t⟫_ℝ : ℂ) * Complex.I) •
      ((|(-μ.b)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) •
        (star (qpftOutMod μ ((-μ.b)⁻¹ • ω)) * F ((-μ.b)⁻¹ • ω)))) (-μ.b)
  have hsimp : (fun ξ : ℝ ↦ Complex.exp ((⟪(-μ.b) * ξ, t⟫_ℝ : ℂ) * Complex.I) •
      ((|(-μ.b)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) •
        (star (qpftOutMod μ ((-μ.b)⁻¹ • ((-μ.b) * ξ))) * F ((-μ.b)⁻¹ • ((-μ.b) * ξ))))) =
      fun ξ : ℝ ↦ ((|(-μ.b)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp ((⟪(-μ.b) • ξ, t⟫_ℝ : ℂ) * Complex.I) * (star (qpftOutMod μ ξ) * F ξ)) := by
    ext ξ
    rw [smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hc, Complex.real_smul, smul_eq_mul]
    ring
  rw [hsimp, integral_const_mul] at hcov
  have habs_mul : ((|-μ.b| : ℝ) : ℂ) * ((|(-μ.b)⁻¹| : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hc), Complex.ofReal_one]
  have hcov' : ∫ ω : ℝ, Complex.exp ((⟪ω, t⟫_ℝ : ℂ) * Complex.I) •
      ((|(-μ.b)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) •
        (star (qpftOutMod μ ((-μ.b)⁻¹ • ω)) * F ((-μ.b)⁻¹ • ω))) =
      ((|-μ.b| : ℝ) : ℂ) * (((|(-μ.b)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp ((⟪(-μ.b) • ξ, t⟫_ℝ : ℂ) * Complex.I) *
          (star (qpftOutMod μ ξ) * F ξ)) := by
    have hmul := congrArg (fun z : ℂ ↦ ((|-μ.b| : ℝ) : ℂ) * z) hcov
    rw [Complex.real_smul, ← mul_assoc ((|-μ.b| : ℝ) : ℂ) ((|(-μ.b)⁻¹| : ℝ) : ℂ),
      habs_mul, one_mul] at hmul
    exact hmul.symm
  rw [hcov', ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [star_qpftKernel, qpftInMod, qpftOutMod, star_exp_I_ofReal, star_mul', star_exp_I_ofReal,
    qpftConst_eq_mul_lctPhaseFactor (neg_ne_zero.mpr μ.hb), abs_neg, RCLike.inner_apply,
    conj_trivial, smul_eq_mul]
  have hlct : star (MeasureTheory.lctPhaseFactor μ.b) = MeasureTheory.lctPhaseFactor (-μ.b) := by
    rw [MeasureTheory.lctPhaseFactor_eq_exp_sign μ.hb,
      MeasureTheory.lctPhaseFactor_eq_exp_sign (neg_ne_zero.mpr μ.hb), Real.sign_neg,
      Complex.star_def, ← Complex.exp_conj]
    congr 1; simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hexp : Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
      (Complex.exp ((t * (-μ.b * ξ) : ℝ) * Complex.I) *
        Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ))) =
      Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcoeff' : (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ((|-μ.b| : ℝ) : ℂ) * ((|(-μ.b)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) =
      ((Real.sqrt (|μ.b| / (2 * Real.pi)) : ℝ) : ℂ) := by
    have hb_pos : 0 < |μ.b| := abs_pos.mpr μ.hb
    have hreal : (2 * Real.pi) ^ (-(1 : ℝ) / 2) * |-μ.b| * |(-μ.b)⁻¹| ^ ((1 : ℝ) / 2) =
        Real.sqrt (|μ.b| / (2 * Real.pi)) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg Real.two_pi_pos.le,
        abs_inv, abs_neg, Real.inv_rpow hb_pos.le, ← Real.rpow_neg hb_pos.le,
        mul_assoc (((2 * Real.pi) ^ _)⁻¹), ← Real.rpow_one_add' hb_pos.le (by norm_num),
        show (1 : ℝ) + -((1 : ℝ) / 2) = (1 : ℝ) / 2 by norm_num,
        Real.sqrt_div hb_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      ring
    exact_mod_cast hreal
  rw [hlct, abs_neg] at *
  calc F ξ * (((Real.sqrt (|μ.b| / (2 * Real.pi)) : ℝ) : ℂ) *
          MeasureTheory.lctPhaseFactor (-μ.b) *
          Complex.exp (-Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)))
      = ((Real.sqrt (|μ.b| / (2 * Real.pi)) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
            (Complex.exp ((t * (-μ.b * ξ) : ℝ) * Complex.I) *
              (Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
                MeasureTheory.lctPhaseFactor (-μ.b) * F ξ))) := by rw [← hexp]; ring
    _ = _ := by rw [← hcoeff']; ring

/-- Almost-everywhere agreement of `(qpftLIE μ).symm` with `qpftInvFun μ` on
`L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`. -/
theorem coeFn_qpftLIE_symm_of_integrable (μ : QPFTParam) {F : ℝ → ℂ} (hF : Integrable F volume)
    (hF₂ : MemLp F 2 volume) :
    (⇑((qpftLIE μ).symm (hF₂.toLp F)) : ℝ → ℂ) =ᵐ[volume] qpftInvFun μ F := by
  have hc : -μ.b ≠ 0 := neg_ne_zero.mpr μ.hb
  have hcinv : (-μ.b)⁻¹ ≠ 0 := inv_ne_zero hc
  let u₂Star : ℝ → ℂ := fun ξ ↦ star (qpftOutMod μ ξ)
  have hu₂_c : Continuous u₂Star := (continuous_qpftOutMod μ).star
  have hu₂_n : ∀ ξ, ‖u₂Star ξ‖ = 1 := fun ξ ↦ by
    dsimp only [u₂Star]; rw [norm_star, norm_qpftOutMod μ ξ]
  let G₁ : ℝ → ℂ := fun ξ ↦ u₂Star ξ * F ξ
  have hG₁ : Integrable G₁ volume := integrable_mul_unimodular hu₂_c hu₂_n hF
  have hG₁₂ : MemLp G₁ 2 volume := memLp_mul_unimodular hu₂_c hu₂_n hF₂
  let G₂ : ℝ → ℂ := fun ω ↦ (|(-μ.b)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • G₁ ((-μ.b)⁻¹ • ω)
  have hG₂ : Integrable G₂ volume := by
    simpa only [G₂, smul_eq_mul, Complex.real_smul] using
      (hG₁.comp_mul_left' hcinv).const_mul
        (((|(-μ.b)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ))
  have hG₂₂ : MemLp G₂ 2 volume := hG₁₂.unitaryDilate hcinv
  let H₁ : Lp ℂ 2 (volume : Measure ℝ) :=
    (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-μ.b) hc).symm (hG₁₂.toLp G₁)
  have hH₁ : H₁ = hG₂₂.toLp G₂ := by
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun ω : ℝ ↦ (-μ.b)⁻¹ • ω) volume volume :=
      Measure.quasiMeasurePreserving_smul volume hcinv
    have h1 := MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv (-μ.b)⁻¹ hcinv (hG₁₂.toLp G₁)
    rw [← MeasureTheory.Lp.dilateLinearIsometryEquiv_symm (-μ.b) hc] at h1
    filter_upwards [h1, hqmp.ae_eq_comp hG₁₂.coeFn_toLp, hG₂₂.coeFn_toLp] with ω hω1 hω2 hω3
    dsimp only [Function.comp_apply] at hω2
    rw [hω1, hω2, hω3]
  let H₂ : Lp ℂ 2 (volume : Measure ℝ) := MeasureTheory.angularFourierLIE.symm H₁
  have hH₂ : (⇑H₂ : ℝ → ℂ) =ᵐ[volume] MeasureTheory.bochnerFourierInv G₂ := by
    have hang : MeasureTheory.angularFourierLIE.symm =
        (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm := by
      rw [MeasureTheory.angularFourierLIE_eq_bochnerPlancherelEquiv]
    rw [show H₂ = (MeasureTheory.Lp.bochnerPlancherelEquiv ℝ ℂ).symm (hG₂₂.toLp G₂) by
      simp only [H₂, hang, hH₁]]
    exact hG₂.coeFn_bochnerPlancherelEquiv_symm_toLp hG₂₂
  have hstep : (qpftLIE μ).symm (hF₂.toLp F) =
      (unimodularMulLIE (qpftInMod μ) (continuous_qpftInMod μ) (norm_qpftInMod μ)).symm H₂ := by
    have hsym := unimodularMulLIE_symm_toLp (qpftOutMod μ) (continuous_qpftOutMod μ)
      (norm_qpftOutMod μ) hF₂
    change (unimodularMulLIE (qpftInMod μ) (continuous_qpftInMod μ) (norm_qpftInMod μ)).symm
      (MeasureTheory.angularFourierLIE.symm
        ((MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ (-μ.b) hc).symm
          ((unimodularMulLIE (qpftOutMod μ) (continuous_qpftOutMod μ) (norm_qpftOutMod μ)).symm
            (hF₂.toLp F)))) = _
    rw [hsym]
  rw [hstep]
  filter_upwards [coeFn_unimodularMulLIE_symm (qpftInMod μ) (continuous_qpftInMod μ)
      (norm_qpftInMod μ) H₂, hH₂] with t h1 h2
  rw [h1, h2, qpftInvFun_eq_bochnerFourierInv]

/-- Representation of `qpftFun μ f ξ` via Mathlib's cycle-frequency Fourier transform `𝓕`. -/
theorem qpftFun_eq_fourier (μ : QPFTParam) (f : ℝ → ℂ) (ξ : ℝ) :
    qpftFun μ f ξ =
      qpftConst μ.b * Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
        (𝓕 (fun t ↦
          Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t))
          (-μ.b * ξ / (2 * Real.pi)) := by
  rw [qpftFun_def, Real.fourier_eq', mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpftKernel_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hexp : Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      Complex.exp (((-2 * Real.pi * ((-μ.b * ξ / (2 * Real.pi)) * t) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp [hpi]; ring
  calc f t * (qpftConst μ.b * Complex.exp (Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)))
      = qpftConst μ.b * f t * Complex.exp (Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by ring
    _ = _ := by rw [← hexp]; ring

/-- Pointwise QPFT inversion at continuity points for `f ∈ L¹(ℝ, ℂ)` with `qpftFun μ f ∈ L¹(ℝ, ℂ)`.
-/
theorem qpftInvFun_qpftFun_of_integrable (μ : QPFTParam) {f : ℝ → ℂ} (hf : Integrable f volume)
    (hQf : Integrable (qpftFun μ f) volume) {t : ℝ} (ht : ContinuousAt f t) :
    qpftInvFun μ (qpftFun μ f) t = f t := by
  let g : ℝ → ℂ := fun s ↦ qpftInMod μ s * f s
  have hg : Integrable g volume :=
    integrable_mul_unimodular (continuous_qpftInMod μ) (norm_qpftInMod μ) hf
  let ψ : ℝ → ℝ := fun ω ↦ μ.c * (-2 * Real.pi * ω / μ.b) ^ 2 + μ.e * (-2 * Real.pi * ω / μ.b)
  have hF_eq : ∀ ω : ℝ, 𝓕 g ω = (qpftConst μ.b)⁻¹ * Complex.exp (-Complex.I * (ψ ω : ℂ)) *
      qpftFun μ f (-2 * Real.pi * ω / μ.b) := by
    intro ω
    have harg : -μ.b * (-2 * Real.pi * ω / μ.b) / (2 * Real.pi) = ω := by
      field_simp [μ.hb, Real.two_pi_pos.ne']
    have hq := qpftFun_eq_fourier μ f (-2 * Real.pi * ω / μ.b)
    rw [harg] at hq
    have hq' : qpftFun μ f (-2 * Real.pi * ω / μ.b) =
        qpftConst μ.b * Complex.exp (Complex.I * (ψ ω : ℂ)) * 𝓕 g ω := hq
    rw [hq']
    have hcb : (qpftConst μ.b)⁻¹ * qpftConst μ.b = 1 := inv_mul_cancel₀ (qpftConst_ne_zero μ.hb)
    have hexp : Complex.exp (-Complex.I * (ψ ω : ℂ)) * Complex.exp (Complex.I * (ψ ω : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (ψ ω : ℂ) + Complex.I * (ψ ω : ℂ) = 0 by ring,
        Complex.exp_zero]
    calc 𝓕 g ω
        = ((qpftConst μ.b)⁻¹ * qpftConst μ.b) *
            (Complex.exp (-Complex.I * (ψ ω : ℂ)) * Complex.exp (Complex.I * (ψ ω : ℂ))) *
            𝓕 g ω := by rw [hcb, hexp, one_mul, one_mul]
      _ = (qpftConst μ.b)⁻¹ * Complex.exp (-Complex.I * (ψ ω : ℂ)) *
            (qpftConst μ.b * Complex.exp (Complex.I * (ψ ω : ℂ)) * 𝓕 g ω) := by ring
  have hFg : Integrable (𝓕 g) volume := by
    have hc : (-2 * Real.pi) / μ.b ≠ 0 := div_ne_zero (by linarith [Real.two_pi_pos]) μ.hb
    have hcomp : Integrable (fun ω : ℝ ↦ qpftFun μ f (-2 * Real.pi * ω / μ.b)) volume := by
      refine (hQf.comp_mul_left' hc).congr (.of_forall fun ω ↦ ?_)
      dsimp only; congr 1; ring
    let uPre : ℝ → ℂ := fun ω ↦ (qpftConst μ.b)⁻¹ * Complex.exp (-Complex.I * (ψ ω : ℂ))
    have huPre_c : Continuous uPre := by unfold uPre ψ; fun_prop
    refine ((hcomp.norm.const_mul ‖(qpftConst μ.b)⁻¹‖).mono'
      (huPre_c.aestronglyMeasurable.mul hcomp.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)).congr
      (.of_forall fun ω ↦ (hF_eq ω).symm)
    change ‖uPre ω * qpftFun μ f (-2 * Real.pi * ω / μ.b)‖ ≤ _
    dsimp only [uPre]
    rw [norm_mul, norm_mul, norm_exp_neg_I_ofReal _, mul_one]
  have hinv := hg.fourierInv_fourier_eq hFg ((continuous_qpftInMod μ).continuousAt.mul ht)
  have hcov := Measure.integral_comp_mul_left
    (fun ω : ℝ ↦ Complex.exp (↑(2 * Real.pi * (ω * t)) * Complex.I) * 𝓕 g ω)
    (-μ.b / (2 * Real.pi))
  have hfour_inv : 𝓕⁻ (𝓕 g) t =
      ((|-μ.b / (2 * Real.pi)| : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * ((-μ.b / (2 * Real.pi) * ξ) * t)) * Complex.I) *
          𝓕 g (-μ.b / (2 * Real.pi) * ξ) := by
    rw [Real.fourierInv_eq']
    have heq : (∫ v : ℝ, Complex.exp (↑(2 * Real.pi * ⟪v, t⟫_ℝ) * Complex.I) • 𝓕 g v) =
        ∫ ω : ℝ, Complex.exp (↑(2 * Real.pi * (ω * t)) * Complex.I) * 𝓕 g ω := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm t ω]
    rw [heq]
    have hmul := congrArg (fun z : ℂ ↦ ((|-μ.b / (2 * Real.pi)| : ℝ) : ℂ) * z) hcov
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne')),
      Complex.ofReal_one, one_mul] at hmul
    exact hmul.symm
  rw [hfour_inv] at hinv
  have hmul := congrArg (fun z : ℂ ↦ star (qpftInMod μ t) * z) hinv
  have hrhs : star (qpftInMod μ t) * g t = f t := by
    dsimp only [g, qpftInMod]
    rw [star_exp_I_ofReal, ← mul_assoc, ← Complex.exp_add,
      show -Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ) +
        Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ) = 0 by ring, Complex.exp_zero, one_mul]
  rw [hrhs] at hmul
  rw [← hmul, qpftInvFun_def, ← mul_assoc, ← integral_const_mul]
  symm
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have harg2 : -2 * Real.pi * (-μ.b / (2 * Real.pi) * ξ) / μ.b = ξ := by
    field_simp [μ.hb, Real.two_pi_pos.ne']
  rw [hF_eq, harg2]
  have hconst_star : ((|-μ.b / (2 * Real.pi)| : ℝ) : ℂ) * (qpftConst μ.b)⁻¹ =
      star (qpftConst μ.b) := by
    have habs : |-μ.b / (2 * Real.pi)| = |μ.b| / (2 * Real.pi) := by
      rw [abs_div, abs_neg, abs_of_pos Real.two_pi_pos]
    rw [habs, ← qpftConst_mul_star μ.b, mul_comm (qpftConst μ.b), mul_assoc (star (qpftConst μ.b)),
      mul_inv_cancel₀ (qpftConst_ne_zero μ.hb), mul_one]
  have hψξ : ψ (-μ.b / (2 * Real.pi) * ξ) = μ.c * ξ ^ 2 + μ.e * ξ := by
    dsimp only [ψ]; rw [harg2]
  rw [hψξ, star_qpftKernel, ← star_qpftConst μ.b]
  have hexp2 : Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
      (Complex.exp (↑(2 * Real.pi * (-μ.b / (2 * Real.pi) * ξ * t)) * Complex.I) *
        Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ))) =
      Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]; ring
  have hstar_in : star (qpftInMod μ t) =
      Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) := star_exp_I_ofReal _
  calc star (qpftInMod μ t) * ((|-μ.b / (2 * Real.pi)| : ℝ) : ℂ) *
        (Complex.exp (↑(2 * Real.pi * (-μ.b / (2 * Real.pi) * ξ * t)) * Complex.I) *
          ((qpftConst μ.b)⁻¹ *
            Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
            qpftFun μ f ξ))
      = (((|-μ.b / (2 * Real.pi)| : ℝ) : ℂ) * (qpftConst μ.b)⁻¹) *
          (Complex.exp (-Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) *
            (Complex.exp (↑(2 * Real.pi * (-μ.b / (2 * Real.pi) * ξ * t)) * Complex.I) *
              Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)))) *
          qpftFun μ f ξ := by rw [hstar_in]; ring
    _ = _ := by rw [hconst_star, hexp2]; ring

private lemma hasTemperateGrowth_qpftInMod (μ : QPFTParam) :
    (qpftInMod μ).HasTemperateGrowth := by
  have hx : (fun t : ℝ ↦ t).HasTemperateGrowth := Function.HasTemperateGrowth.id
  have hp : (fun t : ℝ ↦ μ.a * t ^ 2 + μ.d * t).HasTemperateGrowth := by
    have heq : (fun t : ℝ ↦ μ.a * (t * t) + μ.d * t) = fun t : ℝ ↦ μ.a * t ^ 2 + μ.d * t := by
      ext t; ring
    rw [← heq]
    exact ((Function.HasTemperateGrowth.const μ.a).mul (hx.mul hx)).add
      ((Function.HasTemperateGrowth.const μ.d).mul hx)
  have hexp : (fun t : ℝ ↦ Complex.exp (((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ) * Complex.I)) =
      qpftInMod μ := by ext t; simp [qpftInMod, mul_comm]
  rw [← hexp]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hp

/-- Pointwise QPFT inversion on Schwartz space: `qpftInvFun μ (qpftFun μ f) t = f t`. -/
theorem qpftInvFun_qpftFun (μ : QPFTParam) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    qpftInvFun μ (qpftFun μ f) t = f t := by
  let gSch : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (qpftInMod μ) f
  let FSch : 𝓢(ℝ, ℂ) := MeasureTheory.angularFourierCLM gSch
  have hg_coe : (fun s : ℝ ↦ qpftInMod μ s * f s) = (gSch : ℝ → ℂ) := by
    ext s
    simp [gSch, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_qpftInMod μ), smul_eq_mul]
  have hQf_int : Integrable (qpftFun μ f) volume := by
    have hQf_eq : qpftFun μ f = fun ξ : ℝ ↦
        qpftOutMod μ ξ * ((|-μ.b| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
          (FSch : ℝ → ℂ) ((-μ.b) • ξ)) := by
      ext ξ; rw [qpftFun_eq_bochnerFourier, hg_coe]
      congr 2; rw [← paperFourier_eq_bochnerFourier, paperFourier_eq_angularFourierCLM]
    rw [hQf_eq]
    have hscaled : Integrable (fun ξ : ℝ ↦
        (|-μ.b| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) • (FSch : ℝ → ℂ) ((-μ.b) • ξ)) volume := by
      simpa only [Complex.real_smul] using (FSch.integrable.comp_smul
        (neg_ne_zero.mpr μ.hb)).const_mul (((|-μ.b| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) : ℂ))
    exact integrable_mul_unimodular (continuous_qpftOutMod μ) (norm_qpftOutMod μ) hscaled
  exact qpftInvFun_qpftFun_of_integrable μ f.integrable hQf_int f.continuous.continuousAt

/-- Parseval inner-product identity for the unitary `L²` QPFT operator. -/
theorem inner_qpftLIE (μ : QPFTParam) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪qpftLIE μ f, qpftLIE μ g⟫_ℂ = ⟪f, g⟫_ℂ := (qpftLIE μ).inner_map_map f g

/-- Plancherel norm identity for the unitary `L²` QPFT operator. -/
theorem norm_qpftLIE (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖qpftLIE μ f‖ = ‖f‖ := (qpftLIE μ).norm_map f

/-- Plancherel energy conservation in integral form for `qpftLIE μ`. -/
theorem integral_norm_sq_qpftLIE (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ ξ : ℝ, ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2 = ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 := by
  have hnorm_sq : ∀ u : Lp ℂ 2 (volume : Measure ℝ), ‖u‖ ^ 2 = ∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2 := by
    intro u
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner u u)]
    exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  rw [← hnorm_sq (qpftLIE μ f), ← hnorm_sq f, norm_qpftLIE]

/-- Parseval inner-product identity for `qpftFun μ` on `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`. -/
theorem integral_inner_qpftFun (μ : QPFTParam) {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ ξ : ℝ, ⟪qpftFun μ f ξ, qpftFun μ g ξ⟫_ℂ = ∫ t : ℝ, ⟪f t, g t⟫_ℂ := by
  have hinner : ⟪qpftLIE μ (hf₂.toLp f), qpftLIE μ (hg₂.toLp g)⟫_ℂ =
      ⟪hf₂.toLp f, hg₂.toLp g⟫_ℂ := inner_qpftLIE μ _ _
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : ∫ ξ : ℝ, ⟪(qpftLIE μ (hf₂.toLp f) : ℝ → ℂ) ξ,
        (qpftLIE μ (hg₂.toLp g) : ℝ → ℂ) ξ⟫_ℂ =
      ∫ ξ : ℝ, ⟪qpftFun μ f ξ, qpftFun μ g ξ⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_qpftLIE_of_integrable μ hf hf₂,
      coeFn_qpftLIE_of_integrable μ hg hg₂] with ξ hξ1 hξ2
    rw [hξ1, hξ2]
  have hR : ∫ t : ℝ, ⟪(hf₂.toLp f : ℝ → ℂ) t, (hg₂.toLp g : ℝ → ℂ) t⟫_ℂ =
      ∫ t : ℝ, ⟪f t, g t⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2]
  rw [← hL, ← hR]
  exact hinner

/-- Plancherel energy identity for `qpftFun μ` on `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`. -/
theorem integral_norm_sq_qpftFun (μ : QPFTParam) {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    ∫ ξ : ℝ, ‖qpftFun μ f ξ‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have h := integral_norm_sq_qpftLIE μ (hf₂.toLp f)
  have hL : ∫ ξ : ℝ, ‖(qpftLIE μ (hf₂.toLp f) : ℝ → ℂ) ξ‖ ^ 2 = ∫ ξ : ℝ, ‖qpftFun μ f ξ‖ ^ 2 :=
    integral_congr_ae ((coeFn_qpftLIE_of_integrable μ hf hf₂).mono fun ξ hξ ↦ by
      dsimp only; rw [hξ])
  have hR : ∫ t : ℝ, ‖(hf₂.toLp f : ℝ → ℂ) t‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  rwa [hL, hR] at h

end

end Papers.arxiv_2202_12942
