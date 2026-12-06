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

/-!
# Quadratic-Phase Wave Packet Transform, Specializations, and WFT Bridge

This module formalizes the core Section 3 definitions, parameter specializations, and windowed
Fourier / STFT bridge of the quadratic-phase wave packet transform (QP-WPT) in
`main.tex` (`arXiv:2202.12942v1`), *"Quadratic phase wave packet
transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, and Altyn Urynbassarova,
under standard Lean axioms.

## Main declarations

* Atom decomposition and $L^2(\mathbb{R})$ atoms: `qpwptAtom_eq_star_qpftKernel_mul_qpwFun`,
  `qpwptFun_eq_integral_qpwptAtom`, `eLpNorm_qpwptAtom`, `eLpNorm_qpwptAtom_two`,
  `memLp_qpwptAtom`, `qpwptAtomLp`, `coeFn_qpwptAtomLp`, `norm_qpwptAtomLp`.
* Hilbert-space QP-WPT: `qpwpt`, `qpwpt_def`, `qpwpt_apply`, `qpwpt_eq_integral`,
  `qpwpt_eq_integral_qpwFun`, `qpwpt_toLp_eq_qpwptFun`.
* Specializations (`main.tex:258–283`): `qpwptFun_lct`, `qpwptFun_frft`, `qpwptFun_fresnel`,
  `qpwptFun_classicalWPT`, `qpwptFun_classicalWPT_eq_wptFun`.
* Windowed Fourier / STFT bridge and $L^2(\mathbb{R}^2)$ energy identity (`\label{rel wft}`):
  `dilateWaveletLp`, `coeFn_dilateWaveletLp`, `norm_dilateWaveletLp`, `qpwptChirpSignalFun`,
  `qpwptChirpSignalLp`, `coeFn_qpwptChirpSignalLp`, `norm_qpwptChirpSignalLp`,
  `qpwptFun_eq_wftFun`, `qpwpt_eq_wft`, `qpwpt_eq_stft`, `norm_qpwpt_eq_norm_stft`,
  `continuous_qpwpt`, `integrable_norm_qpwpt_sq`, `memLp_qpwpt`, `integral_norm_qpwpt_sq`.

## Source correspondence

Corresponds to Definition 3.1, Remark 3.1, Equation (`\eqref{eqn2 qpwpt}`), and
Proposition 3.1 (`\label{rel wft}`) in Section 3 (`\label{sec 3}`, `main.tex:250–283, 320–344`) of
`main.tex` (`arXiv:2202.12942v1`).

See `README.md#formalization-notes` for details on the `α^{-1/2}` normalization in
Definition 3.1 and the frequency sign `-b ξ` in Proposition 3.1.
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

private lemma star_exp_neg_I_ofReal (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]

/-! ### Atom Decomposition and `L²(ℝ)` Wave Packet Atoms -/

/-- Decomposition of the QP-WPT atom `qpwptAtom μ ψ ξ β α t = star (qpftKernel μ t ξ) *
qpwFun μ ψ β α t`. -/
theorem qpwptAtom_eq_star_qpftKernel_mul_qpwFun (μ : QPFTParam) (ψ : ℝ → ℂ) (ξ β α t : ℝ) :
    qpwptAtom μ ψ ξ β α t = star (qpftKernel μ t ξ) * qpwFun μ ψ β α t := by
  rw [qpwptAtom_apply, qpftKernel_apply, qpwFun_apply, star_mul', star_exp_I_ofReal]
  have hexp : Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ +
          (μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β)) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-- Pointwise inner-product representation: `qpwptFun μ ψ f ξ β α` equals
`∫ t, f t * star (qpwptAtom μ ψ ξ β α t)`. -/
theorem qpwptFun_eq_integral_qpwptAtom (μ : QPFTParam) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun μ ψ f ξ β α = ∫ t : ℝ, f t * star (qpwptAtom μ ψ ξ β α t) := by
  rw [qpwptFun_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpwptAtom_eq_star_qpftKernel_mul_qpwFun, star_mul', star_star]
  ring

/-- `L^p` norm scaling of `qpwptAtom μ ψ ξ β α` for `α > 0` and `p ≥ 1`. -/
theorem eLpNorm_qpwptAtom (μ : QPFTParam) (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (ξ β : ℝ) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (qpwptAtom μ ψ ξ β α) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (Real.sqrt (|μ.b| / (2 * Real.pi)) * α ^ (1 / p - 1 / 2)) *
        eLpNorm ψ (ENNReal.ofReal p) volume := by
  have hfun : qpwptAtom μ ψ ξ β α = fun t : ℝ ↦ star (qpftConst μ.b) *
      (Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
        qpwFun μ ψ β α t) := by
    ext t
    rw [qpwptAtom_eq_star_qpftKernel_mul_qpwFun, qpftKernel_apply, star_mul', star_exp_I_ofReal]
    ring
  rw [hfun]
  have hunit : eLpNorm (fun t : ℝ ↦ Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
        qpwFun μ ψ β α t) (ENNReal.ofReal p) volume =
      eLpNorm (qpwFun μ ψ β α) (ENNReal.ofReal p) volume := by
    by_cases hmeas : AEStronglyMeasurable (qpwFun μ ψ β α) volume
    · refine eLpNorm_congr_norm_ae ((by fun_prop : Continuous _).aestronglyMeasurable.mul hmeas)
        hmeas (.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_exp_neg_I_ofReal, one_mul]
    · have hmeas' : ¬ AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
          qpwFun μ ψ β α t) volume := by
        intro h
        apply hmeas
        have hrec : qpwFun μ ψ β α = fun t : ℝ ↦ Complex.exp (Complex.I *
            ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I *
              ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
              qpwFun μ ψ β α t) := by
          ext t
          rw [← mul_assoc, ← Complex.exp_add,
            show Complex.I *
                ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ) +
              -Complex.I *
                ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ) = 0 by
              ring, Complex.exp_zero, one_mul]
        rw [hrec]
        exact (by fun_prop : Continuous _).aestronglyMeasurable.mul h
      rw [eLpNorm_of_not_aestronglyMeasurable hmeas', eLpNorm_of_not_aestronglyMeasurable hmeas]
  have hsmul : (fun t : ℝ ↦ star (qpftConst μ.b) *
      (Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
        qpwFun μ ψ β α t)) =
      star (qpftConst μ.b) • fun t : ℝ ↦ Complex.exp (-Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) *
        qpwFun μ ψ β α t := rfl
  rw [hsmul, eLpNorm_const_smul, hunit, eLpNorm_qpwFun μ ψ hα β hp, ← mul_assoc,
    ← ofReal_norm, norm_star, norm_qpftConst, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- `L²` seminorm of `qpwptAtom μ ψ ξ β α` for `α > 0`. -/
theorem eLpNorm_qpwptAtom_two (μ : QPFTParam) (ψ : ℝ → ℂ) {α : ℝ} (hα : 0 < α) (ξ β : ℝ) :
    eLpNorm (qpwptAtom μ ψ ξ β α) 2 volume =
      ENNReal.ofReal (Real.sqrt (|μ.b| / (2 * Real.pi))) * eLpNorm ψ 2 volume := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, eLpNorm_qpwptAtom μ ψ hα ξ β (by norm_num)]
  norm_num

/-- `L²` membership of `qpwptAtom μ ψ ξ β α` when `ψ ∈ L²(ℝ, ℂ)` and `α > 0`. -/
theorem memLp_qpwptAtom (μ : QPFTParam) {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) : MemLp (qpwptAtom μ ψ ξ β α) 2 volume := by
  rw [memLp_iff, eLpNorm_qpwptAtom_two μ ψ hα ξ β]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ.eLpNorm_lt_top

/-- QP-WPT atom `ψ^μ_{ξ, β, α}` as an element of `Lp ℂ 2 (volume : Measure ℝ)` for `α > 0`. -/
def qpwptAtomLp (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_qpwptAtom μ (Lp.memLp ψ) hα ξ β).toLp (qpwptAtom μ ψ ξ β α)

/-- Definitional unfolding of `qpwptAtomLp`. -/
theorem qpwptAtomLp_def (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) :
    qpwptAtomLp μ ψ hα ξ β =
      (memLp_qpwptAtom μ (Lp.memLp ψ) hα ξ β).toLp (qpwptAtom μ ψ ξ β α) := by rfl

/-- Almost-everywhere evaluation of `qpwptAtomLp μ ψ hα ξ β`. -/
theorem coeFn_qpwptAtomLp (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) : (⇑(qpwptAtomLp μ ψ hα ξ β) : ℝ → ℂ) =ᵐ[volume] qpwptAtom μ ψ ξ β α :=
  (memLp_qpwptAtom μ (Lp.memLp ψ) hα ξ β).coeFn_toLp

/-- `L²` norm of `qpwptAtomLp μ ψ hα ξ β`: `‖qpwptAtomLp μ ψ hα ξ β‖ = √(|μ.b| / (2π)) * ‖ψ‖`. -/
theorem norm_qpwptAtomLp (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) :
    ‖qpwptAtomLp μ ψ hα ξ β‖ = Real.sqrt (|μ.b| / (2 * Real.pi)) * ‖ψ‖ := by
  rw [qpwptAtomLp_def, Lp.norm_toLp, eLpNorm_qpwptAtom_two μ ψ hα ξ β, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Lp.norm_def]

/-! ### Hilbert-Space Quadratic-Phase Wave Packet Transform -/

/-- Hilbert-space quadratic-phase wave packet transform on `Lp ℂ 2 (volume : Measure ℝ)` for
`α > 0`, defined as the inner product `⟪qpwptAtomLp μ ψ hα ξ β, f⟫_ℂ`. -/
def qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) : ℂ :=
  ⟪qpwptAtomLp μ ψ hα ξ β, f⟫_ℂ

/-- Definitional unfolding of `qpwpt`. -/
theorem qpwpt_def (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) : qpwpt μ ψ f hα ξ β = ⟪qpwptAtomLp μ ψ hα ξ β, f⟫_ℂ := by rfl

/-- Pointwise evaluation of `qpwpt`. -/
@[simp, grind =]
theorem qpwpt_apply (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) : qpwpt μ ψ f hα ξ β = ⟪qpwptAtomLp μ ψ hα ξ β, f⟫_ℂ := by rfl

/-- Integral representation of `qpwpt` against `qpwptAtom`. -/
theorem qpwpt_eq_integral (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) :
    qpwpt μ ψ f hα ξ β = ∫ t : ℝ, (f : ℝ → ℂ) t * star (qpwptAtom μ ψ ξ β α t) := by
  rw [qpwpt_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_qpwptAtomLp μ ψ hα ξ β] with t ht
  rw [ht, RCLike.inner_apply, starRingEnd_apply]

/-- Integral representation of `qpwpt` against `qpwFun` and `qpftKernel`. -/
theorem qpwpt_eq_integral_qpwFun (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (ξ β : ℝ) :
    qpwpt μ ψ f hα ξ β =
      ∫ t : ℝ, (f : ℝ → ℂ) t * star (qpwFun μ ψ β α t) * qpftKernel μ t ξ := by
  rw [qpwpt_eq_integral]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpwptAtom_eq_star_qpftKernel_mul_qpwFun, star_mul', star_star]
  ring

/-- Agreement of `qpwpt` on `MemLp.toLp` classes with `qpwptFun` for `α > 0`. -/
theorem qpwpt_toLp_eq_qpwptFun (μ : QPFTParam) {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2 volume)
    (hf : MemLp f 2 volume) {α : ℝ} (hα : 0 < α) (ξ β : ℝ) :
    qpwpt μ (hψ.toLp ψ) (hf.toLp f) hα ξ β = qpwptFun μ ψ f ξ β α := by
  rw [qpwpt_eq_integral_qpwFun, qpwptFun_def]
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ (t - β) / α) volume volume := by
    have h1 := (measurePreserving_sub_right (volume : Measure ℝ) β).quasiMeasurePreserving
    have h2 := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hα.ne')
    have hcomp : (fun t : ℝ ↦ (t - β) / α) = (fun u : ℝ ↦ α⁻¹ • u) ∘ (fun t : ℝ ↦ t - β) := by
      ext t; simp [div_eq_inv_mul]
    rw [hcomp]; exact h2.comp h1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hqmp.ae_eq_comp hψ.coeFn_toLp] with t hft hψt
  dsimp only [Function.comp_apply] at hψt
  rw [hft, qpwFun_apply, qpwFun_apply, dilateWavelet_apply, dilateWavelet_apply, hψt]

/-! ### Parameter Specializations (Remark 3.1, `main.tex:258–283`) -/

/-- Linear canonical wave packet specialization at `QPFTParam.lct a b c hb`. -/
theorem qpwptFun_lct (a b c : ℝ) (hb : b ≠ 0) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun (QPFTParam.lct a b c hb) ψ f ξ β α = ((Real.sqrt α)⁻¹ : ℂ) *
      ∫ t : ℝ, f t * qpftKernel (QPFTParam.lct a b c hb) t ξ * star (ψ ((t - β) / α)) *
        Complex.exp (Complex.I * (((a / (2 * b)) * (t ^ 2 - β ^ 2) : ℝ) : ℂ)) := by
  rw [qpwptFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpwFun_apply, dilateWavelet_apply, QPFTParam.lct_a, QPFTParam.lct_d, zero_mul, add_zero,
    star_mul', star_mul', star_exp_neg_I_ofReal, ← Complex.ofReal_inv, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Fractional wave packet specialization at `QPFTParam.frft θ hsin`. -/
theorem qpwptFun_frft (θ : ℝ) (hsin : Real.sin θ ≠ 0) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun (QPFTParam.frft θ hsin) ψ f ξ β α = ((Real.sqrt α)⁻¹ : ℂ) *
      ∫ t : ℝ, f t * qpftKernel (QPFTParam.frft θ hsin) t ξ * star (ψ ((t - β) / α)) *
        Complex.exp (Complex.I * ((Real.cot θ * (t ^ 2 - β ^ 2) : ℝ) : ℂ)) := by
  rw [qpwptFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpwFun_apply, dilateWavelet_apply, QPFTParam.frft_a, QPFTParam.frft_d, zero_mul, add_zero,
    star_mul', star_mul', star_exp_neg_I_ofReal, ← Complex.ofReal_inv, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Fresnel wave packet specialization at `QPFTParam.fresnel b hb`. -/
theorem qpwptFun_fresnel (b : ℝ) (hb : b ≠ 0) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun (QPFTParam.fresnel b hb) ψ f ξ β α = ((Real.sqrt α)⁻¹ : ℂ) *
      ∫ t : ℝ, f t * qpftKernel (QPFTParam.fresnel b hb) t ξ * star (ψ ((t - β) / α)) *
        Complex.exp (Complex.I * (((t ^ 2 - β ^ 2) + (t - β) : ℝ) : ℂ)) := by
  rw [qpwptFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpwFun_apply, dilateWavelet_apply, QPFTParam.fresnel_a, QPFTParam.fresnel_d, one_mul,
    one_mul, star_mul', star_mul', star_exp_neg_I_ofReal, ← Complex.ofReal_inv, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Classical wave packet specialization at `QPFTParam.classicalWPT = (0, -1, 1, 0, 0)` in kernel
form. -/
theorem qpwptFun_classicalWPT (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun QPFTParam.classicalWPT ψ f ξ β α = ((Real.sqrt α)⁻¹ : ℂ) *
      ∫ t : ℝ, f t * qpftKernel QPFTParam.classicalWPT t ξ * star (ψ ((t - β) / α)) := by
  rw [qpwptFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpwFun_apply, dilateWavelet_apply, QPFTParam.classicalWPT_a, QPFTParam.classicalWPT_d,
    zero_mul, zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    star_mul', ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  ring

/-- Exact phase relation between `qpwptFun QPFTParam.classicalWPT` and `wptFun`. -/
theorem qpwptFun_classicalWPT_eq_wptFun (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun QPFTParam.classicalWPT ψ f ξ β α =
      Complex.exp (Complex.I * ((Real.pi / 4 + ξ ^ 2 : ℝ) : ℂ)) * wptFun ψ f ξ β α := by
  rw [qpwptFun_classicalWPT, wptFun_def, Real.sqrt_mul Real.two_pi_pos.le α]
  have hconst : qpftConst QPFTParam.classicalWPT.b =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [QPFTParam.classicalWPT_b, qpftConst_eq_mul_lctPhaseFactor (by norm_num),
      MeasureTheory.lctPhaseFactor_of_neg (by norm_num)]
    simp [mul_comm]
  have hsqrt : (((Real.sqrt (2 * Real.pi) * Real.sqrt α : ℝ) : ℂ))⁻¹ =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt α)⁻¹ : ℂ) := by
    rw [Complex.ofReal_mul, mul_inv]
  rw [hsqrt, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpftKernel_apply, hconst]
  simp only [QPFTParam.classicalWPT_a, QPFTParam.classicalWPT_b, QPFTParam.classicalWPT_c,
    QPFTParam.classicalWPT_d, QPFTParam.classicalWPT_e, zero_mul, zero_add, add_zero, one_mul,
    neg_one_mul]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((-t * ξ + ξ ^ 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / 4 + ξ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc ((Real.sqrt α)⁻¹ : ℂ) * (f t *
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-t * ξ + ξ ^ 2 : ℝ) : ℂ))) *
        star (ψ ((t - β) / α)))
      = ((Real.sqrt α)⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * f t *
          star (ψ ((t - β) / α)) *
          (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((-t * ξ + ξ ^ 2 : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hexp]; ring

/-! ### Relation with the Windowed Fourier Transform (`\label{rel wft}`) -/

private lemma memLp_dilateWavelet_two {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) {α : ℝ} (hα : 0 < α) :
    MemLp (dilateWavelet α ψ) 2 volume := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have h := (memLp_dilateWavelet_translate_iff (ψ := ψ) hα 0 (p := 2) (by norm_num)).mpr
    (h2 ▸ hψ)
  simpa only [sub_zero, ← h2] using h

/-- `L²`-normalized dilated wavelet `t ↦ α^{-1/2} ψ(t / α)` as an element of `Lp ℂ 2`. -/
def dilateWaveletLp (α : ℝ) (hα : 0 < α) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_dilateWavelet_two (Lp.memLp ψ) hα).toLp (dilateWavelet α ψ)

/-- Almost-everywhere evaluation of `dilateWaveletLp α hα ψ`. -/
theorem coeFn_dilateWaveletLp (α : ℝ) (hα : 0 < α) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(dilateWaveletLp α hα ψ) : ℝ → ℂ) =ᵐ[volume] dilateWavelet α ψ :=
  (memLp_dilateWavelet_two (Lp.memLp ψ) hα).coeFn_toLp

/-- Unitary `L²` norm preservation `‖dilateWaveletLp α hα ψ‖ = ‖ψ‖` for `α > 0`. -/
theorem norm_dilateWaveletLp (α : ℝ) (hα : 0 < α) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖dilateWaveletLp α hα ψ‖ = ‖ψ‖ := by
  rw [dilateWaveletLp, Lp.norm_toLp, Lp.norm_def]
  have h0 : dilateWavelet α (ψ : ℝ → ℂ) = fun t : ℝ ↦ dilateWavelet α (ψ : ℝ → ℂ) (t - 0) := by
    ext t; simp
  rw [h0, eLpNorm_dilateWavelet_translate_ennreal _ hα 0 one_le_two ENNReal.ofNat_ne_top]
  norm_num

/-- Auxiliary chirp-modulated signal `h(t) = qpftConst μ.b * exp(i(2 a t² + 2 d t)) * f(t)`
used in the windowed Fourier representation of `qpwptFun`. -/
def qpwptChirpSignalFun (μ : QPFTParam) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  qpftConst μ.b * Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) * f t

/-- Definitional unfolding of `qpwptChirpSignalFun`. -/
theorem qpwptChirpSignalFun_def (μ : QPFTParam) (f : ℝ → ℂ) (t : ℝ) :
    qpwptChirpSignalFun μ f t =
      qpftConst μ.b * Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
        f t := by rfl

/-- Pointwise evaluation of `qpwptChirpSignalFun`. -/
@[simp, grind =]
theorem qpwptChirpSignalFun_apply (μ : QPFTParam) (f : ℝ → ℂ) (t : ℝ) :
    qpwptChirpSignalFun μ f t =
      qpftConst μ.b * Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
        f t := by rfl

private lemma memLp_qpwptChirpSignalFun (μ : QPFTParam) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    MemLp (qpwptChirpSignalFun μ f) 2 volume := by
  have hmeas : AEStronglyMeasurable (qpwptChirpSignalFun μ f) volume :=
    ((continuous_const.mul (by fun_prop)).aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine (hf.const_smul (qpftConst μ.b)).mono hmeas (.of_forall fun t ↦ ?_)
  dsimp only [qpwptChirpSignalFun, Pi.smul_apply]
  rw [norm_mul, norm_mul, norm_exp_I_ofReal, mul_one, smul_eq_mul, norm_mul]

/-- Auxiliary chirp-modulated signal `qpwptChirpSignalFun μ f` as an element of `Lp ℂ 2`. -/
def qpwptChirpSignalLp (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_qpwptChirpSignalFun μ (Lp.memLp f)).toLp (qpwptChirpSignalFun μ f)

/-- Almost-everywhere evaluation of `qpwptChirpSignalLp μ f`. -/
theorem coeFn_qpwptChirpSignalLp (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(qpwptChirpSignalLp μ f) : ℝ → ℂ) =ᵐ[volume] qpwptChirpSignalFun μ f :=
  (memLp_qpwptChirpSignalFun μ (Lp.memLp f)).coeFn_toLp

/-- Exact `L²` norm of `qpwptChirpSignalLp μ f`: `√(|μ.b| / (2π)) * ‖f‖`. -/
theorem norm_qpwptChirpSignalLp (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖qpwptChirpSignalLp μ f‖ = Real.sqrt (|μ.b| / (2 * Real.pi)) * ‖f‖ := by
  rw [qpwptChirpSignalLp, Lp.norm_toLp, Lp.norm_def]
  have heq : eLpNorm (qpwptChirpSignalFun μ f) 2 volume =
      ENNReal.ofReal (Real.sqrt (|μ.b| / (2 * Real.pi))) * eLpNorm (f : ℝ → ℂ) 2 volume := by
    have hsmul : eLpNorm (qpftConst μ.b • (f : ℝ → ℂ)) 2 volume =
        ENNReal.ofReal (Real.sqrt (|μ.b| / (2 * Real.pi))) * eLpNorm (f : ℝ → ℂ) 2 volume := by
      rw [eLpNorm_const_smul, ← ofReal_norm, norm_qpftConst]
    rw [← hsmul]
    refine eLpNorm_congr_norm_ae
      (memLp_qpwptChirpSignalFun μ (Lp.memLp f)).aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).const_smul _) (.of_forall fun t ↦ ?_)
    dsimp only [qpwptChirpSignalFun, Pi.smul_apply]
    rw [norm_mul, norm_mul, norm_exp_I_ofReal, mul_one, smul_eq_mul, norm_mul]
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Pointwise relation between the QP-WPT and the windowed Fourier transform:
`qpwptFun μ ψ f ξ β α = exp(i(c ξ² + e ξ - a β² - d β)) *
  wftFun (dilateWavelet α ψ) (qpwptChirpSignalFun μ f) (-μ.b * ξ) β`. -/
theorem qpwptFun_eq_wftFun (μ : QPFTParam) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun μ ψ f ξ β α =
      Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ - μ.a * β ^ 2 - μ.d * β : ℝ) : ℂ)) *
        wftFun (dilateWavelet α ψ) (qpwptChirpSignalFun μ f) (-μ.b * ξ) β := by
  rw [qpwptFun_def, wftFun_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [qpwFun_apply, qpftKernel_apply, qpwptChirpSignalFun_apply, star_mul',
    star_exp_neg_I_ofReal]
  have hexp : Complex.exp (Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ)) *
      Complex.exp (Complex.I *
        ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ - μ.a * β ^ 2 - μ.d * β : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((-μ.b * ξ : ℝ) : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc f t * (star (dilateWavelet α ψ (t - β)) *
          Complex.exp (Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ))) *
        (qpftConst μ.b * Complex.exp (Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ)))
      = qpftConst μ.b * f t * star (dilateWavelet α ψ (t - β)) *
          (Complex.exp (Complex.I * ((μ.a * (t ^ 2 - β ^ 2) + μ.d * (t - β) : ℝ) : ℂ)) *
            Complex.exp (Complex.I *
              ((μ.a * t ^ 2 + μ.b * t * ξ + μ.c * ξ ^ 2 + μ.d * t + μ.e * ξ : ℝ) : ℂ))) := by ring
    _ = _ := by rw [hexp]; ring

/-- Hilbert-space relation between `qpwpt` and `wft` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem qpwpt_eq_wft (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) :
    qpwpt μ ψ f hα ξ β =
      Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ - μ.a * β ^ 2 - μ.d * β : ℝ) : ℂ)) *
        wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) (-μ.b * ξ) β := by
  rw [qpwpt_eq_integral_qpwFun, wft_eq_integral, ← qpwptFun_def, qpwptFun_eq_wftFun, wftFun_def]
  congr 1
  refine integral_congr_ae ?_
  have hshift := (measurePreserving_sub_right (volume : Measure ℝ) β).quasiMeasurePreserving
  filter_upwards [coeFn_qpwptChirpSignalLp μ f,
    hshift.ae_eq_comp (coeFn_dilateWaveletLp α hα ψ)] with t ht hψt
  dsimp only [Function.comp_apply] at hψt ⊢
  rw [ht, hψt]

/-- Direct bridge between `qpwpt` and `Gabor.Euclidean.stft` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem qpwpt_eq_stft (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β : ℝ) :
    qpwpt μ ψ f hα ξ β =
      Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ - μ.a * β ^ 2 - μ.d * β : ℝ) : ℂ)) *
        Gabor.Euclidean.stft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) β
          (-μ.b * ξ / (2 * Real.pi)) := by
  rw [qpwpt_eq_wft, wft_apply]

/-- Modulus identity `‖qpwpt μ ψ f hα ξ β‖ = ‖stft (dilateWaveletLp α hα ψ)
(qpwptChirpSignalLp μ f) β (-μ.b * ξ / (2π))‖`. -/
theorem norm_qpwpt_eq_norm_stft (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (ξ β : ℝ) :
    ‖qpwpt μ ψ f hα ξ β‖ =
      ‖Gabor.Euclidean.stft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) β
        (-μ.b * ξ / (2 * Real.pi))‖ := by
  rw [qpwpt_eq_stft, norm_mul, norm_exp_I_ofReal, one_mul]

/-- Joint continuity of `(ξ, β) ↦ qpwpt μ ψ f hα ξ β` on `ℝ × ℝ`. -/
theorem continuous_qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) : Continuous (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) := by
  have heq : (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) =
      fun q : ℝ × ℝ ↦
        Complex.exp (Complex.I *
          ((μ.c * q.1 ^ 2 + μ.e * q.1 - μ.a * q.2 ^ 2 - μ.d * q.2 : ℝ) : ℂ)) *
        ((fun p : ℝ × ℝ ↦
          Gabor.Euclidean.stft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) p.1 p.2)
          (q.2, -μ.b * q.1 / (2 * Real.pi))) := by
    ext q; exact qpwpt_eq_stft μ ψ f hα q.1 q.2
  rw [heq]
  exact (by fun_prop : Continuous _).mul
    ((Gabor.Euclidean.continuous_stft _ _).comp (by fun_prop))

private lemma map_qpwptToStft_volume (μ : QPFTParam) :
    Measure.map (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1))
        (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal ((2 * Real.pi) / |μ.b|) • (volume : Measure (ℝ × ℝ)) := by
  have hc : -μ.b / (2 * Real.pi) ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
  have hcomp : (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1)) =
      Prod.map (id : ℝ → ℝ) ((-μ.b / (2 * Real.pi)) * ·) ∘ Prod.swap := rfl
  have hmeas_c : Measurable (Prod.map (id : ℝ → ℝ) ((-μ.b / (2 * Real.pi)) * ·)) :=
    measurable_id.prodMap (measurable_const_mul _)
  have habs : |-μ.b / (2 * Real.pi)|⁻¹ = (2 * Real.pi) / |μ.b| := by
    rw [abs_div, abs_neg, abs_of_pos Real.two_pi_pos, inv_div]
  rw [hcomp, ← Measure.map_map hmeas_c measurable_swap, Measure.volume_eq_prod,
    Measure.measurePreserving_swap.map_eq, ← Measure.map_prod_map _ _
      measurable_id (measurable_const_mul _), Measure.map_id, Real.map_volume_mul_left hc,
    abs_inv, habs, Measure.prod_smul_right, ← Measure.volume_eq_prod]

/-- Integrability of `‖qpwpt μ ψ f hα‖²` on `ℝ × ℝ` for `ψ, f ∈ L²(ℝ, ℂ)` and `α > 0`. -/
theorem integrable_norm_qpwpt_sq (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) :
    Integrable (fun q : ℝ × ℝ ↦ ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) (volume : Measure (ℝ × ℝ)) := by
  have hstft := Gabor.Euclidean.integrable_norm_stft_sq
    (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f)
  have hmeas_phi : Measurable (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1)) :=
    measurable_snd.prodMk ((measurable_const_mul _).comp measurable_fst)
  have hsmul : Integrable (fun p : ℝ × ℝ ↦
        ‖Gabor.Euclidean.stft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) p.1 p.2‖ ^ 2)
      (ENNReal.ofReal ((2 * Real.pi) / |μ.b|) • (volume : Measure (ℝ × ℝ))) :=
    hstft.smul_measure ENNReal.ofReal_ne_top
  rw [← map_qpwptToStft_volume μ] at hsmul
  refine (hsmul.comp_measurable hmeas_phi).congr (.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [norm_qpwpt_eq_norm_stft, show (-μ.b / (2 * Real.pi)) * q.1 = -μ.b * q.1 / (2 * Real.pi) by
    ring]

/-- Square-integrability of `qpwpt μ ψ f hα` on `ℝ × ℝ` for `ψ, f ∈ L²(ℝ, ℂ)` and `α > 0`. -/
theorem memLp_qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) :
    MemLp (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) 2 (volume : Measure (ℝ × ℝ)) :=
  (memLp_two_iff_integrable_sq_norm (continuous_qpwpt μ ψ f hα).aestronglyMeasurable).mpr
    (integrable_norm_qpwpt_sq μ ψ f hα)

/-- Exact `L²(ℝ × ℝ)` energy identity `∫ ‖qpwpt μ ψ f hα‖² = ‖ψ‖² * ‖f‖²` for `α > 0`. -/
theorem integral_norm_qpwpt_sq (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) :
    (∫ q : ℝ × ℝ, ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) = ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := by
  have hmeas_phi : Measurable (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1)) :=
    measurable_snd.prodMk ((measurable_const_mul _).comp measurable_fst)
  let G : ℝ × ℝ → ℝ := fun p ↦
    ‖Gabor.Euclidean.stft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) p.1 p.2‖ ^ 2
  have hG_asm : AEStronglyMeasurable G
      (ENNReal.ofReal ((2 * Real.pi) / |μ.b|) • (volume : Measure (ℝ × ℝ))) :=
    (((Gabor.Euclidean.continuous_stft _ _).norm.pow 2).aestronglyMeasurable).mono_ac
      Measure.smul_absolutelyContinuous
  have hmap := integral_map hmeas_phi.aemeasurable (μ := (volume : Measure (ℝ × ℝ))) (f := G)
  rw [map_qpwptToStft_volume μ] at hmap
  have heq_map := hmap hG_asm
  have hpos : 0 ≤ (2 * Real.pi) / |μ.b| := div_nonneg Real.two_pi_pos.le (abs_nonneg _)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hpos, smul_eq_mul,
    Gabor.Euclidean.integral_norm_stft_sq, norm_qpwptChirpSignalLp, norm_dilateWaveletLp] at heq_map
  have hlhs : (∫ q : ℝ × ℝ, ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) =
      ∫ q : ℝ × ℝ, G (q.2, (-μ.b / (2 * Real.pi)) * q.1) := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only [G]
    rw [norm_qpwpt_eq_norm_stft,
      show (-μ.b / (2 * Real.pi)) * q.1 = -μ.b * q.1 / (2 * Real.pi) by ring]
  rw [hlhs, ← heq_map, mul_pow, Real.sq_sqrt (div_nonneg (abs_nonneg _) Real.two_pi_pos.le)]
  have hb : |μ.b| ≠ 0 := abs_ne_zero.mpr μ.hb
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hb, hpi]

end

end Papers.arxiv_2202_12942
