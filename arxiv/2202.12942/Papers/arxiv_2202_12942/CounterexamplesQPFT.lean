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

public import PaperLib.Analysis.Gabor.Ambiguity
public import PaperLib.Analysis.Gabor.GaussianWindow
public import Papers.arxiv_2202_12942.QPFTConvolution
public import Papers.arxiv_2202_12942.QPFTProperties
public import Papers.arxiv_2202_12942.QPWPTSpectral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Genuine-Carrier Counterexamples for Classical and QPFT Source Discrepancies

This module provides compiling, genuine-carrier counterexamples documenting the mathematical
discrepancies in Section 2 (`main.tex:163–220`) of `main.tex`
(`arXiv:2202.12942v1`, *"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid
Dar, Didar Urynbassarova, and Altyn Urynbassarova), under standard Lean axioms.

Every witness is constructed on genuine non-degenerate `L²(ℝ, ℂ)` carriers (`Gabor.gaussianWindow`,
`Gabor.gaussianWindowLp`, and power profiles on `(0, 1]`) satisfying all standing hypotheses
(`b ≠ 0`, `α > 0`), without relying on any totalized default values.

## Main declarations

* `counterexample_wftSynthesisFun_extra_b`
* `counterexample_unscaledDilateWavelet_norm`, `counterexample_l1DilateWavelet_norm`
* `counterexample_qpftKernel_missing_I`
* `counterexample_qpftFun_translate_sign`, `counterexample_qpftFun_modulate_printed`
* `counterexample_qpftConv_not_memLp_two`

## Source correspondence

Corresponds to the Section 2 discrepancies recorded in `README.md#formalization-notes` for
`main.tex` (`arXiv:2202.12942v1`):

* `\eqref{iwft}` (`main.tex:163`): `counterexample_wftSynthesisFun_extra_b`.
* `\eqref{wpt}`, `\label{lem11}`, `\label{def qpwpt}` (`main.tex:171, 177, 256`):
  `counterexample_unscaledDilateWavelet_norm`, `counterexample_l1DilateWavelet_norm`.
* `\eqref{eqnker}` (`main.tex:189`): `counterexample_qpftKernel_missing_I`.
* `\label{nth2}` (`main.tex:211, 213`): `counterexample_qpftFun_translate_sign`,
  `counterexample_qpftFun_modulate_printed`.
* `\label{nth3}` (`main.tex:217–219`): `counterexample_qpftConv_not_memLp_two`.

See `README.md#formalization-notes` for full prose descriptions and repaired theorem mappings.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_wft_gaussianWindowLp :
    Integrable (fun q : ℝ × ℝ ↦ wft Gabor.gaussianWindowLp Gabor.gaussianWindowLp q.1 q.2)
      (volume : Measure (ℝ × ℝ)) := by
  have hstft : Integrable
      (fun p : ℝ × ℝ ↦ Gabor.Euclidean.stft Gabor.gaussianWindowLp Gabor.gaussianWindowLp p.1 p.2)
      (volume : Measure (ℝ × ℝ)) := by
    simpa only [Gabor.Euclidean.gaussianWindowLp_real] using
      (Gabor.Euclidean.integrable_stft_gaussianWindowLp (E := ℝ))
  have hc : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hmap : Measure.map (fun q : ℝ × ℝ ↦ (q.2, (2 * Real.pi)⁻¹ * q.1))
      (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (2 * Real.pi) • (volume : Measure (ℝ × ℝ)) := by
    have hcomp : (fun q : ℝ × ℝ ↦ (q.2, (2 * Real.pi)⁻¹ * q.1)) =
        Prod.map (id : ℝ → ℝ) ((2 * Real.pi)⁻¹ * ·) ∘ Prod.swap := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap (measurable_const_mul _)) measurable_swap,
      Measure.volume_eq_prod, Measure.measurePreserving_swap.map_eq,
      ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul _),
      Measure.map_id, Real.map_volume_mul_left hc, abs_inv, abs_inv, inv_inv,
      abs_of_pos Real.two_pi_pos, Measure.prod_smul_right, ← Measure.volume_eq_prod]
  have hsmul := hstft.smul_measure (c := ENNReal.ofReal (2 * Real.pi)) ENNReal.ofReal_ne_top
  rw [← hmap] at hsmul
  refine (hsmul.comp_measurable
    (measurable_snd.prodMk ((measurable_const_mul _).comp measurable_fst))).congr
    (.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [wft_apply, div_eq_inv_mul]

/-! ### 1. Extraneous `b` Factor in Windowed Fourier Inversion -/

/-- Multiplying the classical windowed Fourier synthesis integral by `b ≠ 1` (`b = 2`) fails to
reconstruct the continuous unit-norm Gaussian `Gabor.gaussianWindow` at `t = 0`. -/
theorem counterexample_wftSynthesisFun_extra_b :
    let g := Gabor.gaussianWindow
    let gLp := Gabor.gaussianWindowLp
    (((2 : ℝ) : ℂ) / ((2 * Real.pi : ℂ) * ⟪gLp, gLp⟫_ℂ)) *
        wftSynthesisFun g (wft gLp gLp) 0 ≠ g 0 := by
  intro g gLp
  have hg_lp : Gabor.memLp_two_gaussianWindow.toLp g = gLp := Gabor.gaussianWindowLp_def.symm
  have hinner : ⟪gLp, gLp⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Gabor.norm_gaussianWindowLp]; simp
  have hbdd : ∃ C : ℝ, ∀ u : ℝ, ‖g u‖ ≤ C :=
    ⟨(2 : ℝ) ^ ((Module.finrank ℝ ℝ : ℝ) / 4), fun u ↦ by
      dsimp only [g]
      rw [← Gabor.Euclidean.gaussianWindow_real]
      exact Gabor.Euclidean.norm_gaussianWindow_le u⟩
  have hrec := wftSynthesisFun_wft_eq_of_continuous Gabor.memLp_two_gaussianWindow
    Gabor.continuous_gaussianWindow Gabor.memLp_two_gaussianWindow Gabor.continuous_gaussianWindow
    hbdd (by rw [hg_lp, hinner]; exact one_ne_zero)
    (by rw [hg_lp]; exact integrable_wft_gaussianWindowLp) 0
  rw [hg_lp, hinner, mul_one] at hrec
  rw [hinner, mul_one]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hwft : wftSynthesisFun g (wft gLp gLp) 0 = (2 * Real.pi : ℂ) * g 0 := by
    calc wftSynthesisFun g (wft gLp gLp) 0
        = (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * wftSynthesisFun g (wft gLp gLp) 0) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
      _ = (2 * Real.pi : ℂ) * g 0 := by rw [hrec]
  rw [hwft]
  intro heq
  have hg0 : g 0 = 0 := by
    have hmul : (((2 : ℝ) : ℂ) / (2 * Real.pi) * (2 * Real.pi * g 0)) * (2 * (Real.pi : ℂ)) =
        g 0 * (2 * (Real.pi : ℂ)) := congrArg (· * (2 * (Real.pi : ℂ))) heq
    have hmul' : (2 : ℂ) * (2 * Real.pi * g 0) = g 0 * (2 * Real.pi) := by
      calc (2 : ℂ) * (2 * Real.pi * g 0)
          = (((2 : ℝ) : ℂ) / (2 * Real.pi) * (2 * Real.pi * g 0)) * (2 * (Real.pi : ℂ)) := by
            push_cast; field_simp [hpi]
        _ = g 0 * (2 * Real.pi) := hmul
    exact mul_left_cancel₀ hpi (by linear_combination hmul')
  exact Gabor.gaussianWindow_ne_zero 0 hg0

/-! ### 2. Wavelet Dilation Scaling Exponents -/

/-- For the unscaled dilation `unscaledDilateWavelet α ψ` at `α = 4`, `β = 0`, and `p = 2`, the
`L²` norm on `Gabor.gaussianWindow` is `2`, refuting the exponent `α^{1/p - 1/2} = 1`. -/
theorem counterexample_unscaledDilateWavelet_norm :
    eLpNorm (fun t : ℝ ↦ unscaledDilateWavelet 4 Gabor.gaussianWindow (t - 0)) 2 volume ≠
      ENNReal.ofReal ((4 : ℝ) ^ (1 / (2 : ℝ) - 1 / 2)) *
        eLpNorm Gabor.gaussianWindow 2 volume := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hnorm_g : eLpNorm Gabor.gaussianWindow 2 volume = 1 := by
    have h := Gabor.norm_gaussianWindowLp
    rw [Gabor.gaussianWindowLp_def, Lp.norm_toLp] at h
    exact (ENNReal.toReal_eq_one_iff _).mp h
  rw [h2, eLpNorm_unscaledDilateWavelet_translate Gabor.gaussianWindow (by norm_num : (0 : ℝ) < 4)
    0 (by norm_num : (1 : ℝ) ≤ 2), ← h2, hnorm_g]
  rw [show (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num]
  norm_num

/-- For the `L¹`-scaled dilation `t ↦ (1 / α) * ψ(t / α)` at `α = 4`, the `L²` norm on
`Gabor.gaussianWindow` is `1 / 2 ≠ 1`, violating unitarity `‖ψ_α‖₂ = ‖ψ‖₂`. -/
theorem counterexample_l1DilateWavelet_norm :
    eLpNorm (fun t : ℝ ↦ ((4 : ℝ)⁻¹ : ℂ) * Gabor.gaussianWindow (t / 4)) 2 volume ≠
      eLpNorm Gabor.gaussianWindow 2 volume := by
  have hfun : (fun t : ℝ ↦ ((4 : ℝ)⁻¹ : ℂ) * Gabor.gaussianWindow (t / 4)) =
      ((2 : ℝ)⁻¹ : ℂ) • fun t : ℝ ↦ dilateWavelet 4 Gabor.gaussianWindow (t - 0) := by
    ext t
    rw [Pi.smul_apply, smul_eq_mul, dilateWavelet_apply, sub_zero,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    push_cast; ring
  have hnorm_g : eLpNorm Gabor.gaussianWindow 2 volume = 1 := by
    have h := Gabor.norm_gaussianWindowLp
    rw [Gabor.gaussianWindowLp_def, Lp.norm_toLp] at h
    exact (ENNReal.toReal_eq_one_iff _).mp h
  rw [hfun, eLpNorm_const_smul,
    eLpNorm_dilateWavelet_translate_ennreal Gabor.gaussianWindow (by norm_num : (0 : ℝ) < 4) 0
      one_le_two ENNReal.ofNat_ne_top, hnorm_g, ← ofReal_norm]
  norm_num

/-! ### 3. Omitted Imaginary Unit `i` in the QPFT Kernel -/

/-- Without the imaginary unit `i` in `exp(a t² + ...)`, the kernel product against
`Gabor.gaussianWindow ∈ L¹(ℝ) ∩ L²(ℝ)` at `a = 4 > π`, `b = 1`, `c = d = e = 0`, `ξ = 0` fails to
be Lebesgue integrable on `ℝ`. -/
theorem counterexample_qpftKernel_missing_I :
    let μ : QPFTParam := ⟨4, 1, 0, 0, 0, one_ne_zero⟩
    ¬ Integrable (fun t : ℝ ↦ Gabor.gaussianWindow t *
      (qpftConst μ.b * Complex.exp ((μ.a * t ^ 2 + μ.b * t * 0 + μ.c * 0 + μ.d * t +
        μ.e * 0 : ℝ) : ℂ))) volume := by
  intro μ hint
  have hnorm_int := hint.norm
  have hlower : ∀ t : ℝ,
      Real.sqrt (1 / (2 * Real.pi)) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤
        ‖Gabor.gaussianWindow t *
          (qpftConst μ.b * Complex.exp ((μ.a * t ^ 2 + μ.b * t * 0 + μ.c * 0 + μ.d * t +
            μ.e * 0 : ℝ) : ℂ))‖ := fun t ↦ by
    dsimp only [μ]
    rw [Gabor.gaussianWindow_apply, norm_mul, norm_mul, norm_mul, norm_qpftConst, abs_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (-(Real.pi * t ^ 2 : ℝ) : ℂ) = ((-Real.pi * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, Complex.norm_exp_ofReal,
      show 4 * t ^ 2 + 1 * t * 0 + 0 * 0 + 0 * t + 0 * 0 = 4 * t ^ 2 by ring,
      mul_assoc ((2 : ℝ) ^ (1 / 4 : ℝ)), mul_comm (Real.exp (-Real.pi * t ^ 2)),
      mul_assoc, ← Real.exp_add]
    have hexp_ge : 1 ≤ Real.exp (4 * t ^ 2 + -Real.pi * t ^ 2) := by
      rw [Real.one_le_exp_iff]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith [sq_nonneg t]
    calc Real.sqrt (1 / (2 * Real.pi)) * (2 : ℝ) ^ (1 / 4 : ℝ)
        = (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (1 / (2 * Real.pi)) * 1) := by ring
      _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) *
            (Real.sqrt (1 / (2 * Real.pi)) * Real.exp (4 * t ^ 2 + -Real.pi * t ^ 2)) := by
          gcongr
  have hconst_pos : 0 < Real.sqrt (1 / (2 * Real.pi)) * (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hIcc : IntegrableOn (fun _ : ℝ ↦ Real.sqrt (1 / (2 * Real.pi)) * (2 : ℝ) ^ (1 / 4 : ℝ))
      univ volume := by
    refine hnorm_int.integrableOn.mono' measurable_const.aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg hconst_pos.le]
    exact hlower t
  rw [integrableOn_const_iff] at hIcc
  rcases hIcc with h0 | hfin
  · rw [eNorm_eq_zero] at h0
    exact hconst_pos.ne' h0
  · simp at hfin

/-! ### 4. Signs and Exponents in QPFT Translation and Modulation Covariance -/

private lemma qpftFun_unit_gaussianWindow (ξ : ℝ) :
    qpftFun ⟨0, 1, 0, 0, 0, one_ne_zero⟩ Gabor.gaussianWindow ξ =
      qpftConst 1 * Gabor.gaussianWindow (-ξ / (2 * Real.pi)) := by
  rw [qpftFun_eq_fourier]
  simp only [zero_mul, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    neg_one_mul, mul_one]
  rw [show (fun t : ℝ ↦ Gabor.gaussianWindow t) = Gabor.gaussianWindow from rfl,
    Gabor.fourier_gaussianWindow]

/-- The printed `-i` sign in QPFT translation covariance fails on `Gabor.gaussianWindow` at
`μ = (0, 1, 0, 0, 0)`, `τ = π / 2`, and `ξ = 1`. -/
theorem counterexample_qpftFun_translate_sign :
    let μ : QPFTParam := ⟨0, 1, 0, 0, 0, one_ne_zero⟩
    let τ : ℝ := Real.pi / 2
    let ξ : ℝ := 1
    let f := Gabor.gaussianWindow
    qpftFun μ (fun t ↦ f (t - τ)) ξ ≠
      Complex.exp (-Complex.I * ((μ.a * τ ^ 2 + μ.b * τ * ξ + μ.d * τ : ℝ) : ℂ)) *
        qpftFun μ
          (fun t ↦ Complex.exp (-2 * Complex.I * (μ.a : ℂ) * (τ : ℂ) * (t : ℂ)) * f t) ξ := by
  intro μ τ ξ f
  rw [qpftFun_translate]
  dsimp only [μ, τ, ξ]
  simp only [zero_mul, add_zero, zero_add, one_mul, mul_one, Complex.ofReal_zero]
  have hQ_ne : qpftFun ⟨0, 1, 0, 0, 0, one_ne_zero⟩ f 1 ≠ 0 := by
    rw [qpftFun_unit_gaussianWindow]
    exact mul_ne_zero (qpftConst_ne_zero one_ne_zero) (Gabor.gaussianWindow_ne_zero _)
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by ring, Complex.exp_neg, hexp_pos, Complex.inv_I]
  have hfn1 : (fun t : ℝ ↦
      Complex.exp (Complex.I * ((2 * (0 : ℝ) * (Real.pi / 2) * t : ℝ) : ℂ)) * f t) = f := by
    ext t; simp
  have hfn2 : (fun t : ℝ ↦
      Complex.exp (-2 * Complex.I * (0 : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * (t : ℂ)) * f t) = f := by
    ext t; simp
  rw [hexp_pos, hexp_neg, hfn1, hfn2]
  intro heq
  have h2 : (2 : ℂ) * Complex.I * qpftFun ⟨0, 1, 0, 0, 0, one_ne_zero⟩ f 1 = 0 := by
    linear_combination heq
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hQ_ne h2

/-- The printed QPFT modulation formula (`ξ + a / b` and exponent `i(α² + 2α b ξ + α e b) / b`)
fails on `Gabor.gaussianWindow` at `μ = (0, 1, 0, 0, 0)`, `α = 1`, and `ξ = 0`. -/
theorem counterexample_qpftFun_modulate_printed :
    let μ : QPFTParam := ⟨0, 1, 0, 0, 0, one_ne_zero⟩
    let α : ℝ := 1
    let ξ : ℝ := 0
    let f := Gabor.gaussianWindow
    qpftFun μ (fun t ↦ Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * f t) ξ ≠
      Complex.exp
          (Complex.I * (((α ^ 2 + 2 * α * μ.b * ξ + α * μ.e * μ.b) / μ.b : ℝ) : ℂ)) *
        qpftFun μ f (ξ + μ.a / μ.b) := by
  intro μ α ξ f
  have hmod_fn : (fun t : ℝ ↦ Complex.exp (Complex.I * (α : ℂ) * (t : ℂ)) * f t) =
      fun t ↦ Complex.exp (Complex.I * ((α * t : ℝ) : ℂ)) * f t := by
    ext t; congr 2; push_cast; ring
  rw [hmod_fn, qpftFun_modulate]
  intro heq
  have hnorm := congrArg norm heq
  dsimp only [μ, α, ξ] at hnorm
  simp only [zero_mul, mul_zero, add_zero, zero_add, Complex.ofReal_zero,
    Complex.exp_zero, one_mul, div_one, one_pow] at hnorm
  rw [norm_mul, norm_exp_I_ofReal, one_mul, qpftFun_unit_gaussianWindow,
    qpftFun_unit_gaussianWindow, norm_mul, norm_mul] at hnorm
  have hc_pos : 0 < ‖qpftConst 1‖ := norm_pos_iff.mpr (qpftConst_ne_zero one_ne_zero)
  have hg_eq : ‖f (-1 / (2 * Real.pi))‖ = ‖f (-0 / (2 * Real.pi))‖ :=
    mul_left_cancel₀ hc_pos.ne' hnorm
  dsimp only [f] at hg_eq
  rw [neg_zero, zero_div, ← Gabor.Euclidean.gaussianWindow_real,
    ← Gabor.Euclidean.gaussianWindow_real, Gabor.Euclidean.norm_gaussianWindow,
    Gabor.Euclidean.norm_gaussianWindow, norm_zero, zero_pow two_ne_zero, mul_zero,
    Real.exp_zero, mul_one] at hg_eq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((Module.finrank ℝ ℝ : ℝ) / 4) := by positivity
  have hexp1 : Real.exp (-Real.pi * ‖(-1 / (2 * Real.pi) : ℝ)‖ ^ 2) = 1 :=
    mul_left_cancel₀ h2pos.ne' (hg_eq.trans (mul_one _).symm)
  have hneg : -Real.pi * ‖(-1 / (2 * Real.pi) : ℝ)‖ ^ 2 < 0 := by
    rw [Real.norm_eq_abs, sq_abs]
    have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hsq : 0 < (-1 / (2 * Real.pi)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (by norm_num) hpi.ne')
    nlinarith [Real.pi_pos]
  linarith [Real.exp_lt_one_iff.mpr hneg]

/-! ### 5. Non-Closure of `L²(ℝ)` Under QPFT Convolution -/

/-- There exist `f, g ∈ L²(ℝ, ℂ)` for which the spectral product on the right-hand side of the QPFT
convolution theorem does not belong to `L²(ℝ, ℂ)`, so no `h ∈ L²(ℝ, ℂ)` has `qpftLIE μ h` equal
almost everywhere to that product. -/
theorem counterexample_qpftConv_not_memLp_two (μ : QPFTParam) :
    ∃ f g : Lp ℂ 2 (volume : Measure ℝ),
      ¬ MemLp (fun ξ : ℝ ↦ (qpftConst μ.b)⁻¹ *
          Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
          (qpftLIE μ f : ℝ → ℂ) ξ *
          (qpftLIE μ (qpftChirpConjLp μ g) : ℝ → ℂ) ξ) 2 volume ∧
        ¬ ∃ h : Lp ℂ 2 (volume : Measure ℝ),
          (⇑(qpftLIE μ h) : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦
            (qpftConst μ.b)⁻¹ *
              Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
              (qpftLIE μ f : ℝ → ℂ) ξ *
              (qpftLIE μ (qpftChirpConjLp μ g) : ℝ → ℂ) ξ := by
  let H₀ : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun ξ ↦ ((ξ ^ (-1 / 3 : ℝ) : ℝ) : ℂ)
  have hH₀_meas : Measurable H₀ :=
    (Complex.measurable_ofReal.comp (measurable_id.pow_const (-1 / 3 : ℝ))).indicator
      measurableSet_Ioc
  have hH₀_sq_int : Integrable (fun ξ : ℝ ↦ ‖H₀ ξ‖ ^ 2) volume := by
    have hrpow : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-2 / 3 : ℝ)) (Ioc (0 : ℝ) 1) volume := by
      simpa [uIoc_of_le zero_le_one] using
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
          (by norm_num : (-1 : ℝ) < -2 / 3)).1
    rw [← integrable_indicator_iff measurableSet_Ioc] at hrpow
    refine hrpow.congr (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Ioc (0 : ℝ) 1
    · simp only [H₀, indicator_of_mem hξ, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hξ.1.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hξ.1.le]
      norm_num
    · simp [H₀, indicator_of_notMem hξ]
  have hH₀_lp : MemLp H₀ 2 volume :=
    (memLp_two_iff_integrable_sq_norm hH₀_meas.aestronglyMeasurable).mpr hH₀_sq_int
  let H : Lp ℂ 2 (volume : Measure ℝ) := hH₀_lp.toLp H₀
  let f : Lp ℂ 2 (volume : Measure ℝ) := (qpftLIE μ).symm H
  let g : Lp ℂ 2 (volume : Measure ℝ) := qpwptChirpPosLp μ f
  have hg_conj : qpftChirpConjLp μ g = f := by
    apply Lp.ext
    filter_upwards [coeFn_qpftChirpConjLp μ g, coeFn_qpwptChirpPosLp μ f] with t h1 h2
    rw [h1, h2, ← mul_assoc, ← Complex.exp_add,
      show -Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ) +
        Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ) = 0 by ring,
      Complex.exp_zero, one_mul]
  have hQf : (⇑(qpftLIE μ f) : ℝ → ℂ) =ᵐ[volume] H₀ := by
    simpa only [f, LinearIsometryEquiv.apply_symm_apply] using hH₀_lp.coeFn_toLp
  have hnot_mem : ¬ MemLp (fun ξ : ℝ ↦ (qpftConst μ.b)⁻¹ *
      Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
      (qpftLIE μ f : ℝ → ℂ) ξ *
      (qpftLIE μ (qpftChirpConjLp μ g) : ℝ → ℂ) ξ) 2 volume := by
    intro hmem
    rw [hg_conj] at hmem
    have hsq_mem : MemLp (fun ξ : ℝ ↦ (H₀ ξ) ^ 2) 2 volume := by
      have hae : (fun ξ : ℝ ↦ (qpftConst μ.b)⁻¹ *
            Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
            (qpftLIE μ f : ℝ → ℂ) ξ * (qpftLIE μ f : ℝ → ℂ) ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ (qpftConst μ.b)⁻¹ *
            Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) * (H₀ ξ) ^ 2 := by
        filter_upwards [hQf] with ξ hξ; rw [hξ]; ring
      have hmem' := hmem.ae_eq hae
      have hrec : (fun ξ : ℝ ↦ (H₀ ξ) ^ 2) = fun ξ : ℝ ↦ qpftConst μ.b *
          Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
          ((qpftConst μ.b)⁻¹ *
            Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) * (H₀ ξ) ^ 2) := by
        ext ξ
        calc (H₀ ξ) ^ 2
            = (qpftConst μ.b * (qpftConst μ.b)⁻¹) *
                (Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ))) *
                (H₀ ξ) ^ 2 := by
              rw [mul_inv_cancel₀ (qpftConst_ne_zero μ.hb), ← Complex.exp_add,
                show Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ) +
                  -Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ) = 0 by ring,
                Complex.exp_zero, one_mul, one_mul]
          _ = _ := by ring
      rw [hrec]
      refine (hmem'.const_smul (qpftConst μ.b)).mono
        ((by fun_prop : Continuous _).aestronglyMeasurable.mul hmem'.aestronglyMeasurable)
        (.of_forall fun ξ ↦ ?_)
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul (qpftConst μ.b),
        norm_exp_I_ofReal, mul_one, norm_mul (qpftConst μ.b)]
    have hint4 : Integrable (fun ξ : ℝ ↦ ‖(H₀ ξ) ^ 2‖ ^ 2) volume :=
      hsq_mem.integrable_norm_pow two_ne_zero
    have hIoc4 : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-4 / 3 : ℝ)) (Ioc (0 : ℝ) 1) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioc]
      refine hint4.congr (.of_forall fun ξ ↦ ?_)
      by_cases hξ : ξ ∈ Ioc (0 : ℝ) 1
      · simp only [H₀, indicator_of_mem hξ, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hξ.1.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul hξ.1.le]
        norm_num
      · simp [H₀, indicator_of_notMem hξ]
    have hlt :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp (hIoc4.mono_set Ioo_subset_Ioc_self)
    linarith
  exact ⟨f, g, hnot_mem, fun ⟨h, hh⟩ ↦ hnot_mem ((Lp.memLp (qpftLIE μ h)).ae_eq hh)⟩

end

end Papers.arxiv_2202_12942
