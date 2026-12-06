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
public import Papers.arxiv_2202_12942.LiebUncertainty
public import Papers.arxiv_2202_12942.LogUncertainty
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Genuine-Carrier Counterexamples for Section 4 Uncertainty Source Discrepancies

This module provides compiling, genuine-carrier counterexamples documenting the mathematical
discrepancies in Section 4 (`main.tex:502–595`) of `main.tex`
(`arXiv:2202.12942v1`, *"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid
Dar, Didar Urynbassarova, and Altyn Urynbassarova), under standard Lean axioms.

Every witness is constructed on genuine non-degenerate `L²(ℝ, ℂ)` and `𝓢(ℝ, ℂ)` carriers
(`Gabor.gaussianWindowLp`, `Gabor.Euclidean.gaussianWindowSchwartz`, indicator functions on
`[0, 1]`, and logarithmic Fourier-tail wavelets in `L²(ℝ, ℂ)`) satisfying all standing hypotheses
(`b ≠ 0`, `α > 0`), without relying on any totalized default values.

## Main declarations

* `counterexample_lieb_printed_constant`, `counterexample_lieb_neg_b_printed_step`
* `counterexample_log_window_not_schwartz`, `counterexample_log_qpwpt_not_integrable_L2`,
  `counterexample_log3_neg_b_jacobian`

## Source correspondence

Corresponds to the Section 4 discrepancies recorded in `README.md#formalization-notes` for
`main.tex` (`arXiv:2202.12942v1`):

* `\label{eqn leibs}` (`main.tex:504–506, 531`): `counterexample_lieb_printed_constant`,
  `counterexample_lieb_neg_b_printed_step`.
* `\label{log eqn}` (`main.tex:550–554, 562, 568`): `counterexample_log_window_not_schwartz`,
  `counterexample_log_qpwpt_not_integrable_L2`, `counterexample_log3_neg_b_jacobian`.

See `README.md#formalization-notes` for full prose descriptions and repaired theorem mappings.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

private lemma integral_norm_gaussianWindow_sq :
    (∫ u : ℝ, ‖Gabor.gaussianWindow u‖ ^ 2) = 1 := by
  have hsq : ‖Gabor.gaussianWindowLp‖ ^ 2 =
      ∫ u : ℝ, ‖(Gabor.gaussianWindowLp : ℝ → ℂ) u‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) Gabor.gaussianWindowLp).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun u ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)
  rw [Gabor.norm_gaussianWindowLp, one_pow] at hsq
  rw [hsq, Gabor.gaussianWindowLp_def]
  exact integral_congr_ae (Gabor.memLp_two_gaussianWindow.coeFn_toLp.symm.mono fun u hu ↦ by
    dsimp only at hu ⊢; rw [← hu])

/-! ### 9. Omitted `(2π)^{1/p}` Factor and Signed `b` in Lieb's Uncertainty Constant -/

/-- The printed constant `M_μ = (2π)^{-1/2} |b|^{1/2 - 1/p}` in Lieb's inequality fails at `p = 2`
on `ψ = f = Gabor.gaussianWindowLp` (`b = 1`, `α = 1`), where the phase-space integral equals `1`
while the printed upper bound evaluates to `(2π)⁻¹ < 1`. -/
theorem counterexample_lieb_printed_constant :
    let μ : QPFTParam := ⟨0, 1, 0, 0, 0, one_ne_zero⟩
    let gLp := Gabor.gaussianWindowLp
    ¬ ((∫ ξ : ℝ, ∫ β : ℝ, ‖qpwpt μ gLp gLp one_pos ξ β‖ ^ (2 : ℝ)) ≤
      (2 / (2 : ℝ)) *
        ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * |μ.b| ^ (1 / 2 - 1 / (2 : ℝ))) ^ (2 : ℝ) *
        (‖gLp‖ * ‖gLp‖) ^ (2 : ℝ)) := by
  intro μ gLp hle
  have hint : Integrable (fun q : ℝ × ℝ ↦ ‖qpwpt μ gLp gLp one_pos q.1 q.2‖ ^ (2 : ℝ))
      (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      integrable_rpow_norm_qpwpt μ gLp gLp one_pos le_rfl
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod] at hle
  have hlhs : (∫ q : ℝ × ℝ, ‖qpwpt μ gLp gLp one_pos q.1 q.2‖ ^ (2 : ℝ)) = 1 := by
    simp_rw [Real.rpow_two]
    rw [integral_norm_qpwpt_sq, Gabor.norm_gaussianWindowLp]
    norm_num
  rw [hlhs, Gabor.norm_gaussianWindowLp] at hle
  dsimp only [μ] at hle
  rw [abs_one, sub_self, Real.rpow_zero, mul_one, ← Real.rpow_mul Real.two_pi_pos.le,
    show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one] at hle
  have hpi : 2 * Real.pi > 1 := by linarith [Real.two_le_pi]
  have hlt : (2 * Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi
  linarith

/-- At `p = 2` and `b = -1 < 0` (`QPFTParam.classicalWPT`), the un-absoluted expression
`(2 / (2 * |b|)) * (b / (2π)) ^ 1 * (‖f‖ * ‖ψ‖) ^ 2` evaluates to `-1 / (2π) < 0 < 1`. -/
theorem counterexample_lieb_neg_b_printed_step :
    let μ := QPFTParam.classicalWPT
    let gLp := Gabor.gaussianWindowLp
    ¬ ((∫ ξ : ℝ, ∫ β : ℝ, ‖qpwpt μ gLp gLp one_pos ξ β‖ ^ (2 : ℝ)) ≤
      (2 / (2 * |μ.b|)) * (μ.b / (2 * Real.pi)) ^ (1 : ℕ) * (‖gLp‖ * ‖gLp‖) ^ (2 : ℝ)) := by
  intro μ gLp hle
  have hint : Integrable (fun q : ℝ × ℝ ↦ ‖qpwpt μ gLp gLp one_pos q.1 q.2‖ ^ (2 : ℝ))
      (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using
      integrable_rpow_norm_qpwpt μ gLp gLp one_pos le_rfl
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod] at hle
  have hlhs : (∫ q : ℝ × ℝ, ‖qpwpt μ gLp gLp one_pos q.1 q.2‖ ^ (2 : ℝ)) = 1 := by
    simp_rw [Real.rpow_two]
    rw [integral_norm_qpwpt_sq, Gabor.norm_gaussianWindowLp]
    norm_num
  rw [hlhs, Gabor.norm_gaussianWindowLp] at hle
  dsimp only [μ] at hle
  rw [QPFTParam.classicalWPT_b] at hle
  norm_num at hle
  have hneg : -1 / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) Real.two_pi_pos
  linarith

/-! ### 10. Non-Schwartz Window, Non-Integrable `L²` Log-Energy, and Signed Jacobian -/

/-- For the indicator wavelet `ψ = 1_{[0, 1]} ∈ L²(ℝ, ℂ)` and
`f = Gabor.Euclidean.gaussianWindowSchwartz ℝ ∈ 𝓢(ℝ, ℂ)`, the auxiliary windowed signal
`qpwptFourierWindowFun μ ψ f 0 1` has a jump discontinuity at `0` and therefore does not belong to
`𝓢(ℝ, ℂ)`. -/
theorem counterexample_log_window_not_schwartz :
    let μ : QPFTParam := ⟨0, 1, 0, 0, 0, one_ne_zero⟩
    let ψ : ℝ → ℂ := (Icc (0 : ℝ) 1).indicator fun _ ↦ 1
    let f : 𝓢(ℝ, ℂ) := Gabor.Euclidean.gaussianWindowSchwartz ℝ
    MemLp ψ 2 volume ∧
      ¬ Continuous (qpwptFourierWindowFun μ ψ f 0 1) ∧
      ¬ ∃ G : 𝓢(ℝ, ℂ), (G : ℝ → ℂ) = qpwptFourierWindowFun μ ψ f 0 1 := by
  intro μ ψ f
  have hψ_lp : MemLp ψ 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ)
      (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hnot_cont : ¬ Continuous (qpwptFourierWindowFun μ ψ f 0 1) := by
    intro hcont
    have htend := (hcont.continuousAt (x := 0)).tendsto
    have hseq : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have hlim := htend.comp hseq
    have hval_neg : ∀ n : ℕ,
        qpwptFourierWindowFun μ ψ f 0 1 (-((n : ℝ) + 1)⁻¹) = 0 := fun n ↦ by
      rw [qpwptFourierWindowFun_apply, dilateWavelet_apply, sub_zero, Real.sqrt_one,
        Complex.ofReal_one, inv_one, one_mul, div_one]
      have hnot_mem : -((n : ℝ) + 1)⁻¹ ∉ Icc (0 : ℝ) 1 := by
        rw [mem_Icc, not_and_or]; left; rw [not_le]
        exact neg_neg_of_pos (inv_pos.mpr (by positivity))
      dsimp only [ψ]
      rw [indicator_of_notMem hnot_mem, star_zero, mul_zero]
    have hval_zero : qpwptFourierWindowFun μ ψ f 0 1 0 = Gabor.gaussianWindow 0 := by
      rw [qpwptFourierWindowFun_apply, dilateWavelet_apply]
      have hmem0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hf0 : (f : ℝ → ℂ) 0 = Gabor.gaussianWindow 0 :=
        (congrFun (Gabor.Euclidean.coe_gaussianWindowSchwartz (E := ℝ)) 0).trans
          (Gabor.Euclidean.gaussianWindow_real 0)
      dsimp only [μ, ψ]
      rw [sub_zero, zero_div, indicator_of_mem hmem0, Real.sqrt_one, Complex.ofReal_one, inv_one,
        one_mul, star_one, mul_one, hf0]
      simp only [zero_mul, mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [Function.comp_def] at hlim
    simp_rw [hval_neg] at hlim
    have h0eq : (0 : ℂ) = Gabor.gaussianWindow 0 :=
      tendsto_nhds_unique tendsto_const_nhds (hval_zero ▸ hlim)
    exact Gabor.gaussianWindow_ne_zero 0 h0eq.symm
  refine ⟨hψ_lp, hnot_cont, ?_⟩
  rintro ⟨G, hG⟩
  exact hnot_cont (hG ▸ G.continuous)

private def logTailFreqFun : ℝ → ℂ :=
  (Ioi (Real.exp 1)).indicator fun ω ↦ (((Real.sqrt ω * Real.log ω)⁻¹ : ℝ) : ℂ)

private lemma measurable_logTailFreqFun : Measurable logTailFreqFun :=
  (Complex.measurable_ofReal.comp
    ((Real.continuous_sqrt.measurable.mul Real.measurable_log).inv)).indicator measurableSet_Ioi

private lemma memLp_logTailFreqFun : MemLp logTailFreqFun 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm measurable_logTailFreqFun.aestronglyMeasurable).mpr ?_
  have ha₀_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hIoi : IntegrableOn (fun ω : ℝ ↦ (ω * (Real.log ω) ^ 2)⁻¹) (Ioi (Real.exp 1)) volume := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun ω ↦ -(Real.log ω)⁻¹) (l := 0)
      (fun ω hω ↦ ?_) (fun ω hω ↦ ?_) ?_
    · have hω_pos : 0 < ω := ha₀_pos.trans_le hω
      have hlog_ge : 1 ≤ Real.log ω := by
        simpa only [Real.log_exp] using Real.log_le_log ha₀_pos hω
      have hd := ((Real.hasDerivAt_log hω_pos.ne').inv (by linarith)).neg
      refine hd.congr_deriv ?_
      field_simp [hω_pos.ne', (by linarith : Real.log ω ≠ 0)]
    · have hω_pos : 0 < ω := ha₀_pos.trans hω
      positivity
    · simpa only [Function.comp_def, neg_zero] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
  rw [← integrable_indicator_iff measurableSet_Ioi] at hIoi
  refine hIoi.congr (.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ Ioi (Real.exp 1)
  · have hω_Ioi : Real.exp 1 < ω := hω
    have hω_pos : 0 < ω := ha₀_pos.trans hω_Ioi
    have hlog_gt1 : 1 < Real.log ω := by
      simpa only [Real.log_exp] using Real.log_lt_log ha₀_pos hω_Ioi
    have hlog_pos : 0 < Real.log ω := zero_lt_one.trans hlog_gt1
    simp only [logTailFreqFun, indicator_of_mem hω, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) hlog_pos.le)),
      inv_pow, mul_pow, Real.sq_sqrt hω_pos.le]
  · simp [logTailFreqFun, indicator_of_notMem hω]

private def logTailWaveletLp : Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm (memLp_logTailFreqFun.toLp logTailFreqFun)

private lemma logTailWaveletLp_ne_zero : logTailWaveletLp ≠ 0 := by
  intro h0
  have hΦ0 : memLp_logTailFreqFun.toLp logTailFreqFun = 0 := by
    have h := congrArg (Lp.fourierTransformₗᵢ ℝ ℂ) h0
    rwa [logTailWaveletLp, LinearIsometryEquiv.apply_symm_apply, map_zero] at h
  have hae : logTailFreqFun =ᵐ[volume] (0 : ℝ → ℂ) := by
    refine memLp_logTailFreqFun.coeFn_toLp.symm.trans ?_
    rw [hΦ0]
    exact Lp.coeFn_zero _ _ _
  have hnull : volume {ω : ℝ | logTailFreqFun ω ≠ 0} = 0 := mem_ae_iff.mp hae
  have hsub : Ioc (Real.exp 1) (Real.exp 1 + 1) ⊆ {ω : ℝ | logTailFreqFun ω ≠ 0} := by
    intro ω hω
    have hω_Ioi : ω ∈ Ioi (Real.exp 1) := hω.1
    have hω_pos : 0 < ω := (Real.exp_pos 1).trans hω.1
    have hlog_gt1 : 1 < Real.log ω := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hω.1
    have hlog_pos : 0 < Real.log ω := zero_lt_one.trans hlog_gt1
    simp only [Set.mem_ofPred_eq, logTailFreqFun, indicator_of_mem hω_Ioi, ne_eq,
      Complex.ofReal_eq_zero, inv_eq_zero]
    exact (mul_pos (Real.sqrt_pos.mpr hω_pos) hlog_pos).ne'
  have hle := measure_mono (μ := volume) hsub
  rw [hnull, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one] at hle
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

private lemma slice_qpwpt_logTailWaveletLp_ge {η : ℝ} (hη : Real.exp 1 < η) :
    (2 * Real.pi)⁻¹ * (‖Gabor.gaussianWindow 1‖ ^ 2 * (2 * η * (Real.log (2 * η)) ^ 2)⁻¹) ≤
      ∫ β : ℝ,
        ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos
          ((-2 * Real.pi) * η) β‖ ^ 2 := by
  have ha₀_gt_one : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have ha₀_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hη_pos : 0 < η := ha₀_pos.trans hη
  let Φ : Lp ℂ 2 (volume : Measure ℝ) := memLp_logTailFreqFun.toLp logTailFreqFun
  have hFT_ψ : Lp.fourierTransformₗᵢ ℝ ℂ logTailWaveletLp = Φ :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have hf_lp : (Gabor.Euclidean.gaussianWindowSchwartz ℝ).toLp 2 (μ := volume) =
      Gabor.gaussianWindowLp := by
    apply Lp.ext
    filter_upwards [(Gabor.Euclidean.gaussianWindowSchwartz ℝ).coeFn_toLp 2 volume,
      Gabor.coeFn_gaussianWindowLp] with t ht1 ht2
    rw [ht1, ht2]
    exact (congrFun (Gabor.Euclidean.coe_gaussianWindowSchwartz (E := ℝ)) t).trans
      (Gabor.Euclidean.gaussianWindow_real t)
  have hFT_f : Lp.fourierTransformₗᵢ ℝ ℂ Gabor.gaussianWindowLp = Gabor.gaussianWindowLp := by
    let fS : 𝓢(ℝ, ℂ) := Gabor.Euclidean.gaussianWindowSchwartz ℝ
    have h1 := SchwartzMap.toLp_fourier_eq fS
    have h2 : (𝓕 fS : 𝓢(ℝ, ℂ)) = fS := by
      ext ω
      have hc : ∀ u : ℝ, (fS : ℝ → ℂ) u = Gabor.gaussianWindow u := fun u ↦
        (congrFun (Gabor.Euclidean.coe_gaussianWindowSchwartz (E := ℝ)) u).trans
          (Gabor.Euclidean.gaussianWindow_real u)
      rw [SchwartzMap.fourier_coe, show (fS : ℝ → ℂ) = Gabor.gaussianWindow from funext hc,
        Gabor.fourier_gaussianWindow]
    rwa [h2, hf_lp] at h1
  have hdil_ψ : dilateWaveletLp 1 one_pos logTailWaveletLp = logTailWaveletLp := by
    apply Lp.ext
    filter_upwards [coeFn_dilateWaveletLp 1 one_pos logTailWaveletLp] with t ht
    rw [ht, dilateWavelet_apply, Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul, div_one]
  have hchirp_f : qpwptChirpSignalLp QPFTParam.fourier Gabor.gaussianWindowLp =
      qpftConst (-1) • Gabor.gaussianWindowLp := by
    apply Lp.ext
    filter_upwards [coeFn_qpwptChirpSignalLp QPFTParam.fourier Gabor.gaussianWindowLp,
      Lp.coeFn_smul (qpftConst (-1)) Gabor.gaussianWindowLp] with t ht1 ht2
    rw [ht1, qpwptChirpSignalFun_apply, ht2, Pi.smul_apply, smul_eq_mul]
    simp [QPFTParam.fourier_a, QPFTParam.fourier_b, QPFTParam.fourier_d]
  have hpt_norm : ∀ β : ℝ,
      ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos
          ((-2 * Real.pi) * η) β‖ ^ 2 =
        (2 * Real.pi)⁻¹ *
          ‖Gabor.Euclidean.stft Φ Gabor.gaussianWindowLp (-η) (-β)‖ ^ 2 := fun β ↦ by
    have hn := norm_qpwpt_eq_norm_stft QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp
      one_pos ((-2 * Real.pi) * η) β
    rw [hdil_ψ, hchirp_f, Gabor.Euclidean.stft_smul_right, norm_mul, norm_qpftConst] at hn
    have harg : -QPFTParam.fourier.b * ((-2 * Real.pi) * η) / (2 * Real.pi) = -η := by
      rw [QPFTParam.fourier_b]; field_simp [Real.two_pi_pos.ne']
    rw [harg] at hn
    have hft := Gabor.Euclidean.norm_stft_fourierTransform logTailWaveletLp
      Gabor.gaussianWindowLp (-η) (-β)
    rw [neg_neg, hFT_ψ, hFT_f] at hft
    rw [hn, ← hft, mul_pow, show |(-1 : ℝ)| = 1 by norm_num,
      Real.sq_sqrt (by positivity), one_div]
  simp_rw [hpt_norm]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let Ψ : ℝ → ℂ := fun ω ↦ Gabor.gaussianWindow ω * star (logTailFreqFun (ω + η))
  have hΦ₀_shift : MemLp (fun ω : ℝ ↦ star (logTailFreqFun (ω + η))) 2 volume :=
    (memLp_logTailFreqFun.comp_measurePreserving (measurePreserving_add_right volume η)).star
  have hΨ₁ : Integrable Ψ volume :=
    Gabor.memLp_two_gaussianWindow.integrable_mul hΦ₀_shift
  have hΨ₂ : MemLp Ψ 2 volume := by
    refine (hΦ₀_shift.const_smul (((2 : ℝ) ^ ((Module.finrank ℝ ℝ : ℝ) / 4) : ℝ) : ℂ)).mono
      (Gabor.continuous_gaussianWindow.aestronglyMeasurable.mul hΦ₀_shift.aestronglyMeasurable)
      (.of_forall fun ω ↦ ?_)
    dsimp only [Ψ, Pi.smul_apply]
    rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), ← Gabor.Euclidean.gaussianWindow_real]
    exact mul_le_mul_of_nonneg_right (Gabor.Euclidean.norm_gaussianWindow_le ω) (norm_nonneg _)
  have hstft_eq : ∀ β : ℝ, Gabor.Euclidean.stft Φ Gabor.gaussianWindowLp (-η) (-β) =
      𝓕 Ψ (-β) := fun β ↦ by
    rw [show Φ = memLp_logTailFreqFun.toLp logTailFreqFun from rfl, Gabor.gaussianWindowLp_def,
      Gabor.Euclidean.stft_toLp_eq_stftFun memLp_logTailFreqFun Gabor.memLp_two_gaussianWindow,
      Gabor.Euclidean.stftFun_eq_fourier]
    have hfun : (fun x : ℝ ↦ Gabor.gaussianWindow x * star (logTailFreqFun (x - -η))) = Ψ := by
      ext ω; dsimp only [Ψ]; rw [sub_neg_eq_add]
    rw [hfun]
  have hplanch : (∫ β : ℝ, ‖Gabor.Euclidean.stft Φ Gabor.gaussianWindowLp (-η) (-β)‖ ^ 2) =
      ∫ ω : ℝ, ‖Ψ ω‖ ^ 2 := by
    simp_rw [hstft_eq]
    rw [MeasureTheory.integral_neg_eq_self (fun β : ℝ ↦ ‖𝓕 Ψ β‖ ^ 2)]
    have hcoe : (⇑(Lp.fourierTransformₗᵢ ℝ ℂ (hΨ₂.toLp Ψ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 Ψ :=
      hΨ₁.coeFn_fourier_toLp hΨ₂
    have h1 : (∫ β : ℝ, ‖𝓕 Ψ β‖ ^ 2) =
        ∫ β : ℝ, ‖(Lp.fourierTransformₗᵢ ℝ ℂ (hΨ₂.toLp Ψ) : ℝ → ℂ) β‖ ^ 2 :=
      integral_congr_ae (hcoe.symm.mono fun β hβ ↦ by dsimp only at hβ ⊢; rw [hβ])
    have hlp_sq : ∀ u : Lp ℂ 2 (volume : Measure ℝ),
        ∫ x : ℝ, ‖(u : ℝ → ℂ) x‖ ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
      rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
        ← integral_re (L2.integrable_inner u u)]
      exact (integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))).symm
    have h2 : (∫ ω : ℝ, ‖Ψ ω‖ ^ 2) = ∫ ω : ℝ, ‖(hΨ₂.toLp Ψ : ℝ → ℂ) ω‖ ^ 2 :=
      integral_congr_ae (hΨ₂.coeFn_toLp.symm.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
    rw [h1, hlp_sq, h2, hlp_sq, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map]
  rw [hplanch]
  have hΨ_int : Integrable (fun ω : ℝ ↦ ‖Ψ ω‖ ^ 2) volume :=
    hΨ₂.integrable_norm_pow two_ne_zero
  have hrestrict : (∫ ω in Ioc (0 : ℝ) 1, ‖Ψ ω‖ ^ 2) ≤ ∫ ω : ℝ, ‖Ψ ω‖ ^ 2 :=
    setIntegral_le_integral hΨ_int (.of_forall fun _ ↦ sq_nonneg _)
  refine le_trans ?_ hrestrict
  have hconst_le : ∀ ω ∈ Ioc (0 : ℝ) 1,
      ‖Gabor.gaussianWindow 1‖ ^ 2 * (2 * η * (Real.log (2 * η)) ^ 2)⁻¹ ≤ ‖Ψ ω‖ ^ 2 := by
    intro ω hω
    have hω_gt : Real.exp 1 < ω + η := by linarith [hω.1]
    have hω_Ioi : ω + η ∈ Ioi (Real.exp 1) := hω_gt
    have hω_le : ω + η ≤ 2 * η := by linarith [hω.2, ha₀_gt_one]
    have hωη_pos : 0 < ω + η := by linarith [hω.1, hη_pos]
    have hlog_gt1 : 1 < Real.log (ω + η) := by
      simpa only [Real.log_exp] using Real.log_lt_log ha₀_pos hω_gt
    have hlog_pos : 0 < Real.log (ω + η) := zero_lt_one.trans hlog_gt1
    have hlog_le : Real.log (ω + η) ≤ Real.log (2 * η) :=
      Real.log_le_log hωη_pos hω_le
    have hlog2η_pos : 0 < Real.log (2 * η) := hlog_pos.trans_le hlog_le
    have hg_ge : ‖Gabor.gaussianWindow 1‖ ≤ ‖Gabor.gaussianWindow ω‖ := by
      rw [← Gabor.Euclidean.gaussianWindow_real, ← Gabor.Euclidean.gaussianWindow_real,
        Gabor.Euclidean.norm_gaussianWindow, Gabor.Euclidean.norm_gaussianWindow]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have hω2 : ω ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hω.1, abs_one]; exact hω.2)
      nlinarith [Real.pi_pos]
    have hΦ_ge : (2 * η * (Real.log (2 * η)) ^ 2)⁻¹ ≤ ‖star (logTailFreqFun (ω + η))‖ ^ 2 := by
      rw [norm_star]
      simp only [logTailFreqFun, indicator_of_mem hω_Ioi, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) hlog_pos.le)),
        inv_pow, mul_pow, Real.sq_sqrt hωη_pos.le]
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      exact mul_le_mul hω_le (pow_le_pow_left₀ hlog_pos.le hlog_le 2)
        (sq_nonneg _) (by positivity)
    dsimp only [Ψ]
    rw [norm_mul, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg_ge 2) hΦ_ge (by positivity)
      (sq_nonneg _)
  have hint_const : IntegrableOn
      (fun _ : ℝ ↦ ‖Gabor.gaussianWindow 1‖ ^ 2 * (2 * η * (Real.log (2 * η)) ^ 2)⁻¹)
      (Ioc 0 1) volume := by
    rw [integrableOn_const_iff]; right; rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hmono := setIntegral_mono_on hint_const hΨ_int.integrableOn measurableSet_Ioc hconst_le
  rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul] at hmono
  exact hmono

private lemma lintegral_log_qpwpt_logTailWaveletLp :
    ∫⁻ q : ℝ × ℝ, ENNReal.ofReal
      (Real.log |q.1| *
        ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos q.1 q.2‖ ^ 2) =
      ⊤ := by
  let a₀ : ℝ := Real.exp 1
  let b₀ : ℝ := Real.exp 2
  have ha₀_gt_one : 1 < a₀ := Real.one_lt_exp_iff.mpr one_pos
  have ha₀_pos : 0 < a₀ := zero_lt_one.trans ha₀_gt_one
  have hb₀_gt_a₀ : a₀ < b₀ := Real.exp_lt_exp.mpr one_lt_two
  by_contra hne_top
  let F : ℝ × ℝ → ℝ := fun q ↦
    Real.log |q.1| *
      ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos q.1 q.2‖ ^ 2
  have hF_meas : Measurable F :=
    (Real.measurable_log.comp (continuous_abs.measurable.comp measurable_fst)).mul
      ((((continuous_qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp
        one_pos).norm).pow 2).measurable)
  have hint_pos : Integrable (fun q : ℝ × ℝ ↦ max 0 (F q)) (volume : Measure (ℝ × ℝ)) := by
    refine ⟨(measurable_const.max hF_meas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hen : (fun q : ℝ × ℝ ↦ ‖max 0 (F q)‖ₑ) = fun q : ℝ × ℝ ↦ ENNReal.ofReal (F q) := by
      ext q
      rw [Real.eNorm_eq_ofReal (le_max_left 0 (F q))]
      by_cases hq : 0 ≤ F q
      · rw [max_eq_right hq]
      · have hle : F q ≤ 0 := le_of_not_ge hq
        rw [max_eq_left hle, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hle]
    rw [hen]
    exact lt_top_iff_ne_top.mpr hne_top
  have hp : Integrable (fun q : ℝ × ℝ ↦ max 0 (F q)) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using hint_pos
  have hξ_int := hp.integral_prod_left
  have hη_int := (hξ_int.comp_mul_left' (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
    Real.pi_ne_zero)).integrableOn (s := Ioi a₀)
  let K₀ : ℝ := (2 * Real.pi)⁻¹ * (‖Gabor.gaussianWindow 1‖ ^ 2 / 2)
  have hK₀_pos : 0 < K₀ := by
    have hg1 : 0 < ‖Gabor.gaussianWindow 1‖ := norm_pos_iff.mpr (Gabor.gaussianWindow_ne_zero 1)
    dsimp only [K₀]; positivity
  have hdiv_int : IntegrableOn (fun η : ℝ ↦ K₀ * (η * Real.log (2 * η))⁻¹) (Ioi a₀) volume := by
    have hmeas : Measurable (fun η : ℝ ↦ K₀ * (η * Real.log (2 * η))⁻¹) :=
      measurable_const.mul ((measurable_id.mul
        (Real.measurable_log.comp (measurable_const.mul measurable_id))).inv)
    refine hη_int.mono' hmeas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with η hη
    have hη' : a₀ < η := hη
    have hη_pos : 0 < η := ha₀_pos.trans hη'
    have h2η_gt1 : 1 < 2 * η := by linarith [ha₀_gt_one, hη']
    have hlog2η_pos : 0 < Real.log (2 * η) := Real.log_pos h2η_gt1
    have h2pi_gt : 2 * η ≤ |(-2 * Real.pi) * η| := by
      rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
        abs_of_pos Real.pi_pos, abs_of_pos hη_pos]
      nlinarith [Real.two_le_pi]
    have hlog_ge : Real.log (2 * η) ≤ Real.log |(-2 * Real.pi) * η| :=
      Real.log_le_log (by positivity) h2pi_gt
    have hlog_ξ_pos : 0 ≤ Real.log |(-2 * Real.pi) * η| := hlog2η_pos.le.trans hlog_ge
    have hmax_eq : (fun β : ℝ ↦ max 0 (F ((-2 * Real.pi) * η, β))) =
        fun β : ℝ ↦ Real.log |(-2 * Real.pi) * η| *
          ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos
            ((-2 * Real.pi) * η) β‖ ^ 2 := by
      ext β
      exact max_eq_right (mul_nonneg hlog_ξ_pos (sq_nonneg _))
    have hpull : (∫ β : ℝ, max 0 (F ((-2 * Real.pi) * η, β))) =
        Real.log |(-2 * Real.pi) * η| *
          ∫ β : ℝ,
            ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos
              ((-2 * Real.pi) * η) β‖ ^ 2 := by
      rw [hmax_eq]
      exact integral_const_mul _ _
    rw [Real.norm_of_nonneg (by positivity), hpull]
    have hsl := slice_qpwpt_logTailWaveletLp_ge hη'
    have halg : K₀ * (η * Real.log (2 * η))⁻¹ =
        Real.log (2 * η) * ((2 * Real.pi)⁻¹ *
          (‖Gabor.gaussianWindow 1‖ ^ 2 * (2 * η * (Real.log (2 * η)) ^ 2)⁻¹)) := by
      dsimp only [K₀]
      field_simp [Real.two_pi_pos.ne', hη_pos.ne', hlog2η_pos.ne']
    rw [halg]
    exact mul_le_mul hlog_ge hsl (by positivity) hlog_ξ_pos
  have hinv_int : IntegrableOn (fun η : ℝ ↦ (η * Real.log (2 * η))⁻¹) (Ioi a₀) volume := by
    have h := hdiv_int.const_mul K₀⁻¹
    simpa only [IntegrableOn, inv_mul_cancel_left₀ hK₀_pos.ne'] using h
  let M : ℝ := ∫ η in Ioi a₀, (η * Real.log (2 * η))⁻¹
  let R : ℝ := Real.exp (Real.exp (M + Real.log (Real.log (2 * b₀)) + 1))
  have hlog2b_gt1 : 1 < Real.log (2 * b₀) := by
    dsimp only [b₀]
    rw [Real.log_mul two_ne_zero (Real.exp_pos 2).ne', Real.log_exp]
    linarith [Real.log_pos one_lt_two]
  have hR_gt : b₀ < R := by
    have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun η hη ↦ by
      have hη' : a₀ < η := hη
      have hη_pos : 0 < η := ha₀_pos.trans hη'
      have hlog_pos' : 0 < Real.log (2 * η) := Real.log_pos (by linarith [ha₀_gt_one, hη'])
      positivity
    have hu : 1 < M + Real.log (Real.log (2 * b₀)) + 1 := by
      linarith [Real.log_pos hlog2b_gt1]
    have hexp2 : 2 < Real.exp (M + Real.log (Real.log (2 * b₀)) + 1) := by
      linarith [Real.add_one_le_exp (M + Real.log (Real.log (2 * b₀)) + 1)]
    exact Real.exp_lt_exp.mpr hexp2
  have hsub_Icc : uIcc b₀ R ⊆ Ioi a₀ := by
    rw [uIcc_of_le hR_gt.le]
    exact fun η hη ↦ hb₀_gt_a₀.trans_le hη.1
  have hsub_Ioc : Ioc b₀ R ⊆ Ioi a₀ := fun η hη ↦ hb₀_gt_a₀.trans hη.1
  have hftc : ∫ η in b₀..R, (η * Real.log (2 * η))⁻¹ =
      Real.log (Real.log (2 * R)) - Real.log (Real.log (2 * b₀)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun η ↦ Real.log (Real.log (2 * η))) (fun η hη ↦ ?_)
      (hinv_int.mono_set hsub_Icc).intervalIntegrable
    have hη_a₀ : a₀ < η := hsub_Icc hη
    have hη_pos : 0 < η := ha₀_pos.trans hη_a₀
    have h2η_gt1 : 1 < 2 * η := by linarith [ha₀_gt_one, hη_a₀]
    have hlog_pos : 0 < Real.log (2 * η) := Real.log_pos h2η_gt1
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 η := by
      simpa using (hasDerivAt_id η).const_mul 2
    have hd2 := (hd1.log (by positivity)).log hlog_pos.ne'
    refine hd2.congr_deriv ?_
    field_simp [hη_pos.ne', hlog_pos.ne']
  have hle_M : ∫ η in b₀..R, (η * Real.log (2 * η))⁻¹ ≤ M := by
    rw [intervalIntegral.integral_of_le hR_gt.le]
    exact setIntegral_mono_set hinv_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun η hη ↦ by
        have hη' : a₀ < η := hη
        have hη_pos : 0 < η := ha₀_pos.trans hη'
        have hlog_pos : 0 < Real.log (2 * η) := Real.log_pos (by linarith [ha₀_gt_one, hη'])
        positivity)
      (Eventually.of_forall hsub_Ioc)
  have hlog2R : Real.log (Real.log (2 * R)) > M + Real.log (Real.log (2 * b₀)) + 1 := by
    have hR_pos : 0 < R := Real.exp_pos _
    have h1 : Real.exp (M + Real.log (Real.log (2 * b₀)) + 1) < Real.log (2 * R) := by
      dsimp only [R]
      rw [Real.log_mul two_ne_zero hR_pos.ne', Real.log_exp]
      linarith [Real.log_pos one_lt_two]
    have hexp_pos : 0 < Real.exp (M + Real.log (Real.log (2 * b₀)) + 1) := Real.exp_pos _
    have h2 := Real.log_lt_log hexp_pos h1
    rwa [Real.log_exp] at h2
  linarith

/-- There exists a nonzero wavelet `ψ ∈ L²(ℝ, ℂ)` such that for
`f = Gabor.Euclidean.gaussianWindowSchwartz ℝ ∈ 𝓢(ℝ, ℂ)`, the phase-space integrand
`(ξ, β) ↦ log |ξ| * ‖qpwpt QPFTParam.fourier ψ (f.toLp 2) one_pos ξ β‖ ^ 2` is not Lebesgue
integrable on `ℝ × ℝ` (its positive-part Lebesgue integral is `⊤`). -/
theorem counterexample_log_qpwpt_not_integrable_L2 :
    let μ := QPFTParam.fourier
    let f : 𝓢(ℝ, ℂ) := Gabor.Euclidean.gaussianWindowSchwartz ℝ
    ∃ ψ : Lp ℂ 2 (volume : Measure ℝ), ψ ≠ 0 ∧
      ∫⁻ q : ℝ × ℝ, ENNReal.ofReal
          (Real.log |q.1| * ‖qpwpt μ ψ (f.toLp 2) one_pos q.1 q.2‖ ^ 2) = ⊤ ∧
      ¬ Integrable
          (fun q : ℝ × ℝ ↦ Real.log |q.1| * ‖qpwpt μ ψ (f.toLp 2) one_pos q.1 q.2‖ ^ 2)
          (volume : Measure (ℝ × ℝ)) := by
  intro μ f
  have hf_lp : f.toLp 2 (μ := volume) = Gabor.gaussianWindowLp := by
    apply Lp.ext
    filter_upwards [f.coeFn_toLp 2 volume, Gabor.coeFn_gaussianWindowLp] with t ht1 ht2
    rw [ht1, ht2]
    exact (congrFun (Gabor.Euclidean.coe_gaussianWindowSchwartz (E := ℝ)) t).trans
      (Gabor.Euclidean.gaussianWindow_real t)
  refine ⟨logTailWaveletLp, logTailWaveletLp_ne_zero, ?_, ?_⟩
  · rw [hf_lp]; exact lintegral_log_qpwpt_logTailWaveletLp
  · rw [hf_lp]
    intro hint
    have hlt : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal
        (Real.log |q.1| *
          ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos q.1 q.2‖ ^ 2) <
        ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) hint.2
      dsimp only [μ]
      have h1 := ENNReal.ofReal_le_ofReal (Real.le_norm_self
        (Real.log |q.1| *
          ‖qpwpt QPFTParam.fourier logTailWaveletLp Gabor.gaussianWindowLp one_pos q.1 q.2‖ ^ 2))
      rwa [← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm] at h1
    exact hlt.ne lintegral_log_qpwpt_logTailWaveletLp

/-- Using `b` instead of `|b|` in the frequency scaling step of Beckner's logarithmic uncertainty
proof fails for `b = -1 < 0` on the dilated Schwartz Gaussian
`MeasureTheory.scaleCLE (Real.exp (-5)) _ (Gabor.Euclidean.gaussianWindowSchwartz ℝ)`. -/
theorem counterexample_log3_neg_b_jacobian :
    let s : ℝ := Real.exp (-5)
    let hs : s ≠ 0 := (Real.exp_pos (-5)).ne'
    let g : 𝓢(ℝ, ℂ) := MeasureTheory.scaleCLE s hs (Gabor.Euclidean.gaussianWindowSchwartz ℝ)
    let b : ℝ := -1
    ¬ ((deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log Real.pi) *
        (∫ t : ℝ, ‖g t‖ ^ 2) ≤
      (∫ t : ℝ, Real.log |t| * ‖g t‖ ^ 2) +
        b * ∫ ξ : ℝ, Real.log |b * ξ| * ‖paperFourier g (b * ξ)‖ ^ 2) := by
  intro s hs g b hle
  let g₀ : 𝓢(ℝ, ℂ) := Gabor.Euclidean.gaussianWindowSchwartz ℝ
  have hs_pos : 0 < s := Real.exp_pos (-5)
  have hg₀_coe : ∀ t : ℝ, (g₀ : ℝ → ℂ) t = Gabor.gaussianWindow t := fun t ↦
    (congrFun (Gabor.Euclidean.coe_gaussianWindowSchwartz (E := ℝ)) t).trans
      (Gabor.Euclidean.gaussianWindow_real t)
  have hg₀_sq : (∫ u : ℝ, ‖g₀ u‖ ^ 2) = 1 := by
    simp_rw [hg₀_coe]; exact integral_norm_gaussianWindow_sq
  have hg_norm_sq : ∀ t : ℝ, ‖g t‖ ^ 2 = s⁻¹ * ‖g₀ (s⁻¹ * t)‖ ^ 2 := fun t ↦ by
    change ‖MeasureTheory.scaleCLE s hs g₀ t‖ ^ 2 = s⁻¹ * ‖g₀ (s⁻¹ * t)‖ ^ 2
    rw [MeasureTheory.scaleCLE_apply, abs_of_pos hs_pos, Real.rpow_neg hs_pos.le,
      ← Real.sqrt_eq_rpow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt hs_pos.le, div_eq_inv_mul]
  have hg_sq : (∫ t : ℝ, ‖g t‖ ^ 2) = 1 := by
    simp_rw [hg_norm_sq]
    rw [integral_const_mul]
    have hsc := Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖g₀ u‖ ^ 2) s⁻¹
    rw [inv_inv, abs_of_pos hs_pos, smul_eq_mul] at hsc
    rw [hsc, ← mul_assoc, inv_mul_cancel₀ hs, one_mul, hg₀_sq]
  have hFg : ∀ ω : ℝ, 𝓕 (g : ℝ → ℂ) ω = ((Real.sqrt s : ℝ) : ℂ) * g₀ (s * ω) := fun ω ↦ by
    have hfun : (g : ℝ → ℂ) = fun t ↦ ((Real.sqrt s)⁻¹ : ℂ) * Gabor.gaussianWindow (s⁻¹ * t) := by
      ext t; change MeasureTheory.scaleCLE s hs g₀ t = _
      rw [MeasureTheory.scaleCLE_apply, abs_of_pos hs_pos, Real.rpow_neg hs_pos.le,
        ← Real.sqrt_eq_rpow, Complex.ofReal_inv, div_eq_inv_mul, ← hg₀_coe]
    rw [hfun, Real.fourier_eq']
    have hrew : (∫ v : ℝ, Complex.exp (((-2 * Real.pi * ⟪v, ω⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          (((Real.sqrt s)⁻¹ : ℂ) * Gabor.gaussianWindow (s⁻¹ * v))) =
        ∫ v : ℝ, ((Real.sqrt s)⁻¹ : ℂ) * (Complex.exp (((-2 * Real.pi *
          ⟪s⁻¹ * v, s * ω⟫_ℝ : ℝ) : ℂ) * Complex.I) • Gabor.gaussianWindow (s⁻¹ * v)) := by
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, RCLike.inner_apply, conj_trivial,
        RCLike.inner_apply, conj_trivial]
      have hmul_s : s * ω * (s⁻¹ * v) = ω * v := by field_simp [hs]
      rw [hmul_s]; ring
    rw [hrew, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ((Real.sqrt s)⁻¹ : ℂ) *
        (Complex.exp (((-2 * Real.pi * ⟪u, s * ω⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          Gabor.gaussianWindow u)) s⁻¹,
      inv_inv, abs_of_pos hs_pos, Complex.real_smul, integral_const_mul, ← Real.fourier_eq',
      Gabor.fourier_gaussianWindow, ← hg₀_coe, ← mul_assoc]
    congr 1
    have hr : s * (Real.sqrt s)⁻¹ = Real.sqrt s := by
      have hsr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      calc s * (Real.sqrt s)⁻¹ = (Real.sqrt s * Real.sqrt s) * (Real.sqrt s)⁻¹ := by
            rw [Real.mul_self_sqrt hs_pos.le]
        _ = Real.sqrt s := by field_simp [hsr]
    exact_mod_cast hr
  set It : ℝ := ∫ u : ℝ, Real.log |u| * ‖g₀ u‖ ^ 2
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hg₀_sq_int : Integrable (fun u : ℝ ↦ ‖g₀ u‖ ^ 2) volume :=
    (g₀.memLp 2 volume).integrable_norm_pow two_ne_zero
  have hg₀_log_int : Integrable (fun u : ℝ ↦ Real.log |u| * ‖g₀ u‖ ^ 2) volume :=
    SchwartzMap.integrable_log_abs_mul_norm_sq_real g₀
  have hspat : (∫ t : ℝ, Real.log |t| * ‖g t‖ ^ 2) = -5 + It := by
    have hsc := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ s⁻¹ * (Real.log |s * u| * ‖g₀ u‖ ^ 2)) s⁻¹
    rw [inv_inv, abs_of_pos hs_pos, smul_eq_mul] at hsc
    have h1 : (∫ t : ℝ, Real.log |t| * ‖g t‖ ^ 2) =
        ∫ t : ℝ, s⁻¹ * (Real.log |s * (s⁻¹ * t)| * ‖g₀ (s⁻¹ * t)‖ ^ 2) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only; rw [hg_norm_sq t, mul_inv_cancel_left₀ hs]; ring
    rw [h1, hsc, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    have hae : (fun u : ℝ ↦ Real.log |s * u| * ‖g₀ u‖ ^ 2) =ᵐ[volume]
        fun u : ℝ ↦ (-5 : ℝ) * ‖g₀ u‖ ^ 2 + Real.log |u| * ‖g₀ u‖ ^ 2 := by
      filter_upwards [hzero] with u hu
      rw [abs_mul, abs_of_pos hs_pos, Real.log_mul hs (abs_ne_zero.mpr hu),
        show Real.log s = -5 by dsimp only [s]; rw [Real.log_exp]]
      ring
    rw [integral_congr_ae hae, integral_add (hg₀_sq_int.const_mul _) hg₀_log_int,
      integral_const_mul, hg₀_sq, mul_one]
  have hfreq : (∫ ξ : ℝ, Real.log |b * ξ| * ‖paperFourier g (b * ξ)‖ ^ 2) =
      5 + Real.log (2 * Real.pi) + It := by
    have hneg_eq : (∫ ξ : ℝ, Real.log |b * ξ| * ‖paperFourier g (b * ξ)‖ ^ 2) =
        ∫ η : ℝ, Real.log |η| * ‖paperFourier g η‖ ^ 2 := by
      dsimp only [b]
      simpa only [neg_one_mul] using
        MeasureTheory.integral_neg_eq_self (μ := volume)
          (fun η : ℝ ↦ Real.log |η| * ‖paperFourier g η‖ ^ 2)
    rw [hneg_eq]
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hsc1 := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ((2 * Real.pi)⁻¹ * s) * (Real.log |(2 * Real.pi / s) * u| * ‖g₀ u‖ ^ 2))
      (s / (2 * Real.pi))
    have habs : |(s / (2 * Real.pi))⁻¹| = (2 * Real.pi) / s := by
      rw [inv_div, abs_div, abs_of_pos Real.two_pi_pos, abs_of_pos hs_pos]
    rw [habs, smul_eq_mul] at hsc1
    have hpt : (∫ η : ℝ, Real.log |η| * ‖paperFourier g η‖ ^ 2) =
        ∫ η : ℝ, ((2 * Real.pi)⁻¹ * s) *
          (Real.log |(2 * Real.pi / s) * ((s / (2 * Real.pi)) * η)| *
            ‖g₀ ((s / (2 * Real.pi)) * η)‖ ^ 2) := by
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      have hcancel : (2 * Real.pi / s) * ((s / (2 * Real.pi)) * η) = η := by
        field_simp [hs, h2pi_ne]
      rw [hcancel, paperFourier_eq_fourier, show η / (2 * Real.pi) = (2 * Real.pi)⁻¹ * η by ring,
        hFg, show s * ((2 * Real.pi)⁻¹ * η) = (s / (2 * Real.pi)) * η by ring,
        norm_mul, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt Real.two_pi_pos.le, Real.sq_sqrt hs_pos.le]
      ring
    rw [hpt, hsc1, integral_const_mul, ← mul_assoc]
    have hprod1 : (2 * Real.pi) / s * ((2 * Real.pi)⁻¹ * s) = 1 := by field_simp [hs, h2pi_ne]
    rw [hprod1, one_mul]
    have hae : (fun u : ℝ ↦ Real.log |(2 * Real.pi / s) * u| * ‖g₀ u‖ ^ 2) =ᵐ[volume]
        fun u : ℝ ↦ (Real.log (2 * Real.pi) + 5) * ‖g₀ u‖ ^ 2 + Real.log |u| * ‖g₀ u‖ ^ 2 := by
      filter_upwards [hzero] with u hu
      have hquot_pos : 0 < 2 * Real.pi / s := div_pos Real.two_pi_pos hs_pos
      rw [abs_mul, abs_of_pos hquot_pos, Real.log_mul hquot_pos.ne' (abs_ne_zero.mpr hu),
        Real.log_div h2pi_ne hs, show Real.log s = -5 by dsimp only [s]; rw [Real.log_exp]]
      ring
    rw [integral_congr_ae hae, integral_add (hg₀_sq_int.const_mul _) hg₀_log_int,
      integral_const_mul, hg₀_sq, mul_one]
    ring
  rw [hg_sq, mul_one, hspat, hfreq, Real.deriv_Gamma_div_Gamma_one_fourth,
    Complex.re_digamma_one_fourth] at hle
  dsimp only [b] at hle
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hgamma : Real.eulerMascheroniConstant < 1 :=
    Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero] at hle
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

end

end Papers.arxiv_2202_12942
