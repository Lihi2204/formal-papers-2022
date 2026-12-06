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

public import PaperLib.Analysis.Gabor.LiebUncertainty
public import Papers.arxiv_2202_12942.QPWPT

/-!
# Lieb's $L^p$ Uncertainty Principle and Fourier Bridge for the QP-WPT

This module formalizes Lieb's sharp phase-space $L^p$ uncertainty inequality and the pointwise
Fourier-transform factorization of the quadratic-phase wave packet transform (QP-WPT) in Section 4
(`\label{sec 4}`, `main.tex:502–548`) of `main.tex`
(`arXiv:2202.12942v1`), *"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid
Dar, Didar Urynbassarova, and Altyn Urynbassarova, under standard Lean axioms.

## Main declarations

* Lieb's $L^p$ uncertainty principle: `integrable_rpow_norm_qpwpt`, `memLp_qpwpt_of_two_le`,
  `integral_rpow_norm_qpwpt_le`, `integral_integral_rpow_norm_qpwpt_le`,
  `integral_integral_rpow_norm_qpwpt_le'`, `integral_rpow_norm_qpwpt_gaussian_two_eq`.
* Relation between the QP-WPT and the angular-frequency Fourier transform:
  `qpwptFourierWindowFun`, `qpwptFourierWindowFun_def`, `qpwptFourierWindowFun_apply`,
  `qpwptFun_eq_paperFourier`, `norm_qpwptFun_sq_eq_norm_paperFourier_sq`.

## Source correspondence

Corresponds to Section 4 (`\label{sec 4}`, `main.tex:502–548`) of
`main.tex` (`arXiv:2202.12942v1`):

* Theorem 4.1 (`\label{eqn leibs}`, `main.tex:502–535`): `integrable_rpow_norm_qpwpt`,
  `memLp_qpwpt_of_two_le`, `integral_rpow_norm_qpwpt_le`, `integral_integral_rpow_norm_qpwpt_le`,
  `integral_integral_rpow_norm_qpwpt_le'`, `integral_rpow_norm_qpwpt_gaussian_two_eq`.
* Lemma 4.1 (`\label{rel ft}`, `\eqref{g}`, `main.tex:536–548`): `qpwptFourierWindowFun`,
  `qpwptFun_eq_paperFourier`, `norm_qpwptFun_sq_eq_norm_paperFourier_sq`.

See `README.md#formalization-notes` for details on the angular-frequency Jacobian factor `2π`
in Eq. (4.2) and Theorem 4.1 / Eq. (4.1) (`M_μ = (2π)^{1/p - 1/2} |b|^{1/2 - 1/p}`), as well as
complex conjugation in Eq. (4.7) and the frequency sign `-b ξ` in Lemma 4.1.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform ComplexConjugate Complex

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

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

/-! ### Lieb's $L^p$ Uncertainty Principle -/

private lemma lieb_qpwpt_const_eq_half (μ : QPFTParam) {p : ℝ} (hp0 : 0 < p) (nf nψ : ℝ)
    (hnf : 0 ≤ nf) (hnψ : 0 ≤ nψ) :
    ((2 * Real.pi) / |μ.b|) *
        ((2 / p) * (nψ * (Real.sqrt (|μ.b| / (2 * Real.pi)) * nf)) ^ p) =
      (4 * Real.pi / (p * |μ.b|)) * (|μ.b| / (2 * Real.pi)) ^ (p / 2) * (nf * nψ) ^ p := by
  have hb_pos : 0 < |μ.b| := abs_pos.mpr μ.hb
  have hquot_nn : 0 ≤ |μ.b| / (2 * Real.pi) := div_nonneg hb_pos.le Real.two_pi_pos.le
  rw [show nψ * (Real.sqrt (|μ.b| / (2 * Real.pi)) * nf) =
      Real.sqrt (|μ.b| / (2 * Real.pi)) * (nf * nψ) by ring,
    Real.mul_rpow (Real.sqrt_nonneg _) (mul_nonneg hnf hnψ),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hquot_nn, one_div_mul_eq_div]
  field_simp [hb_pos.ne', hp0.ne']
  ring

private lemma lieb_qpwpt_const_eq_main (μ : QPFTParam) {p : ℝ} (hp0 : 0 < p) :
    (4 * Real.pi / (p * |μ.b|)) * (|μ.b| / (2 * Real.pi)) ^ (p / 2) =
      (2 / p) * ((2 * Real.pi) ^ (1 / p - 1 / 2) * |μ.b| ^ (1 / 2 - 1 / p)) ^ p := by
  have hb_pos : 0 < |μ.b| := abs_pos.mpr μ.hb
  have hpi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [Real.mul_rpow (Real.rpow_nonneg hpi_pos.le _) (Real.rpow_nonneg hb_pos.le _),
    ← Real.rpow_mul hpi_pos.le, ← Real.rpow_mul hb_pos.le,
    Real.div_rpow hb_pos.le hpi_pos.le,
    show (1 / p - 1 / 2) * p = 1 - p / 2 by field_simp [hp0.ne'],
    show (1 / 2 - 1 / p) * p = p / 2 - 1 by field_simp [hp0.ne'],
    sub_eq_add_neg, sub_eq_add_neg, Real.rpow_add hpi_pos, Real.rpow_add hb_pos,
    Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg hpi_pos.le, div_eq_mul_inv]
  field_simp [hb_pos.ne', hp0.ne']
  norm_num

/-- Phase-space integrability of `‖qpwpt μ ψ f hα‖ ^ p` on `ℝ × ℝ` for `ψ, f ∈ L²(ℝ, ℂ)`, `α > 0`,
and `2 ≤ p < ∞`. -/
theorem integrable_rpow_norm_qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) {p : ℝ} (hp : 2 ≤ p) :
    Integrable (fun q : ℝ × ℝ ↦ ‖qpwpt μ ψ f hα q.1 q.2‖ ^ p) (volume : Measure (ℝ × ℝ)) := by
  have hstft := Gabor.Euclidean.integrable_rpow_norm_stft hp
    (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f)
  have hmeas_phi : Measurable (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1)) :=
    measurable_snd.prodMk ((measurable_const_mul _).comp measurable_fst)
  have hsmul := hstft.smul_measure (c := ENNReal.ofReal ((2 * Real.pi) / |μ.b|))
    ENNReal.ofReal_ne_top
  rw [← map_qpwptToStft_volume μ] at hsmul
  refine (hsmul.comp_measurable hmeas_phi).congr (.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [norm_qpwpt_eq_norm_stft,
    show (-μ.b / (2 * Real.pi)) * q.1 = -μ.b * q.1 / (2 * Real.pi) by ring]

/-- Phase-space `L^p(ℝ × ℝ)` membership of `qpwpt μ ψ f hα` for `ψ, f ∈ L²(ℝ, ℂ)`, `α > 0`, and
`2 ≤ p < ∞`. -/
theorem memLp_qpwpt_of_two_le (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) {p : ℝ} (hp : 2 ≤ p) :
    MemLp (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) (ENNReal.ofReal p)
      (volume : Measure (ℝ × ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
    (continuous_qpwpt μ ψ f hα).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hfin := (integrable_rpow_norm_qpwpt μ ψ f hα hp).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  have hpt : (fun q : ℝ × ℝ ↦ ‖qpwpt μ ψ f hα q.1 q.2‖ₑ ^ p) =
      fun q : ℝ × ℝ ↦ ‖‖qpwpt μ ψ f hα q.1 q.2‖ ^ p‖ₑ := by
    ext q
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hpt]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne

/-- Sharp Lieb phase-space `L^p` uncertainty inequality for the QP-WPT on `ℝ × ℝ`:
for `ψ, f ∈ L²(ℝ, ℂ)`, `α > 0`, and `2 ≤ p < ∞`,
`∫ q : ℝ × ℝ, ‖qpwpt μ ψ f hα q.1 q.2‖ ^ p ≤
  (2 / p) * ((2π)^{1/p - 1/2} * |μ.b|^{1/2 - 1/p}) ^ p * (‖f‖ * ‖ψ‖) ^ p`. -/
theorem integral_rpow_norm_qpwpt_le (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) {p : ℝ} (hp : 2 ≤ p) :
    (∫ q : ℝ × ℝ, ‖qpwpt μ ψ f hα q.1 q.2‖ ^ p) ≤
      (2 / p) * ((2 * Real.pi) ^ (1 / p - 1 / 2) * |μ.b| ^ (1 / 2 - 1 / p)) ^ p *
        (‖f‖ * ‖ψ‖) ^ p := by
  have hp0 : 0 < p := by linarith
  have hmeas_phi : Measurable (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1)) :=
    measurable_snd.prodMk ((measurable_const_mul _).comp measurable_fst)
  let G : ℝ × ℝ → ℝ := fun r ↦
    ‖Gabor.Euclidean.stft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) r.1 r.2‖ ^ p
  have hG_asm : AEStronglyMeasurable G
      (ENNReal.ofReal ((2 * Real.pi) / |μ.b|) • (volume : Measure (ℝ × ℝ))) :=
    (((Gabor.Euclidean.continuous_stft _ _).norm.rpow_const
      fun _ ↦ Or.inr hp0.le).aestronglyMeasurable).mono_ac Measure.smul_absolutelyContinuous
  have hmap := integral_map hmeas_phi.aemeasurable (μ := (volume : Measure (ℝ × ℝ))) (f := G)
  rw [map_qpwptToStft_volume μ] at hmap
  have heq_map := hmap hG_asm
  have hpos : 0 ≤ (2 * Real.pi) / |μ.b| := div_nonneg Real.two_pi_pos.le (abs_nonneg _)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hpos, smul_eq_mul] at heq_map
  have hlhs : (∫ q : ℝ × ℝ, ‖qpwpt μ ψ f hα q.1 q.2‖ ^ p) =
      ∫ q : ℝ × ℝ, G (q.2, (-μ.b / (2 * Real.pi)) * q.1) := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only [G]
    rw [norm_qpwpt_eq_norm_stft,
      show (-μ.b / (2 * Real.pi)) * q.1 = -μ.b * q.1 / (2 * Real.pi) by ring]
  rw [hlhs, ← heq_map]
  calc ((2 * Real.pi) / |μ.b|) * ∫ r : ℝ × ℝ, G r
      ≤ ((2 * Real.pi) / |μ.b|) * ((2 / p) *
          (‖dilateWaveletLp α hα ψ‖ * ‖qpwptChirpSignalLp μ f‖) ^ p) :=
        mul_le_mul_of_nonneg_left
          (Gabor.Euclidean.integral_rpow_norm_stft_le hp
            (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f)) hpos
    _ = (4 * Real.pi / (p * |μ.b|)) * (|μ.b| / (2 * Real.pi)) ^ (p / 2) * (‖f‖ * ‖ψ‖) ^ p := by
        rw [norm_dilateWaveletLp, norm_qpwptChirpSignalLp]
        exact lieb_qpwpt_const_eq_half μ hp0 ‖f‖ ‖ψ‖ (norm_nonneg _) (norm_nonneg _)
    _ = (2 / p) * ((2 * Real.pi) ^ (1 / p - 1 / 2) * |μ.b| ^ (1 / 2 - 1 / p)) ^ p *
          (‖f‖ * ‖ψ‖) ^ p := by
        rw [lieb_qpwpt_const_eq_main μ hp0]

/-- Iterated-integral form of Lieb's phase-space `L^p` uncertainty inequality for the QP-WPT:
for `ψ, f ∈ L²(ℝ, ℂ)`, `α > 0`, and `2 ≤ p < ∞`,
`∫ ξ, ∫ β, ‖qpwpt μ ψ f hα ξ β‖ ^ p ≤
  (2 / p) * ((2π)^{1/p - 1/2} * |μ.b|^{1/2 - 1/p}) ^ p * (‖f‖ * ‖ψ‖) ^ p`. -/
theorem integral_integral_rpow_norm_qpwpt_le (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ξ : ℝ, ∫ β : ℝ, ‖qpwpt μ ψ f hα ξ β‖ ^ p) ≤
      (2 / p) * ((2 * Real.pi) ^ (1 / p - 1 / 2) * |μ.b| ^ (1 / 2 - 1 / p)) ^ p *
        (‖f‖ * ‖ψ‖) ^ p := by
  have hint : Integrable (fun q : ℝ × ℝ ↦ ‖qpwpt μ ψ f hα q.1 q.2‖ ^ p) (volume.prod volume) := by
    simpa only [Measure.volume_eq_prod] using integrable_rpow_norm_qpwpt μ ψ f hα hp
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod]
  exact integral_rpow_norm_qpwpt_le μ ψ f hα hp

/-- Equivalent `(4π / (p * |μ.b|)) * (|μ.b| / (2π)) ^ (p / 2)` form of Lieb's phase-space `L^p`
uncertainty inequality for the QP-WPT. -/
theorem integral_integral_rpow_norm_qpwpt_le' (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) {p : ℝ} (hp : 2 ≤ p) :
    (∫ ξ : ℝ, ∫ β : ℝ, ‖qpwpt μ ψ f hα ξ β‖ ^ p) ≤
      (4 * Real.pi / (p * |μ.b|)) * (|μ.b| / (2 * Real.pi)) ^ (p / 2) * (‖f‖ * ‖ψ‖) ^ p := by
  have hp0 : 0 < p := by linarith
  rw [lieb_qpwpt_const_eq_main μ hp0]
  exact integral_integral_rpow_norm_qpwpt_le μ ψ f hα hp

/-- Gaussian sharpness witness at `p = 2`: on the canonical `L²`-normalized Gaussian window
`Gabor.gaussianWindowLp`, `integral_rpow_norm_qpwpt_le` holds with exact equality at `p = 2` and
strictly nonzero value `1`. -/
theorem integral_rpow_norm_qpwpt_gaussian_two_eq (μ : QPFTParam) {α : ℝ} (hα : 0 < α) :
    (∫ q : ℝ × ℝ,
        ‖qpwpt μ Gabor.gaussianWindowLp Gabor.gaussianWindowLp hα q.1 q.2‖ ^ (2 : ℝ)) =
      (2 / (2 : ℝ)) *
        ((2 * Real.pi) ^ (1 / (2 : ℝ) - 1 / 2) * |μ.b| ^ (1 / 2 - 1 / (2 : ℝ))) ^ (2 : ℝ) *
        (‖Gabor.gaussianWindowLp‖ * ‖Gabor.gaussianWindowLp‖) ^ (2 : ℝ) ∧
    (∫ q : ℝ × ℝ,
        ‖qpwpt μ Gabor.gaussianWindowLp Gabor.gaussianWindowLp hα q.1 q.2‖ ^ (2 : ℝ)) ≠ 0 := by
  have hstft_gauss := Gabor.Euclidean.integral_rpow_norm_stft_gaussian_two_eq.2
  have heq : (∫ q : ℝ × ℝ,
      ‖qpwpt μ Gabor.gaussianWindowLp Gabor.gaussianWindowLp hα q.1 q.2‖ ^ (2 : ℝ)) = 1 := by
    simp_rw [Real.rpow_two]
    rw [integral_norm_qpwpt_sq, Gabor.norm_gaussianWindowLp]
    norm_num
  refine ⟨by rw [heq, Gabor.norm_gaussianWindowLp]; norm_num, ?_⟩
  rw [heq]
  exact fun h0 ↦ hstft_gauss (by
    simp_rw [Real.rpow_two]
    rw [Gabor.Euclidean.integral_norm_stft_sq, Gabor.norm_gaussianWindowLp]
    linarith)

/-! ### Relation Between the QP-WPT and the Fourier Transform -/

private lemma cpow_ofReal_mul_inv_two {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (2⁻¹ : ℂ) = ((Real.sqrt r : ℝ) : ℂ) * z ^ (2⁻¹ : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hz),
    Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hz]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma qpftConst_eq_inv_sqrt_two_pi_mul_sqrt_div_I (b : ℝ) :
    qpftConst b = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.sqrt ((b : ℂ) / Complex.I) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [qpftConst_def]
  · rw [qpftConst_def, Complex.sqrt, Complex.sqrt]
    have hr : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
    have hz : (b : ℂ) / Complex.I ≠ 0 := div_ne_zero (by exact_mod_cast hb) Complex.I_ne_zero
    rw [show (b : ℂ) / (2 * Real.pi * Complex.I) =
        (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((b : ℂ) / Complex.I) by push_cast; ring,
      cpow_ofReal_mul_inv_two hr hz, Real.sqrt_inv, Complex.ofReal_inv]

private lemma norm_sqrt_div_I (b : ℝ) :
    ‖Complex.sqrt ((b : ℂ) / Complex.I)‖ = Real.sqrt |b| := by
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hnorm := congrArg norm (qpftConst_eq_inv_sqrt_two_pi_mul_sqrt_div_I b)
  rw [norm_qpftConst, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hpi_pos.le), Real.sqrt_div (abs_nonneg b)] at hnorm
  field_simp [hpi_pos.ne'] at hnorm
  exact hnorm.symm

/-- Auxiliary chirp-windowed signal
`g_β(t) = exp(i(2 a t² + 2 d t)) * f(t) * star(dilateWavelet α ψ (t - β))`
used in the Fourier representation of `qpwptFun`. -/
def qpwptFourierWindowFun (μ : QPFTParam) (ψ f : ℝ → ℂ) (β α t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) * f t *
    star (dilateWavelet α ψ (t - β))

/-- Definitional unfolding of `qpwptFourierWindowFun`. -/
theorem qpwptFourierWindowFun_def (μ : QPFTParam) (ψ f : ℝ → ℂ) (β α t : ℝ) :
    qpwptFourierWindowFun μ ψ f β α t =
      Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) * f t *
        star (dilateWavelet α ψ (t - β)) := by rfl

/-- Pointwise evaluation of `qpwptFourierWindowFun`. -/
@[simp, grind =]
theorem qpwptFourierWindowFun_apply (μ : QPFTParam) (ψ f : ℝ → ℂ) (β α t : ℝ) :
    qpwptFourierWindowFun μ ψ f β α t =
      Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) * f t *
        star (dilateWavelet α ψ (t - β)) := by rfl

/-- Pointwise relation between `qpwptFun` and the angular-frequency Fourier transform
`paperFourier`:
`qpwptFun μ ψ f ξ β α = exp(i(c ξ² + e ξ - a β² - d β)) * √(b / i) *
  paperFourier (qpwptFourierWindowFun μ ψ f β α) (-b ξ)`. -/
theorem qpwptFun_eq_paperFourier (μ : QPFTParam) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    qpwptFun μ ψ f ξ β α =
      Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ - μ.a * β ^ 2 - μ.d * β : ℝ) : ℂ)) *
        Complex.sqrt ((μ.b : ℂ) / Complex.I) *
        paperFourier (qpwptFourierWindowFun μ ψ f β α) (-μ.b * ξ) := by
  rw [qpwptFun_eq_wftFun, paperFourier_def, mul_assoc]
  congr 1
  have hpull : wftFun (dilateWavelet α ψ) (qpwptChirpSignalFun μ f) (-μ.b * ξ) β =
      qpftConst μ.b * ∫ t : ℝ, qpwptFourierWindowFun μ ψ f β α t *
        Complex.exp (-Complex.I * (t : ℂ) * ((-μ.b * ξ : ℝ) : ℂ)) := by
    rw [wftFun_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hexp : Complex.exp (-Complex.I * ((-μ.b * ξ : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) * ((-μ.b * ξ : ℝ) : ℂ)) := by congr 1; ring
    rw [qpwptChirpSignalFun_apply, qpwptFourierWindowFun_apply, hexp]
    ring
  rw [hpull, qpftConst_eq_inv_sqrt_two_pi_mul_sqrt_div_I]
  ring

/-- Squared-modulus identity relating `qpwptFun` and `paperFourier`:
`‖qpwptFun μ ψ f ξ β α‖ ^ 2 =
  |μ.b| * ‖paperFourier (qpwptFourierWindowFun μ ψ f β α) (-μ.b * ξ)‖ ^ 2`. -/
theorem norm_qpwptFun_sq_eq_norm_paperFourier_sq (μ : QPFTParam) (ψ f : ℝ → ℂ) (ξ β α : ℝ) :
    ‖qpwptFun μ ψ f ξ β α‖ ^ 2 =
      |μ.b| * ‖paperFourier (qpwptFourierWindowFun μ ψ f β α) (-μ.b * ξ)‖ ^ 2 := by
  rw [qpwptFun_eq_paperFourier, norm_mul, norm_mul, norm_exp_I_ofReal, one_mul,
    norm_sqrt_div_I, mul_pow, Real.sq_sqrt (abs_nonneg _)]

end

end Papers.arxiv_2202_12942
