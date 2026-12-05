module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Cao, Pan Wang, Kang Zheng, Xianghu Liang, Dongjie Liu, Mengting Lou, Jing Jin, Qixing Wang,
Dongming Wang, Yongming Huang, Xiaohu You, and Jiangzhou Wang, "Experimental Performance Evaluation
of Cell-free Massive MIMO Systems Using COTS RRU with OTA Reciprocity Calibration and Phase
Synchronization", arXiv:2208.14048 (v1), https://arxiv.org/abs/2208.14048. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Polar Calibration Error, Scalable Precoding, and Local Precoding Loss (`arXiv:2208.14048v1`)

This module formalizes the calibration error analysis, multiuser downlink precoding schemes,
interstream interference cancellation under common-LO remote radio unit (RRU) phase drift, and
expected SNR loss under uniform RRU phase drift from Yang Cao et al., *Experimental Performance
Evaluation of Cell-free Massive MIMO Systems Using COTS RRU with OTA Reciprocity Calibration and
Phase Synchronization* (`arXiv:2208.14048v1`, Sections IV-B, IV-C, IV-D, and Appendix A).

## Main declarations

* `Papers.arxiv_2208_14048.calibPhaseError`, `Papers.arxiv_2208_14048.calibAmpError`,
  `Papers.arxiv_2208_14048.calibRatio_polar`: polar phase and amplitude calibration errors
  $\theta = \mathrm{angle}(Y / X)$ and $\rho = |Y / X|$ between UE-assisted calibration $X$ and
  self-calibration $Y$.
* `Papers.arxiv_2208_14048.mrtPrecoder`, `Papers.arxiv_2208_14048.rzfPrecoder`,
  `Papers.arxiv_2208_14048.zfPrecoder_mul_self`: maximum-ratio transmission (MRT) precoder
  $H^{\mathsf{H}}$ and regularized zero-forcing (RZF) precoder
  $H^{\mathsf{H}}(H H^{\mathsf{H}} + \alpha I)^{-1}$, specializing to zero-forcing (ZF) at
  $\alpha = 0$.
* `Papers.arxiv_2208_14048.localPrecodingSnrLoss`,
  `Papers.arxiv_2208_14048.lzfEffectiveChannel`,
  `Papers.arxiv_2208_14048.lzf_zero_interstream_interference`,
  `Papers.arxiv_2208_14048.lzf_rzfZero_zero_interstream_interference`,
  `Papers.arxiv_2208_14048.lzf_rzfZero_witness`: effective downlink
  channel under local ZF precoding with common-LO RRU phase drift $\theta_n$, establishing
  complete cancellation of interstream interference, stream SNR scaling by
  $\delta = L^{-2} \left|\sum_{n=1}^L e^{\iota \theta_n}\right|^2$, and a non-diagonal complex
  `2 × 2` joint-hypothesis witness.
* `Papers.arxiv_2208_14048.norm_sq_sum_exp_eq`,
  `Papers.arxiv_2208_14048.expected_norm_sq_sum_exp_eq`,
  `Papers.arxiv_2208_14048.integral_exp_sub_of_indepFun_uniform`,
  `Papers.arxiv_2208_14048.expected_localPrecodingSnrLoss_eq`: expectation of the local
  precoding SNR loss for i.i.d. uniform phase drifts
  $\theta_n \sim \mathrm{Uniform}(-\theta_{\max}, \theta_{\max})$, yielding
  $\mathbb{E}[\delta] = \frac{\sin^2(\theta_{\max})}{\theta_{\max}^2} +
  \frac{1}{L}\left(1 - \frac{\sin^2(\theta_{\max})}{\theta_{\max}^2}\right)$.
* `Papers.arxiv_2208_14048.expected_localPrecodingSnrLoss_prototype`,
  `Papers.arxiv_2208_14048.prototype_snrLoss_bounds`,
  `Papers.arxiv_2208_14048.expected_localPrecodingSnrLoss_prototype_bounds`,
  `Papers.arxiv_2208_14048.highSnr_seLoss_tendsto`,
  `Papers.arxiv_2208_14048.exists_iid_uniform_phaseDrift`: specialization to the prototype
  parameters $L = 4$ and $\theta_{\max} = \pi / 6$, rigorous dB and high-SNR spectral efficiency
  loss bounds, and an explicit product-measure witness establishing joint satisfiability of the
  i.i.d. uniform hypotheses.

## Source correspondence

* Section IV-B (`Experimental.tex` lines 381–386): `Papers.arxiv_2208_14048.calibPhaseError`,
  `Papers.arxiv_2208_14048.calibAmpError`, `Papers.arxiv_2208_14048.calibRatio_polar`,
  `Papers.arxiv_2208_14048.calibAmpError_pos`,
  `Papers.arxiv_2208_14048.calibPhaseError_mem_Ioc`.
* Sections IV-C & IV-D (`Experimental.tex` lines 422–495):
  `Papers.arxiv_2208_14048.mrtPrecoder`, `Papers.arxiv_2208_14048.rzfPrecoder`,
  `Papers.arxiv_2208_14048.zfPrecoder_mul_self`.
* Appendix A (`Experimental.tex` lines 504–525, Equations (A.1)–(A.2)):
  `Papers.arxiv_2208_14048.lzfEffectiveChannel`,
  `Papers.arxiv_2208_14048.localPrecodingSnrLoss`,
  `Papers.arxiv_2208_14048.lzf_zero_interstream_interference`,
  `Papers.arxiv_2208_14048.lzf_rzfZero_zero_interstream_interference`,
  `Papers.arxiv_2208_14048.lzf_rzfZero_witness`,
  `Papers.arxiv_2208_14048.norm_sq_sum_exp_eq`,
  `Papers.arxiv_2208_14048.expected_norm_sq_sum_exp_eq`,
  `Papers.arxiv_2208_14048.integral_exp_sub_of_indepFun_uniform`,
  `Papers.arxiv_2208_14048.expected_localPrecodingSnrLoss_eq`,
  `Papers.arxiv_2208_14048.expected_localPrecodingSnrLoss_prototype`,
  `Papers.arxiv_2208_14048.prototype_snrLoss_bounds`,
  `Papers.arxiv_2208_14048.expected_localPrecodingSnrLoss_prototype_bounds`,
  `Papers.arxiv_2208_14048.highSnr_seLoss_tendsto`,
  `Papers.arxiv_2208_14048.exists_iid_uniform_phaseDrift`.

## Formalization notes

None.
-/

public section

open ComplexConjugate MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2208_14048

/-! ### Section IV-B: Polar Calibration Error -/

/-- Calibration phase error $\theta = \mathrm{angle}(Y / X)$ comparing self-calibration
coefficient `Y` against UE-assisted calibration coefficient `X`. -/
@[expose] noncomputable def calibPhaseError (X Y : ℂ) : ℝ :=
  Complex.arg (Y / X)

/-- Definitional expansion of `Papers.arxiv_2208_14048.calibPhaseError`. -/
theorem calibPhaseError_def (X Y : ℂ) :
    calibPhaseError X Y = Complex.arg (Y / X) :=
  rfl

/-- Calibration phase error vanishes when `Y = X` (`X ≠ 0`). -/
@[simp]
theorem calibPhaseError_self {X : ℂ} (hX : X ≠ 0) :
    calibPhaseError X X = 0 := by
  rw [calibPhaseError_def, div_self hX, Complex.arg_one]

/-- Calibration phase error defaults to `0` when the reference coefficient `X` is `0`. -/
@[simp]
theorem calibPhaseError_zero_left (Y : ℂ) :
    calibPhaseError 0 Y = 0 := by
  rw [calibPhaseError_def, div_zero, Complex.arg_zero]

/-- Calibration phase error defaults to `0` when `Y = 0`. -/
@[simp]
theorem calibPhaseError_zero_right (X : ℂ) :
    calibPhaseError X 0 = 0 := by
  rw [calibPhaseError_def, zero_div, Complex.arg_zero]

/-- Calibration phase error relative to unit reference `1` reduces to `Complex.arg Y`. -/
@[simp]
theorem calibPhaseError_one_left (Y : ℂ) :
    calibPhaseError 1 Y = Complex.arg Y := by
  rw [calibPhaseError_def, div_one]

/-- Calibration amplitude error $\rho = |Y / X|$ comparing self-calibration coefficient `Y`
against UE-assisted calibration coefficient `X`. -/
@[expose] noncomputable def calibAmpError (X Y : ℂ) : ℝ :=
  ‖Y / X‖

/-- Definitional expansion of `Papers.arxiv_2208_14048.calibAmpError`. -/
theorem calibAmpError_def (X Y : ℂ) :
    calibAmpError X Y = ‖Y / X‖ :=
  rfl

/-- Calibration amplitude error equals `1` when `Y = X` (`X ≠ 0`). -/
@[simp]
theorem calibAmpError_self {X : ℂ} (hX : X ≠ 0) :
    calibAmpError X X = 1 := by
  rw [calibAmpError_def, div_self hX, norm_one]

/-- Calibration amplitude error defaults to `0` when `X = 0`. -/
@[simp]
theorem calibAmpError_zero_left (Y : ℂ) :
    calibAmpError 0 Y = 0 := by
  rw [calibAmpError_def, div_zero, norm_zero]

/-- Calibration amplitude error equals `0` when `Y = 0`. -/
@[simp]
theorem calibAmpError_zero_right (X : ℂ) :
    calibAmpError X 0 = 0 := by
  rw [calibAmpError_def, zero_div, norm_zero]

/-- Calibration amplitude error relative to unit reference `1` reduces to `‖Y‖`. -/
@[simp]
theorem calibAmpError_one_left (Y : ℂ) :
    calibAmpError 1 Y = ‖Y‖ := by
  rw [calibAmpError_def, div_one]

/-- Calibration amplitude error is always nonnegative. -/
theorem calibAmpError_nonneg (X Y : ℂ) : 0 ≤ calibAmpError X Y := by
  rw [calibAmpError_def]
  exact norm_nonneg _

/-- Calibration amplitude error is strictly positive whenever both `X` and `Y` are nonzero. -/
theorem calibAmpError_pos {X Y : ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    0 < calibAmpError X Y := by
  rw [calibAmpError_def, norm_pos_iff]
  exact div_ne_zero hY hX

/-- Calibration phase error always lies in the principal interval `(-π, π]`. -/
theorem calibPhaseError_mem_Ioc (X Y : ℂ) :
    calibPhaseError X Y ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [calibPhaseError_def]
  exact Complex.arg_mem_Ioc (Y / X)

/-- Polar representation of the calibration error ratio `Y / X = ρ * exp (θ * I)` for `X ≠ 0`. -/
theorem calibRatio_polar {X : ℂ} (hX : X ≠ 0) (Y : ℂ) :
    (calibAmpError X Y : ℂ) * Complex.exp (calibPhaseError X Y * Complex.I) = Y / X := by
  by_cases h0 : X = 0
  · exact False.elim (hX h0)
  · rw [calibAmpError_def, calibPhaseError_def]
    exact Complex.norm_mul_exp_arg_mul_I (Y / X)

/-- Multiplicative form `ρ * exp (θ * I) * X = Y` of the polar calibration error relation. -/
theorem calibRatio_polar_mul {X : ℂ} (hX : X ≠ 0) (Y : ℂ) :
    (calibAmpError X Y : ℂ) * Complex.exp (calibPhaseError X Y * Complex.I) * X = Y := by
  rw [calibRatio_polar hX Y, div_mul_cancel₀ Y hX]

/-- When there is no amplitude mismatch (`calibAmpError X Y = 1`, `X ≠ 0`), the calibration
ratio reduces to the pure phase factor `exp (calibPhaseError X Y * I)`. -/
theorem calibRatio_eq_exp_of_amp_one {X : ℂ} (hX : X ≠ 0) {Y : ℂ}
    (hamp : calibAmpError X Y = 1) :
    Y / X = Complex.exp (calibPhaseError X Y * Complex.I) := by
  have h := calibRatio_polar hX Y
  rw [hamp, Complex.ofReal_one, one_mul] at h
  exact h.symm

/-! ### Sections IV-C & IV-D: Downlink Precoding and Local Precoding SNR Loss -/

/-- Maximum-ratio transmission (MRT) downlink precoder $W_{\mathrm{MRT}} = H^{\mathsf{H}}$ for
channel matrix `H : Matrix (Fin K) (Fin M) ℂ` with `K` streams and `M` transmit antennas. -/
@[expose] def mrtPrecoder {K M : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  Hᴴ

/-- Definitional expansion of `Papers.arxiv_2208_14048.mrtPrecoder`. -/
theorem mrtPrecoder_def {K M : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) :
    mrtPrecoder H = Hᴴ :=
  rfl

/-- Entrywise evaluation of the MRT precoder as conjugate transpose. -/
@[simp]
theorem mrtPrecoder_apply {K M : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (m : Fin M) (k : Fin K) :
    mrtPrecoder H m k = star (H k m) := by
  rw [mrtPrecoder_def, Matrix.conjTranspose_apply]

/-- Conjugate transpose of the MRT precoder recovers the channel matrix `H`. -/
@[simp]
theorem mrtPrecoder_conjTranspose {K M : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) :
    (mrtPrecoder H)ᴴ = H := by
  rw [mrtPrecoder_def, Matrix.conjTranspose_conjTranspose]

/-- MRT precoder of the zero channel vanishes. -/
@[simp]
theorem mrtPrecoder_zero (K M : ℕ) :
    mrtPrecoder (0 : Matrix (Fin K) (Fin M) ℂ) = 0 := by
  rw [mrtPrecoder_def, Matrix.conjTranspose_zero]

/-- Regularized zero-forcing (RZF) precoder
$W_{\mathrm{RZF}}(H, \alpha) = H^{\mathsf{H}} (H H^{\mathsf{H}} + \alpha I)^{-1}$,
reducing to zero-forcing (ZF) at `reg = 0`. -/
@[expose] noncomputable def rzfPrecoder {K M : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (reg : ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  Hᴴ * (H * Hᴴ + reg • 1)⁻¹

/-- Definitional expansion of `Papers.arxiv_2208_14048.rzfPrecoder`. -/
theorem rzfPrecoder_def {K M : ℕ} (H : Matrix (Fin K) (Fin M) ℂ) (reg : ℂ) :
    rzfPrecoder H reg = Hᴴ * (H * Hᴴ + reg • 1)⁻¹ :=
  rfl

/-- RZF precoder of the zero channel vanishes for every regularization parameter. -/
@[simp]
theorem rzfPrecoder_zero_channel (K M : ℕ) (reg : ℂ) :
    rzfPrecoder (0 : Matrix (Fin K) (Fin M) ℂ) reg = 0 := by
  rw [rzfPrecoder_def, Matrix.conjTranspose_zero, Matrix.zero_mul]

/-- Zero-forcing (`reg = 0`) eliminates all interstream interference when `H * Hᴴ` is a unit,
yielding `H * rzfPrecoder H 0 = 1`. -/
theorem zfPrecoder_mul_self {K M : ℕ} {H : Matrix (Fin K) (Fin M) ℂ}
    (hU : IsUnit (H * Hᴴ)) :
    H * rzfPrecoder H 0 = 1 := by
  rw [rzfPrecoder_def, zero_smul, add_zero, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (H * Hᴴ) ((H * Hᴴ).isUnit_iff_isUnit_det.mp hU)

/-- For any regularization `reg`, when `H * Hᴴ + reg • 1` is a unit, the RZF effective channel
satisfies `H * rzfPrecoder H reg + reg • (H * Hᴴ + reg • 1)⁻¹ = 1`. -/
theorem rzfPrecoder_mul_self_add {K M : ℕ} {H : Matrix (Fin K) (Fin M) ℂ} (reg : ℂ)
    (hU : IsUnit (H * Hᴴ + reg • 1)) :
    H * rzfPrecoder H reg + reg • (H * Hᴴ + reg • 1)⁻¹ = 1 := by
  calc H * rzfPrecoder H reg + reg • (H * Hᴴ + reg • 1)⁻¹
      = (H * Hᴴ) * (H * Hᴴ + reg • 1)⁻¹ + (reg • 1) * (H * Hᴴ + reg • 1)⁻¹ := by
        rw [rzfPrecoder_def, Matrix.mul_assoc, smul_mul_assoc, Matrix.one_mul]
    _ = (H * Hᴴ + reg • 1) * (H * Hᴴ + reg • 1)⁻¹ := by
        rw [← Matrix.add_mul]
    _ = 1 := Matrix.mul_nonsing_inv (H * Hᴴ + reg • 1)
        ((H * Hᴴ + reg • 1).isUnit_iff_isUnit_det.mp hU)

/-- Normalized local zero-forcing precoder `((L : ℂ)⁻¹) • rzfPrecoder H 0` satisfies
the local zero-forcing condition `H * W = ((L : ℂ)⁻¹) • 1` whenever `H * Hᴴ` is a unit. -/
theorem localZfPrecoder_mul_self {L N_A : ℕ} {H : Matrix (Fin N_A) (Fin N_A) ℂ}
    (hU : IsUnit (H * Hᴴ)) :
    H * (((L : ℂ)⁻¹) • rzfPrecoder H 0) = ((L : ℂ)⁻¹) • 1 := by
  rw [Matrix.mul_smul, zfPrecoder_mul_self hU]

/-- Local precoding SNR loss factor $\delta = L^{-2} \left|\sum_{n=1}^L e^{\iota \theta_n}\right|^2$
induced by RRU common-LO phase drifts `θ : Fin L → ℝ`. -/
@[expose] noncomputable def localPrecodingSnrLoss {L : ℕ} (θ : Fin L → ℝ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ * ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2208_14048.localPrecodingSnrLoss`. -/
theorem localPrecodingSnrLoss_def {L : ℕ} (θ : Fin L → ℝ) :
    localPrecodingSnrLoss θ =
      ((L : ℝ) ^ 2)⁻¹ * ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖ ^ 2 :=
  rfl

/-- With zero RRUs (`L = 0`), `localPrecodingSnrLoss` defaults to `0`. -/
@[simp]
theorem localPrecodingSnrLoss_zero_rru (θ : Fin 0 → ℝ) :
    localPrecodingSnrLoss θ = 0 := by
  rw [localPrecodingSnrLoss_def]
  simp

/-- For a single RRU (`L = 1`), common-LO phase drift produces no SNR loss (`δ = 1`). -/
@[simp]
theorem localPrecodingSnrLoss_one (θ : Fin 1 → ℝ) :
    localPrecodingSnrLoss θ = 1 := by
  rw [localPrecodingSnrLoss_def, Fin.sum_univ_one]
  have hnorm : ‖Complex.exp (Complex.I * (θ 0 : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (θ 0)
  rw [hnorm]
  norm_num

/-- When all `L > 0` RRUs share an identical phase drift `c`, `localPrecodingSnrLoss` equals `1`. -/
@[simp]
theorem localPrecodingSnrLoss_const (L : ℕ) [NeZero L] (c : ℝ) :
    localPrecodingSnrLoss (Function.const (Fin L) c) = 1 := by
  rw [localPrecodingSnrLoss_def]
  simp only [Function.const_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast]
  rw [mul_comm (Complex.I : ℂ) (c : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp [hL]

/-- Local precoding SNR loss factor `δ` is always nonnegative. -/
theorem localPrecodingSnrLoss_nonneg {L : ℕ} (θ : Fin L → ℝ) :
    0 ≤ localPrecodingSnrLoss θ := by
  rw [localPrecodingSnrLoss_def]
  positivity

/-- Local precoding SNR loss factor `δ` is bounded above by `1` for every phase drift vector. -/
theorem localPrecodingSnrLoss_le_one {L : ℕ} (θ : Fin L → ℝ) :
    localPrecodingSnrLoss θ ≤ 1 := by
  rw [localPrecodingSnrLoss_def]
  have htri : ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖ ≤ (L : ℝ) := by
    calc ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖
        ≤ ∑ n : Fin L, ‖Complex.exp (Complex.I * (θ n : ℂ))‖ := norm_sum_le _ _
      _ = ∑ n : Fin L, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_comm]
          exact Complex.norm_exp_ofReal_mul_I (θ n)
      _ = (L : ℝ) := by simp
  have hsq : ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖ ^ 2 ≤ (L : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ)))]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL))
    calc ((L : ℝ) ^ 2)⁻¹ * ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖ ^ 2
        ≤ ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 := by gcongr
      _ ≤ 1 := (inv_mul_le_one₀ hLpos).mpr le_rfl

/-- Effective downlink channel matrix
$H_{\mathrm{eff}} = \sum_{n=1}^L e^{\iota \theta_n} H_n W_n$
for `L` RRUs each having `N_A` antennas serving `N_A` streams with local precoders `W n`
and common-LO phase drifts `θ n`. -/
@[expose] noncomputable def lzfEffectiveChannel {L N_A : ℕ}
    (H : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ)
    (W : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ)
    (θ : Fin L → ℝ) : Matrix (Fin N_A) (Fin N_A) ℂ :=
  ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ)) • (H n * W n)

/-- Definitional expansion of `Papers.arxiv_2208_14048.lzfEffectiveChannel`. -/
theorem lzfEffectiveChannel_def {L N_A : ℕ}
    (H : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ)
    (W : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ)
    (θ : Fin L → ℝ) :
    lzfEffectiveChannel H W θ =
      ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ)) • (H n * W n) :=
  rfl

/-- Effective L-ZF channel vanishes when there are `0` RRUs. -/
@[simp]
theorem lzfEffectiveChannel_zero_rru {N_A : ℕ}
    (H W : Fin 0 → Matrix (Fin N_A) (Fin N_A) ℂ) (θ : Fin 0 → ℝ) :
    lzfEffectiveChannel H W θ = 0 := by
  rw [lzfEffectiveChannel_def]
  simp

/-- Effective L-ZF channel vanishes when all local precoders are zero. -/
@[simp]
theorem lzfEffectiveChannel_zero_precoder {L N_A : ℕ}
    (H : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ) (θ : Fin L → ℝ) :
    lzfEffectiveChannel H 0 θ = 0 := by
  rw [lzfEffectiveChannel_def]
  simp

/-- Effective L-ZF channel vanishes when all RRU channels are zero. -/
@[simp]
theorem lzfEffectiveChannel_zero_channel {L N_A : ℕ}
    (W : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ) (θ : Fin L → ℝ) :
    lzfEffectiveChannel 0 W θ = 0 := by
  rw [lzfEffectiveChannel_def]
  simp

/-- Entrywise expansion of the effective L-ZF channel matrix. -/
@[simp]
theorem lzfEffectiveChannel_apply {L N_A : ℕ}
    (H W : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ) (θ : Fin L → ℝ) (i j : Fin N_A) :
    lzfEffectiveChannel H W θ i j =
      ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ)) * (H n * W n) i j := by
  rw [lzfEffectiveChannel_def, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]

/-- Under common-LO phase drift `θ n` per RRU, local zero-forcing `H n * W n = L⁻¹ • 1`
completely cancels interstream interference (`k ≠ k'`) and scales every stream gain squared
by `localPrecodingSnrLoss θ`. -/
theorem lzf_zero_interstream_interference {L N_A : ℕ} (hL : 0 < L)
    (H : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ)
    (W : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ)
    (θ : Fin L → ℝ)
    (hZF : ∀ n : Fin L, H n * W n = ((L : ℂ)⁻¹) • (1 : Matrix (Fin N_A) (Fin N_A) ℂ)) :
    lzfEffectiveChannel H W θ =
        ((L : ℂ)⁻¹ * ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))) •
          (1 : Matrix (Fin N_A) (Fin N_A) ℂ) ∧
      (∀ {k k' : Fin N_A}, k ≠ k' → lzfEffectiveChannel H W θ k k' = 0) ∧
      (∀ k : Fin N_A, ‖lzfEffectiveChannel H W θ k k‖ ^ 2 = localPrecodingSnrLoss θ) := by
  have hmat : lzfEffectiveChannel H W θ =
      ((L : ℂ)⁻¹ * ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))) •
        (1 : Matrix (Fin N_A) (Fin N_A) ℂ) := by
    rw [lzfEffectiveChannel_def]
    calc ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ)) • (H n * W n)
        = ∑ n : Fin L, (Complex.exp (Complex.I * (θ n : ℂ)) * (L : ℂ)⁻¹) •
            (1 : Matrix (Fin N_A) (Fin N_A) ℂ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hZF n, smul_smul]
      _ = (∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ)) * (L : ℂ)⁻¹) •
            (1 : Matrix (Fin N_A) (Fin N_A) ℂ) := by
          rw [← Finset.sum_smul]
      _ = ((L : ℂ)⁻¹ * ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))) •
            (1 : Matrix (Fin N_A) (Fin N_A) ℂ) := by
          rw [← Finset.sum_mul, mul_comm]
  refine ⟨hmat, ?_, ?_⟩
  · intro k k' hkk'
    rw [hmat, Matrix.smul_apply, Matrix.one_apply_ne hkk', smul_zero]
  · intro k
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hinv : ‖(L : ℂ)⁻¹‖ = (L : ℝ)⁻¹ := by
      have hcoe : ((L : ℝ) : ℂ) = (L : ℂ) := Complex.ofReal_natCast L
      rw [← hcoe, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    rw [hmat, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, norm_mul, hinv,
      mul_pow, inv_pow, localPrecodingSnrLoss_def]

/-- Instantiation of `lzf_zero_interstream_interference` with normalized local zero-forcing
precoders `W n = L⁻¹ • rzfPrecoder (H n) 0` when each RRU Gram matrix `H n * (H n)ᴴ` is a unit. -/
theorem lzf_rzfZero_zero_interstream_interference {L N_A : ℕ} (hL : 0 < L)
    (H : Fin L → Matrix (Fin N_A) (Fin N_A) ℂ)
    (θ : Fin L → ℝ)
    (hU : ∀ n : Fin L, IsUnit (H n * (H n)ᴴ)) :
    lzfEffectiveChannel H (fun n ↦ ((L : ℂ)⁻¹) • rzfPrecoder (H n) 0) θ =
        ((L : ℂ)⁻¹ * ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))) •
          (1 : Matrix (Fin N_A) (Fin N_A) ℂ) ∧
      (∀ {k k' : Fin N_A}, k ≠ k' →
        lzfEffectiveChannel H (fun n ↦ ((L : ℂ)⁻¹) • rzfPrecoder (H n) 0) θ k k' = 0) ∧
      (∀ k : Fin N_A,
        ‖lzfEffectiveChannel H (fun n ↦ ((L : ℂ)⁻¹) • rzfPrecoder (H n) 0) θ k k‖ ^ 2 =
          localPrecodingSnrLoss θ) :=
  lzf_zero_interstream_interference hL H (fun n ↦ ((L : ℂ)⁻¹) • rzfPrecoder (H n) 0) θ
    (fun n ↦ localZfPrecoder_mul_self (hU n))

/-- Non-degenerate witness for `L = 2`, `N_A = 2` with non-diagonal complex channel matrices
`H 0`, `H 1` satisfying `∀ n : Fin 2, IsUnit (H n * (H n)ᴴ)` and the conclusions of
`lzf_rzfZero_zero_interstream_interference`. -/
theorem lzf_rzfZero_witness :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (θ : Fin 2 → ℝ),
      (∀ n : Fin 2, H n 0 1 ≠ 0 ∧ H n 1 0 ≠ 0) ∧
      (∀ n : Fin 2, IsUnit (H n * (H n)ᴴ)) ∧
      lzfEffectiveChannel H (fun n ↦ ((2 : ℂ)⁻¹) • rzfPrecoder (H n) 0) θ =
          ((2 : ℂ)⁻¹ * ∑ n : Fin 2, Complex.exp (Complex.I * (θ n : ℂ))) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
        (∀ {k k' : Fin 2}, k ≠ k' →
          lzfEffectiveChannel H (fun n ↦ ((2 : ℂ)⁻¹) • rzfPrecoder (H n) 0) θ k k' = 0) ∧
        (∀ k : Fin 2,
          ‖lzfEffectiveChannel H (fun n ↦ ((2 : ℂ)⁻¹) • rzfPrecoder (H n) 0) θ k k‖ ^ 2 =
            localPrecodingSnrLoss θ) := by
  let H0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 1, 2]
  let H1 : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; -Complex.I, 1 + Complex.I]
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![H0, H1]
  let θ : Fin 2 → ℝ := ![0, 1]
  have hDet0 : H0.det ≠ 0 := by
    simp only [H0, Matrix.det_fin_two_of]
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  have hDet1 : H1.det ≠ 0 := by
    simp only [H1, Matrix.det_fin_two_of]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hGram : ∀ n : Fin 2, IsUnit (H n * (H n)ᴴ) := by
    intro n
    have hdet : (H n).det ≠ 0 := by
      fin_cases n
      · exact hDet0
      · exact hDet1
    have hUnit : IsUnit (H n) := (H n).isUnit_iff_isUnit_det.mpr (Ne.isUnit hdet)
    have hConj : IsUnit (H n)ᴴ := by
      refine (H n)ᴴ.isUnit_iff_isUnit_det.mpr ?_
      rw [Matrix.det_conjTranspose]
      exact Ne.isUnit (star_ne_zero.mpr hdet)
    exact hUnit.mul hConj
  have hNonDiag : ∀ n : Fin 2, H n 0 1 ≠ 0 ∧ H n 1 0 ≠ 0 := by
    intro n
    fin_cases n
    · refine ⟨?_, ?_⟩
      · simp [H, H0, Complex.I_ne_zero]
      · simp [H, H0]
    · refine ⟨?_, ?_⟩
      · simp [H, H1]
      · simp [H, H1, Complex.I_ne_zero]
  refine ⟨H, θ, hNonDiag, hGram,
    lzf_rzfZero_zero_interstream_interference (by norm_num : 0 < 2) H θ hGram⟩

/-! ### Appendix A: Expected SNR Loss Under Uniform Phase Drift -/

/-- Complex exponential double-sum expansion of `‖∑ n, exp (I * θ n)‖ ^ 2`. -/
theorem norm_sq_sum_exp_eq_complex {L : ℕ} (θ : Fin L → ℝ) :
    ((‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n : Fin L, ∑ m : Fin L, Complex.exp (Complex.I * ((θ n - θ m : ℝ) : ℂ)) := by
  let z : ℂ := ∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))
  have hstar : star z = ∑ m : Fin L, Complex.exp (-Complex.I * (θ m : ℂ)) := by
    dsimp [z]
    change (starRingEnd ℂ) (∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))) = _
    rw [map_sum (starRingEnd ℂ)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hnorm : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  rw [hnorm, hstar]
  dsimp [z]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Trigonometric cosine double-sum expansion
`‖∑ n, exp (I * θ n)‖ ^ 2 = ∑ n, ∑ m, cos (θ n - θ m)`. -/
theorem norm_sq_sum_exp_eq {L : ℕ} (θ : Fin L → ℝ) :
    ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n : ℂ))‖ ^ 2 =
      ∑ n : Fin L, ∑ m : Fin L, Real.cos (θ n - θ m) := by
  have h := congrArg Complex.re (norm_sq_sum_exp_eq_complex θ)
  rw [Complex.ofReal_re] at h
  rw [h]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm (Complex.I : ℂ) ((θ n - θ m : ℝ) : ℂ), Complex.exp_ofReal_mul_I_re]

/-- Helper evaluating the characteristic function of `uniformMeasure (-θmax) θmax` at `±1`. -/
private lemma integral_exp_mul_uniform {θmax : ℝ} (hθ : 0 < θmax) (t : ℝ) (ht : t = 1 ∨ t = -1) :
    ∫ x : ℝ, Complex.exp (t * Complex.I * (x : ℂ))
      ∂(TauCeti.Probability.uniformMeasure (-θmax) θmax) =
      ((Real.sin θmax / θmax : ℝ) : ℂ) := by
  have hlt : -θmax < θmax := by linarith
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  have hcf := TauCeti.Probability.charFun_uniformMeasure hlt ht0
  have hint : ∫ x : ℝ, Complex.exp (t * Complex.I * (x : ℂ))
      ∂(TauCeti.Probability.uniformMeasure (-θmax) θmax) =
      charFun (TauCeti.Probability.uniformMeasure (-θmax) θmax) t := by
    rw [charFun]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Real.inner_apply]
    congr 1
    push_cast
    ring
  rw [hint, hcf]
  have hθc : (θmax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hexp_pos : Complex.exp (Complex.I * (θmax : ℂ)) =
      Complex.cos θmax + Complex.sin θmax * Complex.I := by
    rw [mul_comm]
    exact Complex.exp_mul_I θmax
  have hexp_neg : Complex.exp (-Complex.I * (θmax : ℂ)) =
      Complex.cos θmax - Complex.sin θmax * Complex.I := by
    have harg : -Complex.I * (θmax : ℂ) = ((-θmax : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [Complex.ofReal_div, Complex.ofReal_sin]
  rcases ht with rfl | rfl
  · have ha : Complex.I * (θmax : ℂ) * ((1 : ℝ) : ℂ) = Complex.I * (θmax : ℂ) := by
      push_cast; ring
    have hb : Complex.I * ((-θmax : ℝ) : ℂ) * ((1 : ℝ) : ℂ) = -Complex.I * (θmax : ℂ) := by
      push_cast; ring
    have hc : Complex.I * ((θmax - -θmax : ℝ) : ℂ) * ((1 : ℝ) : ℂ) =
        2 * Complex.I * (θmax : ℂ) := by
      push_cast; ring
    rw [ha, hb, hc, hexp_pos, hexp_neg]
    field_simp [hθc, hI]
    ring
  · have ha : Complex.I * (θmax : ℂ) * ((-1 : ℝ) : ℂ) = -Complex.I * (θmax : ℂ) := by
      push_cast; ring
    have hb : Complex.I * ((-θmax : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = Complex.I * (θmax : ℂ) := by
      push_cast; ring
    have hc : Complex.I * ((θmax - -θmax : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) =
        -(2 * Complex.I * (θmax : ℂ)) := by
      push_cast; ring
    rw [ha, hb, hc, hexp_pos, hexp_neg]
    field_simp [hθc, hI]
    ring

/-- Cross-term expectation for independent random variables `X` and `Y` uniformly distributed
on `(-θmax, θmax)`: $\mathbb{E}[e^{\iota(X - Y)}] = (\sin \theta_{\max} / \theta_{\max})^2$. -/
theorem integral_exp_sub_of_indepFun_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θmax : ℝ} (hθ : 0 < θmax) {X Y : Ω → ℝ}
    (hXY : ProbabilityTheory.IndepFun X Y P)
    (hX : ProbabilityTheory.HasLaw X (TauCeti.Probability.uniformMeasure (-θmax) θmax) P)
    (hY : ProbabilityTheory.HasLaw Y (TauCeti.Probability.uniformMeasure (-θmax) θmax) P) :
    ∫ ω, Complex.exp (Complex.I * ((X ω - Y ω : ℝ) : ℂ)) ∂P =
      ((Real.sin θmax / θmax : ℝ) : ℂ) ^ 2 := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp ((1 : ℝ) * Complex.I * (x : ℂ))
  let g : ℝ → ℂ := fun y ↦ Complex.exp ((-1 : ℝ) * Complex.I * (y : ℂ))
  have hf_meas : Measurable f :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)
  have hg_meas : Measurable g :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)
  have hind : ProbabilityTheory.IndepFun (f ∘ X) (g ∘ Y) P :=
    hXY.comp hf_meas hg_meas
  have hfX_aesm : AEStronglyMeasurable (fun ω ↦ f (X ω)) P :=
    (hf_meas.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hgY_aesm : AEStronglyMeasurable (fun ω ↦ g (Y ω)) P :=
    (hg_meas.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  have hsplit : ∫ ω, Complex.exp (Complex.I * ((X ω - Y ω : ℝ) : ℂ)) ∂P =
      (∫ ω, f (X ω) ∂P) * (∫ ω, g (Y ω) ∂P) := by
    have hcongr : (fun ω ↦ Complex.exp (Complex.I * ((X ω - Y ω : ℝ) : ℂ))) =
        fun ω ↦ f (X ω) * g (Y ω) := by
      ext ω
      dsimp [f, g]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hcongr]
    exact hind.integral_fun_mul_eq_mul_integral hfX_aesm hgY_aesm
  rw [hsplit]
  have hX_int : ∫ ω, f (X ω) ∂P = ((Real.sin θmax / θmax : ℝ) : ℂ) := by
    change P[f ∘ X] = _
    rw [hX.integral_comp hf_meas.aestronglyMeasurable]
    exact integral_exp_mul_uniform hθ 1 (Or.inl rfl)
  have hY_int : ∫ ω, g (Y ω) ∂P = ((Real.sin θmax / θmax : ℝ) : ℂ) := by
    change P[g ∘ Y] = _
    rw [hY.integral_comp hg_meas.aestronglyMeasurable]
    exact integral_exp_mul_uniform hθ (-1) (Or.inr rfl)
  rw [hX_int, hY_int, sq]

/-- Expectation form of Equation `(A.1)`: the complex-valued expectation of
$\left|\sum_{n=1}^L e^{\iota \theta_n}\right|^2$ equals the double sum of pairwise
exponential expectations $\sum_{n,m} \mathbb{E}[e^{\iota (\theta_n - \theta_m)}]$. -/
theorem expected_norm_sq_sum_exp_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {L : ℕ} (θ : Fin L → Ω → ℝ)
    (hMeas : ∀ n : Fin L, AEMeasurable (θ n) P) :
    ((∫ ω, ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n ω : ℂ))‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∑ n : Fin L, ∑ m : Fin L,
        ∫ ω, Complex.exp (Complex.I * ((θ n ω - θ m ω : ℝ) : ℂ)) ∂P := by
  have hint_cos : ∀ n m : Fin L, Integrable (fun ω ↦ Real.cos (θ n ω - θ m ω)) P := by
    intro n m
    have hm : AEStronglyMeasurable (fun ω ↦ Real.cos (θ n ω - θ m ω)) P :=
      (Real.continuous_cos.measurable.comp_aemeasurable
        ((hMeas n).sub (hMeas m))).aestronglyMeasurable
    refine Integrable.of_bound hm 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hnorm_int : Integrable
      (fun ω ↦ ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n ω : ℂ))‖ ^ 2) P := by
    have hsum_eq : (fun ω ↦ ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n ω : ℂ))‖ ^ 2) =
        fun ω ↦ ∑ n : Fin L, ∑ m : Fin L, Real.cos (θ n ω - θ m ω) := by
      ext ω
      exact norm_sq_sum_exp_eq (fun n ↦ θ n ω)
    rw [hsum_eq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_cos n m
  have hcast : ((∫ ω, ‖∑ n : Fin L, Complex.exp (Complex.I * (θ n ω : ℂ))‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, ((‖∑ n : Fin L, Complex.exp (Complex.I * (θ n ω : ℂ))‖ ^ 2 : ℝ) : ℂ) ∂P :=
    (Complex.ofRealCLM.integral_comp_comm hnorm_int).symm
  have hcongr :
      (fun ω ↦ ((‖∑ n : Fin L, Complex.exp (Complex.I * (θ n ω : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦ ∑ n : Fin L, ∑ m : Fin L,
          Complex.exp (Complex.I * ((θ n ω - θ m ω : ℝ) : ℂ)) := by
    ext ω
    exact norm_sq_sum_exp_eq_complex (fun n ↦ θ n ω)
  have hint_exp : ∀ n m : Fin L,
      Integrable (fun ω ↦ Complex.exp (Complex.I * ((θ n ω - θ m ω : ℝ) : ℂ))) P := by
    intro n m
    have hm : AEStronglyMeasurable
        (fun ω ↦ Complex.exp (Complex.I * ((θ n ω - θ m ω : ℝ) : ℂ))) P :=
      ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable)).comp_aemeasurable
        ((hMeas n).sub (hMeas m))).aestronglyMeasurable
    refine Integrable.of_bound hm 1 (ae_of_all _ fun ω ↦ ?_)
    rw [mul_comm]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [hcast, hcongr]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (f := fun n ω ↦ ∑ m : Fin L, Complex.exp (Complex.I * ((θ n ω - θ m ω : ℝ) : ℂ)))
    (fun n _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_exp n m)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact MeasureTheory.integral_finsetSum Finset.univ
    (f := fun m ω ↦ Complex.exp (Complex.I * ((θ n ω - θ m ω : ℝ) : ℂ)))
    (fun m _ ↦ hint_exp n m)

/-- Main theorem of Appendix A: for `L > 0` RRUs with independent uniform phase drifts
$\theta_n \sim \mathrm{Uniform}(-\theta_{\max}, \theta_{\max})$ ($\theta_{\max} > 0$), the
expected local precoding SNR loss equals
$\frac{\sin^2(\theta_{\max})}{\theta_{\max}^2} +
\frac{1}{L}\left(1 - \frac{\sin^2(\theta_{\max})}{\theta_{\max}^2}\right)$. -/
theorem expected_localPrecodingSnrLoss_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {L : ℕ} (hL : 0 < L) {θmax : ℝ} (hθ : 0 < θmax)
    (θ : Fin L → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun θ P)
    (hLaw : ∀ n : Fin L, ProbabilityTheory.HasLaw (θ n)
      (TauCeti.Probability.uniformMeasure (-θmax) θmax) P) :
    ∫ ω, localPrecodingSnrLoss (fun n ↦ θ n ω) ∂P =
      (Real.sin θmax / θmax) ^ 2 + (L : ℝ)⁻¹ * (1 - (Real.sin θmax / θmax) ^ 2) := by
  have hcongr : (fun ω ↦ localPrecodingSnrLoss (fun n ↦ θ n ω)) =
      fun ω ↦ ((L : ℝ) ^ 2)⁻¹ * ∑ n : Fin L, ∑ m : Fin L, Real.cos (θ n ω - θ m ω) := by
    ext ω
    rw [localPrecodingSnrLoss_def, norm_sq_sum_exp_eq]
  rw [hcongr, integral_const_mul]
  have hint_cos : ∀ n m : Fin L, Integrable (fun ω ↦ Real.cos (θ n ω - θ m ω)) P := by
    intro n m
    have haemeas : AEMeasurable (fun ω ↦ Real.cos (θ n ω - θ m ω)) P :=
      Real.continuous_cos.measurable.comp_aemeasurable
        ((hLaw n).aemeasurable.sub (hLaw m).aemeasurable)
    refine Integrable.of_bound haemeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsum_int :
      ∫ ω, (∑ n : Fin L, ∑ m : Fin L, Real.cos (θ n ω - θ m ω)) ∂P =
        ∑ n : Fin L, ∑ m : Fin L, ∫ ω, Real.cos (θ n ω - θ m ω) ∂P := by
    rw [MeasureTheory.integral_finsetSum Finset.univ
      (f := fun n ω ↦ ∑ m : Fin L, Real.cos (θ n ω - θ m ω))
      (fun n _ ↦ MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hint_cos n m)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact MeasureTheory.integral_finsetSum Finset.univ
      (f := fun m ω ↦ Real.cos (θ n ω - θ m ω)) (fun m _ ↦ hint_cos n m)
  rw [hsum_int]
  set c : ℝ := (Real.sin θmax / θmax) ^ 2
  have hpair : ∀ n m : Fin L,
      ∫ ω, Real.cos (θ n ω - θ m ω) ∂P = c + if n = m then 1 - c else 0 := by
    intro n m
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte, sub_self, Real.cos_zero, integral_const, probReal_univ, one_smul]
      ring
    · simp only [hnm, ↓reduceIte, add_zero]
      let f : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ((θ n ω - θ m ω : ℝ) : ℂ))
      have hf_meas : AEStronglyMeasurable f P :=
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable)).comp_aemeasurable
          ((hLaw n).aemeasurable.sub (hLaw m).aemeasurable) |>.aestronglyMeasurable
      have hf_int : Integrable f P := by
        refine Integrable.of_bound hf_meas 1 (ae_of_all _ fun ω ↦ ?_)
        dsimp [f]
        rw [mul_comm]
        exact (Complex.norm_exp_ofReal_mul_I _).le
      have hre : (fun ω ↦ Real.cos (θ n ω - θ m ω)) = fun ω ↦ RCLike.re (f ω) := by
        ext ω
        dsimp [f]
        rw [mul_comm]
        exact (Complex.exp_ofReal_mul_I_re _).symm
      rw [hre, integral_re hf_int]
      have hexp : ∫ ω, f ω ∂P = ((Real.sin θmax / θmax : ℝ) : ℂ) ^ 2 :=
        integral_exp_sub_of_indepFun_uniform hθ (hIndep.indepFun hnm) (hLaw n) (hLaw m)
      rw [hexp, ← Complex.ofReal_pow]
      exact Complex.ofReal_re _
  have hdouble :
      (∑ n : Fin L, ∑ m : Fin L, ∫ ω, Real.cos (θ n ω - θ m ω) ∂P) =
        (L : ℝ) ^ 2 * c + (L : ℝ) * (1 - c) := by
    calc ∑ n : Fin L, ∑ m : Fin L, ∫ ω, Real.cos (θ n ω - θ m ω) ∂P
        = ∑ n : Fin L, ∑ m : Fin L, (c + if n = m then 1 - c else 0) :=
          Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ hpair n m
      _ = ∑ n : Fin L, ((L : ℝ) * c + (1 - c)) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = (L : ℝ) * ((L : ℝ) * c + (1 - c)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (L : ℝ) ^ 2 * c + (L : ℝ) * (1 - c) := by ring
  rw [hdouble]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp [hLne]

/-! ### Prototype Specialization, Numerical Bounds, and Joint-Satisfiability Witness -/

/-- Specialization of `expected_localPrecodingSnrLoss_eq` to the prototype configuration
with `L = 4` RRUs and common-LO phase drift range `(-π / 6, π / 6)`, yielding
$\mathbb{E}[\delta] = \frac{1}{4} + \frac{27}{4\pi^2}$. -/
theorem expected_localPrecodingSnrLoss_prototype
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin 4 → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun θ P)
    (hLaw : ∀ n : Fin 4, ProbabilityTheory.HasLaw (θ n)
      (TauCeti.Probability.uniformMeasure (-(Real.pi / 6)) (Real.pi / 6)) P) :
    ∫ ω, localPrecodingSnrLoss (fun n ↦ θ n ω) ∂P =
      1 / 4 + 27 / (4 * Real.pi ^ 2) := by
  have h := expected_localPrecodingSnrLoss_eq P (by norm_num : 0 < 4)
    (by positivity : 0 < Real.pi / 6) θ hIndep hLaw
  rw [h, Real.sin_pi_div_six]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Helper converting a rational power bound `1 < x ^ n * b` into a logarithmic lower bound. -/
private lemma neg_div_nat_lt_logb {b x : ℝ} (hb : 1 < b) (hx : 0 < x) {n : ℕ} (hn : n ≠ 0)
    (hpow : 1 < x ^ n * b) :
    -(1 : ℝ) / n < Real.logb b x := by
  have hbpos : 0 < b := by linarith
  rw [Real.lt_logb_iff_rpow_lt hb hx]
  have hinv : (b : ℝ) ^ (-1 : ℝ) < x ^ n := by
    rw [Real.rpow_neg hbpos.le, Real.rpow_one, ← one_div]
    exact (div_lt_iff₀ hbpos).mpr hpow
  have hroot : ((b : ℝ) ^ (-1 : ℝ)) ^ ((n : ℝ)⁻¹) < (x ^ n) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_lt_rpow (by positivity) hinv (by positivity)
  have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Real.rpow_mul hbpos.le, ← Real.rpow_natCast x n, ← Real.rpow_mul hx.le,
    mul_inv_cancel₀ hnreal, Real.rpow_one, ← div_eq_mul_inv] at hroot
  exact hroot

/-- Helper converting a rational power bound `x ^ n * b < 1` into a logarithmic upper bound. -/
private lemma logb_lt_neg_div_nat {b x : ℝ} (hb : 1 < b) (hx : 0 < x) {n : ℕ} (hn : n ≠ 0)
    (hpow : x ^ n * b < 1) :
    Real.logb b x < -(1 : ℝ) / n := by
  have hbpos : 0 < b := by linarith
  rw [Real.logb_lt_iff_lt_rpow hb hx]
  have hinv : x ^ n < (b : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg hbpos.le, Real.rpow_one, ← one_div]
    exact (lt_div_iff₀ hbpos).mpr hpow
  have hroot : (x ^ n) ^ ((n : ℝ)⁻¹) < ((b : ℝ) ^ (-1 : ℝ)) ^ ((n : ℝ)⁻¹) :=
    Real.rpow_lt_rpow (by positivity) hinv (by positivity)
  have hnreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Real.rpow_mul hbpos.le, ← Real.rpow_natCast x n, ← Real.rpow_mul hx.le,
    mul_inv_cancel₀ hnreal, Real.rpow_one, ← div_eq_mul_inv] at hroot
  exact hroot

/-- Rigorous numerical bounds for the prototype expected SNR loss
$\delta_0 = \frac{1}{4} + \frac{27}{4\pi^2}$:
`0.93 < δ₀ < 0.94`, decibel loss `0.25 < -10 * log₁₀ δ₀ < 0.35` (`≈ 0.3 dB`), and high-SNR
spectral efficiency loss `0.08 < -log₂ δ₀ < 0.12` (`≈ 0.1 bps/Hz`). -/
theorem prototype_snrLoss_bounds :
    (0.93 < 1 / 4 + 27 / (4 * Real.pi ^ 2) ∧
      1 / 4 + 27 / (4 * Real.pi ^ 2) < 0.94) ∧
    (0.25 < -10 * Real.logb 10 (1 / 4 + 27 / (4 * Real.pi ^ 2)) ∧
      -10 * Real.logb 10 (1 / 4 + 27 / (4 * Real.pi ^ 2)) < 0.35) ∧
    (0.08 < -Real.logb 2 (1 / 4 + 27 / (4 * Real.pi ^ 2)) ∧
      -Real.logb 2 (1 / 4 + 27 / (4 * Real.pi ^ 2)) < 0.12) := by
  let δ₀ : ℝ := 1 / 4 + 27 / (4 * Real.pi ^ 2)
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := by linarith
  have hδ_lo_tight : (933 / 1000 : ℝ) < δ₀ := by
    calc (933 / 1000 : ℝ) < 1 / 4 + 27 / (4 * (3.1416 : ℝ) ^ 2) := by norm_num
      _ < 1 / 4 + 27 / (4 * Real.pi ^ 2) := by gcongr
  have hδ_hi_tight : δ₀ < (934 / 1000 : ℝ) := by
    calc 1 / 4 + 27 / (4 * Real.pi ^ 2) < 1 / 4 + 27 / (4 * (3.1415 : ℝ) ^ 2) := by gcongr
      _ < (934 / 1000 : ℝ) := by norm_num
  have hδ_pos : 0 < δ₀ := by linarith
  have hδ_bounds : (0.93 : ℝ) < δ₀ ∧ δ₀ < (0.94 : ℝ) :=
    ⟨by linarith, by linarith⟩
  have h10_lo : -(1 : ℝ) / (30 : ℕ) < Real.logb 10 δ₀ := by
    refine neg_div_nat_lt_logb (by norm_num) hδ_pos (by norm_num) ?_
    calc (1 : ℝ) < (933 / 1000 : ℝ) ^ 30 * 10 := by norm_num
      _ < δ₀ ^ 30 * 10 := by gcongr
  have h10_hi : Real.logb 10 δ₀ < -(1 : ℝ) / (40 : ℕ) := by
    refine logb_lt_neg_div_nat (by norm_num) hδ_pos (by norm_num) ?_
    calc δ₀ ^ 40 * 10 < (934 / 1000 : ℝ) ^ 40 * 10 := by gcongr
      _ < (1 : ℝ) := by norm_num
  have hdb_bounds : (0.25 : ℝ) < -10 * Real.logb 10 δ₀ ∧
      -10 * Real.logb 10 δ₀ < (0.35 : ℝ) := by
    norm_num at h10_lo h10_hi
    exact ⟨by linarith, by linarith⟩
  have h2_lo : -(1 : ℝ) / (9 : ℕ) < Real.logb 2 δ₀ := by
    refine neg_div_nat_lt_logb (by norm_num) hδ_pos (by norm_num) ?_
    calc (1 : ℝ) < (933 / 1000 : ℝ) ^ 9 * 2 := by norm_num
      _ < δ₀ ^ 9 * 2 := by gcongr
  have h2_hi : Real.logb 2 δ₀ < -(1 : ℝ) / (12 : ℕ) := by
    refine logb_lt_neg_div_nat (by norm_num) hδ_pos (by norm_num) ?_
    calc δ₀ ^ 12 * 2 < (934 / 1000 : ℝ) ^ 12 * 2 := by gcongr
      _ < (1 : ℝ) := by norm_num
  have hse_bounds : (0.08 : ℝ) < -Real.logb 2 δ₀ ∧ -Real.logb 2 δ₀ < (0.12 : ℝ) := by
    norm_num at h2_lo h2_hi
    exact ⟨by linarith, by linarith⟩
  exact ⟨hδ_bounds, hdb_bounds, hse_bounds⟩

/-- Numerical SNR, decibel, and high-SNR spectral efficiency loss bounds for the prototype
expectation `E[δ] := ∫ ω, localPrecodingSnrLoss (fun n ↦ θ n ω) ∂P` under `L = 4` RRUs and
i.i.d. uniform phase drifts on `(-π / 6, π / 6)`. -/
theorem expected_localPrecodingSnrLoss_prototype_bounds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin 4 → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun θ P)
    (hLaw : ∀ n : Fin 4, ProbabilityTheory.HasLaw (θ n)
      (TauCeti.Probability.uniformMeasure (-(Real.pi / 6)) (Real.pi / 6)) P) :
    let eDelta : ℝ := ∫ ω, localPrecodingSnrLoss (fun n ↦ θ n ω) ∂P
    (0.93 < eDelta ∧ eDelta < 0.94) ∧
    (0.25 < -10 * Real.logb 10 eDelta ∧ -10 * Real.logb 10 eDelta < 0.35) ∧
    (0.08 < -Real.logb 2 eDelta ∧ -Real.logb 2 eDelta < 0.12) := by
  intro eDelta
  have heq : eDelta = 1 / 4 + 27 / (4 * Real.pi ^ 2) :=
    expected_localPrecodingSnrLoss_prototype P θ hIndep hLaw
  simpa [eDelta, heq] using prototype_snrLoss_bounds

/-- High-SNR spectral efficiency loss limit: for any `0 < δ`,
$\lim_{\mathrm{SNR} \to \infty}
\bigl(\log_2(1 + \mathrm{SNR}) - \log_2(1 + \delta \cdot \mathrm{SNR})\bigr) = -\log_2(\delta)$. -/
theorem highSnr_seLoss_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun snr : ℝ ↦ Real.logb 2 (1 + snr) - Real.logb 2 (1 + δ * snr))
      Filter.atTop (nhds (-Real.logb 2 δ)) := by
  have hratio : Filter.Tendsto (fun snr : ℝ ↦ (1 + snr) / (1 + δ * snr))
      Filter.atTop (nhds (1 / δ)) := by
    have hinv : Filter.Tendsto (fun snr : ℝ ↦ snr⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have hnum : Filter.Tendsto (fun snr : ℝ ↦ snr⁻¹ + 1) Filter.atTop (nhds (0 + 1)) :=
      hinv.add tendsto_const_nhds
    have hden : Filter.Tendsto (fun snr : ℝ ↦ snr⁻¹ + δ) Filter.atTop (nhds (0 + δ)) :=
      hinv.add tendsto_const_nhds
    have hquot : Filter.Tendsto (fun snr : ℝ ↦ (snr⁻¹ + 1) / (snr⁻¹ + δ))
        Filter.atTop (nhds ((0 + 1) / (0 + δ))) :=
      hnum.div hden (by linarith)
    rw [zero_add, zero_add] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with snr hsnr
    have hne : snr ≠ 0 := hsnr.ne'
    field_simp [hne]
  have hlog_cont : ContinuousAt (Real.logb 2) (1 / δ) := by
    change ContinuousAt (fun x ↦ Real.log x / Real.log 2) (1 / δ)
    exact (Real.continuousAt_log (one_div_ne_zero hδ.ne')).div_const _
  have hlim : Filter.Tendsto (fun snr : ℝ ↦ Real.logb 2 ((1 + snr) / (1 + δ * snr)))
      Filter.atTop (nhds (-Real.logb 2 δ)) := by
    have hgoal_eq : Real.logb 2 (1 / δ) = -Real.logb 2 δ := by
      rw [one_div, Real.logb_inv]
    rw [← hgoal_eq]
    exact hlog_cont.tendsto.comp hratio
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with snr hsnr
  have h1 : 0 < 1 + snr := by linarith
  have h2 : 0 < 1 + δ * snr := by positivity
  rw [Real.logb_div h1.ne' h2.ne']

/-- Explicit product-measure witness constructing a probability space `(Ω, P)` and i.i.d.
random variables `θ : Fin L → Ω → ℝ` uniformly distributed on `(-θmax, θmax)` for any
`L : ℕ` and `0 < θmax`. -/
theorem exists_iid_uniform_phaseDrift (L : ℕ) {θmax : ℝ} (hθ : 0 < θmax) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (θ : Fin L → Ω → ℝ),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.iIndepFun θ P ∧
      ∀ n : Fin L, Measurable[mΩ] (θ n) ∧
        ProbabilityTheory.HasLaw (θ n)
          (TauCeti.Probability.uniformMeasure (-θmax) θmax) P := by
  have hlt : -θmax < θmax := by linarith
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-θmax) θmax) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt
  refine ⟨Fin L → ℝ, inferInstance,
    Measure.pi (fun _ : Fin L ↦ TauCeti.Probability.uniformMeasure (-θmax) θmax),
    fun n ω ↦ ω n, inferInstance, ?_, ?_⟩
  · exact ProbabilityTheory.iIndepFun_pi (X := fun (_ : Fin L) (x : ℝ) ↦ x)
      (fun _ ↦ aemeasurable_id)
  · intro n
    exact ⟨measurable_pi_apply n,
      (MeasureTheory.measurePreserving_eval
        (fun _ : Fin L ↦ TauCeti.Probability.uniformMeasure (-θmax) θmax) n).hasLaw⟩

end Papers.arxiv_2208_14048

end
