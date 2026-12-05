module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaoshen Cui, Haifan Yin, Li Tan, Marco Di
   Renzo, "A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave
   Communications", arXiv:2203.14636 (v1), https://arxiv.org/abs/2203.14636v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

/-!
# Multi-Subband Distance and Wideband Channel Estimation for RIS-Aided mmWave Systems

This module formalizes the wideband multi-subband signal model, the Matrix Pencil (MP) distance
estimator, the conventional sub-band minimum mean squared error (MMSE) channel estimator, the
proposed Joint MMSE (JMMSE) wideband channel and delay/distance estimator, the JMMSE channel
estimation error decomposition, and the wideband performance metrics from *A 3D Positioning-based
Channel Estimation Method for RIS-aided mmWave Communications* (`arXiv:2203.14636v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_14636.subbandFreq`, `Papers.arxiv_2203_14636.subbandFreqFin`,
  `Papers.arxiv_2203_14636.subbandWavelength`, `Papers.arxiv_2203_14636.subbandWavelengthFin`:
  sub-band center frequencies and wavelengths across $K$ wideband sub-bands.
- `Papers.arxiv_2203_14636.subbandNoisePower`, `Papers.arxiv_2203_14636.subbandTransmitPower`,
  `Papers.arxiv_2203_14636.subbandReceivedSignal`: per-subband noise power, equal transmit power
  allocation, and scalar received signal model.
- `Papers.arxiv_2203_14636.mpEigenvalue`, `Papers.arxiv_2203_14636.mpDistanceEstimate`,
  `Papers.arxiv_2203_14636.mpDistanceEstimate_eq_average_distance`,
  `Papers.arxiv_2203_14636.mpDistanceEstimate_eq_average_rus_ue_distance`: Matrix Pencil (MP)
  Hankel eigenvalue model, distance estimator, and exact distance recovery under the principal
  logarithm branch.
- `Papers.arxiv_2203_14636.mmseSubbandWeight`, `Papers.arxiv_2203_14636.mmseSubbandEst`,
  `Papers.arxiv_2203_14636.mmseVecEst`, `Papers.arxiv_2203_14636.mmseSubbandMseInvForm`,
  `Papers.arxiv_2203_14636.mmseSubbandMseFracForm`,
  `Papers.arxiv_2203_14636.mmseSubbandMseInvForm_eq_FracForm`: conventional per-subband MMSE
  estimator and equivalence of the inverse and fractional MSE forms.
- `Papers.arxiv_2203_14636.linearSubbandMse`,
  `Papers.arxiv_2203_14636.bochner_linearSubbandMse_eq`,
  `Papers.arxiv_2203_14636.bochner_mmseSubbandEst_mse_eq`,
  `Papers.arxiv_2203_14636.bochner_mmseSubbandEst_mse_inv_eq`,
  `Papers.arxiv_2203_14636.bochner_mmseSubbandEst_optimal`: algebraic and Bochner-integral
  derivations of the sub-band MMSE formula and minimum mean squared error optimality over all
  complex linear estimators.
- `Papers.arxiv_2203_14636.widebandReceivedVec`, `Papers.arxiv_2203_14636.jmmseWeightMatrix`,
  `Papers.arxiv_2203_14636.posDef_jmmseRegMatrix`, `Papers.arxiv_2203_14636.jmmseChannelEst`,
  `Papers.arxiv_2203_14636.jmmseChannelEst_diagonal_eq_mmseVecEst`,
  `Papers.arxiv_2203_14636.jmmseChannelError`,
  `Papers.arxiv_2203_14636.jmmseChannelError_eq`: wideband received vector, positive definiteness
  and nonsingularity of the regularized covariance matrix, JMMSE channel estimator, diagonal
  reduction to per-subband MMSE, and error decomposition into signal bias and filtered noise.
- `Papers.arxiv_2203_14636.delayResponseVec`, `Papers.arxiv_2203_14636.delayObjective`,
  `Papers.arxiv_2203_14636.delayObjective_le_at_true_delay`,
  `Papers.arxiv_2203_14636.rusUeDistance`,
  `Papers.arxiv_2203_14636.rusUeDistance_error_decomposition`: wideband delay response vector,
  matched-filter delay objective and global maximization at the true delay, and RUS-UE distance
  estimation error decomposition.
- `Papers.arxiv_2203_14636.widebandSnr`, `Papers.arxiv_2203_14636.widebandTotalSnr_eq`,
  `Papers.arxiv_2203_14636.sumCoordMse`, `Papers.arxiv_2203_14636.pointwiseChannelNmse`,
  `Papers.arxiv_2203_14636.channelNmse`, `Papers.arxiv_2203_14636.receiverThroughput`: wideband
  SNR, coordinate sum-MSE, normalized channel MSE, and receiver spectral efficiency.

## Source correspondence

- `\label{sec:multi-subbands}`: Multi-subband wideband parameters (`subbandFreq`, `subbandFreqFin`,
  `subbandNoisePower`, `subbandTransmitPower`).
- `\label{eq:y-mk}`: Sub-band received signal via the $m$-th RUS (`subbandReceivedSignal`).
- `\label{eq:MP-wavelength}`: Sub-band wavelength relation (`subbandWavelength`,
  `subbandWavelengthFin`).
- `\label{eq:MP-d}`, `\label{eq:MP-zn}`: Matrix Pencil distance estimator and eigenvalue phase
  relation (`mpDistanceEstimate`, `mpEigenvalue`, `mpDistanceEstimate_eq_average_distance`).
- `\label{sec:MMSE-independ}`,
  `\label{Eq:Hm est inden}`: Conventional per-subband MMSE channel estimator, MSE identity, and
  MMSE optimality (`mmseSubbandEst`, `mmseVecEst`, `mmseSubbandMseInvForm`,
  `mmseSubbandMseFracForm`, `mmseSubbandMseInvForm_eq_FracForm`, `bochner_mmseSubbandEst_mse_eq`,
  `bochner_mmseSubbandEst_mse_inv_eq`, `bochner_mmseSubbandEst_optimal`).
- `\label{Eq:channel broadband}`,
  `\label{eq:Hm-Channel MMSE est}`: Wideband received vector, nonsingularity of the regularized
  covariance matrix, and JMMSE channel estimator (`widebandReceivedVec`, `jmmseWeightMatrix`,
  `posDef_jmmseRegMatrix`, `jmmseChannelEst`, `jmmseChannelEst_diagonal_eq_mmseVecEst`).
- `\label{eq:delay of BS-RUS-UE}`, `\label{eq:d-UE-RUS}`: Delay response vector,
  delay correlation objective, and RUS-UE distance estimate (`delayResponseVec`, `delayObjective`,
  `delayObjective_le_at_true_delay`, `rusUeDistance`, `rusUeDistance_error_decomposition`).
- `\label{eq:err_mChannel}`: JMMSE channel error decomposition (`jmmseChannelError`,
  `jmmseChannelError_eq`, `jmmseChannelError_zero_noise`).
- `\label{sec:simulation}`, `\label{eq:NMSE CE}`:
  Simulation performance metrics (`widebandSnr`, `widebandTotalSnr_eq`, `sumCoordMse`,
  `pointwiseChannelNmse`, `channelNmse`, `receiverThroughput`).

## Formalization Notes

- Section IV, Eq. (55): under the paper's sub-band power definitions
  $\sigma_t^2 = P_t / K$ and $\sigma_n^2 = \bar{\sigma}^2 f_d$, the ratio of total wideband signal
  power $\|\bm{S}\tilde{\bm{w}}\|^2 = (P_t / K)\|\tilde{\bm{w}}\|^2$ to total $K$-subband noise
  power $\sum_{k=1}^K \sigma_n^2 = \bar{\sigma}^2 K f_d$ is
  $\frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K^2 f_d}$ (`widebandTotalSnr_eq`), differing
  from the printed RHS $\frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K f_d}$ by a factor of $K$
  for $K \ge 2$ (the printed RHS matches dividing by a single sub-band's noise power $\sigma_n^2$,
  proved in `widebandSnr_eq_signal_to_noise_ratio`); see `README.md#formalization-notes` and
  `Papers/arxiv_2203_14636/SourceErrata.lean`.
-/

public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace Papers.arxiv_2203_14636

/-! ### Multi-subband wideband signal model -/

/-- Center frequency $f_k = f_1 + (k - 1) f_d$ of the $k$-th sub-band (with 1-indexed
$k \in \mathbb{N}$), where $f_1$ is the first sub-band frequency and $f_d$ is the sub-band
bandwidth. -/
def subbandFreq (f_1 f_d : ℝ) (k : ℕ) : ℝ :=
  f_1 + ((k - 1 : ℕ) : ℝ) * f_d

theorem subbandFreq_def (f_1 f_d : ℝ) (k : ℕ) :
    subbandFreq f_1 f_d k = f_1 + ((k - 1 : ℕ) : ℝ) * f_d := by
  rfl

@[simp]
theorem subbandFreq_one (f_1 f_d : ℝ) :
    subbandFreq f_1 f_d 1 = f_1 := by
  simp [subbandFreq]

theorem subbandFreq_succ (f_1 f_d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    subbandFreq f_1 f_d (k + 1) = subbandFreq f_1 f_d k + f_d := by
  unfold subbandFreq
  have hcast : ((k : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hk).symm
  simp only [Nat.add_sub_cancel]
  rw [hcast]
  ring

theorem subbandFreq_pos {f_1 f_d : ℝ} (hf1 : 0 < f_1) (hfd : 0 ≤ f_d) (k : ℕ) :
    0 < subbandFreq f_1 f_d k := by
  unfold subbandFreq
  have hnonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) * f_d :=
    mul_nonneg (Nat.cast_nonneg _) hfd
  linarith

/-- Center frequency $f_k = f_1 + k f_d$ of a sub-band indexed by $k \in \mathrm{Fin}\,K$
(0-indexed counterpart to 1-indexed sub-band numbering). -/
def subbandFreqFin {K : ℕ} (f_1 f_d : ℝ) (k : Fin K) : ℝ :=
  f_1 + (k.val : ℝ) * f_d

theorem subbandFreqFin_def {K : ℕ} (f_1 f_d : ℝ) (k : Fin K) :
    subbandFreqFin f_1 f_d k = f_1 + (k.val : ℝ) * f_d := by
  rfl

theorem subbandFreqFin_eq_subbandFreq {K : ℕ} (f_1 f_d : ℝ) (k : Fin K) :
    subbandFreqFin f_1 f_d k = subbandFreq f_1 f_d (k.val + 1) := by
  simp [subbandFreqFin, subbandFreq]

theorem subbandFreqFin_pos {K : ℕ} {f_1 f_d : ℝ} (hf1 : 0 < f_1) (hfd : 0 ≤ f_d) (k : Fin K) :
    0 < subbandFreqFin f_1 f_d k := by
  rw [subbandFreqFin_eq_subbandFreq]
  exact subbandFreq_pos hf1 hfd (k.val + 1)

/-- Wavelength $\lambda_k = \frac{c}{f_1 + (k - 1) f_d}$ of the $k$-th sub-band (1-indexed), where
$c$ is the speed of light, $f_1$ is the first sub-band center frequency, and $f_d$ is the sub-band
bandwidth. -/
noncomputable def subbandWavelength (c f_1 f_d : ℝ) (k : ℕ) : ℝ :=
  c / (f_1 + ((k - 1 : ℕ) : ℝ) * f_d)

theorem subbandWavelength_def (c f_1 f_d : ℝ) (k : ℕ) :
    subbandWavelength c f_1 f_d k = c / (f_1 + ((k - 1 : ℕ) : ℝ) * f_d) := by
  rfl

theorem subbandWavelength_eq_div_subbandFreq (c f_1 f_d : ℝ) (k : ℕ) :
    subbandWavelength c f_1 f_d k = c / subbandFreq f_1 f_d k := by
  rfl

@[simp]
theorem subbandWavelength_one (c f_1 f_d : ℝ) :
    subbandWavelength c f_1 f_d 1 = c / f_1 := by
  simp [subbandWavelength]

theorem subbandWavelength_pos {c f_1 f_d : ℝ} (hc : 0 < c) (hf1 : 0 < f_1) (hfd : 0 ≤ f_d)
    (k : ℕ) : 0 < subbandWavelength c f_1 f_d k :=
  div_pos hc (subbandFreq_pos hf1 hfd k)

/-- Wavelength $\lambda_k = \frac{c}{f_1 + k f_d}$ of a sub-band indexed by
$k \in \mathrm{Fin}\,K$. -/
noncomputable def subbandWavelengthFin {K : ℕ} (c f_1 f_d : ℝ) (k : Fin K) : ℝ :=
  c / subbandFreqFin f_1 f_d k

theorem subbandWavelengthFin_def {K : ℕ} (c f_1 f_d : ℝ) (k : Fin K) :
    subbandWavelengthFin c f_1 f_d k = c / subbandFreqFin f_1 f_d k := by
  rfl

theorem subbandWavelengthFin_eq_subbandWavelength {K : ℕ} (c f_1 f_d : ℝ) (k : Fin K) :
    subbandWavelengthFin c f_1 f_d k = subbandWavelength c f_1 f_d (k.val + 1) := by
  simp [subbandWavelengthFin, subbandWavelength, subbandFreqFin]

theorem subbandWavelengthFin_pos {K : ℕ} {c f_1 f_d : ℝ} (hc : 0 < c) (hf1 : 0 < f_1)
    (hfd : 0 ≤ f_d) (k : Fin K) : 0 < subbandWavelengthFin c f_1 f_d k :=
  div_pos hc (subbandFreqFin_pos hf1 hfd k)

/-- Noise power $\sigma_n^2 = \bar{\sigma}^2 f_d$ in each sub-band of bandwidth $f_d$ under noise
power spectral density $\bar{\sigma}^2$. -/
def subbandNoisePower (σ_bar_sq f_d : ℝ) : ℝ :=
  σ_bar_sq * f_d

theorem subbandNoisePower_def (σ_bar_sq f_d : ℝ) :
    subbandNoisePower σ_bar_sq f_d = σ_bar_sq * f_d := by
  rfl

theorem subbandNoisePower_nonneg {σ_bar_sq f_d : ℝ} (hσ : 0 ≤ σ_bar_sq) (hfd : 0 ≤ f_d) :
    0 ≤ subbandNoisePower σ_bar_sq f_d :=
  mul_nonneg hσ hfd

theorem subbandNoisePower_pos {σ_bar_sq f_d : ℝ} (hσ : 0 < σ_bar_sq) (hfd : 0 < f_d) :
    0 < subbandNoisePower σ_bar_sq f_d :=
  mul_pos hσ hfd

theorem sum_subbandNoisePower (K : ℕ) (σ_bar_sq f_d : ℝ) :
    (∑ _k : Fin K, subbandNoisePower σ_bar_sq f_d) = σ_bar_sq * (K : ℝ) * f_d := by
  simp [subbandNoisePower]
  ring

/-- Per-subband transmit power $\sigma_t^2 = P_t / K$ under equal power allocation of total
transmit power $P_t$ across $K$ sub-bands. -/
noncomputable def subbandTransmitPower (P_t : ℝ) (K : ℕ) : ℝ :=
  P_t / (K : ℝ)

theorem subbandTransmitPower_def (P_t : ℝ) (K : ℕ) :
    subbandTransmitPower P_t K = P_t / (K : ℝ) := by
  rfl

theorem subbandTransmitPower_nonneg {P_t : ℝ} (hP : 0 ≤ P_t) (K : ℕ) :
    0 ≤ subbandTransmitPower P_t K :=
  div_nonneg hP (Nat.cast_nonneg K)

theorem subbandTransmitPower_pos {P_t : ℝ} {K : ℕ} (hP : 0 < P_t) (hK : 0 < K) :
    0 < subbandTransmitPower P_t K :=
  div_pos hP (Nat.cast_pos.mpr hK)

/-- Summing the equal per-subband transmit power $\sigma_t^2 = P_t / K$ across all $K$ sub-bands
recovers the total transmit power $P_t$ whenever $K \ne 0$. -/
theorem sum_subbandTransmitPower {K : ℕ} (P_t : ℝ) (hK : K ≠ 0) :
    (∑ _k : Fin K, subbandTransmitPower P_t K) = P_t := by
  have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  simp [subbandTransmitPower, mul_div_cancel₀ _ hK_real]

/-- Received signal $\tilde{r}_{m,k} = s_{m,k} \tilde{w}_{m,k} + \eta_{m,k}$ reflected by the
$m$-th RUS at sub-band $k$, where $s_{m,k}$ is the transmitted symbol, $\tilde{w}_{m,k}$ is the
cascaded channel coefficient, and $\eta_{m,k}$ is additive receiver noise. -/
def subbandReceivedSignal (s_mk w_mk η_mk : ℂ) : ℂ :=
  s_mk * w_mk + η_mk

theorem subbandReceivedSignal_def (s_mk w_mk η_mk : ℂ) :
    subbandReceivedSignal s_mk w_mk η_mk = s_mk * w_mk + η_mk := by
  rfl

@[simp]
theorem subbandReceivedSignal_zero_noise (s_mk w_mk : ℂ) :
    subbandReceivedSignal s_mk w_mk 0 = s_mk * w_mk := by
  simp [subbandReceivedSignal]

/-! ### Matrix Pencil (MP)-based distance estimator -/

/-- Matrix Pencil Hankel matrix product eigenvalue
$\ddot{z}_{\tilde{n}} = \exp\left(\frac{-j 2\pi (d_{t,\tilde{n}} + d_{r,\tilde{n}}) f_d}{c}\right)$
associated with the $\tilde{n}$-th unit of the $m$-th RUS. -/
noncomputable def mpEigenvalue (c f_d d_t d_r : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (2 * Real.pi * (d_t + d_r) * f_d / c : ℝ))

theorem mpEigenvalue_def (c f_d d_t d_r : ℝ) :
    mpEigenvalue c f_d d_t d_r =
      Complex.exp (-Complex.I * (2 * Real.pi * (d_t + d_r) * f_d / c : ℝ)) := by
  rfl

/-- Every Matrix Pencil eigenvalue lies on the complex unit circle:
$\|\ddot{z}_{\tilde{n}}\| = 1$. -/
@[simp]
theorem norm_mpEigenvalue (c f_d d_t d_r : ℝ) :
    ‖mpEigenvalue c f_d d_t d_r‖ = 1 := by
  unfold mpEigenvalue
  have h : (-Complex.I * (2 * Real.pi * (d_t + d_r) * f_d / c : ℝ)) =
      ((- (2 * Real.pi * (d_t + d_r) * f_d / c) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

theorem mpEigenvalue_ne_zero (c f_d d_t d_r : ℝ) :
    mpEigenvalue c f_d d_t d_r ≠ 0 :=
  Complex.exp_ne_zero _

/-- When the phase angle $\theta = -2\pi (d_t + d_r) f_d / c$ lies in the principal branch
$(-\pi, \pi]$, the principal complex logarithm of `mpEigenvalue` recovers $-j \theta$. -/
theorem log_mpEigenvalue {c f_d d_t d_r : ℝ}
    (h_lower : -Real.pi < -2 * Real.pi * (d_t + d_r) * f_d / c)
    (h_upper : -2 * Real.pi * (d_t + d_r) * f_d / c ≤ Real.pi) :
    Complex.log (mpEigenvalue c f_d d_t d_r) =
      -Complex.I * (2 * Real.pi * (d_t + d_r) * f_d / c : ℝ) := by
  unfold mpEigenvalue
  have h_eq : -1 * (2 * Real.pi * (d_t + d_r) * f_d / c) =
      -2 * Real.pi * (d_t + d_r) * f_d / c := by
    ring
  apply Complex.log_exp
  · simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, Complex.ofReal_im, mul_zero,
      Complex.neg_im, Complex.I_im, Complex.ofReal_re, zero_add]
    linarith
  · simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, Complex.ofReal_im, mul_zero,
      Complex.neg_im, Complex.I_im, Complex.ofReal_re, zero_add]
    linarith

/-- Matrix Pencil (MP) distance estimator
$\hat{d}_m = \frac{1}{\tilde{N}} \sum_{\tilde{n}=1}^{\tilde{N}}
\frac{c \log \ddot{z}_{\tilde{n}}}{-j 2\pi f_d} - d_{bs,m}$
for the distance between the UE and the $m$-th RUS. -/
noncomputable def mpDistanceEstimate {N_tilde : ℕ} (c f_d d_bs_m : ℝ)
    (z_ddot : Fin N_tilde → ℂ) : ℂ :=
  (1 / (N_tilde : ℂ)) *
    (∑ n : Fin N_tilde,
      (c : ℂ) * Complex.log (z_ddot n) / (-Complex.I * (2 * Real.pi * f_d : ℝ))) -
    (d_bs_m : ℂ)

theorem mpDistanceEstimate_def {N_tilde : ℕ} (c f_d d_bs_m : ℝ)
    (z_ddot : Fin N_tilde → ℂ) :
    mpDistanceEstimate c f_d d_bs_m z_ddot =
      (1 / (N_tilde : ℂ)) *
        (∑ n : Fin N_tilde,
          (c : ℂ) * Complex.log (z_ddot n) / (-Complex.I * (2 * Real.pi * f_d : ℝ))) -
        (d_bs_m : ℂ) := by
  rfl

/-- Under the principal branch conditions
$-\pi < -2\pi (d_{t,\tilde{n}} + d_{r,\tilde{n}}) f_d / c \le \pi$,
the Matrix Pencil distance estimator recovers the average total path length minus $d_{bs,m}$:
$\hat{d}_m = \frac{1}{\tilde{N}} \sum_{\tilde{n}=1}^{\tilde{N}}
(d_{t,\tilde{n}} + d_{r,\tilde{n}}) - d_{bs,m}$. -/
theorem mpDistanceEstimate_eq_average_distance {N_tilde : ℕ} {c f_d d_bs_m : ℝ}
    (d_t d_r : Fin N_tilde → ℝ) (hc : 0 < c) (hfd : 0 < f_d)
    (h_lower : ∀ n : Fin N_tilde, -Real.pi < -2 * Real.pi * (d_t n + d_r n) * f_d / c)
    (h_upper : ∀ n : Fin N_tilde, -2 * Real.pi * (d_t n + d_r n) * f_d / c ≤ Real.pi) :
    mpDistanceEstimate c f_d d_bs_m (fun n ↦ mpEigenvalue c f_d (d_t n) (d_r n)) =
      (((1 / (N_tilde : ℝ)) * ∑ n : Fin N_tilde, (d_t n + d_r n) - d_bs_m : ℝ) : ℂ) := by
  unfold mpDistanceEstimate
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfd_ne : (f_d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hfd)
  have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have h_term : ∀ n : Fin N_tilde,
      (c : ℂ) * Complex.log (mpEigenvalue c f_d (d_t n) (d_r n)) /
        (-Complex.I * (2 * Real.pi * f_d : ℝ)) = ((d_t n + d_r n : ℝ) : ℂ) := by
    intro n
    rw [log_mpEigenvalue (h_lower n) (h_upper n)]
    push_cast
    field_simp [hc_ne, hpi_ne, hfd_ne, hI_ne]
  have h_sum :
      (∑ n : Fin N_tilde,
        (c : ℂ) * Complex.log (mpEigenvalue c f_d (d_t n) (d_r n)) /
          (-Complex.I * (2 * Real.pi * f_d : ℝ))) =
        ∑ n : Fin N_tilde, ((d_t n + d_r n : ℝ) : ℂ) :=
    Finset.sum_congr rfl (fun n _ ↦ h_term n)
  rw [h_sum]
  push_cast
  ring

/-- Specialization of `mpDistanceEstimate_eq_average_distance`: when the BS-unit distance equals
$d_{bs,m}$ for every unit in the $m$-th RUS ($d_{t,\tilde{n}} = d_{bs,m}$), the Matrix Pencil
distance estimator recovers the exact average unit-to-UE distance
$\frac{1}{\tilde{N}} \sum_{\tilde{n}=1}^{\tilde{N}} d_{r,\tilde{n}}$. -/
theorem mpDistanceEstimate_eq_average_rus_ue_distance {N_tilde : ℕ} {c f_d d_bs_m : ℝ}
    (d_t d_r : Fin N_tilde → ℝ) (hN : 0 < N_tilde) (hc : 0 < c) (hfd : 0 < f_d)
    (h_lower : ∀ n : Fin N_tilde, -Real.pi < -2 * Real.pi * (d_t n + d_r n) * f_d / c)
    (h_upper : ∀ n : Fin N_tilde, -2 * Real.pi * (d_t n + d_r n) * f_d / c ≤ Real.pi)
    (hdt : ∀ n : Fin N_tilde, d_t n = d_bs_m) :
    mpDistanceEstimate c f_d d_bs_m (fun n ↦ mpEigenvalue c f_d (d_t n) (d_r n)) =
      (((1 / (N_tilde : ℝ)) * ∑ n : Fin N_tilde, d_r n : ℝ) : ℂ) := by
  rw [mpDistanceEstimate_eq_average_distance d_t d_r hc hfd h_lower h_upper]
  congr 1
  have hN_ne : (N_tilde : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hsum : (∑ n : Fin N_tilde, (d_t n + d_r n)) =
      (N_tilde : ℝ) * d_bs_m + ∑ n : Fin N_tilde, d_r n := by
    rw [Finset.sum_add_distrib]
    have hdt_sum : (∑ n : Fin N_tilde, d_t n) = (N_tilde : ℝ) * d_bs_m := by
      simp [hdt]
    rw [hdt_sum]
  rw [hsum]
  field_simp [hN_ne]
  ring

/-! ### Conventional sub-band MMSE channel estimation and MSE optimality -/

/-- Linear MMSE filter weight
$c_{\mathrm{MMSE}} = R_{m,k} s_{m,k}^* (\sigma_t^2 R_{m,k} + \sigma_n^2)^{-1}$
for estimating the cascaded channel $\tilde{w}_{m,k}$ from $\tilde{r}_{m,k}$. -/
noncomputable def mmseSubbandWeight (R_mk : ℝ) (s_mk : ℂ) (σ_t_sq σ_n_sq : ℝ) : ℂ :=
  (R_mk : ℂ) * star s_mk * (((σ_t_sq * R_mk + σ_n_sq)⁻¹ : ℝ) : ℂ)

theorem mmseSubbandWeight_def (R_mk : ℝ) (s_mk : ℂ) (σ_t_sq σ_n_sq : ℝ) :
    mmseSubbandWeight R_mk s_mk σ_t_sq σ_n_sq =
      (R_mk : ℂ) * star s_mk * (((σ_t_sq * R_mk + σ_n_sq)⁻¹ : ℝ) : ℂ) := by
  rfl

/-- Conventional sub-band MMSE channel estimator
$\hat{w}_{m,k} = R_{m,k} s_{m,k}^* (\sigma_t^2 R_{m,k} + \sigma_n^2)^{-1} \tilde{r}_{m,k}$
for the $k$-th sub-band via the $m$-th RUS. -/
noncomputable def mmseSubbandEst (R_mk : ℝ) (s_mk : ℂ) (σ_t_sq σ_n_sq : ℝ) (r_mk : ℂ) : ℂ :=
  (R_mk : ℂ) * star s_mk * (((σ_t_sq * R_mk + σ_n_sq)⁻¹ : ℝ) : ℂ) * r_mk

theorem mmseSubbandEst_def (R_mk : ℝ) (s_mk : ℂ) (σ_t_sq σ_n_sq : ℝ) (r_mk : ℂ) :
    mmseSubbandEst R_mk s_mk σ_t_sq σ_n_sq r_mk =
      (R_mk : ℂ) * star s_mk * (((σ_t_sq * R_mk + σ_n_sq)⁻¹ : ℝ) : ℂ) * r_mk := by
  rfl

theorem mmseSubbandEst_eq_weight_mul (R_mk : ℝ) (s_mk : ℂ) (σ_t_sq σ_n_sq : ℝ) (r_mk : ℂ) :
    mmseSubbandEst R_mk s_mk σ_t_sq σ_n_sq r_mk =
      mmseSubbandWeight R_mk s_mk σ_t_sq σ_n_sq * r_mk := by
  rfl

/-- Estimated cascaded channel vector $\hat{\bm{w}}_m = [\hat{w}_{m,1}, \dots, \hat{w}_{m,K}]^T$
obtained by applying the sub-band MMSE estimator independently across all $K$ sub-bands. -/
noncomputable def mmseVecEst {K : ℕ} (R_m : Fin K → ℝ) (s_m : Fin K → ℂ) (σ_t_sq σ_n_sq : ℝ)
    (r_m : Fin K → ℂ) : Fin K → ℂ :=
  fun k ↦ mmseSubbandEst (R_m k) (s_m k) σ_t_sq σ_n_sq (r_m k)

theorem mmseVecEst_def {K : ℕ} (R_m : Fin K → ℝ) (s_m : Fin K → ℂ) (σ_t_sq σ_n_sq : ℝ)
    (r_m : Fin K → ℂ) :
    mmseVecEst R_m s_m σ_t_sq σ_n_sq r_m =
      fun k ↦ mmseSubbandEst (R_m k) (s_m k) σ_t_sq σ_n_sq (r_m k) := by
  rfl

@[simp, grind =]
theorem mmseVecEst_apply {K : ℕ} (R_m : Fin K → ℝ) (s_m : Fin K → ℂ) (σ_t_sq σ_n_sq : ℝ)
    (r_m : Fin K → ℂ) (k : Fin K) :
    mmseVecEst R_m s_m σ_t_sq σ_n_sq r_m k =
      mmseSubbandEst (R_m k) (s_m k) σ_t_sq σ_n_sq (r_m k) := by
  rfl

/-- Inverse-SNR expression
$\mathcal{M}_{m,k} = R_{m,k} \left(1 + \frac{\sigma_t^2}{\sigma_n^2} R_{m,k}\right)^{-1}$
for the sub-band MMSE mean squared error. -/
noncomputable def mmseSubbandMseInvForm (R_mk σ_t_sq σ_n_sq : ℝ) : ℝ :=
  R_mk * (1 + (σ_t_sq / σ_n_sq) * R_mk)⁻¹

theorem mmseSubbandMseInvForm_def (R_mk σ_t_sq σ_n_sq : ℝ) :
    mmseSubbandMseInvForm R_mk σ_t_sq σ_n_sq = R_mk * (1 + (σ_t_sq / σ_n_sq) * R_mk)⁻¹ := by
  rfl

/-- Rational-fraction expression
$\mathcal{M}_{m,k} = \frac{R_{m,k} \sigma_n^2}{\sigma_t^2 R_{m,k} + \sigma_n^2}$
for the sub-band MMSE mean squared error. -/
noncomputable def mmseSubbandMseFracForm (R_mk σ_t_sq σ_n_sq : ℝ) : ℝ :=
  R_mk * σ_n_sq / (σ_t_sq * R_mk + σ_n_sq)

theorem mmseSubbandMseFracForm_def (R_mk σ_t_sq σ_n_sq : ℝ) :
    mmseSubbandMseFracForm R_mk σ_t_sq σ_n_sq = R_mk * σ_n_sq / (σ_t_sq * R_mk + σ_n_sq) := by
  rfl

/-- Equivalence of the inverse-SNR and fractional forms of the sub-band MMSE mean squared error
whenever $\sigma_n^2 \ne 0$:
$R_{m,k} \left(1 + \frac{\sigma_t^2}{\sigma_n^2} R_{m,k}\right)^{-1} =
\frac{R_{m,k} \sigma_n^2}{\sigma_t^2 R_{m,k} + \sigma_n^2}$. -/
theorem mmseSubbandMseInvForm_eq_FracForm {R_mk σ_t_sq σ_n_sq : ℝ} (hσn : σ_n_sq ≠ 0) :
    mmseSubbandMseInvForm R_mk σ_t_sq σ_n_sq = mmseSubbandMseFracForm R_mk σ_t_sq σ_n_sq := by
  unfold mmseSubbandMseInvForm mmseSubbandMseFracForm
  have h1 : 1 + σ_t_sq / σ_n_sq * R_mk = (σ_t_sq * R_mk + σ_n_sq) / σ_n_sq := by
    field_simp [hσn]
    ring
  rw [h1, inv_div, mul_div_assoc]

/-- Second-moment mean squared error
$\mathbb{E}[\|c \tilde{r}_{m,k} - \tilde{w}_{m,k}\|^2] =
\|c s_{m,k} - 1\|^2 R_{m,k} + \|c\|^2 \sigma_n^2$
of a general complex linear estimator $c \in \mathbb{C}$ applied to
$\tilde{r}_{m,k} = s_{m,k} \tilde{w}_{m,k} + \eta_{m,k}$ under uncorrelated signal and noise
with $\mathbb{E}[\|\tilde{w}_{m,k}\|^2] = R_{m,k}$ and
$\mathbb{E}[\|\eta_{m,k}\|^2] = \sigma_n^2$. -/
noncomputable def linearSubbandMse (R_mk : ℝ) (s_mk : ℂ) (σ_n_sq : ℝ) (c : ℂ) : ℝ :=
  ‖c * s_mk - 1‖ ^ 2 * R_mk + ‖c‖ ^ 2 * σ_n_sq

theorem linearSubbandMse_def (R_mk : ℝ) (s_mk : ℂ) (σ_n_sq : ℝ) (c : ℂ) :
    linearSubbandMse R_mk s_mk σ_n_sq c = ‖c * s_mk - 1‖ ^ 2 * R_mk + ‖c‖ ^ 2 * σ_n_sq := by
  rfl

private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Pointwise quadratic expansion of the estimation error
$\|c \tilde{r}_{m,k} - \tilde{w}_{m,k}\|^2$ into signal error, noise error, and the real
cross-correlation term. -/
theorem norm_sq_linear_subband_error (c s_mk w_mk η_mk : ℂ) :
    ‖c * subbandReceivedSignal s_mk w_mk η_mk - w_mk‖ ^ 2 =
      ‖c * s_mk - 1‖ ^ 2 * ‖w_mk‖ ^ 2 + ‖c‖ ^ 2 * ‖η_mk‖ ^ 2 +
        2 * (((c * s_mk - 1) * star c).re * (w_mk * star η_mk).re -
             ((c * s_mk - 1) * star c).im * (w_mk * star η_mk).im) := by
  unfold subbandReceivedSignal
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.one_re, Complex.star_def, Complex.conj_re, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.one_im, Complex.conj_im]
  ring

/-- Completion of the square for the second-moment MSE of a general complex linear filter $c$:
$\|c s_{m,k} - 1\|^2 R_{m,k} + \|c\|^2 \sigma_n^2 =
\frac{R_{m,k} \sigma_n^2}{\sigma_t^2 R_{m,k} + \sigma_n^2} +
(\sigma_t^2 R_{m,k} + \sigma_n^2) \|c - c_{\mathrm{MMSE}}\|^2$. -/
theorem linearSubbandMse_eq_mmse_add_sq {R_mk : ℝ} {s_mk : ℂ} {σ_t_sq σ_n_sq : ℝ}
    (hs : ‖s_mk‖ ^ 2 = σ_t_sq) (hden : σ_t_sq * R_mk + σ_n_sq ≠ 0) (c : ℂ) :
    linearSubbandMse R_mk s_mk σ_n_sq c =
      mmseSubbandMseFracForm R_mk σ_t_sq σ_n_sq +
        (σ_t_sq * R_mk + σ_n_sq) * ‖c - mmseSubbandWeight R_mk s_mk σ_t_sq σ_n_sq‖ ^ 2 := by
  unfold linearSubbandMse mmseSubbandMseFracForm mmseSubbandWeight
  have hs_re_im : s_mk.re ^ 2 + s_mk.im ^ 2 = σ_t_sq := by
    rw [← norm_sq_eq_re_sq_add_im_sq, hs]
  set D := σ_t_sq * R_mk + σ_n_sq
  have hD : D⁻¹ * D = 1 := inv_mul_cancel₀ hden
  have hdiv : R_mk * σ_n_sq / D * D = R_mk * σ_n_sq := div_mul_cancel₀ _ hden
  apply mul_right_cancel₀ hden
  simp only [norm_sq_eq_re_sq_add_im_sq, Complex.sub_re, Complex.mul_re, Complex.one_re,
    Complex.star_def, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.mul_im, Complex.one_im, Complex.conj_im, mul_zero, sub_zero, add_zero, zero_mul,
    zero_add]
  calc
    (((c.re * s_mk.re - c.im * s_mk.im - 1) ^ 2 + (c.re * s_mk.im + c.im * s_mk.re) ^ 2) *
        R_mk + (c.re ^ 2 + c.im ^ 2) * σ_n_sq) * D
      = R_mk * σ_n_sq +
          ((c.re * D - R_mk * s_mk.re) ^ 2 + (c.im * D + R_mk * s_mk.im) ^ 2) := by
        change (((c.re * s_mk.re - c.im * s_mk.im - 1) ^ 2 +
            (c.re * s_mk.im + c.im * s_mk.re) ^ 2) * R_mk +
            (c.re ^ 2 + c.im ^ 2) * σ_n_sq) * (σ_t_sq * R_mk + σ_n_sq) =
          R_mk * σ_n_sq +
            ((c.re * (σ_t_sq * R_mk + σ_n_sq) - R_mk * s_mk.re) ^ 2 +
              (c.im * (σ_t_sq * R_mk + σ_n_sq) + R_mk * s_mk.im) ^ 2)
        rw [← hs_re_im]
        ring
    _ = R_mk * σ_n_sq / D * D +
          ((c.re * D - R_mk * s_mk.re * (D⁻¹ * D)) ^ 2 +
            (c.im * D + R_mk * s_mk.im * (D⁻¹ * D)) ^ 2) := by
        rw [hdiv, hD, mul_one, mul_one]
    _ = (R_mk * σ_n_sq / D +
          D * ((c.re - R_mk * s_mk.re * D⁻¹) ^ 2 + (c.im - R_mk * -s_mk.im * D⁻¹) ^ 2)) * D := by
        ring

/-- Evaluating the algebraic second-moment MSE at the MMSE weight $c_{\mathrm{MMSE}}$ yields the
closed-form MMSE expressions $\frac{R_{m,k}\sigma_n^2}{\sigma_t^2 R_{m,k} + \sigma_n^2}$ and
$R_{m,k}(1 + \frac{\sigma_t^2}{\sigma_n^2} R_{m,k})^{-1}$. -/
theorem linearSubbandMse_mmseSubbandWeight {R_mk : ℝ} {s_mk : ℂ} {σ_t_sq σ_n_sq : ℝ}
    (hs : ‖s_mk‖ ^ 2 = σ_t_sq) (hden : σ_t_sq * R_mk + σ_n_sq ≠ 0) :
    linearSubbandMse R_mk s_mk σ_n_sq (mmseSubbandWeight R_mk s_mk σ_t_sq σ_n_sq) =
      mmseSubbandMseFracForm R_mk σ_t_sq σ_n_sq := by
  rw [linearSubbandMse_eq_mmse_add_sq hs hden]
  simp

/-- Algebraic MMSE optimality: for any complex filter weight $c \in \mathbb{C}$, when
$\sigma_t^2 R_{m,k} + \sigma_n^2 > 0$, the MMSE weight achieves the minimum second-moment MSE. -/
theorem mmseSubbandMseFracForm_le_linearSubbandMse {R_mk : ℝ} {s_mk : ℂ} {σ_t_sq σ_n_sq : ℝ}
    (hs : ‖s_mk‖ ^ 2 = σ_t_sq) (hden : 0 < σ_t_sq * R_mk + σ_n_sq) (c : ℂ) :
    mmseSubbandMseFracForm R_mk σ_t_sq σ_n_sq ≤ linearSubbandMse R_mk s_mk σ_n_sq c := by
  rw [linearSubbandMse_eq_mmse_add_sq hs (ne_of_gt hden) c]
  have hnonneg : 0 ≤ (σ_t_sq * R_mk + σ_n_sq) *
      ‖c - mmseSubbandWeight R_mk s_mk σ_t_sq σ_n_sq‖ ^ 2 :=
    mul_nonneg (le_of_lt hden) (sq_nonneg _)
  linarith

/-- Bochner-integral second-moment identity: over any measure space $(\Omega, \mu)$, if the random
sub-band channel $w : \Omega \to \mathbb{C}$ and noise $\eta : \Omega \to \mathbb{C}$ have second
moments $\int \|w(\omega)\|^2\,d\mu = R_{m,k}$ and $\int \|\eta(\omega)\|^2\,d\mu = \sigma_n^2$ and
are uncorrelated ($\int w(\omega)\eta(\omega)^*\,d\mu = 0$), then the expected squared error of any
linear estimator $c \tilde{r}_{m,k}$ equals `linearSubbandMse R_mk s_mk σ_n_sq c`. -/
theorem bochner_linearSubbandMse_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w η : Ω → ℂ} {R_mk : ℝ} {s_mk : ℂ} {σ_n_sq : ℝ} (c : ℂ)
    (hw_int : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ)
    (hη_int : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ)
    (hwη_int : Integrable (fun ω ↦ w ω * star (η ω)) μ)
    (hw_mom : (∫ ω, ‖w ω‖ ^ 2 ∂μ) = R_mk)
    (hη_mom : (∫ ω, ‖η ω‖ ^ 2 ∂μ) = σ_n_sq)
    (hwη_uncorr : (∫ ω, w ω * star (η ω) ∂μ) = 0) :
    (∫ ω, ‖c * subbandReceivedSignal s_mk (w ω) (η ω) - w ω‖ ^ 2 ∂μ) =
      linearSubbandMse R_mk s_mk σ_n_sq c := by
  have hre_int : Integrable (fun ω ↦ (w ω * star (η ω)).re) μ := hwη_int.re
  have him_int : Integrable (fun ω ↦ (w ω * star (η ω)).im) μ := hwη_int.im
  have hre_zero : (∫ ω, (w ω * star (η ω)).re ∂μ) = 0 := by
    change (∫ ω, Complex.reCLM (w ω * star (η ω)) ∂μ) = 0
    rw [Complex.reCLM.integral_comp_comm hwη_int, hwη_uncorr, map_zero]
  have him_zero : (∫ ω, (w ω * star (η ω)).im ∂μ) = 0 := by
    change (∫ ω, Complex.imCLM (w ω * star (η ω)) ∂μ) = 0
    rw [Complex.imCLM.integral_comp_comm hwη_int, hwη_uncorr, map_zero]
  have h_expand : (fun ω ↦ ‖c * subbandReceivedSignal s_mk (w ω) (η ω) - w ω‖ ^ 2) =
      fun ω ↦ (‖c * s_mk - 1‖ ^ 2 * ‖w ω‖ ^ 2 + ‖c‖ ^ 2 * ‖η ω‖ ^ 2) +
        (2 * ((c * s_mk - 1) * star c).re * (w ω * star (η ω)).re -
         2 * ((c * s_mk - 1) * star c).im * (w ω * star (η ω)).im) := by
    ext ω
    rw [norm_sq_linear_subband_error]
    ring
  rw [h_expand]
  have hint1 : Integrable (fun ω ↦ ‖c * s_mk - 1‖ ^ 2 * ‖w ω‖ ^ 2 + ‖c‖ ^ 2 * ‖η ω‖ ^ 2) μ :=
    (hw_int.const_mul _).add (hη_int.const_mul _)
  have hint2 : Integrable
      (fun ω ↦ 2 * ((c * s_mk - 1) * star c).re * (w ω * star (η ω)).re -
        2 * ((c * s_mk - 1) * star c).im * (w ω * star (η ω)).im) μ :=
    (hre_int.const_mul _).sub (him_int.const_mul _)
  rw [integral_add hint1 hint2,
    integral_add (hw_int.const_mul _) (hη_int.const_mul _),
    integral_sub (hre_int.const_mul _) (him_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hw_mom, hη_mom, hre_zero, him_zero]
  unfold linearSubbandMse
  ring

/-- Bochner-integral derivation of the sub-band MMSE mean squared error:
$\int \|\hat{w}_{m,k}(\omega) - \tilde{w}_{m,k}(\omega)\|^2\,d\mu =
\frac{R_{m,k}\sigma_n^2}{\sigma_t^2 R_{m,k} + \sigma_n^2} =
R_{m,k}\left(1 + \frac{\sigma_t^2}{\sigma_n^2} R_{m,k}\right)^{-1}$. -/
theorem bochner_mmseSubbandEst_mse_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w η : Ω → ℂ} {R_mk : ℝ} {s_mk : ℂ} {σ_t_sq σ_n_sq : ℝ}
    (hw_int : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ)
    (hη_int : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ)
    (hwη_int : Integrable (fun ω ↦ w ω * star (η ω)) μ)
    (hw_mom : (∫ ω, ‖w ω‖ ^ 2 ∂μ) = R_mk)
    (hη_mom : (∫ ω, ‖η ω‖ ^ 2 ∂μ) = σ_n_sq)
    (hwη_uncorr : (∫ ω, w ω * star (η ω) ∂μ) = 0)
    (hs : ‖s_mk‖ ^ 2 = σ_t_sq)
    (hden : σ_t_sq * R_mk + σ_n_sq ≠ 0) :
    (∫ ω, ‖mmseSubbandEst R_mk s_mk σ_t_sq σ_n_sq
        (subbandReceivedSignal s_mk (w ω) (η ω)) - w ω‖ ^ 2 ∂μ) =
      mmseSubbandMseFracForm R_mk σ_t_sq σ_n_sq := by
  simp only [mmseSubbandEst_eq_weight_mul]
  rw [bochner_linearSubbandMse_eq μ (mmseSubbandWeight R_mk s_mk σ_t_sq σ_n_sq)
    hw_int hη_int hwη_int hw_mom hη_mom hwη_uncorr]
  exact linearSubbandMse_mmseSubbandWeight hs hden

/-- Bochner-integral derivation of the inverse-SNR form of the sub-band MMSE mean squared error:
$\int \|\hat{w}_{m,k}(\omega) - \tilde{w}_{m,k}(\omega)\|^2\,d\mu =
R_{m,k}\left(1 + \frac{\sigma_t^2}{\sigma_n^2} R_{m,k}\right)^{-1}$. -/
theorem bochner_mmseSubbandEst_mse_inv_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w η : Ω → ℂ} {R_mk : ℝ} {s_mk : ℂ} {σ_t_sq σ_n_sq : ℝ}
    (hw_int : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ)
    (hη_int : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ)
    (hwη_int : Integrable (fun ω ↦ w ω * star (η ω)) μ)
    (hw_mom : (∫ ω, ‖w ω‖ ^ 2 ∂μ) = R_mk)
    (hη_mom : (∫ ω, ‖η ω‖ ^ 2 ∂μ) = σ_n_sq)
    (hwη_uncorr : (∫ ω, w ω * star (η ω) ∂μ) = 0)
    (hs : ‖s_mk‖ ^ 2 = σ_t_sq)
    (hσn : σ_n_sq ≠ 0)
    (hden : σ_t_sq * R_mk + σ_n_sq ≠ 0) :
    (∫ ω, ‖mmseSubbandEst R_mk s_mk σ_t_sq σ_n_sq
        (subbandReceivedSignal s_mk (w ω) (η ω)) - w ω‖ ^ 2 ∂μ) =
      mmseSubbandMseInvForm R_mk σ_t_sq σ_n_sq := by
  rw [bochner_mmseSubbandEst_mse_eq μ hw_int hη_int hwη_int hw_mom hη_mom hwη_uncorr hs hden,
    mmseSubbandMseInvForm_eq_FracForm hσn]

/-- Bochner-integral minimum mean squared error optimality of `mmseSubbandEst`: for every complex
linear weight $c \in \mathbb{C}$, when $R_{m,k} \ge 0$, $\sigma_t^2 \ge 0$, and $\sigma_n^2 > 0$,
$\int \|\hat{w}_{m,k}(\omega) - \tilde{w}_{m,k}(\omega)\|^2\,d\mu \le
\int \|c \tilde{r}_{m,k}(\omega) - \tilde{w}_{m,k}(\omega)\|^2\,d\mu$. -/
theorem bochner_mmseSubbandEst_optimal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {w η : Ω → ℂ} {R_mk : ℝ} {s_mk : ℂ} {σ_t_sq σ_n_sq : ℝ} (c : ℂ)
    (hw_int : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ)
    (hη_int : Integrable (fun ω ↦ ‖η ω‖ ^ 2) μ)
    (hwη_int : Integrable (fun ω ↦ w ω * star (η ω)) μ)
    (hw_mom : (∫ ω, ‖w ω‖ ^ 2 ∂μ) = R_mk)
    (hη_mom : (∫ ω, ‖η ω‖ ^ 2 ∂μ) = σ_n_sq)
    (hwη_uncorr : (∫ ω, w ω * star (η ω) ∂μ) = 0)
    (hs : ‖s_mk‖ ^ 2 = σ_t_sq)
    (hR : 0 ≤ R_mk) (hσt : 0 ≤ σ_t_sq) (hσn : 0 < σ_n_sq) :
    (∫ ω, ‖mmseSubbandEst R_mk s_mk σ_t_sq σ_n_sq
        (subbandReceivedSignal s_mk (w ω) (η ω)) - w ω‖ ^ 2 ∂μ) ≤
      (∫ ω, ‖c * subbandReceivedSignal s_mk (w ω) (η ω) - w ω‖ ^ 2 ∂μ) := by
  have hden : 0 < σ_t_sq * R_mk + σ_n_sq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hσt hR) hσn
  rw [bochner_mmseSubbandEst_mse_eq μ hw_int hη_int hwη_int hw_mom hη_mom hwη_uncorr hs
      (ne_of_gt hden),
    bochner_linearSubbandMse_eq μ c hw_int hη_int hwη_int hw_mom hη_mom hwη_uncorr]
  exact mmseSubbandMseFracForm_le_linearSubbandMse hs hden c

/-! ### Proposed Joint MMSE (JMMSE) wideband channel and distance estimator -/

/-- Wideband received signal vector $\tilde{\bm{r}}_m = \bm{S}_m \tilde{\bm{w}}_m + \bm{\eta}_m$
across all $K$ sub-bands via the $m$-th RUS, where
$\bm{S}_m = \mathrm{diag}(s_{m,1}, \dots, s_{m,K})$. -/
def widebandReceivedVec {K : ℕ} (s_m w_m η_m : Fin K → ℂ) : Fin K → ℂ :=
  Matrix.mulVec (Matrix.diagonal s_m) w_m + η_m

theorem widebandReceivedVec_def {K : ℕ} (s_m w_m η_m : Fin K → ℂ) :
    widebandReceivedVec s_m w_m η_m = Matrix.mulVec (Matrix.diagonal s_m) w_m + η_m := by
  rfl

/-- Each component of the wideband received signal vector coincides with the scalar sub-band
received signal model $\tilde{r}_{m,k} = s_{m,k} \tilde{w}_{m,k} + \eta_{m,k}$. -/
@[simp, grind =]
theorem widebandReceivedVec_apply {K : ℕ} (s_m w_m η_m : Fin K → ℂ) (k : Fin K) :
    widebandReceivedVec s_m w_m η_m k = subbandReceivedSignal (s_m k) (w_m k) (η_m k) := by
  simp [widebandReceivedVec, subbandReceivedSignal, Matrix.mulVec_diagonal]

/-- JMMSE filtering weight matrix
$\bm{A} = \bm{R}_m \left(\bm{R}_m + \frac{\alpha \sigma_n^2}{\sigma_t^2} \bm{I}\right)^{-1}$,
where $\bm{R}_m$ is the $K \times K$ frequency-domain channel covariance matrix and $\alpha$ is the
regularization parameter. -/
noncomputable def jmmseWeightMatrix {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_n_sq σ_t_sq : ℝ) : Matrix (Fin K) (Fin K) ℂ :=
  R_m * (R_m + ((α * σ_n_sq / σ_t_sq : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹

theorem jmmseWeightMatrix_def {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_n_sq σ_t_sq : ℝ) :
    jmmseWeightMatrix R_m α σ_n_sq σ_t_sq =
      R_m * (R_m + ((α * σ_n_sq / σ_t_sq : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ))⁻¹ := by
  rfl

/-- Whenever the frequency-domain channel covariance matrix $\bm{R}_m$ is Hermitian positive
semidefinite and $\frac{\alpha \sigma_n^2}{\sigma_t^2} > 0$, the regularized covariance matrix
$\bm{R}_m + \frac{\alpha \sigma_n^2}{\sigma_t^2} \bm{I}$ is strictly positive definite (and hence
nonsingular, guarding the matrix inverse in `jmmseWeightMatrix`). -/
theorem posDef_jmmseRegMatrix {K : ℕ} {R_m : Matrix (Fin K) (Fin K) ℂ}
    {α σ_n_sq σ_t_sq : ℝ} (hR : R_m.PosSemidef) (hreg : 0 < α * σ_n_sq / σ_t_sq) :
    (R_m + ((α * σ_n_sq / σ_t_sq : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosDef := by
  have hposI :
      (((α * σ_n_sq / σ_t_sq : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).PosDef := by
    have hsmul :
        (((α * σ_n_sq / σ_t_sq : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) =
          (α * σ_n_sq / σ_t_sq) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
      ext i j; simp [Matrix.smul_apply]
    rw [hsmul]
    exact Matrix.PosDef.one.smul hreg
  exact hposI.posSemidef_add hR

/-- Nonsingularity of the JMMSE regularized covariance matrix
$\bm{R}_m + \frac{\alpha \sigma_n^2}{\sigma_t^2} \bm{I}$ under positive semidefinite $\bm{R}_m$
and positive regularization $\frac{\alpha \sigma_n^2}{\sigma_t^2} > 0$. -/
theorem isUnit_det_jmmseRegMatrix {K : ℕ} {R_m : Matrix (Fin K) (Fin K) ℂ}
    {α σ_n_sq σ_t_sq : ℝ} (hR : R_m.PosSemidef) (hreg : 0 < α * σ_n_sq / σ_t_sq) :
    IsUnit (R_m + ((α * σ_n_sq / σ_t_sq : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_jmmseRegMatrix hR hreg).isUnit

/-- Proposed JMMSE wideband channel estimator
$\hat{\bm{w}}_m = \bm{R}_m
\left(\bm{R}_m + \frac{\alpha \sigma_n^2}{\sigma_t^2} \bm{I}\right)^{-1}
\bm{S}_m^{-1} \tilde{\bm{r}}_m$
across all $K$ sub-bands. -/
noncomputable def jmmseChannelEst {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_n_sq σ_t_sq : ℝ) (s_m r_m : Fin K → ℂ) : Fin K → ℂ :=
  Matrix.mulVec (jmmseWeightMatrix R_m α σ_n_sq σ_t_sq * (Matrix.diagonal s_m)⁻¹) r_m

theorem jmmseChannelEst_def {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_n_sq σ_t_sq : ℝ) (s_m r_m : Fin K → ℂ) :
    jmmseChannelEst R_m α σ_n_sq σ_t_sq s_m r_m =
      Matrix.mulVec (jmmseWeightMatrix R_m α σ_n_sq σ_t_sq * (Matrix.diagonal s_m)⁻¹) r_m := by
  rfl

/-- For a diagonal frequency-domain covariance matrix $\bm{R}_m = \mathrm{diag}(R_{m,1}, \dots,
R_{m,K})$ and unit regularization $\alpha = 1$, the JMMSE wideband channel estimator reduces
entrywise to the conventional per-subband MMSE estimator `mmseVecEst`. -/
theorem jmmseChannelEst_diagonal_eq_mmseVecEst {K : ℕ} (R : Fin K → ℝ)
    {σ_n_sq σ_t_sq : ℝ} (s_m r_m : Fin K → ℂ)
    (hR : ∀ k : Fin K, 0 ≤ R k) (hσn : 0 < σ_n_sq) (hσt : 0 < σ_t_sq)
    (hs : ∀ k : Fin K, ‖s_m k‖ ^ 2 = σ_t_sq) :
    jmmseChannelEst (Matrix.diagonal fun k ↦ (R k : ℂ)) 1 σ_n_sq σ_t_sq s_m r_m =
      mmseVecEst R s_m σ_t_sq σ_n_sq r_m := by
  ext k
  unfold jmmseChannelEst jmmseWeightMatrix
  have hdiag :
      Matrix.diagonal (fun j : Fin K ↦ (R j : ℂ)) +
          ((1 * σ_n_sq / σ_t_sq : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) =
        Matrix.diagonal (fun j : Fin K ↦ ((R j + σ_n_sq / σ_t_sq : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq, one_mul]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, Matrix.inv_diagonal, Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  simp only [mmseVecEst_apply, mmseSubbandEst_def]
  have hden_pos : 0 < R k + σ_n_sq / σ_t_sq := add_pos_of_nonneg_of_pos (hR k) (div_pos hσn hσt)
  have hden_ne : ((R k + σ_n_sq / σ_t_sq : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hs_ne : s_m k ≠ 0 := by
    intro h0
    have hsq := hs k
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith
  have hinv_diag :
      Ring.inverse (fun j : Fin K ↦ ((R j + σ_n_sq / σ_t_sq : ℝ) : ℂ)) k =
        (((R k + σ_n_sq / σ_t_sq : ℝ) : ℂ))⁻¹ := by
    have hunit : IsUnit (fun j : Fin K ↦ ((R j + σ_n_sq / σ_t_sq : ℝ) : ℂ)) :=
      Pi.isUnit_iff.mpr fun j ↦
        (Complex.ofReal_ne_zero.mpr
          (add_pos_of_nonneg_of_pos (hR j) (div_pos hσn hσt)).ne').isUnit
    have hmul := congrFun (Ring.inverse_mul_cancel _ hunit) k
    exact eq_inv_of_mul_eq_one_left hmul
  have hinv_s : Ring.inverse s_m k = (s_m k)⁻¹ := by
    have hunit : IsUnit s_m := Pi.isUnit_iff.mpr fun j ↦ by
      refine (isUnit_iff_ne_zero).mpr fun h0 ↦ ?_
      have hsq := hs j
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      linarith
    have hmul := congrFun (Ring.inverse_mul_cancel s_m hunit) k
    exact eq_inv_of_mul_eq_one_left hmul
  rw [hinv_diag, hinv_s]
  have hmul_conj : s_m k * star (s_m k) = (σ_t_sq : ℂ) := by
    change s_m k * (starRingEnd ℂ) (s_m k) = (σ_t_sq : ℂ)
    rw [Complex.mul_conj', ← hs k]
    norm_cast
  have hσt_ne : (σ_t_sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσt.ne'
  have hlin_den : (σ_t_sq : ℂ) * (R k : ℂ) + (σ_n_sq : ℂ) ≠ 0 := by
    have hpos : 0 < σ_t_sq * R k + σ_n_sq :=
      add_pos_of_nonneg_of_pos (mul_nonneg hσt.le (hR k)) hσn
    exact_mod_cast hpos.ne'
  have hcoeff :
      (R k : ℂ) * (((R k + σ_n_sq / σ_t_sq : ℝ) : ℂ))⁻¹ * (s_m k)⁻¹ =
        (R k : ℂ) * star (s_m k) * (((σ_t_sq * R k + σ_n_sq)⁻¹ : ℝ) : ℂ) := by
    have hs_inv : (s_m k)⁻¹ = star (s_m k) / (σ_t_sq : ℂ) := by
      rw [eq_div_iff hσt_ne, ← hmul_conj]
      field_simp [hs_ne]
    rw [hs_inv]
    push_cast
    field_simp [hden_ne, hσt_ne, hlin_den]
  rw [hcoeff]

/-- JMMSE wideband channel estimation error vector $\bm{e}_{wm} = \hat{\bm{w}}_m - \bm{w}_m$. -/
noncomputable def jmmseChannelError {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_n_sq σ_t_sq : ℝ) (s_m w_m r_m : Fin K → ℂ) : Fin K → ℂ :=
  jmmseChannelEst R_m α σ_n_sq σ_t_sq s_m r_m - w_m

theorem jmmseChannelError_def {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_n_sq σ_t_sq : ℝ) (s_m w_m r_m : Fin K → ℂ) :
    jmmseChannelError R_m α σ_n_sq σ_t_sq s_m w_m r_m =
      jmmseChannelEst R_m α σ_n_sq σ_t_sq s_m r_m - w_m := by
  rfl

private theorem diagonal_inv_mul_self {K : ℕ} {s_m : Fin K → ℂ} (hs : ∀ k : Fin K, s_m k ≠ 0) :
    (Matrix.diagonal s_m)⁻¹ * Matrix.diagonal s_m = (1 : Matrix (Fin K) (Fin K) ℂ) := by
  rw [Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal]
  have hunit : IsUnit s_m := Pi.isUnit_iff.mpr (fun k ↦ (hs k).isUnit)
  have h1 : (fun i : Fin K ↦ Ring.inverse s_m i * s_m i) = (1 : Fin K → ℂ) :=
    Ring.inverse_mul_cancel s_m hunit
  rw [h1]
  rfl

/-- Decomposition of the JMMSE wideband channel estimation error: when all pilot symbols $s_{m,k}$
are nonzero and $\tilde{\bm{r}}_m = \bm{S}_m \bm{w}_m + \bm{\eta}_m$,
$\bm{e}_{wm} = \hat{\bm{w}}_m - \bm{w}_m =
(\bm{A} - \bm{I}) \bm{w}_m + \bm{A} \bm{S}_m^{-1} \bm{\eta}_m$. -/
theorem jmmseChannelError_eq {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_n_sq σ_t_sq : ℝ) (s_m w_m η_m : Fin K → ℂ) (hs : ∀ k : Fin K, s_m k ≠ 0) :
    jmmseChannelError R_m α σ_n_sq σ_t_sq s_m w_m (widebandReceivedVec s_m w_m η_m) =
      Matrix.mulVec (jmmseWeightMatrix R_m α σ_n_sq σ_t_sq - 1) w_m +
        Matrix.mulVec (jmmseWeightMatrix R_m α σ_n_sq σ_t_sq * (Matrix.diagonal s_m)⁻¹) η_m := by
  unfold jmmseChannelError jmmseChannelEst widebandReceivedVec
  set A := jmmseWeightMatrix R_m α σ_n_sq σ_t_sq
  set S := Matrix.diagonal s_m
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, diagonal_inv_mul_self hs,
    Matrix.mul_one, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- In the high-SNR / zero-noise limit ($\sigma_n^2 = 0$) with invertible covariance matrix
$\bm{R}_m$, the JMMSE weight matrix $\bm{A}$ reduces to the identity matrix $\bm{I}$. -/
theorem jmmseWeightMatrix_zero_noise {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_t_sq : ℝ) (hR : IsUnit R_m.det) :
    jmmseWeightMatrix R_m α 0 σ_t_sq = 1 := by
  unfold jmmseWeightMatrix
  simp [Matrix.mul_nonsing_inv R_m hR]

/-- In the high-SNR / zero-noise limit ($\sigma_n^2 = 0$) with invertible $\bm{R}_m$ and nonzero
pilot symbols, the signal-bias term $(\bm{A} - \bm{I})\bm{w}_m$ vanishes and
$\bm{e}_{wm} = \bm{S}_m^{-1} \bm{\eta}_m$. -/
theorem jmmseChannelError_zero_noise {K : ℕ} (R_m : Matrix (Fin K) (Fin K) ℂ)
    (α σ_t_sq : ℝ) (s_m w_m η_m : Fin K → ℂ) (hR : IsUnit R_m.det)
    (hs : ∀ k : Fin K, s_m k ≠ 0) :
    jmmseChannelError R_m α 0 σ_t_sq s_m w_m (widebandReceivedVec s_m w_m η_m) =
      Matrix.mulVec (Matrix.diagonal s_m)⁻¹ η_m := by
  rw [jmmseChannelError_eq R_m α 0 σ_t_sq s_m w_m η_m hs,
    jmmseWeightMatrix_zero_noise R_m α σ_t_sq hR]
  simp

/-- Wideband delay response vector
$\bm{b}(t) = [e^{j 2\pi f_1 t}, \dots, e^{j 2\pi f_K t}]^T \in \mathbb{C}^K$
evaluated at candidate path delay $t$. -/
noncomputable def delayResponseVec {K : ℕ} (f : Fin K → ℝ) (t : ℝ) : Fin K → ℂ :=
  fun k ↦ Complex.exp (Complex.I * (2 * Real.pi * f k * t : ℝ))

theorem delayResponseVec_def {K : ℕ} (f : Fin K → ℝ) (t : ℝ) :
    delayResponseVec f t = fun k ↦ Complex.exp (Complex.I * (2 * Real.pi * f k * t : ℝ)) := by
  rfl

@[grind =]
theorem delayResponseVec_apply {K : ℕ} (f : Fin K → ℝ) (t : ℝ) (k : Fin K) :
    delayResponseVec f t k = Complex.exp (Complex.I * (2 * Real.pi * f k * t : ℝ)) := by
  rfl

@[simp]
theorem norm_delayResponseVec_apply {K : ℕ} (f : Fin K → ℝ) (t : ℝ) (k : Fin K) :
    ‖delayResponseVec f t k‖ = 1 := by
  unfold delayResponseVec
  rw [mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Matched-filter delay estimation objective $\|\hat{\bm{w}}_m^T \bm{b}(t)\|^2$ for estimating the
BS-$\text{RUS}_m$-UE propagation delay. -/
noncomputable def delayObjective {K : ℕ} (w_hat : Fin K → ℂ) (f : Fin K → ℝ) (t : ℝ) : ℝ :=
  ‖∑ k : Fin K, w_hat k * delayResponseVec f t k‖ ^ 2

theorem delayObjective_def {K : ℕ} (w_hat : Fin K → ℂ) (f : Fin K → ℝ) (t : ℝ) :
    delayObjective w_hat f t = ‖∑ k : Fin K, w_hat k * delayResponseVec f t k‖ ^ 2 := by
  rfl

theorem delayObjective_nonneg {K : ℕ} (w_hat : Fin K → ℂ) (f : Fin K → ℝ) (t : ℝ) :
    0 ≤ delayObjective w_hat f t :=
  sq_nonneg _

/-- For a pure delay channel $\hat{w}_{m,k} = \gamma e^{-j 2\pi f_k t_m}$ with true delay $t_m$ and
complex path gain $\gamma$, the delay objective at $t = t_m$ coherently combines all $K$ sub-bands
to achieve $K^2 \|\gamma\|^2$. -/
theorem delayObjective_at_true_delay {K : ℕ} (γ : ℂ) (f : Fin K → ℝ) (t_m : ℝ) :
    delayObjective (fun k ↦ γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))) f t_m =
      (K : ℝ) ^ 2 * ‖γ‖ ^ 2 := by
  unfold delayObjective delayResponseVec
  have hterm : ∀ k : Fin K,
      γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi * f k * t_m : ℝ)) = γ := by
    intro k
    rw [mul_assoc, ← Complex.exp_add]
    have hzero : -Complex.I * (2 * Real.pi * f k * t_m : ℝ) +
        Complex.I * (2 * Real.pi * f k * t_m : ℝ) = 0 := by
      ring
    rw [hzero, Complex.exp_zero, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast, mul_pow]

/-- The true path delay $t_m$ is a global maximizer of `delayObjective` for any pure delay channel
$\hat{w}_{m,k} = \gamma e^{-j 2\pi f_k t_m}$: for every candidate delay $t \in \mathbb{R}$,
$\|\hat{\bm{w}}_m^T \bm{b}(t)\|^2 \le \|\hat{\bm{w}}_m^T \bm{b}(t_m)\|^2$. -/
theorem delayObjective_le_at_true_delay {K : ℕ} (γ : ℂ) (f : Fin K → ℝ) (t_m t : ℝ) :
    delayObjective
        (fun k ↦ γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))) f t ≤
      delayObjective
        (fun k ↦ γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))) f t_m := by
  rw [delayObjective_at_true_delay]
  unfold delayObjective
  dsimp only
  have h_norm_le :
      ‖∑ k : Fin K,
        (γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))) *
          delayResponseVec f t k‖ ≤ (K : ℝ) * ‖γ‖ := by
    calc
      ‖∑ k : Fin K,
          (γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))) *
            delayResponseVec f t k‖
        ≤ ∑ k : Fin K,
            ‖(γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))) *
              delayResponseVec f t k‖ := norm_sum_le _ _
      _ = ∑ _k : Fin K, ‖γ‖ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [norm_mul, norm_mul, norm_delayResponseVec_apply, mul_one]
        have hexp : ‖Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))‖ = 1 := by
          have h : -Complex.I * (2 * Real.pi * f k * t_m : ℝ) =
              ((- (2 * Real.pi * f k * t_m) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, mul_one]
      _ = (K : ℝ) * ‖γ‖ := by
        simp
  calc
    ‖∑ k : Fin K,
        (γ * Complex.exp (-Complex.I * (2 * Real.pi * f k * t_m : ℝ))) *
          delayResponseVec f t k‖ ^ 2
      ≤ ((K : ℝ) * ‖γ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2
    _ = (K : ℝ) ^ 2 * ‖γ‖ ^ 2 := mul_pow _ _ 2

/-- Propagation distance $d_m = c (t_m - t_{bs,m})$ between the UE and the $m$-th RUS, where $c$ is
the speed of light, $t_m$ is the total BS-$\text{RUS}_m$-UE delay, and $t_{bs,m}$ is the known
BS-$\text{RUS}_m$ delay. -/
def rusUeDistance (c t_m t_bs_m : ℝ) : ℝ :=
  c * (t_m - t_bs_m)

theorem rusUeDistance_def (c t_m t_bs_m : ℝ) :
    rusUeDistance c t_m t_bs_m = c * (t_m - t_bs_m) := by
  rfl

/-- Additive decomposition of the estimated RUS-UE distance: when $\hat{t}_m = t_m + \Delta t_m$,
the estimated distance satisfies $\hat{d}_m = c(\hat{t}_m - t_{bs,m}) = d_m + \Delta d_m$ with
distance error $\Delta d_m = c \Delta t_m$. -/
theorem rusUeDistance_error_decomposition (c t_m t_bs_m Δt_m : ℝ) :
    rusUeDistance c (t_m + Δt_m) t_bs_m = rusUeDistance c t_m t_bs_m + c * Δt_m := by
  unfold rusUeDistance
  ring

theorem rusUeDistance_error_decomposition_of_eq {c t_hat_m t_m t_bs_m Δt_m : ℝ}
    (ht : t_hat_m = t_m + Δt_m) :
    rusUeDistance c t_hat_m t_bs_m = rusUeDistance c t_m t_bs_m + c * Δt_m := by
  rw [ht, rusUeDistance_error_decomposition]

/-! ### Wideband simulation and performance metrics -/

/-- Wideband received SNR $\mathrm{SNR} = \frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K f_d}$
across $K$ sub-bands of bandwidth $f_d$ under total transmit power $P_t$ and noise power spectral
density $\bar{\sigma}^2$. -/
noncomputable def widebandSnr (P_t w_norm_sq σ_bar_sq : ℝ) (K : ℕ) (f_d : ℝ) : ℝ :=
  P_t * w_norm_sq / (σ_bar_sq * (K : ℝ) * f_d)

theorem widebandSnr_def (P_t w_norm_sq σ_bar_sq : ℝ) (K : ℕ) (f_d : ℝ) :
    widebandSnr P_t w_norm_sq σ_bar_sq K f_d =
      P_t * w_norm_sq / (σ_bar_sq * (K : ℝ) * f_d) := by
  rfl

theorem widebandSnr_nonneg {P_t w_norm_sq σ_bar_sq f_d : ℝ} {K : ℕ}
    (hP : 0 ≤ P_t) (hw : 0 ≤ w_norm_sq) (hσ : 0 ≤ σ_bar_sq) (hfd : 0 ≤ f_d) :
    0 ≤ widebandSnr P_t w_norm_sq σ_bar_sq K f_d :=
  div_nonneg (mul_nonneg hP hw) (mul_nonneg (mul_nonneg hσ (Nat.cast_nonneg K)) hfd)

/-- Equivalence of the received signal-to-subband-noise power ratio
$\frac{\|\bm{S}\tilde{\bm{w}}\|^2}{\sigma_n^2}$ and the closed-form wideband SNR formula
$\frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K f_d}$ under equal sub-band power allocation
$\|s_{m,k}\|^2 = \sigma_t^2 = P_t / K$ and sub-band noise power
$\sigma_n^2 = \bar{\sigma}^2 f_d$. -/
theorem widebandSnr_eq_signal_to_noise_ratio {K : ℕ} {P_t σ_bar_sq f_d : ℝ}
    (s_m w_m : Fin K → ℂ)
    (hs : ∀ k : Fin K, ‖s_m k‖ ^ 2 = subbandTransmitPower P_t K) :
    (∑ k : Fin K, ‖Matrix.mulVec (Matrix.diagonal s_m) w_m k‖ ^ 2) /
        subbandNoisePower σ_bar_sq f_d =
      widebandSnr P_t (∑ k : Fin K, ‖w_m k‖ ^ 2) σ_bar_sq K f_d := by
  have hnum :
      (∑ k : Fin K, ‖Matrix.mulVec (Matrix.diagonal s_m) w_m k‖ ^ 2) =
        (P_t / (K : ℝ)) * ∑ k : Fin K, ‖w_m k‖ ^ 2 := by
    have hterm : ∀ k : Fin K,
        ‖Matrix.mulVec (Matrix.diagonal s_m) w_m k‖ ^ 2 = (P_t / (K : ℝ)) * ‖w_m k‖ ^ 2 := by
      intro k
      rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, hs k, subbandTransmitPower]
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum]
  rw [hnum]
  unfold widebandSnr subbandNoisePower
  rw [div_mul_eq_mul_div, div_div]
  ring_nf

/-- Dividing the total wideband received signal power $\|\bm{S}\tilde{\bm{w}}\|^2 =
\frac{P_t}{K}\|\tilde{\bm{w}}\|^2$ by the total $K$-subband noise power
$\sum_{k=1}^K \sigma_n^2 = \bar{\sigma}^2 K f_d$ yields
$\frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K^2 f_d} = \frac{1}{K}\mathrm{widebandSnr}$. -/
theorem widebandTotalSnr_eq {K : ℕ} {P_t σ_bar_sq f_d : ℝ}
    (s_m w_m : Fin K → ℂ)
    (hs : ∀ k : Fin K, ‖s_m k‖ ^ 2 = subbandTransmitPower P_t K) :
    (∑ k : Fin K, ‖Matrix.mulVec (Matrix.diagonal s_m) w_m k‖ ^ 2) /
        (∑ _k : Fin K, subbandNoisePower σ_bar_sq f_d) =
      P_t * (∑ k : Fin K, ‖w_m k‖ ^ 2) / (σ_bar_sq * (K : ℝ) ^ 2 * f_d) := by
  have hnum :
      (∑ k : Fin K, ‖Matrix.mulVec (Matrix.diagonal s_m) w_m k‖ ^ 2) =
        (P_t / (K : ℝ)) * ∑ k : Fin K, ‖w_m k‖ ^ 2 := by
    have hterm : ∀ k : Fin K,
        ‖Matrix.mulVec (Matrix.diagonal s_m) w_m k‖ ^ 2 = (P_t / (K : ℝ)) * ‖w_m k‖ ^ 2 := by
      intro k
      rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, hs k, subbandTransmitPower]
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum]
  rw [hnum, sum_subbandNoisePower, div_mul_eq_mul_div, div_div]
  ring_nf

/-- Sum of coordinate mean squared errors
$\tilde{\mathcal{M}} = \mathcal{M}(x) + \mathcal{M}(y) + \mathcal{M}(z)$ for 3D UE localization. -/
def sumCoordMse (mse_x mse_y mse_z : ℝ) : ℝ :=
  mse_x + mse_y + mse_z

theorem sumCoordMse_def (mse_x mse_y mse_z : ℝ) :
    sumCoordMse mse_x mse_y mse_z = mse_x + mse_y + mse_z := by
  rfl

theorem sumCoordMse_nonneg {mse_x mse_y mse_z : ℝ}
    (hx : 0 ≤ mse_x) (hy : 0 ≤ mse_y) (hz : 0 ≤ mse_z) :
    0 ≤ sumCoordMse mse_x mse_y mse_z :=
  add_nonneg (add_nonneg hx hy) hz

/-- Pointwise normalized mean squared error ratio $\frac{|w - \hat{w}|^2}{|w|^2}$ for cascaded
BS-RIS-UE channel estimation. -/
noncomputable def pointwiseChannelNmse (w w_hat : ℂ) : ℝ :=
  ‖w - w_hat‖ ^ 2 / ‖w‖ ^ 2

theorem pointwiseChannelNmse_def (w w_hat : ℂ) :
    pointwiseChannelNmse w w_hat = ‖w - w_hat‖ ^ 2 / ‖w‖ ^ 2 := by
  rfl

theorem pointwiseChannelNmse_nonneg (w w_hat : ℂ) :
    0 ≤ pointwiseChannelNmse w w_hat :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp]
theorem pointwiseChannelNmse_self (w : ℂ) :
    pointwiseChannelNmse w w = 0 := by
  simp [pointwiseChannelNmse]

theorem pointwiseChannelNmse_eq_zero_iff {w w_hat : ℂ} (hw : w ≠ 0) :
    pointwiseChannelNmse w w_hat = 0 ↔ w_hat = w := by
  unfold pointwiseChannelNmse
  have hw_norm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [div_eq_zero_iff, or_iff_left hw_norm, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Expected normalized mean squared error (NMSE) $\mathbb{E}\left[\frac{|w - \hat{w}|^2}{|w|^2}
\right]$ of cascaded BS-RIS-UE channel estimation with respect to a measure $\mu$. -/
noncomputable def channelNmse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w w_hat : Ω → ℂ) : ℝ :=
  ∫ ω, pointwiseChannelNmse (w ω) (w_hat ω) ∂μ

theorem channelNmse_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w w_hat : Ω → ℂ) :
    channelNmse μ w w_hat = ∫ ω, pointwiseChannelNmse (w ω) (w_hat ω) ∂μ := by rfl

theorem channelNmse_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w w_hat : Ω → ℂ) :
    0 ≤ channelNmse μ w w_hat :=
  integral_nonneg fun ω ↦ pointwiseChannelNmse_nonneg (w ω) (w_hat ω)

/-- Receiver throughput (spectral efficiency) $\log_2(1 + \mathrm{SNR})$ in bps/Hz as a function of
the received signal-to-noise ratio. -/
noncomputable def receiverThroughput (snr : ℝ) : ℝ :=
  Real.logb 2 (1 + snr)

theorem receiverThroughput_def (snr : ℝ) :
    receiverThroughput snr = Real.logb 2 (1 + snr) := by
  rfl

@[simp]
theorem receiverThroughput_zero :
    receiverThroughput 0 = 0 := by
  simp [receiverThroughput]

theorem receiverThroughput_nonneg {snr : ℝ} (h : 0 ≤ snr) :
    0 ≤ receiverThroughput snr := by
  unfold receiverThroughput
  exact Real.logb_nonneg (by norm_num) (by linarith)

theorem receiverThroughput_pos {snr : ℝ} (h : 0 < snr) :
    0 < receiverThroughput snr := by
  unfold receiverThroughput
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Receiver throughput $\log_2(1 + \mathrm{SNR})$ is strictly increasing on $(-1, \infty)$. -/
theorem receiverThroughput_lt_receiverThroughput {snr₁ snr₂ : ℝ}
    (h₁ : -1 < snr₁) (h₁₂ : snr₁ < snr₂) :
    receiverThroughput snr₁ < receiverThroughput snr₂ := by
  unfold receiverThroughput
  exact (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
    (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)

theorem receiverThroughput_strictMonoOn :
    StrictMonoOn receiverThroughput (Set.Ioi (-1)) := by
  intro snr₁ h₁ snr₂ _ h₁₂
  exact receiverThroughput_lt_receiverThroughput (Set.mem_Ioi.mp h₁) h₁₂

end Papers.arxiv_2203_14636

end
