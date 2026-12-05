module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Probability.Distributions.NoncentralChi.PDF

/-!
# System Model and Joint SNR Distribution for Type I HARQ over Time-Correlated Rayleigh Fading

This module formalizes the system model (Section II, `\label{sec:sys_mod}`) and the joint
probability density and cumulative distribution functions of the received signal-to-noise ratios
(Section III, Eqs. (5)–(6) and Section III-A, Lemma 1 `\label{lemm:pdf}`) from:
Zheng Shi, Shaodan Ma, and Kam-Weng Tam, *"Outage Analysis on Type I HARQ over Time-Correlated
Rayleigh Fading Channels"*, arXiv:2209.12784v1.

In a point-to-point Type I HARQ system operating over time-correlated Rayleigh fading channels with
maximum transmission rounds `K`:
- In the `k`-th HARQ round (`1 ≤ k ≤ K`, indexed here by `k : Fin K` with 1-based round index
  `(k : ℝ) + 1`), the received signal is `y_k = √P_k h_k x + n_k` (Eq. (1)).
- The channel coefficient `h_k` follows an exponentially time-correlated Rayleigh fading model
  `h_k = ρ^(k + δ - 1) σ_k h_0 + √(1 - ρ^(2(k + δ - 1))) σ_k w_k` with time correlation `0 ≤ ρ < 1`,
  channel feedback delay `δ > 0`, and average channel power gain `E(|h_k|^2) = σ_k^2` (Eq. (2)).
- The joint PDF of the channel amplitudes `|h_1|, ..., |h_K|` is expressed as an integral mixture
  over `t ∈ (0, ∞)` of conditional Rice (degree-2 noncentral chi) densities involving the modified
  Bessel function `I_0` (Eq. (3)), supported on `(0, ∞)^K`.
- The received SNR is `γ_k = P_k |h_k|^2` (Eq. (4)), the per-round mutual information is
  `I_k = log₂(1 + γ_k)`, and an outage after `K` rounds occurs when `I_k < R` (equivalently
  `γ_k < 2^R - 1`) for all `1 ≤ k ≤ K` (Eqs. (5)–(6)).
- Lemma 1 (`\label{lemm:pdf}`, Eq. (7)) derives the joint PDF of the SNRs `γ_1, ..., γ_K` in terms
  of the confluent hypergeometric limit function `₀F₁(; 1; ·)` via the identity
  `I_0(x) = ₀F₁(; 1; (x / 2)^2)` and the Jacobian transformation `γ_k = P_k |h_k|^2`.

## Main declarations

* `Papers.«arxiv-2209.12784».roundDelayExp`: the round delay exponent `(k + 1) + δ - 1 = k + δ`
  for 0-based `k : Fin K` corresponding to `k_1based + δ - 1` in Eq. (2).
* `Papers.«arxiv-2209.12784».receivedSignal`: the received signal `y_k = √P_k h_k x + n_k`
  (Eq. (1)).
* `Papers.«arxiv-2209.12784».fadingChannelCoeff`: the time-correlated Rayleigh fading channel
  coefficient `h_k` (Eq. (2)), together with `norm_sq_fadingChannelCoeff` and
  `integral_norm_sq_fadingChannelCoeff` confirming `E(|h_k|^2) = σ_k^2`.
* `Papers.«arxiv-2209.12784».amplitudeCondPdf`, `Papers.«arxiv-2209.12784».amplitudeJointPdf`:
  the conditional and joint PDF of the channel amplitudes `|h_1|, ..., |h_K|` (Eq. (3)), guarded
  to vanish for nonpositive arguments, and `amplitudeCondPdf_eq_noncentralChiPDFReal_two`
  connecting the conditional factor to `TauCeti.Probability.noncentralChiPDFReal 2`.
* `Papers.«arxiv-2209.12784».receivedSnr`, `Papers.«arxiv-2209.12784».roundMutualInfo`,
  `Papers.«arxiv-2209.12784».snrThreshold`: the received SNR `γ_k` (Eq. (4)), per-round mutual
  information `I_k = log₂(1 + γ_k)`, and SNR outage threshold `2^R - 1`, with
  `roundMutualInfo_lt_iff` and `outageEvent_eq_snrThreshold_event` (Eqs. (5)–(6)).
* `Papers.«arxiv-2209.12784».hypergeom0F1One`: the confluent hypergeometric limit function
  `₀F₁(; 1; y) = ∑_{n=0}^∞ y^n / (n!)^2` via `Complex.hypergeometric0F1`, with
  `hasSum_hypergeom0F1One` and `besselI_zero_eq_hypergeom0F1One`.
* `Papers.«arxiv-2209.12784».snrCondPdf`, `Papers.«arxiv-2209.12784».snrJointPdf`: the
  conditional and joint PDF of the received SNRs `γ_1, ..., γ_K` (Eq. (7)), guarded to vanish for
  nonpositive arguments, with Lemma 1 formalized as
  `snrCondPdf_eq_amplitudeCondPdf_mul_jacobian` and
  `snrJointPdf_eq_amplitudeJointPdf_mul_jacobian`.
* `Papers.«arxiv-2209.12784».snrJointCdf`, `Papers.«arxiv-2209.12784».outageProb`: the joint SNR
  CDF `F_{γ_1, ..., γ_K}(z_1, ..., z_K)` (Eq. (24)) and the `K`-round Type I HARQ outage
  probability `P_out(K) = F_{γ_1, ..., γ_K}(2^R - 1, ..., 2^R - 1)` (Eq. (6)).

## Source correspondence

* Section II, Eq. (1) (`\label{eqn:rec_sig_des}`) ↔
  `Papers.«arxiv-2209.12784».receivedSignal`
* Section II, Eq. (2) (`\label{eqn:mod_mul_ray_exp_corr}`) ↔
  `Papers.«arxiv-2209.12784».roundDelayExp`, `Papers.«arxiv-2209.12784».fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».norm_sq_fadingChannelCoeff`,
  `Papers.«arxiv-2209.12784».integral_norm_sq_fadingChannelCoeff`
* Section II, Eq. (3) (`\label{eqn:joint_pdf_mul_rey_org}`) ↔
  `Papers.«arxiv-2209.12784».amplitudeCondPdf`, `Papers.«arxiv-2209.12784».amplitudeJointPdf`,
  `Papers.«arxiv-2209.12784».amplitudeCondPdf_eq_noncentralChiPDFReal_two`
* Section II, Eq. (4) (`\label{eqn:SNR_k}`) ↔ `Papers.«arxiv-2209.12784».receivedSnr`
* Section III, Eqs. (5)–(6) (`\label{eqn:out_k_harq}`, `\label{eqn:out_k_harq_fur}`) ↔
  `Papers.«arxiv-2209.12784».roundMutualInfo`, `Papers.«arxiv-2209.12784».snrThreshold`,
  `Papers.«arxiv-2209.12784».roundMutualInfo_lt_iff`,
  `Papers.«arxiv-2209.12784».outageEvent_eq_snrThreshold_event`,
  `Papers.«arxiv-2209.12784».outageProb`
* Section III-A, Lemma 1, Eq. (7) (`\label{lemm:pdf}`, `\label{eqn:joint_pdf_snrs}`) ↔
  `Papers.«arxiv-2209.12784».hypergeom0F1One`,
  `Papers.«arxiv-2209.12784».besselI_zero_eq_hypergeom0F1One`,
  `Papers.«arxiv-2209.12784».snrCondPdf`, `Papers.«arxiv-2209.12784».snrJointPdf`,
  `Papers.«arxiv-2209.12784».snrCondPdf_eq_amplitudeCondPdf_mul_jacobian`,
  `Papers.«arxiv-2209.12784».snrJointPdf_eq_amplitudeJointPdf_mul_jacobian`
* Appendix A, Eq. (24) (`\label{eqn:joint_cdf_der}`) ↔
  `Papers.«arxiv-2209.12784».snrJointCdf`
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-! ### 1. Round Delay Exponent -/

/-- The round delay exponent `k_1based + δ - 1 = ((k : ℕ) + 1) + δ - 1` for the `k`-th HARQ round
(`k : Fin K`, 0-based) with channel feedback delay `δ` (Section II, Eq. (2),
`\label{eqn:mod_mul_ray_exp_corr}`). -/
def roundDelayExp (δ : ℝ) (k : Fin K) : ℝ :=
  ((k : ℕ) : ℝ) + 1 + δ - 1

/-- Definitional expansion of `roundDelayExp`. -/
theorem roundDelayExp_def (δ : ℝ) (k : Fin K) :
    roundDelayExp δ k = ((k : ℕ) : ℝ) + 1 + δ - 1 :=
  (rfl)

/-- For 0-based `k : Fin K`, the 1-based exponent `(k + 1) + δ - 1` simplifies to `(k : ℝ) + δ`. -/
@[simp, grind =]
theorem roundDelayExp_eq (δ : ℝ) (k : Fin K) :
    roundDelayExp δ k = (k : ℝ) + δ := by
  unfold roundDelayExp
  ring

/-- For positive feedback delay `δ > 0`, the round delay exponent `roundDelayExp δ k` is strictly
positive for every HARQ round `k : Fin K`. -/
theorem roundDelayExp_pos {δ : ℝ} (hδ : 0 < δ) (k : Fin K) :
    0 < roundDelayExp δ k := by
  rw [roundDelayExp_eq]
  positivity

/-- For nonnegative time correlation `0 ≤ ρ`, `ρ ^ (2 * roundDelayExp δ k)` is nonnegative. -/
theorem rpow_two_mul_roundDelayExp_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (δ : ℝ) (k : Fin K) :
    0 ≤ ρ ^ (2 * roundDelayExp δ k) :=
  Real.rpow_nonneg hρ0 _

/-- For `0 ≤ ρ < 1` and `δ > 0`, the squared correlation factor `ρ ^ (2 * roundDelayExp δ k)` is
strictly less than `1`. -/
theorem rpow_two_mul_roundDelayExp_lt_one {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (k : Fin K) :
    ρ ^ (2 * roundDelayExp δ k) < 1 := by
  have hexp : 0 < 2 * roundDelayExp δ k := by
    have := roundDelayExp_pos hδ k
    positivity
  exact Real.rpow_lt_one hρ0 hρ1 hexp

/-- For `0 ≤ ρ < 1` and `δ > 0`, the innovation variance factor `1 - ρ ^ (2 * roundDelayExp δ k)` is
strictly positive. -/
theorem one_sub_rpow_two_mul_roundDelayExp_pos {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (k : Fin K) :
    0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
  sub_pos.mpr (rpow_two_mul_roundDelayExp_lt_one hρ0 hρ1 hδ k)

/-! ### 2. Received Signal Model (Eq. (1)) -/

/-- The received signal `y_k = √P_k h_k x + n_k` at the destination in the `k`-th HARQ round,
where `P k` is the transmit power, `h k` is the Rayleigh fading channel coefficient, `x` is the
encoded message, and `n k` is complex Gaussian white noise (Section II, Eq. (1),
`\label{eqn:rec_sig_des}`). -/
def receivedSignal (P : Fin K → ℝ) (h : Fin K → ℂ) (x : ℂ) (n : Fin K → ℂ) (k : Fin K) : ℂ :=
  (Real.sqrt (P k) : ℂ) * h k * x + n k

/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def (P : Fin K → ℝ) (h : Fin K → ℂ) (x : ℂ) (n : Fin K → ℂ) (k : Fin K) :
    receivedSignal P h x n k = (Real.sqrt (P k) : ℂ) * h k * x + n k :=
  (rfl)

/-- With zero additive noise, the received signal is `√P_k h_k x`. -/
@[simp, grind =]
theorem receivedSignal_zero_noise (P : Fin K → ℝ) (h : Fin K → ℂ) (x : ℂ) (k : Fin K) :
    receivedSignal P h x 0 k = (Real.sqrt (P k) : ℂ) * h k * x := by
  simp [receivedSignal]

/-- With zero transmit power, the received signal reduces to the noise `n_k`. -/
@[simp, grind =]
theorem receivedSignal_zero_power (h : Fin K → ℂ) (x : ℂ) (n : Fin K → ℂ) (k : Fin K) :
    receivedSignal 0 h x n k = n k := by
  simp [receivedSignal]

/-! ### 3. Time-Correlated Rayleigh Fading Channel Model (Eq. (2)) -/

/-- The time-correlated Rayleigh fading channel coefficient
`h_k = ρ^(k + δ - 1) σ_k h_0 + √(1 - ρ^(2(k + δ - 1))) σ_k w_k` in the `k`-th HARQ round, with
time correlation `ρ`, feedback delay `δ`, scale parameters `σ`, reference circularly symmetric
complex Gaussian RV `h₀`, and independent circularly symmetric complex Gaussian innovation RVs `w`
(Section II, Eq. (2), `\label{eqn:mod_mul_ray_exp_corr}`). -/
def fadingChannelCoeff (ρ δ : ℝ) (σ : Fin K → ℝ) (h₀ : ℂ) (w : Fin K → ℂ) (k : Fin K) : ℂ :=
  ((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ) * h₀ +
    ((Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k : ℝ) : ℂ) * w k

/-- Definitional expansion of `fadingChannelCoeff`. -/
theorem fadingChannelCoeff_def (ρ δ : ℝ) (σ : Fin K → ℝ) (h₀ : ℂ) (w : Fin K → ℂ) (k : Fin K) :
    fadingChannelCoeff ρ δ σ h₀ w k =
      ((ρ ^ roundDelayExp δ k * σ k : ℝ) : ℂ) * h₀ +
        ((Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) * σ k : ℝ) : ℂ) * w k :=
  (rfl)

/-- Expansion of the channel power gain `‖h_k‖^2` for the time-correlated Rayleigh fading channel
model of Eq. (2) (`\label{eqn:mod_mul_ray_exp_corr}`). -/
theorem norm_sq_fadingChannelCoeff {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (h₀ : ℂ) (w : Fin K → ℂ) (k : Fin K) :
    ‖fadingChannelCoeff ρ δ σ h₀ w k‖ ^ 2 =
      (σ k) ^ 2 * (ρ ^ (2 * roundDelayExp δ k) * ‖h₀‖ ^ 2 +
        (1 - ρ ^ (2 * roundDelayExp δ k)) * ‖w k‖ ^ 2 +
        2 * ρ ^ roundDelayExp δ k * Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) *
          (h₀ * starRingEnd ℂ (w k)).re) := by
  have h1 : 0 ≤ 1 - ρ ^ (2 * roundDelayExp δ k) :=
    (one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k).le
  have hrpow_sq : ρ ^ roundDelayExp δ k * ρ ^ roundDelayExp δ k = ρ ^ (2 * roundDelayExp δ k) := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hρ0]
    push_cast
    ring_nf
  have hsqrt_sq :
      Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) *
        Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) =
        1 - ρ ^ (2 * roundDelayExp δ k) :=
    Real.mul_self_sqrt h1
  simp only [fadingChannelCoeff, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination
    ((σ k) ^ 2 * (h₀.re * h₀.re + h₀.im * h₀.im)) * hrpow_sq +
      ((σ k) ^ 2 * ((w k).re * (w k).re + (w k).im * (w k).im)) * hsqrt_sq

/-- Under unit second moments `E[‖h_0‖^2] = 1` and `E[‖w_k‖^2] = 1` and uncorrelatedness
`E[Re(h_0 w_k^*)] = 0`, the average channel power gain is `E[‖h_k‖^2] = σ_k^2`
(Section II, line 59, following Eq. (2), `\label{eqn:mod_mul_ray_exp_corr}`). -/
theorem integral_norm_sq_fadingChannelCoeff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (h₀ : Ω → ℂ) (w : Fin K → Ω → ℂ) (k : Fin K)
    (hh₀_int : Integrable (fun ω ↦ ‖h₀ ω‖ ^ 2) μ)
    (hw_int : Integrable (fun ω ↦ ‖w k ω‖ ^ 2) μ)
    (hcross_int : Integrable (fun ω ↦ (h₀ ω * starRingEnd ℂ (w k ω)).re) μ)
    (hh₀_var : ∫ ω, ‖h₀ ω‖ ^ 2 ∂μ = 1)
    (hw_var : ∫ ω, ‖w k ω‖ ^ 2 ∂μ = 1)
    (hcross_zero : ∫ ω, (h₀ ω * starRingEnd ℂ (w k ω)).re ∂μ = 0) :
    ∫ ω, ‖fadingChannelCoeff ρ δ σ (h₀ ω) (fun j ↦ w j ω) k‖ ^ 2 ∂μ = (σ k) ^ 2 := by
  have hcongr :
      (fun ω ↦ ‖fadingChannelCoeff ρ δ σ (h₀ ω) (fun j ↦ w j ω) k‖ ^ 2) =
        fun ω ↦ (σ k) ^ 2 * (ρ ^ (2 * roundDelayExp δ k) * ‖h₀ ω‖ ^ 2 +
          ((1 - ρ ^ (2 * roundDelayExp δ k)) * ‖w k ω‖ ^ 2 +
            2 * ρ ^ roundDelayExp δ k * Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) *
              (h₀ ω * starRingEnd ℂ (w k ω)).re)) := by
    ext ω
    rw [norm_sq_fadingChannelCoeff hρ0 hρ1 hδ σ (h₀ ω) (fun j ↦ w j ω) k]
    ring
  rw [hcongr, integral_const_mul]
  have hint1 : Integrable (fun ω ↦ ρ ^ (2 * roundDelayExp δ k) * ‖h₀ ω‖ ^ 2) μ :=
    hh₀_int.const_mul _
  have hint2 : Integrable (fun ω ↦ (1 - ρ ^ (2 * roundDelayExp δ k)) * ‖w k ω‖ ^ 2) μ :=
    hw_int.const_mul _
  have hint3 :
      Integrable (fun ω ↦
        2 * ρ ^ roundDelayExp δ k * Real.sqrt (1 - ρ ^ (2 * roundDelayExp δ k)) *
          (h₀ ω * starRingEnd ℂ (w k ω)).re) μ :=
    hcross_int.const_mul _
  have hadd1 := integral_add hint1 (hint2.add hint3)
  have hadd2 := integral_add hint2 hint3
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
    hh₀_var, hw_var, hcross_zero]
  ring

/-! ### 4. Multivariate Rayleigh Joint Amplitude PDF (Eq. (3)) -/

/-- The conditional PDF factor for the `k`-th channel amplitude `|h_k| = x_k` given the mixing
variable `t` in the multivariate Rayleigh joint amplitude PDF, vanishing for `x_k ≤ 0`
(Section II, Eq. (3), `\label{eqn:joint_pdf_mul_rey_org}`). -/
def amplitudeCondPdf (ρ δ : ℝ) (σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (x_k : ℝ) : ℝ :=
  if 0 < x_k then
    (x_k / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))) *
      Real.exp (-((x_k ^ 2 + (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
        ((σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
      Real.besselI 0
        (x_k * Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
          ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)))
  else 0

/-- Definitional expansion of `amplitudeCondPdf`. -/
theorem amplitudeCondPdf_def (ρ δ : ℝ) (σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (x_k : ℝ) :
    amplitudeCondPdf ρ δ σ t k x_k =
      if 0 < x_k then
        (x_k / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))) *
          Real.exp (-((x_k ^ 2 + (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
            ((σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
          Real.besselI 0
            (x_k * Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
              ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2)))
      else 0 :=
  (rfl)

/-- For `0 < x_k`, `amplitudeCondPdf` evaluates to the explicit Bessel expression of Eq. (3). -/
theorem amplitudeCondPdf_of_pos (ρ δ : ℝ) (σ : Fin K → ℝ) (t : ℝ) (k : Fin K)
    {x_k : ℝ} (hx : 0 < x_k) :
    amplitudeCondPdf ρ δ σ t k x_k =
      (x_k / ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))) *
        Real.exp (-((x_k ^ 2 + (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
          ((σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
        Real.besselI 0
          (x_k * Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
            ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))) := by
  simp [amplitudeCondPdf, hx]

/-- For `x_k ≤ 0`, `amplitudeCondPdf` vanishes. -/
@[simp]
theorem amplitudeCondPdf_of_nonpos (ρ δ : ℝ) (σ : Fin K → ℝ) (t : ℝ) (k : Fin K)
    {x_k : ℝ} (hx : x_k ≤ 0) :
    amplitudeCondPdf ρ δ σ t k x_k = 0 := by
  simp [amplitudeCondPdf, not_lt.mpr hx]

/-- The joint PDF `f_{|h_1|, ..., |h_K|}(x_1, ..., x_K)` of the channel amplitudes
`|h_1|, ..., |h_K|` under time-correlated Rayleigh fading (Section II, Eq. (3),
`\label{eqn:joint_pdf_mul_rey_org}`). -/
def amplitudeJointPdf (ρ δ : ℝ) (σ : Fin K → ℝ) (x : Fin K → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k)

/-- Definitional expansion of `amplitudeJointPdf`. -/
theorem amplitudeJointPdf_def (ρ δ : ℝ) (σ : Fin K → ℝ) (x : Fin K → ℝ) :
    amplitudeJointPdf ρ δ σ x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ∏ k : Fin K, amplitudeCondPdf ρ δ σ t k (x k) :=
  (rfl)

/-- If some coordinate satisfies `x k ≤ 0`, the joint amplitude PDF vanishes. -/
theorem amplitudeJointPdf_eq_zero_of_nonpos (ρ δ : ℝ) (σ : Fin K → ℝ) {x : Fin K → ℝ}
    {k : Fin K} (hk : x k ≤ 0) :
    amplitudeJointPdf ρ δ σ x = 0 := by
  rw [amplitudeJointPdf_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
  have hprod : (∏ j : Fin K, amplitudeCondPdf ρ δ σ t j (x j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (amplitudeCondPdf_of_nonpos ρ δ σ t k hk)
  rw [hprod, mul_zero]

/-- For `0 ≤ ρ < 1` and `δ > 0`, the conditional amplitude PDF factor
`amplitudeCondPdf ρ δ σ t k x_k` is nonnegative for all `x_k : ℝ`. -/
theorem amplitudeCondPdf_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (x_k : ℝ) :
    0 ≤ amplitudeCondPdf ρ δ σ t k x_k := by
  by_cases hx : 0 < x_k
  · rw [amplitudeCondPdf_of_pos ρ δ σ t k hx]
    have h1 : 0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
      one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
    have hbessel :
        0 < Real.besselI 0
          (x_k * Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) /
            ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))) :=
      Real.besselI_zero_left_pos _
    positivity
  · rw [amplitudeCondPdf_of_nonpos ρ δ σ t k (not_lt.mp hx)]

/-- The conditional amplitude PDF factor `amplitudeCondPdf ρ δ σ t k x_k` in Eq. (3) coincides
everywhere on `ℝ` with the Rice (degree-2 noncentral chi) density
`TauCeti.Probability.noncentralChiPDFReal 2` with scale `s = √(σ_k^2 (1 - ρ^(2(k + δ - 1))) / 2)`
and mean norm `ν = √(t σ_k^2 ρ^(2(k + δ - 1)))`. -/
theorem amplitudeCondPdf_eq_noncentralChiPDFReal_two {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (σ : Fin K → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin K) (hσ : σ k ≠ 0) (x_k : ℝ) :
    amplitudeCondPdf ρ δ σ t k x_k =
      let s := Real.sqrt ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))
      let ν := (Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k))).toNNReal
      TauCeti.Probability.noncentralChiPDFReal 2 (ν / s.toNNReal) s x_k := by
  dsimp only
  by_cases hx : 0 < x_k
  · set s := Real.sqrt ((σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2))
    set ν := (Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k))).toNNReal
    have h1 : 0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
      one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
    have hq : 0 ≤ ρ ^ (2 * roundDelayExp δ k) :=
      rpow_two_mul_roundDelayExp_nonneg hρ0 δ k
    have hσ2 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero hσ
    have hs_arg_pos : 0 < (σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2) := by positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_arg_pos
    have hs_sq : s ^ 2 = (σ k) ^ 2 * ((1 - ρ ^ (2 * roundDelayExp δ k)) / 2) :=
      Real.sq_sqrt hs_arg_pos.le
    have hν_coe : (ν : ℝ) = Real.sqrt (t * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k)) :=
      Real.coe_toNNReal _ (Real.sqrt_nonneg _)
    have hν_sq : (ν : ℝ) ^ 2 = (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t := by
      rw [hν_coe, Real.sq_sqrt (by positivity)]
      ring
    rw [TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI ν hs_pos hx,
      amplitudeCondPdf_of_pos ρ δ σ t k hx, hs_sq, hν_sq, hν_coe]
    congr 2
    rw [neg_div]
    congr 2
    ring
  · have hx_le : x_k ≤ 0 := not_lt.mp hx
    rw [amplitudeCondPdf_of_nonpos ρ δ σ t k hx_le,
      TauCeti.Probability.noncentralChiPDFReal_of_nonpos hx_le]

/-! ### 5. Received SNR, Mutual Information & Outage Event Equivalence (Eqs. (4)–(6)) -/

/-- The received signal-to-noise ratio (SNR) `γ_k = P_k ‖h_k‖^2` in the `k`-th HARQ round
(Section II, Eq. (4), `\label{eqn:SNR_k}`). -/
def receivedSnr (P : Fin K → ℝ) (h : Fin K → ℂ) (k : Fin K) : ℝ :=
  P k * ‖h k‖ ^ 2

/-- Definitional expansion of `receivedSnr`. -/
theorem receivedSnr_def (P : Fin K → ℝ) (h : Fin K → ℂ) (k : Fin K) :
    receivedSnr P h k = P k * ‖h k‖ ^ 2 :=
  (rfl)

/-- For nonnegative transmit power `0 ≤ P k`, the received SNR `receivedSnr P h k` is
nonnegative. -/
theorem receivedSnr_nonneg {P : Fin K → ℝ} (h : Fin K → ℂ) (k : Fin K) (hP : 0 ≤ P k) :
    0 ≤ receivedSnr P h k := by
  unfold receivedSnr
  positivity

/-- The mutual information `I_k = log₂(1 + γ_k)` in the `k`-th HARQ round as a function of the
received SNR `γ_k` (Section III, following Eq. (5), `\label{eqn:out_k_harq}`). -/
def roundMutualInfo (γ_k : ℝ) : ℝ :=
  Real.logb 2 (1 + γ_k)

/-- Definitional expansion of `roundMutualInfo`. -/
theorem roundMutualInfo_def (γ_k : ℝ) :
    roundMutualInfo γ_k = Real.logb 2 (1 + γ_k) :=
  (rfl)

/-- The SNR outage threshold `2^R - 1` for transmission rate `R` (Section III, Eq. (6),
`\label{eqn:out_k_harq_fur}`). -/
def snrThreshold (R : ℝ) : ℝ :=
  (2 : ℝ) ^ R - 1

/-- Definitional expansion of `snrThreshold`. -/
theorem snrThreshold_def (R : ℝ) :
    snrThreshold R = (2 : ℝ) ^ R - 1 :=
  (rfl)

/-- For positive transmission rate `R > 0`, the SNR threshold `2^R - 1` is strictly positive. -/
theorem snrThreshold_pos {R : ℝ} (hR : 0 < R) :
    0 < snrThreshold R := by
  rw [snrThreshold_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR

/-- For nonnegative transmission rate `R ≥ 0`, the SNR threshold `2^R - 1` is nonnegative. -/
theorem snrThreshold_nonneg {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ snrThreshold R := by
  rw [snrThreshold_def, sub_nonneg]
  exact Real.one_le_rpow (by norm_num) hR

/-- For nonnegative SNR `γ_k ≥ 0`, the single-round outage condition `log₂(1 + γ_k) < R` is
equivalent to `γ_k < 2^R - 1` (Section III, transition from Eq. (5) `\label{eqn:out_k_harq}` to
Eq. (6) `\label{eqn:out_k_harq_fur}`). -/
@[simp, grind =]
theorem roundMutualInfo_lt_iff {γ_k R : ℝ} (hγ : 0 ≤ γ_k) :
    roundMutualInfo γ_k < R ↔ γ_k < snrThreshold R := by
  rw [roundMutualInfo_def, snrThreshold_def,
    Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 1 + γ_k),
    lt_sub_iff_add_lt']

/-- Equivalence of the `K`-round mutual information outage event `{ω | ∀ k, I_k(ω) < R}` (Eq. (5),
`\label{eqn:out_k_harq}`) and the SNR threshold event `{ω | ∀ k, γ_k(ω) < 2^R - 1}` (Eq. (6),
`\label{eqn:out_k_harq_fur}`). -/
theorem outageEvent_eq_snrThreshold_event {Ω : Type*} (γ : Ω → Fin K → ℝ) (R : ℝ)
    (hγ : ∀ ω k, 0 ≤ γ ω k) :
    {ω | ∀ k : Fin K, roundMutualInfo (γ ω k) < R} =
      {ω | ∀ k : Fin K, γ ω k < snrThreshold R} :=
  Set.ext fun ω ↦ forall_congr' fun k ↦ roundMutualInfo_lt_iff (hγ ω k)

/-- Equality of the outage probability `Pr(I_1 < R, ..., I_K < R)` in Eq. (5)
(`\label{eqn:out_k_harq}`) and `Pr(γ_1 < 2^R - 1, ..., γ_K < 2^R - 1)` in Eq. (6)
(`\label{eqn:out_k_harq_fur}`) under any measure `μ`. -/
theorem measure_outageEvent_eq_snrThreshold_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (γ : Ω → Fin K → ℝ) (R : ℝ) (hγ : ∀ ω k, 0 ≤ γ ω k) :
    μ {ω | ∀ k : Fin K, roundMutualInfo (γ ω k) < R} =
      μ {ω | ∀ k : Fin K, γ ω k < snrThreshold R} := by
  rw [outageEvent_eq_snrThreshold_event γ R hγ]

/-! ### 6. Section III-A Lemma 1: Joint PDF and Joint CDF of Received SNRs (Eqs. (7) and (24)) -/

/-- The confluent hypergeometric limit function `₀F₁(; 1; y) = ∑_{n=0}^∞ y^n / (n!)^2` for real
argument `y`, defined as the real part of `Complex.hypergeometric0F1 1 (y : ℂ)`
(Section III-A, Lemma 1, Eq. (7), `\label{eqn:joint_pdf_snrs}`). -/
def hypergeom0F1One (y : ℝ) : ℝ :=
  (Complex.hypergeometric0F1 1 (y : ℂ)).re

/-- Definitional expansion of `hypergeom0F1One`. -/
theorem hypergeom0F1One_def (y : ℝ) :
    hypergeom0F1One y = (Complex.hypergeometric0F1 1 (y : ℂ)).re :=
  (rfl)

/-- Bridge relating `hypergeom0F1One y` to `Complex.regularizedHGFun 0 {1} (y : ℂ)` via
`Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun` and `Complex.Gamma_one = 1`. -/
theorem hypergeom0F1One_eq_regularizedHGFun_re (y : ℝ) :
    hypergeom0F1One y = (Complex.regularizedHGFun 0 {1} (y : ℂ)).re := by
  have hb : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith
  rw [hypergeom0F1One_def, Complex.hypergeometric0F1_eq_Gamma_mul_regularizedHGFun hb,
    Complex.Gamma_one, one_mul]

/-- The series expansion `₀F₁(; 1; y) = ∑_{n=0}^∞ y^n / (n!)^2` used in Appendix A, Eq. (26)
(`\label{eqn:cdf_der_serie_exp}`). -/
theorem hasSum_hypergeom0F1One (y : ℝ) :
    HasSum (fun n : ℕ ↦ y ^ n / ((n ! : ℝ) ^ 2)) (hypergeom0F1One y) := by
  rw [hypergeom0F1One_eq_regularizedHGFun_re]
  have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 1 y
  simp only [Complex.ofReal_one] at h
  have hfun :
      (fun n : ℕ ↦ y ^ n / ((n ! : ℝ) ^ 2)) =
        fun n : ℕ ↦ y ^ n / ((n ! : ℝ) * Real.Gamma (1 + (n : ℝ))) := by
    ext n
    have hadd : (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 := add_comm 1 (n : ℝ)
    rw [hadd, Real.Gamma_nat_eq_factorial, sq]
  rw [hfun]
  exact h

/-- For nonnegative argument `y ≥ 0`, `₀F₁(; 1; y)` is nonnegative. -/
theorem hypergeom0F1One_nonneg {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ hypergeom0F1One y :=
  (hasSum_hypergeom0F1One y).nonneg fun _ ↦ by positivity

/-- The confluent hypergeometric limit function `₀F₁(; 1; ·)` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_hypergeom0F1One : Continuous hypergeom0F1One := by
  have h : hypergeom0F1One =
      (fun p : ℝ × ℝ ↦ (Complex.regularizedHGFun 0 {(p.1 : ℂ)} p.2).re) ∘
        fun y : ℝ ↦ ((1 : ℝ), y) := by
    ext y
    exact hypergeom0F1One_eq_regularizedHGFun_re y
  rw [h]
  exact Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
    (continuous_const.prodMk continuous_id)

/-- Identity `I_0(x) = ₀F₁(; 1; (x / 2)^2)` relating the modified Bessel function of the first kind
of order zero to the confluent hypergeometric limit function (NIST DLMF Eq. 10.39.9 at `m = 1`,
used in the proof of Lemma 1 `\label{lemm:pdf}`). -/
theorem besselI_zero_eq_hypergeom0F1One (x : ℝ) :
    Real.besselI 0 x = hypergeom0F1One ((x / 2) ^ 2) := by
  rw [Real.besselI_eq_rpow_mul, Real.rpow_zero, one_mul, zero_add, Complex.ofReal_one,
    hypergeom0F1One_eq_regularizedHGFun_re]

/-- Smooth analytic kernel of the conditional SNR PDF factor in Lemma 1 (agreeing with `snrCondPdf`
on `0 < r_k`). -/
def snrCondPdfKernel (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (r_k : ℝ) : ℝ :=
  (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
    Real.exp (-((r_k + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
      (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
    hypergeom0F1One
      (ρ ^ (2 * roundDelayExp δ k) * t * r_k /
        (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2))

/-- Definitional expansion of `snrCondPdfKernel`. -/
theorem snrCondPdfKernel_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (r_k : ℝ) :
    snrCondPdfKernel ρ δ P σ t k r_k =
      (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
        Real.exp (-((r_k + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
        hypergeom0F1One
          (ρ ^ (2 * roundDelayExp δ k) * t * r_k /
            (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) :=
  (rfl)

/-- The conditional SNR PDF factor for the `k`-th HARQ round given the mixing variable `t` in
Lemma 1, vanishing for `r_k ≤ 0` (Section III-A, Eq. (7), `\label{eqn:joint_pdf_snrs}`). -/
def snrCondPdf (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (r_k : ℝ) : ℝ :=
  if 0 < r_k then snrCondPdfKernel ρ δ P σ t k r_k else 0

/-- Definitional expansion of `snrCondPdf`. -/
theorem snrCondPdf_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (r_k : ℝ) :
    snrCondPdf ρ δ P σ t k r_k =
      if 0 < r_k then
        (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
          Real.exp (-((r_k + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
            (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
          hypergeom0F1One
            (ρ ^ (2 * roundDelayExp δ k) * t * r_k /
              (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2))
      else 0 :=
  (rfl)

/-- For `0 < r_k`, `snrCondPdf` coincides with `snrCondPdfKernel`. -/
theorem snrCondPdf_of_pos (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K)
    {r_k : ℝ} (hr : 0 < r_k) :
    snrCondPdf ρ δ P σ t k r_k = snrCondPdfKernel ρ δ P σ t k r_k := by
  simp [snrCondPdf, hr]

/-- For `r_k ≤ 0`, `snrCondPdf` vanishes. -/
@[simp]
theorem snrCondPdf_of_nonpos (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K)
    {r_k : ℝ} (hr : r_k ≤ 0) :
    snrCondPdf ρ δ P σ t k r_k = 0 := by
  simp [snrCondPdf, not_lt.mpr hr]

/-- For `0 ≤ ρ < 1`, `δ > 0`, `0 ≤ P k`, `0 ≤ t`, and `0 ≤ r_k`, `snrCondPdfKernel` is
nonnegative. -/
theorem snrCondPdfKernel_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : Fin K) (hP : 0 ≤ P k) {r_k : ℝ} (hr : 0 ≤ r_k) :
    0 ≤ snrCondPdfKernel ρ δ P σ t k r_k := by
  unfold snrCondPdfKernel
  have h1 : 0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
    one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hq : 0 ≤ ρ ^ (2 * roundDelayExp δ k) :=
    rpow_two_mul_roundDelayExp_nonneg hρ0 δ k
  have hF :
      0 ≤ hypergeom0F1One
        (ρ ^ (2 * roundDelayExp δ k) * t * r_k /
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) :=
    hypergeom0F1One_nonneg (by positivity)
  positivity

/-- For `0 ≤ ρ < 1`, `δ > 0`, `0 ≤ P k`, and `0 ≤ t`, the conditional SNR PDF factor
`snrCondPdf ρ δ P σ t k r_k` is nonnegative for all `r_k : ℝ`. -/
theorem snrCondPdf_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : Fin K) (hP : 0 ≤ P k) (r_k : ℝ) :
    0 ≤ snrCondPdf ρ δ P σ t k r_k := by
  by_cases hr : 0 < r_k
  · rw [snrCondPdf_of_pos ρ δ P σ t k hr]
    exact snrCondPdfKernel_nonneg hρ0 hρ1 hδ P σ ht k hP hr.le
  · rw [snrCondPdf_of_nonpos ρ δ P σ t k (not_lt.mp hr)]

/-- The joint PDF `f_{γ_1, ..., γ_K}(r_1, ..., r_K)` of the received SNRs `γ_1, ..., γ_K`
(Section III-A, Lemma 1, Eq. (7), `\label{eqn:joint_pdf_snrs}`). -/
def snrJointPdf (ρ δ : ℝ) (P σ : Fin K → ℝ) (r : Fin K → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k)

/-- Definitional expansion of `snrJointPdf`. -/
theorem snrJointPdf_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (r : Fin K → ℝ) :
    snrJointPdf ρ δ P σ r =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * ∏ k : Fin K, snrCondPdf ρ δ P σ t k (r k) :=
  (rfl)

/-- If some coordinate satisfies `r k ≤ 0`, the joint SNR PDF vanishes. -/
theorem snrJointPdf_eq_zero_of_nonpos (ρ δ : ℝ) (P σ : Fin K → ℝ) {r : Fin K → ℝ}
    {k : Fin K} (hk : r k ≤ 0) :
    snrJointPdf ρ δ P σ r = 0 := by
  rw [snrJointPdf_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
  have hprod : (∏ j : Fin K, snrCondPdf ρ δ P σ t j (r j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (snrCondPdf_of_nonpos ρ δ P σ t k hk)
  rw [hprod, mul_zero]

/-- **Lemma 1 (per-round Jacobian change of variables, `\label{lemm:pdf}`)**: under the change of
variables `r_k = P_k x_k^2` (so `x_k = √(r_k / P_k)` and `dx_k / dr_k = 1 / (2 P_k √(r_k / P_k))`),
the conditional amplitude PDF factor multiplied by the Jacobian equals the conditional SNR PDF
factor in Eq. (7) (`\label{eqn:joint_pdf_snrs}`). -/
theorem snrCondPdf_eq_amplitudeCondPdf_mul_jacobian {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : Fin K)
    (hP : 0 < P k) (hσ : σ k ≠ 0) {r_k : ℝ} (hr : 0 < r_k) :
    amplitudeCondPdf ρ δ σ t k (Real.sqrt (r_k / P k)) *
      (1 / (2 * P k * Real.sqrt (r_k / P k))) =
      snrCondPdf ρ δ P σ t k r_k := by
  have hrP : 0 < r_k / P k := div_pos hr hP
  have hx_pos : 0 < Real.sqrt (r_k / P k) := Real.sqrt_pos.mpr hrP
  rw [amplitudeCondPdf_of_pos ρ δ σ t k hx_pos, snrCondPdf_of_pos ρ δ P σ t k hr,
    snrCondPdfKernel_def, besselI_zero_eq_hypergeom0F1One]
  set c := 1 - ρ ^ (2 * roundDelayExp δ k)
  set q := ρ ^ (2 * roundDelayExp δ k)
  have hc : 0 < c := one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hq : 0 ≤ q := rpow_two_mul_roundDelayExp_nonneg hρ0 δ k
  have hx_ne : Real.sqrt (r_k / P k) ≠ 0 := hx_pos.ne'
  have hx_sq : (Real.sqrt (r_k / P k)) ^ 2 = r_k / P k := Real.sq_sqrt hrP.le
  have hP_ne : P k ≠ 0 := hP.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hpref :
      (Real.sqrt (r_k / P k) / ((σ k) ^ 2 * (c / 2))) *
        (1 / (2 * P k * Real.sqrt (r_k / P k))) =
        1 / (P k * (σ k) ^ 2 * c) := by
    field_simp
  have hexp :
      -(((Real.sqrt (r_k / P k)) ^ 2 + (σ k) ^ 2 * q * t) / ((σ k) ^ 2 * c)) =
        -((r_k + P k * (σ k) ^ 2 * q * t) / (P k * (σ k) ^ 2 * c)) := by
    rw [hx_sq]
    field_simp
  have harg :
      ((Real.sqrt (r_k / P k) * Real.sqrt (t * (σ k) ^ 2 * q) /
        ((σ k) ^ 2 * (c / 2))) / 2) ^ 2 =
        q * t * r_k / (P k * (σ k) ^ 2 * c ^ 2) := by
    have htsq : (Real.sqrt (t * (σ k) ^ 2 * q)) ^ 2 = t * (σ k) ^ 2 * q :=
      Real.sq_sqrt (by positivity)
    rw [div_div, div_pow, mul_pow, hx_sq, htsq]
    field_simp
  calc
    (Real.sqrt (r_k / P k) / ((σ k) ^ 2 * (c / 2))) *
        Real.exp (-(((Real.sqrt (r_k / P k)) ^ 2 + (σ k) ^ 2 * q * t) / ((σ k) ^ 2 * c))) *
        hypergeom0F1One
          (((Real.sqrt (r_k / P k) * Real.sqrt (t * (σ k) ^ 2 * q) /
            ((σ k) ^ 2 * (c / 2))) / 2) ^ 2) *
        (1 / (2 * P k * Real.sqrt (r_k / P k)))
    _ = ((Real.sqrt (r_k / P k) / ((σ k) ^ 2 * (c / 2))) *
          (1 / (2 * P k * Real.sqrt (r_k / P k)))) *
        Real.exp (-(((Real.sqrt (r_k / P k)) ^ 2 + (σ k) ^ 2 * q * t) / ((σ k) ^ 2 * c))) *
        hypergeom0F1One
          (((Real.sqrt (r_k / P k) * Real.sqrt (t * (σ k) ^ 2 * q) /
            ((σ k) ^ 2 * (c / 2))) / 2) ^ 2) := by ring
    _ = (1 / (P k * (σ k) ^ 2 * c)) *
        Real.exp (-((r_k + P k * (σ k) ^ 2 * q * t) / (P k * (σ k) ^ 2 * c))) *
        hypergeom0F1One (q * t * r_k / (P k * (σ k) ^ 2 * c ^ 2)) := by
      rw [hpref, hexp, harg]

/-- **Lemma 1 (`\label{lemm:pdf}`, Eq. (7) `\label{eqn:joint_pdf_snrs}`)**: under the Jacobian
transformation `γ_k = P_k |h_k|^2` (`r_k = P_k x_k^2`, `x_k = √(r_k / P_k)`), the joint amplitude
PDF `f_{|h_1|, ..., |h_K|}` of Eq. (3) multiplied by the `K`-dimensional Jacobian determinant
`∏_{k=1}^K 1 / (2 P_k √(r_k / P_k))` equals the joint SNR PDF `f_{γ_1, ..., γ_K}(r_1, ..., r_K)`
of Eq. (7). -/
theorem snrJointPdf_eq_amplitudeJointPdf_mul_jacobian {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    {r : Fin K → ℝ} (hr : ∀ k, 0 < r k) :
    amplitudeJointPdf ρ δ σ (fun k ↦ Real.sqrt (r k / P k)) *
      (∏ k : Fin K, (1 / (2 * P k * Real.sqrt (r k / P k)))) =
      snrJointPdf ρ δ P σ r := by
  unfold amplitudeJointPdf snrJointPdf
  rw [← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact snrCondPdf_eq_amplitudeCondPdf_mul_jacobian hρ0 hρ1 hδ P σ (mem_Ioi.mp ht).le k
    (hP k) (hσ k) (hr k)

/-- The joint cumulative distribution function `F_{γ_1, ..., γ_K}(z_1, ..., z_K)` of the received
SNRs `γ_1, ..., γ_K`, defined as the integral of the joint SNR PDF `snrJointPdf` over the
hyperrectangle `(0, z_1] × ⋯ × (0, z_K]` (Appendix A, Eq. (24), `\label{eqn:joint_cdf_der}`). -/
def snrJointCdf (ρ δ : ℝ) (P σ : Fin K → ℝ) (z : Fin K → ℝ) : ℝ :=
  ∫ r in Set.pi Set.univ (fun k : Fin K ↦ Set.Ioc (0 : ℝ) (z k)), snrJointPdf ρ δ P σ r

/-- Definitional expansion of `snrJointCdf`. -/
theorem snrJointCdf_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (z : Fin K → ℝ) :
    snrJointCdf ρ δ P σ z =
      ∫ r in Set.pi Set.univ (fun k : Fin K ↦ Set.Ioc (0 : ℝ) (z k)), snrJointPdf ρ δ P σ r :=
  (rfl)

/-- On the positive orthant `(0, z_1] × ⋯ × (0, z_K]`, `snrJointCdf` agrees with integrating the
smooth conditional kernel product `snrCondPdfKernel`. -/
theorem snrJointCdf_eq_kernel_integral (ρ δ : ℝ) (P σ : Fin K → ℝ) (z : Fin K → ℝ) :
    snrJointCdf ρ δ P σ z =
      ∫ r in Set.pi Set.univ (fun k : Fin K ↦ Set.Ioc (0 : ℝ) (z k)),
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * ∏ k : Fin K, snrCondPdfKernel ρ δ P σ t k (r k) := by
  rw [snrJointCdf_def]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun r hr ↦ ?_
  rw [snrJointPdf_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact snrCondPdf_of_pos ρ δ P σ t k (hr k (mem_univ k)).1

/-- The Type I HARQ outage probability `P_out(K) = F_{γ_1, ..., γ_K}(2^R - 1, ..., 2^R - 1)` after
`K` HARQ rounds at transmission rate `R` (Section III, Eq. (6), `\label{eqn:out_k_harq_fur}`). -/
def outageProb (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) : ℝ :=
  snrJointCdf ρ δ P σ (fun _ ↦ snrThreshold R)

/-- Definitional expansion of `outageProb`. -/
theorem outageProb_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) :
    outageProb ρ δ P σ R = snrJointCdf ρ δ P σ (fun _ ↦ snrThreshold R) :=
  (rfl)

end Papers.arxiv_2209_12784
