module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Guanghua Yang, Kam
   Weng Tam, Ming-Hua Xia, "A General Analytical Approach for Outage Analysis of HARQ-IR over
   Correlated Fading Channels", arXiv:2209.12975 (v1), https://arxiv.org/abs/2209.12975.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.NegativeMultinomial.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Gamma.Pi
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Product
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.CDF

/-!
# System Model and Outage Formulation for HARQ-IR over Correlated Rayleigh Fading Channels

* **Source**: arXiv:2209.12975v1

This module formalizes the system model, channel correlation model, accumulated mutual information,
outage formulation, conditional signal-to-noise ratio (SNR) density, negative-multinomial mixture
weights, and shifted-Gamma product cumulative distribution function (CDF) for hybrid automatic
repeat request with incremental redundancy (HARQ-IR) over time-correlated Rayleigh fading channels.

In a `K`-round HARQ-IR transmission with feedback delay `δ ≥ 1` and time-correlation parameter
`ρ ∈ (-1, 1)`, the 0-indexed round `k : Fin K` (corresponding to the `(k + 1)`-st transmission in
1-based indexing, so `(k + 1) + δ - 1 = k + δ`) has complex channel coefficient
`h_k = σ_k (√(1 - ρ^{2(k + δ)}) α_k + ρ^{k + δ} α_0)` and received SNR `γ_k = P_k |h_k|²`.
Conditioned on the shared fading power `T = |α_0|²`, the SNRs are independent noncentral
chi-squared (scaled) random variables whose conditional density admits a Poisson-Gamma series
expansion. Averaging over the exponential law of `T` yields a negative-multinomial mixture of
products of independent shifted-Gamma random variables.

## Main declarations

* `Papers.arxiv_2209_12975.harqReceivedSignal`: received block signal `y_k = h_k x_k + n_k`.
* `Papers.arxiv_2209_12975.harqCorrPow`, `Papers.arxiv_2209_12975.harqCorrSq`: correlation
  powers `ρ ^ (k + δ)` and `ρ ^ (2 * (k + δ))`.
* `Papers.arxiv_2209_12975.harqChannelCoeff`: correlated Rayleigh channel coefficient `h_k`.
* `Papers.arxiv_2209_12975.harqSNR`: received SNR `γ_k = P_k |h_k|²`.
* `Papers.arxiv_2209_12975.harqMarginalSNRMeasure`: marginal exponential law of `γ_k` with mean
  `P_k σ_k²`.
* `Papers.arxiv_2209_12975.harqAccumMutualInfo`: accumulated mutual information
  `I_K = ∑ k, log₂ (1 + γ_k)`.
* `Papers.arxiv_2209_12975.harqProductGain`: shifted-SNR product gain `G = ∏ k, (1 + γ_k)`.
* `Papers.arxiv_2209_12975.harqOutageMeasure_eq_productGainMeasure`: equivalence of the outage
  event `I_K < R` and the product-gain threshold event `G < 2 ^ R`.
* `Papers.arxiv_2209_12975.harqScale`, `Papers.arxiv_2209_12975.harqWeightRatio`: conditional
  scale parameter `Ω_k = P_k σ_k² (1 - ρ^{2(k + δ)})` and weight ratio
  `ρ^{2(k + δ)} / (1 - ρ^{2(k + δ)})`.
* `Papers.arxiv_2209_12975.harqConditionalSNRPDF`: conditional density of `γ_k` given
  `T = |α_0|²`, expressed via `₀F₁(; 1; ·)`, together with its Poisson-Gamma series decomposition
  `Papers.arxiv_2209_12975.harqConditionalSNRPDF_eq_poisson_gamma_tsum`.
* `Papers.arxiv_2209_12975.harqSuccessWeight`, `Papers.arxiv_2209_12975.harqCatWeight`,
  `Papers.arxiv_2209_12975.harqWeight`: negative-multinomial mixture weights `W_l` and their
  bridge `Papers.arxiv_2209_12975.harqWeight_eq_negativeMultinomialWeightReal` to
  `TauCeti.Probability.negativeMultinomialWeightReal`.
* `Papers.arxiv_2209_12975.harqGammaProdMeasure`,
  `Papers.arxiv_2209_12975.harqShiftedGammaProdCDF`: product Gamma measure and CDF `F_{A_l}(x)`
  of the shifted-Gamma product `∏ k, (1 + R_{l, k})`.
* `Papers.arxiv_2209_12975.harqProductGainCDF`, `Papers.arxiv_2209_12975.harqOutageProb`:
  mixture CDF `F_G(x)` and exact outage probability `p_{out, K} = F_G(2 ^ R)`.
* `Papers.arxiv_2209_12975.harqScaledPower`, `Papers.arxiv_2209_12975.harqNormScale`,
  `Papers.arxiv_2209_12975.harqComponentOrder`: high-SNR power scaling `P_k = γ θ_k`, normalized
  scale `ζ_k = θ_k σ_k² (1 - ρ^{2(k + δ)})`, and component diversity exponent
  `d_{A_l} = K + ∑ k, l_k`.
* `Papers.arxiv_2209_12975.harqCorrLossFactor`, `Papers.arxiv_2209_12975.harqRatePolynomial`,
  `Papers.arxiv_2209_12975.harqPowerProduct`,
  `Papers.arxiv_2209_12975.harqAsymptoticOutageProb`: time-correlation factor `ℓ(ρ, K)`, rate
  factor `𝒢_K(x)`, power product `P_Π = ∏ k, P_k`, and decoupled asymptotic outage probability
  `p_{out_asy, K}`.

## Source correspondence

* `\label{sec:sys_mod}`, `\label{sec:corr}`: Section II system model,
  HARQ-IR protocol, and correlated Rayleigh fading formulation.
* `\label{eqn:sign_mod}`: `Papers.arxiv_2209_12975.harqReceivedSignal`.
* `\label{eqn:R_k_def}`: `Papers.arxiv_2209_12975.harqChannelCoeff`,
  `Papers.arxiv_2209_12975.harqChannelCoeff_unit_variance`.
* `\label{eqn:SNR}`: `Papers.arxiv_2209_12975.harqSNR`, `Papers.arxiv_2209_12975.harqSNR_eq`,
  `Papers.arxiv_2209_12975.harqMarginalSNRMeasure`.
* `\label{eqn:out_prob_def}`:
  `Papers.arxiv_2209_12975.harqOutageMeasure_eq_productGainMeasure`,
  `Papers.arxiv_2209_12975.harqOutageProb`.
* `\label{eqn:def:accum_inf}`: `Papers.arxiv_2209_12975.harqAccumMutualInfo`.
* `\label{eqn:out_prob_rew}`: `Papers.arxiv_2209_12975.harqProductGain`,
  `Papers.arxiv_2209_12975.harqAccumMutualInfo_eq_logb_harqProductGain`,
  `Papers.arxiv_2209_12975.harqOutageEvent_iff_productGain_lt`,
  `Papers.arxiv_2209_12975.harqOutageMeasure_eq_productGainMeasure`.
* `\label{eqn:cond_pdf_r_k_rew}`: `Papers.arxiv_2209_12975.harqScale`,
  `Papers.arxiv_2209_12975.harqConditionalSNRPDF`,
  `Papers.arxiv_2209_12975.harqConditionalSNRPDF_eq_poisson_gamma_tsum`.
* `\label{eqn:W_l_def_sec}`: `Papers.arxiv_2209_12975.harqSuccessWeight`,
  `Papers.arxiv_2209_12975.harqCatWeight`, `Papers.arxiv_2209_12975.harqWeight`,
  `Papers.arxiv_2209_12975.harqWeight_eq_negativeMultinomialWeightReal`,
  `Papers.arxiv_2209_12975.tsum_harqWeight`.
* `\label{eqn:gamma_snr_rel}`,
  `\label{eqn:out_pro_hat_G_asy_def}`: `Papers.arxiv_2209_12975.harqScaledPower`,
  `Papers.arxiv_2209_12975.harqNormScale`, `Papers.arxiv_2209_12975.harqComponentOrder`,
  `Papers.arxiv_2209_12975.harqCorrLossFactor`, `Papers.arxiv_2209_12975.harqRatePolynomial`,
  `Papers.arxiv_2209_12975.harqPowerProduct`,
  `Papers.arxiv_2209_12975.harqAsymptoticOutageProb`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2209_12975

/-! ### Section II-B: Signal and Correlated Rayleigh Fading Model -/

/-- The received baseband signal block of length `L` in a single HARQ-IR round with scalar block
fading coefficient `h`, transmitted sub-codeword `x`, and additive noise vector `n`. -/
def harqReceivedSignal {L : ℕ} (h : ℂ) (x n : Fin L → ℂ) : Fin L → ℂ :=
  fun i ↦ h * x i + n i

/-- Unfolds `harqReceivedSignal` to its defining coordinatewise affine map. -/
theorem harqReceivedSignal_def {L : ℕ} (h : ℂ) (x n : Fin L → ℂ) :
    harqReceivedSignal h x n = fun i ↦ h * x i + n i := by
  rfl

/-- Coordinatewise evaluation of `harqReceivedSignal`. -/
@[simp]
theorem harqReceivedSignal_apply {L : ℕ} (h : ℂ) (x n : Fin L → ℂ) (i : Fin L) :
    harqReceivedSignal h x n i = h * x i + n i := by
  rfl

/-- The time-correlation power `ρ ^ (k + δ)` at 0-based HARQ round `k` with feedback delay `δ`
(corresponding to `(k + 1) + δ - 1 = k + δ` in 1-based round indexing). -/
def harqCorrPow (ρ : ℝ) (δ k : ℕ) : ℝ :=
  ρ ^ (k + δ)

/-- Unfolds `harqCorrPow`. -/
theorem harqCorrPow_def (ρ : ℝ) (δ k : ℕ) :
    harqCorrPow ρ δ k = ρ ^ (k + δ) := by
  rfl

/-- The squared time-correlation power `ρ ^ (2 * (k + δ))` at 0-based HARQ round `k` with feedback
delay `δ`. -/
def harqCorrSq (ρ : ℝ) (δ k : ℕ) : ℝ :=
  ρ ^ (2 * (k + δ))

/-- Unfolds `harqCorrSq`. -/
theorem harqCorrSq_def (ρ : ℝ) (δ k : ℕ) :
    harqCorrSq ρ δ k = ρ ^ (2 * (k + δ)) := by
  rfl

/-- `harqCorrSq` is the square of `harqCorrPow`. -/
theorem harqCorrSq_eq_sq (ρ : ℝ) (δ k : ℕ) :
    harqCorrSq ρ δ k = (harqCorrPow ρ δ k) ^ 2 := by
  rw [harqCorrSq_def, harqCorrPow_def, mul_comm, pow_mul]

/-- The squared correlation factor `harqCorrSq ρ δ k` is always nonnegative. -/
theorem harqCorrSq_nonneg (ρ : ℝ) (δ k : ℕ) :
    0 ≤ harqCorrSq ρ δ k := by
  rw [harqCorrSq_eq_sq]
  exact sq_nonneg _

/-- For `|ρ| ≤ 1`, the squared correlation factor `harqCorrSq ρ δ k` is at most `1`. -/
theorem harqCorrSq_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1) (δ k : ℕ) :
    harqCorrSq ρ δ k ≤ 1 := by
  have h : harqCorrSq ρ δ k = |ρ| ^ (2 * (k + δ)) := by
    rw [← abs_of_nonneg (harqCorrSq_nonneg ρ δ k), harqCorrSq_def, abs_pow]
  rw [h]
  exact pow_le_one₀ (abs_nonneg ρ) hρ

/-- For `|ρ| < 1` and feedback delay `1 ≤ δ`, the squared correlation factor `harqCorrSq ρ δ k` is
strictly less than `1`. -/
theorem harqCorrSq_lt_one {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (k : ℕ) :
    harqCorrSq ρ δ k < 1 := by
  have h : harqCorrSq ρ δ k = |ρ| ^ (2 * (k + δ)) := by
    rw [← abs_of_nonneg (harqCorrSq_nonneg ρ δ k), harqCorrSq_def, abs_pow]
  rw [h]
  exact pow_lt_one₀ (abs_nonneg ρ) hρ (by omega)

/-- For `|ρ| < 1` and feedback delay `1 ≤ δ`, the innovation variance weight
`1 - harqCorrSq ρ δ k` is strictly positive. -/
theorem one_sub_harqCorrSq_pos {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (k : ℕ) :
    0 < 1 - harqCorrSq ρ δ k :=
  sub_pos.mpr (harqCorrSq_lt_one hρ hδ k)

/-- At zero time correlation `ρ = 0` and positive delay `1 ≤ δ`, `harqCorrPow 0 δ k = 0`. -/
@[simp]
theorem harqCorrPow_zero {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    harqCorrPow 0 δ k = 0 := by
  rw [harqCorrPow_def, zero_pow (by omega)]

/-- At zero time correlation `ρ = 0` and positive delay `1 ≤ δ`, `harqCorrSq 0 δ k = 0`. -/
@[simp]
theorem harqCorrSq_zero {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    harqCorrSq 0 δ k = 0 := by
  rw [harqCorrSq_def, zero_pow (by omega)]

/-- The complex Rayleigh fading channel coefficient `h_k` in HARQ round `k : Fin K`, expressed in
terms of the root-mean-square amplitude `σ k`, the correlation parameter `ρ`, the feedback delay
`δ`, the shared reference complex Gaussian innovation `α₀`, and the round innovation `α k`. -/
def harqChannelCoeff {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) (α : Fin K → ℂ)
    (k : Fin K) : ℂ :=
  (σ k : ℂ) * ((Real.sqrt (1 - harqCorrSq ρ δ k) : ℂ) * α k + (harqCorrPow ρ δ k : ℂ) * α₀)

/-- Unfolds `harqChannelCoeff`. -/
theorem harqChannelCoeff_def {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) (α : Fin K → ℂ)
    (k : Fin K) :
    harqChannelCoeff σ ρ δ α₀ α k =
      (σ k : ℂ) *
        ((Real.sqrt (1 - harqCorrSq ρ δ k) : ℂ) * α k + (harqCorrPow ρ δ k : ℂ) * α₀) := by
  rfl

/-- The squared weights of the innovation `α k` and shared reference component `α₀` in
`harqChannelCoeff` sum to `1` whenever `|ρ| ≤ 1`, preserving unit variance of the normalized
fading factor. -/
theorem harqChannelCoeff_unit_variance {ρ : ℝ} (hρ : |ρ| ≤ 1) (δ k : ℕ) :
    (Real.sqrt (1 - harqCorrSq ρ δ k)) ^ 2 + (harqCorrPow ρ δ k) ^ 2 = 1 := by
  have hle : 0 ≤ 1 - harqCorrSq ρ δ k := sub_nonneg.mpr (harqCorrSq_le_one hρ δ k)
  rw [Real.sq_sqrt hle, ← harqCorrSq_eq_sq, sub_add_cancel]

/-- The received signal-to-noise ratio `γ_k = P_k |h_k|²` in HARQ round `k : Fin K`. -/
def harqSNR {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) (α : Fin K → ℂ) (k : Fin K) : ℝ :=
  P k * Complex.normSq (harqChannelCoeff σ ρ δ α₀ α k)

/-- Unfolds `harqSNR`. -/
theorem harqSNR_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) (α : Fin K → ℂ)
    (k : Fin K) :
    harqSNR P σ ρ δ α₀ α k = P k * Complex.normSq (harqChannelCoeff σ ρ δ α₀ α k) := by
  rfl

/-- Explicit expansion of `harqSNR` factoring out the mean SNR `P k * (σ k) ^ 2`. -/
theorem harqSNR_eq {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) (α : Fin K → ℂ)
    (k : Fin K) :
    harqSNR P σ ρ δ α₀ α k =
      P k * (σ k) ^ 2 *
        Complex.normSq ((Real.sqrt (1 - harqCorrSq ρ δ k) : ℂ) * α k +
          (harqCorrPow ρ δ k : ℂ) * α₀) := by
  rw [harqSNR_def, harqChannelCoeff_def, map_mul, Complex.normSq_ofReal]
  ring

/-- The received SNR `harqSNR` is nonnegative whenever the transmit power `P k` is nonnegative. -/
theorem harqSNR_nonneg {K : ℕ} {P : Fin K → ℝ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ)
    (α : Fin K → ℂ) {k : Fin K} (hP : 0 ≤ P k) :
    0 ≤ harqSNR P σ ρ δ α₀ α k :=
  mul_nonneg hP (Complex.normSq_nonneg _)

/-- The underlying probability measure of the independent circularly-symmetric standard complex
normal innovations `(α₀, α₁, …, α_K) ~ CN(0, 1)^{K + 1}` in Section II-B. -/
def harqInnovationMeasure (K : ℕ) : Measure (ℂ × (Fin K → ℂ)) :=
  TauCeti.Probability.properComplexGaussianScalar.prod
    (Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar))

/-- Unfolds `harqInnovationMeasure`. -/
theorem harqInnovationMeasure_def (K : ℕ) :
    harqInnovationMeasure K =
      TauCeti.Probability.properComplexGaussianScalar.prod
        (Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar)) := by
  rfl

/-- `harqInnovationMeasure K` is a probability measure for all `K : ℕ`. -/
instance isProbabilityMeasure_harqInnovationMeasure (K : ℕ) :
    IsProbabilityMeasure (harqInnovationMeasure K) := by
  rw [harqInnovationMeasure_def]
  infer_instance

/-- The `K × K` Hermitian channel covariance matrix `C_{jk} = σ_j σ_k` (diagonal) and
`σ_j σ_k ρ^{j + k + 2δ}` (off-diagonal) of the correlated Rayleigh fading vector `h`. -/
def harqChannelCov {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun j k ↦
    ((σ j * σ k * (if j = k then 1 else harqCorrPow ρ δ j * harqCorrPow ρ δ k) : ℝ) : ℂ)

/-- Unfolds `harqChannelCov`. -/
theorem harqChannelCov_def {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    harqChannelCov σ ρ δ =
      Matrix.of fun j k ↦
        ((σ j * σ k * (if j = k then 1 else harqCorrPow ρ δ j * harqCorrPow ρ δ k) : ℝ) : ℂ) := by
  rfl

/-- `harqChannelCoeff` is continuous and hence measurable in `(α₀, α)`. -/
@[fun_prop]
theorem measurable_harqChannelCoeff {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    Measurable (fun p : ℂ × (Fin K → ℂ) ↦ harqChannelCoeff σ ρ δ p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  unfold harqChannelCoeff
  fun_prop

/-- The joint law of the correlated Rayleigh fading coefficient vector `(h₁, …, h_K)` induced by
the Section II-B complex Gaussian innovations `harqInnovationMeasure K`. -/
def harqChannelCoeffMeasure {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) : Measure (Fin K → ℂ) :=
  (harqInnovationMeasure K).map (fun p ↦ harqChannelCoeff σ ρ δ p.1 p.2)

/-- Unfolds `harqChannelCoeffMeasure`. -/
theorem harqChannelCoeffMeasure_def {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    harqChannelCoeffMeasure σ ρ δ =
      (harqInnovationMeasure K).map (fun p ↦ harqChannelCoeff σ ρ δ p.1 p.2) := by
  rfl

/-- `harqChannelCoeffMeasure σ ρ δ` is a probability measure. -/
instance isProbabilityMeasure_harqChannelCoeffMeasure {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ)
    (δ : ℕ) : IsProbabilityMeasure (harqChannelCoeffMeasure σ ρ δ) := by
  rw [harqChannelCoeffMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_harqChannelCoeff σ ρ δ).aemeasurable).mpr inferInstance

/-- `harqSNR` is measurable in `(α₀, α)`. -/
@[fun_prop]
theorem measurable_harqSNR {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    Measurable (fun p : ℂ × (Fin K → ℂ) ↦ harqSNR P σ ρ δ p.1 p.2) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  unfold harqSNR harqChannelCoeff
  fun_prop

/-- The joint probability law of the correlated received SNRs `(γ₁, …, γ_K)` under
`harqInnovationMeasure K`. -/
def harqSNRMeasure {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) : Measure (Fin K → ℝ) :=
  (harqInnovationMeasure K).map (fun p ↦ harqSNR P σ ρ δ p.1 p.2)

/-- Unfolds `harqSNRMeasure`. -/
theorem harqSNRMeasure_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    harqSNRMeasure P σ ρ δ =
      (harqInnovationMeasure K).map (fun p ↦ harqSNR P σ ρ δ p.1 p.2) := by
  rfl

/-- `harqSNRMeasure P σ ρ δ` is a probability measure. -/
instance isProbabilityMeasure_harqSNRMeasure {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    IsProbabilityMeasure (harqSNRMeasure P σ ρ δ) := by
  rw [harqSNRMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_harqSNR P σ ρ δ).aemeasurable).mpr inferInstance

/-- The marginal exponential distribution of the SNR `γ_k` in HARQ round `k`, represented as a
Gamma measure of shape `1` and rate `(P k * (σ k) ^ 2)⁻¹` (mean `P k * (σ k) ^ 2`). -/
def harqMarginalSNRMeasure {K : ℕ} (P σ : Fin K → ℝ) (k : Fin K) : Measure ℝ :=
  gammaMeasure 1 (P k * (σ k) ^ 2)⁻¹

/-- Unfolds `harqMarginalSNRMeasure`. -/
theorem harqMarginalSNRMeasure_def {K : ℕ} (P σ : Fin K → ℝ) (k : Fin K) :
    harqMarginalSNRMeasure P σ k = gammaMeasure 1 (P k * (σ k) ^ 2)⁻¹ := by
  rfl

/-- For positive transmit power `0 < P k` and nonzero root-mean-square fading amplitude `σ k ≠ 0`,
`harqMarginalSNRMeasure P σ k` is a probability measure. -/
theorem isProbabilityMeasure_harqMarginalSNRMeasure {K : ℕ} {P σ : Fin K → ℝ} {k : Fin K}
    (hP : 0 < P k) (hσ : σ k ≠ 0) :
    IsProbabilityMeasure (harqMarginalSNRMeasure P σ k) := by
  rw [harqMarginalSNRMeasure_def]
  have hσ2 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero hσ
  exact isProbabilityMeasure_gammaMeasure zero_lt_one (inv_pos.mpr (mul_pos hP hσ2))

/-! ### Section II-C: Accumulated Mutual Information, Product Gain, and Outage Formulation -/

/-- The accumulated mutual information `I_K = ∑ k, log₂ (1 + γ_k)` over `K` HARQ-IR rounds with
per-round SNR vector `γ : Fin K → ℝ`. -/
def harqAccumMutualInfo {K : ℕ} (γ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + γ k)

/-- Unfolds `harqAccumMutualInfo`. -/
theorem harqAccumMutualInfo_def {K : ℕ} (γ : Fin K → ℝ) :
    harqAccumMutualInfo γ = ∑ k : Fin K, Real.logb 2 (1 + γ k) := by
  rfl

/-- The accumulated mutual information is nonnegative for nonnegative per-round SNRs. -/
theorem harqAccumMutualInfo_nonneg {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    0 ≤ harqAccumMutualInfo γ := by
  rw [harqAccumMutualInfo_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact Real.logb_nonneg (by norm_num) (by linarith [hγ k])

/-- The shifted-SNR product gain `G = ∏ k, (1 + γ_k)` across `K` HARQ-IR rounds. -/
def harqProductGain {K : ℕ} (γ : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, (1 + γ k)

/-- Unfolds `harqProductGain`. -/
theorem harqProductGain_def {K : ℕ} (γ : Fin K → ℝ) :
    harqProductGain γ = ∏ k : Fin K, (1 + γ k) := by
  rfl

/-- At the zero SNR vector, the product gain is `1`. -/
@[simp]
theorem harqProductGain_zero {K : ℕ} :
    harqProductGain (0 : Fin K → ℝ) = 1 := by
  simp [harqProductGain_def]

/-- For nonnegative per-round SNRs, the product gain `harqProductGain γ` is at least `1`. -/
theorem one_le_harqProductGain {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    1 ≤ harqProductGain γ := by
  rw [harqProductGain_def]
  exact Finset.prod_induction _ (fun x ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    (fun k _ ↦ by linarith [hγ k])

/-- For nonnegative per-round SNRs, the product gain `harqProductGain γ` is strictly positive. -/
theorem harqProductGain_pos {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) :
    0 < harqProductGain γ :=
  zero_lt_one.trans_le (one_le_harqProductGain hγ)

/-- `harqProductGain` is continuous on `Fin K → ℝ`. -/
@[fun_prop]
theorem continuous_harqProductGain {K : ℕ} :
    Continuous (harqProductGain (K := K)) := by
  unfold harqProductGain
  fun_prop

/-- `harqProductGain` is measurable on `Fin K → ℝ`. -/
@[fun_prop]
theorem measurable_harqProductGain {K : ℕ} :
    Measurable (harqProductGain (K := K)) :=
  continuous_harqProductGain.measurable

/-- The accumulated mutual information `I_K` equals `log₂ G`, the base-2 logarithm of the
shifted-SNR product gain `G = ∏ k, (1 + γ_k)`, for nonnegative SNRs. -/
theorem harqAccumMutualInfo_eq_logb_harqProductGain {K : ℕ} {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 ≤ γ k) :
    harqAccumMutualInfo γ = Real.logb 2 (harqProductGain γ) := by
  rw [harqAccumMutualInfo_def, harqProductGain_def]
  simp only [Real.logb, ← Finset.sum_div]
  rw [Real.log_prod]
  intro k _
  have : 0 < 1 + γ k := by linarith [hγ k]
  exact this.ne'

/-- For nonnegative per-round SNRs, the outage event `harqAccumMutualInfo γ < R` holds if and only
if the product gain satisfies `harqProductGain γ < 2 ^ R`. -/
theorem harqOutageEvent_iff_productGain_lt {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (R : ℝ) :
    harqAccumMutualInfo γ < R ↔ harqProductGain γ < (2 : ℝ) ^ R := by
  rw [harqAccumMutualInfo_eq_logb_harqProductGain hγ]
  exact Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (harqProductGain_pos hγ)

/-- Under any joint SNR measure `μ` on `Fin K → ℝ`, the measure of the nonnegativity-constrained
outage event `{γ | (∀ k, 0 ≤ γ k) ∧ I_K(γ) < R}` equals that of the product-gain threshold event
`{γ | (∀ k, 0 ≤ γ k) ∧ G(γ) < 2 ^ R}`. -/
theorem harqOutageMeasure_eq_productGainMeasure {K : ℕ} (μ : Measure (Fin K → ℝ)) (R : ℝ) :
    μ {γ : Fin K → ℝ | (∀ k, 0 ≤ γ k) ∧ harqAccumMutualInfo γ < R} =
      μ {γ : Fin K → ℝ | (∀ k, 0 ≤ γ k) ∧ harqProductGain γ < (2 : ℝ) ^ R} := by
  congr 1
  ext γ
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hγ
  exact harqOutageEvent_iff_productGain_lt hγ R

/-- The probability law of the shifted-SNR product gain `G = ∏ k, (1 + γ_k)` induced by the
Section II-B correlated Rayleigh channel innovations `harqInnovationMeasure K`. -/
def harqProductGainMeasure {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) : Measure ℝ :=
  (harqInnovationMeasure K).map (fun p ↦ harqProductGain (harqSNR P σ ρ δ p.1 p.2))

/-- Unfolds `harqProductGainMeasure`. -/
theorem harqProductGainMeasure_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    harqProductGainMeasure P σ ρ δ =
      (harqInnovationMeasure K).map (fun p ↦ harqProductGain (harqSNR P σ ρ δ p.1 p.2)) := by
  rfl

/-- `harqProductGainMeasure P σ ρ δ` is a probability measure. -/
instance isProbabilityMeasure_harqProductGainMeasure {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ)
    (δ : ℕ) : IsProbabilityMeasure (harqProductGainMeasure P σ ρ δ) := by
  rw [harqProductGainMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_harqProductGain.comp (measurable_harqSNR P σ ρ δ)).aemeasurable).mpr inferInstance

/-- The cumulative distribution function `F_G(x) = Pr(G ≤ x)` of the correlated Rayleigh
shifted-SNR product gain `G = ∏ k, (1 + γ_k)` under `harqInnovationMeasure K`. -/
def harqProductGainCDF {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (x : ℝ) : ℝ :=
  (harqProductGainMeasure P σ ρ δ).real (Iic x)

/-- Unfolds `harqProductGainCDF`. -/
theorem harqProductGainCDF_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (x : ℝ) :
    harqProductGainCDF P σ ρ δ x = (harqProductGainMeasure P σ ρ δ).real (Iic x) := by
  rfl

/-- `harqProductGainCDF P σ ρ δ x` equals Mathlib's `ProbabilityTheory.cdf` of
`harqProductGainMeasure P σ ρ δ`. -/
theorem harqProductGainCDF_eq_cdf {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (x : ℝ) :
    harqProductGainCDF P σ ρ δ x = ProbabilityTheory.cdf (harqProductGainMeasure P σ ρ δ) x := by
  rw [harqProductGainCDF_def, ProbabilityTheory.cdf_eq_real]

/-- `harqProductGainCDF` is always nonnegative. -/
theorem harqProductGainCDF_nonneg {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (x : ℝ) :
    0 ≤ harqProductGainCDF P σ ρ δ x :=
  measureReal_nonneg

/-- `harqProductGainCDF` is at most `1`. -/
theorem harqProductGainCDF_le_one {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (x : ℝ) :
    harqProductGainCDF P σ ρ δ x ≤ 1 :=
  measureReal_le_one

/-- For nonnegative transmit powers `∀ k, 0 ≤ P k`, `harqProductGainCDF` vanishes for `x < 1`. -/
theorem harqProductGainCDF_of_lt_one {K : ℕ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 ≤ P k)
    (ρ : ℝ) (δ : ℕ) {x : ℝ} (hx : x < 1) :
    harqProductGainCDF P σ ρ δ x = 0 := by
  rw [harqProductGainCDF_def, harqProductGainMeasure_def, measureReal_def,
    Measure.map_apply (f := fun p : ℂ × (Fin K → ℂ) ↦ harqProductGain (harqSNR P σ ρ δ p.1 p.2))
      (measurable_harqProductGain.comp (measurable_harqSNR P σ ρ δ)) measurableSet_Iic]
  have hemp : (fun p : ℂ × (Fin K → ℂ) ↦ harqProductGain (harqSNR P σ ρ δ p.1 p.2)) ⁻¹' Iic x =
      ∅ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    exact hx.trans_le (one_le_harqProductGain fun k ↦ harqSNR_nonneg σ ρ δ p.1 p.2 (hP k))
  rw [hemp, measure_empty, ENNReal.toReal_zero]

/-- The exact outage probability `p_{out, K} = Pr(I_K < R)` of HARQ-IR over correlated Rayleigh
fading channels under the Section II system model (`harqInnovationMeasure K`). -/
def harqOutageProb {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) : ℝ :=
  (harqInnovationMeasure K).real
    {p : ℂ × (Fin K → ℂ) | harqAccumMutualInfo (harqSNR P σ ρ δ p.1 p.2) < R}

/-- Unfolds `harqOutageProb`. -/
theorem harqOutageProb_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    harqOutageProb P σ ρ δ R =
      (harqInnovationMeasure K).real
        {p : ℂ × (Fin K → ℂ) | harqAccumMutualInfo (harqSNR P σ ρ δ p.1 p.2) < R} := by
  rfl

/-- `harqOutageProb` is always nonnegative. -/
theorem harqOutageProb_nonneg {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    0 ≤ harqOutageProb P σ ρ δ R :=
  measureReal_nonneg

/-- `harqOutageProb` is at most `1`. -/
theorem harqOutageProb_le_one {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    harqOutageProb P σ ρ δ R ≤ 1 :=
  measureReal_le_one

/-- For nonnegative transmit powers, the outage probability `Pr(I_K < R)` equals the strict
product-gain probability `Pr(G < 2 ^ R)` under `harqProductGainMeasure P σ ρ δ`. -/
theorem harqOutageProb_eq_productGainMeasure_Iio {K : ℕ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 ≤ P k) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    harqOutageProb P σ ρ δ R =
      (harqProductGainMeasure P σ ρ δ).real (Iio ((2 : ℝ) ^ R)) := by
  rw [harqOutageProb_def, harqProductGainMeasure_def, measureReal_def, measureReal_def,
    Measure.map_apply (f := fun p : ℂ × (Fin K → ℂ) ↦ harqProductGain (harqSNR P σ ρ δ p.1 p.2))
      (measurable_harqProductGain.comp (measurable_harqSNR P σ ρ δ)) measurableSet_Iio]
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
  exact harqOutageEvent_iff_productGain_lt (fun k ↦ harqSNR_nonneg σ ρ δ p.1 p.2 (hP k)) R

/-- The standard exponential probability density function `f_T(t) = e^{-t}` (`t ≥ 0`) of the
shared fading power `T = |α₀|²` for `α₀ ~ CN(0, 1)`. -/
def harqSharedFadingPDF (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-t) else 0

/-- Unfolds `harqSharedFadingPDF`. -/
theorem harqSharedFadingPDF_def (t : ℝ) :
    harqSharedFadingPDF t = if 0 ≤ t then Real.exp (-t) else 0 := by
  rfl

/-- Evaluation of `harqSharedFadingPDF` on `0 ≤ t`. -/
theorem harqSharedFadingPDF_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    harqSharedFadingPDF t = Real.exp (-t) := by
  rw [harqSharedFadingPDF_def, ite_eq_left ht]

/-- `harqSharedFadingPDF` vanishes for `t < 0`. -/
@[simp]
theorem harqSharedFadingPDF_of_neg {t : ℝ} (ht : t < 0) :
    harqSharedFadingPDF t = 0 := by
  rw [harqSharedFadingPDF_def, ite_eq_right (not_le.mpr ht)]

/-! ### Section III: Conditional SNR PDF, Negative-Multinomial Weights, and Product Gain CDF -/

/-- The conditional scale parameter `Ω_k = P_k σ_k² (1 - ρ^{2(k + δ)})` in HARQ round `k : Fin K`.
-/
def harqScale {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K) : ℝ :=
  P k * (σ k) ^ 2 * (1 - harqCorrSq ρ δ k)

/-- Unfolds `harqScale`. -/
theorem harqScale_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K) :
    harqScale P σ ρ δ k = P k * (σ k) ^ 2 * (1 - harqCorrSq ρ δ k) := by
  rfl

/-- For positive transmit power `0 < P k`, nonzero fading parameter `σ k ≠ 0`, sub-unit correlation
`|ρ| < 1`, and positive feedback delay `1 ≤ δ`, the conditional scale parameter `harqScale` is
strictly positive. -/
theorem harqScale_pos {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ} {k : Fin K}
    (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    0 < harqScale P σ ρ δ k := by
  rw [harqScale_def]
  have hσ2 : 0 < (σ k) ^ 2 := sq_pos_of_ne_zero hσ
  exact mul_pos (mul_pos hP hσ2) (one_sub_harqCorrSq_pos hρ hδ k)

/-- The correlation-to-innovation variance ratio `ρ^{2(k + δ)} / (1 - ρ^{2(k + δ)})` in HARQ round
`k`. -/
def harqWeightRatio (ρ : ℝ) (δ k : ℕ) : ℝ :=
  harqCorrSq ρ δ k / (1 - harqCorrSq ρ δ k)

/-- Unfolds `harqWeightRatio`. -/
theorem harqWeightRatio_def (ρ : ℝ) (δ k : ℕ) :
    harqWeightRatio ρ δ k = harqCorrSq ρ δ k / (1 - harqCorrSq ρ δ k) := by
  rfl

/-- For `|ρ| < 1` and `1 ≤ δ`, `harqWeightRatio ρ δ k` is nonnegative. -/
theorem harqWeightRatio_nonneg {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (k : ℕ) :
    0 ≤ harqWeightRatio ρ δ k := by
  rw [harqWeightRatio_def]
  exact div_nonneg (harqCorrSq_nonneg ρ δ k) (one_sub_harqCorrSq_pos hρ hδ k).le

/-- At zero time correlation `ρ = 0` and positive delay `1 ≤ δ`, `harqWeightRatio 0 δ k = 0`. -/
@[simp]
theorem harqWeightRatio_zero {δ : ℕ} (hδ : 1 ≤ δ) (k : ℕ) :
    harqWeightRatio 0 δ k = 0 := by
  rw [harqWeightRatio_def, harqCorrSq_zero hδ, zero_div]

/-- The conditional probability density function `f_{γ_k | T}(x | T)` of the SNR `γ_k` given the
shared reference fading power `T = |α₀|²`, expressed in terms of the confluent hypergeometric limit
function `₀F₁(; 1; ·)`. -/
def harqConditionalSNRPDF {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K) (T x : ℝ) : ℝ :=
  if 0 ≤ x then
    (harqScale P σ ρ δ k)⁻¹ *
      Real.exp (-(x + P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T) / harqScale P σ ρ δ k) *
      (Complex.regularizedHGFun 0 {1}
        (((harqCorrSq ρ δ k * T * x /
          ((1 - harqCorrSq ρ δ k) * harqScale P σ ρ δ k) : ℝ) : ℂ))).re
  else 0

/-- Unfolds `harqConditionalSNRPDF`. -/
theorem harqConditionalSNRPDF_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K)
    (T x : ℝ) :
    harqConditionalSNRPDF P σ ρ δ k T x =
      if 0 ≤ x then
        (harqScale P σ ρ δ k)⁻¹ *
          Real.exp (-(x + P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T) / harqScale P σ ρ δ k) *
          (Complex.regularizedHGFun 0 {1}
            (((harqCorrSq ρ δ k * T * x /
              ((1 - harqCorrSq ρ δ k) * harqScale P σ ρ δ k) : ℝ) : ℂ))).re
      else 0 := by
  rfl

/-- Evaluation of `harqConditionalSNRPDF` on the nonnegative half-line `0 ≤ x`. -/
theorem harqConditionalSNRPDF_of_nonneg {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K)
    (T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    harqConditionalSNRPDF P σ ρ δ k T x =
      (harqScale P σ ρ δ k)⁻¹ *
        Real.exp (-(x + P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T) / harqScale P σ ρ δ k) *
        (Complex.regularizedHGFun 0 {1}
          (((harqCorrSq ρ δ k * T * x /
            ((1 - harqCorrSq ρ δ k) * harqScale P σ ρ δ k) : ℝ) : ℂ))).re := by
  rw [harqConditionalSNRPDF_def, ite_eq_left hx]

/-- `harqConditionalSNRPDF` vanishes for `x < 0`. -/
@[simp]
theorem harqConditionalSNRPDF_of_neg {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K)
    (T : ℝ) {x : ℝ} (hx : x < 0) :
    harqConditionalSNRPDF P σ ρ δ k T x = 0 := by
  rw [harqConditionalSNRPDF_def, ite_eq_right (not_le.mpr hx)]

/-- Series expansion of the conditional SNR PDF `harqConditionalSNRPDF` as a Poisson mixture of
Gamma densities of shape `1 + l` and rate `Ω_k⁻¹`. This identity underpins the conditional Mellin
transform expansion in Section III. -/
theorem harqConditionalSNRPDF_eq_poisson_gamma_tsum {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (T : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    harqConditionalSNRPDF P σ ρ δ k T x =
      ∑' l : ℕ,
        Real.exp (-(harqWeightRatio ρ δ k * T)) * (harqWeightRatio ρ δ k * T) ^ l /
          (l.factorial : ℝ) *
        gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x := by
  rw [harqConditionalSNRPDF_of_nonneg P σ ρ δ k T hx]
  have hΩ : 0 < harqScale P σ ρ δ k := harqScale_pos hP hσ hρ hδ
  have h1sub : 0 < 1 - harqCorrSq ρ δ k := one_sub_harqCorrSq_pos hρ hδ k
  have hPσ : P k * (σ k) ^ 2 ≠ 0 := mul_ne_zero hP.ne' (sq_pos_of_ne_zero hσ).ne'
  set y : ℝ := harqCorrSq ρ δ k * T * x / ((1 - harqCorrSq ρ δ k) * harqScale P σ ρ δ k)
  have hser := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 1 y).tsum_eq.symm
  simp only [Complex.ofReal_one] at hser
  rw [hser, ← tsum_mul_left]
  congr 1
  ext l
  have hGamma : Real.Gamma (1 + (l : ℝ)) = (l.factorial : ℝ) := by
    rw [add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial]
  rw [hGamma]
  have hshape : (1 : ℝ) + (l : ℝ) = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
  have hgamma := TauCeti.Probability.gammaPDFReal_nat_eq (k := l + 1) (by omega)
    (r := (harqScale P σ ρ δ k)⁻¹) hx
  rw [hshape, hgamma]
  simp only [Nat.add_sub_cancel]
  have hexp_split :
      Real.exp (-(x + P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T) / harqScale P σ ρ δ k) =
        Real.exp (-(harqWeightRatio ρ δ k * T)) *
          Real.exp (-((harqScale P σ ρ δ k)⁻¹ * x)) := by
    rw [← Real.exp_add]
    congr 1
    rw [harqWeightRatio_def, harqScale_def]
    field_simp [hPσ, h1sub.ne']
    ring
  have hy_eq : y = harqWeightRatio ρ δ k * T * (harqScale P σ ρ δ k)⁻¹ * x := by
    dsimp [y]
    rw [harqWeightRatio_def]
    field_simp [hΩ.ne', h1sub.ne']
  rw [hexp_split, hy_eq, pow_succ]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hΩ.ne', hfac]
  ring

/-- The negative-multinomial success weight
`p₀ = (1 + ∑ k, ρ^{2(k + δ)} / (1 - ρ^{2(k + δ)}))⁻¹`. -/
def harqSuccessWeight (K : ℕ) (ρ : ℝ) (δ : ℕ) : ℝ :=
  (1 + ∑ k : Fin K, harqWeightRatio ρ δ k)⁻¹

/-- Unfolds `harqSuccessWeight`. -/
theorem harqSuccessWeight_def (K : ℕ) (ρ : ℝ) (δ : ℕ) :
    harqSuccessWeight K ρ δ = (1 + ∑ k : Fin K, harqWeightRatio ρ δ k)⁻¹ := by
  rfl

/-- The negative-multinomial category weight `w_k = harqWeightRatio ρ δ k * harqSuccessWeight K ρ δ`
for round `k : Fin K`. -/
def harqCatWeight {K : ℕ} (ρ : ℝ) (δ : ℕ) (k : Fin K) : ℝ :=
  harqWeightRatio ρ δ k * harqSuccessWeight K ρ δ

/-- Unfolds `harqCatWeight`. -/
theorem harqCatWeight_def {K : ℕ} (ρ : ℝ) (δ : ℕ) (k : Fin K) :
    harqCatWeight ρ δ k = harqWeightRatio ρ δ k * harqSuccessWeight K ρ δ := by
  rfl

/-- The `ℝ≥0`-valued category weight vector for the negative-multinomial distribution. -/
def harqCatWeightNNReal {K : ℕ} (ρ : ℝ) (δ : ℕ) (k : Fin K) : ℝ≥0 :=
  Real.toNNReal (harqCatWeight ρ δ k)

/-- Unfolds `harqCatWeightNNReal`. -/
theorem harqCatWeightNNReal_def {K : ℕ} (ρ : ℝ) (δ : ℕ) (k : Fin K) :
    harqCatWeightNNReal ρ δ k = Real.toNNReal (harqCatWeight ρ δ k) := by
  rfl

/-- The negative-multinomial mixture weight `W_l` for multi-index `l : Fin K → ℕ`. -/
def harqWeight {K : ℕ} (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) : ℝ :=
  harqSuccessWeight K ρ δ * ((∑ k : Fin K, l k).factorial : ℝ) *
    ∏ k : Fin K, (harqCatWeight ρ δ k ^ l k / ((l k).factorial : ℝ))

/-- Unfolds `harqWeight`. -/
theorem harqWeight_def {K : ℕ} (ρ : ℝ) (δ : ℕ) (l : Fin K → ℕ) :
    harqWeight ρ δ l =
      harqSuccessWeight K ρ δ * ((∑ k : Fin K, l k).factorial : ℝ) *
        ∏ k : Fin K, (harqCatWeight ρ δ k ^ l k / ((l k).factorial : ℝ)) := by
  rfl

/-- For `|ρ| < 1` and `1 ≤ δ`, the success weight `harqSuccessWeight K ρ δ` is strictly positive.
-/
theorem harqSuccessWeight_pos (K : ℕ) {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    0 < harqSuccessWeight K ρ δ := by
  rw [harqSuccessWeight_def, inv_pos]
  have hsum : 0 ≤ ∑ k : Fin K, harqWeightRatio ρ δ k :=
    Finset.sum_nonneg fun k _ ↦ harqWeightRatio_nonneg hρ hδ k
  linarith

/-- For `|ρ| < 1` and `1 ≤ δ`, each category weight `harqCatWeight ρ δ k` is nonnegative. -/
theorem harqCatWeight_nonneg {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (k : Fin K) :
    0 ≤ harqCatWeight ρ δ k := by
  rw [harqCatWeight_def]
  exact mul_nonneg (harqWeightRatio_nonneg hρ hδ k) (harqSuccessWeight_pos K hρ hδ).le

/-- Coercion of `harqCatWeightNNReal` back to `ℝ` recovers `harqCatWeight` when `|ρ| < 1` and
`1 ≤ δ`. -/
@[simp]
theorem harqCatWeightNNReal_coe {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (k : Fin K) :
    (harqCatWeightNNReal ρ δ k : ℝ) = harqCatWeight ρ δ k :=
  Real.coe_toNNReal _ (harqCatWeight_nonneg hρ hδ k)

/-- For `|ρ| < 1` and `1 ≤ δ`, every mixture weight `harqWeight ρ δ l` is nonnegative. -/
theorem harqWeight_nonneg {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (l : Fin K → ℕ) :
    0 ≤ harqWeight ρ δ l := by
  rw [harqWeight_def]
  refine mul_nonneg (mul_nonneg (harqSuccessWeight_pos K hρ hδ).le (Nat.cast_nonneg _)) ?_
  refine Finset.prod_nonneg fun k _ ↦ ?_
  exact div_nonneg (pow_nonneg (harqCatWeight_nonneg hρ hδ k) _) (Nat.cast_nonneg _)

/-- At the zero multi-index `l = 0`, the negative-multinomial mixture weight `W_0` equals
`harqSuccessWeight K ρ δ`. -/
@[simp]
theorem harqWeight_zero {K : ℕ} (ρ : ℝ) (δ : ℕ) :
    harqWeight ρ δ (0 : Fin K → ℕ) = harqSuccessWeight K ρ δ := by
  simp [harqWeight_def]

/-- For `|ρ| < 1` and `1 ≤ δ`, the leading mixture weight `harqWeight ρ δ 0` is strictly positive.
-/
theorem harqWeight_zero_pos {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    0 < harqWeight ρ δ (0 : Fin K → ℕ) := by
  rw [harqWeight_zero]
  exact harqSuccessWeight_pos K hρ hδ

/-- The success weight and the `K` category weights sum to `1`. -/
theorem harqSuccessWeight_add_sum_harqCatWeight {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    harqSuccessWeight K ρ δ + ∑ k : Fin K, harqCatWeight ρ δ k = 1 := by
  simp only [harqCatWeight_def, ← Finset.sum_mul]
  have hpos : 0 < 1 + ∑ k : Fin K, harqWeightRatio ρ δ k := by
    have hsum : 0 ≤ ∑ k : Fin K, harqWeightRatio ρ δ k :=
      Finset.sum_nonneg fun k _ ↦ harqWeightRatio_nonneg hρ hδ k
    linarith
  rw [harqSuccessWeight_def]
  have : (1 + ∑ k : Fin K, harqWeightRatio ρ δ k)⁻¹ +
      (∑ k : Fin K, harqWeightRatio ρ δ k) * (1 + ∑ k : Fin K, harqWeightRatio ρ δ k)⁻¹ =
      (1 + ∑ k : Fin K, harqWeightRatio ρ δ k) * (1 + ∑ k : Fin K, harqWeightRatio ρ δ k)⁻¹ := by
    ring
  rw [this, mul_inv_cancel₀ hpos.ne']

/-- `harqWeight ρ δ l` coincides with `TauCeti.Probability.negativeMultinomialWeightReal` at shape
`r = 1`, success weight `harqSuccessWeight K ρ δ`, and category weights
`harqCatWeightNNReal ρ δ`. -/
theorem harqWeight_eq_negativeMultinomialWeightReal {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (l : Fin K → ℕ) :
    harqWeight ρ δ l =
      TauCeti.Probability.negativeMultinomialWeightReal 1
        (harqSuccessWeight K ρ δ) (harqCatWeightNNReal ρ δ) l := by
  rw [TauCeti.Probability.negativeMultinomialWeightReal_of_ne_zero one_ne_zero, harqWeight_def]
  have hsum : (1 : ℝ) + ∑ i : Fin K, (l i : ℝ) = ((∑ i : Fin K, l i : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [hsum, Real.Gamma_nat_eq_factorial, Real.Gamma_one, one_mul, Real.rpow_one]
  simp only [harqCatWeightNNReal_coe hρ hδ, Finset.prod_div_distrib]
  ring

/-- The negative-multinomial probability measure on multi-indices `Fin K → ℕ` governing the mixture
weights `W_l`. -/
def harqNegativeMultinomialMeasure (K : ℕ) (ρ : ℝ) (δ : ℕ) : Measure (Fin K → ℕ) :=
  TauCeti.Probability.negativeMultinomialMeasure 1
    (harqSuccessWeight K ρ δ) (harqCatWeightNNReal ρ δ)

/-- Unfolds `harqNegativeMultinomialMeasure`. -/
theorem harqNegativeMultinomialMeasure_def (K : ℕ) (ρ : ℝ) (δ : ℕ) :
    harqNegativeMultinomialMeasure K ρ δ =
      TauCeti.Probability.negativeMultinomialMeasure 1
        (harqSuccessWeight K ρ δ) (harqCatWeightNNReal ρ δ) := by
  rfl

/-- For `|ρ| < 1` and `1 ≤ δ`, `harqNegativeMultinomialMeasure K ρ δ` is a probability measure. -/
theorem isProbabilityMeasure_harqNegativeMultinomialMeasure {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    IsProbabilityMeasure (harqNegativeMultinomialMeasure K ρ δ) := by
  rw [harqNegativeMultinomialMeasure_def]
  refine TauCeti.Probability.isProbabilityMeasure_negativeMultinomialMeasure zero_le_one
    (harqSuccessWeight_pos K hρ hδ) ?_
  simp only [harqCatWeightNNReal_coe hρ hδ]
  exact harqSuccessWeight_add_sum_harqCatWeight hρ hδ

private theorem tsum_harqNegativeMultinomialMeasure_singleton {K : ℕ} {ρ : ℝ} {δ : ℕ}
    (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    (∑' l : Fin K → ℕ, harqNegativeMultinomialMeasure K ρ δ {l}) = 1 := by
  have := isProbabilityMeasure_harqNegativeMultinomialMeasure (K := K) hρ hδ
  calc (∑' l : Fin K → ℕ, harqNegativeMultinomialMeasure K ρ δ {l})
      = (Measure.sum fun l : Fin K → ℕ ↦
          harqNegativeMultinomialMeasure K ρ δ {l} • Measure.dirac l) Set.univ := by
        rw [Measure.sum_apply _ MeasurableSet.univ]
        simp
    _ = harqNegativeMultinomialMeasure K ρ δ Set.univ := by
        rw [Measure.sum_smul_dirac]
    _ = 1 := measure_univ

/-- For `|ρ| < 1` and `1 ≤ δ`, the negative-multinomial mixture weights `harqWeight ρ δ` are
summable over `Fin K → ℕ`. -/
theorem summable_harqWeight {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    Summable (harqWeight ρ δ : (Fin K → ℕ) → ℝ) := by
  have hnorm : harqSuccessWeight K ρ δ + ∑ k : Fin K, (harqCatWeightNNReal ρ δ k : ℝ) = 1 := by
    simp only [harqCatWeightNNReal_coe hρ hδ]
    exact harqSuccessWeight_add_sum_harqCatWeight hρ hδ
  have heq : (harqWeight ρ δ : (Fin K → ℕ) → ℝ) =
      fun l ↦ (harqNegativeMultinomialMeasure K ρ δ {l}).toReal := by
    ext l
    rw [harqWeight_eq_negativeMultinomialWeightReal hρ hδ l,
      ← TauCeti.Probability.negativeMultinomialMeasure_real_singleton zero_le_one
        (harqSuccessWeight_pos K hρ hδ) hnorm l,
      harqNegativeMultinomialMeasure_def, measureReal_def]
  rw [heq]
  refine ENNReal.summable_toReal ?_
  rw [tsum_harqNegativeMultinomialMeasure_singleton hρ hδ]
  exact ENNReal.one_ne_top

/-- For `|ρ| < 1` and `1 ≤ δ`, the negative-multinomial mixture weights sum to `1`:
`∑' l : Fin K → ℕ, harqWeight ρ δ l = 1`. -/
theorem tsum_harqWeight {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    (∑' l : Fin K → ℕ, harqWeight ρ δ l) = 1 := by
  have := isProbabilityMeasure_harqNegativeMultinomialMeasure (K := K) hρ hδ
  have hnorm : harqSuccessWeight K ρ δ + ∑ k : Fin K, (harqCatWeightNNReal ρ δ k : ℝ) = 1 := by
    simp only [harqCatWeightNNReal_coe hρ hδ]
    exact harqSuccessWeight_add_sum_harqCatWeight hρ hδ
  have heq : (harqWeight ρ δ : (Fin K → ℕ) → ℝ) =
      fun l ↦ (harqNegativeMultinomialMeasure K ρ δ {l}).toReal := by
    ext l
    rw [harqWeight_eq_negativeMultinomialWeightReal hρ hδ l,
      ← TauCeti.Probability.negativeMultinomialMeasure_real_singleton zero_le_one
        (harqSuccessWeight_pos K hρ hδ) hnorm l,
      harqNegativeMultinomialMeasure_def, measureReal_def]
  rw [heq, ← ENNReal.tsum_toReal_eq (fun l ↦ measure_ne_top _ _),
    tsum_harqNegativeMultinomialMeasure_singleton hρ hδ, ENNReal.toReal_one]

/-- The product measure on `Fin K → ℝ` of `K` independent Gamma random variables
`R_{l, k} ~ Gamma(1 + l_k, Ω_k⁻¹)`. -/
def harqGammaProdMeasure {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) : Measure (Fin K → ℝ) :=
  Measure.pi (fun k ↦ gammaMeasure (1 + (l k : ℝ)) (Ω k)⁻¹)

/-- Unfolds `harqGammaProdMeasure`. -/
theorem harqGammaProdMeasure_def {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) :
    harqGammaProdMeasure Ω l = Measure.pi (fun k ↦ gammaMeasure (1 + (l k : ℝ)) (Ω k)⁻¹) := by
  rfl

/-- When all scale parameters `Ω k` are positive, `harqGammaProdMeasure Ω l` is a probability
measure. -/
theorem isProbabilityMeasure_harqGammaProdMeasure {K : ℕ} {Ω : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k)
    (l : Fin K → ℕ) :
    IsProbabilityMeasure (harqGammaProdMeasure Ω l) := by
  rw [harqGammaProdMeasure_def]
  have : ∀ k : Fin K, IsProbabilityMeasure (gammaMeasure (1 + (l k : ℝ)) (Ω k)⁻¹) := fun k ↦
    isProbabilityMeasure_gammaMeasure (by positivity) (inv_pos.mpr (hΩ k))
  infer_instance

/-- The cumulative distribution function `F_{A_l}(x) = Pr(∏ k, (1 + R_{l, k}) ≤ x)` of the product
of `K` independent shifted-Gamma random variables with shapes `1 + l k` and scales `Ω k`. -/
def harqShiftedGammaProdCDF {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) (x : ℝ) : ℝ :=
  (harqGammaProdMeasure Ω l).real {r : Fin K → ℝ | harqProductGain r ≤ x}

/-- Unfolds `harqShiftedGammaProdCDF`. -/
theorem harqShiftedGammaProdCDF_def {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) (x : ℝ) :
    harqShiftedGammaProdCDF Ω l x =
      (harqGammaProdMeasure Ω l).real {r : Fin K → ℝ | harqProductGain r ≤ x} := by
  rfl

/-- `harqShiftedGammaProdCDF` is always nonnegative. -/
theorem harqShiftedGammaProdCDF_nonneg {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) (x : ℝ) :
    0 ≤ harqShiftedGammaProdCDF Ω l x :=
  measureReal_nonneg

/-- For positive scales `∀ k, 0 < Ω k`, `harqShiftedGammaProdCDF Ω l x ≤ 1`. -/
theorem harqShiftedGammaProdCDF_le_one {K : ℕ} {Ω : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k)
    (l : Fin K → ℕ) (x : ℝ) :
    harqShiftedGammaProdCDF Ω l x ≤ 1 := by
  have := isProbabilityMeasure_harqGammaProdMeasure hΩ l
  rw [harqShiftedGammaProdCDF_def]
  exact measureReal_le_one

/-- Since `R_{l, k} > 0` almost surely under `harqGammaProdMeasure`, the shifted product
`∏ k, (1 + R_{l, k})` is at least `1` almost surely, so `harqShiftedGammaProdCDF Ω l x = 0` for
`x < 1`. -/
theorem harqShiftedGammaProdCDF_of_lt_one {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) {x : ℝ}
    (hx : x < 1) :
    harqShiftedGammaProdCDF Ω l x = 0 := by
  rw [harqShiftedGammaProdCDF_def, measureReal_def]
  suffices h : harqGammaProdMeasure Ω l {r : Fin K → ℝ | harqProductGain r ≤ x} = 0 by
    simp [h]
  rw [harqGammaProdMeasure_def, measure_eq_zero_iff_ae_notMem]
  filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure (fun k ↦ 1 + (l k : ℝ))
    (fun k ↦ (Ω k)⁻¹)] with r hr
  simp only [not_le]
  exact hx.trans_le (one_le_harqProductGain fun k ↦ (hr k).le)

/-- Representation of `harqShiftedGammaProdCDF` as a Lebesgue integral of the product Gamma density
over the positive-orthant sublevel set `{r | (∀ k, 0 < r k) ∧ ∏ k, (1 + r k) ≤ x}`. -/
theorem harqShiftedGammaProdCDF_eq_setIntegral {K : ℕ} {Ω : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k)
    (l : Fin K → ℕ) (x : ℝ) :
    harqShiftedGammaProdCDF Ω l x =
      ∫ r in {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x},
        ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (Ω k)⁻¹ (r k) := by
  have := isProbabilityMeasure_harqGammaProdMeasure hΩ l
  set S : Set (Fin K → ℝ) := {r : Fin K → ℝ | harqProductGain r ≤ x}
  set S_pos : Set (Fin K → ℝ) := {r : Fin K → ℝ | (∀ k, 0 < r k) ∧ harqProductGain r ≤ x}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_harqProductGain measurable_const
  have hpos_meas : MeasurableSet {r : Fin K → ℝ | ∀ k, 0 < r k} := by
    have : {r : Fin K → ℝ | ∀ k, 0 < r k} = ⋂ k : Fin K, (fun r : Fin K → ℝ ↦ r k) ⁻¹' Ioi 0 := by
      ext r; simp
    rw [this]
    exact MeasurableSet.iInter fun k ↦ measurableSet_Ioi.preimage (measurable_pi_apply k)
  have hS_pos_meas : MeasurableSet S_pos := hpos_meas.inter hS_meas
  have hae : (harqGammaProdMeasure Ω l).real S = (harqGammaProdMeasure Ω l).real S_pos := by
    rw [measureReal_def, measureReal_def]
    congr 1
    apply measure_congr
    filter_upwards [TauCeti.Probability.ae_pos_pi_gammaMeasure (fun k ↦ 1 + (l k : ℝ))
      (fun k ↦ (Ω k)⁻¹)] with r hr
    exact ⟨fun h ↦ ⟨hr, h⟩, fun h ↦ h.2⟩
  rw [harqShiftedGammaProdCDF_def, hae]
  have hdens : harqGammaProdMeasure Ω l =
      (volume : Measure (Fin K → ℝ)).withDensity
        (fun r ↦ ENNReal.ofReal (∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (Ω k)⁻¹ (r k))) := by
    rw [harqGammaProdMeasure_def, TauCeti.Probability.pi_gammaMeasure_eq_withDensity]
    congr 1
    ext r
    exact (ENNReal.ofReal_prod_of_nonneg fun k _ ↦
      gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ k)) (r k)).symm
  have hρ_meas : AEMeasurable
      (fun r : Fin K → ℝ ↦ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (Ω k)⁻¹ (r k)) volume := by
    refine (Finset.measurable_prod Finset.univ fun k _ ↦ ?_).aemeasurable
    exact (measurable_gammaPDFReal (1 + (l k : ℝ)) (Ω k)⁻¹).comp (measurable_pi_apply k)
  have hρ_nn : ∀ r : Fin K → ℝ,
      0 ≤ ∏ k : Fin K, gammaPDFReal (1 + (l k : ℝ)) (Ω k)⁻¹ (r k) := fun r ↦
    Finset.prod_nonneg fun k _ ↦ gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ k)) (r k)
  rw [hdens]
  exact TauCeti.Probability.measureReal_withDensity_ofReal (ae_of_all _ hρ_nn) hS_pos_meas
    (hρ_meas.mono_measure Measure.restrict_le_self)

/-- The negative-multinomial mixture series of shifted-Gamma product CDFs is summable for all
`x` whenever `0 < P k`, `σ k ≠ 0`, `|ρ| < 1`, and `1 ≤ δ`. -/
theorem summable_harqWeight_mul_harqShiftedGammaProdCDF {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (x : ℝ) :
    Summable (fun l : Fin K → ℕ ↦
      harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x) := by
  have hΩ : ∀ k, 0 < harqScale P σ ρ δ k := fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  refine Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (harqWeight_nonneg hρ hδ l) (harqShiftedGammaProdCDF_nonneg _ l x))
    (fun l ↦ ?_) (summable_harqWeight hρ hδ)
  calc harqWeight ρ δ l * harqShiftedGammaProdCDF (harqScale P σ ρ δ) l x
      ≤ harqWeight ρ δ l * 1 :=
        mul_le_mul_of_nonneg_left (harqShiftedGammaProdCDF_le_one hΩ l x)
          (harqWeight_nonneg hρ hδ l)
    _ = harqWeight ρ δ l := mul_one _

/-! ### Section IV: High-SNR Power Scaling and Asymptotic Outage Definitions -/

/-- Per-round transmit power vector `(P_1, …, P_K) = γ θ` under high-SNR scaling parameter `γ` and
power allocation vector `θ : Fin K → ℝ`. -/
def harqScaledPower {K : ℕ} (γ : ℝ) (θ : Fin K → ℝ) (k : Fin K) : ℝ :=
  γ * θ k

/-- Unfolds `harqScaledPower`. -/
theorem harqScaledPower_def {K : ℕ} (γ : ℝ) (θ : Fin K → ℝ) :
    harqScaledPower γ θ = fun k ↦ γ * θ k := by
  rfl

/-- Coordinatewise evaluation of `harqScaledPower`. -/
@[simp]
theorem harqScaledPower_apply {K : ℕ} (γ : ℝ) (θ : Fin K → ℝ) (k : Fin K) :
    harqScaledPower γ θ k = γ * θ k := by
  rfl

/-- The normalized per-round scale parameter `ζ_k = θ_k σ_k² (1 - ρ^{2(k + δ)})` in HARQ round
`k : Fin K`. -/
def harqNormScale {K : ℕ} (θ σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K) : ℝ :=
  θ k * (σ k) ^ 2 * (1 - harqCorrSq ρ δ k)

/-- Unfolds `harqNormScale`. -/
theorem harqNormScale_def {K : ℕ} (θ σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K) :
    harqNormScale θ σ ρ δ k = θ k * (σ k) ^ 2 * (1 - harqCorrSq ρ δ k) := by
  rfl

/-- For `0 < θ k`, `σ k ≠ 0`, `|ρ| < 1`, and `1 ≤ δ`, the normalized scale parameter `harqNormScale`
is strictly positive. -/
theorem harqNormScale_pos {K : ℕ} {θ σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ} {k : Fin K}
    (hθ : 0 < θ k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    0 < harqNormScale θ σ ρ δ k :=
  harqScale_pos hθ hσ hρ hδ

/-- Under linear power scaling `P = harqScaledPower γ θ`, the conditional scale parameter satisfies
`Ω_k = γ ζ_k`. -/
theorem harqScale_harqScaledPower {K : ℕ} (γ : ℝ) (θ σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (k : Fin K) :
    harqScale (harqScaledPower γ θ) σ ρ δ k = γ * harqNormScale θ σ ρ δ k := by
  rw [harqScale_def, harqScaledPower_apply, harqNormScale_def]
  ring

/-- The high-SNR decay exponent `d_{A_l} = K + ∑ k, l_k` of the `l`-th shifted-Gamma product CDF
component `F_{A_l}(x)`. -/
def harqComponentOrder {K : ℕ} (l : Fin K → ℕ) : ℕ :=
  K + ∑ k : Fin K, l k

/-- Unfolds `harqComponentOrder`. -/
theorem harqComponentOrder_def {K : ℕ} (l : Fin K → ℕ) :
    harqComponentOrder l = K + ∑ k : Fin K, l k := by
  rfl

/-- At the zero multi-index `l = 0`, the component decay exponent equals `K`. -/
@[simp]
theorem harqComponentOrder_zero {K : ℕ} :
    harqComponentOrder (0 : Fin K → ℕ) = K := by
  simp [harqComponentOrder_def]

/-- The time-correlation loss factor
`ℓ(ρ, K) = (1 + ∑ k, ρ^{2(k + δ)} / (1 - ρ^{2(k + δ)})) * ∏ k, (1 - ρ^{2(k + δ)})`. -/
def harqCorrLossFactor (K : ℕ) (ρ : ℝ) (δ : ℕ) : ℝ :=
  (1 + ∑ k : Fin K, harqWeightRatio ρ δ k) * ∏ k : Fin K, (1 - harqCorrSq ρ δ k)

/-- Unfolds `harqCorrLossFactor`. -/
theorem harqCorrLossFactor_def (K : ℕ) (ρ : ℝ) (δ : ℕ) :
    harqCorrLossFactor K ρ δ =
      (1 + ∑ k : Fin K, harqWeightRatio ρ δ k) * ∏ k : Fin K, (1 - harqCorrSq ρ δ k) := by
  rfl

/-- For `|ρ| < 1` and `1 ≤ δ`, the time-correlation loss factor `harqCorrLossFactor K ρ δ` is
strictly positive. -/
theorem harqCorrLossFactor_pos (K : ℕ) {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ) :
    0 < harqCorrLossFactor K ρ δ := by
  rw [harqCorrLossFactor_def]
  have h1 : 0 < 1 + ∑ k : Fin K, harqWeightRatio ρ δ k := by
    have hsum : 0 ≤ ∑ k : Fin K, harqWeightRatio ρ δ k :=
      Finset.sum_nonneg fun k _ ↦ harqWeightRatio_nonneg hρ hδ k
    linarith
  have h2 : 0 < ∏ k : Fin K, (1 - harqCorrSq ρ δ k) :=
    Finset.prod_pos fun k _ ↦ one_sub_harqCorrSq_pos hρ hδ k
  exact mul_pos h1 h2

/-- The rate factor function
`𝒢_K(x) = (-1)^K + x ∑_{k=0}^{K-1} (-1)^k (ln x)^{K - 1 - k} / (K - 1 - k)!`
governing the impact of the target rate threshold `x = 2 ^ R` on the asymptotic outage probability.
-/
def harqRatePolynomial (K : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ K +
    x * ∑ k ∈ Finset.range K,
      (-1 : ℝ) ^ k * (Real.log x) ^ (K - 1 - k) / ((K - 1 - k).factorial : ℝ)

/-- Unfolds `harqRatePolynomial`. -/
theorem harqRatePolynomial_def (K : ℕ) (x : ℝ) :
    harqRatePolynomial K x =
      (-1 : ℝ) ^ K +
        x * ∑ k ∈ Finset.range K,
          (-1 : ℝ) ^ k * (Real.log x) ^ (K - 1 - k) / ((K - 1 - k).factorial : ℝ) := by
  rfl

/-- The product `P_Π = ∏ k, P_k` of transmit powers across all `K` HARQ-IR rounds. -/
def harqPowerProduct {K : ℕ} (P : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, P k

/-- Unfolds `harqPowerProduct`. -/
theorem harqPowerProduct_def {K : ℕ} (P : Fin K → ℝ) :
    harqPowerProduct P = ∏ k : Fin K, P k := by
  rfl

/-- For positive per-round transmit powers `∀ k, 0 < P k`, `harqPowerProduct P` is strictly
positive. -/
theorem harqPowerProduct_pos {K : ℕ} {P : Fin K → ℝ} (hP : ∀ k, 0 < P k) :
    0 < harqPowerProduct P := by
  rw [harqPowerProduct_def]
  exact Finset.prod_pos fun k _ ↦ hP k

/-- Under linear power scaling `P = harqScaledPower γ θ`, the power product factors as
`P_Π = γ ^ K * ∏ k, θ_k`. -/
theorem harqPowerProduct_harqScaledPower {K : ℕ} (γ : ℝ) (θ : Fin K → ℝ) :
    harqPowerProduct (harqScaledPower γ θ) = γ ^ K * harqPowerProduct θ := by
  simp [harqPowerProduct_def, harqScaledPower_apply, Finset.prod_mul_distrib]

/-- The decoupled asymptotic outage probability
`p_{out_asy, K} = 𝒢_K(2 ^ R) * (ℓ(ρ, K))⁻¹ * (P_Π * ∏ k, σ_k²)⁻¹`. -/
def harqAsymptoticOutageProb {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) : ℝ :=
  harqRatePolynomial K ((2 : ℝ) ^ R) * (harqCorrLossFactor K ρ δ)⁻¹ *
    (harqPowerProduct P * ∏ k : Fin K, (σ k) ^ 2)⁻¹

/-- Unfolds `harqAsymptoticOutageProb`. -/
theorem harqAsymptoticOutageProb_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (R : ℝ) :
    harqAsymptoticOutageProb P σ ρ δ R =
      harqRatePolynomial K ((2 : ℝ) ^ R) * (harqCorrLossFactor K ρ δ)⁻¹ *
        (harqPowerProduct P * ∏ k : Fin K, (σ k) ^ 2)⁻¹ := by
  rfl

end Papers.arxiv_2209_12975
