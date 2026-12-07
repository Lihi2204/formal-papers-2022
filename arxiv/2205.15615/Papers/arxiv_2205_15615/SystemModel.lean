module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Xianxin Song, Yuan Fang, Ling
   Qiu, Jie Xu, "Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC",
   arXiv:2205.15615 (v2), https://arxiv.org/abs/2205.15615. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Order.WithBot
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Topology.Algebra.Monoid
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# System Model for Multi-Antenna Multicast ISAC

This module formalizes the system model of a multi-antenna multicast integrated sensing and
communication (ISAC) channel under standard Lean axioms, where a base station equipped with `nt`
transmit antennas and `nr` receive antennas broadcasts common messages to `numUsers`
single-antenna communication users (CUs) and simultaneously estimates an extended target response
matrix over `radarSamples` radar symbols.

## Main declarations

* `MulticastISACChannel`, `MulticastISACChannel.IsWellPosed`: channel parameters and standing
  positivity/dimension conditions.
* `MulticastISACChannel.powerTrace`, `MulticastISACChannel.channelQuad`,
  `MulticastISACChannel.snr`, `cov_properComplexGaussianMeasure`,
  `MulticastISACChannel.expected_power_eq_powerTrace`,
  `MulticastISACChannel.expected_signalPower_eq_channelQuad`,
  `MulticastISACChannel.expected_noisePower_eq_sigmaSq`,
  `MulticastISACChannel.snr_eq_expected_signal_div_expected_noise`: transmit power trace, per-user
  channel quadratic forms, circularly symmetric complex Gaussian (CSCG) moment bridges via
  `TauCeti.Probability.properComplexGaussianMeasure`, and received SNR as the ratio of expected
  signal power to expected noise power.
* `MulticastISACChannel.rate`, `MulticastISACChannel.rate_nonneg`,
  `MulticastISACChannel.rate_mono`, `MulticastISACChannel.rate_eq_logb_one_add_inf'`,
  `MulticastISACChannel.continuousOn_rate`, `MulticastISACChannel.continuous_rate`,
  `MulticastISACChannel.rate_le_bound`: multicast achievable rate, monotonicity, continuity on the
  positive semidefinite cone, and power-budget upper bound.
* `targetResponseMatrix`, `vec_receivedRadar_eq_kronecker_mulVec`,
  `map_vec_receivedRadar_properComplexGaussian`, `kronecker_linear_model_normal_inv`,
  `MulticastISACChannel.crbMatrix`, `MulticastISACChannel.kronecker_linear_model_eq_crbMatrix`,
  `MulticastISACChannel.linear_unbiased_cov_sub_crbMatrix_posSemidef`,
  `MulticastISACChannel.crbReal`, `MulticastISACChannel.crb`,
  `MulticastISACChannel.trace_crbMatrix_eq_crbReal`, `MulticastISACChannel.crbReal_pos`: extended
  target response matrix, vectorized `Matrix.vec` Kronecker linear observation model and CSCG law,
  normal-equation inverse identity, sample-coherence CRB matrix reduction, linear unbiased
  estimator covariance lower bound, scalar trace CRB, and `WithTop ℝ` extension.
* `simChannel3`, `simChannel3_isWellPosed`, `simChannel3_crbReal_isotropic`,
  `simChannel3_crb_isotropic`, `simChannel3_powerTrace_isotropic`,
  `simChannel3_isotropic_posDef`, `errata_eq3_snr_quotient_lintegral_top`: concrete 4-antenna,
  3-user simulation channel, isotropic CRB verification, and divergence of the literal
  expectation-of-quotient formula in Equation `(3)`.

## Source correspondence

Corresponds to Section II (System Model) of Zixiang Ren, Xianxin Song, Yuan Fang, Ling Qiu, and
Jie Xu, *Fundamental CRB-Rate Tradeoff in Multi-antenna Multicast Channel with ISAC*
(`arXiv:2205.15615v2`):
* Transmit signal law `\boldsymbol{x}(n) \sim \mathcal{CN}(\boldsymbol{0}, \boldsymbol{S}_x)` and
  power constraint: `cov_properComplexGaussianMeasure`,
  `MulticastISACChannel.expected_power_eq_powerTrace`, and `MulticastISACChannel.powerTrace`.
* Multicast received signal, received SNR, and achievable rate:
  `MulticastISACChannel.channelQuad`, `MulticastISACChannel.expected_signalPower_eq_channelQuad`,
  `MulticastISACChannel.snr_eq_expected_signal_div_expected_noise`, `MulticastISACChannel.snr`,
  and `MulticastISACChannel.rate`.
* Extended target response matrix, sample coherence, radar observation model, vectorized complex
  linear model, and Cramér--Rao bound: `targetResponseMatrix`,
  `vec_receivedRadar_eq_kronecker_mulVec`,
  `map_vec_receivedRadar_properComplexGaussian`, `kronecker_linear_model_normal_inv`,
  `MulticastISACChannel.crbMatrix`, `MulticastISACChannel.kronecker_linear_model_eq_crbMatrix`,
  `MulticastISACChannel.linear_unbiased_cov_sub_crbMatrix_posSemidef`,
  `MulticastISACChannel.crbReal`, and `MulticastISACChannel.crb`.
* Simulation setup with four transmit/receive antennas and three users: `simChannel3`.

## Formalization Notes

* **Section II, Equation `(3)` expectation of quotient vs. ratio of
  expectations**: Equation `(3)` writes
  `\gamma_k = \mathbb{E}(|\boldsymbol{h}_k^H \boldsymbol{x}(n)|^2 / |z_k(n)|^2) =
  \boldsymbol{h}_k^H \boldsymbol{S}_x \boldsymbol{h}_k / \sigma^2`. For independent CSCG signal
  `\boldsymbol{x}(n) \sim \mathcal{CN}(\boldsymbol{0}, \boldsymbol{S}_x)` and noise
  `z_k(n) \sim \mathcal{CN}(0, \sigma^2)` with `\sigma^2 > 0`, `|z_k(n)|^2` follows an exponential
  law, so `1 / |z_k(n)|^2` is not integrable and the literal expectation of the quotient diverges
  (`errata_eq3_snr_quotient_lintegral_top`). The expression
  `\boldsymbol{h}_k^H \boldsymbol{S}_x \boldsymbol{h}_k / \sigma^2` used throughout the paper is
  the ratio of expectations `\mathbb{E}[|\boldsymbol{h}_k^H \boldsymbol{x}(n)|^2] /
  \mathbb{E}[|z_k(n)|^2]` (`MulticastISACChannel.snr_eq_expected_signal_div_expected_noise`).
-/

@[expose] public section

namespace Papers.arxiv_2205_15615

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-- Parameters of a multi-antenna multicast integrated sensing and communication channel. -/
@[ext]
structure MulticastISACChannel where
  /-- Number of transmit antennas at the base station. -/
  nt : ℕ
  /-- Number of receive antennas at the base station. -/
  nr : ℕ
  /-- Number of single-antenna communication users. -/
  numUsers : ℕ
  /-- Number of symbols in the radar processing interval. -/
  radarSamples : ℕ
  /-- Channel vectors from the base station to each communication user. -/
  h : Fin numUsers → (Fin nt → ℂ)
  /-- Communication receiver noise variance. -/
  sigmaSq : ℝ
  /-- Radar receiver noise variance. -/
  sigmaRSq : ℝ
  /-- Maximum transmit power budget at the base station. -/
  power : ℝ

namespace MulticastISACChannel

/-- Standing antenna-count, user-count, sample-length, noise-variance, and power-budget
positivity conditions for a multicast ISAC channel. -/
def IsWellPosed (ch : MulticastISACChannel) : Prop :=
  1 < ch.nt ∧ ch.nt ≤ ch.nr ∧ 1 < ch.numUsers ∧ 0 < ch.radarSamples ∧
    0 < ch.sigmaSq ∧ 0 < ch.sigmaRSq ∧ 0 < ch.power

theorem isWellPosed_def (ch : MulticastISACChannel) :
    ch.IsWellPosed =
      (1 < ch.nt ∧ ch.nt ≤ ch.nr ∧ 1 < ch.numUsers ∧ 0 < ch.radarSamples ∧
        0 < ch.sigmaSq ∧ 0 < ch.sigmaRSq ∧ 0 < ch.power) :=
  rfl

@[simp, grind =]
theorem isWellPosed_iff (ch : MulticastISACChannel) :
    ch.IsWellPosed ↔
      1 < ch.nt ∧ ch.nt ≤ ch.nr ∧ 1 < ch.numUsers ∧ 0 < ch.radarSamples ∧
        0 < ch.sigmaSq ∧ 0 < ch.sigmaRSq ∧ 0 < ch.power :=
  Iff.rfl

namespace IsWellPosed

theorem one_lt_nt {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 1 < ch.nt :=
  h.1

theorem nt_pos {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 0 < ch.nt :=
  lt_trans Nat.zero_lt_one h.1

theorem nt_le_nr {ch : MulticastISACChannel} (h : ch.IsWellPosed) : ch.nt ≤ ch.nr :=
  h.2.1

theorem nr_pos {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 0 < ch.nr :=
  lt_of_lt_of_le (lt_trans Nat.zero_lt_one h.1) h.2.1

theorem one_lt_numUsers {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 1 < ch.numUsers :=
  h.2.2.1

theorem numUsers_pos {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 0 < ch.numUsers :=
  lt_trans Nat.zero_lt_one h.2.2.1

theorem radarSamples_pos {ch : MulticastISACChannel} (h : ch.IsWellPosed) :
    0 < ch.radarSamples :=
  h.2.2.2.1

theorem sigmaSq_pos {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 0 < ch.sigmaSq :=
  h.2.2.2.2.1

theorem sigmaRSq_pos {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 0 < ch.sigmaRSq :=
  h.2.2.2.2.2.1

theorem power_pos {ch : MulticastISACChannel} (h : ch.IsWellPosed) : 0 < ch.power :=
  h.2.2.2.2.2.2

end IsWellPosed

/-! ### Transmit power, channel quadratic forms, and SNR -/

/-- Total transmit power `Re(tr(Sx))` associated with transmit covariance `Sx`. -/
def powerTrace (ch : MulticastISACChannel) (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : ℝ :=
  Sx.trace.re

theorem powerTrace_def (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.powerTrace Sx = Sx.trace.re :=
  rfl

theorem powerTrace_apply (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.powerTrace Sx = Sx.trace.re :=
  rfl

@[simp]
theorem powerTrace_zero (ch : MulticastISACChannel) : ch.powerTrace 0 = 0 := by
  simp [powerTrace_def]

@[simp]
theorem powerTrace_add (ch : MulticastISACChannel)
    (Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.powerTrace (Sx₁ + Sx₂) = ch.powerTrace Sx₁ + ch.powerTrace Sx₂ := by
  simp [powerTrace_def]

@[simp]
theorem powerTrace_sub (ch : MulticastISACChannel)
    (Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.powerTrace (Sx₁ - Sx₂) = ch.powerTrace Sx₁ - ch.powerTrace Sx₂ := by
  simp [powerTrace_def]

@[simp]
theorem powerTrace_neg (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.powerTrace (-Sx) = -ch.powerTrace Sx := by
  simp [powerTrace_def]

@[simp]
theorem powerTrace_smul (ch : MulticastISACChannel) (c : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.powerTrace (c • Sx) = c * ch.powerTrace Sx := by
  simp [powerTrace_def, Complex.real_smul]

@[simp]
theorem powerTrace_one (ch : MulticastISACChannel) : ch.powerTrace 1 = ch.nt := by
  simp [powerTrace_def]

theorem powerTrace_nonneg (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) :
    0 ≤ ch.powerTrace Sx := by
  rw [powerTrace_def]
  exact (Complex.nonneg_iff.mp hSx.trace_nonneg).1

theorem powerTrace_mono (ch : MulticastISACChannel)
    {Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (h : Sx₁ ≤ Sx₂) :
    ch.powerTrace Sx₁ ≤ ch.powerTrace Sx₂ := by
  have h_diff : 0 ≤ ch.powerTrace (Sx₂ - Sx₁) :=
    ch.powerTrace_nonneg (Matrix.le_iff.mp h)
  rw [powerTrace_sub] at h_diff
  linarith

theorem continuous_powerTrace (ch : MulticastISACChannel) : Continuous ch.powerTrace := by
  have h_eq : ch.powerTrace = fun Sx ↦ ∑ i, (Sx i i).re := by
    ext Sx
    simp [powerTrace_def, Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [h_eq]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact Complex.continuous_re.comp ((continuous_apply i).comp (continuous_apply i))

/-- Effective channel power quadratic form `Re(h_k^H Sx h_k)` for communication user `k`. -/
def channelQuad (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) : ℝ :=
  (star (ch.h k) ⬝ᵥ (Sx *ᵥ ch.h k)).re

theorem channelQuad_def (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.channelQuad Sx k = (star (ch.h k) ⬝ᵥ (Sx *ᵥ ch.h k)).re :=
  rfl

theorem channelQuad_apply (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.channelQuad Sx k = (star (ch.h k) ⬝ᵥ (Sx *ᵥ ch.h k)).re :=
  rfl

@[simp]
theorem channelQuad_zero (ch : MulticastISACChannel) (k : Fin ch.numUsers) :
    ch.channelQuad 0 k = 0 := by
  simp [channelQuad_def]

@[simp]
theorem channelQuad_add (ch : MulticastISACChannel)
    (Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.channelQuad (Sx₁ + Sx₂) k = ch.channelQuad Sx₁ k + ch.channelQuad Sx₂ k := by
  simp [channelQuad_def, add_mulVec, dotProduct_add]

@[simp]
theorem channelQuad_sub (ch : MulticastISACChannel)
    (Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.channelQuad (Sx₁ - Sx₂) k = ch.channelQuad Sx₁ k - ch.channelQuad Sx₂ k := by
  simp [channelQuad_def, sub_mulVec, dotProduct_sub]

@[simp]
theorem channelQuad_smul (ch : MulticastISACChannel) (c : ℝ)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.channelQuad (c • Sx) k = c * ch.channelQuad Sx k := by
  simp [channelQuad_def, smul_mulVec, dotProduct_smul, Complex.real_smul]

theorem channelQuad_nonneg (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) (k : Fin ch.numUsers) :
    0 ≤ ch.channelQuad Sx k :=
  hSx.re_dotProduct_nonneg (ch.h k)

theorem channelQuad_mono (ch : MulticastISACChannel)
    {Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (h : Sx₁ ≤ Sx₂) (k : Fin ch.numUsers) :
    ch.channelQuad Sx₁ k ≤ ch.channelQuad Sx₂ k := by
  have h_diff : 0 ≤ ch.channelQuad (Sx₂ - Sx₁) k :=
    ch.channelQuad_nonneg (Matrix.le_iff.mp h) k
  rw [channelQuad_sub] at h_diff
  linarith

theorem channelQuad_eq_trace_mul_vecMulVec (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.channelQuad Sx k =
      (Sx * Matrix.vecMulVec (ch.h k) (star (ch.h k))).trace.re := by
  rw [channelQuad_def]
  congr 1
  simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem channelQuad_le_powerTrace_mul_normSq (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) (k : Fin ch.numUsers) :
    ch.channelQuad Sx k ≤ ch.powerTrace Sx * ∑ i, Complex.normSq (ch.h k i) := by
  classical
  have hH : Sx.IsHermitian := hSx.isHermitian
  let U : Matrix (Fin ch.nt) (Fin ch.nt) ℂ := hH.eigenvectorUnitary
  let v : Fin ch.nt → ℂ := star U *ᵥ ch.h k
  have h_spec :
      Sx = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have h_quad :
      ch.channelQuad Sx k = ∑ i, hH.eigenvalues i * Complex.normSq (v i) := by
    rw [channelQuad_def]
    conv_lhs => rw [h_spec]
    have hv : star (ch.h k) ᵥ* U = star v := by
      simp [v, star_mulVec, ← star_eq_conjTranspose]
    have h_dot :
        star (ch.h k) ⬝ᵥ
            ((U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) *ᵥ ch.h k) =
          ∑ i, ((hH.eigenvalues i * Complex.normSq (v i) : ℝ) : ℂ) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hv]
      simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change star (v i) * (↑(hH.eigenvalues i) * v i) = _
      rw [mul_comm (star (v i)), mul_assoc, Complex.star_def, Complex.mul_conj]
    rw [h_dot, Complex.re_sum]
    simp
  have h_trace : ch.powerTrace Sx = ∑ j, hH.eigenvalues j := by
    rw [powerTrace_def, hH.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have h_norm : ∑ i, Complex.normSq (v i) = ∑ i, Complex.normSq (ch.h k i) := by
    have h_vec : star v ⬝ᵥ v = star (ch.h k) ⬝ᵥ ch.h k := by
      calc
        star v ⬝ᵥ v
            = star (star U *ᵥ ch.h k) ⬝ᵥ (star U *ᵥ ch.h k) := rfl
        _ = (star (ch.h k) ᵥ* U) ⬝ᵥ (star U *ᵥ ch.h k) := by
            rw [star_mulVec, ← star_eq_conjTranspose, star_star]
        _ = (star (ch.h k) ᵥ* (U * star U)) ⬝ᵥ ch.h k := by
            rw [dotProduct_mulVec, vecMul_vecMul]
        _ = star (ch.h k) ⬝ᵥ ch.h k := by
            have hU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
            rw [hU, vecMul_one]
    have h_re := congr_arg Complex.re h_vec
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def] at h_re
    simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re] at h_re
    exact h_re
  rw [h_quad, ← h_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h_eig_le : hH.eigenvalues i ≤ ch.powerTrace Sx := by
    rw [h_trace]
    exact Finset.single_le_sum (fun j _ ↦ hSx.eigenvalues_nonneg j) (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right h_eig_le (Complex.normSq_nonneg (v i))

theorem continuous_channelQuad (ch : MulticastISACChannel) (k : Fin ch.numUsers) :
    Continuous fun Sx ↦ ch.channelQuad Sx k := by
  simp only [channelQuad_def, dotProduct, mulVec, Finset.mul_sum, Complex.re_sum]
  refine continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have h_ij : Continuous fun Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ ↦ Sx i j :=
    (continuous_apply j).comp (continuous_apply i)
  exact Complex.continuous_re.comp (continuous_const.mul (h_ij.mul continuous_const))

/-- Received communication SNR `h_k^H Sx h_k / σ²` at communication user `k`. -/
noncomputable def snr (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) : ℝ :=
  ch.channelQuad Sx k / ch.sigmaSq

theorem snr_def (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.snr Sx k = ch.channelQuad Sx k / ch.sigmaSq :=
  rfl

theorem snr_apply (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) (k : Fin ch.numUsers) :
    ch.snr Sx k = ch.channelQuad Sx k / ch.sigmaSq :=
  rfl

@[simp]
theorem snr_zero (ch : MulticastISACChannel) (k : Fin ch.numUsers) :
    ch.snr 0 k = 0 := by
  simp [snr_def]

theorem snr_nonneg (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef)
    (hσ : 0 ≤ ch.sigmaSq) (k : Fin ch.numUsers) :
    0 ≤ ch.snr Sx k :=
  div_nonneg (ch.channelQuad_nonneg hSx k) hσ

theorem snr_mono (ch : MulticastISACChannel)
    {Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (h : Sx₁ ≤ Sx₂)
    (hσ : 0 ≤ ch.sigmaSq) (k : Fin ch.numUsers) :
    ch.snr Sx₁ k ≤ ch.snr Sx₂ k :=
  div_le_div_of_nonneg_right (ch.channelQuad_mono h k) hσ

end MulticastISACChannel

/-- Second-moment covariance identity `𝔼[x_i x_j^*] = Sx_{ij}` under the zero-mean circularly
symmetric complex Gaussian law `properComplexGaussianMeasure 0 Sx`. -/
theorem cov_properComplexGaussianMeasure {n : Type*} [Fintype n] [DecidableEq n]
    {Sx : Matrix n n ℂ} (hSx : Sx.PosSemidef) (i j : n) :
    ∫ x, x i * star (x j) ∂TauCeti.Probability.properComplexGaussianMeasure 0 Sx = Sx i j := by
  simpa using TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hSx i j

private theorem integral_sum_finset {α ι : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : MeasureTheory.Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_sum : MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      clear hf_a ha ih hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have h_eq : (fun x ↦ ∑ i ∈ insert b t, f i x) =
            fun x ↦ f b x + ∑ i ∈ t, f i x := funext fun x ↦ Finset.sum_insert hb
        rw [h_eq]
        exact (hf_s b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hf_s i (Finset.mem_insert_of_mem hi))
    have h_ins : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_insert ha
    rw [h_ins, MeasureTheory.integral_add hf_a hf_sum, Finset.sum_insert ha, ih hf_s]

namespace MulticastISACChannel

/-- Expected total transmit power `𝔼[∑_i ‖x_i‖²]` under `x ~ CN(0, Sx)` equals
`ch.powerTrace Sx`. -/
theorem expected_power_eq_powerTrace (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) :
    ∫ x, (∑ i : Fin ch.nt, ‖x i‖ ^ 2)
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 Sx =
      ch.powerTrace Sx := by
  have hsum := integral_sum_finset (TauCeti.Probability.properComplexGaussianMeasure 0 Sx)
    Finset.univ (fun i x ↦ ‖x i‖ ^ 2) fun i _ ↦ by
      simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        0 Sx i
  rw [hsum, powerTrace_def, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [Matrix.diag_apply] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hSx i

/-- Expected received signal power `𝔼[‖h_k^H x‖²]` at user `k` under `x ~ CN(0, Sx)` equals
`ch.channelQuad Sx k`. -/
theorem expected_signalPower_eq_channelQuad (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef) (k : Fin ch.numUsers) :
    ∫ x, ‖star (ch.h k) ⬝ᵥ x‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 Sx =
      ch.channelQuad Sx k := by
  let L : Matrix Unit (Fin ch.nt) ℂ := Matrix.of fun _ j ↦ star (ch.h k j)
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hSx L 0
  simp only [mulVec_zero, add_zero] at hmap
  have hC : (L * Sx * Lᴴ).PosSemidef := hSx.mul_mul_conjTranspose_same L
  have hint := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC ()
  simp only [Pi.zero_apply, sub_zero] at hint
  have hL_meas : Measurable fun x : Fin ch.nt → ℂ ↦ L *ᵥ x := by
    change Measurable fun x : Fin ch.nt → ℂ ↦ fun u : Unit ↦ ∑ j : Fin ch.nt, L u j * x j
    exact (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)).measurable
  have hg_asm : MeasureTheory.AEStronglyMeasurable (fun y : Unit → ℂ ↦ ‖y ()‖ ^ 2)
      (MeasureTheory.Measure.map (fun x ↦ L *ᵥ x)
        (TauCeti.Probability.properComplexGaussianMeasure 0 Sx)) :=
    ((continuous_norm.comp (continuous_apply ())).pow 2).measurable.aestronglyMeasurable
  rw [← hmap, MeasureTheory.integral_map hL_meas.aemeasurable hg_asm] at hint
  have hfun : (fun x : Fin ch.nt → ℂ ↦ ‖(L *ᵥ x) ()‖ ^ 2) =
      fun x ↦ ‖star (ch.h k) ⬝ᵥ x‖ ^ 2 := by
    ext x
    simp [L, mulVec, dotProduct]
  have hquad : ((L * Sx * Lᴴ) () ()).re = ch.channelQuad Sx k := by
    rw [channelQuad_def]
    congr 1
    simp only [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star,
      dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, hquad] at hint
  exact hint

/-- Expected receiver noise power `𝔼[‖z‖²]` under `z ~ CN(0, σ²)` equals `ch.sigmaSq`. -/
theorem expected_noisePower_eq_sigmaSq (ch : MulticastISACChannel) (hσ : 0 ≤ ch.sigmaSq) :
    ∫ z, ‖z ()‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          ((ch.sigmaSq : ℝ) • (1 : Matrix Unit Unit ℂ)) =
      ch.sigmaSq := by
  have hC : ((ch.sigmaSq : ℝ) • (1 : Matrix Unit Unit ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hσ
  simpa [Complex.real_smul] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Unit → ℂ) hC ()

/-- Received SNR `ch.snr Sx k` equals the ratio of expected received signal power to expected
receiver noise power under independent `CN(0, Sx)` signal and `CN(0, σ²)` noise laws. -/
theorem snr_eq_expected_signal_div_expected_noise (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef)
    (hσ : 0 ≤ ch.sigmaSq) (k : Fin ch.numUsers) :
    (∫ x, ‖star (ch.h k) ⬝ᵥ x‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 Sx) /
      (∫ z, ‖z ()‖ ^ 2
        ∂TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
          ((ch.sigmaSq : ℝ) • (1 : Matrix Unit Unit ℂ))) =
      ch.snr Sx k := by
  rw [ch.expected_signalPower_eq_channelQuad hSx k, ch.expected_noisePower_eq_sigmaSq hσ, snr_def]

/-! ### Multicast achievable rate -/

/-- Achievable multicast rate `min_{k} log₂(1 + SNR_k(Sx))` over all communication users. -/
noncomputable def rate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
    Real.logb 2 (1 + ch.snr Sx k)

theorem rate_def (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.rate hK Sx =
      Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
        Real.logb 2 (1 + ch.snr Sx k) :=
  rfl

@[simp]
theorem rate_zero (ch : MulticastISACChannel) (hK : 0 < ch.numUsers) :
    ch.rate hK 0 = 0 := by
  simp only [rate_def, snr_zero, add_zero, Real.logb_one]
  exact Finset.inf'_const ⟨⟨0, hK⟩, Finset.mem_univ _⟩ 0

theorem rate_nonneg (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef)
    (hσ : 0 < ch.sigmaSq) :
    0 ≤ ch.rate hK Sx := by
  rw [rate_def]
  refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
  have h_snr : 0 ≤ ch.snr Sx k := ch.snr_nonneg hSx hσ.le k
  exact Real.logb_nonneg one_lt_two (by linarith)

theorem rate_mono (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    {Sx₁ Sx₂ : Matrix (Fin ch.nt) (Fin ch.nt) ℂ}
    (h12 : (Sx₂ - Sx₁).PosSemidef) (h1 : Sx₁.PosSemidef)
    (hσ : 0 < ch.sigmaSq) :
    ch.rate hK Sx₁ ≤ ch.rate hK Sx₂ := by
  rw [rate_def, rate_def]
  refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ k)) ?_
  have h_pos1 : 0 < 1 + ch.snr Sx₁ k := by
    have h_nonneg : 0 ≤ ch.snr Sx₁ k := ch.snr_nonneg h1 hσ.le k
    linarith
  have h_le : 1 + ch.snr Sx₁ k ≤ 1 + ch.snr Sx₂ k :=
    add_le_add_right (ch.snr_mono (Matrix.le_iff.mpr h12) hσ.le k) 1
  exact (Real.logb_le_logb one_lt_two h_pos1 (lt_of_lt_of_le h_pos1 h_le)).mpr h_le

theorem rate_eq_logb_one_add_inf' (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef)
    (hσ : 0 < ch.sigmaSq) :
    ch.rate hK Sx =
      Real.logb 2
        (1 + (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
          ch.channelQuad Sx k) / ch.sigmaSq) := by
  set qMin : ℝ :=
    Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦ ch.channelQuad Sx k
  have h_qMin_nonneg : 0 ≤ qMin :=
    Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ch.channelQuad_nonneg hSx k
  have h_pos_min : 0 < 1 + qMin / ch.sigmaSq := by
    have h_div : 0 ≤ qMin / ch.sigmaSq := div_nonneg h_qMin_nonneg hσ.le
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        fun k ↦ ch.channelQuad Sx k
    rw [rate_def]
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ k₀)) ?_
    rw [snr_def, ← hk₀]
  · rw [rate_def]
    refine Finset.le_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _ fun k _ ↦ ?_
    have h_le_q : qMin ≤ ch.channelQuad Sx k :=
      Finset.inf'_le (fun j ↦ ch.channelQuad Sx j) (Finset.mem_univ k)
    have h_le_arg : 1 + qMin / ch.sigmaSq ≤ 1 + ch.snr Sx k := by
      rw [snr_def]
      exact add_le_add_right (div_le_div_of_nonneg_right h_le_q hσ.le) 1
    exact (Real.logb_le_logb one_lt_two h_pos_min (lt_of_lt_of_le h_pos_min h_le_arg)).mpr h_le_arg

theorem continuousOn_rate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) :
    ContinuousOn (ch.rate hK) {Sx | Sx.PosSemidef} := by
  have h_eq :
      ch.rate hK =
        fun Sx ↦ Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
          Real.logb 2 (1 + ch.snr Sx k) :=
    funext fun Sx ↦ ch.rate_def hK Sx
  rw [h_eq]
  refine ContinuousOn.finset_inf'_apply ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ ?_
  have h_arg : Continuous fun Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ ↦
      1 + ch.snr Sx k :=
    continuous_const.add ((ch.continuous_channelQuad k).div_const ch.sigmaSq)
  have h_log : ContinuousOn
      (fun Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ ↦ Real.log (1 + ch.snr Sx k))
      {Sx | Sx.PosSemidef} := by
    refine Real.continuousOn_log.comp h_arg.continuousOn fun Sx hSx ↦ ?_
    have h_pos : 0 < 1 + ch.snr Sx k := by
      have h_nonneg : 0 ≤ ch.snr Sx k := ch.snr_nonneg hSx hσ.le k
      linarith
    exact h_pos.ne'
  simpa [Real.logb] using h_log.div_const (Real.log 2)

theorem continuous_rate (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    (hσ : 0 < ch.sigmaSq) :
    Continuous fun Sx : {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ // Sx.PosSemidef} ↦
      ch.rate hK Sx.1 :=
  continuousOn_iff_continuous_domRestrict.mp (ch.continuousOn_rate hK hσ)

theorem rate_le_user_bound (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef)
    (hP : ch.powerTrace Sx ≤ ch.power) (hσ : 0 < ch.sigmaSq) (k : Fin ch.numUsers) :
    ch.rate hK Sx ≤
      Real.logb 2 (1 + ch.power * (∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq) := by
  rw [rate_def]
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ k)) ?_
  have h_pos : 0 < 1 + ch.snr Sx k := by
    have h_nonneg : 0 ≤ ch.snr Sx k := ch.snr_nonneg hSx hσ.le k
    linarith
  have h_norm_nonneg : 0 ≤ ∑ i, Complex.normSq (ch.h k i) :=
    Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (ch.h k i)
  have h_quad_le : ch.channelQuad Sx k ≤ ch.power * ∑ i, Complex.normSq (ch.h k i) :=
    le_trans (ch.channelQuad_le_powerTrace_mul_normSq hSx k)
      (mul_le_mul_of_nonneg_right hP h_norm_nonneg)
  have h_arg_le :
      1 + ch.snr Sx k ≤ 1 + ch.power * (∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq := by
    rw [snr_def]
    exact add_le_add_right (div_le_div_of_nonneg_right h_quad_le hσ.le) 1
  exact (Real.logb_le_logb one_lt_two h_pos (lt_of_lt_of_le h_pos h_arg_le)).mpr h_arg_le

theorem rate_le_bound (ch : MulticastISACChannel) (hK : 0 < ch.numUsers)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosSemidef)
    (hP : ch.powerTrace Sx ≤ ch.power) (hσ : 0 < ch.sigmaSq) :
    ch.rate hK Sx ≤
      Real.logb 2
        (1 + ch.power *
          (Finset.inf' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k ↦
            ∑ i, Complex.normSq (ch.h k i)) / ch.sigmaSq) := by
  obtain ⟨k₀, _, hk₀⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      fun k ↦ ∑ i, Complex.normSq (ch.h k i)
  rw [hk₀]
  exact ch.rate_le_user_bound hK hSx hP hσ k₀

end MulticastISACChannel

/-! ### Extended target response matrix and Cramér--Rao bound -/

/-- Extended target response matrix `∑ m, β m • (ar m)^c (at m)^H` formed by `M` point
scatterers. -/
def targetResponseMatrix (nt nr M : ℕ) (β : Fin M → ℂ)
    (ar : Fin M → Fin nr → ℂ) (at_ : Fin M → Fin nt → ℂ) :
    Matrix (Fin nr) (Fin nt) ℂ :=
  ∑ m : Fin M, β m • Matrix.vecMulVec (star (ar m)) (star (at_ m))

theorem targetResponseMatrix_def (nt nr M : ℕ) (β : Fin M → ℂ)
    (ar : Fin M → Fin nr → ℂ) (at_ : Fin M → Fin nt → ℂ) :
    targetResponseMatrix nt nr M β ar at_ =
      ∑ m : Fin M, β m • Matrix.vecMulVec (star (ar m)) (star (at_ m)) :=
  rfl

@[simp, grind =]
theorem targetResponseMatrix_apply (nt nr M : ℕ) (β : Fin M → ℂ)
    (ar : Fin M → Fin nr → ℂ) (at_ : Fin M → Fin nt → ℂ)
    (i : Fin nr) (j : Fin nt) :
    targetResponseMatrix nt nr M β ar at_ i j =
      ∑ m : Fin M, β m * star (ar m i) * star (at_ m j) := by
  simp only [targetResponseMatrix_def, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

@[simp]
theorem targetResponseMatrix_zero (nt nr : ℕ) (β : Fin 0 → ℂ)
    (ar : Fin 0 → Fin nr → ℂ) (at_ : Fin 0 → Fin nt → ℂ) :
    targetResponseMatrix nt nr 0 β ar at_ = 0 := by
  simp [targetResponseMatrix_def]

/-- Vectorization of the radar echo matrix `G * X + Z` yields the complex linear observation model
`(Xᵀ ⊗ₖ I_{N_r}) *ᵥ G.vec + Z.vec`. -/
theorem vec_receivedRadar_eq_kronecker_mulVec {nt nr L : ℕ}
    (G : Matrix (Fin nr) (Fin nt) ℂ) (X : Matrix (Fin nt) (Fin L) ℂ)
    (Z : Matrix (Fin nr) (Fin L) ℂ) :
    (G * X + Z).vec =
      (Xᵀ ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ)) *ᵥ G.vec + Z.vec := by
  rw [Matrix.vec_add, Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose]

/-- Under additive zero-mean spatially white circularly symmetric complex Gaussian radar noise
`z ~ CN(0, σ_r² I)`, the vectorized received radar observation `(G * X).vec + z` has distribution
`CN((Xᵀ ⊗ₖ I_{N_r}) *ᵥ G.vec, σ_r² I)`. -/
theorem map_vec_receivedRadar_properComplexGaussian {nt nr L : ℕ}
    (G : Matrix (Fin nr) (Fin nt) ℂ) (X : Matrix (Fin nt) (Fin L) ℂ)
    {sigmaRSq : ℝ} (hσ : 0 ≤ sigmaRSq) :
    MeasureTheory.Measure.map (fun z : Fin L × Fin nr → ℂ ↦ (G * X).vec + z)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          ((sigmaRSq : ℝ) • (1 : Matrix (Fin L × Fin nr) (Fin L × Fin nr) ℂ))) =
      TauCeti.Probability.properComplexGaussianMeasure
        ((Xᵀ ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ)) *ᵥ G.vec)
        ((sigmaRSq : ℝ) • (1 : Matrix (Fin L × Fin nr) (Fin L × Fin nr) ℂ)) := by
  have hC : ((sigmaRSq : ℝ) • (1 : Matrix (Fin L × Fin nr) (Fin L × Fin nr) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hσ
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 hC
    (1 : Matrix (Fin L × Fin nr) (Fin L × Fin nr) ℂ) ((G * X).vec)
  simp only [one_mulVec, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, zero_add] at hmap
  have hfun : (fun z : Fin L × Fin nr → ℂ ↦ z + (G * X).vec) =
      fun z ↦ (G * X).vec + z := funext fun z ↦ add_comm z _
  have hmean : (G * X).vec = (Xᵀ ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ)) *ᵥ G.vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose]
  rw [← hfun, ← hmean]
  exact hmap

private theorem inv_smul_real {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (hc : c ≠ 0) (A : Matrix n n ℂ) :
    ((c : ℂ) • A)⁻¹ = (c : ℂ)⁻¹ • A⁻¹ := by
  let u : ℂˣ := Units.mk0 (c : ℂ) (Complex.ofReal_ne_zero.mpr hc)
  change ((u : ℂ) • A)⁻¹ = (u⁻¹ : ℂˣ) • A⁻¹
  by_cases hA : IsUnit A.det
  · exact inv_smul' A u hA
  · have huA : ¬ IsUnit ((u : ℂ) • A).det := by
      rw [det_smul]
      intro h_prod
      exact hA (isUnit_of_mul_isUnit_right h_prod)
    rw [nonsing_inv_apply_not_isUnit _ hA, nonsing_inv_apply_not_isUnit _ huA, smul_zero]

/-- Normal-equation inverse identity for the vectorized complex linear radar observation model. -/
theorem kronecker_linear_model_normal_inv {nt nr L : ℕ}
    (X : Matrix (Fin nt) (Fin L) ℂ) {sigmaRSq : ℝ} (hσ : sigmaRSq ≠ 0) :
    ((Xᵀ ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ))ᴴ *
        (((sigmaRSq : ℂ) • (1 : Matrix (Fin L × Fin nr) (Fin L × Fin nr) ℂ))⁻¹ *
          (Xᵀ ⊗ₖ 1)))⁻¹ =
      (sigmaRSq : ℂ) • ((X.map star * Xᵀ) ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ))⁻¹ := by
  have h_inv_noise :
      ((sigmaRSq : ℂ) • (1 : Matrix (Fin L × Fin nr) (Fin L × Fin nr) ℂ))⁻¹ =
        (sigmaRSq : ℂ)⁻¹ • 1 := by
    rw [inv_smul_real sigmaRSq hσ, inv_one]
  have h_conj :
      (Xᵀ ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ))ᴴ =
        X.map star ⊗ₖ (1 : Matrix (Fin nr) (Fin nr) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
    congr 1
  rw [h_inv_noise, h_conj, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    ← mul_kronecker_mul, Matrix.mul_one]
  have h_inv_c : ((sigmaRSq : ℂ)⁻¹ : ℂ) = ((sigmaRSq⁻¹ : ℝ) : ℂ) := by
    simp
  rw [h_inv_c, inv_smul_real sigmaRSq⁻¹ (inv_ne_zero hσ)]
  simp

namespace MulticastISACChannel

/-- Cramér--Rao bound matrix `(σ_r² / L) (Sx^T ⊗ I_{N_r})^{-1}` for estimating the vectorized
target response matrix. -/
noncomputable def crbMatrix (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    Matrix (Fin ch.nt × Fin ch.nr) (Fin ch.nt × Fin ch.nr) ℂ :=
  ((ch.sigmaRSq / ch.radarSamples : ℝ) : ℂ) •
    (Sxᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ))⁻¹

theorem crbMatrix_def (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.crbMatrix Sx =
      ((ch.sigmaRSq / ch.radarSamples : ℝ) : ℂ) •
        (Sxᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ))⁻¹ :=
  rfl

/-- Under the sample-coherence identity `(1 / L) • (X * Xᴴ) = Sx`, the complex linear model
normal-equation inverse equals `ch.crbMatrix Sx`. -/
theorem kronecker_linear_model_eq_crbMatrix (ch : MulticastISACChannel)
    (X : Matrix (Fin ch.nt) (Fin ch.radarSamples) ℂ)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ}
    (hCoh : (1 / (ch.radarSamples : ℝ)) • (X * Xᴴ) = Sx)
    (hL : 0 < ch.radarSamples) (hσ : ch.sigmaRSq ≠ 0) :
    ((Xᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ))ᴴ *
        (((ch.sigmaRSq : ℂ) •
            (1 : Matrix (Fin ch.radarSamples × Fin ch.nr)
              (Fin ch.radarSamples × Fin ch.nr) ℂ))⁻¹ *
          (Xᵀ ⊗ₖ 1)))⁻¹ =
      ch.crbMatrix Sx := by
  have hL_ne : (ch.radarSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hXX : X * Xᴴ = (ch.radarSamples : ℝ) • Sx := by
    calc
      X * Xᴴ = ((ch.radarSamples : ℝ) * (1 / (ch.radarSamples : ℝ))) • (X * Xᴴ) := by
        rw [mul_one_div_cancel hL_ne, one_smul]
      _ = (ch.radarSamples : ℝ) • Sx := by rw [← smul_smul, hCoh]
  have hconjT : X.map star * Xᵀ = ((ch.radarSamples : ℝ) : ℂ) • Sxᵀ := by
    have hT := congrArg Matrix.transpose hXX
    rw [transpose_mul] at hT
    have hXH_T : (Xᴴ)ᵀ = X.map star := by
      ext i j
      rfl
    have hsmulT : ((ch.radarSamples : ℝ) • Sx)ᵀ = ((ch.radarSamples : ℝ) : ℂ) • Sxᵀ := by
      ext i j
      simp [Complex.real_smul]
    rw [hXH_T, hsmulT] at hT
    exact hT
  rw [kronecker_linear_model_normal_inv X hσ, hconjT, smul_kronecker,
    inv_smul_real (ch.radarSamples : ℝ) hL_ne, smul_smul, crbMatrix_def]
  congr 1
  push_cast
  field_simp

/-- Under the vectorized complex Gaussian radar observation model
`y ~ CN((Xᵀ ⊗ₖ I_{N_r}) *ᵥ G.vec, σ_r² I)` with sample coherence `(1 / L) • (X * Xᴴ) = Sx` and
positive-definite `Sx`, every linear unbiased estimator `y ↦ W *ᵥ y` satisfying
`W * (Xᵀ ⊗ₖ I_{N_r}) = 1` has mean `G.vec` and error covariance matrix dominating `ch.crbMatrix Sx`
in the Loewner order. -/
theorem linear_unbiased_cov_sub_crbMatrix_posSemidef (ch : MulticastISACChannel)
    (G : Matrix (Fin ch.nr) (Fin ch.nt) ℂ)
    (X : Matrix (Fin ch.nt) (Fin ch.radarSamples) ℂ)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosDef)
    (hCoh : (1 / (ch.radarSamples : ℝ)) • (X * Xᴴ) = Sx)
    (hL : 0 < ch.radarSamples) (hσ : 0 < ch.sigmaRSq)
    (W : Matrix (Fin ch.nt × Fin ch.nr) (Fin ch.radarSamples × Fin ch.nr) ℂ)
    (hUnbiased : W * (Xᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ)) = 1) :
    let H : Matrix (Fin ch.radarSamples × Fin ch.nr) (Fin ch.nt × Fin ch.nr) ℂ :=
      Xᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ)
    let μ := TauCeti.Probability.properComplexGaussianMeasure (H *ᵥ G.vec)
      ((ch.sigmaRSq : ℝ) •
        (1 : Matrix (Fin ch.radarSamples × Fin ch.nr) (Fin ch.radarSamples × Fin ch.nr) ℂ))
    let errCov : Matrix (Fin ch.nt × Fin ch.nr) (Fin ch.nt × Fin ch.nr) ℂ :=
      Matrix.of fun p q ↦ ∫ y, (W *ᵥ y - G.vec) p * star ((W *ᵥ y - G.vec) q) ∂μ
    (∫ y, W *ᵥ y ∂μ = G.vec) ∧ (errCov - ch.crbMatrix Sx).PosSemidef := by
  intro H μ errCov
  let C_noise : Matrix (Fin ch.radarSamples × Fin ch.nr) (Fin ch.radarSamples × Fin ch.nr) ℂ :=
    (ch.sigmaRSq : ℝ) • 1
  have hCn : C_noise.PosSemidef := Matrix.PosSemidef.one.smul hσ.le
  have hmap := TauCeti.Probability.map_affine_properComplexGaussianMeasure (H *ᵥ G.vec) hCn W 0
  have hWHg : W *ᵥ (H *ᵥ G.vec) = G.vec := by rw [mulVec_mulVec, hUnbiased, one_mulVec]
  have hWCW : W * C_noise * Wᴴ = (ch.sigmaRSq : ℝ) • (W * Wᴴ) := by
    dsimp only [C_noise]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp only [add_zero] at hmap
  rw [hWHg, hWCW] at hmap
  have hW_meas : Measurable fun y : Fin ch.radarSamples × Fin ch.nr → ℂ ↦ W *ᵥ y := by
    change Measurable fun y : Fin ch.radarSamples × Fin ch.nr → ℂ ↦
      fun p : Fin ch.nt × Fin ch.nr ↦ ∑ j, W p j * y j
    exact (continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_apply j)).measurable
  have hmean : ∫ y, W *ᵥ y ∂μ = G.vec := by
    have hid := TauCeti.Probability.integral_id_properComplexGaussianMeasure G.vec
      ((ch.sigmaRSq : ℝ) • (W * Wᴴ))
    rw [← hmap] at hid
    exact (MeasureTheory.integral_map hW_meas.aemeasurable
      (f := fun z : Fin ch.nt × Fin ch.nr → ℂ ↦ z)
      measurable_id.aestronglyMeasurable).symm.trans hid
  have herrCov : errCov = (ch.sigmaRSq : ℝ) • (W * Wᴴ) := by
    ext p q
    have hWC_psd : ((ch.sigmaRSq : ℝ) • (W * Wᴴ)).PosSemidef :=
      (Matrix.posSemidef_self_mul_conjTranspose W).smul hσ.le
    have hmom := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure G.vec
      hWC_psd p q
    have hg_meas : Measurable fun u : Fin ch.nt × Fin ch.nr → ℂ ↦
        (u p - G.vec p) * star (u q - G.vec q) :=
      ((measurable_pi_apply p).sub measurable_const).mul
        (continuous_star.measurable.comp ((measurable_pi_apply q).sub measurable_const))
    rw [← hmap, MeasureTheory.integral_map hW_meas.aemeasurable
      hg_meas.aestronglyMeasurable] at hmom
    simpa [errCov] using hmom
  have hL_ne : (ch.radarSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hXX : X * Xᴴ = (ch.radarSamples : ℝ) • Sx := by
    calc
      X * Xᴴ = ((ch.radarSamples : ℝ) * (1 / (ch.radarSamples : ℝ))) • (X * Xᴴ) := by
        rw [mul_one_div_cancel hL_ne, one_smul]
      _ = (ch.radarSamples : ℝ) • Sx := by rw [← smul_smul, hCoh]
  have hHH : Hᴴ * H =
      ((ch.radarSamples : ℝ) : ℂ) • (Sxᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ)) := by
    dsimp only [H]
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      ← smul_kronecker]
    congr 1
    have hT := congrArg Matrix.transpose hXX
    rw [transpose_mul] at hT
    have hXH_T : (Xᴴ)ᵀ = X.map star := by ext i j; rfl
    have hsmulT : ((ch.radarSamples : ℝ) • Sx)ᵀ = ((ch.radarSamples : ℝ) : ℂ) • Sxᵀ := by
      ext i j; simp [Complex.real_smul]
    rwa [hXH_T, hsmulT] at hT
  have hInvKron :
      (Sxᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ))⁻¹ =
        (Sx⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← mul_kronecker_mul, Matrix.mul_one, ← transpose_mul,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det Sx).mp hSx.isUnit),
      transpose_one, one_kronecker_one]
  let Jinv : Matrix (Fin ch.nt × Fin ch.nr) (Fin ch.nt × Fin ch.nr) ℂ :=
    ((ch.radarSamples : ℝ)⁻¹ : ℂ) • ((Sx⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ))
  have hJ_mul : (Hᴴ * H) * Jinv = 1 := by
    dsimp only [Jinv]
    rw [hHH, ← hInvKron, smul_mul_smul_comm]
    have hc : ((ch.radarSamples : ℝ) : ℂ) * ((ch.radarSamples : ℝ)⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hL_ne, Complex.ofReal_one]
    rw [hc, one_smul]
    have hUnit : IsUnit (Sxᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ)).det := by
      rw [← isUnit_iff_isUnit_det]
      refine IsUnit.of_mul_eq_one ((Sx⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ)) ?_
      rw [← mul_kronecker_mul, Matrix.mul_one, ← transpose_mul,
        Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det Sx).mp hSx.isUnit),
        transpose_one, one_kronecker_one]
    exact Matrix.mul_nonsing_inv _ hUnit
  have hJ_herm : Jinvᴴ = Jinv := by
    dsimp only [Jinv]
    rw [conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one]
    have hSxInvH : ((Sx⁻¹)ᵀ)ᴴ = (Sx⁻¹)ᵀ := by
      ext i j
      simp only [conjTranspose_apply, transpose_apply]
      exact hSx.inv.1.apply j i
    rw [hSxInvH]
    ext p q
    simp
  let W₀ : Matrix (Fin ch.nt × Fin ch.nr) (Fin ch.radarSamples × Fin ch.nr) ℂ := Jinv * Hᴴ
  have hdiff : W * Wᴴ - Jinv = (W - W₀) * (W - W₀)ᴴ := by
    dsimp only [W₀]
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      conjTranspose_mul, conjTranspose_conjTranspose, hJ_herm]
    have h1 : W * (H * Jinv) = Jinv := by rw [← Matrix.mul_assoc, hUnbiased, Matrix.one_mul]
    have h2 : Jinv * Hᴴ * Wᴴ = Jinv := by
      have hWH_H : Hᴴ * Wᴴ = 1 := by
        rw [← conjTranspose_mul, hUnbiased, conjTranspose_one]
      rw [Matrix.mul_assoc, hWH_H, Matrix.mul_one]
    have h3 : Jinv * Hᴴ * (H * Jinv) = Jinv := by
      calc
        Jinv * Hᴴ * (H * Jinv) = Jinv * ((Hᴴ * H) * Jinv) := by simp only [Matrix.mul_assoc]
        _ = Jinv := by rw [hJ_mul, Matrix.mul_one]
    rw [h1, h2, h3]
    abel
  have hcrb_eq : ch.crbMatrix Sx = (ch.sigmaRSq : ℝ) • Jinv := by
    dsimp only [Jinv]
    rw [crbMatrix_def, hInvKron]
    ext p q
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, div_eq_mul_inv,
      Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  refine ⟨hmean, ?_⟩
  rw [herrCov, hcrb_eq, ← smul_sub, hdiff]
  exact (Matrix.posSemidef_self_mul_conjTranspose (W - W₀)).smul hσ.le

/-- Scalar Cramér--Rao bound `(N_r σ_r² / L) Re(tr(Sx^{-1}))` for nonsingular transmit
covariances. -/
noncomputable def crbReal (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : ℝ :=
  (ch.nr * ch.sigmaRSq / ch.radarSamples) * (Sx⁻¹).trace.re

theorem crbReal_def (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) :
    ch.crbReal Sx = (ch.nr * ch.sigmaRSq / ch.radarSamples) * (Sx⁻¹).trace.re :=
  rfl

/-- Extended Cramér--Rao bound in `WithTop ℝ`, taking value `⊤` when `Sx` is singular. -/
noncomputable def crb (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) : WithTop ℝ := by
  classical
  exact if IsUnit Sx then ↑(ch.crbReal Sx) else ⊤

theorem crb_def (ch : MulticastISACChannel)
    (Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ) [Decidable (IsUnit Sx)] :
    ch.crb Sx = if IsUnit Sx then ↑(ch.crbReal Sx) else ⊤ := by
  rw [crb]
  congr 1

/-- For any nonsingular transmit covariance `Sx`, the real trace of `ch.crbMatrix Sx` equals
`ch.crbReal Sx`. -/
theorem trace_crbMatrix_eq_crbReal (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : IsUnit Sx)
    (hL : 0 < ch.radarSamples) :
    ((ch.crbMatrix Sx).trace).re = ch.crbReal Sx := by
  have h_inv_kron :
      (Sxᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ))⁻¹ =
        (Sx⁻¹)ᵀ ⊗ₖ (1 : Matrix (Fin ch.nr) (Fin ch.nr) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← mul_kronecker_mul, Matrix.mul_one, ← transpose_mul,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det Sx).mp hSx),
      transpose_one, one_kronecker_one]
  have hL_ne : (ch.radarSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [crbMatrix_def, h_inv_kron, trace_smul, trace_kronecker, trace_transpose, trace_one,
    Fintype.card_fin, smul_eq_mul, Complex.re_ofReal_mul, Complex.mul_re]
  simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  rw [crbReal_def]
  field_simp

/-- Strict positivity of `ch.crbReal Sx` for positive-definite `Sx` and positive channel
parameters. -/
theorem crbReal_pos (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosDef)
    (hNt : 0 < ch.nt) (hNr : 0 < ch.nr) (hL : 0 < ch.radarSamples)
    (hσr : 0 < ch.sigmaRSq) :
    0 < ch.crbReal Sx := by
  rw [crbReal_def]
  have : Nonempty (Fin ch.nt) := ⟨⟨0, hNt⟩⟩
  have h_tr_pos : 0 < (Sx⁻¹).trace.re :=
    (RCLike.pos_iff.mp hSx.inv.trace_pos).1
  have h_coeff_pos : 0 < (ch.nr : ℝ) * ch.sigmaRSq / ch.radarSamples := by
    positivity
  exact mul_pos h_coeff_pos h_tr_pos

@[simp]
theorem crb_eq_coe_of_posDef (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : Sx.PosDef) :
    ch.crb Sx = ↑(ch.crbReal Sx) := by
  classical
  rw [crb_def, ite_eq_left_iff]
  exact fun h ↦ absurd hSx.isUnit h

@[simp]
theorem crb_eq_top_of_not_isUnit (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : ¬ IsUnit Sx) :
    ch.crb Sx = ⊤ := by
  classical
  rw [crb_def, ite_eq_right_iff]
  exact fun h ↦ absurd h hSx

theorem crb_eq_coe_of_isUnit (ch : MulticastISACChannel)
    {Sx : Matrix (Fin ch.nt) (Fin ch.nt) ℂ} (hSx : IsUnit Sx) :
    ch.crb Sx = ↑(ch.crbReal Sx) := by
  classical
  rw [crb_def, ite_eq_left_iff]
  exact fun h ↦ absurd hSx h

end MulticastISACChannel

/-! ### Non-vacuity simulation channel witness -/

/-- Concrete 4-transmit-antenna, 4-receive-antenna, 3-user multicast ISAC simulation channel
with `L = 256`, unit noise variances, and unit transmit power budget. -/
def simChannel3 : MulticastISACChannel where
  nt := 4
  nr := 4
  numUsers := 3
  radarSamples := 256
  h := fun k i ↦ if (k : ℕ) = (i : ℕ) then 1 else 0
  sigmaSq := 1
  sigmaRSq := 1
  power := 1

theorem simChannel3_nt : simChannel3.nt = 4 := rfl

theorem simChannel3_nr : simChannel3.nr = 4 := rfl

theorem simChannel3_numUsers : simChannel3.numUsers = 3 := rfl

theorem simChannel3_radarSamples : simChannel3.radarSamples = 256 := rfl

theorem simChannel3_h_apply (k : Fin simChannel3.numUsers) (i : Fin simChannel3.nt) :
    simChannel3.h k i = if (k : ℕ) = (i : ℕ) then 1 else 0 := rfl

theorem simChannel3_sigmaSq : simChannel3.sigmaSq = 1 := rfl

theorem simChannel3_sigmaRSq : simChannel3.sigmaRSq = 1 := rfl

theorem simChannel3_power : simChannel3.power = 1 := rfl

/-- The 4-antenna, 3-user simulation channel `simChannel3` satisfies all standing positivity and
antenna-count hypotheses. -/
theorem simChannel3_isWellPosed : simChannel3.IsWellPosed := by
  rw [MulticastISACChannel.isWellPosed_iff]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [simChannel3]

/-- Isotropic transmit covariance `(1 / 4) • I` achieves scalar CRB `1 / 4` on `simChannel3`. -/
theorem simChannel3_crbReal_isotropic :
    simChannel3.crbReal ((1 / 4 : ℝ) • 1) = 1 / 4 := by
  rw [MulticastISACChannel.crbReal_def]
  have h_inv :
      (((1 / 4 : ℝ) • (1 : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ))⁻¹) =
        (4 : ℂ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Complex.real_smul]
    split_ifs with hij <;> simp [hij]
  rw [h_inv, trace_smul, trace_one, Fintype.card_fin]
  norm_num [simChannel3]

/-- Isotropic transmit covariance `(1 / 4) • I` uses unit total power on `simChannel3`. -/
theorem simChannel3_powerTrace_isotropic :
    simChannel3.powerTrace ((1 / 4 : ℝ) • 1) = 1 := by
  rw [MulticastISACChannel.powerTrace_smul, MulticastISACChannel.powerTrace_one]
  norm_num [simChannel3]

/-- Isotropic transmit covariance `(1 / 4) • I` is positive definite on `simChannel3`. -/
theorem simChannel3_isotropic_posDef :
    ((1 / 4 : ℝ) • (1 : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)

/-- Extended CRB of isotropic transmit covariance `(1 / 4) • I` equals `↑(1 / 4)` on
`simChannel3`. -/
theorem simChannel3_crb_isotropic :
    simChannel3.crb ((1 / 4 : ℝ) • 1) = ↑(1 / 4 : ℝ) := by
  rw [MulticastISACChannel.crb_eq_coe_of_posDef simChannel3 simChannel3_isotropic_posDef,
    simChannel3_crbReal_isotropic]

/-- Under independent circularly symmetric complex Gaussian transmit signal `x ~ CN(0, (1/4) • I)`
and receiver noise `z ~ CN(0, 1)` on `simChannel3`, the instantaneous signal-to-noise power
quotient `‖h_0^H x‖² / ‖z‖²` is not integrable and has infinite Lebesgue expectation `⊤`. -/
theorem errata_eq3_snr_quotient_lintegral_top :
    let Sx : Matrix (Fin simChannel3.nt) (Fin simChannel3.nt) ℂ := (1 / 4 : ℝ) • 1
    let k0 : Fin simChannel3.numUsers := ⟨0, by decide⟩
    let μx := TauCeti.Probability.properComplexGaussianMeasure 0 Sx
    let μz := TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
      ((simChannel3.sigmaSq : ℝ) • (1 : Matrix Unit Unit ℂ))
    (¬ MeasureTheory.Integrable
        (fun p : (Fin simChannel3.nt → ℂ) × (Unit → ℂ) ↦
          ‖star (simChannel3.h k0) ⬝ᵥ p.1‖ ^ 2 / ‖p.2 ()‖ ^ 2) (μx.prod μz)) ∧
      (∫⁻ p, ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ p.1‖ ^ 2 / ‖p.2 ()‖ ^ 2)
        ∂(μx.prod μz) = ⊤) := by
  intro Sx k0 μx μz
  have hSx : Sx.PosSemidef := simChannel3_isotropic_posDef.posSemidef
  have hCz : ((simChannel3.sigmaSq : ℝ) • (1 : Matrix Unit Unit ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul simChannel3_isWellPosed.sigmaSq_pos.le
  have hdot_k0 : ∀ v : Fin simChannel3.nt → ℂ,
      star (simChannel3.h k0) ⬝ᵥ v = v ⟨0, by decide⟩ := by
    intro v
    rw [dotProduct, Finset.sum_eq_single ⟨0, by decide⟩]
    · simp [k0, simChannel3_h_apply]
    · intro i _ hi
      have hne : (0 : ℕ) ≠ (i : ℕ) := fun heq ↦ hi (Fin.ext heq.symm)
      simp [k0, simChannel3_h_apply, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have h_sig_int : ∫ x, ‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2 ∂μx = 1 / 4 := by
    rw [simChannel3.expected_signalPower_eq_channelQuad hSx k0,
      MulticastISACChannel.channelQuad_def, hdot_k0]
    dsimp only [Sx]
    rw [smul_mulVec, one_mulVec, Pi.smul_apply, Complex.real_smul, simChannel3_h_apply]
    simp only [k0, ↓reduceIte, mul_one, Complex.ofReal_re]
  have h_sig_measurable : Measurable fun x : Fin simChannel3.nt → ℂ ↦
      ‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2 :=
    ((continuous_norm.comp (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (continuous_apply i))).pow 2).measurable
  have h_sig_lint :
      ∫⁻ x, ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2) ∂μx = ENNReal.ofReal (1 / 4) := by
    have h_int : MeasureTheory.Integrable (fun x : Fin simChannel3.nt → ℂ ↦
        ‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2) μx := by
      have hdot : (fun x : Fin simChannel3.nt → ℂ ↦ ‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2) =
          fun x ↦ ‖x ⟨0, by decide⟩ - 0‖ ^ 2 := by
        ext x
        rw [hdot_k0, sub_zero]
      rw [hdot]
      exact TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 Sx _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), h_sig_int]
  have h_noise_map :
      MeasureTheory.Measure.map (fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2) μz =
        ProbabilityTheory.expMeasure 1 := by
    dsimp only [μz]
    have hm := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Unit → ℂ) hCz ()
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.real_smul, mul_one, Complex.ofReal_re] at hm
    rw [hm, simChannel3_sigmaSq]
    simpa only [one_mul] using MeasureTheory.Measure.map_id'
  have h_inv_top :
      ∫⁻ z, ENNReal.ofReal ((‖z ()‖ ^ 2)⁻¹) ∂μz = ⊤ := by
    have h_gz_meas : Measurable fun z : Unit → ℂ ↦ ‖z ()‖ ^ 2 :=
      ((continuous_norm.comp (continuous_apply ())).pow 2).measurable
    have h_inv_meas : Measurable fun u : ℝ ↦ ENNReal.ofReal u⁻¹ :=
      ENNReal.measurable_ofReal.comp measurable_inv
    rw [← MeasureTheory.lintegral_map h_inv_meas h_gz_meas, h_noise_map]
    by_contra h_ne_top
    have h_lt_top : ∫⁻ u, ENNReal.ofReal u⁻¹ ∂ProbabilityTheory.expMeasure 1 < ⊤ :=
      lt_top_iff_ne_top.mpr h_ne_top
    have h_not_int :
        ¬ MeasureTheory.Integrable (fun u : ℝ ↦ u ^ (-1 : ℝ)) (ProbabilityTheory.expMeasure 1) := by
      rw [TauCeti.Probability.integrable_rpow_expMeasure_iff zero_lt_one (-1)]
      norm_num
    apply h_not_int
    refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    have hae : ∀ᵐ u ∂ProbabilityTheory.expMeasure 1,
        ‖u ^ (-1 : ℝ)‖ₑ = ENNReal.ofReal u⁻¹ := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
      rw [Real.rpow_neg_one, Real.eNorm_eq_ofReal (inv_nonneg.mpr hu.le)]
    rwa [MeasureTheory.hasFiniteIntegral_def, MeasureTheory.lintegral_congr_ae hae]
  have h_prod_top :
      ∫⁻ p : (Fin simChannel3.nt → ℂ) × (Unit → ℂ),
          ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ p.1‖ ^ 2 / ‖p.2 ()‖ ^ 2)
        ∂(μx.prod μz) = ⊤ := by
    have hf1_meas : Measurable fun x : Fin simChannel3.nt → ℂ ↦
        ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp h_sig_measurable
    have hf2_meas : Measurable fun z : Unit → ℂ ↦ ENNReal.ofReal ((‖z ()‖ ^ 2)⁻¹) :=
      ENNReal.measurable_ofReal.comp (measurable_inv.comp
        (((continuous_norm.comp (continuous_apply ())).pow 2).measurable))
    have h_prod_meas : Measurable fun p : (Fin simChannel3.nt → ℂ) × (Unit → ℂ) ↦
        ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ p.1‖ ^ 2 / ‖p.2 ()‖ ^ 2) := by
      have heq : (fun p : (Fin simChannel3.nt → ℂ) × (Unit → ℂ) ↦
          ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ p.1‖ ^ 2 / ‖p.2 ()‖ ^ 2)) =
          fun p ↦ ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ p.1‖ ^ 2) *
            ENNReal.ofReal ((‖p.2 ()‖ ^ 2)⁻¹) := by
        ext p
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
      rw [heq]
      exact (hf1_meas.comp measurable_fst).mul (hf2_meas.comp measurable_snd)
    rw [MeasureTheory.lintegral_prod _ h_prod_meas.aemeasurable]
    have h_inner : ∀ x : Fin simChannel3.nt → ℂ,
        (∫⁻ z : Unit → ℂ,
            ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2 / ‖z ()‖ ^ 2) ∂μz) =
          ENNReal.ofReal (‖star (simChannel3.h k0) ⬝ᵥ x‖ ^ 2) *
            ∫⁻ z : Unit → ℂ, ENNReal.ofReal ((‖z ()‖ ^ 2)⁻¹) ∂μz := by
      intro x
      simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
      exact MeasureTheory.lintegral_const_mul _ hf2_meas
    simp_rw [h_inner, h_inv_top]
    rw [MeasureTheory.lintegral_mul_const _ hf1_meas, h_sig_lint]
    exact ENNReal.mul_top (by simp)
  refine ⟨?_, h_prod_top⟩
  intro hInt
  have h_ne_top :
      ENNReal.ofReal (∫ p : (Fin simChannel3.nt → ℂ) × (Unit → ℂ),
        ‖star (simChannel3.h k0) ⬝ᵥ p.1‖ ^ 2 / ‖p.2 ()‖ ^ 2 ∂(μx.prod μz)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))] at h_ne_top
  exact h_ne_top h_prod_top

end Papers.arxiv_2205_15615
